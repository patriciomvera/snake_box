import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1871700 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126457662455886) (lf 90119) (lf 90119)) (lf 106114751783057) (lf 16443416725) (lf 3195173)) (node (lf 13892706439) (lf 102816283967642) (lf 139103053717661) (lf 3162467)) (node (lf 12550627475) (lf 113812943986823) (lf 1080992019110461608) (lf 10469212184)) (node (lf 7046897705) (lf 114912858300559) (lf 16309313715) (lf 117659421818926))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 1482805) (lf 48934106603545) (lf 3522871)) (node (lf 3422740499) (lf 139100906021045) (lf 123709823844560) (lf 3408241)) (node (lf 10478164998020038557708) (lf 15638012103) (lf 129207784521898) (lf 983064)) (node (lf 102816082649227) (lf 62128917192781) (lf 1135041812513980596) (lf 14630469686))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 31339772796951) (lf 1558296054712647754) (lf 3391821)) (node (lf 116560313417877) (lf 1581121) (lf 1941733) (lf 3449251)) (node (lf 319523) (lf 99740291179273090748661770) (lf 139104396091597) (lf 133051376877596)) (node (lf 12685025453) (lf 8855446076609906933904) (lf 1711436585126035516) (lf 15369453626))) (node (node (node (lf 774704907479523466) (lf 133057014022256) (lf 774704907479523466) (lf 774704907479523466)) (lf 12886417588) (lf 51133398294557) (lf 3490135)) (node (lf 10330573011789929414664) (lf 1876169) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 1876141) (lf 6241787981) (lf 132506990739632) (lf 15033172003)) (node (lf 96218677297294) (lf 133605361377491) (lf 3482023) (lf 131954281152576)))) (node (node (node (node (lf 1138823) (lf 13825409102) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 1540279456911474758) (lf 3162407)) (node (lf 1187857) (lf 33539064438813) (lf 9298167940976811278492) (lf 3408231)) (node (lf 14698373275) (lf 127007486173319) (lf 1630362445917470794) (lf 442392)) (node (lf 15637749927) (lf 114363102478478) (lf 68727597867123) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 131956025983066) (lf 11208417415) (lf 11208417415)) (lf 4094074901) (lf 48934106505241) (lf 3350935)) (node (lf 10403111059) (lf 139101174472885) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1269911) (lf 15638143177) (lf 62129722712109) (lf 95667980976156)) (node (lf 6862972516324592599178) (lf 132505178595533) (lf 1990871) (lf 15435874358))) (node (node (node (lf 5033517067) (lf 16108003440) (lf 5033517067) (lf 5033517067)) (lf 11437233557518980268054) (lf 121510733439179) (lf 3440975)) (node (lf 30238247673863) (lf 12953526449) (lf 57731273252903) (lf 3219847)) (node (lf 1368227) (lf 129207314800843) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 26941189349391) (lf 63227757764691) (lf 139104597409980) (lf 133053390143546))) (node (node (node (lf 43431850270731) (lf 138554706460786) (lf 43431850270731) (lf 43431850270731)) (lf 4094124083) (lf 53332555702301) (lf 3440987)) (node (lf 1269787) (lf 125358554317000) (lf 62129454243881) (lf 9664225296)) (node (lf 56628540153895) (lf 15906480331) (lf 64329148555347) (lf 15436374118)) (node (lf 62125695688721) (lf 1089988771796639890) (lf 3358987) (lf 13825065027)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 14564384979) (lf 3162411)) (node (lf 10035389073414974177288) (lf 68723839311901) (lf 1585320401323098192) (lf 3211625)) (node (lf 1286173) (lf 1035945575462789254) (lf 130307900334283) (lf 14362001432)) (node (lf 15637881001) (lf 62127843434573) (lf 68727597867093) (lf 133052584837166))) (node (node (node (lf 1122313) (lf 15369764960) (lf 1122313) (lf 1122313)) (lf 12148170901) (lf 66526963769369) (lf 3547567)) (node (lf 14161240211) (lf 9298023808193998979228) (lf 1089997568963535010) (lf 3506547)) (node (lf 1286289) (lf 50033081294923) (lf 68727060930605) (lf 10469531676)) (node (lf 8633913991695749628042) (lf 114912858284177) (lf 1693419988130267192) (lf 983094))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 66524816023607) (lf 120960977617098) (lf 3293523)) (node (lf 47832446984199) (lf 680003) (lf 1612345298024710182) (lf 3441021)) (node (lf 335907) (lf 981897982156300426) (lf 1657386792527921200) (lf 12483584058)) (node (lf 97318524510375) (lf 63228026216531) (lf 3187075) (lf 113262583201856))) (node (node (lf 113809185431687) (lf 103916399648939) (lf 139103322218715) (lf 3318163)) (node (lf 50031738724379) (lf 56630687899719) (lf 66528037642313) (lf 123154966773776)) (node (lf 127005338443943) (lf 15906611405) (lf 1666395641519685682) (lf 16241680498)) (node (lf 62125695639569) (lf 102762974726248130400632852) (lf 3522833) (lf 15704342595)))) (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 133603213615283) (lf 14430134423) (lf 3522863)) (node (lf 7674638247921714299016) (lf 106115557187757) (lf 1585320401323098192) (lf 3457387)) (node (lf 10478020865789331144716) (lf 7047028745) (lf 129758144512202) (lf 15435874328)) (node (lf 90068884532267570048622626) (lf 44535523123217) (lf 112434676543674628493180980) (lf 12885426230))) (node (node (node (lf 110512261177481) (lf 133055940280416) (lf 110512261177481) (lf 110512261177481)) (lf 12685058197) (lf 123159866687700) (lf 3260743)) (node (lf 15944596496403) (lf 483383) (lf 893029) (lf 3252619)) (node (lf 1843345) (lf 58829979639883) (lf 132507057873101) (lf 123155772080156)) (node (lf 7315365933) (lf 132506252353737) (lf 68727329366077) (lf 113262180548666))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 35737953443865) (lf 120410617757850) (lf 3359063)) (node (lf 13745439023113) (lf 696397) (lf 128108608413863) (lf 9663873040)) (node (lf 1417385) (lf 1679437) (lf 132507057856689) (lf 13825761358)) (node (lf 792729753094504590) (lf 102158438020455122562727954) (lf 3293443) (lf 12885729344))) (node (node (lf 11745222795) (lf 846779546229620890) (lf 121510733389981) (lf 3473761)) (node (lf 10537361547) (lf 56630687883271) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 1035923583015338118) (lf 1504246261309063238) (lf 16443662515) (lf 102266258800686)) (node (lf 132503030849709) (lf 14832836821) (lf 3277083) (lf 119860592590926))))) (node (node (node (node (node (lf 286727) (lf 128656685744206) (lf 286727) (lf 286727)) (lf 132504104607919) (lf 9003002018649834406036) (lf 3227941)) (node (lf 113811198697607) (lf 1548349) (lf 139103053652125) (lf 3309923)) (node (lf 14698111123) (lf 127007083520135) (lf 1049465172316979368) (lf 286744)) (node (lf 89464347826477860678582280) (lf 114912858267791) (lf 16309182643) (lf 119858445107246))) (node (node (node (lf 10134610055) (lf 15369715802) (lf 10134610055) (lf 10134610055)) (lf 3825639475) (lf 53332287348809) (lf 3359035)) (node (lf 5570224147) (lf 103916399599773) (lf 1859683) (lf 3441009)) (node (lf 14832345243) (lf 13490512009) (lf 1941613) (lf 16912449560)) (node (lf 129205167055019) (lf 62128917192777) (lf 1103514964915290292) (lf 15033172022))) (node (node (node (lf 2885804043) (lf 15704342629) (lf 2885804043) (lf 2885804043)) (lf 3825655847) (lf 1558296054712647706) (lf 3457357)) (node (lf 1237015) (lf 1441187618913452080) (lf 2007269) (lf 3473785)) (node (lf 352291) (lf 99740291233316286277107722) (lf 139104396091565) (lf 10469965852)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 139104664395965) (lf 126456320278586))) (node (node (node (lf 918828891648401546) (lf 16107110512) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416614568) (lf 51133398229021) (lf 3539287)) (node (lf 10330573028832560988180) (lf 1745101) (lf 1908841) (lf 9664118800)) (node (lf 1876149) (lf 100344827939109294114947084) (lf 132506990543024) (lf 15033720928)) (node (lf 1450033) (lf 120410953375891) (lf 3514795) (lf 133053792796736)))) (node (node (node (node (lf 1204359) (lf 138552290541646) (lf 1204359) (lf 1204359)) (lf 132504104607913) (lf 1540279456911474710) (lf 3211559)) (node (lf 9346855575561) (lf 68723570860061) (lf 9298154428528259072156) (lf 3424615)) (node (lf 120409073868947) (lf 127008023044231) (lf 1630362445917470762) (lf 12482723864)) (node (lf 12416589993) (lf 114363102445710) (lf 66528306159701) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 133055537627226) (lf 13355901063) (lf 13355901063)) (lf 7852236853) (lf 66526426882073) (lf 3375425)) (node (lf 12013723795) (lf 139101174472877) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 1269903) (lf 14564270217) (lf 68726792478797) (lf 10469425180)) (node (lf 8633913991695816810658) (lf 114912858316945) (lf 1892567) (lf 15704342582))) (node (node (node (lf 80396297311661228071944203) (lf 16242221170) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1515577) (lf 121510733439131) (lf 3457359)) (node (lf 47830433718279) (lf 106115490054320) (lf 1612345848116297798) (lf 3375485)) (node (lf 1400995) (lf 120410416439435) (lf 1974385) (lf 442403)) (node (lf 3288719399) (lf 63228026200147) (lf 139104597278908) (lf 12483231802))) (node (node (node (lf 43431850270727) (lf 16912449656) (lf 43431850270727) (lf 43431850270727)) (lf 4094124059) (lf 68725987057693) (lf 3473755)) (node (lf 32437539397651) (lf 1630279) (lf 66527500755017) (lf 113259361976336)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 64329148424243) (lf 15704342563)) (node (lf 35737416605713) (lf 1089990970819895442) (lf 3211535) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 14564384967) (lf 3244331)) (node (lf 10035389090457605750792) (lf 68723570810909) (lf 193520556802136) (lf 3359083)) (node (lf 33537051025429) (lf 1646665) (lf 130307900334251) (lf 14630469656)) (node (lf 8560118009301034123400) (lf 44535523155985) (lf 68727597867061) (lf 11677925422))) (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 16443154611) (lf 123709622509781) (lf 3178821)) (node (lf 14161436819) (lf 532539) (lf 1089999767986790562) (lf 3539315)) (node (lf 1581213) (lf 58829174317131) (lf 62129722466349) (lf 113260167282716)) (node (lf 3288703019) (lf 132506252353743) (lf 1693419988130136120) (lf 16912449590))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 31339772715033) (lf 120960977617050) (lf 3342675)) (node (lf 14429642899) (lf 811075) (lf 128108608643239) (lf 3473789)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 1657386792527724592) (lf 12885426211)) (node (lf 97318524510351) (lf 50033618214931) (lf 3195139) (lf 117660629778496))) (node (node (lf 11745239183) (lf 103916399648923) (lf 139103053766869) (lf 3375457)) (node (lf 10404224881745549475850) (lf 56630687948871) (lf 66528037642281) (lf 15369109520)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 1335416)) (node (lf 62126769446929) (lf 14564368595) (lf 3473689) (lf 16107044931)))) (node (node (node (node (lf 4764852231) (lf 14362280022) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 14430036119) (lf 3162419)) (node (lf 1204243) (lf 106115557187741) (lf 15101305049) (lf 3506539)) (node (lf 10478164980977407000588) (lf 99135754527527676485877768) (lf 129758144512170) (lf 15704342552)) (node (lf 102816082665643) (lf 62128917192783) (lf 139104664576213) (lf 548918))) (node (node (node (lf 109960827576454) (lf 15033368672) (lf 109960827576454) (lf 109960827576454)) (lf 16443220149) (lf 119311374647496) (lf 3342663)) (node (lf 29139004497941) (lf 483375) (lf 958565) (lf 3375481)) (node (lf 1843393) (lf 50033081278475) (lf 132507057873069) (lf 126454307012636)) (node (lf 11879686315) (lf 132506252353681) (lf 1711436585663037532) (lf 117660227125306))) (node (node (node (lf 15944059559947) (lf 133056611369066) (lf 15944059559947) (lf 15944059559947)) (lf 66524816023577) (lf 1810525) (lf 3408215)) (node (lf 31337759301641) (lf 11953940565911115726914) (lf 15504007367) (lf 85771570872336)) (node (lf 1482921) (lf 6241755211) (lf 132507057660081) (lf 14362632278)) (node (lf 96768768688294) (lf 133605361361107) (lf 3326211) (lf 15369502784))) (node (node (lf 13892706443) (lf 103366643826858) (lf 139103053766813) (lf 3490145)) (node (lf 12550643867) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 133050571571216)) (node (lf 1384489) (lf 1504246261309063182) (lf 134706483716275) (lf 105564793733166)) (node (lf 106114751783081) (lf 16443449557) (lf 3375389) (lf 123159127523406))))) (node (node (node (node (node (lf 548871) (lf 131955220676686) (lf 548871) (lf 548871)) (lf 132503030849681) (lf 1761367) (lf 3309861)) (node (lf 13892968591) (lf 68723839311931) (lf 8265136760400524181660) (lf 3342691)) (node (lf 12550627467) (lf 127008023109831) (lf 1080992018976014504) (lf 1335320)) (node (lf 11879653543) (lf 113813078204559) (lf 1099011914909499570) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 126458467762266) (lf 11208351879) (lf 11208351879)) (lf 7852171315) (lf 66526963769431) (lf 3162431)) (node (lf 5570256915) (lf 139100906021037) (lf 63229100089443) (lf 3457393)) (node (lf 14832607389) (lf 14564335817) (lf 68727060930667) (lf 10469269532)) (node (lf 129204361715851) (lf 62128917192721) (lf 1135041811574325428) (lf 827446))) (node (node (node (lf 5033287691) (lf 15705350250) (lf 5033287691) (lf 5033287691)) (lf 3825655831) (lf 1558296054712582170) (lf 3359055)) (node (lf 30238247673875) (lf 12953559225) (lf 1892455) (lf 3506553)) (node (lf 417827) (lf 120410416455883) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 15906349229) (lf 1728595) (lf 139104127525053) (lf 128655343566906))) (node (node (node (lf 918828892453707914) (lf 138554572243056) (lf 918828892453707914) (lf 918828892453707914)) (lf 12886417576) (lf 68725718605853) (lf 3359067)) (node (lf 10330573028832560988168) (lf 1876173) (lf 66528037642343) (lf 102264245534736)) (node (lf 1026919682631073954) (lf 14027432139) (lf 132506722107568) (lf 1876131)) (node (lf 26941189365777) (lf 133605361344659) (lf 3547567) (lf 12885884992)))) (node (node (node (node (lf 1335431) (lf 119861129461846) (lf 1335431) (lf 1335431)) (lf 8855234388183685070992) (lf 1540279456911376406) (lf 3309863)) (node (lf 44531361898505) (lf 35738221977629) (lf 9298167940976408625308) (lf 3457383)) (node (lf 120409073868939) (lf 963883583378350214) (lf 1630362445917274154) (lf 12885426200)) (node (lf 11879653513) (lf 113813011087502) (lf 66528306159669) (lf 128654538260526))) (node (node (node (lf 13356032135) (lf 14630715482) (lf 13356032135) (lf 13356032135)) (lf 12416622771) (lf 53332287332377) (lf 3408193)) (node (lf 14161207443) (lf 139101174472861) (lf 133606435250403) (lf 3391859)) (node (lf 1237135) (lf 8560262142083443769480) (lf 68726792478765) (lf 102265050841116)) (node (lf 8633859947400709554314) (lf 123709085573321) (lf 16242229462) (lf 16107044918))) (node (node (node (lf 13624254603) (lf 1876088) (lf 13624254603) (lf 13624254603)) (lf 31339772813337) (lf 121510733373595) (lf 3490127)) (node (lf 47832447000599) (lf 581699) (lf 1612345848116297766) (lf 3391869)) (node (lf 1466531) (lf 129206509461643) (lf 62129722695729) (lf 1335350)) (node (lf 3154436111) (lf 50033483997203) (lf 139104060407996) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 3959840795) (lf 123709890978005) (lf 3490139)) (node (lf 50029725442067) (lf 47834058006599) (lf 66527500754985) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 1666395641519816786) (lf 15704809578)) (node (lf 62125695672337) (lf 1744981) (lf 3375377) (lf 14630469699)))) (node (node (node (node (lf 89070240874630) (lf 128657222615126) (lf 89070240874630) (lf 89070240874630)) (lf 92487031319405306755432466) (lf 14564384919) (lf 3309867)) (node (lf 10035389090457605734408) (lf 68723570745373) (lf 193520556802128) (lf 3391851)) (node (lf 51129237069845) (lf 7047028807) (lf 130307900137643) (lf 15033171992)) (node (lf 1400875) (lf 53331750412361) (lf 68727329169461) (lf 138550143057966))) (node (node (node (lf 22541666230281) (lf 128657893703776) (lf 22541666230281) (lf 22541666230281)) (lf 12685090997) (lf 123709622509769) (lf 3293509)) (node (lf 7748434236364146507923) (lf 532535) (lf 827491) (lf 3309941)) (node (lf 1843357) (lf 58829979623499) (lf 68726792233005) (lf 117658213859356)) (node (lf 4094009387) (lf 123709085573265) (lf 1693419987324829752) (lf 105565599039546))) (node (node (node (lf 11476885643) (lf 15436021862) (lf 11476885643) (lf 11476885643)) (lf 66524279136281) (lf 120960977551514) (lf 3391829)) (node (lf 14429642887) (lf 630857) (lf 15638257863) (lf 3506557)) (node (lf 1417379) (lf 1053962173263995018) (lf 1657386792259289136) (lf 12886237248)) (node (lf 97318524477583) (lf 63227757748243) (lf 3227907) (lf 119859653066816))) (node (node (lf 13892722831) (lf 103916399583387) (lf 121510733455517) (lf 3408225)) (node (lf 10404369013426299748362) (lf 47834057990151) (lf 62129453998121) (lf 126453501706256)) (node (lf 783718705347707014) (lf 1695823) (lf 16443662563) (lf 16912769148)) (node (lf 106114751783085) (lf 14832804051) (lf 3522841) (lf 16241279043)))) (node (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 837768498751226002) (lf 972895731106496662) (lf 3277107)) (node (lf 5570207763) (lf 139101174472891) (lf 15101305041) (lf 3285391)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 129758144315562) (lf 16107044888)) (node (lf 129204361732267) (lf 53331750412305) (lf 139104664576181) (lf 13825065014))) (node (node (node (lf 109962438246537) (lf 138553498501216) (lf 109962438246537) (lf 109962438246537)) (lf 9002857885867424759956) (lf 123159866687688) (lf 3424585)) (node (lf 46731190542357) (lf 450607) (lf 1876195) (lf 3408249)) (node (lf 12953297041) (lf 58829174300683) (lf 139104127639757) (lf 128653330300956)) (node (lf 12684992683) (lf 8265082710607389065360) (lf 1711436585663037500) (lf 119859250413626))) (node (node (node (lf 24740957921293) (lf 15704457322) (lf 24740957921293) (lf 24740957921293)) (lf 66524279021593) (lf 68725987057755) (lf 3424599)) (node (lf 48929945346057) (lf 1679561) (lf 15504007335) (lf 9663963152)) (node (lf 1876137) (lf 7315497035) (lf 132506789224625) (lf 14630469667)) (node (lf 96768768688270) (lf 120410819158163) (lf 3350935) (lf 126456722931776))) (node (node (lf 113811198697611) (lf 103366643826842) (lf 139103322218709) (lf 3514795)) (node (lf 14698127515) (lf 118211393167559) (lf 132506789404873) (lf 9664659472)) (node (lf 3825541159) (lf 1504246261309030414) (lf 134706483585203) (lf 11677491246)) (node (lf 97318524493969) (lf 14564368533) (lf 3522845) (lf 13825253454))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133054732320846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751766673) (lf 47834326425623) (lf 3326245)) (node (lf 7600842263877932630150) (lf 33539064504349) (lf 9298167940976811344028) (lf 3359079)) (node (lf 14698111115) (lf 118211393151111) (lf 1925227) (lf 11677319192)) (node (lf 12416524455) (lf 114363102478534) (lf 2007157) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 128657491050586) (lf 13355835527) (lf 13355835527)) (lf 7852204085) (lf 53332287348761) (lf 3277119)) (node (lf 10134659219) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 62129722712141) (lf 10940022812)) (node (lf 129205167022219) (lf 123709085573325) (lf 1990887) (lf 1876022))) (node (node (node (lf 5033385995) (lf 16107044965) (lf 5033385995) (lf 5033385995)) (lf 3691307031) (lf 1558295504352788506) (lf 3408207)) (node (lf 47830433718291) (lf 12953559217) (lf 57731273482311) (lf 3187075)) (node (lf 811043) (lf 129206509478091) (lf 9298226494919463764140) (lf 11677319203)) (node (lf 1433647) (lf 50033618231379) (lf 139104597410012) (lf 131953878499386))) (node (node (node (lf 1171471) (lf 16241328242) (lf 1171471) (lf 1171471)) (lf 1531963) (lf 53332555767837) (lf 3391835)) (node (lf 10330573028832560971784) (lf 1876181) (lf 62129454243913) (lf 105562780467216)) (node (lf 1368103) (lf 14832738507) (lf 1990771) (lf 15435874339)) (node (lf 62126769446959) (lf 981902380739747986) (lf 3383707) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 3522857)) (node (lf 26939175837705) (lf 35738221912093) (lf 1843297) (lf 3506535)) (node (lf 8043618171440365453450) (lf 1035941177416278150) (lf 1630361895557480490) (lf 13825064984)) (node (lf 15637815465) (lf 1712209) (lf 68727329415253) (lf 131953073193006))) (node (node (node (lf 7305658333200028598407) (lf 138553095848026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058227) (lf 53332287234073) (lf 3522881)) (node (lf 12013756563) (lf 9298010295745849426076) (lf 1053968771944571042) (lf 3424627)) (node (lf 10335993998) (lf 1663051) (lf 68727060930637) (lf 105563585773596)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 1693419988130267224) (lf 16241279030))) (node (node (node (lf 10403045515) (lf 16913309820) (lf 10403045515) (lf 10403045515)) (lf 35737953558553) (lf 120410684874907) (lf 3539279)) (node (lf 47832446984211) (lf 614467) (lf 1612345848116068390) (lf 3416479)) (node (lf 1859747) (lf 129207314768011) (lf 1657386792527921232) (lf 12482723875)) (node (lf 11142049619144025096206) (lf 63227623530515) (lf 3162371) (lf 12885450816))) (node (node (lf 9961448974183116652550) (lf 11584825526706189451290) (lf 123709890977997) (lf 3539291)) (node (lf 50029725442059) (lf 56630151028807) (lf 57731273269289) (lf 119856431841296)) (node (lf 96218610196615) (lf 15906513101) (lf 1666395641519816754) (lf 16107462768)) (node (lf 35737416572945) (lf 7852433491) (lf 3490065) (lf 15033172035)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 102816485367955) (lf 14430134471) (lf 3326251)) (node (lf 14027202705) (lf 106115557187765) (lf 193520556769360) (lf 3441003)) (node (lf 51129237069837) (lf 4899528713) (lf 129207851638955) (lf 1875992)) (node (lf 90067113590792198824411146) (lf 62127843434569) (lf 112434528969722038816768052) (lf 12482723894))) (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 16443187381) (lf 1008925627905638600) (lf 3342661)) (node (lf 1220629) (lf 532527) (lf 860261) (lf 3342709)) (node (lf 1581201) (lf 50032947060747) (lf 139104396091627) (lf 119857237147676)) (node (lf 7315234859) (lf 132506252353741) (lf 2072701) (lf 12482797626))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 66524279119897) (lf 990912328639266970) (lf 3424597)) (node (lf 117657878806662) (lf 696393) (lf 15638257831) (lf 3383707)) (node (lf 1482915) (lf 1053962173398212746) (lf 132507057856721) (lf 13825064995)) (node (lf 96218744414351) (lf 63228026183699) (lf 3260675) (lf 123158187999296))) (node (node (lf 113811198713999) (lf 102816351084699) (lf 139103053766861) (lf 3440993)) (node (lf 10537361555) (lf 56630151012359) (lf 108807456308923179341512744) (lf 128652524994576)) (node (lf 1035920284480454790) (lf 43435743043599) (lf 16443662547) (lf 11677384750)) (node (lf 97318524526737) (lf 16443416787) (lf 3244315) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 123159932829786) (lf 4764917767) (lf 4764917767)) (lf 1089970077883973778) (lf 1777753) (lf 3309875)) (node (lf 1812127763) (lf 103916399665309) (lf 15101272273) (lf 3375473)) (node (lf 10478164998020038606860) (lf 14564270279) (lf 1062978719843958954) (lf 16241279000)) (node (lf 129205167038635) (lf 62127843434513) (lf 134706483601589) (lf 14362001462))) (node (node (node (lf 5033271307) (lf 15435874405) (lf 5033271307) (lf 5033271307)) (lf 3825655859) (lf 1794139) (lf 3342667)) (node (lf 116558702747794) (lf 1432179869768663086) (lf 1908965) (lf 3424633)) (node (lf 123158188490896) (lf 58829979607051) (lf 139104127639725) (lf 131951865233436)) (node (lf 15906218155) (lf 8855446076609906966672) (lf 1711436585662906428) (lf 123157785346106))) (node (node (node (lf 42333143965709) (lf 138554169589866) (lf 42333143965709) (lf 42333143965709)) (lf 105565532881064) (lf 53332555816989) (lf 3473751)) (node (lf 10330428896601853558792) (lf 1745097) (lf 15503777959) (lf 10939924496)) (node (lf 1482925) (lf 5167996941) (lf 132506990739664) (lf 14631067738)) (node (lf 96768768655502) (lf 133604958691475) (lf 3449251) (lf 128655746220096))) (node (node (lf 11745222791) (lf 103366643761306) (lf 139103322218701) (lf 3539297)) (node (lf 120407060603027) (lf 127007486189767) (lf 132506789404841) (lf 138548129792016)) (node (lf 7046832169) (lf 1504245711217672206) (lf 16309313747) (lf 113261375242286)) (node (lf 132503030849705) (lf 16443482325) (lf 3178789) (lf 15369617486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b60f481f30ef5 0x21b437081e70dcd 0x21b61cd837883cf 0xe22437c32505d1) (w 0x1552438c38d063a 0x1b5c34341e783ce 0x1c6243ac62b10e7 0x10c438e48778862)) (q (w 0x18ba431c863106e 0x21dc419462f8bca 0x3a413e487790aa 0x21ee36086be90f3) (w 0x1afc43ec6c10d45 0xadc15a877690ff 0x220e36086769103 0x221e24b88858d7e))) (q (q (w 0x13942d748898b66 0x223636b86ba9117 0x188a447c8730d75 0x178434646238dae) (w 0x224e21887109123 0x22561c5836510dd 0xba244bc6d70d3d 0x1b121d5c3ab0762)) (q (w 0x19f42f745e38bc6 0x22660d181e08bdf 0x9fa44dc42b0e29 0x117c39f489d81d2) (w 0xbac1c6473f9052 0x22861d28496913f 0x228e15982b50f2d 0x79a44ac8950719)))) (q (q (q (w 0x109444941e789ca 0x86c00a48a5892e 0x1b1c30d48a7829a 0xc8426c85028c37) (w 0x153c44b868689b3 0x16d443f85508d0f 0xba2454c52509ca 0x22ae18e830f0752)) (q (w 0x22b60de81bf0b91 0x1f543eb84710fcd 0x22c629b855e915f 0x1f32459c5370a31) (w 0x1ed245ac7e70536 0xab645a82ad054e 0x22d636686cf0ce9 0x1e7245bc75b0029))) (q (q (w 0x5245cc777010a 0x22ee3bb874d00f2 0x19ea365c5e70d95 0x1a9c32548bd8cfa) (w 0x22fe33e864c8c97 0x19cc460c6d70cc9 0x1d7e3af80149187 0x52462c7750029)) (q (w 0x1d8c00a48c78eaa 0x1d463a880148ec7 0x181c16d85dd0c6d 0x11fc23e82e89193) (w 0x1e0c04287f89197 0x233e1d382e8919b 0x52468c7db0fa2 0x41c00a47658eca))))) (q (q (q (q (w 0x178c2d948d38206 0x130426185c68bc7 0x235e360865c91ab 0x1aec46cc6d70cb1) (w 0x23762d9840d11b7 0xba42d1836f0b8d 0x1d363a6801491bf 0x19822f2c5e50c31)) (q (w 0x235c32445e38bc6 0x1e7c128881a8c33 0x11dc17448e18fa6 0x1e7c21287b088ef) (w 0x236433948e38f46 0x239e36786cc91cb 0x592474c085025d 0x1d6c3c0829703f6))) (q (q (w 0x23ae0e087bb1022 0x592476c08503b9 0xb6a3adc8110eb6 0x130c2e448ef8c66) (w 0x1dd40b248f18982 0x17743034775909e 0x2b422945dd82a6 0x23ce14e827c8c0f)) (q (w 0x1dfa47ac109025d 0x1d7a47bc07b00f2 0x23e608481050202 0x4ba47dc1a303b5) (w 0x23fe08288fd80f2 0x214480c2bd0ef5 0x22e2481c7d10f32 0x240e48182b7056a)))) (q (q (q (w 0x241608281010029 0x1e8a483c1a30a39 0xb2a484c7d7056a 0x22d424c490b8406) (w 0x1b2e3658644921b 0x19cc487c6d70c89 0x199a489c37d1223 0x245632d86678d9e)) (q (w 0x1b0432449178886 0x246e1a584509233 0x247642983d11049 0x5248fc7490029) (w 0x129441a47598eb2 0x248e0d081dc9243 0x22ac2b2492580fa 0x158419385029157))) (q (q (w 0xca42b249278ac6 0xd941e14929864a 0x24ae1c5838d064a 0x1e4a2f0c5e10d49) (w 0x207a496c781084a 0x24be39c883d08ca 0x24c60de81c50a39 0x24ce16f82e30785)) (q (w 0x1a4a49ac5890b65 0x21fc2da49378dae 0xb1411a82609273 0x56c130493b84fa) (w 0x57c131426184ca 0xf1422c426582b2 0x1b04357493d865e 0xe341b283548d5f)))))) (q (q (q (q (q (w 0x250644b8692927f 0x1582355c6d70d55 0xdbc2a349438a46 0x5740c885650ac2) (w 0x11641b38352928b 0x2526042894788a6 0x4ba4a5c1c7119a 0xc1c1c6494d81ae)) (q (w 0x25464428498929f 0x14324a9c6bb0b69 0x1b424aac5531282 0x177e35f85bf0bbe) (w 0x1b4606a80d30029 0x255e37d85a90dd9 0x12fc19084d50a05 0x256e260854692b3))) (q (q (w 0x25762b285610752 0x257e116823504f9 0x227a4b0c8e70d79 0x6f40d6489f865e) (w 0x173a4b1c27d0502 0x1c2ff89658d8e 0x162c2d9496782a6 0x25ae21885b292d3)) (q (w 0x252a356c6cf0d59 0x1fc3ac810307c6 0x233647b88cd0efe 0x1c5247bc5670b59) (w 0x206a4a5c83b04aa 0x25be42a896d8b56 0x219e43385a91035 0x25c63cf85a90f5d)))) (q (q (q (w 0x1a4b9c25b0e11 0x35a2e7c5d10b9e 0xb2a2e8c009001e 0x6b44bac2990376) (w 0x1a4c28549778362 0x1a4c28649798bce 0x1a8647386a08d27 0x1a4a4bdc5d1025d)) (q (w 0xac1c545e78bce 0x40c303812e8d27 0x25f6083897a8c0f 0x6ba4bfc5890ae1) (w 0x7840ef89818376 0x5240a581e09307 0x1c824c1c983130b 0x1dea127c24f04a2))) (q (q (w 0x114a128c77704a2 0xebc17449878212 0x262e2c485be9313 0x25444c6c25512d5) (w 0x30c09749518862 0x53c25e84b0931f 0x15402b85209323 0x26561a4838c9327)) (q (w 0x16a441d85891071 0x158c19383bc932f 0x14c29049998ac2 0x22142da499b80a2) (w 0x15524cfc499133b 0x16d24d0c3a503d2 0x14dc28d49a389ca 0x225e44b8644934b))))) (q (q (q (q (w 0x7724d3c5870b8d 0x63401e49a98346 0xcae209802f0656 0x1c4249cc9390aa9) (w 0x11cc23b49ab84aa 0x26b6469845888ef 0x22b24d7c3e308b1 0x168a4d8c15f0b46)) (q (w 0x148c4d349b387f6 0x26c40d649a78ada 0x26d608584529363 0x105c17e84771235) (w 0x1a6220bc34b071a 0x70c0ee491b8d4e 0x7040ee49b7837e 0x26dc2e689b9837a))) (q (q (w 0x26ee0c281dc936f 0x7840c2802902ed 0x1b3c34a49bd83ba 0x4bc20c84588d2b) (w 0x148c2c385c88833 0x11cc1ed8450937f 0x15de2bb85c69383 0x172c2c2822f0439)) (q (w 0x27161fb83e89387 0x15124e3c3af0715 0x129443349c98ab6 0x148c2e6486792de) (w 0x272e084828092df 0x157a4e6c5230a11 0xffc2e649cf8a46 0xe94272899e93a3)))) (q (q (q (w 0x274e1d984a0933f 0x27560408085123d 0x258a4ebc4e30b69 0x172a4b1c2810296) (w 0xc840c949d9853a 0x14942e043238646 0x277612a87e493b7 0x1f9a4efc8d90d3d)) (q (w 0x4ba4f0c5230b9a 0x154a4f1c0810052 0xeb446849e58a4a 0x11bc17448d18fa2) (w 0x27a6042838893cf 0x22362d9888d0c89 0x114a4f5c36708a5 0x40c09749ed8936))) (q (q (w 0x158c0c7850293df 0x10d417449f18abe 0x112420e89f38866 0x4ac22949f586ce) (w 0x11b44f349f593ea 0x27de21585b293cf 0x1d5436849f98b12 0x1d564d385088da3)) (q (w 0x233a4d3c1a503c1 0x2141c643ad875a 0x27ee1d98386919f 0x18ca382c7050029) (w 0x259616d800712ca 0x2e44fec0370066 0x27fe07180e5017a 0x28062e1823b0b49))))))) (q (q (q (q (q (q (w 0x9fa1dcc3b905d1 0x23240a94a038532 0x28161fd85c69193 0xac2191c3230621) (w 0x12ba2e1c5c30476 0xe417444af897a 0xc7c186403982ba 0x121c1718488940f)) (q (w 0x122633e86a8890f 0x1162504c5cb0f29 0x97407249eb93d6 0x16ac2584a0b806a) (w 0xcec4b244b18b52 0x15c1a94a0d8662 0x151a507c45308a2 0x42413e454786e2))) (q (q (w 0x284e15d87971423 0x124250ac20b0ac1 0x28661bd8a179222 0x14942844a1b8736) (w 0x10344728496943b 0xf4c1e38964943f 0xede1db83b89443 0x15942af81c30a8d)) (q (w 0x288e02c83528773 0x1a6634c86a70cd5 0x289619c850f0882 0x289e119823b04f5) (w 0x221e21888870b69 0x11742224a2989ca 0x26ee4dd81e09457 0x28b602b804f0711)))) (q (q (q (w 0x28be22188c30925 0xd042ed86290c7d 0x122433d4341800e 0x139c1d1854e8913) (w 0x28ce48883789463 0x14dc3ca4a35892e 0x28e60668706946f 0x124a51bca370f1d)) (q (w 0x153a441c65d1106 0x10c42494a3b8736 0x1a0c25584ca947b 0xa0c0938728947f) (w 0x29062dd85bd08ca 0x290e45381bf0351 0x117c3ca82a70e51 0x116c22e8a0908ba))) (q (q (w 0x291621887069413 0x124a31bc63705b5 0x291e36686cf0cea 0x166c3ca845d0b76) (w 0xe6c51b4a498b0e 0x28de249849708ba 0x91e26882470819 0x19f436b868f0cb2)) (q (w 0x1c1a525c67b0ce6 0x128c2904a4d8856 0x1af44c68706949f 0x11742dd86cd0d9e) (w 0x6fc5274a518a46 0x294e1c784a0949f 0x1394265888f0b69 0x4ba447c78b0f1e))))) (q (q (q (q (w 0x1a1c2654a5580f6 0x295e33e86d48d0f 0x117424888b50b75 0x29662c3859b0f2a) (w 0x160429080511485 0x1ca4099877a9487 0x9ec3bc828b050a 0x19f436a85c10506)) (q (w 0x1e5422e84910cf6 0x144c03a83c30a6e 0x24b452c8a430b0a 0xb8c2918749091e) (w 0xc441c3838f071a 0x15240df8520850b 0x2966171859b0aea 0x1ddc52dc2550e0d))) (q (q (w 0x297452685b494bb 0x298612a85b494bf 0x1a9435386c314bd 0x1e3c27286a58a9e) (w 0x1e4c142878513f6 0x1e041888387071e 0x1e0c3c585230b52 0x13941cd8686850b)) (q (w 0x297e33e86608d87 0x1de4531c1a7114d 0x1ddc2c285210572 0x1de4482828094cb) (w 0x299e2c085130572 0x24b4524877714ca 0x64a524c5230e92 0x59409d82610076)))) (q (q (q (w 0x14ec2ab855b0776 0xfec1ff8a590942 0xeee3c487490b3e 0x9c410e800f0351) (w 0x152446585cb045e 0x8762c28521037e 0x8742518a5b111d 0x1ddc17187890e92)) (q (w 0x3c4c9894c843b 0x14845218a630352 0x87429d8a670b0a 0x1e143c982f30776) (w 0x1dfc2d487811492 0x1ddc3c58783050a 0x1e4c526874902f2 0x1d244d685a90f02))) (q (q (w 0x1e542c38a50843b 0x21fc2a742858b36 0x1e2c3c784e51116 0x193452b8a408777) (w 0xbcc1bc8993009a 0xeec1d9877f06a2 0xa143c284a1071e 0xcbc3c582e30a46)) (q (w 0x1e4c3c087770a22 0xfec2c385a90f06 0x166c3ca83ff0802 0x1e4c2d48781149a) (w 0xae414e87788777 0xae43bc45578ef6 0x253243fc8a70c9b 0x21fc007899300a6)))))) (q (q (q (q (q (w 0x16142d487770a22 0x253610e85110776 0x1dea310c6310c41 0x234a4d6c8810276) (w 0x21fc2c248d38e92 0x234c229487f87fe 0x1ddc4a6834f10fe 0xe1a10ec21d0a22)) (q (w 0xe321a7c389004e 0x124452582eb13aa 0x2c004834f071e 0xe34175868690ff) (w 0xd3c1c783c300e2 0xbcc361468789ca 0x1e143c786870efe 0x1b0e1a7877e8d0f))) (q (q (w 0xa163c182850f25 0x10ac066825511b9 0x274c3bf82f30e0e 0xeec52c82850f0a) (w 0x1e043bb878b0f12 0xfec2c387930b52 0x424326428587fe 0x1034353865e8777)) (q (w 0x23761dd845291a7 0xa163bb83ff050a 0x153c4a6c4890921 0xe3c1cd86c29483) (w 0x6fc0d48a091482 0x1a1c27284a30a42 0x1e2c29187490f1e 0xe32361c7850012)))) (q (q (q (w 0x9dc4ea812f0056 0x128c2c285210352 0x2c004874910fe 0x6441de85649487) (w 0x1dec10582cb026e 0x86413881651102 0x1d242c085210352 0x292629d80090f12)) (q (w 0x16142518a4b146d 0x290c3bf82f31492 0x117429d87770f16 0x24b436185370f2a) (w 0x16a43c08793050a 0x1e0c3c282e3043a 0x223c09b82508d87 0x19c417586830956))) (q (q (w 0xb6c03886350716 0xe8c1d283a10dc2 0x1e1c3a3877d071e 0x1e52038c78f0a0e) (w 0x116c22e8a091386 0x139452049c38e92 0x1e2c291878f00e2 0x28ac141889c80e3)) (q (w 0x1b5c36a86650b82 0x124c33d86730cfa 0x19342d4892d0f06 0x270c03885370f2a) (w 0xcbc288851506a2 0x159c3c2892d0d86 0x241f682e30a46 0xa143c987770016))))) (q (q (q (q (w 0x14462d48783043a 0x91e32d8689048d 0x1522288c9ad0a21 0x148c3c48687149e) (w 0x9dc0d446878f16 0x1de20d4c5810a42 0x1b0e141828b04f6 0x19ec33e86d50b81)) (q (w 0xd3c1c78491113b 0x91a4e1c45108b6 0xbcc2e086cd0d9e 0x144c36189c30efe) (w 0x14ec0d485850946 0x1ca43c2892d0d0e 0x116c23a846d0f2a 0x1d2422c84511382))) (q (q (w 0x243c582e30a46 0x1e4c2d487810eee 0x6a6288821d050a 0x1c1c06688830819) (w 0x1ddc084845308b6 0x1e043bb892d0c9a 0x1e1423688dc843b 0xd243bf82f3043a)) (q (w 0x1ddc3c085110352 0x6a62d3878b0b52 0x8761c3834f0621 0x1174496839b1481) (w 0xa1621d84a0848f 0x1dfc27282470f0a 0x114410e87930f06 0xda4291878b0b52)))) (q (q (q (w 0x14e43c7836f06e2 0x6a4174853d0f2a 0x12520d4c5a70f12 0x277c20442479186) (w 0xd3e1cd82f30a9e 0x196436b8673146d 0x11b63bf82f30812 0x13941a780710efd)) (q (w 0x1c6291878b0f1e 0x14461b8836f0941 0xb6c34086c70c65 0x132c1cb85910956) (w 0x1aec347854f1116 0x198436b867d0d3e 0xbcc27284090cb2 0x18d433886b4872f))) (q (q (w 0xe8411382db0b32 0x28c42a785af0b6a 0x89e272869f0d76 0x153a1d0c4e50995) (w 0x10241c8865d10fa 0x293427282f3072e 0x19dc46b840a8723 0x18ce1978520872f)) (q (w 0x1242330c6a10b75 0x1a0636b838f0ce6 0x8743ca83910efd 0x1df41b4853d06de) (w 0x148c28387870e8e 0x1e3c3c987810f16 0x117403880148723 0x14fc2908795069a)))))))) (q (q (q (q (q (q (q (w 0x102a038c749037e 0x1b5c32c86879472 0x1c42a485b7044e 0x1df4496834f0efe) (w 0x1ddc29187890f0e 0x1e4c3c784e50f02 0xe3c35240718f16 0x1e0c03887850942)) (q (w 0xf7c1ed83f307ea 0x13941c882e907da 0x148c2b387890f1e 0x1e2c0d4857f078a) (w 0x1e4c2d487810b4e 0xe3c197821c80e3 0x19cc33484910882 0x196432e86d70d82))) (q (q (w 0x11743c087770d0e 0x1e043c5892d08da 0x89c4d68784844f 0x1e5417483db0f06) (w 0x16a403885370a72 0x1e240d483c50b4e 0x139c3388a3e80e3 0x640038a210bb2)) (q (w 0x1024206833b07a6 0x191432c886d06fa 0x19cc33e86d70d1e 0xe6c17984910cf6) (w 0x89e47284908353 0x18d416d434f881a 0xe4644285ae85b7 0x11b61bd89110929)))) (q (q (q (w 0x741e983c71419 0x13441bc840909d6 0x1a3c32286590996 0x19ec339867d0dae) (w 0x761798491069e 0x19b229cc913092d 0x43422c457f8cfa 0x196650b886c8c6b)) (q (w 0x8741c680750785 0x146402c83508cbb 0x19dc249466d8a36 0xe843c7468788ba) (w 0x246434546a58f16 0x166c23e85c68d17 0x11742e387948d87 0x1df400e86cd88b6))) (q (q (w 0x59243ec7870e8e 0x237650a85610412 0x234a489c2830595 0x1a94447868d048a) (w 0x1a96251887c8d1b 0x10fc3bf866d0736 0xac1e1838a911f 0x86c4ea812f026e)) (q (w 0x161402c8a6304ee 0xe2a469c51b0a32 0x28ac04086650d02 0x145c14080e9120a) (w 0x1a34175865d065e 0x1de446984a30b02 0x1d2444082b90ef6 0x24b43c7888f0eee))))) (q (q (q (q (w 0x16a43c0879305c6 0x1e1422e80710f16 0x22042ab465d935a 0x155e3ca85c90eee) (w 0x19b232ec0710cba 0x199621f877f0d4a 0x1a0607d829b04f9 0x1b142da82430999)) (q (w 0x21fc48242438d1e 0xa5c13d827d0a2e 0x158450a820902ca 0x128c2c0824309c6) (w 0x1e4c3c087890e92 0x22043bd85a9125a 0x1a363bb82b90ef2 0x285410581910595))) (q (q (w 0x67c138821902ca 0x1de4346851b0b0a 0x1d2444082b90ef6 0x1dda346c7770f12) (w 0x19f434646a59472 0x199422e84910cf6 0x1e2c3c082e3071e 0x24b432e878913e2)) (q (w 0x1e4c4d687850b52 0x155e038855700e2 0x1dfc179839b0cb1 0x114c197834908b6) (w 0x1e2c3c783bb08b2 0x1e1449687810eee 0x155c3c185a9135a 0x12441798a328cb3)))) (q (q (q (w 0xcbc1a4845b0efe 0xe3c1dd845908a6 0x155c3c1865913e2 0x1e244d68785125a) (w 0x1e043bb878b00e2 0x19f412145578b52 0xe3c25184910cf6 0x1dfc1a3821d0a32)) (q (w 0x1d1c3be86cd0352 0xd643c085070f0e 0x6a63c5878f09ca 0x6a43c183bb13d5) (w 0x128c43e87828353 0xdb43bf851908a2 0x27c41c783a906ca 0x26b43c2892d0352))) (q (q (w 0x159c3c4855705d2 0x1e043bb878b00e2 0x79a0d4c7930b52 0x1e3c3c583b50276) (w 0xbcc1bc41e7871e 0x1a8c0f3877f076b 0x16c435f86c10c92 0xffc250838f14ba)) (q (w 0x1e3c272858707f6 0xd9414241e78f16 0x1e240f382e906ce 0x146419787930f02) (w 0x1c42d481a90aea 0x2934446837883cf 0xecc3bf82f314ba 0x1e240f389f1071e)))))) (q (q (q (q (q (w 0x161c3c987810f16 0x6a42ba8519065e 0x21b20f3c0710b52 0x1a1c3ca428585e6) (w 0xd2417487830b36 0x1924142877f068e 0x1e2444586bf0d82 0x1242142c32f0b0e)) (q (w 0x3f4339872908d6 0x114c1bc86450dae 0xcbc3bf835105e6 0x138c46e82508923) (w 0x1b0435f85af0b66 0x12441a487830d0e 0x167c2cd83ff0f2a 0x27c41c7836505d2))) (q (q (w 0x1e1449682850f1e 0x146c28c805903ce 0x1d240d485870aea 0x1e043c580710f12) (w 0x16ba038c5a90f26 0x169c03841a989c6 0x21e043812e80e3 0x5d20f3c14f095d)) (q (w 0x5240bc41758292 0x94626185a282f3 0x87a142c14f0965 0x52c0d5421f829a) (w 0x6be0a581ae8357 0x5da0d6c14b0359 0x12fc26c41778292 0x12be26185a08923)))) (q (q (q (w 0x6c2259c4c30b49 0x13042a241b18296 0x140625f850089b3 0x1522282c4bf0a09) (w 0x12fc28145458982 0x152603d89d48a07 0x26022abc4c31365 0xffc500459f8296)) (q (w 0x12c60a784b08b43 0x6621ddc2bd0775 0x12dc27b41998286 0x166625d859889ef) (w 0x13e21a1c2cf0685 0x12dc27d44f9896e 0x165e25d859689f7 0x84a10ac1450429))) (q (q (w 0x5040b54145828a 0x84e16883d882d7 0x5b20cbc143032d 0xb3417d41418282) (w 0xbee0a384a882db 0x12aa1ecc147094d 0x13044e444a7828e 0x12ae03c89a68953)) (q (w 0x25da2d1c9ab1035 0x26144de45a58296 0x1ee03d897c8c8b 0xcaa1a0c2cf0681) (w 0xb3c506432b882a 0x19761688a208cb3 0x237a332c14b1361 0x109400e467b91aa))))) (q (q (q (q (w 0x17662ec8006803b 0x1a2edc5db000d 0x175400345d38ba6 0x1e2eb80068bab) (w 0x54a025c5e90095 0x18040a945d78bfe 0x17fe30181528bd3 0x60a0a9c60502a5)) (q (w 0x189c15f41838c1e 0xafe31282be8c03 0xd8a18dc63d0635 0x19041b146038c86) (w 0x181632a83f086c7 0xd8a1f8c65707e1 0x1b3c30243638d9e 0xc6e360831a8c0b))) (q (q (w 0x180a1f8c6c107e1 0x1b5c02546038d4e 0x17c631885f08097 0x17f22fac6310be9) (w 0x18c40c145fd8c62 0x182636386088307 0xafa307c6c70c21 0x1b242e942bf8d8e)) (q (w 0x17a636485e88ba7 0x17fa2eac6b90ba9 0x1a7431c45ff8d72 0x1e34e80068c23) (w 0x1762312c6710ca1 0x19c416d45d98ce2 0x185e314861685b7 0x522edc6290bb5)))) (q (q (q (w 0x55c00a41498292 0x53e0a7801482af 0x520a5c14b0029 0x55400a414d829a) (w 0x189e3b4801482ab 0x52314c7710029 0x1c9c00a46318ede 0x18f63b980148c73)) (q (w 0x52320c76d0029 0x340b240158dbe 0x460088164801b 0xbea009c01302c9) (w 0xb4c1ec416585a6 0xf6616984a685f7 0xbea0b2c4b502c9 0x12d41ec42fb896a))) (q (q (w 0xa1625e828487b3 0x1682248c1890921 0xdbc25444a78986 0x130e15e8a128953) (w 0x5222d0c2eb070d 0xce41da4643805a 0x19463338646876b 0x70c0ac85030ac9)) (q (w 0x195e4f8865592b6 0x532338c2b90eed 0x158a33ec011001a 0x13b4464468786e2) (w 0x1540d6468d89d6 0x3c05889628d3b 0x1ae646d840a8d4f 0x21ec2da46bf8b66))))))) (q (q (q (q (q (q (w 0x1b1e30c837e8d83 0x111a364c54113e1 0x14c1aa46cd922a 0x256a367c38b070e) (w 0x1b5e2af85650386 0x1b7e2e581c509b1 0x1a12393c0ad07cd 0x1440d647498bb6)) (q (w 0x9fc51688a68ed3 0x4c006891e8edb 0x2c087476f8022 0x1dce14e85cc8ee3) (w 0x21b603582f706f9 0x110243ec3d70cb1 0x2454205487f8ca2 0x33435f488d8886))) (q (q (w 0x9ec080821e8d7f 0x19c43bc488f84fe 0x24188838a8ce3 0xde2469c35500a6) (w 0x146246ac54f112e 0xfdc2e548dd8a46 0x2416066840a91bf 0x1afa48cc0250291)) (q (w 0x177c2d946bf84aa 0x162423282910bbf 0x18bc14182c292ef 0x17a434884f692fb) (w 0x17a63a482fa89ef 0x1e523a4c10908a9 0x14bc46449818b12 0x14b446449858a62)))) (q (q (q (w 0x239c2de49a78a56 0x26b6292854e9357 0x158236fc6df0b8d 0x8ec12849b18a76) (w 0x26ce108827c8477 0x17324dec5f513fd 0x1dba11dc5c70476 0x120c174476f8f12)) (q (w 0xfe450244818902 0x16ea4e0c23b0907 0x16ac4f849c38a4a 0x275652287929393) (w 0x16bc2dd84e3139d 0xc8418e855e939f 0x158c193856093bf 0x28162d487909403))) (q (q (w 0x1e44504c5a70f15 0xd841ad8378941b 0x284e0b584d086c3 0xde402280190bb5) (w 0x9043bb401986fa 0x194a510c5710816 0x103405182130032 0xda41a940a38812)) (q (w 0xba41ed8070945b 0x9040a24a318f12 0x28ce45e84968483 0xdf41bc80450685) (w 0xd0e2c48a04808b 0x270a502ca470b7d 0x8cc12849c38b12 0x5063068140946f))))) (q (q (q (q (w 0x9f2306c29d04fd 0x124a2bec5cb0afa 0x8bc10f4397872e 0x28fe140827f1473) (w 0x22c619283291161 0x290622a80b107d1 0x1a9a521c2f30811 0x67c13f46a78166)) (q (w 0x150411d419f8532 0x29261a98454948b 0x283c1f4800f0162 0x11545118280941f) (w 0x177435b4a238212 0x11e423a82e89497 0xa2c44e849488eb 0xcbc3aa447988d6))) (q (q (w 0x1d562298455078a 0x21be1fc836d10dd 0x1732520ca4108a1 0x65a526c53f054a) (w 0x21f2307c5d70c1e 0x230c222487d8796 0xf445214a4f8926 0x295e230896494a3)) (q (w 0x79a52cc38f0ac5 0x22f434d4a5b8b4e 0x10de171843694bb 0x2822531c36d05d1) (w 0x150c2e44a0985e6 0x299e14c82ca94cb 0x1682534c1330e51 0x23042048441065e)))) (q (q (q (w 0xd1452045a191b2 0x18ec16a816c9483 0x11c04f85db0682 0x10242208443003e) (w 0x14fc2e4409f8816 0x18ee21389048683 0x154a482c3a50929 0x14f411d4a6b8912)) (q (w 0xf4404f453d85d2 0x29b60288388813f 0x1212537c8850925 0x5a42664a7185be) (w 0xf442d0416989da 0x29ce4c687768b43 0x29d61f2810b08b1 0x26222afc3690abd))) (q (q (w 0x120c17443a98752 0x10da241c5371162 0xda432a443785ba 0x157e2af86d68cab) (w 0xa0232ac65513e1 0x22b40d649898436 0x29de13e827f0af2 0x19cc46c88c1013d)) (q (w 0x122424b409f8926 0x109424b4a798a9e 0xe461c8849694f7 0x38253ec3a309e2) (w 0xb8c5224a7f8066 0x5d60c28174948b 0x1362364c6c905d1 0x12242aa4a8185c6)))))) (q (q (q (q (q (w 0x2a161d288a11507 0x1022543c3d10815 0x13942aa4a8987a2 0x16241e886be9517) (w 0x110448a840e951b 0x29062378a40951f 0x1b3a29ec8cb0a79 0x22c616e831f1162)) (q (w 0x1112548c2550eed 0x21fc1da4a939182 0x16742e44a958672 0x2a6645f869a952f) (w 0x172254dc47113a5 0x22742494a9d8386 0x29ac450489d88d6 0x11ac5024a9f874a))) (q (q (w 0x281614181330e52 0x1c1c450888514e5 0x288209ec13d0dc2 0x26142d587810792) (w 0x16cc14984f30f16 0x21ec2df85af1116 0x19dc46c86ab11ce 0x11ac24986730cea)) (q (w 0x162453e813d0e52 0x4f63a3877d0f0e 0x15bc1e7823f0289 0x1a1430d82fb0ada) (w 0x5164c285dd0bae 0x283211fc5890bbd 0x16d42d984e50b12 0xf3e249867710f6)))) (q (q (q (w 0x186e2c985911309 0x512031c36b00c5 0xa4c14584f309e2 0x16cc2d7888b052a) (w 0x16242df89c30b76 0x19d447386730d56 0x16ea0a2c67710f6 0x16d209ec589027a)) (q (w 0x155212ec4f304ba 0x28321b5c3a309e2 0x15543c9813d09ca 0x78c09b86e1074a) (w 0x19e42f0878f0596 0x1e14249867511ce 0x2a442da413d8f2a 0x1c1c12e861b09e2))) (q (q (w 0xa0c50285c10f26 0x19dc473887b027a 0x1df43c384930cea 0x1e543c2878f0e8e) (w 0x29a209ec78513aa 0x1e5409e83a388d6 0xf3c3c7413d8f0a 0x4f43c9824b0f2a)) (q (w 0x1e543c283a30f0a 0x4f42188792827b 0x52209ec7850e0e 0x1caa1d1c029015a) (w 0x117422f87b3054e 0x1cac09886e2879f 0x1ec421887088c37 0x3de07b874c910b))))) (q (q (q (q (w 0x28163d8842b0e11 0xa02506c25b0f61 0x3f43d04a218346 0x3f6235845d0e56) (w 0x29a627884f31309 0x1caa07bc0f901ed 0x3e6371845f0262 0xf14539c10908b1)) (q (w 0x29f646c84091146 0xa02548c8f51145 0x23d2550c27f045e 0x32551c1a30c8a) (w 0x9fc14089b9045e 0x2a960ee81e1030a 0x1d32553c4a90b99 0x2aa63d380130022))) (q (q (w 0x5d2555c39d0dc5 0x76a0bac02503aa 0x117c51741d58406 0x2abe0068aa8955b) (w 0x115a26bc4d703b5 0x11ac3d0872b01fe 0x125c3d140ff88ba 0x2ac610281dc88af)) (q (w 0x772559c1a304fd 0x2ad60d189070ab6 0x77a55bc3f307cd 0x5dc0f04ab989be) (w 0x8bc2e54abb9376 0x2a241e88916957b 0x2afe45287a2922f 0x2b0622a80b108a1)))) (q (q (q (w 0x2962561c20503bd 0x22f42dd84990a46 0x126635e86c511ce 0x1af61fc83f308a5) (w 0xdfa52cc0850715 0x2a4453e8067065e 0x107c179840d0186 0xac1884a7d921e)) (q (w 0x2964548831f158b 0x2204160879d1206 0x2b2622d8492958f 0x102433983c508a6) (w 0x228c084841f14fa 0x126c3d14a7d85e6 0x1b8c197839d08aa 0x19c039837f06fa))) (q (q (w 0x96c4ff4acb825e 0x1cac1c980690f62 0xde41bf87090dc6 0x11541978139026a) (w 0x1e943a5879b0936 0x30c33185f5083e 0x42432f864b1596 0x288a566c8811146)) (q (w 0x160c03384371546 0x2b419783e906fe 0xdd435e845308aa 0x19cc56481091596) (w 0x29f432f88d90c96 0x228c440841f0f46 0x10de1798405098a 0x2b3420483c513d9))))))))) (q (q (q (q (q (q (q (q (w 0x42420f82f3086e 0xc9456244379146 0x240c5638a91112a 0x1e9c20284370f3a) (w 0x228c08486bd0582 0x4945594437898a 0x1cc03c813f06a6 0x116409789f5010a)) (q (w 0x105420989eb08a6 0x10e244ac1090822 0xd4a4f6c1090d7a 0x115416e80b31442) (w 0x27b424d843b08a6 0x21403c807f1176 0x27b608486bd025e 0x27ac22c81a306a5))) (q (q (w 0x22ec05580ad0502 0x424042807900fe 0x114c30383e893eb 0x27b44fa84390936) (w 0x1e7c21b87a90b4e 0x1e9c08486bd112a 0x220415b88a30582 0x1af61f98726886f)) (q (w 0x1ecc0b882a11551 0x1ebc142897709c2 0x161c2f147278b4e 0x16b41798585081a) (w 0x1c9c2f1c7a903ce 0xc7c3958a590f3a 0x96c09a849f0652 0x107c3d884390876)))) (q (q (q (w 0x30c3cf87a11146 0x26e438484370d7a 0x16142d648959102 0x1ae42da49ed83ce) (w 0x1c9c3d784e307a2 0xe2450389ed0b4e 0x96c09a849f0e56 0xfec1aa87b1087a)) (q (w 0x68c44a82df05c6 0x2ac13e82811372 0x228c20f800b001e 0x30c3cf87a11102) (w 0x1ae638484370d7a 0x138c44ac8d912a5 0xa141e884e10816 0x324a9c5a70f5e))) (q (q (w 0x9f43d6821903fe 0xb0c2da828309ca 0x198c46c862f0d76 0x78c44088a30f4e) (w 0x24fe49f8a5893eb 0x16b417989f50819 0x1ec412d89530f52 0x66c0d1893f0f3a)) (q (w 0xa40158aa503be 0x1c2435c80d70012 0x2204451841f0f4e 0x30c3cf84370f42) (w 0x96c4a985e28d73 0x68c49f879d0f62 0xac38481e104ee 0x414054874d0052))))) (q (q (q (q (w 0x2204451841f0d72 0x1af4061879f0f42 0x1eb22f1c12d086e 0x1ae629184e30ac2) (w 0xb0c28685b503e6 0x18bc34a887b0506 0x193c323864904fa 0xdfc37188a70202)) (q (w 0x1cc03f88bb03a6 0xce415b841f00ce 0x6840ca84370f42 0x1af612d88811146) (w 0x10241c980690cb9 0x236437183b506fe 0x1aec09c8313121e 0xfec2d984390876))) (q (q (w 0x1d344f680170b0e 0x4bc0808277156e 0x1d2c384825b0d7a 0xce42f1841f0f4a) (w 0x1ec444088a30342 0x10dc3d087ab0b5a 0x1af63cf87a905e6 0x230e24988c30881)) (q (w 0x1ecc28689bf0b65 0x19a44bb891b10f6 0x9d4223872b0cd6 0x228c20f80e901f6) (w 0x254e0ca84370f42 0x9c44bb85cb0f65 0xfcc09a80b50e56 0x10f41fc83fd07f6)))) (q (q (q (w 0x281c27083290876 0x4bc03f88bb03ae 0xf44384825b12a6 0x1af42d387af050a) (w 0xadc451841f0f62 0xce42f1879f1102 0x1eac21b87a10f3a 0x1c9c0c784d68653)) (q (w 0x25dc3d982a50026 0x1e9c3d885ad04b6 0x1b1c52843f38f5e 0x3fc11f43fd85e6) (w 0x4d409287b30f46 0xfcc12d872b054e 0x85c14187090f62 0xa0413f87af0166))) (q (q (w 0xd5c50381011312 0x107c03c807f1176 0x1e8444082b71146 0x294207fc329086e) (w 0x10221f9c3d10d9a 0x9ea26bc447122a 0x3415086bd8432 0x116c23287b3136e)) (q (w 0x292c2cc46c78f4e 0xa44146828f09da 0x21ec16184cf0b66 0x19ac334862f1122) (w 0xf1c36384450cde 0x1ebc3d8825b09ae 0x1ea4179870907e6 0x614395874d02e6)))))) (q (q (q (q (q (w 0x3ec08081e302ce 0x7740f080e9020a 0xce419480ff025e 0x107c3d2874b0f3a) (w 0x10dc3d088811146 0x3fe3d585e30f3e 0x16b42c283fb0875 0xb40f381e104ee)) (q (w 0x2adc3a6831f0612 0x4bc0828101127e 0x220445180ff010a 0xf0a07fc5e3086e) (w 0xd9424f80970ab6 0x29641c6851b064a 0x1d340b9802d1322 0x26a40f081050202))) (q (q (w 0xa360d18085025e 0x1ea44c8863307e5 0x2a940f080e902e6 0x159c0d187a700fe) (w 0x414080874c863f 0x264431983fc8653 0xfce2b3841f0f52 0x148428d836906a1)) (q (w 0x18bc4b982c287fb 0x15cc0ed86b303c6 0x1ec41fe84a309ba 0x1e4108828307e6) (w 0x4bc140827f00ce 0xa343ce831f0652 0x1e8420f856707a2 0x68c2f1879f086e)))) (q (q (q (w 0xc7e451888101fe 0x1114291832f120d 0x1ecc2bf88e70b82 0x1b1c150868f0d12) (w 0x59c0c2800d09a2 0x1fc4d481e11372 0x3a407d83290e56 0x160413d82810506)) (q (w 0x1ea40d187a70946 0x15c09743f38b4e 0x18ce29083fd00f2 0x1e843ce82f307e6) (w 0xfce2d387a90346 0x1e8c4608673092d 0xe3c24f832f088a 0x1cac52c838d0d8e))) (q (q (w 0x26ec07480fb005a 0x21455d812f03c2 0xc7c3d785a707e6 0x1e7c2f180ff0346) (w 0x1e8444088a3083e 0xa3431940ff886e 0x10d44e4428d8346 0x148c3d187ad093e)) (q (w 0x1334284849309ca 0x2304448891b0ce6 0x107c3d384450cd6 0x10144b884a50f62) (w 0x83a18fc5ab0f52 0x26dc4f98139148a 0x119422f87b30f46 0x1e7419c831f08b6))))) (q (q (q (q (w 0x6140b3893f0e56 0x784074810501f6 0x104c3d0812f03ba 0x12c420a828d0f56) (w 0x13320c2c5a90f4e 0x13940f982c310ea 0x159438487ad04b6 0x1eac25287b1093e)) (q (w 0x16a43d384b1051a 0x1b8c3d4840512e2 0x9fc141841500e6 0x6240ba81670652) (w 0x10dc0c2807f02ee 0x16ac44082c11146 0x24441bd417581fe 0xe741e78a18863f))) (q (q (w 0x24dc4e643f3883e 0xb0c158862b1382 0x76c12d81e30382 0x126c09a81750e12) (w 0x85c14183f30f46 0x1b8c194828104fe 0x1cc03f88bb0672 0xb040c280671172)) (q (w 0x12943d887a1056e 0x12c420a828d0f56 0x220421b85a90f4e 0x1ea420289711146) (w 0x1b020bac0ff0b56 0x1eb40c2c69709ca 0xce43d985410a1e 0x1e741ab897706e6)))) (q (q (q (w 0x4e452c872b00c2 0x107c24f849b026a 0x1eac25284130f42 0x16a42588415051a) (w 0x1ea42028971086e 0x66c0d081950b56 0x27cc451888102ea 0x1ec4384825b0f4e)) (q (w 0x28cc34d406181fe 0xce4371850f073a 0x96e20f88b900e6 0x117c28786990889) (w 0x3ec3ce872b0672 0x96c097893f01d2 0x6540d080610f46 0xa343d584a502ea))) (q (q (w 0x105420989710f52 0x10142d485ab0962 0x220421b87a101fe 0x1863d388a3056e) (w 0x3fe21c82df0879 0x9f20bac7a7155d 0x10c43d8425b8436 0x1de03b81de851b)) (q (w 0x35a1b9c4df02ed 0x5da1f9c02b0836 0x5c40ed44158312 0xa6414b81748837) (w 0x9fc057827a886f 0x1b8c1ce87a28873 0x22e40398aaa887b 0x11dc22945e38eee))))))) (q (q (q (q (q (q (w 0xe9448689da8c67 0x1a661d783868d1f 0x87a360c5230a15 0x148c2a946c78466) (w 0x156c0df81dc8d9b 0x7e4493472792b6 0x34c4f7490d82b2 0x245611782b09223)) (q (w 0x2ac0a649538382 0x11541fa8a6292e7 0x80c09f497788b2 0x25de18e8976937f) (w 0x2aec0bb8159035d 0x2aec02a89c99306 0x27be0d08a3e939b 0x7824cfc431133d))) (q (q (w 0x2aea4fac14b0292 0xe2c1c4830500b2 0x354069875e940f 0x288e2b288369433) (w 0x9fc1408297043d 0xe344bb83889467 0x25364a689e492ef 0x172c2e483710909)) (q (w 0x267e12a899e948b 0x259a525c36d0785 0x299a25ac2d3096a 0x1a543444a518412) (w 0x298e268850f0d13 0x151253ec9610b61 0x2b40974a91838a 0xfd422a4aa38206)))) (q (q (q (w 0x16f231ac63507d2 0xfd41f4496192c2 0x271e18089c6954b 0xebc36b83210715) (w 0x11cc46f8632875f 0x12642d948df85be 0x2aa62c484310933 0x177e2c484310bbd)) (q (w 0x142a555c1950871 0x1744b34aaf894a 0x2e408e405b80b6 0x12942b7496781da) (w 0x146c1b48520956f 0x2b1e179837c958b 0x1552564c39b0dd5 0x24043cc4acb873e))) (q (q (w 0xe6c53c48819102 0xc7e18f84969203 0x146a53cc46b0925 0xe6c1bd4acd8a76) (w 0x2b46084827e959f 0x2b1428d8a9104fd 0x91e12384449523 0x176430a4ad388be)) (q (w 0x343144197832e 0x3230ac84b0022 0x19f2314c1fb03ea 0x1d4256ac1fb03ea) (w 0x2b5e3e08011001a 0x2b663a682b90ea1 0x2b6e3de82b90f41 0x1eb2326c2bd0c99))))) (q (q (q (q (w 0xe3c1cf8add8ac6 0x1946328837a95bf 0x340a5814903b5 0x13c48c4ae18022) (w 0x28ba027c1dd03b6 0x17343d9491987a2 0x9fa571c45b08ca 0x10e40274ae5820a)) (q (w 0x2b860098ae095cf 0x66c573cae704fd 0x112c1fa83ea95d3 0x279444b837a95d7) (w 0x94244bc39f0672 0x2bb62e685c907fe 0x231a4b0c9610b61 0x6840068aef8026))) (q (q (w 0x2bba578c7db0336 0x2bbe3ed800d0022 0x256a579c07f118d 0x2bd62b0856506de) (w 0x2bde19c839d15a5 0x2be603c807f02ad 0x2bda579c07915e5 0x29bc2d94afb81e2)) (q (w 0x40408288c694df 0x5cc15c87b515fb 0x116257fc8810f32 0xce42364b018166) (w 0xbcc3e94b03873a 0x169c2d48b058fba 0x2c2611a827a960f 0x223a585c21f04f5)))) (q (q (q (w 0xfd41f34b0d854a 0x27464e88250961f 0x9fa588c45f1605 0x2c22589c19b1372) (w 0x61c0ec4b09845a 0x2744257418b8316 0xe741d28804895f 0x117422f874493a3)) (q (w 0x1cb457b87bc8e8b 0x2c563e287b90dca 0x2c5e0748105020e 0x3a408081031629) (w 0x1d4457b88f8962b 0x5432087590c72 0x18e60748b17162a 0x1efc08281010ec5))) (q (q (w 0x22845648496962b 0x7a60f48a9e9593 0x1c0258bc45b0941 0x1c4a58cc7430862) (w 0x1e3258dc82d0862 0xe7c5144b1d95ee 0x2c861db8564963f 0x28a2591c39d0a71)) (q (w 0x1e143c78b25874a 0x1e4c38386e10f16 0x1ed415c8798964f 0x3f434748a39146) (w 0x1e8c39586e30516 0xae43d687ab0f66 0x25e64bc867281fb 0x2ca603f807915b1)))))) (q (q (q (q (q (w 0x2b5e56b82b902e9 0x2cae3df845f0e59 0x4c0ba82b90f81 0x26f64de867e965b) (w 0x2b8a597c5ab02ed 0x243c1bd4b318a46 0x2cd629b85609667 0x2cde3d48b250f59)) (q (w 0x2cba59cc07f03b9 0xb2459c81db030e 0xae415d87771146 0xa2c23585de9673) (w 0x148c55787aa8517 0x16d42718561166a 0x19cc33b893710f6 0x1e742488a588bbf))) (q (q (w 0x178c1ce856503be 0x1eca557c777071e 0x2abc24b85df0516 0x25c43d48b250f5a) (w 0x10c459c81950b56 0x4ec39586e30f46 0x1ec409982c9026e 0x92c15c82bb0e12)) (q (w 0x5da145c8a3080a 0x7740ed807f030e 0x138c59a87cc955f 0x21ec4c685b50b12) (w 0x6bc1ce84970cee 0x193404280790f72 0x162424c4b398862 0x14dc39687cd08d6)))) (q (q (q (w 0x249c00481af0266 0x2ce40ef818702ee 0x1f0c59287c7155e 0x92c2d485ab0f92) (w 0x19343e082651146 0x1c2c3e584310f2e 0x3244ff44998516 0x2c942d587c2955f)) (q (w 0x92c24c82030f8e 0x1f2c3cb864d1146 0x59224cc28b0e16 0xde20b2c5dd0d0a) (w 0xce41bd464d8672 0x2cee09d87be9673 0x126614588a30932 0xa2c24c81370dc9))) (q (q (w 0x1e400a428b9146 0x231a24cc07f00e6 0x1d3400a82b5026e 0x8b411a8278967b) (w 0x62c0ee82c904be 0x3540948b3d0342 0x2a4a0c5c4990516 0x1bac12fc6730672)) (q (w 0xb4218893f0926 0x68c37b81df0dfa 0x1b6c22f810501d2 0x77408486ef01f6) (w 0x4dc09d86d90de2 0x41459e82610592 0xa2c24c818b025e 0x297652e850e8317))))) (q (q (q (q (w 0x2a4e22f83390926 0x129454989470ddd 0x1bf437a80b30862 0x1bdc2d5895704fa) (w 0x1bc413f81950346 0x4cc162813b0db6 0x1bac37182b50dce 0x4bc04280730db2)) (q (w 0x62c007810101a6 0x4ba0c5c28b080a 0x2a4e06a895780fe 0x52c1f189491221) (w 0x68c0d081091526 0x20e458888069293 0x142a59ec82b0e82 0x2c9449b88291286))) (q (q (w 0x1254389882d0ce6 0x250e1ce824b1606 0x172c17585570839 0x11ac218882f1646) (w 0x116c39b8713105a 0x143c54c837a8aaf 0xe744a185570672 0x158449b86c08aaf)) (q (w 0x117c24988050ce6 0x23343998431164a 0x92c2ab88090e1e 0xe7c511455780ce) (w 0x1a6c45f837b071e 0x1fec40f83390a1e 0x19c59e84a50aae 0x1cec58888328aaf)))) (q (q (q (w 0x19c2ab88251002 0x19641bd45578b56 0x162c17782f7121e 0x125c4a88b230ce6) (w 0x20d41ce845f0862 0x217438d885b104e 0x200c3d5873d10a2 0x6442ab876b1086)) (q (w 0x16ac13082630276 0x68c0ca818b038e 0x214033828b1292 0x24ec13888a703a6) (w 0x34c097809b12be 0xa2c0d08a930296 0x155e2c4895085ef 0x23361ce846b12a1))) (q (q (w 0x52c17b80b31275 0xbde549828b0342 0x20944148b251059 0x24ee1258713103e) (w 0x20044028b251011 0x250e125870f0ff6 0x15a4339887309a1 0x10c44a88495155a)) (q (w 0x216c42e839d08be 0x1c6c413883510a2 0x28d2511c8030e7a 0xce41ce8af71632) (w 0x1a2634484d0967b 0x20cc41c84a514c5 0x142a531c339167a 0x249c25285230d12)))))))) (q (q (q (q (q (q (q (w 0x1a26412893b1056 0x124c4bcc52312f1 0x10c422f8927094a 0x1ccc4008943100e) (w 0x202438787fb1287 0x1a26511868914c6 0x1c3c3fd89430ff1 0xe7424b49439012)) (q (w 0x1074497841f1447 0x111c22d83c50b96 0x298e2bf88bd088a 0x20e438f84310b69) (w 0x2cf612584a5098e 0x2cf439d8af71065 0x1b1434d850f10ce 0x16a4202833914c6))) (q (q (w 0x25e424b48678b56 0xe742188927094a 0x209449d882b105a 0x250c4338713103e) (w 0x28ba433c5ab0b52 0x10c41778ad310fa 0x216c42e839d08be 0x1c6c413883510a2)) (q (w 0x1dac42188030e7a 0x16ac2d4801710ce 0x1eac57b879c904f 0x1a243d1872b0f42) (w 0x24fc0b18237104e 0x59c0c3802d04c6 0x62c2d485ab03be 0x25240d181a1032a)))) (q (q (q (w 0xb2409d814b0516 0x4a4080827504c2 0x68417b80e90256 0x4cc130418b8516) (w 0xad445d418b8316 0xbde0e3807f15e6 0x2b9a344c12b04fd 0x62c13082c9058a)) (q (w 0x2c743c2418b8516 0x1b843c1877f0e52 0x214610f827c904f 0xdfa043c973010d) (w 0x24bc19c886790fe 0x21fe41a87fb103e 0x1e82428c95f10a1 0x1e4245dc783057a))) (q (q (w 0x1e543c9813d1552 0x214249dc24b0e0e 0x98416289438b52 0x1d324bcc28b020a) (w 0x25c248fc91f057a 0x19dc43d85b30b12 0x25e448f4a638926 0xaf43d149798316)) (q (w 0x2cdc3d84aa98f0a 0x2c9c15e86e30e12 0x16ac0d68191166a 0x9fc1328aa904c6) (w 0x2c76007824b12be 0x1ecc235843114c5 0xaf4384872b0f62 0x11ac49d4a638496))))) (q (q (q (q (w 0x298c49dc7290f2a 0x40458e825b1552 0x62c145840512f2 0xb1409b82c90266) (w 0x16ca4bcc2610276 0x124c33b887b0686 0x1e543c9846b0862 0x62c12587070e52)) (q (w 0x20ba1a1c2610266 0x1d163a2873708d6 0x4cc2028a630685 0x4ec0c58aa904c2) (w 0x253c413434384c2 0x17242228537065e 0x29bc33985871182 0x2c9c218845f0926))) (q (q (w 0x92c38387290f26 0x6545848b0a904f 0x2c9424987ad0bbe 0x1ea4146897108be) (w 0x1b8c384872b0f62 0x3a40958827057a 0x16ac55488bb10a2 0x62c202824b0b52)) (q (w 0xb1409b82c90266 0x25e400582610276 0x250a0c5c28b0686 0x25e4005818b0212) (w 0x62e130828b058a 0x1eba130c42b1519 0x1e3a145c791057a 0x1e021a1c7ad057a)))) (q (q (q (w 0x1dfa2efc79f057a 0xe3450f88279412 0x28542b28515071e 0x6441258b27125a) (w 0x287c179879c925b 0x159428a838f071a 0x1ea459287ad142a 0x1c2437187b111c6)) (q (w 0x6442d3892d057a 0xac1328263035a 0x9fc05580d710a2 0x30c2ef824b04fa) (w 0x257c55488810592 0x220c543492d8ba2 0x1c1c3c884271107 0x4b4094892c9287))) (q (q (w 0x62c44081370276 0x1e4c4eb895c925b 0x1e2c179877f04ca 0x62c2ef824b0b4e) (w 0x103433b887b129f 0x22ec4a18881027a 0x109c249867311b2 0xaf438380cd1552)) (q (w 0xb6a4aec18b0bbe 0x54c22285cf066e 0x170414a81130bae 0x25740388a010a46) (w 0x1df43c388bb1286 0x19d447388c10e8e 0x38c05e80bb0172 0xcc01a80370e52)))))) (q (q (q (q (q (w 0x33433f85f501ca 0x18ec1e286e10496 0x109c249867311b2 0x1c1c554818b0bbe) (w 0xaf43ca8881027a 0x24ec518894e92bb 0x114c4f5848d05be 0x4cc09e895d0212)) (q (w 0x19dc43d81370592 0x18ec1e280cd081a 0x109c249867311b2 0x4ec554818b0bbe) (w 0x24ee15e87071102 0x2c04383490cc9 0x4bc13e885100a2 0x424568845911be))) (q (q (w 0x24b409b89431176 0x18ec1e280cd0f12 0x109c249867311b2 0x4ec554818b0bbe) (w 0x24ec15e87071102 0x1ad42cc8a6e8ccb 0x10fc10986250f26 0x2e433988d90c76)) (q (w 0x17d407180bd0176 0x2aa421384930cfe 0x62c2ef80cd0276 0x220409987290496) (w 0x24ec2db82bd0e0e 0x209a2ccc6650ace 0x24b4097825b0a92 0x124c33988d9081a)))) (q (q (q (w 0x220409d8aa9084e 0x177c15e8707019a 0x1dfa312c6650316 0x11141978659071a) (w 0x1e1c31280e90256 0x2f405c88c10e8e 0xdc099872901c6 0x19fc2fa80e50066)) (q (w 0xbac09b86e10496 0x124c33988d9081a 0x220409d8aa9084e 0x177c15e8707019a) (w 0x16662cc88bb0316 0x15f62be80b31389 0x42422985cb04fa 0x117c23588bb0f2a))) (q (q (w 0xaf4394859908b6 0x220409d8aa90266 0x15f42e545998316 0x1ecc08484c308a6) (w 0x116c22f846b1176 0x169c3d444c38eee 0x1e74591857d85e6 0x1896428874d0102)) (q (w 0x1c2421381370dc6 0x220409d8aa90b32 0x177c13f805100ce 0x1996496812f0316) (w 0x6b235ac4a50f51 0x11641a4882784ca 0x199400580b3010e 0x14413e8881026e))))) (q (q (q (q (w 0x1996496812f04fe 0x1e6c04f8507104d 0x1c2421383750e96 0x131c2da87b0904f) (w 0xf445448573104e 0x2c12d80870f5e 0x1aac46c81370496 0x124c33b887b0ce6)) (q (w 0x109c099872b0986 0x4ec55485990e12 0x14413e82111102 0x4bc0c585df04fe) (w 0x189433288bb125a 0x4bc13f806700a2 0x1c2421381370dc6 0x2aa42ef892d0b32))) (q (q (w 0x21e0c588810276 0x130e12a842b047d 0x1aa41be83150aa9 0x24c2f685ef121e) (w 0x1b8a2ccc39f006e 0x19722f6c6e1057a 0x13622f7c33b0662 0x17240d1862586e2)) (q (w 0x85c13c46658b96 0x7d40fd8013052e 0x161c330482783a6 0x68c1fe466193ca) (w 0x2bbc15a817487fb 0x24ee0d18520925b 0x25524a1c5a713d9 0x13824a7c339073e)))) (q (q (q (w 0x287a4aac5a7050a 0xad43d7495d819a 0xb7416f848a92f3 0x25e64bc87e28917) (w 0x296a497c745125d 0x2c421c85850346 0x18942e549c584b6 0x275e11b86258b92)) (q (w 0x2c3a504c5a70f5d 0x16142d4844b8896 0x28c60b981de942b 0x296e011802903bd) (w 0xdb446584770909 0x2b321ffc3ff0902 0xb741e0419d833a 0xb8c1de43bf877e))) (q (q (w 0x12061cd84948783 0x298e0ef8051035d 0xde22a8c4e50aa1 0x90230cc4090c32) (w 0xb2a050c2230142 0xffc2e64223853a 0xedc25042418b92 0x2a3629b85c887ff)) (q (w 0x1afa566c3390889 0xd446446bf8856 0xf445474b0b806e 0x1f2c215870a961f) (w 0x2cde09d87a2963b 0xacc3848799051a 0xc9c28242b38572 0x1416212889a864f))))))) (q (q (q (q (q (w 0x141439084271075 0x224e449880e9137 0x283a59ec42b0fc9 0x41c0a44b3f86ca) (w 0x224c40d4b418206 0xce442f4b439136 0x1c7c2138838968b 0x7d415582ca968f)) (q (w 0x14602881da9693 0x77a503c07d140d 0x6240ef405180a2 0x34c4fa4b4b831e) (w 0xebe16e83ae969b 0x2d3e16e835510e1 0x340ee82a9154d 0x260c0b789b7035e))) (q (q (w 0xcbc1c78246954f 0x91e04288cf0716 0x287a491c0791245 0x4040974b5185e6) (w 0x4140974b538292 0x6844b94b5396a6 0x1f4a5aac27d04fe 0x24ba5abc79f056a)) (q (w 0x154a5acc45b08a6 0x12f4258496f92de 0x12a60e184a88963 0x18a575c0b115d5) (w 0x13042a3404d809a 0x18615a806080c7 0x224a1b9c02d06e5 0x4c33e45478a0a)))) (q (q (q (w 0xbde17b88808cfb 0x22c2449cb2d15ad 0x51c25a4325864a 0x22c60048a06896b) (w 0x237a0cbc143032d 0x12e44c248df85ce 0x261625b8a688973 0x2712346c4b70d19)) (q (w 0x58448649c58436 0x27be00789ee921b 0x1362503c085127d 0x16044c84a69837e) (w 0x9945334ad789ba 0x28de2bc8a3694cf 0x2cb602b844d06a9 0x1ec42d4813b157d))) (q (q (w 0xbcc1be890f0ce6 0x25c43d785a70f52 0x4ec22b4abf8572 0x19cc22bc2b90566) (w 0x2ab25adc2671146 0xc1455d4b5d87a2 0x2d861e3865896bf 0x2d8e03582f506f9)) (q (w 0x169c3d484ef1425 0x1a0c18d83d987b2 0x176401b82ed0c16 0xcec3d78b610ba6) (w 0x3c4517844507a2 0xacc15d8afb08be 0x23043d2874b0f36 0x4ec3d1870910e6))))) (q (q (q (q (w 0x115c33b81330e56 0x228c09b86e316c6 0x2d6c48782b904ce 0x19c4c74b618136) (w 0x175a5b2cb23143e 0x47c08d81b90452 0xb1c4cc87ac96cf 0x1ecc0a985c90a66)) (q (w 0x15bc4c585870b1a 0x148c5b3826d04d6 0x282c477805f0c06 0x27ac3d787b10792) (w 0x1e6c28385a705f6 0x4ec35587a50e96 0x1cac09b86e30e12 0x17f42fa86790266))) (q (q (w 0x115c33a88e70cfe 0xae43d482671146 0x2d6c46c840b0d06 0x116c229426b8566) (w 0x1764061894704d6 0xddc551812f0b9e 0x1d2c3cd806700d2 0x2d6c4878b6306ea)) (q (w 0xbcc176809b001e 0x2d8456d810316ca 0x4dc371813b0f46 0xacc13382b91146) (w 0x2afc2c587b084d7 0xacc23380bd0c0a 0x1cac09d87a30e12 0x228c22b86750266)))) (q (q (q (w 0x15ca136c2b904ce 0x3643d7812104d2 0xd7c17d80910b4e 0x1a0c477833306b6) (w 0x1d2c3cd85cf0bb2 0x1b8c38486ab0f4a 0x17c4099872b026e 0x228c22b867f0bfa)) (q (w 0xdec15c87a904ce 0x46a134cb5b121e 0x24406c8ac108b6 0x9b41348047007e) (w 0xdec197893d0816 0x2d9417682f304d6 0x26c5b08adb0206 0x1e8c38488d90566))) (w 0x17c4099872b0276 0x2d8c22b867f0bfa 0x99c45181370dc6 0xfe5ad890f0572)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,8296332496021207130562548075782162),(14,1349335297463611990350640413746811213680492578),(28,954875282531164297),(31,662076979348627515),(34,827043686533867342118183862342),(37,124824321182498850242396171),(38,111611974123661),(39,792729753094414482),(40,96768768655499),(45,16616688715103144019930474951534026758),(48,1777729),(49,1135037413930541228),(56,8966176081197418266670),(59,932341891634348177),(61,120410886234251),(67,846779546699415706),(79,156547503123621811077211596800599509188642),(80,1378133375638200343),(81,3813882065134267505692918882532686877061300258),(123,86322065752118),(124,436900297252978704),(126,5111761502069503220814251188486203),(127,15034163414),(158,9298240000218438680622),(160,14905428604010761609222),(162,480499473734255572127530993747382554083357),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,95117554827398),(171,99515601338502),(178,282281160255261575416230772770),(180,13208413748962376736809),(181,10846928735012546469894),(182,12027736546106405347334),(186,98967590600758),(187,126455112851590),(188,126455515504774),(193,130870057148278909912268808),(194,13392881195197366206520),(197,1761465),(203,163425616307353245215308726278),(204,10994736881380318609451),(206,1085496717980590253),(207,1058452027854921882),(212,1693481561117065304),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,1053944579064422538),(234,1085473624813813926),(243,15705358563),(244,4169450602750334590993),(265,12470512453668838203410),(266,11289920815357093109778),(270,8486466158589753508040),(271,133052988022930),(273,1139516821147680944),(275,1544788004676763728),(285,1139543762471190740),(287,37783396492987540009615416),(288,9335115476167445512380),(289,129359527279262152077803575),(291,62569216863893516052029466),(295,4362543159),(296,134706416484532),(301,1094478076094660755),(302,13872496541112807530521),(303,13023883251782714515482),(304,37783396492986990186651673),(306,1515693),(322,16242262243),(325,16241770610),(326,53332287078425),(342,851266649557827642),(345,729147),(351,1751935443311968302),(365,14942313105852063088706),(379,12886098063),(381,194620672491619),(397,127243279833567804797796360),(399,3579064711052628934670),(401,569517102945257209550647640198),(402,9335137988668561154249),(403,131957033410728),(404,102814740168758),(405,65592158611273731009527943),(416,1139544861915447469),(417,16107552880),(423,29319845722928921377816598),(432,1504253408134668358),(433,126034501605920164077453324),(437,13577348635934058946608),(441,13356040359),(456,4464634540575601393744),(459,3579082729849721864214),(464,13208413754460270772294),(465,116009685147786),(468,1085492868750647503),(469,1026937277300465809),(470,1026944424327389391),(471,9298244509316563935374),(474,100949254004974105169363023),(475,1085492869623087313),(476,76171219020335037466517712),(477,120408201453623),(479,1080987069898670224),(480,8265100726655300206736),(487,6973711486325084610614),(492,3992315279222599344110872759807655829188231174),(504,127243722573444371188432916),(505,13355901074),(510,71032730812578761746538634),(511,8892357587952868196564),(522,128108541042822),(523,76472970792329436642525323),(524,986406529451376782),(525,1040428282691272873),(539,869298644482064438),(540,103366643761299),(542,1008885486804656182),(549,995413179554291858),(555,193526999154747),(566,3579082725451138416654),(570,1026942225773822109),(571,1139536064883155144),(572,4612172460518827057181),(576,1585329197751697487),(577,9335137998015148269772),(579,1135030266232520860),(580,3023201),(581,1135028616763613340),(584,15637995687),(588,96217066496016),(595,16443482301),(596,130307833077937),(597,129204361674891),(599,1103514965451964596),(600,1859799),(601,138554908508340),(602,29922832695026112912244742),(604,2535581007851665260734022372622370),(609,309521584070553927209013665817),(619,27506309415048039130251290),(620,1080994218401956012),(635,2271889873848535090615370251567138),(636,13282196222757367775272),(637,13282196226605859799080),(640,131957033582760),(641,128108541313192),(642,123153423212631),(648,130307229155533),(668,3579064711052628901902),(670,76473487373228242582012104),(674,1135039063399170220),(675,123159664599129),(676,113809252540462),(680,13577348635934797389872),(683,309521584070576447957271765017),(687,9298244509318241714379),(699,1139544312227004627),(702,1094422543509020726),(703,3514715),(715,13724918087124272185396),(716,34155069318466083049578510),(719,1053944579265749130),(720,1022601344229814078840305811543),(721,117653516001335),(722,8633945522390900760714),(737,9039899997201130422428),(743,14351864145614343323654),(744,14362534027),(745,14499438098204019736582),(746,14647012050793696149510),(747,14315123789751604543522),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(751,14362722390),(752,3481969),(753,644068078464188462),(754,3547439),(755,1860046026913169450),(756,262474119589653374185372729350),(758,11678122000),(759,2028466291749516073564784185065478),(760,3547409),(762,3547417),(766,3547421),(767,14647165183078376472610),(768,1801475039213043758),(769,128452353245149422426865676),(770,126034796753829742013726740),(771,120960977100942),(772,3186983),(774,1139516821147566234),(775,2028384577127457100133599765872650),(776,3285319),(778,8929034874177625145458),(779,3350827),(780,26599578134329822517215302),(781,3624108048),(784,3547447),(785,3383611),(786,9335151511563211866284),(787,1035908187906162790),(788,8412584591307564245127),(791,3547457),(792,1080944184179867760),(793,9335079442422691332250),(794,599229175598864247485581377675),(795,15052993570294320398402),(796,579418203821350410168740618298),(797,12618009843415447429145),(798,80273610948728),(800,1053922586415644778),(801,109412615340170),(802,1035924132972388494),(805,3481935),(806,12322906976431257542726),(808,1562793056464879630),(810,623994626214575619725585899720),(811,623994626214575619725585907912),(812,2028466290842674116885172300431366),(814,2028466291749516060052333485178886),(816,606628402351149900110441873456),(818,626471413208682846405227020459),(819,3416411),(822,8707921672962785788108),(824,12483674158),(829,76473487305665451004592308),(830,1026919683100868776),(832,106115422896285),(835,1085489020191482032),(836,103366643761295),(837,2941263),(838,2454431560583041301546289728946210),(839,309519165923789313520106438673),(841,936862532081139847),(842,3416427),(844,1085481323207401670),(846,1053937981860438171),(848,3121521),(850,95663350464535),(851,1053958323832209555),(853,3383667),(854,3416435),(855,3449203),(858,1035891143395270710),(860,792695114384089142),(862,1094478076094881962),(863,4464634531228745654297),(864,1630433364417462314),(865,1139544312227045589),(867,134706416214162),(868,76473450457222096153608392),(869,3121487),(870,1657454962584191024),(871,8634058125577939419334),(872,968379483135492160),(875,9298244509318241714380),(879,9335151511563212128460),(898,80273610948632),(915,623994626325274088120723562638),(927,8855419025868775497821),(930,1135026963334570077),(932,120960977551547),(934,80273610948662),(936,837749804301860922),(938,7505387898412236316570225952514146),(940,927821796849270862),(941,963869287847886934),(943,981864992377716826),(945,1008886590141939808),(946,125903880405126),(948,1053937981860438159),(950,601701730873113600380110192774),(951,810743601982406702),(952,8043618171440365387911),(953,1139540462862344379),(954,1135006073687965820),(1043,564558995484809328130700501135),(1064,8929070911222122234002),(1073,131956428636249),(1075,27808651527896491276943374),(1078,12322888955985366491143),(1079,125359158403281),(1080,113813011112078),(1081,3383655),(1082,2941249),(1083,126458870415449),(1084,103366643826715),(1085,3449209),(1086,2332724719933924086383570313297926),(1087,41875428505735136145129659192727617550),(1088,1573038),(1089,34760196396652087829258262),(1090,6510288950),(1091,4464580493530641137689),(1092,4464634536726706651192),(1093,13872496542763753201752),(1094,27808651554922487624187926),(1095,1089974476467503274),(1096,3481959),(1097,102266662387880),(1098,1544801199621603384),(1099,309519165923762284772831928334),(1100,1058448728514674830),(1101,15033114711),(1102,4612172460519363936285),(1103,113808983547975),(1104,1585329197751664657),(1105,1573050),(1106,1585384724699553872),(1107,1094477525801844870),(1108,309521583996834513706558095408),(1109,596757225119620152176533700742),(1110,139104596893867),(1111,8154325639884241059904),(1112,968388282986913931),(1113,1139543212648317130),(1114,3121505),(1115,963850593868234838),(1116,78620316319790),(1117,14631157850),(1118,3514721),(1119,3514703),(1120,3383643),(1121,3579082731499056414794),(1122,1134987379708313724),(1123,864771402066083904),(1124,2028448957264014187371642338213922),(1125,1139536065151606984),(1126,2535600817008393658009086796701713),(1127,113813011087535),(1128,8301989711202151415872),(1129,4746653365566915466453483746058440),(1130,34156139369251542462447686),(1131,3449175),(1132,3383639),(1133,3088727),(1134,129207784521837),(1135,1139531116543705242),(1136,117660629778489),(1137,123159664336950),(1138,2892119),(1139,3416445),(1140,113811198787734),(1141,64684652643872754857623598),(1142,113811266068650),(1143,14315123807345938333762),(1144,16980418748),(1145,1139516821147631770),(1146,120409073827982),(1147,15436791923),(1148,102814740168794),(1149,1058448728581857446),(1150,96217603424395),(1151,102816082477195),(1152,4169450606599229603919),(1153,12886073422),(1154,1585329197751697425),(1155,1062978718233223343),(1156,15033958496),(1157,1085473625686343855),(1158,1085497268004839597),(1159,3383631),(1160,120410952851598),(1161,106115221553213),(1162,9298023808193931870364),(1163,34760011924706101771681818),(1164,34760196396652087829258266),(1165,3481963),(1166,8929260079443331440723),(1167,95667310641286),(1168,8634085096041432768608),(1169,102816149790859),(1170,932347939015483531),(1171,8892393619499202773160),(1172,132505715417264),(1173,72543814295617704243101838),(1174,105565197271208),(1175,1135030266030686301),(1176,129206173802669),(1177,1080987070167130256),(1178,13872514559911175847992),(1179,3383659),(1180,36574175475925936020848688),(1181,1058470170803527855),(1183,70730204160225930346872970),(1184,3023211),(1185,9003105611336935686322),(1186,76171219020309195453202601),(1187,8634062630277010899082),(1188,986406528444915883),(1189,123151745228855),(1190,309519165923789313520106602544),(1191,279807093823638639888784769041),(1192,36574286124867379909812249),(1193,9298023808193931911324),(1194,1053969871657287846),(1195,96217603424391),(1196,15637995688),(1197,1135037413930401964),(1198,29319698144468883112124441),(1199,102816753819802),(1200,37783396497499936803749944),(1201,8633918497494601515146),(1202,2028448957264014187361744988487686),(1203,85837127803408787347546131),(1204,13872496542212319518776),(1205,13872496542762679074841),(1206,15503130710),(1207,111230510447942460804562992),(1208,7651115062),(1209,98416425255046),(1210,869297544769151147),(1211,8412701699742960402574),(1212,16241918066),(1213,117658080100491),(1214,1950162546862784560),(1215,13651153631026661179442),(1216,9297942706013082640430),(1217,8633913992245169733770),(1218,2535600816102142132265419658395682),(1219,120960977617083),(1220,1094477525197996179),(1221,14020088512500852293692),(1222,13872496542762679066649),(1223,10335928343),(1224,16242229475),(1225,129207784136843),(1226,1058466322848465038),(1227,1008924522420543584),(1228,72846488503903778604712080),(1229,129207784038539),(1230,1589837195895308344),(1231,299615645461932318729022152721),(1232,13577312602189237444625),(1233,13872496541113814548536),(1234,1139543212648317098),(1235,20771398481735503198137239968799850530),(1236,1058448728581857422),(1237,1878069771875745852),(1238,13577366650333239771216),(1239,986406529451376787),(1240,1085496718383251629),(1241,103366643630131),(1242,990912328639144083),(1243,1139531663749259406),(1244,103915594293390),(1245,96218677321870),(1246,3936217655110472940055403155513522409217073162),(1247,8892339547163059257488),(1248,1139543762471190745),(1249,114852565094406983399596124),(1250,9003105586046356021395),(1251,1085481323139809415),(1252,70730646787495460602986630),(1253,120409074057386),(1254,70730646787495461475434630),(1255,7708246653142632407399232239796312),(1256,1080977166776803345),(1257,1085491220020134095),(1258,95664021905454),(1259,76473413581726355199271084),(1260,1139544860908855483),(1261,14020088508102268911676),(1262,864726316652879897),(1263,132506990485703),(1264,8117432186923073249344),(1265,113810661916807),(1266,13577366650333239574576),(1267,1026944424931451080),(1268,114363102478511),(1269,120410617782426),(1270,9003065076741266096306),(1271,1089973925906169995),(1272,8892393619499203035336),(1273,1026944424662982860),(1274,788210208669253766),(1275,13872496542762007986201),(1276,113643639274792352479641625),(1277,1085491219147604166),(1278,16617053857904989653505839888341221385),(1279,3122240455364105195389349438561857214248787978),(1280,132506990485680),(1281,869297544030929050),(1282,5973401654),(1283,8634058125027579388042),(1284,15503081526),(1285,84629271881429188815798289),(1286,35737953550361),(1287,599233709292125307270466224332),(1288,120409141239986),(1289,7261830577983853547571568783458310),(1290,73753441132047226266411154),(1291,1508759207657799760),(1292,981902926401323098),(1293,34155733486843123370377230),(1294,13356005721448725102666),(1295,3579064714900986707990),(1296,1058448728716075162),(1297,1585320401054588945),(1298,32342381650910976496230442),(1299,134702725243050),(1300,36574175471427284195803161),(1301,12765709902292852490266),(1302,1067481768373346442),(1303,3579082731499056414746),(1304,1040428282691043463),(1305,8929093429219252453522),(1306,3579064711052628934726),(1307,16443408563),(1308,133053592002706),(1309,13577312604388730871887),(1310,1585333595798208537),(1311,1089973925570625682),(1312,73148314107924214735036621),(1313,12618036865563303231567),(1314,76473561110659443088392348),(1315,209463475404888),(1316,70730278001249820706291850),(1317,8855446083207178027152),(1318,1139539913106481325),(1319,3579082731499056349210),(1320,1085473625619234989),(1321,123709823844433),(1322,113809789468811),(1323,136128400889713847613745612530153840263174),(1324,114363102445743),(1325,96768768532615),(1326,1589829498911146026),(1327,3514711),(1328,13872496536165005320217),(1329,70729023428980979902275750),(1330,1139544862318100653),(1331,106115422879917),(1332,1080994218401956011),(1333,1589832798117167152),(1334,936862535503929483),(1335,4464634536726975152184),(1336,8265136760399987286172),(1337,120410617757883),(1338,1094495119531794579),(1339,626471110755867013863351468170),(1340,1585335794821431325),(1341,1585333595798167632),(1342,1715937986267119672),(1343,84628054112583101765001223),(1344,1080994218402029740),(1345,1589832797848731696),(1346,4169432588351825117201),(1347,12618090910408166268950),(1348,12618090910408166268998),(1349,13577348635934461657136),(1350,1139544862318485692),(1351,27808651550416138681237526),(1352,76171182131347188388020378),(1353,118209245298823),(1354,264950301641537240492568870991),(1355,1139544312226742453),(1356,2974031),(1357,9335137992516986142927),(1358,1139544858761240749),(1359,4169450602750334599185),(1360,102816485294234),(1361,120410684416142),(1362,1089992620221554834),(1363,344404639867800580237579318900965292195975),(1364,15033811040),(1365,103366643572779),(1366,3579078226249758515226),(1367,25577393810342749760629556947743772732714110763015),(1368,1085463728873414798),(1369,1058449279075868826),(1370,72846451542859436610936974),(1371,13651113095330943262770),(1372,1040440927142142094),(1373,1035924132972314758),(1374,1139544860908757171),(1377,1085463728604979342),(1378,129207784546474),(1379,12322888959833724805134),(1380,12987435648587183956056),(1381,13577312602188029493265),(1382,12765628834750780792858),(1383,12322934001327489499150),(1384,120409141239978),(1385,3579078221851175133210),(1386,68915892971992665942253714),(1387,15235178663),(1388,102264380407942),(1389,14631256154),(1390,1062963873080803382),(1391,8707655880860848537617),(1392,8412526042313250930856),(1393,8707709930654252056605),(1394,103366643761291),(1395,846779546095444138),(1396,846779546095444141),(1397,133055739748507),(1398,1139543762470928564),(1399,864790096045736000),(1400,58035339234529919429312576),(1401,864787345521631296),(1402,9298244509318241452204),(1403,32342344752912628822786065),(1404,99517547561103),(1405,32342344752912630836076561),(1406,864793943195304000),(1407,1040437078247301184),(1408,986399381082292371),(1409,32342344757422828875292686),(1410,8486466149785069477952),(1411,1094480267869478976),(1412,102816753819818),(1413,16617053857904990317674203731435069449),(1414,9335142475223274987690),(1415,34760011924705551143452694),(1416,32342344752912628822712334),(1417,842269349196808334),(1418,1008891537675518010),(1419,123709555343453),(1420,85768417255452),(1421,119853277724761),(1422,102260554784826),(1423,299615645461932311582263681041),(1424,8892375604000980631728),(1425,3579064710502268674062),(1426,36574175471427282584936465),(1427,72544035688053640582856750),(1428,102266326630543),(1429,8264979100320718872634),(1430,1053963822531436699),(1431,118208775643270),(1432,6936466715207572832285),(1433,1860030631871332366),(1434,1139543212648366256),(1435,12952797238),(1436,12322906976431257542670),(1437,106115355115578),(1438,864740062561566745),(1439,4908922546521090517159659511070923),(1440,120407731691654),(1441,15034138713),(1442,9298212923638247186507),(1443,1089994262777110615),(1444,1139516820946280621),(1445,128104850071694),(1446,7932888164652555518086),(1447,8634058125027780444298),(1448,31133418919791602235465750),(1449,842264949606695046),(1450,6936818041062713122950),(1451,14362869846),(1452,9298167934925336166493),(1453,27649507387),(1454,34760196392146838866862106),(1455,64987400652645378418655366),(1457,12322816898391328563207),(1458,381314851798041593552646488081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871700,get4 s1871700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88402d825d0f61 0x80c31480950f5a 0xbc0ef803103c6 0x1ea40838ad902e6) (w 0x31c17582f3025e 0xacc20584090186 0x1e943a5879b0f4e 0x4cc395870911b2)) (q (w 0x19dc43d867f0be2 0x4dc3718b6308ae 0x2ca45ad890f1146 0xae415d8777007e) (w 0xc0c196404784ce 0x2542e684770062 0x9744c2805b0f66 0x3fc1e4852309c6))) (q (q (w 0x1ebc2a985550f62 0x169c3d683bf0442 0x78c10182c70c52 0x1ddc159817303be) (w 0x1d2c3cd87a70576 0x1b8c384813b0f4a 0xae4099872b026e 0x19e42f0867f0be2)) (q (w 0x228c22b867710f6 0x1eb2134c267080a 0x25428c81f10a6e 0x3643d989910bae) (w 0x11e42b382290512 0xd7c109811f0236 0x11416c836106ba 0x1b8c38487a50a0e)))) (q (q (q (w 0x1cac09d87a3026e 0x19fc2fe85f10266 0x10fc13388a308ae 0x194c31f8379065e) (w 0x1d2c5ad890f0032 0x133a109c2b90f36 0x175c073817d0302 0x47402e808b050e)) (q (w 0x23bc23380bd0236 0x173c10987ab0666 0x2c8c50f837900d2 0x2b6413487a905e6) (w 0x1e6c15980e9020e 0x1c2443987a50e96 0x4cc395813b0f46 0x115c33f85fd0bea))) (q (q (w 0x4dc3718b6306ea 0x2ca45ad890f1146 0xaec3bb8267007e 0x1ea2045c0470572) (w 0x4bc17980d704d2 0x1e8c159808b16ca 0x2d8c20283750276 0x243c45181370dc6)) (q (w 0x1ddc01f8b2916b6 0x11c13382b90576 0x10342be87ae8117 0x11c04580c707aa) (w 0x1c245ad88d90566 0x17bc22240478572 0x1e8422f80f1145e 0x1e943a582b3008e))))) (q (q (q (q (w 0x1cac09d87a31182 0x4dc3718b630266 0x243c15c82671146 0xf643d7404796b6) (w 0x236415d8afb1512 0xc6c099872b10e6 0x1a1401b84570cee 0x1a42e9860b0032)) (q (w 0x4dc3718b631646 0x1d2c3cd8b5b121e 0x11c1768a1f018e 0x1c2409d87a30566) (w 0x22e15c82671146 0x1ea427784a51425 0x2d940838ad904d2 0x22c56d80a3008a))) (q (q (w 0x642e9863f0c16 0x102418d8069018e 0xdc1768b23143e 0x2ca402382d505ae) (w 0x1ddc1598b63007e 0x243c3a5879b0576 0x1c245ad887311b2 0x4ec3d181370dc6)) (q (w 0x228c22b86770572 0xef200cc37504ce 0x80c2b2856106de 0xc6c27184e70f5a) (w 0xfe189837505de 0x11600c85ab0f3d 0x1c2401b803f0f52 0x4ec22b86770dc6)))) (q (q (q (w 0xacc13388a3026e 0xde15c82bb0eee 0x119c23481b91191 0x3ac05c811b0232) (w 0x11615c8044807f 0x1143d484e50f61 0x78c10187ad0aaa 0x19e42f082bb0eee)) (q (w 0x99c15c88a308ae 0xfc03484b4808b 0xd7402f84cd06f6 0x54c30482db02d6) (w 0x24042c581ed0bae 0x222c12b886d1596 0x1ea458f825d09ca 0xaec4b885ab0f62))) (q (q (w 0x1e943a5879b0566 0x1c245ad8873121e 0x4ec3d181370dc6 0x19fc2fe81330e56) (w 0x19dc43d86790bc2 0x1e7c13388a308ae 0xde01b82b90032 0xb8c1b6867b055d)) (q (w 0x2664500856302b6 0x77201fc927121a 0x1d540ca80478256 0x2bec2528adb0a16) (w 0x1ecc2e285370f56 0x1ea401f852308f2 0x1e9c2d489710b56 0x1b8c5ad86ab126e)))))) (q (q (q (q (q (w 0x1cac09d87a3026e 0x11416583750266 0x228c00c879f0316 0x1ddc01b87ad04ce) (w 0x246200cc2b90576 0x1dc201bc2b301e2 0xc44097803f8012 0xcbc50f88710186)) (q (w 0x3c4123844505d6 0x2d6c46082b30f42 0x4cc395813b0f46 0x169c2d488b91146) (w 0x1ddc13380190f3a 0xae42b389710576 0x80c54587ac808b 0x1c9c493408b83c6))) (q (q (w 0x11341a28aa701fa 0x278c467838b0692 0x1e9c159802d02de 0x77c099813b026e) (w 0x17843d887a90116 0x1e7445184570cf2 0xaec00c88b90eee 0x25da051c2b904ce)) (q (w 0x28c5a089c90692 0x11403d808b03be 0x16a42d387b10f52 0x115c33c85e10f4e) (w 0x1e7413388b91146 0xae415d87770032 0x105c4888ad8808b 0x15ac346839081d7)))) (q (q (q (w 0xf2c05d805f00ba 0x28bc08e811f04de 0x5bc07587a101e2 0x262c3d982a915c2) (w 0x62c16582831372 0x1e9c15987b10b5a 0x2d6c311874b0f36 0x1e8c09b86e30e12)) (q (w 0x17f4099872b0276 0x115c33a88e70cfe 0x1ea402287af1146 0x22e40ee819503be) (w 0x1ddc00c879d04ce 0x1ec202ec2b90576 0x17843d4805d0116 0x99c45184570cf2))) (q (q (w 0x17615c82bb0eee 0xe342a984db11b9 0x78c10183490f5a 0x19e42f081df1306) (w 0xaec3bb88b908ae 0x1e7c01b8adb00f6 0x4cc39580450f5e 0x643ce813b0f46)) (q (w 0x1742d588a30572 0x149c464408b84ce 0xdac2a982210a52 0x80c0fa87ad1126) (w 0x1e943a5879b03c6 0x1eac0b886790bc2 0x282c26f88cf0692 0x1ec409b86e30e12))))) (q (q (q (q (w 0xf2422b867f0bea 0x2d0409780c30816 0x1cac01b8adb02e6 0x228c09d87a30266) (w 0xaec45c808b0eee 0x236413380190f3a 0x1143d782b316b6 0xae402e85ab0f3e)) (q (w 0x3f613282ca81d7 0x3ac0ee81af037a 0x22c26f88cf0692 0x1e7c01b8adb00f6) (w 0x1143d7805d0b56 0x4cc395813b0f46 0x1e7413388b91146 0xae415d87770032))) (q (q (w 0x5cc03d8ad8806f 0x105c03d40458b56 0x1ddc02280a280bb 0x11ac3d9805d15b2) (w 0x2b6c30387a70f3a 0x1e8c099872b08be 0x6445c88a30276 0xdc22d82b90576)) (q (w 0x25bc3d6404584ce 0x77c0f18203058e 0x116c23587b3008a 0x178400c88b9006e) (w 0x115c3d1872b0cf2 0x1ddc451813b0266 0x6615c82670576 0x1b8c3d683a5166d)))) (q (q (q (w 0x77c01bc2010406 0x99c15d87771146 0x10f2022c0190572 0x99c45181370276) (w 0x1e8a02ec0190572 0x4dc09d86e3074a 0x124445185650f5a 0x1e7400c838f0716)) (q (w 0x11413382b900ba 0x1ddc13388a3006e 0xde00c82b90576 0x6401b85e3166d) (w 0xae415d82671146 0x202c1ce86fe8033 0x1b6c1ce8732806f 0x1640df81ae808b))) (q (q (w 0xb744ad405d8a2a 0xb94260866c80f7 0x13042b0408b897a 0xbcc42b40a3897e) (w 0x1ec28140eb9016 0x281c5a7831080f7 0x2b244e886f88233 0x2254206416b892e)) (q (w 0x5920bec2f309ca 0x24dc43d850b04ba 0x4820c0c6730cee 0x252047c0e7011e) (w 0x1a42ec41b980b6 0x8a603580928427 0x293a123c2f10cb9 0xe7c3fd425d88be))))))) (q (q (q (q (q (q (w 0xf4426b42698de2 0x9b6041869284d7 0x9be28d8ac50a89 0x44143c01313e9) (w 0xa260fa81fb0c52 0x18a400880130c4d 0x18f2157c1fb03ea 0x213400680110026)) (q (w 0xae62f086cc8567 0xaee40f8a87101d 0xce422342d59072 0x20642c4881c85af) (w 0xb6e19c850e85b3 0x29ba181c1a315cd 0xe74443431b8862 0xa6414b8ae086b7))) (q (q (w 0x2a6054827c86bb 0x1dca1afc69d04f9 0x10c444e436b8a6e 0x150c2578a6486ef) (w 0x10c42358a6e877f 0x212c2c4884e8797 0x162430a43d9909a 0x44009863d118a)) (q (w 0x18f21ecc3d9001a 0x4c0a744178872 0x10f625e800d0022 0x1ec222bc1b50c1d) (w 0x11a63d784678b12 0x9f223cca050f3d 0x16a266c10b1602 0x47c08e80b90176)))) (q (q (q (w 0x3d400385f8823b 0x276c35089e481eb 0x13be0af89d689b7 0x3fa1ebc3d70b9d) (w 0x164c46445278936 0x14ce2158a868a53 0x18945768a8104a1 0x10c41d288888a8b)) (q (w 0x15140e18aec8aab 0x9bc0e1851a8afb 0x1ee03d8af48bf3 0x262a0dcc0db0371) (w 0x106a304c493116a 0x9f2305c1a303f6 0x4ec38646238542 0x4400987048c4f))) (q (q (w 0x18fe38b800d0e2e 0x4c008800d0c81 0x340a54641908a 0x343ac46538026) (w 0x19ee3ff80130022 0x1a0e00c82bd0f2d 0x1722349c29d04f5 0x89c543469d853a)) (q (w 0x772113c0cd084e 0x1a860048025035e 0x1b363d58b390f39 0x185200ac0110029) (w 0x1fc0f046158026 0x1c9e0398ab08e0b 0x5923aac1c515cd 0x22da0b2c5890b26))))) (q (q (q (q (w 0x11ac39a477182e6 0x1ffe141829b13b6 0x1d6a422c07f116d 0x1eea427c1ff03f2) (w 0x298c20d48578032 0xb8c520488782e2 0x8bc116890a9117 0x22d627f8b34912b)) (q (w 0xe22464c0250829 0xba246ec8711496 0x24362b1892906e2 0x172a488c45d0b7d) (w 0xfe448649198b36 0x16140588a1487f3 0x8dc11a85c8921b 0xffe21d83fe9253))) (q (q (w 0x5d249ec3d112fd 0x2bd2151c29f0546 0xe74404496f8336 0x25fe2498495084a) (w 0x9f414081bd0561 0x27260418a30930b 0x287a4ebc07d1375 0xe561768423072a)) (q (w 0x782211cab10fc1 0x109437e40838106 0x29ea4bfc97f0926 0x29ea022c743008a) (w 0x114235886b006e 0xe6c37c404592fe 0x24124bfc9d10dd6 0x1c324e8c46b028a)))) (q (q (q (w 0xe743fc4a01884e 0x1fe6249849708ba 0x7de0cd81f703b9 0x28361278a0d0e11) (w 0x93e12789dd0e19 0x9ea329c0110ca5 0x212c30a435f86be 0x212e28a8a2c8c2b)) (q (w 0x27763e8806d0dcd 0x284e24084891475 0x28561cd8a830901 0x28b637f845d0ddd) (w 0x28c625d84b70b5d 0x5600680130029 0x3ca2f5c5d30bd5 0x294079c5d50bee))) (q (q (w 0x17de25184d08bab 0x28ee222887d0885 0x4400680130c61 0x15840e28af48c63) (w 0x19b6256866c9483 0x2bba525c2ad0e5d 0xf244b24a4f854a 0x102c123840c8793)) (q (w 0x29ee0dd8652848f 0x18921dfc2ab077d 0x832540c15f0552 0xb2a541c15b02be) (w 0x343af4a8b8412 0x18c23afc0130022 0x10c440446319092 0x208c3af48498e1e)))))) (q (q (q (q (q (w 0x2a9e21887ca8ebf 0xe7437e84310db1 0x2ac624984951092 0x5255fc6530d25) (w 0x10c443540158de6 0x2a9c38546f38e46 0x2b062358742954f 0x2b26399846b1015)) (q (w 0x125c249845d006d 0x2ac422e86f2806f 0x1c8c213881c8de7 0x2b06560886a95b3) (w 0x218a01bc6f3006d 0x124c24a88490736 0x51441546f3891e 0x1cdc417875d1052))) (q (q (w 0x20020a2c7ed105a 0x20243758805164a 0x57c1df475d8e1e 0x20bc58d87f8877f) (w 0x1fb65588037145a 0x1fe6403839d0df5 0x2006339839d1665 0x1892403c2ab1515)) (q (w 0xaac1a04863953a 0xaae155853f095e 0x2bd21a0cb2b0f79 0x56410584af89fe) (w 0x8360e1820c8a7f 0x1eea4d0c4e51341 0xf2a516c70b084e 0x1f243e5872d0b12)))) (q (q (q (w 0x2a2e00c870b0f9a 0x180254ec3671659 0x6415f46018032 0xabe42082ae857f) (w 0xaaa11ac23509dd 0x2ac05442ab82be 0x13be05189268153 0x115a307c1430c1d)) (q (w 0x51c0b244578286 0x210605188aa82cb 0x51231cc0190c71 0x12ec0b241459042) (w 0xfe605183f882cb 0x266225dc39d06f5 0xf02410c2e312b6 0xb8c52443c185be))) (q (q (w 0x22ae4a383e907ea 0xb343fa8a890fd5 0x1bbc22f86da8fd7 0x249e33e8abe8feb) (w 0x20d24ccc4e51509 0x2c743dd4a498a4a 0x1ef4232872c8f77 0x147628e885a957f)) (q (w 0x2bee14c82970565 0x2c0614c82970c29 0x1f0c37289990f7d 0x13ba4ccc0190f8e) (w 0x74c1c4407b80f6 0x298e53181da963f 0x26660f182011331 0x1a32594c45f1059))))) (q (q (q (q (w 0x97c2404b2b8b1a 0x9ba078c0f108be 0x1fc425c425f8296 0x291c4884b2d8ed6) (w 0x117c441491188ba 0xa043118af0948f 0xf1422d83969667 0x114a59bc45908aa)) (q (w 0xb5c3e8447b88f6 0xc3a5a0c7df0faa 0x41431e4b5b863a 0x6543604b618202) (w 0x29b602c8a6c8d83 0xb74172836913e1 0x1b925b2c6cf070e 0x8cc55e4b67873a))) (q (q (w 0x23f44748352957b 0x2dae58287d096d3 0xe1a5b6c053025d 0x11ec3f343878752) (w 0x1f4425282da8753 0x11ee3f187d50fbe 0xa021e4c3d50791 0x43431a4b6f8342)) (q (w 0x25042a7410d801e 0x195425f855e8a9f 0x19561f189b48c6b 0x14224a0c34b0219) (w 0x8243294b71926e 0x39c05e863696e7 0x2cb62928b2c96eb 0xa02000c001155d)))) (q (q (q (w 0x104c5b24aaf9292 0x1ecc23485ba8827 0x5560aa825e96cb 0x136a12fc4690f65) (w 0x26043c84b7783e6 0x5560a781549303 0x2c2a5bcc0bb01c5 0x2c2e07180e50176)) (q (w 0x2dda5bdc1a11575 0x17445b64b778522 0x68c2fc89a896db 0x93e127879896fb) (w 0x217c4058acd105d 0x2dfe06a897290bf 0x1b4400c8010929 0xdb43434b81873a))) (q (q (w 0x1a1e524883686db 0x29c2524c6671599 0x1b41bf4a7185ba 0x1f443ef86e70672) (w 0x2e161cf8b769707 0x19f25c3c3391701 0x12ba5c4c2190336 0x1ac2ea44af82b2)) (q (w 0xdec2208acd0082 0x1254339890f1182 0x9f22eac339073a 0x258a5c4c27f1712) (w 0xe6c42c4b8b914e 0x2e361bf837d0672 0x2a4a5c7c6871079 0xd9c4834b9181f6)))))))) (q (q (q (q (q (q (q (w 0x86443c437186e2 0x1d763ae87fa90f3 0xa74312886314cd 0x2dce1058b7294cf) (w 0x2b9c10c81fb0cf9 0xa7447881a30d26 0x2e4e15e878c8cfb 0x194619c86510881)) (q (w 0xe4c034806b0cb9 0xbcc19c83b506fe 0x8741b488d2972b 0x1cba5cbc3b30ac6) (w 0x2341bf4b99826a 0x76c46481dc811b 0x10b421786369193 0x2e6e0d189ba885f))) (q (q (w 0x14e25cec6c70b95 0x117c3eb45398736 0x2e7e09881390e5e 0x2a3a5d0ca010fad) (w 0x2e8e1798339173e 0x4d439780ed14ad 0xe741cc806b0fae 0x2d040208ba30dce)) (q (w 0x199c326837f06c2 0x2a3c32f865b0c96 0x1f3c3a987d9081e 0x10fc283833906ea) (w 0x2e0c15f404185e6 0x10a433588ef0c96 0x1c345a084d7019a 0x1f3c3ec812f01d2)))) (q (q (q (w 0x2421b0c0c3087e 0x12841c7870d01ba 0x2d042048117083e 0x19242f8866711ae) (w 0x19c1bf864f0c8e 0xdd4231846106c2 0x2e6421f808908b6 0xe7450086188113)) (q (w 0x141c19c80890fae 0x1b9a044c04105e6 0x2e82044c089173e 0x19a446b84090272) (w 0xbcc19c80890882 0xd84210870c81bb 0x102406e86e70726 0x2a54334806711ae))) (q (q (w 0x104044844110ce 0xbcc1ba85070672 0x22652983788083 0x70c1078ab50941) (w 0x68c48389bb03ba 0x1d243ea83390fbe 0x3343cc40dd865e 0x3a459e888d06c3)) (q (w 0x1f543e987e307a2 0x10a61ce84948843 0xe52210c4210e19 0x28bc12e85ef06c2) (w 0x4e43ea87d7084e 0x1ed43a987d90212 0x1c3400b80e90032 0x135e19c87d086c3))))) (q (q (q (q (w 0x23be08580ad128d 0x1ed413d82a1149d 0xf440204a018032 0x236e46d89f6949f) (w 0xf4402083fd0fbd 0x1f4400c87b5087e 0x14cc2c488da94a7 0x4640d18aba94af)) (q (w 0x643da87dd14a6 0x2a563ea8881080a 0x2ad63eb84651731 0x27b403b84df0659) (w 0x2d2c01c81fd0762 0x11c45998473027e 0x1f8c11f87e70c66 0x93c293842b1286))) (q (q (w 0xa0c47785c30fca 0x116c09281a30336 0x26d44f5828104fa 0x40400784050fb6) (w 0x1c3444080ad0156 0xe600c87b5025a 0x232c2208b4f09ad 0x196c3f387d70cce)) (q (w 0x14cc52b83d1148e 0x116c3ea87db0fc6 0x93c4a1842b0fbe 0x1c3420287e5094e) (w 0x1f4203bc1250e5e 0x10341758a07160e 0x161c2d986bb11b2 0x1f9444084051286)))) (q (q (q (w 0xb8c21d851083fb 0x7fc36f85c705ba 0x5c452381df0fae 0x1afc599872f0b0e) (w 0xf4454a87e7055a 0x7f43f1828514ae 0x10143f2824f0856 0x1c343cc800f0016)) (q (w 0x4044408a210faa 0x3c03b80190f6a 0x1ed408088811442 0x117455a40778032) (w 0xe403b827c8763 0x40405580ad025a 0xe606180190f6a 0x2a3a03bc2610fc9))) (q (q (w 0x276a26bc339160e 0x7fc57845118506 0x5f40fe87e10432 0x296c3f2824f0856) (w 0x169c3ee85278c8a 0x1dc3f184d7078a 0xbdc3cc80c30762 0x1f543ef80190f6a)) (q (w 0xac50387d10e1a 0x1de4408039118e 0x1c3417b80c30a4d 0x231c0158a070fa2) (w 0x643da88810072 0xf14293c5a70fba 0x1f543ef80c309ae 0x231c0158a070fa2)))))) (q (q (q (q (q (w 0x1f9226bc8810072 0x110433488d70a66 0x30c26b87e307a2 0x281c3e883390e1a) (w 0x220401c88c70056 0x2e7226bc7df0faa 0x2d2c0068b330542 0x293c3ee8b1309c2)) (q (w 0x22043ed87e3050a 0x643da87df05ee 0x1f741e280408b87 0x170c3ef85a70a4e) (w 0x1dc3f384d708b6 0xac4408a070fa2 0x4a43ea88c70052 0x1de20285d10072))) (q (q (w 0x112423a89c7128d 0xa7c13e8231024e 0x1ed43ed800d041e 0xab2026c04d0032) (w 0x1f8413e8a9f0a4a 0x1340ad81ff043e 0xbdc5898a5b03c6 0x4a44f788c70fbe)) (q (w 0x1b9c44080190f6a 0xfa2093c7d7027e 0x29644a3835305c6 0x2cdc52d8127012e) (w 0x30c20287d7084e 0x27bc463870d0056 0x643da812900ee 0x2612093c0391102)))) (q (q (q (w 0xfdc0ad86df043e 0x1274468820f130e 0xdd4136888b0766 0xbdc58981350272) (w 0x4a44f788c714b6 0x22ac44080190f6a 0xe420289ef024e 0x1ed403b81291102)) (q (w 0xf6c4c341278032 0x643da849d11a2 0x27941e283a88463 0x23642f087e10c76) (w 0x134339867903fe 0x1f5c09f8427092e 0xe3c04b81e30462 0x9b44bb8b1314b6))) (q (q (w 0x22043cc87db06ea 0x1dc3ef812905ee 0x1c3409380190f6a 0x1f82026c039118e) (w 0xe741cd86e7040a 0x236452d8673092e 0x22043cc84270c76 0xee422a42318e1a)) (q (w 0x1aec2da84e30abe 0x1f9412788d90856 0x169c1508b6b081e 0x7fc1db800d1712) (w 0x1ed444084050fb6 0x15da156c70d0032 0x154c3f388af0a46 0x169c5b543a993ca))))) (q (q (q (q (w 0xea434f88d9081e 0x78c15687e1073e 0x30c2028b1314b6 0x10fc3ef82f71102) (w 0x4e4373812707b6 0x251c1e282310fae 0x1343e880770252 0x643da8039118e)) (q (w 0x2c4c4dd8010809b 0x174402640778342 0x864008404d880a 0x26ec01481491472) (w 0x22645598a211626 0xbdc094804d0346 0x643da87db1102 0x239420640398072))) (q (q (w 0x2002026c42714f2 0x130c3f24127873a 0xcbc09388af0e1a 0x1f8c4da845908b6) (w 0x28844c482830166 0x1e6403381a31566 0x1cc373890305ee 0x1ed4084812f1102)) (q (w 0x8c63ea80390032 0x123c45784c30e19 0x9f414187e30f32 0x251c1f280b30fca) (w 0x8c417b88e900f2 0x643da8109025e 0x116c3ea88810072 0x9144b48964855b)))) (q (q (q (w 0x2cdc43d801f05da 0x19dc19e83331646 0xe7424a8127084a 0x116c22482ad0fae) (w 0x19c3e787530fb2 0x1b9c04d89030f32 0x1f943f187df00e6 0x23a403c894707ca)) (q (w 0x424097823105ee 0x220401c80190f6a 0x1b2c1bd401f8faa 0x16241cf85250b7a) (w 0x8ec2b187e70fc2 0x283c197836906ca 0xa0c3f2801f0e92 0xa0413e87e303a6))) (q (q (w 0x251c05983dd07ca 0x1cc37382310fbe 0xbdc481807911d2 0x42409780671102) (w 0x101400c87b50faa 0x14f43f3401f8072 0x110445283b10fae 0x191c48786670ce6)) (q (w 0x159c20287db06f6 0x1f5a118c01f07a2 0xe7c1ce87e107fe 0xd5c16e82e30462) (w 0x1f6c097805306a2 0x7c21f8039080a 0x1082029c32f06ea 0x1f5c29e87e70762))))))) (q (q (q (q (q (q (w 0xb74171864b0976 0x111c1a883570cd6 0x1f6c02980e9020a 0x10fc20280190f6a) (w 0xdd400f83d10ace 0xc5c4b24053865e 0x14cc04886190196 0x3b423184610856)) (q (w 0x1cbc38680ef022e 0x111c45287d7026a 0x199c46b86730882 0x191c324890f0be2) (w 0x1d4c3ec837b0c9e 0x7c1e884050f9e 0x27fc07784468463 0x198c32d85f50cce))) (q (q (w 0x1e6412780cd0a66 0xf443e787530fb2 0x4d420f872f0e1a 0xe4c1ce87d70942) (w 0x8c600f8231071e 0x2884122c12b1131 0x84444084dd055b 0x159c25189910ae6)) (q (w 0x14840d18880862f 0x1ed418b80190f6a 0x1ab400f83d10032 0x8c400f83390fbe) (w 0x2842b8405380a6 0x17644b4858b0c3e 0x28619d80190cb2 0x8c638680cd0a65)))) (q (q (q (w 0x14c32d801f0f32 0x2a2417680a080a7 0x19dc46c86ab10f6 0x32c46184930ce6) (w 0x291c5ae845f01da 0x1f5c38685050e5e 0x1d4c3ec81390262 0x32e00f83d10f9e)) (q (w 0x243ef8b530955 0x1f744c88a4f14a6 0x7c01c80190f6a 0x2d4a18bc3750ace) (w 0x2784286439382e6 0x19ac210891b0762 0x4bc07482751682 0xe420280190f6a))) (q (q (w 0x7c1e88567087e 0x1f7c19c81950fbe 0xc5c1c9889903c2 0x14c03389dd0ef6) (w 0x1ed41ba80cb0dce 0x14e00f80390032 0xe4c1848899140d 0x2ab2065c8ff010a)) (q (w 0x10142d64317884a 0x23a457e80cb0ace 0x1ed401c801f087e 0x14c3e888810032) (w 0xec43f340538fca 0x21cc2fb43a98b96 0x12543ef867307fa 0xd84373839d15ee))))) (q (q (q (q (w 0x3a407d872f08be 0x7c21f80190f6a 0x2c14097800906ea 0x59c1c98b530fba) (w 0x643da8039080a 0xec422f8a4a876f 0xc642da43db8032 0x192c35d80e5172a)) (q (w 0x198c32f88d90bea 0x1f641798041081a 0xffe215801f0ea6 0xffc207c5a70fb9) (w 0x1b9c3cc824f019a 0xffe3f2870d0272 0x13442c081670559 0x2c14206865f1122))) (q (q (w 0xff425184ad0fba 0x1e6444080cd11fe 0xffc38687df0856 0x7c21f8039080a) (w 0x1f941ba80190f6a 0x1ed41db8898855b 0x4ac4c443b78032 0x22040d183b705ee)) (q (w 0x1f5c1dbc0190f6a 0xf6c58143ff855a 0x1cc17b86e704b6 0x220400c87b500ce) (w 0x7c01c8449825e 0xffc3ef82ad0fae 0x1cba256c0530fc6 0x1ed407480fb04ba)))) (q (q (q (w 0x1f7c19c84ad0032 0xab43eb842507fe 0x14c3f1801f0fca 0xe3c275839087ff) (w 0x250c4f4865d0b0e 0xf14197833f066a 0x1014212831704ba 0xfdc1d4888c862f)) (q (w 0x3340fe83c507ce 0x1f94386824f0856 0xb4041827504ee 0x4040748405127e) (w 0x14c3f1812b020a 0xffc3e888810f32 0x1ed400f843f15fa 0x10ac49c40538032))) (q (q (w 0x1f843f2824f09ca 0x2b4c3eb83b30e1a 0x29640f1832f071e 0x68c01681dd119e) (w 0x32c3ee80531132 0x3a400f843f1102 0xffc3e8812b15fa 0x1ed407d872f0072)) (q (w 0x23a444040538032 0xe41ff87d100a6 0xe44ab888080a7 0x19a446b82308197) (w 0x14c22d83390882 0x1f4400f83d10f32 0x7f601c888111d2 0x241c49885c50561)))))) (q (q (q (q (q (w 0x2acc10b812506a2 0x28841b889ef118e 0x10fc06581fd0fbe 0x643da8053003e) (w 0x220401c88e90fc6 0x11243eb40cb8fca 0x23a43e8801f055a 0x7f606580391102)) (q (w 0x68c4c482f7025d 0x220406581fd0fbe 0xe601c80190f6a 0x127452c82ad0fa1) (w 0x25c1e140cb80a6 0x9cc52c8aef14ca 0x28042cd87d10432 0x121c5388485076e))) (q (q (w 0x77401680cb0fae 0x68c1b888991376 0x14c00f843f15e6 0xe407d8afd0202) (w 0x32e44080190f6a 0x192c1da83991729 0xd84020866b0dce 0x281c3e88041959a)) (q (w 0x1f6457f802d0fba 0x116c00f843f0ea6 0x2bf408280e900a6 0x1f7c01c80fb0e5e) (w 0x643da88810196 0x1d4c3ec804083fb 0x3a4029845b003e 0xe407d872f15fa)))) (q (q (q (w 0x643da80cb0fbe 0x9d412084868083 0x20c0ef849d0952 0x1f6c3e88b4f0712) (w 0x2bf4082801f087e 0x14c0658a9d01f6 0x1ed408082f71102 0x32e0fe80390032)) (q (w 0x1060658041081d 0x7c21f84050841 0x10401c805308b6 0xe624e838a803f) (w 0x106183812b0715 0x2df44dd8a4d041d 0x22041aa81a31352 0xe9c1d984b1071a))) (q (q (w 0x1f4418380390082 0x1ed457e8109020a 0x4ac00f87d30032 0x89430740398272) (w 0x15cc2b68069036e 0xdec0b4847b0a12 0x192c448891b0d5e 0x2d04252866b0cd2)) (q (w 0xaf41fe80dd0fbe 0x1e6444087e30fca 0x1f7425885a9078a 0x127424f85ab083a) (w 0x41407487d9071e 0x1ed457e80d50212 0x4ac00f87d30032 0xe41ba81390dce))))) (q (q (q (q (w 0x25a40db8b2a80a7 0x90c23d85090b66 0x19a42bf891b10f6 0x12943e787530cd6) (w 0x153a065c7e30fbe 0x1f84284839f09ca 0x1f9c11d85410a46 0x12940658acd0762)) (q (w 0x27cc3ef83590672 0x1f8c3ee841f0866 0x16a42d584a107fa 0x41407487db0962) (w 0x4e437381090faa 0x643da803906ea 0x93c3f288810f32 0x14e00f87d300a6))) (q (q (w 0x16a424d8aeb0839 0x1f4c57e80d500a6 0x14e00c87b5003e 0xe7c1d0868b0c99) (w 0x22454c847a8197 0x77c0f0832b032a 0x1f7417583750272 0x22643ef83390616)) (q (w 0x22040958053005a 0x1f5400f87d315fa 0xe400c87b50212 0x7c2d487d28113) (w 0x7840ca847a81bb 0x116c566866b1236 0x22643ef80dd0112 0x14c185802d0fba)))) (q (q (q (w 0x4ac01c83751102 0x2bf4074801f0fa6 0x643da81090faa 0x146c29d8a908073) (w 0x14c474894680a7 0xf8c4da8471122a 0x16a44f78a3916fe 0x252456882810962)) (q (w 0x7c3e98039026a 0x22644080190f6a 0x122c3f085c513bd 0x1074175830f0196) (w 0x4e437381350936 0x1fc48187e50faa 0x129409782f70166 0x2dfc47483fd0fbe))) (q (q (w 0x12c4440803913de 0x1f8c00c87b50112 0x1f4c2d587dd0b52 0x2d6c25040dd803e) (w 0x14220b4c5ab083a 0x1b2429187e1030a 0x12943f287db1382 0x61620f87dd0fc6)) (q (w 0x6143f383b1047d 0x107c21a8433093e 0x16ac14180dd02d2 0x1fc12787e50fc6) (w 0x1f7c19c82f70166 0x1f5425888e907fa 0x2dfc09789030112 0xe444085a913de))))))))) (q (q (q (q (q (q (q (q (w 0x643da801f0fa6 0x10741fc85ca81bb 0xe7c17587e70fc2 0xdfc2c38589071e) (w 0x1abc45f856f06f6 0x74c23d86970d36 0x129406e8439032a 0xff405987df0672)) (q (w 0x23a403382f71206 0x1b9c1088b7f025e 0x12c404487d50272 0xe42d489ef0fc6) (w 0x1f7444080190f6a 0x7c3e987e50b56 0x4bc05a82f681bb 0x7c36887d2830b))) (q (q (w 0x11f42198168836f 0x61411c89850182 0x1fc474827d026a 0x11020c2c881025e) (w 0xe3c1e28411162e 0x22fc2bf837b030a 0x240c23d83390d36 0x6dc09788e900ce)) (q (w 0xa0451081950fbe 0x16ac4f787dd01ba 0x7c3e980390b52 0x1f5444080190f6a) (w 0x2dbc0db40398112 0x4a42d489ee8113 0x220400c87b516fe 0x49a06ec01f0fa6)))) (q (q (q (w 0x1f7a0c2c45b065e 0x11643ea83fd0672 0x264447488ff065e 0x220448180b30b56) (w 0x1f4c09782f70436 0x643da80dd003e 0xf6c555847a83fb 0x261c34a87d507fa)) (q (w 0x49c1bd845b0c8e 0x16ac3ee899103fa 0x86c05986e7073a 0x19c17b890300e6) (w 0xe43eb812f11d2 0x1f4c06e888111fe 0x7f600c87b5003e 0x2b4c373839b0845))) (q (q (w 0xe43eb833915ee 0x9dc09580e91102 0x4243ea80fb0e5e 0x8c600c87b503fa) (w 0x1f7c1fe8ad71131 0x220447f83750462 0x7f4095810901ba 0x2b4a06ec0190f6a)) (q (w 0x8c6467838f065e 0x3743e883070082 0x3ec084872f0faa 0x22040fe80e915fa) (w 0x643da801f0fa6 0x1f5206ec0390fae 0xc1c020872f0462 0x3a457e80fb0212))))) (q (q (q (q (w 0xe43eb80190f6a 0x10600f87d31102 0x25c496829f027d 0x249445882790382) (w 0x4bc0db81a113ae 0x1ed43e889030082 0x37444080390032 0x9f2020c01f0fa6)) (q (w 0x1f3c3a985d507b6 0x1f7c02080390fae 0x44406e88811442 0x643da81310dce) (w 0x1cc58886e68223 0x10401c87d700ce 0x4443978a210fbe 0x3744408aaf0faa))) (q (q (w 0x643da801f0fa6 0x444044812e8223 0x37444080190f6a 0x1c3451e87e48113) (w 0x10456688c10ce6 0x3ec397845f01d2 0x1ed404481090faa 0xe601c87d70032)) (q (w 0xe43ef84b107f9 0xdd404481050212 0x7c3e988810082 0xfa200fc0190f6a) (w 0xd9c1a840399546 0x841b9832c8083 0x34143408982ee 0x2c7c0d640dd8022)))) (q (q (q (w 0x4460dd8a6d06aa 0x28e20bbcb09111d 0xc8436741b78156 0x8c62bf8acc83fb) (w 0x4360d680590219 0x6aa11cca0d049d 0x7e4574410d821a 0x8ee0c785008357)) (q (w 0x8fe0a181470a1d 0x106c26989b10eb5 0x90e0d1884f03b6 0x1592127c45d0925) (w 0x1da44bd427989fe 0x7d45734287835a 0xc3214fc19b0532 0xa643ad4027804e))) (q (q (w 0x70c18142ad852e 0x2cc10f41c5838a 0xc2e0df8aec85ef 0x2c94376436182ee) (w 0xdce09d8137101e 0x28421d0c39b092d 0x117c40e880d053a 0x168c18d43a788d6)) (q (w 0x161c11983a71036 0x1c4409987350c4a 0x24121d3c13b101e 0x207423589e50912) (w 0x23ac0fa875b074e 0x152c13381e303f6 0x4cc39a8815038e 0x203c09b86ed074a)))))) (q (q (q (q (q (w 0x270c40d43a78276 0x11ac482867511ce 0xec62c385548753 0xea440e881b14ce) (w 0x20542a582cb0496 0x1bb438881330e6a 0xe9c09d880f026e 0xe9e42b879f0bbe)) (q (w 0x11ac36a88bd1209 0xe9c14e881d0ffe 0x4ec39a86ed101e 0x2d5c42b8133026e) (w 0x168c1b943a7902a 0x204c3cf881b0e22 0x2d5c1d388190b4e 0x9ec475804686e7))) (q (q (w 0x19f413785811442 0x68c0e3854b04ce 0x2d5c2ef8373053e 0x182c4c8404790ae) (w 0x68c14e82ad04de 0x2be444c43a7853e 0x152c137843909ba 0x9bc4c8829f0346)) (q (w 0xe9c0d1888f053e 0x152c2ef8373008e 0x7821d4cb5710ae 0x10e4082812b0ee2) (w 0x29621dbc1a31566 0x29c401683db8786 0x10409d812b03c2 0x264c29088b7089a)))) (q (q (q (w 0x48c1b883b71322 0x223c10083a9157a 0x2acc13d843915ce 0xdcc0d18047074e) (w 0x215c2ef854b16ae 0x18941198544808f 0x13821b9c19b06e3 0xe0e0ef85650706)) (q (w 0x1d6c42784ff02e2 0x77c2ad8110874f 0xa8451385c88753 0xfa615a879e876f) (w 0x2bb21fbc1a31349 0x133445543ff9252 0x27641de8a710212 0x222427185870aca))) (q (q (w 0x203c2a3835b073a 0x4dc099813b0dda 0xd4c3fb824b0e22 0xfdc16583ff0a82) (w 0x80c14e8ae70342 0x42426f83a8877b 0x276454e8085119e 0xef41d3895f046e)) (q (w 0x150457383bf07ee 0xa7410182cb07fe 0x205c1f487d30b5a 0x2c821d3c857008e) (w 0xea6465847d09fa 0x9a1dec17f09ed 0x9e40ef84e1063a 0x206a013c4ff02e2))))) (q (q (q (q (w 0x23844b0431d874e 0x15645738283055a 0x11c40b885709c6 0x11344da43a78a46) (w 0x22dc1a88a210162 0x944cd8381045e 0x156c4d488fb15ce 0x68c28d8ac50a42)) (q (w 0x205c1018b568163 0x2c42b2422f808e 0x8bc20d875b074e 0x215c0ce81a30a36) (w 0x2bd2058c047102e 0x2d5a0cec5610eaa 0x2b9c20d8351855a 0x77a1d3c857045e))) (q (q (w 0x9f409581290726 0x1d6c5ab82ad112a 0xe9c0cd822f095e 0x215c4b682d90162) (w 0xc7440e8047102e 0xd4457340b18b5a 0x2644121815b045e 0xa140d18047102e)) (q (w 0x2c62ef88570162 0x22242c389c51089 0x90e40d880f1686 0x90c590849d1231) (w 0x77c0288565071e 0x61c0c8824b1022 0x177c14e820b0596 0x205c42b80b10eb6)))) (q (q (q (w 0x9944034051808e 0xb6602388170487 0x6b44a189c50895 0x1a744ec80550a6e) (w 0x8642ce86930c46 0x205c14e82d900a2 0x2d5c42b80b1008e 0x2141ad87f680a3)) (q (w 0x1c44407881b0b46 0x4dc09d8b4b0dda 0x1e7c5ab85df055a 0x1ea02ac4e310ae) (w 0x2b9c0c881a30b4e 0x177c101890b0356 0x2c4023881716ae 0x15602a805110ae))) (q (q (w 0x177a0d5c99d14f1 0xaf43cf422f845e 0x6764b7819c855b 0x229a16cc101009d) (w 0x9416c8a211246 0x6740d181db03ba 0x205c058805100aa 0xab43c0822f008e)) (q (w 0x11ac304404790ae 0x1ecc3d887a311c6 0xb5a028c72b0f5e 0x1e843ce87ab07a2) (w 0x18454d40558f5e 0x274a058c13b0f32 0x240c1d7422f80c2 0x1e9c058822f13ce))))))) (q (q (q (q (q (q (w 0x2c609d879906ea 0x8be4e085a713e1 0xab62ac84d5172d 0x159416380610f31) (w 0x1b3c1fd82ad0b96 0x8bc2a089f305d2 0xecc3d389d3064a 0x1db413d422f8162)) (q (w 0xb5e00c8796855b 0x16b44208111055a 0xbfc18083210b8a 0x232c36789df05fa) (w 0x1e9c117847d08fe 0x7f2117c0b10766 0x135432b41fd85ba 0x27ea0fec1fd0d9e))) (q (q (w 0xdb41b3818f12b2 0x63e1d983b903fa 0x8bc0c7843b13a5 0xb8c16e87a70162) (w 0xb8e2d58412855b 0xb8c15681fd0dad 0x2c4117818f13a6 0x234a058c7a70766)) (q (w 0x1d320c7c21d06ce 0x7f6266838d0102 0x6ec44080870595 0x7f42268349035a) (w 0x22aa0fec5a71282 0x876005800906ea 0x8be3d889a30f51 0xab61f183e1043d)))) (q (q (q (w 0xe5c249856914b9 0xa7402842e3884e 0x2524171804685d3 0x1ebc19787a308b6) (w 0x22b412f42e3832a 0x1c241718587035e 0x1eac2268b690186 0x19ca12fc36700b2)) (q (w 0x1eb448285250bce 0x1d41c086e30ac6 0x87c3d980ab025e 0x57c0df81bb115a) (w 0x97c0d881ad12c6 0xcbc3d1845b0b0e 0xd4c0ca87ab089a 0x2b4203ac36700b2))) (q (q (w 0xba20d6c5ab03fa 0x4cc0d681b18506 0x21445c88810d06 0xdd42d385ab070a) (w 0xac0fe8a32835b 0x258c4b980ab1472 0x16ac2d3844d1102 0x643cb836706a6)) (q (w 0x1d40d484e083fb 0x11345aa8ad10052 0x21ec2d382850f62 0x11e43d184930cee) (w 0x4fa03ac45b0b56 0x144239829d0756 0x127403a8283024a 0x169c2d587a70716))))) (q (q (q (q (w 0x14203ac36706a6 0x11dc4f384750506 0x1d418482ff16aa 0x1e9c00c879703fa) (w 0xd9c1a985a70b56 0x2202028c44d025e 0x14404281ad0276 0x11345b6836706a6)) (q (w 0xa44b940518b56 0x1e8a03ac8991442 0x4dc09d86e31702 0x1e5c03a87771102) (w 0x12a452d41a98032 0xe2c1c6851514ee 0x236420682f30f3a 0x276422d84930ce6))) (q (q (w 0x169c2bc87a90b92 0x109c015860d0186 0x25cc011813b0f46 0xa7413e8b7f008e) (w 0x225443140238e12 0x2a0a0d6c15f050e 0x17240d680750a6e 0x214410f86c70446)) (q (w 0x2ac306802316fe 0x2c42011c29d04fa 0x1eac3ce87a100da 0x69c1c684190eee) (w 0x8c02c85d10342 0x183413e80ab07e6 0x4dc371812d053a 0x4ec3d181330e56)))) (q (q (q (w 0x84455b87aa8047 0xa0c13f827d034e 0x1ea43d884691316 0x10142d585a912e2) (w 0x22541ed41ad8ba2 0x27ac0af8287128e 0x1ddc5c0879c83fb 0xb7c0fe80750692)) (q (w 0x27ac4c3832f091a 0x102c3d083c508b2 0x2dfc1f980471106 0x4b406180ab043e) (w 0x6b446c81370dc6 0x19cc355867511ce 0x11ac384828d14f2 0x4cc395813b0f46))) (q (q (w 0x7f63d780230f66 0x9f414186090f61 0x1c24146846b03fa 0x4cc395813b0f46) (w 0x7f601187b30f5e 0x7f414081b704fd 0x146c4d387aa836f 0x17042c885930a46)) (q (w 0x9fc2c082830b7e 0x1d2c3cd87a50502 0xfb429441fd8f62 0x1234296852b0b5e) (w 0x143c4c3850d098e 0x1e6c3d287ab06aa 0x97e19787b30e96 0x54c12b859313ed)))))) (q (q (q (q (q (w 0x91c02f86030a6a 0x28ac1e980ef0bb2 0x65412f83490f42 0xe3c1b2832f03fa) (w 0xbac3ce838b071a 0xbcc1788a0b078a 0x1ec4205840d05f2 0x159c2d389710f52)) (q (w 0x239c43d81ad036e 0x236446089370d56 0x19e433a86770bea 0x11ac53c867f0ce6) (w 0x1e6c3d280230f66 0x1b8c09680c30e96 0xa34099872b026e 0x8e384813b0f46))) (q (q (w 0x1d320d6c28d0925 0x16a406a80d313de 0x27bc2d38644836f 0x129c4c341fd8342) (w 0x2142d389430232 0x1d3405685ad048f 0x1d40db8b5512e6 0xca4474808503fa)) (q (w 0x1e9c028897684bf 0x1e8c46587b280a3 0x1e845a78a4714ae 0x1e9c092872b00a2) (w 0x78c16140518f62 0x198c0ef81258c5e 0x1e845038a8709be 0x11e411c8051130e)))) (q (q (q (w 0x2b412387af04be 0x25cc14187990e12 0x8c02380750e9a 0x30c0db81fd16aa) (w 0x146042832911d2 0x91e2ae8b4b041d 0x7fc09f82a31711 0xeb2058c7a70162)) (q (w 0x22a43d187b30d86 0x8e405887ad164a 0x1ea42d687b108f2 0x1eac254824712aa) (w 0x23a43d380750046 0x25c37181e30e12 0x239454340b1810a 0xb5a09fc427092e))) (q (q (w 0x9b404181bb0162 0x278c06a802b14b6 0xc9a058c00911d2 0x91e270855d1696) (w 0x97e042889905ad 0x2b5c24289d90bf1 0x18a413d8933144e 0x68c4d484370406)) (q (w 0x4cc09d8137021e 0x5bc00580090f4e 0x3a456987a2850f 0xe343d0838f065e) (w 0x2c407d872b132a 0x21412f802d14b2 0x2df42c0827a8547 0x57c52689b9111e))))) (q (q (q (q (w 0xa8c24e83b3041e 0x5bc0d189a9012e 0x26541c68347050e 0x2c412f802d14b2) (w 0xd1c14388a3010a 0xb41c68a59132a 0x97e04280b104be 0x4ec3d68b770f31)) (q (w 0x1ec2143c38f0766 0x110c1e887af062e 0x1e8c24a86731182 0x90457187b3050e) (w 0xe3c04b84a90dc6 0x5c3a587a50f4e 0x3ec3958b4f01d2 0x77c18380470f42))) (q (q (w 0x1eac18487a9010a 0xb4041827704ea 0x97c0048109140e 0x1eb204bc0b105ae) (w 0x246c28685250c6a 0x2b8c22287b30cd6 0x63c1b4832f0b9a 0x9d404b81110712)) (q (w 0xb404181df032a 0x2d3c39583070612 0x42407d87a1140e 0x3a412f87ab05ae) (w 0x20e04280090162 0x146041805105ad 0x1102041c13b1145 0x199c0718055022a)))) (q (q (q (w 0x14cc331865b0bea 0x1ec423c823907a2 0x11c38485a70f5e 0x1e843d5879d0672) (w 0x10342c388da80ab 0x1ec423c823913da 0xbcc04bc0470e12 0x1d402380550f52)) (q (w 0x30c4b980d3015a 0x1e740418329025e 0x2c609d800f00a2 0x116c4a3832f0351) (w 0x181c5518459025e 0x1e7400780b10206 0x7f447f40b180a2 0x2c43a682d70652))) (q (q (w 0x169c10e80548163 0x25f433140558f3a 0x8e42c1840d04fa 0x24455894708f2) (w 0x44602387990016 0x192c072808d0c99 0x1034331865f0bea 0x11c38484790472)) (q (w 0xbcc08887a10672 0x1d43d580550f52 0x11c06180090f3a 0x1b8c4518a5b03c6) (w 0x4bc09d813901aa 0x4a402ac0b100a2 0x7bc0c1408d8e56 0x4742718259006a)))))))) (q (q (q (q (q (w 0x19bc3d685fd15ea 0x11941488acd170a 0x1d2c3cd87a50f66 0x2cc428641118f56) (w 0xce44608937159a 0x1e6411c82c2822b 0x161c34685b08307 0x118c2e587b10472)) (q (w 0x1d2c3cd845b08c2 0x2a5c3d7418f8442 0x143c28684a50a46 0x172c2ce85ac8353) (w 0x1841e2845b083a 0x1a6c2bf8447159a 0xce40ba81110352 0x1eac0ca819b04ea))) (q (q (w 0x1ea407489a903ba 0x232c24d80888223 0xedc2e584a90ab2 0x5d41078a270542) (w 0x126c19640898f4e 0x26dc11d849d1196 0x7443d3808903f2 0xb0c12c811c8113)) (q (w 0x19bc31785fd02eb 0x1ecc2328291159a 0x1e6c3d287ab0112 0x78c3cc86e30e96) (w 0x134443a82c28113 0x11c13d82f30506 0x128c2588ad70472 0x78c0e8808907fa)))) (q (q (q (w 0x8401687a90222 0x1e740b3817302de 0x1b8c07480170012 0x2263d087090f32) (w 0xa3c34d818f0461 0xce43cc81830352 0x44608a86bb0c56 0x5d6232829102e9)) (q (w 0x16d417584e312a9 0x8e423c804704d6 0x169c2d587af0f62 0x191c5718a488307) (w 0x154c175864d0a46 0x6343d6802f073e 0x1ea40888a7b03fe 0x1aec0ba87b30306))) (q (q (w 0x45431585fb0d3e 0x9d40f187ab0672 0x7840ef8899032a 0x20c08487a10112) (w 0x4ec37187990e12 0x154074808d0272 0x1e943d380b1002e 0x1443ce874b0f36)) (q (w 0x20e09580558e56 0xc843d682df1081 0x10740f181f3061e 0xa0414180b30586) (w 0x2892044c5ab04fe 0x128420e845b078a 0x1b341bf838f05d6 0xce416d869b117e))))) (q (w 0x1ea43d584a50f3a 0x68c20289710b56 0x19c0ca89490f42 0x643cb8061025a) (w 0x4ec3cc805500a2 0x11b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,810742502202146832),(12,59),(14,1349335297463611990350640413746811213680492578),(15,1572928),(17,869297542755704886),(19,596756922740528242234702028969),(27,12987642848256983834715),(28,8929210537655790100622),(31,981886983818403975),(32,995415378242396298),(34,106394770212927811797917783),(35,1753174),(37,124824321182498850242396171),(38,37782510923159113797148694),(39,792729753094414482),(40,13892968502),(41,76170997623352613229904026),(42,1013406133895938102),(45,16616688715103144019930474951534026758),(46,130305752514731),(48,1777729),(49,1135037413930541228),(56,8966176081197418266670),(58,71031291772857638706069642),(59,68915671611061580860604555),(61,76171219020333934464827560),(65,1013406133896044598),(67,846779546699415706),(68,239472160930009633894425106182362569924926070145335313),(69,129207985979598),(70,8302003203307927207990),(71,386607293668238145668766643469147292467217),(75,4746653364357842000812718944600086),(79,156547503123621811077211596800599509188642),(80,18883790203997072347231975723149800294658798571201947991425030),(81,16175112368),(84,103366643605651),(101,2454451368833296762613055762251793),(110,8412526041763293757582),(117,9298194954321929101383),(120,34156102444244244965580829),(121,163425615864559321056148537350),(122,222849156487367540645478612998),(123,86322065752118),(124,436900297252978704),(126,106115489988781),(127,15034163414),(134,73148646149317538956542123),(140,4746653365566915461932287771361414),(142,3166841946425577600608726120151796729356886022),(146,1950155949793050680),(147,3579082724901046591502),(158,9298240000218438680622),(159,34760196392146288641253398),(160,14905428604010761609222),(162,7160314585017706997022861365559384),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,9298240006262598221958),(171,99515601338502),(178,37783396502000237560561704),(180,557139516568461757534172266630),(181,12987588805061455388760),(182,12027736546106405347334),(187,1089974476467544234),(188,126455515504774),(190,299615645461891783585207615510),(192,264157013802066686670622294039328351100254361189892121),(194,8154375164635593711630),(197,1761465),(203,163425616307353245215308726278),(204,10994736881380318609451),(206,76171219020335034714685615),(207,1058452027854921882),(213,37783396443450692887576605),(214,1585320401322819609),(215,1053944578930204810),(216,599230686756098234477129728054),(219,7932942221043028910134),(220,1667429984654162608962380309386344385937993537945700802566),(226,1067482316853862573),(234,1085473624813813926),(243,15705358563),(244,4169450602750334590993),(251,842269349196734606),(254,6899870498174692081803),(262,8855504605810728960144),(265,1002755310541218761608228102150),(266,11289920815357093109778),(271,133052988022930),(273,1139516821147680944),(275,284755528881373902947058376729),(276,82209907568657337390530567),(279,13872987433472191037494),(282,1139542662825058485),(284,1572921),(287,199018785882147),(288,9335115476167445512380),(289,139104395731117),(290,1058448728514674843),(291,571996610170284746407102693518),(295,1585335794821455960),(296,134706416484532),(301,1094478076094660755),(302,3579078226249221644314),(304,37783396492986990186651673),(306,1515693),(308,8265069165717538734161),(310,936862533691826311),(311,9298240006267967209642),(316,1085494517749383337),(322,16242262243),(324,8412584591307564245134),(325,16241770610),(326,53332287078425),(335,106115422871725),(341,1139543762403860653),(342,986406530055569587),(343,8486371567602402451558),(345,98967590600824),(348,1914160141344309296),(349,846818694760842776950768074774),(351,213859307012142),(362,846824135148410040490903928854),(363,1523766),(364,842269899086971035),(365,13355924648408021327914),(379,133055068405939),(381,194620672491619),(385,1058449279075877039),(389,9335142475773030801579),(397,4464634536726974890009),(399,3579064711052628934670),(401,569517102945257209550647640198),(404,102814740168758),(405,65592158611273731009527943),(416,8265123232005697019962),(417,16107552880),(423,29319845722928921377816598),(429,36573843403002462444134417),(430,68915893012529460567990440),(431,8633923006042299809964),(432,76473487161536517422612653),(433,126034501605920164077453324),(437,9335137998014611202235),(440,76473487395749536770449580),(441,5132048865247069841195498600784043),(443,37783396461465089517789209),(449,596757225156504630374375481510),(451,8892357580805170086086),(456,4464634540575601393744),(457,8523238031402606968974),(458,436896997912944662),(459,3579082729849721864214),(464,1585329197751664719),(465,116009685147786),(468,76473450461725696653500592),(472,74051171072421962627358737),(474,100949254004974105169363023),(475,1139540460647653546),(477,120408201453623),(478,2271889873848535090615370587144226),(479,1139543762806513837),(480,1008923428546789520),(484,19109680895795185690677187267669344262),(485,37783396497493886268317721),(487,6973711486325084610614),(491,963152110539021030930667094022),(492,9298248983227028275317),(504,127243722573444371188432916),(505,13355901074),(507,9335137998015013806255),(508,1085489020795486384),(510,71032730812578761746538634),(522,128108541042822),(523,6936818038312860172408),(525,1040428282691272873),(532,1585320401323024401),(535,123314123386405014953541657),(539,869298644482064438),(540,103366643761299),(542,124806650757288),(555,247606446115881703097323814922),(563,68727329415222),(564,133049296527414),(566,3579082725451138416654),(572,14362026038),(576,1585329197751697487),(577,9335137998015148269772),(579,1135030266232520860),(580,3023201),(584,15637995687),(588,96217066496016),(596,130307833077937),(597,129204361674891),(599,9298244509318174343337),(600,1859799),(601,138554908508340),(602,29922832695026112912244742),(604,2535581007851665260734022372622370),(605,12322861933837510909966),(614,986399381686542483),(620,1080994218401956012),(621,37783101309053563100954672),(631,1085497268004847784),(636,13282196222757367775272),(637,13282196226605859799080),(641,128108541313192),(648,14020376745075893166172),(654,8929287092249566265450),(665,103367622207080622914215958),(668,4169401058206027399182),(671,9298244509318174482601),(674,76473487395749536770457772),(675,123159664599129),(676,113809252540462),(680,13577348635934797389872),(682,36574286196927721115951121),(683,309521584070576447957271765017),(702,76473487395749536770457777),(715,13724918087124272185396),(716,34155069318466083049578510),(719,1053944579265749130),(720,1022601344229814078840305811543),(722,8633945522390900760714),(743,14351864145614343323654),(744,14362534027),(745,14499438098204019736582),(746,17780392065163277217908578819422519313),(747,14315123789751604543522),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(751,14362722390),(752,3481969),(753,644068078464188462),(754,3547439),(756,262474119589653374185372729350),(757,9998432544218889142278),(758,11678122000),(759,2028466291749516073564784185065478),(760,3547409),(762,3547417),(764,9298240006267967250602),(766,3547421),(767,14647165183078376472610),(768,219906620964910),(769,128452353245149422426865676),(770,126034796753829742013726740),(772,37783396492990289057349692),(773,8671010152272834715817),(774,1139516821147566234),(776,3285319),(778,1089970077414260850),(779,3350827),(781,3624108048),(784,3547447),(786,9335151511563211866284),(787,15100018712),(788,8412584591307564245127),(791,3547457),(792,1080962878159519856),(795,15052993570294320398402),(796,70729761208660938741301345),(797,12618009843415447429145),(798,80273610948728),(799,98967590600728),(800,1053941280395296874),(801,109412615340170),(805,3481935),(806,12322906976431257542726),(808,32342160285473544417697806),(809,1026919682631098536),(810,990912328974688403),(812,2028466290842674116885172300431366),(814,2028466291749516060052333485178886),(816,606628402351149900110441873456),(818,626471413208682846405227020459),(819,3416411),(822,73450951463264433928257740),(824,12483674158),(829,927840490828922958),(832,106115422896285),(833,1523759),(835,8855491120847081283680),(836,103366643761295),(838,2454431560583041301546289728946210),(839,309519165923789313520106438673),(841,1139516821147631786),(842,3416427),(844,1085481323207401670),(846,1139544861982597307),(848,70729023428980979902242951),(850,95663350464535),(851,1053958323832209555),(853,3383667),(855,3449203),(858,1035891143395270710),(860,792695114384089142),(862,1094478076094881962),(863,4464634531228745654297),(864,1630433368712503394),(867,134706416214162),(870,100953939941839588544659470),(889,1585399024054968412),(898,96218677297287),(915,132502896590993),(927,8855419025868775497821),(930,1135026963334570077),(932,120960977551547),(934,80273610948662),(936,837749804301860922),(940,927821796849270862),(942,72544035688071232769081400),(943,981883686357368922),(945,1008886590141939808),(946,125903880405126),(951,810743601982406702),(953,1139540462862344379),(954,1135006073687965820),(989,117660227149882),(1013,12618662935181008764995),(1014,12987642854858214735969),(1018,8043483056850581823504),(1020,8929151952371149709393),(1027,1139543209829400749),(1040,5111763977949582048308019441533072),(1043,564558995484809328130700501135),(1060,113256207949902),(1061,1067466375008968842),(1064,8929070911222122234002),(1067,14362820694),(1071,856730678146176996341057290266),(1073,9335151511563211866289),(1075,27808651527896491276943374),(1078,12322888955985366491143),(1079,125359158403281),(1080,113813011112078),(1081,3383655),(1083,126458870415449),(1084,1094478076094881819),(1085,3449209),(1086,2332724719933924086383570313297926),(1087,41875428505735136145129659192727617550),(1088,1573038),(1089,34760196396652087829258262),(1090,6510288950),(1091,70730683680984159992774825),(1092,4464634536726706651192),(1095,1089974476467503274),(1097,102266662387880),(1098,1085473625216540847),(1099,309519165923762284772831928334),(1100,1058448728514674830),(1101,15033114711),(1102,4612172460519363936285),(1103,113808983547975),(1104,1585329197751664657),(1105,1573050),(1107,1094477525801844870),(1109,599233709255209296722970951818),(1113,1139543212648317130),(1114,9335137998015349260457),(1117,14631157850),(1118,3514721),(1120,3383643),(1121,3579082731499056414794),(1122,1134987379708313724),(1124,1049465168827113642),(1126,2535600817008393658009086796701713),(1127,113813011087535),(1130,34156139369251542462447686),(1131,3449175),(1132,3383639),(1134,72543814313632103021019278),(1135,1139531116543705242),(1137,123159664336950),(1138,2892119),(1139,3416445),(1140,113811198787734),(1142,113811266068650),(1143,70730241049204429214081162),(1144,16980418748),(1145,1139516821147631770),(1146,120409073827982),(1147,15436791923),(1148,102814740168794),(1149,1058448728581857446),(1150,96217603424395),(1151,102816082477195),(1152,4169450606599229603919),(1154,1585329197751697425),(1156,15033958496),(1157,1085473625686343855),(1158,9003105606939358675099),(1159,3383631),(1160,4612208489316584456252),(1161,106115221553213),(1163,34760011924706101771681818),(1165,3481963),(1166,8929260079443331440723),(1167,95667310641286),(1168,8634085096041432768608),(1169,102816149790859),(1170,932347939015483531),(1171,76472970675220451356410024),(1173,72543814295617704243101838),(1174,105565197271208),(1175,1135030266030686301),(1177,1080987070167130256),(1178,13872514559911175847992),(1179,3383659),(1181,1058470170803527855),(1182,111830250545370408986271794),(1183,70730204160225930346872970),(1185,9003105611336935686322),(1186,76171219020309195453202601),(1187,8634062630277010899082),(1188,986406528444915883),(1189,123151745228855),(1190,309519165923789313520106602544),(1191,279807093823638639888784769041),(1192,36574286124867379909812249),(1193,9298023808193931911324),(1194,1053969871657287846),(1197,1135037413930401964),(1198,29319698144468883112124441),(1199,102816753819802),(1202,2028448957264014187361744988487686),(1203,85837127803408787347546131),(1204,13872496542212319518776),(1205,13872496542762679074841),(1208,7651115062),(1210,869297544769151147),(1211,8412701699742960402574),(1212,16241918066),(1215,1080977169931051089),(1216,9298248979925070422062),(1217,8633913992245169733770),(1219,120960977617083),(1220,1094477525197996179),(1221,14020088512500852293692),(1222,13872496542762679066649),(1223,10335928343),(1224,16242229475),(1225,129207784136843),(1227,1008924522420543584),(1228,4868347825001439356072328791269464),(1231,299615645461932318729022152721),(1232,111225640025575111036100625),(1236,1058448728581857422),(1237,1878069771875745852),(1238,13577366650333239771216),(1239,986406529451376787),(1241,103366643630131),(1242,990912328639144083),(1246,3936217655110472940055403155513522409217073162),(1247,8892339547163059257488),(1252,1040445325188653191),(1253,120409074057386),(1254,70730646787495461475434630),(1255,7708246653142632407399232239796312),(1256,170161290366662387679810123562814340833297),(1258,95664021905454),(1260,1139544860908855483),(1263,132506990485703),(1265,113810661916807),(1266,13577366650333239574576),(1267,1026944424931451080),(1268,114363102478511),(1270,9003065076741266096306),(1271,1089973925906169995),(1272,8892393619499203035336),(1274,788210208669253766),(1275,13872496542762007986201),(1276,113643639274792352479641625),(1278,16617053857904989653505839888341221385),(1279,3122240455364105195389349438561857214248787978),(1281,869297544030929050),(1282,5973401654),(1283,8634058125027579388042),(1284,15503081526),(1285,84629271881429188815798289),(1288,120409141239986),(1289,4169450606599229636687),(1290,4169432588352093806640),(1291,1508759207657799760),(1292,981902926401323098),(1293,34155733486843123370377230),(1294,13356005721448725102666),(1295,3579064714900986707990),(1296,1058448728716075162),(1297,1585320401054588945),(1299,134702725243050),(1300,36574175471427284195803161),(1302,963872581348958266),(1303,3579082731499056414746),(1304,206716307021912),(1305,8929093429219252453522),(1306,3579064711052628934726),(1307,16443408563),(1308,133053592002706),(1309,57491443542417847953778846112267059206),(1310,1585333595798208537),(1311,1089973925570625682),(1312,9298244509318241558704),(1313,12618036865563303231567),(1314,76473561110659443088392348),(1315,34760196392146838866862102),(1320,1085473625619234989),(1322,113809789468811),(1324,114363102445743),(1325,96768768532615),(1327,3514711),(1328,13872496536165005320217),(1329,8633913992795529773222),(1331,9335151511563211907259),(1332,1080994218401956011),(1333,1589832798117167152),(1334,114363102224523),(1335,4464634536726975152184),(1336,1008927827197239452),(1337,120410617757883),(1338,1094495119531794579),(1340,1585335794821431325),(1341,1026919682966642856),(1342,1715937986267119672),(1343,84628054112583101765001223),(1344,9335151511563211907253),(1345,1080963428250927248),(1346,4169432588351825117201),(1347,12618090910408166268950),(1348,12618090910408166268998),(1349,9298248986524488835128),(1350,1139544862318485692),(1353,118209245298823),(1358,128657693171867),(1359,4169450602750334599185),(1360,102816485294234),(1361,120410684416142),(1362,1089992620221554834),(1363,102261091672122),(1364,15033811040),(1366,3579078226249758515226),(1367,8080642281020952273050),(1368,1585380328196546652),(1369,1058449279075868826),(1372,1040440927142142094),(1373,1035924132972314758),(1374,139102986346675),(1375,8043618171438351753274),(1376,1134992876058189917),(1377,1085463728604979342),(1378,129207784546474),(1379,12322888959833724805134),(1380,9298086840441269624910),(1381,13577312602188029493265),(1382,12765628834750780792858),(1383,12322934001327489499150),(1384,120409141239978),(1385,3579078221851175133210),(1386,68915892971992665942253714),(1387,15235178663),(1388,1135024762163830873),(1389,14631256154),(1390,1062963873080803382),(1391,8707655880860848537617),(1392,8412526042313250930856),(1394,103366643761291),(1395,846779546095444138),(1397,133055739748507),(1398,1139543762470928564),(1402,9298244509318241452204),(1403,32342344752912628822786065),(1405,869298644482064504),(1408,8929093430319905046642),(1413,25577393810344079191474197003519500690074068238353),(1414,9335142475223274987690),(1415,34760011924705551143452694),(1416,32342344752912628822712334),(1417,842269349196808334),(1418,1008891537675518010),(1420,85768417255452),(1421,119853277724761),(1422,102260554784826),(1425,3579064710502268674062),(1426,36574175471427282584936465),(1427,72544035688053640582856750),(1428,981850695974756381),(1430,579393721486876025016562384936),(1431,118208775643270),(1434,1139543212648366256),(1435,66196141802114400809312278),(1436,12322906976431257542670),(1437,106115355115578),(1439,4908922546521090517159659511070923),(1441,15034138713),(1442,9298212923638247186507),(1443,1089994262777110615),(1444,1139516820946280621),(1445,128104850071694),(1446,7932888164652555518086),(1448,31133418919791602235465750),(1450,6936818041062713122950),(1452,9298167934925336166493),(1454,34760196392146838866862106),(1455,64987400652645378418655366),(1456,102814740168824),(1457,12322816898391328563207),(1458,14020660536173512065078),(1459,6862837367098044964922),(1464,1860046026913366090),(1465,8892357570357997478059),(1466,555387347823282905212107462991795080863752),(1468,84628054252211733247762454),(1469,8486344543253510054022),(1470,76171182131347188388061326),(1472,3579082724901046837265),(1474,309519165923766788373600247825),(1475,32342344757422828875538449),(1476,73450656103665879947215002),(1477,73450877460084016599351430),(1478,827016490425324027076103684110),(1479,9298240005718076661856),(1480,968376735967191175),(1481,128654538260535),(1485,1058448728514699406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1871700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c2e289df0f59 0xc3c4c5837d0f66 0x243c473845b05d6 0x18ac3168169083a) (w 0xa0404482830166 0x19c030808d04fe 0x4b403f80790e9a 0x20c00c87970f32)) (q (w 0x25c402a80730dc6 0x4ec11c87b1080a 0x226028879d0b56 0x1ecc4ad8b8515b9) (w 0x116c24e847108de 0x2cfc250408d8f56 0x66c0e9808d0e92 0x251c1ee80b30502))) (q (q (w 0x1fc03c874d0f3a 0x643cb813b0f32 0x15403986e30106 0x23604480510e56) (w 0x3bc08b89fd0121 0x118c2f88667088e 0x1944327864708c2 0x16b2048c33906f6)) (q (w 0x74c56f80630752 0xe3c25087a70336 0xef2031c39f0f5a 0x16342da82c303d6) (w 0x15c43d884790472 0x1abc141821105e6 0xa04433862f10f6 0x18c337866904fe)))) (q (q (q (w 0xe7c250845b0882 0xce4048838f0732 0x1eac04687a107a2 0x1e743a5879b0f4a) (w 0x1e64384809b00ce 0x1e5c04480470276 0x1cac03986e30032 0x1e403f874d0106)) (q (w 0x18e2b3805100aa 0x8e447d81250d65 0xff42518ad70ae6 0x236108843f07a2) (w 0x14c048cad703b5 0x114c23882b112a6 0x85c059808d0f42 0x68c5598a210506))) (q (q (w 0x11c09d879900c6 0x20c00c87970112 0x15403c807f0e9a 0xf944a3406380a2) (w 0x16d411786b8811b 0x192434a887b0a1a 0x1e8419c837f0c8e 0x74c17987ab011a)) (q (w 0x11e411c81950346 0x169c4c487a90f62 0x2c602380670f3a 0x2c43d7806100c5) (w 0x1e6400c87970112 0x1fc3a680830276 0x4d4028805500f2 0x291c1ce861a80ab))))) (q (q (q (q (w 0x18654388e5092e 0x117c06380a11185 0x1e94099872b0e12 0x1841e8874b0f36) (w 0x228a031c2f505da 0x110422d85cb079e 0x27dc3d986590b0e 0x8e406389f912d2)) (q (w 0xf443a587a50e12 0xbd43d880630f62 0x1aac43d8a8905da 0x19cc33b88d91182) (w 0xe7407c406180c2 0x221403084970926 0x1543d180510f3a 0x11541fa803880c3))) (q (q (w 0xcbc033810908b2 0x641bc8ac70f2e 0xbcc2028567121e 0x15444287a280c7) (w 0x114c03381848107 0x2ac05988f508b2 0x4245598a211472 0x18dc2c583908113)) (q (w 0xcf427085db09c6 0xbac17681d70666 0x19c20482810976 0x26c55183c50166) (w 0x1eac4558285128e 0x4244f78b630112 0x1e6c3d280190f2e 0x243c20285670e96)))) (q (q (q (w 0x18c3d487b111b2 0xe7404184970ce6 0x1543d180610f42 0x22aa031c0510f3a) (w 0x23d44f7807511de 0x1b8c03982d70212 0x14403087a100c6 0x1b8a030c4050ace)) (q (w 0x2bdc0ca87ad0e4e 0x246c339850f0902 0x1294566866b1182 0xff422f87ab0672) (w 0x643cb81090f42 0x1ea425880550f46 0x24028879d0b56 0x11c06a812f01d2))) (q (q (w 0x228a031c07f00c2 0x18c39580fb0266 0x11c03f80d5025e 0x1294360406380c2) (w 0xa9c3d5827f0b92 0x643d9879707ee 0x19cc2c38469126e 0xe743d684971112)) (q (w 0x8e4371828d164a 0x4cc09880f70e12 0x12c42b380550f46 0x11c2d587a90f62) (w 0x18c028879d00c2 0x117c32a87a08107 0xff4366408988b6 0x12ec19789af0f42)))))) (q (q (q (q (q (w 0x22424a8673121e 0x19c2f180730dc6 0x27bc0db874d025e 0x1cac00c87970652) (w 0x11c25880630106 0x1e740e3856700c2 0x18602a87a300a2 0x25a031ca170769)) (q (w 0x4bc0618023015a 0x1e841e780630bc6 0x96c0d187ab011a 0x3c08089890436) (w 0x16a447187a3038e 0x169c3d482f300aa 0x25c4028879d0f5e 0xb74032406380c2))) (q (q (w 0x8428180990262 0x77c2b2874d02de 0x7dc39382050342 0xe741cd86e30f5a) (w 0x1e740e3838f0bc6 0x169c02a87a300a2 0x8603180610f5e 0x1eac00e84a307f9)) (q (w 0x28d4395833908be 0x1e6c3d2812f01f6 0x238c3d887a30e96 0x1ea417980550b52) (w 0x1443ce87af0b4e 0x1e84010806112e2 0x23fc031874d00fe 0x238c3d18a1f0186)))) (q (q (q (w 0x1ea417980550b52 0x1443ce87af0b4e 0x76010806112e2 0x23fc47a807f0e99) (w 0x287a00ec01d00c6 0x1e8c010801d0186 0xbcc02a85a911c6 0x1e743d785a70f52)) (q (w 0xb5c030897100a2 0x124c2d08672803b 0x14654182ca8043 0x15614982950bad) (w 0x23b2030c1331211 0x143455481e3032a 0x19ac2f0891b0aa2 0x1a1c030892f088a))) (q (q (w 0x1dcc4f8883d106e 0xd5c16e836506d2 0x3a402b8a9d06aa 0x20cc41d832f1062) (w 0x18641a881f0b4e 0x2964097802b0231 0x16a42d38aa9010a 0x1841aa835706ca)) (q (w 0x2aa4163892280c7 0x184031805904fe 0x643df40619212 0x5642a184ee80c7) (w 0x1a74289869280cb 0x169c2ba858103ce 0x1f24066813e8107 0x2263de87bf0e16))))) (q (q (q (q (w 0xb3c16985090fe1 0x42c3538946811b 0x106c4c84097801e 0x2860d38ae48133) (w 0x202a058c39b1451 0xfe207bc83d159e 0x248441940f990de 0x44615b801e8217)) (q (w 0x4561c5849f1255 0x45e4bf8269106d 0x20a2092c1a30a35 0x122424a412d9106) (w 0x61c4af86528263 0x1de453988ba826b 0x33402641398032 0x4dc10188dc809b))) (q (q (w 0x279c3a8802d03be 0x114408381030f82 0x233c00c845914e6 0x25720b4c08510e2) (w 0x4ec3df870b145a 0x41c3a88307008e 0x7c00c87c112ee 0x23a20bac2eb056a)) (q (w 0x2a8c0ba810907e6 0x27a41c788cf02d2 0x5a604282b5003e 0x5d621380cd0819) (w 0x9541e185371515 0x16a428c87cb06de 0x21c401f89cd0962 0x11c1828137010a)))) (q (q (q (w 0x125433988d902ea 0xe3c09981690682 0x4ec3df870b13d2 0x233c17582b5003e) (w 0x34c1f941838032 0x5d4023818311d2 0x1c2c24a867311b2 0x4cc09d83410f7e)) (q (w 0xbac15a801f0032 0x5a44f4838f119e 0x6845af85d08307 0x226c50f41858056) (w 0x6144fa80d3008e 0xbac04280c30056 0x63615a801f0276 0x1c6c38e89e50e45))) (q (q (w 0x19e446c85e102ea 0x173449784950ce6 0x78c10184a911ba 0x7840ef889904ea) (w 0x27d4183802d008e 0x63409788ff0202 0xe3c46782eb010a 0x4cc09b816913d2)) (q (w 0x63615a801f0276 0x20f45c786610479 0x20dc2e680bf125e 0x29ec41a88dd1266) (w 0x80c0fd82c90952 0x226413a827703c6 0x2c5401681e103be 0x233c04280190202))))))) (q (q (q (q (q (q (w 0x4cc09b89e9071e 0x2ae205fc13b1062 0x4640158b55058e 0x27d403a80d30233) (w 0x2fc474802b030a 0x233c0b48183031a 0x2fe04282b5003e 0x24cc1ae8b4b0339)) (q (w 0xd944c3848d16aa 0x21403a8a59127e 0xdcc246898682d3 0x24cc13e8b890072) (w 0x24fc1b2820303f6 0x9b452d807503c2 0x2406a89e30056 0x4cc09b808516aa))) (q (q (w 0x52201cc1290276 0x2140ef892514b6 0xb8417283c28307 0xb1c5aa803904da) (w 0x4ec09b81830406 0x13441740398252 0x281a0c1c7370e26 0x21409480750232)) (q (w 0x5a40b8831080eb 0x123416f82e706ba 0x77c03a8345136a 0x2b405482c7053a) (w 0xe4005800f01a6 0x4cc09b80850252 0xe615a801f0276 0x5d436c89050e39)))) (q (q (q (w 0x19a446088d70ce6 0x20e203ac183088a 0x207c03080cd161e 0x1dcc49780750e2a) (w 0x80c54e835506d2 0xb402381df1132 0xad400f82eb060e 0x17e2030c0e9065e)) (q (w 0x9ec56b8ad5157a 0xb8453882030346 0x23b410182c70786 0x24fc1b281a31132) (w 0x4044fa806114b2 0xe409788ff0212 0x7c09b81330276 0xfa01cc085056a))) (q (q (w 0xd343a889e30266 0x35a030c0190692 0x3a447489e3165e 0x1cb419787bd15a6) (w 0x1b943e387bf074a 0x11ac4a640758032 0x173420e87cd145a 0xa4016844f022a)) (q (w 0xd143a884d913c6 0x1efc1d280750696 0x4cc09d82c70e5a 0x7d40fd81e3010a) (w 0x80437282030f8e 0xad400f80610f8a 0xa43a840ad8032 0x91c4cc87ca8053))))) (q (q (q (q (w 0x354015826d145a 0x4ec01f87bf11d2 0x167c1a485170266 0x2b40f080590ea2) (w 0xad400f8203010a 0x2b4c3de403f8032 0x2b600c80e90206 0x19dc43d898d0f95)) (q (w 0x8f45168587092e 0x23a405580d3014e 0xb24163870b015a 0x4cc3df872d074a) (w 0xa24197803f0276 0x80c3e380850f82 0xad400f82010dca 0x25443e5403f8032))) (q (q (w 0x2ac053823d0b0e 0xe94056870b11d2 0x1efc39682c9058e 0xa24197813b0266) (w 0x80c3e380850f82 0xad400f82010dca 0x29e01f845b0032 0xd241a580291305)) (q (w 0x9b40a540298032 0x1d41e181e114da 0x23a4099802914e2 0x7ec10180850276) (w 0xd9c15a801f0402 0x43a014c0a7007e 0xa422680570266 0xad400f803f014e)))) (q (q (q (w 0x149427787c68053 0x125433989370a1a 0x1cb42e687cd08d6 0x296409987bf071e) (w 0x6fc0de8a9d0276 0x278c4e4802d02de 0x1843a887c5035e 0xcbc15a801f0032)) (q (w 0x77402c819503be 0x159201fc0850052 0xe941c587c70922 0x29843e54057871e) (w 0x16600c856109c6 0xcc30e861102d9 0x3942b58225042a 0x9544c68249164a))) (q (q (w 0xf0c18987cb0032 0x18ec02e80590f8e 0x188446c887b06ca 0x19cc33b8a590bea) (w 0x287c24b82eb0cfe 0x30c0698047145a 0x1c2c02b80ad11d2 0x4dc09986e50e5a)) (q (w 0xfc04d813b0f7e 0xa40ef81dd02ce 0x21405f832f0072 0xa615a801f0032) (w 0x202c564813113c9 0x4a41c988988073 0xa5c559803f8256 0x1ee4305829f0cf6)))))) (q (q (q (q (q (w 0x6540c040578032 0x164c0f181ed15ce 0x202c01c852513a2 0x1ff415a801f14ce) (w 0x1d5c3f480190f72 0x201459284970e66 0x1c3c12a88890b0e 0xe640188491012)) (q (w 0xe44058ac90a21 0x239c02b880314ce 0x22243ae86750b0e 0x20244248255092e) (w 0x643dc880512fe 0x1fec09b86eb0266 0xad400f870f0276 0x2bd427181aa8073))) (q (q (w 0xa7414c80599016 0x28f202ec0190f72 0x8dc45e85cb08b6 0x6442da867b0d8a) (w 0x42459b406189c6 0x212c4448587148a 0x15942b0838f0782 0x33402c8ae700c2)) (q (w 0x242c0c58265008e 0x2024424825500ba 0x1fec0998733026e 0x80c491870f0276) (w 0x643dc82b5003e 0x26d41fe40598072 0xdbc56b80b3091a 0x15843ac8a210782)))) (q (q (q (w 0xa74012812b0aca 0xc0c0ed81dd1192 0x248c02c81a300ae 0x4cc09d80390406) (w 0x6401487b9026e 0x1e4a012c2b5003e 0xa0c2b1852306ee 0x95421881aa8053)) (q (w 0x148c2b084e30f26 0x125433a88e70b82 0x1c1c1418029071e 0x972014c46b057a) (w 0x1e0c213804d113e 0x3a40958109008e 0xa416580870316 0x1e1409987290e0e))) (q (q (w 0xaf400c87790276 0x1e42014c2b5003e 0x1a6403881391106 0x13431d82eb078a) (w 0x23642358707019a 0x4cc3948a790ce6 0xad400f813b0f0a 0x26041e54039857a)) (q (w 0x1c1c2d4879304aa 0x1e42026c2bd0f2a 0x1e0c441825d10f2 0x11ac01c832f0692) (w 0x824105876f058e 0x11c06687950052 0x1ca409d8785009a 0x7c00c87790266))))) (q (q (q (q (w 0x109c15e8707056a 0x1ca4383804d008e 0xaf409d87850266 0xc6a01cc2b5003e) (w 0x116c3c9858704aa 0xe41b5829d151a 0x7c09d87850e0e 0x6415e8779056a)) (q (w 0x22ec1a481388073 0x33431d8533078a 0x169c2d58791008e 0x1c1c3c98255164e) (w 0xaf409d8785026e 0x236415a801f0072 0xe43c789050ce6 0x4ec3c281370dc2))) (q (q (w 0xe615a801f057a 0x117c45d83490e91 0x1ca401c804d88b6 0x1de409d87850266) (w 0xaf415a801f0032 0x115c0248a1c8073 0x13cc14a818102ca 0x64292899f0d1e)) (q (w 0x162421881ab057a 0x24dc12a83cb0b26 0x1262358a3d0ce6 0x82c1af82190edd) (w 0xa402bc209058e 0xf2c4c080490686 0x1c1c3c3874704aa 0x4cc39481370dc2)))) (q (q (q (w 0x643bc813b0f0a 0xe43c682b5003e 0xaf43c982bd0f2a 0x1e12014c2bd0efe) (w 0x15f2024c13b13aa 0x16614e888f16e6 0xe24339832f16e1 0x148c2548493094a)) (q (w 0x15242e4845b0f16 0x85c1198abd0b56 0x1e4402c815f06be 0x1e3409d87850f12) (w 0xa740c582cb0092 0x1662d480190ef2 0x15c3c783b110c5 0x15e00c8779053a))) (q (q (w 0x124c19a833f1379 0x4243c1845f04ba 0x15c111808701d2 0x1e1c3be874704aa) (w 0x1ca409b86e10e0e 0x1e3409d87850266 0x12400c8779053a 0x1e4c15e82b5003e)) (q (w 0xe402c8047019a 0xaf438382b5003e 0x434043897480af 0x291c45d83bb15a2) (w 0x11c06680570f22 0xa414e804900b2 0x4ec39487850072 0x1de43bf87070266)))))))) (q (q (q (q (q (q (q (w 0xad415e801f004a 0x2d7439440258032 0x643bc80e901f6 0xe601287768053) (w 0x1e8202bc2c5010d 0x861a483810042 0xa5c06084010b09 0x262412d80b50a2e)) (q (w 0x273a02cc00f114e 0xd0c24187b308d2 0x16ac20e87a91342 0x1643d780210bbe) (w 0xe043d088c3078a 0xcbc1a48347070a 0x10c43d380190f2e 0x239c33c85e10f62))) (q (q (w 0x6b433b887b0cea 0x2d92010c7090222 0x268429183430a6e 0x16ac25887a90a32) (w 0x6c426640598f62 0x16b4262809f0f42 0x4442b380590f3e 0x1d2c3cd80190f2e)) (q (w 0x16a02cc5070f46 0x2dc265812105f2 0x161420184e30946 0x161c2c983df0326) (w 0x1a6448883870076 0xc8c3d984870686 0xa743d089a102f6 0x5e41418437058e)))) (q (q (q (w 0x96c53a80ff0f52 0x25c42d488a70b4e 0x239c01080590f5e 0x19d42fe88730bc2) (w 0x6b433f86730cf2 0x1e6c3d287a7009a 0x1cac09b86e30e96 0x26c00780570266)) (q (w 0x1e8c38487b10862 0x1e5c011812f0276 0xe43ce81110032 0x18243d94021804a) (w 0x18345ac87af0506 0x16943538b8b04fe 0x1e5c02b81330042 0x1ec4218800f0032))) (q (q (w 0x44409d87a30e12 0x2952010c0250072 0x444010874d0046 0xe43ce80190f2e) (w 0x8c0974021804a 0x643cb80210102 0xe401281110f3a 0x72c0e680928043)) (q (w 0x8e2da84cf01b6 0x25201dc2570371 0x8ac02d811b01b2 0xee08e803b14de) (w 0x8ac25a83370d19 0xb2c268824b14de 0xec0f181cb03ca 0x8c276811d0506))))) (q (q (q (q (w 0x287c1e983c70f62 0xc1c184879f0f52 0xe241c6838f05d6 0x17c42fe887310f6) (w 0x19fc3398677065e 0xa340d6825d155a 0x4ac00b87a108be 0x8407483290212)) (q (w 0x4cc3d186e30e56 0x1e74384813b026e 0x1e5c3d2879b0e96 0x9400c80390222) (w 0x5c012801c802f 0xe242548240802f 0xda4534402190e2 0x9f40108a9d0ee6))) (q (q (w 0x18940ef82890466 0x8614e829f0346 0x2c32011c109155d 0x2a4097402582be) (w 0x1365b180168077 0x5a02ccaf7002d 0x2c8c00b405d9622 0x1c61ad801680c3)) (q (w 0x5a007c00f11dd 0x7140924075824e 0x21e05180f88103 0x5a04ac94f002d) (w 0x225c00b409b8b32 0x29e5a88016813f 0x1da054c17d002d 0x7fc0134077820a)))) (q (q (q (w 0x2ae16883c8804f 0x2056c2a506c1 0x68c1b940018006 0x15e02b88808007) (w 0x14a03bc07900ed 0x57c05640538346 0x60028000815b 0x1603f816f03b1)) (q (w 0x9f44ec80831219 0x161c4ec4083853a 0x11ac2188608816b 0xa744788926816f) (w 0x2b6422e8712817f 0x101424b8495084e 0x3662fc81dc8183 0x3dc06dcb45105d))) (q (q (w 0x173a07bc80b10ca 0x243c32640f98036 0x2c612a80b081f7 0x2a9422c40ff905a) (w 0x404321410f88aa 0x33438c41119132 0x456521840b0f52 0x4661d088e51485)) (q (w 0x147208dc3d10d7d 0x9e208ec32f0672 0x16dc02241218416 0x6cc0e481968263) (w 0x279400d80ef01da 0x17843268acd0a1a 0x19e448788c1126e 0x45c29284810ce6)))))) (q (q (q (q (q (w 0x11ac1ba86e90df2 0x2ce209cc3390de2 0x3c43398139121e 0xdd437c81170902) (w 0x1ba078c6f108d6 0xdec326801b0bd6 0x3bc0768673121e 0x1be19c8ad3092a)) (q (w 0x77437d825b0931 0x3a40ca85690506 0x142428685bb0b82 0x24dc4738441159a) (w 0xce433986751182 0xe3c2b18523006e 0x17b4372820300de 0x1ba43718019057a))) (q (q (w 0x11ac2db83750dba 0x1be09d80f10de2 0x3c63e284a50f85 0x288209cc6b50f55) (w 0xa5c35e4165914e 0x1bf449e86fe82cf 0x1f45bd41698dde 0x204137407d8012)) (q (w 0x354069863c8103 0x5c1ba813082db 0x1c54130883a8263 0x19cc09887a30262) (w 0x4dc49784411182 0x16dc21f813b0266 0x74440413187a2 0x720bcc01f056a)))) (q (q (q (w 0x54a0bdc01f056a 0x139c27486370b2a 0x606341867082fb 0x2f4302858f1411) (w 0x197455680ed0cb2 0x109c02682ed0f52 0x1d2c3d2867505e6 0xcec198872b0e12)) (q (w 0xaf4036837d1702 0x24bc24a8673121e 0x17b41ce843f0266 0x4ec5548017026e) (w 0x18120c1c1790b6e 0x196421680bd0b1e 0xbbc51d887d01da 0x1ea44b8839d10da))) (q (q (w 0xdf40c180470b56 0x1e943a587090e56 0x19d415e8b8100da 0x125433988c1121e) (w 0x5c09b85ed073a 0x2aa421f8133125e 0x60e0bc85b70276 0x1e4c12a898112d5)) (q (w 0x14ac30141858b52 0x164c50589ff00b6 0x1c1a0c6c2550b66 0x19dc43d8777030a) (w 0x4dc2f6839d092a 0x10fc099892f002e 0x11c2db813b1552 0x1e320c2c18302f2))))) (q (q (q (q (w 0x180c291852b0cda 0x3bc32e835900be 0x1e443c585ef15a6 0x18ec11382f305da) (w 0x1ca40c2804d02ea 0x1ddc3c387470e0e 0x19e448788d90306 0x17b41ce84950ce6)) (q (w 0x4cc09b8aa9125e 0xdd42db843f0276 0xe5a026c179002e 0x1c2c0c1c427019a) (w 0x643cb87c907a2 0xb1c1ae418588ba 0x63c01f827e831f 0x6140d1860b0116))) (q (q (w 0x5c1ba843f0b4e 0x26a201fc04d02f2 0x17bc157807500ce 0x287c48e82f502ce) (w 0x109c0668183072a 0x4dc37a8719073a 0x1ea43e1883f0346 0x5c00c843f007e)) (q (w 0x1d622e804d02f2 0x21dc42982551269 0x16ac3d4871910aa 0xdc33b887b0b52) (w 0x5e400b8375026e 0x1c2a01bc5b7091e 0x4dc5b3879712a2 0x1f2400b87cb0b12)))) (q (q (q (w 0xdc02341858032 0xfc023407580ea 0xde03a8767006e 0x61201fc1330e59) (w 0x1d622e81790b52 0x1c2c51680cd069d 0x4dc372839d0032 0xbcc00c879708ba)) (q (w 0xdc0bc8075008e 0x59c4c84075802e 0x26a4101828901b2 0x4ac0b240d98346) (w 0x1e403f83fd1322 0x131403a808b01b2 0xdd42db843f006e 0xde0268179002e))) (q (q (w 0x26244138099031d 0x4ac1fe87631566 0x4ec0d1807900fe 0x10e40ab40758116) (w 0xb1c14481730142 0x1d44d4889901b2 0x5c1ba81a30116 0x6421f80371676)) (q (w 0xde02681790b6e 0x1efc3968aa71139 0xb2c09d81330506 0x14940bc80758032) (w 0x22e00c80370f8a 0x4cc55f89051675 0xe7c4f286a9117a 0x22c0f182010dca))))))) (q (q (q (q (q (q (w 0x1f140268179087e 0x22e00b8019006e 0x26612a84e300e1 0x148c3df870b0ac2) (w 0x4dc03a813b0dca 0x13404587c70406 0x643e581790f2e 0x1b9445e842880eb)) (q (w 0x4dc36287bf157e 0x138c2da813b0266 0x92c2db820315ea 0x9842d387c88117) (w 0x22c3e380a90f86 0x92c21f801704ca 0x1e5c38580cd0f76 0x643e5818b008e))) (q (q (w 0x1d40bc804d006e 0x1104052844480eb 0x1ac03488c1032e 0x27c04a81b50d3e) (w 0x1fbc19c84db13ca 0x6441a86870de2 0x24bc01b804d038e 0x152c08b843f0266)) (q (w 0x4ec00b8375026e 0x2dd2045c1790b6e 0x10bc129803509ea 0x12dc30986170bfe) (w 0x31405e8964813f 0x24c07280e700d2 0x12dc000803509ea 0x26c06282128127)))) (q (q (q (w 0x400b8b2d1616 0x26e29881530a5e 0xcec07780690095 0x38c06285d900b6) (w 0x24c0a9809b017a 0x17c433984b70002 0x1904110809f0332 0x1bdc38d81fb03ea)) (q (w 0x1eac3b587f10e7a 0x19fc2fa852f006e 0x71c2a98531142a 0x17844f28019009a) (w 0x24bc04584950cf2 0x45c0f1843f0266 0x5c1ba81370a96 0x12e0bc85b70276))) (q (q (w 0x1eac02dc25510b9 0x19e42f089e50e36 0x4cc497808b092a 0x152c08b81e3087e) (w 0x4ec00b8375026e 0x26e0bc80370b6e 0x12c04fc43110b9 0x17844f2871b0136)) (q (w 0x78c04584950cf2 0x10fc099892f006e 0xdd409b854b022e 0x5e42db813b002e) (w 0x26e04f88348097 0x3cc0bf829308ad 0x170400d8043014a 0x8fc046850d0aa6))))) (q (q (q (q (w 0x193459c8acd0882 0x230449b85e111ce 0x19cc33c8675121e 0xdc02681c70032) (w 0x45c21f8133125e 0x4ec1ba81370a96 0xce425b81790b6e 0x772046c525002e)) (q (w 0x2ce42868067032a 0x45c026864b1236 0x12c1ba81370a96 0x4ec00b85250672) (w 0xcc06f409f82f2 0x44c02a85cf0192 0x11042e080a501de 0x17cc33586d3159a))) (q (q (w 0x1fbc04581f1013e 0x1bc439c87a30ec2 0xce4292808d0902 0xdc00b84b70136) (w 0x4ec099892f026e 0x28621f81790b6e 0x6c02180a5032d 0x2ce456684410a1a)) (q (w 0x243c460893703da 0x1a7c16686f10116 0x14944d688d51426 0x1340e380190672) (w 0x45c21f8133125e 0x5c1ba81370a96 0x10e0bc85b70276 0x5e409d80370136)))) (q (q (q (w 0x1b4c48985c081bf 0x26c1258525013e 0x24bc01b80df0142 0x5e42db813b0266) (w 0x10a025c04b087e 0x1c5438d8495011a 0x10fc099892f006e 0xdd409b854b022e)) (q (w 0x5e42db813b002e 0x173c0648a7e8143 0x3bc08980550193 0x11042e0817f014a) (w 0x1d843f7808b159a 0x1b4c37887390f46 0x27c24085f30cd6 0x5c19c8525011a))) (q (q (w 0x4ec099892f026e 0x12c21f81790b6e 0x3e2045c4b70142 0x286c46180a501de) (w 0x23600b8ad3146a 0x2e342cb806b07ad 0xfbc31b831509e2 0x27e35b84b70a96)) (q (w 0x2ab407681130191 0x234198833b013e 0xa4c0bf85d70bba 0x227454f85bb052a) (w 0x5c1ba854b022e 0x1eac25b80a10096 0x19fc2fa87f10ed6 0x19d44738673121e)))))) (q (q (q (q (q (w 0x4dc37b873d120a 0x24bc01b808b106a 0x5e42db813b0266 0xcc114408d887e) (w 0x164c18c84f88067 0x2ec48880e702fa 0x1a442eb8055049a 0x174c2e785d90bb6)) (q (w 0xc6425c409f896e 0x110c14980e1079a 0x3b44b380b9018a 0x1dac3d580a10096) (w 0x19fc2fe85f50fe2 0x1cf448286731182 0x22c41a81370dee 0x4ec099892f006e))) (q (q (w 0x23421f81790b6e 0xcec0778ad2814b 0x29404f40b9802e 0x1fc43b587ab0096) (w 0xcc29785310bea 0x19fc2f8808d0a9a 0x1bdc21f892f120a 0x1cf441a80b90142)) (q (w 0x45c01b81330116 0x5c1ba81370a96 0xce0bc85b70276 0x153401982530125) (w 0x17c42fa808d0a5e 0x20d437b89050cfe 0x1eac3b587f10e7a 0x4cc49780370116)))) (q (q (q (w 0x4dc2a58117087e 0x16dc09d801706ea 0xce050804b02f2 0x175c02a80bb011d) (w 0x44ff80c50b9e 0x7c42fa85fd00b6 0x285433f85310a5e 0x1bdc48289010172)) (q (w 0x1fc4421873d106a 0xcc02187ab0ed6 0x152c08b80a10096 0x4dc01b801706ea) (w 0x16dc09d8133125e 0x2172000c43f02f2 0x4dc37b805b00e2 0x2d2c11080dc8067))) (q (q (w 0xb6c57a852d096a 0x7740ca819b0a1a 0x5e42db82030146 0xce403a8037009a) (w 0x9345bc4043802e 0x227429685d7131e 0x173c021884700aa 0x19c00d80e901da)) (q (w 0xcc3268b39159a 0x24bc01b80170172 0x10fc2db813b0266 0x243c33f85f50002) (w 0x93c33989371182 0x1bc37b404b82f2 0x5e409b8037002e 0x6c4b3804280b7))))) (q (q (q (q (w 0x1b3402a864d00ce 0xafc3d287ad0f56 0x17f448789370096 0xdd4127867f0ce6) (w 0xdc02681c70582 0x16dc09d8133125e 0xe7405c8001087e 0x10e0bc801700b6)) (q (w 0xf1420e81fd02d9 0x1104175806701d2 0xce43268b39159a 0x10c421380470136) (w 0x243c09d8017083e 0x12e24a86731182 0x5c02d839d0086 0x10fc09d8133125e))) (q (q (w 0x5e4026803700ea 0xb6c3b540438b6e 0x1fc202ac143028e 0x10c037c2cd0c9a) (w 0x19cc487893700aa 0x5c02d839d092a 0x4ec099892f006e 0x10e21f81790b6e)) (q (w 0x1cc436d85d50e79 0x94c07240718e4a 0x3b40038601131e 0x2b34033801b01d2) (w 0x54400b864d1672 0x1c01987aa800f 0x2e401a81c70582 0x17d400c813700e2)))) (q (q (q (w 0x19cc460890f0cfe 0x24bc00b839d092a 0x1bc21f813b0266 0x12540258673121e) (w 0x1c402d8043073a 0xdc02680170032 0x4ec099892f026e 0x10fc0bc85b700ea)) (q (w 0xce409881788037 0xf9c4a14033802e 0x2e2444a82370202 0x80c0c78ae11216) (w 0x21fc1e289ec8087 0x242c03382f304e2 0x2d2c25988331192 0x10c0ad853f0322))) (q (q (w 0x20c4099801706ea 0x4ec0ce829f080a 0xdd414f88210406 0x80c09d8137002e) (w 0x10c01988388087 0x20dc01b8835087e 0x16dc03a813b0036 0xce0bc804d0002)) (q (w 0x252c4cb8a7d0b7d 0x62c48582831076 0x1e8c41b8033008e 0x4cc497804d0036) (w 0x10fc0bc85b70276 0x151c0d5401b8002 0x242c390824b0316 0x66c57a8b4b031e))))))))) (q (q (q (q (q (q (q (w 0x174101806703ba 0x1c6c36c871d0e02 0x13400d87150e2e 0x4dc099813b006e) (w 0x40bc85b700ea 0x16dc14f8af48037 0x13ec01a80068067 0x174c4c78691031a)) (q (w 0x1ac07480ed062a 0x164326804b00ce 0x1eb438e833900ba 0x71c16087f310b2) (w 0x6c25b8001009a 0x19fc2fa86790172 0x19dc43d88c1121e 0x1254339893700aa))) (q (q (w 0x4dc038805b073a 0x4ec099892f0032 0x5e403a843f0b6e 0xca003c017006e) (w 0xdc02680070406 0x6c271817900ea 0x20dc101819c800f 0x400d84e3000e)) (q (w 0x13401b80750276 0x202003c5b702f2 0x5cc382401b8346 0xcc082814e8067) (w 0x182c580843904fe 0xd600d89910346 0x216c40c8b470d1d 0x1bec510894908d6)))) (q (q (q (w 0x4ec09b813d1072 0x1a043d78741057a 0x21a4000882b12f2 0x9f414182810a96) (w 0x25e201bc0190f92 0x1f2413e8037053a 0xaf43c840378032 0x152c13887af0006)) (q (w 0x10e01b80190f92 0x1f24021860d12f1 0x252445540438032 0x27bc4a380b3147e) (w 0x1ebc15e8791006a 0x21a4000882b12f2 0x5c1ba80370086 0x600c87c90a96))) (q (q (w 0x4740f182b90cf1 0x117c56982cb120a 0x45c3a086fb1056 0x4cc09b81091072) (w 0x5c1ba81770276 0x9cc13b80e90a96 0x25e400080190f92 0x21a40d18692806b)) (q (w 0x20ac02c800710b6 0x42441c87410df6 0x4ec09981370f22 0xd44bc87af057a) (w 0x643e4800101d2 0x26a402c885a8003 0x3a4084812b1056 0x643e4813b1072))))) (q (q (q (q (w 0x4dc37d81330e82 0x1ebc15e87910406 0x60a01ac00110c2 0x8c4a38819078a) (w 0x21a4003846b1056 0x248c01a8a2111e6 0x20e438f87410406 0xaf409d81330f22)) (q (w 0xdd400c87c90f5e 0x25e40008861002e 0xd601a89788047 0x2d0c42980cd014d) (w 0x18540c580271032 0x68c0cd890b050a 0x1c7c011889504e2 0x1f2409d88390ff2))) (q (q (w 0x4dc00b83750032 0x21843d782b50fc6 0xcbc53940378002 0x1c23581271056) (w 0x18340ee886900ce 0x20e43a086fb006e 0x4ec099813705ee 0xad43f18203112a)) (q (w 0x643e480170f5e 0xd4011800110c2 0x109420640018516 0x116c236402385e6) (w 0xd622c8453065e 0x13742e8899311f9 0x12ac0048abb0b56 0x26fa01bc079034a)))) (q (q (q (w 0xe0a021c1df1586 0x12e27f817103fe 0x298a026c1a3144d 0x9202ac1590312) (w 0x169c000405b8336 0x1c8c003871280d7 0x1c2415a862680df 0x2062d4800080eb)) (q (w 0x80c52080fd15e9 0x12c2d580268117 0xa1405682630a8a 0x12e02c8712804f) (w 0x3a40998a110e02 0x1c6c431823304fa 0x23603a8715053a 0x148c22d8a6b1209))) (q (q (w 0x68c02683b713b2 0x1d438a83a5011a 0x80436c871d03c6 0x80c0fa81fb017e) (w 0x1b64508804a811b 0x1c0407483030e36 0x12c03a87148097 0x8dc4ec8123026e)) (q (w 0x234165895f045a 0x62c2d6404b853a 0xb2c181804b004e 0x23ca025c29d011a) (w 0x1d6095807f114e 0x9dc05f859d0105 0xa744788135030e 0x23403a81de811b)))))) (q (q (q (q (q (w 0xb2c14f8ae70342 0x16743324075853a 0x7ec0fa80bf02ce 0x23614e80750406) (w 0x291449981110715 0x24ec22680410256 0x2acc09189930276 0x2aca020c9d9053a)) (q (w 0x912047c29d020a 0x2644047814d02e6 0x68c13d84390082 0x23414e86251566) (w 0x207a047c2030402 0x3341758a1f122e 0xf400e89f5005e 0x4040258b4314e2))) (q (q (w 0x116c09181090252 0x3a4023808d0002 0x207c04a88368127 0x33450f88350de2) (w 0x27d4017801d05d6 0x4040258b43007a 0x11c04681090252 0x1dcc29184d905ba)) (q (w 0x8040f181170126 0x7440e981a1032a 0xa74119827d144e 0x2fc047804d0406) (w 0x82026c13b03f6 0x744026829d11e2 0x2fc0478a2703a6 0x27d2010c20303f6)))) (q (q (q (w 0x4ac08081df02e6 0x68c0d0802712be 0x23401082cb02ee 0x16c04685ad053a) (w 0x2e1c3bb4021811a 0x1b8c3ce87a30f42 0x57c18540278f56 0x3f2012c29d004a)) (q (w 0x3f2026c29d0376 0x56414e8773041a 0x9c02c8b9280b7 0x17b445d837500e2) (w 0xd9c28f80171552 0x166c2bd8ad1090a 0x16c2e4845b0246 0x88c40382070386))) (q (q (w 0x3a409d802104ce 0x94026827b1406 0x57c0ac8263053a 0x1240148784804b) (w 0x22140f440278f06 0x2aa41a185ed057a 0x5dc54182228053 0x20a026c29d111e)) (q (w 0x1eb202cc59d0432 0x1ea202dc71d019a 0x29a038c78b057a 0x1841ce806d0d4a) (w 0x1c409b82f30bda 0x2d2041c0171552 0x2d0c041408d88b6 0x84023813b0107))))) (q (q (q (q (w 0x24e1b8835e811f 0x25608484cd021d 0x196405e858b07e1 0xbd417680c7080e) (w 0x2543d0845f027e 0x1e943a580470002 0x169c19784970cee 0x19cc487837d0f62)) (q (w 0x19cc48784bb092e 0x1cac3d1839d092e 0x23c14e81330276 0x1b43848047140a) (w 0x1b8c00b80210eee 0xbac4aa409b826e 0x46c0468882813f 0x22ea046c7430e6e))) (q (q (w 0x236099808d148e 0x2343808a470e25 0x840238aa90266 0x1640008b430136) (w 0x43428a869c811b 0x284456880950466 0x8414e8059011a 0x27c50f4059804a)) (q (w 0xb2c1c781871552 0x82c09084ff116a 0xa740238059017e 0x2d0c04780250042) (w 0x33415e870680b3 0x26c010804700b2 0x1fd424940598276 0x33416a408d9142)))) (q (q (q (w 0x23439f409f8e2a 0x297c45e809f0926 0x9f415e80268143 0x1cfc0964027853a) (w 0x17a2052c83700b6 0x33c381870101de 0x18ec517857301a2 0x22ec1e88a870fd6)) (q (w 0x29e0008b43008e 0xf44389898d1059 0x116c4ec85870ae2 0x23433988d9014e) (w 0x24c283808f098a 0x1b1414e8021004a 0x26c09b80a10d62 0x4ec5a18001014a))) (q (q (w 0x844554804700b2 0x840238133004e 0x9e000813b0136 0x237c28a8a370b91) (w 0x9c0848a11012a 0x8414e8093009a 0x169c02c8137004a 0x15e43634021811e)) (q (w 0xefc1af4025815e 0x1362b38aec804f 0x20ba046c5ab0041 0x5a047c83d044e) (w 0x213403b409386ea 0x1457d409b9542 0x1f92050c84d0c52 0x284053c7b1056a))))))) (q (q (q (q (q (q (w 0x2a8413f809b114e 0x2c51c809b8502 0x2b620b80a184fe 0x17044a385230249) (w 0x1c33a882d11ce 0x20ec560886b1562 0x4dc09d829b053a 0x2b414182b5003e)) (q (w 0x24c31e80b30f62 0x26e050809b1322 0x213404d8aa100ed 0xa94159409b8502) (w 0x242050caa104fe 0xa0413f82b30382 0x29a048c1a31542 0x26c04880ad8c16))) (q (q (w 0x28415980530346 0x26a029c1a31542 0x14e0d18053015a 0x14c048c07f16c1) (w 0x84560818280a7 0x251c1e283e31036 0x1d0c390805d105a 0x1ec409d81331076)) (q (w 0x5c1ba885d00ce 0x24431e86fd014e 0x14c03f807900e6 0x251c05989ca80a7) (w 0x14944d5864680bb 0x161400040919672 0x2862b382508137 0xa12053c8a70001)))) (q (q (q (w 0x159c10f40ad8ace 0x2d62b383ea815f 0x264205cc3e50001 0x159c51940bb8ace) (w 0x3162b389ee817b 0x2142063c56715d5 0x159c1ec40c98ace 0x3462b3888e819f)) (q (w 0xaaa06fc5670289 0x2e2400040e18ace 0x3b62b3810c81cf 0x222077c5671155) (w 0x159c00140898ace 0x3ce2b38a3e8007 0xbda07cc1650001 0x159c02540fd8ace))) (q (q (w 0x603a80008097 0x27a03ac5670129 0x159c01340958ace 0x207c003883c804f) (w 0x209407f8828813f 0x230422187a10e26 0x7a07fc6f30ce6 0x2ca441d401f856a)) (q (w 0x241838a06821b 0x31c043841c8013 0x2b84111823713b2 0x80c051807b0002) (w 0xa7c0b781731526 0x60bd80d5005a 0x13c13a818b0595 0x21e0bd8a930016))))) (q (q (q (q (w 0x107c42f800701bd 0xf14339841d1182 0x5c04f80ff0fda 0x940408a67125e) (w 0x21c16381d104f6 0x3a40b9802d0002 0x2a4c0848009026e 0x2e4406a817b0276)) (q (w 0xf416f80b48003 0xb6005802f083a 0x217c0038b1b01bd 0x27c3f686731182) (w 0x3ec42e403d925e 0x12544a88673105a 0x20ec08580ca810f 0x20dc41a80b58de2))) (q (q (w 0x5c043881f1066 0x2d43fd4087822e 0x207c4198837106a 0x26340868b18816b) (w 0x1a8c45e887b02d6 0x2d439f85530d52 0x21c22d85cd0a46 0xf4533804b0b0e)) (q (w 0x204195802d05d6 0x7ec08b85ab003a 0x77c021827503c6 0x2e44004800103c2) (w 0x4ec549810901d2 0x1fc06a817b026e 0x2df401280408003 0xb1c101827b0962)))) (q (q (q (w 0x4dc00081a31352 0x6549807f02f6 0x53c10186930035 0x404082804f029a) (w 0x2ec07c40098346 0x12f421e80770c16 0x68c0048aa1053e 0x19541e0848c804b)) (q (w 0x52420a83fd0aca 0x1dc47685ab0276 0x1304101872703aa 0x940928ac50036) (w 0x4cc004860d1542 0x1bfa004c0010346 0x5c2e080db024e 0xb63f6867511ce))) (q (q (w 0x262c1c780db06f5 0x243c4738563002e 0xb433986750a46 0x24bc040809f0fda) (w 0x14c03380851292 0x290429f8b4b1192 0x80c051828306ba 0x2409b813b0266)) (q (w 0x1060ac8944805b 0x242c020895f04c5 0xb61018009005a 0x15941e080a11489) (w 0x34c09d819111d2 0x32409b89490ca6 0xa74111806512be 0x2042d581330c1a)))))) (q (q (q (q (q (w 0xb610180a3005a 0x23cc0d08003014d 0xb4000860d053a 0x1e8400387b28007) (w 0x23a403e8b4c8087 0x172025c001010a 0x244a480bd018a 0x14c2ab80f6809f)) (q (w 0x1c462406580ce 0x4bc06280d31432 0x1fb4339890f00ca 0x24bc04f804300de) (w 0x40258117009e 0x4cc001802d0012 0x4ec2d58081026e 0xa740a580d08007))) (q (q (w 0x23e400388c502ae 0xc0808001020a 0x7400f80018102 0x22f43f682ba8007) (w 0x1e0a004cb4314be 0x82016c795000e 0x643e1804b8002 0x1962c488cc809f)) (q (w 0x1ee43df86e50e16 0x1de3e587cd0e5a 0x297c45e80450129 0x21615e804280fb) (w 0x2b2a043c5890d7d 0x84440409589c6 0x10e40eb803a8143 0x5ec05040b58202)))) (q (q (q (w 0x174447f40a18042 0x2d40198154817b 0xf2019c1a31132 0x5a201ec0e90212) (w 0x5c35486b1012a 0x1f4052821112aa 0x4bc077827d0056 0x11c00e8b43007a)) (q (w 0x5cc00580bd0066 0x4bc01d80d68017 0x4cc019800b007a 0x80410182c70276) (w 0x2f4050809303c6 0xe4c05a80d68017 0x18fa015c1df02e6 0x25fc3a2875f044e))) (q (q (w 0xa6c14b8437026e 0x35c007802b013e 0x5cc1c981710276 0x26a4049804703be) (w 0x16d4441882c8057 0x24bc12586c5013e 0x138c007890b0012 0x28c57a80d7031e)) (q (w 0x4ec09981371686 0x5cc1c980c30056 0x2c0ef89a902e2 0x2602380a10126) (w 0x2acc257895f15c1 0x80c051890b0256 0xd74305853e8017 0x2e10180a30016))))) (q (q (q (q (w 0x24bc304808f00dd 0x1c02007c047013e 0x1c0c39186d913a2 0x18ec51882cd00b6) (w 0x236443d837d0816 0x5c3398677121e 0x1c52015c047008a 0xf14015883d010e)) (q (w 0x45c5a1800f128e 0x9d400e80470276 0x2f4305841b00a6 0xa6c141807300ce) (w 0x24402e8822801f 0x19044aa80cf03ae 0x6c1cf830d0202 0x18c417084bf0eca))) (q (q (w 0x19ec21e8775002a 0x2f4049800f15c2 0x2c039807f00ce 0x3e16382970506) (w 0x2b200ac0a10012 0xbac29c401d804a 0x27c0528955002e 0x2cc13189470322)) (q (w 0x151c13e895f0192 0xb2c099813b0256 0x1a2402981d703a6 0x2c00a801d0036) (w 0x11c004806700fe 0x260508093017a 0x25c079400b82f6 0x42401c837501da)))) (q (q (w 0x56050800b005a 0xa0c2dc89b30add 0x1a1408f836305f6 0x2ac2ed80f500be) (w 0x1aac17a837b00d2 0xcbc1ea85fd121e 0x19fc3398675143e 0x29e41ce8b370306)) (q (w 0x334213839508d6 0x1c1c3c287290dc2 0x1ddc09d8133026e 0x42400a85071102) (w 0x1d1c3c38795087e 0xe43c0802d0efa 0x131413380a10016 0x2b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118210453528751),(1,14429937839),(2,792729753094529159),(3,1024091),(4,69823362158505926692536435),(5,8523359635190152790131),(6,1026919682631073927),(7,41875367633739967990988546939722784883),(8,1026919682631073931),(9,1026919682631073939),(10,8523359635189950996526),(11,78),(12,59),(13,9298240006267967332527),(15,1572919),(16,139102583791803),(17,103367622153040725921095702),(18,8670992137874325233798),(19,5132046387552089907998960790126707),(20,8855446057364291944495),(22,138553096257582),(26,66196436950019579625201678),(27,15772016779),(29,846779544618819726),(31,106115354804252),(32,9298244509315087335593),(33,16913219638),(34,106394770212927811797917783),(35,1753174),(36,106114549751854),(37,139101174456495),(38,1139540460714754163),(39,1139537162515374182),(40,72542670466868099532832912),(41,102816082419832),(42,8634125667475641458857),(43,102816753762458),(44,1139543211238760635),(46,579422134675082694567583178890),(48,436897547064320014),(49,15033909344),(50,2535600816706162203105429503025169),(53,1892466),(55,16913219608),(56,15436464230),(58,8080637785668333297779),(59,5111721879524363398787399007289399),(61,76171219020333934464827560),(64,1761394),(65,8486511197883622342743),(66,16913219631),(68,554663030919726117656054939703),(69,9298244509318241591471),(70,139103724642491),(73,207),(76,8596727727233568022545),(77,1099002567986659442),(79,138553499271264),(83,842271545871089778),(84,36574175471422336863240214),(87,98968060182643),(88,36574175471427284128686105),(91,37783396492990286909382681),(92,120410684416114),(93,15436898419),(94,117660294963339),(95,9334921798841533825192),(96,12987642854850899402832),(108,623992812678263218750029684878),(110,8412526041763293757582),(111,7160314584412432151230586672595032),(112,1139539911294427251),(115,68915708536074926610923634),(117,9298194954321929101383),(119,579422134970316159343226077299),(120,8634112156672665083962),(126,116010557792371),(138,12618608822715979284559),(139,1080987069696835665),(140,34155954870290006558785615),(146,1062978719843836079),(156,1053968764360220726),(158,9298240000218438680622),(159,34760196392146288641253398),(160,14905428604010761609222),(186,12618009843414642122777),(188,192),(192,1523886),(193,3579082729299630284825),(197,1761465),(199,8412584596256037658792),(207,1058452027854921882),(243,15705358563),(273,1139516821147680944),(282,1139542662825058485),(289,139104395731117),(306,1515693),(326,53332287078425),(335,106115422871725),(342,986406530055569587),(364,842269899086971035),(385,1058449279075877039),(399,3579064711052628934670),(417,16107552880),(423,29319845722928921377816598),(456,4464634540575601393744),(465,116009685147786),(485,37783396497493886268317721),(539,869298644482064438),(563,68727329415222),(599,9298244509318174343337),(600,1859799),(605,12322861933837510909966),(682,36574286196927721115951121),(748,14942159955973048975366),(754,3547439),(758,11678122000),(762,3547417),(784,3547447),(796,70729761208660938741301345),(824,12483674158),(833,1523759),(846,1139544861982597307),(848,70729023428980979902242951),(853,3383667),(870,100953939941839588544659470),(930,1135026963334570077),(932,120960977551547),(936,837749804301860922),(945,1008886590141939808),(954,1135006073687965820),(989,117660227149882),(1067,14362820694),(1085,3449209),(1091,70730683680984159992774825),(1092,4464634536726706651192),(1097,102266662387880),(1105,1573050),(1113,1139543212648317130),(1124,1049465168827113642),(1132,3383639),(1138,2892119),(1145,1139516821147631770),(1147,15436791923),(1157,1085473625686343855),(1159,3383631),(1167,95667310641286),(1169,102816149790859),(1174,105565197271208),(1179,3383659),(1187,8634062630277010899082),(1285,84629271881429188815798289),(1288,120409141239986),(1295,3579064714900986707990),(1297,1585320401054588945),(1320,1085473625619234989),(1329,8633913992795529773222),(1344,9335151511563211907253),(1345,1080963428250927248),(1346,4169432588351825117201),(1347,12618090910408166268950),(1350,1139544862318485692),(1359,4169450602750334599185),(1360,102816485294234),(1363,102261091672122),(1364,15033811040),(1369,1058449279075868826),(1384,120409141239978),(1389,14631256154),(1417,842269349196808334),(1422,102260554784826),(1434,1139543212648366256),(1435,66196141802114400809312278),(1437,106115355115578),(1441,15034138713),(1444,1139516820946280621),(1445,128104850071694),(1459,6862837367098044964922),(1485,1058448728514699406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1871700 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xfc00c83cb1675 0x1f2c2c4870b04aa 0x504124401d8032 0x274034856b0bb2) (w 0x38c50584bb0816 0x17d4310890f11b2 0x222433f867305ea 0xe741978497143e)) (q (w 0x4dc3df86e5166e 0x3343a787b70276 0x2c74015c70b04aa 0x643e5801710ae) (w 0x5c51187be8067 0x1efa01cc0190dca 0x4ec09b808916ce 0x5c42b84c50066))) (q (q (w 0x5445180190f2e 0xc40b9802e8067 0x40c17580e50ea2 0x9540448a1f0bea) (w 0x1c2c1ce867f019a 0x2d0c01c86e5006e 0x4dc09581290f7e 0x1f2c00b88570276)) (q (w 0x228c00c87970032 0x40c0838750805f 0x19c401780328063 0x4ec00f402f802a) (w 0xd4c3a4401f8f4e 0x208c0928003017a 0x4cc0038789091a 0x2fc3d38775057a)))) (q (q (q (w 0x5840ae84bd02c6 0x7c26082e705ca 0x5c1ba80190f82 0x5840ae8163125a) (w 0xce2138118803f 0x4c008800d123d 0x7c073400d803e 0x4e00f80dc8023)) (q (w 0x36201bc01f031d 0xe8c097401f803e 0xf6491809f128e 0xb1c0e88ad1013d) (w 0xf4084809e807f 0x3ba01ec093007e 0x27c08480110076 0x7840fd82c70342))) (q (q (w 0x24c000803d03be 0x2447b401180c6 0x207c4a3829f0172 0x1d8c03180070002) (w 0x4403c807f0256 0x18a000c093107a 0x1ea000c0010096 0x2a8400940098082)) (q (w 0x460d18b9b1626 0x1f2c3e180b10f8d 0x5c3df87970e16 0x29c14040138032) (w 0x68c01b800505b2 0x1f2a002c9230606 0xf600c8b350132 0x11c3e182f302e9))))) (q (q (q (q (w 0xfe3cb808100d6 0x6409d87bf0e16 0xc4015405b802e 0x13c0178a630d42) (w 0x334543802315b6 0x80c0e38017008e 0x1f2c3cb82430e16 0x2b6a011c019154e)) (q (w 0x1424197833908aa 0x148c2e2863901e2 0x24dc2b086a102e2 0x19cc02a87c514c6) (w 0x1b9401c8893007a 0x242c09b81330552 0x5c1ba80230316 0x1e5c121870b0406))) (q (q (w 0x16c00c8aa7091e 0x8c47280388047 0x6409b87bf154e 0x1dc01f40238276) (w 0x11ac24a867311b2 0x4cc372872d073a 0x1f3409d87bf026e 0x643cb870b0046)) (q (w 0x23da011c01706ea 0xc015c1c7002a 0xf1404d403182b2 0x21ec2d781150b0e) (w 0x19dc138805311b2 0x23245a581e70ce6 0x22c257804509c6 0x2d0c01880050002)))) (q (q (q (w 0x80c00b83751216 0x4cc09d81370096 0x160118003008e 0x1416283030081) (w 0x16011804b0406 0x994004800b00d5 0xdc48583030006 0x80c011804b000a)) (q (w 0x26042802c800b 0x164004810900ad 0x2e00281810316 0x1409d806b0105) (w 0xcbc03a4023808e 0xaf403684370976 0x23dc3398015121e 0x4cc00b8375008a))) (q (q (w 0x4ec55481370bda 0x240c0800b14a2 0x560118047000a 0xb638382bd0e11) (w 0x119c03084c90721 0x1b40e787b10f66 0x125c33f85e5057a 0x1e4a018c017073a)) (q (w 0x1ddc394879500ca 0xb2c0ca81e30062 0x1c400682971542 0x4cc00b80810b56) (w 0x4ec55481370bda 0x424016800b14a2 0x5400280090302 0x5615e87b0801b)))))) (q (q (q (q (q (w 0x10c414682bd0f25 0xb409d8aa9001a 0xf1401a400d800a 0x8443d085730212) (w 0x1aac01381390d9a 0xcbc33988b3121e 0x1b4146831f092e 0x17b41ce8375057a)) (q (w 0x5c09d8aa9026e 0x234040829d005a 0x140c080590962 0xce45688782804f) (w 0x12942858509032a 0x2a3434e878d0a46 0x22243398587126e 0x1243c98255092e))) (q (q (w 0x23403880270eee 0x4dc2f6839d0102 0xb400b813b1552 0x140c08059053a) (w 0x2dc3c9400d801a 0x1caa013c7290f2a 0xaf43d887b3016e 0x2040114027804e)) (q (w 0xb2c1118283004e 0x2c016800d0416 0x60409d81331552 0x2dc3d84005800a) (w 0xd407e8a110506 0xaf403687b30e56 0x60409e8109002e 0xdd408b8133005a)))) (q (q (q (w 0x4dc2f68005002e 0xea005c13b1552 0xab4057803500ce 0x424005829d11e6) (w 0xdd409b81170302 0x4ec5548005002e 0x8e14b8050801b 0x6040c58137001a)) (q (w 0x224a006c003000a 0x4ec009402783f6 0xc600285ab0027 0xc004400d801a) (w 0x2a7c0148048806f 0x78c541804d0a46 0x4ec11185ed1552 0x141a1818b026e))) (q (q (w 0x340188037053a 0x2a2006c0310006 0x1c2c3dd8255019a 0x1f2c070802f009e) (w 0x1f1c0c08683008e 0x340108797000a 0x7d401340298032 0x98c5a440278302)) (q (w 0x221c027402f82b2 0x1eec12a80cd0152 0x1f2c01788930e16 0x1f1c0c08047004e) (w 0x340108797000a 0xb2a013c0290032 0xaa40148005046a 0x161c540402f804e))))) (q (q (q (q (w 0x1b9409d87bf0aaa 0x1c2c12a802f0402 0x1e5c00287c70302 0x843e580270052) (w 0x1f32013c019001a 0x643cb8027003a 0x1740cd802a8033 0x42400b837501de)) (q (w 0x760068019017a 0x67c008800f0175 0x1400e801b1566 0x640068109004e) (w 0x15c011800a801f 0x9c0028109001e 0x302005c019026e 0x334213813f01be))) (q (q (w 0x10c037809f0e8a 0x4ec09981170016 0x340238027026e 0x2e002801706ea) (w 0x1d140668427069d 0x1aa006c04300de 0x2f44a3400f8016 0x60c41283c50212)) (q (w 0x1cec38c800708d6 0xdd417980eb0f52 0x11c0258133002e 0x452003c00f0006) (w 0x2d0c00b849711ca 0x42405e8947078a 0x12c0998007001a 0x5c1ba813b022e)))) (q (q (q (w 0xc0238137000a 0x1fc0124003801e 0x1e025801b003e 0x3c00380030001) (w 0x1e4a000c0050276 0x10c45424003802a 0x88c0f1800309ca 0x141a180210316)) (q (w 0x2aa409b85ed005a 0xe00080710276 0xd402383c50065 0x42409e806d0102) (w 0x2c03880030012 0x45c2f6802d0686 0x4dc002801706ea 0x3c000813b1552))) (w 0x1400780128003 0x1790002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h31 h55 h59 h61 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1871700 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4108,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1216,(R u98 Z2163 98),Z3489⟩,⟨(R u79 Z344 79),(R (R Z1499 u95 95) u125 125),Z2374,Z3765⟩,⟨(R u79 Z656 79),Z1779,(R Z2695 u124 124),(R Z3918 u76 76)⟩,⟨(R u18 Z985 18),Z1988,(R u123 Z2953 123),Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1288,Z2227,Z3579⟩,⟨(R u1 Z420 1),Z1533,(R (R Z2482 u111 111) u128 128),Z3827⟩,⟨(R Z697 u16 16),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),(R (R Z3938 u76 76) u124 124)⟩,⟨Z1063,Z2025,(R Z3013 u124 124),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1344,(R (R Z2297 u47 47) u61 61),Z3672⟩,⟨(R (R Z511 u66 66) u76 76),Z1606,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2793,Z3958⟩,⟨(R u82 Z1113 82),Z2062,(R (R Z3201 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4162,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2336,Z3722⟩,⟨(R Z587 u16 16),(R u98 Z1737 98),(R Z2643 u119 119),Z3900⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3999⟩,⟨(R (R Z1181 u95 95) u119 119),Z2102,Z3335,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4112 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1223,(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨Z353,Z1508,Z2379,Z3786⟩,⟨(R u79 Z660 79),Z1791,(R (R Z2721 u55 55) u61 61),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z2966,Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1305 18),Z2232,Z3613⟩,⟨(R u65 Z443 65),Z1539,Z2512,Z3831⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1839 98),Z2757,Z3943⟩,⟨Z1070,Z2040,(R u127 (R u123 Z3056 123) 127),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1365 u59 59),Z2307,Z3683⟩,⟨Z520,(R u80 Z1649 80),Z2604,Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z2805,Z3982⟩,⟨Z1132,Z2067,(R (R Z3225 u125 125) u128 128),Z4062⟩⟩,⟨⟨⟨Z304,Z4166,Z304,Z304⟩,(R u31 Z1448 31),Z2344,Z3737⟩,⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3904⟩,⟨Z926,(R u98 Z1937 98),Z2920,Z4006⟩,⟨Z1192,(R Z2114 u97 97),Z3361,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,(R u123 Z2199 123),Z3517⟩,⟨(R Z375 u16 16),Z1516,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨Z671,(R Z1796 u97 97),Z2732,(R Z3929 u76 76)⟩,⟨(R u82 Z1011 82),Z2014,Z2977,Z4031⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u82 Z1322 82),Z2242,Z3620⟩,⟨(R u65 Z450 65),Z1552,(R Z2538 u97 97),Z3840⟩,⟨(R u80 (R u79 Z805 79) 80),Z1854,Z2768,Z3947⟩,⟨Z1075,Z2044,(R (R Z3093 u59 59) u64 64),(R (R Z4048 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1401,(R (R Z2323 u111 111) u125 125),Z3704⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3876⟩,⟨(R u18 Z885 18),(R Z1900 u97 97),(R (R Z2881 u55 55) u64 64),Z3986⟩,⟨Z1156,Z2076,Z3318,Z4067⟩⟩,⟨⟨Z333,Z1478,Z2358,Z3756⟩,⟨Z628,Z1754,Z2664,Z3909⟩,⟨Z950,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨Z1201,Z2140,Z3399,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1268,(R u123 Z2212 123),Z3543⟩,⟨Z402,Z1528,(R (R Z2461 u16 16) u64 64),Z3806⟩,⟨(R Z692 u16 16),(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨Z1045,Z2018,Z2990,(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z186,Z4138,Z186,Z186⟩,(R u82 Z1331 82),(R (R Z2272 u76 76) u124 124),Z3647⟩,⟨Z460,(R u63 (R u31 Z1566 31) 63),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u80 (R u79 Z812 79) 80),Z1866,Z2782,Z3952⟩,⟨(R u18 Z1094 18),Z2054,Z3195,Z4053⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1411,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z567,(R u34 Z1723 34),Z2630,(R Z3895 u76 76)⟩,⟨(R u82 Z906 82),Z1905,Z2898,Z3994⟩,⟨(R Z1176 u95 95),Z2089,Z3325,Z4071⟩⟩,⟨⟨(R u79 Z340 79),(R Z1494 u95 95),Z2364,Z3761⟩,⟨(R u79 Z646 79),Z1766,Z2671,Z3914⟩,⟨(R Z969 u91 91),(R (R Z1979 u47 47) u55 55),(R u123 Z2942 123),Z4018⟩,⟨Z1212,(R u98 Z2154 98),Z3446,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4109,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1217,Z2166,Z3491⟩,⟨Z345,Z1500,Z2375,Z3773⟩,⟨(R u79 Z657 79),Z1782,(R Z2697 u124 124),(R Z3920 u76 76)⟩,⟨Z995,Z1991,(R u123 Z2954 123),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1290 18),Z2228,Z3589⟩,⟨(R u1 Z421 1),Z1534,Z2488,Z3828⟩,⟨(R u80 Z701 80),(R u98 Z1829 98),Z2753,(R Z3939 u76 76)⟩,⟨Z1064,Z2028,(R Z3015 u124 124),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4143,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u31 Z1346 31),(R (R Z2299 u47 47) u61 61),Z3675⟩,⟨Z512,(R (R Z1632 u16 16) u64 64),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2794,(R Z3959 u124 124)⟩,⟨(R u82 Z1115 82),Z2063,Z3222,Z4059⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4163 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2338,Z3724⟩,⟨(R Z588 u16 16),(R u98 Z1739 98),Z2647,(R Z3901 u91 91)⟩,⟨(R u82 Z914 82),Z1929,(R (R Z2909 u119 119) u128 128),Z4000⟩,⟨Z1182,Z2103,Z3337,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1226,(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z354,Z1510,Z2380,Z3787⟩,⟨Z663,Z1792,(R (R Z2722 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z2968,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1306 18),Z2233,Z3614⟩,⟨(R u65 Z446 65),Z1541,Z2513,Z3833⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1840 98),Z2761,(R Z3944 u91 91)⟩,⟨Z1071,Z2041,(R u127 (R u123 Z3061 123) 127),(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z218,Z4148,Z218,Z218⟩,Z1394,Z2309,Z3684⟩,⟨Z521,(R (R Z1654 u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,Z2859,(R Z3983 u91 91)⟩,⟨(R u31 Z1134 31),Z2070,(R (R Z3226 u125 125) u128 128),(R Z4063 u124 124)⟩⟩,⟨⟨⟨Z307,(R Z4167 u124 124),Z307,Z307⟩,(R u31 Z1450 31),Z2345,Z3738⟩,⟨Z624,Z1746,Z2655,Z3906⟩,⟨Z938,(R u98 Z1938 98),Z2922,Z4007⟩,⟨Z1196,(R Z2115 u97 97),Z3384,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1256,(R u123 Z2204 123),Z3521⟩,⟨(R Z378 u16 16),Z1519,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3801⟩,⟨Z677,Z1799,Z2733,(R Z3930 u76 76)⟩,⟨Z1021,Z2015,Z2978,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z146,Z4135,Z146,Z146⟩,(R u82 Z1323 82),Z2250,Z3632⟩,⟨(R u65 Z452 65),(R u63 (R u31 Z1557 31) 63),(R Z2539 u97 97),Z3841⟩,⟨(R u80 (R u79 Z806 79) 80),Z1855,Z2769,Z3949⟩,⟨(R u18 Z1077 18),Z2045,(R (R Z3094 u59 59) u64 64),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1402,(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1669 1) 34),Z2624,Z3877⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R (R Z2883 u55 55) u64 64),Z3987⟩,⟨Z1158,Z2077,Z3319,Z4068⟩⟩,⟨⟨(R u79 Z334 79),Z1479,Z2361,Z3758⟩,⟨(R Z639 u15 15),Z1763,Z2665,Z3911⟩,⟨Z962,Z1955,(R (R Z2938 u59 59) u61 61),(R Z4014 u124 124)⟩,⟨Z1202,(R u98 Z2145 98),Z3436,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4122 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,(R u123 Z2216 123),Z3553⟩,⟨Z406,Z1529,(R u80 Z2474 80),Z3808⟩,⟨(R Z693 u16 16),Z1824,(R (R Z2748 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨Z1051,Z2019,Z2997,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4139 u124 124),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u82 Z1332 82),(R (R Z2273 u76 76) u124 124),Z3651⟩,⟨Z471,(R u63 (R u31 Z1568 31) 63),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u80 (R u79 Z813 79) 80),Z1867,Z2783,Z3955⟩,⟨(R u82 Z1103 82),Z2057,(R (R Z3198 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨Z249,Z4159,Z249,Z249⟩,Z1413,Z2329,Z3718⟩,⟨Z573,(R u34 (R Z1729 u2 2) 34),(R u123 Z2634 123),Z3896⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2901,Z3996⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,Z3327,Z4072⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1495 u95 95) u125 125),Z2365,Z3762⟩,⟨(R u79 Z647 79),Z1769,Z2673,Z3915⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),Z2947,Z4019⟩,⟨Z1213,(R u98 Z2157 98),Z3451,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4110,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1218,Z2170,Z3495⟩,⟨(R u79 Z346 79),Z1504,Z2377,Z3774⟩,⟨(R u79 Z658 79),Z1789,(R Z2699 u124 124),(R Z3921 u76 76)⟩,⟨(R u82 Z997 82),Z1997,(R Z2963 u125 125),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1297 18),Z2229,Z3606⟩,⟨(R u1 Z424 1),Z1535,Z2499,Z3829⟩,⟨(R u80 Z713 80),(R u98 Z1836 98),Z2755,Z3941⟩,⟨Z1065,Z2031,(R Z3017 u124 124),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u31 Z1347 31),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z515,(R u80 Z1644 80),Z2594,Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2802,Z3960⟩,⟨(R u82 Z1120 82),Z2064,Z3223,Z4060⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4164,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2339,Z3733⟩,⟨(R Z590 u16 16),(R u98 Z1740 98),Z2652,Z3902⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z4004⟩,⟨Z1185,Z2109,Z3339,(R Z4077 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1231,(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z360,Z1512,Z2381,Z3789⟩,⟨Z664,(R Z1794 u97 97),(R (R Z2724 u55 55) u61 61),(R Z3925 u76 76)⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z2969,Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1316 82),Z2236,Z3615⟩,⟨(R u65 Z447 65),Z1542,Z2525,Z3835⟩,⟨(R u80 (R u79 Z755 79) 80),Z1850,Z2762,Z3945⟩,⟨Z1072,Z2042,(R (R u123 (R Z3068 u91 91) 123) u124 124),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4150 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1397,Z2311,Z3686⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,Z2872,(R Z3984 u91 91)⟩,⟨(R u31 Z1146 31),Z2071,(R (R Z3227 u125 125) u128 128),Z4064⟩⟩,⟨⟨Z310,(R u31 Z1459 31),Z2356,Z3739⟩,⟨Z625,Z1751,Z2656,Z3907⟩,⟨Z940,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨Z1198,Z2117,Z3392,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4119,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1260,(R u123 Z2206 123),Z3524⟩,⟨(R Z379 u16 16),Z1520,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3803⟩,⟨Z678,(R u34 Z1802 34),Z2736,(R Z3931 u76 76)⟩,⟨Z1023,Z2016,Z2984,Z4033⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,(R u82 Z1325 82),Z2254,Z3639⟩,⟨Z455,(R u63 (R u31 Z1560 31) 63),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R u80 (R u79 Z807 79) 80),Z1860,Z2773,Z3950⟩,⟨(R u18 Z1081 18),Z2046,(R (R Z3096 u59 59) u64 64),Z4050⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4156 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1404,(R (R Z2326 u111 111) u125 125),Z3708⟩,⟨(R u79 Z556 79),(R u34 Z1719 34),(R u123 Z2628 123),Z3878⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),(R (R Z2884 u55 55) u64 64),Z3988⟩,⟨Z1161,Z2080,Z3321,Z4069⟩⟩,⟨⟨(R u79 Z335 79),Z1481,Z2362,Z3759⟩,⟨(R Z644 u15 15),Z1764,Z2666,Z3912⟩,⟨(R Z964 u91 91),Z1958,(R u123 Z2940 123),Z4016⟩,⟨Z1210,(R u98 Z2148 98),Z3439,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1282 u91 91),(R Z2218 u111 111),Z3559⟩,⟨(R u1 Z415 1),Z1530,(R u80 Z2476 80),Z3823⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),(R (R Z2750 u119 119) u125 125),(R Z3936 u76 76)⟩,⟨Z1053,Z2020,Z2998,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4140,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1337,(R (R Z2274 u76 76) u124 124),Z3654⟩,⟨Z472,(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨(R u80 Z817 80),Z1868,Z2787,Z3956⟩,⟨(R u82 Z1107 82),Z2059,(R (R Z3199 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z261,(R Z4160 u124 124),Z261,Z261⟩,Z1414,Z2332,Z3719⟩,⟨Z574,(R u98 Z1735 98),(R u123 Z2635 123),Z3898⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z2904,Z3997⟩,⟨(R (R Z1179 u95 95) u119 119),Z2097,Z3328,Z4073⟩⟩,⟨⟨Z342,(R (R Z1496 u95 95) u125 125),Z2367,Z3763⟩,⟨(R u79 Z648 79),Z1777,Z2679,(R Z3916 u124 124)⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z2948,Z4020⟩,⟨Z1214,(R u98 Z2158 98),Z3458,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4111,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1222,Z2185,Z3496⟩,⟨Z349,Z1506,Z2378,Z3784⟩,⟨(R u79 Z659 79),Z1790,Z2700,(R Z3922 u76 76)⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z2965,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1303 18),Z2230,Z3610⟩,⟨(R u65 Z434 65),Z1536,Z2511,Z3830⟩,⟨Z722,(R u98 Z1837 98),Z2756,Z3942⟩,⟨Z1069,Z2039,(R u127 (R u123 Z3055 123) 127),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4145,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u31 Z1358 31),(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨Z516,(R u80 Z1646 80),Z2597,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z2804,Z3981⟩,⟨Z1129,Z2065,(R (R Z3224 u125 125) u128 128),Z4061⟩⟩,⟨⟨⟨Z300,(R Z4165 u124 124),Z300,Z300⟩,Z1447,Z2342,Z3735⟩,⟨(R Z591 u16 16),(R u98 Z1742 98),Z2653,Z3903⟩,⟨Z917,(R u98 Z1936 98),Z2912,Z4005⟩,⟨Z1191,(R Z2112 u97 97),Z3341,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1234,(R (R Z2196 u47 47) u59 59),Z3515⟩,⟨Z365,Z1514,Z2435,Z3791⟩,⟨Z669,(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u82 Z1009 82),Z2011,Z2971,Z4030⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,(R u82 Z1319 82),Z2241,Z3619⟩,⟨(R u65 Z449 65),Z1551,(R Z2537 u97 97),Z3837⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1852,Z2767,Z3946⟩,⟨Z1074,Z2043,(R (R Z3092 u59 59) u64 64),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4152,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1400,Z2320,Z3688⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R Z2880 u55 55) u64 64),Z3985⟩,⟨(R Z1152 u55 55),Z2074,Z3317,Z4065⟩⟩,⟨⟨(R Z321 u15 15),(R Z1472 u61 61),Z2357,Z3741⟩,⟨Z627,Z1752,Z2657,Z3908⟩,⟨Z949,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z1199,(R u34 Z2125 34),Z3397,Z4085⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1267,(R u123 Z2210 123),Z3525⟩,⟨(R u80 Z399 80),Z1527,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3805⟩,⟨Z680,(R u34 Z1803 34),Z2745,(R Z3933 u76 76)⟩,⟨Z1044,Z2017,Z2989,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z159,Z4137,Z159,Z159⟩,(R u82 Z1329 82),(R Z2271 u76 76),Z3641⟩,⟨Z459,(R u63 (R u31 Z1562 31) 63),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨(R u80 (R u79 Z811 79) 80),Z1861,Z2781,Z3951⟩,⟨(R u18 Z1083 18),Z2051,Z3177,Z4051⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1410,(R Z2327 u125 125),Z3710⟩,⟨(R (R Z562 u76 76) u91 91),(R u34 Z1720 34),(R u123 Z2629 123),Z3881⟩,⟨(R u82 Z903 82),(R Z1904 u97 97),Z2897,Z3993⟩,⟨Z1167,Z2083,Z3323,Z4070⟩⟩,⟨⟨Z336,Z1490,Z2363,Z3760⟩,⟨(R u79 Z645 79),Z1765,Z2670,Z3913⟩,⟨(R Z967 u91 91),Z1971,(R u123 Z2941 123),(R Z4017 u91 91)⟩,⟨Z1211,(R u98 Z2151 98),Z3445,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1285 u91 91),Z2223,Z3560⟩,⟨(R u1 Z417 1),Z1532,(R u80 Z2479 80),Z3826⟩,⟨(R Z695 u16 16),(R u98 Z1827 98),(R Z2751 u125 125),(R Z3937 u76 76)⟩,⟨Z1058,Z2021,Z3001,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4141,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u31 Z1342 31),Z2276,Z3670⟩,⟨(R (R Z507 u66 66) u76 76),(R u31 (R Z1574 u15 15) 31),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u80 (R Z829 u76 76) 80),Z1872,Z2788,Z3957⟩,⟨(R u82 Z1109 82),Z2061,(R (R Z3200 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨Z262,Z4161,Z262,Z262⟩,(R (R Z1441 u76 76) u91 91),Z2333,Z3721⟩,⟨(R Z586 u16 16),(R u98 Z1736 98),(R u123 Z2640 123),Z3899⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R (R Z2906 u119 119) u128 128),Z3998⟩,⟨(R (R Z1180 u95 95) u119 119),Z2100,Z3333,Z4074⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1497 u95 95) u125 125),Z2369,Z3764⟩,⟨Z651,Z1778,Z2680,Z3917⟩,⟨(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),(R u123 Z2952 123),Z4022⟩,⟨Z1215,(R u98 Z2160 98),Z3488,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
