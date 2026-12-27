import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2539080 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12550840499) (lf 12765570287955625000986) (lf 3244381)) (node (lf 47832446984199) (lf 846779546229620890) (lf 1941733) (lf 14362001432)) (node (lf 2214830105) (lf 14564335817) (lf 133605831098546) (lf 14362001475)) (node (lf 58827831894059) (lf 50033618231379) (lf 3408159) (lf 58827831894059))) (node (node (lf 112161730035853) (lf 12685058227) (lf 123709890978005) (lf 3391851)) (node (lf 50031738707979) (lf 139100906021045) (lf 66527500755017) (lf 136349911810076)) (node (lf 811043) (lf 5436448843) (lf 66528306077785) (lf 123159664394326)) (node (lf 7315267629) (lf 5973385299) (lf 3359023) (lf 7315267629))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 6510338079) (lf 3449251)) (node (lf 121508719730837) (lf 630857) (lf 129207851638955) (lf 12482723875)) (node (lf 56628003266567) (lf 12322848423588720623686) (lf 16980484285) (lf 15369764960)) (node (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3522875) (lf 1360112928808026126))) (node (node (lf 1466519) (lf 8120639513) (lf 1013430876934635680) (lf 113259361976336)) (node (lf 720663361889681550) (lf 118211393167559) (lf 16175177905) (lf 117659958689846)) (node (lf 7046832169) (lf 53331750395921) (lf 3227907) (lf 2064613)) (node (lf 97318524526737) (lf 66526426882073) (lf 3342663) (lf 97318524526737)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 120960977617098) (lf 3490145)) (node (lf 14429905047) (lf 846779546229620890) (lf 1612345848116297798) (lf 15435874328)) (node (lf 6509830173) (lf 50033081294923) (lf 13724904574675183108148) (lf 2064451)) (node (lf 90068884532266470469812234) (lf 12470512451469814947906) (lf 3522847) (lf 90068884532266470469812234))) (node (node (lf 43432789811215) (lf 12685058197) (lf 139103053766869) (lf 3342701)) (node (lf 12550643867) (lf 1135011022027194524) (lf 132506789404873) (lf 113260301500446)) (node (lf 1482921) (lf 7315529805) (lf 1693419988130136120) (lf 128657222615126)) (node (lf 15906218155) (lf 14564368595) (lf 3211569) (lf 15906218155))) (node (node (lf 113261375783055) (lf 100617260679318) (lf 6376054863) (lf 3416479)) (node (lf 8117414155484147122316) (lf 1679561) (lf 129207784521898) (lf 15704342563)) (node (lf 100617059377319) (lf 114912858300615) (lf 1139544861982818492) (lf 133055940280416)) (node (lf 96768768688294) (lf 118211661586583) (lf 3440961) (lf 96768768688294))) (node (node (lf 1728691) (lf 1531963) (lf 106994141352965631956762658) (lf 9664503824)) (node (lf 87421510402190) (lf 117661570236615) (lf 64329148555347) (lf 126456051843126)) (node (lf 11342766217) (lf 132505178595533) (lf 3326211) (lf 16108044394)) (node (lf 132503030849681) (lf 53332287234073) (lf 3457359) (lf 132503030849681)))) (node (node (node (lf 13423149193) (lf 4094074931) (lf 120410617757850) (lf 3309923)) (node (lf 1269787) (lf 4094124077) (lf 128108608413863) (lf 16643981336)) (node (lf 6509830161) (lf 99740291233316286277107722) (lf 136905641320629) (lf 13825253454)) (node (lf 129205167055019) (lf 133605361361107) (lf 3260709) (lf 129205167055019))) (node (node (lf 43433863536651) (lf 31339772796951) (lf 139103053766813) (lf 3391859)) (node (lf 14698143899) (lf 175925887434800) (lf 132506789159081) (lf 10604027934)) (node (lf 1876149) (lf 15906480331) (lf 136905641238745) (lf 123159932829786)) (node (lf 15906349229) (lf 16443449557) (lf 3326259) (lf 15906349229))) (node (node (lf 114909770817679) (lf 3825655833) (lf 53332555800609) (lf 3441023)) (node (lf 10551960966121102983190) (lf 125358554317000) (lf 132507057873101) (lf 2064419)) (node (lf 100067236446375) (lf 114363102478478) (lf 2072801) (lf 15704342629)) (node (lf 96218677297294) (lf 118211594469526) (lf 3547567) (lf 96218677297294))) (node (node (lf 1237015) (lf 32439015923739) (lf 133056343867619) (lf 10469212184)) (node (lf 2214846493) (lf 7047028807) (lf 1666395641519685682) (lf 16912924726)) (node (lf 12416524425) (lf 114912858284177) (lf 3514795) (lf 16644964472)) (node (lf 32439284441139) (lf 123709622509769) (lf 3342675) (lf 32439284441139)))) (node (node (node (lf 2885902347) (lf 7852204085) (lf 53332555816989) (lf 3457383)) (node (lf 50031738724379) (lf 4094074909) (lf 1044962122311188646) (lf 113260167282716)) (node (lf 123156108116112) (lf 129207314800843) (lf 9150688575524852891828) (lf 16107814990)) (node (lf 3288703019) (lf 14698602707) (lf 3211559) (lf 3288703019))) (node (node (lf 43433863667727) (lf 1396146674501730326) (lf 9298167940976408625308) (lf 3342709)) (node (lf 85837127663781805736280084) (lf 581699) (lf 1630362445917470762) (lf 133051511095326)) (node (lf 56628003282983) (lf 15906480269) (lf 1121530463204868280) (lf 16107913306)) (node (lf 25841409253391) (lf 1761367) (lf 3506487) (lf 25841409253391))) (node (node (lf 1237141) (lf 3825639449) (lf 12986944728738600517664) (lf 9663873040)) (node (lf 88521357615255) (lf 56630687948871) (lf 9298240007368016167116) (lf 16107552814)) (node (lf 3288670247) (lf 53331750412365) (lf 138555110064352) (lf 16241279077)) (node (lf 3288719377) (lf 53332287348809) (lf 3293509) (lf 3288719377))) (node (node (lf 47832447000599) (lf 1414162721943142426) (lf 893029) (lf 12214255640)) (node (lf 53328528793625) (lf 14027399367) (lf 133605898215603) (lf 123157785346106)) (node (lf 32438747504683) (lf 132505178579089) (lf 3277079) (lf 16913465464)) (node (lf 11289668611578937106466) (lf 51133398278219) (lf 3539287) (lf 11289668611578937106466))))) (node (node (node (node (lf 1006706695) (lf 133603213615283) (lf 12765570287955624935450) (lf 3318163)) (node (lf 10256777044238889312262) (lf 103366643826858) (lf 2007269) (lf 14630469656)) (node (lf 53328528777241) (lf 15638077641) (lf 2007157) (lf 1966147)) (node (lf 58827026554891) (lf 63227757764691) (lf 3440927) (lf 58827026554891))) (node (node (lf 1171471) (lf 16443154611) (lf 123709890977997) (lf 3457387)) (node (lf 10671595675) (lf 103916399599773) (lf 66527500754985) (lf 16912711708)) (node (lf 434217) (lf 6241755211) (lf 66527500640313) (lf 14362124374)) (node (lf 7315365933) (lf 7852433491) (lf 3457327) (lf 7315365933))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 6376087639) (lf 3539321)) (node (lf 121508719730829) (lf 696393) (lf 129758144512202) (lf 13825064995)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 16980353213) (lf 126458870415456)) (node (lf 97318524510375) (lf 12617996333166656897046) (lf 3277117) (lf 97318524510375))) (node (node (lf 1728663) (lf 136901614297269) (lf 1859683) (lf 117657408552976)) (node (lf 87971601793174) (lf 127007486189767) (lf 16175145137) (lf 119858981978166)) (node (lf 7046897705) (lf 53331750363153) (lf 3260675) (lf 16108011622)) (node (lf 132503030849709) (lf 66526963769429) (lf 3244363) (lf 132503030849709)))) (node (node (node (lf 2617434119) (lf 16308953267) (lf 990912328639266970) (lf 3514795)) (node (lf 118209782210711) (lf 102816283967642) (lf 1612345848116297766) (lf 15704342552)) (node (lf 2214797329) (lf 58829979639883) (lf 13724918087123332661300) (lf 117661569302606)) (node (lf 102816082665643) (lf 120410953392339) (lf 3178789) (lf 102816082665643))) (node (node (lf 43433863553039) (lf 16443220149) (lf 121510733455517) (lf 3285391)) (node (lf 14698127515) (lf 4094107697) (lf 132506789404841) (lf 117658348077086)) (node (lf 1876137) (lf 5436448781) (lf 1693419987324829752) (lf 16107880534)) (node (lf 12685025453) (lf 14832804051) (lf 3162419) (lf 12685025453))) (node (node (lf 1187857) (lf 1515577) (lf 6376054815) (lf 3359103)) (node (lf 1302559) (lf 1745097) (lf 1941613) (lf 1966115)) (node (lf 127005338443943) (lf 114912858300559) (lf 3129438) (lf 136354475212896)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3473729) (lf 792729753094504590))) (node (node (lf 945853788618670228) (lf 33539064487979) (lf 106994141370980030466244642) (lf 16107307024)) (node (lf 1318945) (lf 126457663258823) (lf 64329148424243) (lf 128655075131446)) (node (lf 15637749927) (lf 114912858316945) (lf 3350935) (lf 136355146301546)) (node (lf 132503030833297) (lf 66526963769369) (lf 3490127) (lf 132503030833297)))) (node (node (node (lf 1812062219) (lf 7852171315) (lf 1810525) (lf 3342691)) (node (lf 32437673631771) (lf 4094124061) (lf 127008828350631) (lf 2064408)) (node (lf 88521357631633) (lf 120410416455883) (lf 139104664576213) (lf 15369617486)) (node (lf 102266259734699) (lf 14698586323) (lf 3309861) (lf 102266259734699))) (node (node (lf 25840603750407) (lf 30239992635415) (lf 123709890928797) (lf 3424627)) (node (lf 120409073901723) (lf 175925887434784) (lf 9150666052578913616040) (lf 126454441230366)) (node (lf 125356406571176) (lf 14832771277) (lf 16712016089) (lf 14630559834)) (node (lf 1433647) (lf 14564368533) (lf 3359031) (lf 1433647))) (node (node (lf 7674638247921714299016) (lf 8120639543) (lf 53332555735073) (lf 3473791)) (node (lf 10551960966121102983182) (lf 1630279) (lf 132507057873069) (lf 117659421818926)) (node (lf 126455515512999) (lf 114363102445710) (lf 2040049) (lf 15705350250)) (node (lf 1450033) (lf 1777753) (lf 3178821) (lf 1450033))) (node (node (lf 17044108140551) (lf 1414163272303001642) (lf 133056612303075) (lf 10603446296)) (node (lf 53328528793629) (lf 5973352521) (lf 1666395090623021106) (lf 113262180548666)) (node (lf 15637881001) (lf 123709085573265) (lf 3547567) (lf 2064624)) (node (lf 63225610018867) (lf 136903762043081) (lf 3359063) (lf 63225610018867)))) (node (node (node (lf 5033385995) (lf 4094074901) (lf 53332555767837) (lf 3211625)) (node (lf 32437673615371) (lf 4094009373) (lf 127558852591782) (lf 119857237147676)) (node (lf 319523) (lf 119860593524939) (lf 9298262528114529304756) (lf 136353267253326)) (node (lf 4094009387) (lf 16309215443) (lf 3309863) (lf 4094009387))) (node (node (lf 81605370723237347941498886) (lf 1396146124410372118) (lf 6510338139) (lf 3252619)) (node (lf 85837127663781805736280076) (lf 614467) (lf 1630362445917274154) (lf 136350046027806)) (node (lf 56628540153895) (lf 1695823) (lf 16980549869) (lf 133055537627226)) (node (lf 1360113478899417126) (lf 48934106587207) (lf 3522871) (lf 1360113478899417126))) (node (node (lf 1466517) (lf 8120639541) (lf 12986944728738600452128) (lf 85771570872336)) (node (lf 88521357615247) (lf 47834057990151) (lf 8855504637150434525356) (lf 16912859182)) (node (lf 3825541159) (lf 44535523155985) (lf 3162371) (lf 16643981413)) (node (lf 3288702993) (lf 66526963769431) (lf 3342661) (lf 3288702993))) (node (node (lf 30238650327047) (lf 103916399648939) (lf 958565) (lf 12482723864)) (node (lf 2214846481) (lf 14564270279) (lf 134156727894226) (lf 16107651130)) (node (lf 58827026571307) (lf 123709085524113) (lf 3490073) (lf 58827026571307)) (node (lf 11289920813158069854242) (lf 51133398278171) (lf 3359067) (lf 11289920813158069854242))))) (node (node (node (node (lf 1543626759) (lf 16308936883) (lf 12765570287405265141786) (lf 3375457)) (node (lf 12282224791) (lf 103366643826842) (lf 1892455) (lf 15033171992)) (node (lf 2214830097) (lf 15638143177) (lf 66528306159701) (lf 16241279043)) (node (lf 58827831861259) (lf 63228026216531) (lf 3473695) (lf 58827831861259))) (node (node (lf 17043571204107) (lf 12685090997) (lf 139103322218715) (lf 3178861)) (node (lf 102815008792731) (lf 139100906021037) (lf 13282128667113555558440) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 1693419988130267224) (lf 15369683030)) (node (lf 11879686315) (lf 5973385237) (lf 3506479) (lf 11879686315))) (node (node (lf 95668115996815) (lf 101167352135830) (lf 6376087631) (lf 3187075)) (node (lf 8117288054694580748428) (lf 827477) (lf 129758144512170) (lf 15033172003)) (node (lf 88859811084653856798556166) (lf 12322848423588720590862) (lf 139104664395965) (lf 128657893703776)) (node (lf 96218744414351) (lf 12617996333166656798742) (lf 3350935) (lf 96218744414351))) (node (node (lf 1466523) (lf 136901614297257) (lf 63229100089443) (lf 119856431841296)) (node (lf 87971601793166) (lf 127008023060679) (lf 1085497268139327664) (lf 123157516910646)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 3285391) (lf 136354877866086)) (node (lf 97318524493969) (lf 53332287332377) (lf 3293515) (lf 97318524493969)))) (node (node (node (lf 4764917767) (lf 16308986035) (lf 120960977617050) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 1612345848116068390) (lf 1966104)) (node (lf 53328528744465) (lf 50033081278475) (lf 139104933028083) (lf 119860592590926)) (node (lf 129204361732267) (lf 133605092925651) (lf 3195173) (lf 129204361732267))) (node (node (lf 25840603750411) (lf 1499191) (lf 139103053766861) (lf 3482023)) (node (lf 120409073885339) (lf 4094107681) (lf 136904835915977) (lf 119857371365406)) (node (lf 1482925) (lf 14027432139) (lf 16712114393) (lf 136353804124246)) (node (lf 15906250925) (lf 16443416787) (lf 3277107) (lf 15906250925))) (node (node (lf 44533509398543) (lf 3825655861) (lf 6375989279) (lf 3383707)) (node (lf 18144022421519) (lf 1876169) (lf 1639370194458083372) (lf 16241279011)) (node (lf 127005875314855) (lf 113813078204559) (lf 2072825) (lf 16913268832)) (node (lf 96768768688270) (lf 118761685926038) (lf 3506497) (lf 96768768688270))) (node (node (lf 12147990677) (lf 33539064487963) (lf 133606435250403) (lf 136349106503696)) (node (lf 18144022470681) (lf 126458200129735) (lf 1666395641519816786) (lf 16107618358)) (node (lf 12416589993) (lf 123709085573321) (lf 3449251) (lf 16913350762)) (node (lf 132503030800529) (lf 123709622509781) (lf 3178833) (lf 132503030800529)))) (node (node (node (lf 2885804043) (lf 4094107701) (lf 53332555817045) (lf 3408231)) (node (lf 50029859676187) (lf 33539064504349) (lf 127558852821190) (lf 86871887822876)) (node (lf 123705863954589) (lf 129206509478091) (lf 139104664576181) (lf 126457662455886)) (node (lf 128654538801323) (lf 16309199059) (lf 3326245) (lf 128654538801323))) (node (node (lf 43432789794823) (lf 1396146674501828646) (lf 123709890863261) (lf 3277173)) (node (lf 14698373275) (lf 175925887369248) (lf 1925227) (lf 128653464518686)) (node (lf 1368103) (lf 15906513101) (lf 16712016057) (lf 126458467762266)) (node (lf 26941189349391) (lf 16443482325) (lf 3408183) (lf 26941189349391))) (node (node (lf 7674638256168252850316) (lf 66524279136297) (lf 53332287299617) (lf 3506559)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 139104127639757) (lf 119858445107246)) (node (lf 126456052383911) (lf 113813011087502) (lf 2040033) (lf 1966181)) (node (lf 3288719405) (lf 53332287348821) (lf 3195205) (lf 3288719405))) (node (node (lf 30238650343447) (lf 1414163272303001626) (lf 827491) (lf 286744)) (node (lf 18144022437905) (lf 7047094345) (lf 134706483716307) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3383707) (lf 136355683172466)) (node (lf 63225878454323) (lf 1117015867454554312) (lf 3424599) (lf 63225878454323)))) (node (node (node (lf 95118293082253) (lf 7852236853) (lf 53332555702301) (lf 3309929)) (node (lf 50029859659787) (lf 11658617006051033448476) (lf 127008761233574) (lf 123155772080156)) (node (lf 352291) (lf 128656686547147) (lf 9298276040562678857908) (lf 16913121358)) (node (lf 4094042157) (lf 16309248211) (lf 3244331) (lf 4094042157))) (node (node (lf 96217938927759) (lf 101717107957911) (lf 6510338135) (lf 3375481)) (node (lf 103914654638229) (lf 680003) (lf 1630361895557480490) (lf 16912728094)) (node (lf 30239724199943) (lf 44535523139599) (lf 16980549853) (lf 136354072559706)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 3359035) (lf 1360113478899417102))) (node (node (lf 1728661) (lf 3825541145) (lf 12986944728738332016672) (lf 86871082516496)) (node (lf 88521357582479) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 102266795671606)) (node (lf 3825606697) (lf 53331750412361) (lf 3187075) (lf 16644874360)) (node (lf 3288670225) (lf 53332287348761) (lf 3162439) (lf 3288670225))) (node (node (lf 47830836371463) (lf 103916399583387) (lf 1876195) (lf 548888)) (node (lf 53328528793617) (lf 15638012103) (lf 134156727894194) (lf 136351925076026)) (node (lf 58827831877675) (lf 132505178546321) (lf 3490077) (lf 58827831877675)) (node (lf 11289920815357093109794) (lf 51133398212635) (lf 3391835) (lf 11289920815357093109794))))) (node (node (node (node (lf 2617368583) (lf 12550856883) (lf 121510733439179) (lf 3440993)) (node (lf 14429708439) (lf 103366643761306) (lf 57731273252903) (lf 827416)) (node (lf 53328528777233) (lf 1663051) (lf 66528306159669) (lf 16643981379)) (node (lf 90068884478223274941366282) (lf 12470404365078758056002) (lf 3490079) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 16443187381) (lf 123709890977949) (lf 3309933)) (node (lf 120407194837147) (lf 139100906021021) (lf 13282196222757233557544) (lf 100066161770526)) (node (lf 1417385) (lf 6241787981) (lf 1693419988130267192) (lf 126458199326806)) (node (lf 12684992683) (lf 7852499029) (lf 3522863) (lf 12684992683))) (node (node (lf 113260302041231) (lf 101167352037526) (lf 6376087583) (lf 3219847)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 129758144315562) (lf 15435874339)) (node (lf 88859811120682653817520134) (lf 12322848423038629232654) (lf 139104127525053) (lf 16107962464)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3375425) (lf 792729753094504590))) (node (node (lf 1728667) (lf 136351858458792) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 87971601760398) (lf 127008023109831) (lf 1990771) (lf 12214640694)) (node (lf 12416524455) (lf 123709085573325) (lf 3293443) (lf 16913317990)) (node (lf 132503030849705) (lf 66526963769417) (lf 3342667) (lf 132503030849705)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 120960977551514) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 1612345298024710182) (lf 16241279000)) (node (lf 6509830169) (lf 99740291179273090748661770) (lf 136905641320661) (lf 123159127523406)) (node (lf 129205167038635) (lf 14430150867) (lf 3227941) (lf 129205167038635))) (node (node (lf 43432789794827) (lf 31339772796967) (lf 121510733389981) (lf 3359091)) (node (lf 12550660251) (lf 4094042145) (lf 136904835915945) (lf 123155906297886)) (node (lf 1876141) (lf 14832738507) (lf 16712114361) (lf 16913186902)) (node (lf 12684992653) (lf 14832836821) (lf 3309875) (lf 12684992653))) (node (node (lf 114908697059469) (lf 3825655849) (lf 1843297) (lf 3408255)) (node (lf 17044242358287) (lf 1745101) (lf 139104396091627) (lf 16643981347)) (node (lf 127005875364007) (lf 114363102478534) (lf 2072817) (lf 15436914790)) (node (lf 96768768655502) (lf 118761685827734) (lf 3522881) (lf 96768768655502))) (node (node (lf 116560313417877) (lf 33539064422427) (lf 128658297356515) (lf 16912613392)) (node (lf 18144022470673) (lf 5436416071) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 15637815465) (lf 132505178595529) (lf 3482023) (lf 16242311282)) (node (lf 1466419) (lf 136903762043093) (lf 3277139) (lf 1466419)))) (node (node (node (lf 5033287691) (lf 3825639445) (lf 53332555817037) (lf 3424615)) (node (lf 32437539397643) (lf 33539064438813) (lf 127558852821158) (lf 100066027552796)) (node (lf 123705863954577) (lf 129207314784459) (lf 134706483601589) (lf 128656685744206)) (node (lf 128655344107691) (lf 133605361377491) (lf 3162407) (lf 128655344107691))) (node (node (lf 43433863536647) (lf 1396146674501828630) (lf 9298167940976811344076) (lf 3309941)) (node (lf 1286173) (lf 175925618933792) (lf 1630362445917470794) (lf 16107421726)) (node (lf 30239724216359) (lf 15906611405) (lf 16711884985) (lf 128657491050586)) (node (lf 26941189316623) (lf 14832803989) (lf 3424567) (lf 26941189316623))) (node (node (lf 7674638256168252833928) (lf 66524279136281) (lf 12986944728738600517712) (lf 3539327)) (node (lf 10551960965571011592206) (lf 56630687899719) (lf 139104127639725) (lf 123156980039726)) (node (lf 1384489) (lf 1712209) (lf 1974497) (lf 1966309)) (node (lf 3288719401) (lf 66526426882133) (lf 3227973) (lf 3288719401))) (node (node (lf 47830836387863) (lf 1414163272302936090) (lf 860261) (lf 11677319192)) (node (lf 2214846489) (lf 7047159881) (lf 134706483716275) (lf 119859250413626)) (node (lf 1400875) (lf 123709085556881) (lf 3244303) (lf 16913416306)) (node (lf 63225878470707) (lf 1794139) (lf 3490135) (lf 63225878470707)))) (node (node (node (lf 112161729937549) (lf 12416622771) (lf 12839352759550854397980) (lf 3342697)) (node (lf 50031738740763) (lf 103916399665309) (lf 1908841) (lf 16107405340)) (node (lf 417827) (lf 128657491853515) (lf 2039929) (lf 119861129461846)) (node (lf 3288702989) (lf 1744981) (lf 3309867) (lf 3288702989))) (node (node (lf 113810124972175) (lf 101717107859607) (lf 6510338127) (lf 3424633)) (node (lf 121508719763613) (lf 811075) (lf 130307900137643) (lf 12214255651)) (node (lf 56628540203047) (lf 44535523106831) (lf 16980549821) (lf 16913219674)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 3391803) (lf 1360113478899384334))) (node (node (lf 1269911) (lf 8120639529) (lf 15101272225) (lf 102264245534736)) (node (lf 87421577519247) (lf 98531217785703672605851654) (lf 9298240007367613317292) (lf 113261912113206)) (node (lf 3288670217) (lf 53331750412305) (lf 3195139) (lf 2064485)) (node (lf 11215841098488869093392) (lf 66526426882121) (lf 3211591) (lf 11215841098488869093392))) (node (node (lf 47832447049751) (lf 102816351084699) (lf 1908965) (lf 13825064984)) (node (lf 6509830175) (lf 13490512009) (lf 134156727763122) (lf 16912957498)) (node (lf 32438747488267) (lf 1728595) (lf 3359007) (lf 32438747488267)) (node (lf 102816619602099) (lf 12765570287955625001034) (lf 3490139) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a323bdc3970795 0xc04168477d84c2 0xd541a983150603 0xd5417c83508eff) (w 0x1e0e326857e8f03 0x1e1e06887858b8e 0x1a323c4c64d0b8d 0x1e2e3b8874707d6)) (q (w 0x3fc3c6c09f01a1 0x1cf435d86fd0876 0x1e4602f82848f1f 0x173a3c9c36b06a1) (w 0x15c42e645cf8ae6 0x1e2a3cac587056e 0x1e5e2a8854f0a9a 0x17243ccc6410c7d))) (q (q (w 0x1e7604f86f88f37 0x1d1a3cfc46d0929 0x1e8e2a787a18aa2 0x181a2d0c64d0b41) (w 0x1174303c63f0c82 0x10ec12980ff0a52 0x1dc439c86ed0d6e 0x3fc220845c8f4b)) (q (w 0x1e961ab87a48f4f 0xe6c1e880610a01 0x1eae3c186048f53 0x15c43d6c6550a95) (w 0x3543d8c5870f5f 0x1ed607f84410f67 0x1ede2ba864b0a95 0x1ed435b47b98c7a)))) (q (q (q (w 0x1eee326863c8f6b 0x1c401180870f69 0x13d41e583d10efe 0x153c24187a30f52) (w 0x1e941a8477f8a26 0x1c404387b50046 0x1e8e20483f5079a 0x192a3d2c7ab0f4d)) (q (w 0x1e9e2a586050c9a 0x19342de47a988ba 0x153428187a28b7b 0xc5429e85510a9e) (w 0x1e8e24182e105a2 0x123c30cc56f0c31 0x1ef60b382448f6b 0x59c099818d02a5))) (q (q (w 0x3423dfc249048a 0x2243df47a58f4a 0x14ec26382e70f46 0x120c17082d1062a) (w 0x130c27a84f70e8e 0x1dfc17082d1062a 0x15442a784830f2e 0x1dfe28a85130a76)) (q (w 0x4cc0c6820b02a1 0xb8c24e849502d6 0x1e8e3dd85b28f2f 0x10223ddc3eb0d01) (w 0x1dfc39547c18632 0x92c122477f8a9e 0x1f160b584b28f87 0x1da2180c32d0601))))) (q (q (q (q (w 0x1dfe3bf87c78a9e 0x1f261b5837105a1 0x1f2e1aa878105d9 0x7422c4c5730b11) (w 0x4fc0dd47cd8322 0x153c2a687708f9f 0x1f4e3be85288fa3 0xc6420484f50985)) (q (w 0x1a1227ac53d0a76 0x106434f47d587c2 0x99c12247d78e72 0x18c099818d02a2) (w 0x125424e850102d6 0xc5416882e30f2e 0x1534241846d0986 0x1e5e29d85150a26))) (q (q (w 0x94c3dcc7b90a51 0x1f6e2a7877c8fb3 0x21414287b10f1d 0x82c3df807100be) (w 0x1bbc12886908f1f 0x153424187db0f1e 0x1e5c27a85150a7e 0x1fc3c6478f887a)) (q (w 0x1a7a3cbc43d01fe 0x10f42a547bf8526 0x39c02f80e48fb7 0x15d432587da8fbb) (w 0x1f441ed85290c7a 0xa123c7c5030f1e 0x1d1a3e8c20d015e 0x1e3e2a8854f0f1e)))) (q (q (q (w 0xada3edc54f0df5 0x15b407585c98b92 0x73431f87dd03a6 0x92c0a985290086) (w 0x214124824502ce 0x1f743ec86ec8fbb 0x140c21e877107b6 0x15442a7854d0e8e)) (q (w 0x15b40e985c88fb3 0x14a40a9863f039a 0x924122824b02ce 0x34c37680710046) (w 0xf6c21e879701a2 0x1f4a2e4c09f01fe 0x17242bf85750c7a 0x1dc439c86b707b6))) (q (q (w 0x15442a7854d0e8e 0x13dc14187d90df6 0x140c3c784c508da 0x14ec3bf853f0a9e) (w 0x73a27ac7c709ea 0x10f438f44f78086 0x2c420645758876 0x1c8422187308aff)) (q (w 0x27c06945758aea 0x90a31fc0ff0b93 0x1dfe0a6849b02e6 0x1e3e21d84410d59) (w 0x199a3cbc1810379 0x39a3e3c0ff01f6 0x19142d547d3822e 0x16ae09281fb0b16)))))) (q (q (q (q (q (w 0x14723ecc2530469 0x16f42e347dd844e 0xc061d483008fbf 0x13fa3f0c14f092d) (w 0x153c3a6450d8a1a 0x1f9615382848fc7 0x18223f3c04301c9 0x17362e686098c16)) (q (w 0x17aa2f4c62d0bd1 0x15b42db45eb8c16 0x16de32685fa8adb 0x19242df45fb8c0a) (w 0x1be4153874c8fd3 0xb1c2b585da8fd7 0xdb416847ed8b2a 0x1fc6173834e8fdf))) (q (q (w 0x152a3f7c4230fdd 0xc4c20746518ca2 0x10c38647f3885a 0x15bc2d147f58daa) (w 0x172e2e581bf0adf 0x1fde21f84490e41 0x1fe638780430dad 0x10f438580430da5)) (q (w 0xd9c16846d38ff2 0x1d3421d873e86cf 0x16ce32685b28ff3 0x16e23fdc79b0a51) (w 0x161c11c87fd8ae2 0x17d632085f48fff 0x200e1e288018b06 0x160a2f9c64d0be5)))) (q (q (q (w 0x1ff411d48058ada 0x18b432948078b0e 0x6fc2d1c54b0b46 0x169e2b985a69013) (w 0xb42405c14f0491 0xf6c377442d885a 0x1812406c6e50dc2 0x15c42c3480f8be6)) (q (w 0x1b94129874a8ae3 0x7f42b285ac8b0f 0x174c16345658b22 0x1d863b081328b5b) (w 0x15ae092856b0b29 0x85e16382170bb6 0x165614380650505 0x2046225843d0d5d))) (q (q (w 0x3a2409c48309f9 0xe641e648158166 0x20660c884c6902f 0x131240dc04301d1) (w 0x2c4071481d88da 0x1032410c085103f 0x19242fe4823884a 0x209e2368500904b)) (q (w 0x126a414c2e106a5 0x352415c14b0956 0x53c0e8482d9006 0x20c614986a2905f) (w 0x152c15a87890c95 0x1c8422086aa8c97 0x11943a247899022 0x11f424184fa9023))))) (q (q (q (q (w 0x20d61c783cc9067 0x91232ac60b0ca9 0x76415b4837840e 0x7642e582b69073) (w 0x18ce32086328b97 0x18ba41dc32d063d 0xcbc18e462f8c9a 0x10c326c40d0822)) (q (w 0x20fe1038284907b 0xfc09f85cb0cc9 0x10fc21d870d0fea 0x19242da45cb8046) (w 0x18f429546658c62 0x21061ab83528feb 0xa1226ec48109b9 0x9d2421c21f044a))) (q (q (w 0x1bd2422c2b30fbe 0x111439848478516 0x19142ad48498e1e 0x494000858b1097) (w 0x213e0bd8183109b 0x18c2428c3eb0a51 0x6040e046318c92 0x2156130868490a7)) (q (w 0x242bc2510d01 0x18522adc55d0ab6 0x1e8c295455d8fd2 0x6940cb46158472) (w 0x944129869090b3 0x21763ef827690b7 0x1c3242fc0b30819 0x2126424843b087e)))) (q (q (q (w 0xb42430c2570ce5 0x7dc13c486386de 0x15ce2b985c090cb 0x3a22e0c25710a1) (w 0x4fc247485180e2 0x11c623e847090cf 0x21a6387843d0e15 0x1312435c253056d)) (q (w 0xa4c42244cf899e 0x21b60c881cc908b 0x130a422c1f71089 0x10a4216486f8a8e) (w 0x21c60588410885b 0x38a434c7f710d1 0xec428c487380c6 0x21de05a840c90eb))) (q (q (w 0x732311c62d0c45 0x732316c1a70356 0x1574432487982ca 0x7dc13a455d891e) (w 0x21ee0c084ba90cb 0x12f2310c6490c41 0x15cc139487d88ca 0x1bdc21d86f890ff)) (q (w 0x1cd2440c0b1015e 0x1fba441c7430876 0xc6420847ef8842 0xbfc17e8174910b) (w 0x221e0ec866a82eb 0x4d411c48898db2 0xf3417d82ea9117 0x89c13342eb87a2))))))) (q (q (q (q (q (q (w 0x185e3208616911b 0x54a22fc45f01c5 0xb9c1aa41538f7a 0x108e21182d08c83) (w 0xd423dec3af05a1 0xbec1e6488f8086 0x224e197840c9123 0xf3a44ac0b101d1)) (q (w 0xfc416843018602 0x49c13343ed87da 0x22662108422912f 0x125a44dc3e10a51) (w 0xdb41b3489d82a2 0xdb6021835486cf 0x19444fc1530491 0x228e04288a181c6))) (q (q (w 0xb1c000884b0ba5 0x212e0f8884c8ba7 0x22962a2822b0a39 0xa2a453c2090491) (w 0x1fb409248a98412 0x11be23e846e8fdb 0xf32455c2fb05d1 0xed427d48ad872e)) (q (w 0xd3a1c8c391081a 0x22441e848af8632 0x15962b281249123 0x22c606887ab08b1) (w 0x342449c8930821 0x1402459c44b00ee 0x124c23848b58412 0x22e63248580916f)))) (q (q (q (w 0x193a45dc7a708b1 0x152c1ff88bd904a 0xc2418685d2917f 0xc0c17c849a9183) (w 0x231618e84089187 0x231e11b880501a9 0xa123fdc7fb0565 0x9c427948c98166)) (q (w 0x130414548cb897a 0x5c417f8010919b 0xf14407845c8023 0xbfe45c85fc82e3) (w 0x11722fec3810ba5 0xa41af80d30f56 0x22e604980d0901f 0x22cc03b83dd1005))) (q (q (w 0xb441c5831a919f 0x234617383d08717 0x74227ac4f509fd 0x1544154487990f2) (w 0x10042fd845891a7 0x15a42e285e68bf7 0x130a187c001061e 0x82427e44d589aa)) (q (w 0x44c05280e48bcf 0x1ff42fb48d5807e 0x235e40282368ffb 0x200e03f880301a1) (w 0x23660a684ab092d 0x17da46dc35d08b9 0xf1432ac54b0caa 0x237e3d8878c91bb))))) (q (q (q (q (w 0xb1a327c64f0a95 0x2241e645db8bb6 0x1ebe3d785fe91c3 0x152a471c0610799) (w 0x3ac07146538ca6 0x17de30585f691cb 0x195a46ec07f11b9 0x239e2a582790ae6)) (q (w 0x195c2ddc5d10b75 0x95c2e8c54b046e 0x192432748e980f2 0x23ae2dd823a8c93) (w 0x342476c2ed069d 0x180c31b48ef80fe 0x23c616385090bb2 0x125a479c0630489))) (q (q (w 0x175c16348f5829a 0x23de17484948baf 0x1f1624a87c50939 0x9dc2dfc6490b7d) (w 0x23e611582848c93 0x100a47dc09f04f1 0x176416348fd813e 0x1404111851c8bb3)) (q (w 0x182c2ff422389f6 0x23fe03f82368bff 0x130a36cc54f0db1 0x16fc13a49018636) (w 0x1e6e3cd82b28b7f 0x22f62a588bd0801 0x34a481c2e70795 0xb4c1a249058052)))) (q (q (q (w 0x14662418518920f 0x1f7228dc4830a35 0x120c28e47dd8906 0x136e24084da8a3b) (w 0x137a259c47f0965 0x120426c44df8902 0x21d6241887489b3 0x61a452c3b51149)) (q (w 0x11dc2524187823a 0x142623d8508894b 0x622188c2bb0621 0x11dc2534189823a) (w 0x142e23d850a894f 0x7ea0fec11f03f9 0x47c0fc41fb823e 0x133623c84cc83f3))) (q (q (w 0xe221c3c2bd070d 0x46c0a34389857a 0x51608d8144828f 0xb7216fc2b905bd) (w 0x48423442dd8572 0x119e090846688d3 0x1e22235c12108d5 0x111c3c646d38da6)) (q (w 0x18fe220863e8f13 0xc3a2d5c11f0b55 0x172c3c7430f8576 0x1e3608e884e8b97) (w 0x23020b8c43d02e1 0x113440742bb8576 0x203e22088ce8f1f 0x1e922fec2bd0bf9)))))) (q (q (q (q (q (w 0x10ec2fd47a58882 0x159e2b380008bf7 0x22b4c5690001 0x1584000455f8abe) (w 0x62b180008ac3 0x4922b1c58b0249 0x163c092458b8b1a 0x163e2c881248b1b)) (q (w 0xb1a092c5930249 0x195c2a542c78baa 0x15ee305857a8a97 0x183a2bec60b0af9) (w 0x19142ee45918c8a 0x165e32285968b27 0x162a2afc6470abd 0x191c163458b8c8e))) (q (q (w 0x158631d8560858f 0x175a2c6c63b0b19 0x18ac00045d58c76 0x163e315858e8003) (w 0x159a2ebc6030bc9 0x180c2ec45678c06 0x16c62e285b08bb3 0x11a22b4c5c50ad1)) (q (w 0xafc2334469857e 0xafe15f846a88cf 0x119a234c47508d1 0x11d415f446788ea) (w 0x11ae23e8472857f 0x1b4a239c4831149 0x112c47745c58fee 0x179607e878e8bbb)))) (q (q (q (w 0x2372301c0f9101d 0xa4c159460b8896 0x18ae18588be8c1f 0x18ee25084a30fd9) (w 0x652322c063113d 0x191e1458285034e 0x1edc2e3465780ce 0x1e3e2b385ae8da7)) (q (w 0x1fde27e83ad0a01 0xa12407c31f069d 0x1f42b4484f814a 0xb542e948a581aa) (w 0x1b4c15b48bf85b6 0x1ec63d880d09183 0x233e10580850489 0xf4246ec1ef0f85))) (q (q (w 0x173c15948ef8736 0x242e36982b29213 0x1324486c1a909bd 0x244603883ce921f) (w 0xaea489c0790785 0x187248ac2db05aa 0x186c252461d8bb2 0xf3248bc58b0c37)) (q (w 0x178416f491980be 0x244207491b8ad2 0x247e1bf83cc923b 0xf42322c0690c89) (w 0xb3c1fa492185a6 0x24962b586289247 0xf2a493c10f0565 0x1252494c3cf00c6))))) (q (q (q (q (w 0x11b4495c2e50952 0x24be2368222925b 0xb6c1e28005068d 0x24ce23684c29263) (w 0x86629582190a11 0x24d6289838d09f5 0x126a10cc2190a49 0x145427e493785ca)) (q (w 0xc9c19183409273 0x5c00285689277 0x7e249ec3450682 0x180420f493f8462) (w 0xe1c276441f8baa 0x134418b84c28bab 0x2506055840c8c03 0x187a4a1c2fb07e9))) (q (q (w 0x173422c49458ad6 0xbf424b49478566 0xa940ca4949893a 0x1514142494b8516) (w 0x8ac28e454589fe 0x248e1648922929b 0xada4a7c20d0515 0x19c20749518b8e)) (q (w 0x255616c83c092a7 0x247a32bc0690cad 0xc74207491f80e2 0x90a18ec8c500ce) (w 0x10ac16848c58412 0xcdc4864957885e 0x61a19bc4c30992 0x116a2c6c58d0b3a)))) (q (q (q (w 0x8c483459d8f4e 0x130a3d3c0e9079e 0xfbc168490789a2 0x12b424a490d87e6) (w 0x10264a98408895b 0x14a26ac31709a9 0x18cc27640218042 0x81c12440538ca2)) (q (w 0x146a4adc08912b3 0xe144aa495d8456 0xe7428046558caa 0x257e03a80d092ab) (w 0x2472199c33305a1 0x824142491d8826 0x144410184fe92c3 0x13ec03484fc92c7))) (q (q (w 0xfc08980e492cb 0x25a6173849492cf 0x1f024b5c03f01c9 0xc4c204496d8752) (w 0x25c618a82d092df 0xc3c2f082c105bd 0x1004006801b0ad2 0xb061e183c107fe)) (q (w 0x64a2f0c0871069 0x162c2d448358352 0xf74489497383be 0x25d64ab840e9227) (w 0xf0c1e0800d05bd 0xb9c03183ce85bf 0xe1416049779206 0x24a617089288583)))))))) (q (q (q (q (q (q (q (w 0xd3a4b6c3af12d9 0xc54483497985c6 0xc644a987c0920f 0x181e303845892a7) (w 0x25ee251813b0915 0x126a4bec07f01a9 0xe6c470497f893e 0x143e28784fa91c3)) (q (w 0x26061ce80b50821 0xd3a3c9c3150f25 0xda44314983862a 0x218e18f87f086d3) (w 0xb024c2c07f0f11 0x116430285f30b6e 0x261e1cc840c8583 0x240a4a0c39d1281))) (q (q (w 0x1b6436d490380c6 0x19c02f88d08db7 0x125418287c49313 0x12b617184ac8f8b) (w 0xf0a19ac33505a1 0xe141e0498b870a 0x263e1068284931b 0x176a4c8c08501c5)) (q (w 0x8e20fcc1f90b62 0x26420045b18b76 0x147409684de9327 0xa9c34b49958a76) (w 0x1bb24cbc4190de2 0x266e37889998a9e 0x67c19583a5042d 0x2e605d80b902ba)))) (q (q (q (w 0x1bb205dc54f0de1 0xa4c325419f8aae 0x1bbc1f08678842f 0xf441a684108657) (w 0x98437743a58732 0x267e0c8828a933b 0x251a4d0c46d0991 0x158a4a3c3eb04c2)) (q (w 0xb424d1c1d503ae 0x1332219c4350866 0x96415944358652 0x75c09249a5851e) (w 0x88414549a783aa 0xea427d49a9850e 0x1dc33c49ab8762 0x26be0f481cc935b))) (q (q (w 0x26aa4d8c191050d 0x5540e849b388da 0x5c18749b590f2 0x26e627388b6936f) (w 0x742211c3af0845 0x20b242cc1cf10b2 0x7a40e7482d80ee 0x26f60a584969377)) (q (w 0xd4a4dfc11501c9 0xcc418d49c18086 0x271626489c3898a 0x243a4e3c16b02a9) (w 0x13f2487c93308da 0x7224e4c2030a22 0x6bc00f49cb8296 0x34a063c0c5018e))))) (q (q (q (q (w 0xb420d7c095088e 0x1fce3f989cd85c6 0x1ada4e7c13503a1 0x41c34a49d18a9e) (w 0x274e216840c820f 0x275616883af0819 0x1af21b7c36f069d 0x4d430a49d793a2)) (q (w 0x185624a849d093e 0x11044ecc7e30e8d 0x238c3fb49db93ae 0x154c3a349ab9356) (w 0x275644989d493bb 0x277e1e883cd05f6 0xad24f0c0871129 0x74c0bb829310ba))) (q (q (w 0x217607581cf03a2 0x6ac4f1c2210551 0x279e030828493cb 0xeac19949e981d2) (w 0xbe4199c411081e 0x554093819685f3 0xd4a4f5c859136a 0xdb61b6883b9076)) (q (w 0x1d22180c30106a5 0x27844ed49ed8a02 0x207a4f8c84913df 0x21244ed89f3810e) (w 0xe6417549f590d2 0x27e61cb850093ef 0x1c2a4fdc19b1099 0x276421e843f13de)))) (q (q (q (w 0x255c20649ef9092 0x10fc38988490232 0xe641e883cd05f6 0x27bc01e80db01ba) (w 0x10f421f870b13b6 0x1c2e4fa884913b2 0x27be42480b113b5 0x3a24fec14f048d)) (q (w 0x280602189ff810a 0x1852501c9db0e16 0x11ac4f583eb05c6 0x153418c82850e5a) (w 0x274c208840d0a86 0x1b8403888570e5e 0x18c03087251406 0x1c2c02180e90d02))) (q (q (w 0x150e4ec843d13b6 0x13fc206853d0e5d 0x10f403080630a86 0x1c2c02180e913b2) (w 0x1c2c02189e113b6 0x150e4ed80b113b6 0x73408c81e90e71 0x10ec2a180a301ce)) (q (w 0x1c2c02180e913b2 0x4b4010461593b6 0xfd41338119059e 0x9140a485370022) (w 0x12fc27287388023 0x70c00889eb138e 0x244073885d0c2a 0x262403280af0dee)))))) (q (q (q (q (q (w 0xb841a480a30d36 0x3a403383cd07a2 0x1c7c4ed870b0086 0x276421e843b0a86) (w 0x4641ba87388023 0x28c008888f01ce 0x276c385804301d2 0x462a189d90876)) (q (w 0x42010c5010e75 0x10ec2a1871f010e 0x464ed89d9087a 0x276c043898901c5) (w 0x5420e1c5751092 0xb8624a849d02d6 0x1a0a1a4c2510d05 0x21c0734543821e))) (q (q (w 0x276c1a485430b96 0x70c44187310aea 0x276c04588a08693 0x150e0e185750022) (w 0xd262a183490dc5 0x1b922a1c1810e89 0x6fc09a813f0492 0xa4c15a85c70b42)) (q (w 0x199c34e81d9020a 0xfc44080a300ca 0x21c07380e30046 0x21244ed81c31106) (w 0xd2421d86d70aea 0x40434241c38022 0x15d61ba86668693 0x276c058899113b5)))) (q (q (q (w 0x150c37c45cb8386 0x5dc208828b0632 0xadc2e385a1037a 0x18c34282510216) (w 0x1b940e180e300c2 0x199c0ec80230b96 0x4436b89db007e 0x172e23184bc8a87)) (q (w 0x2c44ed854301c9 0x38a2a1c1c313b6 0x21a44f78615810e 0x130a2a1c9db0a86) (w 0x126a37bc4c9106a 0x21c340470b860a 0x276c06f89908e4b 0x215e173849c906b))) (q (q (w 0x6f40bb8181108d 0xadc39485c70b42 0x198c20881d90632 0x94404380630b8a) (w 0x8c2a1843d021e 0x70c06f8061007e 0x276c4fa88351336 0x276c2a1843d0e4a)) (q (w 0x276c40f81c281bf 0xbe41a840df81be 0xb9416842f986aa 0x37c05880e48a87) (w 0xb8206fc1c313b6 0x11942ae41c385ce 0xdfc279455d8302 0x157609f855c8b43))))) (q (q (q (q (w 0x4e60a081391099 0x12d42ae846f13d9 0x171600886d71106 0x13d42c388450e91) (w 0x1b942e2874d0a9a 0x227c04880eb0d3a 0x3641e882d30022 0x21122e2c0df13b6)) (q (w 0x13d439e873b04a6 0x24407587f90a9a 0x8227ac43b01be 0x13d425a855d08de) (w 0x10ec36a869b0dc6 0x227c1e882d30b8a 0x28c03280671106 0x4405889891102))) (q (q (w 0x37c4ed80d90122 0x4407489da8023 0x8631884f08023 0x8d206cc5a70375) (w 0x25a43a744f183ee 0x234227ac47d08fe 0xc0617386410602 0x15763a3843b0e71)) (q (w 0x126a2e2c3070979 0x21c008464185ce 0x10fc3a0401193b6 0xbf41e746638e26) (w 0x444f842fd860a 0x276c06e89f68023 0x1a6e424801101be 0x275236ac1b109bd)))) (q (q (q (w 0x1b5e1e883cd05ca 0x37406d87138732 0x44424869b0cc6 0xf3a331c9db01be) (w 0xe942ae469b85ca 0x37c06e80db0a9e 0x15764ed80110cc6 0x37c06e80db0749)) (q (w 0x1fe44ed80110cc6 0x18c07440118aba 0x252c14240db8162 0x37e030824281bb) (w 0x10f43a343a5848e 0x1d0a2aec0110e56 0x10f43a64663827e 0x13fa392c55d0a9e))) (q (q (w 0x1c94397473b80c6 0x46008855d0a9e 0x1c2a2aec1350375 0x140c3fd470b85c6) (w 0x131419884c88e4b 0xac01c865c8e9f 0x1aa401386608057 0xb641a2402b8056)) (q (w 0x207e01c87b28ff3 0xf0a331c6630dc9 0x294071483580fe 0x1aa40498698908b) (w 0x24c34f48478de6 0x1312424c6fb0d6e 0x1fc463485d89a6 0x1d8c16c834690d3))))))) (q (q (q (q (q (q (w 0x1b5414348818e32 0x152a36ac74f098a 0x2cc145487f90fe 0x13f43fb87dc9107) (w 0x181e3038528911f 0x1272450c94905d1 0x11b424b494b88da 0x276e112828293ab)) (q (w 0x7224f5c06709fd 0x12724f6c16d02ce 0xa942ca49ef85a6 0x63426b84c4854b) (w 0x62c316828689af 0x276e10f89da93e3 0x1a8a4fac35f0e31 0x2bc37c4a038832))) (q (q (w 0x1cf41f58682940b 0x28260518614940f 0x1852505c39b05d5 0x20f44f04615815e) (w 0x20f60c880b30732 0xa1a469c8d30231 0x12407449e18166 0x283e501873e941b)) (q (w 0x141c368863b0ecd 0xc242fe4a1188ee 0x6444e24a13861a 0x28560c884c8938b) (w 0x11f4166847f11ed 0x23de439864c859b 0xa1250bca0f0e99 0x286605a841100d2)))) (q (q (q (w 0xb424f5c9eb131d 0x21721bbc37706f6 0x65c4f6437b831a 0x83c49f4a1b824e) (w 0x1eb42f58342927f 0x19ca50ec4450616 0x19ca50fc6a704a2 0xc2c2014a21821e)) (q (w 0x28961be82d09447 0x12e2513c0ad0819 0x40c3394a298302 0xbec3cf4a2b8d2a) (w 0x12bc24b4305860a 0x2276259889c945b 0xb42517c127031a 0x1422268c4d10952))) (q (q (w 0x9444604a318c72 0x1ed43294a33821e 0xf8433d47b588ca 0xc0c2594a358dfa) (w 0x1f561ed87d4946f 0x1f5434883dd0e95 0x1cb43dd87208fab 0xf7434547bb8faa)) (q (w 0x8c0e347d58e8a 0x1e43394a3982ee 0x5bc0b581ce9477 0xb2418f8780947b) (w 0x257e076895e863f 0x5c251fc0af01d1 0x444357417185b2 0x1b7a3e3c7c70cba))))) (q (q (q (q (w 0x26b43704a418072 0x176c0168568935b 0xfc61f884229487 0x20d2211c44711f9) (w 0x110c4c548358896 0x2416226890491fb 0x25f22e4c4470b91 0x11043d6497d8896)) (q (w 0x120624084d09317 0x1952111c8330445 0x2c447b44d1888a 0x20ce22489308cab) (w 0x18ea09cc11b0271 0x112c416463b88ee 0x23de2828a10905b 0xb02452c44b1149))) (q (q (w 0x10f448942c18876 0x110e221898c887b 0x27aa1f9c3f31251 0x11143154913841a) (w 0x24a608789468c57 0x136a1b6c04306d9 0x15dc01d49318352 0x147427e403b8ac2)) (q (w 0x8c42845778fee 0x251e209840c90a3 0xbe24c6c4650915 0x12444e349eb8632) (w 0x1c741af866e9423 0x123616c848c948b 0x291e0118135039d 0x292638e82d90ecd)))) (q (q (q (w 0x2642525c2210489 0x82c1244a4d8146 0xc7c1764a4f810a 0x12ca1b6c36d14a3) (w 0x1222529c4971292 0xf43e94a5589d2 0x13143a784de8fa7 0x29663ae813294af)) (q (w 0x12f2450c8a10939 0xd7c0b84a5b8616 0xeb61d683cc82e3 0x137252ec18d0391) (w 0x82444743318662 0x13b61c284ec94bf 0x4ca530c3e10ce5 0x7fc0994a6388fa))) (q (q (w 0x170e2c785c294cb 0x13ea195c32b0dc1 0x1cc2b446e1872e 0x299e056840e80e7) (w 0xa2c14382a314c9 0x29ae02f828a94d3 0xf341e882fb0f79 0x53c02f824885f7)) (q (w 0x29b61f088fc8f7b 0x29be52b81ad0989 0x912538c3070821 0x53c1214a738112) (w 0x251e1bf894694eb 0x298a53bc1f7046d 0xa124edc9db13da 0x23e42f349ed8542)))))) (q (q (q (q (q (w 0x1eb42f5834691f3 0x29ee2ab868c94f3 0x129a53ec65709fd 0x1d4340461d8c3a) (w 0x1a224d6c9ad00fe 0x3642a54a7f80ea 0x277e1cb89de81b3 0x2a0616c8039068d)) (q (w 0x27ea541c07f0471 0x2a160df81bb002a 0x179a403c07f100d 0x13fa543ca5f0a5e) (w 0x3dc3424a898a5e 0x94407b82b29517 0x13142708a6e951b 0x82c39d824489c3))) (q (q (w 0x1cee030873a951f 0x2a4634480f70d65 0x13fa460c2531181 0x1a44714a938412) (w 0x225e096889691c7 0x2a5604f802701a5 0x38a54bc261124d 0x165254cc0a513ce)) (q (w 0x6442628a570362 0x2a7603188b49537 0x26f21f3c3e711b5 0x80414248db8956) (w 0x2c0a24a9f8152 0x125c51e8a529543 0x2a964d686aa9547 0x5cc06fc0df13f9)))) (q (q (q (w 0x2a9e3f0814f14a6 0x3922e2c1770b89 0x225c0cb4aa9807a 0x2aae31184b8832f) (w 0x2ab6395854f0e5d 0x171614585c5081d 0x2abe0a7808512b1 0x156a558c2070515)) (q (w 0x52c5164ab38136 0x110407f890a945b 0x2ade01181ce956b 0x156a0e3c135038d) (w 0x5dc0e54ab980f6 0x264e20c89928397 0x158a285c3a30a15 0xa5c2b14abb8b2e))) (q (q (w 0x123c17884a6852f 0x60443f4abd8916 0x13bc28584f290ff 0x164431c84670a17) (w 0x13ba55fc5630ad6 0x184409284670a0e 0xcc01685669583 0x2b1600b84049587)) (q (w 0x131a563c46d1141 0x28920d6c1a5035a 0x7402a437986f2 0x1560a780de803b) (w 0x23d206fc46509e5 0x249426644c782e6 0x249619284cc91eb 0x119432786210979))))) (q (q (q (q (w 0x2b2630f8abc944b 0x88611082250485 0x269a121c0390b91 0x82c4aa4acb9586) (w 0x21ee185887a92ab 0x1a5a566c1490749 0x1e3c0fe4acf84a6 0x1e3e0ec886a83fb)) (q (w 0xa1414581a70551 0x2b4e2b389a695a3 0x6dc56ac1cf0db5 0x2b5e0e98023026a) (w 0xada0fec11f03f9 0x2b6e1278ad983ba 0x235e03f88d70bb9 0x19aa14ec5c30539))) (q (q (w 0x25445845c393ea 0x27d6257849a9163 0x62c0f0c1e10399 0x290652086a695bb) (w 0x267642d899d0cf1 0x28ee1dc89ad1475 0x1dc56fc03901a9 0x7940a481ce95c3)) (q (w 0x130e4b884c295c7 0x290a404c13f1011 0x6bc1d083210066 0xbcc2c484010806) (w 0x16742a588bb104a 0x6be04a84190c9e 0xf0a458c4191161 0x22ec3d885f707f6)))) (q (q (q (w 0x25439c43fb8f5a 0x269a521c69f12e3 0x156a572c25b0bb2 0xe92573c0370062) (w 0x153c34f4ae9829a 0x11ec23b852495d7 0x97c148812495db 0x91a577c5d904b6)) (q (w 0x6fc15b81350496 0x1a9c129890a95e3 0x1fc3714af38d76 0x7ac00e471f8e3e) (w 0x20941908402803b 0x7ae20b864f0b3a 0x2b4a57ac09f0db9 0x51a569c7550e06))) (q (q (w 0x16fa57bc9a30b2e 0x44432d4af983ee 0x4fc2464afb8212 0x94c1ed852a891b) (w 0x2bfe16c848e95fb 0x1a82580c0150acd 0x94c38d4acf959e 0xe142794b038dbe)) (q (w 0x42410b4b0583ee 0x1d5438187ec842f 0x2842b347ed8d96 0x2c261c185d2960f) (w 0x33c2b481eb0bb5 0x3360168033019a 0x4ca47dc18111f5 0x4fc4c641a5834a))))))))) (q (q (q (q (q (q (q (q (w 0x2c3604980d29617 0x2c3e37e81810ed5 0x2c4607980fd0cb5 0x2c4e37d81810ed1) (w 0x2c5637f85c90d79 0x41e58881070cb9 0x1a72588c0f31171 0x43c34640ef81de)) (q (w 0x288607f8a20962f 0xfee1ee807707f5 0x19c258cc0770d21 0x28ae51580f901e6) (w 0x1d8a58dc7570265 0xfac38d4b1d85b2 0x90c39c4b1f8cfe 0xfac37e42438df6))) (q (q (w 0x1a4c1f587789643 0x2c86590867a9647 0x1cba592ca4508b9 0x2c92593c69307ba) (w 0x1e2c22c4b259646 0xf743444b29889e 0x1a34081869e9657 0x2cb605282868207)) (q (w 0x1e22597c3190ded 0x211a598c8fd1002 0x2cce06a80d10072 0x1cfa58acb150e7d) (w 0xf3a59ac6ff013e 0x2cde17384f50f8a 0x2ce637f81810ed9 0xb9c27a87c51205)))) (q (q (q (w 0x121459b4903890a 0x2cee23f8494966f 0xf423fac7b70fe9 0x14624a1c3cd1286) (w 0x3621d6c875075a 0x6bc39c41398272 0x1c0c36587550d3e 0x1a341ee872a835f)) (q (w 0x1ca63ea87288a33 0x2a7a3eac1031175 0x8b451d4875853e 0x1fe622487f89477) (w 0x2c424c9c43b1325 0x1843c844418882 0x2a062248a808f23 0xf9a47cc1ff11f1))) (q (q (w 0x89452543e7887e 0x21a62258868887f 0x2b82525c20d14f9 0x112c40144498892) (w 0x200e23c88f48897 0x22c2425c11f1095 0x113440f443b8876 0x207e2228a78889b)) (q (w 0x288a458c46d09f5 0x111c54a4445888a 0x3ce079843a888f 0x1fe221dc35f0685) (w 0x110c38048f586be 0x1bd215cc2b90e0a 0x3b434f4701946a 0xb6439a40ed8d6e))))) (q (q (q (q (w 0x1be239ac3c511fa 0x1ed237ac6f507b6 0x1cbc3b687671492 0x3bc3574a238eee) (w 0x1cba077c1070cce 0x29e63a6810787b6 0x2442076c0ed0d19 0x240c59b491185a6)) (q (w 0x29f604982749207 0x1bfc3518b0d0d79 0x11d423c8a28952b 0x67410881590b56) (w 0x1e5c47d82770382 0x1fa4310856f0302 0x161604f85810b0a 0x1dc439583db0e8d))) (q (q (w 0x1bd637a86fc8b57 0x4ca54fc20714e5 0x82c5394ae18316 0x2c4603b868c961b) (w 0x19ea59ec089102d 0x23e42bb4b3f821e 0x8240a988a691f3 0x2d06227855882a7)) (q (w 0xd4a5a1c1131321 0x2bea5a2c04114a2 0x227a57dc0e7007a 0x9225a3c2070112) (w 0xf408c4b4980d2 0x2a661538a989697 0x104c3eb86450819 0xa34153868d1252)))) (q (q (q (w 0x1ada494cb41107e 0x2d405480af035e 0x6be58b86db1252 0xf4c1ed83cd1559) (w 0xa4456981389253 0x2c4c47d82770422 0x1d5438186cb0ed2 0x1bec04f854b0ae6)) (q (w 0x1a3413088388273 0x24a2569cb430cd6 0x1f5c4c988bb06fe 0x1bec0428ad30d3e) (w 0x1eb42ff87b70b8e 0xbbc52a49938e72 0x12843d485250432 0x10541bf80cd1252))) (q (q (w 0x12d41878423080a 0x2b0c0f581390c6e 0x27c0388033005a 0x1adc12188df0c7e) (w 0x1c0c36587391326 0x1edc31e86fb0eaa 0x185c3d685ff0ae2 0x2a5c34640cd8ca2)) (q (w 0x171c569869f0526 0x2c4c51241398f6e 0xb4c38c88af0ed2 0x2ab43b783c11502) (w 0xc1c1bf8399073a 0xd5c209840f081a 0x17dc2f587a91176 0x4e435b878b0f5a)))))) (q (q (q (q (q (w 0x33637d844f019a 0x4e605880a30fad 0x98427483c10105 0x1fd429282190912) (w 0xd9416184a105de 0x431b85ed0af2 0xcc0168ac30ab6 0x1ec406980270072)) (q (w 0x185c19381390d6e 0x22ec31e85710bee 0x1edc3d686510f52 0x24a404887030d96) (w 0x8b4066805f00ce 0x20e3b181af0db6 0x3fc34f8a4d0d6d 0x20e04180eb0212))) (q (q (w 0x19cc5908789140d 0xe3427f40cd80e2 0x8660c88ab0835f 0x1032121c0ff0d51) (w 0xa9c41f430f8862 0xf4c3d385aa86cb 0x170c3d687a90bd6 0x3a440d803d0e32)) (q (w 0x20e041844f010a 0x19c09c89291175 0x18ea041c08300be 0x2a5c4d287f50522) (w 0x4e63db85c704c2 0xd8c3258aef056d 0x1363db85c7009a 0x108e20a81390d19)))) (q (q (q (w 0x1df455a44a19176 0x13a635b883f051a 0x1c0c36584230e71 0x108e45d87a9064e) (w 0x8c23288cb01a5 0x1c6418c83530ed2 0x1dbc1e082d305b2 0xdfc1cc839d0e56)) (q (w 0x108c204840d060e 0x22ec3d4841306ae 0x18843d685f70ae2 0x113c3c5864f0c62) (w 0x20c35b84e90df6 0xf342d544238ec6 0x1f5c45d44e987a6 0x1282292c0a9016a))) (q (q (w 0x1c0c365873903d6 0x13a429286fb0122 0x108c227805f00ce 0x1458044a18ec6) (w 0x6640698579824a 0x19242b8825b04be 0x1eb43d88217156a 0x1284055869f0526)) (q (w 0x19c27485250df6 0x1c0c365844f00be 0x24404186b70eaa 0x20fa041cb170846) (w 0x20c3b84423851a 0x128636988388107 0x13a608f812109e5 0x1f416b85db0ad2))))) (q (q (q (q (w 0xb5e1c288fd0886 0x22ea292c54f0e7d 0x41e2278a17020e 0x13cc177850703f1) (w 0x11941c283c100a6 0x1db439787770ece 0xae45768415082e 0x1eb42fb88bb0f52)) (q (w 0x29e432886330f32 0x37e1c280de83f3 0xbbc3258ae50565 0x20fc1c283c1051a) (w 0x105c39787770da2 0x1ea415c8aed082a 0x1e643d685f71176 0x29e43db85c70ca2))) (q (q (w 0x2baa2f6c6db089e 0xd943dd88bb0832 0x17b62278b470bda 0x18de0718b4b01d1) (w 0x153c0fcc44f03f1 0x20c10c822d04d2 0x67415945ed8bda 0x1ddc38488f7056e)) (q (w 0x1fd43dc85c7082e 0xaca31fc7b71176 0x2a7c12586d30846 0x153c47c44238bda) (w 0x824145819108de 0x1a4c1fd86bc8bdb 0x2d1c2a78aad010a 0x20c21185ed02a6)))) (q (q (q (w 0x54c292808282a7 0x68c1fe864882a7 0x119451484bd1006 0x1b443b3825b04be) (w 0x2ce43bb863f0eda 0x105c32786210dfe 0x22c06643fb9176 0xff612f8ad8819b)) (q (w 0x2c5420a84170099 0x1bfc36887090cde 0x22ec3d485710ebe 0x239c360404d8f5a) (w 0x1a4a211c11d023e 0x1bfc36887090272 0x22ec20a84170ece 0x4e42a780828273))) (q (q (w 0x153c591413982a6 0x72209cc0830272 0x14920a9c1e70292 0xf0209cc0830272) (w 0x18842e245ed9492 0x193c10384650826 0x1d9c3bb876d1176 0xc642f645c58272)) (q (w 0x17dc206840f06fe 0x1cbc45d87ad0826 0x171609c85c50bdb 0x1b4e45d8413130d) (w 0x29e22e2c5c50272 0xf4c09c844f167a 0x1716041854f0b8a 0x2ab22f6c6d30bd9))))))) (q (q (q (q (q (q (w 0x1b4e1e983db167a 0x5f4159825f1005 0x12f425b850704d6 0xdfc183805309e6) (w 0x104c193840d081e 0x11942e386330c42 0x194432788bb0f52 0x1ddc37f876d0f6e)) (q (w 0x5f62f687670da2 0x5f22f6c06911e5 0x4e436981390b8a 0x10320bec0830a9e) (w 0x5f609c817d073a 0x104c09c86d31175 0xed43ee413982fa 0x5f610588cf09fe))) (q (q (w 0x22ea2e2c369069d 0x232e054877d941e 0x4e45a380a9020d 0x24a40668aac820f) (w 0x1cfa066c3db07d6 0x191406643fb87f6 0x1b6c3d6857107f6 0x7e439f40cd820e)) (q (w 0x232c09c410784d2 0x8b448c810683f3 0x19c0fc83d30272 0x2d1451141078272) (w 0x28c3d4804d06ae 0x92c12081350efa 0x17c03280cd0c7e 0x29ca026c139020e)))) (q (q (q (w 0x18fc02680cd8496 0x13609c80650e7e 0x41e02f80671251 0x1922026c139009a) (w 0x7e637f88311672 0x5dc0e680231529 0x20c4325864903a6 0x1b6c3d686ff0ae2)) (q (w 0x24405880ab03f2 0x13609c804d016a 0x13241e8834d0399 0x271402f806709c2) (w 0x232a0fccb470322 0x13422781f914f2 0x4e405a813908e2 0xb5c1c28ac483f3))) (q (q (w 0x105415c87670eee 0x28c35e80d30e7e 0x18cc50b832715da 0x18f42b885f70bfe) (w 0x1eb432888bb0f52 0x2ab4048844f0f6e 0x33431f42b98272 0x1cfc09c82b900ca)) (q (w 0x2a52066c139020e 0x77c38486bd1586 0x97c2c581250b52 0xacc0258199041e) (w 0x2914324864b0b7e 0x104c57687c11062 0x1bfc2e3863d0ae2 0x1edc3d688bb0f52))))) (q (q (q (q (w 0x19c05880ab0846 0x7e406686d30122 0x20c2a78139009a 0x1940338500809b) (w 0x24a43e187b8819b 0x19c27f850300be 0x136026813900ca 0x41e088810f0cb1)) (q (w 0x13451080eb1321 0x288407588a28273 0x119452d41df809a 0x17c0518afa83f3) (w 0x1044d742b981d6 0x4e415c8a2085af 0xd4a026c1df009a 0x153c3bc413986ea))) (q (q (w 0xae6026808303bf 0x39a1fdc08913bd 0xccc4574423822a 0x8243bf43338632) (w 0x16a607b867e8b17 0x3720d7c513035d 0x2244fb40dd840e 0x18fe59d87c48a27)) (q (w 0x21da369c08911dd 0x131c574477d8732 0x1dfe48c840c898f 0x19623e0ca3b1549) (w 0x7cc3ec4105820a 0x442ab87728f87 0x1dc2008c0110aa2 0x42c32d47c58aae)))) (q (q (q (w 0x15443b9465b8202 0x19c2465c5571147 0x42c3464105820a 0xe742bf48ef8cd6) (w 0x150e2a1877a91e7 0x4123bdc2570d19 0x443db41058cb6 0x1c74222873e8cb7)) (q (w 0x1d434947b78eda 0x23e6014866e91ef 0x1ab2121c2430e1d 0x3e4346491981fe) (w 0x1eba4c9c6b7130f 0x19c2222c4450022 0x43c34547af81ee 0x2a3403a8786935f))) (q (q (w 0x42c33347878022 0x702083c1070d0a 0x168e008813f0b46 0x2a2a48cc9190e61) (w 0x3dc32c49f781fe 0x288e1858768940f 0x15da514cb170e8d 0x167251dc13108fa)) (q (w 0x3c43d7459d8022 0x26be4d787448f5f 0x1aba524c0111651 0x28ae515869d01e2) (w 0x29565108a8b0d5d 0x1f52539c25b0ac5 0x267415b47d58022 0x444ce890a9503)))))) (q (q (q (q (q (w 0x19cc08086949217 0xe42d146958f5e 0xa141018ae08f5f 0x2241244203850e) (w 0x2a5610686469517 0xa2254bcb3f0df1 0x2a44c7428982ee 0x27d60a589f4954b)) (q (w 0x288e0088a23068d 0x440264ac585a6 0xacc1468594809b 0x2b6603a868c95a7) (w 0x2b861d583b51525 0x1bb2572c0fb1209 0x1ada574c763027e 0x1ebe3b186ed0f5e))) (q (q (w 0x1ffe00887ff15bd 0x2bae34f81090e8d 0x1aea1a4c3490d39 0x2a92577c74b01fe) (w 0x4445e4afb854e 0x440418746917b 0x181e00886069603 0x352068c01101a1)) (q (w 0x441e040d58022 0x1176008845c8783 0x34a22cc01108b1 0x4406b40d38022) (w 0x100e008840281af 0xffa200c0110801 0x4422d43ff8022 0x115e008845688b7)))) (q (q (q (w 0xf1a1e2c0110789 0x441e143c78022 0x101600884048787 0xd121a1c0110685) (w 0x441a043458022 0xd1e00883468683 0x231a3d9c0110f65 0x4445d48c78022)) (q (w 0x22e600888b89177 0x23a22e8c0110ba1 0x443dc48e98022 0x152e008854a8f73) (w 0x193a328c0110ca1 0x443d6464f8022 0x194e00886528f5b 0x239a49ec0111279))) (q (q (w 0x443d848e78022 0x24ee008893a8f63 0xb7a3d3c0110f4d 0x4444042df8022) (w 0x1ea600887a89103 0x14a3dac0110f69 0x4451940538022 0x257e008895e9467)) (q (w 0x23022dfc0110b7d 0x4443f48c18022 0x192e008864a90ff 0x362512c0111449) (w 0x4457940d98022 0x2026008880895e7 0x19220f5c01103d5 0x4410b46498022))))) (q (q (q (q (w 0x2be60088af8842f 0x10ea39ac0110e69 0x44592443b8022 0x1fd600887f49643) (w 0x1282592c0111665 0x4404144a18022 0x237e00888de8107 0xae256fc01115bd)) (q (w 0x17dc1e240118022 0x26b43e086a68573 0x259428881328f83 0x200640083c6935b) (w 0x3524e3c9c70391 0x24344bb4b298052 0xd121b5c7f106d6 0xfa42ed49119222))) (q (q (w 0x173422e4b3387ca 0xd6420b845a9673 0x2d0604980d29677 0x64005815b13f5) (w 0x35406981bf037a 0x85610a85890b4e 0xbaa4fdc39911a1 0x2ce441c4b458c8a)) (q (w 0x29408980e29673 0xadc10a82b49697 0x169c57842158b9e 0xa3c1584af18b9e) (w 0x5fc2b38125049a 0x6f409b813d02f2 0x2d362e785a7037e 0xf6c3d6860908ad)))) (q (q (q (w 0x2d462c4854a969f 0x173c2a54b5381ae 0x2d5e0c8887896ab 0x239a5acc1d30c95) (w 0x15b45414b5b8302 0x4544224b5d8b06 0x18be31784f2908b 0x1012535c20714d5)) (q (w 0x20ec1aa4b5f904a 0x2d4031864c9077 0x18be317860496c3 0x9125b1c1911369) (w 0x53c24e4b6584ca 0x28f42718a5296cf 0x11a452d4b69892e 0x131426986d488d3))) (q (q (w 0x1b561c288bc89a7 0x10125b5c5f70885 0x11943b54b6d870a 0x2dc6128868c96df) (w 0x11225b9c1f70df5 0x76c2b54b7581ee 0x254632d895096ef 0xf1a5bcc3850801)) (q (w 0x183c34e4b7b870a 0x18cc3284b7d8df2 0x1e1e07b878696ff 0xf0a5c0c19115a5) (w 0x7825c1c3e100ee 0x3dc45941e1831a 0x2e1e2fb87ac970b 0xd1a5c4c07f0f61)))))))) (q (q (q (q (q (q (q (w 0xefe2f580d7077e 0x152a010c0210c9d 0x1e140684b8b9212 0x1e563ca80d28f0b) (w 0x194a5c6c06712c5 0x5540e44b8f8c46 0xd4c18989cc82ab 0x15924e6c7c906a2)) (q (w 0x64426745658422 0x245e0b08916899f 0x1eb2117c22f1579 0xa7c0994abd8bd6) (w 0xc2c2024b918546 0x1b7c3758b93870a 0x2e4c35c4b958dc6 0x1ae635486ad0d6a))) (q (q (w 0x194a197c32f069d 0x2c4c0e04b938ade 0xf541ec85da972f 0x2e6e030899e9733) (w 0x1eb25cec3dd08b9 0x2e7e16c82b98572 0xc0ce821b1099 0x23c15b808d02be)) (q (w 0x17f41e0400381aa 0xd841b185ac811b 0xafc0a0848e811f 0x57e23287628283) (w 0x2c0210dc0f10c1d 0x1dcc0a7854d0aa2 0xc159436192b2 0x4c2bd85710b8e)))) (q (q (q (w 0x1ecc3d6865b0f62 0x1b2c38186b701ee 0x2141b040038eaa 0x1cac1f08002891f) (w 0x1c43b88a8b010a 0xd8411e823f0496 0x99458d423f8d1a 0xaca11fc23f04c6)) (q (w 0x24407b857b8f0a 0xa0c14586b7051a 0x8f41258071091e 0x1a3411f818b06c2) (w 0x8fe07b868c847b 0x53c031846f1169 0xa247c191118a 0x1a3439583e104c2))) (q (q (w 0x2143b88071153e 0x1dca001c361047a 0xe001823d8a9a 0x1ab21b0cb8f0979) (w 0x12f622183c50e3e 0x1a823c2c2530df9 0x27c37d484d81e2 0x21543a54b8f8e72)) (q (w 0xa344ee854b1212 0x2156030805f050a 0xa1442a87eb0691 0xd26030805f0df2) (w 0x239a3f5c8eb0a95 0x79c4e5485583ee 0x8d413582b291cf 0x1932475c15902ba))))) (q (q (q (q (w 0x1e02484c0b50cae 0xa9c5964ba18632 0x272c23889c4965b 0x2d5c0c881e50082) (w 0x213e153884e9747 0x24725d2c039068d 0x20044be491d860e 0xa34325480180fe)) (q (w 0x2ea60f18132974f 0x54e0ff81530392 0x1acc3a180f90d11 0x2046408874283ff) (w 0x17d445d89470785 0x2eae28c89478ca2 0x1d1a5bdc2d916f5 0x10642ce45198a32))) (q (q (w 0x170e2e18746975b 0x11625d7c1910989 0x2d0435e47ab8f56 0x17225d8c6ff0d46) (w 0x2d944d64bb396a2 0x120c03185ed0fba 0x8242f388b50fee 0x59c42181328907)) (q (w 0x1f760a788a08bcf 0xf745b2c0790789 0x1f9c02f80e6976b 0x5344ac4bb78086) (w 0xd5419683529773 0x2eee1bf83c0865b 0x1a425dec54f0e39 0x23843dd4bbf809a)))) (q (q (q (w 0x22325e0c55307a6 0x9241228a93029a 0x2236104805f00ce 0x1cec1258a210e49) (w 0x53c4058a01118a 0x1c964b0828d0412 0x1c94323846d0905 0x22a44b081a70412)) (q (w 0x1b4e17386d28907 0x153c44684830d21 0x154c5df8bc10aa6 0x179c12444838d0a) (w 0x140c392c73b151e 0x25840d3828d0ff6 0xfac130888d1152 0x1fee08782091476))) (q (q (w 0x22a40d382090e49 0x1fec3bc472592c2 0x1ea23fdc54f0aa6 0x1fec241410d821a) (w 0x19c39244838fc6 0x1343bc47259526 0x153c3f184830ff7 0x120e2ab8bbd0aa6)) (q (w 0x1e42158cb550561 0x1c62446ca6b034e 0xa345c54a3b8906 0x204e5318812951f) (w 0x82445481a70bce 0x2a1a112c22502ce 0x2a4e10484fd0a7e 0x1c94113852f04cd)))))) (q (q (q (q (q (w 0x924122816708fa 0x3344b04b558412 0x8241228b551526 0x13c57080c49527) (w 0x352027c0510f92 0x14742aa86b713ee 0x15c402788ed0596 0x8c02281c10b4a)) (q (w 0x1b6c0ca84c10f96 0x23142478135029a 0x164042808900e2 0x22345318a6b02ee) (w 0x17c104853f15a2 0x2a7423e87250456 0x112027ca930f22 0x13043e588ed06e6))) (q (q (w 0xb2c001819508da 0x13c297851d0ab2 0x214446822b0a7e 0x11f4044872514d6) (w 0x28ec5498791153a 0x8944b0404f8906 0x14610482450492 0x16649882a509b5)) (q (w 0x1172062c3db08b1 0x944345419587b6 0x89640981328413 0x2d0a23ec18f10b9) (w 0x32c59244838146 0x136e08e858c891f 0x1362297c477122d 0x10c1b6405980b2)))) (q (q (q (w 0x12f61dc84bc86db 0x13215ec2bd1611 0x2245a2404d8a3e 0x134e0c884d289b3) (w 0x13722c6c5dd1559 0x218435341b18362 0x1c960ea852e8b4b 0x2ada3e5cad71505)) (q (w 0xcd41a8481383a6 0x23e435e43358f02 0x217659387a88f03 0x1812430c1d90ccd) (w 0x29143d4488d8cb6 0xee4593845c91db 0x245e1288b8a91f3 0xbfe20082ff01a5))) (q (q (w 0x100634980750de1 0x1de434985c10de1 0x95c3dc45c18e9a 0x26f40b789ca9263) (w 0x1c3404f86f29477 0x83428046a98d52 0x2d440694a6b8736 0x2a7603a87b09527)) (q (w 0x3f607e835f0b39 0x1b7255bc20f03f9 0x94c3b847858f0a 0xec428e4ad78dda) (w 0x1adc01c871895c3 0x20c641886fe9613 0x2ea2592c63b0a5d 0xb641e04b4383ce))))) (q (q (q (q (w 0x2d5601185a2968b 0x1dda5d4c0790d11 0x1c6213cc27903ee 0x2c5c22c4777963a) (w 0xf0c5d486e8963b 0x8c1a34ba9968a 0x1dfe1cb877e977f 0x192a45cc07f1171)) (q (w 0x66426d4bc19112 0x136e13a82730032 0x2f0e33982610d75 0x295205cc2f30171) (w 0x155c35b4bc58aa2 0x1daa5e4ca55178f 0xd0a375c6eb10d6 0xa4c34c486b8616))) (q (q (w 0xefe2b883be9797 0x1b8a5e6c1810c91 0x2dd43464af595ea 0x1eb41df8b5e96eb) (w 0xefe01c830b0c9e 0x1a42530ca610d75 0x4443364b5f8202 0x9843384bcf8e96)) (q (w 0x5fc01885a297a3 0xc8419484b697a7 0x12de10587bc8653 0x26aa3dec46d0199) (w 0x216c49349ab871a 0x4243424bd58d22 0x40434e46718ce2 0x1ea234ec671021e)))) (q (q (q (w 0x17ac1a34bd787b6 0x2f6e2cf818897b3 0x267a5eecb87078d 0x4d43f54bdf841a) (w 0x19ac07d86b68fd7 0x1254299863e97c3 0x26cc18282d08c7f 0x26ce2ab8a54860b)) (q (w 0x432439c0a310e5 0x27c202410d86be 0x2dfc2794be3870a 0x764013821496ff) (w 0x1d642768722842b 0x13b623d84750e66 0x1ada391cb6d0e7d 0x29923acc66b004e))) (q (q (w 0x11fc123824902e6 0x1a4407b86ba94cb 0x2f9e07b86b697cb 0xc5437b4be98d1a) (w 0x85610a854a8def 0x22ca5f5c5f70785 0x22ce34986bd166a 0x22d4033806300a1)) (q (w 0x2ac605a8ab0916b 0x23825dccbb908e1 0x26c229bcb0d0a6e 0x41a4f1c99f13c6) (w 0x8c400496b92d6 0x138c24b480185a6 0x103429e8222961b 0x3341ce839109f6))))))) (q (q (q (q (q (q (w 0x125c0b98a528447 0xadc3e5897c82e7 0x13ee2e785890b76 0x14f634f854f0d45) (w 0x22c23e5c03f0601 0xcb41684bed8a5a 0x2fc603a869097df 0x13d617384f517dd)) (q (w 0x21b2595cb2b0e85 0x11143874bef8046 0x154c3b744458e8a 0xe9c17a8b2497e7) (w 0x1ee43fa821d033a 0x11741938b8b12a2 0x1c14366888d08b2 0x1a3c1f58261021e))) (q (q (w 0x1a3c5f987748d1f 0x10541ae85da8d1f 0x2cec59988bb0f52 0x2542366c7ad0c12) (w 0x2ce212ec1d704ba 0xfae087826107d6 0x1dbc34785570e91 0xbdc291861c8d1f)) (q (w 0x9444a842f782c6 0x187612b82388a47 0x34a382c3e116c9 0x192c2c481d317de) (w 0xfe41a047498a96 0x1dbe10f880a87f3 0x2e2a084c1091759 0xbd4297477584a6)))) (q (q (q (w 0x2c960a7804c911b 0x28460e78a1106a5 0x126a1b7c2e306dd 0x7220b2c16f02ca) (w 0x22de54d8191116e 0x1742599c1ab13b5 0x2ce63d88b8b04da 0xa0a59dc0431141)) (q (w 0x53c0e48a751666 0x13342ad86249667 0x36400b80090342 0xc942a585a70382) (w 0x2ca20d0c46506c2 0x1a3a312c0291222 0x284c1a049119296 0x2e7c1e383d908aa))) (q (q (w 0x1eb42fb85eb05b2 0x192415780d89297 0xdc16d834496cb 0xf5422883ff0576) (w 0x16b2228c3d908aa 0x2d125d6c415082e 0xdc4a54bef88a2 0x2fbc22a83bd0ff2)) (q (w 0x1eb42f585f70bfe 0xef61fc8456806f 0xd1c18581411425 0xd642d6859115ce) (w 0x182430c83bd06ba 0xe041c287ad0ca6 0x28c554414185b2 0x1a145108671077b))))) (q (q (q (q (w 0x5021fcc0eb020e 0xfe433b87ad0bd6 0x1a14343867d0cea 0x252e50486808283) (w 0x3ac51086710282 0xdc4a541418d0a 0x19d40a083f90cee 0x1a1451086710d0e)) (q (w 0x2824338403781d6 0x50607586851442 0x2845a682af0c91 0x115a018c03102fe) (w 0x209a1fcc41706b2 0x2cfc0528a95041a 0x19f433a81b30062 0x19da018ca210d0e))) (q (q (w 0xfe42fe8031077a 0x19d416a82db0776 0xdfc51080eb0d0e 0x100a018c3850d1e) (w 0xd041a384530026 0x20cc04642db861a 0xd041ae835908aa 0x22c429d8692811b)) (q (w 0xc1c185868b1266 0x17fc01882db011a 0x1eb430285eb0bee 0x19d433c854b0cb6) (w 0x41c34286710d0e 0x1a3c01b868906fe 0xc60a08681070a 0x17dc2ff84510785)))) (q (q (q (w 0x1a0403887ad0bd6 0x1a1c33a8a0901c6 0x28840758aa90cee 0x29340188a210146) (w 0x41c3428a210ce2 0x28c4b3403181d6 0x288433880310cfe 0x1a4a018c1070d0a)) (q (w 0x29c0718063061e 0x19c407580310d06 0x1a3a018c6851442 0xc143bf403793f2) (w 0x1a3403c86ec811b 0x1a0c1f0873c8283 0xb6e1e283c7070a 0x1a3a186c07514f5))) (q (q (w 0x12c427243bb8a02 0x1146286868e877b 0x1dac3da80671241 0x1a544a844538322) (w 0x74c54f80a90496 0x256c09a8453039a 0x2bc19d804f0d1e 0x1d22229c9890eca)) (q (w 0x115635d8595051a 0x20ec18f845305d9 0x15c40698023136a 0x17c04884550f5a) (w 0x121405786bb016a 0x2a405786bb109a 0xc7e5c486ee85db 0x1d944c4880b0e5a)))))) (q (q (q (q (q (w 0x2a435d884d05da 0x24402f8065015e 0x10c06a86ba85db 0x1ecc35d44538046) (w 0x73222ac0230086 0xa1c146845516b2 0x2e9c2ca445585da 0x1aec0e480fb03a6)) (q (w 0x21e4020866d0086 0x3d607a869088af 0x8ec2dc857108a6 0x1aec14581ef17e2) (w 0x4d4020866d0086 0x524377887905da 0x1fc396414988ae 0x55442688d108aa))) (q (q (w 0x206c0d582a30d76 0x1840348a590dde 0x165414589a9040e 0x192a0a4c14905da) (w 0x287439e41ab81f6 0x2d7c48542ed8ed6 0x81c3bc82a70d42 0x114e1458595051a)) (q (w 0x114a22ac03d01d1 0x213406944578322 0x8c05487ad0ae2 0x115c05786bb0122) (w 0x114c0e2895888af 0x1d92229c0af010a 0x296c232877111b6 0x804099864d0e7a)))) (q (q (q (w 0x194c311828500d2 0x1d744c7868f08d6 0x62c0bb871b0ed6 0x155c5ea874a8963) (w 0xa343b8865b0b8e 0x115c02180af0962 0x220a229c4530dde 0x1d2a258c64d00d2)) (q (w 0xd7c280c7710aae 0x8c22984b105da 0x115c021871b015e 0x1bba229c03d0cda) (w 0xacc4be824b0482 0x7142e3857117ca 0xa2c32d87ad051a 0xe64034872d050a))) (q (q (w 0x8c05a864d16c2 0x90622b84530d76 0x3d633680f50d75 0x2f92258c94f0d1d) (w 0xe8445d450d88a6 0x156c5d685ad0c56 0xd1c069800d013a 0xd741ac85e90ae2)) (q (w 0xbb432987ad0f66 0x1b3c3ad87070046 0x1cf418584530d76 0x1c6c22b876b0482) (w 0x282c34742418a1a 0x906120850085db 0x263c1d0c53f1299 0x83406684fd0fee))))) (q (q (q (q (w 0x256c5f886ee8a03 0x114c35d8b190e5a 0x14361208149038a 0x143435d80f50f65) (w 0x8c22982410082 0x1efc076864a81eb 0xe4549450d8df6 0xc229fc71d0a77)) (q (w 0x281c32e45fd80f2 0x42c07d86728c57 0x24541a140fb8c56 0x197614f8a628c57) (w 0x145e49785171161 0x5740fb824d09b5 0x19c60f18a5c89b7 0x1a3a33ac81d0d1d))) (q (q (w 0x8143474397872e 0x1446288868e840b 0x1a3a28ac5150d1d 0x13fc34744fd89fa) (w 0x11b6236868e89ff 0x1a3a28dc4e70a35 0x139c235420d841a 0x13e627c868e88d7)) (q (w 0x1a3a1c6c38d0d1d 0xe743474395872a 0xe6e1cd868e873b 0x1a3a105c20b0d1d) (w 0x139c23846778fa2 0xe461c8868e88e3 0x1a3a33cc8a70d1d 0x24d4347467d925e)))) (q (q (q (w 0x1a1e496868e8d03 0x1a3a348c79f0d1d 0x1fdc3474707919e 0x1d26499868e8e5b) (w 0x1a3a3aec9650d1d 0x2604347477f91c2 0x15162a2868e8f3f 0x1a3a3e8c9410d1d)) (q (w 0x272434747f7921e 0x20ce273895c903b 0x1a3a426c98f0d1d 0x223c34748a79226) (w 0x233e52f868e911f 0x1a3a2bbc5770d1d 0x231434746e18dc2 0x238649c868e918b))) (q (q (w 0x1a3a487c9630d1d 0x277c34748ad915a 0x2456543868e9227 0x1a3a490ca4b0d1d) (w 0x2684347473b8e76 0xeb627383ac925b 0x1a3a458c8b10d1d 0x2554347417d82fa)) (q (w 0x6be0d7868e925f 0x1a3a1fdc3fb0d1d 0x2a9434740cd819a 0x80e101868e9267) (w 0x1a3a2a1c5430d1d 0x23cc3474935952a 0x22a6454868e91e7 0x1a3a49cca890d1d)))))))))) (q (q (q (q (q (q (w 0x2e343474941935a 0x25362738ba29297 0x1a3a413c8270d1d 0x2584347494f93aa) (w 0x1ae627386b892ab 0x1a3a027c04f0d1d 0x1443474225844a 0x1b4e369868e80a3)) (q (w 0x1a3a287c50f0d1d 0x2bec347458b8b16 0x9e6273827892bb 0x1a3a4b0ca6b0d1d) (w 0xc1434747bd8f7a 0x13b627384ec860b 0x1a3a4b1c4e71771 0x26ac347496597be))) (q (q (w 0x12de25b868e9303 0x1a3a29bc5370d1d 0x88c34748b5916a 0x263e5f6868e8447) (w 0x22da4d0ca4f0d1d 0x2b1c34744e789ce 0x236046868e916f 0x1a3a280c5010d1d)) (q (w 0x1efc37d45178a2e 0x196c2e38a808d1f 0x26ae591874c8f7f 0x139a4d6c3970c99) (w 0x115c2a983d10a9a 0x2e2c15a825303a6 0x196c2e380af01d2 0xa34043861501d6)))) (q (q (q (w 0x2bc14580690b2a 0x8261048b8a88af 0x3ac2ca828d08ae 0x236c56244578c2a) (w 0x1c5c01182eb07a2 0x3a440d87ad0bd6 0x1cdc23580af010e 0x62c1008133107a)) (q (w 0x139e22b81910ea6 0x1ac11480bd11a5 0x185427382850e6f 0x21c074818b007a) (w 0x822273c457015e 0x139c0348285051a 0x185407584570322 0x62c39b4209815e))) (q (q (w 0x12c4106884d0736 0x3a401e86150412 0x1ba104c0af010e 0x1ac1d980bd0452) (w 0x21ac39c40bd879a 0x14e21d9c5c30e32 0x1d1c41987a907a6 0x154c2a685550b86)) (q (w 0x2e2c12582530482 0xe3c0348285051a 0x2f4142438f8736 0x1ea43a08b90817b) (w 0x3ac2a985c30232 0x171c569445787a6 0x114c3ec82530b66 0x4d40e2859508ae))))) (q (q (q (q (w 0x8342358497137a 0xf3422f80bd03de 0x3ac40d838f05d6 0x82425a803d0c2a) (w 0x2f6057808701d2 0x15543d685eb0765 0xa343ba82410aa6 0x206c1cc8069050a)) (q (w 0xf4011861501d6 0x906057808701d2 0x14cc22982530fe9 0x127c07483cd07a6) (w 0x82405e8241015e 0x2a3c14040bd810e 0x81c4ac824b038a 0x3a4075899b153e))) (q (q (w 0x2bc05e80870c2a 0x8260588712817b 0x1742120c1010a79 0x1194555428183ee) (w 0xf6c39e438f8ca6 0x1b406443b38e62 0x1c4405871e80db 0x115e011884088a7)) (q (w 0x1a3437682510501 0x139e0fb8b5a88bf 0x23f2299c17706c1 0x5c5b64713970e) (w 0x156c04e80d30e6f 0x1ea445d82ef175a 0x17fc2b8871300fa 0x7bc27f47418f5a)))) (q (q (q (w 0x20f618b8a668ea7 0xd44508833109c9 0x1a82198c04106ea 0x43c018484196be) (w 0x187c117850a90d7 0x93c2c7856b0c6a 0x62c0aa422f849a 0x161c5be4155824e)) (q (w 0x94c3cd85268b1f 0x3c404a853a8a4f 0x8dc550823481e3 0x33403089128c6b) (w 0x140c3a94037806e 0x1e6e1c282de8ea7 0x8d2469ca3d0265 0x21541568177139e))) (q (q (w 0x1fa4328856d10ca 0x22ea4acc1f70c9e 0x1c4c39f49c98a32 0x1f3423549cf80f2) (w 0x277e1488abe93ab 0x1d1a4fcc07115e1 0x1742503ca171392 0xe1421e4a0b8282)) (q (w 0x284e59d8aa29423 0x267c59680610c6d 0x2bc509846b0322 0x1b642a685510a9e) (w 0x2bc4d48b1a8c6f 0x27a41508b1a943b 0x52c0578a1d038a 0xa8636c854f0c6e)))))) (q (q (q (q (q (w 0x2bc2ca81c513d1 0x1b6612982b28c6f 0x73c24b84e30ee5 0x2322271c46b0086) (w 0x171c16d82b3051a 0x8e42dc85b30bee 0x80403880eb133a 0x2bc52c80e901ca)) (q (w 0xae250ec0430dde 0x210c115853907a6 0xa7c58d422b95a2 0x52c2a986370456) (w 0x3a40388061015e 0x12441698043015e 0x52c09a82d3143a 0x21741a4422b89c6))) (q (q (w 0x21dc21080e901d6 0x20ec0578bb701b6 0x11fc181835705a2 0x8ac24a89c1065a) (w 0x8ae021826908d6 0x298c196c0af1351 0x6444368b5709c2 0x73a115c0430456)) (q (w 0x1086235804316d2 0xa342d985c70db1 0x4d44cd89e90472 0x3ac28f899d0842) (w 0x3a45cd8071176e 0x2ab41158043015e 0x11ac450422b955e 0x14e223fc1910843)))) (q (q (q (w 0xba42ac82cb0a36 0x5bc0b281151156 0x1845318b4301c6 0x276c4cf89a913c6) (w 0xb34450846b015e 0x11fc15081c90456 0x4ca0b2c2a10456 0x714166816f865a)) (q (w 0xa8411581650296 0x394075890a82cb 0xcb614681cd04fa 0xcb40e9899d0561) (w 0x18dc3e6432d851a 0x12464f782b888ff 0x7bc46489ef05b5 0x2674248832b0ba2))) (q (q (w 0x11ac55686510bea 0xc2c39e42db88fe 0x1bac46087230e3a 0x24405980eb172a) (w 0x193c41280e901ce 0xb6a195c54b0b9e 0x11fc556832b00e2 0xcb431b81cf03a6)) (q (w 0xb6e15081650456 0xcae235822b1141 0x18dc2aa829f140d 0x394326855301d6) (w 0xcac51f80af00c6 0xb342358a2d0266 0x2d5c0b7432b8456 0xb6c166832b0322))))) (q (q (q (q (w 0x5be0b282a10456 0x5bc0a789d50fb9 0x1b6c150822b02ca 0x8ae03888e482df) (w 0x1d82150c427144d 0x153c098812f0256 0x15543b8412b8eae 0x1de2098c261025f)) (q (w 0x31c07742cd94f2 0x153c35e40c781d6 0xb6e011883a81df 0x14aa195c5531339) (w 0x273c378432d859a 0xc5c204447f8d26 0xb4609582d08923 0xd9a216c12b0859))) (q (q (w 0x4ac1f643678256 0xe2e095838a87db 0x4ca24ac12b0cf9 0x4ac48641338256) (w 0x138e095895689c3 0xbe2180c12b0601 0x4ac4e942f98256 0x18de09586d68a37)) (q (w 0xdda33ec12b0fe5 0x4ac3f743778256 0xda609583688daf 0xbea375c12b14d1) (w 0x4ac48942fb8256 0x130e09584c28e47 0x17123abc12b12e9 0x4ac1fd45c58256)))) (q (q (q (w 0xcce095833287f7 0x150a101c12b0405 0x4ac44c45438256 0x10ce09584328fbb) (w 0xdaa1bcc12b06f1 0x4ac4a0436b8256 0x1fce0958b908fdf 0x1f220d2c12b0349)) (q (w 0x4ac0a947c98256 0x179e09585e682a7 0x2d0a19ac12b0669 0x4ac4e6485d8256) (w 0x226609589ea90db 0x1f2a182c12b0609 0x4ac04647cb8256 0x145e0958516811b))) (q (q (w 0xda104c12b0411 0x4ac1f840378256 0x4ae09588d287e3 0x21fc2ad8295052d) (w 0x4f427381f7012e 0x1e430e4097826e 0xa5e1ce864c852b 0xd1230ec50309fd)) (q (w 0x126c35943458c56 0x4d41698487093e 0x95c14a87050fea 0x17dc2a585bb0ce6) (w 0x147c3558a610f5a 0x18ae2a78708890f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(1,131953946189999),(8,136354878382177),(14,72845455256526777952116878),(16,63779392602162),(21,927828394320977935),(24,15032655896),(27,124259512541298),(29,193138595101796550231355113478),(38,126456119107681),(39,102816619053134),(40,842273745968218226),(41,63779392733266),(42,127005942538415),(44,1080994218401956027),(54,8117414168678488031372),(57,123615100178952994213257226),(65,1117024664419754081),(70,71032915289033846801662066),(71,117269494288329120636485649),(75,19109822904843713711790809726998298653),(92,25942769225122153660669548427196984680334556897306),(93,16174727222),(94,118210050777247),(98,12987052816778924843040),(99,554663636046912403246366720033),(102,15167873138),(104,1288047087694594070),(105,1288047087694594062),(106,1288047087694561294),(107,1288046537603203086),(108,26391433527334),(109,120410684514446),(110,9335106446426457358490),(111,111829881547431942942285874),(118,131951999811617),(119,16174530590),(120,409870999954382877),(121,3579078226246335963158),(122,1116995523670302840),(125,10604380193),(126,436899746691670033),(129,131951865110561),(130,10470162465),(131,15033565217),(132,53332421509149),(134,436897547668365329),(146,14905419600110310195234),(149,1049437680969285774),(151,16107970680),(152,131956495294489),(153,12081004712),(156,1085481322938507406),(160,131953609859095),(162,10847144907794660253702),(163,10847144912192706764806),(164,9150517408498885935224),(169,72844680538322124993282214),(170,8486344547104082747565),(175,1080990362124509283),(178,4685766513304089212805740812460078),(183,69823362131476081516896302),(184,255044967790932804960025493521),(185,9150666051479267647654),(186,7416487435123968778406),(190,76171477216193176596111474),(195,10994736874783114616842),(196,10994736881380184383498),(202,12987052816778589241376),(203,1117021362932097195),(207,15100985398),(208,19109863487005264571729814155086315554),(210,98967926169768),(213,32988570312721),(214,129206173704365),(215,1139528917520367730),(216,1135037413930401981),(225,8523413693780991590574),(227,792729753094307879),(229,792729752825872427),(239,16644972664),(240,1058442131310518414),(245,436899196801646618),(252,109412029908202684592807978),(253,1378164161762459699),(254,34456821090472030252384262),(255,1035951070201561121),(257,6936818041063652671602),(258,12148170866),(260,1040451924875534486),(261,12282388594),(262,12550824050),(266,30225580672271335360290833),(267,53330273763357),(268,1058448729051619482),(269,1441184320109928477),(272,103916131229862),(273,136354610241650),(274,810745801005662322),(277,87421509443607),(279,503677388429974210691872597977407865323554),(286,2040048),(287,16106397727),(288,10469253145),(289,1008919576832491553),(302,25841274978329),(316,94909974516707936260407322),(320,517946396499173398),(324,846779546229489707),(330,11437526309087280939033),(331,1053962723153625202),(334,247606446115881701997610811420),(336,1013430326775996573),(338,139100771688618),(344,4026990640),(348,48384350666774),(349,247615514018881117783834509318),(350,2332724718724998253256490438705158),(351,194621209395299),(352,1282437145588709876344517400990511179273355296),(355,14499591248083033849922),(358,1135043460573347929),(360,14228750536),(363,1085481321395208337),(365,1053962173465280527),(366,12027664488512367419398),(367,846849518089030855946956030024),(368,1040455772025569454),(373,1035946125889749142),(374,1035946125620854898),(379,31737992514565309171515449),(380,986402131404865678),(381,995413729243398294),(382,128107534688406),(383,27808651527870649867649038),(384,1040449725315334286),(386,1058472920589369458),(390,123698749366295),(391,1139531116342124698),(392,12175328519691929477130),(398,1053963273782280396),(399,74960115971429625296576538),(404,1630361895557537869),(405,16174727225),(406,931007081019835672894481694776),(407,995409880751382726),(408,5111763977948954719381432126767249),(409,8670956116774760267930),(410,1067469673812541582),(411,9298240006267967611082),(416,1504246261309063238),(417,1504246261309063182),(418,6774572423133787505701355407032334),(419,1504245711217672206),(420,123155436535866),(432,58830449360938),(434,1139513522344140954),(435,123709286916303),(436,132505379938511),(437,9187518998432672465041),(438,70730646931632093517963423),(439,1085494517682487497),(443,123709286916241),(444,132505379938449),(445,1085496717980590253),(451,1522266157846528083),(452,1522279351986061395),(453,7933050324479871901896),(454,118211795902578),(455,517973337956999210),(456,1017933926604423282),(458,14295916658),(459,120410953375858),(461,14430134386),(462,14698569842),(464,136355885252797),(466,12349530278),(470,9150688560678224183411),(473,9150593986729276547159),(477,124258908258418),(478,8892393607402762928297),(479,32342123373969347006685210),(480,1540279456911474758),(481,1540279456911474710),(482,1540279456911376406),(483,1540278906820018198),(499,12987052816778052313120),(501,4464548958985185861649),(502,123709622509772),(504,1013431426891849943),(505,136903627759817),(508,12986944727089064566861),(509,986406528176308338),(510,1441218403963764753),(511,1558296054712647754),(512,138550679166999),(513,1558296054712582170),(514,1558295504352788506),(516,14765744330),(527,247616118703174372530829410332),(528,8634116675671562698867),(529,1013397337870090382),(534,139103053766856),(537,123709890822301),(538,200118431785004),(541,12322861933837510909966),(542,12618009843415447429145),(543,103916131229846),(544,10551974491763392094230),(545,12618090910408166268998),(546,70730425516595134570651674),(547,86441553675605619815735313),(548,86441406191725022686732313),(549,26599578080272879938953242),(550,355810211233259542),(552,1139547609016713330),(553,571994192503022884788084400151),(554,788217356300238993),(555,113812741693455),(556,1585320401323098144),(557,1585320401323032608),(558,1585320401054597152),(559,1080963973845049366),(563,194620672491619),(564,896375582583990803756034416682),(565,15705333875),(566,129208120270962),(567,15705358563),(568,15436898419),(569,136355885326525),(574,1085496717980688557),(575,9298140897931657150551),(576,8892398125847945208020),(577,100615985537169),(579,963857189796503582),(582,108202698242195238399959087),(583,708163969013839053447290413078),(584,129207382008013),(586,76171477279255118197964914),(592,30789479956497),(594,1621353597059530792),(595,1621361843598065704),(598,1121523315976560841),(600,102815746965618),(601,1117024664621220008),(603,1040432130981847154),(606,846816880043695580120248672326),(609,8707921672962383143112),(611,127008761110697),(614,200118431744044),(615,9335137998015013806255),(616,4243215057748501389391),(617,76170997623352613364146330),(618,1139539913509396685),(619,1139539913509036205),(620,1035946125621125294),(621,52174531574135881641439197620817240110),(622,1135037413930401964),(623,1135039063399170220),(624,136903762043084),(625,121510733349021),(627,4243233054552609906714),(628,203417369329699),(630,1666451723256750181),(632,11437499272096421175334),(634,69823399137573463825432678),(635,932341891634348191),(636,124808731189362),(637,15975272211790069760031),(638,134155586650226),(639,134154512908402),(640,136354609979506),(644,1675403390463148084),(645,112443752355270242096021554),(646,1080966175754780720),(647,1121520566325100658),(648,136905640812658),(649,1035948325248549047),(650,139104664068210),(651,76171477279255118063509618),(652,131956429471833),(653,1139531116342476954),(654,1135043461982617780),(657,30239791251481),(658,16175022170),(659,4464634540573118095392),(663,31738066224962816346259490),(665,94015425626186),(667,136903627563122),(669,355810211233259546),(670,1277980),(671,9298086780513523327002),(673,69823546729544850863652978),(674,76472712497364612953620594),(677,432),(685,1751936541212622854),(686,1360178899908419626),(687,1769950939722104838),(688,1787965338231586822),(689,14315123789751604543522),(690,282280554353321082217820389410),(691,1823994135250550790),(692,1842008533760032774),(693,15089887040847405711394),(694,3449143),(695,3481903),(696,3514655),(697,3547451),(698,8892339564757392293904),(699,9298276030114096889970),(700,2028404384168011874736454016098319),(701,2213861508018545573910),(702,3514653),(703,120960977617055),(706,5821333838919109726230351664373774),(707,1117015865104793657),(708,3547423),(709,8523287577596651708530),(710,10552501410720838311962),(711,792356586808438597562869219360),(712,3187043),(713,3187015),(714,12617998506),(715,3186983),(718,53332488618016),(720,1666447868322136114),(721,463901001343385614),(722,819742001720664094),(723,3547439),(724,113254932422687),(725,1117024664017354841),(726,14315123807345938333762),(728,1950089428668301334),(729,3383607),(731,3383643),(733,3547447),(734,3383611),(735,32989308665882),(736,13873086586890155901044),(737,1080987069696835665),(738,1085484072322023622),(740,10551947470165694996494),(741,1630427866859126826),(742,2892097),(743,3547457),(744,30790016974870),(745,247613398103517356855681695750),(746,916177787583101432530488442964),(747,3318091),(748,14942313105852063088706),(749,15052993570294320398402),(750,10551929453568162258970),(752,118761685950623),(754,3579064710499651502097),(755,842274846687944858),(756,3481935),(757,3514703),(758,14161477815),(761,3383639),(762,3449175),(763,3514711),(765,29319845736440270149648410),(766,1008854148978057239),(767,3514715),(768,1085496717980950733),(769,3579060201952221806617),(771,36574286124867380446691360),(772,3514721),(773,396364600662482975),(775,1441184320109936669),(778,118210050654367),(779,3449191),(780,3481959),(781,1765468785135386664),(782,115460667252850),(784,3416427),(785,3481963),(786,6775032974612055878588697816588305),(789,1974339),(790,103915594293390),(791,1589833896957722674),(792,3416435),(793,3449203),(794,767611684168065468537604784168),(795,8523382168583801094294),(797,2454431560583041301546289728946210),(799,1080990919330308294),(800,1044962121573064870),(802,126457998663854),(803,1053945129088696474),(804,32989308600346),(805,4026925088),(806,1053962723422486682),(807,416),(808,420),(809,424),(810,1053962723153674399),(811,128657021952174),(813,413),(814,8375673092609590755485),(817,8486511180284925698087),(818,3039543),(824,1085496714558021798),(826,1062978720179241074),(827,103366643671154),(828,842273746773524594),(830,76473081472792229632860314),(832,1139534964968824946),(835,8892389116448459006066),(839,131953878859837),(840,1058473471284658290),(842,10604478497),(845,1040450275608436886),(846,15033663521),(852,8043708259925788049435),(860,7018293144695921463842028973703194),(870,1010189298781438891347935494169),(873,1040449725315604594),(874,517964540790104090),(875,1013431426891784399),(876,1441218405239021600),(877,1425454),(880,1099002568590942322),(885,6899906535768945041562),(890,9150593984536695742522),(891,8670987641972487307438),(896,1117010367815032890),(898,12618117929805699014681),(899,101167351980146),(901,1040450824827379878),(905,517963990832963606),(911,8043744286519219970071),(913,986406526230118514),(914,31738066224962816346284066),(916,1053965472469172313),(918,124259109585010),(922,846820508149126327687409426454),(923,104576326557677773400432651),(925,16375799922),(928,156546506101198067882503672122308911431711),(932,1062978720179503218),(935,129207784546474),(937,115456573587507),(939,986399382491603098),(940,1080950781651574799),(942,16376414322),(944,138550546104488),(951,8523229028602338467990),(954,66524480462880),(955,1080990368231252039),(957,131949515972663),(958,120960977658043),(959,118761685704818),(960,1134993977180282895),(961,3383583),(962,1116994974383554617),(963,270246216292581401),(964,10551947470165694996502),(965,136355549806681),(966,264949393987766175309473579014),(967,11806461172968749006865),(968,12617998487),(969,1058459725644046478),(970,2066251526631850197006),(971,11142315338119512449038),(972,3449209),(973,6937391256114866212516770131591240),(974,8264979067335235330075),(975,120410080764018),(976,16980508768),(977,3088695),(978,29319698112917294823981078),(979,827009236169709322316370542671),(980,53332220182560),(981,1292586425544015904),(982,428),(983,72544035498893655778123818),(984,17594266632214),(985,17594266599438),(986,517972787932479526),(987,104581381609640746623402010),(988,66528238829624),(989,136354475982937),(990,129208119681138),(991,136351656050720),(992,117659959279639),(993,11437526324480443850790),(994,16644841592),(995,123155906691105),(996,116562259992721),(997,8523364149783822516369),(998,1058448728514674830),(999,11142297321521979711530),(1000,120960977182834),(1001,1013406134097330321),(1002,1080949678986199128),(1003,1080983767806124125),(1004,1396182408629731366),(1005,16980066362),(1006,123709890977992),(1007,2629947),(1008,1044962122311065775),(1009,16175071328),(1010,1139513522008596634),(1011,932341340871843994),(1012,3416379),(1013,91812912316438),(1014,72538648572195291275821096),(1015,1121520563573293170),(1016,1040449725382910154),(1017,103916399558813),(1018,66527433523256),(1019,76171182131349938308202610),(1020,12322888959833724805134),(1021,1135043460975747169),(1022,2810167),(1023,195611453197918226425913270294),(1024,60149335686491133622616095),(1025,4021732510230617849890),(1026,2547999),(1027,10588822941716789379103),(1028,463901001410535438),(1029,1040432131183337622),(1030,9150593984536427307062),(1031,8634058125577939419334),(1032,8634112177563386011744),(1033,96218407903247),(1034,986391133402873998),(1035,120411020517526),(1036,1062978718233223343),(1037,932341340804694166),(1038,1121520564580032626),(1039,409871001766641678),(1040,120408805474463),(1041,1139534415481421978),(1042,3416411),(1043,1058472920119394418),(1044,968388282987126926),(1045,1085494517078286505),(1046,26599578080260235488075790),(1047,1040432130981970062),(1048,138550948626493),(1049,1135041810500395123),(1050,12617969311018801094687),(1051,102816686727318),(1052,1441182670238515217),(1053,1053962173465280654),(1054,8670960626971792859293),(1055,103366643867802),(1056,136349911810081),(1057,102816753819802),(1058,1013412731167154326),(1059,7600896314770914394139),(1060,1080966175754780699),(1061,2028404386284037923462673126735878),(1062,103366643630194),(1063,1139513522008613021),(1064,87421509361679),(1065,11142315338119445266446),(1066,517946396431958042),(1067,1040455773166624934),(1068,1053944579131490446),(1069,16643465271),(1070,132503232192687),(1071,990912328639144095),(1072,1008885487811043375),(1073,70730683825120790760251596),(1074,11585073225236054728730),(1075,13208332681418425950255),(1076,26296202859679909463449614),(1077,15033180193),(1078,8523382166934332252302),(1079,9335110971469111836861),(1080,120410617757855),(1081,116009215451293),(1082,12550840477),(1083,120960977617083),(1084,96218677321870),(1085,109411771653779054783848495),(1086,13355960682153647882282),(1087,481918149437308975),(1088,100954161410918086504693774),(1089,986391134678106271),(1090,1058466323049865370),(1091,131951059410991),(1092,131953073455153),(1093,1396207697464320022),(1094,31738066265495212992593954),(1095,9298276030114432434290),(1096,118211594494102),(1097,120410617782426),(1098,120407194779790),(1099,16644513965),(1100,1058466322848104590),(1101,13872496542762007986201),(1102,614090803558139179633424580776),(1103,1035928531555958934),(1104,1040455773099507878),(1105,1966305),(1106,8296213655892576140887563882840074),(1107,134153036587122),(1108,842273747041992818),(1110,986407080079573106),(1111,1058466322915647686),(1112,1099007517198532722),(1113,86447494243346119557570592),(1114,124257364795506),(1115,8671010163818981802098),(1116,86441406101657428185833501),(1117,53332488683552),(1118,50583642456090),(1119,2028456387322359838346025126608906),(1120,66524144861216),(1121,127007620407462),(1122,842274297670320242),(1123,16926990841650492131688462),(1124,986391685037965471),(1125,225),(1126,8670992143371883397274),(1127,76171477238698530483658866),(1128,1040449725517127830),(1130,932347937874485393),(1131,26296202859679909463449626),(1132,1085494518957400233),(1133,1085494518957334697),(1134,100615380738099),(1135,409860003831472150),(1136,1139534962686836850),(1137,14497276083),(1138,87421510402081),(1139,1085494515534741673),(1140,544983387359035417),(1141,792375319070627035314632597536),(1142,9298086833844199817248),(1143,16107307041),(1144,289712427268365160154757873716),(1145,120960977199218),(1146,100949106403997718168084494),(1147,138542156341271),(1148,12987642788329774776352),(1149,94904624852840169098043423),(1150,12618090910408166268950),(1151,11437373169657520209951),(1152,8707921672962785788108),(1153,9150666051479267893455),(1154,10551893412126692425745),(1155,1085496717980852429),(1156,1053962723153895598),(1157,136351656149024),(1159,1121511768487010418),(1160,1058472919313989746),(1162,9298176929482153582706),(1163,32989040082969),(1164,1008926173902356513),(1165,252563344724350999822212349958),(1166,120402764980251),(1167,118761684885527),(1168,1099006964489633906),(1169,136354476007629),(1170,200118431735852),(1171,1441205211099496473),(1172,945838393240854617),(1173,1085494518957662409),(1174,1058472919582457970),(1175,124259512279154),(1176,544999332492271641),(1177,103366643654770),(1178,1053945128820097138),(1179,1044962121573015718),(1180,1121511768352768114),(1181,1504253408134668358),(1182,1012735900393213761054998544407),(1183,1378133375638200343),(1185,9150593985088197378198),(1186,13318999609771288756258),(1187,66194370657973198062354454),(1188,127008761258150),(1189,1121499123700424818),(1190,71032435525044950306791539),(1191,1058473471284396146),(1192,3758489632),(1193,129207382008015),(1194,846779546565034098),(1196,52895744001403356337938458),(1197,118210050842790),(1198,139100771557490),(1199,10551785325185745502233),(1200,124259243876466),(1201,8375664083211111284851),(1202,1058448728514576498),(1203,932332544577454225),(1204,1044962122311327951),(1205,8265073678116346609697),(1206,1058466323519676623),(1207,120960977592525),(1208,1080983759416959003),(1209,247603725700719154157431570448),(1211,127008090284239),(1212,1040445877025063113),(1213,13208413748962376736809),(1214,10551929453568162258958),(1215,127006881923177),(1216,124259244089458),(1217,1058460275534569670),(1218,86441553801713007995387935),(1219,131947905163295),(1220,127008023109787),(1221,28723388447),(1222,13208386729564038815782),(1223,9187537021627946123378),(1224,100616052662426),(1225,131951999328289),(1226,9150688574425945243852),(1227,57128644878783260614418486),(1228,16980033590),(1229,1490998),(1230,16644489273),(1231,1058448728716075162),(1232,100616455315570),(1233,14315123789751940145186),(1234,1441184319908610073),(1235,14905419600110645796898),(1236,102816485294234),(1237,138555109933145),(1238,8634062633025789968498),(1239,128657893703713),(1240,1058449279075868826),(1241,16174530593),(1242,1035927981598785678),(1243,32039412254177977467789318),(1244,124807925784691),(1245,1085463728604979342),(1246,1044962122311000233),(1247,1013397337870123150),(1249,8670987648019868508330),(1250,8670987648019868377263),(1251,8597218666330316988586),(1252,8855446079351370252320),(1253,1040428282691272873),(1256,16979836958),(1259,1294366),(1260,1835104),(1261,8375664084311025746090),(1262,16711942240),(1263,4125801216374089959042716460785138797541392418),(1264,986391685037899935),(1265,76170997447705630625464474),(1266,1135011021960126620),(1267,103366643630231),(1268,846779544954421390),(1270,1139513522210095258),(1272,842269349196808334),(1273,120410952958111),(1274,1121523314097250473),(1275,15032655903),(1276,130872971697813208642543630),(1277,1040451924875927702),(1278,1040432681274695830),(1279,100615985512590),(1280,932345739924988058),(1281,1134992874514653275),(1282,1008893738108059706),(1284,118208238706845),(1285,8855256858345280561202),(1286,7600842272125008134288),(1287,1135026963334570077),(1288,103367400765086945107173401),(1289,614090803558139187329536147615),(1290,1058470170803527855),(1291,1135030266030686301),(1292,120410080772283),(1293,1053944579802652841),(1295,100066161795102),(1297,100954161428869262558674958),(1298,517972787932512298),(1300,16107962401),(1301,123155906789409),(1302,1121523315976298665),(1303,5030631863957386563715866889134251),(1304,1837532977048485940),(1305,53330005327897),(1306,1116994968142667834),(1307,1117024664621293736),(1308,792729752825061391),(1309,1040455770481967273),(1312,7600878300365559554063),(1313,1080983767805583387),(1314,1135020365459497041),(1315,96768767614991),(1316,12987624852547017867296),(1318,100616052662429),(1320,70730646931632093518160014),(1321,9150666051479267508390),(1322,15033679905),(1323,9298240006267967209642),(1328,1116979574979878942),(1330,8597025012095827361942),(1334,103367622207080622914215958),(1335,9298240006267967250602),(1336,120410617364555),(1337,117270269065076169429549090),(1338,1040432681274720431),(1339,11437499272096421175318),(1341,1843224),(1342,11584825526706189361181),(1343,1035883993079472151),(1345,11437373169657520111647),(1346,411077715929231053555777641852316439298054),(1349,118209782366374),(1350,1441184869798633497),(1352,126454441230369),(1355,123157785034785),(1356,1139513520800653469),(1357,9298240006267967332527),(1358,247715573772009497),(1359,118210050850999),(1361,74962256293718159898493070),(1363,9150666051479267631279),(1364,788217906391629969),(1366,1753174),(1368,120409074098346),(1369,117570471193471488694116358),(1370,53330340937759),(1371,34456821090474779031453702),(1372,117570471175457090184601610),(1373,10884029392041627942946),(1374,335),(1376,549957784193497929607120731413282958934050),(1377,14942159963120948469775),(1380,123323642009937538569273382),(1381,247607957051781782249547227151),(1382,101167352111273),(1383,1116992773615460380),(1384,9298001285247925452954),(1385,1441254696504721440),(1386,96768164479022),(1387,136355549462585),(1388,131945086574615),(1389,1441182120080048145),(1390,842269349196734606),(1391,10551893420373096783894),(1392,1135043461982658740),(1393,824254950418817166),(1394,1288072926217846801),(1395,14351922710003631538191),(1396,1080990366620311591),(1397,131956428996641),(1398,206716307021912),(1399,1117015863494377505),(1400,130872972157180921396854798),(1401,9150404802557564420126),(1402,8043618185727237677083),(1403,16949685320931284633034605010952142854),(1404,517946946456313882),(1406,13872496536165609562167),(1407,13208332681419566997542),(1408,1117024664420090039),(1409,1117005969499996217),(1410,111829881506892948957519927),(1411,122407096840672632358789126),(1412,1080977170870165519),(1413,108203104088588605979025455),(1414,1085494518957351078),(1415,9150639005135377129515),(1416,131947234058263),(1417,1080992565912002603),(1418,86447494243346119557120014),(1419,16106922017),(1421,131953476337832),(1422,1585399016740061272),(1423,1117005963795832910),(1424,106394770402106483938172960),(1425,138555108892761),(1426,824254950284402785),(1427,138552827191385),(1428,10551893412126692392977),(1429,1035951066443358295),(1431,8670987648569691291822),(1432,284753715345052498618726211606),(1433,69823841746828046554751146),(1434,1135026965347295259),(1435,74962256293718162583183510),(1436,2176968032515577339926),(1438,120411020517559),(1440,10551803340134145040398),(1442,12618036865563303231567),(1443,1035946124346056878),(1444,116010759012502),(1445,842260552030011537),(1446,8782530966338483356790589680271374),(1447,544988887400505424),(1448,287),(1449,17044175241230),(1450,644071375254183978),(1451,1058448728514699406),(1453,481917599077490714),(1454,10588822942266880737311),(1456,1053962723153895575),(1457,8671005645374336917646),(1458,2176927492972508094490),(1459,1040455772025577647),(1461,15827824379233628250182),(1462,12765664862997775466522),(1463,9150638968851158327395),(1464,16106594359),(1465,1080966172868272179),(1466,10552618521906490236959),(1467,123616354638624696366809105),(1468,12765664863547799822362),(1469,103367400792108542871592982),(1471,63228495937586),(1472,11806974655902626807840),(1473,12618117929806504124441),(1474,1288077324264357913),(1476,391843406298734618),(1477,4026990624),(1479,1080983769818849307),(1481,303),(1482,7018293144695921571928420030791706),(1483,91282754872004453815599118),(1484,123314123386405015691821122),(1486,12986944724889504055321),(1487,463919145969901590),(1488,1058466322848489614),(1490,12322780866295170981919),(1492,103371643899028217363316815),(1493,594277415441506504121350619158),(1494,117269494288334069109948482),(1495,1062978719843836079),(1496,86447494099215538184257550),(1497,409860003831472142),(1498,12618009843414642122777),(1499,113811198836895),(1501,1540347076943732806),(1502,16174923854),(1503,1504280895925338182),(1504,1080959577744703520),(1505,136350045511710),(1506,16979836961),(1507,15100788766),(1508,10603470878),(1509,927827290380279867),(1510,481918149437284378),(1511,1117015862554853409),(1512,85770027606044),(1513,3800385095994014294027),(1515,544988887064903712),(1516,1932087675817869326),(1517,14905446625006609326090),(1518,47834259308566),(1520,131951999713313),(1521,104576326557677776622018591),(1522,136350046027809),(1523,131951998803993),(1524,16107421729),(1525,1932092624492707862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539080,get4 s2539080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12384c4e112ed 0x1712455c46d120e 0xed404645c592da 0x1a1c30086e105a2) (w 0xb9c2e2408d88da 0x1c0a2e2c31912ee 0x153454d462b8c56 0x18c03088268d0f)) (q (w 0x79c0e746e19036 0x234e0898aa88e07 0x2212486c29314f9 0x1c403180d10122) (w 0xc5c1c5840c9227 0xadc40980d48717 0x862409c5cf0b12 0x7141a94941816a))) (q (q (w 0x1d7418d8995098a 0x28dc16482cb0fee 0x155c2aa85510966 0xb84488869102d6) (w 0x15442bb416b88da 0x22d40c9820b025a 0x24440b5814f08da 0x82c396412d8aaa)) (q (w 0x12044ca875c898b 0x155409686750e9e 0x11b4348816b098a 0xb44171831a825b) (w 0x4b4236874f125a 0x734093889c82d7 0xd342ab84df14de 0x24b433a820b0636)))) (q (q (q (w 0x1cb4165812d0e9e 0x15442aa846d02d6 0xb8c18a82d082d7 0x12541cd82e88637) (w 0x240416484818aaa 0x1544096846d0636 0x4ac4de431b8e92 0x81451781930266)) (q (w 0xd3410685550416 0xb3c39689010aae 0x11b43a4831b0596 0x1fda095c16b025a) (w 0x154416781938aae 0xc6e0b5812b097e 0xc6c2a884810259 0x15441648192825b))) (q (q (w 0x64e0b5812b097e 0x54409485550a39 0x15440e286f7116a 0xcd4236875d05a2) (w 0x4ac25f8193025a 0x14720a8c31b02d6 0x294a240c129095e 0x1d7424b84810fde)) (q (w 0xb44096890702a2 0x4ac0d4831b0326 0x4ae236816b0aa2 0x276017809d01a5) (w 0x1c0a039c62b00e5 0x1974101412d8296 0x1a1454e86ae82a3 0x64e00186fa82d7))))) (q (q (q (q (w 0x14ac29485070a5d 0xc6e13086928353 0x13641cc80890c6d 0xdde1bb84608903) (w 0x4ca262c40705f5 0x6445ab89f11352 0x14763c5860689b3 0xeae21b83ab05f5)) (q (w 0x8ec5418013156d 0x16242dd85dd12fa 0x282c37644378c56 0x19ac08888c08c0f) (w 0x23c2088c7710dda 0x19763158417082a 0xb4c173860b1559 0x1a1604489fa8ceb))) (q (q (w 0xc1c20447038386 0x28323a4c46506c2 0x1d3e04280a30906 0x9740ea82110ad5) (w 0x28cc36685d11716 0x1d76315810f04a2 0x20e23f7c1010c1d 0x1354182410b8216)) (q (w 0x1a6a3fbc46d115a 0xf3234dc2d1060a 0x1534491889d8736 0x1a0434d87f70256) (w 0x106439c469b88da 0x260424a47f79176 0xf32478c46d0736 0xe6c4c74901871a)))) (q (q (q (w 0x1a6e34d88f1113a 0x2b9a478cad71715 0xa0c37d49118c56 0x24440e0817704d6) (w 0x23040f782111346 0x2ba43b88ad7046a 0x1c643aa86cb0dda 0x194c2b786510ada)) (q (w 0x1eca488c8f1051a 0x25b6376895795b2 0x8d455c82110ac5 0x25b40db802d0472) (w 0x23042b681d503ae 0x1b2c3aa865111e2 0x18ac56b87710dda 0x25d6038830092db))) (q (q (w 0x23bc07b88d50d6d 0x6dc21b48d58d1a 0x1ecc2a589510066 0x2448d498180fe) (w 0x1ec45ee83d90026 0x18ac1c287130f66 0x246e04280e687b3 0x145628b85151161)) (q (w 0x13f60f7850309f9 0x1014009893b0ba5 0xf5c15d881f07fe 0xaee315838507be) (w 0x46c0908aff0d8d 0xf5e59587268243 0x13721efc62b117d 0x49c0f384e50a9e)))))) (q (q (q (q (q (w 0x1016232853287ff 0x1774011809109b1 0x201406844dd92fa 0xbf449b4517846e) (w 0xa8c0c7859485fb 0x2d5c4a680468a67 0x1b1e3478b8a8ba7 0x1adc393c68f0f0d)) (q (w 0x15c40da8b408f0f 0x1adc3d6850d0c92 0x3b4347869f0df6 0x2ac05880b50122) (w 0x6cc44f48058db6 0x227e032805f103f 0x19ac18c8ae50e31 0x8c0e681e1035a))) (q (q (w 0x6342e387831682 0x89c0b381330436 0x59e12282490496 0x13fc0b3889f0db5) (w 0x17c048892f08de 0x1bec35b806700ca 0x2c4076869f016a 0x15e45a041678156)) (q (w 0x15c40fa819902ba 0x16fc32486c70a1a 0x1d5436587ad0f62 0x1a3c34f86fb0d6e) (w 0x59c0c6c62b01da 0x2ac05a80b10122 0x15c44af868c82cf 0x2c435b80910f5a)))) (q (q (q (w 0x59c37680ab0d3e 0x1b1c11885be82cf 0x6b634786fb0f62 0x202c37687270d19) (w 0x19402f8091100a 0x2ac0b386b7016a 0xc32340658162 0x1dc428e874682cf)) (q (w 0x109c424872683c3 0x95c35b841303c2 0x1d1a0f0c68d0ee2 0x3b407c81f5884e) (w 0x11443b940f98d6e 0x13fc28180f903c2 0x1c8c04380610d1a 0x3e61ce8065081a))) (q (q (w 0x1cac03281411755 0x3e63a386ed01f2 0x3e20f0c30f0ee5 0x1034187842515d6) (w 0x3e63b9839d00ca 0x10943a385ab1175 0x1034209877308a2 0x3e4105806507f6)) (q (w 0x3fc0fa4231873a 0x3ac41086b70d2a 0x19420680f90462 0x23341dd40f9873a) (w 0xe7420880f9041a 0x62c11241f580ca 0x243c32384b113ea 0x13fc1da82d105c6))))) (q (q (q (q (w 0x11bc3268893081a 0x8341ce83bb03ea 0x24ca0fac06501f2 0x13fc20681f508e6) (w 0xe7407c820d00ca 0x7d42a2843883eb 0x83427f83b51126 0xe74032840d01f2)) (q (w 0x7d6411877281f3 0x3e6032839d01f2 0x89615c833f0f51 0x1a3403b87b30a32) (w 0x8c63a380ff0e56 0xcfe3a385191639 0x1814206841303ea 0x7d603480650cb6))) (q (q (w 0x10321dac6370a25 0x194030889305f6 0x14d40b942fb80d2 0x5ce4fe87e1029e) (w 0x1d1a0fac2fb03e9 0x1adc07680ff0542 0xfee546868c85f7 0x2e2a228c07f0f65)) (q (w 0x8cc1e3447396e2 0x7144a4450d8f6a 0x12b42d5836706a6 0x20d41e382d105a6) (w 0x1cac03f837f0726 0x116c3a343c78626 0x11222dc35706ce 0x22bc1b8845b11ca)))) (q (q (q (w 0x1dca289c06505c6 0x18c2098513085a 0x19420382f90726 0x1a7c21887728a27) (w 0x194c2b78853012e 0xbe401185130ed2 0x1943aa86cb080e 0x18ac36d80f90df6)) (q (w 0x221423582e08a3b 0x194208834d01f2 0x15e610381668a8b 0x127409a88530df6) (w 0x1b6c011834d0a8a 0x15bc23587690822 0x3e403288850ca6 0x10a621487728a8b))) (q (q (w 0x21b44a488890ab9 0x194c2b7842905a2 0x224c36d85451626 0x15e407c846b081a) (w 0x632214c065110a 0x1b6c50081e11092 0x1d8c23283611626 0x3e403288850ed2)) (q (w 0x53c1a68858831b 0x634214855d96ce 0x11ac20883070af2 0x63607c8065110a) (w 0x1d1a214c51b0ee5 0x1dc41ab8367169e 0xb2c17184ad06a6 0x103420985450852))))))) (q (q (q (q (q (q (w 0x10a6381872b00ca 0x12ec26585490ee5 0x842078503060e 0x188c214837f0a3a) (w 0x196c329828d0c0a 0x1da42358b1310fe 0x3e437d81f700ca 0x118c31740218db6)) (q (w 0x2214597837f0a26 0x7dc032802112a6 0x1d8a010c0f90df6 0x101c17c44298932) (w 0x4d41818428880f 0x13cc11d835308ca 0x2f74318856d05a6 0xdfc03f864f0ca2))) (q (q (w 0x206c35b83990e56 0x2264235876900c6 0x2dfa181c0f900ca 0x1bb40b9876308ca) (w 0x1da4031837f0606 0x3e4032889908d6 0xc0e1c9831305a2 0x240e981ab0075)) (q (w 0x61413587b5039a 0x2164512813502ee 0x15e40b981930ec6 0x1adc0d9833b0d96) (w 0x11ac3b480631036 0xc1c07c80651132 0xee31580230606 0x1d1c06385ab08b9)))) (q (q (q (w 0x17cc1ab83670c0a 0x12b417183c706a6 0x5dc512876310da 0x1bb40fb86fb0516) (w 0xc4c16883030076 0x1741c98399060e 0x18c40d86b700d2 0x22642358769080e)) (q (w 0x103c07c80650046 0xee0328023080e 0x1942038303081d 0x1624063897c82e7) (w 0xf1c1a985f906ce 0x28943b1886d05c6 0xa2c18382d102ee 0x7dc37d840f12de))) (q (q (w 0x1cac034805d0726 0x18c40d86b70732 0x11ac3b484070076 0x5cc07c80651132) (w 0x2f843e4835280bb 0x15c43da80d305a6 0x1d243d6813504e2 0xc0c9876310b2)) (q (w 0x5cc02e86ed1016 0x3e444c84070ed2 0x206c35b80690726 0x17601d806300ca) (w 0x2f8435b8b110f65 0x19440d83990e56 0x174020803b00c6 0x11444c86568077))))) (q (q (q (q (w 0x2f0202ec03b00ca 0x174464828d0076 0x200445740c780d2 0x5ce1bf86571132) (w 0xcda0c9c03f1029 0x69c58d896310de 0x10fc18c8ab112a6 0x3e40328167107e)) (q (w 0x3b20b3c06900c6 0x64c35b817311aa 0xe4c03180650f92 0x1bb401d83990e56) (w 0x239406340ed82ce 0x18c03280ed00ba 0x31e03288e480bb 0x1b6c01088090ec5))) (q (q (w 0x1d62076c05d0076 0xec36d802301b6 0x1da45c9879682cf 0x173422d41738db6) (w 0x124c12588af1072 0x1bb40638249048a 0x3b402284710826 0x5cc44c8b2f12a6)) (q (w 0xe4c0318065110e 0x1bec01d86db00d2 0x59c33580f900ba 0x3b60118852818f) (w 0x924322813510da 0x1b6c034839300c6 0x214c56580d882cf 0x5ce31586530ade)))) (q (q (q (w 0x1bec3b48167018d 0x17401d86530ade 0x840af84f282cf 0x18c40b386ed03ee) (w 0xec1bf87690c9e 0x8607c805d0df6 0x22bc238867d0ee5 0x31c3e48021165e)) (q (w 0x1941c9803b00ba 0xee0c6802181f2 0x78202ec1e11091 0x8ea063c0650042) (w 0x1a7c04b885310a2 0x7dc273805d018e 0x15bc2b6803b0dda 0x1b2c36d86530ca2))) (q (q (w 0x22143b480f90eaa 0x18ac37d80650042 0x1c43f5885880bb 0x84442881b0086) (w 0x1bec0fb805d00ca 0x21243c3405d81f2 0x17602e80c70d1a 0xee02e803b0dd9)) (q (w 0x840758bb705f5 0xa345b88b8b0076 0x22142bc86ed050a 0x7d401d80650042) (w 0xec0fa864680bb 0x194010888500ba 0x1940fa82848043 0xa2c0bb87ae8077)))))) (q (q (q (q (q (w 0x1c6403286370902 0x1a3202ec1b30042 0x1c402e872b0892 0x1eb42b886b7089a) (w 0x1ba02ec0210e32 0x1ac11483b70182 0x11cc376406b90be 0xa3402e806b010a)) (q (w 0x1a7a02ec0650076 0x2c5c08087470542 0x193202ec05d0d1a 0x8402e86db133e) (w 0x2dd435b405d80ca 0xe64395899f0db6 0x1c643d6857100ba 0x1bb2035c0650042))) (q (q (w 0x1adc035857907f6 0x196c2e3803b051a 0x1464086406b80ca 0x19ac037c68d0e8e) (w 0x3065a58845012f 0x5943bb814117b9 0x3e402481b30006 0x841cc872b06fe)) (q (w 0x220c0d3805d01b6 0x1fb2063c03b00d6 0x75412c82ef04ba 0x2e741ac83c10836) (w 0x146419f81bd124e 0x45c36d868d0e8e 0x30434f80c708aa 0x38c011817701d6)))) (q (q (q (w 0x15bc03580db1106 0x194c2e386050bee 0xe64395865b0f5a 0x19402e837f00c6) (w 0xec14680210e32 0x11943b4403b83ea 0x1adc118871880bb 0x12441c982d080d7)) (q (w 0x1aa060c4e3081a 0xed2035c0211146 0xe6401080650112 0x117a035c06b018f) (w 0x1bb435b868d00ea 0x3e401d86fb00d6 0x7541ae87ec80d7 0x85c5ce841b083a))) (q (q (w 0x45c34f8747067e 0x1b6c024874f04ba 0x3a430280210e32 0x3ac4d2808500ca) (w 0x196c2e3806b1042 0x1cac346803b0df6 0x4c408c4101818e 0x3ac346803b0d8e)) (q (w 0x19408084551042 0x2e7208bc06b010a 0x45c08a87470b86 0x31c395810108aa) (w 0x194042882101d6 0x196c302806b0042 0xf4c3d340c78d1a 0x504086872b0203))))) (q (q (q (q (w 0x19ac3a385c300e2 0x1c64089811508be 0x43634687ad0bd6 0x27ca08bc8870a45) (w 0x1fbc395869f021a 0x1bb422f82510282 0x196c2e3868d018e 0xec37d802100ca)) (q (w 0xbda01dc06b01f2 0x2e7c11c830907aa 0x1d8c5748881091a 0x1eb42f587190eaa) (w 0x19442b686530c32 0xd12032c62b0dda 0x2682063c7ad0bd6 0x21c34d40f9829e))) (q (q (w 0x1f5c0818458821b 0x42e128810a8207 0x16fa036c43f00d9 0x1a3c04c87ef11ba) (w 0x196c2e382690d3e 0x1b6c0118af08263 0x206c07480eb1112 0x4c40518a4d0906)) (q (w 0xec39c868d0a96 0x59612887ee82bf 0x1bb432d85c70d3e 0x45a0b3c68d02be) (w 0x1b6c4b380e301d6 0x1bb40b380a31036 0x13da0afc68d02be 0x42c15b86db03a6)))) (q (q (q (w 0x4d44b3866b11de 0x9440b282390d3e 0x171c02f80710d1a 0x1bb42a585bb0cb6) (w 0x1332085c15f010a 0x21ec31386490346 0x1da458985d90142 0x209c1c082d507be)) (q (w 0x10f45da88fd07f2 0x1b2c3a3851900ca 0x1c64134868d0eaa 0x1eb42fb865b0c0a) (w 0x1cac0a086530c46 0x226a032c62b045a 0x1dc412b8a6d0c3a 0x8c36d80650aaa))) (q (q (w 0x394554806300c2 0x28c085868d01c6 0x1eb42fb865b0c7a 0x1cac0a0803b0e72) (w 0x11a2032c22d1412 0xf7c2d681850b22 0x4ac063876906b6 0x2e7c16a87770702)) (q (w 0x1b2c47e83c50786 0x1eb42fb87190eaa 0x18ac39c86530c46 0x2841f0812e8143) (w 0x19ac03789bf0046 0x2824395814100ca 0x42c38c803b0d1a 0x1b32032c22d0146)))))))) (q (q (q (q (q (q (q (w 0x28cc56d89a516ee 0x44c08a866b0e8e 0x196c2e3806501d6 0x1ce434687550d96) (w 0x18ac08587190076 0x1be0758a4c80cb 0x38c2418115012d 0x214051810b0e32)) (q (w 0x1ea204bc0650dda 0x4542e187470202 0x1bc04b8a090906 0x1bb404287ad0bd6) (w 0x42c38c80a300ca 0x1a34042813080cb 0x1be01d873900ca 0x1a3432d85c702c9))) (q (q (w 0x1bc37680650d3e 0xa6414d87ec80cb 0x245c1f283e906b2 0x1f5c3ea859d04ba) (w 0x1c640248b4b0d3e 0x2bc074803b0d1a 0x3ac05e86db010e 0x1be03286fb0c2a)) (q (w 0x1a34037803f022d 0x21c05780e90e8e 0x185407580bd0db6 0x702037c0650df6) (w 0x2e2c2d3828d0512 0x256c12581350a96 0x1bc3768207153e 0x3a436d80eb0046)))) (q (q (q (w 0x2bc04380bd0c2a 0x1f5a037c0650df6 0x2c5c45d8773109e 0x1bec01d8207012f) (w 0x1bc28c874700ca 0x1c4c10680968143 0x1cac28c80a10282 0xec39c874700de)) (q (w 0xa52032c0650df6 0x228c032406f827e 0x25e054836480cb 0x1bec5c781f70a2d) (w 0x31e52187b08143 0x1cac28c807701e5 0x250a080c68d0e8e 0x17c41c4839f0a6e))) (q (q (w 0x34c201801700e6 0x183430285890b6e 0xf4c08180f30bf6 0xee41cd80890efe) (w 0x1b2c34f87d70202 0x1adc07f803b0e72 0x1a34451874700ca 0x250c0d7877280e7)) (q (w 0x82c1cd80890a6e 0xbc432e40f39146 0x98444d86030a56 0x160c3cc87550ee2) (w 0x2e143c1860508b2 0x26942a680ff0e56 0x171c3b980970df6 0x1cac28c8b850f06))))) (q (q (q (q (w 0x3fc346807301e6 0x19435b803b0e72 0x1972039c8a30e8e 0x181429484590426) (w 0x160c3c182ef0f32 0x177422587a511ae 0xbd432e409780fe 0x14a429584590426)) (q (w 0x160c3c187990c0a 0x2b6406887a50a2e 0x1ce445187470ee2 0x19435b87550076) (w 0x1bb43bd80730dda 0x1adc4c380730ee2 0x1e2c451874700ca 0x1e32039c23d1146))) (q (q (w 0x18ac2b040f38c56 0x631580008203 0x15a2081c62b0acd 0x18ac452410b8c56) (w 0x4be315841e822f 0x176a098c62b0bb1 0x18ac16341418c56 0x596315855a82bf)) (q (w 0x24f20b3c62b0abd 0x18ac16041858c56 0x64e315863a831b 0x2b0a0d1c62b1509) (w 0x18ac55c41a78c56 0x6be315884a8357 0x7f20f0c62b1565 0x18ac58341f58c56)))) (q (q (q (w 0x84e3158b4c83fb 0x23a114c62b1731 0x18ac05c408f8c56 0x85631582148173) (w 0x2eb20d0c62b0341 0x18ac3a042318c56 0x2ba42d8854a847b 0x1dca12cc6ed0db6)) (q (w 0xec3fb869f12ba 0xf4c4518a290e8e 0x25942374289913a 0xa86144805f12c2) (w 0x1c41508b7104b1 0xcec02786ed0512 0x24c4298877084b3 0x13fc09a85030c82))) (q (q (w 0x17442b681ef0472 0x9444bb83d30ca2 0xa2403180710d1a 0x96419d804f0dda) (w 0x1ee43a985d084b3 0x204c4518a288543 0x2f435b828900e2 0xa240388239026a)) (q (w 0x2dc4328856d0a96 0x1d7434642c18dda 0x1b2c3aa88a30e8e 0xa24038803b0e72) (w 0x1c6416086db0dda 0x3dc3d942c184b2 0x1b6c34686b71612 0x96416080030116)))))) (q (q (q (q (q (w 0x134a12cc28900e2 0x9bc0de428989ae 0x169c069826f856a 0x1eb42a585710b9e) (w 0xb1e0118b968583 0xb563d9807f0dd9 0x14ba17bc7c10f61 0x25441ae821d033a)) (q (w 0x2f5c3dc87f5156a 0x1cbc36882fb81fe 0x1032181c6f104a6 0x216436d4313872e) (w 0x263430c8652866f 0xd161258b8a867f 0x5c63978b2702e1 0x12c3c08abd0ff1))) (q (q (w 0x8a21adc72f06be 0x1cfc18487a9030a 0x1fe41a08023112a 0x1b443af8071157a) (w 0xd6c39782d906be 0x13ac5f5417182e2 0x1e449885d10f5a 0x13ac11b418584ae)) (q (w 0x20fa11bc2530a52 0xa6c37f86a30152 0x26ea184c28d0522 0xd821a0c14f0082) (w 0x5942b1430b8616 0x1b2c3aa86fb051e 0x9cc00c827486b7 0x94403a80a086cb)))) (q (q (q (w 0x3fc35e40a18d1a 0x6860d0838e86cf 0xe0616c83dd1059 0xe2616c8bd90f59) (w 0xe4e34687770e09 0x8221ccc5bb0a95 0x2dcc3764209810e 0xed63b789fc873f)) (q (w 0xede43287df0db1 0x2741f381ab0461 0x1b443af85710c12 0x192c2be80b8813b) (w 0x262c45d859d156a 0x22ea1eac095078f 0xc8c2ce43dd87a6 0x1eb42f583590686))) (q (q (w 0xd6602a86da8687 0x25ca1efca230e71 0x1f64147829102b2 0x1b6a1f0c6d91182) (w 0x144427f43e58a76 0x87c27f4205840a 0x5fc0d7421f844e 0x15cc13a864902f2)) (q (w 0x198c11c417f8a96 0x9d60b385de844f 0x73c0e8816d0349 0x6961b3874c82db) (w 0x25da0e7c0f714f5 0x3ac50441d187a6 0x282412043678d3a 0x9061b38a7b01d6))))) (q (q (q (q (w 0x1b6a16bc2d70db5 0x155452a43678082 0xfe60f486da87d3 0x29542ab8be714f5) (w 0x44c50442418482 0x1ec448f88bc8227 0x4042f1831087f7 0x1c00487b48203)) (q (w 0x6400d8360800f 0x5740ad81ba8013 0x5760f186da82b7 0x1b6a0c5c18b0db5) (w 0x27d436d41bb93e2 0x106e47e873c880f 0x1b7c37184d10dd1 0x89611287b2883b))) (q (q (w 0x1b6a20fc4dd0db5 0xa8c101442989b2 0x8dc1e1415182a2 0x8de3cc856d0bea) (w 0x8f64c5823d16d5 0x1b6a004c00901a5 0x164c11843c39702 0x17dc22182ef0f36)) (q (w 0x8c63d688bb0f52 0x1c32221c4131175 0x1e42fa87130e6a 0xe2203cc41d0ca2) (w 0xaf401780d30036 0x17a449d835d168a 0x1ea403e85890bea 0x152c32886531176)))) (q (q (q (w 0x1b6a15ec2d9173e 0x74c4a8435d942a 0x40c2cd43898496 0x11263ce8730883b) (w 0x29dc155c2ab09b5 0xbc04d8b528897 0x9540a2859902ce 0x16ec0fb8a770476)) (q (w 0x8dc20d41458a96 0x277c15a441b8bea 0x14ac3d184f088b7 0x1f4085445d893e) (w 0x8c41ec81eb0452 0x5560f1815483d7 0x78e08e811b0381 0x2bd40f587371765))) (q (q (w 0x1eb42ff86e50dba 0xe14327863109d2 0x17741ec844888bf 0x13b4274845f00fe) (w 0x1eb432785710c62 0x2e52224caad070a 0x74c15a445f8bba 0x11ce0b689fc88d3)) (q (w 0x266a04bc253012d 0x2aec31a448180fe 0x12465ae897c891b 0x1d6a0e6c1cd0db5) (w 0xed4239449995da 0xcf42014473829e 0x9843f7433d8b3a 0x1c401184728807))))))) (q (q (q (q (q (q (w 0x1eb42b887b101a6 0x12ec2a78b348977 0x13360fb83e08997 0xcf43bc809d0de1) (w 0x1eb42b880d30f62 0x20942a78b350e9a 0x189204ec4cb0c9e 0x149c0a3433d87a6)) (q (w 0x16642528505051e 0x59c30f81411346 0x75c005810b02ca 0xc440068ba48283) (w 0x9c456085d70206 0x18444741658382 0x2524174846d0d36 0x11b40a7805516ce))) (q (q (w 0x1b6c01c8b1482cf 0x153c3d68571013a 0x27629289f70196 0x272188c0f70d05) (w 0x11c239409d8aae 0x7240b381968997 0x7a40a780550a9e 0x65e011897482cf)) (q (w 0xc1c0f5857506a1 0x13b41c28b6d09d2 0xb40138301155a 0x209431880710046) (w 0x121432788df1766 0x14fc36d4351813e 0x32c35484d38976 0x2cd425d44d9813a)))) (q (q (q (w 0x1b6c1a886fe89b7 0x153c26c809d09b6 0x7460e88aac86a3 0x2eca1a8c55706a1) (w 0x65e37f88df032e 0x67c41a89851469 0x65c5568449070a 0x1eb42b885f70e3a)) (q (w 0x274242854f06a2 0xad62e782b4832f 0x7ee0fd81a70b5d 0xcbc40743518422) (w 0x153c04e871c865f 0xb8c2548690813b 0x241c105872d05a2 0x1b4c04e444988da))) (q (q (w 0x82c40544d9832e 0x136e0a7881300e2 0x186a26ec54f0dfd 0xd8c32e815f0246) (w 0x11640ca8415082e 0xb343a685290a56 0x190c2ab875f0ef2 0x92c26d866f0c1a)) (q (w 0x2ab4242834100aa 0x57e2c285c88247 0x1b445ad83511799 0x1db4116815f013e) (w 0x137426c81230db6 0x65c2a7809d0892 0x25dc49188628247 0x1c43d2874c82bf))))) (q (q (q (q (w 0xd5c1b4838d11a2 0x25dc45583d302be 0x65c37f8557013e 0x1bc204ec09d0a9e) (w 0x1d7c166874d012e 0x153c2ab809f0ef2 0x27426e8123155a 0x4d40764097832e)) (q (w 0x149204ec49d06a6 0x4d422e4097812e 0x25dc42b896907a6 0x48e17a81a881db) (w 0x25e04b80cb1365 0x1040f4801d0661 0x27c25d401d86ea 0x202a020c09f07ca))) (q (q (w 0x10438c415f80e2 0x14ec25d86da8083 0x1bec0208738832b 0x6ac2b14041812e) (w 0x25c05086ec832f 0x1bea020c0410143 0xc340cf4331812e 0xc040f58aac8683)) (q (w 0x1b6c0388023005a 0xf4c4bb86f486a3 0x2260448300871b 0x2ecc46f84bb06a1) (w 0xd4604f833b090a 0xf963a386cb0eaa 0xf4c1ed89771559 0x10404b83e4882f)))) (q (q (q (w 0x25c39c40418662 0x28404b88a30082 0x10404b823e8083 0x2be415685d08083) (w 0x11cc36d40a183ee 0xcc608185ae847f 0x1ca1f2c46d154d 0x1060208097171e)) (q (w 0xa407e891d0875 0x1bcc37c865f032a 0xe92014c7ad0bd6 0x132c03888130496) (w 0x25e2a580cb029e 0x17ac04d814102c9 0x169c0f187b30f5a 0x14ec0ea81d70a96))) (q (q (w 0x19a407ec3e70686 0x76433386610cda 0x25c36d802b0582 0x193c30286310052) (w 0xfdc24280cb0cb6 0x1d82014c041096a 0x1c44b983b502ae 0xc24368875f051e)) (q (w 0x92c15b82b31026 0x53c2a780550ce2 0xae2e7804b0366 0x181438e875f01f9) (w 0x169c2e7826f0cb6 0xe438e40978a96 0x3f404b874c81fb 0x1b6c2a784d3012f)))))) (q (q (q (q (q (w 0x18c426e81df0056 0x1214014854b0c9e 0xa625a804107ee 0x1de4015c8c10de1) (w 0x596081859e81fb 0x17ac19e4187830e 0x152c3d687a90b12 0x2b0433286348613)) (q (w 0xf4c40b433d8b36 0xcf4081809b0bca 0x231c556807100f6 0x94c0ed81dd10d2) (w 0x1b443af866f03ee 0x1de402084850de2 0xa426e854f01fa 0x153c0658781096a))) (q (q (w 0x19b20eec54f0e3a 0xed63ad86cf042a 0x14ec3278631012d 0x1b0c10a8660812f) (w 0x7741da80970e22 0x121426e854f0e9a 0x77625a804107ee 0x9e21c5c38b0ead)) (q (w 0xe2c04887951472 0x2ab435182fd09c6 0x23fc486813500e2 0x16cc2de87d914ee) (w 0x94c0fb82b70b8e 0xf9c59181a885fb 0x16e42d986090c7a 0xa3c4b9815909e2)))) (q (q (q (w 0x94c02584850522 0xcf21c5c75f0da2 0x2c0ac81990206 0x16f43ec8a7704e6) (w 0xe2c36c85c70b66 0x7dc25a84850136 0xcf63af86d104a6 0x34c13c802f030d)) (q (w 0x16e42da85710fd2 0x1ec4b9815909e2 0xedc28b8291051e 0x1b443af82fd067a) (w 0x1b6c0f4804b096a 0x25c378825303ee 0x153c3bc84b507ee 0x10401481dd09ba))) (q (q (w 0x1d342a7871d090a 0xec02040298a9e 0x1bea014c029005f 0x11b4497404b89ba) (w 0x7760488194830f 0x78c17d81e114e5 0x75431e85a70932 0x196c2a5807d03ae)) (q (w 0xe4112853b0582 0x61c02041e987b6 0xf6c11241878052 0x61c2408779044b) (w 0x1042a7808d155a 0x1a042a1408d8052 0x61c0f48aac830f 0x11b424284d5060a))))) (q (q (q (q (w 0x15641f286db0082 0x23402580290ee2 0x12041128770830f 0x2340c38037155a) (w 0xa6014846d0082 0x1f8a046c5871715 0xa601487470052 0xa60148bbd0e31)) (q (w 0x2ab41ed84430811 0x153c3a683190b8a 0xec014804103be 0x1fc11b40298082) (w 0x8963e28028830f 0x103a11bc4250dfd 0x776379823703ba 0x29ec03882610af5))) (q (q (w 0x14f441883cf0126 0x109c21283f105ca 0x77420480410fba 0x8960208029044a) (w 0x89418b83ed1679 0xa2112c0410052 0x24c0ca42378aae 0x10421387190a7a)) (q (w 0xa411b81dd0812 0x8dc37d41dd8082 0x7241c483a485f7 0xbf6553814f0982) (w 0xbf436d8b110899 0x77411b8225155a 0xa020eec2370e32 0xa40cf8253061a)))) (q (q (q (w 0x77411b877105f6 0x11b43de8390844b 0xbee1298b38846f 0x155c37d8771033e) (w 0x11b401b8aad0902 0xa4020822503ba 0x1f7436b8978806f 0xdc18c895303bb)) (q (w 0x512014c0410052 0xdc41a74037806a 0x2954014414585c6 0xa601481cf0196) (w 0x22ec216892b0de9 0x104c23586f90dfe 0x1c7401c8bb0844b 0x15c412580550db6))) (q (q (w 0x20c406587ad1716 0x21240ca42fd8a9e 0x2f2c1e343178196 0x1b0c3878699108e) (w 0x1bec06583170e22 0x1a8217ec41305fa 0x22ec062880d1172 0x171c30285710b1e)) (q (w 0xc5e556865b0f5a 0x2b3c04988650de1 0x20c42a58b8b0ae6 0xc5c495833d885a) (w 0x104c014846b044a 0x1a5a112c2fd0082 0x13a43508699006e 0xdfc22087b3091e))))))))) (q (q (q (q (q (q (q (q (w 0x15c41e783cb00e2 0xde32886330f5a 0xf4c01b82e50679 0x171c302858f08b2) (w 0x89437d865b062e 0x104c020848505fa 0x1de4062874c806f 0x24ac556865b0c0a)) (q (w 0x1d1a112c02908d6 0x89432d86051492 0x10401b843109c6 0x10c43a640378826) (w 0x32c01b8a2b01fe 0xf245a440378082 0x2c94048840d01ff 0x89623584bb16ce))) (q (q (w 0x564005841d028d 0x214c04d879703c6 0x25c0ca8039089a 0x152c2d3822d090a) (w 0x2efc42c40978e3a 0x3fc387840b060e 0x53c112809105a6 0x25c36d84bb16ce)) (q (w 0x11ac2a783f70ef2 0x1eb42f58041006e 0xba45b340ff8052 0x3fc3bc80970db6) (w 0x1374235854f07ee 0xc7204bc0410052 0xa402080970592 0xd7c1844037806e)))) (q (q (q (w 0x1b443af84cc812f 0xb142ea40ff8de2 0x5042f7847b08ea 0xd0c005809b0002) (w 0x1134429853b03c6 0xf9c04b80ff0072 0x15b432d86050b8e 0x152c2d386510c66)) (q (w 0x1bfc3a6802b0772 0x153c38e876d0ef2 0xdc02083f7090a 0xd7c07f40018052) (w 0x196c2e381e917ae 0x1bfc3a686510ada 0x2ab42a7871d0ef2 0x624280370002))) (q (q (w 0x1d543b4814110a5 0xb040f183430136 0xe40ca844d07ce 0x18142a585a7090a) (w 0x1bec3a387190cb6 0x11ac55386db0ee2 0x18d201bc0010052 0x158c2cb81e10a76)) (q (w 0xa44147807b02b2 0x230436c8b3909e2 0x1d543768ad7073e 0x196c2e387190d96) (w 0x1dc437d86510ada 0x62428001006e 0xde2c3807f0501 0x60658a550001))))) (q (q (q (q (w 0x69c0d1859b028d 0x25e160864b0066 0xb4c0488bbb0815 0x17dc5b384bb0aba) (w 0x2bdc0b941418f5a 0x60412f825b012e 0x51e17a812e812f 0x5ce193860f065a)) (q (w 0x5cc0d1c6d1012d 0xae41e0807d0706 0x50436d809d05a6 0xd5c209854f0eda) (w 0xf6c5eb80c50932 0x169c2e783f7090a 0x196c31e86050a96 0x137411687ad0bee))) (q (q (w 0x43428aad03be 0x1f8c020802908d6 0x674283888c82e7 0x230436c87b90fea) (w 0xe3436e87850f52 0x89624286c10df2 0x3b64cd825301d9 0x19441ed81870175)) (q (w 0x2ee23580ed155a 0x2ab405d80370dc9 0x173c0b9822501da 0xa423581df0a96) (w 0x32c52a802f0002 0xde0ef87708003 0x15450d821f04cd 0x1eac56f40bb872e)))) (q (q (q (w 0x22442a1807107a6 0x104c271842b085e 0x2f42076c3970fa2 0x20c40ca8b8b0126) (w 0x5ce02580370a9e 0x2f2c25d8bcd0db5 0x32c0b98717108e 0x11620b9c04b0052)) (q (w 0xc4c3028413163e 0x1b6c07680ab0cb6 0x10401481730176 0x2f5a055c7e30002) (w 0x2ee0b3854f148a 0x1b6c2a781e90e39 0x12c00084850176 0x1f8c01b80ab155a))) (q (q (w 0x251c27c815e8157 0x12ec2098091081a 0x10c43e840bb9176 0x2954055802e81db) (w 0x14bc3fa40ab8196 0x1b441f383d302bf 0xa3c30488ad0e3a 0x2ad44c5819d00e2)) (q (w 0x266c129802b1672 0x5ce03d80d482cf 0x61e242854f02cd 0x1c720f4c07f05f5) (w 0xf6c05584850606 0x153c10fc037155a 0x402084dd030e 0x87a0c3c0ab006e)))))) (q (q (q (q (q (w 0x61c3f1416782ce 0x6b210fc6fb030f 0x1c4391809101da 0x3b64cd82531672) (w 0x3b455681e90dd9 0xdc0008041043e 0x1bea076c1870156 0x10424280ed02ce)) (q (w 0x61c05580370002 0x2ae4fb81870e8e 0x3b63d88091128d 0x15436d81a30ed9) (w 0x169c11684850496 0xe9c0a340558a96 0x1543dc87f50436 0x1264076807d0a9e))) (q (q (w 0x22ec2e3863d064e 0xf6c1fb865b17ae 0x1a14556802909ba 0xdc05587e30082) (w 0x104c05d814080ab 0x22343fa40bb9176 0x169c04b89510283 0x2ad414782910a96)) (q (w 0x1b6c3b486cb012e 0x1f424c86fb0176 0x152c076863d0b4e 0x2ab41ed8bd70cb6) (w 0x10401484850d0a 0xdc00080ab045a 0x295402a874700aa 0x1c415040558196)))) (q (q (q (w 0xe5c1e9825311a2 0x3b204bc9771336 0x25c55683db0f82 0xdc02080010196) (w 0x2ab205dc0550156 0x1be4372809703d2 0xdc02a80ab0176 0x64fb80410002)) (q (w 0x2020c31b0fe9 0x7844d140018aae 0x156069826f03c6 0x2b82000c001005d) (w 0xdfc25984ff0252 0x1c2c33a88350936 0x15b40f78a83026a 0x1eb432885d10bee))) (q (q (w 0x1cc2017c3d300fe 0x72c36d4097888a 0x23ec42a80230157 0x15cc0fb809f1766) (w 0x71c36d40bb8a96 0x784399856281db 0x6dc055409f813e 0x27c06988550046)) (q (w 0x4d408d800b02b2 0x74c59c828f0522 0x230412986d90fb2 0x1dc402686ed03ee) (w 0x1eb42b8865b0b8e 0x2e00086510ada 0x1b545f18323136d 0x2c3a3409f800a))))) (q (q (q (q (w 0xd6a005c7db0a9e 0x1ec09d89050136 0x2ce427883e10522 0x1bb456b839f0db2) (w 0x1d543b1804d1222 0x196c2e387190d96 0x19442b687ad0ae2 0x1f6c2a787710002)) (q (w 0x1d1c2a7800b0042 0x8637f800b8a9e 0x25cc2b181e11209 0xa440a18159027e) (w 0x7dc36c87d9051e 0x1d9c378875f0da2 0x1fec38e87790056 0x15c432d85c70042))) (q (q (w 0x2c328856d0f5a 0x86005874d0002 0xa4400a88eb032d 0x1bc436c8279051e) (w 0x2c5446f804d0056 0x1cfc59a875f0da2 0x15c432d85c70196 0x15cc328856d0f5a)) (q (w 0x7842b140158a96 0xff40ed828f00f6 0x3fc36c844b04f2 0x5dc3af86d10de2) (w 0x1340d984c90056 0x1bfc00a8b2f0632 0x171c25a84710ef2 0x15cc328856d0cb6)))) (q (q (q (w 0x2c3a680010a96 0x17c41c340158042 0x4d41d1856b0176 0x13cc277828f0522) (w 0x13c44bd81d311fe 0xac0fb82530db2 0x185c319804d0de2 0x119432885cf0b76)) (q (w 0x1d7c368876d0a96 0x5437f87670ef2 0x2c3a680010016 0x12e449283608017) (w 0x18a431c850b04d6 0x18cc14782910ad6 0x56419f40158ca2 0x2e2c4a8801502c2))) (q (q (w 0x5c081401588ca 0x1ec40698361000a 0x18e4285826d04d6 0xa3c148856b024a) (w 0x194431987ad0ae2 0x5e2ab800a800b 0x5c3b985510015 0xf8c09886268017)) (q (w 0x22ec19482f3086a 0x153c5c740178b3a 0x153c3b84021966a 0x2ae4d588ba8137) (w 0x2ee22783130826 0x251c03f804d0de1 0x113c05d8aad059a 0x2e0c55640bb8122))))))) (q (q (q (q (q (q (w 0x1a4c206831306fe 0x1a8c05d874d084e 0x1eb42fb80930a9e 0x84048804b006e) (w 0x1a7a05dc0010016 0x91a065c397061e 0x15436d8ad7164a 0xe9c3dc824b04b6)) (q (w 0xdfc1e082ef025e 0x1c4067807d081a 0x12644a38413064e 0x2ab41ed8bd7018a) (w 0x171c04983f70196 0x15c432d863d0c0a 0x152c2d387ad0bee 0x84048804b006e))) (q (q (w 0x2ec3d080bb0016 0xb42010c0bb0ee6 0x1bb202ac7c91052 0x1ca049caad0bba) (w 0x2e010854f0016 0x1d32039c8b31559 0xdc3b98557009a 0x1ec4200800b0002)) (q (w 0x402000c0210016 0x1fe41a383210036 0x109c3e8400b80fa 0x2dec03e82ba8043) (w 0x17dc2f584d105b2 0x205dc7ad0bfe 0x600081cf13ee 0xea01ac03502e5)))) (q (q (q (w 0x8a415e40cb8aa6 0x4be1328acc8203 0x4c63d984570f51 0x12144bb83ef09e9) (w 0x4d44bf87f48277 0x51e0c2867a8287 0x59e23b84750915 0x15c410881fb01a5)) (q (w 0x5ce3d68b5b179a 0x15b43d98a470475 0x45c08041858ca2 0x1ec13a82dc8203) (w 0x7cc079411780fe 0x15b43d9823b0066 0x83c0fa41878ca2 0x4fc019823b0472))) (q (q (w 0x40c5ed40138026 0x168c40480190332 0x352019c07b019e 0x16242dd80d10026) (w 0x68e18687b08027 0x182445d80c503a1 0x168c59541ad8f5a 0x72e20988f2838f)) (q (w 0x1cfa09dc3f30275 0xd820e8c6931422 0x18cc279837f14e2 0x2ea433f41db8ca2) (w 0x2c8c47641e1887a 0x7d6037868c83d3 0x2ab438081470df9 0x6460c886da828f))))) (q (q (q (q (w 0x112024c1b30091 0x72436d40458366 0x79e0f386da8393 0x1b6a0a7c14f0db5) (w 0x71436d403d807a 0x10e02186da838b 0x1b6a0a5c14b0db5 0x18b436d41e583ca)) (q (w 0x83e43c86da83f7 0x1b6a108c1b30cad 0x206436d421b9056 0x8964da86da843f) (w 0x70a114c1b305c1 0x272c36d41c38366 0x96e4e286da848f 0x1b6a12fc37b0db5))) (q (q (w 0x206c36d42658f9a 0x9be41786da84db 0x1b6a13ac7d30db5 0x276c36d427986da) (w 0xa860d989208503 0x1b6a15cc8db0db5 0x2b7436d42bb95c6 0xb060d98b46857b)) (q (w 0x2cba162c1b30c89 0x86436d42dd8366 0x80e10186da8433 0x191a170ca2d0db5) (w 0x6cc49a42e58366 0xbce4e386da85df 0x1b6a17dcaa90db5 0x267c36d42fd9362)))) (q (q (q (w 0xa2614486da8607 0x1b6a06ec1b301b9 0xc36d43098fce 0xc365d786da8007) (w 0x1b6a187c4d70db5 0x6cc4844313899e 0xc7647386da862f 0x1b6a190c9bd0db5)) (q (w 0x54c36d432394ea 0xca642e86da82a7 0x1b6a19eca3b0db5 0x259436d43479376) (w 0xd6e25b86da869f 0x1bda1b6ca9b0db5 0x278c36d43718366 0xe0e59986da86f7))) (q (q (w 0x1b6a07ac0f50db5 0x115436d41498292 0xe2650986da870f 0x1b6a1c5c4530db5) (w 0x2a8c36d438d92b2 0x5560aa86da872f 0x1b6a05ec0bd0db5 0x1b8436d439f8d0e)) (q (w 0xed640986da8747 0x1b6a1dbc9410db5 0x54436d412d825a 0xee65b186da82a3) (w 0x1b6a0d9c1b30e9d 0x174c36d43c187fe 0x3e607c86da878f 0x1b6a1e4c8d30db5)))))) (q (q (q (q (q (w 0x61436d416d82da 0x4be09786da830b 0x2ab200ec01d0db5 0x9040a343cb8482) (w 0xf3e5bc8aac828f 0x1ada0a1c2d30285 0x1af42a783e18002 0xf9603283e38002)) (q (w 0x1d8c0fa87fd0725 0xe4e2a783e483eb 0x8e403880a304d9 0x16ec4188ad5026a) (w 0x23042a58b8b03a6 0xf8c02182530726 0x184c15f886687db 0xd4c2b584f105a6))) (q (q (w 0x75c2dd8617051e 0x2e2c1ba803f03aa 0x19bc460854b0ca2 0x1d7c3b384a1027e) (w 0xfb412986ff0da2 0xf941c983e3096a 0xd7c4d587a8857f 0x196c2e3822d01fe)) (q (w 0xbb207fc54b0b76 0x128c4b942ed810e 0xbb4556817115fa 0x67431e828f01fe) (w 0x1d9c460865b1716 0x94c368875f0e3a 0xf8c1c982bf0dfe 0x2ab404081ae81ff)))) (q (q (q (w 0x4fc08982390fb2 0x1d7c3b3866f17a6 0x75c2dd88310e3a 0x23042a58b8b03aa) (w 0xf8c37f80ff0942 0x1d3415f82530726 0x2d5407040ff8726 0x5fa070c09104e2)) (q (w 0x2040708b6504d6 0x128c3ec823900e2 0x4fc2a587f50b76 0x3ac37f875f0ece) (w 0x3fa040c2530796 0x28c17d40e190d6 0x3fe07581070d3a 0x3861c980e10e99))) (q (q (w 0x38607083930ef1 0x13f411a41718aa2 0x1dcc2ab80e082ff 0x4fc3b340e182e2) (w 0x6be2a680e082e3 0x9ae23d847509dd 0xe320d7c1af0ee5 0xbec08342718122)) (q (w 0x94403a83b4857f 0xd1e1b3834685db 0x3860708553035d 0x109c05388730819) (w 0x46c24640a7822a 0x13c4148828f02b2 0x152c2dd8b8b12a2 0x7dc328863304d6))))) (q (q (q (q (w 0xaac367845a822b 0x454129824f049a 0x171c2b9863304d6 0x7dc32d854b0ca2) (w 0x121425a86fb022b 0xa435b415981c2 0x23a401841af81c2 0xbea155c1f70796)) (q (w 0xaac5e7803d04e2 0x5640d78a9701d6 0xaae0a3815884e3 0x174417dc0a30455) (w 0x7f21a9c1f704a6 0x28411d8bdd001e 0x2c14233861105f6 0xd4c367873d070a))) (q (q (w 0xf2c24284b5014e 0x1944319854b0b76 0x9d4082400f83ee 0x7dc12985d100e2) (w 0x564070800f1082 0x3e1558271035e 0x3c070802901dd 0x29e26e800e8143)) (q (w 0x38425a84850229 0x28605080ff014e 0x3e0508557001d 0x2863a388870221) (w 0x8b405081130d8d 0x94c07080290d6e 0x181c55640a1801e 0x7dc11682530142)))) (q (q (q (w 0x28645187710df6 0x215415781b90425 0x46c47280910b7e 0x18cc03884f104d6) (w 0x152c32885d10b76 0x51c05040a783ee 0x3c35b8253014e 0x3fe05080e10052)) (q (w 0x49411d813d0205 0xd9404881790456 0x16ec2b985bf04e6 0x152c156824f049a) (w 0x1b3c3ad81f7014e 0x1adc05080ff0dfa 0x28600780e10052 0xb34196812317ad))) (q (q (w 0x1b443378113155a 0x75441886bd0e9a 0x23042a786d90f1e 0x171c007848504a6) (w 0x384014865b0c7a 0x28207fc0a103be 0x155c05041118a9e 0x29c07740ff81fe)) (q (w 0x1374088877904a6 0x28400780e10052 0x29c35e400f81fe 0x145403488e08143) (w 0xc3c1c4814b0266 0x275c086846d0a9e 0x29e00780e10052 0x16ac0ea828f02bd)))))))) (q (q (q (q (q (q (w 0x94c4608b8b0d96 0x2f5c17a87f481ff 0x2ab407f87470b56 0x4342a7848504a6) (w 0x3c01489d7014e 0x154404d87db01c2 0x7144e1892c8137 0x1454450806301d2)) (q (w 0x1ef411181330746 0x11b412f82b9021a 0x1564111812a814f 0x1252053c46d014e) (w 0x2bf207fc237073a 0x1d343688bd7111a 0x2e2c0ea86ff051e 0x196c12988c10c7a))) (q (q (w 0x29c0868aad090a 0x384007802913ae 0xa604d87790136 0xa407fc0ff0255) (w 0xa600780e10136 0x152c3dc85bb02fd 0x4d424f894e8137 0x1eec236809b0fea)) (q (w 0x384014824104a6 0x21ac3a5409b801e 0x1544014c0290136 0x26c07f80288137) (w 0x1534007c0e1001e 0x26e058826c8053 0x2f72014c0290ee5 0x154c01440e185a6)))) (q (q (q (w 0xe54287400f801e 0xa41b882d08053 0x17602e87628053 0x41a07fc0010d79) (w 0x222c19b4107807a 0xe9c0c9411180e2 0x15341f24115864e 0x41c08880e68247)) (q (w 0x1dca073c0eb001e 0x50c38241118246 0x4964a284a68247 0x2209ec54f0221) (w 0x262a58589004a 0x22ea012c5570221 0x17043fa87a9022a 0x1b64148828f1646))) (q (q (w 0x1d343b3877904a6 0x18f42e3822d0da2 0x154c025813d0cb6 0x45608885570222) (w 0x694073c85b01cd 0x45409e854b0b76 0x1de416680808287 0x50c0d28241027a)) (q (w 0x4442a98115027a 0x5043d44025804a 0xac148828f1646 0x1d343bc82530db2) (w 0x94242822d0da2 0x12c09e865b0b8e 0x39a015c1110aae 0x152c01585bb0aae))))) (q (q (q (q (w 0x362040c3e30222 0x95409b87f502c2 0x95c091829481b3 0x1eb42fb854b0b76) (w 0x15ac1618a3081cf 0xac40f881d50e4a 0xb0c284411590fe 0x15ac30f8639094a)) (q (w 0x36408a8291051e 0x1d341668afd0a52 0x196c31e86d10ebe 0x12c050818104a6) (w 0x4012848504a6 0x2041e58241027a 0x1de4015800f135e 0x154c0888557027a))) (q (q (w 0x3e37680018222 0x960008b011335 0x8fa015c0011335 0x10c015804b810a) (w 0x1dcc2a6802507c2 0x26e042809a8103 0x11ac24b853506b1 0x366083891a8143)) (q (w 0x41e1f085550101 0x154429e84030ef1 0x108c2a585cf14f6 0x10c04080850df6) (w 0x2042aa802b020e 0x41e528883a8103 0x202025c0430095 0x1fec3a641158a9e)))) (q (q (q (w 0x2042ab802b022a 0x3fa08ac0810aa6 0xac02580810a9e 0x12e0408553022a) (w 0x1162012c8a30049 0x106404c81090172 0x15f414982170c1e 0x196c2e387ad0c12)) (q (w 0x26600887e28103 0x942ab802b004a 0x19b40ec81bc804b 0xc1c2e540b9961e) (w 0x60417387f1013a 0x22142498b48813b 0x2141b780b10666 0x9402582dd0632))) (q (q (w 0x7c03640ff87c6 0xeac08c889704ce 0xda40a680e31306 0x1f2c5a485ed00ce) (w 0x25dc04588d10752 0xf8c012854f05ce 0x17cc16f401f81fe 0xd8c04785c70b26)) (q (w 0x76413083eb056e 0x285c241866f0d26 0x1cfc0c68385082a 0x12c19d86d10ebe) (w 0xf8c2a784b5090a 0x105c00f8aad01fe 0x1d341f2802b004a 0x153c3bc83e50a9e)))))) (q (q (q (q (w 0x1124012401f87ca 0x7e1f2802b003e 0x2c44ff85a7058d 0x12c529854b026a) (w 0x941f1846b098e 0x2bc40ec866e80db 0x2c44ff8023007e 0x1b42a7854b010a)) (q (w 0xac1f1801f0096 0x1ce424c823080db 0x240c32d8aad0c7a 0x7c23584850676) (w 0x22e012841700da 0x7c045854f0ed9 0x22e2a7808a811f 0x27455682310e7d))) (q (q (w 0xd5c24c808b0dfe 0x1ea42d3863d0c42 0x23c2a5865b0c9e 0x1214025833b082e) (w 0x27fa045c06d004a 0x28c4b380b90046 0x2042a586a10b4e 0x1bf43ad86cf0e7a)) (q (w 0x7c025806d0116 0x7e4ec802b07c6 0xf8c00f81cb0359 0x5f4479406d804a) (w 0x1dc2040c54f073a 0xf8c040874700da 0x19ba036c01f0056 0x1c1c241824b0942)))) (q (q (q (w 0xf942a781ad142e 0xf8c01580250096 0x276401b806d003e 0x7c2ab88a3003f) (w 0x3ac526869c803f 0x942ab83e4804b 0x41f1801f1336 0x7a012c54d003f)) (q (w 0xf32007c00f0aa6 0x1e4c55684e1058a 0x1ec43378071013e 0x2cd439f8023004e) (w 0x20942b88b150da2 0x3c19d864f0f5a 0x11c416e84b5003e 0x1bec01286b70096))) (q (w 0x13844808054804f 0x19bc038879300e6 0x1cfc22387890046 0x1adc3d68571162a) (w 0x9c01d804b003e 0x13c0250df6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(1,131953946189870),(2,163354645944955315847611964280853858877471),(3,517972787932028935),(4,3948044602131592912907),(5,3724368744993824620565539639631365104503808014),(7,13893058742),(8,136354878382177),(9,8782565639842110285384908540207126),(10,60150000983178433051139969291317952544),(11,60150021250732756120696379191404625952),(14,5111763977948954719372634825564206),(15,16644694202),(16,123709756252274),(18,16980238522),(19,72544220182534120203862048),(20,616565172294882412767006834735),(21,1523894),(23,343045836792525602329555549342773268635679),(24,15032655896),(25,2150190451166623591223145204506647),(26,10551893424771143294983),(29,1966299),(30,87420906364974),(32,138546586124376),(33,113810124955694),(34,86871083442223),(36,113259362508847),(37,13893058606),(38,126456119107681),(39,102816619053134),(40,842273745968218226),(41,63779392733266),(44,1080994218401956027),(46,1080992568865349731),(50,1966239),(53,16107921566),(55,93696215596118192817561625),(60,569518312129322200471960215577),(65,1117024664419754081),(68,1040449725315604622),(70,9150593966938469662752),(73,86447051503471744539418650),(75,70730425570698803507068954),(76,1117025214175903927),(77,986402130129838126),(80,75264266387669292573155374),(83,76171477279255114640408622),(85,9298276029009014521888),(93,2454456319384417372527687511588895),(94,118210050646062),(96,1058466322378367130),(98,12987052816778924843040),(99,8855419025863406247958),(101,2040027),(102,15167873138),(104,1288047087694594070),(105,1288047087694594062),(106,1288047087694561294),(107,1288046537603203086),(108,8264965591725288833057),(109,120410684514446),(110,9335106446426457194543),(111,111829881547431942942285874),(112,109407246106646),(115,8522940745993075220505),(118,792727002435403815),(119,16174530590),(120,409870999954382877),(121,32342455257719094366240774),(122,1116995521522630702),(124,1040432129907769390),(125,10604380193),(126,1135043457753415712),(128,26125624200351757662704620084062555026105867288586),(129,222653386407942),(130,10470162465),(131,8634112174271495790734),(133,224852409663494),(134,1058472920454783090),(136,1966266),(137,118208171581585),(139,193140409412957761349448032266),(144,1612415116274950179),(146,297137347420929252496962289698),(149,1058472921126355058),(150,1085494515131858990),(151,136901479964718),(152,62569216512607793287782422),(153,12081004712),(156,1085481322938507406),(157,1121523315238363278),(162,1040445326933696657),(164,9150517408498549981230),(165,127004935774254),(167,127005875298350),(168,68613440102104832433602606),(169,72844680538322124657705006),(170,8892366574258851520558),(173,1360118426701742121),(174,132503030833198),(178,164379270135814),(179,196819494412326),(181,8264852966543253045274),(182,833264898251276334),(183,69823362131476081516896302),(184,1135033553625931815),(185,2312459631818345799072432349503514),(186,7416487435123968778406),(194,53194765430097064021450774),(195,156547669236452464418905822690118446866454),(196,10994736881380184383498),(197,102815948431406),(200,129205167022126),(201,299613227610234533879222730786),(202,8523219964218478682138),(203,2028377149487147582856308617043978),(207,15100985398),(208,284758551601661215156275036194),(209,1013340154875863066),(210,138553498779681),(211,1823983689890258959),(212,62476170258210127769589112657001414690),(213,14351814606019314769930),(216,1135037413930401981),(217,927842139223859247),(221,842268248410013742),(225,8523413693780991590447),(226,94019452526638),(227,569520121201085634214986334222),(228,96768433111086),(230,96768432914478),(231,15099764767),(232,103372455717911891247030327),(237,66194370739048437453832234),(238,8523409193480704614602),(240,6937153599133337321810194516820023),(241,166029410197518),(242,97318121644078),(243,132503030800430),(244,9298276019116564029472),(245,1282431700738532139905783645206867781380947978),(250,72544035606959706406838319),(252,109412029908202684592807978),(253,103915459821614),(255,1035951070201561121),(257,6936818037214422122542),(258,136903292002418),(260,127008291610783),(261,12282388594),(262,12550824050),(263,93469830922286),(264,128657021952047),(266,3689560502618242146321),(268,1058448729051447342),(269,1085494517078237230),(271,1062978718233223214),(272,103916131229862),(274,1035927981263011886),(275,6288116497256650051988519800659990),(276,1040455772025569327),(279,503677388429974210691872597977407865323554),(280,2332729674414680884921992781348896),(286,2332724721747608004249684594130975),(288,1761313),(289,1008919576832491553),(291,1040428282355720238),(300,131955825270898),(301,8670987648019868377134),(302,25841274978329),(306,1058448727910498350),(309,203417369485362),(310,932332544376094766),(311,1040432130646196270),(316,70730646931632093517832238),(320,8375664084310824402990),(324,8670987630975223283758),(331,1053962723153625202),(334,247606446115881701997610811420),(336,1099006964489142319),(338,139100771688618),(346,238048294338592),(348,1085494518957285422),(349,824251650273296430),(350,842268247806033966),(351,8264862008383767953441),(352,1035946124346056751),(362,8855256858343669751822),(363,1085481321059459118),(365,1053962173465280527),(368,1121523315976249390),(370,1053945129088532527),(373,1035946125889749142),(374,130872344540039350153633817),(375,1053945127477592111),(377,8597218666330316947502),(379,7896026205543435853850),(380,986402131404865678),(382,1058449279075696686),(383,27808651527870649867649038),(384,1040449725315334286),(385,1058448728715903022),(386,1058472920589369458),(388,932333094467485742),(389,481939042305957930),(390,1062978719843835950),(392,119852807495711),(393,9335137998015013806126),(395,1053962723153895471),(397,16912425017),(398,1085494515199189038),(399,74960115971429625296576538),(400,1044962122310950958),(401,1040432681274720302),(404,132503232192558),(405,16174727225),(407,8634071641874446803142),(408,168777316646918),(410,1067469673812541582),(414,1040455770146414638),(415,517972787999858726),(416,123707272192023),(417,436892599731879950),(418,12415631392),(419,1085481320791023662),(420,123155436535866),(423,1058448727104962606),(424,314455304521303788842385416896245351579679),(428,127005942538286),(429,1040432129639333934),(430,1058470170803527726),(432,58830449360938),(435,113809185431598),(437,9187518998432672465041),(438,9298240006267967332398),(443,8302025743848803926161),(444,132505379938449),(445,76170997447703980284264494),(448,255044967754003262176997089294),(449,69823841746828046554710062),(451,716157013214765102),(453,571994192503022838055887429655),(455,517973337956999210),(456,1017933926604423282),(459,74962256293718159294316590),(460,311),(461,14430134386),(462,14698569842),(463,9187559541825710022702),(464,136355885252797),(466,12349530278),(470,9150688560678224183411),(473,9150593986729276547159),(475,1058466321506164782),(476,8671005645374336647214),(477,124258908258418),(478,8892393607402762928297),(479,32342123373969347006685210),(480,72846414752957380297039918),(481,11806974655894640771104),(482,1540279456911376406),(483,581897712522198550910600110126),(484,716158662750642222),(485,704545),(487,12766110732555360362522),(490,2028481148541439834960613202976797),(491,1035951073959657561),(492,19109721485375612037220243545558081558),(494,119303521927200),(495,100954161428939081547038734),(497,16644522142),(499,12987052816778052313120),(500,16711401505),(505,136903627759817),(508,132503030603822),(509,65289926773522866186215450),(512,138550679166999),(514,770178765380444234),(515,1121523314097201198),(516,14765744330),(525,1042420474522404676952757035030),(527,708172733762614003680923615263),(528,8634116675671562698867),(532,1058448727105191982),(534,139103053766856),(537,123709890822301),(539,71946777681972486200700469567958466566),(542,12618009843415447429145),(543,103916131229846),(550,355810211233259542),(552,391843406298734606),(559,470998320466051795553780915749505871372314),(564,175933739204640),(565,15705333875),(566,129208120270962),(567,15705358563),(568,15436898419),(574,1085496717980688557),(575,9298140897931657150551),(577,100615985537169),(579,963857189796503582),(584,26296202859673312393682958),(598,1121523315976560841),(600,102815746965618),(606,846816880043695580120248672326),(609,8707921672962383143112),(610,8154447287109207810198),(616,4243215057748501389391),(623,1135039063399170220),(624,136903762043084),(630,1666451723256750181),(637,15975272211790069760031),(640,136354609979506),(646,6936868843000473018281953585455155),(652,131956429471833),(653,1139531116342476954),(665,129205167038621),(669,355810211233259546),(670,1277980),(677,432),(690,282280554353321082217820389410),(694,3449143),(695,3481903),(696,3514655),(699,9298276030114096889970),(703,120960977617055),(708,3547423),(709,8523287577596651708530),(710,10552501410720838311962),(714,12617998506),(720,1666447868322136114),(721,463901001343385614),(722,819742001720664094),(723,3547439),(724,113254932422687),(733,3547447),(737,1080987069696835665),(743,3547457),(750,10551929453568162258970),(752,118761685950623),(755,842274846687944858),(757,3514703),(758,14161477815),(762,3449175),(763,3514711),(766,1008854148978057239),(767,3514715),(768,1085496717980950733),(772,3514721),(773,396364600662482975),(779,3449191),(780,3481959),(784,3416427),(785,3481963),(793,3449203),(795,8523382168583801094294),(799,1080990919330308294),(805,4026925088),(806,1053962723422486682),(807,416),(808,420),(809,424),(810,1053962723153674399),(813,413),(827,103366643671154),(828,842273746773524594),(842,10604478497),(846,15033663521),(860,7018293144695921463842028973703194),(874,517964540790104090),(876,1441218405239021600),(885,6899906535768945041562),(900,1121523315238363340),(905,517963990832963606),(911,8043744286519219970071),(916,1053965472469172313),(925,16375799922),(954,66524480462880),(955,1080990368231252039),(958,120960977658043),(961,3383583),(968,12617998487),(975,120410080764018),(976,16980508768),(982,428),(984,17594266632214),(985,17594266599438),(986,517972787932479526),(987,104581381609640746623402010),(988,66528238829624),(989,136354475982937),(991,136351656050720),(992,117659959279639),(993,11437526324480443850790),(995,123155906691105),(999,11142297321521979711530),(1004,1396182408629731366),(1009,16175071328),(1010,1139513522008596634),(1012,3416379),(1017,103916399558813),(1018,66527433523256),(1019,8855418993431571333149),(1023,195611453197918226425913270294),(1025,4021732510230617849890),(1027,10588822941716789379103),(1028,463901001410535438),(1030,9150593984536427307062),(1032,8634112177563386011744),(1038,1121520564580032626),(1039,1035928531555762223),(1042,3416411),(1043,1058472920119394418),(1048,138550948626493),(1049,1135041810500395123),(1051,102816686727318),(1053,1053962173465280654),(1054,8670960626971792859293),(1055,103366643867802),(1057,102816753819802),(1062,103366643630194),(1067,1040455773166624934),(1069,16643465271),(1072,1008885487811043375),(1075,13208332681418425950255),(1080,120410617757855),(1082,12550840477),(1083,120960977617083),(1086,13355960682153647882282),(1088,100954161410918086504693774),(1089,986391134678106271),(1096,118211594494102),(1097,120410617782426),(1100,1058466322848104590),(1104,1040455773099507878),(1105,1966305),(1107,134153036587122),(1108,842273747041992818),(1114,124257364795506),(1115,8671010163818981802098),(1117,53332488683552),(1120,66524144861216),(1121,127007620407462),(1122,842274297670320242),(1124,986391685037965471),(1125,225),(1127,76171477238698530483658866),(1128,1040449725517127830),(1132,1085494518957400233),(1137,14497276083),(1144,1117024661197520928),(1146,100949106403997718168084494),(1147,138542156341271),(1148,12987642788329774776352),(1153,9150666051479267893455),(1157,136351656149024),(1160,74962256289203565623631904),(1161,86446867058562757462065183),(1162,9298176929482153582706),(1163,32989040082969),(1164,1008926173902356513),(1172,945838393240854617),(1177,103366643654770),(1180,1121511768352768114),(1183,1378133375638200343),(1187,66194370657973198062354454),(1188,127008761258150),(1189,1121499123700424818),(1192,3758489632),(1194,846779546565034098),(1195,1080894149286420494),(1197,118210050842790),(1198,139100771557490),(1200,124259243876466),(1201,8375664083211111284851),(1204,1044962122311327951),(1205,8265073678116346609697),(1206,9150666024529219026975),(1208,1080983759416959003),(1210,1040449725315268631),(1211,127008090284239),(1213,13208413748962376736809),(1214,10551929453568162258958),(1216,282276625233717865230715060255),(1220,127008023109787),(1224,100616052662426),(1225,131951999328289),(1227,57128644878783260614418486),(1228,16980033590),(1229,1490998),(1230,16644489273),(1233,14315123789751940145186),(1235,14905419600110645796898),(1236,102816485294234),(1238,8634062633025789968498),(1239,128657893703713),(1241,16174530593),(1244,124807925784691),(1252,8855446079351370252320),(1256,16979836958),(1259,1294366),(1262,16711942240),(1264,986391685037899935),(1266,1135011021960126620),(1267,103366643630231),(1268,846779544954421390),(1270,1139513522210095258),(1276,130872971697813208642543630),(1281,1134992874514653275),(1282,1008893738108059706),(1287,1135026963334570077),(1291,1135030266030686301),(1292,120410080772283),(1295,100066161795102),(1298,517972787932512298),(1301,123155906789409),(1305,53330005327897),(1312,7600878300365559554063),(1313,1080983767805583387),(1318,100616052662429),(1322,15033679905),(1323,9298240006267967209642),(1328,1116979574979878942),(1330,8597025012095827361942),(1341,1843224),(1343,1035883993079472151),(1345,11437373169657520111647),(1349,118209782366374),(1352,126454441230369),(1356,1139513520800653469),(1359,118210050850999),(1366,1753174),(1368,120409074098346),(1380,123323642009937538569273382),(1384,9298001285247925452954),(1385,1441254696504721440),(1386,96768164479022),(1387,136355549462585),(1391,10551893420373096783894),(1396,1080990366620311591),(1399,1117015863494377505),(1401,9150404802557564420126),(1409,1117005969499996217),(1412,1080977170870165519),(1413,108203104088588605979025455),(1414,1085494518957351078),(1417,1080992565912002603),(1424,106394770402106483938172960),(1425,138555108892761),(1428,10551893412126692392977),(1432,284753715345052498618726211606),(1434,1135026965347295259),(1435,74962256293718162583183510),(1448,287),(1456,1053962723153895575),(1463,9150638968851158327395),(1468,12765664863547799822362),(1476,391843406298734618),(1477,4026990624),(1479,1080983769818849307),(1488,1058466322848489614),(1505,136350045511710),(1506,16979836961),(1507,15100788766),(1508,10603470878),(1515,544988887064903712),(1518,47834259308566),(1522,136350046027809),(1524,16107421729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b45d081450089 0x11201bc3190812 0x1c2409d831506d6 0x1a3403b8b30808b) (w 0x1bec35b87390a32 0x12c01b8045155a 0x1cfa022c027003e 0x1d1c368875f06a2)) (q (w 0xec0228027001e 0xa2022c6b70df6 0x9c022846d095a 0x7c2aa801f0096) (w 0x9e00f855514aa 0x540ad800504ed 0x2c4c3b4805d171e 0x169c36587550ec6))) (q (q (w 0x193c2a587e90c42 0x12c013801f0a3e 0x1635b803b0df6 0x9459a81730ed1) (w 0x401d86cb0df6 0x1adc00280270096 0x7ac06783d8800b 0x1d541a88738802b)) (q (w 0x1b2c37d87470076 0x5cc01d8b8e804b 0x1b2c01286fb0ed2 0x9c002804b0002) (w 0x7c2aa86b7001e 0x154c00f855514aa 0x812002c065003e 0x154c002400f8736)))) (q (q (q (w 0x154c1f14005803e 0xc6c5c5401f8222 0x7c2a784831062 0x153c3bc81110056) (w 0x140f440258222 0x1d3401281110a9e 0x4442ab81110a9e 0x4526899a800b)) (q (w 0x155c34e80eb003e 0x1a22000c0050222 0x1633f865911ea 0x608885530001) (w 0x200fc7bb128d 0xc643cf402584d2 0xc00040278002 0xd7423880268007))) (q (q (w 0x2013c0010632 0xa644014029869e 0x1b6414d8361064a 0x1da402e897b071e) (w 0x1b2c3b187710d3e 0x186432d85c70dda 0xa34485402b8ca6 0x2894062876a808b)) (q (w 0x1a443b83070826 0x1efa025c0011432 0x2b5c569405583a6 0x4515865b0b8e) (w 0xa2c034864c80db 0x80400040738002 0x20614f800080ef 0x2045c18f0001))))) (q (q (q (q (w 0x834000408f8322 0x27e05a8000813b 0x2051c0ad0001 0x9fc00040ad8166) (w 0x29605280008163 0x2057c0af0001 0xa0c00040a98152 0x2d614380008167)) (q (w 0x205cc2850001 0xa2c00040ff854e 0x44601281888213 0x208ac18b0001) (w 0xa8c000411984f6 0x4de13e80008247 0x209ec6790001 0x87c00041418422))) (q (q (w 0x5164cb80008287 0x20a3c8770001 0x165400041598962 0x57e40e800082b7) (w 0x28120b9c9e10001 0x96c0004179804a 0x5fe453800082fb 0x20c0c025127d)) (q (w 0x6ec000418984ca 0x63642180008317 0x20c7c8cf0001 0x1bac000419193ce) (w 0x6be3c88000835b 0x20dcc8c50001 0x27b400041bb9432 0x77e48a80008397)))) (q (q (q (w 0x20f4c2810001 0x21d400041eb8542 0x7de012829c83e3 0x20fec2bd0001) (w 0x2a7c00042018582 0x84641f8000841b 0x2109c2190001 0x2b4c00042179266)) (q (w 0x80e10180008433 0x210fcad10001 0xbbc000422385ca 0x8b64ad80008457) (w 0x211bc8a90001 0xbf4000423f906e 0x93e18180008497 0x212ac2890001))) (q (q (w 0x374000425796c2 0x96e4a5800081bb 0xd2212fc7f30001 0xc340004265804a) (w 0x9a6189800084cf 0x2138c9550001 0xf0c0004273862e 0x16602c800084eb)) (q (w 0x213bc77d0001 0x54c000404f809e 0x9ee2f3800082a7 0x213ec9e90001) (w 0x11f4000405180a2 0xa06464800084ff 0x2141c2a50001 0x258400042858b16)))))) (q (q (q (q (q (w 0xa265328000850f 0x2145c9630001 0xdb4000428f9562 0xa4e1bd80008523) (w 0x214ac8b50001 0xe0c00042998a02 0xa764d480008537 0x207ac0f50001)) (q (w 0x2a6400041498292 0xa864418000853f 0x2151c95d0001 0x2134000415582aa) (w 0x2f605e8000854b 0x20b7c16f0001 0xe7c00042a7907a 0xab61db80008557))) (q (q (w 0x2103c2070001 0xee4000415182a2 0xac62148000855f 0x260215bc025086d) (w 0x107c00042bd804a 0xb0e29980008583 0x2162c3c70001 0x19dc000425984b2)) (q (w 0x63f28000858f 0x1592019c0250065 0x9400942cd804a 0x9610781328027) (w 0x3b20c5c29d0316 0x1fc4be823b0046 0x3b637685bb0b12 0x1ada107c09f0211)))) (q (q (q (w 0x152c2c4802301a6 0xb4602280b88477 0x12c3b242dd813e 0x196c45d860507b6) (w 0x2ab403481470826 0x61603f81848097 0x2ab402586e50d5e 0x51c4498329098a)) (q (w 0x18403480770376 0x2c40f781770076 0x12e04782dd0232 0x76e3a2881103b5) (w 0x27216fcb6f0ec9 0x15a025c2dd0096 0x15e15480c3017e 0x15c1bc842b0525))) (q (q (w 0x4cc0a381c902d2 0xa7402380690652 0x83c04f82b10496 0xec0aa847104d2) (w 0x83a023c0270096 0x11e0258047013a 0x224c179834b0781 0xca409980250822)) (q (w 0x1cc14e810900d2 0x12c01d809f02aa 0x960658a55008e 0x11e116827b0419) (w 0x604004807d0661 0x199c39087b31716 0x1b143a2881103b6 0x8c07a804d0d5e))))) (q (q (q (q (w 0xcec027834715aa 0x251c13240098aa6 0x2ab411f87bb00e2 0xa340bb800904f6) (w 0xa3c08a80470422 0x9401d8553055a 0x97c1b382ba8013 0x8440048a2b0f8e)) (q (w 0x1f1c3254009804a 0xa3400481d307f2 0x2601d80250422 0x84414683450bd9) (w 0x2954023c2ad0c9a 0x2604f80250012 0x11c4125854104cd 0xce4064802a804b))) (q (q (w 0x22ec209854900b2 0x238c1d683d30e8e 0x46403b806100b6 0x12e012817705a2) (w 0x1adc011897d0dd9 0x16240258aad020e 0x12e00480250a96 0x9043e38367020d)) (q (w 0x9600480250096 0x9405a80ff00d9 0x12e07f802a804b 0x2ab437681850d6d) (w 0x7bc0c8806905d6 0x5f40bb804b0172 0x154004802508e2 0x7fc0fc89188097)))) (q (q (q (w 0x5dc02589af0486 0x940be86530c46 0xaca012c00908e2 0xa3407f8a2b15ae) (w 0x152c2e78025016a 0x12e36c86ec804b 0x2e2012c0250ab1 0x5141ea405583de)) (q (w 0x1afc37386e30d2e 0xa3407f86d915e6 0x2ab202bc54b0b9e 0x1bb456b825909f6) (w 0x28aa02cc54b0d6e 0x156401280590546 0x5dc054802a804b 0x1632015c025011e))) (q (q (w 0x16635b86ed04b2 0x942a585890122 0xb4c16d402b8056 0x23c03f860b01ae) (w 0x266c57786b707b6 0x152c2c4802b0796 0xae01280910012 0x52402bc05702b5)) (q (w 0xae01580090ee6 0xaa02dc09d0165 0x7e438c402b9326 0x23c3b487630e72) (w 0x24329862302ee 0x15c3b8406d8056 0x15e3b9800900da 0x15c2a5858900b1))))))) (q (q (q (q (q (q (w 0x2f2202bc0250122 0x90c1ed82d90c16 0x266c1e58aef03fe 0x5aa015c02b00ae) (w 0xac01286e50122 0x1624049402594aa 0x1534012402b8a96 0x8c15840258ee6)) (q (w 0x23dc06880d50122 0x94c13a85c70f06 0x942a7808f0292 0x1af4012854f0de2) (w 0x942a980250a9e 0x15c16b87c680af 0x5f202bc08f004a 0x173c13a405988e2))) (q (q (w 0x1bc43bc854b04a6 0x942a980250a9e 0x28ac054802880db 0x2402b805900da) (w 0x1b62a7802480af 0x46c3dc821d03ed 0x55c13587d91252 0x2e409981ef00d2)) (q (w 0x16ec05b80a903e2 0x67412986510c66 0x1b6414681af1182 0x5a039c54b0b9e) (w 0x1d9c232838f08f2 0x194c3118a0f0eda 0x230436c819d00e6 0x5542a585cf02ee)))) (q (q (q (w 0x5c1298218802f 0x943bc854b0b9e 0x1bc4004805700da 0x314556401780da) (w 0xa3410b8a0f050e 0x18142a585cf0db2 0x1b423787790cb6 0x1bc400b800900ae)) (q (w 0x1d34012855300da 0xa004ca5500da 0x5e00480110fc6 0xe92012c3db0479) (w 0x4540e2813304c6 0x154c0014057825e 0x26004801700db 0x15fc07180bf0525))) (q (q (w 0x92c03480610a82 0x2b412a824f04ce 0x1ce2a7803a802f 0x9b403880ad003d) (w 0x2405e80ad155a 0x1bc41ed81e0803f 0xdfc06d85f501ea 0x1cc00f864d0ca2)) (q (w 0x2f400b80ad155a 0x101200fc00908e2 0xa340dd8173060e 0x7c3a18745011a) (w 0x7e0048471002e 0x7c07583090ca9 0x2423880ad002e 0x16402182ae802f))))) (q (q (q (q (w 0x16620c86d4803f 0x2f400b801f04f1 0x134438c40738012 0x1dc41ed87390ec6) (w 0x1f605e8aad0a9e 0x2ab403e81d10de1 0x1f605e86510bea 0xb6406f83850a19)) (q (w 0x1d0c39887450e1e 0x17d4319807d0dca 0x7c55680730ca2 0x5e00480bd002e) (w 0x5c00480af0051 0x11bc00b8298803f 0xa7c34e4017803e 0x3ac15f401f81d6))) (q (q (w 0x2b404d804680e7 0x1c4a023c0170012 0x5e413680710f76 0x13c00887310e42) (w 0x14a03ec0bd0676 0xe1426884890a42 0x194c14a84650c32 0xb64398846f0e8a)) (q (w 0x84a029c7210e86 0x1d2c387805302f2 0x2f4023807d0022 0x362023c0170012) (w 0x2400b804701d6 0x1ca443e83d6802f 0x2ab432989470c46 0x89403081770776)))) (q (q (q (w 0x1c4013846f017a 0x18c02182f9060e 0x9e00480ad04da 0x10342a3855314ad) (w 0x11c4034825504ce 0x23c014824f0496 0xa600480ad002e 0x8c4cd843d0009)) (q (w 0x95c1bf80db070e 0x17ac0568aad0c9a 0x2405e87ad0bee 0x5a002c0270052) (w 0x16002802793ba 0x2f402182b1020d 0x22ec1e48a028053 0x23e428c85c30e72))) (q (q (w 0x196c30285530a9a 0x2f455680170052 0x2722014c0050012 0x5c2a9854d142e) (w 0xa40528005017a 0x2403980270012 0x5a002c009015e 0x1ada002c00500da)) (q (w 0x11405a400985aa 0x155c4518004802f 0x8c0044005800a 0xadc01a8b028013) (w 0x9e03f85bb1506 0x15c4556897d033d 0x28c34a40298f5a 0x11e0f280fa806b)))))) (q (q (q (q (q (w 0x2f72029c46915a9 0xecc406838500fe 0x1eb42fb8aad097a 0x242e7805280db) (w 0x23c2029caad0a96 0x14a03ec0b9051a 0x1562029c28d04b2 0x1f434a80011146)) (q (w 0xb4c28d806c80fb 0x154424e89490d6e 0x1a4047846b1206 0x1f403b81330296) (w 0x1ada036c005022a 0x240c1cb80230052 0x1b42ac808f08d6 0x45403b81330296))) (q (q (w 0x2c0a014c00500fa 0xb4c1e987f507be 0x238c24f802301ea 0x22841908397093a) (w 0x1dc32681330296 0x11ac08a800500d2 0xa404787ad0bd6 0x1f404e8be900fa)) (q (w 0xa0c14e81328053 0xa3402580f480db 0x173c01480b50316 0x48c34a404b8a96) (w 0xa405a829d0266 0x11c123407d8096 0xa4002804b00fa 0x215c0e2883a8053)))) (q (q (q (w 0x1bc2023c08f05ce 0x12e14687790eea 0x1f6014854f0172 0x23639f80250e99) (w 0x24e368875f0d7a 0x11ac15c80770265 0x1f408a80050052 0x7c4099409b811e)) (q (w 0x26c2ab8a2b0572 0x14047811508d6 0x12c05a409b8052 0x1b92025c31d00da) (w 0x1b9c35f8aad004a 0x1402580288167 0x155c0d2404b8136 0x26c18e806d0096))) (q (q (w 0x1392025c029000a 0xc2c188406d8362 0x15dc2d4829708c6 0x1f1c0408bc9003a) (w 0x1f40758695135e 0x5dc047809d0172 0xa4025854f0aae 0x8c200ec04b02b2)) (q (w 0x1b9c37186e5101a 0x12142a88aad1712 0xa623589030676 0x24401484870d4d) (w 0x23c235809f1206 0x1aea014c005003a 0xbdc35e404b863e 0x2ab4025802900fb))))) (q (q (q (q (w 0x23c23580051206 0x72014c01d0122 0x68c3a3404b813e 0xf4c4cd87f70d6e) (w 0x2a4033853d079a 0x12c00e809100be 0x2ab422f86b88103 0x15c42ff804b0102)) (q (w 0x7404880290f5a 0x2a434a4029811e 0xa600e80290103 0xe2c34b80590dc9) (w 0x16655687b100fe 0xeca04dc54f0051 0x160c20d882516f2 0x2762ee807f0b02))) (q (q (w 0x27437780b30dc5 0x155c35e8aad142e 0x1402380a90136 0x23c235801d0122) (w 0x25a023c04b0052 0x19c50b83cd07ba 0x2442ab805f0152 0x12c014808f003a)) (q (w 0x1de2023c09b008e 0x1ec424340938126 0x1de4049819f0f82 0x12c04d8047155a) (w 0x28aa023c01d0122 0xa402385570152 0x1fdc3d04029803a 0x19c29e83cd07a6)))) (q (q (q (w 0x7409b821700be 0x1ada023c04b0052 0x12e55686ed1712 0x11e00e8091008e) (w 0x1adc2a582ed0de1 0xf44249855914f6 0x74066805f00ce 0x12c0238029000a)) (q (w 0xfd2023c01d0122 0x5fc44883cd0762 0x7409b805f00ce 0x1f401480470aae) (w 0x7404880470a9e 0x11c10b8694808f 0xa600e81370052 0x11e02f806707a1))) (q (q (w 0x152c2e78ad70431 0x56a03ec54f0052 0x3d43788775051a 0xa603e8029039a) (w 0x1f401481d301f9 0xa4040801c8053 0xb2c1d0873a803b 0x634099828505d2)) (q (w 0xcec0dc813d04e2 0x82c5458115009e 0xc00e4029829e 0xa2411081ae8007) (w 0x11ac46c84970266 0xc0a7808f022a 0x2c3203ec005003a 0x54c0ae832303d2)))))))) (q (q (q (q (q (q (q (w 0xc0a7807d0392 0xa203ec005003a 0xd640c7829b06b6 0xc2a7807d0416) (w 0xfea001c005003a 0x1fdc39c83d3012a 0x16200ec6b70e8e 0x285c35b801d12e2)) (q (w 0x15540f8853d00d6 0xb8409980770396 0x14001808f08d6 0x7c45154029822a) (w 0x11ac17081330aaa 0xc08a8005011e 0x1ae04f80298052 0x285c00e80590d79))) (q (q (w 0x153403580a90a7a 0xa42aa80b10122 0x155452a8003000a 0x24556401d8006) (w 0x62c03080690c6e 0x2600e80050212 0x101c09981230169 0xad42fc402985ce)) (q (w 0x20cc29c83d3097a 0x74c0a184df059e 0x12bc12382d3069a 0xa3412f81e9080e) (w 0xaac158824b0586 0x3b42a540598a9a 0xcf412f80b480d7 0x2ab402c807788d6)))) (q (q (q (w 0x7400280030052 0x201c16040298012 0xe1404a82fe80b3 0x16635b80590dc6) (w 0x23440e48aad026a 0x18401189e5142e 0x155429e81ef00d2 0x153412782b10496)) (q (w 0x2400e80050006 0xb9c31f407d8052 0x206235800512ee 0x1adc0f789e500d5) (w 0x2ab42a68109016a 0x1f400e80030102 0xa600e829d0052 0x1dc16182c50265))) (q (q (w 0xa4004801d000a 0xf4402c8aac8053 0x285c0e481351372 0x155429e802313ca) (w 0x92c0f7806900c2 0x1534148824f0562 0xa4004801d0006 0x8c52180d280b3)) (q (w 0x1eb42b8813303f6 0xa405a806b8d6e 0x74002846b067a 0x7414e800900b2) (w 0x1af42ee819e8013 0x1b5401586ac803b 0x15c400e8aad142e 0x27c4c48aad0f5a))))) (q (q (q (q (w 0x14001854d0152 0x11a00ec0090122 0x34c01181891372 0xa604887ad0ae2) (w 0xa441283cf0e3d 0x24435b864f0f62 0x15342aa8a170522 0x17fc50b87b68053)) (q (w 0x1ec403a8a7b0f5a 0xa437886bd0122 0x2400e809f0152 0xa004c0030a9a) (w 0xa92004c00907d2 0x4cc0a5800900a6 0x19ba00ec005022a 0x15c403f871d1652))) (q (q (w 0xa635b87ad0dda 0x76004801d02b1 0x101c04882e70095 0x5d2015c0050006) (w 0x2ab4174802903ca 0x5fc49c852d079a 0x4dc2a6805f00ce 0x52c00184070162)) (q (w 0x4cc004802b000a 0x16a014c01d022a 0x1ac0ad402b8552 0x2a40158127013e) (w 0xa400e80030a9a 0x31a00ecbe90012 0x3c1ce86b70f82 0x57c0948151040a)))) (q (q (q (w 0x96c0048003003a 0x29540048003003a 0xc2a980030aaa 0x92c0d689e48013) (w 0x4bc0e480a1049e 0x5b402b82370a9a 0xc0a783a504c6 0x8ea007c009000a)) (q (w 0x5b4007809107d2 0x53c00183a504c6 0x4ca007c0050012 0x15c0e4800f02ba) (w 0x4bc1d2826302da 0x140018009029e 0x7f2004c0af0007 0x48c082400f807a))) (q (q (w 0x194001401d816a 0x5bc08a80168053 0x3c2a9801d017a 0x140b781150012) (w 0x3e0148003017a 0xb24461806d058d 0x79c10d804305d2 0x4cc0a5812d0956)) (q (w 0x154c05380bd022a 0xc002800f0a9e 0x2bc0ac40178052 0x5e0078003002e) (w 0x5c09480450405 0x1cc014800f0aa6 0x2bc01480030aae 0x10c210400f8006)))))) (q (q (q (q (q (w 0x454004826f0426 0x53c00180bd02de 0x3c07c8005001e 0x1ada001c0050006) (w 0x2a0a002c00312da 0x266c35b8ae915ae 0x19442b680050796 0xcc06940058006)) (q (w 0x153400240098f66 0x7cc1268234800b 0x160028772801f 0x1b243a881a7134d) (w 0x6841aa86c2802f 0x1ed41b082d3060e 0x8c01c801708ca 0x194c2b785a30f9e))) (q (q (w 0x5e328856d001e 0x75c19f847701e5 0x1ecc404800900f6 0x15b400787ad0ae2) (w 0x8ba00ec11d0ca2 0x23040cd875b05be 0x740da89510c96 0x194c30c8017023a)) (q (w 0x1200bc6510c66 0x6ac4d1401d8a9e 0x240078239005a 0x1b443af82531182) (w 0x15b43d685710ef2 0x22014c13f0ca2 0x15bc3d6857103c6 0x6ac11c40098ca6)))) (q (q (q (w 0x1b0c00788c11346 0x19442b68b030e22 0xa015c02d0072 0x1d9c25a801d0052) (w 0x1543ec4033803a 0x2e2c328828d0ada 0x1acc35d85a5027e 0x7437880030066)) (q (w 0x5ec0cb81868067 0x1ed44bd81a10306 0x1b443af876d08ca 0x4fc3e186530c32) (w 0x2b2201ec6510ada 0x1ec0b081830216 0x122c3d988090b46 0x10e3298619027e))) (q (q (w 0x8c01c81390e35 0x219c021866d05a6 0x1b3c16f876b042a 0x194c30c803d0eb6) (w 0x1af40018767007b 0x7400280330de2 0x5840bd8124803b 0x72019c8090b46)) (q (w 0x144d980050aa6 0x761788116800b 0x1dcc021c54d12d9 0x6f2023c0030d6e) (w 0x442025c6530ade 0xa200cc01902ca 0x1d9c00184b50aa6 0x130a014c6f10d7a))))) (q (q (q (q (w 0x13841f78315066a 0x25b41f98067079a 0x34c01187b100e2 0x1eb42b885dd155a) (w 0x34c58480030122 0x15c4002809108e2 0x1adc00180290f5a 0xa601486ed0052)) (q (w 0xc014854f0085 0x1ec2014c02913a2 0x122a021c09114fe 0x1b2c02e8867003a) (w 0x7609f86530c32 0xa402185530079 0x10c00e80050006 0x14ec3d880d3005a))) (q (q (w 0x1eb42b880050122 0x7635e80030052 0x5a01ec1a10f69 0x1d4344813f0a9a) (w 0x5e00180910f62 0x6d44a8816301e5 0x194430b8b0b000e 0x16ec09f800f007a)) (q (w 0x3408140078a96 0x269c01982530472 0x169c0078007037e 0xf40c1854b0b76) (w 0x194430b8b0b05e2 0x1ac435a813f0f6a 0x7400b86b30d4a 0x160148003000a)))) (q (q (q (w 0x1600286f11332 0x1c455683010e31 0xe401187b10bba 0x2302003c54b0b12) (w 0xe438d802b036e 0x3e0db8238801b 0x2ab200bc1c30005 0x153c4b6401d88a2)) (q (w 0xa62a689d10006 0x1efc007c5bb001d 0x62015c85b0a96 0x660df81c10332) (w 0xce0018b0912ad 0x3401ec8f70f65 0xc01480330aa6 0xce01486bc801b))) (q (q (w 0x8cc00c400d801a 0x2344231837f09e6 0x34c3658aad002e 0x18cc038807f00f6) (w 0x19443d985710b4e 0x12d400187ad0a96 0x11ac00b801c8033 0x4ec01540198032)) (q (w 0x8c002800d0006 0xf642aa8746803b 0x74556873912da 0x24406786cb1132) (w 0xcec2428003000e 0x1400680190046 0x8a41c280e08087 0x2ab4067803b0e72))))))) (q (q (q (q (q (q (w 0x10c2358017000e 0x1400680030032 0x5e014803c800f 0x3400289750039) (w 0xac00140058046 0x14556807f0aa6 0x1bc40198007002e 0x81c00040058052)) (q (w 0x3c40ca869f0122 0x1400187190e72 0x9439c40018076 0x1dca003c7470ee2) (w 0x27e422640018002 0x4ca006c0390a96 0x4240c6814d0116 0x1ada00bc2450492))) (q (q (w 0x80400240018002 0x40200cc0010006 0x22041a180d30036 0x1c643a3872b0ec6) (w 0x17ac36587551612 0x400187ad0ae2 0x2a00dc5550032 0x1cac3b180bb0eee)) (q (w 0x113429d87550ee2 0x1c643d685eb0072 0xc00c801b0d96 0x635b8001096a) (w 0x1c6429d809101b9 0x1dcc00080050006 0x2e2a980018d6e 0x2c8c34982610351)))) (q (q (q (w 0x1d343bc83e70ef2 0x1eb4304854f090a 0x169c0f1865b0c7a 0x340ea80390a96) (w 0x14000800b0006 0x153c38e80010aae 0x155c04c400d8002 0x340058001000a)) (q (w 0x1af42a780008017 0x154c3b940018016 0x1d1c00a87388017 0x2e2a6800a801b) (w 0x234423181ef0b41 0x156200acb37002e 0xc6401b840903ba 0x1b2c00340198006))) (q (q (w 0x2ab400c84ed1146 0x1c40698091002a 0x19443d985710c66 0x4002800b0f5a) (w 0x1b2c451800c800f 0x194400c863309da 0x8c0168089155a 0x2c19d8003000e)) (q (w 0x1e0008005090a 0x5600182070445 0x1eb42b880d30122 0x6e04f80148033) (w 0xcec55685510019 0x18cc276802d0d96 0x64001801b0ca2 0x1dcc242846b1206))))) (q (q (q (q (w 0x2c0028001000e 0x361008002800f 0x1c04188a30e8d 0x5a003c0050016) (w 0x4c403882071312 0xb9c2ab854f0e9a 0x9ea00bc97707a6 0x22c1228249013e)) (q (w 0x66489828f040e 0x763bc86d10119 0x5c556801909da 0x1eb432885710c66) (w 0x10200bc5570a9e 0x127c3bc897707a6 0x5c235854f12d2 0x13b400e872e8033))) (q (q (w 0x762ab86510c66 0x5c2a780190036 0x4003800b000a 0xc489881e802f) (w 0x153c00e4019840e 0x1eb42b88019003b 0x40058017001a 0x32000c007000a)) (q (w 0x72006c005002e 0x1c000800d0036 0x1adc000c00b000a 0x2fa4000c00101de) (w 0x144d98000800b 0x1619784608003 0x392003c1ed09c9 0x8c025400d8092)))) (q (q (q (w 0xa3405a827d02ee 0x7c00040178c96 0x6e052869c8033 0x154c00ec0650001) (w 0x44c50b80aa803f 0x963d686091642 0x153c3a682090a9e 0x10e41d785e08053)) (q (w 0x153c01282770c02 0x940a082ea804b 0x44c0148471010e 0x21c07487e30092) (w 0xa62a7801c804b 0x15fc14680690501 0x22ec2e784130566 0x943dd899d0a96))) (q (q (w 0xc000801f003a 0xac2a7847e8057 0x7401287bb155a 0x1f8c0018001003e) (w 0x1eec23f4025803a 0x153c10f402b955a 0x84404281b3087e 0x740008003040e)) (q (w 0x1140d74025804a 0x76401f866e805b 0x7c016801701d2 0x9400080030052) (w 0x7e0428000802f 0x2364025801110c1 0x5dc04581330516 0x8c01f843f0212)))))) (q (q (q (q (q (w 0x7c0748211040e 0x7400080030aa6 0x2bc00b8025002a 0x1c09940118002) (w 0x3040f8837d0952 0x1a74438808b097e 0x3403080630542 0x3ac071801d0006)) (q (w 0xaa003c0010022 0x154c00882410032 0x3ac4c88007003a 0xef2003c0010022) (w 0x21c406084bf06fa 0x71c03c401783da 0xc40f88133002e 0x2144cd80630d3a))) (q (q (w 0x34030810902ee 0xc003847104fe 0x39401183cb003a 0x400880eb01c6) (w 0x642a9802a800f 0x9040038273003a 0x3ac4c880030022 0x400d80010022)) (q (w 0x3ac4b540078022 0x44003800d8036 0xa1a000c8cb0002 0xc488800788da) (w 0x460008a550a9a 0x16240138a4101a9 0x4d416983c50bf2 0x11b44eb88b70452)))) (q (q (q (w 0x5e55680010006 0x2c243768ae90921 0x5c52a899d0d6e 0x4455687c10f76) (w 0x153c52a854d0006 0x11b414c40118aa2 0xe043b140198002 0x2c243a3868d0e56)) (q (w 0xc52a82590d6e 0x14200dc001009e 0x2b7c06980710122 0xe4000804f0006) (w 0x76000804f0006 0x153c00c85510035 0x72008c54d0022 0x94436f401b96a2))) (q (q (w 0x443b9401f8cfe 0x5a012c5530047 0x1f0452a80250f76 0xa00bc001000e) (w 0x275c38c8025889a 0xe441828376804f 0x3ec0518427054e 0x4ac23680eb0d2a)) (q (w 0x155c01340298002 0x1c3e080170052 0x412c40078002 0x1bc40b887fe802f) (w 0x1d40048688804f 0x9c01c899b0006 0x152a004c4b50006 0x1b7c38a80750026))))) (q (q (q (q (w 0xc00080090cfe 0x295400b832b0d7a 0x1b7a004c011000e 0xc0008027057a) (w 0x9450f40138d7a 0x2ab43e08013003e 0x1c0088a550012 0x1ffc2ab8ae88013)) (q (w 0x4e0018341033e 0x2400985570e31 0x4e00886bd000e 0x2400985551339) (w 0x2f942ab81f48027 0x4c1e5899b0aaa 0x1e00180070012 0x11b441381df0bd9))) (q (q (w 0x1aea004c0010416 0x2435b8553009a 0x1c52a801b0d5e 0x155c01140078022) (w 0x153c00b4007800e 0x942a787188023 0x4e52a80110f82 0x1c7400184010899)) (q (w 0xaf2009c01314aa 0x422686df003e 0x5e55687c10006 0x962009c01313ad) (w 0x4c00dc0010aae 0x2f1c00981cf002e 0x744e840138026 0x4c52a87ad0ae2)))) (q (q (q (w 0x1eb42b8801d0d7a 0x6c00bca550026 0x13c29d80028037 0xefc341401d8002) (w 0xf2c07b80350d16 0x40278003003a 0x1c00980150122 0x562aa80168027)) (q (w 0x29843dc850303d5 0x1aac00a86bb1786 0xc003801b0026 0x29411540078002) (w 0x4e00080030d3a 0xb3200ac065000d 0x4fc11a811f02ce 0x97448b81d50ece))) (q (q (w 0x400182511466 0x185c2a585bb0482 0x154c00a40178ca2 0x76000810c8037) (w 0x153c00e80170d25 0x5e2a7874d1336 0x22ea00ec0ad1359 0x2c840898a0f1646)) (q (w 0x1d3432d86050482 0x5c000854f003a 0x5e00380150036 0x1d9a00ec54f0029) (w 0xe9c10e81210326 0x3140ea871d064e 0x1d345eb87b90fea 0x18143bc8b8b12a2))))))))) (q (q (q (q (w 0xc32886170cb6 0x17f40878226803f 0x26742a7801f0062 0x152c2dd87bb155a) (w 0x5400d80170032 0x1a4a00cc99b0006 0x153c00f877901ce 0x1eec00c80131336)) (q (w 0x6c4ce8017155a 0x228c009c007002a 0x88a009c0130aae 0x41058003015e) (w 0x24042881e802b 0x5400080030416 0x1e0098007003a 0x2ab437682bd0d6d))) (q (q (w 0x442a6899d0006 0x4003833b009e 0x11a004cbc50a9e 0x4003833b009e) (w 0x3c3d940118aa6 0x1bc4001854b12a2 0x13c008899d0012 0x100400080070676)) (q (w 0x1c19d804f0012 0x3e00486bd0002 0x10ca008c0010041 0xbc230800505c6) (w 0x2401480110aae 0x266c34a83cb01d6 0x15544ce80fb06e6 0x1c19d804f14aa)))) (q (q (q (w 0x2a0a002c00f0002 0x14548813f0732 0x26744cd83cb0006 0x13c0078a550aaa) (w 0x1600080070676 0x39c548839900dd 0x2f94002867314c2 0xf2c52a899b0aaa)) (q (w 0xcec0278003001e 0xb1a001c001000e 0x26740008b8b051a 0x2c000833b009e) (w 0x32000c0070006 0x1c00180011196 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539080 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1267 73),(R Z2299 u61 61),Z3745⟩,⟨Z532,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3929 u76 76)⟩,⟨(R u32 Z789 32),(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4081⟩,⟨Z1038,Z2065,Z3462,Z1038⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1319 82),Z2356,Z3803⟩,⟨Z638,Z1533,Z2655,Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3085,Z4115⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3536,(R u18 Z1089 18)⟩⟩,⟨⟨Z336,(R Z1388 u95 95),(R u63 Z2392 63),Z3861⟩,⟨Z716,(R u34 Z1719 34),Z2745,Z3985⟩,⟨Z936,(R Z1979 u55 55),(R u128 Z3218 128),Z4134⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3596,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1413 32),(R Z2483 u111 111),Z3906⟩,⟨(R Z772 u111 111),Z1777,(R u128 Z2900 128),Z4039⟩,⟨(R u18 Z983 18),Z2026,Z3321,(R Z4152 u62 62)⟩,⟨Z1211,Z2233,Z3651,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨(R u73 Z554 73),(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),(R Z3934 u76 76)⟩,⟨(R u32 Z793 32),Z1854,(R Z2990 u62 62),(R Z4101 u62 62)⟩,⟨Z1048,(R Z2088 u9 9),Z3467,Z1048⟩⟩,⟨⟨Z309,(R u82 Z1331 82),Z2361,Z3817⟩,⟨(R u73 Z650 73),(R Z1552 u96 96),Z2679,Z3969⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),Z4119⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3546,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3875⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨Z948,Z1985,(R Z3228 u125 125),Z4138⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3616,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1447,Z2512,Z3910⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),Z2920,Z4044⟩,⟨(R u82 Z999 82),Z2040,Z3327,(R Z4158 u56 56)⟩,⟨Z1218,Z2241,Z3684,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z618,(R u32 Z1502 32),Z2630,(R Z3938 u76 76)⟩,⟨(R u32 Z797 32),Z1877,Z2995,Z4106⟩,⟨Z1064,Z2096,Z3493,Z1064⟩⟩,⟨⟨Z316,Z1344,Z2365,Z3835⟩,⟨(R u73 Z657 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2692,Z3973⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3111,Z4124⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3561,(R u82 Z1120 82)⟩⟩,⟨⟨Z388,(R u32 Z1400 32),Z2448,Z3883⟩,⟨(R Z747 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,(R Z4015 u62 62)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4143⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3620,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z512,Z1464,(R (R Z2538 u81 81) u97 97),(R Z3918 u76 76)⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),(R Z4049 u62 62)⟩,⟨(R u82 Z1010 82),Z2044,Z3337,(R Z4163 u56 56)⟩,⟨Z1236,Z2254,Z3706,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2333,Z3789⟩,⟨Z628,(R u32 Z1512 32),(R Z2643 u119 119),Z3949⟩,⟨(R (R Z829 u76 76) u96 96),Z1892,Z3015,(R Z4110 u56 56)⟩,⟨(R u18 Z1077 18),(R u73 Z2103 73),Z3500,(R u18 Z1077 18)⟩⟩,⟨⟨Z320,(R (R Z1366 u31 31) u59 59),Z2381,Z3849⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3978⟩,⟨Z924,(R u98 Z1950 98),(R Z3121 u123 123),(R Z4129 u56 56)⟩,⟨Z1141,Z2170,Z3578,Z1141⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u32 Z1406 32),(R Z2458 u64 64),(R Z3895 u76 76)⟩,⟨Z751,Z1763,Z2800,(R Z4030 u56 56)⟩,⟨(R u18 Z971 18),Z2013,(R u128 (R Z3316 u96 96) 128),Z4147⟩,⟨(R u32 Z1190 32),Z2228,Z3639,(R u32 Z1190 32)⟩⟩,⟨⟨Z522,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3923 u76 76)⟩,⟨Z784,(R u98 Z1826 98),Z2958,Z4056⟩,⟨Z1025,Z2053,Z3427,(R Z4167 u62 62)⟩,⟨(R Z1256 u9 9),Z2281,Z3724,(R Z1256 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1268,(R Z2300 u61 61),Z3756⟩,⟨(R Z536 u9 9),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3930 u76 76)⟩,⟨Z790,(R u98 Z1837 98),Z2965,(R Z4095 u56 56)⟩,⟨Z1039,Z2067,Z3463,Z1039⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2357,Z3806⟩,⟨(R u73 Z645 73),Z1534,Z2656,(R Z3960 u62 62)⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3091,Z4116⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3540,(R u18 Z1094 18)⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3864⟩,⟨Z717,(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125),Z3993⟩,⟨Z937,(R Z1982 u55 55),(R u128 Z3219 128),Z4135⟩,⟨Z1156,(R Z2193 u59 59),Z3602,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1424,Z2488,Z3907⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,(R u128 Z2903 128),Z4040⟩,⟨(R u18 Z985 18),Z2029,Z3323,(R Z4154 u56 56)⟩,⟨Z1212,Z2235,Z3665,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u73 Z1277 73),(R Z2324 u111 111),Z3763⟩,⟨Z557,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3935 u76 76)⟩,⟨(R u32 Z794 32),Z1866,(R Z2991 u62 62),Z4103⟩,⟨Z1051,Z2091,Z3488,Z1051⟩⟩,⟨⟨Z310,(R u82 Z1332 82),Z2362,Z3823⟩,⟨(R u73 Z651 73),(R u32 Z1617 32),Z2680,Z3970⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),(R Z4120 u56 56)⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,Z1394,(R u63 Z2401 63),Z3880⟩,⟨Z724,(R u98 Z1736 98),Z2753,(R Z4009 u56 56)⟩,⟨Z950,Z1988,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4139⟩,⟨(R Z1178 u119 119),(R (R Z2217 u111 111) u123 123),Z3617,(R Z1178 u119 119)⟩⟩,⟨⟨(R u73 Z455 73),Z1452,Z2513,(R Z3914 u56 56)⟩,⟨Z777,(R (R Z1795 u67 67) u97 97),Z2922,Z4045⟩,⟨(R u82 Z1000 82),Z2041,Z3328,Z4160⟩,⟨Z1224,Z2242,Z3686,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2329,Z3774⟩,⟨Z621,(R u32 Z1503 32),Z2636,(R (R Z3939 u62 62) u76 76)⟩,⟨Z805,Z1880,Z2997,Z4107⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2097 73),Z3495,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z317,Z1355,Z2368,Z3837⟩,⟨Z660,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2699,Z3975⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),(R u128 Z3114 128),Z4125⟩,⟨Z1129,(R u98 Z2158 98),Z3572,Z1129⟩⟩,⟨⟨Z402,(R u32 Z1401 32),Z2450,Z3884⟩,⟨(R Z748 u31 31),Z1746,Z2783,Z4023⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3295 127) 128),Z4144⟩,⟨Z1182,Z2223,Z3632,Z1182⟩⟩,⟨⟨Z517,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),(R Z3919 u76 76)⟩,⟨Z781,(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),Z4053⟩,⟨(R u82 Z1011 82),Z2046,Z3339,(R (R Z4164 u56 56) u62 62)⟩,⟨Z1239,Z2257,Z3716,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u18 Z1305 18),Z2342,Z3794⟩,⟨Z632,(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u69 69) u97 97),Z3016,Z4112⟩,⟨(R u18 Z1081 18),(R u73 Z2106 73),Z3505,(R u18 Z1081 18)⟩⟩,⟨⟨Z323,(R (R Z1367 u31 31) u59 59),(R u63 Z2385 63),Z3854⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3979⟩,⟨Z926,Z1958,(R u128 Z3214 128),Z4130⟩,⟨(R (R Z1151 u31 31) u55 55),Z2172,Z3579,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u32 Z1407 32),(R Z2459 u64 64),Z3896⟩,⟨Z752,Z1764,Z2802,(R Z4033 u62 62)⟩,⟨(R u18 Z972 18),Z2015,Z3317,Z4149⟩,⟨(R u32 Z1196 32),Z2229,Z3641,(R u32 Z1196 32)⟩⟩,⟨⟨Z529,Z1478,(R u34 (R u18 Z2561 18) 34),(R Z3924 u76 76)⟩,⟨(R u32 Z785 32),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),(R Z4061 u56 56)⟩,⟨Z1027,Z2055,Z3437,Z1027⟩,⟨(R Z1259 u9 9),Z2283,Z3733,(R Z1259 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u73 Z1271 73),(R Z2302 u61 61),Z3758⟩,⟨(R u73 Z550 73),(R (R Z1496 u95 95) u125 125),Z2594,(R Z3931 u76 76)⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),Z2968,Z4097⟩,⟨Z1043,Z2076,Z3464,Z1043⟩⟩,⟨⟨Z302,(R u82 Z1325 82),Z2358,Z3810⟩,⟨Z647,Z1535,(R Z2670 u56 56),Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4117⟩,⟨(R u82 Z1103 82),(R u34 Z2132 34),Z3542,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3866⟩,⟨Z719,(R u34 Z1726 34),(R (R Z2748 u119 119) u125 125),Z3999⟩,⟨Z940,(R Z1983 u55 55),Z3222,Z4136⟩,⟨Z1167,(R Z2195 u59 59),Z3613,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1429,Z2499,Z3908⟩,⟨(R (R Z774 u95 95) u111 111),Z1780,(R Z2908 u119 119),Z4041⟩,⟨(R u82 Z997 82),(R Z2034 u56 56),Z3324,Z4156⟩,⟨Z1214,Z2236,Z3668,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u73 Z1280 73),(R (R Z2325 u111 111) u125 125),Z3764⟩,⟨Z588,Z1500,(R (R Z2619 u55 55) u59 59),(R (R Z3936 u56 56) u76 76)⟩,⟨Z795,Z1867,Z2992,Z4104⟩,⟨Z1053,Z2093,Z3489,Z1053⟩⟩,⟨⟨Z314,Z1341,Z2363,Z3830⟩,⟨Z654,(R u32 Z1618 32),Z2681,Z3971⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u128 Z3109 128),Z4122⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3559,(R u82 Z1115 82)⟩⟩,⟨⟨Z363,(R u32 Z1395 32),(R u63 Z2402 63),Z3881⟩,⟨Z729,(R u98 Z1737 98),(R (R Z2779 u56 56) u62 62),Z4011⟩,⟨Z952,Z1997,(R u128 (R u127 Z3291 127) 128),(R Z4140 u62 62)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3618,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z491 73),Z1453,Z2525,Z3916⟩,⟨Z778,(R (R Z1796 u67 67) u97 97),(R (R Z2933 u59 59) u61 61),(R Z4046 u56 56)⟩,⟨(R u82 Z1007 82),Z2042,Z3333,(R Z4161 u62 62)⟩,⟨Z1227,Z2250,Z3689,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1299 18),Z2330,Z3786⟩,⟨Z622,Z1506,(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨Z807,Z1881,Z2998,Z4108⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2100 73),Z3496,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z318,(R (R Z1363 u31 31) u59 59),Z2370,Z3847⟩,⟨(R u73 Z663 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2700,Z3976⟩,⟨Z917,(R u98 Z1943 98),(R u128 Z3115 128),Z4127⟩,⟨Z1132,(R u98 Z2160 98),Z3574,Z1132⟩⟩,⟨⟨Z403,Z1403,Z2453,Z3885⟩,⟨(R Z749 u31 31),Z1751,Z2787,Z4024⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),(R Z4145 u56 56)⟩,⟨(R u32 Z1184 32),Z2224,Z3633,(R u32 Z1184 32)⟩⟩,⟨⟨Z518,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3920 u76 76)⟩,⟨Z782,(R u34 Z1811 34),Z2946,Z4054⟩,⟨Z1021,Z2047,Z3341,Z4165⟩,⟨Z1242,(R Z2275 u76 76),Z3719,Z1242⟩⟩⟩,⟨⟨⟨Z287,(R u18 Z1306 18),Z2344,Z3799⟩,⟨Z633,(R Z1525 u62 62),(R (R Z2646 u119 119) u123 123),Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u69 69) u97 97),Z3017,(R Z4113 u62 62)⟩,⟨(R u18 Z1087 18),(R u73 Z2109 73),Z3521,(R u18 Z1087 18)⟩⟩,⟨⟨Z334,Z1370,(R u63 Z2388 63),Z3858⟩,⟨Z709,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3980 u62 62)⟩,⟨Z934,Z1962,(R u128 Z3215 128),Z4131⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,Z3589,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u32 Z1411 32),(R Z2460 u64 64),Z3897⟩,⟨Z755,Z1768,Z2804,Z4034⟩,⟨(R u18 Z981 18),Z2016,Z3318,Z4150⟩,⟨(R u32 Z1199 32),Z2230,Z3642,(R u32 Z1199 32)⟩⟩,⟨⟨Z530,Z1481,(R u98 (R u82 Z2577 82) 98),(R Z3926 u76 76)⟩,⟨Z786,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4063⟩,⟨Z1032,Z2056,Z3456,Z1032⟩,⟨(R Z1260 u9 9),Z2285,Z3735,(R Z1260 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u73 Z1273 73),Z2307,Z3760⟩,⟨(R u73 Z551 73),(R (R Z1497 u95 95) u125 125),Z2604,(R Z3932 u76 76)⟩,⟨Z792,Z1852,Z2969,Z4099⟩,⟨Z1046,(R Z2086 u9 9),Z3465,Z1046⟩⟩,⟨⟨Z308,(R u82 Z1329 82),Z2359,Z3816⟩,⟨Z648,Z1536,(R Z2673 u56 56),Z3964⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z4118⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3543,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1392 u95 95) u123 123),(R u63 Z2398 63),Z3868⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨Z941,(R Z1984 u55 55),Z3223,(R Z4137 u56 56)⟩,⟨(R Z1176 u95 95),(R Z2196 u59 59),Z3614,(R Z1176 u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1446 u76 76) u96 96),Z2511,Z3909⟩,⟨(R (R Z775 u95 95) u111 111),Z1789,Z2912,Z4042⟩,⟨(R u82 Z998 82),Z2039,Z3325,(R Z4157 u62 62)⟩,⟨Z1215,Z2240,Z3670,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨Z590,(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),(R Z3937 u76 76)⟩,⟨(R u32 Z796 32),Z1875,Z2994,Z4105⟩,⟨Z1058,(R u73 Z2094 73),Z3491,Z1058⟩⟩,⟨⟨Z315,Z1343,Z2364,Z3833⟩,⟨(R u73 Z656 73),(R u32 Z1620 32),Z2682,Z3972⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R u128 Z3110 128),(R Z4123 u62 62)⟩,⟨(R u82 Z1119 82),(R u98 Z2154 98),Z3560,(R u82 Z1119 82)⟩⟩,⟨⟨Z383,(R u32 Z1399 32),Z2435,Z3882⟩,⟨Z735,(R u98 Z1739 98),Z2781,Z4013⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),Z4142⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3619,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z1455,(R (R Z2537 u81 81) u97 97),(R Z3917 u62 62)⟩,⟨Z779,(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨(R u82 Z1009 82),Z2043,Z3335,(R Z4162 u56 56)⟩,⟨Z1235,Z2252,Z3703,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u18 Z1302 18),Z2331,Z3787⟩,⟨Z626,Z1508,(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z812,Z1886,Z3001,Z4109⟩,⟨(R (R Z1074 u69 69) u81 81),Z2102,Z3498,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z319,(R (R Z1364 u31 31) u59 59),Z2376,Z3848⟩,⟨Z671,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),(R Z3977 u56 56)⟩,⟨Z922,(R u98 Z1948 98),(R u128 Z3116 128),Z4128⟩,⟨Z1135,(R u98 Z2161 98),Z3575,Z1135⟩⟩,⟨⟨Z405,Z1404,(R Z2456 u64 64),Z3886⟩,⟨(R Z750 u31 31),Z1754,Z2788,Z4025⟩,⟨Z970,Z2011,(R u128 (R u127 Z3298 127) 128),(R Z4146 u56 56)⟩,⟨(R u32 Z1187 32),Z2226,Z3635,(R u32 Z1187 32)⟩⟩,⟨⟨Z519,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3922 u76 76)⟩,⟨(R u32 Z783 32),(R u34 Z1813 34),Z2947,Z4055⟩,⟨Z1023,Z2052,Z3385,(R Z4166 u62 62)⟩,⟨Z1248,Z2276,Z3722,Z1248⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1316 82),(R Z2354 u62 62),Z3800⟩,⟨Z634,Z1532,Z2647,(R Z3957 u56 56)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u69 69) u97 97),Z3071,Z4114⟩,⟨(R u18 Z1088 18),Z2117,Z3524,(R u18 Z1088 18)⟩⟩,⟨⟨Z335,Z1375,(R u63 Z2390 63),Z3860⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z2736,Z3983⟩,⟨Z935,Z1965,(R u128 Z3216 128),(R Z4132 u62 62)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,Z3591,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1412 32),(R u128 Z2480 128),Z3902⟩,⟨Z761,Z1769,Z2805,Z4038⟩,⟨(R u18 Z982 18),Z2020,Z3319,(R Z4151 u62 62)⟩,⟨(R Z1205 u56 56),Z2231,Z3644,(R Z1205 u56 56)⟩⟩,⟨⟨Z531,Z1490,(R u98 (R u82 Z2583 82) 98),(R Z3928 u76 76)⟩,⟨(R u32 Z787 32),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R Z4064 u62 62)⟩,⟨Z1037,Z2064,Z3460,Z1037⟩,⟨Z1262,(R Z2297 u61 61),Z3739,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
