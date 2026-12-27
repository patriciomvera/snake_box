import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1871798 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297241) (lf 1974385) (lf 9518817198302440800262)) (node (lf 1728659) (lf 50033081278475) (lf 3162411) (lf 1728659)) (node (lf 4362346521) (lf 14967038151) (lf 131951059927056) (lf 4362346521)) (node (lf 15906250925) (lf 1876195) (lf 12482773050) (lf 15906250925))) (node (node (lf 13356032135) (lf 103916399665309) (lf 1666395090623021106) (lf 13356032135)) (node (lf 1499271) (lf 14027432077) (lf 3539287) (lf 1499271)) (node (lf 1482915) (lf 1794139) (lf 10940022812) (lf 1482915)) (node (lf 62125695688721) (lf 1908841) (lf 827456) (lf 62125695688721))) (node (node (lf 7453250302387237781643) (lf 614467) (lf 16712114389) (lf 7453250302387237781643)) (node (lf 102814874558603) (lf 7583965263) (lf 3309929) (lf 102814874558603)) (node (lf 8486322021408760414342) (lf 6241869901) (lf 14631067738) (lf 8486322021408760414342)) (node (lf 133603213615283) (lf 1630362445917470794) (lf 136353804124246) (lf 133603213615283))) (node (node (lf 13892706439) (lf 963883583378350214) (lf 16376496316) (lf 13892706439)) (node (lf 1319067) (lf 981902380739747986) (lf 3252619) (lf 1319067)) (node (lf 102815948431499) (lf 1827031) (lf 131953073193006) (lf 102815948431499)) (node (lf 16443220149) (lf 130307900154029) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 1116994424628740264) (lf 1657386792259289136) (lf 1204363)) (node (lf 15944596496403) (lf 129206509461643) (lf 3547567) (lf 15944596496403)) (node (lf 10805780625) (lf 5973401673) (lf 95667712540696) (lf 10805780625)) (node (lf 3154436111) (lf 1892455) (lf 119859250413626) (lf 3154436111))) (node (node (lf 110512261177481) (lf 12685107357) (lf 134156727894194) (lf 110512261177481)) (node (lf 1253401) (lf 1504246261309063238) (lf 3473755) (lf 1253401)) (node (lf 1482925) (lf 1558296054712582170) (lf 10469507100) (lf 1482925)) (node (lf 97318524493969) (lf 108807751456828358694338600) (lf 16107044928) (lf 97318524493969))) (node (node (lf 918828892453732493) (lf 1679561) (lf 1693419988130267224) (lf 918828892453732493)) (node (lf 12550627467) (lf 132505178595533) (lf 3506539) (lf 12550627467)) (node (lf 11342766217) (lf 14832853205) (lf 16241680498) (lf 11342766217)) (node (lf 133603213598867) (lf 130307900137643) (lf 16108003440) (lf 133603213598867))) (node (node (lf 97317584773261) (lf 14564270279) (lf 1958111) (lf 97317584773261)) (node (lf 1269903) (lf 16443416787) (lf 3506553) (lf 1269903)) (node (lf 129204361715851) (lf 193520221224992) (lf 12214337590) (lf 129204361715851)) (node (lf 12416639143) (lf 8855504637150434525356) (lf 12416639143) (lf 12416639143)))) (node (node (node (lf 1105927) (lf 103916399583387) (lf 1085498367919587504) (lf 1105927)) (node (lf 954862087250813074) (lf 1053955576194228362) (lf 3408207) (lf 954862087250813074)) (node (lf 811043) (lf 66526426882073) (lf 10201096216) (lf 811043)) (node (lf 792729753094504590) (lf 1612345298024710182) (lf 128655343566906) (lf 792729753094504590))) (node (node (lf 11476770955) (lf 532535) (lf 2007157) (lf 11476770955)) (node (lf 14563942553) (lf 114912858300615) (lf 3490145) (lf 14563942553)) (node (lf 1368103) (lf 121510733439179) (lf 12214255651) (lf 1368103)) (node (lf 132503030800529) (lf 136905372803273) (lf 14362001475) (lf 132503030800529))) (node (node (lf 9731956875) (lf 1876173) (lf 136905574121688) (lf 9731956875)) (node (lf 120409073868939) (lf 1080978823360118984) (lf 3482023) (lf 120409073868939)) (node (lf 12416524425) (lf 14832853149) (lf 11677466670) (lf 12416524425)) (node (lf 7852171315) (lf 1071985919098699946) (lf 133056342933606) (lf 7852171315))) (node (node (lf 7674638256168252850316) (lf 14027399305) (lf 3293443) (lf 7674638256168252850316)) (node (lf 1318945) (lf 16443416725) (lf 83572547584016) (lf 1318945)) (node (lf 8633913990596238000266) (lf 63229100089443) (lf 119858981978166) (lf 8633913990596238000266)) (node (lf 35737953558553) (lf 16175194287) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208351879) (lf 103366643826842) (lf 1990771) (lf 11208351879)) (node (lf 1761433) (lf 14832738507) (lf 3408215) (lf 1761433)) (node (lf 1859747) (lf 136903762026649) (lf 15369175064) (lf 1859747)) (node (lf 1071952929991475342) (lf 8781695141208057757862) (lf 548928) (lf 1071952929991475342))) (node (node (lf 13624270987) (lf 450607) (lf 136905641320629) (lf 13624270987)) (node (lf 10537361547) (lf 8781650092016033906830) (lf 3408231) (lf 10537361547)) (node (lf 100617059360903) (lf 999920078253801626) (lf 524323) (lf 100617059360903)) (node (lf 92484965266054652776169490) (lf 9150634525732254580904) (lf 131955220676686) (lf 92484965266054652776169490))) (node (node (lf 11745222795) (lf 47834058006599) (lf 136904768684216) (lf 11745222795)) (node (lf 121508719763613) (lf 63228026216531) (lf 3424627) (lf 121508719763613)) (node (lf 90067113590792198824411146) (lf 14967070935) (lf 119858445107246) (lf 90067113590792198824411146)) (node (lf 16443154611) (lf 59930564993069) (lf 136355683172466) (lf 16443154611))) (node (node (lf 10109185075051814354963) (lf 1663051) (lf 3522835) (lf 10109185075051814354963)) (node (lf 2214830097) (lf 188022394642502) (lf 102264245534736) (lf 2214830097)) (node (lf 11611234445) (lf 1089997568963535010) (lf 128655075131446) (lf 11611234445)) (node (lf 101717107974297) (lf 16040911055) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1138823) (lf 136901614280857) (lf 62129722695761) (lf 1138823)) (node (lf 12013756563) (lf 113813212455051) (lf 3244331) (lf 12013756563)) (node (lf 4362346513) (lf 999917878962176198) (lf 136349106503696) (lf 4362346513)) (node (lf 15906349229) (lf 1908965) (lf 12482797626) (lf 15906349229))) (node (node (lf 1122313) (lf 12685107381) (lf 134706483716275) (lf 1122313)) (node (lf 1761415) (lf 15906611405) (lf 3359067) (lf 1761415)) (node (lf 1417385) (lf 51133398212635) (lf 95667980976156) (lf 1417385)) (node (lf 62126769446929) (lf 66528037642343) (lf 1876032) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 680003) (lf 16712114357) (lf 95118293082253)) (node (lf 120409073885339) (lf 5436465169) (lf 3359083) (lf 120409073885339)) (node (lf 1384489) (lf 6241869853) (lf 15436374118) (lf 1384489)) (node (lf 102816619585683) (lf 1630362445917470762) (lf 15369715802) (lf 102816619585683))) (node (node (lf 113811198697607) (lf 1035941177416278150) (lf 16376365244) (lf 113811198697607)) (node (lf 14966595739) (lf 1089988771796639890) (lf 3375481) (lf 14966595739)) (node (lf 129205167038635) (lf 1827023) (lf 133052584837166) (lf 129205167038635)) (node (lf 1499191) (lf 16175177901) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1335435) (lf 1116994424494424216) (lf 132507057856689) (lf 1335435)) (node (lf 46731190542357) (lf 129207314768011) (lf 3178821) (lf 46731190542357)) (node (lf 88521156264080) (lf 8120901719) (lf 100065759117336) (lf 88521156264080)) (node (lf 97318524510375) (lf 1612345848116297798) (lf 12483076154) (lf 97318524510375))) (node (node (lf 900812294652502150) (lf 12685058205) (lf 134156727763122) (lf 900812294652502150)) (node (lf 10330573028833030774804) (lf 1504246261309063182) (lf 3318163) (lf 10330573028833030774804)) (node (lf 1876141) (lf 1558295504352788506) (lf 10469531676) (lf 1876141)) (node (lf 132503030849705) (lf 136905372803303) (lf 16241279040) (lf 132503030849705))) (node (node (lf 1171471) (lf 1745097) (lf 1693419988130136120) (lf 1171471)) (node (lf 14698111115) (lf 132505178595529) (lf 3375473) (lf 14698111115)) (node (lf 15637749927) (lf 121510733455517) (lf 16644333688) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 1071986469458690250) (lf 16242221170) (lf 8929043885775664726162))) (node (node (lf 114910844690577) (lf 15638012103) (lf 1949918) (lf 114910844690577)) (node (lf 1826971) (lf 14832836821) (lf 3187075) (lf 1826971)) (node (lf 129205167022219) (lf 193520221159456) (lf 12214362166) (lf 129205167022219)) (node (lf 12282388647) (lf 16175194347) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 9597689991) (lf 102816351084699) (lf 1085498367919390896) (lf 9597689991)) (node (lf 1253523) (lf 1053962173263995018) (lf 3440975) (lf 1253523)) (node (lf 1368227) (lf 8120901657) (lf 113259898847256) (lf 1368227)) (node (lf 1071953480082866342) (lf 131407143526567) (lf 131953878499386) (lf 1071953480082866342))) (node (node (lf 13624254603) (lf 532527) (lf 66528306159701) (lf 13624254603)) (node (lf 1269787) (lf 8781650092566125297862) (lf 3514795) (lf 1269787)) (node (lf 100617059377319) (lf 121510733439131) (lf 12215148598) (lf 100617059377319)) (node (lf 1080961228892078224) (lf 136905372803241) (lf 15704342595) (lf 1080961228892078224))) (node (node (lf 96216999387275) (lf 1876181) (lf 136905574121656) (lf 96216999387275)) (node (lf 8043618171440365453450) (lf 1080978823225868432) (lf 3506545) (lf 8043618171440365453450)) (node (lf 15637881001) (lf 14832803997) (lf 11677491246) (lf 15637881001)) (node (lf 12416622771) (lf 1941613) (lf 131957099724906) (lf 12416622771))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 3482023) (lf 7674638256168252850312)) (node (lf 18143888220177) (lf 1761367) (lf 10939924496) (lf 18143888220177)) (node (lf 7315234859) (lf 106994141352965631956762658) (lf 12214640694) (lf 7315234859)) (node (lf 66524816023607) (lf 16040943847) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355835527) (lf 103366643761306) (lf 64329148555347) (lf 13355835527)) (node (lf 14429905049) (lf 15906480331) (lf 3424599) (lf 14429905049)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 131951596797976) (lf 10773348927599370633250)) (node (lf 1450033) (lf 1044962122311188646) (lf 13825065024) (lf 1450033))) (node (node (lf 11476885643) (lf 4362477601) (lf 16443662549) (lf 11476885643)) (node (lf 12550643867) (lf 1712209) (lf 3424615) (lf 12550643867)) (node (lf 127005875364007) (lf 999919527894007962) (lf 1335360) (lf 127005875364007)) (node (lf 102816619602099) (lf 9150666052578913616040) (lf 15369683030) (lf 102816619602099))) (node (node (lf 13892706443) (lf 56630687948871) (lf 16443613373) (lf 13892706443)) (node (lf 6936696433977169445004) (lf 50033618214931) (lf 3506547) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 14967070927) (lf 15369355310) (lf 102816082665643)) (node (lf 12685090997) (lf 16175177963) (lf 12685090997) (lf 12685090997))) (node (node (lf 12013707411) (lf 50033081294923) (lf 3522841) (lf 12013707411)) (node (lf 4362346525) (lf 188022327492678) (lf 9664200720) (lf 4362346525)) (node (lf 15906218155) (lf 1089999767986790562) (lf 131953610063926) (lf 15906218155)) (node (lf 136901614297269) (lf 16040911023) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204359) (lf 136901614182553) (lf 1657386792527921232) (lf 1204359)) (node (lf 14161240211) (lf 120410282221707) (lf 3162419) (lf 14161240211)) (node (lf 10805813401) (lf 1777753) (lf 85772107743256) (lf 10805813401)) (node (lf 1433647) (lf 1941733) (lf 113262180548666) (lf 1433647))) (node (node (lf 13745036271623) (lf 103916399599773) (lf 133605898215603) (lf 13745036271623)) (node (lf 1761463) (lf 14832738445) (lf 3391835) (lf 1761463)) (node (lf 1482921) (lf 1558296054712647754) (lf 100066027552796) (lf 1482921)) (node (lf 97318524526737) (lf 66527500755017) (lf 15435874368) (lf 97318524526737))) (node (node (lf 918828891648401546) (lf 811075) (lf 9150688575524852891828) (lf 918828891648401546)) (node (lf 12550627475) (lf 62127843434513) (lf 3441003) (lf 12550627475)) (node (lf 11879653543) (lf 51133398294557) (lf 15704809578) (lf 11879653543)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 131956025983066) (lf 133603213631667))) (node (node (lf 13892968591) (lf 1035945575462789254) (lf 15839494332) (lf 13892968591)) (node (lf 1319055) (lf 14564368595) (lf 3424633) (lf 1319055)) (node (lf 102816082649227) (lf 6241853521) (lf 136351119769646) (lf 102816082649227)) (node (lf 101717107957927) (lf 132507057627309) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 1335443) (lf 1531963) (lf 132506789224625) (lf 1335443)) (node (lf 86321931657363) (lf 1053962173398221003) (lf 3293509) (lf 86321931657363)) (node (lf 352291) (lf 5973401625) (lf 102264782405656) (lf 352291)) (node (lf 97318524510351) (lf 1612345848116297766) (lf 15369453626) (lf 97318524510351))) (node (node (lf 1138699) (lf 12684992669) (lf 1099011914909499570) (lf 1138699)) (node (lf 10330573028833030774792) (lf 1504246261309030414) (lf 3375457) (lf 10330573028833030774792)) (node (lf 1876149) (lf 122610379350227) (lf 136349911810076) (lf 1876149)) (node (lf 132503030849681) (lf 132506789404841) (lf 16643981376) (lf 132503030849681))) (node (node (lf 43431850270727) (lf 1876169) (lf 1693419987324829752) (lf 43431850270727)) (node (lf 14698373275) (lf 114912858284177) (lf 3441009) (lf 14698373275)) (node (lf 12416589993) (lf 14832853197) (lf 100067235512366) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 1071986469458690218) (lf 16644874360) (lf 8929061900174174208146))) (node (node (lf 6493974569610265067656) (lf 14564335817) (lf 3162371) (lf 6493974569610265067656)) (node (lf 1826959) (lf 16443449557) (lf 3416479) (lf 1826959)) (node (lf 6862972516324592599178) (lf 193519952724000) (lf 113261912113206) (lf 6862972516324592599178)) (node (lf 101167352135846) (lf 16175194343) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 11208302727) (lf 846779546229620890) (lf 1085498367650955440) (lf 11208302727)) (node (lf 1253511) (lf 7315497035) (lf 3457359) (lf 1253511)) (node (lf 1400995) (lf 136903762043093) (lf 117657945423896) (lf 1400995)) (node (lf 1071953480082866318) (lf 1071984270166999238) (lf 133053390143546) (lf 1071953480082866318))) (node (node (lf 10403045515) (lf 483383) (lf 13724904574675183108148) (lf 10403045515)) (node (lf 50029725442067) (lf 8781650092566125297806) (lf 3309923) (lf 50029725442067)) (node (lf 127005338443943) (lf 999920078253867210) (lf 12482723875) (lf 127005338443943)) (node (lf 1466419) (lf 136904835670185) (lf 16107044931) (lf 1466419))) (node (node (lf 96216999387271) (lf 125358554317000) (lf 136905573990584) (lf 96216999387271)) (node (lf 103914654638221) (lf 1728595) (lf 3359091) (lf 103914654638221)) (node (lf 15637749897) (lf 14832738461) (lf 113261375242286) (lf 15637749897)) (node (lf 12685058227) (lf 62129722712141) (lf 133057014022256) (lf 12685058227))) (node (node (lf 7674638256168252833928) (lf 14564270217) (lf 3547567) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 1540279456911474758) (lf 95667175669776) (lf 35736342732825)) (node (lf 11879686315) (lf 133606435250403) (lf 15369420854) (lf 11879686315)) (node (lf 66524279136281) (lf 16040943823) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1368199) (lf 102816283967642) (lf 1666395641519816786) (lf 1368199)) (node (lf 1499283) (lf 13758980237) (lf 3473751) (lf 1499283)) (node (lf 1384611) (lf 977398781112287384) (lf 133051108442136) (lf 1384611)) (node (lf 35737416622097) (lf 1071984270166769830) (lf 14362001472) (lf 35737416622097))) (node (node (lf 13624369291) (lf 11806208974138999439392) (lf 16443662517) (lf 13624369291)) (node (lf 14698127515) (lf 5436465229) (lf 3457383) (lf 14698127515)) (node (lf 127005338427527) (lf 1810525) (lf 13825761358) (lf 127005338427527)) (node (lf 133602945179827) (lf 1925227) (lf 131955757547606) (lf 133602945179827))) (node (node (lf 113811198697611) (lf 56630687883271) (lf 16443482301) (lf 113811198697611)) (node (lf 8117414157133615939732) (lf 133605092925651) (lf 3539315) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 1827035) (lf 126455514972206) (lf 96218878664843)) (node (lf 12416622741) (lf 132507057873069) (lf 12416622741) (lf 12416622741))) (node (node (lf 1269907) (lf 58829979623499) (lf 3178789) (lf 1269907)) (node (lf 35736342700049) (lf 14564384979) (lf 9664225296) (lf 35736342700049)) (node (lf 12685025453) (lf 827491) (lf 133053121708086) (lf 12685025453)) (node (lf 101717107875993) (lf 16040714415) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1335431) (lf 833265998702641304) (lf 1657386792527724592) (lf 1335431)) (node (lf 14161436819) (lf 120410416439435) (lf 3522881) (lf 14161436819)) (node (lf 10805813393) (lf 48934106603545) (lf 10939990040) (lf 10805813393)) (node (lf 3288719375) (lf 2007269) (lf 117660227125306) (lf 3288719375))) (node (node (lf 40133852274697) (lf 12685107373) (lf 134156727894226) (lf 40133852274697)) (node (lf 963870386017157254) (lf 1695823) (lf 3440987) (lf 963870386017157254)) (node (lf 1876137) (lf 1558296054712647706) (lf 102265050841116) (lf 1876137)) (node (lf 132503030849709) (lf 66527500754985) (lf 15704342592) (lf 132503030849709))) (node (node (lf 918828892453707914) (lf 11953940565911115726914) (lf 2039929) (lf 918828892453707914)) (node (lf 14698111123) (lf 7583965201) (lf 3457387) (lf 14698111123)) (node (lf 12416524455) (lf 51133398229021) (lf 16107462768) (lf 12416524455)) (node (lf 133602945163411) (lf 130307900334251) (lf 15436914790) (lf 133602945163411))) (node (node (lf 1187857) (lf 14027399367) (lf 134156258083004) (lf 1187857)) (node (lf 1826977) (lf 14832804051) (lf 3449251) (lf 1826977)) (node (lf 129205167055019) (lf 193520221225040) (lf 102266795671606) (lf 129205167055019)) (node (lf 12416639155) (lf 15906480301) (lf 12416639155) (lf 12416639155)))) (node (node (node (lf 89070240874630) (lf 103916399648939) (lf 1085498367919587536) (lf 89070240874630)) (node (lf 99516339658901) (lf 981897982156300426) (lf 3359055) (lf 99516339658901)) (node (lf 417827) (lf 48934106505241) (lf 10201071640) (lf 417827)) (node (lf 131403519221931) (lf 1612345848116068390) (lf 126456320278586) (lf 131403519221931))) (node (node (lf 2885902347) (lf 532539) (lf 133605831098546) (lf 2885902347)) (node (lf 12416458905) (lf 1504245711217672206) (lf 3440993) (lf 12416458905)) (node (lf 1026919682631073954) (lf 122610379350219) (lf 11678277678) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 136904835915945) (lf 13825065027) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 1745101) (lf 136905641238713) (lf 43433863553039)) (node (lf 120409073868947) (lf 132505178595473) (lf 3457393) (lf 120409073868947)) (node (lf 15637815465) (lf 121510733389981) (lf 102266258800686) (lf 15637815465)) (node (lf 1482805) (lf 1071986469458493610) (lf 131956831289446) (lf 1482805))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 3227907) (lf 7674638247921714299016)) (node (lf 122056529363086) (lf 16443482325) (lf 3383707) (lf 122056529363086)) (node (lf 8633859947400709554314) (lf 1859683) (lf 117659958689846) (lf 8633859947400709554314)) (node (lf 1515577) (lf 16175194319) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1171591) (lf 103366643826858) (lf 1085497268139327664) (lf 1171591)) (node (lf 1499289) (lf 14027432139) (lf 3359063) (lf 1499289)) (node (lf 1466531) (lf 136903762043081) (lf 119856968712216) (lf 1466531)) (node (lf 1071953480082833550) (lf 1071984270166999206) (lf 136351925076026) (lf 1071953480082833550))) (node (node (lf 11476787339) (lf 483375) (lf 16712114419) (lf 11476787339)) (node (lf 50031738724379) (lf 8781650092566125265038) (lf 3359079) (lf 50031738724379)) (node (lf 127005875314855) (lf 999920078253867162) (lf 12483584058) (lf 127005875314855)) (node (lf 63225475784723) (lf 8855486620552901755048) (lf 15369617486) (lf 63225475784723))) (node (node (lf 11745239183) (lf 1630279) (lf 1121530463204868280) (lf 11745239183)) (node (lf 121506840682637) (lf 50033618231379) (lf 3391859) (lf 121506840682637)) (node (lf 1400875) (lf 995415378645057692) (lf 117659421818926) (lf 1400875)) (node (lf 12148170901) (lf 62129722712109) (lf 136355548954736) (lf 12148170901))) (node (node (lf 3422773267) (lf 15638012041) (lf 3383707) (lf 3422773267)) (node (lf 2214830105) (lf 188022394642514) (lf 100065222246416) (lf 2214830105)) (node (lf 12684992683) (lf 1053968771944571042) (lf 126456051843126) (lf 12684992683)) (node (lf 66524816023577) (lf 16040943791) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1630343) (lf 1548349) (lf 1666395641519685682) (lf 1630343)) (node (lf 1761427) (lf 14832771277) (lf 3490135) (lf 1761427)) (node (lf 1417379) (lf 1117012018828214424) (lf 136349643374616) (lf 1417379)) (node (lf 62126769446959) (lf 1071983720075411622) (lf 14630469696) (lf 62126769446959))) (node (node (lf 13624500363) (lf 581699) (lf 134706483601589) (lf 13624500363)) (node (lf 102814874558611) (lf 5436465225) (lf 3506535) (lf 102814874558611)) (node (lf 127005875298439) (lf 6241869909) (lf 14362632278) (lf 127005875298439)) (node (lf 102816485367955) (lf 59930565173323) (lf 133055269191766) (lf 102816485367955))) (node (node (lf 11745222791) (lf 113812943986823) (lf 16376496348) (lf 11745222791)) (node (lf 8117414155484147122316) (lf 133605361377491) (lf 3309941) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 14967038159) (lf 128654538260526) (lf 129204361732267)) (node (lf 16443187381) (lf 15906726061) (lf 16443187381) (lf 16443187381))) (node (node (lf 1466515) (lf 58829979639883) (lf 3309861) (lf 1466515)) (node (lf 2214797329) (lf 14564384967) (lf 113259361976336) (lf 2214797329)) (node (lf 11879686285) (lf 860261) (lf 136351656640566) (lf 11879686285)) (node (lf 136901614297257) (lf 8855513644349823500462) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176e0d081a30aa1 0x176c27a819f09f5 0x177616082a88bb7 0xad22efc26d04a9) (w 0x99c15a45e18576 0x13bc25b45e38572 0x179603e8218896f 0x139223ac475090d)) (q (w 0x139c266448789ce 0x179e20484cd89ca 0x17a611982310a99 0x13942f5c4e7095d) (w 0x112c2f6c36d09cb 0x11261d184488bdf 0x11fa2f8c4b709c5 0x91c08d848d0956))) (q (q (w 0x12f623984bc88ff 0xa5c2ef45f38722 0x13bc26545f5856e 0x17e60b381988bef) (w 0x85a224c5e70891 0x3fc1b645e7838a 0x8dc2a845fb858e 0x8bc11885668bfb)) (q (w 0x17d62fa82b88bff 0x1806119822f0a9d 0x180e08b81c9001d 0xaa242c4eb0909) (w 0xe41e74015802a 0x57c0d383dd032a 0x5dc0bd84608c0b 0x18261ed840e8c0f)))) (q (q (q (w 0x10aa305c13b072d 0x8a42c0460d886e 0x184611482188c1f 0x3a309c06501dd) (w 0x1942b646158a7e 0x16400746178a9a 0x12c230cc54d0a66 0x134424a461b8966)) (q (w 0x128e27784a2892b 0x1504007461d895a 0x14ee29d800e8a83 0x166a29bc537001d) (w 0x4ec0c9461f850e 0x166c1fe85508c43 0x1896273849a8c47 0x3a313c4ef092d))) (q (q (w 0x189424946298a66 0xab4316c2f90c57 0x18c61a682548c5f 0x18ce2b7830b0afd) (w 0x114a31ac6270959 0x1940ca4637829e 0x16ec29f812e8c73 0x16ee24582468a7f)) (q (w 0x18ee1c2838708c1 0x3ba24bc49705f1 0x3242a8863d80b2 0x16042b4853b0472) (w 0x10dc22a463f8126 0x86401d82168c83 0x14cc049800e8c87 0x191602d853a8a67))))) (q (q (q (q (w 0x191e02d80590aa9 0x33406480c50a81 0x192e05780ee8c93 0x1542322c6450b35) (w 0x15a4032864d8472 0x8c430b464f8b36 0x18a230bc64f0466 0x324062853b0462)) (q (w 0x19460b383ce8c9f 0x123a329c4370851 0x195e256865589de 0x1264252c4ed0949) (w 0x114232dc3270cb3 0x12f424e465d886e 0x198617c838f0cbf 0x198e09d83fb0739))) (q (q (w 0xfc332c13b0331 0xff415b82b504ca 0x5940cc466780ba 0x19ae297800e8cd3) (w 0x109a29ec53d001d 0x652336c381070e 0x9bc1dc466f82ca 0x114a1dcc4130822)) (q (w 0xb4a338c383070e 0xadc15c826d052e 0x11ce23984ce85a7 0x133e2ab830b0ac9) (w 0x19ce0bb8183079d 0x1132261c4ef0985 0x139c26c44cd899a 0x19d627784d489b3)))) (q (q (q (w 0xcdc19d82990521 0x113233cc0650cef 0x76c10c467b89c6 0x13ac236467d83a6) (w 0x19fe27684d688db 0x12e626b84ed0971 0x3a26bc26704c9 0xada276c0a1013a)) (q (w 0x135c15a4681803e 0x5d40b844d78572 0x7c40f9851e8d07 0x7ce066833683e3) (w 0xde2342c2cb04a9 0xf321bcc1190702 0x17dc247468787b6 0x17de218845e891f))) (q (q (w 0x117a266c4cd0811 0xd24318468987b6 0x1a2e0ec84628c63 0x1a3620e83d30bed) (w 0x131a347c0cf066d 0x5f40ca469189a2 0x5140ca469382ee 0x1a5e17482e28d2b)) (q (w 0x18c234cc2cb056d 0xbbc23242cd859a 0x184032866a8d37 0x1a7e06385368d3b) (w 0x1402350c4150b51 0x67c0cec561033a 0x176c0ce419f830a 0x7d60fa85ac833b)))))) (q (q (q (q (q (w 0x12ea351c2df0675 0xec07744bb89ce 0x1a96175825489cf 0x1a9e03283fd0569) (w 0x1912354c3710be5 0x82a030c59b00c2 0x135420e46458246 0xb9c12a447788ee)) (q (w 0x1aae10c858089ab 0x16b2356c3110895 0x1a341e046af88aa 0x11540a983b68d1b) (w 0x5a40cc46b188a2 0xff403282b88d67 0x141e283800e8d6b 0x91c000846d0915))) (q (q (w 0x224013802508db 0x3cc05580ad0116 0xfec1fb8376804b 0x22e08e800e804f) (w 0x872055c05101dd 0xbb422f40f3838a 0xdde1c08376823b 0xa6093802904a9)) (q (w 0xdb2245c26904c1 0x12cc26946b7858e 0x1ae6177842689a7 0x1aee228815308a9) (w 0x11b235ec1c5085d 0xe7213dc27b0502 0xa42140c26f04ce 0x1afe19b8335007a)))) (q (q (q (w 0xd842b882d90add 0x18d41b646c186ba 0xb5c23646c385f2 0x134425446c585b6) (w 0x131e1e28325098e 0x17b422644d184fe 0xaa2f6c3a30626 0x4e03a80710026)) (q (w 0xff434ac6950331 0xf401a82b48d8f 0xc9c30e83688d93 0x12c626984b08d97) (w 0x3ba269c1c50851 0x195c15440bd817a 0x17ac1b446cd86da 0x5ac079449b8936))) (q (q (w 0x4dc1d683968bd7 0x1b4618983688d9f 0x125a369c6010aa1 0x13be256849789de) (w 0x1b561a182290a45 0x11aa276c52f09d9 0x12cc24f452f87ea 0x12ce00f8302893f)) (q (w 0x98e25982630605 0x137a259c61d06d5 0x91c21a848d0956 0x12bc31282f6886b) (w 0xe5c0a3845889bf 0x4dc1cb46d7875e 0x98236dc3af0db3 0x861ca83970042))))) (q (q (q (q (w 0x117a36ec437084d 0x13bc1b346df886e 0xeda277c2c104b6 0x6f421546e18296) (w 0x123412346e38872 0xc7e04c831e848f 0xdaa246c3eb08d5 0xcea372c2ab0cae)) (q (w 0xfc14746e781a2 0x17a2374c3cd0796 0x96c15446eb814a 0x1bbe12d85dc8ddb) (w 0x52378c4a50649 0x4641bb40158292 0x73608b81cc8293 0xdea1bbc3870889))) (q (q (w 0x45c0e5437b8232 0x5b608a816c8397 0x5ba0b8c11502e1 0x44c0a0416f822a) (w 0xfa61c283e88283 0xeea1dbc383076d 0xd6435143bb8706 0x1a8e1b186a6888b)) (q (w 0x1a0a34ec05b0d39 0xd8c35a4683822a 0x9e08c80268d4f 0x6e21d4c37f0751) (w 0x4340ac410f821e 0x4460888372821b 0x18120acc0590d65 0x90413d41b987e2)))) (q (q (q (w 0xdce12186c484f7 0x2238c4710001 0x11e403c400188de 0x46e23e811a80f3) (w 0x1e2237c48908f5 0x13ac24040798912 0x6270800088f3 0x91a238c4ab08e1)) (q (w 0x44c00742478956 0x486090800e8227 0x3a08cc119001d 0x45c0074115822a) (w 0x47e08f800e822f 0x3a23dc543001d 0x151c007447d8a92 0x1226290800e8903))) (q (q (w 0x3a255c54b001d 0x13cc00744e18a8a 0x1e003812e801f 0x4ba005c00b025d) (w 0x914088400d801a 0xe041bd411186fa 0x9e1c08026825f 0x199a0acc3f702b1)) (q (w 0x9fc376437b8006 0x13ae252849086fb 0x13ce0058007022d 0xe961d283a708fd) (w 0x5ba1d3c03b02dd 0x148610e821902ee 0x10ba2a1c2e70d71 0xcaa2a2c42905d2))))))) (q (q (q (q (q (q (w 0xfb423545478cb2 0xacc01c82928a93 0x2ec10c42b3856e 0x28404e81188a97) (w 0x199e04082e08c0b 0x10ba359c08705c1 0x1c33546b586de 0xcda35cc00b001a)) (q (w 0x27c08a46c585aa 0x1bce27583248ddb 0x1bd6193865905ed 0x118a37bc2e908c5) (w 0x6408946f98452 0x91e12384c08df7 0x1272260c3db0dd1 0xdc417a83c10d22))) (q (q (w 0x1bf616c827f04b6 0xf2a37fc1e108c9 0x156c35c47018532 0xd4c1aa82548d73) (w 0x476175811c86a7 0xc9412b82d50605 0xb6417b43038bba 0x104c13784108e07)) (q (w 0x1c1e1ba83ca8e0b 0xb7621d82dd084d 0xce221dc43d0851 0xfac304470986ba) (w 0x1c2e1f9846a8c13 0x1c361cf826b072d 0x52226fc4df06d1 0xa64374470f87d6)))) (q (q (q (w 0x72a383c3750e0e 0x87410d871183aa 0x9b413986088e27 0x1c5e060821a8e2b) (w 0x96c17a471982d6 0x1c760b1821a8e37 0x7b238fc2910671 0xd2c12a4721838a)) (q (w 0x91c1d4434b869e 0xd3e2478406848f 0xce416a82790d19 0xec412a43a9866e) (w 0xc5c18a82548763 0xe541348020862b 0xc6c18c8254862f 0xbac14f85de8633))) (q (q (w 0x110c0fd84528637 0xf7c1138464872b 0x177e1ac846a891f 0x85c10d80830395) (w 0x1c8e0fd84548d1b 0x1c9611081bb0431 0x1c9e1ef822d08c9 0xebc394c1ff08b1)) (q (w 0x10440a684588e57 0x1cb61ed83eb0766 0xca21f3c3e708c9 0x1c6a30ec3690c3a) (w 0x10e4391472f85b2 0x1cc60c184628e47 0xc0e32a84a30605 0x1cce151829b0669))))) (q (q (q (q (w 0xc54399834d0dbd 0x132218ac2df06b2 0xa7c12a434d8c36 0xd660e28218853f) (w 0x1182264c0cd0435 0x1acc214473387c6 0xc3417b46b3884e 0x1cde1fc846a8e6b)) (q (w 0x11da39cc0370569 0x13941b4447786de 0x1cee125835689cb 0x103a352c2990d49) (w 0xb24342473d8536 0x1c5408e82548593 0x72410e411d87b6 0x135614c84d484ab))) (q (q (w 0xdb2342c25705f1 0x101620287158962 0x136a1afc35f08d5 0xd8c235473f893e) (w 0x1d0e12783e88e83 0x1adc258c4b10811 0xb6417a46b7858e 0x1d1e30182188e8b)) (q (w 0x1d26192865905f5 0xdf23a5c44308a9 0xb8a379c27f0de6 0x604230474d810e) (w 0x11261d184488e9f 0x155a022c29d0089 0x59410d429d861a 0x1d4e0fb857e8ea3)))) (q (q (q (w 0x1a3aac1670439 0x5ac10e47578382 0x13dc0d6857a8eb3 0x33419d475b8582) (w 0x1d7e0ea821c8ebb 0x2c31447618436 0x1b2a3b1c575001a 0x1c3b147658686)) (q (w 0xbb417284268ec7 0x15602a81968ecf 0xae23b4c1670435 0xb94170476b80ba) (w 0x1b1c0a081988edb 0x1d1416c865a8edf 0x65c34181988cb7 0x1dce0d681968ee3))) (q (q (w 0x199a3bac065056d 0x189c33d42e585ca 0x19ee14b82928ccf 0x1cba3bbc2c30d99) (w 0xbd22a3c2d90a8e 0x18a23bcc32b0cb2 0xa3a3bdc0c9018a 0xa6e1e883cd0536)) (q (w 0x1d8a3bec6570555 0x17c41c747638aea 0x17c60fb83a3089a 0x1d40aa82770025) (w 0x1e0609a81928eff 0x20e10d8083042d 0xcda3c1c6590649 0x12e420e46318c62)))))) (q (q (q (q (q (w 0x7640e544b98722 0x1fc00b81168f0b 0x48c0d383b88f0f 0x1e260f5821c8773) (w 0x1fc08b478b8332 0xce4173829e8f1b 0xada133c2670676 0x1c4a33dc6a70cf6)) (q (w 0x9c0cc471382ca 0x1e461f881948f1f 0x662024c0d70091 0xe7206bc1150226) (w 0x95c1c8479384e6 0xae413382b48f2b 0xad60ec846084cf 0x1a2a387c70f08d5))) (q (q (w 0x6c1cf468b83aa 0x27430a40198032 0xb9c19c401b8142 0x29a373c6e705c6) (w 0x1e323cbc0030012 0x10a23ccc1ed0142 0x97c34c479b8292 0x1bdc318425f87de)) (q (w 0x992318c24b0692 0x9ac13242cb8596 0x1a66134826484d7 0x19362f4864d0ad1) (w 0xdb2202c2c10809 0x177237bc2c10efa 0xf3413c83d3069e 0xca21a7c2c107a2)))) (q (q (q (w 0x11f2259c3430966 0x1df62e5800b000e 0x163400580070a6d 0x13ae27582aa8f3b) (w 0x1c08a81130325 0x186c26d479f8016 0x64c01a86fa8f43 0xb6436546fb832a)) (q (w 0x1e96006879c8f47 0xe041c382530d65 0x1ea6064821a8f4f 0x1e7a37dc0830df5) (w 0x1bec10d479f801a 0x118417783768df7 0x14ea3d6c4650f57 0x59400387af801a))) (q (q (w 0x1eba3d8c5a302b6 0x1ebe2d180070016 0x64a3d9c05f0a75 0xb0c25947b587e2) (w 0x1643d947b784fe 0x57402f81148f67 0x69c3da83f1032e 0xd84185859c8f73)) (q (w 0x96c16c84b88f77 0x1396272844a8973 0x14ea3dec0f90f6d 0x1aaa3dfc0c50192) (w 0x82411a81d303b6 0x8dc2c046ab8ad2 0x4ec09f85510f7e 0x8d43df85808f83))))) (q (q (q (q (w 0x1f043268569027a 0xb0c13f86e48f83 0x17f62fe85808dcb 0x16723e1c70d04c1) (w 0x16023e2c5a504b6 0x8d40af86930436 0x80c10285690f5e 0x15a2102c3f70402)) (q (w 0x16043d7823503f2 0x59c0af814d0f8f 0x1f261fb8199032e 0x1f1e0b3815f0f8d) (w 0xd8c2ce825b0b35 0x81435547cb86c2 0x25c04a81410f82 0x85a0a0c7c9028e))) (q (q (w 0xa642fb420583b6 0xd743dd828f0896 0xaac249848708d6 0x17de13c859b058a) (w 0x16a40d386210771 0x1f1c1ef83cf0bee 0x8040fe87af0b5a 0xfdc2d181ef03f2)) (q (w 0x13ec03280590096 0x64a2fbc14100ae 0x1ebc3ddc14d028e 0x59c04181db044e) (w 0x17dc2b482350b02 0x5061fb81410f66 0x89c1ef87ab091d 0x58c1138217038a)))) (q (q (q (w 0x8040fe85810f5e 0x1544326823703f2 0x10bc2d541418282 0x12a20fcc2d502c7) (w 0x1b9430b45f38be6 0x2543df45f78096 0x74c0ed82190f57 0x25c2b482350b02)) (q (w 0x65c0a687b08f83 0x89c34647c78332 0x1f1c0a387af0f62 0xd0c2fb87c10f93) (w 0x414084852909f6 0x19340a085a701e2 0x25c2b482350b02 0x23404781ca8f9b))) (q (q (w 0x8a405d80dd0432 0x23619e83430a52 0x167424882d90de1 0x9fc16183610556) (w 0x15c30b863f09f6 0x8d4326804b00be 0x1eac355408f8ad2 0x23a248c1250406)) (q (w 0x1f343e087c9011a 0x19340a085a70b56 0x25c2b482350b02 0x3e41a185f6811b) (w 0x13ec10c860f0a52 0x16402b87bf0c06 0x8d42c0864d00be 0x1d3c0ca408f8ad2)))))))) (q (q (q (q (q (q (q (w 0x8243d88227086e 0x8263e381470f5e 0x10ac2fbc2e705c1 0x82231fc36108c6) (w 0x167c046808f0922 0x160432681410b4e 0x23604b8569046a 0x74c0e487b30411)) (q (w 0x72604987b2811f 0x23c10c81db0412 0x160404680cd0c9a 0x23e04b8569046a) (w 0x19340ed81c90f91 0x25c2b482350b02 0x19e43e441c9811e 0x5940e981cb010e))) (q (q (w 0x23c0e4821b0432 0x1604046835d019a 0x25c3268569046a 0x1a6c1bb40878282) (w 0x1ebc303817b011b 0x24c0e5820103fa 0xfa2047c21b0432 0x11840b782a307e2)) (q (w 0x23a0b7c60708c6 0x3240b7408f8f56 0x74c0ef8219042e 0x23e0438141011e) (w 0x1efc108805f0321 0x87404981ca8283 0x51c0fe864d0282 0x76c11387af029a)))) (q (q (q (w 0x25429d4141811e 0x5040b7c1650126 0x89c3d781fd0c9a 0x1932047c08f03b6) (w 0x5be0b78141812e 0x3cc32687b30c95 0x21c234816f04aa 0x117a043c7ab011e)) (q (w 0x25c2b4408f8e62 0x21e0438581046a 0x5be0cc815f0ee1 0x94c1c2835708bd) (w 0x1b920e4c38704a2 0xfc41dc42098686 0xf7c1e6421187c6 0x86a12ac3f702be))) (q (q (w 0x4ba1dcc15b0d26 0x12461ce839b07e6 0x2a325c3f708d5 0x65433e83b9029a) (w 0x18a4077816508d2 0x17a42b385750c32 0x25c04a8093015e 0x21c1188233045e)) (q (w 0x8160e98204815f 0x17a60a681470321 0x8bc2b380950ef5 0x21e05780870462) (w 0x2be16182c70b71 0x13e429387b70b11 0x32c2dcc5910b0a 0x16e233cc0b30192))))) (q (q (q (q (w 0x16e605980c5018e 0x122429b87b70c91 0x16e400784e10a7a 0x21a2dcc0b30cf2) (w 0x18042fe4087812e 0x19e61fd846a8bfb 0x1a4e07f82c70bd9 0x142427a855d0ac2)) (q (w 0x8bc3d7469b8aca 0x8d42b446ab8f3a 0x149a2ffc5ff0b02 0x9fc15445278686) (w 0x1cc605285fe8de3 0x193e07780a30c9d 0x17c02b8059001d 0xda41a683c4801f))) (q (q (w 0x13ea1a6c34304fe 0x1bb23a7c4f70462 0x15e23cec1650146 0x1cc23d5c5a70462) (w 0x8c430c47c18f3a 0x18660c2805f0f66 0x193e04f83610c9e 0x81a14dc3f70535)) (q (w 0x1f0430c85e9040a 0x27c05280870e62 0x1ebc11986b88f83 0x1f1e114810a8d73) (w 0x1f043e4c0a50c99 0x1f360b0821a8f83 0x32407780370435 0x3bc3c382188f9f)))) (q (q (q (w 0x1f4621b84608f0f 0x96c162804f0c5d 0x126e24d8702809f 0x15da317c3710aed) (w 0xa8402347d384b6 0x1e1a150c06d00e6 0xa8c1f447878f9e 0x8c404a850e8f9f)) (q (w 0x1edc3ad84b28fab 0x25428544b384fe 0x164299475b8faa 0x18a23dbc64d0a67) (w 0x11a4049819502ca 0x14cc3bd864d01de 0x75427945338c9a 0x66410d821d028a))) (q (q (w 0x24c1dc862902ca 0x14cc3db80ef08d2 0x19342ba877b0a16 0x1e9c27945338eb6) (w 0x6540cc81d5028a 0x1c4c10d821d0772 0x3bc234835d06c2 0x14ec32680c902ca)) (q (w 0x186432646298126 0x18a631480930f4f 0x822372c0f90dc9 0x18a428740f981f2) (w 0x8263ad85330462 0x1b0a299c20d0c1d 0xe7407f85a50f96 0x6ac0a784fb015e)))))) (q (q (q (q (q (w 0xc341b184690352 0x1c0c16c87828c53 0x70406e85ab067a 0x86431487af03ae) (w 0x166c186827f0a66 0xd7405d859d0b3e 0x1b0426f453386c6 0x3742be833d0eb7)) (q (w 0x88410c81d70382 0x1e0e104830d0176 0x2bc1ce87d30d85 0x6a40d5814f09ee) (w 0x15b418687830ec6 0x14cc11881010ade 0x65c0cc81670f56 0x29c1dc801f003a))) (q (q (w 0x1864077846906c6 0x824054864d0c9e 0x59c14d45338176 0x169411885768537) (w 0x18a6314859c8aef 0x15bc2b8837d0ad9 0x19542bb86290462 0x53c1b5839d095a)) (q (w 0xd7423481b3015e 0x19e07f806706c6 0x1d8e3d782310ec5 0xb5416c836f02c5) (w 0x166c18684df069a 0x15f20b1c59d0b3e 0xb54360836f085e 0x15b418684df069a)))) (q (q (q (w 0x58c118856f0ae2 0x1d6a0b1c36306ba 0x1d6e2b7857d061a 0x167c2d5830d0935) (w 0xd743ad82310b3a 0x149411885288eb7 0x1d6c0e081628a4b 0x167c31483430f5e)) (q (w 0x704279462986ba 0x19c3ad81630356 0x8c42ba85710686 0x65c1ae80ff0c52) (w 0x6640b387ab02ae 0x58a033c4690c32 0xd0c0d4875b0eae 0x8c42ba857109ee))) (q (q (w 0x149403380f70c52 0x6640ab81670f56 0xee400f801d032e 0x3bc234835d014e) (w 0x2a4326864f0c32 0x15da033c5330412 0xdbc1ba81310722 0x9640b383d10332)) (q (w 0x9e413f827b0f56 0x15f425184b70652 0x1b0416d82d7095a 0xc341a186cb06d2) (w 0x14c423483630ada 0x9ee2b480f50ae6 0x15b216bc3f70bf1 0x32433d81970966))))) (q (q (q (q (w 0x1eac00f856901ea 0x4413d801d05ae 0x193c2b780cd0ae2 0x19343bd82090166) (w 0x12a424a85dc8023 0x96c13f827b8652 0xff42bd85770ada 0x1eac00883f107f6)) (q (w 0x3342b8801d05ae 0x1dec059864f0ade 0x3342b883430c9a 0x96c1a1827a8023) (w 0x188c2d4857704fe 0x9ee0c283f107f6 0xc3437a870303f1 0x1a4431283c506de))) (q (q (w 0x82419484a9094e 0x66410981570166 0x166c1a1827f0c9a 0x32400f801d0cf6) (w 0x3342cf827b077a 0x44118864f0b3a 0x18720fcc64d0166 0x3dc186834304fe)) (q (w 0x8240fc83630b36 0x1934327859d0166 0x33400882310b3e 0x1eac00e82d683f3) (w 0x44118853b03f2 0x14cc32686190a4a 0x82008c0670192 0x167a033c24d0706)))) (q (q (q (w 0xd0c0fcc5710462 0xd743d580f702c6 0x55c04f82090a4a 0x3bc03f821d02ce) (w 0x8a43268011018a 0x44062807f0432 0x16ac16c86f282c7 0x1842104c59d0b3e)) (q (w 0x149213dc011018a 0x20433b42db8686 0x12ce004835d0953 0x12cc0fc82db0dc9) (w 0x31410e81670f56 0x185c032804b0022 0x19340b180570e9e 0x4403f827b0a4a))) (q (q (w 0x11843e784628023 0x65a13dc1df02c7 0x65a16dc019027a 0xa7a259c017003a) (w 0x9cc370429f85de 0xdaa177c45308aa 0xdc0b844f78582 0x48c3dd8525832e)) (q (w 0xaa2298c14d028e 0x1a22299c2f50c56 0x11922b9c3db0dfe 0x117a14fc461053e) (w 0x30c19b45758886 0x17e61d783968bbb 0x119a08dc4850235 0x14321a9c353045a))))))) (q (q (q (q (q (q (w 0x15a2233c5970622 0x1e6211ac235045e 0xc3428f44858226 0xc4c28a451f8616) (w 0x185e186859c8c23 0x9bc1db840d0f21 0x18a6353859a8c33 0x82437982d5085d)) (q (w 0x143a104c59f0b3a 0x8d4052822f0c2e 0x147c30885c08c2f 0x17061fd86648a3f) (w 0x732308c0370325 0x6420e6c1ed00fe 0x25c2ff462b8096 0x185e30b820d0c9f))) (q (q (w 0x1082308c611032d 0x199616c87030e7e 0x52e0a7814b032d 0x9ae1358619056d) (w 0xa4e12482930bc5 0x86230cc0590cdd 0x96c36141bf837e 0xc1422c851e8cdf)) (q (w 0x1b06118856c8d13 0x9fc1b885f30655 0xe0c18e84508be7 0x1b86126838704a6) (w 0xb641c8865f05f5 0xff4360465f86e2 0x1e32360c1850c46 0x1b9610c821b02ca)))) (q (q (q (w 0x15be2b782310b39 0xdfc11f8259048d 0xca61a18328848f 0x1bce124824f0639) (w 0x112172c2fd05c9 0xfdc32840458066 0x6e052801a85fb 0x13ca05ec35d0179)) (q (w 0xfec3c044f3801a 0x84609582108ca3 0x18c237ac3fd0edd 0x19c4177463184a6) (w 0xd4e095835285df 0x19ea123c25b048d 0xd6c133467b86c6 0xd6e1bf83a484cf))) (q (q (w 0x1c4a135c3fd04d5 0xfcc383437f8012 0xfce032867a874b 0x9aa31fc35d0c7d) (w 0x16343d2426b8d8e 0x1bfe16c87648cf7 0x19e2383c35d08d5 0xfc4235471386c2)) (q (w 0x15b41fe87408e7f 0x1d060bd81708adb 0x1a8c0ca83c9007e 0x18443a043c980ca) (w 0x42400a47418326 0xc4037807104ee 0x13ec02b819502e2 0x1d041f1859b0586))))) (q (q (q (q (w 0x8bc20984150792 0x8342fe83f10576 0x9de16184fa82e3 0x65409c81690a75) (w 0x2741e4c7b3032e 0x8342fe83f102e2 0xa3a0b8c235045e 0x27411a4741852e)) (q (w 0xdf4383859e8eaf 0x96c17c849d092a 0xf242d381710c2e 0x2942ce813b0b4a) (w 0x1ecc11a83f1032e 0x8bc10685fd0eae 0x1a8c16586a682e3 0xb2c0b8859a8597))) (q (q (w 0x4e429d803f014a 0x1ecc0cb81950276 0x8342fe83f10eae 0x1ba20b8c235045e) (w 0x9461c08251070a 0xbba374c43708a5 0x4ec1774757886e 0x10e40ae87ae85df)) (q (w 0x4cc09c82ef0a76 0x2743d98197032a 0x1dbe04e87b28eb7 0xdbc216477b832e) (w 0x12ec17a839105aa 0xb1415684930c4a 0x15c2cd84fb04b6 0x8bc30b804b00ca)))) (q (q (q (w 0x1e6a25dc20d0bfa 0x10dc25d819502be 0x7fc2ce87af03ca 0x16a43ad87c103f6) (w 0x4ec2d2813102e2 0x8d410685fd0ef6 0x57408f44bb845e 0x71e0de81c70f5e)) (q (w 0x8d22fdc4ad0bf5 0x8bc10685fd0ede 0x14ec07884e68eb7 0x8d430b809d0d86) (w 0x169a273c22f0b3a 0xbe41e4849d0d52 0x16ac30b825b013a 0x4ec2d281310976))) (q (q (w 0x17f411a875b032e 0x1672354c22f041a 0x8bc354877b814a 0xa4c13246a9846a) (w 0xfc26b429387e6 0x166c04e80a50a76 0x4ec0ca822f0d52 0x8d43ad81970272)) (q (w 0x32354c20d0bfa 0xe841e4815f072a 0x12f413f838f0b4e 0xb0416c849d0a66) (w 0x16742cd859f0e8a 0xd841b1835d0f96 0x4ec09985a50d52 0x1d6c0cb81950262)))))) (q (q (q (q (q (w 0x168c2d485fd0b56 0x8d41178617041a 0xca21e4c4bb02e2 0x32c294859f04fe) (w 0xda2194c0b30172 0x185c2cf8339067a 0x17f43d980ef01e2 0x9e413f822f041a)) (q (w 0x129425683290dde 0x127424c8627092a 0x167429d825b05f2 0x169c05080a5013a) (w 0x188c1fd83f70b4a 0xf2423485a90bfa 0x8bc30b8237041a 0x13ba194c171046a))) (q (q (w 0x11a430b8339067a 0x167c13c83fb0b4a 0x17f41fb85a704fe 0x8bc11b8623041a) (w 0x12ee050853a8793 0x167c1e480cb018e 0x8dc311823504fe 0x8342fe83f70b4e)) (q (w 0x125437743c9845e 0x96c30b82f9093a 0x8342fe83fb0b4a 0x1aa611782370c46) (w 0x8bc11a877b0792 0x95c12d86288793 0xfc2d283a30cc2 0x65c0ca81310276)))) (q (q (q (w 0x2742ce87b30a76 0x8d430b80a1014a 0xf242d6820d0bfa 0xca40b8822f0b52) (w 0xe5c38683ba82e3 0xeee04e81148653 0x96c1d1866705f1 0x199e02f81168c53)) (q (w 0x3ba386c2c10cdd 0x29413247458172 0xd8c01f82b90bc6 0x178e2a186b284cb) (w 0xf341e5803f02d9 0xf2e178809082db 0x15421e6c7070ab1 0x12123adc237045e))) (q (q (w 0x1dee077803d0142 0x1e063cc81390225 0x167c05b83430c39 0x41c2948781050e) (w 0x185c04e877b01e2 0x1d6c2cd8057046a 0x66205bc279045e 0x1876351803f03d2)) (q (w 0x14ea3c1c0a10469 0x8bc11a8783013a 0x15c11a861d0f23 0x28406b461d8eb6) (w 0x187405b479b813a 0x188c2cd83630d46 0x1d6c117823709f6 0x2de15d82c70582))))) (q (q (q (q (w 0x1de2163c09d0f01 0x18c340461d85b2 0xbbc0f6406387fa 0x35a177c1bd0872) (w 0x185c2244681801a 0x112605b81710336 0x5c40cd86170999 0x12ec11a44cd816e)) (q (w 0x1aa40cc44bb845e 0x8d402081e904f2 0x8bc3e0859d0eb6 0x167c1a182088f4b) (w 0x1e9405c80cb0a52 0x56431180270b4e 0x12ec0f481e70332 0x8dc3d985c10b4a))) (q (q (w 0x5d43e080b70eb6 0x8d40fd87af02fe 0x8260b8822f029a 0x82225dc7c3073d) (w 0x8d411785ad013a 0xc14484d68413 0x1ede032879a8f4b 0x1941b180a50f49)) (q (w 0x100416984588f87 0x1ac1b1875b00ca 0x1b0a169c2b102e2 0xb4c15987cb84ae) (w 0x9ac3bd828301e2 0x1f0c052859d09ae 0x1edc001800904ca 0x188c2cd836300ca)))) (q (q (q (w 0x1d6c11a8617046e 0xdf2159c22f016e 0x2dc30b825b0c5a 0x18b6052823485a7) (w 0x1eba277c61709dd 0xbbe17784370c6e 0x18de0c581690f31 0x1c9c1a782ef06f1)) (q (w 0x13bc19e83430a52 0xfdc12d84010336 0x167416985a70c6e 0x5c43ad83890c5a) (w 0xe24159822f046a 0x198a159c22f0b3e 0x13140a786250d0a 0xdbc09783c5038e))) (q (q (w 0x185c153827f0976 0x8d409d83fb02e2 0x8bc2d3859d0eb6 0x95c27342d382ae) (w 0x166c1b182b905df 0x5642e0803f05a6 0x1e6405080a500b2 0x16941fd813b03da)) (q (w 0x8d4117859f0566 0x99a159c0b70eb6 0x1943db80cb050e 0x99e2d186230b36) (w 0xb4e09784250675 0xb4c25d866f0b49 0x294077859d01e2 0xfc01d81ed0006))))))))) (q (q (q (q (q (q (q (q (w 0x8340c6818b0d06 0xa9c1ae80b70c2e 0x5c43ad82b304ce 0x63611b822f046a) (w 0x101c15483bf0721 0x12742398495097a 0x1640cc813105f2 0x1d6c0b8819b0c2e)) (q (w 0x17042d2825b016e 0x167411b8267031a 0xacc1638059014a 0x8bc2d3875b046a) (w 0x1a41528048831b 0x126020833902fe 0x5c40c786a904f2 0x2942ce835d01de))) (q (q (w 0x1d6c02c82350196 0x18dc0244069845e 0x3bc034818d0516 0xd7416380590196) (w 0x8d411785ad0566 0x126104875b02e2 0x14a2034c27f0655 0x1b0c07880f701b6)) (q (w 0xc42d2866304ae 0x6641d083a30076 0x7a426681db03ba 0x185c0f7814d0416) (w 0x111c1e480b702e2 0x1ecc04b850f0092 0x274050853b0eb6 0x8bc11a80a50b3a)))) (q (q (q (w 0x71c097832882ff 0xbe431385fa831b 0x53c27d866304ae 0x5c430b818d0352) (w 0x167404b850f0802 0x6640bf81ed014a 0x1ecc02484470792 0x274050853b02b2)) (q (w 0x5fe117875b046a 0x102412d84970995 0x169413283a30b36 0x66c30b819902fe) (w 0x1241e480b702e2 0x28429d875b0f66 0x8d4052859d013a 0x10b42d5417f845e))) (q (q (w 0xe3416a841b06de 0x132c31384b705ee 0x11241d184310812 0x4c409d81eb0b4a) (w 0x8bc30b859d02fe 0x2dc3ad81710336 0x12611a80a50092 0xe5c25d840d0d45)) (q (w 0xae415d82ee816f 0xfc00183630d46 0x1e4402c8199014a 0x5fe3ad82350276) (w 0xb5419e80f109bd 0xd7419d8339017a 0x9fc012859f0a52 0x1a441e283c3052a))))) (q (q (q (q (w 0xbe4250849d08de 0x166429c861704ae 0x16a40d684fb0b42 0x16740b8875b0092) (w 0x8bc2cd8235014a 0x2f613f83c4804b 0x1c1c271859f0986 0x9433183a1089a)) (q (w 0x5642d3802d0c2e 0xfc05b836f02ae 0x16b4043850f03de 0x1ebc0bf859b03f6) (w 0xec05281ab034e 0x1e4400180590332 0x12411785a90276 0x7b411a81710eb6))) (q (q (w 0x29405b812f037a 0x1640ac8199007e 0x6ac3d787910006 0x8bc09d85a9034e) (w 0x1243ad8171046a 0xe441b7843a804b 0xbe424e80b7897a 0x185c0de81ed0262)) (q (w 0x5c40d581a70f5e 0x1d6c165859b04b6 0x942d280490b52 0x8bc11a80a50b3a) (w 0xf440b4879a82ff 0x5fc1bc875b046a 0xd74273418d804a 0x9fc207859f0576)))) (q (q (q (w 0x55c1e183c507a6 0xe2c09883a10332 0x127425e86910722 0x1242d4861705f2) (w 0x2942ce825b0eb6 0x942d28371046a 0x6342d3818f845e 0xb2c2cd817f0b56)) (q (w 0x9402485a90eb6 0x5fe1178235014a 0x63c0c6c43b0b55 0xb2c2cd85a70292) (w 0x5fc0e980a5004a 0x6ac0d387af046a 0x5c43ad80490b52 0x7a40ac418f845e))) (q (q (w 0x1d6c0bf818f0f36 0xb0c154417f846a 0x96c17c849d092a 0x13ec30b82890b36) (w 0x1d6c02485a9035a 0x8d4052859d02e2 0x8bc01285a504f2 0xa3414b873c831f)) (q (w 0x96c33083a10e0e 0x1242d48617054e 0x4c40c780a50b3a 0x1d6c3cd803f0332) (w 0x8bc01285a502fe 0x197c0c641c7846a 0x16a40d581a70f5e 0x16740b8875b0092)))))) (q (q (q (q (q (w 0x10b20c6c22f0b3e 0x1c0c16a85ab087e 0xdb4256862705ee 0x95c3ba82bb0592) (w 0x3bc2cf80f1031a 0x71c2cd8363050e 0x5240cc813103d6 0x1e6c0c7803f0b4e)) (q (w 0x185c052859d02fe 0x942d285a3046a 0x16a40d581a70f5e 0x8bc0b8875b0092) (w 0x1a9c01e879a82ff 0x6360bf875b046a 0x8d415880a50595 0x1d6c02485a9004a))) (q (q (w 0x1e6a0c6c18d045e 0x166c1b1818d0d92 0x5fc117875b046a 0xcf42b985a6831b) (w 0x185c30e865b04fe 0x16a40d581a70f5e 0x8bc0b8875b0092 0x7ac05b85aa831f)) (q (w 0x167c0c7849d0262 0x32c12d82f90332 0x2943cd859d0076 0x185c0bf80b3031a) (w 0x1ebc01285a5046a 0x1242d481ab034e 0x1dbc11781710eb6 0x1e0c117875b046a)))) (q (q (q (w 0x941f885a8804b 0x96024875b045e 0x1cca024c3a70431 0xe6a046c3e3011a) (w 0x46205bc2570742 0xe04003800b001a 0x5fe0dd84f282e3 0x1bea0c6c00d0225)) (q (w 0x109a0c7c16707ee 0x6b40ca41c785be 0x8520eec3f103a7 0x1c82104c2210376) (w 0x4a413d422f803a 0x8de1888702846b 0x58c3d6874306ed 0x9bc136845882c7))) (q (q (w 0x306060820884cb 0x5c2104c13b03d9 0x862133c1fb03fe 0xfc222426d8446) (w 0x44286426f8076 0x284283427b804a 0x342834289813a 0x146400385190016)) (q (w 0xa560ad8082851b 0xa5e00680070229 0x3400580070a79 0x9fc2a342a58b6e) (w 0xace1f586868563 0xae624483430a81 0x2c006800708f5 0x343be42cb8b8e))))) (q (q (q (q (w 0xe1c1c1845085a7 0x67c2ed85a885df 0xca60e2842a833f 0x74a1a7c619058d) (w 0x4a432241d380ae 0x6940d4853e8713 0xe9e20c81cc871b 0x43a0dfc0bf037d)) (q (w 0x6425d410f8236 0xefe05c80aa8237 0x17e21d5c3ab08a5 0x151417043c9826a) (w 0x4c40ac43d1885e 0x103621b84628803 0x1c1a20dc0250b0d 0x1104164442f87ee))) (q (q (w 0x5d40c083ce8593 0x10541f283b08303 0x12cc3c643b18826 0xf9609d81ed0c22) (w 0x10560ef81db08c1 0xa7a21dc3710841 0x9cc22a429f8e0a 0xede1ca8443076e)) (q (w 0x7b221fc1530db1 0x732222c1d503b6 0xb6420f44498266 0x11460b28716883f) (w 0x5ee0c1817b0435 0x1b0a1f0c3e1079d 0x96612c8309057e 0x2bc27f82c10a01)))) (q (q (q (w 0xc261d7839c815f 0xc72244c30d0a1d 0x115422982eb04e6 0x7c43a9850a88ab) (w 0x7c40fa850e899b 0x143c119850883e3 0x6a4099819683eb 0xa5e005829689cf)) (q (w 0x1392277c66d0b95 0x11842328431067a 0x126024821689cb 0x1c72169c5cb05a5) (w 0xa7c1d844ff844e 0x86c39981750882 0xa7e234822702f6 0x13cc0e2817b0f59))) (q (q (w 0x14ea0bdc63b0432 0x140633583b18466 0xc2c26782330b59 0x1cbc2ae453f85e6) (w 0x151e2ac85550ac6 0x12c616084b109ed 0x171e27982970439 0xd842ab82330b39)) (q (w 0x73609b81cc8bb7 0x8bc1e886430231 0x4641e845f9838a 0x1f322fdc1c5045e) (w 0x4dc14b4617844e 0x17ac10e826d0292 0x185c0e2872107a2 0x2c0bf826c8c2f))))))) (q (q (q (q (q (q (w 0x86c0bc80da8c3b 0x89c2e340db844a 0xd541f345c78446 0x8b43e84355845a) (w 0x51c1cb43e787be 0x46a0a3c46902a6 0x7c25d411b88d2 0x178a31bc39f0c5b)) (q (w 0x178e2308463078e 0x19ea15ac2b50f59 0x1202115c22d0456 0x8b60058007001a) (w 0xd0c231860f0a51 0x6bc27d463b867a 0x11a415d82c30826 0xcbe1978464835f))) (q (q (w 0x6ba321c3430a51 0x6be16085a907c6 0x1022322c6250e05 0x11542314247848e) (w 0x99613282d08cb7 0x1d43bf827508b1 0x4e08380430026 0x1502021c0bb0cf9)) (q (w 0x1d6006800b000e 0x1d2116c5c90459 0xc4c2cb40758b86 0xaec16086a084eb) (w 0x7ec3a542d188d2 0x5ee05d817a8a83 0x18fa03dc07b0121 0x2422e1c437038a)))) (q (q (q (w 0x3b403940918882 0x6c4168815501ce 0xb0416185a909f6 0x1ce1b1859b0576) (w 0x86406e81c30795 0x1bfc2d541558176 0x14a405985e30797 0x10c33e82050092)) (q (w 0xe24105817f03be 0xc341ae859f0b46 0x17f41b0859d0a1e 0x16ac218841e8093) (w 0x86c0da81c50c0e 0xf2c29443898432 0x2cc06280bb0b86 0xdb425686750712))) (q (q (w 0x1240fd86b9035e 0xd742cf83630b36 0x16740a0850f061a 0x36a024c5fd06c2) (w 0x1ae40e186070122 0x10c0bd82190436 0x3c407b85290176 0x17f40a0850f0092)) (q (w 0x76c11386b88087 0x16aa021c5fd0086 0x8640e280498936 0xc341ae859f0176) (w 0x122048c3610b3a 0x2441ab82e70652 0x10c4231863b0546 0xd742cf84e50bde))))) (q (q (q (q (w 0x941b0859d061a 0x2ec0f382188123 0x143c04880f70a52 0x16b40f785fd0282) (w 0x5340a982d103fe 0x2461b1859b0086 0x12419482d509bd 0x3dc1a185ef0862)) (q (w 0xb4404882290a52 0x7fc0a681530b5a 0xd8c2cd81ef0086 0x143c186835d0b3e) (w 0x17f41b0859d0282 0xe243d0836c8087 0x2ec39286b9035e 0xd742cf83630b36))) (q (q (w 0x16740a0850f061a 0x17e2024c5fd06c2 0x2461b0835d013a 0x14a406dc3430935) (w 0xd742cf8049035f 0x16740a0850f061a 0x10c04885ab06c2 0x99400940498bfa)) (q (w 0x5ec0ba8355053e 0x2ec392821b0d72 0x3dc07f852909f6 0x50428783630092) (w 0x4e02185fd0b46 0x4c11382230d71 0x191425740138bfa 0x18ec0aa85288093)))) (q (q (q (w 0xd9c07880f7067a 0x2442d5804906da 0x143c186835d0b3e 0x1cc09283610b3a) (w 0x17ec3df86168123 0x1242d5809d045e 0x8a429480f706da 0x10c00980730122)) (q (w 0x167418680250bfa 0xd8428785a30b3e 0x4e0c2814106ba 0x194a021c2750a19) (w 0xed418e407389e6 0x24637486410ece 0x5561f583db02d9 0x177410c86310e99))) (q (q (w 0x732061c0c306a2 0x1c0c6416d824a 0xb9421341758016 0x13e20bdc4370c82) (w 0x165c2c785930d26 0x7362938588831b 0x99600f82ff0915 0x161a0d0c1a10d6d)) (q (w 0x1e6213ac50d061a 0x143209fc485027e 0x9c4015418d831a 0x14da015c06d00e2) (w 0x1b04326406d804a 0x67e0c2819e80e3 0x6fa138c0970511 0xfb436741bf8442)))))) (q (q (q (q (q (w 0x8ae114822a8513 0x182a14fc3630ee9 0xfc40e942d187f6 0x8d60ed823483a7) (w 0xfca17fc107077d 0x1fc2f2435587fa 0xed61fa87a48713 0x2321dfc3fb07c9)) (q (w 0x8a4061408d8252 0xf2e01285b88187 0xa7a149c3630525 0xff4149429f87fa) (w 0xf9601c86e68527 0x1c7a1ddc0a10775 0x19dc17182e7049e 0xeec08b821c87e7))) (q (q (w 0x3bc04e801707ca 0x1e8c23e43f5819a 0x2cc32482b90c2a 0xe8c0d042b98192) (w 0x107e1b886648343 0x161a272c1b50429 0x70c08b446788ce 0x161e18585868a4f)) (q (w 0x112202ec05d0769 0x14940c943b5824a 0x14962c385968893 0xaa2c3c1330c21) (w 0x141a0bcc19502f2 0x13ea2dcc53b03ee 0x8cc2d285a90342 0x15440fb869a8343)))) (q (q (q (w 0x13ea0d0c1f50342 0x2ec15c45c381fe 0x1ecc081800e8573 0x1efc08085068bbb) (w 0x3c42ee80ef0192 0x40428645dd813a 0xa1c1ff45e38b02 0x8cc2b045e58516)) (q (w 0xbfc32145ef8b52 0x2742ce83b10936 0x187c37345f9814a 0x16741d8859f0e1a) (w 0x684052809d0bf2 0x1efc2d585a50aa2 0x13ec02885008343 0x3c407f809d01de))) (q (q (w 0x25c0fa87bf0342 0x167404d850e81ff 0x3fe07f830b0626 0xbdc06486c50ab1) (w 0x2942ab84ed046e 0x189c30d86d1067a 0x7dc22684e309d2 0xe8c2b181f50202)) (q (w 0x25c07f82330aba 0x133c04d81f48343 0x3fc11981a10626 0xf4422e833881ff) (w 0x8740a4803f09a6 0x3240d0c5eb0432 0x714052809d0a02 0x89c30e40ff81fe))))) (q (q (q (q (w 0x9b43d843b18436 0x1c34165426d843a 0xff41c681a9054a 0x7ac08581990322) (w 0x3bc1148223044e 0x32402c86e5043a 0x35a152c0a502ca 0x3c160853d07fa)) (q (w 0x16e423d86930bda 0x25c152809d0a0e 0x29404b851e801f 0x3c04b85dc81af) (w 0xeea007c0ff01ae 0x17c40988199007e 0xff414f86a304ae 0x15c15d82c10b0a))) (q (q (w 0x14340fb818d0bda 0x17f404b80250b1e 0x35e012800f0b02 0x10e01280970085) (w 0x10c06b80970bc5 0x642007c025001e 0x8a40f5810b0352 0x1b9410e80ef0762)) (q (w 0x12040b280c900b2 0x158404b85c9013a 0x3c2d485930466 0x7140d0400f804a) (w 0xec40b0861c8087 0x10e004804281af 0x3fe08a878d0439 0x86c10c81c30229)))) (q (q (q (w 0x3240628480831b 0xb5419e84de8343 0x1022165c33b0672 0x2ac278433b8e2a) (w 0xe360818101012e 0x2ac1d8c5c30a1d 0x141a26fc0f1012e 0x3dc28744e9812e)) (q (w 0x3de05c8529012e 0x16e6080807d09d1 0x170e18580a50835 0x8722e4c09b0a0d) (w 0x82a2eec1670386 0x121404581210152 0xd4419b420b8b92 0x404274433785aa))) (q (q (w 0x40428243518a76 0x25c07b80b901f6 0x167c034859a81ef 0x8cc2b240698b4e) (w 0x13a600784858b5a 0xa922e4c09d0955 0x175c05280970a3e 0x35a152c4e9001e)) (q (w 0xa942e444e98266 0x942cb42a5801e 0x12aa152c00f054a 0x12aa2e4c0c50192) (w 0x14b4281809d05fe 0x16b415280fb0206 0x36c2d5400f801e 0x183c10a42a58b3e)))))))) (q (q (q (q (q (q (q (w 0x135c01f8665036a 0x85610683ef00b6 0x1f14161827f0a65 0x16941b882150b36) (w 0xbfc27d859d05b2 0x8343078718842b 0x83410a85a6841b 0x167418582a50a52)) (q (w 0x155a106c5ab0b3e 0x189c12b82f90466 0xda416784ad056e 0x3bc04b851f0216) (w 0x151a10ac3ef00b6 0x133c2ab83690c6a 0x42a10ac2150466 0x59431e81d3012e))) (q (q (w 0xd0c1198522854b 0xb3e1198558856f 0xa940218215056e 0xa960b582b2842b) (w 0x126c33286d509c9 0x158c2af855706e2 0x41428f82330aba 0x16c26b8745007e)) (q (w 0x9fc3bb42b787de 0x155c2aa84f504b6 0x8cc2ae84cf0abe 0xadc01f878a8957) (w 0x8541f7805b09ae 0xade0078043041a 0xfc40b280590f15 0x85417f82b70956)))) (q (q (q (w 0xa940078043041a 0xade007804306f2 0x1a5406081a700e9 0xfc40b280590c32) (w 0x83410a82b7059e 0x1d60528043001e 0x772060c03f0e71 0x274280405380a6)) (q (w 0x83616c843a83bb 0x3c39f807503b9 0x776246800e80eb 0x3c39f80750bf9) (w 0x8560d5858680eb 0x55415981770119 0x6ac0998192811b 0x24373415587e2))) (q (q (w 0x5de264818d007e 0x1b9a0c6c7510319 0x133a0c9c0090516 0xea2145c233014a) (w 0xa4348867f0692 0x6c4037849d0932 0x19bc08582f90576 0xcc2cd80970f8a)) (q (w 0x1b9c1f28287050a 0x16ac2d283710012 0xa61fa80c30b3a 0xade29081c30a75) (w 0xadc06b80a50051 0x2b2014c5a30b4e 0x1bc250802308de 0xbe415d81f70362))))) (q (q (q (q (w 0x96c33781f50216 0xa1c0198555012e 0x155c00486e707ca 0x1402011c3f50466) (w 0x8a019c5210386 0x8cc2ad80d70186 0x8cc2ae80330dd6 0x1d4007848d0052)) (q (w 0x7d404d859c8047 0x8c18583130516 0x1cfc2fe800f0e7e 0x1f142cd4023801e) (w 0x148413780428053 0x17f40e280f3091a 0x1cfc03a8023001e 0x9434f4023801e))) (q (q (w 0x32410582b88067 0x1d601180c50046 0x8c064820b0c29 0x8c06280750616) (w 0x1e5203ac023019a 0x4c4256876b096e 0x6641b883690796 0x16440e683f100a6)) (q (w 0x942fe858f0b2a 0x34c01d8035007a 0x14e03a800f0046 0x8c02980b900d9) (w 0x1f403a85c300ea 0x192c04640538046 0x1d4007837900a6 0x8c065803280a7)))) (q (q (q (w 0x135a019c07500a6 0x82a01ac03d006a 0x151404282e10192 0xcc01181c50d7a) (w 0x1cfc2fe40338292 0x8a019c033001e 0x1cfc2fe8033019a 0x13c2011c1dd001e)) (q (w 0x137a019c1030202 0x2741a880f1071a 0x16e429d40538046 0x8c02980f7013a) (w 0x166c1b880bc8047 0x14e2d5859f0b4e 0x3c39f80230909 0x1d60b2821c80db))) (q (q (w 0x1f600480d10dcd 0x23635f82850669 0x87204dc28700f9 0x7c42b440ad8f3a) (w 0x30e051878c8173 0x1ac2069c3b30e51 0xb741ab40f785de 0x40e1d283750546)) (q (w 0xec20d8c2490e75 0x19e40a441dd8066 0x82e0a4817a83e3 0x152137c4510e8d) (w 0xbfc2834055827a 0xfec09a8308850b 0x2fc08a82168517 0x2fe228826f0c06)))))) (q (q (q (q (q (w 0x7b210bc3fb0791 0x9be0e28267026e 0xbf215bc1650229 0x98a151c2a30532) (w 0xc0a131c2e705d6 0xd8427b84ad063e 0x8c42d442b984fe 0x98c03882b90af6)) (q (w 0x3c433c846b0e7e 0x7e4326801106c2 0x17fc19e81b10f56 0xd84131835683f3) (w 0x40c0d8864d0546 0x2fa081c5ff03f2 0x40c114864d0146 0x5c403940bf8bfe))) (q (q (w 0x1f0433c820a80e7 0x2fe05f864d06c2 0xd8405f864b0c99 0x9fc2758324817f) (w 0xd6401d85e68207 0x2fe05280be83f3 0x7ac08b80170331 0xb9421640178386)) (q (w 0x82e16a82fa822f 0xebc395848b0735 0x3443c4819084c7 0x17c0cb40d182ca) (w 0xae606487588547 0xab2167c78508c5 0xab6160836d0cae 0xf7c0c0817d065d)))) (q (q (q (w 0x36c2ce42dd88d2 0x5cc08642eb814a 0x1a402986fd005e 0x1a4416c80250b4e) (w 0x1cbc24c84a5093a 0xbe2cd859f0b56 0xdf4249862505f5 0xba029c59b04b6)) (q (w 0x86400881c50026 0x2cc23c8229020e 0xd0c3bc85bb0a52 0x16642d08365067e) (w 0xc8412d80250b02 0xafc15e827f077a 0x42017c2a700a6 0x21c08481ad069e))) (q (q (w 0xbd4186850f0282 0xbc19284a70c4a 0x942c082c10b52 0xa9c029827f04b6) (w 0x41c321402f88d2 0x12c3a4802f01de 0x9fc24e8495055e 0x126425280690166)) (q (w 0xa9c190825b05f6 0x12543788277077a 0xbe12d82fb093a 0x1222029c35d0325) (w 0x1a6052859d012e 0x166c2d4804f0b49 0x13e297848d0e16 0x13ec38680f10155))))) (q (q (q (q (w 0x13c2cd85a90b4a 0x4c297848d0e16 0x7ac0ac855100d2 0x16743df853b0572) (w 0x13e052809d0142 0x1aba034c2d50651 0x33c25440ab8616 0x64e16c802e819f)) (q (w 0x169413bc3fb073d 0x169a15fc12f0326 0xc8416c802f0536 0xbf62cd80250b02) (w 0x1bd2181c49709c5 0x169417e829302ce 0x193417980250b02 0xb3414f42938b3e))) (q (q (w 0x12b431382f904ae 0x168c085830d06d2 0x36419e80f10a1e 0x87410c8167019e) (w 0x1fc06280090d1e 0x39c049864d0102 0x942c0809d0022 0x14a418680da81b3)) (q (w 0xa4c10b87af037e 0x2400285ab025e 0x160400880f10c9a 0x1d54306859f004a) (w 0x1934062821d02b6 0x2f2149c0250b02 0x95c1aa859b0d6a 0x138c31384c305f2)))) (q (q (q (w 0x193421584310896 0xb362d685a70b3e 0xb342d5860f035d 0xa4c2d680b90622) (w 0x143c004821d02ae 0x1d542cf801101e2 0x942c080c50c9a 0x4407280d90432)) (q (w 0x27403f80810126 0x1fe0128581018a 0xe7c0ab836f09a1 0xbc2d283fb0332) (w 0xc44181844a81b3 0x10c421b85ad0172 0xbcc13b87c5084e 0x166c04a850f003a))) (q (q (w 0x1fc29d801f06aa 0xb540f881af8c9a 0x4407387a701b2 0x166c00e859f0b4e) (w 0x1fc29d801f06aa 0x36601285810c9a 0x7406c82bf0b55 0x14ec00f83550b36)) (q (w 0x169c2cf864d00fe 0x9b411182ce81b3 0xee41cc814b000e 0x4bc0c985a507f6) (w 0x1e9c32685a30b56 0x52e01285810b4e 0x6bc2d282d5005d 0xcf40a585a704ee))))))) (q (q (q (q (q (w 0x19341aa859b01b2 0x167c29d801d003e 0x942c0801101c2 0x39c32681f100fe) (w 0xbe01285810022 0x2f41e083d90219 0xdf4192811106e6 0x12d432a84a30986)) (q (w 0x423884ad0906 0x96402680b506d6 0x9fc07c87bd0586 0x2a000c343004a) (w 0x166c31186c70772 0x106410e81c10002 0x166429c85a10b46 0x942c08165005a))) (q (q (w 0x41427d852906fe 0x167c01787970212 0x1fc3d3864d05e6 0x38407885690472) (w 0x169c01285810022 0xd2c12f86768003 0x8640eb80df0662 0x168c00381b30442)) (q (w 0xbe02280250b02 0x4940e5860f0431 0x1e9c1dc84b3005e 0x3841bf853b01ce) (w 0x193401285810022 0x169438685a8805f 0x19341fd83f100e2 0x942c0801101e2)))) (q (q (q (w 0x254017810a808b 0x44070837f0a76 0xbe32680250b02 0x19dc148824f05c5) (w 0x12cc017806b053e 0xbcc18682cb008a 0x143c00f80e701e2 0x41bf853b012a)) (q (w 0x942c0801101c2 0x1cd2017c07f0c9a 0xdb42568627066e 0xaec035810b061a) (w 0x19341fe80630966 0x4407080e701e2 0x143c01285810002 0x13603f853b012a))) (q (q (w 0xb0427d81ad0b51 0x12cc256836d0586 0xc3439a80450c4e 0x160400880f10c9a) (w 0xb5404a850f004a 0x14ec026859b0cee 0x4407080e700fe 0x601285810002)) (q (w 0x2a026c0ab0089 0x18e0b283b90d2a 0x13418584370b59 0x2c40e08063008a) (w 0x5943cb821d010e 0xbcc2d1802f0002 0x38403f87a70c9a 0x601285810022))))) (q (q (q (q (w 0x44c38881c10015 0x1d541dc8695003a 0x59c1fb82d70ed2 0x443d380e10002) (w 0x942c085a30c9a 0x1f42cf400180fe 0x28429d82f30326 0x402785a700fe)) (q (w 0x762d580250b02 0xbe12b82bb0d85 0xee434a817f0439 0x3b4009855102ca) (w 0x160405087bf0b46 0x28429d846b004a 0xbea009c00100fe 0xd141a38237048e))) (q (q (w 0x14a431284cb0286 0x183c249865501ae 0x67c16281030556 0x9fc16c83ed0b52) (w 0x7427d859f0b4a 0x18402883e50aa2 0x168c02580590072 0x143c03f853b05e6)) (q (w 0x86c02785a7012e 0x2843df80f30b56 0x160400984690002 0xc441754039804a) (w 0x143c39b82630b5a 0x13c09785ab012e 0x167c078821d03d6 0x14a417980f300fa)))) (q (q (w 0x1fc29d804101aa 0x86c234803901de 0x160400080a10f7e 0x1992020c013004a) (w 0x16941b88045861a 0xbcc03e859f0082 0x25c287807f0a76 0x3cc2d5804f0b4e)) (q (w 0x4c234821d036a 0x160400080a10f7e 0x1142cf4041804a 0x1fc29d82f30136) (w 0x3cc2d580970a1e 0x1efc10e81b508d2 0x942c080130142 0x4d8002))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214526016),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,9150666050929243381894),(8,12550848672),(9,15972622400),(10,109962371203209),(11,71937986173611153112252554),(12,1071983720074961031),(13,12282052694),(14,73148203350837547527430208),(16,71939646596776410226475208),(17,9150621010532305518713),(18,59),(19,16040878255),(20,1035945575864393792),(21,435805674616520401644369838214),(23,941361729433690144),(25,83572547919905),(26,589328980125787104886683426950),(28,93468085641280),(32,909820594559311936),(33,601708380518640896642437562507),(34,4243192539750297124889),(36,1589833896488009815),(38,932338587931435072),(39,129205167120448),(41,73148683042805687247913099),(42,8781690607368437637255),(46,71032878404550149321121931),(49,589328374371452072432843735179),(51,8781690636508918890702),(52,1099011912292032595),(54,1117019166324744326),(56,16040509518),(57,9187573048773214306472),(58,842270998598467723),(60,15975249690491451768851),(61,954862089062776981),(62,73148203427459771806474379),(63,9865715776),(65,103366643761299),(67,1515673),(69,92918531571846),(70,70730351792736862400528523),(71,16376365229),(72,75264598406561664846864536),(77,73148203427459772142018699),(86,968376736168665242),(87,131955220938833),(91,1040455769877454919),(92,1116992773347082297),(94,13355924648408021327914),(95,1094496220117393614),(96,8781650092566125043851),(97,14429872266),(103,70730351788226114403590282),(104,66195588530440015264727179),(105,1121528812863414441),(107,8412557571358463312011),(109,4243161012903637942301),(121,1094477526070542490),(123,9187577558973267247304),(127,842257802512646278),(135,2028384577732141402395546015252498),(137,91819019944070),(138,94018043199622),(139,9003105606939157668018),(140,124804368777350),(141,69823805015486530030190735),(142,1085496718115152076),(143,95117554827398),(144,99515601338502),(151,16242262243),(159,1040432681274458250),(160,1425561),(163,1040455773703315625),(164,15705358563),(170,1085468127255675049),(172,129204361674891),(177,74962330121231250302075052),(182,8929264565456276480169),(183,71937949244090909535092874),(184,124806650757288),(186,1026919682631073959),(187,4908892835657731628581331590660230),(188,39548103012022795903290971965470392454),(189,1121529913046417592),(192,1071985917487882413),(198,6936818045462168944774),(199,1058449279075877039),(206,1080959577744744497),(208,1080966725309087856),(216,121510666248348),(220,1085496714558021771),(223,102816485187731),(227,1099011914909573335),(228,15369715868),(229,1089971177462849682),(230,981886983817895994),(233,132502896590993),(238,10201727009),(249,999920078253867195),(250,11678187544),(252,1094478076094898315),(258,102816753819818),(260,1040432681274720431),(261,188030649032774),(262,111829881547431942942285874),(264,1117025214175502509),(266,8892402600856377434251),(267,1121523315976298665),(277,103915124400186),(278,1080962878159519856),(279,1094477526137757831),(282,131957100322997),(283,12618117945200271351833),(296,1071985919300157646),(298,129207784300717),(300,47834058006560),(305,5050891987919620723782104919621766),(306,14564311239),(307,1121521114201645228),(309,4726370957172189611122971573862534),(311,616567590331079147607972741289),(312,12282052632),(314,963872585039945786),(317,100066296791064),(320,1071983718934585510),(322,67101175950878481436426264),(324,1085494518957400233),(325,1121523314097250473),(326,810742502202212376),(330,846779546028318867),(331,1026919682631098536),(333,71032730812578761746538634),(334,963865983741968409),(336,435806883542358030672054009992),(337,1071953480082833543),(338,1085496717980688523),(342,4169360520860974448654),(344,284758551601751309691831050266),(345,132506923581610),(346,1117025764334076083),(347,842269349062525062),(348,129205167079563),(355,101167352111242),(356,9187582063122516156623),(357,67103463572327997010272288),(360,1044962122311065775),(361,1089970077414260850),(363,1058448728514674830),(365,8781690634856295686279),(366,1058468522676854957),(370,14631510227),(375,16711983320),(383,122056327962763),(394,9187573048775831920855),(395,71939646596776410427867342),(396,1121521666105114777),(397,125359158403281),(404,1099011913835569335),(413,4169432583403485921312),(422,264948790447355718859068014621),(425,1099008064873668765),(428,1094478076094898330),(429,2454431560583041301546289728946210),(431,15973671119),(443,1117027414004367540),(444,16242229475),(445,549710062648836114465542234251),(446,100949254004974105169363023),(447,8929066404873044705419),(452,12617998483),(458,136904768413877),(467,6863017558368784269427),(469,1121530463808970936),(474,8929061902373466005673),(475,75264487744095128357609640),(476,8781492448434943377550),(477,12282323082),(479,1040432681274704047),(486,130853561385006),(488,8966135553199758000274),(496,8781708637711677890730),(498,4908892835657731624059587538313355),(499,1121529913650028701),(500,1080994218401956012),(505,4908922547125553426963671872061578),(512,129204361453607),(514,4169450606598625550368),(518,136905506914492),(522,15839207605),(525,14362820694),(527,34760565381073157921366066),(535,15772377263),(538,289712427268365160154757873716),(543,8781690634856899731625),(546,103916131229862),(548,71939720181063231424790694),(554,9187577548526832779416),(563,9150548933144977547322),(566,2028448957264014187361744988487686),(569,3481969),(570,3547457),(571,1860111448459337810),(573,1035908187906162790),(574,1089951383434608754),(575,2028448957264014187371642338213922),(576,1080944184179867760),(579,3449209),(581,977398780709625990),(582,16175161566),(583,129207381745837),(584,1089998668676251814),(586,3481935),(589,4243165518152600313888),(591,3514711),(600,4169432585602442068000),(604,287236849531992826346637746214),(605,71939609680763667063554182),(606,3481959),(608,72846562340430665400041676),(611,32342381650910976496189482),(614,1116992773347090489),(617,1099011914909311159),(618,1026942225236975816),(619,589328980125787104889837568134),(620,3449203),(624,1053922586415644778),(627,8781474434036165386382),(628,68915671624572380615229579),(630,100616992014382),(631,15369650290),(633,1026919683100868776),(639,129205167038618),(643,684627416971264024),(655,136353804386393),(658,1117010367815032890),(659,842273747645841542),(664,8781704123665549222057),(665,26599578134329822517215302),(667,837749804301860922),(669,80273610948672),(670,927821796849270862),(671,136351119515735),(672,136903694672053),(673,133605831188693),(676,16175128798),(677,103366643826845),(694,100067302817846),(695,14362787926),(697,132506923532469),(698,136905037152437),(699,15436529766),(736,1040432130981970062),(739,1026924631440031898),(740,1116995522328051832),(749,14966702166),(750,8670811988390866796691),(751,15973703895),(752,8781650092016033448017),(753,102264782405665),(754,72544367756493308091023499),(755,1094478076094898346),(756,833262149740863630),(757,8966176068551893532811),(758,36574175471417936736157721),(759,16107552880),(761,2332742054721546701969483549163546),(762,589328375662890811123247399054),(763,995415378779332754),(766,1523886),(767,1523894),(768,12483674177),(770,15235211402),(771,16375980203),(772,132506923630800),(774,136905506832562),(775,103914385440826),(776,1071953480082833547),(777,999912928475087002),(784,8781690611216795689130),(786,3449175),(787,3383639),(788,36574175471422336863428664),(789,792729753094504463),(790,71939609680763667063824550),(791,8486321992267675230262),(793,1117010367546597430),(794,2892119),(795,8781690634858846077094),(796,1071970522580246698),(798,999895335282360459),(800,136905506881720),(803,78624410157102),(804,102814740168794),(805,15772401839),(806,1491118),(807,1523865),(808,1040428282691272873),(809,136905506963634),(810,3383631),(811,2892111),(812,2842967),(813,9187577544676797251736),(814,136905507012824),(818,4243192539750364536882),(819,806240550365814922),(820,8781492448434473517195),(821,783706608773414958),(824,16711983288),(825,1071985917487980717),(828,15503966383),(829,837768498281513018),(830,102816753819802),(831,3416435),(832,4827778040735130712100415426609286),(836,1044952773643403353),(837,14765433011),(838,8929070911221921120426),(840,3481963),(843,1103514963975757970),(844,1035947225669755014),(846,113809252540462),(849,114363102478511),(850,1026942225639629000),(851,113813011087535),(853,837768498281513106),(854,13872496542762007986201),(857,9003105606939157643476),(860,98967724851368),(861,136905573990569),(862,1094498968359362743),(865,396364601333694496),(869,3394610785512663023642),(870,3246987288378746650656),(872,1585333595462172697),(873,12483674158),(874,6973711528656282279982),(875,9187550532427432263849),(877,9187550532427431993513),(878,136905506963666),(879,136905507045596),(880,136904567341208),(881,1121529911972389045),(882,846779546028163206),(884,136905507012792),(885,14429831233),(886,118208976732294),(887,12322934004626561294410),(889,119311374590104),(891,4169360520861242884110),(892,134155184070813),(894,284758853980834210783664201807),(895,34759975017706602023329818),(896,8781713157805590683853),(897,1540294300586934359),(898,1085498367919333552),(900,120960977551514),(902,4169428079804328566816),(903,132506588045534),(904,1089975025887764626),(905,15503909039),(909,12618036865563303231567),(912,1094477526137757862),(913,1121529912375042229),(914,842273747780214938),(918,1121528814138753193),(919,103367400792108542938767439),(920,1761466),(923,15503966415),(927,16175055023),(928,981899631557959818),(933,136903694680245),(935,12214992912),(938,1058448728716075162),(939,9187573055373639614631),(942,999919527894007995),(943,851283146058317978),(944,102816485294234),(945,100067639132328),(946,3357703783264471457818),(948,1058449279075868826),(950,981904030141407378),(952,71939720181062681064751242),(953,8892402596457726746766),(960,828762948495360138),(963,999902483919929498),(964,842273747042099354),(965,71937986173608953753321614),(966,12013617286),(967,1022413334090399886),(969,8781690629910171271334),(971,117659959230603),(972,101167352037514),(973,1071957328373334154),(975,71939498793112749145948328),(980,103366643761291),(981,15704965226),(982,1117025764334076084),(986,1085464278964977830),(988,1085463729074913426),(989,1071958427885191337),(991,102814740168768),(992,1761465),(995,851283144715993232),(996,1761454),(997,896264710197477408),(1000,136905507045564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871798,get4 s1871798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16a40c483f10aa1 0x12f437782af0722 0xc3417c849d092a 0xbcc026859b0052) (w 0x10413c80970a1e 0x3cc2d585a506e2 0x169c00980a10f7e 0x942c08001009e)) (q (w 0x1b3405b833a8053 0xc4437b82c1030e 0x166c026c2630b5a 0xfb439b85510b52) (w 0x10413c802907f6 0x4bc04b850f05e6 0x8740f5804f01e6 0x11a401c80ef01e2))) (q (q (w 0x405087bf0026 0x168c06b80250b02 0x1fc050853b0f7e 0xa601285810002) (w 0x16b418284310d75 0x136411b8703083a 0x35c04b850f0c4a 0xdc403e859f05b2)) (q (w 0xfe402185ab0b4a 0xa423482f3007e 0x14ec02785a70026 0x2843df85a300fe) (w 0xe601285810002 0x108420e81d1021d 0x9742364041804a 0x1c0c17d8307061e)))) (q (q (q (w 0xb6402084db093e 0x10403b80448083 0x1684263827d064e 0x143c0f185990a72) (w 0x35c0a1802d012e 0x168c03e859f05b2 0x13141e183d7094e 0x10c2d583710072)) (q (w 0x1efc29d8469007e 0x1694179807f0142 0x16a4014815707f2 0x13c2d3801307de) (w 0x11601285810002 0x1c0c0db830f08fd 0x2241a2849f00f2 0x107429484dd09b6))) (q (q (w 0x117c23284310c1e 0xf5419e83230082 0xf4c1eb8045078a 0x50c01c84c50786) (w 0xdc42cf82d901ae 0x169402185ab00fa 0x168c1f783f90b52 0xbcc2cc85390b42)) (q (w 0x169c04b850f03c6 0xfc0ab802d009e 0x11a403f853b0052 0x405087bf0026) (w 0x132016c0250b02 0x154404b850f026e 0xdc07780f102ca 0x167c13f812f0f7e))))) (q (q (q (q (w 0x13c2d382f300fa 0xfb42d480250b02 0xfc20c801d0b4a 0x4050853b0052) (w 0x11a4016859b00fe 0x14ec2d180d70026 0x405087bf00fe 0x1a200ec0250b02)) (q (w 0xc4435682f70862 0x99c24386250b5a 0x2f439084c503de 0xc841e8836f0726) (w 0x55c2d380970a1e 0x10c0e2802d0b36 0xa40b0801d0b56 0x1efc29d801308d2))) (q (q (w 0x1fc000804f0142 0xb6012858105e6 0x35c137853f0595 0x167c19c845d0852) (w 0x7141ac8043005a 0x3bc078801d0b56 0x59401b803f02c2 0x14ec00984690052)) (q (w 0x1fc00080a10f7e 0xbcc01285810b46 0x4e09d839e8003 0x17b200ec0a50021) (w 0x7407885ad0172 0x26428780250b02 0x16a416083fb0b4a 0x294038864d07e2)))) (q (q (q (w 0x1902014c0010b3a 0xa4016c17b062a 0xdfc0ea8063004e 0x28c3e085a30dca) (w 0x30c00e80e501c2 0x29432680250b02 0x1932014c0010b3a 0x167401480a5015a)) (q (w 0x38401285810002 0x1604000859d003a 0xb641954001804a 0xa60ed8462803b) (w 0x1a0201cc299051d 0x2e2003c00b000e 0x1cb40974041899a 0xecc32e83ed0dae))) (q (q (w 0x13606480d6808b 0xb22027c2d905f5 0xf401c4051870e 0x11a40c0848f09fe) (w 0xf60d184068073 0x186320831908a9 0x112034c2c106d9 0xf6c23287ad0636)) (q (w 0xde41d68609024a 0x2141704045825e 0x159a038c2e70666 0xdb203bc0250022) (w 0xd9a024c30d0092 0x3a03cc37d0cae 0x632007c46907f6 0x8b203fc1390342)))))) (q (q (q (q (q (w 0x4cc03f8223044e 0x21611a816280ff 0x28424081a100e9 0x2260f38075813a) (w 0x5a04ac0a1001d 0x7ac04a819900b2 0x5941dd401780ea 0xb1a00bc01700eb)) (q (w 0x2342e240958112 0xc1434b845d0cca 0x8b40a7845908a6 0xff41b8821b02fa) (w 0x6d40dd85d308d2 0x7b416b81990322 0x17042ea85cf00fe 0x68402c85bd01e6))) (q (q (w 0xc00b8089014a 0x5e04a81650012 0xfdc0ca814505ad 0x2ec10d407f82ce) (w 0x8a42a540898452 0x2560b587a8811b 0x13ca055c2c10bd9 0x5543da80ad834e)) (q (w 0x28429340b18376 0x13e12d804e816b 0x1461f78051081d 0x156205bc1650161) (w 0x155c2af855d083e 0x8cc00040b98ac6 0x3560fa829d0187 0x7ca05cc0c30171)))) (q (q (q (w 0xacc05c80d786ba 0x144132849106f2 0x29410d845d08b6 0xd740bb4051860a) (w 0x11414480b901b3 0x1a5c028820f02d6 0xecc0698453060a 0x2dc05280c9009a)) (q (w 0x70c0e281b50ce2 0x2d400181eb03ce 0x16c1fe8668808b 0x7140f580b900a3) (w 0x35405280b5036a 0x2d40288097014a 0xe0c026405b83d6 0x16c1fc83970db6))) (q (q (w 0x71409780b503d6 0x12ec06a80b880b7 0x18c097800308d2 0x25c052846901da) (w 0x98c02640b78192 0xc23583ff0173 0x16c05b812f014a 0x6ec0f580b5008a)) (q (w 0x42a069c1b5038a 0x5f427981a90112 0x18f40c8818d0113 0x2dc069816500b2) (w 0x7ac0dd81c5036a 0x2d406480970006 0xc7422b405b80b6 0x9341c382530706))))) (q (q (q (q (w 0x25c05281e700b6 0x40436a849a80b7 0x2de284855701aa 0x30c04a85630ab2) (w 0x34c061855081a7 0x7ac0e2805b02b2 0x16e05a8097014a 0x19c423580b90bc9)) (q (w 0x11400181eb03ce 0x1f40648053025e 0x714052835d0136 0x342022c0b500b6) (w 0x3bc33880450112 0x3641ae820f07ca 0x29404b80c900b6 0x79c0dd81c3038a))) (q (q (w 0xe7a022c0b50006 0x14e23484bb0602 0x16e33882010dc1 0x11a42ef835f017d) (w 0x109c19686b280fb 0x10e41d540898a86 0x45c39140b583f6 0x5ba05cc1bd0872)) (q (w 0xfec25d80030032 0x8c400040198276 0x2ec37f852281a3 0x34e012854f0166) (w 0x153c06fc0c909d9 0xfe42f040f9804a 0x1b401f85590092 0x13b42ab80d90a12)))) (q (q (q (w 0x2940508097008a 0x86407881c30d3a 0xd8c07c87870436 0x15542b180250a9e) (w 0x25c37580b681b3 0x942a780010ac6 0x1f2404d84ec816f 0x1564012854f06c6)) (q (w 0x26e2aa80d9016e 0xd8c27687370085 0x1554012854f014a 0x942a780df0136) (w 0x30c021c0d10a9a 0x26c068856c8137 0x1740b485c0816f 0x1941b180a50f36))) (q (q (w 0x1e24028405d87fa 0x2dc3cd80c902ca 0x14604d806507fa 0x114c34c82ed0be9) (w 0x9ac0f4806d08b2 0xd8c01f81990b82 0xff43cd80a50142 0xbc35140d980ca)) (q (w 0x106c13a80d90d4e 0x25c01980510b1a 0x26c05b8025014a 0x170401a402f8002) (w 0x65a01ac3fd0076 0x170409d80c100d6 0x15d4036405187fa 0xdec12681b1000e))))))) (q (q (q (q (q (q (w 0x74c0d2806b07d2 0xfc14382830c72 0xd4309805109ae 0x2943cd805d05fe) (w 0x19427383630142 0x2dc04d802f07fa 0x874022800e805f 0x594064819907e2)) (q (w 0x14f432380250b0a 0x61405b80a1013a 0x324274802f0136 0x1614050809d0a7a) (w 0x26c05b802f0b6e 0x4cc224402f804a 0xe2408a40358f3e 0x1140f640518bce))) (q (q (w 0x17622e8708808b 0x852028c1f900a1 0x1f4044406587e2 0x1b636a86d280d7) (w 0x1d7202ac3fb00a9 0x24067407d86ba 0xe616e80388013 0xba007c3f1001d)) (q (w 0x18a401740898972 0x2de386802e8137 0xba060c34d005d 0x32403140cf8be6) (w 0x366091817880c7 0x1302011c4470045 0x7ec1db40df87d6 0x18e02c806281f3)))) (q (q (q (w 0x52206cc1a501b1 0xff41af4103875e 0x172c05f845e820b 0x13ca085c387070a) (w 0x1d041e7410d8d16 0x57c0dc81a70826 0x7dc2cb410f87ba 0x5740cc41118a1a)) (q (w 0x1b7a08bc4690ee2 0xa209cc40d0306 0x6ac056402983be 0x41e08384f8815b) (w 0x50e1ef86730fa1 0x51603486350e35 0x37410c82f100f5 0x37621b86ba80f7))) (q (q (w 0x7c130414b80e6 0x1c840a9839c82bb 0xb1401e415f826e 0xbbc0ed8072807b) (w 0x1ce206864101ba 0x37628280fb0a1d 0x58e2c883710b1d 0x1ca0b4c62f0af1)) (q (w 0x1c0406f40738272 0x18206fc3eb07b6 0x100c1c54061886e 0x2041e8416f8782) (w 0x1d7a0bbc1c50d7a 0x5e6372806302ca 0x18b4009c3fb0025 0x5da0bfc3fb0276))))) (q (q (q (q (w 0x30c2fe8563014a 0xbc153862c8303 0x4e009813b07f6 0xbc15380a502fd) (w 0xbc15386368307 0x59437684ba830b 0xfec1cf8199003e 0x60e0978182830f)) (q (w 0x17740ac866705ad 0x17c3b841898eaa 0xdd400941918232 0x18f402f85368027) (w 0x11a43c5419381de 0x64a0ccc16500b2 0x5ac1dd4193813a 0x158c0c080f30292))) (q (q (w 0x6062fe80c30c9a 0x8c42be80a10319 0xc4404d418d8b56 0x1d42be419f83ee) (w 0x16ac06182310ac6 0x6860128595043a 0x1654061818d0ac5 0x942ca820f004a)) (q (w 0x16423e41a38342 0x67c28e41ab80be 0x17a402280970bb2 0x6240c185d10356) (w 0x2940e181330b7e 0xb4c11885630afa 0x75411385ab0186 0x942ca81a30436)))) (q (q (q (w 0x28423e41898342 0x8c406480c50afa 0x68e01285950b56 0x6ac3cd41898312) (w 0xfc40d080c9018a 0x30c11885630afa 0x175401285950b56 0x83c0ca41a18312)) (q (w 0x6ec0d580ad031a 0x942ca85cb0386 0x17541f881a30342 0x8c42d541898312) (w 0x158a0c4c1890afa 0xa20c4c1890186 0x2ec3b4418d867a 0x6f405641a18442))) (q (q (w 0x2fa056c209077e 0x2fe0828027038e 0x9ea0d1c0250bc5 0x9c413d41ab813a) (w 0x5e40d141af8006 0x3ac23485190a0e 0x3c40d780f10356 0xaf41b341a383ea)) (q (w 0x27414241ab8682 0x3740d1827b0142 0xce28780f10066 0x37637481030db9) (w 0x1eb20d1c43d0311 0x18340c441af8832 0x3cc068857e8367 0x6dc0508710836f)))))) (q (q (q (q (q (w 0x1e34002c21b000a 0xdfc00780628373 0x6dc0dc80050ec2 0x1cfa002c21d0b9a) (w 0x694003400f86ba 0x18820d2c4690352 0xb7c0c441b988d2 0x6f60de81888377)) (q (w 0xdda0e0c42b0311 0x106409741c38832 0x71e2118188825f 0x72a0e8c4250311) (w 0x10dc0c441cb8832 0x7160e2818883ab 0x6220ebc41906f1 0x1b8c0c441df8bd6))) (q (q (w 0x7c620c837e83c7 0x6220f9c6530311 0x134c0c441f9845e 0x83e39081888403) (w 0x62210ac7d10311 0x1ba40c442218652 0x8be3208188845b 0xad211ac4190d19)) (q (w 0x5ec0c442378832 0x246048818882f7 0x5b211cc7570311 0x10641da416d8832) (w 0x9361f38188848f 0x622127c4190921 0x10641f940f381e6 0x97636e818884a7)))) (q (q (q (w 0x62212fc65d0311 0xd640c4402d805a 0x2d605a818884c3 0x622035c06b0311) (w 0x2e40c4405180a2 0x4e609c81888173 0x6220afc15f0311 0x52c0c441438286)) (q (w 0x18603081888297 0x60a009c0130311 0x1cc0c441838832 0x5de0bb818880e7) (w 0x622056c0ad0311 0x106404240bf817e 0x37606e8188810b 0xe5a0c4c1b70311))) (q (q (w 0x11a427981710706 0x5ce0b9835a836f 0x47c04580a50ec5 0x28c06280c90242) (w 0x27c05180ff0117 0x5e422e80be813f 0x28c0dd80d709de 0x59410d80a503e2)) (q (w 0x15ea051c08b013e 0x8c42bb850b0156 0x6240208001005e 0x9c00585e9005a) (w 0x41423587130216 0x7c431e80f10132 0x16439f80a30ec2 0x86c11380a506c2))))) (q (q (q (q (w 0xb6045809f02ca 0x10605a81490171 0xbc26d849f0e5d 0xb642c78163083a) (w 0x26616086cc8117 0xfec0d48057032d 0x3c403b409f826a 0x121c1d0844c8147)) (q (w 0x2e61348792816b 0x2fe01280870a19 0x51c3288167025d 0x102c16d40d7829a) (w 0x10540d88021056e 0x4a423480850052 0x4bc33e80c503b6 0x19f405d820502ce))) (q (q (w 0xd741b183610406 0x7242e340298282 0x50406b821b06ba 0x19c006408581d6) (w 0x72c042822502e2 0x35c1b1836108d2 0x86c10e80290282 0x5f40db400d81d6)) (q (w 0x86c006813b0372 0xa40a080d7043a 0x19c14b400d81d6 0xa4006815b02e2) (w 0xd84234814101ae 0x7ec008400d86c6 0x38c0c686cb0a3e 0x461b0867d0166)))) (q (q (q (w 0x63a014c0d703e9 0x7d40c182270072 0x440148207051a 0xcc28b851505b2) (w 0xd8c1b080bf001a 0xa543c0400d86ba 0x3440fa850b00c6 0x11a411381290a32)) (q (w 0xebc1464011801a 0xc1434480298e96 0xa601484588073 0xc7405c813503e9) (w 0x196c2218441051a 0x4fa031c4690052 0xf1c04a82350106 0x70c1258021025e))) (q (q (w 0xd8c1b08469035e 0x2cc3b285048043 0x82042c219011a 0x101428d402183b2) (w 0x43401083a1075a 0xf4c24d833d08c6 0x18c28f8085046e 0x145428b82d90a32)) (q (w 0xcc1b185130022 0x861ae8361001a 0x1454019851f01b5 0x12b4218847680c7) (w 0xebc1b48453062e 0xd0c03180390052 0x8a41118505051a 0x145416c80110042)))))))) (q (q (q (q (q (q (q (w 0xd8423480330a2e 0x36006835d06c6 0x462008c0c903e1 0xd8c1ae829b0126) (w 0x171c04140218282 0x4404981128053 0xce0a0813d0282 0x4bc019811b030d)) (q (w 0xd840a0809706c6 0xb5c02f80208067 0x50404b80110066 0x44c06280288043) (w 0x59c0108135027a 0xd74234803304a2 0x50404b801106c6 0x36054864f001a))) (q (q (w 0xeea010c38100cd 0xb0c02440298c22 0x60c0ac801a8067 0xd842b785570276) (w 0x181402940398186 0x4ec0ac83630142 0xcc27a40498306 0xd7402481f50ab2)) (q (w 0x30c017800d03ba 0x39c03b40338072 0x52019c0d10066 0xac15080470492) (w 0x5602a819701b2 0x59c015c12f030d 0x6942ff87610316 0x11a41b18021002a)))) (q (q (q (w 0x39c019809f00ae 0x341b0879701d6 0xd8c0d0802a802b 0x542ff803300ae) (w 0xd841b18021034a 0xae019805708d2 0xac0c587610bfd 0x11a41b18021034a)) (q (w 0xd84075803300ae 0xa5c0df85fe8057 0x541b18021013e 0x39c02a80d9014e) (w 0x15c234802b032a 0x193400683610066 0xae22a808e802b 0x13b2019c0490029))) (q (q (w 0x1ec37c4039809a 0xcf40368523024a 0x13b424d80db009a 0x34c1ae855901ce) (w 0x7d406181010ab2 0xcc06a85db0c02 0x8400680150002 0x11a41ae836106c6)) (q (w 0x40416086c2801b 0xc4412b80158086 0x4dc0a98565049e 0x15842ab855103fe) (w 0x7d4006864d0a92 0x19342ad8039010e 0x12bc05a824e8043 0x40400a806904ae))))) (q (q (q (q (w 0x15940fb83110086 0x7d40268137008a 0x1584010809709da 0x15442ad85570a92) (w 0x11aa00ac00d0c9a 0x5600a83fb001a 0x74270827f0a79 0x7605980c50c92)) (q (w 0x8606380cb0a6d 0x49c0e4822b08c1 0xce0128385070e 0x284011805b0b99) (w 0xb44052803306ba 0x1d8c35c83810706 0xce095812d024e 0xb8412582e901ed))) (q (q (w 0xba01cc08105ca 0xcc0054043854e 0x11e019811c8017 0x1352024c0330d49) (w 0xcc3cf40538066 0x1e019800680ab 0xd2026c0330099 0xcc0ba40358066)) (q (w 0x17e01980b080b7 0x182031c0330295 0xcc05640618066 0x344052856a8067) (w 0xc3404b851080cf 0x152034c0d10ad6 0x15c273815b0e4a 0x13f41f881d3035a)))) (q (q (q (w 0x14cc16082c30b6a 0x160c2a980bb00d2 0x10c2d780250466 0x90411f80670b62) (w 0x3442b585990486 0x59c1e285b28087 0x13f434881d302ae 0x264161849d0b6a)) (q (w 0x16c4034853305ea 0x8cc2c18553014a 0x90411f8025005e 0x15ac2cc8243048a) (w 0x14ac2cc80fb01a2 0x5c2c940438086 0xee43b08006802f 0x1e1fb816700fe))) (q (q (w 0x15604881030459 0x10c1a0833f0869 0x9400b85ee80cf 0x4e4038825c802f) (w 0x942f180b680d3 0x29420d808700db 0x9d406880250ace 0x3440128567014a)) (q (w 0x9d403c4071810e 0x162408781cd0b22 0xbc153802506ba 0x430083f10836) (w 0xaec22783530e7e 0xf8c38284130822 0x1c42c983f1034e 0x159c05280010c02)))))) (q (q (q (q (q (w 0x1c6012808701a2 0x1e600086790c01 0x2740c88059022d 0x4ec03c800d0026) (w 0xbc15383fb0032 0x942b380010c02 0x1241f0401981a2 0x181c030814904e6)) (q (w 0x4e4035822d045e 0xaa024c46903aa 0x58c0448431012e 0xe9c0eb813104aa) (w 0x18041ae85890092 0x3442b3841b0002 0xae01280190b1e 0x162409882d9019d))) (q (q (w 0x1e0403480cb074e 0x27405985910292 0x1c401581930c96 0x19ec00c858f04b6) (w 0x106c0008601005e 0x3440128567014a 0x1624158817a8033 0x32c2c881490b1e)) (q (w 0x64c32580790166 0x106c0008601005e 0x3440128567014a 0xe3c20081628057) (w 0x96c24e84bd0716 0x3416c858f0e36 0xd742c4876d03c6 0xe8418287810056)))) (q (q (q (w 0xe542a081fb013a 0x4300802f0032 0x942b380a50836 0x284010401981a2) (w 0x942b3835d0326 0x86000860101a2 0x14dc01d85c10045 0x64c2cb809d0142)) (q (w 0x430080d10ace 0x18040c980e9004a 0x9406885670002 0x112c0e780668057) (w 0x12b427186ab0da2 0x164c31382590422 0xbe428681110bc6 0x180404e809700da))) (q (q (w 0x165c2c4858b0002 0x96c01080190a4a 0x159c052841b0b1e 0xee01780d1004a) (w 0x430080ed022d 0x118c2fb81c08093 0x19ec0d181bd088a 0x4ec009809d0092)) (q (w 0x29400086010076 0xac06880250ace 0x5ca009c0210032 0x1bf41c580bd0866) (w 0x14d42c881630116 0x127434884bd04b6 0x163c01782d90e36 0x15ca01dc043004a))))) (q (q (q (q (w 0x8ec0a2404381be 0x416083a30812 0xbc38d849d08e6 0x73c021803a8093) (w 0x1242c982110cf6 0x1c6c31384ad0356 0x3416c81d70b1e 0x165c01585250026)) (q (w 0x106c01085890032 0x159c01782a7014a 0x430080d1004a 0xb0c08381cc801b) (w 0x189c256836d06d2 0x3c401783210e5e 0x4e012858f001a 0x4c41c8848d02c5))) (q (q (w 0xb0c27c80570ee6 0x189c25e84ad06da 0x942c7802f093a 0x430083f106ba) (w 0x163c12d80f105f2 0x942c4802f004a 0x6405b80168033 0x3c406885670026)) (q (w 0x4e012858f001a 0x106c009809704e9 0x34401285670e62 0xab40cd862a8027) (w 0x9d400b84b104b6 0x1ee4303833d0836 0x1cc1d087c1010e 0x8bc2a0806303aa)))) (q (q (q (w 0x4300802f04be 0x3440128567013a 0x11c020867a8033 0x4300800f0f72) (w 0x3440128567013a 0x181c3c7825c8043 0x51433d804b05aa 0x8400b80f9055a)) (q (w 0x106c379825b03aa 0x25c0008601005e 0x6418280d10ace 0x3c4012858f0026) (w 0x942b380a5001a 0x1c3c11c401981a2 0x3407381eb03e6 0x34401285670026))) (q (q (w 0x50c0d880528043 0x9c0d9824d085e 0x19ec0f981390292 0x6401081fb03ca) (w 0x159c00980010c02 0x8a009c02501a2 0x165c07380198142 0x942b3800d0026)) (q (w 0x39c03c401381a2 0x1f2a006c013001a 0x119c1ce80fd058a 0x53c28680170836) (w 0xd404b8033014a 0x49401781830a62 0x159c1fd81330246 0x180404f84f901a2))))))) (q (q (q (q (q (q (w 0x4e012800d0002 0x5643cc8605087d 0xfec00681330026 0x942b380010c02) (w 0x71c22b401381a2 0x824052801f0916 0x7fc1d7828b048e 0xbc1538013042e)) (q (w 0x180406880250ace 0x372009c00d0002 0x7fc123879902b2 0x3442b3800d0266) (w 0x7e01280010c02 0x119c010c09b002d 0x29403281110836 0x340998799012e))) (q (q (w 0x430080d10ace 0x163c019c0250b2e 0x2ac0174035804a 0x3c4012850d0b2e) (w 0xfc415181148077 0x34099815500ca 0x180406880250ace 0x106c04e80210002)) (q (w 0x7f43e0814d08ce 0x7c2cb803503de 0x159c00680130b1e 0x163a009c0d1004a) (w 0x11a41fd802b0076 0x7f40f780010c02 0x34068856703fe 0xa43dd401f804a)))) (q (q (q (w 0x34099814d003e 0x159c00b80010c02 0xeea00fc0d1004a 0x159c006815500ca) (w 0x430080d1004a 0x8400f80328043 0x2940ac80548053 0xa404b82470f32)) (q (w 0x180400681330b1e 0x34401285670002 0x612014c021003e 0x824052816d03a2) (w 0x8400f802907f6 0x180400681330026 0x406880250ace 0x83c09b804c801b))) (q (q (w 0x540068081027e 0x32009c00d0186 0x16a00fc0c3002a 0x3240f0878902c2) (w 0x82409b866b00a2 0x714107809d03f2 0x30c009801f0442 0xbe2009c0a5001a)) (q (w 0xe4425f849f01aa 0x7ac15c855f06e2 0x155c12d800d012e 0x4c061855d014a) (w 0x30c2768131005e 0x15641ae8022803f 0x19fc152855f041a 0xc4400b82f90932))))) (q (q (q (q (w 0x25c0da81f5033e 0x1e640f685650142 0x40eb801f008a 0x2942ab825b001a) (w 0xbc00980c30aba 0xfc02e8200803f 0x77c0c080f30292 0x7e433580510192)) (q (w 0x7c009800d0186 0x86163801f813a 0x7c099800d009a 0x17c0cf8016804b) (w 0x172400d827108f6 0x4c00080c90426 0x114050801f013a 0x5e01281ed001a))) (q (q (w 0x5940cc80230009 0x9402280170042 0x28400f8013001a 0x13c32c801c800b) (w 0x181432482d702ee 0xa9c05081e901d2 0x32400287c1005e 0x1bfa009c00d019a)) (q (w 0x1f0406a401781ea 0x13b200ec005010e 0x3406480c30026 0x148c00e80168027) (w 0x406181f50ab2 0x3340598005010e 0x11ea00bc00d0176 0xbc153811902fe)))) (q (q (q (w 0x31406480050f82 0x4c00b80a1001a 0x4c30281768027 0x33406480050f82) (w 0x34064801b001a 0x79c15b821c8027 0x284009800d013a 0x143e080c30aae)) (q (w 0x6e03a800c802f 0x148a00cc4690031 0x15641b7808d0182 0x157c00287c102ee) (w 0xb2c00680c30572 0x15941888019002a 0x58401f800b03fe 0x19f427681e701e2))) (q (q (w 0x34061846901de 0x55c00b80130f82 0x66002808703ea 0xf4c11e84170339) (w 0x1a4427a83c301fa 0x128424e806f08ea 0x95c0ae82f90502 0x5340a9815102be)) (q (w 0xdbc33e821f0016 0xa9c00a84bb04c2 0x1f040f78001005e 0x7d40ab80170026) (w 0xc00c8005010e 0x5ac2af803102c2 0xe00d80c3001a 0x8041b880bd0799)))))) (q (q (q (q (w 0x1a4427186ad0862 0x96c17c849d0c4e 0xc44001855d0292 0x55c00b81ef005e) (w 0x64002808703ea 0x30c006816b0abe 0x7ec00540038036 0x584001856503fe)) (q (w 0x6c002800d0186 0xe00d80c309da 0x30c001803709d9 0x87400640038036) (w 0x14009800303ce 0x2da001c00503d2 0xb42b780a3061a 0xfec2bb800f0af6))) (q (q (w 0x3441ae800d08d6 0x1f2002c0030c9a 0x189c15482790416 0xb1401e84cb0caa) (w 0x96c007857b0002 0xd7423583fb0aee 0x1934016856f01a2 0x2e0178003001a)) (q (w 0x1dc08480050a15 0x94a002c0d10006 0x18cc11780110126 0xd7406682a7060a) (w 0x10bc006802f005a 0xc06880870c9a 0x3c2bd80a3016e 0xd7423583fb0aee)))) (q (q (q (w 0x1934016856f01a2 0x852008c003001a 0x67c129857f0f8e 0x4428580090f2e) (w 0x143a7800b07a6 0x11ac2bd83fb0aee 0xd74066842f001e 0x1dc000802f054e)) (q (w 0x1934016856f01a2 0xaa2002c003001a 0x125425e869102de 0x15ec0b4804f093a) (w 0x1c3d5827f0e7e 0x96c2b880e101ca 0x39c23583fb0aee 0x15bc068800500ee))) (q (q (w 0xc006864d005a 0xe412e4007805e 0xfec013873f005a 0x1403b80e708d6) (w 0xc32680d1001a 0x18cc05786c2800b 0x15fc0cf850b0212 0x15dc12d8007000a)) (q (w 0x1cfc235857b07f6 0x401782a701ce 0xb42b780770146 0x3406880030c9a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1871798 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1430,Z2859,(R (R u1 Z18 1) u2 2)⟩,⟨(R u75 (R u65 Z447 65) 75),Z1867,Z3517,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u48 Z796 48),(R u75 Z2214 75),Z3914,(R u48 Z796 48)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2577 82) 98),(R Z4050 u96 96),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R (R Z2938 u59 59) u61 61),(R u65 Z130 65)⟩,⟨(R u79 (R u75 Z555 75) 79),(R u98 Z1944 98),Z3724,(R u79 (R u75 Z555 75) 79)⟩,⟨(R u82 Z903 82),Z2276,Z3942,(R u82 Z903 82)⟩,⟨Z1192,Z2647,(R Z4071 u96 96),Z1192⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1666 1) 34),(R u126 Z3003 126),Z244⟩,⟨Z652,(R u48 Z2019 48),Z3799,Z652⟩,⟨Z967,(R u48 Z2331 48),Z3998,Z967⟩,⟨Z1268,(R (R Z2721 u55 55) u61 61),Z4122,Z1268⟩⟩,⟨⟨(R u79 Z344 79),(R Z1794 u97 97),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u79 Z344 79)⟩,⟨(R u79 (R u75 Z751 75) 79),(R Z2112 u97 97),Z3854,(R u79 (R u75 Z751 75) 79)⟩,⟨Z1057,(R u127 (R u79 Z2427 79) 127),Z4030,Z1057⟩,⟨(R u82 Z1332 82),Z2789,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1442 u96 96),(R (R Z2884 u55 55) u64 64),(R u65 Z28 65)⟩,⟨Z460,Z1894,Z3620,Z460⟩,⟨(R u79 Z808 79),(R u48 Z2228 48),Z3922,(R u79 Z808 79)⟩,⟨(R u31 Z1146 31),Z2594,Z4055,(R u31 Z1146 31)⟩⟩,⟨⟨Z186,(R u126 Z1536 126),(R (R Z2960 u123 123) u125 125),Z186⟩,⟨Z565,(R (R Z1979 u47 47) u55 55),Z3738,Z565⟩,⟨(R u82 Z910 82),(R (R Z2300 u47 47) u61 61),(R Z3946 u96 96),(R u82 Z910 82)⟩,⟨Z1214,Z2671,(R Z4075 u96 96),Z1214⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),(R Z299 u66 66)⟩,⟨(R u79 Z658 79),Z2040,Z3808,(R u79 Z658 79)⟩,⟨(R u82 Z999 82),(R u126 Z2361 126),Z4012,(R u82 Z999 82)⟩,⟨Z1280,Z2736,Z4146,Z1280⟩⟩,⟨⟨Z393,(R u98 Z1827 98),(R u127 Z3260 127),Z393⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z2151 98),Z3863,(R u79 (R u75 Z761 75) 79)⟩,⟨Z1065,(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z4035 u96 96),Z1065⟩,⟨(R u75 Z1375 75),Z2802,(R u75 Z1375 75),(R u75 Z1375 75)⟩⟩⟩,⟨⟨⟨Z88,Z1481,(R Z2907 u128 128),Z88⟩,⟨(R Z509 u66 66),(R Z1901 u97 97),Z3682,(R Z509 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3926,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2620 u55 55) u59 59),Z4060,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R u63 (R u31 Z1560 31) 63),Z2965,(R u65 Z226 65)⟩,⟨(R u75 Z598 75),Z1985,Z3762,(R u75 Z598 75)⟩,⟨Z917,Z2307,Z3983,Z917⟩,⟨Z1227,Z2690,Z4081,Z1227⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1740 98),(R (R Z3118 u123 123) u128 128),(R u79 Z328 79)⟩,⟨Z664,(R Z2058 u112 112),Z3830,Z664⟩,⟨(R u82 Z1010 82),(R u126 Z2365 126),(R Z4019 u96 96),(R u82 Z1010 82)⟩,⟨(R u18 Z1297 18),(R Z2752 u125 125),Z4155,(R u18 Z1297 18)⟩⟩,⟨⟨Z403,(R u98 Z1838 98),Z3325,Z403⟩,⟨Z777,(R u98 Z2163 98),Z3895,Z777⟩,⟨Z1074,Z2499,Z4040,Z1074⟩,⟨Z1400,(R u127 Z2841 127),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1496 u95 95) u125 125),Z2912,(R u65 Z126 65)⟩,⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1936 98),Z3718,(R u79 (R u75 Z545 75) 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2265,Z3933,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1181 u95 95),Z2643,(R Z4065 u96 96),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u31 Z1571 31) 63),Z2995,(R u65 Z233 65)⟩,⟨(R u79 Z646 79),Z2010,Z3786,(R u79 Z646 79)⟩,⟨Z960,(R Z2326 u125 125),(R Z3987 u96 96),Z960⟩,⟨Z1256,Z2697,Z4110,Z1256⟩⟩,⟨⟨(R u79 Z340 79),Z1751,(R (R Z3122 u123 123) u128 128),(R u79 Z340 79)⟩,⟨Z713,Z2076,Z3837,Z713⟩,⟨Z1044,(R u127 Z2420 127),Z4024,Z1044⟩,⟨(R u82 Z1323 82),Z2763,Z4165,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z429 u11 11),Z1852,Z3410,(R Z429 u11 11)⟩,⟨(R u48 Z792 48),(R (R (R Z2195 u11 11) u47 47) u59 59),Z3902,(R u48 Z792 48)⟩,⟨(R u82 Z1108 82),(R Z2538 u97 97),Z4045,(R u82 Z1108 82)⟩,⟨Z1423,(R u127 Z2849 127),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1436,Z2871,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1882,Z3521,(R u65 Z449 65)⟩,⟨(R u48 Z797 48),(R Z2217 u123 123),Z3916,(R u48 Z797 48)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2583 82) 98),Z4051,(R u82 Z1120 82)⟩⟩,⟨⟨Z141,(R u126 Z1533 126),Z2947,Z141⟩,⟨(R u79 (R u75 Z556 75) 79),(R u98 Z1948 98),Z3733,(R u79 (R u75 Z556 75) 79)⟩,⟨(R u82 Z906 82),Z2285,Z3943,(R u82 Z906 82)⟩,⟨Z1202,Z2652,(R Z4072 u96 96),Z1202⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1668 1) 34),(R u126 Z3004 126),Z287⟩,⟨Z654,(R u48 Z2020 48),Z3801,Z654⟩,⟨Z970,(R u48 Z2333 48),Z4006,Z970⟩,⟨Z1273,(R (R Z2722 u55 55) u61 61),Z4126,Z1273⟩⟩,⟨⟨Z345,(R Z1795 u97 97),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z345⟩,⟨(R u79 Z754 79),(R Z2114 u97 97),Z3858,(R u79 Z754 79)⟩,⟨Z1058,(R u127 (R u79 Z2428 79) 127),Z4031,Z1058⟩,⟨Z1341,(R u126 Z2794 126),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1446 u96 96),Z2898,(R u65 Z29 65)⟩,⟨Z472,Z1898,Z3632,Z472⟩,⟨(R (R Z829 u96 96) u112 112),(R u48 Z2229 48),Z3923,(R (R Z829 u96 96) u112 112)⟩,⟨Z1156,(R (R Z2615 u55 55) u59 59),Z4057,Z1156⟩⟩,⟨⟨(R Z191 u66 66),(R u126 Z1545 126),(R (R Z2961 u123 123) u125 125),(R Z191 u66 66)⟩,⟨(R Z588 u11 11),(R (R Z1982 u47 47) u55 55),Z3756,(R Z588 u11 11)⟩,⟨(R u82 Z912 82),(R (R Z2302 u47 47) u61 61),Z3947,(R u82 Z912 82)⟩,⟨Z1215,Z2678,(R Z4076 u96 96),Z1215⟩⟩,⟨⟨Z300,(R u98 Z1736 98),(R (R Z3094 u59 59) u64 64),Z300⟩,⟨(R u79 Z659 79),Z2043,Z3826,(R u79 Z659 79)⟩,⟨(R u82 Z1000 82),Z2362,Z4014,(R u82 Z1000 82)⟩,⟨Z1285,(R Z2747 u125 125),Z4148,Z1285⟩⟩,⟨⟨Z399,(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z399⟩,⟨(R u79 (R u75 Z763 75) 79),(R u98 Z2154 98),Z3866,(R u79 (R u75 Z763 75) 79)⟩,⟨Z1069,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4036,Z1069⟩,⟨(R u75 Z1381 75),(R u127 Z2834 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1490,(R Z2909 u128 128),(R u65 Z115 65)⟩,⟨(R u79 (R u75 Z539 75) 79),(R Z1903 u97 97),Z3683,(R u79 (R u75 Z539 75) 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2242 48),Z3928,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1177 u95 95),Z2633,Z4061,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 (R u31 Z1562 31) 63),Z2968,(R u65 Z227 65)⟩,⟨Z618,Z2005,Z3763,Z618⟩,⟨Z948,Z2309,Z3984,Z948⟩,⟨(R Z1234 u96 96),Z2691,Z4093,(R Z1234 u96 96)⟩⟩,⟨⟨Z329,(R u98 Z1742 98),(R (R Z3119 u123 123) u128 128),Z329⟩,⟨Z669,(R Z2063 u112 112),Z3831,Z669⟩,⟨(R u82 Z1011 82),(R u126 Z2374 126),Z4020,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2753,Z4158,(R u82 Z1316 82)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),Z3335,Z404⟩,⟨Z788,Z2170,Z3899,Z788⟩,⟨(R u18 Z1083 18),Z2512,Z4042,(R u18 Z1083 18)⟩,⟨Z1401,(R u127 Z2843 127),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1497 u95 95) u125 125),Z2920,(R u65 Z127 65)⟩,⟨(R u75 Z548 75),(R u98 Z1937 98),Z3719,(R u75 Z548 75)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z3936,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R Z2644 u123 123),(R Z4067 u96 96),Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R u31 Z1614 31),(R u126 Z2997 126),(R u65 Z237 65)⟩,⟨(R u79 Z647 79),Z2011,Z3787,(R u79 Z647 79)⟩,⟨Z961,(R Z2328 u125 125),(R Z3988 u96 96),Z961⟩,⟨Z1262,Z2699,Z4117,Z1262⟩⟩,⟨⟨(R u79 Z341 79),Z1763,(R u126 Z3221 126),(R u79 Z341 79)⟩,⟨Z718,Z2077,Z3840,Z718⟩,⟨Z1051,(R u127 Z2422 127),Z4027,Z1051⟩,⟨(R u82 Z1325 82),(R u126 Z2781 126),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1854,Z3439,(R u65 Z440 65)⟩,⟨(R u48 Z793 48),(R (R (R Z2196 u11 11) u47 47) u59 59),(R Z3903 u96 96),(R u48 Z793 48)⟩,⟨(R u82 Z1109 82),(R Z2539 u97 97),Z4046,(R u82 Z1109 82)⟩,⟨Z1424,(R u127 Z2850 127),Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1440,(R (R Z2880 u55 55) u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),Z1887,Z3553,(R u65 Z450 65)⟩,⟨(R u79 Z804 79),Z2223,Z3918,(R u79 Z804 79)⟩,⟨Z1129,(R u98 (R u82 Z2586 82) 98),Z4053,Z1129⟩⟩,⟨⟨Z146,Z1534,Z2958,Z146⟩,⟨(R u79 (R u75 Z557 75) 79),(R u98 Z1949 98),Z3735,(R u79 (R u75 Z557 75) 79)⟩,⟨(R u82 Z907 82),(R (R Z2297 u47 47) u61 61),Z3944,(R u82 Z907 82)⟩,⟨Z1211,Z2655,(R Z4073 u96 96),Z1211⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1669 1) 34),Z3015,(R Z296 u66 66)⟩,⟨(R u79 Z656 79),Z2021,Z3805,(R u79 Z656 79)⟩,⟨(R u82 Z997 82),Z2336,Z4008,(R u82 Z997 82)⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),Z4129,Z1274⟩⟩,⟨⟨(R u79 Z346 79),(R Z1796 u97 97),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u79 Z346 79)⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z2145 98),Z3860,(R u79 (R u75 Z755 75) 79)⟩,⟨Z1063,(R u48 Z2446 48),Z4032,Z1063⟩,⟨Z1369,Z2795,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2904,(R u65 Z31 65)⟩,⟨Z486,(R Z1899 u97 97),Z3639,Z486⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2230 48),Z3924,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,(R (R Z2616 u55 55) u59 59),Z4058,Z1158⟩⟩,⟨⟨Z194,(R u126 Z1546 126),(R Z2962 u123 123),Z194⟩,⟨(R Z590 u11 11),(R (R Z1983 u47 47) u55 55),Z3758,(R Z590 u11 11)⟩,⟨(R u82 Z914 82),Z2303,Z3959,(R u82 Z914 82)⟩,⟨Z1218,Z2680,(R Z4077 u96 96),Z1218⟩⟩,⟨⟨Z307,(R u98 Z1737 98),(R (R Z3096 u59 59) u64 64),Z307⟩,⟨(R u79 Z660 79),Z2044,Z3828,(R u79 Z660 79)⟩,⟨(R u82 Z1007 82),(R u126 Z2363 126),Z4017,(R u82 Z1007 82)⟩,⟨Z1286,(R Z2748 u125 125),Z4150,Z1286⟩⟩,⟨⟨Z400,(R u98 Z1836 98),Z3317,Z400⟩,⟨(R u79 (R u75 Z768 75) 79),(R u98 Z2157 98),Z3875,(R u79 (R u75 Z768 75) 79)⟩,⟨Z1070,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4038,Z1070⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z2837 127),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1494 u95 95),(R Z2910 u128 128),(R u65 Z117 65)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u34 Z1911 34),Z3684,(R u79 (R u75 Z543 75) 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2252,Z3929,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1179 u95 95),(R Z2641 u123 123),Z4062,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 (R u31 Z1566 31) 63),(R Z2990 u62 62),(R u65 Z231 65)⟩,⟨Z625,Z2008,Z3773,Z625⟩,⟨Z950,(R Z2323 u125 125),Z3985,Z950⟩,⟨Z1235,Z2693,Z4095,Z1235⟩⟩,⟨⟨Z332,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3120 u123 123) u128 128),Z332⟩,⟨Z711,Z2064,Z3833,Z711⟩,⟨(R u82 Z1012 82),(R u126 Z2375 126),Z4022,(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),Z2756,Z4162,(R u82 Z1319 82)⟩⟩,⟨⟨Z405,(R u98 Z1840 98),Z3339,Z405⟩,⟨Z789,(R (R Z2191 u47 47) u59 59),Z3900,Z789⟩,⟨(R u82 Z1103 82),Z2525,Z4043,(R u82 Z1103 82)⟩,⟨Z1404,(R u127 Z2846 127),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u79 (R u75 Z550 75) 79),(R u98 Z1938 98),Z3721,(R u79 (R u75 Z550 75) 79)⟩,⟨(R u82 Z901 82),(R Z2271 u112 112),Z3937,(R u82 Z901 82)⟩,⟨Z1190,(R Z2645 u123 123),(R Z4068 u96 96),Z1190⟩⟩,⟨⟨(R u65 Z238 65),(R Z1632 u64 64),(R u126 Z2998 126),(R u65 Z238 65)⟩,⟨(R u79 Z648 79),(R u48 Z2013 48),Z3789,(R u79 Z648 79)⟩,⟨Z962,Z2329,Z3994,Z962⟩,⟨Z1265,Z2700,Z4120,Z1265⟩⟩,⟨⟨Z342,Z1766,(R u126 Z3222 126),Z342⟩,⟨Z720,Z2093,Z3841,Z720⟩,⟨Z1052,(R u127 (R u79 Z2424 79) 127),Z4028,Z1052⟩,⟨(R u82 Z1328 82),Z2783,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1860,Z3488,(R u75 (R u65 Z443 65) 75)⟩,⟨Z794,(R u75 Z2200 75),Z3904,Z794⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),Z4047,(R u82 Z1113 82)⟩,⟨Z1428,(R u127 Z2852 127),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1441 u96 96),(R (R Z2883 u55 55) u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z452 65),Z1893,Z3619,(R u65 Z452 65)⟩,⟨(R u79 Z805 79),Z2227,Z3921,(R u79 Z805 79)⟩,⟨(R u31 Z1137 31),(R u98 (R u82 Z2587 82) 98),Z4054,(R u31 Z1137 31)⟩⟩,⟨⟨Z159,(R u126 Z1535 126),(R (R Z2959 u123 123) u125 125),Z159⟩,⟨(R u75 Z562 75),Z1958,Z3737,(R u75 Z562 75)⟩,⟨(R u82 Z909 82),(R (R Z2299 u47 47) u61 61),Z3945,(R u82 Z909 82)⟩,⟨Z1212,Z2656,(R Z4074 u96 96),Z1212⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R Z1729 u2 2) 34),Z3071,(R Z298 u66 66)⟩,⟨(R u79 Z657 79),(R u48 Z2031 48),Z3806,(R u79 Z657 79)⟩,⟨(R u82 Z998 82),Z2338,Z4010,(R u82 Z998 82)⟩,⟨Z1277,Z2733,Z4142,Z1277⟩⟩,⟨⟨Z353,(R u98 Z1826 98),(R (R u126 Z3229 126) u128 128),Z353⟩,⟨(R u79 (R u75 Z757 75) 79),(R u98 Z2148 98),Z3861,(R u79 (R u75 Z757 75) 79)⟩,⟨Z1064,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4034,Z1064⟩,⟨(R u75 Z1370 75),(R u126 Z2799 126),(R u75 Z1370 75),(R u75 Z1370 75)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1478,(R Z2906 u128 128),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z497,(R Z1900 u97 97),Z3680,Z497⟩,⟨(R u18 (R u1 Z838 1) 18),Z2232,(R Z3925 u96 96),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1159,(R (R Z2619 u55 55) u59 59),Z4059,Z1159⟩⟩,⟨⟨(R u1 Z211 1),(R u63 (R u31 Z1557 31) 63),(R (R Z2964 u123 123) u125 125),(R u1 Z211 1)⟩,⟨(R u75 Z597 75),(R (R Z1984 u47 47) u55 55),Z3760,(R u75 Z597 75)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2304,Z3982,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,Z2682,Z4079,Z1224⟩⟩,⟨⟨Z310,(R u98 Z1739 98),Z3112,Z310⟩,⟨Z663,Z2047,Z3829,Z663⟩,⟨(R u82 Z1009 82),Z2364,Z4018,(R u82 Z1009 82)⟩,⟨Z1288,(R Z2750 u125 125),Z4154,Z1288⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3321,Z402⟩,⟨(R (R u79 Z774 79) u95 95),(R u98 Z2160 98),Z3881,(R (R u79 Z774 79) u95 95)⟩,⟨Z1072,Z2488,Z4039,Z1072⟩,⟨Z1394,(R u127 Z2840 127),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1495 u95 95) u125 125),(R Z2911 u128 128),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1932 98),Z3716,(R u79 (R u75 Z544 75) 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2257,Z3930,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1180 u95 95),(R Z2642 u123 123),Z4063,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u31 Z1568 31) 63),(R u126 Z2992 126),(R u65 Z232 65)⟩,⟨Z628,Z2009,Z3784,Z628⟩,⟨Z952,(R Z2325 u125 125),Z3986,Z952⟩,⟨Z1245,Z2696,Z4107,Z1245⟩⟩,⟨⟨(R u79 Z334 79),Z1746,(R Z3121 u123 123),(R u79 Z334 79)⟩,⟨Z712,Z2065,Z3835,Z712⟩,⟨Z1023,(R Z2377 u112 112),Z4023,Z1023⟩,⟨(R u82 Z1322 82),Z2757,Z4163,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1841 98),Z3341,(R u1 Z423 1)⟩,⟨(R u48 Z790 48),(R (R (R Z2193 u11 11) u47 47) u59 59),Z3901,(R u48 Z790 48)⟩,⟨(R u82 Z1107 82),(R Z2537 u97 97),Z4044,(R u82 Z1107 82)⟩,⟨Z1413,(R u127 Z2847 127),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1500,(R (R Z2935 u59 59) u61 61),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u98 Z1942 98),Z3722,(R u79 (R u75 Z551 75) 79)⟩,⟨(R u82 Z902 82),(R Z2275 u112 112),Z3938,(R u82 Z902 82)⟩,⟨Z1191,(R Z2646 u123 123),(R Z4069 u96 96),Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1663 1) 34),Z3001,(R u65 Z239 65)⟩,⟨Z650,(R u48 Z2016 48),Z3791,Z650⟩,⟨Z963,(R u48 Z2330 48),Z3996,Z963⟩,⟨Z1267,Z2706,Z4121,Z1267⟩⟩,⟨⟨(R u79 Z343 79),Z1779,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u79 Z343 79)⟩,⟨Z722,Z2102,Z3848,Z722⟩,⟨Z1053,(R u127 Z2425 127),Z4029,Z1053⟩,⟨(R u82 Z1329 82),(R u126 Z2788 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1866,Z3495,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u48 Z795 48),(R u75 Z2205 75),Z3906,(R u48 Z795 48)⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2557 18) 34),Z4048,(R u82 Z1114 82)⟩,⟨Z1429,Z2855,Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
