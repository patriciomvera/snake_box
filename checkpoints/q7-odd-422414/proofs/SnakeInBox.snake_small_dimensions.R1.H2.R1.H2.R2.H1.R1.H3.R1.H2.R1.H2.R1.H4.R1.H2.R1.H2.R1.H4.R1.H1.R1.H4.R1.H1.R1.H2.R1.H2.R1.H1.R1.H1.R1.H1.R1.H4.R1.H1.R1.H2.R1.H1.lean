import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (lf 548871) (lf 1384489) (lf 132505178595473) (lf 3178809)) (node (lf 113809185431687) (lf 132504104607919) (lf 1117012018962530504) (lf 3383707)) (node (lf 100615582834823) (lf 136901614297241) (lf 136904835670185) (lf 12885426211)) (node (lf 1318945) (lf 7047159881) (lf 136905574121688) (lf 14362165334))) (node (node (lf 11208302727) (lf 15637881001) (lf 6241820755) (lf 3211591)) (node (lf 82209907429036952849072140) (lf 1990839) (lf 1810589) (lf 133050571571216)) (node (lf 48929945346057) (lf 35738222010417) (lf 16175194319) (lf 11677810734)) (node (lf 53330676293661) (lf 12175328511995280900106) (lf 3195139) (lf 16644874360))) (node (node (lf 900803498022609030) (lf 15906250925) (lf 16443416725) (lf 3318163)) (node (lf 1812127763) (lf 170428060852262) (lf 893029) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 132507057856689) (lf 12885450816)) (node (lf 864779649745649816) (lf 15906611405) (lf 3326221) (lf 864779649745649816))) (node (node (lf 918828892453707914) (lf 35737416622121) (lf 1777753) (lf 3457393)) (node (lf 17044108140563) (lf 66524279136297) (lf 1071983720075411622) (lf 95668115193886)) (node (lf 990879889489035404) (lf 127008023060679) (lf 136905641320629) (lf 16107044931)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 3195173) (lf 56628540203047)))) (node (node (node (lf 1204363) (lf 7046832169) (lf 1080978823225868432) (lf 3350935)) (node (lf 113810124955787) (lf 132503030833297) (lf 14832787659) (lf 9663963152)) (node (lf 118208171532435) (lf 106115288604825) (lf 7315742819) (lf 868387)) (node (lf 53328528793629) (lf 14564270279) (lf 1121530463204868280) (lf 1876064))) (node (node (lf 11208417415) (lf 1417355) (lf 7852499029) (lf 3440975)) (node (lf 114908697059469) (lf 4094107701) (lf 1827023) (lf 95667712540696)) (node (lf 101715094462613) (lf 1441187618644951072) (lf 16040714415) (lf 105565330604086)) (node (lf 53330676293649) (lf 13893197963) (lf 3350935) (lf 136354877866086))) (node (node (lf 5033287691) (lf 166029477404710) (lf 1540279456911376406) (lf 3490145)) (node (lf 1220755) (lf 12416639143) (lf 1941733) (lf 105563585773596)) (node (lf 17044376608787) (lf 1876181) (lf 1085498367650955440) (lf 12885729344)) (node (lf 434217) (lf 44535523139655) (lf 3375385) (lf 434217))) (node (node (lf 43433863553039) (lf 35737416605713) (lf 53332287348761) (lf 3277173)) (node (lf 30238650327059) (lf 35737953443865) (lf 66528037642313) (lf 113260301500446)) (node (lf 1302559) (lf 118211393151111) (lf 16712114357) (lf 13825212494)) (node (lf 96218610196615) (lf 53331750412361) (lf 3162407) (lf 96218610196615)))) (node (node (node (lf 1543577607) (lf 11879653543) (lf 14430150867) (lf 3506497)) (node (lf 113811198697607) (lf 132504104607889) (lf 14765670602) (lf 9664225296)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 62129722712141) (lf 100067235512366)) (node (lf 35736342749201) (lf 15638077641) (lf 1999084) (lf 16241279072))) (node (node (lf 9740205152083120300038) (lf 4094042157) (lf 14832804051) (lf 3342675)) (node (lf 7674566190327676371080) (lf 7852171285) (lf 14966972575) (lf 113259898847256)) (node (lf 119307817394327) (lf 12953452704) (lf 1657386792527921200) (lf 12214599734)) (node (lf 88521357598865) (lf 7315628109) (lf 3547567) (lf 133057014022256))) (node (node (lf 13624254603) (lf 11879702671) (lf 119311441649815) (lf 3424615)) (node (lf 29139004497941) (lf 1515577) (lf 1612345848116297798) (lf 10469769244)) (node (lf 33537051025429) (lf 56630687899719) (lf 16443662563) (lf 131954281152576)) (node (lf 1876137) (lf 1504245711217672206) (lf 3244315) (lf 1876137))) (node (node (lf 25840603750407) (lf 62126769446929) (lf 66526963769369) (lf 3375481)) (node (lf 47830836371463) (lf 106115288719541) (lf 132506789404873) (lf 15369224222)) (node (lf 122606352326807) (lf 1035941177416278150) (lf 1693419988130267224) (lf 13825294414)) (node (lf 127004935774343) (lf 62128917192781) (lf 3457327) (lf 127004935774343)))) (node (node (node (lf 4764852231) (lf 12416589993) (lf 14430134419) (lf 3227973)) (node (lf 1187857) (lf 16308953269) (lf 53332555702301) (lf 9664503824)) (node (lf 7896026202252887867526) (lf 35738221977629) (lf 132507057627309) (lf 117659421818926)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 1958111) (lf 1876074))) (node (node (lf 110511187370119) (lf 1450157) (lf 16443449557) (lf 3490135)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 1585320401054597152) (lf 126454038577176)) (node (lf 119309428007061) (lf 680003) (lf 132507192107217) (lf 12214681654)) (node (lf 106113677893785) (lf 15906480331) (lf 3227913) (lf 106113677893785))) (node (node (lf 9887797121271134789642) (lf 1071953480082833550) (lf 999917878962176150) (lf 3211625)) (node (lf 117108525703317) (lf 35737953558569) (lf 1071984270166999238) (lf 131951865233436)) (node (lf 51131384569883) (lf 98531217821732469624815622) (lf 2007157) (lf 14362001475)) (node (lf 125356406571176) (lf 8781650092566125297862) (lf 3473695) (lf 125356406571176))) (node (node (lf 96216999387275) (lf 106114751783081) (lf 136903762043081) (lf 3506553)) (node (lf 118207768879251) (lf 106115288719513) (lf 128108608430249) (lf 133051511095326)) (node (lf 122056529404054) (lf 5436416071) (lf 136905641238745) (lf 14362083414)) (node (lf 819750800968704134) (lf 132505178595533) (lf 3424567) (lf 819750800968704134))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825541159) (lf 132505178579089) (lf 3211577)) (node (lf 96217938927759) (lf 132503030849681) (lf 977398781112287384) (lf 83572547584016)) (node (lf 118207768879239) (lf 106115288703129) (lf 8855486620552901755048) (lf 13825064995)) (node (lf 18144022470681) (lf 5973286921) (lf 136905574121656) (lf 131955757547606))) (node (node (lf 10134610055) (lf 15637749897) (lf 7852433491) (lf 3342663)) (node (lf 82209907429036952849072136) (lf 1990803) (lf 14832803997) (lf 136349106503696)) (node (lf 84628054252200188107210772) (lf 35737953509409) (lf 16175194287) (lf 131953073193006)) (node (lf 35736342700049) (lf 13893214411) (lf 3227907) (lf 15435907174))) (node (node (lf 1138699) (lf 15906218125) (lf 1761367) (lf 3375457)) (node (lf 5570224147) (lf 170428060852246) (lf 958565) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 1679561) (lf 1085498367919587536) (lf 113262583201856)) (node (lf 864779649745649808) (lf 14832738445) (lf 3457297) (lf 864779649745649808))) (node (node (lf 1171471) (lf 35737416622097) (lf 53332287348821) (lf 3482023)) (node (lf 30238650343447) (lf 66524279136281) (lf 1908841) (lf 100066161770526)) (node (lf 120957017759892) (lf 118210990497927) (lf 16443662549) (lf 16241279043)) (node (lf 56628003266567) (lf 8781650092016033906830) (lf 3260709) (lf 56628003266567)))) (node (node (node (lf 9799024774) (lf 3825541129) (lf 1728595) (lf 3375425)) (node (lf 113811198697611) (lf 106114751733905) (lf 122060556353738) (lf 95667175669776)) (node (lf 100615985488007) (lf 136902151184553) (lf 7315742795) (lf 16107044899)) (node (lf 18144022437905) (lf 15638012103) (lf 942187) (lf 15435874400))) (node (node (lf 13355901063) (lf 1433739) (lf 6241820693) (lf 3457359)) (node (lf 114910844559503) (lf 7852204085) (lf 1826975) (lf 100065759117336)) (node (lf 119307280507029) (lf 106115221553312) (lf 1080995317645164718) (lf 12214362166)) (node (lf 88521357631641) (lf 113263389532298) (lf 3449251) (lf 16107044970))) (node (node (lf 5033385995) (lf 166029477404686) (lf 1540278906820018198) (lf 3514795)) (node (lf 1237139) (lf 12416639127) (lf 2007269) (lf 10469531676)) (node (lf 17044376608779) (lf 125358554317000) (lf 1085497268139327664) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 1504246261309063238) (lf 3424537) (lf 10773348927599370633250))) (node (node (lf 25840603750411) (lf 62126769446957) (lf 66526426882073) (lf 3309941)) (node (lf 47830836371475) (lf 66524816023593) (lf 108807456308923179341512744) (lf 117658348077086)) (node (lf 1288047087694594070) (lf 127007486173319) (lf 9150688575524852891828) (lf 13825253454)) (node (lf 127005338443943) (lf 62128917192783) (lf 3309863) (lf 127005338443943)))) (node (node (node (lf 2617319431) (lf 12416524455) (lf 133605092925651) (lf 3522881)) (node (lf 113811198828687) (lf 8855301943827497320616) (lf 14899888330) (lf 113259361976336)) (node (lf 6715326495144419672198) (lf 9150449853405433594024) (lf 62129722712109) (lf 105564793733166)) (node (lf 53328528793617) (lf 15638143177) (lf 1999068) (lf 16643981408))) (node (node (lf 9740205152083657170950) (lf 4094009357) (lf 16443416787) (lf 3359063)) (node (lf 7674638247921714299016) (lf 1515701) (lf 1585320401323098192) (lf 117657945423896)) (node (lf 119307280507017) (lf 106115221553312) (lf 1657386792527724592) (lf 12214640694)) (node (lf 106113677910169) (lf 6241755149) (lf 3383707) (lf 136355548954736))) (node (node (lf 1171595) (lf 16040468655) (lf 122609976533143) (lf 3457383)) (node (lf 46731190542357) (lf 35737953558581) (lf 1612345848116068390) (lf 15369207836)) (node (lf 51129237069845) (lf 56630687948871) (lf 16443662547) (lf 133053792796736)) (node (lf 1482925) (lf 131405666967755) (lf 3326235) (lf 1482925))) (node (node (lf 43432789794823) (lf 106114751783085) (lf 103972048106303450790821912) (lf 3424633)) (node (lf 47832447049751) (lf 101717107974297) (lf 132506789404841) (lf 126454441230366)) (node (lf 122606352326799) (lf 1035945575462789254) (lf 1693419988130267192) (lf 131955220676686)) (node (lf 100617059360903) (lf 53331750395921) (lf 3506479) (lf 100617059360903)))) (node (node (node (lf 2617434119) (lf 11879653513) (lf 16309182611) (lf 3260741)) (node (lf 44531361898505) (lf 1482899) (lf 1567303803253391388) (lf 126453501706256)) (node (lf 7896026205551489900678) (lf 35738221912093) (lf 15906480301) (lf 11677728814)) (node (lf 53328528777241) (lf 1663051) (lf 1949918) (lf 16107044965))) (node (node (lf 92919001391241) (lf 1417357) (lf 14564368533) (lf 3539287)) (node (lf 1204243) (lf 16443187381) (lf 15436906723) (lf 10201415704)) (node (lf 119307817394313) (lf 811075) (lf 132507192107185) (lf 131953610063926)) (node (lf 106113677893777) (lf 13758980237) (lf 3260681) (lf 106113677893777))) (node (node (lf 86321394720907) (lf 1450033) (lf 972895731106496662) (lf 3342697)) (node (lf 954862087250813074) (lf 35737953558553) (lf 1071984270166999206) (lf 133051376877596)) (node (lf 51131384569877) (lf 118211393167559) (lf 13724904574675183108148) (lf 786499)) (node (lf 1368103) (lf 8191291231262545068174) (lf 3490079) (lf 1368103))) (node (node (lf 113809185431691) (lf 97318524493969) (lf 119311441666201) (lf 3539321)) (node (lf 87421443301511) (lf 136902151184567) (lf 136905372803273) (lf 136350046027806)) (node (lf 122056529404046) (lf 5973286983) (lf 136905641238713) (lf 14362124374)) (node (lf 1035927981531660455) (lf 114912858316945) (lf 3473719) (lf 1035927981531660455))))) (node (node (node (node (lf 1138823) (lf 2751782921) (lf 132505178546321) (lf 3277113)) (node (lf 113810124972175) (lf 106114751766673) (lf 1117012018828214424) (lf 85771570872336)) (node (lf 118209782161559) (lf 136902151184565) (lf 9150634525732254580904) (lf 14362001443)) (node (lf 18144022470673) (lf 7047028745) (lf 136905573990584) (lf 133055269191766))) (node (node (lf 11208351879) (lf 8560118009301034123400) (lf 6241853525) (lf 3342667)) (node (lf 79724190736521) (lf 133053122248850) (lf 14832738461) (lf 85772107743256)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 16040911055) (lf 133052584837166)) (node (lf 53328528744465) (lf 113813212455051) (lf 3293443) (lf 131956831289446))) (node (node (lf 1812045835) (lf 1433647) (lf 1540279456911474758) (lf 3440993)) (node (lf 5570256915) (lf 1396146674501730326) (lf 1876195) (lf 95667980976156)) (node (lf 7969822190145161576584) (lf 1745097) (lf 1085498367919587504) (lf 117660629778496)) (node (lf 864779649611399312) (lf 15906480269) (lf 3490065) (lf 864779649611399312))) (node (node (lf 25840603766799) (lf 62126769446959) (lf 53332287348809) (lf 3506545)) (node (lf 47830836387863) (lf 35737953542169) (lf 66528037642343) (lf 105563719991326)) (node (lf 120957017759884) (lf 127007083520135) (lf 16443662517) (lf 16643981379)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3309861) (lf 88859811084653856798556166)))) (node (node (node (lf 1105927) (lf 7046897705) (lf 63227757748243) (lf 3440961)) (node (lf 96217938911367) (lf 132504104607913) (lf 14899970258) (lf 100065222246416)) (node (lf 118208171532423) (lf 136902151184537) (lf 7181459531) (lf 16241279011)) (node (lf 35736342749209) (lf 13490512009) (lf 16443613405) (lf 868448))) (node (node (lf 13356032135) (lf 11678351498) (lf 7852433429) (lf 3490127)) (node (lf 97316510998665) (lf 4094074901) (lf 14967038159) (lf 105563317338136)) (node (lf 88520954929289) (lf 12953518256) (lf 1974385) (lf 113261912113206)) (node (lf 88521357631633) (lf 1679437) (lf 3482023) (lf 16241279082))) (node (node (lf 9597722763) (lf 1360113478899384334) (lf 119311441748119) (lf 3539297)) (node (lf 14161207443) (lf 12282290327) (lf 1892455) (lf 113260167282716)) (node (lf 1270030489893355530) (lf 1630279) (lf 1990771) (lf 126456722931776)) (node (lf 1417385) (lf 1504246261309063182) (lf 3490073) (lf 1417385))) (node (node (lf 43432789794827) (lf 35737416572945) (lf 66526963769429) (lf 3342709)) (node (lf 47832446984211) (lf 66524816023577) (lf 108807751456828358694338600) (lf 10603986974)) (node (lf 1288047087694594062) (lf 127008023044231) (lf 2039929) (lf 15369617486)) (node (lf 100616656707719) (lf 53331750412305) (lf 3359023) (lf 100616656707719)))) (node (node (node (lf 4764803079) (lf 11342766217) (lf 16309199059) (lf 3547567)) (node (lf 7600770206283894702214) (lf 8855234388183685070992) (lf 1810525) (lf 117657408552976)) (node (lf 7895918115861830975622) (lf 9150418326558640242840) (lf 16175177933) (lf 11677491246)) (node (lf 53330676293663) (lf 14564270217) (lf 1933532) (lf 15436914790))) (node (node (lf 84122371432583) (lf 7315365933) (lf 14295916693) (lf 3424599)) (node (lf 7674638256168252850316) (lf 1482901) (lf 1585320401323098144) (lf 10201333784)) (node (lf 119307817394325) (lf 581699) (lf 1657386792259289136) (lf 15369420854)) (node (lf 106113677910161) (lf 14027432139) (lf 3178761) (lf 136355683172466))) (node (node (lf 13624270987) (lf 131403519221927) (lf 999917878962176198) (lf 3506535)) (node (lf 86321931657363) (lf 31339772813337) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 33537051025421) (lf 47834057990151) (lf 16309313747) (lf 136352327729216)) (node (lf 1876141) (lf 113813078204559) (lf 3359007) (lf 1876141))) (node (node (lf 43433863667727) (lf 97318524526737) (lf 136903762043093) (lf 3449251)) (node (lf 47832446984199) (lf 136901614297269) (lf 136904835915977) (lf 10604068894)) (node (lf 87971601760398) (lf 1035945575865442438) (lf 1693419988130136120) (lf 133054732320846)) (node (lf 127005338427527) (lf 53331750363153) (lf 3522863) (lf 127005338427527)))) (node (node (node (lf 9597689991) (lf 15637815465) (lf 1089988771796639890) (lf 3293509)) (node (lf 44533509398537) (lf 1990837) (lf 1810645) (lf 9664544784)) (node (lf 7896026205551422750854) (lf 1423171020843745308) (lf 1080994217999302828) (lf 15369355310)) (node (lf 35736342732817) (lf 58829174317131) (lf 3162371) (lf 16241279077))) (node (node (lf 110511187435657) (lf 1941677) (lf 16443482325) (lf 3211609)) (node (lf 1812111379) (lf 1499191) (lf 16242213091) (lf 131951596797976)) (node (lf 119309428072601) (lf 598083) (lf 132507191877809) (lf 133053121708086)) (node (lf 106113677861009) (lf 14832771277) (lf 3326217) (lf 106113677861009))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 999917878962077846) (lf 3285391)) (node (lf 954862087519248530) (lf 66524816023607) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 51131384569869) (lf 127007486189767) (lf 16712114419) (lf 15435874371)) (node (lf 30239724216359) (lf 8781587041621250719886) (lf 3522847) (lf 30239724216359))) (node (node (lf 87420906365063) (lf 132503030849705) (lf 136903762026649) (lf 3187075)) (node (lf 100615985504407) (lf 101717107875993) (lf 136905372803241) (lf 11677319203)) (node (lf 999887088878010510) (lf 4899528713) (lf 136905641107641) (lf 15369683030)) (node (lf 1035923583082487942) (lf 132505178595529) (lf 3506487) (lf 1035923583082487942))))) (node (node (node (node (lf 1204359) (lf 3288670217) (lf 941365585509941392) (lf 3277117)) (node (lf 96217938911371) (lf 132504104607917) (lf 14967087315) (lf 86871082516496)) (node (lf 100615985488019) (lf 136901614280857) (lf 9150666052578913616040) (lf 786467)) (node (lf 35736342749213) (lf 14027399367) (lf 136904768684216) (lf 136353804124246))) (node (node (lf 13355835527) (lf 1433773) (lf 7852466261) (lf 3359055)) (node (lf 97316511015053) (lf 1482805) (lf 1827031) (lf 86871619387416)) (node (lf 84122774184073) (lf 1441187618913386528) (lf 16040911023) (lf 136351119769646)) (node (lf 53330676293657) (lf 13758980235) (lf 3326211) (lf 133056342933606))) (node (node (lf 1812062219) (lf 26941189316623) (lf 1540279456911474710) (lf 3473761)) (node (lf 10134659219) (lf 170427993604118) (lf 1908965) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 1745101) (lf 1085498367919390896) (lf 12885688384)) (node (lf 319523) (lf 1695823) (lf 3522833) (lf 319523))) (node (node (lf 43432789811215) (lf 62125695688721) (lf 66526963769431) (lf 3539313)) (node (lf 47832447000599) (lf 66524816023605) (lf 66527500755017) (lf 10603749406)) (node (lf 120956816359564) (lf 127008023109831) (lf 16712114389) (lf 117661569302606)) (node (lf 100617059377319) (lf 53331750412365) (lf 3326245) (lf 100617059377319)))) (node (node (node (lf 1006706695) (lf 7046766601) (lf 12470512450370236071954) (lf 3473729)) (node (lf 113810124955783) (lf 132503030800529) (lf 14899970250) (lf 105562780467216)) (node (lf 118209782210711) (lf 136901614182553) (lf 1941613) (lf 16643981347)) (node (lf 53328528793625) (lf 14564335817) (lf 16376496348) (lf 16107044960))) (node (node (lf 7305658333200028598407) (lf 1417261) (lf 14564368595) (lf 3539279)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 14967038111) (lf 10201096216)) (node (lf 101715631349911) (lf 12953518240) (lf 1657386792527921232) (lf 117659958689846)) (node (lf 106113677910173) (lf 6241787981) (lf 3514795) (lf 16643981418))) (node (node (lf 1155211) (lf 166029410222094) (lf 122610110881943) (lf 3359079)) (node (lf 1728659) (lf 101167352037526) (lf 57731273252903) (lf 117658213859356)) (node (lf 1286173) (lf 47834058006599) (lf 7852679251) (lf 12885770304)) (node (lf 1482921) (lf 1504246261309030414) (lf 3522841) (lf 1482921))) (node (node (lf 43433863536651) (lf 62126769446953) (lf 66526963769417) (lf 3252619)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 136905372803303) (lf 10604027934)) (node (lf 1288047087694561294) (lf 963883583378350214) (lf 66527500640313) (lf 126457662455886)) (node (lf 127005875314855) (lf 62127843434513) (lf 3440943) (lf 127005875314855)))) (node (node (node (lf 1543626759) (lf 15637749927) (lf 16309215443) (lf 3195205)) (node (lf 7600842271574514024582) (lf 1499317) (lf 53332555767837) (lf 9664462864)) (node (lf 7896026205551489900690) (lf 9150449853405299277976) (lf 16175177901) (lf 113261375242286)) (node (lf 18143888220177) (lf 15638012041) (lf 16376496348) (lf 868453))) (node (node (lf 110510650499207) (lf 7315234829) (lf 14832836821) (lf 3473751)) (node (lf 7674638256168252850312) (lf 2007221) (lf 1585320401323032608) (lf 15369175064)) (node (lf 119307280490633) (lf 614467) (lf 132507192107241) (lf 126456051843126)) (node (lf 88521223381137) (lf 14832738507) (lf 3211529) (lf 88521223381137))) (node (node (lf 1663115) (lf 11745419407) (lf 8191327264458147414166) (lf 3539303)) (node (lf 99516339658901) (lf 66524279136309) (lf 128108608643271) (lf 10469851164)) (node (lf 51129237069837) (lf 98531217785703672605851654) (lf 134156727894226) (lf 13825065027)) (node (lf 1876149) (lf 131405532717199) (lf 3440927) (lf 1876149))) (node (node (lf 87420906365067) (lf 132503030849709) (lf 119311441764505) (lf 3473785)) (node (lf 87421443301523) (lf 106115288719529) (lf 136904835915945) (lf 131951999451166)) (node (lf 999887088878010510) (lf 1646665) (lf 1693419987324829752) (lf 136353267253326)) (node (lf 127005875298439) (lf 62128917192721) (lf 3359031) (lf 127005875298439)))) (node (node (node (lf 10134560903) (lf 12416524425) (lf 1744981) (lf 3342661)) (node (lf 82208726765350394861289480) (lf 1499283) (lf 1810637) (lf 131951059927056)) (node (lf 1253401) (lf 1581121) (lf 16175194343) (lf 126455514972206)) (node (lf 53328528777233) (lf 58829174300683) (lf 3187075) (lf 16242221170))) (node (node (lf 110512261243017) (lf 11879686285) (lf 14832803989) (lf 3244381)) (node (lf 5570207763) (lf 31339772698647) (lf 860261) (lf 133051108442136)) (node (lf 6789122479188201341064) (lf 630851) (lf 132507057856721) (lf 136351656640566)) (node (lf 725166411895472272) (lf 15906513101) (lf 3244301) (lf 725166411895472272))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 999917328870719638) (lf 3375473)) (node (lf 1237015) (lf 31339772715033) (lf 1071984270166769830) (lf 10603487262)) (node (lf 87971467526284) (lf 113812943986823) (lf 136905641320661) (lf 868419)) (node (lf 56628003282983) (lf 8781650092566125297806) (lf 3178789) (lf 56628003282983))) (node (node (lf 96216999387271) (lf 106114751783057) (lf 136903761928345) (lf 3219847)) (node (lf 118208171548823) (lf 136901614297257) (lf 132506789159081) (lf 12214255651)) (node (lf 122056462221454) (lf 5436416009) (lf 136904835801273) (lf 126458199326806)) (node (lf 1035927981531652230) (lf 114912858284177) (lf 3522871) (lf 1035927981531652230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6a3dbc41708a9 0x1c4a3dcc69704ce 0x1a3a3ddc26704e2 0x1ef63dd868b04ca) (w 0xd2a3dfc3eb0795 0xe1c1ef47c1871e 0x19412547c387c6 0x193e340864e8f8b)) (q (w 0x182c2eac6810ba9 0x1f2633a85ee8f8f 0x1f2e3c584e50f25 0x1af23e6c6810c15) (w 0x1f3e3d9878f08e2 0xca4309c5b10c25 0xca42d786108fa3 0x19d433947d38bb6))) (q (q (w 0x15cc3ebc60d0fab 0x12123edc3290fb3 0x11ec1a547dd871e 0x1f8634085ec8fbf) (w 0x19ce33986750c89 0x1f962ba87e38972 0x15c23f3c1950971 0x175432147e989ca)) (q (w 0x19c23f6c16f0fd7 0x193c33847ef8d02 0x13943f484d10c9f 0x187432085e48fe3) (w 0x194a3f9c3410396 0x1f342f646538b5a 0x1fbe3f785f68f9b 0x122a3fac2170a0d)))) (q (q (q (w 0xed43e047f7882e 0x197a3fdc3e10ff3 0xffc1a547fd8d02 0x16c42ee47ff87f6) (w 0x171632585c49003 0x78412448038cca 0x16cc2f6824a900b 0x4040f982ce8bdb)) (q (w 0x20261328328900f 0x202e2f886630bb1 0xf8a406c10308b9 0x64434b47fb8ff6) (w 0x15bc29a480f832a 0x190c32f83290972 0xa8c005456f8c16 0x204e087817e9023))) (q (q (w 0x117240ac2dd0581 0x5b240bc387071e 0x38c0b748199016 0x8f42c8481b831e) (w 0xc9c3e3816e903b 0x207e18181d88f8f 0x1b8438c80ff02f1 0x208e049817a9043)) (q (w 0x1844412c64b0c91 0x18aa414c4b7104f 0x192c316462b8cc6 0x17e2415c5f30c5b) (w 0x1fac25b45ab8b56 0x16541208330905b 0x207e184881e905f 0x20c624f83a3091d))))) (q (q (q (q (w 0xc9a23bc4770fbd 0x16b42f847df904e 0x20ce307824d0be3 0x132441ac4cb0b21) (w 0x20e634085f6906f 0x15d241dc7ef0589 0x20e4305483d8fae 0x17f2420c2c5107f)) (q (w 0x176c16288438b5e 0x1324265858e908b 0x18d633a8634908f 0x212e22488498bae) (w 0x19c4319c6810c65 0x213e2d585d6909b 0x214629a85b10ccd 0x214e2ed8843058d))) (q (q (w 0xcc22d8c5b10be9 0xb743c3485584e6 0xd2a42bc7450e5e 0x119c39f4859893e) (w 0x190a42dc7310e5e 0x16bc2ed485d8c66 0x1d1c16e87928b5f 0x19fc2f045db8e62)) (q (w 0x762301c1cb0c06 0x20dc40f485f8efa 0x72c2d485e690c3 0x179e1d4848e8b53) (w 0x5e2431c08702f5 0x15742c2486581ee 0x21a63f0864290cf 0x224005486b849a)))) (q (q (q (w 0x21be043817e90db 0x5fa436c86d0e85 0x166a438c0930962 0xa0419648738a52) (w 0x21de419832690eb 0x190c340c6810c4d 0x160243dc3cf10f3 0x18ac2ec487d8aba)) (q (w 0x220628a854690ff 0x220e0f584f309bd 0x17e2442c6530c6d 0xa1c19845f98f92) (w 0x221e425816e8f93 0x5ba444c6750c51 0x180c17747d38fa6 0x222e15a80dc8c07))) (q (q (w 0x2236126880b02dd 0x151c2a283910a09 0x131c2658582911f 0xe3c1c985489123) (w 0x22562d686609127 0x225e38c84670e4d 0xc5244cc36b07c1 0xca244dc1cd03a6)) (q (w 0x6ac0bc489d84c6 0xc4a450c0ff113f 0xeaa451c1cd03a6 0x22962468493076e) (w 0x84c0fd48a78126 0x22a6208834a83f7 0x22ae08681090015 0x217a456c3e507c1)))))) (q (q (q (q (q (w 0x19f42ce48af8432 0x22c60e580030bbe 0x22ce12587cd064d 0x16762cf859d0005) (w 0xb0a2cfc38706e5 0xf822d9c5b30bee 0x1fbc2bb45f78056 0x167c1ef48b5858a)) (q (w 0xb74360459f87c6 0xb7438948b785b6 0x15c24948b98e22 0x22f61fe834a9177) (w 0x135245fc2e30ae9 0xe4420348c183c2 0x2052461c5450a8e 0xca2462c329107e))) (q (q (w 0x99c29a48c785ba 0x13942bb48c987ee 0x189e3fe86269197 0x16b633085ad0c1d) (w 0x164a330c4770289 0xb7437247fd8ab2 0x216624e8858919b 0x3340bc48cf8916)) (q (w 0x234e41f82c291a3 0xadc2c948d5864a 0x236624a87fc91af 0x1aca46dc35b10b1) (w 0xaf442b82e30366 0x237e219841c91bb 0xf82470c2f70659 0xffc0e248e387fa)))) (q (q (q (w 0x239e287859491cb 0x1652474c4f10a85 0x39c35a48eb887a 0x23be047800a91db) (w 0x1a7a478c5490ea1 0x994479c72304c6 0x1ef447948f5848a 0x23de171875491e7)) (q (w 0x23e6047802902fd 0x194247dc4170925 0x20ec2b948fd8cea 0xa4016845e9077) (w 0x240621b834a91ff 0x21b2481c35b07b1 0x1412436c743011e 0x24162a18547043a))) (q (q (w 0x241e21c83950695 0x922484c36908bd 0x884281490b8bf2 0x15ca486c5810b0a) (w 0x17c4125490f8ab2 0x17d642885f49223 0xcc419782190629 0x21461c8834a862b)) (q (w 0xb1a489c07702f5 0x131425d490b9216 0x24561c4836e8977 0x12e23efc7df0969) (w 0x192c332491787ee 0x246620b84588ccb 0x155a406c4771019 0x1054246891b887a))))) (q (q (q (q (w 0x247e23484b4923b 0x24862c082210b09 0x248e22f838908b1 0x2496161883f0651) (w 0x1c44493c0650d19 0x5ac42484469253 0x24b611b87f29257 0x24be24983b70919)) (q (w 0x137a498c0e502d5 0x5ba499c391070e 0x15aa49ac2c3109e 0xc9249bc2b70aa6) (w 0x21e4259483d907a 0x112442e84b89273 0x24ee0dc832e90bb 0x15dc12d84e30a91))) (q (q (w 0x12e249ec2ed0652 0xfb40b687eb8fd6 0x1f8c2bb493f80ce 0x212a3f1c4e508e2) (w 0x212e49880e508d2 0x24c6256836708bd 0x19224a0c1b102f9 0x21e41e546498cca)) (q (w 0x18e24a1c4b90ccb 0x1124421c2c31086 0x21fe43f816e928b 0x5ac427c84f0585) (w 0x111c424816e928f 0x252e3f5816a9293 0x136a4a6c3eb0a5d 0x12e24a7c1ef09e6)))) (q (q (q (w 0xa2c199495187d2 0x25560c786a892a7 0x7b60f682fd059d 0x160230fc61f0681) (w 0x69c42e49578a7e 0x192c31c495981ce 0x17fe30a85fe8c73 0x256e22a802b08b1)) (q (w 0x257629786490965 0xb1a4afc28d0659 0xdc422a49618bfe 0x214370437192b6) (w 0xfac29949638d16 0x259e079816a92cb 0x156c30e86410cd5 0x139426849698682))) (q (q (w 0x25b610c82ce92d7 0x25be3228635088d 0xdba30cc6190681 0x25c626c84db005a) (w 0x1fd626c87f509c1 0x163a4b9c4ef0b01 0x255437049758aba 0x2c45580f912ab)) (q (w 0x25e642c897492ef 0x258a30ec61d0681 0x20824b1c1950352 0x25ee2218181032a) (w 0x185406f85dd02dd 0x25f643c84b68bbb 0x24e43df497f879a 0x260607982c29273))))))) (q (q (q (q (q (q (w 0x1c8a4c1c49d0b1d 0x19424c2c71f12d6 0x1c8c4c287bf1112 0x96c27185448ca3) (w 0x24e61f589389113 0xca24c2c06702d9 0x324445498785b6 0x15ae265856a9117)) (q (w 0x140a28ec4c90a39 0x131c2834503898e 0x141626385048a0f 0x23ea418c4a91061) (w 0xc7c47948fb894e 0x23be04488ee91e7 0x24da483c4cb120d 0x12fc27549378996))) (q (q (w 0x130e261855a89d7 0xe821acc33506b1 0x12fc27643a1866e 0x103e19c840e89db) (w 0xd5a0f2c1c703c9 0x12b44844357866a 0x23e625888f88ab7 0x5fa0f6c10103d9)) (q (w 0x23743c34909895e 0x2566234895891bb 0xa2d2c5a50005 0x168400145a78b4e) (w 0xe2d180028b43 0x72a2d1c5df0395 0x178c0e545df8bc2 0x72e2f281ca8bc3)))) (q (q (q (w 0xd022f1c6170681 0x19d42e543418c36 0x170e33185c28b97 0x171a2e6c64b0b99) (w 0x18542e745c78c2a 0x179633e85e88b9f 0x177a2d0c67f0b41 0x19fc2f145df8cfe)) (q (w 0x16e633785b88bc7 0x1862001c66f0005 0x19742dd45e98cde 0x178632e85e08b77) (w 0x16921a0c65d0681 0x190430e45a58c82 0x16f630485bc8c2b 0x174a2e0c6090b81))) (q (q (w 0x18242d345d38c12 0x12f626284bc8b4f 0x24fa304c433126d 0x63c42546178326) (w 0x186e19085728c33 0x4620fec02103f9 0x17fc161461d8046 0x192e28a89048c83)) (q (w 0x166a32ec4311235 0x3ac2d346638a3e 0x14ca337c16f01e2 0x14c1164675912a) (w 0xca43eb85768cfb 0x1f5e14381d88cff 0xcbc19883090606 0x394495484b8e3a))))) (q (q (q (q (w 0x14bc31383ca920b 0x24ae21985929237 0x2a49bc0e7088d 0x1ff42ba493f804a) (w 0x262e31989898ce2 0x26362ef865909d5 0x24f24c7c07d02f9 0x175c2ea87d50c16)) (q (w 0x264e06f817c9323 0x163a4cac5670b25 0x16b429a49978ace 0x9c22f45ad8652) (w 0x266e38e81d89333 0x13aa00cc01906b1 0x12941a5420d841a 0x69c19244a38946))) (q (q (w 0x25ee4bd86a8933b 0xd8428f84f109b1 0x26861488330933f 0x69c0d287130d16) (w 0x69c4bd49a38302 0x151c1c8854492f7 0xf3400c83ca934b 0x15dc15584c28033)) (q (w 0x158c20985568557 0xaae15585708827 0xf2c02480170b4d 0x212c3894017879e) (w 0x268c35481810342 0x103c00b86309097 0x30e22284490186 0x15d24d3c3b90755)))) (q (q (q (w 0x1c4a106c571041a 0x18fc24d49a9865e 0x1241d0449b8bd2 0x2c2024c3cf0796) (w 0x40c4aa43a18776 0x12321ddc977021a 0x18fe25385e9882e 0x12d232dc5a90cb5)) (q (w 0x16724aac325104e 0xd8442c49778086 0x26b6430893a9357 0x1c824d7c88b0285) (w 0x7924d8c7250b16 0xe2c26d45eb8bd6 0xee42ca49b389c2 0xf1c24883ab136b))) (q (q (w 0x26dc02b8490936f 0x26e62a98592936f 0xeaa4dbc9b1136e 0xf1c24989bb80ae) (w 0x26fe4db89bd893e 0xb8403985a50bd5 0x5bc163814b0292 0x1c4407989670586)) (q (w 0x193440085ff0542 0x12ac3708189096a 0x1c9c37e8715137e 0x26c426688970e32) (w 0x26dc25086c5092a 0x25be4b784b48bd7 0x1c4c45c88f30651 0x5e40c081b30362)))))) (q (q (q (q (q (w 0x39c07986a90dc2 0x184c319844701be 0xfac259864d0c86 0xa8433187110e46) (w 0x12542f5840b090e 0x225c38c8727136e 0x15c11645eb9362 0x12442ca823d136f)) (q (w 0x111421187e8937f 0x1a0431987d50186 0xfac25986430c8a 0x26f44df40c386a6) (w 0x1c440798448937b 0x12d432182a10c66 0x1b8425086c50312 0x26fc24a89bd0956))) (q (q (w 0x1c7c1a989b1112e 0x26c24dec7190bd6 0x1b124dfc9bd1372 0x12d439184a11096) (w 0x19144df84950186 0x26f420584450c6a 0x15342f5871f06a6 0x1c9c37e87151362)) (q (w 0x1642061c8970e32 0xdb422e45eb8aa2 0x212e1b1845c8dfb 0x30c25385e91361) (w 0x26f617182c28bd3 0x19342ff82a10e22 0x1aa44d184b5137f 0x115422f847b01be)))) (q (q (q (w 0x15c47d49c1892a 0x27161b188111387 0x271422a84611381 0x129c393871d10b2) (w 0x26fc35449c1882e 0x118423d80df0966 0xfac24a845508be 0x246c2848720937f)) (q (w 0x139447d839b0ca2 0x26fc1a683610e3e 0x270439183eb10b2 0x129c2f489b1082e) (w 0x30e06187270e3a 0x1072284c3530889 0xeac24745e9819e 0x123420e80090ca3))) (q (q (w 0x51c06380dc9237 0x16a433640c7828a 0x30e061871a937f 0x1aa403b81a50d15) (w 0x5e4410817b0776 0xeee0c087190dc2 0x7e2410c2fb0659 0x14542c7402d805a)) (q (w 0x136c01684d89383 0x1034075844a805b 0x271627d834a881b 0x11d623c84750695) (w 0x25c24e3c4f509b1 0xd2a4b8c4d90712 0x1f024e4c47f08fa 0x5ba3e0c437077a))))) (q (q (q (q (w 0x160a4e5c0a30242 0x164a4e6c56905ea 0x129c2cd49cf8ad2 0x274e072885c93a3) (w 0x169c31249d5831e 0xf3c024806d00e6 0x161a024c353081a 0x189627b840d85fe)) (q (w 0x1c424ebc03b0289 0xbfc18786a901ce 0x276e28d859493b3 0x166a4eec38b08a9) (w 0x192425b49df8a56 0x278e071816a93c3 0x122e1e083b90915 0x11d4245849f12e9))) (q (q (w 0x2572245c417094e 0x1c8c4ba83eb0a1e 0x138c1c984ef10b2 0x12424f2c4610e3a) (w 0xef41a549e78756 0x129c4ee885893d3 0x277638e863f082e 0x27644f5c81d1335)) (q (w 0xacc15087110586 0x17fc4ecc2d10aba 0x1c7424587190c9a 0xa3c183899a93db) (w 0x150c2a486a90a2e 0x1c8c345851f1346 0x12d41f283eb07da 0x27942c189ed0966)))) (q (q (q (w 0x26c42ae84610e36 0x12542c9499b8186 0x26c42ae899b1347 0x1efc391499b8186) (w 0xd2c28689750a2a 0x138c1c984d110b2 0x18ac32989d90b06 0x111431d86370bfe)) (q (w 0xd4c2ab840b085e 0x1c644cd871f0976 0x11842ae87210916 0x1c6c06189b10e3a) (w 0x266e255817a8e43 0x27960c081950dc2 0x25764ae850f0b21 0x1b1429781a113c1))) (q (q (w 0x164c2c884a10a1e 0x11a4354830d0e26 0xfac4ee871912ba 0x160427185850e36) (w 0x30c4d887210aba 0x257628b85908d8b 0x21641a5851512e9 0x12ec2ab89dd882a)) (q (w 0x1b1439184ef09f6 0x1c842ae85810e3a 0x15744d180c31362 0x44a061c0c31362) (w 0x87428146c5800a 0x14941b384d88a07 0xeee0c783ba8e43 0x1b84345808502f5)))))))) (q (q (q (q (q (q (q (w 0x2160c0818f034a 0xd2a1ddc4430775 0x1ec00549e18866 0x11a449b49ed8102) (w 0x26564ca834a926f 0x1c5c4f7c5250b35 0x16342c049f18186 0x21644cb834a93e7)) (q (w 0x5b40a5866e932f 0x258e4b189e48cdf 0x123a4f2c6490a65 0x18242cb49f58946) (w 0x19ce33984b493ef 0x16a24fcc5210b35 0x5ba4fdc26b04de 0xcbc45c49fd81e6))) (q (q (w 0x6ec19749ff85a2 0x280e17d832e9403 0x12ec502c4170aad 0x1574061871713de) (w 0x5fa503c9b10e4e 0x1c4407986e111de 0x33c22380df0542 0x27c425d85570816)) (q (w 0x30c38b86430c66 0xedc48048ef8aba 0x15742448592876f 0x27644b189a89413) (w 0xd34222863b0bfe 0x33c4f68a0907b6 0x27c425d85570816 0x6041f283f70d16)))) (q (q (q (w 0x1c6447784b50966 0x1c5c393855d140e 0x1c8c4d8871b0186 0x26a61f284b291df) (w 0xcbc198828510c1 0x1aa4389868b13b3 0x6041dd897b07ee 0x19e441284b50966)) (q (w 0x12ec2ab85590fd2 0xeee38f8723082e 0x3cc35481b30dc1 0x1c4445c89ff01ce) (w 0x155c20582a1088e 0x1f543f485770ab2 0x139432186450c66 0x258c4ec87129173))) (q (q (w 0x2141fb86a90d16 0x22e425a84b30302 0x1c7c1dd87190976 0x30c38b88ef13e2) (w 0x21639189b10e36 0x27aa1ddc55f0aad 0x15742c289210566 0x21423089b10e4e)) (q (w 0x1edc46d863e8967 0x12cc2b688970e3a 0x30c38b808508c2 0x22f2042c9b10e36) (w 0xff448144b387f2 0x1c5c4fc80848abf 0x158c2c940858186 0x19ae30a866a8c7f))))) (q (q (q (q (w 0x30c38b84a90109 0x1a2e32484b8810b 0x119c25c46a98a5e 0x1c761a688ac8e37) (w 0x1fd238fc4ad0b35 0x1652391c4d90726 0xc3c2c348978a2a 0xd744e348ad89ee)) (q (w 0x12a44f748b98a4a 0x236e254859a917b 0x14d2477c3470a39 0x240e1fb89170c92) (w 0x12324b1c55d0b25 0x12a44bdc5930aa6 0x125406187171362 0x41c0bc4085810a))) (q (q (w 0x41e07382c48187 0x1c5e20b835b08a9 0x16024d8c5690b09 0x38c49a49c78f82) (w 0x27c6120859093d7 0x27961fb89e5122d 0x1cc24ffc10d02fd 0xf542494a078342)) (q (w 0x1cfa1eac41908be 0x193425b4a0985da 0x28360cf87309417 0x1f341254a0f8d8e) (w 0x220620188809423 0x284e12e82610395 0x96250ac73503b1 0x3944434a1780fe)))) (q (q (q (w 0x286624a84b4910f 0xf324dfc9bf0985 0x19ac155487990f2 0x1b8c0c787308557) (w 0x286e181832e8cd7 0x19fa50ec2850661 0x134a33fc26509ca 0xcca327c5770c9e)) (q (w 0x190c25a4a1f836a 0xc0c1848a149443 0x28961ae834a9447 0x67c3614a279062) (w 0x28ae42c848c9453 0xa92516c1db0499 0x143c2994a2f856e 0x138c0ed88b49463))) (q (q (w 0x2a519c4d909c2 0x92a51ac0cb0046 0x17d41264a378b62 0x11641c48a2a8beb) (w 0x4240bf4a3988be 0x210642083289477 0x27a251ec0cb0015 0x28fe249848f0862)) (q (w 0xd745154a41870e 0x291608481789487 0x291e20b82b70aad 0x7e2420c2db1081) (w 0x7e626c84e1042e 0x137a44cc5251131 0x1fbc1614a498726 0xf8c52083de9497)))))) (q (q (q (q (q (w 0x293625081649483 0x7e21b0c3610695 0x77c4584a4f86ce 0x1c843ca41df83c6) (w 0x16420f1c4c5098e 0x1e561528721856e 0x9224c3c265130d 0xa1c19647cd8f9a)) (q (w 0xe4c1c5845c94a3 0x182c41c82c094a7 0x9401384e094ab 0x29664da848e94af) (w 0x1374529834b10b2 0x296e0138025097a 0x5fa52eca370c99 0x12842474a5f819a))) (q (q (w 0x298e1eb859a94c3 0x124c20e8431091d 0x14004811894cb 0xb3c0858a3c94cf) (w 0x29ae0f0878a94d3 0x238e290835f11c5 0x29b61a584151455 0xd1424e892b1455)) (q (w 0x14941ae8a489257 0x29261c5837286bb 0x150a537c38906e5 0x29ce2908a7189f6) (w 0x29d603480750d0d 0x29d437480650d25 0x29de1a983ce94eb 0x1cc2354c3eb0d51)))) (q (q (q (w 0x21e425c4a6b94d6 0x29e6079888c90f3 0x1a3a53dc0f3088d 0x29f63a386e50326) (w 0x160a53fc0e30fa5 0x3cc49a4a818432 0x2a161f583cc9507 0x1b92543c1a10d85)) (q (w 0x762544c74300ea 0x12542ca4a8b8f3e 0x762547c50f151b 0x1232548c27904e6) (w 0x1bc40ec4a938b32 0x164421e856a952b 0x1d2c0ec4a978b2a 0x2a6e046800a9533))) (q (q (w 0x2a6a54ec0f702fd 0x19cc2ba4a9b810e 0x2a7e06784928ce7 0x1d12550c9b306dd) (w 0x263a551c74d06a6 0xd342704aa58362 0x23ae475856a954f 0x1472554c81d047a)) (q (w 0x164411683c10a46 0x8b2555c81d0b26 0x165411e851d0a46 0x2ab65558347087a) (w 0x1dca557c4bd09b9 0x1412558c3ed07ee 0x149c2cd450594a6 0x2ad61fb87e29567))))) (q (q (q (q (w 0x1a041e64ab7834a 0x29162578a449573 0x43455dc08d02fd 0x229c51d4abd895e) (w 0x12bc55e800b0832 0x1f400548a78456 0xacc1524a3b80ee 0x2afe029817a957b)) (q (w 0x5ea560c51f0975 0x15742c84a35946a 0x2b161a9872c9587 0x147251acabf1469) (w 0x2b1e2c985910782 0x23444524ac98576 0xcca468c0090956 0x2b241974acb8616))) (q (q (w 0x11c40d289e4959b 0x11644ad8112959f 0x295c0fa82588227 0x2b4e0f48a1695a3) (w 0x89c115800b152a 0x8c014825895ab 0xb3c51e859915af 0x27a621e89e895b3)) (q (w 0x4e1c180130065 0x14c256dc3eb096d 0x239c2994add89ca 0x12e4323889515bf) (w 0xe0c00a803295c3 0xfb405184b9079e 0x23a628f88e895c7 0x27a62c889e90b29)))) (q (q (q (w 0x2b96277851f0a89 0xd4c37c87b70dd5 0x190c34083cf0b16 0x1bd43798a75096e) (w 0x1664291851f0dc2 0x1b0c0cf86e9134a 0x12da573c6ed0d0e 0x1b8453a8ae994ba)) (q (w 0x67c573825b04ee 0x165424a84a10d86 0xe1c1c783e50a2e 0x101434383fd0dda) (w 0x2b9e378851713d2 0x160a575c5690b21 0x13ec42c4aed8566 0x273c2b486f115da))) (q (q (w 0x2bc62c586f895df 0x2bc229fc53f138d 0x2bd637a8af38aba 0x17fc0834af79242) (w 0x1bcc32686eb03c2 0x147c25a84750dc2 0x15240d385150a46 0x1b9435386e30a96)) (q (w 0xc2c18782ff0432 0x1bb424a84fd05a2 0x41e37887c108c2 0x1bd40838af30b05) (w 0x1bd2083c4fd15ee 0xc2c1964af38b16 0x2bce57986f895ef 0x2a540838af50b25))))))) (q (q (q (q (q (q (w 0x15a42c0410795de 0x2bd642c859295df 0x1f4257cc4050695 0xe4c2834afb84b6) (w 0x136a2bfc57f0442 0x20ac1264afd89ee 0x2b9e573854695ff 0xf6e1ed859907b9)) (q (w 0x1aaa1eec5210a91 0x141a580c73f08d6 0xbec2c34b038722 0x119c23586b4960b) (w 0x1b042348792960f 0x11c43594b07960e 0x11c43534b098ef2 0x2c1c58487869617))) (q (q (w 0x1ac423487669613 0x11541c58370961b 0x1e3423486ba86e3 0x1afc234879088ab) (w 0x2c460298258961f 0x2c4e14682871529 0x2c5618583051529 0x2c5e10e821704b1)) (q (w 0x2c224f1c18313c5 0x28f258cc4610b0e 0x6a43764b1b8456 0x2b7a407c80f0d0e) (w 0xfac3964adf892a 0xa2c50a4b1d8e76 0x35c0a34b1f850a 0x2c8e03a872c9643)))) (q (q (q (w 0x2c82592c4a10d8d 0x2a593c9c9060e 0x120a594c0f701f6 0x1eda595c343068e) (w 0x12bc40947b7894e 0x288e17c8a229027 0x2982407c80f14f9 0x6e450d4a7d8956)) (q (w 0x4e10280129437 0x220a102c5631305 0x12b42af48838a3e 0x260e2558a5e8abf) (w 0x2a9252fc3fd14e5 0x12b438b4a7381f6 0x275623489d48e2f 0x24aa527c525149d))) (q (q (w 0x74c56643498692 0x2a960eb8b269257 0xf5231fc49d0c7d 0x12a452043d58952) (w 0x77e0e381de9483 0x46a52dc02314b5 0x157a08bc117000e 0x129c52d411b8a42)) (q (w 0x296e11e851c8abf 0xd4c1f68069079d 0x2c9e44d832c959b 0xcc24ccc0231331) (w 0xefc2034b2d84fe 0x1b32597c5490a8a 0x134a598c68507da 0x76c12c4b3386a6))))) (q (q (q (q (w 0x2cde255859a966b 0x2ce626384c90a89 0x160a59dc023059d 0x15c2cf4b3d8aba) (w 0x136c4d985068b3f 0x2cfe07e81788a0f 0x13b25a0c1af065d 0xfbc3b444ed8cb6)) (q (w 0x2442fb465b8d2e 0x13943da4b438a52 0x1e840ec4b458f4e 0x2a8655084e0968f) (w 0x182573c51715cd 0x113c2414b49878a 0x238614688e09697 0x16525a6c55912b9))) (q (q (w 0x23ac4ae4b4f8a2e 0x200c05148eb8a2e 0x2d4626281d89007 0x1dd25a9c29703b1) (w 0x181a5aac6a107de 0x9e419645e18bc2 0x1cba5abc30b0c0f 0x12a42494b599602)) (q (w 0x2d7620b895a96b7 0x2d7e0a581490b4d 0x2d4a5b0c6390895 0x2b225b1c2850516) (w 0xe244804ac983a6 0x15aa480c45908be 0x23be5638a9711de 0x2cea5b2c3f70fc9)))) (q (q (q (w 0xe3c2c34b3b804a 0x90454b4b678722 0x99c3434b6991de 0x4c4227811496d7) (w 0x8741088b05059e 0x2db6410832f16a6 0x1ba25b7c3e5079d 0x39c45a4b7186a6)) (q (w 0xdba45ac2e308d6 0x7621b7c4a70952 0x166456846b78d6e 0xe0c23187f295a3) (w 0x12dc1d982330416 0x28c19383290fce 0x170c30586430142 0x762119c5d90baa))) (q (q (w 0x79c16743b38f32 0x1db40ec4b7385fa 0x1dbc0f0872c96eb 0x2de64f4854696ef) (w 0x2dee2c584b50f21 0xcb42c885410b05 0x2a2c2c583b28a83 0x15042ae8b7d8ad2)) (q (w 0x1506196828712be 0xc2c28b84c903b1 0x7624afc541060a 0x15041858305106a) (w 0x33c452483592be 0x14841148abd16ff 0x16442bd85450b32 0x2b0c143854105f6)))))) (q (q (q (q (q (w 0x1dd22a0c95f106a 0x38c359457b80d2 0x66c341483581e6 0x394397495f833e) (w 0x1a5a41ac8350d56 0x7625c0c18b031e 0x7844464b838f12 0x92c41583cc970b)) (q (w 0x1cfc0f087a89057 0x2e2620083dc970f 0x28e625384171471 0x2e2e1c583930f6d) (w 0x2e361c3838f0f6d 0x32c00583a906e1 0x19745ae87b709ae 0x23ec5c5834b076e))) (q (q (w 0x129c246892f1472 0x1d43f644d7882e 0x1d41e8465d95b6 0xb125c8c353171f) (w 0x6d41984b9381e6 0x27f419182c4972b 0x16c440085ff049a 0x3cc03a8b910c5e)) (q (w 0x8c0bc432383c2 0x2e5e03a888c9723 0x2e6613180650fa5 0x129c37680f30ef1) (w 0x12842c94b9b8956 0x132c2638580973b 0x23d43de8750973f 0x23d610c82928f7b)))) (q (q (q (w 0x2d4058821b0525 0xc1c1878b748527 0xb6c46989869743 0x90c12080b491a7) (w 0x261e0f482588487 0x5e25d1c0650dd5 0x27ec3364a35946a 0x9d413d885e8cdb)) (q (w 0x2546237895093f7 0x141a0f2c01b03c9 0x1dfa5d2c4db162e 0x20444c44cf899e) (w 0x2ea6041817a974f 0x2a825d5c07f0015 0x7842754aa194ae 0x2094160857312a2))) (q (q (w 0x183430888390faa 0xea41ef4bad8c16 0x13bc2c14baf80f6 0x2bf60f58afc89df) (w 0x2ec613e827710bd 0x9625d9c30910bd 0x148c2cd4bb580c6 0x2ee60dc8330976f)) (q (w 0x286c13c827310bd 0x3bc2ce4bb99772 0x14cc54784b69777 0x184444a8825151f) (w 0xf044e44bbd8c1e 0x15742c28ac30b26 0x2f061fb8778977f 0x187a5e1c4b30a91))))) (q (q (q (q (w 0x269442c4bc588da 0x17962f285a2978f 0x145427e89c90b0d 0x127c4e44bc9861e) (w 0x2f3606a81629797 0x26925e7c1a10ef1 0x2f4627d889313e6 0x2de25e9c2bb0b25)) (q (w 0x12a43b34b79934a 0x2f5e15f816e97ab 0xb025ecc2911711 0x2eea0eec2e103ba) (w 0xc141974bbb81d2 0x2f7612d824a97b7 0x5fa5efc5670965 0x19a42614be18956))) (q (q (w 0x2f965ca869497c7 0x16925f3c25b0499 0x1baa5f4c07100d6 0x202c1254beb906a) (w 0x178c31e847297db 0x152428c89c488e7 0x100c57c45198a8e 0xb3a4e2c5190c7b)) (q (w 0x37c3f08a2d945a 0x2be619387c70c16 0x2fbe147828910bd 0x2b625f8c2bb0b21) (w 0x26944f44ad99622 0x2cf41c9850297e7 0x1014474450390ce 0x2fd606f814291d3)))) (q (q (q (w 0x15cc2bb84270985 0x13c42028548884f 0x2fde2b48ac689e3 0x2b725fcc8df0b1d) (w 0xc9230dc4e50c36 0x12a43bb4bfb85ba 0x231e13188c697fb 0x28b25ffc7ed0971)) (q (w 0x16c4400816f01be 0x30060f98ad8945b 0x12dc23383ed0eed 0x1e40054c03896a) (w 0x12d40ac8324980b 0x16bc412860b12ce 0x1cb2603c5fd1072 0x17440a64c098952))) (q (q (w 0x1d45fe40038006 0x202c12745d193fa 0xfa443d480b82de 0x1eba43dc34f12a2) (w 0x24412c4bfd8b16 0x285427e873a9817 0x5342e98630981b 0x30220a6c0c5081e)) (q (w 0x112a207c68d07da 0x2122e9c3350672 0x18c0ed824704b2 0x1184510424784b6) (w 0x9b419446318baa 0x259a604c2d91443 0xc72427c0f3109e 0x1943e3431d8bc2))))))))) (q (q (q (q (q (q (q (q (w 0x303e01e80b28bc3 0x1ce43d580f30cb9 0x8e404289c50ee2 0xd4c4604c11844e) (w 0x305601d81429827 0x258260bc2d30b45 0x12d43ef864d048e 0x306615b858508c2)) (q (w 0x24462ec83211221 0x306e03680730005 0x27f260ec5010b0d 0x3cc03a89351222) (w 0x161431889fc9223 0x18c607982b71832 0xd3c23283e910b9 0x307e01389149833))) (q (q (w 0x1a8a2f0c2630bc1 0x308660184b508ce 0x1b7636e8b310e35 0x2ac434983eb0d3d) (w 0x2cc611c832c9563 0x12d41fb84670f65 0x13dc5c14c23896e 0x309e27b84de984b)) (q (w 0x300a614c24713f9 0x39c46a4c038952 0xe4c2414c2b85b6 0x30b62c28583086e) (w 0x1b8a617c05f0695 0xc8c39d4b239646 0xc8e3b987510f4a 0x1aaa618c0751505)))) (q (q (q (w 0x1ab2504c8b71412 0x1a9a47bc8b711ee 0x30ce221883501ce 0x39461ac07502dd) (w 0x9ec0f38258986f 0x79c4b682589873 0x15a4183858492db 0x30f6004822c9877)) (q (w 0x258c2ca82a5047a 0x222c0658142987f 0x24844338567054a 0x310661d803b061e) (w 0x187a621cc3b03b2 0x2e7c6214c4596be 0x15d446c84b49887 0x18443ea882511b3))) (q (q (w 0xc6c0e54c478c1a 0xc9c17582e71893 0x762625c2651012 0x2272626c289051e) (w 0x98c3098a2d05a2 0x20046148328989f 0x19ca614c5990c26 0x16442ca8559092a)) (q (w 0x12844e78c3e98a3 0x21644b14c3f8386 0x2efe2648bbe98a7 0x2efa62ac84913f9) (w 0x6dc11e8c43027a 0x15a461e82a4977f 0x124262bc23d158e 0x27246214c59819e))))) (q (q (q (q (w 0x2efc62b85150a2e 0x2e4a62dc4c9036e 0x193439e85ff1852 0xf9416884b70b16) (w 0x272401e80b30286 0x216411c823b1822 0x164424a849f087a 0x30462cc81d50b2a)) (q (w 0x30a63b8858b0ee9 0x96c1918ae107d6 0x12f40fc81ff044a 0x150c00380850b32) (w 0x12442bc839b0ff2 0x22440ec88590b1e 0x11f409d813d122a 0x3044621846108fe))) (q (q (w 0x32406580cf012e 0x2b0c15280070012 0x6dc0c08c5b15d6 0x12a42cc8443187e) (w 0x1eac2c587b08277 0x13f41478544827b 0x13dc54c43238b32 0x11f614e8b3d047a)) (q (w 0x1fe63a9858b0e9d 0xb440f0874d08fa 0x16ac0798a83058e 0x60439489fd0bae) (w 0x2b0c3fc447d9512 0x12a4042813b08fa 0x2cf411e8c248277 0x162c3c6447d853a)))) (q (q (q (w 0x11f623e8c118f22 0x1e2c23e8ac31821 0x2a0c16382d103c2 0x27f42eb85ab1736) (w 0x6043b480750e62 0x4ee25480850276 0x2efc11e810718ad 0x9941f58ae088fb)) (q (w 0x11f45618af295c3 0x2ba209dcc3f0276 0x4ea23ec595092a 0x2fcc28c413b8956) (w 0x8f44ae82390ace 0x2f2419145198b32 0x273c5e58c3a8647 0x1a8c16e868c977f))) (q (q (w 0x2fce41388c69797 0x182411e89b70921 0x309625085930b2a 0xb742338c070585) (w 0x1cb43bb86cd01e6 0x174437d4c078dd2 0x19d42ec45d18e7e 0x174413283eb0ceb)) (q (w 0x2ef44044c438f66 0x1bda62dc26507d6 0x317616e8c5b1862 0xfac2b7c5ed0add) (w 0x1b8c39d807504ca 0x12ac6218c5d98ba 0x13cc1124c438a1e 0x76c5c3803b051e)))))) (q (q (q (q (q (w 0xb0c1638b4705a2 0x162c3da873f053a 0x174407985d70b56 0x21439f86fb0f5e) (w 0x12425a3c5170956 0x2ca62fc5930c12 0xf4202864d15f6 0x317c24a8859096a)) (q (w 0x8b402b804f00a6 0x2f72630c46705ba 0x101432680b30b62 0x125442c84b5007a) (w 0x15c027805318be 0x31843718075045a 0x2f7623384ab010a 0x2d1a630c58b0e79))) (q (q (w 0x301c621851717ba 0x309425580850992 0x3cc546865c968f 0x317439f86fb0f66) (w 0x2e1a546c4ab180e 0x165442c82c711d2 0x175c2d5873f0f42 0x1cfc37d85d101e6)) (q (w 0xb7462845d18956 0x22242b847a188ce 0x19142d887d50496 0x12542ac84b50c9a) (w 0x22262cc85950b22 0x119c3d086e300ea 0x2d1c5468c070ba2 0x309425580850302)))) (q (q (q (w 0xaac0e484ea91d3 0x1964106854f0986 0xf9c1a085e30cd2 0x12d4210835307d6) (w 0x190c53d84490972 0x175c2ea87d50c6a 0x3cc4fe887b08ce 0x1d0c54487550e52)) (q (w 0x23a43a487410dca 0x72625580850302 0x1da439885db1861 0x30940e181c90dda) (w 0x12a40c0813b0956 0x15c4d3413b810a 0x165446f84910393 0x836250859312c6))) (q (q (w 0x130e191851916a5 0x12422a7c26512c9 0x1474563849f11be 0x7640f6800b00ae) (w 0xa7c44882a1052e 0x130c221823d0602 0x19a618088910987 0x2d4c08082291479)) (q (w 0x161c01e85010286 0xc0444889c90696 0x164424f843d01ba 0x110c14f820d0b2a) (w 0x19a6334843d95d6 0x70a474c2a11821 0x4ec14f820d0cd2 0x1a3a334c4a90886))))) (q (q (q (q (w 0x15124d3c74300d2 0x12ac3344c319792 0x310e1508aa88cd3 0x2ca628c83703b2) (w 0x13c0298859080a 0x8b402b8c5f051e 0x314411e803b11de 0x20dc1508297152e)) (q (w 0x318e2c5879898bb 0x1e8a5fecbfd0f69 0x70a632c7a70b16 0x12ac3348c2518ba) (w 0xbcc628413b8276 0x192456d42f385fa 0x110444546498a9e 0x151c1de84068883))) (q (q (w 0x209c4044669934a 0x2f5c126482795b6 0x184c2d88801113a 0xdec2394bd784c6) (w 0x11ce2558c3e86f7 0x282e1f68bd71415 0x11cc2558c250385 0x2f2428b8b8288e7)) (q (w 0x129c3bc4c3f8f12 0xc8c28c885e98cf 0x922634c77d177e 0x193415f8c6b8b62) (w 0xafe1f584b70cba 0x16540b6850f0ce9 0xc9c15f849502b2 0xfac03a8c5b177a)))) (q (q (q (w 0x31a43c182bf84ca 0x1d9c39786eb0d9e 0x60425386758e8a 0x316e63381b1036e) (w 0x145c1448bc7169d 0x28441944bc78b32 0x2eec021822c9423 0x1d4633c9350b46)) (q (w 0xf9c5e24c69810a 0x12dc25a8b5f178b 0x1754412816d12a2 0xc64192860b0c22) (w 0x1cbc49a80ef18d2 0x9743bd87590e0a 0x80404280751422 0x16645bc4c6d90be))) (q (q (w 0x196423785e298df 0x15641928bad107a 0x125c63485930632 0x80463684950932) (w 0xafc3c18bc710be 0x1dec3ac87050e5e 0x1d4508825d0efa 0xa9c633483d810a)) (q (w 0x284412e883d04c2 0x1d6415f8783178e 0x1cbc382877d0ef6 0x187a15fc08500ea) (w 0x12d241ec499092e 0x1b3a5d6c4b7178a 0x1e1c42b86eb057e 0xafe3bc87450ece))))))) (q (q (q (q (q (q (w 0x17e612785f91029 0x6c462d84a7057d 0x6040428473036e 0x12da239c13b0952) (w 0x162c3c24bc5892a 0x1e0262dc7810542 0x31a63c28c678b16 0x16a432189511079)) (q (w 0x28440b682eb0baa 0x1d418c831b02b2 0x6c2d3883c98db 0x9344a880c10296) (w 0x17543f0882502da 0xc9c3e3860b0c22 0x2542636c07518da 0x5b430a85d50c86))) (q (q (w 0x1d418c81591426 0x11ca0acc4970932 0x4ee253813b18b6 0x1bb2239c0f30bc1) (w 0x2bfc53b49518956 0x2b9c0834a1383c2 0x166412d82650dee 0x31c625586e295ff)) (q (w 0x255623382dd12a9 0x1f9c25a83e91079 0x31ce2d788250cde 0xc6418d82030c05) (w 0x18441938329049a 0x1a643f942038be6 0x1fb425a46038d12 0x16a4167883d01be)))) (q (q (q (w 0xc6c16882eb03b6 0xc9c194824d0632 0xd4c3408b6e8fdb 0x138c27586430a92) (w 0x177c2bb84b50cb2 0x166418c832102b2 0x1d4639867910f6 0x974132825b08ce)) (q (w 0x12ac374415984c2 0x16e62dc85be8643 0x194131819515f1 0x177e5f689fc8b7f) (w 0x5a453a81950e5a 0x83243dc69304c6 0x1d9c43d8c25053e 0x12d243dc0850952))) (q (q (w 0xfd441e861508c6 0x8cc2d481cb07e6 0x193418c831b05b2 0x3cc5eb85e11732) (w 0x1b3439689fd04c6 0x1c0c3b58a750d26 0x6540b487670eae 0x8ce43d80850952)) (q (w 0x16dc1fa820b0065 0x3c42d080a1013e 0x28440a481550296 0x17142d7816d02de) (w 0x1fb204fc2030b7e 0x17642ea85f10c16 0x1f9c1fa883d0cde 0x27a105cc0308ce))))) (q (q (q (q (w 0xaf408f856d0602 0x1dac38187570ece 0x27e0ca808504c6 0x193404f820b0eed) (w 0x1a4c3668263189e 0x1d5c381876b14ea 0x21ec11984a90ece 0x27e0ca808502d2)) (q (w 0x20dc105c23d03b1 0xfce41f8b928467 0xfd64e782330b29 0x27241fd805f0161) (w 0x16a611e854687f7 0xca22dfc31b0b45 0x8322f0c19507e6 0xa4a106c4a1179a))) (q (q (w 0x146c1e28515077e 0x219c23f89c912f2 0x27c031876d1852 0x30a2149c4a90276) (w 0xa4c5d0823d1586 0xc8c5ba42938952 0xc8e3b68bbf178e 0xc8c3b982650495)) (q (w 0xa4c4fe85d90be2 0x12a43968767032a 0x301a04fc085013e 0x12a43b3809f184a) (w 0x59204fc19502d2 0x10ec445429380ba 0x30a2191c145027e 0x27e254809f0542)))) (q (q (q (w 0xdee1e7837b0fcd 0x65439f84730d45 0x11ce16e8a82878b 0x89427b84fd0f49) (w 0x99412781db03c2 0x17642f8824b04b6 0x83227bc19513fa 0x27c09d8c25078e)) (q (w 0x1a244bb800a8c2b 0x2b8c06080f10d22 0x16bc2dd816d02de 0x17cc30086050b8a) (w 0x18bc32682a905de 0x28b450888b30496 0xbbe15e8075032a 0x103c050815d096d))) (q (q (w 0x171441286c70d1a 0x92c45985f31222 0x7620aec075032a 0x2f4431884070b52) (w 0x24441fa8495093e 0x96c13188f30d1a 0xf1c0ca859902ba 0x2cba203c891010a)) (q (w 0x13f427b8587072a 0x96c13188f30d1a 0xf1c203815d0b32 0x1a32203c08500ea) (w 0x65450882631506 0x21403a840705a2 0x126424b837a880f 0x2f5c505862f0c9a)))))) (q (q (q (q (q (w 0x1a5439786cf07da 0x47c20387590ef6 0x27c0428075032a 0x4f21bdc56d0c2a) (w 0x76411e8ac3138a 0x125424e86310b32 0x1f1c12d826507ea 0x6542cc80f31222)) (q (w 0x1ce209ec89100ea 0x285411e8ac318c2 0x224409e8bbf07eb 0x76c6068224827b) (w 0x80c127825b04ca 0x31042308c730be6 0x1ccc37f872b0d8e 0x73c0e6803b09ee))) (q (q (w 0x15b403a8195023e 0x185404f8085027a 0x2a0c1fa413d86f6 0xb44183830f00ea) (w 0x27c0428195027a 0x6540b4837b0cea 0x1854042809f078e 0x6545fd83c4827b)) (q (w 0x2a343d085d08407 0xf1c0ca8085168e 0x1a640ac86a286f7 0x1b7413188f30d12) (w 0x190c2e9824b0406 0x175431a85f10c16 0x3cc4fe85d70bb2 0x21403a83c7032a)))) (q (q (q (w 0x1a34131815c82b3 0x2a320acc08502b2 0x216c39f8b471112 0x1d40ca815906f6) (w 0x185404f83c7010a 0x31b45054159827a 0x1b3c15f869504c6 0x1dec382872f0f0e)) (q (w 0x5a409e81590eb2 0x27c03a83c7032a 0xc8a09ec615010a 0x56608082cf0042) (w 0x30c20aec2290015 0xbbc12d88f309fa 0x21408f85990402 0xc04448829f0ada))) (q (q (w 0xafe14f815c8407 0x224415f820316a5 0xc040ac809f0602 0x56609d8615027a) (w 0x22441e384c30879 0x4f404f81590602 0x19342ee813e82b3 0x2164610888b007e)) (q (w 0x15c62f8495093a 0xf1c6288837045a 0x21414b8c4300ea 0x162c34e4203832a) (w 0x317410142bf8d42 0x27c09d815905e6 0x4f462d813d0c2a 0x4f627e8586813f))))) (q (q (q (q (w 0x58a0acc4a513b5 0x854167420381ae 0xbce623832885df 0x275a191c05b015d) (w 0x209450c437b85fa 0xfd62cc8880878b 0x31ba04fc4a7013d 0x96c132878f187e)) (q (w 0x101e3c48bbf0496 0x21420384730f25 0x1cc44fe85d90be2 0x23a40428075013e) (w 0x1de42548769013e 0x8346124407813e 0x61c36884a90276 0x2c204fc09f080e))) (q (q (w 0x84c26d420d80b6 0x27a203c5990442 0x12a4190409f894e 0x103e2cc8aa08643) (w 0x8f45638bc903b1 0x20dc5df855d1586 0x1b0c0d082f2887b 0x1bec612846705ba)) (q (w 0x1bd421e8af085e7 0x12ac63886eb05e6 0x6a434242f3813e 0x119c3bf443d8342) (w 0x12663908a9688e7 0x12ac37a82a115e1 0x129c179809f0987 0x2f746128a8685e7)))) (q (q (q (w 0x2bfc57386fb0642 0x1bdc378825b0b32 0x1bac131868704ca 0x4f6187813c89ef) (w 0x27c04284f705e5 0x13de0f08b3285e7 0x16a616e84670aed 0x27c26184ab05e5)) (q (w 0xfb450942f3894e 0x582261c68714ea 0xb743bb45bb8f82 0x125457045d18e5a) (w 0x1345a445dd904e 0x18062a380b9016e 0x1652302c2d1104d 0x68436646158942))) (q (q (w 0x1e6c3b087f28c63 0x8540fe466f8e16 0xbcc04f895083fb 0x85627e8b3c813f) (w 0x17f2177c2ef0289 0x155c163840b16c2 0x62462a42f38aba 0x309423386c90892)) (q (w 0x3cc55182f30eaa 0x12a43a287431512 0x12ec2c58753094e 0x1d340f086e50e9e) (w 0x129c3a242f38e26 0x12ac17987468ceb 0x1a3a179c09f0e52 0xf941f685470512)))))))) (q (q (q (q (q (q (q (w 0x121c4dc46898b32 0x1d4c36ec55d0aae 0x2a62390c09f0b16 0x2efc2778519061e) (w 0x8f456344ef8e96 0x13bc25e855d0bd6 0xbcc39084bd0aba 0x2da277c09f0e9e)) (q (w 0x295c01081db17ce 0x1a3c2cc81f909c2 0x12e41a683e507da 0x18d42f886430892) (w 0x27f42eb85d90baa 0x1d0c61286c90312 0x1b9407987131512 0x129c3a284670e52))) (q (q (w 0x13aa28cc7470eaa 0x178c155865903ba 0x12d41f583e7092e 0x1f542d586430972) (w 0x30644fe85d70baa 0x153461286c90312 0x3cc2338519097a 0x13bc3aa84a70e8a)) (q (w 0x1d1c3a087490276 0xbcc26686e50e52 0x1c4c2558a890e86 0x1254248413b813e) (w 0x12a409d42ab8736 0xbce0ed8aa68277 0x4ec2c582a10ea5 0x1b2204fc09f0e9e)))) (q (q (q (w 0x145c344413b8312 0x76224bc3eb0ea2 0x315c23e44eb8472 0x6f453a8ab1010a) (w 0xcb4197825b0302 0x21404f85410956 0x1bac26186f288fb 0x297425a44c398e2)) (q (w 0xa340ec44ef892a 0xadc28cc83711de 0x13bc2ca85930482 0x29d46348bfd08ce) (w 0xcbc12d8181037a 0x11f425384ab065a 0x11f66088085013e 0xc241818233152d))) (q (q (w 0x8ce04f847d061a 0x11f63d585410f5d 0x13be10e821109b5 0x17ae0c481930d09) (w 0x218232cc1d3158d 0x1a2619783310472 0xa74390c28d0fad 0x145c3348b4e8f13)) (q (w 0x16643c4832d10c2 0x7842394669906e 0x50c06f8b97170e 0x297425c846110b6) (w 0x1d9a239ca750986 0x1cb41908b7714f2 0x110410d84a708e6 0x6e40c08ac7052a))))) (q (q (q (q (w 0x2ac404281b314ea 0x19a4196850304b6 0x27c1198689037a 0x13ba220c09f1662) (w 0x166456382950aa2 0x19a419684411662 0x27c1198689037a 0xf3c23384ce8883)) (q (w 0x2e1c5bb85730fca 0x16c434087d5049e 0x12dc32686430c8a 0x1bda239c4a7092a) (w 0x8f42ca44c396d6 0x29d440e855908e6 0x21a412744739562 0x8f42ca8495096e))) (q (q (w 0x20742a8850703b6 0xc34184886108e6 0x19a4558844105a2 0x6040de81b314ea) (w 0x8cc04285990d12 0x6f41984441813e 0x20dc3c4866908e7 0x13be344809e899f)) (q (w 0x2e6c334cbed02dd 0x8cc267878f0f72 0x110437681810e62 0x13bc0de81b314ea) (w 0x26ba119c085013e 0x297425c4441820a 0x73c0e98294899f 0x1a265e2859489df)))) (q (q (q (w 0x17ae2f58a290d0d 0x1c823c4c211059d 0x1e861968837052e 0x1f5e04f823305f2) (w 0x40451e822916d9 0xa7c19781b3106e 0xa845b447ed85f2 0x1fb617c832d0fda)) (q (w 0xb3c1088b3116a5 0xcbc0de84ef0fda 0x8cc17c832d106e 0x1b4204fc7d7013e) (w 0x12a404f4185830a 0x8ce2b28ac6813f 0x30b42c947d783a6 0x6540c786ac8fdb))) (q (q (w 0x6540d386a68fe7 0x1a0c14286b6907f 0x1a92434c193031e 0x1b0a43dc18f0312) (w 0x21ee43d86a70336 0xcb2440c83703b1 0x22040eb888996c6 0xcb40df82850516)) (q (w 0x75e122809f065e 0x3142459c3530f49 0x75c17882fb05ee 0x24461228c2483af) (w 0x230a4a8c1bb1439 0x5644a88517050e 0xbec48841598b32 0x2cc40ec48c383ae)))))) (q (q (q (q (q (w 0x2ac43444911906e 0xa520acc1590482 0x19340ac82450f42 0x566196832f0376) (w 0x161c2ca8a310f9d 0x12e425b8461092a 0x564146821d1562 0x29d4516864d0cce)) (q (w 0xcbc19681bb04b6 0x75c122809f1186 0xbc417b886882b3 0x5640c0832f0662) (w 0x240a0acc245013e 0x1bec379847109ca 0x113c229858709be 0x2792227c2cf0b32))) (q (q (w 0x113c58c84a111ce 0x1bdc4888211043a 0x96c04f86a71626 0xcbc0dd8687065a) (w 0x1bec23884ce889f 0xfb422784ef0a82 0x6ec12d8a750d0e 0x75c461832f065a)) (q (w 0x1ba4122809f0d4e 0xa1454a41d782b2 0xcc434382f105ee 0x75c0c081a5065e) (w 0x91404f81590d4e 0x20042e389ca82b3 0x113e61b867483af 0x1a2632684539002)))) (q (q (q (w 0x12dc24a89630ff1 0x2a6418b84970d12 0x91404f87f30d5a 0xf941f588f0862f) (w 0x1a2425c47a18b32 0x8843aa84710f42 0x1fcc35682ff0432 0x2e723e7c245013e)) (q (w 0x1d0c3e783170576 0xc5e25481590dca 0x164c3aa855d0ff1 0x12dc25c849508e2) (w 0x1d0c24bc4970d12 0x56437287f30d5a 0x1a26122809f0952 0x1f3e25a849511ad))) (q (q (w 0x118423889b10ea9 0x113c2ea86430f9e 0x1b943f986ad0e86 0x91404f84a902b2) (w 0x107c24d4317862e 0x1e841fa84ff0696 0xfa43a8868f051e 0x12d41f383eb07da)) (q (w 0x1d043a587430972 0x27c37287f30e92 0xfa6234867487cf 0x2a64229864d07ce) (w 0x1d0c0a78689062e 0x56437287f30d5a 0xc5e122809f0952 0x1ab21f3c3e90971))))) (q (q (q (q (w 0x91404f87f3092e 0x175432187ce87d3 0x27c35687f3089e 0x5643728743048a) (w 0xbd44d843f58952 0xfd423084710eaa 0x27c25481590d5a 0x88c30042f5848a)) (q (w 0x1d44347828f0f42 0x16641f283eb07da 0x190c17a8a9907ce 0x7041f4844f0baa) (w 0x1d0c35687f3062e 0x27c25481590dca 0xa145ca4159848a 0xbd641b8b528447))) (q (q (w 0xcbc19681710f11 0x69434a417185ee 0x69434243178d66 0x5621f3c95f0d4a) (w 0x69435341598956 0x63c34143e98326 0x1b4a1f4c3e90d0e 0xfd60ec86b70336)) (q (w 0x57c0b2843f01b5 0x6ec142832a883f 0x114e1a98886889f 0x125e1208615037d) (w 0x1806197832d050a 0x12ea33ac1d311d5 0x1d422946858a4a 0x150433a8b528d13)))) (q (q (q (w 0x2d8c14a46d3906e 0x20dc17d88210c02 0x20dc3008b528f13 0x23bc28d8a5a8f43) (w 0x1e8417887cf952e 0x91408f86d30f12 0xd242f447898542 0x6fc3d0c4a1091a)) (q (w 0xa84196832f0516 0x564221878905ee 0x8923c4c11f063e 0x1c8c22e48c389fa) (w 0x24c41b381e30aaa 0xfb435041e3899a 0xfac5ff43678eea 0x15fc26e472380ea))) (q (q (w 0x8a4005836d0dfa 0x2ae22bfc29f0592 0x27a237ec64307da 0x145c143854b102e) (w 0x1504282829903b2 0x1b4a14cc59b0a3e 0x2b1a282c2a111c2 0x91429546d393e2)) (q (w 0x117c1c4848491c3 0x125c5a9448588b2 0xb3c1088b52892f 0x762473c837065a) (w 0x222424b48eb85ee 0x280c41082fb106e 0x222641b84a2892f 0x2c1423c844d091a))))))) (q (q (q (q (q (q (w 0x125c145821d037e 0x239a23cc8211406 0xbec63484790c02 0xc7c0ac82970f9e) (w 0x1e2408f85050542 0xac228891488f3 0x141627288c8892f 0x240a300c4f518a5)) (q (w 0x141437d478984ce 0x7bc10e84da8f9f 0x206640c824a83df 0x1aea14ac2390529) (w 0x11e4464c6bf0b16 0x29445a948f18542 0xcb41228295106e 0x4c45828b68852b))) (q (q (w 0x7340e7832f11ce 0xa3447882a1043a 0x1ada14ac32d052a 0x6f4142828b052e) (w 0x11e4196832f052a 0xa842c586be852b 0x11e414a82f90d76 0x2c1409888e6852b)) (q (w 0x2a17cc2f9065e 0x11543c044798752 0x23c6085898e8d6f 0x240e35180690eed) (w 0x5fa2bdc57b0d41 0x129c5ae49118112 0x1ef612287bc922b 0x253a26bc4c709ad)))) (q (q (q (w 0xaf461949318a3e 0x13c628f84f0929f 0x30024afc59912d9 0x6b4489496d8b32) (w 0x25e6255891292ef 0x310a4d7c59915b1 0x21a43f949b183a6 0x223e59c888e90d3)) (q (w 0x2e62276c4bf09d9 0x62c0eb49c58322 0x75e0d7899a8317 0xf320f1c4ad03c5) (w 0xfb453b49cb87da 0x10c41a3865093af 0x14aa328c8a5083a 0xa7c2bf800b011e))) (q (q (w 0x43c2cd867d00a6 0xa5c28c457f9026 0x90411645198472 0xcb2120c297152e) (w 0x22ec53445198a32 0x84410e858311be 0x20dc59881d9053e 0x14642a084ef065a)) (q (w 0xc7c0ac8245065a 0x2a5a28cc295036a 0xbdc17882fb0416 0x902178c8370a32) (w 0xbc455f83311406 0xa5418f8159048a 0xbc62778b688483 0x902277c479091d))))) (q (q (q (q (w 0x8e411642418542 0x12f42bf832c8a33 0x9040da82a105e2 0x91418f8159052a) (w 0x20dc47588e685e3 0x73414c86748aff 0xbc441b82970afe 0x5641208295021e)) (q (w 0x2cc44734299863e 0x90414c82fb021e 0x43c0bc4299852a 0x15fe20b899885e3) (w 0xa54120829905e1 0x30440acc31f02b2 0x14d43138a768483 0x9061508240852b))) (q (q (w 0x29da14ccb710de5 0x25dc00542f18c56 0x19d61f78a768c4f 0x2a45dc5d30eb1) (w 0x61437648eb853e 0x1b420c2c5eb0d2e 0x99c34d45eb8306 0x90404249db8f4a)) (q (w 0x9e41398b528483 0xbd24f2c8370482 0x279419682f7044e 0x9e419942418482) (w 0x27960c9891685eb 0x7624f8c22b0015 0xbb433f4a03844e 0x1fcc41f86e49417)))) (q (q (q (w 0x28660d2868e9423 0x23aa514c1b110c9 0xbf460a4a2d8456 0x29a61148b529463) (w 0xa84005822911dd 0x165a53cc29f052e 0x14c0bf4a878a1e 0x165e52d85969513)) (q (w 0x2a361ad88310695 0x1102550cc630f3d 0x70a220c2fd007e 0xbbe17e82ef1462) (w 0x25ba17ec7cd064d 0x124c247840b092a 0x1a2e345853492df 0x244c50cca190d59))) (q (q (w 0x4fa518c181167e 0x1b92553c0d5036e 0x19b4213413b8276 0x15cc1928329055e) (w 0x6840ca86c2884f 0x1284246413b8276 0xbae1758a208cdb 0x2992325c64b0695)) (q (w 0x2ae602b8a218012 0xf942a54ad991d6 0xe241c6814295c3 0x2a8e551874295cf) (w 0x124c578c05711d5 0xbbe23b82ee95f3 0xafa578caf1091d 0x205c17781c1016a)))))) (q (q (q (q (q (w 0x92c06f825b04c6 0x204c5798075186a 0x1fe4550804f00a6 0x12d432688010b62) (w 0xbbe5508a69092a 0x118423884411191 0x73c61480dd05de 0x21645328a690236)) (q (w 0x90455088eb019e 0x1274250808514f2 0x2be45788489093e 0x46e1508a79176e) (w 0x1932177c4b307b1 0x2b9c1b9444195f6 0x6a40d386829027 0x28c407e8913102f))) (q (q (w 0x30c0bc800b0302 0xe9c4fa40fd8302 0x7621d3c47b08ee 0xa5c1d3837b0452) (w 0x1d2c082cad9020a 0x654378810486f7 0x2844407800b06f6 0x46c07e813b0302)) (q (w 0x2447540fd8482 0x1a3a07ec2a101fa 0x41621e86c9033e 0x46e2908401175d) (w 0xdee12c82191405 0x150a1d3c3b9091d 0x20ca21ec4c70992 0x2882264c80904ca)))) (q (q (q (w 0x253c5f5474b8752 0x253e086898e9227 0x1824c7ca6702fd 0xd843db49f5847e) (w 0x434047890886c3 0x51415c80dc9213 0x23dc3944a318282 0x9c011845c94cb)) (q (w 0x1ad45c086ec94f3 0x6543a74ae787d2 0x60c3724af18f1a 0x1a920c1c6c90d5a) (w 0xc145a04af9831a 0x1a437e84b695f7 0x68c34b46fd87da 0x26120d1c8170d6a))) (q (q (w 0x103240bc3ed105a 0x2e7c4864aff89fa 0x2be60c38af8921b 0x203217ac30905e9) (w 0x131c0164b1386c6 0x1bb2016c4c503a2 0x4ec3a386d1030e 0x2c66422816a898f)) (q (w 0x168a278c28309e1 0x4444254b2f85ce 0x68c50c87469097 0x18c631887429433) (w 0x1b0a565c28b1595 0x60c57c86a70332 0x2be60f088768307 0x2cce34d81e10d19))))) (q (q (q (q (w 0x204259cc29d1405 0x7d450b4b478456 0x16c02e822c942f 0x228625788a09693) (w 0x309a0d7c1af1469 0x13825aec52703d6 0x2d86293836d03ea 0x30d257ec52715f9)) (q (w 0x96c1244b6981c6 0x1e940f0873a96d7 0x2db6094815e8f4b 0x1f4a422c8451869) (w 0x18325b7c06704e2 0x38c42245cb8b96 0x250607f894096e3 0x2dc2318c6310ed1))) (q (q (w 0x1bd43d186bb03c2 0x2b1c3698b268f47 0x2dd610c8a8a96e3 0x2e663cf85151329) (w 0x1b8a5cec6390891 0x221a41ac8351226 0xd4c225491380ea 0x1cb454186e8973f)) (q (w 0x2a0c39b4ba18ece 0x1aaa5d7c77f0de6 0x29da5dfc6a71506 0xc140ec4bc580c6) (w 0x2e143bf4bc78616 0x1a525c2c6eb0e5e 0x21fc53b4ba39746 0x1dd43d38b5500ce)))) (q (q (q (w 0x1be435087850f62 0xc1441b8a0290ff 0x5ba501c32d15ee 0x8d42764b5580ce) (w 0x5ba11ac5350a66 0x16644a044ed80ca 0x19c13887c69793 0x27a61df89e88f8f)) (q (w 0x7025e8c3970b0d 0x11e25ebc0b300ba 0x12a429283df1132 0x12dc1d8853288f3) (w 0x2f761f886430cbe 0x27825f3c1c1015d 0x27862c3858509f6 0xca25f5c3f70145))) (q (q (w 0x8e45ba4bbd977a 0x2fb6032866896eb 0x48a5fdc4a907c1 0x17b22e5c8090b96) (w 0x2f5c05b45ed80ea 0x48c05e816a97af 0x138c2d440bd81c2 0x2ffe31e80b081c3)) (q (w 0x654600c1790df1 0x3645ff4c038302 0x3ec3134bff824e 0x1b6c3508c0301ee) (w 0x6840d486f90d7e 0x1d4a07bc195034e 0x2ca2601c0f7035e 0x67c35f86a112f2)))))))))) (q (q (q (q (w 0x60460186db0336 0x113c1458a8a9807 0x49c09480d7015e 0xc241818a8a824f) (w 0x1b6a606c32b180f 0x1b6c02e8c071402 0x3054093815e982b 0x35c0af41278db6)) (q (w 0x3034053828b1516 0x1745b6844e981b 0x1a8436d8127181a 0x63c0c981890d7e) (w 0x1d4c0c08c030df2 0x254c545412781ee 0x2544227cc0701ae 0x2b4195495382be))) (q (q (w 0x301c4a9844f027e 0x62435086db12a2 0x6040bc86f90326 0x2b609380f70ea6) (w 0x2b435f818f1801 0x2b63c88181024e 0x2e207bc07b0419 0x49e02f8161026e)) (q (w 0x36a09bc80102dd 0x59421d82b5026a 0x36e004804f02ce 0x10a415883f112d1) (w 0x15d425c84b509d2 0x18443ea88250aee 0xbb440485cb0c1a 0x59e29089d0826b)))) (q (q (q (w 0xac621c84370b25 0x12d2195c1b302f1 0x16ac5c943f188e2 0x99c3e244298bae) (w 0x119c61d87b48873 0x10ee3c88461161e 0x7bc06f880f10fd 0x257c13e827b04f2)) (q (w 0x16643cf825116a6 0x129c2548227097a 0xd4c4e942518956 0x1afc1f48b0f06ce) (w 0x2b440f6807f0f4e 0xa7c0f3800b04b2 0x8ac2cc879f16a6 0x1e4437c8775044e))) (q (q (w 0x129c255878504a2 0x1d4a0f6c4bd0952 0x9460c081950662 0x1e9c25e893116a5) (w 0x221c3d883530a2e 0x2c3c3f980e50e46 0x27c03a81590d7e 0x1dd43c286f90f22)) (w 0x1e7c25484a70956 0x1f4c1ed0e4a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19948530528354027813552134),(9,1188999232510689289),(11,8296332496021207130562548075782162),(12,827042477460455760500823244872),(22,1071983720276607150),(36,3813882065300745560857892824355396323750723615),(66,1425454),(79,14966702233),(86,133055806062625),(94,708186330525489717430808944659),(97,999899733328912531),(99,534854176828936409132123234440),(109,120960842965131),(112,113647623771502378138214455),(123,62871780292669494613074056),(126,9150584960291521372257),(130,864776900026572833),(131,1121528809910419486),(137,549710667370013839713662861458),(139,963870386419859607),(141,1085489569879695499),(147,4462667441652123926060145388494993),(154,1349350272047792569611518550783156927389179926),(155,1950076232918024206),(157,864778000343506977),(158,1121528812863299737),(166,4206235996806088712202),(172,106115153797167),(174,11611029638),(179,16174997711),(184,1004408832058007711),(193,864778000343957537),(194,86871888756769),(197,1072082975572320985181528924174),(209,83572547919905),(215,122058743996573),(228,15906488523),(229,14905419600110310195234),(235,106113543676046),(238,1396182408629706793),(239,2089335797133173826439968242941962),(241,614091710584599344172251078806),(242,10847144907794660253719),(246,1089993717652512882),(247,8781690634856765464745),(252,71939609680754869359984774),(253,1035929631336022183),(254,126455515504777),(257,990891434562527385),(258,16309387477),(261,130307430187176),(262,62870046285209169762017416),(266,1121529914052772009),(273,106114483216529),(281,133606770385068),(282,500915584819723041118006952914951292125218),(288,1581239),(289,8744693534779314937998),(291,130845172359183),(296,8929016827888512802847),(329,990887036516016273),(330,279805884750227058823260405774),(332,8486430102296889712670),(341,14093623371),(344,1777877),(351,16241524752),(373,11806461178465904492561),(375,596759038434535576228230414534),(376,15680196381248863199246),(377,1071983720074371111),(378,869290946692645017),(380,9187523489936061071513),(382,2398346971951317434400),(394,9150454355355659141272),(395,7895891089862395871265),(398,30225396227354094496661532),(400,14965915678),(401,53198639728292136364368008),(405,999905230819893398),(416,14794739153262386675778),(420,1818837),(427,12027736546106405347334),(428,12027736550504451858438),(430,1040450824827379878),(432,73450766964290252902662348),(435,8929151952371149709393),(439,122608969900166),(440,70428415494743934782554318),(445,71939498815632946306007182),(464,62871706699349633019265160),(467,130307027861709),(473,98967590600810),(475,1026942225639629000),(477,1121529913046376658),(482,1932165742687092768),(490,968387729405665423),(493,936862535504150670),(494,1085495067505451184),(499,702645114417979425),(500,1090001416918327410),(504,12987052816778924392473),(505,11843201539279130247199),(506,54408008319310178454085665),(509,41376846295523683989673003941455052936),(515,1040455773703315625),(518,1121523865061089449),(519,69823805015486530030190735),(521,133605831139541),(527,6641548528797682385036),(531,511837851423376692210632527136391405256736),(532,10588822942266880737311),(540,1360149213027229713),(541,1089970623277113431),(542,132507124932816),(544,1589867979603378208),(553,255042247670909129261354000398),(554,83569997979735),(569,106114684493969),(570,1121521666105204940),(571,1026940026482163865),(572,1040445877024604302),(574,106110926061674),(578,74961592138866218084008086),(581,1121529913180627159),(587,119310837670039),(588,16644980972),(589,30226576963107594317611036),(593,125359158263965),(601,1085492868750647503),(605,1884387),(606,1982691),(609,8855148803289835233310),(611,105563720744993),(612,34154552733070276633559054),(615,29319698112926091990794254),(619,16309362903),(629,125356406612136),(630,10551749296938616537105),(631,999920077448036486),(632,1085494517279613073),(635,108202698242195238399959087),(641,9187573055373639614641),(642,111225640025575111036100625),(643,74962256325246109491724454),(644,12618036865563303231567),(652,11879694474),(654,131957301805228),(671,75264635367616454013460689),(672,16712081601),(679,111225344855148633803726895),(685,968389382498336903),(687,73148535509386045651280007),(693,1117027414004367540),(695,2454451365810133514706662835093518),(701,8929151952371149299727),(703,1094496769671291015),(715,134156526518476),(718,14351864145614343323654),(719,589328980125787104885811011718),(720,14499438098204019736582),(721,14315123789751604543522),(722,14942159955973048975366),(723,15089733908562725388294),(724,113643491624268673533354039),(725,3449143),(726,34155991687204313848217632),(727,3514655),(728,3547439),(729,227052909682710),(732,2203913),(733,68916778546302146491613324),(734,3350793),(735,960671696029296936800586317853),(736,3350797),(737,3481873),(738,3514641),(739,3547409),(742,3514649),(743,3547417),(744,9150512902143969075257),(745,188022327369750),(746,3383583),(749,1116998272918749241),(750,279803768576604373966018437152),(751,26296165934664915385311246),(752,240186664156269352916145717279),(753,14499591248083033849922),(754,10884029392041627942946),(755,122060556329099),(756,133055269994707),(757,702614320642777113),(758,1860030080034922527),(760,3481903),(762,34155991687194967395319822),(763,71939277558301695017074823),(764,4464404830053214765070),(767,3547447),(768,1121529913516286180),(769,2920874979824687686025321394798608),(770,458071970269077539887304269856),(771,106115221545129),(772,16645005523),(777,3547457),(778,1933469),(779,3579064710499651502097),(780,3579060201952221806617),(781,7627097171416228316220263823319101),(782,7896026202252887867535),(783,15052993570294320398402),(786,1121523315305275561),(787,8191070527389254688902),(789,3481935),(790,3514703),(792,927847086824210465),(793,3383639),(794,3449175),(796,3514711),(798,1085492868750647441),(799,1990869),(800,238048025960470),(804,279807093454708262015361998880),(805,614091106047866530116337795272),(807,36573843430029008950460454),(808,8929224048454269026442),(809,3481959),(812,16376529077),(813,927820695659610193),(814,279803768724178316658479456278),(816,564565645204038024048273440904),(817,16175128798),(818,1589814654229102662),(820,1771099117852869967886),(821,819741997224173593),(822,14899888285),(823,594245071879327059109264850984),(825,36574286124867380446691360),(826,100949475365900790123339790),(830,11678351503),(831,299615645461891771489036132384),(832,3383631),(834,16040878287),(836,255042247670909137507758366745),(837,34155991763778153507848224),(852,34156139369260888915304480),(859,117657945587801),(866,6715326495144419672203),(873,16376529073),(878,136905506963679),(894,29319845682389375690997777),(907,1094493471136932041),(909,12987052816778589241376),(910,8781650092012006416455),(911,15973671119),(912,1085492867475341489),(913,279803768576604364068803043350),(933,1089993169977335947),(964,34155991763778151293124625),(970,133056746143890),(976,133055806881949),(977,4665345443835390588589431562035232),(978,8855473083357954695207),(987,133605160050886),(988,783705507583754289),(989,864786793550454801),(990,1080969473349263407),(991,12322934001327489499206),(992,125359158403281),(993,8781650092016033931406),(994,1360113478899326993),(995,279798327561780294207553060881),(996,132504104575136),(997,1117019159009239136),(998,176474837868582),(999,7464540800160039567491540285898769),(1000,1950094376537817120),(1001,19647110820264355939139598),(1002,3449209),(1003,16309420213),(1004,1445722008624889912),(1005,36574286156377732283760672),(1006,1117012018828288152),(1007,29319845722916825407553568),(1008,3383599),(1009,299615645461932312132019552281),(1010,36574286124865180886564896),(1011,12986944725439260139551),(1012,13872496542763753201752),(1013,1292586425275514912),(1014,1121530461996646552),(1015,3088695),(1016,36574286196931022469922886),(1017,864774697848676383),(1018,614090803816416130059610947782),(1019,1094496770007425226),(1020,16241918016),(1021,589328375662890811123247399054),(1022,1802357),(1023,1026937277300465809),(1024,3547423),(1025,111526358554691710335696904),(1026,1360143716006101039),(1027,828762948495417479),(1028,11806425149669892284448),(1029,1734165097308804530190),(1030,68916963040788673358667911),(1031,105563720646689),(1032,16308584582),(1033,569517102945257196904988704902),(1034,1396182409300860966),(1035,29319845682366284873023505),(1036,1771099117852870000654),(1037,10551974489564368805902),(1038,1999021),(1039,1026926830329102489),(1040,136902151168176),(1041,999912928475087007),(1042,3514721),(1043,279803768724178326555694850080),(1044,1445708812874547232),(1045,2951834876849242365966),(1046,1292586425543950368),(1047,120959232483488),(1048,1695949),(1049,1445681871819423758),(1050,963870386419859479),(1051,229),(1052,3383607),(1053,36574286156372784414244886),(1054,123314123386407213708361757),(1055,711652310518341665),(1056,19647073926779507122053142),(1057,188570002710550),(1058,195611453197918226425913270294),(1059,1876188),(1060,2810143),(1061,8191327264457543311495),(1062,3088727),(1063,3209985700643312230426),(1064,1049464071731683532),(1065,157783609884694),(1066,106114617548960),(1067,9150548936445525671993),(1068,15302631624),(1069,1117010367546597430),(1070,29319698144468883111936022),(1071,963869287847886934),(1072,106115288629401),(1073,999895335282401419),(1074,999887088878035091),(1075,136905506881720),(1076,54408192786748712834834463),(1077,1589797059895279630),(1078,7084265876919165763648),(1079,999895335215218827),(1080,113811198828694),(1081,14899863727),(1082,132504104665263),(1083,19647258394225192422604814),(1084,29319698112943136232964110),(1085,711654513232846881),(1086,136905507012824),(1088,12081004712),(1089,1085494517078286505),(1090,2941271),(1091,26599578080260235488075790),(1092,14832697501),(1093,14228357269),(1094,14508844000472858901004302),(1095,74962293218737005958398120),(1096,16711983288),(1097,1085498366644265136),(1098,3481969),(1099,16175038669),(1100,8523395675534191083655),(1101,1116994424628682904),(1102,11806208971939372072977),(1103,999886538988003478),(1104,118208171581593),(1105,1116998273120780461),(1106,122059885232266),(1107,14429839519),(1108,1026938926702100680),(1109,118208171532426),(1110,1121523315305160857),(1111,7896039728446677811286),(1112,2028404384168011861222355525255174),(1113,8855473044873370263623),(1114,4464580488031405129753),(1115,1116976274834137143),(1116,1121523315976560841),(1117,188030850195478),(1118,1892559),(1119,13872496542762075086873),(1120,13208332681418425950255),(1121,75264524430413293931511944),(1122,36572404372303933700620320),(1123,96718529974000387191210001),(1124,16241590296),(1125,13872496541113814548536),(1126,7084261359569871495198),(1127,1026942774925672648),(1128,113260436381843),(1129,34154552728566676603478038),(1130,2398346976349900767254),(1131,1802421),(1132,113652014096591921078534176),(1133,1949903),(1134,74961296747737513472761911),(1135,1103514963975757970),(1136,1080995317645164591),(1137,8892330556458223648903),(1138,63174011932239979156308120),(1139,869295895434592406),(1140,1499232),(1141,12282052742),(1142,684599925757370391),(1143,1117025764602445996),(1144,8191178615430451437703),(1145,1080959577744744497),(1146,8855301948225745174700),(1147,1116998270905163831),(1148,113810661957767),(1149,16309215434),(1150,3449191),(1151,999917328870465671),(1152,68916963067816319242567830),(1153,9150512881256066572303),(1154,26599578134303431016529945),(1155,134704738697353),(1156,118211392823431),(1157,247724370938871830),(1158,9187577558973267247304),(1159,1693488158186733624),(1160,999912927401263243),(1161,217903743965704388027491803161),(1162,133605160050823),(1163,12987016787981636993041),(1164,1094496769738989718),(1165,73148203431963372105089228),(1166,133605831196885),(1167,12986944727638752886809),(1168,136905573990569),(1169,999917328870744214),(1170,2398328961401165709334),(1171,6715263390866586460175),(1172,6715398548333900587023),(1173,131954348826784),(1174,18112759891526742782501742838389424141),(1175,14899888333),(1176,1085494518957400233),(1177,1071983718934585510),(1178,2066283051829241757710),(1179,12618009843415447429145),(1180,34155733486843123370377286),(1181,106115221397657),(1182,62480206769723252257225476491819876377),(1183,91819019985034),(1184,8191322730068368826510),(1185,29319698112943136233275424),(1186,3247018808627127836694),(1187,2066283051829241790486),(1188,26599578134303431016497166),(1189,29319698112917294823981078),(1190,13577312604388730871887),(1191,8191322730618527293575),(1192,106114483200145),(1194,299610809352780439751368302624),(1195,9187577559523492823249),(1196,29319661219450040407744537),(1197,999917878962176135),(1198,16376537261),(1200,238047958712342),(1201,16712098012),(1202,13577312604388260962352),(1203,10551929453568162258970),(1205,13208413754460270772294),(1206,8228076619823022727303),(1207,67102835910115246060339222),(1208,71939646596776410427867342),(1209,1121530463808970968),(1210,136905507045596),(1211,999886538987937931),(1212,87971601719435),(1213,16309272796),(1214,1508759207657734176),(1215,29319845686895725909377038),(1216,1396163716999208991),(1217,116009148244110),(1218,10551893412126692425745),(1219,8781442908838773768327),(1220,1855604000876593208),(1221,1544855626588028984),(1222,2271889873848535090615370251567138),(1223,67103279014818020441833611),(1224,5821648315285725622554399351242777),(1225,999887088877944855),(1226,1121521666306441416),(1227,1121526064889823432),(1228,999917328870269063),(1229,10738720910),(1230,11806353092076122865689),(1231,1085494518957662409),(1232,132504104468625),(1233,1998941),(1234,1085498367919333552),(1235,7600923328665922953231),(1236,1585381974309830744),(1237,1040456873080971463),(1238,106114416091289),(1239,8228076619823022727334),(1240,16644497581),(1241,1071983720075436198),(1242,14765629643),(1243,13624524972),(1244,16309256403),(1245,13826097355),(1246,1396182408629526550),(1247,289712427268365146958739079202),(1248,134156593627341),(1249,16309215371),(1250,2398328957001978265617),(1251,9187577554575086559441),(1252,1121521666105114777),(1253,12322861933837510909966),(1254,136904768413877),(1255,16711909557),(1256,1949911),(1258,3579060207452397232153),(1259,100949106403997718168084494),(1260,106113610752145),(1261,8855473062466562695215),(1262,9187573055923261432008),(1263,1080990369305968814),(1264,75264524628593670587252920),(1265,10551785325185745502233),(1266,12987016787981636984849),(1267,990907380568522890),(1268,125358352998600),(1269,2066283051829241782286),(1270,113809252556943),(1271,15503966415),(1272,11745247366),(1273,1121526614914212056),(1274,918831641232777354),(1275,136355281338579),(1276,16175055055),(1277,7896017208799139078230),(1278,10551929453568162258958),(1279,999917325447708807),(1280,106115221397649),(1281,136902151110831),(1282,134156727894231),(1283,819690869933482013),(1284,1116992773347090489),(1285,299615645461891771488432029721),(1286,819684821210210321),(1287,819740897712545809),(1288,864778000075071521),(1289,255041945181199821217651351566),(1290,819754099772031030),(1291,8781690607368437637255),(1292,105563317993505),(1293,106115020071065),(1294,106114483224721),(1295,869295894964723857),(1296,1089993169977294987),(1297,869296444452053046),(1298,8523422699330979070151),(1299,1040456872476926151),(1300,999886538719518865),(1301,125359225454792),(1302,12282355846),(1303,134706416238738),(1304,534854175943384603354314457224),(1305,4827785482278861670450123736801302),(1306,14899478687),(1307,238047489024014),(1308,133605965357206),(1309,87420973490319),(1310,10134569094),(1311,1026942774858563784),(1312,1071982069532934286),(1313,8523422704828738560199),(1314,118208238706835),(1315,133605831139509),(1316,1049465171377447046),(1317,207261700382742),(1318,10738704524),(1319,69823804979453883109982342),(1320,132504104665261),(1321,1049460773398061206),(1322,176475374805030),(1323,1071983720074961031),(1324,14899970253),(1325,16108069068),(1326,194067023912974),(1327,1121528814205788361),(1328,14899822749),(1329,122059683881103),(1330,9150449851754151936057),(1331,963870386017198219),(1332,125356607864971),(1333,1035927976296177703),(1334,1094500068676436168),(1335,1035947225669755014),(1336,9187564047075276095689),(1337,999886538719502471),(1338,927828394320977935),(1339,12322888959833724805134),(1340,999917878961627271),(1341,12617969311018801094687),(1342,13557293213),(1343,160949132097932079029763121166),(1344,1121530463204548777),(1345,3209985700643312230414),(1346,12322934001327489499150),(1347,16376365165),(1348,122056462221451),(1349,1089970077414260850),(1350,1026938926769234119),(1351,111234162421333865173221408),(1352,1026926829993599151),(1353,16040820946),(1354,810742502202261534),(1355,136355684122804),(1356,864790096045736000),(1357,96217938935951),(1358,999886538719518862),(1359,14899822739),(1360,1982693),(1361,8486466157489234174016),(1362,75263159357832243644145800),(1363,55616380669045303061651592),(1364,136355683664045),(1365,16376520842),(1366,16040763530),(1367,1089998668676251814),(1368,1080977169931051089),(1369,15503966383),(1370,299615645461932298936269348881),(1371,36574175471427282584936465),(1372,133055806881931),(1373,999895335215218823),(1374,133053323591826),(1375,122056529404043),(1376,16175194339),(1377,16712098028),(1378,7600878270131204579382),(1379,16376529068),(1380,16107643061),(1381,1121502421430042769),(1382,100949106403997718168330257),(1383,36574175493945280184918033),(1385,8781442908838773792903),(1386,589313866855765799916614590494),(1387,1071953480082710663),(1388,1089993169977139334),(1389,12987016787981905813536),(1390,13577348635934797389872),(1391,1657386791521091632),(1392,1085497268139065425),(1393,3925385817382702699704222881551757502893400078),(1394,1121528814205984944),(1395,86871620321313),(1396,29319845686878681667207182),(1397,16712040629),(1398,136905574121653),(1399,136904768684213),(1400,105560230076447),(1401,16241639454),(1402,16376430792),(1403,136902151110825),(1404,255035295351214087569393582094),(1405,1121502422235340957),(1406,1121523315976298665),(1407,1121528812863414441),(1408,9150404799260976144438),(1409,1117024664621293736),(1410,1121523865061171383),(1411,136349643120727),(1412,136353804386393),(1413,5829855740962542395422),(1414,7896134288640320413774),(1415,1089954680358510679),(1416,1071953480082833547),(1417,68916963040788673559994503),(1418,9187347845151808798750),(1419,1071984816164249742),(1420,16926990787607296603275286),(1421,11745288326),(1422,8855364996965891448886),(1423,7121262966551994310710),(1424,65288783476248604570755208),(1425,7600878300365559554063),(1426,121508249124892),(1427,9150454355355390812312),(1428,87421443301514),(1429,119311374590104),(1430,106114617442449),(1431,960678044181140015910979174434),(1432,12953518253),(1433,8486322008206566809616),(1434,1071953480082636839),(1435,1949855),(1436,133605965029544),(1437,101167351849095),(1438,136905507012792),(1439,999899733328912537),(1440,106115221414045),(1441,8191291231260732743815),(1442,9150675058121249792105),(1443,16308887686),(1444,95668048896141),(1445,8228225254555254980759),(1446,16174653557),(1447,16175038637),(1448,124806650757288),(1450,10551893412126692392977),(1451,136902151102633),(1452,9150548930945954291766),(1453,14094557386),(1454,1121523314097250473),(1455,123615100178952994481725446),(1456,1040455773166362759),(1457,1026926830194925713),(1458,299616552525231908976138125329),(1459,136903225057464),(1460,86441110935733452277014553),(1461,166038134448166),(1463,279798327561762279809043578897),(1464,9150684070823364837528),(1465,824254950418882710),(1466,1089972826730274930),(1467,8486430115490425069607),(1468,1085498367919554736),(1469,12987597757831394820128),(1470,1121531013631410344),(1471,122059616313482),(1472,79167052046361),(1473,98967590600800),(1474,38219645765129442846264554911344803854),(1475,9150620988537844391975),(1476,1085495067438088337),(1477,133606300901577),(1478,133605092892873),(1479,12322780866295170981919),(1480,999887088877953159),(1481,11437373169657520111647),(1482,106114684543121),(1483,23878056036510077672480790),(1484,75264561580640158638211186),(1485,122601989398551),(1486,1932092624492609558),(1487,12618036865013211848726),(1488,529900603209179365515435704334),(1489,7895918111459421577231),(1490,614090803816416128956676489358),(1491,8523395675534191108231),(1492,999895335282401425),(1493,788210208870621322),(1494,67797767492822911137718506662618742816),(1495,569517102317950776764696625166),(1496,8892294512816187367510),(1497,64684652625860011387723862),(1498,1071953480082833423),(1499,16175055023),(1500,7896075754493575372886),(1501,117570471175457090184601610),(1502,34155733432787281914495008),(1503,450657932477955240279440293902),(1504,963832448436281361),(1505,72846562326920965626912944),(1506,12323069112615382417487),(1507,1121521664494346412),(1508,8818512028574493581454),(1509,9150404794861318774800),(1510,990879889489076371),(1511,963817603619627037),(1512,1121515067961442441),(1513,14765465781),(1514,122609908498510),(1515,4219216619733752382352090463322248),(1516,1085495067438227601),(1517,136902151151776),(1518,15200626076826045120544),(1519,9187582063122516156623),(1520,10671538318),(1521,1801504180029521972),(1522,7896075755043464855568),(1523,3894658446553275118810354003574920),(1524,122406174417886809864421391),(1525,673473537104535523494402834440),(1526,1771099117852869967889),(1527,8892294512816187121750),(1528,15839207605),(1529,106692167985821077882535953),(1530,7969822186296535220247),(1531,136905305268396),(1532,8929287102148124500114),(1533,1071971074416623758),(1534,16644980856),(1535,40047618158598491807209221849269518476),(1538,788210208870621318),(1540,11806208971389213605905),(1541,8781582520977380917383),(1543,62871559003796005113151628),(1544,1982560),(1545,108202661326189092844003375),(1547,960671696029278924051612762146),(1549,195614474737631948811117150223),(1550,1121515067961442473),(1551,977398780709625999),(1553,871584749912597875665628561425),(1554,16644423837),(1556,16242032718),(1557,3210026235790281146393),(1558,9187577548526832779416),(1559,8412670170694258139277),(1562,10551893420373096783894),(1563,86441406191725022686732313),(1564,8781474434036165386382),(1566,11678351507),(1570,16617053857906804222867422093791944710),(1572,1000285777286429105597358293021),(1573,67132504457827065467285634022837059613),(1574,1085492866602901649),(1580,14765605011),(1586,16242229350),(1587,14362239062),(1588,16242098262),(1589,238047489024038),(1591,1085497267871015088),(1592,122607760752670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2292227c29f0ca1 0x7cc47544e9819a 0x18cc22445cb859e 0x1e7e56687468eeb) (w 0x120a43fc09f1695 0x86404f858716ce 0x166427e854504fa 0x13f4540854892a7)) (q (w 0x272409e495f8b32 0x25a608386fa827b 0x167a4c1c9830839 0x167e116867d000a) (w 0x274e27e821907b9 0x8b2183c3070b11 0x2ae455545899572 0x1ab407387289503))) (q (q (w 0x28265048a649573 0x25cc1b8c3710b01 0x29a4425800a92e7 0x33c2f48abd15fe) (w 0x152a532c87d0b0e 0x274c5be49f393e6 0x150c2c385810a2e 0x7624e9c52110fa)) (q (w 0x13f4290843d0a2e 0x10f40ec4abd93a6 0x8e429089d309fa 0x2af62908abd0a8e) (w 0x13ec55e856915e9 0x10f6290843d13a6 0x2f7a4cbca5f132d 0x255c4cb44cb8996)))) (q (q (q (w 0xfe642384cb07f2 0xfe441b83fd10b1 0x132e25889f887f3 0x21021fcc3f90879) (w 0x21f221ec0e3031a 0x18063b68c290c02 0x136a2e8c5d10e85 0x1664283840f162e)) (q (w 0x1664548825889b7 0x26cc16485868a0f 0x181a164c59909ea 0x14842a3460785ee) (w 0xa6c005476d8802 0x25dc514800a908f 0x1d124abc09f14e6 0xacc1974997979e))) (q (q (w 0xa2c19849d38302 0x60450e89d310be 0x2c6a4cbc99713a7 0x255c041817501f6) (w 0x65435986eb13f3 0x265c3678779034e 0x265e0c089d30e8a 0x64c375818102f5)) (q (w 0x67c3678bb9013e 0xc5c34a81a90e8a 0x2a4e9c9970ef2 0x21944e98a2980a6) (w 0x64c3758bb9013e 0x6a43a2819f0d9e 0x265c3bc83170d2a 0x3ec19549d38302))))) (q (q (q (q (w 0x1bac5dc809f13a6 0xc5c0c987450d9e 0x1a543bc81a9033e 0x3ec5144317932e) (w 0x6ac432817902f6 0x265e184893a8357 0x274e3c18bef0171 0x8ac0058a3d154d)) (q (w 0xec12c89870426 0x73c04f89fb0b32 0x16ee05485ba954f 0x6dc55ec4a102c5) (w 0x1e403f800b01aa 0x24d2568c09f154e 0x51c0a082d101be 0x18c375872f062e))) (q (q (w 0x209c24a848e9697 0x1d9c38c863d0f06 0x15416882190172 0x51402d807b00f2) (w 0xc5c3be811d0016 0x36456889970e8a 0x1de401d8b4b01aa 0xe646174079836e)) (q (w 0x15ba5b6c0b916a7 0xf9431e878304ca 0x864110878716da 0x9c38c8145061e) (w 0x36403c807f0046 0x6dc18b877d1696 0x265c3a2803b0ef2 0x17b4305407980c6)))) (q (q (q (w 0x272442b83290adf 0x12543c18bef024e 0x12e425a83e507d6 0xc5c3be8a370c9a) (w 0x1d140e78779036e 0x1522093c461132e 0x12022f6c4f30a3e 0x8841c9813f01b2)) (q (w 0x16ec5a480b88903 0x6dc24082250272 0xc3c46141398076 0x96c13287830272) (w 0x9438c8767024e 0x1df403f80810046 0x18c4cb87450076 0x17c20180b8804b))) (q (q (w 0x13429180968273 0x25e5c480b90a92 0x6dc2dd80d90c79 0x4de09b867a8b77) (w 0x138c240857701be 0x1e1c42b85bb012e 0xc5c3be81391392 0x18c4cb803b036e)) (q (w 0x1bac03c802508c2 0x12d424a8162812f 0x99451b864d0273 0x13943bf8ab30e32) (w 0x4e2240c3170aee 0x215c2408679104a 0x2c4e480d50f0e 0xc5c3be804d00be)))))) (q (q (q (q (q (w 0x265c3a28779036e 0x94230806315a2 0x25c3c186eb00f2 0x2e43e08164812f) (w 0xec0db877d012e 0x3540b0409780f2 0x3dc24a81398016 0x49c3268767096a)) (q (w 0x29c0558719146e 0x9404b825b04f6 0xc5c031807908c2 0x1bac01d8779036e) (w 0x2e9c5e6800a804b 0x1e1c42b867f0efe 0x1d9c02d805f1392 0xf941f584950162))) (q (q (w 0xc5c3be84b9096a 0x1d1401d8779036e 0x1c640128ad1132e 0xfec3b3407984f6) (w 0x28dc404807510ae 0x1df403c864d0c26 0x1d1401d81b7062e 0x96c01286eb132e)) (q (w 0x215a03cc27b0e32 0x1d1418b88090b0e 0xf945a980b0812f 0x25c30888250972) (w 0x36406a811d0056 0x1c6403c8147028a 0x1df413d8219043a 0xec3bc81b7062e)))) (q (q (q (w 0x25a03cc025132e 0x202429a82d109c6 0x29e3a2831704ca 0x7a401781290449) (w 0xd2c0058391070e 0xb0a055c0d901aa 0x50416880f781be 0x29c04280ab028e)) (q (w 0x17fc309872f0efa 0x1f9c32388950c9a 0x29e4cb874507ca 0xe3c1a580d902c5) (w 0x16c02f80a70f82 0x1df403c80b7015e 0x1bac01d8779036e 0x1f040b14079804a))) (q (q (w 0x148c1bd40a78efa 0x84c06f8c35010a 0x200405381470282 0x1f9c06c87670c9a) (w 0x2dc1f2863d0802 0x1df403c878317de 0x73c3bc81b7062e 0x1bac4cb87450076)) (q (w 0x19043264079804a 0x58c24a84b7014f 0x86406f80b707ca 0xc5c0a3814105a2) (w 0xec3bc81b70e5e 0x2ae03c8461004a 0x2c1a58387005d 0x84c057805b00be))))) (q (q (q (q (w 0xec0db81290432 0x2142093c0d501b2 0x586057822500be 0x1d9c30585d51869) (w 0x87438c87ff012e 0x474014816104f6 0x1e0c093814501be 0x6dc18b877d0c7a)) (q (w 0x94375803b132e 0x35406c807908c2 0xac1cc40978156 0x17c0a2800b0696) (w 0x2c410c821d00b6 0x36406a8097016e 0x9403c84610156 0x9601d81b70efa))) (q (q (w 0x6ac4ab8083154d 0x6dc4fc4025804a 0x1df459c8c6880bf 0x3540ae4079804a) (w 0x25e0db805d02be 0x1f0425a8441016d 0x211a055c49508c2 0x217c06b815f00b6)) (q (w 0x25e04b8025036e 0x57c02e82b310bd 0x2aa093c025036e 0x2c8449d874510ae) (w 0x17442f8aa5024e 0x1df40b1815f0786 0x6dc0128779062e 0x1d9a093c097006a)))) (q (q (q (w 0x12543ff87830cba 0x1740b280b117fe 0x49c06c80d710be 0x1de418b877d01be) (w 0x1c64012805f0dd6 0x25c01a81b700f2 0x1d9c3028744824f 0x1ffc14281450f06)) (q (w 0x2bc24a87c10c7a 0x217c02e81650162 0xc5c3be80d901ae 0x2ac3a240af836e) (w 0x174168885f0606 0x58c0af813f0282 0x25c01a8127015e 0x943bc83170efa))) (q (q (w 0x1e60db80790e32 0x17c01180cb0239 0x82418e405f80f2 0xca419285770462) (w 0x193432286130faa 0xb443c38745096a 0xa9c552830308c2 0x29442f8141027e)) (q (w 0x57c24a83c300ba 0xc5c382877b02c6 0x943bc81b7029e 0x274a02fc05f00f2) (w 0x1e0a04bc3e507d6 0x96c13280b90c7a 0x25c25b864d146e 0x1fc04087190ece))))))) (q (q (q (q (q (q (w 0x18c18b877d006a 0x12544a887451452 0x35c42f805d02ca 0x1e402f80d901aa) (w 0x960db8779004a 0x263a02ec43f01b9 0x1d9a02fc22d0cfa 0x1e618b8723117a)) (q (w 0x15840e9852d158d 0x2962ae8ac6812f 0x2072055c1cd0a5a 0x25c055885f0aba) (w 0x219c4e48c2c812f 0xcb42a884068157 0x1f5c563885f04f2 0x1e2057cab3044e))) (q (q (w 0x27c41a87791612 0x27aa03cc6eb0e32 0xc5c35980b985c6 0x35637587870e5e) (w 0x10e206cc26717d9 0x2b8a093c5d90be2 0x1714316882503ba 0x92c2f785f30b56)) (q (w 0x5b40a58bbb0b6a 0x1a5413380d9024e 0x6e40de87790d9e 0x1d9c03a80d5023e) (w 0x1bac03c859b0a4a 0x1cbc18b87590e0a 0x2d9203cc7190f0e 0x2c245b886950ab2)))) (q (q (q (w 0x6cc0da88dd0ef2 0x1cbc18b80af00f2 0x1e629680970f0e 0x1b4c10c82bb09d5) (w 0x1df403c8331065e 0x154426d40798a5a 0x2be2968ab303d6 0x366132856f1011)) (q (w 0x2b1c3eb80af10bd 0xc5c06c8085044e 0x1d1445e87670a5a 0x1bac04b807910ae) (w 0x3662938b36815f 0x153c034850b1395 0x49e0d887790d2a 0x18c0bf80df11a5))) (q (q (w 0x28d409386b30496 0x225445e84ab0ece 0x182c30787e10d02 0x36438c82651012) (w 0x1e43a28857015e 0x25c39783170f02 0x13945e085ac80f3 0x1d1418b878710ae)) (q (w 0x9e410c86950a06 0x1dfc296825b13f6 0x1bac41a8136812f 0x139403181730ae6) (w 0xcc43c385070ab2 0xb441848213158e 0x1df418b832d15ee 0x2eaa057c1cd0a5a))))) (q (q (q (q (w 0xca413886950546 0x8ac2b9867b0c26 0x14b418b8ac70ab2 0x1d143c3885709ca) (w 0xa740e68097015e 0x292057c0790efe 0x261c5a340d9839a 0xa7404b80d9015e)) (q (w 0x25e29680790b32 0xa7404b822710bd 0x2be132843c812f 0x12ac375807517a9) (w 0x37c0bf40d98e32 0x18c18b86b31082 0x6c40bd412784ca 0x184c42b8808826f))) (q (q (w 0x125425b864d10ce 0x4c4005874b0bce 0x1d9c0bf817b01f6 0x4dc34a83f700d2) (w 0xc5c18f8127153a 0x18c38c872f03c2 0x199c547412781b2 0xfdc635813f8c9a)) (q (w 0x5ec0da869504ce 0x7840938745062e 0x36403187190e5e 0x49e4e4886681b3) (w 0x78418b87cd1011 0xc6c17e414584ca 0x5761328be90396 0x5aa0b0c5ab058d)))) (q (q (q (w 0x5740a480e910a6 0x1b3c0a282d905a6 0x1d1405786b3004a 0xc5c3ac87050ef6) (w 0x1bac5d1872f03c2 0x278a0a2c71901b2 0x576074814910a6 0x2fa40e5825f1215)) (q (w 0x1dec16a82df02ba 0x1b3c0f087590e0a 0xcbc0de86b30376 0x17c45b5832c82bb) (w 0x20d40ae82c50bf6 0x2e8c0a2832f037a 0x1cbc0f080d90dd6 0x2eea06cc7790e32))) (q (q (w 0x1bac5c2816d0296 0x1cbc18b87590e0a 0x29cc55f800a828b 0x5140d8809f10ca) (w 0x94367831b0b46 0xb4c2f986b30b5e 0x93443b82db05b2 0x1dec3a282650992)) (q (w 0x78426683170e0a 0xcb2012c7190e5e 0x6f441a8b8504b6 0xc5c012832f036a) (w 0x9606c8719099a 0x17d410783850065 0x17cc2e283f717d6 0x187a0a2c267049a)))))) (q (q (q (q (q (w 0x48421281450b7a 0x17d425b8011070a 0xfdc5ee8beb122e 0xc5c3ac877b0ef2) (w 0x1f842f988250b8a 0x78434a8267049a 0x109449640118e32 0x12dc050820f070a)) (q (w 0x2fac48b85f50a66 0x20942e283f717ba 0x9343f0865f0be6 0x44163414584ce) (w 0x99c12685ef0b56 0x78406c80250d2a 0x31a2008c7190e5e 0x44012c77f00f2))) (q (q (w 0x2a5c2878ace8023 0x49c35940d98f0e 0x1df4397885705b6 0xe8c51241278e8a) (w 0x52e3ff83df07c2 0x12741a383451329 0x125456d877882bb 0xfdc25b4163862e)) (q (w 0x1cbc402802482e7 0x202430587e104ca 0xc5c38c801105a2 0x21840de8a1c804b) (w 0x99c5e085f48357 0x1e1c34a8ba309ca 0x1de20d5c30d0356 0x2b0c24a8b09096a)))) (q (q (q (w 0x20944188a5b0b2a 0x211416287670bfa 0x1dfc0f081ab106a 0x14b4397831700f2) (w 0x1d1400882d10e32 0x6ae6348169004a 0x1d1404f81b31469 0x6de0d586eb004a)) (q (w 0x6d43bc8ab50d29 0x2b2418a41dd862e 0x14b403c877f03ba 0x97e3c386b305a2) (w 0xa9e12d826717c9 0x364567850f17e1 0x1e1c5ca86950ef2 0x86415984ea81b3))) (q (q (w 0x443be825f01b2 0x1bac15381b70d66 0x1c6401287450356 0x8f45618c6881b3) (w 0x364185830510be 0x4600880250e8a 0x2b1a012c3031765 0x1e1c45184e5121e)) (q (w 0x36616886710a5a 0x166c0b185290ecd 0x20e441280d912c6 0x25c03c877f0bfa) (w 0x1cbc16882c10022 0x186c3c340d98f0a 0x164c4b1850f0ab2 0x14a43b381630b2a))))) (q (q (q (q (w 0x182c33883250b36 0x17f441c8895104a 0x1e1418b82c10bf6 0xfac25c41ab8efe) (w 0x1de428786a8836f 0x127c23084e312ea 0x1d9c0938867167a 0x6ac42b859b0a52)) (q (w 0x1e1404b807901b2 0x1d14008872f062e 0x2b7c0b940d998ce 0x20940b941ab87ee) (w 0x1df45ab8b3884bf 0x1acc46e81dc854f 0xa9c51a87870366 0x215449588ae83bb))) (q (q (w 0x2ce2153c32f0662 0xc2419642d58efa 0xa9c0df82d504f2 0x53c29681dd0132) (w 0x1e1c58488ca8133 0x20e459c86710616 0x6f41688835058a 0x9fc5ca8b2d065a)) (q (w 0x1e43bf877d0e5e 0x36463380110f0a 0x1e1c16887e2829f 0xc5c13c8b57065a) (w 0x1b3c5dc86b31672 0x53c34a83f70132 0x1dfc04b877d0e5e 0x319c008878500f2)))) (q (q (q (w 0x1dfa04cc77901b2 0x1cbc04b807903ba 0x2aaa06ccc690022 0x20e412c8671121e) (w 0x20d44f582c300c6 0xb4401284e50d66 0x9e45ab832d0f0e 0xc5c03c8b390efe)) (q (w 0x2640ed877d0e5e 0x1bac008822b044e 0x2d5c0ec402581b2 0x89c56382b711de) (w 0x14b43be80250133 0x74c5fb40258022 0x143c4a6877881b3 0x21cc3b381630b2a))) (q (q (w 0x22540088c69012e 0x164c2ac85730cee 0x25c439876702c6 0x31a403c877f09ca) (w 0x1f5421340978022 0x25c32686450c26 0xc5c382877b09ca 0x1e43bf858b0e8a)) (q (w 0x2ce203cc02518d2 0x1e1c2ae8ac7039a 0x31a4296877d00f2 0x127c4b140118022) (w 0x441688857024e 0x1baa008c02518d2 0x443c04025811a 0x1e65f88a968023)))))))) (q (q (q (q (q (q (q (w 0x120a04bc2091319 0x138c3ed4127886e 0x53e2a3854304b6 0x16420b1c0450005) (w 0x12ac02f41dd8ab2 0x2e8c5ec87668413 0x82437580d500ea 0x88418485410e32)) (q (w 0x443c1828d065a 0x2c40d802481ab 0x12e432682a31002 0x1acc18b87791612) (w 0x15241f2802580c6 0x150429182591622 0xcb410982210612 0x1cbc42f80d5051a))) (q (q (w 0x356008878318d2 0x205c077839d1889 0x1e043b388450dfa 0x784290846d08de) (w 0x198c3bf888f0ce6 0x1a5436786eb0ef2 0x6e40d9809f092a 0x156438c82d1037a)) (q (w 0xa1c528889b0b2a 0x145c4ae82270f92 0x1d64382877b039a 0x15043c3872f062e) (w 0x352143c0110f06 0x3566348287053a 0x224c1f681410049 0x21643bc805d0386)))) (q (q (q (w 0x24434a87670942 0x261c03f801d011a 0x2ec4115800b15ae 0x164c151829d10be) (w 0x1242012c5230efa 0x152425983ab1372 0x14542c6834b09fe 0x2ec411585630efa)) (q (w 0x2ec45bc85230aca 0x1cbc012856510be 0x148c06a8c690efa 0x257a012c0110f06) (w 0x2ce402ec9210f82 0x942ae8963176e 0x31a400887830efa 0x5bc0778b5e804b))) (q (q (w 0x16f441e428782da 0x1de441488c6854f 0x12541f2863d0d2a 0x1df418b8595029e) (w 0x166c04f8b08829f 0x18343ea857505ab 0xb7e2ae87870ab2 0x1a5412d863d0a91)) (q (w 0xb7c181c8c70652 0x53c28a834b09fe 0x15742b1878710ae 0x1df439783170ab2) (w 0x1d1463480110f06 0xb7e012871901aa 0xc0e3be83170605 0x20943bc82d50969))))) (q (q (q (q (w 0xd2c27f83030c22 0xf0424a877d062e 0x15b438c85910b26 0x166a16ac593093a) (w 0xc0e3be878700ba 0x164c18182dd05a9 0x443c180d50e8a 0x85442b42d58e5e)) (q (w 0xb7c16a421585a2 0x31a414e802510be 0x4410a878285ab 0x17a10ac0d518d2) (w 0x93c03a86eb026e 0x227434a87190cfa 0x17ec41c85f10c16 0x1d1439783170582))) (q (q (w 0x78442f82150e32 0x14843bf8767053a 0x1c6416a85990a3e 0x443c1872f004a) (w 0x152a012c0d518d2 0x96c34a84e30c7a 0x19c4194889d0ae6 0x78416088390c16)) (q (w 0x215c0a7851f0efe 0x15642b187190f0e 0x145c4ae82271586 0x1df43978317004a) (w 0x1d1463480110f06 0x5bc371401181aa 0x24cc20d893e804b 0xf8c0168a3f0926)))) (q (q (q (w 0x14c254852507b2 0xb6254852507c6 0x17e23184650c3d 0x35639f88cb0e6d) (w 0x4de30586711279 0x53e20c84170549 0xcc4197821909d5 0xb5623484b8842b)) (q (w 0x3c11882ad1161 0xca405e8123040e 0x2cba007c16f024a 0xc9c192826904da) (w 0xf841c483b68463 0x2b24477426987be 0x3e007832484db 0x1cf437c80ad13f9))) (q (q (w 0x1ed416e8808855b 0x1d1a16fc73d0ea6 0x12844bd43038fe6 0xc261328248860b) (w 0x2004125816f0985 0xb8c351430b8b62 0x81c01843178d06 0x81e15082be8063)) (q (w 0x1e4218ec38f0811 0xf40e0438f88ce 0x216403080b50166 0xed41d043b78942) (w 0xf060048b7e8743 0xf0e28c88210549 0xf043c881590549 0x166c392852501b2)))))) (q (q (q (q (q (w 0x50a1ecc5411566 0x56451743df8072 0x297456d43fb8b22 0x29fa200c07504ca) (w 0xb74462440785b6 0x106e5a285348813 0x109e16d818d13d5 0x12e41be82a70025)) (q (w 0x9341e780a3096e 0x1f8434085c3104a 0xfb4305860f0c22 0x10de24a891e854f) (w 0xb1221fc0e311a5 0x118e071844185b6 0x2272232c19109d9 0x11b613180651066))) (q (q (w 0x1f1a11ac34f0469 0x9dc0ec434f8322 0x11be0c7872284ef 0x30a4464806708a5) (w 0x12a45798c6518d2 0x81c2c3846115ce 0x13ac0f78c39043a 0xa5c150896d097a)) (q (w 0x4440808b3b0216 0xb2c448859911d6 0x81e0c7891283df 0x1c94587845386a6) (w 0x1be43c886bf0f0a 0xa841e144818f4e 0xcca1e1c297053e 0x634181433396c6)))) (q (q (q (w 0xc0e50886b50dda 0xcce0c08ae70666 0x31a446484550d11 0x2142c58af318ca) (w 0x224419981ef0902 0x444165810b0202 0x30a20f7c2a111d6 0xa840f784558952)) (q (w 0x7bc25e84e083df 0xac16682a10b32 0x148432841ef91d6 0x279430144838b36) (w 0xca417482e50cde 0x1474121822f0f7a 0x125421083af0b2a 0x190c1ed891f0746))) (q (q (w 0xcd41a883e50c16 0x1864482894b0baa 0x90e23487f902d6 0x1a6406282a903bd) (w 0x1f7c194824900d6 0xc2c23288bb088e 0x16c440086330f7a 0x190c05b822f0c26)) (q (w 0x12d428c822d0c9a 0x12345ad849507a6 0x23243fc84690486 0x1e840e08c6518d2) (w 0x57420e82450a56 0x29644ca42439122 0x12f426e84f510b2 0x9241218af28493))))) (q (q (q (q (w 0x166c19984830786 0x37c14f82a11122 0x4041658b3b059a 0x7bc015801f0222) (w 0x23a4475810b048a 0x90e29486508203 0x44414f82a10b36 0x23ac080808503de)) (q (w 0x2cc11d822c8203 0x9260e68a6883df 0xb2c4488101020e 0x926448824885cb) (w 0xafa174c541101d 0xa3c174866900ca 0x100c2a542bf84b6 0x4cc48380410a2a))) (q (q (w 0x212020c225072a 0x160c020827d057e 0x9240ec84fd15fe 0xb3406f82970542) (w 0xb2c4488101000a 0x272408a404185ca 0x12ac246413388ea 0x43c2558ad88493)) (q (w 0x141508041021f 0xa8408740418202 0x28b2087c101000a 0xafe0428101000a) (w 0x107c0958c1d0945 0xb96448815f02ca 0x14aa06dc4a501b5 0x127c2c98579155e)))) (q (q (q (w 0xd0c1a3887f0b36 0xba60028133092e 0x166c04f84a70229 0x146c0ec86250a56) (w 0x4040028297053e 0xafc08782451122 0xba452d82cb0082 0x43c44882bf048a)) (q (w 0xa7c16681010082 0xc2e2ca82cb0542 0xc2c534850110b1 0xa7c15082e90b0e) (w 0xb2c4488101059a 0x10415f810f048a 0x2ac432d878e857f 0x76417284c6859b))) (q (q (w 0xa5c14f8229009e 0xcbc448810f0202 0x29a2027c2cb0302 0x36c0df42e59122) (w 0x87458282f90266 0x224400282e5039a 0xcb45b1832f065a 0x22440878101053e)) (q (w 0x140453440db8596 0x161c44888591122 0x27c256811485cb 0x13ba08ac0050456) (w 0xb2c08a82e5000a 0xa7c080810f057e 0xba6228837285cb 0xe9417489e907b5))))))) (q (q (q (q (q (q (w 0x27bc17281330686 0xafc4488005022a 0xa7c1658101021e 0x1ef43348af2822b) (w 0x18c03d808b010a 0x40406f82a1022a 0x36c02782bf0082 0xbec5984041821e)) (q (w 0x30940df404f9362 0x239c5b180db0203 0xbdc04f832f065a 0x20dc0ec860702e2) (w 0x155a027c04f052e 0xfbc1e740db890e 0x456075816a821f 0x4ce10982b303b1))) (q (q (w 0x11a40b8c0e70891 0x96415b8a90837f 0xafe2948227158e 0xb2e1f183b507c1) (w 0x1e3c3dc888d0dd9 0xba602082ce85cb 0x23c0bf42f785f6 0xf5c1e980b485f3)) (q (w 0x27145ad81c10d3a 0x2a0430a80e511be 0x2d657988c90b16 0xd2c3ff803717ad) (w 0x18c3508831155a 0x99407287d317da 0x2d43d886bf0df2 0x8e4002852103aa)))) (q (q (q (w 0x2d6634823b047a 0x2d40c0841f0305 0xbe43fc81d30476 0x10412082d10602) (w 0x1aea05ac2a1053e 0x61c0cc86f5167e 0x1940a241838302 0x2cc57983190d3a)) (q (w 0x76c01088f905fa 0x8ec5b382cf1676 0x2b642c48519016a 0x1d7c38487970e96) (w 0x9941a487990696 0x10429480850f56 0x60c3c68297152e 0x20c452d86150dae))) (q (q (w 0x166415087710a42 0x2a3423a845c8307 0x296c54b80410306 0x1e643b885211062) (w 0xa842cc8349052e 0x1034534800a8307 0xd2c23a8a531096 0x127c52c41878b32)) (q (w 0x1040c341998b32 0x3f46084187853e 0x15ac555800517fa 0xa842cc8349052e) (w 0x17cc12f86a085f7 0x1ec43c883090166 0xb3c2c581db0042 0x131c05a823b0306))))) (q (q (q (q (w 0x2142c485190ff2 0x1484294817f0482 0xf5c1e98495078e 0x14249848d089e) (w 0x61c56c87a1083a 0xd240cc82fb0082 0x16641508aa1053e 0x115405ac59b0043)) (q (w 0x7f40a141838902 0x27243d082cf1116 0x61e020809f0602 0x166c1d583d702fd) (w 0x60c25584931512 0x10740208aa1030e 0x7b405a4041853e 0x16644b882c88307))) (q (q (w 0x10445e84f5016a 0x2a841a584bd0306 0x232458782068083 0x12ac04f835315e6) (w 0x60e042879108aa 0x118c168832d0ea5 0x96c2eb85ab058a 0x16520c3c88d02de)) (q (w 0x17f411e8825086e 0xb4416285890f22 0x110c0568519065a 0x1f6440441998e7a) (w 0x1234219891a83fb 0x9f45454207912e 0x163411389a504bf 0x97a14fc52310b2)))) (q (q (q (w 0x148c53885490a2e 0x216427d89c709f6 0x2564464425f9542 0x2bac2b4853e8593) (w 0x13ec57742fb9542 0x1f4217ecaa110b2 0x2dec464864d05b6 0x96c17e84611392)) (q (w 0x273439e82fb0a92 0x127c24a85230f5a 0x684550885909f6 0x1fe43c884a10db6) (w 0xa7c12f42fb8a82 0xb2212fcaa105f6 0xf941df8353027a 0x13f42a4854518ca))) (q (q (w 0x1cf4545827d15fa 0x7b45a78c690f22 0x273c5db8455094e 0x12f42a087f904be) (w 0x279a12fc5231542 0x15ac25484330456 0x164c12f8897176e 0x13c4632429f91ae)) (q (w 0x2d5422486a106a6 0x193432188010c66 0x119c0798189096a 0x7b46348af30e7a) (w 0x1ed422a84a70956 0x2a8442c849504be 0xa7c25086db0f22 0xfa424c425f976e)))))) (q (q (q (q (q (w 0x319214fc59b0ada 0xfa46348ae50306 0xb2612f859b094e 0xa7e164829f0f69) (w 0xb2606788d70549 0xb2424642fb8492 0x188c0f083588593 0xa1c1e7824f01de)) (q (w 0x20043408c35055a 0x12dc32686430b62 0x1cf43b1870d07ca 0xa1e03a8169015a) (w 0x61c63282f3110d 0x20d40c1807504a2 0x2bcc3c88b0f1192 0x129c255809f18d2))) (q (q (w 0xa7c39e859b08aa 0x94612f8085097a 0x319444382f3172d 0x60c03a818f01ca) (w 0x2bcc3c88b0f1192 0x129c255809f18d2 0x60e04284bd08aa 0x97c128825b0b36)) (q (w 0x17543218b7a84a3 0x1e4405682ad08ce 0x12541c78b7a853f 0x13ec23a8a64855b) (w 0x28ec5e442fd8b32 0x12dc23883670d7e 0x1e442cc80ad16f6 0x37c47b82c48617)))) (q (q (q (w 0x5fc0bd8941036a 0x17fc12780630af6 0x1ed4185864d0b62 0x26ec24985e905fa) (w 0x125424f8859093a 0x2a8439e82fb03c2 0x147c63280850f5a 0x166412f85210782)) (q (w 0xbee128802104a2 0xb2417ec02104a1 0x152a185c2510b32 0x163417e828716ea) (w 0x1b6c2c085870ad2 0x11d41bb84fb0f22 0x125424f88590942 0x97c0428aa10616))) (q (q (w 0x9442908c290b32 0x28aa143c2fb15e6 0xcce42c8b9917f2 0xb440f080f31089) (w 0x13ec02085870e7a 0x2a841998343068a 0x2bcc2cc83c1015a 0x31a412f808505f6)) (q (w 0x31942908c29050e 0x28aa199c2510a3e 0x1a242f486bf08fe 0x31a419984610562) (w 0x16640568aa1050e 0xbec579851f18ca 0x21412885211852 0x14328428784be))))) (q (q (q (q (w 0x125414f80fd0563 0xd0c1a2891b0f22 0x1d42cc83c10f5a 0x148461482fb15e6) (w 0x1ed412f808504a2 0x164a07ecc69050e 0x2a8407e8859040e 0x3f612885210b32)) (q (w 0x216444b88a90919 0x20942d38bac853f 0x202c2f980ef01d2 0x1d8c3868043049e) (w 0x10e39e80750f3a 0x203446480e3030d 0x1254021800b06c6 0xbf439e81e10616))) (q (q (w 0xa7c1a183770f22 0x1d414387b501fa 0x30a41e082fb15e6 0x147c29080ad18ca) (w 0x97c04282510b32 0x11cc35040439542 0x99413386bf0ea6 0x3a6446818704b6)) (q (w 0x1afc077cb130021 0xaf41a180e301e6 0x61e52d859481fb 0xd0c07742518686) (w 0x197445c860081df 0x2dec3c887b508c2 0x1eb425e8495055a 0x10c12880430f62)))) (q (q (q (w 0x243c5b84251815a 0x13d43da82df05c6 0x3bc26e88c909c6 0x10c3d88aa1097a) (w 0x31941b282bd015a 0x182c3218c6504a2 0x17540ed81e10faa 0x1ec40b780e90bae)) (q (w 0x2a8402180fd015a 0x3be0f0816081d3 0x296c1528aeb0f69 0x10c3d6848d055a) (w 0x3bc3228007015a 0xaf41a184430bd2 0x1c23c8c6501fa 0x2a8403286a10ffe))) (q (q (w 0x18c03a8c29068a 0x8ec03040fd81d2 0xcc405981bb02c3 0x232405787530a32) (w 0x78407e80111626 0x1ffc01b847918ca 0x1d40328c290d42 0x2a8412280e900c6)) (q (w 0x1c00280430f62 0x2be15e83450686 0x1e650180790659 0x89c1a1806117cd) (w 0x296c03c8a6104a6 0x19c350803704a6 0x166c2948c290756 0x5a41a180050086))))))))) (q (q (q (q (q (q (q (q (w 0x18603180af010a 0x1e646484270ff1 0x14bc12d8a031689 0x2a141f5850b0a66) (w 0x14a461480790f22 0x176444a862b0b36 0x2324071806102de 0x1ec43d68aa11626)) (q (w 0x2141a180ad0086 0xaf400884cd015e 0x1845b08c6480c3 0x21415e84bd0022) (w 0x141214061815e 0x18422180af010a 0xac2030c59b000e 0xf9420d4079800e))) (q (q (w 0x9641f084e104b6 0x2be0f980910a52 0x28dc5f481490229 0x2bc04282651896) (w 0x200444a807906be 0x1b6c32686470c26 0x1c3425e84a1055a 0x1ec43d6879d0ec6)) (q (w 0x1ed463480ad0086 0xd0c02082410ff2 0x1234030873d068a 0x1061a28007083a) (w 0x319403f8ab70d41 0x12f40f98b61005e 0x1e608880430f62 0x282c63281f709b9)))) (q (q (q (w 0x1fe41768079010a 0xe543da82410f22 0x294c464846108ea 0xd8c0888b131096) (w 0x12f4030873d0082 0x2b402187b11542 0x157c4ef40418686 0x5fc047808d0ca2)) (q (w 0x18600380050216 0x1411681d30549 0xafc4724079800e 0x2ca45a180290cda) (w 0x5fc0bd89830ca2 0x18403c808d114e 0x2a841a280410df2 0xa600380050086))) (q (q (w 0xa442c8043030d 0x21642ca40419542 0x1041d38aa10052 0xa6550802910b2) (w 0x127c52d8aeb0549 0x50a020c0090592 0x1afc168847f17a2 0x5fc579843f0bc2)) (q (w 0xf5c0f0879118d2 0x28ac2498c651202 0x33c4188525091a 0x2c1e080c90196) (w 0xa40568aa10082 0x1cf402187b104ca 0x29544044041816a 0x106020859a80c3))))) (q (q (q (q (w 0x2be51786590549 0x2ba064c2651009 0x2be02180b50012 0x290a074c5250781) (w 0x3a40fc83c1019e 0x32463280af0016 0x10416f860b0fc2 0x12f418f80b50e7a)) (q (w 0x2b402187b11542 0x662020c2450052 0x232463481e101ce 0xf64186845918ca) (w 0xcb440e8aa90afa 0x28f4067829b0e7a 0x2c475822d0a32 0xa40208753048a))) (q (q (w 0x16341fd87908193 0x15c114848f158e 0x1043a980c90012 0x18242c940418086) (w 0x2c067848c80af 0x17a064c029015e 0x1114225839d002e 0x190c34086330796)) (q (w 0xd4c1f58adb0816 0x14a46328c29114a 0x1e743b1870d0a4e 0x2b402187b10f5a) (w 0x2c05d8041010a 0x1e4424a8029015e 0x5e0648c690b36 0x5c20c88731149)))) (q (q (q (w 0x2bc0058041010a 0x2a8404c40178052 0x2c3c23740298086 0xa4042809f1192) (w 0x1ec4027873d01e6 0x129c63484550086 0x5c3c884ab15e6 0x21413281828053)) (q (w 0x5c2cc80430f62 0x2e4a020c0290ff2 0x91c062859d182e 0x18cc4fe8a7b00da) (w 0x190c1aa88010bfe 0x12e442e894b0c9a 0x6543ce87630e1a 0x91c163405f81e6))) (q (q (w 0x3cc40085ff13fa 0x31945e28b16815b 0x2a2c1878afd0b0e 0x118425e862f044e) (w 0x119c3da8b0f0876 0x1cf4137826b00be 0xa43fc804103da 0x2bcc02187b107d6)) (q (w 0x31a42cc84550956 0x2b400b8791094e 0x6542538c690b32 0x2bcc3c880290ff2) (w 0x1040f6873d0956 0x9ec59a405f802e 0x89c06c8a8b058e 0xb7403186a10f6a)))))) (q (q (q (q (q (w 0x17fc19489fd16aa 0x166402186131002 0xa43fc819508aa 0x7b439e80f30f22) (w 0x31a42558af30082 0x4fc02f8017094e 0xa43fc819500be 0x12ac579879107d6)) (q (w 0x10c3d8801708aa 0xfac56f8ada802f 0x5c2c587ab0f1a 0x3192014c6670c9a) (w 0x11241a6835309b2 0x4f446486b701ca 0x14542b3891b0b32 0x2a8425e85950b26))) (q (q (w 0xf1c22180170b16 0xa3c4f9404189fa 0xf941f684610d3a 0x13f424a84b7096a) (w 0x18ec00b858b0082 0xecc014878d0c9a 0x1eaa014c0170b16 0x164c4ae849515b6)) (q (w 0x152c144869c8083 0x1eac1f283ed09f6 0x21642c68adb096e 0x25943d54043892a) (w 0x10c2ca850f0a2e 0x162c550878d0082 0x106333864d002e 0x12d435d8461060d)))) (q (q (q (w 0x216427d878d123e 0x273c2b480d9092a 0x162c55080410052 0x12d2014c64d002e) (w 0x17e24a804388ce 0x5c2c585930f1a 0x2be1418548815b 0x1aec1038599013e)) (q (w 0xbb427187ab0d3a 0xf941f583ed092a 0x12e425a85750ae2 0x19341e3844308ce) (w 0x5c2c587af0cf6 0x1934056878d0ab2 0x31600b858b0f5e 0x1d451b40298052))) (q (q (w 0x3964038a2c8193 0x1aec064808505a2 0x1ebc16e873905da 0x162c01486130652) (w 0x5540b140fd802e 0x2d5405080c101e2 0x172a085c98500ce 0x27f406f87390456)) (q (w 0x45600b858b02de 0x16fa09ec0211871 0xa9405d8c1b0b3a 0x89c1d98201027a) (w 0x162c3af87090f2e 0x1cc0368063002e 0x172c0f38a68827b 0x5ac39c80df059e))))) (q (q (q (q (w 0x1a7408a813d12ce 0xb4415480d90216 0x3241948327010a 0xa430988010b8e) (w 0x162c3af87091542 0x9fc5014029802e 0x1d403380850d3a 0x212064c0170b16)) (q (w 0x208417b859b04aa 0xeca085c04f02b2 0x2004042804116ae 0x1ce407989fd0cd2) (w 0x3643c680c90216 0x5c2c580290e9e 0x118445686b68053 0x190c53b84b918ca))) (q (q (w 0x27f42ec85d50c56 0x5c2c5878d0886 0x296c1d680488083 0x1254456859518ca) (w 0x12e456d84610d6e 0x175431a862b0c86 0x1d7c38485d70bb2 0xecc221878d0f56)) (q (w 0x36400b858b044e 0xb4c18c88d48093 0x2ec60d859d0b46 0x1cc0248967054a) (w 0x9ac1d9804100da 0x280c3fc822704de 0x1eac3af87090f2e 0x3cc06c802904b6)))) (q (q (q (w 0x10600b858b0e72 0x1d3c35b84730d39 0x214132872304ce 0x1eac39c80f30082) (w 0x110c3c6802904b6 0x392020c0170b16 0x285c51640498602 0x27541a98c650042)) (q (w 0x2143c680491192 0x1fe4138869d04ca 0x1eac12d80411042 0x8600b858b0052) (w 0xa6131806515f1 0x5e2020c48908ad 0x30d2024c0ff0362 0x1e8c042406d81be))) (q (q (w 0x2c4c01b8be680e7 0x29e44ad84110696 0x32604088e2806f 0x1942072c52105dd) (w 0x1c002836306be 0x1e2085c85908ba 0x2d41f587ab176e 0x30a400b858b0f1a)) (q (w 0x1e64538078822b 0x89c5178bb7158d 0x42a09ec0b5000e 0x30d407186bb08ee) (w 0x1934400813d010a 0x1ce45508115096e 0x1e340d0849f092a 0x5c2c584a10dae))))))) (q (q (q (q (q (q (w 0x194403c8af31852 0x42e05a8005000e 0x12f44cf8bb700e5 0x5c2c580b50e72) (w 0x96c0b0803680e7 0xfac5b78bbd0d3a 0x232416d80730f56 0x42c06f844d0206)) (q (w 0x1944452807915e6 0xc7c05a87391852 0x6845508859093e 0x162c25086d70f1a) (w 0xde0038005002e 0x238c039ca5b0f29 0x2164003849f0217 0xb4433086ba822b))) (q (q (w 0x784131846d080e 0x21434e81c318ca 0x24401180810abe 0x2bcc08a8063003a) (w 0x2d439c8aa100f2 0x68424f8349063e 0x162c25086d70f1a 0x19a200ec037002e)) (q (w 0x2bcc34e80f304c6 0x2440478081010a 0x1b5c3c681a100c6 0x42c00b858b0942) (w 0x1c01b801d18d2 0x216424f80b50e72 0x7600b858b1542 0x2fa40e5822f0459)))) (q (q (q (w 0x3cc13281e1111a 0x22e457987ab18ca 0x1ebc54e89c907f2 0xb6416982dd0d76) (w 0x1c243cb84bd05b6 0x127c05a87390ebe 0x1e340d08aa110b2 0x2ec63484a10dae)) (q (w 0x162c00e874b0016 0x166a01bc085002e 0x17840f08c6501d2 0x162c3c680b50e72) (w 0x1db203cc085002e 0x9941db87ab0a2e 0x1a743ff807904b6 0x2a8457980f3138a))) (q (q (w 0xd2418f80b50e72 0x1d2c0058c69093e 0x21400b858b003a 0x32c0bf4037806e) (w 0x1e4439803680f3 0xde00e874b0016 0xd6c3e187fb0081 0x240406780728083)) (q (w 0x127c1a480410a42 0x32c039404190b2 0xea451e40798a42 0xdc02080790f86) (w 0x2a8442c849f016a 0x22345794037803a 0x1ec04480e511e6 0x784065800b0752))))) (q (q (q (q (w 0x2c6c0428a4f18ca 0x2d439c84bd01be 0x1b5c3c681a10692 0xdc031801d0942) (w 0x162c550885906b6 0xc640a24041802e 0x1a7457987ab0052 0xea403d808901ca)) (q (w 0x1d7c38487971542 0x1b5c3c681a10692 0x78401b80630942 0x5c2c580b50e72) (w 0xa41ea800a8053 0x12f40428a4f18ca 0xd6c01b801d016a 0x21cc0208aa110b2))) (q (q (w 0x2c5318a9e8053 0x7401b80290e96 0x8ac5bf800a8053 0x10601483c0806f) (w 0x12425a84711191 0x17f434e8af3104a 0x17e440a826300ea 0x1e340d084950812)) (q (w 0x78461484a10dae 0x26ec510899f18ca 0x2a8442c800b093e 0xa940e98a2f158e) (w 0xdc04284bd0082 0x2d439c801d0052 0x278201bc0170b16 0x124c01b87af08ea)))) (q (q (q (w 0xacc56389bb1442 0x2c1528a2f03a6 0x127c00e80290082 0x2d400b858b1542) (w 0xb2200ec0b50592 0x14ec2cd4029816a 0xadc19680730b22 0x1d3c05a82b30536)) (q (w 0x162c014849f003a 0x13fc5e14037802e 0x296c1058aab0e42 0x209448f40418b1a) (w 0x232448085fd18d2 0xcb4168830d0582 0x3194042851903c2 0x2a5c52f88b90132))) (q (q (w 0x2a7c06783ab0082 0x12f415280cb0012 0x216424f84950e72 0x604014878d093a) (w 0xdc55080b5042a 0x5c2c5801d0e9e 0xa61f58020803b 0x15b42a0818908fa)) (q (w 0x165425084990dae 0x2bcc2538c6908aa 0x162c00e878d0956 0x31641524037802e) (w 0x127c1dc804191ae 0x241d5404994b6 0x12a446b82a50082 0x21416888748083)))))) (q (q (q (q (q (w 0x20042ff8c350586 0x1b5c0c480ad0c9a 0x11f402084a10b1a 0xdc024852d0a2a) (w 0x1ce4079878d08aa 0x12ac57980170b16 0xde00e84a718d2 0x15b416e86410189)) (q (w 0x31a439c80f308aa 0xdc57887f9094e 0x12ac57980170b16 0x2bb41d94073803a) (w 0x1cc3d7805d09f6 0x2a8402088590b1a 0x145400e80170b16 0x13aa020c0490a2e))) (q (q (w 0x16646378a7112a6 0xa43d54049894e 0x127415b84990092 0xa62ca859110b2) (w 0x2a8401b8af10082 0x2bcc2538c6908aa 0x162c00e878d0956 0x2a840144037802e)) (q (w 0x1e342538c6908aa 0x162c01b804f15e2 0x742558af3002e 0x10611380848053) (w 0x8447780fd04ca 0x31a422a87ab07d6 0x2bc43fc878d094e 0x5c2c58037009e)))) (q (q (q (w 0x8600e84ab15e6 0x1aec06f8b73013d 0x2bc43c689d510ba 0xd4c2558af3009e) (w 0x145c1d9893118ca 0xdc00b858b0052 0x31a422a8021097a 0x212024c01d094e)) (q (w 0x8844d782cf00da 0x1241f28549042e 0x3f4233880104b6 0x11542cc87af018a) (w 0x1fe43c684a718d2 0x2bcc01b804f15e2 0x145c1d9801d0956 0x5c2c580290042))) (q (q (w 0xba410888928093 0x57417f8aff0696 0x145428b83b30092 0x5c2c58aa10042) (w 0xa401b801d0b32 0x121200bc037052e 0x258c00b401d894e 0xa6254811a8043)) (q (w 0x155a01bc4a70fed 0x12ac24740498aba 0x1762588822809f 0x2502036c4a91221) (w 0x12ac51a4073895e 0x23e255849280f3 0x13a204cc4b105f1 0x6c45d440ad8012))))) (q (q (q (q (w 0x2ee0c68406816b 0x25a062c52503c5 0x6542004097897e 0x3a603482a68197) (w 0x2dba07ec4710269 0x67c074410b8322 0xc02389fc81d3 0x14a40488986822b)) (q (w 0x4d607d8aba8237 0x18ec2ff80e71379 0x4fe255889e827b 0x7840a1c4e51169) (w 0x5262338672828b 0x1b8a0aac4a910e5 0x3cc5cf4159919a 0x5863fe87e482bb))) (q (q (w 0x1c7a0b1c25b1769 0x6e410a417f8a52 0x105c54941839436 0x636026841e830f) (w 0x64643d85eb0d69 0x66637683f10df5 0x131a0dcc8531869 0x1bea0b2c18102ca)) (q (w 0xb743d9415982b2 0x196a0e5c73b0ea2 0x1ad20f1c3cd150a 0x166456940bb8176) (w 0x8742a141e784f6 0x2ec39841ed8a8e 0x7ce5aa86968177 0x9f413b41f79702)))) (q (q (q (w 0x806294808483f3 0x205416e88391311 0x17f41a68b9c840f 0x84645987728417) (w 0x85e39b80f30de5 0x1ae211dc83710b1 0x1424223873701ce 0x1d1c0ce86968487)) (q (w 0x1d0a082c1050da2 0x85a0cec75107d6 0x111c2228a7b158a 0x1dda10bc4450532) (w 0x14cc1f5876f15ba 0x3d407688b0848f 0x9ec54a40ed85c2 0xc1426340f584ea))) (q (q (w 0xa8c56a859905ea 0x3d607a8181002e 0x60407a8b2d0605 0x21ec37640f5839e) (w 0x94e59c801684a3 0xa5207ac0f50de2 0x2d6406a425589ca 0x97e2ae892081ab)) (q (w 0xc52135c28d0bd9 0x97c0ec426f8482 0x9f6132853284ef 0x4ee0c080790275) (w 0x5a10ac29d0429 0x200c29a427f853a 0x198a141c3810706 0x6843564287894e)))))))) (q (q (q (q (q (w 0x1762144c6a50d6a 0x2d541f6806705e2 0x3e4081800a851f 0x18bc2d8824e852b) (w 0x2ba214bc79f03c2 0x67e122819f0f76 0x1d440cf8a3b0d1d 0x198c0ce84950d92)) (q (w 0x12ac3a3804f14fa 0xa8c1cd83c700c6 0x219c3aa419f802e 0x190c25a804308c2) (w 0x27f454185d505a2 0x1d3214dc6e5098e 0x18c37e8297033e 0x214347810510da))) (q (q (w 0x128414d8a9b00ee 0x1d142c984950e8e 0xa842a988fb0e52 0xa6e02a800900c6) (w 0x203a14fc4a70afd 0x2aa151c1811336 0x2b4c40840ab8aba 0x89c00b827f03b2)) (q (w 0x2e444cd42a58456 0xa8400b42a78956 0x98c0328a368553 0x7be28c81ee855b) (w 0x1bda158c4670889 0x17da15fc69f00ca 0x105c00b42c98046 0xb7e29088da859f)))) (q (q (q (w 0x148410284b303d9 0xe41cc41d183a2 0x99434541ed86be 0xba64bc800a85c3) (w 0x7d652b81f51749 0xcaa176c07702ed 0x6b417642ef81fe 0x1ad445a8792835b)) (q (w 0x21ac0b942ed8e62 0x143c0ee417384ce 0xae615c815e83bb 0x1122178c5a10b6d) (w 0x25fa17ac35308ce 0x124c246839b092a 0xbe617182c485ef 0x12e20b8c46b02e1))) (q (q (w 0x12e204ec125013a 0x18d432184490e3a 0x5ea17dc5d70baa 0x4540b5418d831a) (w 0xbf61208b70822b 0xbfe35a84ab107d 0xc064a78a450015 0x299c0d6430592ee)) (q (w 0x23c40618626835b 0x2c066866c8187 0x68c06181ad054e 0x1ad441f818102f2) (w 0xc1418f828905fe 0x68c41f828905fe 0x30e35a8181063e 0x164c15d828b10d1))))) (w 0x6042508a010662 0x1ad40c083050d4e 0x68e25380c30d5a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19948530528354027813552134),(7,239478555724302879372056982676053456799775627191435274),(8,14362787926),(9,1188999232510689289),(11,242),(12,827042477460455760500823244872),(14,9150553451042148909206),(16,2040028),(18,86444911428887246354432014),(20,132505043869835),(22,73450766869706963005391022),(24,9740205157030922625030),(27,133605428486346),(32,1417262),(33,12987052816778924843040),(36,136905506963666),(39,14765605023),(43,16644800723),(46,113811198836895),(47,12987503189936136970272),(48,34154552733074675284099104),(54,113810125013131),(57,968361341327909006),(60,1310879),(66,1425454),(71,14094516383),(75,277330306866150144393750085666),(76,113810125013127),(78,58491711129412286931137541286043762705),(79,14966702233),(82,136905507078316),(83,194067560849430),(85,75264598415572714405855416),(86,122059616346259),(87,8892402627796626956433),(90,999895335215243409),(92,4464359781411483492366),(93,55011733035045336729772046),(94,708186330525489717430808944659),(97,83567246057496),(98,74962367014717750265897110),(99,534854176828936409132123234440),(100,8892330556458223673479),(101,34155733486838174628306975),(106,7626800098753644282063944331755574),(108,16712073397),(109,1099011914909606109),(112,113647623771502378138214455),(114,72846193346994698733568198),(116,53337301812014360908795231627752177681),(118,164713282704414588596787910232872816140298),(119,1896072071663181846),(122,788216805939486750),(123,170434436202551),(126,164715609380834053906844411840907626881046),(128,9150368775416390549648),(130,105563586428961),(131,1121528809910419486),(133,34155069282441684479819793),(135,12322933991431280402446),(137,549710667370013839713662861458),(138,389297484450782980684600217586529355317254),(139,963870386419859607),(141,932341891634372743),(147,995414829023428760),(153,125356742115495),(154,999895335215243399),(155,8356949515742184425547805761994777),(156,66496823744057455198421126),(157,105563586043937),(158,1544801198480482329),(159,87421711753366),(161,36574175471421784959795225),(162,36574175471421784959868953),(164,36574286124867380379582496),(165,589329282578638968977779466382),(166,4206235996806088712202),(167,118211661447348),(170,1695919),(172,9150449851754554531870),(174,103366957998188231465033759),(176,66495384627767990056058912),(177,1071952929722081295),(178,990897481742123041),(179,16174997711),(184,12618117929805699014681),(185,279803768724034196522601160718),(191,14430101679),(193,125357278863513),(194,86871888756769),(195,133606703595735),(197,1072082975572320985181528924174),(198,549699785008265762617745883275),(200,711654513232322591),(204,106394622422767248118890521),(206,8855365002463449587776),(207,571986332455895862825875669039),(209,7932807100409219129368),(213,111234162421333863025606673),(215,122058743996573),(219,12987016787981637378080),(220,23878314290927109606203414),(223,12618009843414642122777),(228,15906488523),(229,9150666030035837517881),(232,1094507216441565353),(235,106113543676046),(238,958573),(239,2089335797133173826439968242941962),(241,100952906644960378473758734),(242,10847144907794660253719),(243,1004398935513636999),(246,70125667467950870095929479),(247,7674629240722459541640),(249,86443509197128211426959382),(250,74962256325246109491781767),(251,86443509197128211359801366),(252,1085492866602901679),(253,1035929631336022183),(254,299616552525263421529146122272),(256,16040714286),(257,990891434562527385),(258,16309387477),(259,8117112376369988689958),(260,7896026214348925165720),(261,1400728891425480726),(262,62870046285209169762017416),(264,8855473096552094556231),(266,133605965176992),(267,846820507706706249576388157522),(273,106114483216529),(280,7870367244415686452791706793541649),(281,133606770385068),(282,33615875857147258226051416261281351975910085296162),(285,1810632),(288,1581239),(289,846820506821127387566534443087),(291,911198830801286066893874798640),(292,14765670559),(296,711654513232322590),(297,15302254760),(298,299615645461887276137289482254),(303,136905506881705),(308,589328375662908828270603133070),(309,1085494517749522601),(310,1117025764602486956),(311,1116998822540869784),(315,9187573048775630291116),(318,13577312604387119996975),(319,181),(321,279801350429790208583092281358),(323,16175128791),(327,255044967754003262176997064721),(329,990887036516016273),(330,118207768879242),(331,3894477685846264960176948001251342),(332,8486430102296889712670),(333,8966067984906931232832),(335,133605092352135),(337,105562781106209),(338,1071982067452338321),(339,10738720903),(340,183),(341,14093623371),(342,1950094375933698065),(344,12618117935304398225478),(348,833265447604560012),(351,8855148803294063091727),(356,8781650092566124880007),(357,8781650092016235233422),(358,131955220938833),(359,1761491),(362,12986944724889504055321),(367,1974479),(368,279805884528870633537433624608),(370,39880369404051088863440824376135696398),(372,720663361352769670),(373,11806461178465904492561),(374,74960116115554163516694566),(375,999917327729549465),(376,9777071615334374522886),(377,1071983720074371111),(378,103367622153040725921095702),(379,67103131058016026829783054),(380,11437526291493953937430),(381,47690882111977470631171091330083586070),(382,1117026864114180248),(384,8191322730618527293578),(385,105563720712225),(386,8191322730618527391889),(388,1360149214235320358),(394,9150454355355659141272),(395,9150269686871960772624),(398,1080983221607956624),(400,14965915678),(401,53198639728292136364368008),(416,14794739153262386675778),(423,34155069282443883503075345),(427,12027736546106405347334),(430,1040450824827379878),(432,73450766964290252902662348),(439,122608969900166),(440,616567892525618061064776859854),(445,71939498815632946306007182),(464,7564079388915934544008),(477,1121529913046376658),(480,14899855507),(482,1932165742687092768),(493,936862535504150670),(494,1085495067505451184),(495,65289410679054060817121415),(499,702645114417979425),(505,11843201539279130247199),(506,54408008319310178454085665),(516,4464404830053281873952),(519,69823805015486530030190735),(521,133605831139541),(532,10588822942266880737311),(540,1360149213027229713),(542,2398324453952576544793),(544,11437274089914821189654),(553,255044967790932804961032200217),(570,1121521666105204940),(571,1026940026482163865),(581,1121529913180627159),(589,30226576963107594317611036),(601,1085492868750647503),(605,1884387),(609,8855148803289835233310),(611,105563720744993),(613,16174932127),(615,29319698112926091990794254),(619,16309362903),(621,5030631862748276263157399928823974),(629,125356406612136),(635,108202698242195238399959087),(642,111225640025575111036100625),(652,11879694474),(672,16712081601),(679,111225344855148633803726895),(685,968389382498336903),(708,1089993169977065644),(715,134156526518476),(718,14351864145614343323654),(719,71939572769261121202143404),(720,14499438098204019736582),(722,14942159955973048975366),(724,113643491624268673533354039),(725,3449143),(726,34155991687204313848217632),(727,3514655),(728,3547439),(729,227052909682710),(732,2203913),(736,3350797),(738,3514641),(739,3547409),(742,3514649),(743,3547417),(744,9150512907648506642489),(745,188022327369750),(746,3383583),(749,1116998272918749241),(750,279803768576604373966018437152),(751,26296165934664915385311246),(753,14499591248083033849922),(754,10884029392041627942946),(758,1085494517749383337),(760,3481903),(767,3547447),(772,16645005523),(777,3547457),(779,3579064710499651502097),(782,7896026202252887867535),(783,15052993570294320398402),(789,3481935),(790,3514703),(792,927847086824210465),(793,3383639),(794,3449175),(796,3514711),(798,1085492868750647441),(799,1990869),(804,279807093454708262015361998880),(805,614091106047866530116337795272),(807,36573843430029008950460454),(809,3481959),(817,16175128798),(818,1589814654229102662),(820,1771099117852869967886),(821,819741997224173593),(822,14899888285),(825,36574286124867380446691360),(826,100949475365900790123339790),(831,299615645461891771489036132384),(832,3383631),(834,16040878287),(852,34156139369260888915304480),(866,6715326495144419672203),(878,136905506963679),(907,1094493471136932041),(909,12987052816778589241376),(912,1085492867475341489),(913,279803768576604364068803043350),(954,1860035030454681622),(964,34155991763778151293124625),(978,8855473083357954695207),(987,133605160050886),(990,1080969473349263407),(991,12322934001327489499206),(992,125359158403281),(994,1360113478899326993),(997,1117019159009239136),(999,7464540800160039567491540285898769),(1001,19647110820264355939139598),(1002,3449209),(1006,1117012018828288152),(1008,3383599),(1010,36574286124865180886564896),(1011,12986944725439260139551),(1012,13872496542763753201752),(1013,1292586425275514912),(1014,1121530461996646552),(1015,3088695),(1016,36574286196931022469922886),(1018,614090803816416130059610947782),(1021,589328375662890811123247399054),(1023,1026937277300465809),(1024,3547423),(1026,1360143716006101039),(1028,11806425149669892284448),(1029,1734165097308804530190),(1031,105563720646689),(1032,16308584582),(1033,569517102945257196904988704902),(1034,1396182409300860966),(1036,1771099117852870000654),(1037,10551974489564368805902),(1038,1999021),(1039,1026926830329102489),(1042,3514721),(1043,279803768724178326555694850080),(1045,2951834876849242365966),(1046,1292586425543950368),(1047,120959232483488),(1048,1695949),(1050,963870386419859479),(1051,229),(1052,3383607),(1053,36574286156372784414244886),(1054,123314123386407213708361757),(1057,188570002710550),(1059,12147835014),(1060,2810143),(1062,3088727),(1063,3209985700643312230426),(1065,157783609884694),(1068,15302631624),(1069,1117010367546597430),(1070,29319698144468883111936022),(1072,106115288629401),(1073,999895335282401419),(1078,7084265876919165763648),(1079,999895335215218827),(1080,113811198828694),(1081,14899863727),(1084,29319698112943136232964110),(1085,711654513232846881),(1086,136905507012824),(1088,12081004712),(1089,1085494517078286505),(1090,2941271),(1091,26599578080260235488075790),(1092,14832697501),(1093,14228357269),(1094,14508844000472858901004302),(1098,3481969),(1100,8523395675534191083655),(1104,118208171581593),(1105,1116998273120780461),(1106,122059885232266),(1107,14429839519),(1109,118208171532426),(1114,4464580488031405129753),(1115,1116976274834137143),(1117,188030850195478),(1118,1892559),(1119,13872496542762075086873),(1120,13208332681418425950255),(1127,1026942774925672648),(1128,113260436381843),(1129,34154552728566676603478038),(1130,2398346976349900767254),(1131,1802421),(1132,113652014096591921078534176),(1136,1080995317645164591),(1142,684599925757370391),(1143,1117025764602445996),(1146,8855301948225745174700),(1149,16309215434),(1150,3449191),(1151,999917328870465671),(1152,68916963067816319242567830),(1153,9150512881256066572303),(1156,118211392823431),(1157,247724370938871830),(1158,9187577558973267247304),(1162,133605160050823),(1163,12987016787981636993041),(1164,1094496769738989718),(1166,133605831196885),(1169,999917328870744214),(1170,2398328961401165709334),(1171,6715263390866586460175),(1172,6715398548333900587023),(1175,14899888333),(1178,2066283051829241757710),(1179,12618009843415447429145),(1180,34155733486843123370377286),(1185,29319698112943136233275424),(1186,3247018808627127836694),(1187,2066283051829241790486),(1188,26599578134303431016497166),(1189,29319698112917294823981078),(1191,8191322730618527293575),(1192,106114483200145),(1194,299610809352780439751368302624),(1200,238047958712342),(1203,10551929453568162258970),(1204,1085462078800461854),(1205,13208413754460270772294),(1207,67102835910115246060339222),(1209,616567892931446430686386995406),(1212,87971601719435),(1214,1508759207657734176),(1216,1396163716999208991),(1219,8781442908838773768327),(1220,1855604000876593208),(1221,1544855626588028984),(1224,5821648315285725622554399351242777),(1225,999887088877944855),(1226,1121521666306441416),(1228,999917328870269063),(1229,10738720910),(1230,11806353092076122865689),(1232,132504104468625),(1233,1998941),(1234,1085498367919333552),(1235,7600923328665922953231),(1236,1585381974309830744),(1237,1040456873080971463),(1238,106114416091289),(1241,1071983720075436198),(1242,14765629643),(1243,13624524972),(1247,289712427268365146958739079202),(1248,134156593627341),(1249,16309215371),(1250,2398328957001978265617),(1252,1121521666105114777),(1253,12322861933837510909966),(1256,1949911),(1259,100949106403997718168084494),(1260,106113610752145),(1261,8855473062466562695215),(1262,9187573055923261432008),(1269,2066283051829241782286),(1270,113809252556943),(1272,11745247366),(1274,918831641232777354),(1275,136355281338579),(1278,10551929453568162258958),(1279,999917325447708807),(1282,134156727894231),(1283,819690869933482013),(1284,1116998272919207993),(1286,819684821210210321),(1287,819740897712545809),(1289,255041945181199821217651351566),(1290,819754099772031030),(1292,105563317993505),(1294,106114483224721),(1295,869295894964723857),(1297,869296444452053046),(1299,1040456872476926151),(1301,125359225454792),(1303,134706416238738),(1304,534854175943384603354314457224),(1305,4827785482278861670450123736801302),(1307,238047489024014),(1308,133605965357206),(1309,87420973490319),(1310,10134569094),(1311,1026942774858563784),(1312,1071982069532934286),(1314,118208238706835),(1315,133605831139509),(1316,1049465171377447046),(1317,207261700382742),(1318,10738704524),(1323,1071983720074961031),(1326,194067023912974),(1328,14899822749),(1331,963870386017198219),(1333,1035927976296177703),(1334,1094500068676436168),(1335,1035947225669755014),(1338,927828394320977935),(1341,12617969311018801094687),(1345,3209985700643312230414),(1347,16376365165),(1352,1026926829993599151),(1356,864790096045736000),(1357,96217938935951),(1361,8486466157489234174016),(1365,16376520842),(1369,15503966383),(1372,7084369463005371957271),(1374,10738704532),(1376,16175194339),(1377,16712098028),(1379,16376529068),(1381,1121502421430042769),(1382,100949106403997718168330257),(1385,8781442908838773792903),(1392,1085497268139065425),(1395,86871620321313),(1402,16376430792),(1405,1121502422235340957),(1408,9150404799260976144438),(1409,1117024664621293736),(1411,136349643120727),(1412,136353804386393),(1413,5829855740962542395422),(1414,7896134288640320413774),(1418,9187347845151808798750),(1420,16926990787607296603275286),(1421,11745288326),(1422,8855364996965891448886),(1423,7121262966551994310710),(1425,7600878300365559554063),(1426,121508249124892),(1427,9150454355355390812312),(1428,87421443301514),(1429,119311374590104),(1432,12953518253),(1433,8486322008206566809616),(1435,1949855),(1436,133605965029544),(1438,136905507012792),(1440,106115221414045),(1443,16308887686),(1444,95668048896141),(1446,16174653557),(1447,16175038637),(1448,124806650757288),(1450,10551893412126692392977),(1452,9150548930945954291766),(1454,1121523314097250473),(1455,123615100178952994481725446),(1460,86441110935733452277014553),(1467,8486430115490425069607),(1473,98967590600800),(1475,9150620988537844391975),(1477,133606300901577),(1478,133605092892873),(1479,12322780866295170981919),(1481,11437373169657520111647),(1482,106114684543121),(1485,122601989398551),(1488,529900603209179365515435704334),(1491,8523395675534191108231),(1495,569517102317950776764696625166),(1499,16175055023),(1503,450657932477955240279440293902),(1507,1121521664494346412),(1509,9150404794861318774800),(1513,14765465781),(1516,1085495067438227601),(1517,136902151151776),(1520,10671538318),(1521,1801504180029521972),(1526,1771099117852869967889),(1529,106692167985821077882535953),(1530,7969822186296535220247),(1533,1071971074416623758),(1538,788210208870621318),(1540,11806208971389213605905),(1541,8781582520977380917383),(1543,62871559003796005113151628),(1545,108202661326189092844003375),(1551,977398780709625999),(1553,871584749912597875665628561425),(1557,3210026235790281146393),(1562,10551893420373096783894),(1563,86441406191725022686732313),(1566,11678351507),(1572,1000285777286429105597358293021),(1574,1085492866602901649),(1589,238047489024038),(1592,122607760752670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b6005804d1499 0x2b9c1538a4503ae 0x60406186ad0346 0x75e4bc83008347) (w 0x129c0d1887b07ce 0x6aa0d1c6b50302 0x20420d5c65f0c86 0x1f943984289811a)) (q (w 0x2b1c39d855907de 0x60419682d10482 0xd4c5d742bb8662 0x1a3415d8883110e) (w 0x2f1c4f58b010e7e 0x27440088bbf106e 0xcb416883310302 0x137c14c42bb8482))) (q (q (w 0xb0c2fe86390892 0xaec37d86e308d6 0x302c0138ba1177e 0x2ce4408822115a6) (w 0x604168806304ae 0x2f1c008822b0662 0x20d41968837044e 0x4ca12bc9d10482)) (q (w 0xa2412b4133906e 0x89c115813304b2 0x19c3964133865a 0x182445242578d1a) (w 0x1664563855d0456 0xa2611385230a52 0xa2411388610265 0x8cc4404133865a)))) (q (q (q (w 0x4cc140827904e6 0x15745934133802e 0x8ce120881d0472 0x5c41b81b30429) (w 0x1a8c0c987928473 0x20dc10a42738df6 0x1945414215802e 0x1cc434b86ed04f3)) (q (w 0x8f42ca84950292 0x8e409980850022 0xb4410a81bd0302 0x156440e423d8482) (w 0x9e4351423d847a 0xc3411e873f0df6 0x904042801105a2 0x6f40c082390266))) (q (q (w 0x308c3c94215842a 0x85459842398d46 0x29410ac0170466 0x150456340a58a82) (w 0x8cc61e8a2e8467 0x29410a81330482 0x2ccc0a1869a8467 0xafc03286830d46)) (q (w 0x1bca13cc669047b 0x1b8c37b86fb028a 0xb445c942818d4e 0x175c19681e10b56) (w 0x9e40b7825b13b6 0x8f61208281047a 0xc5213cc1e11015 0x904144c32f0566))))) (q (q (q (q (w 0x2ddc0a142bb8466 0x1cb43b787770d62 0xadc56341438ee6 0xbb215fc215056f) (w 0x29ac3c5878f09ca 0x26dc24942ed8f26 0x4cc10a8ac70c12 0x12a40a142ff8466)) (q (w 0xb4449a80750603 0xa0411e828b065a 0x1c8c180423d8482 0x2c2417f823d0e76) (w 0xafc44082bb0302 0xa0441a82ed042a 0x441198133010a 0xea4116423d8482))) (q (q (w 0x604584821512de 0x4cc04282ed0576 0x12c412080110466 0x1b41164281847a) (w 0x1af4073873a857f 0x1a0c28286b885ff 0x141434643018d82 0xc04073873f0e6e)) (q (w 0xa0406f82be860f 0xa0611e8133042a 0x91a183c30705fd 0x1ea44ed88bf03ba) (w 0x8441a983010e6e 0x22543ea830710ba 0xb3425c86470c8a 0x8f40da82810286)))) (q (q (q (w 0x904008808505da 0x8cc15d81811612 0xafc35841438266 0x190c3408acd03bb) (w 0x37c0c082150972 0x1ae441a81b50d06 0x8cc58482bb010a 0x84609982410022)) (q (w 0x1a0c10883ed03b9 0x6d406f8133042a 0x77615d8241106a 0xfb4108c2bf0e59) (w 0x8f60998241042a 0x190c3408acd0421 0x1cdc346823d0972 0x60410a81dd01ce))) (q (q (w 0x441198b09010a 0x20d40da80df0266 0x1cc20eec2bb0482 0x90400881dd11da) (w 0x16dc018880483bb 0x9e402380650b42 0x1da426586ed1632 0x2fc1be801506a6)) (q (w 0x48c0928449088e 0x17f42f885cd0c72 0x1ad417182c50bf6 0x1e2c383875b0e62) (w 0x2140c0879314d6 0x8cc58482bb0286 0x77409982410022 0x2fe16f81428063)))))) (q (q (q (q (q (w 0xcb411082b31101 0x12d2108c29117b2 0x17f45af8825107a 0x1b3427382c51632) (w 0x6ec45a82e300e2 0x1d5c381876b04f2 0x2ddc349876f0eee 0x2140c080bf0dd2)) (q (w 0x441198b090576 0xc40ee81330482 0x209404e824c80e3 0x17ec2fe85f10b9a) (w 0x9e44b482e3058a 0x26c25c409d83c2 0x17f42e68825024a 0x1944b482e3058a))) (q (q (w 0x2e204dc1e1013a 0x26c37987a900ca 0x2140c0821500e2 0x8cc58482bb0286) (w 0x1c601881dd0266 0x1ea403a82e31269 0x25a204dc0850de6 0x17fc5b482c505c6)) (q (w 0xd4c224863b1002 0x854038809b03c2 0xaec0a180850302 0x90400882331612) (w 0xc5a038c1dd0266 0x17fc31582c5159a 0xd4c224863b0c6e 0x132c3bb409b83c2)))) (q (q (q (w 0x23643bb409d85c6 0x20e441286710996 0x26c04e82c50bfa 0x50c042818103c2) (w 0x90400882331612 0x6d401881dd0266 0x12e204ec2bb00e2 0x132c3b783ed014e)) (q (w 0x2743d4869b05c6 0x50c0c08071036a 0x7741198b090576 0x132c35840718062) (w 0xc40ee81b50136 0x50c04280710d72 0x441198b090576 0x1a0a04dc1330482))) (q (q (w 0x1d403286b10422 0x1ae404d86a704f2 0x2140c0821500e2 0x77409982bb0286) (w 0x2fc229872c80e3 0x4458480850dc6 0x1aac11980310266 0x26e12080710e6e)) (q (w 0x2761a983ed10b9 0x1a3404e84cb0e59 0x1c439b809b036a 0x6040a181dd0062) (w 0x8cc0088b090576 0xadc47740318482 0x1cb445e803080e3 0x1824047409b8482))))) (q (q (q (q (w 0x31c41cd8663158e 0x12e432186811396 0x8540b4873107da 0x8cc0088b010062) (w 0x4cc120871100d2 0x1cc204ec1810136 0x1cc205cc3c90972 0x18ac32180b91396)) (q (w 0x2d5444385d90baa 0x60404e88350dc6 0x1aac11980111602 0x4cc120871100d2) (w 0x90434682890136 0xa74038409d8466 0x8cc10a83151342 0x2202038c09d0482))) (q (q (w 0xcb41f282b304d6 0x1cec32182910972 0x1b8c61a87230baa 0x6040da8731106a) (w 0x1c4404d809d00e2 0x4cc12080111602 0x1c60188233042a 0x18e4224834d09bd)) (q (w 0x26e28f82c30bfa 0x1544161820b09b9 0x26c1688ac704da 0xcb416882130442) (w 0x9fc440409d8516 0x6d45848835013a 0x44119803100e2 0x40204ec2150482)))) (q (q (q (w 0x2e6119809d0266 0xa7405c84ab0b11 0x26a05cc2150266 0x13cc19682d10426) (w 0x4405c8881051a 0xc40388241042a 0x2cda038c2331612 0x90403888350a3e)) (q (w 0x29d426740718062 0x82437086ed0986 0x4cc58488bd059a 0x6040188241042a) (w 0xc60388233013a 0x27401881690201 0xc615d82330266 0x1a5c079806505c9))) (q (q (w 0x6aa038c73114d6 0x242a04dc4390fc2 0x19a453a85251666 0x1cc204ec68d01e6) (w 0x2fb4079873b0136 0x1bca04dc241013a 0x92c4028a750a4a 0x1bdc37681ab0fc2)) (q (w 0x90404d86e30d0e 0x26e12d80850b36 0x26c390829d0b11 0x6040de81b3013e) (w 0xc4430832d065e 0x4441b8133042a 0x20e42e440318482 0x29d429083e08137))))))) (q (q (q (q (q (q (w 0x12a4515409d80c6 0x2fe1488a1e8173 0x2d52080c0670ce9 0x12ac452414390a6) (w 0x2c04980cf0357 0xc2043c087011a 0x204400b4093894e 0x240dac007019f)) (q (w 0x1fe03f8c048377 0x105c04a80550925 0x2562538017053e 0x21c0dd807f0062) (w 0x6ec03f809483bb 0x15541554095810e 0x190c20789cb096e 0x17543d481db0c56))) (q (q (w 0x27f414781430bb2 0x18c150873f01e6 0x1ddc3c983ed0f0e 0x82613986a30df6) (w 0xd3c0808235021d 0x2edc3d983ef04e2 0xb6416988950c56 0x3cc4fe8a830bb2)) (q (w 0x1ddc38782a10e7e 0x2543c380170412 0x1a8c13981dd0eaa 0x1bec03181bb00fe) (w 0x244067407f810e 0x2bd203fc07f0116 0xc4410984df0712 0x21e2c18599013e)))) (q (q (q (w 0x7ac5ae8c1f06f5 0x22c40e8b508117 0x16642c180a5010e 0x1314150827f094e) (w 0x21e25486dd0aa2 0x22e27a84c515e9 0x21e36e8551010e 0x160204ac1530299)) (q (w 0x1b742a880870116 0x21c25d86dc810f 0x9ec13a81d8810f 0xfb44168b548117) (w 0x40658586fa814b 0x5a087c557002d 0x155400b414d8aa2 0x7762ae801682a7))) (q (q (w 0x5a104c563002d 0x154c00b420b882a 0x85647d80168423 0x5a110c91d002d) (w 0x81400b42338826 0x8d63db8016840b 0x5a11ec48b002d 0x1c5c00b424793ba)) (q (w 0x9ae31f80168497 0x5a136ca47002d 0x245400b427394da 0xa06502801684eb) (w 0x5a144cac3002d 0x270c00b4291967a 0xa8626b8016853b 0x5a155cb8d002d))))) (q (q (q (q (w 0x2e2c00b42b79472 0x31606280168577 0x5a01bc037002d 0x12400b42bf86c2) (w 0xb4e43e80168093 0x5a016c02d002d 0x61c00b40db81b6 0xb662a68016830f)) (q (w 0x5a172c3bb002d 0x9dc00b4301968e 0x97e12f801684ef 0x5a0e8c1d1002d) (w 0xa6c00b40ab8156 0xc1e48c80168537 0x5a14fc29f002d 0x2f2c3474017810e))) (q (q (w 0xc2e16788a4810f 0x250a04dc09b0245 0x2ca40bc430d87d6 0xc560188728861f) (w 0xc5e3468a1d1359 0xab439687ff0d19 0x12e4394864d0196 0xaac0c4803110b6)) (q (w 0x127425088590d8e 0x32e24a83e50e6a 0x53c12d82b30659 0x1ca401887c508b6) (w 0x1a345aa82ad01be 0x1cd41fe863d0e5a 0xab640085b1070e 0x193415680cb0e75)))) (q (q (q (w 0x21643638189096e 0x1b8c1f2849d0942 0x32e39a87c1092a 0x1ca436383170d55) (w 0x6540c4818f0326 0xe4416942ad8302 0x1cd43e080cb10b2 0x11a43f540cb8e62)) (q (w 0xb3c24642b3986e 0x1b1c0cd8730862f 0x1cc40cd8b24863f 0x288c197419b8d56) (w 0x283434643278446 0x66e0cd8181064e 0x1b8a0c4c1890e61 0x281c39481890336))) (q (q (w 0x16c594419b964a 0x1b8a0bbc1770162 0x4e2156c731055a 0x5ec054807700fa) (w 0x1dc18740a982ee 0x80c50a40a98152 0x2ca201dc03b0526 0x80c0ba808b0646)) (q (w 0xec054809f0106 0x1cd40cd8181055a 0x1ca419386e28077 0xec3638a070312) (w 0xc7c355403b8302 0x2f4c58f40838076 0x1cc2054cb41172a 0x66c0548729034e)))))) (q (q (q (q (q (w 0x19ac041803b0d56 0x288a01dc03b0d56 0x1cc40d286ab105e 0x1a340cd81811682) (w 0x1cc2041c2ad0076 0x1a3404187290352 0xec3468a0f0076 0x20e205810e8077)) (q (w 0x7540e681d309d5 0xfb41318a128153 0x43e3bb86a31206 0x1b044458bf5058d) (w 0x19542ff8639037e 0xe4c1cb84f70cae 0x43c202854b09c6 0xd4c15e83130eaa))) (q (q (w 0x1ea45c380310eee 0x7340e987930e4e 0x148c29082bd0022 0x43e28b89a50a3e) (w 0x14342718ae10795 0x18ac3298c1309a6 0x1e2c1a982c10bf6 0x176c3c6876914d6)) (q (w 0x26a42a54139857a 0x193c2fe84e3104a 0x93a0bac2dd102a 0xb5c16380ed00de) (w 0x19340a485b10bfe 0x4ec2c880430ab2 0x5d43a487410e02 0x119c2508495045e)))) (q (q (q (w 0x2694291808503c2 0xd4c0ea88590a2e 0x3b65a6814880df 0x3b209dc5d10c62) (w 0x1b543a682dd0342 0x21409c813b00de 0x148c28f810f0062 0x4405489a50a42)) (q (w 0x125428b8205057a 0x1be0ea88590942 0xaec15584eb0a95 0x7340e9885900de) (w 0x145c2ca851703aa 0xc2037c5170512 0x79416040a9914e 0xd40a340ed8586))) (q (q (w 0x5a40c8410f903e 0x4ee25783048273 0x20aa0a4c4af03ad 0x4414b874d033e) (w 0x14b43de8063053e 0x1a3c1f78a9b0e26 0xaa4394886d00fa 0x15414d808e82eb)) (q (w 0x1462047c1750016 0x28241968a91053a 0x1cfc398867305a2 0xec230847708ea) (w 0x1cd4140855904da 0x123424a892f0976 0x2ca0bac4a7059e 0xfb439d868d189a))))) (q (q (q (q (w 0x12da059c73507d6 0x1cc401d80b30cca 0xe34396805500a2 0x8d4125800b069a) (w 0xe6c155817504ea 0x854497834b092a 0xb3c2538221091a 0x1cd425d81bb04da)) (q (w 0x129c47f802b09ba 0xb3c39a82b70542 0x5d614e800a8167 0x1232059c1bb0166) (w 0xc2a0bbc2cf094e 0x920c4c4a7053a 0xadc00580df0212 0x12d432688010752))) (q (q (w 0x118401d87350e62 0x18c0c48177092a 0x129c1348215053e 0x6240bb87350f82) (w 0x9605981890d0a 0x2cc39a89ab0975 0x96012823502ee 0x28f201dcb0d0ed1)) (q (w 0x15da059c0230112 0x1ffc1ed4109909a 0x165a0c8c83700f6 0x82c259819b8422) (w 0xf8c24482c90596 0x474011802b0952 0x67e41b82a9019a 0x1ffa094c129065d)))) (q (q (q (w 0x4a455e41a58416 0x8c08b82a3030a 0x60415480cd023a 0x69e41b81a48253) (w 0x43e0a3810f11e9 0x51e41b842f086a 0x15a087c837021d 0x51c1a5810f08fe)) (q (w 0x47408b801f0302 0x7b202bc837019a 0x35c09581d9043a 0x8fc0a3834b00ae) (w 0x2dc24483a313ea 0x4a40d383db0162 0x7c00281170302 0x33408e80230056))) (q (q (w 0xaa40cf85290a42 0x8442c94057906e 0x6941ed80b18912 0x33408e80230056) (w 0x31aa05bc8370552 0x25bc3268467170e 0x8442c98495096e 0xf9418e839105a6)) (q (w 0x12a41a580b107b6 0x1ef4292801100e2 0x82c2908529010a 0x8442c740d7906e) (w 0xe8c1ed83bf077a 0x242a06bc03101ae 0x1b8c37984c303c2 0x21402b80b701ae)))))))) (q (q (q (q (q (q (q (w 0x67c29485250a42 0x474011802b01be 0x8e16782a9019a 0x24a40328b33058d) (w 0xbb202bc22b010a 0xe442c08b0912de 0x3ec1ed8a3f0f82 0x33c10880110056)) (q (w 0x12c424780df059e 0x14a404285210046 0xaa40588a410a4a 0x31ac326402b906e) (w 0x25bc2338b870472 0x2de008848f092a 0x176c3c780610e8d 0x161405b873114d6))) (q (q (w 0x4c409782110f7a 0x37c08c81b30362 0x8c258817b019a 0x149429480850a42) (w 0x1415480b11482 0x2cc16788370056 0x2cc011402b8046 0x60401184b102f6)) (q (w 0x20dc0c140238056 0x20dc23a81128057 0x2ce41b834a8163 0x1fd205bc83708ed) (w 0x20dc3fd40cd906e 0x43e41b847481af 0x8f208cc8371329 0x20dc3e04129906e)))) (q (q (q (w 0x51e41b82468257 0x28fa0c1c8371391 0x20dc520419f906e 0x69e41b8272834b) (w 0x28aa0d4c837119d 0x20dc51341b3906e 0x75641b84b283a7 0xada0ebc8371201)) (q (w 0x20dc32541d9906e 0x39641b80e483cb 0x31320f6c83704a5 0x20dc15f4203906e) (w 0x87641b863c840b 0x9da110c83715e9 0x20dc0fc422f906e 0x52e41b814a83f3))) (q (q (w 0xa92055c8370155 0x20dc0454235906e 0x2e641b80b88117 0x260211ec0e705f1) (w 0x1254010423f8bb6 0x5b40ab8058848f 0x1662e285af0142 0x170402c85f30871)) (q (w 0x130428985110c3e 0x99c14184250a66 0x304178801282af 0x5b405181c70036) (w 0x171c0c5824d02de 0x55c33385b11002 0x4e1338917096e 0x4c32685b10871))))) (q (q (q (q (w 0x17cc2e280a08027 0x99c40c8439008a 0x1642dc80328037 0x14d411b820f0242) (w 0x5bc48b84b70a66 0x209432f80a10146 0x17cc3f085c50b5e 0x419e843904ce)) (q (w 0x18c00d8013067e 0x1d6407988ba8003 0x6e04986628027 0x964013838706dd) (w 0x22040f588830bda 0x147c13f81f900de 0x6543ad4027976e 0xc0c03a89348067))) (q (q (w 0x27c3738a09106a 0x198c25380170956 0xaf43ab8027010a 0x1d6200dc8bd0036) (w 0x119c3ad40278562 0x138c0578690808b 0xf2c268806707ca 0x18dc315865307a2)) (q (w 0xcdc19a80f31176 0x6c3ae87590676 0x27c4c988ba80b3 0x1d02039c0730362) (w 0x1cc35782db017e 0x18c03486e70d22 0xb4419b83d1171e 0x135432a86390c5a)))) (q (q (q (w 0xcd419d871503c2 0x1b9a039c01b0eba 0x148c4e88059166e 0x2444c3888080b3) (w 0x9fc06781f900de 0x1643ab822b0a46 0x1d9416e874080b3 0x13fc2a48291051a)) (q (w 0x9ac28a81d50166 0x1cc3ab852103a2 0x1bc160888105a2 0x135432b85ff04fe) (w 0x1d7402c871503c2 0x6e19d83350036 0x60403c80330dcd 0xce3b087411012))) (q (q (w 0x1efc3ab80c5004d 0x1d8419c8337066a 0x25ac3b240278eca 0x37c013875a80b3) (w 0x20e434086330586 0x182c01940278036 0x1d042b682dd004e 0x60c18840278036)) (q (w 0x73427a829105a6 0x845638221093e 0xaf4013876503ba 0x2012013c01b04fe) (w 0x78426a86570b62 0xcec19a80270eba 0x6c3b0874104ca 0xcec19a88c0804f)))))) (q (q (q (q (q (w 0x9e01387148067 0x18ac039c7bf0eb5 0xcdc19a80728127 0x118449c875a80e7) (w 0x127424f8205092a 0xcd4019875d030e 0x1cc31488fd066e 0xc1a039c01b0ec2)) (q (w 0x37c3b287f108c2 0xa0416380490ab2 0xcc32b85ff059e 0x14943ae84bb03c2) (w 0x166401880730eae 0x6c3b0833b066a 0x1ce4e880308067 0x9e01387150066))) (q (q (w 0xce419a80450889 0x24c31b40338eb2 0x5fc01340458066 0x194c02480588127) (w 0x8c25d85d30c6e 0xcec19a887101be 0x1d6400d87610eba 0xca02cc0270126)) (q (w 0xce3b2896b110a 0x1d9400b8873004d 0x4c31b865312d6 0xcd404980590dce) (w 0x6c3b0875d0676 0x12ec0ee82808027 0x23f44b5876500b3 0xcd43ad87bf0c52)))) (q (q (q (w 0x1d843ae833b066e 0x24e00987570036 0x1efc1f581a112f9 0x1254250875b0d96) (w 0xca050c337066a 0x4cc3a080a10042 0x6c3b0833b066a 0x4c3ab875d004e)) (q (w 0x27c401340138126 0x229425380448067 0x6c3b08337066a 0x140fa81530eae) (w 0x22f429387650066 0x166a00dc01b004e 0x149c0dd801b002e 0x1caa009c0270026))) (q (q (w 0x462009c0130552 0x58c0b7401b893a 0x9e30988010652 0xb0a019c1990d4d) (w 0x10c3c740458b56 0xabc04b4093892a 0x1bdc0c7878e812f 0x28e3f785748143)) (q (w 0x2be1f284b70f1d 0x8f205fc0f903ad 0x4c2d240c183c2 0x3e6009849a818b) (w 0x187a090c0130681 0x4c2f141578026 0x5be009859c82c7 0x2d7a0c3c01303bd))))) (q (q (q (q (w 0x4c001418b8026 0x3f600980fc8007 0x3a2007c013001d 0x4c08a40e98026) (w 0x45614e80ce8027 0xb8c0ccc0a70969 0x1af43c787b30142 0x40c08684950162)) (q (w 0x1234497846101be 0x1c167827503b2 0x129c120873b022a 0x206c023816a800f) (w 0x184c40085cf001e 0x1af425a88b70c9a 0x40c24a80b10e76 0x123449780df0222))) (q (q (w 0x129c385879b03b2 0x9d423081bb059e 0x1c3a8819502d2 0x27fc37b40078f1e) (w 0x5d4253829f000e 0x4e412840078376 0x2c6257894e8143 0xaca052c1930149)) (q (w 0xf1c0f14111831e 0x4e62348452822b 0x6320b4c4a70615 0x2c1c4b7416b8012) (w 0x28c40bac83505da 0x29bc524838d05a6 0x123c25084930862 0x4ac1ed418d8022)))) (q (q (q (w 0x1c4376419394de 0xe2c2c04071810a 0xf9411c83db121a 0x1bea0d0c4b70086) (w 0x160442d846701e6 0xd3452484450896 0x1f3c37941c78022 0x27f20e8c6f70d0e)) (q (w 0x16040e880f300ae 0xf6c0cf80cb0722 0x17fc3198895038e 0x193432186471002) (w 0x64c03882110342 0x21400282cf0022 0x1254205852102aa 0xaa40d28525091e))) (q (q (w 0x12a4249802300da 0x12840c240578752 0x8c036848f00ae 0x15e1d484a90926) (w 0x222c40988a3158d 0x5d20cfc1c10422 0x82c0c6819f037a 0x8541b980110926)) (q (w 0x2820bac48f0942 0xb4c0ba81811462 0xdcc524838d0942 0x82c0c9806d0322) (w 0x124c24785250046 0x15c0148215034a 0xea400480050952 0xa60aa80850552))))))) (q (q (q (q (q (q (w 0x13403d8a4d0309 0x15e0c080290112 0x2036c3a90429 0x1a3439d873907ee) (w 0x25bc4a486ec8003 0xb4c5188835160e 0x74c5248a6f071a 0x474008805700c6)) (q (w 0xa404482a9000a 0x10c4205806d0012 0x123c250823b0926 0x5ca004c4a90752) (w 0x1bdc34386f303c2 0x18c2ef411d8dc6 0x1c408e80010f7a 0x70c00480e5005a))) (q (q (w 0x55404284a10062 0xa4044807b00c6 0x1b4154801100ae 0x124c2478431092a) (w 0xe82000c3a90952 0x15640414009806a 0x112400a80128053 0x16bc31c8125017a)) (q (w 0x38c4c085fd0b9a 0x561f582f68027 0x251a016c4670fd5 0x264202bc2e301c6) (w 0x235c137406d87ca 0x21ec0c0807b8942 0x22625381ae8107 0x20c0c0814907cd)))) (q (q (q (w 0x2c52041c0830112 0x21ec1978ae712a2 0x88c5ed83f48113 0x220205ec1811596) (w 0x2b2c05e8afb12a2 0x5ea05ec1810106 0x6b2072c181094e 0xf9c52280e5054e)) (q (w 0x20c0448181017a 0x20e0d18181031e 0x22ac02682b902d5 0x2d04253817902f6) (w 0x52434b404d8302 0x60402686d1032e 0xcc2026c0830d6a 0xad40af40898302))) (q (q (w 0xa2c5c1884700b6 0x14116405b850a 0x604044828500b6 0x13405081330106) (w 0x2764026c04d15ce 0xac0c2405b8302 0xbba015c05b009a 0xae015804d094e)) (q (w 0x1f4015813f0209 0x604253817d021a 0x2c450c404d821a 0x136026802b0302) (w 0xc0c4078009016d 0x1340158181006e 0xc0a004c29f04ea 0x9d4004888908f6))))) (q (q (q (q (w 0x26026802b098e 0x13625389230165 0xf415580550419 0x24bc05f88890016) (w 0x129c1678317042a 0x131c18180090302 0x412004c02b101e 0x2401581810292)) (q (w 0x228409d8a18807b 0x6040158009007a 0xae081855a8013 0x3e201ec0df03b1) (w 0x4845f1405b875e 0x34c0688385075e 0x12e425a88bf0aee 0x20943388123024a))) (q (q (w 0xb0c2fe88390b9a 0x1f623882e305b2 0x20e25380171611 0x8416984f50475) (w 0x2c60f082c68113 0x1b661b806d0221 0x18cc059c3e5026d 0xd4c2cc82f510ba)) (q (w 0x12542d98988816f 0x89c50a40bd8332 0x166403640bf9106 0x221c11a825680db) (w 0x2140fc80bf069a 0x1cb4008859900da 0x8d2036c4a7062a 0x1a34042808b8116)))) (q (q (q (w 0x1ccc2cc810b01fa 0x2dc0368736817f 0xc5450480bf0e76 0x31c4396827f0062) (w 0x4416c80830e7e 0x129c25588350952 0x54404d406d8552 0x30ac42782c30026)) (q (w 0x1c3c0188a090eaa 0x10b404a40138022 0x19c40918937117e 0x17f441c85cd0c72) (w 0x15c49a82c3008e 0x20c00982e30332 0x12ac41a801105b2 0x4e03682a9094e))) (q (q (w 0x4c37d82e30179 0x12ac41a808300da 0x112009c2a9094e 0x9fc045404785c6) (w 0x175c0fb8c35010a 0x12a43b48599008e 0x1cc43c984ab0dda 0xaa425588350026)) (q (w 0x1ec0504013894e 0x4c0c084ab0606 0x11e25486b08027 0x7b402bc1e70601) (w 0x1d403380850d06 0x1aac5048835126a 0x30c25386a70552 0x11c25580130d5a)))))) (q (q (q (q (q (w 0x5c25380310026 0x11e10582e48027 0x17342d7860b001d 0x9c0ed82c4801f) (w 0x1a3412b89d6804f 0x16642ff802680cf 0x1b60e781ec804f 0x224010849f0305)) (q (w 0x20e14786a280f7 0x1bec0ac846702c1 0x9c31d82f4812b 0x28620580488137) (w 0x22a052c9a30149 0x7e426d408b8b32 0x2940ed814d04b2 0x1fc04586a30286))) (q (q (w 0x27c2cc885b08ce 0x129c00884a90026 0x2d5203fc27f0552 0x1a34016c3ed005a) (w 0xbcc42e40b78e7e 0x2941f68143029a 0x662052c5990d46 0x5343478bcb1346)) (q (w 0x11241a68a32817b 0x2f2c013863b017a 0x2dc052802d0d1e 0x44009809f0b32) (w 0x22c03f82a9094e 0x1fe13f8013013e 0x12d4052c4951311 0x9c161864d1072)))) (q (q (q (w 0x1ddc39685d108ce 0x4c04f807f0e86 0xaa425380110952 0x8c418c8c4880ff) (w 0x5bc00180c505d6 0x21e4326839f0c26 0x95c1f686170e36 0x1cfc39c808b0d1a)) (q (w 0x1cb439986ff10b6 0x3ac07980f10e52 0x4c04f827f00fe 0x129c15480110952) (w 0x30242f280ec8007 0x184c2ff82af0636 0x128432689550d86 0x25438d87e5092a))) (q (q (w 0x9fc045868707da 0x1b8c0ac832108ce 0x1bbc36f86e50df6 0x4c04f82450006) (w 0x129c00884cd0956 0x22c0f940038552 0x2e6c022827f0bae 0x1bb43b487310bb6)) (q (w 0x4c04f800300ff 0xe15484ab0952 0x2de0098227013d 0x1c6a001c0170005) (w 0x1a3434083ed0c86 0x15c50a406780ce 0x1cdc03380b704fe 0x12a4009809f0e7e))))) (q (q (q (q (w 0xc25382a90022 0x20e04187a880cf 0x1a6c3478bcb0135 0x440798083005a) (w 0x19c13f808b094e 0xaa40018013013e 0x111c0148574805b 0x9c25d863b0cf6)) (q (w 0x1cb42e8846701e6 0x27c01687430eee 0xc00884a90026 0x36a013c2a9094e) (w 0xfb43f280950ab2 0x12ec13f808b0d0e 0x1bec0ac832108ce 0x12ac009809f004e))) (q (q (w 0xaa425380030022 0x12a4009809f00fe 0xe00b82a90956 0x3d40ca80571531) (w 0x27c036880f016e 0x5e25580030026 0x2dc00b80571705 0x12ac001806d101e)) (q (w 0x27f2001c013013e 0xc400140138852 0x5e3318003894e 0x166a013c1710d59) (w 0x128418b40298006 0xc559402d8006 0x37c0224057810a 0x19e0db81d90c8a)))) (q (q (q (w 0x1c6a036c003176d 0x9c42d6407f963a 0x22e001848c8107 0xc3200ac0030029) (w 0x21204ac6a90a16 0x4a4044406d80da 0x77409489728113 0xdc204dc003059e)) (q (w 0xc16781dd0252 0x2de0998084813f 0x5c205ec5ff0161 0xc43140bf8212) (w 0x18ec2ff80c08187 0x316001845e8183 0x5e2068c0030925 0xc06b40d38006))) (q (q (w 0x36e00181a681af 0x6ca072c0030351 0xc44c40ed8006 0x3d6001811281e3) (w 0x2662082c0031149 0xc5d341098006 0x436001896e8217 0x21ba089c0030cd9)) (q (w 0xc2cf411d8006 0x2b600180ac8243 0xf0205ac0030169 0xc06441338006) (w 0x4de00182ca8193 0x52a09ac0030269 0xc17b413b8006 0x276001809c827f))))))))) (q (q (q (q (q (q (q (q (w 0x29820a1c00305f5 0xc49141498006 0x24dc12186b08007 0x53612281fe8297) (w 0x212048c0910109 0x234042415183d2 0x57e1158084811b 0x7ea0b0c27b0109)) (q (w 0x2c6c042416b848a 0x47608e808482df 0x4820b8c2451691 0x2d40424121848a) (w 0x17602e8084816b 0x2120aac1550109 0x46c0424135826a 0x5ce12281ee8237))) (q (q (w 0x2120bac17f0109 0x229c042417993e2 0x2a6054808482f7 0x212038c24500e1) (w 0x18744cd40858186 0x30e004818101a6 0x20e16680830d2d 0x1de435a8b09017d)) (q (w 0x9e5518026817f 0x14c20bec1b114cd 0x102c045417f84ca 0x6e1a2801a8307) (w 0x61611d88310231 0xa2424a850f0c91 0x1bdc374818d8042 0x6a0c7c6e50dda)))) (q (q (q (w 0x91c25a401b868e 0x44c0e489f68323 0x44a0a4c1490942 0x64e25088310336) (w 0xbc06b80c7022d 0x36c0e1834506be 0x5d40b082190436 0x24408d81511062)) (q (w 0x6ec13f800b1102 0x57c02080730326 0x84456340918402 0x57c0488041020a) (w 0x31e0ee8ac68123 0x13411d89b501c9 0xd4c04a40038006 0x1cb439c885b09ca))) (q (q (w 0x4439d873f0e6e 0x2560048030809b 0x242020c041018d 0x5743bb40918552) (w 0x216c23386fb0f52 0x242063c011042e 0x4d40bc409180da 0x210a06bc17b1612)) (q (w 0x2f84504814b01be 0x33c205808d026a 0x3960bd8011020a 0x394002816f0239) (w 0x554054806d009a 0x2440bd81bb01ae 0x20c05a80be809b 0xd4c036878f0f96))))) (q (q (q (q (w 0x1e4c3a385db0ed2 0x134398878b016e 0x2440bd801102aa 0x2344046800a809b) (w 0x604042805d1336 0x1361548091009a 0x106026806d0081 0x1d52026c0d50e75)) (q (w 0x15c0204027804e 0x15e11f87308083 0x15a02ec3f30649 0x442d58635018e) (w 0x20e0ce871a80db 0x8f423582e30145 0x30d442482f4810b 0x13040bf879a811b))) (q (q (w 0x2c0c0784091897e 0x1dc5338be08147 0x2a6174800b0362 0x1dc5f0817d1335) (w 0x23e047875080ef 0x2d65bb84410d61 0x1aaa05bc0011479 0x24d45d787310272)) (q (w 0x1bec09e81be817f 0x1a9c37686e30532 0x1bb408085dc81ab 0x1ab40ce811081af) (w 0x1cb2072c7470e86 0x1cea088c6b105b6 0x1f4c2eb8265008a 0x46e0208075186a)))) (q (q (q (w 0x10416d80b10d71 0x4e439b411d8b56 0x175c08e87310d56 0x9a08ec041186a) (w 0x9e356874d0182 0xb0c07a81291411 0x38c13f81bb029e 0x1b945b485d70b56)) (q (w 0x10435687430e52 0x4400b80e48183 0xc0c02086e50182 0x304058874c8183) (w 0x2da407185d70b56 0x1b9439487430d5a 0x2ea058c3030082 0x26c0038265031a))) (q (q (w 0x46a05dc04100ea 0x2ec5048287007a 0x1f401686cc8177 0x234c3b9809b0eee) (w 0x1da4358872d01c6 0xb602080bb0ed6 0x2ee4c088090e75 0x2ea060c1dd0fd9)) (q (w 0x10406082d1002e 0x2cc39f40bb8022 0x26043f3851f0d56 0x282458480570236) (w 0x16ac30586430176 0x10461a85d70baa 0x5c3b940578022 0x15c358872d11a6)))))) (q (q (q (q (q (w 0xc0c020802d106a 0x2b4362402d8162 0x2fa02bc1d902d2 0x440208075023a) (w 0x1ac00740ad906a 0x2d400985fd1072 0x1cb45bb81110076 0x2b43b587030d62)) (q (w 0xb402b8011106a 0x3e05883030082 0x5c0c780d7000d 0xb6c37483030082) (w 0x3c35380b10dc6 0x40405280328027 0x20e404d88250df6 0x234c16286f70bfa))) (q (q (w 0x10435386ed05b6 0x53c04f801c805b 0xce25d827f0466 0x1bcc0f0802d01be) (w 0x1b8c18180410026 0x352009c00f0162 0x1bdc0378107002e 0x4c008883511a6)) (q (w 0x2c400786a70dc6 0x3e15480410606 0x104014808911c1 0x1a016c09b0027) (w 0x11c4004874300ce 0x19e35687470eaa 0x52406f807d0d91 0x1d5403380170066)))) (q (q (q (w 0x1d24004802d1412 0xb63a387290d5a 0x17fc16182d10181 0x1ab43a382d50c9a) (w 0x1dc0da80c28067 0x258431d40679432 0x1d3455181e1037e 0x19c019819d002e)) (q (w 0x2ae43948041001e 0x1ab43a3802d0022 0x1d1c05380828067 0x9c03380170eaa) (w 0x2ae40198a090eaa 0x104007802d0022 0x125402740278e52 0x9e1548026805b))) (q (q (w 0x234a019c8e10051 0x1ad4398806b81ce 0xc440e68ac68113 0x4c0ee80d90182) (w 0x641cd804e8027 0x10941c081630c42 0x6dc2d684950762 0x110c1f588270a9e)) (q (w 0x2094305868104ca 0x183c44a80910c22 0x234a00cc0091012 0x1ad4398803d807a) (w 0x1cb2048c0410012 0x24400c86b1007a 0x104013800f099a 0x1c00480131412))))) (q (q (q (q (w 0x1cb2004c0410066 0x2242ee86b100d6 0x52403e86d88033 0x1af417f87b30f36) (w 0x2c2400c873b0f1e 0x2824004801100ce 0x9c00780410026 0x18cc32181908013)) (q (w 0x102c12f84610486 0x4406080490622 0x19c014827f1582 0x3c00480170136) (w 0x56c215805a8027 0x12d425c899d06fe 0x209430581250246 0x2d42fe88390b9a))) (q (q (w 0x1cb4088803b01ce 0x104009876b0d62 0x9c04d80670022 0x4e0078009002e) (w 0x17f431c80a10895 0x39c16d8353058a 0x1da43988a6b0f16 0x26c00880130d6a)) (q (w 0x10401480171582 0x5ca009c009004e 0x2a410e8be1003e 0x1e40e28a3b00ee) (w 0x24099814904d6 0x3c0c480410026 0x5143aa40098552 0x1ab439487510e9a)))) (q (q (q (w 0x1f54161804c801f 0x2024305860d1072 0x44504800f106a 0x6645e80088027) (w 0x19ec2bb402780b2 0x38c05e84e508e2 0x1ca43a3874d0eaa 0x282402086e50d5a)) (q (w 0x3dc00e403b8552 0x182c01282cf1072 0x2824020803b1012 0x12ec11980270552) (w 0x240b380070032 0x2cac0938118803b 0xc44109825f06ba 0x36400482a90182))) (q (q (w 0x102c0894027803a 0x4f403e8a7b0d92 0x1ab439487470eaa 0xee15486e50e92) (w 0x2fec24a8809015d 0x18c04588250c16 0x24d41b585fd1072 0x10406781530586)) (q (w 0x1cfa01ec0010a4a 0x1aac39d873101fa 0x13616c80410e66 0x16635388d30ded) (w 0x3345fd84f91605 0x33c1b58a5709b2 0xf62928001007a 0x2c2401d804d00b2))))))) (q (q (q (q (q (q (w 0x282402088350022 0x24154801d004e 0x2040868070804f 0x87c12f802f08c2) (w 0x2ac244816b0622 0x20c40c2835f0b26 0x7740248001019e 0x20d4008804101b2)) (q (w 0xaa401384bb022e 0x26fa01dc01d0012 0x98453d8423055e 0x11ac09e808504ba) (w 0x1ecc3d2843d00ba 0x1cec35e879b0e16 0x282400780130dee 0x4402080270076))) (q (q (w 0xb7c16c82a9003a 0x193402f40138012 0xc0c009401d840e 0xf94085868c8027) (w 0xf6c0958036804f 0x43c1b4829f0746 0xb3c0dd80f5019e 0x2a01bc0010552)) (q (w 0x8c01dc0010132 0x2425d80490376 0x33a026c0190026 0x4402cc0011212) (w 0x241548013001e 0x3e0208019009a 0x14844e8806f0241 0x1ca400c8041001e)))) (q (q (q (w 0xbb2007c0090552 0x9242fe8b09078a 0xec06f80230586 0x10402c80110376) (w 0x640268a090026 0x4a02dc0090552 0x16e02d80090996 0x1cec02c8b590cfd)) (q (w 0x3c50480130082 0x16c39f80190e6e 0x132c00482a9009a 0x4a004c0090026) (w 0x26004818100f2 0x15a007c0750029 0x4e00480310482 0xdc0184015917a))) (q (q (w 0x5cc35140198012 0x1043d4827900ca 0xb8c52588be806f 0x1fa405e867a809b) (w 0x10401b804d0d72 0xc00f80df0212 0xc425d8233059e 0x1bea00fc0cf0012)) (q (w 0x7a01bc6a7009a 0x37c23080370fba 0x4167800301ea 0x12ec0dd8233000e) (w 0xbf42ac82410062 0x1cc29080150032 0xc401280090026 0x24d2009c0090482))))) (q (q (q (q (w 0x16141ed82d100c6 0x62200ac2110912 0xc4009801980b2 0x2600480950012) (w 0x1d0c3aa808d0e99 0x99458e82548027 0x1cec39687371646 0x7e39487310e7e)) (q (w 0x3cc02080ef0bdd 0x13616e8b86806f 0x2202bc7d3111a 0xe4400a405980f6) (w 0x11fc0a3401585a6 0x240378049045e 0x764008405b84fe 0x10202ec0df01e6))) (q (q (w 0x9942ef400f801e 0xce019804080cf 0x11fc2c9835f0029 0x240008185019e) (w 0x12402e803303ba 0x12ec02d80590976 0x27b40e1401580b2 0xe40b58141005e)) (q (w 0x33c23f83df06be 0x1cb400081850046 0x1240c681bb1116 0x1cc439480090082) (w 0xbe39d84bb008e 0xbc010c4a10041 0x11fc27d82d2805f 0xbc0048049028e)))) (q (q (q (w 0x5600a80590976 0x5402088bd031d 0xb44030402f802e 0x3740c2847f07be) (w 0x840dd80230016 0x63c02480010036 0x12ec13f86e50012 0x1bdc02086f303c2)) (q (w 0x6c03781068037 0x5600a86e3005e 0xa5400780010e85 0x6e00481d9059e) (w 0x50c1fb80810d1d 0x8607989671296 0x188c32183570ee9 0xddc24a818b0086))) (q (q (w 0x44c05c808b0d92 0x8e3a184670e02 0x295c26c81f10145 0x8c06d81531366) (w 0x341b580211062 0x1d0c29280010016 0x4407984670e46 0x10426681bb0036)) (q (w 0x6e3a387510eaa 0x249406780010ba1 0x99406f8103001e 0x10400381d9059e) (w 0x1d403340218012 0x3cc13289250ba2 0x1dcc0e5811a8047 0x8e07980410046)))))) (q (q (q (q (q (w 0x4dc35183ff01b5 0x19c031806501e2 0x2c16e81cb06d6 0x8c2928001007a) (w 0x104010801101e6 0x17449240218376 0x843c785db04ca 0x6e00a801b0082)) (q (w 0x9945918a5d00fd 0x245c01340218e76 0x2a1c13e40238e36 0x4ec1f280cb0412) (w 0x2254031892701e2 0x8c3268647146e 0x1cec13281bb0016 0x4401080010a4a))) (q (q (w 0x216c020873f004a 0x543988729004a 0x994492401b8036 0x6e00b801a8043) (w 0x6e4011c0df0005 0x2a013c2cf0082 0x1d0c00082950ab6 0x1043a681e1004e)) (q (w 0x182013c2cf0012 0x10400785d116ee 0x6e40268934801f 0x16342a5402f80ea) (w 0x138c10e81770067 0x249441d8a7504b6 0x17445bb8777126a 0x15641198041005e)))) (q (q (q (w 0xb3c01184bb0502 0x7f2011c4bb0466 0x3c3e587930bb6 0x15641678023000e) (w 0x8cc0dd80270502 0x6c02080150976 0x401580ce800f 0x1e00482cf000e)) (q (w 0x55c2d7818b12cd 0xd441d785fd01f2 0x1c6c163800d0842 0x2c53d84490086) (w 0x6ec000863b0c9a 0x4c23381e1017a 0x1d243a387550e9a 0x3607980410e02))) (q (q (w 0x72007c05f040d 0x1ddc3b480bd08ce 0x104017876f16ee 0xdc184401381e6) (w 0x1043d487b3170e 0x29ec0498182803b 0x17f41328639104a 0xb742338981124a)) (q (w 0x760798041003a 0xf7404e825b00ad 0x79427f835f0192 0x1484135888103aa) (w 0x9fc067801d00de 0x7600080f30082 0x18406d80c90f1d 0x271434b80cf1062))))) (q (q (q (q (w 0x400e8a6b0bb6 0x44079800d0026 0x5400d8041000e 0x262c322805e800f) (w 0x3600880c700da 0x34402a8051181d 0x1a34101810501da 0x102c09f83e507da)) (q (w 0x216c004800d0027 0x1cc4396801f1646 0x10400d80150e7e 0x9fc00380250022) (w 0x9740258186801b 0x18a451b816d07a2 0x31c036863b0bae 0xb9c009801106a6))) (q (q (w 0x1ca43998009001a 0x234075801f1646 0x5439f87310e5a 0x44020801b0e6e) (w 0x3613f8007004a 0x18b426a850d07a1 0x93c2f785f311fa 0xd4c5918739001a)) (q (w 0x10400d87370e5a 0x3600380250022 0x1a344f6803502e5 0x1394170878907ca) (w 0x1cfc39880090082 0x6ec012885b0e6e 0x1cea009c001019e 0x1ca400d801305be)))) (q (q (q (w 0x1e0068007002a 0x76437b80df0041 0x363718041002e 0x16a42ba8379012d) (w 0x97432286710e36 0x1144a2883904ca 0x104161892511aa 0x1bda009c467099a)) (q (w 0x10437485dd002e 0x38426f401b88ce 0x18430681db0faa 0xb7c37b401d9012) (w 0x4005836b003a 0x34008801b0a4a 0xca006c6e30082 0x37c41d808b09c6))) (q (q (w 0xb3c14080030ab2 0x119c007401b84d6 0x9ac10e801b0022 0x98c37b88250d0e) (w 0x102403085fd04b6 0x12ec37981e1102a 0x1b8c02081bb001a 0x1bb437d81590dca)) (q (w 0x1e1548015000e 0x104250817102c9 0x1e003880f098e 0x45425b839b0059) (w 0x99451b862f0c9a 0x3e07d8098801b 0x2dc04189a714b9 0x3fc07d87bd0022)))))))) (q (q (q (q (w 0x23c4cd8be10362 0x2402087470eaa 0x14ca00ac1bb000e 0x199c3c681150a16) (w 0x99451b800d0c5e 0x21c06f8924801b 0x18c0348be10d1a 0x1c6a006c265001a)) (q (w 0x1a4c3bb872d17e6 0x6c4166800d0ed2 0x54004804100f2 0x1c00c801100b2) (w 0x1a7c0748328801b 0x37c06981b10f7a 0x1dcc38587b30026 0x72c3c7879b0db2))) (q (q (w 0x1040a4800d0e76 0x16400a8009023e 0x3600380190022 0x3401d80fb016d) (w 0x5c0dd80070012 0x400780ce801b 0x60403c40018012 0x2382006c007001a)) (q (w 0x1c02080290002 0x4c41cc400f801a 0x1541ba899b17c2 0x36c1d5803f000a) (w 0x163c4e085390a6e 0x13c5a782111102 0x1613f80090492 0x13fc112853d0731)))) (q (q (q (w 0x4b409782291102 0x5341ba80790262 0x2402080fb147a 0x16002823b04fe) (w 0x14c55582110355 0x1c014800517c2 0x160068189001e 0xaa40028001000d)) (q (w 0x414e80308003 0x40c1b680c4800b 0x4cc16780050016 0x1e00080310012) (w 0xb3c00282950005 0x401882330012 0xe00380018976 0x188bd0001))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h77 h93 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u89 := (R (R (R (R u93 (R Z1496 u77 77) 93) u94 94) u95 95) u125 125)
  have u85 := (R (R (R (R u93 (R Z1497 u77 77) 93) u94 94) u95 95) u125 125)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1023 85)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z970,Z2047,Z3581⟩,⟨Z333,Z1217,(R Z2270 u112 112),Z3881⟩,⟨Z546,Z1430,Z2693,Z3987⟩,⟨Z777,(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1011 82),(R u34 Z2122 34),Z3644⟩,⟨Z377,(R u93 (R u89 Z1274 89) 93),(R u126 (R u109 Z2365 109) 126),Z3915⟩,⟨Z574,Z1617,(R u127 Z2840 127),(R Z4029 u117 117)⟩,⟨Z793,(R Z1877 u45 45),Z3319,Z4150⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1115 82),(R u98 Z2163 98),Z3756⟩,⟨(R u1 Z417 1),(R (R (R Z1363 u25 25) u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3938⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z2898,Z4065⟩,⟨(R Z826 u112 112),(R u98 Z1948 98),Z3380,(R Z826 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1187,Z2223,Z3829⟩,⟨Z513,Z1403,(R Z2646 u123 123),Z3963⟩,⟨(R Z719 u77 77),Z1780,Z2995,Z4095⟩,⟨Z935,Z2009,Z3489,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z983 18),(R Z2063 u112 112),Z3613⟩,⟨Z341,Z1224,(R u109 Z2307 109),Z3898⟩,⟨Z551,Z1437,(R u61 Z2705 61),(R Z4007 u117 117)⟩,⟨Z781,(R u98 Z1827 98),(R Z3123 u128 128),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 (R u85 Z1057 85) 93),(R u34 Z2134 34),Z3683⟩,⟨Z383,(R u18 Z1299 18),(R u127 (R u109 Z2422 109) 127),Z3922⟩,⟨Z594,(R (R Z1631 u31 31) u64 64),(R u127 Z2852 127),Z4035⟩,⟨Z797,(R u109 Z1893 109),Z3328,Z4156⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1151 u21 21) u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3762⟩,⟨(R u89 (R u65 Z440 65) 89),(R u89 Z1369 89),(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨Z619,(R u98 Z1742 98),(R Z2910 u128 128),Z4071⟩,⟨(R u18 Z891 18),Z1959,Z3432,(R u18 Z891 18)⟩⟩,⟨⟨Z310,Z1196,Z2230,Z3847⟩,⟨Z524,Z1411,Z2664,Z3969⟩,⟨Z724,Z1790,(R u126 Z3004 126),(R Z4105 u112 112)⟩,⟨Z949,Z2016,Z3498,Z949⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z997 82),(R u109 Z2091 109),Z3618⟩,⟨Z345,Z1228,(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3904⟩,⟨Z558,Z1441,Z2756,Z4017⟩,⟨Z785,(R u98 Z1837 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4138 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1087 18),(R u98 Z2148 98),Z3706⟩,⟨Z401,(R u18 Z1308 18),(R u127 Z2428 127),Z3928⟩,⟨Z598,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨Z808,(R u34 Z1922 34),Z3339,Z4162⟩⟩,⟨⟨(R u65 Z227 65),(R u85 Z1158 85),Z2205,Z3787⟩,⟨Z471,Z1394,(R (R Z2615 u55 55) u59 59),(R Z3952 u112 112)⟩,⟨Z677,Z1754,(R u89 Z2947 89),Z4075⟩,⟨(R u82 Z909 82),(R (R Z1984 u47 47) u55 55),Z3445,(R u82 Z909 82)⟩⟩,⟨⟨Z317,Z1202,Z2242,Z3858⟩,⟨Z530,Z1421,Z2679,Z3974⟩,⟨Z757,(R Z1795 u97 97),(R (R Z3092 u59 59) u64 64),(R Z4109 u117 117)⟩,⟨Z953,Z2025,Z3540,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1007 82),(R u109 Z2103 109),Z3635⟩,⟨Z353,(R u89 Z1265 89),Z2344,Z3910⟩,⟨Z562,Z1512,Z2795,Z4023⟩,⟨Z789,Z1850,(R u127 Z3260 127),(R Z4144 u117 117)⟩⟩,⟨⟨Z176,(R u85 (R u82 Z1103 82) 85),(R u98 Z2157 98),Z3722⟩,⟨Z405,(R u82 Z1328 82),(R (R Z2460 u47 47) u64 64),Z3934⟩,⟨Z607,(R u34 (R u1 Z1668 1) 34),Z2888,(R Z4045 u117 117)⟩,⟨Z815,(R u98 Z1937 98),Z3353,Z815⟩⟩,⟨⟨(R Z272 u2 2),(R Z1180 u95 95),(R Z2219 u123 123),Z3794⟩,⟨Z498,Z1399,(R Z2641 u123 123),Z3957⟩,⟨Z681,Z1770,Z2965,Z4081⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2005,Z3464,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z329,Z1213,Z2257,Z3863⟩,⟨Z542,Z1426,Z2683,Z3978⟩,⟨(R (R Z773 u77 77) u95 95),(R u34 Z1800 34),Z3111,(R Z4115 u112 112)⟩,⟨(R Z964 u81 81),Z2040,Z3575,(R Z964 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z972 18),Z2053,Z3582⟩,⟨Z334,Z1218,(R Z2271 u112 112),Z3895⟩,⟨Z547,Z1432,Z2696,Z3993⟩,⟨Z778,(R u34 Z1814 34),(R (R Z3119 u123 123) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1012 82),(R u34 Z2125 34),Z3651⟩,⟨Z378,(R u93 (R u89 Z1280 89) 93),(R u126 Z2374 126),Z3916⟩,⟨Z588,Z1623,(R u127 Z2841 127),Z4030⟩,⟨Z794,(R u109 Z1880 109),Z3321,(R Z4153 u117 117)⟩⟩,⟨⟨Z194,(R u82 Z1121 82),Z2170,Z3758⟩,⟨(R u1 Z421 1),(R (R (R Z1364 u25 25) u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨Z615,(R u98 Z1735 98),(R Z2906 u128 128),Z4067⟩,⟨(R Z827 u112 112),(R u98 Z1949 98),Z3395,(R Z827 u112 112)⟩⟩,⟨⟨Z300,Z1190,Z2224,Z3830⟩,⟨Z518,Z1404,Z2647,Z3964⟩,⟨(R (R Z720 u77 77) u94 94),Z1781,(R u126 Z2997 126),Z4097⟩,⟨Z936,Z2010,Z3493,Z936⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z984 18),Z2064,Z3614⟩,⟨Z342,Z1225,(R (R u109 Z2323 109) u125 125),Z3900⟩,⟨Z555,Z1438,(R u61 Z2708 61),Z4009⟩,⟨Z782,(R u98 Z1828 98),(R u63 (R u61 Z3135 61) 63),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 (R u85 Z1063 85) 93),(R u34 Z2135 34),Z3684⟩,⟨Z389,(R u18 Z1303 18),(R u127 (R u109 Z2424 109) 127),Z3923⟩,⟨Z595,(R (R Z1653 u94 94) u95 95),(R Z2855 u117 117),Z4036⟩,⟨Z804,(R (R Z1901 u97 97) u117 117),Z3333,(R Z4158 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1153 u21 21) u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3763⟩,⟨(R u89 (R u65 Z446 65) 89),(R u89 Z1370 89),(R u98 (R u82 Z2587 82) 98),Z3947⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1979 u47 47) u55 55),Z3434,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z314,Z1197,Z2233,Z3848⟩,⟨Z525,Z1412,Z2670,Z3970⟩,⟨(R (R Z747 u31 31) u47 47),Z1791,Z3015,Z4106⟩,⟨Z950,Z2019,Z3505,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z998 82),Z2093,Z3619⟩,⟨Z346,Z1230,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3906⟩,⟨Z559,Z1442,Z2757,Z4019⟩,⟨Z786,(R u98 Z1839 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4139 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1093 18),(R u98 Z2151 98),Z3716⟩,⟨Z402,(R u89 (R u82 Z1316 82) 89),(R (R Z2456 u47 47) u64 64),Z3929⟩,⟨Z600,(R (R Z1657 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4042⟩,⟨Z809,(R u34 Z1923 34),Z3341,Z4163⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u85 Z1159 85),Z2214,Z3789⟩,⟨Z472,Z1395,(R (R Z2619 u55 55) u59 59),Z3954⟩,⟨Z678,Z1763,(R u89 Z2948 89),Z4076⟩,⟨(R u82 Z910 82),Z1987,Z3449,(R u82 Z910 82)⟩⟩,⟨⟨Z318,Z1210,Z2247,Z3860⟩,⟨Z531,Z1423,Z2680,Z3975⟩,⟨Z759,(R Z1796 u97 97),(R (R Z3093 u59 59) u64 64),Z4110⟩,⟨Z960,Z2026,Z3542,Z960⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1008 82),(R u109 Z2109 109),Z3637⟩,⟨Z360,(R u93 (R u89 Z1267 89) 93),(R (R Z2354 u45 45) u62 62),Z3912⟩,⟨Z563,Z1514,(R u126 Z2799 126),(R Z4025 u112 112)⟩,⟨Z790,Z1852,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4145⟩⟩,⟨⟨Z184,(R u85 (R u82 Z1108 82) 85),(R u98 Z2158 98),Z3724⟩,⟨Z406,(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u117 117),(R Z3935 u117 117)⟩,⟨Z609,(R u34 (R u1 Z1669 1) 34),Z2889,Z4046⟩,⟨Z817,(R u98 Z1938 98),Z3355,Z817⟩⟩,⟨⟨Z275,Z1182,(R Z2220 u123 123),Z3800⟩,⟨(R Z509 u66 66),Z1400,(R Z2642 u123 123),Z3958⟩,⟨Z690,Z1777,(R Z2990 u62 62),(R Z4085 u112 112)⟩,⟨Z917,Z2006,Z3465,Z917⟩⟩,⟨⟨Z330,Z1214,Z2258,Z3864⟩,⟨Z543,Z1427,Z2690,Z3979⟩,⟨(R (R Z774 u77 77) u95 95),(R u34 Z1801 34),Z3112,Z4116⟩,⟨(R Z965 u81 81),Z2041,Z3577,(R Z965 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z973 18),Z2056,Z3585⟩,⟨Z335,Z1222,(R Z2275 u112 112),Z3896⟩,⟨Z548,Z1433,Z2697,Z3995⟩,⟨Z779,(R u34 Z1815 34),(R (R Z3120 u123 123) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z126 65),Z1021,(R u34 Z2128 34),Z3670⟩,⟨Z380,(R u89 (R Z1285 u81 81) 89),(R u126 Z2375 126),Z3918⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),(R u127 Z2849 127),Z4031⟩,⟨Z795,Z1882,Z3325,Z4154⟩⟩,⟨⟨(R u1 Z199 1),Z1129,(R (R Z2191 u47 47) u59 59),Z3760⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3943⟩,⟨Z616,(R u98 Z1736 98),(R Z2907 u128 128),Z4068⟩,⟨(R Z829 u112 112),(R u98 Z1950 98),Z3397,(R Z829 u112 112)⟩⟩,⟨⟨Z308,Z1191,Z2228,Z3831⟩,⟨Z519,Z1406,Z2652,Z3966⟩,⟨(R (R Z721 u77 77) u94 94),Z1782,(R u126 Z2998 126),Z4099⟩,⟨Z940,Z2011,Z3495,Z940⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z985 18),Z2080,Z3616⟩,⟨Z343,Z1226,(R (R u109 (R Z2325 u77 77) 109) u125 125),Z3901⟩,⟨Z556,Z1439,(R u61 Z2717 61),Z4011⟩,⟨Z783,(R u98 Z1829 98),(R u126 Z3220 126),(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u85 (R Z1072 u81 81) 85) u117 117),(R u34 Z2137 34),Z3686⟩,⟨Z391,(R u18 Z1305 18),(R u127 Z2425 127),Z3925⟩,⟨Z596,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2859,Z4038⟩,⟨Z805,Z1905,Z3335,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1154 u31 31) u55 55),Z2200,Z3764⟩,⟨(R u65 Z447 65),(R u89 Z1381 89),Z2594,Z3949⟩,⟨(R (R Z643 u29 29) u45 45),Z1746,Z2912,Z4073⟩,⟨(R u82 Z906 82),(R (R Z1982 u47 47) u55 55),Z3437,(R u82 Z906 82)⟩⟩,⟨⟨Z315,Z1199,Z2235,Z3849⟩,⟨Z528,Z1413,Z2671,(R Z3972 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),Z1792,Z3071,Z4107⟩,⟨Z951,Z2020,Z3536,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z999 82),(R u109 Z2096 109),Z3620⟩,⟨Z348,Z1231,Z2329,Z3907⟩,⟨Z560,Z1444,(R u126 Z2793 126),Z4020⟩,⟨Z787,(R u98 Z1840 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4142⟩⟩,⟨⟨Z172,(R u18 Z1094 18),(R u98 Z2152 98),Z3719⟩,⟨Z403,(R u89 (R u82 Z1322 82) 89),(R (R Z2458 u47 47) u64 64),(R Z3931 u112 112)⟩,⟨Z604,(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),Z4043⟩,⟨Z811,(R u98 Z1932 98),Z3351,Z4165⟩⟩,⟨⟨(R u65 Z233 65),Z1162,(R Z2217 u123 123),Z3791⟩,⟨Z486,Z1397,(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨Z679,Z1764,(R u89 Z2958 89),Z4077⟩,⟨(R u82 Z912 82),Z1997,Z3460,(R u82 Z912 82)⟩⟩,⟨⟨Z320,Z1211,Z2252,Z3861⟩,⟨Z532,Z1424,Z2681,(R Z3976 u117 117)⟩,⟨(R (R Z771 u77 77) u95 95),(R Z1798 u97 97),(R (R Z3094 u59 59) u64 64),Z4111⟩,⟨Z962,Z2029,Z3543,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1009 82),(R Z2114 u97 97),Z3639⟩,⟨Z372,(R u93 (R u89 Z1268 89) 93),(R u126 (R u109 Z2361 109) 126),(R Z3913 u117 117)⟩,⟨Z564,(R (R Z1525 u29 29) u62 62),(R Z2802 u117 117),Z4027⟩,⟨Z791,Z1855,Z3317,Z4147⟩⟩,⟨⟨Z185,(R u85 (R u82 Z1109 82) 85),(R u98 Z2160 98),Z3726⟩,⟨(R u1 Z411 1),Z1341,(R (R (R Z2539 u81 81) u97 97) u117 117),Z3936⟩,⟨Z610,(R u34 Z1714 34),Z2895,Z4047⟩,⟨Z820,(R u98 Z1942 98),Z3359,Z820⟩⟩,⟨⟨Z287,Z1184,(R Z2221 u123 123),Z3823⟩,⟨(R Z510 u66 66),Z1401,(R Z2644 u123 123),Z3959⟩,⟨Z691,Z1778,(R u126 Z2992 126),Z4091⟩,⟨Z922,Z2007,Z3467,Z922⟩⟩,⟨⟨Z331,Z1215,Z2265,Z3866⟩,⟨Z544,Z1428,Z2691,Z3981⟩,⟨(R Z775 u95 95),(R u34 Z1803 34),Z3113,Z4117⟩,⟨(R Z966 u81 81),Z2043,Z3578,(R Z966 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z982 18),(R Z2059 u112 112),Z3602⟩,⟨Z340,Z1223,(R u109 Z2303 109),Z3897⟩,⟨Z550,Z1436,Z2699,(R Z3999 u112 112)⟩,⟨Z780,(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z127 65),(R u93 (R u85 Z1051 85) 93),(R u34 Z2131 34),Z3680⟩,⟨Z382,Z1288,(R u127 (R u109 Z2420 109) 127),Z3919⟩,⟨Z593,(R (R Z1630 u31 31) u64 64),(R u127 Z2850 127),Z4032⟩,⟨Z796,(R u109 Z1887 109),Z3327,Z4155⟩⟩,⟨⟨(R u1 Z205 1),Z1135,(R (R Z2193 u47 47) u59 59),Z3761⟩,⟨(R u65 Z434 65),(R (R (R Z1367 u25 25) u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3944⟩,⟨Z617,(R u98 Z1739 98),(R Z2909 u128 128),(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3399,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z309,Z1192,Z2229,Z3832⟩,⟨Z522,Z1407,Z2655,Z3967⟩,⟨(R (R Z722 u77 77) u94 94),Z1789,(R u126 Z3003 126),Z4103⟩,⟨Z948,Z2013,Z3496,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z986 18),(R Z2089 u45 45),Z3617⟩,⟨Z344,Z1227,(R (R u109 (R Z2326 u77 77) 109) u125 125),Z3903⟩,⟨Z557,Z1440,Z2753,Z4013⟩,⟨Z784,(R u98 Z1836 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4137 u112 112)⟩⟩,⟨⟨Z139,Z1076,(R u98 Z2145 98),Z3688⟩,⟨Z400,(R u18 Z1306 18),(R u127 Z2427 127),Z3926⟩,⟨Z597,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4039⟩,⟨Z806,(R u34 Z1916 34),Z3337,(R Z4160 u117 117)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R (R (R Z1155 u21 21) u31 31) u55 55),Z2203,Z3784⟩,⟨(R u89 (R u65 Z452 65) 89),(R (R Z1392 u95 95) u123 123),Z2604,Z3950⟩,⟨Z671,Z1751,(R u61 Z2918 61),(R Z4074 u117 117)⟩,⟨(R u82 Z907 82),(R (R Z1983 u47 47) u55 55),Z3439,(R u82 Z907 82)⟩⟩,⟨⟨Z316,Z1200,Z2240,Z3854⟩,⟨Z529,Z1418,Z2678,Z3973⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1794 u97 97),Z3091,Z4108⟩,⟨Z952,Z2021,Z3539,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1000 82),(R u109 Z2102 109),Z3633⟩,⟨Z352,(R u93 (R u89 Z1262 89) 93),Z2342,(R Z3909 u112 112)⟩,⟨Z561,Z1446,(R u126 Z2794 126),Z4022⟩,⟨Z788,(R u98 Z1841 98),(R u126 (R (R Z3228 u94 94) u125 125) 126),(R Z4143 u117 117)⟩⟩,⟨⟨Z174,(R u18 Z1095 18),(R u98 Z2154 98),Z3721⟩,⟨Z404,(R u89 (R u82 Z1323 82) 89),(R (R Z2459 u47 47) u64 64),Z3933⟩,⟨Z606,(R u34 (R u1 Z1666 1) 34),Z2886,Z4044⟩,⟨Z814,(R u98 Z1936 98),Z3352,Z814⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u85 Z1167 85),Z2218,Z3792⟩,⟨Z497,Z1398,Z2623,(R Z3956 u117 117)⟩,⟨Z680,Z1769,(R (R Z2959 u123 123) u125 125),Z4079⟩,⟨(R u82 Z914 82),Z2000,Z3463,(R u82 Z914 82)⟩⟩,⟨⟨Z328,Z1212,Z2253,Z3862⟩,⟨Z539,Z1425,Z2682,Z3977⟩,⟨(R Z772 u77 77),Z1799,(R (R Z3096 u59 59) u64 64),Z4112⟩,⟨Z963,Z2031,Z3572,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1010 82),Z2117,Z3641⟩,⟨Z374,(R u93 (R u89 Z1273 89) 93),(R u126 (R u109 Z2363 109) 126),Z3914⟩,⟨Z565,Z1606,(R u127 Z2837 127),Z4028⟩,⟨Z792,Z1868,Z3318,Z4148⟩⟩,⟨⟨Z187,(R u82 Z1114 82),(R u98 Z2161 98),Z3745⟩,⟨(R u1 Z415 1),Z1349,(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z612,(R u34 Z1715 34),Z2897,Z4048⟩,⟨(R Z825 u112 112),(R u98 Z1943 98),Z3375,(R Z825 u112 112)⟩⟩,⟨⟨Z288,Z1186,(R Z2222 u123 123),Z3826⟩,⟨Z512,Z1402,(R Z2645 u123 123),Z3961⟩,⟨(R (R Z718 u77 77) u94 94),Z1779,Z2994,(R Z4093 u117 117)⟩,⟨Z924,Z2008,Z3488,Z924⟩⟩,⟨⟨Z332,Z1216,Z2269,Z3868⟩,⟨Z545,Z1429,Z2692,Z3983⟩,⟨(R (R Z776 u77 77) u95 95),(R u34 Z1812 34),Z3117,Z4118⟩,⟨(R Z969 u81 81),Z2044,Z3579,(R Z969 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
