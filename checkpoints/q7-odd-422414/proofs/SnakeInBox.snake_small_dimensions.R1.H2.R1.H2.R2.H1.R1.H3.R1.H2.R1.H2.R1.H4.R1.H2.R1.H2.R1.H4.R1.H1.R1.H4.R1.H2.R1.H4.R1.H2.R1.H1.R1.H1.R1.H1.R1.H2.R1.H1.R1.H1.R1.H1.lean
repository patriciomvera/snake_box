import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 1062952877763674252) (lf 113813011087502) (lf 7852679253)) (node (lf 3154239495) (lf 7852236853) (lf 12617996333166656897046) (lf 3211529)) (node (lf 6107144219) (lf 12685107371) (lf 123709890928797) (lf 3293509)) (node (lf 56628003282983) (lf 127007486173319) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 96218677297294) (lf 101553901283135817486237712) (lf 13872528070710125199416)) (node (lf 82209907429036952849072136) (lf 30239992635415) (lf 66526963769431) (lf 3195173)) (node (lf 981870491076804746) (lf 106115557187765) (lf 1843297) (lf 3408215)) (node (lf 819750800968704134) (lf 15638143177) (lf 199018852991018) (lf 1179664))) (node (node (node (lf 5033385995) (lf 133055269191766) (lf 5033385995) (lf 5033385995)) (lf 91880723694654925561987088) (lf 133605361377491) (lf 7852630077)) (node (lf 12013707411) (lf 35737953558581) (lf 51133398278219) (lf 3522863)) (node (lf 2214813711) (lf 11806492703664302850080) (lf 194621209362531) (lf 3514795)) (node (lf 1044936279962468488) (lf 113263389532298) (lf 62129454063665) (lf 1490998))) (node (node (node (lf 112710479093899) (lf 136355683172466) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 5973385237) (lf 8657969217)) (node (lf 3691175955) (lf 136902151184553) (lf 53332555816989) (lf 3359035)) (node (lf 106113677893777) (lf 56630151028807) (lf 1044962122311188646) (lf 3285391)) (node (lf 102266125508746) (lf 15906480269) (lf 1666395641519685682) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 105565599039546) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 62127843434569) (lf 13724918087124272185396)) (node (lf 96216999387275) (lf 16443154611) (lf 119311441748119) (lf 3522833)) (node (lf 6107127827) (lf 846779546229620890) (lf 1008927827197264028) (lf 3293511)) (node (lf 56628003266567) (lf 1035945575462789254) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 63228026200147) (lf 136905641107641)) (node (lf 87970662170764) (lf 1396146124410372118) (lf 12691900403601495457864) (lf 3326245)) (node (lf 1286173) (lf 103916399599773) (lf 106390194929471084095537232) (lf 3211609)) (node (lf 3288670247) (lf 50033081294923) (lf 7584194637) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 32439284441139) (lf 1089990970954121427) (lf 1711438234930348092)) (node (lf 14161207443) (lf 66524279136297) (lf 12765570287955625000986) (lf 3162419)) (node (lf 1288081172622163990) (lf 106115490054304) (lf 57731273482311) (lf 3342691)) (node (lf 3959791659) (lf 5436448843) (lf 13577380161131920359472) (lf 1753174))) (node (node (lf 112711552868493) (lf 133603213631667) (lf 14832804051) (lf 3195139)) (node (lf 5838921751) (lf 1116998273120780456) (lf 6510321749) (lf 3522875)) (node (lf 105563922071696) (lf 56630151012359) (lf 66528037642343) (lf 3506545)) (node (lf 4094009387) (lf 44535523106831) (lf 16443662515) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 123157785346106) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 62128917192781) (lf 136355885498580)) (node (lf 113811198713999) (lf 12685058197) (lf 972895731106496662) (lf 3391773)) (node (lf 85232590957988797898440714) (lf 35738222026781) (lf 6510338127) (lf 3457359)) (node (lf 100617059377319) (lf 7047028807) (lf 1080992019110232232) (lf 3539325))) (node (node (node (lf 92368641532038) (lf 126457662455886) (lf 92368641532038) (lf 92368641532038)) (lf 62126769446959) (lf 63228026183699) (lf 136905573990584)) (node (lf 3422724115) (lf 100617327796375) (lf 136904298930391) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 864795044384964764) (lf 123709890961569) (lf 3490139)) (node (lf 3825606697) (lf 50033081278475) (lf 7584194637) (lf 119856431841296))) (node (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 1089990970954113170) (lf 1056889)) (node (lf 7748434236364146507923) (lf 11511308765289750364200) (lf 14832853203) (lf 3359031)) (node (lf 1318945) (lf 696393) (lf 1612345848116068390) (lf 3457383)) (node (lf 3959775243) (lf 7315529805) (lf 1974504) (lf 1966192))) (node (node (lf 1171471) (lf 1089973376486105234) (lf 14564368533) (lf 3293443)) (node (lf 100065692762246) (lf 33539064422427) (lf 6510321693) (lf 3440961)) (node (lf 368681) (lf 12027736550504451858438) (lf 66527500754985) (lf 3424627)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 16309313715) (lf 123156980039726)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 11745444006) (lf 53331750363153) (lf 66528306077785)) (node (lf 927820697673220230) (lf 1499191) (lf 1777753) (lf 3473695)) (node (lf 120407060603019) (lf 4094124061) (lf 778331) (lf 3260753)) (node (lf 100617059360903) (lf 5973286921) (lf 7315480619) (lf 3441023))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 62125695672337) (lf 120410953392339) (lf 1990843)) (node (lf 3422773267) (lf 828762948696850582) (lf 1008925627905638600) (lf 3359023)) (node (lf 8117414157133615939732) (lf 35737953509409) (lf 15101264032) (lf 3318163)) (node (lf 11342766217) (lf 120410416455883) (lf 15906472108) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 133056342933606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11289920813158069854226) (lf 7852433491) (lf 8658034801)) (node (lf 116558702747794) (lf 106115288719529) (lf 1810525) (lf 3522871)) (node (lf 4362346513) (lf 1745101) (lf 128108608413863) (lf 3342697)) (node (lf 102815948431499) (lf 15906480331) (lf 64329148555315) (lf 102265050841116))) (node (node (lf 5301739535) (lf 7852171315) (lf 48934106587159) (lf 3482023)) (node (lf 1269787) (lf 1414163272302936090) (lf 123709890977997) (lf 3178821)) (node (lf 1482925) (lf 127008023060679) (lf 13282196222757367775272) (lf 3375481)) (node (lf 15906218155) (lf 13893189830) (lf 2007157) (lf 105565330604086))))) (node (node (node (node (node (lf 141838208024582) (lf 126456051843126) (lf 141838208024582) (lf 141838208024582)) (lf 1433647) (lf 53331750412365) (lf 7852679221)) (node (lf 5301723143) (lf 12416622771) (lf 12617996333166656798742) (lf 3326221)) (node (lf 32437539397651) (lf 12550824107) (lf 123709890863261) (lf 3342661)) (node (lf 56628540153895) (lf 127008023044231) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 1728595) (lf 13872528070710125068344)) (node (lf 88520417992845) (lf 1396146674501828646) (lf 66526426882121) (lf 3227941)) (node (lf 981886983818403986) (lf 106115557187757) (lf 53332555800657) (lf 3424599)) (node (lf 1035923583082487942) (lf 14564270217) (lf 199018181902378) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 136353804124246) (lf 5033517067) (lf 5033517067)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 7852499005)) (node (lf 14161191059) (lf 66524279136309) (lf 51133398212635) (lf 3178801)) (node (lf 2214780943) (lf 106115557171361) (lf 1884387) (lf 3539297)) (node (lf 1400875) (lf 119860459298954) (lf 13577380161132188991568) (lf 1523770))) (node (node (lf 112711552835723) (lf 102816485367955) (lf 7852499029) (lf 8657838145)) (node (lf 5838659603) (lf 864792845495992488) (lf 6241869909) (lf 3391803)) (node (lf 123705863938193) (lf 56630687899719) (lf 127558852591782) (lf 3375473)) (node (lf 102266259726474) (lf 1062970472097464460) (lf 1666395090623021106) (lf 123155772080156)))) (node (node (node (node (lf 9799024774) (lf 113262180548666) (lf 9799024774) (lf 9799024774)) (lf 25841409253391) (lf 62128917192783) (lf 136905641320661)) (node (lf 113809185431691) (lf 12685090997) (lf 119311441649815) (lf 3277079)) (node (lf 3959644171) (lf 1548349) (lf 995415378645057692) (lf 3342663)) (node (lf 56628540137479) (lf 1646665) (lf 132506789159081) (lf 3441021))) (node (node (node (lf 13355901063) (lf 117661569302606) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 63228026216531) (lf 136904835801273)) (node (lf 87970662170760) (lf 101717107957927) (lf 123709622509781) (lf 3162407)) (node (lf 51129237069837) (lf 106115557138589) (lf 106390194929471084095537184) (lf 3359067)) (node (lf 3825541159) (lf 5302231115) (lf 7584194605) (lf 105562780467216))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 981902380739747986) (lf 1711438234393477180)) (node (lf 12013756563) (lf 66524816023605) (lf 12765570287955624935450) (lf 3277107)) (node (lf 1288081172622163982) (lf 12953551008) (lf 57731273482279) (lf 3359079)) (node (lf 32438747488267) (lf 6241755211) (lf 16175169768) (lf 1785946))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 16443416787) (lf 3227907)) (node (lf 10256777044238822162438) (lf 1116998273120764072) (lf 53332555767837) (lf 3350935)) (node (lf 123156108116112) (lf 56630687883271) (lf 62129454243913) (lf 3539313)) (node (lf 7315234859) (lf 52232104534087) (lf 134706483716275) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 53331750395921) (lf 134706416484532)) (node (lf 113811198697611) (lf 16443220149) (lf 118761685926038) (lf 3359007)) (node (lf 102814874558611) (lf 4362575931) (lf 794719) (lf 3490127)) (node (lf 127005338443943) (lf 5973352521) (lf 1117020816129196200) (lf 3359103))) (node (node (node (lf 109962438189190) (lf 131955220676686) (lf 109962438189190) (lf 109962438189190)) (lf 62125695688721) (lf 12470404365078758055954) (lf 1121530463204868280)) (node (lf 1812127763) (lf 828762948696850582) (lf 136903762043081) (lf 3162411)) (node (lf 88521223397517) (lf 1581121) (lf 15101296856) (lf 3539291)) (node (lf 7046832169) (lf 5302214667) (lf 7584194605) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 133055940280416) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 1744981) (lf 1056881)) (node (lf 99516339626131) (lf 11511308769138242388008) (lf 14832853195) (lf 3424567)) (node (lf 2214830097) (lf 178126521466952) (lf 1612345298024710182) (lf 3178857)) (node (lf 10994520702001000833034) (lf 5436448781) (lf 16175169768) (lf 1982578))) (node (node (lf 1140973579) (lf 1482805) (lf 16443482325) (lf 3326211)) (node (lf 117657878806662) (lf 32439015923739) (lf 6241820701) (lf 3473729)) (node (lf 160532187676712) (lf 118211393167559) (lf 66528037642313) (lf 3309941)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 16309182643) (lf 131953073193006)))) (node (node (node (node (lf 4765048839) (lf 113262583201856) (lf 4765048839) (lf 4765048839)) (lf 96218677297294) (lf 62127843385361) (lf 66528305946681)) (node (lf 1187857) (lf 31339772796967) (lf 53332287348821) (lf 3490079)) (node (lf 120409073885339) (lf 4362575925) (lf 6376054863) (lf 3162451)) (node (lf 127005875364007) (lf 14564270279) (lf 6644391979) (lf 3473791))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 133605092925651) (lf 1794235)) (node (lf 5570256915) (lf 101167352037526) (lf 1117012018962530504) (lf 3408175)) (node (lf 8117414157133615939724) (lf 11806492703664571351088) (lf 123709823844512) (lf 3375457)) (node (lf 15637749927) (lf 113813212455051) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 11289920815357093109778) (lf 5704933397) (lf 8658034785)) (node (lf 116560313360530) (lf 136902151184567) (lf 53332555817045) (lf 3178809)) (node (lf 6509830161) (lf 14228750536) (lf 127008828350631) (lf 3359083)) (node (lf 102816082649227) (lf 13758980237) (lf 64329148424243) (lf 105563585773596))) (node (node (lf 43433863553039) (lf 4094107701) (lf 48934106488855) (lf 3514795)) (node (lf 1946378259) (lf 1414162721943142426) (lf 123709890977949) (lf 3195205)) (node (lf 12081004712) (lf 118210990497927) (lf 13282196226605859799080) (lf 3424633)) (node (lf 12684992653) (lf 113813011087502) (lf 8121131123) (lf 113261912113206))))) (node (node (node (node (node (lf 1138823) (lf 131953610063926) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 62127843434573) (lf 8121131093)) (node (lf 5301985295) (lf 12685058227) (lf 12617996332616565440534) (lf 3244303)) (node (lf 50031738724379) (lf 12550824091) (lf 1008927827197329612) (lf 3162439)) (node (lf 30239724199943) (lf 963883583378350214) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 26941189365777) (lf 50033618231379) (lf 13872528070709319761976)) (node (lf 88520417992841) (lf 1396146674501828630) (lf 66526963769429) (lf 3260709)) (node (lf 981886983818403978) (lf 106115557187741) (lf 53332555800609) (lf 3490135)) (node (lf 1035927981128999046) (lf 1044953874296258696) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 123159932829786) (lf 9597722763) (lf 9597722763)) (lf 91882494649641645356941328) (lf 133605092909203) (lf 1711438234930479196)) (node (lf 10403111059) (lf 35737953558569) (lf 50033349713947) (lf 3211569)) (node (lf 1812127759) (lf 106115490054304) (lf 1982691) (lf 3162467)) (node (lf 32438747504683) (lf 119860593516682) (lf 13577380161132188991536) (lf 1572928))) (node (node (lf 95118293082253) (lf 133602810945683) (lf 7852433429) (lf 3162371)) (node (lf 3691175943) (lf 1116998273120780468) (lf 6241869901) (lf 3473723)) (node (lf 123708011454621) (lf 56630687948871) (lf 127008761233574) (lf 3457393)) (node (lf 1417261) (lf 1695823) (lf 16443662563) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 53331750412305) (lf 136905641320629)) (node (lf 96216999387271) (lf 12416622741) (lf 118211661586583) (lf 3244315)) (node (lf 6107127819) (lf 35738222026805) (lf 6510338139) (lf 3342667)) (node (lf 10847144907794660253702) (lf 5436416071) (lf 136904835670185) (lf 3473789))) (node (node (node (lf 13356032135) (lf 119860592590926) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 50033618214931) (lf 136905574121688)) (node (lf 87970662154376) (lf 101717107957911) (lf 136903762043093) (lf 3211559)) (node (lf 51131384569883) (lf 106115557073053) (lf 106390194929471084095471648) (lf 3391835)) (node (lf 2751782921) (lf 6107537483) (lf 893005) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 63225878454323) (lf 1089988771796639890) (lf 1056863)) (node (lf 14161240211) (lf 66524816023593) (lf 12765570287405265141786) (lf 3309875)) (node (lf 1288081172622131214) (lf 12953518240) (lf 1612345848116297798) (lf 3408231)) (node (lf 3959808043) (lf 7315497035) (lf 16175169768) (lf 1835104))) (node (node (lf 774704907479523466) (lf 837769598330101906) (lf 14832836821) (lf 3260675)) (node (lf 118209782145171) (lf 1531963) (lf 6510321741) (lf 3375425)) (node (lf 123158188531868) (lf 12027664488512367419398) (lf 62129454243881) (lf 3359091)) (node (lf 4094042157) (lf 43435743043599) (lf 134706483585203) (lf 100067235512366)))) (node (node (node (node (lf 4764852231) (lf 131953878499386) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 62127843418129) (lf 136355885252788)) (node (lf 113811198697607) (lf 16443154581) (lf 118761685827734) (lf 3408159)) (node (lf 120407060603027) (lf 4094124085) (lf 6376087639) (lf 3539279)) (node (lf 100616656707719) (lf 7047094345) (lf 1117024664621220008) (lf 3383707))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 12470512451469814947858) (lf 136904768684216)) (node (lf 3422740499) (lf 101167352135846) (lf 136904298930389) (lf 3309867)) (node (lf 6936696433977169445004) (lf 35738222010401) (lf 123709823844512) (lf 3293533)) (node (lf 7046897705) (lf 6107521035) (lf 132507057627309) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 136354475212896) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 5973385299) (lf 1056865)) (node (lf 117108525670547) (lf 106115288719541) (lf 14698569931) (lf 3473719)) (node (lf 4362346525) (lf 1679561) (lf 128108608643271) (lf 3211625)) (node (lf 102816082665643) (lf 7315628109) (lf 1990771) (lf 2031736))) (node (node (lf 1140973575) (lf 3825639475) (lf 16443416725) (lf 3350935)) (node (lf 117659959222418) (lf 1414163272303001642) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 1417385) (lf 127007486189767) (lf 66528037642281) (lf 3342709)) (node (lf 12684992683) (lf 12322848423038629232654) (lf 133605898215603) (lf 136351119769646)))) (node (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 11745443982) (lf 62128917192721) (lf 66527500640313)) (node (lf 44533509398543) (lf 31339772796951) (lf 66526426882133) (lf 3522847)) (node (lf 120409073868947) (lf 4362575917) (lf 778327) (lf 3277139)) (node (lf 127005338427527) (lf 15638012103) (lf 199018853187658) (lf 3506559))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 118211795902611) (lf 16242131130)) (node (lf 5570453523) (lf 100617260679318) (lf 1117015867454554312) (lf 3457327)) (node (lf 8117414155484147122316) (lf 11806492703664571351072) (lf 1859683) (lf 3408225)) (node (lf 15637881001) (lf 120410282221707) (lf 62129722695729) (lf 1277980))) (node (node (node (lf 112709673787531) (lf 133057014022256) (lf 112709673787531) (lf 112709673787531)) (lf 102816619602099) (lf 6241853525) (lf 8658034753)) (node (lf 116560313417877) (lf 136901614297257) (lf 53332555817037) (lf 3211577)) (node (lf 6510092321) (lf 1630279) (lf 127558852821190) (lf 3391851)) (node (lf 102266259734699) (lf 15906611405) (lf 1666395641519816786) (lf 113260167282716))) (node (node (lf 3154239499) (lf 3825639445) (lf 47834326425623) (lf 3547567)) (node (lf 1946378251) (lf 103916399648939) (lf 121510733455517) (lf 3227973)) (node (lf 1368103) (lf 127008023109831) (lf 136905372803303) (lf 3449251)) (node (lf 15906349229) (lf 13893189774) (lf 66528306159701) (lf 117659958689846))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 26941189349391) (lf 53331750412361) (lf 8121131061)) (node (lf 81605370723237347941498886) (lf 12148170901) (lf 119311441748167) (lf 3490065)) (node (lf 3959644179) (lf 12550758555) (lf 1008927827197329564) (lf 3211591)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 62125695688749) (lf 63227757764691) (lf 136905641238745)) (node (lf 79724123619464) (lf 1396146674501730326) (lf 66526963769417) (lf 3309861)) (node (lf 981886983751221386) (lf 103916399665309) (lf 53332555735073) (lf 3539287)) (node (lf 1384489) (lf 1663051) (lf 925805) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 126458467762266) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 133605361344659) (lf 1711438234930479164)) (node (lf 12013723795) (lf 66524816023607) (lf 12765570287955625001034) (lf 3244337)) (node (lf 1288047087359016974) (lf 12953551032) (lf 1892455) (lf 3309923)) (node (lf 3154485291) (lf 1679437) (lf 13577380161132188794928) (lf 1687630))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 14564368595) (lf 3187075)) (node (lf 5838659591) (lf 1116994424628740264) (lf 6241869853) (lf 3506491)) (node (lf 123708011454609) (lf 47834057990151) (lf 1908841) (lf 3482023)) (node (lf 3288703019) (lf 44535523139599) (lf 16443662547) (lf 131951865233436)))) (node (node (node (node (lf 2617319431) (lf 119859250413626) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417102) (lf 62127843434513) (lf 136905641074869)) (node (lf 113809185431687) (lf 16443187381) (lf 118761685926086) (lf 3375389)) (node (lf 6107389979) (lf 35738222026797) (lf 6510338135) (lf 3359055)) (node (lf 10847144912192706764806) (lf 5973286983) (lf 1117024664621465800) (lf 3506557))) (node (node (node (lf 1188989886728839174) (lf 123159127523406) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 35737416622097) (lf 63227757748243) (lf 136905574121656)) (node (lf 1204243) (lf 101717107859607) (lf 123709622509769) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 7046766631) (lf 6107553867) (lf 892973) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 1089990970819895442) (lf 25636634718)) (node (lf 14161436819) (lf 11511056563710617616424) (lf 121510733439179) (lf 3326259)) (node (lf 1288081172219478030) (lf 630857) (lf 1612345848116297766) (lf 3424615)) (node (lf 3154468875) (lf 6241787981) (lf 1974508) (lf 1884262))) (node (node (lf 918828891648401546) (lf 1089971177462849682) (lf 16443449557) (lf 3285391)) (node (lf 118209782145159) (lf 33539064487963) (lf 53332555702301) (lf 3408193)) (node (lf 123158188531856) (lf 12027736546106405347334) (lf 66527500755017) (lf 3391859)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 16309313747) (lf 105564793733166)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 62128917192777) (lf 2039929)) (node (lf 783705509597364358) (lf 9002857885867424759956) (lf 118211594469526) (lf 3440927)) (node (lf 102814874558603) (lf 4094124077) (lf 6376087631) (lf 3244369)) (node (lf 127005875314855) (lf 7047159881) (lf 7315677259) (lf 3408255))) (node (node (node (lf 1812045835) (lf 136353267253326) (lf 1812045835) (lf 1812045835)) (lf 62126769446957) (lf 12470512453668838203410) (lf 1990875)) (node (lf 5570224147) (lf 101167352135830) (lf 136904298930377) (lf 3326251)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 15101296800) (lf 3342685)) (node (lf 12416524455) (lf 12175256455500821782538) (lf 16108069036) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 131956831289446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289668611578937106450) (lf 6241820755) (lf 1056833)) (node (lf 117110136283283) (lf 136901614297269) (lf 990912328639266970) (lf 3506487)) (node (lf 6509830173) (lf 1745097) (lf 128108608643239) (lf 3309929)) (node (lf 96218878664843) (lf 14832738507) (lf 64329148555347) (lf 100066027552796))) (node (node (lf 3154255887) (lf 4094074931) (lf 1761367) (lf 3449251)) (node (lf 117659959222406) (lf 1414163272303001626) (lf 123709890978005) (lf 3547567)) (node (lf 1482921) (lf 113812943986823) (lf 13282160193960348811304) (lf 3252619)) (node (lf 11611234445) (lf 113813078204559) (lf 1099011914909499570) (lf 102266795671606)))) (node (node (node (node (lf 11208302727) (lf 119859653066816) (lf 11208302727) (lf 11208302727)) (lf 11745411214) (lf 101553310987325458780586000) (lf 13872528070710125199448)) (node (lf 82209907429036952849072140) (lf 31339772698647) (lf 53332287348809) (lf 3178789)) (node (lf 120409073868939) (lf 4362575901) (lf 778319) (lf 3342675)) (node (lf 127005875298439) (lf 13490512009) (lf 199018853187626) (lf 3539327))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 62126769446929) (lf 133604958691475) (lf 7852630109)) (node (lf 10134659219) (lf 1515577) (lf 1794139) (lf 3506479)) (node (lf 2214813719) (lf 11806492703664571285536) (lf 7718363235) (lf 3490145)) (node (lf 15637749897) (lf 120410416439435) (lf 62129722499121) (lf 1425454))) (node (node (node (lf 95118293049483) (lf 136355548954736) (lf 95118293049483) (lf 95118293049483)) (lf 100617462112403) (lf 7852466261) (lf 8657969249)) (node (lf 1237015) (lf 136902151184565) (lf 6510321755) (lf 3309881)) (node (lf 35736342732817) (lf 47834058006599) (lf 127558852821158) (lf 3457387)) (node (lf 95669055742090) (lf 14832738445) (lf 1666395641519816754) (lf 117658213859356))) (node (node (lf 5301723147) (lf 7852204085) (lf 12617996333166656897094) (lf 3383707)) (node (lf 3959660571) (lf 12685107379) (lf 121510733389981) (lf 3260741)) (node (lf 30239724216359) (lf 118211393151111) (lf 132506789404873) (lf 3473785)) (node (lf 15906218125) (lf 13893157006) (lf 66528306159669) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fc63d982330fe1 0x1fbe119823f0fdd 0x1fbc3d282310f55 0x1fbe03b820e8f4b) (w 0x1a4a3a5c7950e95 0x219637688638f2a 0x219e427856910a9 0x1bb2434c5690f9d)) (q (w 0x2441fe486b8f2a 0x1bd633e86f490db 0x1bc4437c77d0ef5 0x21c608788108de3) (w 0x14ba439c7950d71 0x21de0ae88758a26 0x204a43cc5690c3d 0x1cea43dc847021e))) (q (q (w 0x21fe0a6887d90c6 0x220633f87930c9d 0x188a441c7950ef1 0x1cea3bdc6770ef6) (w 0x1e543c948858f2a 0x193c444c73b110f 0x1de2446c52f1117 0x21e42a6888f8e96)) (q (w 0x1e5437048918ad2 0x224e33c87508dc3 0x1dfe3bf88958aa6 0x193c443c8870ef1) (w 0x1ae244cc879112f 0x220c36846b990d6 0x226e0dd85949107 0x2a44ec02307fd)))) (q (q (q (w 0x1e543b1489f809e 0xf0a451c7931143 0x7940b948a586aa 0x1a72453c6a702f6) (w 0x1d0434348a98cfa 0x8323b4c7690d0f 0x21cc3b148ab830e 0x22be1188340915b)) (q (w 0x1e7a458c79d0c9d 0x1a7634e864f0cfa 0x22ce35e87670d31 0xada45ac35d07fd) (w 0x43c0a548b781be 0x22ee0e6820e9173 0x22f60ae81590f65 0x204440c84a11119))) (q (q (w 0x12843e448bf901a 0x230e30e85c89183 0x1cec3b183410a5e 0xdf442348c58dda) (w 0x1e0436448c79072 0x5cc12c869f0d93 0x232e16382a29193 0x23361ce85590b25)) (q (w 0x1852467c3130675 0xc5432348d1851e 0x1712469c6510c0e 0xca46ac22d0aea) (w 0x22cc0a5401f803e 0x2366141826c91af 0x5ca46dc6e10dd9 0x1bf246ec66f0d4a))))) (q (q (q (q (w 0x66c2af48df8eee 0x19bc37f835291c3 0x238e0ed800a8dff 0x23963c387890e79) (w 0x1cfa33fc67f0f09 0x1d9c38848e78e82 0x1c4e3a087128e23 0x1a4a33bc6770da5)) (q (w 0x1e24377467f8cfe 0x46400546938f0e 0x45c00546d3822a 0x1e5439548e98226) (w 0x1b9a475c73b0e57 0x1e2437148ed8cf6 0x1cc2478c69511df 0x1b4c40748ed91da))) (q (q (w 0x1cac3c248f391d2 0x23de33a870291eb 0xfe247cc6a906a6 0x1e6432748fb86fa) (w 0x23f60cd82188f33 0x1af247fc441091d 0x2409149018cf2 0x14744154123824a)) (q (w 0x1e5436841258a3e 0x1df439146d18dda 0x1a5a481c6970e47 0x1d9c3cd49058cee) (w 0x844483c64f0d7a 0x1b0633e86c09213 0x201a485c19b0579 0x1ff640087fd0942)))) (q (q (q (w 0x1a6a486c7890f0d 0x6ec0bd490f8cf6 0x208416388549223 0x1e0c35049139002) (w 0x14b248ac1730dba 0x1afa39fc67b0e7e 0x19ee34d82110cf6 0x1a9412d866f0d95)) (q (w 0x1a6e37c83528cdf 0x19d60b986750d51 0x9f61a9827d0e06 0x18c431a860d1221) (w 0x1a8635081728d4b 0x143e408850f1019 0x1f4a354c4430925 0x245e12889118c6e))) (q (q (w 0x2a48cc53f0f9d 0x1e54387491b84ce 0x1cb248fc73b123b 0x1c8639089218f12) (w 0x248e32b86511051 0xffa492c91505a5 0x1c4434c492786fa 0x195432888549253)) (q (w 0x196432f88549257 0x24be32987d0925b 0x25a466c1bb1199 0x24c61ff83f9009e) (w 0x14dc1fc83d706b5 0x19e434c814c9267 0x48c02b46bd8d7a 0x158a091c3d709f2)))))) (q (q (q (q (q (w 0x66c11049358336 0xffc1fe838900aa 0x10ac42349378126 0x21ac3c9493990b2) (w 0xc7c435c64f067e 0x207c21588269277 0x862413c63b0c72 0x154249ec5cf03f2)) (q (w 0x147c41b493f8ad2 0xb4648a82d09283 0x24563f181011089 0x24c4a1c1db0439) (w 0x1af635e8210928b 0x9c24a3c43d0925 0x87a4a4c2890bd2 0x3fc3f2494b8322))) (q (q (w 0x1d043ce494d9026 0x253e34e814c8f3b 0x24b4428865b10bd 0x25461d085d0925b) (w 0x21124a9c6790ec9 0x1d6a4aac7e309ce 0x255e3bc875b8f2a 0xbe24acc38107fd)) (q (w 0x257618c895b839a 0xb96174817705c9 0xba60ba817905cd 0x1dc24afc22f0681) (w 0x1e543b647718efa 0x1e560de85d08edb 0xd544b0c5930ba1 0x25962e785b912c7)))) (q (q (q (w 0x1924349c6930679 0x1ffc0c3884692cf 0x25ae28987cc92d3 0x18924b6c28b065d) (w 0x236c17b496f8ef2 0x1e043324971867a 0x5cc001869f12e7 0x25de0e381cf12eb)) (q (w 0x1de23b7c7890edd 0x73410949798eda 0x25f61d3859c92f7 0x1ae610786b9067d) (w 0x199633386650005 0x1d32333c77b0f15 0xac1ff474d91de 0x25fe2fd85e08ef7))) (q (q (w 0x1b8e37187890d75 0xbe24c0c2c70fa9 0xcbc1a3498391b6 0x261e0ba8177130b) (w 0x262640c81cd0fe9 0x12424c5c28504dd 0x314005449186ba 0x263e12882fa931b)) (q (w 0x192233ec67d0dd1 0xc643f046e98bf6 0x264e0c385529323 0x19124cac6e10f09) (w 0x19e436a499789e2 0x107411985c88dab 0x1c3e450870e9333 0x19e63b286790de5))))) (q (q (q (q (w 0x8723afc7670ebd 0x1b543a8476583ea 0x154c3a6898e8dab 0x1d4612882f68e9b) (w 0xd1a3aec7890eb9 0x19f417a476785b2 0x22b6456820e9143 0x1be438dc7810e35)) (q (w 0x266e1d180ac931f 0x7061cf839d0381 0x26763f9822f0f6d 0x26724cfc2030462) (w 0x169c325499d8f4a 0xdcc255835a9343 0xe1a4d1c4970926 0x269624b84930736))) (q (q (w 0x269e25783730929 0x1d3a4d4c5a70b8d 0x9c415b474f8efa 0x26ae1b9835a8efb) (w 0x1f6a4d6c4f906b5 0xb424b49af8632 0x11b41ad49b18052 0x9401683fa9367)) (q (w 0x26de1b983f8936b 0x26e625584af06b5 0xd6a4ddc37f092d 0x16942e749bd896e) (w 0x270612382bc937f 0xd6a4e1c1cd1011 0xa3c30949c588d2 0x26b24e3c62d0c6a)))) (q (q (q (w 0x14fc41149c989ee 0x154436a82a69397 0x18c40de85908dab 0x1d7c2d049cd8c5a) (w 0x152e2a585c4939f 0x274615b81b70345 0xa2c1a549d3857a 0x25cc37c49d5869a)) (q (w 0x25d237cc3530006 0xaf24b9c249049e 0x12ec29c49d784d2 0x18ba25dc35506b2) (w 0xa9c2a782bf0ace 0x23e647c817293b3 0x1f3a0e0c1c10711 0xe6c1c249db830e))) (q (q (w 0x141c1ac850893bb 0x142620e852e8a0f 0x2a4efc4410925 0x1e9a4f0c04b004a) (w 0x5ca3f6c7ed00ee 0xf7c053466f8cde 0x2796077800a93c7 0x21f429549e781da)) (q (w 0x27ae3c4869493d3 0x188a4f6c1670a6d 0x17ec443c64f110e 0x222e445852a93df) (w 0x131c4f8c9210f2d 0x195426f89f38c9e 0xec437c49f58a1a 0x12c424943a98752))))))) (q (q (q (q (q (q (w 0xa94482814c8763 0x27e60fe817a93ef 0x27ee32b831f0679 0x16724fec3dd0b71) (w 0xe7c01949ff8b4e 0x15f42e840218042 0x28060878148873f 0x2804396c9eb0e59)) (q (w 0x1c5a4f5c10f0996 0x107e20f835311be 0x109621684250df1 0x132a46fc4b51379) (w 0x5ea4dec3af0202 0x21f42974a0383ae 0x21f603c840d0296 0x1ef2502c0ff0291))) (q (q (w 0xca503c7a102a6 0x2b605680a9003a 0x132a504c37d092d 0x944984a0b89be) (w 0x12c1fe4a0d87fe 0x1ca4254405380a6 0x12a61a986fb0f06 0x1ca62b584170b85)) (q (w 0x5ea507c9050549 0x16042af4a1185c2 0x101c2974a13832e 0x193c3ce8724942b) (w 0x193a50bc4830f3b 0x13c44454a198f2e 0x287626f888a9437 0x1e1e3c387890f2d)))) (q (q (q (w 0x287e32287978c9e 0x5ea381c70306a5 0x1e143234a2185b2 0x1e4c44285289447) (w 0x1c963a087248f27 0x1e1e32787870c95 0x1e7a442c0e9142d 0x193c17d8a178cfa)) (q (w 0x1b6637b86d8944b 0x289e32782a50f3e 0x124a514c3190f0d 0xfe2515c48f0056) (w 0xbda516c3fd004e 0xafc1a64a2f8632 0x28ac1c3848e9463 0x28d624c848e9467))) (q (q (w 0x28de1fc8a2d0711 0x14ca51cc4b11399 0xa40d14a3b8962 0x52251ec2b5056e) (w 0xf742994a3f81d2 0x228e451864e9483 0x157a521c5690a99 0x1bf41a94a45832e)) (q (w 0x157c01683848dfb 0xe042b24a478aba 0x157444d85649493 0x292e2be862c9137) (w 0x14b2526c02507fd 0x43c17d4a4f8e76 0x294e0dd859094a3 0x132a52ac5f90c91))))) (q (q (q (q (w 0x1c041a94a57821e 0x296628c864e8e03 0x23de1a988f70d61 0x15ea3b9c7730c11) (w 0x296e2a68553035e 0x193a52ec4b11465 0x247c29647938f26 0xd4a52fc07907e2)) (q (w 0x1d04398498f931e 0x1d0650b864e8e63 0x28ca50bc0e90549 0x1d0417b44ab8956) (w 0x2964444852c94c3 0x27c4264488989be 0x11b429c49f18c9e 0xd941f74a598a6e))) (q (q (w 0x2996063800a94c7 0x52a533c37d091d 0xd741f94a6980f2 0xadc01482b494d7) (w 0x29be16d863094db 0x267200fc1b9003d 0x196443c41b98666 0x21de331887690f3)) (q (w 0x282a4cec5191401 0x196446a4a018a1a 0x224632c889091ab 0x14ca284c65f0a11) (w 0x140c0914a0b8a02 0x21f628f887c8247 0x24ca538c50d1439 0x195c49d4a7386aa)))) (q (q (q (w 0x222628988889277 0xa462c65d1189 0x19cc00146718ce2 0x19a633480028ce7) (w 0xa335c66b0005 0x1a7c0b940038cda 0x1a7e35181728cdb 0xd4a0b9c6a702e5)) (q (w 0x1e7c32743538df6 0x193e3cd864e8d47 0x1a22348c7890d21 0x1e043a246898dee) (w 0x1bde3c087048d4f 0x1aca355c7810d55 0x1e0c33446b38f02 0x1a863c186a08cd3))) (q (q (w 0x19aa1a9c78306a5 0x1ddc34f466b8eee 0x1bee3bb86fc8d3f 0xa37ec7610e31) (w 0x1ce438440038ec2 0x1c2639c87348e0b 0x1c02338c7390ce1 0x1bac34147018e72)) (q (w 0x1ac637586b08d07 0x1b3a35bc6eb0d6d 0x1bac33946cf8dd6 0x1bae32b88ce8ce7) (w 0x27aa38cc51d147d 0xf7c09147358a32 0x1ce600289368247 0x29c23a2c15b10f9)))))) (q (q (q (q (q (w 0x147444247618caa 0x1e0632a88888eef 0x1c02287c50f117d 0xfe23c1c4a3093a) (w 0x5141fa478986ba 0x1c8c38884cd090a 0x28643cc864f1242 0x1e7e0fa817a8f37)) (q (w 0x258243ec3af14c5 0x173c442c5b902ea 0x22fe0828a2e9113 0xaf2467c2ad11b1) (w 0xc4419e4937804a 0x27ae1ee85ce92c3 0x23e2517c39311f1 0x274a51fc56f0ae2))) (q (q (w 0x1bb2531c0070192 0x228c2e34a719102 0x29de17885a094eb 0x28da53cc6710d99) (w 0x40438c4a7b8772 0xfd4494814a94fb 0x2a0602783c294ff 0x19ca541c3ff07f2)) (q (w 0x534542c0e701c6 0x2a2618e8674950f 0x41432588f50995 0x292a545c31909ce) (w 0xcb41a54a8d8c16 0x2a464908a18951f 0x112a549c4e71379 0x19cc3a44a958192)))) (q (q (q (w 0x58c29b4a978a82 0x77a54dc5031533 0x29c41a04a9d809a 0x20c2048424953f) (w 0x19cc38f4aa180fe 0x2a960e488f89547 0x125a53ac5a714e9 0xe0c24b4aa7888a)) (q (w 0x22c448781489553 0x2ab6185834a9557 0x1922557c4310751 0xafc1a44ab18f0a) (w 0x284616f8a109567 0x192a55aca710679 0x165c3224ab7937e 0x2ae648684c70bba))) (q (q (w 0xffa55dc71107e9 0x13c0028abd8712 0x176c2644abf8786 0x1922560c649117e) (w 0xafc1a34ac38bb6 0x2b1e06f8494958b 0x15da45bc247116d 0x2b2e3508ac98eaa)) (q (w 0x14fc43c895713fd 0x1c445a49578bf6 0x5ea567c483159b 0x16c447c4ad18656) (w 0x177a2d9c5b315a7 0x16bc47c4ad5848e 0x2b66191834a95af 0x170a56dc8a30b85))))) (q (q (q (q (w 0x1c2c1b74add8b4e 0x15f45234adf8ce6 0x2b8e211849295c3 0x2b0627381051581) (w 0x2b9608084e70991 0x125a531c0cf14c5 0x9c24b4ae786ba 0x263e4c7843495d3)) (q (w 0xdc24f9c3af13e5 0x239c2944371802a 0x1e4e205879295d7 0x1c2a576c1b50aed) (w 0xd6425e4aef8ce6 0x2bce2d3864495e3 0x131c1ae8423091d 0x123c064844e95eb))) (q (q (w 0x15fc2ae4af7892a 0x14f42ef4af986f2 0x2b261a98ac895f7 0xfba57ec39d0b95) (w 0xfba1b8c3f106e2 0xf0257fc3cf0796 0x9840bd4b0187b2 0x187c57686229607)) (q (w 0x2c1614e825695db 0x2a57dc24715f5 0x3bc5544b078192 0x2c261cd84bc9553) (w 0x1672585c35d0929 0x1d62586c3d50796 0x17ec5794b0f8cea 0x2c4e357818c9623)))) (q (q (q (w 0x2c562b2839d0abd 0x1252589c6711625 0xdec1ad4b178706 0x2bc61aa8af086f7) (w 0x1baa58cc6ed0681 0x21aa58dc23d059a 0x16942e94b1d8626 0x2c861b2847e963f)) (q (w 0xcea591c61b0c91 0x18142d982cd047a 0x2c9632586490c0e 0x1014593c5b10b85) (w 0xd5c1bc8af69653 0x2cb62bf85d09657 0xad2597c0df15c5 0x13f41ad4b3184d2))) (q (q (w 0x9542f044fd89fe 0x1cfe39f88b089ff 0xb6c1a34b338816 0x2396472864a966b) (w 0x2cde27883190a5a 0x157c2ae802d0341 0xaec14182709673 0x12643184b3b857a)) (q (w 0x10bc0718484967b 0x2d062c3835a967f 0x2d0e25984ad06b5 0x291a5a2c5830ab9) (w 0x271a5a3c55d0736 0x15f45258b4988e6 0xd5c2c389c69497 0x2d3630986309697)))))))) (q (q (q (q (q (q (q (w 0xcfa5a7c3130679 0xabc0d04b518626 0x12542b08029036e 0x2d4e33886ae8ac3) (w 0x126c380875714b5 0x158431a4b55893e 0x2d5e356818c8ac3 0x74a5acc5bf0c95)) (q (w 0x17725adc66d0d66 0x15725aec7990ee2 0x99c15e4b5f8ace 0x2d8e2b3855096c3) (w 0x12a25b2c2d70c61 0x12c0054b6788a6 0xc34580ea96d3 0x16440bb861281d7))) (q (q (w 0x2abe2148aae8d17 0x65c5b5c25d02f5 0x23ae47584ca96db 0x1e763ce842b1641) (w 0xada590c60d16c9 0xd6425c4b658912 0x102c56e4b6f86aa 0x2dc6191834695bb)) (q (w 0x2b025b9c00501e1 0xdf42ae4ac18632 0xfe41cd8a3696eb 0x2de629f854c96ef) (w 0x1b125bdc60f0c61 0x1252362c2430d42 0x2a5bec37f113a 0x68a5bfc08f0116)))) (q (q (q (w 0x18ca5c0c5890afa 0xdba319c5f9057e 0x2e0e240847f0032 0x2e161ab837315ed) (w 0x28225c3c04d07f9 0x1c1c1b64b8981da 0x2e2e2a783530036 0x19d2383c3530e0d)) (q (w 0x153a5c6c237047a 0x5322b8c5710306 0x9d44644b8f81d2 0x47408f800a9723) (w 0x2e4e1d383fc823b 0xd225cac0250341 0x1c043b94b9785b6 0x2e661eb89b28ee7))) (q (q (w 0x2e6e140845f0ee5 0x124a5cec39d07f1 0x19125cfc44501da 0x172a5cdc64b1736) (w 0x2e862be88fb07b2 0x17425d1c48707f1 0x2e9e1ad8ba58b0e 0xdf447d8a8107fd)) (q (w 0x2d5e0d48b569503 0x22125d4c3731505 0x7f41a5488587b2 0x221644285ce9757) (w 0x18dc541839d0ba1 0xf5c4e24bad86aa 0x2ebe3658256938b 0x15345d8c5670ba1))))) (q (q (q (q (w 0x135a5d9c3ff06ba 0x29225dac49707ee 0xe042b14bb7833e 0x119c2274bb9833e) (w 0x12540648a669777 0x3145044bbd86fa 0xe8444d4bbf819a 0xed43394bc18aba)) (q (w 0x2d161ba8b449787 0x14bc31285c10681 0x2204473886f0dda 0x1202297c8b10f32) (w 0x10ac23f4bc58856 0xdcc222848e978f 0x131c39084849793 0x23b647682f88e43))) (q (q (w 0x1c0a5e5c39b1505 0x2f3e12b8bcd8d9e 0x15725e8c67d05f1 0xb8431a4bd38afa) (w 0x2396472852a97ab 0x184a5ebc32102f5 0x2f6e3178bd988de 0x2f7630386050b65)) (q (w 0x2c1a5efc1050991 0xdfc24a4be18052 0xf4c230827c97c7 0x4c409781b103de) (w 0x247453584948263 0x9f618c864a83df 0x26a21e9c37f07fd 0x2e446444618cf2)))) (q (q (q (w 0x29ae04983fc8cf3 0x2f96194832702f5 0x2f9e083810b0ce5 0x2fa6165831b0679) (w 0xc6c19e827f0c91 0x88c114866c97d7 0xc4c4c18b5097db 0x42408686709307)) (q (w 0x140c280835a97df 0x5ca5f9c53317e3 0x17725fac2230452 0x14f45af4bf78bf6) (w 0x2fe6046821e96bf 0xcac5fdc32d02f5 0x43c475852897fb 0x2ffe04a800a91d7))) (q (q (w 0x119c2254c018126 0x26b623689ac9807 0x2a52602c1e10431 0x44c09c4a9588ce) (w 0x302633188b0980f 0x301a605c091043d 0x223c2a84c0781a6 0x6ec0d2488f8c4a)) (q (w 0x303e0c98218981b 0x1ba5ebc32317ad 0x4e609b813903f6 0x199a608c10512b9) (w 0x14640a54667857e 0xdd41ad4c138202 0x2da60628b68982b 0x268260bc17d0441)))))) (q (q (q (q (q (w 0x306618c895d132a 0x306e1bf808f07fd 0xfe260ec17d0421 0x2d243164c1f877e) (w 0x271c34589cc9693 0x308630088f88d17 0x125260ec6c11839 0x1772611c48f17c2)) (q (w 0x22b24bcc87912f2 0x1252456c9a9039a 0x7e40bd4c259776 0x30a62d78646984f) (w 0x25d2615c4431349 0x11845a84c2d83d2 0x66c15d4461847e 0x15940dd81a0985f))) (q (q (w 0x1b8c17c4c318aba 0xc440af833e9867 0x26ec2338494986b 0x7344084c3786fe) (w 0x14f42d14c398c76 0x1b8e37182f49877 0x30c261ec37d0ac9 0x14fc3a64c3f86fa)) (q (w 0x1df23a6c187039a 0x2cec0d18177036e 0x6240c089748efb 0x310629f85dc8303) (w 0x1a2a621c2330f51 0x1c1c1b64c4586e6 0x311e31d87c28e0f 0x832624c76f0bc1)))) (q (q (q (w 0x9441514c4b8d82 0x313e24383fe989b 0x31461d0839d0929 0x314e3be80251675) (w 0x1592371c6e30425 0x2ea262ac025004e 0x15142b24c5786aa 0x316e0c3884e98b3)) (q (w 0xffa62ec37707fd 0xbd262fc5d1073a 0x173a630c249062a 0x5f44e049f993f2) (w 0x318e1eb83c29383 0x5ea632c39d0711 0x169c3234c678402 0x31ae239863098d3))) (q (q (w 0x177a636c39b0711 0x1dc3d64c6f8a7e 0x12c40924c71810a 0xd941f94c7392d6) (w 0x31de20785c898eb 0x253a483c9070425 0x61c4844c79810a 0x31ee3b0881e9213)) (q (w 0x1f9a62dcc5b1001 0x3a42404c7d9436 0x20840ad87aa98ff 0x320e26f87ca9903) (w 0x321640580ff0fb9 0x321e40a80ff0fcd 0x1e82644c4f10a55 0x3a44fb4c8b883a))))) (q (q (q (q (w 0x323e32985c2991b 0x1a8a648c40b07e1 0x324e18988a19142 0x1ad264ac0851035) (w 0x78235ac1d30ce2 0x326610c8c9783ea 0x278610e89e10431 0x9ba0f7c1ef0e75)) (q (w 0xfc264dc3090c72 0x2c541c2470f8e1e 0x327e0db8218993b 0x20ca650c35d0ac9) (w 0x5ea651c40d083a 0x31442c94ca585aa 0xf0426b863c994f 0x32a60db81a48783))) (q (q (w 0x32ae33a87490a81 0x14da656c3af07dd 0x2aec3974caf8a06 0xaf255dc4c706ba) (w 0x18e42274cb18332 0x32ce24b849508ce 0x1f8265ac2d91949 0x20d265bc4df09e2)) (q (w 0x17ec3e94cb98bf6 0x32f62fd87b89977 0x326a65fc3650ff5 0x200a660c309018e) (w 0x18e43e94cc38a7e 0x331e1908348998b 0x327a664c3070441 0xf7c0374ccb8602)))) (q (q (q (w 0xd541ab850a80df 0x255665b8954999b 0xd32667cccd0a6d 0x126429a4cd185c2) (w 0x28ac0784cd389b2 0x67410f4cd58926 0x15142af4cd798aa 0xa410f4cd98c72)) (q (w 0xe845294cdb8046 0x337e317863119bb 0x11bc1ab8a530c69 0x28ba670ccdf0c26) (w 0x7b40d8827b079e 0x171432386450b86 0x3c01745c38ca6 0x102c296400f8732))) (q (q (w 0x87c02681e0805f 0x28be0db8175193e 0x8c4671c5690b89 0x9d405a8b0499cb) (w 0x339e2be85cc960b 0xebc458871307e1 0xebc2654ce98a2e 0x2bdc003838699d7)) (q (w 0x169c56d4ced889e 0xe842ca4adb8ca6 0x167a677c62b037a 0x16142af4cf1839a) (w 0xe14003844a99e7 0x32415b8c0c8897 0xb6c5b84cf5800e 0xe241eb8a8299ef))))))) (q (q (q (q (q (q (w 0x195c4104cf9946e 0x22543274cfb8caa 0xb461148958a7e 0x33fe0fe85ce99fb) (w 0x1f32680c2db0c69 0x34163ea8d038942 0x9c2683c2d90699 0x17b614485ed019e)) (q (w 0xad2682cd050f91 0x17b415b4d098512 0x3436076800a9a17 0x343e247839d1465) (w 0x9c2688c04d0431 0x344e15d82b5018e 0xad2688cd11043d 0x87a68acd1305fe))) (q (q (w 0xf0c1fe4d178376 0x16242e84d1986aa 0x201420587fa9a37 0x347e4dc85389a3b) (w 0x19ca690c0850ff5 0x2a52691c70300fa 0x22f46404a958912 0x320668187c8917b)) (q (w 0x2d42007c1ad001d 0x146452b41ad8cae 0x26a632989a894af 0x1ba25a8c327180d) (w 0x194c4d046e98ca2 0x31fe28e8c7e980f 0x32c25e2c5151789 0x145c4de4cb181de)))) (q (q (q (w 0x21f628b887c937b 0x29a2572c51915c9 0x145c5494a698a3e 0x22e628c88b89527) (w 0x2cfa681c4b31655 0x19445f44b3f8a3a 0x2e3e28e8b8e97d3 0xba604c5131811)) (q (w 0x1964672402f8cbe 0x29ce1ac8a7299cb 0x1e7256ec65f15b9 0x194c60c479d8a2e) (w 0x118633084609833 0x27ba44cc6591131 0xd5453d49ef8ca2 0x1e4e32f879294f7))) (q (q (w 0x1c824b3c65712cd 0x195c5f547218a2a 0x2a1e28e8a8697d7 0x1e6a287c92d0a1d) (w 0x1c07b479b8a3e 0x197c39440f581ea 0x1ca63298b2881ef 0x2e12496c515178d)) (q (w 0x14446484b298966 0x324631d8cb2978f 0x2c42017c511005d 0x195c4c14b118cb2) (w 0x1e4e28887929307 0x2cda4f9c51713e5 0x195c58e4b378caa 0x324e32b8c92963b))))) (q (q (q (q (w 0x21a456c6531159 0x2ba2659c66b0d0a 0x66459d4ae98046 0x325e64b82169a4b) (w 0x153a693c1f311f1 0x15646064d298a7e 0x10343ee4d2b805a 0x7e40f04d2d8f46)) (q (w 0xd1a697c2191a22 0x31941fc4d3185aa 0x34d61d78a8a9a67 0x87a69bc3650aa1) (w 0xcb465a4d3982fa 0x68a69dc34d0696 0x345469ec271000e 0xe1c24a4d3f850a))) (q (q (w 0x350e01182ba9a83 0x1cf46a2c90d180d 0x35260cd8cde9a8f 0xe226a5c5a70b3d) (w 0x1541fe4d4d9a32 0x35466a482ba9a9f 0x16526a9c05113c1 0xb3a6aac55f162a)) (q (w 0x14e2167c6a10dba 0x1b7625d85371366 0x14ca4d9c6371099 0x2c3c2bc4d5788d2) (w 0x3566149862e961f 0x356e3d9840f105d 0xada6aec0930015 0x1ba26afc62f0512)))) (q (q (q (w 0x15a44304d618632 0x32742b24d6390b2 0x21145e2883a993b 0xebc2664d6590a6) (w 0x35a62fb87d29acf 0x168a6b5c5fb1081 0x64415a4d6d875e 0x35c618583469adf)) (q (w 0x35ce57288f50c91 0x2406281df0611 0x35de28189b89aeb 0x3ca6bcc4cf091d) (w 0x32d46634d7b8056 0xc8c65a4d7d82f6 0x36061a6834b1aff 0x18e43e985fb0fa9))) (q (q (w 0x1da63b480a09b07 0x21326c2c5fb10b9 0x2d6a6c3c7eb09ce 0x36414b4d8983d2) (w 0x362e2fd880681b3 0x16426c6c4730d15 0x15a43104b9d973a 0x36462208a2a9b1f)) (q (w 0x3ee07e80fb0ce5 0x26a252aca550c61 0x9741844d9392a6 0x44c1844d95864e) (w 0x12646804d97864a 0x366e01582ba9b33 0x9a45988029056d 0x6545b582b69663)))))) (q (q (q (q (q (w 0x2e343814d9d8052 0x368625880f29b3f 0x2da26d1c48b01e5 0x336c0054b698046) (w 0x32c46864da5818e 0x34360128d429963 0x184a6a1c37707f5 0x36526d3c26904ba)) (q (w 0x31415b4d95822e 0xada6d4c2670612 0x66c15a4dab81da 0xadc5b682ba9b5b) (w 0x19443cb86e896db 0x36c65ed8d009b5f 0x17e45374db38b12 0x2ac64408ab09b6b))) (q (q (w 0x18bc5eccbd90c69 0x36e617085851b6f 0xfd26ddc2510549 0x1f226dec8b10e26) (w 0x2ef40054dbf8a3a 0x370626983f8977b 0xdcc4dc8d7907f1 0x13e427b835b1b7e)) (q (w 0x18e43e14d7992d6 0x371628c87ca9b87 0x17ec4884d799af2 0x372628f87c69b8f) (w 0x61c3fd4d799af2 0x97c15a4dcb9062 0x373e07f87e09b9b 0x19ec6e8c14b1172)))) (q (q (q (w 0x374e07487c08cf7 0x211a6eac57d1671 0xebc4224dd78a7e 0x43c6e74dd9905e) (w 0x1cd61d787349b9f 0x1b526edc0e90f91 0x7343fb46d5830e 0x377e06f84929bbb)) (q (w 0x22326f0c28d02f5 0x1467e4de38cb6 0x37960f0821c99fb 0x1f626f3c005004a) (w 0x376c3e04de98202 0x83c45988b89bb7 0x37ae03b87a09167 0x28f26f6c48b168d))) (q (q (w 0x1dc4594d3f9a7e 0x312e62586a29167 0x37be1ce83a111fd 0x21fe017808510fd) (w 0x193a53fc51f14fd 0x3a41534df18ca6 0x83401d8c2c9be7 0x11bc4684df58422)) (q (w 0x37e6118833e9bef 0x37ee0d5827f02e5 0x20ba6fec2db0569 0x1cb45724dff810a) (w 0x35963928d649c03 0x96430486cf0ee9 0x17e459e4e0384f2 0x1340228c66967b))))) (q (q (q (q (w 0x267c3d28824808b 0x198432e885e8f4b 0x319e2d38cf0933f 0x35ca54fc2c7153d) (w 0x35ce18f84e70cae 0x29d2702c0c70925 0x132a703c653081e 0x5f46aa48ed91da)) (q (w 0x382e10e87be9c13 0x43c706c0770295 0x22ce0e688b29c1f 0x1c0244bc8970c41) (w 0xc6c5444e1189d2 0x2c9e2088b269513 0x1cfa709cb8d0ee9 0x13a43814b5996b2))) (q (q (w 0x384c3044e1589da 0x2a243234e1384fe 0x28562538a149c2f 0x344a708c4ed1c21) (w 0x1d1c2a04e198baa 0x17ec3038caa9c37 0x29260ce8a489957 0x63a70ec1b5161d)) (q (w 0x387e106820f0026 0x3552710c0170319 0x19d268bc55f1a2e 0x1912711c2c90586) (w 0x34144434e259c22 0x188432085c49c4f 0x19b43558e1e9c53 0x38b603883fe9c57)))) (q (q (q (w 0x2e4a717c08f12b1 0x2244a14e3180e2 0x38ce3af859e9287 0x87271ac4df0a59) (w 0x19cc70a4e378126 0x38ee01080a69c73 0x25471ec199043d 0x1e14591888a9c7f)) (q (w 0x285433a8e151102 0x220439d8be9067a 0x2f82720c8810dda 0xefc1fe4be1877e) (w 0x10d2722c08b1c87 0x42c3324e4788aa 0x392e2be862e9c93 0x253a679c19319e5))) (q (q (w 0x3fc3ef4e4d81be 0x169c7198df09c9f 0x2f465e886a29ca3 0x2ad2729ca7b174d) (w 0x153a289c51302ba 0x103439f4ab5947e 0x192c2cc84ca9cab 0x395e0e1821c8b33)) (q (w 0x18c272cc071043d 0x38d272dc60d05be 0x199271ac653083a 0x70c10d4e5d81ca) (w 0x398614183469cbf 0x10446cf4e63850a 0x399625287029b3f 0x19b2733c0251819))))))))) (q (q (q (q (q (q (q (q (w 0x25ac7134e698d56 0x39ae34e8a689c4f 0x153c2a983910af5 0x25441ee835a9cdb) (w 0x93c5124e6f8b9e 0x5141544e71820e 0x5fc4ba4e738426 0x42c18b8e73030a)) (q (w 0x31847388a2505ea 0x1a8c33e86d90d82 0x39260838e489ce3 0x19b2739c5a70b89) (w 0x38472e4e759c92 0x39de27c88de9cbb 0x72c0c2817f12e5 0x129c2944e79838a))) (q (q (w 0x5ec16f83489cf7 0x137c3244e7d97fa 0x22860e688a09cff 0x14e2740c2e912d9) (w 0x14dc2818e8391be 0x20403e86709d0b 0x17141ca85789d0f 0x7ce0f681f30b8e)) (q (w 0x5ca744c46d1cdd 0x20c5f34e8b9d0e 0x3a3e7088bf49d1b 0x3aa748c3af14ad) (w 0x16d45a04e93802e 0xbd25a0c5cf0ba2 0x2e45c84e95839a 0x8725c8c2f905ea)))) (q (q (q (w 0x34446d24a039406 0x36960cd8c2f056a 0x3a5e66f828919c1 0x301274cc53f0bc5) (w 0x6f45224c059a22 0x3a6e0be8550948b 0x39b274ec3a707f5 0xad274fc6750eb2)) (q (w 0x2c72750c2850516 0x13ec54c4ea38462 0x296473785389d4b 0x21445c4e6f8a6e) (w 0x3aa67438bf49d4f 0x1682755c1911a25 0x237c29a4e319c62 0x5f406f82ba9d5b))) (q (q (w 0x22ea757c213029a 0x383a619c1cd1866 0x27a632a84df13d2 0x1f5a758c5fb0fd1) (w 0x10ac4bf4eb3858e 0x96e53c825a9d6b 0x217a53cc4df1099 0x1a340884eb7937e)) (q (w 0x19c45fa41118cd6 0x3ae61b288948d1b 0x1efa75dc095043d 0x2e412d4ebd843e) (w 0x3afe11d834084b7 0x283e0748a0f0e31 0x19b2760c0470279 0x20c0884ec38582))))) (q (q (q (q (w 0x7f46734ec580fe 0x3b1e04a822099cf 0x1eda764c0770f45 0x3b2e65187ad0816) (w 0x2fba766c5850ac5 0x11cc6d34ecf8102 0x3b4e03c894e9da3 0x2ac276ac65310a1)) (q (w 0x75410e4ab189be 0x3b664c087c09daf 0x53276dc9810f89 0x8c44354edd810a) (w 0x1cc423c84c89dbf 0x3b8e45185c89dc3 0x11541e480811a45 0x13242658c130862))) (q (q (w 0x222c49083931152 0x138450c873f0d46 0x3b845554d238202 0x1ae2770c88b1162) (w 0x2c0235cc22f00f6 0x3ae442d4b0180aa 0x137c3d84eb990c2 0x3b9e18f87e69dcb)) (q (w 0x3ba63f381011091 0x13ae27784eb0e05 0xaea277c4a50d35 0x22a46094c1d983a) (w 0x3bb618f8dae9dd7 0x2aaa770c10f1dc1 0x37c60e4eef821e 0x1f7260ec94f0d46)))) (q (q (q (w 0x344a778c82d020a 0x7345e84ef3832e 0x243c10388b89deb 0xc4c4588b1d17a2) (w 0xafc15d4ef7821e 0x3be6108834102fa 0x1ffa77dc57d0c69 0x1be277ec83901d2)) (q (w 0x243c6094eff8212 0x3c0e1c7836e9e03 0x1cfc49083c90995 0x28f2782c4dd1432) (w 0x1c0904f0796d6 0x2a2470a4121800a 0x1400381269e13 0x3c3608787f69e17))) (q (q (w 0x1082787c1bb1a25 0x1dca788c6fb0e2e 0x8c454f4f13872a 0x1aac0c74f158cba) (w 0x195c77b4f1797da 0x3b7e3308ede9def 0x298278ccda70c61 0xebc3ee4f1b84a2)) (q (w 0x39ee2038e7a9e3b 0x2abe2658aaf0991 0x20ca78fc1871a6d 0x3acc3f54f218b4e) (w 0x1fec16388369d67 0x3c96306862e9e47 0x1be2650c17d1941 0x7345284f27884e)))))) (q (q (q (q (q (w 0x17360fe85cc94a3 0x10ac5e2813f0991 0x4341da84cc9e53 0x3ae675c88369e57) (w 0x178a796c1871a51 0x3bac39944c5898a 0x3cbe07f895c9dd7 0x2052798c8190fd6)) (q (w 0x1ec4564f33839a 0x3cd641787b31ab6 0x202a775ceeb1525 0x7343714f37810a) (w 0x310e62188148dc7 0x3ce641982330f59 0x1e8a79dc0ff14d1 0x8cc79ec7a901fe))) (q (q (w 0x393c4064f3f990e 0x27a60ad89e89c9f 0x1924058845b1c05 0x4bc45f8ae51582) (w 0x1a444778921121a 0x1dc0a98c130d2a 0x5743e240b18632 0x1f2c75387c288b7)) (q (w 0x1dc60e4ac18f8e 0x3d060ab87bc983b 0x3d0e426810f1031 0x14b43e3840d0f41) (w 0x3d1e03b87a89e8b 0x1f1a7a4c4f10fd5 0x137c7a24f4b810a 0x3d3e6f5814a9e9b)))) (q (q (q (w 0x1f0a7a8ce0d0f5d 0x222a7a9c7bd01fe 0x5846684f5592aa 0x3d660b0834c9eaf) (w 0x14b43e3840b0fa1 0x3d760ad87a09eb7 0x3d527afcad902f5 0x1e4c3e84f558a42)) (q (w 0x3a8468947938f8e 0x3d8e790864a9ec3 0x3d964218d6b0c91 0x2b3a7b3c1610689) (w 0x2b3e3cc894f0e46 0x2aaa7b4c1610695 0xd1a7b5cc79190a 0x15f46d88f6d8526))) (q (q (w 0x22327b7c2db1c96 0x307c0054f718816 0x2aa4504837d01da 0x307e19683469553) (w 0x1f2a7b9c1fb068d 0xcb47b34f4d9e9a 0x17cc5b28a6e9ecf 0x155c2fb4b658bce)) (q (w 0x189c2ae4f758c5e 0x15646804f77891e 0x3dd42f28f770916 0x3dd65b282b71bfa) (w 0x3dde158848b0ac9 0x3ddc15d8559092d 0x17c42f48a6f0c5e 0xd1a5b2cb651eea))))) (q (q (q (q (w 0xf642e74f758b9a 0x2a047bcc8fb1eef 0x58456883489ef7 0x2f0424a4ad19ece) (w 0x3df60b08a8e9ecf 0xdf462b85ef1135 0x43c3d445ef9412 0x5340a480770f62)) (q (w 0x2e845a18d0098af 0x46426b4ba18afa 0xb6c6af8db09eff 0x151461e83c09f03) (w 0x3e0e65385d08783 0x12f423683590782 0x33c24b84930736 0x2cec15e80090196))) (q (q (w 0x12f64f7885c8783 0x23ea7b3c37d1ecd 0x226c5338b2b17c2 0x2f866aa837d1782) (w 0x3bca7c2c7611099 0x33dc7834ef382ee 0x2dc45b54f8785b6 0x12f442f4f89947a)) (q (w 0xd5c1d08b4c897b 0x28f412e8db10b22 0x65c68a4b4d85b6 0x3e2e16c834702ee) (w 0x36ce16c81771b65 0x14aa7c6c1bb1a29 0x351e3f484f11a8e 0x25ba7c7c37d0929)))) (q (q (q (w 0x43c416496f9102 0x5340a480851e6e 0x124c58484969f23 0x3e4e2b4896e9613) (w 0x3dba5b2c2db16c9 0x340423784b9175a 0xb6c2be8e4b1742 0x2e862c085d088df)) (q (w 0x3e1a554c4411551 0x1dc6194bad9b66 0x321c3f387b70632 0x122c4ee4c33902a) (w 0x18dc3e549dd8056 0x312c29e8e089edf 0x3d427cac1cd1ca2 0x4044074f519c9e))) (q (q (w 0x52c6e88f978fb2 0x34046f68f809f33 0x11be5e9857d08de 0x2c26f6c57d1a01) (w 0x1eec3f5884d01fe 0x1dc75740b19032 0x3cbc3de4eaf82b6 0x19f475787a11eb2)) (q (w 0x22c4351890f0d82 0x3cc2757c7c3039a 0x37c55547418e82 0x3e6e26f8dae9f03) (w 0x344a7cec2931669 0x15a44cc4f9f99c2 0x3e8601681a29333 0x344a771c5691dc5))))))) (q (q (q (q (q (q (w 0x338a69eca3d1a7a 0x31ba7d1c7b70b4e 0x31a27d2c85d1b0a 0x215c42c8fa78bf6) (w 0x3eae20e89a89f53 0x13241d680bd131d 0x23bc4908a511402 0x3b8425284a70d2a)) (q (w 0x137c4f4810f1c1e 0xd2c3d081511ede 0x1f0c16d87d51efa 0xb6416a817b065a) (w 0xf024f4c5d51d5e 0x1b0406f821302fa 0x1a8c713894f039a 0xd2c3d0815100ee))) (q (q (w 0x1f0c15f85211efa 0xb6416a817b065a 0x1f544f487d30bf6 0x38921e0ceaf05b6) (w 0x234a712c1730b66 0x18842ba8e250b4e 0x129425387790f0a 0xf043e889ef1102)) (q (w 0xafc4f487d30bf6 0x5ec0f282db0faa 0x3abc3e182d905aa 0x3fc18c8ef48783) (w 0xf063e183c10f7a 0x96612c8e870d99 0x27a6502899d0fc1 0xb6c712c325068d)))) (q (q (q (w 0x2cf450f4eaf8782 0x3abc3de84f11116 0x151423787d10b4e 0xb6c1e085210c72) (w 0x1ef42788c0688df 0x2cd43c2830b064a 0x18e45d687d11102 0xf0410187d508de)) (q (w 0x2cf62d38a1e88df 0x3d043ea8325172d 0x11be1e0846f02a2 0x18e43e98d711b5d) (w 0xf0471287bd09e2 0x10341f94b9788de 0x12541ae837d0f8e 0x253c24c871301be))) (q (q (w 0x17ec4f78e271162 0x1e8403b86390fa6 0xafc23786170a42 0xf02712c3c1172e) (w 0x18ec3e54eaf8c72 0x1ef475787d31a46 0x5ec1e08e251efa 0x38965cb82d505b2)) (q (w 0x159c43485d10fa1 0x17ec44087790c42 0xf0471286390fa6 0x11be5cb82bf08de) (w 0x5ea5cbc3250691 0xb5416c8e259efa 0x3abc5cb83c09d5f 0x5440ad8f410f42))))) (q (q (q (q (w 0x235c10743c188de 0x235e0ba898488df 0x222c44684f11a59 0x2e5e6038848930b) (w 0x34b66d88f9d0c5d 0xd2a757c27d0f79 0x17362b3817b0b9a 0x31d23d2c2030f49)) (q (w 0x145c656451b8a36 0x32b628c8f2a98eb 0x35d26afc2d71abd 0x5dc6dc4d75818e) (w 0x22be33088ae9b73 0x2852593c653164d 0x19544cb4a158a22 0x338e32c8ce2932f))) (q (q (w 0x39ea71ac50d1c69 0x19644cc4e7b8cb6 0x355e2338d569333 0x21fa28ec51d1919) (w 0x198c289487f8a22 0x5c60b881f28a27 0x31e20f9c6551561 0xb6c6d84ab18a3e)) (q (w 0x323628b8dbc98f3 0x222a6d8c51f1cd5 0x14547944dbd8caa 0x2c963308b248a2b) (w 0x2852691c50d1a45 0x144473d4a158cb6 0x39ae32a8e7e8a23 0x33d2675c51719d5)))) (q (q (q (w 0x14647074cf5819e 0x2a7e32e8a9e8a33 0x7ca53ac65314e9 0x145c55741f38a1a) (w 0x145e0ab8d228a1b 0x215a557ccb50699 0x2cd265ac85f1f4a 0x2d340bb81bb1a2a)) (q (w 0x9c6124b4d9a5a 0x13843d14ae995d2 0x266442444e18f62 0x266642387b1109a) (w 0x329c0bb82d91e1d 0x329e31b8844984b 0x348e351867d1822 0x2ae6490876f1571))) (q (q (w 0x191a707c3c10f99 0x4b62d38b11025a 0x17ec3e88f4f0f7a 0x220435187851152) (w 0x1f2a73dc7d50fa6 0x187a623c0ff188e 0x22042fd87791762 0x3d3a73dc7d31cf6)) (q (w 0x243c3988ae5188e 0x1dc4a788b108f2 0x1f2473d87bd0f42 0x383c0b281670faa) (w 0x3fc6e1447982a2 0x22c43de890f1e9e 0x11e4707816502ce 0x3d4c7a7447982a2)))))) (q (q (q (q (q (w 0x14ca623c8b1121e 0x2eb45a64e7b89b2 0x311c23c82db0406 0x383c0b3816502a2) (w 0x8cc31d87b0969b 0x34b43e885671ce6 0x2b3c1c24d2d85b6 0x157c24c80df0052)) (q (w 0x15f46f68b6d17a6 0x4046968b2d19ee 0x254c48787bd1e9e 0x5442a2864f1162) (w 0x11e40b3816505b6 0x5446238b4d1c1e 0x11e6707816702ca 0x3d44609863b1071))) (q (q (w 0x1ebc03b88b1121e 0x5940a884790fbe 0x146a23cce0f02ce 0x5446234acf8e22) (w 0x11e431c816702ca 0x3fc3de44799c1e 0x1a54477895a969b 0x228c671495b8616)) (q (w 0x2b646be48a38b4e 0x36bc66989ee988f 0x203c27387d89a5b 0x365e1338d969afb) (w 0xd2a73fc9ef0fa5 0x25546d74f0f88f2 0x304a794c85510a6 0x1fa403b8f2b82a6)))) (q (q (q (w 0x34b27a7c7b91096 0x11e41a64d2d857e 0xd2c1858d2d1ea3 0x1f4c23c8e0f0faa) (w 0x3d4e16d834c9a5b 0x211a696c4791a5a 0x3dbe2418bc506ca 0x3e96458890f1ba1)) (q (w 0x168470f83c911ed 0x23de2d381cd1352 0x2f2e29c8bcb0db9 0x15a42b9860511ed) (w 0x1d8c4b788870aea 0x240450c875d1102 0x126429c48f78c9e 0x319a7d6c8f71c3f))) (q (q (w 0x3eb442d85a70a96 0x22043b181cd1896 0xa647ca8a190eba 0x146a2a5c7c30fa2) (w 0x12ec5e54f95881e 0x22b620788ac8977 0x11e41a68d7f0f85 0x320447b4bcb9e1e)) (q (w 0xf0414c854b10aa 0x35fc5e582d9057e 0x152e23c8f0f069a 0x152c7998c8705f1) (w 0xb641858ca5065a 0x35fc5e58a1911de 0x152e7878479069a 0x73417c88d30cf1))))) (q (q (q (q (w 0x1e1433cc5a71142 0x23de50c88ef1102 0xb640bd832d0e81 0x8b411388f71afe) (w 0x275418585d50532 0x34b47878479069a 0x152e5e5854b0fa2 0x1d06640886712dd)) (q (w 0x23de29c899b0159 0x11e46838cff1949 0x11e67878f510a96 0xbf410b8d0d01e5) (w 0x344c15a82bb04ce 0xd1c0bb87bf0322 0x25e22a5c2d908f2 0x66c6aa49798a7e))) (q (q (w 0x203425088109337 0x2ebe0018bae9797 0x32064b789ef1ac5 0x15a4652ccbb0c41) (w 0x338a696c7d10f9e 0xc647d44d7f8b4e 0x1f446bf87ce9e1f 0x34b26bfc8810ec6)) (q (w 0xafc696c8810ef2 0x22627a8c7d5068e 0x3eb63e887cf1976 0x35863de8d610fa5) (w 0x15a444087791949 0x15144cd87be994b 0x3d462a584791ea2 0x22642fd8d4710a5)))) (q (q (q (w 0x351c63e88509a8f 0x22043c28fa91a0a 0x31f61858bfd02a2 0x2ff442a8f490f0d) (w 0xc2c63e885f0b4e 0x31f650d87cc8f0f 0x351e0cd8ea11a29 0x152c23c87bf0f0e)) (q (w 0xb3a3c3cf510686 0x6c465e827f0472 0x290a11ccc811132 0x1f4c502853f08f6) (w 0x35ac634447b8f7a 0x22043c2823908f6 0x22c448787990e9e 0x22043c28fa90fa2))) (q (q (w 0xccc5eb8d7f0f86 0x1efa11cc7d50616 0x59c11c847b9b4a 0x3d441a1878702ca) (w 0x54423c82990a96 0x152e75c88428473 0x1f543c3cbb112dd 0x8e46828347057e)) (q (w 0x21547a488e49aff 0x1e14758864691cb 0x16943e688811436 0x173c2d288e502a2) (w 0x35fc682830b02a2 0x64468a48e58472 0xcac1968eb982f6 0xd0c23c87bf11ca)))))))) (q (q (q (q (q (q (q (w 0x23342e848e59afe 0x12c04c83c307f2 0xaac31d85b50612 0x86410e85cf0332) (w 0xd1c698817b03aa 0xfe26bfc1670ece 0x336c0e08099110a 0x34442c582fd0566)) (q (w 0x6444a585d10432 0x35fc1a18bd71a8e 0x134c29941c182ce 0x23344a883f90567) (w 0x1ef22c5c5d11112 0x191a66dc7c30632 0x1e1466d8cbb9976 0x18f42c5854b1102))) (q (q (w 0x173c0cd85a50b6a 0x34c40bd893d02fa 0x1efc0e081650ece 0x70611c88e508f2) (w 0x32ea2a5cc650ba1 0x16943ea88810f0a 0x8e40e0830b0b9e 0xd2211ccd810383)) (q (w 0x3d244d0458b85aa 0x12f43c28c8110aa 0x23f4682830b1102 0xd3419782bf03ea) (w 0x8e469d89d50696 0x23960e084790f7e 0x13643cb8d610f85 0x1f5473f84990a6a)))) (q (q (q (w 0x8e44728a21065a 0xd3415f834b13aa 0x33fc1a542398382 0x7060e08239155e) (w 0x336c11cce7b180d 0x1c0a472cf930932 0x286c3ec49a18c0a 0x31f43de4a1b9022)) (q (w 0x2abe20d87009443 0x1e82510c1511441 0x1f34440873b0a12 0x34140a88a2102c2) (w 0x2746714a218fa2 0x3fc2d38adb0296 0x1d8c3e187a10f7a 0x15a4458890f1102))) (q (q (w 0x59c3e787d10faa 0x54431c8a2102ca 0x393415e4a218382 0x369416c899b0be2) (w 0x28840cd821f00e2 0x70423c87bf02a2 0x222c70888a69443 0x1d0430385750ae6)) (q (w 0xb5416c8e270c4a 0x22043bc834d057e 0x1d844d948a79a0a 0x28840e088a710aa) (w 0x1d02453c7d11a0a 0x1d061a68855057e 0x28843a08d3b1e81 0x361a3a0c7d1114e))))) (q (q (q (q (w 0x1fac2d3827d0c6e 0x23943e748a79032 0x26ce510834c91cb 0x22043c288e5114d) (w 0xafc3a081c10c72 0x288469d87d11366 0xd2c6888c988e83 0x1efc51087410336)) (q (w 0x1d060e084790c72 0xd1c4c38cff12c9 0x22c44878f98914f 0x8745d5807102a2) (w 0xb640bd85cf03f2 0x3012472c8a705aa 0x17444b289b38376 0x1e1e68287869443))) (q (q (w 0xafc3c38f8510a9 0x5440b283471a0a 0x28844728a8f065a 0x11e431c87bf0c6e) (w 0x173a3c3c1c10e82 0x1efc0cd88e59a5e 0x1d0423c87870c72 0xcb451041c18382)) (q (w 0x18e43df8347114e 0x213c451885488f3 0x30743dd474190a2 0x228e60e87b48f0f) (w 0x1e1c4518c1d1f45 0x1d040b388810ec6 0x21423a0c1510782 0x31a23c3c8531f4e)))) (q (q (q (w 0xada451c233197a 0x1edc12380771c9a 0x1e1c0b388a3196a 0x1e143a081510782) (w 0x228e50c876f1102 0x217c0b382330f75 0xd1c18588a310aa 0x225a3a0c3c10e82)) (q (w 0x214c42885fb10ce 0x1dc096814a912f 0x15a430c87b50fca 0x1e143b18e731ac6) (w 0x228e458890f1102 0x1dc5ae8b2f129d 0x361442b87b70a7e 0x32f46c74bab90ba))) (q (q (w 0x2eac45182330f6a 0x220473f87790932 0xf0444b816502ce 0xeda44bc2bf02a2) (w 0x73c0c480fb0e1a 0x52c60989ff082a 0x243c53a820f0422 0x381c03b875d1202)) (q (w 0x286432788b10466 0x59c29f87eb0f76 0x215442f885b02ca 0x5443a0889710c2) (w 0x1efc6c083c10382 0x215c11987b48e83 0x1d0631c8740912f 0x3ae2451c94517fd)))))) (q (q (q (q (q (w 0x1d045b883470642 0xc2406689e09757 0x86415782ab0926 0xc8c73f84990382) (w 0xb5416c817b03aa 0x1d063a08bab057e 0x1f524f0c35d158d 0x1f923a0c6390e82)) (q (w 0x1542563c8131e1e 0x5f415880cf15ce 0x2b9e1428d1304e2 0xfa41c686050e0d) (w 0x301c56d8647079e 0x15444a780150b4e 0xadc15a80df02fa 0x1e1423b856915ce))) (q (q (w 0xc2c3cc874f1102 0x115c0be8ab495cf 0x91c1268b5d056a 0x191c2d685af0a7e) (w 0x361465a88151b5e 0x1d3c7d48ae710ba 0x28643cc87850ede 0x23e255ac30b1102)) (q (w 0x5f42a7856d0ad6 0x180458681c91ec2 0x191c325859f0c06 0x14fc3c288930ebe) (w 0x20644408df10b4e 0x2ad4430885f10b6 0xd341a381510616 0x3292430c1c10e82)))) (q (q (q (w 0x1f3c3e88861057e 0x18dc6be48618faa 0x5846214ab58c96 0xd1c1858679156a) (w 0x338c46a8227069a 0x19f414c85d50b4e 0x22043c287630d46 0x1c0420d82408cf3)) (q (w 0x6c434f81730d8e 0x79411c84991f26 0x2b6c1e7832f12aa 0x181c60384630ad2) (w 0x9062d3830b0c8e 0x5943e6841d1dc9 0x2b6c199824102c2 0x9061858c070ad2))) (q (q (w 0x17dc4aa8a950471 0x904130832b056e 0x301c32385f90c6e 0x338c1a683470616) (w 0x1d8c3c286790b4e 0x21843a085431102 0x2aba120c7d10f9e 0x1d043e14415882a)) (q (w 0x27604e88b88837 0x58464588450f66 0x2554757460782a2 0x2743d146078c0e) (w 0x59c0b283190fc2 0x169c0a886070472 0x255204ec49915b6 0x14e41858c0717f6))))) (q (q (q (q (w 0x171431b809d0696 0x254c45487850932 0x37c435188811f26 0xafc43085a70836) (w 0x15a412082d905aa 0x2763ea87d10f9e 0x28ca11cce0f0f7d 0x12bc29c42418876)) (q (w 0x181e0bb8eaa8837 0x25522d9c5b30b85 0x214c2fd8b3d0c76 0x6ec5f046798782) (w 0x1d065ba8c3d1ece 0xd1a430cc71129d 0x37c15b8aaf85fe 0x54433c816710c2))) (q (q (w 0x70404e85450e82 0x4b43d146798f7e 0x842096c7b9197a 0x52c09682331c12) (w 0x220436088a90f0a 0x59c63885450d46 0x1d040a883c10f9a 0x19e43df82d90a8a)) (q (w 0x3ba233cc1c1013a 0x1a8c4548a690c76 0xf0442881670f6e 0x54433c88330fe6) (w 0x70404e85450e82 0x1ee616c8da48cf3 0x2742a286791336 0xc643cb87868cf3)))) (q (q (q (w 0x3ca23c3c7e31022 0x1fce3f188110632 0x3cfc6428e070259 0x220445487850296) (w 0x22b2096cc710d46 0x1d0409648ad8466 0x1e1c0b3812d8a8a 0x2740e087bf0782)) (q (w 0x3bca55ac67902a2 0x23c417b4ae785b2 0x2f862a2899a9757 0x27433c8ae7156a) (w 0x1dc34e814a956b 0x21440b38c870f6e 0x2f840a887bf0782 0x27433c8ae7156a))) (q (q (w 0x1f8c69188108cf3 0x306431b89548d3b 0x2ad63f1881101fe 0x2b9e18c80ff05ed) (w 0xdf42f780ef1261 0x243c7064bfb8c6e 0x25740b386e70f6e 0x20543f38c8710a2)) (q (w 0x2fec703880a97ff 0x30763df8c430f52 0x18dc5fd8c711f49 0x54455a8167183a) (w 0x19e431c87bf0782 0x5445ff81c1013a 0x19e431c87bf0782 0x17c44f382bc97f7))))))) (q (q (q (q (q (q (w 0xb644cd8bff9a22 0x19e45fd819b1b4a 0xd3433cc09d0382 0x214470f84bc97f7) (w 0xb5433c8f5e983b 0x3072634cbfb05b2 0x23da096ca07025a 0xd2c4b681fb83f6)) (q (w 0x1e1c09688f785b2 0x2fec15f8679013a 0x31a43df83c10382 0x1e1e55a8850825b) (w 0x17ba55acdf70bed 0xdf45548563055e 0x202c70387a88bdf 0xaf42f88d549553))) (q (q (w 0x3742430c86101be 0x310c79f834b12b6 0x2aa40be867a92b7 0x281c4ad8c3310c2) (w 0x23dc3c3467b98e2 0x18dc33d87bf0782 0x1e1c20d85950bde 0x1efc1e0834d05b2)) (q (w 0x2740e0812d0c72 0x7d44b6412d8cf2 0xd341a582190602 0x27433c812d0336) (w 0x106e0b287cc825b 0x16563df83c1025a 0x162e5fe858b02f5 0x34ea2f7cf351021)))) (q (q (q (w 0x2f82096c12d0b2a 0x1656096809d0f72 0x165233ccd1113cd 0x66c3dc899b17fe) (w 0x1f5404e81c1025a 0x4b624c8ae2813b 0x5dc3b38f8d0ba1 0x165604e8b711e0e)) (q (w 0x18ec2da8ba90b25 0x19ee2e785d112ca 0x274c3c3ccfd0579 0x124c21185e1048e) (w 0x21862fd89ef0932 0x37c430863b1e9d 0xb6433d8c71129e 0x243c0a88595057e))) (q (q (w 0x1efc50c876f1162 0x21822cac09d0382 0x253c06f8f89057e 0x214c50c80770ede) (w 0x1d9c3df83c10f66 0x7042ca8165064a 0x6ec2e8459582a2 0x2ac2430ca3d056a)) (q (w 0x1264417849301be 0xafc16c89ef0cf6 0x177c211824710c2 0x17ec29f876f0bba) (w 0xf0442788531432 0x5442ca81670f7e 0x16566c0809d0382 0xd1a429c5fb18dd))))) (q (q (q (q (w 0x261c51e8d3d050a 0x23de5d8862090c3 0x256e44087790bf6 0x261e3f48f2f102d) (w 0x19f443082bf12b6 0x594430c7bf0d46 0x8e62ca809d0472 0x2722c5ca8f0b15)) (q (w 0x8e469d859510c2 0x3dec41742398faa 0x1f8c4588731137a 0x31c22cac84512aa) (w 0x2db2430c071124e 0x256e5b8894f01be 0x256c554c2bf11ed 0x1de44878f4f0bf6))) (q (q (w 0x256e0a888811162 0x256a571c3a711f5 0x18ec2ca816710c2 0x70404e82390782) (w 0x16563df83c10836 0x20443f98c3917a1 0x20443f1831901fe 0x3dd23f9c7bf0782)) (q (w 0x108c19784970ab2 0x91c1a385e1050a 0x28643b782b70576 0x2aa44adc94f01be) (w 0x59c43081510bf6 0x19f44c388810ef2 0x8e40e087f30d46 0x106c2ca87bf013a)))) (q (q (q (w 0x20da20dc7bf0782 0x248454984cb15c6 0x361c0808c130d2a 0x16563f5863b109a) (w 0x1fce34a88ef1e61 0x165440c80ff0296 0x5940b387eb10c2 0x106c3fa83c110aa)) (q (w 0x106e11c81c102a2 0x18822cacf8b188d 0x256c15f82d50b9a 0x1f4c44087790bf6) (w 0x16547c58861140e 0x173c0ff896c8b9b 0xd2c596834d015a 0x3e2c2ca85cd015b))) (q (q (w 0x2740e082390836 0x8e420d8f8b0b16 0x13e4596835a83ff 0x2b4058459589ee) (w 0x165426c8d810532 0x2741e088550a6e 0x106c3df81ff0b16 0x1a72058c2391f16)) (q (w 0x235a0ffc7bf0782 0x106e0bb823985b2 0x1f643d480771825 0x37c7c145cd901e) (w 0x704458890f18ae 0x27420d816702a2 0x18e43df81ff0c6e 0x146465341ff8162)))))) (q (q (q (q (q (w 0x20443d988b1121e 0xf040ff816502c2 0x54405886390f7e 0x5144ae87a283ff) (w 0x315c2e68dd100ee 0x22c4351890f0cfa 0x173c0fe896c8d3b 0x18e40ff834b069a)) (q (w 0x341c2c580b1013a 0x3dec6ec41ff83fe 0x24540e6831911da 0x20443f1884512aa) (w 0x202a46bc7bf0782 0x248454984cb15c6 0x1f642e681010d2a 0x63a4adc80f1afa))) (q (q (w 0x1a8446486ad0002 0x84c0f682770352 0x73445d8a5105f2 0x44ae87e08003) (w 0x1a6447789011b9e 0x256e4ad8dd10d2a 0xa6446b816710c2 0x5443df85470baa)) (q (w 0x23bc480800091af 0x1dc28c86950d32 0x204442287b3021e 0x54446b816502c2) (w 0xf042a385d50532 0x281c4ad40018f7e 0x175414c80ad10c2 0x43df8ba10a8e)))) (q (q (q (w 0x18dc000858b0c6e 0x2c40ff86391742 0x287a000c09d0382 0x1fac75880ad937e) (w 0x17ec05640b18202 0x2c4056c84d1096 0x2444a540b192aa 0x33ac3e341ff8cf6)) (q (w 0x5ac0ff88b10e62 0x18ec4aa80ad0162 0x2b604e81c10002 0xd0c5eb82ff1add) (w 0x26408b83088163 0x365c0cc82ab1146 0x309c0b08219043a 0x35fc69885cf015a))) (q (q (w 0x40588767068e 0x1742056cd81013a 0x2c669782af184a 0x405685cf114e) (w 0x307a0ffc09d0382 0x7fc51085cf0162 0x27400081c1015a 0x34bc1578f82815b)) (q (w 0x18e423c82d90b9e 0x410181c1015a 0x11145c440ad813a 0x70661385ce8163) (w 0x8643dc8da505aa 0x27400080ad0336 0x2d413b82588003 0x2b603183e2813b))))) (q (q (q (q (w 0x21420ffcaef06d9 0xd0e42f883f0942 0x153223ccbcb1031 0x281429f80df1616) (w 0x146624c87bd0fa6 0xd742f189c10aa5 0x162e24984950846 0x36aa33dca050fc9)) (q (w 0x56c284476784ce 0x218602a821c8f73 0x64468848a387fa 0x256e1358daa91af) (w 0x5b2354c0ed0d51 0x5b605580a700b6 0x261e13489d113ad 0x270613380ed13a5))) (q (q (w 0x12943e885a70b85 0x1d8c3c2861d0c36 0x170e4408d2d1f5a 0x18dc64149d18c72) (w 0x170c000845b1116 0x2c745f48b8c8b87 0x2c9c59287030a4a 0x22044a986ed0f0a)) (q (w 0x21a43e28df10626 0x129425387c30fa2 0x170e00089d10b86 0x38445448bf510d5) (w 0x205a434c88b1c2a 0x186c2fd833d0626 0xaf40678b3a93a3 0x1f2c28b87d293af)))) (q (q (q (w 0x3bbc41645178f7a 0x17543be4a519016 0xb341658d269553 0x128424987c895c7) (w 0x26743e54aef8932 0x2ea606f87c31713 0x208a5e5c15d1035 0x359c40d4be182ba)) (q (w 0x170c3ea4bfb903e 0xc4c26f8b588b87 0x2d664408785163a 0x1cc4445812d0991) (w 0xa34175412d9162 0x256c15e80d10322 0x2ffe076826b088a 0x4b655580df0259))) (q (q (w 0x257a23ac4750279 0x119c6a0495f94e2 0x2f3a538c44f06ae 0x287c2ef843107a2) (w 0x3d946b5831b1572 0x1e143cc87711432 0x1d8260ec8411102 0x2f45e748c19182)) (q (w 0x187c2ef85dd0ade 0x2c345f484e90bf6 0x1bb43bc87710eba 0x14fc3cc8a191116) (w 0x211c17682991102 0x207c42588390942 0x2f3e00086391182 0x1ef228bc5170f7d)))))))))) (q (q (q (q (q (q (w 0x1545c34c258202 0xff41b9888480ab 0x2ac403887c707fe 0x14fc2c580df129e) (w 0x12643cc87710e9e 0x1efc3b087d30f9e 0x8722c5cbcf0b86 0x1c410e4b878112)) (q (w 0xe1a619c0df129e 0x12542278357128a 0x287424c8c330926 0x162c0ed8bcf0012) (w 0x2554776458b8c72 0x162c3e54bcf8fc2 0x20f429f8c1c8b17 0x1cfc25084a5094e))) (q (q (w 0x30ce29089551116 0x1cfa61cc9c10015 0x210426f853f183a 0x128425284a7107a) (w 0xa6460ec7c50ec2 0x10ac74c4c478002 0x311e1768c4698d3 0x3e0a63ec58b1872)) (q (w 0x2c0768b610322 0x162c2e18c7d188e 0x15bc434458b8c72 0x27bc5f4861f059a) (w 0x1bb43cc886f0bf6 0x162c3e548699102 0x29c653889a48b17 0x3e6a623c2cd1d7d)))) (q (q (q (w 0x1f0c3e287d30626 0x1f1a63ec58b0002 0x17cc4e94c8193e6 0x243c63e8ba915de) (w 0x320e3b0858b1162 0x27d464083a714d5 0x243c5d48aef0846 0x320c3b084df1162)) (q (w 0x2ad45cf458b8b16 0x2c4ad826b14c6 0x2a0c7bb83f89903 0x23045ff800a9917) (w 0x42c58c8318fa 0x23060c882188b17 0x3a3a2c5c58b0f95 0x2c745f48daf094e))) (q (q (w 0x2204376831310d2 0x31f67208cb897ff 0x187c3238567163d 0x326631d858a9907) (w 0x1f0c3e78bff0fa5 0x464c87bf0f8a 0x329618987c297ff 0x172c70a85a51c2d)) (q (w 0x187c1668567072a 0x1de43c285fb13de 0xfe463e4ca79102 0x320c0f28d2f119a) (w 0xb3451085cf0ba2 0x329c40b8313067a 0x223444587850dda 0x19d20f2c8810ef2))))) (q (q (q (q (w 0x205c70a85a10392 0xb3431f85fb0716 0x159c4b7861f110a 0x2fa40f283a70ba2) (w 0x222c37687790eba 0x2ffc3e288811432 0x79600085c31932 0x192263ec04f10c1)) (q (w 0x191a653c9d1194a 0x20c41b883130b2e 0x1a6c37b853f1026 0x1c4c440878516ba) (w 0x26fc32343719162 0x29ac1b888170626 0x148c27684d70846 0x274463e8ca709b2))) (q (q (w 0x1e1437684a7094a 0x1264354800b1102 0x1f140f284a10f92 0x170c2c58c9917fe) (w 0x298c3be41e58002 0x14fc30c8b5c86e3 0x1f0c3e787d30a32 0x1e643a788b1121e)) (q (w 0x162c31b81e48a33 0x2c0898f5483cb 0x20e461988408b17 0x162c25088e9103a) (w 0x79400082991872 0x2f3c425459785da 0x165c08b85168c33 0x2ea4577451783ca)))) (q (q (q (w 0x211c434884a8b2f 0xdc23bec761103e 0x243c3be85971752 0x428b87bf1162) (w 0x165e0048d528a2f 0x2f3a28bc51703ca 0x307440f884b11e6 0x162a3bec2ed0a42)) (q (w 0x124a2c5c1e50a2e 0xa6428b877d131a 0x162c24c81e50002 0x162e096881e8a2f) (w 0x32dc290812d0c31 0x2c08b8cb70b16 0x428b80cd08a2 0x114631e81e501f2))) (q (q (w 0x3bd228bc4f10fb5 0x286c44585170626 0x14c4c2458b8a42 0x4642c587bf170e) (w 0x320a2c5c0f900a2 0x6c40f388c90bf6 0x21ac5e8833d04ea 0x1e1428b831314c2)) (q (w 0x286c44586ed0ef2 0x2bc08a85211102 0x3e414c858b0016 0x108c28c4517823a) (w 0x1f2407c8f8115de 0x1aa400581190942 0x145c24c84a10f92 0x170c0008451023a)))))) (q (q (q (q (q (w 0x145e31c845183ca 0x1f2c3e484a11439 0x49c0298ac08a33 0x1efc0f286a31152) (w 0x2464041278a2e 0x14642a18451024e 0x7942cb800a824f 0x2ad46d54127824e)) (q (w 0x32c0668b9f0a2f 0x11440f28519024e 0x33622886370a86 0x336066800108b5) (w 0x1f52093c53f1ad9 0x10bc79341e5819a 0x146624c849288a3 0x1ef22c5c3b911bd))) (q (q (w 0x59429b45978622 0xdea3bec4fb0c33 0x26e451584950872 0x147c418437b92d6) (w 0x210628f8832902f 0x3bc51683b906f5 0xdee6e28dc91b7e 0x1c61b844f1375)) (q (w 0x23260038ae890d3 0x17d42b18cef0571 0x333452945f5987a 0x23ce0b28d011bfa) (w 0xffa4c2c48b07f1 0x2fcc0b4498d809e 0x286e3058a3893a3 0x28d250ec6371b89)))) (q (q (q (w 0x310430f835d0846 0x1d2c3b6886f1486 0x14fc32687850f16 0x1e2e588874b8ad2) (w 0x28ca28fc51f1069 0x25e2515c68b0872 0x126425889410bf6 0x17ec3c5497992d6)) (q (w 0x28d62578b848f17 0xaf415f817d111d 0x12c00580cb056e 0xfe41ae848709ae) (w 0x26e41dc83fd130a 0x12641bd896b0c9a 0x12bc4d687d50ad2 0x1dfc311488f92d6))) (q (q (w 0xadc15e82bf02fa 0x2ed4025800b0196 0xfe44c2835d090e 0x19344dc83b907fa) (w 0x26b424c837b12d6 0x217c6c2885d0a7e 0x1dfe4b584af111e 0x32c5638667056d)) (q (w 0x2ed4025800b022a 0xff41fc8985090e 0x25ac32689b90772 0x17ec24c863b06f6) (w 0x216c4d68a1d10b2 0x28744b584af0efe 0x26ac24746679b7e 0x25ac27c84f709a2))))) (q (q (w 0x216660b87be8eff 0x199c4b5877f0a65 0xc643ee46679b7e 0xe9c26b880b0da6) (w 0x22444ab842307d6 0x17ec29f849912f2 0x1d2c26c86470a66 0x25042fd878b0b4e)) (w 0x199c40b88410a3e 0xdec4b5864d1b7e 0x1f5c63b143a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116998822741934174),(1,220453289410566),(7,145141507874825),(15,13423141001),(16,13356040329),(23,12987016787981905813536),(34,8707709978488175976587),(41,13892804747),(42,13892935819),(55,995390085313699978),(78,34456636605016344623243279),(86,8707854107422429126795),(88,8966158069548157690003),(102,614087779472288341232139903070),(108,604178819176509683061008597138),(117,3173083187703512645638),(122,14362787991),(123,13577312604388663763017),(125,224852074258438),(136,27202970889757340920266758),(142,120409073868934),(144,119857237680263),(145,68010231737543660301041803),(146,14362984543),(147,13355960679953819361322),(150,532352906098032925588481900570),(152,386576056749472643801173466243810168381466),(156,544755278406032920444406988938),(182,8265006115874457870472),(184,911232676960712175905661231149),(185,222104838832168),(192,31131758528153741401669642),(214,1441187618846277664),(220,1080959577744744497),(224,132503232143528),(242,74961887142613322904117342),(247,874050957662513207375844466702),(249,63778184716348),(253,8301886108617902653585),(255,25994783138088232987738118),(284,7121280982599972757660),(288,73450730016758360065032392),(300,34456378341592113434738703),(301,34456525915544701768908806),(318,14020102016151365050397),(345,123709756735691),(359,2361439976303886696488),(360,4427475312559356477480),(370,136352328261814),(372,136351858475181),(417,9150666047630171045977),(425,216059672625224),(440,599232500034115663481835536518),(445,12282028127),(463,16712081639),(468,27506161805062804009533446),(472,1121520016703504534),(480,7121267441558950232111),(489,118211392684167),(501,9150666050929042055263),(522,1824019977129828369),(525,869296994946195612),(527,29017319088589939268976656),(530,27506272503542194532073478),(549,65894353330339971014918343),(552,34759827421229969580310534),(557,12885696545),(560,4169324484366635892753),(567,28411527860067136100843534),(570,74054823978158554413744268),(572,9150593984536695742522),(573,127005942538286),(584,972895731106103367),(596,4427619445341766123592),(597,69521536631065378811396296),(605,9150598490337226383520),(606,74962330121164173783793720),(610,111829881506892948152139803),(624,8043483056850581823504),(629,1837521980522823709),(631,14315218390085811142728),(638,121510733349021),(639,13651113095329265180691),(643,123160135155868),(644,106389641527148872540094481),(646,856689267197407851383156326406),(647,614090803299830711702534963232),(648,12987052816778924777545),(649,53330676514872),(650,856757874586225719177231654945),(651,5030639288877022623496438497558675),(652,118211594076249),(653,12322888959833724805134),(654,3209985700644520198158),(663,2596448044912654372142095438118944),(677,1085493968396411014),(688,616564265785070719723181228206),(696,13208413748962376736809),(709,9187491979034602627275),(714,1085494518890602715),(715,85766269542459),(716,7708172342583914874185374192984090),(729,517290344560671890502310452308502714417192),(737,74962256289190917616443486),(742,708167595791297950662873440288),(758,134704335896755),(759,554659404142397892452449386543),(762,330794342172799683370721218246018749218966),(771,8929061902373466005673),(780,123709823656093),(793,1121523865060548665),(807,28455207006),(818,213856219643910),(820,216055242899462),(821,218254266155014),(822,213308745809960),(823,34456525915544702910005266),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,968374536944009367),(829,708171221461708928260222746646),(830,3547451),(831,3121439),(833,3350797),(835,3514641),(836,3547409),(837,75264561576132710451806408),(838,19646963250823611354791942),(840,3416349),(841,14056995480657136648224),(845,213310893555784),(846,539798077935070619831416250400),(847,218256548134952),(848,216057524879400),(849,28992077918),(850,9187573042176412975271),(851,3187043),(852,986407080079843475),(853,3186983),(856,3350823),(857,3186987),(858,17531121683048928624328710),(859,3350827),(860,316936528740341710701602275345),(862,28411527860064937077555214),(864,3547439),(866,33851841631294956146851856),(868,3186995),(871,3350835),(872,2629943),(874,31435871654542306642878486),(876,3547447),(878,1117016417008943264),(880,3383611),(881,2213875028714106175502),(884,1711434386572542012),(885,1441187618846343216),(888,3088705),(890,3547457),(891,3187015),(892,3099395317538511470598),(893,218258695880776),(894,3285329),(895,220457719136328),(896,222656742391880),(897,224306009833544),(898,3318087),(899,25995004526041467670028294),(900,3318109),(903,13614120508748389236750),(904,3481935),(905,3514703),(908,1288077325875019802),(909,3187027),(912,27808651550416138681237526),(913,3449175),(914,3514711),(916,1657386792259280973),(917,3383643),(918,2842911),(920,3514715),(922,3394610780563317194774),(924,7896138818633998917771),(927,4722803383716721328160),(928,74962330121229603585056975),(930,4722803380417313587217),(934,34760417658484186140762138),(935,3449191),(936,11585073225236054728730),(941,3383659),(942,3416427),(943,3481963),(944,53332421574688),(946,103915594293390),(947,968376736571383955),(948,111526358554691710335696904),(950,3383667),(951,3416435),(952,3449203),(953,36272091640008665385730100),(955,576509136654090295),(957,113809588076679),(958,123709756547229),(960,53332421509152),(961,1824024375511933004),(963,7969961814379671502983),(964,13893189703),(969,1080977166776893528),(970,16174751913),(971,25569525854),(972,28186771550),(973,38688983926947801589170246),(974,38689869442725882091987023),(975,103915929821352),(978,1080969473349263407),(988,12987016787982040104977),(1014,819750799357165583),(1015,1360113478899417105),(1016,8264925050529462878257),(1017,10589548093281921859631),(1022,9150593984536427307062),(1043,864793938631483456),(1065,1666398390298927154),(1068,93468018196519),(1072,111612175433867),(1073,3383583),(1074,2629919),(1075,9150621011627119288416),(1076,8929206034605582499975),(1077,4722789856972772868128),(1078,113813010899089),(1079,3449209),(1080,1008908577555570715),(1081,3383599),(1082,12987084341976047943712),(1083,1585320401054597185),(1084,13872496542763753201752),(1085,1035947773545725979),(1086,12322888962033217830991),(1087,34155733486838173420224534),(1088,27717009502),(1089,3088695),(1090,1117025214175731912),(1091,4722911482202540408888),(1092,1117025214175740104),(1093,4722803383716721393696),(1094,4722803383716452892704),(1096,36574286196931022469922886),(1097,3481959),(1098,4722884453457950457894),(1099,8855473062466562695215),(1100,4464634545523806421080),(1101,9150666051479267770566),(1102,113812742267015),(1103,111610229284998),(1104,4722789854223926706223),(1105,113811198689419),(1106,119860392173706),(1107,74962293182684566486712476),(1108,3547423),(1109,11142297321521979711530),(1110,4169319977467668209678),(1111,11806425149669892284448),(1112,28723642462),(1113,3357573160184586698769),(1114,13892698183),(1115,101167351095319),(1116,1288079525166710798),(1117,1360119526280519694),(1118,123158188392481),(1119,1414180314733232157),(1120,100617059385513),(1121,911162559004888571988586995760),(1122,8356652372349728772538716756770848),(1123,8043712770668483002454),(1124,8929206034601757237383),(1125,11437526296992653131814),(1126,136355079839911),(1127,837771247530205330),(1128,136355885252793),(1129,1711434386102509621),(1130,13577348635934796931113),(1131,100617059377291),(1132,837771247731761298),(1133,2629947),(1134,220455571390504),(1135,136904298930380),(1136,1044962122311065775),(1137,842269349062525062),(1138,132503634829478),(1139,3514721),(1140,102814874558598),(1141,2596388618048186549767876729454651),(1142,232760536037143348928926007322),(1143,3416379),(1144,2580767),(1145,338961118958639605744466128853455884140705),(1146,3121499),(1147,13873036981316644405304),(1148,3099395317540793450536),(1149,127008023109834),(1150,127005875364010),(1151,1094495120471548102),(1152,3481903),(1153,2810143),(1154,2547999),(1155,4722789847075960176654),(1156,38689426680315922522431502),(1157,1040432131183337622),(1158,3416445),(1159,3514655),(1160,1794162),(1161,9150593972441799458873),(1162,1008926173768187931),(1163,120400483115059),(1164,15435980899),(1165,842273747645841542),(1166,3383631),(1167,2892111),(1168,3416411),(1169,16644571265),(1170,4427506839406015512616),(1171,127008023109774),(1172,2744607),(1173,16644833409),(1174,12618090910408166268998),(1175,1966209),(1176,932353986194964614),(1177,8301989710103177642144),(1178,1044962120432017583),(1179,824256598411174023),(1180,8929260079443331440723),(1181,423374102322216989),(1182,132502896615590),(1183,13208413754460270542886),(1185,102816082436235),(1186,113812004266123),(1187,972895731307430035),(1188,134702658117778),(1189,100617059377294),(1190,1035930179346415643),(1191,576512431497592846),(1192,16175014089),(1193,3481969),(1194,123159933321309),(1196,127007485706375),(1197,1094492919300546707),(1198,1414162721741709338),(1199,38689094508318756245340177),(1200,96718788228419618752167965),(1201,1117025214175748264),(1202,1117025214175477928),(1203,4280058992004488953888),(1204,8486484158686758821927),(1205,1835103),(1206,851282596570955932),(1207,4722911475605470642232),(1208,316932297315501120111107112986),(1209,17833685210871661313736710),(1210,1918659564040838266886),(1211,1918673076490464280582),(1213,1360119526213337102),(1214,199025228611682),(1215,1666398390298755122),(1216,136343804387383),(1217,2398342468351354470426),(1218,977399330532573335),(1219,73450729886136376067539078),(1220,1116994973847191595),(1221,1089975025887764626),(1222,113813078196363),(1223,34457559077345613054541842),(1224,981870486714032187),(1225,13208332681418425950255),(1226,3121467),(1227,1711431637323751453),(1228,7464540824947335925644485429248047),(1229,74962256293718160435437736),(1230,1288079525166710806),(1231,136355549028417),(1232,1837535176273002568),(1233,8302003222551797006486),(1234,8486470663288824971398),(1235,1013428127551529110),(1236,202317723467824),(1238,1013431426891849928),(1239,864776894657568827),(1240,118211594215559),(1241,1049440979504169129),(1242,113813010833543),(1243,118211393175753),(1244,123709622509772),(1245,968389382498336903),(1246,1558296054712623133),(1247,1974381),(1248,69521167570066619963170950),(1249,864793387331870763),(1250,121510196502728),(1251,1121529363693240532),(1252,123709890977992),(1253,1035933475129811008),(1254,9187577558973267247304),(1255,233653469265962),(1256,8302007720652859252880),(1257,8486326530506415587462),(1258,12953493664),(1259,8929174493463661822102),(1260,7261870236196289693586831184281622),(1261,126447528566823),(1262,119310837670039),(1263,1094495120471548054),(1264,118761684787223),(1265,995408227322675336),(1266,968374535333232778),(1267,118209782145162),(1268,86446239585475346231984150),(1269,16175046861),(1270,123709823656081),(1271,544998783139381304),(1272,4722789871818260496410),(1273,576511335945879631),(1274,53332421525578),(1275,28411823044005510519111694),(1276,132503836197032),(1277,1441187618644819997),(1278,15906611372),(1279,199019188731978),(1280,1558298803491651610),(1281,810744151469572235),(1282,10551960980964577091606),(1283,10470162465),(1284,1040449725517127830),(1285,123709555384477),(1286,932353986195153040),(1287,3209985700644520198170),(1288,136902151184556),(1289,1085494518957400233),(1290,12987052816778052313120),(1291,1396163716999209010),(1292,27918336094),(1293,616567590663134072626495529160),(1294,1990751),(1295,576524531226361948),(1296,9150670554526454767788),(1297,1855553423006335036),(1298,4722789853673566847002),(1299,4722789852024635015190),(1300,4722852923312622231581),(1301,5050919226832315725174653702488264),(1302,13893189767),(1303,102266997956777),(1304,12953321529),(1305,8486475169637500305608),(1306,8929237561452778873033),(1307,1035945575932575944),(1308,75264635363109005894017224),(1309,136904298954967),(1310,8486331036855090659496),(1311,36573880323514957748928556),(1312,130307229155533),(1313,13208413754460270772294),(1314,1040455771153162409),(1315,8560329705974331457736),(1316,1040455772629491847),(1317,9187568552323835470040),(1318,113812742398087),(1319,124524082223690521716064288),(1320,539804123670901261113053413398),(1321,1080992019110232231),(1322,114857140314817162126262332),(1323,1558296054712582203),(1324,15101239456),(1325,891425031574052344718489616454),(1326,75264118786712700272099528),(1327,2596388618048186500223332623056913),(1328,4722789854223926706202),(1330,98416425255046),(1331,1040450275608510671),(1332,1288072926284955665),(1333,113813010899083),(1334,101167352135815),(1335,1121530462130938039),(1336,599232500292500697545736077446),(1337,1013423729370775712),(1338,62128715857968),(1339,13355929138811495735323),(1340,1117012562409168989),(1341,1035948325181448397),(1342,10551947485560401297437),(1343,2914918868503589240846),(1344,1040451375120113868),(1345,119860660633798),(1346,224855966539786),(1347,15090724729618744590346),(1348,224854490456104),(1349,38689611147776452572176413),(1350,9187573055923462799573),(1351,106114483224733),(1352,23287824478),(1353,190221619159069),(1354,119861331779735),(1355,4206317070394803175430),(1356,123709823361169),(1357,123708816728209),(1358,95669055742095),(1359,4464535439940503601184),(1360,279801955150999487070983520271),(1361,186368428949510),(1362,25390246441298028774383656),(1363,1094492920239800467),(1364,569508639874179046496250413171),(1365,576512431497625622),(1366,12953321533),(1367,106115422945459),(1368,576504186167099414),(1369,106115489857593),(1371,1711500358142623804),(1372,1032480682670397408140445048914),(1373,492728548786953075409384194062),(1374,8486466158039527440518),(1375,69521278372141448312742088),(1377,114852675747837181495312435),(1378,12953550905),(1380,33853797224878442478633000),(1381,33853797224871843798024232),(1382,13892116495),(1383,15680196381248863199246),(1384,869295894427836561),(1385,34156176172663297475444776),(1386,1666430276203339874),(1387,4021768552223655493672),(1388,106115422855328),(1389,62129387061328),(1390,1657386792259428431),(1391,30830486416546749686562822),(1392,75264524642109967228846280),(1393,299614435835041842712264810553),(1394,190221619183645),(1395,172627285393437),(1397,129662016957052695708631120),(1398,7627077366491404415415201427030088),(1400,136354476007629),(1401,1711438234930520156),(1402,856719797112265680849350508615),(1403,8929206035155875692742),(1404,1085494518957662409),(1405,1666456668710273139),(1406,132506990485703),(1407,12322848430735546228806),(1408,130305953980587),(1409,1094475326778867880),(1410,1378133375638200343),(1411,116008611299462),(1412,9150593985088197378198),(1413,118761685434439),(1414,199018182058061),(1415,36271648864101102147436584),(1416,1711434386572714076),(1417,30829305680793252013359110),(1418,127008761258150),(1419,1040450275608019079),(1420,15200693613226860347424),(1421,11806461204855794393129),(1422,423374103060545568),(1423,16175136877),(1424,1121529912375042229),(1425,114852675774858779662188601),(1426,940931148387079202435282509884),(1427,1657386792259428429),(1428,9187568539678377894089),(1429,8929264583050610270409),(1430,16175128777),(1431,118761684885527),(1432,1094477526137757831),(1433,38689795628729639025369120),(1434,136902151209143),(1435,32644576221327636767703069),(1436,8560329705972183711912),(1437,8929061901822569136274),(1438,576524531561906268),(1439,1540294300318351379),(1440,136905372631213),(1441,136903762043084),(1442,1121523315976560841),(1443,8560329705974532849870),(1444,1121529363693281496),(1445,1121529364297220297),(1446,10469466139),(1447,11806492703664504242208),(1448,8117409665079062012051),(1449,162179173138438),(1450,59485386977857125768675234441385836614),(1451,14462706747891402465286),(1452,316946805790553202345128714272),(1453,17531343052985563827470346),(1454,4722888963654916227154),(1455,127006881423459),(1456,842273746773524627),(1457,1612416766616059942),(1458,9187573050424830730423),(1459,7858853456289592868936),(1460,10403111055),(1461,842273747646120104),(1462,8523238036351483216022),(1463,123159866687693),(1464,106115422945453),(1465,100065692762251),(1466,1044962122311327951),(1467,1035947225669820618),(1468,1612351895497400390),(1469,1121515068766748853),(1470,118761685901447),(1471,113809252556943),(1472,9187564044322335940742),(1473,6937391252185562137352696987500616),(1474,8929206035155875651785),(1475,96218677125259),(1476,1288149344155074582),(1477,59485062437019035034756677438475403335),(1478,1842034374364004401),(1479,1288077325875019790),(1480,6368958884011645846577117779017768),(1481,13892698187),(1482,819750800968704143),(1483,14020606479782770327612),(1484,121510599155912),(1485,7707632598309672750977353947643976),(1486,8855486620551492485288),(1487,1094493471136735379),(1488,16175128745),(1489,977399330801049802),(1490,16712081609),(1491,136905372631244),(1493,1292566082363998234),(1494,616567288468572639522555617454),(1495,17531416866987303042629638),(1496,1974377),(1497,13208954238095219023970),(1498,544759813907237043329574289551),(1499,1040455772629557383),(1500,1044962121035997319),(1501,1089990971155439762),(1502,8523368657784717525126),(1503,1040449725315375251),(1504,9150666051479267909830),(1505,1842022280406908934),(1506,12618090910408166268950),(1507,12322934001327489499150),(1508,8966090515553747280019),(1509,927847082864787489),(1510,168780672630856),(1512,4722789854223926640666),(1513,1121528813870399686),(1514,1121523865061171369),(1515,106115557187752),(1516,9187582063672540201140),(1517,9187568547375093317812),(1518,4464639049123836264488),(1519,104575551798932480008347677),(1520,1035933474257379361),(1521,972895730904776839),(1522,103916399558813),(1523,224854087524358),(1524,1441218405574549536),(1525,14020966698481915174944),(1526,1747432393037717551),(1527,222657211752454),(1528,123709890822301),(1529,123709555277981),(1530,1819489987075645487),(1531,1666398390298886226),(1532,96218408689799),(1533,856720401243575448699555807258),(1534,106115557032093),(1536,113811198722191),(1537,981904030141407378),(1538,102266326843558),(1539,208914793332796),(1540,28723388481),(1541,113811198886033),(1542,1049465169229701254),(1543,127005338452137),(1544,1414180314733207581),(1545,1288079523354746894),(1546,1040448076048335047),(1547,96218677100583),(1548,4169378524262824124442),(1549,118211392708743),(1551,106115221528733),(1552,35365323317178014145806376),(1553,972895730300936330),(1554,10469728283),(1555,130304208887976),(1556,1711438234930085933),(1557,69521315270132641979064454),(1558,18438037404183536125165574),(1559,1040432681274695830),(1560,8523413684433464967302),(1562,96718788228419618215272465),(1563,968391031765778567),(1565,199026838945834),(1566,1040455773166624934),(1567,69823804979453883109982342),(1569,8855274904080005603375),(1570,5050919226832315711663304863244487),(1571,96718788480624495413166097),(1572,1878064824006098994),(1573,4722789847626051567654),(1574,11437499272096421175334),(1575,977399330801049742),(1576,128107534688406),(1577,599232499111764944048062873743),(1578,127008760782983),(1579,708167595791243879978815979542),(1580,133056410730662),(1581,8486511180284925698087),(1582,113812943519879),(1583,132505044328590),(1584,1414162722278776874),(1585,121510666264714),(1586,1049465171377447046),(1587,1630365194092240943),(1588,13651108585133172252722),(1589,1121517817747382456),(1590,1035947225669755014),(1591,1666395641519857714),(1592,113259361722383),(1593,136903761969247),(1594,1504252308690165830),(1595,111225898279992691517685777),(1596,9187568547373482696884),(1597,8043645160598039691296),(1599,1540279456911474743),(1602,927843788289327131),(1603,1080966175620202523),(1604,106390194929471083826642973),(1605,132505782575302),(1606,4722776353871411855374),(1607,1657386792527921232),(1608,968382784086392978),(1609,423374103060561962),(1610,927847080649941007),(1611,6973707025611310088330),(1613,56826413423925238221193362),(1614,8523413693231168536710),(1615,101716571013289),(1616,127008760193063),(1617,1080977166776803345),(1618,12482781245),(1620,1035929631335964806),(1621,4464639043075850993704),(1622,190221619183627),(1623,123708816752797),(1624,7932924208295196156042),(1625,23575750664013640577925126),(1626,111834788989416825252872242),(1627,119857237205085),(1628,1089984367642452046),(1630,1089950282781990928),(1631,7600878270131204579382),(1632,56826413423925238221193367),(1633,1035927977571672118),(1634,1532018),(1635,869297544769216672),(1636,842269348727054478),(1637,851283146326794409),(1638,121510666248348),(1639,1013429776415981724),(1640,136902151053472),(1641,123705796304985),(1642,972895731106365586),(1643,127008761045127),(1644,127558852501670),(1646,1080992019110371495),(1647,9187577558973266985127),(1648,75264561576132708304060583),(1649,13577348635934797389872),(1650,111225640025577860217970735),(1651,1121528813870096557),(1652,576510785451843598),(1653,1558296054712623130),(1654,4908912642396202648349303235002568),(1655,131957033476281),(1656,1630362445313171503),(1657,1121523315976298665),(1658,8597218682273772396691),(1659,1121502422638190765),(1660,69521389070624137571532934),(1661,15033958529),(1662,118761685573767),(1663,16174784685),(1664,1121523865061171383),(1665,9187568546825404866761),(1666,136354475982937),(1667,106115154387104),(1668,1103483076057931942),(1669,9039854957905986379926),(1670,101167351849095),(1671,8597218685024632193230),(1672,11745411211),(1674,8929075413172348158118),(1675,74962256293718159898493070),(1676,981898531710288010),(1677,16712081577),(1678,8855364996965891448886),(1679,123709488201888),(1680,927841582420713487),(1682,73146875099735434166681735),(1684,1612351895497400358),(1685,128106460790951),(1687,130304611573926),(1688,106115490046133),(1689,8597218683924583628934),(1690,38689611147776452907720733),(1691,13208337187767973437478),(1692,11745214503),(1694,599232499111769452597506064552),(1695,599232499222458924788975255720),(1697,932356187030143111),(1698,229255758446652),(1700,75264635363083714307678375),(1701,199019188731946),(1702,569518312424582741825109966982),(1703,113810930253963),(1704,75264635363083714307678358),(1706,9150666051479267508390),(1707,15101239507),(1708,1121523863249158325),(1709,8265069165717538734161),(1710,932341339932188806),(1711,1121523862846480534),(1714,1062225701984066208323351543830),(1716,1099002567986659442),(1718,1630356947285434410),(1720,12953518141),(1721,522467590057500701),(1722,6936818040514165268627),(1723,1013431426757615773),(1724,1810527),(1725,117661100073106),(1726,981886983817895994),(1729,16644530293),(1730,1090003059340124272),(1732,18438258805648117498970122),(1733,1116992770998689846),(1734,616568195199875894981376540872),(1736,1094495120471548039),(1737,233653804859440),(1738,6899906541816393212043),(1740,1121523863517585497),(1741,896317493198766215),(1742,6899911046515666509959),(1743,279803768429039432424491483185),(1744,9187491977930661314694),(1745,977390530680995974),(1746,127005942538415),(1747,1103498469489172659),(1748,6936818046012461760659),(1749,968375087236792467),(1750,1040432681274720431),(1751,544998783139414076),(1752,576504185160417297),(1753,9187568552321285021865),(1754,1121515067424563317),(1755,1121529363692978356),(1756,1121529363625943209),(1757,11437499272096421175318),(1758,436900847076180000),(1759,1753183),(1760,121510733406406),(1761,1990714),(1762,1785951),(1763,14697832565),(1764,1687647),(1765,8486430115490425069607),(1766,828762948898177171),(1767,119857236893723),(1768,86446239585475346231984142),(1769,12214525975),(1770,75264524642109965081100456),(1771,1035947768780972122),(1772,1008926177123631179),(1773,14362787863),(1774,837769589873303595),(1775,118761685925911),(1776,101716369670293),(1777,4464548966684519170080),(1778,837765749502230666),(1779,837765749502435463),(1780,837755298705260571),(1781,9664061455),(1782,9187564043225643098295),(1783,1094502817254269129),(1784,28455084126),(1785,1396163716999208998),(1786,6125438744705404038538038238920710),(1788,96718788444595699669393440),(1789,1819518574713471015),(1790,1121502422369714342),(1791,1008919572671488015),(1792,157786026164253),(1793,36272091640008663909163026),(1794,972895731106341011),(1797,11409670190),(1800,222657614946376),(1801,297140974715081595626671513649),(1802,224306882388040),(1804,6863017558368784269427),(1805,222109000056931),(1806,36271648864101102483046444),(1808,10847144907794660253719),(1809,1842038771873669164),(1810,869293695404581009),(1812,7627097173532032967984400132669488),(1813,6125540256393235927987932551790632),(1814,13893156879),(1815,127007485730951),(1816,1630416871809695759),(1817,233653469462570),(1818,12987016787981838319633),(1819,113811198918795),(1820,3579087224648625111046),(1821,896308694555410572),(1822,100617059156103),(1823,113811735830663),(1825,120410415939723),(1826,120410415964299),(1827,12470512453119216607250),(1828,213858971246598),(1829,1121530463808970936),(1831,963872585308356635),(1832,62128984408106),(1833,75264524637602519310827727),(1834,38689205319407381053177873),(1835,11745214507),(1836,11745411087),(1837,1121529912375124149),(1838,213858702778378),(1839,96218408665131),(1840,106115490029747),(1841,12953493683),(1842,15053088153034193207368),(1843,1049465169229701263),(1844,162181455118376),(1845,1711431636585504828),(1846,891425031574052344718489354278),(1847,16175079584),(1848,38689094481296608926752810),(1849,1657395039200673840),(1850,2176950012070290743302),(1851,1121520017106231513),(1852,2176963526717933445159),(1853,15101263965),(1854,9187347838004714799261),(1856,9150436343156508639388),(1857,136904298823840),(1858,136904298463389),(1859,222654258888719),(1860,16175046873),(1861,1918673077040220094479),(1862,1842015682263474191),(1864,1558296054712623163),(1865,3173083196499941277706),(1866,1414163272303001647),(1867,75264561576132708304052391),(1869,1612380482799722566),(1870,113812742193227),(1871,7261399777570449922909246547361830),(1872,103916131229862),(1873,4169387534761419202592),(1874,123709756252305),(1875,10551947481162623344672),(1876,2398310943704054120463),(1878,1121520017038999712),(1881,9150404801458388541468),(1882,13651135613328006242354),(1883,136347495825517),(1885,113811198886023),(1886,11141234734),(1888,66497856824778177679360139),(1889,14314966166514163875880),(1890,27203745788116975902408719),(1891,932341341542989959),(1892,702640709861343247),(1893,1080977169931051089),(1894,1121523314097201318),(1895,1824007880018452495),(1896,1103503417291497651),(1897,4722789864667475001361),(1898,131956428775520),(1899,102816082665614),(1900,136351656190009),(1901,136352327213111),(1902,10551960991960700026902),(1903,4169387534761486311456),(1904,316941969976585272188394233888),(1905,38690090848697360352673840),(1906,981863890114289680),(1907,1080949679992610877),(1908,1080983767806246939),(1909,409870998947733518),(1911,4722789871266356789270),(1912,8043708243427744768027),(1913,8929264565456276480169),(1915,3468397749161574129696),(1916,53175245572228331539964286925090848782),(1917,1121528813870317752),(1918,981902378725490711),(1919,27506161791550352840015878),(1920,1932094270068727822),(1921,12027736552154121953286),(1922,38689205319406831163146266),(1924,3579087224651779645480),(1925,119859250946183),(1926,837769592356388891),(1928,33853022367048455967801360),(1929,297140974715045566830726447156),(1930,36574175430877293685628960),(1931,2068966728099994729561739118305286),(1932,75263602219316446341030067),(1933,38689869402176441069002778),(1934,927827291252809756),(1935,108202698242195238399959087),(1936,131955220652110),(1937,9150512902143969075257),(1938,1121529913448792245),(1941,1288079523153321998),(1942,13208386727914703872047),(1944,11585672273262237646895),(1945,1080966172666880043),(1947,927843781712404495),(1948,8855364976073895190575),(1949,10551893426970166534161),(1950,837755302261776400),(1952,10469777441),(1953,1117012566838542363),(1954,871572052649856674244758044704),(1955,837748699420811279),(1957,13824811023),(1958,871575681714783857908936065056),(1961,136902151168160),(1963,1121502421430018193),(1964,106115221397649),(1965,871582330806719663732727447584),(1966,9664471073),(1968,8929075414271926919334),(1969,114856808228357050339016764),(1972,106115489833105),(1973,510087516992149416944947429398),(1974,134703127920821),(1975,6937153602757642903437406078885910),(1976,38689795628729638756933664),(1977,106115221528717),(1980,1085494518219399373),(1981,1085494518420791503),(1982,106114483200145),(1983,8117553796212875042955),(1987,75264118642582117221253288),(1991,1040450275608486038),(1992,708167596529302794111547605014),(1993,38690090848697360352739384),(1994,100949475365900790123339790),(1995,981886983817609243),(1998,1121531010343166133),(1999,616567288431679147526644490420),(2000,1035937327380496551),(2005,1657386791789264913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac4b58a3b1b7d 0x237c69989c68a3f 0x3114247466792d6 0x134426986670962) (w 0x25ac28f84f909ee 0x147e1f58a1d06f6 0x271c29984d11a1d 0x4946398a2b06ae)) (q (w 0x28744b583eb0a3e 0x28844e941259b8a 0x2ed4025800b0196 0x26142e784870b6a) (w 0x221427c83f907fa 0xdec25884af1112 0x18ec6df812512d6 0x134c4db835a8197))) (q (q (w 0x32c29984f909ee 0x5a2065cdbf12d6 0x32c6e24125827a 0xfae0768c2a8197) (w 0x32144ae88f1028d 0x37220a3c7dd1016 0x139c13e40cb8196 0x13de41687dd1016)) (q (w 0x147e1df805309ad 0x151400589e7154d 0x199c7bd889a8ccf 0x12c425789b90772) (w 0xdf41ff804f177a 0x32c1bd896b11f6 0x3c8427b40cb9b7e 0x32e0658dc886f7)))) (q (q (q (w 0x191a27bca451de5 0x26e2333c64d0d26 0x32c3e046938772 0x3b6c0b288a68da7) (w 0x1db4637474b857e 0x1f3c3a586230ef2 0x19342fd86d304a2 0x1f4c3ea863b12d6)) (q (w 0x25ac29b863b0f86 0x12646e4869311f6 0x1f02326c96b0962 0xc4c33386d3858e) (w 0x7f417483470f8a 0x199e06585a50b6e 0x1b40b482e91ee5 0x26e41f181330146))) (q (q (w 0x32c34983fd09ae 0x147c4b584b10a6e 0x5442fd866700db 0x12c46e4864d0a6e) (w 0x34bc3fa40a392d6 0x3e40ba874d034a 0xfe426b85b706ba 0x216c349806d145a)) (q (w 0x18ec06580a3100e 0x15146e4864d0e82 0x2242036c96b0962 0x14fc2fd83f906ba) (w 0x204c40c88150d26 0x1f4c24c863b00da 0x12c42a28dc90e82 0x2e8a036c96b0c9a))))) (q (q (q (q (w 0x36fc6e4806d09aa 0x135a036c96b0a66 0xb1c3e240a3818a 0x18dc0368dc4818b) (w 0x2a02036cd791b8a 0x2732065c8fb07ae 0x103c23041339b1a 0x217c03d88ac88c3)) (q (w 0x20dc3dd87f51032 0x57e0af87a080f7 0x1ef226ac9c90a65 0x3bc417c415f82be) (w 0x193618f8c068a3f 0x18b415f85f912cd 0x15f45a346678c6a 0x1d2e2d385a08d27))) (q (q (w 0x19363ec864d1029 0x29723a6cd1b1ba9 0x1db62588a8d0876 0x1dfe23484730bed) (w 0x1e2e1a68e810695 0x7160e581c512e5 0x2f420e5c0c301b5 0x8c440a8ee71e66)) (q (w 0x1b44cf821d0f7e 0x205e76d87f88feb 0x210642f8c190fd5 0x21763eb8c191009) (w 0x414447ca9119d5 0x207c3ed881b0ca2 0x224603688291012 0xcf2453c06d1639)))) (q (q (q (w 0x13245cb48ad8cae 0x1b448689211283 0x259e6958c2292af 0x25ae2858a410b9d) (w 0x2616247897988d2 0xe1c2aa877f12d5 0x2614666802b14ca 0x25e424945558ba2)) (q (w 0x5e46f245558aaa 0x29942fb877f0c2a 0xe1c222855b0926 0x87c6118cfd0016) (w 0x2a7a2adc639199a 0x373c42e88410fea 0x194434e461580da 0x1854448816700f6))) (q (q (w 0x13642ad87bf03c6 0x1b42aa863902a2 0x2a4c3298a9080f7 0x203c40587d9102a) (w 0x6c446e41e380da 0x6b45f581e70e3a 0xcf43248459086a 0xbdc17c855b817a)) (q (w 0x23bc48689570dda 0x373c6e8869510c6 0x78c2ea8313133e 0x125230ac06d0c72) (w 0x264013c0270046 0x1c430a889102ce 0x136423b81e300f6 0x1ee2aa81510c72)))))) (q (q (q (q (q (w 0x1f420f1c1cd1305 0x373c0f186158462 0x199c4b3821f0f7e 0x34d20f1c31302a2) (w 0x207c40d85a70ca6 0x1a7603688250fb6 0xc643ee8ceb0fc1 0x1a54477892105f2)) (q (w 0x1fd60368dcf13d2 0x124c10e80df0386 0x87c67e800b088a 0xa8417d484182a2) (w 0x24040e682130fea 0x374434a869911de 0x21043df8c7110ba 0x59c03681511b9e))) (q (q (w 0xbda0f1c1e30d3a 0x195c17c89570ab6 0x1bb448688ef0626 0x37442adc69510c6) (w 0x1a74420c06d1b9e 0x1c4013809902ce 0x5442ea847703c6 0x13642aa807b0f86)) (q (w 0x48c285407b8c72 0x25e466a41e38386 0x1bba2aac07b0012 0x335419e842312ae) (w 0x544189899f1db2 0x13244c8485d9b9e 0x2376036892112ae 0x1b8439887851281)))) (q (q (q (w 0x250603682f90dce 0xc643ee80790f45 0x237434a8dd11282 0x11a428581230386) (w 0x22440b38cd50846 0x54431c84d910ba 0x21760368dcf0012 0x1a5446e842319a9)) (q (w 0x373c42e80711ba2 0x1b4004815109b2 0x11a40f1894090bb 0xc4c66a81e38846) (w 0x373c004863909b2 0x344463887be9123 0x18b469586951ba2 0x108c2f3849511ba))) (q (q (w 0x5440b38cd501e2 0x1b46e78009000a 0x210403888908bcf 0x136423b85e70d3a) (w 0x1f0c42e81510baa 0x1ee31c807b0aaa 0x12542f988cd0579 0x17cc3c345558926)) (q (w 0x2e7c4f284930016 0x17ce0e687be8bcf 0x17cc46b88fd0b25 0x155406f87f50386) (w 0x5ea2f9c1510bce 0x2c842c487879682 0x17cc3b6c5d10eda 0x136403d8ccd0ba2))))) (q (q (q (q (w 0x1944329885e8be7 0x37c0f184928feb 0x2104038855b13d2 0x175426c84770626) (w 0x78e0368dcf0c72 0x156e03687f50001 0x2d9453785e911e5 0x179c0f1869d0ab6)) (q (w 0x78e03d85f302a2 0x1b42aa80df0291 0x179e0a885d10eda 0x20243228db50ab5) (w 0x205432685a70ca6 0x1cac45487850bce 0x1f6408089bd0e66 0x1ec0f1880f1016))) (q (q (w 0x1ee666863909b2 0x20ca0f1c00919a9 0xdee1bd85e78ca6 0x1f1c3e585a71a69) (w 0xdea2f9c06d0fa2 0xdee03687f50f2e 0x1ec203dc07b0a71 0x1b4777894f00f2)) (q (w 0x1322326c06d14a2 0x19323b6c06d021e 0x31442c380df1246 0x5940b185d117e2) (w 0x301a3cbc53902a2 0x29a43db87ab0626 0x1ccc39588a90f0a 0x37c24984230eda)))) (q (q (q (w 0x207a420c10f0e6a 0x21043d8884908c2 0x5440b281630f8e 0x18e403d879709b2) (w 0x37c76944618a72 0x31442c389230f52 0x17440a8816502c6 0x1e5e0368bf10a72)) (q (w 0x1e4207870f1351 0x58c40487a9047e 0x205429c806d02ca 0x203c40583af0f2e) (w 0x1ee31c807b08c2 0x22041898785156d 0x1cac57a8c7488c3 0x1c3e03683af123a))) (q (q (w 0x20b408784d90259 0x1e5e67d882f00da 0x118603684611041 0x1b4096c10f0259) (w 0x1ec242ec4611083 0x1b442e88451caa 0x224603688b090bb 0x1b43e68f4511ce)) (q (w 0x11a44f585049163 0x1ec46ec39f1a1e 0x24ac45848f38ba2 0x1ec26c815111e6) (w 0x136442e87969163 0x1e5e03d88bd19f6 0x173a42ecf5d0f99 0x1e5c54788f393fa))))))) (q (q (q (q (q (q (w 0x1e5e03d85071162 0x11841898ed90a25 0x33ec26c88dd0f8a 0x20ba230c5d100f6) (w 0x43c44748b19796 0x57440f488f80da 0x2d0247ec84511bb 0x2c84687817b08d2)) (q (w 0x1f2a491c39f0b12 0x248c2aa80df0e6a 0x11842e884d90f8e 0x155622d87cc88c3) (w 0x5ea230c07b08c2 0x27542e88923837a 0x25067be8f5902c2 0x1ec283879708c2))) (q (q (w 0x1e5e3878a4e88c3 0x20cc4168b591035 0x255e0368cfb105e 0xc4c52b88f5180d) (w 0x208442888451bb2 0x1e5e036879691eb 0x21044b3cb331091 0x23d467d895700da)) (q (w 0x22c444788dc9083 0x118426c88f51082 0x4b2420c07b19f6 0x1b4417882d0caa) (w 0x223e72b87be825b 0x22e475385a100e2 0x1ccc39788a90ebe 0x21146ec85a714ae)))) (q (q (q (w 0xf7c054472f90a2 0x11a445c850500e2 0x37c39984931152 0x3b2c0b0873514ae) (w 0x141c26c8797075e 0x1b432a84d912ce 0x4b626c812d0e5e 0x1e141efcaad180d)) (q (w 0x376452b872b0a0b 0x1412283c851108a 0x5443e8840b0e1e 0x5443e385070f96) (w 0x118442084d9025a 0x1ee31c87c300f6 0x1a72096c06d1521 0x5543f0446197e2))) (q (q (w 0x2fc42f987bc8a0b 0x12c42578461133e 0x1ec26c8e8911ea 0x41418c88ec88c3) (w 0x4b22f9c3af00da 0x169c514469d8fea 0x1b43fa88490fc2 0x1cce744807a8e1f)) (q (w 0x373c34e8ceb0e1d 0x12c42578bf106f6 0x1cbc417437b89b2 0x18e426c873306f6) (w 0x250442e469d80f6 0x3a241bd85068e1f 0x1364230869d02a2 0x2e5a1bdc07b0c72))))) (q (q (q (q (w 0x1e3a230c81f0626 0x2124230840b15d6 0x22c44ab446180da 0x1a76036888a8a0f) (w 0x574412840b11d5 0x118434e806d075e 0x136432a87330a0e 0xdec290807b0932)) (q (w 0x141e748884888c3 0x1cac1d78a7719d5 0x169c60387cb0eb6 0x243439d872b0a0e) (w 0x136424c852b0e7a 0x24341ef450780da 0x1f4420585290e7a 0x1364283806d02a2))) (q (q (w 0x1ccc32a87c70932 0x370c03d837b08c2 0xdee668817a80f7 0x2c8a1efc72d19d5) (w 0x28644458513121a 0x61c483446180da 0x218c753450780da 0x2952397c7bf0dda)) (q (w 0x5643d04733857e 0x1cf62fc89cc8e6b 0x117e22f84070ee5 0x167456e835d16bd) (w 0x24743ad895318ea 0x169c20587850f1a 0x233a3b9c3af180e 0x1b4440478d818e)))) (q (q (q (w 0x1e5e04287be8f1f 0x1ef2420c1651d09 0x169c428488182aa 0x20b420588489117) (w 0x23767ab8e24919f 0x27fa475c2830691 0x30bc3df48ed875e 0x206c0ac87ac91eb)) (q (w 0x25060368f5a920f 0xcea4abc2cb0cd9 0x59c29c49678462 0x25e60a8834a92d7) (w 0x1f424c1c1cd1875 0xc7c3f549858cbe 0x267e44087c49323 0x12aa4d5c53d11d9))) (q (q (w 0xafc6d244ab88d2 0x279632887d4937b 0x203c3ec8e010b99 0x287657287dc8b9b) (w 0x28a603684c7075e 0x3c8441986530c89 0x291604285069457 0x293e3da81870f4d)) (q (w 0x3352528c40d14bd 0x1b45284a559c0a 0x1b41ef814a94a3 0x1246211849087bf) (w 0x2aea4c7c4a5131d 0x1b424984950846 0x297e0c98ecc94bb 0xe0e1c1819d0ac9)))))) (q (q (q (q (q (w 0x298e03683af07e9 0x28ca528c15b14a1 0x201253bc46908da 0x2012546c857030e) (w 0x3b52522c857148a 0x11cc4e64a918caa 0xbc06f81ee954f 0x7be036840b10fe)) (q (w 0x19ca3ccc06d0f31 0x57442a4aad81c2 0x27c603689f0956b 0xada528c3af14a1) (w 0x29dc6764a95952a 0x20da53bc07b1466 0x35dc5954ab79972 0x26543744abb97e2))) (q (q (w 0x32c415e499585ee 0xafc12389709583 0x25c60cd8c2f057a 0x5320a4c06d0291) (w 0x1b423f414d80da 0x14ae036852a88ff 0x53a0a5c06d0295 0x1b4265414f80da)) (q (w 0x132603684c88997 0x14b2263c06d098d 0x1b4294452d80da 0x120e03684828a53) (w 0x1202242c06d0909 0x1b4266448180da 0x231603688c4899b 0xfca1f8c06d07e1)))) (q (q (q (w 0x1b41f743f380da 0xfd603683f487df 0x1af24a7c06d129d 0x1b449d46bd80da) (w 0x27de03689f69277 0x27ba284c06d0a11 0x1b450249ef80da 0x289e0368a26940b)) (q (w 0x1a8a443c06d110d 0x1b450c46a380da 0x193e036864e9433 0x2aaa512c06d1449) (w 0x1b45454aab80da 0x2b1e0368afe9517 0x2e0a574c06d166d 0x1b44464aeb80da))) (q (q (w 0x2bbe0368c92911b 0x2b6a57ac06d17bd 0x1b444a4adb80da 0x2bfe0368b5c912b) (w 0x226239fc06d0e7d 0x1b450f489980da 0x2c760368dd0943f 0x2982591c06d1b5d)) (q (w 0x1b454f4a6180da 0x2cce0368de2953f 0x394259bc06d1be1 0x1b42cc4b5980da) (w 0x228603688a08b33 0x3a8a53ac06d14e9 0x1b44354b5d80da 0x2d7e0368e7090d7))))) (q (q (q (q (w 0x312a5b2c06d1b79 0x1b47704b8380da 0x242603689089747 0x2f425d4c06d1e09) (w 0x1b477b4bcb80da 0x2f460368f14979f 0x3c6a5efc06d1dbd 0x1b42374bff80da)) (q (w 0xf0603683c088df 0x12f260cc06d1f25 0x1b459e44bd80da 0x30760368f6e967b) (w 0x315a4f4c06d13d1 0x1b46444c2b80da 0x30e60368f4c9867 0x3daa4b7c06d12dd))) (q (q (w 0x1b47c84c3b80da 0x2ae60368ab89883 0x332000c06d0001 0x1b44af40cd80da) (w 0x2fee0368bfa92bf 0x3dc22e1c06d0b85 0x1b42974c4580da 0x312e0368ee28a5f)) (q (w 0x3b7262bc06d1ddd 0x1b43dc4c7380da 0x19ee036867a8f73 0x2f62036c06d03c9) (w 0x22420f2ce4b0afa 0xf6455f4bd99e02 0x1efa55fc5cf146e 0x272453b4c7d927a)))) (q (q (q (w 0x2f562c48bd494ef 0x2f525bdc2df16f5 0x5dc2c482e117b6 0x320632b87c497b7) (w 0x1f3a641c7250905 0x162c5bb4c8986ca 0x9b264cc4b11927 0xd1c142817b0646)) (q (w 0x329e67f8b3484db 0x2c0c54aca950bed 0xb6c3178589194e 0x30ac3df4b038c6e) (w 0x54431c863711ca 0x18bc67a853713da 0x376c24087271152 0x150c58185f71806))) (q (q (w 0x12c431b87c90932 0x32c631585d09807 0x27e41a34c039806 0x18bc2c48cbb9cc6) (w 0xcba601cc031962 0xd1c2e7826503fa 0x31c2132c63904da 0x992136c07107fe)) (q (w 0x18bc2c4834d02ca 0x300c21185f71962 0x9961cf85431606 0xffc601c02d1b35) (w 0x9961328c809963 0x14cc13286270ba1 0x1fec4908a9284cb 0x283c34a87d70ffe)))))))) (q (q (q (q (q (q (q (w 0x9943e94cd58292 0x336e0be8ebc84cb 0x33e451b800518c5 0x240e481848498c7) (w 0x1fea67dc3650909 0x200a67ec82b0a3a 0x2a3a28ec83d0a3a 0x4143ff4cff82ca)) (q (w 0xd9436a87f70fae 0x31c466a8cfd0a3a 0x69404c821b0f7e 0x91c46c80070012) (w 0x1f246ed82bf18c6 0x142c59a83470efe 0x173c4f58c2703fa 0xe7c2a1863902f2))) (q (q (w 0x142a082c5d10ace 0x182c4f5834d02ca 0x1f4c1328c810c62 0x150c52a85f68437) (w 0x142c1cf860b08d2 0x5440b28167020a 0x86c16d8ba517aa 0x9943e98c8113d6)) (q (w 0x396c5ea817b0a72 0x9944e487d31902 0x18ac1a64105974a 0x4142988c810ba2) (w 0x3e1c69f410584ca 0x99601281a48437 0x120c39388a90299 0x376c0a387cf06ca)))) (q (q (q (w 0x14dc0a8816518e2 0x32643e489ad13da 0x2e9426a84990962 0x17542a2863b0e9a) (w 0x2cd20a3c7bf020a 0x15145ed86930436 0x51c16d81050baa 0x28f41448d3c8437)) (q (w 0x147616d8ded14de 0x12c410d839f1931 0x2f6c31d81470a3a 0x13520a3c1050baa) (w 0x2e941cf821b9932 0x13565d284d48a3b 0x3cc1ec8cf50145 0xa142e782b70b72))) (q (q (w 0x5ec2e88de70a62 0x2cd4653834d1ec2 0x12c45ed863b05b6 0x6945a08de68147) (w 0x135425a80a311ca 0x4142ea8bdb0c76 0x18f2051c39f028e 0x2f5c1a3414783aa)) (q (w 0x51c6f38a1109ab 0xe7c0d28025043a 0xb7c26a45319a36 0x8640a3817b03c2) (w 0x51e68d85311a22 0x14c634a89210991 0x1a4e242842b0f95 0x1c9e10c8e670439))))) (q (q (q (q (w 0x28c08285d5028d 0x20b42158a1c828f 0x146c41c48d99056 0x146e1f883af108e) (w 0x211c41c8f1f0ffd 0x10ac54987de935b 0x23644d68e7b1452 0x1a5434b89210e9e)) (q (w 0x2bda4d6cddb029a 0x31c44d68a3b0956 0xf0a255c5d5070e 0xffc1fe838903c6) (w 0x25c0258cc083c7 0x11a40f18cf91346 0x12ac2998ba70c7a 0x1efc05181050baa))) (q (q (w 0x48464d863c83c7 0x159c31581e3000e 0xd2c0a881670ba2 0x173c2da81fd068e) (w 0x5d467f85451baa 0x28c08285d502f2 0x18f2090c147174a 0x28e08285d50146)) (q (w 0x51e0a4899d1bd1 0x78e16d8d0b14dd 0x12ae29989eb0a15 0xd1a285c2db09a9) (w 0x33dc6d9817b0642 0x2f6c26a49a385b6 0x135605181050baa 0xb7c0e0812102f5)))) (q (q (q (w 0x28c4d184d505c2 0x39b2082c1050baa 0x1e40a6412182fa 0x13561dc88fa8383) (w 0xfca464c0231191 0x13ec55d49ad93c2 0xa3e14782e293c3 0x11ea171c2bf08f5)) (q (w 0xb8c19e4a1d8466 0x34243184a299bf2 0xe0462c4a5585ae 0x21940a54abb833e) (w 0xffa5eac0ff186a 0x97c6d54bdb8116 0x251e076894684bf 0x1d8c29683d50b8d))) (q (q (w 0x2f8a61ac4110e76 0x2141f94be381de 0x2b62da80ac98c7 0x335620184dd0a59) (w 0x52a67acc510b21 0x240794cfd81fe 0x2ec37c4cff800a 0x6ac1064d0988ae)) (q (w 0x5c0d58c2c9a17 0x84410780b3007e 0x22a4360814d0296 0x110c5044c2d84f6) (w 0x344e6858e2a9a1f 0x1bd41a08c2d067d 0x1bd43608ef8985b 0x224447385289a47)))))) (q (q (q (q (q (w 0x1a8a294c65b0942 0x34b60a78d279152 0x2862680cd010001 0x1b646f94d33921a) (w 0x34ee1d180329a6b 0x289269ec73709e9 0x247c1f94d3f839a 0x37e248fc40b10ea)) (q (w 0x19dc6f94d41863e 0x8cc3f74d478d2e 0x24de49b89d28fdf 0x13326a9cec71ab9) (w 0x3344144d5d9242 0xadc0cc891a9ac3 0x66c2b24d638576 0x35ae01683fe9acf))) (q (q (w 0x37622480dd01a1 0x24b26b7c42b13e1 0x10ac2664d778e4a 0x1cb639684cc9af3) (w 0x1eca6bfc89316f1 0x2a746a748b39166 0x8643df4a9d83be 0x20526c0c17d1a9f)) (q (w 0x1cb453e4d8784a2 0x8843df472d8202 0x363e3988cea9b1b 0x1efa40bced9102d) (w 0x33b42244d9791c2 0xfc44948a6899db 0x29a631d81dc9253 0x52a58cc78f1631)))) (q (q (q (w 0x24243fb4d9b80ee 0x13226d7c8bb1026 0x10ac24244c98856 0x27a40a3880e9b6b) (w 0xcf43c786ec828f 0x36f6038876493d3 0x37ca6dfc6d11be5 0x3c8c40d4dc3858e)) (q (w 0x2c644a988c29b8b 0x1c9424248c38c9e 0x53c23e83f49b93 0x8c458c447d8e26) (w 0x31266248a189ba3 0x138c2668cad1dfd 0xd9c1af892109ca 0xebc3cd8a1913e6))) (q (q (w 0x644688809886bf 0x10ac1af43679296 0x3756042814e86bf 0x13340a783ed0909) (w 0x37961928f689bc7 0x14aa4e7c9cf0c9d 0xa2c6ac4de989be 0x37b616f8f249ab3)) (q (w 0xa3e316828f0c69 0x193a316c2df068d 0x1e3c5114df18ebe 0x862511c5a70ca6) (w 0x3052132c21d04ca 0x37de1fe83ff0772 0x14b2700c0cf04dd 0x9dc3374e05883a))))) (q (q (q (q (w 0x381e20588748cdf 0x882704c23f1f55 0x6cc5654d539aa6 0x383638988909597) (w 0x3ea4e7c3af139d 0x3ee0a5814d01ca 0x10ac707c3af0999 0x387e3ff87fb1c2f)) (q (w 0x1f5a699cd330c95 0x59c0b287a71e76 0x7346214e2582a2 0xeda713c2110426) (w 0x7244ba4e2b8792 0x52c17c803b0022 0x23bc448890f1556 0x127c3814e419432))) (q (q (w 0x1e44944e4d8936 0x21f6706887c9253 0x394632a84f10e7d 0xd94641cc831121) (w 0x399e11f88a69cab 0x287a699c3131a65 0x8ec4ab4e718bf6 0x39ee19f833d046a)) (q (w 0xff41ff839b1731 0x28ec2588a768737 0x24342cc82f89733 0x22e434a88ef1242) (w 0x166631c88150632 0x6dc052801d0061 0x18d41d2856307fe 0x12dc2c183750a72)))) (q (q (q (w 0x3b2c1d78928803b 0x2582018c7b71066 0x320450c40a582aa 0xe96282881e836f) (w 0x120a2b1cdf10b45 0x20222d1c92d1dfa 0x1f624b0c819058e 0x20523f0c7e114ae)) (q (w 0x208252bc849021e 0xb9c1a3445b88b6 0x39fe13287be9be3 0x832740c2511449) (w 0x23c45734e8f8462 0x36ec3688b4e91e3 0x191c23186088da3 0x1e3c3c283131a66))) (q (q (w 0xc3c73a814a8c13 0x22a407282c1058a 0x1a8c4a78b1910d6 0x19b2748c3331902) (w 0x51472e82f7061a 0x3a8e7248ec29d33 0x25cc74c8aab144e 0xccc64086a30cfa)) (q (w 0x3aae03f80831d33 0xd04748830f058a 0x32043c786ed067e 0x2141fa4e918666) (w 0x3a44818b8e9d5f 0x2abe1568aae9d63 0x3c6275ccb7102f5 0x36dc2c883570742))))))) (q (q (q (q (q (q (w 0x8621d0c25d04d2 0x86275fc1db0562 0x102c53a4ec383b6 0x88618182209d8f) (w 0x20aa766cc811561 0x20b441a883118d2 0x5441a68554906b 0x3b5629f884e9da7)) (q (w 0x39324d4c2311351 0xffc41a4edb8ce6 0x159476687990ee2 0x91c766cc810a8a) (w 0x3bc68682b101be 0x3b4c134863b0056 0x1efa76ec2ad1236 0x34341588edd0442))) (q (q (w 0xd1a76ec91b055a 0xf0217ec21705fa 0x26163df87cd130a 0x3b7417e82691346) (w 0xab4158891b1a1a 0x2a6c0b18eac85fb 0xd946da49a397e2 0x29c0fb81de9b6b)) (q (w 0x544742899e83ef 0x8843df8ecd1d5b 0xac406f82470c76 0xbf401580ef1a1a) (w 0x9a448d8aaf055a 0xbf65a180f28443 0x1fa2425cc6f1095 0x1fa6425810118de)))) (q (q (q (w 0x1fa43f28101108d 0x32040db8aab0ede 0x18c42fc899f0fd3 0x7945d680df048e) (w 0xab4761826904ba 0x79631d82b10442 0xbf403185b50401 0x764002826703ca)) (q (w 0x8846db858902f6 0xac415682691a2a 0x11d46d3406384ba 0xd645a041d99da2) (w 0x76431882fd03cb 0xc1468a806300be 0x9a46db858902f6 0xab4002825d04ce))) (q (q (w 0xf02031c2b10442 0x320444842018caa 0x1784215884a860b 0x212e60e882c88eb) (w 0x113a5d6cebf0441 0x2eb43df4c1d88d6 0x18417e853a98df 0x1408b8bf10276)) (q (w 0x5442c68d15933e 0xe842c18d149b4f 0x99c1348db71b4e 0xd24031822104ba) (w 0xab476982ad02a2 0xf7e1ef88489a2b 0x20ba6d3ca911561 0x18c424c8da70d3a))))) (q (q (q (q (w 0x37c26c8ed11b4f 0x2a441568d1518de 0x11c406d4ebf80c6 0x99c0ec813d0c62) (w 0x31c44a741d984ba 0x37c08b81d900b6 0x18c5488d1518de 0x11c615682211d7e)) (q (w 0x25546d385f90fd1 0xd1c2388a910c76 0x31bc06f82470b0a 0xab46db80631a2a) (w 0x2452238c26904ba 0x37620f7cee903de 0x7bc1ef8a7f10fe 0x19fc0a441ef810a))) (q (q (w 0x20b43ee81011456 0x18ec2fc895503de 0x37c1ae89dd0c62 0x142a280f30aca) (w 0x45c02f81d883df 0x11c40bd83a103de 0x97413382691d7e 0xab403182210562)) (q (w 0x3ca02fcd1518de 0x18c476880051476 0x884002805f1b42 0x18c202fc2ad04ce) (w 0x18c20eccbbb183a 0xbfc02f41ef9b42 0x3684768853480bf 0x14156826703de)))) (q (q (q (w 0x5441568ed30442 0x3cc2a28c3c87bf 0x1616245838888e3 0x37c33fc071129d) (w 0x1fa65578c8107be 0xbf64f182fd0265 0x21fe0028da102d9 0xbf443f853302d9)) (q (w 0x39cc3db42fd800a 0xbf43d2894f00ee 0x16340df878f0ec6 0x88406f82670742) (w 0x36dc2b38c8107be 0x2abc3df825d055a 0x1fa40318bad04d2 0x14158826708e2))) (q (q (w 0x17e134805f0442 0x18e3e882311ce5 0x6fe16e85891b6d 0x6fc15d8b6d1d2d) (w 0x974134817b05ba 0x37c4a741bf80be 0x9a669388b88443 0x204217ec4df14a1)) (q (w 0x21121d0c3c11142 0x31c435e43df9166 0x163632a87cc88e3 0x2e8a3f4c1631d09) (w 0xe5470e487f89be 0xb5c3068e4a9167 0x183454a8b2093c7 0x2a52306c2d704c2)))))) (q (q (q (q (q (w 0x59c1a64a2b8c4e 0x29fe31c8cb894a3 0x1efa557cda307fd 0x122c6364b218336) (w 0x30bc2f48e968917 0xb6c15d82b71aa2 0x6446024b6d8002 0x139c2cc4ba382f6)) (q (w 0x18dc4248ee90fce 0x2e8c33f87648b33 0x37c31b85430c1a 0xd1c1a681511b4a) (w 0x3e7a33fc00105b6 0x19fc7b08d490526 0x416d8da5068e 0x2abc680467f96da))) (q (q (w 0xd6c1dd84010ab2 0x1e8a557c0290016 0x23bc3d487b11822 0x30ac35e869500ee) (w 0x156468084b902ca 0x2d1455780ed07fe 0x37c000860b0bca 0x179631b815102fa)) (q (w 0x29bc31785571529 0x416d86370bca 0xffa2f2c2b10f7e 0xb6c3178a958ab2) (w 0x2a546804aaf8002 0x179411987a0968b 0x59c25a8aaf0c26 0xb6c1a68b450f7e)))) (q (q (q (w 0x1efc1e087cd0002 0x184c03b85988bcb 0x59c25a8aaf0f6e 0xcb45a285e510a2) (w 0x1efc1e0819702f6 0xb6c1a68151068e 0x1fc41ef432d8002 0x59431b881110a2)) (q (w 0x6ec1978db702c2 0x5441968a3d02ea 0x416d834d068e 0xcb615887bf0782) (w 0xf7e0008f9d155d 0x20443f180ff1555 0x27b41cd85388bcb 0x68a557c1670c27))) (q (q (w 0xa4196817707be 0xf7e0b385e4865b 0x21443f881cd1705 0xcbc0b287bf1022) (w 0xd1c51e834d02ea 0x5f43df83c105b6 0x1fc435e42b18562 0x23ec67f45e590a2)) (q (w 0x25e0148097009e 0xd1c66f82930561 0xf7a04bc2db012e 0x58406f83c102a2) (w 0xb6c1968097069a 0x281204bc7bf0002 0x34343bd42b191e2 0x2196c94903de))))) (q (q (q (q (w 0xb6c19643df966a 0x301a196c0c70002 0xcb41d046bd92aa 0x37f412383df0616) (w 0x25e3df80970002 0x1b944808deb0425 0xcb662181cd05ea 0x3a52106c1cd0419)) (q (w 0x1f0c10686bb11de 0xc2c1a68167065a 0x124a106c24702fa 0xcb600084b103c6) (w 0xaec3df820d1669 0x25c00082db056e 0x59c52c8932812f 0xf0404b87cc841b))) (q (q (w 0x2eac67e40978f7e 0xc2c3ee8c8518e2 0xd341a3815102ca 0x4123880b05b6) (w 0x1efc04b83c1105e 0x54423843a18cfe 0x37f406f817d069a 0xb6c79c83a1056e)) (q (w 0x19fc3df80970002 0xf0404b882f14a2 0x416d867f0f7e 0x294c4528b9c812f) (w 0x37b466e8dfc8743 0x25a1efc2611cb6 0x28c2c64097925e 0x1fcc67e40a3812e)))) (q (q (q (w 0x20643dd87eb00ee 0x5940b381510ca2 0x28c4958e6f1256 0x17c458140a3812e) (w 0x31c4a48a6f04e2 0x3a8459a44718002 0xb6c6fe82bb08e2 0x28e04b80a30002)) (q (w 0xa141498e4b1479 0x5ea238c2db166a 0x2cd22c6ca3d19ce 0x1ef2238c47113f2) (w 0x19fe48785f199fa 0x68c596820d1419 0x174446683ff004a 0x28c23880011256))) (q (q (w 0x2932051c0970f7e 0x1f82106c1a31f42 0x23bc49082f70632 0x11c66e78b1d0d2a) (w 0x2372c5f10f85 0x59468d87e19256 0x25c051841b1a0e 0x176c73540a38f8e)) (q (w 0x243417b87f38eda 0x43c34a88ef1242 0x2982452c4df1172 0x14ca45bcaab116e) (w 0x322c26988f192a2 0x23340cd83f90b26 0x5ec16d85d1127a 0x449582d505b2))))))))) (q (q (q (q (q (q (q (q (w 0x2441ff42d585b6 0x161c537858502d6 0xa4c1958199056e 0xd1c7508e631ab2) (w 0x1f8416a8da5069a 0xb6616a834713f2 0xb640bb81751745 0x29bc515863c85b3)) (q (w 0xa4c2a189650a3a 0x7f420d817b1cc6 0xb642e881650b9e 0xb541a3834d1b4a) (w 0x25e04b80a30f8e 0x5ec15a81bb18f1 0xb6c19182ff0642 0x28e59a86390fc2))) (q (q (w 0x34c20fec0970fc2 0x64416ac17b0642 0xb6c5b881bf056a 0x106e04b855b05b3) (w 0x3e7463c81bb1d71 0x28343e341bb85b6 0x6ec66f862f0ab2 0x106c7a9816705b6)) (q (w 0x6ee04b81fd0ab6 0x37f40fec05f0575 0x156c0dd841b85b6 0x6ee04b8639012e) (w 0xb5228ec639012d 0x25c67b851d1b66 0x279400040978376 0x11fa04bc0970003)))) (q (q (q (w 0x22bc3e841bb8846 0xd6a16ac6a30dea 0x2044bb451d91e2 0x1616250852a8ab7) (w 0xb740fec1fd0569 0x11040794195832a 0x2f6c4984441888e 0x1f861188f32888f)) (q (w 0x57c3ed81530f55 0x4160828c8082a7 0x27020afc6551865 0x1c1f548cd800e) (w 0x23c632b8b4e87d7 0x3812495c6611bf1 0x19546f449318cbe 0x252632f8e06927b))) (q (q (w 0x17ca066c65b0199 0x19846a045f389ce 0x270632f8c3492a3 0x286a32ec65d188d) (w 0x32046b049f986ae 0x33e0678492940b 0x1b42506c15517a9 0x1422346d18cae)) (q (w 0x179e2f38f62888f 0x312a50dc6531679 0x19845144a2b8cb2 0x168e23b85a28cc3) (w 0x2822297c6630a5d 0x196471445f58bea 0x118633184609453 0x198e1998c81067d))))) (q (q (q (q (w 0x332245c02b0915 0x196460c40cd8c2e 0x247e32f891e949b 0x39c2067c0c7019d) (w 0x195c6994a538ca2 0x197e32f8c449607 0x1dca2fac37d0be9 0xf641e1477389be)) (q (w 0x2d160748cfa967b 0x2d3e61f8c55124d 0x14d25b6c3171851 0x1b1c1224b9d82ca) (w 0x2a4c426469f8d3e 0x16d42e746c78fd6 0x1d941a54a939372 0x2eb60c887be9757))) (q (q (w 0x1f3a5eacf530001 0x25c49787c91caa 0x304600084b10932 0xaec74b85e919bd) (w 0xb6c60880df056e 0xcbc59a4c118002 0x164431b8ccc9833 0xb6c31a83df0472)) (q (w 0x2f540b285330002 0x34dc33d42399822 0x5f4487889301be 0x2954448864f056e) (w 0x25c4978f9f0512 0xb6c31a856714de 0x5940a882390002 0xcb211ccc1117aa)))) (q (q (q (w 0x5940a88e4f0442 0x54404b80791b62 0xcb618c88b68443 0x8843d1867b81fe) (w 0x59c0b2823905b6 0x44978bd502a2 0x321c19642218f86 0x24bc16d87e7102a)) (q (w 0x2f540b281510002 0x1b946c986988473 0x2874207816502a2 0x88400082db0472) (w 0x88604b8bd500f2 0x8843d1867b0f51 0x544000892f05b6 0x8865ea816502ce))) (q (q (w 0x65c11cc50b0001 0x416d822103fa 0x142e59a8000865b 0x142c190863919c1) (w 0xb6c11081fd065a 0xcb64c282218002 0x30bc5328d0d043d 0x416d819b1b5a)) (q (w 0x343464b8b348a17 0x4196841b05b6 0x37f415d80c70016 0x146a063c00105b6) (w 0xbc205873b123a 0x2c2cc80ed0f9a 0x17a431b8955056e 0x5445d18ce1183e)))))) (q (q (q (q (q (w 0x2cd41a682390526 0x64404b892f00e2 0xb6c0638cdf0332 0x419682210a16) (w 0x17a62d38ae88b33 0xf7c0bd87651669 0x142c06381910002 0x33821efc599065a)) (q (w 0xb6c66f83df1eda 0xcb406380010a16 0xcb67068f94818f 0x253c06f8cf51abd) (w 0x416d8f9f02ee 0x43c49443df925e 0x18dc1f288451bb2 0x1e4196883b07be))) (q (q (w 0x1ecc408884f1ab6 0xf94110892f10a2 0x18dc1ef450b812e 0x19ee04b80790b33) (w 0xaec14486a519c1 0x12640798a6f056e 0x17a43ef888d183e 0xb6c33d87cf065a)) (q (w 0x31c00480050002 0x24bc28583e51d96 0x146a2f4c09700f2 0x78c4d2451b9c1a) (w 0x7044a480df0932 0x1c5448e88a90e76 0x78e000809707ca 0xadc4d285ed1aa1)))) (q (q (q (w 0x416d809707ca 0x2b722f6c0c7000a 0x252424c86350ace 0x1a6443189530e76) (w 0x146c2f680df029a 0x3b2c00082db0bd2 0x142c1e087bf07ca 0x17a604b8079125e)) (q (w 0xf944248a570061 0xc62f480970a16 0x215c41f8acf0c9d 0x1e42f480310b32) (w 0x142c04b83e51d96 0x159c6cc4031925e 0x3b2c0008adb111a 0x24bc285809707ca))) (q (q (w 0x203a018c0310f6e 0x78c31b8bc7075e 0x14196880d07be 0x2054497850b018e) (w 0x25c3d480791026 0x37c4c340318062 0xf046388ce10bca 0x25c1f287bf1f3a)) (q (w 0x31c0028221125e 0xc40fe8cdf02fa 0x5aa0f1c00105b6 0x2dc40c8817b1b2a) (w 0x3d4c06381e303b6 0xb6c01881fd0442 0x88405140318002 0xa4c50140a38002))))) (q (q (q (q (w 0x31c0448cdf0322 0xc400082db166a 0x85c0eb832e83c7 0xd340b081e31d42) (w 0x416d8089166a 0x78e0518031018e 0x37c0b082b10fc5 0x37f415d8f53048e)) (q (w 0x85e408800105b6 0x5dc0ba8f571831 0x1efc1e082170346 0x401880a303c6) (w 0x31c0028221125e 0x28e0a8834c8063 0xc600082db0062 0x106c7a98151042d))) (q (q (w 0x1fc42f740c78002 0xf0442880c703c7 0x24bc04b83e50f7e 0x3694000841b0442) (w 0x31e018800105b6 0x214404b83e503c5 0x31c0cd87bf0782 0x78e110892f0062)) (q (w 0x40c27985d91c05 0x3a546338c070c8e 0x23bc3ae890d12ba 0x21410941038632) (w 0x222c0e681030d76 0x20440f18ad10fc6 0x416d86170532 0x214404b819702fa)))) (q (q (q (w 0x31c0cd87bf0782 0x8e4110892f0062 0xc601880c7032e 0x36741018b810ba1) (w 0xb6c0188cf703fa 0xb6400040c78002 0x40c06387be8207 0x356468d858c818f)) (q (w 0xc415b80291702 0x40e00082db166a 0x91c40880850dc5 0xc2c10180970206) (w 0x5f41008001166a 0x243c6394103818e 0xc2c0a88e950dce 0x37f41238b35069a))) (q (q (w 0x204416d82bb01be 0x8040818001018e 0x329c0004103812e 0x57c3ef41978062) (w 0x218c39d800b1b56 0x1f341a68151029a 0xadc06f8d0d00e2 0x16e20f1c00105b6)) (q (w 0x78c23b84b906b2 0x12640b580890b9e 0x3564149858714de 0xd341a3832f1cc6) (w 0xb6c06381030f7e 0x78e0cb80310002 0x3d64195836702f5 0x25c1f28d0d03c6))))))) (q (q (q (q (q (q (w 0xb6c08187bf068e 0x29a0f1c1970002 0x34ec0b581e1008e 0x5ec195829314de) (w 0x87c10e894b0332 0xd341a3819703c6 0xb6c06381030f7e 0x32ec01840c78002)) (q (w 0x3ca081c00105b6 0x2408182b71732 0x2e946d283670132 0xc404b83e514a2) (w 0x416d8d0d018e 0x2cd40fa821d0207 0x243c37241978002 0x1efc1f28c711122))) (q (q (w 0x294404b832f032e 0x594082815105b6 0xa1401880c717aa 0x6fa04bc001166a) (w 0x25e04b800119ee 0x7820dfc5d10061 0xa4c10e81ef0012 0x2e0411c817b0206)) (q (w 0x31c01881bf0b12 0xadc15a8029166a 0xa600082db012e 0xa40ba81971479) (w 0xb6c0188097073e 0x8bc3d040018002 0x1dbc23a89388053 0x43e240319892)))) (q (q (q (w 0x31e7a087cc812f 0x682032c0650279 0x3b5c3df41039742 0x20b4087880a832f) (w 0x6fe0878e0e8343 0x5ea0f1c5590c69 0x3e5c0a541ef832a 0x6fc3e54201963a)) (q (w 0x886693814a842f 0x2114417888b139d 0x2ad441442399522 0xac64b087f6850b) (w 0x201441282c710bd 0xb6e16388f085b3 0x20ca196c23f10d5 0x137c4164367810a))) (q (q (w 0xf7e1b2847e8783 0x17242e2840b1e41 0x11d637b87528837 0x206a279c0e91005) (w 0xfd2285c8250816 0x11b4553458d80e2 0x1666205881488db 0x13ca2f2c5671d35)) (q (w 0x120423f8c7f197e 0x21d42038e148bd3 0xe4c09845ed8a56 0xdcc4c689b68263) (w 0x19ee54d8d1e8bdf 0x9ac4ad86290bed 0x2c42a18517173e 0x2c65cf826b088a))))) (q (q (q (q (w 0x11a44e288fb0891 0xafc31845179392 0x18a635186f513f6 0x2b4a34cc0010f81) (w 0x17242e3856d0ad6 0x4b60968cea8d4b 0x290a35dc3af07e1 0x323a371c3650a7e)) (q (w 0x373c7cb46e58b4e 0x14c629881488fc7 0x2f2a23ec90f08f9 0x303c3df47f1839a) (w 0x247649a87be901b 0x24a640f81590f61 0xb6249acf0d0ffd 0x24e6640833d1256))) (q (q (w 0x1f5a4a5c75f0b39 0x35724adcc13171e 0xebc0db830508fa 0x1b8c423447d810a) (w 0x2ef2371c84d1072 0x2df447d83ff009e 0x25865c5854c92bb 0x14aa4c2c0f501a1)) (q (w 0xcfc19e852d0262 0x218c34886ed0e76 0x13aa098c3110d2a 0xcf62968877093e) (w 0x331a275c5d51695 0xf442ce469185be 0x6ac2a743c98792 0x14dc45e4877836a)))) (q (q (q (w 0x1da42e4498782a2 0x1baa1ccc3970732 0x22845c186ed0536 0xa6e18981cd0f1e) (w 0x204a3b4c655143d 0x1284446498d8a7e 0x28760e688aa9407 0xfd22bdc7590af5)) (q (w 0x2543df4a558e26 0x29be2b48f2c94cb 0x2a465308e791795 0x2a6e41281590f6d) (w 0x14a2553c7350f89 0x42aa4ab589be 0x2b460b18a58959f 0x8bc569c0771859))) (q (q (w 0x214476a89fe95bb 0x26d64da82ba95d3 0x26d258ec31f0fc9 0x2aea59ac3fb0056) (w 0xddc5414abb8c72 0x16462c8837786aa 0x28b42e785b50785 0x38fc3df4b8b800a)) (q (w 0xb5c5c5817a977b 0x6f431d83770b26 0x6f431d85911576 0xe840fe45919576) (w 0x163a1d0c005032a 0x2afa1bbc3a106ee 0x1455d83771a32 0x1644686863b0b22)))))) (q (q (q (q (q (w 0x1ec475a87ba86ef 0x163e00088bc8743 0x1eec3da85691451 0x544742459182b2) (w 0xcec54d81530b22 0x1bd43b187790b1e 0x1e94351878f1632 0x2aec04b80011902)) (q (w 0x28620a9cbbd057e 0x25465840318062 0x8c4da458f82a6 0x31a43da4591966a) (w 0x24a64948159136b 0x1ec24dacad31369 0x320449489b515ba 0x25c0dc87bf0f92))) (q (q (w 0x163c50c876f0d46 0x18ec55d80011902 0x29b22c7c6390fa6 0x54e0a9858f048e) (w 0x35922c7c0770f6d 0x172a494c891111a 0x18ec0028a2d167a 0x2b8a0a9c15306ee)) (q (w 0x2f7c672852f082e 0x1f2c3ea87d109b6 0x1f34446869d079e 0x32043c78763012e) (w 0x3414567863b0002 0x17f420f43778f9e 0x339443c836307a2 0x1f4449682311456)))) (q (q (q (w 0x1f543e587c90fa6 0x1d8c18287250136 0xddc290878f0ef2 0x320431d87cf02a6) (w 0x21e604b83e50002 0x28ac67283d1083d 0x1f44251849d0462 0x1f3c43c87d50f92)) (q (w 0x1e3c3b1809b012e 0x14840008c8107ca 0x18e43df815306ee 0x14e41cd853686ef) (w 0xf460a88acf0737 0x1b746bc81631849 0x23c5168c5d074e 0x1f2431d87cb02a6))) (q (q (w 0xf3c26d8f10883f 0x24b4446869d06c6 0xf4420f8d050f9a 0x1f4c18287250e62) (w 0xf943e587c90f9e 0x23c04d80011902 0xddc2dd863b02a6 0x54c04789590c72)) (q (w 0xdde0a9808f1c7a 0x28f46ce8b8b1d2d 0x65431d8b3103fa 0x1fa44cf43d186ee) (w 0x21e60008acf083f 0xb5c0bd8b8b05a9 0x464083d1057e 0x1efc0ca863b012e))))) (q (q (q (q (w 0x6560a9837710f2 0x7f42be82bf05a9 0x21e40ca819f1772 0x54c04b80011902) (w 0x23c71e87bf06ee 0xf5c516408f82a6 0x65656e86a282a7 0xdde4088b5d10a1)) (q (w 0x1efc0008c8105a9 0xc4c17b42d5857e 0x21e66868cb087a3 0x21e24dacbdf0fa1) (w 0xb5671f809705aa 0x1f0a43cc57d1771 0x1bd404b82bf11e2 0x23c0008c810d46))) (q (q (w 0x28ae43c87d09453 0x29b65db86370a89 0x279c58b85f510d1 0x2a0a2fac19f000a) (w 0x160c1c084b906b2 0x21e453685f51772 0x1bb43ad89fe8973 0x4f4185833f1456)) (q (w 0xae413080db0372 0x2edc29e8c811aa2 0x17d40478f0b012e 0x5440a984b514da) (w 0x33bc0008a7302d2 0x38bc313800710f2 0x237c51683db074e 0x2ee41c0819f0972)))) (q (q (q (w 0x18c20dcc9590046 0x2edc0cf82b50bd6 0x3204031419f8372 0x254c5dc85670002) (w 0x67c15f88af0de6 0x2b3c71f87bf012e 0x18e43c87d110f2 0x18c29981531505)) (q (w 0x18e53683810372 0x15120cfcbcf1091 0x2672031cbb700c6 0x34920dcc8f110ca) (w 0x2e9455f4261800e 0x25c0318313136a 0x3ab43e18e3f0f7e 0x12c45f143818002))) (q (q (w 0x16421c0c3810973 0x5444f482bf09a6 0x32940008c810a72 0x12e40478381012e) (w 0x23c1c084f911be 0x324c29944d38972 0x23c031838109a6 0x8c3bd43818972)) (q (w 0x162410682bb0047 0x28a471f80630ba2 0x211a106c381159e 0x11c42e644b9979e) (w 0xae409b824712aa 0x18343158f0b01b6 0x2eec2a185cb0c72 0xf641ed8acf0f7e)))))))) (q (q (q (q (q (q (q (w 0x940b783a70772 0x108c4e28071012a 0x306c5168b430966 0x3bc4dd8c3707a6) (w 0x4003820d17c6 0x18e16a838100c6 0x8360008c810d45 0x18e1c08acf00c5)) (q (w 0x10d215cc0ef1375 0x44cf42d588ae 0x17402a80568703 0x15e04580530776) (w 0x229c39f85bf1605 0x8c44618b3280bb 0x1a7430d81f287b7 0x67468b447193d2))) (q (q (w 0x6f46aa44d398aa 0x117432245918abe 0x2a243818605110e 0x1e3c3c286ed0676) (w 0x1e3c3b185c50ae6 0xb3430e85b28b7f 0x3a1c70d45b38596 0x172e0e688bb1156)) (q (w 0x1a9c74385070a81 0x89c116866d02e6 0x172e0e68c670b96 0x8ec13a80b51c81) (w 0x229c4f48a611556 0xf4a11dc6570626 0x173661e8c3f172a 0x14e2065c0cb00f5)))) (q (q (q (w 0x12b412045eb8962 0xc0c15e424186ae 0x3274003802b1676 0xa3a015c54518b2) (w 0x8541ff45f593ba 0x248a30ecc3d06fa 0x195e1a689d515b2 0x3a4379c9270f91)) (q (w 0x4b4417475b80e2 0x18263ba8608825b 0x167c5778b8d0bb2 0x2cdc3af85a718c2) (w 0xc4c51186a30cfa 0x18265c686088eeb 0x23c4530813f0549 0x1b6437a82c10492))) (q (q (w 0x13d23bdc3130d46 0x1d4420b8ae7021e 0x182439b870304a2 0xc4c351867d171a) (w 0x21e63bd8b03079e 0x1dd42ec8f130b89 0x254c630859f15de 0x1a8c33e8b370ebe)) (q (w 0xf3c1898a2308c6 0x2a92461c5a71606 0xb141e788c3072a 0x254c3758a750b8a) (w 0x118c35186f5166e 0x169c58183131446 0x20dc3a087c88dd7 0x166c2eb83ef08fe))))) (q (q (q (q (w 0x11fe2ea87250e26 0x19c41f980110905 0x130405d83b70866 0x216c23f85e313fe) (w 0x1c0c1c883970ad6 0x1d7c44887250e26 0x1fd450c876f166e 0xc4c51184630b76)) (q (w 0x20640e885a71606 0x2c3a23fc71f0e1a 0x11fc1a78b0d0a7e 0x2c0c59b875f0b82) (w 0x1fd42d38609171a 0x8dc0b988190b76 0x21e456d434f847a 0x9443a88545069e))) (q (q (w 0x1bac3ba86090baa 0x16ec3fa86a30cfa 0x2c0c1898a2308c6 0x1fd43bd88190b4e) (w 0x39221a7c8190b76 0x11fe0a6814900ea 0xeda260c1630cf5 0x137c2768e15142a)) (q (w 0x72465545c18e1a 0x18261858ab28baf 0xc2c15f8a91054d 0x1a8c36c834b069a) (w 0x1a0633486808cf7 0x13e629b84f91d05 0x193c4a7875f1c61 0xa240fe82708dd7)))) (q (q (q (w 0x28f431881a3019e 0x2dc26640cf9df6 0x224439881091556 0x1dd602d83c284e3) (w 0x1dee1b284a10905 0x26ca3fac40b1ca1 0x38c6f1487982ea 0x9fc4f4442d885a)) (q (w 0x230e5c68a891446 0x1a72491c3951595 0x5cc7088701094a 0x197411a84190826) (w 0x8d63c786ed17d2 0x25660cc819b0199 0x26ce10f8d2b07fd 0x17424dacd0f0015))) (q (q (w 0x332c17349b39366 0xd2c4ea834d0f16 0xbbc51342e78002 0xccc6408aab13d2) (w 0x26ee087814e85df 0x2a4f3c5fb1131 0x2c4514c7bf1c7e 0x27b449f8817040a)) (q (w 0x105438087a1071a 0x18140d881e702e6 0x2b6c2e285a104fe 0x15a42d38899149a) (w 0x1e3c3b183c70932 0x1944327875f1126 0xeec1d384b10faa 0xeee4dc83d70f8e)))))) (q (q (q (q (q (w 0xf641dd85cf0fa1 0x1f0a1ddc7cf1372 0x1f2c0a883d79172 0xf7431b85370c72) (w 0x26e41fe85cf00e2 0x194435188a90f8e 0x10561dd84b10faa 0x205c3de81650699)) (q (w 0x91c15d87c3117e 0x24fc2fb817d0c72 0x1f541ae848b090e 0x1f2c15f87cf0962) (w 0x29342fc83f90c6e 0xeec20a87d11132 0x1a8c327867d1126 0x150c3e384990ca2))) (q (q (w 0xeee25887d50f9e 0x193c44987891485 0x12c43ea87c70cb2 0x9ec0f48a3e882b) (w 0x1d7c30f86470b3e 0x193c22b87790f0a 0x27bc5298aff0f1e 0x173c2d285fb0ca2)) (q (w 0x1f3c29f87d5078e 0x1a941028d4e8bef 0x70c0f5817d071a 0x158c2a78a430b3a) (w 0x1d8c449875f12c2 0x193c2ff85fd074e 0x15a444c84150f1e 0x14fc2fb87d10cb2)))) (q (q (q (w 0x11dc3e783bb0fa6 0xf1c25887d50932 0x1f1c7bc83bb9372 0x14f44ff44159372) (w 0x1d7c20a87d11782 0xe9c1be84b10c9e 0x27943e383bb11f6 0x1e43d043bb8962)) (q (w 0x1efc470881714a2 0x15741ae8c8d1d5e 0x1de4388861f0ace 0xebc3c7864f057e) (w 0x1f2c2fd89ef0ca2 0x18e431d87d30a8a 0xeec25887d50932 0x159c58f87d0882b))) (q (q (w 0x371c30f8a230c8e 0x1de425887d50932 0x32ba2fbc78f0f0a 0xc4c3de87c502ca) (w 0x1f0c4dc85f70632 0x12c43ea8651082a 0xd743888c748bef 0x1964207889b0c9e)) (q (w 0x13043d046a58b76 0x17cc35c87bd0f13 0x1f5432883bb039a 0x3baa35cc3130962) (w 0x5943d087bd00f2 0x2a2a45fc15113da 0x43c11d4a2b937e 0x1f1451587bd0f12))))) (q (q (q (q (w 0x1f0c29b8151117e 0x17dc3e583af082a 0x12c43ea86510776 0x1f4c18c8b228477) (w 0x13645f880cb0f7a 0x12c43ea84af0476 0x8ee2fb84150f86 0x193c352875f1355)) (q (w 0x1ef426087a10ca2 0x8ec3e885a71516 0x17dc3e583af0ca2 0x1f5425784150f86) (w 0x288a11dc3bb0962 0x27b43e244158bf6 0x338c31b8b8d00f6 0x9fc30287a10e06))) (q (q (w 0x226420784090ec6 0x169c56d878f12de 0xf944dc83c70932 0x1f542b486590776) (w 0x1f4411d87cf0962 0x1f4424c89e6895f 0x12bc3e984b10faa 0x1922257c23b0f9e)) (q (w 0xb3c51f831308ae 0x21dc2ef8251049a 0x1d3c3b8861f16da 0x1e6457f87790f0a) (w 0x19444f785fb0f1e 0x1f3c1e387d30a7e 0x2a4c51045f78faa 0x22fc3e286b90f7e)))) (q (q (q (w 0x1f2c03d853702a2 0x1f0c2fb83e50c6e 0x26e41dd823b095e 0x252a2fbc4990962) (w 0x193c2d2853f075e 0x18ec2e787d30f96 0x1f5432887cf0c72 0x17dc257823b0776)) (q (w 0x23cc29944af8962 0x23dc15f8b71095e 0x1f54328878f0ef2 0x18e457b45f79b06) (w 0x2fc427d850115fa 0x19242d2831f0f7a 0x194425784d90c8a 0x12bc3c787850a66))) (q (q (w 0x19446c185f70f8a 0x136429b45018faa 0x23c432481510bef 0x19443e288170626) (w 0x59429c46a58faa 0x192418c87bd0d73 0x1a9429984af09b2 0x1a8c3c786f50f0a)) (q (w 0x1f0c3ea8651095e 0x290444446518a02 0x22fe25786a58b9e 0x23ce5e485ef0015) (w 0x18dc03d8b7d117e 0x19442fd87d30a66 0x1a92328c7d5095e 0x2f8c5cf800b0bde))))))) (q (q (q (q (w 0x1f4a2f7c651095e 0xc4c3ea85ef1646 0x1f0c32880010f8a 0x174a2f7c4d90a02) (w 0x16943e9807b1bde 0x17bc53b8b031646 0xc4c3ea84af09b2 0x1f0c32880010f8a)) (q (w 0x140625785330a02 0x18dc03d45d39476 0x12bc2e98a771696 0x23cc5a545d38a02) (w 0x14cc5f884aa8bdf 0x12bc5be85ef0436 0x1dfa328c5010ba6 0x18e43c646a58a86))) (q (q (w 0x11cc1d886310d4a 0x12bc299865108d2 0x1b5463e46518a02 0x2dec3e081a502f6) (w 0xafc31487c50002 0x123c31880df06ba 0x1f3c23484730762 0x4140a8853316fa)) (q (w 0x12ac2578d1b0a72 0x1ef43288b490ace 0x2df42f7821b17e2 0x12bc28085d30a66) (w 0x12ae1be895c88e7 0x2bda280c8ff0195 0x123c23485010b2a 0x169452944698a66)))) (q (q (w 0x1f4c52587d50b9e 0x11a41bc89c90196 0x12bc239853309b2 0x11ce1238dac88d3) (w 0x1f42280ce0d18e9 0x13045a645d396ba 0xcfc11f87a1116e 0x1f1464084690fa2)) (q (w 0x8fc0ac88a6867f 0x2ffc19f87c08bdf 0x267c05280ff057e 0x17bc3d084c10f7a) (w 0x1f44189878f0dda 0x1f4c3e28c8108d2 0x33f8f86 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(7,145141507874825),(14,1121523315909451977),(15,13423141001),(16,13356040329),(17,13892771975),(19,118761685377159),(20,79169199677487),(21,73148535446330701119840422),(23,12987016787981905813536),(24,599232500292108834897782300722),(34,8707709978488175976587),(41,13892804747),(42,13892935819),(43,113813211979915),(46,38689795628728537701638176),(47,1121499123834839191),(49,136903090692231),(50,66497856833785376934101137),(54,9150620989088540393569),(55,995390085313699978),(61,1094496220117393614),(71,963884132261617799),(75,1499200),(78,34456636605016344623243279),(81,12953518113),(82,11806492703664504242205),(86,8892321548159524642955),(88,1094492920844050579),(98,105561236906039),(99,15033663521),(101,1094501717876883671),(102,1035928528602734689),(103,41377130308681979111114787106384576646),(108,604178819176509683061008597138),(110,40213568967689717743704510118698860691),(117,3173083187703512645638),(122,14362787991),(123,13577312604388663763017),(125,15090724712026558668814),(129,8892371075109162901638),(130,136905372737665),(136,27202970889757340920266758),(142,120409073868934),(144,891425033308082321392344514600),(145,68010231737543660301041803),(146,544751652661609759083127242892),(147,13355960679953819361322),(150,67707446533491137155129370),(152,5821368498217932088353968858832922),(153,75264561576132710787383496),(156,544755278406032920444406988938),(163,10552519497145680920598),(164,157232310468630),(165,157232310468622),(166,157232310435854),(167,157231907782670),(169,121509928083591),(175,1585320401054203933),(182,8265006115874457870472),(184,911232676960712175905661231149),(185,222104838832168),(192,31131758528153741401669642),(202,576496489585704977),(203,102815948193838),(207,72543592461732784200081440),(208,981897980947316763),(214,1441187618846277664),(219,3408064),(220,3357600187830268854294),(221,1540347076943732806),(223,1558295504352829499),(224,1288072926284922897),(226,17833685210873310782750726),(229,116562393989269),(236,9187568539678109270162),(241,9187518998981891260583),(242,136905372573869),(247,9187320822455069933703),(249,63778184716348),(251,6420237132911327920264),(253,8301886108617902653585),(254,1121499123901980838),(255,25994783138088232987738118),(256,10552519497145680920590),(262,3539127),(267,1558365323341193275),(269,9187514500331408580808),(272,70370891874318),(282,316949223642133870513597186065),(284,8855446081557708406826),(285,127008694280407),(288,9187573049875075080398),(300,34456378341592113434738703),(301,34456525915544701768908806),(303,968375087236817043),(304,8929061901823173116039),(306,1035927981598785704),(308,576510784042172430),(310,108861315211279),(312,576510785048805395),(318,14020102016151365050397),(322,1117015865776078881),(327,9187523502581048852648),(333,4722659249284708696111),(344,9150449853955188408377),(345,123709756735691),(348,968389382498607239),(359,2361439976303886696488),(360,4427475312559356477480),(362,12470512455318239862802),(364,9150666030035837517881),(365,11806461178467112640544),(369,127005874397230),(370,136352328261814),(371,1116998822205325468),(372,136351858475181),(375,2398342472750273396758),(382,576514084724924433),(386,3506368),(406,4722875425365692776465),(414,8276094666766743728559593160441885),(415,1089994819311763642),(417,9150666047630171045977),(423,9150422796068910014519),(425,216059672625224),(431,576523980329640015),(435,1080977167783157775),(440,599232500034115663481835536518),(443,72543814155945083973001248),(445,1121502422168338592),(448,12282200097),(449,1040455773166362759),(460,2596428230617843604473831256891406),(461,123708950970510),(463,16712081639),(464,916150590515426508145647042576),(466,981890282352754721),(468,27506161805062804009533446),(472,1121520016703504534),(477,123709622509646),(480,981897974974750798),(484,199018181959757),(488,1414166021082071066),(489,118211392684167),(491,1288131754116513806),(493,316949224232501746713751838752),(495,12618036865563303231567),(501,8486488680436113793171),(503,1504246261309063238),(504,1504246261309063182),(505,1504246261309030414),(506,1504245711217672206),(522,66528171925564),(525,911196412063851841326263574576),(527,1121520015159468065),(530,27506272503542194532073478),(534,856757880895007686586643202067),(544,1094495120135479430),(547,113812742455435),(549,65894353330339971014918343),(552,34759827421229969580310534),(557,123158187737121),(559,2434178864865358158090130040651828),(560,4464548965583463874592),(564,16175079639),(566,9187559539076595622088),(567,1771099123350495248398),(568,316949223642183424404223393824),(569,1040432681274695731),(570,2957639),(572,9150593984536695742522),(573,127005942538286),(574,7083959599704616329242),(575,14352854951277199802385),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(581,126458401448087),(584,972895727079022663),(596,4427619445341766123592),(597,127008090284239),(599,15101272279),(604,69521277867660214989611040),(605,9150598490337226383520),(606,9150675063618673508408),(608,123709487816849),(610,111829881506892948152139803),(611,1558296054712647754),(612,12765664863547799822362),(613,1558296054712582170),(614,1558295504352788506),(617,9150666051479267565703),(618,1040451924875927757),(624,8043483056850581823504),(629,1121528812863561843),(631,14315218390085811142728),(633,1035927976699158551),(635,8929264587446643253417),(636,136904298946720),(638,121510733349021),(639,13651113095329265180691),(640,576510785451843654),(642,981870486714064929),(643,4722830383870988599310),(644,12987016787981636993041),(645,8855365002463449587776),(646,856689267197407851383156326406),(647,614090803299830711702534963232),(648,12987052816778924777545),(649,53330676514872),(650,856757874586225719177231654945),(651,73148535495878545237467336),(652,118211594076249),(653,69521278372098009280929806),(654,1085491220020101324),(655,777492238729148972721857060906),(660,544988887400505424),(661,12987084341976316444704),(662,12987084341976316379168),(663,36574175444400737622622240),(664,3394610782210772647958),(677,1085493968396411014),(682,15033958433),(685,1918673076490464280591),(688,616564265785070719723181228206),(689,70375321452586),(696,13208413748962376736809),(701,15053083657681976754216),(706,106390195037559124419862560),(709,9187491979034602627275),(710,1504280895925338182),(711,1080943082922696719),(712,9150666051479267647654),(714,1085494518890602715),(715,85766269542459),(716,8855274878243026100282),(721,103371201177185291808202822),(729,63145794026134200302842725932959539257),(735,2596448044913060119434278767820840),(736,1010265461993545357818950057994),(737,9150666050926625685601),(741,60153692413914854665511572129662230546),(742,69823804979453883109982376),(745,1080899648656629792),(747,36574323040877372347080744),(754,1612416770911297606),(755,14020606473185700462652),(756,103371644007166285533864018),(757,136904298913952),(758,123323420685034151867965472),(759,62126769528849),(760,1288115259294613518),(761,409871000759779357),(762,616564264862611905651410272407),(763,15100805213),(771,8929061902373466005673),(772,106113609998393),(774,9187573047676252905653),(777,8301967184405774606478),(778,131945757810735),(780,123709823656093),(782,8523413693780991533227),(790,136902151209141),(793,1121523865060548665),(806,539804123670973337397513945110),(807,3473536),(811,128106058178720),(814,11806461178465904492561),(815,508960090113040416),(816,96722588789153246367678496),(817,1441187618913386528),(818,213856219643910),(819,75264192533088968766881824),(820,216055242899462),(821,218254266155014),(822,213308745809960),(823,34456636623030742931537938),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,968374536944009367),(829,477893216919573596765434363926),(830,3547451),(831,1932130006008594446),(832,145686498721798),(833,3350797),(835,3514641),(836,3547409),(837,75264561576132710451806408),(838,19646963250823611354791942),(840,1121502422638174368),(841,12618554794363857715222),(844,1581110),(845,213310893555784),(846,576514084792107040),(847,33852284366665173325643792),(848,216057524879400),(849,3539072),(851,3187043),(852,986407080079843475),(853,3186983),(856,3350823),(857,3186987),(858,17531121683048928624328710),(859,3350827),(860,123709555220637),(861,1504252308690165774),(862,14020534422193027555388),(864,3547439),(866,33851841631294956146851856),(867,12766263911571834994767),(868,3186995),(871,3350835),(872,34759015656393339046199318),(873,100063678832697),(876,3547447),(878,1117016417008943264),(880,3383611),(881,7261716725888061932480330596040783),(882,202317723664464),(884,1711434386572542012),(885,7637528566644504526870),(888,3088705),(889,127007485706326),(890,3547457),(891,3187015),(892,3099395317538511470598),(893,218258695880776),(894,3285329),(895,220457719136328),(896,222656742391880),(897,224306009833544),(898,3318087),(899,25995004526041467670028294),(900,3318109),(903,1085490668451897377),(904,3481935),(905,3514703),(908,1288077325875019802),(909,3187027),(912,27808651550416138681237526),(913,3449175),(914,3514711),(915,1049465169229766826),(916,1657386792259280973),(917,3383643),(918,27506272499037494252404765),(919,11843593371689775751200),(920,3514715),(921,114857140314786373384503353),(922,9664208929),(924,7896138818633998917771),(926,9187559539076259971189),(927,576514084792041504),(928,74962330121229603585056975),(930,4722803380417313587217),(933,199019188535338),(934,9187564043226314096814),(935,3449191),(936,11585073225236054728730),(941,1040445317067235343),(942,3416427),(943,3481963),(944,53332421574688),(946,103915594293390),(947,968376736571383955),(948,63778922963036),(950,1558296054712647739),(951,3416435),(952,3449203),(953,8522904722144127213628),(954,8043699262072315584653),(955,576509136654090295),(957,103367622153040725921095702),(958,123709756547229),(960,53332421509152),(961,1824024375511933004),(963,1121528812594954408),(964,123709487816720),(965,9150454357554816614556),(967,3383424),(969,1080977166776893528),(970,16174751913),(971,11677589519),(972,3440768),(973,38688983926947801589170246),(974,38689869442725882091987023),(975,103915929821352),(978,1080969473349263407),(988,1585329197751664657),(1008,8855274860648692310059),(1009,119859250954267),(1012,136904298438801),(1014,819750799357165583),(1015,1360149213027319825),(1016,576493741612064794),(1017,7708172338655016640902271632629811),(1018,508960089508675613),(1022,9150593984536427307062),(1030,127005002899502),(1035,136352328237113),(1043,864793938631483456),(1050,916148777569752264777151397938),(1056,136904298733725),(1061,6937153602761000305435512970862614),(1065,1666398390298927154),(1068,93468018196519),(1070,15033565217),(1072,111612175433867),(1073,3383583),(1074,2629919),(1075,9150621011627119288416),(1076,8929206034605582499975),(1077,576496490458251296),(1078,113813010899089),(1079,3449209),(1080,1008908577555570715),(1081,3383599),(1082,12987084341976047943712),(1083,1612345298024603689),(1084,128105588318377),(1085,1035947773545725979),(1086,4722830403664882565199),(1087,4722803382067118170144),(1088,10469515297),(1089,3088695),(1090,1117025214175731912),(1091,576527280542253112),(1092,1117025214175740104),(1093,131956428611680),(1094,576514084523606048),(1095,9529835563),(1096,3506304),(1097,3481959),(1098,576523981134807078),(1099,8855473062466562695215),(1100,544999334170386520),(1101,9150666051479267770566),(1102,113812742267015),(1103,111610229284998),(1104,576493741612089391),(1105,113811198689419),(1106,34760196392131443825049614),(1107,35738087718944),(1108,3547423),(1109,11142297321521979711530),(1110,1441187618913452064),(1111,11806425149669892284448),(1112,1008919579114192929),(1113,36271648864106050285371436),(1114,13892698183),(1115,55617339787097661344317466),(1116,1288079525166710798),(1117,1360119526280519694),(1118,123158188392481),(1120,100617059385513),(1121,123617387931021198068351008),(1122,1020099166546597742856454406176),(1123,8043712770668483002454),(1124,1089990971020664967),(1125,11437526296992653131814),(1126,8486470650642897944723),(1127,8855419053355559501905),(1128,136355885252793),(1129,1711434386102509621),(1130,13577348635934796931113),(1131,100617059377291),(1132,104580127140965141401460814),(1133,2629947),(1134,1121502422168215697),(1135,136904298930380),(1136,1044962122311065775),(1137,842269349062525062),(1138,132503634829478),(1139,3514721),(1140,102814874558598),(1141,869298094323687584),(1142,1630365194092503119),(1143,3416379),(1144,1441187618846343200),(1146,1040432681274490926),(1148,3099395317540793450536),(1149,127008023109834),(1150,1008926176184057889),(1152,3481903),(1153,1292580927314640918),(1154,2547999),(1155,927847086018904097),(1156,4722830383871055749134),(1157,1040432131183337622),(1158,3416445),(1159,3514655),(1160,1794162),(1161,9150593972441799458873),(1162,1008926173768187931),(1163,120400483115059),(1164,15435980899),(1165,842273747645841542),(1166,1044962120432017454),(1167,34155733468823776454246414),(1168,3416411),(1169,33853797224876791600390188),(1170,4427506839406015512616),(1171,127008023109774),(1172,4908897787115657044928363512463382),(1173,11806425149670160719904),(1174,12618090910408166268998),(1175,1966209),(1176,12987016787981905428497),(1177,8301989710103177642144),(1178,981886985562406939),(1179,8486326530506415587471),(1180,6490985163970653630572395663581216),(1181,35737349390365),(1182,1585320401255989280),(1183,13208413754460270542886),(1184,106394327491054646451732512),(1185,102816082436235),(1186,113812004266123),(1187,972895731307700371),(1188,12987016787981637378080),(1190,1035930179346415643),(1191,70370891841550),(1192,11806425149669288181789),(1193,3481969),(1194,123159933321309),(1195,14315218372491477352488),(1196,824254950284402785),(1197,86444911419900391755874318),(1199,4722659247634904252433),(1200,7261360160768925175141195976376392),(1201,1117025214175748264),(1202,1117025214175477928),(1203,96718788444595699669467183),(1204,8486484158686758821927),(1205,123709555220625),(1206,851282596570955932),(1207,576527279736946744),(1208,38385170492571267276562905856058064922),(1209,17833685210871661313736710),(1210,1918659564040838266886),(1211,1918673076490464280582),(1212,12953550881),(1213,1360119526213337102),(1214,199025228611682),(1215,1666398390298755122),(1216,136343804387383),(1217,1630427864644411439),(1218,64685279801646617910739091),(1219,120959165136929),(1220,1116994973847191595),(1221,1089975025887764626),(1222,1035930176594927674),(1223,2454453841690544221455374980022290),(1224,1116978477548445757),(1225,13208332681418425950255),(1226,36574249208843640758485018),(1227,1711431637323751453),(1228,7464540824947335925644485429248047),(1229,74962256293718160435437736),(1230,1288079525166710806),(1231,12886179873),(1232,1837535176273002568),(1233,1121520015696437393),(1234,8486470663288824971398),(1235,1013428127551529110),(1236,1657386790648553519),(1238,100953275899579284265820174),(1239,864776894657568827),(1240,118211594215559),(1241,1085481321865011342),(1242,69823546725036849028481158),(1243,118211393175753),(1245,1288079525166628878),(1246,127005875363897),(1247,1974381),(1248,15200626076826045120544),(1249,864793387331870763),(1250,121510196502728),(1251,1121529363693240532),(1252,123709890977992),(1253,1035933475129811008),(1254,9187577558973267247304),(1255,576520132038877226),(1256,8302007720652859252880),(1257,8486326530506415587462),(1258,12953493664),(1259,8929174493463661822102),(1260,7261870236196289693586831184281622),(1261,126447528566823),(1262,119310837670039),(1263,1094495120471548054),(1264,8929264586899236511901),(1265,9187573055923462529205),(1266,2031745),(1268,576496490458316832),(1269,16175046861),(1270,123709823656081),(1271,66528171720760),(1272,576511335945879578),(1273,576511335945879631),(1274,53332421525578),(1275,2066283061724913516558),(1276,75264598469620858474914005),(1277,1441187618644819997),(1278,15906611372),(1279,199019188731978),(1280,1558298803491651610),(1281,4722911471756710117408),(1282,74961887183172657987985472),(1283,10470162465),(1284,1040449725517127830),(1285,123709555384477),(1286,38688024570136484072529934),(1287,3209985700644520198170),(1288,136902151184556),(1289,1085494518957400233),(1290,12987052816778052313120),(1291,1396163716999209010),(1292,3408000),(1293,7785554012),(1294,11142297323721472737327),(1295,70376529690716),(1296,9150670554526454767788),(1297,7785553980),(1298,576493191252230170),(1299,576491542320398358),(1300,932345737978658862),(1302,13893189767),(1303,102266997956777),(1304,12953321529),(1305,8486475169637500305608),(1306,8929237561452778873033),(1307,1035945575932575944),(1308,75264635363109005894017224),(1309,136904298954967),(1310,8486331036855090659496),(1311,36573880323514957748928556),(1312,130307229155533),(1313,13208413754460270772294),(1314,594280738806801738289658585130),(1315,8560329705974331457736),(1316,1040455772629491847),(1318,544997684231733304),(1319,8486322008206566809616),(1320,123708011643025),(1321,66528171884636),(1322,1932087675817869326),(1323,1080983769819512859),(1324,15101239456),(1325,891425031574052344718489616454),(1326,534855082268526168386226962446),(1327,1121523314097250473),(1328,576493741612089370),(1329,1504252308622983182),(1330,113809051148334),(1331,1040450275608510671),(1332,120408201593003),(1333,113813010899083),(1335,108203325485551235314933807),(1336,599232500292500697545736077446),(1337,1013423729370775712),(1339,69521536658088626178605256),(1340,1117012562409168989),(1341,1035948325181448397),(1342,10551947485560401297437),(1343,927844335696650318),(1344,1040451375120113868),(1345,119860660633798),(1346,224855966539786),(1347,15090724729618744590346),(1348,224854490456104),(1350,8855473083357954695207),(1351,106114483224733),(1354,1049465720663236750),(1355,4206317070394803175430),(1356,123709823361169),(1358,113811131826347),(1359,544971292731113504),(1360,279801955150999487070983520271),(1361,186368428949510),(1363,12886081569),(1364,569508639874179046496250413171),(1365,70370891874326),(1366,1842002485707882502),(1367,1013423728565035150),(1368,576504186167099414),(1369,106115489857593),(1370,544988887333396560),(1371,1117025762320228430),(1372,126035239583788745976668242),(1374,8486466158039527440518),(1375,8892366591303429513416),(1376,7932924208295196278922),(1377,114852675747837181495312435),(1378,12953550905),(1379,1504253408134668358),(1380,33853797224878442478633000),(1381,33853797224871843798065196),(1382,13892116495),(1384,123709353599121),(1386,1666430276203339874),(1387,4021768552223655493672),(1388,106115422855328),(1389,7584153680),(1390,15975456864322057404433),(1391,30830486416546749686562822),(1392,75264524642109967228846280),(1394,190221619183645),(1396,109416642148230388211515466),(1397,846849518089030855946956030024),(1398,7627077366491404415415201427030088),(1399,35738087735338),(1400,136354476007629),(1401,1711438234930520156),(1402,12765561280206010277917),(1403,8929206035155875692742),(1404,1085494518957662409),(1405,1666456668710273139),(1407,576524531696156754),(1408,130305953980587),(1409,59379802447931),(1410,1378133375638200343),(1411,116008611299462),(1412,9150593985088197378198),(1413,118761685434439),(1414,199018182058061),(1416,1711434386572714076),(1417,30829305680793252013359110),(1418,127008761258150),(1419,1040450275608019079),(1420,576496490189815840),(1421,11806461204855794393129),(1422,1035913683047817277),(1424,127005875298350),(1425,66528171753532),(1426,940931148387079202435282509884),(1427,1657386792259428429),(1428,9187568539678377894089),(1429,8929264583050610270409),(1430,16175128777),(1431,118761684885527),(1433,544988887132012576),(1435,3473521),(1436,8560329705972183711912),(1437,8929061901822569136274),(1439,1540294300318351379),(1440,136905372631213),(1441,136903762043084),(1442,12618036865013211848759),(1443,8560329705974532849870),(1444,1121529363693281496),(1447,8523413693780991590574),(1448,8117409665079062012051),(1449,162179173138438),(1450,59485386977857125768675234441385836614),(1451,14462706747891402465286),(1452,7584104490),(1453,17531343052985563827470346),(1454,508942495980576800),(1455,4722632225487585665066),(1456,842273746773524627),(1457,1612416766616059942),(1458,53332488683552),(1459,7858853456289592868936),(1460,10403111055),(1461,842273747646120104),(1462,1711438234930077741),(1463,123159866687693),(1464,106115422945453),(1465,100065692762251),(1466,1044962122311327951),(1467,1035947225669820618),(1468,1612351895497400390),(1471,113809252556943),(1472,9187564044322335940742),(1473,576487143736950822),(1474,8929206035155875651785),(1475,96218677125259),(1476,1288149344155074582),(1478,1842034374364004401),(1479,1288077325875019790),(1480,6368958884011645846577117779017768),(1481,13892698187),(1483,14020606479782770327612),(1484,9187514500331140137160),(1485,7707632598309672750977353947643976),(1486,1013430876934512797),(1487,1094493471136735379),(1488,16175128745),(1489,837770148085883052),(1490,16712081609),(1491,136905372631244),(1492,4722803382066446860314),(1493,869290946961080462),(1494,100616656707630),(1495,17531416866987303042629638),(1496,1974377),(1497,13208954238095219023970),(1498,544759813907237043329574289551),(1499,1040455772629557383),(1501,1089990971155439762),(1502,113811735502894),(1503,1040449725315375251),(1504,9150666051479267909830),(1505,1842022280406908934),(1506,12618090910408166268950),(1507,12322934001327489499150),(1509,576493741612023834),(1510,168780672630856),(1511,409863304178425888),(1512,4464621008333423632416),(1513,1121528813870399686),(1515,106115557187752),(1516,576510782230208526),(1517,113812742217867),(1518,4464639049123836264488),(1519,508942496047685664),(1520,1035933474257379361),(1521,972895730905047175),(1522,103916399558813),(1523,224854087524358),(1524,1441218405574549536),(1525,14020966698481915174944),(1526,1747432393037717551),(1527,222657211752454),(1528,123709890822301),(1529,123709555277981),(1530,1819489987075645487),(1531,1666398390298886226),(1532,96218408689799),(1533,104580127104928642834628634),(1534,106115557032093),(1535,4722884429816101527578),(1536,113811198722191),(1537,109413756493959),(1538,102266326843558),(1539,208914793332796),(1540,28723388481),(1541,113811198886033),(1542,1049465169229701254),(1545,1288079523354746894),(1546,1040448076048335047),(1547,96218677100583),(1549,118211392708743),(1551,106115221528733),(1552,35365323317178014145806376),(1553,972895730300936330),(1554,10469728283),(1555,130304208887976),(1557,86446239720610822038487062),(1558,130870942632526845019684878),(1560,8523413684433464967302),(1564,106393515834324201404899360),(1565,62266542601580736218923030),(1566,1040455773166624934),(1567,69823804979453883109982342),(1568,86446239810705904330080278),(1572,576524531696025650),(1574,11437499272096421175334),(1575,977399330801049742),(1576,128107534688406),(1577,599232499111764944048062873743),(1578,127008760782983),(1579,576510784042172438),(1580,133056410730662),(1581,8486511180284925698087),(1583,132505044328590),(1585,1504246261309030447),(1586,1049465171377447046),(1587,1630365194092240943),(1588,13651108585133172252722),(1589,1121517817747382456),(1592,113259361722383),(1593,1288072927291637782),(1595,111225898279992691517685777),(1597,8043645160598039691296),(1599,1540279456911474743),(1600,1572993),(1601,576509136654090262),(1602,927843788289327131),(1604,126449676312647),(1605,132505782575302),(1606,4722776353871411855374),(1607,1657386792527921232),(1608,968382784086392978),(1610,927847080649941007),(1612,9187514500331408662735),(1613,56826413423925238221193362),(1614,8523413693231168536710),(1615,101716571013289),(1616,127008760193063),(1617,1080977166776803345),(1618,12482781245),(1620,1035929631335964806),(1622,190221619183627),(1625,23575750664013640577925126),(1626,111834788989416825252872242),(1627,119857237205085),(1630,1089950282781990928),(1632,56826413423925238221193367),(1633,1035927977571672118),(1634,1532018),(1636,842269348727054478),(1637,851283146326794409),(1638,121510666248348),(1639,1013429776415981724),(1640,136902151053472),(1641,123705796304985),(1642,106390194929469433955590176),(1643,127008761045127),(1644,127558852501670),(1645,9529835559),(1647,9187577558973266985127),(1648,75264561576132708304060583),(1649,13577348635934797389872),(1652,576510785451843598),(1653,1558296054712623130),(1654,599232500292505204447992463560),(1655,131957033476281),(1656,1630362445313171503),(1657,1121523315976298665),(1660,69521389070624137571532934),(1662,1288061931168702478),(1663,14362534027),(1665,9187568546825404866761),(1666,136354475982937),(1668,28110587807869520008265734),(1669,11142090152090762821673),(1670,101167351849095),(1671,8523382168583599734931),(1672,11745411211),(1673,6125540257300004097690147737665578),(1675,74962256293718159898493070),(1676,981898531710288010),(1677,16712081577),(1678,8855364996965891448886),(1679,123709488201888),(1680,927841582420713487),(1681,8782736489774992637541603795533838),(1684,1612351895497400358),(1685,128106460790951),(1686,70370489188366),(1687,130304611573926),(1690,1950106471165780006),(1692,11745214503),(1693,119308287025286),(1694,123313975794438577060413468),(1695,576493191252271130),(1697,932356187030143111),(1698,229255758446652),(1699,1292580925569687590),(1701,199019188731946),(1702,569518312424582741825109966982),(1703,11409866798),(1705,932341341542989970),(1706,9150666051479267508390),(1707,15101239507),(1711,1121523862846480534),(1713,6899911046515867697290),(1715,1040455772025577647),(1716,1099002567986659442),(1717,113810661818503),(1718,1630356947285434410),(1719,4722884447410435317786),(1720,12953518141),(1721,522467590057500701),(1722,6936818040514165268627),(1723,15827824379233628250182),(1724,12765664862997775466522),(1725,117661100073106),(1726,981886983817895994),(1727,1914093070531223622),(1728,11408883751),(1730,1090003059340124272),(1731,8855274888140710928435),(1732,18438258805648117498970122),(1733,1116992770998689846),(1734,93469629595694),(1735,1932094823784374298),(1736,1094495120471548039),(1739,1044962122311065646),(1741,1288055334098911249),(1742,6899911046515666509959),(1743,279803768429039432424491483185),(1746,127005942538415),(1748,6936818046012461760659),(1751,747785303826006048140717056014),(1752,576504185160417297),(1754,103367400792108542871592982),(1756,1121529363625943209),(1757,11437499272096421175318),(1758,103915594293263),(1759,1445703312900284454),(1760,121510733406406),(1761,11437526309087952166950),(1762,9150512907648506642489),(1764,1932092074401251350),(1765,8486430115490425069607),(1766,828762948898177171),(1767,119857236893723),(1768,4722875425365424463904),(1769,12214525975),(1770,1288072927291588630),(1771,1035947768780972122),(1772,1008926177123631179),(1773,14362787863),(1774,837769589873303595),(1775,118761685925911),(1776,101716369670293),(1778,106115422724241),(1779,837765749502435463),(1781,9664061455),(1784,9150454358654328406184),(1785,1396163716999208998),(1786,6125438744705404038538038238920710),(1787,1040451924674601102),(1789,1819518574713471015),(1791,1008919572671488015),(1792,1089987120515678387),(1796,1657386791789404177),(1797,11409670190),(1800,222657614946376),(1801,297140974715081595626671513649),(1802,224306882388040),(1803,12765664862997775507482),(1804,6863017558368784269427),(1806,36271648864101102483046444),(1807,856720401243530424248489656346),(1808,10847144907794660253719),(1809,1842038771873669164),(1810,708169711669853796233432752182),(1811,91282754655808581957632014),(1813,12175256457150223441930),(1814,13893156879),(1817,233653469462570),(1818,12987016787981838319633),(1819,113811198918795),(1820,3579087224648625111046),(1821,896308694555410572),(1824,316930786121301579682527002642),(1825,120410415939723),(1826,120410415964299),(1827,12470512453119216607250),(1828,213858971246598),(1830,1837521980254511180),(1832,53331682918429),(1833,75264524637602519310827727),(1834,4722830402015615115286),(1835,11745214507),(1836,11745411087),(1838,213858702778378),(1839,96218408665131),(1840,106115490029747),(1841,12953493683),(1842,15053088153034193207368),(1843,508942495980453905),(1844,162181455118376),(1845,1711431636585504828),(1846,891425031574052344718489354278),(1847,16175079584),(1850,2176950012070290743302),(1851,1121520017106231513),(1853,960738189273935717818408632337),(1854,9187347838004714799261),(1855,1035927981263224878),(1856,4722884429266077171738),(1858,136904298463389),(1859,222654258888719),(1860,16175046873),(1861,1918673077040220094479),(1862,1842015682263474191),(1863,11142342363015744405542),(1864,2914878330061172637728),(1865,3173083196499941277706),(1867,75264561576132708304052391),(1868,1318502717786347765770225310580742),(1870,113812742193227),(1871,7261399777570449922909246547361830),(1873,160950038866115298091547713542),(1874,123709756252305),(1875,10551947481162623344672),(1876,2398310943704054120463),(1877,195614173428622344027323498511),(1878,136904298725409),(1879,1504245711217672239),(1880,3210102802481504583694),(1881,9150404801458388541468),(1883,136347495825517),(1885,113811198886023),(1886,11141234734),(1888,66497856824778177679360139),(1890,27203745788116975902408719),(1891,62128917176368),(1892,702640709861343247),(1895,1824007880018452495),(1898,1035951067315855456),(1900,136351656190009),(1901,29319735037954828017942534),(1906,981863890114289680),(1908,1080983767806246939),(1917,1121528813870317752),(1918,981902378725490711),(1921,12027736552154121953286),(1924,3579087224651779645480),(1931,2068966728099994729561739118305286),(1934,927827291252809756),(1936,131955220652110),(1941,1288079523153321998),(1942,13208386727914703872047),(1944,11585672273262237646895),(1945,1080966172666880043),(1947,927843781712404495),(1950,837755302261776400),(1952,10469777441),(1953,1117012566838542363),(1955,837748699420811279),(1957,13824811023),(1963,1121502421430018193),(1972,106115489833105),(1981,1085494518420791503),(1982,106114483200145),(1983,8117553796212875042955),(1991,1040450275608486038),(1994,100949475365900790123339790),(1999,616567288431679147526644490420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f144cf81590f11 0x1f2c06f8c568c53 0x32a328cd91162e 0x136433385831392) (w 0x1f0c3e285330626 0x32e257833f0c52 0x1f14640881713d1 0x66c688800a8ccf)) (q (w 0x1f141898667173e 0x1f0c19f86290ca2 0x32e06584af1902 0x31cc3e580df13bd) (w 0x11045c446a59d4e 0x1f1c7c78a6701be 0x6b437688630d4a 0x194406587bf0462))) (q (q (w 0x18a43e187c51902 0x12bc23487d1067e 0x1106640878e8197 0x8c422086ed0359) (w 0x1f4431487c30f8a 0x228c005465188d2 0x1e845cf8be30122 0x1f1418985ef0cce)) (q (w 0x1f4419f86290f86 0x19443df84af08d2 0xc4c39988f08ca3 0x1e14328853309b2) (w 0x1f1464084af0dda 0x2682328c6290f86 0x2fa42048a23171a 0x229c37287290626)))) (q (q (q (w 0x1f1451d87d50ad2 0x11a43e886290f86 0x1d8c37680cb0f9e 0x102622086510f8e) (w 0x4bc59284651c25 0x6b4478864901fe 0xe2c27d87bd194a 0x102426c8a7700f6)) (q (w 0x1bb434787850ca2 0x175431480cb0882 0x1f4425787c3067e 0x18e43e28c8108d2) (w 0x4be28b8a668197 0x11a43e88d45036d 0x14fc476433f89b2 0x1f1c0db875d0813))) (q (q (w 0x1f4c4f08b850f9e 0x13ec5f887cb0196 0x12bc19f831f0f7a 0x32e3e284690fa2) (w 0x32e06584af0a65 0x1f4c3e584e714a5 0x1ef42d386390c76 0x11a43e880cb173a)) (q (w 0x294c662431f895e 0x1f4418f84d90b4e 0x1f1a18fc7d508d2 0x4040998db1025e) (w 0xc7c25787cb199a 0x54423487d10ca6 0x59c3d081650f7a 0x350c3e3412f8196))))) (q (q (q (q (w 0x3c426781c1004e 0x314424780df0192 0x22a409789c9073a 0xc7c0008b490d46) (w 0x11a43e88653095e 0x32c0b387a102a2 0x9e25785390c72 0x4be03c89ad0381)) (q (w 0x9e25780270a65 0x944329831914c1 0x1e3c3c28c06863f 0x13643de86530632) (w 0x1f4425785331082 0x9c3e180cb08d2 0xcfe0388e568633 0x3fc000831f0f81))) (q (q (w 0x32c29c81650f7a 0x1f4425780270f86 0x108c57a431f88d2 0x37c4ef84930f96) (w 0x1f4c4488aab0e62 0x11a43e88659063e 0x14cc26c83190faa 0x5943de80ff02a2)) (q (w 0x1f0c06584af0a72 0x2e0a013c0270633 0x1a6a18fcbcb066e 0x2a2220c4db09ba) (w 0x944577406780ce 0x11a60ae87cc88cb 0x172a257c1cd16bd 0x1d7c1288249049e)))) (q (q (q (w 0x1a8c32784af0d82 0x2754517817a899f 0x12bc3df84dd869a 0x3df43e987c304a2) (w 0x54432a86370c76 0x1f1400087c10f9a 0x1f347a0885d08d2 0x3d5c7be8e7c8a2f)) (q (w 0x2f2c0d381c48b97 0xc2c072817b14c2 0x2a3c1a5867b13aa 0x43e087cd0caa) (w 0x1f2c08784690f8a 0x69e0a880c70a2e 0x5ec5e581c3193d 0xd344bc89d50616))) (q (q (w 0x145c3e5810f1efa 0x5443e68655018e 0x69c3df84690f8a 0x1e9c03c87fa834f) (w 0x1eec03c8836838b 0x18a634e87cc88d3 0x14aa31bc65b10e9 0x3d1a270c50909c2)) (q (w 0x3b24555894f01fe 0x92c4bb4639929e 0x4143e6464984a6 0x4164f28655125e) (w 0x1994328c7531cd9 0x195601387c88ca7 0x322a32cc35d1d39 0x19522c9c593073a)))))) (q (q (q (q (q (w 0x3a432a465b941e 0x199e04289ba8cab 0x1f2233dc4950f91 0x1a3e24c84b1178a) (w 0x3e5234ec42b0e59 0x195c2e846a580f2 0x414674884c8caf 0x273c2078eb68dab)) (q (w 0x1b56082884d0daa 0x34c09a806f16a1 0x281c0bc8113064e 0x1054412406f82a2) (w 0x27c43c28ac2826b 0x1ca6082878f14c2 0x88608280850441 0x54422d8a8f018d))) (q (q (w 0x3d042e5885c88b7 0x259a2e5c52102a2 0x4144484733820a 0x21242f7880e8eff) (w 0x10ac6b947898f62 0x10ac2fd8afe8f1b 0x43c1e84891820a 0x13942d88a1e87a3)) (q (w 0x42421645b1820a 0xefc27e8f7e885b 0x18462ea86109147 0xd022a2c5d50a89) (w 0x41419d4341820a 0x9be2ea826e8677 0x21d2227c5d5089d 0x4142954875820a)))) (q (q (q (w 0x188e08286228a57 0x187a312c1050c49 0x414310461f820a 0x10ee21d87d28c43) (w 0x112221fc43f0fa5 0x175422644498baa 0x111622287d2889b 0x19122e3c1050b8d)) (q (w 0x4143254645820a 0x171608285c48c97 0x14b2323c1050c8d 0x175431e452d820a) (w 0x182e30587d28c7b 0x1722135c26b0fa5 0x4144a745c9820a 0x23ce2ea89c6917f))) (q (q (w 0x289a3a2c1050e89 0x4143bb48f7820a 0x23fe2ea8af68eef 0x1e3a3cdc1050f35) (w 0x414443478f820a 0x24be0828aec910f 0x1e62351c1050d45 0x41450c4799820a)) (q (w 0x193e082864e9297 0x28924a7c10513e5 0x414555495d820a 0x26862ea8b2a92cf) (w 0x340a4d5c1051735 0x4143ce49ad8baa 0x26e62ea8b288f3b 0x22324ddc5d51675))))) (q (q (q (q (w 0x1754345488d820a 0x271e2ea8c528d17 0x22524efc5d51691 0x17546704895820a) (w 0x27960828afe93c3 0x32f24f3c10518ed 0x41439f49f38baa 0x283e2ea8d848e7f)) (q (w 0x287a50cc5d51b71 0x4145304a1f820a 0x289e0828c8c944b 0x21aa450c1051141) (w 0x175474b486b820a 0x5c608281709457 0x2422525c1051705 0x4145584909820a))) (q (q (w 0x299e0828ba894c3 0x2502536c1051795 0x4145ff4941820a 0x12f62ea84bc94eb) (w 0x1d0253bc5d51f3d 0x41461c47418baa 0x2a462ea8cb49517 0x9f24b7c10512dd)) (q (w 0x41461d427d820a 0x2a6e0828ab89527 0x28d2303c5d50c0d 0x4144af4a358baa) (w 0x27e64fc87d292bf 0xdc22e1c1050b85 0x41462b43718baa 0x23262ea88c8954b)))) (q (q (q (w 0x21a24ebc5d513ad 0x175453848698baa 0x1b6082806c94e3 0x25c227bc5d509ed) (w 0x1ec3e94971820a 0x141e082850680f7 0x27c24c5c5d51315 0x41432649f1820a)) (q (w 0x4ce2ea81328c9b 0x2ada522c1051489 0x41466a4aab8baa 0x2ade0828c2c9563) (w 0x2c6255cc1051add 0x4146914abb820a 0x2b3e0828dae9587 0x372569c5d519d9))) (q (q (w 0x41405240dd8baa 0x28360828a0c814b 0x3902571c1051d01 0x41473d4ae7820a) (w 0x2bde0828e5495db 0x2f621afc10506bd 0x4142b14afd820a 0x273e08289ce8ac7)) (q (w 0x161243ec10510f9 0x4146964585820a 0x2c3e0828c8295ff 0x1f4a43fc10510fd) (w 0x17540ec49e393c6 0x22de08288b683b3 0x2eea41ac5d51069 0x4146244b178baa))))))) (q (q (q (q (q (q (w 0x2c7e0828b6c9633 0x146a306c60d0fa5 0x41417e451b820a 0xcb6082832c85fb) (w 0x34fa4f4c10513d1 0x4145794b25820a 0x9a6082826895e7 0xcf22f6c1050bd9)) (q (w 0x2c43e9433d820a 0x106e082841a8163 0x4c21ccc1050731 0x4140ca4131820a) (w 0x1fc608287f0832b 0x3742096c1050259 0x41402e4b29820a 0xf6e08283da80bb))) (q (q (w 0xc2238c10508e1 0x982018c5d5020a 0x175406742618baa 0x2b760828adc819f) (w 0x38022dfc1050b7d 0x41414d4b2b8baa 0x90612087d28537 0x24a2015c5d50055)) (q (w 0x1baa3e9c1050baa 0x41413846eb820a 0x230e08288c284e3 0x280a11ac1050469) (w 0x4142804929820a 0xc7e082831e8a03 0x133a257c105095d 0x175462c44cf820a)))) (q (q (q (w 0x18a608286288bab 0x18e2270c10509c1 0xddc4104105820a 0x113e6ab844e8c73) (w 0x1dfa501c78f0f09 0x1882598c4e71b1e 0x1e3c3bc4b358bf6 0x2cf676c8aba9677)) (q (w 0xaa5a4c0511d81 0x14fc719402b8336 0x2d364188b4b8c9e 0x1d7c4e78dd70b3d) (w 0x12844264b518c9e 0x16945a84b5f908a 0x30342e84b6d8386 0x2dee00280011a22))) (q (q (w 0x2bbc18985d90c8d 0x14fc4c68b7b1046 0x193c3c2875f0b3e 0x7840ee85b70f1e) (w 0x70c2d28b6d0c76 0x16940e18b4d03f2 0x2db60cd821e8bb3 0x2df60fc81dd009a)) (q (w 0xae0cd8ac10055 0x35c25c1c0d30279 0x11944034b85857e 0x2cec31044659032) (w 0x1e3c3c286469677 0x2cec19982b10626 0x20a2232c4650bf6 0x25fc17a82bf1ae2))))) (q (q (q (q (w 0x191a59dc251189a 0x1fe45c2c621170a 0x1e1459d8d8b100e 0x1b6433e886f0ee2) (w 0x2cee35187990f1e 0x17ec43787851709 0x206440487990f1e 0x34440be84651676)) (q (w 0x108c1cf85d10ace 0x27f42db84d716fa 0x2c040e185a50c7a 0x7e40ee80510bb2) (w 0x202c4e7880e88cb 0x2cee71d8c709603 0x1f1452989910c95 0x26464aa878f0f0a))) (q (q (w 0x36630882e501b1 0x25bc41b86d50f75 0x2a2c6ec85330932 0x38ec59d8151102e) (w 0x239c31d80d90276 0x193c3af85a10efe 0x1b1c41b40d98f7e 0x3764299849912de)) (q (w 0x845a480a71516 0xd2c15f828d02a2 0x1d7c2d080d9068e 0x1dfc327873111ce) (w 0x157c2b38581184e 0x16943a681031862 0x142ec85450386 0x13402380510012)))) (q (q (q (w 0x76c18183010c76 0x16dc2dc835913fa 0x5a2010c1f908ca 0x40268047014e) (w 0x27f42998d3b0a6e 0x17642a280211426 0x3660fc80050b6e 0x431d85a51321)) (q (w 0x33c4ee8d5e8207 0x15f45e98ae105ae 0x36408140cf9426 0x845098c27019e) (w 0x7e42db85b906aa 0x1764002846503b6 0x156413640cf8a8a 0x1b042e880a70426))) (q (q (w 0xad43df817d0d46 0x33c09e828d0066 0xd540108a13184e 0x76c4fe85b90b6e) (w 0x13423283010606 0x70c0028051008e 0x862ec854503f2 0x2a2c0b485371bb1)) (q (w 0x14643124047814e 0x13610a87d5193a 0x1340538987008d 0x205c14b80c3017e) (w 0xc0c31d82e50066 0xc1c1808b8319ae 0x239c437875f0b42 0x16943bf87990c9e)))))) (q (q (q (q (q (w 0xd6430883550386 0x159c181802b073e 0x16046138cd70016 0x17642a281df0ba2) (w 0x27f42dc83e10b6e 0xae0fc802103c2 0x11e41b89cf1099 0xafc3cc886f166a)) (q (w 0x70c2d2802b068e 0x17442b3839f0c76 0x78418085b70bb2 0x1f6a010c1f90042) (w 0x1f72015c81b0be6 0x146273804d939e 0x1e4437a899f1159 0xac65280510c96))) (q (q (w 0x27f41468b491602 0x7745178c270516 0x331448881f903c2 0xae2d281c30042) (w 0x29e57a8f1d098d 0x1cac3c2827d0099 0x155c6b48423014e 0x2dec2e880511a22)) (q (w 0x70c2d28b010056 0xd6446889110b6e 0xa345a482830b72 0x309c14581e113fa) (w 0x33140fc81dd145e 0x8448887cb0042 0x235c6d289648057 0x16dc66281dd03c2)))) (q (q (q (w 0x37c33d404d83f2 0x189415387830932 0x159c0be8d2b0e8e 0x151c2e88d2f0a82) (w 0x1b643af859f1442 0x1e3c351864f0ef2 0x7740e185a50ffe 0x7e42dc83c70b6e)) (q (w 0xac0268cc51222 0x273c3e3402b8042 0xae01581c30b4a 0x147a028c9cf1b89) (w 0x309c1958b01139e 0x70c2d285d110f2 0xc2c0fc85b703ba 0x331448886a30cfa))) (q (q (w 0x169402883470042 0xac15f804d0386 0x8448887cb0042 0x24440e185a5008e) (w 0x150c306402b8042 0x694697404793c6 0x346c6138047073e 0x7742db80050056)) (q (w 0x84662891103c2 0x35fc327402183f2 0x1f92015c35d118e 0x22a44498b791826) (w 0x1bc026c6a30c9e 0x27f468d8c271706 0x244038835d07c2 0xac18083070016))))) (q (q (q (q (w 0xd54516838908ee 0x77c1fe85d10ace 0x1540f0863b198a 0x7e42dc83d907f2) (w 0xeec58440518042 0x4f406180bf0926 0x6f41a38987009a 0x11dc01580510b26)) (q (w 0xd544fe83e50712 0xd641fc835d07c2 0x28b4005809100e2 0xc04662863b060e) (w 0xff42e8856703c2 0x16e402a81df07b2 0x256a015c1f90042 0x5343ef80df1216))) (q (q (w 0x14cc400404d9826 0x37c24c84a11216 0x10ac242892d1d62 0x17ec273864480a3) (w 0x243439180510fbe 0x331402686950d2e 0x37c4858efc809b 0x1a5c391869280a3)) (q (w 0x1344638051029a 0x1f546138b8300de 0x151c30e839f1742 0xc0418185450056) (w 0x2c183863b198a 0x77c1ae80710122 0xfe41fe8a2d03c2 0x16e41ec83e100aa)))) (q (q (q (w 0x840fc85a513fa 0x13644a88128057 0xae0fc802b0b6d 0x1712028c5691a51) (w 0x1fda037c5c71166 0x367a053c8131e5a 0x3cb43fc40cf882e 0x40e28487a081b3)) (q (w 0x202a06cc0d91045 0x69640a88110cbe 0x53a0dec25111ed 0x1c8c3cc41dd8106) (w 0xf46bc41df978a 0x1994086814b03f3 0x2ccc5b2838d0882 0x243c0ef80e301ce))) (q (q (w 0x14e2136c77f0e62 0x140c68f427d82c6 0x1bb2172c1650c32 0x10ac58c432b8f1e) (w 0xeee03b89088713 0x3a7a0ebc1d71c6d 0x75413243d98452 0x1bc4456446582ea)) (q (w 0x14b2281c2c70c42 0x388415145198e76 0x9a43ff451f854a 0x128452645578fee) (w 0x16e615f88f08b6f 0x109e213846313c9 0x110437b842b15d5 0x17ce23384488bb3)))))))) (q (q (q (q (q (q (q (w 0x2152308c0df1585 0xb1c456461994f2 0xcae195833a8c3b 0x1f6c19dc4e71645) (w 0x4d44144645903e 0x19ee1d7884c826b 0x301a34bcca5135d 0x169c5a546c79406)) (q (w 0x1bc615f88b68dab 0x14ba3c8c17d1be5 0x9823eec2c70942 0x33c39f426181de) (w 0x21a607788688fbf 0xd2a1ddc2330775 0x281c0a64879864a 0x3245bf84009167))) (q (q (w 0x231e03888be916f 0x406f87c50e6a 0x1dc45f4735916e 0x1cd639a8400916f) (w 0x22f245bc8b70f41 0x37c00088b7004e 0x2f8c430800a916f 0x22dc3df80c90912)) (q (w 0x2f8c064889f0e6a 0x2c1a39ac7350912 0x2022244c48917c6 0x1cd2430c8151652) (w 0x3ca244c48917b6 0x1224011c0c90046 0x12266e4877e81e7 0x324079848d1af5)))) (q (q (q (w 0x2084494882881e7 0x1a5c65288088e6b 0x16740f586b48d2f 0x3cc0648b7283d7) (w 0x123444e800a81e7 0x8e06480f30046 0x35a2064c78f0e75 0x8143f740f38a86)) (q (w 0x31c457f489d951a 0x1e544b2489f8f7e 0x2ec55184368f2b 0xd9457b848908aa) (w 0x22fc4b380390106 0x21ac2318e12886f 0x118e51186c713d2 0x5e416b8d9d03f9))) (q (q (w 0x52c0958058916f 0x1dfc343890f013e 0x16ac2d487030d06 0x8cc1cc845d0b8e) (w 0x2cc340800e80b3 0x5340a580a1002e 0x1b0445486890422 0x142429680590ed6)) (q (w 0x27a007c0c90466 0x1fbc01b86bf0d0e 0x3c11981cf08de 0x2a3c26e400f80e2) (w 0x16625884aa806f 0x27e4548e590299 0x2a050c8b703dd 0x121c22540c984d6))))) (q (q (q (q (w 0x1fc086814a8257 0x8ce2a28cc483df 0xe6611f81591575 0x112e2a684910bc5) (w 0x189431185ff1595 0x2ae1d180aa88df 0x12021d1c10f0f95 0x17bc40844919a12)) (q (w 0x142641087b310a2 0x20022d4cc2512cd 0xcdc3ef45c78ec2 0xdf43bb87c8866f) (w 0x3b4687468186ba 0x217c16d88148d07 0x24e2343c825100a 0x2ca2344c78f0dda))) (q (q (w 0x2ada35fc8331b8a 0x39723efc6a3010a 0x52245bc221007e 0xe22468c14d1d9e) (w 0x2b7a49cc2770502 0x127c01c8109002a 0x77c45f89670912 0x62c4ec495b8856)) (q (w 0xe3c30f496581ca 0x1be22b7c56f0a9a 0x131c2668039158e 0x128c24e83a9144e) (w 0x1bc44f449878856 0x264645486a28de3 0x101c0f78e5d0881 0x1dfc4468b65121e)))) (q (q (q (w 0x11041c78500935f 0x126c1d445238a46 0x373470c49d9893e 0xa94482814893c7) (w 0x27f648587be920b 0x198c45681b11721 0x2232501c6f50cfa 0x12f2509cb0f07d2)) (q (w 0x62c33844bd85b2 0x3a450b82a91bf6 0x66c1fb821e9443 0x4c467e43f79ace) (w 0x25ec7548a4a8263 0x1cfa516c64f1202 0x6342018365158e 0x19c433986af1c9a))) (q (q (w 0x22fc08580831426 0x1dfc3898a6112ce 0x18744328b8e9427 0x35606a813890cb) (w 0x29ca09cc36715fd 0x1cc2104a4d86ba 0x1bec72e871703de 0x28fa547c4db0882)) (q (w 0x46ed4aa3863a 0x2bae0008e2495c3 0x1e2a57acde71809 0xbb4326478b8002) (w 0x12ac58b8a088c9b 0x1f6c4c88cfc9603 0xbc410749919012 0x1b040a58b078cc6)))))) (q (q (q (q (q (w 0xc14351890f0dea 0x2cce1ba84469613 0x2cee00081591011 0x440481950f7d) (w 0x66c6884b3b9676 0x391459d87a89693 0x234c1674b3b9692 0x17ec2e786210b4a)) (q (w 0xe7c2af88290ace 0x8bc112822b02fa 0x390c038820f12f6 0x73448880010532) (w 0x1de435186c10f7e 0x15145a4878f0f0a 0x1222112cb3b1222 0x5c3e488a30846))) (q (q (w 0x30f458a87a30036 0x2fd40be80ff0ce2 0xd403888bb12f6 0xff435186c11c8a) (w 0x22843f8824d04aa 0x411287ab0626 0x15145a487bf1c8a 0x18ec59d83bf1222)) (q (w 0x8ae2a583f8844b 0x2a9c0a680df138d 0x1c4049877f121e 0x391448880010012) (w 0x89631d8e43044a 0xb3e0008bdf1321 0x20543f38a0d0f6d 0x1efc3d282cf104a)))) (q (q (q (w 0x894038808b0126 0xb3e00086970702 0x390a2afc0ff14d9 0xefc53542cf859e) (w 0xefc4db88a291a7 0x264401183709323 0x271a1b8c911000a 0x241b88e4319fe)) (q (w 0xdd41fc43719222 0x1c40458e2687f3 0x275c0be83fd1323 0x1b041fc88a30046) (w 0x1efc48883bf0d46 0x89416788d306e2 0x29d43e042258c76 0x3a44818718859f))) (q (q (w 0xfe66ed896686e3 0x228e6888d2b0ba1 0x1e9a481c0e90911 0x271e40288011262) (w 0x2836721808b10b9 0x544535c4fb0a6d 0x22c5038a0d1677 0x2ccc4e44a0d9c86)) (q (w 0x119c2264b3391a6 0x24442238533090e 0x234c1df800909ae 0x2b3c57087a4888f) (w 0x243c36085d11166 0x37043bf86a3073a 0x1c446987bf0c76 0x8944e484fb0116))))) (q (q (q (q (w 0x113672184471666 0x272422683731b81 0xedc2d04447888e 0x81400b86730e1a) (w 0x22fc0a580b312f6 0x1d3c3bf890f014e 0x2b3c4a5875d0f32 0x293a053c6a30d82)) (q (w 0x11360458991113a 0x16942b383c7014d 0x26dc2e785d106b6 0x1a8c3608acf089a) (w 0x10e431d8545187e 0xd400284bf07ca 0x1c446987bf044a 0xefc4888a0d1c86))) (q (q (w 0xf1e06f814c814f 0x2b3c2268e890926 0x1dfc351890f0d82 0x29c31d84d711f6) (w 0x234c3df8225077e 0x29e5068e4300e2 0x1b04567822b0899 0x1efc1df80050d46)) (q (w 0x18ec721807111a6 0x3a115c225014e 0x20043d38805083a 0x1efc3bf890f171e) (w 0x294a007c08b00e2 0x201c54385a10b82 0x243c5c788011bba 0x252c3ae877f11ce)))) (q (q (q (w 0x3c3a685cf0b4a 0x18ec48885450456 0x1c446987bf006a 0x1f242238a0d1c86) (w 0x22fa007c225014e 0x218c28c40a781d2 0x3c0258e42844b 0x12e12982a8801f)) (q (w 0x34a2115c0e912cd 0x18d44f1856702fa 0xfa61f48482877f 0x2b2a223c071078d) (w 0x2aec203828103da 0x24a4443896f0a26 0x2541e9444d82ba 0xebc0f58d6c812b))) (q (q (w 0x34a4449864e83d7 0xe341e78d0888cf 0x188c2ed82a48a33 0x66c60542a5858e) (w 0xc74166866c8b83 0x1bb45f4886b1576 0x2cfc76245db8f1e 0xbda311cdb506ca)) (q (w 0x259a17bc2f5007e 0x275214eca25053a 0x17cc06847a582a2 0x22ce0ae8808913b) (w 0x273a469c4d91571 0x89445c49918b4e 0x149455c422589be 0x14960a18141178a))))))) (q (q (q (q (q (q (w 0x10ac21689d90f35 0x1c9448783650f3a 0x87a4dbc77f0e62 0x273e0008a511952) (w 0x1dfa4ecc17d1129 0x2012506c36514aa 0xe5c70e4a259b0e 0x198c1a0894904f6)) (q (w 0x187252ac6ed0e76 0xa8a46dc75111b6 0xd1c10c82bf02fa 0x1d4417d830b0386) (w 0xbee12886d70dce 0x1c0a36bcacb0c41 0x132c00884311786 0x2bf44b389f114ce))) (q (q (w 0x1b9e3bf87310202 0x100c1f883cb0e7d 0x2eba565c77f0e26 0x7bc45f8aa50106) (w 0x1432567c77f121e 0xfd2286c14b0106 0xfca570c08306d2 0x2022599ca63119e)) (q (w 0x14325a4c81f021e 0x2a3e4b3814b151e 0x541c786650881 0x42426183ef07e2) (w 0x137c52943f183de 0x1a6c2528b648987 0x397427789ae96e7 0x13be3bf890f03de)))) (q (q (q (w 0x100c203840b151d 0x26be3bf8731121e 0xc3418781a90d89 0x2a3e30e8a9f1196) (w 0x1f0a3c9c9550f25 0x14840d3c85d034e 0x137c4ca485d998a 0xc943e1810f04a2)) (q (w 0x1f5442e89790616 0x43e085170f96 0x145e2908f410b96 0x7ea2e5c0270f99) (w 0xd2c145832f02ea 0x172a0fdc4c114a2 0x9c2aa432f8a2e 0x2f84427432f865e))) (q (q (w 0x217645988108a2f 0x2c8a459c4990955 0xcd40de49798626 0x182c079499594ea) (w 0x123a5bcc43b01e7 0x8e4d383730046 0x187a1b9c0910f7d 0x2e1c3df448f8bf6)) (q (w 0x11c45f5845e934f 0x1e043b08e6b0e52 0x2434533831309be 0x117e3c786ed1296) (w 0x8c45bdcab70d45 0x1254627849696fb 0x149c0f6864a96ff 0x1c0464785c502e6))))) (q (q (q (q (w 0x149e3028b2717ba 0x105c294863f191d 0xb24161861f0a4e 0x25bc48687630ef2) (w 0x149e250894b0f1e 0x14a64b38b2f13e1 0xdbe34d86f706dd 0x1c4302cd390551)) (q (w 0x18fe35188bf0db2 0x2252325c10912cd 0x158a37bc013002a 0xaa2380c03f0082) (w 0x9441544b2781d2 0x2e0e0d88d0a965f 0x284a5c2c2510f85 0x36ec15481070356))) (q (q (w 0x7543df4a138e32 0x2e2618986f083ab 0x211a52fca5f0f7d 0xc3c6894437886e) (w 0x2e4618786629717 0xfa2269c4d30f7d 0x22343bf88bf0e4a 0x21341af883687d3)) (q (w 0x1c8c1528480972b 0x35da152c86f0cee 0x52a136cc0904da 0xf3c248486f8e02) (w 0x1c941c680150072 0x2c3c4b388bf16ca 0x77c3e988450efe 0x2d9428c888c8923)))) (q (q (q (w 0x259c45f8039002a 0x12063bf87250902 0x120a28cc3130cc1 0x2bdc392882f0902) (w 0xfa442747d38efe 0x32ca3e9c7d31062 0xe342ec4b9b802a 0x2d944468725125a)) (q (w 0x13645b2438d8efe 0x2e7e26c86288bb3 0x2832425c1df1095 0x114403f814b0082) (w 0x1c44563840707be 0x223407388a90e46 0x1a8c3cc864f16ca 0x21121efc36515ee))) (q (q (w 0x42c57f472390e2 0x634356866900fe 0x9446dd82a90592 0x1ea2438c6a30db2) (w 0xc3c5764ba98382 0x39c338866502e6 0x1bd4454865d029a 0x18dc083810b0e86)) (q (w 0x7143d3840d0e8a 0x40429841c58ff6 0x18de27b899a8a63 0x159c31288831899) (w 0x1d160748b2e8c4b 0x3932136c4a104d9 0xe344ad8a67150a 0x3a41ef87fa871b)))))) (q (q (q (q (q (w 0x211c279895a9107 0x266e15f839889e7 0x2232441c8830fa5 0xd7c3ff4a85882e) (w 0x4fc469853a95db 0x54449684890932 0x4fe215877f0e4a 0x9a229dc49903bd)) (q (w 0x1fdc49a838d03f2 0x7e63bf87311002 0x3a438c895b0e45 0x1f243bf890f03f2) (w 0x234e38c8e1e83f3 0x149a231c31308c5 0x71440345278ad2 0x1f243fc87f70ffa))) (q (q (w 0x12842408776838b 0x7140748b8f08d2 0x7163e4877f121e 0x2fa44038469171d) (w 0x1bd43bf890f038a 0x1cd20e2c7c90d46 0x71440d87ab081a 0x161441b41c58f92)) (q (w 0x39a428f4469805e 0x1cd66a38b8e8903 0x2fb2496c2231405 0x1f841084a0397d2) (w 0x199c40947e18426 0x161c5f84667908e 0x1cfc1f384ca965f 0xafc34b89e89773)))) (q (q (q (w 0x2f0e11087be9777 0x243c0a5807116d9 0x43c3e14bc58efe 0x23c25e5cbc51793) (w 0x2f2c40789bd937a 0x2f2e35186f5012e 0x20643fb8a1509dd 0x13be3bf88e71562)) (q (w 0x285436bc31d0dad 0x18742fd8be91576 0x43c49a82b11032 0x1dfc47387231692) (w 0x1e3c3bc86a30dea 0x52c26f8bb897a7 0x20025eac77f121e 0x204442a8bd985b6))) (q (q (w 0x151c5e98bd51042 0x1bd40db89210b76 0x4ba5e9cbcb0d46 0x3bf4206812f8932) (w 0x7b40de8a8f08de 0xb1c50a82510c3a 0x207c42687ff1d22 0x2f2c5e98845101e)) (q (w 0x1c4c48785bb0a8e 0x1b6437a877f11ce 0x80c3c787790d46 0x217421581be88df) (w 0xcbc3e488fd151f 0x11be0db892108de 0x1d842388a891cc9 0x285455b822909be))))) (q (q (q (q (w 0x1c8c5a488191562 0x239c48782211172 0x11bc3df80850efe 0x2a3c3e444718d46) (w 0x6dc4908471065e 0xc34281818e88e3 0x2fb435685770bfa 0x199433487590e06)) (q (w 0x140e11480170ce6 0x42c08388b992f6 0x2b2c1108c41160e 0x203c40f884d142a) (w 0x214238884511fa 0x1bd4360846f0f7e 0x1dfc351890f11ce 0x11be1f285bb0a8e))) (q (q (w 0x23c2238c4ef1021 0x263c4a744ef9226 0x24f440c85850a22 0x43c0848ab109be) (w 0x13bc41045118e46 0x259c5e28bd508e2 0x6dc490846f0a22 0x1a8c37a877f11ce)) (q (w 0x1efc288822089df 0x11bc3bf88e709de 0x28041f38ab488df 0xcac5ab82a689df) (w 0x208448986690626 0x2bfc0ee807f09de 0x1b6408787c101d2 0x6dc490842d0d46)))) (q (q (q (w 0xa143bf8725121e 0x29b20eec32f0f92 0x25c10c83130386 0x151c10181dd0336) (w 0x11f43df41dd821e 0x1f2442e810f03ba 0x7763e5846f065e 0x2db410cc6550f81)) (q (w 0x9a411087bf00e2 0x1f0c08781dd154a 0x66c33c89708657 0x201c189875088df) (w 0x86455244ef9052 0x1d4606f89708cf3 0xc38e8dd30869 0x6fc675827108ae))) (q (q (w 0x2cb45f841bf875e 0xcac0a8899f0a6e 0x11ca0eec7cb03ba 0x23bc0dc83d1057e) (w 0xc4c3a8899d0d2a 0x94432d432b821e 0x1c449344358f82 0x1a5645987c888e7)) (q (w 0x202c41b82db0ff5 0xac44f742db9036 0x11cc13447519032 0x22ce0ee87c688e7) (w 0x23be5e7832b0f7d 0x344406449219052 0x66c04f80df1216 0x25c619580968193))))))))) (q (q (q (q (q (q (q (q (w 0x263e3e188ef0f89 0x9c2558af11501 0x3b640dc48b39166 0x1f243e287c101d2) (w 0x6e645987c3131e 0xffc0be807112f5 0x6e43e548b38aca 0x12640be86248373)) (q (w 0x18962558c3d16ea 0xcbc0a884bb0aa9 0x6e60dc81dd0f8e 0x1c4c3df83f11789) (w 0x1dfc1ed873f121e 0x204440a840b0cbe 0x776407880b1032 0x25c608789711785))) (q (q (w 0x2f143df498f8f8e 0xf0402e4a018442 0x7744c787ca9503 0x102c3c041dd8372) (w 0x202c4088815151f 0x2bc60dc87d0956b 0x43c3bf873117a9 0x6e455a87c7160f)) (q (w 0x1fc11e8e9896af 0xc3c0728269153e 0x214412888db120a 0x20bc400891310aa) (w 0x6e455a810f16ae 0x18da0eec7cb03ba 0x2b3c3df85df0a7a 0x2804084829914c2)))) (q (q (q (w 0x18dc57d890a91b7 0x37c0a28b7d0f7e 0x28042fd8be911b6 0x1a8c0db86f50ede) (w 0x6e44058819102a 0x19e43e148db931e 0x203a0eec1dd11b6 0x1a8c37a88490a32)) (q (w 0x7760ee87ca8cf3 0x231611f841d1189 0x236e24c84ab08f1 0x1ea40ca82e30731) (w 0x73468942e3902a 0x24ac11882cb061e 0x1bd436087bf115e 0xa642a386a3178a))) (q (q (w 0x1f0c3e88921021e 0x2042482c7cb0372 0x242e40c82b10a5e 0x7e4255849908e6) (w 0x24140ee83e50a8e 0x236c485447395e2 0xb1c34a852e9217 0x212442287ff0fba)) (q (w 0x7740dc8473109a 0x205c32d4473920a 0x2064403810f04a2 0x1f8c26c8a988cb7) (w 0x10ac07483710e42 0x249c1d3835d0f92 0x1ea4048886d07fe 0xac45e887bf0732))))) (q (q (q (q (w 0x11cc578865b0fee 0x196a0eec1dd120a 0x77408784350da6 0x7763e58473120a) (w 0xdc631b853d1121 0xe3c00a849d06dd 0x375424481df029e 0x13341e586a31152)) (q (w 0x2ae4215877f0e62 0xdbc0a188ba86df 0x1f541b887bf0462 0x43c0dc86a30d82) (w 0xcbc3e48af10f86 0xdbe3e5854703ba 0x3a43e1810f1329 0x6f21b8c32f0f92))) (q (q (w 0xdc4407884d058e 0x1f241b787c101d2 0x2a920eec1dd065e 0x1f121b7c2690eb6) (w 0x29542e441dd83ba 0x25c440c43718816 0xc4c4f44435906e 0x1ffc163880f08e7)) (q (w 0x2e342ed449d909a 0x2fa42a087490d4e 0x1bd42a383af13fe 0x23bc405465b8d46) (w 0x6dc21a875d0cb6 0x6e433c81dd15e2 0x147c0728b52886b 0x8f4138866f11ee)))) (q (q (q (w 0x18745e883af046e 0x20643fb82b1153e 0x22a40f786d90dea 0x20c0df465b8d46) (w 0x196c0878269154a 0x1cc435188a903de 0x10d424e41bf8efe 0x12740df87c6893b)) (q (w 0x7742a38af1086a 0x10d60488926837f 0x14ba24ec90b1029 0x285a32dc8010ffa) (w 0x249c13887c90cde 0x1ea44368091074e 0x1efc36c8237047a 0x1a8c54f89e90732))) (q (q (w 0x1fdc158881517a2 0x6fc0ee81b91032 0xdbc3e0466f920a 0x19be48281bf0cde) (w 0x1efc77e84350f61 0xb1c5e882ef0732 0x203c42688490ffe 0x6e40df89050cde)) (q (w 0x33ac38f82d4837f 0x384074867317f6 0x2a94398808300fe 0x25c3fc877f04d2) (w 0x2d2440f81dd1036 0x25a16ac1bf1012 0xdbc3fc4435837e 0x207c40482d5086a)))))) (q (q (q (q (q (w 0x175c51141bf837e 0xc4c4768b1b14da 0x1a8c37a810f120e 0xaf216ac1b70eba) (w 0x53c00580df04d6 0x2db40388089011a 0x22a42a3819b05aa 0x43c3e887d50d46)) (q (w 0x6e40df81dd0f86 0x1efc23e87c68113 0x1f243e1810f0112 0x2263e581bf065e) (w 0x43c1898e5f14d9 0x8c414d408d80e2 0x37cc0be808d0f7e 0x2bfc3e8834f058e))) (q (q (w 0x1f0407487c3021e 0xcbc35186d90f92 0x1f2c0dc81bf0112 0x2a402483c28113) (w 0x22ec038806707fa 0x1efc11886a30d82 0x1f443e18aa70b82 0x6fc4cf81510372)) (q (w 0x1dd405440498112 0x2a9c436809100ce 0x6fc044899f02a2 0xc3c74588ba80cf) (w 0x1ccc127824902fe 0xd3c16388f71be6 0x19c3df82310f86 0x1a8c37a86c10db2)))) (q (q (q (w 0xcbc3e487c101d2 0x6e40df80490fa2 0x13b429640498f8a 0x93416840678806) (w 0x2c8a046c2230113 0x53e3ec869709e2 0x2047248a03114d 0x6fe72e847e8373)) (q (w 0x22344548713025d 0x714097c6a30efe 0xc6c36b41c5881a 0x1d444f48779094e) (w 0x20642fd82b10f1e 0x9263b1837083bb 0x259c05b85fd09fd 0x19d472486650e06))) (q (q (w 0x1f4187876f0cda 0xb3420884170102 0x2df45ef81b70596 0xf6a14dcb2907b6) (w 0x186c2d942d58816 0xc3411e848086df 0xfc1094371861e 0x39244ab403f831e)) (q (w 0x39c1148223089a 0x2141f482211612 0x19c72643db8942 0x259c041873b17ce) (w 0x10d645f83e90f1e 0xf6e250865f07b5 0x22fc11b823d1d55 0x2e44124444d9d22))))) (q (q (q (q (w 0x3a415242498dda 0x11f630a8b08854b 0x14da23fc2c713d1 0x53c408448182a2) (w 0x2c8c798414f9032 0x19f415f8da50f7e 0x13fe34b86a313d2 0x2c8c277452d89b2)) (q (w 0x27a433e8eb301fe 0x13640a786970d46 0x1614408414f8a5a 0x2144bd452d9032) (w 0x37fc4bd45c1906e 0x1b0429685c10b0a 0x1efc3c786a30e76 0x2c543e488e102fa))) (q (q (w 0x15fe2a28af90afe 0x10d22e0c4790ea1 0x175e403885501d2 0xb6c2eb858517b1) (w 0x17043c786ed0e76 0x151457c857f0f92 0x1efc4a083768aff 0x217a1bbc3791ace)) (q (w 0x21421bcc58508d2 0x1f241bc88551622 0x1e3c39d878506ee 0x2c4442a43778a8a) (w 0x1e1416d8687005e 0xddc3c786ed0e76 0x1240a784fd0afe 0x25e4142414f89b2)))) (q (q (q (w 0x53e26c814f10ba 0x26f2142c48d13ad 0xe9c1fa87150dea 0xd7472c828509ae) (w 0x11bc6b3819b01f2 0x2984749897a86ef 0x41c1bb87bf010a 0x20dc50083130216)) (q (w 0x1a8c36082990a8a 0x2564472437788ee 0x11a600b88be87eb 0x9540dc8e49145a) (w 0x2fa45778a6d17da 0x1bb40e68313114e 0x163410f42558f1e 0xa1441784d7074e))) (q (q (w 0x66c1fa80f906ba 0x9543df8bc51ace 0x1240a7854506ee 0x17b20a7c77f0e26) (w 0x51454383779c9a 0x280421a80670216 0x1e3c39d883710aa 0xe121fac77f121e)) (q (w 0x1efc15f8d671806 0x159c1fa8255166a 0x1de40a787c9148e 0x2cb43e185450f1e) (w 0x1b1404d81c4829f 0x2bbc0d882c10392 0x3a4418988f11142 0x2064403885504a2))))))) (q (q (q (q (q (q (w 0x1e3c37682db0b76 0x77454f41c5829e 0x4ba0eec8110fee 0xb34362412f881a) (w 0x17ec4788be9163e 0x42c083850284ab 0x29844bd82211596 0x28540978255010a)) (q (w 0x1e3c3c2873b0dda 0x2f6445386a30d82 0x151c16d81c503ba 0x53c3c786ed0b76) (w 0x24a4206825483bb 0x1e3c3c286ed07b6 0x7142e08bd9114e 0x1bb40ee87c905b6))) (q (q (w 0x151c2dd814f0f1e 0x924439820e829f 0x217c4c480850462 0x1efc41b881910aa) (w 0x204416a8814838b 0x8c445c41dd9016 0x2c24565810b020e 0x2145008a61142a)) (q (w 0x1cec35186c10a8e 0xa6c41942558f1e 0x37fc5be425584aa 0x7140ee825510a2) (w 0x15142a386370f7e 0xd3c42f41c5829e 0x88428f41dd900e 0x6a433686ab1c92)))) (q (q (q (w 0x3134187830d01ca 0x289454f861d05de 0x1bb4419880505b2 0x9563cc86770f1e) (w 0x197c22e836f11e1 0x1cec3768a15005e 0x9543c787850ec6 0x9441b8429b8a8e)) (q (w 0x1fec35f85130682 0x1e3c376829b1b8a 0x151c12a87990cee 0x9441b8861c8537) (w 0x20044898bd1153e 0x7743e182550536 0x1e3c3cc86ed0cee 0x53e2a3814f038a))) (q (q (w 0x1f0448980e90379 0x53e2aa814e838b 0x285438184a50bd9 0x6bc28f425580ce) (w 0x1ac47118621189a 0x17ec58f84af04aa 0x19dc04b87f904a2 0x1cec3bc87850f32)) (q (w 0x2024414881b0f1e 0x15540a788210a8e 0x1efc04688a0829f 0x23c415f81b11b4a) (w 0x1e3c3768313114e 0x26d2046c8190532 0x17341548a4901be 0x2dd461e858102fa))))) (q (q (q (q (w 0xbd20d7c807001e 0xb1474c830f0392 0x2e3c50b810b0026 0x6bc3e487450e32) (w 0x94448786770cfa 0x201c3bf87990d46 0x15140248819011a 0x37d4357818e811b)) (q (w 0x2b220d7c0811d0e 0x13a430f82cd072a 0x22341e785fb13de 0x151c40888db16ca) (w 0xa6e3c787790b76 0x2edc00786830015 0x2c240d7886a85ab 0x3e40dd84d6835f))) (q (q (w 0x359c5e283f706ba 0x28b20ddc77f0e4a 0xb3416581af1e2e 0x39c47881af839a) (w 0x22cc1ae8b3f161e 0x161426c81bb0f7e 0x1b0437a85470942 0x1c943c7873b0d46)) (q (w 0x23414d82990efe 0x15140a782d50f92 0xd4449741bb8092 0x1e0c3aa80ff09ea) (w 0x5cc3508ae70e12 0x2c7c32382cd07aa 0x17ec4788be91646 0x6ec00580af0626)))) (q (q (q (w 0x2edc14d82d50f92 0x3c2a284bf0a8e 0x1a8c37a85bb0092 0x2343c787850ef2) (w 0x17fc49141bb829e 0x1874443896f03da 0x1fdc158888d153e 0xa6e2a3881111b6)) (q (w 0xac63e082c70c49 0x1f2425082a50f81 0x7143cc85450562 0x6ec14d82b10f92) (w 0x16ec04686a30dea 0x2e2a0ddc14f0a8a 0x9ec3df88191312 0x14b420b8f08838b))) (q (q (w 0x1cec3e488110a1e 0x2f7c0e282cd0f1e 0x1a8c36082990462 0x1d043e88b290a8e) (w 0x6ec31b87bf029e 0x1f443df8b5d0a8a 0x7162a281bb0c6e 0x37dc22980cf0359)) (q (w 0xa6e494878f0dda 0x1c40488b7d0f7d 0x231416587a70536 0x128415288050cb6) (w 0x285a14dc78f0f32 0xa6c400891304a2 0x19dc0e2849d03ba 0x6ec3a087c90f32)))))) (q (q (q (q (q (w 0x6ee0a785450092 0x7160cd89e30015 0x18920ddc5550375 0x1a0471641dd902e) (w 0x7743e484a1171e 0x53c2a286a31152 0x1fe441088291012 0x15540dd80970376)) (q (w 0xc4414e80a4829f 0x2963c786ed01fe 0x3fe0a789110091 0x259a0a7c0e50299) (w 0x2ab20ddc8bf1d1a 0xaa20eec1bb01ca 0x13ec27f429b85e6 0xa9602480ff09b2))) (q (q (w 0x1de424784990a65 0x32c52385670f1e 0x15143ea8b2d054a 0x2145be42a581fe) (w 0xb3641b885f0563 0xb6e40a8f3716f9 0x53454984c118e1 0x1f1a177c77f121e)) (q (w 0x6e44b342f394c2 0x243c3c786ed029a 0x2d741b341b98efe 0x6bc00b897a85eb) (w 0xbd40a5810711e2 0x1efc16682db0372 0x243c36082a50c6e 0x1e3c3bf86a30dda)))) (q (q (q (w 0x25c2a282990a8e 0x12020d7c0491222 0x8c410841b98b2a 0xc7a152c8151e6e) (w 0xa943f08141039a 0x3552152c6a30d82 0xa94166c17d09ee 0xa962a286370f7e)) (q (w 0x325440482cd12f5 0x1a8c3df86c1054a 0x1242a281b90c6e 0x12448881af01fe) (w 0x17442b3848e835f 0x1e3c04687790932 0x6bc59689c90a66 0x23604b804901fe))) (q (q (w 0x1a5c7528b5d05c5 0x1243e880ff17be 0x2342a286370f7e 0x27bc3ea408d812e) (w 0xe020d7c499057e 0x3fc046815114d6 0x23602489110092 0x24b2152cd9b0f41)) (q (w 0x3ccc166c8a70626 0x1b4216dc6a3102a 0x1f043e188170caa 0xd3a17ac08d01fe) (w 0x2442186c2d9058e 0xbd63e2804905ea 0x3a418681bd0f85 0x2343e0832f0f92))))) (q (q (q (q (w 0x12407f82f50372 0x4c1788afe837b 0x1aac1e5818d0b42 0x1cdc3a2866d09ea) (w 0x388c33b82c908ae 0x23dc50d8b190ebe 0x169c18a83170f32 0x4a42fd84cf166e)) (q (w 0x267c412813504a2 0x6e40de88091052 0x148402484bf0a8e 0xcbc3e480e901fe) (w 0x244404682f50f82 0x4b442240498092 0x3fe5a88b4c811b 0x3aa094ce5f0f7d))) (q (q (w 0x1fc0a540eb801a 0x6e6087845e825b 0x1cac48687f307a1 0xc4c37686ef0dc2) (w 0x129c2d98620837b 0x1d8c3bc8785094a 0x15a42fd878f1132 0xbd640c88151026)) (q (w 0x1cfc2d682350841 0x384412a85db14a6 0x1b3436786c90dfa 0xf2439f42358d96) (w 0xc7478484a5147e 0x18742b887510c42 0x8d412b8299058e 0x2fa42b785df017a)))) (q (q (q (w 0x1de43a787710eba 0x6dc2dd86f511ce 0x1dfc4f2878f0f32 0x263417a86a30bf6) (w 0x177a11ac8191026 0x16bc2cf40898112 0x180c16842f58392 0xb4414c808885a3)) (q (w 0xa640d887990ee2 0x9340c08a2c8113 0x1fc4450810b020e 0x27a2168c7bf1312) (w 0x22645383130112 0x42c33681bf0d89 0x22440384ef0582 0x6c417a82d10406))) (q (q (w 0x27a4487867d0eba 0x14fc35181b7114e 0xc4c2dd885b0efe 0x25d2044c049046a) (w 0x26fc32341bf820e 0x17ec189878f0f0a 0x22602482350112 0x169c168c0f71c29)) (q (w 0x217c603830f9186 0x1e3c3c2876310b6 0x23e429f856e8623 0x13a40f8841510ae) (w 0x2fa4230864709da 0x23c40d883110bf6 0x1e143a78313114e 0x1e3c3cc86ed0ef2)))))))) (q (q (q (q (q (q (w 0x22602482350112 0x6c4586845711f1 0x2c8c5f4856f163e 0x1e143a7875d13d2) (w 0x229c4f286ed0ef2 0x1e3c3cc81b70626 0x204442a884f0bf6 0x22602480891daa)) (q (w 0x8d60e481f10b3d 0x169423382051695 0xc462e885cf0ace 0x1f242b784270e05) (w 0x1f3c065853f0cea 0x1e643a7878f0ef2 0xb2c32383d503e2 0x27a459187850362))) (q (q (w 0xc4c2fd878f114e 0x12404487d50f86 0x9a440f40898f8a 0xc7e1f8802e862f) (w 0x24421a7c3a30f85 0x8dc74c40898112 0xd46748807f047a 0x1f0a1b3c06d10a9)) (q (w 0xff21b7c34f1712 0x14a21b8cc5f110a 0xe1626f87610932 0x1bb43e1881711e1) (w 0x176a1b7c36f0f1e 0x1f4743866517ea 0xe563c786ed17d2 0x2263e2808906dd)))) (q (q (q (w 0x9a43bf87311771 0x39c4c3436f9036 0x1e741b2842d1b6a 0x1cc43928713121e) (w 0x155404443cb8efe 0x20dc1b2813e87b7 0xcbc3e4885b109a 0xfd602487ce87e3)) (q (w 0x1fc57b84a30849 0x133450681430106 0xebc563832f0f92 0xcbc3e4836519d6) (w 0x283455083ee8287 0x50a1fbc365099a 0x50e3bf87310e26 0xe9c0a18b770f8d))) (q (q (w 0x2a6429c84d90996 0x1cc44cf8151154e 0x1f545e4832f0efe 0x12404483f507b6) (w 0x2cec4cf40498f96 0x126024808907b6 0x11742544089873e 0x295c4d788328287)) (q (w 0x441a843db919e 0x2144400844d04d2 0x46408882f108a 0xc4c19587971149) (w 0x19821fac40b102a 0x202c1e08313037a 0x233c1fa81bd9066 0xcac397866087eb))))) (q (q (q (q (w 0x20bc42288510626 0x8f41a044279022 0x89419587968683 0x218c12442259092) (w 0xcac3df82311d4e 0x8943e585470c2e 0x6f441642258f86 0x6f621383f5044a)) (q (w 0x19f4405825107a1 0x233c1ed86a30816 0xc4c53a42259a3a 0x92652b8815100a) (w 0xb3a195c781101d 0x39475142cf821e 0x11344f4823d046e 0xb3c3ff8a751d22))) (q (q (w 0xb3a11bc32b0626 0xcac11b882d0626 0x6f400882250492 0x202a008c0890092) (w 0xe5c37241bd8b32 0x2a04419422586a6 0x8de46781bd0372 0x53a11ec2c50681)) (q (w 0x8dc3c0414f8106 0x214211bc0890f96 0x8dc408824988c6 0x12430b80890022) (w 0x28cc21189f48023 0x36d445f87c907ce 0x12643bf87250f02 0x341d442378ec2)))) (q (q (q (w 0x2974569838708a6 0x26da167ca33092a 0x51416787c901ce 0x13ac084823701be) (w 0x1cc420384990a1a 0x1dfc3c08761121e 0x8de409880b09be 0x1ca212fc2d704bd)) (q (w 0x8dc087831309be 0x26fc4d542cf8092 0x1d843c28403080e 0x202c26f878f0f02) (w 0x346c3c343418c2e 0x1f24120804706a7 0x44167834110fe 0x1e02120c7cb0092))) (q (q (w 0x6e63e381b9037a 0x6e2167c10f0709 0x159c31941b98482 0xc4c56d8a2311e2) (w 0x6e60dc87ca8483 0x1f321a0c02b0b9d 0x8dc40741b98372 0xcae0de832a846f)) (q (w 0x1f2211bc2370091 0x243c08788d3070a 0x8dc1d4c77f0e62 0x15ac22542378f96) (w 0x37c77e80e90952 0x14fc24c845d161a 0x223439f8251089a 0x233c41687ff1092)))))) (q (q (q (q (q (w 0x8dc19583a9108e 0x6dc3a787710eba 0x4402486170f32 0x391c4fa42378372) (w 0x120a195c4770ec2 0x1f241b280e91c9a 0xc339871d0656 0x9c455881ef029e)) (q (w 0xebc39d890f0e4a 0x202c3fb878f0efe 0xb3e167832b9026 0xb3c1d4c87f0f91) (w 0x4411b87cb0656 0x1daa008c7cd0372 0x21411885c9156e 0x124c45483c68373))) (q (q (w 0x247c1f984990e2a 0xa143e88e590816 0x15140cd8d6706ba 0x8de04487d08337) (w 0x1efc11b840b0371 0x66e04485670336 0x25241ae84990ac1 0x2adc38a874318c6)) (q (w 0x2143e8840b0462 0x66c2a288e10f7e 0xdda0cdc0890092 0x19c0dcc0e717ce) (w 0x28043c7873b086a 0x66e3e1819b0f92 0x20cc3c786ed0a31 0x66e3e180890336)))) (q (q (q (w 0x244211bcb7d0fa1 0x119a0cdc0110336 0x253409842858ace 0xd045c341318fca) (w 0x28ca167c7b50016 0x13445b2849909d6 0x12b4519432b89b2 0xa440e543778872)) (q (w 0x18426b813b026e 0x1f9208cc3bd0232 0x462098c13109e2 0xb3c1ad809b02de) (w 0x13aa08cc00b06ee 0x1e409841378966 0x4660248119059e 0x159c2a880191c71))) (q (q (w 0x101c056817b1abe 0xef424c888d16ca 0x2c24a817d0322 0x37c08581071376) (w 0x243c13088bf0296 0x2b63cc874f0efe 0x235c019816d0f41 0x4bc05680710016)) (q (w 0x98419583870232 0xddc1ad83eb0f86 0x124008819b026e 0x37c0758aa88067) (w 0x884530810b020e 0x11dc1f580330f7e 0x440cd87c30532 0x22fc0dc814a8067))))) (q (q (q (q (w 0x243c3c7873b1596 0x51437840ad8efe 0xf7a075c313086a 0x3ac05641199c9a) (w 0xce3e180330f92 0x2252056c2dd0c0d 0x3ae5b284991616 0xd840d9827f11f1)) (q (w 0x23c427482f50bba 0x14fc44a8467114e 0x1e643b8878f0dda 0x26ec211817d01d6) (w 0x2b2c45f80df134a 0x1b0a075c26107d6 0x1bc40d882431c92 0xc4c45388f105ea))) (q (q (w 0x4c63c786ed0a7e 0x102c32f84990481 0x1e3c376812f0262 0x1d7410180eb0106) (w 0x66c3e187cf036e 0x11f2075c0490022 0x1f0c07587bf010a 0x2f9c08c40338066)) (q (w 0x2b2c45f814b01ce 0x462075c77f121e 0x20c03f867300ce 0x1cec1b28b3f01d6) (w 0x1f3c3bf87250f1e 0x66c3e180330f92 0x1f3400889110f8e 0x1144201833c8067)))) (q (q (q (w 0x122403f86230ce6 0x1c640a7849f167e 0x220c1b280e9171e 0x1cec409880b0fee) (w 0x1dfc392890f0f1e 0x9440748a1281d7 0x1e6433b877f121e 0x2d6c0f3886a8233)) (q (w 0x119c1d981831b12 0x159c1398b4b0b3a 0x2d042e8817b0b4a 0x4c61018d1b0b9e) (w 0x298411488b70ca1 0x3cdc0c385070fbe 0x1fdc4c681310f7e 0x16ec30b88131016))) (q (q (w 0x4c61bb87990e9e 0x6c40f382c10d89 0x94445388f115de 0x1e3c37685bb0f82) (w 0x734577413b8406 0x1efc3e0816d84a2 0x4dc098812f0276 0x4b433941318f8e)) (w 0x393459f80e717ce 0x220c1b28067086a 0x1e3c39d81191006 0x4663bf8725121e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(7,14698537099),(8,67707889606682459985420320),(14,1121523315909451977),(15,13423141001),(16,15906488491),(17,1013428677844263113),(19,1843415),(20,79169199677487),(21,1941675),(23,12987016787981905813536),(24,8486484122404553154610),(25,67707446821770997436784672),(27,869296994409250973),(31,50184320121860138040179832348880232454),(34,8707709978488175976587),(35,9187564036076602826866),(36,16644571322),(37,11437499269896189689875),(38,8486340006663701348390),(40,13208413755560453529638),(41,13892804747),(42,13892935819),(43,113813211979915),(44,1121523315909517519),(46,4169401060404111040544),(47,1121499123834839191),(49,136903090692231),(50,66497856833785376934101137),(51,1585320400450592800),(54,1117019163707097185),(55,7464223873909382567510261274902572),(61,995415378846400626),(68,132506654867642),(70,8265123242996786757658),(71,963884132261617799),(74,118211392954503),(75,1499200),(78,34456636605016344623243279),(79,1950154857059188758),(80,1121499123834781831),(81,12953518113),(82,292766415063351325),(83,47832447057934),(85,977391630796595342),(86,9187316318855106994291),(88,968387731620257906),(98,105561236906039),(99,15033663521),(100,130874743193300610044543008),(101,15101255872),(102,1035928528602734689),(103,34155733450810477121011761),(106,4462657536921223530864991035064458),(108,886434588447329560670866243631),(110,36225803845735123880726898429438091379),(117,313097000129782311087972194729888462618656),(121,9187514493733734596722),(122,14362787991),(123,13577312604388663763017),(125,15090724712026558668814),(127,8486484171882576576554),(129,12987156408366782939168),(130,6862891436129814577174),(136,27202970889757340920266758),(140,38219848648653855873716590004345987104),(142,120409073868934),(144,891425033308082321392344514600),(145,68010231737543660301041803),(146,544751652661609759083127242892),(147,13355960679953819361322),(148,91268994940971),(149,65894464010804413272228039),(150,1288072926284955659),(151,968327251500466193),(152,33069251315459317045983065330321209087768299839520),(153,75264487744115471537471603),(154,9150666030031340830780),(155,1121528812796452979),(156,8855364958479628582934),(159,8301552797160063942689),(161,4427637461389677264968),(163,10552519497145680920598),(164,157232310468630),(165,157232310468622),(166,157232310435854),(167,1288072927828508679),(169,121509928083591),(175,1585320401054203933),(182,517949695235383343),(184,111234457600773039487164461),(185,222104838832168),(192,31131758528153741401669642),(202,35737282281489),(203,102815948193838),(207,72543592461732784200081440),(208,981897980947316763),(210,72543814246066556087255072),(211,15033909281),(214,1441187618846277664),(215,136354005983347),(219,3408064),(221,1842015682263515158),(222,8855364999164914704442),(223,17833574498879821769162758),(224,1288072926284922897),(226,571984519989683841333472575603),(234,102815948431406),(235,113811198943371),(236,9187460449436949430387),(238,15089792469104259760138),(239,517963990832963606),(241,9187518998981891260583),(242,136905372573869),(245,7342474940275581871033313390575622),(247,1288079526508888075),(249,63778184716348),(251,6420237132911327920264),(252,37222805977165799085346668970703962144),(253,8302003213204538523793),(254,1121499123901980838),(255,25994783138088232987738118),(256,10552519497145680920590),(262,3539127),(267,1558365323341193275),(268,15100985367),(269,9187514500331408580808),(272,43433863675930),(274,118790539089731258442973260),(277,47832447057946),(281,1859771),(282,1630356945137705005),(283,1080899647851200526),(284,8855446081557708406826),(285,127008694280407),(286,11806425149669825126432),(292,594278923130612992014096490528),(298,15054128497742792220704),(300,34456378341592113434738703),(301,34456525915544701768908806),(303,1121514516997644435),(306,1035927981598785704),(308,50031738748942),(309,100617327632498),(310,36574249231378683204739104),(311,819754100241612915),(312,50032745381907),(318,123709554925713),(322,128100822999078),(327,9187523502581048852648),(333,93693927983656080322551830),(334,2213875032562933694490),(338,1288108661419540506),(344,508950192964624416),(345,123709756735691),(348,968389382498607239),(358,1072090530805340806644345684000),(360,123324010913296564483792989),(362,8523413695980551921847),(364,9150666030035837517881),(365,594267438113956699909998895136),(369,594281041186078310107380662304),(370,123709488111773),(371,1116998822205325468),(372,136351858475181),(375,68010010381118367158501398),(377,113252852039702),(378,199018181779501),(379,1414163272303001611),(381,129362183930170934248792090),(382,53332421500945),(386,3506368),(390,614090802119112987995527389239),(391,7464206539726112154252219339046944),(392,1085430739027501103),(395,8043645142454151413774),(396,15101255866),(399,479173073694554327207190252340262643957787),(406,508942496047562769),(407,1761313),(411,279803768724200844554167287857),(413,544998782937825309),(415,11744403471),(416,1974443),(417,9150666047630171045977),(423,14631256091),(424,279798327561775803252376461318),(425,136905372631220),(431,63228026216527),(435,9150621011631817146488),(439,4178651776647175429785769495232538),(440,1117025214175764622),(441,113809185431598),(443,75264118759691102709203144),(444,871584749913088770774127009824),(445,1121502422168338592),(448,12282200097),(449,1040455773166362759),(450,968327252305772570),(452,522480784801194034),(454,2332729673507765141262236626665482),(458,36572404331758890657112070),(460,62126769504273),(461,123708950970510),(463,16712081639),(464,916150590515426508145647042576),(465,14630215707),(466,981890282352754721),(468,963823652678623264),(472,1121520016703504534),(477,508963386433069073),(479,7261719197535719407898357727649895),(480,981897974974750798),(483,157240296472590),(484,199018181959757),(485,4464630036425815547983),(488,1414180315135959090),(489,118211392684167),(491,1288131754116513806),(492,487304290122605574295806762269036482232358),(495,34760417780097321146114080),(500,3579064714900919287830),(503,1504246261309063238),(504,614087781022193188673327882273),(505,1504246261309030414),(507,57495885422310813237061550586034995226),(508,117659958247450),(516,13355960685452182904911),(522,66528171925564),(525,111230030769504917283151920),(527,1121520015159468065),(530,27506272503542194532073478),(539,569518308734706944349917413398),(541,118211795902578),(543,117112149532786),(544,1747449987975569480),(546,118211661160562),(547,157240297381920),(548,981902380739747955),(550,34155069282443335357956118),(551,1013429777086955635),(552,34759827421229969580310534),(557,123156912668705),(561,4427732050174582153248),(562,1035930730847658157),(563,63228898762790),(564,21442624339975),(566,9187559539076595622088),(568,5030592235064979752296160719798295),(569,35738087784480),(570,2957639),(572,9150593984536695742522),(573,127005942538286),(575,544971293066715168),(578,1540278906820018198),(580,47834259308566),(581,126458401448087),(584,554663031952743786334015193110),(597,127008090284239),(599,32439284416559),(604,69521277867660214989611040),(605,9150598490337226383520),(606,74962256118053581148258392),(608,123709487816849),(609,544998784078979163),(610,111829881506892948152139803),(611,1558296054712647754),(612,12765664863547799822362),(613,1558296054712582170),(614,1558295504352788506),(615,62126366842927),(617,9150666051479267237934),(618,1040451924875927757),(622,869296994409349280),(624,871575679870109442291643645984),(629,1121528812863561843),(633,4665494005707380626330798604795936),(636,136904298946720),(638,121510733349021),(640,50033148420166),(642,981870486714064929),(643,463901001343385614),(644,8855446067262715461728),(645,8855365002463449587776),(648,58491062406781034941754265826037596187),(650,856757874586225719177231654945),(651,1035951072483262497),(653,8486484176278274039822),(654,1085491220020101324),(657,14315110301495865319503),(658,103367400765086945106993167),(659,36574175471427284665557025),(660,7969961764346053001242),(661,1585320401323098144),(663,36574175444400737622622240),(664,3394610782210772672534),(669,977344347165614102),(674,1859699),(677,1085493968396411014),(682,15033958433),(683,8043618185727237685262),(685,1918673076490464280591),(687,32989308600349),(689,6577274922),(695,113652235457531251960594505),(696,13208413748962376736809),(701,15053083657681976754216),(706,12987052816778924843040),(709,9187491979034602627275),(711,1080943082922696719),(712,9150666051479267647654),(713,74962293196215708481609896),(715,85766269542459),(721,103371201177185291808202822),(724,85768014135318),(728,63779258458189),(731,4464621029226963460152),(732,1441253589946687520),(735,299615645646305169030603210792),(737,1117024664419754081),(738,1657386792527921200),(739,8264961050187745640480),(741,1761376),(745,1080899648656629792),(746,127006881923187),(748,121502545149984),(754,1612416770911297606),(755,14020606473185700462652),(756,103371644007166285533864018),(757,136904298913952),(759,62126769528849),(760,1288115259294613518),(761,981904030141407347),(762,616564264862611905651410272407),(763,15100805213),(770,11437769533703728807958),(772,106113609998393),(773,136905641074802),(774,9187496482082192269426),(776,1072111384775679615552410804238),(777,8301967184405774606478),(780,1117015867520909405),(782,11806461178467179749408),(784,1693419988130267192),(788,123151477047328),(790,136902151209141),(796,72543814183016161840848928),(798,14631256179),(799,788160174715306006),(802,65893541421349664530628668),(803,208914994790460),(804,34758646685478119228637190),(805,50029926727699),(806,8043708236829399711766),(807,424),(809,59485386977857125768418501220448157702),(810,15099944983),(811,132504104689824),(812,113808983547975),(814,11806461178465904492561),(815,508960090113040416),(816,96722588789153246367678496),(817,1441187618913386528),(818,213856219643910),(819,708171223749483500168295079958),(820,216055242899462),(821,218254266155014),(822,213308745809960),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(829,1117012562409021515),(830,3547451),(831,1932130006008594446),(832,1040445326731444279),(836,614090802119094909275252056096),(837,75264487744112722489966707),(838,19646963250823611354791942),(839,103372345069028722682322966),(840,1121502422638174368),(841,12618554794363857715222),(843,105565599793213),(844,1581110),(845,213310893555784),(846,34759975013195857113907229),(847,33852284366665173325643792),(848,216057524879400),(849,432),(850,12322934004626561294353),(852,986407080079843475),(853,3186983),(857,3186987),(858,17531121683048928624328710),(859,3350827),(860,123709555220637),(861,1504252308690165774),(862,14020534422193027555388),(864,3547439),(867,7584055356),(868,3186995),(874,63229502742570),(876,3547447),(878,1117016417008943264),(881,7261716725888061932480330596040783),(883,284755528881373901297253875741),(884,1711434386572542012),(885,932304499312427030),(888,6751801097942783492122),(889,127007485706326),(890,3547457),(891,63228830932999),(892,3099395317538511470598),(893,218258695880776),(895,220457719136328),(896,6576889867),(897,224306009833544),(898,3318087),(899,25995004526041467670028294),(903,1085490668451897377),(904,3481935),(905,3514703),(908,1288077325875019802),(909,3187027),(913,1008926175781453851),(914,3514711),(915,1049465169229766826),(918,27506272499037494252404765),(920,3514715),(922,3209985700643714891790),(924,7896138818633998917771),(926,9187559539076259971189),(927,53332488618016),(928,74962256293718162583183475),(930,11437499287489785290790),(933,199019188535338),(934,9187564043226314096814),(935,3449191),(942,3416427),(943,3481963),(944,53332421574688),(946,103915594293390),(947,968376736571383955),(948,63778922963036),(950,1558296054712647739),(951,3416435),(952,3449203),(953,8522904722144127213628),(955,48384350666807),(957,103367622153040725921095702),(958,123709756547229),(959,428),(960,53332421509152),(963,1121528812594954408),(964,8855419042363597340737),(965,1116998822943522972),(966,4280162589091381649437),(967,413),(968,1396207699544703031),(969,72543814300120751295701080),(970,1117025214175584428),(972,420),(973,3357699279667998572614),(975,103915929821352),(978,12953493537),(988,1585329197751664657),(1001,69521499696976107013406742),(1008,91282754655765151248334862),(1009,119859250954267),(1012,136904298438801),(1014,819750799357165583),(1015,1360149213027319825),(1016,32989308641306),(1018,508960089508675613),(1022,9150593984536427307062),(1030,127005002899502),(1035,136352328237113),(1043,864793938631483456),(1050,916145150349553544317935140914),(1056,136904298733725),(1061,846820508149536170096974290966),(1065,1666398390298927154),(1068,93468018196519),(1070,1008911882129981473),(1072,72542633564303475236790304),(1074,36573216069578322816008206),(1075,9150621011627119288416),(1076,8043748803868984664179),(1077,35738154827808),(1079,1288083371645321227),(1080,20106906165914918995887324693736341510),(1082,1585320401054597152),(1083,1612345298024603689),(1084,106115422748829),(1085,1035947773545725979),(1086,463920795237351503),(1087,436899197472956448),(1088,10469515297),(1092,1117025214175740104),(1093,131956428611680),(1094,53332220182560),(1095,9529835563),(1096,544998783407841367),(1097,3481959),(1098,63228831383590),(1099,8855473062466562695215),(1101,9150666051479267770566),(1102,4422102624257213091369524367876211),(1103,927837190413828118),(1104,32989308665903),(1105,1085476923818500235),(1107,35738087718944),(1108,3547423),(1109,11142297321521979711530),(1110,1441187618913452064),(1111,11806425149669892284448),(1112,1008919579114192929),(1114,13892698183),(1117,1360119526280519694),(1118,123158188392481),(1119,2147663886),(1120,100617059385513),(1121,15089945594789722652704),(1122,124523824041332731275378705),(1123,9596829718),(1124,981902925864427635),(1125,11437526296992653131814),(1126,8486470650642897944723),(1127,8855419053355559501905),(1128,14943150779229098213398),(1129,7018421890460007251477009539530778),(1130,13577348635934796931113),(1132,104580127140965141401460814),(1134,1121502422168215697),(1135,136904298930380),(1137,842269349062525062),(1138,132503634829478),(1139,3514721),(1140,102814874558598),(1141,869298094323687584),(1142,1630365194092503119),(1144,1441187618846343200),(1145,1121523865061326963),(1146,1040432681274490926),(1147,30790016974870),(1149,127008023109834),(1150,1008926176184057889),(1151,8043753311868605218931),(1152,3481903),(1153,47834259308599),(1156,463901001410535438),(1159,3514655),(1160,1794162),(1162,1008926173768187931),(1163,120400483115059),(1164,15435980899),(1165,842273747645841542),(1166,1044962120432017454),(1170,4427506839406015512616),(1171,127008023109774),(1172,544988887064903712),(1176,12987016787981905428497),(1177,8301989710103177642144),(1178,981886985562406939),(1179,8486326530506415587471),(1180,517963990765641781),(1181,35737349390365),(1182,1585320401255989280),(1183,13208413754460270542886),(1184,12987588805058301231136),(1185,102816082436235),(1186,113812004266123),(1187,972895731307700371),(1189,416),(1191,50583642456143),(1192,11806425149669288181789),(1193,3481969),(1194,123159933321309),(1196,824254950284402785),(1197,284757040223115861970487869462),(1198,32438948806682),(1199,292764765259038737),(1200,7261360160768925175141195976376392),(1201,1117025214175748264),(1202,886458769066929894236673728519),(1203,2147696662),(1204,8486484158686758821927),(1205,123709555220625),(1206,851282596570955932),(1209,17833685210871661313736710),(1210,1918659564040838266886),(1211,1918673076490464280582),(1213,1360119526213337102),(1214,199025228611682),(1215,1666398390298755122),(1216,136343804387383),(1217,1630427864644411439),(1218,64685279801646617910739091),(1221,851280397144834163),(1222,1035930176594927674),(1224,62128514523178),(1225,13208332681418425950255),(1226,34759015656392787813941270),(1227,1711431637323751453),(1228,7464540824947335925644485429248047),(1229,101712409403409),(1230,1288079525166710806),(1231,12886179873),(1232,8523377665534265466995),(1233,1121520015696437393),(1235,93468220284974),(1236,1657386790648553519),(1237,940870701837821535947617566792),(1238,9187519000082476769395),(1239,284755528844435374403641147418),(1240,118211594215559),(1241,1085481321865011342),(1244,9187460451637516640371),(1247,1974381),(1248,15200626076826045120544),(1249,864793387331870763),(1250,121510196502728),(1251,871582331471045670604538036256),(1252,123709890977992),(1253,1035933475129811008),(1254,9187577558973267247304),(1255,69521536531965291925717126),(1256,8302007720652859252880),(1257,8486326530506415587462),(1258,12953493664),(1260,91816939282502),(1261,126447528566823),(1262,119310837670039),(1263,1121523865396904051),(1264,75264487744095128156168307),(1266,63779392733266),(1267,13577312602188029493265),(1268,35738154893344),(1269,16175046861),(1270,123709823656081),(1271,66528171720760),(1272,50583642456090),(1273,648584874647511056),(1274,53332421525578),(1275,2066283061724913516558),(1276,75264487744117670493724786),(1277,1441187618644819997),(1278,1040432131183132718),(1279,199019188731978),(1282,74961887183172657987985472),(1283,10470162465),(1284,1040449725517127830),(1285,123709555384477),(1287,1080930438875078768),(1288,136902151184556),(1290,12987052816778052313120),(1291,1396163716999209010),(1292,1121523313761656947),(1294,11142297323721472737327),(1295,7785513052),(1296,6287836686234260446678971253407754),(1299,409871001766641678),(1300,932345737978658862),(1301,75264487744095128089059443),(1302,19647221518751443781468178),(1303,102266997956777),(1304,12953321529),(1305,8486475169637500305608),(1306,8302016736099458162803),(1307,1035945575932575944),(1308,75264635363109005894017224),(1309,136904298954967),(1310,8486331036855090659496),(1312,130307229155533),(1313,13208413754460270772294),(1314,72544035498868367010684970),(1317,26391433527334),(1318,1013423729370464327),(1319,8486322008206566809616),(1320,123708011643025),(1321,66528171884636),(1323,1080983769819512859),(1324,15101239456),(1325,891425031574052344718489616454),(1326,534855082268526168386226962446),(1327,1121523314097201198),(1328,43433863675926),(1329,1504252308622983182),(1330,113809051148334),(1331,436899196801646618),(1332,120408201593003),(1334,32989308600346),(1335,108203325485551235314933807),(1336,569518312461471699435135221875),(1337,1013423729370775712),(1338,517946946456313882),(1339,616566683599636299254683041907),(1340,1117012562409168989),(1341,1035948325181448397),(1342,10551947485560401297437),(1343,927844335696650318),(1345,119860660633798),(1346,508960090112991264),(1347,15090724729618744590346),(1348,224854490456104),(1349,12987489725869653237792),(1350,8855473083357954695207),(1351,508960090314367008),(1352,111834788980404120722473010),(1354,1049465720663236750),(1355,4206317070394803175430),(1356,123709823361169),(1357,15385107038258634383442),(1358,113811131826347),(1359,544971292731113504),(1361,299613227610234533880095285300),(1362,50031738748950),(1363,12886081569),(1365,1117005965138223182),(1367,1013423728565035150),(1368,12986944727088460570656),(1369,106115489857593),(1371,15975173128199684227086),(1372,517964540790104090),(1373,35737886392352),(1374,8486466158039527440518),(1375,8892366591303429513416),(1376,7932924208295196278922),(1377,1072111387911702669827462397966),(1378,12953550905),(1381,436892599731879950),(1382,13892116495),(1384,123709353599121),(1385,569518312498392242719450267763),(1386,1666430276203339874),(1387,4021768552223655493672),(1388,106115422855328),(1389,7584153680),(1390,1950094375933706257),(1391,30830486416546749686562822),(1392,1504258905692782599),(1393,517946396431958042),(1394,190221619183645),(1396,109416642148230388211515466),(1397,86446498006562399360344118),(1398,8043600134497303650358),(1399,35738087735338),(1401,208914994831452),(1402,102266326843527),(1403,463919145969901590),(1406,50029926785038),(1407,1745010702),(1408,69823509831548701609443443),(1409,59379802447931),(1410,1378133375638200343),(1411,436899196936085536),(1412,58030837683970552075911182),(1415,48384350666774),(1416,1711434386572714076),(1417,30829305680793252013359110),(1419,981904029939548275),(1420,63779392602162),(1422,1035913683047817277),(1424,127005875298350),(1425,66528171753532),(1426,32438948847642),(1427,1396163716932059174),(1428,508942495779250208),(1429,950359589014364275),(1430,16175128777),(1431,9187564044325758935197),(1432,50033080901658),(1433,827016489835519112375316299790),(1434,1693419988063158328),(1436,8560329705972183711912),(1438,1116992767508480032),(1439,1540294300318351379),(1440,136905372631213),(1441,136903762043084),(1442,12618036865013211848759),(1443,8560329705974532849870),(1444,981890284365807643),(1445,63229167198250),(1446,8486430078658799058986),(1447,8523413693780991590574),(1448,8486484121854327513130),(1450,59485386977857125768675234441385836614),(1452,7584104490),(1453,17531343052985563827470346),(1454,508942495980576800),(1455,9150593986729276547159),(1456,842273746773524627),(1457,1612416766616059942),(1458,53332488683552),(1459,7858853456289592868936),(1460,10403111055),(1461,842273747646120104),(1462,127005875363982),(1463,123159866687693),(1464,106115422945453),(1465,117270269051584614148669472),(1468,9187514494833447551090),(1469,292760367212527630),(1470,508942495175147534),(1471,968387732626915470),(1472,9187564044322335940742),(1473,1360118426701742121),(1474,102262299353139),(1479,1288077325875019790),(1481,13892698187),(1482,9150566958536456036439),(1483,14020606479782770327612),(1484,9187514500331140137160),(1485,23576673127319215200657418),(1486,1013430876934512797),(1487,123160134090784),(1488,16175128745),(1489,837770148085883052),(1490,16712081609),(1491,136905372631244),(1492,86445058939803186887917590),(1493,869290946961080462),(1494,100616656707630),(1495,17531416866987303042629638),(1496,1974377),(1497,13208954238095219023970),(1498,544759813907237043329574289551),(1499,1040455772629557383),(1501,7084387495550453817376),(1502,113811735502894),(1503,1040449725315375251),(1504,9150666051479267909830),(1507,12322934001327489499150),(1510,168780672630856),(1512,4464621008333423632416),(1515,106115557187752),(1519,508942496047685664),(1522,103916399558813),(1523,224854087524358),(1524,1441218405574549536),(1525,14020966698481915174944),(1526,1747432393037717551),(1527,222657211752454),(1528,123709890822301),(1529,123709555277981),(1530,1819489987075645487),(1531,1666398390298886226),(1532,96218408689799),(1534,106115557032093),(1536,113811198722191),(1546,1040448076048335047),(1547,96218677100583),(1549,118211392708743),(1551,106115221528733),(1552,35365323317178014145806376),(1553,972895730300936330),(1557,86446239720610822038487062),(1560,8523413684433464967302),(1566,1040455773166624934),(1567,69823804979453883109982342),(1568,86446239810705904330080278),(1575,977399330801049742),(1578,127008760782983),(1581,8486511180284925698087),(1583,132505044328590),(1586,1049465171377447046),(1587,1630365194092240943),(1588,13651108585133172252722),(1589,1121517817747382456),(1592,113259361722383),(1593,1288072927291637782),(1597,8043645160598039691296),(1599,1540279456911474743),(1602,927843788289327131),(1604,126449676312647),(1605,132505782575302),(1608,968382784086392978),(1610,927847080649941007),(1612,9187514500331408662735),(1613,56826413423925238221193362),(1614,8523413693231168536710),(1615,101716571013289),(1616,127008760193063),(1617,1080977166776803345),(1622,190221619183627),(1625,23575750664013640577925126),(1627,119857237205085),(1632,56826413423925238221193367),(1633,1035927977571672118),(1634,1532018),(1636,842269348727054478),(1637,851283146326794409),(1639,1013429776415981724),(1640,136902151053472),(1641,123705796304985),(1643,127008761045127),(1644,127558852501670),(1645,9529835559),(1647,9187577558973266985127),(1649,13577348635934797389872),(1655,131957033476281),(1656,1630362445313171503),(1657,1121523315976298665),(1660,69521389070624137571532934),(1662,1288061931168702478),(1666,136354475982937),(1668,28110587807869520008265734),(1670,101167351849095),(1671,8523382168583599734931),(1675,74962256293718159898493070),(1676,981898531710288010),(1677,16712081577),(1678,8855364996965891448886),(1680,927841582420713487),(1684,1612351895497400358),(1690,1950106471165780006),(1694,123313975794438577060413468),(1701,199019188731946),(1702,569518312424582741825109966982),(1703,11409866798),(1705,932341341542989970),(1706,9150666051479267508390),(1713,6899911046515867697290),(1717,113810661818503),(1722,6936818040514165268627),(1724,12765664862997775466522),(1726,981886983817895994),(1728,11408883751),(1732,18438258805648117498970122),(1733,1116992770998689846),(1734,93469629595694),(1739,1044962122311065646),(1748,6936818046012461760659),(1757,11437499272096421175318),(1758,103915594293263),(1759,1445703312900284454),(1761,11437526309087952166950),(1762,9150512907648506642489),(1765,8486430115490425069607),(1767,119857236893723),(1770,1288072927291588630),(1772,1008926177123631179),(1773,14362787863),(1774,837769589873303595),(1775,118761685925911),(1776,101716369670293),(1778,106115422724241),(1781,9664061455),(1784,9150454358654328406184),(1785,1396163716999208998),(1786,6125438744705404038538038238920710),(1789,1819518574713471015),(1796,1657386791789404177),(1797,11409670190),(1802,224306882388040),(1803,12765664862997775507482),(1813,12175256457150223441930),(1814,13893156879),(1818,12987016787981838319633),(1828,213858971246598),(1830,1837521980254511180),(1832,53331682918429),(1833,75264524637602519310827727),(1838,213858702778378),(1840,106115490029747),(1841,12953493683),(1843,508942495980453905),(1845,1711431636585504828),(1846,891425031574052344718489354278),(1847,16175079584),(1850,2176950012070290743302),(1851,1121520017106231513),(1855,1035927981263224878),(1858,136904298463389),(1859,222654258888719),(1860,16175046873),(1861,1918673077040220094479),(1863,11142342363015744405542),(1864,2914878330061172637728),(1870,113812742193227),(1871,7261399777570449922909246547361830),(1878,136904298725409),(1879,1504245711217672239),(1885,113811198886023),(1886,11141234734),(1891,62128917176368),(1898,1035951067315855456),(1901,29319735037954828017942534),(1906,981863890114289680),(1908,1080983767806246939),(1917,1121528813870317752),(1918,981902378725490711),(1921,12027736552154121953286),(1924,3579087224651779645480),(1936,131955220652110),(1941,1288079523153321998),(1942,13208386727914703872047),(1947,927843781712404495),(1950,837755302261776400),(1953,1117012566838542363),(1957,13824811023),(1963,1121502421430018193),(1972,106115489833105),(1981,1085494518420791503),(1982,106114483200145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c40be8dcb0251 0x9445c7874515de 0x1f2407581190ff6 0x243c33b875d0262) (w 0x2243bf8799036e 0x22601980110092 0x53c1a88be70295 0x1f02094c77f121e)) (q (w 0xe5c2bc41318066 0x13a4112875515b6 0x6f4033823d005e 0x151c30b81a5102a) (w 0x1e3c3b1873b0dda 0x4ee09880490112 0xb1416081e7037d 0x23c45778a7505ee))) (q (q (w 0x1e3c3768e910626 0x243c0a786a30cfa 0x4ec0c1c2510efe 0x1a2a098c7c70262) (w 0xbc0a1838b06ee 0x69440a80670932 0x11dc3c7873b0c2e 0xb4209dc7c10306)) (q (w 0x8f418741839186 0x202c419805d114e 0x1bb43e0813b1062 0x32ca09dc78f0ec6) (w 0xe40838313065a 0x1c6441980131b96 0x1f0408c8745171e 0x19dc09d87c901d6)))) (q (q (q (w 0x4c43bf8799121e 0xcc00880490112 0x2e7432a81468113 0x195435c814681d7) (w 0x4663bf890f0476 0x19346dd82bf14a1 0x9f2098c7990cee 0x4c440787a90a76)) (q (w 0x1c640a381a10382 0x243c08c87c901d2 0x46600087c10efe 0x1dfc487823b01d5) (w 0x1efa075c11900f6 0x1f8c6208165006e 0x3a43bf8967121e 0x43e080eb0f92))) (q (q (w 0x4660d58b1281d7 0x36ec154807f020e 0x195417788bf12ce 0x1e6433b82510a8e) (w 0x1f1c3bf890f029e 0x1ea40b381fa8263 0x195440588bf00f2 0xbcc0c641318262)) (q (w 0x4c0d586690d5a 0x19dc01c81070e8a 0x23dc3cc88bf12ce 0x1f243e180e904a2) (w 0x43e085470262 0x233a075c0eb1222 0x2ff2098c875127a 0x51c3d88f691eae))))) (q (q (q (q (w 0x193404d818d933a 0x85a0c8c77f121e 0x1dfc39884930846 0x1d843e6419b81be) (w 0x1db20d2c4990f96 0x108c416882f09be 0x37c0d284930336 0x1f0c3bf87310322)) (q (w 0x2ac476d419b81d6 0x203c1f4814f0c96 0x68401c873b121e 0x1e3c3bf81910e46) (w 0x1f2407488bf12ce 0x9520c8c0eb0336 0x20b43c781bb0e76 0x3ac552884d108a))) (q (q (w 0x1cec288419b8322 0x203c405878f12ce 0x66e0c880eb0336 0x9540ee8be70259) (w 0x1e3c39d8b07109a 0x3943e6877f121e 0x20bc0d08384825b 0x644075812d105a)) (q (w 0x11c440541a58336 0x40cd81a5101e 0x20b20cdc19101d6 0x2a944228b5f07d2) (w 0x20441f4880a834b 0x1f2407481a508f2 0x1a6407581910336 0x41c00988708337)))) (q (q (q (w 0x31041548f430342 0x1dfc48788bf12ce 0x69612887990cee 0x43c0968385105d) (w 0x69407487c90f96 0x6440cd80eb0a8e 0x19942208b72825b 0x53c0f784710c96)) (q (w 0x203c4058a151562 0x64409688191022 0x1e3c3bf873b121e 0x4b634c80eb0002) (w 0x52a075c0eb0f99 0x1dfc4878ae3067e 0x180434d41918f7e 0x17841f98e49080e))) (q (q (w 0x124c24a842306ba 0x1e643b8877f0e26 0x101c5f38e148337 0x66c24c888d16ca) (w 0x37c0c881451596 0x9120c8c25101ca 0x22ec0bf81ed099e 0x392436188a112f6)) (q (w 0x1b040c880850442 0xccc12886a3025e 0x3a43e487c301ca 0x18143df40eb81d6) (w 0x22fc530867700e2 0x3ac3e182510f32 0x244409640eb8f8e 0x3df426e40eb81d6)))))) (q (q (q (q (q (w 0xaa2096c7a102c2 0x9446dd81070232 0x20444458cf08233 0x3ae07586988323) (w 0x249c03882690f95 0x136c20c86f88337 0x66c40787a9021a 0xf3c07280e10122)) (q (w 0xb94391888d16ca 0x1dfc487814b0402 0x12ac24c892700e2 0x66e07580e90f92) (w 0x66c5a7853d17ed 0x243c3b8814b1e86 0x108c000877f0f32 0x1f2449380711412))) (q (q (w 0x66e07580df01d2 0x343c00580250ba9 0xdf4493819b001e 0x3ac06f80e90f92) (w 0x66e71688be804b 0x18fa0d2c0eb06fa 0x1a040cd41b9970a 0x6ee01281b88337)) (q (w 0x6f624c896b1bd5 0x1f340de868107fd 0x9407588bf00e2 0xb4a0dec1bb0f7e) (w 0x2e0c743827b0dbe 0x36ec08381cd1142 0x1f2423c84a104a2 0x19dc360819b0a42)))) (q (q (q (w 0x1e6435188bf12ce 0x940d280eb0666 0x960de81bb0f7e 0x249c03883d70f95) (w 0x39320d2c0e90f92 0x2f9c42482091382 0xafc0098efb0232 0x203c24c8dbb0e8a)) (q (w 0x21040fc84910e46 0x1c401c89270f92 0x69445f8967028e 0x3ac1f285470002) (w 0x19dc3bf890f0f1e 0x2d0a0a3c0250f32 0x3a43e484ab09aa 0x51e0a3802501d6))) (q (q (w 0x1b6c16941a58372 0x22840d5827b0cca 0x9446dd81070e8a 0x6943df80810f86) (w 0x1c401c89270f92 0x19dc0a388bf12ce 0xccc01286170f32 0x2444012c69901d6)) (q (w 0x51c55287ca828f 0x1f0c34c87c901d2 0x31544c187be834b 0xe9c027800b012a) (w 0x249c50488fb088a 0x252c0cd875d01be 0x12ac24c8699004a 0x1d82012c0eb034a))))) (q (q (q (q (w 0x3ac0d284ab0932 0x13e0128147101e 0x249c17280710401 0x1dfc487804f1022) (w 0x3ac0a381a5004a 0x73454b8562804b 0x2561a78966809f 0xda075c1650975)) (q (w 0x28c46dd414782ca 0x1e6433b80e902a2 0x1f0419787c9034b 0x6e63e18001004a) (w 0x1f2400081a50f81 0x116c0bd41a5865e 0x27b20ddc2e105be 0x24420dec96b1cee))) (q (q (w 0x133c52b41bf8372 0x1a041e68e4c8397 0x1504200819119e2 0x19cc0278747074e) (w 0x151c592824f1d0e 0x204038894b0eba 0x6460748aff00fa 0x7e600081cb0f81)) (q (w 0xcbc3e487c10322 0x40dc87bf037e 0x4b40634191804a 0x4b601287cd02b6) (w 0x133c09c41918322 0x7ee6ea87c68273 0x1f2407481cb0271 0x7e40fd4139865e)))) (q (q (q (w 0x3a43bf890f037e 0xcbc3e480010f82 0x6463df8191004a 0x70c153860905f1) (w 0x1c410f821d02fa 0x19dc074815115fe 0x1f24351867d0f32 0x7e600087c1065e)) (q (w 0x13a0c8c12d0321 0x20403e824f1726 0x151c57f8b2500e2 0x1f240df83a301d2) (w 0x6e400087c1065e 0x8d2100c0250f7e 0x1b0c3a482450a82 0x6a40c28e4917ce))) (q (q (w 0x22ec4bd815b030b 0x1a8c36081410e46 0x6fc0fd894b0eba 0xccc3bf890f0402) (w 0x43e080e90a8e 0x6e4012832f0f92 0x4b43df81910b76 0x319c3e8412d8f86)) (q (w 0x29cc46f8bc10a7a 0x54429c84990d02 0x1f044a5875d0f7e 0x64609680250002) (w 0x4e20d4c7e303f5 0x1f043df8191037e 0x4b20c8c001004a 0x36f426e4147828e))))))) (q (q (q (q (q (q (w 0x51c3f18aff0696 0x3a40a881911222 0xcbc3e480010f82 0x24ca0a3c1b9004a) (w 0x296459684990d02 0x43e081510a72 0x3a1419786dc8323 0x24440d48b2d02a2)) (q (w 0x1efc0c8877f121e 0xcbc3e487c101d2 0x40a381b9004a 0x15f4173412d825a) (w 0x54409680370ba2 0x963e18147004a 0x330c4028ddd16b1 0x4b612884ae806f))) (q (q (w 0xde0128001006e 0x51e116822712e5 0x6463df80371221 0x141c0d4c4cf10ad) (w 0x2acc15341b9839a 0xc2c0d481bf830e 0x19dc0dc81410fe2 0x43e081510f32)) (q (w 0x2c9404e87f08353 0x24d43ff8557154a 0x6443df80370002 0x7340a38a4a806f) (w 0x51e1c28848813b 0xa8403e809d10a2 0x2c940a587c901ca 0x243c0e5871912ce)))) (q (q (q (w 0x6443df80370efe 0x1f0407481a8806f 0x1efc01b832f0f92 0x1f3a01bc0250002) (w 0x1164219409d804a 0x14fc0c8c5e30bbe 0x3945f3871f013a 0x1e643b8809d81d2)) (q (w 0x6e61288107021e 0x37ec2d581c91695 0x19c408c853f0bbe 0x22fc6dd82a90026) (w 0x1dc433b82030372 0x944083810b0f32 0x1c744b280028373 0x28842fc84590866))) (q (q (w 0x14fc17a85e30bbe 0x9440dc88571522 0x1e643b8874f0cee 0x43c012894b0eba) (w 0x26aa0dcc1070216 0x6e448841c98822 0x16820dcc699006e 0x1cfc01782f11c56)) (q (w 0x1cec3868e15172e 0x252c3ae878f0f0a 0x24fc7a141cb8b4e 0x22fc03a8015031a) (w 0x72c5f380e50316 0x21ec52b85a701ee 0x1f34087810b0372 0x1dfc487878f0ec6))))) (q (q (q (q (w 0x9434c87990e9e 0x1c7448c81908317 0x94457181d10006 0x1e643b884bf1222) (w 0x6361c288468007 0x38540178931010d 0x21e33586730d0a 0x21c01e803b0b41)) (q (w 0x1d8c39d85a701ee 0x52c4a5875d0f1e 0x1f34101877f121e 0x51c4b380e501c2) (w 0x3840728003031a 0x62c38c89670f92 0x1dfc48780370f9a 0x6ea001c0250d32))) (q (q (w 0x1f5401bc0a30666 0x1f2405182bf0b6e 0x1f343e787d1065e 0xaa2001c0250006) (w 0x2a12043ca611b96 0xa6c2834147894e 0x3a40a0818b830e 0xa9a0dcc32f0f92)) (q (w 0x70c0be8a6d0c12 0x1e6433b821d043e 0xcbc29387c88377 0x43c128809c8397) (w 0x1e643b8863f020e 0x70c4ae409d84a2 0x243c0a58071043a 0x1a64128809d05f6)))) (q (q (q (w 0x41e48887ca813b 0x87204ec09d021e 0x243c0a580710682 0x276001809d0efe) (w 0x211a048c0911365 0x7460a289110a0e 0x43c0e889111855 0x943bf890f039a)) (q (w 0x243c15287bf025a 0x6820fdc7bf0efe 0x1dfc4878c731222 0x734096810f03a2) (w 0x16943754201804a 0x43c0e882010b9e 0x7460968025039a 0x20b42a8835d16fd))) (q (q (w 0x9140d98385108e 0x292c48886c303da 0x1f24038807d1cba 0x1c640a582a101be) (w 0x2c9411087f112ce 0x4b40fd809b03a2 0x1dfc3cc890f0e9e 0x73401285bb0666)) (q (w 0xc5445041d18f7e 0x74434c41ed849a 0x9dc12c814a83a3 0x1fc44b3890f016a) (w 0x7420fdc77f164a 0x2763e68003013a 0x1e7c13241d1834a 0x28c1a589d5145e)))))) (q (q (q (q (q (w 0x28e0a880250002 0x6e4107818512f5 0x7343e083330282 0x1a8c36087990cee) (w 0x506000894b0eba 0x6fc0278b931061 0xc2c038808100fa 0x1fc457f8dd5049e)) (q (w 0x243c33b8141164a 0x28c3df877f0f32 0x940a880030b76 0x1f0419787c901d2) (w 0x74404e815b0002 0x7fa001c7c30f9a 0x13e07480e501c2 0x22fc15480810c91))) (q (q (w 0x2f1a04ec7990cee 0x10603f814b0082 0x1fdc03fc6550005 0x1fc3e040a38002) (w 0x259a0adc0010283 0x94431f418580fe 0x6fe0ad89668373 0x1a9424c896b0f51)) (q (w 0x204c40a880b15ee 0x1f043e480e90006 0x4197877f0e26 0x2bdc33341d1804a) (w 0x3a413e87c70932 0xa0ffc77f121e 0x16ac4be42018efa 0x21dc1ae81730802)))) (q (q (q (w 0x19c412d898d009a 0x9d452887a900ea 0x87c0be82a7057e 0x22fc05c80fd00e2) (w 0x1b6403f863f12ce 0x1d743cc874f0d46 0x9440980031296 0x2bd2026c0010fee)) (q (w 0x1c40b389cf1756 0x1fc0e088bf0f52 0x8043ec804d1016 0x1dfc48787f7102a) (w 0x1360018001004a 0x1f0403f81b91221 0x1e2a026c04d0002 0x14dc27d8a07037a))) (q (q (w 0x136001804d02a2 0x22fc08280710c25 0x80400081410006 0x37743f787a680eb) (w 0x59c082807f100a 0x1a8c360820100ea 0x1343df80010006 0x940d487c280eb)) (q (w 0x1f0419787c901d2 0x1343df80750002 0x21c48b8f3680eb 0x1a8c36c807f117e) (w 0x1343df80250002 0x13600087c100ea 0x1340e881a51221 0x2ac4e4404d80ea))))) (q (q (q (q (w 0x1c40b3853913da 0x80400188bf020a 0x26cc10a872680eb 0x9400088e50ba2) (w 0x1f5c3f68cfc810f 0x1df403a80a300fe 0x243c3df8e6f02ce 0x402680870efe)) (q (w 0x39bc0b38a070006 0x136001804d0efa 0xc03ac4f90f15 0x70479e407f8402) (w 0x1dfc4878967190a 0x1fdc57587fa810f 0x1fc0b380870caa 0x4026877f121e))) (q (q (w 0x1d2026c2010006 0xc100804d02a2 0x43c7168afe809b 0x1ddc1ae87c30f96) (w 0xb9432a84990f92 0x43e081650a72 0x6fa03ac04d0006 0x1fe02680750fc6)) (q (w 0xfec1d384cb0f95 0x126426c877706ba 0x1c40a8853913da 0x3a402687e315fe) (w 0x1dfc39887c90f82 0x281c0018001065e 0x25203ac07500fe 0x402684c11bb6)))) (q (q (q (w 0x2ea40d0407f8006 0x1fc0ad81490c9a 0x1dfc4878075009a 0x1f0c43d81f880ff) (w 0x1f1c24c87bf15ee 0x1d4026827d03fe 0xcbc3e480e9004a 0xc00087c100fe)) (q (w 0x31c40c5887a812b 0x1a8c36c87bf113e 0x2bfc03881ba8147 0x1f0c05187cb021e) (w 0xcbc3e480e9012a 0x43e0816500fe 0x1d4012804d0006 0x943f18184804b))) (q (q (w 0x1fe00087c1009a 0x25b415381f5182d 0x256528834b057e 0x2543df81391e6d) (w 0x1c435186d902a2 0x1f8c3e480e915fe 0xc00087c1065e 0x1fc026802500ea)) (q (w 0x96012807f140e 0x59474282e501d5 0x947378002809b 0xc0a8807e8007) (w 0x9624c85d88007 0x1d65278e351519 0xde430c84a10261 0x20c4429883680ff)))))))) (q (q (q (q (q (q (q (w 0x126425587ce812b 0x2ae2118a328147 0x2b6a051c0a31a09 0x3ae40587a9081e) (w 0x23b42a4840f07dd 0x202c07587a9075e 0x86a075c815101e 0x6643df40fd974a)) (q (w 0x4e60ce87be820b 0x1efa0a0c1db0f7d 0x24c3df415b842a 0x6160c987be8127) (w 0x68a0c5c9450f7d 0x1ce43df41938406 0x6763b287be8333 0x274a0d0c2031671))) (q (q (w 0x80c61841a38406 0x6a61018c3e834b 0x1efa0dcccc90f7d 0x332c3df41bb993e) (w 0x6fe60087be837b 0x35d20e0c2031701 0x80c51e41d18406 0x7d610188cc83b7)) (q (w 0x1d320fcc8c10f7d 0x23943df41ff8406 0x85667987be8403 0x1efa10bc3830f7d) (w 0x1c9c3df421d9582 0x8961018a9c843f 0x24da113c20314d1 0x358c3df422d8406)))) (q (q (q (w 0x8ee5d187be846b 0x1efa120c9430f7d 0x335c3df42439aa6 0x7de10181f6848b) (w 0x1efa101cebb0f7d 0x238c3df424d92b2 0x96668b87be849f 0x1efa12dc4650f7d)) (q (w 0x27c3df41d783ae 0x98645187be813f 0x1efa132cbf90f7d 0x2b43df40918122) (w 0x32606487be815b 0x1efa13ecb6d0f7d 0xcbc3e441c5838a 0xa6e001804884ff))) (q (q (w 0x39d2152c0030f89 0x2e3c3a287190026 0x28e4235868a859f 0x2d740cf42d38762) (w 0x142c3c0881e833f 0x5a4597828e85bf 0x2d2426f836e85cf 0xbbe0018821103e)) (q (w 0x4dc5198b6715a5 0xbce11885c485e3 0xc40480891021 0x208217bc00310ba) (w 0x1040ee42df85be 0x1dfc38986a31152 0xbe60018eac83bb 0x1ea417dc3731c15))))) (q (q (q (q (w 0x204436a8e090386 0xc4098809102a 0x1f32187c78f0ec6 0x229c58187cf0306) (w 0x1d8c376823d0b4e 0xc3c3e887c50f1e 0xb4401741838006 0x209440d85a703ba)) (q (w 0x1d8c39d88231042 0x115c69e41dd8f1e 0x2c0c09485e30756 0x21444178ed515d2) (w 0xa6409d80a51116 0x94425f894b0eba 0x77414d87990ee2 0x20ba052c00305ee))) (q (q (w 0x2240748851089a 0x77405287c90006 0x296001818305ee 0x60c17b801105dd) (w 0x2652008c003014a 0x6ac51089250216 0x1b640748745142e 0x180c128827f0d46)) (q (w 0x252c3ae85fb05ea 0x14fc2f1842f0bbe 0x9fc12887990ee2 0xc2aa8010814b) (w 0x4a618d8d888023 0x1f2209dc53f10ad 0xbd430180cb059e 0x1d7435186d91152)))) (q (q (q (w 0x1e643b885df1296 0x1bb4001823d04a2 0x1f3c3e8853f0f1e 0x463e182a50022) (w 0x1f520c1ce670f69 0x6ae3c786ed0c3a 0x209440d8409103d 0x3ab402441dd9046)) (q (w 0x1f3a177c003059f 0x4600887c3014a 0x36450e85bd19e1 0xa6441188251396) (w 0x1a8c36080031012 0x252c3ae87990e9e 0xfec40540a58022 0xd741d383ed00e2))) (q (q (w 0x61c4c989ff0fc2 0x1b04409898d102a 0x1d743cc874f0d46 0x5b405280111296) (w 0x462008c011014a 0x2e3c38c810b0026 0x40a009c74501d2 0x12643e687d106e6)) (q (w 0x1f32052c4ab124e 0x1cec05280030112 0x22600882a50f1e 0x224009c0130f91) (w 0x151c35186d91152 0x4a044c0110f86 0xc3e180890196 0x1b6445480110a8e)))))) (q (q (q (q (q (w 0xbbc0d380118d46 0x4b43e140118022 0x1ba008c0110027 0x14d2044c5a7063a) (w 0xc3447840a588da 0xa643c786ed0f8a 0x1554065c0030f86 0x185c23141038006)) (q (w 0x44096c7d10233 0x69c15287c30206 0xa9409680ca8207 0x40a008c0110f86) (w 0x22aa008c01105de 0x6aa065c1c70446 0xc3e187c50626 0x22a4039886e8207))) (q (q (w 0x26fc5a540738d46 0x346c73f81c3025b 0x70c68d8e7e85eb 0x1f0c12882a515de) (w 0xbde08180110532 0x22b455d831b07b1 0x1e643a7878f0dda 0xc561628e9e861b)) (q (w 0x61c065830d0582 0xc404898d1026 0x1a8c36080110b76 0x1f12195c7990e9e) (w 0x185c17b832b02da 0x40e0d380030206 0xf443f484f90a09 0x40c001829b154e)))) (q (q (q (w 0x54415286a30cfa 0x4c3e1825105ee 0x346c1a08e7e8027 0xd745b185d08207) (w 0x4c083416d87fe 0x23c4189829d021e 0x1f0c152878f0dda 0x4a083c1a70027)) (q (w 0x42009c10705de 0x4614d8013073e 0xa6a009c3b907f9 0x443e04107873e) (w 0x2d241c283a8821f 0x9460018809103e 0x1c41b982690f11 0x1aa40098b42853b))) (q (q (w 0xa6c031800f0016 0x2ed217bc63d021e 0x9622186a9004a 0x2c012829d103d) (w 0x52c28480df01f2 0xdcc04988bf04d2 0x18c00182f700e2 0x43c18786a31152)) (q (w 0x272c4ff42f78536 0x7840bc8a768657 0x1bb447882bf1c16 0x3c3e8832b0f1e) (w 0x18f44a5875d0006 0x43c18783fd074e 0x13b449841e18536 0xcb619587ab076e))))) (q (q (q (q (w 0x60c2d382d100b9 0x1cec543870d065a 0x252c3ae878f0ec6 0x22a40a5810b04d2) (w 0xdcc28487d10d46 0xbdc3e481e100e2 0x17618783e50006 0x42e00182511041)) (q (w 0x1e043b080f70391 0x204440785a709be 0x1e143b188151026 0x75c11d41c98f1e) (w 0x78670487b083af 0x183405881d70015 0x1742a180631222 0x212211dc10f0536))) (q (q (w 0x9243e4846310fe 0x244411d81c90216 0x17614d805d0c2e 0xb8c0e282bf08e5) (w 0x25c13e83730126 0xa6c02e810f00c6 0x17413e810e8477 0x37c04f86a28493)) (q (w 0x9240df826b13fa 0x1740878b210476 0x251c345405d834e 0xc5a11dc4b11372) (w 0x1f0c0388003053a 0x3b422183b08493 0xff42c582b284a3 0xefa134c05d0c7a)))) (q (q (q (w 0x202440987a91336 0xa763cc874f0006 0xa940c185b9077d 0x237c37a874f053a) (w 0x94453d86a30f32 0xdcc31e87d1037e 0x43c02e829b04d2 0xd6c02a81228307)) (q (w 0x27e4011800b0a66 0x60c5de84b10162 0x8e02e829b021e 0x75c02acd4d07fd) (w 0x24443068bbd0046 0x43c0c1829b0a86 0xb3c0c189110492 0x14e2011c05d0006))) (q (q (w 0x7143158bf302d2 0x9f46cb83730126 0x43c5de80030a8a 0x8c02e829b003a) (w 0x7406486a2803b 0x760878bbd0046 0x7600e82ef00b9 0x4dc5a1894706b5)) (q (w 0x2c62f8abd0047 0x7414d863d001e 0x18f4009810f177a 0x45427e80d48027) (w 0x3c514405d86ae 0x1dfa064c10f0c7a 0x5bc02e87c30cfe 0x1760078003174e))))))) (q (q (q (q (q (q (w 0x394c5a0825f02f5 0xdcc064805d06b2 0x18f4056801300e2 0x3f4087801d0536) (w 0x4e00e829b0c7a 0x17602a80b10015 0x9ac1a9843f01e5 0x1740df8911008e)) (q (w 0x18c488804703ae 0x43c00e80130536 0x1552009c01d020e 0x176001801d9d5a) (w 0x1ef2009c0130536 0xc4e140ad92a2 0x3262e980128163 0x1a5a06ac1cd0599))) (q (q (w 0x4563d480f38fd2 0x8c41068add10d6 0x43c0018809102a 0x2f7a091c0130536) (w 0x4c0018195022a 0xb8a08ac8150536 0xc40a8bdf01e6 0x5be14d810f0026)) (q (w 0xc41180b10da9 0x156a0c1c7d10026 0x2df443b86d5015e 0x1d3c409898d0016) (w 0x2ca45ef827b0f32 0x60c0098b5d0026 0x43c14d80630fa2 0x104461041bf801e)))) (q (q (q (w 0x137c0e3876901ee 0x26a45ef827b10ee 0x218440786d50b4e 0x67c40a8813131a) (w 0x1e6431c87630e9e 0x42c00980030f1e 0x2d240fd41bf837e 0x4c00880031012)) (q (w 0xa6c30b81c8838b 0x4c48881c5033e 0x9ec044419f837e 0xe340a2895a8113) (w 0x8c40448b28837f 0x151c30b88150cc2 0x4c3c787630dda 0x67c15280c90536))) (q (q (w 0x15c60a40c9821e 0x2d740c1405787fe 0x3243e881230026 0x1a5c2af87da8247) (w 0x2c43f787ab0fd2 0x1a8c36080031012 0x5ba058c29b0026 0x1bb40588231035a)) (q (w 0x4c3e881230f1e 0x2c441241238192 0x452058c0c90006 0x2c4064801316ba) (w 0x4c00880b105b6 0xbe40d380b18246 0x28da058c0b10536 0x942c385a512fa))))) (q (q (q (q (w 0x37c07c85d10b9e 0x2ecc03888bf0296 0x204c408898d0016 0x3c058810f00c6) (w 0x243c00181b70eba 0xa6c3cc874f0efe 0x3a1c2348e48804b 0x2fd45168bed0fe2)) (q (w 0x2bc0f688a70626 0x940e687c50016 0xa6c08780630006 0x2a6a012c00f0026) (w 0x1c5c37d84550c02 0x137c1c983c90842 0x203c0ca87810ec2 0x4c1f28811131a))) (q (q (w 0x4b425c40c98eba 0x6dc0648115839a 0x42c05885bb0006 0x2c40838013004a) (w 0x10ec1568492804b 0x182c632863116f2 0x12640bd8b411916 0x18c2e887610b12)) (q (w 0x2c4488880f008e 0x94408829b021e 0x71406a86a28193 0x9448880118022) (w 0x2c41cf80c90026 0x13ac10d40258536 0x3561cf80c99932 0x268c188893b0fb1)))) (q (q (q (w 0x17440ca85870f52 0x2c401288091026 0x42e00980030536 0x9406a81150549) (w 0x42c009829b0162 0x356058829b073e 0x1f8c55f84b50a51 0x5ec4d18b411afa)) (q (w 0x6542c485870f52 0x202408780470ba2 0xa6c07e880f0006 0x2c400980d5004a) (w 0x11c0088012808f 0x2c4012829b01fa 0x2c414d839f01aa 0xa92008c29b00ba))) (q (q (w 0x44001810f0066 0x9600887c68027 0x1f1a019c3190025 0x1ed2023c6931912) (w 0x2eec15d405d8982 0x16e431a40b18006 0x2c406f8af70932 0x22542a6817d0ace)) (q (w 0x1fa429f802506ca 0x1a8c37a864f1126 0x17bc3d640d5821e 0x5f42dc82ba81fb) (w 0x4407e8365112a 0x23ca085c6a30dea 0x37c57b84991416 0x15342b380130216)))))) (q (q (q (q (q (w 0xd9432788930a7e 0x21a085c01101fa 0x5f408580b101be 0x35407e8365112a) (w 0xcc3e482a50f86 0x4c14d8011021e 0x165c37840878f9e 0x2c600987e91b9e)) (q (w 0x2444043c0870fa1 0x4403d8a3a81ab 0x1ee06a80870026 0x21f43f1840507ed) (w 0x202c40787e9075e 0x1cc432787110022 0x35405840fd8efe 0x1f2415280fd021e))) (q (q (w 0x4c06a829b00f6 0x1ec23180ea80f7 0x193c388875f054a 0xa6c30b80d50022) (w 0x12203dc7d1010e 0x215c41188130232 0x126043800300f6 0x3ca03dcb5d0f85)) (q (w 0x23d2043c0130006 0xafc48e863513ba 0x8fc4f38abb0ace 0x25c008880b0f52) (w 0x21c189864f12a6 0xa6c3c786ed0cc2 0x1f44024810f012e 0x12403d82a48093)))) (q (q (q (w 0x2142f840498fa2 0xc2aa804880f7 0x12414d8003083e 0x1240018aa6810f) (w 0x9341324049810e 0x17941004087819a 0x224c3e785d106ca 0x1243e480250c9e)) (q (w 0x1fa401440258066 0x243c042807b1612 0xa943e187c7060a 0x4c14d80110006) (w 0x740248107004a 0x24a2001c0030536 0x1c944254011881a 0xbb400140138efe))) (q (q (w 0xa631d8002804b 0x20c2019c6d510b5 0x1ee36a80498fea 0x39442b183e701f5) (w 0x2014419813b04aa 0x22a43c7873b00f6 0xcc42f407b8d46 0x213c4458b4a8067)) (q (w 0x3566c080508163 0x22fc05987010d69 0x79c6c680710296 0x290c20d817d0036) (w 0x1d8c29f856900a2 0x224c35188a90f1e 0x1ec02480250c9e 0x265c2528ad68037))))) (q (q (q (q (w 0x28540af85710496 0x4ec5488a0f00ce 0x6c402883310ae 0x224c3c787850e76) (w 0x6e3cc87710c9e 0xa024c25d0005 0xc8400140eb84c6 0x3ee193800281e7)) (q (w 0xa07ec11f0005 0x45c00141078236 0x43e18380028217 0xa08ac3250005) (w 0xc2400141138226 0x4660128256822f 0xa08dc02503a5 0xc04001411f998a))) (q (q (w 0x4b60ea80028247 0xa0a0c1410005 0xc0c001415f8646 0x60e133800282df) (w 0xa0cfc2ff0005 0x62c00141a78652 0x6b641380028317 0xa0e2cb710005)) (q (w 0x9435a41c997ae 0x74e5b08002839b 0xa0dcc1b90005 0x330400141d59922) (w 0x7b664d800283af 0xa0fdc0251609 0x6f4001420199b2 0x8365b58002837b)))) (q (q (q (w 0x2d6a0e8c1d10005 0x36a4001421b804a 0x8ce11980028493 0xa088c0250221) (w 0x65c001411d823a 0x9364748002832f 0xa128cbe50005 0x7d4001425795b2)) (q (w 0x9763b3800283eb 0xa11ac2350005 0x7f400142639bca 0x17e02f800283fb) (w 0xa132ca7f0005 0x945d742418482 0x23e047800284cf 0xa134c6910005))) (q (q (w 0x96c001424f849e 0x9ae43c800284b7 0xa13ec6570005 0x284001429b9236) (w 0x28601281ea8007 0x178a012c0250251 0x38405a80b71986 0x7ae03888588253)) (q (w 0x52a14ec0370aa9 0x1a8c45482a580e2 0x2eb40fe42ad9b1a 0x28ac0fe42b385ba) (w 0x216c5a288368577 0x1f242f487fd0942 0x330c6c585dc859b 0xb4629f885a859f))))))))) (q (q (q (q (q (q (q (q (w 0x22f216dc27d0aa9 0x35ac1014037806e 0x2c5c4d8420394ca 0x232475e802d1846) (w 0x32dc374402d800e 0x1e14185811505bb 0x1b5405142e38f1e 0x105430e880485db)) (q (w 0x144465880285df 0xbe67728b1085ef 0x27bc176c2ed0fa1 0xd1c0e18033057e) (w 0x211c2d384c285ff 0x3af40be80510603 0x1e1446282f906e6 0x12941e48aa28607))) (q (q (w 0x4ec3c0824b0c42 0x283c16c8a91097a 0x1de442b8849100a 0x1dc4327875f0f1e) (w 0x1a8c37a82ef0f32 0xc1e36a8802860b 0x1f1401983030609 0x224c3c7812305fe)) (q (w 0x70c05880290c9e 0x22f408a834485ff 0xafc1ae83ff06e6 0x1ef425089ef0b46) (w 0x54413f81570066 0xa43bf872505fe 0x2d4217fc1c30162 0x58454543038b4e)))) (q (q (q (w 0x1ef41318a8a8613 0x1e3c39d807b04c7 0x3bf4009407b8066 0x9fc16684a10856) (w 0x1c94019807b065e 0xc1203dc0b10efe 0x193c3af81dd0b4e 0x574166c0ff0066)) (q (w 0x2c417f807b03ba 0xa4327875f0386 0x35606a830080f7 0x39ac123830b022d) (w 0x3544248a0f1522 0x1e643b887d50f9a 0x1e3c3c2864f1126 0xc06184834a85ff))) (q (q (w 0x1e3c39d801b04c5 0x360417b401b8faa 0xa403d82fe84c7 0x1e043ff407b823e) (w 0x19ec41b42f79a3a 0x1dec3e342ff8e96 0x9fc19787cf1bb6 0x8e60e18238860b)) (q (w 0x1c1a184c10f00f5 0x154c3b080e508aa 0x1c642b785dd0542 0x2a4409d896714ce) (w 0x215c4248805141e 0x22a41f280f901aa 0x1e3c3bc87d50d46 0x1e643b8864f1126))))) (q (q (q (q (w 0x47c014807b0612 0x23f407481de81ab 0x1ef2187c7c104fe 0x55c0a8830f04d6) (w 0x47c3ea827f0942 0x1fea06ac02901aa 0x55e40187ff024e 0x215c42481271065)) (q (w 0x354184801a824f 0x7a4331401b8052 0xec09481cd03ce 0x7744b3814b01ca) (w 0x1dc400d82f7059a 0x1e6437a88a90ebe 0x3e401486a30c9e 0x6e08f80d500f6))) (q (q (w 0x1ee41686e31091 0xc143ea41cd8856 0x35400d877f0e4a 0x35e477e401b8f9a) (w 0x1f243bf89670e62 0x1c4101805481ab 0x80e35188a9171e 0x19cc5338e4d0f71)) (q (w 0x38c07388051966 0x1c640a5803d1dfa 0x22a43e480d50292 0x3563c7873b0d46) (w 0x22a4205831f0cbd 0x1c4c3c7873b0d46 0x394408841498efe 0x1ec405980e5083a)))) (q (q (q (w 0x1c41b9814b117e 0x27fc0e180431c16 0x2124423853f0daa 0x1d7c35188a90ffe) (w 0x126439e40438c9e 0x169c3b084df143e 0x296a088c9b90086 0x3974027826b8ea6)) (q (w 0x19941ae826a859b 0x22fc03886f707fe 0x1e043b08393059a 0x44442b88050276) (w 0xf9430b8109021a 0xe14021864f1126 0xeb45e641118086 0x127c24d82790232))) (q (q (w 0x171c63489ff0bba 0x80c08488051986 0x1f2406a84f30856 0x62c1f280430222) (w 0x1e643b8864f0ebe 0x10e08f801b0052 0x46a06ac2710141 0x3dc0f3869b0d66)) (q (w 0x1b542d38ec709d2 0x211c033802f0082 0x1a8c454882d1092 0x1c4c3c787630e76) (w 0x3c845a640418efe 0x44420581268223 0x80e2b68960824f 0x7a414086010436)))))) (q (q (q (q (q (w 0x3c842f38a1f0a7e 0x1e140a484111062 0x1e0432788930f1e 0x28210dc10d09be) (w 0x86c09d8833029e 0x11dc1c28109021a 0x193c3af86a31152 0x12141f38b9a84d7)) (q (w 0x2e3c084810d098e 0x1f24469842b01d2 0x328c1c9812704d6 0x4c4020878109be) (w 0x1cec39287310ebe 0x1dfc32782f71152 0x50a086c6a30f1e 0xbc03385a701ee))) (q (q (w 0x185c41688470cbe 0x1e3c3b184770e76 0x104479089aa824f 0x137c1c9840b0263) (w 0x1f44093893d0f02 0x1e3c3c2873b0c2e 0x50e21b882c824f 0x5243c084df0261)) (q (w 0x253a098c78f0f0a 0x53c55884df084a 0x127c0a181311066 0x3a45c787d30072) (w 0x1cec09387c90e32 0xbdc351878f1152 0xa4021810d0c2e 0x1f3400d829d0036)))) (q (q (q (w 0x45416e87d48037 0x1e143ca83470616 0x159c59a40398f1e 0x1f14021c2c70ba2) (w 0xe43ea878f0ef2 0x87c2e8410d84b6 0xa4086801a824f 0x2fa432e8674821b)) (q (w 0x129c25287030dea 0x104c35187f90b5e 0xe426187610f02 0x43440387ff0f4e) (w 0xa400d825b0122 0x7241a3410d823e 0x432098cd1b1422 0x40e3e6801b0206))) (q (q (w 0x40c0a8827d1179 0x2a22081c01b0122 0x187429f82550ae2 0x1ffc416884d108e) (w 0x1e3c39d86a30dea 0x10a086c64f1126 0x282021c78f0ef2 0x253c0a781ef0862)) (q (w 0x10c53c883705a2 0x193c3af86a31152 0x1adc08d4043821a 0x7bc12a81f303d2) (w 0x201c3fd8d8b02ae 0xe43e2810d0086 0x1cec35188a904b6 0x6c327875f0f1e))))) (q (q (q (q (w 0x1f3408f81030052 0x185c17887c88073 0x19ca021c499023e 0x393438081090dee) (w 0xf2402188d3171e 0x14fc3b087810726 0x1cc435188a91062 0x1f2c327875f0efe)) (q (w 0x10a44a74043823e 0x4243398703021b 0x137c3c08407135e 0x10c0f78ab1029e) (w 0x1e3c39d86a31152 0x200a021c7cb023e 0x10e08f804305ea 0x7bc0a78dd901a9))) (q (q (w 0x2004422882f1daa 0x193c454875f0086 0xa401c811f0d46 0xb6a01cc1030036) (w 0x6e00d803902a2 0x276201ccbbd00d9 0x16b4529404386ba 0x46436586ff09ca)) (q (w 0x177c2b784290862 0xa642fd8be913ca 0x1e3c3bc86a30dea 0x1e643b8864f1126) (w 0x208476a8845109e 0x224413f406d8002 0x211442a8ed500da 0xe600d80290072)))) (q (q (q (w 0x20b43d880111071 0x206c136882a8023 0x1c0c220810c80db 0x285413886730cca) (w 0x1b41d78ab103de 0x1cec35188a90022 0x1401640118f1e 0x21c0068011005b)) (q (w 0x2a006c001019a 0x22f400640118226 0x401487d5010e 0x289a006c0390036) (w 0x7bc050808306d2 0x20bc1e5827f04e2 0x211442a8ed51bb2 0x22a43af800d109e))) (q (q (w 0xa401c86a30c9e 0x10c6c6400d823e 0xdcc1d381c30802 0x14fc0f089ff0daa) (w 0x22fa01cc847103e 0x5f406f8895159a 0x83416b81fd056e 0xacc1b9819702f6)) (q (w 0x9430082028087 0xed41d684170f56 0x38d436a86c715e6 0x1cec26f89ff0f02) (w 0x1d7c449878f0f0a 0x10c036c53f0c9e 0x20e1f2800108ee 0xdcc02a81411c15))))))) (q (q (q (q (q (q (w 0x3e408b408780c6 0x27c406ac1c30616 0x137c36a86c7048e 0x21c0368c690856) (w 0x1e643b883e50106 0x1d8c327875f0072 0x1b600087d10f1e 0x1804067806f1575)) (q (w 0x1b1c5798beb063a 0x208c26f87810b4e 0x1e143af803900da 0x1e3c32786f50ec6) (w 0x1f4430b80010d46 0xcbc04388bc8073 0xac705406d8002 0x1e1a015c3730b9e))) (q (q (w 0x1be159825f128e 0x97c01181e502f5 0x24c70540838566 0x20c067c00b049e) (w 0xb5c0fe408380c6 0xacc096815b02f6 0x42629f8bb28207 0x1742086c0830071)) (q (w 0x37c15e817d050a 0xa6c08dc071117e 0xe403181090126 0x2a1a0a1c64f1126) (w 0x2ae47268cad028a 0x1e04209842b12b6 0x1ed441e84df0ec2 0x22a43988143108e)))) (q (q (q (w 0xac1f286a30efe 0x34036810d0072 0x9201cc0290036 0x8fc1cc886b10ee) (w 0x1f44058864f1126 0x3b5403980011042 0x46c02a4025909e 0x31a412380cf0012)) (q (w 0x1ecc01280831076 0x21143cc87710086 0x18c0368039109e 0x9600d800d0052) (w 0xe0968003049d 0x4441c280f70435 0x1e3c3b184771e42 0x193c3af853f11da))) (q (q (w 0x5240c640398082 0xe602080391062 0x91c2f380d50991 0x20ac41a83c10222) (w 0x9c400a86648087 0x7bc01786bb0a46 0x102c32f83af0a02 0x1c4c39887710086)) (q (w 0x104454873b0f0a 0x1e3c3bf87990072 0x9401487d10d46 0x1a44f583e2802b) (w 0x97c011817b0b6a 0x1ec412083c50016 0xb4159882d025e 0x46c1578ebc8047))))) (q (q (q (q (w 0x1254519805f03b2 0x20c43b0849900de 0x8c0168137070e 0x14fc57080a0805b) (w 0x1264055402f875e 0xb41d7876113ea 0xf7a011c1370046 0x14fc033836516aa)) (q (w 0x1cec41688471072 0xb632788930f1e 0x9c4017835f1079 0xb43e381ef075e) (w 0x22a4389875f0046 0x185c351877f0c9e 0x3401480150b76 0x1e6a006c0250036))) (q (q (w 0x22c41b2842b075e 0x5613f851711fa 0x1d7c011c1ef005d 0x9c4327890f0e26) (w 0x21146ec882f0efe 0x9400a800d109e 0x47c00d80010052 0x561778134801b)) (q (w 0x1c400dcddb117d 0x200c49f8806804b 0xe657e87ca805b 0x313c29989c507f9) (w 0x10e36a88468083 0x40402fc21912cd 0xb3a033c2e50f7a 0x1542158071171e)))) (q (q (q (w 0x1dc43bf890f0f92 0xe6402e40698f32 0xb402882c7163a 0x336c32788930f8a) (w 0x5400683ff06ba 0x70c3c786ed0066 0x1c432a814c805b 0x243c0338307005a)) (q (w 0x343e880430efe 0x1c457e402d8386 0x10c016806880bb 0xa40a081c30fa2) (w 0x1f246ed8692805b 0xffc1ae837f00cf 0x1dfc392802d14ca 0x1f5a016c3410052))) (q (q (w 0x10c42440698caa 0x262c730826e8087 0x9c1af87c880db 0x1be0e181110086) (w 0x243c0a6803900d1 0x842e740398efe 0x34014802d00de 0xd340b280388043)) (q (w 0x382c0388e7f0376 0xa40068021005b 0x2a4413187c48073 0x541858117048e) (w 0x1b643c786ed0faa 0x1dc432788930d46 0x49c01c80210f32 0x195447b40158042)))))) (q (q (q (q (q (w 0x5408f4021902e 0xe61838804802b 0x2012034c6d50f69 0x32037c807082a) (w 0x5600a80f900be 0x1f2a02fc8b50909 0x9fc07485390a76 0x5401487c102a2)) (q (w 0x54425d4015801a 0x5408f4073865e 0x20e0a88e6e802b 0xdea050c107133d) (w 0x1f92055c12d04d2 0x259c77481010daa 0x4c402180390caa 0x70c09680ab02ca))) (q (q (w 0x382a06ac015001a 0x354016410780e2 0xb608f800d0052 0x6c074807100bd) (w 0x1c9402180390856 0x28ea02fc7c90efe 0x35625889b90266 0x5401481c300be)) (q (w 0x37c169405f801a 0x6c45f84b11372 0x17c7058071021b 0x17e0148015001a) (w 0xd5c4ef839d11fd 0x46e2588b991476 0x49e021835f0221 0x1f2400d8071111e)))) (q (q (q (w 0x3400a805f0236 0xb9c2f5405f8052 0x24401684b11476 0x17c00a800d1a36) (w 0x28dc0a983c2805b 0x46e275853319f2 0x1f2400d8acd0eed 0xa408d87c10932)) (q (w 0x17c00680150316 0x13ac5cc402d805a 0x514023412f8962 0x1dfc39283f90036) (w 0xb400a812f0f92 0xb6006805f0052 0x47a023caf31dd1 0x54429c402d805a))) (q (q (w 0x4be006802d00bf 0x376c0098a4d161d 0x4bc014849911be 0x9fc0a8800d002a) (w 0x4e08f802d065e 0x1f5200ac9fb0f79 0x2cc43ed402d882a 0x3af2097c81b103e)) (q (w 0xa6c15a413180e2 0xafc0bd818b175a 0x3ec0d3813513d2 0x47c5de80010616) (w 0x10406980d08267 0x28d45d6815b05d6 0x410e825d01da 0x93c0a0800d023e))))) (q (q (q (q (w 0x74a069c013177a 0x1c40ad814d01be 0x5bc12780d300aa 0x1dfc48780290282) (w 0x1f3a069c013177a 0x172c3e487cb18d2 0x4cc0698117048e 0x1dc4014800d0a42)) (q (w 0x34e009811f0f32 0x1045d68de101a1 0x346406f821d04ba 0x404038896700aa) (w 0x5bc127804315fa 0x340e1812d0282 0x34c3de8029177a 0x382a020c013023e))) (q (q (w 0x34e15f82b7088e 0x45c185813513d2 0x1dfc487811f0002 0x3b40c5829a81db) (w 0x1060098bbd0082 0x93c081823b00a9 0x47c5de800d0282 0x35408f40ed8026)) (q (w 0x37425a80a481ab 0x5a400582d7199e 0x1c40a680df046a 0x1dfc4878bbd00aa) (w 0x3b408b8251023e 0xa400680d5010e 0x4c00080410566 0xaac51540558316)))) (q (q (q (w 0x3b402a81830486 0xa4009811f0082 0x10475680728083 0x4c000800d0052) (w 0x8740ad83708083 0x4c5de81410536 0x322c0098bbd0a96 0x7e42c985d080ab)) (q (w 0x156009802900aa 0x12c44dc89d10bd5 0x34064802b0002 0x2afa015c013023e) (w 0x34064811b096e 0x317c0cc4087823e 0x15401580870126 0x1eba015c0130082))) (q (q (w 0x103c28d40418742 0xc0c08f405580f2 0xaf406f809e80f3 0x24e082800a810f) (w 0x70c08f80790221 0x1e601587d10052 0x944705805d0f79 0xad202ec087175a)) (q (w 0x69c0bd8bad037a 0x1740aa87bd01f6 0x1d7c0ee86a3022e 0x176000811f0c9e) (w 0x9046a781050535 0x91c41a80550082 0x1dc42e5807b00ba 0x47c32787991126)))))))) (q (q (q (q (q (q (w 0x34290802900f2 0x15600987d10056 0x10c13f80231079 0x243c389875f024e) (w 0x4443bf864f0052 0x5ec057811f04be 0xacc0e1812d0006 0xa4c4f040038026)) (q (w 0x27a404382bf19be 0x1ef2011c30b0d46 0x56425b87a11346 0x176006805f02aa) (w 0x8e08f8023022d 0x8c15d82ab1a9d 0x193c3af81dd00ba 0x154001811f0052))) (q (q (w 0xe01580130002 0xa42e785a501fd 0xac001811f0386 0x7bc138802e8047) (w 0x208c40d881f075e 0x1d7c3bf8713121e 0x1364529402f8c9e 0x169444483570a3a)) (q (w 0x1f540fc85cf12c6 0x34001811f0046 0x34c45640238026 0x1a8c017890f0dea) (w 0xac08b830b0efe 0xa408f80010106 0xc1a08013001a 0xd6c63585328057)))) (q (q (q (w 0x2c02285b511be 0x4141558ba51c16 0x60c6a7820d033e 0xacc1a0802b0092) (w 0x4c00680030046 0x382a011c10f0007 0x1dfc487802b854a 0xaf45b481b8805f)) (q (w 0xc07c802e808b 0xe0202ac023005f 0x2ef402a80530022 0xaa008c0130006) (w 0x24c022402b81f2 0x5543de81130216 0xa400881dd00aa 0x193c3af80030002))) (q (q (w 0x14c14d40118026 0x4c0088003177a 0x14e08282ac808b 0x29c403d8b3111b1) (w 0xa6c07e810b0f7a 0x3e44b380df00a6 0x224c3bf87310046 0x11400181830c9e)) (q (w 0xfc2029c0130022 0x9fc05081cd12fe 0x91c0228053065e 0x1e6444987710022) (w 0x4c000800d0c9e 0xba001c11f0006 0x3401180030106 0x3475680548007))))) (q (q (q (q (w 0xe00180130002 0x5ec5c781850261 0xc2c09680f300de 0xffc1ae8066801b) (w 0xd1a008c5450e82 0x34008815b0b22 0x1d043e4890f0e4a 0x240a006c77f0a8a)) (q (w 0x168c5af87fd0856 0x463bf87250f92 0xd741ff815b0ac9 0xa42a287410022) (w 0xa400640138006 0x3284153400d8006 0x1f046ed881700ce 0x1dfc35187250db2))) (q (q (w 0xa42a280030e82 0xa4039400d801a 0x3608f8013001a 0x151400184d3049d) (w 0xa417187d48027 0x32dc4a040238f9a 0x1f3401180290602 0x8e006877f11ce)) (q (w 0x9640be8ac5054d 0x1a8c36c88bf00e2 0x8c09187c10caa 0xb2011c0030a8a) (w 0x5443e8834b0616 0x1dcc42640238046 0x27a430e8dc505b2 0xb617b86a30dea)))) (q (q (q (w 0x1c43108b3304c9 0xc10082590ace 0x3c2419b402f8052 0xbc0c2817b04e6) (w 0x12944d0889b06ba 0x8f40a3852f0932 0x1dfc38985450006 0x1e3c3bc86a30dea)) (q (w 0xbe54f82c70052 0x7bc0a7867304a9 0x243c01788491066 0xbe014877f11ce) (w 0x217c41b8a8f1099 0xbdc3e4802d005e 0xa416f823900fe 0x1dfc473812d0006))) (q (q (w 0x8c00980af001a 0x206c4c8881e805b 0x1eb44c887b0805f 0x1142608014808b) (w 0x1bd401782c70732 0x1e4464e40158d46 0xbfc16380150f92 0x1f4401487c1005e)) (q (w 0x15140e18003005a 0x193c3af86a30db2 0x8c0098007001a 0xbfc0be8dc2802b) (w 0x1f440148c9d005e 0x54197827f0f82 0x1d7c00980070046 0x1514351864f0db2)))))) (w 0x47c00681c30006 0x1b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,1884206),(6,1117024661198430254),(7,14698537099),(8,74961665939354409436602438),(13,117659958247438),(14,16711680033),(15,13423141001),(16,9150598476041426493490),(18,117659959156768),(19,1843415),(20,219),(21,1288122962318573600),(24,8486484122404553154610),(25,9150666050922397720618),(27,136904231223329),(28,8855473083358156079146),(31,50184320121860138040179832348880232454),(32,916150590515741776064360628240),(33,8855473103149365674026),(35,114856808282415640640978971),(36,12282405043),(37,11437499269896189689875),(38,1013429776818905245),(39,2878016373708214689802),(40,13208413755560453529638),(43,8523350638984000815243),(44,1121523315909517519),(49,136903090692231),(50,66497856833785376934101137),(52,8486150855482237337616),(54,869294795654316147),(55,9150666024533782659126),(58,58490900162348604317835842496829382688),(65,16175079457),(68,911160140858051884759569080368),(70,8265123242996786757658),(71,117661637206151),(72,1085481321864765486),(74,111834788935354930308956210),(75,1499200),(78,284742833499844784083408519190),(81,1117015866782564441),(83,47832447057934),(85,1121502421564260398),(86,11806618830842752262176),(88,8855473106447900606506),(98,105561236906039),(99,15033663521),(101,11142297327020007612461),(102,1035928528602734689),(103,113809252466734),(108,886434588447329560670866243631),(117,12148170899),(121,12953559221),(122,14362787991),(123,13577312604388663763017),(125,12685058205),(127,8486484171882576576554),(129,1121496924005982254),(131,11408883727),(132,13208954238095219122279),(134,41377089716630811137373752759714840590),(135,1400987),(136,8855473096552295809066),(138,12953559197),(139,103366039781530),(140,1378131176279400466),(142,14698111110),(143,114),(144,891425033308082321392344514600),(145,1548459),(146,544751652661609759083127242892),(147,72544035661049633058775082),(148,13651626542522639245331),(149,65894464010804413272228039),(150,11611234350),(151,8043708263224188600346),(154,9150666030031340830780),(156,127004801294382),(157,1080990362124550243),(159,8301552797160063942689),(160,11476754478),(164,4169401059855294529563),(165,157232310468622),(173,94019452526638),(175,12953559213),(182,13208954238095219023910),(183,1466539),(184,111234457600773039487164461),(185,222104838832168),(192,31131758528153741401669642),(200,916177787546131378791088799762),(201,1035920284480225327),(202,35737282281489),(205,8523328055558881411094),(206,103915459821614),(207,1548467),(208,8560329705972183662639),(209,8486326530504804843567),(210,8523413684433464639535),(211,12684992669),(212,69823804979453883109654575),(213,1116928445742768160),(214,105558955417664),(215,136354005983347),(219,3408064),(223,2332729673507765141262236626575370),(224,9187564044321865908271),(226,12953518253),(228,12953559208),(229,4464621029226963197985),(232,846771298080284719),(234,118210788769938),(235,6936795525814429106327),(237,8486331036855090610223),(239,517963990832963606),(241,9187518998981891260583),(245,93461575688207),(246,6936795525814429106322),(250,1035946124077326383),(251,6309439573229223084079),(253,168229104672791),(254,136901547188390),(255,9187564043226314096687),(266,1121523315976249390),(267,1040455773166034990),(272,43433863675930),(274,113810997600303),(275,120408067366959),(277,47832447057946),(278,8486326530504804917295),(281,227),(283,1080899647851200526),(286,11806425149669825126432),(290,127008760717358),(292,846777897297723539),(294,10537361542),(295,94018043166766),(296,12684951709),(299,12953428128),(304,1085476923818205230),(307,1992482575180009390086),(308,136902151151776),(311,819754100241612915),(318,16174817440),(319,704545),(327,9187523502581048852648),(333,100617327558790),(344,508950192964624416),(348,968389382498607239),(358,59485386977857125768589656700469043210),(359,111834788935341736169455670),(360,1117019159479083107),(362,8523413695980551921847),(364,9150666030035837517881),(370,123709488111773),(372,136351858475181),(374,74962256262182513119273002),(377,13577312604388730609711),(380,940900321627265298226121285648),(381,113810863169582),(382,53332421500945),(390,19940691821694616254342440043199905824),(394,487304290122605574295806784790333489512486),(405,109416273042152204662292544),(407,1761313),(413,544998782937825309),(416,1974443),(417,9150666047630171045977),(431,63228026216527),(435,9150621011631817146488),(440,1117025214175764622),(450,968327252305772570),(452,522480784801194034),(454,2332729673507765141262236626665482),(458,36572404331758890657112070),(461,123708950970510),(463,16712081639),(466,981890282352754721),(472,1121520016703504534),(477,508963386433069073),(483,157240296472590),(489,118211392684167),(516,13355960685452182904911),(522,66528171925564),(548,981902380739747955),(551,1013429777086955635),(552,34759827421229969580310534),(563,63228898762790),(570,2957639),(573,127005942538286),(575,544971293066715168),(580,47834259308566),(581,126458401448087),(584,554663031952743786334015193110),(597,127008090284239),(608,123709487816849),(609,544998784078979163),(610,111829881506892948152139803),(612,12765664863547799822362),(614,1558295504352788506),(624,871575679870109442291643645984),(643,463901001343385614),(650,856757874586225719177231654945),(658,103367400765086945106993167),(660,7969961764346053001242),(661,1585320401323098144),(664,3394610782210772672534),(674,1859699),(677,1085493968396411014),(682,15033958433),(685,1918673076490464280591),(689,6577274922),(695,113652235457531251960594505),(696,13208413748962376736809),(701,15053083657681976754216),(706,12987052816778924843040),(711,1080943082922696719),(712,9150666051479267647654),(724,85768014135318),(728,63779258458189),(735,299615645646305169030603210792),(737,1117024664419754081),(738,1657386792527921200),(741,1761376),(755,14020606473185700462652),(761,981904030141407347),(762,616564264862611905651410272407),(763,15100805213),(776,1072111384775679615552410804238),(780,1117015867520909405),(784,1693419988130267192),(788,123151477047328),(790,136902151209141),(802,65893541421349664530628668),(803,208914994790460),(804,34758646685478119228637190),(805,50029926727699),(807,424),(809,59485386977857125768418501220448157702),(810,15099944983),(812,113808983547975),(818,213856219643910),(822,213308745809960),(824,222652312666118),(825,224851335921670),(827,3449143),(836,614090802119094909275252056096),(838,19646963250823611354791942),(839,103372345069028722682322966),(845,213310893555784),(846,34759975013195857113907229),(847,33852284366665173325643792),(848,216057524879400),(849,432),(853,3186983),(862,14020534422193027555388),(864,3547439),(867,7584055356),(868,3186995),(874,63229502742570),(876,3547447),(883,284755528881373901297253875741),(885,932304499312427030),(889,127007485706326),(890,3547457),(891,63228830932999),(896,6576889867),(898,3318087),(903,1085490668451897377),(905,3514703),(908,1288077325875019802),(909,3187027),(914,3514711),(918,27506272499037494252404765),(920,3514715),(922,3209985700643714891790),(927,53332488618016),(928,74962256293718162583183475),(935,3449191),(942,3416427),(943,3481963),(944,53332421574688),(951,3416435),(952,3449203),(959,428),(966,4280162589091381649437),(967,413),(969,72543814300120751295701080),(972,420),(978,12953493537),(1012,136904298438801),(1015,1360149213027319825),(1030,127005002899502),(1035,136352328237113),(1056,136904298733725),(1074,36573216069578322816008206),(1075,9150621011627119288416),(1076,8043748803868984664179),(1077,35738154827808),(1083,1612345298024603689),(1088,10469515297),(1092,1117025214175740104),(1096,544998783407841367),(1097,3481959),(1098,63228831383590),(1099,8855473062466562695215),(1101,9150666051479267770566),(1102,4422102624257213091369524367876211),(1108,3547423),(1109,11142297321521979711530),(1110,1441187618913452064),(1111,11806425149669892284448),(1118,123158188392481),(1119,2147663886),(1123,9596829718),(1127,8855419053355559501905),(1128,14943150779229098213398),(1130,13577348635934796931113),(1132,104580127140965141401460814),(1134,1121502422168215697),(1139,3514721),(1141,869298094323687584),(1145,1121523865061326963),(1151,8043753311868605218931),(1152,3481903),(1156,463901001410535438),(1159,3514655),(1162,1008926173768187931),(1171,127008023109774),(1180,517963990765641781),(1189,416),(1192,11806425149669288181789),(1194,123159933321309),(1197,284757040223115861970487869462),(1199,292764765259038737),(1203,2147696662),(1204,8486484158686758821927),(1210,1918659564040838266886),(1211,1918673076490464280582),(1215,1666398390298755122),(1216,136343804387383),(1218,64685279801646617910739091),(1225,13208332681418425950255),(1228,7464540824947335925644485429248047),(1235,93468220284974),(1236,1657386790648553519),(1238,9187519000082476769395),(1244,9187460451637516640371),(1251,871582331471045670604538036256),(1253,1035933475129811008),(1254,9187577558973267247304),(1261,126447528566823),(1262,119310837670039),(1264,75264487744095128156168307),(1266,63779392733266),(1268,35738154893344),(1270,123709823656081),(1271,66528171720760),(1273,648584874647511056),(1275,2066283061724913516558),(1279,199019188731978),(1282,74961887183172657987985472),(1283,10470162465),(1284,1040449725517127830),(1292,1121523313761656947),(1306,8302016736099458162803),(1312,130307229155533),(1313,13208413754460270772294),(1314,72544035498868367010684970),(1317,26391433527334),(1319,8486322008206566809616),(1326,534855082268526168386226962446),(1327,1121523314097201198),(1328,43433863675926),(1329,1504252308622983182),(1335,108203325485551235314933807),(1342,10551947485560401297437),(1345,119860660633798),(1350,8855473083357954695207),(1352,111834788980404120722473010),(1354,1049465720663236750),(1356,123709823361169),(1363,12886081569),(1365,1117005965138223182),(1367,1013423728565035150),(1371,15975173128199684227086),(1372,517964540790104090),(1373,35737886392352),(1377,1072111387911702669827462397966),(1382,13892116495),(1384,123709353599121),(1386,1666430276203339874),(1391,30830486416546749686562822),(1394,190221619183645),(1398,8043600134497303650358),(1401,208914994831452),(1406,50029926785038),(1407,1745010702),(1408,69823509831548701609443443),(1416,1711434386572714076),(1420,63779392602162),(1424,127005875298350),(1425,66528171753532),(1427,1396163716932059174),(1428,508942495779250208),(1429,950359589014364275),(1430,16175128777),(1432,50033080901658),(1438,1116992767508480032),(1439,1540294300318351379),(1441,136903762043084),(1443,8560329705974532849870),(1445,63229167198250),(1455,9150593986729276547159),(1458,53332488683552),(1463,123159866687693),(1469,292760367212527630),(1470,508942495175147534),(1479,1288077325875019790),(1482,9150566958536456036439),(1483,14020606479782770327612),(1487,123160134090784),(1488,16175128745),(1496,1974377),(1499,1040455772629557383),(1503,1040449725315375251),(1512,4464621008333423632416),(1519,508942496047685664),(1524,1441218405574549536),(1525,14020966698481915174944),(1526,1747432393037717551),(1527,222657211752454),(1528,123709890822301),(1530,1819489987075645487),(1549,118211392708743),(1551,106115221528733),(1553,972895730300936330),(1566,1040455773166624934),(1578,127008760782983),(1581,8486511180284925698087),(1597,8043645160598039691296),(1599,1540279456911474743),(1605,132505782575302),(1610,927847080649941007),(1614,8523413693231168536710),(1622,190221619183627),(1633,1035927977571672118),(1640,136902151053472),(1641,123705796304985),(1649,13577348635934797389872),(1655,131957033476281),(1668,28110587807869520008265734),(1670,101167351849095),(1676,981898531710288010),(1677,16712081577),(1680,927841582420713487),(1684,1612351895497400358),(1690,1950106471165780006),(1701,199019188731946),(1703,11409866798),(1706,9150666051479267508390),(1724,12765664862997775466522),(1728,11408883751),(1733,1116992770998689846),(1734,93469629595694),(1759,1445703312900284454),(1773,14362787863),(1775,118761685925911),(1784,9150454358654328406184),(1785,1396163716999208998),(1786,6125438744705404038538038238920710),(1797,11409670190),(1803,12765664862997775507482),(1838,213858702778378),(1841,12953493683),(1846,891425031574052344718489354278),(1847,16175079584),(1859,222654258888719),(1860,16175046873),(1861,1918673077040220094479),(1863,11142342363015744405542),(1870,113812742193227),(1878,136904298725409),(1879,1504245711217672239),(1886,11141234734),(1898,1035951067315855456),(1908,1080983767806246939),(1921,12027736552154121953286),(1924,3579087224651779645480),(1941,1288079523153321998),(1942,13208386727914703872047),(1957,13824811023),(1972,106115489833105),(1981,1085494518420791503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4d40d582511101 0xc2c406806f0392 0xc0068117023e 0x32009c16f001b) (w 0xba40e2401580da 0x203400a80eb02f6 0x5600680130006 0xa8a011c101103d)) (q (w 0x1b6412387c1102e 0xc6aa817d0d46 0x203400a800d0a8a 0x3608f80130006) (w 0x36fc45640138682 0x30f40ad83fe802b 0x2a5475e402d86fa 0x11623f8644805f))) (q (q (w 0x4ba029caed0ff5 0x2cc2011c7db0046 0x1ffc3eb80558202 0x1543f5405d8ff6) (w 0x206a02ac837109a 0x1f2a02fc81f06be 0x1f1c014806786be 0x9f404188bd0122)) (q (w 0xa036c15104fe 0x11402e40739ef6 0x1cc3ea830b04a2 0x116001880d0392) (w 0x207c0d684e70a61 0x5203cc0290fb6 0x1e4163886503d6 0x362c3c6401581d2)))) (q (q (q (w 0x543fc87ff0fae 0x1f2412887d50052 0xa418581c9008a 0xc006880d022e) (w 0x398c6f840158026 0x4c001880d0392 0x2647448064808b 0x240608e0b0926)) (q (w 0x9bc595817b03ae 0x2082032c003101a 0x1eac40f881b05fa 0x75406f89f680f3) (w 0xb1c705826100e2 0x200417e87a680f7 0x1e403d87fb0ffe 0x843e04079934e))) (q (q (w 0x1eec17e88548043 0x8403c884d106e 0x194075800b134e 0x1cc10b819f048e) (w 0xc00980450052 0x860068545002a 0x1a8c36c8d810545 0x8c02e8055058e)) (q (w 0xa412380730042 0x340098015008a 0x1f0440b87348043 0x382c6a7807102fa) (w 0x5402280210f92 0x47c006806d0026 0x1ffc2738ab8801b 0x32009c7bd0456))))) (q (q (q (q (w 0xac0064015821e 0x863bf890f002a 0x3e4074810715fd 0x8400a87c104fe) (w 0x164423d400d801a 0xc00682331642 0x345908d4f0682 0x17cc4c2400d8006)) (q (w 0x18bc31a8295002b 0x2274147402181d6 0xbc010828d01ea 0x5ec091862d01d6) (w 0xa4016812d042a 0x862a28003001a 0xa5c068860f0891 0x94010402b81d6))) (q (q (w 0x860018545005a 0x125c31380c3052d 0x1f2a016c0eb092a 0x18c43928b6f0d1e) (w 0xa543bf835b1bb6 0x160c016802b01ae 0x151410a817b0aba 0x340918029025a)) (q (w 0x121c068402b8006 0x18bc31a8295168e 0x5ec075802b0ab2 0xc0068545042a) (w 0x23fc07a402b825a 0x183c014855d0c4e 0xc2a2821502f6 0x18d2016c00d025a)))) (q (q (q (w 0xa5c016855913ba 0x48c075802b017e 0xc2a2821502f6 0xae010800d025a) (w 0xb63518d3500a5 0xbe2ae8cef0929 0xbc2ac812b11e5 0xbe4d680d1087a)) (q (w 0x1162ae8cef1845 0xbc02285590be9 0xafc146802d0f92 0x3ac0a0817d0056) (w 0x5ec091862d0052 0x4b40018545042a 0x1f1a015c021001a 0x1dfc38987cb14c6))) (q (q (w 0x159475e835d00e2 0x93c01480210056 0x11a010c0030a8a 0x914001402b8bf2) (w 0x74006402d8a8a 0xb401081510156 0x2c02010c10f001a 0x2cac504402d81e2)) (q (w 0x5ec0d3811703ae 0x382a017c37d14be 0xbc022cddb118e 0xbe0108003001a) (w 0x12ac4aa84990c51 0x114001800d00b2 0xbe0148021005e 0x3402c89550c51)))))) (q (q (q (q (q (w 0x18c424c80150006 0x3ec148828b0526 0x33c01780eb022e 0x560148021001a) (w 0x4f2017c25103d9 0x12640358045973e 0x342498b430962 0x2c9c0294047834e)) (q (w 0x5f435186d900a7 0x30402387c9193a 0x45c0eb82471656 0x2034017817b034e) (w 0xa401080030a8a 0x524774402f802a 0x1c40a58b97122a 0xc2c2f3817b033a))) (q (q (w 0x1e3c3c2877f121e 0x2454046404792aa 0x124c24c852b00ab 0x11c08b81d71656) (w 0xc406802f12aa 0x543bf88e70042 0x377c45f40478052 0xcc40ce8071089e)) (q (w 0x16600684b10392 0x22b461182bf03c5 0x5ec0af80231a9e 0x203418580590012) (w 0x12c435186f50006 0x2cac1d84009801a 0x11c004811703ae 0x540148021001a)))) (q (q (q (w 0x940ce4009805e 0x2034004817b022e 0x14a011c0210006 0x5f40118025848e) (w 0x2436c87c9193a 0xa400185450d46 0x1840224009802a 0x12640058b430962)) (q (w 0xaa2011c00d0c62 0xbe64e817d1bb6 0x1f0435186d90046 0x3ac14382890506) (w 0xc07d8117048e 0x5401080090466 0x12c43c987cc8047 0x2e3c3e440458932))) (q (q (w 0x18c47058071008a 0x243c02e828b0526 0x2d9402a40458efe 0x12c4017404792aa) (w 0xa0c3188499008e 0x11408b82470512 0x8cc02e86a30db2 0xa400a80090046)) (q (w 0x260108003001a 0x2efc0164015849a 0x8c00987c88047 0x3e4001811d002a) (w 0xe1446740138012 0x9c4aa808d0e7e 0x243c38c87c901f2 0x93407c805d0efe))))) (q (q (q (q (w 0x260048013023a 0x4e46c6823318a9 0x3ab44208a068027 0x5600682fb006e) (w 0x5f41288025022d 0x8e13f86a30db2 0xe92012c15104ad 0x8c46c802506be)) (q (w 0x32743bf817b0e62 0x15144068029002a 0x4c004827f065e 0xe92011c0030042) (w 0x93446c8e17004a 0x20343bf817b0e62 0x8c07c811d002a 0x4c004827f065e))) (q (q (w 0x7200ac0030042 0x54006815104d2 0xc01080130012 0xe7c0014009823e) (w 0x353a004c00d0012 0x245908ebd0206 0x2d92001c003001a 0x584058895505da)) (q (w 0xa41a5815102ce 0x163a004c1c30246 0xcc109807705f2 0x1dfc47380b100ea) (w 0x193c480878f0f0a 0x19542d4400d8086 0x10c0a8800d02ca 0x2409180290696)))) (q (q (q (w 0x260e180030072 0x364b4807518b5 0x29142d3802901fd 0x70c00180138222) (w 0xac4e640098012 0x1e3c3c289b90a52 0x1f2453e87bc802b 0x25545b28499002a)) (q (w 0xe40b381610162 0x544021877f121e 0x163c36a8896802b 0x239c00682131496) (w 0x3632789010efe 0x762c7807700d1 0x54400a800d021a 0x70c01481230696))) (q (q (w 0x70c00980090006 0xeec3dd40098006 0xcec424400d90b6 0x4543de87d5082a) (w 0x2c42009c0290616 0x1f541a5816712aa 0x45c1238a911ed2 0x1dc43c787850026)) (q (w 0x32009c0290f32 0x3cac3db4015882a 0x542c788490043 0xc2c08a806f0f7a) (w 0x266200ac77f121e 0x124c76a84990ec2 0xc413f87c905ca 0x1dc43c787630bbe))))))) (q (q (q (q (q (q (w 0x362a011c0030f32 0x172a006c5fb001a 0x1f24249849909c2 0x34018802304fe) (w 0x75c1238b2b1522 0xa40098015022e 0x1dc43bf88e70012 0x72006c0030f32)) (q (w 0x1f0400d82a90416 0x59c35e40139bb6 0x454185817b19a2 0xd1a00ac7d102be) (w 0x276c151401b85c2 0x1b9a00ec7990cee 0x169c579860101ee 0x20143c787850ec6))) (q (q (w 0x200c3ff88010fae 0x5440b38955003a 0x5ec0e28257057e 0x45c12388dd0036) (w 0xa43c78785002a 0x1ffc1dd87b0802b 0x1ef436384e7108e 0x1f9a011c1150616)) (q (w 0x8c2c788490042 0x863bf890f022a 0x307c15f801d0f81 0xd2415f801c8047) (w 0x239c4aa816b138e 0x4a00eca070efe 0x19dc503801d0762 0x6c0bd80230f32)))) (q (q (q (w 0x45c0eb82471656 0x3401480150042 0x37ca004c0030012 0x208a006ca8d05b2) (w 0xe43e88bd10daa 0x1b543e740138066 0x1fe200ac1c30fa2 0x6e411882914de)) (q (w 0x6a00ec1b505e5 0xc00dc64f1126 0x169c00e89768043 0x7b404080af0026) (w 0x8c4185827b156e 0x1d8c01086891652 0x24001878f0d46 0x3200ac7d1002a))) (q (q (w 0x6e3cc86770036 0x8c43e78ce30fa9 0x1e3c3b180030b4e 0x9fc3e0800d0036) (w 0xc3cc8677002a 0x1c7c0c8400d8012 0x25dc33984090496 0x4a407280e9009e)) (q (w 0x15ac2b681cf013a 0x272c0c386d5112a 0x193c449882301b2 0x70c05781ec802b) (w 0x2240c388ab1bea 0x2adc18582c10102 0x8c45ef8b29047a 0x1d8c37686a3002a))))) (q (q (q (q (w 0x6e32789010f1e 0x225403886591a41 0xe45be89ff0416 0x6c40187f91986) (w 0x185c0db876f0eba 0x92c16082a28037 0x32c18a830c803b 0x19dc00e80218276)) (q (w 0x193c3cc89011126 0x201442b8a8d104a 0x185c00480030036 0x1fa43f2401b801a) (w 0xc0c38a4f18b6 0xaa41b586488047 0x61c36a88950ada 0x156a012c82301b2))) (q (q (w 0xaa410882c504a6 0x8c6f9801d1d1e 0x8c40ae815502b2 0x9fc00180e9004a) (w 0x193c44989010f82 0x6c3e887990cee 0xa8a004c00d0012 0x5ca006c24b0586)) (q (w 0x71c29f86710ae2 0x141c09480e5039e 0x1dc43278893117e 0x1e6433b8187001a) (w 0x193c449816c8037 0x292c0f88e8a803b 0x94c2b889771696 0x21400e80950a7e)))) (q (q (q (w 0x3400d80710102 0x1dc433b864f1126 0x7600181870f32 0x3940d981cf0ca5) (w 0x22fc48485070252 0x61c2a787990ee2 0x153a011c64f1126 0x61c00e82d11762)) (q (w 0x76001864f1126 0x1d5c38d8bef0865 0x11541cb85770ea6 0xa844f786211632) (w 0x1e3c3bc817f053e 0x1882013c0e50bf6 0x84c4bb82c90366 0xae013800d0422))) (q (q (w 0x2e3c0a5812901ca 0x1de43bf890f117e 0x19dc32789010f1e 0xb62fd87990ee2) (w 0x1c404283711061 0xc00e885b005a 0xf44ba401d8b76 0x2d2c2b186f70b5e)) (q (w 0xf54684402d8a0e 0x99c13b8b230c8e 0x6444a402f817a 0x52c380802f0312) (w 0x1e143bf890f117e 0x15bc3cc87710bbe 0x1e3c3bc864f1126 0x1c41b88d20805f)))))) (q (q (q (q (q (w 0x330c4038d8b005e 0x1dc400e8803059e 0xc600480030f32 0xe441b681b51be5) (w 0x61c4c9854f1cda 0x8e29f80228067 0xb2019c53f0065 0x9d443b802d92ee)) (q (w 0x259c15382a90172 0x3cb444a8391059a 0x204042807d0a7e 0x185c2dd81870046) (w 0x1e6433b864f1126 0x2401887cf0006 0x6cc339857a8063 0x119c10880190722))) (q (q (w 0xc43e04037912a 0x6c40f3869e8063 0x26c48485070672 0x5442dd834d154e) (w 0x21dc7364039857e 0xd342dd853f018a 0x92c01c8e870eae 0xa9c15482bf04a6)) (q (w 0x1f040748151030e 0x19dc327889304fe 0x243e780030f32 0x1443ea40098062) (w 0xc60c3864f1126 0x15c412980810059 0x217c09d8a910036 0x193c44982730062)))) (q (q (q (w 0x2c200dc7990ee2 0xa402184c313da 0x193c48087ef0f6a 0x215c58884d90b4e) (w 0x211a016c78f0f0a 0x19b40148e5d11a2 0xb40e381cf02e6 0x215c42d85a711aa)) (q (w 0x1dfc48782730036 0x3cc316878f0ec6 0xb61c8804e8037 0x15b4158804f0139) (w 0x1e643b8875f002a 0x224c7968391039e 0xc60c388950c9e 0x3a3a009c0130fa2))) (q (q (w 0x1d7c48080150062 0x61c3cc87710c9e 0x540108824802b 0x9cc0c380130c2e) (w 0x4e32788931202 0x2f7c45782c70111 0x4c42b88230462 0x1e3c3b186ed0036)) (q (w 0xd7474e85628027 0x224c0288a430416 0x1f0200ac0710c9e 0x4e00480030026) (w 0x83a00dc1871495 0x12a010c64f1202 0x3cc316403181c2 0x1c2c3ac80328073))))) (q (q (q (q (w 0xc404080850ce6 0xec30b81870b76 0x193c449801b1212 0xc3e787990cee) (w 0x3252019c013003a 0x1a3401dc0710212 0xc4011808100fa 0x193c44985bb04e6)) (q (w 0xe40c387990cee 0x2400e86170066 0x7600187cf0026 0x73c0e381290301) (w 0x24040108211117e 0x863cc87710c9e 0x224c03881091a41 0x88c0c040238c9e))) (q (q (w 0x185c01c80370ff2 0xba019c5bb04e6 0xcc40382cf1b16 0x52c01081290e02) (w 0x243c1398023117e 0x1dc432789010efe 0x7466188030f32 0x4e00480030026)) (q (w 0xec00ec2c512ed 0x24246f980310102 0x9fc3e781870036 0x1e6433b864f1126) (w 0x2413987a50006 0x1f12010c0130f82 0x1f3c0c38df30672 0xc3cc867704fe)))) (q (q (q (w 0x1f0400480210f4a 0x23ac08b40218026 0x894093402381e6 0x5e401181c3044e) (w 0x20400e80248047 0x9cc0748df30062 0x1e6433b864f1126 0x240a8827f0046)) (q (w 0x1f3c484801b030e 0xc01080130f82 0x209200dc0210fa2 0x3a46f98339004a) (w 0x193c44987c104fe 0x61c00d87990cee 0x54400480230f9e 0x8400987c104fe))) (q (q (w 0x95c0bd40098006 0x1dc1ca87ba8027 0x3cb401688948037 0x193c44987cf030e) (w 0x52c03e89670442 0x2407c877f121e 0x5ca00ec7c10006 0x1bca010c75702e2)) (q (w 0x8e35188a90e32 0x6a2012c209054d 0xc016c92718aa 0xce05387c88063) (w 0x10bc59f8f0318fd 0x1d8c01087051d0e 0x1e3c16282c10e4a 0x2045948bdf0efe)))))))) (q (q (q (q (q (q (q (w 0x1b64012402197a2 0x964c086a3167a 0x1f442e581490f95 0x2e3c3e4814b0052) (w 0x3d2c3e3877f121e 0x25dc10940398006 0xf624c8a5c8077 0x186442a83af16ca)) (q (w 0xb244bb4043909a 0x9c3108213001a 0xa432a80430bf6 0x151c5d081a10ace) (w 0x16ec3c787790db2 0x1b04001814b03fe 0x39407080df0d46 0x243c5c787c9117e))) (q (q (w 0x20da006c5450efe 0x3940068aab0056 0x22fc5c7814b01c2 0x1b043bf890f0a8e) (w 0x1e3c3bc86a30db2 0xc2a281ff0b76 0xc00e80391e96 0x15140188032801b)) (q (w 0x74493800c804f 0x843e2402b80e2 0x1f243e8800307ca 0x3401385470056) (w 0x192c56f4021803a 0x12440088b5f071e 0x81c375402b8f92 0x1e3c3b185a70b8a)))) (q (q (q (w 0x2abc4ad88508067 0xa4019858f1092 0x151c50c81a10ace 0x1a6a01cc07107ca) (w 0x15cc2d8866509c6 0x27cc3d882531622 0xac55780410f76 0xf942a380330052)) (q (w 0x1e3c3c2808100fa 0x1dc01c87990ee2 0x1f240388023028a 0x8401385450062) (w 0xce001801d001a 0x163c55783430335 0x1f240a280390066 0x1c42a280310046))) (q (q (w 0x340018021004e 0x58c3ed4021803a 0x207c3d5842b0e5a 0xff41cd83a7004a) (w 0x3a41f2802a8047 0x8c040807d0f92 0x22fc03880770052 0x3a401081ff0a8e)) (q (w 0x342a2802d0f92 0x42011c003003a 0x3a40ff88bf159a 0x962a2802d0f92) (w 0x1e8c1d3869d0f61 0x1c403b83fd155e 0xa4012804d014e 0x151401687c90046))))) (q (q (q (q (w 0x7400680030042 0x3c242c2400d8f82 0xbcc20b80890aea 0x8c44d488af17be) (w 0x1a8c37a877f11ce 0x762d3878f0ec6 0x214351861114c1 0x8e04b800c8043)) (q (w 0x2b0a012c2b10f8d 0x25a013c8a9078e 0x96001800d004a 0x1f42015c02f13c9) (w 0xb61cf8025804a 0xc6c18687010301 0x27a411180b30a7e 0x7f40be8036805f))) (q (q (w 0xbc29f82bf0e02 0x88453080b30c2e 0x21435186c10042 0xea017c5bb0f9e) (w 0x8a45f686ab031e 0xe4423a836c8063 0x82444a8d291cda 0x2b52019c53f0102)) (q (w 0x5f40c082bd0c06 0x37c0598701006e 0x8a401988bf0296 0x1dfc487853f0446) (w 0x1dc43a786a30d82 0x1d5409040338f32 0xafc43b86a103fa 0x21ac55d831d0636)))) (q (q (q (w 0xe63cc874f0c2e 0xb404b802f0f8d 0xb6012800d0006 0x2fb433886ab007d) (w 0xf2017c22917ea 0x207c63d83af09be 0x21453080df0052 0xa402f403b8002)) (q (w 0x4410803b103a 0x84c2cd85de8077 0x6400b81191d5e 0x5e5f680310d92) (w 0xa643ea8be90bf6 0x1bd43bf87130a8e 0x88405987990ee2 0x21435186c114c2))) (q (q (w 0xb401d80030042 0x1faa00cc003001a 0x1eec4218afd0982 0xee0168b95109a) (w 0x1dc43bf8713002d 0x21435186c10f32 0xec5f485fb002f 0x8437a80b3045e)) (q (w 0xa643518a610442 0xa400180850a8e 0x1f1c011800d0032 0x2ec05c897e8033) (w 0x259c45f8081072a 0x2c62010c7990ee2 0xe5201dc0b5016e 0x7ec4f4403d8102)))))) (q (q (q (q (q (w 0x180c18d86cd0bbe 0xdc0c481810ce2 0xb4455b87010446 0x2143cc877110b6) (w 0x88405986a30d82 0x5c55b403794c2 0x88405986a3010a 0x14fc015401794c2)) (q (w 0x2fa400b802b8bf6 0x1bd404280370bf6 0xec01e40178d46 0x20dc555802b0042) (w 0x6401180171062 0x3414c8003005a 0x27a200bc0250b76 0x7f45a582bf0c82))) (q (q (w 0x1d54736817d040a 0x1d3c30b86030d42 0xe411482230f32 0x21440df88488033) (w 0x91c262881e804b 0x52c06f81a30052 0x1dfc4878001117e 0xa016c7990ee2)) (q (w 0x38c3254037846e 0x2f7c1188088807b 0x1e3c3b186171652 0x2b943f3403f8006) (w 0x2124012842b0fd2 0xa401f87b7107e 0xdc038807d124e 0x1cc41f28003032a)))) (q (q (q (w 0x5c1cf85470efe 0x6456a40378046 0x37c42b813b0346 0x1e643b888bf16fa) (w 0x64c0bb89e0807f 0xc59482bf03fa 0xd8c2d684508087 0xcc4f288951696)) (q (w 0xe400c8209040e 0x20402188570276 0xf94001803f00fa 0x1f3a00cc0630c2e) (w 0x2fd433880e70066 0x7f415f89e90636 0x346c14d8193006a 0x9c06f80b30346))) (q (q (w 0x185c00188bf0296 0x16ec351877f121e 0x173c2d285a0804f 0x7f415f8abb040e) (w 0x17441fe81c1074e 0xdc00c802700e2 0xc4a5875d0046 0x3400b806307ca)) (q (w 0xb2c49c89e88033 0x8a40738bef02e6 0x217c41f88490446 0xa43e28b7d16f6) (w 0x1dfc48788bf0296 0x35e2013c0030002 0xd741d38489028a 0x207c21583ff07fa))))) (q (q (q (q (w 0x1c43bf8731103a 0x8401d83948067 0xde04088430bf6 0xadc05180df0921) (w 0x211201cc5470536 0x190c55c401d803a 0x226c1ae8489028a 0x1041c4805706ae)) (q (w 0x1c43a087990ee2 0xf4133403f8856 0x9ec01c801d007e 0x945948bdf057e) (w 0x20403e83e50532 0xa403b8033006e 0x42a38bb7004e 0x7600185450e82))) (q (q (w 0x92415a801f03ed 0x7e001800b0536 0x7c02b8ad10159 0x9ec18582670082) (w 0xa645948bdf057e 0xdd4040807d0dea 0x741ff835d167e 0xdc3bf872500e2)) (q (w 0x1dc401480770066 0x1a8c5db80270f32 0xc2a287410002 0x741ca885e803b) (w 0xdc1ff835d167e 0x1c404080290066 0x1d043bf8725004e 0x5c00080030a8a)))) (q (q (q (w 0xb200ec019001a 0x1441958d4b0416 0x20a441188251396 0x1d743cc874f0002) (w 0x545be401f9296 0x213c42888551daa 0x58c02d80a8802b 0x27cc01d864a804b)) (q (w 0x9400d87bb0f62 0x20400589510f7a 0x7d437a8b7d00e2 0x170c00f8015032a) (w 0x9e35180290006 0x37c0d182471521 0x22c0128ee912ce 0x5401387b70016))) (q (q (w 0x1dc40fa801f032a 0xa42e180030f32 0x76c0ba81d0803f 0xc14d800b0346) (w 0x6c01e87b0804f 0x94013401b8102 0xc2c4a887bd0036 0x2f7c0388037057e)) (q (w 0x65437a8b7d1652 0xa400f85c3002a 0x224200ac0030d46 0x217c41f88490276) (w 0xa400f8023002a 0x3400b8019003a 0x1c1bf81d4802b 0x5c00a808f01de))))))) (q (q (q (q (q (w 0xbc5bd4007801a 0x38c07383950296 0x1b043bf890f0042 0x5635186f517d2) (w 0x15141be82d51915 0x5140188b7a8037 0xe345f580e301ce 0x1bd442a861912b6)) (q (w 0x1e3c3c286a30d82 0x1dfc398842b195a 0x2fc454c401d909a 0x2b943f5801d165a) (w 0x21340ca842b0f76 0x1cc42a380031086 0x543e4401d8efe 0x6c04b8029003a))) (q (q (w 0x151c1f282990006 0x5c0038019001a 0x257c4f982d0802b 0xafc3e285e30bc2) (w 0x108c1168d0d048e 0x306c15c80ef07a6 0x7d4000800f0016 0x45028820801f)) (q (w 0xec13385de8037 0x2fa42fd80210102 0x33476a884f0056 0x2c01a801b06ce) (w 0x1dc435186f50532 0x49200dc1f50f32 0x1240cf808b01b6 0x122c07c81a30016)))) (q (q (q (w 0xf84520814b0a6e 0x173c038835907ba 0xdc451a88891916 0x7d400788690036) (w 0x243c00380010006 0x543cc87710efe 0x2e00680170032 0x23c014854b1915)) (q (w 0x3400380150016 0x5440094007802e 0x31a005c15104d2 0x19c13f400d8e1e) (w 0x3e3e380070052 0x2a009c555000d 0x3a7200ac15119a2 0x1cc457f84cd00e2))) (q (q (w 0xcd42df40178efe 0x2e50c800a8033 0x226c0028c551a31 0x441ae8545034a) (w 0xcbc0058001001e 0x4c00180070052 0x9fc1ae813e800b 0x235400c4011800e)) (q (w 0x169c5888415079e 0x207c42682311352 0x1e3c3c287631092 0x226c1aa8a828033) (w 0xc2a280190022 0x3c0028ead0052 0x2c0034011800e 0x12241ae80168017))))) (q (q (q (w 0x3a43e5842b0202 0x5e13f80010f82 0x45429c81af0691 0x54400580170f7a) (w 0x44002800f0052 0x17dc28a4005800e 0x1c940a885390932 0x1f2c13f877f0e62)) (q (w 0x2e01480070026 0x212442281cb1099 0x316c233400f908e 0x14941a1884f10ce) (w 0x1c9400a800f03be 0x3a457f832f0efe 0x3e13f80010f82 0x1f2c0ef8cd30991))) (q (q (w 0x2407480f9001e 0x1cc400580010f82 0xc01480050efe 0x6003827f02a2) (w 0x40058e6f0019 0x8f800702a2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h31 h55 h59 h61 h76 h79 h88 h95 h104 h117 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1126 u88 88),(R (R Z2010 u111 111) u119 119),(R u62 Z2971 62)⟩,⟨(R u15 Z317 15),(R u18 Z1306 18),(R Z2193 u59 59),Z3352⟩,⟨(R u15 Z622 15),(R u125 Z1482 125),Z2368,Z3639⟩,⟨Z924,Z1791,Z2680,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u95 95) u119 119),Z2034,(R Z3093 u59 59)⟩,⟨Z378,Z1355,Z2229,Z3489⟩,⟨(R Z666 u79 79),Z1527,Z2435,Z3718⟩,⟨(R Z964 u81 81),(R u98 Z1839 98),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4121,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1203,Z2102,(R u62 Z3195 62)⟩,⟨(R u65 Z440 65),Z1395,Z2281,Z3543⟩,⟨(R u15 Z726 15),(R Z1631 u31 31),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3763⟩,⟨(R Z1021 u88 88),(R (R Z1901 u97 97) u117 117),Z2878,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z282,Z4165,Z282,Z282⟩,Z1265,(R u34 Z2132 34),(R u63 Z3273 63)⟩,⟨(R u15 Z524 15),Z1438,Z2333,Z3589⟩,⟨Z817,Z1752,(R Z2644 u123 123),Z3823⟩,⟨(R (R Z1074 u81 81) u117 117),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,Z2017,(R Z2989 u50 50)⟩,⟨Z329,(R u82 Z1323 82),Z2200,Z3399⟩,⟨(R u15 Z631 15),(R Z1494 u95 95),(R Z2379 u126 126),Z3649⟩,⟨Z936,(R Z1796 u97 97),Z2691,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2070,Z3113⟩,⟨(R (R Z403 u88 88) u104 104),(R (R Z1367 u31 31) u59 59),(R Z2247 u12 12),Z3496⟩,⟨Z671,Z1534,Z2456,Z3726⟩,⟨(R u18 Z971 18),Z1854,(R u53 Z2756 53),Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1236,(R Z2111 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u65 Z447 65),Z1403,(R Z2299 u61 61),Z3553⟩,⟨(R (R u15 Z747 15) u31 31),(R (R Z1655 u95 95) u128 128),Z2597,Z3774⟩,⟨(R u53 Z1032 53),(R u34 Z1906 34),(R Z2884 u55 55),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨Z289,Z1274,(R u98 Z2148 98),Z3319⟩,⟨(R u15 Z531 15),(R Z1445 u76 76),(R u62 Z2341 62),Z3596⟩,⟨(R (R Z824 u76 76) u79 79),Z1765,Z2652,Z3831⟩,⟨(R u18 Z1081 18),Z1965,(R u125 Z2945 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),Z2025,(R (R Z3012 u114 114) u126 126)⟩,⟨Z336,(R u82 Z1331 82),(R Z2218 u111 111),Z3452⟩,⟨Z643,Z1503,(R u63 Z2390 63),Z3684⟩,⟨Z948,(R u34 Z1802 34),(R Z2696 u114 114),Z3879⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4108,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1191,Z2083,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z414 1),Z1381,Z2255,Z3506⟩,⟨Z695,(R Z1552 u126 126),Z2474,Z3739⟩,⟨(R u18 Z981 18),Z1867,(R u62 Z2767 62),Z3908⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4137,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R Z2116 u97 97),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z455,(R Z1418 u12 12),(R u125 Z2308 125),Z3572⟩,⟨Z777,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R u53 Z1043 53),(R u34 Z1917 34),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨Z300,(R Z1286 u81 81),(R u98 Z2158 98),Z3325⟩,⟨(R (R Z559 u76 76) u79 79),Z1455,(R u62 Z2345 62),Z3616⟩,⟨(R u18 Z890 18),(R Z1770 u33 33),Z2656,Z3837⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),(R u125 Z2956 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2029,Z3085⟩,⟨(R Z348 u79 79),Z1341,Z2223,Z3464⟩,⟨Z653,(R u62 Z1510 62),(R u63 (R u15 Z2398 15) 63),Z3692⟩,⟨Z960,(R u34 Z1814 34),(R u53 Z2710 53),Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1198,Z2091,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R Z2271 u76 76),Z3536⟩,⟨Z720,Z1623,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3756⟩,⟨(R u82 Z999 82),Z1880,(R (R (R Z2804 u114 114) u117 117) u126 126),Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4155,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1259 u17 17),(R u34 Z2125 34),(R u63 Z3269 63)⟩,⟨(R (R Z507 u66 66) u76 76),Z1425,Z2329,Z3579⟩,⟨(R u15 Z785 15),(R u98 Z1739 98),Z2630,Z3800⟩,⟨Z1057,(R u98 Z1937 98),Z2921,Z3945⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1297 18),Z2174,Z3335⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2357,Z3632⟩,⟨(R u82 Z910 82),Z1780,(R Z2671 u50 50),Z3858⟩,⟨(R u82 Z1109 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2965,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4044,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1129,Z2013,(R u62 Z2972 62)⟩,⟨(R u15 Z318 15),(R u82 Z1316 82),(R Z2195 u59 59),Z3380⟩,⟨Z624,(R u125 Z1491 125),Z2370,Z3641⟩,⟨Z926,Z1792,Z2681,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,Z2064,(R Z3094 u59 59)⟩,⟨Z381,(R (R Z1363 u31 31) u59 59),Z2231,Z3491⟩,⟨(R Z667 u79 79),Z1528,Z2446,Z3719⟩,⟨(R Z966 u81 81),(R u98 Z1840 98),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4122,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1205,Z2103,(R u62 Z3196 62)⟩,⟨(R u65 Z441 65),Z1398,Z2285,Z3545⟩,⟨(R u15 Z729 15),Z1644,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3764⟩,⟨Z1023,(R (R Z1903 u97 97) u117 117),(R Z2880 u55 55),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z283,Z1267,(R u34 Z2134 34),(R u63 Z3274 63)⟩,⟨(R u15 Z525 15),(R Z1441 u76 76),(R u62 Z2335 62),Z3591⟩,⟨Z818,Z1754,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z1955 u104 104),(R (R Z2938 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4053,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1141,Z2019,Z2994⟩,⟨Z330,(R u82 Z1325 82),Z2205,Z3427⟩,⟨(R u15 Z632 15),Z1500,(R Z2380 u126 126),Z3651⟩,⟨Z937,Z1799,Z2692,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2076,Z3117⟩,⟨(R (R Z404 u88 88) u104 104),Z1369,Z2250,Z3498⟩,⟨Z680,Z1538,Z2458,Z3733⟩,⟨(R u18 Z972 18),(R u53 Z1855 53),(R u53 Z2757 53),Z3903⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,(R Z2112 u97 97),(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u65 Z449 65),Z1407,(R Z2300 u61 61),Z3559⟩,⟨(R (R u15 Z748 15) u31 31),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2598,Z3784⟩,⟨Z1037,(R u34 Z1910 34),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z293,Z1277,(R u98 Z2151 98),Z3321⟩,⟨(R Z536 u12 12),(R Z1446 u76 76),Z2342,Z3613⟩,⟨(R (R Z825 u76 76) u79 79),Z1766,Z2653,Z3832⟩,⟨(R u18 Z1083 18),Z1969,Z2947,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2026,(R (R Z3016 u114 114) u126 126)⟩,⟨Z342,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z650,(R u62 Z1504 62),(R u63 (R u15 Z2392 15) 63),Z3686⟩,⟨Z950,(R u34 Z1810 34),(R Z2697 u114 114),Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4110,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1192,(R Z2086 u33 33),(R Z3121 u123 123)⟩,⟨(R u1 Z417 1),(R Z1388 u95 95),Z2257,Z3517⟩,⟨Z699,Z1606,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3741⟩,⟨(R u18 Z983 18),(R u53 Z1868 53),(R u62 Z2768 62),Z3909⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,Z2117,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z491,(R Z1420 u12 12),(R u125 Z2310 125),Z3575⟩,⟨(R u15 Z779 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨(R Z1044 u17 17),(R u34 Z1918 34),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R u15 Z302 15),Z1288,(R u98 Z2160 98),Z3327⟩,⟨(R (R Z560 u76 76) u79 79),Z1464,(R u62 Z2348 62),Z3617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1777,Z2664,Z3848⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),(R u125 Z2957 125),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1178 u88 88) u119 119),Z2030,Z3087⟩,⟨Z353,Z1343,Z2224,Z3465⟩,⟨Z654,(R u62 Z1513 62),(R u63 Z2399 63),Z3697⟩,⟨Z961,(R u98 Z1827 98),(R u53 Z2719 53),Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,Z2093,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R Z2273 u76 76),Z3538⟩,⟨Z721,(R Z1628 u31 31),(R (R Z2487 u104 104) u128 128),Z3758⟩,⟨(R u82 Z1000 82),Z1882,Z2859,Z3916⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,(R Z1260 u17 17),(R u34 Z2126 34),(R u63 Z3270 63)⟩,⟨(R (R Z509 u66 66) u76 76),Z1427,Z2330,Z3581⟩,⟨(R u15 Z786 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3801⟩,⟨Z1063,(R u98 Z1938 98),Z2922,Z3946⟩⟩,⟨⟨Z310,(R u18 Z1299 18),Z2179,Z3337⟩,⟨(R u15 Z619 15),(R (R Z1473 u31 31) u61 61),Z2359,Z3633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1781,(R Z2673 u50 50),Z3860⟩,⟨(R u82 Z1119 82),(R (R Z2006 u104 104) u111 111),(R u62 Z2966 62),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,Z2014,(R u62 Z2977 62)⟩,⟨(R u15 Z320 15),(R u82 Z1319 82),(R Z2196 u59 59),Z3385⟩,⟨Z628,(R u125 Z1492 125),(R Z2376 u126 126),Z3642⟩,⟨Z934,(R Z1794 u97 97),Z2682,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1185,Z2065,(R Z3096 u59 59)⟩,⟨Z384,(R (R Z1364 u31 31) u59 59),Z2235,Z3493⟩,⟨(R Z668 u79 79),Z1529,Z2448,Z3722⟩,⟨(R Z967 u81 81),(R Z1850 u104 104),Z2753,Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1208,Z2106,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u65 Z443 65),Z1399,Z2294,Z3546⟩,⟨(R u15 Z735 15),(R (R Z1653 u88 88) u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3765⟩,⟨Z1025,(R (R Z1904 u97 97) u117 117),(R Z2881 u55 55),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z287,Z1271,(R u34 Z2137 34),Z3317⟩,⟨(R u15 Z529 15),(R Z1443 u76 76),(R u62 Z2337 62),Z3594⟩,⟨Z819,Z1763,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z1076,Z1958,(R u125 Z2943 125),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2020,Z2995⟩,⟨Z332,(R u82 Z1328 82),Z2211,Z3445⟩,⟨(R u15 Z633 15),Z1501,(R u63 Z2385 63),Z3670⟩,⟨(R Z940 u17 17),(R u34 Z1800 34),Z2693,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z405 u88 88) u104 104),Z1370,Z2252,Z3500⟩,⟨Z681,Z1540,Z2459,Z3735⟩,⟨(R u18 Z973 18),(R u53 Z1860 53),(R u62 (R u53 Z2761 53) 62),Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1242,(R Z2114 u97 97),(R u63 Z3235 63)⟩,⟨(R u65 Z450 65),Z1412,(R Z2302 u61 61),Z3560⟩,⟨(R (R u15 Z749 15) u31 31),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨(R u53 Z1038 53),(R u34 Z1911 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R Z294 u66 66),(R Z1282 u81 81),(R u98 Z2154 98),Z3323⟩,⟨Z554,Z1447,(R u62 Z2343 62),Z3614⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1768 u33 33),Z2654,Z3833⟩,⟨(R u18 Z1087 18),Z1971,Z2948,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,Z2027,(R (R Z3017 u114 114) u126 126)⟩,⟨Z345,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z651,(R u62 Z1507 62),(R u63 Z2394 63),Z3688⟩,⟨Z951,(R u34 Z1811 34),(R Z2699 u114 114),Z3881⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1196,(R Z2088 u33 33),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),Z2261,Z3524⟩,⟨Z718,Z1618,(R (R Z2484 u111 111) u128 128),Z3747⟩,⟨(R u18 Z985 18),(R u53 Z1872 53),Z2795,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4139,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,(R u34 Z2119 34),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z492,Z1421,(R u125 Z2319 125),Z3577⟩,⟨(R u15 Z780 15),(R u98 Z1735 98),Z2623,Z3794⟩,⟨Z1051,(R u34 Z1922 34),Z2912,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1290 18),(R u98 Z2163 98),Z3328⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1469 u31 31) u61 61),Z2351,Z3619⟩,⟨(R u82 Z906 82),Z1778,Z2665,Z3849⟩,⟨(R u82 Z1107 82),(R Z1984 u55 55),Z2958,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2031,Z3091⟩,⟨Z363,Z1344,Z2226,Z3467⟩,⟨Z663,(R u62 Z1515 62),(R u63 (R u15 Z2401 15) 63),Z3703⟩,⟨Z962,(R u98 Z1828 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,Z2094,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R Z2275 u76 76),Z3540⟩,⟨Z722,(R Z1629 u31 31),Z2488,Z3759⟩,⟨(R u82 Z1011 82),Z1887,Z2872,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z277,Z4162,Z277,Z277⟩,Z1262,(R u34 Z2128 34),(R u63 Z3271 63)⟩,⟨(R (R Z511 u66 66) u76 76),Z1429,Z2331,Z3582⟩,⟨(R u15 Z787 15),Z1746,(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1302 18),Z2185,Z3339⟩,⟨(R u15 Z620 15),Z1478,Z2362,Z3635⟩,⟨Z917,Z1789,Z2678,Z3861⟩,⟨(R u82 Z1120 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2968,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,Z2016,(R u62 Z2978 62)⟩,⟨Z323,(R u82 Z1322 82),Z2198,Z3397⟩,⟨(R u15 Z630 15),(R u125 Z1493 125),(R Z2378 u126 126),Z3644⟩,⟨Z935,(R Z1795 u97 97),Z2690,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1186,Z2067,Z3111⟩,⟨(R (R Z402 u88 88) u104 104),(R (R Z1366 u31 31) u59 59),Z2240,Z3495⟩,⟨(R Z670 u79 79),Z1532,Z2450,Z3724⟩,⟨Z970,Z1852,(R u62 (R u53 Z2755 53) 62),Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4127,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2109,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u65 Z446 65),Z1401,(R Z2297 u61 61),Z3547⟩,⟨(R (R u15 Z745 15) u31 31),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2594,Z3773⟩,⟨(R u53 Z1027 53),Z1905,(R Z2883 u55 55),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z288,Z1273,(R u98 Z2145 98),Z3318⟩,⟨(R u15 Z530 15),(R Z1444 u76 76),(R u62 Z2339 62),Z3595⟩,⟨Z823,Z1764,Z2647,Z3830⟩,⟨(R u18 Z1077 18),Z1962,(R u125 Z2944 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1153 u31 31) u55 55),Z2021,Z3007⟩,⟨Z333,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨(R u15 Z634 15),Z1502,(R u63 Z2388 63),Z3680⟩,⟨(R Z941 u17 17),(R u34 Z1801 34),(R Z2694 u114 114),Z3878⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4105,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1190,Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨Z406,Z1375,Z2254,Z3505⟩,⟨Z694,(R Z1551 u126 126),Z2460,Z3738⟩,⟨(R u18 Z974 18),(R u53 Z1866 53),(R u62 (R u53 Z2762 53) 62),Z3907⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R Z2115 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z452 65),(R Z1415 u12 12),Z2307,Z3561⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨(R u53 Z1039 53),(R u34 Z1916 34),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1285 u81 81),(R u98 Z2157 98),Z3324⟩,⟨Z558,Z1453,Z2344,Z3615⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1769 u33 33),Z2655,Z3835⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),(R u125 Z2955 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1176 u88 88) u95 95),Z2028,Z3071⟩,⟨(R Z347 u79 79),Z1337,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z652,(R u62 Z1509 62),(R u63 Z2396 63),Z3691⟩,⟨Z952,(R u34 Z1813 34),(R u53 Z2706 53),Z3882⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4112,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1197,(R Z2089 u33 33),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),Z2266,Z3525⟩,⟨Z719,Z1620,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3749⟩,⟨(R u82 Z998 82),(R Z1874 u33 33),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3914⟩⟩,⟨⟨⟨Z244,Z4154,Z244,Z244⟩,(R Z1256 u17 17),(R u34 Z2122 34),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z495,Z1424,(R Z2324 u111 111),Z3578⟩,⟨(R u15 Z781 15),(R u98 Z1736 98),Z2624,Z3799⟩,⟨Z1052,(R u98 Z1936 98),Z2920,Z3944⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1293 18),Z2170,Z3333⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1470 u31 31) u61 61),Z2356,Z3620⟩,⟨(R u82 Z907 82),Z1779,(R Z2670 u50 50),Z3854⟩,⟨(R u82 Z1108 82),Z1997,(R Z2962 u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2033,(R Z3092 u59 59)⟩,⟨Z377,Z1349,Z2228,Z3488⟩,⟨Z664,(R u62 Z1516 62),(R u63 (R u15 Z2402 15) 63),Z3706⟩,⟨Z963,(R u98 Z1829 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1202,Z2100,(R u62 Z3194 62)⟩,⟨(R u65 Z434 65),Z1394,Z2276,Z3542⟩,⟨(R u15 Z725 15),(R Z1630 u31 31),(R u53 Z2499 53),Z3762⟩,⟨(R u82 Z1012 82),Z1893,Z2875,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z281,Z4163,Z281,Z281⟩,Z1264,(R u34 Z2131 34),(R u63 Z3272 63)⟩,⟨Z512,Z1433,(R u62 Z2332 62),Z3586⟩,⟨Z791,Z1751,(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61),Z3950⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1303 18),(R Z2191 u59 59),Z3341⟩,⟨(R u15 Z621 15),(R u125 Z1480 125),Z2364,Z3637⟩,⟨Z922,Z1790,Z2679,Z3862⟩,⟨(R u82 Z1121 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2969,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
