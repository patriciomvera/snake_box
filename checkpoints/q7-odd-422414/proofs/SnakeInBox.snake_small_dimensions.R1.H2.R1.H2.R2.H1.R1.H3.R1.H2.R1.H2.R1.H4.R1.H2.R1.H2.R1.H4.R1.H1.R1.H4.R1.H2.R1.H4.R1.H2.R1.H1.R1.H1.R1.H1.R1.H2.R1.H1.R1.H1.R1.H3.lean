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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159127523406) (lf 155655) (lf 155655)) (lf 96218677297294) (lf 123709085573321) (lf 13872528070710125199416)) (node (lf 3154239495) (lf 30239992635415) (lf 119311441649815) (lf 3309861)) (node (lf 3959644179) (lf 103916399665309) (lf 794719) (lf 3359067)) (node (lf 56628540153895) (lf 6107537483) (lf 1117024664621465768) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 16174817425) (lf 50033618231379) (lf 7852630077)) (node (lf 1187857) (lf 35737953558581) (lf 123709622509781) (lf 3309875)) (node (lf 981886983751221386) (lf 12953526433) (lf 123709890961569) (lf 3342691)) (node (lf 1035923583082487942) (lf 7315529805) (lf 7584194605) (lf 1835104))) (node (node (lf 9597722763) (lf 11289920815357093109778) (lf 1089990970954121427) (lf 8657969217)) (node (lf 5570453523) (lf 136902151184553) (lf 121510733439179) (lf 3375425)) (node (lf 2214780943) (lf 12027736546106405347334) (lf 1612345848116297766) (lf 3457393)) (node (lf 3959791659) (lf 52232104534087) (lf 1666395641519816754) (lf 100067235512366))) (node (node (lf 112711552835723) (lf 7852171315) (lf 14832836821) (lf 3211529)) (node (lf 5838659603) (lf 846779546229620890) (lf 6241820701) (lf 3342663)) (node (lf 106113677893777) (lf 7047028807) (lf 66527500755017) (lf 3375485)) (node (lf 1417387) (lf 62127843434573) (lf 66528306159669) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 12953444521) (lf 123709085573265) (lf 136904835801273)) (node (lf 96216999387275) (lf 1396146124410372118) (lf 118761685926038) (lf 3309863)) (node (lf 6107389979) (lf 864795044787683484) (lf 6376054863) (lf 3539291)) (node (lf 56628540137479) (lf 6107521035) (lf 7315677259) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 1080969475363537040) (lf 50033618214931) (lf 1711438234930348092)) (node (lf 10805715087) (lf 66524279136297) (lf 136903762043081) (lf 3473719)) (node (lf 51129237069837) (lf 1679561) (lf 123709823844512) (lf 3178857)) (node (lf 7046766631) (lf 15906480331) (lf 1974385) (lf 2031736))) (node (node (lf 10403045515) (lf 102816485367955) (lf 1089990970954113170) (lf 3195139)) (node (lf 12013723795) (lf 1531963) (lf 990912328639266970) (lf 3506497)) (node (lf 1288081172622163982) (lf 127008023060679) (lf 128108608643239) (lf 3359091)) (node (lf 3959775243) (lf 12322848423588720590862) (lf 16443662547) (lf 102266795671606))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 14832803989) (lf 3522833)) (node (lf 118209782145171) (lf 4362575931) (lf 123709890977949) (lf 3457359)) (node (lf 105563922071696) (lf 5973286921) (lf 13282160193960348811304) (lf 3359103)) (node (lf 1941677) (lf 53331750412305) (lf 13724918087124272185396) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 16174817455) (lf 132506252353737) (lf 1121530463204868280)) (node (lf 113811198713999) (lf 100617327796375) (lf 53332287348821) (lf 3359023)) (node (lf 102814874558603) (lf 1581121) (lf 53332555800657) (lf 3318163)) (node (lf 127005338443943) (lf 120410416439435) (lf 199018181902378) (lf 1277980))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 12470512451469814947858) (lf 1056889)) (node (lf 14027071633) (lf 11511308765289750364200) (lf 1117012018962530504) (lf 3309881)) (node (lf 6936696433977169445004) (lf 1630279) (lf 1859683) (lf 3359083)) (node (lf 15637749927) (lf 14027432077) (lf 1657395039200673872) (lf 113260167282716))) (node (node (lf 13624369291) (lf 837769598330101906) (lf 7852433491) (lf 3293443)) (node (lf 14161436819) (lf 1414163272303001626) (lf 6510321755) (lf 3195205)) (node (lf 2214830097) (lf 127007486173319) (lf 127558852821158) (lf 3342709)) (node (lf 102816082649227) (lf 113813078204559) (lf 16309313747) (lf 119858981978166))) (node (node (lf 1140973579) (lf 12685090997) (lf 48934106587159) (lf 3408159)) (node (lf 117659959222418) (lf 4362575925) (lf 123709890863261) (lf 3277139)) (node (lf 160532187676712) (lf 13490512009) (lf 132506789404873) (lf 3473791)) (node (lf 166029410254886) (lf 62128917192777) (lf 134706416484532) (lf 119859653066816)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 16174653585) (lf 8265082710607389065360) (lf 1794235)) (node (lf 927820697673220230) (lf 828762948696850582) (lf 66526426882121) (lf 3506479)) (node (lf 120409073868939) (lf 1441222253865304096) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 127005875364007) (lf 5436448843) (lf 7584194605) (lf 1572928))) (node (node (lf 5033287691) (lf 63225878470707) (lf 118211795902611) (lf 8658034801)) (node (lf 3422740499) (lf 106115288719529) (lf 12765570287955625001034) (lf 3506491)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 1982691) (lf 3285391)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 64329148555315) (lf 126454307012636))) (node (node (lf 86321394720907) (lf 1089973376620322962) (lf 14564368595) (lf 3482023)) (node (lf 117110136348821) (lf 12685107371) (lf 6241869853) (lf 3342661)) (node (lf 6509830161) (lf 1035945575462789254) (lf 1908841) (lf 3449251)) (node (lf 1417261) (lf 114363102445710) (lf 1099011914909499570) (lf 136351656640566))) (node (node (lf 5301739535) (lf 16443220149) (lf 12617996333166656798742) (lf 3522847)) (node (lf 3959660571) (lf 95507501207548606221221916) (lf 995415378645057692) (lf 3424599)) (node (lf 12081004712) (lf 14564270217) (lf 136905372803273) (lf 85771570872336)) (node (lf 11745452199) (lf 101553901283135817486237712) (lf 66528306077753) (lf 133053792796736))))) (node (node (node (node (node (lf 141838208024582) (lf 126457662455886) (lf 141838208024582) (lf 141838208024582)) (lf 12953444525) (lf 132505178595529) (lf 13872528070710125068344)) (node (lf 5301723143) (lf 1396146674501828646) (lf 118211661586583) (lf 3326245)) (node (lf 6107127827) (lf 103916399599773) (lf 6376087639) (lf 3391835)) (node (lf 30239724199943) (lf 6107553867) (lf 1080992019110232232) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 864786797510852752) (lf 63227757764691) (lf 7852499005)) (node (lf 10035389081661512728588) (lf 66524279136309) (lf 136903762043093) (lf 3326259)) (node (lf 1286173) (lf 106115490054304) (lf 123709890896033) (lf 3359079)) (node (lf 1035927981128999046) (lf 7315628109) (lf 132507057627309) (lf 1884262))) (node (node (lf 10403029131) (lf 102816619602099) (lf 981902380739747986) (lf 8657838145)) (node (lf 10403094675) (lf 864792845495992488) (lf 14832853203) (lf 3408193)) (node (lf 1812127759) (lf 118211393167559) (lf 1612345848116068390) (lf 3482023)) (node (lf 32438747488267) (lf 43435743043599) (lf 1666395641519685682) (lf 113261375242286))) (node (node (lf 112710479126669) (lf 4094107701) (lf 16443449557) (lf 3326221)) (node (lf 3691175943) (lf 1548349) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 123705863938193) (lf 5973352521) (lf 66527500754985) (lf 3391869)) (node (lf 12684992683) (lf 53331750412361) (lf 7852679253) (lf 123157785346106)))) (node (node (node (node (lf 9799024774) (lf 119861129461846) (lf 9799024774) (lf 9799024774)) (lf 11745435793) (lf 132505178595473) (lf 136905574121688)) (node (lf 113809185431691) (lf 101717107957927) (lf 118761685827734) (lf 3326247)) (node (lf 85232590957988797898440714) (lf 864795044787617948) (lf 778327) (lf 3244381)) (node (lf 10847144907794660253702) (lf 12175256455500821782538) (lf 199018853187658) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080969475363504272) (lf 63227757748243) (lf 1711438234393477180)) (node (lf 14026940559) (lf 66524816023605) (lf 136904298930389) (lf 3522871)) (node (lf 51131384569883) (lf 1745097) (lf 123709823778976) (lf 3211625)) (node (lf 7046897705) (lf 13758980237) (lf 13577380161132188991568) (lf 100066027552796))) (node (node (lf 11476787339) (lf 102816619585683) (lf 1744981) (lf 3227907)) (node (lf 14161207443) (lf 33539064422427) (lf 1810525) (lf 3522881)) (node (lf 1288081172622131214) (lf 118210990497927) (lf 128108608413863) (lf 3391859)) (node (lf 10994520702001000833034) (lf 12322848423038629232654) (lf 16443662515) (lf 105565330604086))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 16443416725) (lf 3244315)) (node (lf 118209782145159) (lf 4094124085) (lf 121510733455517) (lf 3490127)) (node (lf 123156108116112) (lf 14027399367) (lf 13282196222757367775272) (lf 3383707)) (node (lf 12684992653) (lf 62127843434513) (lf 136905641320661) (lf 136351925076026)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 16174669969) (lf 123709085524113) (lf 136904768684216)) (node (lf 113811198697611) (lf 828762948696850582) (lf 66526426882133) (lf 3408175)) (node (lf 120407060603019) (lf 35738222010401) (lf 53332555800609) (lf 3375457)) (node (lf 100616656707719) (lf 113263389532298) (lf 1941613) (lf 1425454))) (node (node (node (lf 1812045835) (lf 136355683172466) (lf 1812045835) (lf 1812045835)) (lf 63225610018867) (lf 12470512453668838203410) (lf 1056881)) (node (lf 7674566190327676371080) (lf 11511308769138242388008) (lf 1794139) (lf 3359035)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 7718363235) (lf 3391851)) (node (lf 1515689) (lf 15906611405) (lf 16175145169) (lf 117658213859356))) (node (node (lf 13624500363) (lf 1089973376620331187) (lf 6241853525) (lf 3326211)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 53332555816989) (lf 3227973)) (node (lf 4362346525) (lf 127008023044231) (lf 1044962122311188646) (lf 3252619)) (node (lf 102266259734699) (lf 114363102478534) (lf 16309313715) (lf 123157516910646))) (node (node (lf 1140973575) (lf 12416622741) (lf 47834326425623) (lf 3440927)) (node (lf 117659959222406) (lf 4362575917) (lf 1008927827197329612) (lf 3342675)) (node (lf 1417385) (lf 14564335817) (lf 132506789404841) (lf 3506559)) (node (lf 166029410254862) (lf 53331750363153) (lf 136355885252788) (lf 123158187999296)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 12953395345) (lf 8855378520966094717072) (lf 16242131130)) (node (lf 927837190414786698) (lf 101167352037526) (lf 66526963769429) (lf 3522863)) (node (lf 981870491076804746) (lf 1441222253865271328) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 127005338427527) (lf 6241755211) (lf 893005) (lf 1687630))) (node (node (lf 2885902347) (lf 63225610002451) (lf 133605361377491) (lf 8658034785)) (node (lf 5570224147) (lf 136902151184567) (lf 12765570287955625000986) (lf 3522875)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 1892455) (lf 3375473)) (node (lf 15637749897) (lf 1695823) (lf 64329148424243) (lf 131951865233436))) (node (node (lf 112709673787531) (lf 1482805) (lf 14832804051) (lf 3514795)) (node (lf 116560313360530) (lf 12550824107) (lf 6510321749) (lf 3162439)) (node (lf 6510092321) (lf 1646665) (lf 66528037642343) (lf 3473785)) (node (lf 4094009387) (lf 113813011087502) (lf 2007157) (lf 105565599039546))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 12617996332616565440534) (lf 3178789)) (node (lf 6107144219) (lf 106115557187765) (lf 6510338139) (lf 3490135)) (node (lf 1368103) (lf 15638012041) (lf 136905372803241) (lf 100065222246416)) (node (lf 11745452175) (lf 123709085573325) (lf 66528305946681) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 11745468561) (lf 114912858284177) (lf 13872528070709319761976)) (node (lf 5301985295) (lf 1396146674501828630) (lf 118761685926086) (lf 3162407)) (node (lf 3959644171) (lf 106115557138589) (lf 6376087631) (lf 3473755)) (node (lf 56628540203047) (lf 50033081278475) (lf 1117020816129196200) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 133055940280416) (lf 11208417415) (lf 11208417415)) (lf 1080969475363537064) (lf 63228026200147) (lf 1711438234930479196)) (node (lf 10035389081661512728584) (lf 35737953558569) (lf 123709622509769) (lf 3359031)) (node (lf 33537319477275) (lf 696393) (lf 123709622460577) (lf 3424615)) (node (lf 3825541159) (lf 14027432139) (lf 16108069036) (lf 1966192))) (node (node (lf 11476770955) (lf 100617462112403) (lf 1089988771796639890) (lf 3162371)) (node (lf 12013707411) (lf 1116994424628740264) (lf 14832853195) (lf 3440961)) (node (lf 1288047087359016974) (lf 127007486189767) (lf 1612345298024710182) (lf 3506545)) (node (lf 3959808043) (lf 12322848423588720623686) (lf 1666395090623021106) (lf 131953073193006))) (node (node (lf 112711552966797) (lf 7852204085) (lf 14564368533) (lf 3244303)) (node (lf 5838659591) (lf 35738222026805) (lf 123709890978005) (lf 3359055)) (node (lf 123708011454621) (lf 7047094345) (lf 66528037642313) (lf 3416479)) (node (lf 1548461) (lf 62127843434569) (lf 8121131093) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 16174669993) (lf 132506252353741) (lf 136905574121656)) (node (lf 96216999387271) (lf 101717107957911) (lf 118211594469526) (lf 3162411)) (node (lf 102814874558611) (lf 851282596235411612) (lf 778319) (lf 3293533)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 199018853187626) (lf 133050571571216))) (node (node (node (lf 1188989886728839174) (lf 136354877866086) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1080969475229286544) (lf 63228026183699) (lf 1056863)) (node (lf 14026940557) (lf 66524816023593) (lf 136904298930377) (lf 3178809)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 123709555343520) (lf 3309929)) (node (lf 1384615) (lf 14832771277) (lf 1657395039200706664) (lf 102265050841116))) (node (node (lf 13624270987) (lf 133603213631667) (lf 5973385299) (lf 3260675)) (node (lf 12013756563) (lf 32439015923739) (lf 53332555817045) (lf 3547567)) (node (lf 1288081172219478030) (lf 127008023109831) (lf 127008828350631) (lf 3424627)) (node (lf 102816082665643) (lf 114912858300615) (lf 134706483716275) (lf 113261912113206))) (node (node (lf 918828892453732493) (lf 12148170901) (lf 9003002018649834406036) (lf 3391773)) (node (lf 100065692762246) (lf 4094124077) (lf 121510733389981) (lf 3244369)) (node (lf 123158188531856) (lf 14564270279) (lf 13282196226605859799080) (lf 3408255)) (node (lf 1433647) (lf 62128917192781) (lf 136905641320629) (lf 113262583201856)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 12953428113) (lf 132506252353681) (lf 1990875)) (node (lf 113811198697607) (lf 101167352135846) (lf 53332287348809) (lf 3440943)) (node (lf 120409073885339) (lf 1441222253865304120) (lf 53332287299617) (lf 3408225)) (node (lf 127005875314855) (lf 119860459298954) (lf 925805) (lf 1490998))) (node (node (lf 1812062219) (lf 63225878454323) (lf 120410953392339) (lf 1056865)) (node (lf 1204243) (lf 106115288719541) (lf 51133398212635) (lf 3391803)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 194621209362531) (lf 3457387)) (node (lf 1384585) (lf 14832738445) (lf 132506990739664) (lf 119857237147676))) (node (node (lf 7453250302387237781643) (lf 1089971177462849682) (lf 7852466261) (lf 3350935)) (node (lf 1220629) (lf 1414162721943142426) (lf 6241869909) (lf 3260741)) (node (lf 6509830173) (lf 963883583378350214) (lf 127558852591782) (lf 3375481)) (node (lf 95669055742090) (lf 936862535504150670) (lf 16309182643) (lf 126456051843126))) (node (node (lf 43431850270727) (lf 16443187381) (lf 12617996333166656897094) (lf 3473695)) (node (lf 1269787) (lf 4362575901) (lf 1008927827197329564) (lf 3359063)) (node (lf 1482921) (lf 15638077641) (lf 136904835915977) (lf 3539327)) (node (lf 166029410222094) (lf 62128917192721) (lf 2039929) (lf 126456722931776)))) (node (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 16174817449) (lf 8855446076609772716176) (lf 8657936445)) (node (lf 927837190414786694) (lf 100617260679318) (lf 66526963769417) (lf 3162419)) (node (lf 981886983818403986) (lf 12953559225) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 127005875298439) (lf 7315497035) (lf 892973) (lf 1753174))) (node (node (lf 5033385995) (lf 11289668611578937106450) (lf 120410953375891) (lf 8658034753)) (node (lf 3422773267) (lf 136901614297257) (lf 12765570287955624935450) (lf 3244349)) (node (lf 2214813719) (lf 56630687883271) (lf 57731273482279) (lf 3408241)) (node (lf 1400875) (lf 44535523139599) (lf 63228563054643) (lf 133051376877596))) (node (node (lf 95118293049483) (lf 3825639475) (lf 16443416787) (lf 3547567)) (node (lf 1237015) (lf 12550824091) (lf 6510321741) (lf 3211591)) (node (lf 35736342732817) (lf 5436416071) (lf 62129454243913) (lf 3187075)) (node (lf 7315234859) (lf 1712209) (lf 8121131123) (lf 113262180548666))) (node (node (lf 3154239499) (lf 1499191) (lf 119311441748167) (lf 3195173)) (node (lf 32437539397651) (lf 106115557187757) (lf 6510338135) (lf 3539287)) (node (lf 30239724216359) (lf 1663051) (lf 136904835670185) (lf 102264245534736)) (node (lf 11745419407) (lf 132505178595533) (lf 66527500640313) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 16174669997) (lf 132506252353743) (lf 136905641238745)) (node (lf 81605370723237347941498886) (lf 1396146674501730326) (lf 972895731106496662) (lf 3211559)) (node (lf 6107127819) (lf 106115557073053) (lf 778331) (lf 3490139)) (node (lf 56628003266567) (lf 5302214667) (lf 1117024664621220008) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 1080959579624636560) (lf 63228026216531) (lf 1711438234930479164)) (node (lf 88520417992845) (lf 66524816023607) (lf 136904298930391) (lf 3424567)) (node (lf 51129505521691) (lf 178126521466952) (lf 123709823844560) (lf 3457383)) (node (lf 2751782921) (lf 14832738507) (lf 15906472108) (lf 1982578))) (node (node (lf 13624254603) (lf 133602945179827) (lf 1089990970819895442) (lf 3187075)) (node (lf 10403111059) (lf 1116998273120764072) (lf 14698569931) (lf 3473729)) (node (lf 1288081172622163990) (lf 113812943986823) (lf 128108608643271) (lf 3539313)) (node (lf 3154468875) (lf 12322848423588720623630) (lf 16443662563) (lf 136351119769646))) (node (node (lf 774704907479523466) (lf 7852236853) (lf 16443482325) (lf 3490065)) (node (lf 5838921751) (lf 35738222026797) (lf 123709890977997) (lf 3408207)) (node (lf 123708011454609) (lf 7047159881) (lf 66528037642281) (lf 3441021)) (node (lf 1417357) (lf 62128917192783) (lf 8121131061) (lf 131953878499386)))) (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 12953444497) (lf 123709085556881) (lf 136905573990584)) (node (lf 113809185431687) (lf 101717107859607) (lf 1777753) (lf 3309867)) (node (lf 120407060603027) (lf 864795044384964764) (lf 1843297) (lf 3342685)) (node (lf 100617059377319) (lf 113813212455051) (lf 199018852991018) (lf 136349106503696))) (node (node (node (lf 109962438189190) (lf 133057014022256) (lf 109962438189190) (lf 109962438189190)) (lf 1466419) (lf 12470404365078758055954) (lf 25636634718)) (node (lf 14026940553) (lf 11511056563710617616424) (lf 1008925627905638600) (lf 3211577)) (node (lf 88521223397517) (lf 14228750536) (lf 1013430876934635680) (lf 3342697)) (node (lf 12416524455) (lf 15906513101) (lf 1657395039200706640) (lf 105563585773596))) (node (node (lf 11476885643) (lf 133602945163411) (lf 6241820755) (lf 3285391)) (node (lf 14161240211) (lf 1414163272303001642) (lf 53332555817037) (lf 3178821)) (node (lf 1318945) (lf 118211393151111) (lf 127558852821190) (lf 3309941)) (node (lf 96218878664843) (lf 114912858267791) (lf 134706483585203) (lf 117659958689846))) (node (node (lf 1171471) (lf 16443154611) (lf 1761367) (lf 3359007)) (node (lf 117657878806662) (lf 4094124061) (lf 123709890928797) (lf 3162451)) (node (lf 368681) (lf 15638012103) (lf 136905372803303) (lf 3441023)) (node (lf 25841409253391) (lf 53331750395921) (lf 136905641074869) (lf 117660629778496)))) (node (node (node (node (lf 2617434119) (lf 123159932829786) (lf 2617434119) (lf 2617434119)) (lf 16174817453) (lf 8855446076609906966728) (lf 1990843)) (node (lf 783705509597364358) (lf 101167352135830) (lf 66526963769431) (lf 3457327)) (node (lf 120409073868947) (lf 11806492703664571351072) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 100617059360903) (lf 1679437) (lf 7584194637) (lf 1523770))) (node (node (lf 2885804043) (lf 32439284424723) (lf 133605092925651) (lf 1056833)) (node (lf 1812127763) (lf 136901614297269) (lf 50033349713947) (lf 3473723)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1884387) (lf 3539307)) (node (lf 1908905) (lf 15906480269) (lf 1990771) (lf 123155772080156))) (node (node (lf 9887797121271134789642) (lf 1089973376486105234) (lf 7852499029) (lf 3449251)) (node (lf 99516339626131) (lf 12685107379) (lf 6241869901) (lf 3293509)) (node (lf 4362346513) (lf 1035941177416278150) (lf 127008761233574) (lf 3424633)) (node (lf 102266125508746) (lf 114363102478478) (lf 133605898215603) (lf 131953610063926))) (node (node (lf 3154255887) (lf 12685058197) (lf 12617996333166656897046) (lf 3490079)) (node (lf 1946378251) (lf 4094009373) (lf 1008927827197264028) (lf 3408215)) (node (lf 1482925) (lf 15638143177) (lf 136904835915945) (lf 1179664)) (node (lf 1360112928808026126) (lf 101553310987325458780586000) (lf 66528306077785) (lf 131954281152576)))) (node (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 16174620817) (lf 1728595) (lf 7852630109)) (node (lf 927837190347636870) (lf 1515577) (lf 12691900403601495457864) (lf 3277107)) (node (lf 981886983818403978) (lf 12953559201) (lf 123709890961617) (lf 3309923)) (node (lf 819750800968704134) (lf 6241787981) (lf 7584194637) (lf 1785946))) (node (node (lf 5033517067) (lf 11289920813158069854226) (lf 133605092909203) (lf 8657969249)) (node (lf 5570256915) (lf 136902151184565) (lf 12765570287405265141786) (lf 3350935)) (node (lf 2214813711) (lf 12027664488512367419398) (lf 1612345848116297798) (lf 3441009)) (node (lf 3154485291) (lf 44535523106831) (lf 1666395641519816786) (lf 136349911810076))) (node (node (lf 112710479093899) (lf 4094074931) (lf 14295916693) (lf 3383707)) (node (lf 3691175955) (lf 12550758555) (lf 6510321693) (lf 3293511)) (node (lf 53330676293661) (lf 5973286983) (lf 62129454243881) (lf 3219847)) (node (lf 7315365933) (lf 53331750412365) (lf 66528306159701) (lf 117660227125306))) (node (node (lf 5301723147) (lf 31339772698647) (lf 119311441748119) (lf 3227941)) (node (lf 50031738724379) (lf 106115557187741) (lf 6510338127) (lf 3211609)) (node (lf 56628003282983) (lf 50033081294923) (lf 1117024664621465800) (lf 105562780467216)) (node (lf 96218744414351) (lf 114912858316945) (lf 13872528070710125199448) (lf 119860592590926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a41ac373065d 0x14fa41bc3db06d6 0x1dc0f948398662 0x20f63b587229077) (w 0x1b0441fc76b0cdd 0x1c943ac86949083 0x20842ad88269087 0x211e2ad87a2908b)) (q (w 0x1b2a424c76b0d81 0x196c36446cb8cba 0x1d5a425c6770636 0x1d6439f484d8eb2) (w 0x4243f1473f8eae 0x21463b58690909f 0x17fa429c5010a39 0x4243f248558ab6))) (q (q (w 0x20fc38948579032 0x18ba42dc14b10b3 0x1d5242ec65f0ed2 0x1d5c301485f8ed6) (w 0x1dac38947578cae 0x218e3b5876890c3 0x219e31788658e26 0x20f43aa48698a3a)) (q (w 0x156c42a853f10d7 0x1ace3b586b290db 0x21be41483f50f11 0x1514438c6590e4d) (w 0x1d523adc75b10e7 0x2154317886390c6 0x1a46424869090eb 0x161a42fc85f0d49)))) (q (q (q (w 0x6c42c3487786ea 0x21ee00f83d890f3 0x20d243ec04d0015 0x22061ec887f874a) (w 0x1da4441c76b0e75 0x221e1948394910b 0x22261ff8405065d 0x1a040bc81d902e1)) (q (w 0x2236028800a9117 0x199a447c65d0cf1 0x22463a286678e36 0x1cea449c18503e1) (w 0x1dcc317489590a2 0x18bc32e8774912f 0x1d0c33a46798cf2 0xcc41ec48998d2e))) (q (q (w 0x8040d681a29137 0x227e06e8296913b 0xf6a450c1090291 0x7140f948819102) (w 0x56c0ab87869147 0x1fac24b8868914b 0x1e72453c7df0fc6 0x17f42d848a9892e)) (q (w 0x1cec18d851d1157 0xf62456c6c10e26 0x1d7434e48af8812 0x1a760b8823f0cf6) (w 0x22c61b7854b0b09 0x17ca459c2e90629 0x159c2d648b584ea 0xdac1b9848a916f))))) (q (q (q (q (w 0x1c8e44187229173 0x16542ad85430b56 0x22640a448bb8c62 0x9461348250917b) (w 0x21fa45fc6b30d81 0x1d4c369487f88b2 0x138c193870b1183 0x230e0cc85508e17)) (q (w 0x193e32786d5064d 0x1c5236ac1d10015 0x14b2462c7630eca 0x197c3b048c7880e) (w 0x232638d87188cbf 0x1d0c37448cb8d92 0x2336208852c8dd3 0x1a64375c71b0dd5))) (q (q (w 0x195e32b86a6919f 0x146a32fc65f0cdd 0x1d94361466f90b2 0x216618c86a78ec6) (w 0x43c468c1130015 0x434088800a91a7 0x1c063b5870091ab 0x196c35c48d78e26)) (q (w 0x236e3b286b491b3 0x236438348dd8ce2 0x235446987e091b3 0x2386380876091bf) (w 0x238e19181e50619 0xc9c472c6550db1 0x100419748e78d06 0x23ae1a683d291d3)))) (q (q (q (w 0x18ba474c4e711d1 0x10ec242476f8ede 0x23be32c869691db 0x472478c29f050d) (w 0xcba08ec11f0012 0x142c3fe411f87f6 0x1dac35248f38a1a 0x1d6437c46a58d82)) (q (w 0x23d623c86730df3 0x19ca37ac76b0de9 0x19743a348f78cae 0x1d0c3b848f98b62) (w 0x7d447dc62f0d2e 0x23fe32e869a91fb 0x1f62480c1990539 0x240e3e987cf092e))) (q (q (w 0x19da482c7650ec5 0x6c40bc49078cb6 0x1fcc15388269213 0x1d7c33e490b8fa6) (w 0x146a486c1710d5e 0x5e2487c65b0e32 0x196c34c49118406 0xc9a32dc67703ea)) (q (w 0x195434146778d9e 0x824488465582e2 0x184c2f689088d07 0x19f40b849098c1e) (w 0x232e46583188cfb 0x13f63f184fd0fbd 0x1e9a489c43d0911 0xe4400549158c2a)))))) (q (q (q (q (q (w 0x246629987a2922f 0x1b9248dc24b0015 0x1d94381491d8ed6 0x12ec37bc6f7123f) (w 0x18dc31887fa9243 0x24961a683d89247 0x18c441882110f8d 0x1ba433a49278c66)) (q (w 0x209a495c3c91253 0x209a496c6350c62 0x1e92497c6390c7e 0x6c445849318c66) (w 0xf4c02680969163 0xe9c197493387b2 0x52a49ac52b07a6 0x1a5e34b86590cea))) (q (q (w 0x24d249bc26b0529 0x47402a493987f6 0x1a0a08ec3a709ce 0x1f0a49bc199126e) (w 0x141c40547c38a1a 0x664100493b8a16 0xf5c1ac8053127b 0x206249fc09307b2)) (q (w 0x1da24a0c82b084e 0x250e31783191092 0x109c3fc494585ea 0x186430b89478fe2) (w 0x252e2ad85429293 0x52a4a6c50d1011 0x2434158484b9096 0x1edc07d88168563)))) (q (q (q (w 0x253e34b81f4921b 0x12224a8c5a30b69 0x172c12b49538872 0x3e43dc495584de) (w 0x1c6c3b949578fca 0x256633c814a8ee7 0x24bc411863b1061 0xdcc1d2841c925f)) (q (w 0x1d024adc3d907b6 0x136440b495d8cb2 0xcb420e495f8f6e 0x1dac39849618656) (w 0xf624b2c75512c7 0x714169496786a2 0x1d643a6496985de 0xf6c1d283948e9b))) (q (q (w 0x1dac3a4496b87b2 0x1cc642487308e93 0x1a9e31486a7062d 0x1dae3e881851031) (w 0x1e82424c435065d 0x1d54302496d8a02 0x25c61ee83d892df 0xb424b9c1e102f1)) (q (w 0x19124bac317117e 0xc33d89778eba 0x6fc0e3897982e2 0x1d2e3b2874a92f7) (w 0x7da4bec7490ea9 0xdf42c5497f838a 0x7cc34883189303 0xa348c62d05d2))))) (q (q (q (q (w 0xd62322c6470c8a 0x1d5c3b3464786d6 0x1cf6482873c8eaf 0x170a4c1c02707b1) (w 0x191c1eb49858bba 0x7840eb464787b6 0x261e3b2869283af 0x75c10046b58d6a)) (q (w 0x262615387a883af 0x1f1a45fc8bf05a5 0x1e5a4c5c7eb038a 0xcc4243498d838a) (w 0x263e201832e890f 0x1aea4c8c0c70015 0x1774314465d8cba 0x264e17787b48d77))) (q (q (w 0x1d824cac1850a89 0x137c31249978d66 0x1aa632c86a89333 0x1b924cdc3f50b61) (w 0x196436346e59106 0x6b40d046598e82 0x1cd63a187348e83 0x1aa439346b78d6e)) (q (w 0x1c9e0e2858e8d53 0x16323a1c7650e65 0xf6235bc2d30d6e 0x9bc12a48838806) (w 0x267e32e82ce933b 0x1cca44ac89503e5 0x1d743774733930e 0x23a24c3c6cf0ddf)))) (q (q (q (w 0x14a429688e989ca 0x268e20385269343 0xa5a4d2c5950c55 0xdb41ab49a7845e) (w 0x26ae24684891353 0x1c924d6c5950b5d 0x95c14b47258eb2 0x26be1a683da8eb3)) (q (w 0xcba4d8c343065d 0xbbc3d749b389ce 0x26de230832e936b 0x26e6010802907a9) (w 0xcba4ddc34307a5 0x14e42a749bd871a 0x27060bb822c937f 0x161243fc87f0915))) (q (q (w 0x27162da89c3836e 0x271e25084a5065d 0xcba4e4c34f0919 0x8bc14e49cb895a) (w 0x273e22d832e939b 0x182c30982750be1 0x274e27289b293a3 0x8a611581730451)) (q (w 0xa1a115c5330fe9 0x184a354c5430d52 0x6e42c149d58ab2 0x184a4ebc60b0c1e) (w 0x1cd42c749d9836e 0x14f629e85ac93b7 0xf4a08fc401023d 0x23e434d49dd880e))))))) (q (q (q (q (q (q (w 0xa5c0d781a08d37 0x1e7a4efc29d11f3 0x1b3a4f0c79b0a0a 0x1b3e193800312ee) (w 0x25de118823712f1 0x14a24f1c2790be5 0x6cc16249e588b6 0x104419742c58646)) (q (w 0x1ade0e286b693cf 0x14a24f4c24d0539 0x12c44f5c52d075a 0x18324f6c329065a) (w 0xa1c2a0829f0ab2 0x27c6209832e93df 0x5c24f9c2b90645 0xdcc29448e791ce))) (q (q (w 0x6143d149f58a56 0x27e61b6835493ef 0x13da465c8cb0a31 0x147227ac4f5065a) (w 0x1c6c3a244f787ea 0x27ee21d84888e8b 0x27f630581b90c1d 0x1f044ffc0770ef5)) (q (w 0x2806075800a8f83 0xad43414a0381d2 0x281e3b28670940b 0x28260b3840f0a55) (w 0x218e31788630c05 0x219c28c4a0b8bba 0x283648f876c90cf 0x1344507c62f0972)))) (q (q (q (w 0x1b3a508c4fb0c6a 0x15521bfc37f070a 0x12221c2c37506d6 0xbd418b4a13894e) (w 0x58c20d4a158c6e 0xcb419585270a52 0x28661d985a6942f 0xba50dc5950b15)) (q (w 0x51a00ec01d06e2 0x281c38143718212 0x42425e83710e07 0xc9c46086ec940f) (w 0x108436743f787ee 0x12ac4e548c18852 0x279e20689e69397 0x28761c180fb0979))) (q (q (w 0x287e2da81e91431 0x1e42510c0f9028d 0x1232511c77702a2 0x6b41004a25869a) (w 0xf640108932944f 0x14402483d69453 0x12ec46b85189457 0x1c663a2871891af)) (q (w 0x1b443af86ff093d 0xfc42d5449f864e 0x23dc14246ff8aba 0x23de16081788e8b) (w 0x154247ac8f5028d 0x1472516c1950ae6 0x1dcc37d451d87c6 0x28be23c87738c5e))))) (q (q (q (q (w 0x219a518c76d0c5d 0x13444334a3389be 0x1d8c3b2876c946b 0x18943b6c62f0ec7) (w 0x1b6636c8326946f 0x189a51cc2b902f1 0x218428b4a3b8ec2 0x1c8c29f47698ed2)) (q (w 0x1c6c37d48618b56 0x18bc3b1862a8df7 0x28be0738a2e8ec7 0xb5451ec65d0ee9) (w 0x1b343554a3f8c5e 0x18bc14287750d57 0x1d8e17787629483 0x290e24280270911))) (q (q (w 0x29161eb802307a5 0x1aac1444a47880e 0x292e24786129493 0x293652183570909) (w 0xd62527c48f0909 0x275a528c3d3148a 0x129c2934a53894e 0xa5c01281a094ab)) (q (w 0x39c0a34a57852a 0xecc1d7852694b3 0x2216442862e875f 0xa5252dc55b0a7d) (w 0x9a40bc4a5d8572 0x29860ca855094bf 0x1b4c1934a638aee 0x154401483548da7)))) (q (q (q (w 0xd442ab4a658a9e 0x153c43c855694cf 0x29a62b7860a90f3 0x160a535c02107b1) (w 0x42425e4a6d8362 0x1b5e36b832694df 0x1a2a538c5070c5d 0x17a2472c32711ca)) (q (w 0x6a42b6474f8e9e 0x2932539c53f0a8a 0x1da43174a75894e 0x1086210837e8ed3) (w 0x1c1a4c3c987064d 0x28f431747078e36 0x28f62ac853e8e37 0x4e253bc0e70509))) (q (q (w 0x1c6c1684a7980d2 0x29ee10b81788e37 0x87c53ec21902f1 0x29c4432851a94ff) (w 0x283425d486589a2 0x11842964a0d8c5e 0x3240054a718a56 0x2a0e1a684849503)) (q (w 0xf22542c0790291 0x9414a4a878662 0x24ac0a44a89852e 0xaec307492b80f2) (w 0x249e49389229517 0x21524f1c46713c5 0x141c1b848558c72 0x22de31c88b686e3)))))) (q (q (q (q (q (w 0x13da436c63910d9 0xc7449b44f78c7e 0x285e2778a16926f 0x232a08ec4f10239) (w 0x13ec51a48cb8c86 0x235e27d88d6951b 0x24e2495c50d1255 0x18dc4a249398652)) (q (w 0x21962808864928b 0xa456c63d1159 0x194c00146518ca2 0x192632480028ca7) (w 0xa325c64b0005 0x19ec0b840038c9a 0x19ee33f81708c9b 0xc9a0b8c68102e1))) (q (q (w 0x1dd431743278da2 0x18be3b8862e8cff 0x19a2336c7650cd9 0x1d7436d46698d9a) (w 0x1a163ae86848d03 0x1922346c75d0d19 0x1d7c33e46498ebe 0xc9e3af83268cfb)) (q (w 0x19ea325c7530c95 0x1d4c369467b8ea6 0xe39c80028d9b 0x1c32368c7110dbd) (w 0x1c4432846d38e22 0x1b5e38886d68ca3 0x1a2a331c6bf0cc5 0x1afc351468b8d7e)))) (q (q (q (w 0x194e35f86528d47 0x296235fc6371165 0x141c50346db8a16 0x4761da811c8dbf) (w 0x2a32386c005127d 0x142c51747118c6a 0x1d4e31a88648e73 0x1b5a27ec4fd114d)) (q (w 0xf4a3aec4990926 0x50c1e5475f8662 0x1be437484bf08f6 0x28c43b7862f123e) (w 0x78e0f181788ecb 0x169a373c91f0dcd 0x1dc64e285a783d2 0x16b2128c28d04a1))) (q (q (w 0x189a3bac62f12ba 0x7940bc4865932e 0x15842b188e6914f 0x1c06589de9167) (w 0x281e42e86c0927f 0x5e2517c8850b5d 0x19443504a59843a 0x2a3e1c68a50951b)) (q (w 0x522548c0fb0db5 0x2a561e58a939252 0xf4c54bc04d0729 0x169c2da4a9987b2) (w 0x2a7607086529537 0x2a860a58a9f81ca 0x12f2551c2f30ca9 0x136407f862b11c2))))) (q (q (q (q (w 0x17ac5344aa585de 0x2aa648f8a30954f 0x110a555c4d91439 0xcb42584aad8196) (w 0x14d43298720955f 0x2ace0b1852a9563 0x75255ac4f1081e 0x1cf43134ab78096)) (q (w 0x2aee503831a9573 0xf1a55ec6530de5 0x2a4e03c83eb1526 0x287a55fc1c111cd) (w 0x16545174ac18ade 0x88e0f28222945f 0x1232561c43f0919 0x12ac5534ac586a6))) (q (q (w 0x225c4838146958f 0x1d419d83c89593 0x2b2e216837e80eb 0xc8a566c8e10975) (w 0xafc47b4acf853e 0x281e503831691ef 0xbbc07f8acd0c51 0x16fc2c48624959b)) (q (w 0xf2a2c4c9050972 0x8540bc4ad18dd2 0x2b5615a81b315a7 0x21643144ad78646) (w 0x21662ee84d905ea 0x227a56cc0dd0915 0xccc1bf489f845e 0x1cac2b44adb8672)))) (q (q (q (w 0x21544b28a1a95bb 0x226a4b2c5dd0a66 0xf6a56fc47900de 0x1364566488d911a) (w 0x2b861828178959b 0x1684571c59f11cd 0xc8c0f2822695cb 0x2ba62ce88e695cf)) (q (w 0x16aa442c8850b55 0x1b841a04aeb8b2a 0x15bc5324aed8ca6 0x2bc620f848895df) (w 0x2bce18d86590b61 0x2bd607d84d90975 0x36a49fc0d1127d 0x1232061c1370186))) (q (q (w 0x261c2184af78046 0x283e1c18a0e930f 0x15a23b4c3e70ed1 0x194c3704af98356) (w 0x2bf62ca862495f7 0x12e4198841f0909 0x1214065844695ff 0x14c42e04b018916)) (q (w 0x2b761938adc9607 0x2c161b7836b0b69 0x2c1e1cf839b0789 0x5e2584c24702f1) (w 0x2be43014b0b835a 0x8bc5814af98bfe 0x2c36065800a9607 0x122a562c0eb1589)))))))) (q (q (q (q (q (q (q (w 0xe6c2c54b0f8662 0x19543974b118746 0x2c561a484849627 0x62a58bc5dd15f9) (w 0xdbc2a84b198d12 0x194458c4b1b8aae 0x2c761a9848a9633 0x51a58fc34b065d)) (q (w 0x279c295466f8cde 0x2c8e15686be9643 0x11d2592c2e91285 0xab418a4b27866e) (w 0x18a42f385e515ca 0x167c2d54b298c56 0x128429443e187c2 0xdac5804b2b9642))) (q (q (w 0xd245804b2d8656 0x15c454d4b2f8656 0x37457845718652 0x2cce12682949663) (w 0xcba59ac01f1619 0x225a275c4ed09d6 0x243e1f384ed921e 0xbbc28d88c50c55)) (q (w 0xa40cf48c589be 0x95a59bc5510a9e 0x2ce614e829b04d2 0x11ea59dc48f0c1d) (w 0xcba59ec42b01c2 0x153a59fc4a90946 0x3ac58e4b418aea 0x153c1b68a649687)))) (q (q (q (w 0x2d1e23389d0968b 0x20d25a4c56f14d2 0x274241ac461075a 0x183a5a5c32b0af2) (w 0xba418b4b4d8be2 0x2d461748318969f 0x124436b872d14e5 0xdd44e84b53892a)) (q (w 0x1a340e54b558656 0x1d342df468d8c9a 0x92c14e4b578ede 0x2d6e2ac854296b3) (w 0x17c25aec2b70c1d 0x112c24f4b5f84f2 0x2d8e024800a96c3 0x2d961d283a714a9))) (q (q (w 0x2d9e2c181750be1 0x232a565c4251595 0x90c0bc4b6985d2 0x5e25b6c19516d7) (w 0x109c5934b6f856e 0x17b45ae47738ee6 0x2d7623f8296964f 0x2baa5b8c3730ae1)) (q (w 0x93452b4b7387ce 0x2dde00280ec96eb 0xc8a5bcc34d0a9d 0xdb45284b7b96be) (w 0x17bc3074b7d87a6 0xd3c43d848a96ff 0x2e06045800a90f7 0x15bc0d04b83811e))))) (q (q (q (q (w 0x641a04b858af6 0x2c025c3c47708ea 0xf5a5c4c32b0686 0x1b7419f404b8096) (w 0x2e2e2a083270036 0x1502193c3270db9 0x52a2b1c5630302 0x46400546dd81ce)) (q (w 0x840cf4b8d822e 0x2e4615d8322971f 0x26da3a7c6d70e9d 0x11543a74b93874e) (w 0xdbc1e9445584ce 0x10fc0748488972b 0x18ac22a8624972f 0x2e661d485b488ab))) (q (q (w 0x2e6e1fe856f11d6 0x263a5cec47d07a5 0x100c4dd498f87fa 0x23ac54b83d89377) (w 0xd0c54c4a97869a 0x169e1d485a6973f 0x2a6a5d0c26b114d 0x169c4e24b999732)) (q (w 0x2a641b78a9a8b4f 0x2e8e20183290c2a 0x8f24e7c3a7139d 0xf442644ba58d3e) (w 0x6745334ba7891a 0x6741a885549753 0x2eb622c84469757 0xd3424580cb1505)))) (q (q (q (w 0x33c0638a24975f 0x153c1bb88789763 0x2d061a28b409767 0x11da5dac1ad033d) (w 0x109c23a4bb7884e 0x2eee2ad85b09773 0x2ef61a1843f0909 0x2a6246cc8d905a5)) (q (w 0x8bc14a4bbf86da 0x2f0e35186d89783 0x85c52c4bc5847a 0x2f2632e82d2978f) (w 0x2f2e19783b30b69 0x272a5e6c56f0a9d 0xb043094bcf87f6 0x2d7e2338b5e97a3))) (q (q (w 0x5e25e9c60f0646 0x118c2f84bd585f6 0x2b925ecc60d17af 0x17945724bdb8aba) (w 0x3fc25d4bdd8bce 0x2f860128b0c97bf 0x2da25f1c34f0915 0x137c4654b6989a2)) (q (w 0x2a1c2454be585ea 0xbbc3154a87923a 0x122c22c888097cf 0x2b925f4c9c9069e) (w 0x26b25f5c5650ace 0x102c1eb46598cb2 0x2fbe04983d697db 0x2fc6181830102f1)))))) (q (q (q (q (q (w 0x2fce08081050ca5 0x2fd615582f1062d 0xbc418b82650c51 0xba445f8b5097ef) (w 0x40c0838650917f 0x13c4277832e97f3 0x16fa5fec52717f7 0x7f45da4bff8bba)) (q (w 0xc1c0bc4bb58042 0x24c1ed4c01860a 0x301622c84429807 0x24865dc84271241) (w 0x26ca603c0290401 0x6442a849b388c2 0x2ab622c8aac9813 0x14aa605c9f50961))) (q (q (w 0x43409a4c0d8812 0x30461828322981f 0x72609c643112d 0x303a00ec0b3036a) (w 0x21ac2a14c0f81ae 0x6c40d1486b8c0a 0x305e2fb8624982b 0x1a25eac2fd17a9)) (q (w 0x7ae099813503d6 0x1d5a60cc0ff12d1 0x141c0a44757853e 0xd141974c1b81f6) (w 0x2d8e0638b62983b 0xf5a60fc17b0401 0xbbc35b4c21812e 0x25a44cb89a48d6f)))) (q (q (q (w 0x23c1ea499785de 0x23c1ec4c23869e 0x5ec0fa4c25869e 0x30a63928540984f) (w 0xf6c41a80490991 0x182a615c39107a6 0x2d9c4eb4b47968e 0x176c3084b6793a2)) (q (w 0x309e47f8c26985b 0x30be2428be10915 0x25f642a897d0b7d 0x225234dc69b03e9) (w 0x122a44ac9ad038a 0x21fc1ec4c31975a 0x30ce2ce862690ff 0x2d4261ac1db12f1))) (q (q (w 0xe4c26446598cb2 0x30de0cc829a8727 0x153c2ab81b1033d 0x1ad635a82d2833f) (w 0xd3c4e484590915 0x18640e287e29873 0x30f629885909877 0x155a399c7330b1d)) (q (w 0xd241974c3f869a 0x310e1a6819e9883 0x6840ba81af0eb1 0x5fc4bc47599672) (w 0x14cc2df417f830e 0x311e1a18b66988b 0x15642ed8ab90b59 0xcfa55cc6130c1e))))) (q (q (q (q (w 0x18643cb4327864e 0x312e1d6841c9893 0x7c2626c74b0b85 0x8e41414c4f91fe) (w 0x26bc43f8a2498a3 0x11f4440487f869a 0xdbc2454c5388b2 0x8c4d44c5586ee)) (q (w 0x2ce24d4c48d0912 0x155a62bc7590042 0x1a4262cc0210046 0x22e45cf4691838a) (w 0x5ec5e048b98652 0x23fc32e81f1059e 0x2f0629c8556973f 0x220a62dc1851041))) (q (q (w 0xdbc1ec4883868e 0x154262ec4031536 0xbac1674c5f8ade 0x13bc08f4c618462) (w 0x2f3c2954c638a5a 0x27360bd89cc98cb 0xd62633c3a70729 0x16543134c6986de)) (q (w 0x31b61b6835898d7 0x1e02637c5330b81 0x23ca638c08500ee 0xf22639c96d094e) (w 0xfac2d84c75866e 0x23ee47d81f698ef 0x23f263cc08512b1 0x1c443f848fd830a)))) (q (q (q (w 0x316e62d87d298f7 0x1dfa63ec0e708ed 0x1e7a63fc7f302b2 0x3e43d84c8189a2) (w 0x3e43dd4c838fba 0x3e43db4c858fce 0x322626f8518990f 0x19fa645c6330b55)) (q (w 0x3236174899f933e 0x1a3a647c0850fd9 0xf1a0e5c1cb0ca2 0x2a1c389468f8dce) (w 0xb8430b8254950f 0x1b9637283c69923 0x2b32649cb1b06a9 0xfd44024acd884e))) (q (q (w 0xad40bc4c9587d2 0x19543908534992f 0x32661c183c48e43 0x13c429583b10275) (w 0xcc456887049937 0x65c14e4ad18972 0x327e0cb8200993b 0x111a650c54b0c15)) (q (w 0x123424584590c2e 0x325e15c8c969947 0x329626884df0f69 0x1e9a653c5dd100d) (w 0x17743c64ca98bba 0x14a44f584f89957 0x25ce0d98972995b 0x3242657c3370f99))))))) (q (q (q (q (q (q (w 0x1f52658c2e10192 0x118427c4cb38a66 0x32de30b87a6996b 0x80265cc2fb0645) (w 0x9241704cbb85be 0x80c104817905f6 0xed40344cbd83f6 0xca419584f8997f)) (q (w 0x257e652895e9983 0x14a2661ccc113e9 0x3b2662c4cb091e 0x1542663c4891486) (w 0x27c2664c6170a72 0x81c0bc440f881e 0x29b2666c20d1997 0x18343078ccf86ee))) (q (q (w 0xcac536861299a3 0x334e66885f108c6 0xb266ac6330b59 0x1062007c369001e) (w 0xf9c28d402d865a 0x335e2ad85ac8833 0x336619589e70ae1 0xe0c44b86eb078d)) (q (w 0x279c2934cdb8a0a 0x337e1c184bc99bb 0x111c580800706ad 0x22162ca888499c3) (w 0x25b45b44ce38c66 0xddc2c34b698a1e 0x1632672c6090372 0x15dc2a84ce7838a)))) (q (q (q (w 0x33ae46781f499d3 0x33b6204809107ad 0xc2618481770615 0x29441ac83a71531) (w 0x18d431b87f28617 0x14cc439862e99df 0x33c60148c2e90e7 0x1e82679c2bb0c25)) (q (w 0x33de3d48cf5892e 0x9bc2e780d104ad 0x33e614882008b9f 0x33ee1ba85b30b05) (w 0x149c195832d0835 0x33de67b879c99fb 0x2a67fc26f0529 0xdbc5264d0181d2))) (q (q (w 0x32412b4d03890a 0x5e2682c29b052a 0xf742934d07831e 0x101c20a8c709a13) (w 0x341416b82949a17 0x31a467d83d89a1b 0x31761948c5c9a1f 0x34461948395106d)) (q (w 0x344e242836f0c25 0x34563eb83e70f99 0xcba68bc0f90f55 0x128408f4d198bde) (w 0x271c2964d1b8a56 0x347e04287cc9a3b 0x35411785db04f5 0x241409682d10c52))))) (q (q (q (q (w 0x356177866d11b6 0x4b636c807d0ca5 0x31fa336c47f1559 0x33d43ce4aad914a) (w 0x3e0d3800e98ff 0x29ba0d3c63716a1 0x18cc4d64a6f8a0e 0x2d461808c0e935b)) (q (w 0x269235dc6310d75 0x142c63e49a58c66 0x2ede2818bb6981f 0x287263ec0eb1939) (w 0x141c57a4a1d8a0a 0x2a162868a8495eb 0x2cb2555c5051555 0x141c4504b2d86e6))) (q (q (w 0x2cf62858b3c9143 0x1b725fac63117e9 0x140460946dd8a16 0x106631f84189827) (w 0x344a64ec63919ad 0xcb449c4cf58952 0x2dce31f8b729273 0x265a3b9c5050ee5)) (q (w 0x190432c49978c66 0x57e0af8be48cb3 0x282a43ac63910e9 0xca45474a0b8c62) (w 0x21663188858951f 0x2a4a5f2c63f0ed1 0x18dc3534a938a1a 0x2fde31b8bf68d4f)))) (q (q (q (w 0x13f2550c50b1541 0x14343b244fd925e 0x1dd631887748ecb 0x272497c6331571) (w 0x3ca04dc09b000a 0x1bfa04ec0f1000e 0x18cc1f040f18c7e 0xf862818bb881e7)) (q (w 0x328a37fc4a91711 0x13fc20c4ab98c32 0x2c5e31c8b168833 0x2f9245fc637117d) (w 0x14145074bb989fe 0x231631a88c4941f 0x2c92490c5031241 0x18dc6464be58c6e))) (q (q (w 0x22563198894991b 0x21a651ca271a1d 0x2bda687c64b0cca 0x65c59c4af7803e) (w 0x239e0ef88e69a27 0x1502690c1b702f1 0x152c60a4d238a66 0xfa43d84c158052)) (q (w 0x31a41e94d258ef2 0x34a64e58a8a9a4f 0x150a695c3831549 0x1c0d04d2d866e) (w 0x9ac686825784ae 0x34c61ab848a9a5f 0x2692699c01f0535 0x6646684d35920a)))))) (q (q (q (q (q (w 0x34e62ca858c9a6f 0x191a69dcd1106b1 0x34dc14d4d3d80a6 0x154458d85869a7f) (w 0x19f435782ae9a83 0x14ac4db852c855f 0x185440f46af93da 0x116c20d85269a87)) (q (w 0x15aa6a2c32b065a 0x257c4904b139626 0x351e13c860c9243 0x35263c383eb1001) (w 0xa5a6a5c0930015 0x2f6a6a6c60d04de 0x28143fa4bdb8abe 0x324e64985569a9f))) (q (q (w 0x209440b8bb71019 0x354e1c184be9aa3 0x16426aac5dd1025 0xdec0174d578706) (w 0x35660ea82e086f7 0x271a6adc009018e 0x13042424d5d89e2 0x358601380ee9abf)) (q (w 0x2dd65ba81ad1665 0x185c3d385dd0f51 0x224644880a49ac7 0x20ba6b2c45d0be1) (w 0x136440f4d678bba 0x76c3464d698f7e 0x19ec35e82f89ad7 0x19ee2ee87d885f3)))) (q (q (q (w 0x2e5235ec46716cd 0x18025cac58306ea 0xa41ec4d6d8ab6 0x35c621d8a429adf) (w 0x26b239ec73d1359 0x90c1704d7392ba 0x86c5b54d758602 0x4341704d77842a)) (q (w 0x123c6794d7985fe 0x35f6013829a9af7 0x9345998025052d 0x64c5b582969aff) (w 0x129c0774d81804a 0x361624080ee9b07 0x26da5b1c01f16c5 0x26de244848d06da))) (q (q (w 0x34ca680cc7d1a01 0xd1c1ea4d338042 0x93412185f09b0f 0x362e0888d749b13) (w 0x92c17080c7052d 0x363e07482969b1b 0xa6a6c8c1990529 0x1aea5b6c29716da)) (q (w 0x33ca6c9c6310eda 0x365e2bd8d9597b2 0x184a6ccc5db1515 0x36763068d9b97ae) (w 0xa126cfc2c10aee 0x1bac1e54da18472 0x142c3ce4da3912e 0x36965d7800a8a17))))) (q (q (q (q (w 0xd0c4e38d5f07a5 0x139c272832f0a16 0x185c3cb4d5f92da 0x36a6283879e9b4f) (w 0x23a46d44d5f9abe 0x24526afc96d1abe 0x14343cd4dab8bba 0x1f326afcd5f1b5b)) (q (w 0x1ed26d7c803030a 0x5244508db181f2 0x228a32dc65b1b67 0x2cda399c1c50e66) (w 0x23fc4514db58ade 0x36e629988189b6f 0x36ee4008383102d 0x1b7a6d8c1091b61))) (q (q (w 0x39c3ce46df8706 0x1aa60c286a89b7b 0x5e26dfc1c50f91 0x10c0344dc184ea) (w 0x5e2021c13b026a 0x18ec434413584e6 0x33c60028cf09b87 0x1e526e2c0fb0f59)) (q (w 0x1dc3bb4dbd9b7a 0x7cc46783c69b8f 0x37262408b44919f 0x19fa697cd2f14ad) (w 0x36dc33f4c4f989e 0xdac1b988ec9b97 0x1064042885a9b9b 0x2a562868a9490b7)))) (q (q (q (w 0xa1a6e7c6330c5d 0xdc61a4dd181ce 0x5c26e9c1f503e2 0xa52132c1a504ca) (w 0x2144a74dd58576 0x37663818af49baf 0x1d426a8c6fb1aa1 0x98411f85e90d46)) (q (w 0x17a62ed8b3a847f 0x1a8e320863d1061 0x2aea3a8c59519cd 0xfac5174b3b854e) (w 0x236425e4ddb8c66 0x37760bd8d4091b3 0x1e4a6efc4cb026d 0x1dc0a44de1944e))) (q (q (w 0x1b5a6f2c1091bc7 0xbc455146d789b6 0x81410581789547 0x137426d86d89bcf) (w 0x147624e851c9bd3 0x341236bc4dd0dad 0x1c7c29a4deb8b6e 0x17742f387209bdb)) (q (w 0x299e0cd8a668e43 0x632589c1ab1625 0x37be0f881f30026 0x35026f8c0170315) (w 0x145a6f9c551036e 0xa8c32a4c17982e 0x33dc4314df58552 0xac617982b09bef))))))))) (q (q (q (q (q (q (q (q (w 0x17e62d685f90c4d 0x188630086210b59 0x37e632686851bdd 0x259a6fdc06f07b1) (w 0x1cd42c64dfd811e 0x3806268851a9bff 0xf5a5f0c39117c1 0x1912701c08b0722)) (q (w 0x15bc3064e05820a 0x33a60c88ce89c0f 0x373a704c0f90f65 0x19fa705c5951bfe) (w 0x56c5034bc99792 0x10242964a078a02 0x14a4277840e9c1b 0xfa42764e0f8a5a))) (q (q (w 0x2a3e1fd8a8e9c23 0x384e2f682bf0c1d 0x380631983f51c01 0x19ba70ac0e30c89) (w 0x18d4280810909a2 0x19be08f85268a03 0x385e59084ab0a51 0x4ea6fbc96d1bed)) (q (w 0x312c1eb413b88ca 0x18e46b64c4b906e 0x386e33c8a849c33 0x15b270ec88f1509) (w 0x15b62a0854506c2 0x387e0808237147d 0x38860fb81430511 0x38840c1817d12f1)))) (q (q (q (w 0x28fc167810505da 0x1aac47f8c611c3e 0x38120c1c67f0cba 0x16542d64e058202) (w 0x3886702864c9c3f 0x145a70ac0df1c29 0xafc1914e23893a 0x3004713c1791c4b)) (q (w 0x38ae26886289c53 0x23324cfc1c5133d 0x272c2964e2d9396 0x38be27784f1023e) (w 0x14ac29684f11395 0x20403e86509c63 0x16b41b2856a9c67 0x14aa2b5c1df0b5e))) (q (q (w 0x10545594e35882a 0x38e60b38c0c9c6f 0x7ca71dce3302e1 0xe0c53748999132) (w 0x38fe0e282ce9c7b 0x3906668826f19a5 0x2982721c5330b89 0xdf41ea4a618372)) (q (w 0x28c43a185909c8b 0x1cbc2b64e478a66 0x9c414a4e498caa 0x13a45594e4b84d6) (w 0x393604288a09567 0x3412393c3830e4d 0x272c2944e4f831e 0x394e06e829a9ca3))))) (q (q (q (q (w 0x39560fb814b02f6 0x1ad60e286b51145 0xaec2b7821114ad 0x396621389849caf) (w 0x207a120ca8d0481 0x19ac0854a8d89a2 0x2f4120410b8c96 0x39c3a286da8483)) (q (w 0x1d160498a268cd7 0x193272dc2f50f61 0x2541004e5d8542 0x398607d87789cbf) (w 0x1e2a731c0770ef1 0x399664a878107ce 0x2fe2733c5770aa9 0x119c6c44e698102))) (q (q (w 0x2d7e5af860e9cd7 0x208a736c07912b1 0xfa43ff4e6f8c66 0x39ce4c487949ce3) (w 0x52a4c4c9890f31 0x2040964e75810a 0x306c216844d0732 0xd8c44784bb097a)) (q (w 0x13b433f8867123e 0x4b607d84d31462 0x1eea73bc4d10f09 0x3ec40d4e7985ea) (w 0x309c14d4e7b8f76 0x39f64478c1a984f 0x2b2273fc2f51b25 0x33ac63a4e818212)))) (q (q (q (w 0x3746134ceb830a 0x3a0e4ac8c278cfe 0x3a163ff80ff0f61 0x2f22743c1951a09) (w 0xa7c14d4e89838a 0x3a2e0fa831b02f6 0x1f42746c56f0c25 0x1b3a747c80b01ce)) (q (w 0x241c60d4e918206 0x3a561af83409d27 0x13b448f83990979 0x295a74bc4cf1462) (w 0x1c08d4e9996d6 0x2a8c6f44e9b800a 0x1400381209d3b 0x346668c860e8243))) (q (q (w 0xfe274fc1090f91 0x1d3a750c6cd0dda 0x18f459d474f86ca 0x3a8e5f585b09677) (w 0x183a752c6411285 0x8e438d4ea79b12 0x388e1f18e229d53 0x2b2e25e8acb0975)) (q (w 0x184a696c1851a59 0x16544024a3d947a 0x3ab62f6860c9d57 0x1eba211c4230d9d) (w 0x4f425d4eaf82aa 0x12fa758c427176e 0x348a759c1070712 0x12dc2e24eb5830a)))))) (q (q (q (q (q (w 0x39f673e87089d6f 0x1f943f38d6d0fd5 0x5540ac87789adb 0x1efc07c89689d73) (w 0x1ec44a4ebb8fd6 0x3af640087871a92 0x89a75fce7d1555 0x1f72760c17502ee)) (q (w 0x3e45424ec3810a 0x345e68b87c89d8b 0x1f7a763c1510f6d 0x56c3cc4e099c12) (w 0x3b2e03b8e829d93 0x21a2766c1610eee 0x5543c84ecf87ea 0xc8c110816a9da3))) (q (q (w 0x207c08487ea9da7 0x1e6c1f487769dab 0x1dc3be4ed78a36 0x3b6e042879a9db3) (w 0x52276ec4d11dad 0x378c3c14edf9b8e 0x1e4407c87969dc3 0x3b964af88669dc7)) (q (w 0x6b40db8b331b29 0x1dda599c2b902ea 0x143c7724ee782b2 0x3ba67258d049dcb) (w 0x18a2775ceab0c55 0x36a776c8151aaa 0x3bbe098813708d2 0xa5414b819d01dd)))) (q (q (q (w 0x1be456f4ef194ae 0xf7456fc76f12b2 0xd145144ef390d2 0x17bc14a898f095e) (w 0x8846ca8cf304de 0x3bd615d8e070ade 0x3bde63c8c831591 0x52c0a380851905)) (q (w 0x3bee1f388689df3 0x3bf603b83f51129 0x2a0c0748c2b0015 0x30ae5628a25069a) (w 0xc1c77fc1e70271 0x3b7676e879e9e03 0x17242ea8b5d1515 0x18342a485d896bb))) (q (q (w 0x1214303854e9e07 0x12042a58cf29e0b 0x375478185c71e0a 0x155a781cb5d052e) (w 0x1232782c2910902 0x1834782829b0a96 0x3c0c2e985cb1516 0x120c2ab448d96ba)) (q (w 0x2b841914b5d851e 0x39da781c21502c2 0x2ecc2454f0580ee 0x3c261d684f29e0f) (w 0x22e4785c5d110f1 0x1df245cca25069a 0x51c03b87850212 0x2cfc6794f0d8296))))) (q (q (q (q (w 0x265a787c56f1736 0x1322788c4df01f2 0x35346ca4f138226 0x11644c74f158576) (w 0x28941a68a290916 0x3c66505882e9e2f 0x23aa783c34d1e0d 0x21dc5418b2f17c2)) (q (w 0xd345bc8bb310f2 0x35bc3ac4be19a82 0x1d626b7cb3918ae 0x122c49f8b390052) (w 0x3a1e0ba8e869e37 0x3c7615d82171d31 0x2d3278ccf191061 0x36542c1832b06ee))) (q (q (w 0x2d3615d8a570486 0x365e15c81751b2d 0xd34541845d1601 0x3c861a6848a9e3f) (w 0x3c5a4b7c85d12dd 0x1ffa78bcc3f0442 0x51c0428ec30212 0x156c4b74f238296)) (q (w 0xa540d68a569e4b 0x3ca61a688809e4f 0x3bd2246c2bb0919 0x33cc23184af1746) (w 0xaec2b78e071e1e 0x3bd65148c3e9747 0x3c72615c43b1855 0x1dc35a4f0f9b2e)))) (q (q (q (w 0x32143dd878b05de 0x12044fc4f2b8fce 0x14c46ee49f9804e 0x382e0e28e0b189e) (w 0x1f82704ce091dc1 0x3c52770c7ad01f6 0x15bc5d18cf31b92 0x3c0c3c84ba3979a)) (q (w 0x1e9477e8f110eee 0x3a8c2d74dc98f2e 0x3c462b78cf29d47 0x39560ac80771ca9) (w 0x23fc72a82210eed 0x71444b867f120e 0x3745644e558f2e 0x3cbe2688d929e5b))) (q (q (w 0x1e5c3d28efd0eed 0x3bf410d8dc89dfb 0x334c6824dc99caa 0x3cc62ad899a9cab) (w 0x2212799c0290341 0x95c68248858ab6 0x13c098425794ae 0x165466b4f35808a)) (q (w 0x338a79bc78b19af 0x359c6374f398ab6 0x17746354f3b905e 0x3cf6414882b18d7) (w 0x29ea79fc3f51359 0x372415c8f41856a 0x5e410a8efc9e87 0x37247a182b9056a))))))) (q (q (q (q (q (q (w 0x28841b887b49b93 0x3744d382d49dfb 0x36cc77e81c50286 0x1ddc1fa8a2e9e87) (w 0xaec17f832302c2 0x185c29c8ba30f4a 0x3d166e481ed0a1e 0x137c43385e9146d)) (q (w 0x1e942ca8f450f22 0x7b430b85391746 0x17a615d8dc90a1e 0x2e8e7878b331699) (w 0x7b43d485e90c2e 0x165451b45e99b92 0x1ea417f8b909e8b 0x37242f4814f1da2))) (q (q (w 0xbfc76683228bd3 0xb8c76987a49d9b 0x1e9c2ee8d931e8a 0x3b343c884df0c2e) (w 0x3b362f48dc90a1e 0xd343cd83e90791 0x1bac06e848b0662 0x37dc44b8959091e)) (q (w 0x185c3d385dd1416 0x17d4287877700ee 0x3724766829f0bd2 0xad415c8179042a) (w 0x107c6224ed39d9a 0x211c10b87a49e8f 0x177442e87550c02 0x372476986170f4e)))) (q (q (q (w 0xae40bc829f0bd2 0xc8a2f4cecd056a 0x1ddc56a8dc905fe 0x17a40a781591da2) (w 0x6540db85508bd3 0x22f645e81f2908f 0x12ba437c86f1359 0x34926e4c4630902)) (q (w 0x3b36433886909be 0x65452e85d3108d 0x269440d4a5d95ce 0x3d260d68d049da7) (w 0x3b046ca4f4b95ce 0x1ed439387b09e9b 0x1e3c03d88089e9f 0x6ee0dd837a9ea3))) (q (q (w 0x32621bdc50918e9 0x141c75945098a0a 0x326615b8d4c98eb 0x367a6a6c0c91ab5) (w 0x14346eb4d5b82ea 0x375e320831a9b3f 0x266228ec4ff0a39 0x15ec72b49998c6a)) (q (w 0x380627d8e009caf 0x3cc2711c63b1c45 0x11646a24eb38c72 0x216e27f885a9a8b) (w 0x15aa503c643140d 0x143463c416f82de 0x31e615d8d948ad7 0x386a6cac5051b45))))) (q (q (q (q (w 0x18d44334da38a1a 0x140e2818eb09c37 0x3a8a60bc63b182d 0x19045944ea38c62) (w 0x4b627d812c9653 0x388a27dc63b0a39 0x18d471544ff89fe 0x337e2828cde8a3b)) (q (w 0x37925aac37316a9 0x18cc51745078a0e 0x14162828aca945f 0xb2096c1550259) (w 0xbec52c402d8656 0x85c64b82170646 0x20c479d882882ab 0xbec59981789597))) (q (q (w 0x2bdc0118c309667 0x1e14269877895ef 0x325e7608f489863 0x5e26f2c1e103a9) (w 0x3acc40d4e238436 0x38ae40c8785103e 0x3064758c615102d 0x1622759c67f0cba)) (q (w 0x1e822c4c91f0e96 0x38cc0a54f318bd2 0xa5c11e80dd0d42 0x1704215822f04ba) (w 0x19fc447827d16ae 0x1a8614f876f0e9a 0x165458b812b0c4d 0x3e4624879e8257)))) (q (q (q (w 0x11e40a181f49893 0x15442a7817b0662 0x23bc29c85330f46 0x3b7c3b786f90c5e) (w 0x3e4350867f111e 0x17fc2ac87911dbe 0x17743aa888f10c6 0x1a863d3885d0cfe)) (q (w 0x1c1c57a8c491dbd 0x256444b8471120e 0x1e7a238c77700ee 0x11c43c84acd959a) (w 0x1ea4238c79d0d42 0x53c798816502ce 0x3b7c07c8da68d43 0x59c44b8791120e))) (q (q (w 0x53c3508f3102ca 0x241c7718ede8d43 0x132c6844c49912e 0x1a840f68ba29a13) (w 0x59c0b2814f1892 0x156470f4ba39e62 0xaec0f68f4d0f4a 0x9456f83549dbf)) (q (w 0x1544247852501ba 0x15bc7888b6d179a 0x257476f8cd9042e 0xaec0a785390c5e) (w 0x2e8c79886a102ce 0x59c0b2814f1892 0x186440546a19e62 0x225c4838e091836)))))) (q (q (q (q (q (w 0x1a843d9878300ee 0x3cc40b38165029e 0x2b7e374837a8d43 0x59c0b2814f1891) (w 0x1a8679886a10c2e 0x2e8e4f6841b0d5d 0x282a624cc9715cd 0x1e4264bcd93198a)) (q (w 0x2b362ee8797159a 0x30043d984d91b25 0x382617188151016 0x3b7e3f084d90f59) (w 0x1fac2138aa917bd 0x3b8e3df881f1ad2 0x87479dcf410645 0x3d3622c84c89e93))) (q (q (w 0x35e27a9c4e513cd 0x282c3d34d798496 0xc8c14f852d091e 0x3d5e1ee8a2e9eab) (w 0x4ee277813b0a51 0x1e943d48f571ea9 0x3d5635085e90f42 0x1e9c6c984d90f21)) (q (w 0xbfc7acc7a90f3e 0x364a7aacf5505c6 0x3d6e413882512be 0x3a8a7aec1511835) (w 0x124c175852d07ba 0x282c64b848f0f2e 0x1ea43ce87a71d47 0x1a84191829f0f4a)))) (q (q (q (w 0x1cec2f487a11eaa 0x7b47a54f5f90ba 0x3d6418283071472 0x3d7c17186a11eaa) (w 0x28e66008acc860f 0x3b8a566c29f192d 0x1e9c7048a391802 0x3d547af83070436)) (q (w 0x3a8c3ce43078c32 0x1cec191829f0f4a 0x312251cc7a910ba 0x2b34350830703da) (w 0x3cc43d48a3905c6 0x1e92183c6a1060e 0x112c0bc825b17d6 0x27d424784b10bfe))) (q (q (w 0x364c31384cb0a52 0x21743b087550bba 0x3cc456b81e505c6 0x1ea435083070436) (w 0x288c23843078f4e 0xc1c110821d1802 0x1a841838f490f52 0x112e0f28b32860f)) (q (w 0x19fc238c1c5173d 0x17a422587e31473 0xc1c5c882bb05c6 0x6dc63c4acd8d42) (w 0x3c0c1864ad782ea 0x24e404f80b29667 0x34a42078a09076a 0x18340dd8ef10012))))) (q (q (q (q (w 0x152c15d860f0956 0x392c52b860d033a 0x2b9c599826b04f2 0x112c0f281ed159a) (w 0x1a8415d8ad71722 0x395c306409f860e 0x6ee15d826b04f2 0x6ec63c856f04ad)) (q (w 0x2e442258ad7013e 0x1a840f683070576 0x2edc19b8818813f 0x241c6d9430788f2) (w 0x1a844f943b5912e 0x25bc705884493e7 0x209c4118cf70fc6 0x37bc1cc88e4959b))) (q (q (w 0x16540e289ad0b1e 0x14b45df86ae91cb 0x15942f288e49667 0x25bc43185670ab6) (w 0x28c43a1885d0e76 0x14b2472c62f11de 0x2396472848f1eae 0x20b42ca853d0ea1)) (q (w 0x1cec0e28c4f11ca 0x382c518874310ba 0x14f63cb87a504fa 0x2b32472c3eb06f5) (w 0xc8c14f86170a7a 0x17a404f89f30d42 0x2b364f68b328a7b 0x14f244ac3eb1129)))) (q (q (q (w 0x14f635089f31e76 0x1a8663f884512dd 0x28e204fcda7013d 0xc7404f853d05c6) (w 0x3fc40c409f8a7a 0x8243c9431d8f72 0x21524f9c09f0a7b 0x25f239fcc9d0e7e)) (q (w 0x6646a0497d8a66 0x1f7c24b87e29667 0x399463f88688fbf 0xc5d24b9f829e) (w 0x156c6548600974b 0x32725dfc7a50f46 0xbbc79e4c498b2a 0x1e9462487a298ff))) (q (q (w 0x2efa624c85d0e76 0x1ea25dfc85d0eaa 0x32a443a4c499892 0x1e4a43ac7a50f46) (w 0x312429c8c979666 0x1e4a4f9c9f3013e 0x27c4f98ca98422 0x1e5c177879093e7)) (q (w 0x382615a83229bdf 0x80c1048179126e 0x3ae47638786926f 0x257c43387a09c17) (w 0x3a8e4f98cf70c2a 0x2e7a763c55b0f49 0x3b1c40788211de6 0x21742ed87550bfe)))))))) (q (q (q (q (q (q (q (w 0x37407780d704f6 0x91c14a8297032e 0xc840a78ea30d06 0x27c4f98793041e) (w 0x3b3c3c74b9f99ee 0x33dc5cf88271062 0x27c3c9820f029e 0x18a477e8ede973f)) (q (w 0x176c3b089071bde 0x14dc2ec885d112e 0x37407786150196 0x91c14a8297032e) (w 0x53c5cf816502f2 0x1e4c10182090642 0x2e7e04f89f30c2e 0x2ccc0cc85d30529))) (q (q (w 0x1e4c1908209173e 0x2e7e18f809f13e6 0x37bc6718d091349 0x3426792855b091e) (w 0x28ce3f18a330f59 0x824570c20315c1 0x222a763c3231bdf 0x159c2b288670dae)) (q (w 0x37dc30286a10bce 0x3b1c14f82b50572 0x179e67b885d0eaa 0x179c41387111a85) (w 0x27cc04f87931d46 0x179e3d28cf7173e 0x217439d88451c3d 0xa7c7928d4e8d43)))) (q (q (q (w 0x1ea467b83111d8e 0x27c3c986a11da2 0x179e3d285e7173e 0x16545f386151ad1) (w 0x1e8a350c7eb0f7e 0x281476346d79a12 0x110c60289e49117 0xa5c2ec86150196)) (q (w 0x80c1868279048e 0x1e4c29b8b9f0646 0x179c4f9809f0c2e 0x1d8436b86a093cb) (w 0x179c4f9861710ba 0x222c3d289e5053e 0x24dc04f8793173e 0x179e04f8793173e))) (q (q (w 0x27e2f3809f1951 0x208a2f3cecb0f11 0x341a350c82518d6 0x80c14b829b0486) (w 0x26b439185448daf 0xf5c1ed83dd0662 0x222e1988ad88e47 0x27963f28c7f0f71)) (q (w 0x39da4f9c6e1067d 0x3cc43c94a0587ea 0x2e7e20d852c95b3 0x31ae6428a850f15) (w 0x12946618dcd0a59 0x53c0b38c6a98ff 0x341e0ba8e4e98d7 0x326a684cae519a9))))) (q (q (q (q (w 0x30e4e384f10186 0x17747a2861912bd 0x2f826a1c5e9104a 0x2de461f8f070362) (w 0x353e638895897c3 0x350c0b38c71184e 0x312429c8be1029e 0x1de2613c793013e)) (q (w 0x4ae3c68cab0256 0x19fc47f8ddd03e9 0x59c3c6cc710a72 0x14e45f085e90f42) (w 0x312461387930572 0x186473d4c27813e 0x19fc4478a851a87 0x17a441181670f16))) (q (q (w 0x53c61388050f8a 0x27c624853917c2 0x1f144238b328f8b 0x1a823e2cc490a72) (w 0x1edc3f182ef0eda 0x1f8c1778f5a8d43 0x376c0954c278f6e 0x223c3b081491906)) (q (w 0x2f84638867f10ba 0x17a435081670a72 0x53c624809f0f26 0xae4743412b8f8a) (w 0x35a629c8b328d43 0x31243e286a10256 0x1dc33c81488257 0x208c0b38c850f16)))) (q (q (q (w 0x35a40a787930bd2 0x31243e286a10256 0x1edc75987e28257 0x265c30a895e8cf3) (w 0x1f163db87e301f2 0x377617780f905a1 0x14942008f0b1505 0xd3445c80eb1266)) (q (w 0x241c6f14df78c2a 0x25a40b386b90f16 0x1f9c3dd8c851046 0x37dc6ed87dc9bc7) (w 0x31c41da4e4f8efa 0x59c72786151bee 0x1e4c2f4814f0f8a 0x27c624812b0c2e))) (q (q (w 0x1e4c2f4814f1bc6 0x35021dac12b0c2e 0x66414a85d30412 0x4ac1da83211bc7) (w 0x18647ad412b9892 0x27ac5cf43b58bd2 0x2db42a983490902 0x7945738195036e)) (q (w 0x1e4c1da8e230646 0x312417d853917c2 0xc8c0f282e3013e 0x28e43cb43b58256) (w 0xc8c17183b50f26 0xae43c643b58256 0x14e45f083b50f26 0xad4569809f1892)))))) (q (q (q (q (q (w 0x1ad21dac3b50572 0x24e465a4553810a 0x208a3c6ce391c1a 0xd343c647c58f8a) (w 0x3e42a9879a8f1b 0x16543dd45538f2e 0x1eb423887371e9e 0x18543e2878d0aa6)) (q (w 0xb8c0f2830d1d82 0x11c63c985e90646 0x30ac2aa828f1171 0x376c3be4553869a) (w 0x174c6a047378fba 0x174e6a780dd053a 0x174c39b817b0cb5 0x2b546388a231e56))) (q (q (w 0x31fc2c385530c2a 0x17a423882b90f8a 0x27c1da86170f26 0x4ac49b812b1892) (w 0x376c3c3412b9892 0x17a41dac8011046 0x11c60b281610f26 0x4ec2238ac50015)) (q (w 0x3bbc08a8111076a 0x89c0f381e11af2 0x1e4c2f482b9056a 0x2b4c17f84710646) (w 0x11c419182b50572 0x185c17f853917c2 0xed60958c49013e 0x4ac238c1650f41)))) (q (q (q (w 0x1cda2e9c7930bd2 0x1e943c98c711b96 0xed404f853917c2 0x38240bc465b9892) (w 0x174c35087379802 0x196c10a83b51892 0x85439b465b8256 0x1e3675e87e28d43)) (q (w 0x161c43b8329152d 0xcba2a9cc2b0aa6 0x174464d89c7162a 0xa3c0748d4101b6) (w 0x122c4f58c408b0f 0x79c09d85870186 0xad43c68c01044e 0x17a452e82b90aa6))) (q (q (w 0x1e943c98c49013e 0x30c10d86a08187 0x4ac1da85d30cb6 0x31241048d688187) (w 0xc8449b412b8186 0x3124061812b1bc6 0x123c57840c38f52 0x85c10e8e988257)) (q (w 0x33c414e413b8186 0x4ee190813a876b 0x5522a9c0dd0ad5 0x31ba09dc0c30276) (w 0x28c43a581558bba 0x1ef46ee87e88b0f 0x295c11785e70b0e 0x1e4c33f865d043a))))) (q (q (q (q (w 0x59c0b283210b0f 0x4ec061814f15b2 0x179e15a8c108ba7 0x161a32dc2170e6d) (w 0x8741108a231e82 0x1cda09dc13b0186 0x4ec0618217043a 0x200209dc7a90ba6)) (q (w 0x1c1c06e8a1d1e2e 0x257c3db88971592 0x161e29c8817121a 0x1bc685892518e1) (w 0x256406e8b6c8ba7 0x1a860a78321042e 0x1cde1be834d13b9 0x161c0b385d30d41))) (q (q (w 0x4ec2f48619029e 0x17a4238809f0186 0x30ec5e445878f26 0xbbc07c87e3184e) (w 0x1e4c2f487e30f6e 0x53c1908e828d43 0x3bd23e2c1670ba6 0x1a8245cc34d080e)) (q (w 0x30c09d809f0f8a 0x17a423885870f26 0x236c75d44718f26 0x3d0474145878ce2) (w 0x88410e85d31446 0x30c04f813b0f42 0x8842e9409f8bd2 0x87432d809e8277)))) (q (q (q (w 0xcba04fc0c308e2 0x11c627284e719b2 0x19e204fc09f0f25 0x306a2e9c7930bd2) (w 0x1f843d6877d00ee 0x19e41908f428cf3 0x225c33f89070cba 0x174c30a8167029e)) (q (w 0x174e04f86170f26 0x225c48385071d61 0x5940b087e30f0e 0x185c3c985e90ba6) (w 0x1de2283c14f013e 0x36cc03b814312d2 0x241c32e8f0d0cf2 0x288c2e9c8970cfe))) (q (q (w 0x185c30a87930442 0x87432d809f0186 0x1f7204fc0c30a0e 0x247c55584bd0e6e) (w 0x1eb433c80fb0ce2 0x632283c7e11dbe 0x19f434e86870002 0x19d447788a28003)) (q (w 0xae4683465b9b66 0x30c108809e8573 0x18603083b8813f 0x208a061cafb067d) (w 0x1a864188811092e 0x14fa39bc7df0fd5 0x288429980dd161e 0x1f1624787910f4e))))))) (q (q (q (q (q (q (w 0xcc42e289cd0a89 0x1f7e244848b083e 0x31aa49bc17b03ad 0x92c6c749cd82ca) (w 0x29760ac84f69473 0x266e2ad899b1e6d 0x93c6c7486f90de 0x244e074891295ab)) (q (w 0x23e612688f913d1 0x27a612580e913bd 0x1e9456cc59519a9 0x2efc43a873b0bfa) (w 0x2bc630b887590ba 0x3b2443386151901 0x2f9243ac875013e 0x1b043b08b290a26))) (q (q (w 0x1e943cc82e910ba 0x2bc443a849d0f2e 0x2a8c4a14875813e 0x2ce2578c8671bd2) (w 0x1e9a57dc29d01a2 0x4b63c8879f025a 0x2c3e3ee8e810ffd 0x239a58ac5b70eb1)) (q (w 0x1e72473c2ad0556 0x2ce624784970912 0x3743cb83710f3d 0x2efe0ad8eae973f) (w 0x1fd2608c15b0fd9 0x354c3f64c1b82b6 0x21d43d44c278fe2 0x219c09584ba90eb)))) (q (q (q (w 0xb1a095c8970e0e 0xa74069818f04e6 0x3a4127843f15aa 0x2b2406e812a95ab) (w 0x1b9e37385089857 0x34c261dc46b0271 0x3106223832b08b2 0x170421683a11789)) (q (w 0x35541788589146e 0x1dbc3a68a311dda 0x1626409885d0ec2 0x2f12454c8a90e21) (w 0x17042df85610182 0x2fd426d85dd0bfe 0x1d543a687431622 0x1dbc51888670d82))) (q (q (w 0xb2413e885d0a66 0x207440584971032 0x27c30b88a90fe2 0x4b609687929623) (w 0x1e42036c3fd00d9 0x32946158bc581f6 0x14c0254c499622 0xf5c1a185a68097)) (q (w 0xa7c7654c6b87b2 0x102c6354c7f9576 0x15ac3bb806f0f36 0x14cc3ef80dd12b2) (w 0x123c3b7874d0e4a 0x1e643d387a318fe 0x21d404f87930e22 0x1d1466547df9622))))) (q (q (q (q (w 0x8040c78cca98d7 0x31fe06e895900de 0x111c1958c6b06ad 0x123c63f84890916) (w 0x2c440048875146a 0x31243ef81d11b16 0x257c73f47df8c2e 0x1f7c3cf4b118f6a)) (q (w 0x203c29985888fbf 0x13b424b849b093a 0x3126287895f10ce 0x13b2635c9e90015) (w 0x204c26885330b12 0x125c24d849d101e 0x9f42c4c7990e22 0x109c7214c7f813e))) (q (q (w 0x31fe1648c7e9903 0x2aec3fa88730ff1 0x1c44247848b0662 0xa7c0748b5902f6) (w 0x27c63f800b1472 0x2bc23efc6170fbe 0x282c2ff82ad0ac2 0x2bc63b7884d0bba)) (q (w 0x1f6a3efc7df0f3d 0x31044d54c7f9d02 0x326e156831a9883 0x1e643d382e91e5d) (w 0x32d63ef809f0f2e 0x277a683ca0f0f35 0x32d45cf8b390baa 0x1c443ef8897120e)))) (q (q (q (w 0x341c1be8bee9a63 0x2e7c59c841f1422 0x225c276890707ba 0x1f7c698871109a2) (w 0xca41d489c48fbf 0x1a9a5f7ca9907a6 0x2b540054d0785d2 0x1f7c6988cb51152)) (q (w 0x1f7e30c879f013e 0x1f7c3cc8be50f2d 0xba43cb47df813e 0x1d6649f87589153) (w 0x1f1429985f716ad 0x241c3cb87a30f4e 0x17de3b78725112e 0x3b923e2c98f07a5))) (q (q (w 0x204a49fc00b021a 0x23543f7880b1892 0x9f4635893f092e 0x204e16487df013e) (w 0x4b256acb111039 0x4b63ef88130222 0x2072409cb9f1671 0x1c443f8881915e2)) (q (w 0x204c5cf875895e3 0x4b444b890715e2 0xe04459412d813e 0x96c2ff82f7084a) (w 0x177435d88d7097a 0x1fe43f881790f5e 0x241438987010fea 0x146438b884d0e2a)))))) (q (q (q (q (q (w 0x14644648c13194a 0x4441068207194a 0x4b43ef80f5013e 0x237c588412d90ea) (w 0x143c2c487f1103a 0x4b449f42f78592 0x21643cc412d8fbe 0x4443cf87a70f22)) (q (w 0x12222c4c7df013e 0x9f42c482f71322 0x4b424787df013e 0xbde61587f0825b) (w 0x32942878c2b15a9 0x2c0888ca505ee 0x27c09680cf0892 0x4b630d87df01ea))) (q (q (w 0x3a2217bc4df0f5d 0x28cc43382f705d2 0xf7451545898a1e 0x1e4c10988691d9a) (w 0x162607a81130b12 0x28cc4338b2505ed 0x1624005810f0a1e 0x107c2fb4589971a)) (q (w 0x1e7407a8f2d1672 0x244c0058113092e 0x162424784970f3a 0x21d404f812d171a) (w 0x39c43c2412d8fbe 0x14402486468b13 0x1c5630b812c8bef 0x1e7c3ce84971469)))) (q (q (q (w 0x4ae268812a8e2f 0x4ac3f88be50fc1 0x27c33f888f173e 0x1c5438b87df01ea) (w 0x3b22095c12d0c2a 0x355a095c12b013e 0x1c563f6812d8a66 0x108a38bc12b0f51)) (q (w 0x102c70144238856 0x25b42538b428fbf 0x204e4d0896c8ff3 0x2d9a46bc38d1395) (w 0xd2c19784e719ba 0x12246b8848b086a 0x142c07584a70ff2 0x1fe649d834b92da))) (q (q (w 0x129c245834f13c1 0x25b41a587f901d6 0x13a40b2852a8697 0x1cfe2ca873e8ff3) (w 0x237e1c68c5707a9 0x237a49fc9c712d9 0x1854003893f07f6 0x3ac1a7848b12da)) (q (w 0x2540eb48df8a16 0x1446f893f832e 0x122c21a8b1e91bf 0x26464b689c71486) (w 0x14344028ca70e7d 0x28d628688029467 0x290a519c48f1465 0x25340758a331e36))))) (q (q (q (q (w 0x237c6898a350696 0x185428580eb000e 0x237e28688048697 0x26421a5c6190695) (w 0x142c0758a47071a 0xd2e1a58dad12da 0x2b141a9843b1781 0x36a4285834b033a)) (q (w 0x30e422389c88697 0x1c57b4991800e 0x155467282989467 0x2a2aacc3f0bae) (w 0x330453645d78696 0x290e0b28cf31baa 0x1284240811f07a5 0x1341ec4ac592da))) (q (q (w 0x2bc65fe816895ab 0x36a257bc5eb14a5 0x107c5274b118c2a 0x296c62285ff0662) (w 0x1d9c41e8749109a 0x156c299862d0ec2 0x201a41ecb170ecf 0x10d45264a4f8a1a)) (q (w 0x17744be4b1f96ce 0x25b424784a7129a 0x20f62ee883c92fb 0x1212592c4a51711) (w 0x5ec4354b399e8e 0x33414b829d053e 0x11f426480490016 0xf5c56283d30662)))) (q (q (q (w 0x25b431689c7071a 0x47c2ad848f0696 0x26cc3d4896d0942 0x180a435c96d094a) (w 0xa7414f817b0eb6 0x12400580cd052e 0x2b14198847d174e 0x271c1c683d707a6)) (q (w 0x123c1a5896d0c5a 0x20bc29989b3023e 0x128443588311ace 0xa5a3adc96d094a) (w 0x43c06689e50eae 0x11f45d380490016 0xe341eb83d3158a 0xd2c4b6862d138e))) (q (q (w 0x20ac2ee848f0c32 0x20b44d9811f1622 0x25b425084a50eb6 0x1e4a087c50b1622) (w 0x1fa43de865d12d2 0x5ec29987470402 0x165445d88610b56 0x1e9430c855b0c5a)) (q (w 0x3d42eb8113009e 0xcc41e683cf0992 0x244c5888435090a 0x25b429383dd0a16) (w 0x25b4293811f021e 0x26c424245d7821e 0x1d5e27384e50986 0x307c3c9475b92da)))))))))) (q (q (q (q (q (q (w 0x13c3df86b70e46 0x13240b283cf01ea 0x196421a87fb090a 0x47c2ca85330722) (w 0x20c441987eb0016 0x14a42eb83dd029e 0xd2c4b6875b0a4e 0x43c48986191622)) (q (w 0x1cf44f245d78a16 0x47c21a84c90226 0x25b4316852707ba 0x1d5c1c888290c32) (w 0x244c2eb882d0016 0x2c441a5896d021e 0xbbc3d8410f8a16 0xdf426487dd11a6))) (q (q (w 0x21b44b2841f0782 0x1774299848f12fa 0xcc43a48b388783 0xf742d588610e76) (w 0x132c31383c10a4e 0x177441e85950ece 0x293c4a6855b0a66 0x142c0878a3511be)) (q (w 0x2c441a5896d0c5a 0x23440b4410f8c32 0x39541e682bb0992 0x294c21a85ef090a) (w 0x204c2048401023e 0x142c2538a551226 0x1864588834b12da 0x349c4e843c1821e)))) (q (q (q (w 0x16ae4b6811f1396 0x16ac2538c470909 0x139c27284c3098a 0x2c441a5896d0782) (w 0x130c68143c1821e 0xcac5aa89d10a4e 0xf044798c73163e 0x36a4588896d021e)) (q (w 0xf065aa841a821f 0x3344ef81fd0539 0x11f45d380490016 0x139c4ee83d7158a) (w 0x129c25287710b4e 0x43c4b684070696 0x26ec19740cd8a16 0x268c27384e5098a))) (q (q (w 0x142c087896d019a 0x43e09c8168819b 0x512066c0cd1b51 0x1f74641896911ba) (w 0x3346d641458f62 0x1f7426c8be6819b 0x1322261c7ff0f62 0x11142d5c3911456)) (q (w 0x14e446180970012 0x2c5018ac28baf 0x2a445c46b78a72 0x21e45958c3f0332) (w 0x129c2528b930d6e 0xd341ec804d1b4a 0x3341a5896d11d6 0x14343ee46b78a16))))) (q (q (q (q (w 0x130e75584c28e47 0x51235bc6b71b59 0x6643e18d0b0a1a 0x14a430c80dd029e) (w 0xcbc21a848909ca 0x10344e389e10822 0x25b420380cd11e6 0x16cc2a841458d6e)) (q (w 0x1adc0668539028a 0x1f0c6858690828b 0x13240268053127a 0x59408987230f32) (w 0x10d406681450c32 0x14a40a789130016 0xcbc27288f3138e 0x27841a5840d0822))) (q (q (w 0x185435b896d080e 0x1adc4b6840713c2 0xd2e21a811e828b 0x14e45f084a71506) (w 0x3340a286b712da 0x2d74307450d9b5a 0x122c29c8a8317c2 0xd3428689c71e3e)) (q (w 0x36b41fd80cd028a 0x516285896d0d6e 0x271c286c4371505 0x36b41fd80cd023e) (w 0x3360a2896d0d6e 0x51406686151275 0x5165308e86819b 0xe4e00480c70725)))) (q (q (q (w 0x1e52348c38d138d 0x84404b46b7819a 0x1cf64c481670e47 0x180c3aa874918dd) (w 0x1adc11c87a30e7a 0x1ea44b6862d0bba 0x16ac30c87970f4e 0xf5c4b68a470a56)) (q (w 0x23ac1e9847d1b5a 0x129c2478dad0d22 0xa9c3ca462d92da 0x7a60f485a48d6f) (w 0x4bc05381e700cd 0xf5c26489c70772 0x16ac4b6852b0d22 0x19e6d6862d03d2))) (q (q (w 0x36b403384c71739 0x47c4b640678a16 0x19c285896d0942 0x31c66340679b5a) (w 0x122424283cd0992 0x36b429380cd086a 0x149c08f896d00ce 0x142c4b68dad00ce)) (q (w 0x29e153879880cf 0x36a430a80671b51 0xe9c54b40679abe 0x1af44eb40cd91d6) (w 0x7a61f58658825f 0x1fac418807b1129 0xee6404878f0f8e 0x149a0aec15d0eed)))))) (q (q (q (q (q (w 0x5743c843cd93a6 0x2cc0f3806a82bb 0x142e17a89a480d7 0x182c14f85db0d4d) (w 0x15bc5a245a58c26 0x1eb428587e68b57 0x18b60d685508a17 0x29d232ccdb50ade)) (q (w 0x1a462538aa7086e 0x1a9e22d84670bb1 0x116c2338a8314a5 0x74444e46bd894e) (w 0x1d261ca83da8e7b 0x1e4a3abc36b0909 0x1b9c66f475b927a 0x1d9e3f087dd0dcf))) (q (q (w 0x1efa3e1c9890f95 0x1f5a3e3c831132e 0x12123f4c7ab132e 0xdd41b5860b0b92) (w 0x20ae5548cde9027 0x1ebc3f6863101fe 0x19c3fd87db0fe2 0x21860338be4907b)) (q (w 0x1b04435c637062d 0x3b4a436c2d30d66 0x241448f88958976 0x305461748b980ce) (w 0x155c1d789c49177 0x121422d85d109f2 0x31c432d48d19982 0x234e0338793029e)))) (q (q (q (w 0x20f446fce731a0d 0x53c26588d30442 0x120c2ec85db0c2e 0x287c66083570a8e) (w 0x151e0138a810a46 0x18c459d822118fd 0x1f243f087eb0a0e 0x37401383570a8e)) (q (w 0x22ec468814f1982 0x185c3c98523143e 0x2c74005450780ce 0x116c27c83af138a) (w 0x151e6608489087e 0x141c0eb80a90131 0x185c4688547004e 0x141e2918a1f1176))) (q (q (w 0x323a2a3c0670cb5 0x151e033854717ca 0x1f943ed863711f9 0x19c2a38ec30f92) (w 0x1e4c10981688a8f 0x172430783210a8e 0x185c2838ac1149a 0x141e291814f1982)) (q (w 0x3542618da30ef1 0x3bf46d88671120a 0x59c033814f124e 0x22d42f988df107a) (w 0x176435385db13c6 0x153424480dd1502 0x33c40058357087e 0x132c0f681d7185e))))) (q (q (q (w 0x141c30b814f1982 0x1fa459d87c681ab 0x174a2a3c0671b62 0x20f40b383b90c62) (w 0x132c06a87930a8e 0x19c2838617029e 0x2aac3198aa881ab 0x1f843ee87ad0fce)) (q (w 0x1b040d343b980ce 0x15366d98547907e 0x174e03386170772 0x8e011801f0915) (w 0x174c41e81670132 0x132c1dc80d500de 0x356283814f0c2e 0x36c41dcc1c5117d))) (q (q (w 0x169445d81d70f26 0x34aa2d2c2e9029e 0x1fc43f685950c66 0x174e03387f70f5e) (w 0xbbc3d88cdf0f69 0x19c446d891f05a6 0x17ce0338db11dfa 0x22ec32dc3210c25)) (w 0x3e3c61703ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,145141507874825),(14,7674741838959682371724),(17,118761685377159),(22,1008923428546789520),(33,544755279439118145865691332752),(37,114363102224523),(48,71334740861516989502693515),(51,95),(53,515044717463179285298995609736),(54,72845492303143909704466573),(58,100949106390483070995275783),(77,113261375783055),(78,14362787991),(79,1116998822741934174),(83,105561236906039),(97,25994783138088232987738118),(102,8523391177432659263695),(106,2765623196467464755517228466222869534523752586),(120,13577312604388663763017),(121,1657386792259280973),(133,27202970889757340920266758),(135,544751652661609759083127242892),(142,68010231737543660301041803),(143,123709286916303),(144,119859250946183),(149,614087779472288341232139903070),(150,13355960679953819361322),(151,75264561576132710787383496),(154,101716369670293),(157,72846304040971588199637007),(162,8929264587446643253417),(170,1666398390298927154),(174,85771571175457),(175,436900846807556125),(183,911232676960712175905661231149),(184,222104838832168),(191,31131758528153741401669642),(193,38689094481296608926752810),(207,8523413684433464967302),(211,175926223003680),(221,9187564022333110149301),(229,17531121683048928624328710),(235,837765749099577482),(241,103915929821352),(244,4169319980767008522257),(245,544755278406032920444406988938),(273,864795043982278800),(276,131954281660560),(277,1035933475129811008),(287,36272091640008663909163026),(288,34456525915544701768908806),(296,837771247530205330),(299,599232499111769452597506064552),(306,1819518574713471015),(343,2361439976303886696488),(344,36270172939919374458191912),(348,8929093428670369226921),(354,9150454358654328406176),(379,864776896872423488),(380,19345063877848428003524636),(387,6937153602757642903437406078885910),(388,105565801365660),(389,569519219266552935536223912070),(398,8486484144393913065499),(403,25995004526041467670028294),(421,8302021239699354034383),(440,1288079525166710806),(445,12322888959833724805134),(447,27506161805062804009533446),(450,127007620407462),(457,66499000698578074529357971),(471,130307229155533),(474,7969961814379671502983),(476,292766414526480410),(480,75264561576121164908560528),(486,1013430327178821832),(496,12618090910408166268998),(507,29017319088589939268976656),(519,123709286916241),(524,12987016787981905813536),(528,225331384349031170059056332806),(529,34759827421229969580310534),(549,1121502422772441271),(554,7707632598309672750977353947643976),(568,1085494518890602715),(579,972895731106103367),(582,9187573050424830730423),(591,4427619445341766123592),(609,940906973449774146599471022158),(629,121510733349021),(630,4722803383716721328160),(634,123160135155868),(635,106389641527148872540094481),(637,12987052816778052313120),(638,614090803299830711702534963232),(639,12987052816778924777545),(640,3579078221850168524822),(641,856757874586225719177231654945),(642,856689267197407851383156326406),(643,2709868611212202830155681463544389176613109898),(644,1504252308690165830),(645,114856808138300450954289210),(646,8966158070098450620623),(654,1711431636585504828),(670,12953395246),(675,157784281145376),(678,65892212976522390462005262),(681,680113917779107872),(682,330794342172799683370721218246018749218966),(689,13208413748962376736809),(693,576504186167099414),(694,891425031574052344718489354278),(696,132506654998729),(707,10589548093281921859631),(708,8043708236831950323793),(722,22747050306228508297523669767409664301685616943163),(723,9150670554527931392200),(725,75264524642109967430238414),(743,134704335896755),(745,72543592885140974670970939),(747,22107799465530401437323982282089582901194344489094),(755,869295345544462493),(756,7121267441558950232111),(761,539804122563934467860025573398),(763,8486466158036507517062),(764,940945655755205035361619640377),(784,931042135440921993162158219320),(790,127558852821161),(791,28455207006),(802,213856219643910),(803,8486466158039661658246),(804,216055242899462),(805,218254266155014),(806,213308745809960),(807,220457719136328),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,3449143),(812,9187564043226314096814),(813,1121523865061171361),(814,3547451),(815,3121439),(817,3350797),(819,3514641),(820,3547409),(821,3209985700644520198170),(822,119861331779735),(823,1013430876934668495),(827,213310893555784),(828,708167595791297950662873440288),(829,1116992770998689846),(830,216057524879400),(831,28992077918),(832,3187015),(833,12953485487),(834,3186983),(837,3350823),(838,17531343052985563827470346),(839,12802463769505168965646),(840,616567590700005037278085365960),(843,1364642366287429646),(845,38689795660247136815333390),(846,34456378341592113233592338),(848,9150666047630171045977),(849,136355549028417),(850,2629943),(851,1094498969097773234),(852,31435871654542306642878486),(853,3547447),(855,9150598488137800417440),(857,3383611),(858,270248416389578766),(859,100063678832697),(861,1711434386572542012),(862,616566683415326501548989210824),(863,175926223003704),(869,3547457),(870,218258695880776),(871,3099395317538511470598),(872,3318087),(873,3318109),(874,842269349062525062),(875,7121285486749557317782),(876,224306009833544),(877,1288077325875019802),(878,1288077325875019790),(879,3394610780563317194774),(882,13614120508748389236750),(883,3394610781114415497242),(884,3481935),(885,3514703),(887,3187027),(890,3383639),(891,2842967),(892,3449175),(893,3514711),(895,9187568539678377894089),(896,3383643),(897,2842911),(899,3514715),(901,29017651170518961222123548),(902,64685206127272410331078795),(904,53332421574688),(906,896330855206393167322034995242),(907,74961887142613322904117342),(908,3023201),(909,4722789854223926706202),(912,4464639043075850993704),(913,8892199917430521282694),(914,3449191),(915,13355929148158552530991),(920,2974017),(921,486429445646049294),(922,3481963),(923,9150593984536695742522),(924,576509136654090295),(926,69520134529876093897367686),(927,544999334170386520),(928,126455515504774),(929,3416427),(930,932341341543014539),(932,8043712773423704948874),(933,3416435),(934,3449203),(935,297140974715045566830726447156),(936,1630365194092240943),(937,53332421509152),(939,972895731106586825),(940,599232500034115663481835536518),(941,1040432130646196270),(942,1824024375511933004),(943,114363102478407),(945,4722852923312622231581),(946,38688983926947801589170246),(947,539804123670739123829350023194),(948,38689795628729639025442895),(949,8486484158686758821927),(950,25569525854),(951,28186771550),(952,9150670554527931400392),(953,38689869442725882091987023),(954,544997684567408734),(966,67707446794726305231011887),(992,819750799357165583),(993,1116998272918487097),(994,1085484072322023622),(995,41377150529194277755395542809991823498),(1007,1085487920612253835),(1012,594266230737573512181344231450),(1020,1013430326641827997),(1033,9187573042178493653193),(1045,4722789871818260471834),(1050,14832836817),(1051,113813011112078),(1052,1612398074985767010),(1053,166029410254865),(1054,614084153543640965401828622400),(1055,3383583),(1056,2629919),(1057,2941231),(1058,9150621011627119288416),(1059,127008761110697),(1060,986406530055766216),(1061,38689094508318755238625294),(1062,3449209),(1063,1008908577555570715),(1064,3383599),(1065,12987084341976047943712),(1066,13872496542763753201752),(1067,1035947773545725979),(1068,4464630029827000500253),(1069,34155733486838173420224534),(1070,27717009502),(1071,3088695),(1072,4362559520),(1073,4722911482202540408888),(1074,1418704259151396924),(1075,4722803383716721393696),(1076,4722803383716452892704),(1077,1441187618913452064),(1078,19647258443769736394440730),(1079,911196412949367622705838170209),(1080,3481959),(1081,4722884453457950457894),(1082,74962256289190917616443486),(1083,1117024664621293736),(1084,9150666051479267770566),(1085,972895730972352647),(1086,111610229284998),(1087,1040449725315334286),(1088,977397681265098894),(1089,1085481323139809415),(1090,4722911480553876996176),(1091,119860392173706),(1092,116562259992721),(1093,118761684787223),(1094,7637843844463923937414),(1095,3547423),(1096,13614057431961165742088),(1097,1360143716006092842),(1098,7708172376438412624933021540646938),(1099,28723642462),(1100,157783073046542),(1101,114363101986887),(1102,8486322025257252274310),(1103,101167351095319),(1104,1288079525166710798),(1105,166030215602190),(1106,123154966519841),(1107,12685050024),(1108,12482781245),(1109,111225898316026437010325561),(1110,1020099166546597750554042572832),(1111,1013423728900579470),(1112,136355079839911),(1113,36573880323514957748928556),(1115,1657391190910009385),(1116,126039372113815773852958746),(1118,3468199578131773997070),(1120,27506272503542194532073478),(1121,1044962122311065775),(1122,32644576221327636767703069),(1123,1085491219751624864),(1124,3514721),(1125,29319919527920163474604064),(1126,1085491219751575712),(1127,28412708595820634780811278),(1130,102814874558598),(1131,9187491979034602627275),(1132,232760536037143348928926007322),(1133,3416379),(1134,2580767),(1136,3121499),(1137,7121280983149728497820),(1138,100949475365900790123339790),(1139,299614435835041842712264810553),(1140,1013431426891784399),(1141,1040449725382910154),(1142,1094495120471548102),(1143,3481903),(1144,1396217593001721878),(1146,28413003779752411122581526),(1147,136902151184556),(1148,73450729886136376067539078),(1149,4722789847075960176654),(1150,4722830405312002252814),(1151,3547439),(1152,1040432131183337622),(1153,9150593984536427307062),(1154,3416445),(1155,3514655),(1156,9187573042176412975271),(1157,9150593972441799458873),(1158,1008926173768187931),(1159,38689795628729639025369120),(1160,106114953109672),(1162,1794162),(1163,986402131471908998),(1164,15435980899),(1165,842273747645841542),(1166,3383631),(1167,3416411),(1168,4543799540227452726747481758023706),(1169,16644571265),(1170,1040449725382910094),(1172,2744607),(1173,2951834874649145196561),(1174,16644833409),(1175,9187451427389522673724),(1176,1966209),(1177,7674777888649368436870),(1178,68009899709672679297040544),(1179,837765747488931879),(1180,1013423729370775712),(1182,1040432130981970062),(1183,7637789816663504404615),(1184,8929260079443331440723),(1185,576512433712496672),(1186,51681408843805),(1187,8929206021953145167936),(1188,864793938631483456),(1189,13208413754460270542886),(1191,3468199575932750708750),(1192,1085495067505434797),(1193,972895731307430035),(1194,134702658117778),(1195,1035930179346415643),(1196,576512431497592846),(1197,72543814295617704243101838),(1198,3481969),(1199,123159933321309),(1200,1080987070167130256),(1201,3383659),(1203,1040445877024571527),(1204,1414162721741709338),(1205,981898531508961418),(1207,4722911475605470642232),(1208,113812742193233),(1209,12416614571),(1210,316932297315501120111107112986),(1211,17833685210871661313736710),(1212,1918659564040838266886),(1213,1918673076490464280582),(1215,1360119526213337102),(1216,199025228611682),(1217,936862532081139847),(1218,1666398390298755122),(1219,34457559077345613054541842),(1221,1116994973847191595),(1222,12482633771),(1223,132505379938511),(1224,8929206034605582499975),(1225,981870486714032187),(1226,13208332681418425950255),(1228,1711431637323751453),(1229,911196409776455580584929714273),(1230,1103514961828012178),(1231,4722789854223926706223),(1232,1013430327178813600),(1233,1085491220020134095),(1234,208914793332796),(1235,101167351906355),(1236,8486470663288824971407),(1237,8486470663288824971398),(1238,24696987728),(1239,1040449725315760270),(1242,864776894657568827),(1243,995413729243398294),(1244,936862535503896711),(1245,1085485721589465289),(1246,986404880519880904),(1247,133056478109894),(1248,1080969475833266320),(1249,136355080093896),(1250,9150670557827942711496),(1251,123709622509772),(1252,968389382498336903),(1253,136904298930380),(1254,708174246322318525155548987471),(1255,121510196502728),(1257,123709890977992),(1258,136903694680169),(1259,9187577558973267247304),(1260,136903694680233),(1261,233653469265962),(1262,1085491219147604166),(1263,8486326530506415587462),(1267,132506252378321),(1268,69521167570066619963170950),(1269,123709555318944),(1270,1117016417008984224),(1271,7261870236196289693586831184281622),(1272,1013426478418329745),(1273,15052930516600733884422),(1274,123709823721632),(1275,126447528566823),(1276,119310837670039),(1277,1094495120471548054),(1278,136905573990569),(1279,819734300642893839),(1280,968374535333232778),(1281,118209782145162),(1282,8043428996612623147089),(1283,53330676514872),(1284,1013430876196315281),(1285,544998783139381304),(1286,4722789871818260496410),(1287,576511335945879631),(1288,53332421525578),(1289,1121520016703504534),(1290,1441187618644819997),(1291,8855450584058294812829),(1292,15906611372),(1293,199019188731978),(1294,1558296054712623133),(1295,132506722214096),(1296,10551960980964577091606),(1297,10470162465),(1298,1040449725517127830),(1299,96218677321870),(1300,7674777888649368625296),(1301,114363102093451),(1302,1085494518957400233),(1303,7584071760),(1304,27918336094),(1305,8929206034601757237383),(1307,576524531226361948),(1308,968376736571383955),(1309,1855553423006335036),(1310,108208048306936699987705926),(1311,4722789853673566847002),(1312,4722789852024635015190),(1313,338961118958639605744466128853455884140705),(1314,114363102478471),(1315,1085491219147604103),(1316,1950088878576943126),(1317,136904768421977),(1318,8486475169637500305608),(1320,8486466158589753508040),(1321,75264635363109005894017224),(1322,1121520017039089872),(1323,8486331036855090659496),(1324,132504104632492),(1325,13208413754460270772294),(1326,12987016787982040104977),(1327,101716839465128),(1329,1121523315976364201),(1330,8560329705974331457736),(1331,1040455772629491847),(1332,1121530463808970968),(1333,936862535235461255),(1334,1080992019110232231),(1335,1558296054712582203),(1336,123709354016928),(1337,891425031574052344718489616454),(1338,75264118786712700272099528),(1339,1396163716999209010),(1340,4462635249165255837419295248351370),(1341,132504104632488),(1342,132503232118929),(1343,16174710929),(1344,98416425255046),(1345,1040450275608510671),(1346,1288072926284955665),(1347,874050957662513207375844466702),(1348,101167352135815),(1349,1121530462130938039),(1350,1117012562409168989),(1351,8486515704233438339277),(1352,10551947485560401297437),(1353,4169319985712998858769),(1354,2914918868503589240846),(1356,981899081869263046),(1357,132506722107596),(1358,1842020077893926918),(1359,224855966539786),(1360,15090724729618744590346),(1361,224854490456104),(1362,38689611147776452572176413),(1363,9187573055923462799573),(1364,23287824478),(1365,190221619159069),(1366,123158188392481),(1367,1117012018962473160),(1368,4206317070394803175430),(1369,1013430326641533073),(1370,123708816728209),(1371,95669055742095),(1372,968382784086392978),(1373,576512433712463904),(1374,186368428949510),(1375,25390246441298028774383656),(1376,1121528813870358736),(1379,9187573055923462873301),(1380,576512431497625622),(1381,111834788989416825252872242),(1382,74961702832842558601289888),(1383,106115489857593),(1384,492728548786953075409384194062),(1385,106114953052305),(1386,936862535571259531),(1387,1121529361075724457),(1388,24696987752),(1389,27506272508047443628711954),(1390,33853797224878442478633000),(1391,15680196381248863199246),(1392,869298643676758173),(1393,34156176172663297475444776),(1394,4169455099202062680104),(1395,72542670448848202592682128),(1396,4021768552223655493672),(1397,1657395039200673872),(1398,30830486416546749686562822),(1399,75264524642109967228846280),(1400,68010047283621420145582224),(1401,38689795660247138023440416),(1402,190221619183645),(1403,616567590663134072626495529160),(1404,7627077366491404415415201427030088),(1405,8929174493463661822102),(1406,1711438234930520156),(1407,856719797112265680849350508615),(1408,8929206035155875692742),(1409,1666456668710273139),(1410,132506990485703),(1411,12322848430735546228806),(1412,1094475326778867880),(1413,12081004711),(1414,116008611299462),(1415,539804123670901261113053413398),(1417,36271648864101102483046444),(1418,569508639874179046496250413171),(1419,1711434386572714076),(1420,30829305680793252013359110),(1421,127008761258150),(1422,1040450275608019079),(1424,1085491220020101280),(1425,1441218405574598697),(1426,8929237561452778873033),(1427,1121529912375042229),(1428,940931148387079202435282509884),(1429,1085491220020125856),(1430,1089990971021205705),(1431,8929264583050610270409),(1432,118761684885527),(1433,74962256293718160435437736),(1434,116008611340426),(1435,8560329705972183711912),(1437,544987236320862240),(1438,1540294300318351379),(1439,136903762043084),(1440,1121523315976560841),(1443,1121529363693281496),(1444,9187568552323835470040),(1445,1121529364297220297),(1446,5050919226832315608065118324506792),(1447,11806492703664504242208),(1448,8117409665079062012051),(1449,59485386977857125768675234441385836614),(1450,136905439715529),(1451,4722888963654916227154),(1452,842273746773524627),(1453,1612416766616059942),(1455,9187568541327712297144),(1456,7858853456289592868936),(1457,10403111055),(1458,1121520016703463627),(1459,75264561576132710451806408),(1460,3579078226248617910304),(1461,842273747646120104),(1462,8523238036351483216022),(1463,1121498024323154088),(1464,132506655072457),(1465,1657386792259428431),(1466,8966153550553824026798),(1467,100065692762251),(1468,1044962122311327951),(1469,9039994583788690014368),(1470,8486479672687237652682),(1471,1121515068766748853),(1472,932325396946477190),(1473,113809252556943),(1474,9187564044322335940742),(1475,6937391252185562137352696987500616),(1476,8929206035155875651785),(1477,59485062437019035034756677438475403335),(1478,120409073868934),(1479,819750800968704143),(1480,1121502422705299616),(1481,121510599155912),(1482,8855486620551492485288),(1483,1094493471136735379),(1484,132506722107595),(1485,9187564043225576104141),(1488,12685041832),(1489,614090803336724210853124243600),(1490,17531416866987303042629638),(1492,1040455772629557383),(1493,1044962121035997319),(1494,1089990971155439762),(1495,1040450275608486035),(1496,1040449725315375251),(1497,9150666051479267909830),(1498,12215181455),(1499,12618090910408166268950),(1500,508960090381549647),(1501,13577380165530571038800),(1502,8966090515553747280019),(1503,105563586043937),(1504,133056410730662),(1505,168780672630856),(1506,10469728283),(1507,16174817460),(1508,4722789854223926640666),(1509,8892375600151817486536),(1510,1121528813870399686),(1511,1121520016837714127),(1512,1121523865061171369),(1513,75264561490556619406639264),(1514,106115557187752),(1515,134706416525492),(1516,9187568547375093317812),(1517,4169455110749015408692),(1518,4464639049123836264488),(1519,104575551798932480008347677),(1520,74962330121229603585056975),(1521,972895730904776839),(1522,51681409064992),(1524,968387729405624455),(1525,4464621032526035189812),(1526,1085481323206942862),(1527,74962293182698311858643142),(1528,103916399558813),(1529,224854087524358),(1530,1441218405574549536),(1531,14020966698481915174944),(1532,222657211752454),(1533,123709890822301),(1535,1666398390298886226),(1536,106115557032093),(1537,932356186829086859),(1538,981904030141407378),(1539,896312544523829383),(1540,1044962122311000233),(1541,74961702841851407526166688),(1542,1013430876330262673),(1543,1540279456911474743),(1544,927847082864787489),(1545,28723388481),(1547,7708187195749282681807231766986832),(1548,1414180314733207581),(1549,1035933474257379361),(1550,1040448076048335047),(1552,62871780481830024744353926),(1553,7933036814230610911367),(1554,968388282986668167),(1555,856720401243575448699555807258),(1556,1896072624640639014),(1557,532352906098032925588481900570),(1558,1121523865061097589),(1559,972895730300936330),(1560,8043483056850581823504),(1561,1711438234930085933),(1562,18438037404183536125165574),(1563,1040432681274695830),(1564,968391031765778567),(1565,74054823978158554413744268),(1566,199026838945834),(1567,1040455773166624934),(1568,599232500292500697545736077446),(1569,69823804979453883109982342),(1573,72543814313632103021019278),(1574,1878064824006098994),(1575,576512432504389670),(1576,11437499272096421175334),(1577,977399330801049742),(1578,128107534688406),(1579,599232499111764944048062873743),(1580,127008760782983),(1581,8486511180284925698087),(1582,132505044328590),(1583,1121528813870399654),(1584,1414162722278776874),(1585,8302030247448095752349),(1586,9187491979584358441120),(1587,121510666264714),(1588,1049465171377447046),(1590,1035947225669755014),(1591,1666395641519857714),(1592,113259361722383),(1594,190221619183627),(1595,13577380161131920351249),(1596,9187568547373482696884),(1597,8043645160598039691296),(1598,968374537145409671),(1600,13651108585133172252722),(1601,927843788289327131),(1602,1080966175620202523),(1603,1008892084880891931),(1604,106390194929471083826642973),(1605,1657386792527921232),(1606,423374103060561962),(1607,927847080649941007),(1608,56826413423925238221193362),(1609,8523413693231168536710),(1610,1080977166776803345),(1611,74962256293718160435380270),(1612,1121523862846480534),(1613,11806492734451232350240),(1614,1657391190910009447),(1615,824254950485901447),(1616,9187577554024525258919),(1617,576949579437753854169768378502),(1620,16174817326),(1621,1089950282781990928),(1622,8302016736649549185180),(1623,7600878270131204579382),(1624,56826413423925238221193367),(1625,1035927977571672118),(1627,1532018),(1628,869297544769216672),(1629,842269348727054478),(1630,7121285481799808606351),(1631,995390085313699978),(1632,121510666248348),(1633,1013429776415981724),(1634,123705796304985),(1635,972895731106365586),(1636,127558852501670),(1637,132503232176296),(1638,16174710959),(1639,1080992019110371495),(1640,9187577558973266985127),(1641,75264561576132708304060583),(1642,202317723697256),(1643,1657395039737618535),(1644,132506655137993),(1645,576510785451843598),(1646,1085491220020134100),(1647,1558296054712623130),(1648,4908912642396202648349303235002568),(1649,62129387061328),(1650,131957033476281),(1651,1630362445313171503),(1652,1121523315976298665),(1653,255044061059643080644877475854),(1654,1013423729169260689),(1655,15033958529),(1657,1121523865061171383),(1658,1121514518809747640),(1659,136354475982937),(1660,6752314571529672384654),(1661,128108541386920),(1662,72543851202621599353782416),(1663,1103483076057931942),(1664,7932924208295196156042),(1665,8597218685024632193230),(1666,8929061902373466046630),(1668,111225344837127087998795816),(1669,1085491219280551951),(1670,8929075413172348158118),(1671,23575750664013640577925126),(1672,981898531710288010),(1674,8855364996965891448886),(1675,837769596718465051),(1676,9187451438390478045365),(1677,8302025744398761451680),(1678,1013428127618662560),(1679,927841582420713487),(1680,15637840044),(1681,1612351895497400358),(1682,7600761199081552486428),(1684,9187577550725185020087),(1685,38689611147776452907720733),(1686,108202698242195238399959087),(1687,599232499222458924788975255720),(1689,101167351849095),(1690,229255758446652),(1691,75264635363083714307678375),(1692,199019188731946),(1693,569518312424582741825109966982),(1694,69521130766643865874161798),(1695,75264635363083714307678358),(1696,9150666051479267508390),(1697,1080966725376016411),(1698,8855450582408893153424),(1699,1121523863249158325),(1700,8265069165717538734161),(1701,932341339932188806),(1702,6936818040514165268627),(1704,1062225701984066208323351543830),(1707,1630356947285434410),(1708,56826413405907541311045770),(1709,1121529363625943209),(1710,1013431426757615773),(1712,117661100073106),(1713,16644530293),(1714,134706416476340),(1715,1090003059340124272),(1717,18438258805648117498970122),(1718,7626800101776549144912080545464376),(1719,4908912639373555927299068930474130),(1721,28522192976),(1722,6899906541816393212058),(1723,869297544702091409),(1725,1121523863517585497),(1726,896317493198766215),(1727,1094477526137757831),(1728,6899911046515666509959),(1729,9187491977930661314694),(1730,977390530680995974),(1731,7674777890850203615367),(1732,1103498469489172659),(1733,6899906541816393212043),(1734,6936818046012461760659),(1735,968375087236792467),(1736,1040432681274720431),(1737,544998783139414076),(1738,4722776353871411855374),(1739,9187568552321285021865),(1740,1121515067424563317),(1741,9187582063672540201140),(1742,1121529363692978356),(1743,355810211635920918),(1744,11437499272096421175318),(1745,576504185160417297),(1746,8523368657784717525126),(1747,1990714),(1749,14697832565),(1751,8486430115490425069607),(1752,119857236893723),(1753,86446239585475346231984142),(1754,75264524642109965081100456),(1755,238048227221518),(1756,1035947768780972122),(1757,1008926177123631179),(1758,14362787863),(1759,837769589873303595),(1760,134702590951592),(1761,4464548966684519170080),(1762,837755298705260571),(1763,9664061455),(1764,9039913521744646299799),(1766,1094495120404390089),(1767,28455084126),(1768,1396163716999208998),(1769,747734221765791883975047921670),(1770,1121502422369714342),(1771,1441214007528063008),(1772,157786026164253),(1773,62128715849745),(1774,172627285393437),(1775,6936696433977169379421),(1776,93469830922286),(1778,11678343306),(1779,12081029265),(1780,224306882388040),(1781,6863017558368784269427),(1782,222109000056931),(1783,106115557089437),(1784,10847144907794660253719),(1785,1117024664487215270),(1786,1842038771873669164),(1788,747746613329252432065757265960),(1789,114363102445583),(1790,1040445877024596103),(1791,233653469462570),(1792,12987016787981838319633),(1794,213858971246598),(1795,1121530463808970936),(1797,123155772473377),(1798,1013428677307007121),(1799,1013428674152865937),(1800,38689205319407381053177873),(1801,1121529912375124149),(1802,213858702778378),(1803,1121528813467697312),(1804,13872496542763753201720),(1805,436900847076180000),(1806,1950102071508418577),(1807,202318730371176),(1808,2176950012070290743302),(1810,1121502422705283232),(1811,9187347846801076322464),(1812,9187347838004714799261),(1813,911198831170329092485899100250),(1814,9187564039926302974112),(1815,9187491980133442781341),(1816,1121520016233332893),(1817,222654258888719),(1818,1085491220019675281),(1819,1085491220019650705),(1820,1013430876330533009),(1821,1918673077040220094479),(1822,1558296054712623163),(1823,1414163272303001647),(1824,75264561576132708304052391),(1826,936862535235256395),(1827,4722884453457950490666),(1828,7261399777570449922909246547361830),(1829,103916131229862),(1830,10551947481162623344672),(1832,1121520017038999712),(1833,101167352037399),(1834,616567288431679147526644490420),(1835,9187564044323611140274),(1836,13651135613328006242354),(1837,927827290380312637),(1838,14314966166514163875880),(1839,932341341542989959),(1840,702640712814125072),(1841,702640709861343247),(1842,1080977169931051089),(1843,1121523314097201318),(1844,1824007880018452495),(1845,1103503417291497651),(1846,4722789864667475001361),(1847,131956428775520),(1849,136351656190009),(1850,10551960991960700026902),(1851,981863890114289680),(1852,1080949679992610877),(1853,1080983767806246939),(1854,1562799100624347150),(1856,4722789871266356789270),(1858,8043708243427744768027),(1861,6491118844266153752437046676553742),(1862,1121528813870317752),(1863,981902378725490711),(1864,27506161791550352840015878),(1865,1932094270068727822),(1866,12027736552154121953286),(1867,38689205319406831163146266),(1869,119857237680263),(1870,3579087224651779645480),(1871,837769592356388891),(1872,33853022367048455967801360),(1874,508958439301939232),(1875,75263602219316446341030067),(1876,38689869402176441069002778),(1877,131955220652110),(1878,1121529913448792245),(1882,13208386727914703872047),(1883,111829881506892948152139803),(1884,85771571437601),(1887,409870998947733518),(1888,131953543463056),(1889,927843781712404495),(1890,10551893426970166534161),(1892,12885696545),(1896,10469777441),(1897,14020606479782770327612),(1898,1117012566838542363),(1899,871572052649856674244758044704),(1900,837748699420811279),(1901,13824811023),(1902,871575681714783857908936065056),(1904,981886983817609243),(1907,9664471073),(1908,8929075414271926919334),(1909,114856808228357050339016764),(1911,56826155070416369027793036),(1915,510087516992149416944947429398),(1916,708163969013839079286820306966),(1917,38689795628729638756933664),(1918,86446239585475346231984150),(1919,8117414164280441520276),(1920,8117436682278578372756),(1921,869295894427836561),(1922,8043428987816261312527),(1924,1008927827197329617),(1926,708167595791243879978815979542),(1927,616567288468572639522555617454),(1928,9187564043225643098295),(1929,8117553796212875042955),(1930,9187568547373482696854),(1932,74962330121164173783793720),(1934,616566985831122729758635704488),(1936,1040450275608486038),(1937,708167596529302794111547605014),(1939,1035929081647349934),(1940,8523373161384681005198),(1945,1035937327380496551),(1946,6936745975222539288715),(1948,544997684231782480),(1951,202317723607057),(1954,576524531561906268),(1958,8117553800061904306330),(1960,9150512881256066572303),(1961,1085491220087267537),(1965,614091407762758516924031418428),(1966,1288079523153321998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc2f9828105a9 0x19d446d88ef038a 0x31c43f48db30ce2 0x53c6d887c70f26) (w 0x16942e9816700ce 0x19c2a642d58c2e 0x2640b385d30a9b 0x53c16a806f0046)) (q (w 0x132c28380d50f2e 0x47427c40d58c2e 0x21b422d82d5837a 0xba46d88e73198e) (w 0x141e0048617029e 0x4740f0821103a5 0x24663845b09f2 0x1694283883c8b4b))) (q (q (w 0x26a283c6170996 0x20f22d2c1670422 0x141c03785a50a9a 0x141e0a786170996) (w 0x2b041ab80ed0915 0x2aac3188aa88b4b 0x1f843ee87ad0fd6 0x148c66085a50a0e)) (q (w 0x35400480050c2e 0x22e4361450780ce 0x39cc6638317083e 0x36c40a782e90d46) (w 0x22e425d89928b4b 0x2252361c067123e 0x1ae435987070ec2 0x1de2359c06705a6)))) (q (q (q (w 0x1acc17787b100f2 0x6f436186711b66 0x107c22d84f9023a 0x169441e8167198e) (w 0x240a786170996 0x331a08ec0671b62 0x36cc33886c3083e 0x132c6d8811d00de)) (q (w 0x4760338009029e 0x107c22d82d50d65 0x132c1748cc705ab 0x16966d880090c2e) (w 0x1ace2e483210c1d 0x169235cc009198e 0x1ae42e9854d00de 0x141c3cb811d029e))) (q (q (w 0xa7206ac61701aa 0x122424585d51162 0x2c2ea83b4823b 0xed65cb8a010912) (w 0x1e4a283c6370631 0x8440b445a5838a 0x3742f985a50426 0x5a22eac14f023a)) (q (w 0x5e42e482191516 0x2b04593857b149a 0x175435cc523143e 0x3542918cc1143e) (w 0x18cc41845d58996 0xb5424446c38c62 0x1bc2a38efd01ba 0x185c26582e90a9a))))) (q (q (q (q (w 0x27a16ac0671b62 0x290a2a6c0670d86 0x15342468a8b0b96 0x53c1da82d50ba6) (w 0x51a16ac0d50baa 0x1ae4033811d01ba 0x1236291814f143e 0x1f6c3128d990a99)) (q (w 0x1f9c28585950c66 0x1c044478761091a 0x1eb407d8a1d0e12 0x35416a87e10fba) (w 0x35666086170996 0x201216ac1c50be5 0x130e261848d8c66 0x1e6c3cf85951a55))) (q (q (w 0x130a285c0670f4a 0x130e03386c30eda 0x1f843d680fb0ecd 0x1fc428487ec8bab) (w 0x1ba43608211034e 0x3bf43c98675107e 0x185c1ee85d505aa 0xb5620a8a2300ce)) (q (w 0x142c3d886e70f69 0xb543d286331b62 0x122419880dd0baa 0x32b41ee845b090a) (w 0x185c26580d50a5a 0x256403c878481ab 0x2c3c16ac0671d02 0x42425d45d580ce)))) (q (q (q (w 0x3ce440c45f380ce 0x1c1c2f9881b103e 0x107c2e8854f112e 0xdac40984850d86) (w 0x17ca2e8c3dd06ea 0x175235cc3710e06 0x31542bc80dd1246 0x5940b18a1f17f6)) (q (w 0x279c296814f0a46 0xba44d2476789de 0x1d84542878b0efe 0x17cc3848701111e) (w 0x1b7c06e8489083e 0x7a43f8476d8212 0x1e6c3b687851036 0x132c0a7816502c6))) (q (q (w 0x7a630b80d50ece 0x103c03385d10835 0x13bc26581e90a5a 0x185c06a876709e2) (w 0x1df406e8e6c83d3 0x58c62a85791246 0x233450f814f02ca 0x19c5fd84ef13ce)) (q (w 0xfac37289ac8ba3 0x19c0b1877d00f2 0x121420f8a0e8dcb 0x18cc372852d06d6) (w 0x2fec1c185d10fce 0x3540f487e10fba 0x3c2206ac6170996 0x1b0435f402d805a)))))) (q (q (q (q (q (w 0x14221b5c85d03d3 0xe0c48e870115fe 0x132c61545d180ce 0x200403387ff0212) (w 0x242c1b546e599de 0x30aa1b5c0670fe6 0xdac3b3c0670212 0x205c70887848edb)) (q (w 0x5b23b6c0670eda 0x19c44b47c781aa 0x1e8476b88c90fd3 0x1acc681481380ce) (w 0x204a359ca1f1582 0x1f1c3598813925a 0x35401684cb029e 0x283c5f287f08d67))) (q (q (w 0x1db45608d03083e 0xb450f84cb0dca 0x1db60338aad19de 0x33bc08e80dd05a9) (w 0x212c3f842d5955a 0x1e4c14f8c710d72 0x122c103860f01ba 0xd5c0bc841f0b92)) (q (w 0x15ec2bc8b271a06 0x143cd82d51582 0x33bc556876d076a 0x3540168a1f0996) (w 0xafc409402d80ce 0xb565e383050646 0xb541dacee70f41 0x13d426586b3005a)))) (q (q (q (w 0x39cc503402d81aa 0xb563cc836b05d2 0x1f4440c808511f9 0x107c1098793141e) (w 0x132c16a8ac11a06 0x3543728cef005a 0x1ffa16ac067143e 0x205a280c8010a02)) (q (w 0x37428086df09da 0xeb4279845b0912 0x33bc26582d507ba 0x200216ac06701aa) (w 0x42441545019822 0x56c3f846b380ce 0x33bc359836b0d73 0x17cc3f8436b8a02))) (q (q (w 0x1a4c428891f03d2 0x84c3c980851146 0x107c2e4860f053e 0x287c1b58ac11a06) (w 0xb54280802d0996 0x42437341e981aa 0x172635c881686d7 0x116c242833106d6)) (q (w 0x7a41ee83ad09e6 0x35426582d50a02 0x15ec5938a7c83d3 0x37436f879e85ab) (w 0x132c3cd82d5023a 0x47601681e9143e 0x4740f4cec90f41 0xdac3cd411d81aa))))) (q (q (q (q (w 0x116c24283310f3e 0x4741ee83ad09e6 0xb411080d50996 0x19c5f287ec805b) (w 0x29bc47089a4823b 0x208c40b8dbb05d2 0x243c40d42d58fe6 0x33bc08e80670ece)) (q (w 0x1acc35c411d85aa 0x132c16a811d0a02 0x47606a8cef005a 0x39341b5c20f0f25) (w 0x1c24549888f0f0e 0x205c6dd8a6f0212 0x1cec2d746b39046 0xdac6a446b98b2a))) (q (q (w 0x1c0439a86b90e4e 0x18cc2ca8a6f0e0a 0x1b9641188171b76 0x1e941f385d10d71) (w 0x1e6c372879f0c6a 0x354016811d0996 0x1dfa016c6170f2e 0x306454287930426)) (q (w 0x197408481a70f5e 0x337c38486cb111e 0x84c3c240d58212 0xee4542811d8f26) (w 0x3543f88db10a8e 0x35626584a517f6 0x1c241dcc6cb034d 0x205c3f98dbb14de)))) (q (q (q (w 0xb43cd84cb01aa 0x2fec43085d281ab 0x35416a802d094a 0x19c55440d58996) (w 0x17465fd85d28a8f 0x19c1c1810911b1 0x1ae60a987b48ba7 0x1e640e282e90ba6)) (q (w 0x2fec51182130f26 0x16922e9c4cb094a 0xba408488d90426 0x205c3f98dbb155a) (w 0x19c3cd84cb0ba6 0x2fec28587908ba7 0x129c25285d10d46 0x132c06a85d305aa))) (q (q (w 0xbbc46c40d5805a 0xe0c16ac06701fe 0x174636185468a17 0x206c3da85950ec5) (w 0x22f22e9c0670d86 0x1e4c09d8db10b4a 0x2fec10e82110b0a 0x147c25384a5143e)) (q (w 0x4ee03380d5005a 0x4243c38e1d0e11 0x20046dd822114de 0x354265813b102e) (w 0x174466f85d28277 0x12945fd84c31b62 0x2002261c4cb094e 0x132c09d84c30d66))))))) (q (q (q (q (q (q (w 0x4ee06a802d0c2e 0x2fec2d2c2211445 0x8841da45d1894a 0x20022e8c5d10ba7) (w 0x4ec2e884c30dca 0xb430b84cb01aa 0x1fb42808b6881ab 0x1fc209dc50f0ffe)) (q (w 0x1b2c38081a71c7a 0x19c28c871d0e26 0x123c09d86351d92 0x4ee06a802d0996) (w 0x1462261c06710cd 0x228c34c88c90c6a 0x884108879318e2 0x35424784cb0ba2))) (q (q (w 0x4ee033813b005a 0x132c03387690f49 0x4ec31a879b091e 0xb66d3802d01aa) (w 0x5e406ac2070f25 0xca419584f28277 0x17463818cde89e7 0x1a8e033818511f5)) (q (w 0x14b2359c1570eed 0x176c4eb44138826 0x94606482508dcb 0x38c2373c06710b9) (w 0xb044ec470182ca 0x1c2663e87928e0b 0x208a38ec1530f21 0xf9c40d47278b2a)))) (q (q (q (w 0x86c56947638ffe 0x1da613483228ecf 0x1e023b6c3831435 0x1eda3c0c7ed02ae) (w 0x1f1e5df87f302a6 0x30f2209c1670825 0x39cc18d4813838a 0x20f631f87a49057)) (q (w 0x1db242ec71d0f31 0x39f457a48678a62 0x225631887a890db 0x19e244bc6370fe1) (w 0x19e63f087ad1bb2 0x22d6679857b1e39 0xe0c45ccaf50f61 0x189245dc0670972))) (q (q (w 0x22fe75588050c66 0x1dea468c0850d45 0x522469c789030a 0x261a2e8c0670ba2) (w 0x107c56848d98936 0x237e03384890916 0x399a470c16d1ddd 0x66c2ab48f38322)) (q (w 0xe0c1e5435386a6 0x118452648fb80ce 0x6143eb490f88b6 0x23443eb49139052) (w 0x18d473748d19052 0x248e23389d6923b 0x2a1a493c0790ef9 0xf9c42d841901ba))))) (q (q (q (q (w 0x19c3b7493b80ce 0x25360ad88268edf 0x12e24b2c0671419 0x1a3e03383830d1e) (w 0x3382336c66d052d 0x243e0168a4d121e 0x25b65fd8d5d165d 0xa724bec6cb0635)) (q (w 0x8bc4ba49879a02 0x66461b829d053e 0x51e033814692eb 0x11d20a5c0670295) (w 0x19c28c447580ce 0x52603381488a33 0x12f20a6c0670299 0x19c25d44bd80ce))) (q (q (w 0x12e603384b88977 0x145a28dc0670a35 0x19c23c451780ce 0x11ee033847a88f3) (w 0x12fa23bc06708ed 0x19c45644bf80ce 0xf1e03383c6915b 0xf121e4c0670791)) (q (w 0x19c1e543c580ce 0x256603389588797 0x253a34bc0670d2d 0x19c425494f80ce) (w 0x251603389449097 0x13da465c0671195 0x19c50544f780ce 0x264e0338a209313)))) (q (q (q (w 0x218a4cbc0671481 0x19c3ba486380ce 0x19fe033867e8eeb 0x18ba4d8c0671461) (w 0x19c51f462f80ce 0x27460338ac89367 0x1d24ecc0671549 0x19c583407580ce)) (q (w 0x231603388c493c3 0x21a24f1c067170d 0x19c646486980ce 0x57e033815e93cb) (w 0x338a500c06717bd 0x19c4394a0780ce 0x282e0338b5690e7 0x233a276c06709d9))) (q (q (w 0x19c51b48cf80ce 0x28760338db2941b 0x1c6a510c0671b25 0x19c59d471b80ce) (w 0x28d60338dda9463 0x373a51bc0671b85 0x19c4cf4a3f80ce 0x28be0338a2e933f)) (q (w 0x60a4a1c0671285 0x19c60b418380ce 0x290e0338e469483 0x313a527c0671c35) (w 0x19c47e4a6180ce 0x29f60338cea91fb 0x2f22543c0671d2d 0x19c7364a9380ce)))))) (q (q (q (q (q (w 0x2a960338ea4952f 0x22f2554c0671d51 0x19c2f448bd80ce 0x2b0e0338f188bd3) (w 0x3d6a562c0671e89 0x19c1834ac980ce 0x2b460338efc860f 0x322257fc0671e19)) (q (w 0x19c76e4b0780ce 0x25be033896e961f 0x3be2588c0671ded 0x19c7914b1f80ce) (w 0x27e033809e965f 0x2aea095c0670255 0x19c6134abb80ce 0x21d603388749673))) (q (q (w 0x221259dc0671df5 0x19c47a488580ce 0x2d0e0338e8091eb 0x29725a2c0671ce9) (w 0x19c38b4a5d80ce 0x381c2b78d9a80cf 0x2d5e00f8c9e8e2f 0x253a5aece930fd1)) (q (w 0x274c4874b69830a 0x2e762bd8bd0970f 0x2e725bfc2bf16fd 0x5d42bd82c117b2) (w 0x2e9e31b8798973f 0x2c7a5dfc6fb08f1 0x2c7e23b86fd111e 0x2df25e4c3370f45)))) (q (q (q (w 0x2f46253840711ae 0x2c24336c66d0bb1 0xaec306857b042e 0xc845904bd98c2a) (w 0x2f962d9852a97bf 0x228c03783d918e1 0x1be447784790662 0x1e5c56886730cea)) (q (w 0x5946de82110f26 0x2f940a7852502ce 0x2f643ce8bdf0c1a 0x1854253848f0a6e) (w 0xafc53d4bdf8c2e 0x2f7e5ef8e07043a 0x35f216ac4d905a9 0x2f9e1ec8be58052))) (q (q (w 0x1cca5efcbdf174d 0x164c3f6838300f6 0x16d43c9877f16fa 0x279c106821f1732) (w 0x296444b87db02f2 0x279c4a889ca843f 0x87c58585508e67 0x185c2e386370e66)) (q (w 0x181c2f684a70c2a 0x2aaa10fccdd17be 0x1eac3e887cd123e 0x171e0a3866b0ce2) (w 0x1ee440c84d90dbd 0x176420f847b066e 0x19cc2e386f9045e 0x1e5c29b8ad11b62))))) (q (q (q (q (w 0x185430b879d0f36 0x14a40a781651b7a 0x183c14f8ac71516 0x17ac19589a30d22) (w 0x1e9c5d3821f0956 0x171e19b847a843f 0x17ae3dc82ef0fc9 0x2e740bc8217174d)) (q (w 0x1a463d38ba71c26 0x107c6de8a23163d 0x123c471826b0bb2 0x2fec3c9879d0646) (w 0x18245ec82210422 0x2e4c5be85370c0e 0x2e9c30b8ac1143e 0x148425684a70f4e))) (q (q (w 0x87e10f86910a3e 0x253a290cf1d1a5d 0x274c72845d99b5e 0x14945bd46078642) (w 0x181c309860d0956 0x181e208840d0b66 0x36f463886971145 0x274c295814f0f2e)) (q (w 0xf32348c4a7095a 0x186434886979696 0x87c2db86070442 0x1a445e886968d23) (w 0x196410f85b70c0e 0x1e4c10f85b70a72 0x255c35a87e48c0f 0x187467345eb8bd6)))) (q (q (q (w 0x1a4c46d8743059e 0x187629981c51146 0x59463885eb0f2e 0x148411783230442) (w 0x2e7c30c85ab14ae 0x1e4c10f85b70a72 0x95a290c6070576 0x3c445458a5704de)) (q (w 0x8842eb42578576 0x1544238819d07ae 0x101c5e888d70ade 0x95c25584a70a42) (w 0x14e45cf86190c0e 0x95e108821f0b6e 0x1486338891f0975 0x175e23d84270f3d))) (q (q (w 0x1ff43ff84271171 0x20641bd880a8bd7 0x1f42303c3c70706 0x1a4640c880b1a5a) (w 0x22ec2138aab0f65 0x1b7e5af85268d2f 0x87c2db82570c35 0x51c1b88dc48c37)) (q (w 0x273c1088c208e67 0x33740038009121e 0x15bc22e844713ce 0x2d2c0b386130c1e) (w 0x14e46da4897894e 0x129c2b7865a9173 0x12246a68cc68cb7 0x129c44b82170dbe)))))))) (q (q (q (q (q (q (q (w 0x186c20382110642 0x1b7e12b821f0b6e 0x1b7c53a8321112d 0x16dc5a582570cb6) (w 0x22d232dc4a7043e 0x129c32d8f110422 0x8446a6465b8c36 0x3604077817905f6)) (q (w 0x365c5b582971baa 0x1a4236fc2bb042e 0x19cc48f87250d2e 0x1a5a348c14b0ce2) (w 0xc1c40587b309b2 0x19c4339891f0df2 0x24cc63885d90296 0x123c10f87931b7a))) (q (q (w 0x5940a7852518da 0x2e7c45c825702ce 0x16dc30d865b0dbe 0x1a442ec4697843e) (w 0x149c49984cb18e2 0xd642ac85b30f26 0x22e434b8b4b0c26 0x95c0b38165029e)) (q (w 0x2e7c32d86df1b7a 0x176630d821f0b6e 0x17640028e9b1ab1 0x186c10b825702ca) (w 0x1f3c5b4880e8bb3 0x1be45db876a8d23 0x1a440a5894f0ce6 0x23d473087848d23)))) (q (q (q (w 0x1dc3c1469780ee 0xf6419886968f67 0x1a4403787b318e2 0x381c307848f0a4a) (w 0x53c2ec817904de 0x36f412b816702ca 0x85c3c9865b0dbe 0x87c2db8b9f0c36)) (q (w 0x87c2db8b9f17aa 0x95e10883210c36 0x1eec408842710d9 0x52a2ecc6331036) (w 0xe34475465b80f2 0x1a5e00f8a328d23 0x35923e7c88b0791 0x21b65348e8d04ea))) (q (q (w 0xb0a445c4e912d9 0x714467427584ea 0x6b466442c38706 0x1af408f48978ade) (w 0x33fc30746bd8802 0x14e464948b5856e 0x66461b81e116ae 0x6741a88bc09173)) (q (w 0x233e04583d89177 0x363a46bcb3f1a31 0x3a44a948e3848a 0x146c1d185ae91eb) (w 0x243e1f687130e76 0xf224a8c0eb17c5 0x168c0304953810a 0xf7c267851a80c3))))) (q (q (q (q (w 0x255e056822c8b47 0x5224b6cc550b05 0x22640a54a3381f2 0x33fc703489980ee) (w 0x240774a59856e 0x2fc3674aab800a 0x6940f84ac1889e 0x5c0d28c34958f)) (q (w 0x7d40f980b70076 0x223c47f814b0292 0x10f45124b0b84c6 0x2c7e5638df8887b) (w 0x1b2c18d8b0b0631 0x1b2c47f8e8a9617 0x1fa4464851696af 0x19fa5afc63b092e))) (q (q (w 0x2dee0a68b69911e 0x2ca25ceccf3013d 0x19fc37386cb0ec2 0x26c2594c63705d2) (w 0x7144d94b9f920a 0x2f7e17a831897b3 0x352a5f1cbb70fe1 0x247c25f4bfd9cbe)) (q (w 0x305609587fa9823 0x1b61eb806d00a9 0x25aa60bc1990aad 0x109c4b24c198052) (w 0x308637d83e0983f 0x1e4a613c427097d 0x1c0c25f4c2b841a 0x9c44fe81e28e07)))) (q (q (q (w 0x1469e41e38c1e 0x2a420eac1d5156e 0x1e4a381c0fb0e06 0x1c1c66f49fd8402) (w 0x77c0ee82d2956f 0x1f0e73987c283bf 0x110261ac8c30f25 0x279c2da4c3d99c2)) (q (w 0xf1c4948a84988b 0x74e30c81d29253 0x1f22623c0770291 0x312645187e511fa) (w 0x11ea627c4270975 0x1ccc3f04c6b884e 0x1b9c360473395a2 0x22943f94ad1862e))) (q (q (w 0x143a448a59d72 0x18ba3a4cb850052 0x25744554c7392ba 0x11ea455c62f1576) (w 0x11cc1e54c7d8df6 0x26c2239c6eb029a 0x31d47484c4d989a 0x247c26b84d5097e)) (q (w 0x26c450783390666 0xcce21383830eca 0x53219cc1650bcd 0xf0c23d4c7f810a) (w 0x18ba1e1c4bf029a 0x134428c49db93b6 0x32361388d469913 0x8960ba81770449)))))) (q (q (q (q (q (w 0x184a64fc2bf1d59 0x18ba13ac60b04ea 0x1b9c51d4ca58e6a 0x95251dc5950c66) (w 0xfd428d40d181a2 0x14e40d78b36994f 0xf9c42941af9992 0x32d60cd8e5e995b)) (q (w 0x1fa25fecbfd0401 0x2ed41ec4ce18dd6 0x33ae5ea8e2699c7 0xe0c4ed4cef843a) (w 0x251e4a38b3893b7 0x109c678c383097d 0x34063e887cd19ff 0xf4a681cb9f0c55))) (q (q (w 0x23bc3174d07874e 0xe2e1cc838a9a27 0x25e268cca5b0fe9 0xb4c01b80110382) (w 0x1fa448389d10292 0x1b62008c9b111b6 0x24a2169c491092a 0x25cc191492980f2)) (q (w 0x18d426f84ec9a4f 0x2efe5df87e889bf 0xba46814d2b866e 0x34b62ee8a0c9a07) (w 0xf5c1ec836d1725 0x6be30b81ae86db 0x34be52a84a7170d 0x201473283831251)))) (q (q (q (w 0x316449e4d318f16 0x1c942478a3c9a7b 0xcdc299876f1a56 0x351e5d389b0947b) (w 0x1fc24a2c1531289 0x32942c846b98d72 0xf847478478994b 0x1fac15387da9a9f)) (q (w 0x1ed453787ac9aa7 0x356668981f49aab 0x4243f34d5d82f6 0x292433f4d5f9036) (w 0x26ce11c89b29ad3 0x3772225c44b1721 0x1a945a74d7191ba 0xdcc20e46a59b42))) (q (q (w 0x35e61bb858286e7 0x11e423d844d0865 0xb9c71081489afb 0x223c07182a1054a) (w 0x19fc4ac8abb1286 0x19326c9c311174e 0x50c70a82d105ca 0x265c7028e5c9b33)) (q (w 0x19744bb8d9913a2 0x20c1888ba70cfe 0x364c17382a500fe 0x1b9c36083190636) (w 0x20ca6c9c311174e 0x18cc318882f043e 0x105e50b8416905f 0xf2a419c0771179))))) (q (q (q (q (w 0x18543364d99810a 0x30a6614876e9b37 0x33ca6d3c91d12b1 0x2a0c0774da9836e) (w 0x35dc04d8d65169a 0x36a40bc8203042e 0x90c125824d1516 0x2f045a6409b803e)) (q (w 0x80c10b80ef0902 0x90c125824d02f2 0x359604d801f0522 0x112c0a78d831b4d) (w 0x35946cb806f01ba 0x934125801f0136 0x9340db8d9c8137 0x35226b2c28d0486))) (q (q (w 0x19d44ae85b11cca 0x1e9466485590296 0x24c03780dd0e2e 0x369e0448aad174e) (w 0x160c19583771d4d 0x36a6121824d1b3a 0x35946d38ccb051a 0xa441468243049a)) (q (w 0x90c666409b8136 0x39ac67e8d889997 0x36a445c84a70c1e 0x332c121824d02f2) (w 0x24c04d8d65051a 0xf9c517409b8112 0x333616d82009173 0x1ff267ecba70ad5)))) (q (q (q (w 0x1ffc40388031902 0xed46bb81e89b4f 0x36be29988209b5b 0xb4a6d9c91f1a8d) (w 0x25ac6d34db58ca6 0x155c67e876f0e9a 0x8bc67ecba70a72 0x3ac699829101ba)) (q (w 0x36b41268619004e 0x20326e1c28d1236 0x1e4a51ec825147a 0x34cc1488dc3199a) (w 0x17a26e1c91b051a 0x20f63c987a1107a 0x1a0c075824d0dbe 0x370e121891b1b86))) (q (q (w 0x1b7c56b8bc11b51 0x9c0758291049a 0x394236fc28d1236 0x37165fd8ab502c6) (w 0x1a2635c33718d5 0x3bbc7188dc50762 0x5cc2be814f10ba 0x34343c98da919fa)) (q (w 0x1864666855705ba 0x90c125822f1b3a 0x3ac699829101ba 0x1b7c1468dc3004e) (w 0x1a612685391236 0x16c25f1cbe30fdd 0x373e3d28dcb98e6 0x38c45fd840d1ca1))))))) (q (q (q (q (q (q (w 0x1e4c67e814f10ba 0x36742bc8619199a 0x374121824d045e 0x9c0758d330522) (w 0x1a448d86df051a 0x2cfc07740699b86 0x2076637881c8dbf 0x207407d8c6f0f79)) (q (w 0x1ee407d88188f7b 0x351c4e8874b0f7a 0x183c2ed885d174e 0x1c5c78780dd045e) (w 0xa34665824d0486 0xe3c63847bd8c32 0x8642d9806112b2 0x1b7c6c187c709ea))) (q (q (w 0x1406e824b0f7a 0x36742bd8179174e 0x332c38b8f0f0f26 0xa34126861900d2) (w 0x30ec6c440618486 0x86447047bd9cd6 0x1743de860f1b06 0x5e416e8d0d00c2)) (q (w 0x367438b857b1e1e 0x14121824b049a 0xa44034828d1996 0xf64292895a80c3) (w 0x1f1e31a85e88e2f 0x2072470cba70fd1 0x1ffa2e1c5c3084e 0x74467c481d860e)))) (q (q (q (w 0x26e034809b00d2 0x1e4a61dc45d088d 0xf04297409b8136 0x4dc02f80590dbe) (w 0x2174002811117f6 0x15f60a7857d026f 0x15f46d48575026d 0x90c125824d1b3a)) (q (w 0x53c191806100d2 0x206a09bcdad051a 0x24742b5457d8ba2 0x174426188008ba3) (w 0x132c735860f091e 0xa3409b809b01ba 0x36a2e8c061123a 0x1ef409c860f08ca))) (q (q (w 0x243236fc2430496 0x36ea3dece7b1276 0x1ef42be8a9510b6 0x197c0a3457d810a) (w 0x1ffc3d880fb117e 0x18642ed895f0afa 0x37419889f90c1e 0x1429c80ef0aae)) (q (w 0x44402e86de8afb 0x35940bc8da90afa 0x90c125824d0ba2 0xa3403080690522) (w 0xc6202ec1370136 0x16b42bec7f71cf2 0x19d441f895d0d82 0x1fb472d892e8ba3))))) (q (q (q (q (w 0x17462e88b45100a 0x3ba32fcb451d55 0x15f42d883dd14aa 0x19d441f895d0d82) (w 0x1406e85d10cbe 0x146c18d9d0ab2 0x3bc1e08a548afb 0xcb473580611aee)) (q (w 0x1746c1860f1b12 0x9341258069000a 0x15f404d45d1851a 0x183c735813700c2) (w 0x1a4002805d1b06 0xa34126824b0486 0x362450b85d1174e 0xa341258d830c1e))) (q (q (w 0x1740308069000a 0x2eb461d860e80bb 0x4de6c1860e8137 0x208a02ec2d700b9) (w 0x30fa2bece651a92 0x36a407785d18a72 0x141268d9d036e 0xa44034805d00c2)) (q (w 0x1761258243051a 0x3672030ce1f0f49 0x3902034c2bd0af6 0xaf4034829b16da) (w 0x174121824d02f2 0x9365b488a080d3 0x25743a6886f1595 0x253a146c62f0ede)))) (q (q (q (w 0x18d43d0465f98e2 0x58c2078e308dbf 0x12ac4f847bd89de 0x2ad43de85290a56) (w 0x2baa42dc1630f7b 0x8143c9486f974e 0x22fe1b28b12840b 0x24be15b85ed1c0d)) (q (w 0x91c2f6866d164d 0x142fb466d856e 0x13c49e85f69277 0x27c66c287168bef) (w 0x2e745b386ff1945 0x6640fe820f13e2 0x1e4a50bc09f004a 0x12046364a958332))) (q (q (w 0x2c4e00f8d4a95d7 0x28a45a6854b18f1 0x172c7204b2782e6 0xa6c14b8d3f186e) (w 0x22022e5c09f0576 0x2d166518b9d18da 0x2e7450b89171729 0x2e445a28d8f13e2)) (q (w 0x7f472a82790bde 0xa440cc8d3703f2 0x83c04f82bb004a 0x9c4f849178412) (w 0x2e4445a8b130e2e 0x37547748d050192 0x83c04f82bb122e 0x34dc2f68682922f)))))) (q (q (q (q (q (w 0x80c48b8b091baa 0xaec2e5879b0412 0xe941ec45cb813e 0x152c38b45ed87b6) (w 0xaec545860d122f 0x1ecc4a749f1813e 0x1c5c7948331177e 0x3743c9848f08c6)) (q (w 0xf746e74463829e 0x2e742ac854b07b2 0x8545c889f108c6 0x3c9c0d6817903ca) (w 0xa440bd809f0576 0x1edc07c89d088c7 0x59c0b087178fc6 0xf746e547b3829e))) (q (q (w 0x32342ac854b07b2 0x17a43d9809f1722 0x38e41b68e0c93e3 0x2c4e0b38a178812) (w 0x68476089f11046 0x1e4c2f4846302ea 0x1c5a231c02501ba 0x53c4a7471782ce)) (q (w 0x37415d819515ce 0x3c9c4f8c06f02f6 0x2d1614887930576 0x1c5a5a6c0a91721) (w 0x1c5e06e85e9029e 0xf4c5c9852b0f41 0xddc2a587170156 0x9e464683051516)))) (q (q (q (w 0x1e4c2f481750342 0x118c5a28b4d004a 0x86c45340ab813e 0x118c5a28b4d0156) (w 0x79458440ab813e 0xaec10d8b911dd2 0xb8c71f44639baa 0x1ecc23147178fc6)) (q (w 0x1ece04f80dd0bd2 0x1f8c3c381c51131 0x264a44cc14f0bd2 0x1dc4ac4b459ae2) (w 0x34cc0138880969b 0x255454581370956 0x37415d8899026f 0x1ecc04f8dd50192))) (q (q (w 0x4da44cc7930156 0x326064809f0576 0x17a438b872710c9 0x27c1718dd5045e) (w 0x18a42658c64826f 0x18342ed8137173e 0x2b9c38282e3036e 0x2ac3d988991722)) (q (w 0x2ae3c9809f0576 0x38fa09bc1c503e1 0x4de09b869311b6 0x4da38bc1ad114d) (w 0x5943cb879105de 0x9ac38b41379722 0xa6c0bd8793026e 0x27c15d8297045e))))) (q (q (q (q (w 0x6b457340ab8156 0x2e4410d8ba0826f 0x17a405587a08e2f 0x71445e40ab8f26) (w 0x53c0b28c8318e2 0x2ac2f488010fba 0x4ca3d9c5cb0f26 0x1c041d8871b01ea)) (q (w 0x272c06d830d17f6 0x1c1412784ab095a 0x4dc1718ee903ca 0xaec3d98b9115ce) (w 0x17a405588010fba 0x8bc04f85cb0f26 0x197a186c5cb1d82 0x3740bd8137029e))) (q (q (w 0xaec18682971baa 0x172c3c980ab013e 0x1ffc7428c1e826f 0x201c3fe84cb09ce) (w 0x15246cd84a71412 0x9e46468a8b1a52 0x79479381790bce 0x2e44231821b0e2e)) (q (w 0x1f74400813702ce 0x172c3c985e90156 0x2e52055c09f0576 0x375209bca6d110e) (w 0x91c7098c9f199e 0x2ae49880aa861b 0x1526055861b0dbd 0x1efc03b85871465)))) (q (q (q (w 0x53c31887eb0f1e 0x161e496816502ce 0xad615a8e4b0645 0x161c2e5c21702f2) (w 0x1e1a2a4c0ab0a92 0x53c11080c9169a 0x375414d80dd0b96 0x152404f85e90576)) (q (w 0x16cc6b740c98156 0x91c1378c991c0e 0x91615d8291048a 0x263c07784811265) (w 0x15265cc83d68903 0x263c2408009012e 0x947888e070bde 0x91414b8f271cae))) (q (q (w 0x25e53d82bb0442 0x24d41d9854b0b69 0x11c419c8cc309f2 0xdb4010874102f2) (w 0x101c4638a710a56 0x28cc3c84245842e 0x7d434c89070673 0x120403785488903)) (q (w 0x59451488b10f2e 0x1e4c1108245029e 0x27c496840702f6 0x2ac3c980c9012e) (w 0x6847998a6a812f 0xb441778d548193 0x287433888db123e 0xce43cb42459b62))))))))) (q (q (q (q (q (q (q (q (w 0x1206496809e8673 0x25e055821d012d 0x1e6a27cc0f91065 0x18c44044097812e) (w 0x2e440dd8a7a8b0f 0x227c38d41bb843a 0x84404b45cb93a2 0x2b5c6d440978156)) (q (w 0x2ae15d8f2716ea 0x5e414a81b118f1 0xaec17e82d705f6 0x3ba2f3c6170902) (w 0x353405480b1124a 0x152c4464227844e 0x31e44f88d8d05c2 0x89c0bb821503c2))) (q (q (w 0xaec14a8297033a 0x78656b80ab0896 0x3c542ac8c730b59 0x185c2f381e100ba) (w 0x17a441188010e4e 0x25c240891d0f26 0xb8407a89d0844f 0x63c0bc82fb03f2)) (q (w 0x1b5c03480dd052a 0x112c0a782270406 0x25c240891d0576 0x3bc67a8b66844f) (w 0x18646c68d830136 0xbec18685ef03f2 0x34dc0cb819902f2 0x1b5c02e8295031e)))) (q (q (q (w 0x1534240c2bb0406 0x334a2f3c227012e 0xbf417d81791ab6 0x78615d829503c2) (w 0x186e03b8a070f15 0x2c9c2ac83dd0bb2 0x90c0348f150536 0xaec3c981e100ba)) (q (w 0x112c0b28167029e 0x2aa0f0c82f0c32 0x28e4253809b1506 0xaec2f3848d03c2) (w 0x89c04b854d0c32 0x186c34d87a483c3 0x119c2ac852707ba 0x3b042f88c7917ae))) (q (q (w 0x5ec22581670f26 0x1494514879a8bb3 0x3344545860d0a96 0x112c0b382bb0bb2) (w 0x89c2a681e10bce 0x17414d41e1812e 0x149615d8dd5044f 0x185c04b854d03c2)) (q (w 0x185c04b41e1812e 0x2dc46c18dc88a9b 0x35347888e07179a 0xbec1088f270a72) (w 0xa5c2a68d9702f2 0x149410b80691b02 0x25e0f080970576 0x25c04fc895013d))))) (q (q (q (q (w 0x78620f8474812f 0x19fc3658dd70f49 0x1766040897a8a9b 0xa522f3c4970a31) (w 0x64c15e8227844e 0x186e46789328327 0x5743d781510efd 0x95e12b8ba682bb)) (q (w 0x27a232fc635160d 0x18dc5a7469b800e 0x1c5e32083188daf 0x329a3d9c8f7174d) (w 0x18d464448078c7e 0x20ce31f8cac905f 0x142a095c63b0255 0x19045ef450b89b2))) (q (q (w 0x221e31f890e90cb 0x118a31ec63d1935 0xcac57b44638896 0xe4e0658392911b) (w 0x1a9244ccba71829 0x1242fb46a58c6e 0x186e002861a8bef 0x2b12246c48d1dd5)) (q (w 0x1904579489f8c66 0x221631c88848c83 0x105a458c46f1a9d 0x190c55d44178656) (w 0x15562aa8a248c87 0x266a310c6390c41 0x18ec14648cf8c76 0x18ee5d38318851b)))) (q (q (q (w 0x1b0a47bc02715d5 0x17d409547b38f66 0x243e5ea8ba68257 0x340a492c6311a59) (w 0x142fb46378c6e 0x18fe31f8b3a8bef 0x155220bc32d082d 0x17d41464555869a)) (q (w 0x24ce1d48394851b 0x30922e3c0e70b8d 0x3ca461749559112 0x30fc62c834d000a) (w 0xbb4619499b9886 0x27c60b2852893d3 0x1e3a514c631103d 0x18c43f54a6b8c62))) (q (q (w 0x3fc31887be94f7 0x5443da4ac59452 0x12e407a8dde82a3 0x63c3c94aeb897e) (w 0x27346a1814895e7 0x59c3c58079029e 0x21404b49cd812e 0x9e415a8d370f26)) (q (w 0x2e4415d81e502f2 0x34dc3c98d59013e 0x5e415a817b04f2 0x27c15d8b9103ca) (w 0x34ac3d142b59262 0x298c3ce8097091e 0x37540db860d0b9a 0x6b414d80dd15ae)))))) (q (q (q (q (q (w 0xad438284a70576 0x172a0d6c931013e 0x172e07c82b585de 0x1eec3f38c850569) (w 0x53c04f89310576 0x19d215ac1ad02ca 0x5940a783391ae6 0x6b403c82b507d6)) (q (w 0x172c3be42b5812e 0x24c415d82b50ef2 0x5940b3814f013e 0x59c3bb42b5835a) (w 0x185c5eb4339835a 0x6643068cf31d82 0x172e04f82bb044e 0x241c39d8c771399))) (q (q (w 0x24c40fa869910a2 0x156419c817b02ca 0x6643c98c710b96 0x27c15d82b5044e) (w 0x25c1dd81ad02ce 0x27c24080aa835b 0x20f40d6c1ad056a 0x2a0469981d6856b)) (q (w 0x6646c88c370a4a 0x183219cc09f0576 0xae413788b51af2 0xad419c82bb1caa) (w 0xae604f85251baa 0xce415c830d0d05 0x231215cc09f056a 0xc3448844818b2a)))) (q (q (q (w 0xce415c818f013e 0x3994517430d856a 0x28f441045cb8776 0x2c6c787a50b96) (w 0x390414b80dd041e 0xaec04b8931061a 0x65c04f81ad0672 0x334215ac2b50572)) (q (w 0x338447242b98b9e 0x3744b68c98861b 0xaec72a817512b2 0x24a219cc931013e) (w 0xeec40b8dbb0212 0xc3440683390c2a 0x1f8c4108d4900f2 0x6b449888230f0e))) (q (q (w 0xce2186c0970776 0x25c03c83398c2a 0x9bc4848cd28b97 0x3bc54582970536) (w 0x172c4348203091e 0x24002809f0576 0x1e4c1dd8e65056a 0x25c498830d0bd2)) (q (w 0xdee1bd879c8b97 0x34fa303cce10c0d 0xeec14b89ab0b9e 0x1404f82bb012e) (w 0x15645b945cf856a 0x1c4c419848f0c26 0x52c33a883f12ba 0x172c30385cf01ba))))) (q (q (q (q (w 0xeec732809f0576 0x24c418685e90f26 0x34c22e5c09700f2 0xc341dd881b1abe) (w 0x18ba2e7c5cb012e 0xce4414881115be 0x399403c85cb0b9e 0x24c418680970776)) (q (w 0x21a42ac8d7a8673 0xeec732809f140e 0x1e2c498830d012e 0x37447c430d8672) (w 0x3b046388cd3129e 0x1404b83bb0f26 0xc34113817b056a 0x5aa19cc09f0576))) (q (q (w 0x80c0c781791b16 0x112c15a833903a2 0xaec1868227035a 0x2ac04f418f813e) (w 0x1a0a055c18f041e 0x83c0c7430d84f2 0x5845a287b68673 0xa6c231822f01ba)) (q (w 0x1f8c04f82bb1baa 0x1e4c2f487410b97 0x24c40c780ab0672 0x2ae15a8005035a) (w 0x14668830d0e81 0x63c23183b4831f 0xaec055814f1722 0x2ae15a81ad013e)))) (q (q (q (w 0x1494231814f0b95 0x208c3c6818f813e 0x25c1dd87930bd2 0x27c29281ad1262) (w 0x22d44fc8bc0856b 0x82410186831612 0xeec6ea829b056a 0x2ac04f82bb012e)) (q (w 0x25c1dd878c856b 0x6643c985e91046 0x6b449880ab056a 0x13842dc823e861b) (w 0x1d444d2862701fa 0x1d0c48289691c7e 0x7da07ec2ef11b6 0x71407e8693010a))) (q (q (w 0xc3478187b70e4e 0xaec2fa827d0fc6 0x25c0ca817b013e 0x6643c985e91046) (w 0x6b449880ab056a 0x3afc30c881681fb 0x112c0a78097010a 0x24c40cc87930bd2)) (q (w 0x27c05582b5035a 0x35244d640fd81fa 0x1edc4288f030e76 0x208c04280fd03ea) (w 0x6540cc87930bd2 0x6b405582b502f6 0xaec04b83bb1262 0x367c04b40ab813e))))))) (q (q (q (q (q (q (w 0x112c0a7822702f6 0x85c034829701ba 0x1a604f82bb0156 0x1e4a07ec2110155) (w 0x26fa034c0fd00d2 0x395c788892f13f2 0x25c1dd82971e4e 0x8740bc809f0576)) (q (w 0x150207ec0ab042e 0x381c2ac88211b5e 0x2c241378c99104a 0x1a5439280fd0522) (w 0xaec3c3807b03ea 0x8840bd809703da 0x2ac10b821d02f2 0x2c2207ec7c7013e))) (q (q (w 0x37540558217043a 0x344a0cac0fd013e 0x296441088a30c3a 0xaec0ca8d05104a) (w 0x1a43f18dd5045e 0x2ac0c7878700f6 0x25c3e380fd013e 0x27a034c0ab1952)) (q (w 0x25a07ec0ab0376 0x27c12b814f0aa6 0x1a407e82110f26 0x357414d418f8156) (w 0x8443c98c71031e 0xaec11080970776 0x1a407e809f04ae 0x36bc61440698156)))) (q (q (q (w 0x250204bc821104a 0x27e626874b0b86 0x1e82055c0690f31 0x15cc31640fd9da2) (w 0x6560db8c08831f 0x6b63ff81090fb9 0x5e20ddc10919e1 0x3b840a4423f8326)) (q (w 0x6ec3cf42b5943a 0xc3643487a08577 0x26600380090131 0x276a19ccb690291) (w 0x247440b88010e4e 0x1f6c1b887f08897 0x118e3f48943120e 0x1f22270c94d0ff5))) (q (q (w 0xa9c41845259aa6 0x1b5a2a9c7d70fee 0x2144024573854e 0x172e20f8af48b87) (w 0x11d22e7c4d10ffd 0xf9c75545e9866e 0x1f5230ec5b10b5a 0x20d45e5462d81ce)) (q (w 0x1184491467588c2 0x303c657862c8e83 0x37a23c6c47708ea 0x1f1e28c885307c6) (w 0xd0c4c78ad51375 0x20f61d1870a9067 0x10242078415082d 0x103e55a8d1d138e))))) (q (q (q (q (w 0x2d221e6cbd10799 0x110220bc56f0cea 0x116c4e7811f11d6 0xa7c307483f93a6) (w 0x214633f86cb142a 0x1fea45ac0690f29 0x2e9c3fb87f51776 0x157c2ae8ae2918b)) (q (w 0x337a47cc5b10b5e 0xe0c1e349058a8e 0xcdc2998a5a9213 0x248e2ca8c8a9223) (w 0x51a494cdb11dc1 0x151c4a345218a42 0x241c2394547974e 0x1f34542877a88e7))) (q (q (w 0x27443f480e7120e 0x25060e28a92925f 0x251e3f881570f09 0x154a4a6ce9f0fa1) (w 0xc5e5d383170e2e 0x30424a7c7350b15 0xe0c6a388e108e6 0x244440c4473810a)) (q (w 0x3692488c81f1016 0x21ec47583d9009a 0x25b65c5853e92d3 0x16224dfc09d01a5) (w 0x130c4348d2509a6 0x27362db8b4a8b13 0x162a4fcc2bf1971 0x15021ccc3990742)))) (q (q (q (w 0x16c250ac1ab034a 0xda61b383691122 0x21a2448c5330fc9 0x7144494a1d892e) (w 0x7ee0fd8792947b 0x1e4a52cc6eb0795 0x156c75a4a63812a 0x1fdc0ab878a9503)) (q (w 0x2ad635987989517 0x29c256ac06903d1 0x20e256bc40902c6 0x1dc58548398ab2) (w 0x2a7603e8a9c95bf 0x2b8e4118daf1435 0xa4a4dcc9b90535 0xa4e55d829f16d6))) (q (q (w 0x26e257bc2f50f71 0x22ea583c3d5004e 0xddc46348bb8c2e 0x14a22c0c5810b0a) (w 0x5742c086091c5e 0x6e4034814f155a 0xd1c1ba8a989613 0x2e9c55d43478652)) (q (w 0x2c2414f80ab00d2 0x4dc11343759176 0x15fa09bc0050326 0x1d2209bc137068e) (w 0x34cc0cb80290bda 0x34444e14347844e 0x1445d8137068e 0xdd4699861906ea)))))) (q (q (q (q (q (w 0x1e1472c878e826f 0xdd60348aac868f 0x1e3c3c4855b0c41 0x2f3c294457f82ae) (w 0x1d2671886219c5e 0x2a2c0ae857f029e 0x1cec3aa8375062a 0x19fc3738abb0d96)) (q (w 0x22ec0558069174e 0x27c4d8415d853e 0x2545f2896a813f 0x15fe0ae8619000a) (w 0x26e6583801f1371 0x55c4e1cc810f11 0x2b7c4e14947928e 0x270c56f87849387))) (q (q (w 0x1e4c3ce8ba7128e 0x26c43a5867f0156 0x22ec0348ba70afe 0x15fe30b87a70c32) (w 0x5742bf822f1511 0x15fe03b878a82bb 0x22ee3f488691aa1 0x1400f802712d5)) (q (w 0x2b7c3c349478c32 0x19fc1ee80ab10d2 0x2e9c0ae840706ea 0x269c62649c380d2) (w 0x2aec21385fb053e 0x2e9c40b8825104e 0x2b7c3c745fb80d2 0x2ac4e185fb092e)))) (q (q (q (w 0x101c1ba867f128e 0x185c0348ba702ba 0x2b7c3c145fb8c32 0x1a45d3867f0bf6) (w 0x57420383750156 0x209614f8aba8bf7 0xdd42fd8c991b3a 0x2ac0348ba7080e)) (q (w 0x251c0ae81370c2e 0x291449985b48bf7 0x186400287930bf6 0x2e622fdc15d026e) (w 0xdd61ba8a47080e 0x2ac0348ba70525 0x65c1068e5f039a 0x1864002896b004e))) (q (q (w 0x5742fd8375012a 0x6e45b54027826e 0xc3209bc29b053a 0xf742048ad519ee) (w 0x5760138069174e 0x327432183f111cd 0x1ea43d284cd154a 0x21a4261839f0f3e)) (q (w 0x1b9c39d80ab0f42 0x2b5430c8069174e 0xfda0dcc7a319ee 0x215419a83a10bbe) (w 0x1e941f08885193a 0x1ea43cf879d0f4e 0x1cec47086fb0142 0x6e428786e70eaa))))) (q (q (q (q (w 0x2e9c30c87a3004e 0xfda149c3bb00d2 0x124c4428c9d0742 0x1ea43ce87a50932) (w 0x1cec05087a30526 0x1a45d383bb0dce 0x185c01381b90a1e 0x231c1b6852a8373)) (q (w 0x2f12149c14f15aa 0xdf43578c2702c6 0x9c0478a471106 0xc363ce86190f3e) (w 0xcd41cf84cd1d41 0x1e841f088690986 0x1c1c149830d19ee 0x1e8c3d388e10df6))) (q (q (w 0x2e9c1dd879f0f3a 0x9c04780a100d2 0x5740dc85a90c32 0x5744b341b98c2e) (w 0x576013808f0372 0x295c1218a7f1c81 0x64c0138d7f044e 0x1ef442e41b982ba)) (q (w 0xa4e034814f15aa 0xadc0bc82190a99 0x1a45d381b9053e 0x57414981930156) (w 0xa7c2a64193804e 0x6745d582270ade 0x1a45d382930326 0x64e0ae80270156)))) (q (q (q (w 0x65c11382b71bcd 0x9e013815d0326 0x2540cb800503ae 0x2c4056813082bb) (w 0x64e1d38a44815b 0x64a0dccadf0cfd 0x2e9c2a64193875a 0x1e5a10cc29f00d2)) (q (w 0xba41684293804e 0x274454e8b0a85a3 0x12543d288870db2 0xc36373867f0922) (w 0x2e9c43483dd17cd 0x2fcc169437580d2 0x1b9c3d2830d110e 0xc346998374861b))) (q (q (w 0x2ac0068069174e 0xc360ae87930f3a 0x1e821bacaa50f49 0x2ac10c8293061a) (w 0xa4e2b78baa8433 0x2ac14f86d70f2d 0x1a45d3867f0d96 0xa4c3d2430d804e)) (q (w 0x2ea430a85388743 0x2c742aa89908a9b 0x15560ce80051406 0x2a6420e808f07b5) (w 0x14257832d072a 0x15545d5857506a2 0x286a047c2930a9a 0xc641d086c112c6)))))))) (q (q (q (q (q (q (q (w 0x91c06d813905c6 0x2ea42988ba70532 0x155401381210156 0x53c0c984ab0a9a) (w 0x3394034893902d2 0xdf46fe80070526 0x272c5e78a450756 0x2eac1a8819d011e)) (q (w 0x23c5e78967003e 0xa542e6860e811f 0x6760478ba9033a 0x15640348ba700c1) (w 0x375c363895d1756 0x2b54055819d053e 0x18614987a50526 0x67629381931531))) (q (q (w 0xe541ed80950451 0x1840ce840907f6 0x141a88069011e 0x2ea429c82930a9a) (w 0x1b5c420837080c3 0x676002893e811f 0x2e9c114c3b90cfd 0x91e3cb80ab00d2)) (q (w 0xa4e0a7874910b9 0x2542123c069048e 0x9c1234319894e 0x7c4c142478632) (w 0x15ec064829b0633 0x5740308a451732 0x3261238ad5061a 0x8bc4af82450cf1)))) (q (q (q (w 0x48406d82990266 0x16d430b866d0c12 0x2b543c98bad0a6e 0xdf41c683a90756) (w 0x1bc04a802102da 0x2cfc254841f139e 0x30e45f48c25148a 0x3244a880eb1392)) (q (w 0x91c0308069000e 0xff459f89508193 0x8a43cb40c98192 0x2ac56a8069174e) (w 0x32612380c9004e 0x23fc0bd8f0503e9 0x10ec33f84c30536 0x3ac4e48069174e))) (q (q (w 0x91c10c8951091e 0x26f44c841218192 0x30e41ee89b90242 0x8644a884a901d6) (w 0x2e9c43480c9048e 0x8644a8848f00d2 0x2e9c41280c9048e 0x91c10c412180d2)) (q (w 0x3ac5f442298192 0x3ac61c8954848b 0xa5a090c1210452 0x3ac4e4829b0572) (w 0xf62030c0c900c2 0xd3c4ad802b015e 0x65c0ae895101d6 0xae0648247012a))))) (q (q (q (q (w 0x71436b87310b1d 0x1843f18727053e 0xdf41c68bad0c2e 0x32400388891846) (w 0x2cfc0758c391392 0xac3c9812112a2 0x2e9c33f4061848e 0x1843c38adf00d2)) (q (w 0x91c0908069174e 0x91c10c802b0f26 0x91c56a80ab0192 0x18622784308057) (w 0x2be00280930e79 0x152064c06910b9 0x28ac1c7805b0096 0x5d44e0404b8116))) (q (q (w 0x4864558a3680b7 0x18920aec19b1be5 0x1b642f2886308a6 0x1d8436083151546) (w 0x1cec2d685650dce 0x17f468442198dce 0x19fa114c2ab055a 0x1bdc25d424796ae)) (q (w 0x224c7198dec8533 0xa6e3a881c51146 0x2de461f85b319c5 0x945f442b9869a) (w 0xc3661f8c43171e 0xb21a8c5ed065d 0x20d428643a1819a 0xee601683a1131e)))) (q (q (q (w 0x184a20ec4a70a59 0x2932218c57b0366 0xd341a844ab8eae 0x12be541843706a3) (w 0x374073887f0f39 0x241440044bb80de 0x1c6c09e82848a1b 0x1b2c15082310dae)) (q (w 0x1536174867f0d56 0x27942dc874f0b59 0x1cd44ae8c610b1a 0x115c33f865d147e) (w 0x18dc1cf82e91476 0xd9455f45558b2a 0x16b4152839f0aaa 0x28fc4ae86bf145e))) (q (q (w 0x28ec22b867f0d96 0x1b0c2ca863705d2 0x1b0c2a687eb0b52 0x103a22bc7eb0b52) (w 0x3d4c68e440f82c6 0x704390454d9656 0x15d67128d268aab 0x19822bdc2e3159d)) (q (w 0x38b44e945ad8c92 0x12fa2dace1709ce 0x1c1c08189d10176 0x1641ca45b98fd2) (w 0xcdc24b84788b9b 0x377446e8a328bcb 0x17f61f384de8bf7 0xf0a1b6c36d0a59)))))) (q (q (q (q (q (w 0x24021e1c42901c2 0x14c4b5463784d2 0x6645ac466187b6 0x19e64668bfa8cdb) (w 0x1aea363c1090299 0x1e4a092c127024a 0x1cec66b412783fa 0x129c3d486310dce)) (q (w 0x1bdc4e287a48def 0x271c25284a70752 0x1e8c250879b023e 0x1c8645087968753) (w 0x2cac30b879f029e 0x271403783b30c2a 0x47c4e384a507ae 0x19fc44784a10f36))) (q (q (w 0xea425387a90c62 0xea466b87a48753 0x1e8c31886e70e76 0x296a1d4c4a70f52) (w 0x18e431788710ebe 0x1ea4250879b023e 0x76c4594731894e 0x17fc313858d04c6)) (q (w 0x113c3aa87610e6a 0x249450586e70c5e 0x164c2ee86311312 0x14cc3d48397138a) (w 0xd7447c473d8f46 0x329452d858b03ba 0x1cec438873512da 0x18bc2f085df06fa)))) (q (q (q (w 0x156c39f87310dce 0x14cc39e87a50c72 0x11bc3d183a90f4e 0x129c3d484a5091e) (w 0x1e6c08f89c7072e 0x91c3cc43a98942 0x53c0348793174e 0x2cac5da81fd01d2)) (q (w 0x1a5c5f08c3f0016 0xe3c25385b70a72 0xe34794806f074e 0x128408f83a911d6) (w 0x1e620fec9c70f36 0x1e5c43088a31952 0xe9c595814f0c2e 0x7f43d38f2900de))) (q (q (w 0xea4475867f11fe 0x271c3cd84a1023e 0x2ecc2988a1a83fb 0x18bc39a81fd0f4a) (w 0x23ac1be834d094e 0x1e6c250811f0752 0x1d520fec4a7112a 0x177431885ff0dce)) (q (w 0x83c03c8776848f 0x36643c988c30f86 0x15642a783311b2a 0x18bc3aa86e90bfe) (w 0x262431883830dce 0x1e9c29c879f0bba 0x1ea424786170c32 0x31121c6c1fd094e))))) (q (q (q (q (w 0x189c2ac87a50b26 0x123c6d585ff1476 0x1d5425387a90942 0x1e921d3c6e70ec2) (w 0x5943bb8b21146a 0xba43c88799081e 0x7f425083a705de 0x12944e9838d0f2e)) (q (w 0xe9e25387a90c62 0x18bc19886e90a11 0x18e41f588790753 0x1e475f45df8b52) (w 0x28240b287770f22 0x21843cc45e1829e 0x2cac0a785e10e63 0x1e7c1c68797138e))) (q (q (w 0x288239ec1fd074e 0xe843c887a705de 0x279c39e84cb17f6 0x129c3d484a1094a) (w 0x1cf61d3838d0f2e 0x18bc2ef873510cd 0x1e4420787770c62 0x1cf43d2859513b2)) (q (w 0xe9c3cf83830c62 0x1ea4252838d0f2e 0x28ea1c6c1fd094e 0x1bdc3d143a78bba) (w 0x18a22efc7a5071a 0xabc45982e9089e 0x28542e08239046a 0x1c943a685ff13d2)))) (q (q (q (w 0x1dbc50587550ec2 0x18c44c485dd0dce 0x1e8c1cb87a70a66 0x69c3cc42358f52) (w 0xb4595814f0bc2 0x19fc36586150f3e 0x8d43d483bb0c62 0x7f41c685df0f2e)) (q (w 0x8d624784a7138e 0x164c2998383129d 0x27143d3879f0c5e 0x18c43d186170c32) (w 0x1ec47e42af8f52 0x1a43ca82110f26 0x7f425282ae8bc3 0x12842ef89e7071a))) (q (q (w 0x1dda0fec4a7046a 0x330211ac2210bc2 0x5944e289bb098a 0x268c46384071432) (w 0x18c40fe82350f36 0x8d610b87a90f46 0x13bc58286171601 0xbd43c88bfb09d2)) (q (w 0x132c31286290b26 0x42a157c63103fa 0xf1c48480b7070e 0x48c03c8a85152e) (w 0x18bc374867f111e 0x1ddc03a8169029e 0x149c3cd83dd082a 0x1ba415785291346))))))) (q (q (w 0x7f4373862f0ec2 0x358c11a87990592 0x1d63d486310f46 0x18a40a784cb1655) (w 0x1e643e182e90dae 0x19e211ac7a90c62 0x18a4177879102ca 0x1dda157c1fd0996)) (q (w 0x59c3cd87911d8a 0x14a44d189f1029e 0x223c3b08235055e 0x7f433f86e70d96) (w 0x1d43cb87a90c62 0x46b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,145141507874825),(8,316930786121301579682527002642),(14,7674741838959682371724),(17,118761685377159),(19,963884132261617799),(21,136903090692231),(22,1094496220117393614),(33,544755279439118145865691332752),(37,936862535705043083),(45,131954281717904),(46,1121499123834839191),(48,12470512455318239862802),(51,9150620989088540393569),(52,1581239),(53,515044717463179285298995609736),(54,40047192331988312521137636160897663115),(58,9150670554529072341179),(71,3357600187830268854294),(75,73148498597835663718744102),(76,113259563843727),(77,9187568539678109270162),(78,14362787991),(79,599232500292108834897782300722),(83,105561236906039),(85,1499200),(86,7711585785862536986769),(87,8486434621845811880075),(97,25994783138088232987738118),(100,12282200097),(102,8523391177432659263695),(104,1089987120515678387),(106,16174653486),(120,13577312604388663763017),(121,1657386792259280973),(126,15033663521),(133,27202970889757340920266758),(135,544751652661609759083127242892),(142,1085487363003891728),(143,123709286916303),(144,38690090848694060878143520),(146,14020070494798304485403),(147,11208351790),(149,1035928528602734689),(150,13355960679953819361322),(151,75264561576132710787383496),(154,101716369670293),(155,8597025012095827361942),(157,132503232118830),(162,8929264587446643253417),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,157231907782670),(168,981870486713802769),(170,1666398390298927154),(174,9150666051479267565703),(175,53332220059677),(183,911232676960712175905661231149),(184,222104838832168),(191,31131758528153741401669642),(193,4722632225487585665066),(199,132506655146153),(201,121509928083591),(202,127008761045161),(206,932347389729431687),(207,8523413684433464967302),(211,175926223003680),(214,981897980947316763),(215,8560329684531908362414),(220,576496489585704977),(221,1558295504352829499),(229,17531121683048928624328710),(233,120408201593003),(234,8486466158037782855851),(235,837765749099577482),(239,1414190210337841178),(240,1540347076943732806),(241,1121530462130905259),(244,15033958433),(245,544755278406032920444406988938),(253,11476787246),(254,15101272279),(258,11611021358),(268,316949224232551284110629732392),(271,1121528813466951794),(273,864795043982278800),(274,131954281717934),(275,1121499123901980838),(276,911160443089448252067805667385),(277,1035933475129811008),(282,74962293182702160618897524),(287,9187320822455069933703),(288,34456525915544701768908806),(290,968387731620216967),(291,66528171851864),(294,576510784042172430),(296,102266997989527),(299,1121528813467213953),(306,1819518574713471015),(314,9187523502581048852648),(326,73148867559747532907880498),(329,1121520016166486049),(332,1544785255830536218),(333,896359866548362811532611280914),(344,36270172939919374458191912),(346,10552519497145680920590),(348,8892371099301170503862),(349,1558365323341193275),(353,3357667752819997138958),(354,9150454358654328406176),(360,1414166021082071066),(361,1837521980254511180),(362,409868251980709917),(379,864776896872423488),(380,19345063877848428003524636),(387,846820508149126327687409426454),(388,105565801365660),(389,569519219266552935536223912070),(390,69823804979453883109982376),(395,792356587398761429513231892512),(396,114363102060679),(398,8486484144393913065499),(403,25995004526041467670028294),(409,576523980329640015),(412,70370891874318),(419,916150590515426508145647042576),(421,8302021239699354034383),(424,8523364152535823220878),(425,1040455773166362759),(436,316946805495342236873173114894),(437,12953198638),(438,8302030243050049241230),(440,1288079525166710806),(441,8855446081008154804368),(442,131945757900832),(445,12323388868188455952398),(447,27506161805062804009533446),(450,127007620407462),(453,12175256457150223441930),(454,127008694280407),(457,8117553794013985955987),(460,199018181959757),(464,8966158072847431033040),(467,66528171925564),(468,896286700698468431),(471,130307229155533),(474,15033565217),(476,8966203114341464228055),(480,75264561576121164908560528),(481,856757880895007686586643202067),(482,1504246261309063238),(483,1504246261309063182),(484,1504246261309030414),(485,1504245711217672206),(486,616566985831266862540575596744),(496,12618090910408166268998),(507,29017319088589939268976656),(519,123709487816849),(521,1013428676904624273),(523,9187568552323835470024),(524,12987016787981905813536),(526,1121520016703488160),(528,225331384349031170059056332806),(529,34759827421229969580310534),(536,136905372663977),(542,8523382168583599734931),(549,8855446081557708406826),(554,7707632598309672750977353947643976),(555,9150422796068910014519),(561,65893541556461497951191062),(568,1085494518890602715),(569,7083959599704616329242),(570,1540279456911474758),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(576,4169401053806638399517),(579,972895731106103367),(582,14020606473185700462652),(591,4427619445341766123592),(597,8486475169637500330190),(599,73450766910246507081433230),(604,1558296054712647754),(605,1040445317067235343),(606,1558296054712582170),(607,1558295504352788506),(609,576514084792107040),(623,53331682918429),(624,1117015865776078881),(629,121510733349021),(630,576514084792041504),(633,123160135155913),(634,123160135155868),(635,12987016787981636993041),(636,2176927492972105408529),(637,12987052816778052313120),(638,614090803299830711702534963232),(639,12987052816778924777545),(640,1008919579114192929),(641,856757874586225719177231654945),(642,856689267197407851383156326406),(643,175926223011872),(644,1504252308690165830),(645,409871000759779357),(646,67707446533491137155129370),(651,12987084341976316444752),(652,12987084341976316444704),(653,12987084341976316379168),(654,1711431636585504828),(656,3394610782210772647958),(658,9150449853955188408377),(670,12953395246),(675,73148055794948284627812378),(676,1085495067505451150),(678,8892344073855115559072),(681,9150666030035837517881),(682,36574323040877372347080744),(689,13208413748962376736809),(693,576504186167099414),(694,891425031574052344718489354278),(696,132506654998729),(697,11806461178467112640544),(698,1121502422705201312),(701,106113609998393),(702,1080987069696835665),(703,1080943082922696719),(704,74961998034796980729086112),(707,136353267327054),(708,539804122564168692977491443744),(721,106390194929469433955590176),(722,132504104435745),(723,9150670554527931392200),(725,75264524642109967430238414),(726,145686498721798),(730,1121528813467689120),(732,576510785048805395),(737,1080977167783157775),(739,12618036865013211848759),(740,1008926176184057889),(741,190229672321053),(742,8043699262072315584653),(743,981897974974750798),(744,1089998117846769830),(745,132506185113633),(746,539804123670973337397513945110),(747,12618554794363857715222),(748,1918673076490464280591),(754,103367622153040725921095702),(755,106390195037559124419862560),(756,12618036865563303231567),(757,104580127140965141401460814),(758,113813212414094),(761,1558296054712647739),(763,7896138809287613046923),(764,940945655755205035361619640377),(765,265739867953274894),(766,508960089508675613),(771,69521278372098009280929806),(781,936862535235518603),(782,111230030769513164224397409),(784,9187491973536373014685),(790,1035927976699158551),(791,3473536),(795,8523229028602338467990),(797,1441257438237392928),(798,1441218405574451232),(799,508960090113040416),(800,4169432579004432842784),(801,53330676482080),(802,213856219643910),(803,8486466158039661658246),(804,216055242899462),(805,218254266155014),(806,213308745809960),(807,220457719136328),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,3449143),(812,9187564043226314096814),(813,1288072926284922897),(814,3547451),(815,1585320401054203933),(816,981898531509198990),(817,3350797),(819,3514641),(820,3547409),(821,3209985700644520198170),(822,8523238035801190350995),(823,1013430876934668495),(826,1085495068377948360),(827,213310893555784),(829,1116992770998689846),(830,216057524879400),(831,3539072),(832,3187015),(833,12953485487),(834,3186983),(837,3350823),(838,17531343052985563827470346),(839,3394610782213994307598),(840,8523382168583667310797),(843,1089990971020664967),(845,8486470650642897944723),(846,34456378341592113233592338),(848,9150666047630171045977),(849,4722830383870988599310),(850,34759015656393339046199318),(851,1094498969097773234),(852,31435871654542306642878486),(853,3547447),(855,9150598488137800417440),(857,9664208929),(858,270248416389578766),(859,100063678832697),(860,981890282352754721),(861,1711434386572542012),(862,75264487721597473333584079),(863,175926223003704),(865,16644964481),(867,1288079525166628878),(869,3547457),(870,218258695880776),(871,3099395317538511470598),(872,3318087),(873,3318109),(874,842269349062525062),(875,1441187618846343200),(876,224306009833544),(877,1288077325875019802),(878,1288077325875019790),(879,1835137),(882,9187559539076259971189),(883,3383424),(884,3481935),(885,3514703),(887,3187027),(890,3383639),(892,3449175),(893,3514711),(895,9187568539678377894089),(896,1121520016233603229),(897,27506272499037494252404765),(898,136903694753961),(899,3514715),(900,968374537145081902),(901,29017651170518961222123548),(902,64685206127272410331078795),(904,53332421574688),(906,896330855206393167322034995242),(907,1441214007528095776),(908,3023201),(909,576493741612089370),(910,10469515297),(912,1288131754116513806),(913,8892199917430521282694),(914,3449191),(915,131956428611680),(920,12885385248),(921,10552519497145680920598),(922,3481963),(923,9150593984536695742522),(924,576509136654090295),(927,544999334170386520),(928,9187559539076595622088),(929,3416427),(930,932341341543014539),(933,3416435),(934,3449203),(936,1630365194092240943),(937,53332421509152),(940,599232500034115663481835536518),(941,1040432130646196270),(942,1824024375511933004),(945,8855419053355559501905),(946,38688983926947801589170246),(947,12953485457),(948,869298094323687584),(949,8486484158686758821927),(950,1630365194092503119),(951,3440768),(952,9150670554527931400392),(953,38689869442725882091987023),(954,66528037666920),(960,927847086018904097),(966,103371644007166285533864018),(985,131953811882113),(990,1121520013012082833),(992,819750799357165583),(993,136352328237113),(994,1085484072322023622),(995,123323420685034151867965472),(999,100953275899579284265820174),(1007,1085487920612253835),(1012,3506304),(1020,1013430326641827997),(1027,12987016787981905428497),(1033,1630427864644411439),(1038,6937153602761000305435512970862614),(1045,11807033199945849511968),(1047,1585320401255989280),(1049,8892299034010014261387),(1050,14832836817),(1051,113813011112078),(1052,1612416773058781282),(1053,166029410254865),(1054,32946770778245046251094044),(1055,73148535495878545237467336),(1056,2629919),(1057,2941231),(1058,9150621011627119288416),(1059,127008761110697),(1060,986406530055766216),(1061,4722659247633897537550),(1062,3449209),(1063,1008908577555570715),(1064,75264635254966529005191197),(1065,12987084341976047943712),(1066,13872496542763753201752),(1067,1035947773545725979),(1068,4464630029827000500253),(1069,136904298438801),(1070,12886179873),(1071,3088695),(1072,4362559520),(1074,1441214007527866397),(1076,576514084523606048),(1077,1441187618913452064),(1078,9187568552323835429075),(1079,1657430223572762704),(1080,3481959),(1081,576523981134807078),(1082,9150666050926625685601),(1083,1117024664621293736),(1084,9150666051479267770566),(1085,972895730972352647),(1086,111610229284998),(1087,1040449725315334286),(1088,977397681265098894),(1090,66528037625936),(1091,1855545175393804320),(1092,116562259992721),(1093,8929264586899236511901),(1094,75264598469620858474914005),(1095,3547423),(1096,1035930176594927674),(1097,1360143716006092842),(1098,2031745),(1099,1121528813870080169),(1100,74961887183172657987985472),(1101,114363101986887),(1102,8486322025257252274310),(1103,7785554012),(1105,166030215602190),(1106,1008911880117420065),(1107,12685050024),(1108,12482781245),(1110,124523824041332732282282016),(1111,1013423728900579470),(1112,103371201177185291808202822),(1113,36573880323514957748928556),(1114,1581110),(1115,1657391190910009385),(1116,7584096335),(1117,4908897787115657044928363512463382),(1118,211692274378293262),(1119,36271648864106050285371436),(1120,27506272503542194532073478),(1121,1044962122311065775),(1122,111230326070596811302240320),(1123,1085491219751624864),(1124,3514721),(1125,3579082729848245288992),(1126,1085491219751575712),(1127,111230030490286139036721249),(1128,594280738806801738289658585130),(1129,8486322008206566809616),(1130,102814874558598),(1131,9187446934790850674869),(1132,2454453841690544221455374980022290),(1133,3416379),(1135,534855082268526168386226962446),(1136,3506368),(1137,968375087236817043),(1138,100949475365900790123339790),(1140,1013431426891784399),(1141,1040449725382910154),(1142,1094495120471548102),(1143,3481903),(1144,1396217593001721878),(1145,1121523314097250473),(1146,972895731307700371),(1147,126458401448087),(1149,1504252308622983182),(1150,576517380843626510),(1151,3547439),(1152,1040432131183337622),(1153,9150593984536427307062),(1155,3514655),(1156,1504252308690165774),(1157,9150593972441799458873),(1158,1008926173768187931),(1159,103916399558785),(1160,7261716725888061932480330596040783),(1161,8855473083357954695207),(1162,1794162),(1163,4868355254758180790965210977534094),(1164,15435980899),(1165,842273747645841542),(1166,16107962497),(1167,3416411),(1168,4543799540227452726747481758023706),(1169,202317723664464),(1170,66528171884636),(1171,837748700830187535),(1172,119859250954267),(1173,2951834874649145196561),(1174,16644833409),(1175,62266394973584953698418714),(1176,1966209),(1178,68009899709672679297040544),(1179,837765747488931879),(1180,1013423729370775712),(1181,1035945575932190859),(1182,1040432130981970062),(1184,576493741612064794),(1185,70373106745376),(1186,532509),(1188,864793938631483456),(1189,13208413754460270542886),(1190,981886985562406939),(1192,972895730905047175),(1193,1504246261309030447),(1195,8855378513267365576845),(1196,70370891841550),(1199,123159933321309),(1200,1080987070167130256),(1202,576511335945879578),(1204,8523368657784785199302),(1205,981898531508961418),(1206,7261360160768925175141195976376392),(1207,576527279736946744),(1208,113812742193233),(1209,12416614571),(1210,38385170492571267276562905856058064922),(1211,17833685210871661313736710),(1212,1918659564040838266886),(1213,1918673076490464280582),(1214,1950129011758137376),(1215,1360119526213337102),(1216,199025228611682),(1218,1666398390298755122),(1219,7932924208295196278922),(1220,66528171720760),(1221,1116994973847191595),(1222,12482633771),(1223,132505379938511),(1224,8929206034605582499975),(1225,1288061931168702486),(1226,13208332681418425950255),(1227,576491542320398358),(1228,1711431637323751453),(1229,69823804979456633566838958),(1230,1103514961828012178),(1231,576493741612089391),(1232,1013430327178813600),(1233,1085491220020134095),(1234,208914793332796),(1236,8486470663288824971407),(1237,8486470663288824971398),(1238,24696987728),(1239,1040449725315760270),(1240,3408000),(1241,4722884429266077171738),(1242,864776894657568827),(1243,995413729243398294),(1245,1085485721589465289),(1247,64685279801646617910739091),(1250,9150670557827942711496),(1251,123709622509772),(1253,136904298930380),(1254,1121528812863561843),(1255,121510196502728),(1256,70370891874326),(1257,123709890977992),(1258,136903694680169),(1259,9187577558973267247304),(1261,576520132038877226),(1262,1085491219147604166),(1263,8486326530506415587462),(1264,1504253408134668358),(1265,846849518089030855946956030024),(1267,132506252378321),(1268,1711438234930077741),(1269,123709555318944),(1270,1117016417008984224),(1271,7261870236196289693586831184281622),(1272,1013430876934512797),(1273,15052930516600733884422),(1274,123709823721632),(1275,126447528566823),(1276,1121502422638174368),(1277,1094495120471548054),(1278,93469629595694),(1279,819734300642893839),(1280,12765561280206010277917),(1282,8043428996612623147089),(1283,7584153680),(1285,576524531696156754),(1286,70376529690716),(1287,576511335945879631),(1288,53332421525578),(1289,1121520016703504534),(1290,1612345298024603689),(1291,8301967184405774606478),(1293,199019188731978),(1294,4722911471756710117408),(1295,132506722214096),(1296,66528171753532),(1297,10470162465),(1298,1040449725517127830),(1299,96218677321870),(1300,136354072633434),(1301,114363102093451),(1302,1085494518957400233),(1303,925776),(1304,66524816007200),(1305,1288061931168702478),(1306,7583948817),(1307,544988887132012576),(1308,968376736571383955),(1309,7785553980),(1310,1360143716274593839),(1311,3473521),(1312,940940819793613608619046830160),(1313,576523981134839850),(1316,1950088878576943126),(1317,136904768421977),(1318,8486475169637500305608),(1319,53332488683552),(1320,8486466158589753508040),(1321,75264635363109005894017224),(1322,1121520017039089872),(1323,8486331036855090659496),(1324,1932087675817869326),(1325,13208413754460270772294),(1326,1585329197751664657),(1327,101716839465128),(1328,70371898638374),(1329,113809051148334),(1330,8560329705974331457736),(1331,1040455772629491847),(1332,1121530463808970968),(1333,136349106577424),(1334,1080992019110232231),(1335,1558296054712582203),(1336,123709354016928),(1337,891425031574052344718489616454),(1338,75264118786712700272099528),(1339,1396163716999209010),(1340,4462635249165255837419295248351370),(1341,136351925149754),(1342,31133049948876931300974606),(1344,108203325485551235314933807),(1345,1040450275608510671),(1346,1288072926284955665),(1347,4722803382066446860314),(1350,1117012562409168989),(1351,8486515704233438339277),(1352,10551947485560401297437),(1353,576493741612023834),(1354,127005875298350),(1355,576504185160384529),(1356,981899081869263046),(1357,132506722107596),(1359,224855966539786),(1360,15090724729618744590346),(1362,62126769537056),(1363,9187573055923462799573),(1364,4722884429816101527578),(1365,14362534027),(1366,123158188392481),(1367,1117012018962473160),(1368,4206317070394803175430),(1369,1013430326641533073),(1370,12886081569),(1371,1932094823784374298),(1372,968382784086392978),(1373,70373106712608),(1374,186368428949510),(1376,28110587807869520008265734),(1377,9150675063618673508408),(1378,9150566931049268863003),(1379,1360118426701742121),(1380,74962330049164858022953020),(1381,111834788989416825252872242),(1382,74961702832842558601289888),(1384,576496490458316832),(1385,106114953052305),(1387,1013427028039540881),(1388,24696987752),(1389,27506272508047443628711954),(1390,33853797224878442478633000),(1392,869298643676758173),(1393,109416642148230388211515466),(1394,4169455099202062680104),(1395,72542670448848202592682128),(1396,4021768552223655493672),(1397,856711332602670283501880361034),(1398,30830486416546749686562822),(1399,75264524642109967228846280),(1400,68010047283621420145582224),(1401,100616656707630),(1402,190221619183645),(1403,1035913683047817277),(1404,7627077366491404415415201427030088),(1405,8929174493463661822102),(1406,1711438234930520156),(1407,86446239720610822038487062),(1408,8929206035155875692742),(1409,1666456668710273139),(1413,15975456864322057404430),(1414,116008611299462),(1415,106393515834324201404899360),(1416,62266542601580736218923030),(1417,1013423728565035150),(1418,569508639874179046496250413171),(1419,1711434386572714076),(1420,30829305680793252013359110),(1421,127008761258150),(1423,747746613439941906456249729066),(1424,1085491220020101280),(1425,1441218405574598697),(1426,8929237561452778873033),(1428,4464621023177971605563),(1429,1085491220020125856),(1430,1089990971021205705),(1431,86446239810705904330080278),(1432,118761684885527),(1433,74962256293718160435437736),(1434,116008611340426),(1435,8560329705972183711912),(1436,104580127104928642834628634),(1438,1540294300318351379),(1439,136903762043084),(1440,1121523315976560841),(1441,576510784042172438),(1443,1121529363693281496),(1444,9187568552323835470040),(1445,1121529364297220297),(1448,8117409665079062012051),(1449,59485386977857125768675234441385836614),(1450,136905439715529),(1451,1072111387911986405949835575310),(1452,842273746773524627),(1453,1612416766616059942),(1454,576510782230208526),(1455,544988887400505424),(1456,7858853456289592868936),(1457,10403111055),(1458,1121520016703463627),(1459,75264561576132710451806408),(1461,842273747646120104),(1463,1121498024323154088),(1464,132506655072457),(1467,100065692762251),(1468,1044962122311327951),(1469,70370489188366),(1470,8486479672687237652682),(1471,1121515068766822581),(1472,932325396946477190),(1473,113809252556943),(1474,9187564044322335940742),(1475,69521536658088626178605256),(1476,8929206035155875651785),(1478,120409073868934),(1481,121510599155912),(1483,1094493471136735379),(1484,132506722107595),(1485,9187564043225576104141),(1489,614090803336724210853124243600),(1490,17531416866987303042629638),(1491,1572993),(1492,1040455772629557383),(1494,1089990971155439762),(1495,1040450275608486035),(1496,1040449725315375251),(1497,9150666051479267909830),(1498,12215181455),(1499,12618090910408166268950),(1500,508960090381549647),(1502,8966090515553747280019),(1503,576509136654090262),(1504,133056410730662),(1505,168780672630856),(1506,10469728283),(1507,16174817460),(1508,126449676312647),(1510,1121528813870399686),(1512,75264524637605818181296335),(1513,75264561490556619406639264),(1514,106115557187752),(1516,576493191252271130),(1517,4169455110749015408692),(1518,4464639049123836264488),(1520,74962330121229603585056975),(1521,846816881224440323224990384150),(1524,968387729405624455),(1525,4464621032526035189812),(1526,1085481323206942862),(1527,74962293182698311858643142),(1528,103916399558813),(1529,224854087524358),(1530,1441218405574549536),(1531,14020966698481915174944),(1532,222657211752454),(1533,123709890822301),(1534,932341341542989970),(1535,1666398390298886226),(1536,106115557032093),(1537,932356186829086859),(1538,981904030141407378),(1539,896312544523829383),(1541,74961702841851407526166688),(1542,1013430876330262673),(1543,1540279456911474743),(1545,28723388481),(1547,1040455772025577647),(1548,8043712753078981705863),(1549,1035933474257379361),(1550,1040448076048335047),(1551,4722884447410435317786),(1552,15827824379233628250182),(1555,12765664862997775466522),(1557,16174620718),(1558,1121523865061097589),(1560,8043483056850581823504),(1562,1044962122311065646),(1563,1040432681274695830),(1565,1103514964244193426),(1566,599232500292505204447992463560),(1567,1040455773166624934),(1568,599232500292500697545736077446),(1569,69823804979453883109982342),(1571,1288055334098911249),(1572,91282385720948003923419150),(1573,72543814313632103021019278),(1574,576524531696025650),(1575,12765664863547799822362),(1576,11437499272096421175334),(1577,977399330801049742),(1578,128107534688406),(1579,599232499111764944048062873743),(1580,127008760782983),(1581,8486511180284925698087),(1582,132505044328590),(1583,1121528813870399654),(1585,8302030247448095752349),(1586,9187491979584358441120),(1587,121510666264714),(1588,1049465171377447046),(1589,103367400792108542871592982),(1590,1035947225669755014),(1592,113259361722383),(1594,190221619183627),(1597,8043645160598039691296),(1598,1932092074401251350),(1599,1288072927291588630),(1600,13651108585133172252722),(1603,1008892084880891931),(1605,1657386792527921232),(1606,136904768463029),(1607,927847080649941007),(1608,56826413423925238221193362),(1609,8523413693231168536710),(1610,1080977166776803345),(1611,74962256293718160435380270),(1614,1657391190910009447),(1615,1121529913448865973),(1616,9187577554024525258919),(1617,576949579437753854169768378502),(1618,70375321452586),(1620,16174817326),(1621,1089950282781990928),(1624,56826413423925238221193367),(1625,1035927977571672118),(1626,1040445325121503367),(1627,1532018),(1628,869297544769216672),(1629,842269348727054478),(1630,7121285481799808606351),(1631,995390085313699978),(1632,121510666248348),(1634,123705796304985),(1635,972895731106365586),(1636,127558852501670),(1637,1085470326815875247),(1640,9187577558973266985127),(1641,75264561576132708304060583),(1642,202317723697256),(1644,132506655137993),(1645,576510785451843598),(1646,1085491220020134100),(1647,1558296054712623130),(1648,2744448),(1651,1630362445313171503),(1652,1121523315976298665),(1653,9187347846251320508576),(1654,1013423729169260689),(1655,9187564022332975841440),(1659,136354475982937),(1661,128108541386920),(1663,12765664862997775507482),(1664,856720401243530424248489656346),(1667,995409880751382726),(1669,1085491219280551951),(1671,23575750664013640577925126),(1672,981898531710288010),(1674,8855364996965891448886),(1675,837769596718465051),(1676,886434588447054839993682411584),(1677,8302025744398761451680),(1678,1013428127618662560),(1679,927841582420713487),(1680,15637840044),(1681,1612351895497400358),(1683,869298094256513184),(1685,4722830402015615115286),(1687,75264118786712700137881800),(1688,594273483849859435073114472474),(1689,101167351849095),(1690,229255758446652),(1692,199019188731946),(1693,569518312424582741825109966982),(1694,8523413676186657964167),(1696,9150666051479267508390),(1698,8855450582408893153424),(1699,3408064),(1702,6936818040514165268627),(1707,1630356947285434410),(1709,1121529363625943209),(1711,1080983769819512859),(1712,117661100073106),(1715,1090003059340124272),(1716,576490992228941846),(1717,18438258805648117498970122),(1718,7626800101776549144912080545464376),(1722,6899906541816393212058),(1726,846853145309220564801958363154),(1728,6899911046515666509959),(1731,7674777890850203615367),(1733,6899906541816393212043),(1734,6936818046012461760659),(1736,1040432681274720431),(1737,355820108650045472),(1738,4722776353871411855374),(1742,1121529363692978356),(1744,11437499272096421175318),(1745,576504185160417297),(1747,916148777569752264777151397938),(1751,1035951067315855456),(1753,2842816),(1754,29319735037954828017942534),(1755,238048227221518),(1756,1035947768780972122),(1757,1008926177123631179),(1758,14362787863),(1759,837769589873303595),(1760,134702590951592),(1762,1121520015696437393),(1763,9664061455),(1766,1094495120404390089),(1768,1396163716999208998),(1769,747734221765791883975047921670),(1771,1441214007528063008),(1776,93469830922286),(1778,11678343306),(1780,224306882388040),(1781,6863017558368784269427),(1783,106115557089437),(1784,10847144907794660253719),(1785,1117024664487215270),(1786,1842038771873669164),(1789,114363102445583),(1790,1040445877024596103),(1791,233653469462570),(1792,12987016787981838319633),(1795,1121530463808970936),(1797,123155772473377),(1798,1013428677307007121),(1799,1013428674152865937),(1801,1121529912375124149),(1802,213858702778378),(1803,1121528813467697312),(1804,13872496542763753201720),(1812,9187347838004714799261),(1813,911198831170329092485899100250),(1816,1121520016233332893),(1817,222654258888719),(1818,1085491220019675281),(1819,1085491220019650705),(1820,1013430876330533009),(1821,1918673077040220094479),(1824,75264561576132708304052391),(1826,936862535235256395),(1828,7261399777570449922909246547361830),(1833,101167352037399),(1839,932341341542989959),(1841,702640709861343247),(1844,1824007880018452495),(1849,136351656190009),(1851,981863890114289680),(1853,1080983767806246939),(1862,1121528813870317752),(1863,981902378725490711),(1866,12027736552154121953286),(1870,3579087224651779645480),(1877,131955220652110),(1882,13208386727914703872047),(1883,111829881506892948152139803),(1888,131953543463056),(1889,927843781712404495),(1896,10469777441),(1897,14020606479782770327612),(1898,1117012566838542363),(1900,837748699420811279),(1901,13824811023),(1911,56826155070416369027793036),(1919,8117414164280441520276),(1920,8117436682278578372756),(1929,8117553796212875042955),(1936,1040450275608486038),(1946,6936745975222539288715),(1951,202317723607057),(1958,8117553800061904306330),(1960,9150512881256066572303),(1961,1085491220087267537),(1966,1288079523153321998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c66e84370955 0xebc3b842af9346 0xb42038387938a 0x17743d382af0c2a) (w 0x13160fe87a9046a 0x164e5de88330015 0x101c43d84c50656 0x1e9c1578615005a)) (q (w 0x1ea40fe82350bba 0xe1c1958832846b 0x7f44a88b970016 0x1e9a1c3c407046a) (w 0xba43d483871442 0x1e5c11a80690f32 0x250a1c3c4cb00ea 0xe1c5c388cd029e))) (q (q (w 0xba43d4863103fa 0x1e5c11a80690f32 0x14cc505407580ea 0x12ac3d3841f0bba) (w 0x1d44d18527055e 0x1e8c0fe87a90c62 0x2a1425a83c680eb 0x1ba4507814f00f2)) (q (w 0x1e7c33f862f111e 0x95c21a8777083e 0x33741ee84150956 0x1d40fe8a550a52) (w 0x185401642358f36 0x7f411a8b871696 0x164c5a5423580ea 0x23f445a42af8656)))) (q (q (q (w 0x1bc049879302d2 0xe1c3918168870f 0xcbc5b283d70152 0x231c12b87a3070f) (w 0x21ec15789a317f6 0x1d411a840703fa 0x14de29b86a6898b 0x183c29b861704a1)) (q (w 0x131422d84671426 0x1d40fe82351346 0x5e435480d484a3 0x1e640348b7f0f2a) (w 0x374198829f10a2 0x119c50984850c1e 0x53c4d187a308b6 0x7f421888c704ae))) (q (q (w 0x9445a38559070e 0x95c1578bfb0f22 0x268c463840710f6 0x7f43d18075046a) (w 0x101c1a6896880eb 0x94647683b8846b 0x116c12884711601 0x2d72128c527090a)) (q (w 0x1e640b3877700f2 0x1ea4318814f10b2 0x1e7c1d087a71692 0xd245fd89d30f22) (w 0x1e6c293852d04a2 0x9460fe8075046a 0x336a157c22f1b21 0x1d411a879b00f2))))) (q (q (q (q (w 0x10543bb83dd03fa 0xd263d4863104a2 0xea21c3cce10a11 0x21b4294848504ae) (w 0x8d43cd83491692 0x9441ee81fd00ea 0x317c1478cc68693 0x1dda1d0c4891d1a)) (q (w 0x15340a78415152e 0x8d4206879b01ba 0xd243cf84350912 0x7f403a825113ce) (w 0xe4c1d087a90c62 0x274c20682350a72 0x1e7c21a84890822 0x7f412889e70692))) (q (q (w 0xe1c3cf434980ea 0xcc4318879b0c2a 0x2a9c21b87a9090a 0x9441ee89e70692) (w 0x1d60fe8075046a 0x274a11ac36f143d 0x18ec3cc42519b9a 0xe4e0ab88608693)) (q (w 0x1ddc207885d0691 0xba437386c10726 0xd263cb8799174e 0xd221d0c7310f2d) (w 0x20fc54143498c2e 0x1e9469a8d468753 0x1db21dcc4cb00ea 0x351c3a1840d8a66)))) (q (q (q (w 0x222c5c487a30f36 0x2fec3cf83490f4e 0xee417a879109d2 0x1e6403a87a503fa) (w 0xd2651787a485eb 0x149c1dcc3dd00ea 0xbd617a81fd0823 0x2492218c5cb0f3d)) (q (w 0x1e9c3cf84c589b2 0x1e442ca86170c32 0x1d43d282f513e2 0x249465b453783fa) (w 0x1e9429b84cb0b2a 0x1e6a29bc7a900ea 0x3ec0978da30752 0x14dc0fe879f1982))) (q (q (w 0x53c03a87a50c66 0x59c3bb81650f22 0x361c3cd43a985ea 0x3b4260865b0046) (w 0x315424280dd0196 0x223c1d489d306de 0x14dc0348b470cfe 0x1d43d2863303fa)) (q (w 0x59c3bb8523029e 0xb2011c61705ea 0xafc569425184a2 0x1af41288bd30782) (w 0x8c29689eb0e0a 0x14dc17a807503fa 0x1e43e7865a8047 0x7f401184108753)))))) (q (q (q (q (q (w 0x121447684308047 0x24ac3388331123e 0x1e443bb80f9150a 0x14a44f8814f02ce) (w 0x1e5c17a81fd04a2 0x9461ee879b0046 0x1e443bb80790bf5 0x14a44f8814f02ce)) (q (w 0x1e9c11c879b03fa 0xbd4034879504a2 0xf02208c0230f2e 0x3fc55443c1875a) (w 0x1e443cf863305de 0xf04209840f13a6 0x7f412887a70822 0x1e5c17a80690f2a))) (q (q (w 0x94603a87a50046 0x122c06e863316f5 0x1e407c892b0662 0x59c3c8877707d6) (w 0x9442968701029e 0x1d43d281fd0f36 0x946011879705ea 0x8e431982ef0e35)) (q (w 0x2692218c7a70823 0x18cc17786e70ec2 0x149c38084cb0f22 0xbd403a87a503fa) (w 0x10c2260c0230f2e 0x1a43ca87a5111a 0x27c43c880f9023e 0x1d412884c10d7a)))) (q (q (q (w 0x8c3cb82f503fa 0xa7c32b8da08863 0x1ccc04d87a70ce6 0x2a0c06e8435086e) (w 0x53c2188baf1e42 0x1af408f852913e2 0x1d40fe82510982 0x1e5c17a80690f2a)) (q (w 0x10443ca42518046 0x5943c880f900d2 0x8c3cb82f50a5a 0x1d43d281fd0772) (w 0x1e7c20f8a008823 0x1c1c06e89fb0912 0x10443d387e913a2 0x1ea403a87a50c72))) (q (q (w 0x53c29384cb04a2 0x14b40b2879101f2 0x1e5c17a81fd0772 0x133c33b40238046) (w 0xb9c4bb4075899a 0x18c00e425182fa 0x1e8200ec3ff0bda 0x7140c1406382b6)) (q (w 0x8e411b829a8307 0x18bc0c188ff0e6a 0x2fac520429b8cfe 0x180428a85130936) (w 0x1d5438985dd1312 0xee631a86e70ec2 0x1e5c11c818306d5 0x18d430a86190f4e))))) (q (q (q (q (w 0x1e6403487950f42 0x1e4a1ffc3b500c6 0x121c4a94411913a 0x107c375848f01ba) (w 0x25943f48bb916f6 0x10c631a808507ce 0x37451288fd0f45 0x27543d4448796f6)) (q (w 0x145c4a58543091e 0xf5c1ed83dd0662 0x614143829f0c6a 0x1bc0a089af0f46) (w 0x1c1c25e837d090e 0x1aac392841f0e26 0x1dbc4b286e70fd2 0x18d403487950cfe))) (q (q (w 0x4243d080630f32 0x38a2243c3ff0f3e 0x1e6a260c21b042a 0x4243d08431090e) (w 0x1e92218c3ff0f3e 0x18c3cc84310442 0x18c10787988863 0x134421840638f26)) (q (w 0xffc3cf87a100c6 0x1dec03c87cc80c7 0x121e26187a08863 0x130e27b8c310a31) (w 0x1dec3e481c509f1 0x3b62267c7930f56 0x398c4e8895901f2 0x279c71844f992b2)))) (q (q (q (w 0x18d43f144ef89de 0x109c3474515838a 0x148e0168b2a8a2f 0x12c41bbc377143d) (w 0x1186361851f08c2 0x27e44988bc7174d 0x11860fe8ba708c2 0x20247a88a7d1059)) (q (w 0x16cc0d786310fb2 0x1ecc1ee8407082a 0xbec191852b057e 0x7b45d3806902ee) (w 0x14dc5e389308a6f 0x2e9c0fe879d08c2 0x118610e8ba683fb 0x1ec51485170f4d))) (q (q (w 0x29ac1ee8f530c2e 0x14dc110852d0996 0x2e9c10b81790b0e 0x85c2308ceb118e) (w 0x12aa230c1fd174e 0x243c19185b3035e 0x116c10e8ba700d2 0x1e74296852913ce)) (q (w 0x7b45d388c708c2 0x8cc4bd41fd83fa 0x7f449844618476 0x85c67741fd931a) (w 0x145448e892d174e 0x95c3d041fd83fa 0x225431a893103fa 0x224c4218eb483fb))))))) (q (q (q (q (q (q (w 0x2e9c1348bc68a2b 0x14de31887d88a2f 0xc8c12bc2571129 0x145e5d386df0a2e) (w 0x24c22a1c0230f39 0x1a416245178a2e 0x15361988e44858b 0x16dc129821d17a9)) (q (w 0x9ac5d38069043e 0x14da129c9310a2e 0x2252135cba700d2 0x20b2129c6df04a6) (w 0x87448745178c62 0x101c1eb4537974e 0x1bc401837d0b27 0x1ee435a850b05aa))) (q (q (w 0xc8c1718305063a 0x8740bc82bf0fca 0x7f412b85b5042e 0x87c2db85390cb2) (w 0x7b45d380690dbe 0x16d43b58cb9063b 0x85c10e8179057e 0x16dc29c865904ae)) (q (w 0x7b403486df043e 0x1bc2c945cb974e 0xb5435a87cd06fa 0x1f243d580ff0a16) (w 0xc8c17182fb060a 0x2f1c2da82bf0ed6 0x7f412b85cb030a 0x87c2db85390cb2)))) (q (q (q (w 0x7b45d380690dbe 0xcc44ee87cc81ff 0x15143e8837d0706 0x1f5465985b50b22) (w 0xb5610f8ba700d2 0xc1615f8c8d0645 0x14542ac8179174e 0x14dc191450b843e)) (q (w 0xafc2da8819063a 0x1c9416a850b02f2 0x7c434986950e86 0x16dc29c865901fe) (w 0x8740f68069043e 0x2e9c36f8257042e 0x140cf40ff83fa 0xf2c17083311bca))) (q (q (w 0x1a466f838301ea 0x1a6448f86eb174e 0x161c03d81f30d26 0x14ac35784cb061a) (w 0x1a466c81af0b66 0x88412b832314d6 0x185c29c86df03fa 0x87448786191452)) (q (w 0x3fc12981ed174e 0xcc42038bee835f 0x1c946ab85450b0e 0x14cc34986950e86) (w 0x6bc28b81851126 0x185c30c87a71452 0x3fc13586df03fa 0x160450f852a835f))))) (q (q (q (q (w 0x148c3ce421f880e 0xf2c29983370f4e 0x94e25983831aae 0x14ac59583dd06f5) (w 0x274c1bb852c85ab 0x94c51482d51ea6 0x1bac10f858700f6 0x224c34986990e86)) (q (w 0x1b7c12b821d0a2e 0x884535826b03fa 0x337a10fc0ff174e 0x274c5fd8a29158a) (w 0xf7429542538996 0x14e459b426b8586 0x28a429585b30c2a 0x1a4c48f825304d6))) (q (q (w 0x7b4034807b03e6 0x29ac0fe8257043a 0x6bc53d8ba70442 0x1b7c10f8cd901fe) (w 0x274c06689ec80f7 0x101c538852b065e 0x87c66c807b0b0e 0x1ee36f825701fe)) (q (w 0x16141b7840317dd 0x3fe3358542819b 0x24c20d7c0e70a85 0x214363407b80f6) (w 0x129c5db879c83fb 0x109c381421f891e 0x95e03c88e484a7 0x1ec3c98211174d)))) (q (q (q (w 0x187c505407b9262 0x18bc39a858b141e 0x2d42135c07b0706 0xc0406b8131197e) (w 0x53c5118177021a 0xb561d387f68587 0x1cec2b283e50b61 0xce218ec07b0dce)) (q (w 0xed219cc07b010a 0x143c0a78ed10982 0x1e240ab87f486f7 0xc5603d831487cb) (w 0x206a201c07b0fd1 0x2a5a260c07b0666 0x305c3c9450b80f6 0x109c2ee8a0a8a2b))) (q (q (w 0x424168451780f6 0x135c2cf8a0c85a3 0x40c1e1452380f6 0x14de68c87f68787) (w 0x3c4a2a1cadb078d 0x35a22c2c39109d6 0x1ec4d9823903de 0x10ee21d87a68b0f)) (q (w 0x14e22c8c5b70be1 0x1ec18d45398b6e 0x9562db82548637 0x214a223c5b7088d) (w 0x1ec28c459f80f6 0x16c603d86028a33 0x17fa2e5c07b0c09 0x1ec30045df80f6)))))) (q (q (q (q (q (w 0x10de21b87a68bc3 0x1112220c5b70881 0x16dc22444458b6e 0x10fe21f87a68893) (w 0x18aa2d7c07b0b5d 0x1ec31345ed80f6 0x146e03d851a8be3 0x1e9a12cc5b704b1)) (q (w 0x1ec4ac424f849e 0x17fe03d884a8bf7 0x1ce2300c07b132d 0x16dc580460380f6) (w 0x185603d87648c0b 0x2be230bc07b0dcd 0x1ec33f462580f6 0x18a603d876e8c4f))) (q (q (w 0x18ba315c07b1361 0x1ec507462f80f6 0x18ce03d89d08c63 0x2d5222ac07b08a9) (w 0x16dc59646358b6e 0x18ee03d87728c73 0x21a2335c5b70dfd 0x16dc5b3467980f6)) (q (w 0x1a3e2db8c568cff 0x21ca349c5b7168d 0x16dc669469580f6 0x1aa603d8a0a8d4f) (w 0x13b235ac5b71955 0x16dc6b344ed80f6 0x1b0e2db8d5a8d7b 0x3652363c07b1419)))) (q (q (q (w 0x1ec4cf46df80f6 0x1bde03d89428dcf 0x5ba37fc5b71c81 0x1ec521416f80f6) (w 0x1c8e03d8a608e37 0x15aa398c07b11f9 0x1ec543456b80f6 0x1cf603d8a928e73)) (q (w 0x2aa23a4c07b1ad9 0x16dc561474f80f6 0x1d7e2db8be08eaf 0x2c3a3b2c5b71591) (w 0x16dc565476f80f6 0x1ece03d896e8ee7 0x2c923e7c07b1621 0x1ec55d47e98b6e))) (q (q (w 0x20ce03d8874904b 0x2d0a3acc5b70eb1 0x16dc34b483f80f6 0x210e2db8afa8d2f) (w 0x3102425c5b71321 0x1ec03348518b6e 0x5162db814480cf 0x1e9a429c07b12e9)) (q (w 0x1ec351402d805a 0x20ae03d882a8d47 0x259242cc07b12f9 0x1ec2ea486380f6) (w 0x4be2db812e8bab 0x21b2433c07b11a1 0x1ec2d148698b6e 0x21b603d8b0a8b47))))) (q (q (q (q (w 0x2d5a439c07b183d 0x1ec624487580f6 0x220e2db8c3c90f7 0x2672445ce130f4d) (w 0x1ec4d9488d8b6e 0x4603d8010912b 0xcca450c07b1a55 0x1ec5ae433380f6)) (q (w 0x233664f87a69157 0x276a468c07b1949 0x1ec2f348dd80f6 0x239603d8b7a8bcf) (w 0x3672473c07b177d 0x16dc04d48ed8b6e 0x23e62db8da68137 0x25a47ec5b71759))) (q (q (w 0x313204bc07b0b6e 0x16dc2e8490580f6 0x243e2db8c3a8ba3 0xa3248ec07b13d1) (w 0x1ec303428d8b6e 0x162603d85888c0f 0x151a495c07b125d 0x1ec56845478b6e)) (q (w 0x24be03d8bd8925b 0x932498c07b15f9 0x1ec231424d80f6 0x1f1e03d87c688c7) (w 0xda230ec07b0c39 0x1ec0dc436980f6 0x105e2db84168373 0x1432499c07b1281)))) (q (q (q (w 0x1ec090450d80f6 0x16dc03d809e8243 0x12be25787a6813f 0x34210cc07b0431) (w 0x16dc45d40d18b6e 0x1ec2dc47a780f6 0x22ee03d8a1c8b73 0x17e21c3c07b070d)) (q (w 0x16dc1e045f980f6 0x60e03d81828783 0x2f0214dc07b0535 0x1ec24345b78b6e) (w 0x130e03d84c2890f 0x111a03dc07b09f1 0x1c543f844479a8a 0x36ec57144f98fea))) (q (q (w 0x24fe30b87608e2b 0x250626c8ab70805 0x20924a1c5dd0bc1 0x14cc6ff49479ce6) (w 0x254e401894f8c5e 0x1cd446e8db90b19 0x125c40f49558c5e 0x220c5264959902e)) (q (w 0x25760fc8c5e92b7 0x4e24b1c1f90aa1 0x240474740d981b2 0x1a543f2496581ba) (w 0x25a62ad8d2292cf 0x22fe2d788bf19a9 0x25c24b7c2391965 0x3ad43e4497180de)))))))) (q (q (q (q (q (q (q (w 0x3ad43e549758fca 0x8e430049778fea 0x260e11c892e92fb 0x17c24c6c0830299) (w 0x1aee2ee86bb107a 0x2edc41ec6f90c51 0x265e01c8c269323 0x1d432281070292)) (q (w 0x39451b8a4f06ba 0x1c1c483899101c2 0x58c707499d8806 0x59468d89f0933f) (w 0x13c42008d1c934f 0x13c60b289a717f6 0x1c024d3cc630a51 0x256a310c1650c42))) (q (q (w 0x109c48247018c72 0x26ce03b87309363 0xc6c36488c90a35 0xa0a364c7fb104e) (w 0x23924dcc2851be2 0xa645db45878b0e 0x5f40fa4299884e 0x26f60a08e150c9a)) (q (w 0x1d4340842713c5 0x270e22c84409383 0x29a24e4c45b0881 0x8341038e8d1b82) (w 0x2756546882693a3 0x2882435c2a710d5 0xb543fd49d989b2 0x2bbc2d589cc85ab)))) (q (q (q (w 0x26d645489b48b57 0x26924edc4d9189d 0x16544a7493f927e 0x2796153864293c7) (w 0x2ab2425c0eb1095 0xa3c2e849e79702 0xf524f4c9d70c1e 0xf6a4fdc08b1112)) (q (w 0x17ea500c0cb1706 0x3743cc86b300de 0x14b2500ca0100d2 0x280e0a78aad023e) (w 0xf6a504c0770bf5 0x28243bb4a019402 0x28360118aac9417 0x282e06e80691416))) (q (q (w 0xe162e88385095d 0x47a257c0691b65 0x2bac09c816d08be 0x12fc25c89290996) (w 0x1e7c03484af083e 0x118a257c2e305c2 0x1d92231c069141a 0x8b40338d8b1346)) (q (w 0x79422d861102f2 0x32dc1708605121e 0x33ec02384af08c6 0xa4414783d90e8a) (w 0x14c028893d0402 0x11fc4a8800b0722 0x1a450587930196 0x21f406e8a0106fa))))) (q (q (q (q (w 0x280423f89510196 0x11fc4a88b0c80a7 0x19c41287f28523 0xe140f4845d13ae) (w 0x1024444840b080a 0x11fc4a8806907b2 0x14c045828f053e 0x156443742918522)) (q (w 0x20cc02e86111abe 0x1cec3a685c51b5e 0x8bc30b86290c66 0x107c06e8385052a) (w 0x10dc1ee847f00d2 0x156c04b438588ba 0x19c41388231042 0x25e0bd8a6d0c22))) (q (q (w 0xe1404b89e90ebd 0x14e422e847f12a2 0x102c20281e9086e 0x1a41ec84091112) (w 0xe44029808b0522 0x11fc4a8800b1402 0x102467b40538196 0x18a437c84771b8e)) (q (w 0x1e740ce87930bf6 0x3bc01580270632 0x14c065841f01ba 0x10245598c04812f) (w 0x7a442e86b3133e 0x1a405580970196 0x1bc1ed405380a6 0x31f420140978bf6)))) (q (q (q (w 0x14c2418d6081df 0x3ad43c440538196 0x22ec3fd419d8ef6 0x22a43ed42918fe6) (w 0x39dc28d4319936a 0x14c04e43858f0e 0x22241da8096880b 0x10d406e8b3507aa)) (q (w 0x1e3a04bc4050906 0x25a42ac86a9185a 0x1c944d9819d0a66 0x52a0cec1850c52) (w 0x1e2c411857f02b2 0x614478819c886f 0x28220cec6270d56 0x116e3c4882102b2))) (q (q (w 0x10dc22d819d0f29 0x1e4c6218403120e 0x25c00289fb1806 0x14c20f80dd0f8a) (w 0x14e421a848308fe 0x72a04bc4050876 0x25a0cec58b03ba 0x32c5bb4097898e)) (q (w 0x7c4b5405380a6 0x14c20284830016 0x1df200fc0970196 0x8c20240538536) (w 0x111448a401f803e 0x1f6a065c443012f 0x1ebc3f987f70902 0x101630b871283bb)))))) (q (q (q (q (q (w 0xfd44d687191c01 0x10ee08488e4886f 0x110e3c98c7111c9 0x27aa22dc76f0f41) (w 0xb8c2fc446382ca 0x25e223fc29f0646 0x2af42194481820e 0x2284077844d017e)) (q (w 0x18cc01a8083066e 0x150c1e444338bf6 0xadc6c082268907 0x11f463644af82ee) (w 0x5240948056898f 0x100c33389070146 0x16642cb86d90cc6 0x15e1b484530b5e))) (q (q (w 0x5c05b85ad001d 0x7d40a58149014a 0x1d1c47f888f0cd2 0x101427b851b00ae) (w 0x1a6433380a2801f 0x71c45e883b0066 0x2092007c06f001e 0x7c790401784fe)) (q (w 0x15e59f80339506 0x129c01940a39736 0xcc2508880814b 0x12bc11f4129869a) (w 0x1fc0838148847f 0x101629c8cb686d3 0x2092250c5470fdd 0x210418d44af82ae)))) (q (q (q (w 0x13a429744f78292 0x151e0f2822c8a87 0x26da035c37900d5 0x4243cf43799092) (w 0x174656084768b5b 0x1fcc3c383930fc5 0x82e10587928727 0x1f4a2fccbc50c65)) (q (w 0x21843cb46118e22 0xd34301879c8cc7 0x3a421e46678662 0x20c42b987e68cd3) (w 0xc5a34cc7f70fae 0x21b218bc6170d82 0x21fa38cc627010a 0x1d1e3ce874581ba))) (q (q (w 0x1d960a58e69028d 0xd4081801515d9 0x17ec31980ef092a 0x27ba3e2c4271322) (w 0x177a420c0e30312 0x14fe2b0853f06be 0x12fc01a89e10d9d 0x124c1bf86df0972)) (q (w 0xe1a1bfc4270932 0x1446288807506be 0x121404589c706e5 0x1fda1b9c3db07a6) (w 0x24043c94561841e 0x1d5e2a987569093 0xa2413281890ca1 0x75a0c4c0e714ee))))) (q (q (q (q (w 0x21be60b819907a2 0xf7420186eb0905 0x170e2e188e48907 0xfe243ec3311271) (w 0x3854376836900e2 0xfe626680750d9a 0x385a366c2f31165 0x16a446744ef89de)) (q (w 0xb0e00482c28ddb 0xc6a2eac2c90ba9 0x23f451248a9853e 0xb2c0f948b38066) (w 0x23fc0a488bd8a0e 0x238431389070d96 0x23861a2861a919f 0x23c603481570fb5))) (q (q (w 0x1a43ed81b90f25 0x16cc1eb48f191e2 0x1df2461c0931186 0x14e446187df11e2) (w 0x3c4a478c391122a 0x105c17b848f10d2 0x1fcc14884ed0b3e 0x1b2c20188c9034e)) (q (w 0xf743ce8aad0c4e 0x164c41b83d7135e 0x1f7c48a80690722 0x69c03781f2834f) (w 0x189c47f8793038a 0x245429c83911186 0x107c07741a791e2 0x69e30c81a6882f)))) (q (q (q (w 0x1a44ee89e70295 0x230e201890700de 0x230c1e7823506b1 0x2c5406e801f0992) (w 0x11bc49d86470126 0x24541c88009000a 0x52c06e868e846b 0x24c2018907156a)) (q (w 0x2454034800900de 0x1e821acc1a70fbe 0x1f8a461c48f0b3e 0xbda478c633190e) (w 0x23c403484ed0dee 0x2324461848901ba 0x1a418c84350806 0x263c21a8585114a))) (q (q (w 0x1a42c983d707ba 0x8d43ce89bb0fbe 0x18641ac8391034e 0x1a418c8375034f) (w 0x8d6034885d0156 0xbde1eb83dd145d 0xd661c880050c8d 0x222433f88330725)) (q (w 0xd6426384350cde 0x13ac00f88430332 0x300c41b83d70b0a 0x1a41c880050126) (w 0xdd611a81a7122a 0x1614194834306e5 0x7c3ac43438722 0xd0e48a80050686))))))) (q (q (q (q (q (q (w 0xd0c1ac8aab0d1d 0x153a1a1c9150012 0xd145a083d310ee 0xbdc03781f486b3) (w 0x161400f884302f6 0x1e9431388ff06b2 0x24541c88539028a 0x8d41ba83430f26)) (q (w 0x1f2a00fc619034e 0x69e37b87db0e9e 0x26bc002804f1139 0x13e00f80930722) (w 0x9ec14f8a210d91 0x20d423384690d26 0x132418c83090996 0x2ab421a81790b0a))) (q (q (w 0x263c10685b30422 0xf5c1ee88370fbe 0x2bc48a800904b2 0x7c027889d039e) (w 0x24c0028391135e 0x8d618c86f6841b 0x4bc10788c510ba 0x20dc27588351896)) (q (w 0x1cec1c883d707ba 0x7c05780930c2e 0x16bc5ed892284b3 0x167c22987a50f46) (w 0x1e8412d83b509da 0x1cec20188c90d06 0x26b434c42f78c2e 0x222433f82f71406)))) (q (q (q (w 0x9642648435098e 0x189c30b86cb0e76 0x20dc6018005041a 0x2bc48a83d707ba) (w 0xe44027801f135e 0x10d4264420d8126 0xf5c41b89d3023e 0x13c10683910126)) (q (w 0x217418c81a6809f 0x245408c811301ea 0x36f431941a7803e 0x69c1078a23041b) (w 0x13c00f80f50226 0x96610783b4834f 0x258462580cb0991 0xe4404983d70012))) (q (q (w 0x32e10781a7009e 0x274c2648dbd082d 0x300c19888370196 0x1e740498391034e) (w 0x32e108801f009e 0x1aac18d8dd10f95 0x39c48142f78d96 0x1e7437e847508f6)) (q (w 0xc243e182f68613 0x161420f845910d2 0x258c2a8806d02f6 0x1e7460183310b66) (w 0x263c48a8539003e 0x20dc027864707ae 0x32c2c98aad000a 0x24c1c881a70fbe))))) (q (q (q (q (w 0x79c02a406d840e 0x289c4ab41cf839e 0x81e04981cf00aa 0x77217bc8351e99) (w 0x4c442e83190dee 0xbdc0f1860f04e6 0x33b444480b10bde 0x37cc2bb8d21045a)) (q (w 0x81c02281f90aa2 0x191c1eb83dd039e 0x14e40278619000a 0x24c0d38391122a) (w 0x3ba022c06d0196 0x36f4077404f81ce 0x10d43ce83db0662 0x7c27284c9083e))) (q (q (w 0x47c1eb406d8722 0x1dea036c39100da 0x32e3eb87d3100e 0x4c606e84ed11e1) (w 0x1e3a029c0530f15 0x1e720d3c83b0d6a 0x73e20f8dbd01de 0x16fc482896f1121)) (q (w 0x1d3402a81bd034e 0x18a433f83b111fe 0x314c4c7832f0c4e 0x1143c989af086a) (w 0xe4441b83d70c32 0x73c20f801f122a 0x7c1c883db0662 0x1e1c03b86dc80ab)))) (q (q (q (w 0x100c27689070fa6 0x382c09883790f3a 0x13242c284cb075a 0x1143c9806d00aa) (w 0x20dc1eb83dd0c32 0xd2202ac01f0722 0x1f7c1c883d707ba 0x25c2c2405580aa)) (q (w 0x22c1da406d8012 0x117c605409780aa 0x132409989f10c42 0x22c1c884e9156a) (w 0x25c0a780550082 0x4c602a808b1446 0x1144e988e911c1 0x69e22c84448267))) (q (q (w 0x14aa0e7c4e91445 0x25c0e784c90696 0x22c1c8814f0262 0x23fc43d409780aa) (w 0xf3c0cf81318c4e 0x1143c9801f000a 0x14e430c805500de 0x11f40d341dd922a)) (q (w 0x24540ee861b0a4e 0x1141c880090992 0x1e4c30c8130834f 0x4cc00f806f008a) (w 0x4c2099c055034e 0x1430c85391886 0x1bc0228793003e 0x52a0d3c91500aa)))))) (q (q (q (q (q (w 0x4c43c941dd81ba 0x186402a806f008a 0x1b742674131803e 0x3620f1c403120e) (w 0x81e10b81791802 0x117c10382230271 0x114275858500da 0x69c02a80410116)) (q (w 0x22c037818f03c6 0x69c3ce8619012e 0x114098819f068a 0x245429c801f000a) (w 0xfd4007404180aa 0x1b743e9877b0fae 0x1bc3c98403120e 0x15402280410116))) (q (q (w 0x69c3ce8133012e 0x39c2fd400f803e 0x234c34a87888083 0x24542018907188e) (w 0xf6c2c98e0b0662 0x3d400f83910fbe 0x1e4c00780490226 0x27cc34a4055808a)) (q (w 0x25d40c286530aba 0x1b64c187e70fca 0x1e7407385870f2d 0x1143c980f50f2a) (w 0x3c08c8915003e 0x4c611d8288812f 0x1f94040818500da 0x189c355858711ca)))) (q (q (q (w 0x1b2099c6290e4a 0x11bc09980df01c6 0x24543148725012e 0xc41dd80550f2a) (w 0x3d40228793003e 0x3f202ac00f0232 0x288a036c00f0226 0xf5c089806d0812)) (q (w 0x1b61c8800f0092 0x1eac3e482ef0e79 0x18ca04bc7931b7e 0x11404b80fd81ce) (w 0x1b408c811301ea 0xe4402a89af0f3a 0x3e00f800f0092 0x2fa200fc3bf08f1))) (q (q (w 0x6746ab4045812a 0x21c431740558706 0xe7c560406d9a46 0x16ec142409586ba) (w 0x193204bc2a70b62 0x1bdc41282f3055a 0x44e30b86c117ea 0x4ce17681df0bd9)) (q (w 0x1e2a0c7c2130ac1 0x56c3ed419d82b2 0x77e2658872834f 0x21ca0f1c59511b9) (w 0x50409f8bb70a26 0x88e0bd8694840f 0xbbe19b8a590805 0x2e9217bc637186d))))) (q (q (q (q (w 0xda42fd883f0106 0x1412184c403120e 0xf2a197c1490106 0xf221a1c0830676) (w 0x1f6a1a4c8fb0ec6 0xcba1a5c7f10212 0xcbe319814907f2 0x541af864500e9)) (q (w 0x40c25a83c5078e 0x1344492435986d2 0xf8c1f3832e86e7 0x100c383890707be) (w 0x1d3c2bd8600865f 0x70c4de43758472 0x1d3c44a88ff05d6 0x1a43ca85870c4e))) (q (q (w 0x70c176874e8387 0x70e08480690f2a 0x143c1da80630f2d 0x1d9c1da4063996e) (w 0x168417c43798a1e 0xee451083730552 0x1e94091831109a2 0x1a43ca8ed10ba6)) (q (w 0x83c3c981c30a1e 0xde412d850f076a 0x1e7c1bd87a900c6 0x1e82031c50f07fe) (w 0x23ac2c041c38046 0x129c33a8b93043a 0x101c4638b2b094a 0xde6524862685f3)))) (q (q (q (w 0x2392031c0630385 0x7a21bdc5871d86 0x2082031c0630046 0x69c3f143919836) (w 0xe4e4b98200834f 0xbe05981b5005d 0x14a4016863917f5 0x25f2059c9c7134e)) (q (w 0x2ad20dac74f0626 0x2443c943ad8812 0xee62ee85de8763 0x34721dfc2130f25) (w 0x21b431340b38166 0xf1e5ee8cd4878b 0xfc45af861f1915 0x1d5415485df078e))) (q (q (w 0x125c30b87b30e76 0x18cc5988862878f 0x19dc34083408797 0x1bc49b82888683) (w 0xf4e31385fb0d56 0x1a521fcc1030c65 0x23421ffc013002a 0xa2201dc03b007a)) (q (w 0x8e4144441781ce 0x1fc40af8816886b 0x8e43cb415f8f6a 0x7360e68792888b) (w 0x206222fc8f30f25 0x2edc40f44338866 0x11a61738b1e88cf 0x7a0aec15d0f25))))))))) (q (q (q (q (q (q (q (q (w 0x19e420185fb0df6 0x1be404b8476803f 0x308204bc84d0cae 0x52223acc13133a) (w 0xe7c2e8447d8076 0x1bec1ae8015006a 0x239c31985fb149e 0x26443d388170806)) (q (w 0x293c04a8678894b 0x18cc2fd8035002a 0x11e420186fb08ee 0x100c45086fb1002) (w 0x200c00f8820812b 0x546874095812a 0xf841ae89c088ef 0x100c52786790df6))) (q (q (w 0x11e6265848686bb 0x19e225ac9911039 0xf417744c787ba 0x17a4211807f0292) (w 0x1be437489e107c6 0x293c33c80e5111e 0x228431386290c5e 0xa7c412403d866e)) (q (w 0x13964278816899f 0x1482275c65b0ef9 0x25c233450581f6 0x119e37c8be30df2) (w 0x3142289c1451665 0x14862ac85cb10be 0x11d221ac0e70869 0x2a7c1694475892e)))) (q (q (q (w 0x153e1ae87c50e72 0x158640c862d0f89 0x1f42211c8870845 0x77c29745778666) (w 0xf84077848f027a 0x109c20186fb029e 0xf86247899083bf 0x932297c12513b5)) (q (w 0x1f244a6854f132e 0x15ee20187070fa6 0x39c36d87c509c9 0x1e7420189070af6) (w 0x160621b877a8af7 0x30da2c2c6db1a01 0x156c1e345878726 0x20640fe87e4878f))) (q (q (w 0x15e62bc8bfa83fb 0xbde0cc82f70b0d 0x161e27683bd0979 0xbda2d0c3390f25) (w 0x18cc0a480dd00de 0x1e5a2d7c403120e 0x16ee2d785b18212 0x2ac2dd88610fc1)) (q (w 0x42429288248b77 0x13442c345cb8696 0x161e20189070292 0x1f8c41385730fa5) (w 0x247c2e585870fe6 0x16ec31386cb1a8e 0xea624783a88ae7 0x1f843f88d930fa1))))) (q (q (q (q (w 0x6ea2ddc5bb0ae6 0x17240ddc1a7084e 0x247c2dd80630f3a 0x21b41a545bb9a8e) (w 0x16ec3c980850672 0x6ec3ce45cb8c4e 0x351c48f85cb00c6 0x1fc445e83388377)) (q (w 0x2140dd85c90fc2 0x1b2c47f85bb0f26 0x236431841bb8c4e 0x20bc3f585e709fe) (w 0x42408185a309a2 0x15cc3c9833909ca 0x6ee0dd84031192 0x1e4a109c2131569))) (q (q (w 0x69c084821308e6 0x1e7c0dd80630f3a 0x84e0d787948377 0x1e4c06e806f05ee) (w 0x6ec41f824d0672 0x20fa27fc7970212 0x37442945738426 0x14b45b88bfa8b77)) (q (w 0x2ad442e84150a56 0x1e7c0dd84ff029e 0xb4414f82ae8377 0xdc433888db011e) (w 0x23e08482e90b76 0xabe3ca823901fd 0x1e8227fc06f0e89 0x9322ddc3dd0cf2)))) (q (q (q (w 0x1fea27fc83f09fe 0x341c54c45cb90c2 0x23e04780aa8ba3 0x25fa2f4c7c309ed) (w 0x155c1ec817b00de 0x123c0bd85208bdb 0x14860198c3f16f2 0x7a230dc3311af9)) (q (w 0x102c031814f159a 0xe840dd879b156a 0x1f9c1f381208377 0x4863ee87eb0fc6) (w 0x1e6c084808f0b41 0xce42d78792811f 0x484047879e8b43 0xf9c3a941218376))) (q (q (w 0x18b63ee87e30fce 0x42420187070b0d 0x161e0dd862d0f36 0x161c3e98a31104d) (w 0x144a090c79f0242 0xc243c985c10a62 0x1684081827d0ad6 0x144c58189008613)) (q (w 0x3740a183c50f26 0x16842ee8bf50612 0x189c6a386cb0e96 0x23c0dd87dd0fd6) (w 0x23c2b98796811f 0x1cda047c79f0242 0x37aa090c48f0066 0x1e4c14f819900b6)))))) (q (q (q (q (q (w 0xc263be81b9095e 0xaac17381c5163d 0x23fc3c98dd70e2e 0x14ec31385af0d96) (w 0x1e942e5810904fa 0x15ce3cf81bb0f2e 0x149629286430fc5 0xeec29d857b09fe)) (q (w 0x1f42047c573011e 0x23c40f881713ca 0x1f0c07f408f8ae6 0x1fac3ec81090472) (w 0x13fe51887c881ff 0x161e2b9808f01fe 0x42415786b701fd 0x1e7c04785730b0e))) (q (q (w 0x144c2988516811f 0x54249834081ff 0x3bc4c8814d06be 0xe6c313888f18fe) (w 0x109c2018707097e 0x50445142af90e6 0x1ea407f8793055e 0x4240dd862711fe)) (q (w 0x23c031879d0f2e 0x6d207fc79f0a76 0x1e7407387970212 0xa9c4be41b580c6) (w 0x39c0da87e1103e 0x18c3ce80ff0f2a 0x75a047c799011e 0x20fa07fc2f71556)))) (q (q (q (w 0x251a0dac24d0976 0x1bcc03042af8ae6 0x39c3298b3919be 0x1c1c041807f01be) (w 0x1f2c201824d107e 0x1fc404787ed0156 0x18615787db0696 0x1f2a17bc2af0155)) (q (w 0x1f6c03082f7036a 0x28ea030c2af0fe2 0x1db4591873d0aaa 0x1b2c084878105d2) (w 0x6d66a387430c4e 0xa7207fc19901fd 0x53400580dd049e 0x3fc0378089011a))) (q (q (w 0x18c29d8199036a 0x1e943d48627111e 0x18404787970212 0x11cc3cd40898376) (w 0x1e5c08480890f26 0x1e7c03080630f3a 0x189c36586be8113 0x1e5c3d28457054e)) (q (w 0x2260dd80890f2a 0xfda046c09101fd 0x281c2cb84990926 0x42b388b70f66) (w 0x1c8c18982e705ca 0x1e4c0e2892f1266 0x139430b873b011a 0x69c2708aad1046))))) (q (q (q (q (w 0x18c3ce81bb0a76 0x1840ab815b011e 0x6044827d0776 0xd1401780470729) (w 0x1bc457801d07ae 0x37f431388ff1146 0x2ad404684090f26 0x18c0a780010f2e)) (q (w 0x6044806110ba 0x7b4687803103ad 0x1f4128408d80de 0x4c0468793062a) (w 0x1aac11b8dd102f6 0x239431386010d96 0x56c0d384e51216 0x1e743ca80e702ae))) (q (q (w 0x1734017408d80c6 0x37f41ec801d068a 0x2ad42048ced0122 0x4046885d029e) (w 0x7603080890776 0x5f41738e3b1145 0x374418a82370462 0x1e5c22b82a70c02)) (q (w 0x23fc355801d0f26 0x1e5407386270d96 0x43d280630f3a 0x63cc81bb00c2) (w 0x761ef84dd0a35 0x19e444786eb0751 0x25a030c6270806 0x38d455a408981ce)))) (q (q (q (w 0x179c3f1408d829e 0xfa4030408f8fd6 0x242c073897c80c3 0x7a433140978f2a) (w 0x1b6424d87c681ff 0x26e20a6c01d09f6 0x37d42f08c510352 0x24740c1814d0d16)) (q (w 0x2ac3e582390bba 0x1d543b086290cae 0x1fec3f686170e26 0x3fc3f9853b0fb6) (w 0x21843f540ff83d2 0x374c344818c829b 0x2b720c6c0811c66 0x136c2ef82ad06ca))) (q (q (w 0x19e41cf85dd1312 0x14ec3f18121149e 0x48630b87550b52 0x2ea400786690015) (w 0x233c0c686f68333 0x3d40f084c8831b 0x305c2d7886f0662 0x69e20186fb001e)) (q (w 0x1b5c15682ab0319 0x1e4c2f68331167a 0x179c1ee84cb034e 0x1b2c29d84971176) (w 0x185c389862711fe 0x48413e84030df6 0x3fc0cc879d029a 0x18920c6c0010a72))))))) (q (q (q (q (q (q (w 0x1cac07c84e3064a 0x19f400886d30eba 0x17c415683a302e2 0x1b5c5fa8a21123a) (w 0x2c05a82e90bba 0x4840cc879d031a 0x14e4259853b1752 0x1b2c2d48001001e)) (q (w 0x185c3b087550c4e 0x1482008c0ff029a 0x1e52090c795054e 0x4843ce84970112) (w 0x1e7404b86290a72 0x53400884ff0242 0x11a2008c0ff0a72 0x98c3c987eb1316))) (q (q (w 0x23c1f88e9c8113 0x1c4c3ce87e309fa 0x2a9404482ad0c2e 0x14ec31388ff04fa) (w 0x3fc3af87a5104a 0x218429c80110a26 0x4443085248023 0x1f0c290401183d2)) (q (w 0xf743338dfa8113 0x1e7414884970dba 0x14e4313888f0112 0x1fcc3fd87db01fe) (w 0x4405580110f96 0x2454000401183d2 0x38c0a540118022 0x23e16682888113)))) (q (q (q (w 0x400884e90469 0x123c2d98526812f 0x156430b87550772 0x336404b82f514ca) (w 0x25e00885390f52 0x31c207fcec30789 0x241c0a587cf081e 0x15ac3cd41218806)) (q (w 0x1e4c43080fe831b 0x2ac29c80970a26 0x23204bc001122a 0x3b0c0fa40ff88e2) (w 0x69c0e28722834f 0x35020d3c62711fe 0x1e4c0d3817b028a 0x407f85390a26))) (q (q (w 0x448a80970022 0x2a6c2ac83b8812f 0x185c0a68755091e 0x274c4d18407155e) (w 0x25c29c8cd90332 0x51605580010022 0x2aca0a6c8610611 0x2a9418c814d0812)) (q (w 0x25c00087a50022 0x1ea204bc0ab028a 0x516247829f1312 0x13a429583dd1359) (w 0x53c07f87a50192 0x4404b86170e76 0x25e00089150002 0x1a920a6cc470eed))))) (q (q (q (q (w 0x1e543cb87c3035e 0x115a0d3c0970022 0x24520d4c553054e 0x69e3cc8001034e) (w 0x39c0d4897d0f2d 0x25c3ca80630f3a 0x400881a701fe 0x4c16588e48353)) (q (w 0x1a141cd818b0b1e 0x1c3c21a864d09c6 0x37d432b82a9089e 0x180444f89050e6a) (w 0x165417582ed0c52 0x48c2ee829b147e 0x21743fb82d50472 0x3fc0d487db0ff6))) (q (q (w 0x143c00084b30a76 0x18c3ce80e70022 0x4604b81a70f2a 0x25e0a78c0d1569) (w 0x600080111229 0x254a008c50d102d 0x16e468740ff92aa 0x25ac1ed803106fa)) (q (w 0x48e03783bb03da 0x69e0e0859d0b19 0x1e5a0d4c3590831 0x263c1ec41b58b5a) (w 0x78636d87948377 0x164a118c067104d 0x8d62038c5d0b4e 0x1344388848f0795)))) (q (q (q (w 0x1f43228112849f 0x31ac072837e8227 0x241c31d83370786 0x100c38386fb0dd6) (w 0xa460f483a084a3 0xabe4168c6b103d 0x31ac3f082e90d75 0xabc24c849310ae)) (q (w 0x1e7409e81ad060e 0x185c3b0815b02a6 0x4f603184030df6 0x77c22981410905) (w 0x21cc63583c30c76 0x20b440f8809066e 0x1c1c37d89070f3a 0x1e8a157c0630806))) (q (q (w 0x124c11442cd8002 0xb34128879e8453 0x4f415780630f3a 0x1e6c00083a10522) (w 0x21cc2658096827b 0x6d43cf80630f3a 0x4f614883a1027a 0x1fc45084991181)) (q (w 0x12fc17781410106 0xe0c4f080630f3a 0x18c3ce833719be 0x215430f8c9c8283) (w 0xb9e155831485cb 0xcdc17784b708f5 0x1c1c375814085d7 0x2df43cd41418806)))))) (q (q (q (q (q (w 0x132c25e837d0282 0x2ad420a8e370a5a 0x100c383885d029e 0x5043cd42ed80c6) (w 0xe8416687a90b62 0x1264301869c8283 0x2ca409982e7066a 0x1e5c1748b2305a2)) (q (w 0x1d8436088630852 0x4ce313865d0c2e 0xb9424c83f71245 0x1e7409984d709aa) (w 0x1d5439d815b02ae 0x156c1dd80630c2e 0x16c417681410f4a 0xb34148813d0f52))) (q (q (w 0xb92099c0010742 0x3cc594870b08a6 0x185c3aa873b063a 0x4cc3cf40f38ab6) (w 0xc74114873e8267 0x1d5439d87e70e92 0x4f6031879d0c2e 0x56c09e80f30f49)) (q (w 0x2174274808d0966 0x4cc1d0829102a6 0xb343d485dd0002 0x12642498ae481e7) (w 0x386439f87750556 0x20143ee8b230ab6 0x1e742ee82cd01e6 0x18c30b87550d82)))) (q (q (q (w 0xa4442e84e9011a 0x24543d481330742 0xb944d240f38266 0x123c3cb87a505d2) (w 0x1ea455a84090a86 0x13a404680f30f46 0x1d543b0829110ba 0x40a786170e76)) (q (w 0x14da000c1330742 0x43cc408d8456 0x3ce698881a8003 0xc6a099c453093d) (w 0x20c044413d854a 0x50615b88e28113 0x1cca114c4a91399 0x2ca148c9f1035e))) (q (q (w 0x6bc399816508c6 0x2ce2018907071a 0x267a155c20f0ba9 0xaac3f0877d07c2) (w 0x1ccc0d687930cb6 0x1e7407386db165e 0x1e5420189070166 0xe3414840b380d2)) (q (w 0x2cc0168403120e 0x83c2ea877c805b 0x6b4597865b0f26 0x39c2018633120e) (w 0x1a43ca802d0f3a 0x2ce0d28b18805b 0x3684144807f0202 0x6bc09085fb0c66))))) (q (q (q (q (w 0x18a432b82390a76 0x1e6c20189070112 0xaae107877c8523 0x4842fd879300f2) (w 0x48614881af0fba 0x1924343818d0315 0x40421a8013034a 0x17ec3198657006a)) (q (w 0x39c11c86010c52 0x14ec090879d0f2e 0x14a420989d28243 0x1a409087948317) (w 0x62e0b3818a8243 0xb601681211229 0x4862cf882f0ec5 0x6361b8820f0f09))) (q (q (w 0x175459780a10f26 0xaea148c403120e 0x100c3838489083e 0x1c443d042bb81ba) (w 0x17ca166c48f0f3e 0x107c3ff880109a2 0x37416684890576 0x1e5c20187070522)) (q (w 0x168c6da42bb805a 0x1f8400f808907f2 0x6b401a8713120e 0x185c201829109ca) (w 0x1e7407385fb0c66 0x7e45a802d0576 0x7a148c0851145 0x83c3bb401f922a)))) (q (q (q (w 0xaec14887928577 0x1e74030862711fe 0xb407387a10f2e 0x4040598288805b) (w 0xaac059c2391b42 0x15ac32d807f0f26 0x22401685fb0c66 0x195c20189070a76)) (q (w 0x339a016c79b0c52 0x7a03fc7e30e4e 0x4e200fc8b5005a 0x9343cf402d8756) (w 0xa4606e887f00de 0x41c26683f30d9d 0x24414887e10efa 0x293c1cf80e301be))) (q (q (w 0xad427884e50cf2 0x1bc20189070292 0xcc24780dd10fe 0xa4600f80e70f3a) (w 0xa444cd853117fd 0x241c3a681491daa 0x107c03484030c52 0x1bc0198a2508b2)) (q (w 0x374073879d10fe 0x842db4291803e 0xa44007843d0016 0x39c3ce834d10fe) (w 0x1392010c01f01ba 0x4a424783d9098e 0x1e5a148c033069a 0x1bec2eb80150166)))))))) (q (q (q (q (q (q (w 0xd431486570806 0x139424b84a48577 0x22ba166c79d0c66 0xaec57f85d70662) (w 0x3b54148879d059a 0x18cc48386fb00de 0x7c29d84030bf6 0x16ec1ec42bb8042)) (q (w 0xd342fd806f0252 0x19e2166c033091e 0x7a168c5fb12e2 0x11141e942cd859a) (w 0x199c16842e5801e 0xaec172801e85a3 0x62c6e342e78042 0x101c02942e9891e))) (q (q (w 0xbb633383d9115e 0x1bc03b87a105d2 0x8415d801f0bf6 0xaca15dc2e70f26) (w 0x2b1c71982630d62 0x368408081c50dce 0x1e7439b84970472 0x195c47f82d10a1e)) (q (w 0x18a431385fb0c66 0x84166801f0622 0x8615d82e70f26 0x21fc03787210f3d) (w 0xaee06e80e70f3a 0x2fcc40d888705a5 0x10d414f80131d1a 0x13943f0848f1b42)))) (q (q (q (w 0x1e74310857b094a 0x18cc399806f0522 0x14ec03482bb0bf6 0x241c30b801f0776) (w 0x8431486570806 0x1e8426386908523 0xcc24784a7167e 0x8400f80e70f3a)) (q (w 0x128c1a842bb8522 0xb9414842cd8066 0xaca148c01f0576 0x69413186450d5a) (w 0x368408084350dce 0x1e4c04087970472 0x2d04166879d0522 0x18cc03780350a72))) (q (q (w 0x18a432b82bb0bf6 0x7c18880210bea 0x69648a8021916a 0x39c0d2883f0f3d) (w 0xa463cb88b50f3a 0x11462c88130f25 0x10fc1be804d0016 0xf7443f8a2511d6)) (q (w 0xb4433c874301ba 0x123c45a80210c56 0x70c00f82910066 0x123c38840218522) (w 0x1f8400f82910066 0xad2022c021034a 0x1f8c09484f100de 0x842018907008a))))) (q (q (q (q (w 0x7e00f81a50522 0x860e28ab111a1 0x52a022c1b50c65 0x264c3c8404d9b7a) (w 0x101c0b28acc834b 0xdd409f88a2836b 0x189c47f80e7029e 0xa463ca80630f3a)) (q (w 0xace3cb8069003e 0x155c4d0848f0ccd 0xace1598792856b 0xaee4d089d318c9) (w 0xacc172c259003d 0x10d40bd82b48567 0x1e540a786290cae 0xad6031879d00d2))) (q (q (w 0x1d842ca847f1311 0x268424786170e76 0xad40a787eb0fce 0xad600f82b30a72) (w 0x53c15a8b410575 0xad600f82b30a72 0x39c0a785ad06e9 0x1e54031879d056a)) (q (w 0x1e4215dc069003e 0x264424789a70a5e 0x1c1c15d87eb0fc2 0x53c30b84030ec2) (w 0x1e74034879501ce 0xacc15a801f00c6 0x2460488a168577 0x542173c6211251)))) (q (q (q (w 0xdd20a8c7850c42 0xacc3cb82bb05ce 0x1e54073814f056a 0x7c031879d00d2) (w 0x189c09f8db68567 0x1e54073837b056b 0x7c031879d00d2 0x1e4a15dc7970566)) (q (w 0x1ec2173c2bb05ca 0x14b41ee83c91802 0x6c10488e7091e 0xa7c21a80b30646) (w 0x195c09f80f9020a 0x18a41ba86010dd6 0x1e74073814f0806 0x1e5411c879300c6))) (q (q (w 0x27d420d401b80d2 0xaec00d42e98a56 0xacc29d801f05ce 0x1a4148401b8f2e) (w 0x6c00f82919952 0xace48a801b8f2e 0xb4a15dc29b1abd 0x1fc6738667073a)) (q (w 0x1c7c1be853507b6 0x8dc71986530042 0x18ac3a1853b125e 0x239403e808100de) (w 0xaec3ca407f81ce 0x1e5403f82e780d2 0x1e4c15980630f3a 0xb9400f80690036)))))) (q (q (q (q (q (w 0xbbe14d85c280ff 0xbba17acc7f0f35 0x18c3ce80e70576 0xacc17382f485df) (w 0x1e540738403120e 0x7c031879d00d2 0x1fe172879300fe 0xdf4378861b07b5)) (q (w 0x1f411b80210006 0x2394497806f0102 0xb9e20186fb01ce 0x102c33382d30f0d) (w 0xdf41c083d707b6 0x1dc11b80210ca6 0xb9c037808100fa 0x39c29d88e5125e))) (q (q (w 0x18c3ce82b30b5a 0x1fc00d80690f2a 0xbd203fc01f0f26 0x100c483807f056a) (w 0x1e74034879501ce 0xb943c9801f00c6 0x1d443d2407f8f2e 0x24e44e58bb30a62)) (q (w 0x53c4d0848f0cce 0x1e5431587430f26 0x123c70642e580d2 0x1bc03b82ed00a6) (w 0x39c0a782bb11ca 0x1e4c031879d0f2a 0x1fc034801f05ca 0xaee49482f480a7)))) (q (q (q (w 0x1e4c02982b305dd 0x14e034801f0f2a 0x75c10082731e69 0x3744037817b02f2) (w 0xc8c084829f11ca 0x80c1048ae10f3e 0x6c48a80e7029e 0x18c3ce86290cae)) (q (w 0x9ce034801f0f2a 0x9cc159c20f1445 0x24d2029c01f00a6 0x29c42b8848f0cce) (w 0x1e540a78407118e 0x10ec3cf427380d2 0x1e7407386af1a16 0x33640a784ef00c6))) (q (q (w 0x100c48389150576 0x1e54073879304e6 0x6c00f80630f3a 0x84403f806900a6) (w 0x60a00dc79700a6 0xa6c414401f8472 0x1e5431388ff147a 0x93c40d405380d2)) (q (w 0x6c029879280ff 0xf6c603889c8307 0xa6e00d87a284e7 0x17142e08451085d) (w 0x1bcc14d85330577 0x1d3407380e317e6 0x8e408081090c52 0x16640e0894e8537))))) (q (q (q (q (w 0x2cc29985c104ca 0x368414480130ca2 0x195c0f6829b0bf6 0x40408286290e9a) (w 0x210400140138472 0x176c228842f0de2 0x69c2e285c10312 0x4c41487730a66)) (q (w 0x1d3439286570472 0x6c31587430c52 0x245408081050212 0x163a009c8b50306) (w 0x13b420c82cb0716 0x1c4c3718de91da6 0x18ac3a186170ec2 0x1cc0c640b38b2a))) (q (q (w 0x2cc5f980e30bf6 0x215c6af859501e2 0x1e8408481050026 0x241c30b873b0306) (w 0x4e00d88b50806 0xc37889190575 0x245411c88950392 0xe314874d0966)) (q (w 0x21a059c24f1031 0x19946f48419100e 0x163a043c64b0ca6 0x3c40438039006e) (w 0x185c39d87130b2a 0x241c0a4862b0e86 0x37c3d081ed0806 0x2cc03f863301c6)))) (w 0x1e7406f80e30006 0x1e8400986db0c66 0x22d420189070306 0x38036))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644571322),(1,8855446067812470579232),(7,14698537099),(8,8265123242996786757658),(11,292764214966353943),(13,15503728826),(14,1585320400450592800),(15,63225878470703),(16,282281159295850736847715123206),(17,1843415),(19,963884132261617799),(21,136903090692231),(22,66498484158208914511577236),(23,62871522038245865408266374),(25,127008090284239),(29,6576889867),(30,34760417780097321146114080),(32,47832447057934),(33,544755279439118145865691332752),(34,119859249938454),(37,936862535705043083),(38,1288147153386209294),(39,47834259308599),(41,1080990367358607407),(42,7342474940275581871033313390575622),(43,1121523315238363340),(45,131954281717904),(46,1121499123834839191),(48,968327251500466193),(49,1761313),(51,1117019163707097185),(52,1581239),(53,4401797928711388312316342732701834),(54,63228898762790),(58,1747449987975569480),(61,6862891436129814577174),(68,1288072927828508679),(70,886437612163876186141275766848),(71,93693927983656080322551830),(72,8301967184406781362321),(74,69521499696976107013406742),(75,1013430876330524705),(76,113259563843727),(77,9187460449436949430387),(78,14362787991),(79,8486484122404553154610),(81,1121528813870309583),(82,1121523315909517519),(83,105561236906039),(85,1499200),(86,7711585785862536986769),(87,8486434621845811880075),(89,69521278376587316397604890),(97,25994783138088232987738118),(100,12282200097),(101,871582331471045670604538036256),(102,74962293196215708481609896),(104,950359589014364275),(106,16174653486),(108,66498779238556251163148428),(119,47834259308566),(120,13577312604388663763017),(121,594277112914858667535438708762),(126,47832447057946),(127,8486484171882576576554),(133,27202970889757340920266758),(135,544751652661609759083127242892),(137,36572404331758890657112070),(142,1085487363003891728),(143,123709286916303),(144,106394327545140722933628960),(145,4422077860620613141049410859425798),(146,14020070494798304485403),(147,11208351790),(148,1040455223410811022),(149,1035928528602734689),(150,13355960679953819361322),(151,75264487744115471537471603),(152,11437499269896189689875),(153,4427637461389677264968),(154,101716369670293),(155,8597025012095827361942),(157,132503232118830),(158,1441187618577784864),(160,1121514516997644435),(162,136354005983347),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,1288108661419540506),(168,616562149685185467163607777313),(170,1666398390298927154),(174,9150666051479267237934),(175,8265123235304231878744),(183,111234457600773039487164461),(184,222104838832168),(191,31131758528153741401669642),(193,1080970025924673595),(197,1013430327178698897),(199,96216999133248),(201,121509928083591),(202,127008761045161),(204,8523413695980551921847),(206,1080943082923106337),(207,8523413684433464967302),(210,1288115259294613526),(212,479173073694554327207190252340262643957787),(214,981897980947316763),(215,15099944983),(218,614091105568197133307443945629),(220,35737282281489),(221,1085484072321990798),(225,1761376),(229,17531121683048928624328710),(230,102815948431406),(231,1013431426891251745),(233,120408201593003),(234,8486466158037782855851),(235,837765749099577482),(238,157240296472590),(239,68009751716821545016410145),(240,1288129554824822810),(241,62128514523178),(244,15033958433),(245,544755278406032920444406988938),(253,11476787246),(254,708171223749483500168295079958),(258,11611021358),(259,103367400765086945106993167),(261,11342585902),(262,117659958247450),(265,15100985367),(268,36574175493933736453931048),(271,103372345069028722682322966),(273,91816939282502),(274,131954281717934),(275,1121499123901980838),(276,1121528812796452979),(277,1035933475129811008),(280,9150621011631817146488),(282,9150670554529072275598),(287,1121499123834781831),(288,34456525915544701768908806),(290,968387731620216967),(291,66528171851864),(294,50031738748942),(295,968327252305772570),(296,4464630036425815547983),(297,34759975013195857113907229),(298,819754100241612915),(299,12322934004626561294353),(300,123158255755297),(309,517967839324946511),(313,69520872489714885332385934),(314,9187523502581048852648),(326,72544035327736531389259826),(328,1085473620786372641),(329,1121520016166486049),(332,34760011924706101771321366),(341,869296994408415248),(343,5030607102133806601611902011580442),(344,36270172939919374458191912),(345,106114617409569),(346,32438747406363),(348,8892371099301170503862),(349,916177787546131378791088799762),(353,842272645986779169),(354,1116998823077904544),(358,9187518998432672448654),(360,69823103471688896651460630),(361,1837521980254511180),(362,9150666030031340830780),(372,72543851202616101191286928),(373,846782120068754462747490697230),(375,594277112915047789579911684129),(380,8892344071655555342496),(386,1121523863517569184),(389,569519219266552935536223912070),(390,69823804979453883109982376),(395,74962256118053577792389152),(397,175926222979104),(403,25995004526041467670028294),(407,284755528844435374403641147418),(409,63228026216527),(412,43433863675930),(417,1504258905692782599),(419,916150590515426508145647042576),(420,827016489835519112375316299790),(425,1040455773166362759),(430,284757040223115862520848039968),(436,1288079526508888075),(437,12953198638),(438,8302030243050049241230),(441,544998784078979163),(442,58336574272455841167917078),(443,1085489020795486409),(444,30239925518358),(450,106393737249296278226206736),(451,50033148420166),(456,1035951072483262497),(457,833264898855452814),(460,199018181959757),(467,66528171925564),(470,1013424829016571937),(471,130307229155533),(472,113809185431598),(474,15033565217),(476,1693419988063158360),(479,16174424110),(480,75264487703576477149823091),(481,104584702257691367991533587),(482,35737282281486),(483,4464621029226963460151),(485,7969961764346053001242),(486,616566985831266862540575596744),(489,56221507594033043469500438),(496,977344347165614102),(498,1035933477075992609),(508,50029926727699),(511,63228830932999),(513,428),(514,1859771),(518,13355960685452182904911),(519,123709487816849),(520,8486322022506594091054),(523,1396163716932059174),(524,12987016787981905813536),(526,1121520016703488160),(528,225331384349031170059056332806),(529,68457574539831355936373721602124234758),(536,927841588460568591),(537,569518308734706944349917413398),(539,508960090313981969),(544,981902380739747955),(545,927837190413828118),(547,594279228978066643760893263987),(548,981902380672106611),(549,8855446081557708406826),(554,940870701837821535947617566792),(557,12987516754068648362016),(559,1121523314097201198),(560,34758646685478119228637190),(563,69955653855569445169670854628402978838),(570,36574249231378683204739104),(571,23576673127319215200657418),(572,123160134090784),(573,1540278906820018198),(574,1288083371645321227),(576,27504981055796855166877702),(579,123151477047328),(582,14020606473185700462652),(591,4427619445341766123592),(592,65894353303307921782210586),(594,554663031952743786334015193110),(597,8486475169637500330190),(599,4362534929),(602,846820508149536170096974290966),(604,1558296054712647754),(606,1558296054712582170),(607,1558295504352788506),(608,8855419003328787046479),(609,871575679870109442291643645984),(610,544998784078929949),(615,12415672352),(623,53331682918429),(629,86445058939803186887917590),(630,53332488618016),(631,1121528813467205789),(632,1013428127551463581),(633,123160135155913),(634,123160135155868),(635,292764764252356622),(636,896338109720951423425948680234),(637,12987052816778052313120),(640,1008919579114192929),(641,856757874586225719177231654945),(642,3394610782210772672534),(643,175926223011872),(644,1504252308690165830),(645,43432856961041),(646,8265069139327850340378),(648,14315110301495865319503),(650,1040455772025577518),(651,544998783407841367),(652,1585320401323098144),(653,1585320401323032608),(654,1711431636585504828),(657,63779258458189),(668,1859699),(670,12953395246),(671,113652235457531251960594505),(675,1080969476370137232),(676,1085495067505451150),(678,936862531476611143),(679,2332729673507765141262236626665482),(681,9150666030035837517881),(688,4665494005707380626330798604795936),(689,13208413748962376736809),(694,891425031574052344718489354278),(698,1121502422705201312),(699,8043600134497303650358),(700,9187564044325758935197),(702,1080987069696835665),(703,1080943082922696719),(704,55011437963718946114158624),(706,7018421890460007251477009539530778),(708,65894057930196371574030368),(712,134704402956403),(713,1085491219147604110),(721,12986944727088460570656),(722,132504104435745),(723,9150670554527931392200),(725,75264524642109967228846195),(726,14630215707),(730,1121528813467689120),(732,50032745381907),(739,12618036865013211848759),(740,1008926176184057889),(743,981897974974750798),(744,995415378376646854),(745,132506185113633),(746,8043708236829399711766),(747,12618554794363857715222),(748,1918673076490464280591),(752,1693419988130267192),(754,103367622153040725921095702),(755,12987052816778924843040),(756,74960485185522181756633102),(757,104580127140965141401460814),(760,208914994790460),(763,7896138809287613046923),(764,85768014135318),(765,2147663886),(766,508960089508675613),(767,292764764252323854),(769,48384350666807),(770,8043753311868605218931),(771,8486484176278274039822),(776,8264961050187745640480),(778,3357699279667998572614),(779,413),(782,13577884615418080723041),(784,1121520016166494365),(787,432),(788,420),(789,416),(791,424),(792,50583642456143),(793,2147696662),(794,136903225057395),(796,981902930294153331),(798,1441218405574451232),(799,508960090113040416),(800,4169432579004432842784),(802,213856219643910),(803,8486466158039661658246),(806,213308745809960),(807,220457719136328),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,3449143),(812,9187564043226314096814),(813,1288072926284922897),(814,3547451),(815,1585320401054203933),(816,981898531509198990),(817,12482781216),(821,9187460451637516640371),(822,8523238035801190350995),(823,1013430876934668495),(827,213310893555784),(829,1116992770998689846),(831,75264487744112722489966707),(833,12953485487),(838,17531343052985563827470346),(841,1121523865396904051),(842,63228831383590),(843,981902925864427635),(845,8486470650642897944723),(848,9150666047630171045977),(849,463901001343385614),(851,75264487744095128156168307),(852,63779392733266),(853,3547447),(855,9150598488137800417440),(857,9664208929),(858,648584874647511056),(860,981890282352754721),(862,1080930438875078768),(865,1121523313761656947),(867,7785513052),(869,3547457),(870,299613227610234533880095285300),(872,3318087),(874,842269349062525062),(876,224306009833544),(877,1288077325875019802),(878,1288077325875019790),(879,409871001766641678),(882,9187559539076259971189),(885,3514703),(886,13577452223124608966753),(887,3187027),(890,3383639),(891,4362567712),(893,3514711),(895,75264487744095128089059443),(896,569518312498405754068289568883),(897,27506272499037494252404765),(898,136903694753961),(899,3514715),(900,968374537145081902),(902,64685206127272410331078795),(904,53332421574688),(906,896341132478303396860965838944),(908,43435071758368),(909,63228831416362),(910,10469515297),(913,3154460710),(914,3449191),(915,131956428611680),(920,56628540203022),(922,3481963),(924,436899196801646618),(928,9187559539076595622088),(929,3416427),(931,1040445322906222615),(933,3416435),(934,3449203),(937,53332421509152),(939,74962256118053581148258392),(941,1040432130646196270),(943,74962256293718162583183475),(945,8855419053355559501905),(946,14943150779229098213398),(947,12953485457),(948,869298094323687584),(949,8486484158686758821927),(950,1630365194092503119),(951,12987489725869653237792),(952,9150670554527931400392),(953,111834788980404120722473010),(966,103371644007166285533864018),(990,1121520013012082833),(992,819750799357165583),(993,136352328237113),(994,284757040223115861970487869462),(999,7600896313664087523350),(1012,8302016736099458162803),(1020,1013430326641827997),(1042,4362534944),(1045,1441288232414748704),(1047,1585320401255989280),(1049,1117024664419754081),(1052,1612416773058781282),(1053,166029410254865),(1054,343),(1058,9150621011627119288416),(1059,127008761110697),(1060,1040432131183132718),(1061,8043748803868984664179),(1062,3449209),(1064,569518312461471699435135221875),(1067,1035947773545725979),(1068,238048629948448),(1069,136904298438801),(1070,12886179873),(1073,50583642456090),(1074,1441214007527866397),(1075,72544035498868367010684970),(1077,11806461178467179749408),(1078,1950094375933706254),(1080,3481959),(1081,517964540790104090),(1082,130872972157190267245690894),(1084,9150666051479267770566),(1086,1013423729370464327),(1088,977397681265098894),(1089,569518312498392242719450267763),(1090,66528037625936),(1092,116562259992721),(1093,1121515067424546930),(1094,1103481976277581939),(1095,3547423),(1096,1035930176594927674),(1097,1360143716006092842),(1099,1121528813870080169),(1100,74961887183172657987985472),(1101,114363101986887),(1102,8486322025257252274310),(1104,463919145969901590),(1107,12685050024),(1108,175934276116512),(1109,50029926785038),(1110,124523824041332732282282016),(1111,1013423728900579470),(1112,103371201177185291808202822),(1113,69823509831548701609443443),(1114,1581110),(1115,1657391190910009385),(1116,7584096335),(1117,544988887064903712),(1119,911160140858078926698029940780),(1120,27506272503542194532073478),(1122,111230326070596811302240320),(1123,1085491219751624864),(1124,3514721),(1125,3579082729848245288992),(1126,1121523863517569138),(1128,6577274922),(1129,8486322008206566809616),(1130,102814874558598),(1131,9187446934790850674869),(1134,59379735453738),(1135,534855082268526168386226962446),(1138,1745010702),(1139,48384350666774),(1142,1121523862913581171),(1143,3481903),(1146,972895731307700371),(1147,126458401448087),(1148,916145150349553544317935140914),(1151,3547439),(1153,9150593984536427307062),(1154,63779392602162),(1155,3514655),(1156,1504252308690165774),(1158,1008926173768187931),(1159,1103501769634365555),(1160,7261716725888061932480330596040783),(1161,8855473083357954695207),(1162,1794162),(1163,4868355254758180790965210977534094),(1165,842273747645841542),(1167,3416411),(1168,4543799540227452726747481758023706),(1169,202317723664464),(1170,66528171884636),(1171,837748700830187535),(1172,119859250954267),(1173,7600878292671192629274),(1174,35738154893344),(1175,32438948847642),(1176,208914994831452),(1180,1013423729370775712),(1183,7584055356),(1184,50033080901658),(1185,1693419988063158328),(1186,532509),(1187,136351656189984),(1188,864793938631483456),(1189,13208413754460270542886),(1191,63229167198250),(1193,8486430078658799058986),(1194,8486484121854327513130),(1196,9150593986729276547159),(1197,569518312498405754068088193139),(1198,9187564043226314039467),(1199,123159933321309),(1202,69823509827029160740732951),(1203,8486340006663701348390),(1204,13208413755560453529638),(1205,981898531508961418),(1206,7261360160768925175141195976376392),(1211,886434588447329560670866243631),(1212,1918659564040838266886),(1213,1918673076490464280582),(1216,199025228611682),(1218,1666398390298755122),(1219,7932924208295196278922),(1220,66528171720760),(1222,1288072925882269703),(1223,132505379938511),(1224,517963990832963606),(1226,13208332681418425950255),(1228,1711431637323751453),(1231,123709554925713),(1232,1013430327178813600),(1233,1085491220020134095),(1235,1013428677307007133),(1236,8486470663288824971407),(1237,8486470663288824971398),(1238,24696987728),(1240,522480784801194034),(1241,56628540203025),(1247,64685279801646617910739091),(1249,981904030141407347),(1250,9150670557827942711496),(1251,123709622509772),(1252,995415378779332723),(1253,136904298930380),(1254,1121528812863561843),(1255,121510196502728),(1256,1121528813870317743),(1257,123709890977992),(1258,1117015867520909405),(1259,9187577558973267247304),(1260,544998782937825309),(1261,12765664862997775097882),(1263,8486326530506415587462),(1265,63229502742570),(1270,1117016417008984224),(1274,123709823721632),(1275,126447528566823),(1276,1121502422638174368),(1278,93469629595694),(1279,819734300642893839),(1282,8043428996612623147089),(1288,53332421525578),(1289,1121520016703504534),(1290,1612345298024603689),(1293,199019188731978),(1295,132506722214096),(1296,66528171753532),(1297,10470162465),(1298,1040449725517127830),(1301,114363102093451),(1302,1085494518957400233),(1304,66524816007200),(1305,1288061931168702478),(1306,7583948817),(1308,968376736571383955),(1310,1360143716274593839),(1317,136904768421977),(1318,8486475169637500305608),(1319,53332488683552),(1320,8486466158589753508040),(1321,75264635363109005894017224),(1322,1121520017039089872),(1323,8486331036855090659496),(1325,13208413754460270772294),(1326,1585329197751664657),(1327,101716839465128),(1329,113809051148334),(1331,1040455772629491847),(1335,1558296054712582203),(1337,891425031574052344718489616454),(1338,75264118786712700272099528),(1340,4462635249165255837419295248351370),(1344,108203325485551235314933807),(1350,1117012562409168989),(1351,8486515704233438339277),(1352,10551947485560401297437),(1354,127005875298350),(1356,981899081869263046),(1360,15090724729618744590346),(1362,62126769537056),(1366,123158188392481),(1370,12886081569),(1372,968382784086392978),(1376,28110587807869520008265734),(1382,74961702832842558601289888),(1385,106114953052305),(1387,1013427028039540881),(1388,24696987752),(1395,72542670448848202592682128),(1396,4021768552223655493672),(1398,30830486416546749686562822),(1400,68010047283621420145582224),(1401,100616656707630),(1402,190221619183645),(1403,1035913683047817277),(1407,86446239720610822038487062),(1417,1013423728565035150),(1419,1711434386572714076),(1421,127008761258150),(1424,1085491220020101280),(1435,8560329705972183711912),(1438,1540294300318351379),(1439,136903762043084),(1440,1121523315976560841),(1449,59485386977857125768675234441385836614),(1452,842273746773524627),(1453,1612416766616059942),(1456,7858853456289592868936),(1457,10403111055),(1461,842273747646120104),(1463,1121498024323154088),(1468,1044962122311327951),(1470,8486479672687237652682),(1474,9187564044322335940742),(1478,120409073868934),(1481,121510599155912),(1484,132506722107595),(1489,614090803336724210853124243600),(1490,17531416866987303042629638),(1492,1040455772629557383),(1496,1040449725315375251),(1498,12215181455),(1505,168780672630856),(1507,16174817460),(1508,126449676312647),(1510,1121528813870399686),(1512,75264524637605818181296335),(1514,106115557187752),(1526,1085481323206942862),(1527,74962293182698311858643142),(1528,103916399558813),(1530,1441218405574549536),(1531,14020966698481915174944),(1532,222657211752454),(1533,123709890822301),(1534,932341341542989970),(1537,932356186829086859),(1542,1013430876330262673),(1543,1540279456911474743),(1548,8043712753078981705863),(1550,1040448076048335047),(1555,12765664862997775466522),(1557,16174620718),(1562,1044962122311065646),(1567,1040455773166624934),(1569,69823804979453883109982342),(1573,72543814313632103021019278),(1575,12765664863547799822362),(1577,977399330801049742),(1580,127008760782983),(1581,8486511180284925698087),(1582,132505044328590),(1587,121510666264714),(1588,1049465171377447046),(1590,1035947225669755014),(1592,113259361722383),(1594,190221619183627),(1597,8043645160598039691296),(1599,1288072927291588630),(1600,13651108585133172252722),(1606,136904768463029),(1607,927847080649941007),(1608,56826413423925238221193362),(1609,8523413693231168536710),(1610,1080977166776803345),(1611,74962256293718160435380270),(1614,1657391190910009447),(1616,9187577554024525258919),(1617,576949579437753854169768378502),(1620,16174817326),(1624,56826413423925238221193367),(1625,1035927977571672118),(1626,1040445325121503367),(1627,1532018),(1629,842269348727054478),(1630,7121285481799808606351),(1634,123705796304985),(1636,127558852501670),(1637,1085470326815875247),(1640,9187577558973266985127),(1642,202317723697256),(1644,132506655137993),(1652,1121523315976298665),(1659,136354475982937),(1663,12765664862997775507482),(1669,1085491219280551951),(1671,23575750664013640577925126),(1672,981898531710288010),(1674,8855364996965891448886),(1675,837769596718465051),(1679,927841582420713487),(1683,869298094256513184),(1687,75264118786712700137881800),(1689,101167351849095),(1692,199019188731946),(1693,569518312424582741825109966982),(1694,8523413676186657964167),(1696,9150666051479267508390),(1699,3408064),(1702,6936818040514165268627),(1717,18438258805648117498970122),(1722,6899906541816393212058),(1733,6899906541816393212043),(1734,6936818046012461760659),(1736,1040432681274720431),(1744,11437499272096421175318),(1751,1035951067315855456),(1757,1008926177123631179),(1758,14362787863),(1762,1121520015696437393),(1763,9664061455),(1768,1396163716999208998),(1769,747734221765791883975047921670),(1771,1441214007528063008),(1776,93469830922286),(1778,11678343306),(1780,224306882388040),(1783,106115557089437),(1785,1117024664487215270),(1792,12987016787981838319633),(1795,1121530463808970936),(1798,1013428677307007121),(1802,213858702778378),(1813,911198831170329092485899100250),(1817,222654258888719),(1819,1085491220019650705),(1820,1013430876330533009),(1826,936862535235256395),(1828,7261399777570449922909246547361830),(1833,101167352037399),(1839,932341341542989959),(1851,981863890114289680),(1853,1080983767806246939),(1863,981902378725490711),(1866,12027736552154121953286),(1870,3579087224651779645480),(1877,131955220652110),(1882,13208386727914703872047),(1883,111829881506892948152139803),(1888,131953543463056),(1889,927843781712404495),(1901,13824811023),(1911,56826155070416369027793036),(1919,8117414164280441520276),(1920,8117436682278578372756),(1951,202317723607057),(1966,1288079523153321998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa009c0e706e9 0x4a001c18304b2 0x23c351407f81ea 0xf1c3ce4087830a) (w 0x844001408f80c6 0x245435188188203 0x245457f41058286 0x241c0e28109020a)) (q (w 0x1e4c00f801b0806 0x1e4c2018907029a 0x222c0bc401f8442 0x40400f88b4820b) (w 0xc148801f8006 0x200c1be8bec8203 0x1f451e80210f12 0x31fc11b806f0102))) (q (q (w 0x23fc15a892f11ca 0x1e4c2018627120e 0x39c00d80030422 0x1a43ca80630f3a) (w 0x1e84080801f02b2 0x37c06140038f2e 0x118200fc0e701c6 0x195c2fd82890102)) (q (w 0x6bc00140218c52 0x40603487c90187 0x53603480c30f29 0x16b40acc0c30c65) (w 0x196c3bc4183916a 0xb8c19181650f62 0x5ec10081bd059e 0x3684144820f053e)))) (q (q (q (w 0x195c20189070472 0x3e4313865d0c52 0x3e62fd806f0c66 0x1e5a0c4c14d0c65) (w 0x6bc31941838306 0x123c0c5877c831b 0x1f9c3ee88a104ae 0x1e7407380030fca)) (q (w 0x18c20186eb0f2a 0x29ba0c5c01b00d2 0x132c4c688630842 0xba408483c306b6) (w 0x27b43cf879b1746 0x18c3ce80e7029e 0x100c38386fb120e 0x123c45081fc834f))) (q (q (w 0x241c073899f0f36 0x3d40f541c18806 0xfec0e2c4650c66 0x47c00780910186) (w 0x594274852b0a52 0x103c3ce41c98006 0x30c32d88a10efa 0x14a424781c90fba)) (q (w 0x100c483816509d2 0x1f2400d87e50006 0x16644c041eb80d2 0x2854198817107b6) (w 0x1944120889112ce 0x974107877d00e6 0x1bc0eb817b050e 0x18cc2fd80bd01ee))))) (q (q (q (q (w 0x1aac00780c307a6 0x1d0c31487250c4e 0x1f2400d87e50c56 0x196c155407380d2) (w 0x1eb403987dd0186 0x241c3e487e703d6 0x2452039c0690806 0x1e540e480c301f2)) (q (w 0x3de03980690006 0x692048c1670121 0x1e5420189070186 0x1ce07b807300d2) (w 0x80c2328def0085 0x73c2958a23023e 0x53c04889a1151e 0x1fc48a404380c6))) (q (q (w 0x83c17483a50992 0x14ac2478c0f083e 0x1fe20186fb0a52 0x62c03f84e90565) (w 0x18c3ce87950086 0x1a40018073029e 0x71425840438036 0x30c4fa8e3913da)) (q (w 0x13a431089a709e2 0x1a4001879502ca 0x14c3cb4073801e 0x10e02187930036) (w 0x38e4273806b13a5 0x1bc0b384091c1a 0x3c00185fb00f6 0xddc357405380e6)))) (q (q (q (w 0xbe44d085b50a56 0x1f04519406b880e 0x14c08080c30f56 0x1ac0b384070ff2) (w 0x84420189070f26 0x288c00180690086 0x101c3fc806b02ce 0x1e6a029c0030086)) (q (w 0x1e5a039c7770a16 0x38dc48a80730522 0x1a43ca84e9035e 0x1ce02980030086) (w 0x31c40d78d170291 0x88410887930f9e 0x14c20189070086 0x1694039800300d2))) (q (q (w 0x2b32021c04300e6 0x2272029c1650812 0x1a44b58661000a 0x1cc6e3879280e7) (w 0x1e7c08488e500de 0x180c198879700a6 0x13c40d7848f0f3a 0x1e540b28621134e)) (q (w 0x6c021800300d2 0x14c494818880a7 0x12f43cf40738086 0x180c19883d506fa) (w 0x383471c848f0996 0x2394037814f0812 0x1e5407380431252 0x18c20187070f3a)))))) (q (q (q (q (q (w 0x1cc511800300d2 0x36f4022405380a6 0xc0348043081e 0x175427581ac808b) (w 0x10c022814d028e 0x116201890700a6 0x14c02181c106d5 0x114031879d0036)) (q (w 0x1ce00180690f2a 0x110c638808710ad 0x1ee31386ab0f26 0x233203fc7050209) (w 0x12b410486830b06 0x69c084801300fe 0x1e5c03d82030f3e 0x18c3ce80e700e6))) (q (q (w 0x1a43ca8165008a 0x14c00d80430006 0x4c49481588027 0x11603487950086) (w 0x83c3c982ef1d85 0x24a43ce80e711ca 0x14c034879500c6 0x288c02280430026)) (q (w 0x6d2009c013008a 0x1160b284ef09e2 0x1e6c2fd85d5124d 0x215c17581ac80a7) (w 0x1ce031879d027e 0x239403dcc711951 0x1bec029879f00e6 0x6bc11080450806)))) (q (q (q (w 0xc034801b0f2a 0x4a029c0130086 0xf445be40738442 0x231c29585d106da) (w 0x63203fc40705f2 0xc02180531252 0x1f44218824c810f 0x1a403980870f92)) (q (w 0xc021801300fe 0x88403d40738036 0x1e743ca80e711ca 0x6c03f807300c6) (w 0x24a4009800300d2 0x60a001c04300a6 0xe001814f0086 0x4e4698e011225))) (q (q (w 0x15bc10b830502f1 0x554404401b843a 0xcc3d140439006 0x107c5264053891e) (w 0x14e0298cf680e7 0x1e4a035c06b00fd 0x66c3c9407b832e 0x21e0e8879280ff)) (q (w 0x1e4a048c1ff0f25 0x6443c940938126 0x3de0fc87928187 0x68207cc2030f25) (w 0x1c343c9410183da 0x4260f68ae6820b 0x277a09fc1ed166d 0x7b40cf414d83da))))) (q (q (q (q (w 0x5660f68c4282ab 0x1e4a0c1ccbb0f25 0x7b45c24189997a 0x6360f68d4c8317) (w 0x295a0c8cca30f25 0x397c3c9419783da 0x67e0f68ec08337 0x1e4a0d0c1ed0d35)) (q (w 0x7b432c41a59806 0x6b66748792834f 0x1e4a0e0c3530f25 0x7b40ea41c5930e) (w 0x7460f681d28393 0x1e4a0e9cd3d0f25 0x17dc3c941d5996a 0x7ae6c8879283af))) (q (q (w 0x1e4a0fccccb0f25 0x6543c941fd97fa 0x7fe0f6830c832b 0x3792057c0af0f25) (w 0x19b43c9420183da 0x82636a87928407 0x1e4a107c9650f25 0x299c3c9421193a2)) (q (w 0x8de4ae8792842f 0x89211cc3930f25 0x63c3c941ed83da 0x48e0918792831f) (w 0x1e4a112c2730f25 0x18c3ce424184b2 0x60018000849b 0x7a212bc0030f31)))) (q (q (q (w 0xdb429542598006 0x9ce3de8ab484cb 0x14a4148c635025d 0x19fa14dc4a7083a) (w 0xaae5098a5308ba 0x9d60b4857904e9 0x8a45268b611105 0x1fc424b835c8567)) (q (w 0x35aa15ac7fb0fe6 0x14cc41442cb85e2 0x1b0443587a8859f 0x10343f842e58c2e) (w 0xb9e3fa87f70fda 0x96412bc66304ad 0x165417988be84b3 0x40a7827285d3))) (q (q (w 0x95c12c800310ba 0xe0df88928003 0x189c447807108f9 0x95e1528e4880e3) (w 0xf5c1988b5b1731 0xf5a0ddc98f0376 0x9662b78b99176a 0x14e42d584a70421)) (q (w 0xbae1158a1a84e7 0xb32176cf3f0f09 0x19fa02bc0570652 0xb36253866b11ea) (w 0x235a177cd3b12d5 0x5040bc42f18452 0x101c13242f581aa 0xbde14981e884cb))))))) (q (q (q (q (q (q (w 0x153217cc8650f21 0x10041ec430587ba 0x98c174430790f2 0x153c0a187c485d3) (w 0xf640258c1c8613 0x27341e6404b9112 0xf5a186c40717a2 0x2f243cd4311871e)) (q (w 0xf0429443158bae 0x2ad218cc4a7083a 0xfa445d431d877e 0x100c37d84b4864b) (w 0xb261648000866b 0x20b21a0c6190001 0x17f4401434593c6 0xd161a288308697))) (q (q (w 0xd464108727129d 0x5ec4fe83b10dd9 0x156c30e435392d2 0xd2e1a586170e76) (w 0x26641acc49b15d1 0x13ec32f85630466 0xb3c3b986bd003a 0xd2c3eb88051052)) (q (w 0x21c430b87610e26 0xd2e314874d0c5e 0x2121c2430001 0xbec00042498492) (w 0xc06180800085f7 0x216ec2dd0001 0x45c00041198232 0x45608a8000822f)))) (q (q (q (w 0x2088c1110001 0xbfc00042df85be 0x436086800085ff 0x8f2170c2e10001) (w 0x32dc000423d8592 0xb6616c800086b7 0x20e6c1cd0001 0xbf40004087810e)) (q (w 0xb6e16d800085fb 0x2125c24b0001 0xc0c00042d785ae 0xd764a480008607) (w 0x72a1b2cbd50001 0x2d6400041cb8592 0x60e0c1800086db 0x21b8cab90001))) (q (q (w 0x324400043759962 0xdee664800086ef 0x20c4c1890001 0x35d4000437f96d6) (w 0x6360c680008717 0x35aa1c6c2c90d19 0x3634000438f8592 0xe6e20280008727)) (q (w 0x42a1cecd8b0001 0x2e34000410b8592 0xe9646a80008743 0x21d4cbf10001) (w 0x28e400041a18342 0xf0644b80008757 0x2113c2270001 0x7e4000405d80ba))))) (q (q (q (q (w 0x4de09b800083f3 0x2e92057c0af0001 0x9c00043c38592 0x80e1018000804f) (w 0x21e3c9f90001 0x82400042c38586 0xf2648d80008413 0x152000c23f0001)) (q (w 0xb2416540558592 0xb266f08178847f 0x2e405d8cb30b89 0x9040f442cb81be) (w 0x9c5318244879b 0xf4e037814887a3 0x1e621eac627111e 0xf7e30b86c10636))) (q (q (w 0xaf615e8af3044d 0x20221f4c6ff044d 0x240c24b882d0b8e 0x16fa1f9c79d0f1a) (w 0x20b21fbccb30cf6 0xa9c27b43fb8a66 0x103e65481e8880b 0x14a120c2411559)) (q (w 0x21ac3eb441393c6 0x39dc58b4415874e 0x104e20987a48837 0x1bb420d84371031) (w 0x14fc1f78358883f 0x1a5438887530302 0x1af43c582cf129e 0x107c414881b0fae)))) (q (q (q (w 0x5e44b5825b0662 0xd141b5853d03f6 0x185c3b087550e76 0x21c0e6862f10e2) (w 0xdca0c0c1bd06a2 0x1b321acc8190b2a 0x8cc2f0849b0732 0x1dcc3ab82cf0ea6)) (q (w 0x206c3eb86bd0aa6 0x1cd430b87551052 0x1054314874d0c5e 0x1f52210c6270d96) (w 0x1084518842993c6 0xd040c08799068a 0x25aa0c0c1bd06a2 0x125c458833103f6))) (q (q (w 0x1bec0c0824d068a 0xd4404383410806 0x16544aa4181837a 0x10de0b0876e886b) (w 0x185c389836b0edd 0x109c74783348877 0x18c12683f3092e 0x1bec1a2843b07e7)) (q (w 0x108221dc3510806 0x18bc39a82e70b2a 0x56c21ec0ff068a 0xd440c0843b05ce) (w 0xd043178735037a 0xd4e1a983588303 0x147411782e305c1 0xd4c40d86bd0ee6)))))) (q (q (q (q (q (w 0x18a43a687a90f42 0x1cec3b0862f10e2 0x8bc14643598c2e 0x1e4417f82e106d6) (w 0x1e841f987a90696 0xd643d484030df6 0x10c1f388ac851b 0x108417182e1045e)) (q (w 0x189c3658617082a 0xb9c3d486290e9a 0xb9c0ad862f0e6a 0xd643178735051a) (w 0x1cd40c083590e2a 0x6061ad83410c5e 0xa3668a87530fa1 0x1e8c6de85e50f35))) (q (q (w 0x112a1a5c24d00c6 0xb7c0c04359837a 0x38c226832687e7 0x16fc14085450e22) (w 0x18cc39c86db0a7e 0x1f5c35e8773059e 0x3d41a988291036 0x1ea4313888f0776)) (q (w 0x21c430b87550e76 0xfcc314874d0c5e 0xc9e1ad83410302 0x9342e480e71321) (w 0xd4c0ce44158f2a 0x18bc39d887106d6 0x93424b84150c2e 0xfcc193835b0f52)))) (q (q (q (w 0x4b43e6419d8682 0x2012193c7d50fa2 0x4b6414881b025a 0x1cec1b5841f01e5) (w 0x1062079c6170ec2 0x3cc4188809151a 0x67430b871301ea 0x141a079c3410302)) (q (w 0xdc16581cb03b6 0xb9c319814901c6 0x1d34079828d087a 0x18a4365888f0e6a) (w 0x3d41a086270c5e 0x3ce1ad819d0302 0x6063ff89111035 0xd2c3d441cb884e))) (q (q (w 0x67407984030df6 0x309c74740f38f42 0x1e7420186330e0e 0x109c211881a833b) (w 0x25ac006833101de 0x1bc01a849505de 0x185c07386dd094a 0x29721a5c627111e)) (q (w 0x343c329873905a6 0x3a3c07080e50fae 0x51c36d81490072 0x189c447879d033a) (w 0x18fa0a3c6170e26 0x189c44783e70352 0x100c37586170e26 0xfd426f810a833b))))) (q (q (q (q (w 0x17ec3c280b701c6 0x89403783b10292 0x286c0de803f06fa 0x206c40c853313c6) (w 0x1cd4313888f0fa2 0x123c372403f8c5e 0x165438884d10d8e 0x29ca05bc66b007e)) (q (w 0x385400f810b8e52 0x1914198810a8353 0x17ec03783ff12d6 0x1d4c38883630352) (w 0x2dc41487d7059e 0xeec2fa8103020e 0xfc3178871015e 0x2f0a05bc03f049e))) (q (q (w 0x1244130823d0702 0x320450d85bf092a 0x40c3eb8cb30c22 0x51c2b084270696) (w 0xeec01f80b70f3a 0x1d343178735015e 0xd6c07983410c52 0x2de2dc8054807f)) (q (w 0x42e3ff88b91035 0x4b20a3ceab12a5 0x25b2096c14707ce 0x178c1c682258abe) (w 0x1b1c29981db04ce 0xfb44018eab091a 0x21c430b8761033a 0x41c26887530c5e)))) (q (q (q (w 0x2014044805483b7 0x40c08381db059e 0x189c447846f049e 0x11da130c62f0e6a) (w 0x41c25c847b077a 0x109c07386dd0206 0x4b4130879d0b0a 0x1d4c2688c9506c6)) (q (w 0x1c1c39a81210216 0xa3444787130df6 0x189c30b84030c5e 0x16540788132820f) (w 0x206431f8419003a 0x11bc38985f50ffe 0x1152090c6170e76 0xf9c096c3ed1d56))) (q (q (w 0x20bc3a984d106c6 0x1c4c2fa87a50242 0x1ffa090c6170ec2 0x134409641338866) (w 0x185c3b0819d0ea6 0x13444608630825b 0x4b440280890b46 0x25401a84950266)) (q (w 0x1e7436d80e70dba 0x185c44787130242 0x41c2fa828d0c4e 0xf340798341007e) (w 0x28c43cc403f8f42 0x3ce2ce838c812b 0xfc65480950f51 0x2fd431e8654812b)))))))) (q (q (q (q (q (q (q (w 0x127424d86d90d96 0xfbc31387cb0b3a 0x32a41b987110ea6 0x2543ec87d10ef6) (w 0xd6c1a0803f077e 0x25ac41c8548812b 0x6a41ee85fb00de 0x31ec038875306c6)) (q (w 0x1fc43fa822b0efe 0x18bc43883bb0b52 0xcc4037896a820f 0x109c212849e8243) (w 0xdf41ca8a11072e 0xb2c0718480825b 0xf5c03785fb0292 0x209417982a5025a))) (q (q (w 0x2fdc1ee83630dee 0x2bc38884d10ea6 0x189c44786cb0bea 0x18a43a686170ec2) (w 0xefc05781070f3e 0x25465485f50682 0xac437b4107807e 0x20942688a1517ee)) (q (w 0x1f543e88cb30f96 0x1b2c3b08871020e 0xd0431386170c5e 0xfc04a8ca90bea) (w 0x2ab2083c7a106b6 0xfc1df81071952 0x4b62168054820f 0x9aa04ac0950f41)))) (q (q (q (w 0x8ac1b48089025a 0x1cd4313888f0fda 0xacc3ce412d8c5e 0x4ce247835b0bea) (w 0xec08183ff0ca5 0x4cc2c286dd05a6 0x1c443a983630732 0x189c44788030a66)) (q (w 0x18bc39a84030e0e 0x18c2099c35b0f3e 0x194c36c8261884a 0x1d4c1f1832f0206) (w 0xda42d1808909a2 0x1c4c313888f0266 0x40e3cf835b0c2e 0x28542c58bf701e5))) (q (q (w 0x20941c1836909a2 0x32cc3e687cb064e 0x1b2c3cf81030faa 0x185c3b08627111e) (w 0xd6c317873510e2 0x36ec05b40f39952 0x20046d783690112 0x1cd407987d3102e)) (q (w 0xd6c313862f111e 0x41c01f8341012a 0x19a01fc03f081e 0xcc4111406787a2) (w 0x135c2cd8924812b 0x10b411e869f0c9e 0x1aa42e0853f084a 0x1b2c13e85dd17ea))))) (q (q (q (q (w 0x21c430b87550c4e 0x2084314874d0c5e 0x1a43f98daf102e 0x2dc28b824c816f) (w 0x19c40b88271b5e 0x202a033c03f0682 0x2de3ff8785064a 0x3ce3f684750ff9)) (q (w 0x191436c807504c1 0xda427d85b90ca6 0x2dc07983830b46 0x185c3898627111e) (w 0x1c24615837e80eb 0x3403a80b781aa 0x36034812b077e 0x3203ac10d0015))) (q (q (w 0x20cc3d483bf155a 0x19c01f80690682 0x20c19d86de801b 0x9342dc836900aa) (w 0x36bc6dd880104a2 0x344108817104e 0x189c317888f0e6a 0x361ad834100ce)) (q (w 0x6f41ed809513f9 0x286c4f183b106fa 0x19e40c853305da 0x17ec19883ff0245) (w 0xa5c0bd80dd0d2a 0x5e41bf82b7044e 0x20e15e80a1040a 0x1dfc11f85e30449)))) (q (q (q (w 0x24c41c4838107e2 0x1d4c70089e3127e 0x1d8438984d11436 0x18bc39a88710c2e) (w 0x11bc04180958a66 0x3232079c3bb00d2 0x21c0eb82e10322 0x8140bc82ef06fe)) (q (w 0x40e01582bd0762 0x6f417180f505c1 0x24fc1178863020f 0x320421384d113c6) (w 0xeec0798103012a 0x1cd403386290e9a 0x1e9430b873b0c5e 0x22fc412409580d2))) (q (q (w 0x165449f8bf705e6 0x19c04a87f509a2 0x1b2c39d87610e6a 0x1a431386170c5e) (w 0x2ab2033c7a50bea 0x25603480630206 0xc42079c2bd05e9 0x5e415b82f107fa)) (q (w 0x2c04982bd01aa 0x89a091c02b01e6 0x7340488179056e 0x20e41ec4133857a) (w 0x19a0c8c5330a92 0x49c14e42238246 0x89603785fb01ba 0xf740c880930792)))))) (q (q (q (q (q (w 0x19c015879f0ea6 0x2a8211ec62f10e2 0x21cc1698c750286 0x1d4c1f784270f8a) (w 0x1e2440784d10e22 0x223c383823d1032 0xefc1dd86270806 0x3404a822300ce)) (q (w 0x8fa033c341007e 0x21c425786f7142a 0x1a43f983510c5e 0x1c64108daf00e2) (w 0x2c104839d0275 0x2411282ee8447 0x8bc57a87b70446 0x48c4068c81084e))) (q (q (w 0x1d34041878700e2 0x205c20186290e0e 0xac04a80671042 0xfc0068341057a) (w 0x734000820880cf 0x93c07881da8003 0x1cec2378eab028e 0x1cd4299876d0c2e)) (q (w 0x2ca038c10b0c5e 0x42c0388803033a 0x12340838c4e80e3 0x23e42e78147045e) (w 0x5432240838ffa 0x106448485110b72 0x18fc1c1838706d2 0x1c1c3a6808307ce)))) (q (q (q (w 0x223c38987610dd6 0x100c31480710216 0xd043d286270c2e 0x18408e401580ce) (w 0xa3c11c40618ffe 0x17404d838b044a 0x3cc2458a4d0002 0x3d407d848f0f62)) (q (w 0x8a41ab824f0e22 0x152038c061016e 0x1561c185330686 0x1c44508848f00e5) (w 0x8a403080710706 0xcdc5a9803c80c3 0x20644058533003a 0x21c430b87130ffe))) (q (q (w 0xccc407401d8c5e 0xda41c185b900aa 0x1cd4030801d0f36 0x100c317888f0dd6) (w 0x542d485f50c4e 0x19c01f800d0682 0x109c1c18614801b 0xe442e48501066e)) (q (w 0xda402a4015849a 0x241c3758735003b 0x200420185b90c5e 0x3441088171b76) (w 0x1a41a08067002a 0x21ca006c35b007e 0x14f40bc401589a6 0xfe011800c807b))))) (q (q (q (q (w 0x1bc030cdbd0bf5 0x1c6455879e80cf 0x47c33789cf07ad 0x2062039c43918a6) (w 0x84c319408393c6 0x13c43c880fb012b 0x1bc36e83f68137 0x241c3ce82ef084e)) (q (w 0x2ce314874d0806 0x19841988a310119 0x10a41a2862f10e2 0x6bc0a5408d837a) (w 0x26c214808d00de 0x1e940418403120e 0x20c05981bd001a 0xd0404381bd0f4a))) (q (q (w 0x1e746de85d6811b 0x1984198834f0137 0x100c37d808d14c6 0x7ec11a408d8682) (w 0x1eaa046c00d011a 0x39c18a40b3835e 0x1e7421383f7016f 0x1d3420186fb007e)) (q (w 0x1e94041808d0c52 0x13e2078c341037a 0x6f40788ca9128e 0xd04046862f0e6a) (w 0x20e041881a811b 0x241c0a580710165 0x62400540718806 0x66a059c0af0822)))) (q (q (q (w 0x2cc53180f19832 0x68c4fe40b3815e 0x26a46de40f38a7a 0x3740c4836b088e) (w 0x241c079806f0296 0x36f418a40f38806 0x9401483710f3a 0x132012c00713fa)) (q (w 0x3cc012806f0d2e 0x1bec483808d0166 0x961a0800d0806 0x185c360882b0f31) (w 0x2622012c0250053 0x287c4d1848f0f86 0x1fc2026c407019a 0x1343ca8a31025a))) (q (q (w 0x1ea40128ca91856 0x961ad8341001a 0x1e22026c4290fad 0x33c487408d93c6) (w 0x1f641d387d6820f 0x2bc07884108217 0x476223848881e3 0x9407a80950019)) (q (w 0x1e7407a81e0804b 0x11ec198896a823f 0x39c21381fb0247 0x100c37d81bd0106) (w 0xf843cf412d9952 0x23940928791134e 0x1d840a7824d01ce 0x1ea4078806f0c2e))))))) (q (q (q (q (q (q (w 0x2bc3ca824d025a 0x49600680250682 0xec43d289e307c9 0x1bec23d83310cc2) (w 0x20c20180e7084e 0x4b60de8795049a 0x53c09681fb04c9 0x49400680250682)) (q (w 0x3c41d88ab4825b 0x941a08125025a 0x269c28f8acc824b 0x25e031814f012e) (w 0xc52092c12506b5 0x1e5412680e70682 0x49420186fb004a 0x45608a885c804b))) (q (q (w 0xf2012c02506b5 0x1ee201ec1cd078e 0x18cc73d80fb13c6 0x32a4041804d035e) (w 0x340de803d02ca 0xbf41bb4125804a 0x2cc079800702f2 0x2ce65483c70a7a)) (q (w 0xc7c19086ff05c1 0x594038806f13fa 0xd040928ca90166 0x1c61ad800d004a) (w 0x3403880f50129 0x39c037812280e3 0x20c026842700c2 0x1e7405784030df6)))) (q (q (q (w 0x102453c8168812b 0x4bc235832d14aa 0x19ac14d8a530cfe 0x73416c8095094e) (w 0xd0403880af037a 0xaaa04ac00d004a 0x17ec253866b01ba 0x3c403780b380c2)) (q (w 0xd04012800d012a 0x1c0422e8a52812b 0x3ce25386390956 0xcac349836f0c09) (w 0x129c0798d2f14aa 0x20c199814681e7 0xa941c785068247 0xd409188590542))) (q (q (w 0x1b2c3ca820d00c2 0x1e743a182e70c4e 0x34012809501e6 0xd61a080711a8e) (w 0x295407883cf0909 0x294c09782df020e 0x241c08f84a70cd6 0x3cc10640958806)) (q (w 0x3401a80f5012a 0x107201ac341004a 0x1c42538a5504ea 0x342038c2b077e) (w 0xe52038c035004a 0x268c1858a510326 0x180a04ac407139a 0x2bc3ce80610242))))) (q (q (q (q (w 0xd0404a8795091e 0xd40068025015e 0x16cc305407180e2 0x34bc53a895b08ba) (w 0xc52057c4a7139a 0x1bec10680610286 0x94057879d0806 0x3401a834100e2)) (q (w 0x1c64988e7a806b 0x14b201ac03506b5 0x2be0a785290522 0x2bc078cca90639) (w 0x3ce0068025006a 0x36f419a887d11cd 0x3cc1a0848f1396 0x9340a7800d004a))) (q (q (w 0x961ad803500c6 0x1fb43f889410f5d 0x3ce37b82d4806b 0xd6c034810785c6) (w 0x1cc06b80d2823f 0x1fa45798091058e 0x1a40e283ab01d2 0x824043800d06b6)) (q (w 0xdb2074c02507a2 0x1bc048814b01ba 0xb6c10480e905de 0x100c4838341010e) (w 0x1e8a048c02507a2 0x70c3ce879f1902 0x47c04882e1045e 0x1d341a0800d0a1e)))) (q (q (q (w 0x246012835b0c52 0x1cc579813501a5 0x344406e81c50756 0x3ec037863305de) (w 0xb6c10480831156 0x340de81cd010e 0x2443c8834107a2 0xb82039c02506b6)) (q (w 0x3a61ad8069020e 0x2bdc156838d0e35 0xc6c0ec837d04c6 0x24c16486470dee) (w 0x90c1e487990062 0x1cc3d4803f01d2 0x1a431386cb0122 0xfe012835b07a2))) (q (q (w 0x82409982cd05dd 0xd6c1e8800d010e 0xf3c11c4073804a 0x17bc5098485051e) (w 0x19fc4878a550c26 0x19ac529812f0b06 0xaf41ad84a7059a 0x1a42a382e08123)) (q (w 0x2440818073057a 0x9401f8341001a 0x7f414586fe81d3 0xfc03980e90496) (w 0xfe1a0802506b6 0xfc14980970191 0x94034800d0682 0x49c47b829c807f)))))) (q (q (q (q (q (w 0xdfc50f82351346 0x2fbc61580cd01aa 0x3420380250682 0x19ac578841c80e7) (w 0xefc2038069094e 0x941ad800d061a 0x49c3048226812f 0xbbc04a8b7d1732)) (q (w 0x34186840707a2 0x41204ac02506b6 0x25c04a809318ba 0x3401f840700e6) (w 0xd1c3c1403f804a 0x1e41f5860680e7 0x25621a835a80f3 0x25e14a829f10b1))) (q (q (w 0x51a066c07b0015 0xd040de835b012a 0x1bda04ac03f0f4a 0x6cc14a40e985c6) (w 0xc04181817915e6 0xb8407481530f22 0xd6c317873505ce 0x8141bf410380d2)) (q (w 0x1e403981058416 0x70c081822f11f2 0x2541ad86290e9a 0xfc006850f0682) (w 0x203a04ac0250f4a 0x48c041824d003a 0xd0448386eb0e6a 0x5040a384030c5e)))) (q (q (q (w 0x40bc80b506b6 0x9415e81bd039a 0x334413c86a68003 0x189c4968097053e) (w 0x37143c8401d85c6 0x54c0ab84ad0eee 0xb82057c00d015e 0xfa200ec35b003a)) (q (w 0xb9c057801d099e 0xd6c1a0862f0e6a 0x9403480950002 0x25c3134001807e) (w 0xd0427c80f703f2 0x1cd4034831d037a 0x94000835b0c5e 0x16e402a401d807e))) (q (q (w 0x1fb43f8838306d2 0x100c37589070fea 0xb8202ac62f0e6a 0xd0402a80e903f2) (w 0x1a418e803f003a 0x6012800106b6 0x2d8c0c1401d85be 0x252c57b403f853a)) (q (w 0x6941ee8331118a 0x2c02881111456 0x941e887a500d2 0xbba028c17b0f52) (w 0x524247806f0912 0x33c1c9829f1312 0xfc0288009018e 0x3d403480f305c6))))) (q (q (q (q (w 0x1cec20189070002 0xd0431788710c2e 0x743d4802507a2 0x75c03a80c8812b) (w 0x41e8809500c6 0x22a414b4075804a 0x3d404ac63301ba 0xb9c31386cb0002)) (q (w 0x18bc39a834100ea 0xfa04bc02500d2 0x1e440868111019a 0x1d4173809702a6) (w 0x1cd400080690682 0x3ca01fc0250c5e 0xf2402881d700c6 0x403483d103fa))) (q (q (w 0x21c430b873b003a 0x9401f824b0c5e 0xa7c7298632803b 0x146034807b07be) (w 0x21440c089410bd5 0xf2408c81110f22 0x3d431980dd00a2 0x18bc43884030e0e)) (q (w 0xfc00e80010496 0x26141574051804a 0x18c12681150396 0xfc117801d00a2) (w 0x18bc31488710e9a 0x3d40128069001a 0x15200ec35b0002 0xa5c11a829f0636)))) (q (q (q (w 0x18cc0a480dd00de 0x1b2c201890700d2 0x3d41a0835b0c4e 0x1a400e831d0002) (w 0x740fc800d004a 0xf4c177401d804a 0xf441a0809103ae 0x7400080f5001a)) (q (w 0xfe0128403120e 0xfc1a0809505cd 0x189c31786cb0e6a 0x9400080f500d2) (w 0xd0405784a0807f 0x3401f80630526 0x407a802500d2 0x416e835b003a))) (q (q (w 0xa5c06a8b6e801b 0xaf407a863301ba 0x74006831d05ba 0x601280690002) (w 0x25644818427009d 0x100c37d879d1162 0x14e407b8df2801b 0x78c3f8401d8002)) (q (w 0x741ad40258fda 0xb941d4871c803b 0x654085836505aa 0xb841cd835b05c6) (w 0xb6c00ec001003a 0x1c44502881a807f 0x13e24b88bb149e 0xc1c198883d0135))))))))) (q (q (q (q (q (q (q (q (w 0x24c1b5804f0f42 0x1ea40ae83410016 0x429c875f0f3a 0x92407c8178809f) (w 0x7429e804f00a3 0x146c21b895e809f 0x130202ac7a10afa 0x1e742f58073146a)) (q (w 0xc8c02a81650046 0x8bc12a826906d6 0x1d3420188c90e0e 0xd0402780510c52) (w 0x13e29e801d05ae 0x53c19180f914bd 0x7429e82d7009e 0x14607d87f0809f))) (q (q (w 0x1d7c3ce80e706f1 0x35040bd87950a72 0x741178001032a 0x1f0c14140558a72) (w 0x189c355822f0f2a 0x14e40008d4102f6 0x262027c04f003a 0x30c12a89fd0416)) (q (w 0x402a804f02ea 0x761ad803f003a 0x15dc3e6403f9952 0xfe01f8028809f) (w 0x1463d780510069 0x1f443d580fb1281 0xccc3cf40558f9a 0x74078803e80eb)))) (q (q (q (w 0xd7426c8504803b 0xfe1a087af0fe2 0x1ee3ce84750fa5 0xfe3e580e7007d) (w 0x3f43e884d910e5 0xb7c00e40918f22 0x1eac00a87d2812b 0x1e7431980e7041e)) (q (w 0x247c6278958802b 0x39c338867308ce 0x1ec3e540978db6 0x257c04b87d90fa2) (w 0x754005407b8f3a 0x4640ae800a812f 0x14e400e8001022e 0x43408880968133))) (q (q (w 0x1f442ca84c4812f 0x25c3c880fd0fae 0x43d4875f0f3a 0x14e404a801d01ea) (w 0x6bc22d40978132 0x100c464836b0862 0x1e444a280348137 0x1e740e0809b074a)) (q (w 0x431985850292 0x26429c801d01ea 0x25c2018707120e 0x40ea83a0812f) (w 0xf642a585488133 0x17a401f409b93fa 0x101c04d806f0f3a 0x32a415c83a500f6))))) (q (q (q (q (w 0x7407a81d50132 0x14e40008095012e 0x704495879c80f7 0x45c08c83bf0016) (w 0x404b801d01ea 0x1efa04cc07b0a72 0x28c440f88091282 0x13a01ac055006a)) (q (w 0x128403787a9080a 0x1fc0e089fd0f3a 0xd408681110016 0x14e403d80991952) (w 0x7407a8001012e 0xe9442e4035812a 0x40ae83a480f7 0x2541b58a22812b))) (q (q (w 0x25600e80350a72 0x1e444ed83a10d71 0x1c1c12680f5074a 0x14e404a815d0806) (w 0x3c401a801d0002 0x325a00ec35b006a 0x400e839b108e 0x175c4a18814806b)) (q (w 0x1b0436286f5109a 0xa7c1a0831d0636 0xcc40f581c501ba 0x14541bf8559026e) (w 0x21c29c8a2d0aa2 0x2a540558069039a 0x256000801d006a 0xc7406e829f0bfd)))) (q (q (q (w 0x7e4037884903d6 0x2ac03480950eb6 0xd6c000801d006a 0xd64e189be803b) (w 0x9ec06985ef0881 0x25606b809d0492 0xf5c4e4802d0729 0x16c04e80ad01a6)) (q (w 0x92406b8095057e 0x1c2016c2d90682 0x123c307805b8bb6 0x5437d87611162) (w 0x257c3ce84030c2e 0x209401f40158682 0x5e400a829f057e 0x1e740e68539035a))) (q (q (w 0xf5c6338526802b 0x22c4491848f07ba 0x100c30b86fb0e76 0xd0401680150f4a) (w 0x5e41048249010e 0x15442ac81cd035a 0x14e407b85570662 0x7ec00e80570f3a)) (q (w 0xa940c740158002 0x15f40b88143050a 0x13445fc86310b7a 0x16740448349065e) (w 0xe0c46888dd0a12 0xa3430e88051036 0x241c37586ab0e76 0x100c313861706b2)))))) (q (q (q (q (q (w 0x324c1a08023037a 0x155c2ac8331002a 0x5e412d80f70aa2 0x400e8539035a) (w 0x2b6440d4015839a 0x13c07380ef084e 0x156419886170e76 0x15442ab83410f3a)) (q (w 0x403f82170382 0xbdc00e402d8a72 0xd6442d871c80e3 0xb0c1a0802502b6) (w 0x53c01e87a500e2 0x6f40168209002a 0x7429c81ad02f2 0x5616f81cd0002))) (q (q (w 0xdda012c0ed1165 0x541cd8195114e 0x2e4c06c402d8002 0x152c0d28881008e) (w 0x2234134860d0c1e 0x2d040ca83a905c2 0xf604989fd0736 0x223430689170c1d)) (q (w 0xbec15f836b05c2 0x232a023c9fd078e 0x9dc3d0846d091e 0x123c252407185c6) (w 0x1c4170826d08da 0x1e7427a895f007e 0x3282038cdbd0bde 0x17bc03888af1396)))) (q (q (q (w 0x11c116804b065a 0x2c04989fd007a 0x94224802d02ee 0x400e839b032a) (w 0x2892016c341002a 0xc0c170837501a2 0xf61a6845f02f2 0x3a3c3eb85810fa5)) (q (w 0x312c03785fb01ce 0x8140f3813918ce 0x1e7429c81950752 0x11c5fd8efe808f) (w 0x5e41d482e1018a 0xf429c81951682 0xd0400a8001003a 0x121a01ec02d0012))) (q (q (w 0x294019895f091e 0x22c2023c001003a 0x209437d829f1496 0x25ac198854b0806) (w 0x3e401f806713fa 0x6540bc80470f3a 0x400e803d0a72 0xb40048341002a)) (q (w 0x2944af8486807b 0x123c01a8001003a 0x9dc13882790c1e 0xf412482e10602) (w 0xd0400a801d005a 0xd61d48376805b 0x19401ec4790271 0x122459f84a7091e))))) (q (q (q (q (w 0x13a01fc303003a 0x189c3558047882e 0xfc3ce8c9302f6 0xdd411780d1018a) (w 0xd40bc830305c2 0x540008539032a 0x4201ac02d0682 0x123c28c803f921a)) (q (w 0xb841ba80d10912 0x65401a895f114e 0x232400a80010a72 0x13e1a0802d0806) (w 0x6541b281e5061d 0x284a032c0010a72 0x194170837501a2 0xd400a801d009e))) (q (q (w 0x5e40f282e0806b 0x540008539032a 0x11e1178046809f 0x1e74649817b009e) (w 0x14e431380350d56 0xd601683410002 0x2cfc253805f0079 0x74307848f0016)) (q (w 0x13e6de8288807b 0xf402fcc9302f6 0x9a43ca86270d56 0x8bc124826d04de) (w 0xe6c000830105c2 0xf60168015006a 0xb8c17d86f700a1 0x257c527803e80a3)))) (q (q (q (w 0xfc253805e807f 0x9bc134860f091e 0x1aac02882e1045e 0xf41cd80550c4e) (w 0x741a0802d006a 0xe94016c0150002 0x965d88024806b 0xd401280910f39)) (q (w 0xb407a80010742 0x13b41278762804b 0x3d4011895f0022 0x100c48386db0f3a) (w 0xe841d280f500aa 0x3162008c02d004a 0x8e03f89fd0736 0x9610283b10591))) (q (q (w 0x90414986211445 0xb82012c01d004a 0x1aac0bd83a9008e 0x288a016c24d0c4e) (w 0xccc35c4035842a 0xb42f58035007b 0x324c20181790e0e 0x14e40ca8341004a)) (q (w 0x8c008824d00c6 0x1ae2016c001002a 0xe942f58cff006a 0x65420181790e0e) (w 0x3d41d08539004a 0x441268063005a 0x9600080150046 0x740a783c705ed))))))) (q (q (q (q (q (q (w 0xb84117804e805b 0x324c0bd87950602 0x429c8063005a 0xd401e85ea806b) (w 0x100c31387070d56 0x9340318341005a 0x440a78025078e 0x7400080150046)) (q (w 0x53c01283c700f6 0x7400a80230022 0x4ea008c35b0002 0x381a00ac0010782) (w 0x57a011c26f04d2 0x964203879d1242 0x162428640258146 0x9cc0af83b512be))) (q (q (w 0xb8407a83a5004a 0x8441df848f0046 0x1fc00a8c8d1952 0x2f341bd82370662) (w 0xd6c2b785390682 0x46000801d0022 0x3bbc1aa811d02d9 0x41416b81fd03ce)) (q (w 0x1a4101829d026e 0x182458d851503a6 0xd6c29c8c350682 0x89c15b82390266) (w 0x44000801d152a 0x1741d482e0802b 0x8e409982bd002a 0x7454a8227056e)))) (q (q (q (w 0x15f200ac0110002 0x5a41aa86410632 0x80c14e810503fa 0x5442e85ff01ba) (w 0x145461a8b1b0ab2 0x1a41ad853903a6 0x4cc037829f0156 0x7411382b70472)) (q (w 0x443d28001152a 0x7a442d86b2802b 0x3d4055806907aa 0x89c15b8239002a) (w 0x40088a95003a 0x80c1a0811a8047 0x54024802316c6 0x7411382b70472))) (q (q (w 0x4ec0008011152a 0x2a5415e8227056e 0x6000801d0022 0xd444af8413149d) (w 0x349c0a7816702c2 0x460de82d90682 0x7dc03b841b0afd 0x23241a88013068a)) (q (w 0x23bc30b87610806 0x17e200ac0830c5e 0x53c00a8165035e 0xb641a08d270106) (w 0x6f4000804d0022 0x1dac0098c5a8023 0x16541a080fe8027 0x400ac14710ce))))) (q (q (q (q (w 0x275a008c011037a 0x1d8433583cb00b6 0x2a443c8401d8c2e 0x293c247801d0f3a) (w 0x59c0b0835112be 0x20c2018907009a 0x4c391401d829e 0x232009c4031192)) (q (w 0x2cc011c57f00ee 0x15d40a7801d0026 0x40de834105b2 0x40de80150022) (w 0x20b44d9878e8023 0xe9c4ec881a8027 0xb8c17f87910f52 0x58416240158682))) (q (q (w 0x59c4af8b16803b 0x1dcc00e87a9058a 0x1d8400a82e1045e 0xd04314874d0c2e) (w 0x761d38012802b 0x206c012cf5d0f15 0x42c3c8801d0afe 0x100c48382e305fe)) (q (w 0x123c3888e2a803b 0x1e7427884891b5e 0x1cec2e0809f049a 0xb6314874d0c2e) (w 0x4e2ee80130cf5 0x122424784c30385 0x27c016824d0f3a 0x8bc06887730026)))) (q (q (q (w 0x5400e82e106ea 0x100c46480110682 0x4e00086290e9a 0x1dcc039807911f1) (w 0x8bc06880071356 0x74170837706ea 0x1d3400980150682 0x4e00880010c52)) (q (w 0x18414481ef0045 0xa0a00acdbd0f2a 0x76314865713ee 0x20643e889b30f09) (w 0xb8c3c8893f09b2 0x943dd402385fe 0xbfc011857f1036 0x23b2011c403120e))) (q (q (w 0x1832012c2c1036e 0x13cc3a085830b22 0xb60848f0102ca 0xb414f801d0f29) (w 0xc8c14f801c805b 0x23244af816b0196 0x5200eca230806 0x195c511801d1426)) (q (w 0x940bc802d0c52 0xdd411780d1018a 0x1d9c01182e106ee 0x400880130682) (w 0x244c2a98dd08023 0x28c44f187f48027 0x561a2804d0f4a 0x6f43d289e30f45)))))) (q (q (q (q (q (w 0x1fec54087ca803b 0x6ac66a40238fea 0x18bc4388022804b 0x944bd40238002) (w 0x20405a80150b2a 0xb8c131886d06ee 0x1cec0118317104a 0x4400086170c4e)) (q (w 0x1ea200ec7a5003a 0x1cec2ca87a3193a 0x9343ca80130c2e 0x43148657003a) (w 0x1bcc15d40138022 0x25ec329840d0466 0xb2c07180e7003e 0x15742af81c70042))) (q (q (w 0x8ac0c289e30d2a 0x18bc43887f512ee 0x6f405a8376803b 0xba40c288931ba6) (w 0x21b417182a10102 0x745528825027a 0x185c39d86c10c4e 0x347a011c62f11de)) (q (w 0x7bc34a806f060a 0x1341e289ad1436 0x8c3ea87cb1966 0x1cec6a3874b0e86) (w 0xa0a011c5f50c2e 0x2092012c2330542 0xe167800304ae 0x23bc4388657004a)))) (q (q (q (w 0x244c3fb862f0c52 0x401187d71052 0x8e00985f50022 0x234c62d885b0f71) (w 0x1182016c001030a 0x1a542af8289067a 0x1fd44bb818513c6 0xa9411d85d8806b)) (q (w 0x940f8828903ea 0x54c0ab802d1ba2 0x4073803502b6 0x21c44778795049a) (w 0x1e9431486570c5e 0x4600980110046 0xa0a009c40b07b1 0x5c2011c2330546))) (q (q (w 0x6fc29986510ac6 0x1a8c16580e3038e 0x1d3431788710bf6 0x18a432b81850046) (w 0x102c1a08384804b 0x8d4196877107ba 0x100c46481bb18ba 0x1c8a016c62f10e2)) (q (w 0x14cc11d856312f6 0x21403b802d0086 0x8c012806f0102 0x1d3432b862f10e2) (w 0xb600081850c52 0x1cc403b82210f1d 0x10ba016c001005a 0x1ca439686ef17f2))))) (q (q (q (q (w 0x241422683670ad2 0x9fc14089890bc2 0x177430b875502fa 0xfe0fa803d81c6) (w 0x17ec36e81490596 0x18bc4778403120e 0xf5a021c6290e9a 0x1e2462e840b0b4e)) (q (w 0x1bc04280771006 0x4016882d0086 0x44c3cc402d8b52 0x204314874d0596) (w 0x195c0538287004a 0x2022021c1850c52 0xcc403780850026 0x6e44ca87310f1e))) (q (q (w 0x21c402187fb07f6 0x28c43fa40138c5e 0x40168013105a 0x167401c89788027) (w 0x1a8c4a788d107fe 0x17c41d18ac0805b 0x3041e1825f1442 0x61c00c86948073)) (q (w 0x17ec0a4803b0072 0x17043b08403120e 0x21c429f86290e9a 0x6630b87550c5e) (w 0x1f4c12f8de91441 0x347c11a83c30ca6 0x64037808100fa 0x19ec2e0853f0182)))) (q (q (q (w 0x1f541fb8cb30fb2 0x1d54438874d0026 0x430b862f0c52 0x6ac6e840398022) (w 0x15042b68361067e 0xe1201dc185132a 0x10e1ee8d0b0816 0x14cc01d404787b2)) (q (w 0xb64bd802c8077 0xa2405e825d142a 0xd840d48633050e 0x1f42998eb50d2a) (w 0x6143988081010a 0x18bc43885f50b52 0x1e8c00086290cae 0x64201cc0110072))) (q (q (w 0xe43ca40498816 0x29c50a856c8073 0x1cb45e385a90a66 0xa2411d87311c66) (w 0x1e540738185050e 0x195c3178871049a 0x443d180010c52 0x25a43d440118072)) (q (w 0xe60c2862f10e2 0x158c11d80810059 0x20c41678773004a 0x18bc438825b0072) (w 0xd42012c6290e9a 0x20c07f83731c72 0x23bc41d87890682 0x2c5c26585950c5e)))))))) (q (q (q (q (q (w 0xb630b87611052 0xd0470a87651031 0x6fc0e381710c9a 0x20b42ca88b7005a) (w 0x241c12d80251052 0x9630b873b0806 0x1cc434a889b1db5 0x2a405887a3030a)) (q (w 0x9601283c7033e 0x82016c361003d 0x742af8719003e 0x71c314874d0e6a) (w 0x18bc4388eb506c2 0x1e9400ec1850d2a 0x740f84015802a 0x760c2862f11de))) (q (q (w 0x17d400e80030fed 0x23bc12d8185002a 0xba2001c62f10e2 0x1fd45528dd7054e) (w 0x1b0401280031052 0x2342001c6170e76 0x7bc19883dd1c8a 0x21c44b48a5b110a)) (q (w 0x1e5200ac06f0c5e 0xe00880010006 0x7ca00ec1850e45 0x4c200fc62f11de) (w 0x1cbc01d402181be 0x20404286530dc2 0x17d40c285a90042 0x21c400e8731006e)))) (q (q (q (w 0x1e8c31486570c5e 0x4e00180130002 0x1bc64780490efd 0x6fc165817e804b) (w 0x7c0fa85fb038e 0x18a43a6862f11de 0x347c02489fe803f 0x7c317887100de)) (q (w 0xc00987d504b6 0x2da001c0110002 0x8841da834100d6 0x25ea009c24d029e) (w 0x204012801f854a 0x743988dd10042 0x2ad43d180a1030a 0x195c3178871049a))) (q (q (w 0x1bec00980010c52 0x1e54008825b0806 0x1da417040138006 0x724091402585f6) (w 0x5dc01281bd03a2 0x20400f8034804b 0x96c0738dd10042 0x18a432b862f10e2)) (q (w 0x53c031824d004a 0x1cc400e81850022 0x4c00187950f46 0xe00987a50002) (w 0x4603b81130f1d 0x61475a802d0d29 0xce431788710f46 0x241c0a4807d0c66))))) (q (q (q (q (w 0x400180f50806 0x15c3af401d8f2a 0x1cb40b78170803f 0x18cc36d87468043) (w 0x562012c627111e 0x7e000801f18b2 0x1e7200bc01703e9 0x3a54607402d8082)) (q (w 0x1b44719842b167a 0xa8437d873b0042 0x2a942018617054a 0x865188081104a) (w 0x1e940e1819d0f3d 0x1b743ce81490682 0x3b6c3cd8403120e 0xfc3fd40358002))) (q (q (w 0xde06f862711fe 0x23fc00080170bf5 0x123c46f40178c4e 0x27544138383149e) (w 0xaa44bd4039903e 0xf42f081f70046 0xd040d780390bba 0xdc10e813f0ab2)) (q (w 0x1d54355853b002e 0x5240d385a90c2e 0x37431388ff0002 0x1e742fd80e301be) (w 0x14e420189070dba 0x5c01f8808802f 0x17ec36e814901be 0x23fc20189070a76)))) (q (w 0x14e40d385a90c4e 0x7401a8edb0002 0x7c01640178002 0x15c01440238a72) (w 0xa6037801d002e 0x41dd80210f31 0x14ec014879d0f4a 0x8600e80170046))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,126456052269171),(6,74961665939354409436602438),(7,14698537099),(8,614061783213343159358377287686),(9,1085493966248558707),(10,512543750513450876683287912463),(11,927841586514419744),(12,20106926480518218662867466502048841742),(13,1121528813870129312),(14,126456051949600),(15,72544072590571531473961075),(16,8855301946572316008480),(17,594281041960837041659964555278),(18,8523328085245695361050),(19,117661637206151),(21,136903090692231),(23,62871522038245865408266374),(25,127008090284239),(32,47832447057934),(33,7140004933478492382812997981175823),(34,8892344073304822784157),(35,58490920415055204805480729032444215311),(37,8523350638984000815243),(41,1117015866782564441),(43,1121523315238363278),(49,1761313),(52,1581239),(54,63228898762790),(57,916150590515741776064360628240),(58,119854485659727),(71,4464621029226963197985),(85,1499200),(119,47834259308566),(128,1035920284480225327),(135,544751652661609759083127242892),(136,10537361547),(137,36572404331758890657112070),(148,1040455223410811022),(149,1035928528602734689),(159,8560329705972183662639),(162,136354005983347),(164,157232310468622),(166,8486326530504804843567),(168,616562149685185467163607777313),(170,8523413684433464639535),(197,9187564044321865908271),(198,846771298080284719),(203,8486331036855090610223),(204,8523413695980551921847),(208,1035946124077326383),(211,9187564043226314096687),(218,614091105568197133307443945629),(220,35737282281489),(231,1013431426891251745),(238,157240296472590),(239,68009751716821545016410145),(244,15033958433),(246,131954281717807),(255,69823804979453883109933103),(256,11476746287),(259,103367400765086945106993167),(268,36574175493933736453931048),(271,103372345069028722682322966),(275,136901547188390),(277,1035933475129811008),(280,9150621011631817146488),(282,9150670554529072275598),(289,12282405043),(290,968387731620216967),(291,66528171851864),(294,704545),(297,34759975013195857113907229),(306,1085491219147260046),(329,1121520016166486049),(332,34760011924706101771321366),(346,41210611668883499845170837058562293792),(359,1080990362124550243),(360,69823103471688896651460630),(363,1548467),(372,111225603132086411713814585),(373,109416273042152204662292544),(380,1441237650249359392),(383,12953559197),(387,614090803558139193378997846158),(388,2332729673507765141262236626575370),(416,219),(429,114),(440,118210788769938),(457,846777897297723539),(467,66528171925564),(470,1013424829016571937),(471,130307229155533),(474,15033565217),(476,1693419988063158360),(481,1992482575180009390086),(482,35737282281486),(483,136902151151776),(484,100617327558790),(495,12885360672),(508,50029926727699),(513,428),(594,554663031952743786334015193110),(607,1558295504352788506),(615,12415672352),(641,856757874586225719177231654945),(651,544998783407841367),(657,63779258458189),(668,1859699),(676,1085495067505451150),(679,2332729673507765141262236626665482),(703,1080943082922696719),(713,1085491219147604110),(745,132506185113633),(755,12987052816778924843040),(765,2147663886),(779,413),(784,1121520016166494365),(787,432),(788,420),(789,416),(793,2147696662),(802,213856219643910),(827,213310893555784),(848,9150666047630171045977),(851,75264487744095128156168307),(852,63779392733266),(858,648584874647511056),(865,1121523313761656947),(869,3547457),(893,3514711),(897,27506272499037494252404765),(899,3514715),(908,43435071758368),(914,3449191),(929,3416427),(934,3449203),(943,74962256293718162583183475),(952,9150670554527931400392),(953,111834788980404120722473010),(994,284757040223115861970487869462),(1012,8302016736099458162803),(1042,4362534944),(1047,1585320401255989280),(1049,1117024664419754081),(1058,9150621011627119288416),(1061,8043748803868984664179),(1069,136904298438801),(1070,12886179873),(1074,1441214007527866397),(1081,517964540790104090),(1082,130872972157190267245690894),(1084,9150666051479267770566),(1095,3547423),(1100,74961887183172657987985472),(1111,1013423728900579470),(1115,1657391190910009385),(1123,1085491219751624864),(1124,3514721),(1138,1745010702),(1147,126458401448087),(1154,63779392602162),(1155,3514655),(1180,1013423729370775712),(1187,136351656189984),(1196,9150593986729276547159),(1204,13208413755560453529638),(1218,1666398390298755122),(1224,517963990832963606),(1233,1085491220020134095),(1235,1013428677307007133),(1238,24696987728),(1240,522480784801194034),(1250,9150670557827942711496),(1251,123709622509772),(1295,132506722214096),(1297,10470162465),(1356,981899081869263046),(1362,62126769537056),(1370,12886081569),(1385,106114953052305),(1387,1013427028039540881),(1388,24696987752),(1398,30830486416546749686562822),(1402,190221619183645),(1417,1013423728565035150),(1419,1711434386572714076),(1424,1085491220020101280),(1438,1540294300318351379),(1468,1044962122311327951),(1492,1040455772629557383),(1527,74962293182698311858643142),(1530,1441218405574549536),(1533,123709890822301),(1542,1013430876330262673),(1555,12765664862997775466522),(1567,1040455773166624934),(1575,12765664863547799822362),(1580,127008760782983),(1581,8486511180284925698087),(1588,1049465171377447046),(1590,1035947225669755014),(1594,190221619183627),(1634,123705796304985),(1642,202317723697256),(1644,132506655137993),(1672,981898531710288010),(1689,101167351849095),(1692,199019188731946),(1751,1035951067315855456),(1771,1441214007528063008),(1798,1013428677307007121),(1819,1085491220019650705),(1853,1080983767806246939),(1870,3579087224651779645480),(1883,111829881506892948152139803),(1911,56826155070416369027793036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x25641af83f915d9 0xa63ce84a5001a 0xb630b873b15b1 0x206c58987c51045) (w 0x15641a0802d0afe 0xeec29d86c3027e 0x135433b403580de 0x2c5c2b285230c8a)) (q (w 0x1e3c35a87850476 0xd040148b1300e6 0x1f41dd853b005a 0x1d3430b87610102) (w 0x50c03b80350c52 0x7c3ce806f004a 0x5c01080230a72 0xb42016c001003a))) (q (q (w 0x15fc58988230d42 0x1e740a18035005a 0x1bc29c801f004a 0x5c00080210046) (w 0x58c3d7401f803a 0x1fc43bf84270e06 0x164c132837d128e 0x2de40d881fe8043)) (q (w 0xeec0144023987e 0x20403e879d01ce 0x1bc03b83410042 0x7c0d3853b0bf6) (w 0x14e4011879d01ce 0x86000801d002e 0x1bc03b8331008d 0x185c2fd800d0e26)))) (q (q (q (w 0x8c3ce80e7034e 0x94c3c240258a72 0x164c589877906fa 0x114020806f00ee) (w 0x1e740108341004a 0x400f85390046 0x5e3ca801d002e 0xba42b38e9d0bcd)) (q (w 0x375c5528cd507e2 0x1b2c20188c9135a 0x165430b873b0c4e 0x7e0558016803b) (w 0x21d2010c7190f35 0x2aa011c88f03ba 0x8600080170042 0x261200cc0190d51))) (q (q (w 0x20408980bf017a 0x18a43a686330bf6 0x2e405d8904804b 0x177429980188053) (w 0x208c184881a8033 0x8bc75b87f0805b 0x52406e814d0682 0x100c48380690bf6)) (q (w 0x201ac6290e9a 0x3841fc4037878a 0x20941748aa48073 0xee30b873b0bea) (w 0x109c42d8af50f75 0x1e2c408881b005a 0x1f402b83410076 0x40dc803700de))))) (q (q (q (q (w 0x14ec20187070776 0x1dc0218548806f 0x15bc1a0802300de 0x23243138001006e) (w 0x7c00b80210806 0x4040ba86a6806f 0x4412829f044e 0x8c000403b8056)) (q (w 0x133c11340238c4e 0x1dc02185490316 0xec1a0802300de 0x100c464801f006e) (w 0x5c010802b0002 0x1a41e287988047 0x50c613402b8002 0xf5c198837d01de))) (q (q (w 0x1dfc2138409115e 0xeec3f787f1056a 0xde03784030e0e 0x177401280290225) (w 0x129201dc081102a 0xf2414b805301ba 0x7440b403d8a76 0x50c3118872803b)) (q (w 0xcac43c833101de 0x1d3403989b10096 0x109c037875f0c52 0xfc01c83c2807f) (w 0xa7c131803d003a 0x9f40168825154a 0xec040807d0776 0xac1a08077006e)))) (q (q (q (w 0x1d7c034853b1752 0xe4a00ec0010a72 0xb6000800b0402 0xb40258ad705f1) (w 0x98c17183c300e6 0x9f44128aa5053e 0x2cf4040807d0d96 0x1bc00e83070662)) (q (w 0xdc01d84030df6 0x18a43a6834100ee 0x189c29d8ba90056 0x429c875f00d2) (w 0xb40898830805b 0x741838331167a 0x1dc1a080370076 0x1bec015806f0102))) (q (q (w 0x14ec29c875f0806 0x5c01080690002 0x7bc01a401d8046 0x8ac4b482eb1a72) (w 0x1a43fd87f50fee 0x18ac3a186290e4a 0x36bc00a83c48057 0x564108823104e)) (q (w 0x10240b18059005d 0x1ad401483f8805b 0xb4008878f0f0a 0x20400588650f22) (w 0x68436583c500de 0xac00a87e90372 0x189c1a080011066 0x5341178772805f)))))) (q (q (q (q (q (w 0xb473d863301ba 0xbc3c5800b0116 0xac0dc80150fd2 0x4314874d0342) (w 0x632015c3411066 0x2c0a6819702e6 0x3bba016c0010792 0x40b1805903da)) (q (w 0x1e12004c1110012 0x4604080110072 0x1e4400880090059 0xec14f82e310ca) (w 0x1b2c1e28825154a 0x1a441980150372 0x431383410056 0x206c16785168013))) (q (q (w 0x7c00488311022 0x8c00e83410056 0xdc2004c0170042 0x9c0758007069e) (w 0x1e00b80210012 0x26413882f103d 0x38407281130789 0xee43fd4011804a)) (q (w 0xcc2478246802b 0x1e3c0548938803b 0x240dc8129138e 0x123c2ac8015003a) (w 0xd34019819916f2 0x232429c80690002 0x2630b87550806 0x1f142a781430789)))) (q (q (q (w 0x1c1c2138c75104e 0x38da00ac81f0806 0x1efc00a8cd917f6 0x6e4213878f15ea) (w 0x14ec0008815103e 0x1e7200ac4030e0e 0x2ac1a080150022 0x5c1dd80010012)) (q (w 0x2601080070046 0x914699829f07bd 0x684034800f0016 0x1a444c87f2801f) (w 0xa41e185c08023 0x2fd42ee80250102 0x4ac6d788210032 0x2c01880110462))) (q (q (w 0x1d3431386cb04fa 0x43a008c1a10c52 0x90c16b808b01b6 0x23dc07a814d0016) (w 0xedc1d781491642 0x2714037832d0766 0x8d43f4877117de 0x3c4258011080e)) (q (w 0x1c03480010342 0x8c0048403120e 0x2032005c0170042 0x4ac6d788170a2e) (w 0x268a007c0270462 0x2fbc6348c6d143e 0x9c1a0800f080e 0x5c00380090016))))) (q (q (q (q (w 0xed2003c0230042 0x260a783c715a6 0x932005c85d000d 0x1e6c003834100ea) (w 0x460f48006801f 0xf6a00ac21b0011 0x239425f806f06fa 0x86200bc4030e0e)) (q (w 0x1b0c00440198626 0x1462c8d108013 0xcc429c815510f2 0x24034800f001a) (w 0x4003834100c6 0xeb40ef40058022 0x1c126800f0662 0xe7c45b80188013))) (q (q (w 0x26b42ca8b17074e 0x1cec40d87f1103e 0x2a62006c6170ec2 0x2443c83290802) (w 0xa4c1a08539001a 0x26003800f000a 0x53c1e38ad302a1 0x87c7068a22801b)) (q (w 0x53c3618621001a 0x1a43ca80e7001e 0x5a006c007049a 0x109c07d80ef0662) (w 0x1a43ca80e70f3e 0x5141914017849a 0x5c3c882ff134e 0x53c20186fb001a)))) (q (q (q (w 0x24002800f0682 0x132c6064005800e 0x53c4d3848f0a06 0x93420187070df6) (w 0x44005879f156a 0x261a08007001e 0x207a005c0150769 0x206440d8817011e)) (q (w 0x211462d806c801b 0x264410386a11042 0x100c37d800b001a 0x1e5407388e500c6) (w 0x313a005c24d00d2 0x2c3cf8991198a 0x1e5400180e701ea 0x100c383800900d2))) (q (q (w 0x53c0008341000a 0x6d2000c007049a 0xe0a780630036 0xa6400180f50025) (w 0x132c0e78a230f3e 0x88429580e7091e 0x174c3ca8407118e 0x3c000800900d2)) (w 0xd6c003824d029e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  intro h12 h31 h55 h59 h61 h76 h79 h88 h95 h117 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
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
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4105,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1181 u95 95) u119 119),Z2042,(R Z3093 u59 59)⟩,⟨(R u15 Z317 15),Z1355,Z2205,Z3495⟩,⟨(R u15 Z630 15),Z1532,(R u63 (R u15 Z2392 15) 63),Z3733⟩,⟨Z926,(R u53 Z1860 53),(R Z2695 u114 114),Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 Z1228 88),Z2065,(R u62 Z3195 62)⟩,⟨Z353,Z1395,Z2250,Z3560⟩,⟨(R Z670 u79 79),(R u88 Z1649 88),Z2474,Z3774⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),(R u62 Z2768 62),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1260 u17 17),(R Z2111 u97 97),(R u63 Z3273 63)⟩,⟨(R u1 Z426 1),Z1438,Z2307,Z3614⟩,⟨(R u15 Z729 15),(R Z1769 u33 33),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R u53 Z1032 53),Z1969,(R (R Z2934 u59 59) u61 61),Z4017⟩⟩,⟨⟨Z283,(R u18 Z1297 18),(R u98 Z2154 98),Z3352⟩,⟨(R u15 Z525 15),(R Z1494 u95 95),(R u62 Z2348 62),Z3651⟩,⟨Z817,(R u34 Z1802 34),Z2655,Z3873⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2014,Z2969,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1213 88),Z2046,Z3117⟩,⟨Z329,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨(R u15 Z634 15),(R Z1549 u126 126),(R u63 Z2399 63),Z3741⟩,⟨Z937,(R u53 Z1872 53),(R u53 Z2706 53),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 Z1232 88),Z2077,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u88 Z387 88),Z1403,Z2257,Z3577⟩,⟨Z680,(R u98 Z1735 98),(R (R Z2484 u111 111) u128 128),Z3793⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),Z2859,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z231 65),Z1267,(R Z2116 u97 97),Z3319⟩,⟨(R u65 Z446 65),Z1447,(R Z2324 u111 111),Z3618⟩,⟨(R (R u15 Z748 15) u31 31),Z1780,Z2624,Z3833⟩,⟨(R u53 Z1043 53),(R Z1983 u55 55),(R u125 Z2944 125),Z4034⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),(R u98 Z2161 98),Z3399⟩,⟨Z554,(R u62 Z1504 62),Z2359,Z3684⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z1814 34),(R Z2670 u50 50),Z3880⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2020,(R Z2989 u50 50),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1217 88),Z2054,(R Z3121 u123 123)⟩,⟨Z336,Z1381,Z2224,Z3536⟩,⟨Z652,Z1606,Z2446,Z3756⟩,⟨Z950,Z1893,(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,Z1236,(R Z2088 u33 33),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u88 Z399 88),(R Z1418 u12 12),(R Z2273 u76 76),Z3586⟩,⟨Z718,Z1746,Z2488,Z3801⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z2884 u24 24) u55 55),Z3949⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u81 81),(R u34 Z2125 34),Z3325⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u62 Z2332 62),Z3633⟩,⟨(R u15 Z779 15),Z1791,(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨Z1063,Z1997,(R u125 Z2955 125),Z4040⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1325 82),Z2174,Z3462⟩,⟨(R (R Z561 u76 76) u79 79),(R u62 Z1513 62),Z2370,Z3703⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2679,Z3884⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2028,(R (R Z3016 u114 114) u126 126),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1224 88),Z2059,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z348 u79 79),(R Z1391 u123 123),Z2231,Z3542⟩,⟨Z664,(R (R Z1630 u24 24) u31 31),Z2458,Z3762⟩,⟨Z961,(R u34 Z1906 34),(R u53 Z2757 53),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2094,(R u63 Z3269 63)⟩,⟨(R u1 Z420 1),Z1425,(R Z2297 u61 61),Z3595⟩,⟨Z722,Z1764,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3823⟩,⟨(R u82 Z1011 82),Z1955,Z2921,Z3955⟩⟩,⟨⟨Z275,(R Z1287 u81 81),(R u98 Z2145 98),Z3335⟩,⟨Z504,(R u125 Z1482 125),(R u62 Z2339 62),Z3641⟩,⟨(R u15 Z786 15),(R Z1796 u97 97),Z2647,Z3861⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123),Z4048⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1332 82),(R Z2195 u59 59),Z3467⟩,⟨(R u15 Z621 15),Z1521,(R Z2380 u126 126),Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2690,Z3896⟩,⟨(R u88 Z1156 88),Z2034,Z3086,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4108,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u88 Z1210 88),Z2043,(R Z3094 u59 59)⟩,⟨(R u15 Z318 15),(R (R Z1363 u31 31) u59 59),Z2211,Z3496⟩,⟨(R u15 Z631 15),Z1534,(R u63 Z2394 63),Z3735⟩,⟨Z934,(R u53 Z1866 53),(R Z2696 u114 114),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1229 88),Z2067,(R u62 Z3196 62)⟩,⟨(R Z377 u24 24),Z1398,Z2252,Z3561⟩,⟨Z671,(R (R Z1655 u95 95) u128 128),Z2476,Z3784⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),Z2795,(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z225 65),Z1262,(R Z2112 u97 97),(R u63 Z3274 63)⟩,⟨(R u65 Z437 65),(R Z1441 u76 76),(R u125 Z2308 125),Z3615⟩,⟨(R u15 Z735 15),Z1777,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨Z1037,Z1971,(R (R Z2935 u59 59) u61 61),Z4022⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u98 Z2157 98),Z3380⟩,⟨(R u15 Z529 15),Z1500,Z2351,Z3670⟩,⟨Z818,(R u34 Z1810 34),Z2656,Z3874⟩,⟨(R u82 Z1107 82),Z2016,(R u62 Z2971 62),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u88 Z1214 88),Z2047,(R (R Z3118 u123 123) u128 128)⟩,⟨Z330,Z1369,(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨Z643,(R Z1550 u126 126),(R u63 (R u15 Z2401 15) 63),Z3745⟩,⟨(R Z940 u17 17),(R Z1874 u33 33),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,(R u88 Z1233 88),Z2080,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u88 Z389 88),Z1407,Z2261,Z3579⟩,⟨Z681,(R u98 Z1736 98),(R (R Z2485 u111 111) u128 128),Z3794⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R Z2880 u55 55),Z3944⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2117,Z3321⟩,⟨(R u65 Z447 65),Z1455,Z2329,Z3619⟩,⟨(R (R u15 Z749 15) u31 31),Z1781,Z2630,Z3835⟩,⟨(R Z1044 u17 17),(R Z1984 u55 55),(R u125 Z2945 125),Z4035⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),(R u98 Z2163 98),Z3445⟩,⟨Z558,(R u62 Z1507 62),Z2362,Z3686⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1826 98),(R Z2671 u50 50),Z3881⟩,⟨(R u82 Z1119 82),Z2021,Z2994,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 Z1218 88),Z2055,(R (R Z3122 u123 123) u128 128)⟩,⟨Z342,(R Z1388 u95 95),Z2226,Z3538⟩,⟨Z653,Z1618,Z2448,Z3758⟩,⟨Z951,(R (R Z1901 u97 97) u117 117),Z2753,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4165,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1239,(R Z2089 u33 33),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z401,(R Z1420 u12 12),Z2276,Z3589⟩,⟨Z719,Z1751,(R u53 Z2499 53),Z3803⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1948 98),(R u88 Z2904 88),Z3950⟩⟩,⟨⟨(R u65 Z239 65),(R Z1283 u81 81),(R u34 Z2128 34),Z3327⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),Z2333,Z3635⟩,⟨(R u15 Z780 15),Z1792,(R Z2644 u123 123),Z3854⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125),Z4041⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1328 82),Z2185,Z3463⟩,⟨(R (R Z563 u76 76) u79 79),(R u62 Z1515 62),(R Z2376 u126 126),Z3706⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2680,Z3885⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2029,(R (R Z3017 u114 114) u126 126),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 Z1225 88),Z2060,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R Z350 u79 79),(R (R Z1392 u95 95) u123 123),Z2235,Z3543⟩,⟨(R Z666 u79 79),(R (R Z1631 u24 24) u31 31),Z2459,Z3763⟩,⟨Z962,(R u34 Z1910 34),(R u62 (R u53 Z2761 53) 62),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2102,(R u63 Z3270 63)⟩,⟨(R u1 Z421 1),Z1427,(R Z2299 u61 61),Z3596⟩,⟨Z723,Z1765,Z2594,Z3826⟩,⟨(R u82 Z1012 82),Z1958,Z2922,Z3957⟩⟩,⟨⟨Z277,Z1288,(R u98 Z2148 98),Z3337⟩,⟨(R (R Z509 u66 66) u76 76),(R u125 Z1491 125),(R u62 Z2341 62),Z3642⟩,⟨(R u15 Z787 15),Z1799,Z2652,Z3862⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z2965,Z4050⟩⟩,⟨⟨Z310,Z1337,(R Z2196 u59 59),Z3488⟩,⟨(R u15 Z622 15),Z1527,(R u63 Z2385 63),Z3722⟩,⟨Z917,(R u98 Z1841 98),Z2691,Z3901⟩,⟨(R u88 Z1158 88),Z2039,Z3087,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1211 88),Z2044,(R Z3096 u59 59)⟩,⟨(R u15 Z320 15),(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨(R u15 Z632 15),Z1538,(R u63 Z2396 63),Z3738⟩,⟨Z935,Z1867,(R Z2697 u114 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1230 88),Z2070,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R Z378 u24 24),Z1399,Z2254,Z3572⟩,⟨Z674,(R u34 Z1720 34),Z2479,Z3787⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R (R Z2801 u114 114) u117 117) u126 126),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z226 65),Z1264,(R Z2114 u97 97),Z3317⟩,⟨(R u65 Z440 65),(R Z1444 u76 76),(R u125 Z2310 125),Z3616⟩,⟨(R (R u15 Z745 15) u31 31),Z1778,(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨(R u53 Z1038 53),(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61),Z4030⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u98 Z2158 98),Z3385⟩,⟨(R u15 Z530 15),Z1501,Z2356,Z3680⟩,⟨Z819,(R u34 Z1811 34),Z2664,Z3875⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2017,(R u62 Z2977 62),Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u88 Z1215 88),Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨Z332,Z1370,(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z650,(R Z1551 u126 126),(R u63 (R u15 Z2402 15) 63),Z3747⟩,⟨(R Z941 u17 17),Z1880,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4156,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u88 Z1234 88),Z2083,(R u63 Z3235 63)⟩,⟨(R u88 Z395 88),Z1412,Z2266,Z3581⟩,⟨Z694,(R u98 Z1739 98),(R (R Z2486 u111 111) u128 128),Z3799⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1942 98),(R (R Z2881 u24 24) u55 55),Z3945⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R u34 Z2119 34),Z3323⟩,⟨(R u65 Z449 65),Z1464,Z2330,Z3620⟩,⟨(R (R u15 Z750 15) u31 31),Z1789,Z2636,Z3837⟩,⟨Z1051,Z1985,Z2947,Z4038⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1322 82),Z2166,Z3452⟩,⟨(R (R Z559 u76 76) u79 79),(R u62 Z1509 62),Z2364,Z3691⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1827 98),(R Z2673 u50 50),Z3882⟩,⟨Z1129,Z2025,Z2995,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 Z1222 88),Z2057,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z345,(R (R Z1389 u95 95) u123 123),Z2228,Z3539⟩,⟨Z654,(R (R Z1628 u24 24) u31 31),Z2453,Z3759⟩,⟨Z952,(R (R Z1903 u97 97) u117 117),(R u62 (R u53 Z2755 53) 62),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2091,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z406,Z1421,Z2285,Z3591⟩,⟨Z720,Z1754,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩,⟨⟨Z244,(R Z1285 u81 81),(R u34 Z2131 34),Z3328⟩,⟨Z459,(R (R Z1473 u31 31) u61 61),(R u62 Z2335 62),Z3637⟩,⟨(R u15 Z781 15),(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2006 u111 111),(R u125 Z2957 125),Z4044⟩⟩,⟨⟨Z307,(R u82 Z1329 82),(R Z2191 u59 59),Z3464⟩,⟨Z618,(R u62 Z1516 62),(R Z2378 u126 126),Z3716⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2681,Z3886⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2031,Z3071,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 Z1226 88),Z2063,(R u62 Z3192 62)⟩,⟨(R Z351 u79 79),(R (R Z1393 u95 95) u123 123),Z2240,Z3553⟩,⟨(R Z667 u79 79),(R u88 Z1643 88),Z2460,Z3764⟩,⟨Z963,(R u34 Z1911 34),(R u62 (R u53 Z2762 53) 62),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1256 u17 17),Z2103,(R u63 Z3271 63)⟩,⟨(R u1 Z423 1),Z1429,(R Z2300 u61 61),Z3601⟩,⟨(R u15 Z725 15),Z1766,Z2598,Z3827⟩,⟨Z1023,Z1962,Z2932,Z3958⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R u98 Z2151 98),Z3339⟩,⟨Z512,(R u125 Z1492 125),(R u62 Z2343 62),Z3644⟩,⟨Z791,(R u34 Z1800 34),Z2653,Z3866⟩,⟨(R u18 Z1083 18),Z2011,(R u62 Z2966 62),Z4053⟩⟩,⟨⟨(R u15 Z314 15),Z1341,Z2198,Z3489⟩,⟨Z624,Z1528,(R u63 Z2388 63),Z3724⟩,⟨Z922,Z1852,Z2693,Z3902⟩,⟨(R u88 Z1161 88),Z2040,Z3091,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1212 88),Z2045,Z3111⟩,⟨Z323,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3500⟩,⟨(R u15 Z633 15),Z1540,(R u63 (R u15 Z2398 15) 63),Z3739⟩,⟨Z936,(R u53 Z1868 53),(R Z2699 u114 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 Z1231 88),Z2076,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z381,Z1401,Z2255,Z3575⟩,⟨Z675,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2482 u111 111) u128 128),Z3789⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R Z2115 u97 97),Z3318⟩,⟨(R u65 Z443 65),(R Z1446 u76 76),(R u125 Z2319 125),Z3617⟩,⟨(R (R u15 Z747 15) u31 31),Z1779,Z2623,Z3832⟩,⟨(R u53 Z1039 53),(R Z1982 u55 55),(R u125 Z2943 125),Z4032⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1306 18),(R u98 Z2160 98),Z3397⟩,⟨(R u15 Z531 15),Z1502,Z2357,Z3682⟩,⟨Z823,(R u34 Z1813 34),Z2665,Z3876⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2019,(R u62 Z2978 62),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u88 Z1216 88),Z2052,(R (R Z3120 u123 123) u128 128)⟩,⟨Z333,Z1375,Z2223,Z3524⟩,⟨Z651,(R Z1552 u126 126),Z2435,Z3749⟩,⟨Z948,Z1882,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4162,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1235,(R Z2086 u33 33),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u88 Z398 88),(R Z1415 u12 12),(R Z2271 u76 76),Z3582⟩,⟨Z699,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2487 u128 128),Z3800⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R (R Z2883 u24 24) u55 55),Z3946⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R u34 Z2122 34),Z3324⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2331,Z3632⟩,⟨Z777,Z1790,(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨Z1052,Z1991,Z2948,Z4039⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2170,Z3460⟩,⟨(R (R Z560 u76 76) u79 79),(R u62 Z1510 62),Z2368,Z3697⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2678,Z3883⟩,⟨Z1141,Z2026,Z3007,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1223 88),Z2058,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z347 u79 79),(R (R Z1390 u95 95) u123 123),Z2229,Z3540⟩,⟨Z663,(R Z1629 u31 31),Z2456,Z3760⟩,⟨Z960,Z1905,(R u53 Z2756 53),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z206 1),Z1247,Z2093,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u1 Z417 1),Z1424,Z2294,Z3594⟩,⟨Z721,Z1763,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3809⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 Z1950 98),Z2912,Z3952⟩⟩,⟨⟨(R Z272 u2 2),(R Z1286 u81 81),(R u34 Z2134 34),Z3333⟩,⟨Z491,(R u125 Z1480 125),(R u62 Z2337 62),Z3639⟩,⟨(R u15 Z785 15),(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z2008 u111 111) u119 119),Z2958,Z4046⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1331 82),(R Z2193 u59 59),Z3465⟩,⟨(R u15 Z620 15),(R u62 Z1520 62),(R Z2379 u126 126),Z3718⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2682,(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2033,Z3085,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1227 88),Z2064,(R u62 Z3194 62)⟩,⟨(R Z352 u79 79),Z1394,(R Z2247 u12 12),Z3559⟩,⟨(R Z668 u79 79),(R u88 Z1646 88),Z2472,Z3773⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),(R u62 Z2767 62),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1259 u17 17),Z2106,(R u63 Z3272 63)⟩,⟨(R u1 Z424 1),Z1433,(R Z2302 u61 61),Z3613⟩,⟨(R u15 Z726 15),(R Z1768 u33 33),(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R u53 Z1027 53),Z1965,(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z282,(R u18 Z1293 18),(R u98 Z2152 98),Z3341⟩,⟨(R u15 Z524 15),(R u125 Z1493 125),(R u62 Z2345 62),Z3649⟩,⟨Z793,(R u34 Z1801 34),Z2654,Z3868⟩,⟨(R u18 Z1094 18),Z2013,Z2968,Z4054⟩⟩,⟨⟨(R u15 Z315 15),Z1349,Z2200,Z3491⟩,⟨Z628,Z1529,(R u63 Z2390 63),Z3726⟩,⟨Z924,Z1854,(R Z2694 u114 114),Z3903⟩,⟨Z1167,Z2041,(R Z3092 u59 59),Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
