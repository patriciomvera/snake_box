import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2523274 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1245208) (lf 90119) (lf 90119)) (lf 132503030849709) (lf 63227757748243) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 136353267253326) (lf 5570256915) (lf 5570256915)) (lf 100617260679318) (lf 53332287332377) (lf 68727329235005)) (node (lf 32437539397643) (lf 14228750536) (lf 139103322218653) (lf 3506487)) (node (lf 3825541159) (lf 5436448843) (lf 1080992019110232232) (lf 3506539))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 1089990970819895442) (lf 68727597867093)) (node (node (lf 117110136316053) (lf 138553095848026) (lf 117110136316053) (lf 117110136316053)) (lf 833265998702641304) (lf 136903762026649) (lf 210015311609918)) (node (lf 1286173) (lf 118211393151111) (lf 70925010313297) (lf 3293509)) (node (lf 1400875) (lf 1695823) (lf 15772246187) (lf 3473779))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (lf 7852171315) (lf 16443416725) (lf 2039929)) (node (node (lf 10268893319) (lf 136355548954736) (lf 10268893319) (lf 10268893319)) (lf 102816351084699) (lf 121510733439131) (lf 3449251)) (node (lf 1843345) (lf 14564270279) (lf 16242262243) (lf 3490135)) (node (lf 1053937981860438154) (lf 62127843434513) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 5301739531) (lf 1753174) (lf 5301739531) (lf 5301739531)) (lf 31339772796951) (lf 119311441649815) (lf 1121530463204868280)) (node (lf 48932092846103) (lf 139100906021021) (lf 68725987057749) (lf 3162407)) (node (lf 56628003266567) (lf 12175256455500821782538) (lf 66528037642343) (lf 3539297)) (node (lf 3288719399) (lf 123709085556881) (lf 132507057856689) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 123155503644696) (lf 1204363) (lf 1204363)) (lf 132503030833297) (lf 120410953392339) (lf 134706483716307)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 103972048137830297449857048) (lf 14020102025498824769596)) (node (lf 10404224881745549475850) (lf 56630687899719) (lf 8265136760400524181660) (lf 3359035)) (node (lf 7046897705) (lf 7315529805) (lf 59930565173323) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 133051376877596) (lf 40133852274697) (lf 40133852274697)) (lf 11289920813158069854226) (lf 7852433491) (lf 13724936103172250435636)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 1116994424494424216) (lf 8265118743802991411352) (lf 8658034801)) (node (lf 10478164980977407000588) (lf 963883583378350214) (lf 12987084341976450662480) (lf 3359055)) (node (lf 58827026554891) (lf 114363102478534) (lf 62129722712141) (lf 3228021))) (node (node (node (lf 13624500363) (lf 1523770) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 48934106587159) (lf 13872528070710125199448)) (node (node (lf 118207768879239) (lf 138555109113976) (lf 118207768879239) (lf 118207768879239)) (lf 846779546229620890) (lf 120410684874907) (lf 3383707)) (node (lf 123155772539024) (lf 15638077641) (lf 1612345848116297798) (lf 3391835)) (node (lf 7315234859) (lf 62127843385361) (lf 1080994218401956012) (lf 3441021))) (node (node (node (lf 5301985291) (lf 1917034) (lf 5301985291) (lf 5301985291)) (lf 11437260579666835947542) (lf 118761685926038) (lf 2072811)) (node (lf 10330573028832560971784) (lf 1135011022429913260) (lf 68725718491165) (lf 3309867)) (node (lf 100617059377319) (lf 113813212455051) (lf 66527500754985) (lf 3408231)) (node (lf 96768768688294) (lf 132505178546321) (lf 132506990739632) (lf 117657408552976)))) (node (node (node (node (lf 319495) (lf 133051108442136) (lf 319495) (lf 319495)) (lf 1080961229026295952) (lf 120410819158163) (lf 16309182643)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 11511025036863824265240) (lf 123709622509769) (lf 16980484317)) (node (lf 12550643867) (lf 12027736546106405347334) (lf 6510338139) (lf 3506491)) (node (lf 15637749927) (lf 15906480331) (lf 1630362445917470762) (lf 3408241))) (node (node (node (lf 900812294652502150) (lf 117659421818926) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619585683) (lf 14564368595) (lf 134706483601589)) (node (node (lf 47830433718291) (lf 133056342933606) (lf 47830433718291) (lf 47830433718291)) (lf 11584834534455804051498) (lf 51133398278171) (lf 3187075)) (node (lf 8117414155484147122316) (lf 1646665) (lf 123709823844560) (lf 3490127)) (node (lf 96218878664843) (lf 13893189830) (lf 68727060930637) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 123157785346106) (lf 95117487743115) (lf 95117487743115)) (lf 12685090997) (lf 12617996333166656897094) (lf 13872528070709319761976)) (node (lf 118209782145171) (lf 33539064438813) (lf 1810525) (lf 3162395)) (node (lf 1482925) (lf 8560262142083443769480) (lf 128108608413863) (lf 3539291)) (node (lf 11879686315) (lf 114912858316945) (lf 70926084186217) (lf 3383707))) (node (node (node (lf 5436219409) (lf 2064508) (lf 5436219409) (lf 5436219409)) (lf 101717107957927) (lf 53332287348821) (lf 1990875)) (node (lf 12416393353) (lf 4228341815) (lf 139103322218715) (lf 3522863)) (node (lf 100617059360903) (lf 120410416439435) (lf 13282196226605859799080) (lf 3539303)) (node (lf 11812593830) (lf 8855446076609772716176) (lf 1990771) (lf 128652524994576)))) (node (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 63225610018867) (lf 133605092909203) (lf 66528306159701)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107875993) (lf 119311441666201) (lf 1139544861982818492)) (node (lf 12550627467) (lf 113812943986823) (lf 6376087631) (lf 3547567)) (node (lf 12416524425) (lf 14027432077) (lf 15906726091) (lf 3506545))) (node (node (node (lf 614411) (lf 119858981978166) (lf 614411) (lf 614411)) (lf 1089971177462849682) (lf 14832836821) (lf 1135043461982863572)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 11584834533905444192282) (lf 12765570287955625000986) (lf 3293443)) (node (lf 1286289) (lf 5973352521) (lf 194621209362531) (lf 3359063)) (node (lf 129205167055019) (lf 53331750412361) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 133053390143546) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443154581) (lf 12617996333166656798742) (lf 136904835801273)) (node (lf 118209782145159) (lf 68723570745373) (lf 53332555816989) (lf 3195173)) (node (lf 56628003282983) (lf 58829979623499) (lf 1044962122311188646) (lf 3408225)) (node (lf 12685025453) (lf 132506252353743) (lf 13577380161132188991536) (lf 3506559))) (node (node (node (lf 936845489248239752) (lf 126457662455886) (lf 936845489248239752) (lf 936845489248239752)) (lf 828762948696850582) (lf 53332287348761) (lf 1794235)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 139103322218709) (lf 3359031)) (node (lf 819750800968704134) (lf 1053955576194228362) (lf 136904835915977) (lf 3359083)) (node (lf 62125695688745) (lf 63228026200147) (lf 63228563054643) (lf 138548129792016))))) (node (node (node (node (node (lf 141838208024582) (lf 113259898847256) (lf 141838208024582) (lf 141838208024582)) (lf 97318524493969) (lf 63228026183699) (lf 16443662563)) (node (node (lf 82814444134824463330082835) (lf 138552290541646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1515577) (lf 66526963769417) (lf 68726792364093)) (node (lf 50031738724379) (lf 1630279) (lf 139103053717661) (lf 3522871)) (node (lf 7046766631) (lf 6241755211) (lf 1117020816129196200) (lf 3539307))) (node (node (node (lf 891803995751907463) (lf 123155772080156) (lf 891803995751907463) (lf 891803995751907463)) (lf 63225610002451) (lf 1089990970954113170) (lf 68727597867061)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 1116994424628740264) (lf 136904298930377) (lf 8658067577)) (node (lf 33537051025429) (lf 127007486173319) (lf 12986944728738600517712) (lf 3342661)) (node (lf 58827026571307) (lf 5302214727) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 4094107701) (lf 9003002018649834406036) (lf 66528306077785)) (node (node (lf 12282175639) (lf 138554572243056) (lf 12282175639) (lf 12282175639)) (lf 12550824107) (lf 14832853195) (lf 3482023)) (node (lf 10537345169) (lf 15638012103) (lf 1892455) (lf 3539287)) (node (lf 1053944578930204810) (lf 62128917192781) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 3154255879) (lf 1785946) (lf 3154255879) (lf 3154255879)) (lf 30239992635415) (lf 118211661586583) (lf 136904768684216)) (node (lf 10330428896601853558792) (lf 139100905971869) (lf 53332555767837) (lf 3211559)) (node (lf 56628540137479) (lf 12175328513094859710474) (lf 62129454243913) (lf 3260771)) (node (lf 3154468903) (lf 132505178579089) (lf 132507057660081) (lf 102264245534736)))) (node (node (node (node (lf 9799024774) (lf 126454038577176) (lf 9799024774) (lf 9799024774)) (lf 132503030800529) (lf 133605092925651) (lf 134706483585203)) (node (node (lf 14161191059) (lf 128657222615126) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 123709622509781) (lf 14020102025498287898684)) (node (lf 10404368996933625331722) (lf 56630687948871) (lf 9298167940976811344028) (lf 3391803)) (node (lf 11879653543) (lf 7315628109) (lf 59930565173291) (lf 3342701))) (node (node (node (lf 756688309946753158) (lf 136349911810076) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816619602099) (lf 6241853525) (lf 139104933028083)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 1531963) (lf 9150562459341049888920) (lf 8658034785)) (node (lf 10478164998020038606868) (lf 1035941177416278150) (lf 15101305049) (lf 3408207)) (node (lf 58827831861259) (lf 114363102478534) (lf 62129722712109) (lf 3277173))) (node (node (node (lf 909820593553113227) (lf 113262180548666) (lf 909820593553113227) (lf 909820593553113227)) (lf 12685058227) (lf 52232775720983) (lf 13872528070710125199416)) (node (lf 118209782161559) (lf 1548349) (lf 14698569883) (lf 3522835)) (node (lf 160532187676712) (lf 15638143177) (lf 1612345848116297766) (lf 3440987)) (node (lf 4094042157) (lf 62128917192721) (lf 1135037413930401964) (lf 3473789))) (node (node (node (lf 5301985287) (lf 1966192) (lf 5301985287) (lf 5301985287)) (lf 11437233557518980268054) (lf 118761685827734) (lf 2072795)) (node (lf 101715094462613) (lf 1135011022429913244) (lf 105181121517887267174711324) (lf 3408175)) (node (lf 127005338443943) (lf 129207314784459) (lf 66528037642313) (lf 3424615)) (node (lf 96768768688294) (lf 132506252353681) (lf 132506990543024) (lf 119856431841296)))) (node (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 1080961228892078224) (lf 133604958691475) (lf 1099011914909499570)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 11511308765289616048152) (lf 136904298930391) (lf 16980484285)) (node (lf 14698127515) (lf 12027736550504451858438) (lf 6510338135) (lf 3522875)) (node (lf 12416589993) (lf 13758980237) (lf 1630362445917274154) (lf 3441009))) (node (node (node (lf 900812294652559497) (lf 102266795671606) (lf 900812294652559497) (lf 900812294652559497)) (lf 133603213631667) (lf 14832804051) (lf 139104933028053)) (node (node (lf 30238247673863) (lf 136354877866086) (lf 30238247673863) (lf 30238247673863)) (lf 11584834534455804051482) (lf 51133398212635) (lf 3227907)) (node (lf 1269911) (lf 5436416071) (lf 1859683) (lf 3539279)) (node (lf 129204361732267) (lf 1712209) (lf 68727060930605) (lf 3375481))) (node (node (node (lf 95118293049483) (lf 126456320278586) (lf 95118293049483) (lf 95118293049483)) (lf 12416622741) (lf 103366625961301253300994070) (lf 136905641238745)) (node (lf 12282159239) (lf 68723570860077) (lf 53332555817045) (lf 3244315)) (node (lf 12081004712) (lf 1663051) (lf 127008828350631) (lf 3244381)) (node (lf 12684992683) (lf 123709085573321) (lf 62129722695729) (lf 3408255))) (node (node (node (lf 14026940557) (lf 117661569302606) (lf 14026940557) (lf 14026940557)) (lf 101717107957911) (lf 48934106603545) (lf 1990843)) (node (lf 14563877001) (lf 4228341807) (lf 123709890977949) (lf 3162419)) (node (lf 127005875364007) (lf 129206509461643) (lf 136905372803303) (lf 3211625)) (node (lf 11745444006) (lf 1728595) (lf 64329148555347) (lf 131951059927056)))) (node (node (node (node (lf 13355786375) (lf 1277980) (lf 13355786375) (lf 13355786375)) (lf 63225878454323) (lf 1089990970954121427) (lf 66528306159669)) (node (node (lf 15944596496403) (lf 131956025983066) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297257) (lf 136903762043033) (lf 1056863)) (node (lf 14698111115) (lf 127008023060679) (lf 6376054863) (lf 3178821)) (node (lf 15637881001) (lf 15906611405) (lf 15906726059) (lf 3359091))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 1089973376486105234) (lf 16443449557) (lf 1117027414004367540)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 12685107379) (lf 12765570287955624935450) (lf 3326211)) (node (lf 1843357) (lf 7047094345) (lf 133606435250403) (lf 3408215)) (node (lf 129204361715851) (lf 44535523123217) (lf 139104396091627) (lf 3506553))) (node (node (node (lf 918828892453707914) (lf 136351925076026) (lf 918828892453707914) (lf 918828892453707914)) (lf 9002857885867424759956) (lf 12617996332616565440534) (lf 136905574121688)) (node (lf 7896026202252887867526) (lf 103916399665309) (lf 51133398294557) (lf 3260709)) (node (lf 56628540153895) (lf 58829979639883) (lf 127558852591782) (lf 3440993)) (node (lf 15906250925) (lf 123709085573265) (lf 13577380161132188794928) (lf 3539327))) (node (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 48934106505241) (lf 1135040162709586106)) (node (lf 1269787) (lf 1679561) (lf 123709890928797) (lf 3408183)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 136904835915945) (lf 3391851)) (node (lf 62125695688721) (lf 63227623530515) (lf 1666395641519816786) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 132503030849705) (lf 12470404365078758055954) (lf 16443662547)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 53332287234073) (lf 14020102025498824900700)) (node (lf 50031738707987) (lf 47834058006599) (lf 139103053652125) (lf 3211577)) (node (lf 3825606697) (lf 7315497035) (lf 1117024664621220008) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 63225878437907) (lf 1744981) (lf 13724918087124272185396)) (node (node (lf 810733705035423890) (lf 128657893703776) (lf 810733705035423890) (lf 810733705035423890)) (lf 1116994424628740248) (lf 136904298930329) (lf 8658067569)) (node (lf 51131384569883) (lf 127008023044231) (lf 12987084341976450695256) (lf 3162439)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 1941613) (lf 3539315))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 1761367) (lf 66528305946681)) (node (node (lf 14429659287) (lf 136355683172466) (lf 14429659287) (lf 14429659287)) (lf 12550824091) (lf 14832853147) (lf 3514795)) (node (lf 15100780697) (lf 13490512009) (lf 57731273482311) (lf 3178841)) (node (lf 1417261) (lf 53331750395921) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 5301739527) (lf 1835104) (lf 5301739527) (lf 5301739527)) (lf 34638307581975) (lf 118761685926086) (lf 1121530463204868280)) (node (lf 10330573028832560988180) (lf 139100905906333) (lf 68725987057741) (lf 3326247)) (node (lf 10846928735012546469894) (lf 120410416455883) (lf 62129454243881) (lf 3342691)) (node (lf 11142112670088899674150) (lf 132506252353737) (lf 132506789224625) (lf 1179664)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 118211795902611) (lf 16309313747)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 136903762043093) (lf 16980549869)) (node (lf 10537361555) (lf 56630151012359) (lf 9298167940976811278492) (lf 3440955)) (node (lf 12416524455) (lf 14027432139) (lf 59930564976683) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 138548935098396) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617462112403) (lf 7852466261) (lf 136905641320661)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 33539064422427) (lf 1794139) (lf 8657969249)) (node (lf 10478164998020038606860) (lf 1035945575462789254) (lf 15101305041) (lf 3440975)) (node (lf 10994520702001000833034) (lf 13960339658) (lf 68726792478797) (lf 3309941))) (node (node (node (lf 1155085) (lf 117660227125306) (lf 1155085) (lf 1155085)) (lf 12148170901) (lf 48934106488855) (lf 13872528070710125068344)) (node (lf 12282159251) (lf 33539064504349) (lf 14698504347) (lf 3490073)) (node (lf 1417385) (lf 14564270217) (lf 1612345848116068390) (lf 3473755)) (node (lf 7315267629) (lf 123709085573325) (lf 1135039063399170220) (lf 3506557))) (node (node (node (lf 1187857) (lf 1982578) (lf 1187857) (lf 1187857)) (lf 11437260579666835849238) (lf 118211594469526) (lf 2072763)) (node (lf 12416393367) (lf 1135011022429847708) (lf 123709890978005) (lf 3440943)) (node (lf 100616656707719) (lf 120410282221707) (lf 66528037642281) (lf 3457383)) (node (lf 96768768688294) (lf 8265082710607389065360) (lf 132506722107568) (lf 123154966773776)))) (node (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 133605361377491) (lf 2007157)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 101717107974297) (lf 123709622509721) (lf 16980353213)) (node (lf 12550627475) (lf 118211393167559) (lf 6510338127) (lf 3162431)) (node (lf 11879653513) (lf 14832771277) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 1138699) (lf 1490998) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 16443416787) (lf 139104933028021)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 11584834534455803985946) (lf 50033349713947) (lf 3260675)) (node (lf 1261718) (lf 5973286983) (lf 63229100089443) (lf 3162451)) (node (lf 102815948431499) (lf 53331750412365) (lf 13429734148749316948012) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 128655343566906) (lf 112711552868493) (lf 112711552868493)) (lf 16443187381) (lf 12617996333166656897046) (lf 136905641238713)) (node (lf 14429642887) (lf 68723570860061) (lf 53332555817037) (lf 3522845)) (node (lf 1368103) (lf 50033081294923) (lf 127558852821190) (lf 3318163)) (node (lf 11611234445) (lf 132505178595529) (lf 62129454063665) (lf 3441023))) (node (node (node (lf 11879456905) (lf 119860592590926) (lf 11879456905) (lf 11879456905)) (lf 101717107859607) (lf 53332287348809) (lf 1925339)) (node (lf 14564139161) (lf 4228309039) (lf 121510733455517) (lf 3309875)) (node (lf 127005338427527) (lf 1053962173398221003) (lf 132506789404873) (lf 3309929)) (node (lf 1450033) (lf 50033618231379) (lf 64329148555315) (lf 133050571571216)))) (node (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 63225475784723) (lf 981902380739747986) (lf 68727329415253)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 136901614297241) (lf 136904298930389) (lf 1056831)) (node (lf 14698373275) (lf 118210990497927) (lf 1843297) (lf 3227973)) (node (lf 15637749897) (lf 15906480269) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 1482805) (lf 14564368533) (lf 1135041812513849524)) (node (node (lf 10268893331) (lf 138554169589866) (lf 10268893331) (lf 10268893331)) (lf 12685107371) (lf 12765570287405265141786) (lf 3350935)) (node (lf 1253521) (lf 7047159881) (lf 15705358563) (lf 3424599)) (node (lf 837765199746654346) (lf 62128917192783) (lf 132507057873101) (lf 3539321))) (node (node (node (lf 918828892453732493) (lf 138550948364346) (lf 918828892453732493) (lf 918828892453732493)) (lf 1499191) (lf 119311441748167) (lf 136905574121656)) (node (lf 1253401) (lf 103916399599773) (lf 51133398229021) (lf 3309861)) (node (lf 30239724199943) (lf 50033081278475) (lf 127008761233574) (lf 3490145)) (node (lf 15906349229) (lf 132505178595473) (lf 13577380161131920359472) (lf 83572547584016))) (node (node (node (lf 3422740499) (lf 131955220676686) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 66526426882073) (lf 2072701)) (node (lf 32437539397651) (lf 1745097) (lf 139103322218701) (lf 3424567)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 136905372803273) (lf 3441003)) (node (lf 62125695639569) (lf 63228026216531) (lf 1666395641519816754) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 132503030849681) (lf 12470512451469814947858) (lf 16443662515)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 66526963769369) (lf 14020102025498824900668)) (node (lf 50031738707979) (lf 56630151028807) (lf 9298167940976811344076) (lf 3277113)) (node (lf 7046832169) (lf 6241787981) (lf 1925227) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 128653330300956) (lf 22541666230281) (lf 22541666230281)) (lf 11289668611578937106450) (lf 6241820755) (lf 13724936101522781667380)) (node (node (lf 954848893111279762) (lf 131956428636256) (lf 954848893111279762) (lf 954848893111279762)) (lf 1116994424628641944) (lf 136903761928345) (lf 8658067553)) (node (lf 51131384569877) (lf 1035945575865450695) (lf 12987084341976450695248) (lf 3162443)) (node (lf 58827831894059) (lf 114912858300615) (lf 68727060930667) (lf 3178869))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 7852171285) (lf 52232775721043) (lf 66527500640313)) (node (node (lf 100615582834823) (lf 138554706460786) (lf 100615582834823) (lf 100615582834823)) (lf 12550758555) (lf 14698569931) (lf 3547567)) (node (lf 15100780689) (lf 14564335817) (lf 57731273482279) (lf 3359067)) (node (lf 4094009387) (lf 62128917192777) (lf 1135039063399415980) (lf 3416479))) (node (node (node (lf 5301985297) (lf 1884262) (lf 5301985297) (lf 5301985297)) (lf 11437260579666835947558) (lf 972895731106496662) (lf 2072819)) (node (lf 10330573028832560988168) (lf 851282596235411612) (lf 68725987057693) (lf 3162411)) (node (lf 10847144912192706764806) (lf 129206509478091) (lf 66527500755017) (lf 3359079)) (node (lf 97318524510375) (lf 123709085524113) (lf 132506990739664) (lf 113259361976336)))) (node (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 1080961229026328720) (lf 133605361361107) (lf 16309313715)) (node (node (lf 12013723795) (lf 133055269191766) (lf 12013723795) (lf 12013723795)) (lf 66524279119897) (lf 119311441764505) (lf 16980549853)) (node (lf 10537361547) (lf 56630687883271) (lf 9298154428528259072156) (lf 3473723)) (node (lf 11342766217) (lf 14832738507) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 1425454) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602945179827) (lf 7852499029) (lf 136905641320629)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 32439015923739) (lf 52233044189267) (lf 3162371)) (node (lf 14832345243) (lf 1035945575865442438) (lf 15101272273) (lf 3457359)) (node (lf 102816082665643) (lf 13960339654) (lf 68726792478765) (lf 3342709))) (node (node (node (lf 42333143965709) (lf 119859250413626) (lf 42333143965709) (lf 42333143965709)) (lf 16443154611) (lf 52232641470487) (lf 13872496542763149099064)) (node (lf 14429642899) (lf 68723570860085) (lf 990912328639266970) (lf 3522841)) (node (lf 1482921) (lf 15638012041) (lf 1612345298024710182) (lf 3490139)) (node (lf 7315365933) (lf 132505178595533) (lf 1974385) (lf 3359103))) (node (node (node (lf 5435957261) (lf 2031736) (lf 5435957261) (lf 5435957261)) (lf 11437260579116744491030) (lf 1777753) (lf 1990891)) (node (lf 14563877015) (lf 1135011022027194524) (lf 123709890977997) (lf 3457327)) (node (lf 127005875314855) (lf 129207314800843) (lf 13282160193960348811304) (lf 3506535)) (node (lf 11812593834) (lf 8855378520966094717072) (lf 1085497268139327664) (lf 126453501706256)))) (node (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 120410953375891) (lf 68727597867123)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 136901614297269) (lf 136903762043081) (lf 139104664527069)) (node (lf 14698111123) (lf 127007486189767) (lf 6376087639) (lf 3350935)) (node (lf 15637815465) (lf 15906513101) (lf 15906726115) (lf 3482023))) (node (node (node (lf 221195) (lf 113261912113206) (lf 221195) (lf 221195)) (lf 837769598330101906) (lf 14295916693) (lf 136905641074869)) (node (node (lf 47832447000599) (lf 131957099724906) (lf 47832447000599) (lf 47832447000599)) (lf 11584825526706189451290) (lf 12765570287955625001034) (lf 3285391)) (node (lf 1286297) (lf 7047028807) (lf 194620672491619) (lf 3277139)) (node (lf 102816082649227) (lf 44535523155985) (lf 13429788191944845393964) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 16443220149) (lf 12617969311018801217558) (lf 136905641107641)) (node (lf 14429905047) (lf 68723570810909) (lf 68725987057755) (lf 3178789)) (node (lf 30239724216359) (lf 58829174317131) (lf 127558852821158) (lf 3375457)) (node (lf 15906218155) (lf 114912858284177) (lf 13577380161132188991568) (lf 3473791))) (node (node (node (lf 14027202705) (lf 123159127523406) (lf 14027202705) (lf 14027202705)) (lf 100617327796375) (lf 66526963769431) (lf 1925307)) (node (lf 119309428007049) (lf 1432179320012849198) (lf 121510733389981) (lf 3326259)) (node (lf 127005875298439) (lf 981897982156300426) (lf 132506789404841) (lf 3342697)) (node (lf 62125695688749) (lf 63227757764691) (lf 64329148424243) (lf 136349106503696)))) (node (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 1089988771796639890) (lf 68727329415221)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 123709622493337) (lf 778303)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 53332555800657) (lf 3260741)) (node (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 15772442795) (lf 3424627))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 3825639475) (lf 16443482325) (lf 1135043461982617780)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 12685107355) (lf 14832853203) (lf 3416479)) (node (lf 1843353) (lf 14027399367) (lf 16242229475) (lf 3473751)) (node (lf 1053944579064430763) (lf 53331750412305) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 3154255883) (lf 1687630) (lf 3154255883) (lf 3154255883)) (lf 34638441930803) (lf 119311441748119) (lf 136905573990584)) (node (lf 48929945346069) (lf 139100906021037) (lf 68725718605853) (lf 3326245)) (node (lf 56628540203047) (lf 58829174300683) (lf 1908841) (lf 3514795)) (node (lf 1433647) (lf 132506252353741) (lf 132507057856721) (lf 85771570872336))) (node (node (node (lf 3422773267) (lf 133054732320846) (lf 3422773267) (lf 3422773267)) (lf 101167352037526) (lf 66526963769429) (lf 68727329366077)) (node (lf 50029725442067) (lf 1745101) (lf 123709890863261) (lf 3473719)) (node (lf 1035927981531652230) (lf 1679437) (lf 136905372803241) (lf 3457387)) (node (lf 97318524526737) (lf 50033618214931) (lf 1666395641519685682) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232e3f281fb105d 0xeb2466c3470601 0xcfc1d648cf8766 0xc0c23248d18762) (w 0x235646585dc91a7 0x22aa46bc7d10ecd 0x202a46cc8a30ac2 0x121c40748db890e)) (q (w 0xeb246ec8c1114e 0x236c45148df87a2 0x1ee43db48db9166 0x1edc3dc879291c3) (w 0xc02472c5dd11c7 0x1ee43ad44998932 0x14a4474c7b711cf 0x1922476c64d11d7))) (q (q (w 0x1f3c35048ef8ac2 0x1f443d948f18d92 0x23d63e887ce91e7 0x14a447bc6a10eae) (w 0x23ee46b87b291f3 0x1fba47ec7d10e11 0x1b7247fc8af0796 0xbe40a587210eaa)) (q (w 0x240e361876c9203 0x23d43d949058a9e 0x23bc483c6a111eb 0x23ce47986f89213) (w 0x9f2485c4630761 0x6442c2490d8506 0x24461c688cc921f 0xda40054913875e)))) (q (q (q (w 0x245618a83210602 0x1e3a48bc38d075d 0x1f3e3e789198fa2 0xf5e1e883d70601) (w 0x1e1a3ddc6c50f75 0xbe42db871d0f62 0x246e0dc81f28b6f 0x23ba48ec15f03c9)) (q (w 0x1f6435048e591ca 0x1a8436387da923f 0x248e18183ae9243 0x20ba492c3cb0a51) (w 0x244c1d8492785e6 0x23562b088d49253 0x4d2379c7bf0de5 0x15442c1492b81ae))) (q (q (w 0xda41d4492d8686 0x18fe12a863e925f 0x1a8c31182cf0d0d 0x7e42b685d89263) (w 0x24d600c80309267 0x24de19f834708d5 0xc0248cc9190ecd 0x24e619f832b079e)) (q (w 0x7ba49dc2010bd1 0x24fe0d9893d8402 0x21c211bc249046d 0x2506431886509e2) (w 0x24424a1c5bb0bcd 0x5cc2ab49118862 0x20d44338573128b 0x251e437886b105e))))) (q (q (q (q (w 0xb8643882e11091 0x1d724a4c6c90f85 0x1e5c397494b8ebe 0x1cc63af87308e5f) (w 0x1d1a4a6c6c10df9 0x253e3ab87478fa2 0x1c2a4a8c6c50e21 0x25443a749538f8e)) (q (w 0x25563a387c292a3 0xea24abc3d30601 0x13bc4ab4959863e 0x1f563ea86a092af) (w 0xc02490c9210e05 0x217a4adc4fd09f2 0x123c24c495d86e2 0x126636186ee891f))) (q (q (w 0x1bbe432851310c1 0x217c4afc3cd0601 0x45c08d800a92c3 0x25963e886f892c7) (w 0x19324b3c8f304d9 0x1b1438047bb8f76 0x25ae3dc873c92d3 0x1ecc4b6c7d10e71)) (q (w 0x1bc636386f092df 0x1cb23ddc7bb0e81 0x6c40f7497192d6 0x25d60b9828092e7) (w 0x1f124bbc96d0ead 0x126c32f49798f8e 0x25f60c8815292f7 0x12e4005811b10c5)))) (q (q (q (w 0x1b624bfc3f3012a 0x1c160a587050f82 0x149a4c0c29d04f9 0xc02362c6c50eba) (w 0x1c6c17c498389da 0x52c35e86de930b 0x1b7e0db81f28d7b 0x197a4c3c73908b1)) (q (w 0x177443549898c56 0x198c317897c9317 0x47409a497d8cbe 0x263e0db800a931b) (w 0x4644c8c1150015 0x265607681349327 0x20ba4cbc1190269 0x254c37d499985ea))) (q (q (w 0x267613782b31337 0x149a4cfc17303e1 0x1f4439449a18a26 0x1d263e387488e53) (w 0x269625c89a38e76 0x14c24d3c6a310dd 0x15f44ad830107be 0x197c33189a98c66)) (q (w 0x26b618f83ae9357 0x256c4d7c315075d 0x26ce315865a9363 0x22224dac6a910dd) (w 0x21ba4dbc88d0ae6 0x1cfa4dcc8650d56 0x26f62a689bb9206 0xf341d649bf88b2)))))) (q (q (q (q (q (w 0x2c18083691383 0x27160b9855a9387 0x1244e3c17303e5 0x27261d783ad065a) (w 0x272e45883fd112d 0x273643183fd10d9 0x27324e7c6790ce6 0x15324e8c6750cde)) (q (w 0x14d445249d38ac2 0x275e12680aa93ab 0x4c24ecc1b703dd 0x179a4edc50505ca) (w 0x103423449dd8b8a 0x17a41a4858293bf 0x181c11d49e18bd6 0x1d7c3ec49e3849e))) (q (q (w 0x2fc118827c8fb3 0xd1c1a585ec93cb 0xd1c1c683f093cf 0x1e524f4c3af0762) (w 0x137c44a47958d86 0x1732411c823115a 0xbfc1f845cd872e 0x1f443bc49eb85fa)) (q (w 0x238e471865093db 0x27be16a81a70569 0xa96153814f0549 0x1e7a153c70b0561) (w 0x27ce38689f18f72 0x17a24fac7d10f35 0xc841d749f78b4a 0x1e9636387a493f3)))) (q (q (q (w 0x1e3a4fdc1930419 0x1f1c37d49fd93ea 0x25243cd49ff8f3a 0x88416a85fd0d12) (w 0x1b043e449498d36 0x2a3e4c7b70d12 0x280e06a8a01819e 0x7ba3dac9790f69)) (q (w 0x8844ce4a05835e 0x1efc3574a0785aa 0x52c00186d71413 0x68e0d181a91417) (w 0x1e720d4c6190c99 0x112c1344a0d8f8e 0x1afc3d986fb0c9a 0x1a6c3cd879d0d92))) (q (q (w 0x23cc326444b8d3e 0x17fc227844704d2 0x111e34f869b0896 0x153a225c1f50bd5) (w 0x1f1c3b4444f82aa 0x85413c479b8f3a 0x1ac4357800291e7 0x283e19f832c8d5f)) (q (w 0x34c508c0cd0015 0x28564bc87909427 0x111a50bc01f075d 0x17fa223c617051a) (w 0x283c1d64a198c2e 0x7440e14a0f8762 0x28760f981f11437 0xae250fc3d50601))))) (q (q (q (q (w 0x1c4a510c69f0442 0x185c34446c78d8e 0x288e06781348e27 0x4d2512c0ad0269) (w 0x57c2a74a27819a 0x28ae47e87c29453 0xec2516c6c30dfd 0xdbc1d84a2f86e6)) (q (w 0xf2c0fd85dc9463 0x238e47185dc9467 0x4d24cdc99b04cd 0x28de20f8a358122) (w 0x1dfa51cc43b0c75 0x16543878a3b8f2e 0x7640f74a219442 0x62c0f74a3d83a6))) (q (q (w 0x7ca520c17d147f 0x28b43b64a43808a 0x291611082b2945b 0x1dea523c1a70b25) (w 0x292e37d8a498f8e 0x1722526c3dd0291 0x1ee43be4a4f8bc6 0x17ec2c78a518f3e)) (q (w 0x2946528859494a7 0x179a52ac6c70561 0x1efc39a4a578aea 0x157c2a447358e36) (w 0x296e3df872694b3 0x14c24abc4ed12ad 0x169c3454a5d87b2 0xc041e983ac94bf)))) (q (q (q (w 0x218a530c4ed09de 0x218428b8a638cea 0x299e2af865a94cb 0x29a646a85dd10de) (w 0x146c535c3b110bd 0x25b43c74a6d90c2 0x232c23e85db08ae 0x36c32d817310de)) (q (w 0xfcc20884351002 0x133c09f852f015a 0x1544181869b026a 0xecc01082fd065a) (w 0x21ac2d38a6d07b6 0x1bbc28d885f07b2 0x19ac4388a6510d2 0x1046430851710c6))) (q (q (w 0x1bbc20884310a61 0x29b40108963099e 0x1046430851710c6 0x28da537c5e710d5) (w 0x844b184cf0822 0x145c431867114da 0x217c3778a6110c2 0x218428b88630a36)) (q (w 0x28de146886e8823 0x21ba530c317075d 0x127c24e8801088e 0xe9c18b85310602) (w 0x217c28b886306ca 0x7409a44478a36 0x111c0c8855494e3 0x130c377817f02f2))))))) (q (q (q (q (q (q (w 0x19ac4388a650a82 0x88420884cd14e2 0x2124338886d106a 0x218428b88630cf2) (w 0x29d61d9898a94e7 0x15541d7855f0bca 0x7d40c5817d088e 0x1c2c15881a103de)) (q (w 0xb5436486bf0f1e 0x9bc40d86f90df6 0x29cc09a80ad0276 0x1a7c34d88350442) (w 0x212426186ef02aa 0x19c42a0886d0cf2 0x29c4335887114ca 0x104428b8863099a))) (q (q (w 0x289c430851b10be 0xdc42668a710016 0x145c42f88630822 0xc02208c8610a36) (w 0x11b423483150916 0x184c4c9867a94cb 0xc0426683670a7a 0xc54249848b0c7e)) (q (w 0x2542368469063e 0x9f409a80470016 0x4d2539c41101ae 0x29e606b8a7792c6) (w 0x29f628c8a7b90c6 0x4d253fc41110be 0x11c09a4a818126 0x29cc540800b1507)))) (q (q (q (w 0x29ce2088a7f01ae 0x2a53dc51114f5 0x2a1e0238a85812a 0x2a26248831508d5) (w 0x10cc29883a708d5 0x2a2453283010862 0x94412a86989517 0x2a0413e818d0552)) (q (w 0x29cc00584950926 0xe3c1c883690a62 0x29fc06b8a8b079a 0x29ce2088a7b10ca) (w 0x11ac23684311225 0x29cc00e84110042 0x29ee26481349227 0x217a53fc51910c6))) (q (q (w 0x842368a7f1226 0x244e2088a73003a 0x1f92539c0210762 0x219453fc14100ce) (w 0x20bc539885f0a2a 0x169c2ed4a7382e2 0x29cc53e8410951b 0x1dae3dc876a94fb)) (q (w 0x104406b8a7314ed 0x244c4e08a648f73 0x104406b8a7d10be 0x1ee4431851110ca) (w 0x102c4b083ac9383 0x53c0c6827d0476 0x217c544891302f6 0x29cc4e080951326))))) (q (q (q (q (w 0x219420880d714fa 0x2a3e3dc88630a22 0xaa4548c23b04f9 0x1604109865b02a2) (w 0x122c205843507b2 0x5a44e181ef075a 0x217c5448913151e 0x50400580451326)) (q (w 0x29cc4e08095027e 0x219420880d714fa 0x1ee63dc88630a22 0x1ee44e0c31f0761) (w 0x29f442f89130822 0x1ee620880d7026a 0x244e42f83d312c1 0xc024b0c45d0a61))) (q (q (w 0xb5440d49c389de 0x15844b3864a94e7 0x110c4378615051a 0x6340c880a50cc6) (w 0x2004433817d029e 0x4ec05680cf063e 0x1a6c5328465027e 0x1ee441a81550d3e)) (q (w 0x28fa4b3c4110916 0x14b44b34a7d808a 0xe8448983d910d6 0x842334967879a) (w 0x244c2458967003a 0x11b24b3c3a10822 0xc02547c01d0042 0x24dc2348a938872)))) (q (q (q (w 0x14d42a74a95872a 0xc7c3b68867152f 0x1bfc1d886c30606 0x88454a80ad04de) (w 0x19d433c88691092 0x258c33884cf10da 0x21942888863151e 0x10440aa869f12ce)) (q (w 0x259e1d687b9106a 0x1bfc54ac5351209 0xc0c18d826f10ce 0x12442348465015a) (w 0x20d420881550d3e 0x212411089830f72 0x19d433c84ef10d2 0x258c33884cf10da))) (q (q (w 0x14644328863151e 0x10444b3885f0a2a 0x18024b3c7b9106a 0x9bc29a87030f4a) (w 0x24dc2aa80ad10ce 0x55434f833f0692 0x1e963dc88350822 0x14640488a8910bd)) (q (w 0x1e924c1c8630842 0x12fc42485310442 0x21b42a089830cf2 0x12441f987b9106a) (w 0xea23d2c8690822 0x260e42f8913062a 0x218c20a86750f49 0x259c20889830a32)))))) (q (q (q (q (q (w 0x104422f81348f4b 0x68435f82a69307 0x280c137804b0df6 0x206c16a8135015a) (w 0x260c29883990276 0x1e9418081550d3e 0x19ac43884bf0996 0x20d433c88490442)) (q (w 0x259c20a886d0f72 0x244c1d642a78822 0x218c28c885f0f4b 0x1140f742a7854e) (w 0x5f453e81349307 0xc7c231800b02fe 0x146442f83b10042 0xa9c204840d10c6))) (q (q (w 0xa9e4b387b90822 0x29f600e802108d5 0x145442f80210761 0x4d2544c2a710ca) (w 0x2a244b183b108c6 0x144428a886310be 0x10444b382a710ca 0x14445328864854f)) (q (w 0x45c0e1886306ce 0x280c09a8a871326 0x10440f780490016 0x5f40a6818b054e) (w 0x1ee4208831f02fe 0x8453b49678042 0x2906520817e950f 0x185430b865b10dd)))) (q (q (q (w 0x1cdc20285ff1513 0x19400186b50d6e 0x267435f80fd0f3a 0x1f9413782d50df6) (w 0x4ec0a082211036 0x19e443688711092 0xc0421286710cd6 0xdb4520831b0aa2)) (q (w 0x280c23080350092 0x21944318a87015a 0x259c42f85150a32 0x104422281550d3e) (w 0x8415387b9106a 0x1ad608b8134880b 0x244c206848b08cd 0x144442f8865075e))) (q (q (w 0x280c35a88630a32 0x119e00584050822 0x218c24884c708c9 0x101428a851910ca) (w 0x219235bc411054e 0xdc41e988630a22 0xa9c35b885f075e 0x218a35bc467080a)) (q (w 0x1cde288851512ba 0xa844aec1510425 0x16140bc865f03de 0x10d42a085550322) (w 0x4d423280c50816 0xf641ed848b1482 0xe841d783731226 0x12420287b90822))))) (q (q (q (q (w 0x1cdc43286b7008e 0x11923dcc2a708ce 0xdb418084090916 0x1014208851910c6) (w 0x119c39b88650d6e 0x1ee442f4467854e 0x2444235446788ce 0xa9c2088a8f0d6f)) (q (w 0x1ee6233801d080a 0x7942a5858b0bb1 0x10143dc83ae8b17 0x104453d8a8e880b) (w 0x218c233801d054e 0xa9e202885f0a32 0x20ba202c06710bd 0x65c2c1441183e6))) (q (q (w 0x21ac233c5e70bd6 0x1dfc2c985a50b4e 0xb5415a870f0d86 0x13341bd47b98d3e) (w 0x25423688609223 0x259e431811f0a2e 0x2442520c047099a 0x14d45104a7b808e)) (q (w 0xa04333883510da 0x24c430831f10ce 0xd94431811f0a2e 0x11c07d8353054e) (w 0x13341be4a219092 0x290453d8a21150f 0x218a510c04710d2 0xd9c1b5885f0a32)))) (q (q (q (w 0x122c248830086d7 0x219443084691483 0xddc28a851b0992 0x2192264c04710be) (w 0x145c28888611516 0xdac264836f10c6 0x6840d3841086d7 0x21a41538a210993)) (q (w 0x20d2510c84906d6 0x29ee141828d04fe 0x2a1e1b58047150d 0xc7c24984c90f71) (w 0x254430886508d2 0x47c4b385170a22 0xe34543836510c6 0x3ec1a982a705f6))) (q (q (w 0x21241b58869008e 0x244451088711036 0x11b23dcc36b008e 0x4ec43249118642) (w 0x259e08988630a22 0xdf6023811d06f9 0x218408a8915075d 0xdec28b82ff071a)) (q (w 0x1ee41be811d10c6 0x4d4023836b12ce 0x21ac1ec85ea86d7 0x7942d281f503f6) (w 0x1b043bd86ed0b26 0x1a7c37d86fd0d7e 0x1ee6251830086fb 0xaa2225c5a50895)))))))) (q (q (q (q (q (q (q (w 0xa0441a4967829a 0x29ba510c2150442 0x29042354a6f8b4a 0x2a662658134950f) (w 0x11b254dc1a71091 0x29b61b58a6d1532 0x21941d583cd150d 0xdac28b88610a22)) (q (w 0x29b4431851910be 0x2a1e219830094db 0x1a142af856114dd 0x1a6c3d987c30c96) (w 0x198c12a863c94df 0x151c2c84a998cb6 0x1bac3bf85d903ca 0x1b2435f86c30f1e))) (q (q (w 0xad4384870b0e1e 0x1a7c34d82d50b4e 0xdac1d646eb834e 0x1c2451082b28e17) (w 0xb5432687b30d92 0x29ec43688710c2e 0x19c4335880110de 0x11a423784950926)) (q (w 0x1c26153869f0d36 0x47442480fb12c2 0x29b443181131036 0x1c2c42f851b10c2) (w 0x270e27689c292c3 0x21844b1831d12c2 0x29b4385885f0a36 0x217a18ec13510c6)))) (q (q (q (w 0xc7428c870b875a 0x232c375431d86d6 0x1bae2d3886a86d7 0x83a1b5c36b105d) (w 0x29a2107c211029a 0x67a108c8cb0d36 0x99c2a682830abe 0xa0441a822102be)) (q (w 0xa9c34f814f0476 0x21244368a6d0606 0x25863348870833f 0x14d430b8a2190d2) (w 0x158453d85490c96 0x67c2c0865b10de 0x1b0437c87670f6e 0x8443c787930d92))) (q (q (w 0x1a6c09f8801005a 0x21ac19f83b30606 0x20bc4c9886d10ce 0x2c02281f3041e) (w 0xf641ed82a714da 0x102c21a8135063a 0xc842458a65081a 0xf345368913063e)) (q (w 0xdaa016c31d10be 0x219c1968005143a 0x67e4348849054e 0x21c40cf832312c5) (w 0x44c40d866b0cea 0x218c09a80fb023a 0x21ac01688610a2e 0xcfc42f83db07b2))))) (q (q (q (q (w 0x1c22016ca6d063a 0x44c424881b0996 0x146443180fb023a 0x4d4016851b10c2) (w 0x217c1908a76805b 0x2194288851510c6 0xb6536802d0dde 0x46c0cfc90b099d)) (q (w 0x5340df42119406 0x2a240f8804b0b02 0x252403b807307ba 0x13d429a881b0292) (w 0x118418f830110ce 0x21a4424833f072a 0x19e41d683b110e2 0x844268866b0cea))) (q (q (w 0x1cdc08d867110da 0x35c50180c5106a 0xa9c432851510be 0x14d44344073805a) (w 0x197c437421190ce 0x212429a8948863b 0x2a2433a867910d2 0x12b44a084d110da)) (q (w 0x19c4279881b0a3a 0x11941a1831b10ce 0x290406b8835097e 0xb427684ef0602) (w 0x280c016436b80e6 0x7cc53f882e89e7 0x133c1b8804910be 0x13cc1b58073054e)))) (q (q (q (w 0x10421b5c4f30236 0x9bc158815f0342 0x1b0437d870d09e7 0x18043ce879f0d7e) (w 0x20d440d822105aa 0x219c29a80d70276 0x21a42a088490aba 0x19ac33a867910e2)) (q (w 0x1cc05682a70d3e 0x118c1f9867110da 0x176a039c36b005a 0x2a242d385fb13fa) (w 0x64c150436b8d36 0x144429888648e13 0x1cde02383ac8e1b 0x185c3cec67310d9))) (q (q (w 0x1b240d38a6f1092 0xa3413686f906fa 0x57c01680ad0d3e 0x1534516826c86fb) (w 0x197c2af82830f3f 0x57c1be886f0cb6 0x7cc434843f105e 0xd4c0248373122a)) (q (w 0x2b4153869f075a 0x31440080d7106a 0x33c0a087e509a2 0x219c181802d1406) (w 0xc544ad8871063e 0x1444432851910be 0xdf603988630e1a 0x157c386c6150cb5)))))) (q (q (q (q (q (w 0x1f0c2ec86851217 0x198a48ac69b0f1e 0x9b42a682830abe 0x245436486f90ece) (w 0x1db42c547678d3e 0x1b04361878f0dda 0x1be437e86ff0d92 0x1a6c146856104da)) (q (w 0xeba2c5c15f0d3e 0x218c28c885f06fa 0x24bc520437d80e6 0x219442f837d08c2) (w 0x218c28c8a030a22 0x16021bec02d00e6 0x1bb632d865f0336 0x1574433858b10de))) (q (q (w 0x21a42a0882f1196 0xa9c024837303e6 0xf6c1e9802d015a 0x10d41d883d910d6) (w 0x20d450184650816 0xb4062880101ae 0x217c1be89130916 0x218c28888650a32)) (q (w 0x24642a646f980e6 0xdaa37ec69b0bba 0x14d42d38767095e 0x18b4319886d10e2) (w 0x2b437e855f0cb6 0x65c331436b805a 0x7cc0d882130326 0x57c1b544af83e2)))) (q (q (q (w 0xa9c257882f1196 0x7ec2c5436b90d6 0x1edc30a864a8b17 0x4ec05286c10886) (w 0x17740a787930a5a 0x7cc0d881f50426 0x15842c5882f03e2 0x1a6c1b5886f051a)) (q (w 0x200401680ad054e 0xf6c3f289130766 0x146442f83d910d6 0x7ca1b5c51110ca) (w 0x40c503458b8376 0x4ec33b881b1092 0x18b4319886d10e2 0x157c2b0886f0cb6))) (q (q (w 0x20bc465815f0dfa 0x219c1b588690b16 0x1be41818463063e 0xf6c1ec848b10d6) (w 0x20d41be83b31226 0x35c50180cf018a 0x1464288885f10ca 0xa9c34f807310c6)) (q (w 0x164a039c02d015a 0xd041d7436b9476 0xa9c223855c86fb 0xdbc2a084c30dde) (w 0x21b4110866b10e2 0x20d433c88490ce2 0x146c42f83711426 0xb4430851710c6))))) (q (q (q (q (w 0x1c3c279444780e6 0x1dfc35f86c30df6 0x2b4153869f0ef6 0x13242ca44f3805a) (w 0x111c433853509e6 0x88409d881b05aa 0x19e443688711092 0x1bbc15386710cd6)) (q (w 0x20d41b7886906a6 0x146c42f83711426 0xb4430851710c6 0xd842c9444780e6) (w 0x20bc35881a70e4e 0x21bc17c84af0e36 0x1a2c23e847b09d2 0x1ce43bc87c508ae))) (q (q (w 0x1e3c3c886c90d7e 0xb542af85a70bae 0x20042ab803510d6 0x2c1d983d91036) (w 0x4ec0a0813f065a 0x10c4181801f075a 0x107c53582fd084a 0xa9c34d83f30122)) (q (w 0x217c377802d015a 0x19c42a084470a36 0x19d4434866b10e2 0x145c43186791092) (w 0x258a153c07310c2 0xd8626783b1003e 0xa9c1b084ed0f49 0x145c42f8863088e)))) (q (q (q (w 0x1cc43086ef0a36 0xf4c4af402d805a 0xa9e1ec83a880e7 0xa0413e818d02f5) (w 0xc504871a86c3 0xa4012844785f2 0x394073809d0136 0x85c10f8a0a804b)) (q (w 0x2761f283008053 0x21c2072c2330501 0xd0419440e78d4e 0x142c17f850c88af) (w 0x13ce3af87988993 0x142e32d819b0cbd 0x9f2286c5530a7d 0x23d43264553845a))) (q (q (w 0x1ac630b869b8d42 0x1f4a35fc8f70a49 0x1a8425b86c18e92 0x144435384d70d87) (w 0xd541ae84468d93 0xd2419f855a86ab 0x1be624984688ddf 0x180237ec39b0b95)) (q (w 0x163a387c595055e 0xd14018471b8b4e 0x1c9e0cc801b8036 0x14a239cc5730bd9) (w 0x111a3b3c45912ee 0x17b21ffc3ff07ea 0x12743dc476d8abe 0x2761ef809c8ef3))))))) (q (q (q (q (q (q (w 0x17b42f381db0df9 0x1dfc3cb874c8ef7 0x1dfe1ad8595096e 0x2c3c9c1b102a5) (w 0x1e960ba816b0f2f 0x279c2f485c50601 0x19d433784208f6f 0x121c47586508f73)) (q (w 0xc7c23648eb8ac2 0x245626b84ba91eb 0xeb248cca3f03e5 0x253c292492f86a6) (w 0x1d7c3d149498972 0x1d724afc74f0bf6 0xf1c2eb44f389e6 0x248413449fd8ac6))) (q (q (w 0x25a64b487409243 0x239c2924a0784d2 0xef42eb473d8e7a 0x5bc2bb855691cf) (w 0x28fe1dc85289413 0x1afa534c4870a49 0x62c0bd4a6d89a2 0x1a843ec874094df)) (q (w 0x1f4e3e986a08fb3 0x261a53dc4e70d7d 0x1f1c3e947d18fa2 0x1f1e34287c58f8a) (w 0x261e0b6829904fd 0xbe254ec4d70d7d 0xecc29847238e46 0x2a861ec83ac953f)))) (q (q (q (w 0x1d02551c5df0cb5 0x1b1c3ed47418ebe 0x2a9e35082b9154b 0x1c0a554c7c30d09) (w 0xa3449047038e32 0xf641d74aab816e 0x119400f8468955b 0x2ac614e865e955f)) (q (w 0x1a2a559c2d50565 0x1d763ae875f0f9a 0x119255ac70304dd 0x149a55bcaaf0656) (w 0x7c13f4ab9877a 0xa6c3314abb8042 0x2afe24986ec957b 0x5ea560c4930a61))) (q (q (w 0x2b0e13d827d003a 0x1bb2562c94f0a4d 0xe5c2984ac7886a 0x1f3c3504ac98736) (w 0x2b2e2b085488f9f 0x9f2566c19304fd 0x6343314acf8122 0x155a568c57b0aae)) (q (w 0x2b562bd8ad382de 0x1a1238ec71d05f1 0xca256bc5d7142a 0x2b662aa85570042) (w 0x157256dc3230ab9 0x175a487c555121e 0x15cc32d4add8abe 0x2b861b983ac95bf))))) (q (q (q (q (w 0xeb2571c7570a4d 0xc040398ae586ce 0x2ba60c8858095cf 0x1c8417c4aeb8cc6) (w 0x16de0e685b68e43 0x1a82576c8e90c91 0xf3c1d647d78fae 0x124c55b4aef86ce)) (q (w 0x1cd639a82f895e3 0x1a823a7c75f0e9d 0x3ec09a4aa5954a 0x2a9655282b295e7) (w 0x12e257ac8f70a4d 0xe92360c6a10d82 0xc7c2324af78616 0x2bee2b985e695f3))) (q (q (w 0x24457ec0950269 0x24d60c7893495ff 0x23ba4ebc08913ad 0x15c4ed48ef8d52) (w 0x261e063898680af 0x249248ac5111229 0x1aa449949258d5a 0x2676178899c9267)) (q (w 0x2a723b3c5130ecd 0x14444a449db8a22 0x25fe016897e9293 0xa475c6ab11d5) (w 0x1aec00146b98d72 0xe35980028d77 0x52a041c6cb0105 0x1b640a546b38dae)))) (q (q (q (w 0x1b5e36d814a8d97 0xbda0a5c6dd0295 0x1c7c17c42f78e2a 0x1a863ed86a085f3) (w 0x1b3a366c75f0d99 0x1c6436a46cf8e32 0x20e38c80828dab 0x1b4236cc7bf0e49)) (q (w 0x1efc37046d18f7e 0x1b763df86e68db7 0x1b2a17bc7bf05ed 0x1ec43d446cb8f82) (w 0xe3d880028dc3 0x1d8a373c7b10e39 0x1e3436b47158f1a 0xbe63c682f88daf))) (q (q (w 0x1c8235cc7550d71 0x1c5c37247198eaa 0x1bde38b86f68dcb 0x24b235dc7170d75) (w 0xe5c52747178322 0x1c7e17989ee8e3b 0x2722390c6a911a9 0x1a9c4ed4725800a)) (q (w 0x1d7e07d897e8eab 0x2bda3b1c3030751 0x1d24395478d86b6 0x5342c185ec8f53) (w 0x119c3d8c5cb03b6 0x1f060818ab28f7f 0x1b0a3edc7490fa5 0xe6c2f546c386b6)))))) (q (q (q (q (q (w 0x24b619c890091ab 0x25fe2b385691201 0x9f413d80d314dd 0x1c04883609393) (w 0x27be3e785da93b7 0x1152156c2ad0b25 0xeb24b7c64d12de 0x17042334a4f86ca)) (q (w 0x2ace4d184bc953b 0x179c2f681db0b95 0x2c064aa84ba95ef 0xb5426f81030d16) (w 0x2c163168ade9607 0xeb23e7c7cf0bad 0x24420e4b07871e 0x176c50a86869613))) (q (q (w 0x2c360aa855a9617 0x12ea587c007023d 0x33413e4b118fb6 0x15cc3bd4b13846a) (w 0x2c5e10a890c962b 0x27ba58cca490b1d 0x127458249ef8b4e 0x17ec4f8872c9637)) (q (w 0x1ea63d484b6963b 0x12e258fc9790ed1 0x268c22a495592aa 0x1d3c25c4b218972) (w 0x2dc4b74b238f46 0x12dc3a7876e92df 0x2c961ad830b0a92 0xb5408189550d11)))) (q (q (q (w 0x17ec2c4868492ab 0xeba593c979096e 0x2cae0028b29865a 0x2cbe1d68b2d86f6) (w 0x1a243e085f70971 0x2cce2df85ea9663 0x25ba59ac0b708a9 0x1f24326496f851a)) (q (w 0x1dd638c87748f93 0x73c2da87190f11 0x163c51d873e8b6b 0xd6c185853508a2) (w 0xbc07c478987fa 0x255626f8954966f 0x2ce62d985b11201 0x2b6259dc5a70bad))) (q (q (w 0xfcc2344b3d8ae6 0x2d062df85e8967f 0xa0c5a1c6150cbd 0x137c0818b30968b) (w 0x276e04b89da9663 0x12da5a3c9f10e95 0x157c2f3495f92be 0xc0c1f984649693)) (q (w 0x1cd42034b4b896e 0xc4e0098312880f 0x11a22b7c1890add 0x14141804735818a) (w 0x1af43c54b4d8a06 0x2d3e2d386848f17 0x11ac23280910841 0x15525a9c31b16a3))))) (q (q (q (q (w 0x2d5618d85758aea 0x11aa5abc31b0aa9 0xcfc2f34b59818a 0xc4c1d24b5b8686) (w 0x2d7601b86ae8627 0x192432882450c4d 0xe1c1c183a48c4f 0xe400786ba96bf)) (q (w 0xe441bc400f874a 0x19242b7864c86f3 0x2d8613082268adf 0x13ae373875309d5) (w 0x16da3a9c3bd11f1 0x15842eb85dd0716 0x2d8e181846a8b6f 0xe0e1c583830b1d))) (q (q (w 0x3e25a7c617169d 0xd0c2ab4b6593ae 0x2d242a44b678aba 0x2da6192846a9693) (w 0x11425b5c09304f9 0x16c42eb4b6d8616 0xbf419f8b508b63 0x2d4e17e8b5296df)) (q (w 0xc025b8c23304f5 0x2da227ac4f709ea 0x1d7429344f781aa 0x5e25b9c4e705aa) (w 0x2dd62ab85550042 0xa0413f82490475 0x2de6069817716ef 0x2dee141846f0cbd)))) (q (q (q (w 0xc025bec57d0601 0x15525bfc497091a 0x15e45ab4b818af2 0x15541a08ad896af) (w 0x129c25083009707 0x2e1621f8a98894f 0x23325c3c57315be 0x2a62466c439072a)) (q (w 0x179a5c4c2fd0afa 0xa0c4794b8b8b7a 0x18d414b865c91e7 0xbf41a48a98971b) (w 0x1acc36e81ac971f 0x1f544f885fa8dbb 0x15525c9c5351723 0x8c41404b958abe))) (q (q (w 0x2e6614b865e972f 0x2af25cdc2570c79 0x64c3314b9d8af6 0x2e7e2dd857f0bd2) (w 0x2e861c6838f1581 0x2e8e292894f0975 0x2db25d2c3b30bd9 0x2745c54b6d87fa)) (q (w 0x1f663ec8b6c9717 0x2e625d3c4db088d 0x2b445ba4b998c5e 0x2cee1de8b3a9753) (w 0x1d8a5d5c53b16ad 0xb54598476386a6 0x2eb62de83009663 0x15225d7c31f0aa9))))))))) (q (q (q (q (q (q (q (q (w 0x197a5d8c3030a6a 0x18cc3764bb38c6e 0x10d41804bb585fa 0x261452d8362976f) (w 0x15fc2b9817a86c7 0x1804120862894b7 0x18cc1804bb98bf6 0x2cd623c8b349777)) (q (w 0x19925dec2230d75 0x541884bbf8c2a 0x2d4200ac45508a2 0x1492188c2fd062a) (w 0xbf428448e991d2 0x15a40ad854a8a13 0x2f061a183ae82b7 0x2f0e38c87ad0c49))) (q (q (w 0x156a549c38f1525 0x3442344bc58abe 0xd9c46f4bc78832 0x2f261c885e691bf) (w 0x2f2e1e7857312b2 0xea25e6c3910759 0xf3c50f43a986ce 0xf542be8af6943f)) (q (w 0x10642344bcf8602 0x2f4e338837a97a3 0x1ec25eac1930bd9 0x2f2457b47b18722) (w 0x1ec63d8846697af 0x2f661d7834315ed 0x2f6e1ea82fb0cde 0x1162543c38f150d)))) (q (q (q (w 0x15e432d4bdd8606 0x2f8638c87ac97bf 0x16525f1c4770a51 0xc8c1d74be58356) (w 0x2fa6218842097cf 0x2be25f5c31f145d 0x2fb618f846b0122 0x2fbe2aa834b121d)) (q (w 0x1e8a576caed0a51 0xc5c5c04bf18e82 0x2e061cb8300862f 0x19725f9c56502c9) (w 0x17725fac57b0536 0xf2c4928bf789e6 0x2fee1fe845497f3 0x11425acc48f16b1))) (q (q (w 0x15842ee4bfd87fa 0x241e483865097ff 0x25be30b83fd12dd 0x300625b89a308b5) (w 0x1de2601c9510569 0x1a5c32d4c05949e 0x2f065e0865a980f 0x1972604c6350cbd)) (q (w 0x10fc1804c0b8876 0xd6c3d4878c981b 0x303e36382b48f53 0x3046180839b0bcd) (w 0x2672516ca2d0a91 0x15cc2aa499d8442 0x30561e687789827 0x2dca60bc6530bcd))))) (q (q (q (q (w 0x1d742924c198796 0x10ec31e475d89ce 0x307612b865c9837 0x9ec13f80cd0475) (w 0x2c2e34e8b0a983f 0x89a472c56111c9 0x17ec2fe83fb04be 0x1acc3b286f30a6e)) (q (w 0x1f22113cb390d7a 0x16212fc69d0c2e 0x15ac11340598726 0xb6416b82d50ada) (w 0x1a14326864911de 0x1a7430b8689169e 0x1d644bc875713ea 0x12e2113c75b11c2))) (q (q (w 0x24400543938206 0x4d22b6c01d0ad7 0x4e43f046f381aa 0x1f8624387548eb3) (w 0x7ba59cc2d50d15 0x13ec1804b4f8342 0x13644a444fb89fe 0x30862998b9489ff)) (q (w 0x7ba611c20703dd 0x17940f84c258bc6 0x45c05e8134984f 0x30ae218841c9853) (w 0x30b648c817d03e5 0x26965fe83fd1349 0x1de2617c37b0759 0x7c2618c49d1716)))) (q (q (q (w 0x166c2f54c33840e 0x2c262188b08986b 0x12da61bc38d06f5 0x2db24a7c525129e) (w 0x1142559c3fd1566 0x189a4d1c4bd1346 0x23ec2a6462797c2 0x2f862b088fb8ca2)) (q (w 0x164a61cc19102f9 0x5ac0f54c3b86ae 0x30fe0ec85ea987b 0x1f32620c1030e3d) (w 0xb5430b86890d8a 0x5540f946c589ce 0x3dc0cc80328f9b 0x1c7c5158a5e81ef))) (q (q (w 0x240c5a4471f85aa 0x1df43b5854a9693 0x2e165c2865a9887 0x17ea22ec45d1251) (w 0x93c11c479b8f36 0x311e2d285da988b 0xa0c2fd89ff04d9 0x27fe32d86630c2a)) (q (w 0x3126232856d08d5 0x2782625c1d703dd 0x310a626c14d0402 0x33c35a4c4382aa) (w 0x313e33a8a1c8d6b 0x2444628cbe908d5 0x23c0054c538642 0x5f40a681c298ab)))))) (q (q (q (q (q (w 0xec262bca1d185a 0x316e0108c59899a 0x315e616804518ad 0x30de1d88c37075d) (w 0x3e262ec29d0291 0x2872050c0a1052a 0xeba62fc1f3008a 0x24441d886b78d6e)) (q (w 0x16bc34349118642 0x11a41a0832a98c3 0x319620b8c6388da 0x9fa633c1711439) (w 0x3544884c6982e6 0x31b607a814898d7 0xeb418f80491859 0x179432d4c6f875e))) (q (q (w 0x15740c8817898e3 0x2f342334c738aaa 0x266c15949399272 0x31d618f855c9337) (w 0x31ca63bc3030a9d 0x6345484c79863e 0x2a465bb817b029e 0x282a63dcc5108d9)) (q (w 0x17fa0acc16102b2 0x14fc2d14c7d8442 0xe541f84c7f8cde 0x320e50685fe9903) (w 0x99a642c6f103c9 0x1adc47a4c878442 0x117235bc31f1382 0x19c3f6445d8862)))) (q (q (q (w 0x142c12882a09913 0x2d142ff4c8b8cbe 0x32362378b62968b 0x26ba647c6170c95) (w 0x45c51a4937926e 0x1400480da935f 0x32465098134946b 0x9fc13d80d318a9)) (q (w 0x1ed63da86869927 0x155a5ecc3d517b1 0xf541964c958ae6 0x4d264bc3ad0762) (w 0x121c3e44c998186 0xecc3b647c98c2e 0x85c16782b08edb 0x2a0413e421785e2))) (q (q (w 0x69c29a8590859f 0x2eb64f38bac9937 0xcb264ec38f06f5 0xd041964c9f8686) (w 0x328e29786629943 0x179a652c5350bf9 0xf042ee4ca78afa 0x26664cc88349953)) (q (w 0x143a3acc0670eb1 0x217a097c531025e 0x32b62eb8cab877a 0x1a82473c6ad11cd) (w 0x2b1425d4a5594aa 0x2b1634f869d09b2 0x6b60d686b90dd1 0x8e2374c4771291))))) (q (q (q (q (w 0x1082657c2c90ce6 0x7ca260c4c10866 0x2c0452f4cb182e2 0x2c0634f869d06b6) (w 0x1ed634e87b50c95 0x1ed2659c1af02a5 0x172a3dac5a70ac2 0x32d62f485ed072e)) (q (w 0x2f465bc1150269 0xd6c1df8ac49973 0x32f616381f29977 0x266441a82f11092) (w 0x6dc00580c1026a 0x20d4178884903e6 0xbc44248cb91332 0x75c4f04cbf906a))) (q (q (w 0x1584435820103d6 0x17f44fa87b30c96 0x8d443686170a6a 0x219c141869d042a) (w 0x21bc14c829502a6 0x20bc1408cbf053a 0x30c5cb884905e6 0x30c1404cc1997e)) (q (w 0x331610081f09987 0x206c2ff84df1645 0x474088886d10c6 0x2c8e07d869f01ca) (w 0x21ac3a385a71551 0x218c66284d70972 0x2ddc1798415105e 0x1cd41f98b231092)))) (q (q (q (w 0x1a74237847710c2 0x2aa607d80c30d3e 0x21ac3da813714e5 0x1ed6179882f198a) (w 0x21240728ca510d9 0x19343d989f50f6a 0x3264061869d1552 0x206c60c87e48f6b)) (q (w 0x21ac2d38137027a 0x2124179882f198a 0x1ed430b886d01ca 0x1ed6061869f0d3a) (w 0x8543da813f10c9 0x54c4378cc11986 0x32fc14a829d0532 0x153214cc8670506))) (q (q (w 0x190c481886116c6 0x12e44a4874d08ee 0x206c43284df0206 0x218c09b813f01ea) (w 0x19cc33883f31092 0x1a7406182710c26 0x21b430a81550d3e 0x19cc42447b58c2e)) (q (w 0x1ed441a82f11553 0x14f4433861710da 0x217a3dac2990b0e 0x21944318c371976) (w 0x3ec08e881b0fca 0x4d409b813d027e 0x212406080050b0e 0x20d40be82f10042))))))) (q (q (q (q (q (q (w 0x306614c818d1647 0x11dc474c8e90c99 0x219439a84df10c2 0x4dc09f80f51036) (w 0x3266141869f0d3a 0x15a41e282d71201 0x1f0c32585270d12 0x120c23f88e10eae)) (q (w 0x12e44a4874b0e8e 0xfcc26f813501f6 0x326440d87e510ca 0x1a7409b813d027e) (w 0x71406182830d3e 0x30640c6829502a6 0xf1643387b50532 0xbcc2b4c171105d))) (q (q (w 0x47408d88490016 0x1ed60618c29026a 0x218a614c47710c1 0xa6460c83c50f6a) (w 0x21bc14e8b22878b 0xa6614c818d078a 0x21221e2c1190015 0x5dc417899305e6)) (q (w 0x264c42447b582e6 0x266441a817505e2 0xa644ca87b58f6a 0xa0410a82b6932b) (w 0xb545b988350b1a 0xc8c4c9884905e2 0xd4c1d683b10766 0x1d5c3638747122a)))) (q (q (q (w 0x3ec34f869d0ec2 0x212215bc85f026a 0x2dce50e8b23924e 0x2f9e5f387371326) (w 0x46c00583230045 0x149c15b8863022e 0x217c09a8be70766 0x139c2c3869f0d3a)) (q (w 0x47408d8b72856f 0x161c07d8cbb10c6 0x4f43f282b7026a 0x4fc43281371036) (w 0x265414c80ed01e2 0xa665b3832881e3 0xbcc15bc6771091 0x26560788869105e))) (q (q (w 0x21825b9c53b0ab9 0x20d25f3c8670616 0x21240a982f1052a 0x6e40d981931833) (w 0x306264cc1f303e2 0x1b1260cc1b90366 0x21bc100886b0796 0x20d414a829d02a6)) (q (w 0xbc440d87e510ca 0x21b409b813d027e 0x7bc33b866f1092 0x1a7464c818d1832) (w 0x3c443489950d3e 0x4d2362c96101e3 0xc0c2ae49958582 0x326662f81349833))))) (q (q (q (q (w 0x1ba634e83fd0dd1 0xc0c65fc9050e99 0x218439a846b0ebe 0x206c43284d90dd2) (w 0x4dc09f80f501f6 0x1b144348535026a 0x5540b9817110ce 0x20bc14e886f0186)) (q (w 0xbcc4178c9905e6 0x19ac424886d10c6 0x21c4061866d0cce 0x1072362c6c501e2) (w 0x19b442446e98866 0x1b1441a82f11933 0x2872078c0f110e2 0x3132362c1f30366))) (q (q (w 0x6340f84c4d8b86 0x6340f44cc18326 0xf2c43e4cc38326 0x1364416487d877e) (w 0x32ec427482d89ae 0x215442587e31032 0x3ec08c811b198f 0x45408b8cc69993)) (q (w 0x331e664800b01f6 0x7c2664c99310a1 0x1ed41b04ccb82e2 0x2c0498281199b) (w 0x124c1544ccf81ae 0xa040c68cd18292 0x2dfa669c15101ae 0x334c03c82a907a2)))) (q (q (q (w 0x1c9c0c6815103aa 0xa040b9832b03ce 0x21aa1e8c34101ae 0x21bc1d983dd11d6) (w 0x16c5bf886500f2 0x237c0a0880110ce 0x29942978ae491bf 0x237c06b84690292)) (q (w 0x79c19583d10386 0xa0c34f8ccf02e6 0x1c9c2348341021a 0x24c140809508da) (w 0xf4606b80f10016 0x31b4532848b1271 0x11a41a0832b040e 0x2f8443548df88da))) (q (q (w 0x54c14b886f11be 0x434141869d10ce 0x11a4237818d02aa 0x5cc04a846d0606) (w 0x237e06b80930502 0x237c0a881ff19a1 0x63408680f103de 0x25423480930502)) (q (w 0x333406b83d10016 0x35c00580930502 0x237e06b8ccc87a3 0x21c4475c35b1605) (w 0x16943dc866710d2 0x1a74297852b073e 0xe7e218881b0d3e 0x290227fc69d09fd)))))) (q (q (q (q (q (w 0x108427f8865073e 0x206c1f9846f0862 0x199c097439f90c6 0x24e614b81528f73) (w 0x1e424381ff10de 0x1ee4432814909fe 0xbec17e833f0842 0xe7c23587270656)) (q (w 0x2004424881b10c6 0x2407d80f110be 0x46c01f810f008e 0x318c1f9818d07a2) (w 0x35c13888df02e6 0xaa45638072807f 0xf64234821302a2 0x7bc03b81490a5e))) (q (q (w 0x5cc01f873711a2 0x11c02280f111be 0x63406b83d1021e 0x121c403403f84e2) (w 0x7cc591439f913e 0xfe1e88045007e 0x70a1e8c09d0bd9 0x66c61e85570b3e)) (q (w 0x924154814d0326 0x24aa393c1730502 0x924140403f807e 0x2c8c15481710f73) (w 0x7c459148df81e2 0x2b960c9818d158f 0xfc06b8be191be 0x31b63628152987b)))) (q (q (q (w 0x30f414b8b2302e2 0xfe01f800515ca 0x20d2521ca430269 0x30f64248ae585e2) (w 0x333642884d91031 0x14e2012c0b30049 0xe92059c6bd0eca 0xfc61e4ccf86b6)) (q (w 0x92412882c899a3 0x2c0db8cc30542 0x3c406a80d70266 0x846284cc399a2) (w 0x19cc0f98c51951e 0x2c1638135023a 0x334466181350232 0x330c08a8a229987))) (q (q (w 0x142c1504cc399a2 0x33560b8828099a7 0x4d207bc34d01ed 0x314400542bf857e) (w 0x32dc15f82c90232 0x330c4cc827101ae 0xafe66886730cf2 0xa0466882c51255)) (q (w 0xafc661899901ae 0xd360988148857f 0xb1c661892b1331 0x228215fccd1057e) (w 0x20b6416882109ce 0x33463fc86170fe9 0x185c34f869d11d1 0x19cc63d48e9890e))))) (q (q (q (q (w 0x1a7c34e896e98f7 0x1a7c590496f88fa 0xb240478cae9643 0x1cf639e8bfa995f) (w 0x7ca66bc5351079 0xbf42874cd982ea 0x20b44114cdb85f6 0x33760ba81f09047)) (q (w 0xf861f083e70601 0x197432f834b15d1 0x10ec17e8aea87cf 0x24b2575c3e70c7a) (w 0x72c0c28243070e 0x176434386850bae 0xbfc1f641cb8d4a 0x337e2b085d8925b))) (q (q (w 0x25c622889710749 0x1f611f807d16c1 0x7ba11fc5730bd1 0x2742984b6183a6) (w 0x1a64128865c99c3 0xd6c25d4ce38c6a 0xfa61f4830099cb 0xcaa3cdc79b0a91)) (q (w 0x339e2108b51000e 0x1f3e35285a70f9d 0x19640cd834b0b09 0x33ae0d3859099d3) (w 0xeb2676c57b0aad 0x10402d4cef87b6 0xbac0a882ec80b7 0xbb6073886485d7)))) (q (q (q (w 0x33c65a682e50d31 0x241629a89050fad 0x2c42679c3fd1801 0xe4a588c2f30206) (w 0xd242c24cf587fa 0x34c0b8802299ef 0x11dc23e880899f3 0x204c23c88aa99f7)) (q (w 0x121c4024cfd99f6 0x25c11d4805910e 0x278a305c24f0c16 0x278e13e8a810556) (w 0x2c0d8827703e5 0x2ba2540c0d3019a 0x33fe2988ce10692 0xc2c680c3af10bd))) (q (q (w 0x1a243e188d70a9a 0xb5467f84d10a5a 0x1a74315862d10e2 0x157c30a813b1036) (w 0x18f2681c86702aa 0x341632f843f0d1e 0xd242c085e503dd 0x341c68285309a0f)) (q (w 0x9ec0b98c9f1a06 0x2c0a981b11502 0x198c4f180d3019a 0x217a540c8610cbe) (w 0x14d4185886915c2 0x1f0c46b854b0a9a 0x33fc268852d0d12 0xb540aa817310ce)))))))) (q (q (q (q (q (q (q (w 0x18dc436887104f6 0x2a045cc8635049e 0x278c06680d30016 0x4ec40d88610d3a) (w 0x198c2af865f0c2a 0x15fc2578c9293c7 0x50433189e302d2 0x2c66284ae93c7)) (q (w 0x54c540c0cd01a6 0x2a681c29b052e 0xd0c1a78cf91486 0x4d40498cc50b02) (w 0xa5c0a98d030502 0x290e4f181410536 0x290c2b984af0d89 0xa5c0a981410556))) (q (q (w 0x218a521c9e30536 0x274433a887112aa 0x180c2a08cc58cd2 0x185434f869d0aae) (w 0x1a7c34e8cc48c07 0x14c41ad8912998b 0x40c3478633097a 0x1a7c15588630cf6)) (q (w 0x24ec4354cf990d2 0xb5434385a50b4e 0x1f0c67c866b10e2 0x17ec3d189f50e9e) (w 0x21a443686150d3a 0x21ac2d38b0a9277 0xecc0f881f50402 0x21c45c282d50a62)))) (q (q (q (w 0x24ec1fe88630cd6 0x185466288690a6a 0x196c301886710da 0xfba301c13b1036) (w 0x14c449dc2fd05fe 0x1e32585cb851532 0x14d434f83fd163a 0x2184301886499f3)) (q (w 0x181c54082808c07 0x504521865b0c06 0x278c14d829702a6 0x244c497460390ca) (w 0x169c5808b0310be 0x218c434810309be 0x1a7431686710cde 0x4d2303c2d50d3e))) (q (q (w 0xbf433d832d18b2 0x181c54c8b0b198a 0x185443082ab10d6 0x312c2f4460790e2) (w 0x181e3038a438402 0x218c1d98cf91225 0x19ac436853110d2 0x18ac34786330cd2)) (q (w 0x218430a86550c0e 0xd6c5354a8190ce 0x1dbc3a784bd06a6 0x14d408183fd0a96) (w 0x199c434886310da 0x2c0634f86690cd6 0xebc1a483d90b01 0x25404384429607))))) (q (q (q (q (w 0x341c09a81b10016 0x2f0a585c52d19fe 0x91c02784b907fa 0x1314095812d10c6) (w 0x1a2409a84d101f6 0x25e4585853109a2 0x1dbc3b486d50e9e 0x217c185854d0ee2)) (q (w 0x2c0443882d51606 0x2a0432d855f193e 0x21bc430869f0d3a 0x5043f2813b1036) (w 0x5c4027c86702aa 0x54c301817304ea 0x21944f1829b052e 0x11cc23c847b10de))) (q (q (w 0x2b94237886108fa 0x297419542479002 0x10840a882fd0426 0x7bc30884c10476) (w 0x11424388650282 0x2c437892b0236 0x5a40b981710cbe 0x9f413f860b012e)) (q (w 0x35c01f846b08d2 0xaac2378801048e 0x2014448403f95ca 0x11e4439424799fa) (w 0x93c13d44c59006 0x13bc1b684ce8c07 0x11941a18ab689df 0x2c0e58f854a900b)))) (q (q (q (w 0x2c2e45284791019 0xbfc27c85c90d31 0xaac01f8b22963f 0x11dc5ac8860807f) (w 0xd3c1a2866310de 0x5a40b8802f05f6 0xd16061846f04fe 0x1cd432f8c2910dd)) (q (w 0x3e44eb84370882 0x11bc09e8137068a 0x30f443280c304fa 0xfc1558b2301e2) (w 0x7ba01fc03f027e 0x10ec5d643458366 0x275e3318cb50cba 0xff45fd8bf10c01))) (q (q (w 0x65c0c881f096b3 0x6dc5008134975b 0x2f0e4c9892a9403 0x2fc664f8d07075d) (w 0x28025ecc2fb17b1 0x19ec5e18c2d058e 0x1dc24781489403 0x76c34c8a009853)) (q (w 0x10d4109840b147a 0xf34296807314ca 0x2342500c07707b2 0x32d2625c2fb06f6) (w 0xc2c3b34c598afe 0x11bc3318246998b 0x14d465f84bc99f3 0x4d265fc69f06b6)))))) (q (q (q (q (q (w 0x26ec22d4cfd9326 0x1a7c29a83fd0a9e 0xbec17f84a89377 0x1c760ed871c99ff) (w 0x1302584c45f1611 0x10c02c44c1812a 0x2a363528a8c80b3 0x1c4a681c3d5194d)) (q (w 0x1a9452f47138d46 0x2fee28b8bfa94bf 0x1e3266ac0d919a9 0xd1c5b7478d8a32) (w 0x2db628c8b6c96df 0x2ae21bec34706f9 0x1c5bc4ab98d5a 0x2cee3568b3a96f3))) (q (q (w 0x31ba3ecc5190fb1 0x1a9438f4c6f800a 0x31660a68c588e3f 0x1ac2484c6a91211) (w 0x14643bf46b18d46 0x2b5e3528ad68eff 0x268a559c5191565 0x145c60049a38a2e)) (q (w 0x32b63568cac9803 0x2bb24b8c51b12e1 0x146c5924aed8d56 0x27f635689fc964b) (w 0x2ff259ac5131669 0x125c1884bfd8a2e 0x31ee33c8c7a8623 0x1b0a55cc5151571)))) (q (q (q (w 0x145c4d246c38a32 0x1ea628d87a8934b 0x33ca3e4c6a30f91 0x146c3c44cf38a2e) (w 0x2fc648c8bf08f13 0x17222dbc6a90b6d 0x5c45bb45c983ae 0x2ff430b87ba9a0b)) (q (w 0x34261fe84fe8f77 0x2c3a685c5350a95 0x154461c4b0f800a 0x1a743ae4d0d8042) (w 0xefc3fc475d8d3e 0xefc40e4d0f9106 0xb543ae47df8fbe 0x1240eb81c29a23))) (q (q (w 0xeb40f78d138b3a 0x344601f8d109a2b 0x345e0f8816902a5 0xaac59181c303dd) (w 0xcbc58088609a33 0x5540f780451256 0x2b940b9886702e2 0x346440d82ab1646)) (q (w 0x17b42af8d150276 0xecc2f581f10b86 0x24d2197c2ab1646 0x1e41a78935827a) (w 0x1f940f781c30082 0x217c1978865077e 0x17b468a81f10b86 0xaac59183b30bd6))))) (q (q (q (q (w 0x1e417d8934865f 0x75c0e180410b96 0x96a49ac1f103de 0x160c053865305d6) (w 0x4fc09d827504ee 0x4d417d82ff1592 0x75c02285cb02a6 0x5a40b9800903de)) (q (w 0xa5c13e42eb83e2 0x54c17d822d0b06 0x13c4f14b018b96 0x19043bc84251892) (w 0x5cc2c183010656 0x5c400580cd02d2 0x346657282ab1646 0xb5429a8b030e25))) (q (q (w 0x1344589881b10da 0x338443782a90276 0xbf41a5857d027e 0x2c040a885c51a32) (w 0x2194175800b019a 0x24d43f283bf0776 0x5cc0b4817110ce 0x34540f8885f02aa)) (q (w 0x2b942f685eb0abe 0x21a41558b230766 0x16a175c32f10e2 0x1e417d81d50272) (w 0x1f940f78583069e 0x1c5c1d7885f077e 0x7c41d9817302d2 0x7561558ac680b7)))) (q (q (q (w 0x336a197c30b0a99 0x279c670813b0cea 0x5cc0b4858305fa 0x21942f585bb03aa) (w 0x2c8c1d98ae500b6 0x154a02dc2eb0556 0x6ec00541d5819a 0x154e0f881ef02e2)) (q (w 0x324c0b48b3302a5 0x24e238bc00903aa 0x15fc2f587170b7e 0xbac2a98ba500b6) (w 0x2b9415583b31646 0x66c2cd85e880b7 0xa040d9824902a6 0xaac59181eb1926))) (q (q (w 0xbae57280cd0012 0x15340a9855f1681 0x1cfc4378903052e 0x1a7c34e84510f76) (w 0x219c0b48155007e 0xaac5918ae502e6 0x1c5e15f88610506 0x217c1d885a103dd)) (q (w 0x21b438b83030616 0x19d433789d110c6 0xafc430866910e2 0x2c8c572817310ce) (w 0xd140a947178556 0xbac0b4871703aa 0xbae57282ab1646 0x1dbc42f87310f19))))))) (q (q (q (q (q (q (w 0x157c64f854b186e 0x218c433844510d2 0x2400385350bd2 0x219c0f8815510d2) (w 0x1c5e57e8612868b 0x3c415485e90caa 0x24d60668b13046a 0x24d44368a770689)) (q (w 0x70c29e815103ae 0x7c40f7817302d2 0x1c1558b2300b6 0xbac57280cd0012) (w 0x218415f82ce85d7 0xbae57280cd05d6 0x32d21a2c76710c9 0x1534431855f0cd6))) (q (q (w 0x1cfc39789030f1a 0xc2c09a80ad08b2 0x21a402d803f0d3e 0x5cc43381550aa6) (w 0x11449588610362 0x7bc0f881710016 0xaac59182eb15ca 0x1244958c9710be)) (q (w 0x5cc0b8800b008a 0x2c8c17581f103de 0x318a02dcae50556 0xafc13e800b012e) (w 0x24d61f98c6285d7 0x24e611d800702f5 0x22d2563c60f0a81 0x11aa580c8830616)))) (q (q (q (w 0x5a44f04b038656 0xf9a599c1f102e6 0x18bc3c943e782e6 0x5a40b883e70016) (w 0x1e4e58981f103de 0x206c5a0c10d0269 0x206a5d2c5a71a22 0x219409d81410c0e)) (q (w 0x21c41558b23174a 0x6cc0d888690016 0x54c15f886b03de 0x1954315829b052e) (w 0x9d40b881730cae 0x16c1558b230f26 0x8d4140460795ca 0x1c5c0054ba5819a))) (q (q (w 0x7bc0d981b10a7a 0x54c13882750c0e 0x16c3c982970536 0x2c8c0f8817302e2) (w 0x1e5a303cae50556 0x1d9a38bc22f046a 0x218401f869d015a 0xa5c0d981528f27)) (q (w 0xff465f827d10d2 0x258c00588630126 0x55409a80fb008a 0x219c185817102d2) (w 0xaac5918ae502e6 0x1cfc54a88688f2f 0x2b406684590aa6 0xfc34f830b0f2e))))) (q (q (q (q (w 0x5540f7860710da 0x2b940f8817310ce 0xbaa2a9c2ab1646 0x218406b892b008a) (w 0x5cc0f783a10aa6 0x2c8c57281f102e2 0x312c19645538556 0x54c0d98607986e)) (q (w 0x24c13e8cc3052e 0x4d402289630016 0x2b940b8816902e6 0x283a3cbc2ab1646) (w 0x35c0058a958092 0x154c42f8797019a 0x7c40b8817303de 0x154e1558b2315ca))) (q (q (w 0x324a3cbc3e704fd 0x2c0b880d317c2 0x2c8c572811b022e 0x1140054be18556) (w 0x34460b88cc383de 0xafc13e827f0126 0x24c68881f09a2b 0x34662d0837a9a23)) (q (w 0xec40f7838d008e 0xc0c185885f075e 0x19443d988d70a9a 0x1ed414188670ac2) (w 0x2f84140827d02aa 0x3444437803f0d3a 0x16c4358d1510c2 0x2b941558b230aa6)))) (q (q (q (w 0x34561a989a29a23 0x344406980cd1985 0x330e1558b2315ca 0x29aa4dfc69f137d) (w 0x15844df83030616 0x5540b9804910ce 0x218400581f103de 0x2b406980d7019a)) (q (w 0xaac5918ae5007e 0x154c02d886b10de 0x150202dccc3026a 0x2d9c2c245538b3e) (w 0xc0c4e245858aae 0x1a74662459f8abe 0x2d9e0ea815294d7 0x330e45a85611191))) (q (q (w 0xcb247dc69d11f5 0x1141d888d11256 0x168461b4cc58092 0x10c453c84209a23) (w 0x5c406b8c6308d6 0x15cc32e4d1b82e6 0x347e11682789a3b 0x2a690c30907fd)) (q (w 0x2e8a691cc9302e2 0x218c0818ba389b2 0x4e440d8d2306e2 0xfc34f869d03aa) (w 0x7fc0a9885f15ca 0xd4c02d89270406 0x4d413a81f283ab 0xeb439b80491a4b)))))) (q (q (q (q (w 0xaac06988de9a4f 0x158447d48df95ca 0xa04393815510ce 0xaac46f800b019a) (w 0xa0c4938ae5007e 0x924693886f01e2 0x7fc0a98ae5052e 0xebc181805b0406)) (q (w 0x217c1d681d5124e 0xecc1e583bd0fca 0x1c9e5b38d2283ab 0x47c0b8836f1439) (w 0x190402748fb8016 0x268c1a082a907ea 0x84c430832d02a2 0x218c0c682bf02e6))) (q (q (w 0x24c08b827d0502 0x4ec07d88fb000e 0xc0c1a98135027e 0x21941d783ad1426) (w 0x1f941e083c910be 0x16c572803f0556 0x7541d985cf124e 0xf260a08864809f)) (q (w 0x21ba027c1d5009e 0xd044df85610cc6 0x1c944338bf102aa 0x271c0f980ad10c2) (w 0xc0c02481351256 0xebc1d68d270e6e 0x5043f283c110be 0xecc572803f10ca)))) (w 0x13c493800503aa 0x9f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(7,1012735900909727103666564030482),(10,6937391252185562137352696987500616),(13,109412682498185),(18,46524764892700989860755427303318700039),(20,17833685210871661313736710),(22,95),(31,5973205051),(39,62127843303483),(43,9334975834338937225364),(44,111611974123661),(45,11811676219),(57,123709286916303),(62,1378133375638200343),(65,130869245464505973024653331),(78,132506252378321),(80,65289853396423623583121544),(89,4206317070397085155368),(114,1094477526070509718),(115,16912490593),(120,12416393279),(123,119309427933321),(151,623989789920938291659305222299),(165,222104838832168),(172,31131758528153741401669642),(173,13208413748962376736809),(207,66499000721096622287831191),(209,32340684347767820887670790),(212,113643749955256794804297784),(214,17531121683048928624328710),(229,63145794036037720617211347521329856569),(263,131953275027600),(264,128658296430691),(267,11585118260682304167978),(275,7160000111673110308158931550593053),(283,837771247731761298),(287,1121528814205984944),(291,1117015867252736089),(303,309521584070553927758970847288),(332,69823804974949734867583110),(338,136351858475160),(339,1085491219147604166),(342,109411771653769707727052827),(347,1925178),(351,14429921343),(359,101167351906451),(368,103914385932346),(373,569517405434962012344515870783),(374,16913268865),(379,1751934893556154414),(380,220457719136328),(392,9187568539678377894089),(393,6775131975356348764950071230414920),(395,1121523315976560841),(398,134154915610744),(407,13208337187767973437478),(418,67704568661266704762454038),(422,554663635456598577389639958668),(426,27506161805062804009533446),(432,8486326530506415587462),(433,32039633624114613744893962),(437,1914089222441615402),(444,1067481768373346442),(446,14564319433),(449,1630361895557636173),(457,104575551798932480008347677),(463,9150566928848098377817),(468,1058460275534569670),(482,102814740267142),(484,1187936),(488,1085495068646342832),(491,116562259992721),(496,123709286916241),(499,75264635363083714307678375),(500,1085484072456257681),(511,27506272503542194532073478),(514,13824811025),(515,34457559077345613054541842),(520,11409866798),(547,3099395317538511470598),(549,132505110683697),(551,1612380482732572742),(555,977398780709625990),(558,119311441748175),(563,9150670557827942711496),(583,119311441690777),(588,3481903),(595,136903761952921),(599,75264487681039784630943883),(608,133055739748507),(610,7896134288640320413774),(612,1135030266232520860),(629,37480131907821365445066780),(631,8302021236950171861131),(633,3023201),(634,121510733349021),(635,127008090284167),(637,123709890822301),(639,29319808829438024038457370),(644,8265136760399987286172),(645,136905573990569),(646,133056142303399),(681,16242204843),(692,100616522227758),(693,116008611299462),(694,116009685147786),(695,7627077366491404415415201427030088),(698,1085494518957547718),(706,9150666051479267508390),(709,129204361674891),(719,1040432130981437511),(728,111225898334040836526440525),(730,33853944816845430664527933),(731,61147003124512628533347499552801423432),(740,1080994218401956011),(742,1135039063399211180),(769,1103483076057931942),(771,70730646931632093517660294),(773,134704335896755),(787,62476312257366017395436919340032163912),(799,1135043461982617785),(845,38690090862203211029659704),(848,237503102304318),(855,213856219643910),(856,37783396492988639521259576),(857,213308745809960),(858,14698602643),(859,127008023109782),(860,222652312666118),(861,224851335921670),(862,224853617901608),(863,4722803383716721393726),(864,38689094629935189986885658),(865,38689574245281106435366974),(866,837765749569536138),(867,3547451),(868,4612122917624525439038),(869,216057524879400),(870,3514649),(871,3547417),(872,3186971),(874,3547421),(875,220455571390504),(876,3187015),(877,3186983),(878,17531343052985563827470346),(879,102816082608267),(880,3252597),(882,3350823),(883,218258695880776),(884,995415378779332754),(885,131949784834155),(886,9187577558973267247304),(887,127007620407462),(888,3547439),(889,14429667463),(891,3350835),(892,1121520016703504534),(894,1135037413930541228),(897,3547447),(898,172077059768360),(900,833265998702715032),(901,13960298574),(902,136904768684149),(903,7505387856700126030729720984199195),(905,14020088512500852293692),(906,3285347),(907,73448995856160252103032966),(908,222656742391880),(909,13356005721448725102666),(910,130307833077937),(911,309519165923766777377276010522),(912,111227595520068409375907920),(913,224306009833544),(914,64685206127272410331078795),(915,6789226074075735326858),(916,3383631),(919,3481935),(920,3514703),(922,118761685926041),(923,114363102093451),(924,1121528813870252208),(926,2596433184796368979650289248952342),(928,3514711),(931,3383643),(932,3416411),(935,3514715),(937,38689795628729638756933694),(938,563003285842886718),(940,819741449146253359),(942,37782916796574629567627293),(943,1558361479949893724),(945,114363101438023),(947,38689205292383034577305622),(949,3449191),(950,132502963167313),(954,198467486580808),(956,136904298930380),(957,9298244509318241820880),(959,32342381650910976496230442),(964,284758853980834210783664201807),(965,200664362090536),(966,100949254004974105169363023),(969,64683102702986070149554235),(970,3481969),(971,75264635363083714307678358),(973,35063091988392191936053318),(974,1532018),(975,257522660594037598166517596182),(978,8523206506205483950226),(980,264950301641537240492568870991),(984,623996742093032377856596467912),(986,127004801458239),(987,8892375597952793968813),(988,833266548525547670),(989,2596457950851484363689409118781496),(991,623996742093032377856596476104),(992,94905288935628472513347613),(994,209465555796030),(995,38690238436163497690366014),(996,309521584070576447955929595929),(998,11745443879),(999,37783101309060161110409278),(1000,15237433991633413128214),(1001,228707009282110),(1002,230906032537662),(1003,233105055793214),(1004,316947410474810426097557692478),(1005,190773858123838),(1007,7600761199081552486428),(1008,4612231007314721095705),(1026,8597218685024632193230),(1041,1135030266030686301),(1046,1135026963334570077),(1086,1080977166776803345),(1125,95667176218673),(1126,14832836817),(1127,13893189713),(1128,13893189833),(1129,118761685925959),(1130,1085489020191482032),(1131,3383655),(1132,9150621011627119288416),(1133,9150621011629736509529),(1134,9150666047626010296409),(1135,9150418318859038089275),(1136,3449209),(1137,316949224232533276310196650032),(1138,316949224343254281395974570032),(1139,13577312604388730871887),(1140,309521584070576447956130922521),(1141,2596457946922180315549132560752669),(1142,316949224343182218854134317112),(1143,13872496542763753201752),(1144,227057741840446),(1145,824250001340702771),(1146,1040449725517127830),(1147,194072393007166),(1148,4722803383716452892734),(1150,3383611),(1151,8855473062466563088465),(1152,3099395317540793450536),(1153,3481959),(1154,316947410622438425180156444710),(1155,38690090808160015501213752),(1156,36574286196931022201487422),(1157,136903694131305),(1158,100617260548153),(1159,9150666051479267770566),(1160,118211392749703),(1161,123709286916174),(1162,12765709902292852490266),(1163,113813212455110),(1164,11745444009),(1165,129205167055014),(1166,91277699689437103546294314),(1167,235304079048766),(1168,38689094494807957900247062),(1169,13960339527),(1170,12987016787982040104977),(1171,11677458491),(1172,119311240388806),(1173,14429905050),(1174,8265100726655300206736),(1175,13960339531),(1176,14020088512500382261301),(1177,13577348635934796931113),(1178,8486470661086043488339),(1179,118211393167510),(1180,599232499111751435999570624679),(1181,1080981022584717456),(1182,132502896615594),(1183,132506923163821),(1184,121504357154906),(1185,1139543212648366288),(1186,1044962122311065775),(1187,8338468814851498491950),(1188,38689205310399632647012378),(1189,3514721),(1190,3449143),(1191,316941969976585272188461531210),(1192,2842939),(1193,3416379),(1194,316950433268988321034756644893),(1195,1013431426891784399),(1196,1040449725382910154),(1197,139103322218696),(1198,1080963428250878096),(1199,287236849347507371761057022026),(1200,1925244),(1201,14698111110),(1202,3383607),(1203,1116994424494465176),(1204,2810167),(1205,3449175),(1206,3383639),(1207,309521584070549423609587621913),(1208,26599578134329822517215302),(1209,96768768712843),(1210,1040432131183337622),(1211,2892119),(1212,3416445),(1213,1121530462063755417),(1214,9187573042176412975271),(1215,36573880323514957748928556),(1216,1121496924475826326),(1217,96768768565387),(1218,213310893555784),(1219,100616656593031),(1220,1139547611231617208),(1221,13577884572536523063344),(1222,14698373270),(1223,842269349062525062),(1224,102814740201606),(1225,12550627462),(1226,102816351084694),(1227,12550586507),(1228,12215238719),(1229,153522700935649406041897353242),(1230,34758831188952051053969430),(1231,127005875372207),(1232,12987084341976316436560),(1233,27506309415048039130251290),(1234,34760011924706101771681818),(1235,16644055165),(1236,76473745672688418151997656),(1237,9335174030110500782264),(1238,127008023118031),(1239,14698569875),(1240,9335065932723656458447),(1241,1139547611231748312),(1242,16644055153),(1243,9187528005075795230806),(1244,16644833409),(1245,2332742054721546724482533413928982),(1246,1544791853705510950),(1247,257522661258232982507863982102),(1248,127008023109834),(1249,123709890977992),(1250,1044962120432017583),(1251,127005875364010),(1252,8486331036855090684078),(1253,8929260079443331440723),(1254,133055537406035),(1255,12550070355),(1256,15771295827),(1257,13208413754460270542886),(1258,8634085096041432768608),(1259,623997044324500793410673049772),(1260,102816149790859),(1261,1035943925054292115),(1262,1085495067505434797),(1263,972895731307430035),(1264,9150670557827942449320),(1265,5050877129616834651103041793024059),(1266,842274297670213779),(1267,132505715417264),(1268,8855446081008020537488),(1269,1080987070167130256),(1270,3383659),(1271,316950433158366405036788400176),(1272,3449203),(1273,3039547),(1274,3383667),(1275,132506721845357),(1276,118211460325511),(1277,833263249520951440),(1278,13577312604388663763017),(1279,41376927422658410936198717563786805270),(1280,2609500285394609650067811236648352043463000198),(1281,14429642890),(1282,102816149790893),(1283,12654745688531666354198),(1284,1085494518957400233),(1285,1918659564040838266886),(1286,3416435),(1287,1035945575932575878),(1288,100615448510598),(1289,12282159242),(1290,3121521),(1291,114363102060679),(1292,13651153631026661179442),(1293,1053944579265749130),(1294,1053944579131490442),(1295,132505379938511),(1296,1015914),(1297,14429667475),(1298,1261591),(1299,12282183827),(1300,13208332681418425950255),(1301,3121467),(1302,1400676665629884486),(1303,129206509420683),(1304,129207314800838),(1305,111225898279992692725637137),(1306,963870386017198219),(1307,136343267500057),(1308,1117027414004408500),(1309,3481963),(1310,12685009069),(1311,106390194929471083827028041),(1312,123709622509772),(1313,132506721837229),(1314,94904919870141509616984090),(1315,13355929156954310008879),(1316,3416427),(1317,2974007),(1318,8892339564757392785560),(1319,120410483581133),(1320,1670894292203814954),(1321,35063092006408789468790858),(1322,38689094494810157191938090),(1323,1085497268072218825),(1324,1612416766616289350),(1325,9187564044322335940742),(1326,1085491220020134095),(1327,14020088508102268911676),(1328,127007553347785),(1329,1925210),(1330,8302003222551797006486),(1331,136905573990505),(1332,106390195037559124554121241),(1333,255044967790932805512935759894),(1334,8154037394664548139070),(1335,1035925232752582790),(1336,11208441991),(1337,85770296074299),(1338,13577884617068354797616),(1339,14698070150),(1340,120410953146502),(1341,38690238350587407786033181),(1342,118761685573767),(1343,15100141615),(1344,1526548910479407255893062874805703028869610487305447366685),(1345,13624328331),(1346,116008879734918),(1347,121510196502728),(1348,1044953869195321459),(1349,8302003220902328230038),(1350,13577366650333239574576),(1351,118211594215559),(1352,599232499111764944048062873734),(1353,121510599155912),(1354,8486466158037581258886),(1355,13208386729563971436582),(1356,9298280542513307254996),(1357,102261762416683),(1358,76473708761179823231574216),(1359,123709823844433),(1360,132506252337354),(1361,9187577559523492823249),(1362,38689094494810157191938074),(1363,38689094494809606832078874),(1364,1990714),(1365,316949223531480426020239458329),(1366,132506252337350),(1367,118761685926023),(1368,1121530462130856089),(1369,284757342233196325944452268058),(1370,15975159621249294188566),(1371,8486475169637500305608),(1372,1585329197751697487),(1373,109413756493959),(1374,1121523865061089449),(1375,75264635363109005894017224),(1376,1121520017039089872),(1377,8486331036855090659496),(1378,29319808793404828972982298),(1379,15705333939),(1380,130307229155533),(1381,13208413754460270772294),(1382,824256049930616982),(1383,950360688727310483),(1384,1121523315976634537),(1385,1044962122311065769),(1386,1121523315976364201),(1387,37783212016548400826384464),(1388,8560329705974331457736),(1389,1040455772629418119),(1390,13577853047339735679056),(1391,1121530463808970968),(1392,129206576603275),(1393,15200693630821596889168),(1394,12214329403),(1395,1058469621718966472),(1396,1080992019110232231),(1397,623997044361407791257462669479),(1398,36574286156395327020269648),(1399,132506923425997),(1400,75264118786712700272099528),(1401,1228827),(1402,4722803383716721328190),(1403,9298244509318241714380),(1404,1040450275608510671),(1405,1121528814205984976),(1406,14161199251),(1407,1728659),(1408,9298194954321929101383),(1409,69521204589668203077222534),(1410,9187573055923462799573),(1411,121509995208909),(1412,119861331779735),(1413,8634085116382599127127),(1414,127558852591655),(1415,981886983818403975),(1416,316941063208429071974319644701),(1417,133603012305043),(1418,76171514199766513923891408),(1419,100615380738099),(1420,1878060425422848074),(1421,9187573055923462873301),(1422,1508769654561849426),(1423,626471413208890032881357258924),(1424,227808473537925018619830550550),(1425,12483674175),(1426,2170475350252355925755882562535503),(1427,4650209049288385189583074884517069763633700946),(1428,8486466158589753491590),(1429,8486466158589753491595),(1430,4746653365566915466453483746058440),(1431,579425459663930110651060027592),(1432,517286693199637728055689100903967705489437),(1433,9150670557824788332719),(1434,12618009843415447429145),(1435,4381495706021261461097490666356870),(1436,114852675792881974466011165),(1437,111225787599529900205940815),(1438,75264524642109967228846280),(1439,118761685434451),(1440,10537320595),(1441,136903694680181),(1442,111834825765742652951044146),(1443,3039579),(1444,128457260727661745998151750),(1445,856719797112265680849350508615),(1446,139103053611165),(1447,11812593707),(1448,8929206035155875692742),(1449,8929264583050610270409),(1450,1085494518957662409),(1451,1121523315976626377),(1452,284755831186615783449415794710),(1453,132506990485703),(1454,213856823689222),(1455,12322848430735546228806),(1456,103915661418669),(1457,118761685434439),(1458,534854176828931903333271257224),(1460,1040450275608019079),(1461,828762947153215635),(1462,103367400792108542938767439),(1463,1089990971021205705),(1464,1094477526137757862),(1465,1094503917571063974),(1466,8560329705972183711912),(1467,8929061901822569136274),(1468,1089998115900416135),(1469,136905572950073),(1470,1121528814004502732),(1471,136903762043084),(1472,130306356682952),(1473,8560329705974532849870),(1474,9298280542513307295960),(1475,76171514204273961841959128),(1476,9298280542513911234761),(1477,8892389116998885998797),(1478,1139547610493149365),(1479,9298280542512233455817),(1480,38689906390261073732845630),(1481,316947713149059253364725530686),(1482,127008761233513),(1483,842273746773524627),(1484,1121529912375042229),(1485,1135041812513849533),(1486,1121523315305275561),(1487,9335174030111171870889),(1488,1121520016703463627),(1489,316941969976580766938626760730),(1490,133602945056915),(1491,230284353173706338266110836742),(1492,75264192600716640590938286),(1493,9187573052624927908041),(1494,15637799081),(1495,1044962122311327951),(1496,13208765036330985783399),(1497,1121515068766748853),(1498,9335174029561080512725),(1499,134704336044232),(1500,921139219441970303187357958226),(1501,1139547611365736648),(1502,15089954596491553226758),(1503,1121523865061097589),(1504,9187577545777651245257),(1505,118210050842758),(1506,127006881923177),(1507,1094493471136735379),(1508,1085495067505434827),(1509,9187564043225576104141),(1510,130306088231117),(1511,76171514199766512648708300),(1512,1094493471136465043),(1513,1094503366003351690),(1514,1085495067505270953),(1515,9298244509318241714379),(1516,1135039612953682121),(1517,1135040712935071945),(1518,12618469214426132832278),(1519,1121530463137759433),(1520,1117013114513514555),(1521,106390195037559124554080336),(1522,13355924648406880313355),(1523,126458199138375),(1524,1089990971155439762),(1525,1058472920455176331),(1526,1040450275608486035),(1527,9150666051479267909830),(1528,70428415458710187276583046),(1529,727942899128487870845396770822),(1530,1121530463137489065),(1531,13023977838920633810992),(1532,316946806048821131826755403793),(1533,12618090910408166268950),(1534,12618090910408166268998),(1535,111225898316026437949849648),(1536,27808651550416138681237526),(1537,12802319643320634392602),(1538,9187491979034602635471),(1539,9335174027911947329752),(1540,1139547609419415733),(1541,1121523865128444088),(1542,134705007132872),(1543,15975159623998677270554),(1544,8892375600151817486536),(1545,1121528813870399686),(1546,1121520016837714127),(1547,9187582063123053093072),(1548,127008760971335),(1549,1135041812513890484),(1550,1121523863249158325),(1551,8929061902373466046630),(1552,127006881423459),(1553,132502896590993),(1554,1085497816351367338),(1555,1085495617328111782),(1556,67707852753736056270364828),(1557,981904030141407378),(1558,1035927981598785670),(1559,8634058125577939419274),(1560,9187564045425740357849),(1561,132502896558225),(1562,1085496716772638891),(1563,1053962173465280650),(1564,1049465169229701254),(1565,13355929156954645700650),(1566,12483739711),(1567,1085497266528559277),(1568,94905289007702009469853725),(1569,1634898480936575074),(1570,1103514961828012178),(1571,13577871061738244931632),(1572,972895730300936330),(1573,1053962173465305226),(1574,9335169526511208620205),(1575,986390584720933002),(1576,73148055835466941607329927),(1577,73148055835488931839885447),(1578,98416425255046),(1579,70730646787499311108415622),(1580,9298280541963685331113),(1581,986402129056063623),(1582,9187487456740995465360),(1583,1053944579131490459),(1584,114852675792886373519163437),(1585,8486470663288824971398),(1586,69521315270132641979064454),(1587,8633913996643820191879),(1588,1040432681274695830),(1589,14430101639),(1590,6862999539571422969994),(1591,7933036814229268979851),(1592,9187577559522083479729),(1593,8523413684433464967302),(1594,1040455773166624934),(1595,1612398074918617126),(1596,69823804979453883109982342),(1597,968382784086392978),(1598,13651113095329265180727),(1599,1062978720112394410),(1600,8855446083207178027152),(1601,1878064824006098994),(1602,15975159617400802197542),(1603,93695994050526330485137446),(1604,1008885487811289135),(1605,9187577545776375971992),(1606,118207567044679),(1607,113643749973274493660758072),(1608,12282183818),(1609,101167352037514),(1610,1121528813870399654),(1611,8892366589103936454790),(1612,2072634),(1613,109412029912708484048576559),(1614,1053963823470960778),(1615,1049465171377447046),(1616,1035947225669755014),(1617,1121523865665282232),(1618,13651113095330943262770),(1619,1121528814205796553),(1620,111225898279992691517685777),(1621,113257281757265),(1622,13577731441903123890273),(1623,56826413423925238221193367),(1624,100617059385479),(1625,842272098110234792),(1626,9298244509318241452204),(1627,12550586515),(1628,12550611091),(1629,264948488215860274008162517009),(1630,102816082608283),(1631,19109822912278910582534009236425588762),(1632,12416573609),(1633,9298276032309361516649),(1634,8486434619646050132102),(1635,4746593925704502560102323145138234),(1636,1008891537675518010),(1637,100617126535303),(1638,8264979100320718872634),(1639,100949253964441708053258310),(1640,9298248963432396005392),(1641,75264635254997872939532440),(1642,968374537145409671),(1643,8486321992267675230262),(1644,127005338452103),(1645,1135028616763613340),(1646,127005405601927),(1647,111225898316026438285582384),(1648,1085491220020134100),(1649,9335174027362191507637),(1650,104576031423286146071388186),(1651,4908912642396202648349303235002568),(1652,131957033476281),(1653,13355929156955920621615),(1654,1121523315976249510),(1655,123708951314577),(1656,9335151509361906786461),(1657,34760011924705551143452694),(1658,856689267271199337875698573341),(1659,1117024664621293736),(1660,8560298174177856389209),(1661,1008889887535603799),(1662,12550586502),(1663,1008925627905581208),(1664,13960265806),(1665,1121528814205788361),(1666,73146875099735434166681735),(1667,8597218681173656813736),(1668,284755528844466903999616098330),(1669,13208386729564038815782),(1670,128106460790951),(1671,9298086833846011830353),(1672,8043712772873949372554),(1673,130305752514731),(1674,61356343049228447222644762),(1675,824257699667894444),(1676,981896882577301642),(1677,599227966377878711080930566290),(1678,1121530463808970936),(1679,6789226077373867409555),(1680,255043154365291878823684554758),(1681,828762948495360138),(1682,833266548122927258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523274,get4 s2523274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f20eac3fd1345 0x1c4a1fac65d049e 0x158446248fb85aa 0x33d44a04b679162) (w 0x1a74472494189a2 0x13c02d81f5007e 0x5c4069827891cb 0xfc34e88e299eb)) (q (w 0x238e027805b03ea 0xaac00581710d89 0x21a2693c92715ca 0x137c1c98a5f13a2) (w 0x46c40d886305aa 0x25e43c78747021e 0x349457247918f22 0x195c5404d25924e))) (q (q (w 0x25045fd8699015a 0x218c438866710da 0x43c08d87911036 0x252c49288651a4a) (w 0x1e3c3cc896d0e8e 0x76c0ec803f0d3e 0x349c00281ff0fca 0x54c49381d1138e)) (q (w 0x16c0c98ae5052e 0x32fa3c8c2bf10c2 0x21a41fe885f0616 0x11c3348863141e) (w 0x1469280fb0236 0x21844e388671a4e 0x7440f98155057e 0x54c333886d124e)))) (q (q (q (w 0x16c0c98ae5052e 0x21a45418c7e9283 0x7d44a08871151a 0x271c69381db009e) (w 0xa5c0a9892703a2 0x1e4402d819315ca 0x1e440998d248f23 0x2b9414b815303a2)) (q (w 0x21c23c8c05b0326 0xa642ae4941951a 0x54c15586c48533 0x1e440048193052e) (w 0x2a06572805b124e 0x21b43c786671281 0xd6c3c681d50e52 0x13c02d81f5007e))) (q (q (w 0x274468a49418616 0xc2c4a0886918fe 0x1de45444941807e 0xd9c438886d12aa) (w 0x181c334866f13a2 0x250442f8a0f17e2 0x434431881b18ba 0x219c09a80fb022e)) (q (w 0x240668a8102e6 0x7fc0ed8791000e 0x218414b815303a2 0x1a7415f819310de) (w 0x249c02d8ae50d3e 0x25060668b6a8f23 0x2a060028373141d 0xb3e6918a13059d))))) (q (q (q (q (w 0x341c541cb8d02a5 0x31fc1d681db0b9a 0x14662891906e6 0xbc24d8b6496d7) (w 0x280403b814913d6 0x24ac49b8737021e 0x331448c80d704fa 0x28061678b6b000a)) (q (w 0x1dc2e789e90cc5 0x27a61d38ca300b6 0xebc59583410cc5 0x28045078bf113d2) (w 0x217c1678005198a 0x173c493805b15ca 0x21c431587968683 0x21b422c8a8d015a))) (q (q (w 0x1ca41fe896b0f1e 0xc2c3c689710e5a 0x7d4572803f0d3e 0x13c2e7892700b6) (w 0x182c1f3462b86b6 0x9f413f817118c6 0x249c57282ab01ae 0x6ec64947978b9e)) (q (w 0x1e5462349e983ce 0x11441a9873f0b46 0x19bc4e8853f12e2 0xc2c315886913d2) (w 0xd041d0879710c2 0xfc34f869d0a86 0x249c02d81f515ca 0x27121a0c863009e)))) (q (q (q (w 0x1df40cb896b17ba 0x14cc2a085950e2e 0x1a7c1d0835b0532 0x2b940b9805b007e) (w 0x6844348861124e 0x219429789e28c57 0xeb41d883030f26 0x271c024862b10be)) (q (w 0x2b406980d70b16 0x5cc634827b1926 0x2b94431834110ce 0x84a1a0c04f124e) (w 0x15040d8862b95aa 0x19c433a89c700ee 0xdc44958a0f075a 0x217c16780050236))) (q (q (w 0x84c0a78c1e8f2f 0x29ac43281410ce2 0x2184563829910ce 0x9ec002892b015a) (w 0x74450d804504fe 0x13c01f82ab03ce 0x173c1a087970742 0x278e572805b124e)) (q (w 0x176c1d285890a9d 0x1cfc3ca872f1206 0x4d40aa80ad08b2 0x1a7c34e811b03e6) (w 0x249c02d81f5007e 0x289a2edc30b009e 0x348a4f4c00b12c6 0x219a500c9e9000e)))))) (q (q (q (q (q (w 0x1e5c4f189c70bb6 0x46c49588610b9e 0x2b9402d83411402 0xd0433a8869124e) (w 0x221a1a0c79110de 0x22a42edc89517f6 0x1e5e1ad84bc8f23 0x31fc236886907e6)) (q (w 0x84c18581db10c2 0x21941d8814110be 0x218c6918529008e 0x4d407d8be11282) (w 0x235c4a589d30606 0x17743c787990e8e 0x5540b481e70ac2 0x1a74634827f10ce))) (q (q (w 0x7d4572803f0d3e 0x13c2e7892700b6 0x219a3ccc3410c82 0x9242b0828102e6) (w 0x3c40c982a911c6 0x16c57287990506 0x1e661a08641124e 0x250643283030ecd)) (q (w 0x84c4338141138a 0x238c0a8855f0ac2 0x1a7414181930552 0x13c2e7805b007e) (w 0x30c1a08641015a 0x1e6406b8861124e 0x15042c248e395ca 0x183c2ab49e38e2e)))) (q (q (q (w 0x278c0a781970476 0x9ec2e7805b0556 0xd0432081f311c6 0x334069800b0b16) (w 0x238e4938ae50f32 0x177418587d10f1d 0x219c662856110be 0x1a7c34e81f311c6)) (q (w 0x13c02d81f5007e 0x2c4938341015a 0x35c43080cd01a6 0x21b23e8cae50f32) (w 0x17cc29988e38c26 0x235c22a854b07e6 0x18542ee878f12da 0x9dc43388e50ac2))) (q (q (w 0x21843e8815502e6 0x7d401f869f0d3a 0xd04027892700b6 0x2b943cc80d7015a) (w 0xa0446f8a10809f 0x2b946498249052e 0x21ac102820102a6 0xd0602d8927009e)) (q (w 0x155c14c85e50759 0xc0c3c988648be7 0xeb41d883b307b2 0x114495804910d6) (w 0x5cc027834103e6 0x27123c9c92715ca 0x5cc2f286ef0652 0x16442d28a568f33))))) (q (q (q (q (w 0xca422c873f1476 0x21ac01f869f0606 0x2b944958861009e 0x237e1ad85948fa3) (w 0x19c43d9886313da 0x1f444e2855f0ca2 0x162c434803f0d3a 0x1242f985330342)) (q (w 0x2b414b886f0506 0xa043c9879910be 0x81410081530492 0x140f980451256) (w 0x13c43581730682 0x9ec572805b124e 0x24ac2f98541045e 0x162c0f98049008a))) (q (q (w 0x8140a98341000a 0x2b940b9886b0402 0x1946027892700b6 0xe762f3839d15ed) (w 0x1e323c9c3bf14d5 0x19bc434839d0766 0x1cbc333867110c6 0x12c22c855f0e7e)) (q (w 0x5540f380ad137e 0x8bc005827b04fa 0x54c01f869f1626 0xc2c02d82050402) (w 0x21ac4938c9710be 0x21843288867009e 0x21921cecae51256 0x16f402e813b0f26)))) (q (q (q (w 0x1944433803f18fe 0x21ac10387e50402 0x218402d8927009e 0x347a2decae51256) (w 0x79c0dd800b1426 0x284c2de804a8f27 0x54c3c98135015a 0x217c02d82050402)) (q (w 0x249c572892b192e 0x16f6328804f10d6 0x1b2c2d7866b10e1 0x218c03281650dc6) (w 0x6842c8859506b6 0x15240aa818303e6 0x1cfc4818a3b0a9e 0xfc179869f08b2))) (q (q (w 0x8f410387e505e2 0x21ac102820102a6 0xc2c02d8927009e 0x14d4572892b10c2) (w 0x28940b2c65110ce 0xe7443685bd10d2 0x13c4358c9710be 0xbc6572892b0ca2)) (q (w 0x1e34179c3b30f7d 0x107443182fd05fe 0x1cbc30986670ce2 0x11640b2873f10da) (w 0x14f409a80ad019a 0xc2c01f869f10d2 0x19444338c9710be 0x954124892b10c2))))))) (q (q (q (q (q (q (w 0x54c57282f1052e 0x13c43582050402 0x162a1cec05b124e 0xe7409a8a1304ea) (w 0xbc6572892705e2 0xe941d985990bcd 0x26fc39f855f0e5e 0x55442f830b08b2)) (q (w 0xfc34f858b06e6 0x2184493804f10d6 0x4d40568ae51256 0xe76328886706a6) (w 0x19c41ba838d1791 0x5944df886d0abe 0x21ac01f83a10616 0x2b44958861009e))) (q (q (w 0x7cc0aa839d10d2 0x4d44938a130092 0x2b94328886705e2 0xecc1ec834482cb) (w 0x13c435803f0d3a 0xd145ed8724868b 0x2b944dd886d0cce 0x2184493804f10d6)) (q (w 0x18c4309434590c6 0x2fec1f9886d0b7b 0x14a43ab896d08aa 0xecc1ec8a1f10ca) (w 0x218c1a28303075e 0x9dc0b2885f06e2 0x21a429e81f302aa 0x2b4509839d0092)))) (q (q (q (w 0x24ac43082f1026a 0x2b9401f869f0d3a 0x8040a9865110ce 0x249c027886b040a) (w 0x2b1440d416580b6 0x219408b810d10c6 0x11c1d983d90016 0x21ac1d883af06a6)) (q (w 0xbc60b280fb009e 0x43c0a48c2901f1 0x35c13e82cf049a 0xf3c64b802f057e) (w 0x2b941ec83a7067e 0x8040a982070ca2 0x249c027886b040a 0x936178816500b6))) (q (q (w 0xd1634f869d1745 0x268a1cec2bf04f9 0xe74430860713a2 0xd4c116811710c6) (w 0x1cdc1d6800b1426 0x217c1788303049a 0x54c3288ae5007e 0x13c43582050402)) (q (w 0x59407d805b124e 0x19bc29e8612849b 0xbc61168b1304aa 0x26941ad84df1441) (w 0xbc20eac03f03aa 0xc2c0ea886d012a 0x43443088631036 0x2b9400582eb022e))))) (q (q (q (q (w 0x8040a9865110ce 0x249c027886b040a 0xe840b280fb00b6 0xfcc4d142eb849a) (w 0x21a429e835b0c26 0x954430830b0cde 0xfc117827d073a 0x54c328886715ca)) (q (w 0x13c43582050402 0xcaa027c05b124e 0x108c2108d1b05fa 0x75202dc92715ca) (w 0x318c43042f18616 0x13c436805b05e2 0x43c0f988631036 0xbac00480450236))) (q (q (w 0x3ec3288867124e 0x13e12683a102ca 0x1a243af86150c25 0x199c43882d509be) (w 0x1d244bc854f0a66 0x55413b886d1206 0x206c0ea873f0e76 0xc2c22c81f310c6)) (q (w 0x2184022811b021e 0x13c05680d71426 0x1a740b280fb049a 0x219c572803f0d3e) (w 0x21c201fc9270ca2 0x5c41a0404f89ae 0x249c572803f000a 0x16e21a8468807f)))) (q (q (q (w 0x9f20b2c34f0061 0x8ac0a941d58196 0xbae21a863c849b 0xbc63fa83c110fd) (w 0xd064618617117d 0x1b72318c3c115ad 0x29c12d41c7838e 0x1b7630b88448ca3)) (q (w 0x1b8e52f8a151519 0x1492392c7951519 0x7413e4227844e 0x9f23afc23316e2) (w 0x1e4e00e816d049a 0x1a7e34f869d14d1 0x1e6631984390cbd 0x1efe1a483470cc5))) (q (q (w 0x1f46119822b0c79 0x7c2472c3fd1649 0x34413e492782d2 0x26fe0b9827a9377) (w 0x9f413f816f0499 0x1a8c3e2871293c7 0x280660d86628f8b 0x35c6344a118cba)) (q (w 0x287402485f2942b 0x2de40b989c703e2 0x88413445f38a82 0xa5c14d815284d3) (w 0x29a6116827a9443 0x2dd2472c53511c9 0x14d444b4a6b8ae6 0x21dc1ad8894958f)))))) (q (q (q (q (q (w 0x33ac525826695cb 0x88417a853502be 0xe1421487749497 0x17f419b81870ae2) (w 0x152c2a785950c02 0x14d40d38a4b03ca 0x1bfc51d89030932 0x88413386fb141a)) (q (w 0x7c224cc2f502be 0x19c43f477582fa 0x57c3cf47f58fea 0x292e05684688f3f) (w 0x23e25b2c6ab15e9 0xfc6434b6b8d56 0x2e8e34985e896e3 0x1f5a5e4cc850d41))) (q (q (w 0x2a925eec03f0d4a 0x322443b4aa5807e 0x30a621d863e97c3 0x9ba623c0c10269) (w 0x18d44dc421f843e 0x3346914c5d85da 0x31f61fe8c7c990b 0x8a431286f70f5d)) (q (w 0x232c43542298482 0x321e2d38cea8def 0x27ba4b3c15112cd 0x12ea644c6a50782) (w 0x138438c4c039806 0xf0e1e185b08e33 0x138627284e10e45 0x1c622d8c483147d)))) (q (q (q (w 0x17c460f471989ca 0x2b6e0ba8ada947f 0x59e0f2801102cd 0xa1e14582870d79) (w 0x1b6c0b34ca38b66 0x24bc2ca41678d66 0x32fe0b9891a8db7 0x149a662ca3b0b21)) (q (w 0x5d450e4d1589ae 0x15b61b8856c9a37 0x33f268fc3710759 0xfc4784d2582e2) (w 0x33b60b58cec9a4f 0x34a611f81d71969 0x34ae2d38cc517b9 0x54a607cc0f0d41))) (q (q (w 0x2d6c1d74d2d8402 0x27de2af89f69a5f 0x30da698c70316e1 0x30b40028d338042) (w 0x163425d4d3583e6 0x2c6c04e458d8d16 0x293e1e68a4e8d17 0x345635283cb1a29)) (q (w 0xe4a69bc0730a61 0x10a43144d3989b2 0x34f62be83d09a77 0x2a92522c03f1489) (w 0xb443594aa58442 0x234464083ac9a7f 0xfc26c8af49903 0x18542378ade9a83))))) (q (q (q (q (w 0x153c19b85709a87 0xe6c180454f8a96 0xa2c0ab82668737 0xa2e2d385d884cf) (w 0x15c601f81a714a9 0xc024cdc03f1335 0x18cc50f4a558b82 0x17f469d86009a8b)) (q (w 0x351e2dd85ea9a77 0x17ac2f685c516f9 0xf8e1f183e896fb 0x69c15843e996fa) (w 0x352e29a86009a93 0x353626882cb0d31 0x197a6a7c6670a81 0x2e3431a85810696))) (q (q (w 0x2b4e0cd8ad29aa3 0x16523c5c78b0b71 0x354e29a87d31492 0x3556125825104f5) (w 0x307a523c35b148d 0x275c2f44d5782d2 0x21c43aa886293af 0x356e3aa88389ab3)) (q (w 0x357646484d7113d 0x22026afc3030ab5 0x14942938477077e 0x28160ff8a049ac3) (w 0x7846b1c1f1105d 0x25220f0c1f502aa 0x7fc0f7494988de 0x7740ec823e9acb)))) (q (q (q (w 0x35a6611886a9acf 0x358429284770fed 0x20ac3ef8be29ac3 0x23246878be29ad7) (w 0x2f8e6b08d6b09ce 0x1fca6b0c34f005d 0x1f9e43e87e7077a 0x200243ec43f0fa1)) (q (w 0xefc43a4d6b88f2 0x149429484d71adb 0x10e41a584a89adf 0x17b26b8c65f0cba) (w 0x35ce1ee857f0416 0x211a51bca371001 0x5546af4d5b9ab6 0x35d620287e49abf))) (q (q (w 0x7c26bbc203124d 0x62c5ba4d79959a 0x82410581529af7 0x57c18589049afb) (w 0x1242ce83789aff 0x21a43c6886686f3 0x2aa2cec85f10c6 0x2ae26c0c0870882)) (q (w 0x1faa5fbc3bd17ee 0x1e126c1c7f909ae 0x40c40e4d858d5e 0x5bc60f4d8790ea) (w 0x362e2b986629b13 0x1a1434483890b69 0x36363aa88468b6b 0xcaa6c7c6330cbd)))))))) (q (q (q (q (q (q (q (w 0x8bc0ea4d91800a 0x1f4432f4d93852a 0xc36981089b2b 0x57c19740038102) (w 0xcbe52c86628213 0x1b4e11083fd0c01 0x347252cc61518f9 0x41c35c4d978c5e)) (q (w 0x2e544734d99820a 0x1c1414948e78606 0x1c160aa8c188527 0x11625cac3f7088d) (w 0xae260cc4551a42 0x27ce34e860113e6 0x206a56bc5a715ad 0x170457d4d2189b2))) (q (q (w 0x36760e881529b37 0x2dc26cfc15f1a15 0x11dc34d4da182aa 0x361e6c3884a9b47) (w 0x22026d2c3cb11f1 0x216a6d3c803090e 0x121c3ee4da9890e 0x149c6d383bf0fee)) (q (w 0xa5c6044da78a4a 0x205424388c89813 0x36a66d487fe9b57 0x14a429284d71a1d) (w 0x369c26b8daa9b5b 0x205423c88929b5f 0x36be6d78dac9b63 0x12a26d9c4791015)))) (q (q (q (w 0x10bc3134db58c6e 0x24241e3838711c2 0x2dac35f87d50ac2 0x22841cf8d6e8c4f) (w 0xe7e6d38daf1b06 0x369e13a84630ab9 0x141a6d7cbef08d5 0x14c0984db7872a)) (q (w 0x36ee00d80789b73 0x36f646186b1117d 0x25626d7c31f1b5d 0x33dc57c8b530ada) (w 0xc7c5d78bef121e 0x84548456d8b0a 0x36224acc9db16ee 0x36f44604b53829e))) (q (q (w 0x1fcc66888ee9b13 0x11aa3f9c7f711fe 0x158448348ff863e 0x36f618f892899a3) (w 0x18ea666cccd109d 0x32d202dca3900b6 0x118422b4dbf8aee 0x18442344457803e)) (q (w 0x28ca6e0c0cb03aa 0x840bd4a338ac2 0xbe42d989fc9b87 0x188c14887070dae) (w 0x1ecc47789070c42 0x23c43c785610786 0x2b0c49c8c1e8523 0xf0e0fd8bf885f3))))) (q (q (q (q (w 0x1f1a2d9c46f14d9 0x65c2ab46218b4e 0x10dc07c416f82de 0x343c27387de8c47) (w 0x203c23c888c8e0f 0xecc1d787e68f8f 0x23be585888a901f 0x1fe63fc8da51185)) (q (w 0x24e63fd8479103d 0x29b600581771925 0x283a484c6171211 0xfc3aa4b0b808e) (w 0x2a3c22e8a7c97f3 0x1fdc03388809b4b 0x5960ce81649b8b 0x2f6a12cc2591b01))) (q (q (w 0x35c1ce4bdb8cce 0x1bde0ef86f6873b 0xad2159c03f0565 0xfc15c42b5807e) (w 0xac601f82b08573 0x1f0217bc03f05ed 0x146466747c1807e 0x34e62888d38999f)) (q (w 0x16c21fac29707e9 0x1aa466f45158a2a 0x337e2888d148b63 0x300a519c6a91465) (w 0xbf469e4c03807e 0x2a9e01f8aa69a2b 0x1e7a476c6ab11d9 0xfc607479f85ea)))) (q (q (q (w 0x1446288873c981f 0x2cc228dc51b1afd 0xfc663473d807e 0x1dd60a687749663) (w 0x3062289c51317c5 0xfc1344be38a2e 0x1456355851484d3 0x3392133c2f504cd)) (q (w 0xfc6a445198a32 0x2e3e1a38b8e9833 0x1eea5fbc6ad17ed 0x145c5ac47bb8d46) (w 0x27be35289ee8a2f 0x146a1f4c20907d1 0xbf4496451b85ea 0x1fce1e587f2925b))) (q (q (w 0x2f0a3fac3fd0fe9 0x2d6606b811d18a2 0xf0a628c1d702a5 0x1f6c69c4cc78ac2) (w 0x1d245068b2699cb 0x19242a285fa964f 0x26943a588e113e2 0x2a7a2a2c3fd0972)) (q (w 0x14d428b4d3d89a2 0x16c63ca85b09a93 0x330a6bfc431099d 0x1f12661c9070d62) (w 0x22ac45488ad1046 0x2fec18588969b03 0x24c40594dc788b2 0x2ce2d38c871266)))))) (q (q (q (q (q (w 0x20964128103112d 0x1612498c2310015 0x1fcc44d493382e6 0x1fe447c87b309ae) (w 0x21423fcc8f10d7e 0x2d9a426c84d08ee 0x192a5b3c9071986 0x2d9c6c44cc38396)) (q (w 0x5cc307827a96cf 0x22b423b88929b13 0x372631388b49127 0xafc13f81711785) (w 0x8bc1ce4dcb81ae 0x373e1e58d829b9b 0x2bb26e8c6711135 0x185c2b084870796))) (q (q (w 0x214c3ff88510fc6 0x53c6ab4aed90b2 0x36bc0c8856c9aaf 0x2cfa0c8cbaf18ea) (w 0x137c47d456d88de 0x36be0d38aa691f7 0x23044468477114d 0x375626c889e9ba7)) (q (w 0x375e181815513a5 0x89a6ecc2311375 0x1fcc47c422789ce 0x215a3f9c7d511c2) (w 0x376e42d885d15da 0x323a6eec2351375 0x23743d988110ac2 0x23c424388db1b56)))) (q (q (q (w 0x331c3f248db96ce 0x2d9e417886710d6 0x21c443682271035 0x2d9c647c13910d6) (w 0x91c33c87f896cf 0x19e441647f98a3a 0x21b2663c1390d7e 0x1fe2484c8711212)) (q (w 0x14741238b67198e 0x219c484886a9bbf 0x91c6ef8b231213 0xb741644ddf8a3a) (w 0x24640f9821304ee 0x52408c81b713b2 0x14740058119026a 0x91c6474ddf9bbe))) (q (q (w 0x32da647cddf0a3a 0x1fe4647cc8f019a 0x323c28e8247198e 0x89c09c88188ff3) (w 0x215c42c8ddb044f 0x1474123803f10ba 0x147412389090ff2 0x2122647c6730ff3)) (q (w 0x4e44114cb7807e 0x208c09c8dce998f 0x32dc5b586bf0ce2 0x147412387f9191e) (w 0x121c5b347f990d6 0x1fe63fc8dcb1002 0x237440685a70395 0x1914243847f1b56))))) (q (q (q (q (w 0x24243c787c30c8e 0x19dc28e88f111b6 0x2bb20e5c6730ff2 0x215c42c8da9044e) (w 0x89e28e803f10ba 0x31fc1d681db0b99 0x191e0dd837303de 0x24243fcc4871001)) (q (w 0x135c6e44227844e 0x1afc435867110c6 0x72c1138cb70be2 0x265c00541cb8ff2) (w 0x72c06180f113ca 0x72c09e87f2844f 0x19e444d47f3844e 0x89c3f988c30eaa))) (q (q (w 0x203602483ac8fe7 0x158430b85a71985 0x219c438886d10d2 0x1ecc3c7847f0cee) (w 0x2e4a42bc8f10f86 0x32c23488b707e6 0xd0445f8dd30cee 0x1fcc2378857115e)) (q (w 0x19cc0e5851d044e 0x192c0aa88f2844f 0x15844e986170bfe 0xd06433887110da) (w 0x1fce1138cb71211 0x215e140809716ed 0x1ecc506876b0681 0xfcc47887d30faa)))) (q (q (q (w 0x11bc234846b0606 0x32dc23b88610196 0x21ac11387f30396 0x169c0c285b08683) (w 0x21a41488cd117ba 0x19bc43388711092 0xd0465b80dd04ba 0x37420c2c1cb044e)) (q (w 0x32dc0c288c30eaa 0x37020c2c341044e 0x233c42f422781e2 0x1b2436187cf06a6) (w 0x218c434856109ae 0xfcc337886710e2 0x89c0658469082a 0x614237847710c2))) (q (q (w 0x61643581cb0682 0x218428881391a41 0x6120e5c0ad01ae 0x136428842278cda) (w 0xfc11388488523 0x1f940e586268683 0x20bc43385610786 0xf0e33588628397)) (q (w 0x35c123867d0396 0x30c1a081850a3a 0x16c62f88a908397 0x21a20e5c1cb0269) (w 0x217c57083ab1762 0x2dac31387530766 0x1fce3ea876b0ac2 0x147c2eb85890b6d))))))) (q (q (q (q (q (q (w 0x11fc2b084bd0972 0x105454845b78906 0xfcc2a485b710c6 0x32c23584690606) (w 0x11dc24388611002 0x1d3c3b587f308de 0x23c448f87d50f1e 0x2443385610cfa)) (q (w 0x206a20ac0fb008e 0x1afc1e184d9021a 0x11dc23488608b6f 0x2542db88b788de) (w 0x72c20a800b011a 0x72e0c28341044e 0x21aa113c08d0015 0xebc43c41cb8396))) (q (q (w 0x11645fd83030c4e 0x2dac3a987410766 0x218433e83c3123e 0x24ac05680c3048e) (w 0xd040c2851d026a 0x16de3f98866882b 0x212440d8ce510c5 0x218406b88b707e6)) (q (w 0x43c08d85b708ee 0x61433e80470232 0x54a0c2c4150682 0x274c0aa86c514d2) (w 0x1f946bb83af0606 0x249414183b310be 0x1d5c6688b6b0ea6 0x16de3ea876b11e2)))) (q (q (q (w 0x22dc2358dd710ad 0x11dc43080d1178e 0x1dac00585b708de 0x348443145b78faa) (w 0x26423f9c6bf0c4f 0x219a20ac415030a 0x72c1a084150b6e 0x1e5c42f4185830a)) (q (w 0x21aa0e5c86910c6 0x2a0c2c86f030a 0x24ac4304341944e 0x1afc2b684b8882b) (w 0x292a2b6c91f0e9e 0x199c61445b788de 0x289414847978c26 0xb22467c86310da))) (q (q (w 0x144410a84d705c2 0x4d402480ad0a2e 0x25c2170c2ab141e 0x217c5f383bf06b6) (w 0xff4433853505c2 0x21a409c87e510c2 0x11dc467881b0cee 0xb86436886310c2)) (q (w 0x2ff2467c0c30291 0x110409848db9246 0xb8633982e091bb 0x108417e84311605) (w 0xb8649582e091e7 0x352a02ec3cf00b9 0xb841a0490987fa 0x21b4482886885c3))))) (q (q (q (q (w 0x1d54438434190ce 0x2496497885e9247 0x24be00480d71521 0x1154187833307fd) (w 0x28945fd88b108b2 0x1afc5b5874109aa 0x218423b8035123e 0x23ce4798c62944b)) (q (w 0xb8465b892b1449 0x292e14a8152944b 0x7bc017820101f2 0x23dc6d64aed9846) (w 0xeb461285a291ef 0xc02581c1bb06e6 0x2fe44384b67953a 0x199c424841508ee))) (q (q (w 0x249a170ca2505c2 0xb846484415840a 0x276c3cb8bc685c3 0x249e0058ddd046a) (w 0x2ff418183af1601 0x1d543a083b3118e 0x231e23b891f11f2 0x289617f83cf16cd)) (q (w 0x8ec127824b0d31 0x8140b481ea8497 0xb8617088629603 0x3c4481844f04fd) (w 0x14d42fd8b910f42 0xb82227c86710d2 0x2f5c2674b938cf2 0x2e4432483f30abe)))) (q (q (q (w 0x14d43d984d10766 0x21a447886bf11f2 0x212401f88670cea 0x113a5d8c8710c2e) (w 0x11ac1f983030cea 0x218440080cb116e 0x2ec42378477090e 0x113e43688710c2e)) (q (w 0x113a567c097159d 0x113e0c282e11726 0xb825c9c9db1521 0xeba227c44f0cd6) (w 0x2f9c42f4bb1943e 0xb84338844e97cf 0xb844c8811905c3 0x23ca4c8c67b089f))) (q (q (w 0x139c40d4c2581ae 0x258c4c84c2990e2 0x323e33b899185c2 0x32dc43088c710c5) (w 0x323c49748c7991e 0x2c0c612492f918e 0x61400488c7125e 0x208a463c53f1322)) (q (w 0x32dc28e86bf021a 0xb8464788c70016 0x89c54288b6925f 0x19d417088c7125e) (w 0x235c63b42279322 0x2cc40aa87570762 0x308c0f985350a4a 0x214c42c8855199a)))))) (q (q (q (q (q (w 0x11c28e803f1646 0xb8408f87f3008a 0x2a463c44f030a 0x231e17088c7021e) (w 0x308c21b8aed0291 0x43c210816911a2 0x23cc5488047008a 0x35c00588b716ee)) (q (w 0x11dc430846f0a3a 0x113c0c282e1118e 0x213c6848818886f 0x1faa40cc03f10b2) (w 0x20643f948c79ada 0x308c0a447f390c2 0x11a462680f50386 0x24c00489bb06c2))) (q (q (w 0x1fcc0868095011a 0x3ec0c2851d021a 0x23404a88b7044e 0x19a422782e1086e) (w 0x3d6113866b044e 0x219c4248c9b10d9 0x43c416422790d2 0x36bc41344378016)) (q (w 0x1fce10a810f199a 0x2c8c35f8667086d 0x368a21bc86108ee 0x2543098615121a) (w 0x2c8c21b8093011a 0x2cc221bc8610a7a 0x43c0228c231616 0x2c2c47b48198016)))) (q (q (q (w 0x206400580451846 0xbf417f82f29033 0x1854141863f11da 0x23404a861304fa) (w 0x10dc33388190126 0x614431886108ee 0x113c29e80f505c2 0x249c3f98360811b)) (q (w 0x20bc29e80fb01ae 0x3ec06b856d09b2 0x2c8c28e808d05c2 0xbce22780f510c6) (w 0x228221bcdcd02a5 0x360c49187371ade 0x23e435f87570766 0x364c6d5444f91e2))) (q (q (w 0x135c2b6463f82a6 0x113c31f80d710c6 0x1054611893d086e 0xb8407d800b008a) (w 0x3d41798667011a 0x1e5c4dd42f3830a 0x24c04a8bc7086f 0x3d4170808d05e6)) (q (w 0x19bc07a86710a7a 0x14d446f408d81ea 0x218c43480f590be 0xfc48f42e190da) (w 0x1d04464866d10b6 0xbce2888bfb09ae 0x199c42d8bf91191 0x91c17988c50ce6))))) (q (q (q (q (w 0x4d444880ad0186 0x23444f851d1256 0x113e2008b9485e7 0x116422a830f0612) (w 0x23e435f8741070e 0x19e442d803f123e 0x224401a88b3118a 0x4d40618247015a)) (q (w 0x2c338892b0a3a 0xbce51382f3011a 0x47a184c679189d 0xf341bd456d8276) (w 0xa0401083b1075e 0x1e5e06981348c7f 0x15723f9c3650ef1 0x1c62948198a82))) (q (q (w 0x224608d8134905b 0x14c22dec22f0b79 0x2a409848b792b6 0x1cc2058a64918b) (w 0x2a1c1d648d7879a 0x23de04a892a91db 0x24361808ba10759 0x3192476c8ed08d1)) (q (w 0x2fb4005492381a2 0x18442a88280924f 0x31a2497c46908d6 0x369c32f499199d2) (w 0x1082532caf90322 0x2b4c5a94a8591ee 0x2bb613a81349523 0x92581c31512b5)))) (q (q (q (w 0x33c5e840018002 0xeb4002837a804b 0xd440ca802a9647 0x26bc20f402b8bda) (w 0x197c11b8612832b 0x196a11bc62d0816 0x2d441a183518d1e 0x2cc62b98b82935f)) (q (w 0x15cc2ab818b18b1 0x102c5784b5394d6 0x198a5cac493160a 0x2b442b986370542) (w 0x2a8c34c4bd195be 0x2fe60db8c2c97db 0x1b0a612c37b0761 0x21c4437803f0d46))) (q (q (w 0x2124431886910be 0x19cc337866709a2 0x21aa627c46907e6 0x206c43488710e3e) (w 0x3434257882f1092 0x313c56f865b125e 0x181408f80050656 0x336c234846b0832)) (q (w 0x134409d81410266 0x3ec339866f0cce 0x181601688f08657 0x230a38fca371069) (w 0x4d2478c6a90d46 0xdd2497c32b1406 0x1340964c4f871e 0x1d440d086d50096))))))))) (q (q (q (q (q (q (q (q (w 0xb541ad85191806 0x21a442f88710206 0x134442488631036 0x19bc62786730cce) (w 0x4ec016892f0656 0x4b66868c48809b 0x21c42d386a511d5 0x206c431886910be)) (q (w 0x2302195c02d10d6 0x2192475c6a30d4a 0xfc43788010fc2 0xfc36147e190c6) (w 0x2adc1f9886310d2 0x1dec3f08b150afa 0x217c176866f09a2 0x199c02684c9026e))) (q (q (w 0x1f844968db68fc3 0x199c02684c90272 0x1d1c5a58cce8fc3 0x24be016835b0e52) (w 0x1d5c01682ed0a4d 0x22b42688d0f125e 0x4e44508883117a 0x134264866f0fc2)) (q (w 0x24bc57147e18cce 0xb443287e7115b 0x217c09c886310d2 0x132433784d105da) (w 0x1f8602686670fc2 0x1f9e1df802d1159 0x13443f381390fc5 0x2154425884f0992)))) (q (q (q (w 0x13442886a70cde 0x19cc33387e110ba 0x1326432852b009b 0x300a3edc02d0fb5) (w 0x1f86016810305aa 0xfc2d947e786b6 0x1324026802d01ce 0xab428c404d8cce)) (q (w 0x39e4f6874706b6 0x2122156c0d518a9 0x1f92026c673009a 0xe5446a44c98272) (w 0x16ce2bf8abc872b 0x3082456ccdf0fc9 0x333c2c78b3b0606 0x1f2c39489ed0f2a))) (q (q (w 0x297c2d383bd0f86 0xa740ea47cb86b6 0x2356352886a83ab 0x23224f6c02d1a4d) (w 0xb457a48f191e2 0x21d41de889a957b 0x26d64da886a95c7 0xb438f89211069)) (q (w 0x47c6c8846a95eb 0x14225a5c92b01ae 0x1ab4435450985f6 0x1afe01686be9807) (w 0x21c2292c02d0a49 0x23ac47849a7934e 0x23c60a68dbe91d7 0x146401b80650005))))) (q (q (q (q (w 0x149c3ab8747096e 0xe016835b077e 0x2ada46ac8d510e1 0x2102610c4330872) (w 0x1f52624c8af02be 0xb436047d5805a 0x314e2bf85e68d83 0x339a62ccb0904f9)) (q (w 0x30860268ab71842 0x28ae47d8a2b0f81 0xa0466a80d10015 0x1146016845098cb) (w 0x12ea294c02d0a51 0xb425c44bb805a 0x12de01684b68973 0x148a293c02d0a4d))) (q (q (w 0xb422c4523805a 0x116e016845a88b3 0x12f222ac02d08a9 0xb422944bd805a) (w 0xe9601683a488a7 0x2482358c02d0d61 0xb45554921805a 0x255601689549557)) (q (w 0x1a8234dc02d0d35 0xb43e946a1805a 0x247e016891e8fa7 0x257a3ebc02d0fad) (w 0xb4189495f805a 0x3e016800e8627 0x1cf2553c02d154d 0xb45af473d805a)))) (q (q (q (w 0x56016801496bf 0x2c4247cc02d11f1 0xb41c94b11805a 0x1f3e01687ce8727) (w 0x2e42482c02d1209 0xb43e24b91805a 0x31de0168c888f8b 0x2d925b5c02d16d5)) (q (w 0xb45ee4b65805a 0x32260168d2a97bb 0x15c22c6c02d0b19 0xb44f74571805a) (w 0x323e0168d4093df 0x2f2264dc02d1aa5 0xb46074bc9805a 0x2a960168aa4981f))) (q (q (w 0x151265bc02d19a1 0xb43104545805a 0x330e0168d808c43 0xe7a668c02d1b8d) (w 0xb4483439f805a 0x29ee0168a7a920f 0x232593c02d164d 0xb41a0408d805a)) (q (w 0x72e01681ca8683 0x1d4a0c2c02d0309 0xb44a74753805a 0xb601682f2929f) (w 0x34742b985c31401 0x3ec25e42f3847e 0x18403283fe9403 0x2cb21ffc78d076e)))))) (q (q (q (q (q (w 0xf642f583ad0722 0x30864e18c2099ab 0x19c672c1ef105d 0x343e3a0845899d3) (w 0x219c2a480b70ede 0x34865f38801106a 0x1152602c3d91809 0x2002503c69d140e)) (q (w 0x218441a8a07016e 0x26f64de8450940f 0x184a693c13b1035 0xabc1b54c5998b2) (w 0x11444d18a070e7e 0x92414b861307e6 0x76c0c985a502a6 0xa0c32c83d10bce))) (q (q (w 0x124c43084a508de 0x137c3f04a07813a 0x4ec0d0881b0fc3 0x1534417815503e6) (w 0x116439f89030212 0x35d44174d2b816e 0xfa45be82011a83 0x20d462c822f02a6)) (q (w 0x19742af857f1a56 0x217c5f3835b140e 0x218c249886108de 0x21a42528801013a) (w 0xeba503c8670a7a 0x316411a800b1576 0x1bc40d3891c9577 0x11640f98743105e)))) (q (q (q (w 0x1a74181832d0042 0x2aec41a80b7075e 0x2f5c0fa8a1b0cb2 0x281c1d68cd51656) (w 0x128c237853d10ce 0x200404e849310c2 0x281e4248869094a 0x25ac1368d5f08b1)) (q (w 0x163c3c1877d0e06 0x217c598835b0a66 0xa5c41a80b7075a 0x64c2d285c502a6) (w 0x2bec1e88bd70506 0x21a450385731a3a 0x1294237869d1002 0x124c43086730cde))) (q (q (w 0x1de404e867110c6 0xeb21e8c66710e2 0xeb420245c597ae 0x82c5eb882f0fca) (w 0x32d40a9809d040a 0x2744ee87788417 0x18bc333866f0416 0x82e67083d10ca6)) (q (w 0xf46105849d0a61 0x110c30980890149 0x1cbc3c68868880b 0x1cc41aa83a493bb) (w 0xa040aa854d0ede 0x2b405a80b108f6 0x277439f845b08a2 0x14f420283f30c22))))) (q (q (q (q (w 0x157c2128b990cde 0x219c185862d0cb6 0x127409f88010276 0x116c4ee873e880b) (w 0x94c22183f30cde 0x101441a82a1016e 0x197c285813f1002 0x2c6c433830b0766)) (q (w 0x18b41e8886110be 0x127417e8a5d172a 0x218a105c86d0416 0x82e436820b0ce2) (w 0x196c2f3862d0735 0xf4638485ee8737 0x206c42482d51831 0x2492202c87110d2))) (q (q (w 0x32722f7c7e10fce 0x184659483ad000a 0x1d3448187cd0a99 0x69c4178be70a32) (w 0x212408185ef0342 0x219c43888691036 0x2c542af861110be 0x13ec33786730736)) (q (w 0x218c10584d110da 0x17bc09d8cda8bdf 0x14ae105852b0416 0x5142be83150055) (w 0xae24984fb028e 0xa9e1538a8708c9 0x19cc337853d046d 0x2a2c287802501ae)))) (q (q (q (w 0xe6c2b983ad1742 0x1344fc802b19b6 0x82c436852b0926 0x54a012c20b0a5a) (w 0x3454653819303b6 0x196c331862f07ca 0x944e184a30afa 0x199c012c20b10da)) (q (w 0x270c298402b90da 0x8de4a883928417 0x225c44281091071 0xa2401380e28213) (w 0x7b60f6882e81c7 0x2b7c6c5825505d5 0x12042428722862b 0x120612a82a08737))) (q (q (w 0x64c2a08597047d 0x366a242c2a117a2 0x35c476450f87be 0x7442a9862a8a57) (w 0x165e0b989c703e2 0x17be14b86030cbd 0x18ae4cf81d1138d 0x5dc19186771031)) (q (w 0x8b44dd470996f2 0x1f8606889de8f9b 0x198c32f857d176d 0xed426a85268fcf) (w 0x23b60dd89c6912f 0x23d2492c1931aad 0x170c61f48f5882e 0x26ee3198ade92a3))))))) (q (q (q (q (q (q (w 0x277657d81db0e71 0x276e00389db18c5 0x1f0a4efc5bf047d 0x169434c4a078c0a) (w 0x2a1e0d38aa69437 0xc0255dca6112b5 0x155c18b818d1816 0x96432f457b8af6)) (q (w 0x2184684846f01f2 0x3ec4c98b590032 0x21244f2827f026a 0x30c078881b007e) (w 0xd4c55082128033 0xc0c67a89a30326 0x7c461b81af0582 0x264c0b8891b03e6))) (q (q (w 0x5044cb813501f6 0x21246e5886110c6 0x13644324259807e 0x27960a081391036) (w 0x2e56185835b1802 0x4ec40d80ff174d 0xefc1dd806510ca 0x72c01b8b950fca)) (q (w 0x1cbc3a48ccf16be 0x116c600873f0e76 0x12b42c3835b0742 0x35d417b4b958616) (w 0x268c05b847b130a 0x4d409f80fb1002 0x137426d82f7815a 0x136e693806d0742)))) (q (q (q (w 0x135c26ec66d10e1 0xfc42484db10ca 0x136e5ca830b06b6 0x136e26d89e50fc9) (w 0x50409e8d6b10c9 0x12dc3a5896b08a2 0x2796185835b09b6 0x4fc17b84731001)) (q (w 0x1f941db83bf10ca 0x1d2c4b5845113ca 0x2e5426d84b70f52 0xbde18583a106b6) (w 0xd54094806f0749 0x25ac22d80b101be 0x1d343a586d50e5e 0x11ec23984b90ea2))) (q (q (w 0x2c654f83a480df 0x2db2094c75f16b1 0x12e43a5896b00de 0x217c4338be707fa) (w 0x1bc4d243b790c2 0xd3c2ac406f87fa 0x19dc5ce85410066 0x11cc65e899888e7)) (q (w 0x2124237847d10de 0xaa223dc0dd007e 0x3dc0cc822b08e6 0x2dc41a8a6d0502) (w 0xc0c011847b1642 0x3741db87b500de 0xfc424885f001a 0x1c002813301f6))))) (q (q (q (q (w 0x218c430886d07fa 0xefc293406d80da 0x1b4400813f10ca 0x1d1c3ab869d10be) (w 0x218443683fd0972 0x3422036c86301f6 0x4f4432880108f2 0x21b403687e50282)) (q (w 0x1b6431886101f6 0x2002037c67710d1 0x2fec43140f7827a 0xede5a384bc8333) (w 0xff417b44738c02 0x136e046886e88f7 0x1761d6805d0095 0x273c43182f710d1))) (q (q (w 0xfc42486790cee 0xff417b806e8ab3 0xbde42f803f1092 0x30b23afc61710e1) (w 0x219c17b86070372 0x2664222803f1092 0xa2c43547a990c6 0x155c0fa855f0ae6)) (q (w 0x2192145c69d03e2 0xeb45938c1509ae 0x164c2c883530bea 0x196c65a886b0b4e) (w 0x5542a881e704d6 0x1c0c3ca8a3b0516 0x116c3a1873f0e76 0xff434e8c370606)))) (q (q (q (w 0x21a40d0887110c6 0x279626f8d268f6b 0x2cd425b8a6d90ca 0x1df43c0896b0e9e) (w 0x169c11f886a953f 0x79c54f85930b4a 0x1ed442f829906b6 0xb2433b81a110d2)) (q (w 0x544128825510e2 0x1ea467682a10cda 0x21244cc8835088a 0xa941418801007e) (w 0x15023dac86307fa 0x212443687b50cee 0x2b43398679007e 0x23c08a8009000e))) (q (q (w 0xfc42480cd017a 0x1d7410386ea8f6b 0x2004432814908f2 0x19e442446eb9036) (w 0x504109475d807e 0xb6c68e86eb153f 0x25bc0a9886f04ae 0x21c448c81ef0f52)) (q (w 0x19b415e8a3d10da 0x2400382cb0ce6 0x21a44318801106a 0xfc42489990cee) (w 0x29b626b8a6c8dd7 0x217c3f285a70c61 0x30dc0a0855f10d6 0xc0c43286631b16)))))) (q (q (q (q (q (w 0x115422d8b3508de 0x18545368b270e76 0x21bc676815304b6 0x21b43d4887112de) (w 0x6bc2a9866d139e 0x21a437582c90ce6 0x1ed43ae88630cee 0x2f441a89991002)) (q (w 0x454066808f010a 0x212434e80070012 0xa2a318c0ad007e 0x219c437874d0f2a) (w 0x11ec4b78541096e 0x21a41ad85f107fa 0x1bae01f8aa88517 0x20d4536828b10da))) (q (q (w 0x304400801d10c6 0x2c00f8c3710be 0x212426e89990c62 0x203c56b428b807e) (w 0x157c686861510d6 0x5f4331865f1b16 0x7cc48c887110de 0x21b4148866d08ee)) (q (w 0x206c43284d90dd6 0x4f409b813f01de 0x140db8a3501e2 0x111434e88630516) (w 0xfc4248999015a 0xfc424867910d2 0x3c601f88490cee 0x165c39f88cb0e49)))) (q (q (q (w 0xecc1ec845b10d6 0x2b41d883ad0606 0x504375867710d2 0x21bc3368871139e) (w 0x200423c886508fa 0xfc42480f10186 0x165e0b98d408517 0x34c222828b0532)) (q (w 0x50433b86eb0a82 0x30c400847910ca 0xa2e01f884901e2 0x219c507855910bd) (w 0x3c406984450516 0x1cec3a484b68517 0x2fec53683fd06b6 0x212433b8869015a))) (q (q (w 0x217c26e8725807e 0x19e4431828b10da 0x1ea601f88490dd6 0x2c9c2d38add1511) (w 0x21ac336887114da 0x1d9c432852f07b2 0xec41d683030766 0x1cfc39d87950f52)) (q (w 0x19e44318bfb07fa 0x21a4056869d0516 0x21b401f88490cee 0x29b426e428b8dd6) (w 0x1cec3a484b70ecf 0xfc42480ad17f6 0x21b41fe828b06a6 0x61c0e347a98dd6))))) (q (q (q (q (w 0x164c2eb82d703f6 0x21ac2d38a5f151a 0x1f0c1d783b307b2 0x1d1c18187951476) (w 0x29b425b8cf30e9a 0x1f9440d866d10e2 0x11e443281410276 0x2004056869d0f52)) (q (w 0x212433b88690186 0x34c0058035007e 0xa2c1a9863101e2 0x71e375886d07fa) (w 0x2e6c237847d0639 0x9dc43882c90e4a 0x219c14c866d04ea 0x217c1ba847b05fe))) (q (q (w 0x264c22284ad038e 0x21b443480c31002 0x212433b86eb0a82 0x2c1458049007e) (w 0x3c631880f101a6 0x2124078867910c5 0x5046ba40f1807e 0x21244c68862838f)) (q (w 0x17fa0fdc0f1007e 0x6a430c86f500fa 0x1a7401f83550d72 0x5cc2ae407d86ba) (w 0x2ff4182807c8353 0x1d6c4b689f511c2 0x2d44a785250eae 0xa4468484d901fe)))) (q (q (q (w 0x21944008cfb1036 0x1a740a0813d0272 0x219a03ec1fb07fa 0xe8407fc1fb05ee) (w 0xa460ba8cfc8517 0xa4416bccbd0269 0x35d4417828b05ef 0xfc42483a100fa)) (q (w 0x246c61b407d81e2 0xa2e4cb82910646 0x1372148c47709fd 0x11f412c883512de) (w 0xa44432813f1002 0x4d407d81111036 0x12b4078803f1092 0x4d212cc1fb07fa))) (q (q (w 0x11f42a2430581e2 0x4fc53688671002 0xc1407d89930e12 0x1a7433688710c2e) (w 0x17c40fd803f1092 0x1f442f82591332 0x444148881a80fb 0xfc424813501f6)) (q (w 0x1f443281fb01e2 0x35aa03ec1fb07fa 0x44440d8d090032 0x21244cc830501f6) (w 0x21940fd85f1007e 0x11141d0806c84b3 0x264c2f881fb095a 0xfc42481111036)))))))) (q (q (q (q (q (q (w 0x99454b886880db 0xd4c41a8cf31236 0xeb400c83030042 0x11e41d98801075e) (w 0xa2c4338d091342 0x240c3ab806d10be 0x136425c874d0e8e 0x3ec4c981111036)) (q (w 0x3c401f88490d3a 0x7ec1fe85f1095a 0x3c409a825910ca 0x212200cc07d10de) (w 0x1b6078803f05ee 0x264c33b8d331979 0x265c03680ff026a 0x12b4078803f1092))) (q (q (w 0x18fc42f406d83f6 0x12b433b8559058a 0x4d44c9811903f6 0x219c01f884901e2) (w 0x1f600c806d1332 0x35d20fdc3d913b9 0x4d44c981410e12 0x1b4417899900fa)) (q (w 0xfc42485f10032 0xfc424879d01e2 0x4441a2881a8033 0x1b601f884901f6) (w 0x9fa03ec07707e1 0x35463d40f18252 0x45400c88611326 0x3c2094c03f1092)))) (q (q (q (w 0xb5a078c0d5022a 0x2664094802101aa 0x218415f899301e2 0x3c601f88490032) (w 0x4a600c88611256 0x96600c8a0310c1 0x14c2132c0f10269 0x5f421985550bca)) (q (w 0x24642a084210426 0x19cc0f78a3d03e6 0x117c23181b70592 0x99406a80cf04b2) (w 0x3c433b875d0282 0x4a44cc801910c2 0x1dea145c03f1092 0xd6c49780b10766))) (q (q (w 0x119442f83030aa2 0x1f0c237872915f2 0x21bc38f871304be 0x5f453682571a3a) (w 0x21b443882ef0426 0x7bc51e81f31232 0xb24339866d0596 0xafc06a8259036e)) (q (w 0x218c0a0813f0276 0x3c433b88690eba 0x4a44cc801910c2 0x4d4145803f1092) (w 0x38c35e40b181e2 0xcf425d87230246 0x193416c85890b5a 0x1c4c34283f90c96))))) (q (q (q (q (w 0x25e459387b30bfa 0x2594366874f141a 0x185c13587010df6 0x84c68e886f0e3e) (w 0x5f40a8823d14da 0x8e4438886902aa 0x7cc48c886d188a 0x19cc336867703de)) (q (w 0x4ec40d82bf0d3a 0x4fc40081410fca 0x8543ae8863106a 0x6dc06780d5015a) (w 0x6443080b1055a 0x4a44cc803f1092 0x1c7c47440b184ca 0x2004058886510de))) (q (q (w 0x1dc5fb8d0081c7 0x21ac109855f1a1a 0x135c0718d1d0cba 0x218c0fa817d02a2) (w 0x21b4622823910e2 0x19e40f781f31232 0x26640db86730cda 0x35406780c5055a)) (q (w 0x6443082bf01ae 0x2c4432803f1092 0x11ac1f9894881c7 0x4d2078c021151e) (w 0x3764119827f16b2 0x212400c8861057e 0x21a2091c0e3007e 0x38c09a412986b6)))) (q (q (q (w 0x1f941de8d6881c7 0x21941ad8cbb158a 0x3ec09189990162 0x218c088881b0582) (w 0xfc42480e3023a 0x1be01f884900de 0xec41d983531589 0x217c19089f90247)) (q (w 0x47440d886300de 0x38c07d89930222 0xfc424801910c2 0x218a037c0b110ca) (w 0xc844fc881b0246 0x3ec4c98111023a 0x2c4432803f1092 0x522071c01910c2))) (q (q (w 0x76403b815305b6 0x24644ec8c6f0592 0x4d40628259036e 0xfc424885f01c6) (w 0x1bc1ce89990162 0xa071c01910c2 0x2c4432869d0ece 0x48433b886901c6)) (q (w 0xfc42481390fca 0x21c43e5817c8007 0x19b4165891903e6 0x6dc61182c910d6) (w 0x35406282590292 0xc40d84d9026a 0x19dc434867910c6 0x2c4432803f1092)))))) (q (q (q (q (q (w 0x2184037839d1332 0xb82001c0e30032 0x28140d081f112fa 0x219c611820710de) (w 0x200427b886b0d3e 0x11bc1de8a3b0eae 0x2b143a68747027a 0xd6c28c87e500da)) (q (w 0x266415f85871976 0x38c1d0806f073a 0x64430899301f6 0x218c088881b09b2) (w 0xfc4248003023a 0x246a036c0b110ca 0x1364036886901e2 0x474099881b10c6))) (q (q (w 0xc07d89930222 0x2194037839d1332 0x212400c88610162 0x1b02001c03f0d3a) (w 0xff425e401987fa 0x1be29a8b2480db 0x2c62b98c3115bd 0x349a071cd850b71)) (q (w 0x19dc42489e50726 0x217c5b6873b0e92 0x15cc1fe886715ce 0x9433a8c3110c6) (w 0x218424e84a308de 0xbb446a89a70926 0xf7c1d740f190e2 0x48c5988be68247)))) (q (q (q (w 0x1de423784510606 0xff42f880f10a82 0x2354012849310c2 0x1c2a11cc2ed134e) (w 0x1d2425b835306b6 0xf7c4f282390e76 0x3c443888690ef2 0x94249886107fa)) (q (w 0x8e617689a711aa 0x5c441a80b71339 0x45c50e800b02aa 0xb5426780fb0236) (w 0x348212cc6791092 0x19642bf82010e4e 0xdb45eb85eb0abe 0x20bc0ca82590722))) (q (q (w 0x127423785f11aea 0x1294400849310c2 0x270c09d881b0282 0xf7c251823910c6) (w 0x21a443385350ef2 0x2354012887101e2 0x124c59882ed134e 0x942f880f10a82)) (q (w 0x301417689a711aa 0x269c46a823910c6 0x2e1452e40f185da 0x235401285f101e2) (w 0x2dda0cac2ed134e 0x200405b88350cee 0x1c010801f027e 0x13441818c9f19e6))))) (q (q (q (w 0xe3c1bd835310c6 0x2e1c1d68b2b1386 0x3c401285f114ba 0x6542be82ed07b2) (w 0xebc46a89a710c2 0x65646a82ed07b2 0x200211cc38f06ed 0xbb405b8259827e)) (q (w 0x996081881a84bf 0x1cec3a484b91092 0x17bc41a825f08b6 0x7440a981bd03ce) (w 0xe54629867718fe 0x14c45c384d11592 0x218c1fe85f101e2 0xbb44d388d5004a))) (q (q (w 0x20d45588800837b 0x4ac522845b01be 0x1d2c36a86c712d6 0xe4c16a89a50ea2) (w 0x3c4438881b0206 0x269c46a802507fa 0xadc06fc86305da 0x8e40de8301087e)) (w 0x2e1c433830b09a2 0x336c0ca885f0be2 0x9443080f10a62 0x4ae17689a711aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,63),(7,123624987840968476690931730),(10,846849518089030855946956030024),(12,38689869393186286123597850),(13,109412682498185),(18,9298280541963080966258),(20,17833685210871661313736710),(21,1121528813466951794),(22,74961887142624318423302241),(31,516155),(38,1094496220117393614),(39,138544975421531),(43,9334975834338937225364),(44,111611974123661),(45,9150688575523980214422),(46,4888573282713417055802934101672075),(54,12765664862997775466522),(55,2332742055024220923773504356761679),(57,123709286916303),(62,8855446076609772716209),(65,130869245464505973024653331),(70,74961887142613322904313953),(78,132506252378321),(80,65289853396423623583121544),(88,9187577559523358728417),(89,4237642543515028428393852329292736487647207468),(111,5111771400751605346572080803004475),(113,307042983687456023622700843014),(114,1094477526070509718),(115,1022571117394871315027036971067),(120,16913211521),(122,109415387251655096578826282),(123,1187864),(127,1035941171711107135),(132,7261672156419722481872720093634607),(145,1085491219147628742),(148,128648968003659),(149,623992812235478318830473789569),(150,8597155634077878247562),(151,623989789920938291659305222299),(165,222104838832168),(172,31131758528153741401669642),(173,13208413748962376736809),(178,128103306305670),(179,50180425800181033961131493015947657256),(183,1040455771018895529),(194,74962256289190918019350625),(200,74962330121229603585056975),(202,138552828092545),(204,12618554794363924963350),(207,66499000721096622287831191),(209,32340684347767820887670790),(212,1040455772025577647),(214,17531121683048928624328710),(227,15101181999),(229,12766200861180406939674),(234,1121514516997619865),(240,401447),(246,96768433111086),(253,9187564043226247192749),(261,1013430327178821832),(263,131953275027600),(264,128658296430691),(267,11585118260682304167978),(271,93694038682141518159069203),(275,109416715953224384858914863),(276,36272091640008663909163026),(283,11621863147636018077725),(287,1121528814205984944),(291,1117015867252736089),(293,76473487377727441545355410),(294,842273747646120104),(300,1843224),(303,1134978030436278295),(306,85768014356507),(307,11437526291494759424041),(308,11437499272096421175318),(323,1842038771873669164),(329,4427475311459307946008),(332,8523413693231168536710),(338,136351858475160),(339,596755109167340391702982099142),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(348,1414162721943142426),(359,101167352111242),(363,102816082608278),(373,1135041812513841332),(374,16913268865),(376,8929151952371149840465),(377,616567288468577138173910843565),(380,599232499111769452597506064552),(388,120408268652682),(392,9187568539678377894089),(393,827042477460455760500823244872),(394,76171514204273961841918163),(395,1121523315976560841),(405,76171182126839191989092411),(407,108208048306936699987705926),(416,73148646198809848877400102),(422,554663635456598577389639958668),(424,1139547610493460696),(426,27506161805062804009533446),(432,8486326530506415587462),(433,32039633624114613744893962),(437,1914089222441615402),(444,130305953980587),(446,14564319433),(449,1630361895557636173),(457,12765561280206010277917),(458,132505983885488),(461,1837521980254421017),(462,118209782366271),(463,7140032177226632345236223594332257),(466,1504246261309063238),(468,1058460275534569670),(475,1670885495037050906),(481,2072666),(482,102814740267142),(484,1187936),(488,596758434119136656263451410584),(491,116562259992721),(496,123709286916241),(497,132505379938449),(499,75264635363083714307678375),(500,1121528812594897041),(506,1121523862846480534),(511,6774589757921262547334129345167377),(514,94909975052706117683920943),(515,34457559077345613054541842),(520,11409866798),(522,132503433502889),(539,5030639288877022623496438497558675),(547,3099395317538511470598),(549,132505110683697),(551,34759827421229969580310534),(552,1540279456911474758),(553,12617969311018801217558),(554,1540279456911474710),(555,119310837670039),(556,1540279456911376406),(557,1540278906820018198),(558,119311441748175),(563,9150670557827942711496),(569,34760233285631686878838810),(576,1103483625746530456),(578,41377130308686512619962435602451169432),(583,119311441690777),(588,2434173912501107104681488659439663),(595,136903761952921),(599,75264487681039784630943883),(603,1558296054712647754),(604,1558296054712647706),(605,1558296054712582170),(606,1558295504352788506),(608,133055739748507),(610,7896134288640320413774),(612,1286160),(621,9150620989088540393569),(622,1532028),(624,1837537373954220104),(629,37480131907821365445066780),(631,8302021236950171861131),(633,3023201),(634,121510733349021),(635,127008090284167),(637,123709890822301),(644,1008927827197239452),(645,136905573990569),(646,133056142303399),(647,9335174030110903509197),(648,316947410253454002462005059606),(649,7140032177226189398194074076061783),(650,1585333595798102089),(651,34760233285634986286137366),(652,12765628834750780792858),(653,316947410622438421332469669935),(657,1585320401323098192),(658,1585337444088905816),(659,1585337444088905808),(660,1585337444088873040),(661,66801121495536387415933111),(679,891425031574052344718489354278),(681,16242204843),(692,100616522227758),(693,116008611299462),(694,8302016720153049448586),(695,7627077366491404415415201427030088),(696,4722848401019082522671),(698,1085494518957547718),(701,75264155684705546628858025),(706,9150666051479267508390),(709,129204361674891),(710,63145347830456800377835441619514777626),(715,1040444775902535824),(718,100953940049995807045902416),(719,1040432130981437511),(728,569508639874179046496250413171),(729,1121528812863414441),(730,63140926257732844179407098236942032968),(731,118211593576471),(734,8966135550450710536373),(738,9298244509318241714383),(740,1080994218401956011),(742,1135039063399211180),(749,846818694760842776950768074774),(759,1121515066753458342),(761,599235825428872510129172832431),(769,1103483076057931942),(770,27717009470),(771,70730646931632093517660294),(773,134704335896755),(776,579425459774628592790428836040),(784,38690238436166247341850686),(785,65289853522526062416937096),(787,119857237205085),(789,127005875364013),(803,76171182131349388753494155),(808,4949432886693967323635782427803794),(837,9187573055923462873297),(845,4722911482202137542712),(848,28992077886),(855,213856219643910),(856,4612231017210124419128),(857,213308745809960),(858,14698602643),(859,127008023109782),(860,222652312666118),(861,224851335921670),(862,224853617901608),(863,576514084792107070),(865,38689574245281106435366974),(866,837765749569536138),(867,3547451),(868,4612122917624525439038),(869,216057524879400),(871,3547417),(872,3186971),(873,111829881506892948957519927),(875,220455571390504),(876,3187015),(877,13356379571894843359274),(878,9150404784419448447030),(879,102816082608267),(880,3252597),(881,37783101309053563100954672),(882,3350823),(883,218258695880776),(884,995415378779332754),(886,9187577558973267247304),(887,127007620407462),(888,3547439),(889,14429667463),(891,131951059410991),(892,1121520016703504534),(894,1135037413930541228),(897,3547447),(898,127008760193063),(899,76169927396920719559073873),(902,136904768684149),(903,7505387856700126030729720984199195),(906,3285347),(907,73448995856160252103032966),(908,1824026575072108616),(909,13356005721448725102666),(910,130307833077937),(911,136351656902713),(912,111227595520068409375907920),(913,224306009833544),(919,3481935),(920,3514703),(922,118761685926041),(923,114363102093451),(924,1121528813870252208),(926,7708172398800220013494626989596701),(928,3514711),(931,3383643),(932,3416411),(935,3514715),(937,4722875442959758254142),(938,563003285842886718),(940,819741449146253359),(943,138546586230899),(945,114363101438023),(949,3449191),(950,132502963167313),(954,8486322025807343886470),(956,136904298930380),(957,9298244509318241820880),(959,32342381650910976496230442),(964,284758853980834210783664201807),(965,37480832969660159670714408),(966,100949254004974105169363023),(968,846824135148410040490903928854),(969,6899911046515666509959),(970,3481969),(971,12282183815),(972,1139547609755197624),(973,35063091988392191936053318),(974,1532018),(975,31435871654542306642878486),(978,8523206506205483950226),(984,623996742093032377856596467912),(987,8892375597952793968813),(988,833266548525547670),(989,309521584070549424160954171448),(991,136903225057464),(992,11585118278274758623261),(994,4612231017210392854588),(995,8855401009271242760281),(996,309521584070576447955929595929),(998,968375087236817043),(999,4612194984016132833342),(1000,9298262511619103187123),(1001,27918336062),(1002,28186771518),(1003,28455206974),(1004,316947410474810426097557692478),(1005,23287824446),(1007,7600761199081552486428),(1008,972895731307700371),(1011,9187564034978970435768),(1017,9187491979034602627275),(1018,73147612793811813364555823),(1020,83571004678233),(1026,8597218685024632193230),(1030,114363102224523),(1036,1089999768187879590),(1041,1135030266030686301),(1042,8486484144393913065499),(1046,8929206034605582499975),(1062,8265105217604838694970),(1067,8929174493463661822102),(1086,9298262516566905512115),(1096,14698070155),(1097,9298167937122211668057),(1099,12987084341976249262157),(1110,12987156414964926521435),(1115,1139534415280079048),(1122,4462655056206179551408873255616652),(1123,8043708236831950323793),(1126,14832836817),(1127,1008906932315152528),(1128,13893189833),(1129,118761685925959),(1130,16913399937),(1131,8966131047950527881366),(1132,9150621011627119288416),(1133,103370832354893808502767703),(1134,74054823978158554413744268),(1135,13355924648408021327914),(1137,1099002567986659442),(1138,284758551638698843234070356047),(1139,911193692718559914615343013959),(1141,138555110064257),(1142,1058472918307430539),(1143,8634085150470546735193),(1144,9298244509318174343337),(1145,599232500292500697545736077446),(1146,8523382168583599734931),(1147,118211661455507),(1148,576514084523606078),(1149,114852565094406981922807837),(1150,3383611),(1151,1040450275608486038),(1152,3099395317540793450536),(1153,3481959),(1154,38689869460746876463071270),(1155,4722911475605067776056),(1156,111829881547431942942285874),(1157,136903694131305),(1158,75263934274234317501227208),(1159,9150666051479267770566),(1160,118211392749703),(1161,123709286916174),(1162,12765709902292852490266),(1163,113813212455110),(1164,11745444009),(1165,129205167055014),(1166,91277699689437103546294314),(1167,28723642430),(1168,4722645736836559159318),(1169,69521315270132644193656966),(1170,8929061901823307538601),(1171,8523368657784717525126),(1172,119311240388806),(1173,14429905050),(1174,1008923428546789520),(1176,842273747645841542),(1177,74962256293718160435437736),(1178,8486470661086043488339),(1179,118211393167510),(1180,7895909108658951888924),(1181,1080981022584717456),(1182,132502896615594),(1183,132506923163821),(1184,67707188279069706839261206),(1185,1139543212648366288),(1186,1044962122311065775),(1187,8338468814851498491950),(1189,3514721),(1190,3449143),(1191,38689205310399632647012426),(1192,1139543210836074669),(1193,3416379),(1194,38690238436154151035953181),(1195,1013431426891784399),(1196,599232500034174211926862971030),(1197,139103322218696),(1198,1080963428250878096),(1199,35063091961364546388115530),(1200,1925244),(1201,14698111110),(1203,136351858401432),(1204,2810167),(1205,3449175),(1206,3383639),(1208,26599578134329822517215302),(1209,96768768712843),(1210,1040432131183337622),(1211,2892119),(1213,1121530462063755417),(1215,36573880323514957748928556),(1216,1121496924475826326),(1217,96768768565387),(1218,213310893555784),(1219,100616656593031),(1220,1139547611231617208),(1221,13577884572536523063344),(1223,842269349062525062),(1224,72544146400066922349977750),(1225,12550627462),(1226,102816351084694),(1227,12550586507),(1228,12215238719),(1229,18136064262251954405949466),(1231,127005875372207),(1233,27506309415048039130251290),(1234,34760011924706101771681818),(1235,16913465473),(1236,76473745672688418151997656),(1237,9335174030110500782264),(1238,127008023118031),(1239,5132066197011603266104679483474121),(1240,9335065932723656458447),(1241,1139547611231748312),(1242,16644964481),(1243,9187528005075795230806),(1244,16644833409),(1245,9335174030110903435477),(1246,31435871735624144177905702),(1247,1040432681274720431),(1248,127008023109834),(1249,123709890977992),(1250,1044962120432017583),(1251,127005875364010),(1252,8486331036855090684078),(1253,8929260079443331440723),(1254,133055537406035),(1255,12550070355),(1256,15771295827),(1257,13208413754460270542886),(1258,8634085096041432768608),(1259,76171514199765411257778348),(1260,102816149790859),(1261,69521167655635012883234963),(1262,1121528813870252205),(1263,9187564045425672847533),(1264,9150670557827942449320),(1265,8523238036351483216022),(1267,132505715417264),(1268,120408805294214),(1269,1080987070167130256),(1270,27717009467),(1271,4612194984014522073136),(1272,3449203),(1273,319423290368873197568212156442),(1275,132502963200105),(1276,118211460325511),(1277,833263249520951440),(1278,13577312604388663763017),(1279,41376927422658410936198717563786805270),(1280,1558330689328922698),(1281,14429642890),(1283,25569525822),(1284,1085494518957400233),(1285,1918659564040838266886),(1286,3416435),(1287,1035945575932575878),(1288,9298280542513306992820),(1289,12282159242),(1290,1040449723772100783),(1291,114363102060679),(1292,13651153631026661179442),(1293,1139544860908814445),(1294,1053944579131490442),(1295,132505379938511),(1296,136901614297260),(1297,14429667475),(1298,76473708761179823164465352),(1299,12282183827),(1300,13208332681418425950255),(1301,37783396492986988307562525),(1302,1400676665629884486),(1303,129206509420683),(1304,129207314800838),(1305,111225640025575111036100625),(1306,963870386017198219),(1307,136349642858551),(1308,1117027414004408500),(1309,3481963),(1310,12685009069),(1311,6863017558368784269427),(1312,123709622509772),(1313,132506721837229),(1314,11585073225236054728730),(1315,109411771653779054783848495),(1316,3416427),(1317,833266547921584281),(1318,8892339564757392785560),(1319,123709756661965),(1320,1670894292203814954),(1321,35063092006408789468790858),(1322,1139543212782420168),(1323,1085497268072218825),(1324,111834677736913307106238519),(1325,9187564044322335940742),(1326,1085491220020134095),(1327,14020088508102268911676),(1328,127007553347785),(1329,1925210),(1330,40546362808845060489775204407403012247),(1331,136905573990505),(1332,828762948898177171),(1333,75264524642109965081100456),(1334,8389369947),(1335,1035925232752582790),(1336,11208441991),(1337,85770296074299),(1338,13577884617068354797616),(1339,14698070150),(1340,120410953146502),(1341,4722929486155286560797),(1342,118761685573767),(1343,15100141615),(1344,1058472370632253579),(1345,9335174025159879524520),(1346,8929206034605918544055),(1347,4722848400468722704410),(1349,8302003220902328230038),(1350,13577366650333239574576),(1352,8929264587446643253417),(1353,121510599155912),(1354,8486466158037581258886),(1356,9298280542513307254996),(1357,102261762416683),(1358,76473708761179823231574216),(1359,1080987617506721960),(1360,132506252337354),(1361,9187577559523492823249),(1362,4722884429816101527578),(1363,576493191252230170),(1365,38690090731581227435180057),(1366,132506252337350),(1367,118761685926023),(1368,1121530462130856089),(1369,284757342233196325944452268058),(1370,15975159621249294188566),(1371,8486475169637500305608),(1372,1585329197751697487),(1373,9335092956520846590159),(1374,576514084792041534),(1375,75264635363109005894017224),(1376,1121520017039089872),(1377,8486331036855090659496),(1379,8486484121854260568154),(1380,130307229155533),(1381,13208413754460270772294),(1382,824256049930616982),(1383,116010826260627),(1384,1121523315976634537),(1385,1040455771153162409),(1386,1121523315976364201),(1388,8560329705974331457736),(1389,1040455772629491847),(1391,1121530463808970968),(1392,129206576603275),(1393,8855419053355559501905),(1394,8265123242997524987979),(1396,1080992019110232231),(1397,623997044361407791257462669479),(1398,101717107859610),(1399,132506923425997),(1400,75264118786712700272099528),(1401,1228827),(1402,74960116115567355374223382),(1403,9298244509318241714380),(1404,1040450275608510671),(1405,1121528814205984976),(1406,14161199251),(1407,1728659),(1408,1085468127255675049),(1409,9335065932723656450247),(1410,9187573055923462799573),(1411,121509995208909),(1412,119861331779735),(1413,8486466158036507517062),(1414,127558852591655),(1415,981886983818403975),(1416,38689020838445948128845853),(1417,133603012305043),(1418,76171514199766513923891408),(1419,100615380738099),(1420,1878060425422848074),(1421,9187573055923462873301),(1422,1508769654561849426),(1423,626471413208890032881357258924),(1425,8634058125577939419271),(1426,2170475350252355925755882562535503),(1428,8486466158589753491590),(1429,8486466158589753491595),(1430,4746653365566915466453483746058440),(1431,579425459663930110651060027592),(1432,75264524642109967430238414),(1433,9150670557824788332719),(1434,12618009843415447429145),(1435,4381495706021261461097490666356870),(1436,114852675792881974466011165),(1437,111225787599529900205940815),(1438,75264524642109967228846280),(1439,118761685434451),(1440,10537320595),(1441,136903694680181),(1442,111834825765742652951044146),(1444,128457260727661745998151750),(1445,38219726978965011745184819119075328146),(1446,139103053611165),(1447,11812593707),(1448,8929206035155875692742),(1449,623997044324487282064853745838),(1450,1085494518957662409),(1451,1121523315976626377),(1453,132506990485703),(1454,213856823689222),(1455,1504253408134668358),(1456,103915661418669),(1457,118761685434439),(1458,544988887400448062),(1459,76473708761179823500034248),(1460,1040450275608019079),(1461,544988887132012606),(1462,103367400792108542938767439),(1463,1089990971021205705),(1464,11437499272096421175334),(1465,1094503917571063974),(1466,8560329705972183711912),(1467,8929061901822569136274),(1468,1089998115900416135),(1469,136905572950073),(1470,9187564032779745624237),(1471,136903762043084),(1472,130306356682952),(1473,8560329705974532849870),(1474,9298280542513307295960),(1475,76171514204273961841959128),(1476,9298280542513911234761),(1477,8892389116998885998797),(1478,1139547610493149365),(1479,1135044011537080521),(1480,4722888963654916128830),(1481,599232500034115663481835536518),(1483,842273746773524627),(1484,1121529912375042229),(1487,9335174030111171870889),(1488,1121520016703463627),(1489,1139543212446687408),(1490,133602945056915),(1492,75264192600716640590938286),(1493,9187573052624927908041),(1494,15637799081),(1495,1044962122311327951),(1496,132505379922118),(1497,1121515068766748853),(1498,9335174029561080512725),(1500,921139219441970303187357958226),(1501,1139547611365736648),(1502,15089954596491553226758),(1503,1121523865061097589),(1504,9187577545777651245257),(1505,118210050842758),(1506,127006881923177),(1507,1094493471136735379),(1508,4722645732437975711782),(1509,9187564043225576104141),(1510,130306088231117),(1511,76171514199766512648708300),(1513,1094503366003351690),(1514,1085495067505270953),(1515,9298244509318241714379),(1516,1135039612953682121),(1517,133606837706953),(1518,233104854622267),(1519,1121530463137759433),(1520,1008919575893114927),(1521,6936839127603273488371326264623110),(1522,13355924648406880313355),(1523,126458200178759),(1524,1089990971155439762),(1525,1058472920455176331),(1526,626472924513770026206316077244),(1527,9150666051479267909830),(1528,70428415458710187276583046),(1529,727942899128487870845396770822),(1530,1121530463137489065),(1532,8486344547104015343750),(1533,12618090910408166268950),(1534,12618090910408166268998),(1535,111225898316026437949849648),(1537,16107184225),(1538,9187564039927309738191),(1539,9335174027911947329752),(1540,1139547609419407541),(1542,134705007132872),(1543,576493741612023834),(1544,8892375600151817486536),(1545,1121528813870399686),(1546,1121520016837714127),(1547,9187582063123053093072),(1549,1135041812513890484),(1550,1121523863249158325),(1551,8929061902373466046630),(1552,69521536658088626178605256),(1553,132502896590993),(1554,8634058125027982229642),(1555,1085495617328111782),(1556,138548934877277),(1557,981904030141407378),(1558,1035927981598785670),(1559,8634058125577939419274),(1560,9187564045425740357849),(1561,132502896558225),(1562,1085496716772638891),(1563,1053962173465280650),(1564,1049465169229701254),(1565,13355929156954645700650),(1566,12483739711),(1568,94905289007702009469853725),(1569,1634898480936575074),(1571,10336018567),(1572,8855473083357954695207),(1573,1053962173465305226),(1574,9335169526511208620205),(1575,1053963823470985419),(1576,130304208887976),(1578,98416425255046),(1579,70730646787499311108415622),(1580,604188189753717388217981264050),(1581,986402129056063623),(1582,134705208270977),(1583,1053944579131490459),(1584,114852675792886373519163437),(1585,8486470663288824971398),(1586,7932924208295196278922),(1587,8633913996643820191879),(1588,1040432681274695830),(1589,14430101639),(1590,6862999539571422969994),(1591,7933036814229268979851),(1592,9187577559522083479729),(1593,8523413684433464967302),(1594,1040455773166624934),(1595,37783101309046415067316241),(1596,69823804979453883109982342),(1597,968382784086392978),(1598,111829918476942290041921591),(1599,1062978720112394410),(1600,8855446083207043825808),(1601,1878064824006098994),(1602,828762948495401098),(1603,109412398870107956040917039),(1604,4612194984015730008106),(1605,9187577545776375971992),(1606,118207567044679),(1607,4722803382066648408093),(1608,12282183818),(1609,101167352037514),(1610,1121528813870399654),(1611,8892366589103936454790),(1612,2072634),(1613,38689869460746876731506730),(1615,1049465171377447046),(1616,1035947225669755014),(1617,123617277286611945135743031),(1618,13651113095330943262770),(1619,1121528814205796553),(1620,111225898279992691517685777),(1621,113257281757265),(1622,13577731441903123890273),(1623,56826413423925238221193367),(1624,100617059385479),(1625,842272098110234792),(1626,9298244509318241452204),(1627,38690090848697359949873208),(1628,12550611091),(1630,102816082608283),(1631,1058472918575931567),(1632,12416573609),(1633,5111781311527983705351631355232316),(1634,1914089222441812010),(1635,1135030266030596189),(1636,1008891537675518010),(1637,100617126535303),(1638,8265123232005697019962),(1639,12322906976431257542726),(1640,846820508149126327687409426454),(1641,75264635254997872939532440),(1643,8486321992267675230262),(1644,127005338452103),(1645,1135028616763613340),(1646,127005405601927),(1647,12987070839973862924305),(1648,1085491220020134100),(1649,9335174027362191507637),(1650,11812552750),(1651,4908912642396202648349303235002568),(1652,96768432398353),(1653,13355929156955920621615),(1654,1121523315976298665),(1655,123708951314577),(1656,9335151509361906786461),(1657,34760011924705551143452694),(1659,1117024664621293736),(1660,8560298174177856389209),(1663,1008925627905581208),(1665,1121528814205788361),(1666,73146875099735434166681735),(1667,8597218681173656813736),(1669,13208386729564038815782),(1670,128106460790951),(1671,1932092624492609558),(1672,8043712772873949372554),(1673,130305752514731),(1675,824257699667894444),(1676,981896882577301642),(1677,8634116660276319305863),(1678,1121530463808970936),(1679,120410483581067),(1681,828762948495360138),(1682,842273747377643670),(1683,1843228),(1684,623997044324487282614945054891),(1686,1085466478122492072),(1687,1085497266528706761),(1688,15975398314228970872870),(1690,70730646931628243549544618),(1691,1013430876934668495),(1692,12765583798204147130397),(1693,921139219441970303187357696050),(1694,123709554401361),(1695,14314948153214964662301),(1696,13825851536),(1697,1121528813869506649),(1698,9335174032310597722319),(1699,1139543212648169648),(1700,284758551601751309691830812694),(1702,1139544861981777981),(1703,16980459747),(1704,626472924366146514227314466984),(1706,103916131229862),(1707,8929061902373466005673),(1708,1135026959375073342),(1709,76170370235846239772459062),(1710,9298276025712023183453),(1712,1049431081818857606),(1713,11812519982),(1714,96218878656657),(1715,1121528813870096557),(1717,83569393999959),(1720,75264635291046463315312792),(1721,1121528812259319953),(1722,13825605679),(1723,100617059377297),(1724,824254950418989206),(1725,70126220951324129169359015),(1726,132503232192657),(1727,8117553800061904306330),(1731,8043708259925653831707),(1732,8966158076143683952815),(1733,1121528813870317752),(1734,76169041687463665823367222),(1735,1139547609419653304),(1737,1094492919233421465),(1738,623997043402050974995499638963),(1739,9187573055923462537397),(1740,1824007880823758854),(1742,98967926169768),(1743,108203104088588605979025455),(1744,11437733490063571353655),(1746,118211392888967),(1748,9150422813660022513722),(1752,9298122867041077305433),(1753,8486186877131357364311),(1754,616568194535689516738900566168),(1756,66497856833785376934101131),(1757,62871485216827957081940108),(1758,1040450825364340943),(1761,1035937327380496551),(1762,1117005966950203439),(1770,9150566911255912357917),(1774,1094492919300546707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc4248a5901bd 0x97c22d873b141a 0x2354012886307fa 0x27220dec2ed134e) (w 0xe3c1278c7f0376 0xc0431e8ac9072a 0x212406f843f0caa 0x6f441a8677170a)) (q (w 0xc2c2688cdb0256 0x17c42988b8710ce 0x235407882ed004a 0x21840ca885f134e) (w 0x37c5c489c281bf 0xbb401285f10a62 0x37e4d388d501e2 0x14c406f8b8909f5))) (q (q (w 0x3c417680250be2 0x21a206fc9a711aa 0x270c43183fd00de 0x21843bd855f0afa) (w 0x219c268819510be 0x942f88531170e 0x269c46a80f105da 0x2d1413440df81be)) (q (w 0x1d0c39d8703141a 0x9412f822108b6 0x3c417689a711aa 0x6f649f81528257) (w 0x362c32f863705f2 0x350211cc5b30cee 0x8e414b825f837a 0x17c409588350b66)))) (q (q (q (w 0x37c1f5809d032a 0xff433b884901e2 0x94430867510c6 0x4ae17689a711aa) (w 0x156c31b818d04bd 0x219c2b98adf1b16 0x269c09583030616 0x65442f886101e2)) (q (w 0x235406f809d07d6 0x304c433412b85da 0x235411cc3030616 0x65442f8861134e) (w 0x23541f58d7484bf 0x9ae06f819505da 0x20bc6608a4302a5 0x3c432d863704d6))) (q (q (w 0x235406f809d134e 0x9d453b428b85da 0x5545b8883502e2 0x218c33c81f11092) (w 0x1dbc3818731199e 0x157c2f285490ee2 0xa0c135882f0516 0x14d412f83b310be)) (q (w 0x17c42a08b3d10ce 0x21a40ca80df07ca 0x269c46a80250256 0x348c41a426b85da) (w 0x133c11081b1022e 0xd4c424882f02a6 0x17f433c8d7519d2 0x1cc45068863074a))))) (q (q (q (q (w 0x1e6c3b7876907fa 0x185421f86370a92 0x197c2af857f0bca 0x14d413586630fce) (w 0x3c412f8b3d10ce 0xecc0ca885f10c2 0x1f9404e83e507be 0x17c42a080df07d6)) (q (w 0xbb44d388d5004a 0x19ea06fc12b10d2 0x7c46748a7d131e 0x942f88d75105e) (w 0xf6442f83eb0fca 0x196c2f2840d0812 0x37c176809d086a 0x45e46a80f1134e))) (q (q (w 0x90418681590359 0x1c3c01d81c900fe 0x17ec30085490a96 0x1dac25e88df0b1e) (w 0x1cb43a48a49141a 0x1fe1ad85350e56 0x2e245788587022d 0x23541ec80250be2)) (q (w 0x3c44d380df05da 0x47c648812c822f 0x20bc0dd81f10276 0xfac3f28d7519d2) (w 0x196c2f2840d10be 0x2bc421a84090cee 0x17c45c483d9013a 0x269c07880df004a)))) (q (q (q (w 0x45c43482ed11aa 0x3b406b8484822f 0xc546c5863708d2 0x942f8811715be) (w 0x2744d380f101be 0x20ba08bc2ed11aa 0x1e7c005811f98de 0x219c29580cf106a)) (q (w 0xc0c4fc8b850abe 0x2e245c38c21054e 0x2b446a80250be2 0x197c141843308d2) (w 0xbb408b8531087e 0x243407889a701be 0x45c2988b871842 0x17c407880df1712))) (q (q (w 0xbb446a89a7004a 0x3e404580aa804b 0x2ae0a48735018a 0x33c02b808b08d1) (w 0x54a06fc10d02a6 0x1084234813300ae 0x4dc06f80a90cd6 0xbc62e80250156)) (q (w 0x15f42bf89f90602 0x2624331865f143e 0x297202bc0251356 0x26e4055c3d91362) (w 0x31740a940df804a 0x15f4078c5c30cb6 0x287208bc0251a06 0x19a40be812b98de)))))) (q (q (q (q (q (w 0x27ec0a9866d052e 0x45c1808bcb13f2 0x287c01280ab0326 0x1a62096c0df00ae) (w 0x4b40acc951160e 0xc042e085e70caa 0x940558193022e 0x15e06f8057143e)) (q (w 0x17b42f5857d14a9 0x9406f8a1f00ae 0x2ae601886480af 0x2c0c0558073075d) (w 0x15c05580730a62 0x54458f4057804a 0x2994096c2a11916 0x2be4205850b0a82))) (q (q (w 0x2ac319865f01da 0x26d40128bb511fe 0x920cac0250cd2 0x1a5401241ad8cd2) (w 0x3ac04280a48483 0x20d2075c4690886 0x219c434886d0932 0x20bc231895904bf)) (q (w 0x20ba135c84903de 0x3243ba828b84be 0x21240a982830542 0x3ac135846b01ae) (w 0xb7c0ec81d30482 0x9440a985c319e2 0x142c32085cf05fa 0x199c319865f0506)))) (q (q (q (w 0x65406f89bb035a 0xa2a064c02500ae 0x212414b817d03e2 0x177c336815313f2) (w 0x10cc34c85c30bc2 0x142c32d86410b9e 0x199c319865f0506 0x65406f89bb035a)) (q (w 0x28b413440eb804a 0x21a443688350a6a 0x157c0128c9910ce 0x2b432f82830cb6) (w 0x11a4232830301ae 0x6b433380c901d6 0x65406f86331376 0x54a02bc02500ae))) (q (q (w 0x9434c89510f9a 0xc0c49440c98156 0x254410640df8a92 0x1414064824a832b) (w 0x19642bf827d0292 0x2dfc50f85e70ca6 0x199c06b849b091a 0x32624980ab004a)) (q (w 0xebc62b84610269 0x564106424198d6 0x194c2bf80c90482 0x17045e585eb0bce) (w 0x12340128b7f143e 0xaac02b84930156 0x56633680248193 0x56442486690191))))) (q (q (q (q (w 0x28e434c40c9804a 0x834333815112a2 0x12446de8b668483 0x26e44da83d90916) (w 0x15e01280570192 0xf64064cd2f12b5 0x944dc89b514ba 0x26e40128a5d0d22)) (q (w 0x2034617424b936a 0x9f6319865a84d7 0x70a148c5e5143e 0x94153c80d0cda) (w 0xa4401242ad83a2 0x199431989128523 0x83c1098bad0326 0x74415682910156))) (q (q (w 0xa4612583a1004a 0x54a156c9130155 0x197c128850b03a6 0x18cc27c85c90d32) (w 0x9405583cd055a 0xa746b542b78742 0x8843ab88350a46 0xff41c989f30e8e)) (q (w 0x206c43685350206 0x1e64432886910ce 0x6840ac86671092 0x2a5215fc4d1004a) (w 0xafa160c1c3000a 0x21841ea83b3169a 0x287c4dd886300ae 0x92c15b802507b2)))) (q (q (q (w 0x170c0e98698857f 0x74c33682c083a7 0x287c31989bb057e 0x92c02b8025056e) (w 0x20342e08c2e856f 0x13f413542bf8bd6 0xadc15f80ab0a62 0x9ae0d680250522)) (q (w 0x152c0d3815503d9 0x1d343638903056a 0x14d40818d390ea2 0x2194436881b07fa) (w 0x9440a98cf103db 0x15fc42486670cbe 0x9ac2f481590abe 0x219c431805710c2))) (q (q (w 0xc043198c711376 0x92c1ea8025079e 0x2a8c16583d910d2 0xf541e783010c66) (w 0x148a148c0250496 0x20043a384790eae 0x206c14e83fd0726 0x20bc12f886510da)) (q (w 0x21242688b4d03de 0x2a8c0ac86670d32 0x31c4148865f0506 0xecc2e7826b0c82) (w 0x18cc431805710c2 0xf541e783011376 0x19a4012824b07b2 0x15fc5ea426b804a))))))) (q (q (q (q (q (q (w 0x17042be8b2e8523 0x351c2f587390bda 0x25441288152856f 0x19a430842bf804a) (w 0x15cc2f086550d32 0x179a162c2b70afa 0x15c15f82c501e2 0x92c1358291004a)) (q (w 0x340c2be8c0681e3 0x92c0788a5d12b6 0x178433140f1804a 0x14d452886d285b3) (w 0xbe40d3886d106a 0x18d40a98201105e 0x219c336865f1092 0x19a4430886310d2))) (q (q (w 0x179c1d6857f06a6 0x3c44c482d915f6 0x15c012826b056e 0x1a3c5e040f18496) (w 0x3c4055853112b6 0xa82135c24b004a 0x4b432f42d9827e 0x18cc05586690a16)) (q (w 0x4ec055412d804a 0x4fc09642df81e2 0x21c09a412d8156 0x15c57f8422810f) (w 0x294042808685c3 0xa5c14e82e10886 0xb7c27c8667025a 0x92c01286330cbe)))) (q (q (q (w 0x2ac13583a1055a 0x19ac012408781e2 0x2124660828a81e3 0x3c4043412d8506) (w 0x26e414882be810f 0x9ae1be80868497 0x1552145caa11371 0x92148c5731a9e)) (q (w 0x77c4a342df8cce 0xa5c4248a6b16e2 0x19042e780250cda 0x1a62170c2830a86) (w 0xb840a985c31ace 0x2ff40aa87430e06 0x1504436857b0aae 0x3474148830305be))) (q (q (w 0x15c430846f0ae6 0x19a446680f110c6 0x287c21d8025079e 0x157c0f64291810e) (w 0xb2c0ec88490bd2 0x74c34c8cf102b2 0x218413580250b86 0x10ec078886300ae)) (q (w 0xb864338869010e 0xb8c42482c103d9 0x54c34c81590596 0x157c2bf85df0bca) (w 0x21a443080250cba 0x64c5d141ed90ce 0xbb6012825102a6 0x7bc4178a2104bd))))) (q (q (q (q (w 0x178c33688490582 0xa0c32c82ed0d32 0x19042e782e103da 0x19a446680f110c6) (w 0xeb41488a1f0876 0x9402b80871542 0xa2e01286670516 0x12741d683a10559)) (q (w 0xa2c4da80870156 0x17440f1854a8517 0x240c51d858f0b2a 0xad20f1c5350f42) (w 0x4ec363881b0206 0x21240d385950f06 0x185434c866d0596 0xff429a81e30bf6))) (q (q (w 0x1de41c8866710da 0xd4c01280ab10d6 0x3c4431805710c2 0x9ac043828b1526) (w 0x15fc0ca869883c7 0x170415b85e70ca6 0x21c02b8025079e 0x199c0f6419581e2)) (q (w 0x1de4431802513f6 0x15c078837b1656 0x2a4c0ca83010876 0x2e8c043828b04d6) (w 0xb8c17281530afe 0x2c2c02180250262 0x3c41bd800500ae 0x77c0ca8301087a)))) (q (q (q (w 0x21c145826b1526 0x65425387790292 0xa2c549886703c6 0x161c0ef826b010e) (w 0x28941ec8b2c832b 0x6540f1c9b9136a 0x9ac02b80250b0e 0x2bca0cac28b01e2)) (q (w 0xc0c65089a3003e 0x21b41fe846f075e 0x2ac60a81ed8cce 0x15c4308353004a) (w 0x21c14580f110c6 0xd4c0f68024855b 0x3c4431805710c2 0x30b20f6c0870516))) (q (q (w 0x2464683893d1506 0xf3c1bd80050092 0x3c401282ad03da 0x21a40ca882f0516) (w 0x940d681e3035a 0xa2c078826b00ae 0x3474125834c832b 0x129c023843b087a)) (q (w 0x170402c837b0602 0x19a457d89dd1526 0x944dc80ab0522 0xa2c078826b010e) (w 0x40c6934059832a 0x78e1fe89a3032b 0x5660ac88611092 0x5640f6c66710d9)))))) (q (q (q (q (q (w 0x218c1ec83af0606 0x15c012849d136a 0xd4c078808708de 0x17aa0acc0590516) (w 0x179c2bb80250482 0x78c4314241936a 0x21b442489290606 0xd4c078808708de)) (q (w 0x218433381590516 0x16402b80250cda 0x2aa02cc14100af 0x21e02b83dd07b6) (w 0x97a02cc0590155 0x2bec32f82970506 0x26e442481530c82 0x824103882f0192))) (q (q (w 0x1a3c2f585e7032e 0x19a433680570d22 0x173c04380250cce 0x92c34c40c980b2) (w 0x8240a98c5d0cbe 0x26e46b980250bd6 0x15c04380c90a62 0x3ac221415980b2)) (q (w 0x196c32f82c504a6 0x1a4c34681530602 0x45c0ac85c30b82 0x32429889b91ae6) (w 0x21c012866b00ae 0x28ec11340c980b2 0x1cfc4178b8d16ea 0xadc5fe82070bc2)))) (q (q (q (w 0xebc5bf830310c2 0x16942e185c102a6 0x19a42a080870cda 0x19ac43180c908de) (w 0x35cc012866710da 0x3ae02c80571372 0xebc5bf8b231941 0x1df43b580de822f)) (q (w 0x69c08b82ff0db6 0x157c433882f0a6a 0x17ac2f38afb040e 0x2124434886d01d6) (w 0x19a433680571372 0x21c01286670cd6 0x15c0a080c900b2 0x1663a7851880af))) (q (q (w 0x1cfa043c05710bd 0x1e245b685a51692 0x1fb2064c5350616 0x109c29086e70776) (w 0x34ec1578519097a 0x8043708153047a 0x16e44178787040e 0x333c46f81a5034e)) (q (w 0x1cc43a78a49141a 0x19f42a4876f0ed2 0x173c4dc8641004a 0x14d4043835b0156) (w 0x100c112847281bf 0x6ac0d280e281d7 0xad46a6851881c7 0x1e04363874f02b3))))) (q (q (q (q (w 0x3ac07188df0f06 0x17ea0f1c35b0cfa 0x1df43bf89f1085e 0x38c4c288df07f2) (w 0x78c08381050d5e 0x19f406f8307061a 0x21c05585cf004a 0x10bc52940e38a6a)) (q (w 0x1df44f884b11772 0x6ac0ac41e38b1e 0x4140754159820e 0x12f40f184b681d7) (w 0x1aec3d7872307f2 0x5c183815901d6 0x1dac3a7854b0a92 0x1e0c3be87810d8e))) (q (q (w 0x194c2bf80e30b1e 0x17042f585e70abe 0x3244308b7f06fe 0x11bc012867d0a6a) (w 0xd6c4dc86410156 0x9443181ed010e 0x9443388690cd6 0x9464c80250cd2)) (q (w 0x2dfc6a78b82802f 0x15cc57d89430b82 0x26e402b8025002e 0x15c6ba40178156) (w 0xff411c897081c7 0xecc237866710da 0xd6c4dc848d10c2 0x21a41f1866b10c6)))) (q (q (q (w 0x2ac01280170cd2 0xb7c2a040eb810e 0x38c075c66901d6 0x3ac0124105804a) (w 0x566334854081d7 0x8fc6768ce31a59 0x2ac4dc80250ae6 0x814671815283c7)) (q (w 0x26e401285e50402 0x310c0f842278156 0x7bc0d0823991be 0x21a4335853510c6) (w 0x89c2f4855f0cd2 0x21b40ac81e310ce 0x3ac1f68667072e 0x23341a38105105e))) (q (q (w 0x940558087002e 0x14d411c401780ae 0x14bc00b40eb969e 0x200405b8834820b) (w 0x8e60ca8c9882b3 0xd6c39d8749097a 0x21b41fe8869010e 0x218c245886105be)) (q (w 0x5c01286690cd6 0x7942258a468497 0x1d443a686f11476 0x21240ca81a7097a) (w 0x5540b9882f0cda 0x219c0ac83030aba 0x92c5b68bfb17fa 0xb7c436854107fa)))))))) (q (q (q (q (q (q (q (w 0x21a4335886306b6 0x127c043866910c2 0x11bc012869d0916 0x902125c105002e) (w 0x41400b81df0282 0x1a6412a86028483 0xad2135c1731aaa 0x20a0e4c1cf0392)) (q (w 0x1ef405784030136 0x18543c2864f0d5e 0xb2c0e786990b72 0x11409a40838cfa) (w 0x157450e81f308c2 0x20c04dc99b02aa 0x20d4110806500c2 0x1c7c43788011036))) (q (q (w 0x11bc09d813f0956 0x212402b885f0b9e 0x295c180837f0abe 0x81c3f285e70496) (w 0x5c08280250bd6 0x20e110809a80c3 0x6ac505802701d1 0x9a415c8127015e)) (q (w 0x1c0c36380e70002 0x193c3de87b30d9e 0xb2c16886990c2a 0x88409d881b0106) (w 0x944378801106a 0x217c424801708de 0x12ac38f886900ae 0x295c180837f0abe)))) (q (q (q (w 0x8040a9823d0496 0x81c3f285e7032e 0x4fc03081050bd6 0x20bc100815304d6) (w 0x17ac2f381970482 0x19a433588630cda 0x600b8105004a 0xc04520834b1705)) (q (w 0x17040ca8000804f 0x5c02b802709fa 0x218c33688490496 0x2182000c0250cd6) (w 0x2d9c24888670192 0x21a42a088630002 0x11bc01286690cd6 0x5c436824b020a))) (q (q (w 0x1de4000c05710be 0x291441f4027802e 0x40c0aa86c71aaa 0x215441389bd0e86) (w 0xb2c06483fd16da 0x9417188630616 0x219c0a9805710be 0x65c329869912a2)) (q (w 0x17042f585e70abe 0x15040138b3109fa 0x19b4334866b10c2 0x9443680010926) (w 0x41400b846f00ae 0x8e4012400185be 0x1d2425e8017004f 0xff423784550e76))))) (q (q (q (q (w 0x21841ad82df10da 0x400b89b50926 0x20e5798ab280c3 0x219c0ac89911705) (w 0x150403080ad0106 0x11bc02b82df10da 0x26d4252849310c2 0xd6c2c38001002e)) (q (w 0x20bc53f80168003 0x601283c30002 0x21c00081ad10d1 0x4cc025800a8003) (w 0xfcc2348aaf019e 0x1d2415c84bd0342 0x333c399872b0d8e 0x884334886906b6))) (q (q (w 0x218c01288490206 0x21b409d881b0766 0xc041cc8b510606 0x50449d80f116de) (w 0x4055853100ae 0x20d401286670cda 0x13e402689ae802f 0x402b802512b6)) (q (w 0x1364da80f10156 0x24ec23486671509 0x14c400b814101ae 0x402b8025009a) (w 0x2de200bc0f10156 0xcfc19483270cda 0x943348818809b 0x2c72030c0570b2e)))) (q (q (q (w 0x20e1fe878d0a6a 0x1e34041890b00fd 0x443381ad10d2 0x21ac3f283c1136a) (w 0x5c430886d07fa 0x182041c0f110c6 0x15c0128531009a 0x20ba026c0ab0002)) (q (w 0x256c2bc8d75128a 0x943348541009a 0x13605589b500ae 0x944ad857906a1) (w 0x18605589b50002 0x212408183b718f9 0x206c1fe86150cda 0x21a41ad80ab0276))) (q (q (w 0x9443688350cd2 0x1a6204dc0f110c6 0x18409f809b1916 0x40128083009a) (w 0x5c43080ab136a 0x1360c6855a802f 0x13415089c51a81 0xcfc3df865b0c6a)) (q (w 0x14c41f7813f0af2 0x2b244da8057004a 0x2f7a026c0010156 0x94026895b0d2e) (w 0x13605589b50002 0x14c2030c68d0049 0x18432d83490d22 0x2b240268bb50602)))))) (q (q (q (q (q (w 0x26d40008025002e 0x50401286670156 0x19a462740178156 0x5c02b80f1004a) (w 0x3c43348374809b 0x14c402b8017071a 0x9400080ab009a 0x13634b83d0802f)) (q (w 0x2b7c030c8050cb5 0x15cc0f18ba88107 0x1a3c5ad8ce1156e 0x9404186330d1a) (w 0x26e000846500ae 0x1d3c6678d3d0a31 0x9a437f87010e5e 0x20d442488690e3e))) (q (q (w 0x2b406b809b1372 0x119439a84690606 0x19b433488610a82 0xfcc00b8001004a) (w 0x26e2055c3fd0be2 0x19540264027804e 0x44d5809d19c2 0x334c01286330c6a)) (q (w 0x13600080251356 0x15c041868f0049 0x150404d40af8002 0x11a406b80250cd2) (w 0xff4055802710c2 0xfcc00b80010be2 0x26e0f68024804f 0xf0c0124027804e)))) (q (q (q (w 0x38c4174027804e 0xd42055c1530402 0x32601289b90002 0x196c31983e301c5) (w 0x179c2f48227105e 0x5c00080250192 0x339c20d40c99372 0x97c2068b4a81cf)) (q (w 0x1e34172882f10c2 0xecc2f2815301d6 0x1a6414182bf04a2 0x39c17f86330fce) (w 0x19a4424886900fe 0x173c00080570cda 0x3c44318641004e 0x219c2bf857d0abe))) (q (q (w 0x21b400b80c90ae6 0x3a601289b90cce 0x3a4219866701cd 0x94064857d0ae6) (w 0x26e400b800100ae 0xc346cc40c981e2 0x1d3c3d68549097a 0x1df43c086290ed6)) (q (w 0x21b429a858f14a6 0x8f4336884905be 0xc040a98867084a 0x157c2be857f0ae6) (w 0x190400b80250cfa 0x3a6434835b1372 0xd6c29a870d14a5 0x26e400089b310da))))) (q (q (q (q (w 0xc6c20d40eb804a 0x219c4dd85550602 0x3a44d9854101d6 0x170c2e085bb10d2) (w 0x401280c90b4a 0x218c4dc8027002e 0x1a3456f40c981e2 0x198c0c980aa81d3)) (q (w 0x8fc56f86350ae6 0x26ec0748afb07c6 0x5c00080251372 0x37c58c87688157) (w 0xc2c59283870a92 0x201403f88610f1a 0x179c2f588490abe 0x402b80250cda))) (q (q (w 0x14d4431835b004e 0x2ac43381ad10d2 0x5c07880c90136 0x1fc3c6886081bf) (w 0x402b855f100a 0xfa4071407f90ce 0x89c0a98633105e 0x1fc2f48ce30cb6)) (q (w 0x26e400b8001004a 0x218c01380df0766 0x26c05581ad10d2 0x198a03fc0f10192) (w 0x4012866d025a 0x15fc2d989b90c82 0x6b42e7800100fe 0x26e404d85f10156)))) (q (q (q (w 0x299c037407f802e 0x2bc4af88610c2a 0xd6c29a807f09a2 0x9c00081ad10d2) (w 0x26c055886710c6 0x5c07889b90192 0xc2c041886080ff 0x18543be876b0a92)) (q (w 0x3ac529858f0abe 0x16ec434835b0a6a 0x2ac433807f0b4a 0x3c443180c90136) (w 0x402b80251372 0x22da03fc027002e 0x3382041c57d0bbe 0x400b8083180e))) (q (q (w 0x20c13e807f004a 0x94000801700fe 0x1a3c13e8ce08107 0x94000801700fe) (w 0x2bea04dc0010cb6 0x108c22140ab813a 0x1faa052cb4b014a 0x1dbc398878d19d2)) (q (w 0x2be29a830b0a92 0x2be0578ce90fdd 0x21840578ce90fe1 0xb9c0e980a50fc2) (w 0x19b43358251009a 0x1a6409f83b30bca 0x256c2988ce10cd2 0x4ec02b865f0282))))))) (q (q (q (q (q (q (w 0x15cc2be855f0be2 0xac041809b1352 0x94000801700fe 0x157c03788608057) (w 0x2d6c2f3886716a2 0x1a444ad852d14ae 0x401384d109f2 0x19ac431866910d2)) (q (w 0x5c012866710da 0x564136404d80fe 0x1be34e88350e3e 0x1bc2f981c7105d) (w 0xc2c433855d02aa 0x150409f805710c2 0xc0c3a887030cce 0x13429883b3199e))) (q (q (w 0xd6c25e874d0e5e 0x218c3368849032a 0x1fc00080170cd6 0x943348869004e) (w 0x1c7c13440178056 0x11ac05680d7106a 0xecc6678303002e 0x1c0c397804d0a62)) (q (w 0xd6c25e87510e9a 0x21a4431886d032a 0x19a433586671092 0x1fc015813f0cda) (w 0x60008025004e 0x26cc5688b9f0a81 0x26ec05540178afe 0x60008086804b)))) (q (q (q (w 0x217c50f89dd02a5 0x2b7c4dd80170c6a 0x179c346865a804f 0x1362e181528057) (w 0x54a02bc02b0afe 0x1cd2037c02b0afe 0x197c34c82a10866 0xda449583010c66)) (q (w 0x2c39b83ad1656 0x2544015857f0afa 0x11a203fc05700de 0xebc64f80cf15fa) (w 0x210a03fc02b00fe 0x15342a4815f0a6a 0x219c2a6815f107e 0x1f543b583af0606))) (q (q (w 0x44cc8083905e 0x19a4100802b0abe 0x15c03786670bd6 0x19ac16289c8810f) (w 0x17ac4fc820112a2 0x26c336823a8137 0x199c03f8007010e 0x15e015805700de)) (q (w 0x4d2037c3fd0971 0x4ac041407f8e6e 0xb144fc817d0cd2 0x30f42bf855f0002) (w 0x197c128866b052e 0x19b401580570c6a 0xff422d402b8cce 0x9e013802a80af))))) (q (q (q (q (w 0x4015cabd10c9 0xb9431388648107 0x94461e808302a6 0x20e336866b0766) (w 0x20c5f684d10055 0x46a2865f0a16 0x19b461e83d90766 0x54c67881488057)) (q (w 0x1c0698b768107 0xa5c2d98082810f 0xf641ee865f053a 0x35140158aa307aa) (w 0x27c43ea4027804e 0x9c42f402b8bfa 0x2b6419f85548107 0x2960d98d648137))) (q (q (w 0x1a1a055c74108b5 0x320c3e940af940e 0x37e1b587d68193 0x3072071c4d70a49) (w 0x120433140e984a2 0x28ec3eb40eb8cb6 0x169c35280ae81e3 0x4162538988815f)) (q (w 0x14a2093c3cb0a4d 0x4302412b877a 0x4ce26c84ba825b 0xd6c46f85f90979) (w 0x6ae4c982c8832b 0x1a6a0d6c731123d 0x306c6c541b3851a 0xecc47c41c79a3a)))) (q (q (q (w 0x37e1ad80de839f 0x72a0e9c4d71579 0xd6c25e41e3939a 0x2b2c433422787fa) (w 0x11c423a87228473 0x6b60d6878c847b 0x2fea120c4790a51 0x92e23c852912ee)) (q (w 0x97e35384e71579 0x2552099c1030265 0x343c48f426b8c2e 0x23e2148c30b0517) (w 0x2cfc25c42ad807e 0xafe69281f2855f 0xafc162c9950501 0x276400542bf9a4a))) (q (q (w 0xb7e15f80cd01a6 0xafc13a86df1425 0x7cc13b81aa85c3 0x2a7a0d5c2bf1962) (w 0x23445382df03b2 0xaec13d817302d2 0x19b465888eb0356 0x284a0d5c8c105c2)) (q (w 0x6ae15f81ab036e 0xafa15dc46f065d 0xf9a16fc2e1190a 0xb243368aeb04ae) (w 0x6ac17082bf04ee 0x271c00289930ce6 0x6dc0f982df036e 0x3c42ca41ab85be)))))) (q (q (q (q (q (w 0xafe679886281e3 0x179416fc04903dd 0x35c6378baf1382 0xb8e55a86a085c3) (w 0xbb60a685c313c1 0x247a177c221154d 0x11468342f78d4a 0x6dc16043058e6e)) (q (w 0xc144958a8117e2 0x53c14b82cf000a 0x30e461342c182a2 0xb5a182c005101a) (w 0x168464f81c3019e 0x7c42f283ad075e 0xc6e1828c390016 0x168468682d70385))) (q (q (w 0xc761d683af142e 0x29c41d884cd1a31 0xf3c2f281f11a1a 0xc16182831b063a) (w 0x7cc6838d0d075d 0x53c2b982c1060a 0x2dc12542c182a2 0x213c42887ff10b2)) (q (w 0x19ac334837a8497 0xbf41a58d94860b 0x8ac1198a110b02 0x2c0469681ea8637) (w 0x18ac18d431d8456 0x9cc18e822b02a6 0xaa18dc277036e 0xef44f7402b8a6a)))) (q (q (q (w 0x21e448488728643 0xc9e43a887f10f6 0x35c2194c9d51145 0x145c44a432f90fa) (w 0x197a19ec8a9110e 0xbae175841f0862 0x15a1a2c4790fb9 0x30545da40578616)) (q (w 0x664430434d80e6 0xc721aec86d0333 0x329444c431d836e 0x23743e8436b913a) (w 0x10f4098436d90fa 0x14c09d84a9065e 0x46406180d705ba 0x15fc0a9857d1426))) (q (q (w 0x8ac13982331422 0x1e41ee8374865f 0x19e40a4804b1afa 0x127408c80c30456) (w 0x14061816505fe 0x54c50981b50cee 0x9cc1158a110afe 0x11521bbc32f0466)) (q (w 0x21841bfc2911396 0x1f544b589f1064e 0x12a427781230006 0x48e23780010602) (w 0x12741bb80510291 0x2b410a832f0246 0x8c417581190186 0x35c0028c9f0afa))))) (q (q (q (q (w 0x15fc0a98a130cee 0x9cc11581c71422 0x272c2ff41238466 0xb74029836c8463) (w 0xf7433c837480a7 0x35f402880790096 0x1406181650232 0x12e1158153036a)) (q (w 0xc2c1b587f508b5 0x14411888b080a3 0x223c652888a80a3 0x27c41938051136e) (w 0xc33c87d512d6 0x12c4678a5d105e 0x21f43e882ff00a6 0x19dc091865f0c2a))) (q (q (w 0x71c2bf81530002 0x8ac11982151422 0x9cc18e85cf015a 0x284c08c80d704ee) (w 0xca419e404b8cda 0x25ac1ae40519152 0x35c00080030faa 0x247a029c233015a)) (q (w 0x2192091c0010006 0xc3e786210a3e 0x36c443241658002 0x23bc0b2866d038f) (w 0x1f1c45341658abe 0x11bc33181650463 0xeba0b2c46f1686 0x1bdc2af8c9f14ea)))) (q (q (q (w 0x1e3c0b281410cc6 0x9cc00080030c0a 0x12c50980c3000a 0x20bc029846f01ae) (w 0x14e13b8a130dbe 0x48c3a089cf08b5 0xc0c06b80ad10c2 0x14c11985410aba)) (q (w 0x343c091405384ee 0xdfc3a9888c82cb 0x1f543a089f1064e 0x402880030246) (w 0x71c59d886480a3 0x19b42af823111de 0x27c43c7832719f2 0x14400187d50c0a))) (q (q (w 0x2b400085410532 0x14c06180d7000a 0x9cc13b8a130096 0xa42025c2150466) (w 0x21ea028c00101fe 0x21b402888751a92 0xff41b5405190ce 0x334443a40ff8bfe)) (q (w 0x8c63368a10838f 0x7a40cb866d0635 0x7a65098277036e 0x3fc50680030fa5) (w 0x8cc10a80010c2a 0x197c237805085d7 0x9cc029886705d6 0x21b410a8233015a))))))))) (q (q (q (q (q (q (q (q (w 0x150400282990466 0x9dc50980d700a6 0x7a441840518466 0x14443987e900ce) (w 0x14c02581410462 0x35c139822b0466 0x1082025c6790cee 0x1465f4865f086a)) (q (w 0x2772029c49d1b1d 0xa5c6cb41e98d16 0x18bc62c8b988463 0x1b12175c297045e) (w 0xc6e0b98299000a 0x10ec4f3809d0951 0xc7668e8d8b0e72 0x11620e7c1cf075d))) (q (q (w 0x19e461b4327816e 0xcb417e812e865f 0x23b4540412f9942 0x198a19ec0d71426) (w 0x14585435d8ef2 0x260c03b873686d7 0xdd62308ca086db 0xc041bbc9170761)) (q (w 0xe1e6e183ae86ff 0x11b21c6c04b04fd 0xe3e18f841901a2 0x2184436890910c5) (w 0x326a1c8c86910ce 0xac436439386a6 0xae000886910ce 0x14921cac11d0f2d)))) (q (q (q (w 0xe3413d439988ee 0xede2bf85ec871b 0xe321ddc0d91221 0x9a1e8c16d0536) (w 0x2e2a013c3a116fe 0xf4c53043d585fe 0xf8e003892287bf 0x24721f2c1b11279)) (q (w 0x1ab409342f585ea 0x38e35380e2824f 0x232095c6ad0255 0x127413e408d8d56) (w 0x9ae351826a84fb 0x136a1a0c0030681 0x25c23443e78002 0xfa600186a0812f))) (q (q (w 0x29ea1f5c6a50c41 0xc01543ed8d4e 0xfbe0008af48057 0xdd21fcc0010d7d) (w 0x19040464375803e 0x100e3548cb6811b 0xbca1a0c0010681 0x23c04b42f382a2)) (q (w 0x103614b8d50812f 0x276a20dc6ad0ea5 0xc1f7442581a2 0x13dc1928bee87df) (w 0x23445c083ac884f 0x110e3048464887f 0x1572225c2d318c1 0x97c49c44738aa6))))) (q (q (q (q (w 0x1afa23dc8f91b62 0x272a240c8f90e0e 0x3fe0648a0d01fe 0x201a120c2411001) (w 0x149c23c8db109ae 0x23c2222c4450a52 0x2b320bcc1790316 0x135c44144858316)) (q (w 0x13c431448b90ea 0x114618584508923 0x15321b1c38106c5 0x57c2ea83ab0606) (w 0x6a24cc3b305ea 0x203200dc0790286 0x149c432414387b2 0xfcc26784d112ae))) (q (q (w 0x1f543ab896b08b6 0xecc00180010c0a 0x2c1b8819e893f 0x11e443086f30d6a) (w 0x29b409b88631002 0x97c55e881b09a2 0x4d4001800111f2 0x19e450e419f8766)) (q (w 0x128e33a8a7104bf 0x128c08e8c5b1439 0x88417144a38cea 0xc000867110da) (w 0x20d44b18135015a 0xc0c68742e39092 0x55433c82e28953 0x258c0058a270612)))) (q (q (q (w 0x27bc43842e38946 0x128e08d82e28613 0x133c204849f10c1 0x67c432895700e6) (w 0xec4181866b10e2 0xb8c05683711a3e 0x116a0cfc4a3026a 0x149a171c26f12d2)) (q (w 0x34e431387470eae 0x4dc09f881b10ca 0x21841fe82e302b2 0x3434286817d175e) (w 0xc0c1d981550042 0xec41d681f31232 0x88443180030002 0x14c2171c86d106a))) (q (q (w 0x2c461883df181a 0x2c62b983d907aa 0x3042077c0ef0269 0x21aa1eac439119a) (w 0x8141db449f9956 0xd3e1a780f8876f 0x1382251c58b0015 0x12ae29285290772)) (q (w 0x1dea105cc050415 0x184a25cc5e70d22 0x2f1c11a8ddd0cae 0x10641c7853d086e) (w 0x28aa1c7cbc7046a 0x17942c044198442 0x51c17344378692 0x1a64128866d0426)))))) (q (q (q (q (q (w 0x84a0a3c1970caa 0x14c298819707c2 0x15e42b9895b028e 0x1f5c3ca898a80a7) (w 0x30f4075855f0002 0x195450a831a828f 0x1672128c14d086e 0x218400187d70e5e)) (q (w 0x25140738af105cf 0x83c09f814704a2 0x19b40a681f50002 0x1dc1d985410cd6) (w 0x1a6417f863b05f6 0x14c41e681510cce 0x51e0ec81db0cd2 0x5341a48bbb19ed))) (q (q (w 0xb8e171884884a3 0x5344878b75074e 0x1504335866d03a2 0x94413e82fd0cd2) (w 0x24ec3338699028e 0x7640ed853100ee 0x30b400283048637 0x744335866705c6)) (q (w 0x1dc49d81470cda 0x1dc107831b0a62 0xb641ae42e38a62 0x5340a882e30c76) (w 0x14c40a382510cce 0xb660ec81db0d32 0xc040398b6f05cd 0x21ba171c0010766)))) (q (q (q (w 0x4435886717fe 0xc3eb879505cf 0x83c4a282e304fa 0x51c12882d90002) (w 0x1504335869903ea 0x1dc1d986670cd2 0x51e0ec81db0a62 0x51c10083d91a81)) (q (w 0x2e420a3c53100ee 0x256c0a3420f8002 0xebc6c342518af2 0x400180190cda) (w 0x51c278850109a2 0x32a40a087ee84fb 0x1e54457800103ea 0xd6c47284b70e9a))) (q (q (w 0x15f421b855f04fa 0x1344128895b0686 0x9f61fe8147029a 0xfc16cc66d10a9) (w 0xb6608182d885c7 0xb6418dc0010031 0x140413e882705c6 0x21d213ec14709a2)) (q (w 0x18141d7878f1952 0x7d40a087eb0002 0x226c1a184370abe 0x9440a6895b0afa) (w 0xb660a384f104fa 0xb6401f866d109d 0x9f60a384f104fa 0x12ec081866d10b1))))) (q (q (q (q (w 0x50417842d98e9a 0xd6c16c872f0f1a 0x227445f84d10742 0x51c280882909e2) (w 0xb641d7887e85b3 0x9f433388b11172 0x256c1a1857d086e 0x9460a3814d04a2)) (q (w 0xd0c1288b5110c1 0x13c433384f912b6 0x43eb4251828e 0xd44334825084fb) (w 0x12946c54147828e 0x43ed81e284a3 0xb660d38c0e83c7 0xd6c3eb8a3b0b1d))) (q (q (w 0xb8e000886310d2 0x23e43ef84d9118d 0x17c45c442f18d7e 0x87e05c821e86a3) (w 0xe061c083890b1d 0x6260c481810a95 0xe2611f83970e71 0x23e21f0ccd7107d)) (q (w 0x69c17a443788ee 0x8fc0c58a6a85eb 0xf6437b44bb992a 0x15846cf43db87b6) (w 0x6760ce8d6089b7 0x2daa277cbeb124d 0xc0628801090e 0x199c24844f190de)))) (q (q (q (w 0xefc47c44918ce2 0x69c1c983ac89f3 0x19d447c88690766 0x67c08e882f1092) (w 0xe4e43680010006 0xe4c43186271349 0x21b4181832310ce 0x4f4400847901f6)) (q (w 0x219423c81cf10c2 0x4f409a81411002 0x400180d30272 0x2a1a0e7c8610016) (w 0x34c140821515e6 0xe4e09c881a8647 0x90227dc8630206 0x18143ab8001027a))) (q (q (w 0x9061d980010006 0xbfc5e9866f039d 0x73c1e48241075a 0x4cc1c944fd90c2) (w 0xd94431891f0e9e 0xd4c18c84fd0602 0xf2412083ad075e 0xc0e786731092)) (q (w 0x4ce00588610002 0x73e43586f71519 0xf6443284911579 0x1e3c3338871039e) (w 0xecc00180010c0a 0x197c31b82f88483 0x20044378987053a 0x23e4237847908ee))))))) (q (q (q (q (q (q (w 0xc1ec8a1f10ca 0xc8a17cc3b30002 0xc6643488490002 0xe1c37b824105f1) (w 0x5540bb816d1792 0xc0ef81a70632 0x5b643488490002 0x2c0b68c67105d)) (q (w 0x5de07d879682db 0xec4010801f16ed 0x21b41fe84bd06a6 0xc48f874f0cde) (w 0x19d443181770002 0x2a0b6c00b02da 0x2184099816d072a 0x206c26f84dc82ef))) (q (q (w 0x1e5c07d81110032 0x218443180010006 0x2c0bb867310da 0x66430813302da) (w 0x20aa07fc0ff0fa5 0xa5413c41338272 0xa020b6cd9d049a 0x1c00c417781a6)) (q (w 0x1d0422a4241800a 0x9e60038d04849b 0x6217cc00107d1 0x1c00283198776) (w 0xe1e0028c668647 0x7aa1cac00517f1 0x7ae0b881af0402 0x16121ddc14f12b9)))) (q (q (q (w 0x9e20cdc5570336 0x40c03640c7818e 0x201c40887ff06b6 0xcfc2218b5487d3) (w 0xc045d58af70602 0x2dfc5828adf1366 0x31e219fc5730712 0x198a1c4cc751b4a)) (q (w 0x4d2221c57f17aa 0xc7c1bf44dd821e 0x7c1628b7686ff 0x154c2398299000e) (w 0x11ce6d988a2858b 0x3aa27ec2491b39 0x13f227fc55508ae 0xa066918281090a))) (q (q (w 0xa0227ec479129d 0x1a9c0e9428183ce 0xe3411d41d38006 0x197c0bd8097049e) (w 0x1c8a04bcd8b1586 0x1afc47c84d30772 0x247c4a588970736 0x142e0f38cb4849f)) (q (w 0xc9a28bc28d04d9 0x9244ba432788fa 0x148e0618c688a43 0x14961d88049186d) (w 0xcb450780491895 0x14b62b98d288a57 0x4d22a2c173172d 0x178c2e6454b818a))))) (q (q (q (q (w 0x143433485a303b6 0x156a0edc3b1075a 0xea20c5c1970316 0x1c7402943a9879a) (w 0x64424983af028e 0x14e2a0831f175e 0x9f2286c0770775 0x2a722a9cccf0e5e)) (q (w 0x6ec509455985f6 0xaa22bdc975138e 0x315464982491af2 0x5cc3208b790b16) (w 0x37606e8cbf0af6 0x8b460f829b18d9 0x32fc2bd81730012 0x348a124c0dd10de))) (q (q (w 0x92411d82970b16 0x15ec0b980dd10de 0x36744e340dd997e 0x32fc492857b045a) (w 0x31c0b984a3105e 0x20bc65f80dd1002 0x31e337882f133e 0x17ba06ec7bb10c5)) (q (w 0x8b60d4817308ae 0x2184145846f0bdd 0xc000822d18ea 0x31c2a081a90606) (w 0x8b6056882f02e6 0x17941d6892b0531 0x2ddc11685850493 0x1400480450092)))) (q (q (q (w 0x2a440f88a1d1b3a 0x31c2a0894502e6 0x21c2116c2c3105e 0x19b433c847d01ba) (w 0xa54430886f1002 0x6dc6598c65052e 0x2fc4b340dd8506 0x92205fc1c30016)) (q (w 0x66c05f81f10092 0x7c56980dd128a 0xc0c1168975137e 0x21b406385410352) (w 0x7c20cdc82f02e6 0x2b4c0b982971b3a 0x31c2a0822d137e 0x1140cd4249905e))) (q (q (w 0x2b4c06e8249017e 0x8b44ba89bf003e 0x6a4181886d02e6 0x271c41780c70a82) (w 0x167c22c40bf905e 0x50c1d9894081bb 0x218423e83ad0762 0x2b440080011382)) (q (w 0x284c072419b8092 0x64c525422d943a 0x2714254891e8493 0x44df8717032e) (w 0x7c44e380bf0006 0x1162154c82f02e6 0x14cc3a080f10746 0x66c42f8299123e)))))) (q (q (q (q (q (w 0x11f415481930426 0x405680c31002 0x7440d088690006 0x2fc116800503e2) (w 0x31c41789c702e6 0x121438b419b90c2 0x7c44e380bf12ea 0x84a154c82f02e6)) (q (w 0x3622251c1530462 0x21bc251816f0326 0x8b400282a90336 0x271c0e880bf018e) (w 0x31e417817303e2 0x5cc0f880d70909 0x8bc06b89748337 0x31c0cd8153045b))) (q (q (w 0x5cc4e381f103a2 0x2fa063c0bf105e 0x7fc1018153045a 0x3720cdc0c7105e) (w 0x11f448f89070e82 0x2004437819b10c2 0x2b41418249052e 0x54c1178975137e)) (q (w 0xc00081ff0406 0x267c06380bf105e 0x11f40b240c7905e 0x5966b382e881bb) (w 0x1b9c10e83fb0c01 0x1e2c3c287870d5e 0x7340c385d30b72 0x2f2419b80390026)))) (q (q (q (w 0x28343eb89031a16 0x14d407883850fa6 0x66e338886c830f 0x2ba0e6c2d50f89) (w 0x19bc43641d18c2e 0x2a9425880c8843b 0x8b630b82210f8a 0x2612117cb7310d9)) (q (w 0x227a124c4d309aa 0x116c1fe880708fa 0x2dc3c842a988b2 0x182c23443379012) (w 0x12162f8867a87f7 0x160c17e83431761 0xa601482b08687 0xaca251cd7b0aad))) (q (q (w 0x218210dc2cd0436 0x12a6237849317f6 0x1c0c269c0010d41 0x33da2bdc26f09ab) (w 0x15f62aa83af0bca 0x21c443481d110d5 0x15fe195884883a3 0x2dd211cc23910d5)) (q (w 0x8ea2c1c6690a82 0x18bc436423b8be2 0x14ee29d886c8b13 0x18ea2cac5f10c71) (w 0x17c431e45978be2 0x15062f885408b3b 0x21b22cfc60d10d9 0x17c421045a38c1e))))) (q (q (q (q (w 0x14a600085288843 0x192a2d6c0010c91 0x102c43645b98002 0x103e207886c8817) (w 0x107a209c41310d9 0x17c4211441f8be2 0x16ee00085d68847 0x1a1a2e6c0010bb1)) (q (w 0x429345d18002 0x175600086888a4f 0x21b2119c23310d9 0x8d443645d78c5a) (w 0x176600085dc846b 0x28e229fc5f10a7d 0x17c454c45dd8be2 0x178e00089208bbf))) (q (q (w 0x2aaa072c0e510d9 0x17c45a845ed8002 0x17e6582886c8be7 0x15ba2ffcb1b10d9) (w 0x43ea456f8002 0x181600087d28c07 0x1b0a304c001123d 0x2c4c436460d8002)) (q (w 0x1846000873c8c1f 0x2e3a309c5f116f1 0x17c45b746198be2 0x18a600087d88c43) (w 0xc42315c00113d9 0x2f6c43643118be2 0x18be2f88b768c5b 0x2e12318c00111f1)))) (q (q (q (w 0x17c426046378be2 0x18e60008b108983 0x2af231dc0011209 0x42c6463d8002) (w 0x15c600085708b1b 0x326a31fc001191d 0x45e446498002 0x19366c9886c8c97)) (q (w 0x303a2dac0010b69 0x4288464f8002 0x144e00085128a23 0x2a9228dc0010a35) (w 0x17c40c846558002 0x16e2f8805a8323 0xe7a32bc5f11985 0x4483439f8002))) (q (q (w 0x196e0008b388cb3 0xd02332c5f11aad 0x40c243418be2 0x199e2f88b92830b) (w 0x20b2337c5f110ad 0x235c43646718be2 0x19ee2f888f28ce7 0x2a42016c0010059)) (q (w 0x16f443646858be2 0xc562f883148b7b 0xbca043c5f1010d 0x17c449242f38be2) (w 0x39e2f880e68d0f 0xbba082c10510d9 0x17c412542ef8002 0x4148424b8002)))))))) (q (q (q (q (q (q (w 0x3c600080f08523 0xab206fc00101bd 0x40d642ad8002 0xe660008398835b) (w 0x1112145c0010515 0x8c443644458002 0xe462f883908463 0x142344c5f11421)) (q (w 0x17c401540518be2 0x7a60f4886c8057 0x2fa223dc00108f5 0x424046958be2) (w 0x32600080c88903 0x21b2225c0010895 0x417842eb85d6 0x78e2f881e285e3))) (q (q (w 0x6ca34bc001150d 0x425541b38002 0xe3e1c7886c8957 0x21b216cc00105b1) (w 0x407f44918922 0x412740ff8be2 0x9e62f88278849f 0x21b21f4c5f107d1)) (q (w 0x17c404b468b8d16 0x13f600084fc812f 0x13e219fc33f10d9 0x17c416244f98002) (w 0x1a6e5d2886c858b 0x14a0edc5f103b5 0x17c405f40538be2 0x10de0008436817f)))) (q (q (q (w 0x8b20c3c001030d 0x17c419b40018002 0xcde2f88582845b 0x3e40c7813d005d) (w 0x9c40478089000e 0x32c24d83fa811f 0x63e14e897b03aa 0x8ec0478089069d)) (q (w 0x22614e8c090cc6 0x1c16b802118f5 0x3754455408f81aa 0x219c07a886285af) (w 0xd3e313851881eb 0x1f0a1fdc0030cad 0x1643044583825a 0xf1202cc00309be))) (q (q (w 0x2a1e2c115011e 0x23e1e28a23011e 0x2004437871f0f91 0x206c23783ec8be3) (w 0x54c12b82db0cbe 0x85414182c9147a 0x17c426a826f04da 0x218c438886514da)) (q (w 0x24644cb80c5015a 0x24ac33680030f3a 0x7cc0aa8679078a 0x24ac41a808f036e) (w 0x1442324257878a 0x9b407582831a1a 0xb6e0aa84d50926 0x29b416d87c510dd))))) (q (q (q (q (w 0x95c41a886310e2 0x265c06280ad0012 0x19b4001879d1232 0x7cc1e2892b0cf2) (w 0x20d212bc08f036e 0x8542bd83c51256 0x55412b82cb0592 0x265c05681f30006)) (q (w 0x23e1e2808f036e 0x4e41d989ad0655 0x21c4435821313de 0x7d4434808f1092) (w 0xad212bc151029e 0x40c26f82d50b1a 0xefc637885e85b7 0x29b443285270766))) (q (q (w 0x254c16d881b0276 0x18143ab87c30e9e 0x212461e812d0c12 0x81c3f2832b811e) (w 0x23c61e886304ae 0x13fa12bc86910e2 0x8842a083ef0ae6 0x314424819b015a)) (q (w 0xf221e2c08f033e 0xf1443582130642 0x54412b819f10be 0x23c4388c3d029e) (w 0x54a12bc1f510d2 0xf12101c20303fe 0x217c63b886b040a 0x21a40478c3d033e)))) (q (q (q (w 0xcac431432183ea 0x95c10187e50642 0x37a12bc86910e2 0xcfc431886b0b4e) (w 0x9b4110871f0336 0x217c301894d04de 0x68402481551382 0x31412b81ef03e2)) (q (w 0x21244388c3d015a 0x206a12bc869011e 0x43c42f886300b2 0x4d435b80fb0236) (w 0x95e434887104ae 0x18f2190cd1b0015 0x1f94432832b877e 0x206c09c8a6d0276))) (q (q (w 0x1d3c09687c305b6 0x212430289530c12 0x1ad4431433f811e 0x1adc42f8321067e) (w 0x30f443482571406 0x1f0212bc08f10e2 0x38c4324237846e 0x1c44437894b0df2)) (q (w 0x11a43e0841908de 0x87404a881b0442 0x19d44318135021a 0x280c047884910e2) (w 0x3cc03a80328643 0x8c2ad834b0316 0x5d419284f703e2 0x8e50183210016)))))) (q (q (q (w 0x43c40d82d50ca9 0x23c424813501f6 0x206c3e08a628067 0x1d6047884910e2) (w 0x11bc1df84ef10bd 0x218c53680e30a4e 0x4ec3f288650cea 0x1443880750272)) (q (w 0x1c0437d894b12a6 0x88401980ad04de 0x554047884910e2 0x95c10e80230b16) (w 0x217a011c08f187a 0x184440d40338656 0x270416f800a80eb 0x1dc02983f081e7))) (q (q (w 0xb841b983710c42 0x1adc1d7837701e6 0x24002831f1382 0x270406f883680a7) (w 0x20dc38e8c6e82eb 0x5d40be80df03e2 0x20fc00285a5029e 0x2a8426c883a82eb)) (w 0x218406f88370636 0x20fc01f810302ea 0x16944198839102e 0x2eb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309521584070549409865490980919),(1,63),(7,123624987840968476690931730),(10,846849518089030855946956030024),(11,9335174030110903435433),(12,963884131992879242),(13,62871485216827957417484428),(17,9298199462873251831863),(18,76473745654671270729228504),(19,9335174030109829619916),(20,6368825186185023938097789209231366),(21,1053968764427460658),(22,9150620989089882620001),(25,927794855726792721),(31,516155),(37,1121499123834839191),(38,1139543212782157992),(39,138544975421531),(40,9187460449436949430387),(41,626467483683381872981596790899),(43,103367400792108542871592982),(44,4612167953620597448730),(45,9150688560678224183411),(46,4888573282713417055802934101672075),(48,75264635318065312367788238),(54,12765664862997775466522),(55,12765664863547799822362),(57,123709286916303),(58,940939013525543582905609707579),(62,8855446076609772716209),(63,114363102052491),(65,1139547611097399374),(67,837770147146031219),(68,42041886221535592520729387290466631795),(70,1035928528602734689),(71,14429937839),(75,41377109964375070120017804639058575475),(77,8560329705974331482318),(78,132506252378321),(80,65289853396423623583121544),(82,129204361732241),(85,1932092074401251350),(87,4612208498113751007292),(88,9187564045425673248975),(89,4237642543515028428393852329292736487647207468),(95,127005874872366),(99,15503646766),(100,522480784197009458),(110,544983388365463574),(111,3984978655114472964138),(113,1585335794821455960),(114,842273746773524594),(115,569518312498392242719450267763),(116,136904768463029),(117,9187523502580377649304),(119,14563885209),(120,481939041164967978),(121,69823399115038421580660870),(122,109416273159295822887477290),(123,1187864),(127,579425459663488706752232800306),(130,9335174009766783688818),(132,7261672156419722481872720093634607),(139,616564870211051010642616639692),(143,7933036814229268684846),(145,428),(147,1585329197751697425),(148,128648968003659),(149,1585329197751664719),(150,3383358),(151,41875347378572601912400875694977147014),(153,136349173612572),(161,1085491219147350155),(163,9335174021313803460781),(165,222104838832168),(172,100065759387671),(173,13208413748962376736809),(178,76171514199764861837590708),(179,50180425800181033961131493015947657256),(182,3793263735438554786575352534868118),(183,1040455771018895529),(186,180359261136021684901282809280220956660180538167312426),(187,100617260679303),(188,623994626214580098034163835014),(194,9150666050926625734753),(195,20605366681673887102344423472401563686),(196,1612345298024603689),(199,1121514517198987417),(200,74962256293718162583183475),(202,7343088965789655503642497999257626),(204,12618554848791562485782),(205,1794162),(206,128102769434758),(207,14698537135),(209,32340684347767820887670790),(212,1040455772025577647),(213,1080966727188471920),(214,32342566113845914806902846),(217,4464634531777159290905),(222,1085496714893582504),(227,6937153602761000305435512970862614),(228,1414190210337841178),(229,12766200861180406939674),(230,37783396492987538264776733),(231,111230030490288337657135151),(232,76171182126785859567468604),(233,68725987041360),(234,1121514516997619865),(237,71032029764230422686130291),(240,401447),(241,70730204155676695080714266),(244,9187564043226246914162),(245,8892172917275381571719),(246,2072690),(253,9187564043226247192749),(257,98967926202513),(261,75264524615084520771281096),(263,522480785270915134),(264,128658296430691),(267,11585118260682304167978),(269,11585073224685896048666),(270,1925234),(271,93694961032858202682998803),(275,104576326629737570555781146),(276,36272091640008663909163026),(278,56829040619362911808916063675453464631),(279,1058472919313989746),(280,9187564043223428407410),(281,102816619585650),(282,100617327632498),(283,37782326473739374294351901),(284,13208949747138566045766),(285,837768498751094899),(286,1837521980254511180),(287,1121528814205984944),(288,117661637206151),(291,1117015867252736089),(292,1747449987975569480),(293,4543799549295761541004495906357303),(294,1932092624492707862),(295,15052980063343930228761),(296,9187564043226247004313),(300,1843224),(303,1053962721073348746),(306,85768014356507),(307,11437526291494759424041),(308,11437499272096421175318),(309,37783396492986989851140125),(316,6863013050369096867955),(318,3473470),(320,55314887182995331025617034),(323,1842038771873669164),(325,396364600662540310),(328,3800425643785434152982),(329,4427475311459307946008),(332,8523413693231168536710),(338,136351858475160),(339,9335106457972940046507),(340,846825948315481241548315213846),(342,53332220182587),(343,104580053358461655569883162),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,626472924402985975673557475504),(348,1414162721943142426),(349,108208048162776981355307078),(351,65890700334513242658881558),(352,9187564044324550647983),(354,69823362217050522556612723),(359,101167352111242),(363,9150593986731289845789),(364,481918149437284378),(365,940939013525403961419945697309),(367,111612242813067),(369,8634058070595042140222),(371,13577920662914648899632),(373,9187496482082192269426),(374,9335169526511208628397),(375,517946396431958042),(376,65894057930196371574030398),(377,75264524642086874934255731),(378,91277847448039477437923375),(379,235303877877822),(380,432),(386,139101912785034),(388,9297667978736748183600),(392,9187460451637516640371),(393,827042477460455760500823244872),(394,76171514199764863649734771),(395,1121523315976560841),(396,932345737978658951),(397,4243165518152533000218),(398,75264524642103368145567896),(401,13893034119),(403,12618117929805699014681),(404,8634112177563386011744),(407,1053956125547257994),(411,76473118420307077691146355),(414,1058459724167897239),(416,1053968764359983142),(417,9150670556178675261608),(418,5608458770086332391440),(422,76473745650164372164190415),(423,856720399398518237010145697818),(424,9298280541962477576307),(426,27506161805062804009533446),(430,1121523865665241272),(432,8486326530506415587462),(433,32039633637626512138633226),(437,1035945575932190859),(438,932341340536184971),(442,126458401448087),(443,13893214406),(444,130305953980587),(446,14564319433),(447,1040449725651345608),(448,1630361895557537869),(449,1630361895557636173),(451,1053944579668435079),(452,8523413693780991590574),(454,1121499123901980838),(455,8634044614227690414194),(456,111834272426527470155358258),(457,1187868),(458,1035930730847658123),(460,1585333595798208599),(461,1837521980254421017),(462,118209782366271),(463,871585959134110393705593700449),(466,1504246261309063238),(468,1058469621383405766),(475,1121528812326477993),(477,131953543487632),(481,2072666),(488,1121499123834757255),(490,1085495068377948360),(491,116562259992721),(493,1013424829015400495),(495,127008694198473),(496,8634112154473641828406),(497,8486488680436113793171),(498,132502896615563),(499,1117019163707097185),(500,57493532843550845605781963976401461272),(501,4612208498113751253054),(503,1116992773346967574),(506,1121523862846480534),(508,53332488683582),(509,623996741465770981068261556284),(511,6774589757921262547334129345167377),(513,4464621029226359275576),(514,94909975052706117683920943),(515,34457559077345613054541842),(517,118211795902578),(518,76473745650164369345388712),(519,120410819158130),(520,11409866798),(521,117112149532786),(522,132503433502889),(525,508960090113040446),(527,963886882650996851),(528,981901281160478835),(529,981902380672106611),(530,8486470661088258408595),(531,9150666051479267893383),(539,544988887064903742),(543,130306356666570),(545,1121528812863619241),(546,106394770266968805148909648),(547,3099395317538511470598),(549,14020088509751536082989),(551,34759827421229969580310534),(552,12618036865563303231567),(553,12617969311018801217558),(554,1540279456911474710),(555,119310837670039),(556,1540279456911376406),(557,1540278906820018198),(558,119311441748175),(563,9150670557827942711496),(569,8486511163792654278743),(573,76170222544830296958304318),(576,76169927396920719559032894),(578,1135035763589070963),(581,9298140911124588765262),(583,119311441690777),(584,7651205213),(588,59489078611643519304379446552884011050),(591,131955220553809),(593,8560329705972183736494),(595,136903761952921),(596,103372345069028722682322966),(597,15054128499941815550031),(599,75264487681039784630943883),(603,1558296054712647754),(604,1085496168627806416),(605,75264524664630714949877934),(606,1558295504352788506),(608,121510196109427),(610,7896134288640320413774),(612,1286160),(617,3539006),(621,886401642377635721902182293551),(622,10537320587),(624,1837537373954220104),(629,37480131907821365445066780),(632,1117010915222102096),(633,3023201),(634,121510733349021),(635,127008090284167),(636,436897547668668433),(637,119856498696219),(638,29319845736439720394178585),(644,1008927827197239452),(645,623994626214584597785366323367),(646,131955422568625),(647,9335174030110903509197),(648,34760196396652087829258262),(649,871585959134056323021737304151),(650,1585333595798102089),(651,93696215411453014768295958),(652,12765628834750780792858),(653,34760565381070958293868591),(656,8523229028602338467990),(657,1040432681274695833),(658,1053962173465280683),(659,193520556802128),(660,193520556769360),(661,579425459663930110100767072390),(662,76171514199766513923522731),(669,129208120270962),(671,15436898419),(672,15705333875),(674,8523238035801190350995),(677,14429667481),(679,891425031574052344718489354278),(681,3948013103325702045758),(684,9335169526511208890573),(692,100616522227758),(693,116008611299462),(694,8302016720153049448586),(695,931039717331005828323848421448),(696,481918149437308975),(698,1085494518957547718),(702,74961924229796391172841640),(703,76171182126839191989338268),(705,3121214),(706,9150666051479267508390),(708,136905640812658),(709,129204361674891),(714,1135043461982617715),(715,1117027411990839411),(718,1135041810500321395),(719,15235440754),(721,15235178610),(726,1693419988130267224),(728,569508639874179046496250413171),(729,1121528812863414441),(730,7707625169460437423097580949741640),(731,118211593576471),(732,1693419988130267192),(733,1657386792527921232),(734,8338887703498350567538),(738,9298244509318241714383),(740,1080994218401956011),(742,1657386792527921200),(744,1711436585663037500),(746,1711436585662906428),(747,136905641074802),(748,1657386792259289136),(749,846818694760842776950768074774),(750,1117027412326383731),(751,9298280537014675341427),(753,279253966913945622),(758,4464503913093844582425),(759,1121515066753458342),(761,8043753311868605218931),(764,9187564043225643262066),(767,9187564043226247241842),(769,3440702),(770,3407934),(771,70730646931632093517660294),(772,3506238),(773,134704335896755),(774,3948017612972844769342),(775,101167351881842),(776,940939013525403965817992208413),(777,1040433780785995891),(780,1135044009322422387),(784,981902930294153331),(785,65289853522526062416937096),(787,119857237205085),(788,34760417753075723381891134),(789,3383355),(790,132505044328562),(791,6863013045421294633075),(792,53332220182590),(795,9298280537015010918515),(796,3394610777814538248221),(797,4243233078742872473638),(798,53332488618046),(799,436899197003194397),(803,76171182131349388753494155),(804,4243233078743140909098),(805,279249568330498086),(806,968374537346556018),(807,32989308600346),(808,4949432886693967323635782427803794),(810,517946946456313882),(812,544992735422562360),(813,14020088505352482938909),(818,6863017558368448749683),(819,569516195771272647961903939699),(823,7785363769252576936051),(824,8043748803866770071667),(825,8302003222002040750194),(829,569518312461471699435135221875),(834,8523413677836462268531),(835,6863013051470286495859),(836,9298280537012527595635),(837,9187564043226247209074),(842,981904029939548275),(843,481917599077490714),(845,100616455217266),(855,213856219643910),(856,4612231017210124419128),(857,213308745809960),(860,222652312666118),(861,224851335921670),(862,224853617901608),(866,837765749569536138),(867,3547451),(868,4612122917624525439038),(869,216057524879400),(872,3186971),(873,111829881506892948957519927),(875,220455571390504),(876,3187015),(878,9150404784419448447030),(879,102816082608267),(881,37783101309053563100954672),(882,3350823),(884,995415378779332754),(886,9187577558973267247304),(887,127007620407462),(888,3547439),(889,14429667463),(891,131951059410991),(892,1121520016703504534),(894,1135037413930541228),(897,3547447),(898,127008760193063),(903,7505387856700126030729720984199195),(906,3285347),(908,1824026575072108616),(909,13356005721448725102666),(910,130307833077937),(911,136351656902713),(912,111227595520068409375907920),(913,224306009833544),(919,3481935),(920,3514703),(922,118761685926041),(924,1121528813870252208),(928,3514711),(932,3416411),(935,3514715),(938,563003285842886718),(940,819741449146253359),(943,138546586230899),(945,114363101438023),(949,3449191),(950,132502963167313),(956,136904298930380),(966,100949254004974105169363023),(969,6899911046515666509959),(970,3481969),(971,12282183815),(974,1532018),(978,8523206506205483950226),(984,623996742093032377856596467912),(987,8892375597952793968813),(988,833266548525547670),(994,4612231017210392854588),(998,968375087236817043),(999,4612194984016132833342),(1017,9187491979034602627275),(1020,83571004678233),(1030,114363102224523),(1041,1135030266030686301),(1042,8486484144393913065499),(1062,8265105217604838694970),(1096,14698070155),(1097,9298167937122211668057),(1110,12987156414964926521435),(1115,1139534415280079048),(1122,4462655056206179551408873255616652),(1126,14832836817),(1128,13893189833),(1129,118761685925959),(1132,9150621011627119288416),(1133,103370832354893808502767703),(1137,1099002567986659442),(1139,911193692718559914615343013959),(1146,8523382168583599734931),(1147,118211661455507),(1149,114852565094406981922807837),(1150,3383611),(1151,1040450275608486038),(1152,3099395317540793450536),(1153,3481959),(1156,111829881547431942942285874),(1162,12765709902292852490266),(1164,11745444009),(1165,129205167055014),(1172,119311240388806),(1173,14429905050),(1174,1008923428546789520),(1176,842273747645841542),(1177,74962256293718160435437736),(1178,8486470661086043488339),(1179,118211393167510),(1181,1080981022584717456),(1182,132502896615594),(1186,1044962122311065775),(1187,8338468814851498491950),(1189,3514721),(1190,3449143),(1197,139103322218696),(1200,1925244),(1201,14698111110),(1205,3449175),(1206,3383639),(1209,96768768712843),(1211,2892119),(1215,36573880323514957748928556),(1216,1121496924475826326),(1218,213310893555784),(1223,842269349062525062),(1225,12550627462),(1227,12550586507),(1228,12215238719),(1238,127008023118031),(1247,1040432681274720431),(1248,127008023109834),(1251,127005875364010),(1255,12550070355),(1256,15771295827),(1257,13208413754460270542886),(1259,76171514199765411257778348),(1260,102816149790859),(1262,1121528813870252205),(1263,9187564045425672847533),(1265,8523238036351483216022),(1268,120408805294214),(1269,1080987070167130256),(1271,4612194984014522073136),(1272,3449203),(1275,132502963200105),(1278,13577312604388663763017),(1279,41376927422658410936198717563786805270),(1280,1558330689328922698),(1281,14429642890),(1284,1085494518957400233),(1285,1918659564040838266886),(1287,1035945575932575878),(1289,12282159242),(1291,114363102060679),(1292,13651153631026661179442),(1293,1139544860908814445),(1294,1053944579131490442),(1295,132505379938511),(1297,14429667475),(1298,76473708761179823164465352),(1299,12282183827),(1300,13208332681418425950255),(1303,129206509420683),(1304,129207314800838),(1305,111225640025575111036100625),(1306,963870386017198219),(1307,136349642858551),(1309,3481963),(1310,12685009069),(1311,6863017558368784269427),(1312,123709622509772),(1316,3416427),(1318,8892339564757392785560),(1319,123709756661965),(1325,9187564044322335940742),(1326,1085491220020134095),(1327,14020088508102268911676),(1329,1925210),(1332,828762948898177171),(1333,75264524642109965081100456),(1334,8389369947),(1335,1035925232752582790),(1337,85770296074299),(1339,14698070150),(1340,120410953146502),(1344,1058472370632253579),(1345,9335174025159879524520),(1349,8302003220902328230038),(1350,13577366650333239574576),(1357,102261762416683),(1360,132506252337354),(1366,132506252337350),(1368,1121530462130856089),(1371,8486475169637500305608),(1372,1585329197751697487),(1373,9335092956520846590159),(1375,75264635363109005894017224),(1376,1121520017039089872),(1379,8486484121854260568154),(1381,13208413754460270772294),(1383,116010826260627),(1386,1121523315976364201),(1389,1040455772629491847),(1391,1121530463808970968),(1392,129206576603275),(1393,8855419053355559501905),(1394,8265123242997524987979),(1396,1080992019110232231),(1398,101717107859610),(1399,132506923425997),(1403,9298244509318241714380),(1404,1040450275608510671),(1405,1121528814205984976),(1412,119861331779735),(1414,127558852591655),(1415,981886983818403975),(1418,76171514199766513923891408),(1419,100615380738099),(1428,8486466158589753491590),(1429,8486466158589753491595),(1432,75264524642109967430238414),(1433,9150670557824788332719),(1434,12618009843415447429145),(1435,4381495706021261461097490666356870),(1437,111225787599529900205940815),(1438,75264524642109967228846280),(1440,10537320595),(1446,139103053611165),(1449,623997044324487282064853745838),(1451,1121523315976626377),(1453,132506990485703),(1454,213856823689222),(1455,1504253408134668358),(1456,103915661418669),(1457,118761685434439),(1458,544988887400448062),(1460,1040450275608019079),(1461,544988887132012606),(1464,11437499272096421175334),(1469,136905572950073),(1470,9187564032779745624237),(1471,136903762043084),(1473,8560329705974532849870),(1478,1139547610493149365),(1488,1121520016703463627),(1494,15637799081),(1495,1044962122311327951),(1497,1121515068766748853),(1498,9335174029561080512725),(1501,1139547611365736648),(1502,15089954596491553226758),(1503,1121523865061097589),(1505,118210050842758),(1506,127006881923177),(1509,9187564043225576104141),(1510,130306088231117),(1511,76171514199766512648708300),(1515,9298244509318241714379),(1516,1135039612953682121),(1518,233104854622267),(1520,1008919575893114927),(1521,6936839127603273488371326264623110),(1522,13355924648406880313355),(1523,126458200178759),(1527,9150666051479267909830),(1528,70428415458710187276583046),(1529,727942899128487870845396770822),(1530,1121530463137489065),(1533,12618090910408166268950),(1534,12618090910408166268998),(1538,9187564039927309738191),(1540,1139547609419407541),(1545,1121528813870399686),(1547,9187582063123053093072),(1553,132502896590993),(1554,8634058125027982229642),(1556,138548934877277),(1557,981904030141407378),(1558,1035927981598785670),(1561,132502896558225),(1562,1085496716772638891),(1563,1053962173465280650),(1565,13355929156954645700650),(1566,12483739711),(1568,94905289007702009469853725),(1571,10336018567),(1572,8855473083357954695207),(1574,9335169526511208620205),(1576,130304208887976),(1583,1053944579131490459),(1585,8486470663288824971398),(1586,7932924208295196278922),(1588,1040432681274695830),(1589,14430101639),(1593,8523413684433464967302),(1595,37783101309046415067316241),(1596,69823804979453883109982342),(1598,111829918476942290041921591),(1600,8855446083207043825808),(1603,109412398870107956040917039),(1604,4612194984015730008106),(1606,118207567044679),(1608,12282183818),(1609,101167352037514),(1610,1121528813870399654),(1611,8892366589103936454790),(1616,1035947225669755014),(1617,123617277286611945135743031),(1619,1121528814205796553),(1622,13577731441903123890273),(1623,56826413423925238221193367),(1626,9298244509318241452204),(1628,12550611091),(1630,102816082608283),(1632,12416573609),(1634,1914089222441812010),(1635,1135030266030596189),(1636,1008891537675518010),(1637,100617126535303),(1638,8265123232005697019962),(1644,127005338452103),(1646,127005405601927),(1647,12987070839973862924305),(1648,1085491220020134100),(1650,11812552750),(1653,13355929156955920621615),(1654,1121523315976298665),(1655,123708951314577),(1656,9335151509361906786461),(1660,8560298174177856389209),(1663,1008925627905581208),(1665,1121528814205788361),(1669,13208386729564038815782),(1672,8043712772873949372554),(1673,130305752514731),(1675,824257699667894444),(1678,1121530463808970936),(1683,1843228),(1688,15975398314228970872870),(1690,70730646931628243549544618),(1691,1013430876934668495),(1692,12765583798204147130397),(1693,921139219441970303187357696050),(1695,14314948153214964662301),(1697,1121528813869506649),(1698,9335174032310597722319),(1703,16980459747),(1708,1135026959375073342),(1709,76170370235846239772459062),(1710,9298276025712023183453),(1713,11812519982),(1715,1121528813870096557),(1722,13825605679),(1723,100617059377297),(1727,8117553800061904306330),(1733,1121528813870317752),(1734,76169041687463665823367222),(1740,1824007880823758854),(1742,98967926169768),(1743,108203104088588605979025455),(1744,11437733490063571353655),(1748,9150422813660022513722),(1754,616568194535689516738900566168),(1756,66497856833785376934101131),(1757,62871485216827957081940108),(1762,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523274 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33120c5c1730589 0x21ec12bc27d0a6a 0x1642162c00310f2 0x9f451d80df158e) (w 0xb864958c3c85ab 0xc86047839d1331 0xc9644a8477113d 0x6842d2800305a9)) (q (w 0x164429a886685ab 0x107c170827d1476 0x2402284cf05fe 0x19ac0e186fd0b96) (w 0x6842d282d50cf2 0xb141bc81d70b36 0xb162d281a10b36 0x21a2073c0e7156d))) (q (q (w 0x107a162c59b058a 0x1bf42e584cf05fe 0x240eb859b0cd6 0x17bc49942d5808a) (w 0x18bc2308c510bc2 0x25140d4868503e2 0x6fc004854102e6 0x21a20d4c59b03ae)) (q (w 0x31940c542e18b36 0x79c296418b82e6 0x142c2ab41e7992a 0x88450c886e8657) (w 0x212430189f1106a 0xfcc0f38871187a 0x171c16a84cf0352 0x15041bc84850dfa)))) (q (q (q (w 0x75c0df8045058a 0x37c42f41a98b36 0x212401f886301bf 0x19ac17081a10b4a) (w 0x28c098403f8352 0x6a622b81348147 0xb561cf813b15c9 0x6e098809f0036)) (q (w 0x52219fc4950a61 0x6a60d487351b76 0x6a419f82a50ca1 0x19b400d85950842) (w 0x164c304894b0cf2 0xc84628827d1476 0x155c14c85770bc2 0x16945a9817918e6))) (q (q (w 0xb8416285410342 0x1040228009000a 0x1bf40db82c3057a 0x171c2e5839705fe) (w 0x75c2cd803f0cda 0xa5406189e28037 0x150400d8a0918a2 0xfc33685c7058a)) (q (w 0xa620d4c1d70b36 0x96c5e1854115da 0xfd2190c66d0b2a 0x2cf414b809708ae) (w 0x25e50485731826 0x1140d480a70641 0x2417f82c3057a 0x6c5048c51012e))))) (q (q (q (q (w 0x19b42e385cb05f6 0x1401f81b703ae 0x29e2cd8541058a 0x28ec03c82d50b25) (w 0x252c325827d03ea 0x20bc00181550246 0xc413d866d0cf2 0x29c098809f04a6)) (q (w 0x6c5048c51012e 0x172c2e382fb072e 0xaf416181b70dfa 0x114020803f0cda) (w 0x75c0d085a5000a 0xb84162859b0a82 0x96c04281348037 0xb1c15e82c3054a))) (q (q (w 0x79c17f85951972 0x337400582c30316 0xcac2bb8c510bc2 0x171c16285410382) (w 0x6c0e1866d0b96 0x218a00dc1d70b36 0x21a200dc01b0336 0x6842d2800301be)) (q (w 0xbaa00dc01b0b36 0x2f3201fc2310a7a 0x75c2cd85cb079e 0x25dc5fe40858036) (w 0x219426c84770732 0x92a04bc86f1036 0x2ff40ba87431a62 0x347423784a70506)))) (q (q (q (w 0x28c43180970106 0x27040b987a510c2 0x19ac0f683a10342 0x170434686910d26) (w 0x50c02080450012 0xec418183b3087e 0x1c740f881551a26 0x6fc0e1801b101a)) (q (w 0x166c0eb80850cda 0xc0c0f881550682 0x344c40683b10e3a 0x19b40f681c3037e) (w 0x6c0eb859b010a 0x171c1cb82a6808b 0x75c00d80450b92 0x34e441540458b36))) (q (q (w 0x158468540859156 0x27e09e87ea812f 0x1032051c0c31301 0x367c41940a7829e) (w 0xaa06fc85510a6 0x20d20a1c8350442 0x33341fc41759b3e 0x5d4434418b90a2)) (q (w 0x88434b417590ce 0x6fe081831a8353 0x1c7a0e0c12d0ead 0x25ac30141d7827e) (w 0x1a62118cbfb03cf 0x1d5c294424b982e 0x96e0ec82e884a7 0x9ee4288ccd0c79)))))) (q (q (q (q (q (w 0x1a62152c2210191 0xb941a583470972 0x5442ee85c319e2 0x2741258ce0854f) (w 0x170c28086990c66 0xbd445142bd85ca 0x18c43788851114a 0x804417833709a6)) (q (w 0x92c3db83b303ea 0x53412e846f0ca6 0x19b434c86330006 0x39a125c5c303da) (w 0x6b442942c38c42 0x3fc1108855109e 0xecc1d082c310c2 0x8fc1008a6a81ff))) (q (q (w 0x31f406f42c3829a 0x157c430882f0212 0x1dac4f880e70402 0x180c65385eb0bce) (w 0x20c1d082c301fe 0x185431985410496 0x97433686990cd2 0xb942e181ed0006)) (q (w 0x2d3206fc2bd0cd6 0x39e06f85c3194e 0x1e3418185f310c1 0x225445288a30aa6) (w 0x19a413e863d0e5e 0x20c28184d103da 0x3fc3478ade81ff 0xc33580e70766)))) (q (q (q (w 0x8b2073c0df057a 0x218430183f912d6 0x39c2378b7f094e 0xaf406f84d10a0a) (w 0x37e33581ed0006 0x39e06f8669054d 0x15045a68b5b0ae9 0x28da07fc5c30cd2)) (q (w 0x88400185e30e6a 0x4262348849015a 0x19b41fe82a51091 0x3fc34c86150006) (w 0x19ac43185c305ca 0x8b40848860845b 0x165c21a80e70cda 0x3fc34c80df02a2))) (q (q (w 0x322073c5c305ca 0xbd443340ff87fa 0x134c37888691092 0x3134176882f03ea) (w 0x19b4334800301ce 0x11a206fc1ed01be 0x39e5b4819d0c46 0x1084045819d01f1)) (q (w 0x31439a84f701ce 0x11bc318886481cf 0x17ac2f483b301ce 0xc33585c305da) (w 0x5440a6825d0546 0xbc443240e783da 0x11bc4668467135a 0x1bcc59b40f98a12))))) (q (q (q (q (w 0x10cc210808b0982 0x1a6428480f90e6a 0x31402d80e703b2 0x19ac2e1813f027a) (w 0xa8c0f6800301be 0x16e0a6825d02a2 0x22e42d884d0315 0x227a073c62707f1)) (q (w 0x11dc2248085810a 0x2194045826901ce 0x134c30287030e92 0x4fc045c8610006) (w 0x7b433680df0cd6 0x3f441040e780b6 0x1acc0a586af1b32 0x4d4056826f0302))) (q (q (w 0x1c0c3f2803700c6 0x3ec2698243027a 0x88400186970ae2 0x10dc16b882a806f) (w 0x17ac1d980638c7a 0x218401b882f0402 0x4fc432886900b6 0x170c0e280e71092)) (q (w 0x19b400180df0cd6 0x6a201bc66903da 0x218c40d88490206 0x1fea02dc201105e) (w 0x1c1413640e787d2 0x217c07380b70552 0x16c17685eb07b2 0x22c381896b0e92)))) (q (q (q (w 0x218426986030c0a 0xc06f866b0b86 0x19a40f685410cda 0x22e12e80370e3e) (w 0x134c38182691091 0x154c43140e78006 0x3e60aa855d0606 0x9ec2a9852f16c5)) (q (w 0x2b407c8b71109e 0x97438f854101ce 0xecc00184d30e06 0x217c1ec8a4c81cf) (w 0x16c17685eb01ce 0x19b406f866b0b86 0x22c01b866903da 0x21a201bc66910d2))) (q (q (w 0x28ec07a405b8cd2 0x22e00183a104fa 0x20c32988cd0d31 0x7bc5b081a10116) (w 0x150401b82c30cd6 0x16c12e866903da 0x22e2e185e90bd6 0x180c412876b1b3d)) (q (w 0x157c045882f0352 0xc06f866b0bd2 0x7b42a080370586 0x16c12e85c30cd2) (w 0x20940af864a8117 0x80441781a9034e 0x37c335808b03ea 0x150401b82c30006))))))) (q (q (q (q (q (q (w 0x9742e1866903da 0xde336884900b6 0x149a02dc26510c5 0x10bc107408b9296) (w 0xff400a40df87ee 0x39e5d68152802b 0x228444f828d0d61 0x32207cc0b70462)) (q (w 0x8c430b86b104c2 0x201c40a881307fa 0x363441d41098ffa 0x1ffc26c81be8303) (w 0x62e3fd8809100e 0x1e8a0cec1b90a81 0x131443b408b8116 0x6fe1a287ec8373))) (q (q (w 0x362c56f825502a5 0x2cd20e2c2050402 0x357445541ef87fa 0xc0c0f382a8845b) (w 0x208c15f41e7986e 0x1dc1d68353033e 0x90e10981410272 0x2b4121857310dd)) (q (w 0x65c1818115026a 0x7c42ab855d0016 0x65e2a08adb0dbe 0x5ac075846f0515) (w 0x2ae055860882d7 0x32e409a80ad02d5 0x15441818003022a 0x3bc076866282d7)))) (q (q (q (w 0x2c4cb8119146a 0x2b6c2a8886f02d6 0x1432077c1970a82 0xcbc1d789d90bca) (w 0x1504077855501ce 0x15144c740e78cee 0x9044e386df1426 0x19e40f340ef82e6)) (q (w 0x2b43208cb90006 0x45409a80090cee 0x5ae077886101ce 0x65e66c819d15b5) (w 0xda41d3855115ed 0x1504109805d0afa 0x28d433b813d026e 0x27644cb81191232))) (q (q (w 0x65c005898f0dbe 0x2184073864102d6 0x137c3e2405d81de 0x39e43888631036) (w 0x1832077c1d110dd 0x21a44e7886314da 0x19e4430885f10e2 0x2cc41a8416b8006)) (q (w 0x1740b54197967a 0x176417866d0cee 0x1ba0b5ca7310e1 0x1a04064406f89be) (w 0x8841fe86550636 0x7462c18a5e833b 0x9e20f3c5a704ad 0x364338424181b2))))) (q (q (q (q (w 0x1e7433c842281b3 0x92e21889288487 0x1504377840f0601 0x15745188a1706ee) (w 0x2ae00180aa84ab 0x21ba130c8931191 0x2122132c865086e 0x14940f9416b82d6)) (q (w 0x30b4029848484f3 0xec451780490a82 0x23c23184090016 0x14e039809101aa) (w 0x28d433a801d04bd 0x14c211813f01b6 0x1e3c17340538122 0x7cc68883b084bf))) (q (q (w 0x36c51a801d003e 0x14c205840f027e 0x3092029c0730122 0xf3409f8a35043a) (w 0x7c039840f0816 0x102c048813f01b6 0x4b412f427b80e6 0xc06d8c790dda)) (q (w 0x2a12fc5410122 0x35423183b106e6 0x9ec04886750846 0x95437682e68517) (w 0x244211801f003a 0xc06a812d0f1e 0xecc09f828b04be 0xf6c21a83d907a6)))) (q (q (q (w 0x14c41780730862 0x4fc06d405384f6 0x118c1d742558122 0x14e0298a1704aa) (w 0x24429884bf0dd1 0x66a12ac05301ae 0x9546158431083e 0x95602980d70122)) (q (w 0x37640080dd10dd 0x108a12fc0d710c1 0x1b8a13dc21d0cea 0x7b40b5887114da) (w 0x21a409d842310c6 0xf0c184428b90d6 0x21ac121828b095a 0xc41783db10d2))) (q (q (w 0xb7a151c3d90766 0x31c1458a0f03ea 0x2c12181df033e 0xecc1ec827b0546) (w 0x14c06980d704aa 0x25b412940538122 0x14a44bb84528487 0x7b402784fc84a7)) (q (w 0xd4c1b8842310c6 0xc0c129404f87e6 0x13c1d683b10766 0x2b4509880108f2) (w 0x35c061809107e6 0x2b4055404f84be 0x219212ac3f304a7 0x2192027c053009e)))))) (q (q (q (q (q (w 0xecc121425f80a6 0x91c50b84550487 0xfcc056886101b6 0x9ee02780530122) (w 0x21c2145c4c706f5 0x13c400180830d92 0xebc1b883b310c6 0xfcc22f84631406)) (q (w 0xa8e1d0825f06a6 0x11e459a8243142d 0x20d4151886101b6 0x13c04883f31002) (w 0x3542b5424384be 0x24402881ec8547 0xa0c38f86c910e2 0xfcc056826d10c6))) (q (q (w 0x1440af886680a3 0x146301894d106a 0x144152cc2d105d 0x14606a804f0006) (w 0x31e41a4807d01e5 0x15042cf407d975e 0x24402889ad00fa 0x14606a804f00a6)) (q (w 0x1f654684f319bd 0xdcc1b4804900a1 0x97c1a982a306e2 0x28d414540518486) (w 0x1072079c04f00a2 0x9ea145c2ff06ca 0x8bc17e84350dda 0xdbc1258423083a)))) (q (q (q (w 0x7400f828b01e6 0x97c121805101b6 0x216a00ec04f0122 0x414031404f810a) (w 0x227a028c8230a3e 0x11dc02884b70cbe 0x48c3a0874f08aa 0x21841a988650006)) (q (w 0xfcc056813701da 0x10d42118b0900a6 0x74062828b083a 0xdc400540518122) (w 0x7404880c100a2 0x21841818254803b 0x7600e83b108c6 0x238a028c3cb00f9))) (q (q (w 0x20ea029c21d0a7a 0xc08480f91ab6 0x1abc1668d3e80fb 0x88408080fd0ae2) (w 0x2160ab815d0352 0xe32048c0b70a2d 0x3ce0a882970f26 0x3e657c801d11fd)) (q (w 0x119a082cbcb16fe 0x124c07c410996b6 0xc7c1bb8b7e845f 0xea4520424381f2) (w 0x95655d85308497 0x54a12fc21d071d 0x2dea079c0f307a2 0x3242f182310c2a))))) (q (q (q (q (w 0xc10880f084f7 0x7b4438428b8b0e 0x78e0f188608547 0x2d02153c48707f1) (w 0x1a435742bd819a 0x4dc289406b80d6 0x12f45ae8744857f 0x702162c3550912)) (q (w 0x11cc44441c18006 0x12041df81be858f 0x4b20dfc00308f6 0x11e4294412d8006) (w 0x18c216bc3bf05ab 0x29a451f42df8006 0xb9600186c885c3 0x178a173c1df06c1))) (q (q (w 0x98c22d42e98006 0xfe2131c0030c76 0xc18d42ed8006 0xc260b9869a85fb) (w 0x9b20f2c00303c9 0xc137426d8006 0xc6e00186b084df 0x17b2190c0030ea9)) (q (w 0xc301432b8006 0xcde0018604865f 0x183213ec00304f9 0xc314433f8006) (w 0xd1e00189fe868b 0x18ea1a4c0030f9d 0xc107434b8006 0xd86001863c841f)))) (q (q (q (w 0x2daa1b2c00318ed 0xc5b2436f8006 0xdde00189ee86e7 0x192a1bcc0030c91) (w 0xc20143978006 0x59e0018166873b 0x19621d3c00307d5 0xc20d43a98006)) (q (w 0xf260018d58878b 0x2ba148c0030521 0xc07840af8006 0xbde00182f681e3) (w 0x11ea0d6c0030359 0xc06443cd8006 0xbc600182f08193 0x6ca171c00305c5))) (q (q (w 0xc10f41b38006 0x93e001824e843f 0x21e8c00309f1 0xc0c340018006) (w 0xf4e0018552830f 0x39a1edc003086d 0xc03140e78006 0x996001826480c7)) (q (w 0x79a019c0030065 0xc0e641e78006 0x8c60018230839b 0x62a0e8c00303a1) (w 0xc12b418b8006 0x3be00180ee84af 0x37a0cec0030339 0xc04840df8006)))))))) (q (q (q (q (q (q (q (w 0x9ee001827a8123 0xa9a0f1c00303c5 0xc0c042a78006 0xe00180fe8303) (w 0x312417c870304d9 0xd3207fc841105e 0x5e40bf434d87b2 0x8e12e802282f3)) (q (w 0x283a0bfc6870425 0x22421f4c371000a 0x5340be43eb803a 0x212432a883482fb) (w 0xfc64668d7e87db 0x13b41f5c3eb099d 0x1cc1d643f586e2 0x133a039c37107ea))) (q (q (w 0xdc4448801d1902 0x362c13243f580e6 0x314076886107d2 0xecc03988910292) (w 0x13d41d68a1f07e2 0xfac1b883f511a2 0xecc1b0407386e2 0xeb41f4c86501db)) (q (w 0x50400e84cf09a2 0x46c03983711122 0x46e1e288c280e7 0xe761ce8c8d13a5) (w 0x8f21f5ca1d105d 0x2e4226800f16be 0x48c2fb824c801f 0xa3405b81b305d2)))) (q (q (q (w 0x1e3c2a385cc8367 0x54a126c12d072e 0xa360f8827f0326 0x5c400286c50f72) (w 0x34c0b8891b04fe 0xba61af8be482e3 0xace158803b0565 0xd521afca9b10d1)) (q (w 0x5f450e435588e2 0x151c2fe417d8386 0x15cc17989d687e3 0xfd62908c6885e7) (w 0xae21fcc46f05d9 0x5541a04195832a 0xc6c2db82688573 0x10260aa826e8807))) (q (q (w 0x1036235869508d9 0x7c40f981931b39 0x7c60b586548327 0x20ba0f9c46f01f1) (w 0x734438440f9846 0x1066424881b10de 0x14a20dcc33105d 0x107e205841d8bae)) (q (w 0x10862b08cad10c9 0x1aca103c207105d 0x1174236406b80d6 0x1db41d4442388d6) (w 0x4c1a5443185be 0xf407840118022 0x80441740138076 0xf60d7882e8077))))) (q (q (q (q (w 0x20f20d7c1eb105d 0x7ae41b8839068a 0x80668e8db51b15 0xccc00a86d90491) (w 0xbb416f874117fa 0x8c40e340158246 0xcbc05b896b038f 0x24f441741eb83d6)) (q (w 0xcce1db882e8493 0x5cc63483f50325 0xede34289328327 0x148a1e3c3c705bd) (w 0xe6444043f5853a 0x7cc43044339572 0x10d61d989ac83e7 0x11dc21bc0f910c1))) (q (q (w 0xc7c125444988de 0x64c417424b81f2 0xed427285268327 0xed61db882e863f) (w 0xede1cc84331181 0x10ce4e380491439 0x2d7a226c23d0955 0x12aa1c5c38b11ce)) (q (w 0xc7c28a872308fe 0x5cc170800a88a7 0x1156599882e85c3 0x19ea22bc2410119) (w 0x256631802d012a 0x3ec44f82271101 0xe72113c02d011a 0x19bc56781550506)))) (q (q (q (w 0xe761208c630cf6 0x16d213cc279105d 0x74c190847f0906 0x116e09687c309ae) (w 0x11760d285af0b21 0x191443084570285 0x1d5c42482ed0732 0x89435d4457825a)) (q (w 0xe1e1c3882e88bf 0x20ba230c46f0641 0x1ec455044639996 0x2172233c3d917b2) (w 0x1f32236c84f03a6 0x35dc0a94473852e 0x1142f540a5814a 0x120624b835088f7))) (q (q (w 0x2b8a244c29b0cc9 0xdfa24ac52901c6 0xea21bfc0f9091a 0x2a24bc155178a) (w 0xdfa255c07311ea 0x137c11b44ad8622 0xf1e24183c6846f 0x68e11182190345)) (q (w 0x252c176839903e5 0x61c51441f38246 0x164c30a8a1a830f 0x134425884b30192) (w 0xbd210cc3371492 0x185c22d407180e2 0x116e23b83c48447 0x8b423b84950235)))))) (q (q (q (q (q (w 0x100a08dc3b70916 0x218429b8765050e 0xc2fe82d307e6 0x150c30b80011432) (w 0x27c417c87030442 0x61c6754001865e 0xb4407e806a8007 0x8842b881a9059a)) (q (w 0x2204245839880d7 0x169c273865a830f 0xa1e1f98060845b 0x7be40a81ef1141) (w 0x367c12b81f513ed 0xf42166c1a705ea 0xede3f1884b1b52 0x185c5b883f10b71))) (q (q (w 0x11f40d943d18442 0xfc61ff87f68367 0x216c4648611113d 0x100e1f984ce87ff) (w 0x20ba241cbef08c9 0x6ec417416982d2 0x816102882e8377 0x20ba106c1df0419)) (q (w 0x5cc41741b7836e 0x7fe0ff882e82e7 0x20ba245c1df0e41 0x77c0bd41b18362) (w 0x125651e882e82f7 0x20ba258c58b105d 0x77c2d844af895e 0x12e60ef8c728967)))) (q (q (q (w 0x20ba25ec1df18f1 0x32f441744bf989a 0x1316362882e8983 0x20ba267c91b105d) (w 0xb3c41744d39982 0x13560ef8a5a859f 0x20ba272c9c7105d 0x77c53544e797e2)) (q (w 0x13be0ef866689db 0x20ba278c647105d 0x77c5374415882a 0x13d60ef8b5289e7) (w 0x20ba27bcced105d 0x77c21241bd837a 0xf961f2882e884b 0x20ba0d5c1ab105d))) (q (q (w 0xdb441742c18582 0x13e636f882e86db 0x20ba27ecd17105d 0xcf441744ff937e) (w 0x67e0cf882e867b 0x12ea0bcc1df02f1 0x77c1c444bb83be 0x140669a882e8713)) (q (w 0x20ba140c281105d 0x77c2514395872a 0x140e4c7882e8947 0x20ba0e2c1c5105d) (w 0x25cc41742038406 0x8e011882e8a0b 0x20ba284ccd9105d 0x317c417408f811e))))) (q (q (q (q (w 0xc26184882e8a17 0x3fa0bfc17f105d 0xfd441740ff83be 0xa36146882e83bf) (w 0x20ba0bec17d105d 0x294417417182e2 0xfd6244882e814b 0x20ba1cec39d105d)) (q (w 0x10cc417445788ae 0xb86170882e8867 0x9ea120c241105d 0x2eec32f427b87fa) (w 0xb4c52f44898af2 0x1b4c29d40b38166 0x11e421b42d38a66 0xc0c24b443788de))) (q (q (w 0x3de07b87e4892f 0x218c1e48cdf090e 0x74a286c871033e 0x147e43185178766) (w 0x15341818a31075e 0x4b43ab850d02be 0x21c45ee85611206 0x2124433886510d6)) (q (w 0x328c1e845218cd2 0x27c427085bb043a 0xdcc3ca87b30e06 0x4b417c832f078e) (w 0x127c438856117ba 0x2124433886510d6 0xdce43785210cd2 0x8721e3c19b0791)))) (q (q (q (w 0x1c0c09687b307a2 0x21c419789f105f2 0x88c53143d19092 0xdcc2e7821d0b0e) (w 0x21bc334887110ca 0x219c0eb83d086e7 0x21bc334825d06e6 0x2dfc5da830083af)) (q (w 0x157c5df43738622 0xc0c1f9854d0192 0x9bc056846b08d2 0xcbc3b582f90e06) (w 0xf46264881a8193 0x21c4431861119be 0x19a433a886510d6 0x1b1c09687c30eae))) (q (q (w 0x2124091874f05f2 0x218c09d807488d7 0x21c442480758cea 0x212403a846a89c3) (w 0x21c443582f70e9e 0x1b1c09687c30cd2 0x158c48042f785f2 0x127c0e9886288d7)) (q (w 0xbdc10e452190e2 0x3ac16081bc85ef 0x206c1d981370666 0xf2430881d308de) (w 0x67c431866910e2 0x4dc400452384ba 0x384296c81b0a53 0x218c5b8826f0c22))))))) (q (q (q (q (q (q (w 0x19d40af88710792 0x219411085230cd2 0x1f0c17b884910ce 0xbe43638703025a) (w 0x8740eb81230e9e 0x56423c851081c3 0x144640d81371002 0x5ac424805b0ca9)) (q (w 0x148e33486750276 0x1f92070c21d01c2 0x4dc09e8c290066 0x81c61a840e8a5f) (w 0x11b41d983bf0fc6 0x19d433488511096 0xf4217bc0e105ee 0x21c426b86110066))) (q (q (w 0x4b43e1886510c6 0x48c3a782f90d8e 0x38433a866905ee 0x1aec22642f7843a) (w 0x87e18f821f0176 0x32423786750791 0x2dc4141821f10c2 0x8840af806904de)) (q (w 0x219c432885f10e2 0x1c0c09687571092 0x19a40eb80e105f2 0x21c2034c21d05ee) (w 0x1b1c3a7866900ea 0x4b417c81230f86 0x87403480759092 0x218c23b801480d3)))) (q (q (q (w 0x14b2064c86f10ca 0x218c1e2863f090e 0x2194435849f10be 0x116c42f40e190de) (w 0x75e437886510d6 0x87e430832b04b1 0x6ec25881db19c9 0x45314047808e)) (q (w 0x1a42c3866910e2 0x610e886f1092 0x76e09a813d1469 0x96625384890cc5) (w 0x1a442482d310c5 0xbde290886485a7 0x8dc4328a6d0a21 0x2184438886307fa))) (q (q (w 0x9744248221095a 0x1a433a86690002 0x113633482f6846f 0xff402d8b350a51) (w 0x21944388863033a 0x19d411b844c833b 0x8c0ce886088b7 0x54c14f80ea833b)) (q (w 0xecc23784431b16 0x219443181d30642 0x1a412e89610ae6 0xa7e22d86750002) (w 0x218c16984d70115 0x1132045c86510e2 0x22c43042d38cea 0x167468e82a10936))))) (q (q (q (q (w 0x82449686750bbe 0x16fc4ef83b30586 0x8dc22d857313ba 0x19a4034800104ba) (w 0x148c14f814d02a2 0x1a624988608003 0x12ba000c0010439 0x47c6b1871f00ee)) (q (w 0x14ac0be8155018a 0xdd400f826904de 0xbbc07d8135015a 0x19ac28081a10a4a) (w 0x417c870304ba 0x11bc143408b8442 0xe4409586010c2a 0x21ac42f82110286))) (q (q (w 0x4b43ab886501c2 0x22c335832f13e2 0x2124110800104ba 0x3ec08981f0829b) (w 0xfac056840883e3 0x8260008073026a 0x18041a984d10805 0x21a4108871b1572)) (q (w 0x2194438886b10be 0xcbc4f8812d0eae 0x7c410483371492 0x88400082f90e06) (w 0x2a211bc14d1092 0x27ac64081310776 0x47c02480411ac6 0x14ac0be8155019e)))) (q (q (q (w 0x4e4056801f04de 0xb2c0b58135026e 0x149417782b101f6 0x1c0c12e85010342) (w 0x88400082f90d8e 0xbdc11b814d1092 0x82208fc14d046e 0x88417c870303e2)) (q (w 0x11aa0a6c66b1092 0xd941ab834903fa 0x1c6c30f861d0782 0x8440a187e508ba) (w 0x21c4435885f10d2 0x50419b8a4910ce 0x974424866b029a 0x2afa0a6c11f0002))) (q (q (w 0x242430a88610622 0x22c424417d8bfa 0x5f430b886e8117 0x218c43482110286) (w 0xcbc4f8886710e2 0x47c000825d0116 0x22e4248221029a 0x2402030c49300c1)) (q (w 0x2b2c0ad861b060e 0xfcc214806110de 0x180430a85ab0b52 0x8440a182e30722) (w 0x219c435885f10d2 0x27c4110876b04ba 0x53408f8001065e 0x282a045c08b1092)))))) (q (q (q (q (q (w 0x1524200818302c6 0xba4300861f0696 0x8440a18be708ba 0x219c438885f10d2) (w 0xcdc524876b04ba 0x47e19789f10442 0x5d417a85d319d5 0x219c43588690422)) (q (w 0xbe4378884904ba 0xcdc524832f0ed6 0x2182045c08b0002 0xe840cf81910192) (w 0x258c2a5414d8a86 0x218424384271002 0x217c0eb80e10256 0x1d5c4358865029a))) (q (q (w 0xfba070c86f025a 0x64409f886102b2 0xc0c1f98482829b 0x40c1e083a50396) (w 0xf0c33587e506b6 0x21a409d81411036 0x78a081c85f10d6 0x40c10f415b80b6)) (q (w 0x97443780e1029a 0x2124110808b0a82 0x4091874f0e62 0x40e09b881a81c3) (w 0xff413d8d3902b2 0xdfc430819f10c6 0x1d3c110825d062e 0xf0a0a6c8650246)))) (q (q (q (w 0xf0a0bec33507a6 0x6462a1831306b6 0x644007827b0785 0xe2c0be89850db2) (w 0x127c0958ab90856 0x884432814d10be 0x1cc4096878f0eae 0x9ea007c86b0246)) (q (w 0x4fc431814d82b2 0x9741178861033e 0xc0c1e941918442 0x24ec1e1866b0be6) (w 0x256c29883b30282 0x64442f8b570926 0x4fc0a64191801e 0x3c0c888610786))) (q (q (w 0x22c2a0825d01c2 0x443488490442 0x4dc16a8800801f 0x8b40cf881b093e) (w 0x21a4432819d10c2 0x22c438886b0046 0x4b43e18757001e 0x212400081230e82)) (q (w 0xcac294816a81c3 0x3c000886f01de 0x2e0c31b8530829b 0xf041a4855f0136) (w 0x67c0a0885f0fca 0x21a4430814d090a 0x1504438886b0046 0x884007808b0002))))) (q (q (q (q (w 0x3da007c0e11092 0x8641768127086e 0x4b43ab866b10c6 0x30ea04dc86910d6) (w 0x86409284eb0b52 0x4ac55c817d0856 0x219404d885f093e 0x292409687570116)) (q (w 0x69c435867d066e 0x21a42b882cb0352 0x3c42482210002 0x4ec335805a8117) (w 0x21a40d4808b0137 0x22e4248001001e 0x21ac3f283cb039d 0x1e3c432813901c3))) (q (q (w 0xbe43638405025a 0x21a404588710442 0x4ec00780011092 0x3c17c86c7080a) (w 0x22c42482210002 0x1892045c1ed001f 0x49e1d382ed085a 0x4ae432850d10dd)) (q (w 0x4ac2b08b3b10bd 0x219c438886510de 0x1d5c3c7886b10d2 0x4ae000808b025a) (w 0x21bc0cf84490791 0x536095808b10ca 0x5340eb802310c1 0x1262095c08b0256)))) (q (q (q (w 0xd24210859306a6 0x21c443785610b4e 0xbe4378878f10ce 0xcdc524832f0ed6) (w 0x4b443481a710d6 0x4ac42480010116 0x21bc24880b2829b 0x21a40a6854310e2)) (q (w 0x1e3c3e18a4910d6 0x4ac432812d066e 0x40458849001e 0x218c09c88ac8167) (w 0x66c17b412b833e 0x1f0c116881b0256 0x2124007812d0eae 0x21c4000886910d6))) (q (q (w 0x49a095c8650116 0x52c36b87190f56 0x27f410b81f903ee 0x32243c786c7049a) (w 0x3c433812d05f2 0x169c43280b30c82 0x69c435808b10e2 0x443488490256)) (q (w 0x1eac2488126829b 0x1b1c29c82170e2a 0x150c0d382f91912 0x1904424800f029a) (w 0x4434886b0166 0x4ac432808b10e2 0x218c16d8d268167 0x3c095c19b024f))))))))) (q (q (q (q (q (q (q (q (w 0x21c443480b31092 0xbe4363812d0f86 0x3e00081230e9e 0x24423e8497064d) (w 0x24609f88010e3e 0x49a007c08b001d 0x1c7c6d0408b833e 0x974103813d1ac6)) (q (w 0xac2059c00f1092 0x4d2093c1a505a2 0x554056814d8a16 0x6465b8826902fb) (w 0x417c87031092 0x189c0f98456833b 0x19ac31341a1833e 0x68442f83bf06c2))) (q (q (w 0x2cc3f2886f033a 0x2ce00082f90e06 0x5f61f7817d16e1 0x1c0c05981370e3e) (w 0x884000825d05f2 0x2ce0f688651092 0x88417c870302f9 0x2cc09f825d0e3e)) (q (w 0x2ce0f680011092 0x219c0f981250205 0xbe4378886f059a 0x15c40d4832f0ed6) (w 0x2cc424800f0442 0x40a092c00110d2 0x99c092885f00d6 0x88443782f90e06)))) (q (q (q (w 0x443480b31092 0x219c2af855680d7 0x121c0aa815f0752 0x1ac38f880116e2) (w 0x21bc424825d0a82 0x405982f90e06 0x206a035c86503da 0x1c0c5b8813b010a)) (q (w 0x1c7c0f6808585f2 0x2cc035825d027e 0x1ae424800110d2 0x63412c8b7f0639) (w 0x13b425185c1002e 0x5e2b985570976 0x55405684dd07d5 0x2ce0008b7104d2))) (q (q (w 0x12d400980810215 0x1b5c0d2828b05de 0x34ec3d387ab0da2 0x200405982850512) (w 0x190433e8121026e 0x180443482f90e06 0x27c411080010422 0x642009c06b065e)) (q (w 0x2ce00082f90e06 0x34ec3d581270dad 0x206c05982450312 0xac43382110026) (w 0x190433e800110d2 0x8843b582f90d8e 0x2124035832f13e2 0xa0c68e401383da))))) (q (q (q (q (w 0x54c0aa863516e2 0xdc2a084f70aae 0x400981ed0ae6 0x3c42482f90e06) (w 0x57c001401380d6 0x21a44338211034e 0xcbc19b8a490ed6 0x212433e80010007)) (q (w 0x5a01bc1ed0026 0x97400980371a9e 0x4e035800f0002 0xaa01bc0010321) (w 0x884035c86f0ebe 0x2ce00080131092 0xfb415980810d71 0xe6a081c22104ba))) (q (q (w 0x1a0417685270702 0x1dcc2a781630206 0xa4c0a586cb0d7a 0x117430080370312) (w 0x219c10888710c3e 0x173c43488650056 0x1b1c381812d0eae 0xcdc524876b05f2)) (q (w 0xcbc4f882210c82 0x3c00980b31092 0x19fc67540378002 0xac10880030ae2) (w 0x88419b8a4910d2 0x401b80039092 0x18408f88608057 0x22c12e81430c2a)))) (q (q (q (w 0x884300806b07e6 0x2124434821110e2 0x1b1c09687c30056 0x27c4091874f05f2) (w 0xae0008013065e 0xe01580010005 0x3392015c03b16f9 0xb6c296403788f6)) (q (w 0x21c41e48863090e 0x1f0c001819b00c3 0x1d3c17c86c7025a 0x443488490246) (w 0xb04019408b8026 0x81c07581530fca 0xccc01b81370076 0x11bc16d83b31036))) (q (q (w 0x12441e4886306c2 0x21c4045886f0336 0xc12e886910ca 0xbe4363812d0f86) (w 0x400981230e9e 0x21c201bc00f1092 0x1f0c00188690256 0x1d3c17c86c7025a)) (q (w 0xdc00080130246 0xc0cd40379092 0x310403883d08007 0x1bc4001886303a6) (w 0xdc42482f90d8e 0x21c4433800110d2 0xb62038c8650026 0xc0b5808b80b6)))))) (q (q (q (q (q (w 0x4c43480710276 0xe01b88490002 0x30a442f83bf0991 0x9940308399033e) (w 0x4b43e1875710ca 0x48c3a782f90d8e 0x2184048803790de 0xc424886f0046)) (q (w 0x48c3a082f90e06 0x974000801310d2 0x16b419d856e80c3 0x114c42f844906de) (w 0x99c22586bd0eee 0x3c2e782210c2e 0x1ecc3ab80030a86 0x85c381812d0f86))) (q (q (w 0x212417c86c7034e 0x7ca038c01310e2 0x1462048c0030922 0x11dc19f84070102) (w 0x218c1e484d708fe 0x217c18f85150336 0x4b43ab80710122 0x4c43881230e9e)) (q (w 0x1c7c0a2840480e3 0x4c12e80850442 0x16a040c8490002 0x4ec0b582d90336) (w 0x219404080131092 0xbe4363886f00e2 0x186030800110d2 0x2bec5eb843f10bd)))) (q (q (q (w 0xb7c3f283b3077e 0xbcc237843b040e 0x2dc41418d8b1a3a 0x15cc2a08c9502aa) (w 0x1742038c2f90e06 0xecc2d282df1a86 0x4b43e18739047e 0x71423783c68103)) (q (w 0x20643288710102 0x8e00980230005 0x66c40084790791 0x5ac0118861026e) (w 0xc03080710102 0x4009800f1092 0x564034402390ca 0x9bc14182511b16))) (q (q (w 0x88464a815516e2 0x9b2034c25d0a82 0x11641418303161a 0x21842c481591a3a) (w 0x2b040a9846f094a 0x27410281c5162a 0x1a40f485ff196a 0x1842b9825d0046)) (q (w 0x1d0417c87030006 0x4c00788490246 0x1a0c1b040238002 0xe40ab815d0052) (w 0x1a2c0fa886503ca 0x169457d823f0766 0x150422e8ceb01e2 0x8c27a81a70a66))))) (q (q (q (q (w 0xcdc37886c71492 0x2124434887105f2 0x4009800f04ba 0x17e2000c0610006) (w 0xecc50f84450942 0x67c58783e68007 0x441a400f90ca 0x13141dd828c8027)) (q (w 0x434005856908c6 0xfea011c1350272 0x8c0b58b0f030a 0x13c4009833d026a) (w 0x9e2014c6690cea 0xc0c1f583b106e2 0x236404b854902aa 0x228c4558329114a))) (q (q (w 0x4c1c38185114e 0x874014832f0ed6 0x118c14084108053 0xe600280070ad2) (w 0x2192011c4dd0045 0xa40098387030a 0x4c19e81928053 0xed441a40618052)) (q (w 0xa400080610a82 0x66c0c0883880c3 0x20ec422844903da 0x31c000802900c2) (w 0x2940a440298052 0x13c4167829d052e 0x4c19e86690046 0x1c3c03640618052)))) (q (q (q (w 0xcbc4f881230e9e 0x1a61fe83371492 0x21840348353141d 0x554181834080e3) (w 0x1c406b814d0846 0x1e2038c8690422 0x5240ff83d700aa 0xc4401182ff0062)) (q (w 0xc8c06b8373031e 0x19ac1fa80a702a6 0x9d467c82308063 0x104427380ad0186) (w 0x283c1b58049026a 0x19ac01888610c0e 0x27a2018c3230786 0x1e6242805580e6))) (q (q (w 0x18400983230062 0x141427e40318052 0x2ba4305866080c3 0x32c24d827f08d2) (w 0x218a040c1d5053a 0x14643487e500a2 0x24dc1b680810291 0x35c495800b0046)) (q (w 0x2312011c32304be 0x14c0a485d70a0e 0x104400e80c304ee 0xda409a825b0406) (w 0xdac03080490086 0x8c50786070012 0x15410e853d05d6 0xc4009832303da))))))) (q (q (q (q (q (q (w 0xa5c17040238052 0x13946b181bb1b3a 0x5fa018c17307ea 0xfac0d8880d00ee) (w 0x5cc27280311ac6 0xa401180130646 0x2a412d81308063 0x27ac1dd8c810292)) (q (w 0x10cc406804100ee 0x142c2088d6307d6 0x7b410e81df0612 0x8c018801302e6) (w 0x19a427040238052 0x1b1c3a787c30046 0x87417c8123025a 0xc140a380608053))) (q (q (w 0x2e8419640318ef2 0xebc1d6803105f6 0x8c053834d02a6 0x1be2018c029070e) (w 0x262020c0d1082e 0xd74220827104ea 0x34dc30c85810dda 0x133426384c30a62)) (q (w 0x1045078a4f0fe6 0x121403983eb0016 0xfd401483870062 0xd3445b40318046) (w 0xf0a020c4930622 0x4c1c3884900e2 0x5ac07740438052 0x8c09d80310086)))) (q (q (q (w 0x1fa018c0290026 0x97c06b800b0ce6 0x21a405788708087 0x9dc029861510d6) (w 0x12409a8411003a 0x10c507860706d6 0x7b409d805502d6 0x8c00983870062)) (q (w 0x168c27f40318052 0x5fc109816f09a6 0x358c21981b119de 0x5cc014841107d6) (w 0x8e01880230026 0x12045bf8bb30601 0x198c21d83008053 0x16642738d030cba))) (q (q (w 0xa5c0148a0f0b42 0x2bbc3348323037a 0x163c2d281088053 0xf6455083af06a6) (w 0x9242738a828063 0xe1c50786070092 0x2a021c0230cd6 0xeb40a9836908e6)) (q (w 0x9c24683cf0056 0x9e1c380230086 0xbc0a4848f0141 0x35c495836d021e) (w 0x103c0a4402f8602 0x2c0e18295021a 0x5a40a9802f059e 0x35c4958937029a))))) (q (q (q (q (w 0x2292017c3870046 0x2144194889500d2 0x181c1a9836b005a 0x10e1c38861141e) (w 0x35c49b8a25005d 0x15401184bf0086 0x1a4452e402f870e 0x1fc1a183750bce)) (q (w 0xebc2ac837b082a 0x15401783d91542 0x4c0118669070e 0x2c086800e805f) (w 0x4c19e8135008e 0x3e009833d0072 0xebc1b38a8b025d 0x3c1ec81711542))) (q (q (w 0x8c19e81350cea 0x1e2007c02f0026 0x4c017800f070e 0x12140138082801f) (w 0xc8c1fa80550052 0x4c01183a1001e 0x54c01d8060801f 0xa60118027882a)) (q (w 0xbe303838f0015 0x54a01cc4130839 0xe450f802b0666 0x8740cd803f046a) (w 0x13741b681488057 0xe606b892b0c9a 0x18b400e85bd0601 0xdac507813506d2)))) (q (q (q (w 0x15401780290072 0x8741c3853d08ce 0xa2017c02303da 0x8740cd800b007e) (w 0x3c01783230056 0x4c06380130046 0x4d409c8b0e801f 0x6143f2802381a6)) (q (w 0x219c43788651466 0x24c259402990d6 0xae06b892b05ce 0x2c1a98a01144d) (w 0x21845408a0f07fa 0x3c33a88630056 0x1c06c8018805f 0x1d3c33a802f000a))) (q (q (w 0xb9a01cc0130246 0x87201dc0cd046a 0xecc3b140438072 0xeac1d9848a808f) (w 0x8e41a983030282 0x21bc10881a706f2 0x2124435886910ce 0x1dac096878f0086)) (q (w 0x614432800f065e 0x55404340538026 0x21a4433886f012e 0xcbc3b5804310d6) (w 0x1a5a029c0530026 0x15617380fb042a 0x4d2030c0d71256 0xd642c9405580aa)))))) (q (q (q (q (q (w 0x11f44318be30b52 0x2004187803500e6 0x33406180dd0016 0x1844308055015a) (w 0x219c434886b1092 0x1d04021835f10de 0x3c19b8a490246 0x15b401440438026)) (q (w 0x1c06981350336 0x4b43c78043000a 0xa60298013001e 0x48c3a7802f0439) (w 0x8440f6402f8026 0xcdc52484670062 0xf9c432802f10d2 0x4a014c0130052))) (q (q (w 0xa400380050632 0xa430989e88053 0x2182017c0730026 0x218c00a82df086a) (w 0xa422485430742 0xbe432886f005e 0x7b41e440318336 0xc401780290892)) (q (w 0x349a017c86510de 0x218c43883fd04d6 0x92c33a88611092 0xc6014802f0cd2) (w 0x872021cb170635 0x50437b40318062 0x554007835f072e 0xa42a086850b0a)))) (q (q (q (w 0x14e0098031005e 0x1014066847d0085 0x19ac005880110e2 0xa43098073027e) (w 0x11bc46d4043801e 0x10c242886304aa 0x1b1c4d688610276 0xf6409182f90e82)) (q (w 0x4c01780530052 0x22c43440298062 0x66c09d816b1092 0x3c018802903da) (w 0x1a62014c86f005e 0x170c4ee8d671a8a 0x9cc234402f82a6 0x175c32f841f0816))) (q (q (w 0xd42018cbcf16fe 0xe84602820b0106 0x11e40cc404387b2 0x30c005880100e6) (w 0x15443080ad019a 0xc8c434886500c2 0x4c00781230e82 0x874029c8490072)) (q (w 0x8b41c980e080c3 0x2124435886910e2 0x1a63c787c3001e 0x7b4038c12d10ca) (w 0x2b82029c05300c2 0x21c400586750a3e 0x4c33488650646 0x12ac23783c880c3))))) (q (q (q (q (w 0x337c07b407781f2 0x2061e4886308f2 0x21c403b88610cea 0x48c4a586690646) (w 0x219403080cd10d6 0x28a030c0530026 0x11e460488010476 0x90c430801508de)) (q (w 0x7b42a183a110ca 0xa402980130786 0xbf200ac06100e2 0x43443080718c4e) (w 0xa4513824301f6 0x21941e1866b03da 0x14e00a801300a6 0x3ec086816b0569))) (q (q (w 0xd7c03488fd144e 0x54029800f1092 0x5643280610026 0x35c277846108d1) (w 0xc8c00a800f020a 0xd8a029c0290026 0xb94083847508e2 0x135c17e832103a6)) (q (w 0x218c029886113a2 0x161c1d0884910e2 0x219410e86690cea 0xc8c015800e80a7) (w 0xa74649406183da 0x45c59584f319fe 0x18416f83b3056e 0x11bc0298323001e)))) (q (q (q (w 0x19ac1d0808306fa 0x18600a80290026 0x2b545c683d5005d 0xdf42a080610ae6) (w 0x541d0808303da 0xbe02980290026 0x14c009832300f1 0xf3c03f4061805e)) (q (w 0x35c12f800b0062 0x145c59540318646 0xc443888630016 0x1840cd862d00a6) (w 0xa40098323005e 0xc8c007803b002a 0x36e201dc0610026 0x54c620881b021e))) (q (q (w 0x1d845fa84390d8e 0xc2eb85f9087a 0x66c4318871143e 0x2124434800b0b8a) (w 0x5942b98323001e 0x1840cd803f005e 0x414430801300a6 0x1a601480150076)) (q (w 0x21c44318c411035 0x1b1c086884910d2 0x17e421e87610132 0x277450f80030826) (w 0x183c11a829b02a6 0x4144308069019a 0x1840cd803f0076 0x4c00a800f005e)))))))) (q (q (q (q (q (q (w 0xe43280530052 0xcc4227401580ea 0x2b40b0805f0156 0xe5c181832d10c2) (w 0x1f941d5802b00aa 0x21c40a0834d0dee 0x79c12b8353070a 0xd7c43383230516)) (q (w 0x2124435883510d2 0x5400780290002 0xae10e80158006 0x15c421780fd0451) (w 0x5ac05781d105b2 0x21a4438813b1036 0x3c000884910d6 0xc0f680290c82))) (q (q (w 0x5600a802b005f 0x10424e8ca11251 0xc8c01c84850106 0xa400983a10086) (w 0x2ca2015c003002a 0x7b410e862d0062 0xf6401580130646 0x560148003002a)) (q (w 0x19d4438861110c5 0x60c2ec402b8cd2 0xeb41cb81670766 0x50416883530dee) (w 0xf0c327806d0436 0x1e3c2a180010136 0x1d3c363802b06be 0x206c09687c30246)))) (q (q (q (w 0x21ac17c86f10276 0xc00a822f10c2 0xc600788490052 0x101405785f5190d) (w 0x21a4018816b10e2 0x1d3c3638a490056 0xbe419b881b0f86 0x21ac09d812d0246)) (q (w 0xae001800f1092 0xae015821d005d 0x20d456a81410419 0x7ec00780010a82) (w 0xc1ec87390162 0x3e0158029002a 0x17fc180850f0b89 0xf642b980b1001e))) (q (q (w 0xc00a83df0056 0x3e16980038052 0xfcc07d89630395 0x90406b8c63026a) (w 0x31c091874f0006 0x2fca00ac001106a 0xd042a486e50022 0x544308be7047a)) (q (w 0x3c43482110706 0xf141b0876b1492 0x31c433832f066e 0x21ac42f8835093e) (w 0x18ba007c0030002 0x1e003856901a6 0x318c53c88f70cf5 0x4606b82410006))))) (q (q (q (q (w 0x18bc0b98a790cf5 0x56001824101ae 0x189a007c00f10c9 0x24ac09c84690996) (w 0xf1455c8d7508de 0x252c00980d710be 0x3e001800f0246 0x30a2014c10f1255)) (q (w 0x260413f8089026e 0x11e4400829d0186 0xf140eb836108de 0x4c001885f093e) (w 0x2194435800f10c2 0xbdc0898c28801f 0x127c00781ed06c2 0x441a892b0006))) (q (q (w 0x20040f6852e8057 0xac43082ad08f2 0x3c0018849093e 0xf8c00a400f90ca) (w 0x7842a6402b8006 0xf043c789030bb2 0x2f9c315827d0ac2 0x217c433886f0fca)) (q (w 0xac017c0031092 0xc600781410026 0xc433839d10dd 0x9f4481801301ae) (w 0x50401740318062 0xbe435800f0062 0xc6000802b1069 0xd5c09a844f04a5)))) (q (q (q (w 0x1f941e08065074a 0x21c2b189630282 0x8440aa82e90a92 0x217c5f388690682) (w 0x240c39788610006 0x4c33a827d1476 0x219c018800f1092 0x217c02b88628063)) (q (w 0xee0a0800e8073 0x5406b88f70df1 0x206c3088870807f 0x6b4434813b0cd2) (w 0x217c43187e50782 0xfc43088490006 0x1b1c3a780130076 0x4b417c81230f86))) (q (q (w 0x219c018800f005e 0xc60cd802f90d6 0x15fa007c13b001d 0xbc10e800f03da) (w 0x18ba007c0030062 0x1094206867b0042 0x35d2017c00301ae 0xee01d80318006)) (q (w 0x3e00980c7001e 0x3a020c0c70025 0x134012400f8076 0x2e3428787790b66) (w 0x121c21840258ae6 0x20ec422871f0ffa 0x115201dc00f0002 0x103c103800f008a)))))) (q (q (q (w 0x4f4103803b001e 0x144c432403b801e 0x10e001812d0eae 0x4c015813710c2) (w 0x1361208094808b 0xc02183fb10c2 0x30c022813702d6 0xe7c43240438026)) (q (w 0x4b4022c0030eae 0xec33480430cea 0x1fc41df83da8087 0x132029c8bb10f6) (w 0xfc4027404d8006 0x11d419288811166 0x134430805308ee 0x1d3c13e872f05e2))) (q (q (w 0x1042026c0030246 0x13e00285690386 0x12fc02783e710c9 0x1560218013001e) (w 0x14c09b8037076d 0xc09687570a26 0x2194009802b10c2 0x5ac02683fa806f)) (w 0xdc02280c3026e 0x4c021812d00aa 0x378076 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1695930),(3,837770145065492526),(7,1966266),(8,8486470650093141647406),(9,1523894),(10,7932937721840910884910),(11,76473745654668521614262319),(12,963884131992879242),(13,15906488491),(14,14161666199),(17,981886985630261383),(18,9335174030110903509175),(19,1085468127590965294),(20,118209782194315),(21,69521315270121649077116974),(22,9150620989089882620001),(23,69521278376633501658013743),(24,12483428399),(25,113256207974417),(27,9150621011632018317358),(28,103371201285271683871727638),(30,102815948431406),(31,75263934274220022171590702),(32,15503671342),(35,113804889907271),(37,1121499123834839191),(39,8633913996643618840622),(40,70730203876459017486999600),(43,103367400792108542871592982),(44,4612167953620597448730),(45,119857236893723),(46,8523359635189950996526),(49,74961665939322517894914128),(53,9298276034515498328114),(55,104576695600647841765367834),(56,65892213071115576970764314),(57,14698537099),(62,5111781306087595994025131221123159),(64,106394770266953962815758423),(68,42041886221535592520729387290466631795),(70,1035928528602734689),(71,14429937710),(79,119857035821072),(85,47834259308566),(95,127005874872366),(99,15503646766),(100,74961665939299978242089038),(111,517967839459205205),(112,111230030490288337657274415),(113,1585335794821455960),(114,842273746773524594),(115,9298140883638408863804),(116,136904768463029),(118,14026547292),(119,9298276037814301646908),(121,1121499123834781831),(122,109416273159295822887477290),(127,72544035498868365467181078),(141,7140032177227444083076548151484503),(145,428),(148,128648968003659),(150,413),(153,136349173612572),(172,100065759387671),(173,70730204191755524509687867),(180,100616656707630),(181,138550948626493),(182,3793263735438554786575352534868118),(186,108207494967663784778072111),(187,100617260679303),(188,76171219020307545581469743),(189,1035920284480225327),(195,871585959134110393701902245966),(197,554663030919910800977254080536),(202,60154585300451411963409791226657194010),(203,623997044324473768516387455091),(204,12618554848791562485782),(205,1794162),(209,284758549830683712087677796358),(213,1080966727187955758),(215,8892172917275247042606),(217,544998782669348889),(219,102815813951534),(220,8265105228602035347534),(223,41875225656876670220566574954529349711),(224,353),(227,846820508149536170096974290966),(228,1414190210337841178),(229,12766200861180406939674),(230,4612231017210392829981),(237,963870386151366795),(241,8634058128876406464538),(243,4612203994514123972650),(245,569518312129322200471960215577),(246,2072690),(247,6937208072120736654353789046415415),(256,5050916748231932676825507436077208),(258,132503030800430),(259,132503030603822),(263,63779392733266),(264,128658296430691),(270,1925234),(273,37783396492998536334155867),(275,470992006551942178788814920042119070228567),(280,517963990832963606),(281,102816619585650),(291,1117015867252736089),(295,1837521980388663321),(304,9298276029016866521177),(305,6936868843000473018281953585455155),(306,136354474942544),(311,1396146124410372118),(318,424),(325,1035891143395065898),(328,463919145969901590),(332,8523413693231168536710),(337,1015922),(338,1035927981262946350),(339,66526963793945),(340,846825948315481241548315213846),(343,104580053358461655569883162),(348,1053968767850012742),(349,108208048162776981355307078),(350,12282208403),(351,871585959134056321372469862487),(354,3858192270834501723019781918465445900178309126),(355,8486511197880870289497),(362,1585320400987488281),(363,12986944724889436889105),(370,563003285842837578),(372,13355924648407215857675),(374,6510313560),(376,8043708243432174264408),(379,1135039062526869710),(380,432),(382,517964540790104090),(394,76171514199764863649734771),(395,1121523315976560841),(397,563016481593032760),(401,13893034119),(404,8634112177563386011744),(407,420),(415,481935743771099215),(416,1053968764359983142),(418,4243215057748501389391),(419,5050894460773731803735194545209366),(421,517972787932479526),(423,856720399398518237010145697818),(426,1967619063543171546052846694842374),(431,128655343083563),(432,6510313552),(439,66526963761232),(443,563012083009585200),(449,1630361895557636173),(452,8523413693780991590447),(454,1121499123901980838),(458,1035930730847363118),(460,1585333595798208599),(463,871585959134110393705593700449),(477,131953543487632),(484,138553095626840),(486,9298122869241979609168),(489,481935193277063238),(496,8634112154473641828406),(498,132502762119214),(499,1117019163707097185),(500,15034097756),(506,9187316318854703898670),(508,14563418204),(511,63145348291008883589319002928257589277),(519,132502560841774),(520,11409866798),(524,9298276008122253205596),(525,132502292406318),(530,8486470661088258187311),(539,1040445319886348313),(546,106394770266968805148909648),(547,3099395317538511470598),(551,34759827421229969580310534),(552,12618036865563303231567),(553,15054128499943426236495),(559,15089954598690576482310),(563,76171477306278366437712079),(584,7651205213),(586,12684992558),(596,103372345069028722682322966),(603,1558296054712647754),(604,8523413684433464639535),(606,69823804979453883109654575),(607,9335169526511208603694),(608,102815478538286),(615,129205166981166),(618,9187564044321865908271),(621,886401642377635721902182293551),(622,10537320587),(627,70428415458710186940743726),(634,623997044324487282064853745711),(636,102815478407214),(637,119856498696219),(641,842267148361449518),(644,127005002620974),(650,1585333595798102089),(652,12765628834750780792858),(653,34760565381070958293868591),(659,193520556802128),(671,15436898419),(672,15705333875),(677,14429667481),(692,100616522227758),(726,1693419988130267224),(738,9298244509318241714383),(744,1711436585663037500),(746,1711436585662906428),(749,846818694760842776950768074774),(771,70730646931632093517660294),(777,1040433780785995891),(787,119857237205085),(789,3383355),(791,6863013045421294633075),(796,3394610777814538248221),(824,8043748803866770071667),(829,569518312461471699435135221875),(836,9298280537012527595635),(843,481917599077490714),(867,3547451),(878,9150404784419448447030),(889,14429667463),(891,131951059410991),(892,1121520016703504534),(897,3547447),(911,136351656902713),(928,3514711),(935,3514715),(940,819741449146253359),(949,3449191),(971,12282183815),(974,1532018),(1020,83571004678233),(1041,1135030266030686301),(1129,118761685925959),(1149,114852565094406981922807837),(1153,3481959),(1156,111829881547431942942285874),(1162,12765709902292852490266),(1173,14429905050),(1176,842273747645841542),(1178,8486470661086043488339),(1187,8338468814851498491950),(1189,3514721),(1201,14698111110),(1205,3449175),(1215,36573880323514957748928556),(1216,1121496924475826326),(1225,12550627462),(1227,12550586507),(1272,3449203),(1287,1035945575932575878),(1289,12282159242),(1297,14429667475),(1299,12282183827),(1300,13208332681418425950255),(1309,3481963),(1329,1925210),(1339,14698070150),(1340,120410953146502),(1366,132506252337350),(1368,1121530462130856089),(1429,8486466158589753491595),(1440,10537320595),(1502,15089954596491553226758),(1515,9298244509318241714379),(1516,1135039612953682121),(1520,1008919575893114927),(1523,126458200178759),(1533,12618090910408166268950),(1556,138548934877277),(1563,1053962173465280650),(1571,10336018567),(1589,14430101639),(1608,12282183818),(1610,1121528813870399654),(1611,8892366589103936454790),(1623,56826413423925238221193367),(1628,12550611091),(1635,1135030266030596189),(1636,1008891537675518010),(1647,12987070839973862924305),(1650,11812552750),(1713,11812519982),(1722,13825605679),(1762,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523274 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe0c2718225088d 0x1a5c28a82a705d2 0x2004108881b10d2 0x48c4a5884910be) (w 0x3ec001827d1476 0x340698139026a 0xee09e886f011a 0x117a021c0031b89)) (q (w 0x1ac434845305d2 0x212442f88710422 0x3413e8a3b0006 0xec021808d0cd6) (w 0x19d4091894b10ca 0xe62006c0370026 0xffc099403b998e 0x4b43e188610076))) (q (q (w 0x22ea01dc2f90d8e 0xec334808d044e 0x252c3a7802f10c2 0x4c01180030246) (w 0xdc00688650062 0x1062011c041001b 0x4e401bc8651852 0x1fe41b7403b8cd6)) (q (w 0x1f9401b83bf026e 0x19ac001885f10de 0x4a201dc8650076 0xdc40d86390cd2) (w 0x212442f862710c6 0xec09c80378006 0x2182022c8650046 0xaf4132800b0052)))) (q (q (q (w 0x217c3f28037077e 0x184c01d80230006 0x2f84022800d0026 0x360018023008a) (w 0x4040e440238282 0xa3c2b3897f089e 0xc6c2d685d109d2 0x21c40b58617039a)) (q (w 0x114405a83f70cd6 0x219c430847d0522 0xc42f80410056 0x1b1c3d9813f1002) (w 0x206c091874105f2 0x212431587c30276 0x217c3f2806710de 0x3400980230006))) (q (q (w 0x3609d800c8053 0x78c0e580d71269 0x21c425f8669009e 0x218c40d805b11f6) (w 0x3400780031092 0x4b43e181230e9e 0x4c06380290026 0x654434403790de)) (q (w 0x23ec438866906be 0x217c431881b00b6 0x1d3c00680031092 0x48c3e186c71476) (w 0xdc09682f904fa 0x8c021400d8052 0x1f92006c037001a 0x217c432880105ae))))) (q (q (q (q (w 0x218409687570006 0x4dc020802b0047 0xa609c813b0026 0x5426e810d1921) (w 0x2a00ac01301ae 0x4c0038a131682 0x201c02b880a8057 0x1d040e340379006)) (q (w 0x15c44a403b8246 0xec0dc82c708f2 0xac26e80ad006e 0x5443081230e82) (w 0x10400181370052 0x1d6441b40158276 0xa600a80010006 0xaf406b84dd0015))) (q (q (w 0xac09c80228057 0xae014813b026e 0x4dc089802f0045 0x184c0698139026a) (w 0x4ec00a80290056 0x8e001885e802b 0x4c061800714ed 0x5ac2ea88708053)) (q (w 0x2ac404486151046 0x1f0c01482f108de 0x9fc09e8003025a 0xa7409f80c31302) (w 0x219400680150026 0x1c4b14029827e 0x6c2f540078026 0x6e1d9840f040e)))) (q (q (q (w 0x62c23c82d505e2 0x1d5c28e800f0006 0x6c0df402b825a 0xc015866b079a) (w 0x8c430851d001e 0xa400a80130022 0xfc009401190ca 0x1c09a401b801a)) (q (w 0x84415d8290800f 0xc000894717ce 0x14fc00786410b9e 0xa5c13e890310c2) (w 0x2b450983e502a6 0xfd40078675000e 0x4400d800d0026 0x1bc43840018046))) (q (q (w 0x212440d886300b6 0x1d3c4308015000f 0x4008801b0246 0xc0ad88488047) (w 0x5401180298cd2 0x104008801b0002 0xbc00388608003 0x48c3a786690cea)) (q (w 0x18bc1d182b88023 0xc42f80d7084a 0x179c61480ec8037 0x2f9c2a4855f0cd6) (w 0x164407a85a50036 0xd7c10888690516 0x240c007886510ce 0x44001827d1476)))))) (q (q (q (q (q (w 0x460098001002a 0x400881410061 0x218401480068003 0x150453c8196800f) (w 0x184c00186750cd6 0x460078001001a 0x16c31383f9055d 0x1d3c424886510c6)) (q (w 0x4c00880d70246 0x1d3c003401b802a 0x124c18a40078246 0x35c00d80250df2) (w 0x4c008800f000e 0x600680150002 0x16c43480590545 0x212442f88631036))) (q (q (w 0x2452003c21d0006 0xcc3a787e509f6 0x21c424888490246 0x66c431835b03da) (w 0x217c000821d10d2 0x1a001c8650006 0x66c001813b0002 0xe15580018002)) (q (w 0x2003c66d0001 0x8ac000400d8cee 0x4608e8000801f 0x2009c1190001) (w 0x45400040158222 0x8e16480008037 0x2012c6790001 0x8cc00040298f3a)))) (q (q (q (w 0xbe01e80008057 0x2018c1b70001 0xb740004033836a 0xf64c980008077) (w 0x332201fc0e50001 0x130400040038006 0x10e65c80008083 0x2022ccaf0001)) (q (w 0x265c000404d899e 0x14e0d58000809f 0x202ac4f90001 0x12c0004057871a) (w 0x1661ca80008097 0x202dc16d0001 0x140c000405f835e 0x196047800080c3))) (q (q (w 0x202ec05d0001 0x3cc00040679262 0xa6c0b480568003 0x211c36e85fa80d3) (w 0xc8c1f3406b87c2 0xbc000806080db 0x1d626c82fc8003 0x8400f80410269)) (q (w 0x3402c8c370c0e 0x22f203bc065004a 0x7ba03cc8bb0446 0xcfc1728823026e) (w 0xff4035807906b6 0x61c08d85cf10c6 0x1d5c4b58861000e 0x3419789f1025a))))) (q (q (q (q (w 0xff4131407f80ca 0x229443b830b1212 0x1fc41d88a3112a 0x1dc197896b13e2) (w 0x194012800d10c2 0x136428c407f8052 0x21612382ec8107 0x2b406182470461)) (q (w 0x22544438003026a 0x194191802900da 0xb63cb802c8007 0x22144398083103d) (w 0x1d440e406d9116 0x81402d407590ea 0x106c2088d630292 0x1d41de805300be))) (q (q (w 0x48c3a7806d00c6 0x34c2b4803f009a 0x54009801b0016 0xc032802d01f6) (w 0x1524321820e805b 0x14d448183fd068a 0x2254452827d0052 0x3444388a30616)) (q (w 0xc01688ab10ee 0xe03f8065004a 0x3461b801f0c0d 0xb60328059026a) (w 0xa9201fc47903d5 0x2b401b80bd00c2 0x1d04430803f026a 0x9401680650246)))) (q (q (q (w 0xfc01b404d8052 0x4d40568029006f 0x48c0268741188e 0x940328861005a) (w 0x30dc0108040809b 0x86009801b0016 0x1060268025001a 0x14e05680c1006d)) (q (w 0xbf41df809f100d 0xfc003882306c2 0x3ec012886100ea 0x194020804d002a) (w 0x19a401040418052 0x208c17e4021805a 0x225403288610042 0xb400a80fb0082))) (q (q (w 0xb12010c029004a 0x2dc05c833901be 0xf4c19f874f0176 0x229409183290156) (w 0x20ec00683fd068a 0x228c43b830b112a 0x9402080210052 0x19443080030c82)) (q (w 0x12c02780668043 0x9d407486888083 0x12c02a84e70046 0x4d40038a130002) (w 0xc0148323144e 0x3242000c0650042 0x2f9c1a040038062 0xc6032841102aa))))))) (q (q (q (q (q (q (w 0x3401480010006 0xc8c30340018042 0x340f1804d80ca 0x15600980fb00ca) (w 0x8401280010052 0x86012802c8003 0x4d4056803910cd 0x94091874110c2)) (q (w 0x8601480650042 0x1dc016c0fb03c5 0x19400680210022 0x15a400540218052) (w 0x16600180208073 0x8c00382cb01dd 0x16e02c8029001a 0x19c02782770821))) (q (q (w 0x843cb805900b6 0x4c008804c809f 0x1560088054809b 0x15401581770015) (w 0x13c009801b0072 0x4ec073402b8042 0x21bc01480230596 0x1640008007004a)) (q (w 0x3c01380668073 0xac01087970072 0x9e026802c801f 0x840148055001d) (w 0x12541dd8152801f 0xc0a0802319ca 0x84007800100d2 0x3c02080208057)))) (q (q (q (w 0xf642738bd6801f 0xac0188065192e 0x1e5c0018007001e 0x84000800d0052) (w 0x940068029004e 0x234a000c02100ca 0x1bc431400388de 0x1254022400f90e2)) (q (w 0x14240054021826a 0x6c0098001005e 0x1740a8802f0042 0x2fc014800100ca) (w 0x21a2000c0290002 0x219c437883509b6 0x9bc18781a28027 0x57c0f3834b0aca))) (q (q (w 0x219c438886902ea 0x22841308bfa8037 0x5ec0a786888043 0x2322013c05709aa) (w 0xae455889f01c6 0xb6003802505ed 0x21a2017c51b1149 0x1f940708cdf14c6)) (q (w 0x4b43c781231296 0x200421b82ec8063 0xc409c813d1852 0x4435887110ca) (w 0xf2201cc02d000e 0x1cc1a0801d0006 0x2c0af8135001a 0xe4328867106a))))) (q (q (q (q (w 0x1c01c802d0002 0x76c37b80508083 0x2194005800d00e6 0x1c020886b10e2) (w 0x6a020c02d0002 0xc409e800d02b2 0x21ac4388865106a 0xcbc3b582f90e06)) (q (w 0x45118861000e 0x30da00dc0410072 0x7c018c00d004a 0xe6002801f826a) (w 0x19c200dc02d0036 0x1c4431404181aa 0x104022c86110ca 0x4400a80fb005a))) (q (q (w 0x219200dc01b007a 0x218443588710102 0x9449581231296 0xc8c01e801b000e) (w 0x4a00dc02d0036 0xd1a009c541097a 0x8440ba815f0abe 0x13d2016c83510ce)) (q (w 0x93a00bc001002e 0x2004137830d177a 0x219c108815f1452 0xbe419787030ed6) (w 0x219441a885f10c6 0x5c33d80ad018a 0x2c01a800d0a82 0xd6012801b0002)))) (q (q (q (w 0xd400581db1ae9 0xd5425b400b8002 0xee41a283fd09ae 0x202c40388150176) (w 0xdc22287fd1006 0x252c3a78741007e 0xbc45140358246 0x1c01a88771076)) (q (w 0x940068541002e 0x1ec0218a2310c2 0x2e00d80010016 0x208c43782a71001) (w 0x48c4a5839f0272 0x2c01280070a96 0x5e414c402f90ca 0x146c45a4035800e))) (q (q (w 0x1e41ad806b05ca 0x252c431818707fa 0x219419789f10246 0xbc4308007006a) (w 0x4012800d0a82 0x2e005801b0b9e 0x48c3a080530269 0x2184123807c805f)) (q (w 0xd409e82be806b 0x5c017403790c2 0x218401285410036 0xbe005800d0de6) (w 0x1bcc01781c1006d 0xbe0058007004a 0x228c0cb8c470069 0x9437988610a36)))))) (q (q (q (q (q (w 0x342a088a5000e 0x2c01788771076 0x24ac005c01b0002 0x4f44118084805f) (w 0xfa42f540358272 0xec0ec81dd1046 0x284c0a980330046 0xa5c14d81350096)) (q (w 0x15040008197004e 0x2c0068025000e 0xe7a019c02f0036 0x30c12385db006a) (w 0x48c4a58741015a 0x1c0178033026a 0x2c3cb800b004a 0x12f400380028017))) (q (q (w 0x33c00680010a82 0x2192001c1350016 0x208c1d783b30a4e 0x252c5ec8137065a) (w 0xc2017c0db0246 0xbc0048bd9065a 0xc0038541002e 0x2c00680250036)) (q (w 0x241d080c88013 0xc430800b004a 0x5c2a1802e802f 0x9400d8003000e) (w 0xaa00bc00b001a 0x2f4123871f0636 0x940048021002e 0x48c4a58741015a)))) (q (q (q (w 0x4d4003800310c2 0x1a22001c00b0072 0xc5c2b982750402 0x1d040cc4009992a) (w 0x52200bc2470246 0xf7401181530076 0x2cac02482970536 0x245ec8a0f004e)) (q (w 0x284c00380170096 0x405680d70186 0x3401285410036 0x1e5c09a80030016) (w 0xd3c43440038006 0x1d3c432885f10c6 0x5407d800d0246 0xa004c0030022))) (q (q (w 0x260048c6b007a 0x4400a80fb0089 0x504001c0090006 0x2e0d9886e8013) (w 0x2600080091ae9 0x20d4433815f0681 0xc24984650606 0x3400085410712)) (q (w 0x3fa00bc009003a 0x5c38f84670026 0x1dac09a80ad000e 0x15040008389065e) (w 0x4e0018009001a 0x2ac18184b90059 0x9443183fd0952 0x1d042a0800102b2))))) (q (q (q (w 0x2184197876b0246 0x5e009800d0006 0x5c41a800b1001 0x12da005c01310c2) (w 0x2b43a780ab008e 0x48c1fe84df06ee 0x218c40d886b026a 0x1bdc438886110d2)) (q (w 0x17142b98b2a8027 0x4c1ec801917b2 0x40038a270282 0x5e001813b004a) (w 0xaa400983031559 0x9409a80ad0276 0x218400381230e82 0x504005892b002e))) (q (q (w 0x400680030012 0x400f8d748017 0xc0058141000a 0x409f80028003) (w 0x2184007881a8003 0xf4091874f0082 0x4008801501f6 0x1480070012)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h32 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2523274 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3925 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1212,Z2080,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3196⟩,⟨Z626,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2371,Z3578⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R Z2696 u114 114),Z3808⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,(R Z2115 u97 97),Z2977⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R Z1441 u96 96),Z2265,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z671,Z1790,Z2449,Z3639⟩,⟨Z1023,Z1958,(R u125 Z2746 125),Z3839⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3071⟩,⟨⟨(R u79 Z543 79),Z4163,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1490,Z2309,Z3333⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1827 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩,⟨(R Z1072 u81 81),Z2021,Z2793,Z3868⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4068 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1344,Z2205,(R Z3121 u123 123)⟩,⟨Z575,Z1536,Z2341,Z3498⟩,⟨Z936,(R Z1874 u33 33),Z2652,Z3764⟩,⟨(R u7 Z1135 7),Z2052,Z2898,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3931,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1224,Z2091,Z2946⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,Z2249,(R Z3200 u61 61)⟩,⟨(R Z639 u15 15),Z1754,Z2377,Z3589⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2706,Z3816⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,(R Z1259 u17 17),(R u34 Z2125 34),(R Z2991 u50 50)⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1446 u96 96),Z2271,(R u63 Z3269 63)⟩,⟨(R Z693 u16 16),(R Z1794 u97 97),(R Z2460 u16 16),Z3680⟩,⟨Z1039,(R (R Z2005 u111 111) u119 119),Z2756,Z3845⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4050 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2174,(R Z3092 u59 59)⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,(R Z1494 u95 95),Z2320,Z3341⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1837 98),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u18 Z1083 18),Z2030,(R Z2802 u114 114),Z3876⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4074 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1364 u59 59),(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R Z591 u16 16),(R Z1548 u96 96),Z2349,Z3524⟩,⟨Z948,Z1882,Z2656,Z3786⟩,⟨(R (R Z1176 u71 71) u95 95),Z2056,(R (R Z2907 u119 119) u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1233 u96 96),Z2097,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1415 u32 32),Z2254,(R u125 Z3211 125)⟩,⟨(R u79 Z647 79),(R Z1769 u33 33),(R u63 Z2385 63),Z3595⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2722 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4023,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1273,(R u98 Z2145 98),Z3001⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,(R Z1469 u61 61),Z2283,Z3318⟩,⟨Z722,Z1799,(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨Z1052,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2767,Z3854⟩⟩,⟨⟨⟨Z276,Z4056,Z276,Z276⟩,(R u82 Z1325 82),(R Z2191 u59 59),(R Z3096 u59 59)⟩,⟨Z554,Z1508,Z2329,Z3441⟩,⟨(R u82 Z910 82),Z1850,Z2630,Z3741⟩,⟨(R u82 Z1103 82),Z2041,Z2870,Z3881⟩⟩,⟨⟨⟨(R u7 Z363 7),(R (R Z4078 u32 32) u96 96),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1369,Z2224,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u80 Z608 80),(R u63 Z1566 63),Z2358,Z3543⟩,⟨Z960,Z1893,(R Z2673 u50 50),Z3792⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2063,Z2912,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1239,Z2106,Z2968⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1428,Z2258,(R Z3229 u128 128)⟩,⟨(R u79 Z658 79),Z1779,(R u63 Z2396 63),Z3620⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R u125 Z2734 125),Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4040,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1285 u81 81),(R u98 Z2154 98),(R Z3012 u114 114)⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R Z1473 u61 61),(R Z2299 u61 61),Z3325⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1810 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3716⟩,⟨Z1064,Z2016,(R Z2779 u50 50),Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4062,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1334 82),(R Z2195 u59 59),Z3117⟩,⟨Z558,Z1520,Z2333,Z3489⟩,⟨Z924,Z1860,(R Z2644 u123 123),Z3759⟩,⟨(R u82 Z1113 82),Z2045,(R Z2881 u55 55),Z3885⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4108,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1388 u95 95),Z2230,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2367,Z3572⟩,⟨(R Z964 u81 81),(R Z1901 u97 97),Z2681,Z3801⟩,⟨Z1189,Z2070,Z2932,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3928,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1214,Z2083,(R u125 Z2943 125)⟩,⟨⟨Z429,Z4113,Z429,Z429⟩,Z1394,Z2240,Z3197⟩,⟨Z628,Z1746,Z2374,Z3579⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R Z2697 u114 114),Z3809⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3952,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1251,(R Z2116 u97 97),Z2978⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R Z1442 u96 96),Z2266,(R u63 Z3265 63)⟩,⟨Z677,Z1791,(R Z2457 u16 16),Z3641⟩,⟨Z1027,(R u7 Z1971 7),(R Z2749 u119 119),Z3840⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1299 18),Z2166,Z3085⟩,⟨⟨(R u79 Z544 79),Z4164,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u125 Z1491 125),(R u125 Z2310 125),Z3335⟩,⟨(R u80 Z814 80),(R u98 Z1828 98),Z2594,Z3724⟩,⟨(R Z1074 u81 81),Z2025,Z2794,Z3873⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4069 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1355,Z2211,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z586 u16 16),Z1545,Z2342,Z3500⟩,⟨Z937,(R Z1875 u33 33),Z2653,Z3771⟩,⟨(R u7 Z1141 7),Z2053,Z2901,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3934,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1227,Z2093,Z2948⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1403,Z2250,(R Z3201 u61 61)⟩,⟨(R Z640 u15 15),Z1763,Z2378,Z3591⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2707,Z3817⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3959,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1262,(R u34 Z2128 34),Z2992⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1447,Z2273,(R u63 Z3270 63)⟩,⟨(R Z694 u16 16),(R Z1795 u97 97),(R u80 Z2474 80),Z3682⟩,⟨Z1043,(R (R Z2006 u71 71) u111 111),Z2757,Z3847⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4053,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1319 82),Z2177,(R Z3093 u59 59)⟩,⟨Z548,Z1500,(R u125 Z2321 125),Z3410⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u18 Z1087 18),Z2031,(R Z2804 u114 114),Z3877⟩⟩,⟨⟨⟨(R u7 Z319 7),(R (R Z4075 u32 32) u96 96),(R u7 Z319 7),(R u7 Z319 7)⟩,(R Z1365 u59 59),(R (R Z2221 u111 111) u123 123),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z594,(R Z1549 u96 96),Z2354,Z3538⟩,⟨Z950,Z1886,Z2664,Z3787⟩,⟨(R (R Z1177 u95 95) u119 119),Z2057,(R (R Z2909 u119 119) u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1234 u96 96),Z2100,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1420 u32 32),Z2255,(R u125 Z3212 125)⟩,⟨(R u79 Z648 79),(R Z1770 u33 33),(R u63 Z2388 63),Z3596⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R (R Z2724 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4034,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1274,(R u98 Z2148 98),Z3003⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,(R Z1470 u61 61),Z2285,Z3321⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1800 34),Z2488,Z3688⟩,⟨Z1053,Z2011,Z2768,Z3858⟩⟩,⟨⟨⟨Z281,Z4059,Z281,Z281⟩,(R u82 Z1328 82),Z2192,Z3111⟩,⟨(R u79 Z555 79),Z1509,Z2330,Z3445⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z2636,Z3745⟩,⟨(R u82 Z1107 82),Z2042,Z2872,Z3882⟩⟩,⟨⟨⟨(R u80 Z394 80),Z4103,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1370,Z2227,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u80 Z609 80),(R u63 Z1568 63),Z2359,Z3553⟩,⟨Z961,Z1894,Z2678,Z3794⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2064,Z2920,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3946 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1242,(R Z2111 u97 97),Z2969⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,Z1429,Z2259,(R u63 Z3235 63)⟩,⟨(R u79 Z659 79),Z1780,(R u63 Z2399 63),Z3632⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R u125 Z2735 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1286 u81 81),(R u98 Z2157 98),(R Z3015 u114 114)⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R u125 Z1480 125),(R Z2300 u61 61),Z3327⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z1811 34),Z2525,Z3718⟩,⟨Z1065,Z2018,Z2781,Z3863⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1337,(R Z2196 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨Z562,Z1532,Z2336,Z3493⟩,⟨Z926,Z1866,(R (R Z2645 u119 119) u123 123),Z3760⟩,⟨(R u82 Z1115 82),Z2046,(R Z2883 u55 55),Z3886⟩⟩,⟨⟨⟨Z406,Z4109,Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2232,(R u125 Z3175 125)⟩,⟨Z618,(R u98 Z1735 98),Z2368,Z3574⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),Z2682,Z3803⟩,⟨Z1192,Z2074,(R (R Z2933 u59 59) u61 61),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1215,(R Z2086 u33 33),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2241,(R Z3198 u61 61)⟩,⟨Z637,Z1751,Z2375,Z3582⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R Z2699 u114 114),Z3810⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,Z1254,Z2117,(R Z2989 u50 50)⟩,⟨⟨(R Z506 u66 66),Z4136,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1443 u96 96),Z2268,(R u63 Z3266 63)⟩,⟨Z681,Z1792,(R Z2458 u16 16),Z3642⟩,⟨Z1032,(R Z1979 u55 55),Z2753,Z3841⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),Z2170,Z3087⟩,⟨⟨(R u79 Z545 79),Z4165,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u125 Z1492 125),(R u125 Z2312 125),Z3337⟩,⟨(R u80 Z816 80),(R u98 Z1829 98),Z2597,Z3725⟩,⟨Z1076,Z2026,Z2795,Z3874⟩⟩,⟨⟨⟨(R u7 Z307 7),(R (R Z4070 u32 32) u96 96),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1358,(R (R Z2217 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨(R Z588 u16 16),Z1546,Z2343,Z3506⟩,⟨(R Z938 u17 17),Z1880,Z2654,Z3774⟩,⟨(R Z1151 u55 55),Z2054,Z2904,(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R Z1229 u96 96),Z2094,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,Z2252,(R u125 Z3208 125)⟩,⟨(R u79 Z645 79),Z1765,Z2379,Z3593⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2710,Z3823⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3960,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1264,(R u34 Z2131 34),Z2994⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1455,Z2276,(R u63 Z3272 63)⟩,⟨(R Z695 u16 16),(R Z1796 u97 97),(R u80 Z2476 80),Z3683⟩,⟨(R Z1044 u17 17),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2761,Z3848⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R u82 Z1322 82),Z2179,(R Z3094 u59 59)⟩,⟨(R u79 Z550 79),Z1506,(R u125 Z2322 125),Z3437⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R u18 Z1089 18),Z2039,(R Z2805 u114 114),Z3878⟩⟩,⟨⟨⟨Z353,(R (R Z4076 u32 32) u96 96),Z353,Z353⟩,(R Z1366 u59 59),(R (R Z2222 u111 111) u123 123),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u80 Z597 80),(R Z1550 u96 96),Z2356,Z3539⟩,⟨Z951,Z1887,Z2665,Z3789⟩,⟨(R (R Z1178 u71 71) u119 119),Z2059,(R (R Z2910 u119 119) u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2102,Z2965⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1423,Z2256,(R u125 Z3213 125)⟩,⟨(R u79 Z656 79),Z1777,(R u63 Z2390 63),Z3606⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z194,(R (R Z4035 u32 32) u96 96),Z194,Z194⟩,Z1277,(R u98 Z2151 98),Z3004⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,(R Z1471 u61 61),Z2294,Z3323⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1801 34),Z2499,Z3697⟩,⟨Z1057,Z2013,(R Z2776 u50 50),Z3859⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3112⟩,⟨(R u79 Z556 79),Z1510,Z2331,Z3458⟩,⟨Z917,Z1854,(R (R Z2641 u119 119) u123 123),Z3756⟩,⟨(R u82 Z1108 82),Z2043,Z2878,Z3883⟩⟩,⟨⟨⟨(R u80 Z396 80),Z4104,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1375,Z2228,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u80 Z610 80),(R u63 Z1571 63),Z2362,Z3560⟩,⟨Z962,(R Z1899 u97 97),Z2679,Z3799⟩,⟨Z1182,Z2065,Z2921,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1245,(R Z2112 u97 97),Z2971⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1430,Z2261,(R u63 Z3236 63)⟩,⟨(R u79 Z660 79),Z1781,Z2435,Z3635⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z2736,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1288,(R u98 Z2158 98),(R Z3016 u114 114)⟩,⟨⟨(R u79 Z539 79),Z4161,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u125 Z1482 125),(R Z2302 u61 61),Z3328⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1813 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩,⟨(R Z1070 u81 81),Z2019,Z2782,Z3864⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4064,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1341,Z2198,(R (R Z3119 u123 123) u128 128)⟩,⟨Z565,Z1534,Z2338,Z3495⟩,⟨Z934,Z1867,(R (R Z2646 u119 119) u123 123),Z3762⟩,⟨(R u82 Z1120 82),Z2047,(R Z2884 u55 55),Z3895⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3177⟩,⟨Z624,(R u98 Z1736 98),Z2369,Z3575⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),Z2690,Z3805⟩,⟨Z1201,Z2076,(R (R Z2934 u59 59) u61 61),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1218,(R Z2088 u33 33),(R u125 Z2945 125)⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2242,(R Z3199 u61 61)⟩,⟨Z638,Z1752,Z2376,Z3585⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2700,Z3813⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,(R Z1256 u17 17),(R u34 Z2122 34),(R Z2990 u50 50)⟩,⟨⟨(R Z507 u66 66),Z4137,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1445 u96 96),Z2269,(R u63 Z3267 63)⟩,⟨Z690,(R Z1793 u97 97),(R Z2459 u16 16),Z3661⟩,⟨Z1038,Z1985,Z2755,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1308 18),Z2171,Z3091⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,(R u125 Z1493 125),(R u125 Z2319 125),Z3339⟩,⟨(R u80 Z818 80),(R u98 Z1836 98),Z2598,Z3733⟩,⟨(R u18 Z1081 18),Z2028,(R Z2801 u114 114),Z3875⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4073 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1363 u59 59),(R Z2218 u111 111),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R Z590 u16 16),(R Z1547 u96 96),Z2345,Z3517⟩,⟨(R Z941 u17 17),Z1881,Z2655,Z3784⟩,⟨Z1156,Z2055,(R (R Z2906 u119 119) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1232 u96 96),Z2096,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1410,Z2253,(R u125 Z3209 125)⟩,⟨(R u79 Z646 79),Z1766,Z2380,Z3594⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4019 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1265,(R u34 Z2134 34),Z2995⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1464,Z2277,Z3317⟩,⟨(R u80 Z701 80),(R Z1798 u97 97),(R u80 Z2479 80),Z3684⟩,⟨Z1051,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2762,Z3849⟩⟩,⟨⟨⟨Z262,Z4055,Z262,Z262⟩,(R u82 Z1323 82),Z2183,(R Z3095 u59 59)⟩,⟨(R u79 Z551 79),Z1507,(R Z2324 u111 111),Z3439⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u18 Z1094 18),Z2040,Z2859,Z3880⟩⟩,⟨⟨⟨(R u7 Z357 7),(R (R Z4077 u32 32) u96 96),(R u7 Z357 7),(R u7 Z357 7)⟩,(R Z1367 u59 59),Z2223,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u80 Z598 80),(R Z1552 u96 96),Z2357,Z3540⟩,⟨Z952,Z1892,(R Z2670 u50 50),Z3791⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2060,(R Z2911 u128 128),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1236,Z2103,Z2966⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1424,Z2257,Z3220⟩,⟨(R u79 Z657 79),Z1778,(R u63 Z2394 63),Z3613⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u125 Z2731 125),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4038,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1282 u81 81),(R u98 Z2152 98),Z3007⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R Z1472 u61 61),(R Z2297 u61 61),Z3324⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1802 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3703⟩,⟨Z1063,Z2015,(R Z2778 u50 50),Z3860⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u82 Z1332 82),(R Z2194 u59 59),Z3113⟩,⟨(R u79 Z557 79),Z1519,Z2332,Z3488⟩,⟨Z922,Z1855,(R (R Z2642 u119 119) u123 123),Z3758⟩,⟨(R u82 Z1109 82),Z2044,(R Z2880 u55 55),Z3884⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4105,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1381,Z2229,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z611,(R (R Z1574 u15 15) u32 32),Z2364,Z3561⟩,⟨Z963,(R Z1900 u97 97),Z2680,Z3800⟩,⟨Z1186,Z2067,Z2922,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R Z2114 u97 97),Z2972⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1436,Z2262,(R u63 Z3246 63)⟩,⟨Z669,Z1789,Z2446,Z3637⟩,⟨Z1021,Z1955,(R u125 Z2744 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1290 18),(R u98 Z2160 98),(R Z3017 u114 114)⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,(R u125 Z1483 125),(R u125 Z2308 125),Z3331⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1826 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩,⟨(R Z1071 u81 81),Z2020,Z2783,Z3866⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z4067 u32 32) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1342,Z2200,(R (R Z3120 u123 123) u128 128)⟩,⟨Z569,Z1535,Z2339,Z3496⟩,⟨Z935,Z1868,Z2647,Z3763⟩,⟨Z1129,Z2051,Z2897,Z3896⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4111,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3195⟩,⟨Z625,(R u98 Z1739 98),Z2370,Z3577⟩,⟨(R Z969 u81 81),Z1905,Z2691,Z3806⟩,⟨Z1211,Z2077,(R (R Z2935 u59 59) u61 61),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
