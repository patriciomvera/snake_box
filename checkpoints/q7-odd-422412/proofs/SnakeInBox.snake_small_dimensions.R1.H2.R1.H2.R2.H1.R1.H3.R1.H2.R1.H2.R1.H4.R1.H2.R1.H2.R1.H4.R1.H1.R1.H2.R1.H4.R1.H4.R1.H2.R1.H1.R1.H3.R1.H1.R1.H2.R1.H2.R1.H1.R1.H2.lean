import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288719377) (lf 119311441666201) (lf 1523770)) (node (lf 5570224147) (lf 3825655833) (lf 15638003880) (lf 5570224147)) (node (lf 6107389979) (lf 127008023044231) (lf 3211543) (lf 6107389979)) (node (lf 1035923583082487942) (lf 14027448521) (lf 3309933) (lf 1035923583082487942))) (node (node (lf 891803995751907463) (lf 102816619602099) (lf 120410617757850) (lf 891803995751907463)) (node (lf 117108525670547) (lf 1414162721943142426) (lf 130307900154029) (lf 117108525670547)) (node (lf 103914386186389) (lf 50033081294923) (lf 3309861) (lf 103914386186389)) (node (lf 15637749897) (lf 133605361361107) (lf 3416479) (lf 15637749897))) (node (node (lf 13624254603) (lf 4094107701) (lf 778331) (lf 13624254603)) (node (lf 100615582834835) (lf 499765) (lf 958579) (lf 100615582834835)) (node (lf 1288081172622163990) (lf 1053955576194228362) (lf 3522875) (lf 1288081172622163990)) (node (lf 129204361715851) (lf 14832804051) (lf 119856431841296) (lf 129204361715851))) (node (node (lf 385031) (lf 1396146674501828630) (lf 1612345848116297798) (lf 385031)) (node (lf 119307280490633) (lf 1679561) (lf 3129438) (lf 119307280490633)) (node (lf 56628003282983) (lf 15906611405) (lf 3424599) (lf 56628003282983)) (node (lf 15906250925) (lf 119311441748119) (lf 126454307012636) (lf 15906250925)))) (node (node (node (lf 9799024774) (lf 97318524493969) (lf 51133398278219) (lf 1687630)) (node (lf 12013707411) (lf 466985) (lf 1630362445917470762) (lf 12013707411)) (node (lf 102814874558603) (lf 1646665) (lf 3375389) (lf 102814874558603)) (node (lf 3288670217) (lf 14027399313) (lf 3424627) (lf 3288670217))) (node (node (lf 92919001325703) (lf 133603213615283) (lf 6241869853) (lf 92919001325703)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 1990771) (lf 954862087519248530)) (node (lf 121508719730837) (lf 12175256455500821782538) (lf 3522863) (lf 121508719730837)) (node (lf 58827831877675) (lf 120410953375891) (lf 3408255) (lf 58827831877675))) (node (node (lf 86321394720907) (lf 12685058227) (lf 1810641) (lf 86321394720907)) (node (lf 118209782161559) (lf 103916399665309) (lf 16443654324) (lf 118209782161559)) (node (lf 270361) (lf 5436448843) (lf 3440961) (lf 270361)) (node (lf 1053944578930204810) (lf 16443449557) (lf 133050571571216) (lf 1053944578930204810))) (node (node (lf 9961593105863934033926) (lf 101717107859607) (lf 128108608413863) (lf 9961593105863934033926)) (node (lf 7969822190145161576596) (lf 1630279) (lf 3227907) (lf 7969822190145161576596)) (node (lf 56628540137479) (lf 1695823) (lf 3391835) (lf 56628540137479)) (node (lf 1433647) (lf 118761685926038) (lf 113261375242286) (lf 1433647)))) (node (node (node (lf 319495) (lf 97318323159184) (lf 12765570287405265141786) (lf 1785946)) (node (lf 14161207443) (lf 101717040857256) (lf 129207851638955) (lf 14161207443)) (node (lf 120409073868939) (lf 15638012103) (lf 3408159) (lf 120409073868939)) (node (lf 12416524455) (lf 63228026216531) (lf 3424633) (lf 12416524455))) (node (node (lf 110512261243017) (lf 133602945163411) (lf 14832853149) (lf 110512261243017)) (node (lf 5838675991) (lf 102816283967642) (lf 1666395090623021106) (lf 5838675991)) (node (lf 8117414157133615939732) (lf 113813212455051) (lf 3309875) (lf 8117414157133615939732)) (node (lf 10994736874783114616842) (lf 981902380739747986) (lf 3539327) (lf 10994736874783114616842))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 1712289) (lf 918828892453707914)) (node (lf 963853893275631750) (lf 103916332482716) (lf 206715971371064) (lf 963853893275631750)) (node (lf 10805813393) (lf 7315496973) (lf 3227973) (lf 10805813393)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 117657945423896) (lf 7315267629))) (node (node (lf 936836693155217544) (lf 101167352037526) (lf 1044962122311188646) (lf 936836693155217544)) (node (lf 1269787) (lf 118211393167559) (lf 3326211) (lf 1269787)) (node (lf 127005338443943) (lf 114363102478534) (lf 3244381) (lf 127005338443943)) (node (lf 1360113478899417126) (lf 1777753) (lf 117659958689846) (lf 1360113478899417126)))) (node (node (node (lf 13355786375) (lf 63225610002451) (lf 120410684874907) (lf 133056611369066)) (node (lf 7748434236364146507923) (lf 33539064487963) (lf 129207784521898) (lf 7748434236364146507923)) (node (lf 981886983751221386) (lf 15638143177) (lf 3178789) (lf 981886983751221386)) (node (lf 11879653513) (lf 12470512453668838203410) (lf 3187075) (lf 11879653513))) (node (node (lf 221195) (lf 1089973376486105234) (lf 14832738461) (lf 221195)) (node (lf 3691175943) (lf 4094124061) (lf 134156727894194) (lf 3691175943)) (node (lf 2214813719) (lf 120410416439435) (lf 3359035) (lf 2214813719)) (node (lf 129204361732267) (lf 5973385299) (lf 100065222246416) (lf 129204361732267))) (node (node (lf 5301985297) (lf 9002857885867424759956) (lf 133606435250403) (lf 5301985297)) (node (lf 1253401) (lf 175925887434784) (lf 208914994790492) (lf 1253401)) (node (lf 1482921) (lf 13758980237) (lf 3490127) (lf 1482921)) (node (lf 12684992683) (lf 12617996333166656897046) (lf 100066027552796) (lf 12684992683))) (node (node (lf 1204243) (lf 3825655849) (lf 7047274537) (lf 1204243)) (node (lf 3959644179) (lf 118210990497927) (lf 3547567) (lf 3959644179)) (node (lf 127005875364007) (lf 13893189830) (lf 3457383) (lf 127005875364007)) (node (lf 11745444006) (lf 14564384981) (lf 113262180548666) (lf 11745444006))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 14564368537) (lf 133053390143546)) (node (lf 3422773267) (lf 3825639449) (lf 1925227) (lf 3422773267)) (node (lf 85232590957988797898440714) (lf 963883583378350214) (lf 3375385) (lf 85232590957988797898440714)) (node (lf 1035927981128999046) (lf 114912858284177) (lf 3285391) (lf 1035927981128999046))) (node (node (lf 84122371432583) (lf 100617462112403) (lf 1810525) (lf 84122371432583)) (node (lf 99516339658901) (lf 103916399648939) (lf 15906717900) (lf 99516339658901)) (node (lf 121506572230797) (lf 58829979639883) (lf 3162407) (lf 121506572230797)) (node (lf 8560118009301034123400) (lf 120410819158163) (lf 3539325) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 7852204085) (lf 778327) (lf 11476885643)) (node (lf 118207768879251) (lf 4094009373) (lf 958549) (lf 118207768879251)) (node (lf 1318945) (lf 1053962173263995018) (lf 3350935) (lf 1318945)) (node (lf 129205167022219) (lf 16443416787) (lf 126453501706256) (lf 129205167022219))) (node (node (lf 647175) (lf 1396146674501730326) (lf 1612345848116297766) (lf 647175)) (node (lf 119309428007049) (lf 1745097) (lf 3162371) (lf 119309428007049)) (node (lf 56628540153895) (lf 14832738445) (lf 3490135) (lf 56628540153895)) (node (lf 12684992653) (lf 119311441649815) (lf 128653330300956) (lf 12684992653)))) (node (node (node (lf 1105927) (lf 97318457409704) (lf 12765570287955625001034) (lf 119861129461846)) (node (lf 14161191059) (lf 466969) (lf 1630362445917274154) (lf 14161191059)) (node (lf 120407060603019) (lf 5973286983) (lf 3391773) (lf 120407060603019)) (node (lf 3825541129) (lf 941365585509941392) (lf 3506547) (lf 3825541129))) (node (node (lf 110511187370119) (lf 133602810945683) (lf 12839352759550854397980) (lf 110511187370119)) (node (lf 1237015) (lf 103366643826858) (lf 1666395641519816786) (lf 1237015)) (node (lf 121508719730829) (lf 12175328513094859710474) (lf 3211569) (lf 121508719730829)) (node (lf 58827831894059) (lf 133605092909203) (lf 3441023) (lf 58827831894059))) (node (node (lf 112709673787531) (lf 12148170901) (lf 1810593) (lf 112709673787531)) (node (lf 118209782145171) (lf 103916399599773) (lf 16443408564) (lf 118209782145171)) (node (lf 270353) (lf 7315497035) (lf 3522881) (lf 270353)) (node (lf 1417261) (lf 16443482325) (lf 100065759117336) (lf 1417261))) (node (node (lf 82209907429036952849055752) (lf 100617327796375) (lf 127008828350631) (lf 82209907429036952849055752)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 3260675) (lf 7969822186296669536392)) (node (lf 10847144912192706764806) (lf 5302214727) (lf 3440987) (lf 10847144912192706764806)) (node (lf 3288719403) (lf 972895731106496662) (lf 1425454) (lf 3288719403)))) (node (node (node (lf 581639) (lf 1466419) (lf 121510733439179) (lf 133055537627226)) (node (lf 12013756563) (lf 101716906541208) (lf 129758144512202) (lf 12013756563)) (node (lf 981870491076804746) (lf 13490512009) (lf 3440927) (lf 981870491076804746)) (node (lf 11342766217) (lf 50033618214931) (lf 3449251) (lf 11342766217))) (node (node (lf 900812294115631238) (lf 133603213598867) (lf 121510733455517) (lf 900812294115631238)) (node (lf 47832447000599) (lf 1548349) (lf 134706483716307) (lf 47832447000599)) (node (lf 8117414157133615939724) (lf 129207314784459) (lf 3359031) (lf 8117414157133615939724)) (node (lf 10994736881380184383498) (lf 1089988771796639890) (lf 83572547584016) (lf 10994736881380184383498))) (node (node (lf 139271) (lf 16443187381) (lf 120960776274080) (lf 139271)) (node (lf 963870386017198226) (lf 103915929829532) (lf 206715166064696) (lf 963870386017198226)) (node (lf 10805780625) (lf 14027432139) (lf 3293509) (lf 10805780625)) (node (lf 7315365933) (lf 1761367) (lf 119856968712216) (lf 7315365933))) (node (node (lf 936845490254913676) (lf 100617260679318) (lf 127558852591782) (lf 936845490254913676)) (node (lf 3959660571) (lf 127007486189767) (lf 3449251) (lf 3959660571)) (node (lf 100616656707719) (lf 114363102478534) (lf 3318163) (lf 100616656707719)) (node (lf 96768768688294) (lf 5973401685) (lf 119858981978166) (lf 96768768688294)))) (node (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 120960977617098) (lf 1982578)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 1941613) (lf 86321931657363)) (node (lf 1286173) (lf 15638012041) (lf 3195173) (lf 1286173)) (node (lf 15637815465) (lf 120410953392339) (lf 3219847) (lf 15637815465))) (node (node (lf 352267) (lf 1482805) (lf 995415378645057692) (lf 352267)) (node (lf 5838659591) (lf 499771) (lf 134156727763122) (lf 5838659591)) (node (lf 270363) (lf 129206509461643) (lf 3391803) (lf 270363)) (node (lf 129205167038635) (lf 6241820755) (lf 102264245534736) (lf 129205167038635))) (node (node (lf 385035) (lf 1499191) (lf 15705358563) (lf 385035)) (node (lf 84628054252200188107210772) (lf 175925887369248) (lf 208914994790460) (lf 84628054252200188107210772)) (node (lf 1482925) (lf 14832771277) (lf 3342675) (lf 1482925)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 102265050841116) (lf 15906218155))) (node (node (lf 1543675923) (lf 3825655833) (lf 15638249672) (lf 1543675923)) (node (lf 6107127827) (lf 127008023109831) (lf 3383707) (lf 6107127827)) (node (lf 127005338427527) (lf 1712209) (lf 3391851) (lf 127005338427527)) (node (lf 1450033) (lf 119311441764505) (lf 119859250413626) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 11215841098488869093392) (lf 14564270233) (lf 119860592590926)) (node (lf 5570256915) (lf 466997) (lf 58830516477995) (lf 5570256915)) (node (lf 102814874558611) (lf 1035941177416278150) (lf 3490073) (lf 102814874558611)) (node (lf 3825541159) (lf 14027448465) (lf 3482023) (lf 3825541159))) (node (node (lf 92918464454791) (lf 133602945179827) (lf 6241869909) (lf 92918464454791)) (node (lf 117108525703317) (lf 103916399583387) (lf 15906717868) (lf 117108525703317)) (node (lf 121508719730843) (lf 50033081278475) (lf 3244331) (lf 121508719730843)) (node (lf 1400875) (lf 133604958691475) (lf 3359103) (lf 1400875))) (node (node (lf 13624369291) (lf 4094074901) (lf 778319) (lf 13624369291)) (node (lf 100615582834823) (lf 499757) (lf 958517) (lf 100615582834823)) (node (lf 2214830105) (lf 1053962173398212746) (lf 3375425) (lf 2214830105)) (node (lf 837765199746654346) (lf 14295916693) (lf 128652524994576) (lf 837765199746654346))) (node (node (lf 5301985287) (lf 1396146124410372118) (lf 1612345298024710182) (lf 5301985287)) (node (lf 6789122479188201341064) (lf 1745101) (lf 3187075) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 15906480269) (lf 3539287) (lf 56628540203047)) (node (lf 15906349229) (lf 118211661586583) (lf 1277980) (lf 15906349229)))) (node (node (node (lf 73735) (lf 97318457409680) (lf 12765570287955625000986) (lf 1753174)) (node (lf 10403111059) (lf 101717107974297) (lf 1630361895557480490) (lf 10403111059)) (node (lf 120409073885339) (lf 14027399367) (lf 3522845) (lf 120409073885339)) (node (lf 7046897705) (lf 1728595) (lf 3252619) (lf 7046897705))) (node (node (lf 92919001391241) (lf 102816619585683) (lf 14832853205) (lf 92919001391241)) (node (lf 1677910035) (lf 103366643826842) (lf 1666395641519816754) (lf 1677910035)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 3162419) (lf 6936696433977169445004)) (node (lf 58827026554891) (lf 133605361344659) (lf 3473791) (lf 58827026554891))) (node (node (lf 112710479126669) (lf 16443154611) (lf 1777873) (lf 112710479126669)) (node (lf 118209782145159) (lf 103916332548268) (lf 7852466233) (lf 118209782145159)) (node (lf 88521223381137) (lf 5167996941) (lf 3547567) (lf 88521223381137)) (node (lf 3288703019) (lf 14832803989) (lf 102264782405656) (lf 3288703019))) (node (node (lf 114908697043081) (lf 101167352135846) (lf 127558852821190) (lf 114908697043081)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 3285391) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 3490139) (lf 100617059377319)) (node (lf 3288719399) (lf 118761685827734) (lf 102266795671606) (lf 3288719399)))) (node (node (node (lf 10134560903) (lf 63225878454323) (lf 121510733439131) (lf 1884262)) (node (lf 14161240211) (lf 1531963) (lf 129758144512170) (lf 14161240211)) (node (lf 981886983818403986) (lf 14564335817) (lf 3490079) (lf 981886983818403986)) (node (lf 15637749927) (lf 63227757748243) (lf 3506553) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 837769598330101906) (lf 121510733389981) (lf 900812294652502150)) (node (lf 3691175955) (lf 4094124085) (lf 133605898215603) (lf 3691175955)) (node (lf 8117414155484147122316) (lf 120410282221707) (lf 3424567) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 85771570872336) (lf 102816082665643))) (node (node (lf 385041) (lf 12685058197) (lf 1859683) (lf 385041)) (node (lf 963870386017198214) (lf 4094107681) (lf 7852630109) (lf 963870386017198214)) (node (lf 160532187676712) (lf 14832738507) (lf 3244363) (lf 160532187676712)) (node (lf 7315234829) (lf 48934106587159) (lf 126454038577176) (lf 7315234829))) (node (node (lf 936845490254913672) (lf 1515577) (lf 127008761233574) (lf 936845490254913672)) (node (lf 6107144219) (lf 113812943986823) (lf 3482023) (lf 6107144219)) (node (lf 127005875314855) (lf 13960339658) (lf 3514795) (lf 127005875314855)) (node (lf 11812593834) (lf 5973401673) (lf 128655075131446) (lf 11812593834)))) (node (node (node (lf 13355901063) (lf 11289920813158069854226) (lf 120960977617050) (lf 13355901063)) (node (lf 99516071190675) (lf 1414163272303001626) (lf 7315742765) (lf 99516071190675)) (node (lf 85837127663781805736280084) (lf 8560262142083443769480) (lf 3227941) (lf 85837127663781805736280084)) (node (lf 12416524425) (lf 133605092925651) (lf 3375485) (lf 12416524425))) (node (node (lf 614411) (lf 3825639475) (lf 6376087639) (lf 614411)) (node (lf 5838921751) (lf 4094124061) (lf 133605831098546) (lf 5838921751)) (node (lf 270359) (lf 129207314768011) (lf 3440955) (lf 270359)) (node (lf 102816082649227) (lf 7852433429) (lf 113259361976336) (lf 102816082649227))) (node (node (lf 647179) (lf 31339772796951) (lf 16242229475) (lf 647179)) (node (lf 84628054252200188107210760) (lf 175925618933792) (lf 208914994659388) (lf 84628054252200188107210760)) (node (lf 12081004712) (lf 15906513101) (lf 3359063) (lf 12081004712)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 113260167282716) (lf 12685025453))) (node (node (lf 1812111379) (lf 466999) (lf 15638249640) (lf 1812111379)) (node (lf 3959644171) (lf 118211393151111) (lf 3244303) (lf 3959644171)) (node (lf 127005875298439) (lf 14027448525) (lf 3457387) (lf 127005875298439)) (node (lf 3288719405) (lf 14564384969) (lf 126456320278586) (lf 3288719405))))) (node (node (node (node (lf 1204363) (lf 97318524526737) (lf 1794139) (lf 128656685744206)) (node (lf 10403094675) (lf 3825541145) (lf 1630362445917470794) (lf 10403094675)) (node (lf 120407060603027) (lf 1035945575462789254) (lf 3244315) (lf 120407060603027)) (node (lf 3825606697) (lf 14027432081) (lf 3391859) (lf 3825606697))) (node (node (lf 110510650499207) (lf 102816485367955) (lf 6241869901) (lf 110510650499207)) (node (lf 954862087250813074) (lf 102816351084699) (lf 15906472108) (lf 954862087250813074)) (node (lf 121506572181645) (lf 58829979607051) (lf 3309867) (lf 121506572181645)) (node (lf 58827026571307) (lf 133605361377491) (lf 3383707) (lf 58827026571307))) (node (node (lf 13624500363) (lf 12416622771) (lf 1810649) (lf 13624500363)) (node (lf 118207768879239) (lf 499741) (lf 134706483601589) (lf 118207768879239)) (node (lf 270365) (lf 1679437) (lf 3408193) (lf 270365)) (node (lf 1053937981860438154) (lf 14832836821) (lf 1179664) (lf 1053937981860438154))) (node (node (lf 647215) (lf 101717107957911) (lf 128108608643271) (lf 647215)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 3195139) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 3359067) (lf 56628003266567)) (node (lf 15906218125) (lf 118761685926086) (lf 133051376877596) (lf 15906218125)))) (node (node (node (lf 188423) (lf 97318457376912) (lf 12765570287955624935450) (lf 128657491050586)) (node (lf 12013723795) (lf 101717107875993) (lf 130307900137643) (lf 12013723795)) (node (lf 120409073868947) (lf 14564270279) (lf 3359007) (lf 120409073868947)) (node (lf 11879653543) (lf 50033618231379) (lf 3375481) (lf 11879653543))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 14832853197) (lf 110511187435657)) (node (lf 3691192343) (lf 103366643761306) (lf 1666395641519685682) (lf 3691192343)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 3277107) (lf 8117288054694580748428)) (node (lf 58827831861259) (lf 1089990970954121427) (lf 3506559) (lf 58827831861259))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 1777825) (lf 918828891648401546)) (node (lf 819738705199775878) (lf 103916332548252) (lf 206715971502168) (lf 819738705199775878)) (node (lf 10805813401) (lf 7315628109) (lf 3178821) (lf 10805813401)) (node (lf 4094042157) (lf 16443416725) (lf 113259898847256) (lf 4094042157))) (node (node (lf 114910844559497) (lf 101167352135830) (lf 127558852821158) (lf 114910844559497)) (node (lf 7969822190145161560200) (lf 47834057990151) (lf 3293443) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 114912858300615) (lf 3539291) (lf 96218610196615)) (node (lf 3154468903) (lf 118211594469526) (lf 113261912113206) (lf 3154468903)))) (node (node (node (lf 11208302727) (lf 63225878470707) (lf 121510733373595) (lf 1917034)) (node (lf 14161436819) (lf 33539064487979) (lf 129758144315562) (lf 14161436819)) (node (lf 981886983818403978) (lf 15638077641) (lf 3522847) (lf 981886983818403978)) (node (lf 12416589993) (lf 12470512451469814947858) (lf 3539321) (lf 12416589993))) (node (node (lf 1138699) (lf 1089971177462849682) (lf 14832803997) (lf 1138699)) (node (lf 5838659603) (lf 4094124077) (lf 134156727894226) (lf 5838659603)) (node (lf 8117414157133615890572) (lf 129207314800843) (lf 3522871) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 1089990970954113170) (lf 95667175669776) (lf 96218878664843))) (node (node (lf 647185) (lf 16443220149) (lf 63229100089443) (lf 647185)) (node (lf 963870385950048390) (lf 175925887434800) (lf 7852630077) (lf 963870385950048390)) (node (lf 1417385) (lf 15906480331) (lf 3342667) (lf 1417385)) (node (lf 11879686315) (lf 12617996333166656897094) (lf 1245208) (lf 11879686315))) (node (node (lf 7674638256168252833928) (lf 3825655861) (lf 7047274569) (lf 7674638256168252833928)) (node (lf 50031738724379) (lf 127008023060679) (lf 3514795) (lf 50031738724379)) (node (lf 100617059360903) (lf 13960339654) (lf 3424615) (lf 100617059360903)) (node (lf 11812593830) (lf 5973401625) (lf 1490998) (lf 11812593830)))) (node (node (node (lf 13356032135) (lf 11289920815357093109778) (lf 120960977551514) (lf 13356032135)) (node (lf 99516339626131) (lf 1414163272302936090) (lf 1639370194860736556) (lf 99516339626131)) (node (lf 85837127663781805736280076) (lf 1663051) (lf 3260709) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 118211795902611) (lf 3391869) (lf 15637881001))) (node (node (lf 10403029131) (lf 4094074931) (lf 6376087631) (lf 10403029131)) (node (lf 84023517546404981246148614) (lf 4094074909) (lf 2007157) (lf 84023517546404981246148614)) (node (lf 221207) (lf 981897982156300426) (lf 3506491) (lf 221207)) (node (lf 129205167055019) (lf 14564368595) (lf 117657408552976) (lf 129205167055019))) (node (node (lf 5301985291) (lf 1396146674501828646) (lf 16242262243) (lf 5301985291)) (node (lf 101715094462601) (lf 178126521466952) (lf 208914457788476) (lf 101715094462601)) (node (lf 1368103) (lf 14027432077) (lf 3408215) (lf 1368103)) (node (lf 11879686285) (lf 119311441748167) (lf 119857237147676) (lf 11879686285))) (node (node (lf 3422740499) (lf 3825655849) (lf 128108541313192) (lf 3422740499)) (node (lf 6107127819) (lf 127007486173319) (lf 3490065) (lf 6107127819)) (node (lf 819750800968704134) (lf 114912858316945) (lf 3244397) (lf 819750800968704134)) (node (lf 3288719401) (lf 14564384921) (lf 128655343566906) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a30ec3a707cd 0xc341ba461f862a 0x169c287462186f2 0x504311c5450a1f) (w 0x189e2d385448c4b 0xdd2314c1010281 0x13e42a5462b86fe 0xab2316c2dd0a97)) (q (w 0x164c2c8462f81e2 0x116423645498a92 0x18c620082e68b23 0x13ee27d85a509c1) (w 0x148229cc5a70a71 0xb7c0aa85530ae6 0x134427d858e8aa7 0x13d627a85788c67))) (q (q (w 0xcdc20d446588ca 0x18d60ca84808af3 0x187a31bc3a70835 0x18e61bb861f86a6) (w 0xb9a31dc35306ed 0x9ba1c1c37f0706 0x9ca31ec0c10462 0x8c425e863f88d6)) (q (w 0x165627b85948c83 0x13fa28bc4f90a2d 0x6fc0fc44ff8aea 0xaaa322c1770c87) (w 0x16bc2704647845e 0x192e28a84f70c93 0x177a326c2b90bc9 0x9ba327c2d90572)))) (q (q (q (w 0x31c1f646518156 0x18e631c83788ca7 0x9b232ac33906f1 0x195e0ba8473033e) (w 0x2232cc17b08e5 0xe141bb465b8466 0x14642cc852c8cbb 0x97a10ec155043a)) (q (w 0xaec16b452d84fa 0x198612984ca8cbf 0xfb2331c0170069 0x18ba332c30d062a) (w 0x14e42a2462f8566 0x15c42c685508ccf 0x11ba215c42b05be 0x15d42ac455182f2))) (q (q (w 0x13ce27985348ab3 0x14d62cf85a10a8d 0x15c6083810b0011 0x14fa2b3c5a70acd) (w 0x168429d453f89ee 0x15b2335c5110cd3 0x15c42fd453f8a7e 0x41408480088ae3)) (q (w 0x16722b8c5710cdb 0xe04173466f8ace 0x19ce17d83708ce3 0x1382338c42f0ce1) (w 0xfec31845ab8b56 0x45c00381148c63 0x45e1be82e6822b 0x1342299c5a70a65))))) (q (q (q (q (w 0x152426845958b2a 0x14ce29985448a93 0x144c2b0c5930ac1 0x169c2ae467587b6) (w 0x13cc289455d8b1e 0x14a627c85288a27 0x7d22cac5950ac5 0x5e413941b7836e)) (q (w 0x19de2d0859e8b4f 0x14ba27bc4f70a29 0x13b628f821f09da 0xaaa28ac1bd03f1) (w 0x19e6156851f8086 0x125233dc1bf092d 0x5e40fb467d88b2 0x1a062d085688cff))) (q (q (w 0x116425e46838abe 0x1a1e19c841a8d0b 0x1692344c17903f1 0x169627082db0c4e) (w 0x92c0544627858e 0xe7e1cf83e88d17 0x15d42d7468d87f6 0x7640f284968b5f)) (q (w 0x1a4617f83768d1f 0x1a4e15e81ab053d 0x162234ac1fb03ed 0x1a5e29e85898b26) (w 0xa4234cc2fd06ed 0xb6234dc15702b6 0xb1c29ac4dd0a6a 0x134e2c784d28d3b)))) (q (q (q (w 0x1a7e123824f0559 0xa72350c1b503e9 0x138a351c2d90cce 0x428c86a58b32) (w 0x69c0d686a782aa 0x161e2d08586834f 0x138e27284e30001 0xdda272c30d060d)) (q (w 0x130425746a9803a 0xde427283748d57 0x7260eb81c889cb 0x1502356c0470561) (w 0x14e42ce44f989f2 0x150619d83788a73 0x1abe02180450931 0x7d2358c33706f1))) (q (q (w 0x43c20e46b3837e 0x15f62c2857c8d6b 0x7642c2c1dd03e9 0x1ae60c781f48d6f) (w 0x15ea35dc2170539 0x13e414d457b8b42 0x19c621686708d7b 0x171a35fc3370841)) (q (w 0x1b062f582018402 0xdda361c45106ed 0xfe417346c585e6 0x1b1e1f783e905e2) (w 0x1b261fe82f107d9 0x15da365c3a70841 0xbec1bc45778b26 0x1b36217841e8b27)))))) (q (q (q (q (q (w 0x106a367c42f05cd 0x7c1f746d1885e 0xf1c17346d38036 0x1b5e02181f48dab) (w 0xfb236cc15b0421 0xff417346db87f2 0x55c14946dd87f2 0x1b861e082e68dbf)) (q (w 0x1342371c42d0d9d 0x55c10646e587ee 0x104c1b9420d841e 0xdbc1f3420f87ce) (w 0xdce022837486df 0x60208bc381022d 0x1ba613786e78322 0x1a942a746eb84e6))) (q (q (w 0x9ca16fc2df0002 0x8bc158454f845e 0x1bb61d383e88d4b 0x12da329c6310ca5) (w 0xe8420e86ef8796 0x1bce19b83708de3 0x1b02276c4ed02a9 0x154a37ac1fb03ea)) (q (w 0xa241de835103aa 0x47c26e84df050a 0x14242ce82d9023a 0xd5420e43bd8a8a) (w 0x2c40a045098842 0x8bc25e46f78886 0x1bee235845c8df3 0x1442111c22304dd)))) (q (q (q (w 0x130431946fd8b42 0x1c0634085a88dff 0xb7a381c4e10816 0xef2190c321064a) (w 0xc960a382c701ea 0xef618b830d08e5 0x107420d80450681 0x1c1e16382d88e0b)) (q (w 0xd22a4c54905b1 0x15a2384c0190626 0xe3c16f45698dfa 0x100c173438f8726) (w 0x95c15546fd880a 0x3cc0a0470b849a 0x1c3e17d83ee8e1b 0x138235cc6b903f1))) (q (q (w 0x150c2ab47118b52 0xcae000832b09e2 0x982389c22f0971 0x19d40a047158a26) (w 0x70c3524675817a 0x13842d785628e2f 0x192c31445af87b6 0x5cc14782708c97)) (q (w 0x167c2d085a88e33 0x136626c859f89c2 0x158a2d4c5ad09c1 0x2f42d745638aea) (w 0x16be0e1865a8b5b 0x138415084f90b61 0x1c6e2d087108543 0x16c429bc54d0a6d))))) (q (q (q (q (w 0xfa238ec4e104c2 0x114a38fc3e7003a 0x14dc132472182a6 0x1c7c18283e68e47) (w 0x7c00e82708e4b 0x9bc00d81808e4f 0xd741ba472984da 0x1cb605e81408e57)) (q (w 0x9ca397c09104dd 0x5d42374731803a 0x11bc00f83028e67 0x11d239bc46d0e6b) (w 0x18d423a473985fe 0x1c6c29d463588da 0xab238dc29f0a77 0xcec1ba473b84ae))) (q (q (w 0x1b4619986d08e7b 0x137223fc19508fd 0x404207473f897e 0x12f412684ca8e83) (w 0x15d42b64743896e 0x1d1608884208adb 0x1c923a3c0bd04c1 0x11c19f474987f2)) (q (w 0xa723a5c4950926 0x1c04206453b8a76 0xbec1f3470189c2 0x64e0c986628e9b) (w 0x1a32331c0890d15 0x1104314468b8186 0x1a3606287188c53 0x2277c4ef0001)))) (q (q (q (w 0x139c00044f189e2 0x13a6274800089cf 0x552000c4eb0001 0x146c0aa44eb8a32) (w 0x146e28e81548a33 0x13820aac52102a9 0x168428544e18b62 0x14162ba85048a17)) (q (w 0x148a286c54d0a19 0x166c273451d8b32 0x14662cd851889cf 0x146a274c58d09d1) (w 0x160c000451b8b1a 0x13be2b984ee8003 0x1cb2278c54309e1 0x110c2d645218886))) (q (q (w 0x104409f83dc8a47 0x1c442d586810ac2 0x16dc02b85e88a87 0x11dc23c85528a9b) (w 0x1404886ea88f3 0xab40ec81c68ae7 0x1c04a85758562 0x163627d85448b07)) (q (w 0xf62298c4ef0a61 0xdd2268c4d10aba 0xf043774599865a 0x12e41e184bc8b37) (w 0x16861aa83748787 0x156a2d6c58d05b9 0xe3425d455b89e2 0x192427b81408b63))))))) (q (q (q (q (q (q (w 0x17a62a582d88b6f 0xb62059c0b309a1 0x76c25344d18b1a 0x124c377c4990b1b) (w 0x194610986508e33 0xcaa059c2810165 0xcdc38c472d8696 0x1d3e1c683e88e33)) (q (w 0x1d4607a84290819 0x15aa2b9c0970ae5 0x21c053456b8b12 0x1c0a3a9c1370266) (w 0x2441da47038646 0x127a3aac3ed07ce 0x11643a1457f8afe 0x1d6622c84928eaf))) (q (q (w 0x107a3adc2f707d9 0xf9a3aec10b067a 0xc44237475f85ee 0x95c265476188ea) (w 0x1d641aa874a8ec7 0xc041f6476588b2 0xabc12482368ecf 0xbe41f647698562)) (q (w 0x1db608482ae8ed7 0xeca3b7c54505b9 0x1b443b8c41f012a 0x1dce172842f0666) (w 0xc823bac2bb0b49 0x10a419243218176 0x160e04b8582864b 0xbdc3aa47778766)))) (q (q (q (w 0x8bc33c477985c6 0x1df6117826c8ef7 0x10ce21a843305cd 0x124c24c83610b19) (w 0x146c29281b0886b 0x121e26a84868363 0x11bc236801f02fd 0x9c4123823889ab)) (q (w 0xefc30f452584e6 0x128402181c48b1b 0x1d9a30fc4930932 0xc3c39b477f819a) (w 0x1dc420d473788da 0x1e0615d82d88ee3 0x12aa3c1c1070839 0x9ca255c5ab0b12))) (q (q (w 0x3b23c2c0cb045a 0x6ec1554787805a 0xeb425e4789845e 0x1e3605781408f17) (w 0xab23c7c35b05cd 0xcdc1ba4791845e 0x1e5617d846c8f27 0x1dc23cbc3bf0af1)) (q (w 0x76c0e24799865a 0x81428c852a8f37 0x14661728798840b 0xdc2295c3c70f2d) (w 0x130426e479785e6 0x1e7e1c683ee8f3b 0x1b523d0c23d0439 0x15b420747a386aa))))) (q (q (q (q (w 0x32c1f447a58c92 0xcbc31547a78756 0xdc61ef83708c57 0x1b823d4c2330561) (w 0x14bc10d46e186aa 0x11540d2848c8437 0x1eb610984b08f57 0x1ce23d7c2ff06f1)) (q (w 0xeb43c1473982fa 0x5f417f84728f63 0x1ed61df83b48f67 0x1d323dbc2fb0a81) (w 0x1ee617d83ed0122 0x1eee23683190c69 0xb9a2c5c5630b15 0xbd41bb47bd86ba))) (q (q (w 0x1f061c883d88f7f 0x15223e1c39107ad 0x196c15645498982 0x102c34183dc8f8b) (w 0x14fe29f829e8f8f 0xf9a3e4c2f10c39 0x84c13647cb85e2 0xdc61b8841a8f9b)) (q (w 0xb9a3e7c53704c5 0xd6402745a18b42 0x1f4e22c86348fa3 0x1f56265815b094d) (w 0x6c3ebc0910011 0x7dc0bd845a8fb3 0xbf41f647db837e 0x1f7e0de82ae8fbb)))) (q (q (q (w 0x17623f0c3ff07d9 0x6fc15847e3858e 0x1f9e22c84988fcb 0x1fa614282c105b1) (w 0xb0416c824309b9 0x7f40ff84ea8487 0x10e421b82e68fd7 0xad414182d88fdb)) (q (w 0x7f40ff8154856b 0xabc12482b08fdf 0xf241df84b68fe3 0x1fd602b85ee8fe7) (w 0xec23fbc4590fe5 0x60c0fc47f9877e 0x7c0fc47fb8d72 0x1b3e1e386ce8ffb))) (q (q (w 0x7260fb81c903f1 0x1ffe20f80950835 0x11ba400c34306e9 0xd4c1a1480382e2) (w 0x104434183d6900b 0x12541ab833e8d07 0x8cc15648078932 0x202e08281309013)) (q (w 0x1c403981990e11 0x27e04f880a901b 0x202e0998087026d 0x1bbe3ac84590ddd) (w 0x1fdc39b831905cd 0x24c155473788b2 0x78c027480f855e 0xb9a408c12f0262)))))) (q (q (q (q (q (w 0x57c23a481385e6 0xf7e1ef8638902b 0xfb22aac51b0aa9 0x107240bc3e70fb2) (w 0xb4a1e3c2e7078e 0x2240cc1dd0492 0xf043c7481b811e 0xdd41868421083e)) (q (w 0x93411a478f86f2 0xdda40ec4bd096e 0x207e1bc8805900a 0x16361bb858d07d9) (w 0xfbc1f4830f0609 0x12f2411c3a91043 0x93425e4825874e 0x12f2126c3a7096e))) (q (q (w 0x9361d3824d046a 0xf1a413c1bd0ed1 0x7ec0fa43c78a12 0x5dc0e4482985ba) (w 0x20b60bc82709057 0xdd417d80470ff5 0x6540bf482f86ee 0x124a0bfc46d08ea)) (q (w 0x11ca3cdc4990f36 0xbec23a48318632 0x64411c826e9067 0x606292818102b2) (w 0x5860b381610d4d 0x12ba0b3c217095d 0x14a40f844af8b0e 0x164c2c6870e906b)))) (q (q (q (w 0xefc1ef458d85f6 0x1c3e0f284a687bf 0xf1a41bc2130d55 0xf1e1f783e905ee) (w 0x1d141d983c1083d 0x20ee00f82709073 0x12ea41ec3c10765 0xbcc418483f8122)) (q (w 0x210e1c283749083 0xd5e24a83570931 0x211603380550b79 0x1b32423c0bd07b1) (w 0x3cc2f246cd8666 0x1c3c15748498c02 0x1382387c357092a 0x212e15d86bd8d7a))) (q (q (w 0x105620a83c10769 0x1982426c17703f1 0x7da427c4b90786 0xaba428c1970322) (w 0x116423a48538d6e 0x215e22c846e90ab 0x12ea42cc24f0555 0x6440f9485b812a)) (q (w 0xf041d8485d832e 0xae01580e690bf 0x21860fc81b90391 0x2162429c1b510a5) (w 0x91c1394859848e 0x2196191836c90c7 0xd02433c3ab1041 0x9ca434c4210a12))))) (q (q (q (q (w 0x5bc0fb486b82ee 0x21b60bd81f882df 0x1262403c1bf100d 0x6c321486f837e) (w 0x16c625f85b090e3 0x21ce17082e30875 0x33a42dc85b1011 0x7da43ac3e90e3e)) (q (w 0xe24173487782f6 0x6c0fb4879870e 0x16162c282aa90f7 0x21f624a80470925) (w 0x103a43fc02f01cd 0x7ec31648818646 0x220e086841c8c5b 0xed43aa80050609))) (q (q (w 0x221e18c8480910b 0x222618c830f0b21 0x6e4445c48109a9 0x141d8488d82ae) (w 0x213c13743038606 0x2ce1fb80b2911f 0xb42448c2710469 0x16a2167c2cf02b6)) (q (w 0x1f1a168c45708ca 0x3dc3d244658722 0x1e961fb85ca81ef 0xe2a3e3c3170901) (w 0xfa2449c2e305ca 0xc443924895812a 0x23c11c489787ce 0x3b211cc27104da)))) (q (q (q (w 0x7d2014c029018e 0x162c25848998382 0x7da2c5c3910f82 0x188244dc19b032a) (w 0x1e3244ec2e10686 0xd64099478d828a 0x22860208050913f 0x16e2451c0a301dd)) (q (w 0xff436747f58fea 0x105604a84148d9f 0x1d023e8c0410fa1 0xb2404f47418882) (w 0x211e2218846813f 0x21aa3e0c43d0f81 0x11043a8486b819a 0x20be001882e8ea3))) (q (q (w 0x150a341c43d0d05 0x1406a4543888a 0x10f43e140d381a6 0x1f0e119885a81ab) (w 0x1c0a413c007104d 0x10f42324703887e 0x13a427e806888cb 0x11420b834280d3)) (q (w 0xf0c26584b889fb 0x354260859490b7 0x229600e84728b2b 0x1cd62c884590e69) (w 0x962453c3370f1d 0xd4c19f48a9859e 0x22b618283ec9157 0x22be23787610901)))))))) (q (q (q (q (q (q (q (w 0x125424980470389 0x12541ab84a69163 0x22d6191848c9167 0x137245bc08d0225) (w 0xab2337c7510cde 0x21142a648b9811a 0x22ee064826e8a9b 0x1b72427c22f109d)) (q (w 0x8840ae48bd8872 0x2306260861a917f 0x203c15780450225 0x1e963d285f09187) (w 0x107a462c3a70e3d 0xcf43a248c7821a 0x232604682b08e8b 0x8bc3be801b04dd))) (q (q (w 0x5cc45f826e9197 0xc3c36a48cd8036 0x1f0236ac3e907de 0x105c46148cf87ee) (w 0x22cc0f0849491a3 0x23560cd88ae91a7 0x9ba46bc16d03ed 0x5e413648d98196)) (q (w 0x2376023837491b7 0x9bc1388175117d 0x167e2cf879c91bf 0x16c620685b109b9) (w 0x192427d856d0b3a 0x238e10b826091c3 0x239642c885d02b9 0x1b2a39dc73b0e25)))) (q (q (q (w 0x203a473c043008e 0x3cc2ef48e9836a 0x60c0fb48eb8202 0x2f405785d08307) (w 0x23b607a85da8ba3 0x17442e580b10be1 0x17c602a85c48ba3 0x172241ac83509c1)) (q (w 0x1b5420e48ef80aa 0x187236ac3a70a12 0x225a18cc3110632 0x119c04780090672) (w 0x166c462861d0976 0xc6417387a30796 0x107428486d50d96 0x2f41314467874e))) (q (q (w 0x1b2e40d83e88c3b 0xb6244bc1bf0d71 0x9c2478c27b0292 0x20fc13748cd919a) (w 0x206c41f48f38462 0xd961b284a6907f 0x23d606180c70011 0x82a0b3c39102cd)) (q (w 0x1c11a48f7832e 0x1c40cc820a91f3 0x5242ea48fb80e6 0x16b613e85ac8bab) (w 0x19be16384290cdd 0xfa247ec22f0975 0x240604b88ff811e 0x103a36fc15b0dbd))))) (q (q (q (q (w 0x784039453f8a7e 0x108c099490383ce 0x16fe02a85be920b 0x6ca24fc581093d) (w 0x10c38541b38076 0x6ce0d981f08b03 0x19fc2a8817911a9 0x7c4008816a8aa3)) (q (w 0x19fe11382ac82d7 0x226c45748d5820a 0x6f42c2490788de 0x13ac28e816a8b0b) (w 0xdcc356837482d7 0x1ab619b87fe8a3b 0xcdc38c872b0925 0x1cae13a87cc8e33))) (q (q (w 0xce43ec47cd82f2 0x3f607e84e29213 0x99228dc51b0afd 0x7c40f40118022) (w 0x7e43fd80030aff 0x12f41e183b09217 0x19dc34085b0921b 0x243e0b881f68b63)) (q (w 0x1e62488c37d0b31 0x138a3ccc2e5085e 0xdf437e49138172 0x245e01787ec922b) (w 0x3f248cc36300e5 0x3f627580f981f2 0x1af205ac0b51225 0x151416b46bd8356)))) (q (q (q (w 0x18402d84ee9227 0x24760d286889237 0x125a48fc3230e81 0x1e82490c1d703c2) (w 0x1e8614f829b0106 0x1cca491c0c10011 0x15ec2464733833e 0x9b22bdc4570e22)) (q (w 0x1fba492c249049e 0x8c43c549279236 0x24a614688a28f17 0x1db2298c531043d) (w 0x81c350476d837a 0xac40ec82d28d43 0x141c08142d3855a 0x7dc2f5410389d2))) (q (q (w 0x7ec0af81ed09d3 0x14c604185308a0f 0x1c5605e87150a41 0x7d2250c4a1092d) (w 0x19c303492b840e 0x17403181028c0f 0x6ee0dd84a08207 0x1822250c0550b8d)) (q (w 0xa2c2e5492d80ce 0x82446b492f84fa 0x24c613e85b891af 0x1842499c2c70bc9) (w 0x17e249ac5e501ea 0x1542dd493780ce 0x24ee109853a9273 0x1c6a11cc1750471)))))) (q (q (q (q (q (w 0x40415d877503d6 0x182c05e85f2927b 0xb7e07d82de8c17 0x44a49fc04d00e1) (w 0xb624a0c003000a 0x1408c49439266 0x4042f649458006 0x25260178070928f)) (q (w 0x4ba4a5c04d025d 0xa3c3c3494d814a 0x2fe28080be8f0f 0x140614682251175) (w 0x14ea4a7c04900e1 0xec2774951842e 0xb340f1812e92a7 0x3fc193841092ab))) (q (q (w 0x255e0eb815c864f 0x1a4a4acc01b01cd 0x6ac30b495b81e6 0xbb430a495d8c02) (w 0x25863f9874292bf 0xfb24b1c7c706ed 0x4042dd49658f76 0x259e0a080550b82)) (q (w 0x25a606580cd0011 0x19ca4b2c2fb12c9 0x1f1c3a687791212 0xbec3ca87bb0c6a) (w 0x56411c4673915e 0x242617d83ec8473 0x88a269c4fb09a5 0xf1433142238182)))) (q (q (q (w 0x32445d83e901d2 0x1c3431485de9177 0x128c1ae890292d7 0xd5427e44a3894a) (w 0x79e0f38364894b 0x6da1b2c2c911a9 0x10fc43241b7840e 0xc9e220832689fb)) (q (w 0x1cea432c08f1171 0x1441f473b8442 0x19d62218674907f 0x60a45cc8d1055d) (w 0x116425b418382ae 0x10fe21f888091a3 0x1b9221ec43d0b15 0x162e2eb860d1182))) (q (q (w 0x16ca0edc1db02b9 0x3cc49c488187ee 0x5160a285e491ab 0x22ba481c22d0011) (w 0x410d493982f2 0x5160a285d68437 0x19ca4b6c0570c11 0x1e544198965032a)) (q (w 0xaf4079829c8ce7 0x1d7e3af82e68f2b 0x179c301895b0c31 0x186602b85ba8bcf) (w 0x23624adc15f0391 0x6d40ae4965845a 0x236611888d892df 0x1c5c22d873b10b5))))) (q (q (q (q (w 0x1ba42a74971845e 0x32c37546e9845e 0x25c2924973845a 0x9ac0fc497584e6) (w 0x25e648182ac92ef 0x5560aa800f12a5 0xed417183bf1159 0x234c44c48219042)) (q (w 0x1f7c4bc48998382 0x1cbe04b872e8fbf 0x220c0c5730301 0x73410e457392e2) (w 0x24c04a84bc843b 0x22d622b88b4915b 0x18324a9c3f107d1 0xefc1d944438886))) (q (q (w 0x25e642788ca92e3 0x173a222c4450c11 0x65c4b7497b8292 0x176a4bec1f703f2) (w 0xccc30f497f858e 0x6f4158461f8d9a 0x110622086108d9b 0xdf408b839d0d8d)) (q (w 0x26061fc86608d8f 0x20e600381111071 0x106a1b7c36f0835 0x1abc20f4335866a) (w 0x26161e280e69307 0x107a411c0cb1045 0x224c3c33906e6 0xcd438247b98f72)))) (q (q (q (w 0x26261cd8116866b 0x8e23dbc7b708bd 0x1a5c35d42398e66 0xdc419686dc8d2f) (w 0xea40044371888a 0xfa404680088e67 0x1a64399898b883a 0x110c1b88445130e)) (q (w 0x1b744c4836e86e3 0xdbe222837106fa 0x110a1b8c3391071 0xb9a1b7c44106de) (w 0x10bc223820f05e2 0x83e1b78445085a 0x110c107844906dd 0x594296420f8882))) (q (q (w 0xb941d0870486df 0x17dc1b7861486fb 0xb1c260853486df 0x11060ef8050885f) (w 0x17aa221c07100ea 0x6f43fd436f86de 0x1c161a18378888b 0x39c07682510151)) (q (w 0x1a0420686108153 0x51c2da4839841e 0x54430c49878296 0x2ac3a788388c33) (w 0x20e60a385de8e9f 0x238248fc91f0c21 0x10ea49dc20f1276 0x1d9422c83610b36))))))) (q (q (q (q (q (q (w 0x23c405786248ecb 0x83c3ba4625841e 0x40415d893a8eeb 0x98a49dc6110846) (w 0x185a13fc27f02c6 0x52c2de491f923e 0x194e17c86528b7b 0x39a4c6c0430d11)) (q (w 0x1daa4c7c09b0186 0x24bc16e476b819a 0x83c49784d09323 0x1c1c2d8854689a3) (w 0x17942eb89350516 0x24cc2684993841e 0x19e4159899289a3 0x1e9c3bf822f0012))) (q (q (w 0x108c49d860109a2 0x16040044679888e 0x25e42b9871310b6 0x1c941d584d1045e) (w 0x1804439867908b6 0x13460a284471276 0x83c388874f0b6d 0x13441ff8423126a)) (q (w 0x15ce0a385e489a3 0x1cc2dd44d189a2 0x17e42d2805703f6 0x51c10785db058e) (w 0x176c21d835b06c6 0xf043a445819276 0x19e422585808cf3 0x160643984d10eca)))) (q (q (q (w 0xd6c0dd88fb1089 0x19ec22585eb06c6 0x10ec1b083550b02 0x134443987650cf2) (w 0x1d442ee41bb8c22 0x170c0b285b886c3 0x1346114896e86c7 0x1f122c0c8ff10e9)) (q (w 0x134415645dd8eda 0x3342a744d1855e 0x414004467b82fa 0x191c3c880430e93) (w 0x182438186168e9f 0x1d7c3b2c38d0846 0x1d7e21c8437088e 0x6ea3bfc209121d))) (q (q (w 0xc0432c475f8ebe 0xc040bd84748f8b 0x1db43a485dc88eb 0x1d2649685ea8bbb) (w 0x1d0a3afc75f0c21 0x1d7c22d859b0eca 0x6f4004459b8c22 0x4943b2c2b10ebf)) (q (w 0x1d3e117886b0e9e 0x201a422c93b0c01 0x1db4155871f096a 0x3ba3b6c1bf0bba) (w 0x1d3c25a85810062 0x1ea4158815d11ca 0xb2409482cb0e1e 0xb9c225876d024a))))) (q (q (q (q (w 0x6ec21b84390dba 0x1d24422859b037e 0x18540b285f68063 0x4a61078700824b) (w 0xc439286791109 0x1fb445e87788377 0xa7429c879c8897 0x21ac06580088a73)) (q (w 0x84c351458184e6 0x5e4416827304ea 0x50610781408b37 0x103a1ebc20f07ad) (w 0x83c206440f841e 0x102e107840a881b 0xf721edc20f07b5 0x83c1ec43dd841e))) (q (q (w 0x1046107841087b3 0x189a1b6c20f06d9 0x83c37f4627841e 0x1bfe107870c8d47) (w 0x13ea380c20f0e39 0x83c31944fb841e 0x138610784e08c67 0x1c422d5c20f0b55)) (q (w 0x83c324470d841e 0x16a610785a88c93 0xa82059c20f0165 0x83c2db42a1841e) (w 0x1c46107884a8b6f 0xb4207bc20f01ed 0x83c25542d1841e 0x1c76107878c8957)))) (q (q (q (w 0x167a26cc20f09b1 0x83c29d459f841e 0x14fe107853e8a77 0x16b2392c20f11c1) (w 0x83c35e45ad841e 0x169610785a48d7b 0x15ea2d8c20f0b61 0x83c41a457b841e)) (q (w 0x1c6e107871a8e9f 0x25423b6c20f1279 0x83c4b54779841e 0x1e7610789668f1b) (w 0x192a269c20f09a5 0x15b4324420f841e 0x6ee37181ba8c97 0x17aa3d4c56307b5))) (q (q (w 0x18a4476483580ce 0x230c24c48458282 0x124097484b837e 0x112e218844a90d7) (w 0x1f72065c0cb073d 0x1c068439f819a 0x6140f847dd8006 0x1f40a0416b82d6)) (q (w 0x1da03ec0ad01b6 0x14403840ad8256 0x7c627d85448257 0x4da442c6770e19) (w 0x79e25381e703ca 0x1da461c5370c39 0x1bf4026812f01c2 0x13ec48948e188a6)))))) (q (q (q (q (q (w 0x23fe1bb833e91db 0xacc487c1fb0b49 0xdda489c13700e6 0x6fc0fc84950df6) (w 0xc5418786f28df7 0x1bce11688c8862b 0x240a464c84d01a1 0x24ee138826f02ee)) (q (w 0x233c260855d0dc9 0x1b9640c81f48abb 0x17aa40cc3910251 0xdec1b6405980b2) (w 0x233e1c8841086db 0x1de0ee81e300ed 0x104234bc69702cd 0xd5419f45698ad2))) (q (q (w 0x200646e8800927b 0x17aa206c56b0819 0x13ec3b7456b90a2 0x180c23285fa8edf) (w 0x1e3442285fa88cb 0x21162c485aa8f1b 0x1892428c2130e8d 0x2c41ec46258292)) (q (w 0x6e449548dd87ee 0x1bde0a486f69257 0x1c324a8c0bd0b6d 0xc9c16f44af895e) (w 0x1a0421384250822 0x1c3438182ef05d6 0xb7e1c883230a86 0xbae208836b07b9)))) (q (q (q (w 0x1382177c0f50e39 0x10e44a543278bd2 0x17a631181408a87 0x1c760ac815b0415) (w 0x1aca4a5c57d0b51 0xcb4409496783c2 0xe0e1c1837506ee 0x13b2409c097046d)) (q (w 0x156432444ed847e 0xe44191841092d7 0x25be2f985ef0bea 0x1a9a1a4c3490651) (w 0xa7c01d800f0352 0xa7e38686690b6e 0x1ea617687a90c91 0x1a9a1afc35f025d))) (q (q (w 0x62400681cf048a 0x37416e807d01b6 0x1f626084d8801b 0xdd41bb830f0f45) (w 0x37622b861481b7 0x22fc0ae824f04dd 0x1f7a0c4c6b702da 0x1832122c18902ee)) (q (w 0x206409482e90f3e 0x179430b842905a2 0x44408486111096 0x18540af80930012) (w 0x186c0bb824501e2 0x624323817908ba 0x6240da82ab036a 0x1f0c460869c89b3))))) (q (q (q (q (w 0x9d41468253028a 0x1844214893b0bca 0x57428f8009021e 0x6240b684d9117e) (w 0x5dc122866d0bca 0x572122c2710313 0x93c0f9885d03ba 0x8840c4897c83e7)) (q (w 0xa3c0ae4245848a 0x9ca28fc28d09b3 0xb620c4c189048a 0x13dc2a2800d801a) (w 0x13ec2db80390a0a 0xfdc122c1490c92 0x2ac28a85810c1a 0x624133826904ea))) (q (q (w 0xb6228ac51f0bae 0x7cc15545818bd2 0x9a41338515036a 0x99e13681f38312) (w 0x7ec0a385e905b5 0x179407882b303ea 0xac413381770cda 0x6244bb81890156)) (q (w 0x99c4bb82aa84cf 0x116c37c42678312 0x6fc3be81790fb2 0xa2c1224515837a) (w 0x9162eb860d07ee 0x9b440d80c5019a 0x6240f981bd0156 0x259412240cd84ce)))) (q (q (q (w 0x3340bb80090182 0x6240f981bd0156 0x51c31340cd84ce 0x238448b80748313) (w 0x180415d853e83e7 0x243fd8365034a 0x184417a8929129e 0x1fb4218802f05e6)) (q (w 0x150c37e84530846 0x824103815d0146 0x210c1bb831f03e6 0x171c2eb85e5070a) (w 0x50c0a58149028e 0x40434f860083e7 0x10c401786111146 0x150c37e84530fda))) (q (q (w 0x51c0f985e50146 0x4aa0f9c38502ba 0xd54439802f0672 0x3a412380988257) (w 0x37c40d8258848b 0x234437d82cf048a 0xd0c004868b060e 0x22a2122c3770032)) (q (w 0x20bc06b42598562 0x1c074825904d6 0x99e2b1864884b3 0x1232136c4290bc5) (w 0x216407442cf9296 0xd9631581bf0dfa 0x12ec25e87ab0e15 0xe44207861b04da))))))))) (q (q (q (q (q (q (q (q (w 0x16a4341856d0afa 0xfc41ff860d0c92 0x2541b284a508a6 0x22dc0ae8093010e) (w 0xc7c0898839022a 0x3c41bb82e91086 0x114a136c38506e6 0x105c196848d8dfa)) (q (w 0x35430583da8a7f 0x25425d861b04ce 0x92412b80090446 0x1c409b801901c6) (w 0xffc37e860d009a 0xddc17483f1088e 0xe14421853f06e6 0x25243f642498146))) (q (q (w 0x114c091c1230bc7 0x14fc136815d0492 0x7ce421838503e6 0x45445b808706c9) (w 0x12940ae81230226 0xe141b9884308a6 0x169448987e2810f 0x57400482230cea)) (q (w 0x183400c80e301c2 0x1bf406d835900e2 0xdcc04383f107fe 0xddc174884301e2) (w 0x1762043c1f3070a 0x150c06dc5230c4e 0x3840ae80090446 0x1c4306801901c6)))) (q (q (q (w 0xffc37e833106b2 0xddc174884307e2 0x44e04381f3070a 0x964091c2750edd) (w 0x1fb417383cb079a 0x1040fc8071005e 0x7cc1a188010006 0xe142298355010e)) (q (w 0x7ec089815d1086 0x1c2124c209040e 0x1b841e583cd048a 0xd54095843b1142) (w 0xbc09188a2848b 0x92439e82450fda 0x114c1aa815d094e 0xe1442180870226))) (q (q (w 0x7ec104820703e6 0x10c409586e2810f 0xe1419686fd08a6 0x21e4218207010e) (w 0x176206dc3f101b5 0xfc429180db028e 0x62406a85de81b7 0x13842b184f90bce)) (q (w 0x203c06d88f30c92 0x2407180e1026e 0xba400c81d703ba 0x7ec1bb88fb00e2) (w 0xffc1c2860d07e2 0x17ac201871d0996 0x1bf43d1832f06b2 0x14206dc087080a))))) (q (q (q (q (w 0x1c417a81df0fda 0x1461c2802306ee 0x38623282b905ad 0x44e2ef87410bb5) (w 0x48e258840b0c25 0x4ae2fd88390c9d 0x4ac06a80f70c05 0x84c070812307aa)) (q (w 0x45413a80df0132 0x15142d585890ac6 0x19242b6811309f6 0x3dc41c85a481bf) (w 0x3a405584650572 0x19242b6811301be 0x77424a88b908aa 0x23ec03881e103ae))) (q (q (w 0x183418388d10882 0xb9c1e583cd0d16 0xc7c0fd87ed0dc2 0x114c1aa83430846) (w 0x77c47b40df85d2 0xbc04d807101de 0x2404380df10e6 0x36c229835500a2)) (q (w 0x1461c28377070a 0x44c06dc0f5081d 0x1c342a586810256 0x20e206fc27509c2) (w 0x1a043c6811301b6 0x2ac270870d0a2e 0x77445c80df01d2 0xb9c21183cd11f6)))) (q (q (q (w 0x1bf401784530fda 0x11c020833100e2 0xc7c043838500a2 0x1b8c220894880a3) (w 0xce437e84530862 0x210c1c28051065a 0x1844080860080a3 0x36e39184e0810f)) (q (w 0x1e5206fc2170541 0x14cc3c040e18cd6 0x2bc10740f791c6 0x48e0a6887e8227) (w 0x4b2095c0c51245 0x9c0384189820a 0x7ce49982da83c3 0x1252122c7b71065))) (q (q (w 0xf141d94249837e 0x64434f815c84b3 0xa8631d837884db 0xb9a070c0e10dfd) (w 0x22042df42b98542 0x194429d42f580aa 0x11a423f43558b6e 0x23cc136827286b3)) (q (w 0x1a940ec822f107e 0xd9647e80950f22 0xdce00f801d0a9d 0x195c23983bd0901) (w 0x232c22d884e8767 0x574165894087ab 0x100e117827302e6 0x23242f5820111d9)))))) (q (q (q (q (q (w 0x21641598403018a 0x1ac424886470562 0x9d41b98005045e 0x5f41d944039196) (w 0x11341cf840307aa 0x8bc1bb83790cba 0x1824465884f06e6 0x1bcc0ec88648767)) (q (w 0x116c2c987dc87ab 0x70c02384d9109e 0x1dec492877d03b2 0x10ee1c289868807) (w 0xac407881090b02 0xacc3be82750806 0x2ac117851d0ef6 0xb6c1c286f48807))) (q (q (w 0x502220c5450086 0xacc21d84410a1e 0x147408480f10ef6 0x1be221dc0ab045e) (w 0xde4272845b07ca 0x11ac39d815c8883 0x11c1bc844102ea 0x10ec352871703b2)) (q (w 0x9b2201c77b0806 0x1b9a136c6a503b2 0x213c235815d0b0a 0x93c136804506f2) (w 0x100c139826f0322 0x1c12201c22f0ef6 0x1adc374868508d6 0x644129815d0966)))) (q (q (q (w 0xb94139826d021e 0x9bc00483650cc2 0x207a21dc403045e 0x1e2408786e908d6) (w 0x57421d879111d2 0x100c004836504a6 0x8bc139826f0322 0x10ee117826f109e)) (q (w 0x1df2220c8650011 0x113637c884f0fb2 0x71c232c49109c9 0x25a43be851502ea) (w 0x95c1ea815d0de6 0x1104226800906ca 0x1192234c4030876 0x9a44be81c708b2))) (q (q (w 0x1bcc1ea825708d2 0x11344b4800906ca 0x1824201843b0882 0x9b43c842578766) (w 0x9a6117826f04e6 0x1b12136c007107d 0xa3411143658702 0xece00289728447)) (q (w 0x150a1eac0051045 0x1a1c19a440382a2 0x10ee1708652866b 0x922028c15300a1) (w 0xb8c33c424992ce 0x11360df870e8883 0x68a232c5210c19 0x44436641a3802a))))) (q (q (q (q (w 0x21dc0cd896288d3 0x187223fc2ff0cb2 0x1ef41ba44958a0e 0xc7c1b644a58c42) (w 0x12ce1c886aa86db 0x104420580f11209 0xc46188835889b3 0x46408a803f026d)) (q (w 0x4de4aa8130822b 0x7121acc28b0b99 0x8cc25e41c591f2 0x8f429844e58756) (w 0x147613e85ec8a2b 0x132a299c27d0bed 0x9f43c043c98792 0x150e15d86248a7f))) (q (q (w 0x2622a7c631131d 0xaec4bf45858186 0x45608a81308bcf 0x10821ebc2ed07ad) (w 0x1262210c41f107a 0x124a0edc49303b6 0x124e229887d127a 0x262a24cc95f0c11)) (q (w 0x18dc1d3871f067a 0x180e36085a48bd3 0x10aa0d8c1cd0361 0x192c21f442b869e) (w 0x3b412880e68c27 0x3d408085da84a3 0x1c6a2edc8eb0bf6 0x52c2e041ab8356)))) (q (q (q (w 0xf4404883b68c43 0x17ca1e8c0a501ce 0x14433462b928e 0x6340c284628c63) (w 0x52437e85b2831b 0x18de22c88ac88c7 0x18ee1ce83fb07d1 0xe741e187f30d95)) (q (w 0x14ac18a82e68c8f 0x14ae32d87e4862b 0x171a327c3850401 0x222417346518296) (w 0x10cc3c146538fee 0x8c4ac46598746 0x95612a81328cd7 0x29e0038049014e))) (q (q (w 0xca233ac36904ad 0x74e1a581d30aaa 0x115c0b582c30bc1 0xf40c281d30912) (w 0x15f427085290e9e 0x1aa0c2c2410b52 0xd2419485c3069a 0x69c2ab818d0316)) (q (w 0x84c258839509e2 0x69424281ad0556 0x161c2d484f5030a 0xacc3b782410e1a) (w 0x1ae4c388ef0b4a 0x69c15583950f59 0x115c2bd818d034a 0x1c342c385a909ea))))))) (q (q (q (q (q (q (w 0x23bc02a85c3030b 0xacc3b782410b7e 0x16fc4c3806b0b4a 0x23ba035c407021a) (w 0x72c2df816b030a 0xacc15781a5038e 0x96c3b785a50482 0x5ae27085290bd6)) (q (w 0x10c420e82591021 0xcb40b58143130e 0x96c0358421063e 0x1ce432484ff0016) (w 0x95c06685eb08be 0x3342f5820106d2 0x1ae06685eb0be2 0x170c15f81610365))) (q (q (w 0x180c10082c30a4e 0x1ac42da84ef05fe 0x16fc05b805500b6 0xa5427085b70a52) (w 0x3c424185eb0016 0xcdc210810d130e 0xda412b80cd00d6 0x5861df80e680d7)) (q (w 0x10c422989710839 0x95c0a1810d02d7 0x8c221418586d2 0x50c0c281450f32) (w 0x1ac1c2836904ae 0x1aa441d865c830b 0x13842a5894304ea 0x4340a8816a8317)))) (q (q (q (w 0xe141b482570316 0x14001818500d6 0x2ac1fb843c80d7 0x175c109861b0c22) (w 0x67c346865711be 0x183434887c702ae 0xbfc3d9873908aa 0x5ae035836904ae)) (q (w 0x6160b5819f08f9 0x62e2e484b30b81 0x1c9c1bb831708f5 0x62a0c2c16b030a) (w 0x161c2f5860d00aa 0x84c1b482570e1a 0xa841a186450e52 0xc393837900d6))) (q (q (w 0x68c466416b82d6 0x8340b5815702e6 0xa841a18645030a 0xc393837900d6) (w 0x207c110873082d7 0xc0bb864512fa 0x804328876e82e7 0x5ac13a81730bd6)) (q (w 0x1b043b7406b80d6 0x163c145858a82d7 0x175a0b9c5d709f6 0x19d40b941858292) (w 0x62e028807482e7 0x5cc011838502a6 0x1bdc2eb406b80d6 0xaec14e4173810e))))) (q (q (q (q (w 0x1e043118628831b 0x5861e281608347 0x7da0d6c0031055 0x24413441b38c5a) (w 0x8bc37c890d012a 0x74e0018444838f 0x19242b6806706c1 0x240ae81b70bd6)) (q (w 0xe6c0b088390032 0xe241c382e70d16 0x261c3c387e1070a 0x22ec14683e9071a) (w 0x5141ff81430192 0xb4c2ed81288403 0x108c20a83b5012e 0x22ec146838d0782))) (q (q (w 0x324371883907d2 0x5141ff820108a6 0xdd401841298286 0x114c37186e10252) (w 0xffc10080c907d2 0x2a2094c143028a 0xc4c43982f707aa 0xfa41e0812905e2)) (q (w 0x3243f083ff08a6 0x4a60a281430402 0xbc05480070885 0x50c17082e3080a) (w 0x261a100c987028a 0x176c206420d8cba 0x886109822d0d56 0x88404c80f11031)))) (q (q (q (w 0xf34320861b0722 0x20e4211860d0782 0xc1c0a184530dc6 0x4a40028201041a) (w 0x8040a184530b42 0x83448c86fc841b 0x14406083850286 0x9ba110c145130e)) (q (w 0x157c13a8587106e 0x20e41c880d50b2a 0x906306861b0a32 0x904118863f111d) (w 0x1406082e9060e 0xfc437e865d028a 0x30410682010442 0x261c1c28129028a))) (q (q (w 0xe14011818a8253 0x1cc02083748317 0x4a40c5800900a2 0x261c0a28143070a) (w 0x62e13383dc8253 0x1b62100c5e7064d 0x258438f420d82b2 0x9060bd89068443)) (q (w 0x966237819f115d 0x68618d81a10901 0x152c29b849505b9 0xb0e2b28846857f) (w 0x22c169869f01d1 0x2741694307812a 0x22ca04ec3070132 0x1fc14f42498492)))))) (q (q (q (q (q (w 0x14ec2db8203047a 0x80e15d8775064e 0x1d341ce82fb0571 0xa7e145855c847b) (w 0x3f215cc2251219 0x6fc12440fd856a 0xad607885b68493 0xc1e0ff82870edd)) (q (w 0x3ec2db80810821 0xc9a18dc6490ada 0x2dc175432984f6 0x91c2d342eb8726) (w 0xde4023881e848f 0x66c0c784728693 0xc9c14c8700831f 0xaf42cf419b8b6e))) (q (q (w 0xd864b584fc8533 0x14ea1c9c3b510e9 0x215430d4395857a 0xa84026880c876b) (w 0x209430d437f86fe 0xf3646a85b6877f 0x186a202c0af0bad 0xc64371440d897a)) (q (w 0x13dc32443198062 0x10f6318861a882b 0x12e41e187631011 0x1692221c233115a) (w 0x1116300864d0ae6 0x684240819f01dd 0x21e4022894c833f 0x11be1c3833f0082)))) (q (q (q (w 0x185c16fc2df0c21 0x77c0ee875288f7 0x11f6283865e83bf 0x12160a581490b65) (w 0x12261c884c10955 0xbaa0c6c1010319 0x7bc06d42eb81f6 0x186a06dc0df042e)) (q (w 0xe9c30d40df8cfa 0x896112861a83df 0x186a114c2290c35 0x131c30d422b8456) (w 0x125625c861a874f 0x186a259c4b70c35 0x116430d44b78976 0x12e632d861a88b3))) (q (q (w 0x186a22fc4a908bd 0x12a411b44b5896a 0xe761ce861a846f 0x186a1d0c3a10c35) (w 0x12a41d743a5874a 0xede25483b6875f 0x186a1d6c3ad0c35 0x8bc30d43ab8756)) (q (w 0x12ee25484c8845f 0x186a119c2330c35 0x12a422e42318462 0x12f6378861a88bb) (w 0x186a263c7430c35 0x1d5c30d44c98b5e 0x13d6254875489e3 0x186a27ec5910c35))))) (q (q (q (q (w 0x1d6430d43c38786 0x1466254877089ff 0x1dca293c7a70c35 0x1f4c30d45298952) (w 0x155e3f9861a8aab 0x186a2aec7c90c35 0x93430d45918f62 0x14962548524849b)) (q (w 0x209a2cac6ef0c35 0x1cdc30d45a18952 0x16d6404861a8b5f 0x186a2dfc85b0c35) (w 0x231430d45c98e6a 0x17c625488c08bc3 0x186a301c7130c35 0x239c30d4623903a))) (q (q (w 0x18c6392861a8c5b 0x186a31fc6ed0c35 0x1b5430d446788ce 0x9b6136861a8c83) (w 0x186a322c90d0c35 0x1f9c30d45b18b62 0x196e447861a8caf 0x186a31ec63d0c35)) (q (w 0x12a42c545018a02 0x19ce25486728b17 0x60233ac78b0c35 0x236430d41818952) (w 0x19f625489748cf3 0x2082341c6c70c35 0x12a411c46858952 0xdc625483708473)))) (q (q (q (w 0x186a343c8ad0c35 0x19ec30d40318062 0x17762ee861a8cf7 0x186a1bec37d0c35) (w 0x134430d468d8ef6 0x1a46254877689a3 0x186a34ec8570c35 0x9a430d425784ae)) (q (w 0x1a96254876884d3 0x912353c4a90f69 0xdcc30d42458952 0x1086254842086e7) (w 0x186a2f4c5e90c35 0x12a41e844e589ca 0xae615c861a87a3 0x186a31bc6370c35))) (q (q (w 0x8f430d46538ca6 0x14ae295861a847b 0x186a323c6470c35 0x12a4409463b8c76) (w 0x886110861a8d8f 0x112a0e3c1c70c35 0x12a41c9444b8952 0xc6618c861a8727)) (q (w 0x1b4a221c4430c35 0x1d7c15744a98d4e 0x10a430942af8b6a 0x186e13e842e8c27) (w 0x81e104820702b9 0x4ca353c2170e01 0x1f02365c80b0232 0x100c37e426784ce)))))))) (q (q (q (q (q (q (q (w 0x1b5643c84528d9b 0xb3236cc0a5024e 0x93c14846e783ba 0x134036848c8523) (w 0x39a017c02f0fda 0x1b602686fd0db2 0x1352246c213096d 0xc3c41846d98492)) (q (w 0x1a1c0478640861f 0x131a047c24d077e 0x1232126c55703de 0x226c0ae448d897e) (w 0x92c04482368aaf 0xeba044c2ad0262 0x9f416c42378782 0xebe46184e08497))) (q (q (w 0x220a1aac27506a9 0xdc41db46e98862 0x261a1b8c36904ae 0x15a2376c143025e) (w 0x16ec3ce85698202 0xa0c16e46ef8b82 0x1842a281a703d6 0x13ec183831b059e)) (q (w 0x1bbc2e2825708ae 0x170c19c833b0b82 0xc7c1b485b30012 0x8f20d3c38d00aa) (w 0x1bba11ec245077a 0x8f413580550562 0x1ee419c8047008a 0x121418f838d034e)))) (q (q (q (w 0xe7c064837906ee 0x69e055809107c2 0xaa42dd85690c51 0x8f62e085a50566) (w 0x108c09a83c5022d 0xe34208840b0bb6 0x14c07e41358c96 0x145c16e8141050e)) (q (w 0x17ec15b84e10a96 0xacc15481350ba6 0x12142d24053890a 0x8f41bb804100a6) (w 0x7d40fd81f904d6 0x2419c8047008a 0x17ac04883e1073e 0xc7c0648485034e))) (q (q (w 0x1974055838d06f2 0xf641c282f480a7 0x6b42f585ab0ac2 0x1ac354860d0d62) (w 0x2441c680ab01a2 0x1e7207ec12b00a6 0x17ac32484f70cba 0x4d62f385a48257)) (q (w 0x69e02786c3025e 0x57415c84911085 0x21840fd81a711ae 0x4ac0fb81ad109a) (w 0x2ac068806b128a 0xf14172885f0fb2 0x3f404883b70762 0x31400440d180a6))))) (q (q (q (q (w 0x34604880d101fb 0x34407e865d0909 0x11409740d18122 0x15cc1bc80458082) (w 0x217c1d883c50286 0x9ac32240fd8caa 0xedc34481f908b6 0x11c19d809100a6)) (q (w 0x53c022412b81a2 0x17ec34985de834f 0x19a434084110c1e 0x6b63c685db0a22) (w 0x1140a680550ddd 0xcec09585eb035a 0x3f41c680ab063e 0xec41e2885f0fba))) (q (q (w 0x24402980d106e2 0x116068865506f2 0x1c82029c14d10d5 0x62c30640d1870a) (w 0x12842f540fd871a 0xba405580fc8257 0x1dba022c04507ca 0xe1432780551262)) (q (w 0x1a7c1e684e881fb 0x15ac0ae414d841a 0x261c2f2814d01fa 0x114407788110d36) (w 0xe1408b8419078a 0xde41508671122a 0xc06980ab0d52 0x35c00e80150036)))) (q (q (q (w 0x20420a6c0450122 0x1e320d6c2e50782 0x65c37680ef029e 0x75c1088119009e) (w 0x2ac43d81f910e2 0x75e00a801b0006 0x16e41b1893104c5 0x14dc0eb85eb00aa)) (q (w 0xf1432484e109ee 0xb941a1801b076a 0x35c00e800306f2 0x1fe442f83b70762) (w 0x114069814d0122 0x217c06841d78156 0x34c0a681d70ff2 0xdda069c0450122))) (q (q (w 0xf9440f814d9312 0x7ec09a41d781a6 0x11440fb86ed035a 0xe140fc81b9009e) (w 0x45c1e283810dc2 0x1ac432181190c86 0x4661bb82a106f2 0xe1432784851321)) (q (w 0x4642f584fb0a8a 0x75c1bb87d7018e 0xf9402280910fb2 0x3f42f5411981a6) (w 0x261c0d3837881fb 0x45c22483c501fa 0x34c1f28377070a 0x11408c8003019e)))))) (q (q (q (q (q (w 0x19cc3fd40fd8122 0x11c08b839d08be 0x3f42a0837906ee 0x34c1f281190006) (w 0x11ac2df4045808a 0x3f6209885e81a7 0x4661f183fb0c71 0x4b209ac0450f95)) (q (w 0x156c1cc412d8146 0x1ea40c583b9010a 0x16dc01c806305da 0xb5442882ac835b) (w 0x11448441d78566 0x211425840458e9a 0x84619e8982841b 0x18e211ec4590aa1))) (q (q (w 0x91617d804507f2 0xb8c141c3b109e1 0x11643dd8555102e 0xa1e0028003076a) (w 0x1f1c17088ff0b29 0x13f40ca88990902 0xa1c22c817f076a 0x6544b1833e82ff)) (q (w 0x155417184f0850f 0xaa617185548543 0xfb413587d50929 0x194c15082a90762) (w 0xed422c80df06ae 0x1652150c00702fe 0x11c24082a985c2 0xed427e81950542)))) (q (q (q (w 0x71c143879a8543 0x1eec240881705c2 0x5e427e819508b2 0x5fe15083b502fe) (w 0xa0a0cac11706ed 0xbcc17b833f000e 0x11641ab865705ce 0xcec2e441c782fe)) (q (w 0x22bc240801f0012 0xa0e22c84a702ae 0x195c06f83a5073a 0x71c171817f06ae) (w 0x1b64311428788b2 0xfa4457848104d6 0x37c253828302ae 0x5fc1ab86530cae))) (q (q (w 0x11640e383c305c6 0x55c4454287850e 0x8c425388d303ea 0xb8c1ab80df050e) (w 0x37e22c81c70786 0x71e179832f05cd 0xc0c18083ab0011 0x71c3a582e109e2)) (q (w 0x13fc023817f08b2 0x155c40141c781be 0x8ac44681c502ba 0xbfc26480090462) (w 0xb8c17283c30e96 0x116427f8047038e 0x16520e2c0df02fe 0x37c0e2848f05ca))))) (q (q (q (q (w 0x56411284d4838f 0x5d411a422b88b2 0x116434e822b03b6 0x9640ac889083b7) (w 0x11640ed83110902 0x196c0ac888a83b7 0x22640e181db0b7e 0xf9418083ab0012)) (q (w 0x5fc22c84f10606 0x71c06f81c5091e 0x71424782a882ff 0x56426541c381be) (w 0x70c252817e83b7 0x37c0e2848f038e 0x5fe164867e81bf 0x226c2ab82c909a1))) (q (q (w 0x1cc0ee820a8387 0x7140ab88fa838b 0x7160a8804d03d2 0x7143a9871d00e5) (w 0x13417281e902a2 0x71e0668600838b 0x5720eec43108a5 0x6fc44b88530fe2)) (q (w 0x187401c85148457 0x145c29b852104ca 0xbec291860c8073 0x1b4436e423585d2) (w 0x1d6a143c1ef0bd2 0x37a150c2e70ca6 0xaa618083ef03de 0x1c1d5864709e1)))) (q (q (q (w 0x14fc30042b788b2 0xe741f442b98bee 0x1d22150c6530542 0x70427f835d0e7a) (w 0xaa415b8009008e 0x70622c82a106ae 0xc043dd84b507dd 0x14cc19342a18ece)) (q (w 0x19402f84e2856f 0x16b403f823f0fd6 0x494299826304be 0x16ac27986090bee) (w 0x8fc493405f856e 0x13cc1b7826300fe 0x4942d582b70b5a 0x19629985f703d2))) (q (q (w 0x97c05a823f09d5 0x7fc0f6805b04c6 0xadc2d684f303fa 0x7fe29985f70b56) (w 0x97e30680ab0b19 0x1dbc03081ed0071 0x133a01cc0bd09c2 0x7b623b84610616)) (q (w 0x502167c355064d 0x1d2216ac2610a26 0xc041da42dd8fca 0x164a154c2a90036) (w 0x5240a042f5900a 0x17ac35081c301e2 0x171c2f28473125a 0x17dc180805705de))))))) (q (q (q (q (q (q (w 0x105430485d70cf6 0x2ac063801b05ea 0xaa418080030c22 0x1c0c2be84868037) (w 0x115429986330b52 0x19ec30883230f76 0x1d9c1f882a90c2e 0xc0400d83ef071a)) (q (w 0x70c2c686088387 0x674074401b8036 0x26c1ff814f131e 0x70e1a8851a833b) (w 0x22177c11f0486 0x127a17ac10f0222 0xd2c01e81d509de 0x47c26f8081001e))) (q (q (w 0x19dc0a08751081e 0x151c28785670a16 0x1cb201ec4290a8a 0x10a43a8840f0102) (w 0x14342ce82ee83ab 0x10a40ea856f0ace 0x1ec1a6832a83ab 0x159c08f811d081e)) (q (w 0x137c2d1859d0a1a 0x137a03dc42903aa 0x19dc08f82430386 0x1ec0a085110a16) (w 0x7f4033806100b6 0x61c0fd86b30bd6 0x10a401e870703e6 0x18442f284831266)))) (q (q (q (w 0x11140f5871a807b 0x1ee07885e70c02 0x4762f58107021e 0x23400281e90dd5) (w 0xcdc4b6411f8126 0x7d449589210b8e 0x94c0c8815d0372 0x17aa0dcc26f04e6)) (q (w 0x116c25b81b9023e 0x254049808d0cea 0x7340c38154823f 0x1c6c1008445042a) (w 0x179c30085b70a76 0x1e408f81558ae6 0x47e083810f01e2 0x180407882170729))) (q (q (w 0x17dc08385e5021e 0xd6c3c941b9823e 0x10f422d83150af2 0x24c04683bf0c7e) (w 0x254430641c3812a 0x47c2fb80f10386 0x47e08385730372 0x16dc100825d0a75)) (q (w 0x169c2fb85e70c02 0x24c04680f1023a 0x41c2b9811f021e 0x43e4ae85ea820f) (w 0xb6c16c81870f41 0x15d208ec54b09f2 0x10c42b9411f819a 0x16dc21888488373))))) (q (q (q (q (w 0x107432080ab0372 0x12da0dcc3ad020e 0x144410986770e7e 0xaf405e86ff01c2) (w 0x108c21885e50ae6 0xeb4083841d0c02 0xae20dcc1b90c1a 0x221426e41c38a96)) (q (w 0x8c425b82bb097e 0x6e42fb41d5875a 0x108c0ea86008373 0xeb40dc8107083a) (w 0x1f9435f87488373 0xeb40dc80050972 0x17aa0eac007020e 0xd9443441eb8bba))) (q (q (w 0x116c25b83cb05ce 0x754284841d081a 0xeb40dc80050972 0x3820dcc007020e) (w 0x1792070c5e50ae6 0x107421184310532 0x6e404b81070c02 0x8561e383d483ab)) (q (w 0x90e416817904b1 0x6e430d86e90bc9 0x15ca12cc6b50846 0x9642fb42998dd2) (w 0x25c0ea8299045a 0xae6209878e84b3 0x8b408f42bd820e 0x21240aa411f800e)))) (q (q (q (w 0x6e403c843102ab 0x41c35f841d023e 0xb6e219864c85b3 0xb6a0cac2f30329) (w 0x1804083841d06ca 0xc7c26b848a85b7 0xe3415e84af083e 0x1af42d4857d05b6)) (q (w 0x85c083861712ba 0xb6e2f581b90c02 0xb6c35682bd0d7d 0x11c430a42bd820e) (w 0xddc22b815f062e 0x13cc17484b104ca 0x1c342d5818b0b0e 0xea4306838d017a))) (q (q (w 0x41c453845f0c2e 0x115c10642db8372 0xb6c2fb82430c2a 0x117c30b8091071a) (w 0xb9c0dc8107114e 0x1692106c3a3065a 0x4c0fd80690296 0x6bc14b82d103ea)) (q (w 0x7242bd815f034a 0x47c12181c70c2a 0x7a41b48079000e 0x229c22f86170122) (w 0x83418f81b9020e 0x15ec0ca86148027 0x85c30082b1034a 0xb9c10680130bee)))))) (q (q (q (q (q (w 0x25c1d1831f065a 0x6e408388a70c2e 0x4e08382b9083e 0x229c2c1412b8256) (w 0x6020cac013020e 0xe8c04880050706 0x6e40ca80130256 0xaf406e84b08257)) (q (w 0x161c09585f7042e 0x4c1c686170e1a 0x229c0dc81950c02 0x37616c8013820e) (w 0x3742fb82170e21 0x1afc0dc85eb12ba 0x37630081070026 0x14f4279895b04c9))) (q (q (w 0x41c00986bf000e 0x6e4300821701ba 0x13cc00840dd8156 0x9dc27580f90b56) (w 0x85c353860104f2 0x180435f86170352 0x2ac06e829d0536 0x4c15d81b9042e)) (q (w 0x3da008c601020e 0x9ec06ec0af0292 0x4404c809b0bae 0x4c0ea86010372) (w 0x6e403c8155020e 0x4416c85f68023 0x4c14c40118026 0xacc29983270022)))) (q (q (q (w 0x4c35f811f055a 0x4612c8011020e 0x4e08382590559 0x21a2095c0111259) (w 0x1c09585eb0fca 0xb72095c1070022 0x1d220c0c1070022 0xb2c16941958022)) (q (w 0x73424541a982b6 0x61c102836b093a 0x7cc0f4870700ae 0xb240ca85e50ae6) (w 0x4c0d4815d0476 0x16a42be84fb0a8a 0x17dc05e83dd0c2e 0x18341c68181023e))) (q (q (w 0x19242b1812b0752 0x4e08380110c12 0x15c2f5877f0b8d 0x12640098609125a) (w 0x47c2fb80bd07ba 0xea4306838d0302 0x4432485630256 0x1ea2009c259020e)) (q (w 0x47e304861507ee 0x9d40d985970b15 0x175c0a4817911b6 0x2c4008811e8257) (w 0x17ac09585d70c1a 0x6e4008860900ce 0x93c397411f84b2 0x10c404c8131026e))))) (q (q (q (q (w 0x1e40aa809b029e 0x96400981b9020e 0xbc036412b8182 0x47e095811e80db) (w 0x78c03687d1083d 0x53c2188131025e 0x24420e412b8136 0x41c07084310256)) (q (w 0x372048c0130c02 0x3762eb85f70a66 0x17dc10b80bd0122 0x6e40098601023e) (w 0x25a410a40918c1a 0xea40088107000e 0x26c0aa40118122 0x1e400880dd0b0a))) (q (q (w 0x6e40098601020e 0x4604883a904b2 0xe442fb85f10165 0x16c42a3409184b6) (w 0x52415983288167 0x38608285b501bb 0x38430081490225 0x44e00880e18c22)) (q (w 0x30c1d583ff07d1 0x11f4300411f8c1a 0x13ec2a2866d0257 0x13ec2a2812a8303) (w 0x75c28388ec8257 0xafc30e81810256 0x47c27085330a6e 0x96c00281130bae)))) (q (q (q (w 0x1d401780728227 0x194403ac38500a2 0x12da0cac5d70303 0x1b7c1d5815d04a6) (w 0x9bc139860d0322 0x175c11880ab0162 0x19e44c084b68323 0x6a611883ab0a4e)) (q (w 0x9a42b2851702e5 0x12dc1c6809511ba 0xfdc31984bf04da 0x175c14581a90c1a) (w 0x44c2fb82310022 0x1e0421180b2835f 0x180404381370576 0x12dc111809504d2))) (q (q (w 0x26c11880110c22 0x6bc08985f70182 0x1b3409182e68167 0x12dc04a83a50806) (w 0x8c4059809b0ca2 0x17dc31e82750182 0x1c6a059c1af0226 0xacc34786b7021e)) (q (w 0xe143658601067e 0xcc01780f10cda 0xf2c073809908a6 0xf2417182e5074a) (w 0x8c400380050cc2 0xa3c14680c10136 0x17dc31e851f0166 0xbe00881af0226)))))))))) (q (q (q (q (q (w 0x2ce30080870a85 0x160405881a90c19 0x18042eb828b0576 0x53c0a18011010e) (w 0x16412b40b1805e 0x5442e380b1019a 0x3842fb4059805e 0xbc0a785d700b2)) (q (w 0x21c167402f8022 0x180415d86010022 0x30414f85d680b3 0xbc00886110156) (w 0x26411b812e8163 0x23742eb809b00da 0x1542b185c702a2 0xf4c1c880b10c92))) (q (q (w 0x8b406685eb0c22 0xbc0088059020a 0x147c16581308133 0x2c6082809b029e) (w 0x128204fc09f0525 0x112c058809f02a2 0x1e14375896502ea 0x17ac04c860d12d2)) (q (w 0x1402c822d019a 0x183202cc02f000e 0x182423d86a312a6 0x34407180768133) (w 0x22ac2294077870a 0x264351849707e2 0x764137827500ee 0x25433682cd03ca)))) (q (q (q (w 0x14097880b0126 0x26c0178011000e 0x88c0a180c100da 0x16432881490bae) (w 0x1fb4223812280ef 0x30404d865100ee 0x16602c81490bae 0x17c4300858702cd)) (q (w 0x1b34423866d0abe 0x1642fb800507e2 0x184401783910136 0x112405640778022) (w 0x114c1e888788127 0xb407781970126 0x24e0a782cb02ba 0x26c432806d0311))) (q (q (w 0x30c0ce406d829e 0x1b4165809302ba 0x44082817f0976 0x1b52036c09b005e) (w 0x14e430684230d16 0x21c15d82170d2e 0x44308806d0c02 0x53c2f880590bee)) (q (w 0x1dc306406d805e 0x99a036c06d07fe 0xfc41ff860d017a 0x1642fb80110c22) (w 0xd7c2294077805e 0x13c0c440938872 0x14d42f582b311d2 0x14cc32885f100aa))))) (q (q (w 0x108c2e38059005e 0x26c03b80931022 0x53c082806d000e 0x14cc32880f6809f) (w 0xbc05e804f0c02 0x13e03680590bee 0x67401983130fc1 0x1834019c0c3131e)) (w 0x53c0368077009e 0x4f800a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,6491079259499060025380550817792010),(8,1794195),(9,14698373267),(13,8523377664982630064242),(20,65289927187896921448718471),(21,65289410570967669760229511),(23,10537295986),(24,995415378846400626),(25,534855082637753817925621514374),(28,34457595853725325345546272),(30,8670951602177062469658),(34,127008090284239),(39,10537345171),(40,113811332997265),(41,66496713050082214595928203),(44,12282208403),(47,1035941176207073312),(50,126456051392544),(52,2877899250978227568646),(53,963884132261617799),(58,932333094333259921),(61,102265051635759),(62,7718404188),(67,14631256091),(68,544750443698991235197847158899),(71,8338914727845095194738),(72,517963990765592601),(78,4381463517766556177396218415202451),(83,4462655047742850250367179798225035),(84,534854175943384603354314457224),(89,119859250126873),(90,213858702778378),(95,118477903405421912725274630),(101,972895731307700371),(102,12550856879),(104,990910679170097297),(105,8523292077347652821106),(106,12618090910408166268998),(109,4243016879570935824406),(110,12684025881),(111,129208120197234),(124,213858971246598),(126,995413179554685074),(129,3320769749525998034962),(131,14698111123),(138,544759510679549847462585991314),(139,14228791503),(140,977399330532171927),(142,1072090530620873365907048841248),(143,84122505461846),(146,126456051392551),(148,113811735674913),(149,12482707495),(150,56826191963904516446953612),(154,972895730905194647),(155,66497783078335928956305556),(160,157232310468630),(162,10470228001),(166,986406530055790790),(170,102265051308050),(176,7859263322892843270280),(181,95667175751712),(183,96768768680071),(185,1288149352678883415),(192,932333094333259809),(193,8486322025807343886470),(194,1245217),(197,47834259308566),(198,172629432950834),(199,127006882013353),(200,824242304558448663),(201,109962371203209),(202,932333094332276760),(205,265743168031686678),(207,8597155625830064529556),(208,1908873),(209,409860005442093078),(211,8117481709478490570891),(213,481918149437284378),(214,34458186293667916167774230),(216,32038452901873012317683722),(217,1950154857059385376),(219,96218878451851),(221,8486497688185728516296),(224,1058472920454709362),(225,238056751153184),(226,66498594847663513257779247),(228,1053944579131490442),(233,1035930730847658123),(237,16443408553),(238,986407079609893021),(239,544757696995631995089851752600),(240,7674750846158937096327),(243,8744747595017273712788),(245,6936818031165765992494),(246,13873563895874768879689),(247,120410953375858),(248,321),(255,12214198304),(256,102265050824736),(257,481917597869359121),(258,1918682085339255078928),(259,98967926202513),(263,50031738748950),(264,1058470172011749515),(269,17531416866987303042629638),(270,282266651374322594358569009170),(272,1017931727379685490),(274,100617462112370),(276,102816485367922),(277,129205167055002),(279,102816619585650),(280,100617327632498),(281,102816350888050),(282,1040445326731444279),(284,8523413677836462268531),(286,1058472918307430514),(288,127008761045127),(290,15503909071),(291,8523229028602338467990),(292,129207784399023),(293,175925887426592),(294,1017933926873358450),(296,7969808679346279465096),(298,66497598520821549844570252),(299,102816619053134),(303,127007485247511),(319,1396172513025007638),(321,39383146313377974085705904191471501426),(323,1058466873409724530),(328,103916265455784),(336,8523364134390055624818),(340,1058472920454586482),(343,6936818041062712983666),(346,10402136086),(347,12214304800),(351,1950106471165780000),(353,1945603423374819383),(359,824191721117319194),(362,2066283061724913549334),(367,981847947866726479),(373,12766687180113188610067),(378,120409073868934),(391,127008157278374),(396,1049460223642288242),(397,50032745381907),(400,225331384385924658206475477010),(402,226505502818333),(403,4026990624),(410,1053963273782313099),(420,1053962173465280683),(427,129207784546474),(428,102264782405689),(432,481935193277063238),(438,1504317188130594886),(441,896319142465953906),(446,8634067138824910782578),(447,7637875372410832879761),(455,27506272503542194532073478),(457,539807147055739804713321906291),(462,118211795902578),(464,120410819158130),(467,134704470073458),(470,120410684416114),(471,47832514355238),(473,8486470650642897944723),(474,1058472919313989746),(479,1017933926738837618),(484,16443449524),(491,12618036865563303231567),(492,1540279456911474710),(493,1540279456911376406),(494,1540278906820018198),(495,119311441748175),(513,923324245609709713),(514,10200997911),(518,124258908258418),(520,1558295504352788506),(528,8080637785666051260531),(533,4021809092317688692764),(535,517964538440843293),(538,129207784677578),(541,118210990121095),(543,12765628834750780792858),(544,1035949424760234190),(545,124257364500594),(549,1040453024387145843),(550,1058470169796796570),(556,129208120270962),(558,15436898419),(559,15705333875),(561,977393278989377552),(562,1288147144863383578),(563,1049459124130234482),(564,986391134678147211),(567,4462669917834470966809689838526609),(570,1040455773166362759),(572,3874280172425214066732),(573,1053962167290355791),(575,127007485976711),(578,10201727009),(580,63228496011351),(582,115456573587507),(585,584378731273512074013100851360),(586,134155586650226),(588,126457662332999),(593,130307832676497),(596,65894464024291018871464051),(597,63779392733266),(599,63779392602162),(601,134155586912370),(603,134154512908402),(604,842271545871089778),(606,1017933926604423282),(611,124259042738290),(616,6936818041063652671602),(617,6980042808),(620,856711332602670283501880361034),(624,432),(625,213856219643910),(626,1017931725836279922),(627,216055242899462),(628,11812519982),(629,213308745809960),(630,34456636623030742931537938),(632,1058472920253874290),(633,3449143),(634,8043753311868605218931),(635,3514655),(636,3547451),(637,413),(640,968374537346556018),(642,3514649),(651,3547423),(652,8117553798412569755763),(653,4021867631414115401768),(654,102266795671609),(656,1288077325875019802),(657,48384350666807),(658,6863013045421294633075),(660,1058466323318284403),(661,71031291772857637833588850),(662,170427993702438),(664,34456525915544701768908806),(665,1491001),(667,3547447),(669,32989308665882),(671,175925820317728),(676,517962339686219808),(677,3547457),(678,13825851536),(679,64987289796530653948436616),(681,3099395317540793450536),(684,3514703),(685,186368428949510),(686,8080646800015688802418),(689,3514711),(694,3514715),(696,707150362641645626),(697,1277985),(698,8633918497494601515146),(699,3449191),(700,1058466873409683663),(701,517972787932512298),(702,3481963),(703,8634058125025498710151),(704,270246766115504150),(705,1053958323832209555),(707,3416435),(708,3449203),(710,127008023109782),(712,990912325082046578),(716,120410483581133),(717,571983612963129055019895357466),(719,7718273084),(720,6899902034917157068915),(722,4026925088),(724,424),(725,420),(726,3691380768),(727,71032915275520298536501362),(728,126037084249176273226006554),(731,2147696662),(734,113259361976353),(744,117659959230487),(746,126454038577185),(752,986407080079450226),(753,66800826099905187386892428),(755,12483526717),(760,958579),(769,1099002566443196530),(771,128656685744175),(773,981902378725490711),(777,481935193209544730),(780,837758051913687098),(782,1396163716999208998),(783,8670987648569557074094),(784,119856431841313),(785,8338874179505261527154),(786,32989040033817),(787,3221487645),(788,1288079525166710806),(789,981886985562406939),(790,986406527370879090),(791,102816283074587),(792,6567554351181762887706),(793,7785349176),(794,127008761249990),(795,1058472916428152946),(797,968391028141899890),(799,986407080079573106),(800,986406526230118514),(801,129205167055014),(802,8338910223695174844530),(804,428),(808,1179681),(812,986405429805555859),(814,13893157009),(815,175925820325936),(817,116560246309013),(818,118211527385238),(819,2629947),(820,3416379),(821,65288156192370657376477319),(822,102814874558598),(823,63777781989405),(824,121510733422799),(825,1040455773166624883),(826,1017933924591100018),(830,7785363769252576936051),(833,968388832742522994),(834,569518312461471699435135221875),(835,124255217016946),(836,127005875364010),(837,118211795427475),(838,846779546564911218),(840,70730056608798486438461555),(842,11745411121),(844,118211460325511),(846,1058473471284396146),(849,7718240312),(850,6899902032168378056819),(851,517946396499173398),(853,203417369329714),(854,1058466873409659027),(855,129207784136843),(860,11745444009),(861,11585073225236054728730),(864,11678122033),(866,127007553347785),(867,950359589014364275),(868,118211393167510),(871,121510733488343),(873,118211594215559),(875,96768768565387),(877,118211795796118),(878,14564384972),(881,14832853192),(882,851278747609153692),(883,103916332548273),(884,120410617634973),(894,14564294809),(896,30790016974870),(900,109412682498185),(902,416),(904,3959832618),(906,3209985700644520198170),(908,129207784661199),(909,32989308600346),(911,118761685926023),(917,100616454479923),(921,986406530055225478),(924,1040455772629557383),(930,1058466323049701515),(931,1396163716999209010),(932,1687726),(933,8707921672962785788108),(942,1058466873409249419),(943,842269349062525062),(944,127008761258150),(945,16443408573),(946,6899884020518647644294),(949,972895730502393991),(950,50031738871840),(951,3758489632),(954,3959816224),(956,517946946456313882),(960,175925820325920),(961,990912328638898323),(967,120410416431258),(969,129207314809039),(971,1040445877025063113),(973,8670987639222433071242),(978,963870386016690230),(980,463919145969901590),(983,127007486197895),(991,114363102470279),(994,1044962121572802695),(998,1040432130981044275),(999,1950089428668301334),(1005,8375664079363223412871),(1006,117657945956491),(1008,118210788794518),(1012,21475270688),(1014,14832697501),(1015,222104838873135),(1016,102816485294234),(1018,113261912653878),(1021,1035927981598785670),(1022,109413152407687),(1023,120960977551507),(1027,71032730812578761746538634),(1034,127008761233447),(1035,972895730300936330),(1036,517964540790104090),(1037,98416425255046),(1039,1053962173465280650),(1044,1441248099434954784),(1046,1040432681274695830),(1050,1425487),(1051,203421664567378),(1056,1040450824827379878),(1057,13893189777),(1059,1540279456911474743),(1060,12483526683),(1065,102816082665626),(1072,837765749569536138),(1073,833266548525547670),(1076,8634062630277010899082),(1078,127005338452103),(1079,1058470170803527855),(1080,1058448728514551943),(1081,121510666248348),(1084,14228791441),(1085,96768768532615),(1089,990912328639144093),(1091,15638143144),(1097,117112015798416),(1098,972895727415115923),(1101,15637799081),(1102,1053962173465305226),(1103,66498484158208914712928410),(1105,65288783476248604570755208),(1106,1044962118284271751),(1107,129207314800794),(1111,127008760987814),(1112,8707921672960638042284),(1114,109412029908202684592807978),(1118,121510599254173),(1123,990912328102273181),(1127,12765664862997775466522),(1138,842274846889312426),(1144,175925887426585),(1146,118207768879242),(1152,118761685672083),(1153,842273747645841542),(1155,127008761045158),(1157,70730646931628243549544618),(1159,11878760480),(1160,14698537165),(1163,995381839580504201),(1165,27179474962),(1166,127005875363883),(1167,12766200861172756504635),(1170,103916131229862),(1173,129204361732241),(1174,1687599),(1175,12215058489),(1176,100065222270992),(1177,1278013),(1178,14631010331),(1179,113262180384815),(1180,1040455771018879144),(1183,7674768860558251925640),(1185,175932329885728),(1186,119859250946183),(1195,98967926169768),(1198,128655343083563),(1207,7018293144695921571928420030791706),(1213,113259898847265),(1218,65289853522512868277403784),(1219,10470162465),(1222,1040432130981847179),(1224,1441251946517626912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15648080dd0559 0x22f42a482b30111 0x244306406d87e2 0x44048861080ef) (w 0x175c02c85f7005e 0x1542fb4089809e 0x524059810500da 0x44044860d0a66)) (q (w 0x175c01780590bee 0x41402a406d809e 0x175c008844f0166 0x1b402c85f7009e) (w 0x21c10b82d480ab 0x15403b406d8c02 0x1642fb804f0bae 0xbe0088611005e))) (q (q (w 0x10a42998573085d 0x4401785e50c22 0x19cc496404f84b6 0xf42f583b308be) (w 0x15cc0088935019a 0xf403c8154807b 0xf6017804f0bee 0x18341c885f10cdd)) (q (w 0x442f28611007a 0x2f42c0403d805e 0x16040c885f680ab 0x24d406c828b0c4a) (w 0x24cc01e85730022 0x8c43184059805e 0x17dc299805480ef 0x1642eb811f00ee)))) (q (q (q (w 0xf42b989330852 0x184401785e5126a 0x30c1f4402f8022 0x4943e784e0807b) (w 0x81202ac5f70bd6 0x23c43b7823f039e 0x5940b1814900ae 0x182430a826304c2)) (q (w 0x138429b84fb0a8a 0x17dc05785f704f6 0x1de066874880b3 0xbd4320407980b2) (w 0x11a437282ae8113 0x1824033862d0bd6 0x1b8c2f0855d0012 0x1ba4008841d0d9e))) (q (q (w 0x17940a382b503de 0x24605581ef0dd2 0x1b3c180828708b5 0x22431f83ef049a) (w 0x982044c1ef0122 0x12542fb8213015e 0x18cc27984bf0c06 0xa2c1f8845b0b56)) (q (w 0x130c16284788123 0x134c3198327098a 0xd1c1f881c10c2a 0x6142eb828b0dba) (w 0x2bc2fb409387fe 0x152c159800d0d1a 0x1384193850509ee 0x6c00480370c92))))) (q (q (q (q (w 0xfc401780890122 0xffc0c285d70516 0xbf402c40378126 0x210c0b5405986e6) (w 0x17dc0e9833104f6 0xda4364825705ce 0xbc02c800900f2 0xdc1f4839d07da)) (q (w 0x1d7c0f8882880b3 0x9ec41a8079805e 0x11403b86090bee 0x2242eb80590036) (w 0x13644a14059806e 0x152c159804b02a6 0xc9c03c86c10ada 0x14cc2d6864909c2))) (q (q (w 0x12e01780090bee 0x8bc28080d304e5 0x185c17383230096 0xfb430881c105ee) (w 0xdc1f4839d071a 0x12e044860900b2 0x53c27d83250bc9 0xc14184866508a6)) (q (w 0x22430880310096 0x12e02c803707da 0x95c0e980650bd5 0x240258369008a) (w 0x17aa025c037005e 0x17c2d680598d2a 0xdcc17e801f0bee 0xfb4044804b0036)))) (q (q (q (w 0x21e4328404b806e 0x15ca02fc14308a6 0xc436480658fda 0xfa41ce804b00be) (w 0x207a01bc089006e 0x175c13d805510e2 0xc063801d0036 0x17dc01b80ab0112)) (q (w 0x116a00dc36904ae 0x2404684e50a56 0xda412b803703a6 0x14cc02a404b8036) (w 0x95c01b80ab0096 0xbc067404b86d2 0x6c02580450232 0x6e01b836904ae))) (q (q (w 0xf84319848d0e01 0x1d92025c0ab07e2 0x6cc2b9802f0cda 0xc402f40558e3e) (w 0xc9a02fc0890036 0xe7402f81410c5e 0x84c131815f00aa 0x138438084f709e6)) (q (w 0x14cc02586490b56 0xde2fb80370156 0xdc2f5801b1259 0x77a00dc01b00ee) (w 0x5f4292403782b6 0x15619c878e8097 0x17aa02fc90f0dad 0x17e2f3805f00f6)))))) (q (q (q (q (q (w 0x5141c2805100e5 0xfc02f8143130e 0x42c02a403f80aa 0x44402a403f807e) (w 0x14fc2ff403f807e 0x1ab400440518bea 0x7bc20e4055807e 0x1de0e485ea80bf)) (q (w 0x1dbc162828909d5 0x13ec2a287e90b4a 0x1ee033897a80f3 0x7dc138819702b9) (w 0x5dc001886110c6 0x2260bb864304e2 0x7ec3b7877506b1 0x190c04480c503ee))) (q (q (w 0x1cac388409182ee 0x15140a485cd0cbe 0x7e40d2809109f6 0x22406281f703f6) (w 0x16da044c1770c86 0x97a048c53b04ba 0x180410b806d0e2a 0x1164311406d810e)) (q (w 0x26610985b08127 0x35a04dc4231031 0x28c45180e507fe 0x2b6123882c813f) (w 0x92a058c0571261 0x86a059c6bb0cce 0x30602e820f00c6 0x2fa067c92b0bd5)))) (q (q (q (w 0x18a403180bf89ce 0x11fc2f540d380ba 0x37614086a281af 0xfa206dc0db126d) (w 0xaa070c0a9130a 0x1da015c401018e 0x1b741438485038a 0x1b4c2f0800307fe)) (q (w 0x22f40f785731106 0x51203bc5730bc2 0x38e21886e30876 0x3be242893f0db9) (w 0x38c22983ff028a 0x95420140f78286 0x3742fb410f809a 0x1c2400a83ef0cfa))) (q (q (w 0xdc0ae810f021a 0x3dc012819300e6 0x1b740a28485009a 0xffc2eb83f907fa) (w 0x1dc0a1845307e2 0x10ec3f6407781c6 0x1fb206ec14308a6 0x374242845303c2)) (q (w 0xe4c18c40dd8286 0xbe4013831d0d32 0x114c21b87ed0ed6 0x1dc0028143090a) (w 0x1fb4093802a804f 0x50c06e802708a6 0x31c01180e0804f 0x50c0138145130e))))) (q (q (q (q (w 0xae1ff8027800a 0x5140a180ef004d 0x128c1b340dd8056 0x43c4a28643068a) (w 0x1cc01b820b02ba 0x1a6406e80250326 0xff436e88bd009a 0xac0a2848507f2)) (q (w 0xc0a18077004e 0x643f08484804b 0x1b6c43c4027802a 0x9400c8015004e) (w 0x7e40cb8956802b 0x7c2a6801983ee 0x45c12880ed0fc2 0x31c07380a510f2))) (q (q (w 0x9400a814307fe 0x31c1ff80e1030a 0x540028143030a 0x1532012c009002b) (w 0xb3423680c90306 0xc5c18686650dce 0x21e4051838b0266 0xe6c0d383530082)) (q (w 0xffc2298335083e 0x42c02f845f002a 0xfc218875d0286 0xf1419a4027804a) (w 0x1214024812f014e 0x94085875d004e 0x962b981430862 0xea40a283ff0079)))) (q (q (q (w 0x9c2188782804f 0xd2012c0250752 0x9e03880730332 0x181c07881ab126d) (w 0xfb418286890bd6 0x45415980150192 0x9421b8143014a 0x39c01682908057)) (q (w 0xd842fc402d81d2 0xba430381ab0ae2 0x5406d839d07ce 0x27a01ac5f701e2) (w 0x1b5c166806f049e 0x2940298007036e 0x17aa01bc879086e 0xb40558037006a))) (q (q (w 0xacc02184970056 0x11bc08a805303ce 0x540a18437014a 0x1c1c4837b004a) (w 0x6141c386dd10f2 0x32c00440078ae6 0xe1c00a88790dba 0x2341d381368057)) (q (w 0x206c00484b70142 0x21e436e839d07d2 0x9400a81430062 0xb60038573070e) (w 0xac2fb804f0011 0x1944003802d002a 0xae1c28650800f 0x4d43644007800e))))))) (q (q (q (q (q (q (w 0xd622987ed005b 0x50c242898707fe 0x114c0168064806f 0x6aa016c0070286) (w 0xffc016403d8576 0xdfc36e8034805b 0x50c01b802d028a 0xa2c351402d800e)) (q (w 0x1804211891e806f 0x15b401b83f108a6 0x9a020c1430c92 0x9e1fe86dd009a) (w 0x104026c03108a6 0x175c4bd8025002a 0x12140a28143000e 0x540264041805a))) (q (q (w 0x50c003802d004a 0x1f2026c485028a 0x114c24984230936 0x13422e803707e2) (w 0x940a185d70082 0x2201bc02d000e 0x153c32880710092 0xb8443984f50626)) (q (w 0xffc22981bb0882 0x1c01280150286 0x114a020c037005a 0xdc020803107fe) (w 0x1c0128143005a 0xc42258572805b 0x1c012814308a6 0xffc012c02d008a)))) (q (q (q (w 0x12140138024805b 0x50c003802d028a 0x245c04e4007802a 0x25c045845301ce) (w 0x1a2c1f48879012a 0xffc00381430186 0x22012c0150012 0xffc01289870066)) (q (w 0x560c280150286 0x14c22980a510f1 0x9422485e2804b 0x1c0a181090092) (w 0x114a003c3ff002a 0x126c3a540158056 0x9e0a58930804b 0x15cc32880070309))) (q (q (w 0xfb41ef83ee800f 0x50c0b083b0805b 0x6d42f54031800e 0xde42985ea8067) (w 0x17aa020c2410bd5 0x21bc2f540458456 0x20b40568018809b 0x8e449c401982f2)) (q (w 0x14e0088008809f 0xfc409c809b08a5 0x158c0a180d50316 0x25ba032c3910c92) (w 0x2f42fb406f8a42 0x1ce0fe811c80e3 0x6203bc1f50bd5 0x166a03ec5b70156))))) (q (q (q (q (w 0x1f340c6408b8156 0x18a428886690346 0x22e08082bb0116 0x25e2fc853f0bdd) (w 0x22e3b6808b0bd5 0x26e033807d0bd5 0x17ac2568455009d 0x3ec12d80670182)) (q (w 0x13043f4813f0136 0x1c342a585870136 0x27604585f909c2 0x40415d87790bed) (w 0x276308809d0c02 0x180204fc4910d11 0x1b2045c6110116 0x22c04e85f70a66))) (q (q (w 0x136c1ab802480db 0x1c6c2ce8455034a 0x11ec15d84fb0912 0x180404386110be2) (w 0x1c3068609004b 0x9f4353409d80da 0x28e03a85d68143 0x15ca053c1430329)) (q (w 0x5240a186510146 0x1b604e806d0147 0x83c05e82450c19 0x2b60e184e0813b) (w 0x30630480870136 0x304300809d0bed 0x1634305409d8116 0x17cc13e819b0156)))) (q (q (q (w 0x304045809d0bf6 0xaec48e871a8117 0x2494096409d8202 0x81c02180490fba) (w 0x7dc0e486890032 0x274300401982f2 0x17ac01e86068087 0x180408080df0086)) (q (w 0x6441a403d80da 0xf4302862101be 0x1b42b980070286 0x4ac30e403d8116) (w 0x14dc30685f70a66 0x22c01e800709c2 0xf4051808a807b 0x17ac04f804e807b))) (q (q (w 0x1abc233404380ce 0xefc135881b0d3a 0x12622c81c10552 0x167a027c7af00a9) (w 0x15621184310bce 0x15420f80f10135 0x3cc04d40558bf2 0xf421886090bca)) (q (w 0x2244c6800880db 0x1b420f87ff0e92 0x1824021803d00aa 0x3cc05585b680ab) (w 0x1b3c17b85e507da 0x1b601e86e30862 0x179c07980b30bed 0x1ccc1f440898bca)))))) (q (q (q (q (q (w 0x10143f083ff0602 0x1d7413e86a70156 0x1b401e80890bee 0x40a036c0550c02) (w 0x16dc380811b0432 0x17b428e80bd0402 0x282044c4070bf2 0x183404485f7017a)) (q (w 0x15601e805500da 0x10b421a80fd09e1 0x55c458406d88b2 0xed43b088af0506) (w 0x1e6c004833302fa 0x8f422c86750092 0x19d403682110113 0x15422c803d0092))) (q (q (w 0xe8431b80928093 0xb0a045c459097a 0x186422982bf07e2 0x16ec43c83270bce) (w 0x17e42f6851d00ae 0x17dc13e819a813b 0xe341d6806d013a 0x1834038808b09e2)) (q (w 0x1540248459011e 0x19c43cb4049807a 0x12419b804f0dc6 0x10c28c4049807a) (w 0x16f423184531126 0x1794218814b0286 0x1240038529028e 0x3140254043807a)))) (q (q (q (w 0x1560c280488097 0x21e432c804b0011 0x1d7437e84530712 0x50c02180550862) (w 0x1c29481470bca 0x16ea021c03d0092 0x12e2fb80270d4e 0x39a02ac92f0d4d)) (q (w 0x24011866b114a 0x21e40528659033e 0x1d7437e84530712 0x12c30080550862) (w 0x50c02185f7017a 0x51c2f2814b0c1a 0xf402480070a52 0x10c19b804e8087))) (q (q (w 0x1240a385e50862 0x205430e4043807a 0x16ac0c584f305d2 0x1c42fb8459004e) (w 0x24c1c680070c1a 0x10c42c8875d0112 0xf402481470bca 0x90430f404b8086)) (q (w 0x12c43c84530b5e 0x50c044808b0012 0x10c42c8875d000e 0xf402481470bca) (w 0x45a025c04308b2 0x12c2bc87930742 0x51c2f284310086 0x722021c049007a))))) (q (q (q (q (w 0x14a023c689008e 0x12601e803f0e72 0x10c430488490135 0x3c4023841e8097) (w 0x1d24023c17900fa 0x12e01e80430096 0x1c0a180190ca1 0x10c02587490ae6)) (q (w 0x6422f80488033 0x1b1437140498086 0x12e01e80190ce2 0x25743ba82bb00e5) (w 0x11c2f584e10c02 0x124021804b04b6 0x5240534047807a 0x6600c80470252))) (q (q (w 0x241c2f54047815a 0x1802025c15f0093 0x2f42fb85330d4e 0x642fb80070c1a) (w 0x76c240404f808e 0xba41c68473096e 0xfc41878523108e 0x57c328887903ba)) (q (w 0x158c27982130c3a 0xdf432485ab0e02 0x15cc2188533017a 0x1c30685f7009e) (w 0x6401e80470286 0x10c400a40438086 0x10c02381430ae6 0x5641e44015807a)))) (q (q (q (w 0x11cc1c68481096e 0x57c4208235108e 0x158c27982130c3a 0x2f432485ab0e02) (w 0x10c00a803d87e2 0x18342fb804f0a66 0x5600c8047000e 0xc9c14281870a35)) (q (w 0x136c0e8859f069e 0x130415d84fb0b3a 0xeec2a940198eea 0x185422b84ab03da) (w 0x136c1a781d10032 0x16742bb8187050a 0x1dd4193859f0b1e 0xaec26084fb0b56))) (q (q (w 0x14b200cc0150c02 0x156c1cb404382c6 0x180415d82ce808f 0xa240d8404f810e) (w 0xaec3ba87810e36 0x120c033805d0c02 0x21c27d85450fd2 0xcbc341837480a7)) (q (w 0x2bc2e6863b05ce 0x2ac01682f10bda 0x1fc01d80be805b 0x14fc29d871b0516) (w 0x25c01682bb0f02 0x21c2db800f00a6 0xf4c02784fb0a8a 0x5a4298402d8032)))))))) (q (q (q (q (q (q (q (w 0x148430e874701fe 0x17f42fd85ed0a3a 0x872029c019002a 0x16dc29d871b016e) (w 0x1e0429f82890c56 0x13c02982bb0eea 0x151427b84f30fd2 0x183427d86490b56)) (q (w 0x11a016c019005a 0x10fc18d8411084a 0x3c2b6805d0646 0x982023c5b70c92) (w 0x13aa02ac27f09da 0x2e405a85310086 0x10e07f80fb00aa 0xffc0a786830069))) (q (q (w 0x2ac05780970b9a 0xb1402185b7008e 0x14743f4824b0bce 0x13cc2fe85fb0bda) (w 0x13ec2a280510b56 0xf4c027802d002a 0x14fc31540358032 0x1a406985f28087)) (q (w 0x24403f803b001e 0x16dc29d871b0356 0x24bc06c80430406 0xf4c01a82bb0f02) (w 0x1514028864909ee 0x3e027802d09f6 0x17da016c7e900a5 0x183401680430a42)))) (q (q (q (w 0x151427b84f3001e 0x13c27d86490b56 0x138c3f78078801f 0x15143f4805b1236) (w 0xa2c193402d89f6 0x3c432080c90bae 0x101c0d68614806b 0x13ac0e5815c8077)) (q (w 0x9bc07c816d044a 0xec05580bb04e2 0x1dd40c380670bd6 0xaec193828504ea) (w 0x136c21584dc8077 0xf6418583f3099a 0x12f4263838d0316 0x158c20388a708b6))) (q (q (w 0x4fc27d859d0c92 0x1834193803b0c12 0x5407880f3006a 0x180415d800f0032) (w 0xa1403f821c801f 0x16dc29d871b030e 0xaec12d8775064e 0x3e00c8601001e)) (q (w 0xb14041827f09d9 0x16ac193870109e6 0x3e00780ac8033 0x3c00380250c19) (w 0x4ec00740258c12 0xc7c0158374806b 0x15b4003860d119e 0x9401a86110c92))))) (q (q (q (q (w 0xfd41c74025801e 0x4f4031805d0f52 0xae003860d0822 0xf5c0c583f50641) (w 0x109c212802b0812 0x19242b6856305d6 0xae003860d05da 0x63200ac0150c29)) (q (w 0x180401582bb0132 0x138427c870d0c12 0x3c0128015006a 0x50c0c08172804b) (w 0x942b980070c1a 0x1844007864909ee 0x7741b6841a804b 0xf6c1ee83f1071a))) (q (q (w 0x50c176813d0862 0x158c2ac80070c1a 0x179400a86090c92 0x56012800f028e) (w 0x7742cc86fd0bad 0x179400a8651070a 0x3c0a481470286 0xffc202400f804a)) (q (w 0xde43fe87fa802b 0xae18f857a804b 0x17aa01ac1bf0bd5 0x7e42f5403b82f6) (w 0x11e0de85ea8087 0x17aa027c1710bd5 0x1ae42f540518412 0x1560f4858280a7)))) (q (q (q (w 0x17aa031c7db0bd5 0x16842f540698ff6 0x1ce40385ea80db 0x17aa03cc6430bd5) (w 0x226c2f5407d90f6 0x2260b785ea810f 0x17aa045c8e50bd5 0x7a42ba408f89a2)) (q (w 0x24e23a85ea8123 0x1a4204bc7c50bd5 0x11342f5409983d2 0x27606685ea8137) (w 0x17aa04fc86d0bd5 0x14ac2f540a19216 0x2960e985ea8147 0x17aa053c2490bd5))) (q (q (w 0x1d7c2f540ad90e2 0x2ce15785ea815f 0x17aa05ac1b30bd5 0x1c3064025804a) (w 0x2e615985a4816f 0x2d205dc15f0085 0x2ec13240b584f6 0x2fe1d6840c8177)) (q (w 0x92060c295001d 0x95c0078035066e 0xda419b804d08ba 0x11740534025801e) (w 0x114007404d801e 0x1b43638868808b 0x29e00787f10562 0x4c30a802b0841)))))) (q (q (q (q (q (w 0x89c0074013801e 0x30e114800e8057 0x3a062c2c9001d 0x12e40074035806a) (w 0x326088800e818f 0x3a065c10d001d 0x41400740cd854e 0x356155800e81a7)) (q (w 0x3a06cc2ad001d 0x30410f40db8562 0xce019800e81bb 0x3a023c047001d) (w 0xa8c00740df8466 0x38e165800e81c3 0x3a073c2a5001d 0x18c007405580aa))) (q (q (w 0x1b6036800e80c7 0x3a039c073001d 0xdc007407980f2 0x3a63a2800e806f) (w 0x3a045c08b001d 0x19b400740ed83d6 0x23e047800e81df 0x3a048c091001d)) (q (w 0x231c00740998132 0x26e04d800e81e7 0x3a04ec09d001d 0x1a9400740f784ae) (w 0x28e051800e81f3 0x3a052c0a5001d 0x2b4007406b80d6 0x3ee221800e815b)))) (q (q (q (w 0x3a07ec7f1001d 0x2cc00740af815e 0x3fe374800e8167 0xe2080c903001d) (w 0x6c00740398182 0x660608018801f 0x3f401b805302b9 0x2bc06380be8037)) (q (w 0x148405e8018806f 0x145c2fb86150a66 0x144044401989c2 0x2fe24c818a80a7) (w 0x13a202cc0590b49 0x12a440b40c18afe 0x92c2fb401f803e 0x17dc007846481fb))) (q (q (w 0x41617483488207 0x185430888b50c11 0x42e35780728213 0x1a140218003003d) (w 0x1bc2db860d0156 0x19242b684e10a2e 0x7e1c886108007 0x10e085806d00e5)) (q (w 0x10a039c1090c2d 0x224047404388ba 0x4600880ae8113 0x19c420e410980d2) (w 0x42e17e8377029a 0x69408580130c2d 0x94084800501f2 0x4404d80a68213))))) (q (q (q (q (w 0x362008c10908ba 0x151407e82b3106e 0xe342d5858909f6 0x1407c803510d2) (w 0x1603681090022 0x4608b87bf05cd 0x1b621683a10839 0x116c01b89110021)) (q (w 0x1b401f80250036 0x116c07480a28023 0x17c367871f098e 0x1252012c06d03de) (w 0x6430640378ec6 0x1600280250033 0x17da012c02f015d 0x9406081fb0b5a))) (q (q (w 0x17e0238005008a 0x16a42be81a500e5 0x6c002805f008a 0xde0708036800b) (w 0x94110839d0112 0x64002803508b6 0x2e40594025800a 0x3ac0a7866280bf)) (q (w 0x26441ff88f50052 0x23c06c8199032e 0x11c110839d006e 0x7ec02f801903f6) (w 0x1427d8545004a 0x1600d803508b6 0xffc17e814d07d5 0x2ac29084050c1a)))) (q (q (q (w 0x17dc32484f70b6e 0x3c408380af0033 0x22540574025800a 0x183440f83ff05fa) (w 0x16dc29080ab080a 0x192427b804701e2 0x1401280350bee 0x2a40b0871e804b)) (q (w 0xffc2e3802302a6 0x16dc02b80ab080a 0x17dc30485210c1a 0x2bc011c64909ee) (w 0x1407880cb020e 0x15f40394029804a 0xd401280290b52 0x640344025834a))) (q (q (w 0x66002802501e2 0x32407880230011 0x140658019020e 0x9402680a08033) (w 0x25400140238032 0x13dc037860d07d2 0x16dc05586490ada 0x10141ff80f10086)) (q (w 0x1bc2fb85b70c1a 0x13dc012800501e2 0x8c02186490ada 0x1440ae40038032) (w 0x5c03c4019819e 0x183403885b6802f 0x13dc00181028047 0xe00280f10c92))))))) (q (q (q (q (q (q (w 0x1212002c0cb0ae5 0x22c0ae80e500a2 0x50c062812101c6 0x30c00c8650804b) (w 0x5c03b802501aa 0x1142b980ef015a 0x5e0018035009a 0x3e2009c0070025)) (q (w 0x185c00981a5005e 0x158c08283dc8033 0x184432480bd0722 0x64012c5f7016e) (w 0x640508003002e 0x34200cc0170006 0x261c37e8843082e 0xa648880cb028a))) (q (q (w 0x6401480250141 0x131a00cc003002e 0xc409884b3079e 0x14400e87ed090a) (w 0x57440f889d0332 0x2406180e10182 0xcc2b980fb0c8a 0x1c0a1801b0022)) (q (w 0xc052801708b6 0x33405040118032 0x15cc06580d30c8a 0xc00380190022) (w 0x185a008c01708b6 0xc05381a50026 0x1822009c0170022 0xc05b861705be)))) (q (q (q (w 0x4e00980170022 0x1400f80bd017d 0xc2fb80b70026 0x227c1a040138022) (w 0x3cc00d8047006e 0x116c0a1806d0862 0x4c00b80110ae6 0x14c0ae40118006)) (q (w 0x6c00cc033015e 0x84c0618747004e 0x138429b80fb0c8a 0x17dc05b80070022) (w 0x4c00b845b0006 0x84c06680ba8023 0x138429b80bd0c8a 0x442b980cb01a6))) (q (q (w 0x17dc00b845b0026 0x2740018007016e 0x57402780488007 0x16423583488023) (w 0x5e02080ae8027 0xada00ec45f0006 0x194200fc0d90566 0x15cc062802f0032)) (q (w 0x7e06d80d9003e 0x4200ec0350039 0xcc001801d0056 0x4600f803508be) (w 0xa84180818f00f9 0x1d1c0588608803b 0x183427085370fea 0x23c06b8019003a))))) (q (q (q (q (w 0x4406380c301be 0x84c001804701c2 0x184a008c01b003e 0x17bc2f985d901ea) (w 0x19cc01140198bea 0x3c401a845f0006 0x41c00b401b8022 0xd4008845f0006)) (q (w 0x17dc00a85b6802f 0x2bc046809507d2 0x4407880030126 0x183200ac03508be) (w 0x15b400b801500de 0x3c400d864909ee 0x187200ac0350022 0x138429b827d0096))) (q (q (w 0xc00a80b70bee 0x4a00ac03508be 0x1a1c2f28035058e 0x35c05780ed020e) (w 0xc00a801101ce 0x25c04388868027 0x2ac01040178bc2 0x5c057401b8b6e)) (q (w 0x6a00bc003020e 0xec04b83010342 0x138405a80188037 0xfbc23583ff0bae) (w 0x1a1c046809507d2 0x5c00d80af01da 0xd400880e701e2 0x8c00a80130006)))) (q (q (q (w 0x15ca009c01101e2 0x5e00180d701da 0x98416b82c101b9 0xbac000827d0a5e) (w 0x7ec304805d0c22 0x3b4322800b00c6 0x158c00380e701a6 0x14dc2a586490ada)) (q (w 0x33405b80bd09c2 0x142fb80e7002e 0x5400985730022 0x189a002c0770003) (w 0x3bc2f2800503f6 0xc000809f0022 0x15cc04f80ee800b 0x40018011000a))) (q (q (w 0x14cc30e4001813a 0x7fc05b85f7024a 0xe00085ab09e6 0x1972002c1ff0001) (w 0x19c000400b85d2 0x4e49680008023 0xb404280830d55 0x16ac2c485b700c2)) (q (w 0x1fc04084ae802b 0x5c030802c802f 0x562608001002a 0x401f81010121) (w 0x662b98014802f 0xb8c00482ff0c69 0xcdc22f809900aa 0x6407f843101e6)))))) (q (q (q (w 0xfc00a80070002 0x1ac00b40098026 0x1c6400c80cb0006 0x54003800908ba) (w 0x2c03240038026 0x184432880b7070a 0xe00180150026 0x1e001801101ed)) (q (w 0xe42e7827b0bdd 0x400180670bde 0xc00740098c1a 0x403d80090017) (w 0x16c0064009800e 0x1e942a285030a2e 0xe427d84e10b96 0x4005860d0ba2))) (q (q (w 0x241b480f7125e 0xbcc3f6400b8006 0x50c01e845306ee 0xe142fb8573016e) (w 0xda407b892f090a 0x3600580030012 0x342ea8165075d 0x24bc2fb80b70002)) (q (w 0x241b480f70016 0x1d400940018006 0x400281430ae6 0x380050ca2) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h31 h32 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1190 32),Z2258,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u1 Z421 1),(R u60 Z1404 60),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u1 Z421 1)⟩,⟨(R u15 Z634 15),Z1792,Z3424,(R u15 Z634 15)⟩,⟨(R Z966 u81 81),(R u112 Z2042 112),Z3816,(R Z966 u81 81)⟩⟩,⟨⟨(R Z139 u71 71),Z1262,(R (R Z2328 u111 111) u125 125),(R Z139 u71 71)⟩,⟨Z492,(R (R Z1473 u31 31) u61 61),Z2789,Z492⟩,⟨Z703,Z1854,Z3495,Z703⟩,⟨(R u82 Z1012 82),Z2096,Z3875,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R u63 (R u15 Z2398 15) 63),(R u65 Z227 65)⟩,⟨Z541,(R u62 (R u32 Z1513 32) 62),(R u62 (R u60 Z2966 60) 62),Z541⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1901 u97 97),Z3596,(R (R u15 Z747 15) u31 31)⟩,⟨Z1065,(R u98 Z2148 98),Z3908,Z1065⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R (R Z1364 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),(R u15 (R u7 Z317 7) 15)⟩,⟨Z606,(R u98 Z1735 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z606⟩,⟨Z924,(R u98 Z1948 98),Z3719,Z924⟩,⟨(R u82 Z1115 82),Z2200,Z3955,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1214,Z2281,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z440 65),(R u60 (R u32 Z1412 32) 60),(R (R Z2722 u55 55) u61 61),(R u65 Z440 65)⟩,⟨Z652,Z1799,Z3451,Z652⟩,⟨(R u18 Z982 18),(R u112 Z2055 112),Z3837,(R u18 Z982 18)⟩⟩,⟨⟨Z175,Z1268,(R u62 Z2339 62),Z175⟩,⟨(R Z510 u66 66),(R Z1494 u95 95),Z2912,(R Z510 u66 66)⟩,⟨Z716,(R Z1874 u33 33),Z3543,Z716⟩,⟨Z1032,Z2103,Z3882,Z1032⟩⟩,⟨⟨Z275,(R u82 Z1319 82),(R u128 (R u112 Z2475 112) 128),Z275⟩,⟨Z548,Z1532,(R (R (R Z3013 u114 114) u124 124) u126 126),Z548⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 Z1906 34),Z3616,(R u32 (R u15 Z783 15) 32)⟩,⟨(R Z1074 u81 81),(R u98 Z2157 98),Z3915,(R Z1074 u81 81)⟩⟩,⟨⟨(R u7 Z323 7),Z1375,Z2630,(R u7 Z323 7)⟩,⟨Z614,Z1746,Z3321,Z614⟩,⟨Z937,Z1958,Z3735,Z937⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z4022,Z1129⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1234 u96 96) u120 120),(R Z2302 u61 61),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u65 Z447 65),(R (R Z1442 u96 96) u124 124),Z2745,(R u65 Z447 65)⟩,⟨Z664,(R u98 Z1828 98),Z3462,Z664⟩,⟨(R u82 Z998 82),Z2076,Z3860,(R u82 Z998 82)⟩⟩,⟨⟨Z187,Z1277,(R u112 Z2359 112),Z187⟩,⟨(R u15 Z519 15),(R (R Z1499 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R u15 Z519 15)⟩,⟨Z720,Z1882,Z3560,Z720⟩,⟨(R Z1046 u17 17),(R Z2112 u97 97),Z3886,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),(R u128 (R u112 Z2481 112) 128),(R Z298 u66 66)⟩,⟨(R Z560 u79 79),(R (R Z1550 u96 96) u126 126),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z560 u79 79)⟩,⟨(R u112 Z818 112),(R u34 Z1924 34),Z3635,(R u112 Z818 112)⟩,⟨(R u18 Z1089 18),Z2166,Z3929,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),(R Z401 u71 71)⟩,⟨Z618,Z1777,Z3327,Z618⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3745,Z950⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z4039,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1251,Z2320,Z4159⟩,⟨Z455,Z1453,(R (R Z2752 u119 119) u125 125),Z455⟩,⟨(R Z670 u79 79),(R u98 Z1839 98),Z3488,(R Z670 u79 79)⟩,⟨(R u82 Z1008 82),(R Z2089 u33 33),Z3866,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1286 u81 81),(R u112 Z2370 112),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u15 Z529 15),(R u32 Z1503 32),(R (R Z2960 u123 123) u125 125),(R u15 Z529 15)⟩,⟨(R u15 Z725 15),Z1893,Z3589,(R u15 Z725 15)⟩,⟨Z1053,(R u34 Z2119 34),Z3901,Z1053⟩⟩,⟨⟨(R u7 Z310 7),Z1337,Z2525,(R u7 Z310 7)⟩,⟨Z565,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z565⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3686,(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),(R Z2193 u59 59),Z3944,(R u82 Z1107 82)⟩⟩,⟨⟨Z406,(R u32 Z1399 32),(R u60 Z2656 60),Z406⟩,⟨(R u15 Z630 15),Z1781,Z3339,(R u15 Z630 15)⟩,⟨Z961,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3789,Z961⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u112 Z2250 112),Z4053,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),(R u112 Z2262 112),Z4062⟩,⟨(R u1 Z423 1),(R u32 Z1406 32),Z2700,(R u1 Z423 1)⟩,⟨Z643,(R Z1794 u97 97),Z3432,Z643⟩,⟨(R Z967 u81 81),Z2044,Z3823,(R Z967 u81 81)⟩⟩,⟨⟨Z172,Z1264,Z2329,Z172⟩,⟨Z497,Z1478,(R (R (R Z2800 u114 114) u120 120) u126 126),Z497⟩,⟨Z706,Z1866,Z3498,Z706⟩,⟨Z1021,Z2097,Z3879,Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u63 (R u15 Z2401 15) 63),(R u65 Z237 65)⟩,⟨Z542,(R u32 Z1514 32),(R u62 (R u60 Z2977 60) 62),Z542⟩,⟨Z777,(R Z1903 u97 97),Z3613,Z777⟩,⟨Z1069,(R u98 Z2151 98),Z3912,Z1069⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R (R Z1366 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),(R u15 (R u7 Z318 7) 15)⟩,⟨Z611,(R u98 Z1736 98),Z3317,Z611⟩,⟨Z926,(R u98 Z1949 98),Z3722,Z926⟩,⟨(R u82 Z1119 82),Z2205,Z3956,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1230 u96 96) u120 120),(R Z2297 u61 61),Z4114⟩,⟨(R u65 Z441 65),(R u60 (R u32 Z1413 32) 60),(R (R Z2724 u55 55) u61 61),(R u65 Z441 65)⟩,⟨Z653,(R u34 Z1801 34),Z3452,Z653⟩,⟨(R u18 Z984 18),(R Z2060 u120 120),Z3840,(R u18 Z984 18)⟩⟩,⟨⟨Z176,Z1271,(R Z2351 u48 48),Z176⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z512⟩,⟨Z717,(R Z1875 u33 33),Z3546,Z717⟩,⟨Z1038,Z2106,Z3883,Z1038⟩⟩,⟨⟨Z277,(R u82 Z1322 82),(R u128 (R u112 Z2477 112) 128),Z277⟩,⟨Z554,Z1534,(R (R (R Z3017 u114 114) u124 124) u126 126),Z554⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 Z1911 34),Z3619,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1076,(R u98 Z2160 98),Z3923,Z1076⟩⟩,⟨⟨Z379,Z1381,Z2636,Z379⟩,⟨Z615,Z1751,Z3323,Z615⟩,⟨(R Z941 u17 17),(R u7 Z1971 7),Z3737,(R Z941 u17 17)⟩,⟨(R u7 Z1132 7),(R Z2220 u123 123),(R (R Z4030 u56 56) u120 120),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1235,Z2307,Z4130⟩,⟨(R u65 Z449 65),(R (R Z1446 u96 96) u124 124),(R (R Z2747 u119 119) u125 125),(R u65 Z449 65)⟩,⟨(R Z666 u79 79),(R u98 Z1829 98),Z3463,(R Z666 u79 79)⟩,⟨(R u82 Z999 82),Z2077,Z3861,(R u82 Z999 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1280,Z2362,(R Z190 u66 66)⟩,⟨Z522,Z1500,Z2946,Z522⟩,⟨Z721,Z1886,Z3572,Z721⟩,⟨(R Z1048 u17 17),(R Z2114 u97 97),Z3895,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R u82 Z1329 82),(R u112 (R Z2483 u111 111) 112),(R u15 (R u7 Z305 7) 15)⟩,⟨(R Z561 u79 79),(R (R Z1552 u96 96) u126 126),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z561 u79 79)⟩,⟨(R u112 Z821 112),(R u98 Z1932 98),Z3639,(R u112 Z821 112)⟩,⟨(R u18 Z1094 18),Z2170,Z3930,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z403 u71 71)⟩,⟨(R u15 Z621 15),Z1778,Z3333,(R u15 Z621 15)⟩,⟨Z951,(R (R Z2006 u71 71) u111 111),Z3756,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2226 60),Z4040,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1256 u17 17),(R (R Z2323 u111 111) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),Z2753,Z486⟩,⟨Z671,(R u98 Z1841 98),Z3489,Z671⟩,⟨(R u82 Z1009 82),Z2091,Z3868,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1288,(R Z2380 u126 126),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u15 Z530 15),(R u62 (R u32 Z1504 32) 62),(R (R Z2961 u123 123) u125 125),(R u15 Z530 15)⟩,⟨(R u15 (R u7 Z726 7) 15),Z1894,Z3591,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1058,(R u34 Z2122 34),Z3902,Z1058⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1341,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u15 (R u7 Z314 7) 15)⟩,⟨Z588,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z588⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3706,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),Z3945,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1400 32),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u1 Z408 1)⟩,⟨(R u15 Z631 15),Z1789,Z3341,(R u15 Z631 15)⟩,⟨Z962,Z2011,Z3803,Z962⟩,⟨Z1182,Z2253,Z4055,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1205 u56 56),(R u112 Z2267 112),Z4104⟩,⟨(R u1 Z424 1),(R u60 (R u32 Z1407 32) 60),Z2719,(R u1 Z424 1)⟩,⟨Z650,(R Z1795 u97 97),Z3437,Z650⟩,⟨(R u18 Z972 18),(R u112 Z2046 112),Z3830,(R u18 Z972 18)⟩⟩,⟨⟨Z173,Z1265,(R u62 Z2335 62),Z173⟩,⟨Z498,Z1481,(R (R (R Z2801 u114 114) u120 120) u126 126),Z498⟩,⟨Z707,Z1867,Z3521,Z707⟩,⟨Z1023,Z2100,Z3880,Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),(R u63 (R u15 Z2402 15) 63),(R u65 Z238 65)⟩,⟨Z546,(R u62 (R u32 Z1515 32) 62),(R u62 (R u60 Z2978 60) 62),Z546⟩,⟨(R u15 Z778 15),(R Z1904 u97 97),Z3614,(R u15 Z778 15)⟩,⟨(R Z1070 u81 81),(R u98 Z2152 98),Z3913,(R Z1070 u81 81)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R u7 Z319 7)⟩,⟨Z612,(R u98 Z1739 98),Z3318,Z612⟩,⟨Z935,(R u98 Z1950 98),Z3724,Z935⟩,⟨(R u82 Z1120 82),Z2211,(R (R Z3957 u56 56) u120 120),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1232 u96 96) u120 120),(R Z2299 u61 61),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u65 Z443 65),Z1423,(R (R Z2726 u55 55) u61 61),(R u65 Z443 65)⟩,⟨Z654,(R u98 Z1826 98),Z3458,Z654⟩,⟨(R u18 Z985 18),Z2064,Z3854,(R u18 Z985 18)⟩⟩,⟨⟨Z184,Z1273,(R u112 Z2356 112),Z184⟩,⟨(R u15 Z513 15),(R (R Z1496 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R u15 Z513 15)⟩,⟨Z718,Z1880,Z3553,Z718⟩,⟨Z1039,Z2109,Z3884,Z1039⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R u128 (R u112 Z2478 112) 128),Z288⟩,⟨Z558,(R (R Z1548 u96 96) u126 126),(R u60 Z3087 60),Z558⟩,⟨Z814,(R u34 Z1912 34),Z3620,Z814⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3924,(R u18 Z1077 18)⟩⟩,⟨⟨Z392,(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z392⟩,⟨Z616,Z1763,Z3324,Z616⟩,⟨Z948,(R Z1979 u55 55),Z3739,Z948⟩,⟨(R u7 Z1135 7),(R (R Z2221 u111 111) u123 123),Z4034,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1242,Z2309,(R (R Z4154 u56 56) u120 120)⟩,⟨(R u65 Z450 65),Z1447,(R (R Z2748 u119 119) u125 125),(R u65 Z450 65)⟩,⟨(R Z667 u79 79),(R u98 Z1836 98),Z3465,(R Z667 u79 79)⟩,⟨(R u82 Z1000 82),Z2080,Z3863,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1282 u81 81),Z2364,(R Z191 u66 66)⟩,⟨(R u15 Z524 15),(R u32 Z1501 32),Z2958,(R u15 Z524 15)⟩,⟨Z722,Z1887,Z3575,Z722⟩,⟨Z1051,(R Z2115 u97 97),Z3896,Z1051⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u82 Z1331 82),Z2488,(R u15 (R u7 Z308 7) 15)⟩,⟨(R Z563 u79 79),(R u32 Z1618 32),(R u62 Z3194 62),(R Z563 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),Z3665,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1095 18),Z2174,Z3934,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z404 u71 71),Z1394,(R (R Z2646 u119 119) u123 123),(R Z404 u71 71)⟩,⟨(R u15 Z622 15),Z1779,Z3335,(R u15 Z622 15)⟩,⟨Z952,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3763,Z952⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u60 Z2231 60),Z4045,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1259 u17 17),(R (R Z2325 u111 111) u125 125),(R u65 Z129 65)⟩,⟨Z488,(R (R Z1470 u31 31) u61 61),(R u62 Z2762 62),Z488⟩,⟨Z694,Z1850,Z3491,Z694⟩,⟨(R u82 Z1010 82),Z2093,Z3873,(R u82 Z1010 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1290 18),(R u63 Z2394 63),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u15 Z531 15),(R u62 Z1510 62),(R (R Z2964 u123 123) u125 125),(R u15 Z531 15)⟩,⟨(R u15 (R u7 Z729 7) 15),Z1898,Z3593,(R u15 (R u7 Z729 7) 15)⟩,⟨Z1063,(R u34 Z2137 34),Z3906,Z1063⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1344,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u15 (R u7 Z315 7) 15)⟩,⟨Z590,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z590⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),Z3716,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),(R Z2196 u59 59),Z3949,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z411 1),(R u60 (R u32 Z1401 32) 60),(R (R (R Z2695 u114 114) u120 120) u124 124),(R u1 Z411 1)⟩,⟨(R u15 Z632 15),Z1790,Z3385,(R u15 Z632 15)⟩,⟨Z963,(R u112 Z2039 112),Z3806,Z963⟩,⟨(R u32 Z1184 32),(R u112 Z2254 112),Z4059,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1211,Z2276,Z4109⟩,⟨(R u65 Z437 65),(R u32 Z1411 32),(R (R Z2721 u55 55) u61 61),(R u65 Z437 65)⟩,⟨Z651,(R Z1796 u97 97),Z3445,Z651⟩,⟨(R u18 Z981 18),(R u112 Z2052 112),Z3835,(R u18 Z981 18)⟩⟩,⟨⟨Z174,Z1267,(R u62 Z2337 62),Z174⟩,⟨(R Z509 u66 66),Z1490,(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z509 u66 66)⟩,⟨Z715,Z1872,Z3524,Z715⟩,⟨Z1027,Z2102,Z3881,Z1027⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R u128 (R u112 Z2473 112) 128),(R u65 Z239 65)⟩,⟨Z547,(R u62 (R u32 Z1516 32) 62),Z3001,Z547⟩,⟨(R u32 (R u15 Z780 15) 32),Z1905,Z3615,(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1072 u81 81),(R u98 Z2154 98),(R (R Z3914 u56 56) u120 120),(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1370,Z2623,(R u15 (R u7 Z320 7) 15)⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3319,Z613⟩,⟨Z936,Z1955,Z3733,Z936⟩,⟨(R u82 Z1121 82),(R (R Z2217 u111 111) u123 123),Z3958,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1233 u96 96) u120 120),(R Z2300 u61 61),Z4128⟩,⟨(R u65 Z446 65),Z1428,Z2736,(R u65 Z446 65)⟩,⟨Z663,(R u98 Z1827 98),Z3460,Z663⟩,⟨(R u82 Z997 82),Z2065,Z3858,(R u82 Z997 82)⟩⟩,⟨⟨Z185,Z1274,(R u112 Z2357 112),Z185⟩,⟨(R u15 Z518 15),(R (R Z1497 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R u15 Z518 15)⟩,⟨Z719,Z1881,Z3559,Z719⟩,⟨Z1043,(R Z2111 u97 97),Z3885,Z1043⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),(R u128 (R u112 Z2480 112) 128),(R Z296 u66 66)⟩,⟨(R Z559 u79 79),(R (R Z1549 u96 96) u126 126),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z559 u79 79)⟩,⟨(R u112 Z816 112),(R u34 Z1922 34),Z3632,(R u112 Z816 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3928,(R u18 Z1087 18)⟩⟩,⟨⟨Z398,(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z398⟩,⟨Z617,Z1764,Z3325,Z617⟩,⟨Z949,Z1985,Z3741,Z949⟩,⟨(R u7 Z1141 7),(R (R Z2222 u111 111) u123 123),Z4038,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1248,Z2311,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u65 Z452 65),Z1452,(R (R Z2750 u119 119) u125 125),(R u65 Z452 65)⟩,⟨(R Z668 u79 79),(R u98 Z1837 98),Z3467,(R Z668 u79 79)⟩,⟨(R u82 Z1007 82),(R Z2088 u33 33),Z3864,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,(R Z1285 u81 81),(R u112 Z2368 112),Z194⟩,⟨(R u15 Z525 15),(R u32 Z1502 32),(R (R Z2959 u123 123) u125 125),(R u15 Z525 15)⟩,⟨Z723,Z1892,Z3579,Z723⟩,⟨Z1052,(R Z2116 u97 97),Z3900,Z1052⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R u82 Z1332 82),Z2499,(R u15 (R u7 Z309 7) 15)⟩,⟨(R Z564 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u62 Z3195 62),(R Z564 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3670,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R Z2191 u59 59),(R (R Z3936 u56 56) u120 120),(R u82 Z1103 82)⟩⟩,⟨⟨Z405,(R u32 Z1395 32),(R u60 Z2655 60),Z405⟩,⟨Z628,Z1780,Z3337,Z628⟩,⟨Z960,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3787,Z960⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u60 Z2233 60),(R (R Z4046 u56 56) u120 120),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1260 u17 17),(R (R Z2326 u111 111) u125 125),(R u65 Z130 65)⟩,⟨Z491,(R (R Z1471 u31 31) u61 61),(R (R Z2776 u50 50) u56 56),Z491⟩,⟨Z695,Z1852,Z3493,Z695⟩,⟨(R u82 Z1011 82),Z2094,Z3874,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R u63 Z2396 63),(R u65 Z225 65)⟩,⟨Z536,(R u32 Z1512 32),Z2965,Z536⟩,⟨(R u15 (R u7 Z735 7) 15),(R Z1900 u97 97),Z3595,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1064,(R u98 Z2145 98),Z3907,Z1064⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1363 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u7 Z316 7)⟩,⟨Z599,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z599⟩,⟨Z917,(R u98 Z1944 98),Z3718,Z917⟩,⟨(R u82 Z1114 82),Z2198,Z3951,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u60 Z1403 60),(R (R Z2696 u114 114) u120 120),(R u1 Z420 1)⟩,⟨(R u15 Z633 15),Z1791,Z3397,(R u15 Z633 15)⟩,⟨(R Z964 u81 81),Z2041,Z3813,(R Z964 u81 81)⟩,⟨(R u32 Z1187 32),(R u112 Z2256 112),Z4060,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
