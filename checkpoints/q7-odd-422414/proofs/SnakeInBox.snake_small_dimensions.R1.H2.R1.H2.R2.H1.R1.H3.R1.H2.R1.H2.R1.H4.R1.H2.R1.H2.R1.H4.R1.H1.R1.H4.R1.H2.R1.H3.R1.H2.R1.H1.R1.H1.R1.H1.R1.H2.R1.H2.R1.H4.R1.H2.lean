import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (lf 548871) (lf 63225878437907) (lf 53332555817037) (lf 3359083)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 59930564976683) (lf 12482723864)) (node (lf 35736342700049) (lf 56630151012359) (lf 8657903705) (lf 131953073193006)) (node (lf 129205167055019) (lf 53331750395921) (lf 3506479) (lf 835680))) (node (node (lf 1630343) (lf 16443187381) (lf 995415378645057692) (lf 3391859)) (node (lf 32437539397651) (lf 106115557073053) (lf 68727060930637) (lf 105563585773596)) (node (lf 1466531) (lf 58829174317131) (lf 139104060407996) (lf 12885450816)) (node (lf 15906218155) (lf 63228026216531) (lf 3375425) (lf 16107044966))) (node (node (lf 1187979) (lf 35737953443865) (lf 106390194929469984315408416) (lf 3416479)) (node (lf 12550627475) (lf 96718788228421268288241696) (lf 1974385) (lf 12886237248)) (node (lf 10846892702916925472774) (lf 1053955576194228362) (lf 3162371) (lf 835651)) (node (lf 1450033) (lf 14832803989) (lf 3440975) (lf 1450033))) (node (node (lf 11879456909) (lf 103916399648939) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 121508719730837) (lf 811075) (lf 1666395090623021106) (lf 16107462768)) (node (lf 12416589993) (lf 1695823) (lf 3244315) (lf 1876054)) (node (lf 106114751783081) (lf 1777864) (lf 3539291) (lf 106114751783081)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 68725987057749) (lf 3506539)) (node (lf 98966516703378) (lf 68723570745373) (lf 1630361895557480490) (lf 704536)) (node (lf 10805813393) (lf 13826056326) (lf 1693423836420833336) (lf 12482797626)) (node (lf 8633859947400709554314) (lf 62127843385361) (lf 3277107) (lf 16912449632))) (node (node (lf 5033517067) (lf 12416606375) (lf 6510338139) (lf 3309941)) (node (lf 50031738724379) (lf 139100905906333) (lf 110016824881924623227781164) (lf 10469769244)) (node (lf 1417379) (lf 58829174300683) (lf 778303) (lf 12885688384)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 3547567) (lf 15704408170))) (node (node (lf 1433745) (lf 11511056563710483300376) (lf 1876069) (lf 3359103)) (node (lf 14698373275) (lf 106115557171361) (lf 13577380161132188794928) (lf 1335382)) (node (lf 783718705347707014) (lf 7315497035) (lf 3326211) (lf 13825130574)) (node (lf 26941189333009) (lf 52232641470535) (lf 3277139) (lf 26941189333009))) (node (node (lf 1812127763) (lf 846779546229620890) (lf 1908841) (lf 119856431841296)) (node (lf 8117414155484147122316) (lf 1745097) (lf 7852679221) (lf 16912769148)) (node (lf 1400875) (lf 1504253957890457670) (lf 3178789) (lf 933974)) (node (lf 132503030849681) (lf 12765570287955625000986) (lf 3440993) (lf 132503030849681)))) (node (node (node (lf 1335443) (lf 4094107701) (lf 68725987057693) (lf 3342701)) (node (lf 47830433718291) (lf 139101174472891) (lf 129758144315562) (lf 835608)) (node (lf 105563922071696) (lf 5973352521) (lf 14020102025498824900700) (lf 12483035194)) (node (lf 4094009387) (lf 941365585509941392) (lf 3359035) (lf 15705350250))) (node (node (lf 1400971) (lf 1515671) (lf 6376087631) (lf 3424633)) (node (lf 10537361547) (lf 4362592315) (lf 139104127639757) (lf 131951865233436)) (node (lf 1876137) (lf 120410416455883) (lf 8658067553) (lf 128655746220096)) (node (lf 1360121175547961386) (lf 1744981) (lf 3293509) (lf 16912449650))) (node (node (lf 1695883) (lf 1531963) (lf 958565) (lf 3473791)) (node (lf 1286173) (lf 106115490054320) (lf 132506990739632) (lf 1335392)) (node (lf 7046766631) (lf 7315628109) (lf 3482023) (lf 13825261646)) (node (lf 62126769446957) (lf 12617996332616565440534) (lf 3424599) (lf 62126769446957))) (node (node (lf 5570453523) (lf 102816283967642) (lf 7584161865) (lf 9664512016)) (node (lf 10738679958) (lf 1876181) (lf 139104664330421) (lf 113261375242286)) (node (lf 58827831894059) (lf 114363102478534) (lf 3309861) (lf 15369715802)) (node (lf 106114751733905) (lf 120410684874907) (lf 3539297) (lf 106114751733905)))) (node (node (node (lf 4765048839) (lf 12416622771) (lf 139103053766861) (lf 3457393)) (node (lf 1237127) (lf 139100906021037) (lf 62129722712141) (lf 16912449560)) (node (lf 417827) (lf 15638077641) (lf 139104127525053) (lf 128655343566906)) (node (lf 7315267629) (lf 1728595) (lf 3506491) (lf 1876082))) (node (node (lf 13624500363) (lf 1515577) (lf 106389051217826615441096736) (lf 3187075)) (node (lf 120407060603027) (lf 1581121) (lf 139104396091565) (lf 11678277678)) (node (lf 1026919682631073954) (lf 120410416439435) (lf 1056833) (lf 704579)) (node (lf 11879702699) (lf 14832804051) (lf 3162443) (lf 11879702699))) (node (node (lf 927837190414745734) (lf 11584834534455804051498) (lf 2007269) (lf 85771570872336)) (node (lf 85837127663781805736280076) (lf 869298094524989600) (lf 64329148555347) (lf 835619)) (node (lf 7046766601) (lf 15906480331) (lf 3375377) (lf 138552290541646)) (node (lf 62125695639569) (lf 6510288981) (lf 3391835) (lf 62125695639569))) (node (node (lf 14161207443) (lf 35738222026781) (lf 131957033566376) (lf 138548129792016)) (node (lf 53328528777241) (lf 56630151028807) (lf 8658002009) (lf 11677769774)) (node (lf 102816082665643) (lf 62128917192783) (lf 3359023) (lf 14630666330)) (node (lf 8855234388183685070992) (lf 120960977551514) (lf 3424615) (lf 8855234388183685070992))))) (node (node (node (node (lf 548883) (lf 11289668610479358230546) (lf 68725987057755) (lf 3391851)) (node (lf 15944596496403) (lf 68723839311917) (lf 1630362445917470794) (lf 12885426200)) (node (lf 53328528744465) (lf 56630687883271) (lf 7047159865) (lf 11677876270)) (node (lf 129204361715851) (lf 62127843418129) (lf 3522863) (lf 15704342624))) (node (node (lf 92368641532038) (lf 12685058197) (lf 1135028616763703452) (lf 3424627)) (node (lf 50029725442067) (lf 139101174472877) (lf 68727060930605) (lf 113260167282716)) (node (lf 1859747) (lf 43435877294091) (lf 1139544861982818492) (lf 113262583201856)) (node (lf 12685025453) (lf 63227757748243) (lf 3440961) (lf 933990))) (node (node (lf 11745239179) (lf 4362543145) (lf 63229100089443) (lf 3441021)) (node (lf 14698111123) (lf 96718788228421268288176160) (lf 62129722695761) (lf 1335363)) (node (lf 11745435815) (lf 1053962173263995018) (lf 3187075) (lf 16107044931)) (node (lf 35737416622125) (lf 16443416725) (lf 3457359) (lf 35737416622125))) (node (node (lf 11879587985) (lf 103916399648923) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 630857) (lf 2007157) (lf 933923)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 3375389) (lf 835670)) (node (lf 132503030849705) (lf 1794139) (lf 3318163) (lf 132503030849705)))) (node (node (node (lf 1335431) (lf 837768498751226002) (lf 53332555767837) (lf 3539307)) (node (lf 116560313360530) (lf 106115557187765) (lf 130307900137643) (lf 14630469656)) (node (lf 12953329821) (lf 1646665) (lf 1693423835615526968) (lf 113262180548666)) (node (lf 8633913990596238000266) (lf 62128917192721) (lf 3309875) (lf 835685))) (node (node (lf 1155211) (lf 12416606359) (lf 6510338135) (lf 3252619)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 139104396091627) (lf 15369207836)) (node (lf 1482915) (lf 58829979607051) (lf 210015311609918) (lf 12885729344)) (node (lf 1433647) (lf 120410819158163) (lf 3178821) (lf 138554169589866))) (node (node (lf 1695889) (lf 12953526453) (lf 827491) (lf 3383707)) (node (lf 120409073868947) (lf 106115557105825) (lf 13577380161131920359472) (lf 14630469667)) (node (lf 1384489) (lf 6241787981) (lf 3350935) (lf 119860592590926)) (node (lf 35737416622097) (lf 12617996333166656897094) (lf 3293523) (lf 35737416622097))) (node (node (lf 3422740499) (lf 103366643826858) (lf 7584161895) (lf 9664462864)) (node (lf 10805797015) (lf 1876169) (lf 8389566549) (lf 102266258800686)) (node (lf 32438747504683) (lf 14027448523) (lf 3195173) (lf 16912449622)) (node (lf 106114751766673) (lf 12765570287955624935450) (lf 3473761) (lf 106114751766673)))) (node (node (node (lf 89070240874630) (lf 3825639445) (lf 68725718556701) (lf 3285391)) (node (lf 47830433718279) (lf 103916399665309) (lf 129207784521898) (lf 15704342552)) (node (lf 1335331) (lf 7047094345) (lf 14020102025498824900668) (lf 12483076154)) (node (lf 7315234859) (lf 1080978823360118928) (lf 3391803) (lf 16107044965))) (node (node (lf 1663115) (lf 1466535) (lf 6376054863) (lf 3449251)) (node (lf 12550643867) (lf 4362592303) (lf 139104127639725) (lf 10469916700)) (node (lf 1482925) (lf 129206509478091) (lf 8658067521) (lf 131954281152576)) (node (lf 1360121175547961382) (lf 6241820755) (lf 3342661) (lf 1360121175547961382))) (node (node (lf 1433735) (lf 33539064487979) (lf 1876195) (lf 3506559)) (node (lf 85835946946058649289785356) (lf 106115490054304) (lf 132506990543024) (lf 1876003)) (node (lf 3825606697) (lf 7315496973) (lf 3514795) (lf 128656685744206)) (node (lf 62125695672337) (lf 6510288983) (lf 3473751) (lf 62125695672337))) (node (node (lf 14161191059) (lf 1548349) (lf 7584161833) (lf 128652524994576)) (node (lf 1318945) (lf 125358554317000) (lf 138554908639412) (lf 11677646894)) (node (lf 58827026554891) (lf 1712209) (lf 3326245) (lf 14630568026)) (node (lf 132504104607913) (lf 120960977617098) (lf 3342691) (lf 132504104607913)))) (node (node (node (lf 1122439) (lf 12685058227) (lf 139103053766813) (lf 3482023)) (node (lf 31337759301641) (lf 139100906021021) (lf 62129722712109) (lf 10940022812)) (node (lf 811043) (lf 8560262142083443769480) (lf 139104597410012) (lf 131953878499386)) (node (lf 7315365933) (lf 63227757764691) (lf 3522875) (lf 16912449637))) (node (node (lf 15944059559947) (lf 35737953542169) (lf 106390194929471084095537184) (lf 3219847)) (node (lf 102814874558603) (lf 35738356260921) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 1368103) (lf 129206509461643) (lf 8657969249) (lf 14630469699)) (node (lf 11879702695) (lf 16443416787) (lf 3342667) (lf 11879702695))) (node (node (lf 10035389081661512712200) (lf 11584834534455804051482) (lf 57731273482311) (lf 9663963152)) (node (lf 85837127663781805736230924) (lf 581699) (lf 1666395641519816786) (lf 1335398)) (node (lf 11879653543) (lf 14832771277) (lf 3408145) (lf 14630469718)) (node (lf 62126769446929) (lf 6510288969) (lf 3440987) (lf 62126769446929))) (node (node (lf 12013756563) (lf 68723839311931) (lf 128108407095464) (lf 10469212184)) (node (lf 35736342732817) (lf 56630687899719) (lf 7852597337) (lf 15369355310)) (node (lf 129204361732267) (lf 53331750412305) (lf 3408175) (lf 138553095848026)) (node (lf 8855301943827363070096) (lf 120410617757850) (lf 3457383) (lf 8855301943827363070096))))) (node (node (node (node (lf 9518817198302440800262) (lf 12550840499) (lf 53332555816989) (lf 3441003)) (node (lf 29139004497941) (lf 68723839311901) (lf 1630362445917470762) (lf 548888)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 1693423836420964440) (lf 138550143057966)) (node (lf 129205167022219) (lf 62128917192777) (lf 3162419) (lf 16107044960))) (node (node (lf 1138699) (lf 16443220149) (lf 1135028616763637916) (lf 3473779)) (node (lf 32437539397643) (lf 139101174472861) (lf 110016382146554406048989228) (lf 10469687324)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 1056863) (lf 12885606464)) (node (lf 11879686285) (lf 63228026183699) (lf 3506497) (lf 16912449638))) (node (node (lf 1187975) (lf 4362543129) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 12550627467) (lf 96718788228421268019740704) (lf 13577380161132188991568) (lf 13825761358)) (node (lf 11342766215) (lf 5436448843) (lf 3227907) (lf 933955)) (node (lf 26941189365777) (lf 9003002018649834406036) (lf 3490127) (lf 26941189365777))) (node (node (lf 14027071633) (lf 103916399583387) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 8389566579) (lf 1335410)) (node (lf 15637881001) (lf 1504253957957607498) (lf 3490077) (lf 15704342614)) (node (lf 106114751783057) (lf 51133398212635) (lf 3375457) (lf 106114751783057)))) (node (node (node (lf 1204363) (lf 3825639475) (lf 68725987057741) (lf 3244397)) (node (lf 116560313417877) (lf 106115557187757) (lf 129758144512202) (lf 786456)) (node (lf 12953329809) (lf 5436416071) (lf 2072701) (lf 12482953274)) (node (lf 8633913991695749628042) (lf 132505178595533) (lf 3326259) (lf 1876070))) (node (node (lf 11476770955) (lf 1515699) (lf 6510338127) (lf 3375481)) (node (lf 10404224881745549475850) (lf 9298010295745849426076) (lf 132507057873101) (lf 10469818396)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 1056893) (lf 15369502784)) (node (lf 11142112670088899674150) (lf 14228807826) (lf 3195205) (lf 16107061360))) (node (node (lf 13892968593) (lf 12953526441) (lf 860261) (lf 3408255)) (node (lf 120409073868939) (lf 106115288670369) (lf 132507057660081) (lf 14631067738)) (node (lf 3288670247) (lf 7315529805) (lf 3416479) (lf 13825212494)) (node (lf 62126769446959) (lf 12617996333166656897046) (lf 3359063) (lf 62126769446959))) (node (node (lf 5570224147) (lf 103366643826842) (lf 7047274569) (lf 9664503824)) (node (lf 1319067) (lf 1745101) (lf 8389566517) (lf 105564793733166)) (node (lf 58827831877675) (lf 14027448519) (lf 3227941) (lf 14630518874)) (node (lf 132504104607917) (lf 12765570287405265141786) (lf 3490145) (lf 132504104607917)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 68725718491165) (lf 3375473)) (node (lf 1252013892092182534) (lf 139100906021045) (lf 1941613) (lf 16107044888)) (node (lf 319523) (lf 15638012103) (lf 14020102025498824769596) (lf 15369453626)) (node (lf 4094042157) (lf 1080978823360086160) (lf 3440955) (lf 16108003440))) (node (node (lf 11476885643) (lf 1466519) (lf 53332555800657) (lf 3473785)) (node (lf 14698127515) (lf 4228341807) (lf 130307900154029) (lf 138548935098396)) (node (lf 1876141) (lf 129207314784459) (lf 1056881) (lf 12885835840)) (node (lf 1360121175480811558) (lf 5973385237) (lf 3162439) (lf 1360121175480811558))) (node (node (lf 1695879) (lf 34638576115755) (lf 1908965) (lf 3539327)) (node (lf 85837127537679366701088780) (lf 106115489988768) (lf 132506722107568) (lf 1335397)) (node (lf 7046832169) (lf 14027432139) (lf 3547567) (lf 131955220676686)) (node (lf 35737416572945) (lf 53332287348761) (lf 3490135) (lf 35737416572945))) (node (node (lf 10403111059) (lf 35738222026805) (lf 108807456308923179341512744) (lf 131951059927056)) (node (lf 18143888220177) (lf 1630279) (lf 134705476960436) (lf 119858445107246)) (node (lf 58827831861259) (lf 53331750412365) (lf 3211559) (lf 128657491050586)) (node (lf 132503030800529) (lf 990912328639266970) (lf 3359079) (lf 132503030800529)))) (node (node (node (lf 1237127) (lf 16443154611) (lf 139103053717661) (lf 3506545)) (node (lf 31337759285257) (lf 106115557138589) (lf 68726792478797) (lf 95667980976156)) (node (lf 1368227) (lf 1663051) (lf 139104597409980) (lf 12483182650)) (node (lf 11879686315) (lf 63228026200147) (lf 3162431) (lf 16913309820))) (node (node (lf 24740957921293) (lf 4362543157) (lf 106390194929471084095471648) (lf 3375485)) (node (lf 120407060603019) (lf 35738222010417) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 56628003282983) (lf 129207314768011) (lf 8657969217) (lf 786499)) (node (lf 11745452199) (lf 14295916693) (lf 3359055) (lf 11745452199))) (node (node (lf 10035389090458612408332) (lf 11584834534455803985946) (lf 57731273482279) (lf 10939924496)) (node (lf 121506840682651) (lf 614467) (lf 1666395641519816754) (lf 15704809578)) (node (lf 12416524455) (lf 15906513101) (lf 3522833) (lf 786518)) (node (lf 106114751783085) (lf 6510288921) (lf 3473755) (lf 106114751783085))) (node (node (lf 14161240211) (lf 68723570860085) (lf 1925227) (lf 1335320)) (node (lf 53328528777233) (lf 56630687948871) (lf 7852597305) (lf 11677777966)) (node (lf 129205167038635) (lf 62127843434513) (lf 3440943) (lf 827488)) (node (lf 1466419) (lf 1810525) (lf 3506535) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 12148170899) (lf 68725718605853) (lf 3457387)) (node (lf 99516339626131) (lf 68723570810909) (lf 1630362445917274154) (lf 13825064984)) (node (lf 53330676293649) (lf 13423403142) (lf 1693423836420964408) (lf 105565599039546)) (node (lf 6862972516324592599178) (lf 53331750363153) (lf 3195187) (lf 933984))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 1135028616360984732) (lf 3506547)) (node (lf 50029725442059) (lf 139100905971869) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 1384611) (lf 50033081278475) (lf 1056831) (lf 119859653066816)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 3522881) (lf 131957099724906))) (node (node (lf 11745239175) (lf 3825541145) (lf 15302680738) (lf 3539325)) (node (lf 14698111115) (lf 96718788228420168508112928) (lf 13577380161132188991536) (lf 704547)) (node (lf 11745419399) (lf 6241755211) (lf 3293443) (lf 16912449603)) (node (lf 35737416622121) (lf 52232775721043) (lf 3162451) (lf 35737416622121))) (node (node (lf 1204243) (lf 102816351084699) (lf 1612345298024710182) (lf 9664380944)) (node (lf 8117414157133615939724) (lf 1679561) (lf 7852679253) (lf 16912449571)) (node (lf 8560118009301034123400) (lf 1504253957957607494) (lf 3522845) (lf 16107044950)) (node (lf 132504104607919) (lf 12765570287955625001034) (lf 3408225) (lf 132504104607919)))) (node (node (node (lf 1335435) (lf 7852171315) (lf 53332555702301) (lf 3309933)) (node (lf 1237015) (lf 106115557187741) (lf 129758144512170) (lf 1875992)) (node (lf 106113677893777) (lf 5973286983) (lf 68727329366109) (lf 119859250413626)) (node (lf 1417261) (lf 132505178595529) (lf 3211577) (lf 15704342629))) (node (node (lf 1269899) (lf 1515687) (lf 6376087639) (lf 3408249)) (node (lf 10537361555) (lf 9298023808193998979228) (lf 132507057873069) (lf 128653330300956)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 8658067569) (lf 12885737536)) (node (lf 1360113478899417126) (lf 14631461010) (lf 3260741) (lf 138554572243056))) (node (node (lf 1433739) (lf 105565532881064) (lf 893029) (lf 3441023)) (node (lf 8043618171440365453450) (lf 869298094524989600) (lf 132506990739664) (lf 786467)) (node (lf 3825541159) (lf 5436448781) (lf 3449251) (lf 15369617486)) (node (lf 62125695688721) (lf 12617996333166656798742) (lf 3408215) (lf 62125695688721))) (node (node (lf 3422773267) (lf 103366643761306) (lf 7047274537) (lf 15369109520)) (node (lf 1319063) (lf 1876173) (lf 112434676543674628493180980) (lf 11677491246)) (node (lf 32438747488267) (lf 13893198023) (lf 3260709) (lf 14630559834)) (node (lf 132503030833297) (lf 121510733373595) (lf 3514795) (lf 132503030833297)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 139103053766869) (lf 3441009)) (node (lf 1237139) (lf 103916399599773) (lf 68727060930667) (lf 933912)) (node (lf 352291) (lf 13490512009) (lf 14020102025498287898684) (lf 12483084346)) (node (lf 3288702989) (lf 1080978823225868432) (lf 3473723) (lf 933989))) (node (node (lf 13624369291) (lf 101167016493206) (lf 106390194929471084095537232) (lf 3506553)) (node (lf 102814874558611) (lf 1432179870104240174) (lf 139104396091597) (lf 11677319203)) (node (lf 1876149) (lf 129207314800843) (lf 1056865) (lf 138551351017536)) (node (lf 97318524510375) (lf 7852499029) (lf 3342663) (lf 97318524510375))) (node (node (lf 1695919) (lf 32439015923739) (lf 1941733) (lf 9663873040)) (node (lf 85837127663781805736280084) (lf 106115221553312) (lf 1085497268139327664) (lf 1876131)) (node (lf 7046897705) (lf 14832738507) (lf 3383707) (lf 13825359950)) (node (lf 62126769446953) (lf 5973401625) (lf 3359067) (lf 62126769446953))) (node (node (lf 12013723795) (lf 35738222026797) (lf 132506789159081) (lf 9664610320)) (node (lf 35736342732825) (lf 47834058006599) (lf 8658002025) (lf 11677728814)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 3162411) (lf 131956025983066)) (node (lf 132504104607889) (lf 120960977617050) (lf 3408231) (lf 132504104607889)))) (node (node (node (lf 1368199) (lf 12685090997) (lf 139103053652125) (lf 3359091)) (node (lf 1269787) (lf 139101174472885) (lf 68726792478765) (lf 102265050841116)) (node (lf 1400995) (lf 50033081294923) (lf 139104597278908) (lf 138550948364346)) (node (lf 12684992683) (lf 63227623530515) (lf 3350935) (lf 15704342630))) (node (node (lf 42333143965709) (lf 3825639449) (lf 106390194929471083827036192) (lf 3391869)) (node (lf 120409073885339) (lf 35738222010401) (lf 9298240007367613317292) (lf 12885426211)) (node (lf 56628003266567) (lf 981897982156300426) (lf 8657838145) (lf 1876035)) (node (lf 96768768688294) (lf 16443482325) (lf 3408207) (lf 96768768688294))) (node (node (lf 10035389090458612408328) (lf 11584834533905444192282) (lf 57731273252903) (lf 95667175669776)) (node (lf 121508719763613) (lf 680003) (lf 1666395641519685682) (lf 16107044899)) (node (lf 15637749927) (lf 15906611405) (lf 3162391) (lf 827478)) (node (lf 132503030849709) (lf 1777876) (lf 3490139) (lf 132503030849709))) (node (node (lf 14161436819) (lf 68723570860061) (lf 59930565173323) (lf 11677319192)) (node (lf 53330676293661) (lf 47834057990151) (lf 7852466233) (lf 128654538260526)) (node (lf 102816082649227) (lf 62128917192781) (lf 3457327) (lf 1876064)) (node (lf 63225878454323) (lf 53332555817045) (lf 3211625) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ece33581cf0ded 0x1bb23dac44f094d 0x198a3dbc1cf03b6 0x1ede3db865f039a) (w 0x1ee61bc842d06c5 0x1eee16d82e108c1 0x1ef608a811b08c5 0x17d23dfc7b70995)) (q (w 0x11ac3c047c18c96 0x1f161ee86908f87 0x1a523e3c64b0b41 0x1f2e3c287c987ba) (w 0x1e022d3c5550b4d 0x18cc31847c58f8a 0x185a3e7c5a30f9b 0x132c3e8c6310c66))) (q (q (w 0x1f5632585788fa7 0x18c43ebc6330bd1 0x14243edc43f0fb3 0x1f7e23585048fbb) (w 0x1f862ab86490a55 0x19223f1c64b0bc9 0x14ac2f287e58c96 0x19c23f4c43f0fcf)) (q (w 0x17ea3f5c7a10716 0x1fb623385fb8aa2 0x14ac3f2c7e50c59 0x15e23f8c7df0fdf) (w 0xf7434447f38f8e 0x1fde19b83f28feb 0x19243fcc64b0c29 0x1ff629584cb0ff7)))) (q (q (q (w 0x129c2b6862b0c19 0x1f4c3ef44a7824a 0x1f563ea86148fa7 0xb123ffc3d70d19) (w 0x10143584801839a 0x194c29548038eee 0xe2c081843e900b 0x202615a86ec900f)) (q (w 0x202e214842b0eb5 0x202c3ae842f0ed9 0x1efe23587be901b 0x1baa407c1710361) (w 0x1fd2408c2b30562 0x3cc21f881387a6 0x10fc28184ca902b 0x16842f28615058a))) (q (q (w 0x161631c85848a07 0x205e28587d1098d 0x2066296849708d6 0x206e0cf81a10a39) (w 0x1c7a40ec4ab099d 0x1c1a40fc737051e 0x207e40f82a50536 0x208631f86410bcd)) (q (w 0xb0a411c6c90025 0x17bc2f648258562 0x170a2d2c5a5104f 0x7cc16b45c38c36) (w 0x17162f785c49053 0x2f605c80bd0025 0x1794415c64b0bad 0x154e2a98598905b))))) (q (q (q (q (w 0x177a2ccc6410b25 0x2f438745538aa6 0x1b3400940bd8d7a 0x2fc05b80bb0d9b) (w 0x20ac31e40bd817a 0x20c63748012905f 0x4a360c6c10025 0x1af400948338da2)) (q (w 0xb942a585b28d7b 0x193c29548358ae6 0x14840d382d48c9f 0xce439148378546) (w 0x106419883f89073 0x15fe2a8857e9077 0x20f641980510e99 0x1b243a480510025))) (q (q (w 0x1d7241fc83d0856 0x20fc420c42d0866 0x1d3402b86f6907f 0x1ca421587249087) (w 0x1d2402b86f2908b 0x4a423c8430856 0x1f3c28446d78dae 0x115c22c851a9093)) (q (w 0x213631985d09097 0x18b42e6c64b0b99 0x13d41ae851a909f 0x15542c1485185e6) (w 0x214e42685c08b07 0x215615181dd05a9 0x179242bc41905e5 0x190431f48598b9a)))) (q (q (q (w 0x1c140ee813890b7 0x1c1242ec79d0dd2 0x4e242ec85d03c2 0xb9242fc7610d92) (w 0x116428e48618b56 0x1ba409c486388ae 0x152c2b946e98f3a 0x84c2d9854b824a)) (q (w 0x10ac386457385ca 0x14436048658e22 0x31406086cc90cf 0x6040df48698192) (w 0x219e433872290d7 0x21b606280c10025 0x3c2437c1e705a1 0x16f2438c0970186))) (q (q (w 0x21d62f288738c96 0x19042ec487786ce 0xfa443cc5cf0bb3 0x14e429b872890f7) (w 0x21fe2fd85d290fb 0x7b416a488188ca 0x1dca442c2a31107 0x1ad2443c7a30742)) (q (w 0x1922444c27b04f2 0x1f1e29582c30f8e 0x222e38b82790d59 0x4a446c46b08c9) (w 0x1b1400946b98d72 0x223e22187828d8b 0x11ea448c11d0291 0x224e26984d10632)))))) (q (q (q (q (q (w 0x1e12329c5ef0ca5 0x9aa44ac5350a6e 0x186244bc28b040a 0xf4c37946198aa2) (w 0x1e24203876c9133 0xbb41cb489b8d52 0x192c300439785d2 0x227e3e8850a913b)) (q (w 0x10ac21980570e99 0x228e0e582c49143 0xfea3ffc7ff0a11 0x122426d831d0732) (w 0x155c452c6010c3e 0x1c4428481710c5a 0xb24346826d07ae 0x8b440682390a4a))) (q (q (w 0x10ac3c387810886 0x136c1e38508914f 0x155c2a7861f0c62 0x72c16285a10b46) (w 0x139422188a7108a 0x3c407987870f02 0x12c061866b0462 0x228437b8055107e)) (q (w 0x20343a687890f06 0x14a429284330856 0x18cc31143c78472 0x1d72450c5950b47) (w 0x192c30f48a7878e 0x13441ae84bc8c97 0x22a6098816509aa 0xfdc1fd83570681)))) (q (q (q (w 0x22b6104826c9157 0x208c0c4818d033e 0x47c018805500ae 0x32402b818c915f) (w 0x20343a488af006a 0x229c21683c7023e 0x30c02a8012915f 0xbc40686c90e92)) (q (w 0x22c6453842d078e 0x1c34459c22d04e1 0x155c2bc81b102e2 0x41c0e582c50b42) (w 0x1d9442288470cce 0xf1c11c85290a4a 0x12c45788a7085a 0x10b43a448af9162))) (q (q (w 0x22be45383c7115e 0x3c2458c64b0c29 0x22d6061810b0462 0x142a45bc21f0559) (w 0x153c32148b98c5a 0x9fc318c6310a2a 0x9b427288650a12 0x3c4164822d0ed2)) (q (w 0x22d435284110462 0x208c061868907ba 0x14940288055101a 0x22bc45383c70472) (w 0x229c21683c70e92 0x12f622b84bc914f 0x86610c821f04d9 0x1daa457c85b0c5d))))) (q (q (q (q (w 0x1a221e3c3c7114e 0x67c0c448a7820a 0x21b445ac26d04e2 0x1502436c05100aa) (w 0x142b488bb8c72 0x139c28448bd824a 0x1c2c0258660917f 0x230e32086209183)) (q (w 0x1374462c64b0c59 0x1c3402b886c918f 0x10ac21686c90e92 0x18b43fa85089193) (w 0x6d23fac42b0a4a 0x8dc464813b02e2 0x15e430f84dd03fa 0x139422187f50aae))) (q (q (w 0x208c3b48763012e 0x1d24423805100aa 0x10b421587650ed6 0x119a3fac3c70a52) (w 0x7f41e482370276 0x17d430f84dd09b6 0x155c31687fe8beb 0x15441980970bea)) (q (w 0x1394221874d00a2 0x1e1c3c088410eba 0x14943fa87890f06 0x914346461f878e) (w 0x1ffe104886c8feb 0x12541fc836b099d 0x9fc28a851307fa 0x1e1423487ff0e22)))) (q (q (q (w 0x1aa41eb87df0a0a 0x1fd4394810b0d1a 0x17d42ab862d0c7a 0x1494221809701e2) (w 0x6ac3ae87830da2 0x15441980c3108e 0x2034420874d00a2 0x19042fb45f58f0e)) (q (w 0x13942fa486d8c42 0xf1c3c487810f0e 0x1fcc16145f58c3e 0x72c13d861f8362) (w 0x8da3f9c5290a4a 0x964465c13b03fa 0x155c2bc8591036a 0x104413f85150c7a))) (q (q (w 0x1fcc422810b0d4a 0x3c443280f302e2 0x30c04b87ff09ca 0x12c02888230cce) (w 0x1d24423805700aa 0x20343b286c90ed6 0x17d4216842b0ed2 0xf1e1e385290a4a)) (q (w 0x15062a185410009 0x4943b18569027e 0x1ce43af876903fe 0x7140e485438d8e) (w 0x6d412c80a1014a 0x14a40b8825d0362 0x26404b80128393 0xa340ce82d08b23))))))) (q (q (q (q (q (q (w 0x137a0c6c18d0312 0x19042bd45f589ca 0x23361dc84268fe7 0x233e0f982ad05a1) (w 0xfda468c12d025e 0x42c16948d38192 0x235e1c782f291ab 0x14522aac5550b35)) (q (w 0x111c246459b89ca 0x9b406f842706be 0xeb403c807f01e2 0x3241fd83f90772) (w 0x1d843a4870d066e 0x10ac21683c7101a 0x236e02b818691b3 0x68446c8251006a))) (q (q (w 0x1d8408f8447091a 0x10ac2168749066e 0x236a46ec3c7101a 0xfe41dc83ad001a) (w 0x12340d088dd07f6 0x236419b8251088e 0xf1c40687610e92 0x236608f842b085a)) (q (w 0xcdc46dc4470925 0xf1c3b086c90e92 0x236646c842b085a 0x48c46ec453088d) (w 0x236646c880c91bf 0x238601a80370925 0x236442080550e99 0x236406180c71066)))) (q (q (q (w 0xc641c848e3901a 0x124a472c4d109a6 0x236a473c0310066 0xf1c19b877f0da2) (w 0x236440688410e9a 0x109c06f826c91b7 0x12340d0835f030e 0xeac07888db11be)) (q (w 0xfec1fc807900fe 0x15419b8051107e 0xf1c420874d00ae 0x238c40688d90da2) (w 0x1d342158748878f 0x2104406833711b3 0x11043ec850a91b7 0x22e623588b891c7))) (q (q (w 0x23a61c581cf0995 0x11ac28548eb8a4a 0x23be255848e91db 0x146a2dec7f90b79) (w 0x9cc28f47f989c6 0x227c26548f189c6 0x23ce255851a913f 0x8dc02b815b0291)) (q (w 0xb44004807900fe 0xfe420b8519075a 0x2374249414987f6 0x9b40c348f591b6) (w 0x237424684b30a32 0x20fc008807f11ea 0x15402b83fb07f2 0x236c1e380ed00a2))))) (q (q (q (q (w 0x105c42b48dd901a 0x236247ac3f310af 0x237646e88d99082 0xfec47bc07901e1) (w 0x236402a883f0186 0x20fe46e880d11b6 0x147a46dc4690635 0x12543fc48dd843a)) (q (w 0x186c30347f989b6 0x23ee320860291f3 0x12ea47ec24d05a1 0x110c24444cd899a) (w 0x188c319860491ff 0x125426d84831203 0xfdc290831d0732 0x2404244490387f2))) (q (q (w 0x155412c490189b6 0x241e2218762920b 0x1da446481711202 0xfdc18e839900fe) (w 0x1d74420884707f2 0x4c061883f0eca 0x236402886c900aa 0x18644754901901a)) (q (w 0x11dc28287670c6a 0x6c2484c52508d2 0x11ac0e788eb0faa 0x242426887670fab) (w 0xb2c151829f10be 0x3c4432811102e2 0xf1c29485910ffe 0x6ac41f87650eba)))) (q (q (q (w 0x12c3338841108e 0x1b2402a80130186 0x1d8c40688d900a2 0x240420d88570a32) (w 0xf744068761078e 0xdbc18d49018eba 0x133c0f981490046 0x8e4234876705a2)) (q (w 0x142428287df06e6 0x155c2f2862d0882 0x110c0888171114a 0x1ffc3b180f110ca) (w 0x215c1ef87690b22 0x14941fe84170836 0x1d8441f8765078e 0x30c42088470356))) (q (q (w 0x14436480550026 0x12c3338103101a 0x24043ae83dd11b2 0x1da448389028293) (w 0x20fc3b289010292 0x1b2402a80130186 0x236440683c700a2 0xf401d85428293)) (q (w 0x23ac270846702b2 0x18842fc805f00ba 0x15342a785590c2a 0x15e42bd857d0aae) (w 0x14a41c581cf0362 0x7cc113813880bb 0x135428c84b9059a 0xc5402e8767099e)))))) (q (q (q (q (q (w 0x40c03382f506da 0xe640a484e30cce 0x1a943b0885700e6 0x4443b187690886) (w 0xfe420d807901e2 0x23240b8804b078e 0x203406183fb00fe 0x14436480550026)) (q (w 0x20fc3b2875d11b2 0x110202ec841108e 0x15e42ab85e507ba 0xe3c3b381cf0362) (w 0x5c402e837106e6 0x1fc1fe88571192 0x14a429283fb07f2 0x1d944208847078e))) (q (q (w 0x4c0618761107e 0x203402886c900aa 0x12c333875d0206 0x1fcc301405d91b2) (w 0x17e29484890362 0xa6c148811101e1 0x2324386807704de 0x211c1e3816902e2)) (q (w 0x20fc3b2875d1082 0x15400980c30096 0x203446c80510d92 0x52629487d480e7) (w 0x20fc3b284430ed1 0x9cc0e441598ec6 0x8e408582d10d4a 0x1ffc28580f110ca)))) (q (q (q (w 0x15ec2cb83dd0b22 0x15342a884690c5a 0x181c26a88450aae 0x7040e586010c06) (w 0x1d9c0ac805f0912 0xc741b580730292 0x1d74292876300ba 0x211c0d5883f0eca)) (q (w 0x30c02586671082 0x14436480550026 0x176344880d11b2 0x1482039c0c904e1) (w 0x18e42e34149877e 0xe2c23588e282b3 0x17dc23484608393 0x180c3c2854d09aa))) (q (q (w 0x17c24481c1039e 0xf241fd831d06d6 0x30c025866b0732 0x5c43c38443101a) (w 0x4c0d587ff10ca 0x1b4446c805100aa 0x211c41f842b0f06 0x224a02fc05d0866)) (q (w 0x1e1442282d1049a 0x73c0e58273092a 0x6c412c84850382 0x153c2bd85950c0a) (w 0x138431086230a9a 0x12c335877f0a52 0x21940b887870886 0x15400981ab0ffe))))) (q (q (q (q (w 0x1e0c36888d900a2 0x10cc423883f0856 0x4e2113c05f00ba 0x93412588930972) (w 0x72c11b8785108a 0x6c409d81c1039e 0x1dfc1e38529036a 0x5c42c8804b0cd6)) (q (w 0x4c0d587ff10ca 0x1b4446c805100aa 0x211c41f842b0f06 0x89c0fe805d0866) (w 0xdb631c85b8844f 0x294172832d0b56 0x9cc354830b04ba 0xfe428e841b10ae))) (q (q (w 0x12541a484e309ce 0x122424284db063a 0x15342c986030c42 0x5c402f82270af6) (w 0x1ffc3c388650886 0x1cf421783c70a52 0x20fc3c1877f0efa 0x30c21988470356)) (q (w 0x10ac02a86d10026 0x17440688d900a2 0x17602e842b0f02 0x1ae202fc4e50eb1) (w 0xfea052c05500ae 0x11a42854227866e 0x30c35e432d89aa 0x9c408f88b4878f)))) (q (q (q (w 0xc5c18a81668793 0x1c040e58674862f 0x14960d581cd0883 0x9c2220c7b70881) (w 0x125c264454382d2 0x153e09682ae8a9b 0x219a2a8c6330bf1 0x11ea2acc72300aa)) (q (w 0x15e626784d302c6 0x93a2c8c8c50a11 0x5c4383424f825a 0x16e61eb85088b2b) (w 0x110c39845c789ca 0x1fe424145f98e5e 0x180e33e80128c03 0x188616b821f05a9))) (q (q (w 0x155e2ab863d0a2d 0xb9400288bb0b55 0x49e09380128b57 0xc1a311c8350249) (w 0xbb42124317862e 0xe2c21f44238846 0x18ce2f7861c884b 0x19f629587e50a11)) (q (w 0x1f9c21d46c989ca 0x1d862ec864c8da3 0x14c4201852b07ce 0xc9c2d547d58852) (w 0xdc1a0431f863e 0xb0201bc3f707e6 0x9b23f2c5391092 0x95c27047f38192)))))))) (q (q (q (q (q (q (q (w 0x155c2eb42578912 0x138c282455787ce 0x125c24145d788d2 0x70423484d48ff3) (w 0x914162850b101b 0x10ec15f8508906b 0x181c30d85dc907f 0x142a303c48907ce)) (q (w 0x186e23583dd0fb6 0xf4c272883f0a29 0xfa4416843a8fb7 0x136c2f78626907f) (w 0x167c2dd48418bbe 0x16ee002832f0a92 0x1232422c2450a15 0x18cc2f644b18962))) (q (q (w 0x10fc43a83628c67 0x17443eb843a908f 0x1f5e20286d08ba3 0x10ea424c377087d) (w 0xff4368486587ba 0x22960ad889090cf 0x22d632f81030cfd 0x194e29586530ba9)) (q (w 0x1b4245dc64d0a55 0xa6c34e48c58822 0x232620184050e0a 0x193246cc4030da1) (w 0x14ac31fc63f0c82 0xb92471c5110c9b 0x41433f45b38b66 0xf5c33f48eb8dda)))) (q (q (q (w 0x240e07980f09203 0x192632487e3086d 0xdc22eac5ef0ba9 0x18fc28947e38042) (w 0x1944295463f8a56 0x17bc32285168ca3 0x7cc16845ed8bda 0xdc43f183068c8b)) (q (w 0x24261f986f4920f 0x11823fdc7fb0a55 0x190445d490b88d6 0x190612e85938b26) (w 0xb92486c31d120d 0x1f6428245b18b62 0x1926324852a921f 0x24461b288750879))) (q (q (w 0x177a43bc877087d 0x3341fd45df8bde 0x123401c833e9227 0x164c12d4915891e) (w 0x1bf448587008b27 0x246628d8704922f 0x1bca3f3c7e70879 0x1d841f449019202)) (q (w 0xa3c13647618a56 0x11a4268491b8166 0x1ee617e87b8923b 0x247e130819f030d) (w 0x1f92490c84f0795 0x4841054923848a 0x13d622c84f48417 0x62a0c3c11f030d))))) (q (q (q (q (w 0x47c0c4418b823e 0x13ce22c84f28313 0x11e225dc4570975 0x115c25f447988aa) (w 0x11ee22a847a897f 0x292220c2b90881 0x48c22340a580a2 0x247e090891e888f)) (q (w 0x11d23efc5350fbd 0x11442774475889a 0xcbe16e832e89df 0x502101c1190405) (w 0x113c2544141822a 0x129622784a48953 0xe9a1d4c2df0751 0x45c0bb43a785be))) (q (q (w 0xc1616d830482ef 0x1332222c11b0889 0x14ec40344cd88ae 0x63608f818c900f) (w 0x16ea212c53b0849 0x202c40a45bb85ba 0xc7e16e831e9017 0x236240ac42d108d)) (q (w 0x10a441f48478852 0x1ffe00887fe907f 0x140a30dc5370c35 0x212c42845038a72) (w 0x72629d81c890a3 0x122a3c5470009 0x151400245498a92 0x15162b48124800b)))) (q (q (q (w 0x4922b4c56b0249 0x15bc092456b8ada 0x4962b881248adb 0xb9215bc59d056d) (w 0x16bc172456f8b5a 0x14ae32a852a85cb 0x15722b2c5ef0ac9 0x16a42b3455d8b52)) (q (w 0x15c631c85b48acf 0x15da2afc6390abd 0x18e415b45778c72 0x161e31d8586856f) (w 0x15ba2b4c63b0ad1 0x18ac002456f8c76 0x15ae315856a800b 0xb922b6c6130ad9))) (q (q (w 0x178c2e542e58c26 0x151e2f185468b3b 0x16322d4c5e30b61 0x167c2a4458d8b3e) (w 0x47608e80128a93 0x4a095c12b0025 0x44c00941238246 0x47e08f80128227)) (q (w 0x4a090c1210025 0x1b0c00941298252 0x16b636a80128b3f 0x4a2d7c6db0025) (w 0x1b8400945b18dca 0x172e34d80128b6b 0x4a2f1c6dd0025 0x2c09c40138cba)))))) (q (q (q (q (q (w 0x3e00781388017 0x1112008c0110271 0x133209cc44b05c2 0x14dc405444586ba) (w 0x17be29a87be899b 0x1ffa309c531108d 0x21fc230462b80ae 0x18ee17a83708c73)) (q (w 0x135232ac9210fbd 0x12f40d3812d08f6 0x3c00581208cbb 0x1b0e13c82c08d37) (w 0x188a36ac5d91175 0x62236dc46d08de 0x1f41e446dd806a 0x1f842d046e1801a))) (q (q (w 0x1efe3fd84c88dcb 0x241a3ffc5470b15 0x214c1b443318662 0x211e43c83ec9017) (w 0xd0e1b880330685 0x133c26a81a70979 0x2366059826c90ff 0x392490c2830a95)) (q (w 0x48a072c0b10056 0x622492c099012e 0x1f3c28549278062 0x2c35c4929858a) (w 0x1482495c00f0022 0x125c3df492d8522 0xc0618083668f7f 0x17da497c3a5063d)))) (q (q (q (w 0x20bc1f445f790b6 0x9fc0548515105f 0x136c23f85109263 0x1ae223fc85b07ce) (w 0x147a499c099012e 0x68425f49358776 0x24e62468493126f 0x123249dc01f0239)) (q (w 0x18c4284493d86d6 0x139420382850c63 0x250646184da927f 0x24524a1c8530795) (w 0xbf437e49458956 0x16a430749478796 0x11d2307c19b094a 0x1ae223ac5690bfe))) (q (q (w 0xfc61f8802f0fc6 0x17fe1fb80c30149 0x188a3f1c4071261 0x132a250c4a30942) (w 0x8e427e82d70382 0xb4c0d181f88947 0x128c285493185ae 0x16ca251c6150c5a)) (q (w 0x128c282494985f6 0xa3416a44a38c5a 0xcdc49c494b83da 0x253613d87c69273) (w 0x246627184e51231 0x13d24a7c2250a41 0x21041f34951844a 0x254e23484ce9083))))) (q (q (q (q (w 0x254628d89510a41 0x24aa4aac3570919 0x2324290492b8df6 0xde4324495787fa) (w 0x1bcc1d0894692b3 0x1c0c378864f109a 0x107c17949478dea 0x22644a3441d883a)) (q (w 0x152c308441f8dee 0x7d40f7892a928f 0x7d612b83ec83df 0x144212bc1050581) (w 0x125c288495b90b6 0xf8c1b0841e92bb 0x129630684a4883f 0xa94306c1f705a9))) (q (q (w 0x3e4376865f0d3a 0x257e07981050206 0xc66269831909a1 0x257e382895f0cfd) (w 0x1414285821509dd 0x12ac25b803689df 0xd9a4b1c36112c3 0x1bbc37c82e506ee)) (q (w 0xa0c46a86ec85cb 0x9cc10885a9024a 0x144c11c815708da 0xea427286c90a0a) (w 0x103434e82e50b92 0x12544b187050822 0x1bd435b86ef0df2 0x22ec42d87cd07fa)))) (q (q (q (w 0xecc1cc88050b8a 0x21341e583cf00da 0xd8a141c2fd0c9e 0xe424b1c34b068e) (w 0xbb426784d103de 0x1414234895105d2 0x148428d84e3044a 0x133c1b9836683df)) (q (w 0x141423486f305fa 0xea40f7870509ca 0xa0c4b182e50b92 0xf2c1e783b300da) (w 0x201442687cd0b8a 0x107c1b082fd0c9e 0x7be44c86f307fa 0xea2141c2430249))) (q (q (w 0x1b61e583cf00da 0x2542172c3590681 0x1bf21d4c51b0776 0x1e435c41ef83de) (w 0xfe40788033008a 0x7c4495441f87ee 0x258e07c867e8b93 0x1bf44b2c2fd06cd)) (q (w 0x20142e283790de6 0x23520f7c1ef0e02 0x1c41d348d5854a 0x12321d3c4dd09b6) (w 0xb5a4b3c4ad066a 0x120a4b4c10f03ee 0xb621a3c351068e 0x8e413986ed03ee))))))) (q (q (q (q (q (q (w 0x1b2427285150fb6 0x10dc1bd865f12be 0x1f3442d882701e6 0x193c45d88050da2) (w 0x7bc4ac87010de6 0x208421d41ef8e06 0x10ea3edc51505b3 0x25722d2c2c10b4a)) (q (w 0x258c34e495d89ca 0x7be44c81ee92bf 0x25ae066833d07f1 0x25b613882990311) (w 0x9ba4b7c29104dd 0x25c60c280bb8176 0xeb24b9c5a10589 0x135a4bac3f900fa))) (q (q (w 0xbf41e54977892a 0x25ee27f851492f3 0x9ba370c07f0dc1 0x25da4bec28d02fa) (w 0x12dc4a8497788d2 0x25fe1a083f892a3 0xdc1d6800d00fa 0x7be0f786f69303)) (q (w 0xb024c1c2991255 0x24da478c67d11e2 0x24de246849306be 0x107a4c2c50f0905) (w 0x136a20fc0b50212 0xfe41cc831d130a 0x104434e80b507ee 0x9fc2f6843c930b)))) (q (q (q (w 0xc7430049878822 0x18061fb83f90732 0xfca4c4c4ad0919 0x9ec160497592ea) (w 0x209613d88249317 0x1482258c3350961 0x5da4c6c4b30532 0x136a0bbc5450aee)) (q (w 0x14822bbc64f0b46 0x263e25982a98552 0x7d40ba83a50a91 0xffc4ab85b30dd6) (w 0x1adc37786f90802 0x7d624184950912 0x1a72497c39d125d 0x263e1fe8405131e))) (q (q (w 0x194c4bcc3a112f1 0x264e25c851c9323 0xb424c1c21f1305 0x42c34e4995851a) (w 0xf9c18e863a932f 0x18ee2e6882b0796 0x24e449b82ed12e9 0x266e025865e9333)) (q (w 0xc124cec67f0206 0x15242dd85b705c6 0xfa400b802700d2 0xb8e1e683cb07ce) (w 0x256a2dbc1a1030d 0xdb419745bb892a 0x12cc28e432f90c2 0xe2c07e843c86db))))) (q (q (q (q (w 0x266619b899892b7 0xc124cfc6330991 0xc161e683cb002e 0x2622171c3a105c5) (w 0x1f41f843338666 0xfe403e80a487e3 0xf2a052c3370fee 0x1f6421d49898b9a)) (q (w 0xa8c14f892a9343 0x7440eb854a9347 0x18ee1d0863a83af 0x7bc378899d0da1) (w 0x1bf24cec6f71132 0xe3446b49a58fbe 0x15e41ac865c871b 0x1fbe3f7850a8cbb))) (q (q (w 0x17942e6882b05c5 0x16a431442e38876 0x235e1e9843e8c53 0x1bc44ce83fd0149) (w 0xeac1fb40a583de 0x26a60ba8488934f 0x22ec47d88c31309 0xfe419b86ff0886)) (q (w 0xff4208869d016a 0x1bdc4ce84030dea 0x1c0c37e81ef0de2 0xcec0c349858e0a) (w 0x263c4ab848d091e 0x2bc040433b8956 0x243e487843e92af 0x1f842f284251335)))) (q (q (q (w 0x1bc446f833b0e02 0x1bdc4ce898503de 0xbb44a8433b8dea 0x7d4195854892a3) (w 0x5c17d806b0b66 0x230c1e683cb09c2 0x22ec2ea85df11f6 0x1bfc37e8443100a)) (q (w 0x1adc37786f90676 0x26741ff8401130a 0x1c0c37983a10dee 0x1bdc37983d30dea) (w 0xcee1b987e883eb 0x1bc44ce83fd0bfd 0xfc22ffc1f503de 0x230c21f860106e6))) (q (q (w 0x1f8445d85e511f6 0x7d21f8c6ff0886 0x1bdc2ff83f1014a 0x7d44c2899d07fa) (w 0x1c0c37e81ef0de2 0x8f42a540a59202 0x7d617684ba83df 0xe2c21286330995)) (q (w 0x17fe1d083cc87e3 0x132a319c3a10795 0x8842e4498f88d6 0x20dc16982d50a3e) (w 0x1a7407988eb054a 0x2944c288b512c6 0x29637b899d07fa 0x3c22e4c4e50fc9)))))) (q (q (q (q (q (w 0x1f8445c48b5812e 0x23ae05788b49173 0x26161f3887907a1 0x16ca2a9c55304b9) (w 0xb4a4cdc2030b1a 0x1714304499d8496 0x25064a085ce8c13 0x1bda4d5c07f0759)) (q (w 0x10ea052c0a50a6e 0x10922f6c4110bda 0x1f6a4cfc38b133e 0x3f43ed49ad8822) (w 0x1f644d249af8822 0x43c32f84250fb3 0x1f6421d49a581e6 0x13944d2869d0822))) (q (q (w 0x1c0c07980a50a4e 0x258e4b1843a8fb3 0x1c0a3e9c46b0fa5 0xe7c10149a589ca) (w 0x161409c84db09ba 0x12842a585450be6 0x1284123867e8273 0x934495439f870a)) (q (w 0x14222f9c21f0542 0x26962f487cd134a 0x13ac25049b18876 0x11c409c49b389da) (w 0xa24143827f08e6 0x257428885050fbe 0x192c29384e50a2a 0x1f342f3885b0bca)))) (q (q (q (w 0xe7c28541398bd2 0x1bbc37c84cb098e 0x142c0a985270d6e 0x142a1cfc52708e6) (w 0x26d62938473048e 0x149c1c284710995 0x26dc1cf89b2936f 0x145428b84ed09d6)) (q (w 0x17a430c885b0f9a 0x1bbc37c85eb0bce 0xb5c0e085270d6e 0xe7e05282d304e6) (w 0x7c4495829d12bd 0x10ec21b838b0cbe 0xb5c0d18527073e 0xfd21cfc0a505a6))) (q (q (w 0x394019808b077a 0x3c445a801d0d72 0x1bd434e829d016a 0x3961fe84030822) (w 0xb4c0728899073d 0x1f64380439f8e02 0xe7e38286f7073e 0x1bca1dec0a907d1)) (q (w 0x43432f43f587aa 0x1bdc44c839e89d7 0x13b62088996873f 0x1f6605285271349) (w 0x7ac4cbc24b1255 0x1f6421b838b0cbe 0x29429382d502c2 0x1f644b149a58472))))) (q (q (q (q (w 0x149c4d285f30d3a 0x7e23ecc239014a 0x2d407381a500c2 0x1bd434e82d502c2) (w 0xff4201841101ca 0x39644c87010fb2 0x1c1405285271361 0xe7c07280f30472)) (q (w 0x39427687050dee 0xfd438286f7073e 0x9ba072c6f70cfe 0xed42b9439f82fe) (w 0x35c0a98197069e 0x60413840d981b2 0x11c423984a0832f 0xed60c28270869f))) (q (q (w 0x1692250c3dd0da1 0xb02276c3dd048a 0x15122b9c23d0502 0xb022d2c1c3038e) (w 0x4923ecc2750476 0xfea44cc1c3038e 0x9ba4b1c3990192 0x101441f49a5817e)) (q (w 0x26de14d826e9363 0x21ea4dcc4e50a09 0xfca43dc6330742 0x6fa1f9c3f900fa) (w 0x1f3428249bb8316 0x26fe18e8368937b 0xf9a4e0c37b1029 0x1014416c43b105a)))) (q (q (q (w 0xbf440589789387 0xe8442389789017 0xfb443c83ca908f 0x123c1ac833e90f3) (w 0x21d41b249c58926 0xf7c17483e0938f 0xf8631484ee87bf 0x24a2277c29d05a5)) (q (w 0x9aa314c1cd08d6 0x13d2494c26f00f6 0x215c1fb49c98776 0x21b643684da9397) (w 0x4824e6c2730a39 0x274603b89cf803a 0x274e09681df1125 0x4824eac3550721))) (q (q (w 0x16dc246407780ee 0x23e424445b78926 0x4fc09e88bc93af 0x14741af8420827b) (w 0x73c33049d98a3e 0xb8422588bc93b7 0x27760f689948897 0x12fa4efc31d0911)) (q (w 0x13a431149e18352 0x139428349e389ce 0x72c13d82c293cb 0x2d420d83f88587) (w 0x26404b882293cf 0x25b64b6826c93d3 0x244c1d683b907f1 0x22be45785129227))))))))) (q (q (q (q (q (q (q (q (w 0x272a4f5c3b90759 0x24d61748417126a 0x18c627283dd0c61 0x27b60b884430909) (w 0xc5418349ef8eea 0xc5624b8512860f 0xee01d803d1179 0xf6051808301ad)) (q (w 0x124a45ec44309b9 0x19924f8c48f06b2 0xdf426549f386f2 0x27de4e3843e93eb) (w 0x1ac24fcc53b06f2 0x1aa24fdc7af118a 0x104421d49fd850a 0x2806257848e93ff))) (q (q (w 0x9ba501c37906c9 0x27841374a058192 0x14aa4f0c9f1091e 0x21cc1b34905920a) (w 0x2c2d84a0785fa 0x2a504c799001e 0x1af2505c1e103ba 0x283638a800f0016)) (q (w 0x2c08f811d037d 0xf4c41f4a0f801e 0x6fc017893a9423 0x284e1d0883e9277) (w 0x24ea506c0111419 0x445074a159252 0x285650a826e941f 0x285e28e83bf09e9)))) (q (q (q (w 0x231c2834a198a42 0x3c00886c08a0f 0x1b02463c72d0016 0xd7425e4a1b80a6) (w 0x4aa1aec4d109aa 0x286a50ec04f00a6 0x26842844a1b809e 0x287e1e987249343)) (q (w 0x288606080c50d81 0x2442511c07f07f5 0x14a4293837b064a 0x202640487069223) (w 0x8b424781a904d5 0x1c92512c17d088e 0x2712513c72f05fa 0xe843f14447888e))) (q (q (w 0x5840ae81be8fc7 0x12cc50b898c9453 0xe84508498d8532 0x52427a4a118a4e) (w 0x250e4a183668293 0x274a4c4c2fd1311 0x5242794a178972 0xdec1c587548293)) (q (w 0x100c20286b49457 0x3140608832945b 0x27cc21f4a2f8e22 0x27ce2948527084a) (w 0x14a429381cf133d 0x1a0407c869e9463 0x26c629389b09467 0x1a2a51ac3dd0cf5))))) (q (q (q (q (w 0x20444044a3787ba 0x149c1bd88769013 0xe2c30d48778a52 0x1bdc3808a398206) (w 0x28ee33f865f0dfa 0x28f638884050d3d 0x4a51fc4ab09a1 0x29060298049009e)) (q (w 0x20fa521c1bd04e1 0xacc4954a458806 0x10443bd4a47918e 0x1d5a516ca2d0d4e) (w 0x1b6c3d2405f80be 0x113427284e90dce 0x292e27287a89493 0x293633c84e50ced))) (q (q (w 0x268629485271341 0x293e062803104dd 0x17fa4e8c9d104d9 0x293c4e845d18ba2) (w 0x294614582d293a3 0x9c2529c35f0975 0xbf443b4a558242 0x29660c089c494af)) (q (w 0x23de00688f71155 0x147a44dca2d1135 0x884516c51d14a6 0x6fc0c0835c94a7) (w 0xf74081899e94b7 0x5ee0bd8a0094bb 0xe4e1c982e70729 0x144a1c8c2ed0721)))) (q (q (q (w 0xde421e439584f6 0x297e23584c69403 0x214c1b14a61839a 0xa6c4d243638796) (w 0x8340358202934b 0x83614882d080d7 0x253e255894f11e5 0x1472531c1f30419)) (q (w 0xc941f54a658956 0x29a605f83f694cf 0x1212436c86d08c1 0x16142a24a6b82e2) (w 0x14b429b87888b0b 0x110c3f6865094db 0x26161d089848fdb 0x1d72537c3d70d01))) (q (q (w 0xf5c538c68907ba 0x29cc1e9868c94e7 0x180a538ca7114e7 0x6a44494a7587ae) (w 0xb5a53cc13514ef 0x31c08e4a7b849a 0xf543a44a7d8186 0x17dc2314a7f8d0e)) (q (w 0x77415182d08bef 0x2a0e01881be9503 0x472542c2091485 0x226a543c0c50182) (w 0xbca544c3fd07ee 0x69c2224a8b89e2 0x20962998824888b 0x1a6a2a6c52f0a99)))))) (q (q (q (q (q (w 0x14b42cd469b8022 0x2a3621785fe8b37 0x25e250bc135142d 0x17407249798862) (w 0x15ce296857281cb 0x112a3ecc2b10fb1 0x4d4512444b8236 0x280629d8a00944b)) (q (w 0x29824c6c1331319 0x14fc12b4a618a6a 0x24fe296893e84af 0x264216ec2dd065d) (w 0xacc161432f8862 0xbc617889348587 0x1fc247bc0c311ed 0x14b436447f18a6a))) (q (q (w 0xcc617383308d93 0x211a49ac53b12b1 0x14dc27648478862 0x21e6217887889db) (w 0xd3a4acc53b133d 0x14c44d7434f889a 0x267e22789b29323 0x253230fc2b30c3d)) (q (w 0x45409e494d8562 0x1b6e22686da827b 0xd8a4d7c05d1475 0x14dc48743638866) (w 0x26ce29b8a5c921f 0x18a251dc4e71491 0x14d425146298566 0x14e629c88348947)))) (q (q (q (w 0x18ca171c42905c5 0x10b45014633885e 0x28062168a00906b 0x27e24aec53512b9) (w 0x14cc16149f9885a 0x274e09a89d28587 0x261a49ac42d1269 0x41427649878a62)) (q (w 0x21ee217887a89db 0x2532405c4331015 0x14b4318494d8a66 0x261621789848c63) (w 0x281a314c53d0c51 0x10bc31d4a038866 0x281e13c87c68c77 0x10ac17e837b06cd))) (q (q (w 0x80c01387fe8857 0xf9c0348093041e 0x2a3427084db07d2 0x1ffe29484430742) (w 0x26c2506c7151419 0x66c31149b18742 0x34c205840f1493 0x20e050808301aa)) (q (w 0xbb41ad88510559 0x239418c84d3025e 0x284a050c89313a6 0x35620280d38152) (w 0x34e538852701a5 0x11540d48a0f1255 0x188412684d509a6 0xdcc15a82d705aa))))) (q (q (q (q (w 0x1044413843a90a3 0x12e428587050c6e 0x8e4126824b1256 0x29c415a85290a4e) (w 0x14a429385ec94bb 0x227448684828bdb 0x14a4293843b0bca 0xad437e844314e2)) (q (w 0x118400c8140921b 0x120c302855108c6 0x15bc2ba8907063a 0x1c0c221890d0816) (w 0x1bfc0a584770dfa 0x17b438284ab1346 0x1bc452e82d104e6 0x1a741bd8381070e))) (q (q (w 0x1be4377865f0dee 0x11a408580f314e2 0x434269849509aa 0x661b982b510a2) (w 0xe060a1804f1375 0x15be125829f05a1 0x12ac1c0890d941e 0xdec33c49bb8972)) (q (w 0xdec3514a5d8eb2 0x9fc2f64a8f8cb2 0x2a465388a5d151e 0x1412549c1a10315) (w 0x149c3c384e5115e 0x1e24354827f14e2 0x644dd80571522 0x134c2348455092a)))) (q (q (q (w 0x944086810b09aa 0x6642880f306e6 0x21460df8a831525 0x283c457c24b05a1) (w 0x9341258a0e9523 0x2a5617384bc9527 0x8bc168847b0352 0x2a660278808952f)) (q (w 0xdec54dc0490cc5 0xac402b87230e52 0x6612880191012 0x255a54ec37b0e51) (w 0x1240884087810e 0x21c54fc8b512af 0x1f8c3934aa1812e 0x21c3508aa10186))) (q (q (w 0x231c255873709ca 0x149c0a182331126 0x5ec04b872d0a52 0x1cd4128880911be) (w 0x2392043c2b10e4a 0x259c06183fb0916 0x170442689790e4e 0x12439182fd06ce)) (q (w 0x14a404381bf00ae 0x944404801914e2 0x1c9439a872f11be 0xbf44a140878562) (w 0x5ee1cc80570e46 0x14a43978725010e 0x202400c82b114e2 0x14a40bd408784a2))))))) (q (q (q (q (q (q (w 0x1cbc128880914e2 0x202a0bdc2b10e4a 0x22ac393872d864a 0x1f8e39880570e46) (w 0x1c9c02b872d0e45 0x1c940bd87e30186 0x64538872f0e6a 0x1cc400682511012)) (q (w 0x2842043c2b1010e 0x21c50d417b8806 0x21e15882511012 0x1a943ae89870ed5) (w 0x12e44c387048fc7 0x9344cb4943892a 0x1f3448e850a932f 0x17cc16a491d8bd2))) (q (q (w 0x24722f9c10b05ae 0x265c4af843f1286 0x29c429485270472 0xad434e80870032) (w 0x1bec0968a76923b 0x1bec4494943856a 0x215c37a495f856a 0x24641fe86f301a6)) (q (w 0x257c09782ad0e06 0x250c37d82510632 0x247416882d701e6 0x21c2f9869d0dee) (w 0xe8448446fb856a 0x95418e84e10732 0x110c37984850906 0x146438186ff0dfa)))) (q (q (q (w 0x12544c387050956 0x1794325889d056a 0x14a42938a71087e 0x115422b84d084ab) (w 0x1a8c4c387589213 0x10fc2f2887306ca 0x246653885290a4e 0x210c3c082fd06c5)) (q (w 0x4ac04083991232 0x29c415a8493063a 0x237c027805300ae 0x246454b835c9233) (w 0x6f444984950fc6 0xa7c10d8223046e 0x3cc08580ed01de 0x4cc125862105a2))) (q (q (w 0x21c48480190a52 0x134418c847a8fc7 0x1f8c53c8a0e9233 0xbf43d249439212) (w 0x8bc428495f8eb2 0x250c16889d3095e 0x242412887e3141e 0x26ec05044af810e)) (q (w 0xb5c168810b055a 0x12bc097812d049a 0x242412880570092 0x11a448740a1810e) (w 0x3cc12a84d10df6 0x14a448e82d705a2 0x17cc34e801914e2 0x6615a80a1010e))))) (q (q (q (q (w 0x1bda043c12f1121 0x6615a80a10032 0x11ea050c1431125 0x149c4d64255952a) (w 0x21dc33144af8a52 0x34e20280d28be7 0x10fc4f98a2b0ce9 0x286a37dc5290a4e)) (q (w 0x22044bc47e380f6 0x15c391488185fa 0x29f439388811127 0x1c94538813b028e) (w 0x11ac39a82511012 0xac400c87330e5e 0x1c9c42789789103 0x8e406187230a16))) (q (q (w 0x220411b8a1b00ae 0x149c397873508d6 0x1ccc39287e314e2 0xac412888090032) (w 0x213e07c86a08fc7 0x25c36080351275 0x94440487e30132 0x25c50d47e38562)) (q (w 0x220615882511012 0xee04d803b00b5 0xbf404dc8770e51 0x1c8c538872f0e4a) (w 0xac4128880900ae 0x12433180f101e6 0x94440487e31102 0x25c08f47e38562)))) (q (q (q (w 0x2a4c02986d69103 0xf3c17e86c48daf 0x2476047809713d2 0x250e1e584d908c1) (w 0x1f3442685510fbe 0xdf417e83670b82 0x19ac42187870eba 0x29c415a85290f86)) (q (w 0x16c04e80da8b83 0x92441a83530d46 0x18442c7831d0f6a 0x152c2b4848d07fa) (w 0x54c24a81990a36 0x132c22884e3042a 0x1f7c3de850b098a 0xac4538852708d6))) (q (q (w 0x16e1c5850d08fa 0x199c17e837906cd 0x18643e6805b0cca 0x15742b388730f82) (w 0x17c42f285eb0bd2 0x29c429485c10df6 0xfec3b9405b8032 0x1ab44fc80d3063a)) (q (w 0x1e8c3a887630f02 0x1e1202dca7100b6 0x1d543b387a114ae 0x1fc02d809d8cea) (w 0x8dc10d82ad0416 0x15c077810b01da 0x237c00c8a710092 0x62c13982d701e6)))))) (q (q (q (q (q (w 0x6fc3f182d1033e 0x23b202dca8304a2 0x170437d85e90f9a 0x64538852701e6) (w 0x115c06189148abb 0x2a4c0c586d705de 0x15c16a80f1033e 0xfe442b87a48daf)) (q (w 0xc743b984e50df7 0xe2c4fc80d30fba 0x1d443b187810d5a 0x15743c686710f46) (w 0x3cc53885290a4e 0x27407687e30216 0x3cc1c983df0636 0x15c01183090dae))) (q (q (w 0x8c423c804900a6 0x237c02d8239049a 0x29c412881bf1506 0x1e9202dc7e30032) (w 0xb5c3f1409d88d6 0x1d544b287668463 0x8bc118455d8a52 0xdf4421422f80b6)) (q (w 0x1f8c08682b50cd6 0x10143344231845e 0xe2c02b86648daf 0x1f8c086823106f2) (w 0x15c5154231845e 0x6411887850cea 0x8c611787e3021a 0x21cc3d080570ab9)))) (q (q (q (w 0x643c2843f0bca 0x8bc079852714e2 0x16d241ac2310a52 0x17141b348ed809e) (w 0x1d7417e84650bfa 0x14a43e187810e9a 0x19c443b8750930f 0x10fc2f287c1111a)) (q (w 0x26424d6c5290a4e 0x14a413f89bb89ca 0xc7437d89f394e2 0x34c3b980c306ca) (w 0x1e343a886710f46 0x29c421f85e510e6 0x146a37dc5290a4e 0x27cc3a5875910ae))) (q (q (w 0x19943ab849501a6 0xbf427184c50e9e 0x26b437d87df08d6 0x17a43e685eb0c32) (w 0x14a42938a71087e 0x11e41c983090636 0x50c08680230032 0x15c0a3898707be)) (q (w 0x16c09d87e3106a 0x1bee118822f01e6 0x110c1b283230f69 0x112c2a587690c22) (w 0x131411f8199133e 0xbe418084630996 0x1f7c235888d0c36 0x1a243b18749136a))))) (q (q (q (q (w 0x1bec36387390ebe 0x21cc3e086190f9a 0x10fc2f285eb0bd2 0x14a42938067130e) (w 0x3cc02d813b14e2 0x15c41a8231045e 0x16cc1a980828647 0x1da401284e70a8e)) (q (w 0xbe418084511046 0x15a42c782490e92 0x54c10a81250a96 0x132c262850b0332) (w 0x1f3444687bb0f7a 0x159c43987c10c32 0x17942f585e908a2 0x149c21f890f0be2))) (q (q (w 0x4ec1588a710a52 0x1d743b1846b028e 0x8c411780f300b6 0x20e1918057106a) (w 0x942a380910799 0x1d5c362812509b2 0x6640a982150d0e 0x1ef417e830308a2)) (q (w 0x132c262850b0f76 0x11ac44687df08c6 0x1f042e685290a4e 0x1f342f586190bca) (w 0x13c2d740258bd2 0x14a4293843f004a 0x960a3813b14e2 0x940a9c5c10f01)))) (q (q (q (w 0x8c402d80f30106 0x1f8c0868057106a 0x1a92012c323045e 0x17943e0888d05fa) (w 0x1ab435186a9087e 0x8c441a8057004a 0x29c429485270216 0x3cc02d813b0fc6)) (q (w 0x3943f14025845e 0x143415a80250032 0xb54151899680b7 0x139c2d9408385ae) (w 0x20c08689ae842b 0x643f1805b0e0a 0x245a02dc2b5004a 0x1c0422184991292))) (q (q (w 0x8be37e86ef0df2 0x123c2468039030d 0x152c11786ff0463 0x131426584950332) (w 0x1bcc23587df09ce 0x1f3446f86fd0e06 0x17ac2f487c10c32 0x8fc1c588070bca)) (q (w 0x1bdc33f865f0296 0xb4408682a31346 0x29c429485270106 0x6438082510fc6) (w 0xad401286f90d6e 0x94072805b0472 0x6615a80190fc6 0x268c012c99705a5)))))))) (q (q (q (q (q (q (q (w 0x16e08681f103d6 0x8da041c10b09dd 0x2244095822f840e 0x926028893300aa) (w 0x1bcc1248a570de1 0x1bdc07e86fd14e2 0x7cc49580830d3a 0x7dc32f81ed132e)) (q (w 0xad415886ed0032 0xad411c89ae8493 0x17ac30c898e85f3 0x235434e80fd084a) (w 0x16c32f838b05f2 0x14a429386f701ca 0x1bb400c81c114e2 0x92438086fd0562))) (q (q (w 0xac454d405b856a 0x15c02d424980b6 0xde412481e50cca 0x92602d80190716) (w 0xbe6335837d0e99 0x8da180c04f00b5 0xe8443c43238496 0x640f2815286a7)) (q (w 0x8da0a9c24900b6 0xdf444942498416 0xac40a980490cc6 0x26f430b415380b6) (w 0x1e2426584e50897 0x29c429387c30f0e 0x13660a980190382 0x19c43d189f30d59)))) (q (q (q (w 0x15a604e84ef88d6 0x132c26484950a3a 0x149c21f85eb0c32 0x640e08a710a52) (w 0xbf44a1458f82a6 0x1f3428280570e9a 0x185430b85cd0f82 0x1e043c3875d0996)) (q (w 0x3cc165858f0f86 0x70453885290a4e 0x16c00c81e502a6 0x123c4f884be8b1f) (w 0x170646f81b9097f 0x170402b88f71439 0x132a2e0c1331136 0x10dc2f586190ad2))) (q (q (w 0xb4c14f84d90b82 0x29c429485270b1e 0x7940a984c10382 0x1366041805b0032) (w 0x1e7a2b4c46b0f45 0x247411b45c188d6 0x13c02980570376 0x16c00c8a710a52)) (q (w 0x136402481fa8c23 0x16c00c812f0266 0x10fc39441fb8982 0x11ac265861d104e) (w 0x29c429485270e5e 0x54c00c81c10562 0x8fc51c44d981e6 0x1364085858e8df7))))) (q (q (q (q (w 0x11ac2e684a289b3 0x1a6c00885af0c22 0x54c5388a0b001e 0x7840ee84d903f6) (w 0x1dfa251c01900b6 0x217442583fd086e 0x209c3e687df09ca 0x11ac265861d0c2e)) (q (w 0x149c251878d0f32 0x70453882b50a52 0x7ee0fd81530032 0x25c45a807b046d) (w 0x13640fd8a1b0376 0x7ee02d80190562 0x29c429387d30e5d 0x54c00c81c10562))) (q (q (w 0x29c429387d2856b 0x128e0a980190382 0x29c4293844b0995 0x112e0a980190382) (w 0x282c00780110b5d 0x8da26cc1e103ba 0xc6a2c7c1470132 0x14442b83090726)) (q (w 0x25c0dd82368613 0x163c01183090b5e 0x12543d287730a42 0x25641ef84ef01a6) (w 0xb4c35680f30f02 0x136410e82250106 0x19c43d187630896 0x70453885290946)))) (q (q (q (w 0x78423c81e508b2 0x16c0fd84e3056a 0x227a011c4c10032 0x640e08a710a4e) (w 0x92c26c40d382a6 0x34a0a9c78d0e5e 0x8c0a9823908d6 0x8e158801900b6)) (q (w 0x1d72069c49712b1 0x7ee3c3876d151a 0x8963b484e50ed5 0x1cda15ac3250911) (w 0xff42038731129e 0x29c41a9887b064a 0x1ccc0f181df118e 0xac400c805b0046))) (q (q (w 0x2bc39386a105fa 0xc26158809f0186 0xc2445a80f30135 0x1c8c39282fd0e6a) (w 0x1cbc5388a1b00ae 0x8c39981e90cc6 0x26e158801900b6 0x25c00882070645)) (q (w 0xc0402981bb0b6a 0x79c3ca81e103ba 0x8c00c805b0136 0x8e0c08a148033) (w 0x197202dc3dd1341 0x2dc136409b86aa 0x16c40bd88308377 0xa341458a0e82f7)))))) (q (q (q (q (q (w 0xac649e84d2840f 0x4cc44b86dd04d9 0x224411b43018516 0xc6e255892c8613) (w 0x264a191c1f311f9 0x26821a9c4b90292 0x144a225c3dd0822 0x149c24b84430bee)) (q (w 0x1e64272879c88f3 0x20c42728a088947 0x128c005800f0022 0x3c00881228947) (w 0x1a6a091c4530016 0x13943d644ef840a 0x6dc168458f8f5e 0x131a2fbc28b112e))) (q (q (w 0x110c23584dd1162 0x110c48546118a4e 0x32c511826c8c3b 0x14a4293895a8cbb) (w 0x1e760a282368dbb 0xa5c27747b583f2 0x10ea3e9c27104de 0x4cc52947e38272)) (q (w 0x141e2938506900f 0x20d6294852710c9 0x13d2432c3d71519 0x7d65168a1903ea) (w 0x149c1ee838b0fb9 0x20bc2cd48798a52 0x14a61d08529080e 0x11e6272846b08f1)))) (q (q (q (w 0x22360fa81a71431 0x224e25f81a7091d 0x166a12ac25506b9 0x166a1aec52d0c9a) (w 0x24ea326c43b1042 0xf4c36848218196 0x22c614a826c913f 0x180a47bc8b50c05)) (q (w 0x180a47ec0970132 0x2c347800f0022 0x2c2f149178d1e 0x24763c88011001e) (w 0x47a496c1791251 0x1b1249dc0110016 0x1d3c008800f0016 0xc944e38438927b))) (q (q (w 0x29400c86ea8873 0x1c3c396870c8dd7 0x250e38c871d0e2e 0x1c3c38584050871) (w 0x17438c869f0e22 0x1d34192876c8873 0x256e148826a9293 0x12824c3c909141d)) (q (w 0x1743c386970a6e 0x20cc20286cc8943 0x2c419498f8b96 0x4a4c9c00f0022) (w 0x4400585cb01fa 0x3e432b499f801e 0x14dc3f449a381fa 0x264e3bf8992935b))))) (q (q (q (q (w 0x3c008800b0b5d 0xa7c16949b58f1a 0x271e0088a08937b 0x3f4385837b0871) (w 0xb5221cc69f0cc2 0x642c949f3821a 0xbf4192879e8b27 0x1cca4fcc36706ca)) (q (w 0xb52504c5250f6e 0x4cc1274a0b83d6 0x154e2a983ea849f 0x16a250ec1990a25) (w 0x91412b4a238812 0x2486140892094a7 0x2cc4e8c9d101e1 0x29de53887f094af))) (q (q (w 0x2a4e20684090b65 0x212254ac33d0925 0x1034511484987b6 0x2a5e538867c9447) (w 0x277a2c2c5850405 0x23e424249df82d2 0x18f44bd86d09537 0x21242a58a930fc2)) (q (w 0x1f842f285730582 0x1b424bdc7e10b42 0x277c1fc4aa194e2 0x3e425749df84e2) (w 0x17b607c85ec9547 0x1f82552c0531045 0x15ac2524aa78032 0x15ae1c684d2894b)))) (q (q (q (w 0x1a22554c1010d11 0xdec3f34aab81ee 0x217a556c6a50822 0x4ec0df4aaf8542) (w 0x2abe14e8aae9563 0x1d741c584110fcd 0x215a559c52f00ba 0x10141de4ab58632)) (q (w 0x2a5e02e8a96877b 0x2ade13c80190f8d 0x217a55cc0190da1 0x7344a64abb8546) (w 0x2afe1ed8436957b 0x2412560c4030a29 0x2aea482c01902e2 0x12ac2694abb853e))) (q (q (w 0x2b160f687669587 0x1472563ca231131 0x2840df4ac9843e 0x8861108ac89597) (w 0x1a24538833b0a71 0x14fc3f0862d0b42 0x1c3400c805d0eba 0x2b2622184e08677)) (q (w 0xcee392833b0ecd 0x2112566c7e10a05 0x1f84316868914e2 0x1c3400c876308d6) (w 0x1c943ae853f00ba 0x1b94400433b8676 0x12a64a384a8908b 0x203a3fec46b0ff9))))))) (q (q (q (q (q (q (w 0x2b3e2c189478032 0x110c45d88fb0911 0x1d74453833a95a3 0x2aa4392433b8e4a) (w 0x217c55d8a0a914f 0x2aa619d824b049a 0xb4c16b81f11575 0x1ad2554c33b1552)) (q (w 0x2ea55dc6b309ca 0xf4c21d40bb82fe 0x9c40cf82ae95a7 0xb7c1e84ad584da) (w 0xe2c3d74ad785b6 0x2b6e14286a295b3 0x235a56eca8f11ad 0x2b4c56e841114ba))) (q (q (w 0x19941bc867491af 0xdec3384a2b9456 0x104409c86dc95bf 0x2b861bd874a8dbb) (w 0x2b8e21d843f0806 0x19fa572c37b0cd1 0x1f1a573c6830566 0x3c49d4ae9839a)) (q (w 0x1e663cc89c69277 0x271e569840515b9 0xb9601c848b05c9 0x2b4e39482b30ded) (w 0x1ae635c82b30d81 0x1bc438189790df9 0x100c3bb4add8dea 0x100c3344aeb8f5e)))) (q (q (q (w 0x16a444c4aed8cf2 0x103c20585b295df 0x2bbe11e8aee95e3 0x6d2038c0710405) (w 0xa141ae4af38276 0x2bde439842a95eb 0x1aba036c30d00d9 0x141257cc6b11586)) (q (w 0x492228c451089a 0x16a411e824304ee 0x2bee1c388a30f8e 0x7be57881ef0581) (w 0x144428a834d0c1d 0x17641a283ea8c1f 0xd1620088bb0fce 0x6ea57ec9090f29))) (q (q (w 0x14f457441bb8412 0x2bfe0b581b095d3 0x1600285610159 0x2b607f81070cb1) (w 0xfa22b0c377157d 0x1f52497c3eb125e 0xbf423347d58742 0x1d5c1e989b8957f)) (q (w 0x2c00885ca9373 0x442da4b01801e 0x281a581c00f0016 0x188a29fc53f01fe) (w 0x188e36f87930e86 0x281e3d584030ee9 0x16aa4e6c4e31399 0x228412f45ab8736))))) (q (q (q (q (w 0x1a8212fc52709c2 0x67449d48a1880a 0x1a6a583c163160b 0xa4443181f503e6) (w 0x2c2e15183529613 0x2ab63338aad0ed5 0x1982586c3d30cf9 0x1e9a587c7170856)) (q (w 0x1d22588c71b02e2 0x4cc0fc4aad955a 0x276c38d4b13825e 0x2c5622b823093b7) (w 0x49a58bc7c313e9 0x27b43564b19867a 0x282e1468a0a9637 0x1cca58ec1ed05a1))) (q (q (w 0x1b3258fc695020a 0x2c86008800f0016 0x2c0a591c38b0fd1 0xde43f44b038f2a) (w 0x2c863b88b20964b 0x29fc1bd83dd0cad 0x27ca53fc43b087a 0x24ec4ad49f383d6)) (q (w 0x2ca64318b2789de 0x1962595ca2b0fd1 0x268e4d1867b0206 0x2cb648b80f91601) (w 0x1a624f9c2a313e5 0x226c3684b2f87ba 0x2cce1ee86809663 0x2cd635184110eb1)))) (q (q (q (w 0x10fc21d840314b9 0x1ebc20886b0966f 0x29fc2018b2e9673 0x226c5504b3b966e) (w 0x20a61268828967b 0x2cfe34380f90d45 0x40c34584030d31 0x29c4515864915da)) (q (w 0x2d0636487988c93 0x24d434a80f90d61 0x3e43554935967e 0x1d2a596cb2d122e) (w 0x1de259fc3eb06ca 0x1dec36587770272 0x14525a1c73b0d4e 0x22a5a2c76b044a))) (q (q (w 0x22e07180e70782 0x1f3447184c30a09 0x73c06940e38c9e 0x100c5768a070eee) (w 0xedc1f040d38a1a 0x1fc41c2834b0f9a 0x26b4368864f08d6 0xf860998b0a81cf)) (q (w 0x237c261c4ab0461 0x100c1714b0b87c2 0x1e9436c87410f46 0xbc44d542e38ee6) (w 0x2fc20d8a6904da 0x1dec51b8ae29357 0x2b8e53f8b3b15da 0x10ec57680d315b1)))))) (q (q (q (q (q (w 0x2d0437440d3887e 0x1d5c1bd867695b3 0x1d8c11287f09677 0x1eb25a0ca710ece) (w 0x2cd25a3c7af0d92 0x2d2621d843f06f2 0x142c55d84110139 0x2d2e32787cd0cfa)) (q (w 0x2d3638f81710f55 0x2d2e21d8b4b168d 0xc025a7c4e50a25 0x2c9449e4301840a) (w 0x29343ef4b519606 0x1e325a9c7eb0cea 0x2c0c27784a30fe2 0xa8c58e4b55840a))) (q (q (w 0x237614f88dc963b 0xdb2531c24d14c5 0x28e4330436d8546 0x147a5abc7170e36) (w 0x5241b64b5990ce 0x1c3a1b6c2a30966 0x38c21b4a3d947a 0x17925adc805104e)) (q (w 0xde421f8a039406 0x2d7e0d381f896bb 0x19325b0c2ad059d 0x100c5ad4b638806) (w 0x1a5434b868b09ca 0x1fec4fa4b5b8d32 0x11ac47447fb839e 0x2d9619b85b691d3)))) (q (q (q (w 0x4bc09681f116c1 0x19d424b8a5e96c3 0x22f25b3c6790ce6 0x22f63d687a70b1e) (w 0xc52525c4971495 0x1e943d1879f09ca 0x73c1f843158f42 0x2dae221860096d3)) (q (w 0x23fe18e817111fd 0x1f842f28b4913f5 0x178c208895c93f7 0x20c42da85b10b96) (w 0x2ab646b8aac92bb 0x2c025a4c7e10bca 0xe2c59c4b018d56 0x18b436887e916a6))) (q (q (w 0x2acc3b54b398fc2 0xf4c33387670d4a 0x5f44494ab39672 0xf4c4c84893932a) (w 0x1ab4338876309ca 0xfea5b6c7a50f46 0x1792466c3f9119a 0x19e446b875915ee)) (q (w 0x124c13288cc91af 0x235c3d248cd866e 0xcd449b897495ef 0x4b4467433585da) (w 0x6424a863e919f 0x283437484a30462 0xb5c13982a103e6 0x6ac085808305a6))))) (q (q (q (q (w 0x1445b2463f91be 0x6ac59e8b49126f 0x8c25b2c9a311be 0x14440f68b6f892a) (w 0x179c139885b05a2 0x10442728835095e 0x1a0438f869f0e3a 0x18fc4d18b650032)) (q (w 0x144646f81ab14e2 0x18fe52e8411151d 0x2ab25b8c6d10fd2 0x2ab63f085e51346) (w 0x642958583101d 0x7040f98a0d123a 0xb4c16b82a116e7 0x1ec25bac10b0106))) (q (q (w 0x2d343d587a515a2 0x2aec4ba8411063a 0x11a423d850505d2 0xff41b9833110fe) (w 0x2cf436887e90c5a 0x268c53887e1155a 0x136c2c480708663 0xa24325856d09ba)) (q (w 0x12bc2f28247047e 0x104427288351342 0x1c5c34f871d0886 0x1aec389871f0e32) (w 0x234419880190d02 0x14445388b751346 0x11ee24b89b280e3 0x144632c838b0d61)))) (w 0x15b651586490fd1 0x16263868b0f0e15 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,516155),(17,1058449279075877039),(18,7121289984850888228910),(27,8634067138824709456076),(29,1667429984654162608962380147112211671790295775754313670662),(30,703177750965524787600633831443),(45,35062427851540349812211737),(46,95),(47,138552290484302),(53,1378133375638200343),(54,56831352556529929865878990329846833225),(56,41875570405840407052861367900787425327),(57,120409074057386),(59,98416425255046),(65,106115221594269),(67,99517480624262),(69,56826155070416369027793036),(77,76171219020332836899610824),(78,138546787524713),(80,8892393618396201476263),(82,95663820357678),(86,702640713217089569),(93,846779546028187787),(94,707150362641645626),(105,3925274199448832476061571356319128535381172256),(106,2596433184796258281169247512297501),(108,212523165492200682788326650029407069528578917757329434),(113,2596457949340253315707825784758334),(114,1135039060446134318),(115,1427416491703743773802302448262377347960258592),(137,80273610948643),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,124806650757288),(146,14905419600110310195234),(147,92918531571846),(148,95117554827398),(149,99515601338502),(156,480499473612556158816159750003381940535325),(158,2089335797133173826439968242941962),(160,1324083581899038726),(164,134706013634740),(169,833263249587486784),(172,3187027),(187,2028384577127457100133599765872650),(189,41873643440738936577152090345757212698),(195,837765199746654346),(196,1053937981860438154),(197,1053944578930204810),(198,8633945522390900760714),(203,1058448728716075162),(221,103366643654803),(228,279805582297433748676091838481),(235,123616834470152191827386402),(247,1961690082415108802809608450788144774081801706362007453725),(250,9335133493863080427692),(253,1540350925771309078),(257,1378133375302656018),(259,68915893012529460567990440),(261,102266662445202),(262,1139516821147680944),(266,123314750656774361684967490),(268,102816753819802),(272,139104060121269),(274,16912392278),(275,1058466323049865370),(279,828761848379785363),(280,8707921672960638042284),(292,6863017556718577172626),(295,12886417581),(298,76171219033846932370194600),(299,96717644530288698296041497),(303,319423290368873197568212156442),(321,122105197422657603906142242),(340,1139540462862180509),(344,8892393622247847878832),(346,13355924648408021327914),(347,1751935443647545390),(353,96718677547955175890878481),(364,115154907121677145612156960),(366,262473514573395310948597170186),(369,41875103749463136415472169531870920736),(370,130305953980587),(376,1139531116543705242),(380,927820695659610193),(384,1053948428227616942),(386,6937391252185562137352696987500616),(387,15637995654),(388,6789203555527574077574),(394,114857251103395483231240252),(395,7342632900436203716742),(396,132506990485680),(397,9335137998014611202235),(399,2028466290842674116885172300431366),(401,132504104698025),(406,113647919311264158533222456),(407,316947410474810426097557692478),(408,2810221966100262121402354308702018693444911151),(409,1085496717980852429),(410,9298240006267967594701),(413,12886425686),(417,8634058125577939419334),(418,316941969976580760890507526170),(419,1630361895557636173),(423,309519165997612314212440637474),(425,1139543209493823661),(430,4612203984067756539964),(433,26599578134329822517215302),(438,1139539911294484653),(448,8633913992795529773225),(454,1085492868750647503),(456,959381633421082768),(457,131955422773392),(458,114852675792886373586313275),(459,131955691233424),(463,846779546028163211),(467,916177787583101432530488442964),(468,139104060408019),(474,1058448728715903115),(478,104575662488404121520398365),(483,8080511659036887793722),(484,8633918497494601515146),(495,217),(496,139104395731117),(504,2596428235151942711924780267995153),(505,120960977551507),(506,783679667449479193),(526,1139536064882999453),(527,8117553776418645745710),(529,138553297944732),(530,106389641527148872540094481),(533,12322888965331752706065),(540,4746623651378161906593048486936634),(544,1080959577744744497),(546,130307833077937),(547,8670996655219122978954),(549,309520072249066000835498188825),(552,206716776783960),(570,2271889873848535090615370251567138),(572,309519770608105091761118347302),(573,309519165923789314616933425169),(575,4650209049288385189583074884517069763633700946),(592,62678337306656),(593,1135006073687965813),(594,2271899778577775211286597128749090),(595,2515288693821595256373964144181282),(596,2515296122368525333366585419956258),(599,309520072249178594676352221213),(600,1139539913509396685),(605,1080994218401956012),(606,1135037413930401964),(607,9298240006267967209642),(609,76473450479738993033724076),(614,1585386926407163984),(620,8412584591307564245094),(629,869290396399026192),(630,29319919527907518889558041),(631,1026923531391565992),(633,16913440948),(634,16443408564),(641,8356632560473286184472718092927008),(643,35063091988389440807960626),(648,8855139796093801996316),(658,1080943079768596527),(660,309519769796358258534916530202),(661,237503102304318),(668,7626978365443625596448678370082841),(671,29319919406308679481688093),(672,14351864145614343323654),(673,102816283836459),(674,14315123789751604543522),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(678,13577366650333239574576),(679,9298023808193998954652),(680,3449191),(681,1906774311216278323433512003518490),(682,3547451),(683,2596457946921700691196017059119164),(684,105562914799680),(686,100954161302780019475087423),(687,3186967),(688,106390194929471084095463497),(690,3514653),(691,3547421),(692,7651336297),(693,8892393618398617657520),(694,41875550185333848518746430310932217918),(695,139101174407344),(696,3187015),(697,11806479192865823432736),(699,38689906390261073732845630),(700,1085497267870892232),(703,3481903),(705,3547439),(706,247605539200151558541587791890),(707,3219763),(708,12323352885025464655930),(710,3350835),(711,138554572185712),(712,1670905838283980856),(713,4722789854223926706202),(714,7084387452663326171179),(716,3416379),(717,1711436585595797564),(718,3318099),(719,80273610948675),(721,3449203),(722,117269494144196338226946082),(723,3547457),(724,14942313105852063088706),(725,156546505898354161178027518096747805097990),(726,80273610948709),(727,80273610948710),(728,80273610948722),(729,15052993570294320398402),(730,1080944184179867760),(731,8670987639222433071242),(732,13872528067959399579673),(733,15385651980962586591324),(734,3023183),(736,128650444619881),(737,3481935),(738,3514703),(739,113643749973271193246433305),(740,309519769685578714351101476896),(741,702641815480746012),(742,3383639),(744,21269980649851854681295169527417667606),(746,3514711),(747,1693488165703123032),(748,3416411),(751,3514715),(753,1053922586415644778),(758,309517654397539365418002784281),(759,111228259737975696124600400),(761,3894579199952133019351631327125536),(762,1666400589322010674),(763,7121285486749423100071),(764,1053947873639292992),(765,3481959),(767,103367400751576146292432918),(768,7505387898412236316570225952514146),(769,80273610948632),(771,264948790558054204299589271594),(772,2974031),(774,1085473625686147217),(775,4237315833064222388369022851401518292576829506),(776,2353044274388768789416092602089520),(777,4612122917624927993888),(780,3481969),(781,279805582297442751477300068377),(782,13208386732862775025734),(783,38688024574640084908064800),(784,106115020226720),(785,594245071879327059109264850984),(788,34155954829744963448070176),(789,128656753516691),(792,37783175050993860323246105),(793,12618090910408166268998),(796,1544791853705740358),(797,1022601344229814078840305811543),(799,76169927396920719559073873),(800,38689094494810157191872538),(802,1085473625686343849),(805,3383667),(806,2596457949037431564993809785258016),(807,230906032537662),(808,233105055793214),(809,188574834868286),(810,287236245069065002984273494086),(814,986399381686542483),(830,4722888952109372784696),(845,1026919683100868776),(860,7084333430913241235519),(862,837749804301860922),(864,864771402066083904),(865,792320313167227029267520159773),(866,927821796849270862),(868,4612203984067488104504),(870,981864992377716826),(872,38689205319407381657403424),(874,190773858123838),(875,8043428987816261165072),(877,259998541189180248672323338274),(878,170160293405068542437554179787337528221713),(880,1053958323832209555),(882,176480206962750),(884,1135006073687965820),(885,102266259095598),(893,34155954870293302811500561),(918,34760565381073157921366095),(944,38689094629935189986885658),(972,98967590600818),(974,828760199313670279),(985,783705507583754289),(986,4868233920614587825662497872019591),(987,864786795631353905),(988,100949475365906288218857546),(989,196819561537603),(990,196819561537571),(991,316950433158366405036788400176),(992,3383655),(993,7584161888),(994,835673),(995,38689094508322055652769824),(996,131948912320601),(997,16107044953),(998,3449209),(999,3088705),(1000,3088753),(1001,8412557564211637756058),(1002,37783175050993312379519038),(1003,316941969976580766937821478941),(1004,96718788228419618550841369),(1005,2596457949339663019897467078934560),(1006,316947712484917911668748910624),(1007,1693417239149863000),(1008,227057741840446),(1009,95792390568106374489121824111977715692670677053341725),(1010,35062095688549283614097440),(1011,38689205319407381120532512),(1012,38689205319405182097276960),(1013,1080943082252017745),(1014,316947410622438425180156444710),(1015,4722834908913844338744),(1016,4280153588489666625598),(1017,120409141239986),(1018,6442983481),(1019,1058466873409683663),(1020,13356005721448725102666),(1021,316946806048807612779791245329),(1022,38689795655751235984146480),(1023,2268352339660451890939053325606752926706107787283620184089),(1024,792320314938127972791786790944),(1025,8855419025868775497821),(1026,235304079048766),(1027,9335133493863080468661),(1028,105565599940671),(1029,34760417753075723381891146),(1030,132505110650929),(1031,11142315339769518096431),(1032,102266258858047),(1033,794713),(1034,316941969755170293510409076768),(1035,38689795678274732215959600),(1036,37783101309059610951745584),(1037,139104596893867),(1038,1139543212648366288),(1039,851266649557827642),(1040,8080516174183870578843),(1041,80273610948694),(1042,11806479192865622065184),(1043,3514721),(1044,132504104542368),(1045,3383643),(1046,2596388618048186549767876863672352),(1047,14056842373115293614106),(1048,1134987379708313724),(1049,80273610948704),(1050,12986944727637142274073),(1051,1139531664957218976),(1052,8080588240571584856128),(1053,1139531116141191322),(1054,80273342201934),(1055,316941969902793790644325449754),(1056,287236849347507371761057022026),(1057,6443089966),(1058,316946805679742117570154979360),(1059,284757342233196325944452268058),(1060,106390194929471083222999072),(1061,16980418780),(1062,3449175),(1063,7084252339176946802713),(1064,8744810635517526139046),(1065,2810191),(1066,1139516820342284448),(1067,1139536064883155144),(1068,2892119),(1069,3416445),(1070,9298028306845622304814),(1071,98967590600790),(1072,14315123807345938333762),(1073,16980418748),(1074,12618090910408098652182),(1075,66797874337091978355261472),(1076,102814740168794),(1077,1058448728581857446),(1078,35063091988392191936053318),(1079,1085473625686343855),(1080,14698152083),(1081,3383631),(1082,2892111),(1083,29319698108434588065071121),(1084,287236244847564444915432890385),(1085,34760011924706101771681818),(1086,1572993),(1088,94018378743942),(1089,1085473625686253728),(1090,1139543209829310624),(1091,119853613244499),(1092,1134992872366907451),(1093,837755299443515453),(1094,9335133493863080427697),(1095,1053905541636317280),(1096,95668787273862),(1097,623994324019996170574338916525),(1098,1966209),(1099,106115422920874),(1100,122105197422654854925770786),(1101,138553096110173),(1102,3383659),(1103,38689205319407381590294560),(1104,7084252339178893434944),(1105,792320313167227027617648738321),(1106,97318457368710),(1107,105558887899153),(1108,76171219020309195453202601),(1109,8634062630277010899082),(1110,103366643630227),(1111,106115490029744),(1112,1139513522210095258),(1113,102816753729690),(1114,10738679955),(1115,9298010295746184970396),(1116,38689795655751236521017400),(1117,228707009282110),(1118,111834936554358909220741170),(1119,13872528067409711112248),(1120,102259816349712),(1121,3416435),(1122,316950432568012044583183843357),(1123,864790096045736000),(1124,57128644842754463595454510),(1125,101165136502823),(1126,5111749120251074490052028803801244),(1127,623994624701744423106663227548),(1128,76171218835662161023672476),(1129,120960977617083),(1130,139101174431901),(1131,343038856641609896345985137100474525868064),(1132,103366643826845),(1133,7969930299079226622057),(1134,1139531664957284531),(1135,227),(1136,129207784136843),(1137,38690238436163497690366014),(1138,8892393606303452627088),(1139,15772434571),(1140,111225898279992142969823249),(1141,10738704531),(1142,1080960127635341424),(1143,1139543212648317098),(1144,53174251825758665168948768517887819808),(1145,1139544862318485724),(1146,9335079442422691348680),(1147,720660612036739096),(1148,3481963),(1149,3416427),(1150,10134568984),(1151,109415276571190654321254447),(1152,11677671470),(1153,10335993889),(1154,38689574254271261716135983),(1155,114363102478536),(1156,16175112368),(1157,1612350795918622790),(1158,76472970675214403706912936),(1159,35062686128492424460894240),(1160,264948488252807814149484838929),(1161,8080583734224185606283),(1162,8707921672962785788108),(1163,98967590600728),(1164,132506990280872),(1165,106115422896285),(1166,1053941280395296874),(1167,851278747542053002),(1168,123617277192009961460531234),(1169,35062095688549283613900825),(1170,15234949258),(1171,128654538801323),(1172,103366643761299),(1173,810743601982406702),(1174,846779546028318867),(1175,470969905499491962500187657180306317983750),(1176,72542670448848202592682128),(1177,95667646185518),(1178,594273484292513736098753003553),(1179,8670987648569691291822),(1180,76171182131347190535807180),(1181,1026919682631098536),(1182,927840490828922958),(1183,37783175023970063871311901),(1184,1544798451580813394),(1185,8634058113475324534842),(1186,76473450479738995181469900),(1187,1360145915297792047),(1188,981897975645864011),(1189,1085473625619144864),(1190,4612109392530448449568),(1191,1139543212648267957),(1192,139104395952333),(1193,132506990542953),(1194,1062978719844114637),(1195,105564861636764),(1196,279807093454717274161278091281),(1197,1139516821147631786),(1198,7707939643711617548504566680567905),(1199,1135020364117237831),(1200,76473450488742895968469198),(1201,120410080763987),(1202,12322888963682485272655),(1203,1085496717980950733),(1204,1085473625417687185),(1205,1058466873409495179),(1206,76473192009122789901680778),(1207,1139516821147566234),(1208,1058449279075721355),(1209,124524082079557739037982752),(1211,1085481871217631337),(1212,103367400792108542938767439),(1213,95792390400829006431373060944442129406027969960624160),(1214,1058452027854921882),(1215,70730278001249820706291850),(1216,8634067138824843673804),(1217,76471531802160004332847150),(1218,34760011924705551143452694),(1219,8892141388229699272872),(1220,124825391327876395779637327),(1221,792320315380849830561017430048),(1222,139103993028781),(1223,8043483057952845250653),(1224,309520072249205630018011766801),(1225,98967590600800),(1226,869297544769175725),(1227,869296444586426414),(1228,9298240006267967594703),(1229,2028448957264014187374941410058258),(1230,106115490029728),(1231,564555065922452715531917860897),(1232,35062427851554094177517600),(1233,85771571437601),(1234,1139531114798727325),(1235,990912328840200339),(1236,13355924648406880313355),(1237,1139531114865975453),(1238,3579091737048506679328),(1239,1080959577744670766),(1240,2332717292293872877564855278870554),(1241,34156139337734039571472401),(1242,98967590600806),(1243,1139513521471725722),(1244,930993173945245610130820227150),(1245,309519770017750726360718090257),(1246,1139516820946329760),(1247,1504313882280845382),(1248,316941969755165787161733890065),(1249,2596388618048149642765631490359325),(1250,8670987648019868237962),(1251,58490210377195468961222999921570537504),(1252,16443400372),(1253,9335079442422691332250),(1254,139104059564093),(1255,98416425320586),(1256,103366643679386),(1257,132506990272685),(1258,941365585442832528),(1259,1914088672081821738),(1260,9335151499467107565724),(1261,8855274904080005603375),(1262,1085473625619234989),(1263,896335087443210298913547182178),(1264,76171182131347188388020378),(1265,2373326680062230796825448426045474),(1266,13872528072909081346104),(1267,139102919409821),(1268,10134569046),(1269,14832787602),(1270,109412029912708484048576559),(1271,7342811698350990658017191619158063),(1272,129207784546474),(1273,139101174341777),(1274,111225898279992691517685777),(1275,316941969976567251742034051104),(1276,100953939437436430749139023),(1277,41875550155608175412716697251844964384),(1278,702630267789516861),(1279,871548477895258300936769241117),(1280,12987016787981905813536),(1281,1589827299149742159),(1282,120409141239978),(1283,9298212975316300472413),(1284,8855301942176215605295),(1285,869297544030847121),(1286,837768498281513018),(1287,8412526042313250930856),(1288,284755528881373902945917337626),(1289,2596433184796295188168745448374298),(1290,846779546095444138),(1291,139104395583661),(1292,139104060145844),(1293,105564861513792),(1294,114852675792886370364956717),(1295,105559626555456),(1296,864793943195304000),(1297,122408351372412926619615298),(1298,129205167136941),(1299,105558418448448),(1300,101716571013289),(1301,1080977169931051089),(1302,9335151511563211866284),(1303,85221144526906),(1304,279807093454690238819551412241),(1305,837755299107913761),(1306,85768417255452),(1307,119853277724761),(1308,34155954870293303012827153),(1309,76166643691806572650446892),(1310,981886983817895994),(1311,1139543212648366256),(1312,11745247248),(1313,842270998598574234),(1314,316950432567998533785643909146),(1315,7084360467906450227263),(1316,18112759891526742782501747786997104674),(1317,1053911040134094957),(1318,138548129734672),(1319,12617998475),(1320,869297544769216672),(1321,11806353092076257116185),(1322,6899847980176219652230),(1323,103366643679389),(1324,71032730812578761746538634),(1325,623994626140594960057253593254),(1326,9298086833846011830353),(1327,13577380161132188983344),(1328,13577312604388663500847),(1329,1139543209829425321),(1330,1139544862318485692),(1331,104576031423286146071388186),(1332,990912328639144093),(1333,13355929156955920621615),(1334,2064513),(1335,102260554784826),(1336,89),(1337,729175),(1338,657601420891725911),(1339,522479686094929982),(1340,1085471425857691816),(1341,106114684625056),(1342,120407731691654),(1343,871572052649856674244758044704),(1344,1139516820946280621),(1345,96768768655499),(1346,842269348794155155),(1347,102815545647238),(1348,1135022565288525917),(1349,9335156008563756302517),(1350,12618090910408166268950),(1351,7600761199081552486428),(1352,68915893008019813559533736),(1353,123315045737123898500644930),(1354,1058470171944239243),(1355,70376529313848),(1356,105565599653951),(1357,1914089222441812010),(1358,864735663978184721),(1359,864787346192810131),(1360,4722803383716721180704),(1361,309520072249178594676352196633),(1362,96217066455126),(1363,227057741840443),(1364,1139512971044724822),(1365,47283362340893),(1366,623984045235574551670631940158),(1367,869298643206905942),(1368,96768768688167),(1369,5111761478492498133144509994221600),(1370,76473450484243694521901232),(1371,38689094508320405579890717),(1372,38689205319407381657378848),(1374,37783101250491923128770592),(1375,13208332681419566997542),(1376,114852675792886372848328764),(1377,1139543212648169648),(1378,869292046472314966),(1379,170157800778040553344717729201773397532706),(1380,13651108587333000773682),(1381,8892393618396201476266),(1382,2596428233036211784071698727698464),(1383,1950117466483327023),(1384,316947410622438425180424880170),(1385,105564793995327),(1386,76169411027718040785748122),(1387,1540282755446235158),(1388,623976187808150934638456979512),(1389,7600761188634916823101),(1390,103371201285304118458114094),(1391,648574427944591439),(1392,8043708210992957235217),(1393,7140032168159245697032361563897888),(1394,8043428987816060264527),(1395,105564793724952),(1396,34155622684767196247613472),(1397,9298239996914467348573),(1398,9298140877039728304144),(1399,16617053857906804223007047977233932322),(1400,123314123386407213708361757),(1401,1360178900847943722),(1402,37783175037483061776728093),(1403,41874860429884020550047010507474001952),(1404,76472232728879262314872860),(1405,131646792950944328284430508640334701475281194936101750302228873233),(1406,15369371760),(1407,11142112676136280776749),(1408,810742502202245148),(1409,1080962878159519856),(1410,1026919682966642856),(1411,1049464069583937707),(1412,626468389160135359455942811820),(1413,9335137998012799205550),(1414,38689906309194080946995256),(1416,8855491099955487432747),(1417,1080963428250927248),(1418,8671001163215454716076),(1419,111225898279988293471174673),(1420,8670956114573656211590),(1421,896315740792817874105564258332),(1422,1139543209829400749),(1423,1080969471202172961),(1424,981883686357368922),(1425,316946805790553200695659724817),(1426,316946805790553200696800821280),(1427,76472970675220451356410024),(1428,76471679380617293550944424),(1429,4868288379698638787930965489991712),(1430,6641602578040792817697),(1431,138546787393625),(1432,5111707009130179140988817608523808),(1433,102261091672122),(1434,9298086840441269624910),(1435,58491143491831240866600528985042124832),(1436,41875550031810544706719825874408423456),(1437,927820695726727249),(1438,623987672012961320921486311456),(1439,7018540732703778251653987793715226),(1440,1135039053801635902),(1441,58657297075506644182813412027487944767),(1442,14020660473500275490876),(1443,76171181577331859809353784),(1444,5111677298569826727285816853774368),(1445,479159448174713162264291176984618197254176),(1446,9298212957725321977899),(1447,14020102025498757791804),(1448,326705303516252017318988970489512022491168),(1449,931007080724327415421294223376),(1450,5111761487862964705440462034108478),(1451,594267439220693806281348546585),(1452,5132053801287280208104093011918880),(1453,5111761497230257901747665377935384),(1454,2596428234849711257021125591949344),(1455,8855504605810728960144),(1456,623980117333645615077698797713),(1457,2596457949037431564993260029444128),(1458,41875448694042556173384790116447797295),(1459,7464550728467797449364106182524944),(1460,2596428235151942711924780200886289),(1461,7505387898412236316570225952514151),(1462,76168082668447063331291196),(1463,8670987630425534726253),(1464,41874860429884020549925411667864698912),(1465,40047739934768922018500355951505948719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19263f488c50a21 0x21fe33c8b230f5d 0x11ea4bac9a31565 0x198438c871b039e) (w 0xc40c3447b8d02 0x16d40288754830f 0xc545b388e90856 0x22ec30c85c310b6)) (q (w 0x1c7a18acb410ca2 0x12fc18a801908f6 0x56c11b8099030e 0x9cc15081c111be) (w 0xb4c16b89310416 0x6ac08588eb0106 0xf54345408380e2 0xf744748656862b))) (q (q (w 0x19443e287cb0c32 0x268c038847b9672 0x2ccc36e4abb8106 0x6438487130d76) (w 0x198434f871d0e36 0x1eba587c0190e3e 0x2aea591c67916d2 0x1c60388083161e)) (q (w 0x20e3d7809d1645 0x16bc55dc4e50fe1 0x16d4418801914e2 0x23ac02085b10d7a) (w 0x1c4086804512d2 0x64208835c92d3 0x16c435e88310b96 0x1af441885cb04fe)))) (q (q (q (w 0x24d649a86d0961f 0x25c587c041161d 0x7ac156821b046e 0x2d8416982d71122) (w 0x1c4086804512d2 0x2d5c34040718356 0x1ac430d86ac83d7 0x643f749698cf6)) (q (w 0x1af42da8b2388d6 0x643644b418b5e 0x2d5e2d886bd1062 0x1fa431683730659) (w 0x1394225432d8fc2 0x1a0438f871d0d3e 0x2d941984b618032 0x42c198cb61049a))) (q (q (w 0x11ec038823901e6 0x8e4079810b16c2 0xa84441447b80e2 0x283400c8ad89107) (w 0x2c4015808b0542 0x19f25b2c8eb16ae 0x2834251801907ba 0x92c11c8883122e)) (q (w 0x220e038847b049a 0x8e444189a30661 0x2d42b6433180e2 0x2d9404c805501e2) (w 0xcc40f5801912ea 0x92c11c847b14e2 0x2d82198c071049a 0x2d5a23dc0191466))))) (q (q (q (q (w 0x15b602288eb0082 0x29c42b68a79116d 0x93411c860d03ee 0x15b6198810d00e2) (w 0x4340228a7116c9 0x226c02589349107 0x11ec08688b50186 0x934198856d1106)) (q (w 0x1c453882390496 0xcc44418045161e 0x1c411c824b049a 0x27a42e886cc80e3) (w 0xcc604b808f0b62 0x16e48b84a300b5 0x96a2b6c1ab1411 0x6412e425b8032))) (q (q (w 0x96600c825884bb 0x136215bc019056d 0x10cc4b244d98f1a 0x201e10f88068867) (w 0xdb21dec4290779 0x14f4400436d8266 0x200621688488a7b 0x228a424c53514bd)) (q (w 0x14dc2b048838566 0x228e29a88e88ac3 0x5da1a9c13306a5 0x3045424177822e) (w 0x112e07c844a916f 0x21e22a9c0190aa5 0x113c25248798206 0x12a622784a8894b)))) (q (q (q (w 0xfc23eec5370fb9 0x10bc4fc43f18a76 0x190600c8640885f 0x26aa214c4290ba1) (w 0x1dbc5a145d18536 0x1ffe00c87fe91d3 0x200229ec2b30a79 0x10b42b048018a6e)) (q (w 0x15862988ac0885b 0x17da49ac43114cd 0x14bc3df45f78496 0xcd64b383348f7f) (w 0x20c2218c431125d 0x16c42e580131376 0x18fc4fb8b34925f 0xff41fc831d066e))) (q (q (w 0x141422e878c92cb 0x128c49d84dd035e 0x7f410281690f32 0x9b413781c103e6) (w 0x17c42c189dd05a2 0x17a43e685e50c96 0x2d1428b8af692cf 0x26e64dc87589357)) (q (w 0x8924ddc37b06c9 0x141452689bb1372 0x9842348493063a 0x7c005823702ce) (w 0x233448480590036 0x239c4b382cb0516 0x21cc46f833513ba 0x10ec2f487cd0bca)))))) (q (q (q (q (q (w 0x43406480ef12ca 0x1c453880f30216 0x18fc21d41678356 0x10ac4dc4965887e) (w 0x26e62828225149a 0x23924fbc0331225 0x22ac1d682ed097a 0x8244fb812100aa)) (q (w 0x249c13782710596 0x4340d580c902ce 0x8da0b3c07113ba 0x271402c891f003e) (w 0xfc04280da897b 0xbec2a082dd0a8a 0x18cc053809307ce 0x28440e288650742))) (q (q (w 0x1dec35a86e70f36 0x1ec433c86990e8e 0xe3424a83b10a2e 0x5a40d784d509a2) (w 0x8dc138813b02be 0x4410486d10296 0x154171892f00ce 0x239c48484bd06c2)) (q (w 0x160c46f81ab08fa 0x20ac2e685f10ace 0x10ec2f3885b0bca 0x1d5a01fc2731136) (w 0x13941b9877913f2 0x235c23484d70a2a 0x26ac5b689b9092a 0x17a43e685e510e6)))) (q (q (q (w 0x10ec2f3885b168a 0x14449740859136 0x9c4104808500aa 0xa2c5a2803f124e) (w 0x4344b382730596 0x179c42d89dd01de 0x42c0b3889b0876 0x6ac0388a7101e6)) (q (w 0x9ac22b869a807f 0xfa042c897091e 0xba41c8403f81da 0x36e116826c814f) (w 0x3b401f82c900e2 0x19bc4cf84ae807f 0xf4c31e89910fc2 0x2c0442f84110b36))) (q (q (w 0x7dc37487990946 0x9cc147828b03e6 0x59e4a582d305ae 0x7165808b2d13fd) (w 0x8ac015811f04d1 0x23ac078808b003a 0x209c0e280b3051e 0x128c53885090c6e)) (q (w 0x8e4126824b0dd2 0x1c401f894b02ce 0xfe04c88808057 0x1d543a8805f0fbd) (w 0x13242ae87a082cf 0xc742468495038b 0x7040d8816706ca 0x21cc30c87cd05a2))))) (q (q (q (q (w 0x17ac2f4891f0b06 0x259411b85f10bca 0x3cc02a801f1456 0x5a4538810d0216) (w 0x237c4f08185007e 0x59e038802b0356 0x18ec33b81cf0f59 0x145c24a848d06d6)) (q (w 0x160c42d81af168a 0x23a42f885e50bce 0x4ec1398b390876 0x266411b826d1136) (w 0x59c08f80590412 0x27840b48185007e 0x6ac03888df0216 0x3cc538802b0106))) (q (q (w 0x292c2c74167821a 0x1e820d7c5150a2e 0xe2c5a941f7917a 0x15342e084ca85bb) (w 0x7f40fb82e385ba 0xb4413681f78382 0x216c3e681af04e6 0x179c2f4864b0c32)) (q (w 0x226c06985e50bd6 0xbb44bf43918106 0xbb645583ad0772 0x634138812100aa) (w 0x18ac02c43b193ee 0xe441d88009001a 0x43408580f302ce 0x29c40d580710056)))) (q (q (q (w 0xb440fb826a82cf 0x216c3e681af04e6 0x179c2f4864b0c32 0x10ec04185e50bd6) (w 0x434079818d14e2 0x59c064889b018a 0x6ac015810b00e2 0x47c3da82d083ef)) (q (w 0x224c25f826504ce 0x3040fb839191be 0x4340b380eb018a 0x59e0d580710056) (w 0x1d9c3d087ff0f4d 0x1a543a181f78dbe 0xb440e082e30f5a 0x216c3e681af04e6))) (q (q (w 0x1734415864b0c32 0x17ac2f385e911d2 0x10ec0418b390bca 0x4e225ec89b14e2) (w 0x25a433b866d0cb6 0x186416e82e3039e 0x20c2f487cd0bd6 0x1eb40fb86948273)) (q (w 0x17345388b390272 0xb7c2f2864b1056 0x226c06988e9107e 0x29c459c809f0192) (w 0x42c07980db0273 0x8e4038802b021a 0x19ba06dc1670592 0x1124369873f0dba))))))) (q (q (q (q (q (q (w 0x2c0c3cc8b0116aa 0x7de136897d09de 0x226c59c8a2500b5 0x36c04181f70192) (w 0x8e4086810b01e6 0x29c4164824b049a 0x20e038802b02ce 0xb6c3a286330e71)) (q (w 0x1d9c2c785b881b7 0x17fc3d841678d2a 0x216c13981af168a 0x179c4748a4f0b9a) (w 0x2ce406983310bca 0x3c400e808f14e2 0xac25e40d39136 0x9bc0ce8926835f))) (q (q (w 0x7de059828f059e 0xb3e06488b50761 0x7dc16789a3035d 0x6be04180710356) (w 0x3c40208a710661 0x284447142e3808a 0x20c42d8849709ca 0x21a42f185b51046)) (q (w 0xb8c04f80c50182 0x3e42e543b1808a 0x3c445a804111fa 0xe844174449808a) (w 0x21a441185b112ba 0x112404f80c50182 0xb3c1d8c89b0762 0x6ac0d7804503ee)))) (q (q (q (w 0x6be041802b00e2 0x125421485170f61 0x12441398b4511d2 0xcc527885b1692) (w 0xcc42f38051030a 0x740478a710876 0x19220fbc89b01e2 0x208c41885b11422)) (q (w 0x304062809f10d2 0xb3c04c8390859f 0x31444d81ab14e2 0x20c0d781f70182) (w 0xb3a0d7c0710056 0x304062882307a6 0x2cc14789d0859f 0x27dc01f8a548723))) (q (q (w 0x32407888b5003a 0xe444d181ae897b 0x6be0388083097a 0x16c41e98a110da1) (w 0x31406088691046 0xb8e02282e3013e 0x176c3e687df0b5d 0xf4c27283a107d2)) (q (w 0x16d441188310b62 0x27c06280c110d2 0x11444d82e30892 0x1c41c884bd035e) (w 0x34a0d7c0830056 0x34e11c89a30272 0x22c16a81a503f1 0x934059828f11d6))))) (q (q (q (q (w 0x6ac06981398496 0x20c25e81af0056 0x12f41d840d380e2 0x18416a41a5808a) (w 0x2cc14788eb0116 0xac03880d3034a 0x1860d7824b0106 0x12d426288db05e5)) (q (w 0x4d40be8491092a 0x8459f805b063a 0xe4c55681670036 0x18643e683c51456) (w 0x22402a88731056 0x17942f585e9075e 0x10ec04f80c1059e 0x268c44d842303ee))) (q (q (w 0x8e401581ab0272 0x13cc53883df049a 0x20c25e81af0496 0x4a200dc07100c2) (w 0x112459680c50182 0x92c126889b05c6 0x11403884bd035e 0x3c200dc0830036)) (q (w 0x6c059891b0456 0x6e0d7808300e2 0x180c00989b30b69 0x18640e281b08043) (w 0x17942f5858310e6 0x154515843f0be2 0x6140f984950042 0x82458484ef1432)))) (q (q (q (w 0x9b40b4819d040a 0x6c148886312de 0x29c40e0810d01e6 0x624584826a8043) (w 0xa441808a19034e 0x83407680208057 0x68449d40218036 0x208c50985b080c3)) (q (w 0x31404f8869131e 0x199c508866880e3 0x26c435840838cee 0x2263d687770ece) (w 0x19a432c84050105 0x1b5a041c0891462 0x1fa440185110716 0x12e404180898da2))) (q (q (w 0x281413784ef013e 0x29c424a806104d6 0x84126824b1432 0x218c079810b021a) (w 0x2c9a010c01b0522 0xac126824b131a 0x8452782d305aa 0x6c0d5829110c6)) (q (w 0xae589888c8043 0x1e6458080d51419 0x15e2041cb2110be 0xefc21082e706b6) (w 0x22e09b85210a3a 0x1c74387863b0871 0x1b442f280190e1a 0x2c6c35740d38876)))))) (q (q (q (q (q (w 0x27bc3bc40d58d66 0x4e606a84050ee6 0x28f400c88bb11f6 0x22c24a844501a6) (w 0x34e0d5802b0106 0x283427a801916b1 0x14141c68952834b 0x6443987cd0b12)) (q (w 0x10ec36885e50bd2 0x148428e83fd09c6 0x25c11741af826e 0x14402a86bd1122) (w 0x179400c88730b12 0x7160d5843b0da2 0xeb402a80970611 0xff41fb88dd1302))) (q (q (w 0x6940d784b7038a 0x2c740f980d305e2 0x42c07981ab0056 0x6c1688a71021a) (w 0x256433040d38042 0x13d428f41af8e36 0x22436882f107fa 0x12540d78019038b)) (q (w 0x2c2c58988df0462 0xb440e080d306da 0x3cc010801b0356 0x34e538810d0216) (w 0x73c0fbc46b07e1 0x8ae38d87170cc2 0x1982167c0890032 0x186438d87171146)))) (q (q (q (w 0x10ec36885eb0032 0x20ec25d83a885c7 0x8ac00c87e91456 0xb8e17183fd07ee) (w 0xc265a880191419 0x1ffa171c2e3059d 0x17942e6882b0c96 0x1a043878a3d106a)) (q (w 0x1c2438b871d0d76 0x29c400c87190e1a 0x134c24a8138871b 0x1fa451e88fb06e6) (w 0x29c41c686d11176 0x105c28c856a8273 0x227432585890c02 0xe4638b844310e6))) (q (q (w 0x168c1e6806b09c1 0x11a4302850b109a 0x125426a858d0906 0x134c578831d0732) (w 0xdcc1c383f907ee 0x18b421d843f07fa 0x198422183910bca 0x1c5c38e87130d3e)) (q (w 0x4c438c870d0e12 0x1d945b58762870f 0x8dc04783cd0ed2 0x11dc17983ab0416) (w 0xfdc1cc84d502be 0x168c47d837312a2 0x22ec3f483fd109a 0xe1c00c86d10c9e))))) (q (q (q (q (w 0xb8c16581310272 0x29c4069829f0546 0x84079810b021a 0x110c2d741398036) (w 0x1804008800f0016 0xff42d188fb1096 0x64368864f1176 0x20c5068799123a)) (q (w 0x42c07980210272 0x34c151829f14e2 0xcdc59540d38036 0x22455c83fd07f2) (w 0x6ac585822b0032 0x11cc4f141398036 0x21e40c7849908e2 0x28340e78a3107e2))) (q (q (w 0x1aec38986610d02 0x1c6438d87090e3a 0x7160e283878032 0xd4c04182f10349) (w 0x93412582c9038a 0x6c09c80d30472 0x43408580f30042 0x1e7409340d394e2)) (q (w 0xb3c06380c30416 0x2c6424941a5825e 0x237c1058237028a 0x3b406941c5825e) (w 0x147c4a88a8a81a7 0xb3c0f880828417 0xa7c16b88d50042 0x6c06982d30546)))) (q (q (q (w 0x264093408394e2 0xb8c06380c3034a 0xb5c46a802103e2 0x20c06982d30546) (w 0x12c18440838036 0x20c0d2c931024f 0xa8c14f81ab0042 0x20e00d80d305a6)) (q (w 0xb5c46a81f11345 0x29c404182cf965a 0x2354169829f0546 0x4a041c0d30036) (w 0x44007800b0716 0xff441b884b1606 0xb8e1c386d10fd2 0x29c417189f3024d))) (q (q (w 0xa9401582d4824f 0x138c51642e39346 0x2cb400c8b0d054a 0xb8c55489f3141a) (w 0x8e4126824b024e 0x8400d81ab0106 0x2640e2408381a6 0x2242db80c31632)) (q (w 0x4e411588e10032 0x23540d588df03e2 0xdb40c381a50036 0x29c416b80210106) (w 0x34c169829f0356 0xb4c14f82cf0036 0x20c1b680d311aa 0x12c3f540898036)))))))) (q (q (q (q (q (q (q (w 0x283400c83090fd2 0x1140208b40824f 0xa9447582d503f2 0x1fbc2358127165a) (w 0x2c0c5068a710032 0x22411c824d0496 0x6c0d5808306da 0x2dca041c0d30042)) (q (w 0xb4c58e82d7053e 0x12544f685ae8113 0x146c008800f0016 0x138c47d83fd1096) (w 0x6458688bb0da2 0x283442f8799123a 0x29c4125824d0472 0x20c0d58b0b0112))) (q (q (w 0x2e00d802101a6 0x1834338849513d9 0x2cb408182a50a3a 0x22ec00584e311f6) (w 0x247448b8019161a 0x2214506885f0f32 0x22411c824d0496 0x6ac06980831616)) (q (w 0x22ba005c0210036 0x2da2007c29f1626 0x7c453d401b88d6 0x20e12589bc8043) (w 0x1e0a044c6d50779 0xd3c28940d3892e 0x1f3442d84130a0a 0x193c45d835d047e)))) (q (q (q (w 0x139400c827f0d92 0x1db444d863a824f 0x1d341b987831332 0x21244fa84cb092e) (w 0x141431686350c32 0x139446f87c30f02 0x29cc335810b0f0e 0x1e143d987890eba)) (q (w 0x4e600581ab021a 0x1d343b689491015 0x6964a083ca830f 0x22ac0e2c00d13ed) (w 0x11fa0f8c1a50732 0xea0fcc5d91186 0xdcc11f82470122 0xc0c1b8850903f6))) (q (q (w 0x18bc2ad85cf05ea 0x7e40d2831d1292 0x1db444d83a11082 0x1df4367873d0d52) (w 0x110c3c484e50eba 0x154419403b8f0e 0x7c2115c0510c56 0x324115874d05fa)) (q (w 0x3cc3c184430076 0x1e1c272875d0d1a 0x20ca01dc7810f12 0x26404b8235076a) (w 0x116c26d41f181d6 0x1f342d1822b8a0a 0xe841f4887b0bb6 0x1f341158632859f))))) (q (q (q (q (w 0x18f432185cd0c96 0x1914277422b8742 0x166c139826d045a 0xb3c04f897d0456) (w 0x13943bf876d1136 0x20f2115c7810f12 0xcdc02a88cd0cba 0x16ec2df42cf86c2)) (q (w 0xba405383690af2 0xfdc1fd8427063a 0x170c4df42e39512 0xf2c1dc85d307f2) (w 0x241718399075a 0xb3c3a6805905fa 0x8ac064833511ce 0x434335810b0076))) (q (q (w 0x13943ae8a730efe 0x1e0446f87890f0e 0x127c11887828077 0x144c36d8495031e) (w 0x8fc20a84130a0a 0x1b241ae862d0c7a 0x1c4400c827f154e 0x139446f87810076)) (q (w 0x42c35481ab0f0e 0x29cc367868d0e7a 0x4e400587890eba 0x4e6126820c8077) (w 0xd4c1808a631325 0x11a426b422b8522 0x10cc23081c106e6 0x1d3211fc2fd128e)))) (q (q (q (w 0x27644bc83970c76 0x147c1fe85cd0eda 0xeb424583fa84ff 0x9fc06482f1140a) (w 0x138c0f882370412 0x1f7c0158b5f02b6 0x185c11c87cd041a 0x125442488170c2a)) (q (w 0x29cc08582911432 0x3c3c087870eba 0x1e143e1810d0f66 0x8c424d8782801f) (w 0x14742d482a3024a 0x132c24a83830712 0x13a427382471092 0x1fc43f7861509c6))) (q (q (w 0x3c3888019154e 0x19ac3c287b30f86 0x1b3c346873d021a 0x1e1c3ae8a730efa) (w 0x22a007c78111be 0x12ac50c82050fe6 0x852015c2910456 0x24c2bb82fb0a92)) (q (w 0xe84319832b0122 0x1b3c39e876d03f6 0x1e1c221875d0efa 0x2ad2045c64f109a) (w 0x147428d815b8596 0x133c1c788f483e3 0x14142bb84690732 0x1d3404581f109c6)))))) (q (q (q (q (q (w 0x125418e8349047e 0x23ec2e2848515a2 0x110c0b885830aa2 0x193c45d88050c5a) (w 0x6455387830a56 0x3c01587111616 0x42c0d587870f02 0x1d74539877f0d1a)) (q (w 0x1b6a007c03b0016 0x127424f839b03fe 0x110c535857709ba 0x168c32888f909ca) (w 0x2c2409c402b8c9e 0x25bc13680610342 0xee1488a1910c6 0x5c458881cf0ce5))) (q (q (w 0x3c402a8a2e8117 0x17343a681fb011e 0x1f7c32a862d05fa 0x1e1c3ae876d0742) (w 0x1e1412884bd14e2 0x1c4400c8a768273 0x1e1c3c484e50272 0x2c00787810f0a)) (q (w 0x73e1258a508273 0x7c6414894b1326 0x9cc0d18b6f0a25 0xac16982d70f06) (w 0x29c454b85050472 0x1d74367873d0356 0x18b400c878909ca 0x1c443c08aa70c7a)))) (q (q (q (w 0x1e1c46f800b03e2 0xae00781390016 0x251a09cc22d04d5 0x250c38541f18afe) (w 0x856537870c83f7 0x8c2115c65310c9 0x101c34f422d91be 0xf5c33e42318e1e)) (q (w 0x245c251885f0032 0x29d45a0423f941a 0x86c043823684ff 0x1fbc364809c810f) (w 0x1e2444d835c8437 0x93411f42cf8f0e 0xf5c42f42e38472 0xbee56c82f1922e))) (q (q (w 0x8b2184c39914d1 0x92c17d422d825a 0x251c3c142fb8472 0x15fc4248495045a) (w 0x1f8432887810c2a 0x1e1438889930032 0xb5c0e0800b0356 0x20c16982910546)) (q (w 0x256a116c00f0056 0x2234259806109de 0x203a19ac8631432 0xdb432887830afe) (w 0xcd438889930032 0x8b412682d50382 0x3c01580830016 0xd2415189928693))))) (q (q (q (q (w 0x20c005822d049a 0x264a116c00f0056 0x2c11688851052 0x3e007802b0106) (w 0x1fba015cad70e71 0x1a4a116ca710f86 0x392151c76507ae 0x1f443ef434983c2)) (q (w 0x125c480834f9092 0x1c0437f86fd09ca 0x7040f0885d0e06 0x3bc11b4387825e) (w 0x6fc0c5826184c2 0x4b407281431506 0x934007838705a2 0xd260078348870f))) (q (q (w 0x6fc0c0810b0559 0x4b409780e50286 0x21aa156c24d05a2 0x3c156438f8286) (w 0x20ca156c349070e 0x1b3436285e31222 0x24a40278a4100a6 0xd2607980570372)) (q (w 0xd241c3c38d0e21 0xd2608580f30032 0x1e0c3df84e501c5 0x2ce425087890f0a) (w 0x43407981c10692 0x38e538810b1136 0x9a41a4c2090241 0x9a602780ed00a6)))) (q (q (q (w 0x16c17d438d82f2 0xe1a02dc2391326 0x8b45a342fb8032 0x16c1c682fb1672) (w 0x38c45782d10472 0x3c07282ad01e6 0x29c4085889b021a 0x125c272834e80b7)) (q (w 0x1e1c3c287830f02 0x125c38d40e38f12 0x6be0d787190e3e 0x7243d284e50f45) (w 0x7264d08a4d0b1e 0x128c5818879122d 0x2742728568845b 0x17a43ee87cd0a16))) (q (q (w 0x2bac04ec4250716 0x28120e4c1c915da 0x2acc00c81af0372 0x42c0e080e301e6) (w 0xb4402d81e514e2 0x24ea071c00f01ca 0x28140d7c22d0cde 0x3cc559847b071a)) (q (w 0x5e40d7422d8472 0x640f580bf04de 0x2d1c31682dc835f 0x8b40d787e10fd2) (w 0x6be538823901e6 0x1ba448b844b1601 0x11c094422d8946 0x11ec116892d0086))))))) (q (q (q (q (q (q (w 0x2d2a021c24b0472 0x43c02187e10bca 0x92c11c80f3035e 0x5e4135404394e2) (w 0x64283871103fa 0x139436487c30886 0x1e1c3c287830f02 0x8e402189930f12)) (q (w 0x16c0718a710496 0x10e00780e5055a 0x1c42023c1810109 0x1c6c38b866103ee) (w 0xb743bb405b8032 0x21fc3f4862d0806 0x3cc042c7e10da2 0x2aec3c040e394e2))) (q (q (w 0x4a63c487870f0a 0x3cc538805b01c6 0x6410a805a835f 0xb440e081ae80b7) (w 0x28ac53887e8835f 0x2c5c3a641f781e6 0x18540fb87850cd6 0x16c0d789990fc2)) (q (w 0xb440e088df01e6 0xb440ee81e5008e 0x8c0f541af91be 0x289438842dd8032) (w 0x289423d42fb9326 0xbec16e810f045a 0xb3412582390032 0x38c4cc81f685bb)))) (q (q (q (w 0x1b243c340e391be 0x26644fd41f78f12 0x7dc071810f167a 0x8e446f80f305ba) (w 0x10c15681af14e2 0x15a2021c00f01ca 0x8a071c7ef0436 0x2aca011c04703ba)) (q (w 0x128c37489171546 0xa2c14689931602 0x1a7a087ca7104e6 0x1aec38886610dba) (w 0x1c7438d87130e12 0x1c420d7c0190e3e 0x1e1434686a9024e 0x1cf436787890f0e))) (q (q (w 0x29c408781af1566 0x43e079810b021a 0x49e1468181097d 0x10e02182ad021d) (w 0x190c3e687df1369 0x245c24b83d70a26 0x217c25186e91606 0x9cc145828d123a)) (q (w 0xa2c146892a821f 0x91c225421b8dd6 0x1adc37b84e50a8a 0xa1c14487030df2) (w 0x283c0d08268848f 0x79c12589191212 0x91a134c32310de 0x13944c880a5056e))))) (q (q (q (q (w 0x1bdc32f867f0d3a 0x43413487030e0a 0x10c538810b0572 0x11ec3884247801e) (w 0xcb40fb42698032 0x29c4079810b04d2 0x1bac43781e70472 0x7de0078043048e)) (q (w 0x19fc34e84e51545 0x1c0c05287050dee 0x50c13081be848f 0xb2c1648909040e) (w 0x10c0078a71048e 0x81e0fb828f04e6 0x1a02123c2551231 0x1c7c388869f0bda))) (q (q (w 0x2d3c3c342558032 0x1f845b8863d0f12 0x125400786eb00ae 0x125412a80f3021a) (w 0x29c416582731232 0x7dc164820711a2 0x264a021c10b0086 0x92c0fbcad9045a)) (q (w 0x7740f082d30472 0x81c093810e840f 0x43e53888df03c2 0xa3411c824d03ed) (w 0x43c31082d505ae 0x2472087c0e514e2 0x21740118b031032 0x7040ee815314e2)))) (q (q (q (w 0xb5411c824b02c2 0x237c087828f05a6 0x3c07280430572 0x8e4125823e8047) (w 0x4a2087c1dd03c2 0x29c40f281af12ea 0x38e0718b46824f 0xb5c11c8a7104d2)) (q (w 0x643f84127824e 0x283458184a309b2 0x29c408782d3053a 0x43e0ee81e1024e) (w 0xb5416b82a105c5 0x8c093810f0c42 0x8e021800f01ca 0x261a012c21b0049))) (q (q (w 0x20a401281e70c42 0x6a40cf8aca804b 0x7b44a582d50dd6 0x10c0118025026a) (w 0x2cbc3c44023801e 0x53401481768087 0x39651a86a88053 0x11ac1ee838b121d)) (q (w 0x1a04388866109ca 0x233a087c71d0e2e 0x1212093c12f049a 0x227423184830052) (w 0x205c274862d0f82 0x7f41eb85070a16 0x18411c895b0cfe 0x4b40c78995092a)))))) (q (q (q (q (q (w 0x7d450c888d0886 0x218c12883010dfe 0x11ac38186f90522 0xfc427540298e02) (w 0x1bf423580f30dee 0xb4448081c10e02 0x1bf4014836d132e 0xa4400786f3014a)) (q (w 0x93419a40298046 0xa416a81cf05a6 0x1082014c0230522 0x123427883ef06ae) (w 0xc6c25580dd0a3a 0x13bc04188b10602 0x218c46f83531652 0x8c01482910646))) (q (q (w 0x22bc076803a8053 0x3ac11b403b8522 0x223427788b10bee 0xec16681dd03c2) (w 0xa4011829110c6 0x11c0f0838e8077 0x2232023c29106da 0xa4401d82d5039e)) (q (w 0x8c01488df008e 0x79c50b8a908077 0x218c014803b0646 0x1baa014c0230522) (w 0x1fea007c029001e 0x1bec2a2403b88d6 0x1c4433081d303b2 0x1c4c35d87170d02)))) (q (q (q (w 0x6415b805b0e36 0x1fa402b8a2a808f 0x242c17e884280b7 0x1e1c3c087830886) (w 0x154402d875d0f0a 0x43453880470c9e 0x3c0d582b901e6 0x15c49e40eb8052)) (q (w 0x193c2a8890b05fa 0x283458184430032 0x7843cc885f123a 0x3ac04182d709b2) (w 0x3c0118a810052 0x11c538805a81d7 0x3c0d580f3021a 0x10ca02dc2b90052))) (q (q (w 0x171402b884305f2 0x1d743c28781100a 0x3cc086804700b6 0xae4014800f0356) (w 0x12540dc848e808f 0x6432886191092 0x7040f08a0d1606 0x11c04182d709b2)) (q (w 0x2a0401488df01d6 0x2c8a02dc00f0046 0x283458189b507ae 0x11c42a891710be) (w 0x16c11c824b049a 0x11e00780290046 0x275202dc1e10701 0x123418c80eb80ca))))) (q (q (q (q (w 0x16c2558ac30562 0x15bc507802511be 0x6ac0f38a171212 0x8c0148047001e) (w 0x9620887e2801f 0xa638f810f0e35 0x2792023c1431505 0x1f2c316869708d6)) (q (w 0x1f841ee87c5165e 0x914314410f81c6 0x16bc36085b50c06 0x1b0412286028253) (w 0x3c02080e3029b 0x1ccc00d866282a7 0x26ba00dc2b30e5e 0x2b9c00d86ed048a))) (q (q (w 0x198a0bbc0410037 0x5dc08181050082 0x5320bbc6b915ce 0x28ac00780e300a2) (w 0x1cd20d7ca71135a 0x4a20e9c7371576 0x5dc05281af0082 0x198a094c00f14e2)) (q (w 0x38c12281af8206 0x3cc25e8b5b02a6 0x29c400781770252 0x4b408482ae8253) (w 0x224400d826d025e 0x30445a823701e6 0x54e104800f012e 0x6244cc8a2b1359)))) (q (q (q (w 0x32c138826d033e 0x21600688df010a 0x2244136812f0a9d 0x30445a82370212) (w 0x54c0428209012e 0x3c0948a710412 0x54e06088b4810b 0x216094808501e6)) (q (w 0x4a639781d30e65 0x1a643488abb0d2d 0x38c09482450d2a 0x42400d40e39012) (w 0x22d410f80f3055e 0x93c0bb80c1115a 0x21411c810f001e 0x216538800f01c6))) (q (q (w 0x532071c23504e1 0x29c400781c9009e 0x2740094177810a 0x29c4007804f029a) (w 0xce451541c9810a 0x16d412289130fba 0x724399858f0d2a 0x29c400781770192)) (q (w 0x1a642cd869682ef 0x1c20e4c2450576 0x1240bb40718166 0x22dc11b4177810a) (w 0x163a0e9c209012e 0x28ac3ee8a4d013a 0x74c11c80570092 0x5de0428a7102ee))))))))) (q (q (q (q (q (q (q (q (w 0x76650d81071481 0x7620f0c1050c05 0x2720a9c0f302a6 0x13c52085b5029a) (w 0x3c042815314e2 0x1f7404e8a4c83b3 0x15c0248a2b168e 0x29c40ec81d30472)) (q (w 0x3c042815302ee 0x1a5c27287de810b 0x18b434a86990d22 0x4244758b56813b) (w 0x94122869f0082 0x1aec38e86810052 0x1c7c38d87130e12 0x29c400780190e0e))) (q (q (w 0x91404e4025810a 0x4a4538810f0fc2 0x3c53880250053 0x1c1c0828680804b) (w 0x27400c8028813b 0x29c40078085004a 0xa60a6827e804b 0x268a042c1091169)) (q (w 0x23b204ec8eb0092 0xacc480410f83a6 0xacc3804129943e 0x22643e341778e66) (w 0x1b445498a231242 0x100c16c856083b3 0x7b602085b483cb 0x7de33180410d71)))) (q (q (q (w 0x81e0258b5d0e45 0x3c392872f0036 0x40c45a81f68437 0x2884573821b01e6) (w 0x7de0078a1f001e 0x186c1bc804b0de1 0x2b9c08282450036 0x7dc15986fd001e)) (q (w 0x10a200dc00f0252 0x6ec36041f7880a 0x290205dc29b0176 0x180c0a685af1472) (w 0x3c414d8956829b 0x25c0ddc0c104da 0x6c027814d0412 0x7aa00dc025001e))) (q (q (w 0x6434082450092 0x6400d87071012 0x25c476401b801e 0x6ee10481ba829b) (w 0x1c040a6804f0b6a 0x6c399871b0566 0x6e012800f0032 0x1c920a6c0410d81)) (q (w 0x2945b48663040e 0x1a0c1ee872f08d6 0x288414d89d083d7 0x7ac07980f90d42) (w 0x6c012800f0d06 0x298424a852283d7 0x185427183fd04e6 0x1f843f886d10f8e))))) (q (q (q (q (w 0x9144224207839a 0x294103821b8d22 0x81e0f580250036 0x10401889b70221) (w 0x29c4103422d81e2 0x19ec14d8a56840f 0x81c07980ff020a 0x47a0f5c1eb004a)) (q (w 0x81e137826d0412 0x8fe06080b30b95 0x1f8413985a104ad 0x1ddc489803904de) (w 0x343b387ad0456 0x1a54116808f048a 0x3c39980250036 0x122c28d422b83d6))) (q (q (w 0xff440184e307f2 0x1a5412284ed0fca 0x9c43e582730536 0x16d4104820712da) (w 0x1ccc012801b0456 0x16d2115c1eb001e 0x8ac116c0c50182 0x3c0f58b1f03d6)) (q (w 0x8ae4458ae883d7 0x1cbc2ac803b0cc5 0x28ac3db80a5159a 0x34007804100a2) (w 0x8f42278a488077 0xdfc3dd87bd0486 0x140c2a8853d14c2 0x193c57485a10c2a)))) (q (q (q (w 0x93e23581cd0fc2 0x195a01dc01b0075 0x95608381050082 0x1040d7c1af0d05) (w 0x3c01d825584aa 0x198c50f8b6884c3 0xf7459242698096 0x29413487230d06)) (q (w 0x22d2134c46b001e 0x1b04134827f81e6 0x98400d800f0e5e 0x39c27387f084d3) (w 0x1eec127844f07b2 0x18542a8838514c2 0x7343f0864f0ffa 0x294286824f88d6))) (q (q (w 0x29413480250436 0x41447b421b8036 0x984134821b01e6 0x101405786a08437) (w 0xfcc47f873084d3 0x1c8c13487270fee 0x1b440738b2507fa 0x1f439587210a1a)) (q (w 0x1b0450f88bb11f6 0x1cbc38380a5005e 0x1a8407c868280fb 0x1f603e80e78162) (w 0x1cd419d83a10779 0x1c9c38380af0d42 0x1b0406188050bbe 0xa0c29e407d80fa)))))) (q (q (q (q (q (w 0x9d41ff83850b52 0x26b41a285a104ee 0x1b643f08ae90da2 0x93c38b878b0e82) (w 0xcea134c50d014a 0x2e4115427587a6 0x16bc13a82690ee6 0x1f404f850d049e)) (q (w 0x3c01281eb0436 0xee01d801b014a 0x19ea05cc0750c05 0x8ae08280ff0162) (w 0x23040d988cb04b5 0xafc1bc85830aaa 0x22e43fe852b0472 0x1ab2127c107039a))) (q (q (w 0x27c12785af015e 0x98408280b901fe 0x1f401d80a504ea 0x9400d81eb0436) (w 0x149457d403b801e 0xd2c1ff80410cea 0x1d0c36f89ad0da2 0x1ddc3f085a10f26)) (q (w 0xff401983f880fb 0x2943e486d100fa 0x6c38d800f0e66 0x226205cc03b03d6) (w 0x35c2d482c10426 0xf641ed82790a7e 0x2c403e86b11006 0x16843c987430dbe)))) (q (q (q (w 0x1ddc1a287e10ac6 0x1c6c39980a5013e 0x3c00d80b9018e 0x220a03ec1eb0076) (w 0x21433a8695048a 0x9e452986948173 0x1f842d080b90d62 0x16d438d800f0e66)) (q (w 0x30c05788028173 0x16d405c82750da2 0x3c00d80a500fa 0x7b203ec03b03d6) (w 0x41c358867511d6 0x1ccc03e80f301fe 0x13c01dc00f0076 0x1f1c0cd884880fb))) (q (q (w 0xedc2d981d70a96 0x22e43f88243047a 0x185423587bb0f7a 0x18b4228864f0aa2) (w 0x60c54a40b98fc2 0x1a84044872681af 0xe1405c40898e0e 0x2e64d686d106fe)) (q (w 0x1094391804d0cc5 0x1f842f28a1f164a 0x60c40980b88307 0xe140f741d7801e) (w 0x26b436885a103a2 0x52c3e287e10f8e 0xa6c14c893b0d5a 0x81c13888b104e6))))) (q (q (q (q (w 0x1cbc3c685af0412 0x75c36c87410f16 0xf2c19d414b801e 0x60c13a80b883a3) (w 0x1fac02687508307 0x60c3e289ad164a 0x94007814b009b 0x9603e803b0036)) (q (w 0x52e0c0820904e1 0x16bc05c83d31045 0x228439340b98d82 0x2e20ebc6d10307) (w 0x3c00d807d0182 0x6c01d804d004a 0x7843604025801e 0x81a03ec04f009b))) (q (q (w 0x9fc03e40b98536 0x1f6012803b001e 0xa2073c22b01cd 0x274007803b02a6) (w 0x9403e80e701e6 0x54c19d800f0076 0x96007803b004a 0x12451587cb1359)) (q (w 0x9401d801b00ae 0x1fbc13b86da8037 0x16841228a530fb2 0x2c7c00d40298fc2) (w 0x156200dc00f004a 0x10443986630856 0x34202843b0bca 0xd8a012c7270e5e)))) (q (q (q (w 0x1c8c513837b064a 0x198c39283a100a2 0x100c2ab403b8082 0x1254139881f063a) (w 0x61424789710926 0xec398407d84a2 0xf4c01286a100fa 0x1cd439387250742)) (q (w 0x216456e402591be 0xee48086f30876 0x14401d82b31541 0xcbc02886a28077) (w 0x1a9435982b307a6 0x1f6202869d0d5a 0x2761b985390d15 0xf4c4d685a10c5a))) (q (q (w 0x1bd43ad82b30fc2 0xee027803b00fa 0x197c17e83251381 0x240437f86f30de2) (w 0x3a203ec2b30dfa 0x87427a802d0786 0xa6c28f826f04da 0x17943688b3707fa)) (q (w 0x144027807d0fc2 0x9401d8a710082 0x237c473801b001e 0xacc3728882805b) (w 0x91402786f50077 0x104016868b0cd2 0x1f5a012c00f004a 0xb639286a107a6))))))) (q (q (q (q (q (q (w 0x13741d2834d1335 0x89414081f911c6 0x168c45d8b450086 0x1ce43f0863d0c9e) (w 0x2bd203ec7690ebe 0x3a63bd86a71136 0x139421d81f90bcd 0x1cc439b8a1f0742)) (q (w 0x21a0a9c7350e4a 0xe844e140878432 0x78639a87250d42 0x1bcc46483a11059) (w 0xc740f082b30e06 0x7ae15784ab091a 0x9cc39a8b63103d 0x2324318870483df))) (q (q (w 0x7bc15982450e06 0x21c0f580b915ce 0x9c4139819f0312 0x82404b8129040e) (w 0x94400d800f0d72 0x110c03e412991be 0xf641ed87630eca 0x226c36887e707a6)) (q (w 0x263c44f882283d7 0x7e61e9876883df 0x25b444d81eb0da2 0x94401681ef0412) (w 0x1cdc50f861283d7 0xc34274899a83df 0x19c109c57709c2 0x20c422183a10796)))) (q (q (q (w 0x281c3b587b10f4a 0x36c22883ff0802 0x175436889ad0c26 0x193c2d187cd100a) (w 0x110c03e87e68437 0x1d8c3b487650806 0xf4c1ec83db0086 0x3c03ec1ef0436)) (q (w 0x8761d08ac88437 0x9440f580b90435 0x7ae0128129001e 0xc343e38aef0581) (w 0x81c1d083cb04e6 0x10043b587b10dce 0x184c06d845107fe 0x20142ea86d1135a))) (q (q (w 0x1f842d0864f0f9a 0x100c30787e68437 0x1ce43af82250457 0xf4c1ec83db0086) (w 0x18f405281ef0436 0x70457c41ef8fc2 0x78420283730f8e 0x9cc53886d1135a)) (q (w 0x123418e80b9040e 0x7ac23e81ef0956 0x4a446f801b0982 0x3c2094c00f004a) (w 0x226c0f0c33112ae 0x100c0a941eb801e 0xdec21741538e6e 0x2684112805f149a))))) (q (q (q (q (w 0x21cc42d80490392 0x10ec2f285e700ae 0x1d644af88768393 0x20c4042805715da) (w 0x7ac0e484030ed6 0x54e409800f02a6 0x2e40f08a9f131d 0x4a40128153001e)) (q (w 0x60452a41539026 0x2ec01641c98296 0xd0c11c8316805b 0x1a8c16081e30286) (w 0x9cc58085a706e6 0x22c429589ad065e 0x1a9435986ad040e 0x263c20289510412))) (q (q (w 0xb450b86d107fa 0x7240a9825100fa 0x3c09480250036 0x7240a9807d0172) (w 0x4a40078251004a 0x1b2439b40259026 0x654160402d8e6a 0x1ec43a38a3b058a)) (q (w 0x1fbc33e85a10802 0x2e63f086d10c26 0x21dc334402d805a 0x1d6c3a582fd0092) (w 0xacc37a881300ae 0x90c23681d88177 0x139436485730a0a 0x1f842d0864f0f9a)))) (q (q (q (w 0x1f3404e89ac8253 0x2763f085a10c9e 0x1dcc05d801b146e 0x96012800f0e4e) (w 0x156205dc00f1531 0x34397873512f2 0x54e19d83d30baa 0x1ec4319805112bd)) (q (w 0x1a1a0f0c8050baa 0x25441a1869112f2 0x14e434b863305ea 0xff42ea87e10b42) (w 0x20140a989ad06e6 0x1b4432787cd03c2 0x3c19d83d30c26 0x2ee00d80250176))) (q (q (w 0x12a40cd83e50c81 0x90c2218a6b0912 0x1cdc37387a5047a 0x2d343d8802d140e) (w 0x184c45d88fb0e3e 0x239a016c6d10802 0x207205dc0bb11be 0xff41b988f30bae)) (q (w 0x193c36889ad0f9a 0x11e0f1804682a7 0x17541d082130c65 0xcec32785a3100a) (w 0x10ec21f83ff0802 0x3c40487e10bca 0x110c03387090e26 0x1af410a87170e32)))))) (q (q (q (q (q (w 0xcac56841e18e3a 0x1afc398854102e2 0x21842af80950a72 0x2a343198017061a) (w 0x7ae06d837308a2 0x7be39a85390d2d 0xbd403383430d89 0xdcc319897903d6)) (q (w 0x16844a8837303de 0xb431680bb03c2 0xffc1fe801b0982 0x179421f843b0802) (w 0x20142ea833b0fc2 0x3c01288090dd6 0x2ac19483ec805b 0x21842b88541060a))) (q (q (w 0x2a343198017061a 0x1e8c443879f00ce 0x36c01686d90b5e 0x20142ef85d50676) (w 0x114421f80bb03c2 0x10ec20083ff0c5a 0x3c40487e10bca 0x940078275004a)) (q (w 0x1b040898028805b 0x23c04b88fd0056 0x152a014c8050baa 0x16cc2d4889915fe) (w 0x2e4186823d0486 0x1cdc37387470c66 0x10043d8879b0e3e 0x184c2ea858307fe)))) (q (q (q (w 0x201429586d10fd2 0x67c1a9402b87a6 0x792055c4c311de 0xcea05cc4e504f6) (w 0x202446f80ab0056 0xb4012800f0dd6 0xaec4d0402b8036 0x139420181e5005b)) (q (w 0x64383871d0e3e 0x6402b81fa83c3 0x1b0429c860283cb 0xdcc3f0862d0b42) (w 0x1c8a0fdc3d30fd2 0x19c02b80950a72 0xbbc1ac85788427 0x86e1a1837105ce))) (q (q (w 0x18cc00b832f0425 0x14e404a4213951a 0x21842af82130e5e 0x2a343198017061a) (w 0x7bc033845106e6 0x10041b980db03f6 0x168431685d507fe 0x1f8440286d10fd2)) (q (w 0xcec1e981e50036 0x3c01280bb0056 0x15c405870a802f 0x1c74255848d063a) (w 0x237c00c81e10e2e 0x15c4af409587a6 0x184c2ea87b10c66 0x20c205dc3d3100a))))) (q (q (q (q (w 0x1b0435e85b10172 0x5c04a80ba8173 0x6c012802b0676 0x78c15840bb801e) (w 0x2544008833f01b7 0x12ac246894f1096 0x2540a980ba83cb 0x3c19d83d3002e)) (q (w 0x5e00d802b004a 0xae3f0863d0455 0x11841b882fd0e95 0x1dcc2678469060e) (w 0x2b44242831d092a 0x23ec1b981710886 0x22ec3f487750aa2 0x4a43bd81530c9e))) (q (q (w 0x1dcc365876f0e76 0xf4c3bc870f0032 0x144c0cc86da812b 0x9ec4a685730a0a) (w 0x18b42d0840909ca 0x1b441a587e10c7a 0x1c9a05dc0190fd2 0x1c3c00c800f013a)) (q (w 0x6c007833b07a6 0x78c0a181be813b 0x9400b809c83df 0x7642ce806c802f) (w 0x10242b981c71132 0xf4c3f486d1129a 0x20142ea87e10b42 0xc3423240258032)))) (q (q (q (w 0x1f842d088f080db 0xe40068912813b 0x20e20fdca05040e 0x1b840d286c105fa) (w 0xff453483f90732 0x9cc25787db0d42 0x1cd4398844303f6 0xe7c10341a58e4a)) (q (w 0x18940b489d68427 0x231c18e84db03de 0xa5c14983f90732 0x1f6c35083fd14d2) (w 0x6941098273095e 0x69639a87310886 0x15dc35083fd0611 0x694115c8c50da2))) (q (q (w 0x1cbc00d87310886 0x1620d2c00f0e6a 0x25ac1fc824f866e 0x1f6c35083fd0212) (w 0x12f40fd8273095e 0x98619e891284b7 0xf2a0a5c14b0392 0x29a4282839908b6)) (q (w 0x1a841fe862d0baa 0x1b443f088050456 0x1c940a5825b118a 0x5c0d2873509ca) (w 0x3c39a84e50e5e 0x6960078737143e 0x136c115c2450b21 0xff4534839915ce)))))))) (q (q (q (q (w 0x139425787db0d3a 0x1bfc38286fd0886 0x26a12dc2b30e06 0xfe41a082e705de) (w 0x44204dc1c500ae 0x96c024809b01be 0x3c25e81fb04e6 0x26e0d280170036)) (q (w 0x17c3a286e312f5 0x1b8c0ec40df89ca 0x141426f83130e8a 0x193c2d187e901be) (w 0x71c0e1862d08a2 0x1684160823d0f8e 0x257c1e541d98fc2 0x7f40ec876b04b7))) (q (q (w 0xe4137827104e6 0xe640285d50672 0x167c2d881291061 0x1b8401c85af0226) (w 0xfdc1fc84510732 0x1b443f083fd0c5a 0x25dc2894039814a 0x8242a141d98a0a)) (q (w 0x143c3d485b1090e 0x23ec0e081d909ca 0x1f1c1b9862d0c7a 0x1b443f487e11176) (w 0x6c0d283f9063a 0x219c00b821304e6 0xff447d89de84d3 0x1b4445d82090886)))) (q (q (q (w 0x20c43d287b10f56 0x26c01c81c504d2 0x93a01cc1a5002e 0x1a744b583f9083e) (w 0x9cc3ed84af07fa 0x1c0c38281fb09ca 0x34130409b8566 0x167c09485b0849f)) (q (w 0x9862d685af0226 0x22440af88a509a1 0xfe403c848b046e 0x1f6c11c83fd07ee) (w 0x82413884e50b92 0x76419b80de82bf 0x7040e181c707f2 0xff41b9862d0c7a))) (q (w 0x1b443f487e10f8e 0x294130815f0f2e 0xe6419b825a81bf 0xff42ea83f707f2) (w 0x37c3b586d1100a 0x26c0fd8273049e 0x5c00d80390296 0x1cc813034a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,869265103337013295),(7,12953059422),(8,1026919682631073939),(9,657604719695413264),(11,65892139369724717885538336),(12,516155),(13,1080937586438709342),(16,106114214789265),(17,138551418159198),(18,95792390556938306708255268187923070507755028334526496),(20,143685251416813222184405461789941889132172941829038112),(21,95792390579255386955901303424634390403315417179734048),(22,287231408959931140602205806624),(27,8634067138824709456076),(28,623978302764099369890940174368),(29,38689094508318756245340177),(30,703177750965524787600633831443),(31,11476852874),(33,16912449625),(35,132502896582795),(38,7084207325725359611937),(45,8633945523490479505577),(46,95),(47,138552290484302),(48,1067478468093370536),(53,1378133375638200343),(54,13208337187767570735142),(56,4422028330022019447532442083852320),(57,120409074057386),(59,98416425255046),(62,23021260271908077270877105838996026293049545408544),(65,139101174407328),(66,86321998749841),(67,57128644874321996278841478),(68,36225357568343706101279956781224165438),(69,594281947880267333963476230187),(74,2687536553554164208723347459938393935181111328),(78,5131994362030252796486106674036768),(80,8892393618396201476263),(82,95663820357678),(83,117112015798416),(85,9335137998015013798062),(86,702640713217089569),(92,2810155262780166272086822143473041264110927904),(93,1427417852999162118076140076848051481311723552),(94,707150362641645626),(105,1053911039865626720),(106,109416420453971355838570524),(107,1058470171944280203),(108,212523165492200682788326650029407069528578917757329434),(109,72846488553454369823383721),(113,102815746965655),(114,10469711900),(115,864776349935214625),(116,623987672012902772476794642494),(117,941365585442832545),(135,8855279429677717962864),(137,80273610948643),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,124806650757288),(146,14905419600110310195234),(147,9298244486775166017692),(148,95792390568092763194444986572229443227515385419153440),(149,99515601338502),(156,103366643884202),(158,2089335797133173826439968242941962),(160,1324083581899038726),(164,134706013634740),(166,864771402535845952),(169,5132046387851922876294336419971104),(172,3187027),(173,5132046388157844238527815942119585),(179,13873086582485666365496),(187,1080969475363045439),(189,41873643440738936577152090345757212698),(193,8043645193034236928064),(195,539804121051369032003133046871),(196,1053937981860438154),(197,1053944578930204810),(198,8633945522390900760714),(203,1058448728716075162),(215,864770299802419233),(221,9334917295241570730131),(226,120409073860747),(228,8670811983991410868358),(231,106115422920864),(232,103370241964496312548868166),(233,102816686661779),(235,36225357494058840119708191214436597792),(236,63145956582544446563013936173590183996),(240,41874576550421134936672189365453578272),(242,42041724009312575423641298689665949834),(245,696682563183849558777543461463847780115447352074895621466521984185303562157555730),(246,1080944184649629808),(247,132502896591017),(248,1914088669464363055),(250,9335133493863080427692),(251,2596433184796258281169245700333590),(252,7651205209),(253,986391685037768838),(257,1378133375302656018),(259,846779544618745990),(261,76473450448210498046886069),(262,1139516821147680944),(265,846779546028163206),(266,12482977850),(268,102816753819802),(269,8892384605701536342214),(270,111829881547431942942285874),(272,139104060121269),(274,16912392278),(275,1058466323049865370),(277,13688060627222371246105),(278,1080966725309087856),(279,828761848379785363),(280,8043618171438351753274),(287,842258351731556380),(291,9298244509314483323048),(292,6863017556718577172626),(298,105562445193249),(299,96717644530288698296041497),(300,1414163272303001642),(301,846827156798452886074089463890),(302,1414163272302936090),(303,319423290368873197568212156442),(314,105565599309913),(337,15704342617),(340,1139540462862180509),(344,8892393622247847878832),(346,13355924648408021327914),(353,96718677547955175890878481),(359,76170370118752100107665468),(370,130305953980587),(374,8634062628074497917066),(376,98967590600793),(380,927820695659610193),(384,1053948428227616942),(387,15637995654),(394,981838051121242199),(396,132506990485680),(397,9335137998014611202235),(399,2028466290842674116885172300431366),(401,132504104698025),(407,316947410474810426097557692478),(409,1085496717980852429),(413,12886425686),(419,1630361895557636173),(420,102816350814342),(425,139104395690157),(430,4612203984067756539964),(448,8633913992795529773225),(458,114852675792886373586313275),(467,916177787583101432530488442964),(474,1058448728715903115),(483,8080511659036887793722),(484,8633918497494601515146),(496,139104395731117),(505,120960977551507),(506,783679667449479193),(526,1139536064882999453),(532,2596433184796295188168745448374294),(534,1585320401323024457),(535,12323478933584403365967),(536,57491443542417847953778846112267059206),(537,1504258906229702735),(544,1080959577744744497),(547,8670996655219122978954),(552,206716776783960),(570,2271889873848535090615370251567138),(572,309519770608105091761118347302),(594,277331515939561726010775109666),(595,2515288693821595256373964144181282),(596,307042983687456028022492430370),(600,1139539913509396685),(606,14698373280),(614,1585386926407163984),(631,1026923531391565992),(634,16443408564),(660,309519769796358258534916530202),(661,237503102304318),(671,29319919406308679481688093),(672,14351864145614343323654),(674,14315123789751604543522),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(680,3449191),(681,232760536037143348928926007322),(682,3547451),(683,2596457946921700691196017059119164),(684,105562914799680),(690,3514653),(691,3547421),(694,1080969473349263407),(695,139101174407344),(697,11806479192865823432736),(699,38689906390261073732845630),(700,1085497267870892232),(703,3481903),(705,3547439),(706,247605539200151558541587791890),(707,3219763),(713,4722789854223926706202),(714,7084387452663326171179),(716,3416379),(717,1711436585595797564),(719,80273610948675),(721,3449203),(722,117269494144196338226946082),(723,3547457),(724,14942313105852063088706),(725,156546505898354161178027518096747805097990),(726,80273610948709),(727,80273610948710),(728,80273610948722),(729,15052993570294320398402),(730,1080944184179867760),(731,8670987639222433071242),(732,13872528067959399579673),(734,3023183),(737,3481935),(738,3514703),(739,113643749973271193246433305),(741,702641815480746012),(742,3383639),(744,139102919286941),(746,3514711),(748,3416411),(751,3514715),(753,1053922586415644778),(759,111228259737975696124600400),(761,3894579199952133019351631327125536),(762,1666400589322010674),(764,1053947873639292992),(765,3481959),(769,80273610948632),(771,264948790558054204299589271594),(772,2974031),(774,1085473625686147217),(776,2353044274388768789416092602089520),(777,4612122917624927993888),(780,3481969),(782,13208386732862775025734),(783,38688024574640084908064800),(785,594245071879327059109264850984),(793,12618090910408166268998),(796,1544791853705740358),(799,76169927396920719559073873),(805,3383667),(806,2596457949037431564993809785258016),(807,230906032537662),(808,233105055793214),(814,986399381686542483),(830,4722888952109372784696),(845,1026919683100868776),(860,7084333430913241235519),(862,837749804301860922),(864,864771402066083904),(865,792320313167227029267520159773),(866,927821796849270862),(868,4612203984067488104504),(870,981864992377716826),(872,38689205319407381657403424),(874,190773858123838),(877,259998541189180248672323338274),(880,1053958323832209555),(884,1135006073687965820),(885,102266259095598),(918,34760565381073157921366095),(944,38689094629935189986885658),(987,864786795631353905),(988,100949475365906288218857546),(989,196819561537603),(993,7584161888),(995,38689094508322055652769824),(997,16107044953),(998,3449209),(999,3088705),(1001,8412557564211637756058),(1002,37783175050993312379519038),(1004,96718788228419618550841369),(1008,227057741840446),(1011,38689205319407381120532512),(1012,38689205319405182097276960),(1014,316947410622438425180156444710),(1015,4722834908913844338744),(1017,120409141239986),(1018,6442983481),(1020,13356005721448725102666),(1024,1585320400450560032),(1025,8855419025868775497821),(1026,235304079048766),(1027,1139542662825058485),(1028,105565599940671),(1030,132505110650929),(1032,102266258858047),(1034,316941969755170293510409076768),(1037,139104596893867),(1038,1139543212648366288),(1040,8080516174183870578843),(1041,80273610948694),(1042,11806479192865622065184),(1043,3514721),(1044,132504104542368),(1045,3383643),(1046,2596388618048186549767876863672352),(1048,1134987379708313724),(1049,80273610948704),(1054,80273342201934),(1055,316941969902793790644325449754),(1057,6443089966),(1059,284757342233196325944452268058),(1060,1657386792527913008),(1061,16980418780),(1062,3449175),(1063,7084252339176946802713),(1064,8744810635517526139046),(1065,2810191),(1067,1139536064883155144),(1069,3416445),(1071,98967590600790),(1073,16980418748),(1074,12618090910408098652182),(1076,102814740168794),(1078,35063091988392191936053318),(1079,1085473625686343855),(1080,14698152083),(1081,3383631),(1082,2892111),(1083,29319698108434588065071121),(1085,34760011924706101771681818),(1086,1572993),(1090,1139543209829310624),(1092,1134992872366907451),(1094,9335133493863080427697),(1095,1053905541636317280),(1098,1966209),(1100,122105197422654854925770786),(1101,138553096110173),(1102,3383659),(1106,97318457368710),(1107,105558887899153),(1108,76171219020309195453202601),(1109,8634062630277010899082),(1110,103366643630227),(1111,106115490029744),(1112,1139513522210095258),(1113,102816753729690),(1114,10738679955),(1117,228707009282110),(1119,13872528067409711112248),(1120,102259816349712),(1121,3416435),(1122,316950432568012044583183843357),(1123,864790096045736000),(1129,120960977617083),(1132,103366643826845),(1135,227),(1136,129207784136843),(1137,38690238436163497690366014),(1138,8892393606303452627088),(1139,15772434571),(1141,10738704531),(1143,1139543212648317098),(1145,1139544862318485724),(1148,3481963),(1149,3416427),(1150,10134568984),(1152,11677671470),(1153,10335993889),(1154,38689574254271261716135983),(1155,114363102478536),(1156,16175112368),(1158,76472970675214403706912936),(1162,8707921672962785788108),(1164,132506990280872),(1168,123617277192009961460531234),(1169,35062095688549283613900825),(1170,15234949258),(1177,95667646185518),(1178,12765628834750780792858),(1179,8670987648569691291822),(1180,76171182131347190535807180),(1181,1026919682631098536),(1183,37783175023970063871311901),(1184,1544798451580813394),(1186,76473450479738995181469900),(1187,1360145915297792047),(1188,981897975645864011),(1189,1085473625619144864),(1190,4612109392530448449568),(1191,1139543212648267957),(1192,139104395952333),(1194,1062978719844114637),(1195,105564861636764),(1197,1139516821147631786),(1199,1135020364117237831),(1200,76473450488742895968469198),(1201,120410080763987),(1206,76473192009122789901680778),(1208,1058449279075721355),(1209,124524082079557739037982752),(1212,103367400792108542938767439),(1216,8634067138824843673804),(1217,76471531802160004332847150),(1218,34760011924705551143452694),(1220,124825391327876395779637327),(1221,792320315380849830561017430048),(1223,8043483057952845250653),(1225,98967590600800),(1227,869296444586426414),(1230,106115490029728),(1233,85771571437601),(1234,1139531114798727325),(1235,990912328840200339),(1236,13355924648406880313355),(1240,2332717292293872877564855278870554),(1242,98967590600806),(1245,12322861942084184129553),(1251,58490210377195468961222999921570537504),(1252,16443400372),(1253,9335079442422691332250),(1254,139104059564093),(1255,98416425320586),(1257,132506990272685),(1261,8855274904080005603375),(1267,139102919409821),(1268,10134569046),(1269,14832787602),(1272,129207784546474),(1274,111225898279992691517685777),(1278,702630267789516861),(1280,12987016787981905813536),(1281,1589827299149742159),(1285,869297544030847121),(1287,8412526042313250930856),(1290,846779546095444138),(1291,139104395583661),(1292,139104060145844),(1293,105564861513792),(1294,114852675792886370364956717),(1295,105559626555456),(1296,864793943195304000),(1297,122408351372412926619615298),(1299,105558418448448),(1300,101716571013289),(1301,1080977169931051089),(1310,981886983817895994),(1311,1139543212648366256),(1312,11745247248),(1313,842270998598574234),(1314,316950432567998533785643909146),(1315,7084360467906450227263),(1321,11806353092076257116185),(1324,71032730812578761746538634),(1325,623994626140594960057253593254),(1326,9298086833846011830353),(1328,13577312604388663500847),(1330,1139544862318485692),(1333,13355929156955920621615),(1334,2064513),(1336,89),(1337,729175),(1338,657601420891725911),(1342,120407731691654),(1343,871572052649856674244758044704),(1344,1139516820946280621),(1347,102815545647238),(1350,12618090910408166268950),(1351,7600761199081552486428),(1353,123315045737123898500644930),(1357,1914089222441812010),(1358,864735663978184721),(1362,96217066455126),(1363,227057741840443),(1364,1139512971044724822),(1365,47283362340893),(1367,869298643206905942),(1368,96768768688167),(1370,76473450484243694521901232),(1371,38689094508320405579890717),(1374,37783101250491923128770592),(1375,13208332681419566997542),(1377,1139543212648169648),(1378,869292046472314966),(1379,170157800778040553344717729201773397532706),(1383,1950117466483327023),(1384,316947410622438425180424880170),(1385,105564793995327),(1386,76169411027718040785748122),(1389,7600761188634916823101),(1390,103371201285304118458114094),(1391,648574427944591439),(1392,8043708210992957235217),(1393,7140032168159245697032361563897888),(1394,8043428987816060264527),(1395,105564793724952),(1396,34155622684767196247613472),(1400,123314123386407213708361757),(1401,1360178900847943722),(1406,15369371760),(1409,1080962878159519856),(1410,1026919682966642856),(1411,1049464069583937707),(1416,8855491099955487432747),(1418,8671001163215454716076),(1423,1080969471202172961),(1424,981883686357368922),(1426,316946805790553200696800821280),(1428,76471679380617293550944424),(1430,6641602578040792817697),(1431,138546787393625),(1432,5111707009130179140988817608523808),(1433,102261091672122),(1437,927820695726727249),(1443,76171181577331859809353784),(1446,9298212957725321977899),(1461,7505387898412236316570225952514151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16403280631585 0x12340c284bd066e 0x1ae2031c4ab11de 0x18c0e2896d0412) (w 0x2dac398406391be 0x54c1fe85a311f6 0x1cd4368864f1176 0x4844b6409b8e5e)) (q (w 0xfdc1fc86e10066 0xe403186d107fa 0x54c007801b002e 0x5c00d800f00c6) (w 0x2b0c3b240638072 0xe9c3f3844306e6 0x16942a5815915e2 0x168c16084ff047a))) (q (q (w 0x7040e181c70b42 0x9cc3e387e10c9e 0x1ce43b486a50ebe 0x7ec2e887630d8e) (w 0xf6c1ec83d307c6 0xf7457380a50d06 0xe400b800f00c6 0x146455a40638036)) (q (w 0x52e4ab84bc81bf 0x52a0acc90901bd 0xe403182130536 0x74201cc017001e) (w 0xfdc1cc857708b6 0x1394368850507fa 0x17543838aa70c5a 0x1cdc50f8063900a)))) (q (q (q (w 0x52e404872f0e6a 0x4662fa81190251 0x4645a68ad10f55 0x20942b98ac68253) (w 0x57e36c87170f4a 0x1c743d886e30049 0xb6c186815f0252 0x1fa4368833b0796)) (q (w 0x168c40285d50b42 0x1f8431684510c9e 0xfdc1fc8399063a 0x1bac1f186d107fa) (w 0x3c01c814b1012 0x4643ab4025802e 0xb6c186815f05fa 0xe6419b83cb12be))) (q (q (w 0xff422883f707f2 0x168431685d50b46 0x201432786d10fd2 0x2024375833b0fc2) (w 0x5c01c814b004a 0x3c01c8275001e 0x64031872e804b 0x1cd450f87370e0e)) (q (w 0x1394016864c80c7 0x136c1158680805b 0xb41fe83f70732 0x1c7c38c84e50886) (w 0x46600c87170e3a 0x24842a58a1d0f8d 0x15dc08d82e11526 0x11441fb83130732))))) (q (q (q (q (w 0xff411e82430a0a 0x1fa4364862d0c7a 0x46e27287e10da2 0x1b451141298232) (w 0x5b40df81250276 0x13f418e848702d2 0x7641fc82430a1e 0xff41b985730582)) (q (w 0x18b431e855111f6 0x1b443f481c10b42 0x25343f0864f1176 0x1d1437187a904f6) (w 0x4a438e87a30f2e 0x90c254406d8232 0x13a4129816d0582 0x15dc27084890906))) (q (q (w 0xfdc1fc8399063a 0x168c47d83fd0696 0x1b443f484430b42 0x1eac3f0864f1176) (w 0x1e9437387b10e3e 0x1b6260811900da 0xbf440a837b0cc1 0x1af438580850676)) (q (w 0x1a7c18e833d066e 0xb41fe841107f2 0x6438b871d0e3e 0x16845298696805b) (w 0x46c38e827b0fc2 0x466031806d005a 0xe6419b825b0675 0x17541fe83f707f2)))) (q (q (q (w 0xb408c88050da2 0xe4012806300da 0x9d4007801b002e 0x1a4a012c00f0072) (w 0x914348869716d6 0x26c36883fd013a 0x23ec32785a3002e 0x9446f80ab1176)) (q (w 0x3c01c88090036 0xb601c800f04ea 0x9142dc89cd058d 0x17a43e685f10b4e) (w 0x13c02b834080c7 0x704031868080db 0x110c24184950632 0x179444e831d0e32))) (q (q (w 0x23bc0dc831880c7 0xff421d80630956 0xf4c1fb83fb1396 0x254403640638e2a) (w 0x2624385406d87f2 0xff421d80570bca 0x272204dc3990e2e 0x1b404ec8f3129e)) (q (w 0x1c5c38e80630136 0xf4c46f80190e0e 0x6c01680250676 0x18e01c800f002e) (w 0x54c36883fd00d9 0x9419d83d300c6 0x3c00b801b005a 0x289c39140178072)))))) (q (q (q (q (q (w 0xb60628016804b 0x304366817b1045 0x2f40744039813e 0xe403e87270ef2) (w 0x5c007802d04a2 0x18e0178016805b 0x1b600c81e10e1d 0x2cc203ec0b90d99)) (q (w 0x18c03e806d015e 0x5c007802d00c7 0xb6007802d04ea 0x1b639b84110d41) (w 0x172a03ec019078d 0x30c05a8831118a 0x16bc08980ba8137 0x16c441886c10b3e))) (q (q (w 0x1f404d40b98d7a 0x32413a80c9018e 0xb600b800f005a 0x20c441183a11489) (w 0x2cc204dc6cd0b62 0x238404f809b016e 0x1d7c015409b91be 0xf6c3ad82250e72)) (q (w 0x26c02183d307b2 0x238423e84c10072 0x5c46f802d0036 0x10441e9864c8057) (w 0x20c43608823050a 0x2fc06585cb0b62 0x5c00788e10056 0x18c015c02d11be)))) (q (q (q (w 0x3c13a8017001e 0x30c05c40398056 0xe413a88df11c2 0x5c007802d0056) (w 0x30403880168057 0x314411402d802e 0x30401683d3002e 0xb600b80c9002e)) (q (w 0xb400b802f019d 0xf2c17a821a805f 0xe8436285d506e6 0x6419788050fd2) (w 0x1af42d885af1046 0x5c01780b10d9a 0xb413a802d0036 0x26c434f402f801e))) (q (q (w 0xe600c871d0e1e 0x15c29f80d50dd5 0x135426781c1092a 0x1ab2021c21b060e) (w 0x10141ff86b303d6 0x28f40eb833b012a 0x2b8433440638696 0x1bac02489c700e3)) (q (w 0x28f41b9804300c6 0x179431685d511f6 0x22ec36887e90b42 0xe40eb87e1100a) (w 0x27c00d80af0676 0x5c017827500ce 0x8da017c00f005a 0xfac0db8b210442))))) (q (q (q (q (w 0x179406d882b1232 0xff41ab843b122a 0x1ec03a81e507a6 0x274c18e811f0676) (w 0x23bc05588e1091a 0x27c007802f0956 0x6c01588df002e 0x29f411b402b805a)) (q (w 0x164c16081fd0472 0x103c13c85a10052 0x172c36887e10816 0x1f435e86c10b5e) (w 0x5c04f80c7016a 0x30c016800f0056 0x3c13a802b002e 0x41432b4017805a))) (q (q (w 0x9540264029820e 0x3c015c0f3116a 0x3fc11f402d802e 0x1b12017ca21018a) (w 0x41c19780130096 0x1b042d786cd0b62 0xe6073802f04ea 0x1cd439383a10111)) (q (w 0xcbc02586a28087 0x1a9c35986ad0cb2 0x2bc02180ff020e 0x5c017803907a6) (w 0xbc404833b001e 0xbe0168017001e 0x1b0405a80ff0b95 0x3cc438802b01ce)))) (q (q (q (w 0xae0078017005e 0x198a017c4430569 0x12405686a101fa 0xb4073804d015e) (w 0x5e0158017001e 0x4f2015c3a30b55 0x237c2db402d83fe 0x4d458a4039866e)) (q (w 0x5fc138404388a6 0x18e06189a6809b 0x133a03ac245127d 0x97203dc45508ae) (w 0x1a5203ec60b0aaa 0x1f82044c6750202 0x14b43d7409580ba 0x1b5449a409b8a6a))) (q (q (w 0x2c600c898a815b 0x19aa05bc05d1299 0xa6014868d0202 0xd9205cc1051065) (w 0x2ee02e875914ba 0x1743a680ad0f05 0xd6c1af8578815b 0x33e02e8aa6817b)) (q (w 0x1e1206ac05d0fcd 0xde43bb40d381a6 0x12ac18c40db8e96 0xa40d7872881cf) (w 0x3f629b874c81d3 0x1e0a08cc5371325 0x94437581710a6e 0xde458f411b80ba))))))) (q (q (q (q (q (q (w 0x4a656d8758824b 0x1e220a5c0410c05 0x5fc08f40d381a6 0x57e02e864e82a7) (w 0x1d820bdc0950bc9 0x1741e5418580ba 0x6be02e843e834b 0xfa20dbc05d0875)) (q (w 0x1741f341d180ba 0x76602e843c83af 0xf3a0f0c05d086d 0x1741e841e580ba) (w 0x7ee02e83ec83d7 0xd9a110c05d06c9 0x1741b4422580ba 0x8fe02e85568457))) (q (q (w 0x1b22127c05d0da1 0x17433e425380ba 0x96e02e852a84ab 0x2012130c05d1175) (w 0x174328426980ba 0x29602e80a484eb 0x1fa213bc05d0c0d 0x1743f6427f80ba)) (q (w 0xa0e02e85768503 0x238a143c05d156d 0x174375428980ba 0xa8602e835c853b) (w 0x2412156c05d0aa5 0x17455e42b780ba 0xafe02e87c68577 0x29fa162c05d15a1)))) (q (q (q (w 0x17429f42c980ba 0xb4602e8ae8859b 0x2d1a005c05d0015 0x17416742d780ba) (w 0xb6602e89ba859f 0x1fba16ec05d15c5 0x17446242e380ba 0x3e02e800e85eb)) (q (w 0x5a011c05d0045 0x17401d401780ba 0x6e02e801a8077 0x20b217dc05d1649) (w 0x8244e7405d80ba 0xc1e31c81a4860b 0x1d92156c0a90559 0x1d6a184c325085e))) (q (q (w 0x1f4a18bc7730866 0x42407840bf817e 0x1042d843198166 0x40c34b432b808a) (w 0x16c2196c0410cee 0xcb604b832d0132 0x1acc07880af0655 0x1a5c08180f90cee)) (q (w 0x3a195c0f3065a 0xcac3c3432d8a5e 0xcc606283b48657 0x96a19ac85b04c1) (w 0xacc16843378b4e 0x6bc43a822485a3 0x8d4198433986f2 0x237c0278a58846b))))) (q (q (q (q (w 0xcfe2e1822a8663 0x1b021a1c0451441 0x8d604b8099046a 0x1142ac80250be5) (w 0x287c00b800900aa 0x8d429380f101e6 0x21ec02a8024846b 0x10143928a1f0e6a)) (q (w 0x2cc3508a21013e 0x22aa1a2c0c90e4e 0x18421a7c0cb00f2 0x139439b435789ca) (w 0x288401880e286b3 0x26436080190e0e 0x83c2c2435b812e 0x83e00c84e109b6))) (q (q (w 0x15417682350e51 0x6438380c9000e 0x5c39442358012 0x8d63938527046a) (w 0x27c07884cd0e51 0x21cc2ec85e503f6 0xf8c1ad82210b7e 0xd7654e82350742)) (q (w 0xd7e219885312f1 0x64383834501e1 0xc7c0488682868b 0x8d435f872b07fe) (w 0x162c03584de86c7 0xc7c2a388bf09ce 0x1ae19385270032 0x1ac034836303a1)))) (q (q (q (w 0xbfc2e687cd151a 0x21dc2f285e905ee 0xf4c1a280f3099a 0x1c8435f872b0e52) (w 0x8d41d083e306b6 0x230c2ec835d153a 0x16fc012822480d3 0x961b08a9d00d2)) (q (w 0x64383834301e1 0xbdc035406986b6 0x173432587cd0c66 0x1740db85e50bd2) (w 0x26c420280a30126 0x1a0c53986a103ee 0x1cac07981090e52 0xe8429387210d7e))) (q (q (w 0x198a034c069046a 0x5a012c069004a 0x94391872900aa 0x9639287350a4e) (w 0x7ea034c3a10309 0x6cc052406b8742 0x42622187868147 0x10ca0c2c9410349)) (q (w 0xb20fbc4850c12 0x612013c06f004e 0x110c17e886d0a02 0x1be25c82a8805b) (w 0x7420fdc09512e5 0x215c03141d18742 0x1b0c354406385e6 0x8d643e87290e22)))))) (q (q (q (q (q (w 0x1ca2154c3370581 0x2452179c9a30052 0x57a17bc48d06aa 0x185217fc4dd0b46) (w 0x144a18fc4cb012a 0x7340fd4335866a 0xc261848220866f 0x1a221a1c87d057d)) (q (w 0x14b4011434581ea 0x3cc19d8aa90ed6 0x1a2407c875c8047 0x3cc306828f0d4a) (w 0x4143ae40238046 0x8e34480230e4a 0x2aa407cc32d0ed5 0x8e011876701e6))) (q (q (w 0x282c01081cf10bd 0x1c92010c0f30046 0xc62011c0211556 0x8419d804113d2) (w 0x2b12010c0230d4a 0x8e007885f0a6a 0x3d435282a501f1 0x1d9c01086670d12)) (q (w 0x1a9207ac0f31052 0x199c07a8aaf068a 0x92c01140f58042 0x3d416a82d3049a) (w 0x8433388a701e6 0x8e47c82748043 0x3d624b852f0669 0x35207cc15508e9)))) (q (q (q (w 0x22c4ed41558806 0xce2045c1b3036a 0x104406a41b58a76 0x9e41a141cf8a62) (w 0xa22147c2b901f6 0x87c087428989ca 0x43e0a381431606 0x19d216ac1470459)) (q (w 0xcb635880fb0092 0xb54119c23304e1 0x84a087c10f033e 0x51c116810f028e) (w 0x28a40d18b02821f 0x26a109c21f037e 0x2c0a04dc87d0522 0x87e10f824d051a))) (q (q (w 0x149c02980170f09 0x82402985b4851b 0x4e411b42d5809e 0x43c16a82370426) (w 0x59c14d832c8273 0x1ccc2d0862d0582 0x9cc04d821f012a 0x43c11b8239051a)) (q (w 0x201c0fa409b85aa 0x26c34a83d705ae 0x1d9c09c818102f2 0xa3416a82370472) (w 0x8b4026409b821e 0x26c04b80990b6a 0x1340278304809b 0x8c244404d8136))))) (q (q (q (q (w 0x26e1a884a48047 0x5c42318ab10149 0x1f0c0af80230aa2 0x110c48c8785112a) (w 0x2252011c0190f02 0x4e643e8a6d07c2 0x230c0b3c4e509b9 0x4e450c82610f12)) (q (w 0x7d6099826b03fa 0x1c4409c81f104e9 0x68c0d3819d03ea 0x7c63c387830382) (w 0x84e293800f15a5 0x7c4084c1090f01 0x7c63c186f70426 0x7d43c480d306ad))) (q (q (w 0x4240fe8781111a 0x1e140e0813304d6 0x69c0ce81f103be 0x6763c387830346) (w 0x1e24272827b01e9 0x643c381490a3a 0x1ca40ce871101eb 0x7c40ef81dd0f0a)) (q (w 0x1e0c09981a3034e 0x67653586f68293 0x206c28e81bf092a 0x137427184e50f12) (w 0x1e120d1c8c311f6 0x1e24231835308d6 0x13740d184e50276 0x9d42fd82611186)))) (q (q (q (w 0x12120d1c0190272 0x24642a0849502ea 0x11ac23787850a8a 0x4b414084630606) (w 0x1df4367873d031e 0x9d42fd826111f6 0xe520bac7810032 0x24643c4849509ca)) (q (w 0x69e09c812d06a6 0x3d424a88510339 0x5d409d81a70f0a 0x1e040d181ff0402) (w 0x4cc39481090eba 0x23ec067863d04a2 0x1e0c0a4813904c2 0x3d609c800f0032))) (q (q (w 0x5c415b802704b9 0x118c09d81bf0dee 0x9d43e185990bf6 0x8c221878504c2) (w 0x4b409c87811232 0x1e0c3be873d031e 0x6a413980190292 0x2982011c0f5033e)) (q (w 0xa6448c878501a6 0x1e040a4812d0352 0x1e141a98788804f 0x125426e8a6109ca) (w 0x9c13581f503fa 0x230c30c800f0e52 0x1bdc109826104ea 0x110c01187110272)))))))) (q (q (q (q (q (q (q (w 0xb3a013c7830f02 0x1e24087882108f2 0xa6409d82330142 0x6fc13981a9052e) (w 0x4d43c08027142a 0x1e0c0a480230e22 0x110c0698484804f 0x98447d87811232)) (q (w 0x6840bc8a190426 0x4e40138169033e 0x4b409980230e22 0x8e3c381490f06) (w 0x2aa013c1cd0359 0x1b8445540d391be 0x207207ac00d0196 0x2362084cac302c6))) (q (q (w 0x77c34d410f8536 0x4ce10281ef037e 0x1d2209cc44305fd 0x1d5c3a98751043a) (w 0x223c3c041498e96 0x5d6159802482c7 0x63e5738ad307ea 0x67643e817504d1)) (q (w 0x1e120d0c9fd0e51 0x2a0d1ca2b05f2 0x92c4c989970a6e 0x14dc38841a7849a) (w 0xdf411241a98236 0x57410c893a835b 0x7c6293800e83bb 0x149c02a801715a5)))) (q (q (q (w 0x5d20fac6f103e2 0x210a0f8c1f503e2 0x6ac2938053002e 0xe0450741f183e2) (w 0x84e44a800e83eb 0x3a10fc52d0dd1 0x69c169422594da 0x42e152810b110a)) (q (w 0x20a444280830231 0x46629b800e8107 0x240a280990491 0x11dc0314145825e) (w 0x134c26a821b096e 0xfca031c36b06de 0x2bcc11b421b81be 0x97c2cb81fd0afe))) (q (q (w 0x1db405483a104ba 0x20f407780630436 0x9cc0b1875d028a 0x20c0f8832303e6) (w 0x1e1c388877f001e 0x8bc41e40638426 0x15bc02a88a501de 0x46435480631326)) (q (w 0x7c408580a5034e 0x3c06981a90106 0x8941f08213044a 0x3f400540638426) (w 0x7c405280630e9a 0x18e07e800e8017 0x3c50783e114d9 0x79c484824b049a))))) (q (q (q (q (w 0x894540890c81df 0x3be0f380ef1212 0x3c53684ab0561 0x4bc09681f511be) (w 0x3be0f3890901de 0x4bc09384ab03e9 0x18a085c1e71212 0x2e109800b01de)) (q (w 0x3741df83ef0841 0xccc53284ab091a 0x92c437818d0636 0x256c136893b006a) (w 0xc8c43188df09de 0x3f4112829107c2 0xd600782130016 0x87c4ce828b043d))) (q (q (w 0xd4414894b0106 0x2e109800b001e 0x1cc439781390e69 0xeec4c0403590fa) (w 0x18622b806080c7 0x254206ec9830539 0x2bc04240ef8832 0x2c629980b0810b)) (q (w 0x7c2041c08310f9 0x14dc00b40fd90ee 0x16e096805a8233 0xd3a093c52d0b8d) (w 0x64361412f801a 0x9e15980268273 0x2f20a2c0190599 0x21f400b40bd85ce)))) (q (q (q (w 0x69e00c828e831b 0x42a07cc44d01f1 0x14c417a410b825a 0xae16f802a8437) (w 0x2f201ac0250069 0x14b414440bd85de 0x71606681c4843f 0x48a116c53b05f5)) (q (w 0x1e02091c299052a 0xdc1cc875d005a 0x2c00780ef06c2 0x1dfc0ad8082845f) (w 0x1e1c007822f0a32 0xca4049802a82b7 0x12240f28433069a 0x21342e2868d14d6))) (q (q (w 0x15ec2be858111f6 0x70414e81a90362 0x22bc185818510de 0x264c42b82fd0496) (w 0x1b3c3ae878102c6 0xc8c3c3822f0efa 0xf84293815b10c6 0x1e0c005800f0e22)) (q (w 0x13dc27c83068057 0xbf43c18163005a 0x14dc3c3875d0f02 0x56e1918992805b) (w 0x27400583990059 0xad2016c00f14da 0x16c08d80a900fa 0xa944c987110d52)))))) (q (q (q (q (q (w 0x2c139829f0522 0x29c44bc405b8f06 0x120c302875d109a 0x252402d8521092a) (w 0x1e1c4a281630f06 0x1db446f895107c2 0x894007800b06c2 0x12dc031405b8f02)) (q (w 0x148428f84ab12c2 0xda031c00b06c2 0x2c1b080ef005a 0x194053402d912a) (w 0xb44798ac309ea 0x20c031829f0596 0x3c0058361112a 0x14dc02d402d844a))) (q (q (w 0xb6016800f112a 0x42407380eb0919 0x834152818b0216 0x934191804703de) (w 0x285c46f856f141e 0x20c005836103ce 0xd4a023c225001e 0x29c4015405b8522)) (q (w 0x1db424a851d09c6 0x110c47d82b514d6 0x1e0c0d887870af6 0x1e0412880d30352) (w 0x8942b781c1053e 0x1dfc02380a50016 0x84c00785270a6e 0x12341f789448057)))) (q (q (q (w 0x22c425580bd11be 0xac38882050602 0x894016800b06c2 0x3c29b877f008e) (w 0x16c0ad402b8426 0x3c29b82250522 0x264a02dc02b0426 0x16c069802b0046)) (q (w 0x3c29b877f008e 0xab2011c213044a 0x1aa406f876d1292 0xc8c0f98273054a) (w 0x1c440d487830046 0x1dfc023805b01a6 0x84c00782250a6e 0x2c1b0802d07fa))) (q (q (w 0x3e18483168017 0x19aa011c2911651 0x18fc127402b8396 0x2c1c267402d84fe) (w 0x27c425682f709a6 0x16e1228680808f 0xad2023c0471289 0x1824115406382e2)) (q (w 0xa1438f407d856a 0x3e2041c8890d3e 0xbf40d2409d8db6 0xfe44f583fa814f) (w 0x123403084928153 0x2f6081827e80c3 0x782069c00b0675 0x1c8a06fc1b7024a))))) (q (q (q (q (w 0xafa073c73306f2 0xddc54940eb8882 0x36207cc1b7035e 0xcfc13a40d98622) (w 0x42e17e861c8207 0x1c208dc1cb034d 0x93c13f8a8f080a 0x20ac31e859a80e3)) (q (w 0xc9433b83a103ae 0x198c14284070cce 0x55c0a78462824b 0x1a3407f8682829f) (w 0x3dc35441578cf6 0x6161e9827e82b7 0x40a0c5c5c50455 0x40e012887d144e))) (q (q (w 0x69e3938731064a 0x6a625589551289 0x7ea05ec37b0179 0x29c449141e18882) (w 0x25c04c85ca83cb 0x1a7403a867e83cf 0x7ce0ba870280eb 0x24404983270009)) (q (w 0xe84214805d107e 0x3cc569818f000b 0x149c00c80f10e06 0x1adc37780d103e2) (w 0x1bcc40480b30cfe 0x25e438e405d82ea 0x2462e6821501a6 0xdec0838a0303b1)))) (q (q (q (w 0x1c440f885270806 0x1c5c024866101a6 0x12049c0250032 0x149c00b400587aa) (w 0x29c40c3401780a6 0x5c3c1875d0f0e 0x7c41b088df14b2 0x5e04983e3009e)) (q (w 0x100c08280050f45 0x7c429380190f02 0x1b643a08763004a 0x1606880170d22) (w 0x83c0a781d5058d 0x17ec2d18125007a 0x176c02485a70ace 0x8fc0c985e10bba))) (q (q (w 0x101c293827703ae 0x110c01280f7050a 0x1cb200bc1f1064a 0x261201ec1f107ae) (w 0xe8400b409385fa 0x16b452c85e30b62 0x24944f488fd0226 0x7c41b083e30b5e)) (q (w 0x13c0f38099012e 0x177c0eb4017800a 0x8741d083250c4e 0x16bc41185b10bc6) (w 0x8da068c1fd0412 0x9c456a8219037a 0xf8c46f8a5901a2 0x16c2068c1f106c2))))))) (q (q (q (q (q (q (w 0x27c06088230a52 0x5c286800501a2 0x14c0128285080e 0x1abc01e867a802f) (w 0xf8c46f86b314b2 0x1ab4352804f06c2 0x14027801703e2 0x5c272871c802f)) (q (w 0x24431e403d8032 0x7c4293803d0a2a 0xf8c00c82310e2e 0x1428680170106) (w 0x240403a4005804a 0x7cc0028175004a 0x5d43794017800a 0x142018ad2807b))) (q (q (w 0x25c4139859a80eb 0x173c192885b0dfe 0x23c49981eb0126 0x7c40ba86fd05fa) (w 0x5c0f9803d0742 0x17403a80051012 0x16002801700ea 0x1200bc5bd13e9)) (q (w 0x14c40aa40058016 0x4643c3403d800a 0x2c0ba870300a6 0xcac0fc827e80bb) (w 0xcda03ac05d0a6e 0x41443e870300ba 0x20e0058735048a 0x2c43e805d02f5)))) (q (q (q (w 0xedc189809c8123 0x9541718217032a 0x6bc1a582a903f6 0x1d143718091036e) (w 0x914082887d00ba 0x20c1ee800b0e6a 0x9040fd405d8d2e 0x1743c34083838e)) (q (w 0xaa42b280d880bb 0x1044134821b039e 0x24e1a684a68123 0x2c204ec2e50a41) (w 0x51c08c40d1848a 0x1740248b3a81b3 0x1e1c02e805700ea 0x5e00b81ac80bb))) (q (q (w 0x21f203ac56d128d 0x49613081138016 0x55c02288eb0295 0xa607980290572) (w 0xbb20a5c11304b5 0xa4341414f838a 0x1b0408380128053 0x41e08982688027)) (q (w 0x6ba0aac113063d 0x44c0db41578226 0x61e089850882f7 0x14120c7c1130a15) (w 0x44c26441938226 0x6be08984c6832b 0x7620dbc1130a25 0x44c28a41bd8226))))) (q (q (q (q (w 0x75608984ca839f 0x2520ebc113049d 0x44c0af40958226 0x766089827482bf) (w 0x33a0f3c113065d 0x44c3ec40cf8226 0x7ce089861e83d7 0xa0a0fcc11304fd)) (q (w 0x44c143420d8226 0x35608980d4841f 0xafa109c113056d 0x44c16242158226) (w 0x86e08982c8842f 0xea112c11305b9 0x44c00d403b8226 0x1a608980688037))) (q (q (w 0x4e20fdc11303f5 0x44c01641398226 0x1c60898070805b 0x3aa06fc11301bd) (w 0x44c07c40eb8226 0x20e089808281f3 0xcda056c1130159 0x44c0f0422f8226)) (q (w 0x2f608980bc83c3 0x5a048c1130121 0x44c0c240178226 0x28e3db80a28227) (w 0x20cc04b800b0375 0xbca0c2c053009e 0x3cc078804b015e 0x1db40028788815f)))) (q (q (q (w 0x4b445441bb859e 0x1c8c1bd80d4825b 0x40608086028463 0x2a6a105c1370415) (w 0x52a11fc1d90886 0x1437a42418b06 0x10c2124c705014a 0x41c2ef8827085a)) (q (w 0x61e27181868497 0x56a0d3c1a70e45 0x213c394415b820a 0x1cba0adc02902b6) (w 0x171405181ad08be 0x52c08381550b06 0x1bb4260856d004a 0x11450d866306fa))) (q (q (w 0x124439841558ab2 0x65411084950902 0x160c30a85c50362 0x940a58095020e) (w 0xdf437684c10ada 0xcc01880410cc6 0x156450d81550d82 0xe6c1db820c8067)) (q (w 0x656122803a82ab 0x1ac2f183250d89 0x6b604f80c110d2 0x4d409881371659) (w 0x116428e82a50efe 0xbc40eb422188ae 0x4d40988137049b 0x212c1fe82210efe)))))) (q (q (q (q (q (w 0x245402b80428443 0x10e22b82ef08a6 0xc9402482d90cdd 0x170c3bf80570e9e) (w 0x1dc4021879103b2 0x4dc11082ab0836 0x115c22c851d026a 0x73457e424f9096)) (q (w 0x93c05289470382 0x10c3c8814b0b06 0x88446382ab0836 0x4d409881370e2a) (w 0x212c22b84590a3a 0x212c1fe824c8087 0x147414d86ab01fe 0x231c3bf845708b2))) (q (q (w 0x4dc09880430046 0x1f543b84023826a 0xc743dc874f1272 0x1dfc177845300c2) (w 0x8c0ec85c30dd2 0x1e5409a8131026e 0xde4483874e8087 0x1e4422187f9063a)) (q (w 0x1dfc17587950086 0x23ec42f89b50dd2 0x4c409b8023024a 0x1a3a011c373026a) (w 0x10e3bf81f907ba 0x1741b9807b0045 0x41434740238086 0x4c409b800b118e)))) (q (q (q (w 0x8e011877f026a 0x2c52380530231 0x4c409b877f0046 0x9141174023826a) (w 0x46439487850d1a 0x44c39440438016 0x46011801080c3 0x111a03dc0230839)) (q (w 0x8c27740ff8046 0x28601180a0820b 0x2fa092c0231275 0x8c58240bf8046) (w 0x4d601181f48263 0x772099c0230265 0x8c02341378046 0x11e09682468047))) (q (q (w 0x15440d284fb0f75 0x41c106815f0baa 0x5d43a0812d8e72 0xb7c17082db0dde) (w 0x4b20eec05d0016 0x17416f82e105b6 0x15d42c38202825b 0x13840a8814109d2)) (q (w 0x230c23387bb09b6 0x6942e985cf0bf6 0x6439c868507ae 0xb8416d8741025a) (w 0x6ac16f80030002 0x472000c05d03ba 0x51c06b81c90196 0x214022814c8007))))) (q (q (q (q (w 0x476026871a81af 0x6640e681c70951 0x240428058825b 0x3dc09c4141801a) (w 0x7e420280da828f 0xc3c0c940db83ae 0x5da0a6c46d08c2 0x47600c800b023a)) (q (w 0x204402981190e21 0x6600c800b004a 0x620a8c1a9129d 0x1cb437a4177838a) (w 0x5d437986ff02ee 0x240447381f10016 0x5d402e88df0dfa 0x3f437b41778016))) (q (q (w 0x114078865f01e6 0x7c437e86f305fa 0x24040bb86b91266 0x147a07ec00b02ea) (w 0x17341fe862d030e 0x3fc56e887b04ca 0x27c06482490dea 0x2b9c480824501fa)) (q (w 0xbf400c802506c2 0x1740f886fd0de6 0x3f60bb800b02ea 0x7c41b080c9029d) (w 0x240439640ff8032 0x3f437f80ff0dea 0x1bf437981f100ba 0x1bda07ec00b02ea)))) (q (q (q (w 0x5d407e80090232 0x1cb436640fd8016 0x72453a85e301fe 0x208c02e81f101da) (w 0x640e9804f0b5e 0x2232076c0fd00a6 0x99c13181bf0266 0x1411b8831040a)) (q (w 0x3244348a870662 0xd8402980ed01e2 0x3f402781d303e2 0x54c07140058032) (w 0x26400c80fd03a6 0xc942f140e3800a 0x16bc53a8331108e 0x314064886913d2))) (q (q (w 0x26402e80e3013e 0xd8407e81d3000a 0x1772002c01903e2 0x178c0d68325067e) (w 0x304062836110d2 0x14c0f882fd0032 0x32406288df14b2 0x1740f883610032)) (q (w 0x5d44d886f681c7 0x2c0128ae701ee 0x2c1eb8ae681db 0x1bd434e805d01da) (w 0x32404f817501c6 0x38e00580190166 0x38c00581750df9 0x30406285ae81db))))))))) (q (q (q (q (q (q (q (q (w 0x38c07680530032 0x38c55286f281c7 0x640ba80c50182 0x4643ae40e38016) (w 0x2c0ba86f300a6 0x7c4192807c81db 0xdf426a811c80fb 0x19cc151835f06e6)) (q (w 0x1f207bc0ed03e2 0x3b417e80f70886 0x11ac00b40f783e2 0x2c01281f103b6) (w 0x12541b981f6802f 0x5c08e84d109aa 0xbf43ba86690886 0x9607b81f101da))) (q (q (w 0x3de00c818514b5 0xf5c2fe85d5014d 0x5c33986570216 0x22ac1cc80f7023a) (w 0x7c41b082fd004a 0x14c08c804901da 0x6410c801102ca 0x4643c0800501c6)) (q (w 0x14c0b481b9023e 0x640c0817f02f2 0x11ac0c7401180ba 0x28fc2e6811d0c5a) (w 0x7c41b0824915ba 0x1bf407680050472 0x1bda00bc00b02ea 0x2c0ba81f1036a)))) (q (q (q (w 0xc744b1402581e6 0x21cc2e6822b014e 0x28fc38281270c5a 0x5c0788025023a) (w 0x5f4523816102ca 0x1740028ae70472 0x1bf417e80e30032 0x7c4076800b02ea)) (q (w 0x22b40a786f4802f 0x624221819f00fa 0x1740b483610dfe 0x4400581750062) (w 0x3b417e80e30032 0xf5c00b402583e2 0x2b9c07686fd004a 0x2c0ba80311266))) (q (q (w 0x1400c82190022 0x22cc002401181c6 0x4607180190022 0x290a00bc2710031) (w 0x6400280110452 0x374136402581c6 0x38c00c800b02ea 0x14008822902ba)) (q (w 0x67c09b4031804a 0x5c01882490fe6 0x38c0088229004a 0x640058175000a) (w 0x52a008c107000b 0xf540ab4017800a 0x9600281f88033 0xf22011c1510045))))) (q (q (q (q (w 0x1404a4031809a 0x1e143e580de80fb 0x2c1fb83fd014f 0x1fc06180950bca) (w 0x29206ec0050eaa 0x1e8410b8b1100ae 0x17406fc2270f4e 0x30c03f83fb063a)) (q (w 0x37610480dd000a 0xc600682090061 0x1402e80c301bd 0x89c1fd831d0062) (w 0x15c07540318186 0x1403f87f304e6 0x1fc005873280ff 0x1e4061804b1206))) (q (q (w 0x1e9c120894680ff 0x15b401c8005014a 0x1c6c02b80a5001a 0x12c005800500fe) (w 0x37413640318062 0x38404640398186 0x234c04082230782 0xe40068073007e)) (q (w 0x1f2c05e407f8186 0x19d4040c6950f0a 0x162046c0050632 0xc40068009009a) (w 0xc340418622809b 0x69420581c30476 0x6c412b801906ea 0x1e143e580a70e66)))) (q (q (q (w 0x12408680a50d2a 0x3cc04686b1009a 0x15fc03980f102d2 0x7642d085e50baa) (w 0x1e43b38095020e 0x1d54061807f0732 0x1401c82730062 0xddc311403981ba)) (q (w 0x64205840f0386 0x1ac43c280a7028a 0x1d5405281410106 0x3cc0f585e50062) (w 0x1c6c06785a110e2 0x2c39986950072 0x62026c0050ece 0x13402487850346))) (q (q (w 0xc443880f30ece 0xe438d80cf0bca 0x9140a340198d2a 0x2542d086b10063) (w 0xe6002800b0e66 0xe447580f30085 0x1a540048057014a 0x140404043800a)) (q (w 0x10c3aa80850cea 0x10c01c86948087 0x1ebc08788028073 0x82458f861303ae) (w 0x1c6c00c87770016 0x143e587850072 0xe600281b28033 0x75a021c0050361)))))) (q (q (q (q (q (w 0x14129404d800a 0x1e6002815e80b3 0x152203fc00503b1 0x42d440818002) (w 0x21600085b28107 0x292046c00503cd 0x142b94095800a 0x29e000813c814b)) (q (w 0x832061c0010db5 0x1406a40cf800a 0x37600282a081ab 0x8b206fc0050429) (w 0x1403440e1800a 0x38e00281fa80d3 0x22a076c0050469 0x1410f408b800a))) (q (q (w 0xb6002802c81ef 0x3aa038c00500e1 0x407c40eb800a 0x2b600280ac81f3) (w 0x78207ec005045d 0x140f240ff800a 0x2f600280bc820f 0x600080050121)) (q (w 0x44a048c0050145 0x1403040a3800a 0x42e002823080c3 0x8fa086c0050495) (w 0x140aa410f800a 0x1600280da8227 0x37a06bc00b01ad 0x72c02140db8382)))) (q (q (q (w 0x47e19489a8823b 0x37a093c5950e61 0x42000c2850002 0x137209bc2fd0316) (w 0x1ec105413d88ba 0x100c07b407b854e 0x1c44567801681ef 0x4c41e41458f06)) (q (w 0x252009c361015e 0x9ec39440498092 0x2be27280f7036e 0x1cca07bc1e90129) (w 0x77c04a40338066 0x52e0bc8094828f 0x64a0a7c08d15c9 0x70423488250f9e))) (q (q (w 0x54627284d3099e 0x1f34412880d0325 0x6dc32386430b4e 0x139413d8151092a) (w 0xdd420681bc82a3 0x37404d81b682a7 0x2141ec80f882ab 0x1b7a07cc1531002)) (q (w 0x1db2013c115004e 0x252403540ad815a 0x9cc06d406b8eda 0xeec03d851f026a) (w 0xdc037898105d2 0x2afc06940378836 0x1212037c2370276 0x24a03dc16d093e))))) (q (q (q (q (w 0xaf442481d50336 0x24e235823d0486 0x3f206dc2010101 0x2392049c2d10126) (w 0x84a08ac4ab0962 0x2a209ac1ff04fa 0x3600680c7067a 0x2f202cca7100b1)) (q (w 0x1a04330870b1666 0x39405e86a2818f 0x86a05ec67b0cb2 0xb405e8b2f0822) (w 0x2f60a18094805b 0x252072c1810129 0x6fc04a405380a6 0x54e0f180948287))) (q (q (w 0x2520abc17f0129 0x15c04a404f809e 0x5760dc809480af 0x2520afc1ab0bdd) (w 0x290404a4161942e 0x286050809482cb 0x2aa0b6c8210129 0x6ac49b40ab8356)) (q (w 0x5de0f7809482eb 0xf22043c1ab010d 0xcc404a41798356 0x5fe0cb809482fb) (w 0x25207ac1ab01e9 0x6ac07541338266 0x3fe0d580fe81d7 0x252048c1ab0121)))) (q (q (q (w 0xc04a40d981b2 0x5060d581408007 0x1c9a01bc0370129 0xf639b80e7007a) (w 0x198a04ac04b01d1 0x6ba036c06d0216 0xf4394410b839a 0x60602480e8807b)) (q (w 0x1aba0c2c117004d 0xd20c3c67301f6 0x124331403586b2 0x18402b872306f6) (w 0xaec04940618e52 0x2141ce84de8313 0x29c04084e903fe 0xe0c1c4816f02d6))) (q (q (w 0x57c033813f0086 0x1564048856d0cc6 0x1ccc39787270096 0x2c38386bf0e56) (w 0x185446f817506c2 0x168c00b858300fa 0x1a42040c05700f2 0x48424a801914c2)) (q (w 0x91447e8237091e 0xe409d823911be 0x2162c1804302d2 0x3fa033c067014d) (w 0x12c028856d010a 0x5c30a808100aa 0x17402b800b00fa 0x23f443286cc8103))))))) (q (q (q (q (q (q (w 0x2160478099012e 0x21402580550025 0x8400588df02ea 0x14402b80110baa) (w 0x1e7a009c05d0102 0x1e3c38c87a70312 0x160c0c2807d0c2a 0x2c0934021802e)) (q (w 0x1c5c03386bc8103 0x6444a381730e26 0x3fc07580210422 0x22c2b680430102) (w 0x4c005804b00a2 0x15402b80170b06 0x19e02580748043 0x5c2c187070e62))) (q (q (w 0x1d600580570026 0x1440c388eb0bc5 0x1a7a042c0f30096 0x198435e80fb11d6) (w 0x214025805100ce 0x8400b858301e6 0x1d400580570026 0x634394401380aa)) (q (w 0x16c01d40218016 0x8402b83611182 0x90c0e1809a80b7 0x209405280af01ba) (w 0x2ac3c4827b0162 0x11f4260800b11be 0x237c05540678d9e 0x46433582c30f12)))) (q (q (q (w 0x1f42d0805b0096 0x4e02b80130042 0x464025802b0289 0x15402b80130042) (w 0x4c00580948027 0x1394083868c8027 0x7ca02dc78904f6 0x14c00d407584e6)) (q (w 0x13c02985b4810b 0x9140c7408b8032 0x23e3e18a730d1a 0x1f4316800b0e52) (w 0x2143c2809181a6 0x68c022801a810b 0x26e00980d30146 0x1ca43c287f501f9))) (q (q (w 0x21600580850136 0x246022801b0121 0x21404dc00b01d1 0x2c0ad40918122) (w 0x6402281ec814f 0x21400587330112 0x57408a40198122 0x64009802311de)) (q (w 0x22608c8832810b 0x1ca2048c0530231 0x244005871100b6 0x1e24068868c80b7) (w 0x179411287110e52 0x2be009800b0b42 0x12446f808500b5 0x19cc1bd80a280b7))))) (q (q (q (q (w 0x7f403740858ea6 0xdc01886a880df 0x24438887290d1a 0x168400c800b01de) (w 0xc602d801300fa 0x7040a184950141 0xc9407181690906 0x1db43c18245005e)) (q (w 0x1d343c081630d1a 0xc402981190e52 0x1fc47c80190016 0x2972017c05b0026) (w 0x94030837302a2 0x640058a71018e 0x1182012c0d30026 0x1ec1a381130186))) (q (q (w 0x9ec05282fd0b36 0x1e043c481630f06 0x1c4436787290e9a 0x168400580d3004a) (w 0x23e42fd807d0c7a 0x16c017801300fe 0x8f409640258092 0xc60228118805f)) (q (w 0x2940e381c302a9 0x1e2405b827b09ca 0x2c38886cf0e52 0x18f42d080190982) (w 0x8e402c403780fa 0x2640fe801f046e 0xe6405d81190bea 0xff41fc83f7063a)))) (q (q (q (w 0xc4016821b016a 0x171441385a3006e 0x11f4055819d00f2 0x4c46f80190016) (w 0xbc107401f804a 0x14344f386a901da 0x2c39486cf0e22 0x22641d98082805b)) (q (w 0x9ec0e784db029a 0x1e2409a84e5016e 0x122418e8321005a 0x58c3c18a6b02e2) (w 0x1b3c394874d0f02 0x168400587110efa 0x17ec03e863d0c5a 0x1e42d1807f11f2))) (q (q (w 0x1254472402d8026 0x1cc44a3810f0382 0x2c383872f0102 0x1aba017c0130032) (w 0x1a8a01bc6730236 0x1ba024c6650236 0x9e409c82590472 0x47433886590886)) (q (w 0x168401b81710092 0x5c2aa858300fa 0xde009807f0bf6 0xd044f3802f018e) (w 0x160c08c80070132 0xb40188013002e 0x36a017c01901de 0xd439880f9023e)))))) (q (q (q (q (q (w 0x1cac39187370bf2 0x4c00587070d7e 0x31a01ac07f11f2 0x2d417640498026) (w 0x26401a8049006e 0xbc0038009002a 0x209c01680310232 0x4c005801f033a)) (q (w 0x18c3c1401f804a 0x1d343b6806702c6 0x6400587110e52 0x23e403e863d0b42) (w 0x2ba016c01300fe 0x1f446f80190156 0x69a00cc02d0062 0x1992017c0130016))) (q (q (w 0x2b7a01ac687032a 0x28c0178035029e 0xb4018801907a6 0x4c012801f01a6) (w 0x1b0408081648033 0x14c00588eb009e 0x7e00c80a701e6 0x9600c80d70135)) (q (w 0xa402280410171 0x504005802981d2 0x9400c801f0026 0x4c05380188027) (w 0x6614a801380ba 0x4a00fc2930025 0x334009402581ca 0xbe0658012805b)))) (q (q (q (w 0x4a018c0c90025 0x2cc0094035818a 0x1060608012806f 0x4a024c26b0025) (w 0x9b4009404f84de 0x18614d801280b7 0x4a031c2710025 0x55c00940678296)) (q (w 0x1ee104801280df 0x4a040c8690025 0x4140094083934a 0x28632e80128137) (w 0x4a052c16d0025 0x21c00940a7838a 0x2ae1038012810f 0x4a057cad50025))) (q (q (w 0x5f400940b182f2 0x2d60bf80128167 0x4a05bc12f0025 0x3d400940b9817e) (w 0x2fe11980128177 0x4a060c1230025 0x1cc00940c38266 0xe001801280e7)) (q (w 0x272009c3490025 0x18603089e70836 0x1e143d780010d61 0x636f87930e66) (w 0xd040a9815907f1 0x9400c80ef024a 0x37c036401980de 0x37c39481c101ee))))) (q (q (q (q (w 0x27606088ee80db 0xa060c1a10f11 0x9405a80c311be 0xabc029812a8007) (w 0x51c04d8049013a 0xc016802f014a 0x2c01281770172 0xd0405082ec8007)) (q (w 0x96077806f0032 0x58401280bf0285 0x2f411b40258006 0x1ec05b8247008e) (w 0xc033806f05da 0x59c3c4402d804a 0x50c06c81fd02c6 0x168c012802d00c6))) (q (q (w 0x1b2001c00300f2 0x4c41398019003e 0x54c04d806300b6 0x2c00181c1028e) (w 0x384351400380ba 0x2143b24005800a 0x7e20289348033 0x1ca43ae862d011d)) (q (w 0x22c00d807d0016 0x14c01880570006 0x1d2400f86a48007 0x33a00fc7650eb6) (w 0xe84046846109f6 0x1fc02e84430bf6 0x1e0417e876d0f06 0x1d3405980258eba)))) (q (q (q (w 0x60400180570122 0x18404140038016 0x2044c781d0805b 0x10401a8037013e) (w 0x5a4027402f9046 0x6840dd404784e6 0x15fc02140498f12 0x9c35f404380fe)) (q (w 0x42c3c94027822e 0x1e12027c44d089e 0x1f430a87810126 0x16c0b4807480a7) (w 0xb4088405780e6 0x4a450080c0805b 0x44000882705a2 0x208a000c89b007a))) (q (q (w 0x40c391403d80d2 0x18601b815a80b7 0xc07e801b0fe9 0x6c3c240678042) (w 0x11c021401b80ce 0xcc022856d01d6 0x6e001801b0012 0x1ca4073818301a9)) (q (w 0x165388004808f 0x143ae806b00a5 0x18542868027009e 0x1f400085df0b06) (w 0x27c0018011002e 0x6c0188037008e 0x1ddc401810c8003 0x1d543c986df0f0a)))))))) (q (q (q (q (w 0xdc018809f0002 0xd40208089002a 0x10404480550036 0xca000c01b006a) (w 0x18407988b50052 0x19408440018002 0x67c0888125015e 0x25c0a08073010e)) (q (w 0x22400980ab116a 0xb407840058006 0x19c409b8664802b 0x4f40c9401b8cce) (w 0x1d443a481fd07a6 0xb6401c805700be 0x168c02d801b0396 0x1e42e285830c5a))) (q (q (w 0x54008801700fa 0x26402280a9063a 0xc00680050012 0x237c01140098002) (w 0x444138225002b 0x40048119008a 0x400680048013 0x19ac3fa803a800b)) (q (w 0x1ca40018005008a 0x91402c40058012 0x1400a87890d1a 0x1600080090e52) (w 0x2605d80a705d9 0x1d32006c0050006 0x199a00bc119004a 0xdec3388669043a)))) (q (q (q (w 0x1e42d181490032 0x168c0a4800f004a 0x7f400880790b8a 0x5c00380450162) (w 0x16002800d0006 0x10c08c802b0041 0x4c025806302d2 0x154002800300a2)) (q (w 0x29c40264005800a 0x400a889b0092 0x60028031006e 0xc40208035005d) (w 0x7c0348314800f 0x209c2ef80ad02f6 0x114038400d8022 0x177c00f80a3086a))) (q (q (w 0x1ac3ae400f8022 0x1c006800f0f06 0x27c00080110bbe 0x60028031006e) (w 0x154040898f0079 0xc401b80410002 0x6002809f006a 0x239c03b803f00c5)) (q (w 0x3cc078801d11be 0x22d401440058002 0xc0028009034e 0x4030800101e6) (w 0x1740058001012a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h97 h111 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1254,Z2331,Z3801⟩,⟨Z455,Z1513,Z2710,(R Z3924 u76 76)⟩,⟨Z794,Z1765,(R u60 Z3088 60),Z4030⟩,⟨Z1064,Z2026,Z3542,(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u82 Z1329 82),(R Z2377 u112 112),Z3835⟩,⟨Z624,Z1540,Z2767,Z3946⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R (R Z3227 u125 125) u128 128),Z4065⟩,⟨(R u82 Z1109 82),Z2076,Z3614,(R Z4154 u115 115)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1411,Z2461,Z3875⟩,⟨(R u79 Z656 79),Z1629,Z2859,Z3988⟩,⟨(R Z938 u27 27),(R Z1901 u97 97),Z3317,(R Z4091 u115 115)⟩,⟨Z1182,(R u98 Z2161 98),Z3683,Z1182⟩⟩,⟨⟨(R u71 Z382 71),Z1478,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),(R (R Z2938 u59 59) u61 61),Z4010⟩,⟨(R u82 Z1007 82),Z1958,Z3445,(R Z4117 u107 107)⟩,⟨Z1213,(R (R (R (R Z2274 u76 76) u107 107) u112 112) u124 124),Z3741,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1273 91),Z2341,Z3808⟩,⟨(R (R Z506 u66 66) u76 76),Z1520,(R (R Z2726 u55 55) u61 61),(R (R Z3929 u76 76) u107 107)⟩,⟨(R u79 Z805 79),(R (R (R Z1798 u97 97) u107 107) u115 115),(R u60 (R Z3094 u59 59) 60),Z4051⟩,⟨Z1072,Z2030,Z3559,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u91 Z1369 91),(R u63 Z2385 63),Z3848⟩,⟨Z628,Z1546,Z2779,(R Z3952 u112 112)⟩,⟨(R u82 Z902 82),Z1868,(R u63 Z3246 63),(R Z4070 u112 112)⟩,⟨(R u82 Z1120 82),Z2089,Z3620,(R Z4159 u121 121)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R Z1415 u27 27),Z2541,Z3880⟩,⟨(R u79 Z660 79),Z1644,(R Z2883 u55 55),(R Z3996 u107 107)⟩,⟨(R Z966 u115 115),(R u34 Z1911 34),Z3327,(R Z4103 u107 107)⟩,⟨Z1188,Z2181,Z3703,Z1188⟩⟩,⟨⟨(R u1 Z417 1),(R Z1494 u95 95),Z2647,Z3908⟩,⟨Z722,(R u98 Z1736 98),(R u60 Z2969 60),Z4016⟩,⟨Z1023,(R (R Z1984 u7 7) u55 55),Z3488,(R (R Z4121 u107 107) u121 121)⟩,⟨Z1218,(R Z2299 u61 61),Z3760,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1299 18),Z2345,Z3817⟩,⟨Z516,Z1530,(R (R Z2750 u119 119) u125 125),(R (R Z3934 u76 76) u115 115)⟩,⟨(R (R Z829 u76 76) u112 112),(R u34 Z1810 34),(R Z3198 u61 61),(R Z4056 u112 112)⟩,⟨(R u18 Z1081 18),(R Z2059 u112 112),Z3589,Z4144⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u123 (R u91 Z1377 91) 123),(R u63 Z2396 63),Z3860⟩,⟨(R u79 Z646 79),(R u63 Z1557 63),Z2787,Z3957⟩,⟨(R u82 Z909 82),Z1880,(R u63 Z3267 63),Z4074⟩,⟨(R (R Z1153 u7 7) u55 55),Z2117,Z3639,(R Z4166 u121 121)⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1447,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z671,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z4000 u112 112)⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z3335,(R Z4108 u115 115)⟩,⟨Z1197,(R Z2196 u59 59),Z3719,Z1197⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R u60 Z2664 60),(R Z3912 u115 115)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1742 98),Z3010,Z4022⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z3495,Z4126⟩,⟨Z1225,Z2320,Z3764,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1316 82),Z2363,Z3829⟩,⟨(R u91 (R u79 Z555 79) 91),Z1535,Z2756,(R Z3939 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z3223,Z4060⟩,⟨(R u18 Z1089 18),Z2064,Z3595,(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2457,Z3866⟩,⟨Z651,Z1606,Z2794,Z3982⟩,⟨(R u82 (R Z916 u66 66) 82),Z1893,(R u63 (R u60 Z3271 60) 63),(R Z4081 u107 107)⟩,⟨(R u71 Z1158 71),(R u98 Z2148 98),Z3661,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z349 71),(R Z1469 u61 61),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z695,(R Z1658 u128 128),Z2920,(R Z4005 u115 115)⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),Z3392,Z4113⟩,⟨Z1201,(R u60 Z2235 60),Z3735,Z1201⟩⟩,⟨⟨(R u65 Z447 65),Z1503,(R (R Z2695 u115 115) u124 124),Z3917⟩,⟨Z790,Z1752,(R u60 Z3083 60),Z4026⟩,⟨Z1051,Z2019,Z3536,(R Z4130 u121 121)⟩,⟨Z1231,(R (R Z2326 u111 111) u125 125),Z3787,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1256 u27 27),Z2332,Z3803⟩,⟨Z460,Z1515,(R (R Z2721 u55 55) u61 61),(R Z3925 u76 76)⟩,⟨Z795,Z1766,(R u60 Z3091 60),(R Z4031 u121 121)⟩,⟨Z1065,Z2027,Z3543,(R Z4136 u112 112)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u82 Z1331 82),(R Z2378 u112 112),Z3837⟩,⟨Z625,Z1541,Z2768,Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),Z1856,(R Z3228 u125 125),Z4067⟩,⟨(R u82 Z1113 82),Z2080,Z3616,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u60 Z1412 60),Z2499,Z3876⟩,⟨(R u79 Z657 79),Z1630,Z2871,Z3991⟩,⟨(R u91 Z948 91),(R Z1903 u97 97),Z3318,Z4095⟩,⟨Z1184,(R u98 Z2163 98),Z3684,Z1184⟩⟩,⟨⟨(R u71 Z387 71),Z1479,(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨Z718,(R u34 Z1719 34),Z2965,(R Z4011 u121 121)⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z3451,(R (R Z4118 u107 107) u115 115)⟩,⟨Z1215,Z2276,Z3756,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1286 u121 121),Z2342,Z3809⟩,⟨(R (R Z509 u66 66) u76 76),Z1527,Z2736,(R Z3930 u76 76)⟩,⟨(R u79 Z806 79),Z1799,(R u60 (R Z3096 u59 59) 60),Z4053⟩,⟨Z1074,Z2031,Z3560,(R Z4141 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u91 Z1370 91),(R u63 Z2388 63),Z3854⟩,⟨Z638,Z1547,Z2781,Z3954⟩,⟨(R u82 Z903 82),Z1872,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4071⟩,⟨Z1129,Z2097,Z3632,Z4161⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u91 Z1421 91),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z663,Z1646,(R Z2884 u55 55),Z3997⟩,⟨Z970,(R u34 Z1916 34),Z3328,Z4104⟩,⟨Z1190,(R Z2191 u59 59),Z3704,Z1190⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R u60 Z2652 60),(R Z3909 u112 112)⟩,⟨(R u79 Z751 79),(R u98 Z1737 98),(R u60 Z2977 60),Z4018⟩,⟨Z1025,(R u71 Z1988 71),Z3489,(R Z4123 u107 107)⟩,⟨Z1222,(R Z2300 u61 61),Z3761,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1302 18),Z2348,Z3823⟩,⟨Z521,Z1532,(R (R Z2752 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨Z830,(R u34 Z1811 34),(R Z3199 u61 61),Z4057⟩,⟨(R u18 Z1083 18),(R Z2061 u112 112),Z3591,Z4145⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u123 (R u91 Z1382 91) 123),(R u63 Z2399 63),Z3861⟩,⟨(R u79 Z647 79),(R u63 Z1562 63),Z2788,(R Z3958 u121 121)⟩,⟨(R u82 Z910 82),Z1881,(R u63 Z3268 63),Z4075⟩,⟨(R (R Z1154 u7 7) u55 55),(R u34 Z2122 34),Z3641,(R (R Z1154 u7 7) u55 55)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1452,(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨Z692,(R (R Z1655 u95 95) u128 128),(R (R Z2909 u119 119) u128 128),Z4002⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),Z3337,Z4109⟩,⟨Z1198,(R u60 Z2229 60),Z3721,Z1198⟩⟩,⟨⟨(R u65 Z441 65),Z1500,(R u60 Z2665 60),Z3913⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3013 u121 121) u124 124),(R Z4023 u107 107)⟩,⟨Z1039,Z2011,Z3496,(R Z4127 u115 115)⟩,⟨Z1226,(R (R Z2323 u111 111) u125 125),Z3774,Z1226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u82 Z1319 82),Z2365,Z3830⟩,⟨Z573,Z1536,Z2757,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,(R (R Z3224 u125 125) u128 128),Z4061⟩,⟨(R u18 Z1094 18),Z2067,Z3596,Z4151⟩⟩,⟨⟨Z249,Z1406,Z2458,Z3868⟩,⟨Z652,Z1607,Z2802,Z3985⟩,⟨Z917,Z1894,(R u63 Z3272 63),Z4083⟩,⟨(R u71 Z1161 71),(R u98 Z2151 98),Z3670,(R u71 Z1161 71)⟩⟩,⟨⟨(R Z375 u7 7),(R Z1470 u61 61),Z2597,Z3898⟩,⟨Z697,(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z3393,(R Z4114 u107 107)⟩,⟨Z1202,(R u60 Z2240 60),Z3737,Z1202⟩⟩,⟨⟨(R u65 Z449 65),Z1504,(R (R Z2697 u115 115) u124 124),(R Z3918 u76 76)⟩,⟨Z791,Z1754,(R u60 Z3085 60),Z4027⟩,⟨Z1053,Z2020,Z3538,Z4132⟩,⟨Z1234,(R (R Z2328 u111 111) u125 125),Z3789,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u91 Z1262 91),Z2333,Z3805⟩,⟨Z471,Z1516,(R (R Z2722 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨Z796,Z1769,(R u60 (R Z3092 u59 59) 60),Z4033⟩,⟨Z1069,Z2028,Z3553,(R Z4137 u112 112)⟩⟩,⟨⟨Z194,(R u82 Z1332 82),(R Z2379 u112 112),Z3839⟩,⟨Z626,Z1542,Z2776,(R Z3950 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u63 Z3235 63),(R Z4068 u107 107)⟩,⟨(R u82 Z1114 82),Z2083,Z3618,(R Z4157 u115 115)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u60 Z1413 60),Z2511,Z3878⟩,⟨(R u79 Z658 79),Z1631,(R Z2880 u55 55),Z3994⟩,⟨(R u91 Z951 91),(R u34 Z1906 34),Z3321,(R Z4097 u121 121)⟩,⟨Z1185,Z2166,Z3686,Z1185⟩⟩,⟨⟨(R u71 Z388 71),Z1481,(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R u60 Z2966 60),(R Z4012 u121 121)⟩,⟨(R u82 Z1011 82),(R (R Z1982 u7 7) u55 55),Z3456,(R Z4119 u107 107)⟩,⟨Z1216,Z2285,Z3758,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1290 18),Z2343,Z3813⟩,⟨(R (R Z511 u66 66) u76 76),Z1528,(R (R Z2747 u119 119) u125 125),(R (R Z3931 u76 76) u112 112)⟩,⟨(R u79 Z811 79),(R u34 Z1800 34),Z3177,(R Z4054 u107 107)⟩,⟨Z1075,Z2040,Z3561,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),(R u123 (R u91 Z1371 91) 123),(R u63 Z2390 63),Z3858⟩,⟨(R Z639 u15 15),Z1551,Z2782,(R Z3955 u115 115)⟩,⟨(R u82 Z906 82),Z1874,(R u63 (R u60 Z3265 60) 63),Z4072⟩,⟨(R Z1151 u55 55),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3633,(R Z4162 u121 121)⟩⟩,⟨⟨(R u71 Z336 71),(R u91 Z1425 91),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z664,Z1649,Z2901,Z3998⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3331,(R Z4105 u112 112)⟩,⟨Z1191,(R Z2193 u59 59),Z3716,Z1191⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u60 Z2655 60),Z3910⟩,⟨(R u79 (R u71 Z752 71) 79),(R u98 Z1739 98),(R u60 Z2978 60),Z4019⟩,⟨Z1032,(R u71 Z1991 71),Z3491,(R Z4124 u112 112)⟩,⟨Z1223,(R Z2302 u61 61),Z3762,Z1223⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),Z2349,Z3826⟩,⟨(R (R Z533 u15 15) u27 27),Z1533,Z2753,(R Z3936 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R Z3200 u61 61),Z4058⟩,⟨(R u18 Z1087 18),(R Z2062 u112 112),Z3593,Z4146⟩⟩,⟨⟨(R u65 Z237 65),(R u123 (R u91 Z1383 91) 123),Z2446,Z3862⟩,⟨(R u79 Z648 79),(R u63 Z1568 63),Z2789,Z3960⟩,⟨(R u82 Z912 82),Z1886,(R u63 (R u60 Z3269 60) 63),(R Z4076 u121 121)⟩,⟨(R (R Z1155 u7 7) u55 55),(R u34 Z2132 34),Z3642,(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1458,(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨Z693,(R (R Z1656 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),Z4003⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3339,Z4110⟩,⟨Z1199,Z2230,Z3722,Z1199⟩⟩,⟨⟨(R u65 Z443 65),Z1501,Z2670,Z3914⟩,⟨Z788,Z1746,(R (R Z3015 u121 121) u124 124),Z4024⟩,⟨Z1043,Z2013,Z3500,Z4128⟩,⟨Z1227,(R Z2324 u111 111),Z3784,Z1227⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u82 Z1323 82),Z2374,Z3831⟩,⟨Z579,Z1538,Z2761,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z3225 u125 125) u128 128),(R Z4062 u121 121)⟩,⟨(R u82 Z1103 82),Z2070,Z3606,Z4152⟩⟩,⟨⟨Z261,(R u60 Z1407 60),Z2459,Z3873⟩,⟨Z653,Z1617,Z2804,Z3986⟩,⟨Z924,Z1898,(R u63 Z3273 63),(R Z4085 u112 112)⟩,⟨(R u71 Z1167 71),(R u98 Z2152 98),Z3680,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z377 u7 7),(R Z1471 u61 61),Z2598,Z3899⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R (R Z2934 u59 59) u61 61),Z4008⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3399,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1210,(R u60 Z2242 60),Z3738,Z1210⟩⟩,⟨⟨(R u65 Z450 65),Z1507,Z2700,(R Z3921 u76 76)⟩,⟨Z792,Z1763,(R u60 Z3086 60),(R Z4028 u115 115)⟩,⟨Z1058,Z2021,Z3539,(R Z4133 u112 112)⟩,⟨Z1235,Z2329,Z3791,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1264 91),Z2339,Z3806⟩,⟨Z491,Z1519,(R (R Z2724 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨Z797,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u60 (R Z3093 u59 59) 60),Z4050⟩,⟨Z1070,Z2029,Z3555,(R (R Z4138 u112 112) u121 121)⟩⟩,⟨⟨(R u1 Z212 1),Z1337,(R Z2381 u112 112),Z3840⟩,⟨Z627,Z1545,Z2778,Z3951⟩,⟨(R u82 Z901 82),Z1867,(R u63 Z3236 63),Z4069⟩,⟨(R u82 Z1115 82),Z2086,Z3619,Z4158⟩⟩,⟨⟨(R u71 Z332 71),(R u60 Z1414 60),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3879⟩,⟨(R u79 Z659 79),Z1632,(R Z2881 u55 55),(R Z3995 u107 107)⟩,⟨(R u91 Z960 91),(R u34 Z1910 34),Z3325,Z4101⟩,⟨Z1187,Z2171,Z3697,Z1187⟩⟩,⟨⟨Z406,Z1490,(R (R Z2620 u55 55) u59 59),(R Z3907 u107 107)⟩,⟨Z721,(R u98 Z1735 98),(R u60 Z2968 60),Z4015⟩,⟨Z1021,(R (R Z1983 u7 7) u55 55),Z3458,(R Z4120 u107 107)⟩,⟨Z1217,(R Z2297 u61 61),Z3759,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1297 18),Z2344,Z3816⟩,⟨Z512,Z1529,(R (R Z2748 u119 119) u125 125),(R Z3933 u76 76)⟩,⟨Z817,(R u34 Z1801 34),Z3194,Z4055⟩,⟨Z1076,Z2043,Z3582,Z4143⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u123 (R u91 Z1376 91) 123),(R u63 Z2394 63),Z3859⟩,⟨(R u79 Z645 79),Z1552,Z2783,Z3956⟩,⟨(R u82 Z907 82),Z1875,(R u63 Z3266 63),(R Z4073 u115 115)⟩,⟨(R (R Z1152 u7 7) u55 55),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3637,Z4164⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R (R Z1446 u76 76) u124 124),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z669,(R Z1653 u95 95),(R (R Z2906 u119 119) u128 128),(R Z3999 u112 112)⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),Z3333,Z4107⟩,⟨Z1192,(R Z2195 u59 59),Z3718,Z1192⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u60 Z2656 60),Z3911⟩,⟨(R u79 (R u71 Z755 71) 79),(R u98 Z1740 98),Z2990,Z4020⟩,⟨Z1037,(R u71 Z1997 71),Z3493,Z4125⟩,⟨Z1224,Z2311,Z3763,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2361,Z3828⟩,⟨(R u91 (R u79 Z550 79) 91),Z1534,Z2755,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R Z3201 u61 61),(R Z4059 u115 115)⟩,⟨(R u18 Z1088 18),(R Z2063 u112 112),Z3594,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u91 Z1388 91) u95 95),Z2456,Z3863⟩,⟨Z650,(R (R Z1574 u15 15) u27 27),Z2793,Z3981⟩,⟨(R u82 Z914 82),Z1892,(R u63 (R u60 Z3270 60) 63),Z4078⟩,⟨Z1156,(R u34 Z2134 34),Z3651,Z1156⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1464,(R u98 (R u82 Z2586 82) 98),(R Z3895 u76 76)⟩,⟨Z694,(R (R Z1657 u95 95) u128 128),(R Z2911 u128 128),Z4004⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3341,(R Z4111 u121 121)⟩,⟨Z1200,(R u60 Z2233 60),Z3733,Z1200⟩⟩,⟨⟨(R u65 Z446 65),Z1502,Z2692,(R Z3915 u121 121)⟩,⟨Z789,Z1751,(R u60 Z3082 60),(R Z4025 u112 112)⟩,⟨Z1044,Z2016,Z3517,Z4129⟩,⟨Z1228,(R (R Z2325 u111 111) u125 125),Z3786,Z1228⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u82 Z1325 82),Z2375,Z3833⟩,⟨Z618,Z1539,Z2762,Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R (R Z3226 u125 125) u128 128),Z4064⟩,⟨(R u82 Z1107 82),Z2074,Z3613,(R Z4153 u115 115)⟩⟩,⟨⟨Z262,(R u60 Z1410 60),Z2460,Z3874⟩,⟨Z654,Z1618,Z2805,Z3987⟩,⟨Z936,(R Z1900 u97 97),(R u63 Z3274 63),Z4088⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3682,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z378 u7 7),(R Z1473 u61 61),Z2604,Z3900⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),(R (R Z2935 u59 59) u61 61),Z4009⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z3422,(R Z4116 u107 107)⟩,⟨Z1212,(R (R (R (R Z2272 u76 76) u107 107) u112 112) u124 124),Z3739,Z1212⟩⟩,⟨⟨(R u65 Z452 65),Z1510,Z2706,(R Z3922 u76 76)⟩,⟨Z793,Z1764,(R u60 Z3087 60),Z4029⟩,⟨Z1063,Z2025,Z3540,(R Z4134 u112 112)⟩,⟨Z1242,Z2330,Z3794,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
