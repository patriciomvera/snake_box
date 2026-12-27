import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456051843126) (lf 90119) (lf 90119)) (lf 4094009357) (lf 114363102445710) (lf 8658034753)) (node (node (lf 9961593089371192508422) (lf 16108003440) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3506497)) (node (lf 12282159239) (lf 3422904347) (lf 63229100089443) (lf 3506545)) (node (lf 1417385) (lf 127008023044231) (lf 70926084186217) (lf 100066027552796))) (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 132505178595529) (lf 3326221)) (node (lf 7600842263877932630150) (lf 12685090997) (lf 48934106505241) (lf 3490127)) (node (lf 6107127819) (lf 12953559197) (lf 1612345848116297798) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 132506990543024) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 3162407)) (node (lf 5570256915) (lf 101167352135830) (lf 12765570287955625001034) (lf 3490139)) (node (lf 990895282651873420) (lf 12953551024) (lf 66528037642313) (lf 105562780467216)) (node (lf 7046766631) (lf 5436448843) (lf 16712114357) (lf 15435874339))) (node (node (node (lf 7453250302387237781643) (lf 868442) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607917) (lf 14832804051) (lf 3522871)) (node (lf 98966516703378) (lf 66524816023577) (lf 6510338127) (lf 3211625)) (node (lf 53330676293657) (lf 56630151028807) (lf 58830516477995) (lf 12885426200)) (node (lf 3154485291) (lf 15906480269) (lf 136905574121688) (lf 11677728814)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 53331750412361) (lf 3162371)) (node (node (lf 96216999387271) (lf 16644874360) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 118211661586583) (lf 3195205)) (node (lf 963870385950048390) (lf 172626681348122) (lf 15302680738) (lf 3473779)) (node (lf 1876141) (lf 1646665) (lf 62129454063665) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 1876035) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 132505178546321) (lf 3277079)) (node (lf 97316511015053) (lf 16443154581) (lf 66526963769417) (lf 3293523)) (node (lf 85772310036618) (lf 35738222010417) (lf 128108608413863) (lf 3359103)) (node (lf 100616656707719) (lf 15638012041) (lf 64329148555315) (lf 1335363))) (node (node (node (lf 5033517067) (lf 14362083414) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 117661972979858) (lf 3359023)) (node (lf 14161191059) (lf 35737953558581) (lf 1810525) (lf 3375457)) (node (lf 1261718) (lf 680003) (lf 108807751488355205353373736) (lf 9664462864)) (node (lf 11879653543) (lf 7315529805) (lf 66528306077785) (lf 16107044899))) (node (node (node (lf 95117487743115) (lf 827488) (lf 95117487743115) (lf 95117487743115)) (lf 132503030800529) (lf 16443449557) (lf 3359035)) (node (lf 30238247673875) (lf 136901614297269) (lf 53332555800657) (lf 3441003)) (node (lf 352291) (lf 56630151012359) (lf 1630361895557480490) (lf 737304)) (node (lf 7181000715) (lf 44535523139599) (lf 2007277) (lf 11677810734)))) (node (node (node (node (lf 1335443) (lf 12885639232) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 62127843434513) (lf 3326211)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 4094107701) (lf 118761685827734) (lf 3342661)) (node (lf 48932092846089) (lf 4362575901) (lf 893029) (lf 3228021)) (node (lf 30239724216359) (lf 5973352521) (lf 13577380161132188794928) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 50033618231379) (lf 3162395)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 136903762043093) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 11806208974138999439392) (lf 127558852591782) (lf 3473791)) (node (lf 127005338427527) (lf 58829979623499) (lf 1666395641519685682) (lf 14362632278))) (node (node (node (lf 11476770955) (lf 14362165334) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 5973385299) (lf 3506479)) (node (lf 12013756563) (lf 66524816023607) (lf 51133398229021) (lf 3539297)) (node (lf 18143888220177) (lf 1745097) (lf 136904835915977) (lf 131951059927056)) (node (lf 12416589993) (lf 14027432139) (lf 66527500640313) (lf 16643981347))) (node (node (node (lf 112711552966797) (lf 16107044960) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827363070096) (lf 9003002018649834406036) (lf 3506491)) (node (lf 47832447000599) (lf 136902151184565) (lf 53332287299617) (lf 3178861)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 13429720636300764741676) (lf 15435874328)) (node (lf 94569476931722) (lf 12322848423588720590862) (lf 1941693) (lf 105565330604086)))) (node (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 53331750363153) (lf 3514795)) (node (node (lf 11745222791) (lf 16107061360) (lf 11745222791) (lf 11745222791)) (lf 12416622771) (lf 48934106603545) (lf 3359055)) (node (lf 1946378259) (lf 106115557138589) (lf 1941733) (lf 3252619)) (node (lf 56628540203047) (lf 14027399367) (lf 132507057660081) (lf 10469916700))) (node (node (node (lf 92918464454791) (lf 13825253454) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622125) (lf 63228026216531) (lf 3227941)) (node (lf 1812127763) (lf 1396146124410372118) (lf 51133398278219) (lf 3359067)) (node (lf 121506572230797) (lf 11806492703664302850080) (lf 62129454243913) (lf 85771570872336)) (node (lf 8486322021408760414342) (lf 58829979607051) (lf 66528306159669) (lf 1335392))) (node (node (node (lf 13624270987) (lf 786522) (lf 13624270987) (lf 13624270987)) (lf 106114751783057) (lf 7852466261) (lf 3408183)) (node (lf 1220629) (lf 35737953542169) (lf 14832803997) (lf 3408231)) (node (lf 53328528777233) (lf 1876181) (lf 8855486620552901755048) (lf 286744)) (node (lf 15637881001) (lf 14832771277) (lf 13872528070709319761976) (lf 11677491246))) (node (node (node (lf 43433863553039) (lf 15436914790) (lf 43433863553039) (lf 43433863553039)) (lf 63225475784723) (lf 48934106488855) (lf 3350935)) (node (lf 10256777027746147745798) (lf 1116998273120764072) (lf 106390194929471084095471648) (lf 3285391)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 132507057627309) (lf 16643981336)) (node (lf 7315234859) (lf 113813078204559) (lf 1056863) (lf 12214550582))))) (node (node (node (node (node (lf 155655) (lf 12214681654) (lf 155655) (lf 155655)) (lf 7315365933) (lf 113813011087502) (lf 8657969249)) (node (node (lf 9731956875) (lf 933989) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 12617996332616565440534) (lf 3522881)) (node (lf 14429642887) (lf 172627352502314) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 1482921) (lf 963883583378350214) (lf 62129722695761) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417126) (lf 114912858284177) (lf 3326223)) (node (lf 1187857) (lf 12416622741) (lf 66526426882073) (lf 3539279)) (node (lf 10404368996933625331722) (lf 12685058205) (lf 1612345848116297766) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 132506722107568) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 13825359950) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 3211559)) (node (lf 10134659219) (lf 101167352037526) (lf 12765570287955625000986) (lf 3539291)) (node (lf 8117414155484147122316) (lf 12953518256) (lf 66528037642281) (lf 113259361976336)) (node (lf 3825606697) (lf 6241755211) (lf 16443416757) (lf 15436374118))) (node (node (node (lf 15944059559947) (lf 16107044954) (lf 15944059559947) (lf 15944059559947)) (lf 132503030833297) (lf 16443416787) (lf 3211577)) (node (lf 116558702747794) (lf 94300641405253634983526424) (lf 6376087639) (lf 3309929)) (node (lf 53330676293649) (lf 56630687899719) (lf 1630362445917470794) (lf 548888)) (node (lf 7181017131) (lf 8707854109071898132620) (lf 136905574121656) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 44535523123217) (lf 3187075)) (node (node (lf 113809185431687) (lf 15435907174) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 118761685926086) (lf 3227973)) (node (lf 48930482233367) (lf 1548349) (lf 1876069) (lf 3506547)) (node (lf 1876149) (lf 5436416071) (lf 13577380161132188991568) (lf 10469720092))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 97318524477583) (lf 941365585509941392) (lf 3293463)) (node (lf 114910844559501) (lf 9002857885867424759956) (lf 53332287234073) (lf 3359063)) (node (lf 1286173) (lf 35738222010401) (lf 127558852821190) (lf 3383707)) (node (lf 127005875314855) (lf 1663051) (lf 64329148424243) (lf 13825064995))) (node (node (node (lf 80396297311661228071944203) (lf 14362124374) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 62126769446929) (lf 14228807826) (lf 3408175)) (node (lf 10403111059) (lf 31339772813337) (lf 53332555817045) (lf 3440993)) (node (lf 1261710) (lf 811075) (lf 136905372803303) (lf 15369109520)) (node (lf 12416524455) (lf 5436448781) (lf 66528306077753) (lf 16107462768))) (node (node (node (lf 95118293049483) (lf 1876064) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607889) (lf 14564368533) (lf 3391803)) (node (lf 47830433718291) (lf 106115288719529) (lf 53332555800609) (lf 3457387)) (node (lf 417827) (lf 56630687883271) (lf 1941613) (lf 786456)) (node (lf 90068884478223274941366282) (lf 44535523106831) (lf 2007261) (lf 131953073193006)))) (node (node (node (node (lf 89070240874630) (lf 12885688384) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 62128917192781) (lf 3350935)) (node (node (lf 11745222795) (lf 16107044970) (lf 11745222795) (lf 11745222795)) (lf 3825639445) (lf 118211594469526) (lf 3162439)) (node (lf 84628054144109948558278664) (lf 4094074909) (lf 958565) (lf 3277173)) (node (lf 56628003282983) (lf 7047094345) (lf 13577380161131920359472) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 117661569302606) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 63227757764691) (lf 3490077)) (node (lf 936845489248256140) (lf 1396146674501828646) (lf 136903762043081) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 11806492703664571351088) (lf 127008761233574) (lf 3506559)) (node (lf 127005875298439) (lf 58829979639883) (lf 1666395090623021106) (lf 737315))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 106114751783081) (lf 6241820755) (lf 3522863)) (node (lf 14161240211) (lf 31339772715033) (lf 53332555767837) (lf 3162467)) (node (lf 35736342732825) (lf 1876169) (lf 136904835915945) (lf 9664610320)) (node (lf 11879653513) (lf 14832738507) (lf 13872528070710125199448) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 933984) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 1761367) (lf 3522875)) (node (lf 47832446984211) (lf 136902151184553) (lf 106390194929471084095537232) (lf 3244397)) (node (lf 1466531) (lf 118211393167559) (lf 13429734148748914294828) (lf 868376)) (node (lf 1417261) (lf 12322848423038629232654) (lf 1810621) (lf 12214362166)))) (node (node (node (node (lf 4764852231) (lf 12885770304) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 62128917192721) (lf 3547567)) (node (node (lf 13892706439) (lf 136355548954736) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 53332287348809) (lf 3408207)) (node (lf 1946378251) (lf 12953559221) (lf 2007269) (lf 3375481)) (node (lf 56628003266567) (lf 14564270279) (lf 132506789224625) (lf 136349911810076))) (node (node (node (lf 109962438189190) (lf 15369617486) (lf 109962438189190) (lf 109962438189190)) (lf 26941189365777) (lf 50033618214931) (lf 3260709)) (node (lf 3422740499) (lf 101717107859607) (lf 51133398278171) (lf 3391835)) (node (lf 846763051944411276) (lf 106115557171377) (lf 62129454243881) (lf 10939924496)) (node (lf 1384489) (lf 113813212455051) (lf 13724904574675183108148) (lf 1876003))) (node (node (node (lf 11476885643) (lf 827482) (lf 11476885643) (lf 11476885643)) (lf 132504104607919) (lf 5973385237) (lf 3424567)) (node (lf 99516339626131) (lf 66524816023605) (lf 14832738461) (lf 3424615)) (node (lf 53330676293661) (lf 125358554317000) (lf 9150634525732254580904) (lf 1335320)) (node (lf 15637749897) (lf 15906513101) (lf 136905641238745) (lf 113261375242286))) (node (node (node (lf 43433863536651) (lf 868453) (lf 43433863536651) (lf 43433863536651)) (lf 3691405331) (lf 47834326425623) (lf 3375425)) (node (lf 12282159251) (lf 4094058539) (lf 106390194929471083827036192) (lf 3375473)) (node (lf 1384611) (lf 127008023109831) (lf 15906480301) (lf 10469269532)) (node (lf 4094042157) (lf 114363102478534) (lf 25636634718) (lf 12214599734))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 1712209) (lf 8657969217)) (node (node (lf 96216999387275) (lf 1876082) (lf 96216999387275) (lf 96216999387275)) (lf 98968060313746) (lf 119311441748119) (lf 3547567)) (node (lf 14429905047) (lf 172627352502298) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 1876137) (lf 1035941177416278150) (lf 62129722695729) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 737347) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417102) (lf 132505178595473) (lf 3490065)) (node (lf 82209907429036952849072140) (lf 16443187381) (lf 66526963769429) (lf 3162451)) (node (lf 10537361555) (lf 12684992669) (lf 1612345848116068390) (lf 3219847)) (node (lf 100617059377319) (lf 14027399305) (lf 1085497268139327664) (lf 12885426211))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 118211795902611) (lf 3326247)) (node (lf 10403094675) (lf 100617260679318) (lf 12765570287955624935450) (lf 3244381)) (node (lf 990895282651824268) (lf 581699) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 7046832169) (lf 7315497035) (lf 1117027413064843444) (lf 868387))) (node (node (node (lf 9887797121271134814221) (lf 933978) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751733905) (lf 14295916693) (lf 3277113)) (node (lf 116560313360530) (lf 94300641436780481642561560) (lf 6376087631) (lf 3342697)) (node (lf 1335331) (lf 56630687948871) (lf 1630362445917470762) (lf 13825064984)) (node (lf 3154468875) (lf 1695823) (lf 136905573990584) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 62128917192783) (lf 3260675)) (node (node (lf 11745239183) (lf 131956831289446) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 118761685926038) (lf 3260741)) (node (lf 48932092846103) (lf 4362575925) (lf 827491) (lf 3539315)) (node (lf 1026919682631073954) (lf 5973286983) (lf 13577380161132188991536) (lf 10469769244))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 1080978823225868432) (lf 3375385)) (node (lf 792713258540826760) (lf 1499191) (lf 66526963769369) (lf 3408215)) (node (lf 33537319477275) (lf 70922862567481) (lf 127558852821158) (lf 3408255)) (node (lf 100617059360903) (lf 50033081294923) (lf 1666395641519816786) (lf 13825761358))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 106114751783085) (lf 14363025554) (lf 3440943)) (node (lf 12013723795) (lf 35737953558569) (lf 53332555817037) (lf 3490145)) (node (lf 1228942) (lf 11953940565911115726914) (lf 132506789404873) (lf 126453501706256)) (node (lf 11342766217) (lf 7315628109) (lf 66528305946681) (lf 933923))) (node (node (node (lf 95118293082253) (lf 15435874400) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 14832803989) (lf 3440955)) (node (lf 30238247673863) (lf 136902151184567) (lf 70925010313297) (lf 3506539)) (node (lf 811043) (lf 98530627489893313900199942) (lf 62129722712141) (lf 827416)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 2007229) (lf 11677876270)))) (node (node (node (node (lf 1105927) (lf 12885729344) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 53331750395921) (lf 3449251)) (node (node (lf 13892706443) (lf 933994) (lf 13892706443) (lf 13892706443)) (lf 7852204085) (lf 1777753) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 4094009373) (lf 1876195) (lf 3309941)) (node (lf 56628540153895) (lf 7047159881) (lf 132507057856721) (lf 10469851164))) (node (node (node (lf 13356032135) (lf 13825163342) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 63228026200147) (lf 3178789)) (node (lf 936845489248239752) (lf 1396146674501828630) (lf 119311374647496) (lf 3539287)) (node (lf 121506572230805) (lf 11806492703664571351072) (lf 1908841) (lf 3539327)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 2007157) (lf 1335386))) (node (node (node (lf 10403045515) (lf 14362230870) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 7852433491) (lf 3162419)) (node (lf 14161436819) (lf 66524279136297) (lf 53332555702301) (lf 3309923)) (node (lf 53328528777241) (lf 1745101) (lf 136905372803273) (lf 136349106503696)) (node (lf 15637815465) (lf 15906480331) (lf 13872528070710125199416) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 48934106587207) (lf 3277117)) (node (lf 47832446984199) (lf 864792845495992488) (lf 106389051217826615441096736) (lf 3309933)) (node (lf 1859747) (lf 127007486189767) (lf 16175177933) (lf 16107044888)) (node (lf 3288703019) (lf 114912858300559) (lf 16443613373) (lf 113261912113206)))) (node (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 26941189349415) (lf 132505178595533) (lf 3383707)) (node (node (lf 113811198697607) (lf 16643981426) (lf 113811198697607) (lf 113811198697607)) (lf 12148170901) (lf 66526963769431) (lf 3440975)) (node (lf 6107144219) (lf 106115557073053) (lf 1892455) (lf 3424633)) (node (lf 56628540137479) (lf 15638012103) (lf 132506990739664) (lf 11677319203))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 63227757748243) (lf 3309861)) (node (lf 5570224147) (lf 828762948696850582) (lf 51133398212635) (lf 3440987)) (node (lf 990878240020267148) (lf 106115490054320) (lf 66527500755017) (lf 95667175669776)) (node (lf 3288670247) (lf 13691871370) (lf 13724918087123332661300) (lf 1335397))) (node (node (node (lf 13624369291) (lf 1876058) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 7852499029) (lf 3473719)) (node (lf 117108525670547) (lf 35737953443865) (lf 6510338139) (lf 3457383)) (node (lf 35736342700049) (lf 1630279) (lf 9150666052578913616040) (lf 11677319192)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 136905641238713) (lf 117659421818926))) (node (node (node (lf 43433863536647) (lf 1876074) (lf 43433863536647) (lf 43433863536647)) (lf 7717969971) (lf 12617996333166656897094) (lf 3440961)) (node (lf 14429642899) (lf 4094058523) (lf 106390194929469984315408416) (lf 3457393)) (node (lf 1417379) (lf 118211393151111) (lf 1080994217999302828) (lf 10940022812)) (node (lf 3288702989) (lf 936862535504150670) (lf 8658034801) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 12214747190) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 53331750412365) (lf 8657838145)) (node (node (lf 9731956871) (lf 16643981413) (lf 9731956871) (lf 9731956871)) (lf 100067571941522) (lf 119311441649815) (lf 3178821)) (node (lf 118209782145159) (lf 172627352436762) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 1482925) (lf 1035945575462789254) (lf 62129722499121) (lf 113260167282716))) (node (node (node (lf 11208302727) (lf 786499) (lf 11208302727) (lf 11208302727)) (lf 1360113478899384334) (lf 132505178579089) (lf 3162391)) (node (lf 82209907429036952849055752) (lf 16443220149) (lf 53332287332377) (lf 3277139)) (node (lf 10537361547) (lf 1581121) (lf 1612345298024710182) (lf 3416479)) (node (lf 127005338443943) (lf 15638143177) (lf 64329148555347) (lf 12886237248))) (node (node (node (lf 5033385995) (lf 14362034262) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 14363033811) (lf 3244331)) (node (lf 12013707411) (lf 1515577) (lf 12765570287405265141786) (lf 3318163)) (node (lf 10403111055) (lf 614467) (lf 108807751456828358694338600) (lf 9664413712)) (node (lf 7046897705) (lf 6241787981) (lf 2039929) (lf 1335402))) (node (node (node (lf 86321394720907) (lf 16643981402) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607913) (lf 14832836821) (lf 3326265)) (node (lf 1237015) (lf 106115288719541) (lf 6376054863) (lf 3391851)) (node (lf 319523) (lf 47834057990151) (lf 1630362445917274154) (lf 14362001432)) (node (lf 7181033515) (lf 44535523139655) (lf 136904768684216) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 53331750412305) (lf 3293443)) (node (node (lf 13892722831) (lf 15435972710) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 972895731106496662) (lf 3293509)) (node (lf 48932092911641) (lf 4362575917) (lf 860261) (lf 3178869)) (node (lf 1368103) (lf 7047028807) (lf 13577312604388730732592) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 933955) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 1728595) (lf 3522841)) (node (lf 936828446616682632) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 51131384569883) (lf 35738221944865) (lf 1044962122311188646) (lf 3441023)) (node (lf 127005875364007) (lf 58829174317131) (lf 1666395641519816754) (lf 14362001443))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 1744981) (lf 3457327)) (node (lf 14161207443) (lf 35737953558553) (lf 53332555816989) (lf 3514795)) (node (lf 10335993998) (lf 1679561) (lf 132506789404841) (lf 9664544784)) (node (lf 15637749927) (lf 6241755149) (lf 70926621024313) (lf 1335410))) (node (node (node (lf 112710479126669) (lf 868448) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 16443416725) (lf 3473723)) (node (lf 47830433718279) (lf 136901614297257) (lf 70925010313249) (lf 3539307)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 62129722712109) (lf 1875992)) (node (lf 95669055742114) (lf 12322848423588720623630) (lf 1941725) (lf 136351119769646)))) (node (node (node (node (lf 1543626759) (lf 15369502784) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 62128917192777) (lf 3482023)) (node (node (lf 113811198697611) (lf 16643981418) (lf 113811198697611) (lf 113811198697611)) (lf 7852236853) (lf 53332287348821) (lf 3342663)) (node (lf 1269787) (lf 11658630518499183001628) (lf 1908965) (lf 3342709)) (node (lf 30239724199943) (lf 7047028745) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 13745036271623) (lf 13825212494) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 63227623530515) (lf 3195173)) (node (lf 1204243) (lf 1396146674501730326) (lf 136354006204616) (lf 3211609)) (node (lf 103914386186381) (lf 11806492703664571285536) (lf 66528037642343) (lf 9663873040)) (node (lf 8486285992611741450374) (lf 58829174300683) (lf 66528306159701) (lf 786467))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 6241853525) (lf 3359031)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 12839352759550854397980) (lf 3342691)) (node (lf 35736342732817) (lf 1876173) (lf 136905372803241) (lf 10469212184)) (node (lf 12416524425) (lf 13758980237) (lf 13872528070710125068344) (lf 105564793733166))) (node (node (node (lf 25839664226315) (lf 15435874405) (lf 25839664226315) (lf 25839664226315)) (lf 7717953587) (lf 48934106587159) (lf 3309885)) (node (lf 10256632912558071889926) (lf 1116994424628740264) (lf 106390194929471084095537184) (lf 3342701)) (node (lf 368681) (lf 113812943986823) (lf 16175177901) (lf 933912)) (node (lf 4094009387) (lf 114912858267791) (lf 134156258083004) (lf 117659958689846)))) (node (node (node (node (lf 4764917767) (lf 12885835840) (lf 4764917767) (lf 4764917767)) (lf 26941189349391) (lf 114912858316945) (lf 3490059)) (node (lf 13892968591) (lf 16443154611) (lf 53332287348761) (lf 3457359)) (node (lf 6107127827) (lf 12953559213) (lf 57731273482311) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 1812062219) (lf 13825294414) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 63228026183699) (lf 3326245)) (node (lf 3422773267) (lf 101167352135846) (lf 50033349713947) (lf 3473755)) (node (lf 990895282651873428) (lf 12953551032) (lf 66527500754985) (lf 100065222246416)) (node (lf 3825541159) (lf 1679437) (lf 16712114389) (lf 1876131))) (node (node (node (lf 13624500363) (lf 15435874394) (lf 13624500363) (lf 13624500363)) (lf 106114751766673) (lf 14564368595) (lf 3506487)) (node (lf 117110136348821) (lf 66524816023593) (lf 6510338135) (lf 3506535)) (node (lf 53328528744465) (lf 47834058006599) (lf 59930565173291) (lf 12214255640)) (node (lf 1400875) (lf 14832738445) (lf 136904835801273) (lf 11677679662))) (node (node (node (lf 9961448974183116652550) (lf 16107044965) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7717937171) (lf 12617996333166656897046) (lf 3473729)) (node (lf 118209782145171) (lf 4093992987) (lf 1859683) (lf 3482023)) (node (lf 1482915) (lf 127007486173319) (lf 1974385) (lf 95667980976156)) (node (lf 7315267629) (lf 114363102478478) (lf 8658034785) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227e3a482430fc1 0x1f5a450c5110ae1 0x1d02451c2430496 0x228e451873d0482) (w 0x229620684e107d9 0x229e1a2834b0a41 0x22a60b3816d0a45 0xffa455c3a106b5)) (q (w 0x1932456c4030732 0x22c636d88af8e3e 0x22ce436853710e9 0x19ea45ac4ad0ee1) (w 0x12b43ba48b78e56 0x1a0a45cc89b10e2 0x22d443646838c36 0x1c7c38e48b59122))) (q (q (w 0x175433ec67d1177 0x1cac32448bd8672 0x22fe38f86ca8c93 0x175c38ec4fb0e3a) (w 0x230e29b85d29183 0x187630e87290bf5 0x1b22462c2e10bad 0x1cac39448c78e56)) (q (w 0x232e2fd86c91193 0x1cac33448cd89f6 0x223420d874c8cd3 0x234630b86dc919f) (w 0x232438d48d38a4e 0x230c46ac5fb1193 0x2366256876691af 0x157246dc2c70581)))) (q (q (q (w 0xac20048dd839e 0x23861e888aa91bf 0x1cac37d48e38802 0x17ec2c9872911cb) (w 0x107c211835a91cf 0x23a638c86f28847 0x23ae0bc85710c72 0xd342b888e90d15)) (q (w 0x189636786248ae3 0x1bea474c1990445 0x128c3b548ed8c92 0x23c6120833891df) (w 0x23ce43184cf0f2d 0x1e5a47ac7330bf5 0xd7420048f78622 0x106c0af84fa91f3))) (q (q (w 0x23f604f823291f7 0x23fe26e84df108d 0x23fc42484e310b1 0x238e471840291ff) (w 0x164a480c1e70449 0xce427d85d18ba2 0x240e33d86c90df6 0xa0431a87230ca9)) (q (w 0x4140a7428182f2 0x241616882b28cab 0x241e1ce85290ab5 0x24262d183db0b3d) (w 0x19ea013c0270075 0x152c2cf490b8cd2 0x243e22f88e0921b 0x152c488c1af0a59))))) (q (q (q (q (w 0x20743eb87f11032 0x27c0a549139042 0x245e3d88012922b 0x1f543d180930025) (w 0x246e36786cc9233 0x247e27c891d8d02 0xd0a34fc6ff0d3d 0x1b3c350492184ce)) (q (w 0x196a491c6510d43 0x1cac35c46158c2a 0x19c2492c6c90d73 0x1c9c33549278c32) (w 0x249e49386c09253 0x24ae42c86071021 0xcda3dac7b50025 0x1e9c009491f923e))) (q (q (w 0x24b63dc80128f4f 0x18fc1a686130d21 0x24c61bd83fa925f 0x20d2397c72f0bf5) (w 0x20d2499c7df013e 0x193a49ac7b5012a 0x19fc11389378c2e 0x24b404a88369273)) (q (w 0x20dc04f87e09277 0x1efe3df8012927b 0x137442e493f86b6 0x1cac32b494190d6) (w 0x250e15b867b0caf 0x1aba30cc6190cbd 0x1cac35549458e3e 0x164c30d87028d57)))) (q (q (q (w 0x1e8e3d18012928f 0x193c4a4c6ff0e61 0x252e113864f8bf6 0x89c4a6c61b0ca5) (w 0x25464a2869c929f 0xc7c4a9c24d0681 0x1fdc168885692ab 0x6bc1624957901e)) (q (w 0x1fdc24e880892b3 0x1aac364495b8ff6 0x204c168887492bb 0x1c9431b495f8ff6) (w 0x52a331c1790cc6 0x9340c64961812a 0x259604f823092c7 0x1ec642687b10319))) (q (q (w 0xd024b3c6870699 0x184c31f4969863e 0xa4c348861382f2 0x24c0a54293869a) (w 0x258e12989628c7f 0xcda4b5c6490d91 0x2543d3491d923a 0x5bc0b982c492db)) (q (w 0x25c6049814e92df 0x53a4b6c96d1019 0x96c19e4973813e 0xc14494865892eb) (w 0x24e419b49778572 0x1cae395869892f3 0x1c9c35d497b8d92 0x21d24bec6ad0d77)))))) (q (q (q (q (q (w 0x20824bfc5fd0c06 0x21d24c0c8130bfe 0x26064c086070c02 0x260e3fd85ff1011) (w 0x1f840c6896312d1 0x196a3dcc7b910d6 0x9841a0465b915e 0x1a724b1c31f115f)) (q (w 0x6bc11a469d8e3e 0xffc1c3805f12d3 0x217a4c2c0970802 0x262644789878872) (w 0x17ec19b88b70e51 0x262e1888798916f 0xb8a4c6c5370a49 0x4a331c8870cc6))) (q (q (w 0x25bc009498f8f3e 0x1eb63d6801292df 0x22424c8c50110dd 0x50a4c9c86d0bfe) (w 0x12324cac4db064a 0x5bc0db4997888a 0x167c1d1855a836f 0x1b3c39949998b42)) (q (w 0x21c42ff889a8e67 0x146c2f1497f92fe 0xe9c2d1499b8a2e 0x185c37e499d8742) (w 0x1f7424e87ee8dfb 0x26861bf8400933f 0x268e0c0818705ed 0xce24d2c23f0671)))) (q (q (q (w 0x24e62fc823f1272 0x1c1a476c8ed0b19 0x26a633689a78e3e 0x100c4d5c3d10779) (w 0x15ac2cf49ad8802 0x26c60e8826c935f 0x23c0cc89390e8d 0x137441a88111266)) (q (w 0x217a49cc07509c2 0x17624d9c7f90332 0x3f400949b58e36 0x19ec19a49b78206) (w 0x26ee0b087669373 0x26f641b84e510b1 0x18d44dfc7230c11 0x175a4e0c179000a))) (q (q (w 0x1c9c38249c3895a 0x271e0f38228938b 0xaf24e4c2e10ed5 0x1215ec18f04e6) (w 0xe1a304c60b0c12 0x24a436c460b8732 0x100c30583fe9397 0x273610281f08c17)) (q (w 0x19ac4e7c7270c95 0xb3c168877893a3 0x2756485830693a7 0x1f5a4ebc1e70fdd) (w 0x20d24ecc7d505a2 0x26f64de84dd09c2 0x8a24edc42106b5 0x186c33949dd8332))))) (q (q (q (q (w 0x19ce16b87688c37 0x53a4e1c2d71385 0x66429349df81ce 0x278e04d814c93c3) (w 0xc1a30bc6170cb9 0xb4419c49e583be 0x26d629b89b493cf 0x1a624f4c5370bb1)) (q (w 0xb5c3b3469991ca 0x27ae13e85b291cb 0x8924f6c2cf0ed5 0x33c0a448ed91da) (w 0x27c623485c493df 0x1baa382c9cf0e09 0x83411849cf8dfe 0x72411849f3840e))) (q (q (w 0x185e30b86dc93eb 0x159a4fbc27d0609 0x1c9c37349f983ce 0x2b24fdc6590dcf) (w 0x108420049fd84ca 0x1c1c38f86e893ff 0x28062d685630e0f 0xc0a501c7070ad1)) (q (w 0x15342ce4a058c36 0x24ec26e8934940f 0x24d64de83e50136 0x217a504c1990565) (w 0x1a92505c86d09ba 0x283634386a58e46 0x283e04d809f131d 0x28463f5823f0ea1)))) (q (q (q (w 0x2842509c21b0482 0x17e44f44a119146 0x285629a85e093d3 0x52250bc2d71041) (w 0xe6c1c24a1981f6 0x2876249848d1437 0x1b6a50fc4dd1021 0x72c160471f8e3e)) (q (w 0xdec2014a21836e 0xc401a84929447 0x289e233835a944b 0xffa50fca1f1025) (w 0x26c4b64a29813e 0x243c248496d901a 0x16840ea855a921f 0x1741de4a2b8b3a))) (q (q (w 0x28be1be8492945b 0xbe2518c2730589 0x11841ad4a338302 0x1c864a78720946b) (w 0x253e24680d30291 0x52251bc1e71035 0x28ee1628a3981a2 0x28f640c85011035)) (q (w 0x179a51fc5b50bc1 0x290e1638a418a6a 0x17842f281d90ab1 0x291e2df85e0948b) (w 0x52a524c1d50bcd 0x159a525c23500b6 0x27c2014a4d939e 0x66439089e8949f))))))) (q (q (q (q (q (q (w 0x194e4a386528e43 0x3444a3ca210589 0x288607d814913d3 0xd023adc75b0025) (w 0x1a1a528c3430542 0x1a1e1a68005137e 0x26fe13a827b1381 0x1c820bdc17b0025)) (q (w 0x74417b4a538486 0x52a52ac341067e 0x14d42f14a578106 0x296e065814c94b3) (w 0x24bc0bc4a5d8296 0x211c08e8788925f 0x2986067810894bf 0x13da531c39b0705))) (q (q (w 0x106c27d491d923a 0x1c06367870094cb 0x299e2f081d90bc9 0xb02534c2590461) (w 0x23242eb4a6b8506 0x232c27b48c98bf6 0x29be35d872c94db 0x1a1a538c5fb0982)) (q (w 0x14c2539c3ad076a 0x16ca53ac3a30732 0x11c253bc5690602 0x167a53cc489090e) (w 0xe7c01d4a7b84ce 0x152c2d140298052 0x12044ae84fa873f 0x10ec218868692bb)))) (q (q (q (w 0x29f629a85a28877 0xb8419c85d9046e 0x1bac37f86be94ff 0x1bae1d985690982) (w 0x26742cf857906b5 0x12b438e85d88dff 0x8c01d471d8a6e 0x124a011c0b50166)) (q (w 0x27d411a4a8186f6 0x17402a83fe93eb 0x130c49284f69507 0x16b4367870a950b) (w 0x1c043664a878d82 0x186630c86b28d9b 0x9ac3eb4701856a 0x1abc45f84f69513))) (q (q (w 0x22fe206858a8d5f 0x2a2e0aa81270efd 0x2a360d5854f0a59 0x6da547c40909f5) (w 0x57c3ae4a918392 0x1ccc3594a938e7a 0x1cb42fd47338bf6 0x2a56256875c8e5b)) (q (w 0x1d72348c6910699 0x2a663eb8a9782c2 0x1b762fd89490db9 0x25263f585370a42) (w 0x100a54dc095029d 0x16542f04a9d812a 0x1ca446384f2953f 0x231e24f875c8e53))))) (q (q (q (q (w 0x1cd2359c6cf0d65 0x2a862fd83090c36 0x1cd4330c6850cc1 0xb5c551c5fb056a) (w 0xcc2464aa581e2 0x5845364aa78916 0xffc01783fa9553 0x2ab616383429557)) (q (w 0xae2398c7310bf5 0xe142454aaf8cc2 0x2aac1c34ab1954e 0xbbc2f34ab387f6) (w 0xb0401881b6956b 0x4fc3bf4ab7857e 0x2aee170875c9573 0x16ec34786c70e29))) (q (q (w 0x14dc2904abd869a 0x2b0606782c0957f 0x154c29681cb0bcd 0x2b160d5852c9587) (w 0x1a2c1a64ac78aa6 0x14b401a83828d17 0xdfc2994ac98a56 0x14ac46e85329597)) (q (w 0x19ac393872c91bb 0x1782393c3070cd7 0x1e7c4db4acd8a96 0x26de0e785588f3f) (w 0xd32567c4b70915 0x7fc2b8468f8d1e 0x149c0e085488ae3 0x1ca42fd4ad18a42)))) (q (q (q (w 0x2836506834c8e53 0x1faa360c6cf0d81 0x25243f34ad391ae 0x2b4e56987e69293) (w 0xc1255dcabb0fad 0x1a7436d466b8cd6 0x1b6e46584f88d3b 0x130a56ac30b0679)) (q (w 0xfb2537c5fb14de 0xd944524ad786ca 0x2b6e1bd848a95b3 0x53256ec54b0b39) (w 0x2b860a48adf80aa 0xce2571c35d07e1 0x7340134ae5859e 0x7360b98284804f))) (q (q (w 0x17120dac16f0369 0x5d428442858a36 0x7be0b881ee8a13 0x6e20f8c17103e1) (w 0x5cc14341b982de 0x171628b8906850f 0x15622bec5190af9 0x145c2ae45598a2e)) (q (w 0x156e28b855a8abb 0x283a483c3271421 0x146c4f84a0f812a 0x27360b889cc93e3) (w 0x230a0f5c16903d5 0x143c2a248c38bfa 0x16ee28985ba8a8b 0x151a1b8c34506e1)))))) (q (q (q (q (q (w 0x143c2a445478a1e 0x16f628985bc8a93 0x15ca0cfc167033d 0xd2422045738a22) (w 0x110e1a484428883 0x6820d1c1670345 0xd141b741a182ce 0xdb61a2836c86df)) (q (w 0x140a282c16d0a09 0x5b4283450382da 0x1c603889948a0f 0x23ea4cac5ff1385) (w 0x239442b48fb8c06 0x28463018a649387 0x198a140c16b0501 0x137c4ae46638fa2))) (q (q (w 0x29961a38a7292bb 0x10ea48ec6071239 0x1374542443b8692 0x1c762ff871c94e7) (w 0x12481c6011205 0x1844002460f8c1e 0x1630680048c23 0x5e2025c61f0095)) (q (w 0x18dc0bc460d8c6a 0x18d631c81788c3f 0x5e231bc63b02f1 0x1a241a641798c7a) (w 0xd36346834c8c73 0x18ca2fdc7350bf5 0x1b3c02546338d9e 0x18be342862e8097)))) (q (q (q (w 0x1a4a31dc7230da5 0x1c8c313463d8e46 0x18c639186308c4f 0x187a320c7230c81) (w 0x1c9431c461f8e4a 0x1a1638c87108c73 0x1a2a31ac7190c69 0x1be400246898e32)) (q (w 0x18de37c8636800b 0x18aa1a6c6f90699 0x1b1c354462b8d8e 0x183e363860e8d17) (w 0x1882346c6c70d1d 0x19e431146218cf2 0x191633c86448c47 0x1842333c6790ccd))) (q (q (w 0x5bc00946118cf2 0x5fe0bf801282df 0x4a0bac1750025 0x5c4009416582ca) (w 0x5ce0b9801282e3 0x4a0bec17d0025 0x1ef400946798f52 0x1a4e3e180128d1f)) (q (w 0x4a354c7cf0025 0x1df400946c78f96 0x1b4e3e980128d9f 0x4a37cc7c70025) (w 0x2c0c640138e76 0x3e007818c8017 0x1412008c0110319 0xd2c281418d8696))))) (q (q (q (q (w 0x14161a585068a07 0x140a0c6c50d0319 0x143428245038a1a 0x141e28a85088a0b) (w 0x2612284c1cf0b89 0xd741fd45c5800e 0x1c661d98ad68e23 0x5ca391c6bb0d35)) (q (w 0xcd2392c00f0016 0x1aec39647358622 0x1df61d98a708e77 0x1f5a3d4c3dd0b41) (w 0x14fc49747bd867e 0x33c4a3453d8a7a 0x187433d47c38012 0x1f2e55d85d88f8f))) (q (q (w 0x52a3e7c5751455 0x261603a87d3822e 0xfec538c0590779 0x273c3984a858802) (w 0x47439d84c495af 0xd9c1af868695cf 0x52c026813c95d3 0xc741a04aeb824e)) (q (w 0x2bbe3e3833895db 0x184a578c6110dad 0x19f42ec4af3838a 0x8dc29a867d8672) (w 0x263a57ac5a10b3a 0x2bde00780110016 0x4a24efc11713bd 0x45c2634af98012)))) (q (q (q (w 0x236e13988da95f7 0x2b5257ec6e70ac5 0x72415f4ad5858e 0x2c06185834095ff) (w 0xfb2581c43f14c9 0xb1c19f4b0586ba 0x130436086de960f 0x2c261d983650a42)) (q (w 0x1f9417882f315ed 0x2c363e383349617 0x16400383870801 0x2c4655983bd161f) (w 0x10bc25c8b050915 0x2c56078847e9627 0x16b258bc02d02dd 0x1a343714b198b6a))) (q (q (w 0x187c37085449637 0x2bc65788502963b 0x11f42b189cf0d61 0x10e41d983650a02) (w 0x2c8602c898e963f 0x532591c0870299 0x39c0a64b258202 0x2ca617581b6964f)) (q (w 0x172c1a182370b25 0x8341374b2b858e 0x1762596c343067e 0x174c37d871b1656) (w 0x39c0a44b2b8e36 0xcfa598c117165f 0x45c09f4b338616 0x2cde217848c966b)))))))) (q (q (q (q (q (q (q (w 0x112c3e1c0d50f85 0x1af64d386bc9673 0xd02543ca870981 0xbc2494b3b846e) (w 0x2cfe29a859c967b 0x15a42b181f90ae5 0x2bde3f28af69683 0x110a5a1c15b1239)) (q (w 0x2e43084443941a 0x159c2638045141b 0xd9c26686910766 0x11f423f84c106be) (w 0x1cb44a286bb0dce 0x1fa422783b30e5e 0x1f942b5857506b6 0x2d163ce87d90fc6))) (q (q (w 0x22945a3c01b06e1 0x1ca25a4c40d07de 0x71c2a24729881a 0x169c46485d31697) (w 0x2d0439788bb0a02 0x18e434486e10de6 0x1b9c1d9877d086a 0x14d43e54b4d8e5a)) (q (w 0x16842ce873d04d6 0x2a623e5c405081e 0x103c2d0873d04d6 0x2a6627984f7080a) (w 0x1fa41d985010ac5 0x184434b4b4f8ad6 0x2d2421f803f0036 0x130426288a507de)))) (q (q (q (w 0x136c1ad4697881a 0x13fc2d94b5189b2 0x229428f858a96a7 0x1a8437d85631692) (w 0x1cb447a861d0dce 0x2d561aa84b68a3f 0x2d125abc6130ded 0x29dc2634b458872)) (q (w 0x10d421f868696b3 0x15a42b681e916b2 0x14dc28083610b16 0xd7400d88dd0fce) (w 0x1fac20688a507de 0x1e743ec87e30fca 0x263a5adc3b30fde 0x2a9c0a58141009a))) (q (q (w 0x11c43ee877f01ba 0x10bc21c8117023a 0x1aec1d9877d098a 0x1a545a34aa78e5a) (w 0x13a431c83ef07da 0x7242d14b5d8952 0xfb42a784050a5a 0x122c06f835d15ee)) (q (w 0x2cd426340df88e2 0x2d1259ac42f08ca 0x2cd406f87dd133e 0x1f9c55384cf0efe) (w 0x15d42bb8b4f06b6 0x1f942f485f10bde 0x1cc437e8b5b0766 0x1aec37388f50d42))))) (q (q (q (q (w 0x141c39789a70e5a 0x2a6206fc7ed0fd2 0x2a6647a891b152a 0x2d74589850116b1) (w 0x132c26683b309d2 0x1f2c1f64aa788e6 0xcd23e5c48b06ba 0xc843eb8abb152e)) (q (w 0x2aee59a8a978616 0x45c55d89ef0895 0x2a9c3e5842f098e 0x1a0c1d987d90fc6) (w 0x1cbc45d89a70bf6 0x1a8439686e70d76 0x133c3bf84c911ea 0x1f2e3ef87ed1532))) (q (q (w 0x10e42638b3108fd 0x1f2a4f7c7dd133e 0x1cc437e8b5b01be 0x269c37388f50d42) (w 0x1cb435d89ef0a0e 0xecc3f7872f128a 0x37e3ef87ed0fd2 0x1f2e08b811d1571)) (q (w 0x232416382e10f79 0x1d743e584c70b4e 0x15d42b1835b08d6 0x1f942b585f10bde) (w 0x1cb437386bb0fd2 0x2d322d3c4950fda 0x1ef62798409080e 0x17da3e5c1610669)))) (q (q (q (w 0x1dfc25b8469152e 0x169c3de84c9099e 0x2d6c2bf80df092a 0x1b9c350891b0dfa) (w 0x1cc434189a70d76 0x17ec397872d11ea 0x1fb43f485070766 0x1fbc3f087d90fc6)) (q (w 0x1ca206fc7df0fb6 0x37a2d3c7ef152a 0x10bc24547bd87ca 0x184421f8b5893df) (w 0xda428085690082 0xecc45283ef16ba 0x1a843ce849d0fd2 0x1b9c39789a70d82))) (q (q (w 0x1f8c26686910e5a 0x23d43de83890fb2 0x169c26587ef081a 0x2a661908340952f) (w 0x164c2dc81bd02f1 0x14dc28088c30a46 0x103428f8b490ade 0x1bf439788bb0e3e)) (q (w 0xfc506451f8e62 0x147c21c847f098e 0xecc45283ef0036 0x1a4434a8a970fd2) (w 0x133426586390d1a 0x1b043de83890b4e 0x103447a86a10d66 0x1fbc3ce87d90fc6)))))) (q (q (q (q (q (w 0x122c067844a8a3f 0x153429545a78922 0x1fba506c3790f7b 0x9ac1a04a97952a) (w 0x1cf43bf8321154f 0x5840af81550fae 0x1f9c50680de9573 0x2aee1f28b4f0a0e)) (q (w 0x1cf42d08a7f1511 0x2ae427d8405081e 0x23d448d8abb0eba 0x141c2954a898fde) (w 0x1f9c06f854d1577 0x10e423e836506ba 0x22ec3738a890fba 0x1cbc39686b30d06))) (q (q (w 0x1fac1f288f50bf6 0x14aa06fca970a3e 0xe642ce451f86f2 0xe8c2cf454d873a) (w 0x2d1c1f64a898b42 0x9ac2d14b1387de 0x176414a85ba966b 0x37c3f64b458ba6)) (q (w 0xf1c1e183ec81bf 0x10c00b8610968f 0x5e25a4c3f107da 0x10243464b4d85be) (w 0x174c5a585d6969f 0x1d722ebc6390dc2 0x1b1426b4b4b82aa 0xc8419f44d78d12)))) (q (q (q (w 0x2d6e36a85028d8b 0x12da5aec319001d 0xf342b84b5f8736 0x15c629b858b0b26) (w 0x158a5b0c35d0921 0x1b925b1c3cd0786 0x37c3ef4b658c26 0x2d2e5a5877e81bf)) (q (w 0x2d9e299839d0a59 0x2d0a59fcb3f0a41 0xe042484b438622 0x2d561a78b5496d3) (w 0xb025b5c67b0671 0xd9423e4b6d81a2 0xd441cc85a696df 0xd441bc85a696e3))) (q (q (w 0x2dd61b38a6496e7 0x26ba06fc0df0fc1 0xb1c19a49af846e 0x2de62da85e296ef) (w 0x7ae31a864703d5 0x1cf231ac10316d1 0x1e7c3ae808302be 0x191e3ee81490296)) (q (w 0xcf25b4cb1b0a8d 0x1d40a54b7b85da 0x14ac01a81b496fb 0xa640e64b7f8a5a) (w 0x6cc5c0c2c50586 0x12cc2484b838202 0x12542f24b8586f2 0xb1c19c4b87858e))))) (q (q (q (q (w 0x124403a8ae29713 0x15541ad4ae3829e 0x12cc258835a9717 0x2e3e2a8852a971b) (w 0x2b2228fc5510a3d 0x2e225c8c52b0736 0xf644554b898d06 0x7145b448ab88ce)) (q (w 0x170417485e296d3 0x2e5622986909727 0x2e5e39789a70b59 0x22925ccc5350a55) (w 0x10bc25f848b06ba 0x2e765618af69737 0x18425cfc20504d9 0x131c348803f023e))) (q (q (w 0x2e8600d843906be 0x2e8e191832515ed 0x2e8c2fb85bf0b4d 0x133c3bf8ba10fba) (w 0x1f643f184c90996 0x2e861ae87ed0f3a 0x1ca421c838d0d2d 0x15ac2b68ba10efa)) (q (w 0x1034452858b07de 0x14742a585530fd6 0xecc06f879d0fb2 0x187437d85350fc2) (w 0x1fa447a86c10d42 0x184234bc7ed0fbe 0x1a445ac81e9087e 0x1f643f184cd0996)))) (q (q (q (w 0x1df25d2c5690f3a 0xd843ee8ba513de 0x14841ae836506d2 0x1b9c34b87e70a02) (w 0x1cb4360871f134e 0xecc3f688f50e5e 0x14d43f087df0fd2 0x13145cd84c08d2f)) (q (w 0x2e762bb8b9c9737 0x16442c5838f16d1 0x2e743f5840d114a 0x171c3ec87e30ad6) (w 0x10145824b698a3a 0x14ba582c59d0a56 0xfbc1ae8ba10396 0x2c143f5840d114a))) (q (q (w 0x17842f385c116d2 0x1f5a297c4cb099a 0x1f54176875d0f96 0xb1c2d782fb04fa) (w 0x15a42f085e70b6a 0x1b9c29787e70a02 0x1bec35086c1134e 0x23d4397872d0cf6)) (q (w 0xecc28387ed0c3a 0x37c3f087df0fd2 0x2c143f5452f8d2e 0xefc5b48b9b160b) (w 0x10d43ee8b7306b6 0x1bec35086c10872 0x1f9430e88f50efa 0x1fa41d985070fda))))))) (q (q (q (q (q (q (w 0x16fc29787e10fbe 0x37c34b85e10b82 0x16d418085ae96d3 0x1b9c26285690bc2) (w 0x1cbc39686c1134e 0x2da43f3850111ea 0x1fb406f86970a5e 0x14be3ef87e90766)) (q (w 0x17da34bc4351605 0x15ac3bf8b039746 0x1ca42c584c9099e 0x18743f586fb081a) (w 0x14d42ed854b0aa6 0x37c29784950fbe 0x22942bd8b0496d3 0x14ac563835d15ee))) (q (q (w 0x37c3f28b8d1726 0x23d43508b690a5e 0x14bc1f28b9081bf 0x168a2bdc50716d2) (w 0x22941f687eb080a 0x14b45bf835d0392 0x1a842bd80df0a56 0x37e5b4850711ea)) (q (w 0x1f7c06f83b30fd1 0x2ae43f540df8fc2 0x2dba2bdc4f70e52 0x15ec3f048a58872) (w 0x12543ae861d0d92 0xd845d2452f8a5e 0x15ee28083b306d2 0x149c20480191749)))) (q (q (q (w 0x14bc2bd83ed07e6 0x1b9c3f483b30a02 0x1a84360871f134e 0x1f9c47a872f0e5a) (w 0x1fb43ef87e101be 0x14be08b814881bf 0x2dfa2bdc7331149 0x98c2d24ab99586)) (q (w 0x2da61aa84b4960b 0x3940a14b6f869e 0x1c461d587109737 0x45c5cec08f0295) (w 0x2e9e0ea85589743 0x1b0423f8b310985 0xdec2954ba98d66 0x23c3cf814c9757))) (q (q (w 0x57c323873d1516 0xfec1cd8ab28c8f 0x191e23986468f3f 0x37c3ed875d14da) (w 0x2eb624a87e11517 0x2ea621c8ba911e9 0x12543f68bad0fba 0x191c3ae4bad8fbe)) (q (w 0x2ebe28085208c8f 0x24c45d8c35d0fce 0xd745d74bb387f6 0x2b6c5d8848a975f) (w 0x4940a44bb1885e 0x12425dbc0fd176b 0x291246fc37d11be 0x2ec42604bb98b7e))))) (q (q (q (q (w 0x184a5d8cbb30756 0xbbc3488af703e6 0x9f43f587d50a72 0x1f8c2f4859d04ee) (w 0x170429a879d0fb2 0xd6c0e08435077e 0xdcc29385ad0b5e 0x1f9c2d3850106ba)) (q (w 0x179c5d585b50b7e 0x141c5d885350bc2 0x37c3ed87e50fd2 0x269c38f88f50d82) (w 0x2ee25d8c7ed0e5e 0x6743ea4bb386a2 0x2eee231835a9773 0x1874364864709f1))) (q (q (w 0x1f845d68bb1080a 0x6da5d6c0df0fb6 0x16f25d8c5570a96 0xa3e2d685b3051e) (w 0x1f743f688c71751 0x2c525d6c7e1175a 0x2eb43ef4b15893e 0x2ef601f89c0975b)) (q (w 0x24c446f8b210801 0x7c1b74b2186f6 0x12421b7c47f08fa 0x2b6c1bd8b21019e) (w 0xd441b985a69643 0x2a2e54a8a8a977f 0x15bc2c681f50ac9 0x148c34681bf02f2)))) (q (q (q (w 0x104c2db85b90bb2 0x1fac5698537082e 0x14043ce87d90fc6 0x1c7c30e871b0df6) (w 0x1f9c39686e70e5e 0x1a5631c8694952b 0x2b4e18f831b15ed 0x2f0612282490c25)) (q (w 0x14fe29f81950a45 0x2eb43f78a8b0fc1 0x1f745d487de9517 0x2eb4545899f0fda) (w 0xa2c140499f8fc2 0x2a2e1d583fe8503 0xcfa5d4c02d0369 0xf4c5134bad85da))) (q (q (w 0x2f1607f848c9787 0x152c49883d50b39 0x10744ed4bc7883a 0x2f260e885a293b7) (w 0xdec4988a710801 0x2f2e02e814a94e3 0xf4c51a4bcd8806 0x235646a85d8946b)) (q (w 0x13ea5e7c68d0e29 0x13ea5e8c58b0d9a 0x152c5d54bd3893a 0x175a5ebca9717ab) (w 0x1c6c27d85d30726 0x7a42b445d78d92 0x2f6e047840097b3 0x13ec50884050e7a)))))) (q (q (q (q (q (w 0x37c3ed861d0d92 0x117c2254bdd8fd6 0xac5f0ca8117bf 0x2c842008059131e) (w 0x2f724c7c37b1262 0x37c3ed87e106f6 0x3245674b218fba 0x263c1eb83550286)) (q (w 0x29c61bd893114e2 0x17dc231846915b5 0x29c420e859506b6 0x2f5450681cf1746) (w 0x2c8428385330a56 0x133c3bf84c90fca 0xdec3f0899f0fbe 0x28363ee80df0fb6))) (q (q (w 0x29c606980cb1501 0x283c201805d1355 0xdec5068a71131e 0x263e06f87db0fba) (w 0x160c29180210a41 0xa3c25c8563174a 0x1b043f38501152a 0x1cb44e286e711ea)) (q (w 0x1a3438a872f0e3e 0x1f643f187eb082e 0x267c3f084cd0996 0x187436484fb0fd2) (w 0x843084a0d8fc2 0x148c29086f7087e 0x14d42b98b5903d2 0x158c2b4859d03f2)))) (q (q (q (w 0xfec54283ab0aea 0x1f7c266879d0fb2 0x2a563f485010afe 0x9cc53c812501ad) (w 0x16cc22280dd0b6a 0x12e41ff8a0f0b5a 0x15d42b1835b0756 0x148429a859d0ad6)) (q (w 0x101454a835d06e6 0x1b9c4e2871f09f6 0x1cb439786c90d82 0x1fa4280861d11ea) (w 0x1f944c787e7141a 0x133c3bf87dd0fda 0x267c26487e10fbe 0x179206bc0df0fb6))) (q (q (w 0x73c01881b50576 0x169c248846311ba 0x2dcc299852b17ae 0x12543f2837b15b6) (w 0x2e940828bb8931f 0x16b421784b9091a 0x14d41ca85e10b6a 0x252429085270fde)) (q (w 0x140424a899f0fc2 0x271437388f50d82 0x1f9c397871f0e5a 0x14dc4f7828e9293) (w 0x1c541b680210a46 0xe344b3868d0c7a 0x1f8c3f5894906ba 0x267c26584cd0fb2))))) (q (q (q (q (w 0x125406f87dd0fc2 0x1c7c39689c50a02 0x2c0a4a4c7e70e5e 0x2a5c2df8a67153e) (w 0x2a5420e842106b6 0x133c3bf84c90fca 0x2d024f7c4950fbe 0x2b442e485ad0972)) (q (w 0xe5434686e30dea 0x15fc4f7835d0a42 0x1b9c4e2871f1292 0x23d4396872f0d82) (w 0x141c4c787e70a02 0x1f8c3ee80d70fd2 0x133406f87db0fb2 0x267c3ef87ed0996))) (q (q (w 0xe9c46e40d78fc2 0x18f41b745c98a56 0x1acc385494992ce 0x13ec20b8948931f) (w 0x187447a86c90d66 0x37c3ec87e30fd6 0x2bdc5c981b493df 0x168c2ce81c90422)) (q (w 0x251436584fb080a 0x14b41ae837f08fa 0x2c0a1bfc54b0a56 0x174c2a785750b6a) (w 0xd741c7852b150a 0x1aac45d847d1292 0x1f643f186c90d96 0x50a506c7db0a3a)))) (q (q (q (w 0x175c15486b915f6 0x2e8c2fb85b5050a 0xd542ba83ab07ae 0x14ac54283fb0a9e) (w 0x141c3ef87d90fc6 0xaa63f7857f0a3a 0xeac1ebc08f07fd 0x2e8a54acba1098e)) (q (w 0x2a5e2ce85f70a9e 0x49403980dd0285 0x44a06eca0f012a 0x3643ae80ef006e) (w 0xf40a1811f0c22 0xef402e8053098e 0xd6c06e83ff0756 0x2a5c2bb85750be2))) (q (q (w 0x2a5439e84190d22 0x18bc35d85d70b6a 0x11f435a86ad0d56 0x13ec154835d06ea) (w 0x1f643f187e5141a 0x133c3bf84c90f3a 0x27bc1bf87ef0afe 0x267c26684cb0a3a)) (q (w 0x1fb43ef84390a0e 0x37c3ed87e101ae 0x6ac2ca8b02806f 0x1b144ec85330a56) (w 0x17642e982c70b6a 0x11f44a4835d071e 0x1b2436586ab1176 0x1f643f1840509f6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c1bf87ef0a3a 0x37c28e89ef006e 0x1dfc26584cd0992 0x10e43f0899f099e) (w 0x141c3ef87ed01ae 0x2e941dc8610806f 0x7c1b180bb0d22 0x271423f847d0b66)) (q (w 0x1cb435986c10dce 0xdc3f3850111ea 0x1e743ec87e30fd2 0x1f844cf84cb099a) (w 0x1f7c3f680d70872 0xde3f080d7118e 0x2332029c375171d 0x7240da40bb880a))) (q (q (w 0x3665e7828e81af 0xce206ec53b033d 0x19ec27d85d90b12 0x1cbc30e891b1176) (w 0x1b342c9411391ea 0x11fa154c41b1422 0x23c593437f8872 0x191c3ee843908fe)) (q (w 0x18be21c847c8baf 0xdc4cf84eb0bad 0x1acc06f87db0fc2 0x2a4c3ef87ed11ea) (w 0x26d201bc7e1006e 0x249c18340df8c3a 0xd3c1cd8a848baf 0x1ab613982be8c8f)))) (q (q (q (w 0xcfa366c11d0985 0x16740ea85df15a6 0x2c2c19f473d8b42 0x1cf43bfc5770be2) (w 0x181c3eb85ff0fde 0x179239ec6030fd6 0x1cf4585879d8b82 0x16740ea826115ee)) (q (w 0x181c3eb877f0b42 0x180c3f585ff0fde 0x155c569833c8e7b 0x17da3ecc59b0bbe) (w 0x9845698af70b82 0x22ac3ec859f14f6 0xd023ecc77f0fca 0x1f8e2cd855715a6))) (q (q (w 0x167c2f382611615 0x1cf43bf87d90fc6 0x17fc3f786070fae 0x1cf63f086030fd6) (w 0xda3bfc6a10dd9 0xf742ce40378e7a 0x185c290473d86b6 0x1f662a5852a8c2f)) (q (w 0x1c523f1c2f30bcd 0x176c2ce47e58c1e 0x1fa611b833c8fcf 0x532153c2a70bc5) (w 0x117c25b47eb811e 0xc4067816e896f 0x252624f875e918f 0x267e40484ad0ebd))))) (q (q (q (q (w 0x7f41e5845b0525 0x4c609981310386 0x2022099c1250f45 0x5543af41fd85c2) (w 0xf2e12c82328527 0x238a22dc1df0461 0x28bc1be849108be 0x4ce0938132936b)) (q (w 0x18324ecc4ad14d9 0x15ca4f7c239047a 0x133c5a14a0d8792 0xc3416c8334941f) (w 0x8e411e81789527 0x4400787a2952b 0xb7c3094a978ffe 0xb411580d6959f))) (q (q (w 0x2b4612d822e81af 0x2a5a569c4cf14e5 0x2241194a978016 0x2bee12e82308113) (w 0x8d2581c2510461 0x8d2585c9f50372 0x8ba4e6c233139a 0x9741194b2183e2)) (q (w 0x2d0e0d3852c9683 0x11f25acc09f0801 0x2d125c7c4c712fa 0x1ffc54b4b45979e) (w 0x2bb612f8aec952f 0xa25d0c319067d 0xa605780b303a6 0x19f20e9c0910465)))) (q (q (q (w 0x8a33ec2410a6e 0x8e05a81db0752 0x159a05ac1cf0371 0x69c11741db875e) (w 0x2e8e10685a08753 0x1ca5d2c00d0211 0x2ee609e813f0426 0x2cfa5e7c30b060d)) (q (w 0x1c7c2914b3f91a2 0x15ac2b24bd58dd2 0x122c463849097af 0x2f7613e82b4918f) (w 0x2f8e0c082511331 0x156a5f2c59b0461 0x194c1134be78bbe 0x63c5ea46538bf2))) (q (q (w 0x2fa604f89bc97ab 0x12424eac9d5066d 0x40c4964beb97be 0x2fbe066817297db) (w 0x2fc600380311399 0x2c2c0dc818103e1 0x2fce585805b139a 0x26ae52789ab0801)) (q (w 0x2fd611a805b1399 0x293c487c90f0801 0x532517c37d145e 0x250c19a4bf797d2) (w 0x250e2fc8311059e 0x16c527837b1615 0x24b45fcc14b00ba 0x2fdc5f8810501fa)))))) (q (q (q (q (q (w 0x2fa65f489bd11fe 0x27025f8c2370459 0x6bc1614bfb83ee 0x5c40b7823497fb) (w 0x27c0818a2e97ff 0xdec02f8b0a945f 0x1782600c40107fe 0x2fe43da4c038b36)) (q (w 0x28bc5fb810501fa 0x26f404f885d108e 0x2fa65f484df09ba 0x1ed25e6c0951799) (w 0x24d25fbc10301fa 0x2fdc0a6814914e2 0x23fc4de837b179a 0x14cc0e781b497f3))) (q (q (w 0xb3c3b441b58a56 0x301e0b08768980b 0x1da409389430f15 0x5340a580e717ee) (w 0x301460383271272 0x1f7c42c88ff0332 0x24e65fc8a0b17d2 0x52449a809b13d1)) (q (w 0x26f45f48105029a 0x218a4f4cbf911fe 0x76443385a314a6 0x294e16382f303a2) (w 0x219c2f185ed067d 0x90c32985350a6e 0x24844314c058836 0x294e0cc8a53180a)))) (q (q (q (w 0xc14602c27d10c9 0xc2c113864b1252 0x6641a1833f046e 0x134c3434c098fbe) (w 0x1da41df80ed00c6 0x2e3415b80a509fa 0x219c30a86251236 0x1c8429c864d0ca2)) (q (w 0x106c1218653044e 0x20943d9885b0bf2 0x18e24a81590332 0xb1c30a8c050565) (w 0x8dc5f385a2814b 0x218c052864d044e 0x294c60482c700c6 0x12341b983f7092a))) (q (q (w 0x494069878b0926 0x2dc3a38149022e 0x25449a808f17ee 0x23fc4de894100ea) (w 0x2fa43ef819910b2 0x24e450f8bf91416 0x2182031c9e90ff2 0x24dc4ee80a583ce)) (q (w 0x39c16382b70cba 0xd021b9c199029a 0x87e11b821f179e 0x29610f80a50445) (w 0xdca27ec1e70445 0x196449b8929014a 0x66416382b70cba 0x45c0a680e70fbe))))) (q (q (q (q (w 0x274418340a58296 0xc2c602897686e7 0x39c08b80a5067e 0x287c031814d0296) (w 0x27a43fc81991272 0x2fa43ef8bf91416 0x29613e887280c7 0x137419f830b12ee)) (q (w 0x194e0a5811700c6 0x79c111821f13b9 0x196449b892910de 0x194c16382b70cba) (w 0x3f449d814b022e 0x26f41f288ff0206 0x18c26e87e10332 0x168c438421f97d2))) (q (q (w 0x149411b889f0a6a 0x1f8449b88d1044e 0x29415c465397d2 0xd741fb86530cba) (w 0x24d404780d30926 0x87c0a6814900ea 0x1f840cc88ff137a 0x87e5f4806309ba)) (q (w 0xaca390c0a50609 0xc2c19f82c7014a 0x194c32e866f0e42 0x34c249835d07ee) (w 0x1d449a808f022e 0x87c073814d0292 0x1f8447f89bd0332 0x2965f4806309ba)))) (q (q (q (w 0x87e07e8a710291 0x24b4329c1030299 0xdec5e6821f126a 0x18c26e88ff137a) (w 0xb0459482c4843f 0x52449a809b01a2 0x26f45f48105029a 0x1fea390c21f11fe)) (q (w 0x87c5058721014a 0x250a052c06309ba 0x49c0cc878d02a6 0x414496876b0ff6) (w 0x5340a580e70206 0x13743f088ff126a 0x29450f8be900c6 0x1fea390c21f1416))) (q (q (w 0x89c0c78199058a 0xc4419b867b0c92 0x1d243c6823f02ae 0x1d4047812501a2) (w 0x1c8407e814d0292 0x26f42fc821f1416 0x18c26e87e111fe 0x18e0528a1f17d2)) (q (w 0x1d22052c9ed0ff5 0x90411f8871084a 0x17e604d8b24843f 0x2682390c4ff0ad1) (w 0x3f43ad47df8136 0xdec29948ff8ece 0x24e61bd81b4926b 0x60c0e581cd0581))))))) (q (q (q (q (q (q (w 0x27024a0cb81036e 0x16c24a1c19b0326 0xeac1fe497784fa 0x27464cd8888937b) (w 0x1a561a2869506d9 0x16c2216c3d90859 0x253411149dd938a 0x27b613e82b293d3)) (q (w 0x145428b8bab10f1 0x287e1208ae49417 0xdec511890f1501 0xd2c28689c0921f) (w 0xe9c1ce84909447 0x2b9603c822694a7 0x124c246802f1435 0x25040168b809437))) (q (q (w 0x2d8624a8b609653 0x2f36016802f0a65 0x245a5e7c41b1131 0x2e925f3c10101f6) (w 0x128c4624ba5800e 0xc0c0c786ac918b 0x253430d86ad8446 0xafc0808bee97d3)) (q (w 0x141c2994bf78586 0x30160cc886c97f3 0x14b21bbc37713fd 0x63c11149ff8a96) (w 0x302e21083869813 0x1da253ec40514f9 0x28e41604c0d81e2 0xc40a64a3981f6)))) (q (q (q (w 0x79c2808564981f 0x304e1de84029823 0xe1a60ac3d30779 0x8640074c17873a) (w 0x30661cd83868433 0x16ba60dc1270295 0x15542ce4c1d8a02 0x181412088ec983f)) (q (w 0x30861b283f091db 0x8a2611c4110b25 0x10345e84c258c9e 0x6644a54bd18c06) (w 0x301660287fa9297 0xfba504ca09006d 0x180c45f4c27881a 0x281650285fa917f))) (q (q (w 0x30a63a98259103d 0x2214007800b0d51 0x94c126800a9857 0x8bc10381f0985b) (w 0x30c62d08804985f 0x2c0b8816f045d 0x15458b4c33801e 0x30ca58bc231045e)) (q (w 0x443d34c338022 0x30d640b800b001e 0x5fa61bc3b31021 0xe0a61cc0930132) (w 0xd944074c3b96ce 0x72c1174c3d9032 0x15dc5f14c3f83a2 0x7440e5822c9883))))) (q (q (q (q (w 0x103c20d8840845b 0x286c0d780a09887 0x1e6c2568756988b 0x219c2568768988f) (w 0x312e1d983ec9893 0x7c2626c3b307dd 0x313e0a5822d00b6 0x2a628c10512dd)) (q (w 0x25ba629c2f105e6 0x31560828083010e 0x2002357c6af06fd 0xeb421d4c578a02) (w 0xf7c03943ad876a 0x2b221efc13b027e 0x316628a83530a2e 0x14b262dc2f30685))) (q (q (w 0xc41194c5d8a0e 0xe9c4db4c5f8056 0x10aa630c5e30bca 0x103427c4c6386aa) (w 0x8cc02b81f098cb 0x7440e58181187e 0x319e29b858c987f 0x25441f64c698482)) (q (w 0x181c55443ed88fa 0x2f22635c0631553 0x5845864bc98aae 0x17dc15085e2961b) (w 0xecc2624c6d8b82 0x31c6214835a98df 0x112c2d380090709 0x31d60f3856498e7)))) (q (q (q (w 0x2a1263bc5530a59 0x31e6559838707a6 0x31ee5a883250bed 0x2bba63ec2ed057d) (w 0x31fe0b08607059e 0x234e28088d30e61 0x32060038035118d 0x320e3ad84a30da5)) (q (w 0x2fda642c207045d 0x12744774c8782de 0x1de424f887491df 0x236442448ef91de) (w 0x3226175834291b3 0x3ec51d4c8b84a6 0xe8c5f285589477 0x23bc46c88568747))) (q (q (w 0x1d9424f883291b3 0x323614f82be97cb 0x323e245839d1561 0x3246437849f0ee5) (w 0x324e3bb849f10e5 0x3256126831f0679 0x73264bc057045d 0x326616182bf019a)) (q (w 0x8ca600c0971801 0x263c2d94c97992e 0x8ca4c7c43906fe 0x22b264dc1d5039e) (w 0x1be264ec34f077a 0x21f4629800f0022 0x179a64fc2f305e2 0x2362650c48b073a)))))) (q (q (q (q (q (w 0x1782651c4950bce 0x146c1ac8517096a 0x10343fa4ca586a6 0x99454b4ca7900a) (w 0x56c48f4ca984be 0x145c4db491f8622 0x2f9e0828be6936f 0x307a392c0110e49)) (q (w 0x138c1bf4cab8842 0x31060c48c4086ff 0x2dc238cc4e50e31 0x13944524b718742) (w 0x191e1d08646914b 0x288a5e8c4e117a1 0x180c6324a2382da 0x31a62fe8c6898cb))) (q (q (w 0x32823e5c6070f95 0xd242214ca18966 0x2ece1ac8bb28887 0x15ea5c1c0091705) (w 0x1c600457b89ca 0x31864cd8c609803 0x235a63dc18918f5 0x139437548d78bfa)) (q (w 0x1bfe0c486fe8dd7 0x2e3a394c6030e51 0x59c4a14b8f89c6 0x14f6287853c9287) (w 0x31121f6c4e707d9 0x139c5844c45805a 0x2cae2fe8b2a9613 0x29fa57ac60115e9)))) (q (q (q (w 0x137c58a4a7f8c02 0x18be271862e962b 0x309a259c4b3177d 0x13846324bbf89c2) (w 0x283e26e8a0e984f 0x287a5f1c18917c5 0x13843944a1f8c0a 0x1df6272877c8e53)) (q (w 0x2c7a4d5c09f1355 0x181433e4b1f89ce 0x15c62fe85708cfb 0xfc2632c311116d) (w 0x137c1b2840f00f2 0x2cf60158b3c89bf 0xf7a656c1ad1701 0x3418c80db024a))) (q (q (w 0xf7e101892e81b7 0x2be2657c5010a45 0x67a57cc14f000e 0xc6c19e4cb18042) (w 0x1e1a65ac2e71967 0x7c265bc739081e 0x32e61178c970416 0x29aa65dc3650a49)) (q (w 0x63c1194a6b81f6 0x302c5274cbd80ea 0xb9c57b4a4f9452 0x240db4c0b85d6) (w 0x167a65fcc99039a 0x167a660c5170a32 0xe142484cc38be2 0x6bc0d28998998b))))) (q (q (q (q (w 0x332601582c2998f 0x3182665c1251431 0x32741c34ccd835e 0x182a668c9ab199f) (w 0x5543c14cd380be 0x2c5e02d8b1699ab 0x15762968b670ab9 0x306a535ca6b0021)) (q (w 0x133c3a34cd78126 0x336e048840099b3 0x151a0cfc643033d 0x72464c4b6596ca) (w 0x337e2a585e299bb 0x33860828b290ca9 0x10ea671c09b06ed 0x6b40b7436386c6))) (q (q (w 0x104441b4ce597ee 0x2fbc15f4ce78e92 0x33ae14182be99d3 0x33b62f1829f0581) (w 0x3c677c01117fd 0x33c61268253185a 0x30b400780110d25 0x1b4a616c253049a)) (q (w 0x33ce005800f0022 0x30ec2994cf59112 0x2db607d8b6c9877 0x212267bc0fb029d) (w 0x21cc67cc85906fe 0x33f61d984c699f7 0x123267fc3b30ad1 0x14242004d0188c6)))) (q (q (q (w 0x10e42d64d038466 0x3c00881749a0b 0x1572683c5150016 0x440b74d09835e) (w 0xcf2686c00f1a17 0x2afa687c2f304a6 0x14dc2ea4d118a02 0x34565e086909a27)) (q (w 0x1234249839b144d 0x345e251837e944f 0x67a664c02d1991 0x7542ae419f8c3e) (w 0x346e07f82c09a33 0xffa68ec1af057d 0xdfa68fc05700be 0x4145fe47338e66))) (q (q (w 0x348e17a85e49a43 0x23fe239810311fd 0x349607d81010eb5 0x1d6a681c09f1a05) (w 0x2c3b7800f0022 0x2c37c4d278ede 0x34a643e8011001e 0x34ae008800b02e1)) (q (w 0x44007800b0f59 0x1c1c2d74d2d9076 0x1c1e13e850118ea 0x88a697c54b16fd) (w 0x2de2382c5af0e0a 0x269c29185af0a6a 0x19b4280819911a2 0x34bc18186930cde)))))))) (q (q (q (q (q (q (q (w 0x9f4156821b03ce 0x2de45688af696f3 0x30ac0b8830b1a52 0x3c005816f1a0e) (w 0xc7c2e389d10022 0x2a5a568c33f0636 0x2c0b78ad1057e 0x274400787250022)) (q (w 0xcfc18d831f0b8e 0x178c2fa8a7a95a3 0x17d6568833f0aae 0x2b4641b83b310b1) (w 0xaca5bcc5ed0bc5 0x14040cc8c7513f6 0x115458d49fb84fa 0xe3c0e28549078a))) (q (q (w 0x149c2b485b30b5e 0x79c4fd82230a46 0x273c46889370a02 0xacc32c89c50cba) (w 0x327c32cc19904fa 0x19e4349865d9856 0xb1c2e3857f0d1e 0xbc417982ed152e)) (q (w 0x15fc32e4b1b8bea 0xbb454b82c70b8e 0x21e42fa82f105e6 0x2c6c005850b1052) (w 0x2c6e2fa82f305e2 0x142c414865d10f1 0x171c2bf8b1b001e 0xbcc1768a97058e)))) (q (q (q (w 0x34a232ec5f505e2 0x20a443c88850cb2 0x15fc32e80110a16 0xbc454b82c70b8e) (w 0x34bc2fa82ed05e6 0xbcc68382ed0436 0x30ca32ec5f505e2 0x197457b825b1982)) (q (w 0x258c2fa82f305e2 0x197603c88428beb 0x13e258dc1e71005 0x1b3c48d8159099e) (w 0x1b4c0a285ff11ea 0x24b403980130f6a 0x2c1aa846f00c6 0xa94142800f0022))) (q (q (w 0x9ac13084050a36 0x29ec2cf859d0bee 0x17fc36d4d318bea 0x202432c88909a67) (w 0x221c67982e716fe 0x15fc44e8831112e 0x2b5a679c2c70a0e 0x18c4fd8c751306)) (q (w 0x17fc4ec4d358a02 0x22d44c98a6c9a6f 0x1dda69cc06310da 0x34ee03188731a6e) (w 0x34d44378d370ee5 0x2dfc0318d391a76 0xdc67982c70a0e 0x34dc4964d3980c6))))) (q (q (q (q (w 0x349c00780110016 0xdc6798d3905ce 0x133c3da4d3780c6 0x2c69cc6cf125a) (w 0x1e4a69ec00f0022 0x34fe3cc87951a6a 0x27ec3fc4d41899e 0x350e430886510be)) (q (w 0x21cc3fd89fb10d9 0x2dfc6a18d4110de 0xb1c2838d3d05ce 0x24b269ec063006e) (w 0x350600780110016 0x1d243c681510ed5 0x1b3c0ac80129a87 0x351600780110016))) (q (q (w 0x351e0ac81550e6d 0x35141738b7f1a7e 0x141c69e8d371a86 0x34de0318037058e) (w 0x51409f804f00e5 0x31d42ff8ad6827f 0x14b43498501125a 0x2c6948c2b02de)) (q (w 0x4fc151800f0022 0x18c01b8cf31a6e 0x141c0e8826b04b6 0x233256bc56b0a32) (w 0x34d44364d378bfe 0x8c269ac86f10e6 0x34f6003802d03e2 0x31364018c4d0fe9)))) (q (q (q (w 0x15dc2ba8ad70681 0x330a56bc5f51a62 0x3c009433b8676 0x34b41a980791a63) (w 0x414296860b0856 0x28b407d81010576 0xf6403a814b029a 0x12b42ff84f286a7)) (q (w 0x35064358d409a7f 0xd4c279896b0449 0x132425685ff00c6 0x79c67a8d41080a) (w 0xb9c6058d291a4e 0x8dc53d85070bea 0x167c130825b04d6 0xcec56b85ef0b3a))) (q (q (w 0x44005869286a7 0x6644b5c879001e 0x17fc39889370446 0x33d40f380631a82) (w 0x302e54b8d2915ee 0x1dc46a2c19913d9 0x246c69f87770ebe 0x17fc2fd88f50cc2)) (q (w 0xb1c031803719e6 0x88c32d89ec99e7 0x21bc43681e70332 0x1f8432dc8730ff6) (w 0x2dfc605818b19e6 0x96c130840506a6 0x29ec2cf859d046e 0xcec56b84c90bde)))))) (q (q (q (q (q (w 0xcee28385f5058e 0xd4e69a89af0cb5 0x2b5e19d8cc30679 0x1c7c39885cf0a45) (w 0xd4c111864d126e 0x18c43685010332 0x79c43a88730ff6 0x141c10d8b7f10de)) (q (w 0x148a1a9c063006e 0x1c7c2d789ed0b96 0x192c32689c50c2a 0x9f428081990446) (w 0x1fe4433885f03ce 0xcfa2e7c86110ca 0x446154c0b8636 0x89449183ee9857))) (q (q (w 0x8dc2fa83529247 0xd4e56b825b04ce 0x39c0828d171091 0x251418482730582) (w 0x33ce325864d1252 0x1404651898f1091 0x9cc43680e7020a 0x63c15f852d0586)) (q (w 0x1dac08e8cf30446 0x1f840f386c50f1a 0x21cc42c886f10ea 0x141c2fa835300c6) (w 0x2b5c12d82370676 0x210c1bf883286a7 0x404082860b1946 0xecc29682c301ce)))) (q (q (q (w 0x131403a818f0756 0x1acc36089010446 0x18c3378671126e 0x2ccc183498f83ce) (w 0x263e0f3898f1667 0x9cc4a68c09057d 0x1e6c2ff8aa10bf6 0x79c031898f099e)) (q (w 0x39c68b8756931f 0x1d432a814f0f12 0x17ec4a2894d1202 0x1e6c3cc85ff0e5e) (w 0x18c4c78117023a 0x27a64f485fa931f 0x1e043c985ff0332 0x2272679c0630f36))) (q (q (w 0xc244c185ff04fa 0x192c49b89290e62 0x6644484d3580c6 0x24a45994d3f9012) (w 0x88c69f85ff0e5a 0x2dfc679811d1a6a 0x263e03181e7131e 0x17fc26789d90ee5)) (q (w 0x1d3c44b879502b2 0x8dc28385f5131e 0x18c01b826b04ce 0x1b1456b825b06a6) (w 0x4644a1498f8676 0x9cc18a83131542 0x173c55b885f17d2 0x88c03b818f0a5a))))) (q (q (q (q (w 0x17fc2fd894d1202 0x1d1c433878b03ce 0x263c430882510b6 0xcec28385f50d8a) (w 0xdc1358267046e 0x2b5c12d835300c6 0xd4e06085b28677 0x2fea2e7c4250b45)) (q (w 0x10611382230082 0xcda4c7c1d11a81 0x9ec15c49d98482 0x2cce2e0898095af) (w 0x17824bbc43912ed 0x8625fdc51b0a2e 0x222a02bc057009a 0xfc41f783650766))) (q (q (w 0x284c451881c8433 0x200c0cc888a9147 0x2bba679c2271202 0x9641a04d3585a2) (w 0x352e64b8bf69a93 0xd0257dc08d15f5 0x61c5194d4d84be 0x175e2eb84c49467)) (q (w 0x1b6c3c484c90281 0x1014031860718ca 0x247c5a887889a9f 0x247e303884d0992) (w 0xf7a6a8c2e10f95 0x354e2c9858d0826 0x355625284a90d19 0xa5c2dd8bc10e2d)))) (q (q (q (w 0xcd42ec85d5094a 0x34dc2b68d549aaf 0x162e39886fd0b16 0x355612782550f61) (w 0x2b2a547c4a9151d 0x6bc68c4acb8362 0x640d14d199222 0x6820d1c223044a)) (q (w 0x7e44504d59803a 0x356e2c9858d0826 0x354c25285b70ba5 0xc3c1868ace9aa7) (w 0x2b3e120833711e2 0x68a6aec8d91191 0x230a6afc60d0c82 0x190453681a308ba))) (q (q (w 0x1a44306894d094a 0x79c567830f0bf6 0x23c416f82db066e 0x22e04589a0959f) (w 0x52a36ec6dd0a45 0x32c429149a1811a 0x1592658c537157e 0x34ca6b0c2fb0b0a)) (q (w 0x28cc0f84d63899e 0x35964e785649467 0x27326b3cbcd1875 0x49c52b409d813a) (w 0x8bc64b8a329ad3 0x245e04c89169ad7 0x14b263bc1a718ed 0x9443d84d6d8a6a))))))) (q (q (q (q (q (q (w 0x45c4b94d6f84ae 0x35ce0ae87669ae3 0x35d60c78b27056d 0x18c42b88d91a6d) (w 0xbc42f24d779092 0x2e861788ba09af3 0x2d26bdc4131a29 0xbf45514d7d805a)) (q (w 0x35fe26786cc85fb 0x18326c0c4550b79 0x15dc3d84d838c82 0x1fdc13e88549b0b) (w 0x362630388489b0f 0x245a6aec0631ab9 0x245e0a4814d024a 0x245a6c5c1211541))) (q (q (w 0x6f43068609007a 0x39c07480ed13da 0x17ec5518c7f0cc2 0x212c41180631092) (w 0x245e13e82cf0f5e 0x19aa6c6cd89101d 0x8dc5774d8f84fa 0xb3c5864aef80c6)) (q (w 0xc3448b8854961b 0x21240318b0d061e 0x245e40787f70ece 0xc4442a8a5f1b1d) (w 0x245c3fb878900c6 0x19a44fb4917901e 0x17bc2ce4a5f8cf6 0x203c6c48916961b)))) (q (q (q (w 0x358e6b18846922f 0xffa6c4c3150c19 0x512216c8ad085a 0xa8c2fb813f07c2) (w 0x4fe18d86c5054a 0x4fc3c481591ac5 0x212420d806310ae 0x57c699413f8e8a)) (q (w 0x13243a2841b0ece 0x1ec40318849027e 0x214c12c824d04a6 0x4fe48b885704b6) (w 0x344a456cc3f1b09 0x30fc3d84d138bfa 0x29441a18341063e 0xcfa09fc13f122e))) (q (q (w 0x9343d8831b05e2 0x133c36d4d6384a6 0xc7c62d87b09b0b 0x4fc6b183410636) (w 0xc7c3d8413f922e 0x358e2e08d78922f 0x14126bcc4690dfd 0x7c114852703ce)) (q (w 0x18ec31380f9002e 0x27b413a827b13de 0x14160cc82b3056e 0x148c293838f0a91) (w 0x364629a85ce93df 0x16844ce83dd06b5 0x8e01185a487bb 0xb5616a81910565))))) (q (q (q (q (w 0x7940cb8191137d 0x239415b4d9383c2 0x28160f38a049b2b 0x29760a58a5d0251) (w 0x215413e8a0510a1 0x212430380631b2f 0x203c09f87dd0fee 0x366e09088469b33)) (q (w 0x276a6cec57506b5 0x36042d94d9f8b7e 0x1c5c2818d818b5e 0x1834309863b1b43) (w 0x369616682c91b47 0x2654554845d0b75 0x184c38b8505095a 0x27b417d8223047a))) (q (q (w 0x198445d871f120a 0x6642fd872f129a 0x1416186830f0c0e 0x110430781e51b15) (w 0x16bc2d985b7017a 0x1a2e345872d138a 0x35dc50f8a0d0acd 0x3e43078161008e)) (q (w 0x140c0f38aa10172 0x18ac31d86f70d16 0x65c0bc860d0c26 0x1a0c33089ed05aa) (w 0x1cb42fd8aa30dce 0x208c282885504fa 0x1f743fb87af1096 0x21243038063027e)))) (q (q (q (w 0x203c6cc830d061e 0x29ca282c95710ae 0x16f4423845908ba 0x5c30780bd0b62) (w 0x89c38b81e505fe 0xca40bc86130446 0x27b415c82cd0656 0x2534330885504fa)) (q (w 0x66439685fb138a 0x18c3d7884b1046 0xc3418788490c0e 0x13f46d2462b8b8e) (w 0x9f418782b30652 0x183c08f884689fb 0x140c0f38aa11b36 0x184c31d87171b02))) (q (q (w 0x65c0c881790c1a 0x27144a6866109fa 0x215413e872d0bf6 0x1ebc42588230c56) (w 0xc3c424860700c6 0x366428285c7061a 0x4fc3ee87f7101e 0x141603a89de89fb)) (q (w 0x79c18382291b2a 0x24a44a6866110a2 0x18ae0cc872d0bf6 0x281a48bc31b122d) (w 0x23944f6495794ea 0x140c2dc85ae93bf 0x1b1236ac6d502f2 0x1e245518a07858e)))))) (q (q (q (q (q (w 0x1b5430781190172 0x7940f089df032e 0x27dc502830305aa 0x2714330885504fa) (w 0x18ac39685fb1252 0x1fdc3d7884b1046 0x13f4031813f0fba 0xb5642488570bfe)) (q (w 0x1f740318d970fed 0x17d44298603027e 0xb5642484fd05aa 0x18ae0fd81e10445) (w 0x253455085050451 0x270c4f649df8bf6 0x215c2ff85fb0cc2 0x1bc431e836c941b))) (q (q (w 0x164c6ad840d082e 0xb921b6c6030a4a 0x18dc020866501d2 0x89c00b836d0a76) (w 0x79c3f482910332 0x27b415c82c713be 0x198438f86fb0c56 0x17ec397861d129a)) (q (w 0x171c2fa88530c06 0x66442a827d141a 0x1fdc3d7884b1046 0x2124031813f0fba) (w 0xb5418584fd064e 0x2124506885485cb 0xc5a1b6c7f700c6 0x3e233ac6750232)))) (q (q (q (w 0x18a43068297132a 0x2404002860903f6 0x208c5ee85050172 0x19844a687af1096) (w 0x17fc39788bb0bf6 0x2a844288d9b11ca 0x1642a827d0bfe 0x16c436b85b90c25)) (q (w 0x1b5434580bd0a06 0x2a8a07cc72d138a 0x1b5430780f91386 0x140f381e503c2) (w 0x65c0c8885504fa 0x17fc39689c506da 0x1ebc425882310ae 0x18c09f87dd0fee))) (q (q (w 0x1617282d51092 0x20207cc6d71b41 0x164c206841b002e 0x184c0e181c7044e) (w 0x79c0f280f90c46 0xacc15c829113be 0x27143d7884b0c56 0x17ec330894d0e5a)) (q (w 0x206301861d0df6 0x3e62828b3b0449 0x184c18a86c50f11 0x151a1b6c7af1096) (w 0x80c2c8858d0726 0x19d4511462983f6 0x36046cd86290c6e 0xa441b686e50e2e))))) (q (q (q (q (w 0x2a8407c82fd058e 0xc9c3fb87af1096 0x17d442985c70616 0x1bec2fd894d138a) (w 0x3e63968d870c3a 0x184414880bd17b9 0x16bc2d885030dae 0x7940f08da3052e)) (q (w 0x65c0c880f903ce 0x19846c388550102 0x208c39685fb138a 0x18c3fb87af1096) (w 0x1f7417285c705aa 0x17d44298603027e 0x1642484fd000a 0x214a040c46707b9))) (q (q (w 0x79c6af40f984c2 0xba417787b0827f 0x18e435b84ae85ab 0x168c2bc8b8a85cb) (w 0x109c63842fd8b42 0xc0a17ec2fd06db 0x2fc14043dd83ce 0x244205fc3070606)) (q (w 0x317c5f742818a6a 0x6bc5fe82bf192e 0x236405d8a7e895f 0x1c6c33d88570ece) (w 0x18c42486070c3a 0x13f628085b28177 0x214a2bccc971641 0x211a315c80f0176)))) (q (q (q (w 0x1a0448d84f9099e 0x31ec3c48311066a 0x168454485dd080a 0xb546b788ad0b3e) (w 0x1430382c705d2 0x1a2e18588b68ceb 0x1ade264830b0bed 0x179424a8a6d116e)) (q (w 0x35bc5c985c10b2e 0x144298607046e 0x178c6bc87b08dab 0x148c29a8b930bce) (w 0x2154280872f0e3e 0x352c427818f034a 0x19d442886d5095e 0x18c00288530c56))) (q (q (w 0x18ae40788490c0e 0x212430382c715dd 0x1c6c6ab83388ceb 0x35aa36ac6070cf6) (w 0x32c23f4c005035e 0x924122830d1b06 0x1c7c19c83350a02 0x1874397867b0daa)) (w 0x1ebc425884f0a6e 0x215c3038005055a 0xdab 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14362787926),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(17,8892393607401084952716),(19,13423141001),(20,936858133631975564),(27,11677712430),(32,3367548648892260790728930442054176270729756678),(37,129660024460957366941220875),(41,1121523315976560841),(43,584376614251204040031361687691),(49,95),(56,923333041904107668),(64,8892357585753643548848),(68,792729752825897095),(69,1040445877024596103),(78,932341341274325127),(82,100062001111097),(90,1049465169229701254),(93,9150670545723649957920),(95,6368958896100940936211556945182760),(107,100067437764751),(108,61479228978961233119319965065135325250),(109,7121258458552978268304),(110,727942899128487870845396770822),(111,38690090848697360352739384),(124,7896075755594160406614),(137,2596448044912654372142095438118944),(152,212523165492200682788326650029407069528578917757329434),(153,819741454247182390),(159,411078879733990671016301315874389947121698),(178,80273610948643),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194621209362531),(207,2028374673607142817089751238328326),(208,10847144907794660253702),(209,747804643539490373091471999016),(218,8523413684433464967302),(219,1035923583082487942),(220,1035927981128999046),(230,12081062034),(233,932341891634348177),(237,13355929156954645700650),(245,2150183021712667094620374800023562),(247,11678351531),(248,11544125578),(254,9150404751430072582169),(268,827013462945659626067772170254),(271,7711671320714378879023),(278,833262149740863630),(320,1040455771018879081),(322,136355885252788),(323,12215279762),(327,112443752355270242096283730),(329,819708462119526429),(339,1121523863249158325),(340,2596428235151942711924780267995153),(350,828762946816860199),(362,9187442420744721891414),(370,2434136767347830231678982132613144),(382,75264524628591469214933137),(413,16175136961),(422,14794739153262386675778),(425,13651108582381641228307),(433,17115838912022541379696567684838801414),(438,1085492868750647441),(439,6937391252185562137352696987500616),(440,12027736550504451858438),(441,166580038483994),(443,1085481323139809415),(447,12618090910408166268950),(463,1121528813870252208),(465,70428415436174596618125454),(468,1040428282691272873),(470,2028466291749516073564784185065478),(485,869290946491195534),(491,114363102478481),(494,1414189110893363247),(495,18112759891526742782501747786997104674),(502,26599578134329822517215302),(529,1026937277300465809),(534,8855432564711244300430),(541,2028466291749516060052333485178886),(544,12470404365078758055954),(545,282280555275775397087943393298),(557,96768768458795),(599,1040432681274704047),(601,136903627759817),(603,136354006196424),(619,247616118703174372530829410332),(623,100949106403997718168330257),(638,13651108587333000773682),(641,194620672491619),(642,1812127759),(643,227),(644,136355079839911),(655,1121523315976626377),(663,1228827),(670,2454431560583041301546289728946210),(671,13208413748962376736809),(674,13282160193960348811304),(675,13282196222757367775272),(676,13282196226605859799080),(678,132506990485703),(684,1080992019110232232),(685,1117020816129196200),(686,9150666051479267508390),(696,500915750973232424705161973518060919259202),(697,1639371844329504812),(700,96768768704678),(701,38689869442725882091987023),(702,131957301805228),(709,4516075147381180320136945582605360871556792352),(723,118761685942470),(733,1675403390463148084),(734,1675405039931916340),(738,64685206127272410331078795),(740,74962256293719262833090758),(743,1085495067438088337),(744,911162559004888571988586995760),(747,28413151371721600210911258),(762,16712081601),(764,13893034119),(765,28992077918),(772,14351864145614343323654),(773,8486466158039661658246),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,3449143),(779,1400676665629884486),(780,2810167),(781,3547451),(782,27717009502),(783,14499591230488700059682),(784,3350797),(785,3350799),(786,3514641),(787,3186967),(788,7464818089662154145019176805572648),(789,7896071250890927554592),(791,12618090910408166268998),(792,3186971),(793,3514653),(794,127008090284167),(795,14794739135668052885538),(796,14499591248083033849922),(797,3187043),(798,3187015),(799,11745312907),(800,3186983),(802,3350823),(803,14564319433),(804,3383599),(807,20335034462),(809,14429569159),(810,118209782169742),(811,3383607),(812,19940752691209069401735408180477222959),(813,8486321981818891796527),(814,927804198555361295),(816,3547447),(817,614054529363309102598229131288),(819,3350841),(820,3383611),(821,576512433376870426),(825,66526493745207),(826,7896039726791302586400),(828,80273610948675),(830,299615645461891771489036132384),(833,3547457),(834,3252597),(835,2028448957264014187361744988487686),(836,14647165200672710262850),(837,6973445772295922909216),(838,14942313105852063088706),(839,80273610948709),(840,15052993570294320398402),(841,1035908187906162790),(842,247614002861602096447494873094),(843,2332724719933924086383570313297926),(844,3023183),(846,2941263),(847,3481935),(848,3514703),(850,3187027),(852,80273610948722),(853,3383639),(854,777517625359825727984834568234),(855,21269980649851854681295169527417667606),(857,3514711),(859,134156257042493),(860,3383643),(861,3416411),(862,3039579),(864,3514715),(866,12953518237),(867,1080944184179867760),(870,12765570287955625000989),(871,702641815480746012),(873,1116972981198831736),(874,2765605499954505597417015935954243704525799456),(877,4722803383716721328160),(878,4722834913862318014502),(883,3416427),(885,32342381650910976496230442),(892,80273610948714),(894,3481969),(895,8892375597952793968813),(896,1544765462205054998),(898,287236849347309189185243791398),(899,35063092006408789804113967),(904,114363101438023),(908,100949254004974105169363023),(910,2454451367624149564049094705676313),(911,3449191),(912,1630427866859126826),(913,2842959),(914,1026919683100868776),(915,576512433376804890),(916,508960090381549647),(917,3383631),(918,27918336094),(919,28186771550),(920,28455207006),(921,38689869402193485445652502),(922,11806492703664302719005),(925,23287824478),(926,72846340947973834312122568),(941,80273610948632),(958,4722848418613416312911),(959,2974031),(974,136903694680245),(975,8486479672687237652682),(977,819735405792378934),(979,864771402066083904),(980,1085489020191482032),(982,927821796849270862),(984,963869287847886934),(986,80273610948698),(988,869293695404081198),(990,1085494518957547718),(991,125903880405126),(993,1035943925054292115),(995,21542994014),(997,11806353092076122865689),(999,74962293182703809416765640),(1001,1163291),(1004,1121528813870399686),(1007,127007553347719),(1009,1121523865061171369),(1010,13761568335255637671942),(1011,9187582063123053093072),(1012,614088082847702617577586286678),(1013,13892763793),(1103,783705507583754289),(1104,1639370194860736556),(1105,8855301942176215605295),(1106,103367400792108542938767439),(1107,196819561537603),(1108,196819561537571),(1109,125359158403281),(1111,132504104698029),(1112,2941231),(1113,1117019159009239136),(1114,136354877718617),(1115,4722789856972772868128),(1116,136355548889177),(1117,3449209),(1118,316949224343213728106459562016),(1119,13577312604388730871887),(1120,2596448045819348736853068325781536),(1121,13872496542763753201752),(1122,113643749955257344492838937),(1123,972895730300936330),(1124,4722911482202540408888),(1125,23690477662),(1126,4722803383716452892704),(1127,8855473062466563088465),(1128,3481959),(1129,38689869460746878073749542),(1130,4722911475605470642232),(1131,4464634545523806421080),(1132,16644751449),(1133,100615380738099),(1134,74962256293719262832951494),(1135,972895730972352647),(1136,1026940026280878283),(1137,8412692695292820635790),(1139,4722875446808451612720),(1140,11142297321521979711530),(1141,269902968788123804504984715298),(1142,34156139369243293977493518),(1143,16643727447),(1144,96718788444595699400957984),(1145,1080949679992873053),(1146,28723642462),(1147,1080949679992610877),(1148,114363101986887),(1149,106389641527148872540037137),(1150,113811266068646),(1151,118207634554904),(1152,1360145914559586318),(1153,8356652372349728772538716756770848),(1154,11437526296992653131814),(1155,1080959577744744497),(1156,132506722082992),(1157,2629947),(1158,1121528814205984944),(1159,8523422700980246069390),(1160,1044962122311065775),(1161,559606930624056423382736355374),(1162,13892968602),(1163,963876435814318166),(1164,6715272446999947296814),(1165,3514721),(1166,240188780772721979183956623392),(1167,4482942421193703378917407089762352),(1168,132504104665257),(1169,232756908816962640674497576974),(1170,2892123),(1171,2842939),(1172,3416379),(1173,12885958746),(1174,80273610948704),(1175,2028448957264014187371642338213922),(1176,1040449725382910154),(1177,78621121822766),(1178,1040455773166624934),(1179,3481903),(1180,69823804979453883109982342),(1181,657604169670852686),(1182,78621524475950),(1183,7822338331537795268742),(1184,8486326528305781686406),(1185,2089335797133173826439968242941962),(1186,3449175),(1187,8486326530506415587462),(1188,819708464468779062),(1189,38689426680315922522431502),(1190,3547439),(1191,118761685434515),(1192,2810191),(1193,106115489980589),(1194,12953444525),(1195,1085497268072161446),(1196,1040432131183337622),(1197,1117010367546597430),(1198,316941969755201819257287737366),(1199,1116998272918749241),(1200,13892796555),(1201,16174817453),(1202,113811266068650),(1203,14315123807345938333762),(1204,1040432130981970062),(1205,1035926881885814886),(1206,864771402401169472),(1207,824241204979908742),(1208,96217603424395),(1209,113811198787734),(1210,1085473625686343855),(1211,13651113095329869389879),(1212,316932297315451575566598406158),(1213,2892111),(1214,2842967),(1215,16644964481),(1216,16644571265),(1217,136351656714294),(1218,221199),(1219,1035891143059628115),(1220,126450683011155),(1221,85769557909565),(1222,13208413754460270542886),(1223,833264898989719648),(1224,63228831621216),(1225,136354877939814),(1226,13872496542762679066649),(1227,972895731307430035),(1228,74962293209726508034556072),(1229,16711983288),(1230,132505715417264),(1231,1116992769656299574),(1232,11745312913),(1233,136351858475181),(1234,96718788228417968880746513),(1235,3449203),(1236,3039547),(1237,113812742463626),(1238,113812742193290),(1239,132506721296433),(1240,7084382987553988771984),(1241,1035927975893524519),(1242,8412683685340961161351),(1243,1080992019110232231),(1244,15200693613227128848416),(1245,963823652343128097),(1246,936862535235256395),(1247,2028404385074964498368057458114566),(1248,2028404384168011861222355525255174),(1250,3416435),(1251,1360145914492403726),(1252,66526896463929),(1253,2941243),(1254,96218408665226),(1255,3481963),(1256,15369437304),(1257,136343804387383),(1258,38688024574640084572438554),(1259,1116988373153439787),(1260,96718788444595699669393440),(1261,1085492868750647503),(1262,1878064824006098994),(1264,13208332681418425950255),(1265,13892763783),(1266,172634801668122),(1267,96718788480624496352821280),(1268,4722789847626051567654),(1269,1666395090623021111),(1270,1396179110161997862),(1271,891425031574052344718489354278),(1272,136355885293748),(1273,103915594293390),(1274,96218677321870),(1275,1414193508939915290),(1276,1630362445917274159),(1277,34760602292582298771972143),(1278,7121204400513036157064),(1279,1121528813870399654),(1280,35063092006408789468790858),(1281,1670894292203814954),(1282,4722848419710847303727),(1283,12953296953),(1284,93698170950993854387904562),(1285,125908511481958),(1287,3579078226248617820189),(1288,106389641527148872540094481),(1289,1080943079768596527),(1290,136905573990505),(1291,9150449786876590481433),(1292,12282183827),(1293,8486470663288824971407),(1294,8486470663288824971398),(1295,96718234826095207838384153),(1296,1035928531287302278),(1297,29922832695026112912244742),(1298,118211594215559),(1299,8412710711340798935190),(1300,114363102478511),(1301,74962293209726508034818248),(1302,13691871387),(1303,1026938926433427591),(1304,100616455241779),(1305,1116998273120690314),(1306,1026942225236975816),(1307,105557411618859),(1308,12349530259),(1309,12282282131),(1310,1035933475129811008),(1311,136904768684149),(1312,136903694680169),(1313,136903694032953),(1314,75264635363109006095352008),(1315,136904768684245),(1316,1121515066820534441),(1317,96218408665227),(1318,1914089222441615402),(1319,72846267097939447437975686),(1320,12953493680),(1321,128107534688406),(1322,1116998823077920948),(1323,10335953035),(1324,136905573728361),(1325,10403078286),(1326,10470146186),(1327,1445718706331508762),(1328,963886330949066886),(1329,977398780709625990),(1330,2028466290842674116885172300431366),(1331,136905573990569),(1332,869290946759630990),(1333,8412544060559849750675),(1334,4722803383716721393696),(1335,4722789871818260496410),(1336,1040449725315375251),(1338,127007620407462),(1339,916185041101089603360561643547),(1340,73752592532275843088703636),(1341,1085497268139204777),(1342,132502963167313),(1343,7626978365443625745080110658355225),(1344,1040449725517127830),(1345,114363102093451),(1346,114363102494918),(1347,287236849347507371761057022026),(1348,132506990485680),(1349,114363101986891),(1350,1085494518957400233),(1351,871548477747684348346489184288),(1352,1035925232752582790),(1353,11806492703664101392409),(1354,122105197422654854925770786),(1355,819754099772031030),(1356,12953452701),(1357,113809789468811),(1358,113813011087499),(1359,9187577559523492823249),(1360,576512432705716250),(1361,4722789852024635015190),(1362,38690090763120168722120729),(1363,132504104698001),(1364,3579091739248066830361),(1365,114363102478471),(1366,12953452601),(1367,1950088878576943126),(1368,8486475169637500305608),(1369,8486466158589753508040),(1370,1121523865061089449),(1371,8486331036855090659496),(1372,75264192600716640590938286),(1373,15571148998),(1374,289712427268365160154757873716),(1375,13208413754460270772294),(1376,950360688727310483),(1377,1121523315976634537),(1378,1044962122311065769),(1379,1121523315976364201),(1380,8560329705974331457736),(1381,1040455772629491847),(1382,1121530463808970968),(1383,1267249140149159756276875935785495792752085476978469556180699196964896),(1384,113256879095883),(1385,316941969865886788396133883930),(1386,106114683740217),(1387,1396146123604934675),(1388,100949475365906288218857546),(1389,1040450275608510671),(1390,1121528814205984976),(1391,10403102859),(1392,1228939),(1393,827009236169686802115452338255),(1394,11142189231282564939793),(1395,4722789871818260430877),(1396,16617114724944771795730637837180223498),(1397,120956816359563),(1398,106114483200145),(1399,797207507151290400),(1400,262474119589653374185372729350),(1401,123616539322239865447612450),(1402,596758433233301074223644999712),(1403,810743601982406702),(1404,85771974459527),(1405,132502896590993),(1406,1878060425422848074),(1407,828762948696940713),(1408,12953452605),(1409,1085463729074946190),(1410,8892393620597372199057),(1411,12953550905),(1412,2170475350252355925755882562535503),(1413,8486322025257252274310),(1414,132506722214096),(1415,69521130771167260804972683),(1416,8486466158589753524424),(1417,6775131975356348764950071230414920),(1418,12618009843415447429145),(1419,792729752087707787),(1420,1666466560019808338),(1421,100059182391339),(1422,2271889873848535090615370251567138),(1423,284758853980834210783664201807),(1425,10067517575),(1426,12282085511),(1427,1163287),(1428,8486326528305781686415),(1429,124526480408516941180502096),(1430,8855306451275415355536),(1431,1261591),(1432,221207),(1433,134703060787329),(1434,1085495067505336465),(1435,118761685434451),(1436,1035944476689227950),(1438,118211594018951),(1439,128457260727661745998151750),(1440,1085463728604979342),(1441,1044962122311000233),(1442,511805949951477851509452113648690531991618),(1443,12322848430735546228806),(1444,67963555842068352477073370509482319890),(1445,783712103579369505),(1446,1000292125438272184708288053282),(1447,1002761658545695085601533558850),(1448,125359158263965),(1449,1666456664415027250),(1450,16644776141),(1451,13466573562360965169186),(1452,114363102445743),(1453,222108463186019),(1454,68915893012521213693763723),(1455,136354006204615),(1456,118207567044679),(1457,1630361895557636173),(1458,2434149150677748454006948261855266),(1459,127008761258150),(1460,119311374590152),(1461,15200693613226860347424),(1462,101167351947411),(1463,14564376781),(1464,14430118089),(1465,127008090284233),(1466,16617195862012337906097615703833329682),(1467,11806749443478283321376),(1468,136904768463032),(1469,1121502422705299632),(1470,1261583),(1471,8560329705972183711912),(1472,100616455241874),(1473,15503646855),(1474,1121523315238314134),(1475,136905572950073),(1476,15975713604136641888288),(1478,1121521666105204940),(1479,27506309415048039130251290),(1480,8560329705974532849870),(1481,136904768413877),(1482,123314123368387317909225538),(1483,4722888963654916227154),(1484,127008761233513),(1485,544757697290793402271590924428),(1486,13892796561),(1487,7084346957107501006992),(1488,136902151151773),(1489,1085497266528559277),(1490,117659959222411),(1491,1080992019110232241),(1492,819750800968704143),(1493,1044962122311327951),(1494,136902151209143),(1495,13208765036330985783399),(1496,9187564044322335940742),(1497,1121528264047395029),(1498,10537320595),(1499,14429692051),(1500,66498447057536491931697290),(1501,1103507267192979656),(1502,16616688715104353167133541411229655046),(1503,12322934001327489499150),(1504,123616834470152191827386402),(1505,1026942225639629000),(1506,972895731106373779),(1507,9187564043225576104141),(1508,1121528812326559913),(1509,13624262795),(1510,127008760782983),(1511,1080926589241925649),(1512,34156139369260888915304480),(1513,871548477747684348347026112544),(1514,1634898480936575074),(1515,1630433364417462314),(1516,1630361895557480459),(1517,114363102445713),(1518,1396179110161997846),(1519,14564352146),(1520,8523373161384344993938),(1521,9150670557827942441133),(1522,963883576465236046),(1523,100615448510550),(1524,130873009199294453656182826),(1525,968389931650171026),(1526,968356942811578464),(1527,98416425255046),(1528,788223404419432497),(1529,8486322025256245641350),(1530,96218408771726),(1531,101167352037514),(1532,15503769766),(1533,16711983320),(1534,1040432681274695830),(1535,788210208669253766),(1536,7933036814229268979851),(1537,9187577559522083479729),(1538,1035927976296177703),(1539,53332354277409),(1540,1360178899908419626),(1541,12953518261),(1542,49483862171671),(1543,11208343687),(1544,13355960682703672369199),(1545,932357286340444298),(1546,14832722058),(1547,1049465171377447046),(1548,1035947225669755014),(1549,10537255051),(1550,13651113095330943262770),(1551,1121528814205796553),(1552,100949106390486919353589774),(1553,111225898279992691517685777),(1554,4722789847075960176654),(1555,12987016787981905813536),(1556,797233348962942992),(1557,1026919682631073906),(1558,69521647212432485109850214),(1559,851277098341679242),(1560,8707800051580771631158),(1561,8412526042313250930856),(1562,864790096045736000),(1563,864749957629435968),(1564,99517547561103),(1565,8523413693231168536710),(1566,8486466149785069477952),(1567,12416573609),(1568,1117025214175502509),(1569,1080977166776803345),(1570,4361238061868040971532107659731082),(1571,1116978476005138460),(1572,136345952141401),(1573,100949253964441708053258310),(1574,827006212637382408263510179854),(1575,833262149875081358),(1576,968374534997622918),(1577,9187505475537685807239),(1578,968374534997680271),(1579,8486321992267675230262),(1580,127008962691278),(1581,136902151110825),(1582,15571148966),(1583,96768768532615),(1584,9187577558973266985127),(1585,959381633421082768),(1586,4722789856971967430685),(1587,111225898316026438285582384),(1588,111225640025577860217970735),(1589,436899747295928345),(1590,1121526065158389941),(1591,104576031423286146071388186),(1593,69521204589671502350762184),(1594,1630362445917470767),(1595,1121523315976298665),(1596,69521389052606440527167622),(1597,1099008064873668765),(1598,1121502422369714342),(1599,3579091724402445123609),(1600,118761685573767),(1601,9150242661980829327447),(1602,851277098341736614),(1603,828762946549137542),(1604,106115154444457),(1605,106115154436265),(1606,1103483076057931942),(1607,8597218685024632193230),(1608,7114268759),(1609,7651139671),(1610,106115221545133),(1611,96768768655499),(1612,101167352152230),(1613,128104850071694),(1614,113812943519882),(1615,1121502422503882858),(1616,1121514518809747640),(1617,127557711626329),(1618,16711983318),(1619,8855364996965891448886),(1620,7121262966551994310710),(1621,1121528814205788361),(1622,824254949143756935),(1623,13208386729564038815782),(1624,7261830583424573286802588852142120),(1625,106115221594288),(1626,106115154485424),(1627,7600761199081552486428),(1628,130303940485286),(1629,13208337187767973437478),(1630,96768767614991),(1631,69520023853918002529812648),(1632,16175112368),(1633,132506721951920),(1634,69521204589668203077222534),(1635,614091105974070521880817033383),(1636,101167351849095),(1637,12282208403),(1638,75264635363083714307678375),(1639,69521130766659259036942470),(1640,69521130766646064897409158),(1641,69521130766643865874161798),(1642,7084252339176946802713),(1643,11745337483),(1644,648571678896660496),(1645,936862535235526801),(1646,828762948831158441),(1647,1121530463808970936),(1648,8486470648443270545554),(1649,132505044328583),(1650,828762948495360138),(1651,927820695659610193),(1652,6789226069126523469958),(1653,828762948898177171),(1654,9187523484988258820246),(1655,564555066033151200969620537478),(1656,8412584591307564245134),(1657,11142869348493644128270),(1658,1116991675178483832),(1659,100615649910926),(1660,12618536779965952360470),(1661,1540348726748053526),(1662,104576031423285595711594522),(1663,13355924648408021327914),(1664,1103500670391722134),(1665,9150634513636217192623),(1666,13651113095330339184727),(1667,124806650757288),(1668,74962256293718160435437736),(1669,68915413320611904489603206),(1670,8412526040113757872262),(1671,1121502422705234089),(1672,108203325485551235583762502),(1673,13872496542763753201720),(1674,18777373889419200718953653516160606242),(1675,103367622207080622914215958),(1676,74962256293718160435454127),(1677,968375087236792467),(1678,1040432681274720431),(1679,114363102224523),(1680,1040449723772100783),(1681,75264635255001721230229672),(1682,100615448510488),(1683,98967590600728),(1684,98967590600810),(1685,8412526040113959207050),(1686,927840490828922958),(1687,75264524642109965081100456),(1688,564555065922452710034360025104),(1689,4464548966684787605536),(1690,38690090763108074094198816),(1691,4464548966684519170080),(1692,702641815480746077),(1693,66528104644640),(1694,792729753228730503),(1695,9150620988537844391975),(1696,98967590600800),(1697,85771571429409),(1698,11437499296285676986415),(1699,79171347030045),(1700,106115489980561),(1701,828762948562706598),(1702,106115489964177),(1703,35561088376365666380178827509206745120),(1704,11806461196059701379097),(1705,18883777949271315518714600499899751568387394980972020831158306),(1706,7896017208799139078230),(1708,10847144907794660253719),(1710,9150548901257060188216),(1711,411078048925814595148352666896638757109794),(1712,896302744545095595916033155121),(1713,136903694753973),(1714,1914089222441812010),(1715,8523413693231168536719),(1716,10537279627),(1718,127008760971369),(1720,113811198754843),(1721,963817603619627025),(1722,1396207703235690551),(1725,153824247165813226898073070772647151149090),(1726,1049465169229701263),(1727,12765583799854018740253),(1728,112443752355270242096021554),(1729,10884029392041627942946),(1730,38689205319406831364472861),(1732,117269494126181939113377821),(1734,117660630130774),(1735,4722884448507866308634),(1736,1085481321462112361),(1737,247607957162471253891663323170),(1742,1085497817626738888),(1743,9187582063122516156623),(1745,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214436a86750fd1 0x2124031880f058e 0x215233ac7dd0c56 0x22dc48184171aa6) (w 0x212c41182370fd3 0x187438d86fb0f5e 0x116c05f47f78c0e 0x32c441985010122)) (q (w 0x1d142c58643081a 0x92c19481790c3e 0x1ebc4258823048a 0x14dc00287dd055a) (w 0x17ec30d82db05be 0x181c031872f0e3e 0x1c6c3fb87e91092 0x187416f82db0df6))) (q (q (w 0x208c42786d50a6e 0x181c03187af1096 0x346205fc8571092 0x142bf84af0a0e) (w 0x203c33a8851017e 0x183a05fc7dd0c56 0xee429185210042 0xbec2b285690b0a)) (q (w 0x5e438b8d8104fe 0xcd454982491782 0x1b9c4e2871f0672 0x1874396872f0cf6) (w 0x213c42a88470a02 0x181c3d7884b1046 0x1d9c16388510b8e 0x116e00282d503e6)))) (q (q (q (w 0x141c37e82810b25 0xce43a2867f0836 0x1430382371aaa 0x92c20d891e8503) (w 0x30ec2fb80910e8a 0x24445b38bcd0bba 0x8bc65c82070a0e 0x116c0d782810466)) (q (w 0x1416382e905aa 0x15641d385e48503 0x2e5222dcb930b82 0x184c4668a6d0826) (w 0x2e5c2f38277092a 0x14e429d81f30b5e 0x148c3d885b50a6a 0x32640c781a518c2))) (q (q (w 0x15fc3d7884b1046 0x1cb44e28855000a 0x162e427872f0e3e 0x14042c5818308b5) (w 0x18c002884f10aa 0x17122c5c57f1092 0x25a402d80511a9e 0xe0c1388bef0122)) (q (w 0x14cc0c3829b0066 0x141c64c8ac716ce 0x2ff425782bf046e 0x2144140858b035e) (w 0x1f74315857f017e 0x21243038063000a 0x7645624051901e 0x9c63e388f0817f))))) (q (q (q (q (w 0x17542ec84590b75 0x11665ab85728503 0x240c2098417159d 0x1c6c05d88530482) (w 0x212c411861d0cf6 0x18c00282ad0f5e 0x214442b88490c0e 0x162e1e285728177)) (q (w 0x16ee3738c750ad2 0x1bbc0ee868316ed 0xe0c27f8c750072 0x14b4298856b14ea) (w 0x6ac2cf85a30b9e 0x11bc14240398a9e 0x2ec40741dd828a 0x64c22c40bb80a2))) (q (q (w 0x31d42b48223078a 0x1cb439886e7126e 0xc3c18688550a02 0x15fc3d7884b116e) (w 0x1bdc2b9438383ce 0x31d42b48613078a 0x1cb450286e704ee 0x1ebc42588550a02)) (q (w 0x8e411e81e70afe 0x16ec396446f8706 0x184c37b88550a02 0x8f411c846f061a) (w 0x213c42881e70706 0x15fc30387af1096 0x15dc01c87b08707 0x8dc11f890d0e8a)))) (q (q (q (w 0x142a58b93116e 0x367c63d403990a2 0x15dc56e854d1592 0x141c563852b0f62) (w 0x2e4c01c83110f12 0x18c42683830a96 0xe600288490c0e 0x1a2a1c1c607116d)) (q (w 0x3602237c2410c0e 0x184c13f84ff8e2e 0x88c0df80431286 0x24dc19c85691202) (w 0x1cc433d86e7138a 0x2154280861d0e5a 0x79c3d7884b1046 0x213c45b830f061a))) (q (q (w 0x214442982410b8e 0x192433486ac8b77 0x90430383370cf6 0x1416a885103ce) (w 0x1d41ff88328b9f 0x23b45e883db07aa 0x12542fb856b0afa 0x14d42a885e516a2)) (q (w 0x2b1c3d88b930b82 0x173c18887890a0e 0x21440f3884d05aa 0xe4429846f0b76) (w 0x18c4248607000a 0xe0e120838285ab 0x179c2df839b0969 0x19ec19c82c70bc6)))))) (q (q (q (q (q (w 0x14ac0c782230c92 0x90442486070a5a 0x1d12237c03910a6 0x103420d883317b6) (w 0x192437d8593080a 0x32640c785290446 0x14d42a88c7b0bba 0x14424860708de)) (q (w 0x61c01c88530482 0x173e303864e88df 0x16343818b891931 0x88c0c7852d0a6a) (w 0x141c237856b0b9e 0x61c1c183110f12 0x21440f385bb05aa 0x2ec01c88530482))) (q (q (w 0x181c031800500a2 0x239a01cc80f1092 0x1d40a640518a6e 0x15a205dc94d1202) (w 0xb56280872d0dce 0x203c42489bb0071 0xa6c15082be8073 0x11be1d989f88707)) (q (w 0x14b22ddc1a51931 0x24022e7c1e71812 0x203a1b9c1e706e6 0x245c6a6462b9ae6) (w 0xe417382eb0f62 0x99448b464f800a 0xe4327833f0686 0x19a603c82248c9f)))) (q (q (q (w 0x2262298c35d0a61 0x103c422467584a2 0x19fe27b84f9093a 0x1a2e54b85571009) (w 0x1ab61a283490905 0x1b5610a820d1219 0x19fc27b849d0ea9 0x1e6c65b8bd28cff)) (q (w 0x20042a588048e07 0x1d0c20687508f5f 0x103c3a647dd9886 0x1fde24f87608fd3) (w 0x168a456c40f1069 0x2396212855704d2 0x7f64e981fd0ebd 0x239e4e98a170ec1))) (q (q (w 0x1d1a298c18f0a61 0x90445b48ed881e 0x26ee0078d2a923f 0x18ba4e1c1c916fd) (w 0x106c40249df86ba 0x221461549f98e7e 0x19fc2678702941b 0x203403c87408cff)) (q (w 0x285e1ec842a8e07 0x1a42539c6090de1 0x326226ac4d509a6 0x143c2e94a758356) (w 0xc3c0bc45d38a26 0x22dc34682db05be 0xb0a562c419134a 0x89c19c818f058e))))) (q (q (q (q (w 0x2c862a585e6959f 0x1b6c35d83c10989 0x34c21e0c4cd0e5a 0x24ba59dc00b0022) (w 0x275c44b4b57899a 0x2dde003838493af 0x2e2630082411a69 0x1ce248fc605123d)) (q (w 0x22425c5c15b02c6 0x1a5c2614b9589be 0x66465d4697898a 0x2f4e1b2852697a3) (w 0x2fbe54b82d119e9 0x3c00580110d9d 0x126c20488cc9813 0x2c00886c69857))) (q (q (w 0x10e42d94c43801e 0x56c6324c7184fa 0x20944974c658c0e 0x24ba658c85b0f66) (w 0x34663e4887f105a 0x34ae08f81210c1d 0x2e661ae8b99117d 0x1202698c4070875)) (q (w 0xc221b1c47f06c6 0x1e0a4d4c5b31352 0x8542cf4d4f899e 0x355610289ba9aa7) (w 0x16ca6abc199195d 0x225a6adc569097e 0x35be4498d6b8bea 0x225a6b9c49d1191)))) (q (q (q (w 0xc6c67a4d7783ce 0x79c4494d79863e 0x362e60887929b0f 0x20726cac2610679) (w 0x1ed26cbc77502c2 0x3666008800f0016 0x2232621c8811885 0x12b44224d9b86ca)) (q (w 0x10344664da18eca 0x366642e8d989b4b 0x369e69384ad19e9 0x2cea6d4c2e90f39) (w 0x57c39c4b3b8e96 0x30226a3cd470eae 0x35326d5cd2702aa 0x16fc0724dad863e))) (q (q (w 0x36c629b88189b5f 0x22e26d9c26518b5 0x13dc27c8da1081a 0xbac49048cb9196) (w 0x36d624f87709243 0x36de3b281550f0d 0x36e63ba81550f2d 0x1e426ddcdb70e52)) (q (w 0x36ae6d58d2702aa 0x215a1c1c3831931 0x3925cac755172a 0x50609d814108da) (w 0x11b612f82610fb9 0x2d126dec9d10e49 0x105c1e388bb08ba 0x29b4397853711ae))))))) (q (q (q (q (q (q (w 0xc745ae4b459a6e 0x210c207875296bb 0x17245b988dc9b7f 0x172628e837b1416) (w 0x23765c081b312dd 0x1f0c5c080351281 0x29d60c18a7496e7 0x37066218da51a59)) (q (w 0x169a6e1c2eb14e9 0x37161bd8adb08c6 0x36526e3c37b0921 0x2c6854d95863e) (w 0x372664c8d0b801e 0x1e1a6e5cb510bed 0x124a6e6c835099e 0x238a5afc48d16be))) (q (q (w 0xa7c0e64dcf86f6 0x27c468082849ba3 0xcc2438a629a03 0x374e108826e94c7) (w 0x2ada6eac035036d 0x90c1544cbf997e 0xaa63c88c088487 0x101420d8aab0025)) (q (w 0x1dd424f88529813 0x1ce420d87969baf 0x324664888508e73 0x1e224b0c12712c1) (w 0x2fda6ecc757093e 0x2c8a5fbcc870366 0x4140a64ddb8202 0x29b26efcc551bbb)))) (q (q (q (w 0x354c1a04dbb9b76 0x29c44b74d5384c2 0x28ea538c0550142 0xea51dc009036e) (w 0xee05680b3074a 0x1a4c36980df0d8d 0xe9618e88ae8167 0x4140a48a710299)) (q (w 0x28ec594814c915f 0x1e44224a3b820a 0x19743a94de18eaa 0x28b61e98a2c8cbb) (w 0x30b2451c21b1145 0x139c6104c2d90f2 0x30862728c4a89cf 0x33b2625c4dd1afd))) (q (q (w 0x61c06d4ced85d2 0x23c630288f081b7 0x319a270c4e1151d 0x33044cc4a8f8bfa) (w 0x2d962878b649333 0x1162633c16b1b25 0x17fc46044598a22 0x86627182189183)) (q (w 0x26fa0bbc1770c51 0x62417e462982d6 0x137626e86ae85fb 0xd8a357c181189d) (w 0x17fc270436389c6 0x138e2728c6e89c3 0x2024dfc6011a69 0x98c17e40819982))))) (q (q (q (q (w 0x1396272869685fb 0xfba34bcb951089 0x103c2734b95881e 0x318e1a88c62989f) (w 0xd14417862f1045 0x34d60078bf698df 0x35fe59e802f17d5 0x33626c9ca8f10c5)) (q (w 0x233447987390836 0x474569473994da 0x1e646c5879495a7 0x362e2bb85a099b3) (w 0xd0c36282650e71 0x52c08b87269bc7 0x3704694808f03ce 0xc2c10d8de3165a))) (q (q (w 0x378e19f831f0636 0xd0c36282651a8d 0xc7c46c8de31b56 0x378e362833f0636) (w 0x83c0eec1dd0bed 0xc841a0826f1ba6 0x86c53684c90e72 0x45c2d483088e73)) (q (w 0x52c30d86e718ea 0x17ec39688cd0b06 0x35cc46a81e7011e 0x33d45068d291b82) (w 0x1ce43278dad1886 0x2aac363458391b2 0x13cc20287dd1812 0x1b240ee84c9145a)))) (q (q (q (w 0x83c0a081270c3a 0x332c1a0826f1ba6 0x2ca2d4cd470642 0x332c6b4816f0aba) (w 0x16a46ed8dad1b56 0xbac17388d90b06 0x86c2838de3058e 0x45c5be89008b07)) (q (w 0x17ec393894d0b53 0x8dc1338d2903ce 0x36541a1830b0636 0x14d419d4739867e) (w 0xb1c67a88d5145b 0x1ce446c82e705d6 0x160e2c189630b06 0x72465f8a6b1a69))) (q (q (w 0xd0c18d831f1932 0x160c176899b175a 0x137c42045838436 0x99464444df911a) (w 0x2df61738c0a8e73 0x2be650d8af91439 0x28e2604c11d0f29 0x53451d8b2905d6)) (q (w 0xd640084a3b820a 0x34c6d6873916be 0x28ec5c188dd14e2 0x5240a6805516fa) (w 0x33244b748dd820a 0x5240a680551472 0xbb446e4a71820a 0x160e10d858314e2)))))) (q (q (q (q (q (w 0x2ca46ecd691259 0xd9442f40b39906 0xd0a5afc48106fe 0x34a2605cb7d19ba) (w 0x366408e872703ce 0xc7c1908c0b0552 0x302e5be833f0616 0x24dc2a18537027d)) (q (w 0x1cc446a886f0b72 0x350446c81f31aba 0x1edc434887310e2 0xbac1a0823710ea) (w 0xab42c18c0b058e 0x5a4343413f96fa 0x3bc39384d10092 0x31bc36684c701d6))) (q (q (w 0x128c21c8d17023a 0x1cb435d872f128a 0x143c2a085b71b32 0xaa425188d51192) (w 0x245c5068c431a4e 0xc2c18f83211af2 0x302c16382eb027e 0x160c6a040ef96fa)) (q (w 0x3bc5be892112c6 0x32640e48d0a81df 0x266c5d68343063e 0x3be5be80ef05da) (w 0x208a09fc4a301bd 0x47442f44d18d5a 0xc744a945418f26 0x245e64b8c2e8d5b)))) (q (q (q (w 0x1a52605c1cf0af1 0x2afc617c5230042 0x322608282c09907 0x24be29d8539125d) (w 0x8c2664cc470f19 0x60c2dd49e593ca 0x2c0658087268b77 0x2cda69acb83115d)) (q (w 0x8dc5804b37892a 0x4140a480bb022e 0x2ee69485fb03ce 0x2c0642f8d9310cd) (w 0x28ee01b8a3b01dd 0x1b7257fcaff156d 0x33d40c785010a6e 0x32645068d291886))) (q (q (w 0x322c5be8343185a 0x25aa36eca3b192a 0x1ec46218cf5027e 0xb9c17589551a4e) (w 0x4fe51d86dd058e 0x226c429849d10e1 0x14042db8c828dbb 0x283469485371186)) (q (w 0x103420b841312d6 0x144c45d871f1656 0x14dc46b872f0c3a 0x1ee44b58cf51886) (w 0x86c5be89551916 0x4fe51d813f08e6 0x230e1ae818f1319 0x133c613892509c5))))) (q (q (q (q (w 0x369c3dc4925823a 0x4fc5be89551916 0x30ca09fca3b0436 0x31046608cb51916) (w 0x4fe09f8a3b04b6 0x2df469a8dad0175 0x4fc6e1803701de 0x141c6458d088177)) (q (w 0x30ca077c13f0176 0x2ec12d8cb512c6 0x3bc19d8dc30a2e 0x236450840bb827e) (w 0x82401d40ef8eaa 0x82620684e6827f 0x1d6c3dcc2e10cf9 0x28ee34987a70d8e))) (q (q (w 0x2cae3d382e10eb5 0x1762616c15f0e81 0x1a0c45d88f11b62 0x1b2e27d86d10d96) (w 0x2ca641c1610eb5 0x333c20040b39656 0x2346a34b2b8122 0x37a667cccb029a)) (q (w 0x217c408876905c2 0xb1406a8b809a6b 0x28846b48692858b 0x1b1a6aec7930e9a) (w 0x1446ae4d739ad2 0x904278815b02c6 0x364e2068c209abb 0x28ec26e8d691a9d)))) (q (q (q (w 0x39c08280fb101e 0x28ee256876089bb 0x1cda6d3c083029d 0x14dc33e824305c2) (w 0x233c17086ca8cfb 0x9c233ec67d0ee2 0x2d12138c77105c2 0x1d0440a880b09ba)) (q (w 0xdc40c85370486 0xdfc4c542439022 0x23d448f8d350d66 0x1b2e170877689bb) (w 0x90c33e8d6909b9 0x2ec082803911b2 0xf7a121c0e7006e 0x22a416f82db0a22))) (q (q (w 0x23c46348413114e 0x19ec37d89030e3e 0x90430e872f123e 0x90c4a043df8a6e) (w 0x295c39b4243801a 0x1d8226ec16302c2 0x137452b867d985a 0x36c605d824309bb)) (q (w 0x36c405d8a190f4d 0x2d142db88d69b83 0x229c1ef8511094a 0x1bec38f841718d2) (w 0x90430e872f00a2 0x9c401b83df8a6e 0x1d6a138c0371b82 0x370413881611432)))))))) (q (q (q (q (q (q (q (w 0x2ebc40d42719b62 0x3694202880d07fa 0x20544058d37168a 0xff6397871f0a6e) (w 0x17402a88191476 0x133c0928782975f 0xe2634ca6d1022 0x36c624a849d091a)) (q (w 0x1e9c06580d318d2 0x5543b04baf975e 0x2ebc634c1270f06 0xe421c8c4a975f) (w 0x4945388783103e 0x235436082c71022 0x32c0698db111ea 0x206429b8baf0f4e))) (q (q (w 0x1a345a688f0975f 0xc3c18684cb082e 0x29b469b83c10cf6 0x20ac3e0861d123e) (w 0x217c01b83df10ee 0x1a4c06580d31b62 0x9c45d7811707be 0x90e12180370176)) (q (w 0x1d5a1efc0cb0eb5 0x5840ad882b824e 0x2ec5d78243169b 0x357401b4dc184e2) (w 0x89c15e83049abb 0xb1c195894d0c36 0x1d412080df0bf6 0x1a4c0928792857b)))) (q (q (q (w 0x56c08b814d057a 0x35746e0816107be 0x9c45d78243006e 0x284c56242438176) (w 0x23cc2658d690ea2 0x1f2469b8a6d078e 0x187433d887f105a 0x207401b88b910c6)) (q (w 0x1b1a138c2430176 0x49447942bd9432 0x32c0698db114da 0x2ec13886c7057a) (w 0x332c6b942718486 0x56c0b187970ea2 0x2ec121881d04e2 0x2d145ac883c8487))) (q (q (w 0x1344240837f06ba 0x1c6c35984050ba6 0x187447a8d371b4a 0x39c46c80391a6a) (w 0x2ec049814f0caa 0x373453642718486 0x31943c942bd9b4a 0x8c40c78237131a)) (q (w 0x100402f835d046a 0x1c7c15e809707fe 0xaf669b84050e5e 0x184c45b8203151d) (w 0xb6c22e86911782 0x22a406f88d705be 0x1c7c37d8537114e 0x187438d85d30e5e))))) (q (q (q (q (w 0x26340c78b8089a3 0xaf41fe881891af 0x1c7c46b42bd8176 0x12441ae88b50e5e) (w 0x125424e8039020a 0x3405d8127057a 0x134215ec05500ba 0x34dc5368413082e)) (q (w 0x9c415e824287fb 0x26340c789cc84e3 0x1d04048840106ba 0x36945088405101a) (w 0x1c7c30e86c91a6e 0x230c16242bd8e5e 0x134607f8db10922 0xaf424a849d0072))) (q (q (w 0xaf6397871f0f4e 0x12b401c84d10eb5 0xaf41fe8495093a 0x25ca15ec72f0e3e) (w 0x10041ae848101ce 0x1014467883d0122 0x23d469b8da50d66 0x25cc41e44d18072)) (q (w 0x2ec26880ff1b4a 0x2ec15e8693116a 0xbe2268c2710486 0x230e643817b02fe) (w 0xff425683df12dd 0x20421efc7a70d26 0x235e53683fd9a9e 0x10144678b2b1079)))) (q (q (q (w 0x32c6d88d371b4a 0xaf426883df01a6 0x233e05d824304e2 0x233c68d82c70225) (w 0x34c6d882bd1032 0x2ec1ef80d10196 0x9c626882710486 0x18fc15ecc830f4d)) (q (w 0x9c412180bb1432 0x13465a68c6887bf 0x206c4088cfd1019 0x2ce05d80b2919f) (w 0x134405980cb199d 0x2ec121827107be 0x332c04f8af88167 0x2f9c461814d01a6))) (q (q (w 0x1344059896f8072 0x2ec121827107be 0x90e30d89e48167 0x2a4c46a830f0a79) (w 0x187433d82e11aa2 0x1f2443184cb0eea 0x29b469b83c7105a 0x223405d881d1172)) (q (w 0x2ec0598d970166 0x14ec29c8b568167 0x28442c986db08ae 0x187437d86c90836) (w 0x9c452b875484e3 0x221c41887d110ce 0x90448f830d061e 0x1fbc05d88211136)))))) (q (q (q (q (q (w 0x1b4a138c0b31122 0x2cc13883df9432 0x11441458d1484e3 0x29b41e0866b082e) (w 0x4746c28c4b066a 0x19ec18884cf18ca 0xa2e47a86c10c3a 0x18743648b9d01dd)) (q (w 0x226c13880970caa 0x132c49740ef8166 0x10346138593099a 0xc3c18680ef108a) (w 0x221c41887d1116e 0x1bec36480bb1042 0x219c44d88910c3a 0x35a43aa40ef8166))) (q (q (w 0xa2c3cd80ef0496 0x221c41887d110ce 0x2cc44d80bb1042 0x22e6187861281df) (w 0x25ca497c0930ca9 0x1b4c13889e581f6 0x120a52bc0b301de 0x125c25c8a65002e)) (q (w 0xd942738ad9184e 0x21142068da51856 0x221c3e8886714ae 0x215c07786d3016e) (w 0x1acc350861d0d92 0x2cc44d889111ea 0x369424a8ae294af 0x1a844f28845081a)))) (q (q (q (w 0x1b4c52b80ff11ea 0x2cc44d827101de 0xa2c093879a81df 0x221c41887d110ce) (w 0x226c05d882101de 0x4943cd42718166 0x221c41887d10516 0x2ec410889b10ce)) (q (w 0x2cc07782710da6 0x332c6b486d281df 0x56c0b1879b0eaa 0x2ec059882101de) (w 0x18bc04a88f88167 0x15ec35984050f0e 0x1e6424e88f51a6e 0x3be26787930f12))) (q (q (w 0x210a138ca7f0ed1 0x1f1c4d248f986ca 0xd4422f8cc48f8f 0x5b42d9445f8896) (w 0x10e427e416b82d6 0x207c469881a89fb 0x101413849e59032 0x19ec39788bb1a6e)) (q (w 0x2cc62482718c3a 0x120447c888e94af 0x4144a048f986fe 0xe2c21d4ac5801a) (w 0x120423f87cd06d6 0x2be61bf888f06fe 0x2be4073800d1281 0x1acc45d84cd0ba6))))) (q (q (q (q (w 0x23d43978a6d1a6e 0x2cae01c849d007a 0x2caa22fc45f1439 0x25c2562c0bb158a) (w 0x13342e98af901ce 0x29b469b86b31176 0x127401e88f50e5e 0x2b1405d892f0072)) (q (w 0x1f3e3e7835a958b 0x18240f383b905a9 0x3dc53f87a51036 0x7c1c589670c4e) (w 0x10142e9837f0c5e 0x28644614af998de 0x28aa562c0bb158a 0xfec1a7835707aa))) (q (q (w 0x10743e74357950a 0xd9441a47cf86aa 0x14d460b852107f6 0xeac2b5885f0b3a) (w 0x79c28082d50aca 0x218438f86e7080a 0x217c397872d119a 0x2042595c49d10ca)) (q (w 0xe424e80bb04e2 0x2042138c0b30176 0x295e56280bb14ae 0x203206ac0d51581) (w 0x3bc1384ac1987a 0x117a077ca570252 0x101407781051506 0x295c0948a6d119a)))) (q (q (q (w 0x3bc09388c281df 0x230a077ca570176 0x127401c810515be 0x3be05d8a5701de) (w 0x27c6328cd9006d 0x167464e82370ad6 0xd5c60b83870b46 0x1e6457c879284e3)) (q (w 0xe459584cf0996 0x22b43a34387878e 0x7c457d867f115b 0x9c41c380371882) (w 0x1c6c35986e7080a 0x29b4466867b0d92 0x235c30e88f50e5a 0x25bc4a342718072))) (q (q (w 0x32c068800d08e6 0x2cc156812504e2 0x34c6d880b7001a 0x2ec52b80ef0196) (w 0x17402a860a81df 0x2064608881e80bb 0x58439b42719036 0x137415e438782c6)) (q (w 0x137607780bb1432 0x2ec2688a211185 0x33fa33fc0ef09ba 0x25be40688d78a02) (w 0x2e2c3c181590e81 0x32c092814d011a 0x2ec26e84d1057a 0xdfa077c67f01de))))))) (q (q (q (q (q (q (w 0x2540a780e711b2 0x1a7c67088570d2e 0x22743978731128a 0x3bc3f786d310ce) (w 0x23642678aa8857b 0x35a432a879b0ef2 0x2ec41082bd0106 0xaf607786d310ce)) (q (w 0x39c46c87331139 0xaf4497897110ae 0x286407788670da6 0xcd446d8304857b) (w 0x272268c6810ce2 0x24656409d835a 0x19c60048d7e89bb 0x52a33fc09f17fd))) (q (q (w 0x17ac2f0468180ba 0x145c28c859c8d2f 0x2fe05f8a748e67 0x2f723f7cddf115d) (w 0x2c8a457c0e7058e 0x5743ba48db8206 0x1c1de492f8ea2 0x295e0e583429433)) (q (w 0x27b253ac54b1721 0x2a7c2fb4aa9831e 0x2b7e61f82f6958b 0x2bc257cc09b029d) (w 0x18c30e4af18696 0x2c8e47387f08c3b 0x168239dc73b09c5 0xac2484b2b9972)))) (q (q (q (w 0x19542488385005e 0x18c47a402f820a 0x1d0a5a6c91b11eb 0x2d5e41b880d02c6) (w 0x2e2e3a381631021 0x1dca5d7cc071021 0x29b25f3c81b02c2 0xb843b24a6d80c6)) (q (w 0x1dac0ae874897ff 0x5844964387870e 0x18c0cc8c24980f 0xf661ec87a89823) (w 0x18c41b873b10dd 0x1ea62ab8ab48e77 0x316a522cbfb1489 0x1b6a524c2f31492))) (q (q (w 0x332c6ef46db80c6 0x30ae1298c5a984b 0x31a641a840d10c5 0x18c5918aa30fe1) (w 0x4a45bb849098df 0x2dfa017c02f020a 0x4a628a81850a2e 0x175a5bbcbe710dd)) (q (w 0x2b440f3811d0622 0x175e031886f0f1a 0x19f24dcc3111371 0x9041994c9d870e) (w 0x331615082f4995b 0x333e30186071039 0x19f61c3867d1025 0x336641b85ff1089))))) (q (q (q (q (w 0x33866a085ff19e9 0x33f643385ff10b1 0x20722ebc5d71025 0x6c404448f791ee) (w 0xdc631e83708113 0x6c61c081b10a65 0x345644681991009 0x26fa397c0630e5d)) (q (w 0x18c46549bf80c6 0x29be0318a6e9197 0x13ea23ec06308f9 0x18c27b44fb80c6) (w 0x23ee03188fa89ef 0x130a262c0630989 0x18c26044c380c6 0x13e603184f88983))) (q (q (w 0x13ca27ac06309e9 0x18c24044f380c6 0x120e03184828903 0x131a23fc06308fd) (w 0x18c48144c780c6 0xfbe03183ee9207 0xfca1f8c06307e1 0x18c48e43f380c6)) (q (w 0x28460318a10923b 0x2a8a38ec0630e39 0x18c5524aa380c6 0x232603188c8954b) (w 0x1cb22fdc0630bf5 0x18c398472d80c6 0x2a1e0318a868e63 0x2d22589c0631625)))) (q (q (q (w 0x18c5504b4980c6 0x2d1e0318b469543 0xda571c06315c5 0x18c1b7403780c6) (w 0x233603188cc86df 0x2b9a504c0631411 0x18c3664ae780c6 0x234e03188d28d9b)) (q (w 0x23025cbc063172d 0x18c63f48c180c6 0x31360318c4c98ff 0x19aa491c0631245) (w 0x18c69b466b80c6 0x34ce0318d329a37 0x22da502c0631409 0x18c6c248b780c6))) (q (q (w 0xb5603182d49a6b 0x252a4f4c06313d1 0x18c1e0494b80c6 0x1c9e03187268783) (w 0x2e22632c06318c9 0x18c48f4b8980c6 0x34de0318d8e923f 0x160a5a2c0631689)) (q (w 0x18c06f458380c6 0x2d7e0318b5e81bf 0x23525cac0631729 0x18c6dd48d580c6) (w 0x2ee03180ba9a9f 0x1f1a077c06301dd 0x18c4f247c780c6 0x233e03188ce93cb)))))) (q (q (q (q (q (w 0x2ca47cc06311f1 0x18c6d240b380c6 0x44e03181129aa3 0xa2a028c06300a1) (w 0x18c15e428b80c6 0xaf62bb890c80c7 0x357630185f51131 0x12026b9c5570fc5)) (q (w 0x1c0423f4d7f8d66 0x36160f388e88e03 0x30526c7c09f006d 0x305663c8ab3000e) (w 0x6e263cc36512d5 0x249c3664da5805a 0x35f41184927860e 0x8644284d7d845e))) (q (q (w 0x139c42342198766 0x2f443fc4db190be 0x19c25e8c85f108e 0x12ac348402b8056) (w 0xa9417a4671894e 0x40c07e86a89b77 0x248a6e0cc1b029a 0x2ce2491c3b303ce)) (q (w 0x123451a84611452 0x12bc01b4a29820a 0xba464685e4946b 0x265e07f89969673) (w 0x1642646cc9310a9 0x1b2437d84f9079a 0x12b43bb4dcd8826 0x2eea6efc89d1ba7)))) (q (q (q (w 0x2eee2f385e50aaa 0x378e20384cd09f1 0x16ea529ca530ab1 0x5843bb4de583a2) (w 0x114c06086869bcf 0x37a60df82228d0f 0x28326f5c6cb1139 0x15dc5d14ded8aee)) (q (w 0x37be2df8acc9747 0x37c656e8211073d 0x37ce00487c31439 0x22826fac2631419) (w 0x71c5b24df783ce 0x37e66f48d5e96cb 0x2b3e341894d159d 0x5e4164830d0665))) (q (q (w 0x65c0f081e50c1e 0x253411382250322 0x20c3544dfb8d06 0x2d342794dfd810e) (w 0x2d326ffc405169b 0x1dda5a6c5ff093a 0x38066b4875302be 0x226406f8bf9111d)) (q (w 0xb1c6298aa7113a 0x13bc3628dad0642 0x1ddc0af8753110a 0x13be6e088551926) (w 0x223c0a280ab0115 0x227452a80df0546 0x36b41638c530682 0x2a9c44c88850d8a))))) (q (q (q (q (w 0x226430187291086 0x370442a8c93154e 0x4dc4fe8a0c8117 0x2ba09bc31d0632) (w 0x226409c86031bfe 0x13bc09b8aa70116 0x9401988551926 0x52c6e081010062)) (q (w 0x379c40f8dfd0d52 0x38043bb815f0ea6 0x4ec0548340804b 0x30c065814b0642) (w 0x1ddc0af8753004a 0x1dda012cde7103e 0x96012879902aa 0x532045c3fb1085))) (q (q (w 0x1e640a481251bfa 0x1ddc0af81550ea6 0x24c5814025804a 0x4de0068b16815f) (w 0x17da09cc6830bf5 0x49c09e43198ad6 0x94439406780ce 0x4f60f38aa0804b)) (q (w 0x103427d897b07e1 0xd6c23485e289df 0x154c29680530396 0x2c0e63f877693fb) (w 0x2c5e2ff8d5d1139 0xfba629c37f1021 0x1af426347238e46 0x3bc41046bd8b66)))) (q (q (q (w 0x139c4a888a49abb 0x37060d7853292a3 0x29ba5f8c18f17e1 0xb4c22c4de78872) (w 0x1acc3174dfd8596 0x380621c84c69bff 0x2e42701c5011611 0x29cc2b94b918a0e)) (q (w 0x3c0058cee94e7 0x271453b84c699df 0x140434d86bb0dce 0x181c6a04a778766) (w 0xeec0304e05986a 0x5f44b680619506 0x37f43834e0787ca 0x381c51c87f10cb2))) (q (q (w 0x206440d881f0ec2 0x15fc40a87a51016 0x196a6fec1f3077e 0x381e51c87fb059e) (w 0x381c0be893b00c1 0x83c6fe86070ed6 0x38141288205006e 0x16d459988df06b6)) (q (w 0x17944ed85550aae 0x171c5fd85e71642 0x3812030c23707ca 0x381e2bb85e11666) (w 0x1e32704ccab0aaa 0xcc630383310622 0x3006600809f1399 0x26c470282e90372))))))))) (q (q (q (q (q (q (q (q (w 0x38241ad8bc711be 0x1845fd89db03a2 0x28a417a4e0b9302 0x382c0c38ba30bee) (w 0x15d42ce85dd178e 0x276c0e88e0906b6 0x1864c0806117f6 0x168c2d085551b39)) (q (w 0x26045fd89db00c2 0x21c4302881280c3 0x1860308a29999e 0x123423880c301c1) (w 0x181c10f865a81c3 0x207c32c87f0999f 0x205440588191036 0x12245b98ccf1b3b))) (q (q (w 0xfde1fb8231006e 0xfdc248810505e9 0x83410385f301c2 0x38142bb8c7b1746) (w 0x171c2bf83510542 0x16fc2f282c714ce 0x18451489811bde 0x21cc32c87fa81c3)) (q (w 0x21a4413886d10de 0xfdc3038d9c87ef 0x325c667c03716e7 0x237c174817f0372) (w 0x15dc2cb85951c0a 0x15fc22284610bee 0xb1c53385e10b8e 0x26046f785bf0bca)))) (q (q (q (w 0x185c5ee4d9d9452 0x207c3f886178a02 0x1fea705c8191036 0x21b443788730c2e) (w 0x178429a8e0b0c0e 0x41407385e5058e 0x3674246848b06ba 0x26042df8def01c2)) (q (w 0x9b2030c0611452 0x177c53840e19746 0x28a425889db0b3a 0x6140c48e048c2f) (w 0x121c0a74a718316 0x28bc5ac809f17e6 0x37f42d5881e97e7 0x79c1b98309065a))) (q (q (w 0x15d42d0820f046e 0x181c40d432d9452 0x130c196837390de 0x192c08b89290d76) (w 0x1d42438cf30292 0x24ac1ff8aab07f6 0x17dc5b984c907a6 0xdc5cf826d1746)) (q (w 0x177c2ab861717e6 0x16842ce82370bb6 0x2e344ed8575178e 0x28a42bf84b10b8e) (w 0x1864c0806114e2 0xcb62cd8a4713b5 0x8161028d1f03e1 0x8145148a710659))))) (q (q (q (q (w 0x47449342059302 0x21cc3c684390622 0x1fdc27a432d8c0e 0x10e436686b90d92) (w 0x1d043c1881f02b2 0x77c19683d39026 0x25c66944f58992 0x16ae0f781f1000e)) (q (w 0x10842028b5109e9 0x330449580611b1a 0x206227aca29040a 0x17da30bc86d0c0e) (w 0x16ac35cc577040e 0x276c2df8def09ea 0x26040308a291982 0xef455944f5840a))) (q (q (w 0x168c68f85750aaa 0x13d4514839f0b42 0x8164c08061040a 0x63c27ac22f006d) (w 0x2344183852303ce 0x312c36186bf0c36 0x1e0c21c8501023a 0xcc235fc813103e)) (q (w 0x79c10f83071216 0x55c08e8965006e 0x1afc30387490f1a 0xb1c1508e0518f6) (w 0x167c29a85570bca 0x24ac0308d8d040a 0x16fc6018def0c2e 0x29c4210841d06b6)))) (q (q (q (w 0x2a7c18583731302 0x108420e835b0b7e 0xcb20abc98114e2 0x17dc2648b5103ce) (w 0x10741ad85bf153e 0xf4c1b98a710842 0x13245a88965006e 0x300c0ab8a9f0bee)) (q (w 0x1846c68405040a 0x10741ad85bf1256 0x55e4c08a710842 0x168c2ba85551621) (w 0x3812102c5a1073e 0x17da196cba30542 0x152c2cb85dd182a 0x1672198c2050aaa))) (q (q (w 0x18419683311c0e 0xf4e4c081571792 0x9c4280860710e5 0xdcc0f386170aca) (w 0x1b0e2cb85e684e3 0xb3416484590e0d 0x181c3db88730ff6 0x14045018c708e0f)) (q (w 0x79c383881f0fe2 0x94401b8cbf16e6 0x16d42e08e0503e6 0x24ac1b986170bca) (w 0x2c3c1de83bf1b1a 0x167455985570756 0xf4c3618cab15ba 0x1842bf8157040a)))))) (q (q (q (q (q (w 0x55e51489810b8e 0xf4e1638c3f199d 0x1b0e4398607103d 0x1c1e4c08bc90659) (w 0x3172485c64702ad 0x11a466f89b10456 0x2b746f8857506b6 0x2acc1ff82050a96)) (q (w 0x55c4858a711302 0x152c55d492780c2 0x1fec30389129407 0xba469789ed0436) (w 0xb1c28e85c70afe 0x15dc36a85f6948f 0x1ad43308a471c0a 0x27f4296862f031e))) (q (q (w 0x280c1ae85070d86 0x363424a854b19be 0x1074455892b00c2 0x55c53889db08d2) (w 0x280e16787fa93fb 0x259401b8cbf16e6 0x177c35f86070ed6 0xc2c106859f0a6a)) (q (w 0x15dc35c85f718f6 0x15fc48581870302 0x24ac0308d8d0b8e 0x185c1b9815708d2) (w 0x7e00f87e4948f 0xdc55b8a0307ed 0x1afc303876b12ca 0xc2c14d83230b56)))) (q (q (q (w 0x16542cd8e050bee 0x15fc2f185350aae 0x185c1b98d8d0b8e 0x38140e88cc287ef) (w 0xba40dc46bf8542 0x32e41188e05005a 0xba47024a03987e 0x280c01b8b7305de)) (q (w 0x1afc2fb85990b56 0x291c1fb82c70bbe 0x22ac49585c70afe 0x249c4fe89db08d2) (w 0x2604030815714e2 0x3842fb45999452 0x8142ce85db0aae 0x55c030841d0aea))) (q (q (w 0x1c02c868081c3 0x18451480e1077a 0x55c2cc88171786 0x3864c0821b1216) (w 0x30645c780331ae1 0x10e424a8b5906ba 0x18440783ab0d86 0xdc0ab85991022)) (q (w 0x2e4c00745ab81c2 0x27d41d180af1616 0xfd41de800700be 0x166451485ab083a) (w 0x260440b80e1006e 0xa3c075801e81c3 0x25144d3837f0c5e 0x177c35f401f8872))))) (q (q (q (q (w 0x158c2b585f707ee 0x291c280801f0dd2 0xef43b5803d0d86 0x238420e844f08d2) (w 0x260430083ab092a 0x24ac0308d8d1452 0x2f0c3db88270c2e 0x21bc48581570b32)) (q (w 0x7e070860714e2 0x7c5878b690779 0x1664485815700c2 0xef402c8bca803f) (w 0x28a44fe8add0aea 0x7e00f85991302 0xc1443083dd1811 0x1094514405987ba))) (q (q (w 0xb1c5b94061803e 0x171c56e85e505d2 0x97401b89811c0a 0x16842ce81d504c6) (w 0x18400f85ef0bd6 0x17da070ca290afe 0x381459985e50e0e 0x260447285a104c6)) (q (w 0x28a400f806101c2 0xa8c6ce847082af 0xd6c2f085e50662 0x15d42f885e91c0a) (w 0x239470481570aee 0x18400f80e11302 0x9c2070ca2914e2 0xdc5c98b7f139e)))) (q (q (q (w 0x18bc12e85970d62 0x2e341ae8d8d040a 0x15dc2ba8e05150a 0x29c428380610ad6) (w 0x1b0c49580e1092a 0x28a400f898111ca 0x306450c879e82af 0x238a138ca85171a)) (q (w 0x33cc290807506ba 0x1bbc374894d0e3e 0xf8c05483fe8747 0xd541d185690756) (w 0x79c14d8ab704e2 0x381401b85f70a02 0x14d42ed85df0c2e 0x2b7411b826304ba))) (q (q (w 0x23940ab85a10b3a 0x7c4c083730d86 0x3845148a7100c2 0x55c5e183d682af) (w 0x18453880e10c8e 0x181c41b401f803e 0x1ac2030c01f101a 0x2c7c452856b167e)) (q (w 0x1d22070c50106ca 0x13b41a486890816 0xc0427184c708a6 0x1a1470282891b02) (w 0xdc379825d04a2 0x33fc0f181e70ae6 0x1b0437389c51842 0x148436f86d90d42))))))) (q (q (q (q (q (q (w 0x28a42bf89810b8e 0x144428080610766 0x34ac21f84c682af 0x15cc37886f50c12) (w 0x33fc0b481e903c6 0x1b7c36c86c10dce 0x9fc35e43a38766 0x78c53943d7887e)) (q (w 0x1adc27143f583d2 0x186c36083f7860e 0xfd467f86ef0dda 0x16b2205c3b307ae) (w 0x1ba437589a708ba 0xfd44b38cff086a 0x102c090811f0c12 0xd841b483a31152))) (q (q (w 0x15fc2888157068a 0xe8e28080611452 0x12ec147845d1401 0xfd62b186e9134e) (w 0x102e43486071029 0xfde09081e907ed 0x13021ebc11f07ad 0x1a4421a84c707ea)) (q (w 0xfdc1eb86110e2e 0x148c290802106c2 0x1c7c36088a71152 0x1bbc37486ed0c36) (w 0x176c2ab83a30ac6 0x15d42d0859d0a6a 0x3846c68b8d077e 0x29c451484950a02)))) (q (q (q (w 0xecc20589810b8e 0xdcc49586c300c2 0x2e345c840e18c2e 0x3842a58add0aea) (w 0x29c45148981003e 0x66413e870481c3 0x1c0c30387488747 0xf5e030801f00f2)) (q (w 0xfd61b989231255 0x8dc20283f780c2 0x2544495440b81c2 0x260448686170d86) (w 0x10d620280611452 0xfbc34d86e708dd 0x1014030892b0766 0x363421a856b06e6))) (q (q (w 0x102c4c0836d0962 0x384514849514e2 0x17dc2ed8908886b 0xfbc3bf856889c7) (w 0xdcc28083b303ce 0x243430b892b00c2 0x10d421583db0d86 0x28a44c0801f0816)) (q (w 0x102e07083a1080a 0xd741b287d90c2d 0x1254361843907da 0x26042588d8d080a) (w 0xdcc1b6892b0766 0x1845148a7101c2 0x102c1eb83ed8a0e 0x31b41288e048817))))) (q (q (q (q (w 0x26042a5890d18ee 0x31b470244359452 0x26042cd825104ae 0x1a7429144ed9452) (w 0x8bc03a818f07de 0x16ae35c89f30b33 0x325a2ccc5990461 0x77c0f88cff17aa)) (q (w 0x24ac1d985ab0b32 0x14d42ed83730a02 0x185c27684e30b3e 0xf6c3618507086a) (w 0x102c01b83ed0856 0x38420288ab0742 0x26045148a7100c2 0x32f41f740e1803e))) (q (q (w 0x1bb438f86a10a46 0xecc2808cff0dd2 0xf6c0ef859887b7 0x1fc21edc3b30a02) (w 0xc1a1f6c76101e2 0x2c8a183c20303f2 0x9f4380440b83fa 0x17c61d9881a8b33)) (q (w 0x1782342c911006d 0x323c2f0469b8bd2 0x2ae2358cacd0d3b 0x1534558854b086a) (w 0x7c35885e90bd6 0x1ac221ac0e10916 0x1ade070801f0bd6 0x123408285070869)))) (q (q (q (w 0x38421c89810072 0x24ac361842f1452 0x26040708696886b 0x248c1b683d68d2f) (w 0xdc2f083730b7e 0x167c202823709da 0x28a407086970b3a 0x1a5e4958a711302)) (q (w 0xba35ecc73088d 0xdc6c68b73088a 0x38141ed8719064a 0xcb415084050b36) (w 0x16fc5dd85f7058e 0xdcc53b86bd06aa 0x10d42bf80e1003e 0x14d449585c714e2))) (q (q (w 0x152c30b85570aaa 0x26043618a290d2e 0xcb62df86bc805f 0x152c01784610d79) (w 0x38400f86970aaa 0x34aa017c9811452 0x22a445384c706d2 0x1c7c36087150a42)) (q (w 0x280437486ed0b7a 0xa2436185010ac6 0xd6c7028617089e 0x14d42aa85570a96) (w 0x26042e38a711452 0x28021b4c3730766 0x1b0c1d98501147e 0x111a1edc98101c2)))))) (q (q (q (q (q (w 0x37bc295835b06f2 0xda428383db0c2e 0x15ac2bb857506e6 0x10d451480e1005e) (w 0xbe4958a711302 0xfd21b4c5e91599 0xdc1eb8237080a 0x179c0e88e0504a2)) (q (w 0x243456685c10a96 0x37bc1b48add06da 0x29c451480e11302 0x55c57e86d886d3) (w 0xd9458483c70a42 0x323c53b8d8d0e32 0x7c2ce85a10a6a 0x24ac1d9843501c2))) (q (q (w 0xda430b83730a02 0x55e514802f0d86 0x323c53b87191b19 0xde630b80e1003e) (w 0xdc17e83d707ed 0x8dc2768e050b7e 0xde42cf8c6d0bc2 0x10144c08a2901c2)) (q (w 0xdcc495843502ae 0x55e01786c306d2 0x171c07083d30bcd 0x55c2ab87a91302) (w 0x26041b4857f01c2 0x285470141579452 0x1adc5438d8d0b6a 0xecc28081570992)))) (q (q (q (w 0x24ac21a80e106e6 0xbc36183690c2e 0x36320abca291302 0x1c7c29083650d62) (w 0x158c29a85b50dd2 0xecc28083db1402 0x185c0ab856b06e6 0x24ac01786c306d2)) (q (w 0x28a4070801f1302 0x15dc60f401f886a 0x3862aa85a2805f 0xbf20abc5071585) (w 0xda62bb8c7b0b7e 0xb1c32c8c3f006d 0x7e00f806086e7 0x192428385cf107d))) (q (q (w 0x9443ed89a50cf6 0x24343a18b57046e 0x2034696857705fa 0x55c2a58def003e) (w 0x2c841638acd0b82 0x15d4029893e80c3 0x341c008800f0016 0x1844ed8df115ba)) (q (w 0x37bc0ab851b0b82 0x18745b54061959a 0xde634d859c85fb 0x1b9c29087110ac5) (w 0x1404397872d0e3e 0x15dc694896b141a 0x155c29a801f0ad6 0x5846a043d386f2))))) (q (q (q (q (w 0x321c16383391a4e 0x1c7c29181990d16 0x2bdc30e872f0cf6 0x3c0088535003e) (w 0x28342808c350016 0x14841ae8b5887af 0x14d400f872f0e3e 0x1be41eb8a0d0a02)) (q (w 0x155c00780110016 0x3502007c57f0e66 0x3c4b543d782c6 0x168411b83790aae) (w 0x16fc691400f87a6 0x2c3c1dd865506b6 0x5f404a8a8307fe 0xde42ab85550e66))) (q (q (w 0x2f1419843bb801e 0x16845488c990f86 0xbd62ab82f487b7 0x12341fc80d3029d) (w 0x100460b80fd0b4e 0x16fc2f5835b07c6 0x83c39982f50bca 0x24dc67980750aaa)) (q (w 0xeec1ed80370e62 0x3c5d1837904a2 0x7c1e985a1046e 0x664280880685eb) (w 0x1dc21ddc5250a42 0x21b440c880118fe 0x6641dd880287b7 0xd741ed83bb8a4a)))) (q (q (q (w 0x24dc67980750802 0xdc39787310e3e 0x8dc1bc8535003e 0xf4c00785a104a2) (w 0x2e8c1988afe87eb 0x7342d088df04a2 0x3c17a800907ea 0x2a6a007c37907a6)) (q (w 0x29e4222817f1506 0x17bc1028a8508e2 0x15d41ad85970546 0x17042f287330aaa) (w 0xeea102c379001e 0x1cbc1ed835d0e3e 0x9b401b808f0802 0x8142d082371802))) (q (q (w 0x7c19888df0372 0xba40c385570a6a 0x3c2e085e50542 0x10e4241400f86f2) (w 0x3e030800e840b 0x1e3209cc1390669 0x1b6c00f88130e6a 0x2d442df8ac484db)) (q (w 0x367a17ac42113b6 0xf5c3e343318a36 0x440058c350026 0x204a005c17d003e) (w 0xeee6a38379870e 0x2b1417a84c904da 0x179453382c7198a 0x7c30e83310cf6)))))))) (q (q (q (q (q (q (q (w 0x9b65fd8425080a 0x27c11982bb0299 0xd40038c1285eb 0x4045c043d39762) (w 0x265c62843d78012 0x1a021edc3bd0c16 0xf6c0068941020a 0xf4e2f083d307ae)) (q (w 0x2ca2005c0fb0015 0x25404d800b1442 0x276c17a803707a6 0x1ea45fd841d084a) (w 0xba416385e10b36 0x3c198826d0bca 0x5743e3400b80c2 0x20cc082848c801f))) (q (q (w 0x26e2136c42f0872 0x1d943c381530c3a 0x17942aa82c718f6 0x36a469685770bc2) (w 0x269c39742f58f52 0x9b45cb43d38b5e 0x210c41f88350a02 0x203400f82f50b6a)) (q (w 0x9b6030800b107a 0x16d421786b11065 0x269c2d785b318e2 0x210c13e85010e5e) (w 0x1fd441e883f106a 0x7c030800b04da 0x164c30e86fa80c3 0x2b241cc852a85eb)))) (q (q (q (w 0xbf437e85d08733 0x1acc24143db8e62 0xfde12082fc87eb 0x1cb210cc21907dd) (w 0x1a7c39843f993ba 0x10d621285a0883b 0x3e2222ca4d0e61 0x215c05d87b10bfa)) (q (w 0x544190878881f3 0x111e32787450ece 0x2eb417582e701f1 0x142238341067e) (w 0x3e632787450c56 0x168a173c67b11e1 0xa8415344478a9e 0x17846dd85e68543))) (q (q (w 0x11c64e78730854f 0x13b61188da5045d 0x13ea2e7c41b09f1 0x133c26245d1881a) (w 0x185e0e28b1c8bd3 0x22f2157c2af13dd 0x16842ce82370a6a 0x193e06b84008c57)) (q (w 0x1a062fa89a31b29 0x131a222c3b30889 0x1fd440184390766 0x126c348468b8ff2) (w 0x107438c4697892e 0x19ec38d8a7e8d37 0x13be30184ee8d63 0x1c9a2f4c11d0bd1))))) (q (q (q (q (w 0x23d235bc11d0622 0x1b0e1b286bf9afe 0x166236cc0990ca5 0xf1422c45998872) (w 0x1ba65e689688dbf 0x1daa238c4710ad1 0x2abc2fd46eb954a 0x6042bb89988ddb)) (q (w 0x1c1613e8aa08e03 0x2f72383c2410445 0x186607884810c32 0x1dda388c2cf0eed) (w 0x103438e477f81e2 0x20645580808e3b 0xf4a392c2510e49 0x13f441943d38a02))) (q (q (w 0x20d4421883f107a 0x1e7e4c8886c8f13 0x8123e1c49f0e6d 0x314c407420586ca) (w 0x1f6e60e88608fb3 0x1b0c3a2483390ca 0x7c47a47458e9a 0x229e6eb887090af)) (q (w 0x20ca454cd7f10ad 0x20d22d8c5b10872 0x118c225483396be 0x21c245ecbdf0bca) (w 0xea3eec7dd19ce 0x1f82034c00700d2 0x379c42447e19696 0x3362424c87310b2)))) (q (q (q (w 0x10441f848df8bea 0x23861c98b648823 0x12d2471c2590685 0x337c5908469133a) (w 0x127c078848088d3 0x27c52d891491e3 0x176003805c9213 0x69661981a50af1)) (q (w 0xcf41c185ed1999 0x2eb2485c0bb05da 0x248e17683838706 0x170467849278176) (w 0x266c4938ccd0456 0x242e48580bb05da 0xf4620183d10801 0x724686820d1759))) (q (q (w 0xc405d82ed1336 0x249e05d82ed0686 0x14a4200840505e9 0x294415082370a6a) (w 0x6dc43880bb175a 0xdc2c189270306 0x2a441a149278062 0x2cb2495c03105da)) (q (w 0x24ae49582ed0356 0x1ce41a1820d1a19 0x249c047892a927f 0x2ec17683830176) (w 0x249e1068dbc8707 0xa6c2e383430392 0xbb416082c3175a 0x36f21c1c3830176)))))) (q (q (q (q (q (w 0x24ae39c8dad16fa 0x25461a181c91659 0xd0c39c829b124d 0xa6e17685c7175a) (w 0xdc2c18383106d 0x24fc5d643839216 0x160e176899b16fa 0xaac23580c301c5)) (q (w 0x30e2e0831b0f3a 0x160a2f6c5ed18c1 0xbb463e82c10062 0x310c2fe8cf49217) (w 0x1ce639c8b7d1b5a 0xe0c39c829b1215 0x322c4a88c988537 0xbae14d818305d6))) (q (q (w 0x2cb21c1c97f0705 0xe0c17682eb0536 0x6bc5be8c988537 0x116c6e4473985da) (w 0xbac14d8c950e72 0xa6e1c182ed1336 0xbae3a485ff0ea9 0x24844b18b7d19c1)) (q (w 0x17d405d83838bea 0x26da14dc29b0e73 0x34944f145298a52 0x242e003874102be) (w 0x203c40f84fd1021 0x207a490c81b1032 0x7c40d881907a6 0x249e338877687a7)))) (q (q (q (w 0x13ea49fc49d09ed 0x155c2d14951893a 0xf945c6800a9303 0x264616787728017) (w 0x7a4cbc2411b0d 0x17d40304999962e 0x237e46f801e80c3 0x2762415c82b1a49)) (q (w 0x7b405746058c0a 0x7b630185ce815f 0x17421c1c383003d 0x17fc07745cf8c06) (w 0x17463018dcc81df 0x1a2040ccc10101 0x1ccc51540698302 0x26de0048a208e67))) (q (q (w 0x7aa4dcc01f1ab9 0x143c30b41eb82d2 0x276604f8cd08c2f 0x138a028c5fd00a1) (w 0xd2434344e38aea 0x44e30381128d0f 0x31ba2ebc5d710b1 0x7e46fb49dd803e)) (q (w 0x30e17880c283f3 0x18aa196c5db0659 0x56c14546018c02 0xc9c00f83368517) (w 0x3be2e380ee866f 0x279206fc5fd01bd 0x160c491462b803e 0x116e174845a8b07))))) (q (q (q (q (w 0x37ca491c6031aa1 0x181c14540ff81fe 0x2796073847e8517 0xdec0038dcf118d) (w 0x27be49c8935179a 0x25fa4fac11d0f19 0x36c205dc0bb0706 0x15ac2c742198432)) (q (w 0x9344f983408707 0x84c10a80228b1f 0x84e39184c48047 0x3372262c04d0281) (w 0x1c8e0c180bb05da 0xafa4f9c2ed1931 0x171c4e88dbd1a16 0x14a24e8c0bb05da))) (q (q (w 0x32d44f94529873a 0x1e43a849f38176 0xbb40c38c9893fb 0x298c5fc4a018176) (w 0xf940c1879d08b6 0x2ec17682c30536 0x2dec2f689f28537 0x32fa2f6c0bb05da)) (q (w 0x1c8c22d89d1192a 0x17b62f680bb05da 0xbb40d985831659 0x6ce39185ed0176) (w 0x31f4500892b04dd 0x2ec17685c70366 0xa6c4e841b38e46 0x1c8c0d98c95035e)))) (q (q (q (w 0x6ce2f680bb05da 0x32d418f8dc313a1 0x2ec2f681b316f6 0x1d2444f8ae48177) (w 0x2ee39c80ba8367 0x2622137c23f0e91 0xa6e1fc89c50b62 0xe042998031091d)) (q (w 0x2d0c0ea83a885db 0xea65c68ab48703 0x226a228c4510885 0x123e402881d05a2) (w 0x339a2c1c9231135 0x33fa2d8c3ef177e 0x36843dc45ed83ce 0x20f44208765108a))) (q (q (w 0x1c7616b871c8e47 0x1c9229ec53d0c2d 0xd9423e472584ae 0x2f0416e83388e73) (w 0xb94346869102f2 0x25b460d87a68f73 0x1f7a495c3e51996 0x57c4664989880a)) (q (w 0x1e0c485892a93a3 0x566409874102b2 0x2102485c0f10ee1 0xbc4659492b9b36) (w 0x22ac39e49f384b2 0x2ec002446788ce 0x242c40040398072 0x203239ec73908fe))))))) (q (q (q (q (w 0x2602485c81d081a 0x241c45b498184ae 0x1140fa81ea920f 0x32220f5c3050606) (w 0xe4409841f5858e 0x7841878be88263 0x33414343918472 0x1f9e3f385f6819b)) (q (w 0x26b2399c56b0e65 0x279c44b4a01800e 0x20424f3c81b1006 0xfca501c01f05fa) (w 0xfba50ac7310d3e 0xd946884a198766 0x1e1c188880c9443 0x28ae0f3883e9453))) (q (q (w 0x295251fc1e70e4d 0xd32523c0bb0642 0xb3c4084a4d877e 0x23143b44a558ed2) (w 0x7c423881110ce 0xcd4302848e908f 0x13f4446448f803e 0x214c44c88631126)) (q (w 0x1816617852089fb 0x160e422858310e9 0x10e41bf897d0d99 0x23160a987788d9b) (w 0x233465b84cf1159 0x3cc56b48ad94da 0x71c0df852292fb 0xd6c4ed80e08a47)))) (q (q (w 0x296e6358cd481c3 0x1d5c3b5815b0ec1 0x296c0b083fc94cf 0x29c60a9878c94b7) (w 0x296e5338a5b1026 0x2332539cc571005 0xd45004a77893a 0x280604f82351616)) (w 0xecc00f8c3d1429 0x34ba50ac8111036 0x7264ff890d0392 0x29e63358c670e4d))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14362787926),(5,75264524628593120563003584),(7,4722659247634904195089),(8,1026919682631073939),(9,657604719695413264),(15,1572993),(17,8892267496166158344337),(18,933921),(19,13423141001),(20,936858133631975564),(21,14429577351),(23,1121528812326690989),(27,1425454),(28,1753174),(29,6494010598407284031622),(32,3367548648892260790728930442054176270729756678),(37,129660024460957366941220875),(40,544997684231667760),(41,1121523315976560841),(43,584376614251204040031361687691),(44,1414216048928243759),(46,1035945575932190859),(48,136905372663886),(49,74961887142624318423302241),(51,990878239617589387),(52,792728651904958603),(56,923333041904107668),(64,132505983983792),(68,1040428282691068039),(69,936859786455957582),(78,932345739924816007),(82,100062001111097),(87,132502896615563),(89,74962256289190918019350625),(90,1049465169229701254),(93,1581239),(95,127008761110697),(97,9187347842953188180119),(102,12215279767),(106,116010826260627),(107,100067437764751),(108,61479228978961233119319965065135325250),(109,869294244422115472),(110,727942899128487870845396770822),(111,544997684231733304),(112,75264524628591471295561904),(119,1035928528602734689),(124,14362001441),(127,8486470661088258408595),(137,36574175444400737622622240),(148,127008962429102),(152,25942769225122153660669548427196984680334556897306),(153,819741454247182390),(155,96768768565387),(156,576496490458316832),(158,576519579531337754),(159,53199119406701092180967558),(160,6936786505969716838540),(171,136904701575337),(172,7637816838259187646497),(178,80273610948643),(181,203417369329699),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,911232676960712175905661231149),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194621209362531),(207,2028374673607142817089751238328326),(208,10847144907794660253702),(209,747804643539490373091471999016),(210,8412539555311223431340),(216,1040455773166362759),(217,747768377314694175176274599974),(218,8523413684433464967302),(219,1035923583082487942),(220,1035927981128999046),(228,75264524664630714949877934),(230,12081062034),(233,932341891634348177),(237,13355929156954645700650),(238,74962108670205083935547532),(245,6368939089060312347606961734664232),(246,12987016787981905428497),(247,11678351531),(248,11544125578),(250,118209782366265),(252,1639370192847233067),(254,136351656190009),(258,103367400792108542871592982),(260,100949475365906288218857486),(265,27808651518889292021841934),(268,12323460986805389221902),(271,7711671320714378879023),(278,833262149740863630),(289,15975673097583686287386),(310,9187564034977695195214),(311,648571127261962287),(312,75264118800224598531629260),(320,931043344366741608341088698420),(322,136355885252788),(323,12215279762),(325,279804675603064522010559528989),(327,112443752355270242096283730),(329,819708462119526429),(333,126039002773623529552928818),(336,136904768463029),(339,9187523502581048852648),(340,810742502202245148),(343,59822521210098784730594229708680224808),(350,1121528813869990061),(354,116010759012502),(362,4722884455657577725994),(370,2434136767347830231678982132613144),(371,15200626059232449781792),(373,136349106577424),(374,8523413694331284504711),(378,576522881690370096),(382,576496490189815840),(387,172630640795674),(396,134155184078957),(406,75264672225071954981929160),(408,1121531013564604623),(411,1441187618913386528),(413,16175136961),(422,14794739153262386675778),(425,13651108582381641228307),(427,9150670554527931424966),(433,465523393786755840861655188370248951742470),(436,9187564026180326891665),(438,1085492868750647441),(439,846849518089030855946956030024),(440,14352026303791855362054),(441,30741825426889566871559986221641383991),(443,1085481323139809415),(444,105562780729377),(447,12618090910408166268950),(448,1040455770481967273),(449,13577871053491303743536),(451,9664208929),(456,15975709130773584273453),(460,8560329705974331482318),(463,1121528813870252208),(465,287236849531992806552810938410),(466,132504104575133),(468,75264192587199793589575849),(470,2028466291749516073564784185065478),(477,105563586428961),(480,4722803382066446860314),(485,869290946491195534),(488,113813212414094),(489,1035933475196633138),(491,12282282119),(492,132505983885488),(493,316949224232465717916732882976),(494,1414189110893363247),(495,9150409303963403862136),(502,864791189852258327),(503,1504246261309063182),(504,1504246261309030414),(505,1504245711217672206),(506,1932092074401251350),(507,4722875425365424463904),(508,576524531696025650),(510,864776896872423488),(517,136352328237113),(520,12322933991431280402446),(526,2744448),(529,1026937277300465809),(534,8855432564711244300430),(538,1085497266461343889),(541,2028466291749516060052333485178886),(544,12470404365078758055954),(545,282280555275775397087943393298),(546,4722852930459380867114),(547,1085494517749383337),(552,282280555386464868729455443986),(556,33853944681719847509622818),(557,9187559539074045223080),(559,8486470661086043586694),(563,8892375604000712237256),(564,9187564043225508806832),(566,7600927850414807457873),(567,13355929156955451023407),(568,576519582752784426),(574,1540279456911474758),(575,1540279456911474710),(576,1540279456911376406),(577,1540278906820018198),(583,6490985163970653630572395663581216),(599,1040432681274704047),(601,136903627759817),(603,136354006196424),(608,1558296054712647754),(609,1558296054712647706),(610,56826155056903920341344395),(611,1558295504352788506),(616,1059731987519132603201716748314),(618,123314123386407213708361757),(619,247616118703174372530829410332),(622,100617059221639),(623,6774919088359350094986369808326673),(624,12987052816778052313120),(625,75264524592565422921318576),(626,57491443542417847953778846112267059206),(627,12322888959833724805134),(630,8486322025807343861928),(631,34155733468823776454246414),(633,12987084341976316444752),(634,96768433111086),(635,12987084341976316444704),(636,12987084341976316379168),(637,12987084341976047943712),(638,13651671604913836523570),(639,123324084731801904668377138),(641,194620672491619),(642,1812127759),(643,227),(644,136355079839911),(655,1121523315976626377),(657,1612345298024603689),(660,131957033328807),(663,1228827),(664,127558851551271),(670,164715276911536210420766502787198669389858),(671,13208413748962376736809),(672,126454307012635),(674,13282160193960348811304),(675,13282196222757367775272),(676,13282196226605859799080),(678,132506990485703),(684,1080992019110232232),(685,1117020816129196200),(686,9150666051479267508390),(696,500915750973232424705161973518060919259202),(697,1639371844329504812),(700,96768768704678),(701,38689869442725882091987023),(702,131957301805228),(705,9150666037728257966112),(709,1639371844329496620),(711,106114617548942),(716,34759975017706603634155542),(723,118761685942470),(724,1360145914559586331),(725,22290587508572581914658436784565139894686962016330),(728,100952906644960378473758734),(733,101167352111273),(734,1675405039931916340),(738,64685206127272410331078795),(740,9150666051479267893455),(743,12987016787981637378080),(744,15200626076826045120544),(745,1693423836756484184),(747,7600923335265140572207),(756,1558298803491651613),(758,13355924648408021327919),(760,864741161536413760),(762,16712081601),(764,13893034119),(765,3539072),(768,596758433233301089616807788576),(770,59485062437019639940397353020015870024),(772,14351864145614343323654),(773,8486466158039661658246),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,3449143),(779,277330306866150144393750085666),(780,34759864332729215900639257),(781,3547451),(782,3383424),(783,14499591230488700059682),(784,3350797),(785,3350799),(786,3514641),(787,3186967),(788,247607957162471252242194317318),(789,1035933472109625382),(791,12618090910408166268998),(792,3186971),(793,3514653),(794,127008090284167),(795,14794739135668052885538),(796,14499591248083033849922),(797,3187043),(798,3187015),(799,11745312907),(800,3186983),(802,3350823),(803,14564319433),(804,3383599),(807,7674777888649905578151),(809,14429569159),(810,118209782169742),(811,3383607),(812,19940752691209069401735408180477222959),(813,8486321981818891796527),(814,927820695726317583),(816,3547447),(817,614054529363309102598229131288),(819,3350841),(820,11142189231282564972561),(821,70372771119130),(824,123314123386405014953541657),(825,66526493745207),(826,797233352922775664),(828,80273610948675),(830,12886081569),(831,932341339932147846),(832,132504104648877),(833,3547457),(834,1044962122311065646),(835,2028471242300489109506482273075206),(836,14647165200672710262850),(837,104579684274942151886290970),(838,14942313105852063088706),(839,80273610948709),(840,15052993570294320398402),(841,1035908187906162790),(842,247614002861602096447494873094),(843,123314123386405015691821122),(844,3023183),(845,38689574294820702671994959),(846,75264635318065312367788238),(847,3481935),(848,3514703),(850,3187027),(852,80273610948722),(853,3383639),(854,106114617548957),(855,101716571005070),(856,1020135437826175646525613670425),(857,3514711),(859,576510784444907549),(860,1099010814994915499),(861,3416411),(862,8486475167988299972808),(863,576509136654090262),(864,3514715),(865,4722830402015615115286),(866,12953518237),(867,1080944184179867760),(869,66528104423481),(870,34760011924706101771345942),(871,702641815480746012),(873,1116972981198831736),(874,1121528813870096557),(876,14429839495),(877,576514084792041504),(878,1117024663345430617),(879,33853944677216247882252322),(883,3416427),(884,8523413676186657964167),(885,4722911471206954098738),(886,576490992228941846),(892,80273610948714),(894,3481969),(895,8892375597952793968813),(896,1117025214175510701),(897,7600923328665922953231),(898,576523977913352218),(899,11142342363015744405542),(904,62676525326391),(908,100949254004974105169363023),(910,299615645461932311582196629529),(911,3449191),(912,1630427866859126826),(913,5030631862445306370962464950312992),(914,8892357563211104788655),(915,70372771053594),(916,508960090381549647),(917,3383631),(918,3408000),(919,3440768),(920,3473536),(921,9150670554527931367533),(922,11806492703664302719005),(924,12618036865563303231567),(925,7600635071903371583514),(926,103371643899028217363316815),(930,569517100915863111478911614992),(941,80273610948632),(958,4722848418613416312911),(959,62678001704983),(964,13651626560120932646962),(974,136903694680245),(975,126451555524704),(977,819735405792378934),(979,864771402066083904),(980,1121528812863414441),(982,927821796849270862),(983,9187527987483609186358),(984,963869287847886934),(986,80273610948698),(988,16070165170111809658597839933443613082723850626791959232266272),(990,1085494518957547718),(991,125903880405126),(993,648571678628700176),(995,4722659247634904252433),(997,11806353092076122865689),(999,74962293182703809349656776),(1001,1163291),(1004,103371053648268698405306390),(1005,13651113095330674720818),(1006,131955220938833),(1007,127007553347719),(1008,95667980976161),(1009,1121523865061171369),(1010,13761568335255637671942),(1011,75264524664624667032158396),(1012,8486150848334338334799),(1013,13892763793),(1015,8523364136590689583238),(1019,864744460742484032),(1045,824243954093621272),(1049,846820507706404471017958989846),(1059,13873068553797800722522),(1060,963840695444668442),(1067,3506368),(1103,783705507583754289),(1104,1639370194860736556),(1105,1080969473349263407),(1106,103367400792108542938767439),(1107,131955757547609),(1108,864739512805802006),(1109,125359158403281),(1110,62265435742893121473282080),(1111,1396217599444803639),(1112,2941231),(1113,1117019159009239136),(1114,136354877718617),(1115,576496490458251296),(1116,123616354697178089397747746),(1117,3449209),(1118,136903359135890),(1119,13577312604388730871887),(1120,36574286124865180886564896),(1121,9150449852303505703046),(1122,1116958682647896093),(1123,972895730300936330),(1124,576527280542253112),(1125,74962256181074287909371936),(1126,576514084523606048),(1127,12766074746088867758106),(1128,3481959),(1129,4722884455657577693222),(1130,576527279736946744),(1131,109412029908202684592807978),(1132,16644751449),(1133,14429593735),(1134,707145415577878624),(1135,132504976629838),(1136,297137347494756763937762803746),(1137,106115221545105),(1138,1121528812259319953),(1139,136352327213111),(1140,11142297321521979711530),(1141,269902968788123804504984715298),(1142,648571678695759951),(1143,16643727447),(1144,12618009843414642122777),(1145,1080949679992873053),(1146,3506304),(1147,1080969474155085885),(1148,103371644007116257754800150),(1149,12987016787981636935697),(1150,113811266068646),(1151,118207634554904),(1152,1360145914559586318),(1153,1020099166546597742856454406176),(1154,11437526296992653131814),(1155,72541969292404120854429728),(1156,13892968595),(1157,8855365002463449587776),(1158,1121528814205984944),(1159,8523422700980246069390),(1160,1044962122311065775),(1161,559606930624056423382736355374),(1162,13892968602),(1163,103915661418662),(1164,6715272446999947296814),(1165,3514721),(1166,29319845722916825407553568),(1167,508942496047685664),(1168,13651626560119993008178),(1169,508960090113040416),(1170,34156102444244244965359645),(1171,123314639908754276622106690),(1172,3416379),(1173,8855473096552094556231),(1174,80273610948704),(1175,1080943082922844193),(1176,1040449725382910154),(1177,78621121822766),(1178,1040455773166624934),(1179,3481903),(1180,69823804979453883109982342),(1181,657604169670852686),(1182,78621524475950),(1183,106390195037559124419862560),(1184,8486326528305781686406),(1185,2089335797133173826439968242941962),(1186,3449175),(1187,8486326530506415587462),(1188,819708464468779062),(1189,4722830383871055749134),(1190,3547439),(1191,118761685434515),(1192,106390195037559124084260896),(1193,106115489980589),(1194,12953444525),(1195,1085497268072161446),(1196,1040432131183337622),(1197,1117010367546597430),(1198,316941969755201819257287737366),(1199,1116998272918749241),(1200,13892821131),(1201,16174817453),(1202,113811266068650),(1203,14315123807345938333762),(1204,1040432130981970062),(1205,1035926881885814886),(1206,864771402401169472),(1207,7342742365850772844723108072390698),(1208,96217603424395),(1209,113811198787734),(1210,1085473625686343855),(1211,13651113095329869389879),(1212,316932297315451575566598406158),(1213,2892111),(1214,1396163716931960851),(1215,16644964481),(1216,1121528812326477993),(1217,136351656714294),(1218,221199),(1219,1035891143059628115),(1220,127007485648977),(1221,85769557909565),(1222,13208413754460270542886),(1223,833264898989719648),(1224,58278478815287),(1225,136354877939814),(1226,13872496542762679066649),(1227,1080899647985541163),(1228,8657977441),(1229,16711983288),(1230,132505715417264),(1231,1116992769656299574),(1232,11745312913),(1233,136351858475181),(1234,96718788228417968880746513),(1235,3449203),(1236,4243192534800011706394),(1237,113812742463626),(1238,113812742193290),(1239,132506721296433),(1240,7084382987553988771984),(1241,1035927975893524519),(1242,8412683685340961161351),(1243,126456119541907),(1244,74961887183172657987985472),(1245,1026919682631098536),(1246,936862535235256395),(1247,544971292731113504),(1248,2028404384168011861222355525255174),(1249,70126220951324129169359015),(1250,3416435),(1251,1360145914492403726),(1252,66526896463929),(1253,2941243),(1254,96218408665226),(1255,3481963),(1256,4722803380417380687889),(1257,136343804387383),(1258,38688024574640084572438554),(1259,136351119769643),(1260,8486466158037849686150),(1261,1085492868750647503),(1262,9150449851748246241302),(1263,12618469225971206258775),(1264,13208332681418425950255),(1265,13892763783),(1266,1540314091594899538),(1267,792356585627828932756778647584),(1268,576487143736950822),(1269,1666395090623021111),(1270,1396179110161997862),(1271,571997215260460432665081200814),(1272,136355885293748),(1273,1121502422235472017),(1274,85768350162971),(1275,1414193508939915290),(1276,8855256889684113629238),(1277,34760602292582298771972143),(1278,8855085735304879267855),(1279,1121528813870399654),(1280,1035941725963935914),(1281,864740610236874784),(1282,576519580202450991),(1283,12953296953),(1284,11437765008663691845682),(1285,125908511481958),(1286,98967590600818),(1287,3579078226248617820189),(1288,12987016787981636993041),(1289,1080943079768596527),(1290,8486466149785069420558),(1291,995410430440046736),(1292,12322906976431257542670),(1293,8486470663288824971407),(1294,8486470663288824971398),(1295,96718234826095207838384153),(1296,886401642377635721902182555727),(1297,29922832695026112912244742),(1298,118211594215559),(1299,8412710711340798935190),(1300,927847086824210493),(1301,113254932537387),(1302,16174817385),(1303,1026938926433427591),(1304,100616455241779),(1305,1116998273120690314),(1306,1040432681274703918),(1307,105557411618859),(1308,12349530259),(1309,864757655418904640),(1310,1035933475129811008),(1311,576519580202426394),(1312,136903694680169),(1313,136903694032953),(1314,9187577558973267247304),(1315,136352395329693),(1316,136903694753961),(1317,96218408665227),(1318,14795212040019890470978),(1319,72846267097939447437975686),(1320,12953493680),(1321,8855486620552029077654),(1322,105559156531255),(1323,106114684625063),(1324,136905573728361),(1325,105563585970209),(1326,10470146186),(1327,1445718706331508762),(1328,963886330949066886),(1329,119310837670039),(1330,2028466290842674116885172300431366),(1331,105563585519640),(1332,869290946759630990),(1333,8412544060559849750675),(1334,576514084792107040),(1335,576511335945879578),(1336,702614322790277145),(1337,1035927977571672118),(1338,75264524642109967430238414),(1339,4722911471756710117408),(1340,316942875637788180050570698778),(1341,1085497268139204777),(1342,132502963167313),(1343,7626978365443625745080110658355225),(1344,1040449725517127830),(1346,114363102494918),(1348,132506990485680),(1349,114363101986891),(1350,1085494518957400233),(1351,13577348635934797389872),(1353,11806492703664101392409),(1354,122105197422654854925770786),(1355,819754099772031030),(1356,12953452701),(1358,113813011087499),(1360,70372099964954),(1361,576491542320398358),(1362,4722911466257004249113),(1363,132504104698001),(1364,1396207701423751223),(1365,114363102478471),(1366,12953452601),(1368,8486475169637500305608),(1371,8486331036855090659496),(1374,289712427268365160154757873716),(1375,13208413754460270772294),(1376,8486466157489234174016),(1378,75264635367607107359219900),(1379,1121523315976364201),(1381,1040455772629491847),(1382,1121530463808970968),(1383,8782736489774992637541603795533838),(1384,113256879095883),(1385,38689205305894383349137437),(1386,106114683740217),(1388,100949475365906288218857546),(1389,1040450275608510671),(1390,1121528814205984976),(1391,1116994424628740271),(1392,1228939),(1393,100953275899619970961244239),(1395,576511335945814045),(1396,16617114724944771795730637837180223498),(1397,120956816359563),(1398,106114483200145),(1399,797207507151290400),(1400,32040297801453765893636102),(1401,123616539322239865447612450),(1402,596758433233301074223644999712),(1404,113809789468807),(1405,132502896590993),(1408,111230326070596805665177648),(1409,513463688196710448),(1410,8892393620597372199057),(1411,12953550905),(1413,8486322025257252274310),(1414,132506722214096),(1417,827042477460455760500823244872),(1418,12618009843415447429145),(1420,1666466560019808338),(1421,100059182391339),(1424,1121528813870317752),(1426,12282085511),(1427,1163287),(1428,8486326528305781686415),(1429,1085481871218172070),(1431,1261591),(1432,221207),(1434,1085495067505336465),(1435,118207567044691),(1436,1121515066753458342),(1437,810742502202146832),(1438,118211594018951),(1440,1085463728604979342),(1441,1044962122311000233),(1442,21270102386405180730532719012201644064),(1443,1504253408134668358),(1444,8296332496021207130562548075782162),(1446,544988887400505424),(1447,1002761658545695085601533558850),(1448,125359158263965),(1449,1666456664415027250),(1450,16644776141),(1452,114363102445743),(1453,222108463186019),(1454,8412584596254762442891),(1455,103371643597287042329468950),(1456,118207567044679),(1457,1630361895557636173),(1458,297137347494716231541116469282),(1459,127008761258150),(1462,101167351947411),(1463,14564376781),(1464,14430118089),(1466,16617195862012337906097615703833329682),(1467,12885770273),(1468,136904768463032),(1471,8560329705972183711912),(1472,100616455241874),(1473,15503646855),(1474,1121523315238314134),(1475,136905572950073),(1476,4464621008333423632416),(1477,864770299802632225),(1478,1121521666105204940),(1481,136904768413877),(1482,12322861933837510909966),(1483,576524531696156754),(1484,911193692718559914615343013959),(1485,544757697290793402271590924428),(1486,13892796561),(1488,136902151151773),(1490,117659959222411),(1491,1080992019110232241),(1492,819750800968704143),(1493,1044962122311327951),(1495,105559626563617),(1497,1121528264047395029),(1498,10537320595),(1499,14429692051),(1500,66498447057536491931697290),(1502,16616688715104353167133541411229655046),(1504,123616834470152191827386402),(1509,13624262795),(1511,1080926589241925649),(1512,886434589258986293865833160751),(1513,13208332681419566997542),(1515,1630433364417462314),(1516,1630361895557480459),(1517,114363102445713),(1518,1396179110161997846),(1519,14564352146),(1520,8523373161384344993938),(1521,9150670557827942441133),(1522,963883576465236046),(1523,105560230600737),(1524,130873009199294453656182826),(1525,968389931650171026),(1526,968356942811578464),(1527,74960116241692341310070841),(1528,788223402808057895),(1530,96218408771726),(1531,1040432681274458250),(1533,16711983320),(1534,1040432681274695830),(1535,927808048926826553),(1538,1035927976296177703),(1539,5387070839943407607833),(1541,1049435481946030249),(1542,49483862171671),(1543,11208343687),(1544,4722830383870988599310),(1545,932357286340444298),(1549,10537255051),(1551,1121528814205796553),(1552,12322906976431257542726),(1553,111225898279992691517685777),(1554,118209782194321),(1555,12987016787981905813536),(1556,797233348962942992),(1557,136902151102633),(1558,7084198295981418356761),(1560,8707800051580771631158),(1561,8412526042313250930856),(1562,864790096045736000),(1563,864749957629435968),(1564,99517547561103),(1565,8523413693231168536710),(1567,12416573609),(1568,1117025214175502509),(1569,1080962878159519856),(1570,4361238061868040971532107659731082),(1571,1116978476005138460),(1572,136345952141401),(1573,1558298803491717149),(1574,100952906816085069752877070),(1575,100949106403997718168084494),(1576,968374534997622918),(1578,968374534997680271),(1580,127008962691278),(1581,136902151110825),(1583,96768768532615),(1584,9187577558973266985127),(1585,117112015798416),(1586,53330676416541),(1587,30225580708309479234822183),(1588,1080977166776877137),(1589,436899747295928345),(1590,1121526065158389941),(1592,13651108582384393183287),(1594,1630362445917470767),(1595,1121523315976298665),(1596,69519876230419213707763783),(1597,1099008064873668765),(1599,436884901674221593),(1600,118761685573767),(1601,5387070839945555353633),(1602,851277098341736614),(1603,828762946549137542),(1606,14362230873),(1607,8597218685024632193230),(1608,14362165337),(1609,7651139671),(1610,106115221545133),(1611,96768768655499),(1612,101167352152230),(1613,128104850071694),(1614,105562780737569),(1615,1121502422503882858),(1616,1121514518809747640),(1617,127557711626329),(1618,16711983318),(1619,8855364996965891448886),(1620,7121262966551994310710),(1622,96718788444595699669467183),(1623,13208386729564038815782),(1624,27203930336646697224339496),(1628,130303940485286),(1629,13208337187767973437478),(1631,8486331036855224877224),(1632,16175112368),(1635,614091105974070521880817033383),(1636,136349911556124),(1637,12282208403),(1642,7084252339176946802713),(1643,11745337483),(1645,936862535235526801),(1647,1121530463808970936),(1648,1116991675178483841),(1649,132505044328583),(1650,828762948495360138),(1652,6789226069126523469958),(1653,828762948898177171),(1654,1121523862846480534),(1655,8412526041763293757582),(1656,8412584591307564245134),(1658,1116991675178483832),(1659,100615649910926),(1660,12618536779965952360470),(1661,1540348726748053526),(1662,16644055130),(1663,13355924648408021327914),(1664,1117027412192166038),(1665,9150634513636217192623),(1666,13651113095330339184727),(1667,124806650757288),(1668,74962256293718160435437736),(1669,1026919682631073959),(1671,1121502422705234089),(1672,108203325485551235583762502),(1673,13872496542763753201720),(1674,8855473083357954695207),(1675,103367622207080622914215958),(1676,594245071879327059109264850984),(1677,544988887132012576),(1678,1040432681274720431),(1680,1040449723772100783),(1684,98967590600810),(1685,14942272563556993163270),(1686,927840490828922958),(1687,75264524642109965081100456),(1688,136129065503738978077645951747797083570182),(1689,544988887400448032),(1690,4722803382066648186909),(1691,576523978249003034),(1692,702641815480746077),(1693,66528104644640),(1694,792729753228730503),(1695,9150620988537844391975),(1696,98967590600800),(1697,85771571429409),(1698,11437499296285676986415),(1699,85771571437601),(1700,106115489980561),(1701,828762948562706598),(1702,106115489964177),(1703,72543149938068035941924952),(1705,132506721984685),(1706,1026919682966642856),(1707,108203104088588605979025455),(1708,10847144907794660253719),(1709,7505387856700126030734667175772187),(1711,411078048925814595148352666896638757109794),(1712,896302744545095595916033155121),(1713,136903694753973),(1714,1914089222441812010),(1715,8523413693231168536719),(1716,10537279627),(1717,132504104140906),(1718,127008760971369),(1719,106110926061674),(1721,1121528812863496361),(1722,1396207703235690551),(1723,136347495292971),(1724,1116998823144915064),(1725,153824247165813226898073070772647151149090),(1726,8597218666330316988586),(1728,112443752355270242096021554),(1729,10884029392041627942946),(1730,11142315362309238030383),(1731,131948911910955),(1732,117269494126181939113377821),(1733,132505111232685),(1735,13892706350),(1736,1085481321462112361),(1737,100949475383920686996774982),(1739,1080969471202172961),(1740,98967590600794),(1744,1117005963795832910),(1745,503637843795665278203456558679590902759458),(1747,84672462856331),(1748,136903694672053),(1749,6641602578040792817697),(1750,12953428113),(1751,1121531009470472338),(1753,136902151053457),(1754,1035883995898519639),(1755,927827291655487521),(1756,1080949679992872993),(1759,927820695726727249),(1760,1040455772025577647),(1762,1103508916796055759),(1763,1040450275608486038),(1765,9003074082840069505181),(1767,69823878775441777262977166),(1768,16443138194),(1769,66528104685657),(1770,1035937327380496551),(1772,963856088674541596),(1773,12282110087),(1774,14429905038),(1775,136347093049433),(1776,9150512881256066572303),(1777,106390194929469433955590176),(1778,100617193644201),(1779,4722884447410435317786),(1780,11142090152090762821673),(1781,136347092787257),(1782,1085497814405152882),(1783,1121528813870317781),(1784,1121528813870252205),(1786,8892141388778985103474),(1788,411078048925822023393198867443441444667426),(1789,589390329183402365469957920360253899292686),(1791,15827824379233628250182),(1792,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2742541ccc70465 0x17e43d349d1881e 0x34144254a878176 0x144c286885b1106) (w 0xa6e14d872c9097 0x213c448895110d9 0x2ae055813a92a3 0xd5a548c7c70e91)) (q (w 0x284440e4a9b93b6 0x27254fc8130e82 0x17fc6b7409d800e 0x5844154aaf803e) (w 0x9041ed8d1a9057 0x14b40ec855c87b7 0x2ad60938da69567 0x1b4a55cc08f121d))) (q (q (w 0x4a55dc127024a 0x3f408188ff02be 0x342c68389fe9587 0x24d42cd864e9593) (w 0x26d2327c37b1756 0x24d449c8ba90062 0x2b5e1e8835a8063 0x2b96505809f1b9d)) (q (w 0x2b5a57bca0b13dd 0x1a256bc37b1416 0x36d44364afd8106 0x6bc5c18c3a95ff) (w 0x2c3e0698a1c9613 0x2341198a570371 0x295e00480bb04b2 0x35f234cc6991845)))) (q (q (q (w 0x1f12588c2070daa 0x2c5e0b4816d19fe 0x8bc0c78b2f0571 0x19844048237022e) (w 0x294456f4b1d8bf6 0x1e6a56fc9d70686 0x219c61c811d01b6 0x9341298cf50296)) (q (w 0x275c56f81170146 0x26843aa40db8176 0x275c08b80db15bf 0x275c08b8ade81b7) (w 0x22dc0ae877895bf 0xf7a591c237163f 0x8c458e802d0126 0x2b7c5918b1f045e))) (q (q (w 0x77c06d801f1042 0xbfc180811713ae 0x35a45db86a8805b 0x24c35440db91b6) (w 0x34ec44e42ff8132 0xf7e151813a8603 0x2c1a56fc99910e5 0x2c765518b078616)) (q (w 0x8941138c6714f2 0xada58fc5fb129a 0xd0c18582c714f2 0x2c7c11b8a798682) (w 0x29e258fc5fb0cc2 0x1e6253cc5fb0cc2 0x1d458f4b238bd2 0x10141ae84bb0802))))) (q (q (q (q (w 0x24fc68d86bf08fe 0x20bc2fa889d093a 0x9405d88071106 0x2cb647a891b0d66) (w 0x2cce4398c931421 0x2ec403877f1659 0x346c4c4888e8eff 0x227464981090332)) (q (w 0xcfc16382f1056e 0x29e41328a0d0636 0x52c07381170196 0x1d4c0478dad029a) (w 0x19843bf88991666 0x20bc47a85fb1236 0x2ec40387ed1106 0x944398adf10ca))) (q (q (w 0xada084c4731086 0x3c416b88f10a62 0x4f413d84428a63 0x220c08e8c4b0782) (w 0x31ea13dc8f50d82 0x84426481451b5e 0x22641a081ed041e 0x1d4c50683a5063a)) (q (w 0x1e6406d8bb71742 0x22742598a4904f6 0x125425684ab094e 0x1ddc42a80bb100e) (w 0x219401288f51236 0x23a4327888e83db 0xd0447d82371132 0x1e6406d83210ea6)))) (q (q (q (w 0x141c0f68a6d099e 0x246c4a6889503ce 0x2ec40388f50bf6 0x21543bb8843004a) (w 0x26c32941ed90ca 0x1fb408481ec84f7 0x1142084c87315be 0x34d46258a6d0812)) (q (w 0x378c3608883099e 0x22520f6c8f51236 0x36c6df865d1432 0xc7647a86a107ca) (w 0x7b41f480bd163d 0x133c5738d351896 0x9418e8799023a 0x2ec4038883105e))) (q (q (w 0x7b642a88f50d82 0x2c7c1f781211a61 0xc761d688f50d42 0xfac21d84cd09e5) (w 0xd7c1b3831d00f6 0x324c07888f1162a 0x220c41787cd0eee 0x246c35980bb100e)) (q (w 0x21cc08481ed11ea 0x1ee3f6886515be 0x14f2084ca8b0acd 0x7ec22e8393080e) (w 0x232446a88cd052e 0x1f3409c8d3b05fa 0xb840b0801f105e 0x7b63bb84ad103e)))))) (q (q (q (q (q (w 0x7ee4728ded0869 0x1a3433884091199 0x8f41868a950c26 0x58463f81390472) (w 0x23c084431d859e 0x22540f38731139e 0x226421284350ad6 0x207c3f682cf07ee)) (q (w 0x31fa084c07b003e 0xc744218109046e 0x20bc3e684cb099a 0x207c0b087ed1106) (w 0xaca084c07b003e 0x223c3098199051a 0x8e411e839f0d22 0x18542028407046e))) (q (q (w 0x4e444e84a70956 0x29b439786db18fe 0x220c41787cd03da 0x1fb416783f71132) (w 0x7c40f877702c2 0x1254030431d80f6 0x226469d8a6d113a 0x5843f682cf07ee)) (q (w 0xc7403d801f103e 0x4263bb88650212 0x152c6f88b931419 0x1cbc45d8a7f113a) (w 0x141c2fd8a8d0d06 0x1ec40f8161003e 0x23946fa81fa863b 0x1aa414e806683f7)))) (q (q (q (w 0x7ec1748ceb156e 0x227447285f9036e 0x22ec33d879914fe 0x1cbc30e84c9099e) (w 0x7c212831d14da 0x219403d881f02c2 0x105c45c869080cf 0xb7416c84cb099a)) (q (w 0xfdc48f8a6d119a 0x20bc3e680671132 0x58400f87ed1106 0x19e432807b103e) (w 0x19ec2e8830f0f71 0xfdc48f861d05b2 0x220c41787cd0482 0x207c0b0801f0fda))) (q (q (w 0x12b425584a700f6 0x6dc1368898836f 0x125464984ad113a 0x1ec3bb83e500ce) (w 0x2b12033c109100e 0x23342df84c9092a 0x362c202836d0db6 0x1f2c50682370616)) (q (w 0xb1c17482ef0672 0x19ec40f8161110a 0x7ee03d801f0c3a 0x7ec50682bd197d) (w 0x1ec2bf81ed113a 0x42440380671086 0x87465d426d8eee 0x1b8422288550a92))))) (q (q (q (q (w 0x138c31c856b0752 0x132c204888f0b4a 0x2334546836d0992 0x141c44a85bf14da) (w 0x155c3d485e3092a 0x1c7c4428883105e 0x23d448d8de30e5e 0x8dc44e857f003e)) (q (w 0x1ec40f87ed047a 0x11642378894853b 0xc2c14e826d0512 0x7ec39889cf0f9a) (w 0x378c2bf81ed113a 0x7c0b088f51236 0x42440380671086 0x8e411b877710ca))) (q (q (w 0x1ec40f87ed047a 0x23342658b4e8213 0x2a54309867114da 0x8f4084833505b2) (w 0x220c41787cd0472 0x246c6f1861d0cf6 0x1ddc0b087ed11ea 0x19c4218865103e)) (q (w 0x207a084c07b003e 0x1a420f6c07b061e 0x29b446684cb0812 0x23d448d8de30ce2) (w 0x8e40f688b683f7 0x1ec00f881f0fda 0xb64084833883db 0x187433d87cd0c26)))) (q (q (q (w 0x7b4417888303f6 0x19c4218865003e 0x1ec40f877702c2 0x8f416e82fc8213) (w 0x248c64981b684db 0x210c13681091132 0x58400f87ed00ce 0x19e03d881f0eee)) (q (w 0x44433883cf014d 0x23d431286db119a 0x29b42658864814f 0x105420c86710d1a) (w 0x7b43098179014e 0x20bc3e687c705b2 0x8fc0b0801f1106 0x1fb403d881f0ea6))) (q (q (w 0x1d4a053c0670eee 0x29c16e81610f8e 0x207c3f6877700ce 0x19e439807b003e) (w 0x23e203dc3c911d5 0x1aa464980331356 0x49442a80e710ca 0x35a44d080db029a)) (q (w 0x3392053c067011a 0x50a06dc0671472 0x49c03580e50bd6 0x31842df80db001a) (w 0x16ec22d8a0d1932 0x19c3bb82cf100e 0x1d4c12583390afe 0x1ae012861d0cf6))))))) (q (q (q (q (q (q (w 0x19a06dc711100d 0x347440340e5813e 0x42616380670e22 0x201c088cb931bd5) (w 0x94450687110b2e 0x19c12d881f04ae 0x17042aa8dca836f 0x22143bb82e1113a)) (q (w 0x1c4440381b70222 0x207c506898b05fa 0x8dc12d825104ae 0x21ca088c30b00ce) (w 0x184c2ed806103f6 0x1ddc17082dd113a 0x6de441882f0f9a 0x223c647871910a9))) (q (q (w 0xcc42ed832d00c2 0x6dc2ea889d0a96 0x22542fb85b510ca 0x168429a8b51080a) (w 0x1a84442859f1512 0x6de39788bb11ea 0x13ec1238613124d 0x101421288730ea6)) (q (w 0xec442180e507fe 0x20bc3e68865088a 0xeac44a856b1106 0x22542b388f51236) (w 0xc3c4c581b70ad6 0x1c9c185828d0222 0x7b639889cf1542 0x1ddc00582e11139)))) (q (q (q (w 0x21942228843149e 0xeac0f682fd0212 0x32e444a8d3d0ace 0x6dc2b585770aea) (w 0x2214193830f1316 0x1cc44e7830b00ce 0x2a84088828d04e6 0x14740c6400b8e4e)) (q (w 0x32e42b28d3d0372 0x2254033856b0aee 0x132436d88728213 0x4242d085f7080a) (w 0xa042da870f0c76 0x22ec19d85350baa 0x2ec39889cf0e5e 0x30fc16385f5113a))) (q (q (w 0x2c40f806712ea 0x2a84185828d0222 0x604605400b8e4e 0x96c5288a0c8213) (w 0x268c64a411180ce 0x96c19d81090222 0x2c00f80bb0bea 0x116c6f5400b80ce)) (q (w 0xb1c38888071a3a 0x283455082fd04e6 0x7c11b800b00ce 0x290444e4111903e) (w 0x28444818593092a 0xb1c37d86c90836 0x21cc00f881f05fa 0x8dc00588990c3a))))) (q (q (q (q (w 0x19c1278753003e 0x16ec06d41118222 0x207c08881d105fa 0x36e11b8067003e) (w 0x1a3444e854302f1 0xe542b5830718da 0x115c2c985910a6a 0x1bec2e8861b0992)) (q (w 0x18742fd88cd0db6 0x1f3443989990836 0x2c44c8883105e 0xa241938c29046e) (w 0x36c129824d141a 0x1c9a06dc34100ce 0x2d1206dc0db0616 0x446441882f095a))) (q (q (w 0x21cc50880a70ea5 0x1874364872f128a 0x1ee41e08864836f 0x6dc64984a70956) (w 0x21cc441882f0f9a 0x187433d881f1316 0x223c43981111132 0xc3c18687771132)) (q (w 0x36c40f800b0e4e 0x96c5e740db95be 0x446033881f1852 0x6de6f8854b0731) (w 0x34d20f6c29912b1 0x17c4d6424782b6 0x3f457142818806 0x210c649812510aa)))) (q (q (q (w 0x19c118896505fe 0x2ecc2d3429d892a 0x3084589835d0a3a 0x19540dc42bd8766) (w 0x179c06d8c3f022e 0xa04119852906f6 0xaf44218a2f013e 0x259c31e829d03be)) (q (w 0x12b42558855113a 0x1e6444a87771926 0x220c41784cd099e 0x1cc434f8067110a) (w 0x233436d8457092a 0x36e2bf80251332 0x944cc8ddf1199 0x36e06d8864857b))) (q (q (w 0x2c08f81210c21 0x6c14e869103be 0x28646108799071a 0x1f3443284cd099e) (w 0x115c0128883105e 0x1cc434f82bd00c2 0x9436d88cd092a 0x225406d88991332)) (q (w 0xd744638c8c8017 0x1cbc38f818f0a4a 0x290206dc4951332 0x2264506859305e2) (w 0x19c12d824d04a6 0x233424a861d0df6 0x2c11b80251332 0x19d4506429d857a)))))) (q (q (q (q (q (w 0x179c29a81d50b26 0xb1c11b80670f3a 0xaf414e881f05fa 0x233424a800b046e) (w 0x266430e86fb004a 0xa7658188068017 0x210c1d580e507fd 0x1cc44e784450ace)) (q (w 0x2844070889881cb 0x17dc3a98dbf0b7e 0x50c107821700da 0x73406880c700e2) (w 0x1b60128885030e 0x165c643813712e1 0x2e4c22d82830bee 0xb040368a0d0b82))) (q (q (w 0x19c2dd8bfd09ba 0x8c453582fe80e3 0x39444c81df0b2e 0x14d42b588650b1a) (w 0x28342e08b930bee 0x132430e86fb110a 0x2262063c067112a 0x3ec0358c87015e)) (q (w 0x61c64c81ad014e 0x1b468e806b80ce 0x19c2dd8071018e 0x1874364872f128a) (w 0xb1c185800b080a 0x262c53684c905fa 0xa740128999116e 0x944cc82fd1bd6)))) (q (q (q (w 0x28340d7806a80db 0x22746d485bb1932 0x1cbc4a280671ba6 0x125417e82c70616) (w 0x266445b898b00da 0x3406d406b804a 0x326416085351ba2 0x12546d485e70bca)) (q (w 0xc040338bfd111e 0x13a417e82c700d6 0x944cc800b00da 0x168c44c406b853a) (w 0x1764089853500db 0x1cbc45d80251ba6 0x8dc00584051332 0x9644e86cb00d6))) (q (q (w 0x10141ae83e70115 0x74c3a940718756 0x2264206841b1086 0x22e20280671656) (w 0x106c4218cdb0ea5 0x29e2028067081a 0x210c5c6836510a9 0x15d40d28a851b52)) (q (w 0x29c44c85a10aee 0x6bc447852506ba 0x19c442808b031e 0x10144cc872f0e3e) (w 0x63c595408b8016 0x77c2b380710a4a 0x15ac44a888f09da 0x19c4c085a1073e))))) (q (q (q (q (w 0x1cc44e7872f0e3e 0x22c00584051332 0x159c44a4071846e 0x8c41ff81df0756) (w 0x161c42187530122 0x1c444c840d0836 0x266439889cf00ce 0x1c611b800b080a)) (q (w 0x1c429a858900d9 0x8dc0058405004a 0x234119402580d6 0x2bb4591886480d7) (w 0xffc6d983ab141a 0x210c3a9809113e6 0x17d444c840d0836 0x266439686bb00ce))) (q (q (w 0x9440f800b080a 0x2a9c10a8a0c80db 0x22642d08dbf14a2 0x44440f8843081a) (w 0x1c60058405004a 0x168c038808d1935 0x210c6df840d1132 0x94088840500ce)) (q (w 0x14c43bb40718016 0x2634447837b10aa 0xd7428485a31132 0x2441198401031e) (w 0x1c7c4a2861500ce 0x44420289990e5e 0x9440f80bb100e 0x1c4005806d113a)))) (q (q (q (w 0x226468185a28117 0x1c404587530836 0x1014012811100da 0x2e43980670016) (w 0x4e2012c9170681 0x19e193801f0b96 0xfca036c09f1019 0xd7440d880d186e)) (q (w 0x27c05d87d71b82 0x1d400f87310d3e 0x1c605d87d70a0e 0x37040d78a631671) (w 0x1afc24a8b388117 0x7c0458935101e 0x6bc2838dc106ba 0x22e07380bb0fae))) (q (q (w 0x166c1ff86551875 0x17c5c0808b0aba 0x3554003800d00b6 0x2fc0388233139a) (w 0x141c48881af102e 0x28ca02fc0bb0fae 0x24c4b440718176 0x22e05d87d700be)) (q (w 0x30d404580fb02fd 0x6bc117855d04a2 0x17c28386e90702 0x1042045c0bb0fae) (w 0x20343a080a78d32 0x3ec3d38097010a 0xab404585c71226 0x244429a851d003e)))))))) (q (q (q (q (q (q (q (w 0x141c3748dc106ba 0x8bc11b896900ea 0x2ec3eb81af00be 0x1d04053806c810b) (w 0x30d4392824f103a 0x2145fe89590532 0x8bc1c08075046e 0x14d41ae805f12d2)) (q (w 0x7c28389111b82 0x2ec3eb81af102e 0x1b625188a880bf 0x2402042c4c50295) (w 0x10dc2d9408b9146 0x1bcc304868904f2 0x16142b984590de2 0x10c00d81ff038a))) (q (q (w 0x32bc11489e9071e 0x1cc446885fb129a 0x11c41e2872d138a 0x107461040438a02) (w 0x49c0928170812f 0x1f41b383f0815f 0x125c27584c114ca 0x259a063c49b09e2)) (q (w 0x1d6a06dc4cb099a 0x38646d8d69176e 0x3961c3832714ce 0x446266840709e5) (w 0x3943b384390015 0x1b04063847e81cb 0x23d405b86a10d66 0x1d9c07380870eb6)))) (q (q (q (w 0x1d6407081490296 0x181c4d0875d0eda 0x27943b340c79ad2 0x1acc27580e1029a) (w 0x21c30388f514de 0x45c09381250eb6 0xc9c53380e5018e 0xa2043c3870ed6)) (q (w 0x304c20f83d100de 0x534092875b0066 0x1d940478d69173a 0xe1c1938a67010e) (w 0x27b410e83028053 0xa43b4408784fa 0x1de42fa8774818f 0x34da072c5ff0c06))) (q (q (w 0x1d7c005827d163a 0x53408b80e70176 0x3943ad80830296 0x1dca09bc8db0ed6) (w 0x23c3b28ae70766 0x133c09b80fd029a 0x31c3b080e50eae 0xfc209bc7690ed6)) (q (w 0x180c3fd41438d46 0x3943b541a5900a 0x74e17882aa81cb 0x856431860310b1) (w 0x10e43b484a310cd 0x33ea10bc4810906 0x21d2118c76b01e2 0x180c557424f8dd6))))) (q (q (q (q (w 0xa0e0f3827990de 0x2ec40285fd1011 0x39400f4299803e 0x23a44588d5681cb) (w 0x392155ca59053b 0xcfc00f42bd81e2 0x2ec15e898285b3 0xd744de42bd803e)) (q (w 0xbfe1a0801e85bb 0xcea180c50716fd 0xc0a18ec01f0a2e 0xcb613e8caf1396) (w 0x264c602830b0016 0x14d40ec854f067a 0x99c05d85f51306 0xa0c2ff833b003e))) (q (q (w 0xcea1c0c01f04f2 0x2f5a1c7c01f0a9e 0x14d4337859f139e 0xcf4185832d0606) (w 0x15fc280827d06e6 0x9e4005801f04ce 0x221c41880bb1306 0x264c69f801f0bea)) (q (w 0xa0c05d8381071e 0xd5a196c01f0bea 0xcec2ad839d0842 0x7c2fa832d11be) (w 0x1c2c359821686af 0x260c2da8977057a 0xd0210bc01f0176 0x219c10b85f70b2e)))) (q (q (q (w 0x7c05d80050bea 0x35e43ef81b506ba 0xc419d800b0bea 0x85e00f80bb063a) (w 0xcf42fb85c305ed 0x85c2cd89db0b2a 0x35e418e80bb0676 0xd5c283801f0bea)) (q (w 0x85e19688df0436 0x156c1a8839d1535 0x3c416b8598857b 0x144c180e511b2) (w 0x33821abc01f0176 0xdce00f831f0636 0x141c15e803106ad 0x17fc19d88590016))) (q (q (w 0x2ec18e832d042e 0x7c2fa88df0436 0x27ec15e89ae842f 0x17fc16b886b0cb6) (w 0x237c05d898304f2 0x7c2fa899301ca 0x196416382d8857b 0x264c15e8831110e)) (q (w 0x15fc10d827b1272 0x260c1b988df04f2 0x141c00f80bb0bea 0x1664503879a857b) (w 0x3c446c83570d9a 0x2ec4c180e5000a 0x132415e8cfd003e 0x2c00f85f5042e)))))) (q (q (q (q (q (w 0xb662f78216857b 0x29ec0ec85f30679 0x85c15e826705b2 0x10e426041d9803e) (w 0xbfc13582ea842f 0xd5a133c01f00f2 0x14cc0da80d70ca6 0xfcc5ca835d10ea)) (q (w 0x9e405d8cfd0766 0x141c005826b05d6 0xa7206bc01f0bea 0x86c06b8993145a) (w 0x1a8405d898304f2 0xa0c11b82250ca2 0xdcc0ec82670016 0x35e00f85f5065a))) (q (q (w 0x7c2fa83730681 0x270206bc32d01ae 0x1e320ecc1190626 0x288a133c7970c06) (w 0x1b14133811b062a 0x6440cb82c70522 0x193430a82b9056a 0x7c05d80d7034a)) (q (w 0x192c49483030612 0x350215ec283044a 0x99416ccc430c06 0xaaa175c01f04be) (w 0x19641d182c70b6a 0x15a42b283470b02 0xa74325850f0dce 0xa762e388e90a02)))) (q (q (q (w 0xaae43686031119 0xc2217fc9c30a59 0x24a437389c51ab6 0x20dc3018840863b) (w 0x10e40028031065b 0x2d44133811d1352 0x159467f856b0bee 0xc600f80bb0252)) (q (w 0x1bbc30d87d30611 0x192c11280750062 0x8dc1418215063a 0xbfc2a985510016) (w 0x7c10d80bb0a0e 0x764133403181ae 0xfc1a385110d8a 0x15940b381910032))) (q (q (w 0x88c18183090ad2 0x253430d89cf044a 0xb64386870903e6 0x16d42e085dd0b5e) (w 0xbfc2a9827d0062 0xa7415580bb0a0e 0x8dc005801f0436 0x852018c0d70506)) (q (w 0x39c15e4129823a 0x47c0a5814900ea 0x9f411b8117042a 0xad20ecc0d70016) (w 0xcfc03a82c7164e 0x89400f800b04fa 0x19bc33689370c2a 0x9f401881d90612))))) (q (q (q (q (w 0xd0400582370506 0x2ec0d28279003e 0x692018c0d7003e 0x69600f80d70176) (w 0x5c07480771445 0x8a42d7823b0596 0x16d411189ed0572 0x154c29685e3031e)) (q (w 0xbcc0dd827d0506 0xb2c36f41d9803e 0x19642b485650476 0x7641558501053a) (w 0x1f2443f882d0ea2 0x9e42e380d70506 0x76415542238376 0x180c44f8749053a))) (q (q (w 0x35c141821b0446 0x18544d380e504f2 0x19bc3368937139e 0x141c16c827d0606) (w 0xc2c06b82830016 0x7c018831b063e 0xbac62d40e5834a 0xc6c18f80d705b2)) (q (w 0x25fc072801f0062 0xbc416c403181ae 0xd0206bc01f05e6 0xc401b897f04b6) (w 0x93416c40e5803e 0xdc6878ba10682 0xda0d2c01f0062 0x7c01881d992aa)))) (q (q (q (w 0x17dc1c188708447 0x1cac26484cf0df6 0xecc61082138426 0x124c03a835d065a) (w 0x31406487dd029e 0x11ac25a80e315ca 0x69413381d30186 0xdc00f89f30bea)) (q (w 0x147407285c10062 0xecc1098a188187 0x25cc03a87dd065a 0x33414380d1029e) (w 0x14d41d385590186 0x8dc09485e3042a 0xcf44f985c11ac6 0x2ec11180d705b2))) (q (q (w 0x9e401880371a1e 0x3942fa81a504ce 0x94c16c40c3803e 0xc7c018803704b6) (w 0x31600f80c30636 0xdcc064c1090675 0x30c018803712fe 0x178a066c0c5003e)) (q (w 0x269c2d785b50212 0xaac280827d0cda 0x27dc13c850718ee 0xc401b830b0016) (w 0x3342fa82d901ae 0x7c061831b063e 0x17d41338129018a 0x7c0618321019a))))))) (q (q (q (q (q (q (w 0x2a5c12980c8818b 0x2ec061831b063e 0x3260188037003e 0x94c0648c5b0531) (w 0xdc05d80c5152e 0x30c18d831f0062 0xc62fd801f803e 0x31c1f640c38cc2)) (q (w 0x31c3b040c581e2 0x3260af875a818f 0x23d2066c01f1959 0x7c17a40d7803e) (w 0x9f416481ea81c7 0x39c55140e58386 0x8843764129803e 0x69600f870504fa))) (q (q (w 0x36da0e9c9fd1081 0x7c19c41eb9742 0x85600f83328427 0x13da111c01f09f5) (w 0x7c2ec424d803e 0x9e600f85d484cf 0x1632141c01f0b21 0x7c27c4287803e)) (q (w 0xa7600f84f28533 0x164a155c01f0669 0x7c4ae42bd803e 0xbae00f8a6c85b3) (w 0x2a92179c01f1545 0x7c30e42f5803e 0xcb600f88c8863b 0x1cb2199c01f0e5d)))) (q (q (q (w 0x7c3984335803e 0xd1e00f877c8673 0x2a4a1abc01f0af5 0x7c4664373803e) (w 0xe0e00f8ae68703 0x2e5a1c7c01f11a5 0x7c36d439d803e 0xe9600f866a8747)) (q (w 0x22da1d4c01f1409 0x7c0bb43ad803e 0xb5600f82d482ef 0x174a1e0c01f13d1) (w 0x7c4d243cf803e 0xfae00f894a87d3 0x25e2208c01f0e4d 0x7c69b4415803e))) (q (q (w 0x107e00f8ad2883b 0x353a210c01f11a9 0x7c3e34437803e 0x2ce00f80b28877) (w 0x18a221c01f09a1 0x7c6084063803e 0x114600f8a6e888b 0x379a235c01f1bc5)) (q (w 0x7c17e4481803e 0x129e00f8ace85fb 0x3a262c01f1bf5 0x7c382400f803e) (w 0x138e00f873489a3 0x11c2275c01f0d85 0x7c34d4471803e 0x13de00f893e89e7))))) (q (q (q (q (w 0x1d1227cc01f0d7d 0x7c42444fb803e 0xfe600f83f88a13 0x232a292c01f1159) (w 0x7c4834529803e 0x14f600f86b68a63 0x4f209cc01f0271 0x7c4f3413d803e)) (q (w 0x152600f8aee8a87 0x28fa136c01f04d9 0x7c548454f803e 0x155e00f873a8aa3) (w 0xfda2adc01f12a1 0x7c1ed43f7803e 0xa6e00f829a87b7 0x2c7a0fdc01f03f5))) (q (q (w 0x7c4e8457b803e 0x161e00f89d48b03 0x29a123c01f048d 0x7c53b40a7803e) (w 0x10e00f80428b13 0x44204bc01f012d 0x7c1274111803e 0x21840f38706803f)) (q (w 0x584616424f90c6 0xf642d585f68b1b 0x101421585350bba 0x2a242cf886d0f3e) (w 0x9442bb890d0b42 0xf664378ad10016 0xe41b2838f10dd 0x354436818f188a)))) (q (q (q (w 0x27c5fe800b0586 0x24b407d821b127a 0x532215c0990126 0xc4409c459181f6) (w 0x92c1ec88708b27 0xb1c3a4881305fa 0xbbc17483870022 0x23404f893d0856)) (q (w 0x204c435821b0b22 0x4941dd40118176 0xf660a68149011e 0x1342215c09f121d) (w 0x25bc408459183be 0xb3c09c45959032 0x168e62887a28b33 0x25c214cc4050531))) (q (q (w 0x90c36845a5824e 0x90e48e824d046e 0xada2d5c0c313d9 0x63c2d545c38186) (w 0x174e0fe82fc8b57 0x292a2eac40d01c5 0x9f406182b9031e 0x6c4167875b0126)) (q (w 0xbca049c0fd01ce 0x39c04981b184fa 0xce42808d648127 0x17be35e8ab08bb3) (w 0x16c105863f03dd 0x17ce4a6803083df 0x7be10581ef03e1 0x1e4a105c4910071)))))) (q (q (q (q (q (w 0xfe22fdc795071e 0x186c13b83dd052e 0x75419e45fd8062 0x26cc185855d0a5a) (w 0x186c430850707ba 0x2c3fc827d0062 0x19cc17945ff831e 0x2c43387f904fa)) (q (w 0x11d424580388c07 0x32c416f8267092a 0x1f6c2d985b7085e 0x326415f828904e6) (w 0x2c28080bb1022 0x2162245c35d10c2 0xb1c1338a0309e2 0xaf41c5818f0916))) (q (q (w 0x15bc2b68abf195e 0x217c58085010a6e 0x141c11b8de51a12 0x234437e886310c2) (w 0x22ec19a89c50672 0x2ec00588670666 0x325c038822e8917 0x325c67440718576)) (q (w 0x217c29b8caf031e 0x122c62f8071095e 0xce4468886310c2 0x39c301800b10ce) (w 0x14041a9894280e3 0x157409e885f007e 0xafc186818304e6 0x141c1c88be91932)))) (q (q (q (w 0xcd44e2885b104a 0x904112824f031e 0x39c30180bb1022 0x1c401b81e710c6) (w 0x2c018894d10c2 0xe2c2db8cb08577 0x64c689856d157e 0xc3c186850100a2)) (q (w 0x2acc066885f1602 0x9040c782bb058e 0x20440388037049e 0x141c07386030176) (w 0x2534341886310c2 0xce446886fd0062 0x2c43383331176 0x16cc518860280e3))) (q (q (w 0x124401c847508f2 0x37c55f849506ba 0x141c559885f0a02 0xce4468886310c2) (w 0x2c4338335138a 0x32ba15dc2c700e2 0x342442f83538a6e 0x2ec408824f006e)) (q (w 0x63c0e589ed0ff2 0x218428382c70576 0xc4330894d10c6 0x2c433833911a2) (w 0x204412780368577 0xe460c780bb035e 0x1fe423ac67313d9 0x63c1a9885f0722))))) (q (q (q (q (w 0x19844a6886310c2 0x219c19c88d10062 0x198423a448b8016 0xb0c3fc88670062) (w 0x2c15d80710916 0x11dc1ae820a88eb 0x37c55f85b3092a 0x1312105c00b0a02)) (q (w 0x2e41878241177a 0x17fc09e83dd1022 0x42413c80370b72 0x14b40dd853503aa) (w 0xac4105885f0aba 0x180c13e8475003a 0xaec24582c30ff2 0x23444e288bb00e2))) (q (q (w 0xce419a83330c36 0x2c28388670062 0x218442d87b3104a 0x14bc09e407190c6) (w 0xd0440841bb81ce 0x190c181861f061a 0x6840f9820703be 0x8dc0de8579045e)) (q (w 0x186c13e885b0f66 0x63c28e800b0062 0x29c3a34207806e 0x14140a78933011a) (w 0xdc1ae80e7022e 0x1f942de40a790c6 0x16cc22a8297017a 0x10742af81e90b5e)))) (q (q (q (w 0x81c14380a709a2 0x14b429985350376 0x27b415a818f003a 0x21843d988250a0e) (w 0x9f403885c710c6 0xce437e80310cc2 0x760058335138a 0x16cc6c080bd0fc9)) (q (w 0xa0c4708286814f 0x3d435284408377 0x115405e82078e1e 0x16bc2d98d81014e) (w 0x78c14881bb0abe 0x9f4268841d03d2 0xcd44e283390dfa 0x29c22a82068417))) (q (q (w 0x157c2d785b31b02 0x325440840a78376 0xb1c14482c91b32 0x7a40f180a68377) (w 0x271419c86fd04fa 0x29e10580b9066a 0xc0c185833f14a9 0x21843d98825014e)) (q (w 0xc430d827d0b8e 0x31dc0dd82c70a3a 0x3662053c00b0a0e 0x7a664a833d0636) (w 0x31dc053823714aa 0x4f2053c2c70a0e 0x29c01b89c70a0a 0x253413e88610562))))))))) (q (q (q (q (q (q (q (q (w 0x2042053c00b0062 0x240411b8241067a 0x4f41ee830b130a 0xc4163861b129a) (w 0x77c1948302840f 0x8dc0f4822f1022 0x48c26841e9858e 0xc2c19f88110622)) (q (w 0xc000855f0606 0x190438b81a11b02 0x15bc30686130c62 0xdc0dd81e9050e) (w 0x14b429a8553040e 0x29c15c818f037e 0x141c28e801d058e 0x218c430885b0f66))) (q (q (w 0x198413e80710b8e 0xce437e80310c36 0x60058335138a 0xdc001c1d50211) (w 0x14d41d38d570ab2 0x1c443085e30bca 0x1f6c2da833911a2 0x271413e800110be)) (q (w 0xe200ec00b066a 0x14d4529852108f6 0x124c01c40a781ce 0x39c217835d08f6) (w 0x2e3452686a68213 0x14e460680390882 0x29c2f081090a42 0x26cc05e8037187e)))) (q (q (q (w 0x7416389ed056a 0x1f6c2d985b508aa 0x2714000885f0a02 0xce419a866111a2) (w 0x2c156827d0062 0x218442d882510ba 0x13fa000c07110c6 0x7610983731782)) (q (w 0x74053cbaf10b1 0x16d42f182c70ed2 0x171c42d87b30fb6 0x2c28080bb1022) (w 0x358409c401d90c2 0x42619c89cf0426 0x135a0d0c0bb014d 0xe041e3845309aa))) (q (q (w 0x1994171885918d6 0x36640f986370c26 0xe7412780370b76 0x326424a85b5031e) (w 0x42416385e70bc6 0x2e4c00e82770342 0x209429a853b0a72 0x171c431885b0f66)) (q (w 0x1fe405d881100e2 0x19ec43085010002 0x2714018894d063a 0x116a00ec00b066a) (w 0x6f40cf41098306 0x7cc1b9821307ee 0xbbc6cc8769014e 0x840848c99058e))))) (q (q (q (q (w 0x746578521031e 0x140419c867b11a2 0x1ecc005851d063a 0x1c4431886110b6) (w 0x43fc80bb1022 0x32e463d878a803b 0xfdc11b8311006e 0x2d9c2ee82fd0272)) (q (w 0xb1c40888630a5a 0x217c05f82e91b32 0x2ec0538507003a 0x67e03880010ff2) (w 0x6bc32482e7006d 0xb1c053819f0722 0x1fe405d881110c6 0x29e00e885f0002))) (q (q (w 0x43fc85f30721 0xe20cfc01d10be 0x2ce424a848709f2 0xb0c64c835d01ce) (w 0x217c053819f0a66 0x1c400087f9003a 0x22ac2fb40018a0e 0x1c635980d6803b)) (q (w 0x117a053c4171af5 0x67e36c87eb14ae 0x39c0cf89551675 0x2c13e82f31412) (w 0x67e1998615058e 0x2de2014c1610051 0x68619f8343174e 0xa661a80291a81)))) (q (q (q (w 0x6ee3f8827d07a5 0x23720dfc8db1259 0x355c3f841d591b6 0x4f20f4c8191036) (w 0xa4c175420784fa 0x93e08e84808417 0x9e63c084cf0ff1 0x82a149c9231009)) (q (w 0x1fec13c8781092a 0x26604c80368417 0x15f213cc07106fd 0xcec1a0821116aa) (w 0x10842da85350bee 0xc8419f82c7065a 0x2bcc17e4211892a 0x19c2e58691061e))) (q (q (w 0x30c2033c5b70b72 0x1fec1c084051246 0x95403542b1892a 0x5543fd406b834e) (w 0x1ffc5a881a78f02 0x4cc31a800484ab 0x101445580ab169a 0x2f6a055c4c90ffe)) (q (w 0x2ac39487f506ea 0x202425680df1002 0x32a44028ba10546 0xc841a08aa7058e) (w 0x1fc439f87810d8a 0x13240b0815f02aa 0x2ae3af87fb04aa 0x15f20d3c1a70ebd)))))) (q (q (q (q (q (w 0xa8c2fb814507c2 0xd045538ca9054a 0x9561908dad0d8a 0x9543f881610ff5) (w 0x2ae0d3875f0156 0x1cfc3af815f0ff5 0xd742d340ab8156 0xb418141a7800a)) (q (w 0x9562148b04805b 0x85215dc1170839 0xdc4eb82d1010e 0x186c18186610d06) (w 0xdfc423408784fa 0x197c32b86b30e36 0x1446c80c517ba 0x12045c54215855a))) (q (q (w 0x4ec26481170a12 0x83410783bb0bee 0x142bb8a8904c6 0x258c10a413b92c6) (w 0x109c13185a0842b 0xa141ad8c7b0776 0x258c2bb8189030e 0x2084462879a85cf)) (q (w 0x1274043881285d3 0x167c29a80310842 0x17dc35c830b15f6 0x15dc13182ad000a) (w 0xcf65a685d6810f 0x2bec044808d027d 0x132419e803717c6 0x10d42d08405010e)))) (q (q (q (w 0x31ec1dd82e904c6 0xab400285770302 0x21e10a85b512c6 0x261c54d83471079) (w 0xfac4ab888b10be 0x4d40a580751752 0xeec01b85f70992 0x8dc1318251041a)) (q (w 0xd44544854d0276 0x60410a85b5010e 0xab400285770312 0x2c342fb408792c6) (w 0x31ec19283a70742 0x4d60c389f10aee 0x204a043c0870015 0x296c66484ad02a6))) (q (q (w 0xc7c19282e9018e 0x2d442a685a68277 0xeec09a81dd09b2 0x6240c38263041e) (w 0x15c034413f8aee 0x6040c380fd02fa 0xbb463180578312 0x27c42318d011b8a)) (q (w 0x1232034c1870bee 0x11841dd82ed00ae 0xb9c03484d90102 0x362c54487010a0e) (w 0x4ec4b18577027e 0x6342384057810e 0x15c4b188e680d3 0x42c5ee800a80af))))) (q (q (q (q (w 0xc433080c714b6 0x17d40638a5b021e 0x155412a408180ae 0x31a043c57706d2) (w 0x21c64e413b82c2 0xde402b85f50102 0x15c2fa8081010e 0x21bc6c2886c80af)) (q (w 0xc040188381129a 0x101411b8251006e 0x12542ed87e70dfe 0x16fc02b8181055a) (w 0x17ba040c5770bee 0x9f414d408796e2 0xf941568087000a 0x24341288d2e810f))) (q (q (w 0x25dc5e8413f8302 0x94429a8005006e 0x167438f89a70bde 0x21c1998c1f0b42) (w 0x20403083e5027e 0x17dc2da85bf0a0e 0xc942bb800b055a 0x6240178b508103)) (q (w 0x1c640d3402f8102 0x2164437886d012e 0x132419c83a30d3e 0x2b32043c06109b2) (w 0xbc20280870bd6 0xbe0408057055a 0xccc17589450461 0xbc24a8b8d000a)))) (q (q (q (w 0xab404084c909b6 0x4d4017c0570312 0x21e2a687bc8103 0x141c043818916a1) (w 0x239c17940878aee 0x1234073827d026b 0x10e413e83f882a7 0xc9404385f70b6a)) (q (w 0x1274460418d8aee 0xb44300840510b2 0x258c02b818d1022 0xc9404385f70b6a) (w 0x54c002418d8aee 0x2044b182ad031a 0xbc0c3828508c6 0x15dc19280870bee))) (q (q (w 0x1234073813482a7 0x63621c83f8826b 0x219c13e8135000a 0x16d4142846302a6) (w 0x61c15680870bee 0xbc19289630aee 0x361444840818102 0x26fc6c28818810f)) (q (w 0x1a0c4a68543010e 0x1c0401b82370062 0xab44b180811882 0xce2017c02f00ae) (w 0xbc005408191a2 0x21e1568680805f 0x474271831114bd 0x4d643087951036))))))) (q (q (q (q (q (q (w 0x8ba0a9c1290291 0xdc0ef82510b56 0x54c08b82070612 0x15c0178087026a) (w 0xcd20a9c00b04fa 0xab420581531252 0x264409a4153810e 0x21c01780571036)) (q (w 0x33fc3c540578016 0xc0c2ca85010622 0x134430d89cf0a82 0x9f41f280310672) (w 0x1842ed801c826b 0x13b458881df026a 0x21c01781890302 0x2c2838153027e))) (q (q (w 0x167c2d08057055a 0x1c7c6ab401d8aee 0xdc10383330a82 0xbc2cf8535003a) (w 0x2c2838153027e 0x7602b82ad0aee 0x79c2a081990781 0x8dc1288037040e)) (q (w 0x54c09f802f003a 0xab42bb800b0a0e 0xabc6c0401d80ae 0x18dc30987130dca) (w 0x2162017c2c9059a 0x1c0c50a405793ea 0x35641594087901a 0x2cc41794135856a)))) (q (q (q (w 0xb1c13e87690902 0x31c05d86c50156 0xdfc47d8746827f 0x54e359891b19f2) (w 0x2ac0788a070361 0x132407c813f0176 0x29540878278830f 0x58467c410f97ba)) (q (w 0x30c08741a78fb2 0x30e07c82ad018a 0x47c5ce8b75106d 0x120c26184c1022e) (w 0x21a43db86b30d82 0x204c21c838701ae 0x127c250849910b2 0x61c26480f9027e))) (q (q (w 0x43c03881a6821f 0x61c26480f9027e 0x20341a3881a80e3 0x2ad43d3410f975e) (w 0x10e408785f907b2 0x43e0b0858d175e 0x1fac41b834716ed 0x21644098439070e)) (q (w 0x2ac03880e7021e 0x132407c813f0186 0x236c3d34071830e 0x1634061cbb71ad2) (w 0x43e03880c71026 0x9f417980e7144d 0x136c6b488db0f7e 0xb1c26c8bb70896))))) (q (q (q (q (w 0x2b0c496411f8d8a 0x61e329814d027f 0x61c5138b3d027d 0x13645db844b09b6) (w 0x1c405d80ab023e 0x1dbc0af874a827f 0xf7c04241a790d6 0x4fc0938c1b009a)) (q (w 0x2edc362811f034e 0x2ec055832100e2 0x4a60948ab4823f 0x6fa09fc0fd17d9) (w 0xb3c13e8129176e 0x3094055412982c2 0x31c08783870252 0x29c2038c071023e))) (q (q (w 0x3354409410f82c2 0x1c4087c0c7021e 0x4a616382f2823f 0x2ac0d3c31b067e) (w 0x2a9c21b41bf8176 0xe942bd830b0216 0x45c03a808d0fc2 0x1fac0a4814d04fa)) (q (w 0x5543c2878f01fa 0x2b40eb83428217 0x6fc6d58265015b 0x53402780e704fa) (w 0x42c36780830296 0x36b405d80ab11b6 0x994556410b82aa 0x6fc3308dab17ba)))) (q (q (q (w 0x3c41bf827d0d6a 0x1e2c08580f91bb2 0x2ec05584c902aa 0x42e08f80711b5a) (w 0x4a613281290685 0x9f409481a71a81 0x2ec05580f901e2 0x4a6085811f1b5a)) (q (w 0x1fac0a481170aad 0x15ea0d3c859027e 0x2ec05587e1034a 0x29a40d2c82710d2) (w 0x53408b805b01ce 0x4a40d380830296 0x47c03884c90216 0x3e412787688217))) (q (q (w 0x13240858757026e 0x351c6a1410b80e2 0x3502038c0710216 0x10141c0410b8636) (w 0x4a63fd84950156 0x135a0d3c2fd0fe1 0x200439e88a50866 0x141c53a87f30ffa)) (q (w 0xf942068409100a 0x1fec105812b092a 0x1ffc5c68005078e 0xb1c2e08cde837f) (w 0xbfc5a18213152e 0x152c3f88507046e 0x4a42fa839f1be2 0x75e055831d0cf6)))))) (q (q (q (q (q (w 0x75c00089df1509 0x1ffc5c680050252 0xccc4a281bf0fea 0x12543fd82eb0702) (w 0x1ffc13841d78156 0x10cc22e839c83bb 0x1fd40eb81dc841b 0xe041758129037e)) (q (w 0x25143fd84950156 0x10e41b741298666 0x71c59a81a6837f 0x20142a2873f038a) (w 0x1474055840d081e 0x27e20d3c535080a 0x27bc11580910b42 0x24c449a8ad707aa))) (q (q (w 0x1ffc3fa81bf000a 0xd541a784050a3a 0xb7c58d81a283af 0x20243f887d50842) (w 0x2b7411b826b04ba 0x201439f85750b42 0x75c206840f034e 0x1a3431e86410dc6)) (q (w 0x1fcc3fe84cb01b6 0xccc4a2851d0a0e 0xbac1c083c7080a 0x253405584950ff6) (w 0x4a420541a38062 0xcb41c98066834f 0x1ff43f881a70842 0x13341c087f30f42)))) (q (q (q (w 0x1fec17581291012 0x8443fc80ab092a 0x202417584c90416 0x2ac24a87fb0252) (w 0x19a094cb6f00cf 0x12e406c41a796aa 0x11c420c84cb134e 0x29cc1c082eb0666)) (q (w 0x200c05587f30ffa 0x88c4bd8c4c81b3 0x2bdc3fa840f00f2 0x141c58d80d90a3a) (w 0xefc1aa87d50156 0x9a415840d98b8e 0x15d43f38323152e 0x2ac206880506d2))) (q (q (w 0x82c26d834f0ff6 0x2a5a0ebc40500ce 0x15d43f388e50646 0x77626d834f06d2) (w 0x2c6c0d18a7308e1 0x1f5403383ab1006 0x200c58d85d88347 0x24c41f188010ad6)) (q (w 0x77440284170346 0x1bc20281d70fea 0x69c24a80d90e7e 0x82c26d81290ff2) (w 0xe043fd80670faa 0x1be3fd80ab092a 0x2edc2d140d98db2 0x1bc10580d919ae))))) (q (q (q (q (w 0x19c1aa834f096a 0x36e429a85d480cf 0xcfc11b826b0542 0x1fea037c2f114a2) (w 0x36605587f50526 0x1dac3b484cf049d 0x3c45ee41298eae 0x69e4d383328347)) (q (w 0x4c49681630f4d 0x75e1878da282c7 0x20da0eec41f0f2d 0x1f0c3a4420b97ca) (w 0x846170843a841f 0x2c8456682a51591 0xa9a10ac25704a2 0xb44155422b82ae))) (q (q (w 0x8c61fa80d6845f 0x25a127c1610edd 0x93c1d6425198f2 0x6240c58185186a) (w 0x330411b824f90d6 0x101408f83a284ab 0xc2c2fb84c9161a 0x146428b851b04aa)) (q (w 0x44a08fc00b10d6 0x137212ac2d1093a 0xa160598263820e 0x21ac28b85151222) (w 0x6140144293823e 0x3442014c1890316 0x169c505888906ba 0x309c24a883b17f6)))) (q (q (q (w 0x21ac1ac802905d6 0x47c44083330e3e 0x27c5ce842c8543 0xd1c260883b0756) (w 0x1ec42408439022e 0xc7436484c90542 0x62c0c283350d76 0x2ca150c11f0312)) (q (w 0x14544888ca5013a 0xa9e08f886b0a2e 0x1ffc157cb150edd 0x21ac1998945054e) (w 0x4005843908e6 0x103412842a7823e 0x11cc153883b18b2 0x21ac0c481850316))) (q (q (w 0x21f408f80011102 0x266c1498bee84a3 0x213401482ab058e 0xa842fb830b04a2) (w 0x146428d831d0cf6 0x6240c58185186a 0x47c43e80010016 0x34ac21f84508053)) (q (w 0x18340bc83b90c12 0x25ac280819308e2 0x240429684c90032 0xc3c4a6818f0bee) (w 0xc41e0830b061a 0xdc12081e7049e 0x2c000887d0052 0x145c285851b0a2a)))))))) (q (q (q (q (q (w 0x30d441487bb0a32 0x22040c4818b030a 0x25141574029823e 0x400583330872) (w 0x1ffc28b87b10676 0x62c01480bb0312 0xd746c9411f830a 0x21e4505852b1076)) (q (w 0x22220c4c5170a2a 0x169c5fd835d157e 0x67c19f424f86b2 0x17dc264829d0836) (w 0x1b243ff85190a36 0x93c24a851d063a 0xce434f81890a02 0xccc38f800110fa))) (q (q (w 0x22040c2818b0176 0x47c00585170676 0x4743c8411f8052 0x47c1858321083a) (w 0x145c19d80010016 0xa601480bb0ffe 0x198420e8b0717b9 0xa4435411f8062)) (q (w 0x204c2c488208053 0x1d840368820830b 0x33c082844c80db 0x62e1ae82308313) (w 0xda0cfc2c7057d 0xd5422442319616 0x6240678ba5077a 0x121424485a6849f)))) (q (q (q (w 0x2545e5424f849e 0x93e1278355077a 0xd7424484830009 0x2982128c42f01ce) (w 0xa4e0c480330912 0xe8a14ec24f153a 0x24ec2028bb91a72 0xfec0478147012a)) (q (w 0xd5423284610806 0xa4c226844b0206 0x93e06783e5049e 0x100c1d584c70f69) (w 0x33c2178117028e 0x1d44e386f8828f 0x253412881470296 0x35c01886b30d82))) (q (q (w 0x62412780ab0332 0x51e067867f006e 0x10bc073818b0369 0x51c3498939000a) (w 0x62406781750cfe 0x26c01989ac819f 0x2d72019c29d019e 0xa45c640cf8052)) (q (w 0x62601489b4828f 0x33c20c5c0291865 0xa4663424f8052 0xa4e01489ba84a3) (w 0xdb214ec0290f9d 0xa467742a18052 0x9c60148270854f 0x108a155c0291aa9))))) (q (q (q (w 0xa468542af8052 0xace01489ee8563 0x2b2215fc02908cd 0xa454142e78052) (w 0xbb60148ab885d3 0x852178c0290855 0x7c00240298052 0x2c283827d126a)) (q (w 0x89403c88370bea 0xf044a6818f180a 0xdc3a481e70062 0x21bc11b825b04d6) (w 0x362200fc0bb0ff6 0x4641d486090626 0x65c103827d0236 0x209c3db800b0322))) (w 0xdc05d87fb10d2 0x233 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,15637799081),(2,14362787926),(5,114),(7,292764765258981393),(8,1121496924274450528),(9,657604719695413264),(14,16174653495),(15,132504104607840),(17,8892267496166158344337),(18,106114684674214),(19,13423141001),(20,9187564043225642967215),(21,14429577351),(22,11585672236971910905883),(23,33801217360022313011377338762068873468206637219874),(24,432),(25,14161666199),(27,1425454),(28,1753174),(29,6494010598407284031622),(32,3367548648892260790728930442054176270729756678),(33,156548001685547136136507382776407676731426),(37,129660024460957366941220875),(40,544997684231667760),(41,1121523315976560841),(43,10469769243),(44,1414216048928243759),(46,1035945575932190859),(47,127005874454574),(48,136905372663886),(49,9150620989089882620001),(51,119309226369078),(52,13060808273374600577066),(53,127005338443921),(54,9150449799521846689814),(55,616552476913339778703274139681),(56,14832001057),(61,269902968788146322503121567778),(64,359),(66,6936786505969716838539),(67,69521130762151811252486191),(68,1040428282691068039),(69,91282754682830183748460558),(73,571996610391542078202509271095),(75,481935193277063238),(76,9597673518),(78,113811735830663),(82,100062001111097),(83,18777373921608059924054163248659177506),(85,12214255649),(86,7121235938904768626828),(87,94018781536390),(89,9150666050926625734753),(90,1049465169229701254),(93,1581239),(95,127008761110697),(97,968379483538202688),(98,7084369427269096316951),(99,12885172248),(100,5387070839945555091473),(102,11806425149670160793647),(103,869298643206905995),(106,116010826260627),(107,428),(108,1080977172481114166),(109,117269494288334069109948482),(110,727942899128487870845396770822),(111,544997684231733304),(112,118208037265432),(113,62129386946608),(114,52174531574135881825911141957540126766),(119,1035928528602734689),(124,14362001441),(127,8486470661088258408595),(132,1121528264047124661),(133,869298643475431520),(135,12886179873),(136,12986944727089064566861),(137,36574175444400737622622240),(140,7121226897617364246557),(143,869257953692303382),(148,85769625198616),(152,25942769225122153660669548427196984680334556897306),(153,819741454247182390),(154,767611684168065468537604784168),(155,968359691522678808),(156,35738154893344),(157,105559626358817),(158,58827227914266),(159,118207634554976),(160,6936786505969716838540),(161,1945599024791339022),(163,136903762043084),(169,8701683601828953520849773356326934),(171,136904701575337),(172,7637816838259187646497),(177,7084207329024163233825),(178,80273610948643),(181,203417369329699),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,111234457600773039487164461),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(194,9150449799522517778464),(195,7932757556415071076385),(196,968387729405624455),(197,810744701695393960),(198,522480784801194034),(207,100617260679225),(208,9187559539075186172088),(209,11437499287489583964185),(210,477897449193212140213462319126),(211,371),(216,63225677144086),(217,747768377314694175176274599974),(218,8523413684433464967302),(219,75264524642109967228846253),(220,1035927981128999046),(221,8486367065098192576576),(223,6937391256114866212516770131591240),(228,75264524664630714949877934),(230,12081062034),(233,8855364976076176875535),(234,968360241346519136),(235,4125801216374089959042716608368098586472546338),(236,12953428014),(237,13355929156954645700650),(238,594258371096455074197872984096),(244,886434588447329560670866243631),(245,75263233198863274855743521),(246,8523229028602338467990),(247,1941675),(248,11544125578),(250,118209782366265),(252,1639370192847233067),(253,1010189298781438891347935494169),(254,136351656190009),(258,103367400792108542871592982),(259,517972784711065626),(260,100949475365906288218857486),(261,117661569327182),(262,517967839459205205),(263,79170810601488),(264,4464404825654161514513),(265,1441187618644951072),(267,12765664863547799822410),(268,12323460986805389221902),(271,7711671320714378879023),(273,1585320401054597152),(277,9187523510828996755638),(278,833262149740863630),(279,11806461178467179749408),(280,8486322022506594091054),(289,3549773284930045095105665733754906),(291,436899197003243549),(294,1585320401323098144),(295,869293696008708238),(296,74962293209700666021634215),(298,36574175444400187866800160),(305,118209782341767),(307,1693419987324829752),(310,292759817054060569),(311,648571127261962287),(312,9187514495932623872204),(316,517963990832963606),(317,14430101639),(320,113812742430862),(321,1657386792527724592),(322,74962256289208513494114401),(323,1657386792527921200),(325,279804675603064522010559528989),(327,112443752355270242096283730),(329,98967590625448),(332,1585381974309830688),(333,1035891693687857202),(334,9150670554527864299720),(336,132505379938449),(339,810744151738220686),(340,810742502202245148),(341,98967926169768),(343,116562259992721),(344,98967590600871),(345,69823804979456633566838958),(349,85219869163575),(350,1657386792259289136),(351,1085495068377948360),(354,116010759012502),(362,517972787932512298),(364,29319698144468883111936022),(366,936862531476611143),(370,2434136767347830231678982132613144),(371,9187564043223227007144),(372,74962293209700666021634190),(373,53332488683552),(374,1040449725315334289),(376,1040449725315539094),(377,30790016974870),(378,544983387359035417),(382,35737886392352),(383,8560329705972183736494),(387,172630640795674),(396,134155184078957),(398,413),(406,66528238829624),(408,1121531013564604623),(409,420),(410,416),(411,1441187618913386528),(412,424),(422,14794739153262386675778),(425,108203325485551235583762470),(427,4243215057748501389391),(433,465523393786755840861655188370248951742470),(440,14352026303791855362054),(441,1441187618443493401),(443,1085481323139809415),(448,53332220182560),(449,50583642390557),(455,517972787932479526),(456,11142914411437013393498),(460,8560329705974331482318),(462,63779392733266),(463,1121528813870252208),(465,53332488618016),(466,4026941466),(468,58827899027503),(470,35738154827808),(480,26391433527334),(485,869290946491195534),(487,206716307021912),(488,113813212414094),(489,1035933475196633138),(491,12282282119),(492,932350686049493025),(493,36574175444396339576037408),(494,1414189110893363247),(495,6936809037162194616460),(500,11806208971939372072977),(501,463901001410535438),(502,864791189852258327),(503,1504246261309063182),(504,1504246261309030414),(505,1504245711217672206),(507,508942495779250208),(508,63779392602162),(510,864776896872423488),(517,136352328237113),(520,4026875930),(522,19647258394225192422604814),(526,63225945579546),(527,3579078226249758539805),(528,66527433523256),(541,292764765259038737),(545,129361814882671981649723418),(546,463901001343385614),(547,1085494517749383337),(556,33853944681719847509622818),(559,8486470661086043586694),(564,9187564043225508806832),(565,12986944727088460570656),(566,7600927850414807457873),(567,13355929156955451023407),(568,58830449360938),(574,1540279456911474758),(575,1540279456911474710),(576,517964540790104090),(577,1540278906820018198),(583,6490985163970653630572395663581216),(595,1072111387911702669827462397966),(601,136903627759817),(603,136354006196424),(610,71946493676246669047557932604545187854),(616,63225609928730),(619,247616118703174372530829410332),(623,6774919088359350094986369808326673),(624,12987052816778052313120),(625,1441187618644819997),(626,57491443542417847953778846112267059206),(627,12322888959833724805134),(629,463919145969901590),(631,34155733468823776454246414),(633,3948067152569081397327),(634,96768433111086),(635,12987052816778924843040),(637,69521130482871455388450832),(638,13651671604913836523570),(641,194620672491619),(643,227),(655,1121523315976626377),(657,1612345298024603689),(658,7600761199081552543776),(660,9150666037726714495008),(663,1228827),(664,8855220860884947009568),(670,50032141484061),(671,13208413748962376736809),(675,13282196222757367775272),(676,97311141593120),(679,58827899002906),(680,5313094674530464817184),(685,106394622747093496196890656),(686,9150666051479267508390),(696,500915750973232424705161973518060919259202),(697,1639371844329504812),(700,96768768704678),(701,477875080744865093389864058894),(702,131957301805228),(704,436897547668365329),(705,9150666037728257966112),(707,2398346971950981840922),(708,544988887064903712),(709,1639371844329496620),(711,106114617548942),(712,94015962144794),(713,35737886261277),(714,896338109278166472930401714218),(716,292766964819165209),(722,96217804750987),(723,118761685942470),(724,1360145914559586331),(728,100952906644960378473758734),(733,101167352111273),(737,30790016876566),(738,64685206127272410331078795),(740,9150666051479267893455),(743,12987016787981637378080),(744,15200626076826045120544),(745,1116992767508480032),(748,517973337956999210),(756,1558298803491651613),(758,13355924648408021327919),(760,864741161536413760),(761,303),(762,16712081601),(764,13893034119),(765,8486204898674880069660),(766,517972786523054127),(770,59485062437019639940397353020015870024),(772,14351864145614343323654),(773,8486466158039661658246),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,3449143),(779,277330306866150144393750085666),(780,34759864332729215900639257),(781,3547451),(784,3350797),(785,3350799),(787,3186967),(788,247607957162471252242194317318),(789,1035933472109625382),(791,12618090910408166268998),(792,3186971),(793,3514653),(795,14794739135668052885538),(797,3187043),(798,3187015),(799,11745312907),(802,3350823),(803,14564319433),(810,118209782169742),(816,3547447),(817,614054529363309102598229131288),(819,3350841),(820,11142189231282564972561),(828,80273610948675),(830,12886081569),(831,932341339932147846),(833,3547457),(834,1044962122311065646),(835,2028471242300489109506482273075206),(837,104579684274942151886290970),(838,14942313105852063088706),(839,80273610948709),(840,15052993570294320398402),(841,1035908187906162790),(842,247614002861602096447494873094),(843,123314123386405015691821122),(846,75264635318065312367788238),(847,3481935),(848,3514703),(853,3383639),(854,106114617548957),(855,101716571005070),(856,1020135437826175646525613670425),(857,3514711),(864,3514715),(866,12953518237),(867,1080944184179867760),(873,1116972981198831736),(874,1121528813870096557),(876,14429839495),(878,1117024663345430617),(883,3416427),(892,80273610948714),(897,7600923328665922953231),(899,11142342363015744405542),(910,299615645461932311582196629529),(911,3449191),(912,1630427866859126826),(913,5030631862445306370962464950312992),(921,9150670554527931367533),(924,12618036865563303231567),(941,80273610948632),(964,13651626560120932646962),(975,126451555524704),(977,819735405792378934),(979,864771402066083904),(980,1121528812863414441),(982,927821796849270862),(983,9187527987483609186358),(986,80273610948698),(1004,103371053648268698405306390),(1006,131955220938833),(1009,1121523865061171369),(1012,8486150848334338334799),(1013,13892763793),(1015,8523364136590689583238),(1019,864744460742484032),(1045,55314075418129009113047068),(1049,846820507706404471017958989846),(1061,24832032869),(1067,3506368),(1104,1639370194860736556),(1105,1080969473349263407),(1107,131955757547609),(1111,1396217599444803639),(1113,1117019159009239136),(1114,136354877718617),(1118,136903359135890),(1119,13577312604388730871887),(1121,9150449852303505703046),(1127,12766074746088867758106),(1128,3481959),(1131,109412029908202684592807978),(1132,16644751449),(1133,14429593735),(1137,106115221545105),(1142,648571678695759951),(1143,16643727447),(1144,12618009843414642122777),(1145,1080949679992873053),(1147,1080969474155085885),(1148,103371644007116257754800150),(1150,113811266068646),(1151,118207634554904),(1152,1360145914559586318),(1153,1020099166546597742856454406176),(1154,11437526296992653131814),(1156,13892968595),(1157,8855365002463449587776),(1160,1044962122311065775),(1162,13892968602),(1164,6715272446999947296814),(1165,3514721),(1166,29319845722916825407553568),(1167,508942496047685664),(1168,13651626560119993008178),(1169,508960090113040416),(1170,34156102444244244965359645),(1173,8855473096552094556231),(1174,80273610948704),(1175,1080943082922844193),(1176,1040449725382910154),(1180,69823804979453883109982342),(1184,8486326528305781686406),(1185,2089335797133173826439968242941962),(1186,3449175),(1187,8486326530506415587462),(1188,819708464468779062),(1190,3547439),(1191,118761685434515),(1193,106115489980589),(1194,12953444525),(1197,1117010367546597430),(1199,1116998272918749241),(1200,13892821131),(1203,14315123807345938333762),(1206,864771402401169472),(1209,113811198787734),(1211,13651113095329869389879),(1214,1396163716931960851),(1222,13208413754460270542886),(1223,833264898989719648),(1224,58278478815287),(1226,13872496542762679066649),(1227,1080899647985541163),(1230,132505715417264),(1231,1116992769656299574),(1232,11745312913),(1233,136351858475181),(1235,3449203),(1237,113812742463626),(1240,7084382987553988771984),(1243,126456119541907),(1244,74961887183172657987985472),(1247,544971292731113504),(1250,3416435),(1251,1360145914492403726),(1252,66526896463929),(1254,96218408665226),(1255,3481963),(1257,136343804387383),(1260,8486466158037849686150),(1262,9150449851748246241302),(1264,13208332681418425950255),(1265,13892763783),(1269,1666395090623021111),(1270,1396179110161997862),(1279,1121528813870399654),(1280,1035941725963935914),(1283,12953296953),(1287,3579078226248617820189),(1288,12987016787981636993041),(1289,1080943079768596527),(1291,995410430440046736),(1292,12322906976431257542670),(1293,8486470663288824971407),(1294,8486470663288824971398),(1295,96718234826095207838384153),(1296,886401642377635721902182555727),(1298,118211594215559),(1300,927847086824210493),(1301,113254932537387),(1306,1040432681274703918),(1307,105557411618859),(1309,864757655418904640),(1310,1035933475129811008),(1313,136903694032953),(1314,9187577558973267247304),(1315,136352395329693),(1316,136903694753961),(1320,12953493680),(1321,8855486620552029077654),(1326,10470146186),(1337,1035927977571672118),(1338,75264524642109967430238414),(1342,132502963167313),(1343,7626978365443625745080110658355225),(1344,1040449725517127830),(1347,932345737978658880),(1350,1085494518957400233),(1351,13577348635934797389872),(1354,122105197422654854925770786),(1356,12953452701),(1359,106394327428013047157358624),(1363,132504104698001),(1364,1396207701423751223),(1365,114363102478471),(1368,8486475169637500305608),(1371,8486331036855090659496),(1373,1116979029653635192),(1374,289712427268365160154757873716),(1375,13208413754460270772294),(1376,8486466157489234174016),(1377,7932780074412939157537),(1379,1121523315976364201),(1381,1040455772629491847),(1382,1121530463808970968),(1384,113256879095883),(1386,106114683740217),(1387,69823399137573463825432678),(1388,100949475365906288218857546),(1389,1040450275608510671),(1392,1228939),(1393,100953275899619970961244239),(1396,16617114724944771795730637837180223498),(1397,120956816359563),(1400,32040297801453765893636102),(1402,596758433233301074223644999712),(1404,113809789468807),(1405,132502896590993),(1406,96768634265739),(1407,126450683027543),(1412,8523413693231168676015),(1413,8486322025257252274310),(1415,69521167655619618109808774),(1416,616566985941785177053134708909),(1417,827042477460455760500823244872),(1418,12618009843415447429145),(1419,199017712181283),(1420,1666466560019808338),(1421,100059182391339),(1424,1121528813870317752),(1426,12282085511),(1428,8486326528305781686415),(1431,1261591),(1432,221207),(1435,118207567044691),(1440,1085463728604979342),(1441,1044962122311000233),(1443,1504253408134668358),(1444,8296332496021207130562548075782162),(1449,1666456664415027250),(1452,114363102445743),(1453,222108463186019),(1455,103371643597287042329468950),(1456,118207567044679),(1457,1630361895557636173),(1458,297137347494716231541116469282),(1459,127008761258150),(1462,101167351947411),(1463,14564376781),(1472,100616455241874),(1473,15503646855),(1474,1121523315238314134),(1475,136905572950073),(1476,4464621008333423632416),(1481,136904768413877),(1484,911193692718559914615343013959),(1485,544757697290793402271590924428),(1486,13892796561),(1488,136902151151773),(1490,117659959222411),(1493,1044962122311327951),(1497,1121528264047395029),(1498,10537320595),(1499,14429692051),(1504,123616834470152191827386402),(1513,13208332681419566997542),(1516,1630361895557480459),(1517,114363102445713),(1518,1396179110161997846),(1519,14564352146),(1520,8523373161384344993938),(1522,963883576465236046),(1523,105560230600737),(1524,130873009199294453656182826),(1525,968389931650171026),(1528,788223402808057895),(1530,96218408771726),(1531,1040432681274458250),(1534,1040432681274695830),(1535,927808048926826553),(1538,1035927976296177703),(1539,5387070839943407607833),(1543,11208343687),(1549,10537255051),(1554,118209782194321),(1555,12987016787981905813536),(1557,136902151102633),(1562,864790096045736000),(1567,12416573609),(1568,1117025214175502509),(1571,1116978476005138460),(1572,136345952141401),(1573,1558298803491717149),(1574,100952906816085069752877070),(1575,100949106403997718168084494),(1576,968374534997622918),(1578,968374534997680271),(1584,9187577558973266985127),(1585,117112015798416),(1586,53330676416541),(1587,30225580708309479234822183),(1588,1080977166776877137),(1590,1121526065158389941),(1592,13651108582384393183287),(1594,1630362445917470767),(1595,1121523315976298665),(1599,436884901674221593),(1600,118761685573767),(1601,5387070839945555353633),(1602,851277098341736614),(1608,14362165337),(1610,106115221545133),(1611,96768768655499),(1612,101167352152230),(1615,1121502422503882858),(1616,1121514518809747640),(1617,127557711626329),(1619,8855364996965891448886),(1623,13208386729564038815782),(1631,8486331036855224877224),(1636,136349911556124),(1637,12282208403),(1643,11745337483),(1647,1121530463808970936),(1649,132505044328583),(1654,1121523862846480534),(1659,100615649910926),(1663,13355924648408021327914),(1667,124806650757288),(1668,74962256293718160435437736),(1671,1121502422705234089),(1674,8855473083357954695207),(1675,103367622207080622914215958),(1676,594245071879327059109264850984),(1677,544988887132012576),(1680,1040449723772100783),(1684,98967590600810),(1685,14942272563556993163270),(1686,927840490828922958),(1687,75264524642109965081100456),(1689,544988887400448032),(1696,98967590600800),(1698,11437499296285676986415),(1699,85771571437601),(1700,106115489980561),(1701,828762948562706598),(1702,106115489964177),(1705,132506721984685),(1711,411078048925814595148352666896638757109794),(1713,136903694753973),(1715,8523413693231168536719),(1716,10537279627),(1717,132504104140906),(1718,127008760971369),(1719,106110926061674),(1721,1121528812863496361),(1722,1396207703235690551),(1723,136347495292971),(1726,8597218666330316988586),(1728,112443752355270242096021554),(1729,10884029392041627942946),(1730,11142315362309238030383),(1731,131948911910955),(1735,13892706350),(1736,1085481321462112361),(1739,1080969471202172961),(1740,98967590600794),(1744,1117005963795832910),(1745,503637843795665278203456558679590902759458),(1750,12953428113),(1753,136902151053457),(1755,927827291655487521),(1756,1080949679992872993),(1763,1040450275608486038),(1770,1035937327380496551),(1773,12282110087),(1774,14429905038),(1776,9150512881256066572303),(1780,11142090152090762821673),(1783,1121528813870317781),(1784,1121528813870252205),(1788,411078048925822023393198867443441444667426),(1791,15827824379233628250182),(1792,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46e18581170a9d 0x9f44f68ad50751 0xdc43781190016 0x2ec3fd83330c2a) (w 0x46454c878c8233 0xd0c61f818a8233 0x2c4417b421594a2 0x29441a08d411aa6)) (q (w 0x46461f81190176 0x7e00f8343003e 0x1d40468ad10b61 0x20dc43780d70d42) (w 0x18546ba8bf48233 0x9ae05d87fb0666 0x9ac438809f0231 0x464438426b803e))) (q (q (w 0x52c1358915003e 0x94c085401f84d6 0xb1c64a8343067e 0x127c3b1401f803e) (w 0x2b6c0198dc68233 0x27aa129c1470067 0x9ae0d383490696 0x2a0d3c1a70b65)) (q (w 0x46423e426b84d6 0x2faa08cc333128a 0x19e4180ca25006a 0x41409381251702) (w 0x4140a4826b0fe6 0x462189c26b0fe6 0x208c08cc349068a 0x69a189c8270626)))) (q (q (q (w 0x9cc00583490696 0x2ec2c9880a834f 0xb04163826b0fe6 0x4644118105034e) (w 0x202c189878502b6 0x209c13587f30176 0x9e42da8b868233 0x11c20d3c3f905e6)) (q (w 0x35a43d3426b947a 0x2af2189cccb1bb6 0xc7e08c84cd0996 0x7fc120823d08b1) (w 0x8e41468612847b 0x7ec179813904da 0x4640b082cf18fe 0x5760ae83e88647))) (q (q (w 0xbac1c084cf18d1 0xc7433d848e864b 0xcf620583f68677 0x9b43094345864e) (w 0x1f2443f811903f6 0x21c41938d970eea 0x632193c30f061a 0x1f020c6c28d052e)) (q (w 0x5b60b3816d17a6 0x88a146caff109d 0xa5e2078223893e 0x13a406d838d012d) (w 0x46457443478232 0x207447b81388693 0xd3e10d89468697 0xd4649588f10ee9))))) (q (q (q (q (w 0x16021aac5f31201 0xd663ba8871114e 0xda1adc5011125 0x36e4126436991c6) (w 0xb3c0ae436d91e6 0x21c445381dc82bb 0x54443188530872 0x7763cb87750ea2)) (q (w 0x2a0449c842f16a5 0x2edc1b6887086df 0x34544f682b9021a 0x1dd4004803706de) (w 0x198418e86c904fa 0x201419a89c50062 0x45c2c88b0a821b 0x4344b9809f05e2))) (q (q (w 0x3a086c009100a 0xbb406a8751058e 0x242401b89b71502 0x1dd408680bb103a) (w 0x774005400f8016 0x3e5da800f0fd6 0x84c01b823711f9 0x2e743a8892f02ba)) (q (w 0x1dd416782b7031e 0xee431d8068821b 0x8ec449860d0c52 0x6640cb8191044a) (w 0xad415b827518ce 0x201443f87c917ba 0x4640188661129a 0x52c01b8075140e)))) (q (q (q (w 0x20745ce87511212 0x19ec0188661021a 0x3ec4028863063a 0x1a600780e70196) (w 0x57643888a706d9 0x242403a857b006d 0x1a43cb811d14ba 0x21fc006810d103a)) (q (w 0xc7433d80cb01ce 0x3ec40280310cc2 0x3e08c8863001e 0x1bd420882030ae5) (w 0x361c346812108de 0x10c41af83491126 0x229c58a88f10222 0x1dd443f87c910e2))) (q (q (w 0x1acc18e86c91082 0x214c19c89cf01ae 0x2dc4d080370232 0x2edc4318125001e) (w 0x1a41ac875080d3 0x1a60078841176e 0x1a60348ccb1009 0x5741b68b371895)) (q (w 0x2de3cb886310e2 0x32e43888a70649 0x35c36486c1016d 0x36e406580fd063a) (w 0x3c034879710e2 0x1a608c860e801f 0x15c205bc1190c21 0x46426b40cb8232)))))) (q (q (q (q (q (w 0x44608c834c821b 0x259a0aec1190d19 0x46434841dd8232 0x9d608c86088477) (w 0x250a15ac1191691 0x46402042ed8232 0xbc608c8d2a8083 0x1312145c1190515)) (q (w 0x46417243258232 0xd2608c869685cb 0x4c2053c119014d 0x4640fd41318232) (w 0xd3608c857a83f7 0x36a021c1190085 0x2ec18940db8232 0xc4e05d88c28233))) (q (q (w 0xca042c00d0109 0x9fc09e435997c2 0xdb65b083f086bf 0x37e06f8b611319) (w 0x19a21b7c9cd006d 0x2046574375847e 0xad45a383488103 0x1b8a1bcc0f308f2)) (q (w 0x71c2b6854702ba 0x6221bfc2bd0506 0xedc5ec4107820e 0xc0c02283048313) (w 0x23444d3802e860b 0xccc17e8501061e 0x224c4df83ad0672 0x1dc21c3c7c910fe)))) (q (q (q (w 0x4a1d0c74d02be 0x9d430640c98192 0xede607867e874f 0x186c5ee832b0605) (w 0x9f419980310c2a 0xf5613e88048777 0x173c148839516c9 0x19ec36483370426)) (q (w 0x7b60f68bfc872b 0x101c1f783c30745 0x111a1e1c0d70d42 0x80c1ca426984d2) (w 0x28d2141c2bd0506 0x8aa1f1c237152a 0x2a9c2be43e98f5e 0x5142fb83e100e6))) (q (q (w 0x268c15182a515d6 0x1c43628321148e 0x1ce00580718176 0x13440fb81e5074d) (w 0x23408b8037083a 0x3a40e0814d0292 0x2f744f680e701da 0xcb421086610b72)) (q (w 0x1e3c3cd82d70062 0x1cc6a38c470ef6 0x2ec05581550016 0xb5c0d8800a80e7) (w 0x4c56189e2828b 0x70608f800a8027 0x1fac0a580e7022e 0x258400942a3811e))))) (q (q (q (q (w 0x2ac1518d47176e 0x502009c15f0176 0x52c19083410152 0x1be2054cbb71742) (w 0x352413e8037027a 0x2a408b83210016 0x2ec0558bb71ad2 0xaa20a0c07311b6)) (q (w 0x1cc6d9806f1b5a 0x5040aa80131b6e 0x53460d8ac28027 0x154190808480df) (w 0x3265d0802b0192 0x4c6a3806f176e 0x4dc6a3401380e6 0x2edc064807080e7))) (q (q (w 0x4c03980e100de 0x2edc0ea40138016 0x1341ef808480df 0x1b140a4814b027e) (w 0xac0c340718642 0x1bc5db8127125a 0x1c600980710026 0x4c02b81a50015)) (q (w 0x1d240c1803b04b2 0x4c3b5878d02a2 0xd044c7833e80e7 0x13c46d80731b5a) (w 0x20c0a680e70296 0x1c43c681510e92 0x42a039c0130ed6 0xea064c26504be)))) (q (q (q (w 0x13c03980c9015a 0x1d2446d80830296 0x1dac038878d02a2 0x81c437403b8026) (w 0x53404680370016 0x1d2402b803b027e 0x2ac038878d02a2 0x4e009876b0176)) (q (w 0x124a01dc35510dd 0x53202bc49117be 0xaaa015c1030056 0x1c6119823503a2) (w 0x1bc039c013021d 0x30c5db8c828107 0x20c039802b0026 0x4c33e80731ad2))) (q (q (w 0xae57d80368027 0x6c2039c00f0d8d 0xda041c41d0656 0x97401b40918122) (w 0x32619187b4815b 0x1e8c05481450da5 0x39c46d8bb7184a 0x1e8a054cd6911fe)) (q (w 0x236c5db8c250382 0x2a408b8d6901ce 0x104410080648153 0x2dc0f283b50096) (w 0x7ec07680e90c42 0xd3407080d70786 0x1e8c051812b0026 0x35a40b2868f184a))))))) (q (q (q (q (q (q (w 0x1ed401b88db176e 0x45c03a808d0f5a 0x2a40a4814d0fd6 0x12e46d8bb71ad2) (w 0x23fc0cc82cf0b85 0xdc0a6869301ce 0x1e8c33f808f1272 0x23fa032c8db02ea)) (q (w 0x1a3c0a680e70192 0x1be2051cbb702ca 0x2a6349844503ce 0x1eb405480750145) (w 0x28c3d640a9976e 0x1e8c02580c300ca 0x236c6b48bb7184a 0x1ed41d986f88147))) (q (q (w 0x6d41ae83f3176e 0x28c03a80d70d42 0x5d43d180370152 0x12c06180650f5a) (w 0x309446d8bb71ad2 0x19845f882b680cb 0xc41678c7f01ce 0x19404680e1029a)) (q (w 0x1e8c0b8804b0186 0x236c5db806f1ad2 0xdb4491404b984a 0x4c409880d1216) (w 0x2a032c0d70d42 0x200c078886104f2 0x324407c8be70176 0xe8c037c7730026)))) (q (q (q (w 0x1082051c861099e 0xb5c054c38114fa 0x2ec401806f1ade 0x224c12d88930ee6) (w 0xc846a4874f0836 0xbac1c084cf0f2a 0x34a205bc86100de 0xc846b18d0f12a6)) (q (w 0x20fc20680a30f2a 0x12b46b58893112e 0x30e05b84950ee6 0x320405a87e30371) (w 0x358c12740b58176 0xcc04f80b50466 0x324425688970186 0x2d63b980b7092a))) (q (q (w 0xcc25885070565 0x68205bc0b50176 0x2c25989ed058e 0x200c44581990bea) (w 0x2d401b80310cc2 0x35ba05bc0bb016e 0xd745ed874f0836 0xe04359840511e2)) (q (w 0x1dcc401806f01ae 0x324405d88510b8e 0x17d444940b7816e 0x20fc0378c911246) (w 0x2bf43a740c3816e 0x33c09380848193 0x103c23680c8810b 0x60404287950146))))) (q (q (q (q (w 0x224a042c0b7107e 0xbac61384951ae6 0xc74364883f00de 0x1b143ca40c9816e) (w 0x327c69480c9099e 0x35ba042c861010a 0x2e843ca84cf184e 0x218418e86c90b8e)) (q (w 0x33e03780b7107e 0x1d3c13080231a99 0x101420788931a52 0x133c0518c270192) (w 0x20fc430831d0d92 0x8e067806f016e 0x103c2c0810306d9 0x2edc3a786f900f2))) (q (q (w 0x21401187950096 0x30c06b86a1019e 0xdc3b980b7107e 0x1e545238023816a) (w 0xe5c0d8831e810b 0x454126899504ce 0xc7431686c90e36 0xb5c037887b10c2)) (q (w 0x225c25680bb1006 0x21414487730046 0x9ec2c0883e810b 0x5243a781270df2) (w 0x3c44288bb70096 0x200c3ca808501ce 0x8c44b84ad0176 0x133c17540858ee6)))) (q (q (q (w 0x225c256806f10c2 0x8e3b980850046 0x6600c801b071d 0x116022804708e1) (w 0xf8a023c1c31bd1 0xd5c400408582ba 0x37e2051c7f50ff2 0xc3c19b40b5861e)) (q (w 0x1aac20286b0816f 0x102c17940c385b2 0x6fc31e80da8193 0xe04359862f0716) (w 0x20ca067c0d705d6 0xca407240e184f2 0x341c1588d6681cb 0x3b618582ba81d3))) (q (q (w 0x23b2078c0bf1a11 0x248c446410b86ae 0xf5427e4115907a 0xe0209bc335138a) (w 0x14e411d413f882e 0x10f421983af056a 0x2d7c56c840d0a42 0x1a840b683650e72)) (q (w 0xccc38f80d70d66 0x1c45fe41418a02 0x225c20684f280e3 0x2114433889b1122) (w 0x309c27b8844828b 0x4d66c1813482a3 0x5561148997044d 0x1c20afc3cf110d)))))) (q (q (q (q (q (w 0x271a038c1af03da 0x14cc200818f00ea 0x2164624892282cb 0x240a0b8c83510c6) (w 0xe20c0c24b0836 0x61e24a849d0066 0x68620683950579 0x6960bc84cb02b9)) (q (w 0x6c62878511050d 0x6d63fd895b0225 0x44a0d0c6fb0341 0x21144208da117fe) (w 0x3c607880368227 0xc3c18682490269 0x19ec05b81a08373 0x6fe51d8922816f))) (q (q (w 0x54444d41c19042 0x1224162415189ee 0xf345cc8b468387 0x143c28888be83a3) (w 0x6e60dc822e83ab 0x1082100c1e30605 0x1c1c3e442278c2e 0xba401b422982ce)) (q (w 0xdf42c480388467 0xef41ff8403080a 0x93e0038377053a 0x3540c782c701bd) (w 0x98c50e845f058a 0x138425280ca81bf 0x7542068923184e 0x97e14082348197)))) (q (q (q (w 0xda130c27f05d9 0x2e240dc425f84be 0x200413e89bf05a2 0x19ec44688770f82) (w 0x6e61998615063a 0x113c2548b630d29 0xabc1c085891a66 0x11c2132c3e5080a)) (q (w 0x360417d85650b16 0xc3c30986f70e2e 0x9ee19989a7061a 0x7fe0f181ff0ac9) (w 0x9ec0e281bd0101 0x206280813905fa 0x2a3c15e820300f5 0x14dc16d82df0652))) (q (q (w 0x7161c6823a80f7 0xfda11ac235006d 0x3ba13fc91f00f6 0x27401b424f849e) (w 0x2c8401489b0813b 0xe640db8a75073e 0x2e4c69740298a96 0xe7c13482e704ba)) (q (w 0x37ba0dbc54b1be2 0x6dc15083990962 0x25c69641b78a96 0x244212ecd291b32) (w 0x7840d242698a0e 0x84a0d2c587123a 0x1682109c2cd0492 0x6dc014424983de))))) (q (q (q (q (w 0x70c29942818a0e 0xa8617785ba8387 0x8aa0dbc507036d 0xa8e2a5822b80ce) (w 0x140404081ff005d 0x1bec14183ac854b 0x10bc58c4283863a 0xe1a154cab1148a)) (q (w 0x7c01b42a5854a 0xcc2588ad68557 0x12dc54042af8a3a 0x21ba159c033133a) (w 0x8c437406f80de 0x4fe254813e8047 0xad607a8af118e1 0x2fd20f2c1e509a1))) (q (q (w 0x245404f8909076e 0x524457833e856f 0x81c1ee81170616 0x186c33082bb84fa) (w 0xba601182d98062 0xc62021c04313c1 0x12f41fc85670b6a 0xcd437384c90976)) (q (w 0x534073811e85df 0x245404f8319822e 0xcfc0768148813f 0x27b415c82c701ce) (w 0xbc45ad40ed84fa 0xaec011431f98e2 0x186c330809f006e 0xada04fc00b0062)))) (q (q (q (w 0x16e48a8a0100b6 0x8dc0a5811b0681 0x25344e383c100ea 0xc2208dc1e70062) (w 0x186c13b85fd097e 0xbc41af43098062 0xc24176c17905da 0x17642b4856f0772)) (q (w 0x1b9c3d087fd14e6 0x20040cd8193066a 0xe44a480ce8647 0x1ff41f280670066) (w 0xcb628e80bb0ff6 0xbb40ff85a9060d 0x186c37383b90612 0x11c40c9819b129a))) (q (q (w 0x176408d8031066a 0x20043d087fd14e6 0xdc58d800b0176 0x2ec3fc802300b6) (w 0xcb43fc411b813e 0x2c04f80bb0236 0x46e5878148813f 0x18120c9c08d0795)) (q (w 0x14dc26684cb027e 0x20d442088450a02 0xccc38f883d1072 0x1b4c38e88fe827f) (w 0x253a0cdc45f0d26 0x248c24a819b01fa 0x1ce36c80730db2 0x18fc0738117023d)))))))) (q (q (q (q (q (q (q (w 0x4fc039819b95c2 0x11cc15d80370a52 0x8c018861b0cc2 0x1e240a0811480e7) (w 0x212c0a2827d093a 0x2ec0398039026e 0x27c19989a70046 0x105c022868680e7)) (q (w 0xe0417583bf023e 0x287424a814701ce 0x1b642da842f0d3a 0xdc0ce85af0b66) (w 0x9f415d80ed0a02 0x20f441c87ab1082 0x269c018861b0cc2 0xd7412e41418666))) (q (q (w 0x2ecc6b189550b4e 0x248c20684951492 0x3c0cd86c684bb 0xaec01b86d904ba) (w 0xc430d86610282 0x50604f802300e6 0xccc4d3827d0f11 0x1d4273837e8337)) (q (w 0x45c1a1814b046e 0xde45ee811f058e 0x75461384570936 0x246c3508923081a) (w 0x1bec018866101ae 0x66c0b68351063a 0x1cc2e381410072 0x1c7c06b86b30046)))) (q (q (q (w 0x31d2039c09f0666 0x30140f380438086 0x7c436879f006e 0x8c05d88690f6e) (w 0xcd437383330e3e 0xc2ae401f80e6 0x3b401b818f0a5a 0x186c33085070576)) (q (w 0x8dc01240038062 0x52a012c841057a 0x941f8807517ea 0x64c29a835d0fba) (w 0xdc0c7852d0a66 0x141c01182bb01da 0x186c33080d70d42 0x27c18e86fb0062))) (q (q (w 0x96c10a401f803e 0xd02039c037004b 0x63c12d8025190a 0x186c15d80ed006e) (w 0x7c01180310cc2 0x267c06c401f8016 0x38040818038804b 0x52c0a681170266)) (q (w 0xecc626878100ea 0x1a8436087f9124a 0x201401187f501ae 0x3b605d87fb194e) (w 0x1d7c39f84ad0b01 0x17a43c08321154e 0x35c36087f90766 0x1fec07685f51012))))) (q (q (q (q (w 0x27c00f80230fea 0x68a00fc00b0176 0x27e433876905ae 0x3b624a80331169) (w 0x2362081c42f0d39 0x96401b40ed81da 0x5060d68036823f 0xda050c21b0141)) (q (w 0x6bc01b41a384ae 0x2360468036835b 0x25020d7c5c5006d 0x26ac01b41d58436) (w 0x95e10d8b28842b 0xda12ccc41006d 0x8b401b425b8d5e 0x62e0c58036845b))) (q (q (w 0xda12ecc97006d 0x94401b42bb92e6 0xaf65ac803684a3 0xda16bc9d9006d) (w 0x352c01b42ed9a42 0xc8610d8ab6860f 0x32fa196c21b1a5d 0x1ab401b43378436)) (q (w 0xd0610d89b6867f 0x1fba1a1c63f006d 0x352401b434d8436 0xd5663b803686a3) (w 0xda044c089006d 0x268401b435f9afa 0xdde10d8dd486db 0xda07fc21b01fd)))) (q (q (q (w 0x245401b42a7854e 0xdfe5a1803686fb 0x6ca1c5c58f006d 0x86c29841b38436) (w 0x72610d81c8872b 0xda1cbcb09006d 0x335c01b43999682 0x86e10d82fe875f)) (q (w 0xda121c243006d 0x24c01b42ff9596 0x1ae03580368127 0xda008c011006d) (w 0x2fd401b43b58b4a 0xee62bc8036876f 0xda0f6c1ed006d 0x1b6401b4285850a))) (q (q (w 0x9a61348036877f 0xda150c2a1006d 0x64c01b40df81be 0x1c603880368327) (w 0xda15bc2b7006d 0x98c01b405b80b6 0xde615803684c7 0x34b207cc01301f1)) (q (w 0x69a0f5c03703d6 0x8b417b41a78872 0xa4c05d808d06d2 0x2341b4831b04b6) (w 0x66a116c1d906a2 0x1c7c05d81371442 0x8b41d0800b0666 0x8c07c8013028a)))))) (q (q (q (q (q (w 0x1cc05d805b0556 0x52a0cdc01f03b2 0x103410c80750632 0x66c00581eb026e) (w 0xaac00981d900e6 0x7c02d80d70d42 0xb6400541378176 0xac209bc023026e)) (q (w 0x2340c98a510716 0xa035c06b023e 0x8c00581d900e6 0x2e940a64003826e) (w 0x4c05d8d8f056e 0xcfc07482a68047 0x8c6a380371742 0x4c155806b0006))) (q (q (w 0xea2001c137003e 0x792011c13d025a 0x3cc0a48069022e 0xba4001403781ce) (w 0xcc00240038016 0x7a034c495093e 0xe05d80030156 0x16ba00fc4f30ff1)) (q (w 0x368a035c5130a1a 0xc3c4f6830d0322 0x3346a287c104fa 0xae400b827480e7) (w 0x18340cc83eb12fa 0xc0c0b481e11b46 0xcac16682c9060a 0x1ac07c824100e6)))) (q (q (q (w 0x654309401784fa 0x16641b989ed061e 0xc7433d81fb059e 0x269c03580310cc2) (w 0x33a039c27d0666 0x20844098811093a 0x3365d283b48177 0x204c40e81bf1019)) (q (w 0x92c17e40e99042 0xbd43b0411f8e92 0x6f40b38134825b 0xbf44f6830f061a) (w 0x1ac01886610272 0x4d613e8333134e 0x2084096c27d0259 0xc9209bc0f90006))) (q (q (w 0xe94268832f0442 0x1ac0b38149022e 0x269c07380f313da 0xc419982f30cc2) (w 0xae20c9c27d01f2 0x89a07ac0f5032e 0x1f2436e8239061a 0xb441fb89bf0272)) (q (w 0x16241c98420832b 0xfdc0ca88710dba 0x65616882ad000a 0xa1a09dc13b10e9) (w 0x2cbc0d3419b8482 0x1a43b041bd822e 0x84c16481d6837f 0x20a0ebc3f7123e))))) (q (q (q (q (w 0xab402d41d9822e 0x20fc065888a83c3 0x1b244378893112e 0x2242065c31d0df6) (w 0x125408141b98372 0x24842e785b30b6a 0x20744068a3d0376 0xc74364881301d2)) (q (w 0xe9a081c333134e 0x67405e8245061a 0x2f7417e813902ce 0x1ac018866113da) (w 0x84c19989a704fa 0x25a0ddc31d0cf6 0xb3c43382e506c2 0x10340c481bb0b9a))) (q (q (w 0xc74364813f0b9e 0x16bc2d9845500d6 0x2d8c13e8333134e 0x6e428083350dce) (w 0x9540a2413f855a 0x7fc68c413f827e 0x210429f85b909c2 0x2d8c09f889b070e)) (q (w 0x1c7c18e86c90a52 0x16cc22a83350dce 0xab40dc85010b5e 0x4fe13e8333134e) (w 0x21c441b81890375 0x14042d9813f12be 0x269c15680cb0372 0x9f419a86e70666)))) (q (q (q (w 0x218403987728197 0x21bc3e2883f1116 0xe0402587dc80e7 0x1a7414584950f0e) (w 0x1ac3c487ab106a 0x1c5209fc333134e 0x146c0849b02ba 0x2d8c0dd869d0592)) (q (w 0x173c6138189092a 0x10bc22a85b5027e 0xab428085b30b5e 0xcd4373831d0d92) (w 0xccc4d3827d00d6 0x132c0e2413f8b8e 0x309c5e0846b012e 0x2dc42f82c9081a))) (q (q (w 0x1f0409a8115107a 0x1ac18e86c9027e 0x171c19989a704fa 0xa94446413f80e6) (w 0xcd4373871f0f92 0xccc4d3827d00d6 0x62405281ba828b 0x21b441b879f0b66)) (q (w 0x171c0398145027e 0xc0f081030196 0x1b9c19989a7055a 0x762039c27d066a) (w 0x32e0a6814b01ce 0x1d404687dd0431 0x1a8449087890196 0x4c19989a701ae))))))) (q (q (q (q (q (q (w 0xc039805b04fa 0xd6c4464073855a 0x8bc016841c8207 0xc430d831d0cf6) (w 0x161463a402d84fa 0x206c51e81e91b0a 0x4fe1568819103a 0x19ec4498a1f0ee5)) (q (w 0x1b9c039813f063a 0x2534199871f066a 0x27b20a2c0030062 0xea40cc8d850652) (w 0xbc400041b984fa 0x84c3838179032e 0xc3c0dc888d0377 0x81c1d48229061a))) (q (q (w 0x1ac09f814503ce 0xc7433d800304fa 0x1c7c0188661129a 0xcd43738333134e) (w 0xc09f414580e6 0xccc38f8031129a 0x4fe03983350dce 0x222c00b82d11a89)) (q (w 0x198418e867b1126 0xccc4d380310c36 0x5e0a2813f00e6 0x7161038b310775) (w 0x1cc0a2801703ce 0x2ec0024017827e 0x205428e83e50b92 0x5c28382ad01d2)))) (q (q (q (w 0x24454f40738006 0x2ee01982af092a 0x3a640883ed034d 0xab402980bb000a) (w 0x14e18e86c904fa 0x2ee1c680970001 0x147458983b30001 0xde40d38000827f)) (q (w 0x2ec0ee863d027e 0x173c613845703a2 0x204c029880d1216 0x1b2413e88150f4a) (w 0x35c350831d0df6 0xd7404b4053903a 0x141c0298072827f 0x14e001881b002e))) (q (q (w 0x14c07c80e9026d 0x14e156800304fa 0x1ce28e89d30269 0x1dd40488a110e6d) (w 0xcc1578495014a 0x158443740918a3e 0x45c06784d11c02 0x39c2f282bb092a)) (q (w 0x31c44bb81a70b6a 0xab41f28091000a 0x1b0418e86c90a0e 0x269c13e806b01ae) (w 0x4d416782c70666 0x4fc24840918a3a 0x173c05b849501ca 0x1dac16886c9081a))))) (q (q (q (q (w 0x186c18e8765162e 0x1ac19a86e70062 0xb3c19989a704fa 0x141c0498775026a) (w 0x24428e8135059e 0x29606788368127 0x2943ba85cf0ed5 0x25dc2da85e5092a)) (q (w 0x40488093000a 0x1ac18e86c9055a 0xb1c19989a704fa 0x1cc28e8135059e) (w 0x19f2048c01700a6 0x27c07c4093811a 0x3cc2b082b4813f 0x13440418e010092))) (q (q (w 0x5ac63880d70d82 0xccc4d380f90872 0x45c59780c88093 0x1984156809f0092) (w 0x122041c27d0062 0x9f40418001037a 0x14c00b851d0006 0x8a2029c09101f2)) (q (w 0x6fc175408382d2 0x206c156881105de 0x4342b681da8123 0x2ec22b82ef025e) (w 0x203448585cf184e 0x1b2400b88130122 0x1ac19a86e7063a 0x79c40e8333134e)))) (q (q (q (w 0x206c1d4830b040e 0x246029827d0006 0x284a04fc2ad0689 0x226c4df81950096) (w 0xcec188809f0f2e 0x224a04fc51d055a 0x1ac18e867b03ae 0x20c19989a704fa)) (q (w 0x6ea052c031129a 0x269c035831d0cf6 0xc44a680830666 0xc3c186820703ce) (w 0x1dd205bc27d0752 0x218c17782eb00d2 0xecc17782168177 0x1d44025800510c6))) (q (q (w 0x1e5c05d884106ea 0xc2c18880b710e2 0x2940f382070752 0x1474156809f0b8e) (w 0x35c3608031129a 0x5c001809104fa 0x5dc18b409180a6 0xbc40c686770dc6)) (q (w 0x3d409687a51022 0x9f410383a90046 0x1474001881d1036 0x198418e86fb002e) (w 0x24407c80530062 0x3cc0c883a68047 0xeec383830d061e 0xc7c024403f807e)))))) (q (q (q (q (q (w 0x3e419989a710c2 0xea401f89008093 0x90402481e7040e 0xccc4d3806b129a) (w 0xc4330827d01ea 0x361c0e2403f81f2 0x8c041803f1126 0xc44a680170a3a)) (q (w 0x5e005809100a6 0x8e1bd83d104a5 0x102c554403f9b1e 0x5c15680ad0772) (w 0xc5418140498006 0xedc15d405383c6 0x160440680919b1e 0x27b425680e7031e))) (q (q (w 0x1d04205876113ba 0xab401886610092 0x9f400b8821003a 0x2c00188130006) (w 0x10846b688188093 0x27b4256818f0332 0xab4283840b0ec2 0x12401886611042)) (q (w 0xc409800b0006 0x63c11b83b88093 0x29648289bf013f 0x2244280802f0101) (w 0xc3c05288970fa2 0x12400e857f005a 0x1b9c38f80310cc2 0xccc4d3806b066a)))) (q (q (q (w 0x32a052c01704fa 0x1cc05240b78126 0x2c0248003016e 0x87429784d080e7) (w 0xb445ee89ed01ce 0x1cc4df80310cc2 0x174a052c00b0092 0x2ee0258755047e)) (q (w 0xbf45ee80371529 0x1407a87d1110e 0x9f40188661055a 0xb418680bb13a6) (w 0x2940398049055a 0xb400540378016 0x29401b879b0622 0x64c005402d8092))) (q (q (w 0x1cc016804905a2 0x124001802d0276 0x72c0a38468805b 0xcb410d857502ae) (w 0xde2a5852d0392 0xed40028a1b06dd 0x63c07383ed0122 0xc15689ed17ba)) (q (w 0x11406081228093 0x78c13584d1097e 0x1c3c38986310c6e 0x12416582d31b02) (w 0x19842e3812b0ec2 0x206c3d2806b0062 0xc51e85b3085e 0xb419989a704fa))))) (q (q (q (q (w 0x9d43878d80808b 0x203461a81890512 0x2f41dc80910346 0x2f740c7819d01ce) (w 0x19842e3801d13da 0x1e9419a86e70062 0x9f42d980031036 0xb400b8333134e)) (q (w 0x1c4c02986368093 0x12414a85231b02 0x206451e80450f06 0xc3d2881b07a6) (w 0x1c7c018861b0b8e 0xccc4d3827d00d6 0x8040174045805a 0x27b404f82fc805f))) (q (q (w 0x5c0188661003a 0x140413d802e8093 0x1b9c38f80310c36 0x269c13e806b066a) (w 0x15fc3b882cd0666 0xb3c00b802d0b8e 0xb3c4c887590092 0xbe00580450092)) (q (w 0x17044f682c719bd 0xd5429682e7031e 0x1162a5801d0a0e 0xc4330802f0016) (w 0x10a017c02d002e 0x206451e81e70332 0x1b9c38f87a51036 0x269c13e806b066a)))) (q (q (q (w 0xbc442f40438666 0xc3410e8a9509a2 0xbf40b38199032e 0xc433089ed0272) (w 0xccc4d3827d00d6 0x126001802f0086 0x19844a681b90ee5 0xb3c3b882cf0062)) (q (w 0xbc00180430092 0x141c01b40438016 0x5c156802f0086 0x37fc3b4402f805a) (w 0x1402286190cbe 0xafc6368575028e 0x337c24a839b058e 0xd7417385c1159a))) (q (q (w 0x141c01b852b06fe 0xb42a5801d055a 0x80c1814005802e 0x1c4c31b81e30bb2) (w 0x28f414a8d810a46 0x1e9440d83d31032 0x1ac38f80310c36 0xbca00bc333134e)) (q (w 0x9f41568003018a 0x2da00ec02f01f2 0x7400b832b0752 0xb42e3800304fa) (w 0x14005802f00de 0x5bc4ff40058016 0x99415e401782ea 0x148439f802106ba))))))))) (q (q (q (q (q (q (q (q (w 0x29cc0c083530a6e 0x1fec40488011006 0xc3f887fd100a 0xccc38f831d000a) (w 0x97a00ec3350dce 0xd4c290818f06ba 0x21d43cf886f1166 0x274059887110da)) (q (w 0xccc38f8d8f003a 0x7f40da401d8016 0x17243f888051012 0xc002850701e2) (w 0xedc1be401d803a 0x3772016c1ad0043 0x1741a1402f9b1e 0x17e401782d7006f))) (q (q (w 0x1d7a021c05b005f 0x14741f280cf00d2 0x143fd80010ffa 0x10c00e803f0072) (w 0x2c0218d8f005a 0x6b46c78020803b 0x4c01b82b6805b 0x24c0104037803a)) (q (w 0x740558037035a 0x3c200ec0050006 0x267c68d40218a0e 0xfe0338060806f) (w 0xd7407380c30905 0x4cc3af82150576 0x10e420f8781019a 0xe43fd895b0ff2)))) (q (q (q (w 0xbfc40480670066 0xf9400e87f1007e 0x141c02d80050006 0xbe017803f8016) (w 0x11612e859b035d 0x2d9c0228d8f06dd 0xfc016802e808b 0x141c0228684805b)) (q (w 0x4c00e8043035a 0x76002802d0156 0x19541a780d103a9 0xcf4402402d820a) (w 0xc00287f10156 0x101416e402f803a 0x14455f81e705aa 0x21b43cf886f0482))) (q (q (w 0xc409887110ea 0xfe00e83330e3e 0x21ec449827f1115 0x2534041831d0df6) (w 0x2cc01f40438062 0xc51b403f805e 0x1144808042808b 0x23c45182251aee)) (q (w 0x2534001803f00ea 0xba01fc01d0062 0x4f201fc03f0bf2 0x10e1a7811704e6) (w 0x53a024c1050caa 0xec42b340438086 0x128c40883630ada 0x1e9c3b0836b007a))))) (q (q (q (q (w 0x10c07380fb00da 0x20543d280490072 0x208440c881b103a 0x1b9c06b86b3008a) (w 0xbc00e8003066a 0x1d4047808a807b 0x144592803c80a3 0xc40d8031129a)) (q (w 0x2a01ec02f003a 0x35a43c6403f807e 0xc44029c67d125a 0x52c07d81170a9e) (w 0xf4059886f029a 0xbc01f8003003a 0x2534059886f00a2 0xc00e802f0062))) (q (q (w 0x159a017c02f0bf2 0xf655583ab0e66 0x47412381310499 0xc4463284e3099e) (w 0x19ec06b891b0c66 0x1ac43af403f863a 0x20244cf8d1b080a 0x1fc401787fb063a)) (q (w 0x204a02dc0050006 0x1a602d80031372 0x2aec035c03f0f35 0x18c44387d110ce) (w 0x8fc253406381de 0xeac16a800a80db 0x21b40f380490c16 0x1a4031806f90de)))) (q (q (q (w 0xea039c01d00b6 0x8fc112403b84de 0xea045cd770eaa 0x1cc047c075011e) (w 0x74034805b00c6 0x1624111877880d3 0x1ce06b891b080a 0x1a404d824f005d)) (q (w 0xf444b409180b6 0x338c03980911aee 0xbc04d81070072 0x7419a86e700d2) (w 0x9841e0403d80b6 0x4f403b82db061e 0xec2a883ad03ce 0x156c43788690e92))) (q (q (w 0x45c2028425043e 0x41c543810115f2 0x24003802f0136 0x16c06b891b00d2) (w 0x2aaa004c03d003a 0x2c14e8009077a 0x1a4003802f19c6 0x1e6a004c03d10ea)) (q (w 0x3bc0ad86d31996 0x3ec1ec402f9372 0x52a01ec5f9125a 0xf202dc09500ba) (w 0x2ac2fc805b005e 0x1400180090026 0x38c1e481f88013 0x140c2d785cb0336)))))) (q (q (q (q (q (w 0x184c17d86d70dee 0x1bec4a689a71abe 0xccc186830f05be 0x247c1fb831d0062) (w 0xc3405a40138482 0xc448f83f7129a 0xeac390402f8482 0x79c1bd893102ca)) (q (w 0xe406787f880b7 0x14741f280670066 0x202400481870ffa 0x143fd800b000a) (w 0xe440af80ce8067 0xc7401c894d0e36 0xf942e4855d0062 0xcc28380bf0a3a))) (q (q (w 0x16a02ec009030e 0xe44a686e7080a 0x33c01883350702 0xc40a881b1022) (w 0x61c28e801d07ca 0x166c1638af480b7 0xd64159859701aa 0xdec0828bab0926)) (q (w 0xe4067876880d3 0x14741f2806914fe 0x1a0c02d805d0a0e 0x57c1c084050062) (w 0x61c019831d0e36 0x195401c405b8012 0x3b404580cf00ea 0x1e6c4a68abb173a)))) (q (q (q (w 0x1f44433803f0062 0xc02d88871042 0x2e0c28e801d07ca 0x3642019c0330012) (w 0xbf42108749046e 0x3b43b582e10876 0x204c0f3802f10e2 0x21d443487b710de)) (q (w 0x7400280030066 0xba004c0090a3a 0x21bc409887103ce 0x1400188690f6e) (w 0x26004800a8067 0x16e0ac8119021d 0x43c66589610625 0xc00480ab0bf2))) (q (q (w 0xcc42fb4009800a 0xac42bb8df10daa 0xf0419187f880bb 0x201458d88030482) (w 0x7400280030fe2 0x1d8424f87d880d3 0x124021803901ce 0xc40d881300a2)) (q (w 0x253406b86b30bf2 0xe2021c01d0062 0xbec03a829b005a 0x318438381550b6a) (w 0x247c1638c99031e 0x1a408485f907ee 0x2400e8031129a 0x9ec11e8be8805b))))) (q (q (q (q (w 0x148c1e28309058e 0x40c2ec84710102 0x22344318d871126 0x10c041802d10fe) (w 0xcd44a6871f0dce 0x742e380310666 0xb6005800900d2 0xb1c03a8b6d19ed)) (q (w 0xba021c3f7094e 0x1e843fe88051636 0x147400280030fe2 0x33a024c01d005a) (w 0x25b401180390fee 0xf9400188151026 0xb4000800b0a3a 0x41454040698012))) (q (q (w 0x11c2af88a080e7 0xb8c0cd85ad02ee 0x14d42da86e30dea 0x179c2f2815d0cce) (w 0x126c24b849f0692 0xe421c80cf092a 0xb1c14888bd00e6 0xfdc48f85d10362)) (q (w 0x741f280050482 0xc7437d851d0b8e 0xccc4d38031129a 0x229c06740478012) (w 0x224c02880230072 0xf94001804710fe 0x124000800b0a3a 0xc44a68069005a)))) (q (q (q (w 0x740198009003a 0x1202023c02d0a3a 0x45c092803907fa 0x240018cf70046) (w 0x8c2f980508047 0x2c00e80031036 0x10c01840238002 0x204a021c24101f6)) (q (w 0xb400180430046 0x11c0078049003a 0x184033800a8047 0x8c002800907ca) (w 0x4141a081d4805b 0x9c2021c5f9003a 0x10c1c0840516de 0xb41f28061092a))) (q (q (w 0x172021c0230012 0x27fc5638b93057e 0x191c28380430a96 0xb401183e500c2) (w 0x23c03740438012 0xc409802d0bf2 0xe7a016c01d0086 0xf02023c237043e)) (q (w 0x11c28389ff031e 0x204c43781e7005a 0x7400180230086 0x20ac5ce40098012) (w 0x25840b1803d0fd6 0x43c02d812b1996 0x2400280ab0bf2 0x45c46740098006))))))) (q (q (q (q (q (q (w 0x41450e8ae3085e 0x1a84004880d04c6 0x1fc402f80d70d82 0x37200ec003000a) (w 0x18ac29086450032 0xe456083490412 0x206c51e8b63003a 0x1a8438f86e7092a)) (q (w 0xccc19a89230746 0x242c02f881901ae 0x205440e880d0fe2 0x6600480050006) (w 0x7600480050049 0x12541ae84ef0225 0x1d42468493001e 0x6b403882c51702))) (q (q (w 0x8e0048285020a 0x1c0a0809906dd 0x141c1cb80b3004b 0x6400e80230012) (w 0x10bc1638ca0803b 0x1c4c5e0828f05fa 0xb9411d811106e6 0x29cc5b182a90712)) (q (w 0x20143fe87a10b8e 0x115c239880300ce 0xccc4d3831d0cf6 0x2400283350dce) (w 0x6c1c683708047 0x450c8097068e 0xe8c35080230a3a 0x1ff400e80d901ae)))) (q (q (q (w 0x2465388030fea 0x6e23980050032 0x1fa00fc01f1001 0x1a2c31183670242) (w 0xd2412580971432 0x14740e882830002 0x1bec35086c1003e 0xc7406c80d70746)) (q (w 0x141c401801b0072 0x1ff440287f5194e 0x6400480050f42 0x1d0a000c01d0b8e) (w 0x17ec11d8c25168e 0x9dc188824b1782 0x4e417e83890a1a 0xd741c2839d07f2))) (q (q (w 0x179c24885b5058e 0x125422b816b0bc2 0xe041d186a1134e 0x287421780d70666) (w 0x2343ee81050012 0x63c22f80d30caa 0x6450e8a53058a 0x98c004801d0542)) (q (w 0x123200dc001020a 0xbb434281c30bbe 0x4082801b035a 0xe0200dc507003a) (w 0x5e200fc00917ca 0x29c0ae82fd0a46 0x1d941758373041a 0x42469681f30416))))) (q (q (q (q (w 0x140400f84170826 0x20fc3d58839107a 0x41cb82a10032 0x1c7c18e867b0a0e) (w 0x2400d80390666 0x13cc3b44019803a 0x141c1cb8c91051a 0x88c20680090072)) (q (w 0x1b2400c840d1246 0x400d8039063a 0x2e040d6845e8033 0x6e0048263020a) (w 0x7607388a709d5 0x224c1c7818f1702 0x24420888d1256 0x64007801b0072))) (q (q (w 0x141c1cb401f8002 0x3c00d801f0047 0x600480010032 0x1fec00480df10d9) (w 0x23408f4019800a 0x641768071058e 0x4443a83330e3e 0x143fd81050036)) (q (w 0x99a00cc0031026 0x22cc477876b05c2 0x143fd802110ea 0xc7438d80031026) (w 0x443880190072 0x861028858803f 0xe3c0c78b8101ce 0x2441b886d06ca)))) (q (q (q (w 0x143fd80d70d66 0x7c008802310de 0x1fec43880190072 0x600480050002) (w 0x9041fb8a4301c5 0x329c1ed880900ce 0xc3f880090002 0x2032008c005100a)) (q (w 0x6600480030382 0x160c08a835300f5 0x247c1bb8491092a 0x1bec0d883330e3e) (w 0x25340418241063a 0xb1c161818f0062 0x28a200fc10507ee 0x49c6bb83db081a))) (q (q (w 0x7340c1801f17ee 0x63c32a870716da 0x253425382c300ea 0x247c01882c703ea) (w 0x414004800307ee 0x400c82410022 0x1c0c08c83fc8033 0x4144068065184e)) (q (w 0xc42b891b0022 0x28a200fc0090002 0x14745fb81a1024e 0x1c1c0e681f70212) (w 0xb0432a818f01a2 0x20c16380750586 0x9041fb891f094e 0xc74018894d003e)))))) (q (q (q (q (q (w 0x41400480010006 0x6600c85c70022 0x50a00fc0091455 0x1fdc4914023894e) (w 0xe40048003101a 0x1c8c000402d8032 0x198a01ec02d0012 0x71c148849f061e)) (q (w 0x247c49183db01c6 0x1401e840d07ee 0xb412080190072 0x79c009403d8002) (w 0x21143d58839005e 0xa0a009c009000a 0x103412083db0fa2 0x401e851d0026))) (q (q (w 0x54c3b24013805a 0x5bc0738d691946 0x326416081cf0352 0x42466581cd066e) (w 0x2400188571452 0x448f83f7058e 0x199c171402f8072 0x88c14183490a76)) (q (w 0x1744206892301c6 0x6c41fb891f0522 0xf6120831d0df6 0xc3c28e801f1bf1) (w 0x6c4041803d005e 0x246c37d894d0522 0xc7401883f7123e 0x90400985c710ae)))) (q (q (q (w 0xc00c8039005a 0x4e0088001000a 0x3c5c083010165 0x6600881050026) (w 0x1d462a88a3094d 0xfc3cb401f820a 0x7c32a812702e2 0x4400c8b830d8e)) (q (w 0xc40e887f0f92 0x40098031001e 0xb6c04240198012 0xd2c1d684d3058e) (w 0x2cc6b488f70f2e 0x1f742038ddb0d8e 0x6401c858902a2 0x226c18e86c909c2))) (q (q (w 0x207443f87c90022 0x24420800f0006 0xc040ea40198026 0x3c0828b810002) (w 0xa6200fc0110026 0x13c22180b11236 0x195447b88f3022e 0x8dc5098c55184a)) (q (w 0xb6082800f103a 0x21043ee81d30045 0x1b0425584e48047 0x10542218a0f00fa) (w 0x23dc3cb88f3022e 0x8c62a8c250caa 0xd743ba8027005a 0x2e14363886300ae))))) (q (q (q (q (w 0x2e040c7801f1706 0x21fc3e48001020a 0x21040078003103a 0x4400c80130012) (w 0x746ed81d48033 0x3c44684df0ea2 0xc42b86a11082 0xe5200ec0090072)) (q (w 0xfc3cb8d69064e 0x745c186c710c6 0x207400788410032 0x4400987c910fe) (w 0x3e00480010006 0x6ca008c9c907ed 0x6a40bd818f1ad2 0x21c408483371932))) (q (q (w 0x1fec0048ccb106e 0x14740194013800a 0x1e3400888750026 0x247c4a682c70622) (w 0x204c438803107ee 0x2c0018001001e 0x117c01a8b808003 0x2408280ff00ae)) (q (w 0x332c6b48312801f 0x4e001810e8023 0x332c08c816100a5 0x376c063810f0256) (w 0x1405580030cfa 0x1fc2000c0010033 0x76002800300be 0x1400182690545)))) (q (q (q (w 0x2a200fc0010a96 0x2024205875f095a 0x400280030ff6 0x40f782328047) (w 0xb6057836c804f 0xac04680ad004d 0x18c4dc40278002 0x2b40138022805f)) (q (w 0x103c01b40238002 0x1fec3fa88090e7e 0x8d2013c009000a 0x1c0a0809903e2) (w 0xbe001802e800f 0x8dc27a856b04a1 0xecc17e81df0ac6 0x216443782e111ae))) (q (q (w 0x21d4436879f0ed6 0x1c0178813106e 0x9c000800304b2 0x2419c89cf0046) (w 0x2c6c46b87f8800f 0x200419c89cf1006 0x8e00480050fea 0x22a017cddb01dd)) (q (w 0x2400188211bc2 0x20846ed80628067 0xbe0118003005e 0x21643cf85ed10dd) (w 0x2419c89cf106e 0x240018086806b 0x1d941088742806f 0xf408587e8807b)))))))) (q (q (q (q (q (w 0xcc24e8589006e 0xc44a68035005e 0x1c011800f0072 0x7b417c40078012) (w 0x2a341cb810505da 0x474121402f8a0e 0x1e042568311099e 0x1fec40487f90ebe)) (q (w 0x2240168399035a 0x14015808d015a 0x9a00ec01d0002 0x24001801d005e) (w 0x1d3a00ec001000e 0x63c25389c7047e 0x41432a8b8100ea 0x2e407b4027929a))) (q (q (w 0xf9c35886271c02 0x9e420280db06ce 0x256c2c484f70c5e 0xc3f880010072) (w 0x35c36086b30ffa 0x1fec18e86c909c2 0x1440480090fea 0x1e42078c4c805b)) (q (w 0x1e04016804b0e7e 0x1fe419c803f0d3e 0x1e843fe87fb0fea 0x2400280030fe2) (w 0x17c41c1402d803a 0x20341fe88110f06 0xfa017c0090006 0x312466487590eda)))) (q (q (q (w 0xfc3ab4035895a 0x101435887590ed2 0x401a8381079e 0x44017831d0e36) (w 0xde01680071706 0x221c3e8806b10cd 0x4401780370087 0xde003802d1706)) (q (w 0x1e3429e81e710dd 0x4401b881310b2 0xb45c1801d0006 0x4145714011800e) (w 0xc4c01c8495024e 0x332c0c28d1b0d3e 0x1d04017840f0672 0x24001880d1042))) (q (q (w 0x44003802d1706 0x103c3588736805f 0xe446c8589080a 0x49c0198027007a) (w 0x40048ccb0626 0x1c0168b83003a 0x253418e802f0022 0xd429240078062)) (q (w 0x4400380430012 0x1e401d4007805e 0x1c40988370e92 0x24001801d0022) (w 0x1d842518356800f 0xc40688111032 0x345c3b040118012 0x154189401d9022))))) (q (q (q (q (w 0x39c5c1814d0292 0x215c359801d0022 0x332c07c80031042 0x4600280070156) (w 0x31c6ed8d69180d 0x2ac66580030cfa 0x460088005000e 0x1e0088013000d)) (q (w 0x77c5b18cff0219 0x24641188a731006 0x12ac01c8ae301fa 0xe8c22b875f0446) (w 0xdb439f840f0702 0x1fd43fe812b0266 0xc7436480670012 0xce44e7869f000a))) (q (q (w 0xe424f80a28023 0x143af8009077e 0x7c00287fb0022 0x62c0cf85488023) (w 0x5f40b7817302fe 0xc66583af0f4e 0x6400880250542 0xa5c3a04011800e)) (q (w 0xc40688130ec2 0x313c3b840138012 0x38200ec7650e6e 0x42013c0d70d66) (w 0x14741f440238046 0x1c2bf80030046 0x8e00280670002 0x1b546318a171735)))) (q (w 0x33b402682e71be2 0x152c5c281ab029e 0x31440ea8b81024e 0x332c000804b020a) (w 0x2d8012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,240),(1,193),(2,55),(3,2031731),(4,207),(5,114),(7,126458267099183),(8,10537033774),(9,1585346239510609952),(11,9187564043220945027206),(12,33),(13,118209782104110),(14,827013467077968994856989818894),(15,136904700747822),(16,103367400792111291650662422),(17,12215099507),(18,12282028078),(19,8486430078657456955414),(20,616566985868164851538708660368),(21,132502560841774),(22,9187446923243092492335),(24,432),(28,1753174),(31,30226724568579331521249309),(32,411077715827796721407849408258558233034758),(34,4295352363),(44,1414216048928243759),(51,119309226369078),(54,1072111387911702669276699828238),(64,492748808054210104164368166968831091425312),(80,7600707155339020124207),(85,12214255649),(86,132503030603822),(107,428),(134,30226576990133590396829724),(141,8486470661086043594886),(148,85769625198616),(156,35738154893344),(182,1612415116274950179),(210,613070808676943843871918087797890648206832268096311656474),(219,1121528813870235793),(234,8486326515111373619247),(261,117661569327182),(263,79170810601488),(273,12986944724889504055321),(277,75264192600697946611015734),(292,132505111232683),(299,8486326515111373692975),(310,292759817054060569),(320,9187564043225508987072),(373,53332488683552),(387,828762948562632750),(398,413),(400,8486331036855090610223),(409,420),(411,8486331036855224827951),(412,424),(422,8523364136588810436655),(427,4243215057748501389391),(431,8597218666330316947502),(441,1441187618443493401),(448,53332220182560),(470,35738154827808),(491,12282282119),(575,1540279456911474710),(625,1441187618644819997),(629,463919145969901590),(637,69521130482871455388450832),(643,227),(658,7600761199081552543776),(670,50032141484061),(714,896338109278166472930401714218),(765,8486204898674880069660),(781,3547451),(841,1035908187906162790),(847,3481935),(857,3514711),(941,80273610948632),(975,126451555524704),(980,1121528812863414441),(982,927821796849270862),(1061,24832032869),(1128,3481959),(1148,103371644007116257754800150),(1190,3547439),(1235,3449203),(1255,3481963),(1473,15503646855),(1637,12282208403),(1716,10537279627),(1773,12282110087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1d6c349849f09d5 0x10cc086402f8f5a 0x23e423f8419078e 0x82c3a182eb0702) (w 0x2406b86b31072 0x83c27d40338072 0x103c111801c806b 0x35a4019803500f2)) (q (w 0xc74364812b005e 0xe400483390d3e 0x20dc010886c803b 0x35c07386b3003a) (w 0xe40048ccb03aa 0x141c014401d805a 0xb400e80171ad2 0x1c00080190006))) (q (q (w 0x4400480231996 0x133402081a4802f 0xdcc11f841901d6 0x20d4175838104da) (w 0x82c3b287430066 0xc44a6867b0f56 0xe418e86c90026 0x2419989a71096)) (q (w 0x83c1ab8746803b 0x1e403640218e9a 0x7441b40218042 0xe436480130042) (w 0x45c007831d0062 0xf5c12b818f029e 0x545c181011bb6 0x440118ccb002e)))) (q (q (q (w 0x46004812b0032 0xd7c0ef853d0ff1 0x4e411b82c70bce 0x1e0400f8311075a) (w 0xc3f880ab00ce 0xfc41a4013800a 0x41408d801a802b 0x92200bc0250012)) (q (w 0x1494202802b015a 0x24094849f0446 0xe418e86c90002 0x440098019002e) (w 0x1e7c293401b800e 0x8dc1638307031e 0xce41d6813911a2 0x21b401c831106ca))) (q (q (w 0x5c40988370f1a 0x4c00480030032 0x4e00d80070022 0x4a00bc0810f29) (w 0x1fe2009c007003e 0x1e043fe87a1007e 0xc3f880ab0022 0x6e00287fb000a)) (q (w 0x20dc3d580150f0d 0xa7c19b40158012 0x43d485e50642 0x1142ca881a803b) (w 0x2419c89cf0006 0x1e3c00b8792803f 0x273c18e867b09c6 0xd942fd40178672))))) (q (q (q (w 0x39c01340218f26 0x2400e82c3092a 0x15fc16380168047 0x540b685c70002) (w 0x234419989a71096 0x16200bc0390672 0x39c18882c104e6 0x12540c780270042)) (q (w 0xc430d801d0046 0xe400a80170012 0x269c00f800f1096 0x1c00980110666) (w 0x8aa007c0190036 0x42a580050006 0x53400680a0800b 0x6dc0828009069a))) (w 0x140008b830012 0x160038013001e 0x400480030501 0x2c003800f000a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h76 h79 h80 h95 h97 h112 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1093 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3271 63)⟩,⟨⟨(R Z322 u15 15),Z4146,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1259,(R Z2195 u59 59),Z3618⟩,⟨(R u79 Z555 79),(R u29 Z1464 29),Z2499,Z3831⟩,⟨(R u82 Z906 82),Z1792,Z2870,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,Z2043,Z3380⟩,⟨Z349,(R u82 Z1325 82),Z2232,Z3686⟩,⟨(R u29 Z638 29),(R u126 Z1542 126),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z940,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,Z2086,Z3498⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3739⟩,⟨(R Z721 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2664,Z3903⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R u126 Z3004 126),Z4005⟩⟩,⟨⟨⟨Z244,(R (R Z4128 u109 109) u117 117),Z244,Z244⟩,Z1223,(R u98 Z2148 98),Z3579⟩,⟨(R (R Z506 u66 66) u76 76),Z1413,(R u63 Z2390 63),Z3794⟩,⟨Z796,Z1752,Z2719,(R Z3925 u76 76)⟩,⟨(R u29 Z1025 29),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z2016,Z3317⟩,⟨⟨Z332,Z4150,Z332,Z332⟩,Z1288,Z2211,Z3633⟩,⟨(R Z562 u76 76),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3839⟩,⟨(R u82 Z912 82),Z1799,Z2878,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),Z2056,Z3427⟩,⟨Z382,(R u82 Z1334 82),Z2240,Z3704⟩,⟨(R (R Z669 u93 93) u109 109),Z1617,Z2630,Z3880⟩,⟨Z951,(R u98 Z1841 98),Z2921,Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4115 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,(R (R Z2112 u97 97) u109 109),Z3536⟩,⟨(R u65 Z441 65),Z1395,Z2329,Z3758⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2673,(R Z3909 u112 112)⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3085,Z4009⟩⟩,⟨⟨⟨Z276,(R Z4133 u112 112),Z276,Z276⟩,Z1227,(R u98 Z2157 98),Z3589⟩,⟨Z515,Z1424,Z2446,Z3805⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R (R Z2726 u55 55) u61 61),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u29 Z1043 29),Z1962,(R u126 (R u125 Z3208 125) 126),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4069 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),Z2021,Z3327⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z585,(R u29 Z1503 29),(R u34 (R u18 Z2560 18) 34),Z3845⟩,⟨Z922,(R u34 Z1810 34),(R Z2883 u55 55),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),Z2065,Z3441⟩,⟨Z402,Z1349,Z2252,Z3721⟩,⟨Z694,(R Z1627 u31 31),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨Z962,Z1860,(R (R Z2935 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4119 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,(R u34 Z2119 34),Z3542⟩,⟨(R u65 Z449 65),Z1401,Z2338,Z3764⟩,⟨Z788,(R u98 Z1736 98),Z2681,Z3914⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z3091,Z4013⟩⟩,⟨⟨⟨Z293,(R Z4137 u112 112),Z293,Z293⟩,Z1234,Z2166,Z3595⟩,⟨Z522,Z1433,Z2453,Z3810⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,(R Z2778 u62 62),(R Z3934 u76 76)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z1983 u55 55),(R u126 (R u125 Z3212 125) 126),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,Z2029,Z3337⟩,⟨⟨(R u79 Z343 79),(R Z4162 u121 121),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1316 82),Z2227,Z3680⟩,⟨(R u29 Z624 29),Z1538,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z935,(R u98 Z1826 98),Z2901,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z173,Z4106,Z173,Z173⟩,Z1184,Z2076,Z3491⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),Z2281,Z3733⟩,⟨Z706,(R Z1631 u31 31),Z2653,Z3896⟩,⟨Z967,Z1872,Z2969,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4124 u109 109) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1216,(R u34 Z2131 34),Z3574⟩,⟨Z459,Z1406,(R u126 Z2374 126),Z3786⟩,⟨Z792,(R u98 Z1742 98),Z2696,(R Z3920 u76 76)⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R Z3096 u59 59),Z4020⟩⟩,⟨⟨⟨Z310,Z4142,Z310,Z310⟩,Z1245,Z2179,Z3613⟩,⟨(R Z534 u15 15),(R Z1446 u76 76),Z2459,Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2795,(R Z3938 u76 76)⟩,⟨(R u18 Z1083 18),Z1997,(R u63 Z3235 63),(R Z4040 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4045 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z328 79),(R Z4147 u121 121),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1264,(R Z2196 u59 59),Z3619⟩,⟨(R u79 Z556 79),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2511,Z3832⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2871,Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z3390⟩,⟨Z353,(R u82 Z1328 82),Z2233,Z3688⟩,⟨(R Z640 u15 15),(R u126 Z1545 126),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z941,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4111 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,Z2088,Z3500⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3741⟩,⟨Z722,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2665,Z3906⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R u126 Z3010 126),Z4006⟩⟩,⟨⟨⟨Z249,(R Z4129 u109 109),Z249,Z249⟩,Z1224,(R u98 Z2151 98),Z3582⟩,⟨(R (R Z507 u66 66) u76 76),Z1418,(R u63 Z2394 63),Z3799⟩,⟨Z797,Z1754,(R (R Z2721 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u29 Z1032 29),Z1955,(R (R Z3119 u123 123) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2018,Z3318⟩,⟨⟨Z333,(R Z4153 u117 117),Z333,Z333⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨Z572,Z1500,Z2541,Z3840⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R Z2880 u55 55),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1161,(R Z2059 u112 112),Z3428⟩,⟨Z395,Z1337,Z2241,Z3716⟩,⟨Z671,Z1618,(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨Z952,Z1852,Z2922,Z3993⟩⟩,⟨⟨⟨Z218,Z4116,Z218,Z218⟩,Z1202,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3538⟩,⟨(R u65 Z443 65),Z1397,Z2330,Z3760⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2678,Z3911⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z3086,Z4010⟩⟩,⟨⟨⟨Z281,(R Z4134 u112 112),Z281,Z281⟩,Z1228,(R u98 Z2158 98),Z3591⟩,⟨Z516,Z1425,Z2448,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,Z2753,(R (R Z3931 u76 76) u112 112)⟩,⟨Z1046,Z1965,(R u126 (R u125 Z3209 125) 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4070 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),Z2025,Z3328⟩,⟨⟨(R u79 Z340 79),(R Z4158 u117 117),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z587,(R u29 Z1506 29),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z924,(R u34 Z1811 34),(R Z2884 u55 55),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),Z2067,Z3456⟩,⟨(R Z403 u80 80),(R (R Z1363 u31 31) u59 59),Z2257,Z3722⟩,⟨Z695,(R Z1628 u31 31),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z963,Z1866,(R (R Z2938 u59 59) u61 61),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1213,(R u34 Z2122 34),Z3543⟩,⟨(R u65 Z450 65),Z1402,Z2342,Z3765⟩,⟨Z789,(R u98 Z1737 98),Z2682,(R Z3915 u121 121)⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R Z3092 u59 59),Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4138 u112 112) u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2170,Z3596⟩,⟨Z528,Z1438,Z2456,Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),Z1777,(R Z2779 u62 62),(R (R Z3935 u76 76) u117 117)⟩,⟨Z1076,(R Z1984 u55 55),(R u126 (R u125 Z3213 125) 126),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4074 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,Z2031,Z3339⟩,⟨⟨(R u79 Z344 79),Z4163,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2228,Z3682⟩,⟨(R u29 Z626 29),(R u126 Z1539 126),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨Z936,(R u98 Z1827 98),Z2904,Z3959⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4107,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1185,Z2077,Z3493⟩,⟨(R u1 Z420 1),Z1375,Z2283,Z3735⟩,⟨(R Z718 u80 80),Z1643,Z2654,Z3899⟩,⟨Z970,Z1882,(R Z2990 u62 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4125 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1217,(R u34 Z2132 34),Z3575⟩,⟨Z491,Z1407,(R u126 Z2375 126),Z3787⟩,⟨Z793,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,(R Z3921 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z3111,Z4022⟩⟩,⟨⟨⟨Z316,(R Z4143 u117 117),Z316,Z316⟩,(R u29 Z1247 29),Z2185,Z3614⟩,⟨(R u79 Z550 79),(R u29 Z1452 29),Z2460,Z3826⟩,⟨(R u82 Z901 82),Z1789,(R u126 Z2799 126),Z3941⟩,⟨(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z2011,(R u63 Z3273 63)⟩,⟨⟨Z329,(R Z4148 u121 121),Z329,Z329⟩,(R (R Z1286 u93 93) u121 121),Z2200,Z3620⟩,⟨(R u79 Z557 79),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2512,Z3835⟩,⟨(R u82 Z909 82),(R Z1795 u97 97),Z2872,Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4083 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1153 u31 31) u55 55),Z2047,Z3397⟩,⟨Z377,(R u82 Z1329 82),Z2235,Z3697⟩,⟨(R u79 Z645 79),(R u126 Z1546 126),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z948,(R u98 Z1838 98),(R Z2911 u128 128),Z3987⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2094,Z3506⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3745⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1663 1) 34),Z2670,Z3907⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R Z3015 u121 121),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z273 u2 2),(R (R Z4130 u109 109) u121 121),(R Z273 u2 2),(R Z273 u2 2)⟩,Z1225,(R u98 Z2152 98),Z3585⟩,⟨(R (R Z509 u66 66) u76 76),Z1420,(R u63 Z2396 63),Z3800⟩,⟨Z830,Z1763,(R (R Z2722 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u29 Z1037 29),Z1958,(R (R Z3120 u123 123) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4067,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2019,Z3323⟩,⟨⟨(R u79 Z334 79),Z4154,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z575,(R u29 Z1501 29),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R Z2881 u55 55),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),(R Z2063 u112 112),Z3432⟩,⟨(R Z400 u80 80),Z1341,Z2242,Z3718⟩,⟨Z674,Z1619,(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨Z960,Z1854,(R (R Z2933 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1210,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3539⟩,⟨(R u65 Z446 65),Z1399,Z2331,Z3762⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2679,Z3912⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z3087,(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z287,(R Z4135 u112 112),Z287,Z287⟩,Z1229,(R u98 Z2161 98),Z3593⟩,⟨Z520,Z1427,Z2449,Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,Z2756,(R Z3932 u76 76)⟩,⟨Z1052,(R Z1979 u55 55),(R u126 (R u125 Z3210 125) 126),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u82 Z1120 82),Z2026,Z3333⟩,⟨⟨(R u79 Z341 79),(R (R Z4159 u117 117) u121 121),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1303 18),Z2223,Z3644⟩,⟨Z590,(R u29 Z1508 29),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z926,(R u34 Z1813 34),Z2897,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),Z2070,Z3488⟩,⟨(R Z405 u80 80),(R (R Z1364 u31 31) u59 59),(R (R Z2271 u76 76) u112 112),Z3724⟩,⟨Z704,(R Z1629 u31 31),Z2647,Z3886⟩,⟨Z964,Z1867,Z2965,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4121 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,(R u34 Z2125 34),Z3553⟩,⟨(R u65 Z452 65),Z1403,Z2344,Z3773⟩,⟨Z790,(R u98 Z1739 98),Z2690,Z3916⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R Z3093 u59 59),Z4017⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,(R u29 Z1236 29),Z2172,Z3602⟩,⟨Z532,(R Z1441 u76 76),Z2457,Z3816⟩,⟨(R u82 (R u65 Z866 65) 82),Z1778,(R u126 Z2793 126),(R Z3936 u76 76)⟩,⟨(R u18 Z1077 18),Z1988,(R u126 Z3221 126),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1130,Z2040,Z3341⟩,⟨⟨Z345,(R Z4165 u121 121),Z345,Z345⟩,(R u82 Z1322 82),Z2229,Z3683⟩,⟨(R u29 Z628 29),Z1540,Z2594,Z3860⟩,⟨Z937,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,Z1187,Z2080,Z3495⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),Z2285,Z3737⟩,⟨(R Z719 u80 80),(R (R Z1654 u95 95) u128 128),Z2655,Z3900⟩,⟨(R u18 Z971 18),(R (R (R Z1903 u97 97) u109 109) u117 117),(R Z2991 u62 62),Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4126 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R u34 Z2134 34),Z3577⟩,⟨Z492,Z1411,(R u63 Z2385 63),Z3789⟩,⟨Z794,Z1746,Z2699,(R Z3922 u76 76)⟩,⟨Z1021,(R u98 Z1948 98),Z3112,Z4023⟩⟩,⟨⟨⟨Z319,(R Z4144 u117 117),Z319,Z319⟩,(R u29 Z1248 29),(R Z2191 u59 59),Z3616⟩,⟨(R u79 Z551 79),(R u29 Z1453 29),Z2461,Z3829⟩,⟨(R u82 Z902 82),Z1790,(R Z2802 u117 117),Z3942⟩,⟨(R u18 Z1088 18),(R Z2006 u111 111),(R u63 Z3269 63),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4047 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2013,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z331 79),Z4149,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1287 u93 93) u121 121),Z2205,Z3632⟩,⟨Z558,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2513,Z3837⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2875,Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4085 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1154 u31 31) u55 55),Z2053,Z3422⟩,⟨Z379,(R u82 Z1332 82),Z2236,Z3703⟩,⟨(R u79 Z646 79),Z1606,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z950,(R u98 Z1839 98),Z2920,Z3988⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4114 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3521⟩,⟨(R u65 Z440 65),Z1394,(R Z2302 u61 61),Z3756⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1666 1) 34),Z2671,(R Z3908 u109 109)⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3071,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z275,(R Z4131 u109 109),Z275,Z275⟩,Z1226,(R u98 Z2154 98),Z3587⟩,⟨Z512,Z1421,(R u63 Z2399 63),Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2724 u55 55) u61 61),(R Z3929 u76 76)⟩,⟨(R u29 Z1038 29),Z1959,(R (R Z3122 u123 123) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),Z2020,Z3325⟩,⟨⟨(R u79 Z335 79),(R Z4155 u121 121),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3639⟩,⟨Z584,(R u29 Z1502 29),(R u34 (R u18 Z2557 18) 34),Z3842⟩,⟨Z917,(R u34 Z1802 34),(R Z2882 u55 55),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4097 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),Z2064,Z3439⟩,⟨(R Z401 u80 80),Z1343,Z2247,Z3719⟩,⟨Z681,Z1620,(R Z2644 u123 123),Z3883⟩,⟨Z961,Z1855,(R (R Z2934 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,Z2117,Z3540⟩,⟨(R u65 Z447 65),Z1400,Z2333,Z3763⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1735 98),Z2680,(R Z3913 u117 117)⟩,⟨(R u82 Z1000 82),(R u34 Z1923 34),Z3089,(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z288,(R (R Z4136 u112 112) u117 117),Z288,Z288⟩,Z1231,(R u98 Z2163 98),Z3594⟩,⟨Z521,Z1429,Z2451,Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,Z2757,(R Z3933 u76 76)⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z1982 u55 55),(R u126 (R u125 Z3211 125) 126),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4072,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),Z2028,Z3335⟩,⟨⟨Z342,(R Z4160 u117 117),Z342,Z342⟩,(R u18 Z1306 18),Z2224,Z3651⟩,⟨Z618,(R Z1526 u62 62),(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨Z934,(R u34 Z1815 34),Z2898,Z3957⟩⟩,⟨⟨⟨Z146,(R Z4105 u112 112),Z146,Z146⟩,Z1182,Z2074,Z3489⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3726⟩,⟨Z705,(R Z1630 u31 31),Z2652,(R Z3895 u76 76)⟩,⟨Z966,Z1868,Z2968,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,(R u34 Z2128 34),Z3572⟩,⟨Z455,Z1404,(R Z2354 u62 62),Z3774⟩,⟨Z791,(R u98 Z1740 98),Z2691,(R Z3918 u76 76)⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),(R Z3094 u59 59),Z4019⟩⟩,⟨⟨⟨Z303,Z4141,Z303,Z303⟩,(R u29 Z1242 29),Z2174,Z3603⟩,⟨(R Z533 u15 15),(R Z1444 u76 76),Z2458,Z3817⟩,⟨(R u18 Z890 18),Z1779,(R u126 Z2794 126),(R (R Z3937 u76 76) u121 121)⟩,⟨(R u18 Z1081 18),Z1991,(R (R u126 Z3229 126) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4076 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1132,Z2041,Z3368⟩,⟨(R u79 Z346 79),(R u82 Z1323 82),Z2230,Z3684⟩,⟨(R u29 Z637 29),(R u126 Z1541 126),Z2597,Z3861⟩,⟨Z938,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4109 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,Z2083,Z3496⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2294,Z3738⟩,⟨(R Z720 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2656,Z3901⟩,⟨(R u18 Z972 18),Z1905,(R u126 Z3003 126),Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4127 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1222,(R u98 Z2145 98),Z3578⟩,⟨Z504,Z1412,(R u63 Z2388 63),Z3791⟩,⟨Z795,Z1751,Z2707,(R Z3923 u76 76)⟩,⟨Z1023,(R u98 Z1949 98),Z3117,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4145,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u29 Z1254 29),(R Z2193 u59 59),Z3617⟩,⟨Z554,(R u29 Z1455 29),Z2488,Z3830⟩,⟨(R u82 Z903 82),Z1791,Z2859,Z3943⟩,⟨(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
