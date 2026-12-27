import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (lf 548871) (lf 4094124061) (lf 8121032745) (lf 119857237147676)) (node (lf 14698373275) (lf 5436448843) (lf 66528305946681) (lf 2064451)) (node (lf 11879653543) (lf 7852499029) (lf 3359035) (lf 11879653543)) (node (lf 133602945179827) (lf 139103053766869) (lf 3482023) (lf 133602945179827))) (node (node (lf 1663131) (lf 581699) (lf 129758144512202) (lf 15435874339)) (node (lf 10335993998) (lf 12322848423588720590862) (lf 3129438) (lf 128657222615126)) (node (lf 12550791339) (lf 119311441748119) (lf 3260741) (lf 12550791339)) (node (lf 12685090997) (lf 53332287299617) (lf 3416479) (lf 12685090997))) (node (node (lf 13892968591) (lf 98530627489893313900199942) (lf 202317388120144) (lf 16912859182)) (node (lf 811043) (lf 5436448785) (lf 3383707) (lf 136354475212896)) (node (lf 15906250925) (lf 66526963769417) (lf 3211609) (lf 15906250925)) (node (lf 3825655861) (lf 133606435250403) (lf 119856431841296) (lf 3825655861))) (node (node (lf 47832447000599) (lf 14564335817) (lf 133605831098546) (lf 123157785346106)) (node (lf 56628540137479) (lf 63228026216531) (lf 3326247) (lf 16913350762)) (node (lf 3288719377) (lf 12765570287405265141786) (lf 3408231) (lf 3288719377)) (node (lf 33539064487963) (lf 1612345848116297766) (lf 14630469656) (lf 33539064487963)))) (node (node (node (lf 4764852231) (lf 139100906021037) (lf 1049465172316979368) (lf 126454307012636)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 1693419988130136120) (lf 13825253454)) (node (lf 15637815465) (lf 14295916693) (lf 3522875) (lf 15637815465)) (node (lf 133053122248883) (lf 123709890863261) (lf 3539315) (lf 133053122248883))) (node (node (lf 1171471) (lf 598083) (lf 1941613) (lf 100067235512366)) (node (lf 6509830173) (lf 113813078204559) (lf 16913465568) (lf 123159932829786)) (node (lf 1053944579064430763) (lf 118761685926038) (lf 3211591) (lf 1053944579064430763)) (node (lf 1499191) (lf 12986944728738332016672) (lf 3441023) (lf 1499191))) (node (node (lf 114909770817677) (lf 127008023060679) (lf 1990771) (lf 117659958689846)) (node (lf 1876137) (lf 123709085573325) (lf 3277077) (lf 15704342629)) (node (lf 1360113478899417126) (lf 103972048106303450790821912) (lf 3539291) (lf 1360113478899417126)) (node (lf 66524279136281) (lf 1876069) (lf 128652524994576) (lf 66524279136281))) (node (node (lf 31338296188951) (lf 50033081294923) (lf 13724904574675183108148) (lf 128655343566906)) (node (lf 100617059377319) (lf 133605361361107) (lf 3440943) (lf 100617059377319)) (node (lf 97318524526737) (lf 990912328639266970) (lf 3359083) (lf 97318524526737)) (node (lf 1414163272302936090) (lf 128108608413863) (lf 15435874328) (lf 1414163272302936090)))) (node (node (node (lf 13423149193) (lf 1135011022429913260) (lf 59930564976683) (lf 16912711708)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 16980549869) (lf 133054732320846)) (node (lf 58827026571307) (lf 1761367) (lf 3440961) (lf 58827026571307)) (node (lf 4094107701) (lf 6510338139) (lf 3252619) (lf 4094107701))) (node (node (lf 11745239183) (lf 1745097) (lf 139104127639757) (lf 119858445107246)) (node (lf 6509830161) (lf 113813011087502) (lf 3260675) (lf 133055537627226)) (node (lf 7315234859) (lf 53332287348821) (lf 3457359) (lf 7315234859)) (node (lf 1396146124410372118) (lf 15101304993) (lf 9663873040) (lf 1396146124410372118))) (node (node (lf 5570207763) (lf 126458200129735) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 125356406571176) (lf 123709085573265) (lf 3195173) (lf 16644874360)) (node (lf 96768768688294) (lf 136904298930391) (lf 3473761) (lf 96768768688294)) (node (lf 8120639529) (lf 958565) (lf 10469212184) (lf 8120639529))) (node (node (lf 50031738707987) (lf 13893214411) (lf 136905641320629) (lf 14362001475)) (node (lf 100067236446375) (lf 133055538430163) (lf 3391797) (lf 100067236446375)) (node (lf 1466419) (lf 1810525) (lf 3539307) (lf 1466419)) (node (lf 103366643826858) (lf 1044962122311188646) (lf 2064408) (lf 103366643826858)))) (node (node (node (lf 1269903) (lf 175925887434800) (lf 1630361895557480490) (lf 13825064995)) (node (lf 87971266216078) (lf 8707854109071898132620) (lf 16980484285) (lf 123159664394326)) (node (lf 102816082665643) (lf 103366625961301253300994070) (lf 3547567) (lf 102816082665643)) (node (lf 93091568025198314593337364) (lf 6376087631) (lf 3473785) (lf 93091568025198314593337364))) (node (node (lf 113811198713999) (lf 125358554317000) (lf 7315726417) (lf 126455514972206)) (node (lf 123156108116112) (lf 6510223439) (lf 3350935) (lf 15369764960)) (node (lf 11879686315) (lf 66526426882073) (lf 3424599) (lf 11879686315)) (node (lf 101167352135830) (lf 63229100089443) (lf 102264245534736) (lf 101167352135830))) (node (node (lf 10182981059645284720658) (lf 7047159881) (lf 133605898215603) (lf 12482797626)) (node (lf 56628540153895) (lf 1008921229187940496) (lf 3326245) (lf 133056342933606)) (node (lf 1450033) (lf 51133398278219) (lf 3162467) (lf 1450033)) (node (lf 101717040857256) (lf 2007269) (lf 12482723864) (lf 101717040857256))) (node (node (lf 14698127515) (lf 14698537163) (lf 9298276040562678857908) (lf 1876035)) (node (lf 3288670247) (lf 7852433491) (lf 3473719) (lf 3288670247)) (node (lf 63225878470707) (lf 123709890978005) (lf 3285391) (lf 63225878470707)) (node (lf 102816283967642) (lf 8121032807) (lf 102265050841116) (lf 102816283967642))))) (node (node (node (node (lf 1161964990027153414) (lf 4094074909) (lf 108807751456828358694338600) (lf 123155772080156)) (node (lf 14698373275) (lf 6241755211) (lf 66527500640313) (lf 117661569302606)) (node (lf 12416524455) (lf 14564368595) (lf 3391803) (lf 12416524455)) (node (lf 133603213615283) (lf 139103053766861) (lf 3506545) (lf 133603213615283))) (node (node (lf 1663147) (lf 614467) (lf 129758144512170) (lf 15704342563)) (node (lf 1318945) (lf 12322848423038629232654) (lf 2072825) (lf 133055269191766)) (node (lf 129205167055019) (lf 119311441649815) (lf 3293509) (lf 129205167055019)) (node (lf 16443187381) (lf 12986944728738600517712) (lf 3359103) (lf 16443187381))) (node (node (lf 1187857) (lf 98531217785703672605851654) (lf 202317388120112) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 6510223433) (lf 3211535) (lf 16913268832)) (node (lf 15906349229) (lf 53332287234073) (lf 3359067) (lf 15906349229)) (node (lf 3825655849) (lf 128658297356515) (lf 123154966773776) (lf 3825655849))) (node (node (lf 47832446984211) (lf 15638077641) (lf 2007157) (lf 12483076154)) (node (lf 88858040197222780681601030) (lf 50033618214931) (lf 3244331) (lf 136355683172466)) (node (lf 401453) (lf 121510733439179) (lf 3424615) (lf 401453)) (node (lf 32439015923739) (lf 1612345848116068390) (lf 15033171992) (lf 32439015923739)))) (node (node (node (lf 2617434119) (lf 139100906021021) (lf 1117020815994978472) (lf 128653330300956)) (node (lf 121508719763613) (lf 14027432139) (lf 1693419987324829752) (lf 15369617486)) (node (lf 15637881001) (lf 14832836821) (lf 3350935) (lf 15637881001)) (node (lf 133053390684339) (lf 139103322218653) (lf 3277173) (lf 133053390684339))) (node (node (lf 43433863553039) (lf 630851) (lf 7315742797) (lf 11677491246)) (node (lf 2214797329) (lf 114363102478534) (lf 3162371) (lf 15369715802)) (node (lf 1417261) (lf 118761685827734) (lf 3293511) (lf 1417261)) (node (lf 1396146674501828646) (lf 15101305049) (lf 3473791) (lf 1396146674501828646))) (node (node (lf 114910844690577) (lf 127008023109831) (lf 64329148555315) (lf 119858981978166)) (node (lf 1482925) (lf 114912858316945) (lf 3277083) (lf 15705350250)) (node (lf 1360113478899417102) (lf 123709622509781) (lf 3318163) (lf 1360113478899417102)) (node (lf 3825639449) (lf 827491) (lf 133050571571216) (lf 3825639449))) (node (node (lf 48932092846101) (lf 58829979639883) (lf 13724918087123332661300) (lf 136351925076026)) (node (lf 127005338443943) (lf 133605361377491) (lf 3457327) (lf 127005338443943)) (node (lf 97318524493969) (lf 120960977617050) (lf 3391851) (lf 97318524493969)) (node (lf 1414162721943142426) (lf 127008828350631) (lf 15704342552) (lf 1414162721943142426)))) (node (node (node (lf 1171597) (lf 1135011022027194524) (lf 1630362445917470794) (lf 11677319203)) (node (lf 10805797015) (lf 15906513101) (lf 16980549853) (lf 136353267253326)) (node (lf 58827831877675) (lf 48934106587159) (lf 3473729) (lf 58827831877675)) (node (lf 3825639445) (lf 6510338135) (lf 3375481) (lf 3825639445))) (node (node (lf 13892722831) (lf 1876169) (lf 139104127639725) (lf 123156980039726)) (node (lf 10805813393) (lf 1712209) (lf 3293443) (lf 136354072559706)) (node (lf 3288702989) (lf 53332287348809) (lf 3490127) (lf 3288702989)) (node (lf 101717107957911) (lf 15101206689) (lf 85771570872336) (lf 101717107957911))) (node (node (lf 5570224147) (lf 5436416071) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 1368103) (lf 123709085556881) (lf 3227941) (lf 2064485)) (node (lf 96768768688270) (lf 136903762043081) (lf 3490145) (lf 96768768688270)) (node (lf 8120639513) (lf 1876195) (lf 286744) (lf 8120639513))) (node (node (lf 1270064574820999186) (lf 129207314784459) (lf 139104664576213) (lf 14630469699)) (node (lf 126455515512999) (lf 133055538446547) (lf 3359031) (lf 126455515512999)) (node (lf 32439284441139) (lf 53332555817045) (lf 3178861) (lf 32439284441139)) (node (lf 103366643826842) (lf 127558852591782) (lf 10469269532) (lf 103366643826842)))) (node (node (node (lf 1400975) (lf 175925887434784) (lf 130307900334283) (lf 14362001443)) (node (lf 10738679958) (lf 1695823) (lf 16980353213) (lf 14362124374)) (node (lf 11745468587) (lf 12617996333166656897046) (lf 3178821) (lf 11745468587)) (node (lf 12416622771) (lf 6376054863) (lf 3539321) (lf 12416622771))) (node (node (lf 1433743) (lf 1630279) (lf 7315726385) (lf 128654538260526)) (node (lf 319523) (lf 53331750412305) (lf 3449251) (lf 126458870415456)) (node (lf 12684992683) (lf 66526963769429) (lf 3473751) (lf 12684992683)) (node (lf 101167352037526) (lf 106993846205060452603936802) (lf 9664225296) (lf 101167352037526))) (node (node (lf 14228553877) (lf 14027399367) (lf 134156727894226) (lf 113262180548666)) (node (lf 30239724199943) (lf 1728595) (lf 3162407) (lf 136354877866086)) (node (lf 3288719401) (lf 12765570287955625001034) (lf 3309923) (lf 3288719401)) (node (lf 136351858458792) (lf 1892455) (lf 548888) (lf 136351858458792))) (node (node (lf 12550643867) (lf 15772278987) (lf 2039929) (lf 15435874371)) (node (lf 3825541159) (lf 6241853525) (lf 3522871) (lf 3825541159)) (node (lf 63225610002451) (lf 123709890977997) (lf 3375473) (lf 63225610002451)) (node (lf 1548349) (lf 7047274569) (lf 10469531676) (lf 1548349))))) (node (node (node (node (lf 1543626759) (lf 139100906021045) (lf 136904835915977) (lf 10469810204)) (node (lf 1286173) (lf 6241787981) (lf 1693419988130267224) (lf 119860592590926)) (node (lf 15637749927) (lf 14832804051) (lf 3473723) (lf 15637749927)) (node (lf 133603213631667) (lf 139103053766813) (lf 3391859) (lf 133603213631667))) (node (node (lf 909820593553129612) (lf 680003) (lf 129758144315562) (lf 16643981347)) (node (lf 2214830105) (lf 114912858300615) (lf 2072801) (lf 136353804124246)) (node (lf 15772016811) (lf 118211661586583) (lf 3342661) (lf 15772016811)) (node (lf 16443220149) (lf 12986944728738600517664) (lf 3383707) (lf 16443220149))) (node (node (lf 26940249612303) (lf 118211393167559) (lf 202317387923504) (lf 12214362166)) (node (lf 1417385) (lf 5436416017) (lf 3457297) (lf 15435874405)) (node (lf 15906218125) (lf 66526963769369) (lf 3391835) (lf 15906218125)) (node (lf 3825655833) (lf 133056343867619) (lf 15369109520) (lf 3825655833))) (node (node (lf 14429905047) (lf 15638143177) (lf 66528306159701) (lf 15369453626)) (node (lf 88859811084653856798556166) (lf 120410953392339) (lf 3359023) (lf 16913416306)) (node (lf 401449) (lf 121510733439131) (lf 3457383) (lf 401449)) (node (lf 1414163272303001642) (lf 1612345298024710182) (lf 827416) (lf 1414163272303001642)))) (node (node (node (lf 4764917767) (lf 139100905971869) (lf 1925227) (lf 133051376877596)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 16712114361) (lf 126457662455886)) (node (lf 15637749897) (lf 16443449557) (lf 3375425) (lf 15637749897)) (node (lf 3825639475) (lf 9298167940976811344076) (lf 3309941) (lf 3825639475))) (node (node (lf 1216014781417381894) (lf 11953940565911115726914) (lf 7315742765) (lf 113261375242286)) (node (lf 53328528744465) (lf 114363102478478) (lf 3187075) (lf 126458467762266)) (node (lf 3288703019) (lf 118211594469526) (lf 3359055) (lf 3288703019)) (node (lf 1396146674501828630) (lf 15101305041) (lf 3506559) (lf 1396146674501828630))) (node (node (lf 7674638247921714299016) (lf 117661570236615) (lf 63228563054643) (lf 123157516910646)) (node (lf 1876141) (lf 123709085573321) (lf 3522845) (lf 16242221170)) (node (lf 1360113478899384334) (lf 136903762043093) (lf 3375457) (lf 1360113478899384334)) (node (lf 8120639541) (lf 860261) (lf 136349106503696) (lf 8120639541))) (node (node (lf 1269787) (lf 120410416455883) (lf 139104933028083) (lf 16912957498)) (node (lf 127005875314855) (lf 119861130461395) (lf 3506479) (lf 127005875314855)) (node (lf 97318457409704) (lf 120960977551514) (lf 3441003) (lf 97318457409704)) (node (lf 103916399648939) (lf 127558852821190) (lf 16241279000) (lf 103916399648939)))) (node (node (node (lf 1400973) (lf 4094107697) (lf 1630362445917470762) (lf 12482723875)) (node (lf 10805797007) (lf 15906611405) (lf 16980549821) (lf 16913121358)) (node (lf 58827831894059) (lf 48934106488855) (lf 3506497) (lf 58827831894059)) (node (lf 7852204085) (lf 6510338127) (lf 3424633) (lf 7852204085))) (node (node (lf 11745239183) (lf 1745101) (lf 1067481769849749676) (lf 11677769774)) (node (lf 15100813469) (lf 53331750412365) (lf 3318163) (lf 16913219674)) (node (lf 7315267629) (lf 66526963769431) (lf 3539279) (lf 7315267629)) (node (lf 100617327796375) (lf 1013430876934635680) (lf 95667175669776) (lf 100617327796375))) (node (node (lf 3422773267) (lf 5973286983) (lf 134706483716307) (lf 136351656640566)) (node (lf 30239724216359) (lf 123709085524113) (lf 3260709) (lf 2064613)) (node (lf 96768768655502) (lf 1117015867454554312) (lf 3514795) (lf 96768768655502)) (node (lf 94300641405253634983526424) (lf 1908965) (lf 11677319192) (lf 94300641405253634983526424))) (node (node (lf 1286299) (lf 14698520779) (lf 139104664576181) (lf 15033172035)) (node (lf 126456052383911) (lf 5973385299) (lf 3408183) (lf 126456052383911)) (node (lf 63225610018867) (lf 53332555817037) (lf 3244397) (lf 63225610018867)) (node (lf 103366643761306) (lf 127008761233574) (lf 95667980976156) (lf 103366643761306)))) (node (node (node (lf 1663119) (lf 175925887369248) (lf 130307900137643) (lf 15033172003)) (node (lf 10738679950) (lf 12322848423588720623686) (lf 139104664395965) (lf 15369683030)) (node (lf 12550774955) (lf 12617996333166656798742) (lf 3195205) (lf 12550774955)) (node (lf 12685058227) (lf 1843297) (lf 3187075) (lf 12685058227))) (node (node (lf 1695887) (lf 56630151028807) (lf 7315529777) (lf 133052584837166)) (node (lf 352291) (lf 5436465169) (lf 3482023) (lf 128657893703776)) (node (lf 15906218155) (lf 53332287332377) (lf 3490135) (lf 15906218155)) (node (lf 100617260679318) (lf 106994141352965631956762658) (lf 113259361976336) (lf 100617260679318))) (node (node (lf 1237015) (lf 14564270279) (lf 134156727894194) (lf 117660227125306)) (node (lf 56628540203047) (lf 50033618231379) (lf 3211559) (lf 16913317990)) (node (lf 3288719377) (lf 12765570287955625000986) (lf 3342691) (lf 3288719377)) (node (lf 1531963) (lf 56631493189671) (lf 13825064984) (lf 1531963))) (node (node (lf 1532059) (lf 15772377291) (lf 66528306077785) (lf 15704342595)) (node (lf 3825606697) (lf 7852466261) (lf 3211577) (lf 3825606697)) (node (lf 63225878437907) (lf 139103322218715) (lf 3441009) (lf 63225878437907)) (node (lf 4094124085) (lf 7047274537) (lf 113260167282716) (lf 4094124085))))) (node (node (node (node (lf 2617368583) (lf 103916399599773) (lf 128108608430249) (lf 15369207836)) (node (lf 85837127663781805736280084) (lf 7315529805) (lf 1693419988130267192) (lf 123159127523406)) (node (lf 12416589993) (lf 16443416787) (lf 3506491) (lf 12416589993)) (node (lf 102266796671155) (lf 123709890928797) (lf 3424627) (lf 102266796671155))) (node (node (lf 1155085) (lf 811075) (lf 129207784521898) (lf 2064419)) (node (lf 2214830097) (lf 114912858267791) (lf 2040033) (lf 16913186902)) (node (lf 15772115115) (lf 118761685926086) (lf 3162439) (lf 15772115115)) (node (lf 16443154581) (lf 12986944728738600452128) (lf 3408255) (lf 16443154581))) (node (node (lf 82209907429036952849072140) (lf 127007486189767) (lf 202317119488048) (lf 113261912113206)) (node (lf 1482921) (lf 6510223377) (lf 3490065) (lf 15436914790)) (node (lf 1433647) (lf 66526426767385) (lf 3490139) (lf 1433647)) (node (lf 8120639543) (lf 133056612303075) (lf 126453501706256) (lf 8120639543))) (node (node (lf 14362787991) (lf 1663051) (lf 66528306159669) (lf 126456320278586)) (node (lf 88859811120682653817520134) (lf 133605092925651) (lf 3408175) (lf 16913465464)) (node (lf 401425) (lf 120960977617098) (lf 3342697) (lf 401425)) (node (lf 1414163272303001626) (lf 128108608643271) (lf 1875992) (lf 1414163272303001626)))) (node (node (node (lf 4765048839) (lf 139100905906333) (lf 59930565173323) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 1121530463204868280) (lf 128656685744206)) (node (lf 1400875) (lf 16443482325) (lf 3408193) (lf 1400875)) (node (lf 4094074931) (lf 9298167940976408625308) (lf 3342709) (lf 4094074931))) (node (node (lf 1187983) (lf 1679561) (lf 13429720636300764741676) (lf 117659421818926)) (node (lf 6509830169) (lf 114363102445710) (lf 3195139) (lf 128657491050586)) (node (lf 4094009387) (lf 1777753) (lf 3440975) (lf 4094009387)) (node (lf 1396146674501730326) (lf 123709890896033) (lf 3539327) (lf 1396146674501730326))) (node (node (lf 7674638256168252850316) (lf 126457663258823) (lf 1666395641519816754) (lf 15369420854)) (node (lf 1876149) (lf 114912858284177) (lf 3178789) (lf 16643981413)) (node (lf 792729753094504590) (lf 123709622509769) (lf 3440993) (lf 792729753094504590)) (node (lf 3825541145) (lf 893029) (lf 16912613392) (lf 3825541145))) (node (node (lf 50031738724379) (lf 129206509478091) (lf 136905641320661) (lf 13825065027)) (node (lf 127005875364007) (lf 133055269994707) (lf 3522863) (lf 127005875364007)) (node (lf 97318323159184) (lf 120410617757850) (lf 3457387) (lf 97318323159184)) (node (lf 103916399583387) (lf 127558852821158) (lf 16643981336) (lf 103916399583387)))) (node (node (node (lf 1663117) (lf 4094042145) (lf 1630362445917274154) (lf 548899)) (node (lf 10805764239) (lf 15906480269) (lf 16980484317) (lf 119861129461846)) (node (lf 10994736874783114616866) (lf 12617996333166656897094) (lf 3522881) (lf 10994736874783114616866)) (node (lf 7852236853) (lf 6376087639) (lf 3449251) (lf 7852236853))) (node (node (lf 13892722831) (lf 1876173) (lf 1135037413527748780) (lf 15369355310)) (node (lf 15100813457) (lf 53331750412361) (lf 3326211) (lf 15033213024)) (node (lf 7315365933) (lf 53332287348761) (lf 3359063) (lf 7315365933)) (node (lf 101167352135846) (lf 1859683) (lf 100065222246416) (lf 101167352135846))) (node (node (lf 29139004497941) (lf 7047094345) (lf 134706483585203) (lf 16912924726)) (node (lf 56628003282983) (lf 941365585509941392) (lf 3309861) (lf 128658296356966)) (node (lf 96218677297294) (lf 1794139) (lf 3539297) (lf 96218677297294)) (node (lf 136901614297257) (lf 1941733) (lf 12214255640) (lf 136901614297257))) (node (node (lf 12550643867) (lf 129207314800843) (lf 9298262528114529304756) (lf 827459)) (node (lf 1384489) (lf 6241820755) (lf 3424567) (lf 1384489)) (node (lf 32439284424723) (lf 53332555816989) (lf 3342701) (lf 32439284424723)) (node (lf 846779546229620890) (lf 1908841) (lf 100066027552796) (lf 846779546229620890)))) (node (node (node (lf 1400987) (lf 175925618933792) (lf 129207851638955) (lf 1876003)) (node (lf 10738647182) (lf 12322848423588720623630) (lf 1139544861982818492) (lf 126458199326806)) (node (lf 129205167038635) (lf 12617996332616565440534) (lf 3227973) (lf 129205167038635)) (node (lf 16443154611) (lf 53332555800657) (lf 3219847) (lf 16443154611))) (node (node (lf 13892968591) (lf 56630687948871) (lf 7047094321) (lf 136351119769646)) (node (lf 417827) (lf 6510223437) (lf 3547567) (lf 133055940280416)) (node (lf 12685025453) (lf 66526426865689) (lf 3539287) (lf 12685025453)) (node (lf 1515577) (lf 106994141370980030466244642) (lf 117657408552976) (lf 1515577))) (node (node (lf 30238247673863) (lf 15638012103) (lf 134156727763122) (lf 119859250413626)) (node (lf 56628003266567) (lf 63228026200147) (lf 3309863) (lf 136355146301546)) (node (lf 401455) (lf 12765570287955624935450) (lf 3359079) (lf 401455)) (node (lf 33539064487979) (lf 1612345848116297798) (lf 14362001432) (lf 33539064487979))) (node (node (lf 1794203) (lf 1679437) (lf 66528306077753) (lf 16643981379)) (node (lf 7046897705) (lf 5973385237) (lf 3326265) (lf 7046897705)) (node (lf 102816619602099) (lf 123709890977949) (lf 3457393) (lf 102816619602099)) (node (lf 4094124077) (lf 8121032777) (lf 117658213859356) (lf 4094124077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ca374c2eb064d 0x10ba375c5c302c2 0x57c2da46ed879e 0x4d421746ef82ce) (w 0xa72378c441088e 0x1bc2379c2b9072a 0xf7a378c441079e 0xf8237ac221044e)) (q (w 0x8e237bc0bb0182 0x96c15646f984c2 0x59c2e646fb8562 0x1bfe11d83de8dfb) (w 0x157a380c6ef088d 0x165c27447038b4a 0x24416580b88e0b 0x5402d82ad013a))) (q (q (w 0x1b02383c01b003e 0x17a2384c6bb07f2 0x1694286470b868a 0x1c3e00d82ac8e1b) (w 0x129413787070849 0x1c4616582ac8e0f 0x1aea28bc4bf0a2d 0x8e2385c6db0e16)) (q (w 0x12441ec82450e0e 0x1652383c4950926 0x1c5628887138b2e 0x87a38bc27b0841) (w 0x9841aa471982ce 0xaac22a83270e37 0x124425284a30842 0xf041f6471d88e6)))) (q (q (q (w 0x1c7613d871c8e3f 0x153a390c5a509c9 0xea42ca87238b2e 0x1c9e1fc84848e4b) (w 0x12822d6c5ad0941 0x164c394c4c10b46 0x1cb60e984888e57 0x168a397c5a50a99)) (q (w 0x1cc6250854d0b4a 0x1c0c2c947338752 0xfe439383df0e6b 0x14062d285008e6f) (w 0x159239cc2c70b8d 0x1cf61f2873b897a 0x1c7239fc1030371 0x1c1e23a84730e0e))) (q (q (w 0x1c9a38bc4910e2d 0x1c34272471d8e56 0x1d0e1a285de8e83 0xd9a3a2c72b0e4e) (w 0x1cac243474784ee 0xe443a24749838e 0x115434f87470d2e 0x1a9434c87170782)) (q (w 0x129425184630e0e 0xec07947078926 0x40c1f1823b0562 0xf6c0de81b901a6) (w 0x1c5e2af806507f2 0x121c3a2c1bf0371 0x1c5c260859300ca 0x98c205471787f2))))) (q (q (q (q (w 0xfd41f682ab01da 0xf6438b86d70496 0x1c5e25186df08c6 0x98c3a5c1050815) (w 0x92c1fa83ed0556 0x1d24329474d8946 0x1b7c1fc84630e2e 0x1a843a686d70946)) (q (w 0x1c1c35e839107b2 0x1c6c1554717894a 0x17aa3a4c3270e37 0x17223a7c727068a) (w 0xb1c1568751806e 0x12b42b986f10566 0x15f41ef83bf0ab2 0x165426084bb0abe))) (q (q (w 0x8e413f874f0b26 0x115c3a4823b048a 0x11cc22484630e2e 0x1af4364867d0c46) (w 0x128c36f83f9094a 0xf64350874d0dae 0xbac1b344578e0e 0x124c22b86af0afb)) (q (w 0x1be222bc7070d42 0x1c5e15786f18516 0x8e23a4c327003a 0x1d3e122874d84e2) (w 0x1a8423983d90e92 0x15ea3a9c4570e0e 0x111c2d187558b4a 0x1b5c3abc3f90942)))) (q (q (q (w 0x98c2e483ed02ce 0x7415782b3059e 0xe443a782710472 0x115c3a982eb0d5e) (w 0x128c36f847307b2 0x1c1c35084a50d7a 0x1d3e00e82ae88af 0x92c19387490e35)) (q (w 0x1a8422b83c308aa 0x129425183d90e0e 0x53431d445788e6 0x194c1f980d301de) (w 0x121436b81c707ee 0x13942ca87270912 0x15342a784c10976 0x139605881670752))) (q (q (w 0x1c1e16582cf0471 0xa415984e50b92 0x118c1ec82b10556 0x34409580c289cb) (w 0x6ec25a80ed09ae 0xffc11686530a46 0x3fc0df81c7039a 0x121416e805d0dae)) (q (w 0xc5c18e87270912 0x130425d85370b2a 0x2c41d4854d0a9e 0x8e413f82cb0b92) (w 0x118c1ec82b304b6 0xcd4364867d0c46 0x8e213fc23b0726 0x1b5c01382470532)))))) (q (q (q (q (q (w 0x16542628727008e 0x153c2a884bb097a 0xf6405881670752 0xe4c19a875108c6) (w 0x74c2f542998052 0xa641638750896b 0x1abc272827f055a 0x11cc249849106ce)) (q (w 0x128c36f833508ea 0x115c25286bd0726 0x164c25a848884ff 0x91c3a6429988c6) (w 0xefc39b84b58dae 0x8b428d84ad0ab2 0x118c1ec82c3057e 0x1b2433e86230892))) (q (q (w 0x1c9c25a44c58476 0xea42a784bb0b2a 0x14dc18b82dd098a 0x118c1ec82990982) (w 0x128c36f833508e6 0x115c25286bd0726 0x27214cc23b04fe 0xa6405184b58042)) (q (w 0x9fc15482790d5e 0x172405887328533 0xabc11c82b3059e 0xa641ec801d04e2) (w 0x1b7c19a847304fe 0x129435e83930946 0x1fc1b6427f88ae 0xbb4154c2790533)))) (q (q (q (w 0xc44239849304fe 0x1bec128427f88ae 0x6c1e084c58562 0x139613d84250842) (w 0x134c2cac5910ae9 0x147a311c0c3085e 0x10be116842f0b2a 0x522263c555098d)) (q (w 0xce42f1459581ba 0xc44272827e8ca7 0x87a13fc49108ae 0x8ec158445782be) (w 0xe441c9869689cb 0x1a641cb86a88e37 0x1c5c158471b8e36 0xac400c836c8e2f))) (q (q (w 0xfcc08581b68e93 0xfe4380474d81da 0x1d4608a814a8e03 0xea4241c483088d) (w 0x14342a6857b043e 0x1a5c12586ac8ea7 0x1d6e05b809e8eb3 0x6aa3aec0650141)) (q (w 0x68c23c475f838e 0x96c130832a8347 0x1d563aa855e8ec3 0x66c0c347638882) (w 0x1d9e280850c8ecb 0xfba378c3030de1 0x12942f8476981de 0x1db6020809c8ed7))))) (q (q (q (q (w 0x14543b7c5550aa5 0x14c62c085308ee3 0x13b4299c5550a65 0x12ee25d84f68ee7) (w 0x15342a1c5a50a85 0x1dde2d085028eeb 0x30c264857909a9 0x12e4292405980b2)) (q (w 0x8e2264c4d9045a 0x92c1554779859a 0x1de61bd87788ef7 0xdb23bec5a90941) (w 0x1a123bfc38304da 0x1a5a3c0c6310082 0x1a123c1c3990736 0x12f42754785807a))) (q (q (w 0x1e1e289814d09d7 0x1a0a3c4c03d0d0d 0x1e2e3c48393007a 0x1e361ca839b0d31) (w 0xe4c319478b8f16 0xb2411c478f8c5e 0x1ae41c886aa8f23 0x1e562d284f28f27)) (q (w 0x1e660d787978a1a 0x14da3cdc5970a71 0x16042d5479d8b4a 0x13be25f84ee8f3f) (w 0x1a923d0c79b0a5d 0x6f23d1c649038e 0xe0c11c47a581de 0x1e9e3ce854c8707)))) (q (q (q (w 0x19343d4c1c70d81 0x13f42cf84d08f57 0xf404e44fd8186 0x54a3d7c07d0f5b) (w 0x1a7406847b18082 0x1ed628d822c8f67 0x13623dbc6d501a1 0xdb225cc0c30972)) (q (w 0xec04e44d984f2 0x1eee1ec845c8f73 0xc9415847bd87a6 0x7c0f847bf86de) (w 0x6c0fc47c183e6 0x1f1603e809d0f87 0x2823e3c7710439 0xe4c32e47c98102))) (q (q (w 0x48431947cb8cc2 0x1f3e01d80a08f9b 0x17723e8c0410141 0xf0421147d3872a) (w 0x14b62d2852c8fab 0x16842a247d78a9a 0x13de38284f68a8b 0x1c16157801d0555)) (q (w 0x55a3ecc27906cd 0x1f7601187db81de 0xfc15782ad04a2 0x1b6417086ac8fbf) (w 0x1f8e10086108fc3 0x128410e870d0b45 0x199c10086088e1b 0x1f9e1fc83e28fcb))))))) (q (q (q (q (q (q (w 0x7523aac755088d 0x116a27ec6cf09fa 0x54a3f4c3d307b2 0x1fb601f87eb8242) (w 0x18fa3f7c4bd0afd 0x10da3f8c62f066a 0xb623f9c3d70526 0x15a23fac231046a)) (q (w 0x57410f45698b4a 0x5743c3821e8fef 0x161e2cb85868f0f 0x17022c4c4bf0b11) (w 0x1e0401b80dd0f0e 0xa41ca83910d0a 0x1e1e06e87868f03 0x1fe60cd81a103e5))) (q (q (w 0x79a3fdc50d0435 0x1ffe10d87fd8ece 0x1aa2400c0af0bbd 0x12aa401c6870732) (w 0xc26788058b3a 0x44608888078186 0x1612404c4650911 0x74c2f145858b42)) (q (w 0x52c3a0821c9017 0x12b42558002901b 0x12b63bb85608957 0x17ba2b0c1d30bbd) (w 0x7a2407c1c5038e 0x45431f47678ece 0x71c31448118cd6 0x1afc1ca86909027)))) (q (q (q (w 0x19341ca8646902b 0x1b041ca8692902f 0x1a541ca86c29033 0xe441ca86849037) (w 0x3740d748039006 0x207e0bc81ea903b 0xf9225fc4bf0a11 0xf4c1e2450981ba)) (q (w 0x208625e84f8878b 0x5c40bc81f90cc1 0x7c01084269047 0x6c00e8426904b) (w 0x1a1c1c98682904f 0x1e3438d82771053 0x20b61fc848a9057 0x144a417c3850171))) (q (q (w 0x8043ff44bd897a 0x12f625e857e8fff 0x114a418c1790ffd 0xe041c1483382f2) (w 0xdba41ac3670707 0x1e34414483780fe 0x20e63cb81ac9053 0x16042b7483b8436)) (q (w 0x4ec09f81528adf 0x4060808152907b 0x207a410c8210ac9 0x15aa256c3e5095a) (w 0x12fc0f2456b8b42 0x210601e8816907f 0x210e32d83950cc1 0xa6c3c483910f09))))) (q (q (q (q (w 0xe4433047859006 0xe4435648458cbe 0xe4435748478d76 0xe5434648498d7a) (w 0x7243e9484b8d76 0x178a3e9c8190f52 0xde43bc484d80c2 0x213e3ce857a8ef3)) (q (w 0xca4122834b0471 0x9741274851865a 0xdba429c32d0652 0x165c2b1485585d6) (w 0x1cfe39f80f290af 0xdb242cc24b0561 0x64156485b86f6 0x217e1bd823890bb))) (q (q (w 0x272430c37b06cd 0x8e2431c153003e 0x10415648658616 0x13ec2c4845290cf) (w 0xca22c4c1b10772 0xa341b5486984ba 0x21b6065816e90d7 0x8e2378c6f10655)) (q (w 0x76a437c34b069e 0xde442f41db818a 0x21c61d8809c90bf 0x272152c2a5064d) (w 0x1e542bd48738766 0x21de01082ac90eb 0x4940ab487990e2 0x1e46166879090f7)))) (q (q (q (w 0x3ca43ec0410561 0x1cfc0de487f8206 0xc402851a8e7f 0x5dc403451b845a) (w 0x1d541f0417382e6 0x1aca0bbc3f901ba 0x2723aac6930732 0xe642f04805805e)) (q (w 0x6140de48078bba 0x1a141cb86829103 0x6140fc47838f06 0x132626480c29107) (w 0x22162df839b0b79 0x221e316839b0c5d 0x5e436c80dd0c79 0x130427981ad035e))) (q (q (w 0x18c2260c21f0a1a 0x272444c62f072e 0x84a445c02f016e 0xf0a446c49d034a) (w 0xe5435e43c387a6 0xe54319488f8d1e 0x1f1c1d248918c5a 0x224e16383a88f8f)) (q (w 0x160a44ac03d013d 0xbac19445838aaa 0x2266187845a912f 0xcb23fec7fd0439) (w 0x1e5c10f486990d2 0x54c3774797835a 0x21ac1b7489b82b2 0x22760c2846090d7)))))) (q (q (q (q (q (w 0x169a44fc7310749 0x9a428d48a18a8a 0x98c12d83f29147 0xdac0108366914b) (w 0x22a604081f2914f 0x22ae18e87a70751 0xb7617182dd0a35 0xfe41a287250915)) (q (w 0x146e25186c085c7 0x92c19647258d86 0x4060808156915b 0x2172457c4a50425) (w 0x1dd41d2485d8042 0x74c245477586ba 0xdc15748b18baa 0x22d6395848a9167))) (q (q (w 0x154a45bc3f903a6 0x224c38085538b06 0x160e2da82c70162 0x1172380c26d0e21) (w 0x9e41564711830a 0x22ee237840a9173 0x22f61d487d70539 0x1c8e29c87230749)) (q (w 0x227a45fc2b90881 0x49c44148c186ee 0x231615b83a89187 0x16942a682b90751) (w 0x1282463c4a10b46 0xd142ea45a78b4e 0x232e2a984409193 0x1752292c5250459)))) (q (q (q (w 0x2bc2ea406980d2 0x233e19c85d4919b 0x128c21b80c50811 0x117c19481b3091e) (w 0x234611a846f069a 0xb8a469c3b7084d 0x28c15985d503a6 0xf4032809f055a)) (q (w 0x1592171c6390722 0xfe41ef84a10f3e 0x18dc03288508acb 0x1e7c17186328f3f) (w 0x8d431b88d10c7e 0x31c204848e85c7 0x123a3cfc1870eca 0x10dc062840903b2))) (q (q (w 0x117c3cf81830946 0x1e7e11a846f069a 0x10dc39b813d11a5 0x204c24347378c6e) (w 0xf7c2af85a50b26 0xfe409e8427076e 0x11cc193823b086e 0x8d431b8463061a)) (q (w 0x1cd4245455f8c72 0x1cd631c83f907be 0x282279c72f09e5 0x8ec39a472f807a) (w 0xac2468c1c9065a 0x234419188d3807a 0xedc314832f0baa 0x1282468c55f08b6))))) (q (q (q (q (w 0x23562c085ab8b56 0x1cd22b2c5650c71 0x8ec31485d50392 0xedc46888c9064e) (w 0x1e7c31f855f08b6 0x72631882e30c6e 0xfe4314c76307bd 0xf415682b30e6b)) (q (w 0x18cc43783270476 0x157c22d83b70392 0x18dc171879f0c7e 0x18c431c82350852) (w 0x129c01982d88393 0x94415582b1046a 0x110446a857e85c7 0xb8c31f83f90abf))) (q (q (w 0x222412882ab0566 0x72631c84290392 0x17541cc80af118d 0xc9c197886f0c66) (w 0x1902171c2350c6e 0xcdc2ea47638946 0x14f62aa853c8f3f 0x8d423184730e6d)) (q (w 0x116c1db85648e6f 0x18fc11f83990e6e 0x93c171862f0ec6 0x18e431881c90c5a) (w 0x18bc3b1863f119e 0x724316824f05c6 0x12fc2d741c98c62 0x1902171c4a103d6)))) (q (q (q (w 0x7260e483670702 0xe06193827b049d 0x190239bc27b0c59 0x72420d845b08e6) (w 0x106e051809c8393 0x16bc27dc51909f5 0x272468c4a1035a 0x2bc44f48d5803a)) (q (w 0x23663cf862e91af 0xe8a46dc4a30fe1 0x3c246ec4410aa6 0xf0445d83ef036a) (w 0x237c062843691bf 0xc3431b82350652 0xf0422d847308c2 0x9ec12648df8392))) (q (q (w 0x22ec470c42707da 0x10dc1e080c5027a 0x11cc31b823511be 0x7260e483c108b6) (w 0x16d245dc24f064d 0x1140518159009e 0xcc2da40458052 0x94612882aa809f)) (q (w 0x169a46fc03d0559 0x10c432048e38b42 0x724472c2390863 0xae422241c98c6e) (w 0x23a631b88e491cf 0xfbc0768127030d 0x1104427831691d7 0xea2427c2b9047e)))))))) (q (q (q (q (q (q (q (w 0x1544245831b00d2 0x15fc2c085990a76 0x18b412882b30882 0xb9c31787f1109e) (w 0x18fc1fc84310472 0xb6c21486370ec6 0x18cc1c886390392 0xfe4427873680d3)) (q (w 0x10a43b1863f0fe2 0xb9c317839105b6 0x72431b828f0472 0x1a631980690c72) (w 0xea422280450541 0x165c2a6857b0a5e 0xc5c29b85390b4a 0xb6c3cf82b90726))) (q (q (w 0xa5c128862d047e 0x8e4319828f0526 0xbac317863705d2 0x18e40e480690c62) (w 0x1752022c4a70852 0x164c458406983a6 0x93e127832a852f 0x8e4173827b04a1)) (q (w 0x14be31b84310392 0x233c18b879d052d 0xfe4297862d047e 0xba417388890c5e) (w 0x18fc21886370472 0x72416d8639008a 0x14be2528640852f 0x10a41fc82b30abd)))) (q (q (q (w 0xba41738889052e 0x72431b84310472 0x11631c80450c7e 0xfba14bc3f907bd) (w 0x60422e443181da 0x7c1b6447188e2 0x8e41478295084e 0x18c41e0853985d2)) (q (w 0x147e28f822c8abf 0x238229cc5390c61 0x1666062813d0816 0x3441f7818101e1) (w 0xf0447547378816 0x15341d1484f818e 0x14dc46f85a50566 0x4141fa823b062e))) (q (q (w 0xe4431b8737109e 0xfb21d1c3c1084e 0x23741fb88cf849a 0xe8a46ec62d0572) (w 0xb6c21488dd04f6 0x11743f8862f0722 0x23a41738599060e 0x1141e087630392)) (q (w 0x28c1d443a38c6e 0x1694159808d0a9a 0x14dc156801f002a 0xfd411d83170036) (w 0xf04213884f020a 0x14de1e0873704f6 0x8ec2c0853b062d 0x41422083f50afe))))) (q (q (q (q (w 0xae446783f70816 0xddc2fa85370c5a 0x1fc422e85990746 0xc2418383050c5e) (w 0x10a431b88e905ce 0x1141e081c905b6 0xfd21d1c3910ec6 0x157a29bc3ed0e96)) (q (w 0x18dc02281c90746 0x140e47185028747 0xb9c472453b83d2 0x7ca2afc1c90c6e) (w 0xbb40e4457f834a 0x10da2c0c55f06ae 0x160411a8599094a 0xf041d186330abe))) (q (q (w 0x14e43b180450c6e 0x1141e081c90c6e 0x1e441378250808b 0x9cc43041c98472) (w 0x14e608284088747 0x8ec2afc355064d 0x16a42cb856307be 0x9bc21083b70942)) (q (w 0x160602286370472 0x116a291c5230459 0x1c9c1ef8463076e 0x16942cb85930ac6) (w 0x158e1fc85a30b52 0x116c230819f08f1 0x18cc1c885808b2f 0x18e42b184a08b03)))) (q (q (q (w 0xd5445d45638722 0x1d8c31f83f90b02 0xd5632084a50c72 0x160a2c0c2731069) (w 0x18e413782510596 0x18b411f856284df 0x18fc31c87f104de 0x1604444862f0c62)) (q (w 0x18ca137c6370c82 0x18c41aa826f094a 0x18dc11c86410b02 0x4d4217426f8ec6) (w 0x151e2aa854686ab 0x18e22aac08306dd 0xd2c45d45638e3a 0x17522c0c891110e))) (q (q (w 0x129431987f1116e 0x1d8c31f86390c82 0x166601184208b07 0x140c0f345a38846) (w 0xc9c11d85648a07 0xedc3b1863f0b06 0x9bc320847308b6 0x122c38a821a8acb)) (q (w 0x17540fd81d3015e 0x1594197830b093e 0x11cc252863307f2 0x18fc13780450c82) (w 0x18ca2b2c6390ec6 0x22241c9874706f2 0x21cc15645838c5e 0xe04212801f0036)))))) (q (q (q (q (q (w 0xe062c085830696 0xe443188277106d 0x15942c083810c66 0xd72137c26f008a) (w 0x1d1a1c0c4a11142 0x8fc14e456586f2 0x160e11f86f28b03 0xc9a2d2c3f70909)) (q (w 0xf042cc45a98496 0x9be022826f0faa 0xa822ccc019013d 0x71410f47278476) (w 0x11de1ec84768e6f 0x11e20d1c3d90345 0xf5c21a447987b2 0x10261ea8408886b))) (q (q (w 0x10da205c3d50815 0x2f408b443787ae 0x11a61e88468822f 0x11aa201c3cd0805) (w 0x2ec071446b87a2 0x39e05d80e681c7 0x90a072c0bb01c9 0x88412042438442)) (q (w 0xef606083bc8483 0xefa1ddc0c10775 0xec43d40c18182 0x13f631284fc877f) (w 0x4423a5c03d10f1 0xe4c4554111817a 0x213e11188a2906b 0xb72430c3951179)))) (q (q (q (w 0xe443ba42dd844a 0x12ce25980028eeb 0xa25bc4b70005 0x12c400144af895e) (w 0x12c626780c28007 0x30a267c4d10185 0x135406144d189a6 0x30e26b80c289a7)) (q (w 0x8b20ccc4f10331 0x148411644d58a3a 0x12862d784a0845b 0x13320ccc5a10331) (w 0x16742ac44cd8a32 0x13c62ce852689af 0x12ba26dc59d09b5 0x167c26744af8b3e))) (q (q (w 0x13562cf84d4899f 0x147a268c59109a1 0x15e400145198b22 0x134e2bc84d28007) (w 0x14aa116c5790459 0x152c259451d8a96 0x147e2a585228967 0x13fa270c50b09c1)) (q (w 0x142c25b44ff8a16 0xef611383bc896f 0x3021ddc2270775 0xf2c1de40c1844e) (w 0xeee1e583ba877b 0xf1a060c3cb0181 0x9ac2c043c787a6 0x1486100821a8a17))))) (q (q (q (q (w 0xdb2291c7290a19 0x13ec0d6427584ea 0x14ae18288988a4f 0x152e22e830708c1) (w 0x2322acc07d0139 0x23603a809d0026 0x122a2bcc523043d 0x164610f85818e2a)) (q (w 0xdaa2cec1710e89 0x145c10d459f85b6 0x1a6034821a8b43 0x10da2d7c05d063d) (w 0x21ce2138745827a 0x18418d48798842 0x221e46a836c90f7 0x272444c2e5114d))) (q (q (w 0x228601e889980fe 0xf445083b31171 0x21e613b88789143 0x12f610f84bd088d) (w 0x86a451c63701a1 0x23341d448ab815e 0x22f617883269173 0x165a467c8c90c7d)) (q (w 0xf0421048d58782 0x122c0ca846891bb 0x11d422e4195890a 0x1a60fd806891c3) (w 0xa72471c4550abd 0x12da472c2850506 0xdb2002c2a1000a 0x741b644b784fa)))) (q (q (q (w 0xdc417588a691d3 0x1dbc15c88b891d7 0xa241aa48b98b5a 0xd561fc8441088e) (w 0x104a476c23b0655 0x22e2477c2890506 0x159a45cc63f1192 0x1dc41d245678972)) (q (w 0x97c1f748f18436 0x6740c448f387ea 0x23de0fc88f583ea 0x60e23a818308b9) (w 0x87a03dc07b03e9 0x92445e44758a1a 0x6140db48f98462 0x23f625c858e91f7))) (q (q (w 0x22e645c852f0c65 0xdac04d82db0b5d 0x109c14a87448b5f 0x138c08b47458842) (w 0x1fc25b411789a2 0x134639883a6896f 0x221a271c2b9074d 0x3c41f748ff80f2)) (q (w 0x6ec0cd818a9203 0x1d8c45c4903837a 0xcac01487269173 0xd3411c47278142) (w 0xa4437c490586a6 0x6240f846f98616 0x6960d28476920f 0x836106820f1145))))))) (q (q (q (q (q (q (w 0x8e2031c063109d 0x16c048420f8522 0x228e0c281f2909f 0x272484c2ed08b5) (w 0xfb2485c0370166 0xdc04e490d8496 0x21ee19b887a921f 0x1d3e125874f0ef5)) (q (w 0x272488c1bf091d 0x34121491380ea 0x22f2006c31b062e 0x109a121c231048a) (w 0xe92387c27b0e1e 0x16b43b788cd1192 0x1d8e3b1863f0c66 0x22f613b885d06d9))) (q (q (w 0xb6c18b803d09c9 0x1dea272c2770e8e 0x4b420a474784f2 0x3ec061842d0886) (w 0x119c24583e10a3e 0xfe416182bf08ca 0x184c31586350ac6 0x1ca42c9857b0772)) (q (w 0x169c2b5877d10ae 0x135429445638c72 0x58c0b284b88a53 0xa361468864922b) (w 0x22c2432c0651159 0xab2458c54f0e26 0x2466019891784f6 0x246e2d484551219)))) (q (q (q (w 0x18dc11c82e704dd 0x247625a82b084df 0x1632382c2450e09 0x154c1d4491f8a3e) (w 0x15343ce84e49243 0x22f415986330752 0x22e4316876306e2 0xb3e16786ee89cb)) (q (w 0x1d3a491c30305e1 0x1ca42a683a90566 0x18bc45c862d0c66 0x22e448c862c924b) (w 0x224c2da83a90566 0x246631987290a9a 0x18cc2b184a30c7d 0x249c48c863a924f))) (q (q (w 0x1904394854d0752 0x246631e89250c66 0x18cc467c4a3119d 0x14da48cc6411232) (w 0x32492c3ed04ca 0x22ca493c7b509e2 0xc5c15985b50476 0x153429e83a91126)) (q (w 0x22e431687290b5a 0x18f448c82e10c66 0xb0c49349298c62 0x16b42a6853d0752) (w 0x22e431586350e52 0x24643cf8928924f 0x64158479f8c66 0xdc413b87489233))))) (q (q (q (q (w 0x22e4316824b0ec6 0x9b448c877e8e93 0x1d3c13188890472 0x92c3a483c7121a) (w 0x1e7c3b183710c6e 0x9b645c862d0c82 0x1e7c31988db09c9 0x1396136862f0c82)) (q (w 0x1f623a4c20103d1 0x1e7c3b1837105b6 0x1692444c8b90c5a 0x8ec49383ed08ca) (w 0x14f41d48317050a 0x1ca42d6854d0b26 0x18cc44484a30c7e 0x18bc1ed86410ec6))) (q (q (w 0x18f427283c704da 0x1904319826d11b6 0xea421488ca84db 0x22f413b82b30842) (w 0x18ec2b1873289cb 0x128c31f83f909ca 0xdc431988b90c5a 0xf14320879f0ec6)) (q (w 0x9b631e826d0c72 0x9b431988cf0c81 0xa4c147877a84db 0x11643a6820d093e) (w 0x8bc11a85370abe 0x83612584a30c6e 0x10a411c82cf0889 0x1a4432849f05ce)))) (q (q (q (w 0x155c2a885170fde 0x8343a782b30752 0xddc2fa83710c6e 0x18fc31987630c62) (w 0x22e4316826d0946 0x238c29b40698c82 0x984131891a841b 0x1a4239820d0e9e)) (q (w 0x9b412584a30c6e 0x1a645c862d0c82 0xea4245843f043d 0x1ca43b787130a1a) (w 0x204c106c5ad0efa 0x128c31f863300d2 0x18fc31988c90c82 0x2372034c6410946))) (q (q (w 0x2424118804504f6 0x11620683c104fe 0xef40ca84390825 0x1ed428f84d70b1a) (w 0x1c4c2b583a90586 0x1df42d383590ede 0x11431d89270b5a 0xf6c034862f0fe2)) (q (w 0x22e4316862b0c6a 0xdcc1ba826d0892 0x18fc31987630c62 0x652022c6410946) (w 0xb0c28f858d0e56 0x18ac31a88b10752 0xdcc1ba826d0892 0xfe431987630c62)))))) (q (q (q (q (q (w 0x128c31f80450c72 0x65c24340698c82 0x59425c81cd0436 0x1c4c286875302c6) (w 0xd04292877d0e52 0xfe41b98375073e 0x18fc022863900d2 0x18ac31a86310946)) (q (w 0x19043b186330c26 0x9b44758762808b 0x21743bf4069808a 0x1cc4449804e859f) (w 0xb3c11c8247055e 0x11432086330c6e 0x1f62027c8b90c5a 0x1d8c1b8804f05d2))) (q (q (w 0x22e4316804504da 0x13c1598732809f 0x190431988db0c66 0x154c223404f80d2) (w 0x1bbc123c2c71126 0x9e437d42cf8b6a 0xba401987010472 0xfe416787d90c6e)) (q (w 0xdc431984a30c7e 0x114320826d0ec6 0x13c31c88b90c5a 0x116319806911b2) (w 0x112027c2e10635 0xc5a022c633119a 0x14bc022406985c2 0x9b60878414808b)))) (q (q (q (w 0x14da167c06f06b9 0x32c21b43598782 0x2e21cfc49108f2 0x2bc2eb44138096) (w 0x17dc460864a8873 0x191a239c07500fe 0xdc41b68279118e 0x224a248c89f08e6)) (q (w 0x139601785b70e62 0x224c2fb80b30b6d 0x1ca444f854d06ee 0x124432584e5013a) (w 0x1efc050447388e6 0x192c324807f04f2 0x210440b83910726 0x7d2239c473073a))) (q (q (w 0x14402c44918242 0x4cc03582ff0326 0x224043835d01fa 0x13342a1821b043a) (w 0x8042ab854d0a2e 0x1661a285d680a3 0x52a035c2b90c8d 0x1ca43a94087821e)) (q (w 0x4ce100870c8113 0x195a0c9c1d30ca9 0x16423942ff894a 0x10e432b84a30caa) (w 0x7e202cc2ff0c9a 0x128c32b435d8246 0x11ce100821c8873 0x282266c3c1084d))))) (q (q (q (q (w 0x49c0fc44e580ce 0xd140e988f08aa7 0xe241c382388abf 0x7f40e5821a870f) (w 0xe260ce81f88397 0x193c068456383ea 0x16960e884b88b1b 0x116a2dac3770ee9)) (q (w 0x7d2186c30d0606 0xf0418646138416 0x18d618182ec861b 0x18ee08080f502ad) (w 0x3ac1f7463d824a 0x1cae05a809c8e03 0x652398c041055d 0xe40aa4195923e))) (q (q (w 0x16461fc85908ec7 0xf04439477582be 0x3ac0a8477f91ba 0x1f661c1836a8f3f) (w 0xc2e11c830b06d5 0xac437c801906d1 0xb62155c2790556 0xa4c38743698522)) (q (w 0x1c3e41083e48df3 0xc2a3f8c4ef0295 0xcb4194825d10d6 0x1d9e3b3821c8617) (w 0x1fc40148138402 0x20ee0e2883a9043 0x4fc420c19d0425 0x180c100883a90cb)))) (q (q (q (w 0x205c04e80a300ba 0x208405085e300ca 0x1c62439c8290076 0x6b4444c7950a1a) (w 0x21cc05985c3038a 0x205c04e80a300ba 0x208405085e300ca 0x206a439c8290076)) (q (w 0xbac22f836b0926 0x21cc0b881790d7e 0x2844018065102e 0x124e414803b1042) (w 0x7ec439c1711075 0x1f34458c1f503f2 0x205c2f184930cc2 0x27402e80650146))) (q (q (w 0x51c41488210142 0x1f340fc44938076 0x28c0a3883b02e2 0x20405085e300ba) (w 0x7e241dc03b0cc2 0x1643e68157036a 0x51c04080a11076 0x7e241dc6610076)) (q (w 0x19343e685e310e6 0x51c02e809300ca 0x1f405048738146 0x20ec38d88731173) (w 0x198241dc6610076 0x1f340fa48739172 0xec0a388730126 0x7143cb47cd8cc2))))))))) (q (q (q (q (q (q (q (q (w 0x20ec0fd87cc8f2f 0x20ee3cc821e8f9b 0x1f342acc5590cc1 0xc1410747cd8076) (w 0x83e12d836f06da 0x1fc439c87d10ce 0x22e624986b904f2 0x118422d819f030d)) (q (w 0x230603f80a0917b 0x54a464c01f0c75 0x2174209c01f0826 0xec24980a1013e) (w 0x233600f81569197 0xec05080751195 0x5e423086be9197 0x14343ca81ad02e2))) (q (q (w 0xc941e181c5043e 0x27443e80a30496 0xefc0ac801f0046 0x178c02e815502ae) (w 0x22e438d80650c9a 0xec24987cd1196 0x71444481ae919f 0x27448580a30b86)) (q (w 0x19342f1805d00ea 0x232c45c871b00ca 0x233c069803b0926 0x1e663cc821a9113) (w 0x28c46cc201038a 0x19432685e300ba 0x233c069871b1196 0x1f3445c88890c06)))) (q (q (q (w 0x21f4125863a8f9b 0x222604e8021003e 0x1c6c46580650f9a 0x124e01d84931172) (w 0xec3e6c8991005 0x116c0cf84609173 0x61c23048cb85d6 0x23da465c2eb1196)) (q (w 0x1e5c2ee48cf8242 0x56400f80a100ba 0x124c1ca815502ae 0x5e401d88b90146) (w 0x20446748db902a 0x124c1ca88db0cb6 0x55a46dc1a91006 0x236c42a801d0046))) (q (q (w 0xe4c1ca86831006 0x23642fe48db8926 0x54a471c0a30166 0x8c286821f02b2) (w 0xe140d7836d0f2a 0x22e405180b9038a 0x177402e88db01a6 0xe54410803b0142)) (q (w 0x238c34a88030926 0x28402e85dd0cb6 0x208446d80d30076 0x236e24983951172) (w 0x177446d81211161 0x208401d80a100ba 0x22e40518493072a 0x236e01d875c9173))))) (q (q (q (q (w 0x1a0c45c88171042 0x22e62498393072a 0x21ca471c0ef0375 0x19434e887384f2) (w 0x10405084930726 0x203c3cc48eb9172 0x284192836e8f33 0x19c13c887d0082)) (q (w 0x23ac45c80410142 0x8405048eb80fe 0x104a478c8b90082 0x284478886700ea) (w 0x104e45c8041013e 0xab412580230c75 0x118435848f1855e 0x1743cb817102f2))) (q (q (w 0x48432f864b0bc2 0x21f419281250786 0x104032863b0046 0x23ac34b84131172) (w 0x28c24983930722 0x71441d490982b2 0x8c0ab80d31233 0x564484824b10fa)) (q (w 0x192c2f0805d0082 0xe4c34b841300ca 0x22e4249839111d6 0x1c3c0d849098146) (w 0x1ac40bc870f8772 0xf0c063818708c2 0x1d64125832501ea 0x8c357887d0476)))) (q (q (q (w 0x54c32f80d3024a 0x10448487ed02aa 0x104c032864b00ba 0xe4447583930d2e) (w 0x19444488b90926 0x10447586970826 0x124c1c983911172 0x104e01e891c81eb)) (q (w 0x124e38d88030496 0xfb41fa810501e1 0x21f60e285e08fdb 0x1802444c0af0bc1) (w 0x178403a865f11b2 0x27c04e805d00fa 0x27a3c0c8890f02 0x21f43c048898f0a))) (q (q (w 0x3d431886a901ba 0x22223c0c493108e 0x192a43ec71b00ca 0x23623c0c87d0f02) (w 0x1d406e8603014a 0x17403285e30c9a 0x1e1404f809d0ab2 0x1e041c886330e36)) (q (w 0x124e249884701ea 0x156610080a70439 0x2723c0c0ab0e31 0x124c03f829b0f12) (w 0xc240d3805a8f0b 0x20544118796834f 0x170c42a815d0156 0x178c017801d0036)))))) (q (q (q (q (q (w 0x26c02e8065102e 0x1e1441487cd1042 0x1e1607a86330926 0x196a14ac295086d) (w 0x1f360b8817903f2 0x1e5a411c8210135 0x2b440a87cd02ba 0x7400d85bd10aa)) (q (w 0x19402c85dd005e 0x18b4410882300ba 0xe4c24980f50d06 0xfd2056c785072a) (w 0xe142ff47858496 0x45440686a70402 0xdbc1b582770d42 0xf405647cd82ba))) (q (q (w 0xac410782ac815b 0x2b444c8492841f 0x124e1248238815b 0x12b2411c24b0fd9) (w 0x12b606e81150772 0x18c425684270d5d 0x6e2256c0f50722 0x3cc06381030316)) (q (w 0x12b4325887d9206 0x8ec3ac824b078a 0x7c03683110562 0x1f41c8865f0042) (w 0x3d4056809300fe 0x57c0a444ad8892 0x18c428284eb1113 0x4543a4839101ea)))) (q (q (q (w 0xe44318806d0d5e 0xd34359450581ea 0x18a417383f90652 0xedc21482930472) (w 0x1414149c427084a 0x1d8411d875901ba 0xc4442e82b10566 0x18c4010801f0f26)) (q (w 0xe4432f80750c02 0x3d4056809300fe 0xacc149462980fa 0x6fc3ff42938ec2) (w 0x34c0de81bb02e2 0x8ec3ac82930a0a 0xc44051885d0562 0x8400f879300da))) (q (q (w 0x1f432f80750c02 0x24c03f86290c96 0x12b43588391015a 0x11ca149c07f0722) (w 0x7ac280850d02be 0x1b4051873f02e2 0x4541ed80750c06 0x1f414986610c66)) (q (w 0x11ce07a80ad0126 0x12b607a815f0c65 0x1b043d48709090d 0x1b0c22e846308da) (w 0x7ac0b8881f0d7e 0x139c27487770e26 0x11cc32680dd0292 0x1b420681150786))))) (q (q (q (q (w 0x3d403e86610c66 0x7ae1ed8293095a 0xedc21487350e49 0xacc11d8427084a) (w 0x7ac35e885d0562 0x211c1498021003e 0x7ae03f802110b2 0x902149c4290849)) (q (w 0x2e2236c2210a52 0x57c48c4085810a 0x7ac3ae805888e7 0x5de0b0817689d3) (w 0x14160f582790f7d 0x11ca294c4ef0291 0x374056805d0146 0xe442f0447389d2))) (q (q (w 0xe4431844e98bc6 0x13a423986298c66 0x6aa239c0f50a0a 0x11cc050450582f2) (w 0x2434363447383d6 0x2162318c3d307aa 0x71426046b184f2 0xc942aa866702be)) (q (w 0x194402e80a30562 0x9e442a85e90c72 0x28407a875d0d62 0x13060f580ad08e6) (w 0x1cda358c0a31161 0x15c428b873582be 0x1ac442281150832 0x17427482670146)))) (q (q (q (w 0x21241db8023015a 0x7ac3ae87ed04f6 0x211c42c80f50496 0x192a274c4730982) (w 0x18a2325c64d0722 0x1bc4456462981ea 0xabc325862909d2 0x1304423824b10b2)) (q (w 0x7ac3ae84730c62 0x11ce3a0814883d7 0x130634583950d71 0x13a6132825f0655) (w 0x282314c4a30d29 0x1ba2325c1eb1042 0x122411c832f0492 0x5c422f8463061e))) (q (q (w 0x130440c87d3035a 0xdac032881700ba 0x24c0f5880310d6 0x123a378c0ad0c96) (w 0x8e4187845f0eca 0x241437483e70492 0x15b427d87130de2 0xedc1e184190ae2)) (q (w 0xdac03284c11196 0x4540ee826710d6 0x9f444780f51122 0x192c056809306de) (w 0x178a187c1eb1006 0x206a2b6c5dd072a 0x200c12485718fb2 0xc9c32580ad0126))))))) (q (q (q (q (q (q (w 0x1bc60f584c1120a 0x1bc442580dd0e1d 0x224448283270476 0x5e402e84c101ea) (w 0x192c0328817102a 0x15c440146f183d6 0x9243f645718982 0x10641dc884b0ae2)) (q (w 0x1f4c0d684f90ade 0x20541e381790de2 0x3d44488115061e 0x21ac032881700ba) (w 0xdbc13e888f04ce 0x200c32580ad0126 0x1ac4421430f83d6 0x200c1b78023061e))) (q (q (w 0x205c056809300ba 0x7ac325856d00ca 0x13e606e8588861f 0xf1c27c87ed1095) (w 0x7d409384f9911e 0x22440b88189033a 0x2b4049805d01ea 0xc9416d8065102e)) (q (w 0xc3c17588150c96 0x1fea0c4c1eb1006 0x7ec05680a30f2a 0x81420380d08adb) (w 0x34c1f8881b0706 0x200c3e9856d035e 0x12740d244078982 0x15b440e884a834b)))) (q (q (q (w 0x3d444887d3080e 0x684204848e880f 0x101c3f68213018e 0x69424d838f045e) (w 0x4741e3836d0116 0x7e40f981270046 0x24c02e80f50312 0xc840328817015a)) (q (w 0xbac172864b064a 0x6260f58803061e 0x22441b6827d09f1 0x2b4049805d01ea) (w 0x210c0bc832505b6 0xc3c17588150312 0x192c03288171006 0x51401241a583d6))) (q (q (w 0xee44474145827a 0x125c3f684211096 0x161422983b71036 0x3d43e981ad09ea) (w 0x5e419282db00ba 0xbac40a81891086 0xd8c3258065102e 0x7ac401830f034a)) (q (w 0x624251881a8313 0xcbc476418983d6 0xbc417881a834b 0x200c056809506da) (w 0x203204ac189003a 0x7cc0f5c10f03f6 0xf404a430f83f2 0x3d43c740958312))))) (q (q (q (q (w 0xa4c22240f5812a 0x63e0c784c88313 0x1f3424f81a70121 0x1e41c28429004e) (w 0x131c2ff8417008e 0x13b40fd82010ad6 0x4540a5880d09ce 0x28c13382770d42)) (q (w 0x1e41c2836c804f 0x1fbc0c486a0808f 0x2034289810f022a 0x11c2ff82010ab2) (w 0x28c3e586a7004e 0x25438d8829015a 0xb1c07a81610726 0xdb437d8382804f))) (q (q (w 0x1c6c040869d1052 0x1c6c4148279012a 0x2042724189812a 0x9c0c486a6834f) (w 0x20a401e8393012a 0xacc2224027812a 0x20ac21282ad0852 0x43c08a87ef0d42)) (q (w 0x80410e880d0a26 0x25441480ad0146 0x7e20c4c0f502be 0x14340b88721010e) (w 0x21e0af87350f2e 0xc141778185061d 0x192413c855506da 0x204050805d010e)))) (q (q (q (w 0x17fc0af81890cba 0x16fc01b80b30bbe 0x20a405680a3004e 0xe4c07a80950e36) (w 0x21e13c820e804f 0x1554177830506d9 0x1c6a149c2790313 0x20a2187c09500fe)) (q (w 0xa4187871b010e 0x2541c9869d004e 0x1cc0218084804f 0xc26184cb005a) (w 0x7940038055095e 0x1c92001c14903d2 0x2b4051821f03a6 0x1cb2016c027095a))) (q (q (w 0x127c39284630672 0x15a438984170852 0x454016850d0a22 0x178c13382770d7a) (w 0x180c3618385008e 0x3d438d88290402 0x7ec04a80270d32 0x1e34001814a805b)) (q (w 0x3d404a871b06ae 0x1404390861d0cea 0x9c256821d0a1a 0xe01680ad0146) (w 0x1114159878b0559 0x1af441584250852 0x1fbc001810f022a 0x2b4051821d0a26)))))) (q (q (q (q (q (w 0x12b407a80951052 0x20a2001c02d004e 0xc3e5808109b2 0x282016c0950e36) (w 0x43c01481f9036a 0x10e0698149029a 0x9e42aa830505dd 0x872023c1b7030a)) (q (w 0x1c8428680ad0146 0x20a401680470086 0xc3e5871b0102 0x3d401384ad012a) (w 0x6d43c480a08087 0x11c02181fb03e6 0x9c414878d005a 0x1c6c00187cb0102))) (q (q (w 0x1e2c050402d812a 0x25438d80810366 0x203401480868087 0x7cc0fc81fb021e) (w 0x2b4051802d0086 0x12b435c80f51052 0xc3e58081004e 0x1e22016c0950e36)) (q (w 0x9e01380950f1a 0x1f2c013802d034d 0xe04a871b0006 0xa013c0dd0d75) (w 0x129435a402d894a 0x1642021c3970006 0x109a023c1d30672 0xa8202ac423051e)))) (q (q (q (w 0xae42de4073847e 0x25615e8446810b 0x216a013c0270c99 0xae414f40ad84e6) (w 0x984131848e81eb 0x6ce41f84a0834f 0x7e20f4c6cd01a1 0x640a942738102)) (q (w 0xc3e03e81f4851f 0x68a1abc28f03e9 0x9320d1c45d0a96 0xf041fa436391e6) (w 0x101e1e083ee8707 0x108a24dc209120d 0x20f40fa44ad8866 0xddc30841198232))) (q (q (w 0x130603e8660895f 0x130e30783450ba1 0x131e33083770bf1 0xa721dec55d0779) (w 0x1f43ae44cb84d6 0x139604081f489b3 0x139e032801b0141 0x7d2257c4af0d69)) (q (w 0x13b603e809d0036 0x215227ac723009d 0x8140f844f9803a 0x15a609184268aab) (w 0x54a2b6c4af0d85 0x8e22b8c1210062 0xa3a169c2d305aa 0x7c60f881f9027e))))) (q (q (q (q (w 0x57c16ac3f90885 0xc5c3d0829c8b13 0xe7400188d68b23 0x99412e871e8b7b) (w 0x192e076818684bb 0x1ac627d80d30ebd 0x532378c40b1201 0x68c0dc470f8ee6)) (q (w 0x1c8e0dd81868e37 0x1c9605781c50af1 0x1cb61dc873d0b55 0x1cde33583390bb1) (w 0x194a39ec2630815 0xcdc3604653866a 0x1a623a0c6530bde 0x1d0435287438e86))) (q (q (w 0x1d6613586e08e93 0x1d962ee83370d05 0x1dde193825f1175 0x6da3c4c01b02a1) (w 0xfc478478b8316 0x1e263c481548f1b 0x20d23c7c03b0fd5 0xc8431a4793847e)) (q (w 0x14e61ea85388c6b 0x1d2a329c6530e85 0xe5c0274743875a 0x142e1cc850a809f) (w 0x16422cbc7e90b2d 0xe4c43d45918736 0x1a61cb80688e97 0x3d2121c3530485)))) (q (q (q (w 0xe5427140f5872a 0x138e057855e872f 0x1422afc39b0e51 0x4f421a405180de) (w 0xaec01582a0886b 0x11721c9c393047e 0xdaa23cc54b08f2 0x93438f47a186e2)) (q (w 0x1efe09b84c88f53 0x83a3e5c3b907c1 0x10ac26447cd84ee 0x3c07147d3885a) (w 0x1a5411f86dc8fb3 0x1fee01184c48fd7 0x102a147c01f051d 0x1e4a3ffc3ef11e6))) (q (q (w 0xfe437348038572 0xec489480d8dba 0x205e01d8862902b 0x100a26ec4dd01c5) (w 0x3cc0dd44038ace 0x170c15e86868acf 0x206e01a875a9033 0x20762118055086d)) (q (w 0xfd240fc6d101a1 0x9ec262436386c6 0x1aa402786989043 0x1e4a415c6bf1053) (w 0x6140d147938576 0x20be19f846c8347 0x34241ac3d301a1 0xc1c23b483f82fe)))))))) (q (q (q (q (q (q (q (w 0x210e1fc848688ef 0x1492422c2eb08b5 0xce40274847922a 0x20740a084229093) (w 0x216e08487fe9097 0x1e82431c0ef036d 0x8c156487b85b6 0x5e40d6488f8036)) (q (w 0x22b610281f29123 0xa2bfc57f0e21 0xdf42f848b18e86 0xeb61d680029173) (w 0x22c400188b9100d 0x235e2f380d09173 0x191a46cc68b01a1 0x1aa2323c68d01ba))) (q (q (w 0x342475c68704d6 0x1b1c06848ed8d72 0x52c3b9829e91e3 0x24261338416920f) (w 0x1b6a294c5290941 0xc2a48dc65501ba 0x994374430b85d6 0x984374426584be)) (q (w 0x9e43bb426184b6 0xa3429586e907ce 0x21ac42a82650472 0x122a132c2eb06d6) (w 0x47c25643e79016 0x68c2468710823f 0x12360af821c8347 0x1cd2256c1c70af1)))) (q (q (q (w 0x76a2bcc1c51072 0x108435041db8196 0x99c1db8429081e 0x177c0e988aa881f) (w 0x122c38a82188eef 0x12943a447158ac2 0x1a941fc87150d4e 0xd6c16f80c08e2b)) (q (w 0x1a5c26b851906e6 0x1bb413b85730aea 0x103c09b86830842 0xb0c15f82b90852) (w 0x1fbc2a384470886 0x1a6c33885ab0b5a 0x1a6400186a1076e 0x1c5416fc6a7094a))) (q (q (w 0x1a9a207c6a507f2 0x14663948003094a 0x1a6425088010b41 0x158435384a50006) (w 0xd541d345738d4a 0xcec1a08525057e 0x15d40cb84b88aeb 0x1dbc389848b090e)) (q (w 0x16ac2d6877d0fde 0x1a9c25280030d32 0x19c42b98217042a 0x1a941fc861b0d36) (w 0x103e207816502c6 0x48c211849906ad 0xcec1a0851e8933 0x212c0a183568ae7))))) (q (q (q (q (w 0x50e0918423103a 0x54c156810f1211 0xe8424544238072 0xfe42238561043e) (w 0x16ac3f786990d4a 0x1df438984a10a2e 0xe8635384a50006 0x11a42bac9150b1d)) (q (w 0x122c243833b032e 0x10ac2b946978436 0x16ac3f784410e66 0xae421186828ae7) (w 0x30c2b982b3087a 0x16fc4008697039a 0x59c0b181650c5e 0x1c4c1d0815902be))) (q (q (w 0x12843be856f0a2e 0x186c34d86710b56 0x1a941fc840f0772 0x1a9c25286990006) (w 0x7ec05184ec8743 0x108a207c219043e 0x1a9a211c6830566 0xe861d0843d8946)) (q (w 0x1e2238ac3411189 0x108c1d3481d81de 0x3bc42d4423872e 0x87a41cc81d0ed2) (w 0x1c073485b8ac2 0x20e2073c1490296 0x128c1d0869f076e 0x242600580e4918b)))) (q (q (q (w 0x34c48a85050779 0x56410d878903fa 0x1ca425684bb0a1a 0x231432487a30efa) (w 0xe8430d869b1002 0x1a9425286990006 0xef632e86a70946 0x1a6428c850d0eed)) (q (w 0x1a9c25186a5094a 0x12e420082de918b 0x157446281ff03fa 0xe8430d869b0776) (w 0x57c32e84a30d4a 0xb7e35383bd0c5e 0x16fc15680170099 0xacc15c82c70d06))) (q (q (w 0xfdc084810d088e 0xa406983ef0ffe 0x15ec27787510292 0xb7c08a87290942) (w 0x19741de862f02be 0xc1d0869f076e 0x1a9c25184a50d32 0x14342b0840e821b)) (q (w 0x43425186a50a32 0x126431742df8d4e 0x1a8416f815902be 0xef608686a7076e) (w 0x1d7c0d684db1211 0x121c0cb844b0962 0x5940af81630d2e 0xcec0c7875e881f)))))) (q (q (q (q (q (w 0x105c39980d30506 0x10ec21f83ef0846 0x15bc20783f707fe 0x19c425085ab09f6) (w 0x2004001861b0d36 0x19240b28163077a 0xd5c08785930a9a 0x1464286877703f6)) (q (w 0x1a7c41c87a30d4a 0x16fc25183b70742 0x564252869902ce 0xb7c0af862f021a) (w 0x7f42d2410d8d4e 0xcec28f418f83fe 0x7c609081f085bf 0x216a1d0c1710f81))) (q (q (w 0x1a9425286991002 0x1a9c28c850d0946 0x12c426d80e6877b 0x1f6c20f82ac81cf) (w 0xacc16385bf0072 0x1f02207c2b90d06 0xd404e4417830a 0xa5c3ec83e0883f)) (q (w 0x1d8c341444b87f2 0xa5c1f0823d01a6 0x39224cc3f9021a 0x7f400584b109b6) (w 0x145c27d821b0a0a 0x14660bc84a111a2 0x239422e827f0d05 0xcec3af852502e2)))) (q (q (q (w 0x1ccc268823b01a6 0xffc48a83ed07de 0x1a5c0fe83f7087e 0x13ec29887130436) (w 0x12842d5877d0a2e 0x146435186a50ce2 0x10f441c86490f46 0x18bc34c880107b6)) (q (w 0x59435384a50006 0x186c1de816302be 0xa2421745a58d36 0x1d8e0928152885f) (w 0xcec21747d9904e 0x22fc1cb8733085f 0x55401c86830572 0x1cec1f0849901a6))) (q (q (w 0x1ca42d5854d0af6 0x564086869b0ce2 0xc0b385bf02c6 0x1a9c25286991002) (w 0xfe41de815f0c5e 0xe9a42dc43d0d4a 0x12642458441085e 0x1c0c38987ef0ede)) (q (w 0x143428885130a2a 0x10be1fc869b0ce2 0x169442dc85b0d3d 0x149414180f48b4b) (w 0xe419d83410d06 0x55439984d10052 0x7f4077840f122a 0x19c428c821b0c92))))) (q (q (q (q (w 0x58c0ac861b0d36 0x20040b385bf02ca 0xf6c1de815f0c5e 0x16ac29884a10a2e) (w 0x1a942b083c10d46 0x90615c82408507 0x1a642d2828310b5 0x10f435384a50006)) (q (w 0x10bc3bb42838d42 0x3a415c869f0f46 0xe43d9868301d6 0x54c0fd8209040a) (w 0x1974091835702a2 0xc34c88010506 0x10f435286a7094a 0x57c317816302b2))) (q (q (w 0x1a841de81670b7e 0xfd401c824c81d7 0x15ca01cc15511e6 0x3c26f851d0482) (w 0xa5c24c844b07c2 0x1a642d588010e76 0x19c435384a50006 0x5940ac810d0d36)) (q (w 0x6a407581670b7e 0x18bc41c869f07f2 0x10f435283bd02be 0x77c21d841482a3) (w 0x146410d875f0d2e 0x145c27d856f0e26 0x12842d5877d1002 0x1a9c25280030d32)))) (q (q (q (w 0x1a6c34f803901a6 0x58c0ac810d0c36 0x16fc0af862f02ca 0x192435283bd02ce) (w 0x3ac21e81510f46 0x149415f85728483 0xa0e23289150186 0x126434b848703fa)) (q (w 0x145c39d87130436 0x12842d5877d1002 0x1a9c25280030d32 0x1a6c338824107f2) (w 0x5940b181590c36 0x59c2df815f0c5e 0x1e8c35280eb077a 0x1342120c43d02a2))) (q (q (w 0x7ec1d043f586ee 0x145c27d87770ebe 0x54432486a50942 0x34c120865d087a) (w 0x5640b385bf0072 0x1a9c25286990006 0xe61de815f0c5e 0x1a5c24384670505)) (q (w 0x145c39d87130932 0x19c425085ab0efa 0x58c0ac861b0d36 0x3ac0b385bf02ca) (w 0x1a7c1fc81510f46 0xc21e86a50072 0x1a9c25286991002 0xe61de815f0c5e))))))) (q (q (q (q (q (q (w 0x108c39988ef05bd 0x10ec21f83ff0186 0x19c410d869703fa 0x564086861b0d36) (w 0x59c2df816502c6 0xf1c224843d0d4a 0x1a64400840d0072 0x145c1de815f0c5e)) (q (w 0x1c4c2d5856f0942 0xc2d6876f0efa 0x54607586a7094a 0x5640a8881d0f45) (w 0x10f41de815f0c5e 0x3ac20680390786 0x10ec136835682a3 0x1a6c3bb869703f6))) (q (q (w 0x1a940ac810d0c36 0xe41e38449087a 0x20040a8865d081a 0xef40af862f0d32) (w 0x16ac2b784a10a2e 0xc075877d0e26 0x23ea086c6a7094a 0x4340df87a301de)) (q (w 0xf1c1e181510cba 0x57c317843d0072 0xe6075840d077a 0x55a075c0751009) (w 0x1f42086c0e90076 0x59c04a415180da 0x11842a582ec8483 0xa0e15f884684db)))) (q (q (q (w 0x11aa167c377059d 0x136c25842df85f2 0x1bec1b482ac86af 0x6ce08a81b286d3) (w 0xb7e22782df08a5 0x12e426b858f0776 0xf041b143a18962 0x209c00f820e877b)) (q (w 0x15041a4420f884e 0x504212434989aa 0xee4229440f8272 0x10be08584308847) (w 0xf04218c18111c1 0x122c17e84688877 0x6840db443d890e 0x3a43c5419d833a))) (q (q (w 0x112e0e385f6887f 0x84a03dc12100f5 0x11a60f981f90276 0x12661108225063d) (w 0x142226ac03f0201 0xb1c04244d7847e 0x203c0c985d6810b 0x137e0e285f08327)) (q (w 0x23b2284c15f0e19 0x1b3228cc209040a 0x57c473451d8fd2 0x158613e84248a83) (w 0xe5c2b9c77108ad 0x37438780728b1f 0x1a1403785fc8b4b 0x18be076878a8c37))))) (q (q (q (q (w 0x12161e883cd0909 0x87c06981bf0375 0xa041af4649829a 0xdd42d384d10a8a) (w 0x34441f88ac8503 0x1a5e0cf80d086bf 0x1b7a34cc3750991 0x57c256469b9022)) (q (w 0x1a8e0bc85028d43 0x207a225c44b0c1d 0x4ca2c6c58d038e 0x1c425946cd8152) (w 0x4e609c80d08967 0x1b7a37dc0dd0f95 0x1a3a387c66b022a 0x1a4a3bbc65b0ea2))) (q (q (w 0x3423c5c5dd068a 0xd1433547a38d56 0x20461a285b09003 0x176240ec5c501a1) (w 0xcdc35348019002 0xae43c548398be2 0x17a242dc3a5074e 0xc040ca48ad866e)) (q (w 0x1c7416182850e26 0x1ccc44f877d07f2 0xc063f98424832b 0x14dc39e874711f1) (w 0x92c318890d124a 0x31c317453787b6 0x1cf6125832a8c5f 0x1d1e34283770bf9)))) (q (q (q (w 0x197a462c3f91169 0x157c2a644c7898e 0x91a2afc2b90752 0x9e446f416182c2) (w 0x197e16385b2848f 0x245a3d6c0750f59 0xbc44c48df807a 0x12d601784b49133)) (q (w 0x23860178065013d 0xbac03f87e90615 0x16662cc809a91cb 0x239e2e6802b0d25) (w 0x1ca132c3d504c9 0xe6426540738736 0xb3e1c882ce8997 0x15fa075c0b301d5))) (q (q (w 0xe5438a417f82fe 0x100e1e68402872b 0x13d205fc0bf02e5 0xf0422d41738722) (w 0x13d600e81888723 0x15fe2e083770b65 0x16d209ec13d01a1 0xaf432d45b580de)) (q (w 0x1cdc32e45c18b72 0x1cde15e80728e2b 0x173436d88e70d26 0x126624c867091f3) (w 0x1cde2e688e70e6d 0x198248ec0ef0ffd 0x208232ec65d066a 0x3c236491f807e)))))) (q (q (w 0xfec26443e187c2 0xb1c2e7446d87fa 0x249617388ba8993 0xbac1d1886f1175) (w 0x10fe063843e9177 0x24343c281050a6d 0x229c29585968a6f 0xcd4476452b85d6)) (q (w 0x19aa40fc7b3103e 0x34c3f3465d8cba 0x15e02b819891db 0x66613d8301122d) (w 0xc062e687491125 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1835103),(2,67963555842068352477073370509482319890),(6,6937391252185562137352696987500616),(19,8486511180284925698087),(22,2072671),(28,1753174),(33,14630510679),(34,11677712430),(35,4464575984431307948057),(39,12618090910408166268950),(40,58654213787730314096133783631901753373),(42,129207784546474),(43,1032477053826637493076628840473),(44,1490998),(49,136128068501605072126751667837006543773702),(52,12618090910408166268998),(53,927841585306673206),(57,12322888959833724805134),(61,103366643802269),(66,113259362132049),(67,1026941125456511118),(68,4464548966683982037024),(70,120957017759892),(74,1657381842778980369),(86,1058469622188712090),(95,247607957310063223078939590662),(96,194621209395299),(97,14905419600110310195234),(113,10846928735012546469894),(114,10847144907794660253702),(115,411078048925814595148352666896638757109794),(117,1286289),(122,1504255607157899278),(128,96218677321870),(134,100617059385513),(136,2170465435547780508135207559380998),(139,262473513392659557448776220706),(140,842269349196808334),(143,1139539913509134509),(153,423370803787333661),(156,1026919682966642856),(158,1067478468093370536),(161,1135036313881764015),(162,1067464173972308110),(168,113811198754843),(176,31435650401717404834201617),(185,284755528881373903497283764246),(187,36573806514018464341286929),(191,8966135536155247419546),(193,1139544311555645621),(196,8929210537655118815386),(199,123617129618055172626784290),(201,16644489273),(202,2454453843504338828792584372502560),(204,9298217472873043673230),(206,103916131229862),(209,9298253512116429856951),(210,118207567044679),(211,1121530461661241528),(217,3948026603128125538351),(228,581901340111485295569820836040),(229,1441184319908610073),(237,16644513965),(244,1089970077414260850),(245,6973639401789924311054),(248,102816284008621),(262,4464548966684518973472),(263,8670996659618042208458),(278,14794739153262386675778),(288,202317119479825),(289,9187568539678377894089),(291,14698545359),(295,8486475169637231820950),(296,8486466158589753508040),(302,1094503917571219657),(304,1094495120404390089),(306,1094502817254269082),(310,1094498968896454834),(311,73450914479689449346547758),(313,120409074057386),(314,120960977576090),(319,1139545412208287850),(320,3579091738697572548634),(321,2028481146123219314910669719347234),(326,1026942225639629000),(327,11812593819),(329,8929210537655454359706),(330,138554371711148),(331,1612355193965133894),(332,14765744330),(338,7969961829225159319755),(340,14765744335),(341,8412701705241055846598),(359,12765583798204147130397),(361,1026944424327389329),(362,1657391190574424112),(366,247615514129579597174357114886),(367,112443752355270242096021554),(369,423370803921633306),(383,15100985398),(384,7140022266452615291312887439278112),(389,8966144560948835467414),(390,1094503917571219669),(391,12617998506),(420,2434136767347830231678982132613144),(426,61146942240142593863819813062277922882),(427,10884029392041627942946),(428,74962366992199753001402566),(430,1058448728716075162),(431,76472970648196654032027802),(433,1040455773099507878),(436,8265136754352538648718),(448,423388948615282714),(449,1094503917571063974),(451,1026944424931295389),(452,851283146058317978),(456,1099011915513651410),(457,100949106403997718168330257),(458,12987052816778052313120),(459,1585320401323024416),(463,1117027413668823244),(464,503637843795665278203456558679590902759458),(465,1058469622188753101),(470,14832771167),(477,194620672491619),(478,8966176092743230144678),(479,15772016806),(481,15705358563),(482,16242229475),(483,16242262243),(496,487301631484064890391735115939970007236679),(499,13872960416273547395160),(506,3579091738697773875229),(513,297137347494716228791800496162),(515,1094503917638443174),(516,128108541313192),(517,136355079848104),(519,129206173704365),(521,13893157024),(523,133603280773303),(525,10335928353),(527,96218006110353),(529,13651108587333000773682),(535,1040455771153162409),(536,1139544311555612853),(538,130307833036971),(539,138554371571884),(540,16711598134),(541,9335147005214604058805),(542,113652751966364216383176756),(543,8929061902373466005673),(549,1116992773615460380),(555,175925618925600),(564,9298001285247925452954),(565,1675405039931916340),(566,2129908054257763068531062230843426),(568,1121529913046130869),(569,1445681871819456550),(570,226503153811488),(571,1135041812513841332),(572,9298276039463032750258),(577,13577348622738778431536),(578,206716307021912),(582,175925887361056),(584,103366643802266),(585,8523422700980582056135),(588,1540348726613663766),(589,76473487157030168680571050),(592,3539038),(597,1751936541212688390),(598,544987235649716256),(599,1135026963334570077),(600,14315123789751604543522),(601,122407096840672632358789126),(602,13624410257),(603,15772385499),(604,15089887040847405711394),(605,3449143),(606,468418345470132256),(607,3547451),(608,123155704971322),(609,1116978476005138460),(610,1035945575932575886),(611,8265123232005697019962),(612,138548129570897),(613,12322906976431257542726),(614,1094503917571096746),(615,14499591230488700059682),(616,436900847076114464),(617,14794739135668052885538),(618,113811198918825),(619,108202661326189092844003375),(620,118210050842766),(621,3186983),(622,14462490573459618586630),(623,16911900727),(624,3350823),(625,4464548966684787441689),(626,120409141239978),(627,118209782309018),(628,128107534688406),(629,3481903),(630,12617998496),(631,3547439),(632,3187015),(633,2892087),(634,8929210537654111912079),(635,2548015),(636,1094495120403939471),(637,3547447),(638,614054529363309102598229131288),(639,3350841),(640,3383611),(641,423371354281492506),(642,11437499272096421175334),(644,51681073422368),(645,100949254004974105169363023),(651,3547457),(652,9335061411529963667552),(653,139103254282336),(654,15369650290),(655,14942313105852063088706),(656,1441184320109936669),(657,2629726),(658,15052993570294320398402),(659,1950089428668399638),(660,423364756406353958),(661,9298276039463033069783),(662,3383631),(663,15100919854),(664,3481935),(665,3514703),(667,9150675058678522634447),(668,128108541313191),(669,423371354281426970),(670,3514711),(672,1657384043010449455),(673,3383643),(674,3416411),(675,3514715),(677,133605831123122),(681,129205167079578),(682,1139513522210095274),(684,1441184319573041169),(687,3579091737048976580640),(688,129758144454826),(689,102816485294234),(690,8670983144970466771151),(691,8486331036854822174870),(692,1058470170803527855),(693,3416427),(694,1135030266030686301),(695,3481963),(696,102816149790865),(697,194067560783904),(698,1679897640080646178),(700,2029367053930090143766),(702,1094495670428688586),(703,8043483056850581823504),(704,1445722007819452472),(705,12322888965331752706122),(706,3416435),(707,3449203),(708,1657391190574424111),(710,9150404814659709632569),(711,3579082724899838877728),(712,26599578134329822517215302),(714,11142297321521979711530),(715,9298276039463033012434),(716,1310870),(718,100615380738099),(719,120960977158227),(720,238048294404128),(721,15839617250),(722,2089320948200596116642836349575182),(723,3407966),(724,1040450275608510671),(725,3473502),(726,3506270),(727,846817485871673477529476980806),(730,29319808829438023770046493),(734,53332488683545),(736,927843787484045370),(777,1139513521471725722),(781,8043708243427744768027),(785,269902968788123804504984715298),(788,16711794766),(791,8929264565456276480169),(792,125908511481958),(794,119861331779735),(797,1035927981598785678),(798,1058472368484507790),(803,8486430115490425069607),(804,792372905794208177751364730894),(805,8523233530552564129959),(809,123159664599129),(814,9150593984536695742522),(815,702640713217220636),(843,1103507265045233832),(844,136129065544313701107162930590431700123682),(845,9150639005139001606187),(848,544987235649708064),(849,4243174508307478405146),(856,1950150455992967218),(870,436900844861259805),(884,1094495120471548102),(885,1008901983707070513),(886,1639370194860736556),(887,11678122033),(888,74961924229792541808378024),(889,1504255607157899334),(890,196819561537603),(891,196819561537571),(892,1067482319471370445),(893,108203104088588605979025455),(894,136349106503729),(895,1612398074985767010),(896,1044962122311000233),(897,3383655),(898,118211460325577),(899,1026937277300465809),(900,1117019166458323040),(901,1117019166458298457),(902,51681073430560),(903,9150639005135377129515),(904,1099011914909311159),(905,3449209),(906,1117010367815032890),(907,8412692695292820635790),(908,175925618802705),(909,76171477315281164491440278),(910,544999333499224152),(911,1094503917638443206),(912,3383599),(913,6863017556719449718934),(914,436900844592824345),(915,827009236169686802115452338255),(916,3383390),(917,123705595478158),(918,4243233078744483151910),(919,13892796566),(920,114363102445743),(921,436900846807679008),(922,1441182120482701337),(923,6774938888144136383149948715786287),(924,1035907085978312785),(925,3481959),(926,1040450275608486038),(927,1035928531555958934),(928,136354474958935),(929,15101305039),(930,1135036313882042570),(931,8043708243429020115022),(932,136354475982937),(933,12618009843415447429145),(934,1040440377856114857),(935,127008023118031),(936,11142315338119512449038),(937,124523823969273488976773152),(938,1117012568180719711),(939,544992186069549104),(940,1135035755065368651),(941,123705125642382),(942,118209782169742),(943,1396182408629731366),(944,118211527385238),(945,129204428857486),(946,963883576465236046),(947,2213875027614258954266),(948,1044962122311065775),(949,1843224),(950,113811198836890),(951,3514721),(952,2892097),(953,2744623),(954,4464575984981600755744),(955,747786513489713412628992614414),(956,8412728729038447321295),(957,1040449725382910154),(958,3440734),(959,9298253517067185127626),(960,175925618745361),(961,119861130412127),(962,1040455773166624934),(963,31131906138136776894717966),(964,11812593830),(965,1117005963795832910),(966,968388282986971311),(967,12550799535),(968,1026944424327389391),(969,255044967790932804960025493521),(970,3383607),(971,2029367054479845957654),(972,9149855306776699994134),(973,3449175),(974,3383639),(975,1040428282691272873),(976,120410617364573),(977,981883686357368922),(978,1040432131183337622),(979,2892119),(980,73450914556265487358607560),(981,1117015865104793657),(982,13892845725),(983,13893066912),(984,113811266068650),(985,963869287847886934),(986,14315123807345938333762),(987,138550546104488),(988,11745362074),(989,133606032556210),(990,16309330098),(991,18112759891526742782501747786997104674),(992,12617998514),(993,102816283836559),(994,12550815904),(995,29319919527920163138961440),(996,120409073827982),(997,13208386729564038815782),(998,8670996655768945770638),(999,11745312918),(1000,113811198787734),(1001,2211047596192684015254651919466530),(1002,1094504467595583658),(1003,2892111),(1004,129207784308911),(1005,1040432130981970062),(1006,1040443126635159694),(1007,7896143326083057901743),(1008,8929260079443331440723),(1009,138548934582331),(1010,1035930179346415677),(1011,1612355193964904486),(1012,16309330130),(1013,1135033563759697991),(1014,1040455772025569454),(1015,3481969),(1016,1950085030084952078),(1017,138554371612844),(1018,123159598211216),(1019,1441182670238515217),(1020,102816753819802),(1021,1035945575932321934),(1022,2213875028714173235226),(1023,1117019716348870822),(1024,1116994968679555130),(1025,31133418919791602167971862),(1026,10738679953),(1027,119860592631832),(1028,13872496542212319518776),(1029,123153423269945),(1030,138555109982313),(1031,16643465271),(1032,648584873305120784),(1033,2176931996571732779034),(1034,11745362077),(1035,11812593824),(1036,1008919575893114961),(1037,123706803404945),(1038,810742502202146832),(1039,74961665921321318558793817),(1040,1058472370632253582),(1041,8523413693780991590574),(1042,15772434587),(1043,15772434575),(1044,846818694760842776950768074774),(1045,846824135148410040490903928854),(1046,1693419987257720888),(1047,20106601897586539520666268628722851846),(1048,34758794281953104350126106),(1049,13651108582383788974135),(1050,124806650757288),(1051,14698561738),(1052,138552827191385),(1053,2066283060625804623894),(1054,103915594293390),(1055,8412557571359201657000),(1056,1135011021960085660),(1057,1693419988130259000),(1058,1099011914909573335),(1059,247613398103517356856889974818),(1060,103367622207080622914215958),(1061,1135036313881682090),(1062,1008859098928046103),(1063,66498742345067553988231308),(1064,68917073721256414755258518),(1065,1035946125889749142),(1066,1094495120404332698),(1067,3449191),(1068,1040449725315760270),(1069,106394622638942783173001248),(1070,13960339611),(1071,1026944424931451080),(1072,29319698112943136233275424),(1073,1040432681274720431),(1074,1135011021960126620),(1075,114363102478511),(1076,118211594494102),(1077,120410617782426),(1078,99517681959056),(1079,1026944424662982860),(1080,123709890445454),(1081,1026941125456683162),(1082,3023159),(1083,114363102093454),(1084,9298217483321558556876),(1085,120406858768467),(1086,8929260061856581927062),(1087,126456253759655),(1088,1094477526070509718),(1089,1094477526070542490),(1090,963883579619401744),(1091,120960977207450),(1092,166029410254886),(1093,15100756113),(1094,1103503417425625244),(1095,13960339627),(1096,11437499272096421175318),(1097,12986944728738331623441),(1098,13892845718),(1099,1094495120471548054),(1100,14698152081),(1101,93468153200689),(1102,1094498968359362743),(1103,436900847076180000),(1104,15101288655),(1105,1094478076094898330),(1106,127007620407462),(1107,14765744338),(1108,120409141239986),(1109,1441205211099496473),(1110,1035883995898519639),(1111,1013413832088191132),(1112,14832754783),(1113,114363102445713),(1114,544992735825428536),(1115,544992186069614617),(1116,14831837208),(1117,4929207435027467398317500863725768),(1118,1094498968359354550),(1119,1657384043480358991),(1120,14698070158),(1121,1094503914618151066),(1122,544992186069614648),(1123,436900846807670816),(1124,1035927981598662798),(1125,8966135553749580988598),(1126,96218408771726),(1127,1089973926376104090),(1128,423369154989801494),(1129,13893189830),(1130,623996742166823858302160109778),(1131,98967590600728),(1132,927840490828922958),(1133,118209782341786),(1134,1094504467595583690),(1135,15772287183),(1136,118209782218897),(1137,1040432681274695830),(1138,133605361377430),(1139,9150512881256066572303),(1140,120960977158287),(1141,8265123242997524987979),(1142,1612380483940573254),(1143,1630361895557636173),(1144,1035926881885814886),(1145,127008761258150),(1146,8929066404873313271962),(1147,1089973926376063130),(1148,827018908129880225243969806383),(1149,1094477526137757862),(1150,13761721467540317995042),(1151,120960977207453),(1152,8560329705972183711912),(1153,1089973376687325334),(1154,1121521666105204940),(1155,232756908816962640674497576974),(1156,10847144907794660253719),(1157,113809990828177),(1158,1044962122311327951),(1159,113810192154769),(1160,1121530463204868153),(1161,10738704526),(1162,1842027226665984034),(1163,129206576603278),(1164,2029358041783033077782),(1165,9150620988537844391975),(1166,9150625516330956480680),(1167,1058472370632253615),(1168,13614134027244456771616),(1169,133055538471123),(1170,73450730016758360065032392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd23b1c0310ec5 0x15cc1d4492783a6 0x24a605785d88ae7 0x230c1e1817f08f1) (w 0x12a2495c07d030a 0x5043f9492d873a 0xfc0a98425055a 0x17820a0c12504f6)) (q (w 0xdb23f9c6ad116e 0x8c388826d093a 0x230c0f981f90786 0x7d4104835e893b) (w 0x1bfe38186fe916f 0x12720b9c37702e5 0x4741af449d830a 0x74c2d8435f916e))) (q (q (w 0x5861fc877502c2 0x17a439c81d30ae5 0xa4c2f0416182c2 0x17b42af81730bba) (w 0x1dd40e985d10bbe 0x62413c868c8527 0x5cc2b986ad0572 0x1b6434f860903a6)) (q (w 0x3ac24e82930bd2 0x5ce02e806502c2 0x5cc050802f02c1 0x127a0b9c045125a) (w 0xdc40fd85890852 0x227c386857b08c6 0xa4e0af87290e3a 0x17a40e9852308ad)))) (q (q (q (w 0x5ce03e817288c7 0x12761ce80650e91 0xbc00d86130171 0x1f41ce80a10136) (w 0x5ce4968173093a 0x2bc2e8820b09d9 0x24b40b980a30152 0x11ce239821c82e7)) (q (w 0x142224ec1d30bd9 0x58407582930fca 0x24b41ce80650e92 0x2220b0c173008a) (w 0xbc01e80850dde 0x248422340898142 0x7341e787be82e7 0xafc37a86f703a2))) (q (q (w 0x1d4c42b84570b12 0x1df4284850d0af6 0xa4e1fc815f0e52 0x16c2044c1610111) (w 0x28c05880af100a 0x119438e40898112 0xa4c1e7833b032a 0x215c16185890dea)) (q (w 0x1ca43be87570af6 0x118c02283f902be 0x1d42e84161808a 0x584149c0af0152) (w 0x1cc434640898112 0xc74027823b032a 0x14f415984850932 0x16b439988c70b26))))) (q (q (q (q (w 0x167c18d41618e52 0x58429e83710fe6 0x1d2401c85ad113e 0xec050875d00ba) (w 0x227a0b0c089073a 0x18220cac8c70e8e 0x34c0ac87e70d9a 0x8c11d815702a6)) (q (w 0x131c01f82ad055e 0x1df442b839d032a 0x65639982b3113e 0x87c0cb85750879) (w 0x11240df84870436 0x34c1e589030376 0xfe437b87e7052e 0x1df4286859310ae))) (q (q (w 0xcac11d870b0e52 0xcbc19a803900ca 0x1f403a807f032a 0x5860b08089073a) (w 0x58404480a30f71 0x5ba044c1610526 0x10b447e4195881e 0x1b7c1dc841505be)) (q (w 0x61408781270dc6 0x7cc0fa819102e2 0x15ac2c281fb08ae 0x1ca42d385090a1a) (w 0xd7c07b86cf0c4a 0x18fc36d86d10dce 0xff41fd869881ef 0x224c22384d105f6)))) (q (q (q (w 0x1ca42bd854d058e 0x173405988048527 0x19fc31286b30526 0x14240fe81ff0d9e) (w 0x57c33586cd0c1e 0xf7429442938c7e 0x1b7c34d86f30832 0x99c13c827d0d26)) (q (w 0x183c149838506da 0x169c36685330ad6 0x19ac31f815f0b5a 0x22407b86db0dce) (w 0x3a41af86e681ef 0x59c2e68031029e 0x7d40fd870d02b2 0x3dc09080890da2))) (q (q (w 0xbd40c68846829f 0x227c14085030586 0x1bc1fa82cf0436 0x143410083770d9a) (w 0x6362d685470e52 0x15341ce890b0601 0x1acc0c6860f0e52 0x189433f86cf0cd6)) (q (w 0x53c07b803f0eba 0xdcc23642818112 0xae41cb844706ea 0x7fc0fe82810d26) (w 0x1b3c33f86250e1a 0x1b6c394857b0a9a 0x224359814f0cd6 0xa4e07585cc8503)))))) (q (q (q (q (q (w 0x634307828102ce 0x1b3c33f86250d66 0x53e044814f0cd6 0x22407b86d110e5) (w 0x1d7401c40f7829e 0xdb4133801d0b06 0x3dc349839706e2 0x16b42a68533029e)) (q (w 0x3de04486db0e52 0x1d4307414f80fa 0x19fc31286b3031a 0x53c03f866b0d9e) (w 0x183a07bc08901ee 0x3dc05480b10526 0x148c3fb40898112 0x8c4181824e81ef))) (q (q (w 0x212c0a9414f85e2 0xb84211418d904e 0x53e0a78852849f 0x6220c6c1250319) (w 0x622140c4e50046 0x64262429384fa 0x2bc2d842f18042 0x139c27240b18162)) (q (w 0x16740f342f58502 0x79e28a85070436 0x1772180c0b5013d 0x1f8c3fe4047808e) (w 0xf7c417848a8607 0x143428887030e26 0x12f438c82c1058a 0xb060e983f902ce)))) (q (q (q (w 0x1a32162c0430071 0xa1cec6ad0732 0x1fc39743dd9142 0xe41cd869487eb) (w 0xf74207c02d07f7 0xb4253852a8847 0x194194443d8006 0x10f41e183a310de)) (q (w 0x108c17587e90006 0xd2c31a85968747 0x194162435186a2 0x74c25e44238746) (w 0xb9c428443d87f2 0x1d72231c2c90f22 0xe8c162803d10ba 0x11b61d9800288cb))) (q (q (w 0x108c01e809f08ca 0xc0c2e0843c88cb 0x7c05188071136 0x27c3ad806d00ea) (w 0x129c3aa84a50eba 0x25434a43038006 0x87c28987ef0b9e 0x26c051880703a6)) (q (w 0xbc01d80190dde 0x1d540b883f90606 0x1294253871b1256 0x108c162839d0006) (w 0x65204ac3a308ca 0x49408681530042 0x1cfc01d881b0f9e 0xc04a83c308b2))))) (q (q (q (q (w 0x119421182c510a6 0x20c0c440958746 0xdb41bc82ee821b 0xd9a0c4c00306de) (w 0x1b5411c4195854a 0x1fc47480a0854b 0x622181c06505df 0xd9e04a807f04f2)) (q (w 0xd9e1b3806507e9 0xe6c34680470d25 0x27405181670072 0xc03f888b110a) (w 0x740c4404786ce 0x11e04a807f008e 0x210406281db0acd 0x236c43e873f05ea))) (q (q (w 0x19403f809b016a 0xb404a8003008e 0xb14023c003094e 0x21f41d988668313) (w 0x1d7426c809f0042 0xc0c48065007a 0x6944164189812a 0x143438183f907c6)) (q (w 0x53a0d2c5110e26 0x11c0c4878300ca 0x1fc13a4047812a 0x1ad41cc8694812b) (w 0x5360af814c8313 0x221a0edc3dd0589 0x76c207427580fe 0x76c3a7804683b7)))) (q (q (q (w 0xd9e0af8442808f 0x26c1d8830303b5 0x76c001806500fe 0x61403e87c283b7) (w 0x12940c4430389b2 0x11c0ed83998006 0x21bc17385a8808f 0xe6e1ed86310f22)) (q (w 0x1942cc83b3008d 0x10bc31740478006 0x11c0ed82c4873b 0x76e06983f0808f) (w 0xb160e380dd1075 0x4321d1c6d510dd 0x13b4336410d84f2 0x16c21eec1fb0fc6))) (q (q (w 0x2541d143e3814e 0xc25283990006 0x64a04ac0030756 0x119c3e943a3808e) (w 0xffc2448809088a 0x12f438987ef0802 0x1e0415e85110a26 0x1b4c2e7869502ce)) (q (w 0x1b9437086270d02 0xeae00180b70146 0x147c06181750ebd 0xfbc215842d01a6) (w 0xfdc4068401088a 0x144c25e87950fde 0x59c3c082bd0a1a 0x1a0436985cf0d2a))))))) (q (q (q (q (q (q (w 0xd1c37286e10c4e 0x2dc05183ab067e 0xfc62f883c70006 0x225c1ffc09306d5) (w 0xed402c83f105d6 0x2541d180470006 0xd961b2809a87e3 0xa92211c0a50bcd)) (q (w 0xfc4152c37b06f2 0xdee00184a50006 0xdee1bd802d0dcd 0x19b21f8c3ff0651) (w 0x2b403680811062 0x1b5437286110472 0x28c02380590746 0xed41f882e5016a))) (q (q (w 0xbac04a837b0006 0x25400183b507e2 0xe640168003054a 0x2ac2d94095881e) (w 0xd4444a40ad814a 0xa96001877b0786 0x696162805d0349 0x24621a8c0470f19)) (q (w 0x59c16080e100be 0x28c05b85e70b8a 0x11c32783c90006 0xc3c6852e80bf) (w 0x69422b42c1808e 0x11c02c80dd02be 0x28c25286dd034b 0x1d3c0238059101e)))) (q (q (q (w 0x129416086e70006 0x1432160c0950006 0xee43c087310dfe 0x1b942f885cf0c82) (w 0x129436e83f9034a 0xc25286e10006 0xc3a183b4834b 0x21bc13882a486f7)) (q (w 0xc252809506f6 0x2b40d242a58582 0x6960238059038e 0x1b9a1bdc8770139) (w 0x22e41bd8037034a 0xb0425283b5070e 0xf1c00180950a6e 0xf8c2e841a5854a))) (q (q (w 0x1294406848a86f7 0x1e042e743878006 0xe8e00184a50be2 0xd2c04f83230e2d) (w 0x145c1d143238006 0xf1c29b83870b36 0xe1e0238059101e 0x1b6c31f80ab0f0d)) (q (w 0xdc1c385ef0b9a 0xd4440783230052 0xf1c29b81a5065e 0x11c02c8095054a) (w 0xc25286d50582 0xaa20d2c09511be 0xc0d282a590be 0xc25286d5012a))))) (q (q (q (q (w 0x2541528002834b 0xb060d280390086 0x11c480827910cd 0x69401c8043012a) (w 0xb041ea80c907a6 0xb0413c82508583 0x2540d280390086 0x2543828038812b)) (q (w 0x20ea0d2c3990086 0x11c32a863f1236 0xfe4120869484a3 0x87c28987ef0b9e) (w 0x190416286dc8583 0x34c479815704a2 0xdb4011889b1076 0x28c02e8093012e))) (q (q (w 0x11c02c8193016e 0xbbc1e380030762 0xd3c1d883f105d6 0xb41d884b70006) (w 0x25e0018095034a 0x1fb437382c10db9 0x1bbc1b780a5064a 0x226401d801d0c22)) (q (w 0x1fc43884f9078e 0xdfc02381931172 0xd9419442518006 0x144c3f784428583) (w 0xfcc1fb80ad043e 0x10a421b80c501e2 0x6c19283c5084a 0x21541b787450dde)))) (q (q (q (w 0x226413e87b910e2 0x9440c988b900fe 0x25c1da837f0582 0x11c001834f005a) (w 0xfec0d28095045e 0x256458802d805a 0x2540d282a90059 0x25624986e8805b)) (q (w 0xb600184a70059 0xb241cd4097875a 0x12f20d2c003005a 0xb41598167101a) (w 0xb2128c0470326 0x1f445e42c188da 0xa9c1608047013a 0x1e4443782e7064e))) (q (q (w 0xf0c001802d0592 0xa9e36a8399034a 0x173c128c0ab04a1 0xa9c1e3853705a2) (w 0x17c401680030732 0x10c01c8003094a 0xb41598176854f 0xc25382a682ef)) (q (w 0xbac42f88a6854f 0xa9c016800304c2 0xb1613a82a684c3 0x22e43cc81db04a1) (w 0x173c05383dd00ba 0x1844131825b0ec2 0xde41bf885f05a6 0xa9c0168003075e)))))) (q (q (q (q (q (w 0x15a0edc0470cae 0x149425c81750406 0x11f4222842d0856 0x144c25e87ef0802) (w 0xd1c0b3833f0a1e 0x17c42e783ab0f02 0x28c05a80b70c22 0x1b8401682b30006)) (q (w 0x1b9436986810c4e 0x15e0238657038e 0x15c1e381db0589 0x226202bc2610dce) (w 0xb5c0018175816e 0xb402b8233046e 0x15e00184a5054e 0x76e01687790005))) (q (q (w 0x8e443782e50329 0xb400182cd0592 0x65602b82a703b6 0x18dc02088c90139) (w 0x1b1c1dc805f02ee 0x171442281e9121a 0xf54368864f0d96 0xf4c06483d9019a)) (q (w 0xa6c1688195019e 0xb4023800300ae 0xc2538311054e 0x25c15382a9081e) (w 0xc1d9827480af 0x17e04b8189005a 0x1b14333867b017d 0x246406e80db01aa)))) (q (q (q (w 0x4ac2f880ad0f2e 0x1bbc00f805d0332 0x27404f891304de 0x1641d9803d0282) (w 0xb3416882c9008e 0x69402b802d0006 0xba42b2404780be 0x21e43bf83d30392)) (q (w 0x11c01c804304ee 0x17c16682c900ae 0x2092023c02d0006 0x9ec04e8859078a) (w 0xc1d98057007a 0x17c0218039005a 0xf4c1524043808e 0xb2402b804310f2))) (q (q (w 0xb4001805f059a 0x1294160805f0f5e 0x2b41bd40038006 0x176405285f8805b) (w 0x11e00187288087 0x177202bc003113d 0x2ac2e1405f83a6 0x27204bc0b10bc6)) (q (w 0xc26840ad8036 0x1a1416785fc8163 0x356001885a817f 0x87a06dc15f0431) (w 0x3742db412b8326 0x24a433041778b8e 0x155c28b848c8313 0x2260018088832b))))) (q (q (q (q (w 0x1a820ccc7350be1 0x108c30341a58006 0x1ee105807a8393 0xc5a0edc0030701) (w 0xc1d441e98006 0x8ce00183a48407 0xe9a11bc00306b5 0xc18e42518006)) (q (w 0x986001831e84b7 0xd82137c0030635 0xc18c42758006 0xa9e0018752854b) (w 0xa8214fc003053d 0xc14e42a18006 0xa8e00182a2853b 0x2342160c0030f8d))) (q (q (w 0xc25042c58006 0xb36001877c8593 0x16b2167c0030b4d 0xc2d542d38006) (w 0x16001800485af 0x1c9a171c00305c5 0xc2d742e58006 0x146001805085df)) (q (w 0x11218bc00309c5 0xc00640458006 0xc660018732801b 0x1c9218dc0030e59) (w 0xc099431d8006 0xc7e00189068267 0x12b2191c0030a05 0xc0d943278006)))) (q (q (q (w 0xcfe001870c8367 0x16921a3c0030a51 0xc29d434f8006 0xd6e00186cc86a3) (w 0x1a8a1b0c0030a11 0xc46243658006 0xdee00188b486f3 0x5ca1c0c0030931)) (q (w 0xc07b41738006 0x586001816081ef 0x8321c3c003118d 0xc3ab420d8006) (w 0xe6603682748007 0x96a1cdc1530089 0x55402243a38a7a 0xcf41a18524874b))) (q (q (w 0xe9e3b88202867b 0x15ec12882890889 0x17b2144c2bf0a9a 0xdd412842bf868a) (w 0x67c23b42b5856a 0x67e25181b90652 0x5221d4c4e90811 0x1f5c12840fb81f6)) (q (w 0xeae08a86ec8293 0x39a1d6c0ff0805 0x13bc32440fb81f6 0x67c24743af8a2e) (w 0xec603e8552833f 0x18321dac5170591 0x2ac2e580a501d6 0xae41d343dd8bda)))))))) (q (q (q (q (q (q (q (w 0xf8e0ac833e874f 0x3421f8c11505c5 0x46609081190202 0x54a16cc04b05b1) (w 0xb840ed415390ca 0x4a401f87fa83b7 0xc7e015831e87e7 0xd7a1fdc04708e9)) (q (w 0x1484301435f80fa 0x2ac07b43ff8cc2 0x100e2c382cc8803 0x102622380470af5) (w 0x120a207c1670889 0x108e16b83fb0fde 0xfea212c53d05a5 0x1684164442d82be))) (q (q (w 0x31c065816c885f 0x10f62b782d682db 0xb4a22cc2b90405 0x13ac16b44658a66) (w 0xcc4199852488cf 0x11d6232850a88db 0x13a23bc3370405 0x11f619b82030f4e)) (q (w 0xb4a053c0a70265 0x7a21d1c23f0746 0x41c3c442dd85ba 0x106621e84188907) (w 0x1b0221ec1c70cd5 0x49c47a44879016 0x5e417143b18762 0x9ec092842685c7)))) (q (q (q (w 0x83e13b820e8913 0x116213bc7a70405 0x1842bc448b9002 0xc3e093830e8927) (w 0xe9224cc1c5035d 0x1a52250c15902be 0x1a0a07ac6c301ea 0x1a44347868d049e)) (q (w 0xcdc2d844ad8d0a 0x15c43d826e898f 0x13a268c2cd0f36 0x9ba027c6b51072) (w 0xe21d1c3a30fc2 0x20aa26cc23b04b6 0xabc1598319094e 0x28c166879b09b2))) (q (q (w 0x19403e803d013a 0x1b0a26cc18500ba 0x129c271c4a31072 0xe226cc4d900ca) (w 0x14f42c384ad0746 0xd8c27182d3059a 0x1364032805d078e 0x129c0b88185036a)) (q (w 0xd8425380968747 0x2012256c30f03f6 0x11425683610146 0xefc18781fb00fa) (w 0xd821d1c1b50746 0x28c14084ad83f6 0x6141d184f5013a 0x200a26cc07d00ca))))) (q (q (q (q (w 0x17543168639066e 0xe40ab83630c66 0x43405184d9094e 0xf1c0f684f5013a) (w 0x1f41d182930502 0x6d402e818500ca 0x216042881883db 0x1e1442c827b078d)) (q (w 0x95e12b83ac8503 0xa4e08187f901a1 0x1f6a1b1c06104b5 0x104032891f024a) (w 0x7c3ed82f08747 0xa3c025885c89b3 0x3440748788851f 0xac414582ae81d3))) (q (q (w 0xfa61f485388517 0x1f02271c1ed0375 0x61422e81a3092a 0x13a603e81f889cf) (w 0x28c05644f5830a 0x1140af847309f3 0x13d408781ef0242 0x6143e080d303f6)) (q (w 0x1a0c19c825a8a07 0x1d343ce823b00ca 0x139c24683c30a1a 0x120c09384f9008a) (w 0x23640eb85dd0d26 0x68427a81ef0276 0x23ec02e87c103f6 0x120e0c285031102)))) (q (q (q (w 0x6fc273c1fb085d 0x6c20d88fb082e 0x614274841703de 0xf0c192889c83df) (w 0x342274c2b1098a 0xfac22e817f07b2 0x8c15884e901da 0x220c461813b0036)) (q (w 0x105c0c281ef00fa 0xa4c41a87ba82ff 0x40c0c288830276 0x12540d141ef8342) (w 0x21fa0d1c18508ba 0x68c1f5883503e2 0x7bc01080190562 0x6f40dc81030342))) (q (q (w 0x120c0c2841702fe 0x32e065849a82ff 0x6da0d0c3350465 0xf5c09e41a389c6) (w 0x45e05e8116827b 0xbd20dbc01909b1 0x1f408c41ef80fa 0x4c609883aa8233)) (q (w 0x7c616880370559 0x462149c47b0111 0x11ec0b041198076 0xbd63d8804482c3) (w 0x87c22b83ab82b2 0x82410288348907 0x12560378602840b 0x153212fc25f07d1)))))) (q (q (q (q (q (w 0x20e410143e9808e 0x714217449b8622 0x3561f480d489b3 0xfa62ec81d30cd5) (w 0x42638081090f3d 0x1ad218bc377062d 0x1a5407a84e38eb2 0x10f621e864281eb)) (q (w 0x1774349878b124d 0xc742ee44e98d1a 0x13e63f1866c89eb 0xf92279c4f304a1) (w 0x109a281c2cd10ae 0x17a209ec421027a 0x18ec022442180c2 0x1426377833e8a0f))) (q (q (w 0x45e0f2812d022d 0x4b60df80650371 0xa5a285c4fb0591 0x17f2287c23f0772) (w 0x45434745118402 0x14a608a83508a47 0xf7a207c2bd081d 0xe1c36043e187c2)) (q (w 0x8041a8452b8d26 0x74c2e8452f80de 0x10ac12a85248a73 0xee422082fd052e) (w 0x3941bc83f91086 0x2c48a84b109b6 0x13ec282889103fa 0xb3442b87130592)))) (q (q (q (w 0x5940b180470af6 0x17bc40788aa81cb 0x174405485e284ab 0x2bc052860285fb) (w 0xee4333442b85fa 0xcd418c44418cd2 0x14ee020863a89b7 0x1cba2a9c1150b29)) (q (w 0x1094130455f90ba 0xc3412e82388acb 0x1b40b883f084bb 0x159e2018452861b) (w 0x128c40f456f82e2 0x15d649385e28ae7 0x29a2c1c4a30d85 0x57c0b940a782ce))) (q (q (w 0xce42c0845682e7 0x614136458183a6 0x161605782fc84db 0x12ba2c4c4a30c21) (w 0xe6a1b6c37106da 0x180a1cdc15902be 0x59c1fd45958b0a 0x166e0df842e8b33)) (q (w 0x5640af88170089 0x10bc28b80a30432 0x8662c4844b0592 0xcfa2cec0c710d9) (w 0x3bc3c481590b0a 0x162430782190526 0x86630884a50c06 0x14543b784c30405))))) (q (q (q (q (w 0x1142c48585091a 0x129430182b90432 0x129430842198c22 0x108c18c44c38c06) (w 0x16542cfc15f0847 0x183c30884a50c06 0xae426145a18b12 0x1ac416445a18b42)) (q (w 0x7d40b8801902ae 0x183c27c81210f82 0x16962c485f703f6 0x17dc3078585064d) (w 0x169425286030b12 0x169e10c85a10bea 0xe42be83750c01 0xcd41a083710a4a))) (q (q (w 0x2c448a860d0676 0x8c0fe80e50632 0x1d8c1cd85f90c16 0x85c2d980310ae2) (w 0xae42d3815902ce 0x112c2d284a50c06 0x17ec2f986050bee 0x17d410c85890c1e)) (q (w 0x56421140318b42 0xae414980ef0f12 0x183c25286030b2a 0xc42d085f50b12) (w 0x197c2cf40318c22 0xfc0198045012e 0xc42fe85890c1e 0x1282019c4a50c06)))) (q (q (q (w 0xb5c1fd873b11da 0x1824044844b0b0a 0x129430185890c1e 0xc42fe82b10476) (w 0xcd4215831881cb 0xacc07288590bfe 0x17f42c4860f055a 0xcc25286030062)) (q (w 0xe6c22340338c22 0x17dc14984c281cb 0x34c0ab804501ba 0xacc157823b0fce) (w 0xb5c2bd873b01ca 0x183c30483f9008e 0x17439740e58b12 0x1624307833504b6))) (q (q (w 0x8ec166879b0042 0xacc3a785ff055e 0xcc011801d01ca 0xc626180310bfa) (w 0x1294301841b054d 0x11c018839b0c22 0x8c01085890c1e 0x183a018c033003a)) (q (w 0x42c3ff40338a72 0xe9c22b40e587de 0x1d401780988217 0x46409083888133) (w 0xa2c11c41198922 0x8c41a68924842f 0x26605980988433 0x85a12dc1670b9d))))))) (q (q (q (q (q (q (w 0xb9c10bc24b0c62 0x22b435d42938b52 0xe2605b841e854f 0x14921d3c1c50859) (w 0x15c18c8373056e 0xb4c3b782b5067a 0x56c0e783fa856b 0x73e25286e482b7)) (q (w 0x188a15bc3450419 0xce41b1433d850e 0xa8618a82a0868b 0x8320cdc19b0f49) (w 0x1b8c24e83dd057e 0x1afa15fc6e50946 0x1d420e7c2bf039e 0x119426542bf82be))) (q (q (w 0x28c1d78534862b 0xb96032809b05ca 0x1ed21b1c383039d 0xbf21c1c37306ea) (w 0x26217ec09701d6 0x914459409980ce 0xc7a122c7070472 0x170c34386eb11d6)) (q (w 0xc7e02280850d7a 0x1a5a1eec84d0c99 0x11840e7441b87b2 0xb6c1db844d0847) (w 0x112e2c383a0876f 0x45a226c4a50dcd 0x3f607e81790382 0x191a08bc05d0589)))) (q (q (q (w 0x73a0bbc1770056 0xbac0e742c58faa 0x62e224818a85d7 0x73a0c0c181039d) (w 0x116c0e7445d88ba 0x117e22f81ce88b7 0xf1a1e0c3c1039d 0x11540e743c78892)) (q (w 0x9fe13f81ce88ab 0x73a173c2e7039d 0x112417942e985d2 0x6160c281ce85e7) (w 0x73a230c46f039d 0x11241e2446f90aa 0x12462cb81ce878b 0x73a24ec8c3039d))) (q (q (w 0x23540e744c39102 0x15f638f81ce8ae3 0x73a2a5c54b039d 0xd640e7458591ba) (w 0x90e224824286b3 0x21f22c4c8cb039d 0x112448145958892 0x16863bf81ce8b2f)) (q (w 0x73a2d2c449119d 0x1ea40e7447988f2 0x16ae38881ce8b4f 0x73a2d6c8fb039d) (w 0x225c0e745af917a 0x99613281ce8b67 0x73a185c30b039d 0x11c40e741838306))))) (q (q (q (q (w 0x10ee21d81ce88e3 0x73a218c431039d 0x1c6c0e744cd899a 0x14de22485368b6f) (w 0x73a1c8c391039d 0x23940e745c19176 0x10fe224843e8b8b 0x53a231c463039d)) (q (w 0x11240f7414f8892 0xe76224839c83df 0x432181c303039d 0x105c0e7410d8892) (w 0x25604a81ce882f 0x67a2e3c883039d 0x101c0e7419f8892 0x172e45181ce880f))) (q (q (w 0x73a1d8c4490761 0x112447b417f82fe 0x175622489228ba3 0x73a140c4490501) (w 0x112406545dd8f7a 0x97612e81ce8197 0x73a149c293039d 0x9b40e742198432)) (q (w 0x73e1de81ce84db 0x4aa1dec7090481 0x462224c0470a1a 0x236c2d282eb0a3a) (w 0x4040b7451d80fa 0x7d410380eb0f1e 0x54c090803b00fa 0x4840fa81f90076)))) (q (q (q (w 0xc5c46b415380fa 0x46436885190f46 0x128c45780310202 0x7ec0a9807b0412) (w 0x4840fa85630a3a 0x3420a9c07d0076 0x18f20b4c16b02d2 0x1d43e7416b8076)) (q (w 0xc5e0528030840f 0x1ec228cc1c50bb1 0x147602088590046 0x64a285c50b035d) (w 0x34c1a345638946 0x16d402882508b4b 0x1894360860f06ee 0x1f2a028c66b0d9e))) (q (q (w 0x95c221425187f2 0x1bec3214257888a 0xa0a2dac6690cce 0x17861b982838586) (w 0x178217ec0af05f9 0x10bc18c805703fa 0x162c16f45e187f6 0x4fe09f821085bf)) (q (w 0x2402108c10f0735 0xf040a145ed8286 0x46e08d87b08287 0x1aa21ffc7ab07fd) (w 0x24240d54495892a 0x129424841ab835a 0x36170800c835b 0x1144191819708d5)))))) (q (q (q (q (q (w 0xe82038c17d00e2 0x1d94343417d83fe 0xc8e26385c2832f 0xeba228c1d301ed) (w 0x71407b446b8056 0x25c2f1864d0b86 0xb86170874a81ef 0x17c210dc1c70435)) (q (w 0x179a248c6570932 0x129436a40af815e 0x2ac075881c8933 0x33406480cf0392) (w 0x61c2ee41c98bce 0x2bc19f44c7819e 0xfba2f3c4990d72 0x57c1ea83d30b4a))) (q (q (w 0x30c25986aa8b4b 0x35c06f849f070a 0x7ec0fe81ff0c0e 0x6cc1ad83f1068e) (w 0x1b2c08a85a511e2 0xf241ec83d30b46 0x1ae433c861f07ae 0x17740b886650932)) (q (w 0x33c064804502be 0x22435c40c3819a 0xf4c1ea87690932 0x30c25184c701af) (w 0x71c19a820c8187 0xc9c14180b081bf 0x7ec0fe849f06e2 0xf64106842f0676)))) (q (q (q (w 0x19e430f83d70792 0x163436884990d72 0x3340d480c9019e 0x128c06b43c98946) (w 0x19940e483c90c9e 0x93c0f081da81af 0xdc41c288f10d56 0x161c069849f07de)) (q (w 0xb341a3860703f6 0xf641e9835b0bce 0x126435c83d707aa 0x33406780c902be) (w 0x2220edc045022a 0xd1c06e864f0946 0x57c24c86b907b6 0x132a0f0c045022a))) (q (q (w 0x8ec15c88890ee6 0xfbc1f6868b01a6 0x1aac0f086c70c62 0x126435c83d507a6) (w 0x76c34e8045022a 0x7ec1c2849e83b7 0x76c1ad85e70c0e 0x1142d1815f0d96)) (q (w 0xf5c1ec83d301ae 0x30c33284990d72 0x33406780c90f6e 0x58206bc1530187) (w 0x5842c641538ed2 0x1a2c247890d0da2 0xf4c02b8397065e 0x126435c83d507b2))))) (q (q (q (q (w 0x33c064842d037e 0x11c2a681c9019a 0x1b520b0c0d7008a 0x7ec0b08371093e) (w 0x72406b804506c2 0x11206bc3d707b2 0x37c1b0864f02a6 0x128c30386d10152)) (q (w 0xf4c24f81fb0416 0x1ae41eb83d507b2 0x35c3d980c30932 0x1edc06480cf019a) (w 0x33c06680c906e2 0x32406785728187 0x15c06b8499019a 0x30c24c86b90daa))) (q (q (w 0x2be24c86b9015e 0xa6c0bf810d05e5 0xa0445282928187 0x64c21640c987b6) (w 0x33e1d98412819b 0xaa417940d7864a 0x1e4418280d7021b 0xfac23c40d7815e)) (q (w 0xbc42ce8157030e 0x1f42098817003e 0x129425383b30eda 0x35c173804105a2) (w 0x159206bc0af0f22 0x17406781538476 0x1e44173803905b6 0xecc3d740cf815e)))) (q (q (q (w 0x16e420085d882c3 0xb2427d880f1122 0x104a0c3c04500ba 0x129c0c341c9864a) (w 0xb4406b816100b2 0xc9403340cf819e 0x33c01e82af01af 0x13e43ef8508819f)) (q (w 0x222c39582310146 0x30c42e82ed013a 0x1942528247007a 0xb42844161819e) (w 0xf427c809d036e 0x12941d987af011a 0x1e44182830905a2 0x19401c408d815e))) (q (q (w 0x46c07783f2830f 0x2340b041db82aa 0x1ec2046c0cf00ca 0xbb2067c04103b6) (w 0x1f7a043c0af010e 0x21c118823505b2 0x30c0db809d019e 0x19404680410746)) (q (w 0x1dbc24d86c2819f 0x10ac159848d0a2a 0x10d409d849f09f2 0x1140c380250252) (w 0xc1c16580650186 0x274024808d060a 0x2bc0758707019e 0x8dc24d86a8804b))))))))) (q (q (q (q (q (q (q (q (w 0x143428a85430ede 0xacc27c856d091a 0x57c09940498856 0x1aca094c08d0cc2) (w 0x128c09484db00a2 0xc401282670092 0xacc022818705b6 0x3ac21580650186)) (q (w 0x1c1c17480cf011a 0xc14032810d015e 0x1982012c0af0e0e 0x153424682030402) (w 0xa9429f879d0a2e 0x168411d84a30e82 0x208417980310562 0x17401287cd04f6))) (q (q (w 0x33c022818705b6 0xb2c03280c30566 0x2bc04680eb0856 0xa9413b8128804b) (w 0x17425180310e82 0xacc022818705b6 0x126067808d0856 0x1d9a028c42b0329)) (q (w 0x130435e815f022a 0x12427c80510936 0x104c17984cd0476 0x1fc1788021003e) (w 0x10ac012806d0126 0x1140c3808d01d6 0x19406182b3019e 0xbb403f8086804b)))) (q (q (q (w 0x19404680250fea 0x54c1574025807a 0xf40c382db00ba 0xed42414025804a) (w 0x19342f181c50046 0x1242024c025011a 0x1740d781930946 0x37439a85e880a3)) (q (w 0x10e40c9405180a2 0x12ec0288087885a 0x141c023850d059a 0x1ee2028c03d004a) (w 0x208c131851d05b2 0x13cc0d74093921a 0x69c048880f06e2 0x1640ec805b107a))) (q (q (w 0x1ee42ce816f0172 0xacc01e851d0202 0x69c09540c385ce 0x57c02381030a1a) (w 0x914061804501e2 0xf1c22a82e70526 0x1d3c06480d30126 0x23402e805107b6)) (q (w 0x2bc01e8321004a 0x8413880170046 0x94033804904f6 0x234c01280d68093) (w 0x72403340498092 0x9602480a3004a 0xd1c16481770fe1 0x14605782388093))))) (q (q (q (q (w 0x342046c0af0ae1 0x2bc4824093815e 0x32605783588187 0xa32067c0af0555) (w 0x2bc41f40d1815e 0x3c6057830a81af 0x118a080c0af0b81 0x2bc04a410d815e)) (q (w 0x4a6057835e812b 0x83a099c0af0271 0x2bc0744139815e 0x54e057825c81d3) (w 0x5a208cc0af0231 0x45420c40af815e 0x19641138223008a 0x5a619b85da82c3))) (q (q (w 0x5be2d480250e79 0x5de33a831d0bb5 0x176a061c0c302dd 0x61e338838100c2) (w 0x65611282271065 0x9d20d3c3390bb5 0x546112822302a2 0x19fa0dbc4a50ce9)) (q (w 0x129c33a41c98946 0x76e251868083b3 0x1a040af84a502ed 0xd142ed41778c56) (w 0x19d423286f283c3 0x196420181948417 0x19c411081e0832b 0x4e61e0813883c3)))) (q (q (q (w 0x43c20c816b0cf9 0x89c11180410c76 0x19fa107c1770352 0x76433f423983b6) (w 0x215c29882970de6 0x88c11082cd05ae 0x19ec107866f044e 0xae4054814883b3)) (q (w 0xe1433a85fb0de6 0x88c110837106fa 0x47c08480928293 0xf040a181230306) (w 0x5bc12580ce8213 0x129433a86f30cde 0xbac0ec82230442 0x14cc29e81c903c2))) (q (q (w 0x20c33940cf85a6 0x88c1ae806d04ea 0x15540494083844a 0x43c34084d50196) (w 0x88c041867d0832 0xb4c2a381a9044e 0x894113856f02ee 0x12943404083832a)) (q (w 0x14cc37986750197 0x884041866f05a6 0x1cac2fd40838446 0x88c13a806d00de) (w 0x16240c3406f844a 0x151c29e806f0ce6 0x42432c83c105a6 0x6a40bb81d90106)))))) (q (q (q (q (q (w 0xf04244817680df 0x19d2084c1d90106 0xa8c379802900de 0x88c11081090cde) (w 0x45a037c2d30a66 0x19640f18151038e 0xddc33785fb00f6 0x19fc25286750de6)) (q (w 0x19cc13a82370946 0x19f420c8681019e 0x14cc2a3808300de 0x89c111822105a6) (w 0x1642037c177044a 0x88c11082b902d2 0x7a203dc671044a 0x884166879b02d2))) (q (q (w 0x32c33a8083844a 0x52445340cf8ce2 0x42606782eb0d02 0x19bc13c807f08dd) (w 0x1712067c0cf0212 0x194322410980ca 0x1ec0db411780de 0x191203dc681022e)) (q (w 0x1ee03d806f02fe 0x6e40818205082d 0x105a08bc4c3030a 0x45c21880930412) (w 0x6140dc81030d02 0x1bc322807b0986 0x88421282dc80f7 0x430b86770456)))) (q (q (q (w 0x69c06786730452 0x79a000c6710472 0x28c2a385fb0402 0x27c0a8820700da) (w 0x1ec32c806511b6 0x433780cf0ce6 0x19bc01f806f0c8a 0x40e03d8160807f)) (q (w 0xab433d82b30005 0x40c33e827b10b2 0x76c33f80010cde 0xf401f862b02be) (w 0x145c2ac40018cde 0x17ec2dd854902ce 0x1b405a80b704ea 0x88c032875d013e))) (q (q (w 0x19cc03d8659044a 0xe0378645019e 0x1742a283990141 0xc3388565059e) (w 0x19cc11282230442 0x88c110820b019e 0x119415140038002 0x88400080030052)) (q (w 0x57417240018446 0x218419788db0c56 0x28c05985bb0576 0x8843ae809b0052) (w 0x1bc32280650446 0xebc164400380ea 0x19bc020862b02ba 0x28c3ae80290006))))) (q (q (q (q (w 0x1d404d80b30b76 0xe037864500ca 0xe00180830ce1 0x19d201fc0b3083d) (w 0x89c2b340038006 0x60b88001044a 0x1ee11382210a05 0x19ec3d2842d0c55)) (q (w 0x6f40df80d300f6 0x19c403280010372 0xc2fd80a90106 0x32c33a806f0c8a) (w 0x1fb4252818c8003 0x8c404640038782 0x106c21984a70192 0x4141e0845b0846))) (q (q (w 0x1be16283630afa 0x1ee11884a70191 0x10140da839f08b9 0x1ec17680510656) (w 0xb1402a815300de 0xc2be83630782 0x1ee11785a080df 0x4f423884310816)) (q (w 0x4141e0806f0046 0xe00183630afa 0xbb425284a70119 0xf0402a80510492) (w 0x9ec2d3406f8006 0x20e21b80c50816 0x15426682c505ce 0x129c1e0806f0462)))) (q (q (q (w 0x6d42f685ae8153 0x31419487ff0816 0x133416284370106 0x152c118805502a6) (w 0x2a425383c100de 0x8c2c24055894a 0x8d42d0406f80aa 0x154037841d094a)) (q (w 0x31c0c089008107 0x192c09e40a98782 0x2a61e084070152 0x102c07280c70e45) (w 0x2a61e080a904be 0x11e42db80c70de1 0xc940c681270152 0xf04253808d049a))) (q (q (w 0x1bc20e84a50006 0x1ea001c08300aa 0x154037841d094a 0xf0437c805080ab) (w 0x20c03780550006 0x1561c788a68007 0x80a037c0b311c1 0x1ee023854d0992)) (q (w 0x1ec24d82c70645 0x1482041c0470a9a 0x2094050408d814a 0x38a052c3c1104e) (w 0xff405d800b00c6 0x156c06083df07ca 0x8fc292851f09c2 0x2e000826904d6))))))) (q (q (q (q (q (q (w 0x1cfa031c2a70d3d 0x408840a9828e 0x30600083548167 0x1492062c0010459) (w 0x425540c98002 0x1600080048197 0x11b2067c0010691 0x414140e38002)) (q (w 0x40e00082b481cb 0x1782082c0010705 0x1f408c40018002 0x45e0f784168223) (w 0x1fc1fa802506dd 0xbac1b5411984f2 0x574015814a823f 0x6fc27384168247))) (q (q (w 0x11ca093c1dd0cda 0x43c090804502be 0x34c0fd807d03f2 0x61409385ad082e) (w 0x28c0c287c48243 0x20e43c941218242 0x17c403081278d4e 0x153424d413d8d4e)) (q (w 0x526353852d0287 0x99c3e4856909c5 0x1cc14e80450052 0x4841e281490726) (w 0x1a9c11f83db0576 0x1c209ec13d0cae 0x14062800b0b16 0x161c19983310626)))) (q (q (q (w 0x136c18c80e30e76 0x1ad413482d7059a 0x1cc14e80291182 0x4f433684650726) (w 0xaec31386d300ba 0x1609386a7047e 0x2e03e807509f1 0x1dbc137887b0465)) (q (w 0x1c628685150f3a 0x16ba039c0cb0961 0x4942b040c58782 0x51424b82948197) (w 0x32c13e807f0076 0xcbc18c40cb896e 0x64412c83ac824b 0x153410e821f08b2))) (q (q (w 0x66c47141278a1a 0x111409b8126827b 0x13dc0d74145888e 0xcac2ea832c8293) (w 0x55c083813282a3 0x13e41b2410782aa 0x54e197816e8267 0x55604b80eb0855)) (q (w 0x12943b580ab0b9d 0xc5c3b5415d82aa 0x5760aa815d01d6 0x142a0b0c4b90191) (w 0x2418d4169838a 0x8fc0314007800e 0x6c40b883b68013 0x3ea0bbc0dd09ae))))) (q (q (q (q (w 0x7fc10e418183fe 0x3427881048307 0xc6429e806904a6 0x3f2006c2d300ae) (w 0xe7448e4069842a 0x416161831881fb 0x11d20c3c10711c5 0x1acc36d86df0572)) (q (w 0xd5c0d541958d26 0x69e24286ce8337 0x4f6077813d030d 0xe2046c1d30119) (w 0x15fc2e1415382a6 0x6ae2528694830f 0x6de197816f0cb9 0xe20dec3e90859))) (q (q (w 0x726197833502de 0x19ac21e820d0cc1 0x111a0dbc1b703b3 0x112093c2b9024e) (w 0xf3c221413d827a 0x45407d41db879a 0x43c21982c483bb 0x34c07688890126)) (q (w 0x15ec09340938876 0x1e2c02f820c824f 0xae42cf41e18d26 0x3f607e804483c7) (w 0x7fc0fe81650335 0x14340c1812683cf 0x7a603687668307 0x153434a83970d85)))) (q (q (q (w 0x78c33041ef808e 0x122c33041e38cb6 0x826023854d0cb6 0x22fa00fc01f0735) (w 0x86a105c3cd079e 0x20040ec41e783ce 0x1ce0fe807283b3 0x1b9a106c0bb1111)) (q (w 0xcec060420f838e 0xae41c38397072a 0x18840ee40c18416 0x79a0eec6d70d8a) (w 0x5e419381c7034a 0x143436286210ca2 0x79e16684bb008e 0x1052002c0050b9d))) (q (q (w 0xcf2089c113026a 0x85416a8447026e 0x4d61fc81cd03a2 0x74c2f285d30bd2) (w 0x17cc3028134826f 0x4de20681368417 0x133c14b800f09b9 0xee4128811302be)) (q (w 0x17ac2f285d30bd2 0x3e0e681d303a2 0x10b2089c18d0089 0x214a0c6c361026a) (w 0x43448b41cd85d6 0x5060a080448437 0x40617588690201 0x87a110c2b90d29)))))) (q (q (q (q (q (w 0xae432d416582ca 0x5960e18164843f 0x252111c4a30cd9 0x256117823106a6) (w 0x10fa112c7dd0089 0x51419f422783ae 0x85a0a2c0470af6 0x5be1ed816f069a)) (q (w 0x54a082c3410209 0xb4c3b780570342 0x54e3a4838680af 0xdd41b9810507c1) (w 0x1a1434983b907f2 0xb3442b868d0d12 0x1dbc25783968343 0x90c0b7421785a6))) (q (q (w 0x17c417086b482df 0x1ad415e83148453 0x8ae2e786950fd6 0x112116c0610bb1) (w 0x3bc022415782ae 0xee01d804481df 0x11201ac0350089 0xefc02240418082)) (q (w 0x8ce0a385948463 0x1fb211ac78d0089 0x1e240224237828e 0x8ee3e880448473) (w 0x112121c7db0089 0x1ee402242458fb2 0x9263e78044848f 0x112079c14701e5)))) (q (q (q (w 0x1224022424d8eda 0x5b60a3816c849f 0x112128c28f0089 0x218c02240e981d2) (w 0x9660a3850884a7 0x11212ec53b0089 0x205402241118222 0x98e1c4804484bf)) (q (w 0x1120a3c147063d 0x46c02240af815e 0x5ae0b580448237 0x112103c2070089) (w 0xfc0224267919a 0x32e0658044807f 0x112083c1070089 0xf44104045844e))) (q (q (w 0x34c0ac83a4844f 0xb2427d850507f6 0x9ae020880f04d3 0x5740d480cd02d5) (w 0x59c01a85cc84df 0xde213ac3fb04d2 0x19ac33386611002 0xc213bc1a9087a)) (q (w 0x6a406642798402 0x9f608783aa84f7 0xfe40b382bd0979 0xa06333865b0b72) (w 0xe94069822d035d 0xb2427d83fb02b2 0x9be251826e845b 0xa0e1e883cb089d))))) (q (q (q (q (w 0x8b40b380350b71 0x14340cc422d87f6 0x6a40b5428d808e 0x5ae0ae826f051a) (w 0x14fc0e280610a4d 0x5e436182290be2 0x36425c42298cda 0x13640e5850503fe)) (q (w 0x11c2868103038a 0x161c14182c909f6 0x1ad42f88179059a 0x40e18e85f081b3) (w 0x32137c4f909b1 0x9ac0db400d866a 0x20420dbc1a902d6 0x64c224827502ce))) (q (q (w 0x9ae07581a90632 0x9ac3d585990b85 0x9ae0d480eb010a 0x2c40c380a70061) (w 0x64c13440a7810a 0x9ac1ff80a7006a 0x82406580470a1a 0x97a053c1b70352)) (q (w 0x83c21740cb816a 0x29c25280cb09f2 0x3e405d819a814f 0xfec28281ff03fa) (w 0xa0c16484fb085e 0x3e60bc82cd0b0e 0x19aa053c15d014d 0x29a0c3c0a7034a)))) (q (q (q (w 0x7fc225419b834a 0xd8416681c30382 0x66c31286cf085a 0x29c0b583db081a) (w 0x29e0ae818702f2 0xfdc0d788750885 0x15f406981590852 0xc9411882450b46)) (q (w 0x29402e80c50326 0x5ac05383c10352 0x20940338248818b 0x6a40b580c50782) (w 0x29e0d28067814e 0x95a062c42d00cd 0xa240c3c1ff0c46 0x189402383610af6))) (q (q (w 0x70c0e0815f0d9e 0x29c33586c1018a 0x5ac03383db081a 0xf040894067894a) (w 0x19c05386e6818b 0x29e251806782ba 0x87c089c15f0289 0x1b0a0cdc6150cb6)) (q (w 0xa0c03486270306 0x1a5407c84bf0b0e 0x5e402382c9059a 0x6be28c842c80d3) (w 0xd840b281c102f9 0x5e41418627085a 0x11c166850d0b0e 0x6bc23d83db081a)))))))) (q (q (q (q (q (q (q (w 0x574053806702d6 0x6be053866c82fb 0x19c0b5804102dd 0x8a401c416f8232) (w 0x5f4053811902de 0xae4089806882df 0x19b420686270d2a 0x29c0b783db08f6)) (q (w 0x29c361816b00ce 0x1a603384a702ba 0x61a053c3c1049d 0x10b40b2828903fa) (w 0x189c369815f06c2 0x44e023857b0a1a 0x103405386c3035e 0x19c251847b07b6))) (q (q (w 0x312053c06902d6 0x5ac03380690946 0x1b0c089819a80d3 0xf6c20680a700d2) (w 0x5ac03384a308f6 0x19e0ae8067094e 0x1a633684a304ed 0x1b403c827906c9)) (q (w 0x1742b18890814f 0x43c171806d0476 0xb2427d81a904ba 0x1a3c06086d6818b) (w 0x15ec2a686bd0dbe 0x29c1b540c1808e 0xb342c3845305b6 0x79c36d40a782f2)))) (q (q (q (w 0xe1406a83fe8227 0x44c1dc80a706e2 0x11c28681a90182 0x128c0338069018a) (w 0x14c0b18072814f 0xfec21780bb01c2 0xb2427d85051122 0xb342c381790506)) (q (w 0x14e023850d02ca 0x1acc067823d0629 0xae40298481038a 0x11c2a681a108b2) (w 0x113c22982f90506 0x23bc0bc82cd0b0e 0x44c1dc82cf0ad6 0x37c0ca40738352))) (q (q (w 0x14a039c0d500e6 0xee422980730f56 0x161c0d480c10226 0x29c2518179059a) (w 0x1ce0348067018a 0x29e03680790265 0x11c2a687a1072d 0x161c1dc845305b6)) (q (w 0x1b7434a8179059a 0x1cc05381190dc2 0x1cc361806900ce 0x2442ce805a814f) (w 0x541d287f506d2 0x1fec06982350046 0x8ec01f805d0362 0x79403681fb09f2))))) (q (q (q (q (w 0x10412e810f05c6 0xb2425f84fb0352 0xfe039806902f2 0x189c36e80d90d29) (w 0x1a403980a7007e 0xfe0ae80730d86 0x1ce3368069894a 0xee4229820f00a5)) (q (w 0x44c0bc82cd0b0e 0x1b8401f84a70352 0x574039806700d2 0x134c0bd82de807f) (w 0x222409780070166 0xff424681c1029a 0x19a421680dd07f2 0x198c33384410b6a))) (q (q (w 0x11c28681a90c2a 0x161c42b82c909de 0x1e01f8067059a 0x143439a80670bd5) (w 0x1412029c03f008e 0x6cc06e8553042a 0x128c089406982f2 0x6a4003805300d2)) (q (w 0xfc16484fb09de 0x14e336800782ba 0x14c37080690db9 0x13bc27d803f000e) (w 0x822003c0670592 0x8b401c8537094a 0x19c1e381a9087a 0x3e201fc4a3000e)))) (q (q (q (w 0x16c2029c3db101e 0x128c02940698482 0x62201fc007007e 0x57401f4053894a) (w 0x3e2039c66d007f 0xfc00383db09be 0x832003c15d00e6 0x128c13d403f817a)) (q (w 0x11c2868199000e 0x1982003c15d000e 0x12940d484a303b2 0xa2c06140738cda) (w 0x2ce02080a78496 0x14e336805300e5 0xac15e8411053d 0x952039c123081e))) (q (q (w 0x16c205ec60f0402 0xc407585c3056e 0x71c193852102ce 0x4aa060c0470a1a) (w 0x6a405e80eb0dfa 0x30436080470a1a 0x128c05ec15d00a6 0x72c1a181608183)) (q (w 0x17c417d837502c6 0xacc05883190206 0x6a42c482350d6a 0x189c1e18053000e) (w 0x11c28681650da6 0x392061c0c100ce 0x72c3a5847705ee 0x40c2f888390b7a)))))) (q (q (q (q (q (w 0x14c06180c58072 0x14f4023854d0a1a 0x304369862705a6 0x3ac12d81028187) (w 0x1c0d48589042e 0x30c34a80670786 0x1a541c388390182 0x312003c0c10186)) (q (w 0x1c05e80530166 0x153428686d30c4e 0x304169853d008e 0x17c4075826e80cf) (w 0x1a540c181670b9e 0x14c313804700ce 0xf6c05e847b0182 0x1e06086c3000e))) (q (q (w 0x1c0af80c10205 0x1e0ae80c10d86 0x32c27c4053894a 0x14c1078007085e) (w 0x1a033c007094e 0x6943734007894e 0x1e003806700a6 0x1b84029c0730b9d)) (q (w 0x1e0ae800680cf 0x1ce2e480ab0bd5 0xcfa055c0070cad 0xc4100852f0422) (w 0x2ce00380588063 0x1940e9865306f5 0x1aa205ec2070bc6 0x1c2405e81190062)))) (q (q (q (w 0x2cc04486610d82 0x80c33040318082 0x1454280876f03ca 0x5c40fd821d0a1a) (w 0x41c02d82530122 0x2e41b4859d0fea 0x5643a482b30096 0x43c00a888f049a)) (q (w 0x99c11283a500ca 0x2cc077813d0486 0x2aa018c0310082 0x30601880bd8946) (w 0xd42061c4a30281 0x1b427c833f04fa 0x104032875d040e 0x8ec02e804e818b))) (q (q (w 0x31401c86c305e2 0x128c169866d0a7a 0x13e06080310232 0x2e2062c11b01d1) (w 0x1d7404f820704a2 0x213a04fc04100ca 0x117c05c8461071a 0x2bc0ab8025036a)) (q (w 0x5c138823b027e 0xbc412380c50046 0xf0c238809f098a 0x2cc25181190186) (w 0x5e018804f0082 0x2e402d813f0121 0x12c3fa859d06d2 0x894126888f002a))))) (q (q (q (q (w 0x1041338157074a 0x5c06080ef0946 0x129c00bc15d0062 0x5c25281408063) (w 0x16e41f485988097 0x16e2528016809f 0x10bc373800f067d 0x15ac02d84f90cda)) (q (w 0xc416682cf10ae 0x12c00b80070196 0x194086855e801f 0x8c1f182f48063) (w 0x32c27c8031098a 0x2cc00784a50082 0x3f2007c15d002e 0xecc1264031878e))) (q (q (w 0x1040ab8267111e 0x3c00b80b301de 0x1adc0c686ba801f 0x13bc01f80470af6) (w 0x19411940178592 0x10600780b3044e 0x86a00bc0170d81 0x22400b822700ca)) (q (w 0x104059800f081a 0x1b5a00bc15d007a 0x11c2bd86c9031a 0x10616484ef007e) (w 0x12e21681d30ed5 0x1943ae830d0151 0x24601482be80b7 0x15d2020c0410dbd)))) (q (q (q (w 0x16c02586bb0e92 0x5c0208089037a 0x1b02025c0b3001e 0x2cc044804b089a) (w 0xdc048804e8097 0x10416484ef0096 0x7c201bc00f002e 0x28c0398041896a)) (q (w 0x1d4021404b8d7a 0x25c07586028087 0x244c020802c809f 0x10c2948201009e) (w 0x12c051809d00da 0x2cc01b800f0112 0x4c200bc03d002e 0x11fc1b38409050e))) (q (q (w 0x15742bb83bb089e 0x161c07384b903be 0x7fc0e8857b09de 0x11c16482cd03fa) (w 0xb60af8361085a 0x10b427781fd0301 0xde0af82c906c2 0xb2020c1bd001d)) (q (w 0x164c27781a7007e 0x72420680470592 0x5c1ed800f000e 0x1adc30e802c8087) (w 0xf6c00780070086 0x10e020840d002e 0xe4401288250e5d 0x10341e084a904fe))))))) (q (q (q (q (w 0x56c2f74025802e 0x161c0ef804b8742 0xb3401b81fd03fe 0x10c367862506c2) (w 0xf6c00780070082 0x9600b8025081a 0x1af4021c115006d 0x13e00386b70c3a)) (q (w 0x1b3c312870f006d 0xdcc0c780c880db 0x1abc082800106c2 0x13bc01f8319050a) (w 0x69c01f80430592 0xb2402b859309de 0x3c0038041008e 0x72408c802507b6))) (q (q (w 0x13c3304001802e 0x4036866a8083 0xf6c00780070082 0xbfa000c025002e) (w 0x1b4c0164025800e 0x3c003866d0c4e 0x4252840d07b6 0x4e40014043802e)) (q (w 0xe00080170086 0x1b8408a86d3006d 0xb2427781bd007e 0xc1ed800f000e) (w 0xe0008017094a 0x6001844d0001 0xe05187ad0855 0x10e4000c15d0001)))) (q (q (q (w 0x128c0004017800e 0x13e11180008087 0x89c01e800b0eb9 0x3c02180ab06c2) (w 0x16c41c807a8017 0x13c370803d01d6 0x3c361836109f2 0x2e00580170086)) (q (w 0xd8427c80eb0105 0x2c01e80a70072 0x10c00786c30002 0xa005c001094e) (w 0x40058003894e 0x2e07785968003 0x782007c08900ca 0x2cc00781530002))) (q (w 0x59c03785ce801f 0x6fc21783fb09f2 0x19418c832f033e 0x3c25180450752) (w 0x19400580b300ca 0x128c00082210166 0xb801e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1695930),(1,16711802913),(2,76170222490760163394969632),(3,1523767),(4,69521499733005453788569671),(5,67707778836103688010186784),(6,2454456319082185944647827542622240),(7,74961665795184789830352928),(15,10403037233),(18,15101018294),(19,8486511180284925698087),(22,20106906175825392146284183853100974112),(24,74962034932767285687771182),(25,136349911293980),(26,9731956782),(27,252569993336666962727736197152),(28,1753174),(29,1171502),(31,20267261987),(32,70730425426526440826200096),(35,413),(36,69520835506133846121111594),(37,33799990819036393705407620793878116489816516608032),(40,14228750536),(41,911224825362946110660528431151),(42,76170591763471540606828700),(44,1490998),(47,113257818472505),(49,1035951073959657561),(51,911224825362946160141034709039),(52,1657403834689511448),(53,927841585306673206),(55,118209782194321),(56,794823699591872109683300106262),(66,123159127916625),(67,100059182391328),(68,136354878382177),(70,1441218405171699737),(73,747792256957470458108305096751),(74,9187519000632232583282),(75,15033565217),(76,117659959271569),(82,129208119640178),(86,11476926618),(88,53332488618016),(89,1523894),(94,16711631030),(95,856720401243413320762238025787),(101,15100780590),(102,136351656042528),(104,121510599155912),(107,842273747646120104),(109,175925887434799),(113,15052993577442018517068),(117,1286289),(119,127005875298350),(120,986406526230118514),(121,126455112851503),(122,100954604150800158440407054),(123,1008906381753581615),(125,411078048925822023393198867443441444667426),(128,581901340000777810079151997042),(132,120410953146482),(133,3579064710501329395744),(136,1531950),(139,120409141239991),(140,1794255),(143,990912328974418034),(144,138551015956594),(146,119303521828896),(147,8356649893145104130266348722077728),(148,139100771770536),(150,118209782366265),(154,911160442831256894226009890850),(155,13577862110614619922489),(158,1040432129304018990),(161,15201252077174920970272),(162,297136440615920120723518275616),(163,579423646275164624718456545322),(164,1364621477110136854),(167,8486484176836486152307),(168,981902929555538035),(170,1835041),(174,33),(180,30239120105494),(182,12148154415),(185,3837359664879322390560),(186,15101288593),(187,7261870192064704909931283600498710),(191,102816619053134),(194,102816619585650),(197,102266662445171),(201,16644489273),(203,1008923978100318286),(204,1441290422915031072),(205,510087515663866751697553842208),(206,103916131229862),(209,1121499123901980838),(213,15101182030),(214,9150602997785010258034),(230,8486488680436113522802),(231,8671010163818981802098),(237,24696889392),(238,411099983824577139094696388581190034382892),(241,67707446794713657155903520),(244,5718760911266417819680),(245,6973639401789924311054),(246,1121499123834839191),(247,1135030265224855584),(258,1139535512979595432),(259,10537320494),(261,911171021485594356890724671516),(268,9187514494833447780466),(272,138552290320465),(277,76170813119893522529214551),(280,15771942958),(283,1040455772025569327),(284,11812519982),(292,10335993902),(300,79168864116768),(301,16912613425),(304,1540278906820018198),(305,123705394077742),(306,1049459124130234482),(310,8338910223695779127410),(313,120409074057386),(316,10469482555),(320,569514684613822460146735317024),(324,1855536377958367264),(332,14765744330),(336,100948589850123809736286222),(352,3579082729847909646368),(354,1062978720179241074),(356,432),(358,420),(361,428),(363,424),(372,120410819158130),(373,120410953375858),(375,103371275130819516299927622),(382,15033180193),(384,123705595445390),(385,118210050842738),(391,15772123323),(396,53332220182560),(419,26391433527334),(423,255041945181199821217651351566),(432,4026916896),(435,202317388120111),(438,9298068826046585380957),(451,53332220174368),(459,1585320401323024416),(467,30239724142617),(471,130872972157180921396854798),(472,1058448728984338547),(478,111230326025557510051192849),(481,15705358563),(483,15705333875),(494,1008906378532282391),(499,13872960416273547395160),(500,136351924568121),(509,3758489632),(516,6979977264),(523,103366643867762),(528,1035883995227152407),(533,15033663521),(534,3758481440),(552,544961395582771217),(555,175925618925600),(556,1585320401054588960),(560,136905641074802),(563,303),(564,9298001285247925452954),(565,1072111387911765720222245584913),(567,986406529451376754),(571,12986944724889504055321),(574,284755528844462396549617623062),(579,136354475016249),(582,175925887361056),(585,3209981194295912431641),(586,8265123215508995792923),(589,12987642788329774776352),(590,1058448729051447410),(592,11141234737),(598,12683960352),(599,1135026963334570077),(605,3449143),(614,1058472919582457970),(616,66194370657973198062354454),(621,544988887064903712),(623,16911900727),(626,120409141239978),(628,74961887246175770012672032),(629,3481903),(630,12617998496),(631,3547439),(634,927794854787211312),(636,138550948626493),(637,3547447),(638,614054529363309102598229131288),(639,3350841),(647,108203325485547936780312655),(648,927827290380279867),(651,3547457),(653,139103254282336),(657,8634004010904221769771),(661,9150593980134220038176),(662,3383631),(664,3481935),(665,3514703),(668,85770027606044),(670,3514711),(672,1657384043010449455),(673,3383643),(690,47834259308566),(694,1135030266030686301),(700,2029367053930090143766),(704,4464580488030868209689),(705,16711942240),(707,3449203),(711,3579082724899838877728),(715,837770147146154099),(717,12415631392),(719,544988886594871328),(725,1099002566443196530),(726,842274297670320242),(729,986407080079573106),(739,842273747041992818),(741,846779546565034098),(744,842273197286178931),(781,8043708243427744768027),(788,16711794766),(814,9150593984536695742522),(900,1117019166458323040),(903,9150639005135377129515),(906,1117010367815032890),(912,3383599),(919,13892796566),(922,1441182120482701337),(923,6774938888144136383149948715786287),(925,3481959),(928,136354474958935),(932,136354475982937),(942,118209782169742),(946,963883576465236046),(947,2213875027614258954266),(951,3514721),(954,4464575984981600755744),(955,747786513489713412628992614414),(973,3449175),(1015,3481969),(1029,123153423269945),(1033,2176931996571732779034),(1044,846818694760842776950768074774),(1051,14698561738),(1052,138552827191385),(1060,103367622207080622914215958),(1067,3449191),(1077,120410617782426),(1092,166029410254886),(1093,15100756113),(1094,1103503417425625244),(1095,13960339627),(1108,120409141239986),(1120,14698070158),(1136,118209782218897),(1139,9150512881256066572303),(1148,827018908129880225243969806383),(1151,120960977207453),(1159,113810192154769),(1160,1121530463204868153),(1161,10738704526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x88200bc0470285 0xe400b803d8002 0x3c251800b002f 0x19403f82488017) (w 0x1942cb80ef029e 0x3e003864d0002 0x1b04384874107cd 0x3bc11880308087)) (q (w 0x164c003864d0086 0x2c0078039008e 0x6ea005c00b0b06 0x19421681bf01e6) (w 0x78c15c8510801f 0xfac213870f0b3e 0x1fc010807502a2 0x43c0c580c7001e))) (q (q (w 0xa4069875d1112 0x4b427783af0376 0x10b41b082c9037e 0x57c05980650002) (w 0x31c079400f8016 0x49c03a85108043 0x4bc01083db0336 0x1d7406988890316)) (q (w 0x6fc01481bb0372 0x10b41b083af007e 0x11c16484ef02be 0x2cc03280010016) (w 0x196a007c00f08f6 0x1d9a010c0010a46 0x196c30d80210a22 0x2fc32d40318002)))) (q (q (q (w 0x1dbc194839705b6 0x143428a832f0a86 0x15b427c848d0582 0x2a022c15f0002) (w 0x13f2027c00109d2 0x64432e833703fe 0xe1c2cf840901fe 0x13c15c842d06c2)) (q (w 0x57c0078039000e 0x454016404f8016 0x1a4c30c8689006e 0x15e00080070cb6) (w 0x57c2cf86250289 0xf6c02b805b8572 0x18a2027c00b009e 0x13fc0ea40578002))) (q (q (w 0x11dc0a280e307fa 0xa2415c83870812 0x76c21683610322 0x1b60af80470af6) (w 0x1dbc277803f00ae 0x13c23d82d30592 0x2c003800f0072 0xa40af83ae801f)) (q (w 0x202c216404f80ca 0x2c00786c30a36 0x22401d813c8017 0xf4092400f80ca) (w 0x3c03284a30b66 0x15b2039c00b0166 0x128c01e80b1040e 0x2cc007806500e6))))) (q (q (q (q (w 0xf604480b2801f 0xfec295838700bd 0xe401d84a10e82 0xf405980ef001e) (w 0x128c00b403b8002 0x21a007c00f0076 0x1940e64017800e 0x11ac34a403b8002)) (q (w 0x11403785cf0592 0xec00084a300ca 0x57c0058017007a 0xfc0364017801e) (w 0xb4c164876f09de 0x11ec02b803b800e 0x3c00b8039007a 0x1ac2cf8654802f))) (q (q (w 0x3c201ec001000e 0x1bc018851103d2 0x1a4c010859f010a 0x2940af80010cb6) (w 0x2c007803d00ca 0xf6c007805b002e 0x17e05e8031802e 0xac1d7853501e9)) (q (w 0x128c022806f0b9e 0x19408480a500ae 0x3c018815f00be 0xae00580170002) (w 0xda018c03d001d 0x186432d80070042 0x24a010c0010d12 0x8400081cf08ce)))) (q (q (q (w 0xf6c000800b0d2a 0x12a404981ce8043 0x136c36f403d8002 0x3ec0878115058a) (w 0x15040c881ff0852 0x13bc3f7848d007e 0x155c2a883cd0a2e 0x42c22c817307d2)) (q (w 0xc401082b90e82 0x5c1ed800b000e 0x3c0af802b0072 0x11ec01d8057002f) (w 0x3c0158039002e 0x180c04685e2801f 0x10c2e1803900de 0x1fbc28b8593077a))) (q (q (w 0x1b0416b82c9008e 0x1a1c33080070c9a 0x5e00785830002 0xfea010c00f0b05) (w 0x160c2f186c103a6 0x1934077823902b2 0xae00b8007001e 0x1bc30184951025)) (q (w 0x29435e8115028e 0xc60af80650212 0x5c1ed800f0081 0x119c01e403b8056) (w 0xc401d80070c9a 0x193433080170056 0x4005800f000e 0x3e012800b8042)))))) (q (q (q (q (q (w 0x433583e90501 0x8600081aa802f 0x872012c4a70015 0xb2428b84f904b6) (w 0x98c01a801e8057 0x129427c802b043a 0x2c06582c90a2e 0xae0ba800a803f)) (q (w 0xebc180853911cd 0x40058065009e 0xc600f815f001e 0xbba010c0210015) (w 0xd605a837f00f2 0xd4307850f0415 0x4dc0ee4035847e 0x1c01080350db6))) (q (q (w 0x13ac023857b0016 0xb4c29e82d70e76 0xc401c81ff0322 0x57c1fd82590402) (w 0xac00b82c9003e 0xd2c1e181ac8057 0xbac03285b30202 0x2d41bf88fe8063)) (q (w 0xfe42c08068806b 0x144c29687ef0e6e 0x123201dc0010a1a 0xee00f803b04f2) (w 0x8401d84a50db9 0xd40188039002e 0x2c007802b02ea 0x8600584a70002)))) (q (q (q (w 0x199c1f487150ee9 0x804019402b8cd6 0xac018c361085a 0x3c05b88e101d6) (w 0x4d2015c00b003e 0xb5c3f786dd0456 0xc040184033894a 0x2c03282c9009e)) (q (w 0x3e0078017003e 0x76c01f803311f1 0x10b43f784eb0a62 0x400582d706c2) (w 0x3c01c801f02be 0x3e01280210056 0x10b40c8802d0095 0x4540ff82cd0b0e))) (q (q (w 0x1fbc0ed803703be 0x5e1b0815f05ae 0x23c3bb838b00cd 0x4c0758029099a) (w 0x5c4898019003a 0xdc018810f016a 0x13ac0ed803f07d2 0xb5c29981fb0fde)) (q (w 0x1c1698361085a 0x3c00083db0016 0x574012801f02be 0x1600286dc8003) (w 0x2003c0810001 0x1dc000400b80fa 0x4e0fa8000801f 0x200bc1f70001))))) (q (q (q (q (w 0x7e4000401983e6 0x860c28000803f 0x2012c11d0001 0x1394000402b893a) (w 0xc62768000805b 0x2019c0d70001 0x16b400040358b56 0xee20b8000806f)) (q (w 0x201ec4690001 0x4a4000403f8b8e 0x10e2e580008083 0x2022c3b10001) (w 0x5fc000404b861e 0x17e102800080af 0x2034c1a30001 0x1744000406b83da))) (q (q (w 0x1be454800080db 0x2039c1110001 0xc0c000407584da 0x1e6139800080ef) (w 0x203dc1170001 0x1434a40018242 0x243b240058d86 0x2601c856509a2)) (q (w 0x1ca03ec36100e5 0x574066407f819a 0x982041c0730103 0x21242f8408782ee) (w 0x1a2046c6b50dce 0x7a047c1d701da 0xd9a048c36f0046 0x1b2049c3cd079e)))) (q (q (q (w 0x7ec12c409f821e 0x20dc1928236814b 0x2a62b681ee814f 0xf1c0368023014e) (w 0x128c039802f0142 0x11601c804501d6 0x1cd4038847d0d69 0x17c441c82b900c2)) (q (w 0x1cc18886950d86 0x11602284a300b2 0x3dc05d81450d29 0x43c042815f068e) (w 0x128c1ed847b00da 0xe5a022c04500e6 0x8c34a86c306da 0x1dbc251806d01d6))) (q (q (w 0x27c024406185a6 0x1cc030815f008a 0x3e00780a8808b 0x128c0228049800e) (w 0x13e027875c808b 0x34c44440618592 0x6401e810f033a 0xbc050806b003e)) (q (w 0x94019402f81d6 0x8740fd80130032 0x23c164851702be 0x12012c073008a) (w 0xb242778061005e 0x1cc2518045004a 0x195a002c4a30092 0xb2428b80730332))))))) (q (q (q (q (q (w 0x43c00b40258946 0x1cbc06981b51112 0x10b40fd81bf00d2 0xb24277807306c2) (w 0x5540058025000a 0x5e03980cd000b 0x1cc1b081fb00f5 0x34341402f802e)) (q (w 0xf6c02d86930d0a 0x11c2bd80930112 0x1cc030842d090e 0x360178017000a) (w 0xc64159888f0025 0x1cbc02e87491052 0xd8429e81fb009e 0x1403982d30592))) (q (q (w 0x1600b800d0232 0x52c0fd810f0059 0x3628b84ef091a 0x160aa800b0009) (w 0x18c19b81770bad 0xe400484d1032e 0xb3442b82c909f6 0x4e11f80868013)) (q (w 0x1200bc4a50009 0x294025402f9116 0x243a017c02f00e6 0x129c0024033816e) (w 0x11603980cd007b 0x1a942df84510bbd 0x222c03386948093 0xb2427782d30a66)))) (q (q (q (w 0xbc00b80470af6 0x1cba017c073000a 0x234024404f80ca 0x1cbc02e82d30a7a) (w 0x13c01e80170232 0x140178033008a 0x16005815d00e6 0x1cc0e280130bd1)) (q (w 0x4e42b879b0976 0x5e2158099012d 0xbe0ae84ad0095 0x6400f802903d5) (w 0x1ca00cc0730142 0xbf403e401f805e 0x2222017c06f03f6 0x193401381c50292))) (q (q (w 0x1e4087802f0bc6 0x24039402f80e6 0x15e43264009800e 0x5c40ae80090bc6) (w 0xbe02e8073005e 0xae400482a108b1 0x342ab85350072 0x2603980a302be)) (q (w 0x242f184930c99 0x1cc0af801902e2 0x28c46080290072 0x2601780070136) (w 0x153c28b801308ad 0x1cc32b849b0592 0x5a2006c2fd0572 0x342f1864d004e))))) (q (q (q (q (w 0xd3c210400d80e6 0xa41ee82b90cae 0x57c006805d0142 0x24442c7400d80e6) (w 0x1441b880d108c2 0x25408f826510d6 0x1cc00382eb08de 0x14a009c15d000a)) (q (w 0x1c8429687ef01d6 0x143428986e1095e 0x660ae84570b1e 0x17c4013c1c50cad) (w 0x128c03980130032 0x1a5400f84a30d86 0x22c04e40138946 0x8c00e8055005a))) (q (q (w 0xbac237811f10d6 0x137c00c401d800e 0xa61d385e28033 0x74014801909e9) (w 0x4c10c84a300b2 0x7c039815d02be 0x9c0854013800a 0x174c0a24019866e)) (q (w 0x1a540af82b90032 0x3c00640198d86 0x128c00c83db0012 0xe4039847b002e) (w 0x20c25186950026 0x3603f8009894e 0x143406d81fb0061 0x1cc00680a3008e)))) (q (q (q (w 0xda004c0090326 0x1402080ed0b36 0x5b4008804c801b 0x84c1178291018e) (w 0xd41e1800d071e 0xba404580b9111a 0x7ec0488299013a 0x4ec011801b002a)) (q (w 0x1e403781550056 0x240108073000e 0x1dc0044007800a 0x3b402f400d800a) (w 0x10b40df80370076 0x7c00680750786 0x1c002800900e6 0x1c0028000800f))) (q (q (w 0x962000c1550012 0x1402181fb1116 0x4004800b00e6 0x14056803e8003) (w 0x2400080a30016 0xa6c02b80248003 0x15c03f80050002 0xc00280010536)) (q (w 0xa6c02b80810002 0x280730002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h69 h76 h79 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1503 32),(R u56 Z2665 56),Z3951⟩,⟨(R u79 Z660 79),(R u34 Z1906 34),Z3087,(R Z4101 u62 62)⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3589,(R u82 Z997 82)⟩,⟨Z1265,Z2361,Z3830,Z1265⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z4005⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1983 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4119⟩,⟨(R u69 Z1063 69),Z2200,Z3637,(R u69 Z1063 69)⟩,⟨(R u82 Z1325 82),Z2453,Z3875,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1768,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4033 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2027 56),Z3341,Z4139⟩,⟨(R u82 Z1115 82),Z2240,Z3726,(R u82 Z1115 82)⟩,⟨(R u32 Z1395 32),Z2525,Z3908,(R u32 Z1395 32)⟩⟩,⟨⟨Z522,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨Z937,Z2076,Z3506,(R Z4161 u62 62)⟩,⟨(R u56 Z1192 56),(R Z2302 u61 61),Z3786,(R u56 Z1192 56)⟩,⟨Z1453,(R (R Z2616 u55 55) u59 59),(R Z3930 u76 76),Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1535,(R Z2696 u120 120),Z3955⟩,⟨Z695,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64),Z4106⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3596,(R u82 Z1009 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2370,Z3841,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z300,(R u34 Z1714 34),Z2753,Z4017⟩,⟨(R u32 Z793 32),Z1997,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4124⟩,⟨(R Z1071 u81 81),(R (R Z2219 u111 111) u123 123),Z3644,(R Z1071 u81 81)⟩,⟨Z1341,(R Z2460 u64 64),Z3883,Z1341⟩⟩,⟨⟨Z394,Z1780,Z2912,Z4039⟩,⟨(R u82 Z909 82),Z2039,Z3417,Z4143⟩,⟨(R (R Z1151 u31 31) u55 55),Z2247,Z3741,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1404,Z2541,Z3913,Z1404⟩⟩,⟨⟨Z571,Z1854,(R Z2990 u62 62),Z4060⟩,⟨Z948,Z2096,Z3539,Z948⟩,⟨Z1211,(R Z2324 u111 111),Z3801,Z1211⟩,⟨(R (R Z1471 u31 31) u61 61),Z2630,(R Z3934 u76 76),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R Z1548 u96 96),Z2710,(R Z3960 u62 62)⟩,⟨Z722,(R u98 Z1942 98),(R u128 Z3214 128),Z4111⟩,⟨Z1027,Z2170,Z3616,Z1027⟩,⟨(R u18 Z1299 18),(R u63 Z2385 63),Z3854,(R u18 Z1299 18)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1736 98),Z2787,Z4024⟩,⟨(R u32 Z797 32),(R (R Z2010 u111 111) u119 119),Z3323,Z4130⟩,⟨(R u18 Z1083 18),Z2224,Z3684,(R u18 Z1083 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u128 Z2477 128),(R Z3895 u76 76),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1796 u67 67) u97 97),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2046,Z3489,Z4150⟩,⟨(R (R Z1177 u95 95) u119 119),Z2255,Z3761,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1412 32),(R u34 (R u18 Z2561 18) 34),(R Z3918 u76 76),(R u32 Z1412 32)⟩⟩,⟨⟨Z637,(R u69 Z1882 69),Z2995,Z4081⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2115 u73 73) u97 97),Z3564,(R (R Z964 u67 67) u81 81)⟩,⟨Z1235,Z2329,Z3809,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),(R (R Z3939 u62 62) u76 76),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨(R (R u79 Z772 79) u111 111),Z1955,(R u128 Z3218 128),Z4115⟩,⟨Z1051,Z2192,Z3620,Z1051⟩,⟨Z1311,(R u63 Z2396 63),Z3862,Z1311⟩⟩,⟨⟨Z336,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2871 56),Z4028⟩,⟨(R (R Z829 u76 76) u96 96),(R u56 Z2019 56),Z3328,Z4134⟩,⟨(R u82 Z1103 82),Z2233,Z3719,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2499,Z3902,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z483 u2 2),(R u34 Z1813 34),Z2958,Z4051⟩,⟨Z926,(R Z2063 u120 120),Z3496,Z4155⟩,⟨Z1182,Z2281,Z3765,Z1182⟩,⟨(R (R Z1441 u76 76) u96 96),(R u98 (R u82 Z2587 82) 98),(R Z3924 u76 76),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z648 79),(R u69 Z1893 69),Z3017,Z4088⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3577,(R u18 Z971 18)⟩,⟨Z1248,Z2356,Z3823,Z1248⟩,⟨(R (R Z1499 u95 95) u125 125),(R u56 Z2652 56),Z3945,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1512 32),Z2671,Z3952⟩,⟨(R u69 Z664 69),(R u34 Z1910 34),Z3091,Z4103⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3591,(R u82 Z998 82)⟩,⟨Z1268,Z2363,Z3831,Z1268⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z4007⟩,⟨Z777,(R Z1984 u55 55),(R u128 (R u127 Z3291 127) 128),Z4121⟩,⟨Z1064,Z2205,Z3639,Z1064⟩,⟨(R u82 Z1329 82),(R Z2456 u64 64),Z3880,(R u82 Z1329 82)⟩⟩,⟨⟨Z353,Z1769,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),(R u56 Z2028 56),Z3384,(R Z4140 u62 62)⟩,⟨(R u82 Z1120 82),Z2241,Z3733,(R u82 Z1120 82)⟩,⟨(R u32 Z1399 32),(R (R Z2537 u81 81) u97 97),Z3909,(R u32 Z1399 32)⟩⟩,⟨⟨Z528,(R u98 Z1837 98),Z2965,Z4057⟩,⟨Z938,Z2077,Z3521,Z4165⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2307,Z3787,(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1464,(R (R Z2619 u55 55) u59 59),(R Z3931 u76 76),Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1536,(R Z2699 u120 120),Z3956⟩,⟨Z713,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),Z4107⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3613,(R u82 Z1011 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2371,Z3847,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z310,(R u34 Z1715 34),(R u56 Z2756 56),Z4020⟩,⟨(R u32 Z794 32),(R (R Z2005 u111 111) u119 119),Z3317,Z4126⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),Z3649,Z1076⟩,⟨(R (R Z1363 u31 31) u59 59),(R u128 Z2473 128),Z3884,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z399,Z1789,Z2921,Z4040⟩,⟨(R u82 Z910 82),Z2041,Z3446,Z4144⟩,⟨(R (R Z1153 u31 31) u55 55),Z2250,Z3756,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1406 32),(R u34 (R u18 Z2551 18) 34),Z3915,(R u32 Z1406 32)⟩⟩,⟨⟨Z581,Z1866,(R Z2991 u62 62),Z4063⟩,⟨Z950,Z2102,Z3540,Z950⟩,⟨Z1214,(R (R Z2325 u111 111) u125 125),Z3803,Z1214⟩,⟨(R (R Z1473 u31 31) u61 61),Z2636,(R Z3935 u76 76),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1552 u96 96),(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R u79 Z751 79),(R u98 Z1943 98),(R u128 Z3215 128),Z4112⟩,⟨Z1032,Z2174,Z3617,Z1032⟩,⟨(R u18 Z1302 18),(R u63 Z2388 63),Z3858,(R u18 Z1302 18)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1737 98),Z2788,Z4025⟩,⟨(R u79 Z805 79),Z2011,Z3325,Z4131⟩,⟨(R u18 Z1088 18),Z2228,Z3686,(R u18 Z1088 18)⟩,⟨Z1370,(R u128 Z2481 128),Z3896,Z1370⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z917,Z2052,Z3491,(R Z4151 u62 62)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2257,Z3762,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1413 32),(R u98 (R u82 Z2577 82) 98),(R Z3920 u76 76),(R u32 Z1413 32)⟩⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z1886,Z2997,Z4083⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2116 u73 73) u97 97),Z3572,(R (R Z966 u67 67) u81 81)⟩,⟨Z1236,Z2330,Z3810,Z1236⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3941,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2732,Z3995⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1958,(R u128 Z3219 128),Z4116⟩,⟨(R u69 Z1052 69),(R Z2193 u59 59),Z3632,(R u69 Z1052 69)⟩,⟨(R u82 Z1316 82),(R u63 Z2399 63),Z3864,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1746,(R u56 Z2872 56),Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,Z3333,Z4135⟩,⟨(R u82 Z1107 82),Z2235,Z3721,(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2511,Z3904,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4053⟩,⟨Z934,Z2064,Z3498,Z4156⟩,⟨(R u32 Z1187 32),(R Z2297 u61 61),Z3773,(R u32 Z1187 32)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2594,(R Z3926 u76 76),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u69 Z652 69),(R u69 Z1894 69),Z3071,Z4091⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3579,(R u18 Z972 18)⟩,⟨Z1251,Z2357,Z3826,Z1251⟩,⟨Z1500,(R u56 Z2653 56),Z3947,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1533,Z2681,Z3953⟩,⟨Z671,(R u34 Z1916 34),(R (R Z3092 u59 59) u64 64),Z4104⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3594,(R u82 Z1000 82)⟩,⟨Z1274,Z2365,Z3835,Z1274⟩⟩,⟨⟨(R u69 Z244 69),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z4013⟩,⟨(R u32 Z789 32),Z1985,(R u128 (R u127 Z3293 127) 128),Z4122⟩,⟨(R u69 Z1065 69),Z2211,Z3641,(R u69 Z1065 69)⟩,⟨(R u82 Z1332 82),(R Z2458 u64 64),Z3881,(R u82 Z1332 82)⟩⟩,⟨⟨Z361,Z1777,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4036⟩,⟨(R u82 Z906 82),(R u56 Z2030 56),Z3395,Z4141⟩,⟨(R u82 Z1121 82),Z2242,Z3735,(R u82 Z1121 82)⟩,⟨(R u32 Z1400 32),(R (R Z2538 u81 81) u97 97),Z3911,(R u32 Z1400 32)⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z1839 98),Z2968,Z4058⟩,⟨Z940,Z2091,Z3536,(R Z4166 u62 62)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2309,Z3789,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),(R Z3932 u76 76),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1545,Z2700,Z3958⟩,⟨Z719,(R u98 Z1936 98),(R u128 Z3110 128),Z4108⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3614,(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),Z2376,Z3848,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u34 (R Z1729 u2 2) 34),(R u56 Z2757 56),Z4022⟩,⟨Z795,(R (R Z2008 u111 111) u119 119),Z3318,Z4127⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3680,(R u18 Z1077 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u128 Z2475 128),Z3885,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R (R Z1794 u67 67) u97 97),Z2932,Z4041⟩,⟨(R u82 Z912 82),Z2042,Z3458,Z4148⟩,⟨(R (R Z1154 u31 31) u55 55),Z2252,Z3758,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3916,(R u32 Z1407 32)⟩⟩,⟨⟨Z618,Z1880,Z2992,(R Z4064 u62 62)⟩,⟨Z952,(R (R Z2112 u73 73) u97 97),Z3542,Z952⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2326 u111 111) u125 125),Z3805,(R (R Z1230 u96 96) u120 120)⟩,⟨Z1478,(R (R Z2641 u119 119) u123 123),(R Z3937 u76 76),Z1478⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1617 32),(R (R Z2722 u55 55) u61 61),Z3985⟩,⟨(R u79 Z752 79),(R u98 Z1948 98),(R u128 Z3216 128),(R Z4113 u62 62)⟩,⟨Z1038,Z2179,Z3618,Z1038⟩,⟨(R u18 Z1303 18),(R u63 Z2390 63),Z3860,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1739 98),(R Z2802 u120 120),Z4026⟩,⟨(R u79 Z807 79),Z2013,Z3326,(R Z4132 u62 62)⟩,⟨(R u18 Z1089 18),Z2229,Z3688,(R u18 Z1089 18)⟩,⟨Z1381,(R Z2483 u111 111),Z3900,Z1381⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1801 34),Z2946,Z4048⟩,⟨Z922,Z2055,Z3493,(R Z4152 u62 62)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2275 u76 76),Z3763,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1418,(R u98 (R u82 Z2583 82) 98),(R Z3922 u76 76),Z1418⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R u69 Z1887 69),Z2998,Z4085⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2119 34),Z3574,(R (R Z967 u67 67) u81 81)⟩,⟨Z1239,Z2331,Z3813,Z1239⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3943,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2736,Z3999⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1979 u55 55),Z3222,Z4117⟩,⟨(R u69 Z1057 69),(R Z2195 u59 59),Z3633,(R u69 Z1057 69)⟩,⟨(R u82 Z1319 82),Z2435,Z3866,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1752,(R u56 Z2875 56),Z4031⟩,⟨(R u18 (R u1 Z836 1) 18),(R u56 Z2021 56),Z3335,Z4136⟩,⟨(R u82 Z1109 82),Z2236,Z3722,(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2512,Z3906,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z4054⟩,⟨Z935,Z2065,Z3500,(R Z4157 u62 62)⟩,⟨(R u32 Z1190 32),(R Z2299 u61 61),Z3774,(R u32 Z1190 32)⟩,⟨Z1447,Z2610,(R Z3928 u76 76),Z1447⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),(R u69 Z1898 69),Z3085,Z4093⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3582,(R u18 Z981 18)⟩,⟨Z1254,Z2358,Z3828,Z1254⟩,⟨(R u32 Z1501 32),(R u56 Z2654 56),Z3949,(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1534,Z2683,Z3954⟩,⟨Z694,(R u34 Z1917 34),(R (R Z3093 u59 59) u64 64),Z4105⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3595,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2368,Z3837,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z247,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4015 u62 62)⟩,⟨(R u32 Z791 32),Z1991,(R u128 (R u127 Z3296 127) 128),(R Z4123 u62 62)⟩,⟨(R u69 Z1069 69),(R (R Z2217 u111 111) u123 123),Z3642,(R u69 Z1069 69)⟩,⟨(R u82 Z1334 82),(R Z2459 u64 64),Z3882,(R u82 Z1334 82)⟩⟩,⟨⟨Z377,Z1778,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4038⟩,⟨(R u82 Z907 82),(R u56 Z2031 56),Z3397,Z4142⟩,⟨Z1129,Z2243,Z3739,Z1129⟩,⟨(R u32 Z1401 32),(R (R Z2539 u81 81) u97 97),Z3912,(R u32 Z1401 32)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z1852,Z2969,Z4059⟩,⟨Z941,Z2093,Z3538,(R Z4167 u62 62)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2323 u111 111) u125 125),Z3800,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2623,(R Z3933 u76 76),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1546,Z2706,Z3959⟩,⟨Z721,(R u98 Z1937 98),(R Z3121 u123 123),Z4109⟩,⟨Z1023,(R u98 Z2160 98),Z3615,Z1023⟩,⟨(R u18 Z1293 18),Z2381,Z3849,(R u18 Z1293 18)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u98 Z1735 98),(R Z2778 u62 62),Z4023⟩,⟨(R u32 Z796 32),(R (R Z2009 u111 111) u119 119),Z3319,Z4128⟩,⟨(R u18 Z1081 18),Z2223,Z3683,(R u18 Z1081 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2476,Z3886,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z403,(R (R Z1795 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨(R u82 Z914 82),Z2044,Z3488,Z4149⟩,⟨(R Z1176 u95 95),Z2254,Z3760,(R Z1176 u95 95)⟩,⟨(R u32 Z1411 32),(R u34 (R u18 Z2560 18) 34),(R Z3917 u62 62),(R u32 Z1411 32)⟩⟩,⟨⟨Z628,Z1881,Z2994,Z4079⟩,⟨Z961,(R (R Z2114 u73 73) u97 97),Z3543,Z961⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2328 u111 111) u125 125),Z3806,(R (R Z1234 u96 96) u120 120)⟩,⟨Z1481,(R (R Z2642 u119 119) u123 123),(R Z3938 u76 76),Z1481⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1620 32),(R (R Z2724 u55 55) u61 61),Z3989⟩,⟨(R u79 Z755 79),(R u98 Z1950 98),(R u128 Z3217 128),Z4114⟩,⟨(R Z1046 u5 5),(R Z2191 u59 59),Z3619,(R Z1046 u5 5)⟩,⟨(R u18 Z1306 18),(R u63 Z2394 63),Z3861,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1740 98),(R Z2805 u120 120),Z4027⟩,⟨(R u79 Z812 79),Z2016,Z3327,Z4133⟩,⟨(R u18 Z1094 18),Z2230,Z3716,(R u18 Z1094 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2488,Z3901,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z471,(R u34 Z1811 34),Z2948,(R Z4049 u62 62)⟩,⟨Z924,(R Z2060 u120 120),Z3495,Z4153⟩,⟨(R (R Z1181 u95 95) u119 119),Z2276,Z3764,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1429,(R u98 (R u82 Z2586 82) 98),(R Z3923 u76 76),Z1429⟩⟩,⟨⟨(R u79 Z647 79),Z1892,Z3016,Z4087⟩,⟨Z970,(R u34 Z2122 34),Z3575,Z970⟩,⟨Z1247,Z2333,Z3817,Z1247⟩,⟨(R Z1498 u125 125),Z2647,Z3944,(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2745,Z4002⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z1982 u55 55),(R Z3228 u125 125),Z4118⟩,⟨Z1058,(R Z2196 u59 59),Z3635,Z1058⟩,⟨(R u82 Z1323 82),Z2446,Z3868,(R u82 Z1323 82)⟩⟩,⟨⟨(R u69 Z342 69),Z1763,(R u56 Z2878 56),Z4032⟩,⟨(R u18 (R u1 Z838 1) 18),(R u56 Z2025 56),Z3339,Z4138⟩,⟨(R u82 Z1113 82),Z2239,Z3724,(R u82 Z1113 82)⟩,⟨Z1394,Z2513,Z3907,Z1394⟩⟩,⟨⟨Z520,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z936,Z2070,Z3505,Z4160⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2300 u61 61),Z3784,(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1452,(R (R Z2615 u55 55) u59 59),(R Z3929 u76 76),Z1452⟩⟩,⟨⟨(R u79 (R u69 Z659 69) 79),Z1905,Z3086,Z4099⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3587,(R u18 Z985 18)⟩,⟨Z1262,Z2359,Z3829,Z1262⟩,⟨(R u32 Z1502 32),(R u56 Z2664 56),Z3950,(R u32 Z1502 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
