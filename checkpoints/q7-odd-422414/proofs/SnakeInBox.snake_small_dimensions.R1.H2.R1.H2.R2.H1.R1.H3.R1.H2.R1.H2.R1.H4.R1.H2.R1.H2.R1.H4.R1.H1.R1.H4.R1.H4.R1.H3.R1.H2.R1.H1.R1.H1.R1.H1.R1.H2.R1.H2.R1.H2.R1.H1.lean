import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2084432 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167352037526) (lf 194621209362531) (lf 155655)) (node (lf 7674638256168252833928) (lf 178126521466952) (lf 4501537042520552914994) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 14027448523) (lf 3211559) (lf 8117414157133615890572)) (node (lf 61026184060967) (lf 14430036119) (lf 105564793733166) (lf 61026184060967))) (node (node (lf 13356032135) (lf 136902151184567) (lf 127008828350631) (lf 13356032135)) (node (lf 1237015) (lf 1035941177416278150) (lf 8121147479) (lf 1237015)) (node (lf 123705863938201) (lf 14027448465) (lf 3277145) (lf 123705863938201)) (node (lf 26941189333009) (lf 123709622509721) (lf 123157785346106) (lf 26941189333009))) (node (node (lf 13624500363) (lf 102816283967642) (lf 130307900334283) (lf 13624500363)) (node (lf 1253401) (lf 15638012041) (lf 136905573990584) (lf 1253401)) (node (lf 100617059360903) (lf 133055135768722) (lf 100065222246416) (lf 100617059360903)) (node (lf 16308953267) (lf 67076383916058) (lf 128656685744206) (lf 16308953267))) (node (node (lf 113809185431687) (lf 516155) (lf 7449927727) (lf 113809185431687)) (node (lf 483355) (lf 14027432139) (lf 8658034785) (lf 483355)) (node (lf 58827831894059) (lf 1761367) (lf 123155503644696) (lf 58827831894059)) (node (lf 2007229) (lf 1761487) (lf 133056342933606) (lf 2007229)))) (node (node (node (lf 1204363) (lf 35737953558553) (lf 16242229475) (lf 1204363)) (node (lf 10403094675) (lf 14228750536) (lf 134156727894194) (lf 10403094675)) (node (lf 4362346525) (lf 1712209) (lf 3277117) (lf 4362346525)) (node (lf 4058562945784431820814) (lf 53332287348809) (lf 105565330604086) (lf 4058562945784431820814))) (node (node (lf 84122371432583) (lf 16711622809) (lf 127008761233574) (lf 84122371432583)) (node (lf 5838921751) (lf 4899528713) (lf 7986896951) (lf 5838921751)) (node (lf 123708011454617) (lf 14027399313) (lf 3211625) (lf 123708011454617)) (node (lf 106114751783057) (lf 136903762026649) (lf 136351925076026) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 35738221912093) (lf 129758144512202) (lf 112710479126669)) (node (lf 119307817394327) (lf 5302214667) (lf 8255332411) (lf 119307817394327)) (node (lf 100067236438150) (lf 6241820755) (lf 117657408552976) (lf 100067236438150)) (node (lf 102816619585683) (lf 6510321741) (lf 123159664394326) (lf 102816619585683))) (node (node (lf 927820697673220230) (lf 1581121) (lf 15906709681) (lf 927820697673220230)) (node (lf 102265051635858) (lf 15906513101) (lf 3260675) (lf 102265051635858)) (node (lf 129205167055019) (lf 396364601467912214) (lf 1245208) (lf 129205167055019)) (node (lf 31339772796967) (lf 576514084792107040) (lf 136355146301546) (lf 31339772796967)))) (node (node (node (lf 4764917767) (lf 66524816023593) (lf 61029808365639) (lf 4764917767)) (node (lf 12013756563) (lf 56630151012359) (lf 204517015437396) (lf 12013756563)) (node (lf 6509830169) (lf 53331750395921) (lf 3195205) (lf 6509830169)) (node (lf 96768768688294) (lf 66526963769429) (lf 126456051843126) (lf 96768768688294))) (node (node (lf 1138699) (lf 4501284810151336230938) (lf 16712016103) (lf 1138699)) (node (lf 118207768879239) (lf 14027399367) (lf 2039929) (lf 118207768879239)) (node (lf 1008911880453030032) (lf 5839167571) (lf 3285391) (lf 1008911880453030032)) (node (lf 105564995960976) (lf 9150593986187843240136) (lf 123158187999296) (lf 105564995960976))) (node (node (lf 5301739535) (lf 106115557187741) (lf 1941613) (lf 5301739535)) (node (lf 7969822186296669536392) (lf 113263389532298) (lf 1056891) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 14832804051) (lf 133050571571216) (lf 3825541159)) (node (lf 1515699) (lf 123709890928797) (lf 136353804124246) (lf 1515699))) (node (node (lf 88520417992841) (lf 4722659250934043246624) (lf 15839592624) (lf 88520417992841)) (node (lf 3394471143134332141588) (lf 1695823) (lf 3293449) (lf 3394471143134332141588)) (node (lf 128654538793098) (lf 14564384979) (lf 117658213859356) (lf 128654538793098)) (node (lf 4353710855362368127014) (lf 15101305041) (lf 2031736) (lf 4353710855362368127014)))) (node (node (node (lf 11208351879) (lf 12953526455) (lf 4353927054535982366758) (lf 11208351879)) (node (lf 14295408787) (lf 127008023060679) (lf 16443662549) (lf 14295408787)) (node (lf 53330676293661) (lf 114912858316945) (lf 3211591) (lf 53330676293661)) (node (lf 1450033) (lf 123709622509781) (lf 1490998) (lf 1450033))) (node (node (lf 11476787339) (lf 846779546229620890) (lf 1925227) (lf 11476787339)) (node (lf 963853893275631750) (lf 15638077641) (lf 136905641238745) (lf 963853893275631750)) (node (lf 30239724199943) (lf 133605092925651) (lf 3187075) (lf 30239724199943)) (node (lf 1378133375436873746) (lf 9150593986187708924056) (lf 1572928) (lf 1378133375436873746))) (node (node (lf 5301985295) (lf 4362592311) (lf 7449960551) (lf 5301985295)) (node (lf 1946378259) (lf 6241755211) (lf 1007735) (lf 1946378259)) (node (lf 1400875) (lf 16443449557) (lf 100065759117336) (lf 1400875)) (node (lf 1548473) (lf 123160135041180) (lf 133055940280416) (lf 1548473))) (node (node (lf 7674566190327676371080) (lf 106115490054320) (lf 1990771) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 495439944778072134) (lf 3227941) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 119311441649815) (lf 136349911810076) (lf 4094042157)) (node (lf 101717107859607) (lf 1013430876934635680) (lf 101717107859607) (lf 101717107859607))))) (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 194621209395299) (lf 141838208024582)) (node (lf 3422740499) (lf 1679561) (lf 4501537041969656250418) (lf 3422740499)) (node (lf 1318945) (lf 14027448519) (lf 3244331) (lf 1318945)) (node (lf 61026049810471) (lf 972895731106496662) (lf 123156980039726) (lf 61026049810471))) (node (node (lf 7305658333200028598407) (lf 136901614297241) (lf 127558852821190) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 1035945575462789254) (lf 8121147447) (lf 3691192343)) (node (lf 106113677893777) (lf 15101206733) (lf 3318163) (lf 106113677893777)) (node (lf 35737416622097) (lf 136903762043081) (lf 126456320278586) (lf 35737416622097))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 130307900334251) (lf 7453250302387237781643)) (node (lf 3246879176145877778440) (lf 1663051) (lf 136904768684216) (lf 3246879176145877778440)) (node (lf 127005875364007) (lf 133055269986450) (lf 102264245534736) (lf 127005875364007)) (node (lf 12550824083) (lf 67075712827418) (lf 133054732320846) (lf 12550824083))) (node (node (lf 113811198713999) (lf 4228309039) (lf 7449731119) (lf 113811198713999)) (node (lf 102814874558611) (lf 14832738507) (lf 8658034753) (lf 102814874558611)) (node (lf 58827026554891) (lf 65426915254355) (lf 126454038577176) (lf 58827026554891)) (node (lf 2007189) (lf 15034138830) (lf 136354877866086) (lf 2007189)))) (node (node (node (lf 9799024774) (lf 66524816023607) (lf 16242262243) (lf 9799024774)) (node (lf 10403111059) (lf 1630279) (lf 134156727763122) (lf 10403111059)) (node (lf 6509830173) (lf 53331750412365) (lf 3326269) (lf 6509830173)) (node (lf 4058562945234340462606) (lf 66526963769431) (lf 113261912113206) (lf 4058562945234340462606))) (node (node (lf 110511187435657) (lf 136902151184537) (lf 1908841) (lf 110511187435657)) (node (lf 100615582834835) (lf 5973352521) (lf 7986798679) (lf 100615582834835)) (node (lf 123708011454609) (lf 15101206673) (lf 3309929) (lf 123708011454609)) (node (lf 12953460911) (lf 136904298930377) (lf 1523770) (lf 12953460911))) (node (node (lf 112159850864778) (lf 1423171021246398492) (lf 129758144512170) (lf 112159850864778)) (node (lf 6789122479188201341064) (lf 12175328513094859710474) (lf 1007723) (lf 6789122479188201341064)) (node (lf 126455515504774) (lf 7852433491) (lf 123154966773776) (lf 126455515504774)) (node (lf 133603213631667) (lf 6510321693) (lf 126458199326806) (lf 133603213631667))) (node (node (lf 1187857) (lf 35738222010417) (lf 15906513073) (lf 1187857)) (node (lf 102265051635850) (lf 15906611405) (lf 3293443) (lf 102265051635850)) (node (lf 129204361715851) (lf 531473140380483606) (lf 100066027552796) (lf 129204361715851)) (node (lf 31339772796951) (lf 576514084792041504) (lf 1917034) (lf 31339772796951)))) (node (node (node (lf 9597689991) (lf 66524816023577) (lf 61029808136231) (lf 9597689991)) (node (lf 14161240211) (lf 12027736546106405347334) (lf 204517216788564) (lf 14161240211)) (node (lf 4362346513) (lf 53331750363153) (lf 3293509) (lf 4362346513)) (node (lf 96768768688270) (lf 66526963769417) (lf 128655075131446) (lf 96768768688270))) (node (node (lf 10403029131) (lf 4501284810151336165402) (lf 15638257865) (lf 10403029131)) (node (lf 118209782161559) (lf 14564270279) (lf 4722911483303528562776) (lf 118209782161559)) (node (lf 19596148776) (lf 7718232147) (lf 3309941) (lf 19596148776)) (node (lf 1466419) (lf 8265118743802991411352) (lf 126456722931776) (lf 1466419))) (node (node (lf 43433863553039) (lf 12685107357) (lf 200118431744044) (lf 43433863553039)) (node (lf 7969822190145161576584) (lf 128656552321162) (lf 1056887) (lf 7969822190145161576584)) (node (lf 2751782921) (lf 16443416787) (lf 136349106503696) (lf 2751782921)) (node (lf 1548467) (lf 123709890863261) (lf 1753174) (lf 1548467))) (node (node (lf 97317584773257) (lf 106115557171361) (lf 15839396016) (lf 97317584773257)) (node (lf 88521223397525) (lf 44535523139655) (lf 3244301) (lf 88521223397525)) (node (lf 128655344099466) (lf 119311441748119) (lf 123155772080156) (lf 128655344099466)) (node (lf 4353710855362368126998) (lf 15101272273) (lf 4353710855362368126998) (lf 4353710855362368126998)))) (node (node (node (lf 13355835527) (lf 12416639129) (lf 4353927053985891008550) (lf 13355835527)) (node (lf 10537345173) (lf 127007486173319) (lf 16712114389) (lf 10537345173)) (node (lf 53330676293657) (lf 14027448521) (lf 3162443) (lf 53330676293657)) (node (lf 35737416622125) (lf 136903762043093) (lf 105565599039546) (lf 35737416622125))) (node (node (lf 13624270987) (lf 103366643826858) (lf 61030076801099) (lf 13624270987)) (node (lf 963870386017198226) (lf 14027399305) (lf 136905641107641) (lf 963870386017198226)) (node (lf 56628540203047) (lf 133604958691475) (lf 3219847) (lf 56628540203047)) (node (lf 1378164161762451474) (lf 8255152211) (lf 117661569302606) (lf 1378164161762451474))) (node (node (lf 96216999387275) (lf 4362592303) (lf 7449960527) (lf 96216999387275)) (node (lf 3959660571) (lf 7315497035) (lf 1007727) (lf 3959660571)) (node (lf 32438747504683) (lf 16443482325) (lf 105563317338136) (lf 32438747504683)) (node (lf 1515669) (lf 121510263619740) (lf 136354475212896) (lf 1515669))) (node (node (lf 7674638247921714299016) (lf 106115490054304) (lf 65428660052019) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 495439944778072078) (lf 3260709) (lf 8117288054694580748428)) (node (lf 4094009357) (lf 14430134471) (lf 1277980) (lf 4094009357)) (node (lf 100617327796375) (lf 1859683) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 133606435250403) (lf 1138823)) (node (lf 5570453523) (lf 1745097) (lf 134706483716307) (lf 5570453523)) (node (lf 2214830105) (lf 13893165199) (lf 3162419) (lf 2214830105)) (node (lf 4058562945784431853606) (lf 1777753) (lf 1425454) (lf 4058562945784431853606))) (node (node (lf 22541666230281) (lf 12953526425) (lf 127558852821158) (lf 22541666230281)) (node (lf 5838675991) (lf 5436416071) (lf 7986896999) (lf 5838675991)) (node (lf 123708011454621) (lf 14027432081) (lf 3162467) (lf 123708011454621)) (node (lf 35737416605713) (lf 136903762043033) (lf 128655343566906) (lf 35737416605713))) (node (node (lf 9887797121271134789642) (lf 35738222026797) (lf 130307900137643) (lf 9887797121271134789642)) (node (lf 88520954929301) (lf 5302231115) (lf 8255332459) (lf 88520954929301)) (node (lf 127005338427527) (lf 1744981) (lf 105562780467216) (lf 127005338427527)) (node (lf 16308986035) (lf 1810525) (lf 136353267253326) (lf 16308986035))) (node (node (lf 113811198697611) (lf 516151) (lf 13503516619794991923246) (lf 113811198697611)) (node (lf 102814874558603) (lf 15906480331) (lf 8657838145) (lf 102814874558603)) (node (lf 10994736881380184383498) (lf 65426781003847) (lf 128653061865496) (lf 10994736881380184383498)) (node (lf 1098981675520901268) (lf 1843297) (lf 1884262) (lf 1098981675520901268)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 1892455) (lf 1105927)) (node (lf 12013723795) (lf 56630151028807) (lf 133605831098546) (lf 12013723795)) (node (lf 2214797329) (lf 53331750412361) (lf 3350935) (lf 2214797329)) (node (lf 97318524510375) (lf 53332287348761) (lf 117659958689846) (lf 97318524510375))) (node (node (lf 109960827576454) (lf 1531963) (lf 1621353597059530792) (lf 109960827576454)) (node (lf 118207768879251) (lf 7047094345) (lf 7986798647) (lf 118207768879251)) (node (lf 1008894837687255184) (lf 8265082710607389065360) (lf 3342701) (lf 1008894837687255184)) (node (lf 11879702673) (lf 136904298930329) (lf 113262583201856) (lf 11879702673))) (node (node (lf 112160656171146) (lf 1423172670715166748) (lf 129758144315562) (lf 112160656171146)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 8255266875) (lf 7969714099905612644488)) (node (lf 126456052375686) (lf 5704933397) (lf 126453501706256) (lf 126456052375686)) (node (lf 133602945163411) (lf 53332555767837) (lf 128657222615126) (lf 133602945163411))) (node (node (lf 2951695242168969052172) (lf 4722659250934311747616) (lf 15638077617) (lf 2951695242168969052172)) (node (lf 102264984453258) (lf 14832738445) (lf 3350935) (lf 102264984453258)) (node (lf 129205167022219) (lf 531473140380385302) (lf 102265050841116) (lf 129205167022219)) (node (lf 65424767508531) (lf 576514084523606048) (lf 136355683172466) (lf 65424767508531)))) (node (node (node (lf 11208302727) (lf 66524279021593) (lf 4353927054535982596166) (lf 11208302727)) (node (lf 14161436819) (lf 127007486189767) (lf 136905641320661) (lf 14161436819)) (node (lf 6509830161) (lf 12396576851988690042896) (lf 3342661) (lf 6509830161)) (node (lf 96768768655502) (lf 66526963769369) (lf 133053121708086) (lf 96768768655502))) (node (node (lf 11476770955) (lf 4501284809600976371738) (lf 16712016073) (lf 11476770955)) (node (lf 118209782145171) (lf 15638012103) (lf 4722911483303528431672) (lf 118209782145171)) (node (lf 1368103) (lf 5839151123) (lf 3342709) (lf 1368103)) (node (lf 63225878470707) (lf 9150593986187843240088) (lf 128655746220096) (lf 63225878470707))) (node (node (lf 5301723147) (lf 12953559197) (lf 15906726093) (lf 5301723147)) (node (lf 7969822190145161560200) (lf 1679437) (lf 1056879) (lf 7969822190145161560200)) (node (lf 3825541129) (lf 14295916693) (lf 1179664) (lf 3825541129)) (node (lf 1466517) (lf 123160135106764) (lf 126458870415456) (lf 1466517))) (node (node (lf 114910844559497) (lf 106115557105825) (lf 15570960560) (lf 114910844559497)) (node (lf 103914654638235) (lf 61028331806795) (lf 3178789) (lf 103914654638235)) (node (lf 4094009387) (lf 14564384967) (lf 126454307012636) (lf 4094009387)) (node (lf 4353710855362368028694) (lf 15101272225) (lf 4353710855362368028694) (lf 4353710855362368028694)))) (node (node (node (lf 11208417415) (lf 16711622839) (lf 128108608643239) (lf 11208417415)) (node (lf 117108525703317) (lf 127008023044231) (lf 8121147507) (lf 117108525703317)) (node (lf 88521223381137) (lf 114912858284177) (lf 3211601) (lf 88521223381137)) (node (lf 26941189365777) (lf 123709622509769) (lf 113262180548666) (lf 26941189365777))) (node (node (lf 11476885643) (lf 103366643826842) (lf 4501501009324950700074) (lf 11476885643)) (node (lf 963870386017198214) (lf 15638143177) (lf 136905574121688) (lf 963870386017198214)) (node (lf 56628003266567) (lf 133605092909203) (lf 83572547584016) (lf 56628003266567)) (node (lf 12550856883) (lf 8255070283) (lf 123159127523406) (lf 12550856883))) (node (node (lf 113809185431691) (lf 532543) (lf 7449960495) (lf 113809185431691)) (node (lf 237595) (lf 6241787981) (lf 974959) (lf 237595)) (node (lf 58827026571307) (lf 16443416725) (lf 113259898847256) (lf 58827026571307)) (node (lf 2007225) (lf 1843415) (lf 1835104) (lf 2007225))) (node (node (lf 7674638256168252850316) (lf 106115489988768) (lf 4501537042520553046098) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 495439944778039310) (lf 3309861) (lf 8117414157133615939732)) (node (lf 1433647) (lf 14430134423) (lf 100067235512366) (lf 1433647)) (node (lf 101167352135846) (lf 63229100089443) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 35737953558569) (lf 15705358563) (lf 1204359)) (node (lf 3025491222364862709779) (lf 1745101) (lf 134156727894226) (lf 3025491222364862709779)) (node (lf 2214830097) (lf 936862535504150670) (lf 3211577) (lf 2214830097)) (node (lf 4058562945784431853582) (lf 53332287348821) (lf 102266795671606) (lf 4058562945784431853582))) (node (node (lf 9740205152083657170950) (lf 16711688377) (lf 127558852591782) (lf 9740205152083657170950)) (node (lf 47832447000599) (lf 7047028807) (lf 7986896983) (lf 47832447000599)) (node (lf 106113677861009) (lf 15101206729) (lf 3309923) (lf 106113677861009)) (node (lf 35737416572945) (lf 136904298930389) (lf 133053390143546) (lf 35737416572945))) (node (node (lf 86321394720907) (lf 35738222026781) (lf 129207851638955) (lf 86321394720907)) (node (lf 101715631349911) (lf 7181295691) (lf 1007731) (lf 101715631349911)) (node (lf 127005875298439) (lf 5973385299) (lf 113259361976336) (lf 127005875298439)) (node (lf 16308920467) (lf 6510321749) (lf 1687630) (lf 16308920467))) (node (node (lf 113811198697607) (lf 516143) (lf 15906709713) (lf 113811198697607)) (node (lf 85772310036618) (lf 14832771277) (lf 3162371) (lf 85772310036618)) (node (lf 102816082649227) (lf 531473140380483654) (lf 136349643374616) (lf 102816082649227)) (node (lf 1499191) (lf 436899747296051232) (lf 133056611369066) (lf 1499191)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 61029942616135) (lf 2617319431)) (node (lf 14161207443) (lf 56630687948871) (lf 2007157) (lf 14161207443)) (node (lf 4362346521) (lf 53331750412305) (lf 3178821) (lf 4362346521)) (node (lf 97318524510351) (lf 66526426882073) (lf 123157516910646) (lf 97318524510351))) (node (node (lf 109961364447366) (lf 4501284810151336230954) (lf 1621361843598065704) (lf 109961364447366)) (node (lf 100615582834823) (lf 5973286921) (lf 7986667575) (lf 100615582834823)) (node (lf 1008911880453062800) (lf 1728595) (lf 3162479) (lf 1008911880453062800)) (node (lf 12953460881) (lf 136903761928345) (lf 117660629778496) (lf 12953460881))) (node (node (lf 3154255887) (lf 12953559227) (lf 129207784521898) (lf 3154255887)) (node (lf 7969822190145161576596) (lf 129206509461643) (lf 1007675) (lf 7969822190145161576596)) (node (lf 3288670247) (lf 14564368595) (lf 128652524994576) (lf 3288670247)) (node (lf 133603213598867) (lf 53332555702301) (lf 133055269191766) (lf 133603213598867))) (node (node (lf 2951695242168969052168) (lf 4722659250934311682080) (lf 15839592656) (lf 2951695242168969052168)) (node (lf 1286173) (lf 15906480269) (lf 3227913) (lf 1286173)) (node (lf 102266259726474) (lf 531472590289027094) (lf 105563585773596) (lf 102266259726474)) (node (lf 65424767508519) (lf 15101305049) (lf 1982578) (lf 65424767508519)))) (node (node (node (lf 10134610055) (lf 11511308765289750265880) (lf 4353927054535982596134) (lf 10134610055)) (node (lf 15944596496403) (lf 113812943986823) (lf 16712114419) (lf 15944596496403)) (node (lf 6510092321) (lf 14027448525) (lf 3162439) (lf 6510092321)) (node (lf 96218677297294) (lf 103972048137830297449857048) (lf 136351656640566) (lf 96218677297294))) (node (node (lf 10403045515) (lf 102816351084699) (lf 136355080093896) (lf 10403045515)) (node (lf 118209782145159) (lf 14564335817) (lf 4722911483302723125304) (lf 118209782145159)) (node (lf 30239724216359) (lf 63227757748243) (lf 3252619) (lf 30239724216359)) (node (lf 63225610002451) (lf 9150593986187843141784) (lf 136352327729216) (lf 63225610002451))) (node (node (lf 5301723143) (lf 4362592315) (lf 15906717900) (lf 5301723143)) (node (lf 1269787) (lf 5436448843) (lf 1056831) (lf 1269787)) (node (lf 7046897705) (lf 14832836821) (lf 85772107743256) (lf 7046897705)) (node (lf 2007219) (lf 123160135106716) (lf 128657893703776) (lf 2007219))) (node (node (lf 114910844690577) (lf 106115288670369) (lf 129757943038128) (lf 114910844690577)) (node (lf 103914654638221) (lf 61028197556295) (lf 3195173) (lf 103914654638221)) (node (lf 3020251149) (lf 14564384919) (lf 133051376877596) (lf 3020251149)) (node (lf 4353710854812276670486) (lf 15101206689) (lf 4353710854812276670486) (lf 4353710854812276670486)))) (node (node (node (lf 13355901063) (lf 106115288719513) (lf 128108608413863) (lf 13355901063)) (node (lf 14295441557) (lf 963883583378350214) (lf 8121147495) (lf 14295441557)) (node (lf 106113677893785) (lf 15101206735) (lf 3244369) (lf 106113677893785)) (node (lf 35737416622121) (lf 136904298930391) (lf 117660227125306) (lf 35737416622121))) (node (node (lf 13624369291) (lf 103366643761306) (lf 4501501008774590709802) (lf 13624369291)) (node (lf 963870385950048390) (lf 14564270217) (lf 136905574121656) (lf 963870385950048390)) (node (lf 10847144912192706764806) (lf 117661972979858) (lf 85771570872336) (lf 10847144912192706764806)) (node (lf 12282388627) (lf 67076383981594) (lf 126457662455886) (lf 12282388627))) (node (node (lf 96216999387271) (lf 4228341807) (lf 7449927759) (lf 96216999387271)) (node (lf 3959660571) (lf 6241755149) (lf 576527830432464958) (lf 3959660571)) (node (lf 32438747488267) (lf 9003002018649834406036) (lf 117657945423896) (lf 32438747488267)) (node (lf 1548437) (lf 1843407) (lf 128658296356966) (lf 1548437))) (node (node (lf 7674638256168252850312) (lf 106115221553312) (lf 4501537042520553046066) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 495439394686681102) (lf 3326245) (lf 8117414157133615939724)) (node (lf 61026184060971) (lf 118211661586583) (lf 102266258800686) (lf 61026184060971)) (node (lf 101167352135830) (lf 194620672491619) (lf 101167352135830) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61a2f9c2b70511 0x68c13845f5809e 0x17e609d841a8bef 0x178c2ea83950ac5) (w 0x17f620284228bf7 0x17fe12d82590af9 0x137a300c11707d9 0x82c0f84603899e)) (q (w 0xc74144460584b2 0x5a40cb431d8632 0x61609d81848c0f 0x182605781410401) (w 0x7fa305c1cb0475 0x97c2c0460d8156 0x183e132858884bf 0x184624f84a10b95))) (q (q (w 0x18442f184ab0ba1 0x128425785968c23 0x1744251858c8c27 0x128c2c846158c26) (w 0x12b42f14617893e 0x61a30bc6170b2e 0x44c2a5461982c2 0x95c2bf461b822e)) (q (w 0xe2c1f6425b84b6 0x187e0e7800a8c3b 0x13d4282c5390a09 0x10da0ddc1330376) (w 0x11c2310c2b5083e 0xe9426146238862 0x189e12e826e8c4b 0x2a12bc25704dd)))) (q (q (q (w 0x642314c0e301ca 0x24074462b8286 0x12842f840e981d6 0x2fa316c5d301d7) (w 0x12bc2cc462f8116 0x18ce0a182028c63 0x163c2c6838b0b2d 0x18de1d284c08c6b)) (q (w 0x163c2d8820b0bb5 0x141c29d84f68c73 0x12842ed45078266 0x143c140463b8b92) (w 0x167c25085a88c7b 0xe841d686148c7f 0x1906230842c8743 0x13b609984ed09fd))) (q (q (w 0x130227fc2810a2a 0xf411d4643892e 0x98c2c04645847a 0x19260b4844c8c8f) (w 0x112a325c1ab04f1 0x10c42f2464d880a 0x194619983be8c9f 0x172a329c1ab0b09)) (q (w 0x13842db46558862 0x138c2ed46578b62 0x7f232bc65709ca 0x133c2d2465983a6) (w 0x9842bf465b8996 0x50c0cb457f84ce 0x197e123857a8cbb 0x16b2330c167032d))))) (q (q (q (q (w 0x1602331c58108c6 0x9c22c0c25d04ce 0x141c10b466584ba 0x16ec22f85ca842f) (w 0x199e06e85728a0f 0x10da334c2670311 0xae623984710572 0x19ae25584a50b9d)) (q (w 0x19b612781bd0475 0x19be05581c903fd 0xade15b82bd08e9 0x160e2c1845d0bad) (w 0x8c2338c38f0969 0x6d423f4673836a 0x5640d9823a8ceb 0x19e60cc81868cef))) (q (q (w 0x19ee0e881d90479 0x13d4273c53909cd 0x5740b181330006 0x19f609a841a82c7) (w 0x7ca33fc1b303ed 0x90c13646818366 0x9c2342c23d0d07 0xc6c14446878332)) (q (w 0x1a2e09d818a8d13 0xee01c803b089d 0x622346c20b04e1 0x28c0f9468f8276) (w 0x9ba349c20f0d23 0x14e428d46958486 0x1a5e14a84228a37 0x11ba34cc3570511)))) (q (q (q (w 0xe74144469b886e 0xeac14443998732 0x1a7615982888757 0x1a7e25e81dd0985) (w 0x105a350c053030d 0x6d424046a38276 0x9fc0ec827c8903 0xc273850e8d4b)) (q (w 0xc9c14444e78502 0x1aa60e582028d4f 0x16e2355c1cb0481 0xacc14f46ad89ca) (w 0xf5c14383d88567 0xf661ad848687af 0x1232357c4d906d5 0x108420446b18396))) (q (q (w 0x1ad60df81fe8d67 0x30a35bc49d09bd 0x139a012c025042a 0x121a061c2c50592) (w 0x36c11946b9880a 0x1af6271826c8d77 0x11d235fc2eb08ad 0x47c13d46c18862)) (q (w 0x1b1607083c08d87 0x139e19a833109cd 0x12dc0cc842b08e9 0x1b2610986c784e2) (w 0x1a9a1d5c3a70755 0x3741e046a78646 0x11ba365c4cb058e 0xb1c21f46bf8d7e)))))) (q (q (q (q (q (w 0x75c0f0823a887f 0x1b3e18783ec8d9b 0x1b46052838d06d9 0x41e29e81070aad) (w 0x20403e8013005d 0x1b5623184de8da7 0x122236bc49f09bd 0x75c24646d98396)) (q (w 0x70424446db890e 0x1b7e0d7827e8dbb 0xdb2370c0a706d9 0xc3c17d46e38142) (w 0x90c11f46e580a2 0x1ba60e884c08dcf 0x122a375c0a906d9 0xf2c1f446ed8dd2))) (q (q (w 0x1bc60b686aa8ddf 0x137a186c30d07d9 0x94436146f388be 0x145628a82808deb) (w 0x1a422bec2650af9 0xc241f5469184ca 0x1be623384bc8def 0xfa237dc3fb0829)) (q (w 0x88c260411b8236 0x1bfe094827a8dfb 0x1c061f082a3060d 0x52a381c38507d1) (w 0x1c160fe81ff003a 0xa22383c0a506d9 0x3841df470988aa 0x1c3614783668e17)))) (q (q (q (w 0xa0429285390a1d 0x144c29185328a1f 0x1302387c2810922 0x23c0ff4711844e) (w 0x10a400f82028e27 0x1c5e0b7844e8e2b 0xa7a36ec4970db9 0x108c38cc4250042)) (q (w 0x1c7614d84288e37 0x10a238fc4310979 0x38411a47218292 0x125c0e0848a8e47) (w 0x144e28982808e4b 0x1b12393c05105f9 0xa3c20a46c5899e 0x112402082d08e53))) (q (q (w 0x101436d472b8896 0x1cbe218846e8e5b 0x9c2398c0dd077d 0x740fe47338412) (w 0x884260473583fe 0x180627286008e6f 0x7ca349c2650d25 0x98435d473984ca)) (q (w 0x1cee27283e88d77 0x137a39ec4af0dd5 0x13ac001473f895e 0xe274800289d7) (w 0x4ca274c4f50265 0x13e409944f589ee 0x13e627d813289ef 0xa02099c4fd0265))))) (q (q (q (q (w 0x14bc23242818a22 0x13ee29c852488cb 0x119227ec5390a2d 0x14ec27a44658a72) (w 0xa0629d828089eb 0x13da277c53709dd 0x14c400144f78a6e 0x13e629884f88007)) (q (w 0x13aa278c52309e1 0x148c28944eb8a46 0x142e286850a8a23 0x1b3a286c4a30c09) (w 0x2a41b74513822a 0xcfc04a84888a2f 0x132c26f4523890e 0x14be17584728a4b))) (q (q (w 0xdaa298c03d02e1 0xd441ec4537814e 0x12241a9848c87b3 0x14ee05487388a73) (w 0x137a292c45b0a49 0x115c237460588b6 0xd601a80fa8d9f 0xcfa3a0c4950e3d)) (q (w 0x6c43604743811e 0x1d1e0a382008e8b 0x9ea3a4c497097d 0x1d3612a874b844a) (w 0x8ea3a7c1590d99 0x1afa3a8c23d0a62 0x2dc00546bf8862 0x1abc26f4753816a)))) (q (q (q (w 0xe9c3a04755814a 0x1d6626386508eaf 0x137a398c3330e61 0x37c1df475b8952) (w 0xe3c052836a8ebb 0x1d8624e83330ebf 0x1ada3b1c0190015 0x93c3a54765898e)) (q (w 0x1d9e247847c8e97 0xccc386476987f6 0x1dae26284de8e1b 0x13023b6c20504e1) (w 0x131c26f476f8936 0x46608c873a8ee3 0x1d92296c4ed0a59 0x894361477388b6))) (q (q (w 0x1dd60eb823c8d87 0x7fa287c50f07fd 0x101422447778436 0x124624884b28ef3) (w 0x6e23bdc2110265 0x45c13641b983d6 0x10a415a842483d7 0x1dfe102826c8efb)) (q (w 0x1caa3c0c1dd0e09 0x10143bc878385c6 0x1e1e17883e28f0b 0x1e2612081d3047d) (w 0x5b43c5c0e5047d 0x100627d84008f1b 0x1b3e14184330d9d 0x9e23c7c1cb03f9))))))) (q (q (q (q (q (q (w 0x840a447918442 0x8020a4c4250846 0x13023c9c20303a2 0x11542244795870a) (w 0xe8c1cd82888f2f 0xebc1d482888737 0xebe115827e8747 0x17ca3ccc4310d3d)) (q (w 0x1a7a2f9c35705ce 0x1154237479b886a 0x1e7e11584c28f3b 0x8f23d0c21d0981) (w 0x1e9612987a3837a 0x7fa3d3c3850e75 0x5b43a987a9837a 0x1c36252870c8ea7))) (q (q (w 0x1e823cec6a70f39 0x2bc3a347a1892e 0x1eae0e5823c8e8f 0x125c3d6c1c50915) (w 0x1ec624b871e8f5f 0xd9a3d9c1cb0e09 0xb3414447b58666 0x18f428d82ca8f6f)) (q (w 0x146e218814a8597 0x1ee626182230291 0x1eee0eb81e10479 0xdac1b380110525) (w 0x1e5e16687968023 0x9ea28cc2810a31 0xb8c34c47bd8442 0x1a2618b86888d33)))) (q (q (q (w 0x1a5a3dfc0150059 0x71c24546978866 0x101421887b88f83 0x1f0e0d984828f73) (w 0x1f160a3829b084d 0x124628885330921 0x137a299c33306d5 0x187c11e47c78c22)) (q (w 0x129c05285328c3f 0x1ed625387b48f93 0x9e23e5c1b303f9 0x78425f47cd8332) (w 0x1f461fd84168f9f 0x1f4e00e808f0015 0x162a3eac6ef0ad5 0x11322c9c59308b6))) (q (q (w 0x5640c347d782d6 0x1f6e1e583ea8fb3 0x113a3eec1690481 0xe341f647df880a) (w 0x1f8e1c884fe8fc3 0x1f960cd819f09d1 0xf461e983d10511 0x4ca08cc3cb0231)) (q (w 0x11ba3f3c19b033e 0xc1a3f4c3070882 0x10c42c847eb85ca 0xd641a784868fdb) (w 0x1fc602f81948fdf 0x64a021c16b0085 0x11ac0c947f3835a 0xcfa3fac1690c92))))) (q (q (q (q (w 0x5340cb47f7869e 0x1fee0b981968ff3 0x1e761d3879d0755 0x1d0a3fec1ad0329) (w 0x71411d4743869e 0x112c17282d08fff 0xa141db4801889e 0x73c11e43b5876a)) (q (w 0x200e27284de876f 0xb04369480584ba 0x125c24440818102 0x24411d46d3838a) (w 0xbac34d4807847e 0x14ce25385329013 0xf02405c431084d 0x4d40c4480d858e))) (q (q (w 0x1d9e3b384bc901f 0x802408c08d0015 0xa7421448138286 0x205e2158416902b) (w 0x206600c801b0851 0x8ba3e5c1350f95 0xadc384481b8366 0x112c172844e8e13)) (q (w 0x20761b8852285cb 0x207e02c804f0a8d 0x16262ff86470b11 0x17fe05484af06d5) (w 0x15162d881150a89 0x191e24387ef1039 0x191c374c6e90911 0x64401b87628c8f)))) (q (q (q (w 0x99c2be47638326 0x8fc40387628afb 0x183e12e860e903b 0x20860a080af0405) (w 0x115a411c1dd0911 0x2096238847505d2 0xfaa21fc3fd087d 0x97c2cd4827861e)) (q (w 0x8e14d802284bf 0x10a2414c77d053d 0x1014212482b880a 0x20b60ec823a884b) (w 0xcfa417c28b0851 0x20ce245883186a2 0x15ea416c1d11059 0x96c12f48358796))) (q (q (w 0x97e353847484b7 0x139a41bc1410405 0x12a273c2c9058a 0x20e607c80fd05da) (w 0x9ea41dc1691001 0x177241ec24f105a 0x24c245483f906a 0xf7419f43b7876e)) (q (w 0x210e0a281949083 0x740ca48459032 0x20464088847802e 0x9a424c20103fa) (w 0x4ca425c2af001e 0xa1c19644f189e2 0x1b3401e823c865b 0x5ca426c1d703c2)))))) (q (q (q (q (q (w 0x6e2427c1950072 0x133c3ae40838106 0x1d7619984828373 0x8f401e83b701cd) (w 0x192c2be48518476 0xa22429c1bd03a2 0x1c19f43298652 0x10cc1444855853e)) (q (w 0xfc076443388aa 0x177427085f090af 0x1ab635685dc90b3 0x158242dc2210985) (w 0x176a42ec38b071e 0x217e42e8567071a 0x21862e483950abd 0x6e242fc85f0ba2))) (q (q (w 0xb1c2f541b98796 0x21960eb81fc90c7 0xe60ca80390321 0x209425f83590e11) (w 0x86413c47098986 0x70e0e1823c90cf 0x1bba434c1690d99 0x126c144486b8216)) (q (w 0x21be04d80d490db 0x21ba30cc45d0c31 0xeca437c3a30452 0x1d0a438c283050e) (w 0x186c2a2437386e6 0x186e08f874c8a8b 0x212a3a1c85d10c1 0x2dc41b474d82a6)))) (q (q (q (w 0x96612c8732906f 0x1d9a364c4e30d91 0x1c05e47338952 0x73c1db40bb8176) (w 0xede0e98852817b 0x15ea3afc4a10ebd 0x1e4a3b3c5dd0216 0x101438c484b8282)) (q (w 0x107c0a647198bfa 0xc3c2aa48538042 0x1040b9485d8b8e 0x213c0c84861888a) (w 0x196632c8278909f 0xb42439c28308ad 0x74c0ff487585c2 0x179243bc21904f2))) (q (q (w 0x80243cc5c7051e 0x21cc21b487b802e 0x21f6020816e90e7 0x1de2225c44b0892) (w 0x9ea43ec64d10fa 0x100421e487f8432 0x102c211440189d2 0x220e21884be9103)) (q (w 0x7fa442c3330785 0x7f2443c4bf03ae 0x20a421448898382 0x864127864a9053) (w 0x22361fb84729117 0x16aa447c08b01cd 0x1962448c88b04c2 0x166232cc1ab0432))))) (q (q (q (q (w 0x4b2448c2651122 0x1ea449c321063e 0x9942cc407b80c6 0x21de0d58876912b) (w 0x19b244bc08b0479 0x15f410c857f0ea6 0x19b4298823c8ea7 0x2e43a98531849e)) (q (w 0x7fc44b81fd003a 0xedc127857d0432 0x7923a9c8910afe 0x2c3a980c5109a) (w 0x7fc0fe8897003a 0x15fc127827b076e 0x316448857d0432 0x11c21dbc0b303fd))) (q (q (w 0x72c41147538886 0xf4e1e983989047 0x120a448c00701cd 0x13e4284489987fa) (w 0x8fc01f80e689f3 0x5a440e4509900e 0x14c60de85309137 0x8e244ec1bd0481)) (q (w 0x7fa11cc253037a 0x227e0e5878f003a 0xfa23d4c01d0f51 0x8740fe48a190be) (w 0xe3c29948a3837a 0x229e21884c2914b 0x21ea454c4350985 0xa5c183487b8032)))) (q (q (q (w 0x22a64548288852f 0x7f2455c1bd03f9 0x14ca456c1bd0f52 0x39411c48af870a) (w 0x22c604582408473 0x2092045c08b03fd 0x2d40ff487390e6 0x22d60a181fc9167)) (q (w 0xddc26181dd0e3d 0x10c40a448b78862 0xabc1c384fe9173 0xfac16f817b02aa) (w 0x1bc13782710c02 0x8ca0aac4e500da 0x12b4351417b84c2 0x177a157c45d07fa))) (q (q (w 0x186245dc46108ba 0x13c33448bd84c2 0x23062668232917f 0x1b12339c4c90ce5) (w 0x5640c848c3858e 0xe400548c5826a 0x132426285a4918f 0x232e25685e09193)) (q (w 0x233605480a30abd 0x233e0da84a903e5 0x12a468c4e109bd 0x12e08080fd0066) (w 0x1400c81730325 0x235606e856c91a7 0x23342ac80a50b19 0x434088854a8ab3)))))))) (q (q (q (q (q (q (q (w 0x235e13081868a97 0x11740b088d9809e 0x2376190847491b7 0x7d246fc05905fd) (w 0x98411848e18152 0x23963d4820091c7 0x2c605680b10015 0x78442688970015)) (q (w 0x7740fe81ff003a 0x16433448e783ae 0xb6416548e988c6 0xb663a781868597) (w 0x137c119818303e9 0x1d3e23084de8307 0x1202475c1a30cc9 0xb1c2ef44818666))) (q (q (w 0x23b617e82fb051e 0x23be231845d0b81 0x122a478c10f0ac5 0x117c17e48f38396) (w 0xc0c23a48f5851e 0xc361c9830c8607 0x1c7247bc0af0401 0xe4428848f9828a)) (q (w 0x23f6071800a91f7 0x64a47fc0af019d 0x1940c9490182d6 0x1fee03387fa9207) (w 0x11ca482c3ad0981 0x98426f49078866 0x1154166844c9213 0x243624b88829217)))) (q (q (q (w 0x243e2468539067d 0x532488c41d1049 0x116c2e649138032 0x245e0d586a4922b) (w 0x192a388c4970e21 0x11d248cc1d303a2 0x180a15dc2c10576 0xd2c24942c184c2)) (q (w 0x124e22c85ca8697 0x1bfa301c2610ce5 0x101445c4673844a 0x106c153842e8dff) (w 0xc9439742a7882e 0x195426183a308aa 0xbac144441b881a 0x522217c473056e))) (q (q (w 0x246e202887d08d2 0x6d448ec261045d 0x105e2018416923f 0x120a490c22704f5) (w 0x14d41ff847f0696 0xd2e27484ed09f6 0xd5c21743ff840e 0x11fe18f8474885f)) (q (w 0x20a2274c2430c05 0xc941944535880a 0x7f401c8810864b 0x9c2194c1431026) (w 0xe4424477b8ef6 0x204e24e85ce9023 0x114a424c2430c4d 0x1adc2e744538a5a))))) (q (q (q (q (w 0x74c0ec81fc8a5b 0x173e3b285ce8d6f 0x1c12384c70908e1 0x1d9611084310356) (w 0x17b2491c20b04d9 0x2382492c4a1094e 0x183c2dc85990416 0x65409a86130be2)) (q (w 0x24a61c585f0924f 0x82c29d81b30d09 0x183c35685b90b32 0xf8c033800a8a77) (w 0x17c429d80e501c6 0x40c493861306c2 0x68c346453b825e 0x68c10586648d0b))) (q (q (w 0x17c435685b90b32 0x14ee081853b0b0a 0x16e4346c68d0b31 0x17c40cc89278c1e) (w 0x14ee35681030a76 0x8e2408c1411021 0x1604408800b02ce 0x137c20884828473)) (q (w 0x131c3da80830022 0x13f428283330a66 0x12dc1e3863d0922 0xc4c16e84750856) (w 0xfa41f68309061e 0xd8411c862d0be2 0x4633786ad045a 0x2124041c1670f15)))) (q (q (q (w 0x19bc304800b0b72 0x1ab400881b10332 0x4bc29d80119252 0x20fc1f442398206) (w 0x8e611c85548907 0x8e410d853b0aa9 0xfb418486c68473 0x141603183e289fb)) (q (w 0x120e1c586ad0905 0x8e408e81030be2 0x14ee03381948473 0x1772363c2530479) (w 0x68c31342398472 0x210e03388428f17 0x9c2424c1d70981 0x16120d3c207034e))) (q (q (w 0xd8c1df492b88ba 0x13e4125436387d2 0x104c28c82928497 0xdb416a8313078e) (w 0xe141d183ed07d2 0x1aba006c00d1092 0x17ba149c3e90776 0x137c2638413838a)) (q (w 0x12bc0d981f7001a 0x17d2006c5990152 0x17ac0b485850346 0x13e60ac84df0996) (w 0xf24208843b0a1d 0x11f41b78389070e 0xccc29983bf0786 0x79424784970bde)))))) (q (q (q (q (q (w 0x3411d84f909b6 0x166406b80a9095e 0x9b40d2824a801b 0x69c006820504e2) (w 0x3d400583e305e2 0xd8407280e301e6 0x9740778103045a 0x362cc811d0aaa)) (q (w 0x130419983850bfd 0x1b1c0e281d70bde 0x1ab411c800d0b32 0x2a006c2390452) (w 0x129c2f080f38e8e 0x1d3c2f241a58956 0x6942c28147098e 0x227c30482010bde))) (q (q (w 0x19bc072800b015e 0x343d281a58446 0x3611c86ad04ba 0x16520d3c40505c9) (w 0x17e2208c4af094e 0x147418a443b851e 0xf0416b84f98502 0x190c3ac85ee85af)) (q (w 0x1ab441f83e9070a 0x193c261450f81ae 0x17ac0b485848a33 0x143a28ec45b08c6) (w 0x8a400682390206 0xe14321450f8472 0x5a43c445f987d2 0x1d1e21885be8d8f)))) (q (q (q (w 0x12fc0b484310bbd 0x1d660e981d7047e 0x3740e286510bdd 0xb5a496c243047a) (w 0xefc1f4834d0712 0xbc406e83eb01e2 0x9043ac858481e3 0x147422f845b08c6)) (q (w 0x24b407885c709be 0x1ab4081812f00d6 0x8a441f84af0af6 0x131c2fc85ee81e3) (w 0x8a441f86ad05af 0x183c2cc80f10206 0x3c611c800d0a1e 0x72c0ff80c90f41))) (q (q (w 0x131c2f7434d8446 0x20fc398857a8a1f 0x34078834d0bde 0xd342f784c70472) (w 0x17e2006c23901e2 0x342dc40f18452 0x8e60338196801b 0x220a006c00d0bb9)) (q (w 0x1bfc2f2434d83ae 0x24a41f4451d8bd6 0x20fc496c8590eb3 0x1872498c103125f) (w 0x1e7a30ec5f110ba 0xfa423083850c9e 0x24d63d785ee9267 0x3741df832f0666))))) (q (q (q (q (w 0x24de08f857b107e 0x24e6081883f0eb1 0x24c608f89371261 0x24c4268883f05ad) (w 0xb5e1158103023e 0x24c416b84d11271 0x10c441242d7823e 0x39c127823c9263)) (q (w 0x7fc0648737109a 0x6f410f866f023e 0x3616b800c926f 0xb5e23184610b7d) (w 0x15ec41f850f0e61 0x342ee47318bde 0x24e622d8804801b 0x1642008c0110aa9))) (q (q (w 0xeca49dc4af0956 0x130425f8357057a 0x24f647784de857b 0x2a4299493f8b0a) (w 0x250e45d84de9283 0x7be2fb81ef0311 0x174a4a2c4610d1d 0x174a4a3c00d07c2)) (q (w 0x9240994949801a 0x1f524a5c26f0422 0xe2c37747d58c6a 0x1ed614587b4929b) (w 0xd8e26f84d906c5 0x151a3ecc7d90475 0x253e2c585c50d0a 0x239611180af11c9)))) (q (q (q (w 0x1d1a3b8c4a70ee1 0x16b42a381a3128a 0x20123a3c81f0b16 0x21741f54945895a) (w 0x1dd6129877492a3 0xb624a9c2430f15 0x130440f85550346 0x18943a38463074a)) (q (w 0x8a42dc85890b0a 0xe0a16cc94707c6 0x1c05680930542 0x21343dd82a181ce) (w 0x189426084350862 0x4741f18229074a 0x155216cc94705b2 0x1d1e2f885990d0a))) (q (q (w 0x1eee35681030b72 0x66c0cf830b0fc5 0x9c418683eb07d2 0x16e42f885990416) (w 0xc2e356883f0b8e 0xb643dd811d0bba 0x16242c289470206 0x162634285d085b3)) (q (w 0x1452342c3cb0d95 0xeda1e6c3cf079a 0x1eee1f183cf837a 0xd0620f83410705) (w 0x1dda1e7c21b079d 0xf3c4a4441f837a 0x13c2aa42d985b2 0x1174230851c8fc7))))))) (q (q (q (q (q (q (w 0x9141ff451d8b0a 0x16640da88eb0f16 0x14742f785550b56 0x118426e84db0962) (w 0xd8a1ffc58508ba 0x166228ec0e1099e 0x16ac267873f8e7e 0x40c35683ff128f)) (q (w 0x25562e982d904b6 0x136c119817f04ad 0x8ce32f80e102ff 0x16aa4abc5850b56) (w 0x20fc2ee89570a3a 0x4742e9825b0d5a 0x255616c810312aa 0x23823a3c6570e8d))) (q (q (w 0x20120c0c2710302 0x40c3a34957899e 0xb644aa825b0b0a 0x46608c856a8e8f) (w 0x25662d4894d0ad9 0x133c26f865f02fd 0x96c2c2895901c2 0x91c0c149598c26)) (q (w 0x16842b98667099e 0x161405489590c72 0x60e309865704b6 0x60c2c786350231) (w 0x25543a3811d0ba6 0x4662dc82d90206 0x85a0c1c2d90b55 0x9c40c4824902a2)))) (q (q (q (w 0x1184327421784de 0x17ac3cb83a28caf 0x130c06488868e8f 0x195e2c282230cae) (w 0x17bc3dc84050e8d 0x17ac25584a70bca 0x68c26788db09be 0x195c12d85850aaa)) (q (w 0x60c08c82d90ba6 0x195e11985848233 0x195e32b883f0a39 0x96c0818119023a) (w 0xf8c0c182d90ba6 0xf1c27f41198bba 0xc442fb83e90422 0x15541c581550626))) (q (q (w 0x155227fc2450be2 0x13fc31347478346 0x9ba27fc7e30e8e 0x47411947e38cbe) (w 0x1472119c10309fe 0x8cc27f811d106a 0x96c2c281830206 0x177408c82d90ba6)) (q (w 0x32428d84c28233 0x88c0ff81fd0e6a 0x16e435681188307 0x8ce40782008233) (w 0xfec24786750b85 0x16fc45c871f0f72 0x118c47784610b16 0xe941f084db09ba))))) (q (q (q (q (w 0x16640f788048a37 0x15540d184e5099e 0x7be1f0881f0a36 0x146e1118849076d) (w 0x96c2c283a503de 0x13941f0894e83df 0x1d3427784f28ceb 0x6241f582df008a)) (q (w 0x57c0ad806f00da 0x68c18788d70a26 0x2012022c46309ca 0x154c267815b8946) (w 0x19d423180450a82 0x171a022c3e1103e 0xb7e1f0815f88c6 0x13be09a82050401))) (q (q (w 0x13940d181890bee 0x624277827089e7 0xb7c279855489df 0x16ac0f780450166) (w 0x207c12d81030182 0x3bc16c858507c2 0x1162ee8119025e 0x67c23d81ed0375)) (q (w 0x9b411880850336 0x15ec12381b904ae 0x133c40284cf09ca 0x7be2c282df01c2) (w 0x11ee2b584a30af1 0x1b141f482c511f5 0xf1c28844f3861a 0xc3618684f30792)))) (q (q (q (w 0x7bc2d544f38fce 0x46416c825b0206 0x163a0f7c045023a 0x9b410281ed076e) (w 0x8c435681b309be 0x199c23184cf048e 0x7bc2d085bd0ae6 0x16140818045023a)) (q (w 0x4641f082d904b6 0x26c41c40458b72 0x1c0c28c41198f1a 0x7be2fe85ee83db) (w 0xe1437585330516 0x179432785eb0986 0x11842e984dd0152 0x16142fb820508ba))) (q (q (w 0x166408b84e504ba 0x14cc1c287328463 0x108c2a883fb0666 0x38c005829b0dfe) (w 0x2a4218878d0232 0x15242a6854f0a82 0x118426d82430462 0x9ba08cc58508ba)) (q (w 0x45c27281190e8e 0x2a08cc25d0b0a 0x8c60e5889f0c8a 0x9bc12181a50f45) (w 0x16140d1811709ca 0x239c25f41a584ba 0x88c23081a50caa 0x11408c85550b0a)))))) (q (q (q (q (q (w 0x5440ba824a8233 0x6240c385f704de 0x3bc08b84e504ba 0x1554116804f0346) (w 0x139431341518b0a 0x5420d2c1a3022e 0x249c2f841198232 0x155427281170346)) (q (w 0x91e10288ea82a3 0x174c08b821b0021 0xf8c2c2811902a2 0x139441a81ec8023) (w 0x139412381170233 0x23aa0a8c461022e 0x16120f6c11709ca 0xe1c1f4415182a2))) (q (q (w 0xc4418983cd0a22 0x4ce0aa84ed0266 0xc40b284f70a05 0x5d411f880701ce) (w 0x137c265818702b2 0x97425782070f16 0x68c116811709ca 0x85c2b54155809e)) (q (w 0x59608b84e504ba 0x7b40b2895302a9 0x3040d1804f02a2 0x4408b84e50b0a) (w 0x5462e985550962 0x1e2c2bc82490265 0x9740f6820b040e 0x13c0d1811709ca)))) (q (q (q (w 0x45c272825d0b12 0x154c4a6853e8267 0x5443ea81330a92 0x4408b84e50b0a) (w 0x161423081188267 0x1dc208cc223022e 0x15da0a8c4e504ba 0x90c1188151042e)) (q (w 0x79c0608119034a 0x1614272804f0346 0x19bc258811704ba 0x1ac208cc5d30446) (w 0x17b42f185e9080a 0xfa419783330716 0x15ec06e83cb077e 0x139426d846108ba))) (q (q (w 0xe2c10b4151822e 0x5442bd83cb07d2 0x13c0d181e70182 0x45c12e858509ca) (w 0x14444a585f682a3 0xfac1c983910622 0x17442b883cb07d2 0x16140d1811902a2)) (q (w 0x155408b84e504ba 0x130a008c0110266 0x115422183a3105a 0x17ac19088b908de) (w 0x60208cc64f0bca 0x137408b84e504ba 0x118422e81188267 0x3c428741518b0a))))) (q (q (q (q (w 0x3c608b84e5100a 0x238428782050c85 0x20141dd86af070a 0x166412e813b01e2) (w 0x3c4054859881e3 0xfa41dd85fe81e3 0x137c265811882ab 0x16140a880f109ca)) (q (w 0x7143a840f184ba 0x3c631880f08233 0x11742e5841b0b99 0x12403c415188c2) (w 0x546114815082cb 0x1bba078c0f10ba5 0x3c40084181870a 0x4cc10585f081e3))) (q (q (w 0x17c41c581548267 0x9742c2813309be 0x18542cc811709ca 0x3c61f185d301e2) (w 0x19bc07288e50015 0x2a0aac7a50446 0x17e439841a3913e 0x88c08b84e5106a)) (q (w 0x3c40aa858502a2 0x1a5411841518022 0x69608b84e504ba 0x45c272825d06c5) (w 0x1f20f6c0d7106a 0x6960d281990dee 0x17401981ed0a1e 0x19bc08b84e501ce)))) (q (q (q (w 0x12fa0f6c8350446 0x1bc420388e7083a 0x72c3c7890f0346 0x15dc06e8362840f) (w 0x85c2538802842f 0x9740f682070a1e 0x88c337811709ca 0x3c40aa883502a2)) (q (w 0x5462e980450022 0x68a0aac16d1139 0x7b607280e30436 0x8a079c0f30bc9) (w 0xa40578061028e 0x38c10d80f28047 0x1c12103c46101ca 0x81c3d24217837a))) (q (q (w 0x97449284de840f 0x1742118c50f09ca 0x97428782310a5a 0x17420f6c1ed09ca) (w 0x1f9c3bd42318b9e 0x81c0f687a4847f 0x1acc45541ed8b0a 0xc843ef844f060e)) (q (w 0x17a402e803d007e 0x19bc24180e70bc6 0x91e0028890840f 0x118408b821b040d) (w 0x7b42e9858508ba 0x81e00880f102a2 0x69608b84e50349 0x81427286830c15))))))))) (q (q (q (q (q (q (q (q (w 0x143c1b182308493 0x20d408b84e504ba 0x17401981a48463 0x9220d2c66f01ce) (w 0x7744794249807a 0x69412480e70126 0x45c12e88350462 0x5440f6820701ae)) (q (w 0x696022801101e2 0x85a103c66f0015 0x3c400882070046 0x173424185e88047) (w 0x7b408b802302aa 0x11740d280f102a2 0x8e078821b0b0a 0x2bc39a81d50195))) (q (q (w 0x1bdc18341558052 0x90420380410842 0x72c3c7890f0de2 0x174337883509ca) (w 0x55608b8155040e 0x3742b884830af1 0x86c08b81550462 0x3c40a881ed0046)) (q (w 0xf8c0d280450022 0x45c27283fe8023 0x1400380ec8047 0xd2415284f881e3) (w 0x1bac2ff860105aa 0xe142cc87030746 0x3c4317809b019e 0x137408b84e5008a)))) (q (q (q (w 0x442e9802300d6 0x18c440241518452 0x442e985ab099e 0x21ba0a8c15102ab) (w 0x596005802902ca 0x3ec06783c50f4d 0x5940028047017e 0x13020b2c09b022e)) (q (w 0x21bc1d1802b10da 0x174030800a834b 0x1afc45d416582ca 0x694024890b01f6) (w 0x26c0b2800902de 0xf8c11485850642 0x54400880450046 0x3e402481a48047))) (q (q (w 0x55207cc09b0452 0x78408040238046 0x5561d188a882a3 0x8a0b2c09b01f5) (w 0xb406a40238f0e 0x554142809d03db 0x85e11182078746 0x1c02048c0910c19)) (q (w 0x85c14183170e8a 0x3b401b885701e2 0x220a10bc2230122 0x1c0448586bf02a2) (w 0x1e4015809b034a 0xcc01b82170642 0x2440768857007a 0x88c008804501e2))))) (q (q (q (q (w 0x27447f40798046 0x88c1d18155040e 0x5460d884728123 0x54417582ef02c9) (w 0x692048c091062e 0x74c07c41a58446 0x594175872f0e0a 0x2440d283190092)) (q (w 0x8c111804500f2 0x195c2d5402387c6 0x8c08b84e504ba 0x1662011c0110ba6) (w 0x16aa024c5850266 0x174c024807992ae 0xf2418a40498c2a 0xdb41f4851f054a))) (q (q (w 0x5fc108824509ee 0x97407083ed09fa 0x1374178811709ca 0x402048c38b00d6) (w 0xec40798357008e 0x33c12181bf0056 0x26c12b81ff0196 0x28408b84e50436)) (q (w 0x139412e87e30122 0xae2f88461022e 0x45c272825d02fd 0x24413584b68123) (w 0x66446e842b01c2 0x13fc2f8838b0056 0x139412e85850b56 0x174c02284dd022e)))) (q (q (q (w 0xae00880230092 0x16ac2f884a112ad 0x4401185d30056 0x8a4312401187c6) (w 0xae1f085c68047 0x12600882df0b09 0x193a048c02b0021 0x81431285990d1e)) (q (w 0x45c272825d04e2 0x8a04dc58500b2 0x20142cc84ad0c9e 0x105a011c0110092) (w 0x18943f2842b09f6 0x3ce09d826d040a 0x4ec0f886770315 0x143c2f587b90bca))) (q (q (w 0x132c26c85850b32 0x1641d2826b0486 0x179207cc25d0b0a 0x143c2f587b901e6) (w 0x9742c283a50b32 0x3e426384cb09b2 0x45c272809b0046 0x12604880110092)) (q (w 0x72c1ae83410295 0x130406980cf002a 0x8040ff866f0c4a 0xe9402480b30446) (w 0x1162f88011008a 0x1662024c0ef0495 0x97434640918416 0x205204dc4e5022e)))))) (q (q (q (q (q (w 0x12418540f3880a 0x8b41f0811704ba 0x26c0cd819f0962 0x12602285850022) (w 0x45c272825d1245 0xf3c02280490b32 0x8c2f840458022 0x12626785aa8047)) (q (w 0xeda04dc3a50a35 0x17c207cc21b0382 0x4402480230136 0x56c2c34023808a) (w 0xc3411f409b88c6 0x974015809b048a 0x7aa04dc11709ca 0x139412e858b0416))) (q (q (w 0x161c27986268267 0x4cc23188050946 0xf8408b84e50136 0x13ca04dc5850092) (w 0x164277811709ca 0x13942d5802b08c6 0x8c04d80b3022e 0x9742c28011008a)) (q (w 0x1cd400540118bba 0x1f2c0c540238c8a 0x23d42f24045845e 0x249440985d08137) (w 0x56e0e587508267 0x59620381470015 0x17aa0bfc2290c85 0x12bc21d419b8996)))) (q (q (q (w 0x69631885d2833f 0x24ec2e584ad0b19 0x172c25385e0837f 0x27406741eb8cd6) (w 0x115439742078752 0x85e0da875c8423 0x123c24a84810bdd 0x8be1d181550982)) (q (w 0x552118c4a71131 0x24c11e423f8f2e 0x16e2122c48d121e 0x19fc11d40118022) (w 0x92e09a882e8493 0x15ba12bc76f02a9 0x584391425b8216 0xb560cc88e884d7))) (q (q (w 0xb6621183850f69 0xea41d186890421 0x88c21884c30617 0xc463018550861b) (w 0xc5625484a50b21 0xc5618a88cb0b29 0x13342f34319927e 0x1d421a0c8c90b4e)) (q (w 0xd2625f81e103ae 0xc641aec4c50bd5 0x58421f43198bde 0x205c1a443878b56) (w 0x17ac09d83fd070e 0x16642f285ef0b8e 0x8ac268831511de 0x1614008831910b2))))) (q (q (q (q (w 0xc661a0893e862b 0xd2611587ed0c49 0x1614477876b0bd5 0xe4612886c2870f) (w 0x12a42cb83490b19 0x10341c38411093a 0x9e21a4c011062a 0x3840bd82430cf2)) (q (w 0x128c2f6822b00b2 0xd042d381610632 0x16542c288ef0022 0xc661a485e70b86) (w 0xc641c886850aed 0x441a485c30bce 0x1764262875a8633 0x23bc18c85d70b1e))) (q (q (w 0x8ac31243198b0a 0x10341f188590c9e 0xc560088319062a 0x11ea18cc1610d75) (w 0x14fa1a0c93d0fb6 0x12221a4c10b022a 0x101a1c3c49703a6 0x8ac13d8387121a)) (q (w 0x74c0f08488870f 0xdf41b880ce8723 0x174c1a4861c8727 0x7840ef848b0726) (w 0x9fc0d7861b03a6 0x4418a838704f6 0xfb21ddc011044a 0x13041c283cd90ba)))) (q (q (q (w 0x8ac0938103092e 0xf3e00883bb062a 0xf3c32d885d0681 0xeec081811f024e) (w 0x15ea1a0c5850022 0x17ac1c3811f0d0a 0x441a088590b8e 0x13342d54341862a)) (q (w 0x441278118870f 0xf3e0cd84de8777 0xffe2cc84a30be1 0x17741a083bb0629) (w 0xd0609984de862b 0x60a1ddc1270dbd 0x87c13f827903a6 0xe42208c011062a))) (q (q (w 0xd0441286b7083a 0xe1c2c288ef0f8e 0xd040e983b68683 0x87c13c85eb0822) (w 0x206a1a0c011062a 0x17ac2d5818302c2 0x90c1a084d110b2 0x87c2c2827f04f2)) (q (w 0x16aa0c1c011062a 0x66440f85eb0c32 0x87c2c283bb0306 0x1120c1c011062a) (w 0x93c13c404582c2 0x4429883148683 0x1f3430c41838306 0x11626680450486))))))) (q (q (q (q (q (q (w 0x60e00880c50305 0xc563098883037d 0x26e42c88830135 0x17bc47a891b0bc9) (w 0x155418784df0992 0x7841b083150b56 0x150218ac27b04fe 0x37418785430622)) (q (w 0x143c26f847b0fb6 0x174c31b83930916 0x7841a48243062a 0x207c30d81df03a6) (w 0x60c2be85850776 0x174a0c1c01104f6 0x216442e86370136 0xeec40f81e10306))) (q (q (w 0x118c008827b0b0a 0x26e2ee85850b8e 0x137a0c1c04909bd 0x128c2a9431187fe) (w 0x20fc4a843158a82 0x26c08f81270206 0x18dc2e943878022 0x1c2421881e110f2)) (q (w 0x13c4013441184f2 0x5dc00781530552 0x1b403781870312 0x217439384110332) (w 0xe1c42c85c70aaa 0x49c40f81030182 0x442be85850136 0x3e2ee858502be)))) (q (q (q (w 0x9e2d584c90bdd 0x3e0088225001d 0xd02036c1270e95 0xa8411e406f844a) (w 0x75c4268431086a 0x18dc31283a5049e 0xc5204dc6f507c6 0x137c23d87db061e)) (q (w 0x1f620a9c5c708c6 0x54c26d850f038a 0x40c42c85dd103e 0x1bd404d824f04f6) (w 0x3c036806f0332 0x894008857d0b0a 0xedc1f1400f8022 0x44007821f03a6))) (q (q (w 0x1be25085c480db 0x4d440f815f0311 0x16141f180b30402 0x66413d81270afe) (w 0x3c10f806d04f2 0x3c10f87bb0022 0x49c352400f8022 0x17ac18c857a80db)) (q (w 0x90c32d861b0b56 0x24b204dc0110b0a 0x9e413e822b0206 0x15520a9c3e10ba6) (w 0x6bc2f585ab11b6 0x186c41f81530332 0x3c00885850bba 0x6bc036409b8136))))) (q (q (q (q (w 0x564485822e80db 0x8ac06d817b02bf 0x21642d585990af6 0x15f430d894709a6) (w 0x12412183e10ba6 0x36e008800f0136 0x220c26081810ae9 0x7640f0892f02ef)) (q (w 0x1354230861b0692 0xf842e9858501b6 0x1774008800f00da 0x36e30d801080db) (w 0x1554115815f11b1 0x134c42c85ab0b32 0x54c0cc81af0e7e 0x20fc02483e10ba6))) (q (q (w 0x554108840882a7 0x126c24b823f0d12 0xeec1a4892f02ee 0x118426a83e10ba6) (w 0x26c03680db02a6 0x442be8585001e 0x1b62ee8011044a 0x3c1f089490e95)) (q (w 0x1d2a036c01100da 0x1914073400d801a 0x23541b1409b847a 0xf842e989330a3a) (w 0x87c1dd834904ce 0x24dc3a540db8092 0x174a06dc61b01b6 0xeec06d83490eb2)))) (q (q (q (w 0x1b430d883f043e 0x36e007801107c2 0x1c140a9c1c10bdd 0x17ac1df830d0666) (w 0x3406e85ab008a 0x13c30d883f0af6 0x21642e983bb0aaa 0x99c06d84d109aa)) (q (w 0x1b410f800f07c2 0x362c285dd0022 0x3e08b81110ab5 0x29426f838d0525) (w 0x191444781fe8023 0x155a036c1bd047a 0x4b206dc1110216 0x42e13d8279035e))) (q (q (w 0x5562ae83950b89 0x17c20afc4cb1019 0x340bbc569072a 0x6061f483e502fa) (w 0xfb42e983e110b9 0x942948640830f 0x29414088a50922 0x15542b485f10626)) (q (w 0xfb41f482dd078e 0x340c380eb09be 0x5dc02483e502fa 0x961f2817d001a) (w 0x1cdc42d81d70ec9 0x61e1e680eb870a 0x1b740e084050e09 0x1f242f585ef0423)))))) (q (q (q (q (q (w 0x15542d5856911b6 0x174c075819902fa 0x34012818707c2 0x2222012c3e502fa) (w 0x48c01240eb826a 0x86413c827b0206 0x5f400682190216 0x48c036402587ca)) (q (w 0x1e94071802280db 0xe342e9410b837a 0x42c09641878ad2 0x5f4006802504f6) (w 0x9413d806d07ca 0x1b60bb83cc804b 0xf8a012c2190049 0x7840ff873706ee))) (q (q (w 0x42e01283e503a6 0x9412a88350301 0x1c0c39b410b8216 0x20fc45083e5107e) (w 0x5f4006825503c2 0x42c1f0802507ca 0x60644984728217 0x36a085c2190215)) (q (w 0x5f4006810b04aa 0x14f2012c02507ca 0x16ea085c1150222 0x99c012406f80de) (w 0x1aa210fc5b9004b 0x3842d5422f802e 0xa0617383d4847f 0xa4e2d581610bd5)))) (q (q (q (w 0xaca150c43110b5 0x1ad2154c01f06f2 0x98411a42b38156 0xb7613088c0846b) (w 0x225a186c21d110d 0x1284338408d811a 0x67e22f819e861f 0x9aa10bc4c7042d)) (q (w 0x138425a426b8996 0x8c626282308627 0x233a022c45d0089 0x12bc10b431584c2) (w 0x9ae130826a842f 0x11218cc2670da9 0xa14196404584c2 0x15242508552865b))) (q (q (w 0x15a443c87068683 0xd8e3ce82a08693 0x14fa06fc0df0af5 0x41e0838105021a) (w 0x74c0f08765097d 0xe2c2d0410d8442 0x11642f043798b3e 0x124c2e643878bce)) (q (w 0xf3643982b88777 0xb2208c45f0b8d 0xd242e9402d8576 0x16121a4c38f0577) (w 0xe2c2e94417922e 0x4142b9441b8bba 0x10fe24f89088877 0x4fa23dc199101d))))) (q (q (q (q (w 0x13d40dd85010002 0xb740c58179029e 0x11740b088bd04d6 0x116c2df400181c2) (w 0x53e20885e4827f 0x231a0bcc3790b51 0x6ee05b80b503f2 0x1640fcc2610001)) (q (w 0x602c800084d7 0x240216ec1cd1165 0x52c354405b80b6 0xde60e5890e8297) (w 0x3f212dc11704b5 0x117c2ce44118262 0x254389445d8b46 0x4fe09f85de812b))) (q (q (w 0x4fc22c845f0b81 0x1206098804a827f 0x1c72241c3d907a9 0x5043fd4493828e) (w 0x131e087855c898b 0x1fe2264c1711059 0x57c2e344cb82ce 0x133606f815f8bd6)) (q (w 0x16742d286cb0ad9 0x17ac46185c689cb 0x13be028855489db 0x1582196c32d0501) (w 0x156a085c10b0a96 0x155a082c56f020a 0xf641ed44f1821e 0xf6e3c2840505d6)))) (q (q (q (w 0x13ce141828507a9 0x16d227bc3ff0a49 0x213a27cc5ad08b6 0x13f60d684fb8286) (w 0x80c02f81cd0015 0x13fe0d6800c839b 0x1e1420282eb0905 0x8b4024843e8907)) (q (w 0x14061ad86ec887f 0x16ca281c2e70a5d 0xa0228cc5ad08be 0x2022140c6bf0e82) (w 0x6bc352451b85ce 0x140c13b86428a3b 0xd6c48c848a8a3f 0x149628183d506a2))) (q (q (w 0x23bc296c5850356 0x120c16b852c8a5f 0x146c1ea452d8a5e 0x11dc1d780808a5f) (w 0xbac17381af0246 0xf14276408185da 0x17c43d0859885db 0x117c160849f095a)) (q (w 0x1ab417684830bca 0x57a1d7c5c707ba 0x10fc2f2415f878a 0x21642f8815f0906) (w 0xf741d7852d01c2 0x238c0ba824c887f 0x30c2858085046a 0xf9c16283470a2a)))))))) (q (q (q (q (q (q (q (w 0xa4414686c50e16 0x171c42e85550e4e 0xd44280408581c2 0x155408a80848187) (w 0x179406183d50102 0x14b421f815f0906 0x177407083af04d2 0xf141ee83d701de)) (q (w 0x13c2042c22d0092 0xf6c28d40ef8212 0xe741e98399099a 0x57e04283c5073e) (w 0xf1427684830d35 0xf5417584f30be6 0x9360af808506ae 0x9341d2811b0ad1))) (q (q (w 0xe141e285b90d5a 0x46e042815f0bba 0x235a146c4ad0b31 0x664329805302b2) (w 0x2042178555089a 0x117c17586990be6 0xbb424185e50b8e 0x13cc1ea811b049a)) (q (w 0x2141ab815f07ae 0x16c40848572810b 0x116c2eb411b84b6 0x133c385415f8b7a) (w 0x133c07088e2849b 0x17c427185b884b7 0x3be07781048523 0x4162bd81090b71)))) (q (q (q (w 0x1a2a084c3dd07ad 0x1afc1dc405380a6 0x187a162c4f306ae 0x71411e42ed8106) (w 0xe40dd81cc868f 0x6b40a18329032a 0x73625189388377 0x16a414085030735)) (q (w 0x6b40dd8587039a 0x166c0cd86e50a86 0xb1c22d83dd0b42 0x6ee042859d0b4a) (w 0x2d400581671059 0x50c41b82030f1e 0x116c46841cd8396 0x17ac2ee85f107fe))) (q (q (w 0x66c0e6860f0b8e 0xcb435f81bb07ba 0x5143f841cd87ba 0x18a412982ec865b) (w 0x6ec0e681ad065a 0x2142d541bb8212 0x171c27b85ea839b 0x6ec2c083dd0d5a)) (q (w 0x51c05b86a88377 0x1eac01e88fc816f 0x2dc12983998c16 0x2de0e681090376) (w 0xe941ea82e70589 0xf7405b828106ae 0xf74279852e816f 0x6ee05b840707b2))))) (q (q (q (q (w 0x2dc20386d30399 0x4fc1e740b78376 0x6ac1ee85248377 0x73412881188503) (w 0x2de08480b70502 0x46614e81450851 0xa0604188fd05d9 0x9b40cc82431039)) (q (w 0xbac1718648858b 0xd441ad87ac85cf 0x13cc0e6851b07aa 0x73605b83dd0906) (w 0x161c2cd89450b41 0xbb6024845d0b46 0xf541abc3510f5d 0x1eba173c2e706b7))) (q (q (w 0x45c12c439d86e2 0x17742cc85690332 0xd5c1ea85030b72 0xbb435682e7001a) (w 0x2dc0e683dd0906 0xe6c0614259810a 0x30e1ee81cd07aa 0x6ac2a180530b09)) (q (w 0x11340ac85030102 0x161c06182eb05c6 0x2142ce845d0b46 0xf7424181cd0212) (w 0x14e12c8895016e 0xe741ad851f1241 0x42412c805304a2 0x1c92029c3dd039a)))) (q (q (q (w 0x14c0e687a106e2 0x138408a882680a7 0x21616282708103 0x182a05bc2250c95) (w 0x17a2061c7ab007a 0x17aa084c5c508b6 0x7362e3811588b6 0x8961e082f507d5)) (q (w 0x80c41b80b50015 0x6f441681fe816b 0x2c00b819684b3 0x1dba162c1c903f6) (w 0x74444142e3844e 0xaea173c455080e 0xeb41cf838509a6 0xeac173872f07be))) (q (q (w 0xaee24584870d4e 0x174c269887906cd 0xb9e1cf838507be 0x134c2b485370b31) (w 0xb9c441821d0ba6 0xcbc1d6839f070a 0xfe215dc4970576 0xfec39442e78d4e)) (q (w 0x12f429185e50856 0x135426984970e3e 0xf7c2e383dd0ba6 0x134c37d42bb8576) (w 0x15a2175c28f09aa 0x2a405285990446 0x121c197836f05db 0x171c2f2828f05d6)))))) (q (q (q (q (q (w 0x10ac3ab84d30ba6 0xf7424a84c1097a 0x17bc15d83a707be 0x1cdc0eb87048577) (w 0x652175c2210542 0xbd60a6803900d2 0xd5e19184670e55 0x7841adc3f50981)) (q (w 0x644489819286cf 0xc7c2048356873b 0xe96239862308e2 0xe9e16388ed0b99) (w 0x88417583670c95 0x1da421143af87ea 0xdbc1c2828b0e3e 0x10c41d785590a66))) (q (q (w 0x4a41b084d309a2 0x21e21d7c2bb0666 0xccc1d7836f07be 0x15a21d7c2bb09a6) (w 0xebe09483af014a 0xebc1dcc3dd0ba5 0x5a4284844e875f 0x3ee02380fa8783)) (q (w 0xf4e10e88650981 0x7f21eac2190651 0x744101434d869a 0xf660a1879287af) (w 0x2e21a6c21d0699 0x80a1edc0050012 0xba422643e7837a 0xbe15f802e87d7)))) (q (q (q (w 0x181a15fc25d0d91 0xcbc479442f8282 0x7260e488b0887f 0x16c221fc48f087d) (w 0x20c1e0421f843e 0x1c521e0c3df1076 0x92c1b7445d828e 0x1e7438f41f783ee)) (q (w 0xbb4260424b8862 0x21e4386836f070a 0x171c269824b0bca 0xa4415d833307be) (w 0x92e35683dd0ba6 0x11541d5879b10d9 0x123c23e83fb0892 0xb0c16385eb0496))) (q (q (w 0x171c26984d10786 0xa4415d833307be 0x92e35683dd0ba6 0x15a4090820705cd) (w 0x174c05082ed014a 0xa443cd83d107ba 0x1f242b442078d5a 0xdba161c385075a)) (q (w 0xf7c269871f10f2 0x1dd41ee85d30666 0x35c14882bb040e 0x3842d580dd0af6) (w 0xaec16186ad0496 0x1ab41ee85d30522 0xa3c26a8726840f 0xa4607083c28497))))) (q (q (q (q (w 0x137a12ec25d0b71 0x81c4a142c3840e 0x1124170872a85cf 0x2160b4808485db) (w 0xac638d82b10845 0xf0620283910781 0x22e0e5808b0345 0xb0a0d1c25d09bd)) (q (w 0xe9c17d447184ce 0x7840e9848a874f 0x11f6190847288ef 0x17e02f802900fd) (w 0x1f3a03fc20707d1 0x89c3a4448383b2 0x133600683b28947 0x9160e283910489))) (q (q (w 0x220a181c6210605 0x83c18944e38d9a 0x13b610586bc8627 0x13c605e81c51065) (w 0x101a279c7d10c8d 0x61227bc23b02d2 0x100c20a418588c2 0x139c27582ad0a4e)) (q (w 0xb1c16484d509a6 0x101440042c9866a 0x4f609e84188807 0xb1216dc2db08a5) (w 0xb160fd8197006e 0x16c220ac24f0ce5 0xe3c3704419801e 0xb3c0b5844e88a7)))) (q (q (q (w 0x139e0e88278889f 0x1c60688071019d 0x1062275c445060d 0x3e0078561021e) (w 0x106626f84a70bdd 0x10a2170c2e107d5 0x2e21c0c8290702 0x87a1f5c00d07c2)) (q (w 0x87e10385af07ba 0x5b4280c08d0015 0x222c336824f0a62 0x8640de81ff0e6a) (w 0x14e1f080528a07 0xeda285c103082d 0x1dda1dbc2191232 0x21ac2bd45158382))) (q (q (w 0x216430d83b70836 0x1b5c2fd43b78be2 0x209c29e81a90652 0xf840708155044a) (w 0x21641f483950e86 0x86428180490be2 0x161428583b704c2 0x954329827882ab)) (q (w 0x16ac10c8155107e 0x224c1f141558a06 0x6ac23983770192 0x9860be8737082e) (w 0xe562ee817d02a9 0x9841f1846700f5 0x4b41ed8287009a 0x10d4064802f0766))))))) (q (q (q (q (q (q (w 0x21dc1ca84830e6e 0x9e40f082551022 0x552017c2190356 0x78401783770e6e) (w 0x17740be81ab04f2 0x5f420b88770432 0x13612d85a0805f 0x155412181af10cd)) (q (w 0xa4c022804f02f6 0x16142f585ab047e 0x140c32d8219005e 0x1ee1998230808b) (w 0x10c4064c4090895 0xddc1cd830d08aa 0x1f242e9415585d6 0xbac2f78155070a))) (q (q (w 0x9442c85690422 0x11410c800d0b0a 0x962ee8503005e 0xbe081851d0215) (w 0x1ac448781dd0129 0x2222022c1cb0db2 0x874486410b843a 0x846062825c82ab)) (q (w 0x9ea118c4ab0bc9 0x171a11fc2190d6e 0x986012825b87be 0x17c42b487610ba5) (w 0x8400f86a885d7 0x8be00c822e872b 0x9b6103826d0b71 0x72c0ff81d90f55)))) (q (q (q (w 0x30e0618500876f 0x81a280c025040d 0x86c15943af875e 0x61613181848567) (w 0xa42131c46311bd 0x12bc28b44cf899e 0xfae1ef83ea8a07 0x7d2285c2670315)) (q (w 0x99c2fa426584ca 0x145e25586f284cf 0x4211bc2370589 0x135411240118222) (w 0xb1617982c8844b 0x9a6134820704dd 0xd5a164c24f040d 0x1d7c2b442f3863e))) (q (q (w 0xd5e2188708863f 0x15a426983490ba5 0x18b426f43498252 0x9406283dd0a37) (w 0x16140ac850a8a3b 0x2e409a888b0392 0x86439a81ff03fa 0x1242aa81cb00a2)) (q (w 0x4a4130851d0a1e 0x72601283dd0256 0x117c2f281430cb1 0x9840e484630b0a) (w 0x8661a485f08393 0x941ee826105e2 0xf560d583d50392 0x10741c882eb0bdd))))) (q (q (q (q (w 0x4a423a88670d6e 0x147601283f707ba 0xbac2f780eb11d1 0x4a4130819904ee) (w 0xf542c2802507ba 0xccc09e82c481d7 0x92c147836f05fe 0x154c2f185d1014a)) (q (w 0x147421583490ace 0x4a417880eb08ea 0xf7426a84d30256 0x161402c802507ee) (w 0x3ae13081c907aa 0x4f617f83650785 0x16120e4c0eb122d 0x72613081c900b2))) (q (q (w 0x76413f847b047d 0x3ac20b84630392 0x3ac43f80c504c2 0x5541548880818b) (w 0x7fc38287650542 0x314110826105e2 0x55609586de81d7 0x8843de810d04fd)) (q (w 0xd8c075410d818a 0x31411087050eca 0xc62075c1ab004a 0xf4c013839f03d6) (w 0x9840de81fb069a 0x6ac2c280c5075e 0x3ac0e08025021a 0x1614231881f0466)))) (q (q (q (w 0x98417881990356 0x844062822102aa 0xd9c0864027804a 0x8840138791004a) (w 0xfc43a4025818a 0x196c149817a804f 0x20fc272865f01c2 0x16141b0821f07ba)) (q (w 0x158201fc3e1004a 0xf741f480db0876 0x36e0a18428818b 0x2c0b584330c99) (w 0xce408c80eb8bfa 0x1ae4202833d06f6 0x161422f85e5021b 0x117c2f2415588c6))) (q (q (w 0xcf41bd80ea82f7 0x101408c84990e5a 0x16140aa817b01d7 0x171c22d85eb08c6) (w 0x3f4077411987c2 0x24242d540ef8206 0xcc080415587fe 0x16aa019c0ed01d2)) (q (w 0x62e385eb0002 0x3a619e81cf0919 0x133a076c25d0311 0x171c2d585eb058e) (w 0x5ee05182648203 0x3120c4c28d0bc9 0x42c240c58f2a 0x11cc221839c8393)))))) (q (q (q (q (q (w 0x7741be848a839f 0x87e0e088b50c66 0x194a110c3dd0bb9 0x121c13c83fb0d46) (w 0xdc4215864f08ee 0x46438884a30b32 0x13842f8822709a6 0x125c2f842338442)) (q (w 0x8842708233047f 0x1554091857a8467 0x11dc13d851310d6 0x89c2e3838506e2) (w 0x8cc11083e10e22 0x179409d85848247 0x8ec202816904ca 0x66c0e2824f0912))) (q (q (w 0x28c16084df0b56 0x6a4352424b841e 0x20fc0408555024e 0x92c2b4800d0c36) (w 0x17c42cc85c707fe 0xf741f082110246 0x48e11982210232 0x49c41f80810aa9)) (q (w 0x5dc18940818c36 0xffc13d80810ad2 0x78411f85990b8e 0x48c247849703ba) (w 0x20611083dd07c2 0x48e02488690335 0x352093c3dd09fd 0x34a065c0cb06ee)))) (q (q (q (w 0x754245837106fa 0xb0a065c0cb03c6 0x46402480d387fe 0x26a0d4c08104ba) (w 0x122c19e839303be 0x4bc31b81a9038a 0x49e04083dd024e 0x49c24b812301a5)) (q (w 0xf74006825d0232 0xcf404d40d38102 0x744114848b0352 0x34e06981dd03b2) (w 0x7140ee81d910a1 0x540098194824f 0x340658013805a 0x2041ee812f01a6))) (q (q (w 0xdf400980cc802b 0x7440ed848b06e2 0x34c006801503ba 0x4e04083dd025e) (w 0xcb400589110071 0x5a40c14015880e 0x4640868617073a 0x34040825d040e)) (q (w 0x1f02016c3dd01a6 0xb400a40cb867a 0x4c06983dd001a 0x1240aa40158196) (w 0x46400a8489038a 0x18da00ac081040e 0x55200ac0150452 0x10840ca402d840e))))) (q (q (q (q (w 0x2b4203838300e2 0xb404d833d01d2 0x7740eb801301a6 0x1fc1c281e103c6) (w 0x340918497107e 0x2041ee811b002a 0x652016c1190442 0x3440388029029a)) (q (w 0xb4075805b0162 0x78c41f807f070a 0x34c009801503ba 0x20408d8221001a) (w 0x5dc03f401387ba 0x4c040811b0442 0x130200ac3dd107e 0x81c24583710efe))) (q (q (w 0x125c040811b04ba 0x312014c3dd002a 0x81c110802903a2 0x20fc24b80130102) (w 0x16aa009c3dd002a 0x71404d40298cbe 0x32c00982430052 0x2042dc8015092e)) (q (w 0x179409d85988027 0x1640c5813501e6 0x5640b4800b0b0a 0x191411e823b01c6) (w 0x464024802b04a6 0x66c009808104ba 0xc42009c049038a 0x46412e82071106)))) (q (q (q (w 0x68a00ac1d10026 0x46404082070026 0x20400a8189005b 0xcc07e401583ae) (w 0x1c61ff802c8067 0x12f42cc84ad0c9d 0x1ebc1b884df092e 0x4c12e820700e2)) (q (w 0x402009c1190102 0x12242458405065e 0xb40c483ff092e 0x4e00a83e10026) (w 0x16140c580590b8d 0x9641cc81590282 0x9412e811907c2 0x7fc0ec8203026a))) (q (q (w 0x5600981c106fa 0x137c016c49f0bc9 0xdc43d080490be2 0x4c280802504ba) (w 0x3b2038c11907ba 0x11d40cc85c700b2 0x87c20e8585064a 0x9408c83e100e2)) (q (w 0x122410181350672 0x7041be81ff03ba 0xcc09880150026 0x3e401283dd002a) (w 0x7fc0ec81db067a 0x14c00981c106fa 0x2b 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,579418204927970383912015151151),(1,220453289410566),(6,15033811097),(7,123158188458017),(8,38689980154718820208459801),(9,16309215414),(10,133605092909213),(17,6936818046012461826194),(18,1581239),(19,114912791191707),(20,102265050898493),(21,1761358),(22,15436030071),(23,123158255566881),(25,66497856892333821558685842),(26,66497229585940075653529739),(28,96768768655499),(29,129207784038539),(31,8634044602682818543772),(33,71031845175179849388621963),(34,1094498968627798199),(36,1523835),(37,66498447197151379519078544),(38,1008908577555316786),(45,1058442681200550027),(47,62870636662092568835793031),(54,74961001559291693955293216),(55,1117010369157455950),(56,1094501167718359226),(60,837734409259720769),(61,517972787932618802),(65,846779546028187787),(66,581888342203132635405441499168),(69,8965959894120512315530),(70,103366643605651),(72,100063678832697),(74,116010826260627),(77,846779546229506194),(90,7932924208295196278922),(91,106115489980569),(93,117659959230615),(94,1099011912359174291),(97,8965964399369407094918),(100,8929287110395535245486),(109,1040455772025577647),(111,10469466139),(119,66498004475290311619412001),(120,12483518599),(125,66496823744058005491163275),(128,128656686399570),(130,12886179873),(131,85772108693537),(132,1117021364273741935),(133,136905506611366),(138,15704383567),(140,16309215343),(141,123158188490785),(147,133603213648028),(153,136355683942519),(158,302093339187441875112691974158),(159,128658297176175),(164,1044962122311057582),(165,73450729886136376067539078),(167,15436726383),(168,1062963874155053200),(169,12282388594),(173,8966171565502290649262),(175,1053965471932342368),(177,3947814924598514958342),(178,8634098644228005576842),(188,9150593984536695742522),(189,531455546046595097),(191,136905506881689),(192,8707795544681603104920),(193,837739907354837054),(194,463901001410535466),(195,117657945514073),(205,1917051),(207,3800470679781707800623),(210,14362787959),(211,1094503917571121322),(220,53331817357341),(221,8634112167668653932606),(223,126458199982199),(225,103366643630227),(228,579418204928240606489411567670),(230,15705161839),(231,71032878427064847245377711),(245,133056343752823),(246,534850550051387489403224064134),(247,1058473471284658290),(251,4685796203007814641245713563271190),(252,34458333921648306532245518),(259,1572993),(264,63),(267,517967839056322615),(268,614087781022175174279717724289),(271,1094501717473943727),(272,1761376),(274,36876333112330300040675354),(279,1094477526070321287),(280,15436013655),(282,549471593488007194),(283,6899906540717217112215),(284,932341341542989959),(290,133605831131323),(291,10470252679),(292,465521978325794411181817249814),(294,6174687291),(299,1121515068162769049),(300,102816619511958),(301,1843278),(302,1572927),(303,127558450053296),(305,43435675926575),(307,495422350444281873),(308,292768064666468384),(309,34458333921659301984124975),(310,864725217342586912),(320,8965964399368870273158),(328,67075712827451),(329,128655343083563),(331,7674777890850203615367),(339,891353100413989290788501389350),(343,4243233079294842822703),(344,8560329705974331482318),(345,12282175635),(347,14564270256),(348,136355281420464),(349,136904298209394),(350,75264635291046463315312792),(351,62868607263499693699891225),(352,70376663924795),(353,864758206584176702),(356,12685107329),(357,32039965692530637792673802),(362,97312081043494),(363,126457662529583),(364,8560329705974532038743),(365,59928417239080),(366,1094492919300546707),(367,14429315119),(368,129206643695786),(369,136903694917825),(370,129207784546474),(371,70730646814487919697838127),(373,136353804386419),(374,1062978719844016334),(377,1058474020705149137),(378,69520835506151446830776454),(385,1117006520397463719),(389,9187537021627946098841),(390,136904768413846),(391,4722911482202070384665),(394,517946396499173398),(396,576527830432210991),(398,116562259992721),(399,83571004596306),(404,1040432681274704047),(416,1117010364996706320),(419,133603280773274),(421,2474751112922487190193693247504424),(427,136904701313200),(429,1121530462734844065),(430,15704481907),(441,14564352151),(444,8966135550998922846354),(448,8523413688830437548166),(451,1089999768120082543),(456,16309305533),(458,1094484123408851079),(460,8965964399369407144070),(461,136903762043084),(462,1035927981665935530),(464,1013429225385042039),(465,136903761952921),(466,9187568549575324868784),(467,70730646913560511880224782),(469,136904298930380),(471,136904298471553),(474,1117015867454570648),(475,1094477526070411414),(476,1843286),(477,1053968771004096598),(480,8966176092743968186543),(486,136355147202736),(487,1053912689468620862),(488,123709890822301),(489,136903694672038),(491,101717107851414),(492,127005875363990),(493,117657945956491),(499,102816619479190),(501,932340790511943814),(512,2474736255223905876487703399579688),(513,8966176092742692978826),(520,4543804502870635766708869174296720),(521,12550824050),(522,123708011667609),(523,12953321518),(524,8928800659505318387774),(525,123159664599129),(527,102816619372694),(530,1094503917638443174),(535,8670811988390866698375),(537,1067482319941329108),(543,1094477526070108243),(549,1062978719843827886),(551,1058470171138973835),(553,4464643538427195088921),(558,1040455771018903687),(562,14352066847185631297582),(568,864758206584176687),(571,16309174461),(574,129756265054353),(575,127558450012336),(576,4543804506497560939118584090755216),(577,16712007869),(584,2596448046424438880994885580193864),(585,1040455772629557383),(593,136905507012801),(610,70729798237272470224715911),(611,927825091357057057),(612,1053945129558458506),(613,69520134529876093897367686),(614,8265118743802991411374),(625,1121523313359126698),(627,106115490013360),(628,851243555451494426),(629,71637525718743957326094478),(630,4464404833902378016800),(631,9664323599),(632,9003105604190109925563),(633,616567893004764974338412437542),(634,26374144040),(635,8486524694388450672815),(636,1053955575388168256),(637,8634116660276856488111),(638,8634116660276856479889),(640,15033884801),(641,47834259308599),(642,1008923976020402319),(643,1035945575864721494),(644,914334090999971996),(645,495421800352890894),(646,544971292731129894),(647,1982587),(648,222656742391880),(650,133602944950422),(651,4722915978654872363070),(652,1035941176878686272),(653,9150548901257127247934),(657,1099011914909532372),(665,63227824889878),(666,73450914551752541345202310),(668,133605831123122),(669,932341891634348167),(674,123158188392481),(684,117659959230487),(705,1053965469784858720),(713,1053955574717079606),(769,517946946456313882),(770,4722915986902551748670),(771,1058448728514674830),(772,828762948495417479),(773,1094478076094898346),(776,136354878636151),(777,136351656632407),(778,136353804632183),(781,12953297049),(785,136905037242544),(788,102814874558598),(789,1040432131049119914),(790,16644751479),(793,1040432131183337622),(794,9150593984536427307062),(795,1121530462063755417),(796,9150593972441799458873),(797,1117015867252465760),(798,213310893555784),(799,1117010367815278650),(802,103366643826827),(804,1062978718233223343),(805,106115490054319),(807,16712015974),(808,549502382632525850),(809,12953460782),(814,1040432130981970062),(816,842269348726947979),(817,927847088032440384),(818,576496490189815840),(820,495422350444249102),(825,123708011675801),(829,12550873242),(830,6161744005855072501830),(832,6604465837232668205078),(835,6530723898583773806624),(836,14228791503),(840,531455546046693401),(841,545000429789265945),(843,127008761307337),(845,1117022465396703432),(846,119311240364231),(847,16712007896),(848,33248374904215516744073233),(850,12953452704),(851,15101231313),(852,1094477526070509718),(853,1094477526070542490),(859,12685074598),(861,549472143847800861),(862,4464404833902378024992),(863,1121524965579661520),(864,136904701509808),(867,129205167055002),(870,16443203754),(871,128658364301513),(872,531478088182710297),(873,136905506963643),(874,4722915986900672561199),(877,16309305554),(881,680108420825276486),(883,102815746965565),(884,1121530463943147736),(888,8966176068551893532811),(892,1121530463540412625),(894,1121530462130856089),(895,9187573052624927637678),(896,69520909405732027682111622),(900,136904768422064),(903,526983834202898504),(904,136905506881729),(907,8670987639222433071242),(908,73450914556265487358607560),(911,136905574113496),(912,8523413684433464967302),(914,136905506832567),(917,1062978719843991756),(918,133606435250386),(919,136905037242576),(922,101167352135815),(924,531455546046693398),(925,436899747295928352),(926,48384350666807),(935,4722915986902283173935),(936,1053945679448522926),(937,1058473471016042667),(938,316948317427416042752398835737),(939,1121529913382019285),(943,66526292623385),(944,66528171712537),(945,792729753094414482),(947,15033663521),(950,6825871803763126566944),(953,4722911481653656936510),(956,1094504467595583690),(958,127008761258150),(960,1103508364825346222),(961,8707921672962987114699),(964,12550750362),(967,1094477526137757862),(969,12282282134),(971,129207784562893),(972,16711999704),(973,16711876809),(975,1121523865061171353),(976,136905506881719),(980,842274297670328455),(981,1094478076094898330),(983,136905506832571),(984,136905507004632),(985,8966153550553824026798),(987,1058462474557808840),(991,109962371137673),(993,6604483882421463040082),(994,1044962121035997319),(996,63227824889881),(1001,116009685147786),(1003,1062978718233125003),(1006,1058448728716075162),(1007,1094503917571096746),(1008,4722803379867624931353),(1012,71032952214041143761485966),(1013,8744693553474032943246),(1015,133605831155925),(1017,96218677125262),(1018,8670911078028834889870),(1019,119311374639250),(1021,70729798237268071574225031),(1022,96218408689806),(1023,133603280773290),(1024,1058470171071824010),(1029,136904701427878),(1036,127008760782983),(1039,113259361722383),(1040,824256600088977543),(1041,1094498966815842487),(1042,15705374896),(1045,1094503917571063974),(1046,12550873258),(1048,121510397894802),(1053,8670987641421523443850),(1054,106115422830752),(1055,15033663581),(1056,123709286932626),(1057,1040445325188653191),(1058,1040455770549117063),(1059,96768768532615),(1061,100617059221639),(1063,1053944579198673062),(1065,128106460790951),(1066,7896161342680993431751),(1068,16644833409),(1071,1117015867252736089),(1072,130305752514731),(1073,15704121419),(1074,134702523932838),(1076,134705946517679),(1080,1008925627905581208),(1084,126457662332999),(1085,101167351849095),(1086,8966180598543021457582),(1089,136905574113464),(1090,549502382296875034),(1094,129757473013921),(1101,1058449279075877039),(1103,1094477526137757831),(1105,136901748514982),(1106,544998782669103126),(1107,136904701575352),(1110,102816686727303),(1111,119304729845782),(1114,1040432681274720431),(1115,136904701567127),(1116,1121523315976356014),(1119,495422350444249105),(1122,96768767647783),(1126,117657945169943),(1129,8633913992795529732231),(1134,127557241798801),(1139,16443203767),(1141,4722659247634904252433),(1143,128656685785135),(1144,1035911484024561697),(1145,1099011913835569335),(1146,463918595744325646),(1147,828762947891437703),(1148,1040455772629491847),(1153,932341891634380939),(1154,1121530462734844057),(1155,8671019180364488376496),(1157,129206509478058),(1159,1094498968627724434),(1160,1053969321632858279),(1162,1053959967998656591),(1163,12953444512),(1164,12953477295),(1166,549472143847866410),(1167,4501523500931586908202),(1172,136345952133207),(1173,11677851755),(1176,136904903024816),(1178,136903292051570),(1181,126456051982423),(1184,63227824889911),(1185,70730646526257543546126383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084432,get4 s2084432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122410f8405007d 0x76400a809b03ba 0x4c0e0837d03fe 0x5404d8071067a) (w 0xdf419e81ff03b2 0x72200ac0130382 0xb424f821f080a 0x8c02484df0be2)) (q (w 0x1c9424681dd05ba 0x97400a84770916 0x79c01285010382 0xf841ee81190026) (w 0x1e0c224401388f2 0x1824005401587f2 0x1e7a011c21b0566 0x70445a402d8746))) (q (q (w 0x14e1118904807f 0xb0a038c08d0135 0xef41b7407f804a 0xef4281408184c6) (w 0x131c2d6408d85fe 0x2c632986c0815b 0x31631182e90d81 0x143a065c39d0019)) (q (w 0x93c3ff40d38026 0x3ae11188f681d3 0x1ff2076c4310f89 0x9400740f38282) (w 0x43601285b881f3 0x10ba08cc3fb0f85 0xa1c240412380ce 0xd441aa81270d6e)))) (q (q (q (w 0x23cc41083df067e 0x504012889f0396 0xb9a098c89f03ba 0x942a24155804a) (w 0x153403d854e82ef 0x62623085e480f7 0x23ac2a4807b0aa1 0x124c343853b0b0a)) (q (w 0x1aa410281b30816 0x81c10882010406 0xf7c0bb810d004a 0x66c0aa858480f7) (w 0x5541bc81ea82ab 0x1ec0a0814702ca 0x1ee00280070422 0x1ee03d801d1145))) (q (q (w 0x124c20584c9113d 0x18444a14155800a 0x81c108858502aa 0x59603d819b004a) (w 0x1fc1c385330775 0x217c308819b113e 0x94103876d0142 0x5040ca83e70332)) (q (w 0x102a03fc0050046 0x19c03f84930262 0x434108807b02ca 0x1ee1ef8177000e) (w 0xf142f786510ba5 0x76c34480d706be 0xd0c287867b11ce 0x1c0a3829b1056))))) (q (q (q (q (w 0x1ec091800d076a 0x111c18388ad07be 0x1fe03d829b0926 0x4c618084670899) (w 0xc1c220802502a1 0xf9c00b807f0262 0x51c14d87c50246 0x1f14218849300f6)) (q (w 0x228c10e87a880ff 0x6c43a9882c8263 0x9444f81cb121e 0x546003807b0246) (w 0x172c2f087c90ac5 0x94103850f0e9e 0xa5a0b2c61110be 0x10dc15c831b0882))) (q (q (w 0x72c0a881b1121e 0x1fc0988165045e 0x1ec0918585001a 0x1c012821107be) (w 0xc6c223829680f7 0x1fe2038437105a 0xc841ca80610fd1 0x72c487840700fe)) (q (w 0x1ec0308007113e 0x48e190807a80ff 0x17442f687c90acd 0x596087856682a3) (w 0x624287861108e1 0x1fe03f8585004a 0x111c0de882d03f9 0x124c091830702aa)))) (q (q (q (w 0x18403f81470536 0x1ec03080f300f6 0x1cec02640618262 0x104203dc83f0052) (w 0x1adc01287fd057a 0x3c40fe81d503ae 0x18410e80670282 0x1ec0c3804c80ff)) (q (w 0x3e4086807f0052 0x18410e81fd0366 0x1360a080eb0282 0x1ee23080ed0b45) (w 0xb0203fc1c10e69 0x1e2075c5e508c2 0x3ac1ef85a100f6 0x94103807f03d6))) (q (q (w 0x1614030810d01da 0x174a026c3df009a 0x87402640798462 0x14262404d87c2) (w 0x4c030804880f7 0x23c1db407f8a1e 0x24c23b40eb8126 0x2c22382410c16)) (q (w 0x4c022807f059e 0x22a076c1cb0336 0x1eaa045c00903ba 0x3ac479808b08ee) (w 0xa143fa87008117 0x9641f58477067e 0x19140b686f1006e 0x1014076808b0016)))))) (q (q (q (q (q (w 0x72c009819b008a 0x1f5a01bc50f00fe 0xdc024407f859e 0x1403284ca806f) (w 0x16b447585468117 0x81c09f881f074e 0x3b6057884a81d7 0x1972079c0130bdd)) (q (w 0x70448740f982ce 0x55612780b68247 0x159c348820d0695 0x8d412181750ce6) (w 0x5b60da80e10c06 0x5d609d804f0a15 0x5de00e80170c0d 0x314397818d05c1))) (q (q (w 0xf8405f418988aa 0x210c00480390286 0x1b0423f82b08317 0x20b445a41a38862) (w 0x6c60d588248353 0x18f20dec82b0bdd 0x17ba0e2c3c70792 0x56412441c98c06)) (q (w 0x77e09d84610a16 0x8ea10fc83d040d 0x56410f42318d02 0x8ce1138206843f) (w 0x4dc09c81b702c5 0x135c26981f503e6 0x58410f85aa826f 0xb2411d41618bd6)))) (q (q (q (w 0x56426986910366 0x56407441b78526 0xee2074c2070526 0x25c06c8087066e) (w 0x19a409c81e902c6 0x17bc16482790332 0x2164092857901d2 0x83c0b0804f09aa)) (q (w 0x17ac1038293040a 0x1792043c1b7041a 0x664334813b09c6 0xebc096825104f2) (w 0x13540db8205010e 0x81c149816102b2 0x21e060804f00d6 0x55c15384f50a51))) (q (q (w 0x179409d82af07fa 0x17bc20581371172 0x5f401284d509a6 0x81c25885eb02ba) (w 0x3660068568812f 0x3a60b0817d075e 0x81c42c81290ad1 0x58404380e9025b)) (q (w 0x102c24287ae810f 0x216401288831172 0x1b4c04b40e9840e 0x21640be80e9080e) (w 0x9cc11840978526 0x135c2698097040a 0x5840ac8293040e 0x25c0958554812f))))) (q (q (q (q (w 0x21e0b08207010e 0x25e10380250b31 0x174c05183dd01b1 0x5f404b80870152) (w 0x3661338554810f 0x81c0d780e989aa 0x81a09bc199010e 0x166209bc13709ce)) (q (w 0x94269812d0d22 0x4da09cc3af040e 0x134448f413783a6 0x22e4251840a82af) (w 0x15a20aec0250862 0x9e4102822b02f6 0x216404b813b09a6 0x6640c24161840e))) (q (q (w 0x58604b808702c2 0x15ea0aec15d040d 0x9542d581638d76 0x5ee10384d1049e) (w 0x5742f281610486 0x5760be808710b2 0x135404b81750aa9 0x58e268816282c3)) (q (w 0x5d6121808702f5 0x16ac0da84010bd5 0x25c04384d509a2 0x5f4228875102f7) (w 0x6160d0819d026e 0xbec3a882db02f5 0x60423985c70612 0x68409c804f030a)))) (q (q (q (w 0x8142aa8161033a 0x4a4092812b01d2 0x81c26a827d04f2 0x57409b808702fa) (w 0x1354350413782ea 0x1554043819909ae 0x96c1038137035e 0x11a4064408782ba)) (q (w 0x9ec12784830862 0x21c0be82270d4a 0xebc15d8479040e 0x229410b85a88193) (w 0x11342f783fb0a12 0x3a40ac81a705ca 0x1154239819904ea 0x4ac0968097010e))) (q (q (w 0xf742e983f7024a 0xe4427340e9840e 0x1cac21984690a72 0x81c01284050292) (w 0x3a4096c08702fa 0xbac2f7821907be 0x81c01283dd0ab2 0x1b6a074c0c907be)) (q (w 0xdbc197819f07f6 0x4de04b84d3051e 0x4b419184550029 0x21c20283df070a) (w 0xdac197872c802b 0x21c1ee85d309a6 0x174c09b85e5002a 0x81c01283dd0ab2))))))) (q (q (q (q (q (q (w 0x5607483df0b8e 0x13540cc81af01b1 0x81c0ac86a5040e 0x16ac3af816c81b3) (w 0x134409d80d9107a 0x25c043843909a6 0x17bc199856901d2 0xf742e980c9002a)) (q (w 0xb543524015840e 0xf7c2e380e9002a 0xb243394015840e 0x21f40e440c9840e) (w 0x19cc30d824301be 0x3242d5809702fa 0x36600a8207010e 0x19cc30d80df09d1))) (q (q (w 0x25c10380c90b56 0x11541ef812d0bde 0x5600a808701b2 0xccc1fd86db0bdd) (w 0x2a41b7819f065e 0x25c2f285c7051e 0x541ee83df0ba6 0x1e6c144401589a6)) (q (w 0x1a7421340c985c6 0x4d409d85e5114e 0x135445f40d9812e 0x326064820681bf) (w 0x6bc2aa80d901bd 0xd6425c87090332 0x32610380c90976 0x3662f2813b117d)))) (q (q (q (w 0x1354170815904cd 0x32422a846f010e 0x6bc2aa8199010e 0x81c11981e104f2) (w 0x32421880d88193 0x15540cc809709aa 0x8cc0f08279035e 0x8cc25f40c9840e)) (q (w 0x134c27940d98192 0x220c2f2813b09aa 0x10ac04b80c90466 0x22bc2f740df81b2) (w 0x1640ef40df81be 0xf8422585c70592 0x21c0be84d709a6 0x179423c8409012e))) (q (q (w 0x115406482331106 0x174c1cd80f3010e 0xa1c266408781be 0x540be80d9086a) (w 0x18dc051856881b3 0x324119809701b2 0xe8c46640d9810e 0x25c04380d90736)) (q (w 0x216406482330982 0xf744664015802a 0x81c00a8652810f 0x81c00a84168193) (w 0x37e12d885881b3 0x2164103812502c5 0x83c2f840e981b2 0x5640c8813503ea))))) (q (q (q (q (w 0x90c12785ab01d2 0x542c281ab09a6 0x216404382070ad2 0x17ba074c4d7012e) (w 0x213c18a84430912 0x6440ee89190b56 0x192c10281f5026a 0x25c42c808701d2)) (q (w 0x542c281ab09a6 0x10a2092c20709ae 0xf342f5843d07f6 0x1a400d812502d2) (w 0x6440ca803902b2 0x192c10281f5026a 0x134c268845101d2 0x542c281ab09aa))) (q (q (w 0x216404382070256 0xbc406c84d7012e 0x16140d5888d01be 0x36442c8207002a) (w 0x1a629c85ee8037 0x216400d81290d49 0x542c282070356 0x6ac012839c8037)) (q (w 0x21e10380150b0a 0x28c0fa820506ad 0x10c4062802d0ad2 0x4d400d84d3010e) (w 0x542c281ab0322 0xb604b820709ae 0x81a043c6e90bdd 0x55a051c01b0e22)))) (q (q (q (w 0x31604b802d02b2 0x17bc06282c90b55 0x8cc13c82430146 0x542c282070356) (w 0x11dc13c40a38036 0xaec1d9834f0466 0x11e40518207056e 0x1aec2d540a38036)) (q (w 0x9e42bd82430592 0x3640518233023e 0xb40ac801b09a2 0x28e00980c9040e) (w 0x90c164891f0b55 0x1344119809704f2 0xb40ac801b040e 0x16140d580a30bde))) (q (q (w 0x137c00ac207002a 0x1b34049835e8037 0x198a016c0990f12 0xf7c27c85190782) (w 0x5412e83ce812f 0x28e48a85ba8133 0x2661ef81cd0131 0x1642c281430215)) (q (w 0x174c25585e5027a 0x3740d2862d10c6 0x171c26e819b0026 0x2662bd83df0132) (w 0x1eca062c67d0f1d 0x32635581690cf6 0x14841058209072d 0x161400182ab010a)))))) (q (q (q (q (q (w 0x16402a805705f2 0x2341de83350662 0x1cf426f804906de 0x53c2cc88790152) (w 0xf942dc810504ba 0x174c0df809907be 0xf7c2e380150026 0x156121826c8007)) (q (w 0x41412e81690c16 0x15e10280030132 0x15c0a580550185 0x91c1fd80c5040a) (w 0x41412e80c9008a 0x21e42f2814f0132 0x4c00185d307be 0xf7c12e814f0306))) (q (q (w 0xe0098079002a 0x9bc0cc81a30be1 0x174c082825d0942 0x101402285b90052) (w 0x5400980990006 0x171c00a86d480ab 0x70422e40578092 0x15c2c281430a6a)) (q (w 0x4c12e804500aa 0x264001840507be 0xa1c234872a80ab 0x51436d8425067e) (w 0x10140098007108a 0x1cac234819280b3 0x2c143816b0076 0x10140eb81c70a46)))) (q (q (q (w 0x75c291403b8026 0x101401d8719050a 0xbcc483408d8026 0x24201818d04be) (w 0x14d40468539121e 0x4c02b858500b2 0x91202cc40507be 0x162046c4050026)) (q (w 0x6942028013048a 0x97404c800300aa 0x141400640038026 0x8a424d89048027) (w 0x8441ef81ba80ab 0xbb40754059802a 0xc241ee83df0812 0x15602a86a68133))) (q (q (w 0x26400382f50b09 0xd7c08380030686 0x1be4353846d0096 0x12f419583230e3e) (w 0x7740ed81d9043a 0xf741ef8205044e 0x1541fb83f307e2 0x1661d2805880ab)) (q (w 0xfc40f181e10095 0xfcc02a84c107ee 0x162025c3230656 0x119c453804b0006) (w 0xfdc261846d04fe 0x7aa025c3f300aa 0x229c353804b092a 0xfcc02a84c107ba))))) (q (q (q (q (w 0x44c087853c8097 0x1014179871880ab 0x85c1fd81f680b3 0x2a42f78333036a) (w 0x53c2cc81cd00b2 0xa141ee85d30422 0x26626e83df0d4e 0x27c062c21b03d9)) (q (w 0xccc3af856901da 0x118c02c85850bde 0x53c2f885c7039a 0xfdc1f985ab0132) (w 0xa141ee85d30096 0x146a04cc3df0d4e 0x80a04fc0150092 0x27a064c0cd0f7e))) (q (q (w 0xf74108804b0132 0x11ac01386488133 0xf7c01687890ec6 0x1a9c0b483f307e2) (w 0xf7c0e68099004f 0x1792016c4630b0a 0x137c193850f00b2 0x1554028802d11ea)) (q (w 0xf742e9804b0c2a 0x541ef82110612 0x1854108802d079e 0xb600a804b07ba) (w 0x6c23180270b09 0xb42e340598422 0x10fc187402d87be 0x84c45285ef0ebe)))) (q (q (q (w 0x262066c015014a 0x12c099850f00b2 0x1dcc2f5825b07ba 0x12c10885ef0be2) (w 0x1aaa02cc01504b6 0x2ac0058629006a 0x1a9c04e80c9015e 0xfdc1f983f1064e)) (q (w 0x2640e580250006 0x159201ac059005a 0x2641088605004e 0x9e00a825b006a) (w 0x26401380cd0be1 0x9e025802d021a 0x173202cc0150631 0x157c1098605010a))) (q (q (w 0x1642c280270ba2 0x43402a80990422 0xf74025802d04b6 0x14f2013c015006a) (w 0xf742a48553019a 0x101443c82fc80ab 0x143c0cd80450ba6 0x144316802709b6)) (q (w 0x96c086809900aa 0xf74184804b005a 0x4ca013c03507be 0x9a016c611080a) (w 0x71c2f740278656 0x12e24b85ee806b 0x17ba028c4990bdd 0x10142f740558916)))))))) (q (q (q (q (q (q (q (w 0x26623c840a810b 0xfb204ec01504e1 0x541f440ab802a 0x33600a84b48193) (w 0x12ca06cc015096d 0xce42f740dd802a 0x3a619d85ee81bf 0x17ba075c4790685)) (q (w 0x72c2f740ed867a 0x42e00a8664820f 0x17ba089c4790811 0x1c942f7411f8d52) (w 0x4ae39685ee824b 0x1d52096c7570bdd 0x1de42f74137802a 0x4ee29185ee8273))) (q (q (w 0x17ba09ec7a10bdd 0x54248414b8fde 0x2f605e85ee82af 0x17ba0aec8230bdd) (w 0x227c2f741618e32 0x5b630585ee82c7 0xc3a0bac78f0bdd 0x23cc2f7417b802a)) (q (w 0x60e48785ee8303 0xb020c2c6ff0bdd 0x1f7c2f74193802a 0x4ce23c8132833b) (w 0x7aa008c0150021 0xe442f7419f88f2 0x1b600a806c8343 0x17ba0d1c2810bdd)))) (q (q (q (w 0xd1c2f741a78732 0x6de3d885ee835f 0x17ba0ddc7110bdd 0x543f041c1848a) (w 0x72600a8516838f 0x17ba0e5c4f10bdd 0x5420c41d388ee 0x11e4287401588f2)) (q (w 0x77e1db85ee83b7 0x17ba061c0c30bdd 0x49c2f741e3845e 0x56e0ad85ee824f) (w 0x542091c1230bdd 0x1142f7415188f2 0xfe01f85ee808b 0x17ba0bfc17f0bdd))) (q (q (w 0x25c2f741e98a2a 0xee01d85ee812f 0x17ba046c08d0bdd 0x77443240038006) (w 0x7b60d5835683d7 0x15e20f9c2110035 0x5fa0dcc5db0372 0x174c1d08615094e)) (q (w 0x80e049884083eb 0x11f442987eb08ad 0x18c0ca832111ba 0x83621580d8840f) (w 0x85e00d80d90211 0x86600680130ff9 0x2a10fc41300a9 0x6b402f807d008e))))) (q (q (q (q (w 0x17e0538532808f 0x422014c0290b71 0xdaa03ec8ef0162 0x18441ef85d310be) (w 0xcbc05080b9009a 0x2a058c3e1011e 0x23c058822f815e 0x160c42f80aa8163)) (q (w 0xc1c0f983df0612 0xa1c0de807b05a6 0x13401b833f01d6 0x18ea03dc00b00c2) (w 0xf7c184885f0156 0xa1c0de82d3060e 0x2bc19f80eb00f6 0x2c4005804d002e))) (q (q (w 0x1363e983e1011e 0x13411783df001d 0x352026c025011e 0x48a03ac0750436) (w 0x1d402d818b080e 0x3141ef83db001a 0xd5414287f7000a 0xf6c04780eb067e)) (q (w 0x10a03ac04d07c2 0x79420380f701ea 0x4bc01f81530246 0x101c0c14043804a) (w 0x16c194807b83f6 0x31c02180770072 0xd4c1aa830700ea 0x19404780eb067e)))) (q (q (q (w 0xf7c1f083db001a 0x1ec0cb4039809a 0xe416780410cba 0xf6c1ef800d00ca) (w 0x23c1f080eb009a 0x6c25581f88073 0x6e2c2804f1256 0x32021c11d01f5)) (q (w 0x6e2026c3df01f2 0x197431f803d0086 0x1741ef800d0dfa 0xdbc250804d06a6) (w 0xcbc14583550fee 0xa14151805d0ba6 0xb2a01ec831067e 0x934148801b0712))) (q (q (w 0xdbc0bc83410c76 0x6e2e9821106d2 0x6c021c21b007d 0xdc0f3832f05e2) (w 0x6e1a280310516 0x6a018c3050099 0xf41ef80310dfa 0x3ac14283530546)) (q (w 0x2e405087f7067e 0xe41bf808f003e 0x23c01c801f0016 0xc620d85f08037) (w 0x111c43080870d35 0x740de8017060e 0x24a41b54039803e 0xe423684bd0bba)))))) (q (q (q (q (q (w 0x7405088470472 0xd4c1ef800d02ee 0x174c3fb833f050a 0x740de81bf065e) (w 0x2ec05f801f01d6 0x70201cc08f0036 0x1fec2368427080e 0xb4c183800d108e)) (q (w 0x5c00f801d000a 0x2fc05d83df0072 0xcfc14380eb0036 0x16aa00dc3e1011e) (w 0xa1c19f40398522 0x94498814c807b 0x13e129889a809b 0x4ea02dc22703d9))) (q (q (w 0x23438b405d8296 0x75c09d828705a2 0x2141ef80f30306 0x1400381bd028a) (w 0x21401d818280eb 0xd403489068077 0xec0048801031a 0x1c84079802707be)) (q (w 0x1d40de81ef010a 0x2004222844a806b 0xee07980450e2e 0xf7c01d80090245) (w 0xd40a1808501e6 0xcfc0954035837a 0xa5414c82d10012 0x214172819d0512)))) (q (q (q (w 0x1414f403b806a 0x67406f83df05a2 0xec142803505ca 0x166a01dc12b010a) (w 0x1eda034c91d04d2 0x3b40054075852a 0xa0c0958855053a 0xd404280750e56)) (q (w 0x10601d81390082 0x10414383df0e55 0x65438b4041810a 0x20640108469011a) (w 0x3cc14f8161000a 0x11141ef8285006a 0x86042803b0082 0xd409580f310a9))) (q (q (w 0x240b740418042 0x75c0a48183008a 0xa6412f813b031a 0xd4042877d056a) (w 0x102010c0210076 0x70a010c02107be 0x3cc1f1403584a6 0x1060ed80370077)) (q (w 0xa1419f878100a9 0x11422180270d36 0x41c020802101a6 0x5a40ed800b0262) (w 0x94c0b640418336 0x38c0ed804100eb 0x8dc373404181ca 0x8140fe820104d2))))) (q (q (q (q (w 0x5a40c88199013a 0x168203bc143021a 0xf7c0a7407b8326 0x3a4144405b80b6) (w 0x130421a87f7010f 0x12c0ec848303a6 0x15a400885dc811b 0x176079805c811f)) (q (w 0x2761e483c70e1d 0xf9426c84db011d 0x702047c5d30182 0x17c2058c04903b6) (w 0xdbc229832f126a 0x29c02481db09b2 0x23c2ee83df10f2 0x3cc0cd80850ba6))) (q (q (w 0x3cc0e0408f83b6 0x3cc04780b0814f 0x1364040408f83b6 0x17ac0c285e48103) (w 0x2c60be892b08c2 0x72205cc0210335 0x1240f940bb8422 0x31612981a6817f)) (q (w 0x13b200ac2110029 0x26421440c78422 0x324156809c81ab 0x27605580cd01b2) (w 0x1af206fc21103e1 0x84409b40e58422 0x46108801081d3 0x9b2075c21103ed)))) (q (q (q (w 0x84400040ed8422 0x15e10880568003 0x85a04fc211013d 0x84403440f58422) (w 0x1de108807680d3 0x213a047c211011d 0x73c20340f791a6 0x3ee0a3879281f3)) (q (w 0x46a08ec19f03e5 0xe2c06e411b87be 0x4de106847481bb 0x4e62b4861b0b71) (w 0x177408881170ece 0x218c17f411187ba 0x87404a87f6822f 0x256079813d024a))) (q (q (w 0x113c032865d0225 0x58c062412582d6 0x43c08285690436 0xa09dc0250b72) (w 0x47c01281470c52 0x3a20a4c5ab03be 0x11841ee85d3071e 0x15a402a8585065e)) (q (w 0x20b410d81dd02d2 0x5242f28407093e 0x16ac0ae85f1020e 0x30c12180e48293) (w 0x18b40f981cd00c2 0x59c0a18633016a 0x17c401285b90352 0x18620381070336))))))) (q (q (q (q (q (q (w 0x81403081d902b5 0x7ca030c5ab02ba 0x179423085f1093e 0x202072c15d010a) (w 0x174c0a488790142 0xdc2e380f30076 0x574030808501ca 0x90c07640e58b56)) (q (w 0x3942c281690476 0x8142d58107004a 0xc01d406180c2 0x78412980550036) (w 0x764083802503fe 0x58c06181fe81cb 0x87403040c3820e 0x4ec11680e50186))) (q (q (w 0x64c1ee807880c3 0xd941dc40c3829e 0x73408081170326 0x171c27780c30042) (w 0x166403580610b56 0x42c2406b87be 0x103403081e709fa 0x1ac2aa40018042)) (q (w 0x21ea000c1e70002 0x5e00c801707ae 0x3ec19980af063d 0x174c1ef85f10002) (w 0xb5c238400187ba 0xf7c0a7809e8033 0x1cd2000c00107ba 0x4111805303ae)))) (q (q (q (w 0x9400c858480a7 0x3ec00cc04907be 0x7c40540619096 0x1ae0008061003a) (w 0xcc077802900d1 0x1cd41f781b303aa 0x7ac10e83d306b6 0x12400380250d6e)) (q (w 0x664029800101e2 0x5c0cb884702b2 0x75407e4017803a 0xf4c1ad873507de) (w 0x3c435b81eb043a 0x5c00c40018002 0x200bc06100d6 0x129c0018079028e))) (q (q (w 0xf742e98025002e 0xf7c02c85c68003 0x4c4099401783b6 0x5e00083dd002e) (w 0x51c00f817701a9 0x400b858507ce 0x40c0854017828e 0x1540e5837307f2)) (q (w 0x211c0cc86b703d6 0x47c083810d004e 0xf740a38175040a 0x1d40b880170002) (w 0x9400b80030042 0x11200bc001000a 0x66c00cc407023a 0x76c08e401f85ae))))) (q (q (q (q (w 0x152019c2d70053 0x1a6c0f582851082 0x1d42218131004e 0xcc08380450006) (w 0x1c012801d003e 0xf7c00b800107ba 0x4c401681f2800f 0x77c00184070082)) (q (w 0x41ee8025008a 0x1c1ef801705ae 0xf741ef82d70052 0x640004007802e) (w 0x5c1ef813f07ba 0x44c0f140198336 0x50400c883b0c0e 0x400b80070b0a))) (q (q (w 0x3a000c00507be 0x1606083e5005e 0xca40b581d10169 0x262003c62b0286) (w 0xe6c21384230312 0xf8401d879906ea 0x16140a7843107ba 0x1b200bc3e105be)) (q (w 0x88400b83e10166 0x2442f8401987b2 0x53a00ec5b90216 0x5c1f0801d0032) (w 0x50c1c083d88033 0x6ac0d68018803b 0x84c08540198332 0xa60da8692803f)))) (q (q (q (w 0x171400f810d0b16 0x161400684630aba 0xf8401d81990032 0x6600b84dd07ba) (w 0x8b426e80570b09 0xb618482be803f 0x53a017c4fb027d 0x6400f802f000e)) (q (w 0x15ea003c3e1045a 0x231411a402f8272 0xa401780338a1a 0x8941e584dd036a) (w 0x64069801f01c2 0x8841f083dd0076 0x5c00385990be2 0x171401985ac8053))) (q (q (w 0x37a017c58b036a 0x9e40c88205026a 0x180c11a824302b2 0xa42c5802f036a) (w 0x6400f800701c2 0x34c1ee83e10076 0x1b1a003c01709ba 0x118c2c2822501ae)) (q (w 0x118c2c2804f107e 0xac11080d3022a 0x6600385ab07ba 0x16143c481690229) (w 0x42a00fc0d708c6 0x16e40a780770122 0x17ac23185850be2 0x1c2d581990356)))))) (q (q (q (q (q (w 0x116c1f080170032 0xf842e384630b0a 0xc32003c0d303e6 0x17942f88431116e) (w 0xf8401d849d094a 0x12a42cc800707ba 0xf741f0803b000e 0x74402a40078222)) (q (w 0x5942db401783ba 0xa612180c68033 0x61a015c0070ba5 0xaa017c561000e) (w 0xbe2ee802f071a 0x1c2e9838f0be1 0xaa020c5690067 0x193a00ac1db002a))) (q (q (w 0x1a7c1ef85c708be 0xbe020802f070a 0x6dc49d4041802a 0x1662022c13d0056) (w 0x1140f9804f811e 0x1041c28033027a 0x8428340338ad2 0xbc01940418146)) (q (w 0xbc0038150805f 0xac01785328067 0xca022c02b014a 0x18b2019c02b0ec2) (w 0xec01b81f3000e 0xb40e340378066 0x6c00b402d89ba 0xb200bc03f07b2)))) (q (q (q (w 0x43400385d3005e 0x602016c0370be2 0x1d7c0bd848f065e 0x18ec03d40378426) (w 0x17240198037000e 0x942d885db000e 0x8340f74037805a 0x1724052836d0516)) (q (w 0x176c10980070c76 0x36201fc0250b62 0x1754052836d081e 0x57a029c0070b92) (w 0x14c01f8583002e 0x1c31d8033005e 0x942d885db0426 0x94007802d006e))) (q (q (w 0x174c30980be801f 0x103c2164017800e 0xf2428881570a56 0xa941b580c90662) (w 0x27410a86d10156 0x15642f880070ba6 0x174c3098033005e 0x42016c007001e)) (q (w 0x1c00785d30c26 0x177400285dd005a 0x164402780ba800b 0x16e2007c3df0b16) (w 0xbc0078025057e 0x18442f88021004e 0xac00380450042 0xac02f800f800a))))) (q (q (q (q (w 0xbc15f4011805e 0x4da016c4af004e 0x7cc16b85850356 0x83c01685b9011e) (w 0x12bc00880210be2 0x9c017802b001e 0x165a007c00507be 0xbc00c802500be)) (q (w 0x16e2008c0070ba6 0x174a00cc025021e 0x642ac8011114a 0x2ec4784011800e) (w 0x3a016c0ad0b72 0x13c01640198032 0xb600385d307be 0x13c0f982d7082d))) (q (q (w 0x843088019005a 0x1c00781030022 0x13e2007c00507be 0xf7c01381f3057e) (w 0xac2f884a10336 0x460078005005e 0x440f9810f09f1 0x17c4250819b07be)) (q (w 0x46002800f0056 0x3d200cc59303e5 0x23bc2c281b10856 0xf7c00c820f03e6) (w 0xac2f884a10336 0x44012802f001e 0xf8a002c569000a 0x254002400f800e)))) (q (q (q (w 0x1c0d24011802a 0xcbc07440118022 0x1401780bf126a 0x46008802b002a) (w 0x6600280450129 0x6cc2cc82090e71 0xbc1b5832f00aa 0x16e4002804b09ba)) (q (w 0x174c00c87c9014a 0x660178011000e 0x120c07f82031269 0x10c41fa83ab05de) (w 0x6dc39786bf025a 0x472016c0270042 0x6940f9402f800e 0x192c05885848067))) (q (q (w 0x6ec1138871011a 0x440028025000e 0x161201bc0450032 0x1f201fc2d700b6) (w 0xf7c022803f0042 0x12c40088037004e 0x162b48019000a 0x34008c1250045)) (q (w 0x5e42994019800a 0x8c05086610ba6 0x26406d830507b2 0x3400381430032) (w 0x24a42e94019800a 0x642cc4037800e 0x174c01b8941001e 0x440024019800e))))))))) (q (q (q (q (q (q (w 0xde00380308023 0x36c14586e307b1 0x1c2e980110132 0x1374002800d006e) (w 0x3840e283be8023 0xfe2e983890666 0x1162cc89410ba5 0x5f421c8465007e)) (q (w 0x136c2068005001a 0x64008800705e2 0x3aa01fc015001e 0x18d405481b50666) (w 0x112027c0070ba6 0xfc04c804f000e 0x3c00c801109ba 0x1e62008c5dd002a))) (q (q (w 0x3c00880050616 0x10c416c87988033 0x442e980190132 0x38c01a4011800e) (w 0x1fcc18184ea8033 0x6b4190821908fa 0x140068063000e 0x8e0118004806b)) (q (w 0xfe1d1822904ad 0x44c007844f0045 0x8e002800d0022 0x8c00380310089) (w 0x44c0078797007e 0xba007c0050022 0x8e008800f06ba 0x179401184590bd5)))) (q (q (q (w 0x5ca007c00f0022 0x1fcc19080470012 0x4640fe4009800a 0x40a1821b003a) (w 0x161426e81db000a 0xf7c00a85c708c6 0x7c01c4011801e 0x2a41b782f7110a)) (q (w 0xf7c2e380110b32 0x5426e800f03b6 0xf7c0a7802b0666 0x245a007c015001e) (w 0xf32008c0050252 0x6ac07b884f009a 0x1200ac005001a 0x220a00ec00f0086))) (q (q (w 0x3c00282290096 0x1400e800c803f 0x1c018836c8047 0xc1a015c0070ba6) (w 0x240c015828b08d6 0x1fc03282cf02d6 0x182400580a1080e 0x86c15981e90246)) (q (w 0x1844002800d001e 0x3c01d8023000e 0x2a011c00f012a 0x1e5c47c8697010e) (w 0x3c042812b089e 0x1664105809c8017 0x184c00780370be2 0x17742dc80070ba6))))) (q (q (q (q (w 0xbe00f802b8046 0xc1c145873d0b31 0x11543448473031e 0x174203890b059a) (w 0x12c1c283a90746 0x174c002800d02fe 0xac017800f000e 0x8e007803b0046)) (q (w 0x1400680350011 0x3c08281030076 0x1400385450026 0x4e00f80098046) (w 0x17418e81ad01f1 0x2540bf804b0752 0x24009800f000a 0x1400680230a8a))) (q (q (w 0x682004c00f0076 0x2dc005884f1222 0x3400780050356 0x24007803b000a) (w 0xae422181a08027 0x6ac05b80150196 0x94002800d001e 0x3e2009c0090026)) (q (w 0x192c04681a1062e 0x4c11581ab03da 0x1c01d8009004a 0x26002800d001e) (w 0x3440978073040d 0x1a2436783b1019e 0x1c404480bd00a2 0x7400381af0136)))) (q (q (q (w 0x2400581270826 0x14006800f0076 0x1c01880c88017 0x17c2009c83f020a) (w 0xf402a848f01ba 0x11b4215830705a6 0x19c4218145084e 0x21404181a30536)) (q (w 0x29c209801904a6 0x2400e85d30c26 0x3c01d8013000e 0x4e00f8005001a) (w 0x24d400c87f702fd 0x560078005000e 0x6c073841f0115 0x21a43ee80550126))) (q (q (w 0x140538413080e 0x34007803b001e 0x4c00cc009000a 0x104c12984f68037) (w 0x6c011c00f014e 0x1400680090026 0x2c01485da8027 0x742c785b1003e)) (q (w 0x34007803b0236 0x42a005c013000a 0x210c0cc81ad0a8a 0x94c00a81a30c72) (w 0x3c01d801d0b62 0x4c002800d0012 0x4e00c800b8016 0x1400680230011)))))) (q (q (q (q (w 0x32005c00b0026 0x2c004800502aa 0x740e680168013 0x3c004802107be) (w 0x18fc13585e88017 0x174c1ef84a100de 0x24010840d000e 0x23bc0f38471001e)) (q (w 0xf7c024800f0042 0x3600585850012 0x23bc006861308e1 0x174c1ef800b0b0a) (w 0x240108049000e 0xeb40db400b801e 0x24002800f0016 0x2c03c80be8017))) (q (q (w 0x2c1ef814f000e 0x1c0fa400b8012 0x2fc0048005004a 0x8416b400d8016) (w 0x3c008858511de 0x34008c00907be 0x4062400b8016 0xcc000c009001e)) (q (w 0x36001800b000e 0x4e00780090172 0x36007800d0011 0x3c00480230005) (w 0x20200ac0130016 0x17942e380a9051e 0x16642e983df001a 0x3c00480030002)))) (q (q (w 0x161400980070016 0x240028415002a 0x123c10f400d8016 0xe141b580cd065e) (w 0x4241e8820b07f2 0x9c01086cf005a 0x14090809709ba 0xc00085990152)) (q (w 0x3402080110016 0x1c007800907be 0xb5c01185848003 0x3400880030002) (w 0x2c00483df001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h62 h79 h90 h95 h109 h119 h120 h123 h125 h126 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2084432 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1392 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u1 Z9 1)⟩,⟨Z405,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2935 u185 185),Z405⟩,⟨Z723,(R u111 Z1986 111),Z3500,Z723⟩,⟨Z1136,(R u111 Z2214 111),Z4019,Z1136⟩⟩,⟨⟨(R u65 Z130 65),Z1427,Z2636,(R u65 Z130 65)⟩,⟨Z512,(R Z1795 u97 97),(R u63 Z3024 63),Z512⟩,⟨Z816,(R u120 Z2047 120),Z3729,Z816⟩,⟨Z1188,Z2256,Z4056,Z1188⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),Z2732,(R u65 Z239 65)⟩,⟨Z565,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z565⟩,⟨Z960,(R (R Z2115 u97 97) u109 109),Z3901,Z960⟩,⟨(R u90 Z1265 90),(R (R (R u45 Z2300 45) u47 47) u173 173),Z4109,(R u90 Z1265 90)⟩⟩,⟨⟨Z333,(R u63 (R u15 Z1569 15) 63),(R u63 Z2824 63),Z333⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1932 98),(R u63 Z3270 63),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1038,Z2170,Z3931,Z1038⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 (R u111 Z2425 111) 127),Z4155,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1400,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),(R u65 Z437 65)⟩,⟨(R u15 Z780 15),Z2011,Z3602,(R u15 Z780 15)⟩,⟨(R Z1154 u151 151),Z2228,Z4035,(R Z1154 u151 151)⟩⟩,⟨⟨Z172,(R u90 Z1436 90),(R (R Z2646 u119 119) u123 123),Z172⟩,⟨(R u15 Z531 15),(R u34 Z1803 34),(R u63 Z3031 63),(R u15 Z531 15)⟩,⟨Z822,(R u120 Z2056 120),Z3794,Z822⟩,⟨Z1216,Z2265,Z4063,Z1216⟩⟩,⟨⟨Z288,Z1514,(R (R Z2747 u119 119) u125 125),Z288⟩,⟨Z598,(R u45 Z1867 45),(R u63 Z3137 63),Z598⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2122 34),Z3907,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,(R u45 Z2331 45),Z4115,Z1273⟩⟩,⟨⟨(R Z348 u79 79),Z1606,(R u120 Z2898 120),(R Z348 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1943 98),Z3323,(R (R Z667 u79 79) u109 109)⟩,⟨Z1064,(R (R Z2192 u47 47) u171 171),(R (R Z3939 u62 62) u126 126),Z1064⟩,⟨Z1343,(R (R Z2458 u47 47) u176 176),Z4160,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1412,Z2606,(R u1 Z103 1)⟩,⟨(R u65 Z449 65),Z1765,(R (R (R Z2990 u26 26) u50 50) u62 62),(R u65 Z449 65)⟩,⟨(R u15 Z784 15),Z2026,Z3633,(R u15 Z784 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2235,Z4044,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R Z1470 u157 157),(R u120 Z2678 120),Z194⟩,⟨Z547,(R u98 Z1826 98),Z3071,Z547⟩,⟨(R Z828 u79 79),(R u45 Z2065 45),Z3823,(R Z828 u79 79)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2270,Z4070,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1529,Z2753,(R u15 Z309 15)⟩,⟨Z615,(R (R Z1900 u97 97) u109 109),(R u63 Z3232 63),Z615⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3915,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2368,Z4122,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z384,(R Z1631 u160 160),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z384⟩,⟨(R Z694 u142 142),Z1958,Z3357,(R Z694 u142 142)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u111 Z2197 111),Z3950,(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1363 u155 155),(R u111 Z2463 111),(R (R Z4167 u62 62) u126 126),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1421 90),(R Z2619 u179 179),(R u65 Z126 65)⟩,⟨(R u90 Z495 90),Z1780,(R u90 Z3001 90),(R u90 Z495 90)⟩,⟨Z793,Z2041,Z3644,Z793⟩,⟨Z1182,Z2250,(R (R Z4049 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R Z1494 u95 95),Z2700,(R u65 Z232 65)⟩,⟨(R Z560 u79 79),(R u98 Z1837 98),Z3111,(R Z560 u79 79)⟩,⟨Z934,Z2093,Z3866,Z934⟩,⟨(R (R Z1256 u17 17) u26 26),Z2275,(R (R Z4078 u62 62) u126 126),(R (R Z1256 u17 17) u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R u63 Z1560 63),(R u63 Z2817 63),(R u15 Z320 15)⟩,⟨(R u15 Z619 15),(R u34 Z1910 34),(R u63 Z3237 63),(R u15 Z619 15)⟩,⟨Z1023,(R u98 Z2157 98),Z3923,Z1023⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2379 u109 109) u126 126),Z4138,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z401,(R (R Z1654 u95 95) u128 128),Z2912,Z401⟩,⟨Z718,(R (R Z1979 u47 47) u167 167),Z3491,Z718⟩,⟨(R u18 Z1087 18),Z2205,Z3959,(R u18 Z1087 18)⟩,⟨Z1375,(R Z2487 u128 128),Z1375,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1393 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),(R Z2938 u185 185),(R u1 Z420 1)⟩,⟨Z777,(R u111 Z1989 111),Z3521,Z777⟩,⟨Z1142,(R Z2220 u123 123),Z4025,Z1142⟩⟩,⟨⟨Z139,Z1430,(R (R Z2641 u119 119) u123 123),Z139⟩,⟨(R u15 Z518 15),(R Z1796 u97 97),(R u63 Z3025 63),(R u15 Z518 15)⟩,⟨Z817,(R u120 Z2051 120),Z3756,Z817⟩,⟨Z1190,Z2257,Z4059,Z1190⟩⟩,⟨⟨Z244,Z1500,Z2733,Z244⟩,⟨(R Z590 u140 140),Z1852,(R (R Z3122 u123 123) u128 128),(R Z590 u140 140)⟩,⟨Z961,(R (R Z2116 u97 97) u109 109),Z3902,Z961⟩,⟨(R u90 Z1267 90),(R (R (R u45 Z2302 45) u47 47) u173 173),Z4111,(R u90 Z1267 90)⟩⟩,⟨⟨Z336,(R u63 Z1571 63),(R u63 Z2826 63),Z336⟩,⟨Z650,(R u98 Z1936 98),(R u63 Z3271 63),Z650⟩,⟨Z1039,Z2173,Z3934,Z1039⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4156,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z443 65),Z1746,(R (R Z2961 u123 123) u125 125),(R u65 Z443 65)⟩,⟨(R u15 Z781 15),Z2013,Z3604,(R u15 Z781 15)⟩,⟨(R Z1155 u151 151),Z2229,Z4038,(R Z1155 u151 151)⟩⟩,⟨⟨Z185,Z1439,Z2647,Z185⟩,⟨Z541,(R u34 Z1810 34),(R u63 Z3035 63),Z541⟩,⟨Z823,(R u120 Z2057 120),Z3799,Z823⟩,⟨(R u120 Z1217 120),Z2266,(R (R Z4064 u62 62) u126 126),(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1525 u26 26) u62 62),(R (R Z2748 u119 119) u125 125),(R (R Z296 u66 66) u86 86)⟩,⟨Z612,(R Z1875 u33 33),(R u63 (R u45 Z3138 45) 63),Z612⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2125 34),Z3909,(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,(R u45 Z2333 45),Z4118,Z1274⟩⟩,⟨⟨Z353,Z1617,(R u120 Z2901 120),Z353⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1948 98),Z3325,(R (R Z668 u79 79) u109 109)⟩,⟨Z1065,(R (R Z2193 u47 47) u171 171),Z3944,Z1065⟩,⟨Z1344,(R (R Z2459 u47 47) u176 176),(R (R Z4161 u62 62) u126 126),Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1413,Z2613,(R u65 Z115 65)⟩,⟨(R u65 Z450 65),(R Z1769 u33 33),(R (R (R Z2991 u26 26) u50 50) u62 62),(R u65 Z450 65)⟩,⟨(R u15 Z785 15),Z2029,Z3639,(R u15 Z785 15)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2240,Z4045,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1471 u157 157),(R u120 Z2679 120),(R u65 Z225 65)⟩,⟨Z548,(R u98 Z1827 98),(R Z3092 u188 188),Z548⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u45 Z2076 45),Z3848,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1235,Z2271,Z4073,Z1235⟩⟩,⟨⟨Z310,(R u90 Z1532 90),(R (R (R Z2779 u50 50) u56 56) u62 62),Z310⟩,⟨Z616,(R (R Z1903 u97 97) u109 109),(R u63 Z3233 63),Z616⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3916,(R u18 Z973 18)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2370,(R (R Z4123 u62 62) u126 126),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z396,Z1644,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z396⟩,⟨Z698,Z1959,Z3375,Z698⟩,⟨(R (R Z1074 u81 81) u86 86),Z2200,Z3952,(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1364 u155 155),(R u111 Z2466 111),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u90 Z1423 90),(R Z2620 u179 179),(R u65 Z127 65)⟩,⟨(R u90 Z497 90),Z1791,(R u90 Z3007 90),(R u90 Z497 90)⟩,⟨Z796,(R u120 Z2043 120),Z3661,Z796⟩,⟨Z1184,Z2252,Z4050,Z1184⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1495 u95 95) u125 125),Z2712,(R u65 Z233 65)⟩,⟨(R Z561 u79 79),(R u98 Z1838 98),Z3113,(R Z561 u79 79)⟩,⟨Z935,Z2100,Z3868,Z935⟩,⟨(R (R Z1259 u17 17) u26 26),(R u45 Z2282 45),Z4103,(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨Z329,(R u63 Z1562 63),(R u63 Z2820 63),Z329⟩,⟨(R u15 Z621 15),(R u34 Z1911 34),(R u63 Z3238 63),(R u15 Z621 15)⟩,⟨Z1025,(R u98 Z2160 98),Z3925,Z1025⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2380 u109 109) u126 126),Z4139,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z402,(R (R Z1655 u95 95) u128 128),Z2928,Z402⟩,⟨Z719,(R (R Z1982 u47 47) u167 167),Z3493,Z719⟩,⟨(R u18 Z1093 18),(R u111 Z2207 111),(R (R Z3960 u62 62) u126 126),(R u18 Z1093 18)⟩,⟨Z1381,Z2488,Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z2525,(R u65 Z24 65)⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2946,(R u1 Z426 1)⟩,⟨(R u15 Z778 15),(R u111 Z2002 111),Z3553,(R u15 Z778 15)⟩,⟨(R Z1151 u151 151),Z2223,(R (R Z4033 u62 62) u126 126),(R Z1151 u151 151)⟩⟩,⟨⟨Z158,(R u90 Z1432 90),(R (R Z2642 u119 119) u123 123),Z158⟩,⟨(R u15 Z519 15),(R u34 Z1800 34),(R u63 Z3029 63),(R u15 Z519 15)⟩,⟨Z819,(R u120 Z2053 120),Z3765,Z819⟩,⟨Z1196,Z2259,Z4060,Z1196⟩⟩,⟨⟨(R Z272 u2 2),Z1502,Z2736,(R Z272 u2 2)⟩,⟨Z592,(R u45 Z1854 45),(R u63 Z3135 63),Z592⟩,⟨Z962,Z2117,Z3903,Z962⟩,⟨(R u90 Z1268 90),Z2329,Z4112,(R u90 Z1268 90)⟩⟩,⟨⟨Z342,(R u63 (R u15 Z1572 15) 63),(R Z2829 u56 56),Z342⟩,⟨Z652,(R u98 Z1937 98),(R u63 Z3274 63),Z652⟩,⟨(R Z1048 u17 17),Z2184,Z3935,(R Z1048 u17 17)⟩,⟨(R u90 Z1337 90),Z2435,(R (R Z4157 u62 62) u126 126),(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨Z88,Z1402,Z2594,Z88⟩,⟨(R u65 Z446 65),Z1752,(R (R Z2964 u123 123) u125 125),(R u65 Z446 65)⟩,⟨(R u15 Z782 15),Z2016,Z3613,(R u15 Z782 15)⟩,⟨Z1156,Z2230,Z4039,Z1156⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1447,(R (R Z2670 u50 50) u56 56),(R (R Z190 u66 66) u84 84)⟩,⟨Z542,(R u34 Z1811 34),(R u63 Z3036 63),Z542⟩,⟨(R Z825 u79 79),Z2059,Z3817,(R Z825 u79 79)⟩,⟨(R u120 Z1218 120),Z2268,Z4067,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1526 u26 26) u62 62),(R (R Z2750 u119 119) u125 125),(R (R Z298 u66 66) u86 86)⟩,⟨Z613,Z1881,(R u63 Z3139 63),Z613⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2126 34),Z3912,(R (R Z967 u81 81) u84 84)⟩,⟨Z1277,Z2342,Z4119,Z1277⟩⟩,⟨⟨(R Z377 u136 136),(R Z1629 u160 160),(R u120 Z2904 120),(R Z377 u136 136)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1949 98),Z3328,(R (R Z670 u79 79) u109 109)⟩,⟨Z1069,(R (R Z2195 u47 47) u171 171),Z3945,Z1069⟩,⟨Z1345,(R (R Z2460 u47 47) u176 176),Z4165,Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1414,(R Z2615 u179 179),(R u65 Z117 65)⟩,⟨(R u65 Z452 65),Z1778,Z2994,(R u65 Z452 65)⟩,⟨(R u15 Z786 15),(R Z2034 u56 56),Z3641,(R u15 Z786 15)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z4047,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1473 u157 157),(R u120 Z2690 120),(R u65 Z226 65)⟩,⟨Z554,(R u98 Z1828 98),(R Z3094 u188 188),Z554⟩,⟨Z917,(R u45 Z2077 45),Z3849,Z917⟩,⟨Z1248,Z2272,Z4074,Z1248⟩⟩,⟨⟨(R u15 Z315 15),(R u90 Z1538 90),(R u120 Z2782 120),(R u15 Z315 15)⟩,⟨Z617,Z1905,(R u63 Z3234 63),Z617⟩,⟨(R u18 Z984 18),(R u98 Z2152 98),(R (R Z3917 u62 62) u126 126),(R u18 Z984 18)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2376 u109 109) u126 126),Z4135,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z398,Z1646,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z398⟩,⟨Z700,Z1961,Z3488,Z700⟩,⟨(R u18 Z1081 18),(R u111 Z2201 111),Z3955,(R u18 Z1081 18)⟩,⟨(R Z1366 u155 155),(R u111 Z2468 111),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u90 Z1424 90),Z2624,(R u65 Z128 65)⟩,⟨Z498,Z1792,(R u63 Z3019 63),Z498⟩,⟨Z814,Z2044,Z3690,Z814⟩,⟨Z1185,Z2254,Z4053,Z1185⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),(R Z2722 u181 181),(R u65 Z237 65)⟩,⟨(R Z563 u79 79),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R Z563 u79 79)⟩,⟨Z936,Z2106,Z3895,Z936⟩,⟨(R u90 Z1262 90),(R u45 Z2293 45),Z4105,(R u90 Z1262 90)⟩⟩,⟨⟨Z330,(R u63 (R u15 Z1563 15) 63),(R u63 Z2821 63),Z330⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1916 34),(R u63 Z3241 63),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1027,(R u98 Z2163 98),Z3928,Z1027⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 (R u111 Z2414 111) 127),(R (R Z4140 u62 62) u126 126),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z403,(R (R Z1656 u95 95) u128 128),(R Z2933 u185 185),Z403⟩,⟨Z720,(R (R Z1983 u47 47) u167 167),Z3495,Z720⟩,⟨Z1129,(R u111 Z2209 111),Z4017,Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),Z2499,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1399,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z25 65)⟩,⟨(R Z429 u137 137),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R Z429 u137 137)⟩,⟨(R u15 Z779 15),(R Z2007 u119 119),Z3582,(R u15 Z779 15)⟩,⟨(R Z1153 u151 151),Z2224,Z4034,(R Z1153 u151 151)⟩⟩,⟨⟨(R Z165 u2 2),(R u90 Z1433 90),(R (R Z2645 u119 119) u123 123),(R Z165 u2 2)⟩,⟨Z522,(R u34 Z1802 34),(R u63 Z3030 63),Z522⟩,⟨Z820,(R u120 Z2054 120),Z3773,Z820⟩,⟨Z1199,Z2261,Z4062,Z1199⟩⟩,⟨⟨Z275,Z1503,Z2745,Z275⟩,⟨Z597,(R u45 Z1866 45),(R u63 (R u45 Z3136 45) 63),Z597⟩,⟨Z963,(R u34 Z2119 34),Z3906,Z963⟩,⟨(R u90 Z1271 90),(R u45 Z2330 45),(R (R Z4113 u62 62) u126 126),(R u90 Z1271 90)⟩⟩,⟨⟨Z345,(R u63 (R u15 Z1573 15) 63),(R u120 Z2897 120),Z345⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1942 98),Z3317,(R (R Z666 u79 79) u109 109)⟩,⟨Z1063,(R (R Z2191 u47 47) u171 171),Z3938,Z1063⟩,⟨Z1341,(R (R Z2457 u47 47) u176 176),Z4159,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,Z2600,(R u1 Z91 1)⟩,⟨(R u65 Z447 65),Z1763,Z2965,(R u65 Z447 65)⟩,⟨(R u15 Z783 15),Z2020,Z3632,(R u15 Z783 15)⟩,⟨Z1158,Z2233,Z4041,Z1158⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1469 u157 157),(R (R Z2673 u50 50) u56 56),(R (R Z191 u66 66) u84 84)⟩,⟨Z546,(R u34 Z1814 34),(R u63 Z3037 63),Z546⟩,⟨(R Z827 u79 79),Z2064,Z3818,(R Z827 u79 79)⟩,⟨(R u120 Z1228 120),Z2269,Z4068,(R u120 Z1228 120)⟩⟩,⟨⟨(R u15 Z308 15),(R u90 Z1527 90),(R (R Z2752 u119 119) u125 125),(R u15 Z308 15)⟩,⟨Z614,Z1894,(R u63 (R u45 Z3140 45) 63),Z614⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),Z3913,(R u18 Z971 18)⟩,⟨Z1280,Z2344,Z4121,Z1280⟩⟩,⟨⟨(R Z378 u136 136),(R Z1630 u160 160),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z378 u136 136)⟩,⟨Z671,(R u98 Z1950 98),Z3353,Z671⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2196 u47 47) u171 171),Z3946,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1350,(R u111 Z2462 111),(R (R Z4166 u62 62) u126 126),Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1418 u26 26),(R Z2616 u179 179),(R u65 Z125 65)⟩,⟨Z460,Z1779,(R u90 Z2995 90),Z460⟩,⟨(R u15 Z787 15),(R u120 Z2040 120),Z3642,(R u15 Z787 15)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2249,Z4048,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R (R Z2697 u84 84) u114 114),(R u65 Z231 65)⟩,⟨Z558,(R u98 Z1836 98),(R Z3096 u188 188),Z558⟩,⟨Z922,Z2080,Z3854,Z922⟩,⟨Z1251,Z2274,Z4077,Z1251⟩⟩,⟨⟨(R u15 Z318 15),(R u63 Z1557 63),(R (R (R Z2804 u86 86) u114 114) u126 126),(R u15 Z318 15)⟩,⟨Z618,(R u34 Z1906 34),(R u63 Z3236 63),Z618⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3918,(R u18 Z985 18)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2378 u109 109) u126 126),Z4136,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z399,Z1649,(R (R u120 Z2911 120) u128 128),Z399⟩,⟨Z711,Z1970,Z3489,Z711⟩,⟨(R u18 Z1082 18),(R u111 Z2203 111),Z3958,(R u18 Z1082 18)⟩,⟨(R Z1367 u155 155),(R u111 Z2470 111),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1426,Z2630,(R u65 Z129 65)⟩,⟨(R u90 Z501 90),(R Z1794 u97 97),(R u63 Z3023 63),(R u90 Z501 90)⟩,⟨Z815,(R u120 Z2045 120),Z3691,Z815⟩,⟨Z1187,Z2255,Z4054,Z1187⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),(R Z2726 u181 181),(R u65 Z238 65)⟩,⟨(R Z564 u79 79),(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),(R Z564 u79 79)⟩,⟨(R Z941 u17 17),(R (R Z2112 u97 97) u109 109),Z3896,(R Z941 u17 17)⟩,⟨(R u90 Z1264 90),(R (R (R u45 Z2299 45) u47 47) u173 173),Z4108,(R u90 Z1264 90)⟩⟩,⟨⟨Z332,(R u63 Z1568 63),(R u63 Z2823 63),Z332⟩,⟨(R u45 Z628 45),(R u34 Z1923 34),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u45 Z628 45)⟩,⟨Z1037,Z2166,Z3929,Z1037⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u127 (R u111 Z2416 111) 127),Z4153,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z404,(R (R Z1657 u95 95) u128 128),(R Z2934 u185 185),Z404⟩,⟨Z721,(R (R Z1984 u47 47) u167 167),Z3496,Z721⟩,⟨Z1133,Z2211,Z4018,Z1133⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
