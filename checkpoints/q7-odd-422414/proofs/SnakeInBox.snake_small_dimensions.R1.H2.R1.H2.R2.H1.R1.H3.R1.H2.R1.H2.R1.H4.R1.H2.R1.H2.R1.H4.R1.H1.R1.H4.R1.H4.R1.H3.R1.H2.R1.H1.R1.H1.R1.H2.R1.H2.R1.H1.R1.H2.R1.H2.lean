import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (lf 155659) (lf 65424767508519) (lf 133605831098546) (lf 155659)) (node (lf 12013707411) (lf 4228309039) (lf 3326245) (lf 12013707411)) (node (lf 319523) (lf 12470512450370236071954) (lf 15704342556) (lf 319523)) (node (lf 15906349229) (lf 15503777959) (lf 128655746220096) (lf 15906349229))) (node (node (lf 13356032135) (lf 35737953558569) (lf 7986896951) (lf 13356032135)) (node (lf 87421443301511) (lf 811075) (lf 3211625) (lf 87421443301511)) (node (lf 1368103) (lf 118761685926038) (lf 136350046027806) (lf 1368103)) (node (lf 11745419407) (lf 549498535348551754) (lf 131955220676686) (lf 11745419407))) (node (node (lf 11543904397) (lf 136901614297241) (lf 1121530463204868280) (lf 11543904397)) (node (lf 7896026205551422750854) (lf 1777873) (lf 113259361976336) (lf 7896026205551422750854)) (node (lf 3825606697) (lf 1728715) (lf 16241680498) (lf 3825606697)) (node (lf 106114751783057) (lf 1974479) (lf 136354877866086) (lf 106114751783057))) (node (node (lf 113811198697611) (lf 12617924778) (lf 974943) (lf 113811198697611)) (node (lf 87421577519247) (lf 423382350740144142) (lf 117657945423896) (lf 87421577519247)) (node (lf 11611234443) (lf 133056612294818) (lf 105565330604086) (lf 11611234443)) (node (lf 133602945163411) (lf 1085497268139327664) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 1204363) (lf 4353710854812276670486) (lf 68727597867061) (lf 1204363)) (node (lf 12013756563) (lf 4722659250934311747632) (lf 3244331) (lf 12013756563)) (node (lf 1368227) (lf 16309182611) (lf 1015836) (lf 1368227)) (node (lf 279249568330498086) (lf 13282160193960349040680) (lf 12885917760) (lf 279249568330498086))) (node (node (lf 11342651529) (lf 66524279136281) (lf 2039929) (lf 11342651529)) (node (lf 118207768879239) (lf 14430101703) (lf 3277173) (lf 118207768879239)) (node (lf 88859811084653856798556166) (lf 1777753) (lf 12215148598) (lf 88859811084653856798556166)) (node (lf 62125695688749) (lf 15772442795) (lf 126458199326806) (lf 62125695688749))) (node (node (lf 43433863553039) (lf 136902151184553) (lf 8255332459) (lf 43433863553039)) (node (lf 972861642219094152) (lf 1777801) (lf 131951059927056) (lf 972861642219094152)) (node (lf 12416524455) (lf 14094516378) (lf 1335420) (lf 12416524455)) (node (lf 106114751733905) (lf 1925295) (lf 136355146301546) (lf 106114751733905))) (node (node (lf 113811198828687) (lf 1548349) (lf 8658067577) (lf 113811198828687)) (node (lf 10671538318) (lf 13893197967) (lf 133051108442136) (lf 10671538318)) (node (lf 15771984011) (lf 958565) (lf 12214640694) (lf 15771984011)) (node (lf 7852171315) (lf 67627683307571) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 16443654324) (lf 1105927)) (node (lf 1237015) (lf 106115557171377) (lf 3178821) (lf 1237015)) (node (lf 10773348927599370633250) (lf 1761367) (lf 105563719991326) (lf 10773348927599370633250)) (node (lf 97318524510375) (lf 16712016103) (lf 15704342595) (lf 97318524510375))) (node (node (lf 10403045515) (lf 106115288719541) (lf 4722911483303528562744) (lf 10403045515)) (node (lf 118209782145171) (lf 14430036103) (lf 83572547584016) (lf 118209782145171)) (node (lf 100617059360903) (lf 16711885015) (lf 1335363) (lf 100617059360903)) (node (lf 62125695688721) (lf 1941613) (lf 136353804124246) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 9150449853405433594024) (lf 576529479968325692) (lf 113809185431691)) (node (lf 10671579283) (lf 12175328511995280900106) (lf 10200776728) (lf 10671579283)) (node (lf 11879653513) (lf 1777873) (lf 113261375242286) (lf 11879653513)) (node (lf 1466419) (lf 1080992568866095278) (lf 16107143280) (lf 1466419))) (node (node (lf 936828446616682632) (lf 68723839311917) (lf 8658034753) (lf 936828446616682632)) (node (lf 35736342749213) (lf 62127843434513) (lf 1335324) (lf 35736342749213)) (node (lf 4094042157) (lf 531481937547378726) (lf 133053121708086) (lf 4094042157)) (node (lf 12148170901) (lf 4501537041969656250418) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 11208351879) (lf 100617260679318) (lf 8121147479) (lf 11208351879)) (node (lf 47832447049751) (lf 12953518256) (lf 3162451) (lf 47832447049751)) (node (lf 1417385) (lf 4353854987594686316566) (lf 126454441230366) (lf 1417385)) (node (lf 11879702695) (lf 16175145129) (lf 1015875) (lf 11879702695))) (node (node (lf 13624369291) (lf 106115288719513) (lf 136905641107641) (lf 13624369291)) (node (lf 118209782145159) (lf 1712327) (lf 95667175669776) (lf 118209782145159)) (node (lf 8486285992611741450374) (lf 136903762043033) (lf 15436374118) (lf 8486285992611741450374)) (node (lf 132503030849709) (lf 15906717868) (lf 1015909) (lf 132503030849709))) (node (node (lf 96217938927759) (lf 12685041819) (lf 1056831) (lf 96217938927759)) (node (lf 1302683) (lf 128656686538890) (lf 100065759117336) (lf 1302683)) (node (lf 8560118009301034123400) (lf 106994141370980030466244642) (lf 131953073193006) (lf 8560118009301034123400)) (node (lf 12148170899) (lf 576522881959002192) (lf 12148170899) (lf 12148170899))) (node (node (lf 3422724115) (lf 105565801316524) (lf 3178789) (lf 3422724115)) (node (lf 18143888220177) (lf 1974481) (lf 548892) (lf 18143888220177)) (node (lf 12685025453) (lf 15638257831) (lf 113262583201856) (lf 12685025453)) (node (lf 16443187381) (lf 134156727894226) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 4353710855362368127014) (lf 2007157) (lf 1138823)) (node (lf 10403111059) (lf 4228309023) (lf 3211559) (lf 10403111059)) (node (lf 352291) (lf 16309215443) (lf 16107044892) (lf 352291)) (node (lf 8707709976289488486540) (lf 1044962122311188646) (lf 131954281152576) (lf 8707709976289488486540))) (node (node (lf 7305658333200028598407) (lf 35737953558553) (lf 7986798679) (lf 7305658333200028598407)) (node (lf 100615985504407) (lf 1459221260487196738) (lf 3309929) (lf 100615985504407)) (node (lf 30239724216359) (lf 972895731106496662) (lf 10604216350) (lf 30239724216359)) (node (lf 792729753094504590) (lf 549498535348551722) (lf 133054732320846) (lf 792729753094504590))) (node (node (lf 1171471) (lf 106115288703129) (lf 136904768684216) (lf 1171471)) (node (lf 1253401) (lf 1908945) (lf 117657408552976) (lf 1253401)) (node (lf 7046832169) (lf 1728667) (lf 16643981347) (lf 7046832169)) (node (lf 132504104607919) (lf 1974447) (lf 15436054630) (lf 132504104607919))) (node (node (lf 96217938911367) (lf 12617924762) (lf 974911) (lf 96217938911367)) (node (lf 87421510402190) (lf 423382350740111374) (lf 126454038577176) (lf 87421510402190)) (node (lf 15772000427) (lf 827491) (lf 12214362166) (lf 15772000427)) (node (lf 16308920467) (lf 1990771) (lf 16308920467) (lf 16308920467)))) (node (node (node (lf 1335435) (lf 101717107957927) (lf 112434676543674628493180980) (lf 1335435)) (node (lf 14161240211) (lf 4722659250934311747616) (lf 3277107) (lf 14161240211)) (node (lf 1400995) (lf 133055269986450) (lf 10940039198) (lf 1400995)) (node (lf 279249568330498062) (lf 13282196222757368004648) (lf 13825065027) (lf 279249568330498062))) (node (node (lf 5033517067) (lf 66524816023577) (lf 66528306077753) (lf 5033517067)) (node (lf 118209782161559) (lf 15503843527) (lf 3252619) (lf 118209782161559)) (node (lf 100617059377319) (lf 48934106603545) (lf 12885426211) (lf 100617059377319)) (node (lf 62125695688745) (lf 15772246187) (lf 128657222615126) (lf 62125695688745))) (node (node (lf 43433863667727) (lf 136902151184537) (lf 576529479968391276) (lf 43433863667727)) (node (lf 972878684850667668) (lf 1908873) (lf 133050571571216) (lf 972878684850667668)) (node (lf 11342766217) (lf 6376054863) (lf 100067235512366) (lf 11342766217)) (node (lf 132504104607913) (lf 1892559) (lf 15704490090) (lf 132504104607913))) (node (node (lf 7600842263877932630150) (lf 35738221977629) (lf 8658067569) (lf 7600842263877932630150)) (node (lf 87421510402190) (lf 13893165199) (lf 136349643374616) (lf 87421510402190)) (node (lf 8633859947400709554314) (lf 1892455) (lf 126456051843126) (lf 8633859947400709554314)) (node (lf 4094107701) (lf 63228563054643) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 9597689991) (lf 101167352135846) (lf 16645005492) (lf 9597689991)) (node (lf 30238650343447) (lf 106115490054320) (lf 3293509) (lf 30238650343447)) (node (lf 1384611) (lf 4353854988144777773126) (lf 10603749406) (lf 1384611)) (node (lf 97318524510351) (lf 136904835915945) (lf 16107044931) (lf 97318524510351))) (node (node (lf 11476787339) (lf 101717107974297) (lf 4722911483303528431672) (lf 11476787339)) (node (lf 100615985488007) (lf 127008023109831) (lf 9663905808) (lf 100615985488007)) (node (lf 127005875364007) (lf 14564384921) (lf 13825761358) (lf 127005875364007)) (node (lf 62126769446929) (lf 68727060930667) (lf 14362312790) (lf 62126769446929))) (node (node (lf 87420906365063) (lf 9150418326558640242840) (lf 1056891) (lf 87420906365063)) (node (lf 10671579283) (lf 15772278987) (lf 86871619387416) (lf 10671579283)) (node (lf 15637815465) (lf 1769680) (lf 117659421818926) (lf 15637815465)) (node (lf 11289920812058490978322) (lf 1974385) (lf 136355683172466) (lf 11289920812058490978322))) (node (node (lf 7674638247921714299016) (lf 68723839311901) (lf 8657969217) (lf 7674638247921714299016)) (node (lf 18144022437905) (lf 1712335) (lf 11677319196) (lf 18144022437905)) (node (lf 11879686315) (lf 531481937547149350) (lf 136351656640566) (lf 11879686315)) (node (lf 16443154611) (lf 134706483716275) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 8121147447) (lf 13355835527)) (node (lf 87421443301523) (lf 581699) (lf 3293523) (lf 87421443301523)) (node (lf 1482921) (lf 119311441748119) (lf 128653464518686) (lf 1482921)) (node (lf 11879702671) (lf 16712016041) (lf 117661569302606) (lf 11879702671))) (node (node (lf 13624500363) (lf 136902151184567) (lf 136905574121688) (lf 13624500363)) (node (lf 6715326495144419672198) (lf 1777863) (lf 100065222246416) (lf 6715326495144419672198)) (node (lf 8486322021408760414342) (lf 2040025) (lf 15704809578) (lf 8486322021408760414342)) (node (lf 106114751783081) (lf 16108069036) (lf 128658296356966) (lf 106114751783081))) (node (node (lf 113810124972175) (lf 12684976283) (lf 1007735) (lf 113810124972175)) (node (lf 1269907) (lf 5436448843) (lf 105563317338136) (lf 1269907)) (node (lf 1400875) (lf 133606435250403) (lf 133052584837166) (lf 1400875)) (node (lf 16308936883) (lf 576522881959002160) (lf 16308936883) (lf 16308936883))) (node (node (lf 5570453523) (lf 4362592311) (lf 3195173) (lf 5570453523)) (node (lf 35736342732825) (lf 1712273) (lf 13825064988) (lf 35736342732825)) (node (lf 11879686285) (lf 15504007367) (lf 117660629778496) (lf 11879686285)) (node (lf 12685058197) (lf 134156727894194) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 4353710855362368126998) (lf 68727597867123) (lf 1204359)) (node (lf 12013723795) (lf 4228243487) (lf 3162411) (lf 12013723795)) (node (lf 417827) (lf 14430134419) (lf 16241279004) (lf 417827)) (node (lf 1433647) (lf 1908841) (lf 133053792796736) (lf 1433647))) (node (node (lf 92919001325703) (lf 66524816023607) (lf 7986798647) (lf 92919001325703)) (node (lf 118208171548823) (lf 1630279) (lf 3342697) (lf 118208171548823)) (node (lf 56628003282983) (lf 118761685827734) (lf 11678277678) (lf 56628003282983)) (node (lf 1450033) (lf 549497984988561450) (lf 136353267253326) (lf 1450033))) (node (node (lf 25840603766799) (lf 136902151184565) (lf 8389615731) (lf 25840603766799)) (node (lf 3246879176145877778452) (lf 1712265) (lf 126453501706256) (lf 3246879176145877778452)) (node (lf 7046897705) (lf 1663131) (lf 16644333688) (lf 7046897705)) (node (lf 106114751766673) (lf 1925351) (lf 131957099724906) (lf 106114751766673))) (node (node (lf 113810124955783) (lf 12617859226) (lf 778303) (lf 113810124955783)) (node (lf 10671571094) (lf 423381800648753166) (lf 128653061865496) (lf 10671571094)) (node (lf 11745452171) (lf 860261) (lf 113261912113206) (lf 11745452171)) (node (lf 8929043885775664726162) (lf 67627817787443) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 1335443) (lf 101717107957911) (lf 136905641320629) (lf 1335443)) (node (lf 14161436819) (lf 4722659250934311682080) (lf 3309875) (lf 14161436819)) (node (lf 1466531) (lf 5973385299) (lf 95668115193886) (lf 1466531)) (node (lf 279249568330465294) (lf 13282196226605860028456) (lf 14362001475) (lf 279249568330465294))) (node (node (lf 9597722763) (lf 66524279021593) (lf 66527500640313) (lf 9597722763)) (node (lf 100615985488019) (lf 13893165191) (lf 3187075) (lf 100615985488019)) (node (lf 100616656707719) (lf 66526426882073) (lf 12886237248) (lf 100616656707719)) (node (lf 35737416622097) (lf 129207851638955) (lf 131955757547606) (lf 35737416622097))) (node (node (lf 87420906365067) (lf 136901614182553) (lf 4722929499901061333052) (lf 87420906365067)) (node (lf 972878684850667656) (lf 1044953874766020744) (lf 136349106503696) (lf 972878684850667656)) (node (lf 15637749927) (lf 6376054815) (lf 105564793733166) (lf 15637749927)) (node (lf 132504104607889) (lf 1892527) (lf 133057014022256) (lf 132504104607889))) (node (node (lf 1187857) (lf 68723839311925) (lf 8658067521) (lf 1187857)) (node (lf 18144022470681) (lf 936862535504150670) (lf 10201563160) (lf 18144022470681)) (node (lf 3288703019) (lf 57731273252903) (lf 128655075131446) (lf 3288703019)) (node (lf 12416622771) (lf 4501537042520553046098) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 10134560903) (lf 101167352135830) (lf 8121147507) (lf 10134560903)) (node (lf 47830836387863) (lf 12953551032) (lf 3342661) (lf 47830836387863)) (node (lf 1417379) (lf 4353854988144777773078) (lf 113260301500446) (lf 1417379)) (node (lf 11879702699) (lf 16712081641) (lf 16241279043) (lf 11879702699))) (node (node (lf 13624270987) (lf 136901614297269) (lf 4722911483302723125304) (lf 13624270987)) (node (lf 118208171532423) (lf 118211393151111) (lf 86871082516496) (lf 118208171532423)) (node (lf 127005875298439) (lf 16711885015) (lf 14362001443) (lf 127005875298439)) (node (lf 106114751783085) (lf 68727060930637) (lf 15704342629) (lf 106114751783085))) (node (node (lf 96216999387271) (lf 9150449853405299277976) (lf 1056887) (lf 96216999387271)) (node (lf 10671579275) (lf 13893197963) (lf 10939990040) (lf 10671579275)) (node (lf 12416524425) (lf 1859683) (lf 126455514972206) (lf 12416524425)) (node (lf 12282405043) (lf 62129722695761) (lf 16241361010) (lf 12282405043))) (node (node (lf 936845489248256136) (lf 12953559221) (lf 3285391) (lf 936845489248256136)) (node (lf 35736342749209) (lf 14027448465) (lf 12214255644) (lf 35736342749209)) (node (lf 12684992683) (lf 531481387455791142) (lf 12214829110) (lf 12684992683)) (node (lf 12685090997) (lf 134706483585203) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208417415) (lf 31339772813337) (lf 7986896999) (lf 11208417415)) (node (lf 100615582834835) (lf 614467) (lf 3318163) (lf 100615582834835)) (node (lf 1482925) (lf 118211661586583) (lf 131951999451166) (lf 1482925)) (node (lf 11745452199) (lf 1925227) (lf 126457662455886) (lf 11745452199))) (node (node (lf 7453250302387237781643) (lf 101717107875993) (lf 136905574121656) (lf 7453250302387237781643)) (node (lf 7895918115861830975622) (lf 1908935) (lf 105562780467216) (lf 7895918115861830975622)) (node (lf 8486322024707295297670) (lf 1777817) (lf 16107462768) (lf 8486322024707295297670)) (node (lf 97318524493969) (lf 1974507) (lf 131956831289446) (lf 97318524493969))) (node (node (lf 96217938911371) (lf 12013887643) (lf 1007711) (lf 96217938911371)) (node (lf 1269899) (lf 1695823) (lf 10201096216) (lf 1269899)) (node (lf 10994736873683535806474) (lf 128658297348258) (lf 136351119769646) (lf 10994736873683535806474)) (node (lf 12282388627) (lf 576522881958805552) (lf 12282388627) (lf 12282388627))) (node (node (lf 10134659219) (lf 4362592303) (lf 3227941) (lf 10134659219)) (node (lf 35736342732817) (lf 16174948497) (lf 14362001436) (lf 35736342732817)) (node (lf 15906250925) (lf 15504007335) (lf 12885729344) (lf 15906250925)) (node (lf 16443220149) (lf 134156727763122) (lf 16443220149) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 4353710855362368028694) (lf 68727597867093) (lf 1335431)) (node (lf 14161207443) (lf 1581121) (lf 3195179) (lf 14161207443)) (node (lf 811043) (lf 133605092909203) (lf 16643981340) (lf 811043)) (node (lf 26941189349415) (lf 66528037642343) (lf 136352327729216) (lf 26941189349415))) (node (node (lf 11342585993) (lf 31339772715033) (lf 7986667575) (lf 11342585993)) (node (lf 100615582834823) (lf 56630687948871) (lf 3285391) (lf 100615582834823)) (node (lf 56628540203047) (lf 118211594469526) (lf 12214255651) (lf 56628540203047)) (node (lf 35737416622125) (lf 15772442827) (lf 13825441870) (lf 35737416622125))) (node (node (lf 43432789811215) (lf 106115288604825) (lf 8389615723) (lf 43432789811215)) (node (lf 828746454143238280) (lf 1908953) (lf 128652524994576) (lf 828746454143238280)) (node (lf 11879653543) (lf 14161633435) (lf 1015843) (lf 11879653543)) (node (lf 132504104607917) (lf 1925327) (lf 133056611369066) (lf 132504104607917))) (node (node (lf 113811198697607) (lf 11946770586) (lf 576527830432333886) (lf 113811198697607)) (node (lf 10671571086) (lf 14027448463) (lf 131951596797976) (lf 10671571086)) (node (lf 15772016811) (lf 893029) (lf 117659958689846) (lf 15772016811)) (node (lf 3825639475) (lf 67627683438643) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 89070240874630) (lf 101717107859607) (lf 16645005554) (lf 89070240874630)) (node (lf 12080816274) (lf 4722659250934043246624) (lf 3211577) (lf 12080816274)) (node (lf 1859747) (lf 7852466261) (lf 100066161770526) (lf 1859747)) (node (lf 279249018239107086) (lf 136905372803303) (lf 15435874371) (lf 279249018239107086))) (node (node (lf 11476770955) (lf 94300641405253634983526424) (lf 4722911483303528562776) (lf 11476770955)) (node (lf 118208171532435) (lf 15503909063) (lf 3219847) (lf 118208171532435)) (node (lf 127005875314855) (lf 1777879) (lf 548899) (lf 127005875314855)) (node (lf 62126769446959) (lf 1062978719843958954) (lf 133055269191766) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 7084382990303170461848) (lf 576529479968391228) (lf 96216999387275)) (node (lf 972878684850651272) (lf 1663051) (lf 9664692240) (lf 972878684850651272)) (node (lf 12416589993) (lf 6375989279) (lf 11677491246) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 1695919) (lf 136355548954736) (lf 8855234388183685070992))) (node (node (lf 792713258540826760) (lf 35738221912093) (lf 8658034801) (lf 792713258540826760)) (node (lf 18144022470673) (lf 1712209) (lf 10603446300) (lf 18144022470673)) (node (lf 7315234859) (lf 531481937547378758) (lf 131953610063926) (lf 7315234859)) (node (lf 12685058227) (lf 4501537042520553046066) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 101167352037526) (lf 8121147495) (lf 10134610055)) (node (lf 47832447000599) (lf 12953551024) (lf 3162443) (lf 47832447000599)) (node (lf 1482915) (lf 4353854988144777674774) (lf 117658348077086) (lf 1482915)) (node (lf 97318524477583) (lf 136905372803241) (lf 16643981379) (lf 97318524477583))) (node (node (lf 11476885643) (lf 106115288719529) (lf 136905641238745) (lf 11476885643)) (node (lf 118209782210711) (lf 127008023044231) (lf 10939924496) (lf 118209782210711)) (node (lf 6715398561535624495238) (lf 14564384921) (lf 14362632278) (lf 6715398561535624495238)) (node (lf 97318524526737) (lf 68727060930605) (lf 16241279077) (lf 97318524526737))) (node (node (lf 113809185431687) (lf 12685041835) (lf 1056863) (lf 113809185431687)) (node (lf 10671579275) (lf 15772246155) (lf 95667712540696) (lf 10671579275)) (node (lf 15637881001) (lf 63229100089443) (lf 128654538260526) (lf 15637881001)) (node (lf 100617462112403) (lf 62129454063665) (lf 16644014200) (lf 100617462112403))) (node (node (lf 936845489248239752) (lf 12953559213) (lf 3350935) (lf 936845489248239752)) (node (lf 35736342749201) (lf 14027448465) (lf 12885426204) (lf 35736342749201)) (node (lf 11611234445) (lf 15638257891) (lf 12885450816) (lf 11611234445)) (node (lf 12416622741) (lf 133605898215603) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355901063) (lf 66524279136309) (lf 7986896983) (lf 13355901063)) (node (lf 118207768879251) (lf 680003) (lf 3162467) (lf 118207768879251)) (node (lf 98967590600866) (lf 118761685926086) (lf 133051511095326) (lf 98967590600866)) (node (lf 11745452175) (lf 67627280850987) (lf 128656685744206) (lf 11745452175))) (node (node (lf 11543879818) (lf 136901614297257) (lf 136905573990584) (lf 11543879818)) (node (lf 7896026202252887867526) (lf 1630345) (lf 9664225296) (lf 7896026202252887867526)) (node (lf 3288670247) (lf 16711884953) (lf 16241279011) (lf 3288670247)) (node (lf 132503030849705) (lf 1974503) (lf 133056342933606) (lf 132503030849705))) (node (node (lf 113810124955787) (lf 103366039781530) (lf 1007679) (lf 113810124955787)) (node (lf 1302559) (lf 423382350740144198) (lf 113259898847256) (lf 1302559)) (node (lf 11745468587) (lf 133056343859362) (lf 11677958190) (lf 11745468587)) (node (lf 16308953267) (lf 576522881690370096) (lf 16308953267) (lf 16308953267))) (node (node (lf 10403094675) (lf 4362592287) (lf 3260709) (lf 10403094675)) (node (lf 35736342700049) (lf 1728595) (lf 15435874332) (lf 35736342700049)) (node (lf 12684992653) (lf 127008828350631) (lf 126456722931776) (lf 12684992653)) (node (lf 1499191) (lf 1099011914909499570) (lf 1499191) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15322ecc303063d 0x12f22edc1b10366 0x176e2ed84b9035e 0xf7a2eec41706dd) (w 0x1140c545df8bb6 0x178e0d6828e8bc3 0xa3a2f2c12706e9 0x9ec2a545e78366)) (q (w 0x52410a45e984fa 0x17b620b84668bd7 0x9822f7c1270311 0x6bc14745f183be) (w 0x158414185108be7 0x17de05483248beb 0x17e620b84190b51 0x17e42e084230b61))) (q (q (w 0x157420c85528bf3 0x106421385728bf7 0x16c420d85668bfb 0x106c2b545fd8bfa) (w 0x10942e045ff882e 0x177a2ffc5ff0ae6 0x78c00745df870e 0x2dc0754601821a)) (q (w 0x18160fc84128c07 0xc92303c1af0311 0xdca304c2b90582 0x10d2305c417070e) (w 0x105c234860d870e 0x184613f828c8c1f 0xd4a309c243023d 0x2940744615867a)))) (q (q (q (w 0x28c05285668c2f 0x91c067461981ca 0x187629b800e8c37 0x187e19980a50191) (w 0x186e08f833d0c35 0x14a4310c05d001d 0x14dc30d46238a96 0x18960e582988c37)) (q (w 0x3a313c2f906a5 0x14b400746298a92 0xa8c23b84948c57 0x91c30944958902) (w 0x15e41e7854c8c27 0x148c1a685b28c5b 0x14541a6859a8c5f 0x14441a6857a8c63))) (q (q (w 0xd3c1a585168c67 0x35c00746318c62 0xd2c29b863581a6 0x16cc20c85d68c6f) (w 0x169420d85648c73 0x15ec21385608c77 0x143c21385168c7b 0x1906294800e8c7f)) (q (w 0x15d2321c1b5052d 0x53408f4645884e 0x123c257847a8c8f 0x90410a448f8222) (w 0x9d40dd811e8c93 0x14a60bc85290a96 0x354325c05f01cd 0x9dc2a486128c9b))))) (q (q (q (q (w 0x157c0da811e8c9f 0x111422746518a92 0x74c23a848a8ca7 0x6ec2af447588fe) (w 0x14dc08f46518ca2 0x124624882a28a6f 0x14822a4c549023d 0x148232ac5170832)) (q (w 0x120232bc50f0836 0x143a23bc11108ee 0x174073448184f6 0xa0406a854d0cb3) (w 0x39232dc5610c56 0x196c32ec0d10136 0xa4c0b982608cb7 0x1034323465f84ee))) (q (q (w 0x191e084843f0886 0x99a330c03704c1 0x198e06a80e70066 0xc82332c0d901d5) (w 0x17c3154667860a 0x17c02e85508cd3 0x42408682188cd7 0x19be02e80ea8cdb)) (q (w 0x19a42bc467181aa 0x19ce140854c8cd3 0x344315827b0c81 0x1a4075467581aa) (w 0x161c20a85848cef 0x158420d85868cf3 0x15ec20f85848cf7 0x39c05786208cfb)))) (q (q (q (w 0x34c072462181ca 0x11b423485868cff 0x16b41c785a88d03 0x7f40a9811e8d07) (w 0x1a160bc843f0886 0x1a14084810d0425 0x8e414a8299067e 0x7ee0fd808e8d0b)) (q (w 0x1a1e286834d0aa5 0x33c066807d03f5 0x1fe03f808e8d13 0x1a2e2a8834f0a19) (w 0x157a346c44508cd 0x172a347c4f304e6 0x1432348c50104e6 0x1532349c51104fa))) (q (q (w 0x1a4e349827f050a 0x1a56290834f0b49 0x1a5e290834d0b61 0x8ba34cc27f051d) (w 0x1494007422f891e 0x18dc0698668891f 0x18de336800e8a4b 0x3a336c3170af5)) (q (w 0xd5c28d469b8a66 0x7c4047469d8a3e 0x1a7e142818c83e3 0x16ba09cc1090271) (w 0x982350c423083a 0x852351c27503aa 0x1a9e04e86a583ba 0xa2a354c097040d)))))) (q (q (q (q (q (w 0x47412946ab84e6 0xcb421946ad8232 0x46408e82508d5f 0x8e15a802284a3) (w 0xfba358c3b30895 0x2bc00746b383a2 0x7d413146b5816a 0x36407346b783da)) (q (w 0x99c0ba816a8d73 0x101429046bb84c6 0x1afe22e83ee8d7b 0x1602360c2690899) (w 0x148a361c5c9044a 0xecc22846bd8d7a 0x1b1e11482068d8b 0xa2a364c223040d))) (q (q (w 0x13aa365c26304d2 0x10ca366c223044a 0x43c1af46cf8452 0x1b4603280e886bf) (w 0x62a369c03301cd 0x18d41a446d58362 0x36c18283488daf 0x1b6e093818c8db3)) (q (w 0x8a436ec0930409 0x1b8617f83f08dbf 0x80a371c2370525 0x9a4146420383a2) (w 0x1b9e06c82668dcb 0x10ca24cc4ad0931 0x12b424b46e98806 0x1bae04b8204892f)))) (q (q (q (w 0x123a376c2f306a5 0xd22377c06500d2 0x42c35d46f185a6 0x1da379c2670d77) (w 0x115c2f346f58592 0x1a42a645e788ca 0x6b426446f78c66 0x1be60c281af0ab2)) (q (w 0x1bee23084570c19 0x18aa37ec15b04cd 0xf1c2bc46ff81ae 0x17aa380c57b0696) (w 0x4f409c808d010e 0x149433483cb0692 0x14b417982ed00d2 0x15ec1a585790c66))) (q (q (w 0x161c1c2843a8a4b 0x19922efc5df07be 0x18cc2928065003a 0x14962bd834b0af2) (w 0x15ec1a5857905d6 0x1c0e20983fa85d7 0x83c08d830b0886 0x4f409c80870422)) (q (w 0xd2417583cf01d6 0xaac1ae82bb057a 0x15e431980210c6a 0x1c04292857b0696) (w 0x8a42c342ab8a5a 0x74074863285d7 0xf3c1e5813c8a4b 0x18d400780eb015a))))) (q (q (q (q (w 0xb54319852d0a4a 0x15ec1a585790556 0x15ec1a5857905d2 0xaa419342ab8556) (w 0xb5400783050a4b 0xb5431547018a5a 0x1c0615587010162 0x144405b863501c9)) (q (w 0x14b42bc8705869e 0xc92380c7010556 0xc92383c32f0552 0xaac0108709865e) (w 0xbb2380c701003a 0x8400c87010c12 0x1442385c01d0556 0x1c2c2bc834f01d2))) (q (q (w 0xd22385c019003a 0xecc1ee470d8606 0xaac29687048e1f 0x17ac09c47058e16) (w 0x1c4617985788bd7 0x5340a5832f0599 0xbb403083cb0272 0xc1431587110552)) (q (w 0xaa417647138af2 0x149238ac3490062 0x1c4438a800f0162 0x1c2c38285790e26) (w 0x1c06155852d0e02 0x4f2382c3870861 0xb74388470b879e 0x7401083268e2b)))) (q (q (q (w 0x1c2a36bc5110dae 0x1c2e1e587010a5a 0x1c5e00c802105d9 0x1b5a385c7150e16) (w 0x14b43858579069e 0x1c1c2bc46d78556 0x15e403286688e17 0x1c4438b87128cd3)) (q (w 0x1c4e36b82ab0af2 0x161a310c6350c41 0x24422084db0d8e 0xc94208808f0c3e) (w 0x46c0a4814d0296 0x188409e8137055e 0x14b42328461065e 0x144438085610242))) (q (q (w 0x1c4c1818305069e 0xaaa0a5c2ab0dae 0x740108325065e 0x3aa0a5c2ab0296) (w 0x10ec2c3444181a6 0x161a30fc403080a 0x5242c184430c16 0x4ec15d82bd0786)) (q (w 0x14b41c0857f027a 0x8415287010242 0xcbc1a0831e827b 0x4f6155814b027a) (w 0xc9a0a5c2290df5 0x36428842ab856a 0x18aa1c0c579069e 0x36406d86330556))))))) (q (q (q (q (q (q (w 0xe61c08039068e 0xe41a780eb0a21 0xc9416480228703 0xb5418282a90c56) (w 0xe042bc813d0a4a 0x8c07586328047 0xe617480238072 0xc9a1c0c11904a9)) (q (w 0x15e41a5857b0682 0xcbc19045258072 0x3c363c3050c43 0xd429685250036) (w 0x15e41a5857b0046 0xf141af40238072 0x1b6c2b04039875e 0xd242ed808d0432))) (q (q (w 0xf04069857f0b06 0x1bdc334805b0796 0x1c4417683cf0086 0x15ec319834b0af2) (w 0x8c09e84650e12 0x110c0fc84108a4b 0xd3c38546d78876 0x3a37bc5110c66)) (q (w 0x99400d808d0066 0x3641a480eb04c6 0x19a237dc52d04d2 0xc24075857b0696) (w 0x15e2380c3430606 0x18d42bd82ad0696 0x8c29683490642 0x113a156c5250576)))) (q (q (q (w 0xab438085850c3e 0xaec15e86f70df6 0x8c22e84570b12 0x115c2ef40238a4a) (w 0xcbc37642ad8bb6 0x1afc0e882668a4b 0xab42bf45df88c2 0x103c2ef83550706)) (q (w 0xbe436b861f0b06 0x4f41a982ef0586 0xd5c2c0413d8b0a 0x174019813c855b) (w 0x39c288413d809a 0xc74181813d069e 0x1ad406b832f0b12 0x15e41a785110a5a))) (q (q (w 0x177a09ec0230a4a 0xd2401d82d7055a 0x35c2c485850c3e 0x9e408c824e855b) (w 0x7cc20982650886 0xb5c1ae840107f2 0x15fc156870d0076 0x4f418f82bd055e)) (q (w 0x2dc35a80a501ae 0x14942bc834f0a22 0x4f6011852d065e 0x10ea127c14f049d) (w 0xf6c22583850806 0xf6a156c45d08ae 0x54c221431d870e 0x177e0d283de881f))))) (q (q (q (q (w 0xd2c2bc82e901cd 0x4f42bd83450c66 0x117422b84508c3f 0xbb415d83528d6b) (w 0x1c4401180870cd2 0x15ec1a585790c66 0xbb235fc61f027a 0x18d631a80e1003e)) (q (w 0x1c4431a86bf0691 0x15e431980230a5a 0x187c09e857b0696 0x4f61d983d88047) (w 0x3841ecc2f305d9 0xbcc1a982bb0692 0x14b606c80e481c3 0x17ac10c40e181c2))) (q (q (w 0x135626a800e8c3f 0x18ce14c81f5052d 0x18d608d811d039e 0x1afe1e683c906b9) (w 0x3a37bc1fd0825 0x43413341138226 0x94a37dc00f0216 0x1c0614b8295029e)) (q (w 0x99a384c2f90c69 0x134019870903ca 0x39c37d800b00ba 0x39405b831b06a6) (w 0x1bee181830501b2 0xc7a385c04d01cd 0x1bec19783530572 0x1c460ef82188df7)))) (q (q (q (w 0x1bec389c0b50a59 0x1c561c383de8df7 0x1c5e26181b10319 0x15942ce814b0b49) (w 0x16c238cc4df0b42 0x16b42b384e10296 0xcec38c834b0b52 0x1ac17d83530652)) (q (w 0xb641e283c9077a 0x2b404d834905d2 0x34c07280e7010e 0x52e37d80050012) (w 0x1c6634d834b0c39 0xd41a280e5002e 0x99a38dc6fb0296 0x1c7e05f871d83be))) (q (q (w 0x9dc1324721867a 0x1c7c06786130e47 0xd4c38482c5011e 0x17402680330e42) (w 0x5c1a5869b0a66 0x1c6c1a4830b01ca 0x186a299c6fb0296 0x1c24162808f0e46)) (q (w 0x1bec0a5833d06a6 0x125624a81108c27 0x186e14c81790529 0x13401986130e3d) (w 0xc2c299861d00ba 0x52c0728349002e 0xf72299c71b0df6 0x364299461385e2)))))) (q (q (q (q (q (w 0x43c19d87028a67 0xd4c185800f021a 0x17c032863501c2 0xf0402d82e905ce) (w 0x52c37d8533079e 0x167c1a585aa81c3 0x130c1a584c08297 0x16b41a585a085cf)) (q (w 0x18d616183528a67 0x9e2070c0e10d71 0x21c05f470983fa 0xc8238dc3490e1a) (w 0xcdc2fb471f8606 0x117c229828a8bef 0x1c9602284ba8e43 0xc5223ac4750221))) (q (q (w 0x1002393c45d08b6 0x1054233472983be 0x1aae23686aa8e57 0x98a396c4710515) (w 0x11cc233472f81b2 0x1cce1d682668e63 0xe8239ac0d90692 0x98239bc4470766)) (q (w 0x134239cc1f303fa 0x155239dc4b101de 0x77c1fd45ed8bda 0x1cfe13482648e7b) (w 0x1c723a0c099062d 0x72414c474382d2 0x1d1e1c2836e8e8b 0x152a3a4c2a7062d)))) (q (q (q (w 0xe1c2ee474b8506 0x1d362aa85590bbb 0x3aa36ec2830db9 0xd543a6474f80be) (w 0x1d4601a80e68e9b 0xc82390c0f10e41 0xa623a9c31f003e 0x100c22547558436)) (q (w 0x8400f82168eaf 0x1d6e21184668eb3 0x84c10a801d0271 0x1d7e04a83168ebb) (w 0x1d8614181df0a95 0x84a3b1c0d90a19 0x21c10a4765846e 0x1da611d82168ecf))) (q (q (w 0xa8a3b1c2830ec5 0x8ac26b42a38926 0x10040f984128927 0x11bc217476b87f2) (w 0x154a3b6c387082e 0x11c171475b8eb6 0x1dc606e83488edf 0xdba3b9c7470875)) (q (w 0xcb42174775854e 0x1d863b0850c8eef 0x14323bcc1df0bd1 0x214072474b8e96) (w 0x1df6159831e8ef7 0x1dfe072803101d1 0x10fa3c0c223051d 0x2040f847838476))))) (q (q (q (q (w 0xd76087835c83e3 0xd8209bc109026d 0x4340f24361821e 0x5ae085816a83cb) (w 0x1bba09dc1090275 0x43c35f46ef80be 0x1d8e14087628d7f 0x102a1c4c3650711)) (q (w 0xa74168436986d2 0x40e081815c85a3 0xe320aec3650715 0x4140e9438b86ca) (w 0xc0614f830083a7 0xd62094c1010251 0x196c2fa4107820e 0xe36141820486b3))) (q (q (w 0x1dba205c4270e81 0x11b4346465b869e 0x1dbe21384668e83 0x442336c0230cd9) (w 0x11ec088447988f2 0x11f623e811088f7 0x127a088c47f0221 0x12b4242447f895a)) (q (w 0x121e2578486890b 0x11f223dc4af08f5 0x129c088447d8956 0x126e24e849a8223) (w 0x3a151c49d0545 0x45c00741098212 0x43e087800e822f 0x3a085c10b001d)))) (q (q (q (w 0x454007410d821a 0x1276298800e822b 0x3a24fc50b001d 0x150400744a78a72) (w 0x12b629e800e8957 0x3a257c4f1001d 0x14ec00744f18a8a 0x3e25b800e8a17)) (q (w 0x47a003c007023d 0x3408f400b8016 0xd8c1508106801b 0x47e1a6840a820f) (w 0xd8e00580070219 0x5aa205c017017d 0x21c30f44b7806e 0x5d40b54531800a))) (q (q (w 0x2404586f28a73 0x14f632d850c8a77 0xa321c6c0990719 0x119a2a0c5db0d1e) (w 0x2b408745458bf6 0xcc0b547858166 0x98c13382770f0f 0x9cc228478981ce)) (q (w 0x1e36139828c8f17 0x2c0068007091d 0x78405682148f1f 0x1e4e0a382128f23) (w 0x1aee0ef86bb0e39 0x1c9e04a872708cd 0x113a3cac35707d9 0x155a347c54d0d1e)))))))) (q (q (q (q (q (q (q (w 0x9243c747978d62 0x25418a4799848a 0x9cc227479b865a 0x2cc056848e8f3b) (w 0x183630685548f3f 0xe22151c2a30945 0x15521c4c47b0942 0x14c07444a3878a)) (q (w 0x1e8e202876c8f43 0x1e962ad84150d19 0x3a23d3c3b30899 0xed424a47a98166) (w 0x177c14c43b5876e 0x73a1dbc21b0856 0x125614c829502f2 0xede21783b70869))) (q (q (w 0x177e22682690529 0x71c3d5c277052d 0x1ebe10d86aa8f5b 0xc9a298c08d0a61) (w 0x90c3c747b18036 0x29419247b3848e 0x1ede05583248f6b 0x1ac223bc4770949)) (q (w 0xef42ab44a5880a 0x1ee615b83248d63 0x9943ddc1ef03c9 0x1ac23dfc2670f7b) (w 0x23429d46b1888e 0x3f42a0854c8a77 0x150625c84f30a9a 0x1ac62af86b10a89)))) (q (q (q (w 0x15023e0c3290869 0x124c3e047c385f6 0xe1c3e18353067a 0x15642ae83c50aaa) (w 0x18342ac44938a9a 0x17ec249460d8aba 0x157c2a284470aae 0x1a2414a44938d62)) (q (w 0x14f606c853c8d13 0x1f0613b816304c9 0xeda3d9c7b30d11 0x1f043d984d7065a) (w 0xbec16284b90a7a 0xede2ae835305de 0x9d40ef87930f1d 0xa5414c861b0a96))) (q (q (w 0x1574306821b0452 0xedc194833d09ae 0xf142aa82a7070e 0x17ec2a9855d0926) (w 0x11142ad84470aae 0x1ac42ac855f0a8a 0xa94157874c876f 0x1574181876b063e)) (q (w 0x15743d2855e8927 0xd4c15c85d88a8b 0x124a306c32f0bf7 0xc7c157835d077a) (w 0x151419783030ed6 0x77c10943b7876e 0x33c03e808e8927 0x2d43dc407d819a))))) (q (q (q (q (w 0x1ac620e84668a8b 0xc923a6c2bd0dad 0x8ec14947a58562 0x1f0e12582988f73) (w 0x1b5a1cac3950dad 0x83c09b47c58722 0xc941c1801d0292 0x7923e3c2af0886)) (q (w 0x1f2613082650112 0x156a3e5c2c30dad 0x1f14358c5550d62 0x11142af47c5876e) (w 0xedc19d855b0f8a 0x1f360ee82188f8b 0x9823e7c1fd0821 0x1f4e0ef87d182c6))) (q (q (w 0x98a3eac3090801 0x76c1fe47d783be 0xa9c25147d9881a 0x1f6e13b82928947) (w 0x18d23eec1df0eb9 0x1a3a3efc3b70676 0x1554212854b0476 0x10ec201855f078a)) (q (w 0x157c3cb833b0886 0xcec3ef843b0806 0x17ea347c467076e 0x1f043cc45fb8676) (w 0xbec25c85410a7a 0x17ec2a984a306a6 0x1f1419d87df0886 0x1a3c2238557076e)))) (q (q (q (w 0xbbc1a944a38abe 0x128e1db833b0946 0xcec25186270ab1 0xc05d43b7876e) (w 0xe5c1c781388947 0x14f60fe8262872f 0xa522a0c4050ca5 0x3743a145fb8476)) (q (w 0xc1c05883208ca7 0xc2406d83488d1f 0x1f1618383208f2f 0x99a3efc40307f9) (w 0x21c3be47e183c6 0x4da3f1c2b3064a 0xcdc3da4137828e 0x1f9605680e48f6b))) (q (q (w 0x155c22383cb0d61 0x157c1db8551078e 0xcec2f6855c8d63 0xf1c2ab84470796) (w 0x17b62af83b70aa2 0x1f9e18182a9063d 0x111c35885ed0eb6 0xf1c1e585570aaa)) (q (w 0xede1db85510abe 0x157c234833b0ab9 0x15622f6c353076e 0xedc2af846b05f2) (w 0x92422143b78bda 0x1ac63b0855a8bdb 0x10f23adc4110879 0x51c0e7476183fa)))))) (q (q (q (q (q (w 0x1fa622c8540839f 0x4223f5c2770f31 0xc923f6c01d010e 0x1cd420042b5856a) (w 0x1fc60b282648fdf 0x15ca3f9c15b0315 0x59c13347f58456 0x1fe60b482668fef)) (q (w 0x1b123fdc1b30519 0x6bc14647fd888e 0x200606c83488fff 0x99a401c0f10519) (w 0x1902402c26503de 0x4da403c00d0016 0x201a09bc019032e 0xf142b54197800e))) (q (q (w 0x34c04d80ea900f 0x202e0ed82609013 0xa52406c2470531 0x78c131480f8486) (w 0xb2e16580769023 0x204e0ed840d07f5 0x205613b8275032d 0x205e132808904c1)) (q (w 0x20661218247032d 0x12360f4848d03a5 0x206e04280170219 0xf6c1b881870745) (w 0x61e22e846108ae 0x9e2220c0af0881 0x207e0bc881d83de 0x432410c21104cd)))) (q (q (q (w 0xd5c1ba4823810a 0x2096057867e86eb 0x1efa413c3030801 0x1fbc16c482982ca) (w 0x3fc2f3482b8c02 0x99c13a81e48bcf 0x2bc26a482d84ca 0x35c073482f89c2)) (q (w 0x20ce24284789063 0xdca41ac1af0f01 0x71c3ed4373824e 0xb1c15e8324906f) (w 0x20ee024818c9073 0x14e613180330a71 0xc9a41ec1810775 0x2b430e483f855e))) (q (q (w 0xc2c3b848418166 0xc00480be9087 0x1db6196876c908b 0x84c423c0b31045) (w 0x11843ca4849842e 0xd5c1f7479588ba 0x213622e84611097 0x12d232dc2f10cb5)) (q (w 0x1302427c0490096 0x213e4278515008a 0xf7a428c2a705c5 0x19cc2b0485385e2) (w 0xa0428745e98bd2 0x109c18a4673850a 0x11cc2e848558132 0x216618183f890af))))) (q (q (q (q (w 0x216e2bc804b0a21 0x1ac614280df0d61 0x217600580070955 0x217e0dd81b5000d) (w 0x21860dd81b510b9 0x218e0dd81b506c5 0x1c24f810b0dcd 0xa0c006800b06c6)) (q (w 0x91c1218239032e 0x28403180e890cb 0x68c1e6813a90cf 0x21963d588648277) (w 0x3440718193102d 0x43412f40e38136 0x219c073819300ba 0x127a071c0d901c6))) (q (q (w 0x38c42f800b001a 0x8e40da81970506 0x219414882470486 0x19ce339874a81c7) (w 0x19cc3a5c0d904c9 0x1d2a434c78f02e6 0x21a4140881902e6 0x219414880e30ce6)) (q (w 0x38e12382430472 0x120240cc0d504c9 0x127a240c5f504fe 0x17d600680070016) (w 0x10c2432c0db04cd 0x11640ef851f0d7a 0x10c2434c52108c6 0x147a435c46308b2)))) (q (q (q (w 0x21ac20186bd07f6 0x21a6290838710d2 0xf0c35f85190a3a 0x904349821b079a) (w 0x18aa436c0e30902 0x594003886f801a 0x1164382487182be 0x2c437487388c6)) (q (w 0xf0c2c1486f800e 0x21de30283fa90eb 0x161243cc3c90b01 0x21cc20184050e7a) (w 0xf0c35f857f0b06 0x9fc2c38589079a 0x1a4c240824110da 0x18aa436c0e30436))) (q (q (w 0x28c388487b80c6 0x117c359821890fb 0xd5c20280a308c6 0x161c2bf887d0b0a) (w 0x4e400c866490fb 0x101443985830786 0x21f410588770b0a 0x21b410d823d0146)) (q (w 0x161c1ce835d0afe 0x219c1ac487d81c6 0x38c436887d0bd2 0x21f6050866486b3) (w 0x4ec02e865d0c55 0x21bc0ba817910ce 0xd64120824d0bd2 0x93643680e303ea))))))) (q (q (q (q (q (q (w 0x67c404887d0215 0x934436874b02ca 0x212a126c0e30bd2 0x21ea1acc585080a) (w 0x28c10c480980ba 0x117c388835890f7 0x161c43d81d108c6 0x21b412682410146)) (q (w 0x19921acc0e30afe 0x1974404487b8146 0x93443d80190272 0xd640a480e310da) (w 0xd6606886fe849b 0x1f9237fc52d10d9 0x17a243dc2190112 0x20242f4487f879a))) (q (q (w 0x38c37f80a30136 0x28c43f488190da 0x38c126888101d2 0xa9c2bd424d90da) (w 0xf242f4487f8afe 0x9342c086ff0146 0x982126c86d01c6 0x9342c446ff83ea)) (q (w 0x1a416c40e381c6 0x394436424d8692 0x220e20288729103 0x39a442c06301d5) (w 0x28c050809b0c46 0x9ec13e886d1102 0x7b437f40e381c6 0x53c0a481a28dff)))) (q (q (q (w 0x38c06c886c9103 0x221e031863681c7 0x2dc444c0d30c6d 0x223635f83fa9117) (w 0x222e07280d71115 0xcd4192488f816e 0x224e18386209123 0x18c02c805d001d)) (q (w 0x225e16c8348912b 0x110244cc0b51109 0x22640858305049a 0x9360b3816501b2) (w 0x18da220c2f10279 0x4c410c489b816e 0x9141248006913b 0x202413d8622913f))) (q (q (w 0x19d2311c18500c6 0x188c07480e7016a 0x221c0744675904a 0x208c1304887816e) (w 0x2dc06a813b0522 0x3a40738881016a 0x208c13348a1849a 0x18c02e80d901ca)) (q (w 0x221a450c24d1142 0x228433a80b70efe 0x36444c4675904a 0x22860468266910f) (w 0x2dc02680530c6d 0x65c14087989147 0x1e6612482450476 0x1902452c38307a1))))) (q (q (q (q (w 0x132a453c48f0502 0x10ca454c4cf080a 0x226c45348ab8652 0x39c0198264915b) (w 0xefc1ae48af81aa 0x1c6c0f248b1877a 0xd407186b704ce 0x39405b80e70066)) (q (w 0x19d438988ad01aa 0xa042a94713904a 0x206c131471b8ace 0x211406c881b81ce) (w 0x19ca456c71301c6 0xffc2b848b381b2 0x1e2437b83ad0fd2 0x21c2b9834904ce))) (q (q (w 0x2fc41185750f32 0x22b400b826904ee 0x22cc07280e7108a 0x38c33987130bd2) (w 0x156a3b1c763075b 0x1cd437b87e907fe 0x15742af80870f12 0x9a43f580bf1046)) (q (w 0x39c42288ad002e 0xeb4140876301ca 0x19cc2f480e30e26 0x229c019882c875b) (w 0x1d1403543ff8bd2 0x2141a4878905a6 0xeb41ff8009010e 0x19cc07280e7002e)))) (q (q (q (w 0x17a413a82770f1e 0x1e24169882a8e6b 0x2404381e30f2e 0x1d8e07280e7002e) (w 0xcc1d783bd0775 0xa43d94799806a 0x1cd43b180bf067a 0x17a413b82750f1e)) (q (w 0x19cc07280e7002e 0x22bc40d40298622 0x1d8e01a870c8e6b 0x5c41288a707fe) (w 0x1ece33980e501ce 0xfdc15d87991149 0xffc13387710d12 0xcc01a805f108a))) (q (q (w 0x54413b80170012 0x54c0e580e7026e 0xa0440a83ad0532 0x17a43d9871b0052) (w 0x4de33980e50e6a 0x1ac04386f10f11 0x72409b86411046 0xa414088150532)) (q (w 0x5c39a87b30e36 0x19cc2f480e501ce 0x31a014c8b3075a 0x960508025011e) (w 0xa5209bc0630d71 0x4dc01443ad84ea 0xffe0ca86fe826f 0x14a614a85290531)))))) (q (q (q (q (q (w 0x6143c4c4d910da 0x1e6609b84810052 0x21b414c83ad10bd 0x12043cc828309a6) (w 0x120209bc029026e 0x17d23ccc86d0532 0x1e640dd81b5075a 0x120401484d310da)) (q (w 0x1e6414187888f33 0x1e2601481850902 0x64c3ccc10d04cd 0x3640c9c29900ba) (w 0x197401480e30c46 0x21c44b47b38d72 0x59c40dc0e50fd7 0x344034805d04ce))) (q (q (w 0x20ac41180e49057 0xa402e84d501a2 0x21b609b87890f66 0x1352452c0d101cd) (w 0x4dc3c487b31062 0x1e2443688a510da 0x17d41418196826f 0x188e31180e68f13)) (q (w 0x39405f86750325 0x4dc061802900c6 0x364014862301ce 0x9d437f82948327) (w 0x19d645281928c47 0xa433a882b0325 0x1ece004881a8ceb 0x64c068877b0ce9)))) (q (q (q (w 0x15bc141851c8327 0x64c14b84808ceb 0x20ae12482989037 0x24002860110ed) (w 0x21b4441857090db 0xf3435f86750ad6 0x15cc14c821b0786 0x20ac01482830aea)) (q (w 0x206c13b82750f12 0x1462441c1930902 0xf0c1e6867510e6 0x1484114851f0d7a) (w 0x116422648a58a1e 0x22b61d988a788be 0x21b2457c30907f9 0x4dc01488a50d7e))) (q (q (w 0x9dc13a87891056 0x220c0c984811036 0x206e0c984810532 0x76413a80db04c5) (w 0x206c0da81bb0f12 0x76601481930902 0x120401481850a51 0xa2294c2830326)) (q (w 0x9d414b852907fe 0x15b2294c1930902 0x9a422c83c90ffa 0x120414b83c30cea) (w 0x15d414181930052 0x6ec3c4481b8506 0xa4294881b036a 0xa52294c1930902))))) (q (q (q (q (w 0x6ec3c4827507fe 0x64c0148481036a 0xc843a980ba87ff 0x206e1e2851a8f13) (w 0x146c28a83870881 0xf341e483cf0a32 0x1106290852308b2 0x220402a804f093d)) (q (w 0x12d435f887704ae 0x22941e186750882 0x9dc13a85f51056 0x14a41ff82970532) (w 0x4dc0c9848103b2 0x1540d140298052 0x6fc0dc85f4826f 0x6e6163843e8327))) (q (q (w 0xffe20881d9887a 0x15e0288057093d 0x1a4a1f7c69d07dd 0x11ac09e44418786) (w 0x14a623587a6827b 0x84a33ac23b0fb5 0xcb426c486d8476 0x8ec22148838ae6)) (q (w 0x22ce06987e4914b 0x21ea45ac2370531 0x18d4221487b815a 0x34c06b8108916f) (w 0x22ee0f982129173 0x189a45ec2bd063d 0x71c2fa48bf867a 0xf1428c48c18396)))) (q (q (q (w 0x180c06a88889187 0x92c14a4889816e 0xc7c15e8442918b 0x232605686a4918f) (w 0x208a465c2a706e9 0x2336131826502ca 0x1592467c32f06a5 0x28432048d18096)) (q (w 0x2dc42048d38136 0x15e02d80569083 0x1c3a469c0a311a5 0x341b1470f88d6) (w 0x12361f2848c86c7 0x1ff22a0c4690a81 0xd3442a47fd88d6 0x235605087a090ab))) (q (q (w 0x231a44ec0b91139 0x112425248c7866a 0x20d613d883491af 0x1eca012c11b0049) (w 0x11a439547b381a6 0x1e6e1a6879a91b3 0xed246dc46d089d 0x9f40c5436786ce)) (q (w 0x1e0613d8780876b 0x1d223afc34d0ebd 0x9f42f948dd8696 0x1c9e1a6872691bf) (w 0x20a246bc46f11ad 0x11cc41a48298012 0x960028024906b 0x1e6a46cc44511b1))))))))) (q (q (q (q (q (q (q (q (w 0x108c46e48e18832 0x237e23988de91bb 0x236a3d8c0170f61 0xf3c2b248db84e6) (w 0x239619d878291c7 0x239e11b82310f1d 0x23a62d382a70b85 0x1002475c017042d)) (q (w 0x18c256408b8116 0x1194231874891db 0x23be00b80bc8e93 0x23c62e183870bad) (w 0x572479c0a301c9 0xdf41fd447788ee 0x2124098810891eb 0x23e6221858691ef))) (q (q (w 0x23ee21e81f30429 0x23f62df83870ba5 0x217c005800d094d 0x8c442fc1bb036a) (w 0x3427848ff8afe 0x8ec480c0070016 0x240e0a781b50462 0x24162c0870f0b11)) (q (w 0x16ca483c05d1061 0x852484c5af080a 0x20c05d490b8e26 0x243e1058260921b) (w 0x230646082850f1d 0x98a488c08304c5 0x47435184b7896e 0x8c41d6491384ea)))) (q (q (q (w 0x1b8a48ac3c30ce6 0x2ac10a46e38396 0x71c0e588c0922f 0x17d2460c9150786) (w 0x1eb411b88e7050a 0x24541e186730532 0x1ac413048c19182 0x24560ef88768d63)) (q (w 0x2466381812f06b9 0x155248dc1df0926 0x229a48ec519050a 0xa142af48a784d2) (w 0x834130491f8a46 0xcb42a983530c12 0xa5c0b984330652 0x118c22c88e704ee))) (q (q (w 0x1fa42ad49218ce6 0x9d43c781470926 0xa6414a826902f2 0x1fa6490891f0ce6) (w 0x1e3c0a8833d00f9 0xa6414a817904ea 0x1fa426b492181c6 0x104447247e99242)) (q (w 0x47432f81df11cb 0x124c3ad49218476 0x248e08d814702a6 0x248c492c3ad0f1d) (w 0x2392490c23b1242 0xcec32348e584ea 0x1ee433a88e50926 0x1d2233ac23b1242))))) (q (q (q (q (w 0xe141c14749865a 0xf143d3855691cb 0x1fa2490c45f08b2 0x19cc33a855d0eaa) (w 0x15641348920924f 0xbc438749219182 0x248649082949253 0xecc2a883c70aad)) (q (w 0x69422c83db10a6 0x24842ac891d070e 0x15743f4821b124e 0x247c46086730cea) (w 0x1f740a38492923b 0x7240e289249243 0x86c493891d0972 0x19cc33a855d0fd2))) (q (q (w 0x1e3c47383ac8ceb 0x24760e481c50fd3 0xa6414b827711cd 0x1ac248ec91d124b) (w 0xa442ae8173080a 0x156a358c23b11ce 0x248c249855d080a 0x24943588495028e)) (q (w 0x247c2868675123a 0x24520a3c8c10ce6 0x2172286c23b0d7e 0x342788629080a) (w 0x68a339c0070016 0x1eaa33ac031121e 0x8ec1188673036a 0x14360a3850d046e)))) (q (q (q (w 0x190e13b8643028d 0x13c425388730959 0x1ac6003800b001a 0x1c005800d021d) (w 0x21ce0ad82608f57 0x143432183cd0d61 0x86c118823b046e 0xd8a0a3c1471182)) (q (w 0x34084450d83aa 0x1ac60da87da8c87 0x1f6e26582f10b45 0x24762e884050b99) (w 0x1a8c48fc1910525 0xf342b5492584ea 0x24ae0dd8292924f 0xf341ae492d8492))) (q (q (w 0x220e4418566925f 0x145c28c869d0ee9 0xc0c3a9477588c6 0x24ce13987fc9263) (w 0x1dc249ac0dd04cd 0x2304220493785ae 0x143249cc51d0883 0x85249dc1c50392)) (q (w 0x24f60ef8493003a 0x74096850d0429 0x143411a8212927f 0x116442949418bea) (w 0x250e0db84b5034a 0x64e46081930d25 0x6e6349823b0371 0x14524a2c8530969)))))) (q (q (q (q (q (w 0x1dd24a1c3cf1286 0x1dd61c2820d1072 0x5c0418031093d 0x1dd44a3c21904ce) (w 0xf2435f843f0e7a 0x145416389430346 0x6e40af83cf079a 0x148a0dcc51d070a)) (q (w 0xbc428d851d0e1e 0x6941e483cf0a2a 0x12d408e81930a3a 0x1a741d14193836e) (w 0xe8e28d83b308be 0x25023bac1f907f5 0x11643574941847e 0x38c269821b08c6))) (q (q (w 0x145c45583209287 0x83435e83431286 0x17c439182610a3e 0x148410d846308b2) (w 0xa5a455c2770476 0x17d413b88ab02e6 0x21dc1d148ab8462 0x57c0ce850d1282)) (q (w 0x147435f83c902b6 0x1a4c1e685190786 0x9a413043a39156 0x1b042f8487783a2) (w 0x25064a381a28d83 0xecc22f84590d81 0xf0c28e83c90a36 0x229e1d988a68d83)))) (q (q (q (w 0x1a7445386b304c1 0x118c22f86c10a3e 0xf2428d83c30a3a 0x1ace34983cd0a32) (w 0x12d4453c1b31251 0x68c33a849f00aa 0x99440b820b0326 0xf0c28e851104c2)) (q (w 0xf3c28a83c90a36 0xcec21d41938d26 0x127a0dcc20b0372 0x250409880dd01b6) (w 0x64c0bc81b904ce 0x21a42fa86b30806 0x147428c83a30dfe 0x86c1e186bf079a))) (q (q (w 0x64e29188ab0d26 0x146435f821b10d1 0xf0c28e823f079a 0x64e0c982370d26) (w 0xa20dcc3030f61 0x6447541938326 0x23ec0ef84108747 0xcc419f80bd042a)) (q (w 0xa40c98675887a 0x77c0ea84108d67 0x47449f821290d3 0x24f421e841110d2) (w 0xb1c01481930d66 0x1ce436084108d67 0xa40c9843f0806 0x1042360c6b30a46))))) (q (q (q (q (w 0x64c08d814d0926 0x1b0434988a50f06 0x127a208c6b30052 0x21a432f48ab81ba) (w 0x1e0c20886a30bea 0x64c35986c10d26 0x9d41ff44118052 0x20c13346a38326)) (q (w 0x774360c2150d67 0x104601481930822 0xa40ee81930d81 0x23ae0ee82608d83) (w 0x84c10a801d1155 0x99c36081930052 0xe1c4a2851491f7 0x250e0d888529283))) (q (q (w 0x147c20885410a41 0xa447d81df0a46 0x22b428e494584d2 0x22b620282691182) (w 0x104429083871271 0x118c22f83ee9273 0xa44a285f10a3e 0x12d24a3c8fb03a2)) (q (w 0x64c14949498362 0xbc428a494b928a 0x24ec1ef84b5078e 0x14444a3894b034a) (w 0x147447d802908b2 0x1a4a220c9390882 0xa1c1f789398792 0x117c47d81d10882)))) (q (q (q (w 0x25142f8851f08c6 0xe143bb43ef8052 0x29c28b838309a6 0x4d410b80b9003e) (w 0x14840c9846308b2 0xa41f785190822 0xd8436082651156 0xf1401489450be2)) (q (w 0x147c35e83ef0a32 0x251420880290be2 0x74041849e87df 0xdc12e8213042a) (w 0x10461f780290326 0x147c35188ad0a41 0x19d432344418a46 0x5a428d84411236))) (q (q (w 0x53410a801d093e 0x67434982750bea 0xfbc208826302ea 0x5360c980290426) (w 0x145435187490a41 0x145c1d483c70e52 0x2c4043816b09a6 0x14640a680090d4e)) (q (w 0x1a4c13a85f5025e 0x98c0ce809102ea 0xa40c98213042a 0x73a0a6c41107de) (w 0x230414981731276 0x73e12b819d0d26 0xfbc0a682570529 0xa9c3a344418326))))))) (q (q (q (q (q (q (w 0x5434e851702b2 0x143428c85150172 0x6541e683cf119a 0x1104349815f02ce) (w 0x77c12b81cf042e 0x64c2318411029a 0x8520a6c3ef0052 0x4cc10941598162)) (q (w 0x85c097850c8327 0x1e8c28e41cf842a 0x9241c9875a87df 0xa640a886888823) (w 0x110611486a882a3 0x1c3229ec53d0e79 0x1e2a323c0370076 0x38427384db0766))) (q (q (w 0x134c22e84690782 0x137c1e384e5069a 0x1fea33ac4e10696 0x19d427546a384e6) (w 0x13b426883530676 0x235c15684ea8ceb 0x135402884b10362 0xd041d982ed002e)) (q (w 0xc7c27384d7010e 0x13941e083cf0e0e 0xaa42ec83c709d2 0xaa62768675065e) (w 0x119422b80fd0d45 0xaa617982a8855b 0x13ac26d840511b5 0x134c22e86d701c2)))) (q (q (q (w 0xb0c27684d1069e 0xcbc15c85d909d2 0xaa426f834b09c2 0xd2c270832f06a6) (w 0x20ba154c2a909be 0x135233ac311016a 0x1352351c0ad0166 0x1a9e003800b001a)) (q (w 0x3400580070a15 0x1af60af88168d53 0x1b0600680070215 0x8ec11b87ab0e05) (w 0x2c003869a8e7b 0x49c2b24747801a 0xa8c1c547778b3a 0xe2e21285be8547))) (q (q (w 0x1e2e04c809309c1 0x1e2c26c80950acd 0x1fee005800e8f17 0x1a7a40bc00d10b9) (w 0xc0c310482f824e 0xaf416385d890bb 0xae416085d8857b 0x22b61a782e49157)) (q (w 0xa22466c099040d 0x80c13048fb835e 0x12c15388ac8407 0x24ee09384409237) (w 0x88c4a2c0f50515 0xe4e1c985ec928f 0x1a7a2f6c0ad11ed 0x6b434c494b8096))))) (q (q (q (q (w 0x253e13f814c929b 0x16ba4a8c2850299 0x22da4a9c421084e 0x176c2c148b7867e) (w 0x70414b45db8df2 0x9dc0b085f08df3 0x255e0ef83fc92ab 0x256635f83a902d5)) (q (w 0xe024adc1c5052d 0x11428b4381823a 0x1cd639a80e492bb 0x10ae1ed842b0899) (w 0x10944a9835b0b51 0x257e02c80e6889b 0x14da4b0c3c50b55 0xf2c2cd4963848e))) (q (q (w 0x1034122843e92cb 0x25a617d835292cf 0xf824b5c3bf0b59 0xcec1a942cb8596) (w 0x25be025818e92db 0xe0a4b8c78b0a2d 0x1b524b9c3c506c2 0x7cc1ff4975808a)) (q (w 0x10542d741f383b2 0x27604e861c92ef 0x10c421a830f06d1 0x7bc0fa8212861f) (w 0xda60f087d483df 0xed2218c2fb12d9 0x3f427e47d58092 0x106420f85d292f3)))) (q (q (q (w 0x25f60af850c92f7 0x99c4bfc17504f1 0x374084498184c6 0x26160d686109307) (w 0x261e22384450b8d 0x170a4c4c2a70bc9 0xe324c5c5d1077e 0x374314438d884e)) (q (w 0x263e2238574931b 0x264621384230ad5 0x264e25d82230961 0x1362468c8d10a1d) (w 0x136a3fac6cd0fea 0x134a175c6cd05d6 0x1b36188878b012e 0x135a1c7c38f0885))) (q (q (w 0x1b024cac4db04fa 0x8942f946c18016 0x26663f98260932f 0x1f5225bc4b704c1) (w 0x42410947d5835a 0x123c13e862a9337 0x267e1398610933b 0x268628182730ba1)) (q (w 0xdca4d1c21b0885 0x86c10b4373854e 0x58c3e449a58242 0xa2c2f989a0934f) (w 0x37406d869a9353 0xed60ad83b49357 0x1fee003800d0ff5 0x266a0c1c2690305)))))) (q (q (q (q (q (w 0x86c144499b821a 0x26be100894a935b 0x168a4d8c27f051e 0x11c44cb49b3882a) (w 0x21a6434843e932f 0x25de4bd89770b61 0x1712461c4251185 0x26224bdc5d1088e)) (q (w 0x76c1314989884e 0x167c1d985a0936b 0x191632285b2936f 0x26442d484250acd) (w 0x16a420f85be9373 0x9f414646a18d42 0x148420b85189377 0x1c00684ac937b))) (q (q (w 0x103421e49bf8016 0xfce1f9843c881b 0x15aa4e0c1730d81 0x15c24e1c421083a) (w 0xd8a1c5c9c30716 0x11242e549c58396 0x25264a4851c938f 0x148a4e4c1fd07f5)) (q (w 0x119a4e5c51b088e 0x10742dd49cd92ee 0x16840d884c0939f 0x230e461850e93a3) (w 0x138a4adc27712b5 0x24024e9c4d9084a 0xa540e281c90462 0x8dc49149d5852e)))) (q (q (q (w 0x189611b86249247 0x173a4ebc8d9102d 0x275a4ecc5ad0832 0x15243d58901122a) (w 0x169c4db845093b7 0x16c4484844e93bb 0x2544233444f8b66 0x277e1e586a09213)) (q (w 0x1f4a4f0c2a70ebd 0x5c38849e384ee 0x261c4e385d493cb 0xfca4f3c467138f) (w 0xd8c39e43f386ee 0xdfc19349e98462 0x46c48c876493d7 0x1cf6118873c8ecb))) (q (q (w 0x8ec48a837d06b9 0x24660ef82150e22 0x275e2a489d71201 0x27b620a84170b7d) (w 0x13324f7c41d0ba5 0x27ce26589f1882a 0x23662e888d90b99 0x17024fac3bd138d)) (q (w 0x244a4f6c9ed13de 0x23642e7491383aa 0x173420a85ce91b3 0x26ce4d985a493df) (w 0x17344fbc41d0b79 0xace159832493f3 0x190a4fdc41d0b85 0x21b2321c00b000e))))) (q (q (q (q (w 0x1752436c00d0212 0xecc18e49fd8e56 0x171448e884a93ff 0xefc4f64a018b9a) (w 0x281634685d29407 0x124c489837d0e05 0x2422503c3c503be 0xc2c49b4a09938e)) (q (w 0x1522506c9c71417 0x2422507c8170d1a 0x11142a44a1193da 0x11142d94a13902e) (w 0x16f421185ac942b 0x28660c283d0942f 0x212250dc04d1061 0x1e8250ec99b026a))) (q (q (w 0x4544f44a1f8166 0x7144eb49e9846e 0x242e05b890a9443 0x19d22edc1850bb5) (w 0x28c3514675814a 0x1136213844c8d47 0x2142366c1ff0d99 0x21448848518696)) (q (w 0x233621388cc9223 0x1042357c4190d5d 0x91c0a844118236 0x14f60ea853c82a3) (w 0x17ca4a3c27b128d 0x11bc18e4a2388e6 0x178e13e85e2863b 0x51a506c0091419)))) (q (q (q (w 0xd9423b414792a2 0x110620d844088ef 0x261236dc2810db5 0x3dc4a6498581ee) (w 0x265e1408996929b 0x63a512c27d0511 0xd3c2334a278502 0x28ae14082089453)) (q (w 0x1d6a516c4170869 0x105c5004a2f8476 0x233614188cc9403 0xdca3e5c2c10f95) (w 0x8c449243738846 0x28a61428a28924b 0x210a500c97b1401 0x2dc2964a31806a))) (q (q (w 0x2cc056810a9467 0x173c50085bc946b 0x28de18588969403 0x12b431484a50955) (w 0x1e62252c4f10a16 0x1f9400b8a31146a 0x1e6606c80e701ca 0x18da45ac1c91169)) (q (w 0x3a401888c90746 0xd9a51cc0b701ca 0xf6c2048407045a 0x28c2116c42f086a) (w 0x25dc50443678012 0x13b4474875e8813 0x11141e383c50a46 0x10264bb84091212)))))))) (q (q (q (q (q (q (q (w 0x261c1e288fd0459 0x13a42e681b108ce 0x16542ea84cb0a7e 0x8b64bb89510812) (w 0x16cc2d784451399 0x175a116c951045a 0x10264bb8951140a 0x1a34276422d845a)) (q (w 0x2544217c32d09d2 0x16cc34685ae8b2b 0x102411685950d1b 0x23a2116c97712a2) (w 0x148c276875f078e 0x24244e38445077e 0x168a204c22d12ee 0xefc2df82a7078e))) (q (q (w 0x13a43af8467138e 0x25dc4a884090a3e 0x25dc4a8842f045a 0x10264bb89510d1a) (w 0x10be2678447098d 0x196a2cac1b11251 0x124428468d854e 0x1c9e17f8726930f)) (q (w 0x12ca18ec3b30639 0x1cec26940f381e6 0x148c07685088e77 0x8b63cc822c939b) (w 0xa5414b82311441 0x9d45074a05916a 0x22d44bb8a0504ee 0x9dc13a8900940b)))) (q (q (q (w 0x2544502822c9413 0x9d440b422d8f32 0xcf40a84a0584ee 0x24042a08548941f) (w 0x9dc1348a0f0a83 0x288611c829504ea 0x9d45108a0f102d 0x8b411c829504ee)) (q (w 0x288611889d6845b 0x9d448081cd0811 0x1eb451082950532 0x1e644a8822d0c4a) (w 0x1cec07680f28813 0x9d42a0881681e7 0x189414c817904d2 0x8b42048239052a))) (q (q (w 0x1c005886c845b 0x5e413a892306c6 0x102611d85fb0532 0x214c2d1422d845a) (w 0x17c40b9873c8a83 0xbc4428479983be 0x23c442985a690db 0x1e6414a4923899e)) (q (w 0x28ee1168799852e 0x7ba490ca071241 0xa444904a3d91ea 0x28fe51d822d030a) (w 0x77c520c2770e79 0x1bd637a83529487 0x8b451f8a430531 0xcb4272422d9476))))) (q (q (q (q (w 0x7740864a3b8b56 0x135c202876c947f 0x15742af85530aaa 0x119a3b6c55b0ab2) (w 0x1e9c4df4a45828e 0x19ce35486730a92 0x271c134827504ee 0x9d413b878e8f4f)) (q (w 0x1e9e1e487a68f1f 0x183a3b6c22d0ed9 0x1a9c4df8537065a 0x8c448188ff0ca2) (w 0x6ec14382950436 0x1db40dd87a7036a 0x235c2af460f845a 0x155c2ad85590aba))) (q (q (w 0x8b430783c5079a 0x8b4507878e8c1f 0x1aa23b6c239052a 0x69442f83c9063a) (w 0x5e413a81bb137e 0x6ec50483cd10bf 0xa5413a86510eda 0x8e6116860f0472)) (q (w 0x9dc11b87a711cd 0x8b411c82970532 0x183e16280ce8473 0xf0c3f4476d86a6) (w 0x8e43d687a78c4a 0x248414c422d845a 0x124a11cc7991486 0x24543ccc703124a)))) (q (q (q (w 0x8b40ef82390d7e 0xf0c3b2875c845b 0xef41ae81df122a 0x15544ff85568473) (w 0x1fa62ac855d0abe 0x239e4f68a391211 0x291247fc22d138e 0x8b44e389ed1466)) (q (w 0x1fa60d287e911fe 0x19ca47fc71312a1 0xa641348277046e 0x1fa44e38633052e) (w 0x1fa638981468ce7 0x150626588fd0a81 0x15062a084451245 0x173447ec4450ba1))) (q (q (w 0x242622285d69207 0x1502473c8e70459 0x239c4818a13116a 0x69414a861b04ea) (w 0x150614c8673078e 0x2844473c0d90e69 0xeba490c5410522 0x5cc0be87c1068a)) (q (w 0x19cc1af89211426 0x5f62a082370462 0x276a490ca330459 0x24844a8829704ee) (w 0x1504118823702fa 0x22d442984b882fb 0xa6414a81a50f1e 0x51a25cc559070e)))))) (q (q (q (q (q (w 0x15542a884b91242 0xf1c0be83b70aba 0x244c381417d8ce6 0x131225cc1df06ba) (w 0x4222a0c5bd0362 0x24f424981590ca6 0x77c25c89e30e7a 0x22220bec22d02fa)) (q (w 0x85c47b813100ba 0x2dc485871303ba 0x1b8637087708ce7 0x6ec328885f1411) (w 0x61414a829904ea 0x119c490814702fa 0x1e620a3c9ed138e 0xd740a3891503be))) (q (q (w 0x205a0a3c17d0792 0x1fa41db417d8e56 0x1eac4aa89e88e57 0x281c05c80b10e06) (w 0xf3448c87651226 0xe0a39ec3c503be 0x12540978153055e 0x22d40be44958532)) (q (w 0x5e451c8951092a 0x271c14a82750532 0x8b40a383c506c2 0x1e3c0e4849482fb) (w 0xd840be8299052a 0x5f61168147078a 0x125627480ed0a09 0x27cc4d989290b8d)))) (q (q (q (w 0x171e0d289e7082a 0x171c14b827713ad 0x8dc11888d913fa 0x5f439588ff138e) (w 0x8b40a383c50796 0x171c4ad89d68b8f 0x8c4116872b11fe 0x196a0bec17d046e)) (q (w 0x1cf40be45c7854a 0x51c1e68147045a 0x1cae157832482fb 0xf142e485950999) (w 0x16562d2855d0b9e 0x16544ea88b51411 0x5f40a385d70796 0x275a0a3c147079a))) (q (q (w 0x5f651c823111fe 0xa543ae827506c5 0x1e9c0be88c11442 0x51c11686250f5a) (w 0x51c11c8147077e 0x51c1e18147077e 0x5f63c9875c828f 0x147429089410a31)) (q (w 0x3e425a422d9292 0x3ce079873b09de 0x28e211cc1dd02b1 0x64413045958e26) (w 0x28b20c8c50d0426 0x2c43334625870e 0x1c4e11588de8ccf 0x1cee31584ad09aa))))) (q (q (q (q (w 0x1c0c249819d0e71 0x77c35f888d122a 0x77c2f587108e7b 0x774058861e8f1f) (w 0x160c13e85588f27 0x43c48a899a8ab3 0x7742f587cc8f33 0x1e9e0b289348bd7)) (q (w 0x77408547e983be 0x27242fc26504c6 0x354277409d8156 0x230606884ae9113) (w 0x37446cc0db0959 0x23fe05887cc91ef 0x24660b381dd04cd 0x13c2490c71d13d9))) (q (q (w 0x1002491c0d101aa 0x210a298c1e10a62 0x249601d88438012 0x217a4a0c74b10be) (w 0x2450547f18fe2 0x1d9e046876690bf 0xb66337867705b1 0x22a337c87f0af1)) (q (w 0xcc301408b8112 0x217233bc9410e96 0xcec37649558162 0x3644eac6311367) (w 0xcc41a1832093af 0x3924ebc9d70172 0x16aa4ebc9d70166 0x27524edc51b069a)))) (q (q (q (w 0xcc43d249d593ae 0x27564ea89d78172 0x18ba4f1c0b30a59 0xecc0c3431d863a) (w 0x1a1c4ed869d0c5e 0x18c41e58519070e 0x1a761a6851d0d2e 0xf2c1e789d50971)) (q (w 0x61a25cc9e30c62 0x16b41d9838706ae 0x1a7431785a90b5e 0xf3c1e586870972) (w 0xf044ed89d50d2e 0xc720c3c9e30c62 0x147428c831d835e 0x276c4ea8697069a))) (q (q (w 0x61c01186310782 0x16b225cc9e30d0e 0x1a5c25c85a9063a 0x18c41e089db13aa) (w 0x278c34381870046 0xc7648a893c830f 0x18c41e583cf030d 0x278c31883c713c6)) (q (w 0x12e619787a4830f 0x1a1e28c834f0b39 0x1a7628e834f0b41 0x61e0c380b90971) (w 0x61c05e833d0dd9 0x12e61ae83cf0a62 0xaec16a805f05d9 0x7e421c82550226))))))) (q (q (q (q (q (q (w 0x28c05681870dda 0xd741fd82f301c2 0x22e432545318972 0x61c29882131336) (w 0x432298c4b9015a 0x2b40c385310c9a 0x61c3c744b98972 0x1d3a25cc4b9079e)) (q (w 0xd2c34d453181ae 0xf42325c1871082 0xda432580d70cb2 0x1d3e25c863106ba) (w 0xf4245cc16504cd 0x19c438c499b8972 0x12e4318874f1336 0xda60c3835d06d2))) (q (q (w 0x35c3a144b9878e 0x192e31880ad0c96 0x61c0f083c90c3d 0x7843bf871883c3) (w 0xda425c86310c96 0xd3c34d41e1830e 0xc0c3944369893e 0x148c1a785a68973)) (q (w 0x1a3c49b810e8c97 0x12e41ae832f030e 0xd720f0c1e10606 0xfbc28f468f878e) (w 0x1e8c2d743ef8a32 0xfbc1a685a90b5a 0xca419d86970c5e 0x16a41a6851887df)))) (q (q (q (w 0x16b41a6851c8c5f 0x1dfe37686308e9f 0x210a1f7c1e107de 0xc2c1a447a385aa) (w 0x149629283ee9087 0x167a4cdc34f0b45 0x147a4eac51b069e 0x1f2c1a9499b9336)) (q (w 0x1a544f1c32f13b7 0x27540f0899b11ae 0x14941f7869d0c96 0x279e46783ee8a4b) (w 0x8b41a789d107bd 0xe1c4f382ef05f6 0x1a7434384570d2a 0x14941e483c70d16))) (q (q (w 0xfbc0f0832f13b6 0x117422b84a4845b 0x1296459822c87df 0x149606b82d51085) (w 0x8b40c384a507de 0x61c44781e1078e 0x20c411643ef845a 0xfbc0c384a50e32)) (q (w 0x61c25287191462 0x61c44783ef03c2 0x24cc01143ef845a 0xf1c28584a581c2) (w 0x1a2e31484ad095e 0x8b40f081870a4a 0x18da292c22d1166 0x2dc19885310cce))))) (q (q (q (q (w 0xfbc11681870a4a 0x26dc13986b48a4b 0x16ca35ac5a709f6 0x1ad41a584fd055a) (w 0x384421802305ae 0x1c2c17380d70a66 0x61c459871901ae 0xab6292822d03c2)) (q (w 0xb9e198874d0649 0x7841f782ad016e 0x9a44dd41e1845a 0xab61e081e0845b) (w 0xd4019871d1085 0x22cc38c80d701ce 0xfbe1568631030e 0x2132292c0b10d8d))) (q (q (w 0x1e5235ac26703a2 0x1ad401d834905fe 0xe5434a840501ba 0x12e44cd864b065e) (w 0x7841de88b113aa 0xfbc29283690d0e 0x61c4478187055a 0xab61e581e187de)) (q (w 0x1c2451e43698c62 0x1c74131816104f2 0xf141e681df0d76 0xd2c4ee43ef81b2) (w 0x9a422e8457089e 0x38406c83ef1282 0xab40f08187078a 0x7841df896d06d2)))) (q (q (q (w 0x113e17c8369919e 0x1a5446b83c513a9 0x192c45587cb1336 0xda40f086310d3a) (w 0x222a156c2ad089e 0xda615680b7030e 0x1c6406b8a3101cd 0xda415681871166)) (q (w 0xfba0c3c1e10796 0xab40f0818701c2 0x143c1a78564830f 0x1c1434341e1830e) (w 0x143c1a68566855b 0x1894317434d830e 0x25c21a7c4570796 0x235c34e43698d9a))) (q (q (w 0xfbe32589d5077e 0x89415486890045 0xb141a8821b0452 0xf141f7899a889f) (w 0x1a54202844f055a 0x266c23084570f96 0xbe434e864b03c2 0x22ac46782f3119e)) (q (w 0xab63bf81e1919e 0x8a4156833d0551 0x1d3a156c1e1069a 0x18c419483c1069e) (w 0x1dfc0f08697055a 0x78431889b303c2 0xab61d9875683c3 0x1e821a6c0fd0961)))))) (q (q (q (q (q (w 0x3ec355434f816a 0x113e070802287df 0x169a22bc0e103c1 0x3fc25944618696) (w 0x1bdc14a44b981f6 0x115e22b80228a4b 0x1342317c0af0f89 0x236c259434d869a)) (q (w 0x18c622e88a9099e 0x1b42325c84501d5 0x18c426646878142 0x118623085b28c63) (w 0xd2e27e834b09f5 0x7820bdc17b007d 0xfbc230469591ce 0xd4c19782a90696))) (q (q (w 0x38430a80230fea 0xfbe0f0818708ca 0xfba232c7f5051d 0xd1417646978782) (w 0xfbc0f0834581ce 0xd2234ec3530576 0xba434580d30a76 0xf3c34e806500be)) (q (w 0x1a5c1f781e1078e 0xabe15785d885d3 0x236a174c96d05d1 0x35425643ef88ba) (w 0x22ac174445d81a2 0x1a5e17c82e88d17 0x173c48e83ef0a05 0x174234ec68b0d2e)))) (q (q (q (w 0x115e22b869d0d2e 0xaa43fa85e70c61 0x61c17d82b90f6a 0x1a2c22b82e903c2) (w 0x1f2a154c1e1089e 0xaa417482b99156 0xbe425285328553 0xaa41a5814b08c2)) (q (w 0xba417981e105d2 0x113e17982e88297 0x10ec011840307dd 0xba416181e101c2) (w 0x180445740238696 0x5c3458845017e 0x1a5407280e70dee 0xd2e0f080d9030e))) (q (q (w 0x1eec13381690215 0x1aa1f7c14b030e 0x21413382fb02ce 0x39c00b83ef0012) (w 0x364174869501ca 0xd2c22bc14b03c2 0x12961348a248697 0xcec345802308c1)) (q (w 0x8e22784570696 0x2d41a5c06501d5 0x207421d8250889f 0xb0c16280cf07ea) (w 0x5a40fd826701c2 0x2841f78719126e 0x1a5432e80e5067a 0xba40c382a901b2))))) (q (q (q (q (w 0xf1c0f080230296 0x12e41a640238296 0x3860118466819f 0x17420a5c2eb0ac1) (w 0xc920c3c46f08d2 0x173a0f0c01b002e 0x12ca0fdc46908d6 0x1442154c0f701e2)) (q (w 0xba627b84db01da 0x1da175c0f509a1 0x2d4411434d8392 0x115e21280e087df) (w 0x15fa230c1d10db9 0x1b6a233c587082e 0x10942b244b38362 0x10942b645338b3a))) (q (q (w 0x11b42c1459d8b76 0x10942b7446d88d6 0x103c41545e78b7a 0x109425d440f8492) (w 0x61e0c385d68c63 0x16f2175c0f105d5 0x12436d468b882e 0x1a5e21285748d2b)) (q (w 0x173a2fbc2b10bed 0x2e43d2468b8d16 0x1ad60e4882a8d3b 0x1a042eb84710b11) (w 0x1a0649484bc88e3 0x286c25846c78bb6 0x1b3607d80fd09aa 0x12bc444870b0971)))) (q (q (q (w 0x12e606f86cd09a2 0x1b3626980fb09dd 0x2d40748053019d 0x1b3225cc8250972) (w 0x1ffa174c2e905d6 0x7ec0c342eb84fa 0xecc235844a830f 0x131409384ba83f7)) (q (w 0x1b3630086f28897 0x1b4609a80b90e21 0x216c2bf86db0ac1 0x11b442b85888e0b) (w 0x1c660b2810a88db 0x1d362de81270add 0x1d3e25e85db1075 0x1d5e27780fd0969))) (q (q (w 0x1dfe3eb80370be1 0x174a154c2a90ead 0x15ca3abc41b0842 0x1e563ab8571082a) (w 0x86444e80b10215 0xc4e01183128f43 0xc6218bc023062d 0x8c18a43198046)) (q (w 0xb8601182e0862b 0xb7a171c02305c5 0x8c17242df8046 0x1d06011874085cb) (w 0xeda3b7c0230edd 0x8c39843b78046 0x8e01181468e63 0x51e2d783310729)))))))))) (q (q (q (q (q (w 0x143a3dac8510b7d 0xc5a1b4c78b06d2 0x49c51547c5812e 0x93e12783e08fff) (w 0xf82418c2a70631 0x20ee08c814f0772 0xb82426c33b0c4d 0x25742614857859e)) (q (w 0x222e22c818a9113 0x223e4df846b0a91 0x237a454c249048a 0x132a459c1af135e) (w 0x6cc30848d79286 0x247613482ea8367 0x254a4a1c3cd076d 0x51a3abc75713c6))) (q (q (w 0x51e1df85bf0846 0x250a4aec3310dd9 0x25744ef49718362 0x266e078850492bb) (w 0x11542ea899f0a09 0x266c0a385cd035e 0x267e23189430a3e 0x22ee11a88bb087d)) (q (w 0x7bc0d281211295 0x156c11d85fb0532 0x1d5c2b88585079a 0x147c4ae85a3133e) (w 0xa640bc8816935f 0x22d611d88b50bf6 0x25c44298385145d 0x16144d788b50996)))) (q (q (q (w 0x15c42318455133e 0x168c0a385cd0eae 0x1f3c3c1485392ba 0x21840cc88ba92e3) (w 0x8ec3b389710f72 0x1d5c2b886a10662 0x1d5c2fd85708333 0x7f445a88d68bf7)) (q (w 0x22f40cc855b0bf6 0x11544528783070a 0x51c2e687570ae2 0x1a84198895d0b46) (w 0x1e74282414790a6 0x115421f84030baa 0x214c350833108b6 0x14120ccc1470b0a))) (q (q (w 0x86c23185d50d56 0x66412084e901ea 0x161428f87570ae2 0x2dc3044147828e) (w 0x1a840a387570ae2 0x51e350833106a6 0x66622a80ff0bc5 0x156c0cc89690995)) (q (w 0x86c12084e9079a 0x15c445284430b0a 0xcec31a81470eae 0x51c5198976828f) (w 0x1caa0ccc7570ae2 0x25dc4f680ab0666 0x10fe3ab8571028e 0x250a2fdc1471405))))) (q (w 0x3d44f6846311be 0x161411581990a3e 0x1d5c2b884550046 0x10fc27481470ba6) (w 0xa3c5fb0b9a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(17,136352395354240),(18,828755250840281223),(20,1491007),(28,1090000867967975594),(43,932325396946477086),(62,972878686662631560),(63,12080865429),(69,133605830647955),(78,6752197464743073595478),(103,83572547919905),(112,70376932425790),(113,12416393279),(121,86871620321313),(129,1342130966025822218),(131,194621209395299),(132,91819019944070),(133,94018043199622),(134,98416089710726),(135,124804368777350),(136,14794739135668052885538),(137,92918531571846),(138,95117554827398),(139,99515601338502),(143,396364600662482975),(148,10847144907794660253702),(155,6494042137350181625991),(156,1035923583082487942),(157,55012618834602977764950150),(158,563012083009781840),(163,16241320050),(165,9150449851754151936057),(166,10603716638),(168,118760209195161),(172,968375087236792467),(174,1621361843598311464),(181,1053937981860438154),(189,11879424138),(190,8486331036855090684078),(193,8707655931444491026493),(195,16644964481),(200,56826302747962746659504296),(201,1040432681274720431),(203,819754099772031030),(217,38689795484595755224915985),(220,133605092352135),(231,1040432681274671254),(233,1378164161628233746),(236,16712106168),(240,118761685377159),(242,1089971177462849682),(247,103916131229862),(248,1466517),(249,136905439510707),(253,563017031416160363),(257,56825785946331477107466278),(278,6973445756351863447584),(279,2434136757675242939008448914014232),(284,118209849516179),(294,118209245438111),(295,4888645092303967519637040748986520),(296,1116998273120780461),(337,297139463225707137219013656616),(340,86871082803233),(341,968389382498336903),(342,9039481125597648658539),(343,133606166692055),(345,1040450275608486038),(346,972895730904776839),(348,16711868625),(350,16309362903),(357,8892393607401084952716),(360,1486246156249423882),(364,8633990553438365368470),(367,43985767317574),(368,43985767317518),(369,43985767284750),(370,43435675926542),(371,136905439764630),(372,105563720712225),(373,4722875425365692899360),(384,1522279351851835410),(391,7545373322689643506665528953864244),(393,531473140380483654),(394,531473140380483606),(395,531473140380385302),(396,531472590289027094),(398,1117026313418760327),(418,936862535235395726),(421,932332544376094855),(422,7674714822309720457352),(423,118208171483271),(428,864778550032515136),(430,15705358563),(431,16242229475),(432,16242262243),(433,98968060395688),(435,133055269429387),(436,963870386419859479),(441,3837386685927263756335),(442,4353949574183386660902),(448,1116998273120706712),(452,277330306866276245182980882466),(453,133056343490679),(454,391843957598208031),(455,1121528813870317752),(457,1121523315305357481),(458,136905439977688),(459,9187564044322335940742),(465,101167351849095),(470,12953518261),(474,770151273629868046),(475,11677450286),(492,113813011087502),(503,968372336846889098),(505,9187573050425635963059),(511,136905439510708),(516,16711688375),(517,7896026202252887867535),(518,1121529913448792245),(519,136903694753961),(520,1121529363625943209),(533,2596457951153937278612136033460272),(535,128652525133840),(536,2039953),(544,4464503913093844484121),(549,8486322008206566809616),(550,1058470721364090935),(551,968387730009702535),(555,576527829425438775),(558,1080951332146298992),(560,6604465833934066016281),(562,614073271218727776875710906400),(563,1117019164310954048),(566,16107700353),(568,16644571265),(570,282280554021248159845097685010),(571,36271648864090106494255138),(572,14315123789751604543522),(573,14499591230488700059682),(574,14647165183078376472610),(575,3187043),(576,105565331374143),(578,3186987),(579,3219755),(582,1819521877274943506),(583,783706608773414958),(584,1747451636638908482),(585,133603012305062),(586,1089954680358051871),(587,3187019),(588,3187027),(589,3318099),(590,80273610948675),(591,711649014735487006),(593,6715326495144419672203),(594,6973445756352400326703),(595,1035908187906162790),(597,1089951383434608754),(598,1080944184179867760),(599,80273610948636),(601,4169428061659701846030),(603,1053945678844510380),(604,968361341260144673),(618,684627416971264024),(632,1116972981198831736),(645,1053922586415644778),(646,100617327837352),(658,136355885097144),(660,4612235521361185693756),(662,1302678),(664,113810125013131),(665,1035941176207663182),(667,963869287847886934),(668,8633877962898730598543),(669,128657021845651),(670,1094498966547374234),(672,8855473062466562695215),(674,1040450275608092807),(676,98967590600828),(684,1080969475363045439),(714,118209782210623),(718,1053968768856678506),(739,896278453555552273),(748,133605160050886),(749,1080969473349263407),(750,544997684231815238),(751,58337459774754462762958956),(752,2287612463763440263185),(753,4722659247634904252433),(754,4353895526037841174575),(755,1080990366620901488),(756,105565331505215),(757,8486326528305781694598),(758,6789226074074862772362),(759,3800308532600855978026),(760,133603280740522),(761,38689795484596856347287584),(762,810742502202261534),(763,14429659271),(764,136354878636151),(766,136353804632183),(767,136354878374007),(768,133602676392070),(769,968374535870169230),(770,16645005497),(771,4169256928722152669222),(773,544997684231585830),(774,1990871),(775,972892430826414228),(776,4722659249833994616863),(777,4722875449006467973137),(778,1704089),(779,118208171548814),(780,716157013415608374),(781,12953518253),(782,963850593868234838),(783,8486326530506415587462),(784,14430126230),(785,12953493674),(786,4722911480553876947000),(787,1974488),(788,80273610948732),(789,864771402066083904),(790,105558351282222),(791,1094493471136538771),(792,819734305005428752),(793,12953493680),(795,824241204979908742),(796,136353804157047),(797,1117005969500332110),(798,963875885588340800),(799,963870386419589150),(800,819735405792378934),(801,98967590600871),(802,117659959001207),(803,133605092581515),(804,1121496924475826326),(805,64684246680382504472526987),(806,13892837515),(807,869298644347723900),(808,869293696008290350),(809,133606434857099),(810,1117010365936230430),(811,1116992773750186014),(812,96217939001483),(813,508950193300037649),(814,10671562899),(815,106115221569709),(816,103366039658635),(817,11946680459),(818,10671538318),(819,118761685704851),(820,7084265876919165763648),(821,716150965162065966),(822,64684615430580104554086422),(823,8486466157489234174016),(824,96217938968715),(825,968374536943951935),(826,968361341193633816),(827,73146948886702933180244102),(828,1117025761380720704),(829,1116998272918937664),(830,1089988770453708864),(831,10671538323),(832,475412501027287136226008105008),(833,9187528005075795230806),(834,136902151168153),(835,113810125037703),(836,972883634733392008),(837,1117024664419229808),(838,4169428079254035488785),(839,15436898511),(840,128649974521917),(841,105564794503231),(842,3800385093794521276433),(843,100063880601703),(844,4722659247634971361311),(845,927821796849270862),(846,118761685704839),(847,216198623187427342),(848,133056343752823),(849,824246153117777944),(850,101167351906451),(851,810742502202212376),(852,1053941280395296874),(853,4611978786491785805853),(854,1116994424628682904),(855,4722911482202070384665),(856,106115221545133),(857,97867944616083),(858,136902151053457),(859,12416622746),(860,1302670),(861,8966171562752638926986),(862,103365838479507),(863,1859759),(864,98967590625448),(865,9150639008432972570679),(866,4722929499900859998268),(867,4868253717377428188883566316748847),(868,35665710034614558912618518),(869,53802881146522191408857120),(870,8966171557803494293638),(871,38690090871222504912248857),(872,1094501717473943687),(873,94018915745931),(874,4169243409676597600270),(875,136905439903960),(876,14430060691),(877,463901001410535438),(878,4353683833214512390169),(879,36574359754197344811474969),(880,61055882634895298021572658),(881,1085473625686335657),(882,6973445756352802979872),(883,11946770591),(884,9039481123398356762680),(885,35666521691354353029759001),(886,1769679),(887,932332543839166510),(888,129206710821018),(889,1053940181017772170),(890,114361021636748),(891,16645005501),(892,106115489980561),(893,14429986975),(894,11946639403),(895,12416622762),(896,9150454358654328406168),(897,1117026313418735794),(898,569514684835354546158457716783),(899,14430101654),(900,134703060852908),(901,87421510361227),(902,133605092835482),(903,563012083009585200),(904,133602945056918),(905,4464621008332886638617),(906,4722911480553876881456),(907,529881862313000388621442007054),(908,96218744242310),(909,963870387493060671),(910,133602945089690),(911,133605160050838),(912,4538191809097435963421),(913,106114483306650),(914,6715263390866586460175),(915,522449386558486110136600616985),(916,133605831098551),(918,4464404833902378024992),(919,12617924767),(920,549504033309073470),(921,1058470720626376858),(922,12617769114),(923,563012083009732682),(924,16443154602),(925,4868253719796054703968757376999456),(926,136355750797487),(927,11409768509),(928,563014832325402686),(929,1094503914349478027),(930,106115221495953),(931,927840490828922958),(932,36573806464478319221088278),(933,12617859231),(934,8855473083357954695207),(935,594269252609342146939411882022),(936,111611101790347),(937,118761685926023),(938,12953452601),(940,109413756493959),(941,1121529363692978356),(942,8486331036855090659496),(943,4353827965996116467737),(944,1121523863249158325),(945,1094492917286953099),(946,74962366987675259633025193),(947,116010826260627),(948,1121502422369616022),(949,136355751149778),(950,118759605084308),(951,576527828351696951),(952,14094516363),(953,75264635254961033997729862),(954,1094498966681591986),(955,8486430115490425069607),(956,1094473127419191359),(957,98416962257043),(958,1040450275608510671),(959,133603280740491),(960,4722659247085215547417),(962,1022417731398590602),(963,1053937981860438159),(964,65289927304997658451706002),(965,963870386016215063),(966,38690238206454624839532573),(967,8966153548354129412230),(968,1094475876803010707),(969,8486470648443270488198),(970,136355683680375),(971,16309108883),(972,9150679535884501598342),(973,4464643538428000198681),(975,6752292044734167334958),(976,64986515114354248252702858),(977,133055269953675),(978,118761685434503),(979,11946811531),(980,100615985414279),(981,124806650757288),(982,16174817453),(983,6825858292964244324381),(984,118211594018951),(985,128656686178451),(986,73148498102417163108868110),(987,972895730301067417),(988,1121502422705299632),(989,1089975025887764626),(990,8929043885225304866962),(991,1089971176791556242),(992,129205569691802),(993,136902151110809),(994,4353827965996116664345),(995,75264192600716640591208622),(996,1089974476131958954),(997,16712089809),(998,100616455241875),(999,16443654333),(1000,129205234188461),(1001,1094503914685259949),(1002,355820107844632593),(1003,133603280740506),(1004,136905506832565),(1005,8929151952371149840465),(1006,8966153548904489402536),(1007,133604757094517),(1008,133602072543379),(1009,1040450275608486035),(1010,100615985512595),(1011,133605160050895),(1012,133602945130635),(1013,8634004052691838460042),(1014,116009685147786),(1015,1094503916161613983),(1016,846777347004907654),(1017,770149624362426382),(1018,1116992773347090489),(1019,129204563075226),(1020,129204562903179),(1021,810742502202146832),(1022,68727060914236),(1023,4353895502396998934550),(1024,14094516383),(1025,38688024583653881299591197),(1026,12148097178),(1027,129204830912566),(1028,7084337941660231131200),(1029,133603280724138),(1030,106114684625049),(1031,106115490029721),(1032,133603280502931),(1033,136905506963637),(1034,869298644146520118),(1035,1089970077414260850),(1036,103365502820491),(1037,127004197077022),(1038,105565801308332),(1039,105565801308337),(1040,824252201505603735),(1041,98416425255046),(1042,14429708435),(1043,133605831139506),(1044,1089971177127100555),(1045,136902151110825),(1046,8929093426470473384082),(1047,3800277003555106447374),(1048,4353895519991332724758),(1049,11031603344631304355874),(1050,4169256924873861890073),(1051,132504104665261),(1052,15638126742),(1053,8892384613398117556393),(1054,16108069053),(1055,127008023134358),(1056,824246153117778006),(1057,1089988771125084306),(1058,963870386017198219),(1059,824257148771033226),(1060,828762947891486858),(1061,36876591452328371157786674),(1062,2040049),(1063,927828394320977935),(1064,463918595744325646),(1066,396364601467789343),(1067,111605799575566),(1068,134156727894231),(1069,7600923336362504347663),(1070,16309215382),(1071,133056679297163),(1073,7121253958802984001682),(1074,11946770579),(1075,96217938993287),(1076,1121515066820583603),(1077,544999333566079032),(1078,4169428079254035374094),(1079,864790096045736000),(1080,7084360468456138932288),(1081,12617924651),(1082,105564861235264),(1083,11409006643),(1084,105564861186112),(1085,100616455315603),(1086,87421443227783),(1087,8486466149785069477952),(1088,833262149740863630),(1089,9150548930945954291766),(1090,788217356300238983),(1091,118209245339783),(1092,7895918111459421577231),(1093,580990743364321294),(1094,134156727500975),(1095,1080962878159519873),(1096,136903627686038),(1097,133605092409491),(1098,788217355763310608),(1099,1053957775351300234),(1100,968370137823658119),(1101,7932924197847889428614),(1102,968374537145409671),(1103,1121502422503882887),(1104,116009886498963),(1105,7932924197847889485967),(1107,4612194984014454988817),(1108,9187559518733214253185),(1109,16309215441),(1110,355825057190371342),(1111,134156727500947),(1112,1974499),(1113,294663884419202946561789394975),(1115,16711614617),(1116,97868280184971),(1119,1974425),(1120,716157562165182492),(1121,1058445978594369566),(1122,136902151209113),(1123,136903627784376),(1124,101167351980179),(1125,35667554911710304667295782),(1126,391843957598109727),(1127,1761488),(1128,7600878300365559554063),(1129,716156463526002742),(1130,87421443252359),(1132,1080949131982192752),(1133,563017031415767069),(1134,463919145969901590),(1135,508942495779250208),(1136,544983389170819097),(1137,100067302817846),(1138,1040455772025438313),(1139,1540255),(1140,1035941172315086919),(1141,103366375325843),(1142,72542006253456163523870832),(1143,7895918115861830975631),(1144,1117019159747502185),(1145,100615985512601),(1146,1099011915244781735),(1147,131951798304880),(1148,8560262133286209257536),(1149,38689795484596856615796783),(1150,131949650665584),(1151,118209782268051),(1152,1116991675178483832),(1153,133057014095984),(1154,8633940979752301494320),(1155,11745353867),(1156,136347697217651),(1157,968374537145278527),(1158,6715326496793754263686),(1159,846778447053537447),(1160,12617703571),(1161,1053948427959181486),(1162,1117026313418776759),(1163,968375087236792473),(1164,1058446529491320979),(1165,3800421135787424604191),(1166,6973445782741283364896),(1167,7121289990348647784615),(1168,9150620989090956525687),(1169,1116980129165262968),(1170,133055269658763),(1171,100067303014454),(1172,4612194984014454849553),(1173,869298094524981417),(1174,1121502422705234089),(1175,15705333935),(1176,133605160050823),(1177,563012083009462301),(1178,11946770571),(1179,15772303499),(1180,129205502459967),(1181,299617156619161784526542594073),(1182,133603012305031),(1183,828762948294205575),(1184,73147908139925958688981126),(1185,15502655534),(1186,38688024583653881836462105),(1187,4722659249834464370713),(1188,8855148803289835233310),(1189,355810761995763743),(1190,4722659247634904244241),(1191,10603733055),(1192,10603716655),(1193,133055269232695),(1194,133605092679827),(1195,134156727763127),(1196,124806113878154),(1197,12953428113),(1199,96217939001489),(1200,127007955173462),(1201,64684652625860011387723862),(1202,127007955009614),(1203,1121529912375124149),(1204,1769617),(1205,127007955222614),(1206,2040016),(1207,2914864812664348262431),(1209,1089998668676251814),(1210,4169243409676597714961),(1211,136355683942519),(1212,963817603619627025),(1213,131957099815024),(1214,824257149844938920),(1215,105565801316523),(1216,105565197320346),(1217,91819623989382),(1218,4722659249833927499793),(1219,3800421136337515962385),(1220,3800470679781707800623),(1221,8322416742),(1222,85221950144636),(1223,100063813394486),(1224,126456051982423),(1225,6715299469142836846608),(1226,864786796167815192),(1227,4464621008333423632416),(1228,6936777446536545427470),(1229,1089933786348789791),(1230,7084333430913241235519),(1232,131948912058429),(1233,136904768684089),(1234,100615380738087),(1235,8929282580954163347629),(1236,72540271836128684525608992),(1237,113260100632654),(1238,6825871803763126665264),(1240,2596443082875446996613553537155103),(1241,2040015),(1242,133603280724122),(1244,126458199982199),(1245,4722659249833994739744),(1246,1117019162029252638),(1247,1080962878159519856),(1248,98967926169768),(1249,126456051982451),(1250,8892199937224146821292),(1251,16242262139),(1252,1094498966950027442),(1253,128653464657950),(1254,86869740363801),(1255,1053968764628787306),(1257,1035927980054863896),(1259,136903627563143),(1260,1117024663345487984),(1261,16712089816),(1264,35667112104275346087731225),(1266,1094475325906215047),(1269,8523418197380820164758),(1270,136355684073591),(1271,1117025764601946224),(1272,1116971880411979792),(1274,16242319483),(1275,1080990362393010288),(1276,1090003066655006832),(1277,126452159668339),(1280,74962330121231253120090162),(1282,1089977225380692082),(1284,1116998823144915064),(1286,133055269396603),(1287,12953395353),(1290,117655999504470),(1291,1080990368768385136),(1292,1080992568866095151),(1293,10671497355),(1294,8523224525001234464906),(1295,100615985438855),(1297,4169256928722756689952),(1299,247723820847513614),(1300,4722915986900672438303),(1301,4353679326865904680982),(1304,1089988767366897803),(1306,824252750724522122),(1307,73148646126795141430788234),(1309,8634040080387332194393),(1311,100617327558790),(1312,8965986918467190055090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f20acc1d702b1 0x227410b81a3047e 0xad20ccc0b90262 0xf0c2e641d78172) (w 0x37441081a2856b 0x2405e443f82ca 0x51423b45fb8006 0x18264d2818c88ef)) (q (w 0x12aa31ac4110b7d 0x205a395c0a10136 0x3823abc2470486 0x11bc070478388d6) (w 0x3e417d84ca8f3b 0x281240bc4e90a0a 0xb2439a803f069a 0x132c4ad80d91436))) (q (q (w 0x147c274850501f2 0xeb21a6c353092a 0x205c1a643ad848a 0x12560bf86f4869b) (w 0x32240bc8bf0699 0xb14160807f80fe 0x18541a680e5023a 0x28340704853869a)) (q (w 0x11bc42980a50e56 0x51c071824b0ba6 0x186c40b85cd069a 0x1fe606a87f8902f) (w 0xd4c429c2c50d11 0xd3440b8757067a 0x132c0778504902f 0x205c28f81c910c3)))) (q (q (q (w 0x229614a8a050532 0x9dc14b81c510c1 0x147c1a688a50eae 0x3f4282434d902e) (w 0x205e265834d0b0a 0x19fc25548619436 0x205c46a88610e56 0x19fc4cd851e8cff)) (q (w 0x141233fc34d0b0a 0x161433f84e901f6 0xeac133434d869a 0x1cae1e483b68cff) (w 0x22b2398c27d0e61 0x218616788178096 0x8a452c27305d5 0x25444ba48b58d0a))) (q (q (w 0x21b42c148bb81be 0x235e35f8728917b 0xf341e188bd0afd 0x254446e862c92bb) (w 0x38c26d80950afe 0x1a3425e48dd8a22 0x18b40d18583036e 0x8fc43788710786)) (q (w 0x23741968587046a 0x120434989510a22 0x21be2bf80e309b6 0x21fa359c1dd0d65) (w 0xcb418b4871879a 0x25c61e7869291bb 0x25d60ee825d146d 0x84a3f5c0db0fd5))))) (q (q (q (q (w 0x124c0b2897112ea 0x25f624086930256 0x19b4194832d11f1 0x29c0d184db02a6) (w 0x15ec0958463002e 0x12044b8857910e2 0x2572336c0910d26 0x6f4438c4bd008e)) (q (w 0x19b43158a310346 0x4ac24985110d66 0x25f44b885790af6 0x4ac10b86930902) (w 0xb8a336c4810d26 0xf2433642e385e2 0x10401e466d8d26 0xbc417082cf01ba))) (q (q (w 0x66c0de84bd008e 0xf3c2bc81190a22 0x1a4c0b283c30b06 0x118c22f86e0807b) (w 0xd41e6857f06ae 0x16040b2803d0346 0x74411c862b1272 0x2e424985850426)) (q (w 0x19b4349812b042e 0x1ff42c1403d8902 0x1fc42c482690786 0x1a4c001848101ba) (w 0x24d2020c69310f2 0x24641ae404783be 0x4cc3f680830e52 0x66e49e84930c56)))) (q (q (q (w 0xd5e11c80b90c55 0x18aa336c2170901 0x10433681310d4a 0x1faa336c4810d26) (w 0x21c2352c0db1232 0x14344ba81a3036e 0x5c1e4857b0a22 0xb74352862b0262)) (q (w 0x4c410986930902 0x66c1ab86a50c56 0x1a4c16e80410cda 0x2544316803d0902) (w 0x4c40ee8108807b 0x1a4a020c217042a 0x4c40848865033a 0x66e24086930432))) (q (q (w 0x15e425e895d0d25 0x21bc021806700aa 0x43401e820b0d26 0x66c1e6848103ba) (w 0xe1c43a40558d26 0x1a4c2318459086a 0x19e2c3803d0436 0xe1c43584050b11)) (q (w 0xf0c2c1821b0b0e 0x1a4c01e83cd0afe 0x12040cd81df0b0a 0x12f42e3889086af) (w 0x6642c18007036e 0xd5c1e1862d047e 0x77408689510a22 0x120401e819b03aa)))))) (q (q (q (q (q (w 0x66602a857b0d26 0x784194833100cd 0x15fc02a857b0332 0x66c0ee810d079a) (w 0x1fc202ac4810d26 0xc24086b704f2 0xe0402a86930062 0x28c2033c03d01c6)) (q (w 0x1c74033800905ce 0xc4240869302ca 0x207c0d1406780aa 0x37413387f10416) (w 0x59403380030902 0x15601e869300aa 0x38c18888ef10dd 0xf42408055041e))) (q (q (w 0x18aa033c693079a 0x83c47f80b90f4e 0xf42408055041a 0x1a9403341998d26) (w 0xf3c0cc857b0bf6 0x120401e80e300aa 0xf3c3f5403d8d26 0x344004826702ce)) (q (w 0xf405685e9010a 0x18ac1888a3080ab 0x2cc1ac871d00aa 0xd640738029007a) (w 0x1b4c01e80290166 0xa405983590c56 0x43202ac03d00aa 0x5d413381dd1462)))) (q (q (q (w 0x22f2033c0d91282 0x862071c4bd077a 0x154072419984ae 0xa202ac03d01b2) (w 0xf402a857b0b2a 0x2d4057862a807b 0x207c08c813a80ab 0x2134236413b903a)) (q (w 0xf8c36b419b88e2 0xd5e1f1839485cf 0x15821cac92502d5 0x52a236c4db012e) (w 0x23c064414b8fea 0x120622480e088e3 0x3822e3c94f0079 0x3d43c045e98336))) (q (q (w 0x1a4e11288cc8cdb 0x13ea352c46b0b4d 0x1b5e134828b01e2 0x1b860cd85c701c1) (w 0xa4a3c0c2371255 0x64635887810322 0x9d43c0c9790af5 0x15ec40784e0903f)) (q (w 0x1872432c0fd01f2 0x145c32e88d51436 0x21be13a88e690d7 0x21bc28b80ed09f9) (w 0x9d414a824309c2 0xfc17d807690e3 0x145c0aa870b10eb 0x91c27084fd01da))))) (q (q (q (q (w 0x21c429b81c90532 0x14c037487992b6 0x354068803f0c3a 0x1384076851710f2) (w 0xa64123815509fa 0x256c43885370392 0x3c443584e090e3 0x13f4438857b01f6)) (q (w 0x145c050852c90d7 0x21ac26184fd01de 0x138407c84fc90e3 0x21ac261887110f3) (w 0x145c07784fc90e3 0x1a140c388b49123 0x13f407c84e1117e 0x21e2342c86b0986))) (q (q (w 0xa5443584c30496 0x197440c861c90f3 0x1c044e0889110e2 0x53c342886b0986) (w 0x1a1643c8297052a 0x130c342886509f9 0x283c270468590d6 0x9dc27e853701f2)) (q (w 0x21ac2618685103e 0x1a1643584c30f02 0x11c2380c8df0af5 0x7d43b047818582) (w 0x207e1d985b28ec3 0x1a144b284551361 0x192a432c5671372 0x145a325c16b0f0e)))) (q (q (q (w 0x1b92435c8650e6a 0x1b9623184550d0a 0x145c37280d910d5 0x207c1ed46e590ca) (w 0x250a432c3850d06 0x1b964dc84630dca 0x177a206c2450819 0x10f432284030766)) (q (w 0x16b422d84550492 0x1b942bd85fd077e 0x184c26145df9372 0x177c29b881f12b6) (w 0xefc2d683cb0b36 0x17f44dc8455081a 0x1b942bd856712a6 0x9d413b8536881b))) (q (q (w 0x1154432840c8bbf 0x25842b384250bfa 0x20ac2bd440d9372 0xedc1df85ad035e) (w 0x17f420681a508c6 0x184e4dc83cd1372 0x130a372c3cd1371 0x6bc0d8857b12b6)) (q (w 0x118c37283b7081a 0x184c4dc853712d6 0x1a0c3b084b68a6f 0xa4a341c1db023a) (w 0x6bc2bd85df048a 0x14dc409844d0d06 0x69430986e5076e 0x17f44a98425081a))))))) (q (q (q (q (q (q (w 0x382206c56708c6 0x111c3c1444d888e 0x16cc38d840d0a6f 0x184e1e683c50b56) (w 0x3841ee839f1175 0x6bc33646838362 0x7242ef82948cdb 0x1ae444445df8532)) (q (w 0x1b9602185530bbe 0x66c342878d0b65 0x1b9427e857b035e 0x1b6a27ec5530e36) (w 0x154c2b3857b035e 0x13f438b84fd0bbe 0x154c38d8567024e 0x177e22280e089fb))) (q (q (w 0x13f42d4c6130b51 0x184e04681e489fb 0xa5a372c33d12d1 0x90c4b14717834a) (w 0x16a609385a88f1b 0x62240fc5530ace 0x62640f85530e36 0x1c6c20682030acd)) (q (w 0x56c40f84fd0436 0xda20c4c7170312 0x159c10380910a5a 0x1e3410d871b081a) (w 0x16a427e818904ee 0x86c38085530ace 0x626342855309fa 0x16ac20685370b65)))) (q (q (q (w 0x6260c483c90052 0x16c20a1c1430711 0x1002101c469109a 0x11321c4c2630686) (w 0xef41e185ab0e36 0x16b42d98203081a 0x272425b41898312 0x76c08e83bd1162)) (q (w 0x10362ee857e8407 0xa5c14a814f1381 0xd4c15d8344829f 0x41e083836e8577) (w 0x12b21a2c61b0335 0x7d410a44fd81ba 0x14b6095850d137e 0x171c07887af0429))) (q (q (w 0x4c412c845d0a3a 0x140c13b85830ba2 0x27e407045378a5a 0x3aa2d4c9030acf) (w 0x16a42e3867300ce 0x5d40cd85370e3a 0x4cc098852d04ee 0x19c09887f080cf)) (q (w 0x3840f981868a5b 0x240c09989f90416 0x61a29bc0670be2 0x14da2d4c19b0476) (w 0x19c0af826102be 0x143433088d88a6f 0x14b4033812b0a6e 0x247c47545378262))))) (q (q (q (q (w 0x8c435e89be8b63 0x6422eec12b0b62 0x17742568037121e 0x14b422e85370b8e) (w 0x85c01bc13100ce 0x68c02784c880cf 0xa2414581a501ee 0x8a027c5830336)) (q (w 0x86c02781918476 0x12042e2404f84d2 0x17341e683c913f2 0x19c2d480370e22) (w 0x19c40c885c68513 0x19e033828908b2 0x7d411b8277137d 0x14b63e688ec8513))) (q (q (w 0x26fc0bc81750346 0x14de0fa8067006e 0x19c01b852d1101 0xa242e385370332) (w 0x6660338041006e 0x221425642898e96 0x86403381dd04ba 0x19e01b85c70512)) (q (w 0x75443187b90045 0x664033821903ba 0x8a033c03708b2 0xdc3b48199830e) (w 0x14b61e685668513 0x1c442e685c50892 0xdc144819b00ce 0x8f44df40378792)))) (q (q (q (w 0x117445c40678466 0xdc05680b3095a 0x14de11b86e08513 0x16b2018c03104cd) (w 0x100441382ff0f36 0x1a2c29b84490b9a 0x17142e783cd0d7e 0x834144851d0792)) (q (w 0x19c4df84e7006e 0x159e0b286fe8a6f 0x17342eec72711ad 0x171c19686e10892) (w 0x28d42d689d90a3a 0x17142b386ff0f42 0x14dc118819b0792 0xdc106820f0b9e))) (q (q (w 0x26fa033c06709ce 0x19e0338235047e 0x14742e382691289 0x83410d828904c2) (w 0x66c033815f006e 0x904273823b0b06 0x29c02784ac8477 0x16a413b83810b8e)) (q (w 0x984359823b0a3a 0x834033815f0512 0x84c027c037041e 0x19c09884fc80cf) (w 0x19e01b86b304ce 0x171422489ef0dc1 0x83e0cc85cd0792 0x13c10786591091)))))) (q (q (q (q (q (w 0x77c12c80370422 0xf24500406780ce 0x9842f881d1079a 0xd74394406780ce) (w 0x59c24981330fda 0x2e451b420f82ca 0x84c0ee882304ba 0x59410783cf033a)) (q (w 0x13c01b806702ce 0x83c35984ac80cf 0x6760278037127a 0x17140ce84810b99) (w 0x2c405c84ac8477 0x66c2e3823a8513 0xa242d6841f0792 0x6760ce85cd006e))) (q (q (w 0x7642d881fd137d 0x208c25682130256 0x13c03386b1006e 0x24b412b81a28477) (w 0x84c0ea850d10c6 0x8ec002801d002e 0x19c02780370d62 0x742f6819c803b)) (q (w 0x76200ec04f006e 0x97c1ff819d83fa 0x19c02780370422 0x594001845d0e3a) (w 0x1f3c21e423b803a 0x9940bc89bf02a6 0x8ec10981a303aa 0x13c22e805d0e3a)))) (q (q (q (w 0x740b2800300ce 0x1714224884a8477 0x17342de89f90792 0x124c201821303a2) (w 0x20ac370425f809e 0x10f42e281530892 0xf344fc825f0792 0x19c24985cd0476)) (q (w 0x171c2964153809e 0x143448186b10336 0x84c249823b02a6 0x5940184153809e) (w 0x54c01b8211003a 0xdc21f801c8063 0x200c28140318062 0x14741348031034a))) (q (q (w 0x8ec2e385830336 0x84400e816504c2 0x26fa018c153006e 0xc435881d90e72) (w 0x740b281530256 0xe2a00ec04f00ce 0x5a43de40318606 0x6041dc40378ff2)) (q (w 0x19e02186da809f 0x1f120a9c1ad0d29 0xe842c841d9865a 0x12ca11dc29d0542) (w 0xc34180425f808a 0xc621c5c3170632 0x21342e943a18132 0xee623584690b9a))))) (q (q (q (q (w 0xfa1ffc2830299 0xb603a8077005a 0x16ba01fc0930d91 0x14ec44b40758f6a) (w 0x27203bc00901b6 0x3644af409d814e 0x10fe11186dc887b 0x114c48e845f1331)) (q (w 0x5a440c4449835e 0x116c22f803e8903 0x11cc07b81b2807f 0x1d6c163886881ef) (w 0x6ce10681d503be 0x1c3a163c3ab0691 0x111427444b3835e 0x107c0a344fd89da))) (q (q (w 0x9cc4c2452d81c2 0x15fc2e184ff098a 0x9f401e45378336 0x159e0cd80e10a77) (w 0x17342c287310ab5 0x160c4d0828c8b53 0x6bc2c445b187b6 0x3d42f945ed8ba2)) (q (w 0xd8c11f81f28be7 0x1b020eac1d503be 0x110a30dc1490d6e 0x15ba330c241067e) (w 0x7fc014468b877e 0x1ac63c380e68d2b 0x1e8a35ec0d90299 0x1bbc07346c987c6)))) (q (q (q (w 0x1af4072854b015a 0x154634a814d0aa2 0x14ec22c84090045 0x238a35ec5510052) (w 0x1af234ac6bd0d2a 0x1f3434d46e1879e 0x53433280630342 0x68637086950d7a)) (q (w 0x5340d0866b0cc9 0x1a6a0d0c6bd030a 0x68405980ad120e 0x1b840a686bd0d2a) (w 0xa422c8022829b 0x10240a680df0b8e 0x53406f85c70052 0x68635285a0829b))) (q (q (w 0x19ae48084690a91 0x16921dcc3b90ba9 0x1a96011869588d2 0x66235ec1b3042d) (w 0x1a942d341998812 0x66620481990782 0x1c0a352c709096d 0x1a9408c875d0872)) (q (w 0x80c1fd82f906a6 0xef41e183bf1162 0x1c42352c1df0332 0x2792010c021003e) (w 0x5d448846e18032 0x5d430d46ef8d66 0x42a37fc71d0c37 0x1ca2380c5f11222)))))))) (q (q (q (q (q (q (q (w 0x1acc04386ef12b2 0x1bfc3eb47178012 0x1bfe0ef82150432 0x22c35f837d0f1d) (w 0x1438b82190dfe 0x6bc252471783be 0xea42d085790be2 0xdf41db835d078e)) (q (w 0x6640cd814d0d7e 0x86410a821b0d4a 0x24142c143a983be 0xbbc17a85db1376) (w 0xebc17483d105da 0xc74120834701b2 0x66c134825b0302 0x841db87290dfe))) (q (q (w 0x7e400381350dc2 0x86410a814907f6 0xd1c1ec44a583be 0x1b8401083d98e52) (w 0x12943e983d10e37 0x52437f8135000e 0x8541fd81f90432 0x6640a6898303be)) (q (w 0x86437f87170d4a 0x26aa0fcc1df0752 0x1bfc0fc8131079e 0x24f20fcc1df0432) (w 0x145436b89ab0436 0x26040cd814d0af2 0xea60cc811d03be 0x4521e8c35d0e35)))) (q (q (q (w 0xf1c1e583d101ba 0x77c4c087170752 0x260406c8199023a 0xea60ef8199023a) (w 0x7bc44688f50271 0x1c72252c11b03fa 0x36438e810b0da6 0x1b5e0fc87170166)) (q (w 0x12bc0d780f10c21 0x127c34d83cf076e 0x66c0a6862b095a 0x9a406e87170332) (w 0xfea308c6d70d4a 0x42c3a1835d0e12 0x1c5c0cc86110e3a 0x124a308c1df0752))) (q (q (w 0x1d1c0d7812f135a 0xf2c1db85a10af2 0x5342528611079a 0x9a40ef81990336) (w 0x15e2308c6a50752 0x66c0a685a111f6 0x1aea384c21b0332 0xf1c1e5835d07b2)) (q (w 0xc0a683b70e12 0x8649e86e10042 0x8fc07a872d0b49 0x18b43a3851509be) (w 0x7d40108185079e 0x184449e80a70436 0x53413483a90dae 0x860fc86a50332))))) (q (q (q (q (w 0x840ef86bf0711 0x8fc4ac87028713 0x1dfc0ef811b0232 0x25643ba43a98be2) (w 0x1d1a1ecc38104aa 0xf42308c4b7078e 0x17cc26f43d18796 0xf442d085790a2a)) (q (w 0xf6411a86110fa6 0x86c1c483b70752 0x1c0449e80a70166 0x843eb877f0be2) (w 0x5340ef86a503f2 0x2782010c1990336 0xf3c1db41f988b6 0xea602584488713))) (q (q (w 0x3aa1e8c6bd0425 0x3642f9c0630166 0x4b411f83d08c23 0x8d411983d8825b) (w 0x17c43bf811b0462 0x83c10a462d938e 0x17c425b862d0d77 0x1292316c11d138e)) (q (w 0x271c31681f5127a 0x16ac51d8314894b 0x1af6252897e8c5b 0x1aa435e84090ec9) (w 0x1af625289c702ea 0x86c3908a410b01 0x1404285851b127a 0x9a406e80db01b2)))) (q (q (q (w 0x1af64e386bd0e3a 0x16ac51d85dd0a35 0x1e842e484e5146a 0x4ac11f823d0e22) (w 0x114c0af86bb0d52 0x1dfc252845b08be 0x12964e386bd0be2 0x3d42e586ab0a01)) (q (w 0x139410d845f0b02 0x1c0428d80a70322 0x17c43bf8453146a 0x25bc0cc40f5938e) (w 0x167a0ccc15b08be 0x63c2e2804b0782 0x6642c0845f0c0e 0x3d4388812102b6))) (q (q (w 0x117c25283b70be2 0x146a07ac9c70d7a 0x1af43eb80f501b2 0x1c0410a40f5938e) (w 0x1af43bf80f5127a 0x1dfc38040f5938e 0x1acc377816a8333 0x1ca41ae810f0266)) (q (w 0x1b02099c9c70fda 0x124c097837d0a7a 0x8540cc817504b6 0x25fa252c9c7127a) (w 0x5f41ae82990a7a 0x124c0998165094a 0x85449e819904b6 0x8540998047138e)))))) (q (q (q (q (q (w 0x11e4e3893d0926 0x3b41458a410b11 0x114c4e5850909da 0x3d422389c708be) (w 0x2cc13480470436 0x1c74359898d014e 0x3d422389c70be2 0x152411f873c8267)) (q (w 0x1ca0bec00302d6 0x25344d484cf05fa 0x5f40bb815f076e 0x114c2c4828f034a) (w 0x271c370821b08be 0x5f627689cd1396 0x5f408d823507b1 0x3d422384530322))) (q (q (w 0x271c0018133008e 0x3d60598015014e 0x8dc4e3897f0331 0x6640fa81750d82) (w 0x11c4e3813301ea 0xd741a18728808f 0x37406d8109026a 0x271c02386ff0e22)) (q (w 0xc0c4f5835c808f 0xca437440f5904e 0x3bc25e413387fa 0x5f615484f70a22) (w 0x90c25b86f901e5 0x9840a7817301b2 0x5ce14a829704c6 0x19440dd84470d51)))) (q (q (q (w 0x10f42634191830a 0x139407680f91396 0x9d428086a9048e 0x10f4267423784ee) (w 0x193c27680f9139a 0xa6411b84470a12 0x8de13b82750322 0x36412dca1b0de5)) (q (w 0x3e44e684cf0553 0xf66284864f09da 0x3e44e582a9098d 0x1aa412384e501da) (w 0x9d41ec84470a02 0x14e407342a984ee 0x272c1ecc0d904ce 0x1aa40e484c701de))) (q (q (w 0xf6429144a58a02 0x15240e484cf01de 0xa6425284470a12 0x9d413b82370552) (w 0x10f412d417382e6 0x3f429184cf01b2 0x5cc2c4850901e2 0x235450d850a846f)) (q (w 0x272c27284c70cba 0x140407880fb01fa 0x5cc11b84470b02 0x142c223862882e7) (w 0x96e2a883b6846f 0x80a154c0d51181 0x143c942038786 0xbae23982ea87b3))))) (q (q (q (q (w 0x17ba21ec8a90335 0x142f544a58502 0x14e623988a4896f 0xe822a8c0090fd5) (w 0x3642e343a1884e 0x17ae3a4814c8bbb 0x63a2f7c2850315 0xa0c1034607850a)) (q (w 0x55e0ab883a8ca3 0x50a142c2850bc1 0x11cc336414386ca 0x1786162878088e7) (w 0x19da336c46f0e29 0x2401b467781aa 0x9f613e89a8806f 0xa3235dc03d0e9d))) (q (q (w 0x9fc35ec2870336 0x10f621e818684ff 0x24c2312c46f0c49 0xce449846d78666) (w 0x25ec0d789428dd3 0xe22377c45f071e 0x167c1e0897b035e 0x100417f8319054e)) (q (w 0xcfc377835d0b76 0x172437481890132 0xa34145821b044a 0x15b4139894709ca) (w 0x114c2c085cb0a02 0x11c4e3845b08be 0x37406d823702e6 0x17b41e7855e8713)))) (q (q (q (w 0xbfc18c88e90782 0x271c22d835d0802 0xe2422385750132 0xefc2f645cb808e) (w 0x117c2e583cd076e 0x169a2e5c389088e 0x17bc377c04b0796 0x114c2d8839f0bdf)) (q (w 0x157a2d8c44708be 0xe3c0ae85b1079a 0x128410d842906d6 0xa34137826b08f6) (w 0x8842a385b90a12 0x1624229845f051e 0x21cc2524221888e 0xc6447483cf076e))) (q (q (w 0xd742e1840105fe 0x2644e3845b08be 0x882137c0470aea 0xa34134826f067e) (w 0x114c37481890b96 0x15d42c4817308be 0x8dc0238389088e 0x8864e380dd01b6)) (q (w 0x74c19480790189 0x4440c4848b1262 0x5c4135813f0b96 0xfc0498205051e) (w 0x8842768223128e 0xf8c22d845f08a6 0x14242c48173138e 0x111c2ba85b90a8e))))))) (q (q (q (q (q (q (w 0x36c11b80470712 0x4cc498403f81ba 0x6bc09440798606 0x1ec18c836d0286) (w 0x12a424181d3061e 0x4fc088847b0916 0x62404c88cd071a 0xa2c0b8826b00f2)) (q (w 0xfc2eb8225051e 0x14242ba85470b72 0x114c1c484470b12 0xf8c023845b08be) (w 0x8dc0088173138e 0x1a22008c0dd01b6 0xd0c16283fd0c0a 0xca419684ed06a6))) (q (q (w 0x149201fc5d7138e 0xff420184330436 0x175c01f831505fe 0x26400889c708a6) (w 0xcec221403f88b6 0x271c200835d06ee 0x98203cc03f0686 0x227c062c277029e)) (q (w 0x8dc03c8111848a 0x4401f80dd01b6 0x110c1cd86a8807f 0x271c42a832912ce) (w 0x4a619d839280f3 0x10043ec835d0f56 0x111c32f807905fe 0x44400889c7007e)))) (q (q (q (w 0x37406d82370022 0x31608e80c480f3 0x4461238243000d 0x139417f87df0d5d) (w 0x86c06281110c5a 0xc444e3845b08a6 0xff2062c5c90132 0x1e406283430a4a)) (q (w 0x8dc4e3803f088e 0x4600880dd01b6 0x98a01fc98f0ad9 0x1e64e383fd0dee) (w 0x114c2c482250d95 0x193c42940c588be 0x316062826306a6 0xca406288e109d9))) (q (q (w 0x175c03c82ff10aa 0x11c01f801102e6 0x3161e686f280f3 0x5d42a4882b1301) (w 0x1122099c26704c6 0x4cc13a85890dde 0x5941db83bf12f6 0x1e40b9845f018a)) (q (w 0xfc008826704c6 0x3dc4bd4133808e 0x9d4146858881ef 0x694134845f08a6) (w 0x162407b84ce827f 0x3de0dd81bd037e 0x56c22f85ef076d 0x11c01f801104ce))))) (q (q (q (q (w 0x15220a7c133034a 0x5d4134813f01ee 0x98c0b98133029e 0x11c01f801104ce) (w 0x440ca826681ef 0x1622099c047007e 0xa144dd84cf0392 0x114c0d28133076e)) (q (w 0x56c134817308be 0x3dc1ae88130a92 0x98c0ba89c700f2 0x11c01f801104ce) (w 0xbb415f807280f3 0x1142d384cf05ea 0xbc01d86070096 0xedc3798787024e))) (q (q (w 0x56c131817508be 0x4407b85c304ce 0x1e603c8047007e 0x1e418c83cf11d1) (w 0x3dc1ae840105fe 0xfc4e3809908b6 0x8b41314079808e 0xfc008817308a6)) (q (w 0xefc2dd40f7808e 0x12c30381270267 0x99c0ad83c10b3e 0x111c023803f0022) (w 0x3dc0d7897b00f2 0x3de03c84470b02 0x4fe18a82ff0691 0xe4c2e4880d1475)))) (q (q (q (w 0x49c2dd813f0652 0x4fe04c83110c0e 0x167c17a802700e5 0x2c0e4813f0096) (w 0x56c019802f0076 0x99c379827704ea 0x4422d80f704c6 0x1e42238047007e)) (q (w 0x4cc4bd402f830a 0x11430388bb024e 0x1e4223802f098e 0x4437e8047007e) (w 0x250c008c047007e 0x20c42cf402f88be 0x100417f845b079e 0xbc1ae85bb138e))) (q (q (w 0xfc03c84470132 0x117c00883b7008e 0xd7419782ae8023 0x11c0088189104e) (w 0x114c3674011938e 0x191c379402f88b6 0x36413389c7049a 0x221201dc0111396)) (q (w 0x3640b282370142 0x99c39781750d62 0x1ce00889cb01b2 0x26c3cb82d90de5) (w 0x3644e380730012 0x1002039c0111396 0x1cc32589c7125e 0xec3978175008e)))))) (q (q (q (q (q (w 0x444e580d904ce 0x3de03180e680f3 0x59403c8309046e 0x5d44e380730c96) (w 0x272c06c82670e5e 0x46023803b0022 0xee2e484470bad 0x197a023c1a70285)) (q (w 0x1240c740738d5a 0x8c40e3866a80f3 0x1b8c0c38295052e 0x4fe01181870267) (w 0x50e0e5839907c1 0x4fc02782770a92 0x61c23482f91226 0x13c0a1413f8046))) (q (q (w 0x4fc17c81331412 0x61c1e18023030e 0x8c0c383bd0046 0x4ce0ad86068047) (w 0x4fe26784690999 0x50e0bf81810595 0x8a0a7c5f901c1 0x12443640238812)) (q (w 0x5ce1bc844282e3 0x65628c84230a2d 0x69e05c80b10229 0x171c0dec0230051) (w 0x71e31884c4837f 0x74e18381e30801 0x88609380930ca1 0x22ba116c6970b85)))) (q (q (q (w 0xf42f4423183c6 0x9161e289c6846f 0x17c2131c3c9138d 0x382135c77f02d6) (w 0x1054070426f938e 0x236c288428d938e 0x10ec28784030046 0x13bc28c89bd084a)) (q (w 0x148c19782bd055e 0xab429142bf88b6 0x116c22a83910876 0x65432a833b1036) (w 0x1302156c51d057e 0x32215fc4c510a2 0xb2064c0cd03ee 0x42013c1c9004e))) (q (q (w 0x3361c6802d83a2 0x17c20fbc6c70b05 0x17e20bbc17f02ee 0x392165c9ed1126) (w 0x111c2c442d9816e 0x1bc2183c58105eb 0x15e4334830901a6 0xdb630087ee861f)) (q (w 0xb921bcc05510b9 0xc3c02183c510fe 0x38c2bf4389859e 0x18ac071c053078a) (w 0x10c1c483490612 0xe26001830f0af6 0x1ec41ac876306f1 0x6041d743798606))))) (q (q (q (q (w 0x1fe424083f7103a 0xe3e01980350692 0xe3c315830906d9 0xd621b6c3790712) (w 0xde42bd836d01c6 0x40a071c043061e 0x11d4242830f8002 0x1c442b0436d88f2)) (q (w 0x6400b811f0713 0x47e0dc857b0a22 0x12441c2847f020d 0x214417782db059a) (w 0xf8c021830d115a 0x4c2bb857d073a 0x15fc2bd84230a22 0x6e4337811f0652))) (q (q (w 0xf1407183c70af2 0xe841c441078036 0x5c1e3866f020e 0x6e42bd80e30a22) (w 0x1fda071c019078a 0x9d44da41078c02 0x6e613a880a823f 0x3f427186e50989)) (q (w 0x13fc2e1853901f6 0xb3431385bc859b 0xf1c13742cd8676 0x8c0cd826e8713) (w 0xf1c16e814d0042 0x170c13984fe871f 0xf2c350838e8727 0x159a1ccc2dd0042)))) (q (q (q (w 0x8c2b343e18bf2 0xe6419881d687fb 0xa2c0d2818283af 0x77c0084183851e) (w 0x10261e38399938e 0x10ce04380830de1 0xba4199896902f9 0xa9c30544498046)) (q (w 0x2d405784f088a7 0x216437b826488f3 0xdec19785d888f7 0x11e406b864708f6) (w 0x51c2ff841b10ba 0x7fc21381890842 0xd4a23cc41b0a42 0x126c180447b8662))) (q (q (w 0x269a03dc07b091a 0x8c3ab824304ee 0x118611484608603 0x17a223fc0450c0d) (w 0x1d2240c9c7028e 0x9ec2b883cd0ce6 0x1642d187db0902 0x3ac2c2804300d2)) (q (w 0x1fdc3d38571146a 0x51c2c285a904f6 0x6fc13383d308be 0x1742554059837a) (w 0x17ac274406980c6 0x28c0d985bf0ba6 0x1a433283cd0122 0x15c433981dd0b5e))))))))) (q (q (q (q (q (q (q (q (w 0x161429d827b0ab6 0x28da034c1bf00b2 0x225c04687bf049a 0xa042ad83c91052) (w 0x6fc03480230ae2 0x1660a682dd00b2 0x8c2b880d907fd 0xad402c85dd00b2)) (q (w 0x14ec011857080b3 0x16602c855b0502 0x1eec0f281ed0529 0x1dea03ac02300d3) (w 0x38203ac07501a2 0x49c31a41bf93ea 0x174c14a8209140a 0x24c36e82290436))) (q (q (w 0x8c2b88059028e 0x31c16480ca8503 0x17344e3879c818f 0x92c3d687c10ba6) (w 0xa0427480c70eae 0x7442ad8059028e 0x21404480750a3e 0x1a601180690102)) (q (w 0xc0414a8a0f1409 0x51c23780e1138e 0x6fa03ac5d300b2 0x11a4040c059028e) (w 0x174c03a85cd0baa 0xa543a28a0480eb 0x92044c95b0eae 0x9613b8a050eae)))) (q (q (q (w 0x16fc06a806701cd 0x281401284110956 0x1f0c14a865d034a 0x92c01185710ab6) (w 0x20bc2df402580ea 0xa540d28a050822 0x92c01185710f86 0x132c012851f008a)) (q (w 0x962ad80750112 0x6a40d581e706d9 0x1a7c3038209040e 0x1640a385b70a7e) (w 0x49c12285be80cf 0x3844e3839d00ce 0x15c402c81470126 0x9a033c4e90046))) (q (q (w 0x10cc035802785f6 0x39c50280170956 0x1fe406c872f01ca 0x1a401189c700e6) (w 0x1640a380e1004a 0x942ad80670a3e 0x9419d89da804b 0x11ac2ea40258b9a)) (q (w 0x962e6802500cf 0x94034c0430d71 0x1640a3838880e7 0x12c2d185cd00ce) (w 0x156c01280730a3e 0x101c03d40258102 0x1640a3826e80cf 0x961dc802480b3))))) (q (q (q (q (w 0x162039c1270ca1 0x1d61de80250336 0x17341a685390a09 0x156c012858500ea) (w 0x10b415140258baa 0x66c4a34075828a 0xee402c407b850e 0xb62012c0250792)) (q (w 0x15ea02cc02306b2 0x2c431540818a5a 0x202044c0230172 0x271c011803d0336) (w 0x31e14680248103 0x32e13d81bd09b5 0x26520a2c32f0c4d 0x136401185c70ce6))) (q (q (w 0x184426a40cb8196 0x209426c80b70ce2 0x943a084ec828f 0xcbc44c84d50c5e) (w 0x7fc1e689d3120e 0x36406584db028e 0x1ac3f183d8828f 0x138a0d4c1e10c6e)) (q (w 0x1403587e30db6 0x139c26d84d7035e 0x6a426c8043028a 0x19d403680d901d6) (w 0x1352036c32f028e 0x364075806d03c2 0x1352036c675065e 0x1b4258834f104a)))) (q (q (q (w 0x51e386802480db 0x2dc0d5c70d0f7d 0x39c07280350066 0x1b603680d50012) (w 0x1ff4175872b09c9 0x32c0a284e705d2 0x1b6276806d09b6 0x13b4036827309a1)) (q (w 0xcbc4b4406d89b6 0x135c0d8866c8197 0x13941e284e30792 0x9427e840503f6) (w 0x51445584ed09ce 0x32c258835305de 0xd4a0a2c32f09d6 0x79e19781bf8572))) (q (q (w 0xa1c2b34145828a 0x916413802483ff 0x15ba140c21b0719 0x632143c4e7012e) (w 0x48e09188cd0282 0x39c422801700d5 0x66a0a0c02301ca 0x55c14c428d8c46)) (q (w 0xa3433581cb02af 0xd440cd81870f5a 0x169a0e5c15b0676 0x72c31342a38d2a) (w 0x8c0df8188856b 0x223a0dfc1870336 0xa343e4840f04ee 0xa360c3819b0046)))))) (q (q (q (q (q (w 0xae6267846b0991 0x8c2ba846b0add 0x56c14642eb8336 0x115437584ec851b) (w 0x231417581bf08b2 0x223c1a2821b04ee 0x66c0c38967081e 0x11ac14382048603)) (q (w 0x98410d81d10602 0x223c13b8345118a 0xbac1468967081e 0x72c15a8187037e) (w 0x66c011845908aa 0x11ac28e41bf82b6 0x24c0a241cb8a46 0x6c4417428786d2))) (q (q (w 0xa3602285d10b86 0x15ca15ac1a51115 0x66a180c57508d2 0xbec37a4345852e) (w 0x170c23585bc869b 0x66c0118300869f 0xd4623f85f48603 0x49c1a88069031d)) (q (w 0x116412488150ff6 0xa6413a82770046 0xa8a124c19b037e 0x4fc09383c100f2) (w 0x6fc22c82490602 0x170c23485c080f3 0x1e442683bf027f 0x926426866a80f3)))) (q (q (q (w 0x922151c6330335 0x1e415182fd0286 0xbf40ab819a8287 0x1e61a2814300f2) (w 0x9209fc4a5027d 0x69409f41438802 0x213403c8301037e 0x6fc15a4079877e)) (q (w 0x26fa0abc345027f 0x66c13b82750252 0xbac093834f030e 0x116436a815700f2) (w 0x4a603c82b9037e 0xa6421e817f0699 0x55c0cd8129027e 0xfac0a1412980f2))) (q (q (w 0x63a09fc2ff06aa 0x4a60df84590252 0x61a0abc24b116d 0x11415c417f80f2) (w 0xcec20741bf8396 0xa52124c17f0336 0x66c21e888f033a 0x5fc03c8249033b)) (q (w 0x92617982ba82ff 0x684024895b0571 0x10c03c819b0492 0x1252124c17f0252) (w 0x7140d0829705ee 0x66c0e581bf0096 0x1e4094817f0492 0xbcc4c381a080f3))))) (q (q (q (q (w 0x25a44b682b905de 0xd3c0f381890676 0x1e40cd8023078a 0xef40c34129909a) (w 0x61a03cc12900f2 0x116403c83b70786 0x5fe38180248253 0x6720c3c3fb0049)) (q (w 0xedc0e181bb036a 0x4a40cd845900f2 0x10f413b83448253 0xf0c094819b0532) (w 0x1e622c8079076e 0xf240c886c50d51 0x9a413a8549137e 0x4a603c81b50376))) (q (q (w 0x1aa449483cf0e8d 0x15244df87fb0792 0x66c0f6872e8337 0x6d40e08129052a) (w 0x239a094c1a50376 0x3405f419b8522 0x39407381c900a6 0x67601180d90282)) (q (w 0x6720d0c1710b4d 0x4a4437829504ee 0xb2a094c19b0186 0x77c44e84f10162) (w 0xf342ff89ed0bf2 0x2ac12a40b181ba 0xf3449085fe8337 0x1bdc42c40b18162)))) (q (q (q (w 0x1e422685d6833b 0x1c742b980b10506 0x14820ddc3c90b92 0xea0ddc1bb0cb2) (w 0x1e405880e10792 0x3820dfc57307fe 0x1c740df41c180f2 0x99c0dd860101ee)) (q (w 0x6ee1e4826e81ef 0x1e401185c70162 0x1407b87bb0be6 0x2c407041bf84ca) (w 0xa407b826300f2 0x3860df84f103ba 0x8440d1817904f1 0x8c2e3805d0ce2))) (q (q (w 0x38440282651052 0x3dc05881bb01ee 0x1b9a02ec26700f2 0x271a046c897011a) (w 0x2400280110c02 0x3863f080248163 0x3de0be86e505d1 0x5f6272844709d9)) (q (w 0x6ee2d384470b3d 0x23a40dfc4470b75 0x1dba0e1c1bb054e 0x1e41ef41c580f2) (w 0x4140808a2a8397 0x41603c8a288203 0x53a0f6c40d0b05 0x1e42ef414f80f2))))))) (q (q (q (q (q (q (w 0x92e18180248493 0x920edc1db0049 0xd6c012425587f2 0x9be300802484c7) (w 0x92141c3e306c1 0x1e4147429187ee 0x7961f181e4851f 0xc2a14bc0790869)) (q (w 0xc2401242a387c6 0xae61fa8024856b 0x114215dc07907b9 0x1e41ed42cb80f2) (w 0x77e0ef802485d7 0xa2a0f1c1e30049 0xf8c33e428b80f2 0xbf61f1867885ef))) (q (q (w 0xd7a180c0790d31 0x1ca4012430387c6 0xc2e3b580248613 0x921a2c7790049) (w 0x1e44012434d8e22 0xd462ec8024869f 0x921adc3e30f95 0x1f9c012435f8fba)) (q (w 0xdb6409802486c3 0x20a21c4c3e31059 0x204401243b987c6 0xf7648a802487b7) (w 0x921efc9310049 0x24f401243eb90b2 0xfde2f8802487eb 0x921fcc4930049)))) (q (q (q (w 0x191c01243fb92ae 0x100629e802487ff 0x92202c7d30049 0x22ac01242bd857a) (w 0x103642e8024880f 0x7ca01cc3e30071 0x1e42f141f387c6 0x104603c8984881f)) (q (w 0x25da21ac0791299 0x1e44dd443d87c6 0x11461f187c8889b 0x27d222ac3e30d41) (w 0xf8c4f6445987c6 0x11ae47a802488d3 0x92237c60d0049 0xf8c1b343f387e6))) (q (q (w 0xc7618e802486cf 0x9223fc7990049 0x255401244818fd2 0x12161f186768907) (w 0x1e52045c08b0049 0x1b44012448b87c6 0x119603c8464891b 0x92249c77f0049)) (q (w 0x1b3401242af855e 0x126e1f1885e892b 0x92252c3e312e5 0xf8c1ca44a98e3a) (w 0x12ae1f18a36872b 0x1a0a107c20f0049 0x1f5c01244b180f2 0x80e10180248997))))) (q (q (q (q (w 0x14b201bc3e3006d 0x9226bc3e300f2 0x1a9401240218042 0x13a637f802489cb) (w 0x1efa0ccc1990049 0x3d4012450587c6 0x145e1f189c681eb 0x13f228fc6e90049)) (q (w 0x1c5c01244fd87c6 0x9f603c827c8a4b 0x210a296c6e10049 0xab4012453d87c6) (w 0x9ae1358024855b 0x920e9c1d30049 0x5dc01242318462 0x47e08f802482ef))) (q (q (w 0x115a0dcc1b90049 0x1b5c012445780f2 0x41e08380248a7f 0x922a3c6530049) (w 0x1e40c1455b8e3e 0x15c61f186128307 0x921bcc3790049 0xf8c04040e381c6)) (q (w 0xf8c03c80c68103 0x1e603c842a818f 0xf2012c19d0049 0x9920cec1c104f6) (w 0x9213dc3db0e32 0x221c13d83cd06ba 0xee404640258792 0xf24011824d0712)))) (q (q (q (w 0x702012c025079e 0x79c012408d8842 0x270c0e0402581b2 0x96012819c849b) (w 0x18820cec24b112d 0x129a0cfc19f1142 0x942128825079a 0x226c3204025910e)) (q (w 0x2bc0cf80ea87b7 0x221c01283db01b2 0xf2428b819c804b 0x196406c8025079e) (w 0x11dc175402581b2 0xbae01481c0833f 0xbaa1edc3c90a2d 0x249c1db43e38916))) (q (q (w 0x1c3c09e81b1070e 0x94a09ec5750052 0x18cc21886ad004e 0x4a2129c6e50532) (w 0xb24197807100b6 0x286c4b482fb02f6 0x94c0e686e509b2 0x39c06b88d280b7)) (q (w 0x12ec07c84d901d2 0x1362038c4f500b6 0x16c25d80f90c2a 0x201c2b6412989ea) (w 0x15942b7813d10a2 0x15cc0c482f3117e 0x1c4177804302ae 0x12ec07c84d90252)))))) (q (q (q (q (q (w 0x1862038c4f500b6 0x1c418880a500fe 0xb0416286890486 0x12ec07c84d90252) (w 0x12ea02dc4f500b6 0x3b426c80ef0dca 0x16e27a805b0a1e 0x12ec07d86e509b1)) (q (w 0x13d402d856101fa 0x1c62fe82ea80b7 0x29616e814d0381 0x3b62ff83311371) (w 0x2a094c0fd001d 0x141a005c243048e 0x14f209ec4cd01fa 0xd3406c82d910ae))) (q (q (w 0xbc400c80170086 0x5ee3348053097a 0x36401e87f30a09 0x62c1cf82ba839b) (w 0xf40e680e30b02 0x15341e985db0086 0x14c25e82f11012 0x23940e5418b8cd2)) (q (w 0x36444b86f30522 0x6400d800305ba 0x38c33484bd05e2 0x10c2b086db0afe) (w 0x15341e980530bb6 0x15840c5808d1012 0xe2071c17b007a 0x12a404082bb0762)))) (q (q (q (w 0x206178835900b2 0x18f20bdc3c5060d 0x5ec11b842106f2 0xf4c2ed80810ac2) (w 0xd4019804d097a 0x20242a680e30c56 0x1b6c2bf417b8cd2 0x176c040856102f6)) (q (w 0x13401a8033097a 0x19a42a680e30c56 0x13602183d31012 0x92c203896d0615) (w 0xabc320893706ba 0x78c125833507be 0xcbc1ef4081848a 0x92c040830a81c7))) (q (q (w 0x5ee1de856e8103 0x204125877d0d1d 0xb8c25d418b865e 0x35c3c488d10dca) (w 0xe9c0a380830c82 0xdec2b7854b06ba 0x62c2b288b10d7e 0xf7c1a8855b054a)) (q (w 0x2061258081065e 0x207206bc22b081d 0x1d2c37385050046 0x96c16e839500ee) (w 0xf141e680d901be 0x40e0b781028317 0x7020e6c4150381 0x1b240104237888e))))) (q (q (q (q (w 0xc6c376424385ba 0x2f40eb814e848f 0x102404382dd029a 0x108c1c7414f848e) (w 0x53c053809d094e 0x91c12183cb010e 0x53e1a082ec813b 0x30400b801f05e6)) (q (w 0x702121c09d010e 0xa3426742539396 0x171212dc03f088e 0x15b426385bb04be) (w 0x5341e5824c851b 0x92c28b809d05ba 0x29204ec243078e 0x2961e589c30a2e))) (q (q (w 0x1b6a0fdc1fb0a45 0x18402b83b71292 0x15e16e814d0086 0x1860438615017d) (w 0x184032801f029d 0x7e179809d048e 0x21c16e82a30041 0x7e04e801f016e)) (q (w 0x1e2018c0311371 0xa6414a81a504d2 0x24fc1e840618436 0x1662032c11d046a) (w 0x7c15940798e6e 0x205c289409d8efa 0xa7414d8816829f 0xf0c2f2854e8487)))) (q (q (q (w 0x163c21282a10536 0xa6c2f24247877e 0x153c1e2858f0542 0xa8414e8078849b) (w 0x164412385930523 0x1e42c8424d849a 0x934212858f078a 0x91c2c982a1053a)) (q (w 0x8ea126c3cf00f3 0xdbc16f83d50792 0x1e4150829d0536 0x164c2c7824d0b16) (w 0xf2403c423b848e 0x16442238598848f 0x1e41e6823b048e 0x91e1e6858e8477))) (q (q (w 0x1e603c823b084a 0x164a11dc32f055d 0xa741df85990e6e 0x9361e285910542) (w 0xa462c982910b21 0xb9214ac3c90786 0x53c14e829b00d2 0x153c14e83c70b16)) (q (w 0x1b9a034c2950536 0x90c1d2851302b6 0xa7427281df0022 0x153c03c85630542) (w 0xa440348591052a 0x2dc206406980d2 0x90e06c84e8829f 0xa4603c83fd0ac5)))))))) (q (q (q (q (q (q (w 0xb9214ac37d0699 0xfc214ec29d0536 0xace034829f0542 0x145a160c4d700d1) (w 0x286c24e42c9878a 0x39c0748a1f0106 0x12c0248513097e 0x1e42b1829d0086)) (q (w 0x8c29d82c08093 0x158c024858b0812 0x7a4023408380f2 0xfb41478a23052e) (w 0x137420a822b0566 0xca419883330b2e 0x1024041858d013a 0x14bc15080490b16))) (q (q (w 0x14ec0348577053e 0xdac03c85630046 0x3f44b484be808f 0x8c2bb833109f2) (w 0xa42024c0790ac6 0x1242cb84150592 0x1662023c04700d2 0x158c011853b0492)) (q (w 0x11c2c6841f00f2 0xa42023c0690a9e 0x11c2c78069083a 0x11142cc40478a9e) (w 0x1a2023c069008e 0x19c424e4049839a 0x11c051865d10ce 0x1e42b180230b8e)))) (q (q (q (w 0x137419683128107 0x171c339858d0106 0x8c14f829b0092 0x105402380790ac6) (w 0x91a024c0690b2e 0x20e0238069083a 0x1a414f82a107d9 0xc4c1948772813b)) (q (w 0x163c2c6809d0806 0x7042e3824d0ce6 0x8c14f82a10536 0x12403c8563008e) (w 0x1a402383db0106 0x19409686c0808f 0x1e09680068093 0x1412034c1b7026d))) (q (q (w 0xe2203cc0dd02d2 0x12c23985890266 0x2d4054852309fa 0x23f422285750c52) (w 0x148c15288608107 0xc14057831f0692 0xca41e385a70106 0x145c1e483b7024e)) (q (w 0x15d416485c308be 0xca41904083888a 0x4b619487a4813b 0x20c04e83050c52) (w 0x268c4784083888a 0xf9c1b88651070a 0x148c09680910412 0x20c06d80d90c52))))) (q (q (q (q (w 0x23f41e483b7024e 0xca428b845b08be 0x11142ba82c90b86 0x374282408388b2) (w 0x20c0048078813b 0x20f41d740798a2e 0x5a416b83bd04ca 0x20c34e86288107)) (q (w 0xb2418184450a2e 0x4b619480790cce 0x86c22c85ed051d 0xf6c19283b70eb2) (w 0x18a429180f10172 0x4b406e80d90a12 0x1e401186670b12 0x1e6222845f0652))) (q (q (w 0x16242f6860904f9 0xedc02583bd0046 0x148c07880b907b6 0x37406c85090c52) (w 0x162428b845f01b6 0x111420485a70046 0x99c0d9890881e3 0x18a427e81690456)) (q (w 0x162428b80b90156 0x8e407884450046 0x24fc085412d8436 0x17b2099c16902c6) (w 0x162439f844d077a 0x4b410b81330046 0x145c222821b0472 0xef447e412d81e2)))) (q (q (q (w 0x8c2c4851711be 0x37c224812d088a 0x4b416c8522825b 0x117c39580f1088a) (w 0x15c431040f18a2e 0x99c4028505010a 0xcbc3a9412d81e2 0x4b406d83470c52)) (q (w 0x4b6222851705ae 0x272099c3e5005d 0x27609686d901e2 0x116c03d8877087d) (w 0x47413b8450826f 0x4dc2c484590776 0xc9427e80b50a46 0x27431482b10bee))) (q (q (w 0xe422280f10aea 0x27609686d90a2e 0x36429181330dbd 0x1414222845b08be) (w 0xcdc19a84fd1212 0x3c42ba8079013a 0x1e609686d9088a 0x27609383c50b85)) (q (w 0x2d40758043144d 0x59c1db815b01b2 0x5a436c810b08be 0x3c42ba80790a2e) (w 0x117c0c7412d888a 0x12c09685228267 0x59c1db815b0266 0x111422f851700f2)))))) (q (q (q (q (q (w 0x117c0b383b7013a 0x3c42ba80790a2e 0xf1c2d3409d888a 0x27628b8445013a) (w 0x145c04e83ab00f1 0x276085850480f3 0x1522078c0fb0a11 0x239c4ad8275004e)) (q (w 0x14244e680f9099e 0x42013c0f10b12 0x106c10281d1078a 0x8c00e855881e3) (w 0x4ce0fe846a825b 0x12a409781610d82 0x35426581df07f2 0x6f42e38767143a))) (q (q (w 0x13ca09bc7670546 0x157c24d85571266 0x171c01e81dd143a 0x1b9a0dbc1bd0a76) (w 0x6dc10a879f02c2 0x6f429d85c70316 0x584321418b879a 0x66406a81fd1042)) (q (w 0x8540c9812f091e 0x77c1fc834f07ea 0x171c09b818b07f6 0x4b209bc1bd0a76) (w 0x4de09b812d877e 0xe42ab89330259 0xd4242818109e6 0x36409a86030abe)))) (q (q (q (w 0x85c1a28a1d02c2 0x242c0128239039e 0x14ec2e38137016e 0x171a01ec1bd007a) (w 0x1992096c1bd0b2a 0x4b40de85c706ce 0x1fe41ba8556826f 0x171c23181370422)) (q (w 0x15540968553054e 0x53401e81bd0a76 0x19942e341378242 0x1e7c4ce83a3037a) (w 0x6f429d85c7026e 0x28c46e8994826f 0xf4410b855d0122 0xa9c2e38463026e))) (q (q (w 0x14ec2aa812d0aa6 0x4b60a6803d037a 0x123c06a86d30951 0x6f429d85c707ea) (w 0x2b425b412d825a 0xf40de85c7025a 0x4b43388040825b 0xc22020c1bd0b8e)) (q (w 0x2104253850b1196 0x23240a684630fda 0x4840de85c70166 0x84409687f706ba) (w 0x1b9a09bc03d0082 0x6f42e3813702ca 0x3640208211025a 0x129a09bc1bd0b8e))))) (q (q (q (q (w 0x248c42086a30bd6 0x244464803d01aa 0x6f42e380410166 0x10201ec13707a2) (w 0x84c0de85c7108e 0x4b401e8659026e 0x1a01ec1bd0b8e 0x6f42ee400780ca)) (q (w 0x6f42f985c68083 0x21ec085412d8082 0x59409681bd0b8e 0x1adc1068980825b) (w 0xf402085c701d6 0x3942e34137837a 0x1e7c0de8041029b 0x14ec2e381370066))) (q (q (w 0x532096c12d037a 0x4b4133820d037a 0x1cba096c03d0082 0x4b410582670c36) (w 0x6f42e3803d0082 0xf60e080298052 0x8da020c0290389 0xa4102412d8052)) (q (w 0xc14144883e826f 0x27dc241414d8b5a 0x15ba0c5ca170bce 0x24210841f029a) (w 0x74379414d8316 0x16b41e5819c803b 0x98c00e856f084e 0x53413782b50286)))) (q (q (q (w 0x62c06d8009000a 0x1ccc0a1401d8382 0xad41a4800504de 0xd720a6c00901b6) (w 0x9bc0a68143018a 0x2406d82b5000a 0x53601484d6818b 0x31447e80290039)) (q (w 0x3164fb803c803b 0xc820c5c0291275 0xa40c6409f813e 0x63e014818e831b) (w 0x1af20c9c029051d 0xa410341b78052 0x706014828a837b 0x1aaa0e2c0290411))) (q (q (w 0x11c24841cd8052 0x7a601483b6839f 0x11920fec0290881 0xa425842058052) (w 0x8260148782840f 0x1d2106c02908ad 0xa40c14047808e 0x48e014812280eb)) (q (w 0x94a063c029018d 0xa404641838052 0xa601480f0811b 0x702078c5e70079) (w 0x2e40cc821184d2 0x85e00e84ac8173 0x85c47b83ff04cd 0x457)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,136901479989383),(5,869296444452053131),(6,98967590600851),(7,657604719695413264),(8,15704932475),(14,16107331696),(15,14161666199),(16,12281856078),(17,1581239),(18,14429839519),(19,8321769497),(20,8522949771332191445014),(22,15704481843),(23,4538444041465041969177),(24,126457998655607),(27,8670789457197181001843),(28,1062978718233084019),(29,136355146326136),(30,999542),(31,128655075270710),(32,8187994167),(35,33853797215873992539865145),(36,1121496924073320583),(38,7084265876919166050368),(39,15906717885),(42,7932964730244871307328),(43,4868290859810622017319693820813342),(44,968374535870005312),(45,12214255649),(46,1116988926265081976),(48,58335283031929967644344377),(50,136901480063111),(51,37783470306999178252410931),(52,6457139642003507781767),(54,118210386133016),(56,136353804632186),(57,35667111960142563678347286),(58,71333006696401531641987104),(59,128656686301331),(60,14429413491),(61,292766964819157017),(62,972878686662631560),(63,7969804172997873025160),(64,118209714733110),(65,129207784128651),(68,968374535333167168),(69,124255217016946),(70,8188223543),(78,6715308477446502793331),(79,972895731106128019),(82,128656753475699),(88,15704678523),(92,64986514992723516094611488),(98,1080990362594336880),(99,15704465523),(100,972877035583225992),(101,1761425),(102,8633630217082751082527),(103,83572547919905),(107,4464404825654161514513),(112,93468824330354),(113,14429511794),(118,126458401308791),(120,1080990366620926064),(121,86871620321313),(122,8634044598283698094194),(123,12886196257),(128,531454995753885718),(129,1342132619454013450),(130,549504031027224607),(131,8670757929249936556146),(132,91819019944070),(133,94018043199622),(134,98416089710726),(135,124804368777350),(136,869296444452053127),(137,92918531571846),(138,95117554827398),(139,99515601338502),(143,106115020046450),(145,3209981192646242328590),(148,44131105699797613446176797),(150,8389574763),(153,8523247041901134930034),(155,531455546046693398),(156,1035923583082487942),(157,475426103545983900172021776518),(158,1116971880478679073),(159,97863179329587),(160,529900603615079837267882344592),(161,124258908258418),(162,14429650968),(163,118211057238130),(165,1116998272919207993),(166,8188223575),(167,118209782210674),(168,118760209195161),(169,3800385099292549177361),(171,16711688345),(172,968375087236817043),(174,1621361843598311464),(181,1053937981860438154),(184,4169428079254035619857),(185,1121523315305283751),(187,100616924930162),(189,129204830994486),(190,128653062004760),(191,1117016964482875506),(193,128653464616990),(195,134155586650226),(196,14362787926),(197,36574359938862522055385113),(198,26391433494542),(199,25841342136334),(200,70729281701413510058442875),(201,35737886392352),(202,1035945572643561502),(203,819754099772031030),(204,846777345394131058),(205,614083246332735893521032347799),(206,8634044613675988369522),(207,2434168959531839468935591106019362),(208,62264255011647071046721553),(211,968374536809668746),(212,534855083486380604860457410698),(213,7933009778886803931282),(217,136901480046743),(219,35738154827808),(220,106115020177522),(221,128656685883470),(222,531455546046595094),(223,1053968765031506022),(224,35738154893344),(225,8634112167668318134343),(226,531454995955236886),(227,1035927979517992976),(229,62129386946608),(230,562985691307573277),(231,213311967363148),(233,124259243548786),(234,136901480046764),(235,136903090692231),(236,4464643538427195088921),(237,12148170866),(239,12282388594),(240,118761685377159),(241,12013690994),(242,819754100241612915),(243,2040023),(244,1425454),(246,72544035543909312361971776),(247,103916131229862),(248,1466517),(249,136901547155571),(251,594269252609549336162911911983),(252,37178269378793632556113945),(253,5829720630226016100382),(254,544983387358937113),(255,67078128672815),(257,16174719090),(258,9150404799259365212192),(259,35667481124721362760622097),(260,68727664984177),(262,8188125239),(263,6789226074075668078706),(264,103908211359776),(267,131950657454192),(272,35667111960142563678347289),(277,8855405527165997826160),(278,126456052023415),(279,2434136757675242939008448914014232),(280,16375767154),(285,15503908978),(289,100615985479794),(290,124259243802738),(293,14430134386),(295,4888645092303967519637040748986520),(296,1116998273120780461),(298,134155586912370),(301,4868357730334736350985974408667167),(303,4169428061659701960721),(305,129208120270962),(309,8633923003843008102514),(311,98415552807026),(317,846772947548946546),(318,1080899648455303200),(319,292766964349403167),(320,833213763510747167),(321,15705333875),(322,216198623455862801),(323,6715326495137976279063),(326,594281949503751995968826236959),(330,1040456320774488178),(331,545000433077911608),(340,87421577379868),(341,968389382498336903),(342,1080950779974402078),(343,127008090284146),(348,134704335839346),(349,62129655382064),(350,15638126706),(351,69520835334965726346870798),(355,129206710526106),(356,15503155315),(357,68727664902204),(358,1121522757898084399),(360,1486246156249423882),(368,43985767317518),(369,508950193299922958),(371,136904768684147),(372,105563720712225),(378,105561371533376),(379,963875881360449600),(382,1116998268691046464),(384,292764765326147615),(385,15436898419),(387,128655746359360),(388,124258908299378),(389,136354610167922),(391,1342130966025822227),(394,531473140380483606),(395,531473140380385302),(396,531472590289027094),(398,1117016964683849842),(421,932332544376094855),(422,100616455241842),(423,828762947421626482),(427,136905372663923),(428,864778550032515136),(429,16711819379),(430,15705358563),(431,8486331036854822174834),(432,118761685901426),(433,98968060395688),(436,963870386419859479),(438,136904365744242),(441,3837386685927263756335),(448,1116998273120706712),(453,102158585702495751690698770),(454,391843957598208031),(455,13893034102),(457,126450682830909),(459,9187564044322335940742),(460,15704973435),(464,391858252256043039),(468,440743832623868508477413654559),(470,16711688373),(474,770151273629868046),(476,819751349784764531),(488,136901547188390),(492,1035946124077547667),(493,11745058931),(494,1117016964818460786),(495,118761685311602),(496,9150621006134862889007),(497,136351656657011),(501,134155586953330),(503,968372336846889098),(505,9187519005028198539378),(506,101167351783538),(507,103366375325810),(508,101167352037490),(511,118208976740466),(512,1017914133247639666),(514,1058449278807416946),(515,14430118002),(516,13893034107),(517,7896026202252887867535),(518,14429634674),(520,292766964282286097),(535,128652525133840),(536,2039953),(537,129206509035667),(538,292764765259030545),(542,136353804116083),(543,4353724365611158724633),(549,8486322008206566809616),(550,292766964349526048),(551,968387730009702535),(553,4464621029226292305958),(554,126458199466099),(558,1080951332146298992),(560,6604479378817808588825),(563,1117019164310954048),(564,136354877857907),(566,7084369463005371957271),(567,1761394),(568,7969804171898160038024),(570,282280554021248159845097685010),(572,136347428249630),(573,16711868624),(574,14647165183078376472610),(575,9150409299565357351026),(576,100617059131506),(579,3219755),(581,136351656632435),(582,1040449723704598642),(585,103366375071858),(586,8633859937502890082418),(587,3187019),(588,3187027),(589,129206978699379),(591,711649014735487006),(593,6715326495144419672203),(594,1044962120431878259),(595,1035908187906162790),(596,100616723710066),(597,70730056581745549841088627),(598,1080944184179867760),(599,80273610948636),(601,4612194984014522097711),(604,968361341260144673),(613,103366375194738),(618,684627416971264024),(628,100615649935474),(632,1116972981198831736),(638,83571139043352),(642,819748601005752435),(646,100617327837352),(651,15704481907),(655,1121514514984001650),(658,12282126450),(660,4612235521361185693756),(662,100614911615090),(664,113810125013131),(665,1035941176207663182),(667,8486367044206531567647),(668,4612194960922563051549),(670,963881381267652723),(671,118207768748146),(672,8855473062466562695215),(674,1040450275608092807),(675,129204898324594),(676,98967590600828),(680,128656686112915),(685,118761685434482),(691,105561304514607),(696,950359589014364275),(718,1053968768856678506),(749,1080969473349263407),(752,941351288435818642),(755,1080990366620901488),(758,1080969472007086127),(762,810742502202261534),(764,136354878636151),(765,963857191877664907),(766,136353804632183),(767,136354878374007),(769,968374535870169230),(771,211692274780987406),(775,972892430826414228),(778,1704089),(779,118208171548814),(782,963850593868234838),(783,8486326530506415587462),(786,544997684231733304),(788,80273610948732),(789,864771402066083904),(795,824241204979908742),(796,136353804157047),(797,1117005969500332110),(798,963875885588340800),(799,963870386419589150),(802,117659959001207),(804,1121496924475826326),(806,13892837515),(808,4353683833213707083798),(810,1117010365936230430),(811,1116992773750186014),(813,508950193300037649),(814,10671562899),(816,136904768413849),(817,11946680459),(819,118761685704851),(823,8486466157489234174016),(829,1116998272918937664),(831,129206240821402),(832,475412501027287136226008105008),(834,14362001441),(835,113810125037703),(837,127005807738934),(838,4169428079254035488785),(840,128649974521917),(841,4464503914743111925791),(845,927821796849270862),(847,216198623187427342),(851,810742502202212376),(857,100616723685523),(858,136902151053457),(859,12416622746),(860,1302670),(861,72542633375163836296192038),(863,1859759),(864,98967590625448),(865,9150639008432972570679),(876,14430060691),(878,4353683833214512390169),(882,1253521),(883,11946770591),(889,1053940181017772170),(891,16645005501),(893,14429986975),(898,569514684835354546158457716783),(899,14430101654),(901,87421510361227),(905,4464621008332886638617),(908,96218744242310),(913,106114483306650),(914,6715263390866586460175),(919,12617924767),(920,549504033309073455),(922,12617769114),(925,4868253719796054703968757376999456),(931,927840490828922958),(933,12617859231),(934,8855473083357954695207),(936,111611101790347),(937,118761685926023),(938,12953452601),(942,8486331036855090659496),(943,4353827965996116467737),(944,136904768463029),(950,118759605084308),(952,14094516363),(955,8486430115490425069607),(962,1022417731398590602),(963,1053937981860438159),(964,65289927304997658451706002),(965,963870386016215063),(979,11946811531),(980,100615985414279),(981,124806650757288),(985,128656686178451),(987,972895730301067417),(992,129205569691802),(995,75264192600716640591208622),(1000,129205234188461),(1002,355820107844632593),(1010,100615985512595),(1018,1116992773347090489),(1020,129204562944139),(1022,68727060914236),(1023,4353895502396998934550),(1024,14094516383),(1026,12148097178),(1031,106115490029721),(1035,355825057190502431),(1038,105565801308332),(1041,98416425255046),(1042,14429708435),(1045,136902151110825),(1049,11031603344631304355874),(1050,4169256924873861890073),(1051,132504104665261),(1052,15638126742),(1054,16108069053),(1058,963870386017198219),(1063,927828394320977935),(1064,463918595744325646),(1069,7600923336362504347663),(1073,7121253958802984001682),(1078,4169428079254035374094),(1082,792728102149111944),(1086,87421443227783),(1089,9150548930945954291766),(1098,788217355763310608),(1099,1053957775351300234),(1102,968374537145409671),(1105,7932924197847889485967),(1107,4612194984014454988817),(1110,355825057190371342),(1112,1974499),(1113,294663884419202946561789394975),(1115,16711614617),(1117,508932599234945041),(1119,1974425),(1121,1058445978594369566),(1123,136903627784376),(1126,391843957598109727),(1127,1761488),(1130,87421443252359),(1135,508942495779250208),(1136,544983389170819097),(1139,1540255),(1140,1035941172315086919),(1145,100615985512601),(1147,131951798304880),(1150,131949650665584),(1155,11745353867),(1156,136347697217651),(1158,6715326496793754263686),(1163,968375087236792473),(1165,3800421135787424604191),(1172,4612194984014454849553),(1174,1121502422705234089),(1175,15705333935),(1179,15772303499),(1188,8855148803289835233310),(1189,355810761995763743),(1197,12953428113),(1204,1769617),(1213,131957099815024),(1216,105565197320346),(1220,3800470679781707800623),(1221,8322416742),(1222,85221950144636),(1224,126456051982423),(1225,6715299469142836846608),(1227,4464621008333423632416),(1241,2040015),(1244,126458199982199),(1246,1117019162029252638),(1247,1080962878159519856),(1248,98967926169768),(1249,126456051982451),(1250,8892199937224146821292),(1253,128653464657950),(1255,1053968764628787306),(1259,136903627563143),(1260,1117024663345487984),(1264,35667112104275346087731225),(1272,1116971880411979792),(1277,126452159668339),(1290,117655999504470),(1292,1080992568866095151),(1293,10671497355),(1295,100615985438855),(1306,824252750724522122),(1311,100617327558790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b412587510ee1 0x26fa11bc01d08ba 0x2ec391833702a2 0x76c0f188f707fe) (w 0x8c11b822b042e 0x9ea05dc0e3081a 0x7a425487a70276 0x168440b83ff006a)) (q (w 0xf7c1b082a5095a 0xd24167832f063e 0x2ee05d824b003a 0x2ee05d80e311ed) (w 0x24dc157897b01e1 0x2dc05a84ad065e 0x7412580bb0a3a 0xf3c0f440bb881a))) (q (q (w 0x11e1b2804681c7 0xa1a0a8c41903b1 0x105c0c541d981be 0x6560ca803c8317) (w 0xf20edc2dd0041 0x115401e422b85fa 0xf43fe89fa846f 0x273c01e4239818a)) (q (w 0x11a401e42398472 0x9940b081d5048f 0x187c204823904d2 0xf041e5801f0006) (w 0x1dc41e583030106 0xf3c0ed80dd05aa 0x5860a681888107 0x1444291853909dd)))) (q (q (q (w 0x76e1d0803e83ab 0x1c1c0c4803d1396 0xc417f801f0a62 0xbb415283cb0692) (w 0xf1c04182d505e6 0x92601f803c8473 0xf2126c5170079 0x23402d42539386)) (q (w 0xa3412d803c850f 0x146212dc9b903d2 0xf1c12d850f00ae 0xf3c04180090782) (w 0x8e402f83cb00a2 0xd2400f870680a3 0x7e06e82d500a2 0x1422028c41d0079))) (q (q (w 0x15e29184cf01de 0x15a02fc6390079 0x9c27640578dca 0x10dc12a402780ae) (w 0x20e11f854880af 0x3be01180df01ed 0xe0414a80ab00bd 0xd740ef80110046)) (q (w 0x2e41a6405f87ba 0xf42a486390292 0x17c497826b03ea 0x8c2c481df0022) (w 0xf202fc3dd0436 0x98c2e185d7082e 0xef42e840b987ba 0x2e420485a70752))))) (q (q (q (q (w 0x17c011858903be 0x5261e481e88173 0x174205cc05f0172 0x4c41de81e911be) (w 0xd3427480d10c52 0x2e429187f90f0a 0x16240ef83dd00be 0x70202fc21b0046)) (q (w 0x2e601185890436 0xfd410a86b31319 0x4740ba89810172 0x2e6134802303be) (w 0xfe409781330a91 0x7d4041413383be 0x46c13c408380be 0xfe41fa81330272))) (q (q (w 0x20e01180b90106 0x77c1fa81990429 0x108c46f898a8173 0x16240d3803d0b66) (w 0x86c24981e90046 0x152420281df0022 0x2e402f8235047e 0x12c01041338106)) (q (w 0x4cc1a68121031e 0x7a404183f702b6 0x1acc3d386288107 0x77c1fa8215041e) (w 0x84413041338106 0x8d411f854902be 0x77c099821b00be 0x20e04180230b12)))) (q (q (q (w 0x2cc31480d51301 0x90c0ef8023015a 0x20c291805f046a 0x1f5438584ce80bf) (w 0x99c0ad816503d2 0xd3c1fa862901aa 0x20c291802100be 0x17e011858903be)) (q (w 0xd3c1fa86630c51 0x17c077852303be 0x77c35b89808107 0x1ea2041c0830046) (w 0x35406886290a5a 0x17c07785230106 0x20e2fc803c80bf 0x161c056c4190079))) (q (q (w 0x4ce10d819281df 0x7a209cc0910389 0x2640e2415b8786 0x69e222803c831f) (w 0xf20fac9b90079 0x940f4420f88f2 0x856008803c8423 0x1bec065c0cb01e5)) (q (w 0xccc203835281e7 0x96e1e681e88473 0xa1a131c0790079 0x3ca135c0790046) (w 0x43412240f38472 0x4340bf4287821e 0xccc03f410d821e 0x3ce13580f280ff)))))) (q (q (q (q (q (w 0x2d4072801300fd 0x1fc19980c880ff 0x2d40748013016a 0x161c07f84cc8027) (w 0xcc41c2814b052e 0x14c00c84a5028a 0x3cc02d842101d2 0xadc2a283290026)) (q (w 0x9644734013816a 0x4c09a80e50432 0x92c1934013816a 0x4e00980b5056e) (w 0x2d4191834301c9 0x1fe23482628033 0x4c00d80190662 0x12f407c84f68027))) (q (q (w 0x4c0744019819e 0x4e05a840d016a 0x32a00dc2c5119d 0x32423840138026) (w 0x1400980a90666 0x3cc07b40138036 0x2a619989688037 0xf2064c1a303d1)) (q (w 0x20940d540cb8bfe 0xcc00d80e5016e 0x6c06a80e7006a 0x3fc30b86a681d3) (w 0x1ac08b8113022a 0x20943158025001e 0x3e00980f30036 0x209431580a90971)))) (q (q (q (w 0x3c00980f30036 0x2a4094400f81d2 0x193431584b9095e 0x209400980f3001e) (w 0xfbc373400f8036 0x6e08b810c8027 0x96149821b026d 0xaba04bc097026d)) (q (w 0x6ec01e40a9866a 0x3ce0af81e881d3 0x26240e281d1027d 0x8a401440f9824e) (w 0x43613481b681ff 0x136a020c0410311 0x106c040410f82a2 0xef412641298bfa))) (q (q (w 0xb44000838a827f 0xb6c0e784970932 0x562000c8ad10a2 0xcd43e34151846a) (w 0x57e19a835682b3 0x12ea0d1c3c7109d 0x10cc07241ab92d2 0xc1404f40d381a6)) (q (w 0xf41df89c2813f 0x4ae09581e8839f 0x7a20b3c16703d1 0x18c0f441318262) (w 0x1ae0c2806a80c7 0x7a20b5c18502d5 0x6d40f4416582ca 0x8d635f81e8836b))))) (q (q (q (q (w 0x7a2135c18506bd 0x218c0f442898772 0xa3644e81e88517 0x7a2147c89503d1) (w 0x6141cb4291925a 0xa5e0c2875c852b 0xf6214dc1850f0d 0x614379429d830a)) (q (w 0xa860c28494853f 0x1da09dc13b03d1 0x1e9c0f44077830a 0x6460c881e88547) (w 0x7a2083c10703d1 0x12040f4405d80ba 0x5060c28140855f 0x7a20d4c1850351))) (q (q (w 0x9ec0f442b18e32 0x1a603481e884f7 0x562159c3db03d1 0x241c0f44159830a) (w 0x7a60078684830b 0x3c072840b01cd 0xade1068518856b 0x11ea087c66f021d)) (q (w 0x3f426742c186b6 0xce404f42cf8a12 0xecc138819e85a3 0xb5631e803c833f) (w 0xb6626380fd0a01 0x5620cfc1eb033d 0xacc01e41598722 0xf2159c46903d7)))) (q (q (q (w 0x6426d42df937a 0x270c0f54019819e 0xa242b8889683d7 0x1622144c80504ce) (w 0xc2a112c447044a 0x4ac1e842e58496 0xe6401e412b847e 0x14b406442eb8292)) (q (w 0x9e408a81790262 0x9cc0db41318546 0xa8e15b850e836f 0x12607980490561) (w 0x59e2ff81670499 0x38c0b381490511 0xd7449b810682cf 0x92c19787530616))) (q (q (w 0x272c0e181da820f 0x76e2ff82ff007a 0x52407181070312 0x9ec37b825502ce) (w 0xa260b3814906ba 0xa2400181db112d 0x38c08381890292 0x5f401e410782ce)) (q (w 0x76e13a880e82cf 0x158427a81b70ae9 0x95c37b8186836f 0x52428b80ca8513) (w 0x97400880ca8563 0x85612c821485db 0xbb6083814905d9 0xa4c4e58281007d))))))) (q (q (q (q (q (q (w 0x5fc0e882590196 0xbb417281890372 0xac40a4835d020e 0x6d40c8803c82ff) (w 0xac42ff81b902fe 0x1b0a0bfc2ed0292 0xfc1c68191844a 0x9840e8803d0076)) (q (w 0x5fc0c485ff042a 0x5241ae82e505da 0x832083c1070562 0x41c28c850f1396) (w 0x14a411641078292 0x100c01e85e70b3a 0x9a412b8011030e 0x47c07986c10522))) (q (q (w 0x5fe11a814902b6 0xd8a0c3c24b118d 0x99c08f87231056 0x5fc07082670516) (w 0x38608381eb023e 0x2441b483310ab5 0x5fe19883de823f 0x74412c828b0049)) (q (w 0x52401e8011007e 0x38411a808b06da 0x41c0f58157023e 0x3b40188788804b) (w 0x22c0ab80251372 0x7ac0708107046a 0xd409d827a804b 0xd2444b800302ca)))) (q (q (q (w 0x2604161843b0572 0x8d41b6814901c6 0x41c0f5802506a6 0x10ba012c1070676) (w 0xe6c090836300d2 0x196c10d8443038a 0xfc0e18099026e 0xdb401e81bb12f6)) (q (w 0x26e40c4825d03a2 0xd0c0a1826f02fe 0x8d40ad80e30292 0x41c0f5802501ba) (w 0x272c0fd851c8063 0x95420180310a36 0x8d40a4815b0686 0xc5a012c02503d6))) (q (q (w 0x47c0c4803d0386 0xca4198833f01da 0x7ac0a480e3004a 0x21b42564025820e) (w 0x18c147869b094e 0x61407387b30086 0x38c108818901b2 0x960ad80250292)) (q (w 0x7ca018c10f0b0d 0xa2426540638416 0x5241ae80250566 0x12a4063805c80d3) (w 0x1760a4802500d2 0x1b042928151046d 0x5241cc80f30092 0xb9a024c0250256))))) (q (q (q (q (w 0x322034c3311072 0x14f4255803500c6 0x6cc286817900d2 0x4ac132826703ba) (w 0x9402e80490952 0x66a01ac14901c6 0x8c109821903de 0xc74045847e80bb)) (q (w 0x5241ae80250566 0x172031c03502ca 0x20c14681090226 0x77c1fb808b055e) (w 0xd41cc835d0566 0x1760a4802500c6 0xbac01240498092 0x36c06e84a680c7))) (q (q (w 0x18c22a841d051a 0x4c2031c035004a 0x18c1fb836d0116 0xd40a4835d0046) (w 0xd6024802500ba 0x5241cc82c1046d 0xd4012805d03be 0x1a042c4402584b6)) (q (w 0xd62c085830af2 0x1262b0846d0389 0x23f42e181a1099d 0x23a4171405d888a) (w 0x18e47e84cf0b4e 0x40a015c02b05c1 0x1d1a041c16f1066 0x712045c6b512b6)))) (q (q (q (w 0x49c04c83a107d2 0xf1c2e1857511d2 0x94c2228079142a 0x148a064c9c3004a) (w 0x270c06480db834e 0x38607c83188193 0x3264e180c90499 0xe2071c7310049)) (q (w 0x22a01cc2d702d2 0x2524494408b875a 0x232076c51d096a 0x622046c0c90592) (w 0xf420f848b02b2 0x15d41418025088a 0x23604680c9078a 0x5a401c883d04c9))) (q (q (w 0x4bc1e8403981ba 0x14425340c9847e 0xa7403c803913ae 0xf14046807f004a) (w 0xea409981f280a3 0x23f42d385890bda 0xf40128023088a 0xf140288455011a)) (q (w 0x133c37284fc80f3 0x23a402582e30e26 0x242450a85a70b12 0xf4012844511fa) (w 0x8c028845500f2 0x36a028c3c5011a 0xf140288519083a 0x1e617b803c80a3)))))) (q (q (q (q (q (w 0x6bc226819f11bd 0x31e06385ce80ff 0x8c03c81590049 0x23402885170506) (w 0x94141815880f3 0x16cc29a807e81b7 0xf420f80db0b56 0xdac214851700f2)) (q (w 0x9450c802500a2 0x8c115407980a2 0x14428b8079011a 0x150c03f85d681b7) (w 0x145c01e84150b92 0x144012836b01b6 0x145c03c824700f2 0x5642d6407980a2))) (q (q (w 0xa0c012803d083e 0x1e406280c70a2e 0xefc028c0510a2e 0x4fc0af845480f3) (w 0x14203fc05100f2 0x1e4234824d077a 0x2341c7805180fe 0x1fe1e5805080f3)) (q (w 0xa74253801f00a1 0x2340eb841d004a 0x1e403f845500a2 0x7c51f829e80f3) (w 0x1fc12340c5804a 0x1e404680510812 0x13b437284ce80a3 0x13ac37284cc80f3)))) (q (q (q (w 0xf4222802680ff 0x9e02881e9083e 0x1aa028c24107a1 0x23607380e5002e) (w 0x14140f2811d02d5 0x1342c140c7853e 0x139c29c84d0809b 0x36e13e822309da)) (q (w 0x27601380370139 0x382079c3bf046d 0xcc28240f9854e 0x14e02980e68067) (w 0x31a083c2d30db1 0x209404e40338066 0xe431b4109804e 0x42405b8667077a))) (q (q (w 0x39201cc027065e 0x208c33f4109810e 0x274084880101ca 0x42601380390936) (w 0x28fc1338a3501c9 0xe424d8109021f 0x1c2c0874039804e 0x42c1334109804e)) (q (w 0x940ac8a18821f 0xe428b81cf0506 0x44e01c851707c6 0x36e2ed80db036d) (w 0xe428b811302c1 0x1a605b80688227 0x141c0d682730899 0xf420a89f10bae))))) (q (q (q (q (w 0x16441288a300d2 0x187202cc5170c06 0x44c02c8517029a 0x1a601280270072) (w 0x16ac2d988a70985 0xf420f859b0b5a 0x3cc28b85db006a 0x1c2c01280358a2e)) (q (w 0xe4089805900d2 0x44c3f28025004e 0xe40524059804e 0xe402c80c500b2) (w 0x16619881e08073 0x3ac02c848b04c5 0x1a601c8027016a 0x62420f805d0079))) (q (q (w 0x1a40298025077a 0xf1c0138039078a 0x140018025018e 0x18c50a40058072) (w 0xef422a803d088a 0xd40758043078a 0x3ac1a5805300b2 0xcbc0d440358166)) (q (w 0x16601380eb004a 0x13f42c480d7099d 0x10f401e84451212 0x2cc029800300b2) (w 0x9c01c8005006a 0x2740194003804a 0x197407280a1000b 0x9401388f301ce)))) (q (q (q (w 0x21d2001c003006b 0xdc0e4829902aa 0x1f0439a8275001a 0x3940738017013a) (w 0x502006c023004e 0x274412800d01a6 0x39c00b8023004a 0xca006c02701ca)) (q (w 0x39c0118025015e 0xce006802701ca 0x2fc4228085053d 0x8c012800d0066) (w 0x9c07280e7002e 0x3432e8004801b 0x8c07280e7002e 0x99a002c027004a))) (q (q (w 0x21c3858823058e 0x39c00b8109056a 0xd4013800301ca 0x145c2b3400d800a) (w 0x7a420f8025001a 0x132006c0050006 0xdc47983bd019e 0x5c012806b0012)) (q (w 0x9c00680e501ce 0x9341e380050006 0x1400181e9083e 0xd6407d84d48007) (w 0x1606880d50552 0x15fc25e81710b05 0x36400140098af2 0x8842bf4003804e)))))))) (q (q (q (q (q (q (q (w 0x13c2006c5110ac2 0x3426d40278e76 0xce10d83f4801b 0xd626f82230ac9) (w 0x15842bf84250019 0x88c07c84e2801b 0xc3c23a4037804a 0x5b423e81c50912)) (q (w 0x109409387050c0e 0x3411381d9043a 0x158426d885b0afe 0xc288852b0afa) (w 0x73427a400d804a 0xef43a640398aea 0xe646f80390ca2 0xe40ec80810f15))) (q (q (w 0x3c201cc003004a 0x116c01288df077a 0xe741e2800d0072 0x24420683688073) (w 0x230c28c8127037a 0x9400180390a1e 0x5142704039878a 0x5ea01bc223006e)) (q (w 0x9401b81b7035e 0xde3fa8003023e 0x86c01b81871371 0xe43fa8003006a) (w 0x3dc1ce83c5001a 0x46c08c8278801b 0xc13580b9006f 0x237c05d4039804a)))) (q (q (q (w 0x151c044840c80b3 0xc34000405d8006 0x19bc04a831903f2 0xe74104805d0af6) (w 0x136c2be802100be 0xc1de85830afe 0xf14012885b0a22 0x1742bd4001801a)) (q (w 0xf142bf80010846 0x86c13e4001801a 0xf1400080250072 0x607b800d077a) (w 0x10340ce85510945 0x5f40e8843e801b 0x176082803f0022 0x9402e81bb03fd))) (q (q (w 0x18e29980e880bb 0x1604034c12d0b11 0x10fc016810480d7 0xc035808101d2) (w 0x21603680250002 0x19ec21280a90afd 0xe4a043c0030ac2 0x109403d80bb077e)) (q (w 0x20400180251166 0x2a431d407b8006 0x214043807b0a66 0x1aa036c00300da) (w 0x176000805d0002 0x13d432285390d15 0x1744c8863d084e 0x3dc012806d0312))))) (q (q (q (q (w 0x1094054851880bb 0xc0c186570c7e 0x176000805d0a1e 0xfe2035c3bf0afd) (w 0x237c0c6821b0242 0x1b60018025035e 0x77c03dc8b10489 0x940548a18810b)) (q (w 0x77c03d80878006 0xc11d407b8006 0x159c03d84670113 0x402e8399004a) (w 0x216001808480f7 0x84012804b00d9 0x434249406d8006 0x149450c848d093e))) (q (q (w 0x21405d806d035e 0x1ec012800f0006 0x13a2007c00100ba 0x1ee05e862b01ba) (w 0x1ba04ac2690595 0x5404a83f71382 0x1c032834d02ee 0x7dc03d852d026a)) (q (w 0x149400783990042 0x2864064805f0766 0x160c001805d004a 0x1aa003c0010b02) (w 0x9408280070846 0x1741cc80030042 0x1444007857b0002 0x13a42fd829e800f)))) (q (q (q (w 0x5600181df004a 0xe642bd800701dd 0x1e000805d001e 0x37413e8033042d) (w 0xc22019c003004a 0x1b401988b10686 0x4007801505d2 0x1e001805d000e)) (q (w 0x5601281d50a39 0xba400a83bf0329 0x1c000805d0732 0x24dc02a4001801e) (w 0x1e001824b081a 0x91420681d10271 0x6242188008801f 0x941de83c5000e))) (q (q (w 0x49c00740098002 0xefc458857f084a 0x560018025010e 0x1a2019c2f10575) (w 0x242c080150c7a 0xd6407340098ac2 0xf140184015809a 0x158400080070312)) (q (w 0x19ec03440078012 0x1e00480070b02 0x3643738a3509d1 0x1fe4004c00303be) (w 0x53c056857a8063 0x77c01840558732 0xddc20040318006 0x36439789810ec2)))))) (q (q (q (q (q (w 0xc0128a1903be 0x3644c0405d8062 0x77c02e805f8406 0xc402a405d8006) (w 0xc003805d0b0e 0x42c00940078002 0x20942068937016a 0x10c1da40138496)) (q (w 0x15601280eb04ce 0x3643a583ff0339 0x10c400c80da80bb 0xef400cc007004a) (w 0x1c2ed820480cb 0x1bdc1184069804a 0x14c473802700d7 0x36401280690e16))) (q (q (w 0x9e00080650006 0x14e02980bf01c9 0xad2013c3bd004d 0xc06c88e700d6) (w 0x9e0328001004e 0x17415e804f049d 0x5f2027c203030e 0x138a02ec03d012e)) (q (w 0xd4111899302a6 0x13c0c489b900ba 0xbe4101898103a2 0x9c0038019077e) (w 0x421880d9004a 0x12cc2ba40198006 0x12ec2b6856f05e2 0xd601285650862)))) (q (q (q (w 0xd41df89b90491 0x1c00180190102 0xb402e4019804e 0x52c06f8479007a) (w 0x401381890032 0xb42fe8248805b 0xc02c8019004e 0x9c03b82b5000e)) (q (w 0x52c00080d9004a 0x74402e402d8032 0x62401e8011007e 0xefc2ff835d05ca) (w 0xc00c814b005a 0x176c2264019804e 0x24397870b04d2 0x9400181df01b2))) (q (q (w 0x2600c80070002 0x640ef805f0001 0x5d414d40278006 0x1b9c397802d81ce) (w 0xb4265403581b2 0xb600180250952 0xb40028a1f019d 0x6401380090062)) (q (w 0xf1c000c001000e 0x1e1e58000800b 0x262b0820d0afd 0xc00082dd0042) (w 0x237c4bd81fe8033 0x59c21380250446 0xe442214027884e 0x74c19a8788805b))))) (q (q (q (q (w 0xc16e80210496 0x160417a80188063 0x15bc01f87308033 0x6244dc8019004e) (w 0x94002835d0062 0xc00082dd0042 0x6600083c1000e 0x24c00380730afd)) (q (w 0x144426d85610cf6 0x8400c814b004a 0x9e001800105ba 0xb92027c6570305) (w 0x64003800506ba 0x3340ff40598006 0xb7401085ff004a 0x62400282490006))) (q (q (w 0x17fc013814b00b2 0xb740108019000e 0x127a013c0030002 0x7c12581070556) (w 0x2441b4803d1396 0x143c28c8127037a 0x52c00385ff004e 0xb7401080250032)) (q (w 0x6617480030002 0xa7c0c481d10091 0x9406c801f001e 0xb7401085610032) (w 0x109409380030002 0xb7401085610afe 0x1c002835d004a 0x25ea007c0030002)))) (q (q (q (w 0xf401f817d106a 0x7c150844f1372 0x9416e802101b2 0x1400780030782) (w 0x1e0008019000e 0x36401a81e30569 0x416e8021004a 0x1400380190006)) (q (w 0x51c1d381d28003 0x156c1ef8789121a 0xc12580010046 0x1ddc0fe85a4800b) (w 0x161978004800f 0x57408184870941 0x22ec0e582bb0056 0x25a4262854105e2))) (q (q (w 0x10a41ce85bd0676 0x3e012804b077a 0x3c00cc0f90049 0x3e012804b0246) (w 0x1a7c46681a50ea9 0x7c045884e803f 0x9400780230eee 0x144dc83690312)) (q (w 0x3e00083c50046 0x14740b884310969 0x9400785150a32 0x8c0028189078a) (w 0x6aa007c001077a 0xf40fc83290d1a 0x159426c856b0ade 0x6241de800f0a1e))))))) (q (q (q (q (q (q (w 0x401180051372 0x19c09b400f878a 0xcb4114802f11c2 0x11a00fc5c30b82) (w 0x194419583d705b6 0x7e41b988511296 0x12c00f81271236 0x940038003004a)) (q (w 0x26e401e800f0312 0x4011800506d2 0x10b41b94007878a 0x49c15388cd062e) (w 0x1c26f84eb09c6 0x26e41b48189004a 0xf140008023000a 0x62c2904007801e))) (q (q (w 0x9400384d30a32 0x8c0028189078a 0x2782003c00f0002 0x159426c856b1106) (w 0x26e400780070a1e 0x8c1e280050312 0xc05440058002 0xbfc02b8382800f)) (q (w 0xca43af8315054a 0x86c09083f3005a 0x440e886dd038a 0x1c0c48427020a) (w 0x40028023004a 0x102007c0930006 0x3c0dd8007800e 0x3e00080050046)))) (q (q (q (w 0x5140c484270209 0x8c00784df02fa 0x3e0008025000a 0x1ad41d6895b0be9) (w 0x145428d852301da 0x41df8005004a 0x12ec0d88032803f 0x15b42b783b30862)) (q (w 0x7c00785650aea 0x940028023077e 0x2714149400f8002 0x1e2412c8439106e) (w 0x34125824507d6 0x28640e982030046 0xd7401280030002 0x7e0df85c2801b))) (q (q (w 0x6244dc8019020a 0x8c01281d9001a 0x18c00780050002 0x3c00280010046) (w 0xfc00681f48033 0x400780230032 0x8c151400d800a 0x3c00689cb0002)) (q (w 0x18ec074400d800a 0x5f407f803a801f 0x9404485fd020a 0x3c000802303b2) (w 0x400680050046 0xfc0948104801f 0x8c00785650ae6 0x40068025000a))))) (q (q (q (q (w 0x4011804f0006 0x5f2007c00d000a 0xf401d801108c2 0x6600080230bfe) (w 0x1400c803f0209 0x3400785ff004a 0x1407480010046 0x8c006800f0bfe)) (q (w 0x3c2ff81830002 0x40118005001a 0x7a006c3cb000b 0x5f404981d10ffe) (w 0x9422d89cb0022 0x3e00283c7001a 0xc44dc4019807a 0xd740118019004f))) (q (q (w 0x340008005078e 0x141e380230492 0xf1c1ae80270002 0x3400280010046) (w 0x8c00680cb0033 0xfa007c00f0002 0x8c0078005078e 0x642ff803d0002)) (q (w 0x160008023001a 0x502006c0030025 0x4c218800f81b2 0x40018025078e) (w 0x1bdc11880528027 0x3641e388e70282 0x40018023004a 0x36009800d0033)))) (q (q (q (w 0x39c00b846f017d 0x3405880d901ca 0x400180050046 0x4e06f820e801b) (w 0x39c42280170541 0x8c001802501ca 0x8c00340178002 0x79c0fa40078002)) (q (w 0x4c0008023000e 0x4e06c8016800f 0x1e002800d000d 0x8c4ad86b5032d) (w 0x8c0018080801b 0x4c013c0070002 0x3a009c005078a 0x1401283ad001a))) (q (q (w 0x360038001004e 0x3406c8019002d 0x26cc006c027000a 0x3c00c8004801f) (w 0x1843124005804e 0xfc1e0856f0766 0x15cc44180050ada 0x9c2ba800d001e)) (q (w 0x8c00380130ad6 0x24dc14340018002 0x428f824b05a2 0x19bc07040058006) (w 0x26401285790afe 0x360ff8024800f 0x3e34f82010601 0x4941368271045d)))))) (q (q (q (q (q (w 0x9434f827f0602 0xa5a009c0010186 0x9040538199006e 0x77c00080250c92) (w 0x1a00bc3c50006 0x26e40c48561078e 0x92002c3c5000a 0x68c34f4007859a)) (q (w 0x437280250bb6 0x940038127077a 0x6b40094007878a 0x15d42b584bb0e4a) (w 0x1400385270ad2 0x1b941e28429004a 0x21b42b240058002 0x1e2b584bb0ade))) (q (q (w 0x49c00086e50d75 0xef401285610afe 0x4e1e383c50af2 0x92c04f89370035) (w 0x4001853f0666 0x1a7c0d6807e8033 0x213c29b81270d26 0x9400080c30dca)) (q (w 0x1b9420884ba8037 0x6c2ba84f504e6 0x6241e38001004a 0x141e280130032) (w 0x113413984ee800b 0x1b9401284b5035a 0x1428885230002 0xccc055855a800b)))) (q (q (q (w 0x1d42c381ed0cde 0x5dc0b184050302 0x8cc1ee87ab06aa 0x401c821b047a) (w 0xc01082dd077a 0x3dc0028017078a 0x36213800c800b 0x622009ca190049)) (q (w 0x265c4bd4017831e 0x64401d40198076 0x2ac07a834c8037 0x9e00181df0002) (w 0xbe2c384190af5 0x176c0c9821b0059 0x9419f86e5077e 0x111c348402d8002))) (q (q (w 0x6c0e0843500f2 0x40618025005a 0x6e0028307007e 0x74422d81e7002d) (w 0x6c00f81270022 0x460128005007e 0xec17286930311 0xd7400f81270022)) (q (w 0x9401f83070036 0x144e580050006 0x15d413984108023 0xb5400684bb09ea) (w 0x9405486e50312 0x3600080030022 0x34008808900e1 0x5e3728000801b))))) (q (q (q (q (w 0x2600680110011 0x1140d6800f036d 0x5c004803d038e 0x26012800d0022) (w 0xefc28e82ad0e61 0x143c15b80250006 0x3dc00880090a22 0xa540b98a188013)) (q (w 0x9040288661014e 0x4012833f0c92 0xc01082dd03be 0xbc03689d8801b) (w 0x141cc8567001a 0x1401380250012 0xefc07b800f8012 0x3c04283e08023))) (q (q (w 0x2400680250732 0x3e07b8011000a 0x1edc1a6837f07b9 0x419980ab122e) (w 0x46006800303be 0x1474008865501c5 0x240068399077e 0xb7c0078511000a)) (q (w 0x241cc800d001e 0x176c0c94005800a 0x117438584ac8013 0xa82006c01d11aa) (w 0x9446a80d90e16 0x42a007c0010006 0x402a82670136 0x2008c00304de)))) (q (q (q (w 0x286c008400d801a 0x6bc00088d501b2 0x235432e8015001a 0x3601280050002) (w 0x21f2008c26f021d 0x5632e8015009a 0x54006821b0011 0x1400083bd116e)) (q (w 0x9443b64017804a 0xcf43fc881d03e2 0x9406c88e7011a 0x5c00680050002) (w 0x3c004400d877a 0x400a800d004a 0x22dc1df821b000a 0x6401f40098002))) (q (q (w 0x9404485fd007a 0x1400a8009001a 0x4a004c3bf0002 0x445f8009001a) (w 0x45c13c82608013 0x1934137810b022a 0xc004800d8d0e 0x2600080050cba)) (q (w 0x112c26084530989 0x5c427d40138992 0x7a407e850309fe 0xb62009c013002f) (w 0x7a421382cf025a 0x2402d83c5001e 0x3e0008005002a 0x235406c870b0021))))))))) (q (q (q (q (w 0x46000865d0006 0xd4c1778017057d 0x7a40008025067e 0x4f200bc6b90086) (w 0x5400b81e90026 0x24008800f0002 0x445f8025000a 0x4001865d001a)) (q (w 0x28c1214009800a 0x400180050012 0x14640b8851c800b 0x1b9a004c4b50a2a) (w 0x1974001810b04de 0x406c80e50142 0x25ec12f803e801b 0x9421789cb003e))) (q (q (w 0xaea007c0050046 0x87c2da802b0106 0xa40808207050a 0x26417881b10246) (w 0xec4bd842f1396 0xf1442781bb007e 0x17f40c480250796 0x55c01186e50472)) (q (w 0xc0028001117e 0x74413b87d08023 0x86c060838d0222 0xb14118807d0bc2) (w 0x76c30a833d0826 0x8e4011818902ae 0x4e00280010006 0x8e40c488bf000d)))) (q (q (w 0x8c00080030dca 0x4c0044007800a 0x3c1e3884f000e 0x62445f80250022) (w 0x400186e50472 0x17f401e80050046 0x8c00181570472 0x183a001c001000a)) (w 0x9dc0058615067a 0x76c473800d011e 0x4001865d000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h80 h93 h95 h97 h109 h110 h111 h112 h114 h123 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u78 := (R u112 (R u110 (R u109 Z2359 109) 110) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1350,(R (R Z2964 u123 123) u125 125),(R u1 Z12 1)⟩,⟨(R u65 Z440 65),(R u63 Z1571 63),Z3496,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2089 u45 45),(R Z3956 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R u119 Z2639 119),Z4074,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1399,(R u63 Z3031 63),(R u65 Z130 65)⟩,⟨Z543,(R u34 (R u1 Z1669 1) 34),Z3794,Z543⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z3979,Z917⟩,⟨(R u119 Z1174 119),(R (R Z2721 u55 55) u181 181),Z4110,(R u119 Z1174 119)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),Z1430,(R Z3121 u123 123),(R (R (R Z299 u66 66) u78 78) u102 102)⟩,⟨Z564,(R u100 (R u98 Z1836 98) 100),Z3906,Z564⟩,⟨(R u18 Z981 18),(R u110 (R u109 Z2307 109) 110),Z4012,(R u18 Z981 18)⟩,⟨Z1216,(R u127 (R u119 Z2840 119) 127),Z4156,Z1216⟩⟩,⟨⟨Z342,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u63 Z3242 63),Z342⟩,⟨Z761,(R (R Z1982 u55 55) u167 167),Z3929,Z761⟩,⟨(R u93 Z1057 93),(R (R Z2539 u97 97) u114 114),Z4035,(R u93 Z1057 93)⟩,⟨Z1277,(R Z2911 u128 128),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1367 u155 155),Z2978,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R Z1628 u160 160),Z3521,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2109 109),(R (R Z3960 u78 78) u126 126),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2670 u36 36),(R Z4078 u126 126),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u100 Z187 100),Z1404,Z3071,(R u100 Z187 100)⟩,⟨Z547,(R u100 Z1777 100),Z3847,Z547⟩,⟨Z940,Z2223,Z3984,Z940⟩,⟨Z1186,(R u119 Z2739 119),Z4118,Z1186⟩⟩,⟨⟨Z310,Z1438,(R u63 Z3135 63),Z310⟩,⟨(R Z613 u80 80),(R u100 (R u98 Z1840 98) 100),Z3914,(R Z613 u80 80)⟩,⟨(R u82 Z998 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4016 u126 126),(R u82 Z998 82)⟩,⟨Z1225,(R u127 (R u119 Z2847 119) 127),Z4160,Z1225⟩⟩,⟨⟨Z346,Z1500,(R u63 Z3265 63),Z346⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u119 Z2000 119),Z3937,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1069 93),(R u34 (R u18 Z2561 18) 34),Z4042,(R u93 Z1069 93)⟩,⟨(R u18 Z1297 18),Z2931,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z88,Z1381,(R (R (R Z3016 u106 106) u114 114) u126 126),Z88⟩,⟨Z512,Z1643,Z3632,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3966,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1156,(R u100 Z2681 100),Z4093,Z1156⟩⟩,⟨⟨(R u65 Z231 65),Z1421,(R Z3093 u188 188),(R u65 Z231 65)⟩,⟨Z554,(R u100 Z1781 100),Z3895,Z554⟩,⟨Z960,(R u112 Z2255 112),Z3991,Z960⟩,⟨Z1192,Z2753,Z4122,Z1192⟩⟩,⟨⟨Z330,Z1442,(R (R Z3201 u46 46) u190 190),Z330⟩,⟨(R u93 Z656 93),(R Z1877 u45 45),(R Z3918 u78 78),(R u93 Z656 93)⟩,⟨(R u82 Z1008 82),(R u112 (R u110 Z2472 110) 112),Z4022,(R u82 Z1008 82)⟩,⟨Z1235,(R u119 Z2855 119),(R Z4164 u126 126),Z1235⟩⟩,⟨⟨(R Z401 u80 80),Z1515,(R u63 Z3271 63),(R Z401 u80 80)⟩,⟨Z780,Z2021,(R Z3942 u78 78),Z780⟩,⟨(R u18 Z1087 18),(R (R Z2616 u55 55) u179 179),Z4047,(R u18 Z1087 18)⟩,⟨(R u82 Z1322 82),(R Z2938 u185 185),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3024 63),(R u65 Z126 65)⟩,⟨Z531,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3697,Z531⟩,⟨(R u82 Z906 82),(R Z2196 u171 171),Z3975,(R u82 Z906 82)⟩,⟨(R u119 Z1162 119),(R u100 Z2692 100),(R Z4101 u126 126),(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1426,Z3113,(R u65 Z238 65)⟩,⟨Z558,(R u100 (R u98 Z1826 98) 100),Z3900,Z558⟩,⟨Z966,Z2259,Z4006,Z966⟩,⟨Z1212,(R (R (R Z2804 u102 102) u114 114) u126 126),(R Z4151 u126 126),Z1212⟩⟩,⟨⟨Z334,(R u93 Z1479 93),(R u63 Z3236 63),Z334⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1901 u97 97) u102 102),Z3923,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1021,Z2513,Z4030,Z1021⟩,⟨(R u93 Z1267 93),(R (R Z2880 u55 55) u184 184),(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1552 u78 78) u126 126),Z3488,(R u1 Z414 1)⟩,⟨Z788,(R u112 (R u100 Z2054 100) 112),(R Z3947 u78 78),Z788⟩,⟨(R u82 Z1113 82),(R u119 Z2627 119),Z4067,(R u82 Z1113 82)⟩,⟨(R u82 Z1329 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1363 u155 155),Z2965,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u63 Z1572 63),Z3500,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2102 109),(R Z3957 u78 78),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,(R Z2644 u123 123),Z4075,Z1126⟩⟩,⟨⟨Z139,Z1400,(R u63 Z3035 63),Z139⟩,⟨Z544,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3799,Z544⟩,⟨Z922,(R Z2220 u123 123),(R Z3980 u126 126),Z922⟩,⟨(R Z1176 u95 95),(R (R Z2722 u55 55) u181 181),Z4111,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1432,(R (R Z3122 u123 123) u128 128),Z300⟩,⟨Z565,(R u100 (R u98 Z1837 98) 100),Z3907,Z565⟩,⟨(R u18 Z983 18),(R u110 (R u109 Z2309 109) 110),Z4013,(R u18 Z983 18)⟩,⟨Z1217,(R u127 (R u119 Z2841 119) 127),(R Z4157 u126 126),Z1217⟩⟩,⟨⟨Z343,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u63 Z3243 63),Z343⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1983 u55 55) u167 167),Z3934,(R (R Z771 u80 80) u95 95)⟩,⟨(R u93 Z1058 93),(R u34 (R u18 Z2551 18) 34),Z4036,(R u93 Z1058 93)⟩,⟨(R u93 Z1280 93),Z2912,(R u93 Z1280 93),(R u93 Z1280 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1369,Z2990,(R u65 Z29 65)⟩,⟨(R u65 Z450 65),(R Z1629 u160 160),Z3559,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2114 u97 97) u106 106),Z3962,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2671 u36 36),Z4079,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z213 1),Z1413,Z3086,(R u1 Z213 1)⟩,⟨Z548,(R u100 Z1778 100),Z3854,Z548⟩,⟨Z948,Z2227,Z3987,Z948⟩,⟨Z1189,(R u119 Z2742 119),Z4119,Z1189⟩⟩,⟨⟨Z320,Z1439,(R (R Z3198 u46 46) u190 190),Z320⟩,⟨(R Z614 u80 80),(R u100 (R u98 Z1841 98) 100),Z3915,(R Z614 u80 80)⟩,⟨(R u82 Z999 82),(R u63 Z2399 63),Z4017,(R u82 Z999 82)⟩,⟨Z1226,(R u127 (R u119 Z2849 119) 127),(R Z4161 u126 126),Z1226⟩⟩,⟨⟨Z349,Z1512,(R u63 Z3266 63),Z349⟩,⟨(R (R Z776 u95 95) u111 111),(R u119 Z2003 119),Z3938,(R (R Z776 u95 95) u111 111)⟩,⟨Z1072,Z2594,Z4044,Z1072⟩,⟨(R u18 Z1299 18),Z2932,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z3017 u106 106) u114 114) u126 126),(R u65 Z115 65)⟩,⟨Z518,(R (R Z1654 u95 95) u128 128),Z3639,Z518⟩,⟨(R u82 Z901 82),(R Z2191 u171 171),Z3967,(R u82 Z901 82)⟩,⟨Z1158,Z2682,Z4095,Z1158⟩⟩,⟨⟨(R u65 Z232 65),Z1423,(R Z3094 u188 188),(R u65 Z232 65)⟩,⟨Z555,Z1789,(R Z3896 u78 78),Z555⟩,⟨Z961,(R u112 Z2256 112),Z3994,Z961⟩,⟨Z1202,Z2755,(R Z4123 u126 126),Z1202⟩⟩,⟨⟨Z331,Z1444,(R u63 Z3232 63),Z331⟩,⟨(R u109 Z657 109),(R u109 Z1892 109),Z3919,(R u109 Z657 109)⟩,⟨(R u82 Z1009 82),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z4023,(R u82 Z1009 82)⟩,⟨(R Z1260 u29 29),Z2859,Z4165,(R Z1260 u29 29)⟩⟩,⟨⟨Z402,Z1516,(R u63 Z3273 63),Z402⟩,⟨Z782,(R u112 (R u100 Z2042 100) 112),(R Z3943 u78 78),Z782⟩,⟨(R u82 Z1103 82),(R (R Z2619 u55 55) u179 179),Z4048,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),Z2947,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,(R u63 Z3025 63),(R u65 Z127 65)⟩,⟨Z539,(R u34 (R u1 Z1663 1) 34),Z3704,Z539⟩,⟨(R u82 Z907 82),Z2200,Z3976,(R u82 Z907 82)⟩,⟨(R u119 Z1165 119),(R u100 Z2693 100),Z4103,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1427,(R (R Z3118 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z559,(R u100 (R u98 Z1827 98) 100),Z3901,Z559⟩,⟨Z967,(R u112 (R u100 Z2266 100) 112),Z4008,Z967⟩,⟨Z1213,(R (R (R Z2805 u102 102) u114 114) u126 126),Z4153,Z1213⟩⟩,⟨⟨Z335,(R u93 Z1481 93),(R u63 Z3237 63),Z335⟩,⟨(R u109 (R u93 Z663 93) 109),(R u34 Z1906 34),Z3925,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1023,Z2525,Z4031,Z1023⟩,⟨(R u93 Z1268 93),(R (R Z2881 u55 55) u184 184),(R u93 Z1268 93),(R u93 Z1268 93)⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z1560 63),Z3489,(R u1 Z426 1)⟩,⟨Z789,(R u112 (R u100 Z2055 100) 112),(R Z3949 u78 78),Z789⟩,⟨(R u82 Z1114 82),(R u119 Z2632 119),Z4068,(R u82 Z1114 82)⟩,⟨(R u82 Z1331 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1364 u155 155),Z2966,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u63 Z1573 63),Z3517,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2103 109),(R Z3958 u78 78),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,Z2647,Z4076,Z1129⟩⟩,⟨⟨Z175,Z1401,(R u63 Z3036 63),Z175⟩,⟨Z545,Z1746,Z3800,Z545⟩,⟨Z924,(R (R Z2221 u111 111) u123 123),Z3982,Z924⟩,⟨Z1182,(R (R Z2726 u55 55) u181 181),Z4112,Z1182⟩⟩,⟨⟨Z308,Z1433,(R u63 Z3125 63),Z308⟩,⟨(R Z588 u140 140),(R u100 (R u98 Z1838 98) 100),Z3912,(R Z588 u140 140)⟩,⟨(R u18 Z985 18),(R u110 (R u109 Z2311 109) 110),Z4014,(R u18 Z985 18)⟩,⟨Z1222,(R u127 (R u119 Z2843 119) 127),Z4158,Z1222⟩⟩,⟨⟨Z344,(R (R (R u93 Z1497 93) u95 95) u125 125),(R u63 Z3246 63),Z344⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1984 u55 55) u167 167),Z3935,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1063 93),(R u34 (R u18 Z2557 18) 34),Z4038,(R u93 Z1063 93)⟩,⟨Z1285,Z2919,Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1370,Z2995,(R u65 Z31 65)⟩,⟨(R u65 Z452 65),(R Z1630 u160 160),Z3560,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3963,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1154 u55 55) u151 151),(R Z2673 u36 36),Z4081,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1414,Z3091,(R u65 Z221 65)⟩,⟨Z550,(R u100 Z1779 100),Z3866,Z550⟩,⟨Z951,Z2233,Z3988,Z951⟩,⟨Z1190,Z2745,Z4120,Z1190⟩⟩,⟨⟨Z328,Z1440,(R Z3199 u190 190),Z328⟩,⟨(R Z616 u80 80),(R u100 Z1850 100),Z3916,(R Z616 u80 80)⟩,⟨(R u82 Z1000 82),(R u63 Z2401 63),Z4019,(R u82 Z1000 82)⟩,⟨Z1228,(R u127 (R u119 Z2850 119) 127),Z4162,Z1228⟩⟩,⟨⟨Z353,Z1513,(R u63 Z3268 63),Z353⟩,⟨Z778,(R Z2006 u111 111),(R Z3939 u126 126),Z778⟩,⟨(R u18 Z1077 18),Z2604,Z4045,(R u18 Z1077 18)⟩,⟨(R u82 Z1316 82),(R Z2933 u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1390 u95 95) u123 123),(R u63 Z3019 63),(R u65 Z116 65)⟩,⟨Z519,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3641,Z519⟩,⟨(R u82 Z902 82),(R Z2193 u171 171),Z3969,(R u82 Z902 82)⟩,⟨(R u119 Z1159 119),(R u100 Z2690 100),Z4097,(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1424,(R Z3096 u188 188),(R u65 Z233 65)⟩,⟨Z556,Z1790,Z3897,Z556⟩,⟨Z963,(R u100 Z2257 100),Z3995,Z963⟩,⟨Z1210,Z2767,Z4143,Z1210⟩⟩,⟨⟨Z332,Z1446,(R u63 Z3233 63),Z332⟩,⟨(R u93 Z658 93),(R u109 Z1893 109),Z3921,(R u93 Z658 93)⟩,⟨(R u82 Z1010 82),Z2488,Z4028,(R u82 Z1010 82)⟩,⟨(R u93 Z1262 93),Z2871,(R Z4166 u126 126),(R u93 Z1262 93)⟩⟩,⟨⟨(R Z404 u80 80),(R u93 Z1527 93),Z3324,(R Z404 u80 80)⟩,⟨Z783,(R u100 Z2044 100),(R Z3944 u78 78),Z783⟩,⟨(R u82 Z1107 82),(R (R Z2620 u55 55) u179 179),(R Z4049 u126 126),(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),Z2948,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1397,(R u63 Z3029 63),(R u65 Z128 65)⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),Z3756,Z541⟩,⟨(R u82 Z910 82),Z2211,Z3977,(R u82 Z910 82)⟩,⟨(R u119 Z1168 119),Z2700,Z4108,(R u119 Z1168 119)⟩⟩,⟨⟨Z244,Z1428,(R (R Z3119 u123 123) u128 128),Z244⟩,⟨Z560,(R u100 (R u98 Z1828 98) 100),Z3903,Z560⟩,⟨Z969,(R u112 (R u100 Z2267 100) 112),Z4010,Z969⟩,⟨Z1214,(R u127 (R u119 Z2834 119) 127),Z4154,Z1214⟩⟩,⟨⟨Z340,(R u93 Z1490 93),(R u63 Z3239 63),Z340⟩,⟨(R u109 (R u93 Z664 93) 109),Z1958,Z3926,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1048 u29 29),(R (R Z2537 u97 97) u114 114),Z4032,(R Z1048 u29 29)⟩,⟨(R u93 Z1273 93),(R (R Z2883 u55 55) u184 184),(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z1562 63),Z3491,(R u65 Z434 65)⟩,⟨Z791,(R u112 Z2057 112),(R Z3950 u78 78),Z791⟩,⟨(R u82 Z1115 82),(R u119 Z2633 119),Z4071,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1366 u155 155),Z2977,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),Z1606,Z3519,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,(R Z3959 u78 78),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1130,Z2652,Z4077,Z1130⟩⟩,⟨⟨(R u100 Z186 100),Z1402,(R u63 Z3037 63),(R u100 Z186 100)⟩,⟨Z546,Z1763,Z3823,Z546⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),Z3983,Z935⟩,⟨Z1184,(R u119 Z2738 119),(R Z4113 u126 126),Z1184⟩⟩,⟨⟨Z309,Z1437,(R u63 Z3126 63),Z309⟩,⟨(R Z612 u80 80),(R u100 (R u98 Z1839 98) 100),Z3913,(R Z612 u80 80)⟩,⟨(R u82 Z997 82),(R u109 Z2320 109),(R Z4015 u126 126),(R u82 Z997 82)⟩,⟨Z1223,(R u127 (R u119 Z2846 119) 127),Z4159,Z1223⟩⟩,⟨⟨Z345,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z345⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u119 Z1994 119),Z3936,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1064 93),(R u34 (R u18 Z2560 18) 34),Z4039,(R u93 Z1064 93)⟩,⟨(R u18 Z1290 18),Z2930,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1375,(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R Z1631 u160 160),Z3582,(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2131 34),Z3964,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2678,Z4091,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1418,(R Z3092 u188 188),(R u65 Z226 65)⟩,⟨Z551,(R u100 Z1780 100),Z3868,Z551⟩,⟨Z952,(R u112 (R u100 Z2254 100) 112),Z3989,Z952⟩,⟨Z1191,(R Z2751 u125 125),Z4121,Z1191⟩⟩,⟨⟨Z329,Z1441,(R (R Z3200 u46 46) u190 190),Z329⟩,⟨(R Z617 u80 80),Z1852,(R Z3917 u126 126),(R Z617 u80 80)⟩,⟨(R u82 Z1007 82),(R u63 Z2402 63),Z4020,(R u82 Z1007 82)⟩,⟨Z1231,(R u127 (R u119 Z2852 119) 127),Z4163,Z1231⟩⟩,⟨⟨(R Z400 u80 80),Z1514,(R u63 Z3269 63),(R Z400 u80 80)⟩,⟨Z779,Z2011,(R Z3940 u78 78),Z779⟩,⟨(R u18 Z1083 18),(R (R Z2615 u55 55) u179 179),Z4046,(R u18 Z1083 18)⟩,⟨(R u82 Z1319 82),(R Z2934 u185 185),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1392 u95 95) u123 123),(R u63 Z3023 63),(R u65 Z125 65)⟩,⟨Z522,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3661,Z522⟩,⟨(R u82 Z903 82),(R Z2195 u171 171),Z3970,(R u82 Z903 82)⟩,⟨Z1161,Z2691,Z4099,Z1161⟩⟩,⟨⟨(R u65 Z237 65),Z1425,Z3111,(R u65 Z237 65)⟩,⟨Z557,Z1792,Z3899,Z557⟩,⟨Z964,(R u100 Z2258 100),Z3996,Z964⟩,⟨Z1211,Z2768,Z4147,Z1211⟩⟩,⟨⟨Z333,(R u93 Z1478 93),(R u63 Z3235 63),Z333⟩,⟨(R u109 Z659 109),(R u109 Z1898 109),Z3922,(R u109 Z659 109)⟩,⟨(R u82 Z1011 82),Z2499,Z4029,(R u82 Z1011 82)⟩,⟨Z1264,Z2878,(R Z4167 u126 126),Z1264⟩⟩,⟨⟨(R Z405 u80 80),(R u93 Z1528 93),Z3328,(R Z405 u80 80)⟩,⟨Z785,(R u112 Z2046 112),(R Z3946 u78 78),Z785⟩,⟨(R u82 Z1108 82),(R u119 Z2621 119),Z4065,(R u82 Z1108 82)⟩,⟨(R u82 Z1328 82),Z2958,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1398,(R u63 Z3030 63),(R u65 Z129 65)⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z3765,Z542⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2217 u111 111) u123 123),Z3978,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u119 Z1171 119),Z2709,Z4109,(R u119 Z1171 119)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1429,(R (R Z3120 u123 123) u128 128),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z562,(R u100 (R u98 Z1829 98) 100),Z3904,Z562⟩,⟨(R u18 Z971 18),(R u112 Z2268 112),Z4011,(R u18 Z971 18)⟩,⟨Z1215,(R u127 (R u119 Z2837 119) 127),Z4155,Z1215⟩⟩,⟨⟨Z341,(R (R u93 Z1494 93) u95 95),(R u63 Z3240 63),Z341⟩,⟨Z724,(R (R Z1979 u55 55) u167 167),Z3928,Z724⟩,⟨(R u93 Z1051 93),(R (R Z2538 u97 97) u114 114),(R Z4033 u126 126),(R u93 Z1051 93)⟩,⟨(R u93 Z1274 93),(R (R Z2884 u55 55) u184 184),(R u93 Z1274 93),(R u93 Z1274 93)⟩⟩,⟨⟨(R u65 Z437 65),(R u63 Z1563 63),Z3493,(R u65 Z437 65)⟩,⟨Z794,Z2064,(R Z3955 u78 78),Z794⟩,⟨(R u82 Z1119 82),Z2636,Z4073,(R u82 Z1119 82)⟩,⟨Z1341,(R Z2963 u125 125),Z1341,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
