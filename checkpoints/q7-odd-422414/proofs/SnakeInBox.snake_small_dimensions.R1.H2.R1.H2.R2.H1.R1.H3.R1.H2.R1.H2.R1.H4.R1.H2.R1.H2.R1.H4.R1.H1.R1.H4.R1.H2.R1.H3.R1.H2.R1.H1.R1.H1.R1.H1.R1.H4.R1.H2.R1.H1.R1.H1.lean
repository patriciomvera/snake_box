import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2399986 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1982578) (lf 141838208024582) (lf 141838208024582)) (lf 792729753094504590) (lf 132505178579089) (lf 2039929)) (node (lf 113811198713999) (lf 16443154581) (lf 53332287348809) (lf 3211569)) (node (lf 10330573028833030750228) (lf 35738222010401) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 127005875298439) (lf 58829174300683) (lf 15906726059) (lf 119858445107246))) (node (node (lf 11208351879) (lf 62126769446929) (lf 63228026183699) (lf 136904768684216)) (node (lf 114908697059469) (lf 101167352135830) (lf 136904298930389) (lf 3375425)) (node (lf 121508719730829) (lf 178126521466952) (lf 16242229475) (lf 3473779)) (node (lf 11879653513) (lf 7315529805) (lf 1974385) (lf 119859653066816))) (node (node (lf 9597722763) (lf 132504104607889) (lf 6241853525) (lf 3293443)) (node (lf 12013723795) (lf 8120705081) (lf 121510733439131) (lf 3440975)) (node (lf 35736342732817) (lf 113812943986823) (lf 127558852591782) (lf 3441023)) (node (lf 129204361715851) (lf 12322848423588720590862) (lf 132506990543024) (lf 1687630))) (node (node (lf 918828892453707914) (lf 100067639189650) (lf 12617996333166656897046) (lf 3522845)) (node (lf 5838659603) (lf 172627352502298) (lf 123709890977949) (lf 3244381)) (node (lf 56628540153895) (lf 14564270279) (lf 136904835915945) (lf 1179664)) (node (lf 11879686285) (lf 62128917192781) (lf 16309313715) (lf 128657893703776)))) (node (node (node (lf 9799024774) (lf 96218677297294) (lf 132506252353681) (lf 13872528070710125199416)) (node (lf 11745222791) (lf 31339772796951) (lf 5973401673) (lf 3408183)) (node (lf 6107144219) (lf 11806492703664571351088) (lf 123709823844560) (lf 3506539)) (node (lf 1384489) (lf 129206509478091) (lf 15772246187) (lf 1425454))) (node (node (lf 13356032135) (lf 132503030849709) (lf 133604958691475) (lf 16242262234)) (node (lf 936845489248256136) (lf 35737953558581) (lf 1117012018962530504) (lf 3522881)) (node (lf 990895282651873420) (lf 14228750536) (lf 57731273252903) (lf 3342709)) (node (lf 15637749897) (lf 14832738507) (lf 62129454063665) (lf 131954281152576))) (node (node (lf 11476787339) (lf 1466419) (lf 14564368595) (lf 3482023)) (node (lf 14161436819) (lf 136902151184567) (lf 14698504347) (lf 3359063)) (node (lf 6509830161) (lf 127007486173319) (lf 62129454243913) (lf 85771570872336)) (node (lf 1417261) (lf 114912858267791) (lf 64329148424243) (lf 128657222615126))) (node (node (lf 43431850270727) (lf 7852171315) (lf 119311441748119) (lf 3260709)) (node (lf 47832446984199) (lf 4362575925) (lf 1008927827197329564) (lf 3490145)) (node (lf 56628540137479) (lf 15638077641) (lf 1080992019110232232) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 62127843385361) (lf 2007157) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 35737416622121) (lf 1728595) (lf 136905641238745)) (node (lf 7600842263877932630150) (lf 1396146674501828630) (lf 66526963769417) (lf 3522871)) (node (lf 10537361547) (lf 106115557171377) (lf 123709823844560) (lf 3342701)) (node (lf 3825606697) (lf 129206509461643) (lf 62129722712109) (lf 123157516910646))) (node (node (lf 92368641532038) (lf 106114751783057) (lf 981902380739747986) (lf 8658034785)) (node (lf 5570224147) (lf 66524816023607) (lf 51133398278219) (lf 3227973)) (node (lf 10335993998) (lf 56630687899719) (lf 1612345298024710182) (lf 3449251)) (node (lf 7181017131) (lf 14027432077) (lf 13577380161131920359472) (lf 117661569302606))) (node (node (lf 13624500363) (lf 63225475784723) (lf 16443449557) (lf 3211535)) (node (lf 3557007381) (lf 864792845495992488) (lf 53332555817037) (lf 3490135)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 66528037642281) (lf 113259361976336)) (node (lf 4094042157) (lf 114363102445710) (lf 1666395090623021106) (lf 123159932829786))) (node (node (lf 9961593089371192508422) (lf 12416622771) (lf 972895731106496662) (lf 3211559)) (node (lf 12282159239) (lf 4094009373) (lf 6510338135) (lf 3309923)) (node (lf 100617059377319) (lf 15638012041) (lf 59930564976683) (lf 128653330300956)) (node (lf 25841409253391) (lf 114912858316945) (lf 1675403390463148084) (lf 1884262)))) (node (node (node (lf 9597689991) (lf 62125695688721) (lf 63227623530515) (lf 136905574121688)) (node (lf 44532435656719) (lf 101717107957911) (lf 136903762043093) (lf 3473723)) (node (lf 981870491076804746) (lf 12953551024) (lf 194621209362531) (lf 3482023)) (node (lf 12416524455) (lf 5436448843) (lf 132507057873069) (lf 136351656640566))) (node (node (lf 2885804043) (lf 132504104607917) (lf 1744981) (lf 8657838145)) (node (lf 10403094675) (lf 4362543157) (lf 12765570287955625000986) (lf 3342663)) (node (lf 10335993998) (lf 56630687883271) (lf 127008828350631) (lf 3416479)) (node (lf 10994736874783114616842) (lf 8707854109071898132620) (lf 132506789224625) (lf 128656685744206))) (node (node (lf 112709673787531) (lf 11289920813158069854226) (lf 9003002018649834406036) (lf 3375385)) (node (lf 116558702747794) (lf 1116998273120764072) (lf 53332555767837) (lf 3440987)) (node (lf 12081004712) (lf 5973352521) (lf 136905372803303) (lf 126453501706256)) (node (lf 11879686315) (lf 53331750412361) (lf 134706483716307) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 12416622741) (lf 118211594469526) (lf 3440943)) (node (lf 963870385950048390) (lf 105565801250972) (lf 6376054863) (lf 3457383)) (node (lf 127005875314855) (lf 58829174317131) (lf 1630361895557480490) (lf 100067235512366)) (node (lf 1360112928808026126) (lf 123709085573265) (lf 136905641074869) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 2031736) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 132506252353737) (lf 66528306077753)) (node (lf 11745222795) (lf 9002857885867424759956) (lf 66526963769431) (lf 3162419)) (node (lf 10330573028833030750216) (lf 35738221944865) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 819750800968704134) (lf 58829979607051) (lf 130307900137643) (lf 123156980039726))) (node (node (lf 13355835527) (lf 91882494582086001678942224) (lf 120410953392339) (lf 1990891)) (node (lf 792713258540826760) (lf 101167352037526) (lf 136904298930377) (lf 3440961)) (node (lf 846763051944411276) (lf 1679561) (lf 16242262243) (lf 3539315)) (node (lf 15637815465) (lf 5436448781) (lf 62129722695729) (lf 123158187999296))) (node (node (lf 10403029131) (lf 7084346957107568115856) (lf 7852466261) (lf 3326211)) (node (lf 14161207443) (lf 106115288719541) (lf 14832853195) (lf 3457359)) (node (lf 53328528777233) (lf 127008023060679) (lf 127008761233574) (lf 3473791)) (node (lf 95669055742090) (lf 12322848423038629232654) (lf 132506722107568) (lf 119861129461846))) (node (node (lf 1171471) (lf 133052988022930) (lf 12617996333166656798742) (lf 3178789)) (node (lf 3691175943) (lf 172627352436762) (lf 123709890928797) (lf 3318163)) (node (lf 30239724199943) (lf 15638012103) (lf 136905372803273) (lf 100066027552796)) (node (lf 15906250925) (lf 62127843418129) (lf 16309182643) (lf 131956428636256)))) (node (node (node (lf 1105927) (lf 1450033) (lf 8265082710607389065360) (lf 13872528070710125068344)) (node (lf 13892706439) (lf 31339772698647) (lf 8120901719) (lf 3424567)) (node (lf 6107127827) (lf 11806492703664571351072) (lf 15101296856) (lf 3178861)) (node (lf 3288670247) (lf 120410282221707) (lf 1062978719843958954) (lf 105565330604086))) (node (node (lf 1140924423) (lf 106114751783081) (lf 133605361377491) (lf 1056863)) (node (lf 936845489248239752) (lf 66524279136309) (lf 1117015867454570696) (lf 3547567)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1612345848116297798) (lf 3252619)) (node (lf 1400875) (lf 15906480331) (lf 13577380161132188991568) (lf 133053792796736))) (node (node (lf 13624270987) (lf 3691421747) (lf 14832804051) (lf 3514795)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 990912328639266970) (lf 3408215)) (node (lf 6510092321) (lf 127008023044231) (lf 66527500755017) (lf 95667175669776)) (node (lf 3288703019) (lf 113813078204559) (lf 1666395641519816786) (lf 131955757547606))) (node (node (lf 43433863553039) (lf 4094107701) (lf 119311441649815) (lf 3309861)) (node (lf 12282159251) (lf 4362575917) (lf 1008927827197264028) (lf 3514795)) (node (lf 10846928735012546469894) (lf 14027399305) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 1433647) (lf 62128917192721) (lf 66528306159701) (lf 131956831289446)))) (node (node (node (lf 2617434119) (lf 62125695688745) (lf 50033618231379) (lf 136905641238713)) (node (lf 1187857) (lf 1396146674501730326) (lf 6510288969) (lf 3359035)) (node (lf 14698127515) (lf 106115490054320) (lf 1859683) (lf 3285391)) (node (lf 7046832169) (lf 981897982156300426) (lf 1639370194860736556) (lf 126456051843126))) (node (node (lf 109962438189190) (lf 132504104607919) (lf 1089988771796639890) (lf 8658034753)) (node (lf 3422773267) (lf 3825655849) (lf 51133398278171) (lf 3293509)) (node (lf 1261718) (lf 56630687948871) (lf 128108608643271) (lf 3539321)) (node (lf 3154468875) (lf 15906611405) (lf 132507057856721) (lf 119860592590926))) (node (node (lf 15944059559947) (lf 3691405331) (lf 14564368533) (lf 3375377)) (node (lf 5704491029) (lf 1116998273120780468) (lf 53332555816989) (lf 3539287)) (node (lf 1417385) (lf 1646665) (lf 13282160193960348811304) (lf 117657408552976)) (node (lf 3288702989) (lf 113813011087502) (lf 16443662563) (lf 126458467762266))) (node (node (lf 9731956875) (lf 12685058227) (lf 118761685926038) (lf 3244331)) (node (lf 14429642887) (lf 106115557138589) (lf 6510338127) (lf 3342691)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 1360113478899417126) (lf 123709085573321) (lf 1675405039931916340) (lf 131957099724906)))) (node (node (node (lf 11208302727) (lf 62126769446957) (lf 63228026216531) (lf 136905574121656)) (node (lf 44533509529617) (lf 101717107859607) (lf 123709622509769) (lf 3506491)) (node (lf 1286173) (lf 12953518256) (lf 194621209395299) (lf 3539313)) (node (lf 11342766217) (lf 6241755211) (lf 132507057627309) (lf 1490998))) (node (node (lf 5033287691) (lf 132503030833297) (lf 6241820755) (lf 3162371)) (node (lf 12013707411) (lf 66524816023605) (lf 12765570287955624935450) (lf 3342667)) (node (lf 2214830097) (lf 12027736546106405347334) (lf 127558852821190) (lf 3359103)) (node (lf 96218878664843) (lf 1695823) (lf 132506990739664) (lf 131955220676686))) (node (node (lf 112710479093899) (lf 100617462112403) (lf 1761367) (lf 3490073)) (node (lf 116560313360530) (lf 4094058539) (lf 12839352759550854397980) (lf 3473755)) (node (lf 1368103) (lf 7047094345) (lf 132506789404873) (lf 128652524994576)) (node (lf 12684992683) (lf 62128917192783) (lf 134706483716275) (lf 136354072559706))) (node (node (lf 113809185431687) (lf 16443187381) (lf 1777753) (lf 3457327)) (node (lf 5972877333) (lf 103915929829532) (lf 1843297) (lf 3506535)) (node (lf 100617059360903) (lf 58829979623499) (lf 15906726115) (lf 105564793733166)) (node (lf 97318524510351) (lf 132505178595473) (lf 136355885498548) (lf 136355548954736))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 123709085524113) (lf 66527500640313)) (node (lf 13892706443) (lf 1499191) (lf 6510288983) (lf 3391797)) (node (lf 1269787) (lf 35737953509409) (lf 106390194929469984315408416) (lf 3391851)) (node (lf 1035923583082487942) (lf 12175328513094859710474) (lf 15772442827) (lf 131953073193006))) (node (node (lf 11208417415) (lf 106114751783085) (lf 133605092925651) (lf 1990875)) (node (lf 936828446616682632) (lf 100617260679318) (lf 1008925627905638600) (lf 3473729)) (node (lf 990878240020267148) (lf 1745097) (lf 1892455) (lf 3277173)) (node (lf 12416524425) (lf 7315628109) (lf 70926084186193) (lf 126456722931776))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 5973385237) (lf 3350935)) (node (lf 12013756563) (lf 136901614297269) (lf 14698569931) (lf 3490127)) (node (lf 53330676293661) (lf 127008023109831) (lf 1908841) (lf 3506559)) (node (lf 128654538801323) (lf 114912858300615) (lf 1085497268139327664) (lf 123159664394326))) (node (node (lf 25839664226315) (lf 1482805) (lf 12617996332616565440534) (lf 3195173)) (node (lf 5838921751) (lf 172626681348122) (lf 123709890863261) (lf 3375457)) (node (lf 56628540203047) (lf 13490512009) (lf 136905372803241) (lf 105563585773596)) (node (lf 12684992653) (lf 62128917192777) (lf 133605898215603) (lf 136354475212896)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 8855378520966094717072) (lf 13872496542763149099064)) (node (lf 113811198697607) (lf 11437233557518980268054) (lf 66526963769429) (lf 3473719)) (node (lf 6107127819) (lf 11806492703664571285536) (lf 15101296848) (lf 3244397)) (node (lf 3825541159) (lf 129207314800843) (lf 1941613) (lf 113261912113206))) (node (node (lf 2751602697) (lf 97318524493969) (lf 120410953375891) (lf 25636634718)) (node (lf 1204243) (lf 35737953558569) (lf 1117015867454554312) (lf 3178821)) (node (lf 990895282651824268) (lf 47834058006599) (lf 1612345848116297766) (lf 3375481)) (node (lf 3154485291) (lf 14832771277) (lf 13577380161132188991536) (lf 136352327729216))) (node (node (lf 11476885643) (lf 3557187603) (lf 16443416787) (lf 3547567)) (node (lf 1946329107) (lf 136902151184565) (lf 1810525) (lf 3424599)) (node (lf 53330676293649) (lf 963883583378350214) (lf 66527500754985) (lf 100065222246416)) (node (lf 4094009387) (lf 114363102478534) (lf 1666395641519816754) (lf 136353804124246))) (node (node (lf 43433863536651) (lf 3825639445) (lf 118211661586583) (lf 3326245)) (node (lf 14429642899) (lf 4362575901) (lf 995415378645057692) (lf 3539297)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 1117024664621220008) (lf 123155772080156)) (node (lf 26941189349391) (lf 123709085573325) (lf 66528306159669) (lf 133056342933606)))) (node (node (node (lf 4764917767) (lf 35737416622097) (lf 63227757764691) (lf 136905641107641)) (node (lf 44531361898505) (lf 1396146124410372118) (lf 8120967257) (lf 3391803)) (node (lf 14698111123) (lf 106115490054320) (lf 63229100089443) (lf 3375473)) (node (lf 7046897705) (lf 1053962173263995018) (lf 1639371844329504812) (lf 128655075131446))) (node (node (lf 1138699) (lf 132503030849681) (lf 1089990970819895442) (lf 8657969249)) (node (lf 5570256915) (lf 66524279136297) (lf 51133398212635) (lf 3342661)) (node (lf 1261710) (lf 47834057990151) (lf 128108608643239) (lf 3187075)) (node (lf 7181033515) (lf 14832738445) (lf 132507057856689) (lf 123159127523406))) (node (node (lf 24740957921293) (lf 7717969971) (lf 16443482325) (lf 3490065)) (node (lf 99516339626131) (lf 1116994424628740264) (lf 51133398294557) (lf 3359067)) (node (lf 1482921) (lf 5436416071) (lf 13282196222757367775272) (lf 119856431841296)) (node (lf 7315267629) (lf 1712209) (lf 16443662547) (lf 128657491050586))) (node (node (lf 96216999387275) (lf 16443154611) (lf 972895731106496662) (lf 3359023)) (node (lf 14429905047) (lf 106115557073053) (lf 6376087639) (lf 3408231)) (node (lf 127005338443943) (lf 1663051) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 1360113478899417102) (lf 132505178595529) (lf 136905641320661) (lf 136355146301546)))) (node (node (node (lf 13355786375) (lf 35737416572945) (lf 50033618214931) (lf 136905573990584)) (node (lf 82209907429036952849072140) (lf 100617327796375) (lf 136904298930391) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 630857) (lf 133606435250403) (lf 3391859)) (node (lf 15637749927) (lf 7315497035) (lf 130307833036972) (lf 113262583201856))) (node (node (lf 2885902347) (lf 106114751733905) (lf 7852433491) (lf 3187075)) (node (lf 14161191059) (lf 4362543145) (lf 12765570287405265141786) (lf 3359055)) (node (lf 4362346525) (lf 118211393167559) (lf 127558852821158) (lf 3383707)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 132506990739632) (lf 133054732320846))) (node (node (lf 774704907479523466) (lf 133602945179827) (lf 48934106488855) (lf 3522841)) (node (lf 1237015) (lf 3422904347) (lf 123709890978005) (lf 3490139)) (node (lf 30239724216359) (lf 7047159881) (lf 132506789404841) (lf 131951059927056)) (node (lf 15906218155) (lf 53331750412305) (lf 134706483585203) (lf 1785946))) (node (node (lf 11745239183) (lf 12685058197) (lf 53332287348821) (lf 3506479)) (node (lf 3825475607) (lf 1581121) (lf 106390194929471084095537232) (lf 3539303)) (node (lf 127005875364007) (lf 58829979639883) (lf 130307900334251) (lf 113261375242286)) (node (lf 97318524477583) (lf 132506252353741) (lf 134706416484532) (lf 1966192))))) (node (node (node (node (lf 1204363) (lf 96768768655502) (lf 132505178546321) (lf 13872528070710125199448)) (node (lf 113811198697611) (lf 31339772796967) (lf 66526426882121) (lf 3359031)) (node (lf 50029725442067) (lf 11806208974138999439392) (lf 123709890961617) (lf 3457387)) (node (lf 1035927981128999046) (lf 120410416455883) (lf 15772442795) (lf 136351119769646))) (node (node (lf 13355901063) (lf 97318524526737) (lf 118211795902611) (lf 1925339)) (node (lf 936845489248256140) (lf 1515577) (lf 1117015867454570708) (lf 3506497)) (node (lf 990895282651873428) (lf 1745101) (lf 57731273482279) (lf 3309941)) (node (lf 15637881001) (lf 14027432139) (lf 70926084186161) (lf 128655746220096))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 7852499029) (lf 3449251)) (node (lf 14161240211) (lf 106115288719529) (lf 14698569883) (lf 3539279)) (node (lf 4362346513) (lf 118211393151111) (lf 66528037642343) (lf 3539327)) (node (lf 128654404575370) (lf 114912858300559) (lf 1990771) (lf 126458199326806))) (node (node (lf 25839664226311) (lf 3825639475) (lf 119311441748167) (lf 3227941)) (node (lf 47832446984211) (lf 1548349) (lf 1008927827197329612) (lf 3440993)) (node (lf 56628003266567) (lf 14564335817) (lf 1117024664621465768) (lf 113260167282716)) (node (lf 15906349229) (lf 53331750363153) (lf 1099011914909499570) (lf 1835104)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 8855446076609772716176) (lf 13872528070709319761976)) (node (lf 13892968591) (lf 1396146674501828646) (lf 6510288981) (lf 3506487)) (node (lf 10537361555) (lf 11806492703664302850080) (lf 15101264080) (lf 3309933)) (node (lf 7046766631) (lf 120410416439435) (lf 62129722712141) (lf 119858981978166))) (node (node (lf 4899086345) (lf 132503030849705) (lf 133605092909203) (lf 8658034801)) (node (lf 1812127763) (lf 4362543159) (lf 1794139) (lf 3195205)) (node (lf 10403111055) (lf 56630151028807) (lf 1612345848116068390) (lf 3424633)) (node (lf 58827026571307) (lf 15906513101) (lf 13577380161132188794928) (lf 1572928))) (node (node (lf 13624369291) (lf 7717953587) (lf 14832836821) (lf 3383707)) (node (lf 46732801122323) (lf 136902151184553) (lf 53332555817045) (lf 3473751)) (node (lf 434217) (lf 1035941177416278150) (lf 66528037642313) (lf 105562780467216)) (node (lf 7315234859) (lf 114363102478478) (lf 1666395641519685682) (lf 1753174))) (node (node (lf 43433863536647) (lf 93091568025198314593337364) (lf 118761685926086) (lf 3162407)) (node (lf 118209782145171) (lf 4094074909) (lf 6510338139) (lf 3162467)) (node (lf 10847144912192706764806) (lf 14564270217) (lf 1925227) (lf 126454307012636)) (node (lf 26941189316623) (lf 132505178595533) (lf 66528305913909) (lf 136354877866086)))) (node (node (node (lf 4765048839) (lf 62126769446959) (lf 63228026200147) (lf 136904835801273)) (node (lf 26940249612303) (lf 101717107957927) (lf 123709622509781) (lf 3440955)) (node (lf 14698111115) (lf 12953551032) (lf 194620672491619) (lf 3457393)) (node (lf 11879653543) (lf 1679437) (lf 132507057873101) (lf 131953610063926))) (node (node (lf 1812062219) (lf 106114751766673) (lf 1089990970954113170) (lf 8657969217)) (node (lf 10134659219) (lf 8120639543) (lf 12765570287955625001034) (lf 3162439)) (node (lf 1228942) (lf 56630151012359) (lf 128108608413863) (lf 3219847)) (node (lf 7181000715) (lf 15906480269) (lf 132507057660081) (lf 126457662455886))) (node (node (lf 95117487743115) (lf 7717937171) (lf 14832803989) (lf 3522833)) (node (lf 117108525670547) (lf 1116998273120780456) (lf 51133398229021) (lf 3391835)) (node (lf 1482925) (lf 7047028807) (lf 13282196226605859799080) (lf 123154966773776)) (node (lf 7315365933) (lf 53331750412365) (lf 16443662515) (lf 131956025983066))) (node (node (lf 9731956871) (lf 12685090997) (lf 118761685827734) (lf 3408175)) (node (lf 118209782145159) (lf 105565801316508) (lf 6376087631) (lf 3424615)) (node (lf 100616656707719) (lf 50033081294923) (lf 1630362445917274154) (lf 1277980)) (node (lf 1360113478899384334) (lf 132506252353743) (lf 136905641320629) (lf 1917034)))) (node (node (node (lf 10134610055) (lf 62126769446953) (lf 63227757748243) (lf 1121530463204868280)) (node (lf 82209907429036952849072136) (lf 101167352135846) (lf 136903762043081) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 696393) (lf 15705358563) (lf 3424627)) (node (lf 12416589993) (lf 6241787981) (lf 131957301805228) (lf 117660629778496))) (node (node (lf 5033385995) (lf 132504104607913) (lf 5704933397) (lf 3195139)) (node (lf 10403111059) (lf 66524816023593) (lf 14832853203) (lf 3408207)) (node (lf 6509830173) (lf 127007486189767) (lf 1044962122311188646) (lf 3408255)) (node (lf 129204227498123) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 12617996333166656897094) (lf 3490077)) (node (lf 3691175955) (lf 172627352502314) (lf 123709890977997) (lf 3539291)) (node (lf 56628003282983) (lf 14027399367) (lf 136904835915977) (lf 136349106503696)) (node (lf 12685025453) (lf 62127843434513) (lf 16309313747) (lf 126458870415456))) (node (node (lf 13892722831) (lf 16443220149) (lf 66526426882133) (lf 3522863)) (node (lf 5972959255) (lf 35738222010417) (lf 106390194929471084095537184) (lf 3211625)) (node (lf 127005338427527) (lf 50033081278475) (lf 15906726091) (lf 117659421818926)) (node (lf 96218744414351) (lf 123709085556881) (lf 136355885252788) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201610c82210ef5 0x20143a582170e9d 0x20161b383288e97 0x201e1e9835f079d) (w 0x19e2404c74b0b61 0x203637b880b8e62 0x1f8a407c73d0d41 0x1aa2408c7fb092a)) (q (w 0x12543ef46a98c9a 0x1cc439748138fde 0x14ea351c6a30e5f 0x1cf433a48158a3a) (w 0x193c39d862c8ceb 0x205e39e86e48c9f 0x1b9440cc73d0e75 0x2076281881b8c5a))) (q (q (w 0x1be2349c73d0d25 0x2086298881f8c92 0x18b440cc8190e59 0x209615382a09047) (w 0xf42413c19d0ad9 0xe9c4024829803e 0x1c52416c3d11057 0x20c639d882f8e7a)) (q (w 0x199c419c72b0e19 0x1ac241ac1510b26 0x20ce19085931066 0x7ca32ac6eb0ca9) (w 0x134c3b9483782ca 0x1d1431648398fae 0x20f617687729077 0x20fe27784f10f85)))) (q (q (q (w 0x20fc3e284f50fa1 0x20b641683d2907f 0x7d2404c5471011 0x18142d84841836a) (w 0x210e1fc83d08c0b 0x96433187350d05 0x3d409c425982a2 0x2116158828e8d07)) (q (w 0x211e1b185370ad5 0x16f2424c27b0bfd 0xca425c5c3075e 0xd9c23b401b8036) (w 0x9c4130484d86be 0x1a4e34986a0909f 0x20aa428c5590b79 0x5f429e48538892))) (q (q (w 0x215e1fb850e90ab 0x2242cc08f0269 0x1ba242dc7890106 0x217635386e98dd6) (w 0xc6a361c7190d85 0x100c287485f847e 0x1b1637586c490c3 0x191c34548638cfa)) (q (w 0x219e39e86d490cb 0x1a52434c64b0d35 0x21a436e486b8e72 0x1f7427a87ce90d3) (w 0x21be0ef82fa90db 0x1ad2438c3170636 0x21ce33683210c8a 0xf3243ac3f30651))))) (q (q (q (q (w 0x137c43a4877868a 0x1d063a0862c90f3 0x80a43dc1e30631 0x23c3d9487d82fa) (w 0x13e43e1487f8f02 0x2143d9488189ee 0x192433d48838012 0x221e35281f7110b)) (q (w 0x222600480850f69 0x1f12445c0850011 0x1e0a446c4f309f2 0xa4a3c1c7b5011e) (w 0x23c3bf488f854e 0x1e0e3c184f10f62 0x22448c3ed0651 0x225608a8893822e))) (q (q (w 0x1a84343c73d0d0d 0x1a3a44cc293112f 0x1cc4366464b8c96 0x1b2639e86c88d9b) (w 0x193438d489b8e5a 0x1c643a1471b8b62 0x7dc33dc62d0cf6 0x227e326867e913b)) (q (w 0x1b3436048a183ee 0x22960dd82049147 0xa92453c2250631 0x68c30d48a982fa) (w 0x22b626e83289157 0x562457c0850269 0x22ce3c488b1844a 0x1e2245ac08f0409)))) (q (q (q (w 0x22ce45988b78456 0x19b245cc6ad0641 0x1ad4322c1510c8a 0x4d2136c32104da) (w 0x8ac458466d8106 0x22ee42e830c9163 0x4e245ec42d08e5 0x222c3ce48bf8106)) (q (w 0x230e04781389183 0x1a22462c2330629 0x231e14a82e110d6 0x3ac464c1150265) (w 0x233608a80089197 0x1b9439ec73d0d79 0x1b5a468c3c1119f 0x1b2e36588d38e72))) (q (q (w 0x1bdc29748d58972 0x23661fb87fc91af 0x236e3c482330ff9 0x237631786370f59) (w 0x1a2a323c64711ad 0xa9c30e468b9016 0xf3c1d4850c9017 0xc6246bc08f07da)) (q (w 0xea419448df8472 0xa7a470c50d079a 0x238e0be88b104e6 0x822472c17d0a81) (w 0x106c3e948e782fa 0xbb43bb48e98fda 0xc34407873a91d7 0xbb43b748ed8c5a)))))) (q (q (q (q (q (w 0x17040ee820291df 0x14ba478c3f70452 0x109c23948f38a8e 0x16f41b4856a91eb) (w 0x175c13148f78b82 0x1bac3a248f984ea 0xd9c1b685c28e8b 0x23f6324871691f7)) (q (w 0xdce1fa855b06e5 0x103a47fc3af0b3d 0xf42480c325064e 0x55416949038692) (w 0x55c16a42d385ae 0x85418742d782a6 0x854443830e920b 0x1cc438f48878c56))) (q (q (w 0xe52483c6970e3f 0xf441e98909874e 0x24361d7859c9217 0x69c487c5c30b7a) (w 0x244e0cf82429223 0x1fc0b288870ea9 0x13bc3d987a110fe 0x2243fc06309e6)) (q (w 0x5943e949158116 0x59444349178f1e 0x246639c8688910f 0x183a48dc27705f5) (w 0x3b4004491d8e5a 0xb82490c0f3123f 0x7e2491c30b0d26 0x13dc3e849258d16)))) (q (q (q (w 0x1cd431d49278f6a 0x54400086631253 0x24b62f5860a9257 0x1c72497c4950c15) (w 0x6d40fc49318e72 0x1c7439c86f49267 0x18f431d8000926b 0x18f61af83508c77)) (q (w 0xf3a49bc02707a1 0xe3c31ec3d30c7a 0x24ee0ec81c69273 0x1a5449ec7390ced) (w 0x1a4e34982e2927f 0x8fc4a0c2fb0629 0x25160a981551287 0x251e3e084f30fcd))) (q (q (w 0x249c27784f30f65 0x25260b28292924f 0x7e24a5c3f50651 0x193434e494d82ca) (w 0x1a7615b892e8c9b 0x14c2497c0dd0271 0x22c09b494f82ca 0x254e324868c92a3)) (q (w 0x1ec24aac1ab05c5 0xe344abc7b509e2 0xc3a4acc88d107e 0x151c48e495b8562) (w 0xfac10c85b0923b 0x257e2a3860e92bb 0x1a9235ec82f0d79 0xbb449146498c92))))) (q (q (q (q (w 0x192438b46a58c56 0x13402481348c93 0x20be44689568e2f 0x1c1a38ec93d0e39) (w 0x77c10247078e32 0x65c102471983b6 0x1be64a986f89247 0x15da49ec25505c1)) (q (w 0x1ce43824953836a 0x255e1fa83d08e0b 0xb7a4b0c5150af1 0x156c2dd49638c9a) (w 0x2456042891492cb 0x22c44484ef1105 0x1f4a441c9270776 0x1f6a444c7df09de))) (q (q (w 0x137443c48cd919a 0x259e285850f10f3 0x183a4b4c3f70a11 0x2aa4b5c5c30a8a) (w 0x8543ae496d86de 0x7ac10b87858f0a 0x1e163a5878492df 0xa4a4afc62b12bd)) (q (w 0xadc3d6497182b6 0x25d6075813292e7 0x11cc19e84970651 0xd841a7497788f2) (w 0x25ee23c847312f3 0x25f607a88950265 0x25fe24d833d08ed 0xa8237bc7310ded)))) (q (q (q (w 0xf4a398c1850332 0x137c1944981868a 0x261624b850a9307 0x261e012802908f1) (w 0x11cc4c4c44f0651 0xf3a4c5c3ad109a 0x22c460498d811e 0x225409c48c18f3a)) (q (w 0x2646291853a931f 0x91a4c9c1150271 0x214c23b499582ae 0x17040d1856a90a7) (w 0x126c19449978b76 0xd1c23c4999892e 0x267625183289337 0xb6236bc9190dad))) (q (q (w 0x266423b491982a6 0x26862258328933f 0x1864310827b0bf9 0x269626e89829347) (w 0x4ca399c8a10e65 0x31409948a1818e 0x182a4d4c2a5134f 0x45c09a49ab8916)) (q (w 0x1e9a4d7c085135b 0x11ba4d8c7a50a2a 0x266428549b3878a 0x14bc37c8292936b) (w 0x18740d385688df3 0x68c31049b78c32 0x26ee0e082089373 0x21ea448c3f31121))))))) (q (q (q (q (q (q (w 0xf4a43dc8ff03ce 0xfdc1e649bd811e 0x594399895e937f 0x19fe38d867e8e67) (w 0x31438dc7310549 0x270607581330e63 0xc624e1c20b0635 0x9144e2c31b04ee)) (q (w 0x2924e3c15502ae 0x1cc053823d0066 0x449486ac9393 0xbc01586ad8642) (w 0x40408180d3019a 0x9cc18b40d38276 0x24aa494c84f04c2 0x17fa4e5c24b04a6))) (q (q (w 0x112c28549cd84fe 0x86439949cf88e6 0x274e0cf82d493a3 0xca24eac319062e) (w 0x1cc09a49d78806 0x143c1d6850a93b3 0xc8c19384a913b7 0x1ecc27a87b093bb)) (q (w 0x2fc09b48819102 0xc5a4f0c13513bf 0x21cc0a849e3858e 0xc6c0ef831690e7) (w 0x14341b3850a93cb 0x1ee427c87c893cf 0x1d4c27c875093d3 0x1df427c877e93d7)))) (q (q (q (w 0x1f2c27c87ba8efb 0x1f0c08487688eff 0x27b631c87ae8ed3 0x13fa4f7c3610699) (w 0xc9c27548bb9176 0xfac28144e989d2 0x27c6042813689d7 0x18724f9c42b08e5)) (q (w 0xc3a4fac619034e 0x148244bc291112e 0x96c15049f78a72 0x27ee1ff850c93f3) (w 0x206631688190c15 0x1cfa4fec81b09fd 0x1b5c14849ff91a6 0x1b5e20d82550972))) (q (q (w 0xdfe1bb837f0d59 0x28061b4835f0a81 0x1672501c49d08e5 0xb742e84a058766) (w 0x8fc2de4a078af2 0x741b280329413 0x15642e141a5834a 0x107420986ac86cb)) (q (w 0x82c2a285c28827 0x1076160830f0c1e 0x275a4cec4a11339 0x78c50249d787fa) (w 0x162a505c5c30b76 0xd9c4158329075e 0x189c3118434941b 0x29c00c8032941f))))) (q (q (q (q (w 0xd1423c40198156 0x248e49182089423 0x284e0278047079d 0xe14321869f0d75) (w 0x44c09a43858002 0x192e32586d08d77 0xf642814a158522 0x286626689fc942f)) (q (w 0x1b4250dc1970309 0x18b23a2c62d0e8a 0x1ad4190473f8e7e 0x287604281388d6b) (w 0x186250fc08507a5 0x205c27e4a218b66 0x1bac368473b8e76 0xb9432687468da3))) (q (q (w 0x1aac34848178c5a 0x18b414887470d23 0x289607282b71447 0x289e237802708e5) (w 0xf32514c14b13f9 0xc6a515c3cf0046 0x1d0c3164a2d854e 0x28be34882948e87)) (q (w 0x28c6513834f08dd 0x28ae1e68a2b06a1 0x26da519c2cb0c41 0x127428449b7893a) (w 0xa840128184946b 0x20c43164a37853e 0x1acc37187269063 0x14aa393c3210be2)))) (q (q (q (w 0x67c1514a398a8e 0x28f6163829e9477 0x14f251fc0c30541 0x290e2b08a4182f2) (w 0xd32358c6b10641 0x14ec522c53d0052 0x29261a48542948f 0x209e29d88270a85)) (q (w 0x1a5634a87390e7d 0x156430c4a4b85c6 0x293e1c48a2a949b 0x1432528c19d0ad1) (w 0x1acc1904a5387aa 0x29560ea88328d67 0x18b252bc49d1461 0x1bac36e473b8e76))) (q (q (w 0x1b5640786d48dbb 0x287a34ac69505c1 0x206c280480f8722 0x82c1ea85b0943f) (w 0x18b44ff84b894b3 0x1434227850e93ff 0x29761ea873a94b7 0x11ba52fc3330779)) (q (w 0x15642dd4a61868a 0x4cc023813694c7 0x299e157830e94cb 0x6a534c2c90c39) (w 0xbf43c2401b8336 0x1e1622a89cc8337 0x1a721b9c33f06e5 0x20c4dd469d8c62)))))) (q (q (q (q (q (w 0x13ae31a84ea9377 0x22ea471c31111c5 0x190400048bb8c72 0x190e32180008c83) (w 0x542000c63f0001 0x19940a8463f8cc6 0x199633381508cc7 0x542333c66902a1)) (q (w 0x1a1413741518cd6 0xc86357832084df 0x9ba316c7470c59 0x1bac32d426f8e72) (w 0x197e375865e8cb7 0x197232bc6ab0cad 0x1aac330465d8d56 0x19a639a86ee8cc3))) (q (q (w 0x19ba335c7350d6d 0x1cdc000466f8e6a 0x198e39b86628003 0x1992190c7370641) (w 0x1cac35846658e56 0x199e38986668d0b 0x1aca320c6e30c81 0x1a7c32146ab8dc6)) (q (w 0x1a7e0ce88468c87 0x2022357c88d0f05 0x13d436b46b18c5e 0x1ade1be8a5e8d67) (w 0x170a36bc8d30d7d 0x16740f181530ad6 0xa6442746e3932e 0x1bbe266850c8dd7)))) (q (q (q (w 0x1cfa389c2ed0615 0x1534439472b91a6 0x7c07c454b8a96 0x14061871a8e6b) (w 0x1ce632786a08e6f 0xa423a3c4690541 0x41409a47838d22 0xe52423c0631013)) (q (w 0xf441e6888d8096 0x170c0f1859c939b 0x9c09b4a5f8b76 0x29b62fa8a4c94d7) (w 0x44409a80410249 0x29c617a831894df 0x10c2539c739061d 0x9f406d4a758186))) (q (q (w 0x4cc0928129016e 0x9f627289fa816f 0x1a8e18786a30c1d 0x17042dd820b0a8a) (w 0x29e6082892e94ef 0x46253dc0f508ed 0x3ac1504a7d800a 0x282a540c25f14ff)) (q (w 0x9244124a838ab2 0x2a1e0cb829e950b 0x11e2544c42f08f1 0x12845364a8b8696) (w 0x1a419b83c0951b 0x1086210837e951f 0x28b2548c2a7062d 0xd441e84a2d8416))))) (q (q (q (q (w 0xe54549c04b0006 0x2a5e0728460952b 0xdfa54cc0210011 0x154a196c335065a) (w 0x2a6e33186ff8dfe 0x4da54ec04b0011 0x3c409b4a9f80ee 0x2a8e17981589543)) (q (w 0xc5c552c239047e 0x37409b4aa78636 0x16c2555c0631553 0xa9c301831b0416) (w 0xc5c0ef8244955b 0x2ab43074aaf8636 0x1cb430387150e5a 0x2ac606e8132955b))) (q (q (w 0x291a559c2e7062d 0x10442394ab58ab2 0x2ae62cc85bc956f 0x192618786490b61) (w 0x188255dc4a10a15 0x32439b4abd8592 0x4a405c80da8e6f 0x8c23c40b9825a)) (q (w 0x2b061ed873a957f 0xc2a561c6450e21 0x10442374ac58296 0x10d2563c4b70656) (w 0x2b2623b846f0186 0x2b2e1a1855b0a75 0x14ea566c2410631 0xda42de4acf8686)))) (q (q (q (w 0xe6c1de4ad18b82 0x34321439b873e 0x2b4e1e083bd0076 0x136e34286e109b5) (w 0x2a2a370c2410635 0xd842564a8b81ee 0x16c41d28a5495ab 0x11da52ac5470b56)) (q (w 0x19143814ad78656 0x150c1b1853c95b3 0x2b761a5847695b7 0xa8256fc6a1061d) (w 0x275c2864ae1818a 0x2b96199845e95c7 0x2b224c2c98515c5 0x2b22573c32506be))) (q (q (w 0x297a574c3250686 0x13b2575c3230ab6 0xcd41bf4aed8c4a 0x2bbe08484ba866b) (w 0x6e633286730371 0x11da332c0f315b9 0xd8c4d1467381e6 0x2bce164831495e3)) (q (w 0x14f429d80290305 0xa8c138826295eb 0x3c40c08af7854a 0xd0c24f847695f3) (w 0xa9c23d861c8687 0x2bf62b1832895f7 0x2bfe24f84990651 0x291a567c55f159d)))))))) (q (q (q (q (q (q (q (w 0x268a580c53b06c2 0x15645268b0388aa 0x113c1d68804960b 0xc942b189a2900b) (w 0x2c262cb85ba960f 0x268a585c19f02b1 0x172a586c32506d2 0x1872587c7410e3e)) (q (w 0x9fc2fe4b11858a 0x2c560ec82429627 0xa8a210c4170841 0x2b9258bc4790a6e) (w 0x275c5844ae58836 0x2c663a28ae49613 0x2baa588c5f71621 0x17d42528b1b86ce))) (q (q (w 0x2c7e22484a4963b 0x4aa590c1e10259 0x14745674b2381b6 0x2c96334863e959f) (w 0x414593c07f0269 0x2cae2cb83289653 0x28aa596c3450a75 0xcea597c3cd06c2)) (q (w 0x190c1c286b9063a 0x12e400a803f015e 0xc76230845f096e 0xe16076810f0265) (w 0x1a0235cc5f90c39 0x11da111c2230cc6 0xca2340c3471052 0x15640c24829889a)))) (q (q (q (w 0x121454b4b318aca 0x1a0454e83d0952f 0xcea340c34510ee 0x56230845f002a) (w 0xd1434080c308ed 0x106c18e433b94c2 0x1a060778a10863b 0x2a7610d821f0c89)) (q (w 0xc5a133c26704b1 0xea44c44b338592 0x2cd62a285409313 0x11ca59bc391079d) (w 0x16ea59cc42f01de 0x156443b8b3b8756 0xe241e64b3d87de 0x252e1f7894a967f))) (q (q (w 0x297a5a0c2990bcd 0x2d0e19483f50ac6 0x293a5a2c42f08e5 0x67c2e14a4f8646) (w 0x21dc44683d0968f 0x13c09a488d868a 0x9825a5c3d31693 0x9fc18b426184e6)) (q (w 0x2d3e0f38318969b 0x297a5a8c2390b82 0xd8c52f4b3b9676 0xc8c3128623139a) (w 0xea44d04b5387ea 0x2d5e195846296ab 0xc72411c8230c1d 0x13fc37286c910ce))))) (q (q (q (q (w 0x2d662418502863b 0x15e25adc34907a5 0x1fc1e841b7836e 0x2d7e224843496bb) (w 0xd1423b80c314c1 0x31c05f8a1096c3 0x14ec1b6882696c7 0x2d9e03f83ce96cb)) (q (w 0xca20c1c1970305 0x16a41874b69875e 0x1cbc35085030c1e 0x20ec3a0864f0dd2) (w 0x2dae1a083d08b53 0x117a5b6c41b08c1 0x193c48e4b6f8836 0x2dc619589be923b))) (q (q (w 0xf32434c86905c5 0x27325b9c3610986 0x92414f4b7586c2 0x2de608484b896ef) (w 0x1c225bdc4550651 0xecc2dd47098d8a 0x162c3144b7d8652 0x2e062ac853a96ff)) (q (w 0x268a5c1c3ed1339 0xb3c3104b858c4a 0xc5c22a8b12970f 0x11442fe4b138c3a) (w 0x186a5c5c61b1713 0x1fc09b4b8d84fe 0xe8c222826c971f 0x47c08e819103a6)))) (q (q (q (w 0x74e0878008823f 0x13f2136c2c10f31 0x8c410343a391a2 0xf4c1f88394888b) (w 0x11dc224882c87e3 0x74a468c99b068e 0x2cc12c4b918222 0x1394271832884b3)) (q (w 0x2e561d085949727 0xae617482b90615 0x2e5e106821102a1 0x60e01081fd0305) (w 0x8125ccc2350409 0x8a41024b9b8b6e 0x2e7e3128522973b 0x10c25d0c08707a5))) (q (q (w 0x61c1044ba38892 0x106c46a4ba59246 0xa410448d596de 0x260e2278982974f) (w 0x2ea6103893b0411 0x26725d5c1c70405 0x14f25d6c4a11612 0x23c1e84baf82ea)) (q (w 0x29d62248a749763 0x129e25383250955 0x29c2255c3f90a19 0xbcc18b4a71846e) (w 0x85c2a386a29767 0x6a41b880188d47 0x6740c340ab8156 0x4dc0118476976b)))))) (q (q (q (q (q (w 0x2ee60ba8202976f 0x265a5ddc00701f1 0x79402f4bbd8766 0x8225dfc125024e) (w 0xb9c1714bc182b6 0x2c0e58186189787 0xa422e5c9350b95 0x8a447b4bc584aa)) (q (w 0x185c2b54bc782a6 0x2f2e44f81f49793 0x19fe315867f03ed 0x249c464c0ed1191) (w 0x22404786af0012 0x264a357c1eb0106 0x189c5d4499381da 0x45c0048987179b))) (q (q (w 0x1abc41789271326 0x1a4e349830c905f 0x4d449384c7105d 0xabc44b482f8d5e) (w 0x264e44c830e912f 0x225e7cb5f08ed 0x3040044bd181e6 0x2f564d6800897a7)) (q (w 0x25645d44bd78d5e 0x3cc0138025137a 0x2fc09a49598006 0x1abc417895917ae) (w 0xa426489bc97af 0x45c08a8009179a 0x1abc5eb81390993 0x24241e84bcd905e)))) (q (q (q (w 0x1345d44909937a 0x214c1e84bd78412 0x214e1a3899b137a 0xc2a5ecc6af026d) (w 0x18ac17682af1132 0x26f41a28ba49133 0x2409a804f009a 0x2f644ac80f501da)) (q (w 0x1abc4178bcd107e 0x4d407988928d5f 0x10b44bd482f826e 0x2f360e6892a92b3) (w 0xa8a44bc62b112d 0x3cc4294bd982fa 0x1445d24853811e 0x2f6e1e883cf068a))) (q (q (w 0x2d2a5eec2af1325 0x2d8c4414b4b810a 0x2d2c49081370266 0x2f7e41f8927068a) (w 0x248408888990ed5 0x21fc09b813501ba 0x594157814b05fa 0x1abc3c087d1107e)) (q (w 0x1cc243fcbdf1112 0x4dc09988830116 0x20fc49386af01ea 0x27443eb473197be) (w 0x67c0d387db0b86 0xc5a44cc2a7059e 0x54c44c89d185f6 0x179c3ec489982aa))))) (q (q (q (q (w 0xb8429882550a26 0x19e413f886b0dee 0xb9c0fb81590cee 0xc6c18b820b0472) (w 0x2f863c08aaf02ca 0x38c02984d90d59 0xa4c04e8505072e 0x219432a86e915fe)) (q (w 0x152433c867d0fb6 0x86433f81f70e66 0x50c0b2862b07d6 0x18542ff44d988f6) (w 0x1f642f3845104f6 0xa3c29882550a26 0x141615388650dee 0x7dc1058bc90b85))) (q (q (w 0x13643eb85050cf2 0x11ec44c8be1054e 0x11cc195833d0792 0x314063876b08f2) (w 0x1d540998105021e 0x220c03f8921015a 0x20fc4938063010a 0x1abc3c081650fa2)) (q (w 0x21fc3d78bdf1112 0x246a26cc7310f1e 0x8643eb83190b32 0x28c28987550b16) (w 0x2d2c19581a50a62 0x7dc0da820b0faa 0x1340218111129a 0x207c4428135009e)))) (q (q (q (w 0x37415382930d1a 0xc62282c165026e 0x17fe10581ed1786 0x16642db891b0631) (w 0x6d43ea858b10f6 0x14c428985ff03e6 0x14145098b4b0656 0x1a24442881f10d6)) (q (w 0x59415382930d1a 0x41409b80dd0f02 0x4d4027804d0222 0x17fe49f82e28a0b) (w 0x188c3ea81b503e6 0xb9c46382550fb2 0x141418d83170416 0x4d406e8921020a))) (q (q (w 0x21fc3d784d9026e 0x2224398878f02ca 0x249c357878117be 0x13bc3f344d9907e) (w 0x3cc09b44d989b2 0xf2444a81348a0b 0x2a82357c3490cff 0x144c2bc47318116)) (q (w 0x1e0604589028e67 0x5944a6868b0529 0x20fe1b685408d17 0x1f3a43fc3450a85) (w 0x2452441c7e709e2 0x251c26c88831192 0x136444188c9105e 0x66413182a089b3))))))) (q (q (q (q (q (q (w 0x20be57b818502aa 0x57e0b3815f1255 0x162a441c2550b9d 0x103a444c6230a42) (w 0x24c42e7440f875a 0x245644f81f29133 0x299a493c255051d 0xd8c23b4947842e)) (q (w 0x8c4bc494d86da 0x2bda4bcc47908e6 0x2b5a533c82f0042 0x8c2a14ad788f6) (w 0x113c2394bc38042 0x3ac0044bc9884e 0x2eea5f0c0f117bf 0x2f8409c4bbb8006))) (q (q (w 0xb7c0ad8b7697c7 0x2dde44f864d03e6 0xa8c14f80f117a5 0xd061a0895697cb) (w 0x25024abc5590a79 0x6140aa8153032e 0x2506150829f01e2 0x2f9e28784e31121)) (q (w 0x14325f4c4f50fb9 0xcfc41f4beb9312 0x3ac4d382a0907f 0x2fbe012813697db) (w 0x1432595c8fb1655 0x13642858bf19706 0x2fd61d4839497e7 0xd425fbc0c50231)))) (q (q (q (w 0x7a40ac4bf986c6 0x2fee1b0835083d3 0x24aa5fec1110269 0x472029c05300aa) (w 0x173202ac107019a 0x158c2dd40cd8a2a 0x2ffe19983c0820f 0x7e2600c3df0b61)) (q (w 0x59444e467b8cf6 0x301631b87fc9807 0x18b2603c3db077d 0x76c0e3496392c6) (w 0x4da605c2031813 0x11c54c4c0d8112 0x10d254cc2050406 0x2a62260c4c10896))) (q (q (w 0x2240044c0f8452 0x304e1be87a09823 0x304260ac0831821 0x8a410182070376) (w 0x305e56d834c9823 0x30663d283330f3d 0x306e0cf81990405 0x2ea260ec44b0861)) (q (w 0x80260fc209037a 0x1eea610c19f0332 0x1dda611c3dd07d6 0x166447b4c2589a6) (w 0x2a2e5458978984f 0x242614c42b0231 0x1dd24bcc97902fa 0x12543ed4c2b892a))))) (q (q (q (q (w 0x30be4a6856a985b 0x14a618c9d70b85 0x9c41524c33805a 0x2240cc8186986b) (w 0xef261bc2050406 0xec40964c3986fa 0x71a61dc4e50a1a 0x308609a8c21009a)) (q (w 0x4e261ec42f12f5 0xa9261fc0f30112 0xb3c0ac4c4182f6 0x5ec1044c43859a) (w 0x311e2138328988b 0x312603980770011 0x1fc2625cc250fb9 0x13b2626c5ed0a96))) (q (q (w 0x1e4a627c50b13b6 0x1ac3a64c518a2a 0x49c1da805e98a7 0x11ec2874c558246) (w 0xc8c19284ec98af 0x316e0fd831898b3 0x279a62ecc4b0fcd 0xb3c18d4c5f98b2)) (q (w 0x133423d850a98c3 0x315e1ea8c5698c7 0x31965e1817f040d 0xca203cc0790401) (w 0x81a633c3ff080a 0x2942634c01f004a 0x186c30e8c6b86da 0xc94528862098db)))) (q (q (q (w 0x294663685fd08a2 0x1402637c3270815 0x1240e34c7187b6 0x6640a98c1b040e) (w 0x151c2d64c73833e 0xc944eb8aea98eb 0x31de299846e95d7 0x13ec26c86391451)) (q (w 0x31e61ea8a1e9453 0x15d263dc9d70a11 0x227c3694c7d8e0a 0x32061be84ba98ff) (w 0x313a641c4070651 0x14aa642c50b08aa 0x141a745cb8b96 0x15b2643c4351592))) (q (q (w 0x322630b81a706da 0x14f2645c1b50ae9 0x156c1944c8d8ac2 0x1ca42f84c8f8b2e) (w 0xbc01688729923 0xbe1c683ce805b 0xbde17b815705f1 0x28ac1a883a91399)) (q (w 0x1f9c318880285f3 0x32564f687e69927 0x29ca64bc2c9053d 0x32660a58639055e) (w 0x208628a88210e85 0x80a64dc1e711ed 0x12fc2374c9d83b6 0x122c24287e4897f)))))) (q (q (q (q (q (w 0x328624a87c4993f 0x8ac651c2c70635 0x26a607589a8994b 0x9d42ee80c904c5) (w 0xc94193840c8bbb 0x327c65087cc994f 0x32a61be87f69943 0xa7a655c4850f61)) (q (w 0xe2c2654cad84ea 0xd8c5184caf89be 0x124101436388de 0xa7c06082629963) (w 0x5f447b4cb38546 0x54c0ed81e70406 0x2f6e0438bda996b 0x2caa658ccb1040d))) (q (q (w 0x1884487861b08a2 0xc8c1ca88069657 0x32e62b2890e996f 0x32ee23d86211941) (w 0x56265ec23902b1 0x224265fc237047a 0x143a660c50d092e 0x319c1224cc39332)) (q (w 0x126c4c14cc593ae 0x29d62348a74998f 0x41a260c0c70981 0x13d45b643f587ea) (w 0x33260de8b9c96db 0x1ada620c0f71881 0xd9c57346b789ee 0x2b9627b8ae495cf)))) (q (q (q (w 0x31c2574c49f15d1 0x18e45624c718c6a 0x2be60028af8958b 0x2f6a58cc4f71631) (w 0x54c6134bdb8006 0x2a2e00f8a8a984f 0x272265cc1531971 0x18d456049c98006)) (q (w 0x17ae2f58c4c9583 0x2ab24bcc02112f1 0x18cc53b4aad8c5e 0x1076319841c94ef) (w 0x2a5a18ec4ef0639 0x13d45b74a9789e2 0x301e2798c0696df 0x251a626c4f318e1))) (q (q (w 0x13cc56049478c6e 0x235627a88d49583 0x1a8a484c08f1211 0x18bc52a46a38c6e) (w 0x31c617688ec94ab 0xccc1ee806b0781 0x7c55f44f189e2 0x332e0bd8af6957f)) (q (w 0x3152604cc090401 0x1c17980d5021e 0x27c619809c81ab 0xb345c683169867) (w 0x205428e8a4498ab 0x291628a852c902b 0xc5253ec00314f9 0x14dc5da4ccd85ae))))) (q (q (q (q (w 0xf743b04bb58052 0x7740e34ccf8f82 0xc52668c2031962 0x26745344cd38586) (w 0x1676191859c99ab 0x27e266bc3330a5d 0x9cc15049f981d6 0x336e062826299b3)) (q (w 0x183c66ec5450b79 0x98c002818499bf 0x338e1398ce19966 0x33963e083330fe1) (w 0x2f0a673c34f08ed 0x5c447b4ce98bc2 0x7c1514ceb82fa 0x16762ce856a99db))) (q (q (w 0x31b2677c10f12e9 0x97c1524cf182fa 0x305467ac0eb19e7 0xa8413a8cda99ef) (w 0x32dc1a84cdb8272 0x4fc3b249099212 0x33ee0268a9899f3 0x15b267ec5870a45)) (q (w 0x5622b6c53d15b6 0x151c4014adb93f2 0x20c5fe4cff8fe2 0x112c20685089a03) (w 0x27a681c325064e 0x2b642aa406980d2 0x2b660cb8cb2813f 0x2722682c62709d9)))) (q (q (q (w 0x156430d4d078086 0xd0604583409a13 0x22198c3310825 0x5ec0044d0b81e2) (w 0xf7c3da4d0d97ca 0x1f409b4d0f8eae 0x344e12d829e9a23 0x345630d82750541)) (q (w 0x345e3f485470fe9 0x56268cc22b02b1 0x346e0cf82250586 0x2b8260bcc170a85) (w 0xe4431e4ae181d6 0x3ac09c4d1d8006 0x3486311851e9a3f 0x297a691c37d0af1))) (q (q (w 0x80a1dbc5bb076e 0xdc40194d25837a 0x349e272899886e3 0x15b2694c5471801) (w 0x11342fe4d2b82fa 0x34be28a8a389a5b 0xf425adc08d16b5 0x2a7435a4d318052)) (q (w 0x34d62458b6c9a67 0x1882676c02119d9 0x243a69bc36906ce 0x3bc150459d8b3a) (w 0x34ee0be829e9a73 0x2af269ec3f70b85 0x34fe2b28b8b9716 0x18826a0c22b1771))))))))) (q (q (q (q (q (q (q (q (w 0xb3c2b0861b1712 0x2e2607a8bd88ac3 0x350e41d86c50785 0x18a26a2c50f09b1) (w 0x12742874d478b8e 0x264e31589929a93 0x352e3db81650f19 0x7ca6a6c55915e9)) (q (w 0x231a38ec5cd0e3a 0x6ac10148c781ca 0x26845134d4f82b6 0x1be60b286f89343) (w 0x11ca513c1b50f29 0x10c02f4d5181ba 0x2072093c12d024e 0x21943604d538c62))) (q (q (w 0x355e0b289269aab 0xefa6acc2b70fe9 0x28da431c1f510c6 0x24543164ce399c6) (w 0x1e640b287ee922b 0x35761fd85c29ab7 0x7dc0f980391799 0x2f3615383128073)) (q (w 0x4ca6afc4511091 0x85c1864d61803e 0x359612982949ac7 0x7a2441c41b1105) (w 0x1fa20f4c0490082 0xf041df833306fa 0x25bc3a587a89acf 0x35a60b287e892df)))) (q (q (q (w 0x35ae0fb88410f2a 0x35b631b86330ff5 0xc62539c2b114e5 0x32c45f24d6f8462) (w 0x35ce03e8b989ae3 0x24626bac2370631 0x22c5b5491982ae 0x21a425d4b6b9122)) (q (w 0x2b161608ac490d3 0x32ca50bc491142d 0x5fc5244d778b8e 0x7d4007816e9493) (w 0x4c0b6416f83e6 0xad415586449af3 0x18fc337816e8557 0x1ee03d890282df))) (q (q (w 0x20ca481c07d0269 0x7041024833874a 0x246648c81c69af7 0x305a6bec7070ae9) (w 0x2345d44d7f9786 0x360608889d8811b 0x32326c1cca113f9 0x10242e04c8d82ea)) (q (w 0x361e1fc850e9b0b 0x362628584e318cd 0x8846004d8b8a1e 0x3740ad82949b1b) (w 0x56c55482929b1f 0x2fc07c4aa98412 0x364e54689d69b23 0xbcc6cac2f502b1))))) (q (q (q (q (w 0x17dc166861c9b2f 0x366e1668bb29b33 0x34ca6cec1490ea5 0x134c5bc4d3387c2) (w 0x10f621e85f29b3f 0x30c22f9c66f0c7d 0x2aec5714da18ac6 0x368e229812c9577)) (q (w 0x4626d2c2550d29 0x4d46d3c0bf1776 0x201c20783ce9b53 0x36ae1668316881f) (w 0x298a6d6c4d3143d 0xd5c2ab4daf87aa 0x35722abc52d0a62 0xecc1944db18a8a))) (q (q (w 0x36d62e088fb1b67 0x272a055c0ab0b89 0x6cc6dbc16302ba 0x6d44b14db9835a) (w 0x36ee03181f692c7 0x223a6dec2d71235 0x82c09b831b01ba 0x2544004488f80c6)) (q (w 0x11c089810f1102 0x21826dfc133026e 0x26742874dc1933a 0x138c27288911b87) (w 0x143c272899c9b8b 0x82c6dd4dc78a1a 0x4d44f081189b77 0x173421e85d09b93)))) (q (q (q (w 0x19a43948517087b 0x25926e5c63f0c8a 0x82c0fb4a019402 0x373e204850c9b9b) (w 0x2bf26dac44f1b69 0x2bf62e085c30b36 0x320e57e84011905 0x99a6e8c1b505bd)) (q (w 0x2ce17182df0166 0xa7c6588c6917a5 0x2942133c17d17b2 0x80a6e9cc6d04ea) (w 0x14542e84ceb99d6 0x2eae6588baa9bab 0x17c2520c1a71481 0x110e304860f0886))) (q (q (w 0x1652561cac30b29 0x101c2e14dd7873a 0x1c442ca44078ab6 0x376603181368ab7) (w 0xa7a6edc89f1082 0x32ba14fc27304ee 0x211c1714ddd8866 0xdf44a94ddf9082)) (q (w 0x37860b88cb292a7 0xffc6f1c99d0a15 0x275c6e34de58a1a 0x17fc4204de789c6) (w 0x2cac2de45ff836a 0x37a66ba81589657 0x8cc51b4deb9b2e 0x7d26f6c2c90ab2)))))) (q (q (q (q (q (w 0x8544ad4def80d6 0x37c6195854092b7 0x7bc6f9c2070f11 0x7be105806302b6) (w 0xab46fac21d061d 0x37e604389229bef 0x21426fdc333129d 0x2d626fec1e703be)) (q (w 0x1d725acc803199e 0x308e611875107b6 0x9b26ffc2270409 0xabc4b9426d855e) (w 0x37c60ad8df092e7 0x23b232cc6c90cb1 0x65c57a4e01842e 0x1e74035874e9c07))) (q (q (w 0x381e1d6840a9c0b 0x1d9a704cad10b82 0x32ca705c7b30212 0xa9c1514e0d82f2) (w 0x383e0fb830f02b6 0x12ea708c5590c41 0x1cfc50f88d30732 0x85c5394e1389a2)) (q (w 0x18dc7004e158c66 0x385e0d681f49c03 0x38660a2814d0e91 0x1ffc269841b13fd) (w 0x12e23ffc7cd0eea 0x335a210c4bb0842 0x120c3074e1b82ca 0x49270ec6390562)))) (q (q (q (w 0x106c2e84e1f900a 0x5146384e2184aa 0x79c4874e238c72 0x4343204e258b7a) (w 0x17dc30d410b8216 0x389e20a86ac821b 0xcc6230833108c5 0x7e2714c4d30ec9)) (q (w 0x79c2de493f927e 0x38b60ec81589c57 0x2062717c1651489 0x13c43ad4e318906) (w 0x6d43fa44f18fd2 0x38d631a87fc9c67 0x1fca71bc8410f71 0x55c1224e39836a))) (q (q (w 0xccc3f54e3b82aa 0x38fe24a87be9c7b 0x1d7a720c3db1039 0x140471f83dd092a) (w 0x5243a44e4389fe 0x12544014e45827e 0x206e40d8e429c8f 0x390e27d8c5d13f9)) (q (w 0x1f3a724cccf0a05 0x8dc0ac4e4b890a 0x39267238e489c9b 0x2042727c23d18c1) (w 0x13fc2808e3f07b6 0x31746c1481189f6 0x217e163885e9b07 0x1d82728c13f0ecd))))) (q (q (q (q (w 0x4fc3b94e538292 0x395e7288ac11cab 0x36a72cc29f1965 0x48e091812908ae) (w 0x11ca189c2370625 0xa44bd4e5b88a2 0xc4a72ec2a308f2 0x1d1c534431385ea)) (q (w 0x179a3a3c5d50bc6 0x14ea72fc61b0a6a 0x2af2730c46f0c22 0x174c730846b0a6e) (w 0x1d1c1508c971cbe 0xa7423585429cc3 0x398e29b8478853b 0x29a430d829d162d))) (q (q (w 0x1d1c73085e10bae 0x8e47158314853b 0x2c5e22885e68e8f 0xc5a730c23f1971) (w 0xc4e1898e659546 0xcc0d2836f08ed 0xdbe07b8008834b 0x34545c54e6781de)) (q (w 0x82c44e4e698592 0x1f240da89149cd7 0x21dc2dc8b2c9cdb 0x2cb60c08009071e) (w 0x2cb40c28a6711a1 0x96c669820b1cda 0x148c0ad81eb04e6 0x28c025858a91a3)))) (q (q (q (w 0x6fc2cc85bd0a6a 0x6fe120815900ae 0x1a7c194842708f1 0x16642e085bd0802) (w 0x6940df800902b2 0x9041618181080e 0x6fe0da87f6834b 0x100657b81810011)) (q (w 0x2bdc5338d31105d 0x2cb60aa8e0c884f 0xc52669c29b0ad9 0xb1c5964d319b9a) (w 0xb1c0aa8d3e9b9b 0x1f041ed87fc9a7f 0x39b61a284769c1b 0x2b562398ad508f1))) (q (q (w 0xa72737c3451059 0x1574487429d8592 0x27ba738c153047e 0x186a739c02708d6) (w 0x156455e4e758bae 0x8644188c00957b 0x39de5288cb29063 0x257273cc273146d)) (q (w 0xa40c2495d8a8e 0x33866708a369cf7 0x1fa273ec9630eb5 0x258c3fa4e7f92c6) (w 0x5e40d1853c9d03 0x1b945ac87ce9d07 0xfac3fe4b598c9e 0x3a1e40e8e858ec2))))))) (q (q (q (q (q (q (w 0x3a2674384830f9d 0x3a2e5d98d95062d 0x2c72746c6231ce2 0x188c55e8d09053a) (w 0x2c7612e8158853b 0x360a747c0f50542 0x178c7314e9189f6 0x3a3c15082a30e8e)) (q (w 0x39147484e6381ea 0x39c473186251d1a 0xa7627d829d0c46 0x18942e08c5d18f1) (w 0x56411c8af303ce 0x250412e8e4509f6 0x31e614e81eb154e 0xc676811917c5))) (q (q (w 0xa8c215818517c7 0x2d6454080f51cba 0x3a443a38e8e9cbb 0x39745a986250ad6) (w 0x2a9c72281eb18f2 0x54c4a14c79853a 0x250412e8c791287 0xa760f5829d154e)) (q (w 0xd844b2857b1701 0x114407a84a51a6e 0x2af42ac8d091cd2 0x25943138d8292cb) (w 0x3245074aa789f6 0xd1450884770892 0x2a9c07a82a11036 0x37347458c5d1c8a)))) (q (q (q (w 0x13ec14e89650c4e 0x114423584a49037 0x34245c08b1b1cd2 0x11462918abd0ab2) (w 0xf3a1c7c38f0011 0xca21c7c38f1116 0x32422c84cb070e 0x27e415085fb0176)) (q (w 0x13341c7811501d6 0x20744fe837307aa 0xc465084a716b2 0x18a47458e4515f2) (w 0xa7440d84511b9a 0x9cc698403189f6 0x10b413140bb913e 0x116c6e68a1111a2))) (q (q (w 0x98c05d862c86e7 0x18c1b98091000e 0xa8c0ad88950272 0x7ac01880f50542) (w 0xa7440d862915f2 0x29a423d8e428063 0x27e45d988f91c8a 0x7ac69f8ce1146e)) (q (w 0x2ee3138031053a 0x2ecc18d823f19c1 0x6144fc8be286e7 0x3a4407a82a319c2) (w 0x2ec1b98e45128a 0xc414e81eb0c4e 0x109c078838e8177 0x109e667881c871f))))) (q (q (q (q (w 0x11ec2dc8629071e 0x9d44fc8a690c36 0x25146708273062a 0x11460f583731282) (w 0x11667228e47084d 0xe3c1ea8e471039 0x114472284590c52 0x39144a28ce113f2)) (q (w 0x2ec14e81eb06e6 0x178474140318062 0x2abc0bc831b147a 0x1f2a05dc1eb0062) (w 0xfac3b9429d890a 0x394c40e43738e92 0x444457438f9846 0x257471c8b7688a3))) (q (q (w 0x3a04327862d0e2a 0x188c73a8e7f1cfa 0x68c0cb8a3d0492 0xc6c55782e70416) (w 0x7ac01880bb062e 0x13ec6508e868177 0x1c5c0e144599c8a 0xc6c56c8aae88b7)) (q (w 0x2ec01881eb1766 0x17865968aae894f 0x17ee0f580310176 0x250471d82730629) (w 0x391c74347179cee 0xc40f585fb0e2e 0xc62538e450176 0x44405dcced0011)))) (q (q (q (w 0x2a046858133026e 0x12922fdcd81094f 0x186c72f84490abe 0x2b0238bc25d1622) (w 0x284a40dc4fb18ba 0x1fc09a811914ba 0x3a4472a881b1ca2 0x22be27d8c5d1942)) (q (w 0xa8407a87170c4a 0x97414f827f1282 0xc6c11b824105f6 0x2a0427d81eb062e) (w 0x26b22fdc0310bf6 0x6045f2471780e6 0x1cc5a448d18012 0x25960788a9e92bb))) (q (q (w 0x27f472a881b1ca1 0x3604004481b98ba 0x33bc51ec965141f 0x2dfa553c03114bb) (w 0x242cf871712ba 0x157c29a84a5064e 0x250430e861b01ea 0x9cc14f827f19b2)) (q (w 0x8dc12082fb08b6 0x2fb44b28b330636 0x2af609f87769283 0x13ec62e8ca113fa) (w 0x336407a80090e2e 0xc5c18d823705f6 0x2a9c4a08bed12ca 0x7ac27d80310bf6)))))) (q (q (q (q (q (w 0x17ee07a81368063 0x395c4fe49419892 0x2d266778008954f 0x4d40208d950245) (w 0xb1c1618b598222 0x13c43dc4b7f99de 0xb9472481b51b3a 0x193c361864d0dca)) (q (w 0x188c67487430c5a 0x4cc08289510592 0x4dc01082a50492 0xc45bf8b4901e2) (w 0xbd4590831885cb 0x36c19184e702b2 0x11dc55f8425095a 0xb2416184fb05ca))) (q (q (w 0x4cc0898cef058e 0x2d2407881370046 0x3a42172c03116fe 0x3a1a278ce450c4a) (w 0x14e458b4b219c8a 0x14fa56ac47915aa 0x178c152453f8bca 0x8e471583188bcb)) (q (w 0x2d8c0028090962f 0x4cc09b80470232 0x7ac3128e9101ea 0xc41728e450592) (w 0x2445b1800896ff 0x6144d44be3808e 0x11c08c4c79800a 0x1894099813719d3)))) (q (q (q (w 0xb9416484f101ea 0xc41638b7f18f2 0x183c40142e583d6 0xf5427e86e70e5e) (w 0x2c5c0f385450b82 0x32846f5891b18ba 0x90456682a709f6 0x11e434f8b1689e3)) (q (w 0x250421789a902b2 0xb0c31284f101ea 0xb9401882c70592 0x1b9e6778a0e89e3) (w 0x206e27d8ca11035 0x28c053836b0065 0x4dc03f881a86d7 0x2974312896517be))) (q (q (w 0xc416484f105ca 0x206c00388ae9037 0x13c41728a5d0c4a 0x26a2278c0310592) (w 0x97c2178b3915aa 0x13ec27880f51282 0x13c617280310592 0x4d40218e4d06d5)) (q (w 0x31e440dc00900e6 0x7ac172896509e2 0xb9601882c70586 0x1cb440183d512d5) (w 0x237a278c64f103a 0x25ae0ac88af85ea 0x13c256ac2c70586 0x13ec65081590472))))) (q (q (q (q (w 0xb2472282c70586 0x4da278c031054e 0x2dfe07a813317c6 0x13c60188ad509e1) (w 0x7ac1728af916fe 0x33bc5ac800897c7 0x32845f18b2116b3 0x13ec0f58af916fe)) (q (w 0xc416382c90586 0x299c09b4b2185ca 0x342e07a8c7917c7 0x2d640788951071d) (w 0x342c65084f108b2 0xb0c27d81eb1642 0xb9401882c70592 0x208c3ff88cc871f))) (q (q (w 0x116627d8ca1020a 0x23244d481a50c51 0x2f7c09984591282 0x7942a2836b00e6) (w 0xa9c56a891b162e 0xb9401882c70592 0xe3c1208acd12ca 0x297464d891a88b3)) (q (w 0xb24566824108b2 0x11661c78031058e 0x2a9a278c96516b1 0x45409b8c5d00fe) (w 0x116427880eb12ea 0x328416182c7071e 0x206c01882c909f6 0xb0c163838f12ca)))) (q (q (q (w 0x38341d147ff8062 0x11cc195847b0f82 0x342c0638b6308f2 0x4dc464806318ba) (w 0x1ffc07a89410266 0xb941c7845909e2 0x7ac01882c3058e 0x1ac3df403189f6)) (q (w 0x6a41b842e58ebe 0xdc60f5896e8353 0x30e21c7c4f917fd 0x18dc6c643a389ee) (w 0x13be2778d9e88b3 0x352278c2c51a29 0x5542b040d582ae 0x13ce2798a168ac3))) (q (q (w 0x31d23ffc5651bd9 0x9dc66c481b8c5e 0x25be2248d02919b 0x359a50bc3251b41) (w 0xb245c54ad589ea 0x2d8e0a98c209643 0x350a5b5c32516d5 0x13d41984b8b89ee)) (q (w 0x13ce31884f28663 0x2c3227ac4f71901 0x18cc4ad436786ce 0x29ce3198a7292b7) (w 0x1082586c23b1905 0xc94637442189ee 0x2afc0118bce97ff 0x308611e8ca2979f)))))))) (q (q (q (q (q (q (q (w 0x2fb261cc1090ee1 0x4dc6858a67058e 0x2fb405d4c6f81ea 0x3d40998137008e) (w 0xf542a285c48177 0x8643ad4c758416 0x2342640c1b51c72 0xc43f34c8397da)) (q (w 0x143c52d84a89947 0x2774681c40d19b3 0x1f743a28d349a17 0x2abc71d8ad88e8b) (w 0x208a56cc1eb0636 0x2268accff0916 0x34543e74d318e62 0xa9c3fe8d159006))) (q (q (w 0x4ca56ccad91a7f 0x232c44982c719a6 0x18a40f585e115f2 0x2146814cd38a46) (w 0x4cc0918be118be 0x78416189dd026a 0x1d144014d038632 0x11c09b80dd1a87)) (q (w 0x2be400486271acf 0x334c3138d030f9e 0x17841638319048a 0x340e0f58ca315b2) (w 0x27840ad80631cd5 0x340e18c8d031352 0x56468582f518bd 0x4d40998bdf010a)))) (q (q (q (w 0x4626c1c2c3058e 0x4440044d679ace 0x2d665ac8d669b1b 0x1d843fe82191139) (w 0x26a44f0815b00c6 0x340c6c187cf16b2 0x178416182c715f2 0x2b64669862703d6)) (q (w 0x1dda2f0c8011946 0xa7c670489d8212 0x30844b281eb030a 0x320a56cc5e1062e) (w 0x1f3a5acc2fb1b02 0xa8406e88011a86 0x178456c8b5904e6 0x2b6618b831b03be))) (q (q (w 0x1c5c5acc8cb0011 0x17844b28ad919a7 0xf0419a83be95b3 0x1d0c41186c30a9e) (w 0x1ff43ee87c10916 0x2b419484391006 0x1cc03f83d50012 0x317c1b5801900c6)) (q (w 0x25940ac8a7103ca 0x37a43e7831113ba 0x308456c82a70586 0x334a19acca30bc2) (w 0x178419a8ad992ca 0xc641618cbc866b 0xcd442f85e1862e 0x350e02380909a07))))) (q (q (q (q (w 0xc6c0ef885f02b1 0x233406e87449acf 0x33b409b47459006 0x1d143e748cd81e2) (w 0x200419a8d031ace 0x122c66e88228e8b 0x1f3c0ac81e71006 0x217c15382c30622)) (q (w 0x1d163a28d03066a 0x33641b686271415 0x132a66ec50f0a1a 0x12c2654d038892) (w 0x359e0048117026a 0x12a628584a90892 0x12a46c1c4dd13ad 0x232c4668cdd0806))) (q (q (w 0x17141b68cd88953 0x122c66f48cd8a1e 0x340c2854cdd8f9e 0xefc08b84dd06ea) (w 0xb943df800913ae 0x1d0c39686c319ba 0x23341fb83d50c9e 0x3c457c8be299bb)) (q (w 0x2f8c2048cdc97c7 0x8e418c81e7119a 0x12a415382c302b2 0xcd442f87451196) (w 0x208a19ac1eb1946 0x368c28544a999fe 0xb1c0ac474589c6 0x5540d18b20919b)))) (q (q (q (w 0xc4e18982fa97c7 0x335463380591391 0xb2430e84a117c2 0x186c2af82a11946) (w 0xc4c1398a3704fe 0x2f8c59981df155e 0xcd40f582c90636 0x9fc3ff861a80b3)) (q (w 0x3382189c2c904e6 0x1641898b210ab2 0xb24599831b17c6 0x1f4a02cc1eb066a) (w 0xcd62318b6d0666 0x1ffe09b8d430265 0x3362590c3d5071d 0x15025bac50f16ea))) (q (q (w 0x122c411854516ae 0x3743e787410d9a 0x24540ad862d1bb6 0x34543fb8803036a) (w 0xf7c1c74b578ffa 0x1fbc17287bf1947 0x188c5ab42e58ebe 0xc6418b82a70416)) (q (w 0x27745ba4b5780b2 0x278c2f08b5696eb 0x18b40df8b7693c7 0xc445abc20b05ce) (w 0x337602c862313c6 0x22143fb81bf1bbd 0xb9c39f886b0e86 0x9a412c4cdf93c6)))))) (q (q (q (q (q (w 0x6fc4d5896305c6 0x83c40187cf0fee 0xb9c2e382850426 0x21ac327872d054e) (w 0x1644f1831b0e7e 0x84e66e8cdf0ffa 0x966287896d0031 0x84e02c86230425)) (q (w 0x188c4f18b570635 0x122c3e4426980b2 0x292c245876892db 0x1514411896d036a) (w 0x5644578b171006 0x188c42f82e70c4a 0xb0c15380590426 0x1f4a02cc9e304d2))) (q (q (w 0x1f3a109c76f0212 0x122c3e342698916 0x1f1e74487e68ed3 0x1f9a2cec59d11ed) (w 0x8c440187c71c8a 0x238c16183168f8f 0x26ae112822b02b2 0x32843fe84a91005)) (q (w 0xbec15381db10fa 0x1f1c4e283190636 0x1f1c68d8e648f8f 0x233243ec2250456) (w 0x271418c831b05ea 0x1643c487c710fa 0x143c1b08bb08f8f 0x30041ea87c119b2)))) (q (q (q (w 0x1d8438a8547155a 0x82c11887fd0c9e 0x1fc43e380590f12 0x9a402c87891356) (w 0x2460a89ac84d3 0x9a613488028f8f 0x1ff243ec0871a39 0x34fc18d48cd8952)) (q (w 0x33f410149ad84d2 0xb1c4d68d2b02fa 0x1643c482690636 0x278e4e2815884d3) (w 0x2ab642f87890466 0x8e418c8cb50f11 0x9a602c8269155a 0x302a453c2f5114d))) (q (q (w 0x26ac0be83191962 0x1643c48623135a 0x326c2ce49ad84d2 0x2d5e11988c5128a) (w 0xb1c0ac8b4f11ed 0x302e1198b570586 0x16740cec19d1755 0x22bc6054bab921e)) (q (w 0x1643c482331756 0x302e13489ad0c46 0x71c5f08cf31821 0x8cc0be82031962) (w 0x188c02c8c0b0f12 0x2eaa02cc269135a 0x8cc4628b5705ea 0x1d62134c6230f12))))) (q (q (q (q (w 0x33824d6c7eb0432 0xa825abccb3032e 0x2ec02c4c0b81ea 0x28e41958a7a9823) (w 0x16440087f70a2a 0x233423d87410dee 0x1fc43fe8c11054e 0x2acc5bb4a7b9006)) (q (w 0x270e31681bf1386 0xc6c458825d1815 0x29ec02c89c30f12 0xf5428787e69387) (w 0x151c48e85b108f6 0xc43f8864f0e2a 0xb0c15388b10f12 0x11ca559c9c30416))) (q (q (w 0xbd427684251682 0x189418c89db0a16 0x391c30487e70bd2 0x193c48e872d08f6) (w 0x147c02c854702b2 0xb1c16182a714f6 0x1ff43f88ab31386 0x25564aa82048c13)) (q (w 0xf3a304c6091005 0x143a4e1c88903f6 0xdd45774a7b881a 0x76c313858b0fba) (w 0x13342d8820b0632 0x143c28583d510f6 0x11ec72388d30fce 0x193c254873f0e2a)))) (q (q (q (w 0x1ff467f877702b2 0xb0c15386090a42 0x18243118c11058e 0x2ace0aa8de08953) (w 0xbd41798d1916ad 0xc62577c3170636 0xbd43f3850f14b2 0x183c0ac847b1c8e)) (q (w 0x2bbc15382c3058e 0x33fc32787150e5a 0x182431184a90ffa 0x45431444a99006) (w 0x3d40998b7f1282 0x26644e7460995f2 0x12a24e7c3ff18ce 0x6252cc0590c12))) (q (q (w 0x8dc6ba89cf03ca 0x2dfc3f38c5f02b2 0xb1c1618af901ea 0x189c3c480311822) (w 0x6652c80590952 0x11c0028c29157d 0x29666af85e6939f 0x2ce412f84790a72)) (q (w 0x273c004842f1352 0x3d40998137008e 0x64577c0bb139f 0x246a00cc4a900b2) (w 0xc6c18c820303b6 0x12a400c817d1356 0x33bc6c681328033 0x12a402c8af901ea))))))) (q (q (q (q (q (q (w 0x14fc15249ab8032 0x2b740c0834b1912 0x44409b8009157e 0x3d405d8cef0266) (w 0x12a402c89ab0a7f 0x8ac13340198032 0x2be45bf44a9858e 0x2ec29f89ce9357)) (q (w 0x2b7623d8ab68a7f 0x1625a0c2c31765 0x6944d44b7798de 0x11c30489ab0802) (w 0x3d405d8133026e 0x2bac19441a59b9a 0x100631384dd09be 0x6402c81a516ed))) (q (q (w 0x5541638942834b 0x31e43128ce89287 0x26ae07a8133026e 0xc6c2e081e71235) (w 0x6442f89aa96ef 0x5624d5c059034a 0x26ac4578c119682 0x273a4d5c01910be)) (q (w 0x39c405d82c312d6 0x1640d289ab0c46 0xb1c55941a58032 0x23dc5a78aac92d7) (w 0x69411981eb12d6 0x396c2f349ab8032 0x170c4268329084a 0x334414d8297185e)))) (q (q (q (w 0x2eac1638bc70b36 0x26ac31182690a3e 0x69411981eb00b2 0x10bc34040598032) (w 0x5640ed831884d3 0x12a413382c3052f 0x8cc02c817d0406 0x205a00cc019034a)) (q (w 0x2a1c51b4059836a 0x166e1be8862834b 0x34e2340c1711961 0x1d46bd49ab84be) (w 0x2d3e24a88cc950f 0x1a8a45ec0ef1179 0x5243a746a38582 0x1ebc1608b4e9853))) (q (q (w 0x25d40044b4f8032 0x31be4e08008985f 0x22241e781e311fd 0x7041c88087040a) (w 0x3226532800898f3 0x326e15280c915ed 0x30a2668c5c7105d 0x1f3a66ec14b13b2)) (q (w 0x337e23d848308e6 0x1e82674c11119f1 0x52c6744cf39c52 0x2556326895499d3) (w 0xae441182eb0a95 0x193c35082c1158a 0x2d3e5a78802958b 0x12e268ac0830d05))))) (q (q (q (q (w 0x20ec36e89fd15ba 0x346619987bc95bb 0x339a68dc7391209 0x339e21a83250892) (w 0x37525ccc0751731 0x7441854d2b8836 0x134440085eb061e 0x27f441188190d42)) (q (w 0x20843d34d3f8c9e 0x10726a1c7a50f56 0x1d043978d5307aa 0x30b46afc64f0d42) (w 0x34643f64c2d969e 0x20ba68ccb6d08c6 0x104a6bdc00701ea 0x118c230833906aa))) (q (q (w 0x20ba3f6cb6d0fda 0x13443f680dd000e 0x20ec4fe8d530da2 0x36363e78483006a) (w 0x3632673cce712f5 0x37445f4d8d9af6 0x354c36884d10fda 0x120c01a883b13fa)) (q (w 0xafc6fa47ed8f9e 0x363468a87ec9b2b 0xf3c5cd858a8fdb 0x2e6e0e08391010e) (w 0x120c562cac50f5d 0x120c4fe84d1099e 0x363600c87f10f9e 0x27f426884cf1589)))) (q (q (q (w 0x1c6a6cec019158b 0x363407a8cdf0bc6 0x36743f847ed8fda 0x2b143f847ed8fda) (w 0x34543e74ac58906 0x1fb63f68019158a 0x30ba340c22f0d01 0x296459c47ed8fda)) (q (w 0x244d5825f0e6e 0x19140318e16958b 0xf4435a86ab172e 0xd5467282bb057e) (w 0x1ebc5b78d3f0656 0x133c26883d51002 0x27f440e86d1113e 0x2e5e241883b0c5a))) (q (q (w 0xf3419183ab132d 0xafc3074c2f939a 0x17ae2f685eb0c8a 0x120c00c8d5f0f41) (w 0x2f1a66fcb4f0f9e 0x30b43d04bc78b32 0x1f3a3f6c7ed0032 0x25843fb4c2d88c2)) (q (w 0x25863f88801037e 0x20bc06e80f51859 0x1b4426584110e6e 0x20be4fe84cd1076) (w 0x1c14417837512c1 0x1e243f686270e7e 0x108c4a5482f892a 0x28fa4b0c63d079e)))))) (q (q (q (q (q (w 0x10b43e74a3f8192 0x21c195800908be 0x10b62088961079a 0x1ad45d581c90bd5) (w 0x1f0466783d9046a 0x10445878447085a 0x1fc43fb85150996 0x20ec368864f0e5a)) (q (w 0x10b61cf83d5099a 0x73c30385eb0ab5 0x2cec2b985790a8a 0xf541cf842d06ea) (w 0x207428a872d0e0a 0x1fdc327873f13fa 0x168431387f11002 0x2d3c3f6882f0f5e))) (q (q (w 0x1e72216ce470032 0x1894216455b9832 0x252c1e6442d8fda 0x181e07a8ce68bd7) (w 0x207421383d51425 0x10b444a86288fdb 0x1e245cc8426905f 0x1f3c66f8d1d172e)) (q (w 0x20bc5a7804d008e 0x35ec213c019085a 0x181e5cd860692c3 0x2d3c003842712c2) (w 0x1f3a213c521105e 0x181c21384831af6 0x1c21384830f9e 0x109e5a7882f0a42)))) (q (q (q (w 0x13ec4fe810f18b9 0x125421684270012 0x18f2213c82f0c4e 0x312a303c04f008e) (w 0x1dc2417c0090222 0x20bc4fe405980b2 0x38c2417c7cf0906 0x31c2f385e9104a)) (q (w 0x147c41780c5017e 0x2096213842d0f9e 0x1c6c088824900b1 0x147c08280f5158a) (w 0x3d456e84d30f12 0x1f74412842d020a 0x391c3f64059884e 0x10b4004804d1732))) (q (q (w 0x34e202ccb4f00b2 0x31c59c87ed94b2 0x10b44128059018a 0x109c312851f084e) (w 0xf1e1e3839280b3 0x166213862300b1 0x644ba8cdd0011 0x33a4637442780b2)) (q (w 0x10b602c84270032 0x38643b281430e9d 0x2fc087813700fa 0x642138ce90012) (w 0x200c02cc42d00b2 0x10b620f8e26884f 0xc4408be112a1 0x20be1c3899c904b))))) (q (q (q (q (w 0x189457b8021026d 0x10ca4b0c0f1000a 0x5ec046496f92de 0x2b160028cca811b) (w 0x261e4c384c70d05 0x2092352c6a50eed 0x179455f482592c2 0x3dc09b45e58042)) (q (w 0x145e74add904a 0x2b725cbcadd161f 0x179641280f70bca 0x13de3e084f70fb9) (w 0x3dc4b085e5172d 0x45c50e45e5904a 0x2143038134904b 0x22042f28be112c3))) (q (q (w 0x23c4e0811895bb 0x4dc0998dbf010a 0x2b762f2888115ba 0x11ac5cbc8910799) (w 0x2e5a5ccc4d9092e 0x2e5e26c842508da 0x19262a382c10c91 0x229645888a502b1)) (q (w 0x26da324c62b0c91 0x3d456e4b9b8bea 0x10944bb4bab8c4a 0x21225e7c3ed1122) (w 0x26ac2f3849d092e 0x136412f842f1672 0x21244f880089093 0x2eac2f286230a3e)))) (q (q (q (w 0x4da424c62515ba 0x242f1871b0106 0x2eac424897b085e 0x21262f2862515ba) (w 0x25fe4bf8c4712ed 0x2b763e684f90f7d 0x232c00480851271 0x17944be89398bca)) (q (w 0x25be4b784d89757 0x2f562f288cb17a9 0x18ac3f88d290f81 0x19d438a8add0efe) (w 0x189c10c89e91082 0x2f5403180830efa 0x2408b89d913d6 0x2eac2f2877f1196))) (q (q (w 0x223bec5e512fa 0x3d424e8825117a 0x1df42f284d91272 0x20961b3840c8eff) (w 0x25bc657899d0a1e 0x1364004811713b2 0x1df442485e51196 0x2bc41a749398efe)) (q (w 0x12744bd84770846 0x1df43bf893901ea 0x1df642485e509b2 0x27023bfc5e512c1) (w 0x242f28137011e 0x1dfc49ccbe10bca 0x3d44f889388eff 0x31c4ba477f8efe)))))))))) (q (q (q (q (q (q (w 0x220407a897b19ce 0x1794424877d0efe 0x265c1d986e28efb 0x1b8a19ecc2f067a) (w 0x143426f8a0b06da 0x2d5a371c88109b2 0x17044fc8adb0452 0xeac2b286170012)) (q (w 0x1b8c2f28b3b0716 0x1dfc44086250c4e 0x7f42e1438b8efa 0x24451f8c9b0c2e) (w 0x3ac08a81390996 0xe2c6e785e50012 0x1b8c25184a10652 0x1dfc44086250c4e))) (q (q (w 0x37721c5c4d90efa 0xca41c58007022e 0x189c37184a10946 0x1df43bf88810c4a) (w 0x1b8c251898309b2 0x220426c877d0c4e 0xe2e26c850f0efe 0x179422488cb1acd)) (q (w 0x1b8e26c888109ba 0xe2c4eb84dd0a16 0x1dfc26c877d1102 0x212607789588717) (w 0x266249cc50d09b1 0x351424e849b177a 0xe2c26c877d1272 0xd3c07a899e92b3)))) (q (q (q (w 0xe2c4ac840307fa 0x179426c877d0efe 0xf3419f83288717 0x137426f838b0986) (w 0x2cda19fc93909b2 0xcfc436477d810a 0x143c4f78b64867f 0xe2c31286270a46)) (q (w 0x13642f2833f1102 0x128c2af8b848eff 0x137c26e83290efe 0x22041c584d91272) (w 0x1004286455f867e 0xcfc440855f0eff 0x2219fc38b09b2 0x399c544455f96c2))) (q (q (w 0x209a4acc5230012 0x262459f8959130a 0x157c24e849b1332 0x21dc1a283d10096) (w 0xcfc1c585e509b2 0x162c0ec845a92b3 0x27dc4bc860904b2 0x244d4817902fa)) (q (w 0x26241d983b508f2 0x126c4cc84c1008e 0x13642878133026e 0xcfc4ac80f50bca) (w 0x14fa0ecc9390716 0x13640ec850f093a 0x2229fc38b067e 0x4cc09b80c7008e))))) (q (q (q (q (w 0x13644c2833e8c13 0x14dc15249598a7e 0xa9623984770bc6 0x266405d84e5139d) (w 0x188c5058a83054a 0xcfc07a895903b2 0x76629f838b09b2 0x11c0be89a90011)) (q (w 0x319c099813716fe 0x7642f284d9092e 0x1822152c38b01ea 0xa94239833f8bca) (w 0x45c265453f81ea 0x232c41584330012 0x22040ec85e50dc6 0x142c26c44338a7e))) (q (q (w 0x2642219c4330bc7 0xca41b4835f0c4e 0x220421984df09ba 0x14fc0ec838b09b2) (w 0x128433f88268867 0xe2c1fb85e50652 0x148c21983ed07e6 0xe2e26c81d90c4e)) (q (w 0x142a2f2ca411659 0xfcc45684d90716 0x13640ec843307da 0x18941c5c53f10da) (w 0x2204152850a8867 0x2f3a152c43309b2 0xa9429fc7cf01ea 0x2fa41c581d909b2)))) (q (q (q (w 0xcfc4c542a58866 0xa94219888101ea 0x10cc5f4853f03b2 0x76626c81d90716) (w 0x2f12152c9071279 0x1e4a19fc0dd054e 0xe2e0ec87970c92 0x2602219c3891331)) (q (w 0x141c25f453f8b0a 0x137426f832906be 0x21dc1d4888c897f 0x265a19ec33d0b0b) (w 0x18261d483b310ee 0x1de403582ed0bfd 0x1e343b187950e9a 0x19fe0798a9e8c93))) (q (q (w 0x4ca371ccc709b1 0x1b8c27b477981e6 0x1f02371cd451272 0x269428644f989f2) (w 0x13643718881111b 0x4f40a387488dc7 0x1fc435187889103 0x262443b898d027a)) (q (w 0x1ff43bb850f08f6 0x1b8c26c833d1726 0x29643c28316867b 0x21408c80c50bce) (w 0xf3c233851f0266 0x262447088771732 0x296c3718d451726 0x200c19e87af09b2)))))) (q (q (q (w 0xcf631484d90a1a 0x1d72233c0ed1689 0x51c4434785828e 0x221e3af87ef0f0e) (w 0x1fc43c486a30ff9 0x13645c986091102 0x266423d850d0dc6 0xf3c03f898d10ee)) (q (w 0x182626c86e30866 0x9b430488870f31 0x18c4c6887703b2 0x136421983cf00fe) (w 0xb5c43846098dc6 0xecc2c5845b02ae 0x18243d7850d1726 0x266443b898d0a42))) (q (q (w 0x188c37181d90866 0xcf619e8d4509b2 0x182626c80ed12fd 0xcf426c89830a19) (w 0x136219ec86d1a8a 0x143a19ec33d111a 0x1a8e19e84d90936 0x264a371cbe90f9e)) (w 0x7643cc87871ab6 0x13e627c87ce8f0f 0x6a38d46 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(10,6937391252185562137352696987500616),(12,1116998822741934174),(13,13423141001),(22,3099395306545140080649),(23,1058466322915647630),(24,7121267441558950232111),(28,6125438744705404038538038238920710),(41,15717511525130361974661126),(42,85837127803408787548905491),(44,614087779472288341232139903070),(52,673463562802440916150167601159),(60,6494042137350181625991),(61,1040445877024596103),(70,8634008572235994972295),(79,36271648864101102147436584),(85,8892393607401084952716),(89,777460801270943853281802534952),(91,990908476791406732),(92,8117522258919379148940),(93,14429913271),(102,13651113095330943262770),(105,693273021172001792512732831754),(106,869294244422115472),(131,1121528814205796553),(133,222657211752454),(134,1121529913448792245),(143,386576056749472643801173466243810168381466),(145,6936786505969716838540),(147,66498447197157976588845200),(168,222104838832168),(175,31131758528153741401669642),(183,6125540256393235927987932551790632),(193,100067437764751),(205,1080959577744744497),(206,8634125661978016186537),(210,8486331036855090684078),(212,15637487750),(219,1630361895557480459),(220,32038452888361113923944458),(223,15703859243),(233,86322065784966),(236,1499231),(244,71333560143779537324466315),(247,3288653839),(265,1035947771532460059),(273,33851841631294956146851856),(300,8301971678660090011788),(304,103916064104594),(307,1040432681274704047),(308,8966158069548157690003),(310,136351656190009),(311,126034796609696959604080660),(318,123708816728209),(331,869293695941566632),(334,1080981565830078553),(335,103916131229862),(338,1670898687700033562),(341,1842038771873669164),(348,1441222253865246752),(361,136352328261814),(363,136351858475181),(370,6774938895399978805198602399047727),(379,12886450332),(380,4746653366473757432139193024839814),(393,75264524470952838343073969),(398,174243681666147888533857810186315397447712),(400,216059672625224),(406,27506272508047443628711954),(408,6936839127603273488371326264623110),(410,6937153602757642903437406078885910),(413,1040450275608494287),(414,136353402126431),(415,1396217599444803639),(416,132505044328583),(417,1121523315238314134),(433,8597218685024632193230),(434,1121528813870252208),(435,136905439715529),(437,6494010598407284031622),(439,968374535333232778),(440,1080969473349263407),(441,8855139796093801996316),(447,27506161805062804009533446),(450,14429692051),(453,4868347793867983461714039197270048),(455,12322888959833724805134),(461,12322848430735546228806),(465,12322906976431257542726),(475,1085496168627699853),(483,8043721780623295242378),(504,579421832554398342737652990090),(506,1121528814205788361),(512,1085494518890602715),(515,1085494517279621265),(519,72543814313632103021019278),(521,27506272503542194532073478),(526,931027632500442595834974445600),(528,856689267197407851383156326406),(531,74961887142613322904117342),(534,34759827421229969580310534),(537,8670983143871089336523),(542,112443752355270242096021554),(545,931043344366741608341088698420),(546,869290946491195534),(552,13892821131),(556,13577312602188029632529),(557,11678351531),(563,133605160050835),(595,1094475876802994314),(596,1040437629077020841),(597,123709823770769),(607,1013431426891833553),(608,133055739748507),(612,986402129592934542),(620,1835103),(621,3431499767861029175324),(628,123160135155868),(629,106389641527148872540094481),(631,1558298803491717149),(632,1121523862846480534),(633,12987052816778052313120),(634,12765628834750780792858),(635,14631419999),(636,14362984543),(642,14429569159),(671,8671010170966411698318),(677,36573880323514957748928556),(683,891425031574052344718489354278),(685,8486466157489234174016),(687,8523368657784717525126),(688,1121529363625943209),(694,9150666051479267508390),(706,70730683838633239379574991),(717,2170450587824128617949406171578382),(718,74962293200719305290121384),(724,2596448044912654372142095438118944),(741,35063091988392191936053318),(750,16443400371),(752,1085473625686335656),(753,14765719647),(754,1089998118584770729),(757,1085484072322023622),(761,162181455118376),(765,14429905038),(767,3947873474142919671822),(770,911162559004888571988586995760),(771,8486466158036507517062),(772,968387733029544031),(790,28992077918),(797,213856219643910),(798,8486466158039661658246),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,1896072624640409638),(804,38884097503749909855608051160819564570),(805,2810167),(806,3547451),(807,27717009502),(810,3514641),(811,3547409),(812,2810137),(813,3514649),(814,3547417),(815,3514653),(816,3547421),(817,216057524879400),(818,127008090284167),(819,220455571390504),(820,3187043),(821,3187015),(822,11745312907),(823,3186983),(825,118761685827719),(826,3383599),(829,4722789847075960176654),(831,14429593735),(832,1085468127255666827),(833,118209782169742),(834,218258695880776),(835,3383607),(837,31131869222130632009891854),(840,3547447),(841,38688024574640084572438554),(842,576512433376870426),(846,1693419988130209847),(847,136355079839911),(849,136353402175583),(850,47151612139109308088713242),(852,3547457),(853,222656742391880),(854,3099395317538511470598),(855,1040451924473274567),(856,911181903773496907051444265040),(857,284754017687187865070553219094),(858,224306009833544),(859,100949254004974105169363023),(860,1121515068766748853),(861,14698127502),(862,3023183),(865,3481935),(866,3514703),(868,3383639),(869,2842967),(870,3449175),(872,3514711),(874,2842945),(875,2842959),(878,3514715),(880,132504104665233),(881,136354073280607),(883,100615851221126),(884,3514721),(885,101716839293074),(887,15101198429),(891,3449191),(892,31435871654542306642878486),(895,14462751814677760114728),(898,3416427),(899,3481963),(900,2974031),(905,11806492703664302719005),(907,14698029195),(908,103915594293390),(909,8486326530506415587462),(910,287236849347309189185243791398),(911,3449203),(915,4317051569790144544820),(917,23287824478),(919,3449209),(920,13893034119),(921,1630427866859126826),(922,963870385950048399),(923,1035943925054292115),(924,21542994014),(925,4722803383716721393744),(926,3383631),(927,27918336094),(928,28186771550),(929,28455207006),(930,1013427026764472460),(931,1085495066498629805),(933,864786795631353905),(948,1035945570160394329),(956,14429667463),(958,129206576603275),(959,1085494518890586320),(960,127007553347719),(961,1950089428668399638),(962,1080943082922844193),(963,41210733254380636895290440046763835414),(995,120408268488838),(1014,5030639288877022623496438497558675),(1023,927837190817448070),(1026,14832836817),(1027,113813011112078),(1028,1163291),(1029,136905573990457),(1030,2941231),(1031,129206509420683),(1032,7140022271288023349795986162286624),(1033,1117019166458298457),(1034,73450914556265487358607560),(1035,576512432705716250),(1036,4722911482202540408888),(1037,13577348635934797389872),(1038,4722803383716452892704),(1039,3481959),(1040,38689869460746878073749542),(1041,4722911475605470642232),(1042,75264561576121164908560528),(1043,9150666051479267770566),(1044,134704336044232),(1045,119311240405195),(1046,977397681265098894),(1047,9187491979034602627275),(1048,38689795660254835544285201),(1049,4021867640762111950892),(1050,4021867631414115401768),(1051,11142297321521979711530),(1052,8855419025868775497821),(1053,28723642462),(1054,1080949679992610877),(1055,1040450824827379878),(1056,1360145914559586318),(1057,1013423728900579470),(1058,11437526296992653131814),(1059,221199),(1060,69521315270132644193656966),(1061,132506722082992),(1062,118211527385238),(1063,101717040849042),(1064,1121528814205984944),(1065,118211392954503),(1066,1044962122311065775),(1067,132506252411087),(1068,13892968602),(1069,80273946492974),(1070,2892097),(1071,132504104657065),(1072,132506252411081),(1073,232756908816962640674497576974),(1074,3449143),(1075,3383643),(1076,28413151371721600210911258),(1077,3416379),(1078,14631485535),(1079,103915929870492),(1080,106115221586076),(1081,3099395317540793450536),(1082,1013426478418354380),(1083,1040449725382910154),(1084,1013431426891784399),(1085,131957301846209),(1086,8671005660219421614219),(1087,1040455773166624934),(1088,85771571175457),(1089,13651113095329869389879),(1090,3481903),(1092,1062978720112394410),(1093,113809252540550),(1094,123709756670152),(1095,11437850550667862917135),(1096,123709286916303),(1097,120406926311558),(1098,14698111110),(1099,28714386540302495658541078),(1100,1878064824006098994),(1101,3088727),(1102,10469728283),(1103,3547439),(1104,14161199251),(1105,2810191),(1106,7121253956603356496011),(1107,106114617548957),(1108,1040432131183337622),(1109,1121530459983323305),(1111,132504104575133),(1112,106114953126063),(1113,106114953125934),(1114,113811266068650),(1115,106114751733806),(1116,213310893555784),(1117,240188780772721979183956623392),(1118,986407080079843475),(1119,96217603424395),(1120,864771402401169472),(1121,113811198787734),(1122,1085473625686343855),(1123,3210003715043029729306),(1124,14698602643),(1125,14698340499),(1126,614090803520804295285907587128),(1127,2892111),(1128,1040432681274458250),(1129,3416411),(1130,34760011924706101771681818),(1131,123708951339183),(1132,123709085573232),(1133,106114751266862),(1134,136352327802993),(1135,132504104698029),(1136,8301989710653403234502),(1137,8523265060698026549423),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8929260079443331440723),(1141,10469515325),(1142,4722789856972772868128),(1143,1035913683047817277),(1144,8892344067255361183910),(1145,13208413754460270542886),(1146,972895731307430035),(1147,9150670557827942449320),(1148,16443138194),(1149,132505715417264),(1150,3481969),(1151,131957301846188),(1152,1080987070167130256),(1153,11745312913),(1154,96718788228417968880746513),(1156,4746653365566915461932287771361414),(1157,8634058125027579117706),(1158,130307833077932),(1159,1085496168627437740),(1160,8892384587557446713513),(1161,7084382987553988771984),(1162,4722789847626051567654),(1163,8486484158686758821927),(1164,9150639008438275104906),(1165,103916265373852),(1166,38690090848697360352739384),(1167,118207634555014),(1168,14429642890),(1169,96218677321870),(1170,1400645325454360590),(1171,1396179110161997862),(1172,106115087360146),(1173,1918659564040838266886),(1174,113643749955256794804297784),(1175,10335928343),(1176,3416435),(1177,1360145914492403726),(1178,3039591),(1179,936862532081139847),(1181,128654740119690),(1182,1414193508939915290),(1183,1418659723963842574),(1184,118209782104209),(1185,1085473625350676636),(1186,1085473625417785500),(1187,11806425149669825175584),(1188,11437445227251558113302),(1189,132505379938511),(1190,128107534688406),(1191,13208332681418425950255),(1192,13892763783),(1193,13355929156955451023407),(1194,15975673097583686287386),(1195,1121528813870399654),(1197,96718529974000387191210001),(1198,13624287371),(1199,113643491664804369251631160),(1201,4722848419710847303727),(1202,12282110087),(1203,123709756735695),(1204,1085491220020134095),(1205,1089977224978096297),(1206,1053959968669909081),(1208,1396207697464320022),(1209,136352327213111),(1211,8302003222551797006486),(1213,8486470663288824971398),(1216,1040449725315760270),(1217,1013431426891849928),(1218,132506252443863),(1219,8080642278821190549639),(1220,121510599155912),(1221,995413729243439254),(1222,114363102478511),(1223,120406590734470),(1226,8855301946026721869968),(1227,9150670557827942711496),(1228,123709622509772),(1229,968389382498336903),(1230,136904298930380),(1232,8154433776310325674119),(1233,1121529363693240532),(1234,123709890977992),(1235,12013715603),(1236,12282282131),(1237,1094492919300546707),(1238,8855473062466562695215),(1239,14698537099),(1240,8634112159971199967296),(1241,7969961829225159319755),(1242,123709823836364),(1243,75264635363109005894017224),(1244,1121515066820534441),(1245,129204361674891),(1246,113813011087535),(1247,1085491219147604166),(1248,1035928531287302278),(1249,584378731421040985658298343599),(1250,12953493680),(1251,1080970025589129360),(1252,7674746360701251584139),(1253,2029371555880986820614),(1254,8634058125577939419334),(1256,869295895233265820),(1257,1116994424628740273),(1258,1116998823077920948),(1259,132506252378321),(1260,10335953035),(1261,15101264077),(1262,136354543091917),(1263,10403078286),(1264,1204366),(1265,106114684649640),(1266,12953518253),(1267,15101296841),(1270,12885958753),(1272,13892763787),(1273,1094495120471548054),(1274,136905573990569),(1275,133056142303399),(1276,101167352160403),(1277,123709823754385),(1278,4722803383716721393696),(1279,4722789871818260496410),(1280,1085497268072161446),(1281,1121520016703504534),(1282,130307833176236),(1283,916185041101089603360561643547),(1284,1085497268139204777),(1285,1085496168627806416),(1286,8670987647470515396778),(1287,86321461862534),(1288,1040449725517127830),(1289,114363102093451),(1290,1544765462205054998),(1291,1121528813467541680),(1292,8154037394664548139040),(1293,1035925232752582790),(1294,113809789468811),(1295,4722803383716721328160),(1296,9187577559523492823249),(1297,4722789852024635015190),(1298,4722911470107442470962),(1299,1053942371987087403),(1300,53332488683585),(1301,8486466158589753508040),(1302,12952477745),(1303,1950088878576943126),(1304,8486475169637500305608),(1305,1121523865061089449),(1306,1121520017039089872),(1307,8486331036855090659496),(1308,13208413754460270772294),(1309,824256049930616982),(1310,100615851229329),(1311,116010826260627),(1312,1040455771153162409),(1313,1121523315976364201),(1314,13208386729564038815782),(1315,8560329705974331457736),(1316,1040455772629491847),(1317,576512433376804890),(1318,1121530463808970968),(1319,8671005660219488985293),(1320,75264561576132708304060583),(1321,15101296721),(1322,7464226349789387355817909219360840),(1323,75264118786712700272099528),(1325,15101239504),(1326,12282208401),(1327,1085496168627699916),(1328,1040450275608510671),(1329,1121528814205984976),(1330,1228939),(1331,73148498413213370851410063),(1332,1121530462130938039),(1333,13355827335),(1334,9187573055923462799573),(1335,120956816359563),(1336,106114483200145),(1337,4464535439940503601184),(1338,119861331779735),(1339,596758433233301074223644999712),(1340,9529679895),(1341,72543851184601702682132624),(1342,119857237680263),(1343,101167352135827),(1344,133603012305043),(1345,9187564044875917402320),(1346,100615380738099),(1347,1058442681200550027),(1349,7933045820878834753671),(1350,9187573055923462873301),(1351,100949106390483070995275783),(1352,12953550905),(1353,69521130771167260804972683),(1354,4746653365566915466453483746058440),(1355,1540284404713799735),(1356,792729753094414482),(1357,33853797224871843798024232),(1358,1842034374364004401),(1360,12282085511),(1361,869298643475431581),(1362,1085473625753395357),(1363,594273484292653350436383457368),(1364,11437769549102730117175),(1365,188431),(1366,1085473625350701102),(1367,8855306451275415355536),(1368,1261591),(1369,1089972277175771305),(1370,75264524642109967228846280),(1371,118761685434451),(1372,1085496718383251629),(1373,136905372737756),(1374,10469777441),(1375,118211594018951),(1376,508960090381549647),(1377,4132561606655254822952),(1378,1089971726882881671),(1379,856719797112265680849350508615),(1380,8929206035155875692742),(1381,1085494518957662409),(1382,132504104698001),(1383,9187573052624927908041),(1384,132506990485680),(1385,1012735900909727103666564030482),(1386,827014676888993628745944915982),(1387,118207567044679),(1388,14698340497),(1391,15200693613226860347424),(1392,101167351947411),(1393,132506252443860),(1394,103367400792108542938767439),(1395,1089990971021205705),(1396,9187568546825404866761),(1397,1085496168560730313),(1398,1094496219714650268),(1399,9150679562277411545244),(1401,1121502422705299632),(1402,8560329705972183711912),(1403,1089971726278901906),(1404,133056410607751),(1405,136905572950073),(1406,9187564032779745624237),(1407,136903762043084),(1408,8560329705974532849870),(1409,1121529363693281496),(1410,9187568552323835470040),(1411,1121529364297220297),(1412,8892389116998885998797),(1413,101716906614956),(1414,1121528812594897041),(1415,8929206034601757237383),(1416,1121529912375042229),(1417,9187568541327712329912),(1418,7084346957107501006992),(1419,132506721984685),(1420,38689869442725882091987023),(1421,1085496168560664777),(1422,1094475326778867880),(1423,1008925627905630408),(1424,12323366350190788861966),(1425,544757697290793402271590924428),(1426,195166803951656),(1427,13892796561),(1428,13892722715),(1429,9187564043773251289260),(1431,8486479672687237652682),(1432,9187564044322335940742),(1433,136902151209143),(1434,127006881923177),(1436,1094493471136735379),(1437,1085496168627699915),(1438,9187564043225576104141),(1439,1058460275534569670),(1440,106115154485405),(1441,9187564044874642219212),(1443,1085495067505270953),(1444,100615851163782),(1445,13893157003),(1446,134703127920821),(1447,74962256289190917616443486),(1448,132505111371949),(1449,133606837706953),(1450,121510196502728),(1452,120408805294214),(1453,1040445326933483655),(1454,114363102445713),(1455,1089990971155439762),(1457,1053944029375701134),(1458,9150666051479267909830),(1459,114363102478481),(1460,130306356682952),(1461,123708951306375),(1462,12618090910408166268950),(1463,12618090910408166268998),(1464,1085491219147604039),(1465,8154447288208987906249),(1466,74962034905763282190729423),(1467,8892267498366054039708),(1468,12765570287955625000989),(1469,134705007132872),(1470,8892375600151817486536),(1472,1121528813870399686),(1473,1121520016837714127),(1474,1121523865262686420),(1475,1121523865061171369),(1476,1040449723772100783),(1477,4722776353871411855374),(1478,1121523863249158325),(1479,13892763793),(1480,10537361542),(1481,123709890822301),(1482,1639371844329545772),(1483,73450176591913751856472159),(1485,616567590663134072626495529160),(1486,1085463729074946190),(1487,15705333979),(1488,932356186829086859),(1489,981904030141407378),(1490,8486322025257252274310),(1491,896312544523829383),(1492,1053938531213361290),(1494,9187564045425740357849),(1495,1044962122311000233),(1496,114363102445743),(1497,106115221594269),(1498,128106460790951),(1499,118761685434503),(1500,1040428282691272873),(1501,117659959222411),(1502,74962293182699961126068424),(1503,66498447057536491931697290),(1504,96218677100583),(1505,127008760782983),(1506,1396179110161997846),(1507,9150670557278186627245),(1508,995413729444282515),(1509,1950085030084952078),(1510,106115489988665),(1512,118207634620554),(1513,98416425255046),(1515,1053938531213467790),(1516,1040432681274695830),(1517,7933036814229268979851),(1518,38688024552122086167150614),(1519,100615448510598),(1520,12282159242),(1521,9187568525932334817449),(1522,101167352037514),(1523,1013431426690441373),(1524,14630510679),(1525,1013429227130282184),(1526,12349530259),(1527,11208343687),(1528,1121520017039106255),(1529,136903963304031),(1530,1053963823470960778),(1531,981883135527706762),(1532,1049465171377447046),(1533,1035947225669755014),(1534,10537255051),(1535,1008923428546789520),(1536,111225898279992691517685777),(1537,38689426680315922522431502),(1538,16107184193),(1539,12322934001327489499150),(1540,70729134109445421756694666),(1541,118209849516210),(1542,11745280135),(1543,8892118868581959295122),(1544,869295344940548253),(1545,8043645166094993940544),(1546,11745247375),(1547,8523413693231168536710),(1549,101716571013289),(1550,995415378779332754),(1551,788225053686874250),(1552,106115154387089),(1553,1080977169931051089),(1554,85768417288283),(1555,9150670557278186635437),(1556,864770299802419233),(1557,1116978476005138460),(1559,614091105900292572028834799814),(1560,1085495068646342832),(1561,45195374578215704188600514972590653446),(1562,833266548525547670),(1563,8486335539904828006570),(1564,1053928081825947675),(1565,1013422628717961364),(1566,73450730012249808406995078),(1567,118209245298823),(1568,968374537145409671),(1569,136902151184556),(1570,824254950485901447),(1572,9799082127),(1573,119857237205085),(1574,12987016787981905813536),(1575,1013429777423040668),(1576,8486321992267675230262),(1577,6715263404610951700495),(1578,136904768495797),(1579,15100223569),(1580,121510666248348),(1581,869298093920968847),(1582,123159933321309),(1583,123709689503900),(1584,136902151110825),(1585,15100256345),(1586,1040455770549117063),(1587,123709286916241),(1588,96768768532615),(1589,1080992019110371495),(1590,9187577558973266985127),(1592,4722789856971967430685),(1593,128655277023401),(1594,1085497259615461425),(1595,8597223194671640666322),(1596,8855495627750747005067),(1597,1085491220020134100),(1598,1878060425422848042),(1599,2810159),(1600,8855491076861515391019),(1601,127005942538378),(1602,1103505618395398300),(1603,4908912642396202648349303235002568),(1604,10067525766),(1605,1630362445917470767),(1606,1121523315976298665),(1607,8892398125847945208020),(1608,1837532977048485940),(1609,16644833409),(1610,15033958529),(1611,1121502422369714342),(1612,436900845263970352),(1613,1089987120582672534),(1614,851277098341736614),(1615,136354474958935),(1616,136354475982937),(1617,100949475365900790123339790),(1618,106115154436265),(1619,1080981022584717456),(1620,128648968003659),(1621,963883576465236046),(1622,1103483076057931942),(1623,8302021236950171861131),(1624,96768768655499),(1625,1089972277175812262),(1626,74962292998031483535220909),(1627,8634058125027780444298),(1628,1121528814071316649),(1629,1044958273215070297),(1630,1085473625149415592),(1631,106114953126033),(1632,1013430877001801935),(1633,123709488234700),(1634,68009899714159784504950952),(1636,1085496714558021774),(1638,9150454358654328373421),(1639,113259362132049),(1640,69519986919880963575038067),(1641,120408805351558),(1642,9187577550725185020087),(1643,13208337187767973437478),(1644,1117016417009008840),(1645,9039994568394855858318),(1648,73148498417721920294600872),(1649,73148498440240468388593832),(1650,126457662332999),(1651,599232500292500697545736077446),(1653,74962293209700666021634218),(1654,101167351849095),(1655,12282208403),(1656,75264635363083714307678375),(1657,8043645193034236928064),(1658,133602945056915),(1659,1094475326510383247),(1660,864776896872185889),(1661,792729752087707787),(1662,16242204843),(1663,136354877808745),(1664,11745337483),(1665,8117553800061904306330),(1666,1058467422695686300),(1667,7674746360701922713739),(1668,1121530463808970936),(1669,74962256266689967145156752),(1670,828762948495360138),(1671,8265069165717538734161),(1672,11745280145),(1673,828762948898177171),(1675,9150639029324163661929),(1676,6937183316948720518830955654995990),(1677,38689094508318756245340177),(1678,8671005660219421343883),(1679,100615649910926),(1680,16309338339),(1681,13355924648408021327914),(1682,1058442681200779430),(1683,1013431426757615773),(1685,111829881547431942942285874),(1686,134706416476340),(1687,108203325485551235583762502),(1688,113811735593098),(1689,279803768429039432424491483185),(1690,12618117945200271351830),(1691,136903225057464),(1692,968375087236792467),(1693,1040432681274720431),(1694,1085495068646301872),(1696,1040437628540108969),(1697,4908922549542408554641803662852134),(1698,14497218655),(1699,15705260147),(1700,136904298914000),(1701,8486430115490425069607),(1702,75264524642109965081100456),(1703,96768767647783),(1704,118761685925911),(1705,4464548966684519170080),(1706,2744631),(1707,11437499296285676986415),(1708,1117021357562339383),(1710,1085495067438088337),(1712,10335936647),(1713,96718788444595699669393440),(1714,1396146123604934675),(1716,8634112112688173015079),(1717,91282533493058971835424782),(1718,136355549028417),(1719,106115489980561),(1720,828762948562706598),(1721,132502896590993),(1722,106115489964177),(1723,828762948831068275),(1724,10847144907794660253719),(1726,1914089222441812010),(1727,8523413693231168536719),(1728,10537279627),(1729,1085491220087267537),(1730,1085497267669303441),(1731,123709555335313),(1732,1013428677441200273),(1733,123709554925713),(1735,1396207703839662130),(1736,963870386218524806),(1737,9187573055923462873297),(1738,96718788480624495413166097),(1739,106115557032093),(1740,1121529912375124149),(1741,136902151151773),(1746,4722884448507866308634),(1747,8043744286523650171031),(1748,8043744286523650138254),(1749,136902151209141),(1750,38689205319406831364472861),(1751,1121528814205984849),(1752,1085481321462112361),(1753,130306960687304),(1754,1085489020795486384),(1755,2029371557530522935306),(1756,247726020206354471),(1757,1360184403841900582),(1758,1116996623853338780),(1760,1121528813467566281),(1761,136904298856652),(1762,1121520017106133149),(1763,136904298856605),(1764,119857237573770),(1765,7504788693721075031186426613301288),(1767,132506252443793),(1768,1414189110893363247),(1769,75264561576132708304052391),(1771,1639371844329496620),(1772,1228815),(1777,136904298954956),(1778,136904298954897),(1779,1121528813467705501),(1781,869293695404581009),(1783,11142189231282564972561),(1784,127558851551271),(1785,96768164479022),(1787,96718788228417418722279441),(1788,932341341543014539),(1789,108202661326189092844003375),(1790,1121528813870096557),(1791,788225053955334286),(1792,4169387534761486311456),(1793,70126220951324129169359015),(1794,7600923328665922953231),(1795,8265136755452319170704),(1796,72846488503912025076138128),(1797,981897978934050843),(1799,53175245572228331539964286925090848782),(1800,1121528813870317752),(1801,38689205319406831163146266),(1802,36574175430877293685628960),(1805,108202698242195238399959087),(1806,113643491624268673533354039),(1807,8006828266634064593036),(1808,13651108582384393183287),(1809,436900845263912989),(1810,1085496168627544240),(1814,98967926169768),(1815,108203104088588605979025455),(1817,1117021358501781547),(1818,16107184225),(1819,91282533384915406173888526),(1820,1080992560945946667),(1821,1080963428250927248),(1822,8855473044873370263623),(1823,1117005963795832910),(1824,38689795628729638756933664),(1826,85771571437601),(1827,16643792985),(1828,871584748658430967627746361376),(1829,14362091609),(1831,136902151053457),(1833,9664471073),(1834,1080949679992872993),(1836,1089975026022015142),(1840,1121528814071455913),(1846,1040450275608486038),(1847,8523373161384681005198),(1848,1085496168560468137),(1849,119310837670039),(1851,75264561576132708304085172),(1852,69520208325863988654358696),(1853,1035937327380496551),(1858,131951059804241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399986,get4 s2399986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3512443c1990635 0x1a8c371833d16e6 0xb219ec4d90a1a 0xb6080810301a2) (w 0x109430e884f0bcd 0xd1c33940d18bea 0x19ce22c875a868f 0x32e2351c5591601)) (q (w 0x35342ac853d032e 0x143c24e886c8dc7 0x2232436c33d09b2 0x136419e850f0946) (w 0xb5418d433d90da 0x1754237486d938a 0x22361b4835f0c32 0x1274536842514ad))) (q (q (w 0x27c45aa8b96915b 0xd1c1f98a610abe 0x157e19e84d90a0e 0x92409a81050d49) (w 0x115423785e70792 0xfcc4488b930896 0x147c19e84d90a0e 0x76413681470abe)) (q (w 0x13641fc87608d4b 0x179a352c6a5067a 0xca4483c44b08aa 0x147c35287af1252) (w 0xfb40ec84670abe 0xcf426c850707e6 0x178a2afc62909ee 0x136419e83ed1332)))) (q (q (q (w 0x2fa43e784f70abe 0x115453089b68abf 0x142c352c49d0896 0xcf41fb83f31122) (w 0x13642af849d09ee 0x278407c81368abf 0x25661ca83d29273 0x157e5f4855f0f9d)) (q (w 0x4a24b0c0f3176d 0xd7c23741298226 0xcf425f84d892df 0x3cc55f8136897f) (w 0x131c234813292eb 0x45c4ba800888d3 0x20ac23488c90996 0x136425f85e3092e))) (q (q (w 0xc62234c55f067a 0x136225fc31b1b7a 0x13e22f1c33d10f2 0x137443a84f988d2) (w 0xcf41d684d90abe 0xcf446c84f890eb 0x1abc5b2487989b2 0x1a1c396895f0fe2)) (q (w 0x200415b80e5178a 0x142c23d88030f36 0x76431285230f9e 0xfdc43a84690abe) (w 0x21e419e84d909f2 0x13e42f18bf288d3 0x189c234c4690abe 0x36dc5ee44f789ee))))) (q (q (q (q (w 0x13e63158881112e 0x220427c838b0f0d 0xdc43d781c904da 0x22243c4887b11fe) (w 0x464026803518f2 0x3741e483c5026a 0x112c530897708de 0xf544488b930c12)) (q (w 0xfe41fb83ed08d2 0x7645f487cf07e6 0xcf426c850709ee 0x136427b83ed136a) (w 0x7665f487cf067a 0x2fca1c5c08b0271 0x1f3c0ec88910d4a 0x13dc1f983f717d2))) (q (q (w 0x11a4313833d09b2 0xcf6539880283b3 0x313c08c80ed1791 0x2f444268328878b) (w 0xeb41e284e3021e 0x11a647583068793 0x1a84343828d0f35 0x56c141824908d2)) (q (w 0x303c491820902b2 0xbdc023804d000e 0x1922146c2fd0222 0x444082828d067a) (w 0x1d82146c1d90812 0x8143c48469842a 0x220414644d98416 0x134088840909b2)))) (q (q (q (w 0x9b417e82d3008e 0xb4e5398794851b 0x85c41e8e391495 0x35b410582050f12) (w 0x1ce418444d983b2 0xa346b684d911d6 0x115c06e80f504da 0x11c6278c85026e)) (q (w 0x188c1e48111009a 0xa360ec850f020a 0x1c54c82330f5d 0x7643274457809a) (w 0x6fc035859a89b3 0x1fdc3b087c10fba 0xf5420484f783b2 0x82c738886c89f3))) (q (q (w 0x115c3c484f90f5e 0x157e4b9878a88af 0x1f722cdc62f0ff9 0x178e3fb87c109ea) (w 0x200c2cd873f11a6 0x112c07a8a3108ae 0x11c62c8c4f026e 0x133414683c90222)) (q (w 0x76428781050c46 0x14cc07a80d0851b 0x1864003898b08de 0xf1422588ad1736) (w 0x22345c98329190a 0x34628783ad051a 0x344146c9210265 0xf2644e87dc878b)))))) (q (q (q (q (q (w 0x200a22bc72b09e9 0x1a8433a884105a6 0x22040ec88eb060e 0xb4e3b0826d042a) (w 0x2c5c487820b09f1 0x1ebc49489070a66 0x22b4518846f05a6 0x3d4031844b0f12)) (q (w 0x4d4627866d081a 0x316428789db0266 0xf144ec80070c46 0x25243cd42d381a2) (w 0xdc44d6831b054e 0x21944428d6b0416 0x200c2cd87410e86 0x14ec44681d90f12))) (q (q (w 0xda41af846f0bbe 0x37407a89d7081a 0x143c099866d00c6 0xb4c2718bfd09ca) (w 0x188c06883c513b2 0x219c56383a281a3 0xb4e0ec837d0e7a 0x1ebc64a814d0a01)) (q (w 0x236a183c1d90fce 0x2814704820b09ee 0xb4c3728307115e 0x13a42668761199e) (w 0x1f043fb87e70b42 0x119c00442d38fba 0x188c1698d8112c2 0x20ea169c0d109d2)))) (q (q (q (w 0xf16374830783b2 0x1d8442d821909ed 0x25840048d8117fa 0x1ff41ed862308ce) (w 0x13a416987e70f82 0x211c27a40d181a2 0xdf439e8867077e 0xcf43cd42d383b2)) (q (w 0x16d44cb8aef0f5e 0x282c6da8b930416 0x188c283849d0936 0xcf63f381d901a2) (w 0xf2418586d509e9 0x2e4c46e88eb0582 0x13343fe87af1006 0x1fdc3ee849b093a))) (q (q (w 0x1f043f3862301a2 0x4f43b5433d867a 0x13e609e877689ef 0x177e3d7849b1726) (w 0xcf6068833d0fce 0x13d40358bcb0dbd 0x6d43ee83c90ec2 0x8cc3c487c10fee)) (q (w 0x36d45c9820b0482 0x188c26685070936 0x185c256460981a2 0x8fc315c1591766) (w 0xc8c1d68a0b1b6a 0x182427484e7115e 0xcf4068844f0c46 0xf242cd8456867b))))) (q (q (q (q (w 0x1fdc0ec87dd1006 0x127424d8b930f82 0x188c19e87e7099a 0x11ec50c433d81a2) (w 0x1e2222bc1d913da 0x3b40318c151ad6 0x1e82304c133026a 0x52c3d346498296)) (q (w 0x1824082864909ea 0x20ec31686dd113e 0x12b454186170176 0x27b419184cd08ae) (w 0x13ec27383ad1416 0x82c3e081d9089e 0x139c1d686231b6a 0xcf4068844f09f6))) (q (q (w 0x13f416986e488af 0x1fdc3ee87fd07b6 0x188c26684570f82 0xcf44f680d108f6) (w 0x7644fe42d383b2 0x22bc0d1862a88af 0xc8c3118a0b1b6a 0x13a422784e7075a)) (q (w 0x393c0ac460989f6 0x193e538862b9b36 0x308c538862b0959 0x76423d873b09f6) (w 0x13a426686091c6a 0xcf427d84e70646 0x34616980d1089e 0x139a169c8611725)))) (q (q (q (w 0x1f4219ec323064a 0x17dc52644ad8c92 0x52c0a3875689cf 0x18ae11f8c608c13) (w 0x19260ec81650cf5 0x28ca33ac3ad1779 0x1014287467b8aca 0x1abe06086ea8d0f)) (q (w 0x318236ac1db08b5 0x200a375c2cf1372 0x76450f472b8b36 0x1cee67789408e73) (w 0x1f5a39ec22b18c1 0x37aa3c3c7b307b6 0x13bc3b3483b9c9e 0x76440844ef8f66))) (q (q (w 0x101e11a84069023 0x1e8a423c2170611 0x1ea2426c6091852 0x18cc3d7483d907a) (w 0x5943a6486d9006 0x30143d7474d8eb2 0xc5c4e389d290eb 0x113c51848798632)) (q (w 0x38d43f3488d8896 0x1d060ec8740912f 0x27fa456c1d914e5 0x15942dd48d983b2) (w 0x248e53a82a091bb 0x344518888d190d 0x117e0ec845e92bf 0x13fa281c1d90a05))))))) (q (q (q (q (q (q (w 0x76425d44ff83b2 0x12e60ec84b88977 0x140225bc1d9096d 0x76427e450183b2) (w 0x118e0ec846289fb 0x1182232c1d908c9 0x76425e446183b2 0xefe0ec83be897b)) (q (w 0xef21e0c1d90781 0x7641e143bd83b2 0x22ee0ec88ba8787 0x288a275c1d909d5) (w 0x764512497383b2 0x20660ec881892eb 0x1cfa316c1d90c59 0x7643a1473f83b2))) (q (q (w 0x25de0ec8ad28e87 0x2a3a40bc1d9102d 0x7641cd497983b2 0x560ec80148737) (w 0x2de240ec1d91039 0x764410497d83b2 0x25fe0ec8c989043 0x218a4c5c1d918e1)) (q (w 0x76434a486383b2 0x21a60ec88688d2b 0x258a4c8c1d91aa5 0x764476496383b2) (w 0x264e0ec8dac91db 0x300a48ac1d91229 0x764709499783b2 0x26b60ec8a4a933f)))) (q (q (q (w 0x38524dac1d91c45 0x76470049b783b2 0x271e0ec8da49373 0x2332018c1d90061) (w 0x76448e48cd83b2 0x20c60ec8830923b 0x392219ac1d90669 0x76441149cf83b2)) (q (w 0x274e0ec8aa69047 0x16200cc1d90031 0x76468d405983b2 0x27ae0ec8d4293d3) (w 0x2d3a4f6c1d91a31 0x76472049ef83b2 0x16a60ec85a893e3 0x31120ecc1d9084d))) (q (q (w 0x41425e4427803e 0x28ac1d58a9493fb 0x28aa4ffc3f70b82 0x257a50cc3b314c6) (w 0x366c0ac4a1f934a 0x289610287889447 0xc6a519c06300d6 0x15945c34a4b8592)) (q (w 0x1ae616686b894af 0x118a52cca2f0df9 0x20bc5974a738da2 0x1182417c49d07ee) (w 0x248c2f34a15942a 0x2a2611987889247 0x20da547cb1702b1 0x23c3c44a95836a))))) (q (q (q (q (w 0x1adc04a83c29533 0x197436187610206 0x1e2436986cf046a 0x39415786f908c6) (w 0x974491409586fa 0x197603587608207 0x17d46d946cf8f82 0x2fd237cc6190b76)) (q (w 0x2a7e17c8a2b0006 0xf0c29780631781 0x6fc361881f0f12 0x178c43486db0356) (w 0x1ddc1e4837d05da 0x1f043d783330fee 0x2a0c2a287f1153e 0x20045c986230df2))) (q (q (w 0x1f3c3ee8abb099a 0x158c3118a0a8df3 0x1be655d88010df2 0x1fdc08180950f35) (w 0x8a40ac86230a3e 0x1f04199847b0fba 0x21a204ac7cf0fe2 0x6fc47581038212)) (q (w 0x1ddc31187f706fa 0x1ddc09e80950f12 0x184430b87c10f5e 0x16ec59785450aca) (w 0x2e4c1d98a631b6a 0x1be42518989133a 0x1f7455d84cd1002 0x7a45fb40959a92)))) (q (q (q (w 0xbdc35781370266 0x188c28f890704e2 0x27d430e8a210b72 0x2e4c2fa8a8d0c32) (w 0x254201850713ae 0x56204acabb1002 0x285c083819f03c6 0x186431085f70806)) (q (w 0x2694083c4a30ac6 0x25655d8801012a 0x269a083c1071001 0x147c2f389290d5e) (w 0x29a4526861d0896 0x2aec04a8c85189e 0x25445788010c46 0x2546cc8a5702b2))) (q (q (w 0x41c55d89a51002 0x29d400287fe820f 0x21c413985e71746 0x9041198b93062e) (w 0x147c30886170636 0x2a0c5058989165e 0x127440080950c46 0x2aec08385070946)) (q (w 0x1422083c8010c4a 0x840c341e9934a 0xdf456a87c885ef 0x1f4c1c787c28df3) (w 0x1f0c70d878e8f93 0x7c5874a178fa6 0x384413d8d2c9443 0x124c35a4a8d949a)))))) (q (q (q (q (q (w 0xcac1e0448f891e 0x6d44314a9f8a82 0x21742814aa786fa 0x7dc6f883c0957f) (w 0xfcc3528890958f 0x82c133878895a7 0xc346b1830b054e 0xb14656861c95ab)) (q (w 0x2b766da850e95b7 0x23d2577c25b1a71 0xe942d74af181de 0xf8437287150a02) (w 0x18742b18828874b 0x134428048298c42 0x11ac31043d787ae 0x25364a685689603))) (q (q (w 0x3422587c19f1565 0x1ab2596c2c5195a 0x7ca05ac43b016a 0x78c1b2418d831a) (w 0x1cdc4bd4b3794c6 0x2afc4824737800a 0x2d162cc8850957f 0x27a5a7c1b50b25)) (q (w 0x6340b7409f832a 0x1aa444f8e0e831b 0xaa4174830896ab 0x6b40d9864102a2) (w 0x7dc0fa815d02c6 0x13f25abc6a9113e 0xf163188483078a 0x143227ec32b08c5)))) (q (q (q (w 0x1cf40ac4b619b6a 0x36d25b9c8a71b36 0x79412c4b79847e 0x27142878b7902b2) (w 0x9042048dcf159a 0x2dfe0418b9c96f3 0x18b25c3c00719f5 0x36d41694b978d52)) (q (w 0x205a5ccc4091b9e 0x233c1e04b9b836a 0xf1a467c3db0a06 0x2db43d043c7874e) (w 0x1b5e36b83be9747 0x2b9202cc0590f59 0x150a572c38f1146 0xfdc59b4bab82fa))) (q (q (w 0x236620d88d8976f 0x12f25dec28908c1 0xedc0964bc98836 0xa961528882876f) (w 0x220e2ac8bad1499 0x21b44ce83fd1b8d 0x28625e7cc9510ea 0x128c24e8ae30752)) (q (w 0x21b44ce83fd0942 0x235250ccc9510ea 0x1f745318ce50792 0x25426689830766) (w 0x12743e784a308f6 0x21d4436899d07fa 0x260e50c8bcf192a 0x143250ccd0d0f11))))) (q (q (q (q (w 0x21b44ce83fd1306 0x32524c1cc9510ea 0x2f3e4c1887510ae 0x1b3408e80fb08c9) (w 0x235436f86d90cc2 0x23ac3bb83c912fa 0x2543ee841b0f5e 0x3ee64a886d10ea)) (q (w 0x47664a89830a1d 0x25446ac5c71605 0x21d464a898310da 0x32544c18bd18a16) (w 0x2f760fb878897ab 0x13345c980ff01f5 0x106c57284650a16 0x1b0436686270fba))) (q (q (w 0x15643f88333071e 0x21b404a806317aa 0x2f3c3e087cf1306 0x21d408e840307aa) (w 0x29e423240fb992a 0x1b0446986cd0972 0x31a409c40ff8d7e 0x564162818714fa)) (q (w 0x1b3c3c48cc9040e 0x18742dc80ff071e 0x10241ea8b0313ea 0x11545c984cd01f6) (w 0x2c143f8833313ae 0x2f3c3e089830b8e 0x100c4d287dd0836 0x21d404a87cf023a)))) (q (q (q (w 0x260c2858c9510da 0x2e043f840fb992a 0x21b443a832b0666 0x3fe5e787c10f9e) (w 0x1454295854517a1 0x1b0437b87f71306 0x3ec29180ff0782 0x1f0443680950b8e)) (q (w 0x325443a84090d9e 0x27d608e83d5179e 0x1e6c0bd829b131d 0x18c103815b124e) (w 0x1b141d183c10fba 0x14ac37e86fb0d22 0x1e245ea85450b72 0xf543e082a713ea))) (q (q (w 0x2ad43f8851501fe 0x47420185c70a46 0x25407d87f7179e 0x1bf664a886d10ea) (w 0x6ec08a8d0d0f35 0x1e240ac84cb04aa 0x17343678a3306ea 0x24c43ee83c1077a)) (q (w 0x1bec37a841b0d8a 0x11542fc852b0b96 0x15142b285b90bd2 0x1bf431088290c3a) (w 0x3fc55a87f10a2a 0x2f3c3e087cf1306 0x275c20183fd07aa 0x148c08e84090ec2)))))))) (q (q (q (q (q (q (q (w 0x21b443a80950b8e 0x3ee07d87f7192a 0x275c4c28b051119 0x171c07d8b0707ee) (w 0x21b44c18c95012a 0x2f6c3c4409590ea 0x325404a850e81f7 0x4243b940959306)) (q (w 0xca45318a4e81ff 0x1e2208ec3f51296 0x1a444a443f58406 0x1f546e88c388b97) (w 0x1c722fccdd105c2 0xb8a367c16504aa 0x157a37ac1d7039e 0x95450a426d84da))) (q (q (w 0x1bee633850c8abf 0xa5237ec2c511a1 0x21543c4471d84aa 0xd8e1b186189053) (w 0x24438d80c50271 0x21b60758007000a 0x287243ac4d915bd 0x106c232488d9426)) (q (w 0x260e5cb830a9293 0x263e72286090f45 0x2cc4014800312b1 0x140788af692b3) (w 0x16c426c871493eb 0x291c1af853a942b 0x287611085ae8a77 0x1d0c43a88fd0c09)))) (q (q (q (w 0x28ce0de8dfe8c0b 0x21d253cc6d108c9 0x1be41df4adf842e 0x226644c873e8df3) (w 0x1d0a572c09511d9 0x329c05b4b978d86 0x2860508e1e979f 0x2e322aec55d0b85)) (q (w 0xb340864b8d84ee 0x2f463838742821b 0xbde10282f70405 0x140a280c3eb0a01) (w 0x64c54d4bd587b6 0x155e14385569537 0x1d0a5edc3a90799 0x32040fc4be9910a))) (q (q (w 0x120435a4bf383ee 0x2e5c35b4bf588fa 0x1a84396841c8d6f 0x233e31a88ce97ef) (w 0xc5c0cfc19f1c59 0xbb44d64c038632 0x8844764c058212 0x5041768ae4981f)) (q (w 0x29cc1834ae585fa 0x1412614c3331833 0xd844c44c2d8112 0x30e61e783d106c3) (w 0xf4428683610a1d 0x279404a4361879e 0x157e20d855e988b 0x2e161928b8518b1))))) (q (q (q (q (w 0x311e51a849d143d 0x12e2637c4a30a1d 0x2f0c4734ab7956e 0x82403a824698e3) (w 0x9fc67840759962 0x2f465e8857898f3 0x28125f4cbe903ed 0x28bc3164c8183ce)) (q (w 0x321612a8816945f 0x1d7a643c21703e5 0x192c5e24c95856e 0x326624580e508c6) (w 0x554656c36d0ad1 0x47265cce770c36 0x12c1e34cc78b2e 0x33261578292878f))) (q (q (w 0x301e3f38c070f81 0x248a665c8051b69 0x8a40ac4cdd8c4a 0x1edc69587b099bf) (w 0x33a63d987bd0f72 0x33ee5c9827d1bc5 0x1e7a4a4c3331291 0x3343ea4ba39746)) (q (w 0x30a43a940cd8fb2 0x25418347538eb2 0xa7614e87e28fb3 0x332539ca730fb1) (w 0x1eca066c5cf0836 0x113421a4d15866a 0x1ff410b87ae9a33 0x2d7c68c861c9a37)))) (q (q (q (w 0x308c68787e29a33 0xc02b836a9847 0xb461688d0880af 0x54c0ab8b0d0bea) (w 0x343e6c98b36961b 0x371a694c3df0781 0x17dc6844d399122 0x248c5884d3f858a)) (q (w 0x248e162825d0bee 0x305c0018bc3183d 0x8c418d4b1182fa 0x351607284629a87) (w 0x277c42c4d53890a 0x70447349df811e 0x23c07a8be110fa 0x356e4ce862090fb))) (q (q (w 0x2162303c0030c0d 0x2fea6afc231170e 0x89418d446b88d6 0x2cca5fdc0190592) (w 0x5c4678815904fe 0x2fee5fd80190592 0x22c46b3c29f1665 0xb245fd831b0032)) (q (w 0xe9c1e84bfb8032 0x77c5994d6d87a6 0xc6c00c819702b2 0x2aba6bdc0190592) (w 0x36360aa80190592 0x14dc1e883d51429 0x27145c6820b0a8a 0x361a6cec0191666)))))) (q (q (q (q (q (w 0x1f8c1fc84ab1872 0x5540c28d8d1b3a 0x943c480311af6 0xb2450d831a9af7) (w 0x5e45574d8d804a 0x5626c6cd8d0592 0x308418d8d9d83be 0x35ec03f8d8c9b3f)) (q (w 0x2c7472c4d7b8032 0xc6c11e82371666 0x1f9a6c6cc970592 0x258c3fb4da18062) (w 0x2ccc1738e590c46 0xb246bd8c970492 0x36726bdc7890032 0x2ccc139831b032e))) (q (q (w 0x6416482a10546 0x65c5574d7b9af6 0x296c4704da38636 0x9cc6ce4da587f2) (w 0xb24599831b1842 0x36b608281249b3b 0x2e4c6e383b10d2a 0x128c4ce80db05f6)) (q (w 0x77c375825f0942 0x2abc6d182e71cb2 0x35ec3da82c91666 0x645fd87890062) (w 0x645258e3b0492 0x368c64b4db397f6 0x2fec00c82c91b66 0x1ecc70588d89b47)))) (q (q (q (w 0x1ef43d884cd09be 0x14d466e849d13f6 0x9fc5c68a6919aa 0x77c0d281591682) (w 0xc6c6c68c211b3a 0x35ec3da8da31666 0xb245fd87890062 0x14dc6d247b18032)) (q (w 0x367c0d284a3171a 0x350c599831b1b0e 0x1f0444b8c970592 0x1ec43958d9d0f62) (w 0x128469c87c0834b 0x1ec444b86eb10e2 0x1ec439582c702aa 0x2fee39587b08f7b))) (q (q (w 0xa7a69cc2c91889 0x5645998aaf18f2 0x6943d882c91a72 0x5620d2cbfb0f7a) (w 0x31ac64b47b1988a 0x1ef612e8d99021a 0x2fee1648d670f61 0xa7e161829f062d)) (q (w 0x14346da823902b2 0x2fec64983f710ae 0x32f418d4bfb834a 0x2fec00c82c9053e) (w 0x37f40ac4bfb834a 0x18941f7895898d7 0x338c2e08ced0c46 0x1d1c6fe81e71662))))) (q (q (q (q (w 0x32f41648af302b2 0x2ccc189831a8e8f 0x16ea3a3c2c90e8e 0x13b447083b30a6e) (w 0x5642008b4118be 0x143461c80211436 0x8e41fb885714b6 0x14de3a380191926)) (q (w 0x15fc0c2877f1399 0xf441e680210756 0x14dc69e85c10d3e 0x1d1c00c8c9307ee) (w 0x621d5c1a517f6 0x217c1d545379926 0xc6a1d5c7c1034a 0x23ec4b447478466))) (q (q (w 0x26fc2b58c2f0986 0x170434f817d0b32 0xb241fb8d3d11e2 0x8cc16182c702b2) (w 0xc6c16480191926 0x6941d582330f82 0x1eac69587a0834b 0xb1e3d387a50f3e)) (q (w 0xeae19488fb18f5 0x170a261c48309fd 0x85c71c469f8aca 0x1eae1938b088eff) (w 0x2122478c3f318dd 0x18dc6b14849800a 0x2566621809491f7 0x14020ddc1bb16fd)))) (q (q (q (w 0x18d45ea45018c6a 0x1a9619286a49613 0x36521d2c6350749 0x54c02b46338c66) (w 0x2a4e5498a2a80af 0x19d24e0c0051381 0x25402c46758646 0x2dfe15b8c9880b3)) (q (w 0x2b52484c08f1211 0x97466e46378c6e 0x16a631c85a895ab 0x233231cc1cf169d) (w 0x4ec016459b8b36 0x23361fc8b66805b 0xc3617e80950619 0x1caa235c02708d5))) (q (q (w 0x18bc48e4b4f92b2 0x247604a89ea8c5f 0x1cda4f5c63513e1 0x17dc56a40ef81de) (w 0x166e300859a8e6f 0x24324f8c5591655 0x24364288365161a 0x2a6a56ac8b50f11)) (q (w 0x2da41e74b0d841a 0x17642374807900e 0x2d9e73c88708bb3 0xdb45b383110b89) (w 0x14dc5758c810a1e 0x171600c872b1286 0x17142f0c5e10e55 0xca46c184e11286))))))) (q (q (q (q (q (q (w 0x6439584df09ba 0x332c43045c58a6e 0x1cac2e28233134a 0x171631385370032) (w 0x7ac1888b4116cd 0x2c5c556859d02b2 0x279c2b585e10c4e 0x64395885f0b8a)) (q (w 0xa6c3ff459d8a6e 0x5645888af9182e 0x291c2dc831b138a 0x167431386250a46) (w 0x143442f89e70812 0x17140d283bb130a 0xa6e29b80190e56 0x1aaa2cec4090ec1))) (q (q (w 0x1f2226ac4d709aa 0x7940ac44d78df2 0x90456680a7138a 0x14dc3958c210812) (w 0x69432e8aac8b8b 0x1e2232ec0630b8a 0x178403581db173a 0x69442f865d0ec2)) (q (w 0x197639580630b8a 0x1be611287190631 0x18232ec65d0031 0x171409083b500e6) (w 0x217c6e7801904b2 0x90456685370812 0x7940f380aa80c3 0x10241208acd00c2)))) (q (q (q (w 0xdf408140618a6e 0x2ae3bb87f7037e 0x1b0c02a832d0781 0x12e436f86db0cc2) (w 0x14cc23787cd0836 0x12ea02ac3750b16 0x42402a81038dae 0x34d202ac7750276)) (q (w 0x2bdc36c80dd0d9a 0x1f3c20d89a90972 0x162c29a853308de 0x1541e4810306ea) (w 0x1d840ed86231002 0x10e426687dd00c2 0x141c47b8b170896 0x2d441ea83fd09da))) (q (q (w 0xa6c32e88af05ce 0xc640f381a50a6e 0x1e2202ac85f0472 0x133402a80ab19d6) (w 0x76c17388af034a 0x1f7411c831903ce 0x32d418c40558536 0x196469a40ab8472)) (q (w 0x200c3bb87cf005a 0x1834401410386ee 0x2c5c40085450b92 0x12f40da87f70c46) (w 0x234c39782e305c2 0x1b1c35f86c10c9a 0xa9c32e81a5077e 0xc64173815710e2))))) (q (q (q (q (w 0x1f745a883d50472 0x14dc02a850b08f6 0x22bc1e480ab0f12 0x26a457b40ab8536) (w 0x200429a810301ba 0x188c2c58439162e 0x1fdc4eb8985184e 0x11ec055837506fa)) (q (w 0x1d843ee80550a16 0xa9c0e48061034a 0x76c457815710e2 0x2d4411c831903ce) (w 0x1f3a02ac5370536 0x1334285847b16da 0x12e420d87ce80c3 0x19e446986cd00c2))) (q (q (w 0x56c06e81f70cee 0x188c400829f0542 0xf242ff80bb0fee 0x271413982e70416) (w 0x5643ee85e10586 0x197414d85370032 0x18602a8aad10be 0x19dc46986ef09e9)) (q (w 0x2ae553884107aa 0x15442f8c1100c1 0x186020812280ab 0x1d543eb8ca30fa5) (w 0x1cac00c40bb8f86 0x31b414f401980aa 0x1494599887104fe 0x15608d80190592)))) (q (q (q (w 0x1f7446587170df9 0x200433c86cd16da 0x11ec39b80dd03ee 0x1e2471d853502b6) (w 0x2e3414f8a690542 0x9fc139820b11c6 0xb24599831b10e2 0x1543f8811b0032)) (q (w 0x127413f8a6880ab 0xb243f387cf10e2 0x46c02a80191666 0xed437d40558c6a) (w 0x2abc662801b014a 0x3354678836d0942 0xa7c13f8b8d14d2 0x31143f3887102aa))) (q (q (w 0x641648b330636 0x46c02a80630c6a 0x2d043bb40558ffa 0xc6c622819702b2) (w 0x40e02a80190592 0x339465188a308c5 0x1d843e787f100d6 0x290c3fe81218776)) (q (w 0x1e2423d849d0bb6 0x68c65286eb0c36 0xa8c06e8c97034a 0x2d046598d8d0636) (w 0x40c44b80550eee 0x2d043d880190592 0x6416480550eee 0x320c6628d0680ab)))))) (q (q (q (q (q (w 0x12841b68063026a 0xa7c6368cf1155e 0x56413f8a69171a 0x2ccc164831b03be) (w 0x33c43c48be90032 0x56414f815b04fe 0xc6c1058b3303be 0x40e02a80190592)) (q (w 0x641648a6f094d 0x36c25188711726 0x325c25081550182 0xc6c0cb82a317c6) (w 0x6408186eb0592 0x150c2c38ba88207 0x292c00c4123884e 0x29442eb8a3683cf))) (q (q (w 0xb24636815702a6 0x2c746e942738032 0xa6e00c82c9146e 0x5dc5288a810011) (w 0xb24139829b02aa 0x641648be50032 0x641648be482ef 0x96c4f2815884e7)) (q (w 0x2453f80190592 0x5dc13981790302 0x48a0bbc0190592 0x2f645e98ced004e) (w 0x64164817d1a76 0x23e465c8ada8247 0x48c3118c691162 0x325c15180c102ee)))) (q (q (q (w 0x186a0c0c0190592 0x25ac13a8adb195a 0x5dc09182c91cee 0x2bca139c019192e) (w 0x33b40c088b11812 0x48c13987bd0592 0x304004801902ee 0x641648c970546)) (q (w 0x6040fe831a8303 0x9ce00c81770592 0x564112871915e5 0x6040b880190f7a) (w 0x5c613981770246 0x5c452889f90011 0x5ec00c81230592 0x31b2091c1770302))) (q (q (w 0xa84151897b0bba 0xb240d283bb01ea 0x5c609180030032 0x1f7c3e28cbb1851) (w 0x2abc06e80310346 0xc6c33681330f12 0x6416481a50222 0x5c4091810300aa)) (q (w 0x5c6725881c8063 0x22920bbcb971945 0x286c0fe819704fe 0xbea0c0c00318da) (w 0x6046c6829f0062 0xb24599831b03be 0x1e22018c1230032 0x40c02a81819b42))))) (q (q (q (q (w 0x150c4dd852284e7 0x22c458e8adb1ce6 0x9cc13384a9044a 0x6941dd8c970546) (w 0xc409180190592 0x48c0be81808247 0xc608180550062 0x2cca02acdfd13e1)) (q (w 0x8e411f81590626 0x66018801903ce 0x2072018c2150ead 0x189c1e34103999e) (w 0x33447441239112 0x140a066c8991262 0x1a743cd4181890a 0x2ee20d2c7e71006))) (q (q (w 0xbda0f3cbaf0346 0x65c51d4273837a 0xa7e65487dc8537 0xb0e3e087fd180e) (w 0xefa164c9eb0ff5 0x2fdc3fe43138e12 0xdde1178cde865b 0x361a1dac33308bd)) (q (w 0x317c1fc88cd17d6 0x23c264813487fb 0xa543258464884f 0x23c45bd850888bf) (w 0xfdc3d58883175a 0x38f43dd44a78ab2 0x113c4028b7c8953 0x11840728792889f)))) (q (q (q (w 0xf6c3ce43b5876a 0x8bc34f44b98f52 0x14262cb88dc8993 0x23b203ac1c100e9) (w 0x72c0dc45358336 0x72e17082df007a 0x47a29bc2a71815 0x101467d411f86b2)) (q (w 0x26646c445c59b8e 0x7a213ec27d1986 0x18542f341e9905e 0x1fb459c825f1356) (w 0x97c21782690a3e 0x113c58242699672 0x215c50f45c98ab2 0xc48545d7893a))) (q (q (w 0x17761be83be8bb7 0x1e722f0c3331a5d 0x2b92306c76705da 0x122c5fb4635842a) (w 0x19660da89ac8c97 0x1e822aec23f0ab9 0xf7c50e465d855e 0x1fcc69587ea8cc3)) (q (w 0x1a763e587f90fae 0xb043b180190ec9 0xb243f2469f856e 0x1b2c4be42c98f7e) (w 0x34235fc41b16da 0x1461e46c18c4a 0x1b5e2e38b068d97 0x1b660d9806d0c91))))))))) (q (q (q (q (q (q (q (q (w 0x15ca36dc0e71ac9 0xd921ccc3990742 0x331a1d7c851075e 0x4f43b64573864e) (w 0x1bbe62887948dbf 0x176a37dc4831039 0x23c1048ba50052 0x17ae1c485ea8bb7)) (q (w 0xdfa37ecb930a19 0x11741494709865e 0x146c37982ab1046 0x1a443a1881f0a5a) (w 0x36e44d642ab8c5a 0xe445d0452d8d2a 0x44c6b086ba8e33 0x15ac1b688568e5f))) (q (q (w 0x2e0c28545678ace 0x33439f47379b8a 0x1d64695875a819b 0x66e0cd88748f63) (w 0x24da3dec22115c9 0x13ac3d447c3803e 0x232275c7a30e9e 0x3dc4cd408d8006)) (q (w 0x1f260aa89948f8b 0x181610b86051321 0x15b234fc69f0ee9 0x308a3e5c53d034e) (w 0x2b2a3e6c3d5146a 0x297c194835f0bb2 0x29b45268329159e 0x17662ac83af15fe)))) (q (q (q (w 0x1fb62b28b470c41 0x28423fcc96f1461 0x1ac3ad485f81da 0x3142f348838f72) (w 0x4dc0238119085e 0x10bc42f48a38266 0x39bc04580850012 0x217e1108760885f)) (q (w 0x2ea202bc07300ad 0x237600488cb8112 0x7f603181fd153d 0x61a471c0c712f5) (w 0x8c403e8207110e 0x3e2443c0050032 0x23a64f081370032 0x186235ec6bd1801))) (q (q (w 0x23de2858c4f08aa 0x330a015c02b00d1 0x402034c9851b06 0x162a080c02d087e) (w 0x26242278533191e 0x215c314883f11c2 0x10fe1fb8a5b0a1a 0x3604314c3850011)) (q (w 0x5c0b6483f8cfe 0x23866d58c0282db 0x25cc47cc2e71521 0x7d40fb8db90a5a) (w 0xa4a49bc62d113e 0xc6c17382a70a5a 0x24dc105852d8632 0x1ffa49bc62d0d22))))) (q (q (q (q (w 0x250e06e813314fa 0x14b631686910a59 0x361c255807f1871 0x22c28244ab87f2) (w 0x137c6e089a492d7 0xf6435a496f9576 0x123c22b881d099e 0xf5e18386e907ae)) (q (w 0xaf610882bd10e9 0x52c1608495157d 0x26565b0885687b3 0x20d24cdcadd0a19) (w 0xadc14948358742 0x16262c483d29353 0x143a4d5c48b1a89 0xfdc1b049e19872))) (q (q (w 0x6760a9819c93cb 0x27c659b85590a75 0x264a4fcc2711151 0x1444854145828a) (w 0x14465b490b87a6 0x2a6a4c9c3510c7a 0x1f41034a1d86b6 0x81c5da83d0946b)) (q (w 0x78c2db88fe9477 0x26f44c689f70b16 0x16de51d85c283c7 0x12fa1f6c3ed167d) (w 0xf1c2c548ff8032 0x263602f8744878f 0x5624fbcccb05a5 0x15140fe4a3b98aa)))) (q (q (q (w 0x3ac60a88e683fb 0x7045f04a4b9152 0x34a2525c8a91496 0xd7c2df87a9172e) (w 0x1f4195834d0e9e 0x15f410388e500c6 0xa6c0d38c1b0f3a 0x31416c88c31482)) (q (w 0x2f4c5f2800904e2 0x2543008af91376 0xa6e00c8a4b02fa 0x1c5436181fd0b61) (w 0x82c1ef84d90e86 0x15f6047879c83fb 0x89c3d4874f03fa 0x6f460f820306ee))) (q (q (w 0x96c65982cb02b2 0x292c0be8095000e 0x16fe00c829b0f5a 0xb1459680751a19) (w 0x16fc131815502ae 0x292c0be829b0f5a 0xa6e00c877b0032 0x292c0ac825b1829)) (q (w 0x28440fe879c8b7f 0x1ea43a786af0192 0x8a41138cb304c6 0x25447385bf02ae) (w 0x2c3c00c8a4b02fa 0xdbc57b40c98c46 0x3240e08e2d04b6 0x188c525817d161e)))))) (q (q (q (q (q (w 0x5642c38a408193 0x99c1018271037a 0x292c311829b0192 0x32600c877b02fa) (w 0x1dec133827105b1 0x22f460941bd8032 0x5f43ce8c170786 0x2eac19580c90f4e)) (q (w 0x1b0c04780190ef6 0x2540de86170e86 0x148c5e1806310aa 0x643bd82670192) (w 0x7ec0248bc30012 0x1dec06485230bca 0x39cc56d41bd8032 0x2b6a0fecbab02fa))) (q (q (w 0x21fc3cf8c1908f6 0x2eac195809503fa 0x1dec0be80c90a46 0x305a0fec0dd0032) (w 0x16e412dc3cf0d06 0x14457b81fd0ada 0x38b40018007009a 0x17940de82071752)) (q (w 0x324291885502fa 0x24620dec0190ef6 0x12412d41fd8032 0x7f465880510b72) (w 0x34ec01388550f96 0x148c5d581bd1152 0x643bd817d0192 0x38b46588be08093)))) (q (q (q (w 0x2904454817d058a 0x32429181bd1a76 0x12212dc0190ef6 0x34ec12d81fd009a) (w 0x643bd80c9037a 0x12404188e68093 0x31c45ef80190ef6 0x1dec02480c90a46)) (q (w 0x1af469441bd8032 0x89c3d4874f0afa 0x22a4138815906ee 0x18c10581bd17b2) (w 0x124473820303ce 0x21545d585450656 0x1dec0be80950a46 0x5f467b80190192))) (q (q (w 0x19b2024c0190ef6 0x1dec02488e7009a 0x5f40248ba90032 0x12600c80c90ef6) (w 0x4d2064c48b14e5 0x4243b2406180c2 0x79e1b88840837b 0x1a1412884190ba1)) (q (w 0x2b0c385870d0c76 0x7540c985a30b2a 0x24541ab803b0022 0x18b444f8a4503f2) (w 0x1cfc4988743103e 0x4628a8bd1073a 0x20020eac6231001 0x3444c241fd8c4a))))) (q (q (q (q (w 0x3894666890e84a3 0x241a12dc0190466 0xfdc19d42679a42 0xa6e5cb83a284e3) (w 0x209216ccb050a15 0x353c16f433b875a 0x8d46ae4357924e 0x26b4181891486df)) (q (w 0x133c26888b8873b 0xa0e16682828747 0x140a1d6c01910f1 0x122c3ed44198c62) (w 0x15f623184650836 0x4d45dd801f0121 0x1ffa2c3c0190266 0x642c38a7d1b22))) (q (q (w 0x16fe5f887c08b2b 0x1f3c09080e50f35 0x4863fe80950032 0x254318c0190f35) (w 0x20dc4068e2e8d0b 0x1c3607286848d7b 0x6435789a7109d 0x2752357c095062e)) (q (w 0xc6404a477b8032 0x98406089a68f3f 0x30635780950032 0x324c04a8e7118d5) (w 0x2547308c9284c3 0x175458f861c8d5f 0x20dc51689268bab 0x1a6434b888510ca)))) (q (q (q (w 0x59404a825505be 0x7e455582928f97 0x1a6434b888510ca 0x18c49282928d2f) (w 0x414099813501ba 0xc6c153869705c6 0x1a1404a82e702ca 0x29d44514697837e)) (q (w 0x179c2b186250baa 0x9fc1798b8d1b32 0x1a5c18881df02b2 0x3040df87cb1002) (w 0xb9c04a86851926 0x77e35785250a3e 0x1fc42ac8b8d04c1 0x148a0efcc9303be))) (q (q (w 0x642ac86e3021a 0x186c2f486ce84c3 0x1fdc08688010a2a 0x82c0f582610fe2) (w 0x77c64982cd062a 0x17560df8685012a 0x179c22480bd01b1 0x20042fb8d990506)) (q (w 0x1fc42ea85450d7a 0xc5410582610a3e 0x6fc0f582cd1766 0x1a1464987f70182) (w 0x56205ec1df012a 0x77c04a86af11be 0xb5c48840bd817a 0x36604a801905aa))))))) (q (q (q (q (q (q (w 0x36408387cb0f35 0xb9c05e81bf0032 0x25418d8277012a 0x148c37187f081b3) (w 0x640efc1070b8e 0x7ac05e80d9012a 0xb5e1fb89948507 0x39c46cb88ff0129)) (q (w 0x25406c82830fe2 0x77c05e40d98f3e 0x77e0f580950032 0x640ef81650f35) (w 0x26fc3c64283812a 0x1e3c1ba837d0656 0x1bbc4b785790a62 0x25400c87950f26))) (q (q (w 0x315404a4531820e 0x41c35e854502b2 0x1bdc29887f703be 0x7cc33b86790e0a) (w 0x171c29186e30506 0x8fc0f58019020e 0x36405e820b0472 0x1432083c1bf012a)) (q (w 0x77e1fb85671416 0xccc40082510f9d 0xdf469183c30a2a 0xe3c3e741f3895e) (w 0x946286898507aa 0x2814287836d0b75 0x1f741288d83134a 0x77c3e0806b03e6)))) (q (q (q (w 0x19dc33e87050d8a 0x82c11f87f1106e 0x8e434281bf017a 0x25406c82410ec2) (w 0x13d20efc1070fee 0x26945c987dd0792 0x294c55341f3899a 0x18942918af484a3)) (q (w 0x9443ee850d0b72 0x7d433b88d303e6 0x8fc0f5801900d6 0x9043b081bf0416) (w 0x2bac3fb809501b2 0x277206cc0bd03be 0x143419489a50b0a 0x3643e083f714b6))) (q (q (w 0x2f408381df15d6 0x3661898576817b 0x29f2083c5a50ff9 0x12742518939134a) (w 0x366c13f8de50c3a 0x2d3c0ac8317155e 0x77e04a81350032 0x2520f9ce030a79)) (q (w 0x44c14f42518dd6 0x16fc2c3806b10c6 0x94424e85071706 0xc6c1058dc707aa) (w 0x225c0df81eb155e 0x25405e872b0126 0xa7c270812884a3 0x22443e0806b10c6))))) (q (q (q (q (w 0xf5410581e10e8a 0x2d3c17a8dc70632 0x1cac0df809504a2 0xa7a094c0bd112e) (w 0x48443181f3173e 0x7ac04a80190416 0x1fc2090c0bd037e 0x20042918a470f96)) (q (w 0x1e7c17385950c4a 0x16fc1ea806b0242 0x11ec24e86171706 0x7ac4f3850b0a1a) (w 0x24c44b8685037e 0x2f404a872b0252 0x78610c87fc8243 0x31fc0fa41f3817a))) (q (q (w 0x2784195806308c6 0x26943868595079a 0x128c28389890f9e 0x7ac04a847b093a) (w 0x2f444b872b037e 0x1a6c32d802c84a3 0x1f74171886906f6 0x1b744be402d8792)) (q (w 0x122434d80670826 0x17fc434837b0706 0xf243ee802d05c6 0x10e435287cf0e1a) (w 0x6fc62f8c4f081a 0x72415387770fee 0x143c4ed82e7099a 0x2d3c09081f304a2)))) (q (q (q (w 0x225c04981290e56 0xda45c2402d817a 0x143c0168283934a 0x24c44b81f304a2) (w 0x48405e872b0252 0x4a4141872a805b 0x2f444b850f0242 0x5740b1805283e7)) (q (w 0x219432a8293013a 0x19e433e82ef015a 0x22c0fa85ff0012 0x2d2c1ca83d300c6) (w 0x186413389070a66 0x1f3c38686b31002 0x1a9422a83c90fba 0x7cc62f8c4f081a))) (q (q (w 0x9444ed850f07aa 0x1fdc34280c1037e 0x13341538093112e 0x1ddc395813b0242) (w 0xc6410580bd0252 0x2742016c095005a 0x2abc0aa8c450252 0x25404981eb005a)) (q (w 0x186c395402d817a 0x144c63e4053817a 0x218c60b8677020e 0x18c0c1807703ea) (w 0xa7c029856903be 0x26244d288cd0f82 0x7ac00c849d0946 0x1cac6f287f7037e)))))) (q (q (q (q (q (w 0x1d8418d820b112e 0x2d3c18b827f005a 0x187405e8159012a 0x2d3c0ac831704fe) (w 0x14e05e872b012a 0x218c06c85a70ff9 0x1f0414f8dc900c6 0xf5420283f9134a)) (q (w 0x8dc0f2805704b2 0x1fdc0df80531aea 0x1d842e280951bca 0x2f444b872b005a) (w 0x25401687611c9e 0x117a016c0bd0e56 0x14e07283330836 0x118c2a2847b11ed))) (q (q (w 0x207c3688de7142e 0xa54346868f1576 0x189c0b2833300a6 0x39401686231002) (w 0x14e04a80190f9e 0x13346f3897d0ecd 0x1a3c20d8abb0dba 0x59402982950f66)) (q (w 0x189c07282550fe2 0x1f3c01686231002 0x14e04a80190f36 0x188c2ac8bad05b1) (w 0x293c4ce409d805a 0xb402983f710ae 0x257c2854053813a 0x14c24e885710c2)))) (q (q (q (w 0x14e0168627013a 0x79429983c706d5 0x112c18c846f03b6 0xcec19489a1046e) (w 0x2b4c1b38b4f0ad2 0x1bac5898b0310f6 0x127428589db0a1e 0xf24170409d812a)) (q (w 0x1a2418c886b05ce 0x2d3c5c98291046e 0x2c4c1b3840d054e 0x25428589db0a1e) (w 0x2f6400868504aa 0x1714173889d05c1 0x1b4c55783170c9a 0x2542af8b6d054e))) (q (q (w 0x1aca060c68504aa 0x13341538dc5113a 0x2542858b13017a 0x2f63ee86851002) (w 0xb3c63085fd1155 0x11ec25080c102aa 0x1f3c38687dd017a 0x188c4008053013a)) (q (w 0xb40f580950c4e 0x2761ef87fc80a7 0x311205ec71f1b95 0x64060c15905aa) (w 0x9540ea40d9812a 0x2194342802d052a 0x266455b87dc820f 0x2614266867500d2))))) (q (q (q (q (w 0x10fc3ff40698e56 0x188c3138a2108b6 0x1f3c082818300d2 0x3740728133026e) (w 0x19dc33c88d3020e 0x55c01681eb0032 0x2544e2872b0482 0x1f02034c0530d0a)) (q (w 0x7dc031806b13ca 0x82c120876100d2 0x14c3958095138a 0xf046aa8bc480d3) (w 0x1504239832b01ba 0x275c2dc85070896 0x34a083c80107aa 0x221432d81f50366))) (q (q (w 0x250c5e2868d0d1e 0x143c661847b072e 0x1f042ca806b020e 0x2e4c3bb845b087e) (w 0x189c3118a011002 0xb40f580950416 0x27143b08685056e 0x41e31387dc81a7)) (q (w 0x1f3c23d80e50abe 0x1a1415b89850a16 0x2540ab80d28243 0x2541208d8481a7) (w 0x56c06981208253 0x5943f886231002 0x34e01681290d0a 0x266a090c4091335)))) (q (q (q (w 0x2bd2094c5b30b6a 0x4a42bd80950032 0x1fc401681eb01a6 0x1a6034868502ca) (w 0x1cac03480531005 0x25400c80c100a6 0x24f4400406980a6 0x21ac34286230183)) (q (w 0x39408282930d12 0x1a140f587cf0b0e 0x266c1fb831b054e 0x1a404a823f0242) (w 0x34e029802d0e56 0x34c4c289f705f5 0x1cac11f815302aa 0x254173806900a6))) (q (q (w 0x1fc42bd853c81a7 0x69c2de80d302ca 0xb4342831b0332 0x254029872b047e) (w 0x1cac11f879f00d2 0x14e0348053012a 0x366435c8b070651 0x2541668b4c80d3)) (q (w 0x22244d98a3081a7 0x184c226831503b6 0x21442e085bd0652 0x56411c859915a2) (w 0xb457f8a5700d2 0xf241524121812a 0xb9c17a86270fba 0x17d411c8801062a)))))))) (q (q (q (q (q (q (w 0x1594034832902b2 0x1a1401685630c26 0x25409087cf0bd2 0x25411c8ab880d3) (w 0x4844ac86208243 0x562034c02d00d2 0x484595823f01a6 0xb403486150c22)) (q (w 0x14c2524069812a 0x34e03483270646 0x1a343e0881f1c35 0xc9c12a8295023a) (w 0x1f3c01680690b2e 0x18842a2868502ca 0x1f3c3868e110fe2 0x17dc40080d312b2))) (q (q (w 0x227c3618ac681a7 0x144c2e687230e42 0xf540168a0d1112 0x35343f8411d9056) (w 0x4740d58cfd0d16 0xfbc3e0806b04aa 0x7ac00c85bb0c42 0x165c19385e90d0a)) (q (w 0x17dc400802d00d2 0xc5412087610416 0x2540ac895904fe 0x95452c852e8253) (w 0x5943138ac90656 0x151430885590fe2 0xc9c342802d0252 0x34c2fb880100d2)))) (q (q (q (w 0x24d42e7412982b2 0x11cc19584110a5e 0x189c12a88011592 0x18442ac87f102ca) (w 0x17a4342802d0a8a 0x60e4008069064e 0x3534001800719cd 0x95408e8cfd0386)) (q (w 0xfbc3e0806b0c4e 0x3740c185bb0c42 0x9043b080d30252 0x9fc40083150416) (w 0x644ac81590bee 0x17a404a868503d6 0xb40348597064e 0x55c31185fc81a7))) (q (q (w 0x1594504411d864e 0x1a42cb811d01a6 0x186a034c095005a 0x1c72069c06912b2) (w 0x5945b686d30d22 0x1a44ac8d090fe2 0xb208ec47b0d0a 0x47408341298c46)) (q (w 0x41e01681291002 0x1ddc62e81090841 0x25419b832f1b36 0xa5434786dd0fba) (w 0x14c342816504aa 0x4742f587c0823b 0x1a3440f852f0656 0x5943138255052a))))) (q (q (q (q (w 0x15143428d090fe2 0x2564069856502b2 0x12640ea802d00d2 0xb408387cf15fe) (w 0x4763708094820f 0xb9c0d5893f05c1 0x2542e08315141a 0x105c3844129805a)) (q (w 0x1bdc4be84bb0a5e 0x7dc33b867911a6 0x5946ec81290416 0x4a6084868504aa) (w 0xfbc446805d0771 0x47409487c10712 0x366c3bb84e918ba 0x189c3ee80e301be))) (q (q (w 0x165c31188010a42 0x1fc4342802d064e 0x151403489591a12 0x254029856502b2) (w 0x17608380dd01a6 0x17457f80e50f9d 0x256430e8685020e 0x231c3e7405d80d2)) (q (w 0x18743ee8aff0212 0x188c400862704aa 0x1a143f8816500d2 0xe9c17a877705ce) (w 0x214418a81db1112 0x8e401685990b82 0x1f9a034c09500ba 0x189c3ee841b152e)))) (q (q (q (w 0x2004493868f0da2 0x21443f881650c46 0xb434285990472 0xa9c029809500ba) (w 0x203c00440d380d2 0x11dc23780c312d6 0x15c0044107805a 0x1fe45ff80c301e6)) (q (w 0x14c2578ac908ee 0x1f3c31387dd020e 0x207c297832b01a6 0x188c40089270d1a) (w 0x59403482a70c2e 0x21442e085450fe2 0x17411c85990242 0x225c01680950d0a))) (q (q (w 0xb60298c9300a6 0xb43c487470e55 0x35c0924053812a 0x12fc0048b9113ee) (w 0x81c61880190112 0x54c12d87ab00be 0x170c20481991962 0x1e241198053034e)) (q (w 0x324c3958095005a 0x8cc4e280d880a7 0x25401687890e56 0x9fc30e805380a6) (w 0x1d8202bc095062e 0x1e241198231013a 0x30ca02ec095005a 0xefc36386570056)))))) (q (q (q (q (q (w 0x193406040698276 0x283436988890a3a 0x12c4286846110f6 0x128423d8685099a) (w 0x14c44b849d0f9e 0x75204ec375012a 0x1a414f809d0d7e 0x39423d84af0212)) (q (w 0x14c44b849d0f9e 0x30c26540698d0a 0x4542868133074e 0x17403487dd134a) (w 0x23c60a87c1015a 0x8c43b0820b00c6 0xb9c5d9877704ca 0x15c251899d062e))) (q (q (w 0x8ac1128159169e 0xb43c48233112e 0x82202ec053012a 0x17409b8939004a) (w 0x5645a78057093a 0x8cc1158225112e 0x25401687890032 0xb4512405d80a6)) (q (w 0x11841cb810080d3 0x225c029847b133a 0x276368865b0276 0x142c4128ca715d9) (w 0x1a3c04e89db0a1e 0x1a14029815b0526 0x1f43b08777112e 0x276101802d0f12)))) (q (q (q (w 0x22d406e80ed0f9e 0x2445381c9054e 0x2d3c03480890106 0x25401687890636) (w 0x1f3c072809c8183 0x30409980c71406 0x1a404480830012 0xa9c5a781c9114e)) (q (w 0x225c34288b50636 0x14c04a802d0f12 0x37f417b406980ba 0xc6c18c862b1886) (w 0x17402980950032 0x176016878900d2 0xc6c11580571c59 0xb43c481db169e))) (q (q (w 0x254470805d012a 0x310a02bc05d00a6 0x14c18d831903b6 0x1e2404a823300ba) (w 0x15e02b8069805a 0x641798da9026d 0xc6c04a409d812a 0x2d3c0ed879e8183)) (q (w 0x1a602e80690182 0x24ec060c1170cd9 0x7ec18b809d0c4e 0x2d3c02e822b02b2) (w 0x15c44b849d044a 0x1e24034823300a6 0x314a016c095005a 0x14e00c878d197e))))) (q (q (q (w 0x200202bc02d0c59 0x139c0ac405d8d96 0xb44234069966e 0x2760168306812b) (w 0x49a069c02d1429 0x9e413b812d0762 0x36668b87f281af 0x64412a82a90395)) (q (w 0x41e1148d248203 0x321412a81f1145d 0x1ac6a5411d805a 0x20245cd41218e9a) (w 0x6d448a815d1396 0x1b4037875b024b 0x724031820b00d6 0xb40ab8053046e))) (w 0x1ee40318124824f 0xb43a8806500ce 0x8dc0e4820b024e 0x196311815700a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(8,2596433188423626103368691254378534),(10,846849518089030855946956030024),(12,1581239),(13,13423141001),(21,82209907568657338397237255),(22,129),(23,1058466322915647630),(24,8264789916149141086255),(28,6125438744705404038538038238920710),(36,127005874454574),(41,62266800964111097714302991),(42,9187564043223831085232),(43,432),(44,74961887183172657987985472),(46,8486470661086043594866),(48,6936786505969716838539),(50,73449844469439137170448399),(52,75264598474125007254061224),(58,594282250333222840224126910603),(60,6494042137350181625991),(61,1040445877024596103),(70,1053956124540526727),(74,11806425149670160793647),(78,428),(79,36271648864101102483046444),(80,65591937160266257146192015),(85,557105359801759047212163350542),(89,777460801270943853281802534952),(90,28110587807869520008265734),(91,990908476791406732),(92,8117522258919379148940),(93,6774919088359793276237139554197518),(94,8539191583507310222807736428888104),(96,14698274955),(100,864757654747660310),(102,4908922549543367785345734207529010),(104,1094496220117393614),(105,62129386946608),(106,869294244422115472),(107,66498631651092863611281552),(108,9150666053128802877545),(119,8486470661088258408595),(125,7933036814229268684846),(127,1080949679992823835),(128,6368961373794592717347236488814638),(129,7600707147089931075616),(131,1085496714558021798),(133,222657211752454),(134,1121529913448865973),(142,4242998860772970512399),(143,47189460052425859396275059923991371802),(144,69520835506133846053937167),(145,8707921675161204768911),(162,4722803382066648457245),(168,222104838832168),(175,31131758528153741401669642),(182,10847144921538958262311),(183,6125540256393235927987932551790632),(184,963840695511679008),(187,38689795655747387625971726),(192,12987084341975980834848),(198,6125540257300004097690147737665578),(205,72541969292404120854396960),(206,1053970417721925801),(207,101716906614955),(210,1693489814367027316),(212,15637487750),(219,1630361895557480459),(220,32038452888361113923944458),(221,132502896615563),(222,864776896469532699),(223,15703859243),(233,86322065784966),(234,1925234),(236,9150620989088540393569),(240,131944684052497),(241,599234011043888283474197823655),(243,91282754682830183748460558),(244,616566985831266862540575596744),(247,3288653839),(254,1794162),(265,1035947771532460059),(273,33851841631294956146851856),(301,9150670556728565178543),(304,75264524655623513480536238),(307,1094501168121028786),(308,8966171580347039801491),(310,136352328237113),(311,126034796609696959604080660),(312,8892371098751481864399),(313,71032878224385271357874344),(318,123709487816849),(326,14429667466),(331,869293695941566632),(333,4722848418062922276934),(334,1080987070233444441),(341,174244678749413909686316129146863970779174),(348,1441222253865246752),(350,576496489585778720),(353,100954161428942389411168270),(355,7505090787060779112545626662371378),(356,74962256262181963698995232),(360,616567892931486949886678958248),(361,1085491220087242909),(363,132506252337328),(370,6774938895399978805198602399047727),(379,8486322025807343861928),(380,4746653366473757432139193024839814),(390,1441187618913386528),(398,174243681666147888533857810186315397447712),(400,216059672625224),(406,124527033810838601637306400),(408,6936839127603273488371326264623110),(410,846820508149126327687409426454),(413,75264561576127762179670160),(414,123160135155913),(415,1396217599444803639),(416,132505044328583),(417,1121523315238314134),(419,118761685901447),(427,6369444191570174390306302645952562),(432,123709018464398),(433,75264635318065312367788238),(434,1121528813870252208),(435,136905439715529),(439,1085495067438080145),(440,1080969473349263407),(441,8855139796093801996316),(443,132503232192687),(447,27506161805062804009533446),(450,14429692051),(453,113809789468807),(455,12322888959833724805134),(460,1630361895557537869),(461,1504253408134668358),(462,38688024516089990613311514),(465,1747449987975569480),(466,15200626076826045120544),(469,8892344074404670046384),(470,9150666030585996492944),(471,1121528813870227632),(474,103371643899028217363316815),(475,596757829656280904789178687636),(478,1504246261309063238),(479,1504246261309063182),(480,1504246261309030414),(482,544988887400505424),(484,14631010331),(491,15053119678231719043104),(492,38690090776627119984599057),(502,1058469621383405766),(504,579421832554398342737652990090),(506,96768433111086),(510,1013429776818602129),(512,1085494518890602715),(515,1085494517279613073),(519,72543814313632103021019278),(524,12987052816778656350240),(526,931027632500442595834974445600),(531,14698537135),(534,34759827421229969580310534),(535,8966158070648206426319),(537,8670983143871089336523),(542,112443752355270242096021554),(545,931043344366741608341088698420),(546,869290946491195534),(551,1085495068377948360),(552,13892821131),(555,576514084792107040),(556,13577312602188029632529),(557,11678351531),(560,1540279456911474710),(561,1540279456911376406),(562,1540278906820018198),(563,133605160050835),(564,79169199677487),(565,126458401448087),(583,224306882355276),(595,9187564045425673248975),(596,8855473096552094556231),(597,15101190289),(598,1008926176184057889),(603,1558296054712647754),(604,8855365002463449587776),(606,1558295504352788506),(608,133055739748507),(609,106390195037559124419862560),(612,1121528812326477993),(618,1824008982483238941),(619,827014676889565655717609332750),(620,3383424),(621,3431499767861029175324),(629,871582331471090706600543387680),(631,104580127104908852632109134),(632,1121523862846480534),(633,12987052816778052313120),(634,12765628834750780792858),(635,981870486714064929),(636,10469515297),(638,1540340479873966102),(639,12987084341976316444704),(640,12987016787981905428497),(641,12987084341976047943712),(642,14429569159),(644,9187564045424129581225),(662,58337164626810795469258774),(666,72541969292404120854429728),(667,118209782366265),(669,8560329705974331482318),(671,8671010170966411698318),(677,36573880323514957748928556),(683,59822521210098784730594229708680224808),(685,8486466157489234174016),(686,1085494517749522601),(688,1121529363625943209),(691,9150634525732053311656),(694,9150666051479267508390),(697,9187564045424532250829),(702,103372308143959300899389462),(707,7896134311185476698256),(708,1058459725174497422),(717,1080990362527006776),(718,132506252353552),(724,36574175444400737622622240),(731,72845455409661261185933454),(738,136904298438801),(740,9187568552323835470024),(741,15975344269384107810838),(747,75264524637605818315497672),(748,9187573055923462791344),(749,70730646931628243549544618),(750,12322906976431257542670),(751,8302030247998388699169),(752,886401642377635721902182555727),(753,12766200861180407021594),(754,1089998118584770729),(761,162181455118376),(764,94909310897845370985267247),(765,14429905038),(770,316949224232501746713751838752),(771,1035945575932190859),(772,123154966519841),(774,927847086824210493),(788,118208037208198),(789,136905372475561),(791,544997684231733304),(792,1581110),(793,11806461178465904492561),(794,35737282256913),(795,96722588789153246367678496),(796,1639370192847233067),(797,213856219643910),(798,8486466158039661658246),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,1896072624640409638),(804,4722830383870988599310),(805,124528251687765581784162336),(806,3547451),(807,136902150955153),(812,576519580202426394),(814,981890277923299383),(815,3514653),(816,111225898279994890541080593),(817,216057524879400),(818,127008090284167),(819,220455571390504),(820,3187043),(821,3187015),(822,11745312907),(823,3186983),(825,911194596387658596399815712833),(826,1117025214175879373),(829,1121528812863414441),(831,14429593735),(832,1085468127255666827),(833,118209782169742),(835,123709555286161),(840,3547447),(841,38688024574640084572438554),(842,70372771119130),(846,7505090788874315469965556129333298),(847,136349911293980),(849,75264524642109967430238414),(852,3547457),(853,222656742391880),(854,3099395317538511470598),(856,911181903773496907051444265040),(858,224306009833544),(859,38689574294820702671994959),(861,14698127502),(864,133605495595214),(865,3481935),(866,3514703),(868,3383639),(870,3449175),(872,3514711),(874,12685000875),(875,1121528812863561843),(876,4722830397065665044491),(877,1396163716931960851),(878,3514715),(879,1008892084880941089),(880,132504104665233),(881,75264524655623515695136942),(883,100615851221126),(884,3514721),(885,136903694753961),(890,172630640795674),(891,3449191),(892,106114617548942),(893,4722911471756710117408),(894,123709018407069),(895,14462751814677760114728),(898,3416427),(899,3481963),(905,11806492703664302719005),(907,14698029195),(908,1058459725174530187),(909,8486326530506415587462),(911,3449203),(915,4317051569790144544820),(919,14698127495),(920,13893034119),(921,1630427866859126826),(922,963870385950048399),(923,1121520016300826781),(924,576514084792041504),(925,118209782194321),(926,136902151102633),(927,3408000),(928,3440768),(929,3473536),(930,1013427026764472460),(933,864786795631353905),(937,569517100915863111478911614992),(948,1035945570160394329),(956,14429667463),(957,136352395395252),(958,129206576603275),(959,8855491033430806093867),(960,127007553347719),(961,1950089428668399638),(962,1080943082922844193),(963,8855419053355559501905),(984,7505070978808051422927532427984912),(990,62126769283089),(993,114363102060679),(994,968389382498607239),(995,120408268488838),(996,1080969475833340048),(998,75264487699076176057335889),(1004,3506368),(1014,1121528812863619241),(1023,927837190817448070),(1026,14832836817),(1027,1067469673812541582),(1029,136905573990457),(1032,871584749913088787816892825632),(1033,1117019166458298457),(1034,73450914556265487358607560),(1035,70372099964954),(1036,576527280542253112),(1037,13577348635934797389872),(1038,576514084523606048),(1039,3481959),(1040,4722884455657577693222),(1041,576527279736946744),(1043,9150666051479267770566),(1044,1044962122311065646),(1046,977397681265098894),(1047,75264524637605818181296335),(1048,4722875446807444709393),(1049,4021867640762111950892),(1050,4021867634162894471208),(1051,11142297321521979711530),(1052,8855419025868775497821),(1053,1121502422168215697),(1054,1080969474155085885),(1055,14429692049),(1056,1360145914559586318),(1057,1013423728900579470),(1058,11437526296992653131814),(1060,8486488680436113793171),(1061,132506722082992),(1062,123158188392481),(1064,1121528814205984944),(1065,118211392954503),(1067,132506252411087),(1068,13892968602),(1069,80273946492974),(1070,2892097),(1071,79172421034033),(1074,3449143),(1075,3383643),(1077,3416379),(1078,8486430116046624153744),(1079,103915929870492),(1080,106115221586076),(1081,3099395317540793450536),(1082,576496490189815840),(1083,1040449725382910154),(1085,131957301846209),(1086,1058459724167897239),(1088,85771571175457),(1089,8634004047191259602959),(1090,3481903),(1091,1035934028912550033),(1092,1062978720112394410),(1093,113809252540550),(1094,114363102052491),(1095,11437850550667862917135),(1096,123709286916303),(1097,120406926311558),(1098,14698111110),(1100,576524531696025650),(1101,3088727),(1103,3547439),(1104,14161199251),(1106,7121253956603356496011),(1107,106114617548957),(1110,544971292731113504),(1111,132504104575133),(1112,106114953126063),(1113,106114953125934),(1115,106114751733806),(1117,29319845722916825407553568),(1119,96217603424395),(1120,864771402401169472),(1121,113811198787734),(1122,1085473625686343855),(1124,14698602643),(1125,1053938531213328519),(1126,123708951314577),(1127,34155733468823776454246414),(1128,1040432681274458250),(1129,3416411),(1130,1121523865396904051),(1131,123708951339183),(1132,4722884447410435317786),(1133,106114751266862),(1134,1053938531213394058),(1137,69521167655619618109808774),(1139,1040432130981970062),(1140,117660697346182),(1141,10469515325),(1142,576496490458251296),(1143,1035913683047817277),(1144,136904298848457),(1145,13208413754460270542886),(1146,972895731307430035),(1148,12952510521),(1149,11806425149670160719904),(1150,3481969),(1151,136352395296924),(1152,1080987070167130256),(1153,11745312913),(1154,96718788228417968880746513),(1156,579425459663930110099156189318),(1157,8634058125027579355278),(1158,5050921703014773378821449644900497),(1159,1085496168627437740),(1160,8892384587557446713513),(1161,7084382987553988771984),(1162,576487143736950822),(1163,8486484158686758821927),(1165,103916265373852),(1166,73148646198845033249505318),(1167,118207634555014),(1168,14429642890),(1169,9187573047676252905653),(1171,1396179110161997862),(1172,106115087360146),(1173,1918659564040838266886),(1174,113643749955256794804297784),(1175,10335928343),(1176,3416435),(1177,1360145914492403726),(1179,58335393410612547098427406),(1182,1414193508939915290),(1184,118209782104209),(1186,1085473625417785500),(1187,11806425149669825175584),(1188,103367400792108542871592982),(1189,132505379938511),(1190,8855486620552029077654),(1191,13208332681418425950255),(1192,13892763783),(1193,13355929156955451023407),(1194,15975673097583686287386),(1195,1121528813870399654),(1197,96718529974000387191210001),(1198,13624287371),(1200,14497276039),(1201,576519580202450991),(1202,12282110087),(1203,123709756735695),(1204,1085491220020134095),(1205,14430101639),(1206,1053959968669909081),(1207,136905372737755),(1208,1396207697464320022),(1209,576491542320398358),(1210,576527278595825714),(1211,123624987840968476690931730),(1212,12322888955985366491143),(1213,8486470663288824971398),(1215,53330676473904),(1216,1040449725315760270),(1217,576496490458316832),(1218,132506252443863),(1219,8080642278821190549639),(1220,121510599155912),(1221,576496489652813853),(1222,557137400505433956080138977418),(1223,1008911880117420065),(1224,544988887132012576),(1225,4746653365566915461945483857084550),(1227,4722830383871055749134),(1228,123709622509772),(1229,132506252345520),(1230,136904298930380),(1231,4722803382066446860314),(1233,1121529363693240532),(1234,123709890977992),(1236,1396182408629633046),(1237,1540297598853234743),(1238,70372771053594),(1239,14698537099),(1240,8634112159971199967296),(1242,53330676416541),(1243,4464621008333423632416),(1244,508942496047685664),(1245,129204361674891),(1246,113813011087535),(1248,126456119541907),(1249,584378731421040985658298343599),(1250,12953493680),(1251,576523978249003034),(1252,7674746360701251584139),(1253,2029371555880986820614),(1254,8634058125577939419334),(1255,106394622638968623977996320),(1257,72543149938068035941924952),(1259,132506252378321),(1260,10335953035),(1261,15101264077),(1262,136354543091917),(1263,13892968595),(1264,1013431426153570446),(1265,106114684649640),(1266,132506252337294),(1267,15101296841),(1268,4722659247634904252433),(1269,508960090113040416),(1270,846824135369716858559388114966),(1271,9150666050926625685601),(1272,75264524642109967228846253),(1273,1094495120471548054),(1274,133053189243015),(1275,1085491220086915229),(1276,8523229028602338467990),(1277,123709823754385),(1278,1558330689328922698),(1279,4888640139939974774716667598012592),(1281,1121520016703504534),(1283,916185041101089603360561643547),(1284,1085497268139204777),(1285,1085496168627806416),(1287,86321461862534),(1288,1040449725517127830),(1289,114363102093451),(1292,828762946549137454),(1293,1035925232752582790),(1294,33853797224876791600390188),(1295,69521536658088626178605256),(1296,1089990971020664967),(1297,1121502421631434909),(1298,96768432914478),(1299,1053942371987087403),(1300,53332488683585),(1301,8486466158589753508040),(1305,1058442131310518414),(1306,96768768655505),(1307,8486331036855090659496),(1308,13208413754460270772294),(1309,1121523863517495464),(1310,100615851229329),(1311,116010826260627),(1313,1121523315976364201),(1314,13208386729564038815782),(1316,1040455772629491847),(1318,1121530463808970968),(1319,8671005660219488985293),(1322,7464226349789387355817909219360840),(1325,15101239504),(1326,12282208401),(1328,1040450275608510671),(1329,1121528814205984976),(1330,1228939),(1331,73148498413213370851410063),(1333,13355827335),(1334,9187573055923462799573),(1336,106114483200145),(1339,596758433233301074223644999712),(1340,1932092074401251350),(1341,72543851184601702682132624),(1342,119857237680263),(1344,133603012305043),(1345,9187564044875917402320),(1346,100615380738099),(1347,1058442681200550027),(1348,132504104607790),(1349,7933045820878834753671),(1350,9187568552323835429075),(1351,1085495066498597032),(1353,8486466158589753491595),(1354,11142315362309238030383),(1355,1540284404713799735),(1356,13892706350),(1357,33853797224871843798065196),(1358,1842034374364004401),(1360,12282085511),(1361,869298643475431581),(1362,1085473625753395357),(1363,32342123342444149682331662),(1364,11437769549102730117175),(1367,8855306451275415355536),(1368,1261591),(1369,1089972277175771305),(1370,75264524642109967228846280),(1371,104580053358461655569883162),(1373,136905372737756),(1374,10469777441),(1376,508960090381549647),(1377,4132561606655254822952),(1378,1089971726882881671),(1382,132504104698001),(1386,113811266027566),(1387,118207567044679),(1388,14698340497),(1391,4722875425365424463904),(1392,101167351947411),(1393,132506252443860),(1395,1089990971021205705),(1396,9187568546825404866761),(1397,1085496168560730313),(1399,968375087236817043),(1400,972895731307700371),(1403,1089971726278901906),(1404,133056410607751),(1405,136905572950073),(1406,9187564032779745624237),(1407,136903762043084),(1408,9187523502031762817175),(1410,9187568552323835470040),(1412,12987016787981637378080),(1413,101716906614956),(1414,277330306866150151540777033775),(1417,9187568541327712329912),(1418,7084346957107501006992),(1419,132506721984685),(1420,38689869442725882091987023),(1421,1085496168560664777),(1424,12323366350190788861966),(1425,544757697290793402271590924428),(1426,195166803951656),(1427,13892796561),(1428,13892722715),(1430,9187564043223428407462),(1431,8486479672687237652682),(1432,9187564044322335940742),(1434,127006881923177),(1435,1121528813870252205),(1437,1085496168627699915),(1438,9187564043225576104141),(1441,9187564044874642219212),(1442,9187564045425672847533),(1444,100615851163782),(1445,13893157003),(1448,132505111371949),(1449,133606837706953),(1450,8782736489774992637541603795533838),(1451,1072094762045691440149412593678),(1452,120408805294214),(1453,1040445326933483655),(1454,114363102445713),(1455,1089990971155439762),(1457,1053944029375701134),(1458,9150666051479267909830),(1461,123708951306375),(1462,12618090910408166268950),(1463,12618090910408166268998),(1464,1085491219147604039),(1465,136902151102621),(1466,74962034905763282190729423),(1467,8892267498366054039708),(1468,132506252222609),(1471,544998782669471799),(1472,1121528813870399686),(1475,96768768565387),(1476,1040449723772100783),(1477,4722776353871411855374),(1479,13892763793),(1480,10537361542),(1481,123709890822301),(1482,1639371844329545772),(1483,2744448),(1484,1085491217066860689),(1485,576519579531337754),(1489,846816881224440323224990384150),(1490,8486322025257252274310),(1491,896312544523829383),(1492,1053938531213361290),(1494,9187564045425740357849),(1496,114363102445743),(1498,128106460790951),(1499,9187564043226247192749),(1501,117659959222411),(1502,103366404595866018702090291),(1503,66498447057536491931697290),(1504,96218677100583),(1506,1396179110161997846),(1507,9150670557278186627245),(1508,12765664862997775466522),(1509,1950085030084952078),(1510,106115489988665),(1511,594277717488728187212018090124),(1512,576519582752784426),(1515,1053938531213467790),(1516,1040432681274695830),(1517,995409880751382726),(1518,1360182748199043086),(1520,12282159242),(1522,101167352037514),(1523,1013431426690441373),(1526,12349530259),(1527,11208343687),(1528,1121520017039106255),(1529,91282754871981364071415822),(1530,1837521980254511180),(1532,1049465171377447046),(1534,10537255051),(1535,1008923428546789520),(1536,111225898279992691517685777),(1537,106115490021547),(1538,576510784444907549),(1542,11745280135),(1543,4722875425365692776465),(1547,8523413693231168536710),(1550,995415378779332754),(1551,788225053686874250),(1553,1080987069696835665),(1554,85768417288283),(1556,4722830402015615115286),(1557,1116978476005138460),(1558,14429839495),(1562,833266548525547670),(1563,8486335539904828006570),(1564,995414828620832910),(1565,1013422628717961364),(1567,118209245298823),(1568,968374537145409671),(1569,136902151184556),(1571,75264118786712700137881800),(1572,9799082127),(1573,119857237205085),(1574,12987016787981905813536),(1579,15100223569),(1580,121510666248348),(1581,869298093920968847),(1582,123159933321309),(1583,123709689503900),(1585,15100256345),(1586,1040455770549117063),(1587,123709286916241),(1588,96768768532615),(1593,128655277023401),(1594,1085497259615461425),(1595,8597223194671640666322),(1597,1085491220020134100),(1602,576523977913352218),(1603,11142342363015744405542),(1604,10067525766),(1605,1630362445917470767),(1606,1121523315976298665),(1608,1837532977048485940),(1610,1116971876250738704),(1613,1089987120582672534),(1614,851277098341736614),(1615,136354474958935),(1616,136354475982937),(1617,100949475365900790123339790),(1619,1080981022584717456),(1621,963883576465236046),(1623,8302021236950171861131),(1632,1013430877001801935),(1633,123709488234700),(1636,1396151622304055318),(1639,113259362132049),(1640,69519986919880963575038067),(1641,120408805351558),(1643,13208337187767973437478),(1644,1117016417009008840),(1645,9039994568394855858318),(1648,73148498417721920294600872),(1650,126457662332999),(1651,599232500292500697545736077446),(1652,7505090787060779112545627602010162),(1655,12282208403),(1657,8043645193034236928064),(1658,133602945056915),(1660,864776896872185889),(1662,16242204843),(1663,136354877808745),(1664,11745337483),(1665,8117553800061904306330),(1666,1058467422695686300),(1668,1121530463808970936),(1669,74962256266689967145156752),(1671,9187573055923462873261),(1672,11745280145),(1673,828762948898177171),(1674,6937153602761000305435512970862614),(1676,9187568539678109270162),(1677,131954280636463),(1678,8671005660219421343883),(1679,100615649910926),(1681,13355924648408021327914),(1683,1013431426757615773),(1684,12322933991431280402446),(1685,111829881547431942942285874),(1686,134706416476340),(1688,113811735593098),(1689,279803768429039432424491483185),(1690,12618117945200271351830),(1691,136903225057464),(1695,9187573055923462529205),(1696,1040437628540108969),(1697,106115221545105),(1699,15705260147),(1700,136904298914000),(1704,118761685925911),(1705,1540284404713701431),(1707,11437499296285676986415),(1708,1117021357562339383),(1709,1121523865665241272),(1710,1085495067438088337),(1711,932351237483012235),(1716,8634112112688173015079),(1717,91282533493058971835424782),(1718,113813212414094),(1719,106115489980561),(1720,828762948562706598),(1721,132502896590993),(1723,828762948831068275),(1724,10847144907794660253719),(1726,1914089222441812010),(1727,8523413693231168536719),(1728,10537279627),(1733,123709554925713),(1735,1396207703839662130),(1736,963870386218524806),(1737,9187573055923462873297),(1739,106115557032093),(1741,136902151151773),(1747,8043744286523650171031),(1750,990878239617548315),(1751,1121528814205984849),(1752,1085481321462112361),(1757,1360184403841900582),(1761,136904298856652),(1763,136904298856605),(1764,119857237573770),(1765,7504788693721075031186426613301288),(1767,132506252443793),(1768,1414189110893363247),(1771,1639371844329496620),(1772,1228815),(1778,136904298954897),(1779,1121528813467705501),(1783,11142189231282564972561),(1785,96768164479022),(1787,96718788228417418722279441),(1788,932341341543014539),(1789,108202661326189092844003375),(1790,1121528813870096557),(1794,7600923328665922953231),(1795,8265136755452319170704),(1797,981897978934050843),(1800,1121528813870317752),(1806,113643491624268673533354039),(1808,13651108582384393183287),(1814,98967926169768),(1815,108203104088588605979025455),(1817,1117021358501781547),(1819,91282533384915406173888526),(1821,1080963428250927248),(1823,1117005963795832910),(1826,85771571437601),(1827,16643792985),(1829,14362091609),(1831,136902151053457),(1833,9664471073),(1834,1080949679992872993),(1846,1040450275608486038),(1848,1085496168560468137),(1853,1035937327380496551),(1858,131951059804241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc08280dd0239 0x1944008063026a 0x2002029c15700a6 0x171c13140658856) (w 0x47612e880080cf 0x2002092c5f71001 0x147440041278bce 0x4b62e385fc8253)) (q (w 0x20020c1c5c70a45 0xb418741c38ba6 0x72e01683088393 0x140a0efc5c70869) (w 0xb427f41e5805a 0x7ee016860a83e7 0x2002101c02d0c1d 0x10a4400422b884a))) (q (q (w 0x9462e384368473 0x16aa12cc02d0b5d 0xb42d6425d805a 0x9fe2fa880084c7) (w 0xc2a12fc25f1001 0xb42d84283805a 0xa962e38520853f 0x268a166c02d1259)) (q (w 0xb422b42d98b8e 0xc1e016897285f7 0x2002184c02d12e9 0xb426c430b94da) (w 0xc4e0168818861f 0x1cfa18ac02d0e81 0xb43a1432f805a 0xda65408800866f)))) (q (q (q (w 0x2c121b5c02d102d 0x171c57c437d8b8e 0xd9e2e38366874f 0x2ba21dcc5c715cd) (w 0xb458c43c38b8e 0xae601682b8878f 0xc721e6cb531001 0x171c589431d805a)) (q (w 0x10162e38af687f3 0x299a209c02d1039 0x171c26044218b8e 0x10a60168820884b) (w 0x262a215c02d1801 0x20544004435805a 0x10e60168738886f 0x336a21fc5c719f9))) (q (q (w 0x171c2b0444b8b8e 0x11560168694889b 0x258a22bc02d1715 0xb4476445f805a) (w 0x110e016844288df 0x2412244c02d1229 0xb44cb4499805a 0x12ee016899e895f)) (q (w 0x37da25fc02d1359 0xb440844c1805a 0x136601689c68997 0x20c2273c5c719c1) (w 0xb44e744e9805a 0x140e016882289ff 0x2aca283c02d13a5 0xb44f4451d8b8e))))) (q (q (q (q (w 0x148e2e3891c8a43 0x27ba298c5c713d9 0x171c5104533805a 0x157e2e38c9a8a7b) (w 0x7622b0c5c719cd 0x171c2f241d9805a 0x34606888008acb 0x20022bcc02d0c91)) (q (w 0x171c546446788ce 0x16562e389f48b0b 0x21d22ccc02d11b1 0xb45aa45a5805a) (w 0x16ae0168b568b4f 0x32122d6c5c71a59 0xb438945af805a 0x16ce0168c288b63))) (q (q (w 0x2f42086c10d1001 0xb435b45b5805a 0x130e01684c28b77 0x6022dfc02d0ea5) (w 0x34fc4004181805a 0x175648688008ba7 0x3462163c5c7058d 0x171c67445e58b8e)) (q (w 0x17ae68788008bcf 0x2d7a0b8c02d02e1 0xb408145f58b8e 0x17de01688988207) (w 0x20020bbc02d02ed 0x171c34e45fd9246 0x182e36088008bff 0x301229ac02d0a69)))) (q (q (q (w 0xb4607460f805a 0x184e01689828c23 0x2e6a30ac02d0cc1 0x9a44004623805a) (w 0x189601686d884d3 0x172215ec02d0579 0xb429645c98b8e 0x18b601686588a5b)) (q (w 0xf62217c42f1001 0xb456f43d9805a 0x66e016819a8c93 0x332302c02d0c09) (w 0xf5a066c5c7005a 0x171c56243d7805a 0x195e6c988008cab 0x24da32cc9f31001))) (q (q (w 0x1764400465b805a 0x198667a88008bb3 0x1a4a155c02d0555 0xb40a24677805a) (w 0x78e2e381e2828b 0x4233cc02d0df5 0x99c4004011805a 0xa6e016829a84cf)) (q (w 0xe7219dc5c70675 0xb45cb439d805a 0x1a60348800805b 0x321a2e3c74b17b9) (w 0x19f63eb87d5036a 0x263a342c0eb026d 0x4dc099807f021e 0x8cc02a88c48d13)))))) (q (q (q (q (q (w 0x1a2e0a9891080ab 0x184a346ce470fcd 0x7045d2468f855e 0x22fa349c0030106) (w 0x255437646958222 0x1a5e45d81f30416 0x1a6661f88bf0011 0xabc34dc255060d)) (q (w 0x14546be469d81ba 0x19b40e246a5866e 0x716026858103ba 0x71a357c89f00ad) (w 0x7162c081dd038a 0x7762e9851f0bf9 0x1dba2c0c30f0d41 0x29122e9c7710852))) (q (q (w 0x19f43c445fd8a8e 0x56c00c817d0f42 0x6760d1819c8cfb 0x34ca0d1c6d10139) (w 0x19fc50746b387ca 0x1e9c717878a8d6f 0x95431146b98f4a 0x1afe0978c388d7b)) (q (w 0x1e22360c47b05f5 0xec405b46c78112 0x2845df46cb8652 0xc9c24b84531776) (w 0x143409a81330d96 0x28608984e113ce 0x28d20d1c1a316d9 0x142a116c175045a)))) (q (q (q (w 0xfcc66146cf9982 0x1b3e3678b9309ca 0x142a36cc06b154d 0x1cdc6e346ef97ce) (w 0x1c2615384988df7 0x1dd2386c10509b1 0xcda389c7ad027a 0x155c21e471d903e)) (q (w 0x199c32287250e06 0x21422abc2a9055a 0x6f43d046678416 0x1dd408487da837b) (w 0x1c8e1ea84388e43 0xa461488d79051d 0x1b7a04cc0991081 0x33e43d146df8296))) (q (q (w 0x4142cc46df8dbe 0x1d5409d876a8e4b 0x1cde46480088e57 0xeba00ac41b0029) (w 0x2f041474739846a 0x24f42d783010356 0xcbc435831510ca 0x2dfc401473f84aa)) (q (w 0x3945e247418f36 0xd5a3a3c7910e87 0xf540c0435784aa 0x1d3606e84628e97) (w 0x10aa3a9c2eb1b95 0x5fc104478d8a8a 0x32ac3da417f8112 0x1e7e24287568f2b))))) (q (q (q (q (w 0x169a3d5c2c10a41 0x9ec0ac47cb80d6 0x8bc1148e11149a 0x1fe620d8a9684f7) (w 0x272400c2b10505 0x16040e5480994f2 0x2036664879a8397 0x203e55a86a30dad)) (q (w 0x16a2408c8eb0f5d 0x195240ac2b10906 0x88412c481781ee 0xb9c1ab481987d6) (w 0xd5e18d8319054e 0x1a4426c88f91789 0x226c101481d80ae 0x208e3758aae9043))) (q (q (w 0x1f3a064c0c90f59 0x374404482581ea 0xcac41284111057 0x30c07880091696) (w 0xe562628394904b 0xe34061825103a9 0xe365d2878884a3 0xe1e19383870861)) (q (w 0x2eec1c382510729 0x2482128c8250186 0x946128846d1696 0xcac23684650f9d) (w 0x222a1c3c41101ba 0x1b441c383d3003e 0x30e12880c3013a 0x49e0ea851f024d)))) (q (q (q (w 0x80a0efc1df01a1 0x165c50442519942 0xe1e0d3823f0d16 0x122402b81211795) (w 0x9e406b83b68243 0xc8c5c98ae281af 0x3944d44279864e 0xb9c082862c8647)) (q (w 0xc6c6398158872b 0x10c645783b7938a 0x119610286f9038d 0x39b2262c8a7076d) (w 0x2bfc28fca610186 0x2662418cb3d104b 0x8bc10343ed87da 0x9a60ea8268845f))) (q (q (w 0x211e28f880510ed 0x2bea219c43310ed 0x17dc18381a30bd2 0x5d60ba822e909f) (w 0x2a6a03cc22700f1 0x89e10181fb0bda 0x792117c15304e5 0x9ce18786e51d0a)) (q (w 0x60414e83eb0f3d 0x214618786e504e6 0x1c9e26884cf0e4d 0x16c242ac9fb1331) (w 0x1b431d4861827a 0xaf4322406d80de 0x189c639486387ae 0x271418d896f05aa))))))) (q (q (q (q (q (q (w 0x80a434c2330032 0xe6c356486b8a8e 0x115c25b84bd006e 0x106c243847f06fe) (w 0x40c1ee879e806f 0x120c20c410382e2 0xd945ff82d88833 0x121e1ee818088ff)) (q (w 0x2d9225bcd131aed 0x20f430944bd868a 0x7ac38d46ad8f52 0x21d62548d528e37) (w 0x210243cc2a70c25 0x350c3c446af8d5e 0x246048813490ff 0x7ca330c17d0cc1))) (q (q (w 0x115241cc8391caa 0xa7441c488b950a 0xae4431429d8fc6 0x218e0b283229073) (w 0x24a2015c7cd0055 0x1f1454547cd8032 0x77e0ef8c1c8f8b 0x18244bcde71575)) (q (w 0x17d45084061800e 0xb0435648998a3e 0x226e40889b88d5b 0x227627882c51601) (w 0x61a451c20b08dd 0x2014681418782a6 0x1a2e3458944900b 0xb0a454c9eb0ff9)))) (q (q (q (w 0x2b5c1e0402d805a 0x18bc56b88f28587 0x22ae5d487888c5f 0x22d60bd80031195) (w 0x1dda45cc2151bdd 0x1d843ee860f14ba 0x1ebc02b889f1172 0x1f040df81fd0032)) (q (w 0x22d645a87890e62 0x291245ec17d1659 0xf740b8471d8e3a 0x25dc1cd8bf4918b) (w 0x1c0222ec0e708ba 0x6542c785550d56 0x216a2aac29f04b2 0x1dda380c7890112))) (q (q (w 0x216e0a0866d0222 0x240c463c1111021 0x16940e5885b0ec2 0x2aa217ec00905fa) (w 0x643cd866d009a 0x216e18a88650106 0x4443bb813d08dd 0x82c00c88c70f5e)) (q (w 0x65421548cb970e 0x236c0dc89270ec2 0xbc417788650462 0xc542d78715118e) (w 0xd40f5830f08aa 0x56c2b78777020a 0x1f043cd82550416 0x44446581d503c6))))) (q (q (q (q (w 0x2e1c4dd804d009e 0xa24143880c832b 0xc5417e845510ca 0x1c00187af118e) (w 0xa26465879b020a 0x272c401802b0f81 0xacc15b898101a2 0x6c45d280f90276)) (q (w 0xb9c26c8455097e 0x4dc42d82a7062e 0x20c01a80070006 0x1ddc027804d020a) (w 0x1fdc465879b0222 0x8c43b08233032a 0xa2408b830f0ca6 0x722015cb870416))) (q (q (w 0x333c0a681e510ba 0x9ec23f414d8126 0x9a402e41958ab2 0x7c32a405d81d6) (w 0x2c2c151401f83aa 0x5ec15141e5840e 0xc60f81e5186a 0x7e078817b003e)) (q (w 0x9ba0dbc381036d 0xaec2f780cf049a 0x4190866305d2 0xb82067c16b0ce2) (w 0x1e9a0b5c2df007a 0x5243ac41e5836a 0x9be15b87be849b 0x27142e181a705a9)))) (q (q (q (w 0x22144c2330636 0x3744a442b397de 0x71c0c38ba885df 0x4d41738c5a830f) (w 0x16bc12a810505be 0x12a44d542f18356 0xe0612a879685fb 0x27a23fc47b0825)) (q (w 0x724584826b06ba 0xd7635086e5061a 0x12a61d78aff1499 0xa3a2e1c9f917b1) (w 0x88a2f7c2a702b6 0x211417482eb0316 0x243a329c801115a 0x198e0ea88af154a))) (q (q (w 0x3914338c24111fd 0x1dec06b8316901b 0x22bc0ea8663159a 0x325424a850281af) (w 0x35c2a2883f0ebe 0x643cd8149101a 0x317428340d781a2 0x1d82283c4fb1856)) (q (w 0x141c331c3850d6e 0x7f409f814901ae 0x141e0a4866281af 0x734331c1b31255) (w 0x4143c484d90b5e 0x63c09b813300fa 0x249c06e80e301be 0x140c34885ed178a)))))) (q (q (q (q (q (w 0x1dd415b80570626 0x35c2838e451856 0x35e00c879b027e 0x260402b85cb0edd) (w 0x246af895d0f12 0x2e3c15b80dd01da 0x39143ba807f0cfe 0x35c00c879b027e)) (q (w 0x244908950827f 0x35c09f838508a2 0x249c07e829481af 0x193c06b40fd84aa) (w 0x1f9c0a48761157a 0x5740d6866281af 0x227c0fa81f702c6 0x8dc0ac805704ca))) (q (q (w 0x280c47f820b047a 0x18c09780ad018e 0x1cdc13e8dc90232 0x19fc06b80190f36) (w 0x2074068412f851a 0x27241ff89990a16 0x4140218c5f01ba 0x1c5c4ec88cd026e)) (q (w 0x4bc4ae80731b02 0x4be06b80190f36 0x14b41888e3b10e1 0x142c4c2849d075a) (w 0x143a09fc0dd03d6 0x211c13388910d7e 0x37440e813f01a2 0x11c08b804f026e)))) (q (q (q (w 0x643cd81050222 0x35c00387cd025e 0x1cac084813e800f 0x643cd81fd0c16) (w 0x4d404280d70266 0x11e097811b000e 0x1d5424e896f1045 0xc1c08482a7192a)) (q (w 0x4ec0238255103a 0x4bc0f580190f36 0x35c003813301ba 0x12743758d96808f) (w 0x4fe1538c95062e 0x182c2858497016d 0x3743a4813f0d36 0x7543b8413f8266))) (q (q (w 0x1d9c3b98219154e 0x125c1ea86cb0ed6 0x142c4f3850d130a 0x4fc03181fd0c16) (w 0x4d40428041008e 0x1e6c06b812f000e 0x3844557413f8032 0x59424e86eb0ede)) (q (w 0xa9c15b80fd0eea 0x95402b83070d22 0x52600c879b03d6 0x63e24b8d27016d) (w 0x138411ec3b91725 0x5240c7850b0a1e 0x3740978047027e 0x4d402080d70266))))) (q (q (q (q (w 0x21dc2b34007800e 0x12742278989047e 0x215c4c2899b0936 0x4ec3b9404787ee) (w 0x38ec437413f8eba 0x1d820a4c3ad11fe 0x4bc133c7770276 0x6b40d989ca851b)) (q (w 0x15c32682e1097e 0x564005818905c3 0xb9c17982f50012 0x9e436583ad020a) (w 0x12744cc8d270dfa 0xe140f584970936 0xd7c49084708313 0x138c5c984e103be))) (q (q (w 0x1b3c0c4850b0a1e 0x1e6c003828d070a 0x1e09780d70032 0x22048c7790121) (w 0x34041c2812f985a 0x1c3c482670313 0x1d6c09d877083bf 0x246c0ed8204851b)) (q (w 0x35bc118807d04fa 0x1e240ef82059a86 0x142a003c0d7000e 0x1abc3f040d790aa) (w 0xc4636a8c0283bf 0xc4e23b85f508f1 0x140c3d681470ebd 0x150424e854504da)))) (q (q (q (w 0x4dc03b8021109a 0xd2c332847b000e 0x2a9a1afc3a701e6 0x1ea43d087a707be) (w 0xdc403188c10e9e 0x1d54055875a8773 0xdc41dc81470ea2 0x18c04489850f12)) (q (w 0x254409b884d01a2 0x3cc00280070cfe 0x1940ea8005820a 0xd7c079834b08f2) (w 0x4ca032c0f30266 0x11d428580ab884a 0x189c29e434b81e6 0x35ac2af87c486bf))) (q (q (w 0x1e24010806301e6 0x26944c283710112 0xd7c02b889f0936 0x8c1a580890f12) (w 0x1940038077109a 0x4ec3b240218a7a 0x4da011c8810e9e 0x4ca010c0f30042)) (q (w 0x8407981d5000a 0x822002c02103fa 0x142a010c207033e 0x99a032c4e10142) (w 0x142c28784dd18ce 0x2664657800880ef 0x194464800500ee 0x1444a813301ea)))))))) (q (q (q (q (q (q (q (w 0x226002889480ef 0x2324050c0050011 0x3cc38b888081e7 0x4ec38b874e833f) (w 0x1c0cf87650012 0x1bf209dc8c9000a 0x4ec27089e70d96 0x1de03b84230112)) (q (w 0x1c07987171099 0x204426c407780ee 0x3ce00386de8113 0x3ca09dc47b0a3d) (w 0x68401940f3907e 0x2132019c0a5014e 0x342079c00701e6 0x2664377850b047a))) (q (q (w 0x6860038023033f 0x63a11ec0070045 0x2402dc11100b6 0x1427283850a22) (w 0x2820c7c23d1986 0x26145e740a1870a 0x99c27281a084cf 0x4442288bfd0082)) (q (w 0x1dc11e818f0142 0x2ac239407781e6 0x2ae6b987888143 0x14320c7c4f90f5d) (w 0x68628780070bbe 0x2411ec0ed11e9 0xffc4cc800518ce 0x1603b80f30342)))) (q (q (q (w 0x140038d81031d 0xc0434d400580ee 0x8043c4400789b2 0x8ac13f812680ef) (w 0x63e11a878881e7 0x20e20cfc19f1985 0x27aa0d0c30f0d42 0x1e8c3ce84b90586)) (q (w 0x80604e86c5000a 0x99e15586470629 0xc03d834907e1 0x56c59a85028007) (w 0xaae4ef878880f7 0x1866cb811100c1 0xf601e803f0b69 0x1f7a01fc2290f11))) (q (q (w 0xbac0c64229878e 0xb0e175830c831b 0xe8a144c2890f11 0x2dbc1aa80150cd6) (w 0x27417d84130da2 0xf541058364802b 0xd2e0d18d148693 0x89600c8225045d)) (q (w 0x402117c4c90f11 0x42c25d410185fe 0x388428b86f10d56 0x1c321aac32f1262) (w 0x1d4c186435f85ce 0xdbe2ac836e8747 0x1faa114c2290fa1 0x17fa1dcc7b713d6))))) (q (q (q (q (w 0xe0619789310702 0x2f621f8c3e50825 0xf242f143ff8042 0xa462f98290884b) (w 0x11c628d86430de5 0x7e60fc877f03ed 0xffe0be85c307fd 0xa9c23ac8110c25)) (q (w 0x126e12a8652892f 0x9c61fb843304e1 0x273209dc13b0f9d 0x53c37f443397b6) (w 0x13441f387270642 0x80c0f98419099e 0x200c65087e703f6 0x56c0318932829f))) (q (q (w 0x89a190c54307a2 0x147c3e7422786b6 0xfb21adc47b0906 0xa7a1f6c51f068a) (w 0x1aaa1aec3db06ba 0x147a20cc151099e 0x22b43cd44b9897a 0xd7638a835c8977)) (q (w 0x1eec71f82c10b51 0x87c14844bd8f7e 0xd72264c2eb05d2 0x27aa161c6a10586) (w 0x157a24ac7ad092a 0x126c3cd446d88da 0x132626488008937 0x220d8c1b105bd)))) (q (q (q (w 0xa5225bc17d096e 0xac440144dd85ba 0x13e632a878889cb 0x28fc0ad82a70c5d) (w 0x205c4bd85610abe 0x13cc2468a548a0f 0x12361ed89eb189a 0x22b415889b70991)) (q (w 0x1a843f5879304aa 0x132618a8865061e 0x80a279c8c50ec1 0x33fc401868d0582) (w 0x80e187872d0ffa 0xb6c2ba8dd70b69 0x19143888729087a 0xc5438f82e905d6))) (q (q (w 0x64c0c5871c887b 0x145430985a5087a 0x1d8423d8d8a8a23 0x8762a6821d0a06) (w 0x206c14f81d71069 0x151c15d82bf05fe 0xe642c7825c8577 0xe66355870e84bb)) (q (w 0x110a2a6c2090f11 0x82221c6450e52 0x5ec62082a3023a 0x2343c440f781ee) (w 0x1fbc4a487da811b 0x1e8c3988058823b 0x384413d891280b3 0x14ec4f886a306ca)))))) (q (q (q (q (q (w 0x1fb4034417b8ab2 0x22ec0d6841880d3 0x87c0e4453b8cee 0x159e2c086368393) (w 0x2bba0e4c2ad0391 0x7142e04575858a 0x2bfc2d684728b03 0x150a254c3af0952)) (q (w 0x127c36b446d88da 0x1476165851c893f 0x8d420384370ba9 0x1a1c4d242358ab2) (w 0x122c3df44078a16 0x16b61fb8b74886f 0x170e4b389a517e1 0x101c6f284a31349))) (q (q (w 0x14344f3840c880f 0x82c5e68292881b 0x2e922e5ca9502ca 0xfc21e9c3d3174e) (w 0x13742bc43f18922 0x2042db449182ca 0x10dc43544dd87f6 0x1eec3db87bf04de)) (q (w 0xdb61b68a0a84df 0x259c4b7850d19b2 0x23fa2dbc3f7008e 0xf2c59745df8466) (w 0x215c286843313c2 0x19421e5c3f7008e 0x1192000c0710002 0x562038c0810462)))) (q (q (q (w 0x28cc43f89c50332 0x7ac0408231040e 0x11960d985ae840f 0x374594881d03a9) (w 0x9dc45245e3971e 0x2040388d6f18e6 0x2c92038c78910fe 0x16d42bb85190dea)) (q (w 0x3c000815d0076 0x172c10588410912 0x92c12982e70632 0x1af40da86230c5a) (w 0xeec0388b8f01ba 0x15c3268691113e 0x2ca4049832f0e0a 0x4ea038c5e30fee))) (q (q (w 0x27437482fb0986 0x277c1598bd68103 0xc5a09dc859011e 0x4141738133067e) (w 0x94e12a86bd1ba2 0xace02b864d0d22 0x4ec3c484c38fee 0x172e0fe89af0c4e)) (q (w 0x2072008c011129d 0x4142f1c13701ba 0x1fc22f9c859011e 0xd7c09945f582ca) (w 0xa5415380dd062e 0x17d41afc255124e 0x182e02b86910bff 0x328400a462f8f12))))) (q (q (q (q (w 0x248418946378f9e 0x114431b8345070a 0xe1629283bb1896 0x147c3e7847d06a9) (w 0xbec21c847b06b2 0xd5629287dd070a 0x1f3c2bd8daf0301 0x1f3a1acc83112ae)) (q (w 0x11ec28f838590a2 0x58c1aa835904e6 0x1ba4317835f02b6 0x1e2402b8691013a) (w 0x1c42e5856f0be6 0x94c3fb43558fce 0x17cc3c4835506b3 0xd5602b864d0d22))) (q (q (w 0x75223ecca104e5 0x13409d45f386aa 0x20b231bc8590bb6 0x2abc13f86eb08d6) (w 0xa4c3e682a7024e 0x4dc06e80c3017e 0x1e245f98063026a 0x2a5444789328187)) (q (w 0x18dc3c487f102ca 0x15c348889f0032 0x312c39141278fee 0x216409d84511426) (w 0x2d2c48f847888d7 0xd144b5842f0892 0x354004442f8a3e 0x22bc3c080d582b2)))) (q (q (q (w 0x19e462583d508a2 0x53a224c7db0102 0x328423187610516 0x1b440ad85430656) (w 0xc3c396809d0dd2 0x39c422485a10a4a 0xc62323c7cf08fa 0x18c1058135072a)) (q (w 0x15c44f89330912 0x2ef43114395836a 0x1d8425a84b1029e 0x144c2da8ca105f6) (w 0x39c422483950c8e 0x10bc3e7847d0b42 0x1b442358789036a 0xc3c396809d0dd2))) (q (q (w 0x17cc09385250fee 0x1f9c03885cb06aa 0x18ac2ac8a8e829f 0x11ac217838504c2) (w 0x17cc093814f0fce 0x1c603885cb06aa 0x49e4ef86930011 0x29220a7c53f0971)) (q (w 0x53c07c817f087e 0x23c09b89df0032 0xe440e081e281f3 0x27146cd81191376) (w 0x1be407c844d02b2 0x3e642c808f13be 0x8cc37c817513c5 0x1c4318408f811e))))))) (q (q (q (q (q (q (w 0x53e0b2835e80e3 0xc6a0bacca113d5 0x78e11282331886 0x4ca130c53d0a09) (w 0x24076835591c6 0x55c22d438584c2 0x18a462543118622 0x111603e8444887f)) (q (w 0xe1603886270709 0x641c286930c5d 0x6448b835e870b 0x602224c0570d22) (w 0xd7c0ad84451846 0x15c348809d0dd2 0x1e2403883850f9e 0xd5a1c2c7e70c16))) (q (q (w 0x15c32686910466 0x30921abc3850c5e 0x13fc3ee84cb107e 0x1c404e86e9070b) (w 0x120c454445b8c4e 0x1f3c235c7c11006 0x116e038845b08fb 0x3b46268e0b156d)) (q (w 0x1e1c41f80090ffa 0xbec21c847b1846 0x27437486dd087e 0x4144ec8aae8963) (w 0x374183881d054e 0x56c2588a651376 0x15c12a869106be 0x1e1c0c044b184c2)))) (q (q (q (w 0x3746bf8136896b 0x106c710884f0a26 0x1c7c1af815b096a 0xc5412a86e90d22) (w 0x12c43e7809d00ae 0xd5c313845b089a 0x2ada22dc7e700e2 0x240768133020a)) (q (w 0x10fc17d847b0fba 0x1b82258c09d0dba 0x37418384ff054e 0x1ba413084b114ca) (w 0x1f72258c255013a 0x29ac2a144b59c42 0x144c265cd7f182e 0x56c25887cf096a))) (q (q (w 0xc54348871f06be 0x116c313807100ae 0x2c5c51d44b186ae 0x1f9a282c62b0ab2) (w 0xd5c22d85050962 0x4bc129878886af 0x116e02b864d0d22 0x18c40984910d79)) (q (w 0x30409a80dd0f12 0x27ac22d811714ca 0x1a4446487fd0f82 0x45e23e87f700ae) (w 0x45c23583850f9d 0xd5c038809d0dd2 0xf9401e80b4822f 0x104c17d8397103a))))) (q (q (q (q (w 0x25ec23d8aff01ba 0x30b42f4841106c6 0x1e240b485cd0ba2 0x954129835f0a2a) (w 0x193434887b70f76 0xf618a871f00ae 0x2d661688c90f8d 0x2d46258d01087d)) (q (w 0x30b404e86e9189a 0xf412987890ffa 0x45c02b864d0d22 0xf603883570fee) (w 0x82c031838f0aa9 0xa9c082831b026a 0x120422e8bc5103a 0x27ac1ed8c4d0882))) (q (q (w 0x1a4404e86e90d8a 0x21d4187871500ae 0x180401e87cf0f82 0x27436887f7022e) (w 0x322a01ec35700e2 0xf43f340118022 0x18c5eb8134807b 0xcac61187c10782)) (q (w 0x1e240ad8543088a 0x60c3fb825306be 0x1934348809d0d8a 0xf41ab807100ae) (w 0x2d611983b6807b 0x30dc18d41178f12 0xa5a1c2c0190466 0xa5e1198385138a)))) (q (q (q (w 0x8cc05a8c9d0631 0x94c1af878902b6 0x1fdc02b86910c9a 0xf601e8357016b) (w 0xf40fe435783aa 0xede41f84fe807b 0x2743748c4d18ba 0x11ac3e787c10ffa)) (q (w 0x1844b0843e8783 0x104c21c847b0dd6 0x1866cd883f1846 0x1ba46258c4d0ff9) (w 0x20ec61143e5813a 0x366c03087cf0302 0x27437487c107ca 0x1f9c038803d0782))) (q (q (w 0xf060b2839480c3 0x1ba41db867109fd 0x12cc48b43b7813a 0x15741ca862d076a) (w 0x9dc21882d50f12 0x1b841ea82fb05ce 0x6046508acd0482 0x1b4437487c109fe)) (q (w 0x1f9c3fb8019013a 0x328417d42778f9e 0x1f9c1db82771896 0x1e242fa839484ef) (w 0x9dc3158505052e 0xd5c3fb8061007a 0x1d0a01ec63100e2 0x204a030c7db056e)))))) (q (q (q (q (q (w 0x1742038c47b0a3e 0xc9416c42778a2e 0xd5e3fc87dc864b 0x8cc00c868b05ed) (w 0xed60d581b50f12 0x152038c0711941 0x95437189570bde 0x140a02ac0190306)) (q (w 0xede4d583230a52 0x10fe0938a7d10b1 0x1a441298d6906bd 0x1e2422dc0570c9a) (w 0x11ae27a87e888bb 0x227c1ca888317e5 0x26ac3fa447d80ae 0x1f4c109846a8963))) (q (q (w 0x161c392844888d7 0x12ce03182088893 0x1d1227fc3331355 0x22c402f832905e6) (w 0x10fc5b5895118d2 0x49c112869311ae 0x7543178019040e 0x140a103c627007a)) (q (w 0x151c15b829f18ae 0x1fc4179c30f0e2a 0x62447f820b1006 0x17fc3c4451f8ffa) (w 0x147e02b86910a3e 0xbc42cf83931111 0x64112869313ba 0x1e2229ec0570c9a)))) (q (q (q (w 0x1fc429e814f829e 0x75402b86910a3e 0xbf62a382fc8a3f 0xf431382070a3d) (w 0x14f609d845c840f 0xe543fa82f30fe5 0x14f40fe453f82ca 0xff40a4453d935e)) (q (w 0x36410782668293 0xe5429f87f50fe6 0x1b3c3e787f102ca 0x18dc3c4845b0292) (w 0x11f206cc0190a7a 0x304097420f82ca 0x7f4464845b0f12 0xccc00c8740825f))) (q (q (w 0x11f627f880284cf 0x7f2118c2310f11 0x4bc3e7826f04ce 0x1fc406c830f0e5a) (w 0x1fdc28a84b4825f 0xf7c14d42678f9e 0x1d843e08ce50fba 0x11ec4ed8a7a8537)) (q (w 0x317c40182b70b36 0x1fc229ec2050312 0x116c3c4853d04ce 0x4bc06c83150e3e) (w 0x1ff4179880284cf 0x6260c488ff0416 0x35c0c4820f0f11 0x364097826701a2))))) (q (q (q (q (w 0x11f4137412f8fe2 0x1f3c187872d01b2 0x1fc404e86d1025e 0x4be01e820701b3) (w 0x6262e2807d1b91 0x12746a4833b0a15 0x99e43d8122840f 0x14341d983a90b15)) (q (w 0x56c10482671b86 0x1934348835f05e2 0x1a440a782a500ae 0x344285414f80ae) (w 0x53c0ea4209893a 0x128c2e1414f8fe2 0x64032426792ce 0xf54259838e80cb))) (q (q (w 0xd9c6e142a58a1a 0x1f0415289a509be 0x1e240ad87cf05e2 0x1b1422d835f040e) (w 0x15c3268691013a 0x1fc40a7840704ce 0xd7c06142a583fa 0x18dc02b8691113e)) (q (w 0xff43c485f50032 0x53c00c86fb0c6e 0x8145dd40c3854a 0x62600c81891a22) (w 0x42411b80e50a59 0x1dc40ac87d50f9e 0x116c1ca8209021a 0x15a40c4878902ca)))) (q (q (q (w 0x53c2e28e4f18be 0x1fda0c4c0c3054a 0x81c3e783810536 0xa9406181890032) (w 0xa6c3fe4205829e 0x4d453e88e8846f 0x18c65187fc8537 0x2dcc3e087610536)) (q (w 0x8243e7820f0f12 0x2743628189040a 0x1fc406182a5029e 0x4be01e812f0187) (w 0x1a441e088630fe9 0x22c06a418980ae 0x293c61c823f09da 0x2d443be8a5b0a1a))) (q (q (w 0xfdc023885705ae 0x287a023cb790c4e 0x19d466189990806 0x7145044205930a) (w 0xe1414b831b034e 0xd7c0ea41a78466 0x1a443c481c582ca 0x196a107c1a700ae)) (q (w 0x161c119c0e5020a 0x1d6403582050f9e 0x69c3c4820f0f6e 0x4bc01e8b79008e) (w 0x8162db83ca808f 0x37414983b51ab1 0x35ac03181f1026e 0x23fc338820b0242))))))))) (q (q (q (q (q (q (q (q (w 0x227c43480650f12 0x6410280570d22 0x261469382d280cb 0x4842ef845c8243) (w 0x194102898501a2 0xa5c0ce825a80cb 0x1943e781890f12 0xf402380658fe2)) (q (w 0x15cc6e14047825e 0x1f3c224818987ee 0x1e242668c590bae 0x2aec4b78b7903aa) (w 0x1fda0cec1a7112e 0x1e243e0846b0782 0x133404e82970dba 0x2aec102896f0c56))) (q (q (w 0x11c0cec19d112e 0x1362023c03d025e 0xeb403082e70216 0x12d40b185170de2) (w 0xc54348871f06be 0x3e43c487cf00ae 0x149431384ab07da 0xdfa030c1d50ade)) (q (w 0xb3428184570a9e 0x1f743e0847b0656 0x1ff4063847308f2 0x4cc53280630012) (w 0x37407180df026e 0x98440182b7178a 0x1cb402b869100c2 0x37e0ea8627061e)))) (q (q (q (w 0x132a071c2f10621 0x12d41af851302b6 0x1a4438f80df0f9e 0x189c0308057062a) (w 0x7043c440df83aa 0x5ce0b98788825f 0x1e220e0c1eb0485 0x20c3c4417d82fa)) (q (w 0x1f603e87888107 0x1e220ffc1ff0f11 0x7ac1224087810e 0x90e0f586b0847f) (w 0x244a0c2c1eb0309 0x26f43c4424583d6 0xa964dd878884b7 0x3342166c1eb155d))) (q (q (w 0x214c3c442d383d6 0xbce0f5842085e3 0x1e22188cb630f11 0x7ac598433b9186) (w 0xe16634878886ff 0x1e221d4cbb10f11 0x34443c443b391ce 0xf2e4848788876b)) (q (w 0x1e22201cb890f11 0x7ac51b44219ae2 0x115e6fc87888893 0x1e2222dc1eb09cd) (w 0x7ac3ff445d9386 0x11f6453878888d7 0x1e22259c1eb1381 0x22fc3c444cb8cda))))) (q (q (q (q (w 0x137e3408788899b 0x1e22273cbc70f11 0x7ac50d44ed950e 0x14f60f586e28a5b) (w 0x1e2229fcd6f0f11 0x7ac58a4543991a 0x157648187888aab 0x3ba2b4c1eb1cf5)) (q (w 0x7ac43640ef83d6 0x6ee0dd87888b37 0x1e222e1c8590f11 0x1be43c442f785ee) (w 0x17be43e87888baf 0x14d2213c4270f11 0x1d43c4453583d6 0xdde1bb878880eb))) (q (q (w 0x1e220cdc1eb0335 0x221c3c445f398ca 0x176e2ed87888beb 0x1e22315c8dd0f11) (w 0x7ac1d6462f9a02 0x161e0f58586875b 0x171a083c1070f11 0x1a643c445c783d6)) (q (w 0x193e39f87888c8f 0x1e22328c6970f11 0x29243c4427b84f6 0x8b611687888ca7) (w 0x1e2232ac7390f11 0x1a4c3c446638e32 0x5fe0bf87888ccb 0x1e22335c6950f11)))) (q (q (q (w 0x2f5c3c444318862 0x131626287888cdb 0x1e2203cc0790f11 0xac3c446618cc2) (w 0x6560ca87888057 0x1e22338c8bd0f11 0x843c4436f86de 0x19de6a087888043)) (q (w 0x1e220c3c1870f11 0x235c3c4467f981a 0x2460f580908d03 0x1e2200fc01f0f11) (w 0x177c3c44225844a 0x1a1e61687888bbf 0x1e22047c08f0f11 0x14743c444dd89ba))) (q (q (w 0x141e28387888a3b 0x1e22222c4450f11 0x12dc3c443ff87fe 0x4ee09d8788896f) (w 0x1e22093c1270f11 0xf4c3c4469396b6 0x8d611a878887a7 0x1e220f1c1e30f11)) (q (w 0x205c3c446378c6e 0x3e607c87888d2b 0x1e2214bc2970f11 0x3dc3c440c18182) (w 0x10fe21f878881ef 0x1e220a4c1eb0291 0x69c3c441eb8e7a 0x1a5e00287ce834f)))))) (q (q (q (q (q (w 0x76054801d17f1 0x9401385890a99 0x6454c8127026e 0x15360428d1c8153) (w 0x15c34885ff03a9 0x327c2d940a98152 0xe3c031813701ba 0x66455145898d2e)) (q (w 0x111429f887f0232 0x1994112855d0bea 0x124432d44458032 0x37ec23880e900de) (w 0x1b6c18a86f70c4a 0x17fc02b869102ca 0x1622037c0570d22 0x1f0403784451846))) (q (q (w 0x189c04e86c50ade 0x1fc4054803d0d2e 0x15c34881c488e3 0x2da0e2c627088a) (w 0x102c5ff8b91067a 0x84144805f0d8e 0x271448d8199070e 0x199414b831b0632)) (q (w 0x8600c8a8909ce 0x8434b806f0f81 0x15bc01e8627038a 0x863f880a908e2) (w 0x8940f58a23087d 0x34a037c6270032 0x1a5c65180970a4e 0x1ed41af8e210fbe)))) (q (q (q (w 0x394c3f187570fa2 0x274348871f0d8a 0x7546118057062a 0x1a5c0f1844500de) (w 0x182c3138021007a 0x26bc09d402183aa 0xc4416a406f8c6e 0x8c403e887f138a)) (q (w 0x10c434540978032 0x1e205bca89052e 0x246c00481db004a 0x21fc08a8113026e) (w 0x3042ae807d0a7e 0x1b341998d5280f3 0x6403787c1062a 0x1f9c34b8079049a))) (q (q (w 0x8da03cc021007a 0x1bc03c87f7012e 0x8405b86970032 0x29c462140c1807a) (w 0x4dc05f8bbb0232 0x642ae807d10fe 0x2dc0608237000a 0x6403780790fee)) (q (w 0xf0401e86970042 0x863f880210fee 0x1f44e285d702b1 0x394c03cc22d0462) (w 0x366c23e8158816f 0xf405b87e68183 0x5fc06a40b78042 0x11f426281c7116e))))) (q (q (q (q (w 0x7ac06040d580f2 0x26604d80988183 0x4cc320810508c9 0x1f7204dc0dd01ce) (w 0x1bc404d881d0216 0xd7c25a81630a2e 0x15c18a86910e3e 0xf405b85250d2e)) (q (w 0x840ea86270ade 0xc5436683568333 0x130a0e2c6970fce 0x21020e3c0b70332) (w 0x71c0fe405380a6 0x2fc0018008838f 0x2fe5938b8f00fe 0x1409987350269))) (q (q (w 0x1514281880283b7 0x41431182870a82 0xe540ad801903b6 0x4d4031802c83b7) (w 0x354c19581db021e 0x146c080bf1942 0x71c18a86cd0042 0xf40cc87f70d2e)) (q (w 0x394c01e402d816e 0x394a016c7e7005a 0x22bc0ac89c50482 0x8401687e71ce2) (w 0x2fa016c03d0332 0xdca05fcb271426 0x13d20a1c7610286 0x1f043c38ac101fe)))) (q (q (q (w 0xf141ea8143017e 0x234c01087e70906 0x6643fb8803065e 0xb462e803d0d2e) (w 0x9045bb40bf838e 0xf5404c8761159a 0x317405f87e7078a 0x227c0e3802d1006)) (q (w 0x6643fb869700ae 0x22016c03d016e 0x20ec72940b7815a 0xf40168d9b0fce) (w 0x2e3c0018d90817f 0x1f9c722807f164e 0x66401080050032 0xe05f81c7007a))) (q (q (w 0x1f9c62e8e4b1581 0x2fc001829d0f82 0x141418786e5038e 0x8401e8005005a) (w 0x144c71081288007 0x144c25a81288043 0x64001879a805b 0xb3415387428007)) (q (w 0x37c3e7844d0033 0x12ac02b869107da 0xc02381d501f2 0x107c230403d8b96) (w 0x145c378809b0c82 0x7d40b184b50366 0x30e405fc06303ee 0x14343e7847b0416))))))) (q (q (q (q (q (q (w 0x9c442b82d7011e 0x227c38f803d07ee 0x27402b83150da2 0x1494001856f03aa) (w 0x351c01ec5cb008e 0xcac03d40ff8b96 0x12c44b6832300f7 0x27436887f51ab2)) (q (w 0x1f3c094c0570d22 0x11c01e80ff085e 0x4ec5fe829a8287 0x114c6d6413b9532) (w 0x1bbc271862d00be 0x52417382f508a2 0x2774448813b075a 0x12ac0a1805f96ea))) (q (q (w 0x11c01e80ff085e 0x7da0a1c0030b96 0x18c28184630516 0x11ec10585450656) (w 0x282c21989e11006 0x23c42b82d70a1a 0x274368814307ee 0x10bc3e78057113e)) (q (w 0x11c01e85cb01fe 0x78442041438006 0x4ec14d876100c6 0x50c28286fb0fee) (w 0x3fc2178057113e 0x11c255803d0b96 0x6740a7403d8006 0x11ec10580be81ff)))) (q (q (q (w 0x215c16b850d13c2 0x15bc03083f7011e 0x15c44f809d0da2 0x1a5c31383150e3e) (w 0x2a40ea8525007a 0x26c37840618006 0x38845e281630a2e 0x3e416682a706be)) (q (w 0x1bec253844d0e56 0x2a429281d500c2 0x15c34884ab0ade 0xc31383150e3e) (w 0x362030c03d0d2e 0x23e00182050186 0x142e5805f0251 0x18404784ab0d2e))) (q (q (w 0x16b202fc003007a 0xc002805f0b6e 0x4fa02fc03d00c2 0xa343b088410432) (w 0x141414d813b00c6 0x12ac02f86fb04ce 0x15c44f8005011e 0xf601e800300c2)) (q (w 0xc01e86270a3d 0x1ac119858680bf 0x83c5bc87b70eb2 0x1434b805f034e) (w 0x11e001803d008e 0x1c8202fca8907e9 0x37440e8bc5056e 0xf4090826108d6))))) (q (q (q (q (w 0x35fc2f140618006 0x1f3c2c3802d020a 0xd7c0ad805f00c2 0x193438f862701c6) (w 0x2de402b83150d22 0xf402380df03aa 0x3fc00140478006 0x28419f83f880c3)) (q (w 0x1502047c49d0a16 0xd343aa87b30f1a 0x1ff41058c5f0042 0x5fc1fa80c1182e) (w 0x1f3c282862700f2 0xa6c0168d7e8137 0xc03086270b8a 0x1f3c04d80190f9e))) (q (q (w 0x38c1af815b011e 0x1c54348864d0e3e 0x11341878057062a 0x11c03081d50a0a) (w 0x36200cc03d0006 0xb6001801900ca 0x56c1ac86770ad9 0x1a440c180e306be)) (q (w 0x6401680570c9a 0x352030c1fd008f 0x643fb40658c5e 0x99426a8150811f) (w 0x153c2a886f509ea 0x1f743bb83c91166 0xf5421582591006 0x82c068850d0ffa)))) (q (q (q (w 0x1d843e088ff1a16 0x25c0328c5f011e 0x1b741878715007a 0x6402b864d013a) (w 0x18401680470006 0x14641258b2480cb 0x254c69183090b22 0x6d440187fd0fba)) (q (w 0x1c1413e87cf0f82 0x16c2854097865e 0x161c04880d1033e 0xeb4173862d020a) (w 0x16e1ca815d012e 0xa6c3b080d101ad 0x82c420806300d6 0x23c02d87c111fe))) (q (q (w 0xf4023806100ca 0x14940018057113e 0x3444c24047805a 0x94c0ad805e80b7) (w 0x193434880e306be 0x2d40fe405f80ae 0x4d2030c019008e 0x18c035815b0cda)) (q (w 0x1d843e085dd0646 0x177a032c8030fba 0xd32048c117115e 0x21042a0806314d6) (w 0xb9c18c820b0b72 0x161c0ad81050c5a 0x16c66c8091072a 0x1845bc808f00be)))))) (q (q (q (q (q (w 0x227c01e804715d6 0xb4001801900ae 0x56c0bf8c16805b 0x19341af825301c6) (w 0x60c10380570d22 0xc0168019007a 0x14e029823e808f 0x101c047804703f9)) (q (w 0x17e001802d0186 0xc6417383c90c59 0x15c44f88410416 0xacc104829b00c6) (w 0x30c01e85c500f2 0x23c02f8003005a 0xf7c2ee87dc80c3 0x1f043b080630ffa))) (q (q (w 0x27436280c10536 0x82c167805280f3 0x12fc1738319062e 0x1e40da8587020a) (w 0x11c1048057113e 0x30c02f808f00c2 0xf60168003007a 0x15642f5810d02b1)) (q (w 0x15c3488054808f 0xf40ce8e71008e 0x18c401680030032 0x56c1058df28007) (w 0x15c34889270b4a 0x2a64016c2af0033 0xbac2a48832807b 0x40423780d304b2)))) (q (q (q (w 0x119c1a38008808f 0x16a440a847b0f9e 0x110a029c7fd0562 0x1cb410f821b05d2) (w 0xac418788ad0c26 0x17e00187ae80ab 0x2a64158801900a5 0x1f9c142866500be)) (q (w 0x1864db87fc80a7 0x1fc2029c05f00a6 0x1ff43f387c1091a 0x14c18786e50e2a) (w 0x52c02f40538ade 0x200c3f3805300f3 0x15ac2c185bc80a7 0xd04014817304b6))) (q (q (w 0xa4c06e833b1722 0x204456a8df302b6 0x15c309820b0d22 0xac40298003115a) (w 0x1942047ca9900be 0x119c4758c5d08f6 0x24082810f022a 0x2a6449082f10676)) (q (w 0x1bcc28d894e8123 0xf4432289270656 0x84434886f705d2 0x184c1fd807f041a) (w 0x1d844568057062a 0xac43f8852102ca 0x17c029856f011e 0xf743468990811f))))) (q (q (q (q (w 0xc3c35082850936 0x75404bc0570d22 0x23c02985a10f82 0x3a44e5405380be) (w 0x20fc14988450f9e 0x1fc43b0862502ca 0x84434888110f82 0x22b402b8613041a)) (q (w 0xac400180530a42 0x14e3f3808f00be 0xb7409880630af1 0x26e170808f820a) (w 0x211414980dd01d2 0x84402b869102ca 0x14a050c2b10396 0x14e40187e700f2))) (q (q (w 0x37407482110135 0x1a4414981cb051e 0x1f400c407980ae 0x88467f876100aa) (w 0x1ff402f82b1115a 0x2a60e781b88137 0x27dc1d580931319 0xba43f8821d0446)) (q (w 0xb9c40881d104f2 0xac445686130416 0x26c2d084e700be 0x14c14280030cca) (w 0x24c4db805e8127 0x20445cc87608137 0x148445686130416 0x1ff402f80b58562)))) (q (q (q (w 0x14c00180930136 0xfdc54c83608127 0x296c33a8d048137 0x208205fc3f70a1a) (w 0xbf419989ab0916 0x30604e86d10562 0x1c543c28cff053d 0xc3c42183d50416)) (q (w 0x4dc01387c3070a 0x14c1428a99024e 0x9ba061c05f0126 0x17c04986970182) (w 0x1fc4061830f0e5a 0x1a4421b83b68183 0x13fc04e86d100ae 0x26c34b809d0da2))) (q (q (w 0x63c4fb40c38562 0x4f43ac876f1b9e 0x30402f80c3028e 0x282029c0530126) (w 0x374047839d05b6 0x15c348828f0526 0x14c049869702ca 0x200c3f8805f0562)) (q (w 0x23e3fc87a080a7 0x249c174815d1b95 0x2546ab825505d6 0x9642c681228127) (w 0x13642d783030356 0x3740998137020a 0x28634883d5178a 0x5ac16f80a904b1)))))))) (q (q (q (q (q (q (q (w 0xc0415682a90202 0x19341ea856f0142 0x3431d40a184aa 0x59425786db052a) (w 0xb7c0d68dcb0c7e 0xc0415682a902d6 0x95434b82170126 0x2a6401687ae801b)) (q (w 0x1f43b0402d8006 0x662d280190442 0x27ac6268441008e 0x1fc43fe87c107b6) (w 0x193401687af0fce 0xc3c02b86e50e2a 0x251a023c56f0006 0x1ff4049c30f0d42))) (q (q (w 0x11c054c0030f5e 0x170c082864e808f 0x52c3f340c19532 0x11c068c05f0187) (w 0x1a8400687fc808f 0x15c3268691061e 0x9da006c3150e3e 0x18fc31d86f3083e)) (q (w 0xabc00c40d58c8a 0x1e1200cc05f0ffa 0x2862e28dc70142 0x1364082855d1101) (w 0x28406bc0031022 0x6418780570e2a 0x11e023805300be 0x59407e40a18152)))) (q (q (q (w 0x15c34880030f4a 0x28400680470142 0x14c300856f008e 0xff4440400d83aa) (w 0x5941578926808f 0x28602b86910fe2 0x3660ea805f007a 0xe44043812f07a5)) (q (w 0xe2422e85c0810f 0x1e0a06fc59707de 0xd5c36982af01ca 0x3e63d780e38fce) (w 0x2bfc004823d0651 0x137207ec2f1093e 0x1eba07fc84d031e 0x36407f80a18142))) (q (q (w 0x7540018285001a 0x1f0c53e838a81b3 0x3fc07e835081ff 0x189c37d83a918b2) (w 0x25a41fb8285010e 0x36402980df133a 0x622043c1d5001a 0xc05040d9800a)) (q (w 0x21e0ea80870143 0x37e3d1855b1aa5 0x249c17581610c89 0xf5c157868f0572) (w 0x15c348830f0d42 0x1f9c3f880fd8fba 0xc31387c10f5e 0x1406f40ff810e))))) (q (q (q (q (w 0xabc3a340df8d2e 0x1a4436880df0296 0xa140018057013a 0x75404380ff0d2e) (w 0x37e408868e810f 0x225c40883c909b1 0x21c029800312de 0x1692006c1d5001a)) (q (w 0x18bc31440538442 0x139430940878d0e 0x1ebc043881101ff 0xc243e7410d8006) (w 0x48e3d68255022f 0xbac174818b0521 0x1a4430985a5124e 0xe8a093c25500ae))) (q (q (w 0xac415682a90202 0x1a84326871f024e 0x9541878057062a 0x34292856f0246) (w 0x74a086c10d0006 0xc1c06e8ab10cfe 0x4a631782550562 0x374558867f1721)) (q (w 0x202400b810a8263 0x1bc40988007052a 0x1f6c20d8e210a2e 0x14942b786270252) (w 0x1c7c02b86910d2e 0x220200bc255062a 0xac418380dd076a 0x48c00b871304aa)))) (q (q (q (w 0x4340028003001a 0xed46d3855c802f 0x2f2085c0051102 0xc5415682a905d6) (w 0x2f63fd86491372 0x2f402f8061002d 0x14942b7825500be 0xc22030c017001a)) (q (w 0x1a5c00187ad04aa 0x7c42d540bd80c2 0x41422a85af0606 0x37407389270266) (w 0x1a5c02b83070d22 0x107c2e840e784aa 0x19a40b185170c82 0x2ac40a8863f052a))) (q (q (w 0xb7c0b58105035a 0x1a44326871f08aa 0xc5418082ad0552 0x2f412a80e700ae) (w 0x14942b780610d2e 0x19e2030c017001a 0x1f3c6508251044e 0x20443f38761107e)) (q (w 0x22b4400895b041a 0x168400b85250562 0x34187872d0d42 0x17c03088030006) (w 0x200c00180b4817b 0x17c0308017017a 0x3a40b1829480c3 0x2f60d680d4816b)))))) (q (q (q (q (q (w 0x17c06ac2af01cd 0x133200bc061002e 0x5c0ea40619776 0x3a610b8262802f) (w 0x3400180210f41 0x104463b861e821b 0x17342e882a70bd2 0x1a442898255178a)) (q (w 0x48e18a871f00ae 0x22094c1150675 0x4ee32981318556 0xb409d80c10219) (w 0x30618a871f001a 0x198c03a85390b15 0x1d609784570722 0x20943e786270181))) (q (q (w 0x342cf8075002e 0x354409140c18006 0x144c2e8841115fe 0x43618a871f04aa) (w 0x4343e7841b0fb9 0x1c7c00685130ba2 0x43600b8255062a 0x11cc153823d0bc9)) (q (w 0xf0c34e81270652 0x48e2928aff0f5e 0x13e1c9804f00c1 0x56c0ff892f0529) (w 0x157412385f3182e 0x162c0d585af020a 0x4342a18123009e 0xa1400180570d22)))) (q (q (q (w 0x9542cf800d002e 0x35fa030c0c10c4e 0x16bc082813503fe 0xa14027858b0356) (w 0x13c01084ac809f 0x3400183150e3e 0x1a5c002859f0c4e 0x4c2010c0c100c2)) (q (w 0xc54c880700ea 0x841c48693064e 0xb0c3fe4021801a 0x49c32681010fce) (w 0x1ebc18780570f82 0x34292856f0006 0x1e8a027c0170c02 0x1b440618061811e))) (q (q (w 0x840278697013a 0x1d4a010c6270006 0x19244dc81c90552 0x1ebc03ac2550ffa) (w 0xc3c18a86a10e3e 0xc30085250ade 0x2f2047c017001a 0xaa415682df02d6)) (q (w 0x2d43d780e70602 0xc54348864d0e3e 0x2d612a869700ae 0x15bc00180bd811e) (w 0x82060c00d0a4a 0x14942b78003017a 0x1b440304021801a 0x189c001809d007a))))) (q (q (q (q (w 0x8400b88310f9e 0xc1b7884d001a 0x2f600b8021001a 0x65423984ed1241) (w 0x1d82080c27b0b0a 0x1954157820b029a 0x40423d8aff075e 0x38c3e741018fce)) (q (w 0x2f43d782550202 0x3400b86270042 0x95407c40bd8006 0x189c00188310f9e) (w 0x3400b802101c7 0x25fc10681a08043 0x1ebc3f387c10fba 0x8405e86270006))) (q (q (w 0x14942b780b48043 0x3400180bd0042 0xb6060802c8043 0x2f6006801701c6) (w 0x13e05e808f009d 0x8ec5ff812d05a1 0x2f40278b37168a 0x3400b82850006)) (q (w 0x714010815302ae 0x26e43fe40218c4e 0x13e37d88110f5e 0x198c1528bb511a9) (w 0x1bec4ce81190a16 0x2d434082ab0b86 0x14942b78003005a 0x3400b80210c4e)))) (q (q (q (w 0x5c00684a7050a 0xabc093402d8042 0x1a8438f8074811f 0x17c047830f062a) (w 0x3430085250ade 0x235455d4075802e 0x3405ec559175a 0x1d60108075002e)) (q (w 0x1b2c003c105000d 0xd9c6538b9301ca 0x42c34b8dc70b8a 0x17c0168075050a) (w 0x2d400b80210c4e 0x34292856f0006 0x5c01080bd00ea 0x1574426400d801a))) (q (q (w 0x3600681d4802f 0x86006828500dd 0x24aa016c4c90fdd 0x5a4058821b05d2) (w 0x249c5e285a50c26 0x1a840e480570d22 0x2c60db8075861e 0xc08281130111)) (q (w 0xcec6c788aa8113 0x2d60068a99135e 0x6dc23d880b00e9 0x1c1418786e51612) (w 0x17342f485d1065e 0x95418a871f0a2a 0x1ff43fb87f10f82 0x1a4405a87af0406))))))) (q (q (q (q (w 0xc12a808900ae 0x36a05ec7e7001a 0x2404207812b0f92 0x3ec02880451be6) (w 0x264c0c3815b01da 0x157406e8027052a 0x41417388110676 0x6ac48585af05be)) (q (w 0xa140018a990bb6 0x3402b864d0d22 0x1f02013c0bd04aa 0x9c3d787f101fa) (w 0x9e3f38003017a 0x4dc09a80dd000d 0x1f461184d6800f 0xb1c2f3800700c6))) (q (q (w 0xc5438f809d0d8a 0x5a022c255000a 0x9c03780450112 0x5e00682850006) (w 0x15c34880890169 0x1394058402784aa 0x174419787050f82 0x95418a871f0a2a)) (q (w 0x6dc1578074808b 0x174419787050f82 0x95418a871f0a2a 0x9c3d787f70fe2) (w 0x9e3fe800d0006 0x1d2028c49d06c5 0x179c69581b70cba 0x10442f480510f9e)))) (q (q (q (w 0x1c7c28a85d10b9a 0x9541978705062a 0xa14022802c80a3 0xb402887f0805b) (w 0x843d787f7002e 0x1ff40068003004e 0x2ec1ef87b0802f 0x1c031807d09ae)) (q (w 0x22455840278bce 0x1d82016c4e5178a 0x1ff43f887c102ee 0x224003855d00c6) (w 0x5c34b80210f5e 0x9c1c040458006 0x95401087af008a 0xc00b80050d2e))) (w 0x1c7c04e86c5050a 0xbc00d062a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877773149089082458118),(1,193),(2,1761313),(3,639574373367734305),(6,1925175),(8,60154828196664102148691859338242113574),(10,284757040223115862520848039968),(11,1080990362124083246),(12,1080927136178880544),(13,13423141001),(14,576949579437758370963937960078),(15,129204898291758),(17,105563586428961),(21,10403012654),(22,11438098338811751178295),(23,1058466322915647630),(24,8264789916149141086255),(25,7674746334312771190918),(27,471006293541859169428238257925715126272006),(28,6125438744705404038538038238920710),(30,7637469996210721243168),(31,132503030833198),(35,8302016731697987985441),(36,127005874454574),(39,75264487721589775207358496),(41,508942495779127313),(42,36574212409955275172667424),(43,432),(44,74961887327301044096393280),(45,8892344073305359761522),(46,1035946124077326450),(47,64),(48,846818694760743697758361747511),(50,454668754821827456215201197292833712242743),(51,98968060182643),(52,9187564043225643221106),(54,1751943688910684175),(56,1117015866782564441),(59,792727004046802990),(60,255041944627711931163670339622),(61,8522940745992001486887),(62,9731956782),(64,8523328073703642333216),(65,9597706286),(67,14429691950),(68,120406926057527),(70,1053956124540198958),(71,4243210539853007929376),(72,4543792128001869868367482735411232),(73,508942495712141344),(74,11806425149670160793647),(75,337597328823909255504498649310871045914656),(76,11142315350214073131025),(77,132506252337198),(78,428),(79,36271648864101102483046444),(80,126451555164207),(84,131945086705696),(85,132502560841774),(89,777460801270943853281802534952),(91,9262120979),(92,8117522258919379148940),(95,74962293205222908206112924),(97,15032918049),(100,9150449799521846689814),(102,70730646931578211273465906),(103,4649870083188351113623204548976740013044744198),(104,1835041),(105,62129386946608),(106,517949694966882337),(107,5755902100692346978337),(108,9187564045425270448161),(111,864776894724628512),(115,4243043901718992904225),(116,13577312604388730609711),(119,8486470661088258187311),(121,9187514494833447551090),(123,7932924188501302198318),(125,7933036814229268684846),(127,1116928445742768160),(129,554661822731906875862484115488),(131,1085496714423746606),(139,117655864795186),(142,6937198172229634782358807857717270),(143,47189460052425859396275059923991371802),(144,132506252402845),(146,136905640812658),(147,34760380742476391317356576),(148,986402127915147310),(151,129204093018158),(162,436899197003243549),(175,31131758528153741401669642),(182,10847144921538958262311),(183,6125540256393235927987932551790632),(184,117654254387232),(186,74961665921284479885369376),(187,4169428079254035374094),(189,616566985868164851538708660368),(190,127005875298350),(192,1585320400987488288),(193,15705333875),(194,1035920284480225327),(198,50180425807610790001522565350305423402),(199,132503030603822),(205,8855085709464812511264),(209,517963990832963606),(210,1693489814367027316),(212,15637487750),(216,1414189110893363245),(219,1630361895557521419),(221,132502762119214),(222,981890282352541723),(223,15703859243),(224,7084346956007787855919),(225,16443531378),(228,11806425149669825126432),(229,35738154893360),(234,1925234),(236,1117019163707097185),(238,75264524655616365983866994),(239,8634085085592380891150),(242,1053947870216314923),(243,91282754682830183748460558),(244,616566985831266862540575596744),(247,3288653839),(249,1585320401323098144),(252,91282754871937933362118670),(253,1693419988130136120),(254,1794162),(256,4868332967001364479728781003063310),(265,1035947771532460059),(276,569520125960471728564357226575),(277,118211795902578),(279,1121528812326428718),(282,41377110001512969878821585265108074542),(283,72544035661049635005096023),(284,117112149532786),(289,911181902666588675438723858479),(290,7084382987553854324783),(302,111234531356220838533414989),(303,100617327632498),(308,968387731620257906),(310,136352328237113),(312,8892389116449130209487),(313,1080943081916399648),(319,136905641074802),(321,1441187618913452064),(335,1657386792259289136),(338,129203757473838),(348,175926222954528),(349,911160443089524823706361634873),(350,35737282355232),(356,74962256262181963698995232),(361,69519986811792372689428527),(364,1121523865061326963),(370,6774938895399978805198602399047727),(375,103368729011731642826022991),(377,69519986811792373293408303),(379,8486322025807008301102),(380,4746653366473757432139193024839814),(381,53332488683552),(387,30790016974870),(389,9187564043225643262066),(390,1441187618913386528),(391,413),(393,8043748798918967836787),(394,420),(398,19109802627395240610011181250073182240),(400,747785607533317614725862613039),(401,1396182410777255974),(402,1121523865061236851),(406,124527033810838601637306400),(407,416),(408,6936839127603273488371326264623110),(410,846820508149126327687409426454),(411,424),(417,1121523315238314134),(420,1121528813869211697),(421,846820508149536170096974290966),(426,8486470661086043594886),(429,1040445321497026649),(430,68457675951880885720917222853313921056),(434,1121528813870252208),(435,136903225057395),(436,101167351881842),(437,3355787290),(438,8892384607351407771849),(439,9187564043225038725166),(440,1080969473349263407),(443,132503232192558),(446,9187564043225978830963),(447,9187564044321865908271),(454,8486322022506594091054),(455,12322888959833724805134),(460,200666509836360),(461,1504253408134668358),(462,2398288421857022713882),(466,15200626076826045120544),(467,127005875036275),(471,1121528813870227632),(473,1040432130646196270),(474,10067517486),(476,72544035606949261717733408),(478,1504246261309063238),(479,1504246261309063182),(483,4243215057748501389391),(485,579425459663930110096673128494),(486,132505044328562),(492,4464548958986394001425),(498,8855419025867768717344),(504,544997683828957216),(511,1040432129304018990),(512,1085494518890602715),(513,1040449723772100654),(514,824250001341431923),(515,136904298946705),(518,8855450586256848289936),(521,53332220182560),(524,240188478504319548031469191208),(526,931027632500442595834974445600),(528,828762948562632750),(530,12766200861180407545948),(531,14698537006),(532,517972787932479526),(534,34759827421229969580310534),(538,35737349390365),(539,1117005963258945614),(540,53332488618016),(542,7342529416892083051267021028696104),(548,8486331036855090610223),(549,9039733359064497897587),(551,1085495068377948360),(552,13892821131),(554,4026941466),(556,13577312602188029632529),(557,69520023853918001791131695),(559,58827899027503),(560,1540279456911474710),(564,79169199677487),(566,69823804979456082200281203),(567,35738154827808),(570,864776894724636704),(575,119303521828896),(579,12986944724889436946449),(580,26391433527334),(583,224306882355276),(586,74960484874791402808541216),(587,864792843750219808),(588,11806208971939372072977),(591,1121528812796452979),(595,9187564045425673248975),(596,616566985868115293249096302707),(601,126456119320623),(603,69822255308798567058923566),(604,9150666051479267893455),(605,819721656997380128),(606,74962256181057244203851808),(608,11806208971389213605905),(613,10335903790),(621,3431499767861029175324),(623,1085468126852767790),(626,136343804387383),(628,508963937799495697),(629,871582331471090706600543387680),(631,104580127104908852632109134),(632,1121523862846480534),(633,963849491604693024),(635,981870486714064929),(636,824241204241522734),(638,1540340479873966102),(640,12987016787981905428497),(641,66527433523256),(643,3992146486540372919011632597605048428452962350),(644,9187564045424129581225),(648,7342529416892083051269769807724576),(654,1121496923871535150),(656,292764765259038737),(657,70730646814484068185931814),(662,1035925232282550319),(664,846820507706404471567714803734),(665,1117024664419754081),(666,8855085709465080946720),(667,118209782366265),(669,8861368480017154367587516817257661051833401212954),(670,75264524655623515695136815),(677,36573880323514957748928556),(678,1058472370632253579),(682,7084346955458032042031),(683,503677388429974213412066372579163946541100),(685,8486466157489234174016),(686,10335952942),(687,950360137830416499),(688,569518312461471699435135221875),(690,1040455771018829939),(691,8523219982912391184416),(692,1035937326977835055),(694,9150666051479267508390),(697,9187564045424532250829),(698,1121514516997644435),(700,463901001343385614),(702,103372308143959300899389462),(704,132505111232683),(706,9187564043225643245683),(714,100616455118963),(716,517964540790104090),(717,8486430116044812189743),(718,132506252353552),(722,35737886392352),(723,1072111387911702669827462397966),(728,1441187618644819997),(729,463919145969901590),(730,58830449360938),(733,3948067152569081397327),(735,69521130482871455388450832),(737,13892796462),(738,136904298438801),(739,91280983579209279060885518),(740,9187564043225978699891),(745,70730646652354481600380956),(746,5050916749138885196864423306862706),(748,9187564043225575850098),(750,12322906976431257542670),(752,886401642377635721902182555727),(759,1058459724167700526),(763,63779392602162),(764,94909310897845370985267247),(765,14429905038),(766,108203325485551235583762470),(770,36574175444396339576037408),(771,1035945575932190859),(772,123154966519841),(774,927847086824210493),(775,50032141484061),(776,508942496047562769),(777,35738154893344),(778,13577312604387052888081),(785,58827227914266),(789,1053933582068826158),(790,58827899002906),(791,10537230382),(793,11806461178465904492561),(794,35737282256913),(796,1639370192847233067),(797,213856219643910),(798,8486466158039661658246),(799,213308745809960),(801,224851335921670),(802,224853617901608),(803,968358592347521070),(804,508942495779250208),(805,124528251687765581784162336),(806,3547451),(811,9187564043226247209074),(812,986407080079573106),(815,3514653),(816,1040432129102463022),(819,1121528814205984817),(821,86321730248750),(822,1053933582672838702),(823,3186983),(824,9187564043223428407342),(825,911194596387658596399815712833),(829,1121528812863414441),(830,747788327911663241658595860570),(833,118209782169742),(834,12282126478),(836,8265073695707928616993),(840,3547447),(842,968374534259236910),(843,704545),(847,136349911293980),(850,517973337956999210),(852,3547457),(854,72542633429230124790194208),(857,34155733450810477121011761),(858,224306009833544),(860,7261682063566002567025611843829807),(861,14698127502),(864,119303521927200),(865,3481935),(866,3514703),(867,9597673518),(868,3383639),(869,8117522270465593417882),(872,3514711),(875,1121528812863561843),(876,32342123342444149682331665),(877,1396163716931960851),(878,3514715),(879,123158188490785),(883,100615851221126),(884,3514721),(891,3449191),(893,136904298848413),(894,123709018407069),(896,9799065646),(898,3416427),(899,3481963),(900,11806749408842458857489),(909,8486326530504804843567),(911,3449203),(919,14698127495),(920,13893034119),(921,1630427866859126826),(925,118209782194321),(933,1585381974309789728),(934,1540314091594899526),(948,1035945570160394329),(958,129206576603275),(960,127007553347719),(970,1008923978100318286),(975,1008885487341592592),(981,544971292194111505),(990,62126769283089),(997,8782736489773184856622380259475473),(1004,3506368),(1024,11806461178467179749408),(1026,8080651302515938771098),(1031,75264524642109967228846195),(1032,12886179901),(1036,13577312604388260847633),(1037,13577348635934797389872),(1039,3481959),(1042,1121523315238363340),(1043,9150666051479267770566),(1044,1044962122311065646),(1045,83018967040070),(1047,75264524637605818181296335),(1048,1121528813870309583),(1051,11142297321521979711530),(1054,1080969474155085885),(1055,14429692049),(1056,1360145914559586318),(1060,8486488680436113793171),(1061,132506722082992),(1062,123158188392481),(1064,72543814282072263966253088),(1067,132506252411087),(1071,79172421034033),(1072,175926222979101),(1075,3383643),(1081,3099395317540793450536),(1083,1040449725382910154),(1084,101709188136992),(1088,85771571175457),(1090,3481903),(1092,1062978720112394410),(1093,824241199207882778),(1094,114363102052491),(1097,120406926311558),(1098,14698111110),(1099,136905372737693),(1100,69823509831548701609443443),(1101,7084252347973107048480),(1102,9187523502031762809013),(1103,3547439),(1104,14161199251),(1105,97311141625888),(1114,128655142477938),(1116,11142189240628413808657),(1117,29319845722916825407553568),(1120,864771402401169472),(1123,105563519279165),(1126,123708951314577),(1127,34155733468823776454246414),(1128,1040432681274458250),(1130,1121523865396904051),(1143,1035913683047817277),(1144,136904298848457),(1145,13208413754460270542886),(1149,11806425149670160719904),(1150,3481969),(1171,1396179110161997862),(1184,118209782104209),(1188,103367400792108542871592982),(1189,132505379938511),(1190,8855486620552029077654),(1193,13355929156955451023407),(1195,1121528813870399654),(1197,96718529974000387191210001),(1198,13624287371),(1202,12282110087),(1204,1085491220020134095),(1207,136905372737755),(1208,1396207697464320022),(1212,12322888955985366491143),(1213,8486470663288824971398),(1215,53330676473904),(1216,1040449725315760270),(1219,8080642278821190549639),(1220,121510599155912),(1224,544988887132012576),(1229,132506252345520),(1230,136904298930380),(1237,1540297598853234743),(1239,14698537099),(1240,8634112159971199967296),(1242,53330676416541),(1244,508942496047685664),(1253,2029371555880986820614),(1259,132506252378321),(1260,10335953035),(1266,132506252337294),(1267,15101296841),(1269,508960090113040416),(1278,1558330689328922698),(1279,4888640139939974774716667598012592),(1281,1121520016703504534),(1283,916185041101089603360561643547),(1285,1085496168627806416),(1288,1040449725517127830),(1292,828762946549137454),(1294,33853797224876791600390188),(1298,96768432914478),(1299,1053942371987087403),(1300,53332488683585),(1301,8486466158589753508040),(1308,13208413754460270772294),(1310,100615851229329),(1311,116010826260627),(1313,1121523315976364201),(1326,12282208401),(1329,1121528814205984976),(1339,596758433233301074223644999712),(1345,9187564044875917402320),(1346,100615380738099),(1353,8486466158589753491595),(1354,11142315362309238030383),(1355,1540284404713799735),(1356,13892706350),(1358,1842034374364004401),(1360,12282085511),(1371,104580053358461655569883162),(1373,136905372737756),(1377,4132561606655254822952),(1388,14698340497),(1392,101167351947411),(1393,132506252443860),(1397,1085496168560730313),(1400,972895731307700371),(1406,9187564032779745624237),(1407,136903762043084),(1414,277330306866150151540777033775),(1421,1085496168560664777),(1424,12323366350190788861966),(1425,544757697290793402271590924428),(1427,13892796561),(1431,8486479672687237652682),(1435,1121528813870252205),(1437,1085496168627699915),(1441,9187564044874642219212),(1444,100615851163782),(1452,120408805294214),(1454,114363102445713),(1463,12618090910408166268998),(1464,1085491219147604039),(1472,1121528813870399686),(1480,10537361542),(1481,123709890822301),(1482,1639371844329545772),(1489,846816881224440323224990384150),(1499,9187564043226247192749),(1508,12765664862997775466522),(1520,12282159242),(1522,101167352037514),(1526,12349530259),(1529,91282754871981364071415822),(1534,10537255051),(1535,1008923428546789520),(1553,1080987069696835665),(1565,1013422628717961364),(1571,75264118786712700137881800),(1572,9799082127),(1574,12987016787981905813536),(1580,121510666248348),(1582,123159933321309),(1583,123709689503900),(1585,15100256345),(1587,123709286916241),(1594,1085497259615461425),(1597,1085491220020134100),(1603,11142342363015744405542),(1604,10067525766),(1605,1630362445917470767),(1608,1837532977048485940),(1616,136354475982937),(1619,1080981022584717456),(1621,963883576465236046),(1639,113259362132049),(1641,120408805351558),(1643,13208337187767973437478),(1644,1117016417009008840),(1650,126457662332999),(1655,12282208403),(1657,8043645193034236928064),(1663,136354877808745),(1668,1121530463808970936),(1677,131954280636463),(1679,100615649910926),(1684,12322933991431280402446),(1688,113811735593098),(1690,12618117945200271351830),(1691,136903225057464),(1699,15705260147),(1709,1121523865665241272),(1710,1085495067438088337),(1718,113813212414094),(1727,8523413693231168536719),(1728,10537279627),(1735,1396207703839662130),(1752,1085481321462112361),(1757,1360184403841900582),(1763,136904298856605),(1765,7504788693721075031186426613301288),(1767,132506252443793),(1772,1228815),(1785,96768164479022),(1790,1121528813870096557),(1794,7600923328665922953231),(1795,8265136755452319170704),(1800,1121528813870317752),(1806,113643491624268673533354039),(1814,98967926169768),(1817,1117021358501781547),(1819,91282533384915406173888526),(1827,16643792985),(1829,14362091609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae454a85a31915 0x1e943d487a71362 0xbfc4934021850a 0x95422f8165152a) (w 0x227c0018020804f 0x1c1418a86f700ae 0x8600b800d065e 0x1fdc013c0270fe1)) (q (w 0x1a4400b8021008b 0x5e0068057113e 0x2132010c525011d 0x23c3d7405180fa) (w 0x182037c5250006 0x14400381350112 0x27436886970006 0x4cc6c78d7e800f))) (q (q (w 0x351c0448427026a 0x1400b818304aa 0x6400680570d22 0x17c06a80a9002f) (w 0x35b44124017802e 0x25c43364019868a 0x15c41df406181ba 0x22e430a806b07be)) (q (w 0xe7c223854a80eb 0x200c67f80548113 0x4d202ac7fd002e 0xc028813700c2) (w 0x124c439408f801a 0x1104268821b0572 0xf5421c841312fe 0x2440fe80fb0fba)))) (q (q (q (w 0x1ff40e48017050a 0x24618786a100be 0x2a5c0c0843b0d65 0x25fc7258a290572) (w 0x1a8402f80910f9e 0x274368830f0dca 0x217c4bf40918ffa 0x5c0fe83e5107e)) (q (w 0x2443e087fd00be 0x2443e089eb1c96 0x25fa048c7e70ffa 0x1ff4048805f042e) (w 0x26aa048c0d10fce 0x9b4191848b00f6 0x26ac337816c80f7 0x7243e7863f0646))) (q (q (w 0x20443fe8803010e 0x1a4436882e905d6 0x15c04e86130d42 0x139402a8525061e) (w 0x1d8202ac05f0006 0x1ff42e282af00a6 0x17c048800301be 0x1ff402f809300aa)) (q (w 0x1fdc03a876080a7 0x1d6c0a0877080ab 0x157403e806080eb 0x3402b8691076a) (w 0x2460a3876080c3 0x24402f82af00c1 0xdaa029c05300be 0x272c31d8307015e))))) (q (q (q (q (w 0x1bcc28c85b50076 0x3c0ae86450c7e 0x6fc54a8841190e 0x2543fb82e905d6) (w 0xc3c3508017042e 0x14c0068057113e 0x1ff402f82af00be 0xfec00e8b5c802f)) (q (w 0x20da00ec07f1aba 0x169201dc1af041a 0x155a029c4130692 0x193428a843d0362) (w 0xcbc38286f700ae 0xab418a871f04aa 0x6d40b2801080c3 0x1bdc3d387a51362))) (q (q (w 0x4618a832f0e0a 0x200c04b803d0f81 0x5c2d087af0fce 0x9c3d7403d8006) (w 0x227c00187f7007a 0xf600680570d22 0x49a030c0610fe1 0x18419787050a22)) (q (w 0x168402f87f700c3 0xf4300800d002e 0xf40228010807b 0xc02b889f0d22) (w 0x4201ec007001a 0x227c348803d004e 0x343fb800300ae 0x200c09081168023)))) (q (q (q (w 0x5c00180ff1022 0x1804030402784aa 0x342d087f7004e 0x9e02f80170022) (w 0x15c348802d1a8d 0x35a016c05f001a 0x17c0088017112e 0x46050802d004e)) (q (w 0xbda013c03f15f9 0x7f2016c22f0b02 0x22417d403d8022 0x391c0d285031322) (w 0xac440082eb05d2 0xa143f387f11006 0x17c187872d0d42 0x19142608760807f))) (q (q (w 0x1344725848f107e 0xb41ea84390826 0xbac40882e90416 0xa1400182830b4a) (w 0x1f9c02f830f0d42 0x4401f81fd0fba 0xb602f82af002e 0xf5420480650f9d)) (q (w 0x20444cd81fd0242 0x200c25d88010416 0x1a8400882850006 0x1b1402b8691061e) (w 0x3404d87f7013a 0x4600b802d00be 0xc008889701bd 0x46016805f002e)))))) (q (q (q (q (q (w 0x2e52016c1bd0c59 0x254c2dd806d0e16 0x743e787c10db6 0x1f743078777107e) (w 0x82c10a8761007a 0x2a540b2803b0af2 0x16843fb81bf0fe2 0x1c1402b8691113e)) (q (w 0x17c008800d065e 0xabc0474011802e 0xb8c0d5838c803b 0xc04082866d004a) (w 0x1440478135026e 0x193434882850006 0x17c008800d00ae 0xc0c1828078804b))) (q (q (w 0x1a5c3f88a9502ca 0x1fdc02f80250077 0x440068057113e 0x10240c7899a804b) (w 0x17c01fc091007b 0x9600b8011004a 0x15c44f803b0fed 0x94008800d00be)) (q (w 0x264450e85028023 0x12ec17582e91c8e 0x1f9c40182b11002 0x4429285a1050a) (w 0x17c00b830f0d42 0x1bf41ea8064804b 0x200402d88110f9e 0x1a44401809b007a)))) (q (q (q (w 0x1fdc04e86c500ae 0x2bac001830f0d42 0x5c01281fd001a 0x86008805f0042) (w 0x20443b084090df9 0x2bac401880112b6 0xc010805f004a 0x5c18786a10022)) (q (w 0x1ec3d64021801a 0x1a440018011050a 0x1a5c04e86d100ae 0xfc00e40258042) (w 0x15c01080250d22 0x64c244401d802e 0xee15a815d0a06 0x2c34322831f1921))) (q (q (w 0x117c0e5824b041a 0x154c18f85f0807f 0xba432287030e52 0x7ec01d803f05d6) (w 0x1cb43f38ca11c3a 0x39c0da82b1061e 0x4429285a10562 0x7434b8005002e)) (q (w 0x8400687f7004a 0x16744cd403b9006 0x24201fc20b042a 0x72c40886fd0812) (w 0x3401d8aeb007e 0xc01282b10042 0x200c00b8011003a 0x861b78234803b))))) (q (q (q (q (w 0x1e003806f0021 0x82c02985d91c95 0x4400b85a50fce 0x96003805f003a) (w 0x4941948377075d 0x38446848b1b04fe 0x740068025054e 0x960038011002e)) (q (w 0x9400280210c11 0x441428003000e 0x1e02f801d002e 0x126410585d50ec1) (w 0x1a8429e81830b4a 0x2b0c6454021861e 0x82c23787f705d6 0x9fc1948397075e))) (q (q (w 0xab47088d091636 0x1c1401082a70552 0x17c2d08003065e 0x1c29e81830a26) (w 0x741428011002e 0x1e02f80c3001a 0x2aec54185c90cad 0x3400e800715d6)) (q (w 0x1d6a003c0170022 0x1c3cd400d828e 0x17bc54c81368023 0x19b42e140178022) (w 0x1b745038bc8803b 0x1c1418a871f013a 0x17ea010c41b065e 0x4a400440259532)))) (q (q (q (w 0x132a01dc9af17c2 0x75401283cb0c0e 0x12da012c7310076 0x37cc0978e2d058a) (w 0xfe0be851d0766 0x5f40ea8a990039 0x2bfc5788328803b 0xec6a34045893e)) (q (w 0x5e0088017011a 0x1e6c00e8011004a 0xb4a00bc017000e 0x3d4341871b018a) (w 0xdd44fe8d1e803b 0x153431e841b0012 0x189c3d0801d0f9e 0x173a012c003002e))) (q (q (w 0x17b412786b5082e 0x6cc0d6815f0c86 0x59c0fa83e307d2 0xdc43a78243015a) (w 0x18c03f88c10b8e 0x1eb43d08731004a 0xeec00187a90f4a 0x1c5404e86dd0c4e)) (q (w 0x1c7c02b889f061e 0x9600b8011062a 0x742a686850011 0x4455080170022) (w 0x6cc056815e8077 0x73416087ef0012 0x14d40fb81f504d6 0x1fc04283710336))))))) (q (q (q (q (q (q (w 0x9401d80630116 0x5c0018057113e 0x3ac12f871a804b 0x9601281d48077) (w 0x142a684b31a61 0x9600b8011004a 0x4d2028c2c10c91 0xc0f240539722)) (q (w 0x414124862280b7 0x3d434180618e36 0x186030813880cb 0xcc42c7837b0aed) (w 0xd44d7848b0f42 0x3ac06480090672 0x1943e7806101ba 0x1eb43d287a70f52))) (q (q (w 0x274368802500b6 0x5c001832f0e0a 0x1fc0f3406d8022 0x2a84036406f80c6) (w 0x1e9c02b889f00de 0x4401280170006 0x1b402887fc80db 0x2332028c803002e)) (q (w 0x34004807992ba 0x1d2006c13701d6 0x3403f80851692 0x36043b6400d8fc2) (w 0x2f8203ac84d0012 0x1d4029888100f2 0x3ac082862d05da 0x14cc0068137026a)))) (q (q (q (w 0x144001801700da 0x3403780250022 0x14402b889f0a66 0xc00b80250022) (w 0x96008873100da 0x4240a2811f03e5 0xbb44da85b109a6 0x1a8404e86e90cbe)) (q (w 0x7643f34051861e 0x14e01289e50022 0x42036c2150b4d 0x3ac2d3407583b2) (w 0x1e63ab8009042a 0x1ee090864b0f9d 0x22640882c10c25 0x1e400183f700f6))) (q (q (w 0x18c03f808500ea 0x17c02b830f00a6 0x200c00b8011004a 0xc601881de80a7) (w 0x38cc3af821503e9 0x1e63d5876080eb 0x14e008873100a5 0x1640048cef017d)) (q (w 0x16639880050a9a 0x1cc400480eb0d11 0x279403f809080f7 0xc2a6805900f6) (w 0x14c3cd8005004a 0x181c09a4059800e 0xdb44c4408b810a 0xfdc42b850d165e))))) (q (q (q (q (w 0x1e6c02c808b00f6 0xc0128053000a 0xe8431c4025800e 0x173430180e901a6) (w 0xb6c37987110a2e 0x227c38f816f0c8a 0xba417582bf0e2a 0x19241878057062a)) (q (w 0x632029c2171372 0x26e4324889f05d2 0x1cca02cc21700ae 0xd1443b832106ea) (w 0xe7c20c407b836a 0x2040d682e9057e 0x26e432483f10c0a 0x1494313878f00b2))) (q (q (w 0x5c00380030f16 0x1c3cb87990f22 0xbc679408b804a 0x104c03f8a5d07aa) (w 0x2741ad86e909d6 0x9400187a30102 0x14c3fe402f8116 0x5c003856f0117)) (q (w 0xbe01780250a4a 0xb6c046c2bd1b95 0x16417482eb0e3e 0x1eb43fd89b9062a) (w 0x5c0038003005e 0x940ea856f0a4a 0x28444508898805f 0x23e313802501ea)))) (q (q (q (w 0xf541fd83d90ec1 0x1df45a44093802e 0x1f7418e8c5d0126 0xe9c2b785250776) (w 0xd6c04787cf0c4e 0xbc008805f004a 0xbe0ea88030fce 0x227c031807f17e5)) (q (w 0x15c0ad88951a3e 0xe9c00b856d0012 0x26bc01281830aca 0x1fc23485a6811f) (w 0x3ac08a8d1f00c6 0x5c02f80570012 0x26bc0088025074e 0x227c00a867c8127))) (q (q (w 0x12e42b680570f9e 0x60c2b285250776 0xd6c0498011005e 0xf5403d4095804a) (w 0x104c3e7889f0e0a 0x1e8400a8057065e 0x5c1dd80030f4e 0x25204bc35b0a4a)) (q (w 0x1aa40498097083a 0x104c1ea802f00ae 0x941ad830f0e5a 0x18c34187ce812b) (w 0x2c9c0388075002a 0x15c3ba889f1722 0x2543d687db00a2 0x5c1dd80030126)))))) (q (q (q (q (q (w 0x941d3802f0a4a 0x82c6d840758022 0x14842d285030eae 0x1643f180710582) (w 0x1f943f087a3036a 0x5c003800300ea 0x7f4012802f0a4a 0x1d60da805880e3)) (q (w 0x22341e880dd09f9 0x1ec3e78b49010a 0x1c1462e83d50f02 0x20420986d1113e) (w 0x1fdc04e8057065e 0x94017801706b6 0x1f9c40180710022 0x1c6105899a805f))) (q (q (w 0x17a03dc43507ee 0x149400b80070116 0x2dba040c0250ade 0x1b242bf87dd16e2) (w 0xb04245864b14ee 0xfdc13887cf0f5e 0xbc00180810c4e 0xf42040c1d5004a)) (q (w 0x2dba045c82707e6 0x18c045832b0916 0x227c33e805f03f2 0x15c3e7815b0da2) (w 0x23c25c856d013a 0x60c2b2802f002e 0x22e00880250102 0x25a423d830f0659)))) (q (q (q (w 0x941fb85a10802 0x351c017808b00be 0x1d43fb408b8102 0x5c003805f0ffa) (w 0x1d601280810a4a 0x11ba016c02d0f4d 0x1bf4408802d00e2 0x1d41fb81fd15d6)) (q (w 0x5c00180810116 0x96401802f004a 0xb667784510011 0xb436f402f8e62) (w 0x4f402f402d8e62 0x1e6c01780718eee 0x14f2012c007004a 0xa64239402f8306))) (q (q (w 0x9fc30e80f30456 0xf3a03acb4315fe 0x1b5c0f440819676 0xe62045c3f7105e) (w 0x34c2c984cf0a92 0x1d841f588190a02 0xe9417588110dce 0x346c3ee87f111f6)) (q (w 0x1ba439880030ffa 0xc3c38a86a1013a 0x15bc3f3805f002e 0x2e8a047c0110c4e) (w 0x3ac00489af090a 0x19403087cf01ba 0xc3d387a300de 0x227c04e86d10e62))))) (q (q (q (q (w 0xcc2049c01700ae 0xf843ee8e4b02ce 0x227c3688c8700b2 0x274374818100ae) (w 0x2401a89af0ffa 0x1843e780dd01d6 0x1fdc03781b500ca 0x15c3f38093113e)) (q (w 0x1cc400b80070006 0x9ca030c08f0022 0x2146c080651c96 0x204439880090fee) (w 0x1f9c02f87fd1372 0xc0478011002e 0x1ff432482a706d2 0x184008801700be))) (q (q (w 0xbac240809e80c3 0x26e420980d304d6 0x1f3c3fe82170c92 0x1df4042898107aa) (w 0x180402f80090722 0x5c3f387310a4a 0x19603080250022 0xa9c0318ae11a3d)) (q (w 0x85c047c6490b4e 0x3ac3fe805700be 0x196008801700ca 0x1e2c3cb8a2700b1) (w 0x18429280070006 0x2142032c01700ca 0x1f3c4dc88111b02 0x1cc400480850032)))) (q (q (q (w 0x1f9c012805f00c2 0x1ff40328003002e 0x3ac04780568033 0x1ff400b805f042e) (w 0x222200cc0650032 0xfbc28485c10aaa 0x1fc02283890b2e 0x20c407a801d05a6)) (q (w 0x75439880170006 0x33bc3bb401d804a 0x1cc43ee800900a2 0x44313801d0a9a) (w 0x52022c05f0032 0x14941dd87dd1c96 0x743e78627008a 0x1f9c00c801103aa))) (q (q (w 0x26bc3988b58802b 0x11600880151a8e 0x2403a83ef1119 0x18639880f504d2) (w 0x1f3c004874b1525 0x1cc402283cd00c2 0x27437480190022 0x5c01d8015004a)) (q (w 0xee02280110e62 0x1bb468486a90e11 0x252c3a5876104fe 0x24042808107f6) (w 0x54398801700be 0x1f3c2ac8011008a 0x9400c803b1062 0x204414187ae80cb)))))))) (q (q (q (q (q (q (q (w 0x1bb406586a9021e 0x1d2c11c830b08a6 0xb2c0ac8b371296 0x3ac1b4825f054e) (w 0xec41887cf00ca 0xc02281fd03ba 0x5401280110032 0xc02740158fce)) (q (w 0x660128015002e 0x19ec0c2887917c9 0x744088573133a 0xfdc00b80030efa) (w 0x4402f8731112e 0x351c00a8019004a 0x5400c80250116 0x1e2c03d8762803b))) (q (q (w 0x9444b80070006 0x2f9201dc019002a 0x2cec4b4852d0c2e 0x28ac54982f913fe) (w 0x7540fe83cd00c2 0xfdc00e803b0e62 0x9400a80170032 0x7045058dce803b)) (q (w 0xc0c1802f1486 0x129c5db8559002e 0x7400a83f706ca 0x255a017c019004a) (w 0x70468481970386 0x1a42278dcf048a 0x15645db8365005e 0x74478801907ee)))) (q (q (q (w 0x9400b8003002a 0x6637d8046802b 0x7601686270f5e 0x51c00080350011) (w 0xc0c12b8841001e 0x4143168623073a 0x1bc09b813501d6 0x227c02f800d036a)) (q (w 0x13ec39883bb00ae 0x1c3cd802d003a 0x5c0018025002a 0x17c0fe80188003) (w 0x1c3cd802d0002 0x600a80250006 0x2aec2518a8305f1 0x3641fb896f10ae))) (q (q (w 0x1e6c398802d0002 0xc0128015000a 0x233c25e4001800e 0x11e43fe847b0656) (w 0xffc2af806308e6 0x429980f502fa 0x17c00084bc801b 0x17c008800d02ea)) (q (w 0xc941a7400d8ffa 0x4209847b08ee 0x3428e894d01ea 0x3e00880f50d2a) (w 0x11ec19588cf0f81 0x157c031847308f2 0x4007817d007e 0x4407a8695001a))))) (q (q (q (q (w 0x561ed87c0801f 0x602007c001001e 0x5200bc30f0dca 0x1f3c00b80158002) (w 0x1d42007c00f002f 0x174c35a873b0736 0x93c1768221153a 0x17dc30985a506a6)) (q (w 0x17a4153832b069e 0x110430c862108ee 0x104c21c86c508f6 0x44bd8411013a) (w 0x2254323401981ea 0x6200ec0f51092 0x31c341807d1846 0x157c0ad801d0ac2))) (q (q (w 0x147402f897b129a 0x1a54000800f001a 0x11ca00cc01101ea 0x100c414846d0c2e) (w 0x4407a801902fa 0x360078183001a 0x540008cab0825 0xf6c0c0400f801a)) (q (w 0xc3c372800f0033 0x1582006c00d0f9e 0x3d4202817d003a 0x2892007c0010d2a) (w 0xa9c50c8083025e 0x343fe401d8416 0x12543ce400d8fce 0xaea012c0010006)))) (q (q (q (w 0x11ec16483b90bfa 0x1bdc4dc856908ee 0x56c1878715062a 0x3d432482a70546) (w 0xb446388d0805b 0x1a0c570806702aa 0xa9c29b85a700c6 0xc32489b900ae)) (q (w 0x85c00880f50002 0x33ca012c00d004a 0x1a0c52e8473098e 0x31340318e0508f6) (w 0x3d43ce820113d6 0xc3ec86e90022 0x2042016c001001a 0xc2b483130226))) (q (q (w 0x1832017c15501ea 0x1494468835d0222 0x321c03381cd005e 0xa84341815b018a) (w 0x169c15380630546 0xb410b86491372 0xc1878057113e 0x4407a8001001a)) (q (w 0x13ba006c0250c02 0x1ba42398c4d0822 0x1a84353847b10ce 0x317440888fb1176) (w 0x9610b80010006 0x64016c0010f81 0x343e787d90dd2 0xdc42d3400d8006)))))) (q (q (q (q (q (w 0x6607a80631892 0x363f3800d0ff9 0x18aa017c6c701ed 0x5f433083ff0106) (w 0x5423f403583aa 0x3400880f50cb2 0x19ac01780088077 0xec00a843918ba)) (q (w 0x34008805d01ea 0x3400880f5006a 0x1f2c3e04015802e 0x9439d876100ae) (w 0x440fe800101ea 0x5402f8217001a 0x363f387fd002e 0x5623782bb0b49))) (q (q (w 0x5e0008849001d 0x207c14f81ef0a5d 0x151c1ef81770e2a 0x1d3c2ad830f066e) (w 0xc3ce87a50f5a 0x1f02012c7cf0002 0x200c19b881f0bc2 0x431387f10fee)) (q (w 0xbe00880170f9e 0x157407880eb1125 0x141c3d64035876a 0xee00080030f4a) (w 0x169443082210e91 0x28fc67782a70076 0x3d44bd83b50ac2 0xcdc40f80110d2a)))) (q (q (q (w 0x401780570d52 0x1e8417783b48077 0xc3ce87a5004a 0x1f3c04e86d10002) (w 0xcdc47e8014804b 0xdc15280b6802b 0xf1c479801302b6 0x1d443aa83331292)) (q (w 0x15bc00f80150442 0x27436e86d10d86 0x33a009c337103e 0x75c1f483830672) (w 0xa7c0108a3904ba 0x14542fe881b08de 0x1ee43d982210c66 0xcbc00080070ea2))) (q (q (w 0x15c354870711fa 0x5619b881f0a8e 0x4c00a85e10ce5 0x207c47e80010a8e) (w 0x37640bb4013866e 0x4c3df875f002b 0x1692009c3b50002 0x1d64110801f8582)) (q (w 0x4e1da80130fde 0x863d984370a61 0xccc08e87690669 0x4c06e857d0042) (w 0x1b4401d87cf004a 0x44000802f013a 0x122c1e340138ffa 0x1c00b879a804b))))) (q (q (q (q (w 0x4e4216882a802f 0x25e41de806306f2 0x15743a783df02ee 0x14ac2ca8549112a) (w 0x148c4d8815b036e 0xc3ce855b0f4e 0x207c36187cf0002 0x1b2a017c3370e0e)) (q (w 0x10344f3850d064e 0x11ba01bc4e10226 0xd401b881110be 0xc0088627005e) (w 0x5e0008017001a 0xdc11088ef08dd 0x1e4c3d280350eb2 0x40038003002e))) (q (q (w 0x25243d04017801a 0xbe00080030f3a 0x3c4075802b0011 0xb62015c3b50aba) (w 0x3c07a8af1129a 0x5201ac51d093a 0x1e74017874f01ba 0x13e200ac0010006)) (q (w 0x18bc004402f81e2 0x1834308403b99de 0xfe00080030ea2 0xbb4084888b0b61) (w 0x186a022c7550e92 0x18c2a282a70896 0x8840bb84590b4a 0xc3c38a86a1008a)))) (q (q (q (w 0x1ef43aa4045807e 0x11406e89490ed6 0x54017803b007e 0x4401580350f9e) (w 0x34009809d0da2 0x4e3fe87f1002e 0x2a84004401583fa 0x5e677862f0e02)) (q (w 0xc408885f0619 0x1da015c0570d52 0x13462f80a30036 0x6e041855d0086) (w 0x286400d802b0ff9 0x184c10582a706d2 0x5c3d7881108de 0x54009800d0006))) (q (q (w 0x14a469440138022 0x1d3c70284e90b8e 0x1e743d28ad9002b 0x6e00080030f52) (w 0x2b6429a80371021 0xcdc44286c30036 0x4c000800d0006 0x374064401b8022)) (q (w 0x1f3c2ad8073026e 0x259425989410012 0x1eb42a384e90e9e 0xc3d4879d0f4a) (w 0xbb434f402b8002 0x1fea01ac9b90c92 0x246c080350d5a 0xac00189650966))))))) (q (q (q (q (q (q (w 0x101201bc0130022 0x3bc18985610052 0xaea014c00101ea 0xcdc47e87f1046e) (w 0x15c00c8136808b 0x42cd800301ea 0xb9200cc0110026 0x26e432486c3008a)) (q (w 0x1f3c0098001066e 0x7c3fd40198032 0xac01b83710032 0x6c00880130006) (w 0x1714001889a8033 0x10c59080a6803f 0x2764039820b03da 0x1dcc004846f0c1e))) (q (q (w 0x1eec3f587d7107a 0x25043e7805f003e 0xc2e289650966 0x4400d8013001a) (w 0x400c83370d86 0xae29484e88037 0x1ea43ce80150f49 0x186a00ac0010006)) (q (w 0x30ec1d880b90502 0x34c1948b930a8a 0x371c1ea8ca71a6e 0x7dc01588ee806f) (w 0x1d2401f806b1a52 0xdc400682ed006e 0xb9c0cd82a70006 0x221436180150a6a)))) (q (q (q (w 0x4c00c801b066e 0x159a009c7fd0002 0x5c02480031022 0x563fe80110026) (w 0x192413580530119 0x6d417583150e3e 0x664dc805905b6 0x18c0ea80551c6d)) (q (w 0x644688bfd1b02 0x23f4442803519de 0x192419b86c5054e 0x149400380030fb2) (w 0x85c00880130002 0x4e3fe801500be 0xa9c00f80371021 0x85c4dc864905ce))) (q (q (w 0x4c001800d00be 0x363fe8001002a 0x1c2009c0030dbd 0x343cd89650dce) (w 0x24402f4015800e 0x1662006c00d002a 0x29200ac1a318c6 0x18740d484a118ce)) (q (w 0x317c01940198c36 0x10c00c827f18ce 0x2fb4004807313b2 0x664b285c5080e) (w 0x4dc08280dd0029 0x235200ac07313b2 0x275c63d8c470ac6 0x127400680010846))))) (q (q (q (q (w 0x7e4258d5a8037 0x14740c1810702b1 0x1e6c414867102fa 0xae0068559000e) (w 0x1dc2019cb910ab9 0x1d9a01ac75b0c6a 0xb7a01bc7510c6a 0x1d2417685b1150a)) (q (w 0xd40da80371172 0x193444f830f0d42 0x22201bc00100ae 0x17c52e803f8006) (w 0x10e40180070f36 0x1cbc004804b1009 0x1aec2868ae30a16 0x1012022c11319de))) (q (q (w 0x3d416982f3130e 0x5c01f805e808f 0x1384022403f8022 0xfc4014045801a) (w 0x1e8401287a4807f 0x9600080030f3a 0x17a024cd350f41 0x200c01f804300f2)) (q (w 0x1c00b879a807f 0x2202025c0130087 0x17c025804d807a 0x10e01f800d0086) (w 0x297400180451099 0x3222025c0070f36 0x12401280dd074e 0x1eb43ec86d10096)))) (q (q (q (w 0x1e6c67786970006 0x2132012c007007e 0x1e6c6778003147a 0x1da2024c007007e) (w 0x842be83350666 0x37417981368043 0xc3ec86d10042 0x467780050d2e)) (q (w 0xfc3cd8049008a 0x242010c043000e 0x9401083a70dce 0x86003803f0f36) (w 0x840a38a3d0ebd 0xfc3cd8cef004a 0x4c01f4021800e 0x334c62f40138042))) (q (q (w 0x1e6c002840919b2 0xc011800d000e 0x4e0098021007e 0x1e6c00189650045) (w 0x840098025800e 0xbc01d4013807e 0x121c3a740218022 0x4001879d0f46)) (q (w 0x274368834a8077 0x2ffc7038b228087 0x1040ac8b371bfa 0xd0c0bc813909e2) (w 0xb4c20281110ab2 0x3441f80f50012 0x136a020c00119de 0x11841f3839f082a)))))) (q (q (q (q (q (w 0x1d4417d84130a62 0x404e86d10f2a 0x1e7c2df40458f9e 0x246c08045090e) (w 0x1f3c18786e50236 0x1ac31380308097 0x25246c0879f0fa2 0x1ed43ef80090b66)) (q (w 0x374368804b0f46 0x33bc00182d3013a 0xc602087cf0002 0xd9c5ff84a505b1) (w 0x5ec0c1857b14c6 0xc42ac80091b02 0x225c06880030082 0x446778013001a))) (q (q (w 0x14ea018c0210002 0xf9c07084d10072 0x104c15e82b9042a 0x1d4402287b305f6) (w 0x15c44f86a10f2a 0x1f3c18786e50076 0xf1c3aa40398002 0x1b2020c7590f3e)) (q (w 0x1ed2020c04100d6 0x1b9401d80410072 0xa418780570f9e 0x56c09c81050226) (w 0x3c44b2859505e6 0x33bc018800b074e 0x225c06880210022 0x4c00680010236)))) (q (q (q (w 0x3d41aa800e8017 0x1602010c02f0002 0x40c1ea80ab031e 0x13ec006800102e2) (w 0x344010802d0f9e 0x863f3801109f6 0x2bc40ac89d7004d 0x34007849d0aea)) (q (w 0x3e00980110a3a 0x84009896f0019 0x115466b8212804f 0xa840ad85450492) (w 0x82c1538421003e 0x204402f846f0c26 0x3400580110006 0x4c19b881f0f9e))) (q (q (w 0x9c0168021001e 0x11bc00e8612801f 0x3ac001881100be 0x351c0058011001e) (w 0xf4011400f804e 0x340018021001e 0x3e009802b0016 0x1ed43b380510f65)) (q (w 0x9d422d401d8002 0x3433d861d0892 0x11ec17d8228803f 0x184c153801d003e) (w 0x204401487cf00be 0x86001862718ba 0x3c00880ef008d 0x16cc3f840238002))))) (q (q (q (q (w 0x9e15382a301ba 0x1fc43fb8ce50851 0x1dbc19985d28057 0x9c0ad802a805b) (w 0xa9c00f847b0f82 0x8c3e788110c26 0x8402f80010006 0x4c005800f0022)) (q (w 0x11ec06e80428047 0x9e000801f0546 0xbb415082490bf1 0x56c021802d01ba) (w 0x193400f802708f6 0x7424b800100ae 0x17c01180290f9e 0x3c00580030042))) (q (q (w 0x280a00ec0110026 0x4400980f50036 0x7d42c68c748037 0x156c352852b071e) (w 0x16c4d887a71c0a 0x34001879d0f4a 0x207c3618057113e 0x863e78001066e)) (q (w 0xccc01b847b0e99 0xa9c3ac8751003e 0x20442378613042a 0x189c00d87cf0042) (w 0x440058003080e 0x4c04e86d1003a 0x170200dc001001e 0x259401b40218b2e)))) (q (q (q (w 0x3342f4861b06fe 0x37415082490042 0x12844ce804313ae 0xa9c00f802708f6) (w 0x204423786130416 0x6c01487cf00be 0x3c005800d0006 0x7400880130002)) (q (w 0x13dc00a80088037 0x12cc012805f1102 0x6c34b80d112de 0x2c00680130022) (w 0x36ec2544009801e 0x227407a889f0d06 0x203c02b815b112a 0x189c0c189571702))) (q (q (w 0xe9c2ac800f0002 0x3e00680090026 0x6f467986c1156d 0x1b7400187a30f42) (w 0x228c2544015813a 0x3d427880151022 0x3c00685590006 0x4c00580090022)) (q (w 0x11bc2bd8666802b 0x17c4088d47101e 0x6e00680010006 0x54501849d0b09) (w 0x3c006801b01ea 0x4c00580090022 0xdf462c844e801f 0x3c0688abb12de))))))))) (q (q (q (q (w 0x4c00580090ab2 0x2e0fe8009801a 0x1d8466782150db1 0x1b7a007c7dd0fee) (w 0x4e01f80030092 0x1b1444f80990bb9 0x1d3c70287d900ae 0xc3ce87a10f4e)) (q (w 0x5c52e80910002 0xfc3cd81d50016 0x336200ac009000e 0x5462f80050812) (w 0x34009800b007e 0xfc00a805f1102 0x22d401984f2800b 0x43e087e703aa))) (q (q (w 0x21c008800901a2 0x75451e800e8027 0x33bc005805f0012 0x1f043f380110002) (w 0x1092007c0010026 0x754000809d0dba 0x24005800f18ba 0x6ec26f81588003)) (q (w 0x3e1b48a188017 0xa9c001889708e9 0x7540ee800b001e 0x440fe805f0002) (w 0x13400680050012 0x34000889700be 0x6d4059400b800a 0xd40c8820d0c9a)))) (q (w 0x3e309846f00ae 0x184c00782a70031 0x143c30b8a0a801f 0x2aec44084090032) (w 0x75402f8007001e 0x2044004800b0022 0x340028001112e 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h95 h97 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2399986 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4166 u62 62) u126 126),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1176 u95 95),Z2053,Z3071⟩,⟨Z336,(R u82 Z1334 82),Z2228,Z3546⟩,⟨(R u12 Z588 12),Z1618,Z2459,Z3799⟩,⟨Z963,Z1868,(R u125 Z2735 125),Z4024⟩⟩,⟨⟨(R u65 Z126 65),Z1202,Z2083,(R (R Z3122 u123 123) u128 128)⟩,⟨Z383,(R (R Z1390 u95 95) u123 123),Z2261,Z3614⟩,⟨Z717,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),Z2859,Z4069⟩⟩,⟨⟨(R u65 Z221 65),Z1228,(R u34 Z2128 34),Z3325⟩,⟨(R u65 Z446 65),(R u12 Z1413 12),Z2309,Z3683⟩,⟨Z791,Z1779,(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z1065,(R Z1983 u55 55),(R (R Z2909 u119 119) u128 128),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1282 u81 81) u93 93),(R Z2193 u59 59),Z3458⟩,⟨(R u12 Z516 12),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2359,Z3745⟩,⟨Z926,(R u98 Z1827 98),Z2682,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u82 Z1114 82),Z2025,(R u125 Z2956 125),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1181 u95 95) u119 119),Z2057,(R Z3093 u59 59)⟩,⟨(R u79 Z343 79),Z1344,(R u12 Z2232 12),Z3574⟩,⟨(R u29 Z628 29),(R Z1628 u31 31),(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z970,Z1881,(R u125 Z2746 125),(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1212,Z2100,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨(R Z404 u80 80),Z1395,(R Z2273 u76 76),Z3619⟩,⟨(R Z721 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2604,Z3849⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2878,Z4075⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R u98 Z2145 98),Z3335⟩,⟨(R u65 Z452 65),Z1427,(R u125 Z2322 125),Z3716⟩,⟨(R u12 Z795 12),Z1791,Z2653,Z3896⟩,⟨Z1076,Z1991,Z2922,Z4119⟩⟩,⟨⟨Z307,(R u18 Z1297 18),Z2200,Z3493⟩,⟨Z532,(R u29 Z1501 29),(R Z2378 u126 126),Z3762⟩,⟨Z937,(R u98 Z1837 98),(R Z2696 u114 114),Z3950⟩,⟨Z1126,Z2030,Z2965,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1187,Z2064,Z3111⟩,⟨Z349,(R (R Z1364 u31 31) u59 59),Z2240,Z3579⟩,⟨(R u79 Z646 79),Z1643,(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨(R u18 Z981 18),Z1894,Z2757,Z4041⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1216,(R Z2112 u97 97),(R u63 Z3270 63)⟩,⟨(R u1 Z421 1),Z1401,Z2281,Z3635⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1754,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u29 Z1032 29),(R u98 Z1944 98),(R Z2884 u55 55),Z4103⟩⟩,⟨⟨(R u65 Z239 65),Z1245,(R u98 Z2157 98),Z3384⟩,⟨(R u12 Z471 12),(R Z1441 u76 76),Z2331,Z3722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2665,Z3906⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z4124⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1316 82),(R Z2218 u111 111),Z3500⟩,⟨(R u79 Z555 79),(R u29 Z1508 29),(R u63 Z2388 63),Z3773⟩,⟨Z948,(R u98 Z1841 98),Z2710,Z3956⟩,⟨Z1141,Z2041,(R (R Z2990 u50 50) u62 62),(R (R Z4157 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1192,Z2074,(R (R Z3118 u123 123) u128 128)⟩,⟨Z362,Z1370,Z2252,Z3594⟩,⟨(R Z669 u93 93),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z2783,Z4048⟩⟩,⟨⟨(R u1 Z206 1),Z1223,Z2117,(R u63 Z3274 63)⟩,⟨(R u65 Z437 65),(R u12 Z1406 12),(R Z2299 u61 61),Z3651⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1766,Z2636,Z3875⟩,⟨(R Z1046 u17 17),Z1955,Z2904,Z4109⟩⟩,⟨⟨Z277,(R Z1259 u17 17),Z2166,Z3432⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1446 u76 76),Z2342,Z3737⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),Z2678,Z3912⟩,⟨(R u82 Z1103 82),Z2016,Z2946,Z4130⟩⟩,⟨⟨Z332,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨(R Z562 u76 76),(R (R Z1550 u93 93) u126 126),(R u63 Z2399 63),Z3789⟩,⟨Z952,Z1855,(R (R Z2726 u55 55) u61 61),Z4017⟩,⟨(R (R Z1155 u31 31) u55 55),Z2046,Z3007,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4167 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),Z2054,Z3086⟩,⟨(R u79 Z340 79),Z1337,Z2229,Z3553⟩,⟨(R u12 Z590 12),Z1620,Z2460,Z3800⟩,⟨(R Z964 u81 81),Z1872,Z2736,Z4025⟩⟩,⟨⟨(R u65 Z127 65),Z1205,Z2091,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z400 u80 80),(R (R Z1392 u95 95) u123 123),Z2266,Z3616⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3841⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2872,Z4070⟩⟩,⟨⟨(R u65 Z225 65),Z1229,(R u34 Z2131 34),Z3327⟩,⟨(R u65 Z447 65),Z1421,(R u125 Z2310 125),Z3684⟩,⟨Z792,Z1780,(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z1984 u55 55),(R (R Z2910 u119 119) u128 128),Z4114⟩⟩,⟨⟨Z300,(R (R Z1286 u81 81) u93 93),(R Z2195 u59 59),Z3488⟩,⟨(R u12 Z520 12),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2368,Z3756⟩,⟨Z934,(R u98 Z1828 98),Z2690,Z3944⟩,⟨(R u82 Z1115 82),Z2027,(R u125 Z2957 125),Z4137⟩⟩⟩,⟨⟨⟨Z88,Z1182,Z2059,(R Z3094 u59 59)⟩,⟨(R u79 Z344 79),Z1349,(R u12 Z2233 12),Z3575⟩,⟨(R u29 Z637 29),(R Z1629 u31 31),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3810⟩,⟨(R u18 Z971 18),Z1887,(R Z2749 u119 119),Z4035⟩⟩,⟨⟨(R u12 Z146 12),Z1213,Z2102,(R u63 Z3235 63)⟩,⟨(R Z405 u80 80),Z1398,(R Z2274 u76 76),Z3620⟩,⟨Z722,Z1746,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z1023,(R u98 Z1937 98),(R Z2880 u55 55),Z4076⟩⟩,⟨⟨(R u65 Z233 65),(R u29 Z1236 29),(R u98 Z2148 98),Z3337⟩,⟨Z455,Z1429,(R Z2324 u111 111),Z3718⟩,⟨(R u12 Z796 12),Z1792,Z2655,Z3900⟩,⟨(R u18 Z1077 18),Z1997,(R (R Z2933 u59 59) u61 61),Z4120⟩⟩,⟨⟨Z310,(R u18 Z1299 18),Z2205,Z3495⟩,⟨(R u79 Z550 79),(R u29 Z1502 29),(R Z2379 u126 126),Z3763⟩,⟨(R Z938 u17 17),(R u98 Z1838 98),(R Z2697 u114 114),Z3951⟩,⟨Z1129,Z2031,Z2968,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1189,Z2065,Z3112⟩,⟨Z353,(R (R Z1366 u31 31) u59 59),(R u12 Z2241 12),Z3589⟩,⟨(R u79 Z648 79),(R (R Z1653 u80 80) u95 95),Z2488,Z3823⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),(R (R Z2778 u50 50) u62 62),Z4044⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1217,(R Z2114 u97 97),(R u63 Z3271 63)⟩,⟨(R u1 Z423 1),(R u12 Z1402 12),Z2283,Z3639⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1763,Z2623,Z3864⟩,⟨(R u29 Z1037 29),(R u98 Z1948 98),Z2897,Z4104⟩⟩,⟨⟨Z249,(R u29 Z1247 29),(R u98 Z2158 98),Z3392⟩,⟨(R u12 Z472 12),(R Z1443 u76 76),Z2333,Z3724⟩,⟨(R u82 Z906 82),Z1799,(R Z2670 u50 50),Z3907⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),(R u125 Z2943 125),Z4127⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨(R u79 Z556 79),Z1538,(R u63 Z2390 63),Z3774⟩,⟨Z949,Z1850,(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨(R (R Z1151 u31 31) u55 55),Z2042,(R (R Z2991 u50 50) u62 62),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1197,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨Z373,Z1375,Z2254,Z3595⟩,⟨Z671,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3832⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z2795,(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1224,(R u34 Z2122 34),Z3317⟩,⟨(R u65 Z440 65),Z1407,(R Z2300 u61 61),Z3670⟩,⟨(R u12 Z788 12),(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨Z1052,Z1958,(R (R Z2906 u119 119) u128 128),Z4110⟩⟩,⟨⟨Z282,Z1264,Z2170,Z3437⟩,⟨(R (R Z509 u66 66) u76 76),(R u29 Z1452 29),(R Z2354 u62 62),Z3738⟩,⟨Z917,(R u34 Z1811 34),Z2679,Z3913⟩,⟨(R u82 Z1107 82),Z2019,Z2947,Z4131⟩⟩,⟨⟨Z333,(R u82 Z1329 82),Z2223,Z3540⟩,⟨(R u12 Z569 12),(R (R Z1551 u93 93) u126 126),Z2435,Z3791⟩,⟨Z960,Z1860,(R u125 Z2731 125),Z4019⟩,⟨Z1158,Z2047,(R (R Z3013 u114 114) u126 126),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),Z2055,Z3091⟩,⟨(R u79 Z341 79),Z1341,(R u12 Z2230 12),Z3564⟩,⟨Z618,Z1623,Z2461,Z3803⟩,⟨(R Z966 u81 81),(R Z1875 u33 33),(R u125 Z2743 125),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1210,Z2093,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z401 u80 80),(R (R Z1393 u95 95) u123 123),(R Z2271 u76 76),Z3617⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),Z2594,Z3847⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z2873,Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R u34 Z2132 34),Z3328⟩,⟨(R u65 Z449 65),Z1424,(R u125 Z2319 125),Z3686⟩,⟨Z793,Z1789,Z2647,Z3885⟩,⟨(R (R Z1071 u81 81) u93 93),Z1985,(R Z2911 u128 128),Z4115⟩⟩,⟨⟨Z303,Z1288,(R Z2196 u59 59),Z3489⟩,⟨(R u12 Z522 12),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2370,Z3758⟩,⟨Z935,(R u98 Z1829 98),Z2691,Z3946⟩,⟨(R u82 Z1119 82),Z2028,Z2958,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,Z2060,(R Z3095 u59 59)⟩,⟨Z345,(R Z1362 u31 31),Z2235,Z3577⟩,⟨(R u29 Z638 29),(R Z1630 u31 31),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u18 Z972 18),Z1892,Z2753,Z4038⟩⟩,⟨⟨(R u12 Z158 12),Z1214,Z2103,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z406,Z1399,(R Z2275 u76 76),Z3632⟩,⟨(R Z723 u80 80),Z1751,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u29 Z1025 29),(R u98 Z1942 98),(R Z2881 u55 55),Z4077⟩⟩,⟨⟨(R u65 Z237 65),(R u29 Z1241 29),(R u98 Z2151 98),Z3339⟩,⟨(R u12 Z460 12),Z1433,Z2329,Z3719⟩,⟨Z797,(R Z1794 u97 97),Z2656,Z3901⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4122⟩⟩,⟨⟨Z316,(R u18 Z1302 18),Z2211,Z3496⟩,⟨(R u79 Z551 79),(R u29 Z1503 29),(R Z2380 u126 126),Z3764⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),(R Z2699 u114 114),Z3952⟩,⟨Z1132,Z2039,Z2969,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1190,Z2067,Z3113⟩,⟨Z360,(R (R Z1367 u31 31) u59 59),(R u12 Z2242 12),Z3591⟩,⟨(R u79 Z657 79),(R (R Z1654 u95 95) u128 128),Z2499,Z3826⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),(R (R Z2779 u50 50) u62 62),Z4045⟩⟩,⟨⟨Z194,Z1218,(R Z2115 u97 97),(R u63 Z3272 63)⟩,⟨(R u1 Z424 1),Z1403,Z2285,Z3641⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1764,Z2624,Z3866⟩,⟨(R u29 Z1038 29),(R u98 Z1949 98),Z2898,Z4105⟩⟩,⟨⟨Z261,(R u29 Z1248 29),(R u98 Z2160 98),Z3397⟩,⟨Z491,(R Z1444 u76 76),Z2336,Z3733⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R Z2671 u50 50),Z3908⟩,⟨(R u18 Z1089 18),Z2011,(R u125 Z2944 125),Z4128⟩⟩,⟨⟨Z329,(R u82 Z1323 82),(R Z2220 u123 123),Z3536⟩,⟨(R u79 Z557 79),Z1540,(R u63 Z2394 63),Z3786⟩,⟨Z950,Z1852,(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨(R (R Z1153 u31 31) u55 55),Z2043,Z2994,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1199,Z2077,(R (R Z3120 u123 123) u128 128)⟩,⟨Z377,Z1381,Z2255,Z3596⟩,⟨Z694,(R u34 Z1719 34),Z2525,Z3835⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),(R (R Z2804 u114 114) u126 126),Z4067⟩⟩,⟨⟨(R u1 Z211 1),Z1225,(R u34 Z2125 34),Z3318⟩,⟨(R u65 Z441 65),(R u12 Z1411 12),(R Z2302 u61 61),Z3680⟩,⟨(R u12 Z789 12),Z1777,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z1053,(R Z1979 u55 55),(R (R Z2907 u119 119) u128 128),Z4111⟩⟩,⟨⟨(R Z294 u66 66),Z1265,Z2179,Z3439⟩,⟨Z512,(R u29 Z1464 29),Z2356,Z3739⟩,⟨Z922,(R u34 Z1813 34),Z2680,Z3914⟩,⟨(R u82 Z1109 82),Z2020,Z2948,(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1331 82),Z2224,Z3542⟩,⟨(R u12 Z571 12),Z1606,Z2456,Z3792⟩,⟨Z961,Z1866,Z2733,Z4022⟩,⟨Z1161,Z2051,(R (R Z3016 u114 114) u126 126),(R (R Z4164 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),Z2056,(R Z3092 u59 59)⟩,⟨Z342,Z1343,Z2231,Z3572⟩,⟨Z625,(R Z1627 u31 31),Z2472,Z3806⟩,⟨(R Z967 u81 81),Z1880,(R u125 Z2744 125),Z4032⟩⟩,⟨⟨(R u65 Z129 65),Z1211,Z2094,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z403 u80 80),Z1394,(R Z2272 u76 76),Z3618⟩,⟨(R Z720 u80 80),(R u98 Z1739 98),Z2598,Z3848⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z2874,Z4074⟩⟩,⟨⟨(R u65 Z231 65),Z1234,(R u34 Z2134 34),Z3333⟩,⟨(R u65 Z450 65),Z1425,(R u125 Z2321 125),Z3688⟩,⟨(R u12 Z794 12),Z1790,Z2652,Z3886⟩,⟨(R (R Z1074 u81 81) u93 93),Z1988,Z2912,Z4118⟩⟩,⟨⟨Z306,(R u18 Z1290 18),Z2198,Z3491⟩,⟨Z528,Z1500,(R Z2376 u126 126),Z3760⟩,⟨Z936,(R u98 Z1836 98),(R Z2695 u114 114),Z3949⟩,⟨(R u82 Z1120 82),Z2029,(R Z2962 u123 123),(R (R Z4140 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,Z2063,(R Z3096 u59 59)⟩,⟨(R u79 Z346 79),(R (R Z1363 u31 31) u59 59),(R u12 Z2236 12),Z3578⟩,⟨(R u79 Z645 79),(R Z1631 u31 31),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩,⟨(R u18 Z974 18),Z1893,Z2756,Z4040⟩⟩,⟨⟨(R u12 Z159 12),Z1215,Z2106,(R u63 Z3269 63)⟩,⟨(R u1 Z417 1),(R u12 Z1400 12),Z2276,Z3633⟩,⟨(R u79 Z761 79),Z1752,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨Z1027,(R u98 Z1943 98),(R Z2883 u55 55),(R (R Z4078 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R u29 Z1242 29),(R u98 Z2154 98),Z3341⟩,⟨Z469,Z1438,Z2330,Z3721⟩,⟨(R u18 Z891 18),(R Z1795 u97 97),Z2664,Z3903⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z319,Z1311,(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨Z554,(R u29 Z1506 29),(R u63 Z2385 63),Z3765⟩,⟨(R Z941 u17 17),(R u98 Z1840 98),Z2700,Z3955⟩,⟨Z1135,Z2040,Z2981,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1191,Z2070,Z3117⟩,⟨Z361,Z1369,Z2250,Z3593⟩,⟨(R u79 Z659 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u82 Z997 82),Z1905,Z2782,Z4046⟩⟩,⟨⟨(R u1 Z205 1),Z1222,(R Z2116 u97 97),(R u63 Z3273 63)⟩,⟨(R u65 Z434 65),(R u12 Z1404 12),(R Z2297 u61 61),Z3642⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1765,Z2630,Z3868⟩,⟨(R u29 Z1043 29),(R u98 Z1950 98),Z2901,Z4108⟩⟩,⟨⟨Z276,(R u29 Z1254 29),(R u98 Z2161 98),Z3399⟩,⟨Z492,(R Z1445 u76 76),Z2338,Z3735⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R Z2673 u50 50),Z3909⟩,⟨(R u18 Z1094 18),Z2013,(R u125 Z2945 125),Z4129⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨Z558,(R (R Z1549 u93 93) u126 126),(R u63 Z2396 63),Z3787⟩,⟨Z951,Z1854,(R (R Z2724 u55 55) u61 61),(R (R Z3960 u62 62) u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2045,Z2995,(R (R Z4161 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1200,Z2080,(R Z3121 u123 123)⟩,⟨Z378,(R (R Z1389 u95 95) u123 123),Z2257,Z3613⟩,⟨Z695,(R u34 Z1720 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R (R Z2805 u114 114) u126 126),Z4068⟩⟩,⟨⟨(R u1 Z212 1),Z1226,(R u34 Z2126 34),Z3319⟩,⟨(R u65 Z443 65),Z1412,(R u125 Z2308 125),Z3682⟩,⟨(R u12 Z790 12),Z1778,(R Z2644 u123 123),Z3882⟩,⟨Z1059,(R Z1982 u55 55),(R Z2908 u119 119),Z4112⟩⟩,⟨⟨(R Z296 u66 66),Z1277,(R Z2191 u59 59),Z3456⟩,⟨(R u12 Z515 12),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2357,Z3741⟩,⟨Z924,(R u98 Z1826 98),Z2681,Z3916⟩,⟨(R u82 Z1113 82),Z2021,(R u125 Z2955 125),Z4135⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1332 82),Z2226,Z3543⟩,⟨(R u12 Z572 12),Z1617,Z2458,Z3794⟩,⟨Z962,Z1867,(R u125 Z2734 125),Z4023⟩,⟨Z1167,Z2052,(R (R Z3017 u114 114) u126 126),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
