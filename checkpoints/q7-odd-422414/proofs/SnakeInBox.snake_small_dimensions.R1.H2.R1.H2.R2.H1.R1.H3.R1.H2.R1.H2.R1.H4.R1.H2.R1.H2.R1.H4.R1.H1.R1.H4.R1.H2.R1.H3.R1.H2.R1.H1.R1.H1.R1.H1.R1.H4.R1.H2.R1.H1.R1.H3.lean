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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992653) (lf 53331750412365) (lf 136905574121688)) (node (node (lf 13892722831) (lf 933994) (lf 13892722831) (lf 13892722831)) (lf 3825639475) (lf 12617996333166656897094) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 4362575925) (lf 123709890928797) (lf 3441009)) (node (lf 56628003282983) (lf 1035945575865450695) (lf 132506789159081) (lf 16107044888))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 123709085573321) (lf 1056889)) (node (lf 114910844559503) (lf 31339772796967) (lf 66526426882133) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 103915929829532) (lf 15101296856) (lf 3506553)) (node (lf 127005875298439) (lf 15638077641) (lf 7584194637) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 131955220676686) (lf 1812062219) (lf 1812062219)) (lf 62125695639569) (lf 63227757748243) (lf 3449251)) (node (lf 14161207443) (lf 35737953558569) (lf 136904298930391) (lf 3162451)) (node (lf 53328528777241) (lf 12953551024) (lf 2007269) (lf 3539327)) (node (lf 15637749927) (lf 5436448843) (lf 132506990739632) (lf 15033720928))) (node (node (node (lf 86321394720907) (lf 15033319520) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 16443416787) (lf 3162407)) (node (lf 47832446984211) (lf 106115288719529) (lf 1728667) (lf 3359079)) (node (lf 1400995) (lf 125358554317000) (lf 62129454243913) (lf 9664610320)) (node (lf 95669055742114) (lf 44535523106831) (lf 8121131093) (lf 113261375242286)))) (node (node (node (node (lf 1204363) (lf 12214747190) (lf 1204363) (lf 1204363)) (lf 26941189349415) (lf 44535523123217) (lf 136904768684216)) (node (node (lf 113811198697611) (lf 16643981426) (lf 113811198697611) (lf 113811198697611)) (lf 7852204085) (lf 12617996332616565440534) (lf 3211577)) (node (lf 1946378251) (lf 4094074909) (lf 6376054863) (lf 3539313)) (node (lf 56628003266567) (lf 1646665) (lf 9150666052578913616040) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 132505178595473) (lf 8658034801)) (node (lf 936845489248256136) (lf 1396146674501828630) (lf 66526426882121) (lf 3227973)) (node (lf 990895282651873428) (lf 35738221944865) (lf 63229100089443) (lf 3375485)) (node (lf 8486322024707295297670) (lf 15638012041) (lf 130307430383788) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 118211795902611) (lf 3375377)) (node (lf 7748434236364146507923) (lf 66524279136297) (lf 9150593986187843240136) (lf 3424599)) (node (lf 35736342700049) (lf 614467) (lf 57731273252903) (lf 95667175669776)) (node (lf 12416524425) (lf 7315628109) (lf 64329148555347) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 1876074) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855301943827497287824) (lf 14564368533) (lf 3244331)) (node (lf 14429642899) (lf 136902151184553) (lf 6510321749) (lf 3506535)) (node (lf 1384611) (lf 56630687948871) (lf 66528037642313) (lf 1335320)) (node (lf 4094009387) (lf 12322848423588720590862) (lf 136355885383860) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 53331750395921) (lf 7852499005)) (node (lf 13892968591) (lf 12685058227) (lf 118211661586583) (lf 3473723)) (node (lf 1286299) (lf 499741) (lf 53332555735073) (lf 3309941)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 1630362445917470762) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 933955) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688745) (lf 123709085524113) (lf 8657969217)) (node (lf 3422773267) (lf 101167352135846) (lf 66526426865689) (lf 3424585)) (node (lf 10403111055) (lf 11806492703664571351088) (lf 1876069) (lf 3506557)) (node (lf 2751782921) (lf 58829174300683) (lf 62129722499121) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 106114751783057) (lf 1744981) (lf 3375389)) (node (lf 117108525670547) (lf 66524279119897) (lf 1117015867454570696) (lf 3342687)) (node (lf 10625612834976674545680) (lf 630857) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1400875) (lf 14832771277) (lf 1666395641519816754) (lf 16107462768))) (node (node (node (lf 43433863553039) (lf 1876082) (lf 43433863553039) (lf 43433863553039)) (lf 7717953587) (lf 9003002018649834406036) (lf 3457327)) (node (lf 14429905047) (lf 4094058523) (lf 6510321693) (lf 3342697)) (node (lf 1482921) (lf 118211393167559) (lf 108807751488355205353373736) (lf 548888)) (node (lf 7315365933) (lf 114912858267791) (lf 66528306077753) (lf 11677876270)))) (node (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 97318524510375) (lf 62127843385361) (lf 1711438234930348092)) (node (lf 82209907429036952849072140) (lf 12685058197) (lf 118761685827734) (lf 3408193)) (node (lf 1269899) (lf 4094074909) (lf 106390194929471084095471648) (lf 3408249)) (node (lf 127005875314855) (lf 14564270279) (lf 7584194667) (lf 10469810204))) (node (node (node (lf 109960827576454) (lf 13825253454) (lf 109960827576454) (lf 109960827576454)) (lf 35737416605713) (lf 8855378520966094717072) (lf 3293443)) (node (lf 10403094675) (lf 1515577) (lf 66526426767385) (lf 3359055)) (node (lf 1228942) (lf 106115557171377) (lf 958565) (lf 3408255)) (node (lf 7046897705) (lf 13758980235) (lf 13577380161132188794928) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 132504104607917) (lf 7852466261) (lf 3195173)) (node (lf 47830433718291) (lf 66524279021593) (lf 1810635) (lf 3539297)) (node (lf 352291) (lf 1876169) (lf 127558852591782) (lf 15369109520)) (node (lf 7181033515) (lf 14832738445) (lf 8121131123) (lf 16644333688))) (node (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 92487031301390908245950482) (lf 52232775720983) (lf 3326259)) (node (lf 31338296188951) (lf 172627352502298) (lf 15101305037) (lf 3244397)) (node (lf 1876149) (lf 127008023109831) (lf 136904835915977) (lf 827416)) (node (lf 15906218155) (lf 114363102478478) (lf 13872528070710125199416) (lf 113261912113206))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 62127843434573) (lf 136905574121656)) (node (node (lf 113811198713999) (lf 16643981418) (lf 113811198713999) (lf 113811198713999)) (lf 4094074931) (lf 103366625961301253300994070) (lf 3473719)) (node (lf 84628054252200188107210760) (lf 4362575917) (lf 123709890863261) (lf 3457393)) (node (lf 56628540153895) (lf 963883583378350214) (lf 9150666052579048063144) (lf 933912))) (node (node (node (lf 10134610055) (lf 13825065027) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 132505178595529) (lf 1056881)) (node (lf 792713258540826760) (lf 31339772796951) (lf 53332287348809) (lf 3547567)) (node (lf 121508719730829) (lf 1581121) (lf 15101296848) (lf 3539321)) (node (lf 6715398561535624495238) (lf 14027399305) (lf 7584194605) (lf 10469916700))) (node (node (node (lf 5033287691) (lf 13825359950) (lf 5033287691) (lf 5033287691)) (lf 62126769446929) (lf 12470386349580669698066) (lf 3482023)) (node (lf 12013756563) (lf 35737953558553) (lf 136903762043081) (lf 3277139)) (node (lf 35736342732817) (lf 12953518256) (lf 1892455) (lf 9663873040)) (node (lf 12416589993) (lf 6241755211) (lf 132506990543024) (lf 1876003))) (node (node (node (lf 95118293049483) (lf 136354475212896) (lf 95118293049483) (lf 95118293049483)) (lf 8855301943827497320616) (lf 14295916693) (lf 3260711)) (node (lf 47832446984199) (lf 136902151184567) (lf 1663131) (lf 3408231)) (node (lf 1466531) (lf 1630279) (lf 62129454243881) (lf 136349106503696)) (node (lf 94569476931722) (lf 52232104534087) (lf 8121131061) (lf 117659421818926)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 62128917192783) (lf 8658002029)) (node (lf 11745222791) (lf 7852236853) (lf 119311441748167) (lf 3359035)) (node (lf 1270030489893355530) (lf 499765) (lf 1576312652513853518) (lf 3359091)) (node (lf 56628540137479) (lf 5973286983) (lf 59930565173291) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 132506252353741) (lf 8658034785)) (node (lf 936845489248239752) (lf 1396146674501730326) (lf 66526426882073) (lf 3260741)) (node (lf 990895282651873420) (lf 35737953509409) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 1384489) (lf 8560262142083443769480) (lf 1974385) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 14295916691) (lf 3162391)) (node (lf 29139004497941) (lf 66524279136281) (lf 1008925627905638600) (lf 3490135)) (node (lf 53328528744465) (lf 680003) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 15637881001) (lf 14027432139) (lf 64329148555315) (lf 868387))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 8855301943827363070096) (lf 16443482325) (lf 3359023)) (node (lf 118209782145171) (lf 864792845495992488) (lf 53332555767837) (lf 3539303)) (node (lf 1417379) (lf 47834057990151) (lf 66528037642281) (lf 11677319192)) (node (lf 7315234859) (lf 12322848423038629232654) (lf 134705476960436) (lf 126455514972206)))) (node (node (node (node (lf 1006706695) (lf 123158187999296) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 62127843418129) (lf 7315628093)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 118761685926086) (lf 3522875)) (node (lf 10537361555) (lf 4362575925) (lf 53332287299617) (lf 3342709)) (node (lf 100617059377319) (lf 7047159881) (lf 1630362445917274154) (lf 113260167282716))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 132505178546321) (lf 8657838145)) (node (lf 5570256915) (lf 101167352135830) (lf 66526963769417) (lf 3162443)) (node (lf 10335993998) (lf 11806492703664571351072) (lf 827491) (lf 3539325)) (node (lf 7046766631) (lf 12175202411205714526218) (lf 62129454063665) (lf 548899))) (node (node (node (lf 13624270987) (lf 14362230870) (lf 13624270987) (lf 13624270987)) (lf 132504104607919) (lf 6241820755) (lf 3244321)) (node (lf 116560313360530) (lf 35737953443865) (lf 1117015867454554312) (lf 3375457)) (node (lf 10625756967207516209168) (lf 11953940565911115726914) (lf 128108608413863) (lf 117657408552976)) (node (lf 3154485291) (lf 15906513101) (lf 1666395641519685682) (lf 933923))) (node (node (node (lf 43433863536651) (lf 16643981413) (lf 43433863536651) (lf 43433863536651)) (lf 3691405331) (lf 1761367) (lf 3506479)) (node (lf 118209782145159) (lf 4093992987) (lf 6241820701) (lf 3359083)) (node (lf 1876137) (lf 127007486189767) (lf 136905372803303) (lf 13825064984)) (node (lf 11879686315) (lf 113813078204559) (lf 66528305946681) (lf 136351119769646)))) (node (node (node (node (lf 2617434119) (lf 12885770304) (lf 2617434119) (lf 2617434119)) (lf 97318524510351) (lf 62128917192721) (lf 1711438234393477180)) (node (lf 82209907429036952849072136) (lf 16443220149) (lf 118211594469526) (lf 3440961)) (node (lf 1286173) (lf 4094009373) (lf 106390194929471083827036192) (lf 3424633)) (node (lf 100617059360903) (lf 15638012103) (lf 62129722712141) (lf 15369207836))) (node (node (node (lf 109962438189190) (lf 15369617486) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446957) (lf 8855446076609772716176) (lf 3326211)) (node (lf 12013707411) (lf 35737953558581) (lf 123709622509781) (lf 3440975)) (node (lf 10335993998) (lf 106115490054320) (lf 1876195) (lf 3441023)) (node (lf 89464347826477860678582280) (lf 13893197963) (lf 13577380161131920359472) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751733905) (lf 7852499029) (lf 3227941)) (node (lf 30238247673863) (lf 94300641436780481642561560) (lf 14832722075) (lf 3162467)) (node (lf 417827) (lf 1745101) (lf 127008761233574) (lf 126453501706256)) (node (lf 7181000715) (lf 1695823) (lf 66528306159669) (lf 100067235512366))) (node (node (node (lf 96216999387271) (lf 15435972710) (lf 96216999387271) (lf 96216999387271)) (lf 100617462112403) (lf 48934106488855) (lf 3391797)) (node (lf 48930482233367) (lf 172627352436762) (lf 15101304989) (lf 3285391)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 136904835915945) (lf 1875992)) (node (lf 12685025453) (lf 114363102445710) (lf 13872528070710125068344) (lf 117659958689846))))) (node (node (node (node (node (lf 1204359) (lf 12214681654) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 53331750412361) (lf 136905573990584)) (node (node (lf 11745222795) (lf 16107061360) (lf 11745222795) (lf 11745222795)) (lf 7852171315) (lf 12617996333166656897046) (lf 3506487)) (node (lf 1269787) (lf 4362575901) (lf 6510338135) (lf 3482023)) (node (lf 30239724199943) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 16643981336))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 132506252353743) (lf 1056865)) (node (lf 936828446616682632) (lf 31339772698647) (lf 66526963769431) (lf 3178821)) (node (lf 846763051944411276) (lf 35738222010417) (lf 15101264080) (lf 3187075)) (node (lf 8486285992611741450374) (lf 15638143177) (lf 110016382146554406048989228) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 12470512450370236071954) (lf 3547567)) (node (lf 14161240211) (lf 66524816023607) (lf 136904298930389) (lf 3342675)) (node (lf 53328528777233) (lf 106115490054320) (lf 57731273482311) (lf 85771570872336)) (node (lf 11879653513) (lf 6241787981) (lf 132506722107568) (lf 1876131))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 14832836821) (lf 3326247)) (node (lf 10256777027746147745798) (lf 136901614297257) (lf 120960373571738) (lf 3424615)) (node (lf 1859747) (lf 47834058006599) (lf 66527500755017) (lf 10469212184)) (node (lf 1417261) (lf 12322848423588720623686) (lf 112434528969722038816768052) (lf 123156980039726)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 53331750412305) (lf 7852630109)) (node (lf 13892706439) (lf 93091568025198314593337364) (lf 119311441748119) (lf 3391803)) (node (lf 10537361555) (lf 4094009373) (lf 1843297) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 58830516477995) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 868419) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 123709085556881) (lf 8658034753)) (node (lf 1204243) (lf 1396146124410372118) (lf 66526963769429) (lf 3293509)) (node (lf 8117414155484147122316) (lf 70922862469153) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 3288670247) (lf 1663051) (lf 62129722695761) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 14430134419) (lf 3490073)) (node (lf 46731190542357) (lf 35737953542169) (lf 1117015867454570708) (lf 3539287)) (node (lf 53330676293657) (lf 811075) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 15637749897) (lf 14832738507) (lf 64329148424243) (lf 1335402))) (node (node (node (lf 25839664226315) (lf 16108003440) (lf 25839664226315) (lf 25839664226315)) (lf 1466419) (lf 14832803989) (lf 3408175)) (node (lf 12282159239) (lf 1116994424628740264) (lf 6510321741) (lf 3211625)) (node (lf 1482915) (lf 56630151012359) (lf 108807456308923179341512744) (lf 12214255640)) (node (lf 4094042157) (lf 114912858300615) (lf 2039929) (lf 11677810734)))) (node (node (node (node (lf 1543626759) (lf 12885729344) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 62128917192777) (lf 1711438234930479196)) (node (lf 1187857) (lf 12685090997) (lf 118761685926038) (lf 3350935)) (node (lf 10537361547) (lf 4362575917) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 127005338443943) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 117661569302606) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 132506252353681) (lf 3162371)) (node (lf 5570453523) (lf 101167352037526) (lf 53332287234073) (lf 3244363)) (node (lf 1261718) (lf 11806492703664571285536) (lf 860261) (lf 3359103)) (node (lf 3825606697) (lf 12175328511995280900106) (lf 13577380161132188991568) (lf 1335363))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 7852433491) (lf 3293473)) (node (lf 1237015) (lf 66524816023593) (lf 1810643) (lf 3490145)) (node (lf 1335331) (lf 1679561) (lf 127558852821190) (lf 123154966773776)) (node (lf 7181017131) (lf 14027432077) (lf 1666395090623021106) (lf 1335410))) (node (node (node (lf 9731956875) (lf 16644874360) (lf 9731956875) (lf 9731956875)) (lf 7717969971) (lf 52232775721043) (lf 3522863)) (node (lf 963870385950048390) (lf 3422904347) (lf 6241755165) (lf 3391851)) (node (lf 1482925) (lf 113812943986823) (lf 132506789404873) (lf 14362001432)) (node (lf 12684992683) (lf 114363102478534) (lf 66527500640313) (lf 105565330604086)))) (node (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 123709085573325) (lf 1056863)) (node (lf 97316511015053) (lf 16443154581) (lf 1777753) (lf 3473729)) (node (lf 33537319477275) (lf 106115557138589) (lf 123709890961617) (lf 3449251)) (node (lf 127005875364007) (lf 13490512009) (lf 7315742797) (lf 126454307012636))) (node (node (node (lf 109962438246537) (lf 126457662455886) (lf 109962438246537) (lf 109962438246537)) (lf 35737416572945) (lf 1728595) (lf 3350935)) (node (lf 10403111059) (lf 31339772813337) (lf 136903762043093) (lf 3457359)) (node (lf 18143888220177) (lf 106115490054320) (lf 1908965) (lf 3473791)) (node (lf 11879653543) (lf 113263389532298) (lf 132506789224625) (lf 14362632278))) (node (node (node (lf 15944059559947) (lf 15033253984) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607913) (lf 14564368595) (lf 3309861)) (node (lf 47830433718279) (lf 106115288719541) (lf 1810587) (lf 3309923)) (node (lf 811043) (lf 1876173) (lf 1908841) (lf 9664544784)) (node (lf 90068884478223274941366282) (lf 44535523139655) (lf 7852679253) (lf 105564793733166))) (node (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 98968060313746) (lf 52232641470535) (lf 3359031)) (node (lf 48929945346057) (lf 172626681348122) (lf 14832803997) (lf 3375473)) (node (lf 1368103) (lf 127007486173319) (lf 136905372803273) (lf 15435874328)) (node (lf 11879686285) (lf 113813011087502) (lf 13872528070709319761976) (lf 123157516910646))))) (node (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 62127843434569) (lf 1121530463204868280)) (node (node (lf 13892706443) (lf 136355548954736) (lf 13892706443) (lf 13892706443)) (lf 4094107701) (lf 12617996333166656798742) (lf 3522871)) (node (lf 1946378259) (lf 532541) (lf 6510338127) (lf 3506545)) (node (lf 56628540203047) (lf 1035945575462789254) (lf 9150634525732254580904) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 123709085573265) (lf 1056833)) (node (lf 936845489248256140) (lf 1396146674501828646) (lf 53332287348761) (lf 3195205)) (node (lf 990878240020267148) (lf 35738222010401) (lf 1859683) (lf 3219847)) (node (lf 8486322021408760414342) (lf 14564270217) (lf 132507057627309) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 14430150867) (lf 3383707)) (node (lf 14161436819) (lf 31339772715033) (lf 136904298930377) (lf 3359063)) (node (lf 53330676293661) (lf 581699) (lf 57731273482279) (lf 10939924496)) (node (lf 15637815465) (lf 7315529805) (lf 1085497268139327664) (lf 15435874339))) (node (node (node (lf 112710479126669) (lf 868453) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320592) (lf 16443449557) (lf 3522857)) (node (lf 12282159251) (lf 136902151184565) (lf 1810525) (lf 3457383)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 66527500754985) (lf 286744)) (node (lf 3288703019) (lf 12322848423588720623630) (lf 136905641074869) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 113262583201856) (lf 89070240874630) (lf 89070240874630)) (lf 11142049619144025096206) (lf 62127843434513) (lf 7852630077)) (node (lf 113811198697607) (lf 12416622771) (lf 119311441649815) (lf 3440955)) (node (lf 10537361547) (lf 499757) (lf 53332555800657) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 1630362445917470794) (lf 105563585773596))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 132506252353737) (lf 8657969249)) (node (lf 5570224147) (lf 101717107859607) (lf 53332287332377) (lf 3342661)) (node (lf 990895282651824268) (lf 11806208974138999439392) (lf 15302680738) (lf 3441021)) (node (lf 3825541159) (lf 58829174317131) (lf 62129722695729) (lf 12885426211))) (node (node (node (lf 10403045515) (lf 14362165334) (lf 10403045515) (lf 10403045515)) (lf 132503030849705) (lf 117661972979858) (lf 3293467)) (node (lf 99516339626131) (lf 66524816023605) (lf 1117012018962530504) (lf 3318163)) (node (lf 53330676293649) (lf 598083) (lf 1612345848116068390) (lf 9664225296)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 1666395641519816786) (lf 16107044899))) (node (node (node (lf 43431850270727) (lf 933989) (lf 43431850270727) (lf 43431850270727)) (lf 3691421747) (lf 16443416725) (lf 3440943)) (node (lf 14429642887) (lf 1116998273120764072) (lf 53332555702301) (lf 3309929)) (node (lf 1417385) (lf 56630687883271) (lf 108807751456828358694338600) (lf 12885426200)) (node (lf 7315267629) (lf 114912858300559) (lf 66528306077785) (lf 131953073193006)))) (node (node (node (node (lf 2617368583) (lf 15369502784) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 53331750363153) (lf 1711438234930479164)) (node (lf 44532435656719) (lf 16443187381) (lf 972895731106496662) (lf 3375425)) (node (lf 1269907) (lf 4362575901) (lf 106390194929471084095537184) (lf 3375481)) (node (lf 100616656707719) (lf 14027399367) (lf 1941613) (lf 123155772080156))) (node (node (node (lf 92368641532038) (lf 123159127523406) (lf 92368641532038) (lf 92368641532038)) (lf 62125695688721) (lf 8265082710607389065360) (lf 3187075)) (node (lf 10134659219) (lf 100617260679318) (lf 66526963769369) (lf 3342667)) (node (lf 1261710) (lf 11806492703664302850080) (lf 893029) (lf 3383707)) (node (lf 7046832169) (lf 13893214411) (lf 13577380161132188991536) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 6241853525) (lf 3178789)) (node (lf 30238247673875) (lf 66524816023577) (lf 14832787611) (lf 3514795)) (node (lf 319523) (lf 1745097) (lf 127558852821158) (lf 9664503824)) (node (lf 3154468875) (lf 15906611405) (lf 2007157) (lf 16643981347))) (node (node (node (lf 96216999387275) (lf 15435907174) (lf 96216999387275) (lf 96216999387275)) (lf 7717937171) (lf 52232775721031) (lf 3162419)) (node (lf 31337759301653) (lf 172627352502314) (lf 15101305045) (lf 3457387)) (node (lf 1876141) (lf 127008023060679) (lf 132506789404841) (lf 15033171992)) (node (lf 11611234445) (lf 936862535504150670) (lf 13872528070710125199448) (lf 12214362166)))) (node (node (node (node (lf 9597689991) (lf 12885835840) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 132505178595533) (lf 25636634718)) (node (lf 114908697059469) (lf 1499191) (lf 53332287348821) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 123709823844560) (lf 3473785)) (node (lf 127005338427527) (lf 14564335817) (lf 7315742765) (lf 10469851164))) (node (node (node (lf 1138699) (lf 13825294414) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 63227757764691) (lf 3416479)) (node (lf 12013723795) (lf 66524279136309) (lf 123709622509769) (lf 3490127)) (node (lf 35736342732825) (lf 12953551032) (lf 1941733) (lf 3506559)) (node (lf 12416524455) (lf 1679437) (lf 132506990739664) (lf 15033172003))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 14832804051) (lf 3326245)) (node (lf 47832447000599) (lf 136901614297269) (lf 1728715) (lf 3342691)) (node (lf 1368227) (lf 1876181) (lf 66528037642343) (lf 131951059927056)) (node (lf 96218878664843) (lf 52232238784587) (lf 7852679221) (lf 11677491246))) (node (node (node (lf 11745239183) (lf 16107044970) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 52232641470487) (lf 3408183)) (node (lf 48932092846103) (lf 1548349) (lf 14832738461) (lf 3408241)) (node (lf 30239724216359) (lf 127008023044231) (lf 136905372803241) (lf 868376)) (node (lf 15906250925) (lf 1712209) (lf 136904835801273) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e3aa82370fc9 0x223611b82430fb9 0x22343a482350e99 0xd1c1a6854a911b) (w 0x55c0ae854c911f 0x224e1cf83609123 0x22561fe839707f1 0x1b8244bc88d0b75)) (q (w 0x1c7433748998e6e 0x218a44ec6e51137 0x1df244fc85b0abe 0x1cdc34b48a1896e) (w 0x217c25b87809147 0x191435048a5910e 0x21f4450885a8d43 0x229e38e871a9143))) (q (q (w 0x1c7438048a98d36 0x90c19b48ab8e36 0x22be39b866a915b 0x187a458c55f0bed) (w 0x1c5a459c6470e6a 0x1c6c2fd48b58e6e 0x1cdc36948b78c82 0x22ee39b87349173)) (q (w 0x146c45ec61f0da6 0x152c44c8716917f 0x1a2a460c55f1162 0x106c3ad48c38e6e) (w 0x190c37348c590f2 0x1c5a464c551118f 0x232e30f88bb9176 0x228c33548cd9162)))) (q (q (q (w 0x22d645a867c8cd7 0xaca467c4b70ee9 0x7042c448d18572 0x235601183fa91a7) (w 0xfec46bc3cb1125 0x236e39b86fc91b3 0x187c2dd88dd8e6a 0x23860c3821091bf)) (q (w 0x1dda471c8af0df9 0x1cfc30f48e58956 0x23a618287a091cf 0x892475c17d056d) (w 0x23641fe48ed8122 0x225e2af889691b3 0x16ea477c1d90425 0x1c9433b48f18bea))) (q (q (w 0x19de0b382790cae 0x161a479c0f10275 0xcc247ac39b0aa6 0x84433588f7860e) (w 0xc2c30b48f9846a 0x170247dc6210bc6 0x16da47ec5c507a6 0x126247fc2310ad6)) (q (w 0x1b82480c397073e 0x22ac2db490391b6 0x18842cc855f0bfa 0x241e4618696920b) (w 0x235a484c5730b81 0x6742ab490b88ba 0x1fd440c8573121b 0x243e410881d0fba))))) (q (q (q (q (w 0x4da488c4250a49 0x1ef400749138122 0x1eb4042800e922b 0x191c39449178fb6) (w 0x246e36b86d49233 0xd0a35ec7050d79 0x10bc292491d84ba 0x1afe36b86be923f)) (q (w 0x190434049218ce6 0x1cac39686989247 0x249e396868c924b 0x3a494c7b1001d) (w 0x7ec19047c18f82 0x24b619f83431257 0x197c1a9863d0d5d 0x24c62108360925f))) (q (q (w 0x24c2499c37907e9 0x1cec30f493189f2 0x24d61dd880e8e77 0x19c249bc19d0441) (w 0x1a7410a89398c86 0x1f0404388369277 0x20d4043800e927b 0x24fe49e85050f7a)) (q (w 0x25062838509108d 0x2443f2493f927e 0xae41554943906e 0x204c2828810928b) (w 0x20d404887e2928f 0xd824a4c9430a0a 0x205c407894b883a 0x1f163e2800e929b)))) (q (q (q (w 0x464007494f86c2 0x14243de8951822e 0x255639b867c92a7 0x1a5a4abc8a90bf5) (w 0x256e155895992aa 0x1b1a364c71d0d91 0x1eb4007495d8e6e 0x19c4382873c92bf)) (q (w 0x258610a86718c3e 0x85433ac6450ce9 0x25960ef822292c7 0x21524b3c2450681) (w 0x25a640887fb058a 0x202a4b5c19d056d 0x25b63fe87fb094a 0x1caa4b7c95d0da5))) (q (q (w 0x228c36349718e5a 0x1a2439386588d8f 0x13dc1b0468982ce 0x25d6043813692e7) (w 0x88a4bbc24502f5 0x1ef40bd49798122 0x1a941a947bd9096 0x59c31e865e92f7)) (q (w 0x197e04281368c7b 0x12524bbc24b12ed 0x21c494497d889a 0x57c0b182b692ff) (w 0x260e042813a9303 0x4ea4bfc97f101d 0x249c33f49858122 0x262615682f9130f)))))) (q (q (q (q (q (w 0x4d249dc93b0669 0x2636073898b822e 0x1ae24c7c117001d 0x20824c8c6d30e6e) (w 0x21324c9c6270c42 0x218a4cac8510ae6 0x1a024cbc6250c42 0xf3429146819136)) (q (w 0x266612c83409137 0xac24cdc6230f01 0xd824cec15f02c6 0x267e29183f5079a) (w 0x6744bb82910561 0x6741134977933a 0xfe41c38059133b 0x1cd24d0c08907f6))) (q (q (w 0x228e30f83351146 0xc143ce49a3862e 0x269e18287a2934b 0x9242e181f90441) (w 0x157c2a749a9884a 0x240e48185ba9357 0x25fa4d6c7a9001d 0x3a4d7c953022e)) (q (w 0x1ee400749819302 0x26c6294885c8f73 0x161a0d2c15f0349 0x26ce2e185c10742) (w 0x180a39fc6d70e7d 0x17124dac53d0a82 0x1c0a4dbc39f074a 0x12943f947038c86)))) (q (q (q (w 0x15d41d549b98fc6 0xd6c21d43ab8846 0x1cdc379443b86ae 0x17f24dec7171377) (w 0xfea4dfc5b51156 0x76417d49c186fa 0x5d417649c38622 0x8cc19b49c582de)) (q (w 0x1c3e38e870e938f 0x1c2a379c8db0de5 0xf4c2d447378e6e 0x5cc0e585c50b82) (w 0x1bce37985909393 0x3a4e5c1c304c1 0x249419949cd811a 0x1cdc37e49258c32))) (q (q (w 0x1c34396867e939f 0x186448c870a93a3 0x187413a83110ba2 0x274e14a83209233) (w 0x3a4eac7170bf9 0x16a24ebc0ef01d2 0x157c4df49d98a7e 0x1c624dfc61d0b32)) (q (w 0x5343ba49db92e2 0x277e34082a693bb 0x278613a81d9042e 0x278e2ea847d0aa1) (w 0x195c4f2c7250c69 0x17ea4f3c1670002 0x23449e49e9896e 0x27ae396870c927b))))) (q (q (q (q (w 0xaa24f6c7370e2d 0xaa24e8c5d113a2 0x1c5c33f85fb08f2 0x1c2c38686470c7e) (w 0x22d42fd44798c3a 0x174c23f84750552 0x85a23cc61d08f2 0xb2c3bb447f83b2)) (q (w 0x1c3439686e293df 0x1ff44f7886293e3 0x27ce161877493df 0x27d6109866b0669) (w 0x27de30e8233060e 0x18d631b86350001 0x1cba31bc397070d 0x25c437f48b7916e))) (q (q (w 0x27e601583fa8dff 0x11e24fdc5d70c2d 0x174a4fec5d90596 0x45c3e049ff8bb2) (w 0xaac45a85fc9403 0xff431b83f8916b 0x78a501c3bb0c6f 0x1cb43364a0583e6)) (q (w 0x1dd2504c68d140f 0x27cc1994a0b85ae 0x89c5028224941b 0xb0c1628784941f) (w 0x241e48382fa9423 0x974509c3210679 0x285e0b78171142b 0x210a50cc1d90fe5)))) (q (q (q (w 0x1fe250dc8610a0e 0xd8250ec7fd0a0e 0x9d417e4a1f8846 0x288e0c382169443) (w 0x1862322c6450d25 0xb2c4f446938bb2 0x28960c3855093d3 0x1a0a513c08d0271)) (q (w 0x176423c4a298c86 0x141441a447984ea 0x157c4ea4a2b906e 0x106c11b85ba93ab) (w 0x28be2eb85d0945b 0x1dca35cc8db0d71 0xb2c3ba48db8596 0x28ce03582129463))) (q (q (w 0x4d2515c9411455 0x25641544a358182 0x281c3864a378666 0x1c1638286f6940f) (w 0x28e60fa81fb0445 0x69c51dc1bd0445 0x28a651486e6947b 0x1bd251fc27505f1)) (q (w 0x141c3dc4a418e5a 0x108c1fd4a438f82 0x291e5058332948b 0x84a524c64505ed) (w 0x21c4e648e391c6 0x16fa3d6c7ad143a 0x141c41e49cd8b2e 0x1c943604a4b90b6))))))) (q (q (q (q (q (q (w 0xd4c22186a50d83 0x1c3437289e2949b 0x19b4337863f0c82 0x1c94359470d842e) (w 0xd4c1d986a50d67 0x24c627b893093c7 0x147a527c5210a4a 0x2444d64a51884a)) (q (w 0x15742fe4a53811a 0xe9c0554a558b8a 0x22b630e88ac94af 0x1d7a52cc2290b71) (w 0x8d452dc7ef0466 0x223452d4a5d840e 0x297e0be82aa94b7 0x1802530c5990c35))) (q (q (w 0x225c2dd88210aba 0x299622584e494c7 0x108420e836109ee 0xfd404689af12fe) (w 0x203c4a3881707fa 0x4da4d7c8110a12 0x142440789af07e2 0x117428f4a679022)) (q (w 0x2544272894714ce 0x299e3d889af005a 0x13945338a35089d 0x1ec44d7802d12a2) (w 0x299e1cc8524946b 0x13dc27c83610842 0x203c4a38817146a 0x26be4d788110a12)))) (q (q (q (w 0x208251ac2cb1041 0xd84262876f13fa 0x205c1f683730a3e 0x27f6284880f076e) (w 0x29a604680290275 0x68c4fe81c10aa9 0x14bc26c89470352 0x138c53488170f62)) (q (w 0x9d4284880f135e 0x244c408881f0fea 0x142440789af09c6 0x39c09a49fd9022) (w 0x29a400789fd14d7 0x203c4d783bb09c6 0x26be3d888110a12 0x12541b884bb06c1))) (q (q (w 0x138c09d49fd8936 0x29b61cc838494d3 0x29c624d8a6f892a 0x3c4539c9510269) (w 0x154253ac9af0f62 0x1bd4372859507c6 0x19b4337863f0c82 0xf8e29481d9042e)) (q (w 0xb424d84e10275 0x1bd64d780250052 0x29d253bc5990b71 0x1c743724a758dea) (w 0x29e607881348dcb 0x29ee0d281bf0565 0x253253ec37907f9 0xd824a6c80f0842))))) (q (q (q (q (w 0x13dc28f4a7f89f2 0x2a0e188878e9503 0x126a542c4bb0a41 0xd82543c029005a) (w 0x240424a8a8988ca 0x14a42a84a8b87a2 0xd8c1bc86e71032 0x25fc34183fd0c86)) (q (w 0x2a2c06a80e9055a 0x139440f881b04ea 0x1ec440b8a8712a2 0x29d43fa89af02fa) (w 0xde40d446e787b6 0x2a1c1fc83f50122 0x1b9c53a89af0f62 0x2a2e04883f88dcf))) (q (q (w 0x206434185291191 0x3541b18377055a 0x5f425f84950926 0x25cc53a87f5135e) (w 0x207c27c881b04ea 0x204c543895109ca 0x205c373880f0a0e 0x29d43fa89af0f62)) (q (w 0x278404287dc8dcf 0x1ac01282cb1252 0x130409d876f1042 0x1fd44d7817d091a) (w 0x1384226852114ea 0x1b9c40f881b09aa 0x2344bf49e1935e 0xb41fe497f901e)))) (q (q (q (w 0x141c226897f101e 0x26bc37389e11026 0xff4248813a951b 0x11344bf8a8d12a2) (w 0x27844098507101e 0x1b9e4d787b10dce 0x275c4f0c1170275 0x1ec41118059001e)) (q (w 0x69c0de86e7135e 0x26bc3d883790352 0x4ea546c02d14ea 0x2a3e3d8802d12a2) (w 0x20820d4ca3d0351 0x28f62eb85d90c02 0xd84548c4f70a41 0x1641dc81a906ee))) (q (q (w 0x204c54789d7091e 0x205c546880f0a0e 0x1b9c53a89af0f62 0xfcc53741a9805a) (w 0xb4029800f089a 0x235c44d836094df 0x29bc1bb84950976 0x141c40989d7089a)) (q (w 0xfcc029880f001e 0x1ec440b802d0352 0x126a0d4c6e7135e 0x6a44d7844d01d2) (w 0x124a44dc7b1001e 0x141c40984bf09be 0x24d44d786e70352 0x24d2537c89b0dce)))))) (q (q (q (q (q (w 0x12ec24949358a0e 0x205c1dc8361088e 0x204c53781a9135e 0x6a6373889b126a) (w 0x6a2373c90b0931 0x71c2c341a98dea 0xd8237ac5bf0b86 0x1fd244dc4bb097e)) (q (w 0x242e15c82cb056a 0x84249ac37b0935 0x131c1b049af8d02 0x27b64f685fa94df) (w 0x29a41f784d90a45 0x126c226897e94eb 0xf6c1f98a75128e 0x5bc1774a7594d2))) (q (q (w 0x204426f849a951b 0x2a3e53a880f0a12 0x9b413a82b70fe9 0xf341e585229527) (w 0x113424a889b152b 0x205c5478027001e 0x204c53480530f62 0x203c28488110a0e)) (q (w 0x226c24c4a6994ea 0x191c38585ce94eb 0x17ec40c87170a52 0x206c29785d90ab6) (w 0x1ec440b861d1216 0x127421e881f0352 0x126426088210ede 0x2341fe470b8936)))) (q (q (q (w 0x25fa547c4e512a2 0xfd41fe894d0896 0x14244078a8f101e 0x29a43d8870b1022) (w 0x203c4bf83fc8e17 0x204c24d8507089a 0x1c2e534870b128e 0xd8254bc94d07e9)) (q (w 0x126c4808a9988be 0xfd4385881707a2 0x29d254dca69101e 0x2a6c283881309f2) (w 0x2a5a53ac70b102e 0x251c284880f09ee 0x29a43858a751022 0x182414b85ea8e17))) (q (q (w 0x151c2c84a758c02 0x19b437b85b70422 0x191c31f86430dfa 0xbec345868d0d22) (w 0x76430e83110b32 0x1a2c54982f88c7f 0xc442fd87170c8e 0x2084485881f0bb2)) (q (w 0x125424e84c10ede 0x29fa321c1a90c3a 0x135424a468b89ee 0x13e41b0870b0732) (w 0x22da37bc81709ee 0x208430c890b0956 0x1dbc40f8a75147a 0xe6427381a90c3a))))) (q (q (q (q (w 0x1bdc408870b0736 0x13dc27c83610622 0x148c27d878f102e 0x22de06181348def) (w 0x223431f4a93856e 0x2a5e25585fa8c7f 0x18fc3ee4a9b8bb2 0x9a40b782668c7f)) (q (w 0x223430e8a6284cf 0xae42ae81ce84d3 0x9d40c382a70a9e 0x5c413e82b70fea) (w 0x1c2c1b181a90f62 0x17642fc41cf903e 0x20842af890b14c7 0x1c6c0e785850c02))) (q (q (w 0x191c320867d0dc2 0xe413486fd0e02 0xffc40b861d0ede 0x207c40c881d072e) (w 0x15411382670fba 0x1c2c1f887b1001e 0x1bdc21284270352 0x27f422484610276)) (q (w 0x205c1bc837b0976 0x107438583f1129a 0x18fa01cc6f7101e 0x20641c38003141e) (w 0x6a640d81a90f62 0x1e3c0d4837d12a1 0xe409d81050222 0xfc42138425103a)))) (q (q (q (w 0x1bdc1cb87b1101e 0x138432140398e16 0x204408281110f1e 0x14820d4c0390a12) (w 0x20440d484e50916 0x1c2c53480390a12 0xe41e889728073 0x1c2c40b86f7072e)) (q (w 0x1ec41bd8a728073 0x1c2c4098507101e 0x4da01cc039128e 0x73e04381a98232) (w 0x204c283880f13ae 0x206a133c0390f62 0xaa2134c8190a52 0x18fe17b8449930e))) (q (q (w 0x28f440d85291231 0x13ec3c784e7103e 0x124c1cd83771032 0x226c07887f509aa) (w 0x205c27b84f906c2 0x275a320c2670072 0x1482321c0390f62 0x205c27283b91136)) (q (w 0x464321864104ce 0x148413346438c86 0x190c01c848d0c82 0x153c51482aa84cf) (w 0x190e2ae86088c83 0x72c2c246478572 0x182233ec6010c0a 0x15409b46e1838e)))))))) (q (q (q (q (q (q (q (w 0xfbc09b46f7844e 0x251c26c84e30a46 0x99c4088509101e 0x13844bf813687df) (w 0x204428480390182 0xac4a8470184ce 0xfd2385c4e5151e 0x13e44a6836114ce)) (q (w 0xfbc380870b09ee 0x20444a38509101e 0x205c3d8803904ce 0x99e210894a8073) (w 0xfd21f7c09107f9 0x29ec15b4701884a 0x39c09a80c30e17 0x1da63b4800e8e37))) (q (q (w 0x11223d8c2290685 0xd02224ca2104ea 0x99448cc343052a 0x2924a3c17102ea) (w 0x1d4053825b0076 0x44f286a49297 0x9cc4f346a586a6 0x240c2a6494d84de)) (q (w 0x240e30e855f030e 0x3a4a8c45f0a41 0x70c176416982d2 0x27961a0833f130f) (w 0x29d24fec42f06c1 0x4da507c6010a82 0xf442904a2980ea 0xd6c2678a3d8a4a)))) (q (q (q (w 0x28245104a6786aa 0x4dc05e81389443 0x212c284883a94d3 0x1ee4284891494e7) (w 0x24be497816694f7 0x2a3e1a181fb067d 0x2a76291839f0a41 0x2a7e41f8509109d)) (q (w 0x2a863a985090ea1 0x2a8e3f085090fc5 0x2a9642885091081 0x26be0c389af0559) (w 0x2a9e41f850710b9 0xe0a554c0c101e9 0x106c28d4aab8732 0x1c1e36b8706955b))) (q (q (w 0x25661548959066d 0x148a557c27b0565 0x22ec2fd4ab1885a 0x2ace2ec88bb8c3e) (w 0x40a55ac8bd0a2d 0x125255bc03305b2 0xc5c1994ab98982 0x255c1994abb8c4e)) (q (w 0xf5c2d449578c5a 0x2af62cc858e8b53 0xe76010839d0075 0x15cc2e24abf8392) (w 0x121c4b7851a9583 0x2b162ae85c49587 0xcdc2fe8ac78452 0x13145374ac985ae))))) (q (q (q (q (w 0x27f621589fc94df 0x17142df81ff0b51 0x17042d383609597 0x7c01d4acd936e) (w 0x126a00fc0ab014e 0x28ec1134acf86f2 0x15c02783f89477 0x1c1e38386d495a3)) (q (w 0x2b4e2b084150b69 0x16d256ac111026d 0x43c3c54ad78816 0x15dc2ab4ad98282) (w 0x101428d4adb8332 0x2b7e0de81a495bb 0x121c30f873f0d95 0x1ce430f473f86d2))) (q (q (w 0x2b8e2788ab495c3 0x1ce2572c4b70ed5 0x1cae30f872b0e5a 0x1abc1a947398c2a) (w 0x2b9e0a6876a8d5f 0x1462574c0870275 0x22e428a4aeb87fe 0x129c3b547358e6a)) (q (w 0x1b2e36b86ca9173 0x187c17e86450e81 0x22c445585b495db 0x2bbe3f587ef0abe) (w 0x1d04343c6a30d0d 0xb2c578c61f0552 0xc443c54af381be 0x2bde1ff85b495eb)))) (q (q (q (w 0x2be6249802b0929 0x2bee1fc802707e9 0xbe257ec8b90fc5 0xac1fe4aff8622) (w 0x2c0e15c83429603 0x186a39ec73d0c3d 0x1b5636a86d70e62 0x124a398c6870559)) (q (w 0x124a582caf9070a 0x2bec1c34b07893a 0xb943044b0987ea 0x2c36260867c9617) (w 0x147a587c4c10a3d 0xa40d24b11893a 0x187a589c2b10566 0x157c2a548dd91ba))) (q (q (w 0x2c5e06082b2962b 0x15ec58cc1990aad 0x1aa635483529637 0x2c762da86ff0c29) (w 0x15542ab802d0705 0x2c861be855a963f 0x234e2aa88d30ab5 0x1a36346872d15c1)) (q (w 0x15cc3004b2385f6 0x1ea63d489d6964b 0x18624ebc1c10b09 0xffc2914b278bae) (w 0x1ab635683529653 0x152c2a881b30ae1 0x1cd639a861e9657 0xbe2596c4bb1609)))))) (q (q (q (q (q (w 0x22f428c468d8d1a 0x148c2328524917b 0x2cc61bc8492965f 0x1532599c5730b7d) (w 0x13c09c4b3582fa 0xb5c4ab4b37826a 0x2cee1b183e89673 0x181259ec2c3066d)) (q (w 0x58c13e4b3f85c6 0x68e0af81a284fb 0x14ba2f5c5410bd5 0x5840f0452f82ca) (w 0x78e0b081e283c3 0x23d20d3c15f034d 0x15042f448f58a7a 0x160e29e85828bd3))) (q (q (w 0x16222c2c53d0b09 0x14f42c345898a7a 0x296e1918a5a8b0f 0x2812529c08714a5) (w 0x5640ee4a0582c2 0x22c631488b083bb 0xed22b6c5350ad9 0xd241d943b58692)) (q (w 0x15be29a856e8767 0x17922b8c5350ae1 0x56c13c45e58a72 0x6360ab818c84f3) (w 0x11122d2c5370b49 0xd2c22144458696 0x6460ab81908887 0x14b20c7c157031d)))) (q (q (q (w 0x574295452d82ba 0xeae1b983aa8a57 0x23fa4f4c62b13d1 0x18a446048ff8c52) (w 0x263e3ec898e9183 0x19da556c62f1559 0xce44bb467782b6 0x242e16b890a92ef)) (q (w 0x2b0a47cc63111f1 0x189c4d14ac38a0a 0x18e631c80009683 0x59a000c63b0001) (w 0x19640b3463b8cae 0x196632d81668caf 0x6ea0b3c65d02cd 0x19ec14641bb8cce))) (q (q (w 0x196e3538352851b 0xe521a9c6ab06a5 0x1b4428543958d62 0x187e3a0861e8a17) (w 0xe52146c72d0519 0x1b5c32643958e3a 0x6ee35181ba8c9b 0x192a32ec7250db5)) (q (w 0x1c94330464b8e4a 0x195e39386568cc3 0x196232dc7270cb5 0x1c5435446598e2a) (w 0x198e37d86628ccf 0x193a1a9c6fb06a5 0x1b3c32a464f8d9e 0x18e636786388cab))))) (q (q (q (q (w 0x199233dc6cf0d59 0x1a5433c46658d2a 0x634a80008cf3 0x3a0afc15f001d) (w 0x594007416d82da 0x5560aa800e82cb 0x3a0b0c161001d 0x5ac007416382c6)) (q (w 0x1a563da800e82d7 0x3a351c7c9001d 0x1f4400746a78faa 0x1aae3c4800e8d53) (w 0x3a356c7d9001d 0x1d1c00746b18f9a 0x1e003817a801f 0x5ea005c00b02f5))) (q (q (w 0xd34296400d801a 0x14ae1a6852a82f7 0x14aa0bdc53302f5 0x14ec297452b8a66) (w 0x14be0e088f48a5b 0x23da367c9411291 0x18a444b46d18c4e 0x1b6e00189a08daf)) (q (w 0x171237dc5990b69 0x27640ff816f0b0e 0x17e238ec6f50e2b 0x1c5c2db8617064a) (w 0x2b84459870312e2 0x11744a847258e7a 0x2c00381628e4f 0xe3e1c7892e8e5b)))) (q (q (q (w 0x22c23a0c33f0fb9 0x159c497474793b6 0x2bd430c47898aca 0x14060870a8f6b) (w 0x1f3645986968f93 0x2c223e8c8dd0b71 0x41409b47d5876e 0x7fc4ec47d980d6)) (q (w 0x1cf244bc5bf0b8a 0x1fb43f78abd0e0a 0x23de18a863c91eb 0x43c09b804b024d) (w 0x252618f83409283 0xcda4a8c8dd0b69 0xa6406949a18f9a 0x4d4093812b016e))) (q (q (w 0x276e2818ab08533 0x2aea57ac6ff0c2d 0x22a42fe4b43827e 0x1c4d64b45866e) (w 0x5f42ac4b47801a 0x24ba5a4c3630aba 0x39c1594b4b83aa 0x2d3e2b98aca969b)) (q (w 0x1fba468c26d11a1 0x16643e84b518b32 0x2d4e0de82b08fa3 0xd025aac37f0935) (w 0xfa25abc22905fe 0xcfa1b6c06f06da 0x1f341994b598572 0x2d762cb85c296b7))))))) (q (q (q (q (q (q (w 0x2d044b882290c36 0x8a45814b4195c2 0x25ce3f4897296bf 0x24ba5b0c0df0909) (w 0x23ec2b4856b03da 0x1ca42da85b90c2e 0x16645774b638dfa 0x940af4aef8bb2)) (q (w 0x2d9e2eb85ce96cb 0x1bc25b4c67b0ddd 0x1bb42b64b6b8002 0x2bbc3f74b6d8cae) (w 0x2dbe03c813895df 0x14a445889bd1579 0x3b409c49bd8bb2 0x2dce4b9852096e3))) (q (q (w 0x96412e831d168d 0x2d1e3f48343067e 0x1ac5bac0d50271 0x168c2d0892e96ef) (w 0xd0c11485ba96f3 0x9922f8c2b90be2 0x2dee1a1833f03f6 0x1bf438b85f10bf9)) (q (w 0x4d22f8c7170bee 0x2dfe0828b7d81aa 0x121a5c0c52d11a5 0x24ba5c1c3e916ee) (w 0x185c2b2859d0b3e 0xcfc58f82ff0fd6 0xb642fb87dd0aba 0x1ca415c82d705a2)))) (q (q (q (w 0x1f9c45988bb0e2e 0x1fc42ec87a70fbe 0x45c4d642d98fe6 0x2e1e2728b858232) (w 0x2bbc46983ed06fa 0x14b416c842515df 0x114429183ff0fda 0x12743f887f312e6)) (q (w 0x2dcc3b584bb08ba 0x185a16cc7e906c2 0xc1c4ab4b8992e2 0x14b45774b8b85ae) (w 0xffc55184250fda 0x148c24e84bb08ba 0x1fa41b087f10a42 0xb6616c87f312e6))) (q (q (w 0x18124b9c573163d 0x2bbe30c82b90bae 0x2dca5c6c3071145 0x1fa41b082d9098a) (w 0x2e3e262852096e7 0x1f225c8c2e30c11 0x8a41a047c9818e 0x4ac05c80d29727)) (q (w 0x9c24d4b95825e 0x1cd62058734972f 0x17dc5ccc1b90ad9 0xd6c2694b9b9176) (w 0x2e760a6833289a7 0x15ac2dd81b50bf1 0x2e862cc8614973f 0x27322d2c6f90b49))))) (q (q (q (q (w 0x97c1a046f98aba 0x2e9629685549747 0x17125d3c3770aa9 0xa940c64ba984be) (w 0x17f40d88013054b 0x15941ca83e90a9e 0x1f9c3318353080a 0x4e45386e50fbe)) (q (w 0x19ec0b383150e81 0x6e42b282ff050e 0x2acc2fb86170572 0x4c36184450bb2) (w 0x1f7c3f3859709da 0x2b844b888a70f4e 0x2bc22988e70d7e 0x1cec3648481090e))) (q (q (w 0xf0c1f241b186d2 0x1bc0004395878a 0xfa41f287490086 0x1f7c2df83ff0866) (w 0xffc37a46638f4e 0x23a0c5430fd2 0xfa41f28043002a 0x2eac33187409757)) (q (w 0x26e42438481015e 0x1f7c3d387e306d2 0x17dc2ae85650d5e 0x4c36184450bb2) (w 0x114c05781b1072a 0x229c35f8481090e 0xda439d88e70d92 0x1f8c3f987df0fce)))) (q (q (q (w 0x44409940139372 0x11145d586c48267 0x6c62408487015e 0x111639d88a71735) (w 0x4ce06a806b0265 0x111632d86ed0889 0xd94243813307d1 0x17643c58445080a)) (q (w 0x1f9c3f884f109da 0x26e43f187f30fbe 0x1cec36480130b56 0x4e27488e70d7e) (w 0x4ce2fb8b990bf5 0x185a32dc65b0dda 0x59c2d185b903da 0x1b7429585d10502))) (q (q (w 0x2e7c2fb85690cf6 0x229c38785d91566 0x1c0c57089710e76 0x18342fb46638e7a) (w 0x17645b147418b6a 0x79c47d816696c7 0x16e45b1817b0b22 0x1f7c3f387ed0b32)) (q (w 0x25c452088b30f4e 0x1fbc39e870315c2 0x15a433d855f0dba 0x13b427487410ad6) (w 0x1cec45387df0fce 0x1fbc205873d0e06 0x2e660a0876a8e83 0x9b415182b30fb5)))))) (q (q (q (q (q (w 0xa8e15c80d50ba6 0x1fcc4dc80130e81 0x173c05a84428027 0xc7400547418ba2) (w 0x2d1c19f825d04b2 0x146c57387dd0686 0x176415c8445080a 0x1f7c3f387e91566)) (q (w 0x150c2d588e71236 0x13a427687f30fe2 0xcd2573c4f10f16 0x59c18a861703de) (w 0x97c1a14315859e 0x1d2418a87dd168f 0x1e9c3f3840d0a22 0x10c1da43158572))) (q (q (w 0x14a41dac3e907ca 0x1b0418a87410a8a 0x199c33d897b0d6a 0x17642fb85670aca) (w 0x1a843ef87e71566 0x1cec453870f0c3e 0x239c35f8ae112e2 0x1fbc18ac4e909da)) (q (w 0x1f9c202840b088a 0x176427484ed0fbe 0x2b9c18a87ea888b 0x4c3f884730fe6) (w 0x198c2cc8b62862b 0x111418a87ef1162 0x13b427487f10bb2 0x1fcc3d387df0fce)))) (q (q (q (w 0x229c459801308e6 0x3cc5aa40138e76 0x111622689ac862b 0x163a2a2c3630931) (w 0x4a1e4c3c90786 0xd12009c7f315ca 0xd1617f87dd04be 0x1bc2151c2a30909)) (q (w 0xc9c1a245678c7a 0x25c445d86190572 0x17643f8434595c2 0x10343a48ab5068a) (w 0x1fbc473891b0a2a 0x4e00987f30e6a 0x1e2a1a2c5d91741 0x2b9400946639732))) (q (q (w 0xe6c2ab40138fe6 0xdfc24c46678ab6 0x134e1aa84d295cf 0xaca5aac697066d) (w 0x27f42914b638186 0x1f943f4835b1737 0x13ec3da4b9f8026 0xe9444b47b589ce)) (q (w 0x2e7c16c842f0a3e 0xd0216cc0130fca 0xc1c3ee8b2914b2 0x1fbc2cc861705fe) (w 0x176400987e505b2 0x2b844b887f30fe2 0x1ed43f6873d0e06 0x4c3f28ae112e2))))) (q (q (q (q (w 0x4e3f987f10bb2 0x186216cc5970b8d 0xda424347b58be6 0x2a165428b9a94b3) (w 0xcca5cfc55d05b1 0x15d444b4ba1860e 0x35452c4bad86aa 0x2ebe31e871294b3)) (q (w 0xd825d8c1110f15 0x77227ec4ff09fa 0x2b9a0eec6590cd2 0xe6c53a466981de) (w 0x1d40a5874895cf 0x4d409b87a90ed6 0x1acc4bd4bb38fc6 0x2da42b743b5876a))) (q (q (w 0xe4c27484ed176b 0x16e428c851b036e 0x239c381891b0b6a 0xb8c19e4bb78e7a) (w 0x102c2cc8bb69773 0x18342c74bbb8fde 0x29d424584e4977b 0x225c58f835b079e)) (q (w 0x15cc2aa8bad0b7e 0x11842724bbf8a5a 0x12741d68b2514ea 0x1af448d851b07ca) (w 0xffc2b9873d11ce 0xb41b18b85177e 0x1fa42b985570aaa 0x14b43f2801307b6)))) (q (q (q (w 0xc4436a85189783 0x2f045dd46d589e2 0x17b43ef87e70a86 0x2eee3f687e50026) (w 0xda44d680e90fc5 0x4dc595802300ea 0x13a433d86ef026a 0x102c20287df0fce)) (q (w 0x2f0620687490802 0x1d44d680e915f9 0x2bf609a81370046 0x4c2f68bc1156a) (w 0x10343a4873b0dca 0x1f7412f85c29783 0xc4430d8b410b2e 0x2f04088878b09e2))) (q (q (w 0x102c20687ef0e92 0x2d06570897107fe 0x250427284630531 0xf9c04983ad0096) (w 0x4dc57e806b0046 0x118e08883db026a 0x146428d84f10f16 0x239c35e891b1682)) (q (w 0x2eec3f585290e7a 0x2bf63f687e50fe2 0x4d43f580d50e7d 0x1e2c0888bb3177e) (w 0x144c20587ef1732 0x4c1ed87e907fe 0x2d0603583e88e7f 0x15540888363026e))))))))) (q (q (q (q (q (q (q (q (w 0x2eee5cc85730f16 0xfa45c2806b026d 0x155c2aa8363005a 0x1fbc2cc85b50aba) (w 0x2eee35e87031776 0x2e0a5dfc0130e7a 0x4442318bb306d2 0x1cf436486bd0cc6)) (q (w 0x1cfc5df87eb0e76 0x1fb429687e515fa 0x155401681a288c7 0xa3c13e46638aae) (w 0x68439fc2b7056a 0xda43f14afd81da 0x5f401685510932 0x9d43ed80ed056e))) (q (q (w 0x2d3c3f74bbf84da 0x2d3e3f483ff0816 0x239c48d8bbb0a31 0x2d3c00987ed0e7a) (w 0x2bfa5a7c4e70026 0x2e14088878b177e 0x2f0424e8aff820a 0x1cec3728519156a)) (q (w 0x239c48d8ae1124e 0x2ecc52c8134970b 0x144c5cc878b0222 0x4dc1b48b408a27) (w 0x145424e8aff1766 0x1af448d8b850a26 0x239c36486e5124e 0x14a439d8ae10e7a)))) (q (q (q (w 0x139c3f68b4f0fd6 0xddc26184988a27 0x2bfe24e860494b3 0x2d061998ab50572) (w 0x1fc4296851308c5 0x1ac59d44638fca 0xd82289c13b0932 0x12f41b04b3b8afa)) (q (w 0x15e42aa44c38986 0x2e162bc8ba6969f 0x2e66274849f0a29 0x2e9e2aa8399163d) (w 0x2c945ddc46b14e9 0xf444494bbf8ae6 0x15f453a489388ca 0x124a5e1c3571783))) (q (q (w 0xc1c19a4445888a 0xf745de8740978b 0x29d25decb2b06d2 0x118a5e3c3570742) (w 0x2f1c2924bc98a42 0x118c5e484f916e6 0x173a5e4c7e90026 0x15525e5c73b0e1e)) (q (w 0x16643f585b50aba 0x2e0c3f7836306d2 0x127429183ff13fa 0x22cc37e84c50fd2) (w 0x1fb447386cb0d7e 0x13e400984c10fc6 0x2f243f48a6f0a5a 0x153a009c4630026))))) (q (q (q (q (w 0xa6c2f544638aba 0x2f262bd8b0a9707 0x2f361ab835b16e5 0x4b25e7c39f1759) (w 0x102c37d4bd181a6 0x2f4e04081368df7 0x2ec60a08bb11765 0x4e25eac3790aa9)) (q (w 0x1d2456c80810f52 0x2f4a3d4c14b1766 0x1e2c3a48ad98222 0x2ece3b581410296) (w 0x2ad45ebc0130fc2 0x12602489e297b3 0x2b2c44b83cf170d 0x2ad24f1c7e90b7e))) (q (q (w 0x12745ec4b879766 0xfd41cc8b089767 0x2ad423987a897b7 0x1ea600987e10ed6) (w 0x152a5d9cbb30fc9 0x24cc1b187eb0a52 0x43409a4bdd87ea 0x179c3024bdf81d2)) (q (w 0xdec46a849897c3 0x2f8e230836091ab 0x2ec41db8aeb17b9 0xd842ae86d30dca) (w 0x2f54459873b0ed6 0x111c3f6852d170a 0x1fc43f487e31662 0x2d82575c0130fc2)))) (q (q (q (w 0x22e45c34b61894e 0x2bac5c2c0130fc2 0x2d42575cbb30fca 0x175c1ad8615112e) (w 0x1fb43f4860114ea 0xeec1b1844494eb 0x23542948bdd0a96 0x11142ae8a74888b)) (q (w 0x1daa222c7f10fda 0x111253ac5191762 0x1ca43728a7507fe 0x1f8c459873b0da6) (w 0x1fac5c280130fc2 0x11165d987e515d6 0x181e2eb82b90c0d 0x18f23d4cae50f51))) (q (q (w 0x1f9253ac23b047e 0x1ea622287f30f52 0x11143d489b917b1 0xa0433b44458fca) (w 0x19de171833e8503 0x1c4633d87110bc9 0x15623d4c3cd1511 0x2ebc2f249b98aba)) (q (w 0xa2c22c871095cb 0x16fa22cc61b0c2a 0x107c50f4aeb879e 0x108c2be8896943f) (w 0xd6c2644b5186c2 0x15c09b44c986aa 0x1c525c3c3fd170b 0x80c1a04715879e)))))) (q (q (q (q (q (w 0x2ec65688136975f 0x1bd2575caeb112d 0x232c2fe47158e2a 0x164456980489767) (w 0x1cf447a8a410e06 0x1f7c3f3852915c2 0x1fb43f785990026 0x23d6252851a8093)) (q (w 0x152c5ecc55d112d 0xfec1fc8363076e 0x126c1f984e497bb 0x17dc1c8865a97cb) (w 0x2f9e36987170a36 0x294c074844d17c9 0x2fa613a8a3697cb 0x2f960888be5026d))) (q (q (w 0x106c55684a5176d 0x1242cc88b30da6 0x1fb43ef87e70fde 0xffc21e89e28093) (w 0x1b4c365851b0902 0xdf42b988b311ce 0x14b42b9855506c6 0x4445e987490092)) (q (w 0x13c43c58be50fc6 0x1fc400987e109ce 0x1f9422284e909da 0x13941f9813a93c7) (w 0x121c5dbc43d01aa 0x15741c682a30aaa 0x1f9c2fb865b0bf6 0x11c2151c5430fbe)))) (q (q (q (w 0x32413d84d10bd2 0x68c1b080e701a2 0x9426f83b714a6 0x156c1fa83fb0aee) (w 0x14b408887e90aaa 0x2edc24040c9975a 0xffc0648363090e 0xa8c390891b0a36)) (q (w 0x17645f3895d0e6e 0x1f9c2a189e30fe6 0x1242d5852d0fbe 0x1f8c0888bd30e92) (w 0x139c278878b17ca 0x13b43f880130fc2 0x3263f2844509d2 0xeb4068c1db0b29))) (q (q (w 0xd8c1b783f50002 0x6cc1528ab28547 0x152c2438b2b0036 0x1bbc05682a30aa2) (w 0x1abc33d8a530cca 0x146c1ff841717ba 0x1b4c3658a410dca 0x22cc4738ae10e76)) (q (w 0x1f9c06487eb0a52 0x16ac3f687a70fbe 0x4445e987490092 0x13c43c58be50fc6) (w 0x1fc400987e109ce 0x1f9422284e909da 0x139c5f287e31172 0x13c43c580130fc2))))) (q (q (q (q (w 0xfea024c7e5088a 0x30459840c98102 0x2b3a151c3790932 0x234a152c0c5017a) (w 0x17da222c555074a 0x2041fc465b8e2e 0x1d261b98b4e8e43 0xd823c5c1bd0345)) (q (w 0x158c0c647a787a6 0x17f42d983368fcf 0x246c45386970a36 0x1fae473873b1166) (w 0x1263f28bd70091 0x27523f6c5d912ad 0x13641fa48b99166 0x2dcc4eac39912af))) (q (q (w 0x1245e6826709f2 0x148c3f480130fc2 0x1f840248bcd04ce 0x148a4f1c7e90026) (w 0xdcc4ab4b4f89f2 0x99c4f1852492af 0x4c3f08049179a 0x9b415840138fd2)) (q (w 0x278e23583608093 0x2ede1b083d70b7d 0x2f6a5e6c6250025 0x15525ebc3d71666) (w 0x13e45cd4be58ae6 0x1fcc5f3ca6f098a 0x1fa431186210fde 0x2f360098bcd0fca)))) (q (q (q (w 0x1fca5f5c41d14dd 0x188c31087ef1782 0x147c27b84f906c2 0x4c3f486250fca) (w 0x2a444fe4bc1979a 0x2f043f486230fde 0x4c31287e5179a 0x1fbe17486088027)) (q (w 0x17aa5c1c46b1705 0x2f363018bc188ce 0x4e25f6c29b0c05 0xc4430d4bef8102) (w 0x178c2f08b7897e3 0x2afe55f80a897e7 0x2fd601480c102bd 0x2fde40584b70ed9))) (q (q (w 0x202a5fcc10d12bd 0x5043b64bfb85ae 0x2ffe09f876c97fb 0x2362600c2510449) (w 0x24d41bd849908ba 0x15a42b58b789807 0x301e0878bf8980b 0xcca604c4b71569)) (q (w 0x1862605c2cf0626 0x303618983330512 0x303e115822f0c75 0x241e18389071789) (w 0x3046281850106c1 0x304e18082cd0665 0x3056115822f02cd 0x2004006800b12bd))))))) (q (q (q (q (q (q (w 0x9410e878a982f 0x305e0038c168f17 0x89260cc10505f5 0x9541114c1b80f6) (w 0x28ec0d38226983b 0x29fe2328a7e983f 0x30861128a05044d 0x892611c1e30441)) (q (w 0x6542ab4c2584aa 0x30a604883fa984f 0x1336266835709a1 0x148a268c801182d) (w 0x95c4a44c17884e 0x30b618e833e9857 0x29405381c50739 0xc7c18e84d0838b))) (q (q (w 0x8d42af8b44985f 0x4ac05c812e968b 0x7341d4801e8173 0x7040d341cd8156) (w 0x30c60ca82208753 0x1fe2619c00901e9 0x106c205874b0102 0x4a41008068986b)) (q (w 0x5f41134c37824e 0x2eee5dd86009873 0x16d261dc2750ba1 0x27c42e749cf939e) (w 0x124c5fa849893e3 0x30fe296855a987b 0x156c2ae817d1169 0x9d415448b58aaa)))) (q (q (q (w 0x310e2de82229883 0x238a622c6750425 0x262a471ca7703b2 0x1b3c521898b81d2) (w 0x81c042808b0122 0x278607489e08d9f 0x4645218a871841 0x13843678a2b13c2)) (q (w 0x13f41888796988f 0xb0c51b4c4990b2 0x311c09b4a378c3a 0xb0c4ac46cf8d9e) (w 0x311e4ad833692b3 0x58a625c0ef0f81 0xa46104c4d817e 0x69c0b781e2989f))) (q (q (w 0xfba628cc21183e 0x314e610802d09c6 0x314660f805518a1 0x315611380551841) (w 0xfbc373c6e707f5 0x185a62bc37b126a 0x256c1994c598b3e 0x256e30e83050586)) (q (w 0x4dc07781191485 0x278651589e10272 0x87a62dc44d14e1 0x18744ac4c5d8452) (w 0x46408b8a4292b3 0x31861de84e498bf 0x1b3a631c19d0569 0x9d44ac4c659226))))) (q (q (q (q (w 0x5840af822692b3 0x314e08b8c5318cf 0x1b3c0488c650232 0x2440778c568d9f) (w 0x311e1618c4698af 0x68a632c087170d 0x68e2aa855b0382 0xbea634c321067d)) (q (w 0x76442e4a099412 0x31b6077813898d7 0xcd24adc13f12b5 0x22b2637c3050286) (w 0x10a43aa48ad8292 0x31c611a823310be 0x4dc500c1191401 0x4da639c37d07e2))) (q (q (w 0x24f61ed8a6b127a 0x280463ac08d16e1 0x31cc61f493d927a 0x1ff40c3885b02fa) (w 0x31ce36787e5127a 0x1a5c4578c6b0425 0x1ddc1618149066e 0x1ac49e87fd0c3a)) (q (w 0x1f9404087550466 0x149c2ca4c778d9e 0x31de63b813698f3 0x280463dc08d1381) (w 0x61c42d8c7318ee 0x24f43fe86cf0fca 0x3544ad877698e7 0x28043cb808d0272)))) (q (q (q (w 0x31cc49e87fd0222 0xadc50e495b98ee 0x230c17c826d04ea 0x8cc6378a1b0d2e) (w 0x1e401283050eaa 0x44462f81310f2e 0x1b3c3f2861d020a 0x5244ac8a1a98df)) (q (w 0x290c03a87550466 0x3bc0748a1d0eee 0x31bc09a80d501e2 0x1f944ad8a2b13c2) (w 0x312427249598d9e 0x249c248837705ee 0x84c42d866d0346 0x35436787e5135e))) (q (q (w 0x28ac0788a1d01de 0xbfc15c863e92b7 0x256c11483410686 0x286c13a8c6b0a5a) (w 0x3a450e8a4300a6 0x4d406a80f101de 0x1ac51586cf0fca 0x18fe4ac881313c2)) (q (w 0x126a4adca210425 0x317c098802709c2 0x28ac4f0863f135f 0x280401583fd0c7f) (w 0x4dc2718139026e 0x61c294870c943b 0x84c5af82a88e1b 0x1a4434789391246)))))) (q (q (q (q (q (w 0x1e5c510c31105ee 0xfcc1b984e509fa 0x9d4386885b0346 0x216463588610a5a) (w 0x24f43fe86cf0fca 0x30406a806b10ba 0x280409a80e9108e 0x21c3e089591026)) (q (w 0x18fe31f8a1d011a 0x61c51186810559 0x1dd407487688d03 0x3c4535893e8e1b) (w 0xde42ad47e58262 0x9d41888988927b 0x4dc56a81050d56 0x26261838a3692b3))) (q (q (w 0x45c2718b011229 0x287609b81390232 0x139427e8a210f29 0x68c01c83f306e6) (w 0x1a040a5884d13ee 0x35406082750eea 0x45c53581350ff6 0x2040468753127e)) (q (w 0x14b40ec8a1d00d6 0x212c3f1884f10a6 0x18fc28286cf1456 0x27de1bc81a2927f) (w 0x1eb413a86810d46 0x1ac36780d50fca 0x1ac40ec86a702ca 0x262c046808714a6)))) (q (q (q (w 0xd0401c4a2b927e 0x256c19082290466 0x4440b5816d0f5a 0x28ac09a8981020a) (w 0x1ac400786a703b2 0x294c0438081011a 0x256e035893f1316 0x26be4ad89af127d)) (q (w 0x139427e8a210f25 0x68c01c849106ee 0x1a040a58a4b1312 0x1d402982750ea2) (w 0x1f943dc87ad0ee6 0x26bc09a80d50046 0x2a9c50d852d03b2 0x1ac4ad883b0fc2))) (q (q (w 0x262c31f85070d9e 0x61c3514377927e 0x257c353837912b2 0x3c407789ad07fa) (w 0x4e408c84e301aa 0x262c1bb89e1026e 0xaca1bbc6cf127e 0x6940b881bf04fa)) (q (w 0x6044f344e38e7e 0x14a42e741898312 0x1a061d683f68c7f 0x240a367c9b510e9) (w 0x19d410847ad846e 0x1f9613a82a68fc3 0x14ec29e8bd510c9 0x24fe11a8b3c9207))))) (q (q (q (q (w 0xde453e86e7159d 0x19ae33582108dcf 0x29b24acc3790ab1 0x256e24d8495004e) (w 0x262627180250e7d 0x156a2a2c49d0a89 0x22124d6c025004e 0x8cc5e249af8836)) (q (w 0x3b4073891493c3 0x28860018c329437 0x122515ca1b0275 0x191410882f702fa) (w 0x3b462640498cea 0x216a51bc2b50562 0xdd45224a43830e 0x225c1cd83fa86eb))) (q (q (w 0x15cc2ab4a458846 0x5bc0de8a129497 0xac407681a502e2 0xffc5624a138566) (w 0x9bc18582f694db 0x39c45b82b2954f 0xf640e283f6916f 0x148a0e2ca6f079a)) (q (w 0xddc2908ac597d6 0x2cf61cd83869603 0xe1a619c5990c2d 0x43c09b4c498732) (w 0x17402f89e698bf 0x17e29485d080bb 0xfa24f3c57d0b7d 0x103c2dd4c6b86d2)))) (q (q (q (w 0x19c6338821698df 0x1ff24b0c18712c1 0x188c2da4a439486 0x102c11a880e98e7) (w 0x2b5a63bc5b50b6e 0x292430f4ad78c5e 0x207a63ec3071493 0x1a9a63fc76104a2)) (q (w 0x3206438800b000e 0x320e1258245000d 0x321612582450e59 0x321e11081f503c5) (w 0x882644c08b0271 0x2c003816102be 0x8840278b649917 0x346454b658446))) (q (q (w 0x2c00689289917 0x24a2646c817000e 0xf4c4ec4c8f8116 0x5b2648c5c10b8a) (w 0x323a649c0850116 0x22c0b04c8f810a 0x924110822503be 0x325e3338382992b)) (q (w 0x326640c83691021 0x326e0e181bf0441 0x32760e181bf043d 0x327e206841b1081) (w 0x24a18ac31512b5 0x1d924adc95b033a 0x1712650c7a5096e 0x22c1124ca393fa)))))))) (q (q (q (q (q (q (q (w 0x22c0df81a6994b 0x5ea653c2230442 0x4ba654c63d0dbe 0x32ae281852307aa) (w 0x4dc64e805503c5 0x1fc042800e993b 0x22c09d4cad8116 0x3c44c04caf81de)) (q (w 0xb9c17480069963 0x1d403c89809967 0x10343b14cb581e2 0x17644214cb7908a) (w 0x32ee2ec88809973 0x200a65ec5d90ec1 0x4f43a54cbf8a52 0x4a41ec80689983))) (q (q (w 0x12742924cc3824a 0xd6429e8b1e998b 0x86c1a04cc78a76 0x332e17483429993) (w 0x139c666c49d0a41 0x33460cf8224999f 0x1ec10f4cd3935a 0x10b4218836080f7)) (q (w 0x8c014822499ab 0x18141d289d699af 0x275c3044cd98c06 0x33642f5846706ae) (w 0xa1c1e2838e93af 0x18542da81ed036a 0xa1e31185b70c2e 0x10da1c7c3ff0a49)))) (q (q (q (w 0x102c28c4cdb86b6 0x89402881e299bb 0x70c0df816f1936 0x337e2af85b69937) (w 0x2eb61ab89fd1759 0x1752670c06b0445 0x27f428f4ce38e1e 0x2b84520859099cb)) (q (w 0x27c42a54ce783b2 0x188c2cc895093e3 0x72c1d2858892a3 0x10417d4ce98bfe) (w 0x76445788c30426 0x33b60ec859099d7 0x204a490c9210429 0xac2677c6250c4e))) (q (q (w 0xb0c4d04cf185c6 0x1cf2679c14d0c66 0x10e2464c5291192 0x30f267ac09100fe) (w 0x162267bc003005a 0x12ac3564cf98742 0x7d41104cfb8ed2 0x33fe26a849299fb)) (q (w 0x22c076819b005d 0x34060af8a36805f 0x218a472c4a511c9 0x340e4728785094e) (w 0xd0a467c8cf108d 0x39c5494d0585c2 0x14841d089e29527 0x16124f1c525147a))))) (q (q (q (q (w 0x10e2621c3a11886 0x57a683c35706b6 0x2152684c1170232 0x20d2685cd03119e) (w 0xac2686c773094e 0x31424a4d0f8526 0x13e41dc84e49a23 0x34561dd84e49a27)) (q (w 0xe6e249839b1609 0x345e42e84a70efd 0x34663c184a710c1 0x88268dc00b02bd) (w 0x2fc13e4d1d80a2 0x26ca68fc2b50562 0x7d41018221033a 0x34741124d2182de))) (q (q (w 0x71c0e082249a3b 0x34960748c669a47 0x349e59e8c4307f5 0x3242522c3551489) (w 0x343584d298afe 0xb9c4348cb30016 0xd945da4cb385d2 0x2f5a5dac535068e)) (q (w 0x102c3fc4bd78f52 0x96c2684d2b900e 0x12ec1334d2d84ae 0x226c2924d2f8a46) (w 0x27f466a82649a63 0x34d625f8a7e9a67 0xddc40085090ff6 0x16a629f85a89a6f)))) (q (q (q (w 0x233a50dc0f11435 0x189c5e248cf91ca 0x29de3118a7691cb 0x279a396c00d0e59) (w 0x188434944238846 0x279e3118a608d27 0x2f0a5ccc5051731 0xddc0094bc386b2)) (q (w 0x302e3108c0a978b 0x3372515c8f31455 0x18cc5ce4cdd8c5e 0x2bf60028afc973b) (w 0x1bea388c5390e21 0x14f44f146fb8c5e 0x33664da8cd893c7 0x34a218ac0230629))) (q (q (w 0xda45da4d2982de 0x233631488cc976b 0x2aca4a5c0031295 0x5dc5664ab38c42) (w 0x2c763118b1c959b 0x1cd23eac3550fa9 0x189c49247358c5e 0x2de629b8b78924b)) (q (w 0x3032602c5351809 0x14dc5f94c0d8c4e 0x31de3178c7697e7 0x1e220c4c1570311) (w 0x944ad47898a6a 0x17c631485f092b7 0x2b22392c6210e49 0x18bc5694ac98c5a)))))) (q (q (q (q (q (w 0x2e663128b9895a7 0x33725b0c50516c1 0x18a41a24cdd8a0e 0x241e3138906868b) (w 0x24fa4f0c62713c1 0x141c39a493f8c62 0x1b5631286d48e6b 0x31f25c6c6271719)) (q (w 0x18c45a24c7d8c4e 0x238e31188e2968b 0xfa251dca3b1a4d 0x14141b4840d00e2) (w 0x2e5e0118b969a4f 0x249269cc19b0e7d 0x4346614d3b862e 0x33e004831d019e))) (q (q (w 0x330e1738bed067d 0xcf269ec5290a99 0x154c1d44d3f938a 0x10343c94d41805a) (w 0x7e40f14d438e8a 0xcf26a2c2211a3a 0x29bc59f4d4785ba 0x27661aa89d89a93)) (q (w 0x4ea557c0e7155d 0x140d24d4b9a12 0xa446a6cd1f04fa 0x14f429f85c09a9f) (w 0x6740c989b29aa3 0x355601182b49aa7 0x29aa4ecc9d90b0d 0x67466c4d57821a)))) (q (q (q (w 0x356e02c86369ab3 0x2d926aec1410f1d 0x199c2c44b6580aa 0x139c59445898aae) (w 0x2ca6557800c8ccf 0x147a6afc08518bd 0xd5c1ad845f0872 0x358e04183fa9ac3)) (q (w 0x15ba037c06f0135 0x6f468f409b8ace 0x252e026894a8acf 0xdd26b2c5730c05) (w 0x66c0af4375811a 0x3b46334d67946e 0x103c41b4d6981ce 0x1fc09c4d6b8eaa))) (q (q (w 0x180c14982b29adb 0x35c618886929adf 0x35ce43d855f1111 0x320c005800d18cd) (w 0x1a8a6bac2450496 0x914641800b001a 0x343564c838496 0x35de43a80070016)) (q (w 0x70c12282dd05c6 0x325e64b855a9af3 0x26145b1c0e716c5 0x35ee0488d671ad2) (w 0x214a6bec0e70275 0x16f45454d7f8bb2 0xba545c557192e 0xfea017c381007a))))) (q (q (q (q (w 0x226a01ec2250a5e 0x157c63743818a06 0x21d42ec88709b03 0x1ab42ec8c809b07) (w 0x360c003800b001a 0x2c00681649b0b 0x16226c3c53b000e 0x340af4d89833a)) (q (w 0x17aa6c6c00b1b17 0x103c4214d8f88c2 0x17644424d918ec2 0x36562ec880a9b27) (w 0x14a458a4d979012 0x366e2af85f89b33 0x29da6cec02d07f5 0x29da37fc9e70dfe))) (q (q (w 0x1c1c53b4d9f8e06 0x126c1cc8a888e0f 0x103c53b4a89892a 0x35560128d549b43) (w 0x368e1d0839f0c11 0x13144fe85a70b85 0x27646484da594de 0x369e0ce82b093b3)) (q (w 0x1a4a6d4c4ab1199 0x17126d5c6210e56 0x2f345c84dad884a 0x36be1258c30979b) (w 0x18220d8c3690361 0xba42bd86031782 0x301425485f69b63 0x180a6d9c62116f2)))) (q (q (q (w 0x3c46314db585d2 0x308402c8a8a9b6f 0x325c048899d044a 0x2a2e2968afd033a) (w 0xfec46a80530ed1 0x126424980c107ea 0x36d41738d8691ab 0x118457c4db58c06)) (q (w 0x258a2f5cbc10bd6 0x16dc3b68709030e 0x157c2cc8a6b046e 0x1dac3c087690e86) (w 0xeec035808d0102 0xfec6148acb09b6 0x18843bd877d17b6 0x1dd428487730efe))) (q (q (w 0x2f063bd893092c7 0x255c1b04db986ee 0x1dec6dc84f709f2 0x14941bb495786ee) (w 0xe944b187849b73 0x255c6dc8a6f0732 0x13e43bd84f706c2 0x226c46a495786ee)) (q (w 0x13dc1b0895706e2 0xdc61bb84f90ef6 0xdc246ac4c10a49 0xdc61bb877b1262) (w 0x1dd43bd889b0925 0x13dc1b0839709aa 0x14241bb877b09f2 0x226c6dc83710ee6))))))) (q (q (q (q (q (q (w 0x1dd41bb877b09f2 0xdc61b887730a12 0x1c3623980ef0e19 0x255e07380ed0ed1) (w 0x1da201ec0910079 0x1c3bd800b001a 0x1c35849638ef6 0x36ee434800d0016)) (q (w 0x36f6006800702c1 0x3400580070f71 0x61c3fc4dbf9076 0x15cc3314dc1907a) (w 0x174450382109b87 0x2da65b48570940f 0x8826e2cd511915 0x2be26e3c17d03a2))) (q (q (w 0x1c44214a999532 0x19060c3864095f3 0x22f26e4c1d91009 0x18ac6044dcb8c56) (w 0x30261bb88610f06 0x2c00680070f81 0x5140a087429b9b 0x4a402680689b9f)) (q (w 0x18ac45f4129825e 0x3746005800e825f 0x1a8a6e6c8591b99 0x2194005800d000e) (w 0x220c165877e9ba7 0x32060068c809bab 0x2c4a6ebc2cb0f05 0x9b45894d4f9a9e)))) (q (q (q (w 0x1f863f0861e9bb3 0x17126edc0b30ba9 0x188c39e4ddd8852 0x378601181349bbf) (w 0xab26f1c2350669 0x151c3f24de584e6 0x187c38b86870bf2 0x19e438945479166)) (q (w 0x9e614282790bca 0x2bfa33cc5df02cd 0x14f43004aff8bae 0x223440e4de78a82) (w 0x61c43b4a5d94ba 0x85447788051bd3 0x37b6368881a9bd7 0x26826f7c59919d9))) (q (q (w 0x9441a049a1858a 0x37ce68e8a369be3 0xd026fac07f1839 0x5d45464df784ae) (w 0x188c20787d0951b 0x37ee46585f89bf3 0x19ea6feca1b0269 0xb5c5ce4dff89d2)) (q (w 0xc4e18988f6973b 0x187c3508b9d0ee9 0x380668588cc91ef 0xc1c472851113cd) (w 0x1bf453b87290d2e 0x13b427486ae9c07 0x2b762598adc9c0b 0x2c826ffc4ed1bfd))))) (q (q (q (q (w 0x5c0c84b21833e 0x63a0c8c2110426 0xafc31e418f8036 0x342c45d4e078592) (w 0x18ec33081909c13 0x214c6bf8c3a8323 0x29362298a4c9877 0x146203ec07d1381)) (q (w 0x4da309c5b90c26 0x2a340f149c180fe 0x382e3828590951b 0x1a62706c9ad192d) (w 0x1ed455a4b899712 0x18f470288b30e52 0x1b4c605833315ba 0x43c51447b59166))) (q (q (w 0x22cc34b87b49c1f 0x38461dd8bf48f6b 0x32422d2c6590b49 0x377a709c90903f2) (w 0x149270ac5991c16 0x140466a4e17884e 0x386e2928e198a42 0x249424e84e714a1)) (q (w 0x24964298d7f0fda 0x1dd204cc05d0131 0x387e3a98e1d8292 0x4fc3ba4e2180fe) (w 0x103445e4e238f2a 0x3102712c79509e2 0x1a3c49187750586 0x4dc06a810505f2)))) (q (q (q (w 0xab2710ce210272 0xaaa713c0d502fa 0x38a60be8b7596ea 0x230c6208b7f05f1) (w 0x189c199869712aa 0x27cc4298275060e 0x9d471087fb1022 0x1fec408830710a6)) (q (w 0x38ae18f87bc9c43 0x882716c41d0fa9 0x332c7154e2f82fa 0x184a718c3411232) (w 0x239c20d87031236 0x188c1bb88471bbe 0x38ae18e8e2a8c27 0x274c15381f51c5d))) (q (q (w 0x38ce1a083430572 0xddc42a8d0b025d 0x1c0c6ef4e35908e 0x38e662780f49c6f) (w 0x211c20d84f11179 0x30b271dc62306ee 0x1e5471a8e3d85ce 0x38fe4238e3b0836)) (q (w 0x1ef40678c9315a9 0x139468388d69c83 0x390e27385230a42 0x103c09a86ff0182) (w 0x2446498835022e 0x39163a988511096 0x4e45348a211c71 0x1e54188884f1c8a)))))) (q (q (q (q (q (w 0x1d4c3de8e3f1c82 0x92c128824510a2 0x38e6710822904a6 0x38d6423840d1c69) (w 0x1a405b84fb024d 0x38d4034ca67026a 0x1d4c41a8915021a 0x89403f80910116)) (q (w 0xc7c0df82e91a3a 0x38d61a083431c56 0x213c0608e4313cd 0x21440828e3b026a) (w 0x242417c8753122a 0x1fc048808b010a 0x27144938971194e 0x19fc0fa82031472))) (q (q (w 0x38d471987950642 0x246417f885304ea 0x212c71c83410686 0x1e52719ce210ff6) (w 0x1d4c3ba813d1c82 0x43403488469c6b 0x22c3a989150296 0xba468e822500fe)) (q (w 0xd0c715831f037e 0x1d4a034c7750682 0xc8409e8a3900fe 0x1a63ba80690f2a) (w 0x92c12882451c69 0x1a271ace331c42 0x38cc71a83411232 0x139c59340699c42)))) (q (q (q (w 0x1a841838a0c9c43 0x1dd2506c6270c3e 0xea2719c7530296 0x198431d43a9804a) (w 0x38e62be8ca29c6b 0x382271fcb8f1735 0x9d43464e0986ee 0xc36186863a9c83)) (q (w 0xcfa721c6291b35 0x106c45e4e4585ce 0x391672287bc9c8f 0x324430484671599) (w 0x21444ca8acd9aca 0x8d45c64e49909a 0x27ee2cb89fa9c97 0x2d02506c9dd1419))) (q (q (w 0x15c25a0c61f0d42 0x15c62a68551071a 0x211a726c55d1bb9 0x20443fd8377141a) (w 0x393e33586d0941b 0x26dc728c3d706c1 0x2e6c2928e538b86 0x8cc3a98435165e)) (q (w 0x23e44288e4f0452 0x213c0ec884b030e 0x39560bd8cec91f3 0x18e431d86dd0b3e) (w 0x2a9c13a82730c6a 0x230c4dd8ceb05ee 0x393c34b818502fe 0x33ae0ec83070da2))))) (q (q (q (q (w 0x170c5978e511735 0x21443a98bad086a 0x33ac11482350466 0x25a442788f9109a) (w 0x1eec4258849104a 0x204450687e30ff6 0x27cc72748f980d2 0x7360e685c692d3)) (q (w 0x148c53783d707b2 0x21443a984350a4a 0x212c11482350466 0x61c4f98cea87b3) (w 0x213c0ec83d912d2 0x20944088a0d11f2 0x1f8c3fd87bb1092 0x277c10748f980d2))) (q (q (w 0xb240bf82a6841f 0x6140bf894c92d3 0x3924efc1d303ae 0x192c1088af1030a) (w 0xcfc31d82290572 0xbdc17f830f0682 0x19d45708927154e 0x76442740e58c3e)) (q (w 0x212405980e50c97 0x187c34389690f76 0x9d4423862506ee 0x19742a3852a81cb) (w 0xc2c19f863b0572 0x28fc0ec81d305fe 0x25a44f480e515da 0x1a1c38b8c3b0ba6)))) (q (q (q (w 0x187c459892713d6 0x214c6bf827515c2 0x1fec3dd884910aa 0xddc47c80690fc6) (w 0x3912072c8470c4a 0x38c412e82591c56 0x9646da86628a8f 0x21444ca890904ba)) (q (w 0x186c4f385d70b2e 0x29224f9c84d0c32 0x9d44278a0d83b2 0xddc423862510a6) (w 0x1d4c0a586129493 0xba43de877504ae 0xcfc428822905ce 0xc443ca85470682))) (q (q (w 0x211c0728a4905fe 0x23e403487e30ff6 0x184e035821481cb 0x2512524c9c513a5) (w 0x8a409c834301aa 0x288c4a2c21100d6 0x251410b4a23830e 0x4dc035820e928b)) (q (w 0x83e08282f305e2 0x354178c1110269 0x33ae33789230556 0x30626daca6f123d) (w 0x1ac33f8137124e 0x25160ec8217128a 0x99c60cca6f0a49 0x29da718c5010a06)))))))))) (q (q (q (q (w 0x10b44288753046e 0x148c53783ff0856 0x1ca44f984e70a42 0x212c34888c30e06) (w 0x140c53749f38fc6 0x288a722c5230a4a 0x1a4434789391246 0xab2325c64b05ee)) (q (w 0x249c4918a3f16fe 0x192a511c66d0cde 0x192e3fd885304ea 0x17ea309c2290c25) (w 0x139c290849d1462 0x230c45387290d26 0x9d40ec82f70d1e 0x1fec429884f0c42))) (q (q (w 0x2b52727c8551afe 0x33ac10a8e5180d6 0x27f44284ceb830e 0x149431e85010ad6) (w 0x14ac24e86df0a42 0x30ec2fd85f903b2 0x249c4f5871705fa 0x1f94107867f12aa)) (q (w 0x9d43dd884b1092 0x8a4675830b061e 0x28c418887950682 0x214c3108d7f05fe) (w 0x23bc3ec8448841f 0x1a0c295893903b2 0xbc406a82a913a2 0x83c0bf863d0dbe)))) (q (q (q (w 0xd043ca822919d6 0xc44187830b1462 0x21546bf8e4f05fe 0x214c13a87bb1092) (w 0x9d4511420f8ff6 0xbf44a2884e85fb 0x23e432587e285fb 0x27cc17b444980d2)) (q (w 0x214c13a884f03b2 0x39410784490ff6 0x192e03487e311f2 0x188c4ca852d0aad) (w 0x213417e817d0c96 0x83c3fd88530892 0x1a447c80e50fc6 0x213c72888e285fb))) (q (w 0x151c722885107fe 0xc441a087950452 0x39410782fd05fe 0x1a43f1884b11f2) (w 0xd3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(15,7674746351356946292876),(23,4665484109443757572303361290666119),(28,12885680192),(30,9150634513636217192623),(36,130873009199294453656182826),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(52,14362787926),(55,673463562802440916150167601159),(61,6494042137350181625991),(62,1040445877024596103),(76,203543699298603833271004418297796624095009789440016390),(77,2434149150677748454006948261855266),(92,990895282651816076),(100,114363102445713),(103,7121258458552978268304),(104,1630361895557480459),(148,66498447197157976588845200),(151,4464548966684519170080),(153,7627077366491404415415201427030088),(170,80273610948643),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,194621209362531),(196,2089335797133173826439968242941962),(198,10846928735012546469894),(199,10847144907794660253719),(200,411078048925814595148352666896638757109794),(209,8523413684433464967302),(210,1035923583082487942),(211,1035927981128999046),(212,1163403),(216,3813882065134531191873349167826144538537771042),(221,130870057148278909912268808),(226,5050884559977411860567172511309966),(230,8892393607401084952716),(231,1695883),(238,2150183021712667094620374800023562),(240,11678351531),(241,11544125578),(307,1026944424327389391),(308,1035933475129811008),(316,36272091640008663909163026),(318,12081062034),(320,282280554205729115229634494482),(323,4237642502641024136902981601790237691821367330),(326,126034796609696959604080660),(332,990908476791406732),(337,1040450275608486035),(338,1040449725315375251),(364,1085495067505197165),(376,1286294),(390,117269494126181939113377821),(393,15089887047995372142626),(394,7933045820878834753671),(418,14020070494803673833564),(425,14794739153262386675778),(438,100949106390483070995275783),(440,14831837208),(442,132505044328583),(443,1835103),(448,8412728729038313152669),(455,15101263953),(458,12322848430735546228806),(461,8597218685024632193230),(462,13356040329),(468,1049465169229701263),(469,8892371093803075444872),(473,1486230763086635018),(474,454634856505791655805331191643960242651202),(484,1630361895557636173),(492,75263934269661439043444783),(497,284758551601769319139853516814),(503,113813011087535),(529,1121528814205788361),(541,1080987070167130256),(545,1522263958689046546),(546,74962256293719262833090758),(556,517250467801930458530140274575428035346498),(561,1612416766616059942),(572,4464630032027500347447),(575,1360145914492403726),(609,1121521666105204940),(612,1117015867454570701),(614,136354476007638),(616,819754099772031030),(617,136354476007629),(625,8486326528305781686406),(638,125359158263965),(645,1837521430901342286),(649,827009236169686802115452338255),(661,194620672491619),(662,227),(663,136355079839911),(674,118207567044679),(691,828762948831158441),(694,13282160193960348811304),(695,13282196222757367775272),(696,891425031574052344718489354278),(705,1117024664621465768),(706,1080992019110232232),(707,1117020816129196200),(708,9150666051479267508390),(722,2271899778577775211286597128749090),(724,15906611372),(754,13724918087124272185396),(756,16645005492),(757,134704604283015),(760,124526480408516941180502096),(771,1121523865060548665),(777,1360184403841900582),(783,28992077918),(794,14351864145614343323654),(795,8486466158039661658246),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,13651113095330943262802),(800,31435871654542306642878486),(801,136903694680169),(802,3547451),(803,136903694032953),(806,3514649),(807,3318043),(810,3318049),(811,14499591230488700059682),(812,14647165183078376472610),(813,15200693644017212915800),(814,3187043),(815,11745312907),(816,3186983),(817,8560329705972183711912),(818,3350823),(819,15100256337),(820,127008090284167),(821,1445681871819456550),(824,4722789847075960176654),(826,3547439),(827,136902151209143),(828,122105824837159730362515490),(829,14942313105852063088706),(830,75264635363109006095352008),(832,936862535235256395),(835,3547447),(836,11548112178695171801122),(837,125359426871496),(838,576512433376870426),(841,1711434386572542012),(842,80273610948675),(848,3547457),(849,1035908187906162790),(850,2028448957264014187361744988487686),(851,80273610948722),(852,1080944184179867760),(853,702641815480746012),(854,1116972981198831736),(855,15052993570294320398402),(856,80273610948714),(857,3187019),(860,3023183),(862,3481935),(863,3514703),(864,3187027),(867,2810177),(868,3449175),(869,3514711),(871,15369437304),(872,175926222979120),(874,3984933620767533563933),(875,911181903773496907051444265040),(877,64685206127272410331078795),(880,1121515066820534441),(882,3449191),(883,8523422700980246069390),(889,1661887643309064234),(890,74962293209726508034818248),(891,96218408665227),(892,132505110683753),(893,13577312603838975057999),(895,4169446096401391386672),(896,1085491219147604166),(897,3481969),(898,3481963),(899,1589832798050058288),(901,8486326530506415587462),(902,118207634554904),(903,3449203),(904,297140974714950986839901093940),(906,74962293182703809416749256),(909,1035928531287302278),(910,74962293182703809416757448),(912,114363102478481),(914,36574286196933771651694657),(915,15101239507),(917,25569525854),(918,1026919683100868776),(920,1950088878576943126),(922,508960090381549647),(923,3383667),(924,576524531226361948),(925,28186771550),(926,28455207006),(927,100616455241874),(928,111838108835827811588161620),(931,14056963983500848717912),(932,1121523315976560841),(948,80273610948632),(964,2454431560583041301546289728946210),(965,100067437764751),(979,1067478470241165512),(980,1026942225639629000),(982,2454451367624186462040841685164049),(984,12953518129),(986,11693362429860800012895936282133041562040645468192),(988,927821796849270862),(990,963869287847886934),(992,1008886590141939808),(994,125903880405126),(996,1035943925054292115),(998,21542994014),(1000,4722875448457719054384),(1002,1035945575999725773),(1008,4722789847626051567654),(1010,1396179110161997862),(1011,727942899128487870845396770822),(1013,2596448044912654372142095438118944),(1014,36574249190831991095230496),(1015,1121523865061171369),(1093,8264925050529462878257),(1094,864786795631353905),(1095,196819561537603),(1096,196819561537571),(1097,125359158403281),(1098,113813011112078),(1099,132506722107596),(1100,3383655),(1101,1026944424662982860),(1102,2941231),(1103,9150621011627119288416),(1104,1117019166458298457),(1105,4722789856972772868128),(1106,1117024664016519257),(1107,3449209),(1108,3088705),(1109,3088753),(1110,96718234961208694821560337),(1111,3383599),(1112,13872496542763753201752),(1113,27717009502),(1114,4685796227187843842207020426387478),(1115,12349530259),(1116,38690090848697360352739384),(1117,4722911482202540408888),(1118,4722803383716721328160),(1119,4722803383716452892704),(1120,36574286196931022469922886),(1121,3383611),(1122,8855473062466563088465),(1123,3481959),(1124,38689869460746878073749542),(1125,25301090398),(1126,4464634545523806421080),(1127,123159664599129),(1128,100615380738099),(1129,74962256293719262832951494),(1130,136904298914000),(1131,1026940026280878283),(1132,8412692695292820635790),(1133,927808048926761015),(1134,24764219486),(1135,4722875446808451612720),(1136,11142297321521979711530),(1137,4169446089802174029838),(1138,175926222913568),(1139,28723642462),(1140,1080949679992610877),(1141,100617260548135),(1142,113811266068646),(1143,1360145914559586318),(1144,911162559004888571988586995760),(1145,118209782169742),(1146,871548477747684348347026112544),(1147,529877026904919392474800595004),(1149,208915330334773),(1150,132506722082992),(1151,13577348635934796931113),(1152,118211527385238),(1153,125908511481958),(1154,36574175489444981777039408),(1155,292760366876983322),(1156,1121528814205984944),(1157,7084297404314104045593),(1158,1044962122311065775),(1159,559606930624056423382736355374),(1160,132506252411087),(1161,13892968602),(1162,963850593868234838),(1163,6715272446999947296814),(1164,12953493680),(1165,3514721),(1166,132504104665257),(1167,132506252411081),(1168,1508732266602610702),(1169,3449143),(1170,40047557445082315486879801682921193504),(1171,3416379),(1172,864771402066083904),(1173,103915929870492),(1174,106115221586076),(1175,2028448957264014187371642338213922),(1176,1026944424931369167),(1177,1040449725382910154),(1178,968389382498336903),(1179,1040432131049119914),(1180,3481903),(1181,316932297315451575566598406158),(1182,1040455773166624934),(1183,96718234826095207838384153),(1184,120956816359563),(1185,1008884938055467054),(1187,1080970025589129360),(1188,106114684657821),(1189,7674746360701922713739),(1190,2028404385074964498368057458114566),(1191,7822338331537795268742),(1192,508965588745044048),(1193,963855541401804879),(1195,100615448510488),(1196,1044962121573064870),(1197,4361238061868040971532107659731082),(1198,3383639),(1199,819735405792378934),(1200,38689426680315922522431502),(1201,98967590600728),(1202,792729753295634571),(1203,106115489980589),(1204,11437526291494759424041),(1205,1040432131183337622),(1206,9150593984536427307062),(1207,2892119),(1208,3416445),(1209,75264524642109967228846280),(1210,13892796555),(1211,69823878667341090608521391),(1212,113811266068650),(1213,14315123807345938333762),(1214,118761685434515),(1215,864771402401169472),(1216,824241204979908742),(1217,96217603424395),(1218,113811198787734),(1219,1116994424628740273),(1220,8486326528305781686415),(1221,1761427),(1222,1499283),(1223,1116977929001156728),(1224,2892111),(1225,16644571265),(1227,16644833409),(1228,132504104698029),(1229,16107184152),(1230,1040432130981970062),(1231,68917073707744516361486534),(1232,38690090763108074094198816),(1233,4722789856971967430685),(1234,1035913683047817277),(1235,85769557909565),(1236,8892344067255361183910),(1237,13208413754460270542886),(1238,127008760782983),(1239,1080926589241925649),(1240,1008869545362612320),(1241,74962293209726508034556072),(1242,16711983288),(1243,132505715417264),(1244,127006881923177),(1245,3383659),(1246,36574249303445074409619530),(1247,299615645609533294567945273400),(1248,11745312913),(1249,1414189110020775962),(1250,136351858475181),(1251,96718788228417968880746513),(1252,1085469226834428073),(1253,7084382987553988771984),(1254,132506722107501),(1255,13688060625574446301264),(1257,103916265373852),(1258,995414828620832969),(1259,75264487744119317680521383),(1260,74962293214230104172232872),(1261,123708816728209),(1262,963823652343128097),(1263,247607957162471253891663323170),(1264,1441187618040840209),(1265,134705812611288),(1266,1116998823077920948),(1267,1711429987989159996),(1268,13872496542762679066649),(1269,3416435),(1270,13688060629973029552184),(1271,1117015865104793657),(1272,35063091988392191936053318),(1274,316932297315451575566866841614),(1275,69823804979453883109982342),(1276,936862532081139847),(1277,1711502564481040444),(1278,1085492869623087313),(1279,1666398390298755122),(1280,123155705282656),(1281,8486466158035635101830),(1282,11879669898),(1283,287236849347309189185243791398),(1284,166580038483994),(1285,963836846482661433),(1286,4722848419710847303727),(1287,136904768684244),(1288,136343804387383),(1289,69520355899816578129445020),(1290,72844901903755158689751196),(1291,1085473625417785500),(1292,1116988373153439787),(1293,100615448510550),(1294,117661636870230),(1295,1085492868750647503),(1296,117659959222411),(1298,13208332681418425950255),(1299,13892763783),(1300,10335953035),(1301,824243403734728790),(1302,111225898279992692725637137),(1303,1666466560019808306),(1305,1360165705768886314),(1306,9150449786876590481433),(1307,101167352037514),(1308,103915594293390),(1309,576949579437753854169768378502),(1310,15101264077),(1311,1414193508939915290),(1312,3416427),(1313,8486511180284925698087),(1314,132505044328590),(1315,792346307396904224304205889568),(1316,1116996623853338780),(1317,1121528813870399654),(1318,247616118555595916341525626898),(1319,125359426830543),(1320,1085491220020134095),(1321,113809252540462),(1322,931003754997875986706373214264),(1323,8006823787225169404044),(1324,1121523315238314134),(1325,1080959577744744497),(1326,8855301942176215605295),(1327,1396207697464320022),(1328,14020102018901151023164),(1329,13872528070710058090552),(1330,990909029567119507),(1331,136354543091917),(1332,1204366),(1333,12282183827),(1334,132502963167313),(1335,1121521666642092236),(1336,8486470663288824971398),(1337,125908444364895),(1338,123616834470152191827386402),(1339,1657386792460615728),(1340,14429905050),(1341,7896134285344537362527),(1342,1040449725315760270),(1343,1026944424931434696),(1344,123709555384528),(1345,105563585773629),(1346,1085492869623152855),(1347,118211594215559),(1348,8412710711340798935190),(1349,1085494518152093871),(1350,1116998273120690314),(1351,12953518253),(1352,15101264085),(1353,12282282131),(1354,15101173963),(1355,113643749955257344492765209),(1356,68916926151810173283926151),(1357,113643749955256794736951321),(1358,15101296841),(1359,117661569466463),(1360,963883579619401744),(1361,963883581632667694),(1362,1080981572138434655),(1363,172627016982570),(1364,963886330949066886),(1365,977398780709625990),(1366,106389641527148872540094481),(1367,101167352160403),(1368,123709823754385),(1369,544998783139381304),(1370,4722803383716721393696),(1371,693282995252667918627511648273),(1372,1121520016703504534),(1373,1441187618644819997),(1374,1630365194696540234),(1375,7674741852705658118286),(1376,1121528813870252208),(1377,316941969755201819257287737366),(1378,9187505493132221030607),(1379,132505110650929),(1380,7626978365443625745080110658355225),(1381,1085495068847743184),(1382,9187564043776405471408),(1383,1040449725517127830),(1384,114363102093451),(1385,13577312604388663763017),(1386,1286286),(1387,13577312604388730871887),(1388,13892821137),(1389,1085494518957400233),(1390,871548477747684348346489184288),(1391,1035925232752582790),(1392,27918336094),(1393,4722803383716452499485),(1394,2434178864865468816020628893401122),(1395,9187505488183881703623),(1396,113809789468811),(1397,132506722107595),(1398,576512432705716250),(1399,114857140314786373384503353),(1400,4722789852024635015190),(1401,38690090763120168722120729),(1402,1661898639029403708),(1403,13577744960948678787176),(1404,927804198555361295),(1405,114363102478471),(1406,15503646855),(1407,136901546647641),(1408,1121521666306465887),(1409,12953452601),(1410,8486475169637500305608),(1411,118211594469465),(1412,8486466158589753508040),(1413,1121523865061089449),(1414,616567892894588977933727752392),(1415,1121520017039089872),(1416,123709823778905),(1417,8486331036855090659496),(1418,13208413754460270772294),(1419,950360688727310483),(1420,1044962122311065769),(1421,1121523315976364201),(1422,4280153591239116816464),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,576512433376804890),(1426,1121530463808970968),(1427,1711502557165879356),(1428,8412544060559849750675),(1429,7302553858654636807934968194465862),(1430,69521536631065378811396296),(1431,15101239504),(1432,1040450275608510671),(1433,1121528814205984976),(1434,1612380482799722594),(1435,1228939),(1436,36574286084320138514137113),(1437,9187564044325960188108),(1438,1049465171377447046),(1439,1121530462130938039),(1440,5050924144737642520544396456722464),(1441,1441187618644795417),(1442,299615645461891771489036132384),(1443,132504104665233),(1444,127000640020519),(1445,17780452892580513814275791073520713762),(1446,101167352135827),(1447,15101198541),(1448,9187564041576107335884),(1449,828762948696940713),(1450,15200693613226860347424),(1451,12952510513),(1452,12953550905),(1453,4722789856972772933664),(1454,132505111232621),(1455,12952477745),(1456,12618009843415447429145),(1457,101167351947411),(1458,792729752087707787),(1459,1666466560019808338),(1460,2434166482744992868098160277864488),(1461,13318846477486608433158),(1462,2271889873848535090615370251567138),(1463,10067517575),(1464,12282085511),(1465,8301953677456122576942),(1466,1396193953568972838),(1467,188431),(1468,279807395206457740615961870370),(1469,8855306451275415355536),(1470,1261591),(1471,221207),(1472,9150666051479401988294),(1473,16443482301),(1474,13624262795),(1475,113812742193291),(1476,1445725856915619900),(1477,4464634531777360429081),(1478,51681408974880),(1479,136904298954965),(1480,1121523865061171383),(1481,12953550897),(1482,8117522258919379148940),(1483,118211594018951),(1484,1585320400987529296),(1485,1085492869623152852),(1486,11806461196059701379097),(1487,1085481871217631337),(1488,1441222253865271328),(1489,132504104698001),(1490,15571148998),(1491,8560329705974532849870),(1492,1085495067505336465),(1493,67963555842068352477073370509482319890),(1494,1085494519091962057),(1495,130305081344173),(1496,114363101986955),(1497,4722911475605470642232),(1498,297137346941367964621597106216),(1499,72846340947973834312122568),(1500,1121502422705299632),(1501,1121523865866707160),(1502,152227352245898735853383168925775443311276603399633688450533285960),(1503,9187564043226448634072),(1504,1013431426220679192),(1505,136905372664009),(1506,15033810990),(1507,1121521666038046921),(1508,1121523315305275561),(1509,4722888963654916227154),(1510,9187523489936128270516),(1511,132506655072457),(1512,544757697290793402271590924428),(1513,13892796561),(1514,1044962122311327951),(1515,41377109994087445669221092327994007752),(1516,132505111461993),(1517,8486479672687237652682),(1518,108207753123015370616922210),(1519,14429692051),(1520,1121515068766748853),(1521,1103507267192979656),(1522,1121528813870399686),(1523,1121528813669064921),(1524,316947409072718247312849371158),(1525,9187505493132019638479),(1526,1121523863249158325),(1527,13892763793),(1528,1711438234393477149),(1529,299616854756740847033538379810),(1530,116009685147786),(1531,1116992769656299574),(1532,6715321993193187229750),(1533,9150404751430072582169),(1534,819708462119526429),(1535,819690869933482013),(1536,869290946491195534),(1537,8412683685340961161351),(1538,299615645683329272013247643682),(1539,819741454247182390),(1540,1008872844635635744),(1541,1441218405574549536),(1542,14020966698481915174944),(1543,117269494144196338226946082),(1544,1026944424931295389),(1545,11806492703664101392409),(1546,122105197422654854925770786),(1547,123709823770769),(1548,1121521666642018508),(1549,792729752825897095),(1550,1085463728873414798),(1551,8486322025257252274310),(1552,96218408665226),(1553,792729753228722314),(1554,1085463728604979342),(1555,1044962122311000233),(1556,114363102445743),(1557,106114483200145),(1558,106115221594269),(1559,7121294492848293650486),(1560,1040428282691272873),(1561,14020102020550821240892),(1562,6715258919705907961910),(1563,66498447057536491931697290),(1564,96218677100583),(1566,972895730300936330),(1567,15503769766),(1568,1396179110161997846),(1569,70428415436174596618125454),(1570,1950085030084952078),(1571,316932297130984129881297854486),(1572,1035947225669755014),(1573,8265109701964690702432),(1574,98416425255046),(1575,788212957448323207),(1576,8486322025256245641350),(1577,932341340536160394),(1578,96218408771726),(1579,1026938926433427591),(1580,14020102020550418202669),(1581,8486470661086043594886),(1582,788223404419432497),(1583,10537255051),(1584,8117513261617339646090),(1585,1040432681274695830),(1586,13893157003),(1587,788210208669253766),(1588,869295895233265820),(1589,100949106390486919353589774),(1590,14429569159),(1591,111225898279992691517685777),(1592,67707557569739948162424879),(1593,1657386792527921232),(1594,13893034119),(1595,911186135677808726171221499951),(1596,1630427866859126826),(1597,127007553347719),(1598,51681408991274),(1599,797233348962942992),(1600,1026919682631073906),(1601,69521647212432485109850214),(1602,68915892971992665942253714),(1603,851277098341679242),(1604,11745280135),(1605,8412526042313250930856),(1606,864790096045736000),(1607,864787345521631296),(1608,132506721845420),(1609,99517547561103),(1610,1085463729074913426),(1611,8523413693231168536710),(1612,8486466149785069477952),(1613,12416573609),(1614,833262149875081358),(1615,1080977166776803345),(1616,1116978476005138460),(1617,8892375604000980631728),(1618,96768768655495),(1619,8486335539904828006570),(1620,282281160255261575416230772770),(1621,1013422628717961364),(1622,96217066496016),(1623,118209245298823),(1624,968374534997622918),(1625,1121502422503882858),(1626,968374534997680271),(1627,9150512881256066981969),(1628,113257818792014),(1629,8121131114),(1630,79172958330896),(1631,8486321992267675230262),(1632,6715263390865646919705),(1633,136904768495797),(1634,15101198425),(1635,127008962691278),(1636,869298093920968847),(1637,136902151110825),(1638,15101296729),(1639,15100256345),(1640,1040428282691043463),(1641,1040455770549117063),(1642,1026944424327389329),(1643,96768768532615),(1644,9187577558973266985127),(1645,8265100726655300206736),(1646,12987016787981905813536),(1647,111225898316026438285582384),(1648,96768768688143),(1649,1896078671618916402),(1650,8892357587952868196564),(1651,4722852930459850752047),(1652,131957033476281),(1654,1630362445917470767),(1655,15033958529),(1656,1121502422369714342),(1657,3579091724402445123609),(1658,8855378519866314449039),(1659,118761685573767),(1660,1117024664621293736),(1661,9150242661980829327447),(1662,851277098341736614),(1663,121510532145350),(1664,828762946549137542),(1665,136354474958935),(1666,106115154444457),(1667,1080981022584717456),(1668,11208450182),(1669,136354475982937),(1670,963883576465236046),(1671,1103483076057931942),(1672,972895727415115923),(1673,1013425378637856907),(1674,990907380635222155),(1675,123152416579671),(1676,123152953450583),(1677,68915413320611904489668742),(1678,96768768655499),(1679,101167352152230),(1680,614091105678746976315996758189),(1681,128104850071694),(1682,7932888164652555518086),(1683,100949106403997718168330257),(1684,136905372336297),(1685,8855364996965891448886),(1686,7121262966551994310710),(1687,8412728728488557338831),(1688,1026944424528707788),(1689,564568667813847565138505597096),(1690,1026944424931434711),(1691,8154438261760695328822),(1692,824254949143756935),(1693,4280058992004220321821),(1694,13208386729564038815782),(1695,9150454358654328373421),(1696,128106460790951),(1697,7600761199081552486428),(1698,130303940485286),(1699,869298094457921712),(1700,75264635309063060177035447),(1701,91819288412294),(1702,69520023853918002529812648),(1703,8486353555403318870184),(1704,16175112368),(1705,614091105974070521880817033383),(1706,101167351849095),(1707,12282208403),(1708,75264635363083714307678375),(1709,69521130766643865874161798),(1710,7084252339176946802713),(1711,11745337483),(1712,72543851184605551442641040),(1713,936862535235526801),(1714,1121530463808970936),(1715,828762948495360138),(1716,824254949210833034),(1717,8265069165717538734161),(1718,11745280145),(1719,9187523484988258820246),(1720,1711434386572541981),(1721,1117019159076413545),(1722,8412584591307564245134),(1723,1116991675178483832),(1724,7121276479000144109688),(1725,932346290217803914),(1726,100615649910926),(1727,117655865303126),(1728,911162559004888579685101207569),(1729,16644874357),(1730,1116991675178483829),(1731,124806650757288),(1732,74962256293718160435437736),(1733,68915413320611904489603206),(1734,8412526040113757872262),(1735,16443400372),(1736,927820695726858321),(1737,131949516464240),(1738,1116992770998689846),(1739,136351656615990),(1740,108203325485551235583762502),(1741,113643749955257346237980728),(1742,936862533154881671),(1743,1914091971220734000),(1744,13577312603837296934929),(1745,136903225057464),(1746,75264524628598618792001709),(1747,1040432681274720431),(1748,36574286196931022201479193),(1749,544998783139414076),(1750,1085495068646301872),(1751,1040437628540108969),(1752,1121523313761747113),(1753,511804786775567017320404041085301027045410),(1754,9187564041576979726537),(1755,1040449723772100783),(1756,14497218655),(1757,98967590600810),(1758,8412526040113959207050),(1759,927840490828922958),(1760,8486430115490425069607),(1761,75264524642109965081100456),(1762,8892141388229699272872),(1763,96768767647783),(1764,100059182391339),(1765,4464548966684787605536),(1766,1008905284121591904),(1767,79171347030045),(1768,564555065922452710034360025104),(1769,1035926881885814886),(1770,136346555850807),(1771,66528104357943),(1772,8486331036854822174771),(1773,13651108582381641228307),(1774,1085495067438088337),(1775,28455084126),(1776,10335936647),(1777,96718788444595699669393440),(1778,1396146123604934675),(1779,16711983320),(1780,1035886192102858791),(1781,11142869348493644128270),(1782,1441257440988823600),(1783,1630365194696540207),(1784,106115489980561),(1785,828762948562706598),(1786,132502896590993),(1787,106115489964177),(1788,4169446097500835807249),(1789,4722911482203211546680),(1790,100615649837142),(1791,14942313113000029519938),(1792,614085967227198498465607639134),(1793,15200626082324945575984),(1794,15052993577442286829634),(1795,123617129618052973334986786),(1796,74961665921292727833493560),(1797,1914089222441812010),(1798,8523413693231168536719),(1799,10537279627),(1800,950373334453117079),(1801,9187564043776405405867),(1802,508965588342390826),(1803,123709555335313),(1804,8412728726288996737169),(1805,1026944424595398801),(1806,963817603619627025),(1807,963849490866380833),(1808,1711502563407298620),(1809,963856087936147489),(1810,4340821931162919828774562820259857),(1811,1396207703839662130),(1812,1396207703235690551),(1813,7896075762190894997590),(1814,1035951623716331725),(1815,96768768688167),(1816,9187505493132288057501),(1817,963849491604750369),(1818,10884029392041627942946),(1819,24764096606),(1820,75264524628598618456662192),(1821,67707741613836820512219153),(1822,136902151151773),(1823,1121528813669064924),(1824,4722884448507866308634),(1825,13872496542763753201720),(1826,1121521666642018461),(1827,38689795628729639024984081),(1828,75263528306233309789995094),(1829,508958439301832736),(1830,1085481321462112361),(1832,1286159),(1833,72846193342493848220860592),(1834,109420847483397865003073583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c29585db0ba1 0x8a410a40e58dba 0xbf60e98210841f 0x394a224c4350a45) (w 0x964428454788ca 0x18cc1bb88f68c97 0x19fe42a8307108e 0x1ef2341cdff1829)) (q (w 0x2cea3ecc2df05ca 0x169e2e185c50b4e 0x23de30189fb0b8d 0x2e3247cc1d905ed) (w 0x2c4140494586ee 0x228a058c2fb05ee 0x211c31983770452 0x2c9c5a04281860e))) (q (q (w 0x37fc37749558c66 0x23242a68571071a 0xae45ad49958a52 0xc1c423863306ee) (w 0x25540da899493a3 0x1a5c39486e50666 0x5f45c688b30e76 0xa044e88df31c92)) (q (w 0x212441285ab109e 0xc1c423863306ee 0x214c034867f0bda 0x22cc70142818fc6) (w 0x213c423863306ee 0x31324aac28110a2 0x318c1588d1d19ae 0x14a470a4995833a)))) (q (q (q (w 0x6740e8884d13e7 0x1d4c03f82250446 0x213c4aa82290486 0x1a43f1828110a2) (w 0x2832140c85306ee 0x34a472485431bb2 0x21444e889450452 0xc1c423863306ee)) (q (w 0x213c10380690cfe 0xa041bb8e4b0502 0xa4c4eb42819022 0x2774140467f99b2) (w 0x308a140c8471022 0x72c58c49459a3a 0x15d421985c492ab 0x15d62af88de8867))) (q (q (w 0x14a45708a410b29 0x2496505892491bf 0x189c4598697148d 0xac24e8c811060e) (w 0x21524eec291052a 0xae44ca49d193a2 0x189c47283330452 0xe2c2fb49fb860e)) (q (w 0x167c3c48a4d0a96 0x114c05a82710792 0x18fc02f86930c2e 0x26ec39b8971114e) (w 0x1a5c34c869b1132 0x35fc05aca470a52 0x1eec424882510a6 0x215440883070c4e))))) (q (q (q (q (w 0x214234dc84f109a 0x35fc30b85991516 0x27ec34c8971109e 0x189c03487e30d36) (w 0x1a6e42a8811060e 0x1eec42488250169 0xa0205ac3070c4e 0x21264088307124a)) (q (w 0x37f2335c66b11c9 0x19ac11987531452 0x2bf44a98c9702fa 0x7642968849106a) (w 0x35fc42780b5109a 0x215434d89d110a6 0x239205ac0691022 0x214411a85991712))) (q (q (w 0x1a6c6bf884f016a 0x2044183862710aa 0x1a6e2cc8850816b 0x2044424c6270f99) (w 0x35142ae8b34924b 0x185a47bc5c311ee 0x29bc2eb88fd0d36 0x15342ae86090c06)) (q (w 0x5f439d87290dca 0x21346f985291166 0xccc4fd82290572 0x1f8c429892511ca) (w 0xc1c31382811096 0x213c03480b51022 0x14a42cb8ce68d37 0x214421a8e490b86)))) (q (q (q (w 0x8a411a87530572 0x212447289e10666 0xc1c313828110a6 0x1a6c42780b51022) (w 0x28ac0768a028d37 0x147a424c091130a 0x344a47ec6051c42 0x29bc2628925889e)) (q (w 0x16f447e49539096 0x2ca46b389530c12 0x212c124824f0fb2 0x2af41ef8a7691fb) (w 0x1a7438186971376 0x369454085a687bf 0x24541de8a648b4f 0x2744042896493a3))) (q (q (w 0x10d421584f7005e 0x36945e185a713fa 0x34a4424884b0fb2 0x15342628642805f) (w 0x37cc47b817d13fa 0x214447e802f805e 0x212c424883507be 0x1a644b886971132)) (q (w 0x214c427884d0a52 0x34e448a43df80d2 0x1a408b81191436 0x169c425802e8b4f) (w 0x1a644b886971132 0x214c427884d0a52 0x1fc111402f80d2 0x16443a9864383a2)))))) (q (q (q (q (q (w 0xbc42885990486 0x21341ef85290452 0x204418386270502 0x26ec2d38853109e) (w 0x24450e402f8d2e 0x14b40ce8afd192e 0x278c30243df80d2 0x359a3ecc2810c12)) (q (w 0x36944eb484992a6 0x1f644248aaf1652 0x8a415c8df30326 0xf7c01788e50666) (w 0x189c140884b0b4e 0x1a405a8811060e 0x1c4285402f8d36 0x28a413b87530002))) (q (q (w 0x5c4618a2b05ee 0x1a5c082806b0082 0x241c4fa866b10a6 0x1f8c0ec83d911ca) (w 0x2d4427869b005e 0x1eec4128627060e 0xa04286881100d2 0x1062c08360805f)) (q (w 0x148205ac1931a3d 0xf7e21683d994de 0x29ba285c9bb1bdd 0xf7c2914581885a) (w 0x14044fe8e4487bf 0x76450488ee8b4f 0x1a6e27d8e228cd7 0x1f6642583df1c3d)))) (q (q (q (w 0x1a723f1ce1d1021 0x286c178469d9b3e 0x4fc23487951282 0x14843ec8775099e) (w 0x2044034869b153a 0x2c4a017c02f0502 0xa06171857304a6 0x156234dc0710425)) (q (w 0x7dc09647d986c6 0x129420688449093 0x122247bc5170a32 0x4a47ec3470696) (w 0x1ac0be820b044a 0x23c668420b8452 0x241e11e8336811f 0x24224a9c3691449))) (q (q (w 0x2b0a4ddc20303f6 0x27461b284a3080a 0x23dc28b84a50ec5 0x1e946a188f491ef) (w 0x201a47ac8f709e2 0x1d7a47bc8030ae6 0x278e64f87510816 0x145c20d84a5110d)) (q (w 0x15ec2ac49f58a32 0x27ee5c186048af7 0x1dba504c62310bd 0x2fec3b64a0b894e) (w 0x28d43b74a1d9422 0x5f43ec4a239422 0x289611a88a28fb3 0x198a515c00b1b79))))) (q (q (q (q (w 0x21c46404a31837a 0x1d8c162874a946b 0x291e19a83330466 0x293640780710e99) (w 0x31aa21bc3d1086d 0x347a490c1871242 0x14d42fb4a658332 0xae415a4a818a72)) (q (w 0x2a2e10a833702fa 0x3812561c5730c11 0x346e84b198626 0x28644414b27800e) (w 0x1c461c887109433 0x2cd631682351341 0x289259dcc050b75 0x53c3a24a258c62))) (q (q (w 0xda42a84b41828e 0x20fc2cc884096b7 0x2e2644981269707 0x134626882c51aed) (w 0x2c003800d0d55 0x1c00686a897f7 0x20bc4974c238016 0x2db261dc7cf10d6)) (q (w 0x80c6484c8182fe 0xd8c0d14c9f8b82 0xb6e34482da99a3 0x1702344c43f0d49) (w 0x7cc5154ce78406 0x33ae0c38d3c83e7 0x220a6cfce250ea5 0x76443f4da583b2)))) (q (q (q (w 0x20d66cf88349b7b 0x1d546b5807111c5 0x5d41324d9f906e 0x53440e426582e2) (w 0x21b46114dd18f02 0x37661b488789847 0x37f63b984b71089 0x1d0a701c40b117d)) (q (w 0x37f42068763096e 0x2c9a70ec5170a32 0x52c3a24b278eb2 0x1e926e7cdcf0eca) (w 0x13c43c94e1f89e2 0x388e27887a09c43 0x389612b825f1845 0x2472724c25b1995))) (q (q (w 0x129c3be491d85c2 0x394e5598a349c9f 0x186272bc9dd1a3d 0x34a6bfc8551afe) (w 0x11b6092812b08da 0xcea72cc6cf0e59 0x342c7014e5b84ae 0x396e18f8e5a9cbb)) (q (w 0x397e12c8ce70679 0x346a730c25d1a51 0x346e72d833f063a 0x35da72dc4450931) (w 0x4542724e539ca6 0xb8c6b78bcc9cc7 0x210c20687609ccb 0x213c0ec87e09ccf))))))) (q (q (q (q (q (q (w 0x24cc2de8bd49cd3 0x39ae0d089810776 0x39ac0d289891805 0x9ec6a382291cd2) (w 0x5f410381790522 0xfb42724d478a5a 0x39a6559888487db 0x396e1bc89031cb5)) (q (w 0x33e45988e111265 0xde44818bd5088a 0x221a481c5890a86 0x21f44418a1913e6) (w 0x6844c049f39112 0x150c72d4cf98e7e 0x396e15c8ab29c23 0x1cfc4c48d9d09c5))) (q (q (w 0x29960b88a649b3b 0xcf2735c2af0b11 0x14f42aa420f841e 0x39a673488869cdb) (w 0x23143af8cbd1161 0xb8453248c58ec6 0x39c61bc84989cdf 0x362e00580071b15)) (q (w 0x20f2739c37911b1 0x15dc6484e758abe 0x39de0b7825d0aef 0x39e6015848f1555) (w 0x16e273dc40b0ee5 0x15cc5c84b3b9676 0x387c72387629cfb 0x23746374e47910e)))) (q (q (q (w 0x275c68f4e7f846e 0xa445894e81936a 0x28b62af8a2c9d07 0x17a6a6cd4d1625) (w 0x3a16442887f1b26 0x30ca65dc5991975 0x21e443d88770bb2 0x3a1e2cc87389867)) (q (w 0x22cc36988f51069 0x23d63cd8bfa906b 0x22fc462841b1c45 0x23164598717156a) (w 0x1d4c4288e3b0f29 0x17b428688c5094a 0x764024861e97f7 0xbfc18f82291b76))) (q (q (w 0x388e616833f0686 0x340250ac16f1429 0x123c2654e3b810e 0x2f945e78e6508ce) (w 0x14b473e85731aca 0x39961dd8d00979f 0x38ee7328e3b07f1 0x8a41db8d5106c1)) (q (w 0x31c10a847109ca 0x17a40be806b0176 0x2abc51b813b0566 0x38ec004811701ce) (w 0x19d41d583ff09ce 0x187c41a88bf156a 0x2bf401b8d0b099a 0x2f3c7378e231b9e))))) (q (q (q (q (w 0xa4410740378a1a 0x113413e40bb8cea 0x11cc7378acf1a8e 0x9f405d861e841f) (w 0x1ac10780930012 0xad40be8d090276 0x81c01b80f10566 0x9746a6403795fa)) (q (w 0x350a05dcc2d0686 0x3b471d420f89e2 0x83c45f43ab9b3a 0x16f41d58471956a) (w 0x2abc59f8603093a 0x3534148833d0526 0x81c05d8a13142e 0x20d62788ca08bd3))) (q (q (w 0x1b4c6e784711c3a 0x20d445f4acf9166 0x2b3c1d583ff117a 0x353455785e91b9e) (w 0x81c05d8dcf142e 0x129c4284037806e 0x106c3d040bb8f02 0x345c42743ab8e8a)) (q (w 0x20d608789748bd3 0xeae45f8ae30755 0x25d63b284a70f29 0x373c2868d0b0755) (w 0xd0c2b38b7a959f 0x2f3e01b8207185a 0xdc68bca6516f5 0xa4419e4d43840e)))) (q (q (q (w 0x284e7408a1304ca 0x1c0c25b8a2d0e85 0x1cf472388a1114a 0x81c6a18a13118a) (w 0x2f3c6e780370a1a 0x231603a81a8806f 0x284e68081a1146d 0x2dba516c0751709)) (q (w 0x17644664b8581da 0x2e144628d00979f 0x13c46d54d43916e 0x351e35386ab0d5a) (w 0x351a01bcd43006d 0x4e26a1c6ab0622 0xeaa6a3ccb501e2 0x339c1a043ab9b9e))) (q (q (w 0xa944c04ce784b2 0x2a4a152c04f0126 0xea6cec005034a 0xee05180a70746) (w 0x1a8c35688b90d51 0x1a9c55986ac8147 0x387c1ff8a54814f 0x22cc55a88bf0e2e)) (q (w 0x295618f89988747 0x28d415c8d0b1565 0x43c09a4e239aee 0x295471180f119f2) (w 0xb8417182dd1aae 0x394c12c83a299f3 0xb8416e850d1a16 0xdc15c82e31b9e)))))) (q (q (q (q (q (w 0x4d415281388747 0x33e41d142a581e2 0x2bf415280370a1a 0xc7c7294cf9840e) (w 0x43c09b804b08da 0xeac711cd57014e 0x2bf41528d0b19f2 0xb7415c850d040e)) (q (w 0xeae01b82e105c6 0x35dc6c284b71175 0xb7415c8a5512c6 0xe8c01b82e305c2) (w 0x33e64c481388747 0xbc26cec0f11b3a 0xe8c5678e2301da 0x81c1d58d9d1a16))) (q (q (w 0xb8c16e82b90a1a 0x5aa1d1c03705c2 0x262c6a343ab81ce 0x388c6a38d0a959f) (w 0x394a711cb851aae 0x4dc026803b04ae 0x342c4c68d4300ea 0xb841d18e23170a)) (q (w 0xae4171850d05ba 0xde1d18acf006e 0xee3b180711089 0x2972026caf90ec1) (w 0x96c71243a3840e 0x2b3e1ac8bac94bb 0x31aa57cc8651905 0xb7c6b74bad8a12)))) (q (q (q (w 0x33e0ba80ce98d7 0x2b72641c1711b61 0x15fc14045078a0e 0x2b763148cde8503) (w 0x2f1a4d9cd511365 0x14d404d4bc786b2 0x337e22e8d608137 0x38e22d2c5370b49)) (q (w 0x56c4ef4d4386ae 0xeae07683aa93bf 0x27d24a6c15b1299 0xb8c5e645058a0a) (w 0x2f360b78c9c93eb 0x19fa4ebc9b513ad 0x188459d467f936a 0x141e31585069677))) (q (q (w 0x26825e3c39f178d 0x188c3e849a18c5a 0x151e6a885468fa3 0x2eb20d8c5090361) (w 0xd5c66d4c9d881a 0x20f465c88b099b7 0x3a1443c4d619082 0x364c54b4d6f910e)) (q (w 0x2a5e3c0888710a2 0x36c635581410ed1 0x2102711c1f91455 0x3412693c8791a4e) (w 0xb8445b4d0584b6 0x3c409c8d9d1312 0x22dc6aa89809c4b 0x3c409a8139009e))))) (q (q (q (q (w 0x38ee2cc885c9c73 0x13cc2fb8c050c2d 0x36ac16888a712e2 0xc44559873b15c2) (w 0x397c6484e478bb2 0x17dc024855d0452 0x2acc30f87170572 0x176442e81d91166)) (q (w 0x15742e34049806e 0x1d72729c22907fe 0x397e0ec8dbd046e 0x23762cc88dd15b9) (w 0x218c43085d91c01 0x22dc5094e0190be 0x382415c8d169427 0x216c43188610bb2))) (q (q (w 0x380601b82071c02 0x4dc53580750f81 0x383c3e04e09970a 0x2e145008e089ccb) (w 0xcfc17f80489403 0x28047008d0b1cb6 0x12601b886310c2 0x28062928b2f099d)) (q (w 0x213a700ca670872 0x2376426885111ba 0xd0c5bd82650acd 0x333c5594567840e) (w 0xd0417f8e099b56 0x232c54b4e5b8452 0x1dfc1c78a769197 0x22ec381849d0956)))) (q (q (q (w 0x396c46e85d91bbe 0x12410388cb13e6 0x2eca1c7c5670572 0x222444284ab1ae6) (w 0xae41c7878310a6 0x39ac09a438f8ace 0x33ec053456785c2 0x2bf42b38119014f)) (q (w 0x232e1038d170572 0x159c46581191229 0x81c68b8afd131a 0x284a1c7c38f0a5a) (w 0x1a8c61683211c1e 0x176472388cd0d56 0x1aa467d81550d2a 0x1a9c48a87690d5a))) (q (q (w 0xd0c0fd88c5131a 0x159e1c78b85067e 0x35dc3de84ab1175 0x245234ac9631b0a) (w 0x2e14462898d014e 0x29e1c785670572 0x4e21c7c04f0125 0x24a2b3c0ed1aaa)) (q (w 0x109426784691282 0x13ec2918521153a 0xe9456548cb95aa 0x5e429285231402) (w 0x2a5e22e84e491bb 0x4dc68bc05309c9 0x5b4735c1191cb7 0x39be29084cf08ba)))))))) (q (q (q (q (q (q (q (w 0x39bc73ec4f713f9 0xc840bc88dd085e 0x159c0fd825f1196 0x2634103833f0686) (w 0x171c1d28a009197 0x2a5c29048dd8a4a 0xf9c08c84f7075a 0x21143568e8593fa)) (q (w 0x1cf435e8e090076 0x382646e842507fe 0x33e60768afd19f1 0x13442186bd1d09) (w 0xffc704873d0d4e 0x33e421a88dd084a 0xd0417f820311ba 0xb7434a817704b2))) (q (q (w 0x24744c688cb0572 0x1261038049014e 0x29e15c82e10d29 0x232e0b881c713e9) (w 0x347c003800d1a35 0x342409b48dd8642 0x24e410a806b19f3 0x6840be82290e7a)) (q (w 0x23741488b1313ba 0x19dc4da81fb16f6 0x81c17183431196 0xa0430148dd8092) (w 0xa0617182910536 0xa044fa85731a99 0x19dc1a188cb11ba 0x126103804905c6)))) (q (q (q (w 0xe3e09c838f0269 0x32a246ec59915b9 0x37bc47f88fb0a66 0x103c5d648ff8b32) (w 0x21f401d884513eb 0x103c4714e098ec6 0x3a1647e882491c7 0x7e2928a57003d)) (q (w 0x22ae56e88ab1161 0x1d8c282841b0e0d 0x218c42a88871106 0x16642ec88aa8a0b) (w 0x218442f885d10b6 0x16643798adc8e0f 0x1df43c186f38a52 0x214c379884c9157))) (q (q (w 0x1e02379c8ab0956 0x2acc6b948ab8956 0x12ac3be4a579766 0xc446194e89909a) (w 0x1d946b887829867 0x1e541888d7e9ae3 0x147c2738d710956 0x1bf439485bb07fe)) (q (w 0x3a2e24e855f1166 0x217c3bb8e470f2d 0x2fec41387bf10c2 0x27644d94bfb9a16) (w 0xae416e869493b3 0x1c1a34ac2450496 0x1c1e6858bfb1b9e 0x1e943c281410a09))))) (q (q (q (q (w 0x8a438388631c3e 0xb7419f450584a2 0x362429d8d8712ee 0x1414383c2450496) (w 0x220c70f8a608a0b 0x39a43948a5710c6 0x24dc68582ff1166 0xd0c19082b903ea)) (q (w 0x141628289190682 0x35dc6c288cd15f1 0x1a5419f831d1846 0x91412585051a16) (w 0xc7c05349378e0e 0x24dc48c83410686 0x14160248bc50a0a 0x280429283991851))) (q (q (w 0x17c463783ff1ac2 0x24de38b86fd0abe 0x148444284e70d25 0x32f24bbc49d1d16) (w 0x24de45988cd126e 0x139c54e898d1cdd 0x1ca449b88850d26 0x91419082511166)) (q (w 0xcfc2b3822905fe 0x12400987070d2a 0x391c3ce49378a0a 0x20ac43d88790efa) (w 0x4c38389370f8e 0x1cac4bb49378092 0x8a428289371d12 0x1c1c34a833f05fe)))) (q (q (q (w 0x6a249bc0490026 0x26342b386ad1926 0xcfc1228321126e 0x159e02480130d2a) (w 0x308c6bb8d851b51 0xc747158af912c6 0x92c34a833f0ace 0x1240098707048a)) (q (w 0x1a5652b8e688acf 0x1cac6bf84ab1ae1 0x1a5424e852109ce 0x33d451c472b85fe) (w 0x139c5338523153a 0x22cc394888313ce 0x29c18f872b110e 0x246402480130a0a))) (q (q (w 0xd0c15c834105fe 0x14b46c440a78ace 0x159c1a182e1014e 0x3712053c0490026) (w 0x247400982531232 0xd0469080128a0b 0x29c282817704b2 0x106433d40498092)) (q (w 0x279c33385b4814f 0xd044b8870305fe 0x17f411487190e3e 0x10662af8599120a) (w 0x321a2b3c31f12cd 0x7044a246679a3a 0x1482395cc9113b2 0x227c6fd490589f6)))))) (q (q (q (q (q (w 0x218442f88630bb2 0x36ec46e8c22926f 0x914125822915f2 0x17e42af8dd291bb) (w 0x35324a2cc231b0a 0x23724b3cd1f037a 0x9141258c231c6e 0x25de619879c91bb)) (q (w 0x367252bce390091 0xb8416e804911ba 0x35e44f948dd94ae 0x24da46eca5711ba) (w 0x16d425b83ff0a4a 0x1bf42ec8cbb0f06 0x1c5c2fc8695093a 0x295c15c855f1166))) (q (q (w 0x22844828976926f 0x298624e88b30e52 0x1e842ce84f50e71 0x12c413889050f12) (w 0x1e046b788a50bf2 0x1f3c4178d9310fe 0x7945308937110a 0x1c5c4f5849d128a)) (q (w 0xae44598ae10d2a 0x24de52b82e105ba 0xf2422d85df125d 0x24be1888bf10c2e) (w 0x158449789490f49 0x21cc41987d70ac6 0x1ca40f285290b32 0x158e6ef87051166)))) (q (q (q (w 0x7442b18e2f0a99 0x14a446387050b22 0x27cc6bb8ddf0b32 0x2224443887d1106) (w 0xb7417088dd126e 0x104c053456394ae 0x104e6508796814f 0xa1a05ac1710169)) (q (w 0x70448148dd96f2 0x7065ea893d1c22 0x351a471c23711c5 0x3c409a82a5022e) (w 0x1242b182a595fa 0x8840fa89d29207 0x67438383430682 0x2602383c5631206))) (q (q (w 0x3c46ab8135021e 0x1c1c2b1804915fa 0x1c1e6cf885c8ac7 0x240e170824b1329) (w 0x12249bc2dd1859 0x2b3c1b049459c4a 0x25124a4c4f709f2 0x2852024c049054a)) (q (w 0x2d2152c17105c2 0x2ebc282494585c2 0x94c10389451366 0xd024f9c5630092) (w 0x265416e8c8b03ea 0x27cc0ce82211206 0x158c02482531aa2 0x158e5a98b128093))))) (q (q (q (q (w 0x240e17f81d105ed 0x2ab24f9c24b0685 0x22fa50ac7631a16 0x64c68e4a579a16) (w 0x1e0c2af8a6294c3 0x12dc45088a50e2e 0x11b2531c6951166 0x18e0b58063022a)) (q (w 0x2eb24bec0eb12f9 0xb5c5a24aad8816 0x1a8c49486a90ed2 0x2d165e7881e95f3) (w 0x20725a9c14b0e99 0x1e0a5a2c819168a 0xb5c3c0877d179e 0x5343b44b45968a))) (q (q (w 0x2f3e04281a8975f 0x2d162868b4514c5 0x1de43bf8599050d 0x2284452888f1122) (w 0x17d42f984b7095a 0x2d1437e87290dca 0x1434459873b14c6 0x305445142878092)) (q (w 0x2ad47028dff0626 0x17ce2f98ba09123 0x229615b80c70e7d 0x4ea531c4b70edd) (w 0xb5c3c14b4580ea 0x534514874297f7 0x2d4c3b74c33829e 0x30ce6198a2916a7)))) (q (q (q (w 0x43c3c781410edd 0x45c50d8980990f 0x33d608787649977 0xbba690c14d028e) (w 0x3406680816902da 0x321a5d7cbaf1251 0x392c3f94c879a42 0xa1c0248821110e)) (q (w 0x35c653586ac9a43 0x1b4c2868bd31429 0x348404488f31166 0x1d8a50ac287110e) (w 0x387c5c682431c1e 0x1b4c50a884519ba 0x221c02488211166 0x39c4c24a15850e))) (q (q (w 0x5f446488889af3 0xfec4418c2106c6 0xffc20d87630106 0x2854690850d14ae) (w 0x295e143888710fa 0x143452b8e5d1089 0x144a52bc287110e 0x21142058e03093a)) (q (w 0x3ac47386bf1af2 0x348450a86ad14ae 0x46450ac287110e 0x285650a8287131e) (w 0x355c52bce0f0d59 0x51c0a787a50ec6 0x1241438821142a 0x1f363e689c6850f))))))) (q (q (q (q (q (q (w 0x206a50ac0771839 0x307640c881f1192 0x17dc16a85651121 0x229c2ec8ab31816) (w 0x348645986970e76 0x23ba483c2d5120d 0x93c5304d7f8466 0x1dfc6bf874294c3)) (q (w 0x36ac25986829aff 0xc1c6908b8d1816 0x214a341c8b30d2e 0x3a1442687bb1a42) (w 0x1f4c3da47bb890a 0x1ed62ec8cb91062 0x224641887d31121 0x2e7e2fb8b9f0c2d))) (q (q (w 0xffc2ae89cd0b21 0x22fc2fb852903b2 0x1c5c5208a631036 0x207c45985d915c2) (w 0x1a0a4e6c0131032 0x1a0e3c187710ece 0x138c06a80f10f75 0x4c272843d0f92)) (q (w 0x1c5c54088e70d96 0x1eee55a84e71166 0xb542ec83891121 0x14f45d985f70e2a) (w 0x1eec6058aeb0aba 0x273445f8a8107fe 0x22cc38b8697050e 0x1a0a3ddc0490026)))) (q (q (q (w 0x1eec25b88a10ef2 0x14340248013139a 0x2bac2724683850e 0x2f2c2fb843d0aba) (w 0x14a438b84e707fe 0x206c4598ab5117e 0x207c53185d91032 0x14bc1fa87b48f77)) (q (w 0x17145cf81e51a8a 0x8a416a872b0b86 0x1a5c1838b8d0666 0x2a0445f83ff0e52) (w 0x18f2395c8b30e2e 0x2204702859303aa 0x17641c488310fa6 0x17dc38a82d50c1a))) (q (q (w 0x2bac2ae853d1766 0x302c540872b075a 0x1a5c38b8a4107fe 0x22cc5708ab5117e) (w 0x31e0638b168c1b 0xa1c341860d0f75 0x165c4d9460d8092 0xc1c5c686170452)) (q (w 0x1ca434b8a610be6 0x12744be8d011166 0x1eec30684a5005e 0x17ce02482870d06) (w 0xfd2306cc99101d 0x13c43c74683943e 0x764571879e8e57 0x2ad439583071646))))) (q (q (q (q (w 0x11c41ff8ad08f6b 0x1ed40098a15117e 0x11c60828055022a 0x45c0888ae30d55) (w 0x46465d447188e2 0x12423884a50f6b 0x18da238c5f3050e 0x1ed202bc057009e)) (q (w 0x5343a145f388e6 0x30cc5d747b5829e 0x1eee238804914d6 0x124643871b1a01) (w 0x1d32448c4710f76 0x1fc5a0878f028a 0x2ebc05e810d0272 0x11c402487bb190e))) (q (q (w 0x110434444719122 0x1eee0118c208d13 0x66c00280030e7e 0x273652783769123) (w 0x4e250ac3b714dd 0x3b4002873f004a 0x298666f844e949f 0x11d623a847713e1)) (q (w 0x18746c989ed1add 0x27b60028d3888ef 0x27c654384e111e5 0x319a543c11915d1) (w 0x14c1fd4ae98122 0x35d44b2800a962f 0xd8c21e8b0692cb 0x229c58a863f0bee)))) (q (q (q (w 0x1ca439788990e6e 0xd142af85290c3a 0x21c44348d8310ea 0x379a44cc86510da) (w 0x1c0c57b4b078982 0x22c41d6871f17b6 0x166430e849d137a 0x273c31f48b18abe)) (q (w 0x211231fc61d0b32 0x22c24dec8550a12 0x1ac435186a70bb2 0x18fa458c6a90d5a) (w 0x11d446083ff08fa 0x17642af85290a3e 0x1ac435186a71162 0xddc35489150d5a))) (q (q (w 0x18fe0438a0288fb 0x11f6527898d08fa 0x157c29484750e8d 0x1a9c2ec85990c2a) (w 0x245435686b10d46 0x21c4c6861d0d52 0x11f427384d90c6e 0x17cc09a4475949e)) (q (w 0x11d43a3c0f108fb 0x29841bb4475949e 0x4645148e5b1163 0x230623a8a4f14f6) (w 0x293c4c681a914f5 0x36046b049cf88ea 0x2a9430e86f312ee 0x229c37e89bd153e)))))) (q (q (q (q (q (w 0x19b433788af12e2 0x8dc54f81d911de 0x273c03580851546 0x46451484fb1542) (w 0x2a944c68a7b1182 0x1d1c23a8a4f06ee 0x1f145804475949e 0x293c31f8475149e)) (q (w 0x294c28587288cdf 0x14a426c863717e2 0x1a8c35386ab0b32 0x139c30e86a90d62) (w 0x19bc31f837709f6 0x2602285c98d149e 0x3c42608a8712fa 0x11d452783770a16))) (q (q (w 0x18fe5e384388a17 0x344c537866f8a4a 0x29ec08c8a291162 0x293c4c68a7306ee) (w 0xe12379c50b08ea 0x379c24c844715ce 0x1bcc07884c114e2 0x293c1bb84750a16)) (q (w 0x1c5429e8aea870b 0x225c29e871c88eb 0x11d41d28aea8a17 0x13645288a6f17b6) (w 0x225c29e8b3d07ea 0xddc2128a4f1c5a 0x293c23e46f3870a 0x1bce379847d81e2)))) (q (q (q (w 0x1c5629e853f0b7d 0x13e456583a50a15 0x1c7653983770a46 0x2abc594824912cd) (w 0x15fc2ff8a7b0b86 0x293c57583b9079e 0xe14379871d14e6 0x17fc10e85c48773)) (q (w 0x139404980c7114a 0x29ec07381170276 0xd841dc8449149e 0x1c742638a73098a) (w 0xee61bb83850de6 0xee400481191249 0x13142638a7306c2 0xddc1c286f30e3a))) (q (q (w 0xe1438e84c714fe 0x14943798a7306ee 0x39ac53d43b986ee 0x13dc527845d131a) (w 0x13dc290871d86ee 0xe1453983b913fa 0x316a1c2c6f306ee 0x2144c443b981d6)) (q (w 0x17cc1dc88f31302 0x1bcc1c28a4f01e2 0x1bce2918376870b 0x253a222ce6d0889) (w 0xfd4043837314d6 0x293c26c84dd07f2 0xddc27b84f9070a 0x2aac22247478de6))))) (q (q (q (q (w 0x1d1c1c2852d0a4a 0x283a458c377149e 0xd8445884c70af2 0xddc37984f909ee) (w 0x15e63a38a73070a 0x15e4379c9490a45 0xe141bb874714e6 0x30f40b2893c8af3)) (q (w 0x2e02151c3790546 0x11f42bc47478916 0x29ec08c84e48af3 0x1c744c688d7089e) (w 0x11f45398579149e 0x22c629083768e3b 0xe5c5d2471d8e3a 0x13e427b83610742))) (q (q (w 0xe141bb8a730e3a 0x345238ec47d0af2 0x23064a7844f0232 0x33e41588ce90aad) (w 0x234c73783f104fa 0x293c460835f098a 0x10841c2842508fa 0x2634296871d083a)) (q (w 0x299213ec3770af2 0x9f4290438592aa 0x21c4a7427d86ee 0x13dc4c684dd026e) (w 0x10742108a4f04fa 0x9f61bb85790e3a 0x318223ec9c30f19 0x2fa22bcc009017a)))) (q (q (q (w 0xae4620471d8c3a 0xdc2469c0d51183 0xb2c3bd49258596 0x12fc43a836092cf) (w 0x147467f49778982 0x13dc27c8361072e 0x127449285fa939f 0x1c447149258c3a)) (q (w 0x280e0a1874291c7 0xa62514c0ef16dd 0x34dc3fc4a4f821a 0x226453f4a5384fa) (w 0x35424788b50a16 0x187426e852d026a 0xdc416584e7093a 0xddc25d84f912ee))) (q (q (w 0x137609f877a86e3 0x1dca285c98b0f89 0x5243a247c58956 0x136c1fc4899827e) (w 0x280c3b244db826e 0x1d7c0a4878092ef 0xddc53f85229407 0xdc42914a619b72)) (q (w 0xddc6dc8a611002 0xd7c267437184fa 0xdc61b88db914c2 0x29860af81690b11) (w 0x299663d816518f6 0xdc41bb84bf0a49 0x1bfe12186fe94f7 0x2a1e42985091085))))))))) (q (q (q (q (q (q (q (q (w 0x2a7a492c92514a5 0x165c2df8aa5068a 0x249438c89710c2a 0xe942738a870bb2) (w 0xddc30e8db9153a 0x185653d89bd06e2 0x36e2492c31713cd 0x148c30a837113aa)) (q (w 0x14243fc437186ee 0x1dd230ac27d0ff6 0x26d23fdc7730a12 0x27560bc817305d6) (w 0x2e9a23ec47d1009 0x1c545a84a538ae6 0x155c0de8d2894f7 0x1a2a555cdc30ae6))) (q (q (w 0x131c260852314e6 0x2b9e1bb83710a4a 0x136404886631611 0x14ec0b9853d09b6) (w 0x1304291827d0d16 0xdc41bb8525098e 0x1a74456437195ce 0x136e1b883ff0486)) (q (w 0x1eb234ec17d0fc9 0x2c323d6c37107fe 0x379c22f846b1662 0x3d409c48ad8982) (w 0x1a2c5424ae794d2 0x2bde1b88377085e 0x1d7c586c1431a75 0x13dc27d8cd50f42)))) (q (q (q (w 0x2ca61b8837709ce 0x23a45a0c1110255 0xf5450187ed05fe 0x127425d889b19aa) (w 0xb146c98b291162 0x2bdc4038887110a 0x1fb61b8827d06ee 0x139c27d8b0d0f35)) (q (w 0x5245c54b0d86ee 0x148424e877b1653 0x10d46c18759161a 0x5dc43a886d09a2) (w 0xddc3f6817902e6 0x124a3f6c37104fa 0x273c1bb4b0d872e 0x46435449cf86e2))) (q (q (w 0x1d1c22284e506fe 0x235c3c082cb08ee 0x22c454e849d0976 0x221c4428275139e) (w 0xdc413e8af7100e 0x11de1bb852d1316 0x198c432818707c5 0x9f4400853d02e6)) (q (w 0x35441298b7300e2 0x1d641ac861d06ba 0x21c41b88377086a 0x11dc41d886910da) (w 0xf8e3f680390a5a 0x1d8444084db0f05 0x25c4183861688ef 0x18742ec85fb0e32))))) (q (q (q (q (w 0x136c3c247ed8b32 0x9f450e87ed0ec6 0x1d742ec8b2889b7 0x11dc26d88830efe) (w 0x287424e84bb19aa 0x9f41bb89cf0a42 0x1a9a3f6c3e306e2 0x1d1c1bf84e50232)) (q (w 0xb2c20c887b088a 0x202444488810f06 0x14b42d5827d0c3a 0xdc446b849d153a) (w 0x262c4e788b10976 0x2d5c53b441986ee 0x1c7c4b887030c2e 0xdc41ff861d0e32))) (q (q (w 0x2bd453b47198b32 0xd0c19f822905fe 0x166438c85fb0572 0x1c661b883ff0c3a) (w 0x4d45cb81190d61 0x174c06a843d0272 0x1c5c34387371882 0x9d416585fb0e46)) (q (w 0x176438c88050efe 0x174e4c5827d0c3a 0x1ab40778b970271 0x1c7e4c584e50232) (w 0x1c7c270848d0269 0x12ec46b84190ba6 0xe44e788b1093a 0xf8c1b883770fda)))) (q (q (q (w 0xd0c52483408833 0x2314514850a8ba7 0x10641ac835d0872 0xf8e1b883e30b56) (w 0x10661b8893106ed 0xddc20e889b1399 0x3142285c3e306e2 0x24409b813901de)) (q (w 0x219429487ad0fd2 0x21b43ac8a3517aa 0x14f443a880110d2 0x5e429d817302ee) (w 0xf8c21284270a16 0xf8e1b8827d06ee 0x142e1b88bc70d15 0x14841bb84c11bce))) (q (q (w 0xf8e1bb83e30982 0x2c7218bc3170dfd 0x15542ec85091cea 0x9f42968a8700d2) (w 0x166434583970742 0x13dc53989fd154a 0x139c1bb83e3153e 0xf8c4de837107fe)) (q (w 0x1c7e43683608dff 0x21c449682b908f1 0x1d643cd83170072 0x212c43a880110d2) (w 0xffc13e893102f2 0x109c27d84e707c6 0x1bfc21284210e3e 0xdc41e8837709ee)))))) (q (q (q (q (q (w 0xb2c23c8068862f 0x26f430a827d0ff6 0x1e0237fc3e3150e 0x201c44284790596) (w 0x9f41b88377084a 0x109444383e310a2 0x1c7e1bb83710dfe 0x1bfc213847908ed)) (q (w 0x1a438f837106ee 0x11de162827d07c6 0x22d41f8837d15cd 0x1e0c4df80df10f6) (w 0xffc13e861d1102 0x1c7c37f83e306e2 0xf8c03484790a5a 0x176438c447984fa))) (q (q (w 0x11e4165877f0f06 0x127423b80390e3e 0x11de18b83770a42 0x365c26d87190071) (w 0x9f423b88051012 0x1c7c1b886ff084e 0xc5c1bb8521093a 0x11e664d82ec88ef)) (q (w 0x8dc48c83430fe6 0x244c50c47198452 0xbfc51f82f7020a 0x191415482b9067e) (w 0x1c6453b87090d0e 0x9d43c2803901be 0x220c3b1888909b6 0x109c1ff84771016)))) (q (q (q (w 0x1a438f83710dfe 0x148424e827d07c6 0x2a8218bc31706ee 0x1c740a485210b02) (w 0x1a2c06f82c3060e 0x1a430a87fb150e 0x9f419189d507c6 0xdc41bb8317178e)) (q (w 0x11dc20c8b0088ef 0xc8c18b827d13aa 0x21b44988b0088ef 0xdc41bb8425062e) (w 0xddc285831689b7 0x329a285c3e314e6 0x2a8c5d38dbf03ea 0x246466583430682))) (q (q (w 0x16d411482370aba 0xffc13e861d0b72 0xc5c2628cd51542 0xf8c1bb837114e6) (w 0x22c55445b58a5a 0x744113813509ca 0x28fc17b8aa3020a 0x5f419f82ff11f2)) (q (w 0x191462082ad0572 0x9d42da87090d0e 0x2a7c30a827d150e 0x2e6c552837111ae) (w 0xddc18b8521098a 0x2e6c5c183e314e6 0x37c2858521098a 0xc5c30a8a730ff6))))) (q (q (q (q (w 0x9f41f180690a12 0x14261bb84770072 0x147418b8de70831 0xdc220cc37106ee) (w 0xc5c1bb84c504ce 0xc840488ad48a17 0x8a411b83410fd2 0x21c22dac17702f2)) (q (w 0x1c2434389b51182 0x1dec06f85b514ee 0x142c40088690eb2 0x109c26d84190a42) (w 0x1a423b80390a12 0xf8c1b883ff04fa 0xa3201cc377062e 0x4ea13ec0cb04de))) (q (q (w 0xc1c197428d811a 0xcbe44c8976862f 0x1fd21b8c0391165 0x189c19943779446) (w 0x9c011849887c7 0x188431188868833 0x136e311884088ef 0x246c284c03911cd)) (q (w 0x16d65ab89e68a17 0x18563ae814b0efd 0x1dfa30ec0391719 0x2ad237fc81b029a) (w 0x189455a47098072 0x16d453b47198072 0x1c7648f8c108b6b 0x1d5238fc2d70ee5)))) (q (q (q (w 0x1c8e3da87770292 0x203a39bc14d0f81 0x61c338474791ca 0x15fc58546718072) (w 0x1ed621885248f5b 0x1fa616481830555 0x19f23f6c1f503c1 0x189c40e467d9bce)) (q (w 0x1b8466547f38c46 0xe445e46e185d2 0x22c671d885e8ff7 0x351a459c2c30161) (w 0x92c66548b59aae 0x39246158dd2917b 0x2bc43fa48c19c7a 0x354246bc03906ee))) (q (q (w 0x14f433148e78452 0x2924bbc53b02e6 0x95421940a580ea 0x26f6167863a8867) (w 0x26fe3918b531025 0x3742474c8e91039 0x117c59649cd8816 0x1d6c0c3874a939f)) (q (w 0x15de0b785769447 0x1da2524c19f1835 0x2e0c2c84a739c1e 0x6542bd4a87907e) (w 0xdfc0cf855a8af7 0xcfc4a38986953f 0x119458249478682 0x1894504498788be))))))) (q (q (q (q (q (q (w 0x1cee01c873a9413 0x1e6a4d0c0391341 0x32e442244dd89ba 0x120601c84809543) (w 0x145a28dc0390a35 0xe428c45178072 0x145601c85148a33 0x1222243c039090d)) (q (w 0xe424244898072 0x120e01c8482890b 0xfa21f3c03907cd 0xe41f243e98072) (w 0xfae01c83ea87cb 0x2bc2551c0391565 0xe45794aa58072 0x22ee01c88ba9567))) (q (q (w 0x187a392c0390e49 0xe4570461f8072 0x1cf601c873c956b 0x2bb2570c0391755) (w 0xe41b64aed8072 0xe5601c839486db 0x1b52289c0390a25 0xe41da46d58072)) (q (w 0x4e01c8012876b 0x31f245fc039117d 0xe44a84af18072 0x232601c88c892a3) (w 0x33ca579c0391795 0xe44d14af58072 0x233601c88cc9347 0x36aa39cc0390e71)))) (q (q (q (w 0xe43464af78072 0x2c0601c8df88d1b 0x372a097c039025d 0xe46ef4b0b8072) (w 0x2ca601c8e14963b 0x1f42506c0391419 0xe472547d18072 0x228e01c88a2965b)) (q (w 0x1f8246fc03911bd 0xe44b047e18072 0x248601c892092c3 0x2c8a105c0390415) (w 0xe447e4b238072 0x2d4601c8e1c91fb 0x289259ac0391669 0xe47204a258072))) (q (q (w 0xde01c803696a7 0x22e234ac0390d29 0xe474348b98072 0x2dce01c8e7e96df) (w 0x1412051c0390145 0xe45d945058072 0x2b8e01c8ae29703 0x1225c5c0391d09)) (q (w 0xe423840498072 0x1f3601c87cc88e3 0xa1a5c6c0391839 0xe470142878072) (w 0x1fae01c87ea972f 0x29ba01cc0390ae9 0x21c448884c117ae 0x15d62128523084a))))) (q (q (q (q (w 0x15d62ba84c71785 0x29fa5cfc3830ab1 0x14942918a7f898e 0x38f451a4ba590e2) (w 0x27f25d5ce6114aa 0x10bc4388c11171e 0x2ebe1118012971f 0xd0a5d9c06b00e2)) (q (w 0x940d38bcb85c6 0x26ec0fa8a390442 0x28e6313881f02de 0x2f5e51a89d317c1) (w 0x2f5a3f7c57f0fdd 0x207c3f78b8f1472 0x2e944fe84c50c4e 0xb9c5f04a3990e2))) (q (q (w 0xda406f8640971f 0x1e0c29089cf10a6 0xd0c15c82e31012 0x28e43f885c10aba) (w 0x80c21785751086 0x2e3c51a89bb10f6 0x2e944fe84c50fde 0x964313881f10e2)) (q (w 0x13143f78b8f146a 0x207c4388ba513fa 0x266451a45758c4e 0x27f426287ef171e) (w 0x189c40f857510e2 0x1b2c2434575974a 0x1fbe31388108c83 0x10945ed87151429)))) (q (q (q (w 0x189c3fa49cf8982 0x28e63138818942b 0x205a5c7c2530025 0x7644704ba58c4e) (w 0x2f86048801297af 0x203a5f4c6271499 0x8940094c1b8c4e 0x1e3c18888f8983b)) (q (w 0xc443ce4c339036 0x316e345851e98a3 0x322a63ec025034d 0x88a643c2e905ce) (w 0x147a1d4c2210752 0x188c61149fb93f6 0x32e617482e71933 0x16ec2dc81f10135))) (q (q (w 0x12bc25a86ae9977 0xbae14b82ea9997 0x4e407780e90d4d 0x22b41334cdf98be) (w 0x265400948ad8842 0x33e615c822919e7 0x33fe19a8de30666 0x345616f8d0f0c09)) (q (w 0x131c631802b0705 0xe0e5e482e50af6 0x1e0a2bdc5470a49 0x2f8a5e4c889096e) (w 0x2f8e30486050afa 0x4b2690c48f0c11 0x343c6b2412d840a 0x5343c1420585be)))))) (q (q (q (q (q (w 0x114c05986a49a1f 0x34de0d782108d4b 0x7fe59981ff1581 0x34e600287c914e1) (w 0x2a2a0c8cd370321 0xcc2545c6a10cea 0x18e40b382bb0602 0x5fc0c281d303ae)) (q (w 0x1a8433a82150426 0x1e403a86a69a6f 0xffc28585149a77 0x1d8469d8ad48a17) (w 0xd026a2c7830296 0x186a6b0c125013a 0x1ca4285855d05b2 0xdc444282cb1702))) (q (q (w 0x392431287351112 0xc7c18e8a3504b6 0x2f4c4218d6105fe 0x49c033857885b3) (w 0x4dc68c82d909ce 0x2f4429880917a6 0x3a406080b701ce 0x1e0c0a587611a8a)) (q (w 0xb66687881f0a1a 0xb643d181410f05 0x96e12d8a3485b3 0x4e2285c3f51085) (w 0x343e09a810d1a76 0x52c0a087610f46 0xd0a16cc2d90f06 0x96e6158c2d04b6)))) (q (q (q (w 0x27604e83390249 0x19644ef822d0425 0x24e4343826f0556 0x188c58e861f154a) (w 0x112409180aa985b 0x30b444240ab886a 0x28d40d581c90156 0x202404e83411232)) (q (w 0x34ec3f880b701ce 0x21bc035813100fe 0x35461587d31062 0x343c56a825b0572) (w 0x218419181530ca6 0x27604a811b05b2 0x148a055c5470a45 0x48e16c886109f6))) (q (q (w 0x4a466b831d1ae9 0x317c6b4846901ea 0x10741338a690272 0x4c62b388930122) (w 0x159c71e88bd1469 0xe7c0988e0082a7 0xf5452786a68263 0x226c25d80850116)) (q (w 0x21840a9813119be 0x224c2d5809d05b2 0xa62098c8710246 0x226c25d83d50222) (w 0x48c44982d910c2 0x26e443d415390e2 0xe45c080290056 0xb2c08686a7144e))))) (q (q (q (q (w 0x1244a08809186e 0x3804267862908d2 0xb64430888914ce 0xffc2d5849d0f06) (w 0x48c1cf88711126 0x1d8409887f1046e 0x22020a9c153013a 0x34c65582ff0cd6)) (q (w 0x13414c8105021a 0x29bc2628beb07aa 0x224c16c88611c7a 0x1fc411b88710246) (w 0x54c04e87610262 0x4c64ef82aa8247 0x2acc30f8b230d0e 0x3294009415381be))) (q (q (w 0x202415c81bf02a6 0x97448e86210686 0x4140868a350d4e 0x4a461b82ff063a) (w 0x214c53384691282 0x21bc4388a851736 0x2eac4448a551062 0xb644308123110a)) (q (w 0x151a094c783013a 0x7a4640415384ba 0x1ca410982150c36 0x187c1b88b810cea) (w 0x1f4c437804d12c2 0x319435341c98c42 0x16fc2cb81c906ea 0x246411482530fe2)))) (q (q (q (w 0x54c51a827f019e 0x188402488090596 0x30441c48399074a 0x222409484e70a3a) (w 0x48c4428bab14aa 0xb644308871093a 0x218204ec783013a 0x122091c2d909f6)) (q (w 0x48c29041299722 0x27616c8861013a 0x4f43b08a9119a9 0x21843c1809d0f46) (w 0x174a091c87105b2 0x178c5bc85b90452 0x22ec37e856b0ad2 0x1f4c41883711702))) (q (q (w 0x12440482cb013a 0x127426288890f06 0xffc66a84510246 0x1d8416c886110e2) (w 0x1e0c04e87a3027a 0x19ec20185b88247 0xc6c1a081670452 0x17845bc861b05fe)) (q (w 0x1ca42b585690bc6 0xdc45c088bb0dfa 0x222402488090596 0x29fc3e9883110de) (w 0x1494291849d09ce 0xb6443088710246 0x210c04e87830f46 0x39cc5108a648247)))))))) (q (q (q (q (q (q (q (w 0x202416588b910f6 0x1e0c43888890092 0x2cbc0e2849d0b56 0x385c60b8a690272) (w 0x188c0918081084e 0x1d8416c886110e2 0x1e0c04e87a3027a 0x28d4100801e8247)) (q (w 0x2e8c48c852502a6 0x221412f84350892 0x1e8c09e87610246 0xb644308783013a) (w 0x48e4b88ab4813b 0x187a0a9c00916c9 0x74459141c58d42 0x4143538029043e))) (q (q (w 0x1fc6b689c1017a 0x8a43c181490ec2 0x27440f8329065a 0x11242a3871c8393) (w 0x1fc411a8885086a 0x218443882290392 0x1e8c0a4876105b2 0x27440f8783027e)) (q (w 0xdc434b86d08393 0x27440f821f8c4e 0x391412dc88905ae 0x2184438850119aa) (w 0x1e8c0a4876105b2 0x27440f8783027e 0x1484537825a8637 0x21844ed88710636)))) (q (q (q (w 0x1e8c0a4876105b2 0x27440f8783027e 0x18405241c98392 0x304428e83a70392) (w 0x1d8409f87a31c36 0x27440f87830292 0x29643882d910c2 0x724030810f024d)) (q (w 0x2942918cd508d2 0x4fc3b087a31c36 0x27440f87830292 0x27643882d910c2) (w 0xfa2052c1d915d9 0x726205851b1322 0x121212dc9330995 0x11c441042d992ba))) (q (q (w 0xcb60ce855a8637 0x31721cfc42503fd 0x2e945f343a782fa 0x133e67789930fe6) (w 0x133c3f9891119dd 0x33bc26785248a03 0x19ae313881a8ca7 0x133c4c98ba51775)) (q (w 0x33bc26789418a42 0x264610a801292bb 0x28e2527c6270e99 0x1fcc1b1836917ca) (w 0x140460d87ef1326 0x152c2ae89408fdf 0x1b9433584cf0a52 0x14b43f783e90d76))))) (q (q (q (q (w 0x2fa460d89930aea 0x140467787f3086a 0x352a35dc65307fe 0x1f9450a819b055e) (w 0xfa4035822502fa 0x1bac37486870d7e 0x25742ae85bd0a96 0x306c15c86bb0026)) (q (w 0x28e429487ef07fe 0x194c217852d12e6 0x1fcc2ba866b0a02 0x285235dccef1326) (w 0x9d40ef81171ace 0xeb40098a2b09ca 0xf942e88be91766 0x1b8c35f89eb07d2))) (q (q (w 0x11ac2f3854b0dd2 0x15742bf85bd0bae 0x1aec3048be30c0a 0x1fbc4b98a390a52) (w 0xffc2808c1b099e 0x2e944fe842f0856 0x14b43298435149e 0x33bc4c987f30aea)) (q (w 0x2efc4c3446b8cd6 0x2e9421289fd150a 0x133c677846b1786 0x33bc29287f31326) (w 0x2246ad446b899e 0x133e0f081e30006 0x281a280c2210025 0x1fd22f3c18704ea)))) (q (q (q (w 0xbea329c76f01be 0xdda0f5c1f103d6 0x8cc3b141f1943a 0x19ae66a852286ef) (w 0x180235dc90d0025 0x27f42df439b8736 0x1c2c061813a8dc7 0x39c00480050126)) (q (w 0x1bae1b88b548dd3 0xcca3f7c3631851 0x1c8c40941c5838a 0x3b439f47f39b9e) (w 0x5243e64941800a 0x1744387873a92bb 0x264e1b886fc930f 0xe5c2aa4a078b76))) (q (q (w 0x1c0c4784a15963e 0x1222478c73d0dd6 0x48c30b4a398d96 0x299611a86ea949f) (w 0x1cf2533c46b1145 0x10a42e14a698d7a 0x2d5611988a29523 0x1225b2c13d0ee9)) (q (w 0xb8c42a8b918c42 0xbc034825f0686 0x22dc4628914974b 0x188c0248b8505c6) (w 0xbc5d2885100d2 0x22dc7198846916f 0x1ef4314864a908f 0xb84325c8550092)))))) (q (q (q (q (q (w 0x24dc1a0833f0cee 0x1e540a4881100d2 0x22dc3a98775027a 0x38ac1708d5490ab) (w 0x1a450d813910aa 0x52409e88110f2a 0x22dc3a980030eea 0x1474683829890ab)) (q (w 0x21c0248e450c12 0x188c62f804f0096 0x4f43ca8d57122a 0x22dc3a9884b0eea) (w 0x24744288855108e 0x14761708343038e 0x14747158b650f29 0x192a28ec8b70ea6))) (q (q (w 0xcfc33b82e105ba 0x1f8c034851d0682 0x2e2228ec8b70ea6 0xa545f6409f813e) (w 0x180417586088c97 0x1e56382873c85d7 0x1f8e2cc8623149d 0x211e1118c7d0441)) (q (w 0x2db2425c40b0a35 0xb2c45d4855836e 0x24561b88716916f 0x1cf2091c1230c35) (w 0x397c10b4a1b9272 0x2c5440c4a4f842a 0x127c25186ae96cb 0x1a5c38b8ac896db)))) (q (q (q (w 0x101c20186ae9593 0x72631781c88807 0xd0419f81c303e5 0x189427887fa880f) (w 0x50c1828a669713 0x19042844a678646 0x18725d5c369174b 0x22c6364be38486)) (q (w 0x48e183812297cf 0x26f239cc5d90e71 0xcd41998239047a 0xe661cc87a88667) (w 0x1a2a4dec3f907f6 0x131c23b4be990da 0x2fa6291852517d2 0xe642924c1b87fe))) (q (q (w 0xe661fc83fb0a46 0x217a616ca8f08d5 0xc641864c1b9836 0xc663458b0e861b) (w 0x2672587c2290dd5 0xa6c6ac4c5d935a 0x1e563ca859498fb 0x98e0b5816904c5)) (q (w 0x16a250dca1b0429 0x1cc430f4c818406 0x335e23d89aa994b 0x1d8a66fc27515d9) (w 0x310a677c7430596 0x2b460488ad100aa 0x2b4447984cf1475 0x24416f8d7b0006))))) (q (q (q (q (w 0x20b2267c17502e2 0x28ee1a4834d0b1e 0x1e0a2c2c3a50b09 0x37c3c14ad18586) (w 0x185c22d85e49887 0xdc439483070246 0x343e56886ea8bcb 0x34ee44081d90fc1)) (q (w 0x188444285751111 0x2c946854d458c46 0x356e44985469a97 0x261a396c2490e59) (w 0x102c3e849878a52 0x359e622861e9ac3 0x1d0a4d8c9b110b5 0x276c1ec4d69894e))) (q (q (w 0x2eac3a943d99822 0x11ac28447538eb6 0x2ee05d885e9aeb 0x39ea320c6411ae9) (w 0x35ac42f4d81829a 0x94c6a849e393c6 0x360e20783e89ad7 0x30826c2c2671c89)) (q (w 0x67464b8003135a 0x364e12883429b13 0x129c6cbc0df090d 0x312423388d89b3b) (w 0xc02b48d98c06 0x133c46c81289b3f 0x35ec00189b50122 0x15a094c04905c6)))) (q (q (q (w 0x312202bc055133a 0x318c33f448f891e 0x12417182b50566 0xb8c1228342899f) (w 0xa6c33b48d98092 0xb8c0c98d591b7e 0x19da0c9c8d90092 0x26d464288d993ba)) (q (w 0x12467880bf05c6 0x12417181930686 0x3c409440bf899e 0x124171819d1d02) (w 0x64e72b86768253 0x2fc02482e30252 0x7ec33b40bf899e 0xb8c4da81bd1b1a))) (q (q (w 0xb8c1a180290092 0xb8c5bd41298092 0x281a267c1710092 0x15742a983fb07fe) (w 0x19dc48c864b0452 0x26f470b4c498092 0x312442f8427182e 0x4a40b881a5099e)) (q (w 0xdc02482e3136a 0xd0a094c0290026 0x133e01482e315be 0x133c171819916f5) (w 0xd0c0fd8d8c899f 0x2042674c179a0a 0x64a094c0490252 0xb8c72b419385c6))))))) (q (q (q (q (w 0x12409486770092 0x133e0fd8e588253 0xa442f68343037a 0xb8c15982b50cee) (w 0x2dea094c1290092 0x267a624c343037a 0x133a4cfc427165e 0x19dc1a18d050522)) (q (w 0x395a148c2e30bda 0x2fc17186771892 0x13e455844cf8092 0x7ec6df829b1a92) (w 0x133c33b83431a0a 0x4c01b8129106e 0x12417189b5017e 0x192c2a9899e817f))) (q (q (w 0x385c60b8563098e 0x26d46c986770686 0x33c417182b30052 0xa4405f84db1412) (w 0x136a094c0bf08ee 0x1b8449684c51b0a 0x5cc0b880bf1412 0xa4605f847705c2)) (q (w 0x30b2267c477017d 0x31f44ee455385c6 0x154c611867716f6 0xa4409480bf05c6) (w 0x2fe05f8623099e 0x33c446c8c2d1cb1 0xcfa094c5ed05c6 0x35da148c2dd13ba)))) (q (q (q (w 0x96414884cf8c42 0x109448885230a8e 0x4a605f8129132e 0xa441a182591cb1) (w 0x1242f682e319e2 0x3632094c0bf0252 0xacc58980291376 0x39644dd8d4e8a8f)) (q (w 0x26d42f68bb90a8e 0x9646c5454785c6 0x151e17189b50a8e 0x151c33b82810685) (w 0x252456f454785c6 0x244429189bd004a 0x1244cb84250e2a 0x1bcc0d245538a8e))) (w 0x36b429783fb004a 0x265c21287150aa6 0x2fc09485470092 0x253))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(15,8301971678660090011788),(23,14362869846),(27,869295341987176495),(28,4722911480553876881456),(29,9150512881256066572303),(30,9150634513636217192623),(32,8892380107599735521449),(36,136352395354240),(38,927820695726317583),(43,529900905477604360850783690886),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(49,6936786514766011187334),(52,14362787926),(55,673463562802440916150167601159),(61,6494042137350181625991),(62,1040445877024596103),(71,1040445325188653191),(76,203543699298603833271004418297796624095009789440016390),(77,297137347494716228791800496162),(78,933921),(79,564566249851293671611146838159),(81,5030631862443092946351995080081464),(82,576519579531337754),(83,122407908650548009959440401),(85,1085491219818741936),(88,6368958896100940936211556945182760),(90,101167352111273),(92,990895282651816076),(93,1080987070233444441),(95,131954348843086),(99,116010826260627),(100,114363102445713),(103,869294244422115472),(104,1630361895557480459),(114,549957784193497929607120731413282958934050),(145,70375992688705),(148,7637821341860829134926),(150,71636972226331059042861204),(151,544988887132012576),(152,6287794585089217214182284782297110),(153,7627077366491404415415201427030088),(169,96768768565387),(170,80273610948643),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,194621209362531),(196,2089335797133173826439968242941962),(198,10846928735012546469894),(199,10847144907794660253719),(200,411078048925822023393198867443441444667426),(201,136902151168166),(209,8523413684433464967302),(211,1035927981128999046),(212,1163403),(216,465561775529117575319551556915063255744546),(221,130870057148278909912268808),(224,9150666051479267893455),(226,576496490458316832),(228,34155733468823776454246414),(230,8892393607401084952716),(231,1695883),(238,2150183021712667094620374800023562),(240,11678351531),(241,11544125578),(245,172630640795674),(248,136352328237113),(249,1026919682966642856),(255,1121528813870252205),(258,9187564043223428407462),(261,3288653839),(263,7600761199081552584785),(271,4362534960),(301,571996006002585911711229362376),(305,72542633523834856305410182),(306,1080963428250927248),(307,1026944424327389391),(308,1035933475129811008),(316,36272091640008663909163026),(318,1032477053826637494176341794841),(320,75264524470952838343073969),(323,74962256289190918019350625),(326,113809789468807),(328,106115154485414),(332,990908476791406732),(337,8523368657784717525126),(338,1085473625350676636),(364,1860035030454779926),(365,2434136759790973803798492227059736),(373,9187523502581048852648),(376,1286294),(382,1360113478899441702),(390,14315123794699138383901),(393,15089887047995372142626),(394,7933045820878834753671),(395,1441187618644951072),(396,9187505493131885412552),(397,614087779804550414239657631808),(406,1040455772025577647),(407,85771571175457),(409,64474048483590812123112580156039102481),(418,14020070494803673833564),(425,14794739153262386675778),(438,12322888955985366491143),(440,3383424),(442,132505044328583),(443,9150233644881339097135),(448,8412728729038313152669),(449,616563963332200838486138675369),(450,127008761110697),(455,927837190817448070),(458,1504253408134668358),(460,1026944424058937486),(461,75264635318065312367788238),(462,13356040329),(463,9187564043226247192749),(465,1080969473349263407),(467,788223402808057895),(468,8597218666330316988586),(469,100616925012106),(473,1486230763086635018),(474,55497419007051623021921723318199173186),(476,8486470661088258187398),(484,1630361895557636173),(492,9187505493130878361745),(495,1121521666642116753),(497,1441187618913452064),(498,1504246261309063238),(499,1504246261309063182),(500,1504246261309030414),(501,1504245711217672206),(502,8117513263266808783002),(503,113813011087535),(513,123314603015258981840576578),(515,1026926830530494635),(521,1117015863359905820),(524,118761685377159),(529,1121528814205788361),(537,1085494517279613073),(539,8265136755452319170704),(541,1080987070167130256),(545,1522263958689046546),(546,9150666051479267909830),(548,132506252443793),(556,517250467801930458530140274575428035346498),(561,1612416766616059942),(565,1572993),(566,6936786505969716838540),(568,74961887142613322904313953),(570,9150670554527931392200),(571,16644964481),(572,1116994424628740271),(574,11585375019187311075354),(575,1360145914492403726),(576,1540279456911474758),(577,12617969311018801217558),(578,1540279456911474710),(579,1540279456911376406),(580,1540278906820018198),(583,1035947224662728838),(609,1121521666105204940),(612,1117015867454570701),(614,136354476007638),(615,1116991675178483841),(616,74960116241692341310070841),(617,136354476007629),(621,131955220815950),(622,125904550895649),(625,8486326528305781686406),(638,125359158263965),(640,96768433111086),(642,1085473625350701102),(643,12987052816778052313120),(644,3506304),(645,936859786455957582),(649,100953275899619970961244239),(650,12987084341976316444752),(651,12987084341976316444704),(652,12987084341976316379168),(653,12987084341976047943712),(654,14362001441),(661,194620672491619),(662,227),(663,136355079839911),(674,118207567044679),(691,106114617548957),(694,13282160193960348811304),(695,13282196222757367775272),(696,891425031574052344718489354278),(698,1121528813466951794),(699,132506654736553),(700,8117513261617339621523),(701,1085491220087177392),(704,9187505493132019638417),(705,1117024664621465768),(706,1080992019110371496),(707,1117020816129196200),(708,9150666051479267508390),(722,277331515939561726010775109666),(723,9187564041576979865757),(724,15906611372),(730,114861530536284879497953360),(745,1116998822675218588),(754,112434824131138017588420660),(755,287236849531992806552810938410),(756,123159664476249),(757,134704604283015),(760,124526480408516941180502096),(761,118209782177926),(771,1121523865060548665),(774,8486466157489234174016),(777,1360184403841900582),(778,79171951534113),(782,4362469408),(783,3539072),(794,14351864145614343323654),(795,8486466158039661658246),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,9187559527530716823696),(800,864739512805802006),(801,96768768483371),(802,3547451),(803,136903694032953),(805,136904768463029),(806,3514649),(807,3318043),(809,864791189852258327),(810,3318049),(811,14499591230488700059682),(812,14647165183078376472610),(813,15200693644017212915800),(814,3187043),(815,11745312907),(816,3186983),(817,8560329705972183711912),(818,3350823),(819,103915661418662),(820,127008090284167),(821,1026944424864284817),(823,75264487721594723950493840),(824,4722830383870988599310),(826,3547439),(827,136902151209143),(828,122105824837159730362515490),(829,14942313105852063088706),(830,9187577558973267247304),(831,9187559539074112315559),(832,936862535235256395),(833,8892357580805170086086),(835,3547447),(836,19109680895795185690677187267669344262),(837,125359426871496),(838,70372771119130),(841,1711434386572542012),(842,74962256289160680576843832),(845,11142189231282564972561),(846,1396207701423751223),(848,3547457),(849,1035908187906162790),(850,16617236416925606785221221818539524102),(851,80273610948722),(852,1080944184179867760),(853,702641815480746012),(854,1116972981198831736),(855,15052993570294320398402),(856,80273610948714),(857,3187019),(860,3023183),(861,1044962122311065646),(862,3481935),(863,3514703),(864,3187027),(867,2810177),(868,3449175),(869,3514711),(871,15369437304),(872,175926222979120),(874,486442091438931997),(875,911181903773496907051444265040),(877,64685206127272410331078795),(880,136903694753961),(881,8892393620598714802388),(882,3449191),(883,8523422700980246069390),(884,8486430116046624153744),(885,576496490189815840),(890,74962293209726508034818248),(891,96218408665227),(892,132505110683753),(893,13577312603838975057999),(895,105560230600737),(896,1085491219147604166),(897,3481969),(898,3481963),(899,67707446605558077309976623),(900,576514084792107040),(901,8486326530506415587462),(902,118207634554904),(903,3449203),(904,2434178864865653283477311055216692),(906,16175112400),(908,53332488683552),(909,1035928531287302278),(910,8892357587952935305373),(911,927808048926826553),(912,114363102478481),(913,123154966519841),(914,4464634545524142047297),(915,15101239507),(917,864776896872423488),(918,72846193157825370428661928),(920,1950088878576943126),(922,508960090381549647),(923,67705232969259177191153689),(924,576527280475308124),(925,3440768),(926,3473536),(927,100616455241874),(928,111838108835827811588161620),(931,11806844054255702507552),(932,1121523315976560841),(937,569517100915863111478911614992),(948,80273610948632),(964,2454431560583041301546289728946210),(965,100067437764751),(970,576519582752784426),(979,1067478470241165512),(980,1026942225639629000),(982,1121528812863414441),(984,12953518129),(986,123709555286161),(988,927821796849270862),(989,788221204389511303),(990,963869287847886934),(992,1008886590141939808),(994,927808049665204302),(996,1035943925054292115),(998,4722659247634904252433),(1000,62129588273200),(1002,1035945575999725773),(1004,127558851551271),(1008,576487143736950822),(1009,63779258589244),(1010,1396179110161997862),(1011,727942899128487870845396770822),(1012,11437526317883373985814),(1013,316949224232501751111798423584),(1014,12685000875),(1015,114363102257223),(1017,1008911880117420065),(1021,576514084792041504),(1050,13892821131),(1059,8486322025807343861928),(1060,66497856833793073716871316),(1061,106390195001530327132397600),(1066,2271889873848535090615370587144226),(1093,8264925050529462878257),(1094,864786795631353905),(1095,196819561537603),(1096,12282355847),(1097,125359158403281),(1098,113813011112078),(1099,132506722107596),(1100,702640711069343769),(1101,1026944424662982860),(1102,2941231),(1103,9150621011627119288416),(1104,1117019166458298457),(1105,576496490458251296),(1106,116010759012502),(1107,3449209),(1108,3088705),(1109,1080930438539321431),(1110,616566683526024983688425119951),(1111,3383599),(1112,131956428611680),(1113,52174511276860419417413568022544973849),(1114,118209782194321),(1115,4722911482202137485337),(1116,4722911480553876947000),(1117,576527280542253112),(1118,136902151102633),(1119,576514084523606048),(1120,9187514482735061278822),(1121,3383611),(1122,1187979),(1123,3481959),(1124,4722884455657577693222),(1125,1121502422369706153),(1126,544999334170386520),(1127,123159664599129),(1128,100615380738099),(1129,1396217599444803639),(1130,136904298914000),(1131,74960485185556818520588310),(1133,927808048926761015),(1134,284383374390356128959444418741978210379772631227629602),(1135,4722884455657577725994),(1136,11142297321521979711530),(1137,508965587066937361),(1138,175926222913568),(1139,16175112241),(1140,1080969474155085885),(1141,100617260548135),(1142,113811266068646),(1143,1360145914559586318),(1144,316949224232465717916732882976),(1145,118209782169742),(1146,810742502202245148),(1147,9187527987483609186358),(1148,1414189110893363247),(1149,208915330334773),(1150,188022327369750),(1151,517290349550164463064450039035319344791586),(1152,118211527385238),(1153,172636010537010),(1154,15101264029),(1155,96718788480624495413166097),(1156,1121528814205984944),(1157,7084297404314104045593),(1158,1044962122311065775),(1159,559606930624056423382736355374),(1160,132506252411087),(1161,13892968602),(1162,3088512),(1163,6715272446999947296814),(1164,12953493680),(1165,3514721),(1166,132504104657065),(1167,132506252411081),(1168,255041945181199821217651351566),(1169,3449143),(1170,14020034461607198728221),(1171,3416379),(1172,864771402066083904),(1173,103915929870492),(1174,106115221586076),(1175,284382826461049323985725200715683561198271146594943005),(1176,1026944424931369167),(1177,1040449725382910154),(1178,968389382498336903),(1179,106115154485405),(1180,3481903),(1181,316932297315451575566598406158),(1182,1040455773166624934),(1183,96718234826095207838384153),(1184,12282282119),(1185,1008884938055467054),(1186,106115154436265),(1187,74962256122560483807314064),(1188,1085494519091962077),(1189,7674746360701922713739),(1190,247607957162471252242194317318),(1191,7822338331537795268742),(1192,62129588469840),(1193,108202661326189092844003375),(1194,1040455771153162409),(1195,100615448510488),(1196,1044962121573064870),(1197,4361238061868040971532107659731082),(1198,4722659247634904195089),(1199,819735405792378934),(1200,4722830383871055749134),(1201,98967590600728),(1202,68915892971990466314748043),(1203,125902202019895),(1204,11437526291494759424041),(1205,1040432131183337622),(1206,9150593984536427307062),(1207,2892119),(1208,3416445),(1209,75264524642109967228846280),(1210,963856088674541596),(1211,127008962429102),(1212,113811266068650),(1213,14315123807345938333762),(1214,118761685704851),(1215,864771402401169472),(1216,824241204979908742),(1217,96217603424395),(1218,113811198787734),(1219,4722888963655520280626),(1220,8486326528305781686415),(1221,1761427),(1222,1499283),(1223,1116977929001156728),(1224,1360182748199043086),(1225,3022976),(1226,1040432681274704047),(1227,16644833409),(1228,132504104698029),(1229,16107184152),(1230,1040432130981970062),(1232,544971292731113504),(1233,576496489652813853),(1234,1035913683047817277),(1235,85769557909565),(1236,8892344067255361183910),(1237,13208413754460270542886),(1238,127008760782983),(1239,1080926589241925649),(1240,1035951067315855456),(1241,9150670557827942449320),(1242,16711983288),(1243,132505715417264),(1244,127006881923177),(1245,1121528813870096557),(1246,8412710712440176369806),(1247,123158188392481),(1248,11745312913),(1249,1414189110020775962),(1250,136351858475181),(1251,96718788228417968880746513),(1252,1085469226834428073),(1253,7084382987553988771984),(1254,8855301899840790323233),(1255,9187564042676491460815),(1256,38689205287875036433350678),(1257,103916265373852),(1258,136904567161014),(1259,9187559539074112323751),(1260,9150670554525783654568),(1261,123708816728209),(1263,30225580708309479234822183),(1264,1441187618040840209),(1265,1080987069696835665),(1266,1116998823077920948),(1267,1711429987989159996),(1268,13872496542762679066649),(1269,3416435),(1270,100617059221639),(1271,1117015865104793657),(1272,968374536406941831),(1273,106115221545129),(1274,100949475365900790123339790),(1275,69823804979453883109982342),(1276,936862532081139847),(1277,9187491977384731058360),(1278,1085492869623087313),(1279,1666398390298755122),(1280,1117016417009008840),(1281,1080943082922844193),(1282,11879669898),(1283,576522881690370096),(1284,16107962497),(1285,864744460742484032),(1286,576519580202450991),(1287,136904768684244),(1288,136343804387383),(1289,127005942538378),(1290,8560329705974331482318),(1291,1085473625417785500),(1292,136351119769643),(1293,576487143736918030),(1294,136351656190009),(1295,1085492868750647503),(1296,117659959222411),(1297,8486322008206566809616),(1298,508942496047685664),(1299,13892763783),(1300,14429593735),(1301,1026919682631098536),(1302,13624287371),(1303,1666466560019808306),(1304,70126220951324129169359015),(1305,1360165705768886314),(1306,98967590600818),(1307,101167352037514),(1308,1932092074401251350),(1309,24294293571),(1310,15101264077),(1311,1414193508939915290),(1312,3416427),(1313,8486511180284925698087),(1314,132505044328590),(1315,6490985146439458115534816635379744),(1316,1040428282691068039),(1317,1121528813870399654),(1318,7600923328665922953231),(1319,11142914363599129722894),(1320,1085491220020134095),(1321,75264524642109967430238414),(1322,132504104575133),(1323,9150292205975515480184),(1324,1121523315238314134),(1325,1080959577744744497),(1326,869293696008462448),(1327,1396207697464320022),(1328,74962256293718157952106630),(1329,864757655418904640),(1330,4722875425365424463904),(1331,35737349365777),(1332,2744448),(1333,12282183827),(1334,132502963167313),(1335,1121521666642092236),(1336,8486470663288824971398),(1337,707145415577878552),(1338,123616834470152191827386402),(1339,1657386792460615728),(1340,14429905050),(1341,9187564032779745878220),(1342,1040449725315760270),(1343,1121521666642125017),(1344,1693423836756484184),(1345,105563585773629),(1346,1085492869623152855),(1347,13356523686532559257642),(1348,8412710711340798935190),(1349,8782736489774992637541603795533838),(1350,1116998273120690314),(1351,12953518253),(1352,1085497266461343889),(1353,12282282131),(1354,15101173963),(1355,990911229328965786),(1356,68916926151810173283926151),(1357,113643749955256794736951321),(1358,15101296841),(1359,1040455773166362759),(1360,136353267228750),(1361,66528171720760),(1362,576491542320398358),(1363,172627016982570),(1364,963886330949066886),(1365,9187564043226314096814),(1366,100949475365906288218857486),(1367,101167352160403),(1368,123709823754385),(1369,4722911466257004249113),(1370,3408000),(1371,693282995252667918627511648273),(1372,1121520016703504534),(1373,1441187618644819997),(1374,1630365194696540234),(1375,7674741852705658118286),(1376,1121528813870252208),(1377,1121528813870317752),(1378,9187505493132221030607),(1379,132505110650929),(1380,1020135437826175646525613670425),(1381,1085495068847743184),(1382,9187564043776405471408),(1383,132506655137993),(1384,62676525326391),(1385,13577312604388663763017),(1386,1286286),(1387,13577312604388730871887),(1388,13892821137),(1389,1085494518957400233),(1390,13577348635934797389872),(1391,1035925232752582790),(1392,8296332496021207130562548075782162),(1393,576514084523212829),(1394,2434178864865468816020628893401122),(1395,117659959148678),(1396,932341339932147846),(1397,132506722107595),(1398,70372099964954),(1399,114857140314786373384503353),(1400,4362485802),(1401,576524531696156754),(1402,436884901674221593),(1403,66528171753532),(1404,39881505303169422041218592422609936416),(1405,114363102478471),(1406,15503646855),(1407,136901546647641),(1408,508965587066945553),(1409,12953452601),(1410,8486475169637500305608),(1411,136904567431383),(1412,8486466158589753508040),(1413,544988887400448032),(1414,972895731106586825),(1415,797207507151290400),(1416,123709823778905),(1417,8486331036855090659496),(1418,13208413754460270772294),(1419,936862535571259531),(1420,2028481148842970340628111674376226),(1421,1121523315976364201),(1422,3473521),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,70372771053594),(1426,1121530463808970968),(1427,810742502202146832),(1428,62129588420650),(1429,7302553858654636807934968194465862),(1430,62126769430560),(1432,1040450275608510671),(1433,1121528814205984976),(1434,4464621008333423632416),(1435,1228939),(1436,36574286084320138514137113),(1437,7464226349788575595481029014847522),(1438,1049465171377447046),(1439,1121530462130938039),(1440,120958896808076),(1441,1441187618644795417),(1442,84672462856331),(1443,132504104665233),(1444,127000640020519),(1445,17780452892580513814275791073520713762),(1446,101167352135827),(1447,15101198541),(1448,871584748658430967627746344992),(1449,576523978249003034),(1450,4722659249833927507985),(1451,12952510513),(1452,12953550905),(1453,13208332681419566997542),(1454,132505111232621),(1455,12952477745),(1456,12618009843415447429145),(1457,101167351947411),(1458,886434588447054839993682411584),(1459,1666466560019808338),(1460,2434166482744992868098160277864488),(1461,13318846477486608433158),(1462,123314123386405015691821122),(1463,576524531562012764),(1464,12282085511),(1465,4722875446807444709393),(1466,1396193953568972838),(1467,188431),(1468,279807395206457740615961870370),(1469,8855306451275415355536),(1470,1261591),(1471,221207),(1472,576527279736946744),(1473,131955220652110),(1474,12282110087),(1475,113812742193291),(1476,53331682918429),(1477,188030850195478),(1478,8486367035408291201062),(1479,132504104607790),(1480,136352395354233),(1481,12953550897),(1482,8117522258919379148940),(1483,4722875442959758254112),(1484,1585320400987529296),(1485,1085492869623152852),(1486,11806461196059701379097),(1487,70126220897294129323884678),(1488,1441222253865271328),(1489,132504104698001),(1490,576509136654090262),(1491,8560329705974532849870),(1492,1085495067505336465),(1493,4722830402015615115286),(1494,12322888959833724805134),(1495,96768432914478),(1496,114363101986955),(1497,792726998207307791),(1498,297137346941367964621597106216),(1499,72846340947973834312122568),(1501,1121523865866707160),(1502,152227352245898735853383168925775443311276603399633688450533285960),(1503,9187564043226448634072),(1504,1013431426220679192),(1505,136905372664009),(1506,15033810990),(1507,16711819465),(1508,136347093049433),(1509,136902151168176),(1510,101716571005070),(1511,1433739),(1512,544757697290793402271590924428),(1513,13892796561),(1514,1044962122311327951),(1515,11142315362309238030383),(1516,132505111461993),(1517,8486479672687237652682),(1518,108207753123015370616922210),(1519,14429692051),(1520,13892706350),(1521,62126769307665),(1522,1121528813870399686),(1523,14429839495),(1524,1080987619586744432),(1525,9187505493132019638479),(1526,1121523863249158325),(1527,13892763793),(1528,1711438234393477149),(1529,299616854756740847033538379810),(1530,116009685147786),(1531,1116992769656299574),(1532,6715321993193187229750),(1533,66528104423481),(1534,819708462119526429),(1535,819690869933482013),(1536,869290946491195534),(1537,8412683685340961161351),(1538,299615645683329272013247643682),(1539,819741454247182390),(1540,1008872844635635744),(1541,1441218405574549536),(1542,14020966698481915174944),(1543,117269494144196338226946082),(1544,1026944424931295389),(1545,11806492703664101392409),(1546,122105197422654854925770786),(1548,1121521666642018508),(1549,1080934836585889873),(1550,96768164479022),(1551,8486322025257252274310),(1552,96218408665226),(1554,1085463728604979342),(1555,1044962122311000233),(1556,114363102445743),(1557,106114483200145),(1558,12349448321),(1559,7121294492848293650486),(1560,1040428282691272873),(1561,11585420055184255893551),(1562,6715258919705907961910),(1563,66498447057536491931697290),(1564,96218677100583),(1565,594245071879327059109264850984),(1566,972895730300936330),(1567,15503769766),(1568,1396179110161997846),(1569,62678001704983),(1570,1950085030084952078),(1571,316932297130984129881297854486),(1573,8265109701964690702432),(1574,98416425255046),(1575,788212957448323207),(1576,126454307012669),(1577,932341340536160394),(1578,96218408771726),(1579,1026938926433427591),(1580,14020102020550418202669),(1581,1026944424595816648),(1582,8523413676186657964167),(1583,10537255051),(1584,8117513261617339646090),(1585,1040432681274695830),(1586,13893157003),(1587,788210208669253766),(1588,869295895233265820),(1589,1121523862846480534),(1590,14429569159),(1591,111225898279992691517685777),(1592,67707557569739948162424879),(1593,1657386792527921232),(1594,13893034119),(1595,911186135677808726171221499951),(1596,1630427866859126826),(1597,127007553347719),(1599,797233348962942992),(1600,15906611389),(1601,136904701386921),(1603,75264044855604722401665196),(1604,11745280135),(1605,8412526042313250930856),(1606,864790096045736000),(1607,864787345521631296),(1608,132506721845420),(1609,99517547561103),(1610,1085463729074913426),(1611,8523413693231168536710),(1612,1080962878159519873),(1613,12416573609),(1614,100949106403997718168084494),(1615,132506721951920),(1616,1116978476005138460),(1617,8892375604000980631728),(1618,576490992228941846),(1619,8486335539904828006570),(1620,282281160255261575416230772770),(1621,1013422628717961364),(1622,96217066496016),(1623,118209245298823),(1624,968374534997622918),(1625,1121502422503882858),(1626,968374534997680271),(1627,9150512881256066981969),(1628,9187559518733214253185),(1629,4103511361042210280158765329497078970909524002),(1630,79172958330896),(1631,8486321992267675230262),(1632,6715263390865646919705),(1633,136904768495797),(1634,15101198425),(1635,127008962691278),(1636,869298093920968847),(1637,123314123386405014953541657),(1638,15101296729),(1639,15100256345),(1640,8523413675636834746439),(1641,1040455770549117063),(1642,1026944424327389329),(1643,886401642303803699714391851031),(1644,9187577558973266985127),(1645,1008923428546789520),(1646,12987016787981905813536),(1647,576523977913352218),(1648,96768768688143),(1649,1896078671618916402),(1650,8892357587952868196564),(1651,132506721984685),(1652,131957033476281),(1653,108203104088588605979025455),(1654,1630362445917470767),(1655,1116971876250738704),(1656,1121502422369714342),(1657,1040432681274703918),(1658,85221479514136),(1659,118761685573767),(1660,1040432123062132782),(1661,9150242661980829327447),(1662,851277098341736614),(1663,792351447360810974627047637024),(1664,9150449852303505703046),(1665,136354474958935),(1667,1080981022584717456),(1668,11208450182),(1669,136354475982937),(1670,963883576465236046),(1671,4722879928964984733728),(1672,972895727415115923),(1673,1013425378637856907),(1674,1121515066753458342),(1675,990907377078362251),(1676,123152953450583),(1677,4624867290104531573915252033724550),(1678,96768768655499),(1679,101167352152230),(1680,9187523502031762817175),(1681,128104850071694),(1682,7932888164652555518086),(1683,6774919088359350094986369808326673),(1684,136905372336297),(1685,8855364996965891448886),(1686,7121262966551994310710),(1687,8412728728488557338831),(1688,1026944424528707788),(1689,564568667813847565138505597096),(1690,1026944424931434711),(1691,589390329183402365469957920360253899292686),(1692,69521167655635012883234963),(1693,576523427687817254),(1694,13208386729564038815782),(1695,9150454358654328373421),(1696,128106460790951),(1697,9187564041576979701936),(1698,15100551282),(1699,118209782104209),(1701,73753367367590581383118937),(1702,8486331036855224877224),(1704,16175112368),(1705,614091105974070521880817033383),(1706,101167351849095),(1707,12282208403),(1708,75264635363083714307678375),(1709,1085492869354692784),(1710,7084252339176946802713),(1711,11745337483),(1712,508965588275159088),(1713,936862535235526801),(1714,1121530463808970936),(1715,576487143736950798),(1716,648571678628700176),(1717,132506520658095),(1718,11745280145),(1719,13651707639209487368242),(1720,9150409303963403862136),(1721,1117019159076413545),(1722,3506368),(1723,1116991675178483832),(1724,932345739924947091),(1726,100615649910926),(1727,11142481974604192743438),(1728,7600567518457978429473),(1729,12322933991431280402446),(1731,124806650757288),(1732,8523413693231168676015),(1733,1026919682631073959),(1735,16443400372),(1736,927820695726858321),(1737,106115221545105),(1738,1116992770998689846),(1739,12617969311017995788313),(1740,108203325485551235583762502),(1741,113643749955257346237980728),(1742,12618009843414642122777),(1743,1035945575932190859),(1744,13577312603837296934929),(1745,136903225057464),(1746,136347495292971),(1747,1040432681274720431),(1750,1085495068646301872),(1751,1040437628540108969),(1752,5756041752418271895585),(1753,511804786775567017320404041085301027045410),(1754,9187564041576979726537),(1755,1040449723772100783),(1757,98967590600810),(1758,131948911910955),(1759,927840490828922958),(1760,8486430115490425069607),(1763,96768767647783),(1764,100059182391339),(1766,1008905284121591904),(1767,85771571437601),(1769,1035926881885814886),(1770,136346555850807),(1771,66528104357943),(1772,8855473044873370263623),(1773,13651108582381641228307),(1774,1085495067438088337),(1776,10335936647),(1778,1396146123604934675),(1779,16711983320),(1780,1035886192102858791),(1781,11142869348493644128270),(1782,1441257440988823600),(1783,1630365194696540207),(1784,106115489980561),(1785,828762948562706598),(1786,132502896590993),(1787,106115489964177),(1790,1117005963795832910),(1791,14942313113000029519938),(1794,15052993577442286829634),(1795,123617129618052973334986786),(1796,6774938895399978805198602399047727),(1797,1914089222441812010),(1798,8523413693231168536719),(1799,10537279627),(1801,9187564043776405405867),(1804,8412728726288996737169),(1805,1026944424595398801),(1807,1116978477548707933),(1808,927827291655610446),(1809,1067478468093370536),(1811,1396207703839662130),(1812,1396207703235690551),(1816,9187505493132288057501),(1818,10884029392041627942946),(1822,136902151151773),(1823,1121528813669064924),(1825,13872496542763753201720),(1826,1121521666642018461),(1828,136902151053457),(1830,1085481321462112361),(1831,1035883995898519639),(1832,1286159),(1833,1085497259615461425),(1834,109420847483397865003073583),(1836,6789212565475876470904),(1840,136905372475561),(1841,990907380299702411),(1842,8264848490437457002592),(1843,927820695726727249),(1848,1040450275608486038),(1849,69823878775441777262977166),(1851,132506654875817),(1852,119310837670039),(1854,1085492869623161041),(1856,9187559539074112348340),(1857,69520208325863988654358696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a20d2c9970091 0x2112094c0bf123a 0x154e02485478c42 0xd0c14082591b7d) (w 0x154c171891d0cee 0x4a60948553817e 0x29422b1c2530685 0x1c042c384d9136e)) (q (w 0x36b44d4852f033a 0xb741708c8b05c6 0x1244cb82531aa2 0x94c2a9834305c6) (w 0x289a05fc0bf0252 0xc3a6814b12ae 0xb8653288848253 0x206c40c8987103d))) (q (q (w 0x10465144d988d6 0x154e25285168083 0x1712379c4a50a35 0xb0c3bf47018afe) (w 0x261e29f8e2291b3 0x1ac24cfc1410efd 0xd646a149a9918a 0x277667a8956936f)) (q (w 0x2e821dcc0050771 0x32e42354a518c4e 0x212e317884a965f 0x2a6a238c62b08e1) (w 0x18b44834a9b8c42 0x241e6a88d5a8c5b 0x1bd2565c7151595 0x379c5dd46f58e2a)))) (q (q (q (w 0x1c6e002871a8e2b 0x9f22bcc0c10af1 0x11ac18d427d8612 0x7760ac81dc8613) (w 0x15a18dc53510a9 0x188c5b74057809e 0x2b8e3128ae290ab 0x18a01cc6290071)) (q (w 0x18c467f406382ea 0x1a961a586a48c63 0x1faa344c34b0d11 0x11ac46b47eb8c66) (w 0x1a56310869491af 0xcd2390c4270e41 0x123a5b7c32308d6 0x2cbc23b448f8056))) (q (q (w 0x11c62f68470965f 0x2e3245cc6291171 0xaf413e4b8d88d6 0x1ce6310873884fb) (w 0x15a091c6270245 0x18bc5cb40578006 0x3ae0758d388c4f 0xc6a317c5ed0d29)) (q (w 0x39cc61e46958456 0x24f44d683790006 0x1e9c1fc4b9793ee 0xc3c62c47a7912a) (w 0x2e86741892c912b 0xe945d083390b8d 0x6945678c810a4a 0x2ee60248477054a))))) (q (q (q (q (w 0xd0416e8259099d 0x2ee416ec477067e 0x7e44d942a5854a 0xd8473e82a49367) (w 0x13ec27b8b9110ea 0x694024847709f2 0x1a2c483891e854b 0x11dc15282531aa2)) (q (w 0x2e82152c1a50092 0x35dc1038339126e 0xb74673850513b2 0x24741528a9d0b0e) (w 0xb760d2804908ee 0x2bf464b82af071d 0x2c7c2de83431b12 0x2a7421a82dd0a5a))) (q (q (w 0xf6c43a8a850a46 0x12423b82a5017e 0x1260248621034a 0x7320d2c6210ec5) (w 0x11b20e6c2010406 0x362c15842a58096 0xb8c2f686cf1cb2 0x34cc5f442af8092)) (q (w 0xa6c59f8d59098a 0x282449681710522 0x188c33b8343185a 0xb8c2f686cf0236) (w 0x188c3d042dd8092 0x6f41578937071f 0x1241718343185a 0x24dc68f446d85ba)))) (q (q (q (w 0xb8c23682dd071e 0x34cc4a542dd8092 0x1b3c03581371426 0x2dec26283a50bda) (w 0x192c1488cd91ab2 0x7ec157829b167e 0x12433b82e30686 0xa6c6ac80131436)) (q (w 0x7ec157829102fa 0xb8c1a182290cee 0xd0a0fdc2dd0092 0x1240fd82e31196) (w 0xa465e5804883f7 0x124171867f1625 0x11b40b889d688db 0xb8c51b804905c6))) (q (q (w 0xb8c51b446d8092 0x2a3c00644c58092 0xb8c2f686cf04f6 0x6843e08b4d0092) (w 0xdc23684c50332 0xb7402482e3178a 0x355461041a183f6 0x6746d38c63189a)) (q (w 0x180a13dc04905c6 0x25141498d150b0a 0x68413d82e31d02 0x1b52236c04919e2) (w 0x57a262c40b0b32 0x9ec17189d7155e 0x684236819b0092 0x22fc5c489748343)))))) (q (q (q (q (q (w 0x11b653489f484f7 0x122282c29b12c9 0x6f428245858326 0x1b3c66c8adf043a) (w 0xd0c0c980030bda 0x68402482e30cee 0xf6c44587068327 0x2f1401b885f017e)) (q (w 0xb740c98585033a 0x172c13c40bf83f6 0x279c30b810709e6 0x25c44e188f91bde) (w 0x6f618889271482 0x6f433687b10421 0x1e5c458885d03b2 0x1b3c14f80bf1a36))) (q (q (w 0xc02482e30bda 0x6640be81a10012 0x6745e2803710be 0x7ec16e81930b0a) (w 0xabc1408676806f 0x124148825904ba 0x8cc3aa4037806e 0x22fc10787088093)) (q (w 0x309c0e38c30817f 0x207416288868327 0xb1452841a1900e 0x71e0cf8c20837b) (w 0x1cb20fdc7890635 0xda4240420f849e 0x25fc62f8928843b 0x24a2140c3db1aae)))) (q (q (q (w 0x313a148c119022e 0x4dc09c82910232 0x52c45f42af8122 0x1e3c094828085bb) (w 0x4a6409874d028a 0x1a22140cdd91081 0x224c5db42e38ac2 0xdc034446588ca)) (q (w 0x273428a402f805e 0x102c40745058a2e 0x93c3804585903a 0xf0c1a483b48cef) (w 0x248443c43b587ca 0x296c451467f9082 0x146c2028e048dab 0x79c0ee45178a2e))) (q (q (w 0x77617c82f7008a 0xf66722843107b1 0x276c698889b1c31 0x1c1e4e78c5a8e03) (w 0x117c1338b171265 0x2efa22fc3791662 0x1bd2396c57308ca 0xda46cc488b8b2e)) (q (w 0x24762cc8c729197 0x2b22490c23314cd 0x764591492d8956 0x1e3401b878e926f) (w 0x36824a2c2cb05ae 0x252e40e874d0746 0x2eaa4b2c13f0f09 0x25143b2497581be))))) (q (q (q (q (w 0x303c17e863a928b 0x19c217ec2bb0582 0x3792039c1d700e6 0xf1c2c7497f81c2) (w 0x6bc2a643c18782 0xf4c56041af8372 0xa8436843c79212 0xdc450687e10d2e)) (q (w 0x1dba150c30703b2 0xf4e3b28777028e 0x20124e6c13f0f2d 0x129445f49d7997e) (w 0x286e608852293b7 0x1cec2c686e512a5 0xda453483eb0ce2 0x1a344ef8b2292a7))) (q (q (w 0x298e531812e951f 0x15e2557cd530449 0x15e6088813517a6 0x2b5216ec40d05b9) (w 0x24a256fc1111bc2 0x29da58bc03718ea 0x22e259fc81d0746 0xe944884b4d85ae)) (q (w 0x14822c1c5830b0e 0x216a2c3ce3117d6 0x1bce426887d0de6 0x27e2426cb2d10bd) (w 0xc1c5aa49f98046 0xbc253874316ab 0x24d607989349723 0x48a467c8cf1671)))) (q (q (q (w 0x2ce630e87fb0b62 0x1aaa5d0c14d13b9 0x23c40974bb7918a 0x72c2c448f1846a) (w 0x3b43554bb98aae 0x16b439c4bbb81ce 0x14561b886d30a2a 0x1e3c01b8e070f19)) (q (w 0x1e1c3cc8307061e 0x2efe55187a48b5b 0x27fc15480af0885 0x18f401b82830f1a) (w 0x1f4418981ed0f1e 0x1c3c3a0852b0fc6 0x15ac30f873b0d0e 0xdc438b85f91b36))) (q (q (w 0x37fc4bd86dd0d82 0x1294259850f1c0a 0x13a42768945177e 0x18a43c887870f32) (w 0x143e3cb87a50bb2 0x15ac602828301c9 0x176431485f91b36 0x1abc33d85ad0b46)) (q (w 0x2bdc39c870f0b42 0x1e443c387990e76 0x3962ec88550c52 0x104c1b885150cb5) (w 0x176431487970a1e 0x25142fd42838f4a 0x18a448a85d90c52 0x12e43b2450f8f4a))))))) (q (q (q (q (q (q (w 0x39425887648973 0x143c1b887170972 0x2a8a072c7a50c52 0xa0c3d28945199a) (w 0x2e02072c0e509ce 0xb243f4818319ae 0x18a430f86870abe 0x3bc07486ac8507)) (q (w 0x43c08686ac8593 0x1d74121881a8963 0x1c340a5800e8973 0x292a287c0e901de) (w 0x2c1228acd8b1b0e 0x2cb4494452b961a 0x349409c45a18d52 0x322d1c07f1c1e))) (q (q (w 0x216a006c31d063e 0x39e417545ad9c9e 0xffc37c45fb8aaa 0x1ae635c8c6e8cb7) (w 0x1b060fa89bb0751 0xea2018c03100dd 0x1c4c2f2406f9366 0x2bc453a85cb0bcb)) (q (w 0x1c142cc8aa70b22 0x1f8c30f8645163a 0x29d42f246f9860e 0x172c38885b68bcb) (w 0x2a9c2c88af10df2 0x191458e87050e06 0xc1c3f1845b0c3e 0x1c462cc8123078a)))) (q (q (q (w 0xf1438883911695 0x1b443e885b70582 0x187c3508b1d0e06 0x48c18387e308b6) (w 0x70401747118b32 0x17241f28481108a 0x70636586bf0b1a 0x18e41f48015090d)) (q (w 0x2af405983b30886 0x158443e81c10baa 0x1f5c357838d0726 0x1b2c35f88731066) (w 0x27ac58e87050a12 0x116c2d58477156a 0x166409183070fc6 0x5636286b703b6))) (q (q (w 0xd441e485290135 0x2c7438285b3002a 0x16642f28a750246 0x8ec0b385ab08ee) (w 0x56439823f0fae 0x254420189791089 0x9d451f852d002a 0x29d42f2801303a2)) (q (w 0x1c4411482350df2 0x191443988330fae 0x116c2d584770c3e 0x166409183070fc6) (w 0x2dfc34640159106 0x5415d826f0552 0x16ac23b861f0d0e 0x2df41564015860e))))) (q (q (q (q (w 0x8a4082822102fa 0x26e30f86871016 0x28641a1891908f1 0x94c58088868247) (w 0x244c42288830452 0xdc50c8123020a 0x7064e087628247 0x48e50c81050246)) (q (w 0x70650c81050381 0x228c137c1490f09 0x35c2201c22906a3 0x88c04d8025010a) (w 0x70420183510442 0x744091846b1042 0xbcc17a81051432 0x2a1473e8d308137))) (q (q (w 0x7064c98b3a8247 0x2022179c04d1acd 0x2143534351837a 0x2afc1a144038116) (w 0x2182221c0c90102 0x39522c6c6251a8a 0x253431c81eb0dba 0x4dc0828aed04e6)) (q (w 0x6140bf806b00da 0x1f4c3f08bd70426 0xdc404886f1062 0x187c322867503b2) (w 0x2d62036c73d0e0a 0x2a3c55285c985fe 0x19d4109821513be 0x2a3c15546b78c3e)))) (q (q (q (w 0xd041a182ff0572 0x187c34386b70452 0x36743ec82aa8d6f 0x31b2362c0df0596) (w 0xc7c03146dd811a 0x18e56f8e3d146a 0x1b840318b890f45 0x12dc42988891316)) (q (w 0x22fc24e87831a32 0x18e312809d0a1a 0x97c1a181cb1751 0x1be40e68a348df3) (w 0x221412f8ba31232 0x18c1ff840b1cce 0x1c045cf41cd87b6 0x1d8417681bf15be))) (q (q (w 0x8dc3d889190ba6 0x178c2f081c10452 0x17c445b862f0aba 0x148454e83ff093a) (w 0xdc441887d30a46 0xb2c43883db1a8a 0x1e0c01b88091112 0x22143f881cd10c2)) (q (w 0x6ec07e82aa837f 0x2fcc602817f1702 0x8a430c85e30bc2 0x1e8c2e9831117e2) (w 0x139c34584fb0712 0x20c43e98885037e 0x2ad44b8861f0d0e 0x222416588711a8a)))))) (q (q (q (q (q (w 0x21843c180371012 0xbca07ec7f1039a 0x97c06f8ab30262 0x48c2e988530452) (w 0x21bc41884f909f6 0x21c46a2861f0d0e 0xdc40488890596 0x11c5b541318f06)) (q (w 0x9cc1c6836b0ada 0x2e9455b83e70d6e 0x2e0406f8bab1566 0x12744298761009a) (w 0x1484542844907fe 0x3f42d581310a46 0x20c43e988890596 0x142435f864d10de))) (q (q (w 0x21843c1809d1a8a 0x202443883db039a 0x1a2a026c7f1006e 0x3f671f84f91b6a) (w 0x1a2c5378bc70a49 0x2202098c87109f2 0x4c41ef876111c6 0x21c402680fd110a)) (q (w 0x1363f881cd10c2 0x4c611b862300d9 0x148c0368229120d 0x1b62128d451222) (w 0x2aac035867110f5 0x72c08282ed026e 0xd0c17f8c9f1646 0xdc40483411232)))) (q (q (q (w 0x1fc444081d90a5a 0x1b443086250452 0x1fc4440804d1086 0xd8c6ce88528377) (w 0x5f443d855b127a 0x24e40dd8d3b17ae 0x189439d873d0d92 0xdc404806d10c2)) (q (w 0x13442188810a5a 0x4c4442406d8fe2 0x1b63f8888100da 0x4143d189271385) (w 0x188c09b8ad5156a 0x4c644288810102 0x4c4214825f0885 0x1d8402688430fe2))) (q (q (w 0x7ea026c78300da 0x7b422d83910802 0x22ec5c088bf0516 0x1f4c0e28c090dd6) (w 0x534286846b1062 0x1e0c25b881f05ae 0xc94058406d9086 0x207c4378a510263)) (q (w 0x207c0a688e48377 0x134235861f0d42 0xc1c4598a50837f 0x7640df822b045e) (w 0x220440f814d10de 0x11ac30f86450d42 0x6fe3c187f1009a 0x1baa0e6c5971521))))) (q (q (q (q (w 0x1fc20f6c22f05a6 0x1d840a4846b16aa 0x7ee026881f0f06 0x1a5c026846b06e1) (w 0x207c04e846b066e 0x15ec2914237809a 0x8a40df886104e7 0x218421a82370517)) (q (w 0x1fc417081fb037e 0x13440f809d08d6 0x228c21a828a846f 0xf644d38a25110a) (w 0x7ec11b82d71112 0x27423587f110e2 0x207c3c181bf10c2 0x17d45b4404d809a))) (q (q (w 0x207a0dfc1b90726 0xa43dd41fb866a 0x1a9a11bc04d0006 0x1344e0811700aa) (w 0x8a430e8c7e8517 0x1dc14582d38446 0x2740268d91081e 0x375c155428b9086)) (q (w 0x2434170c17d1012 0x8a42ae8d731a3a 0x22240268a77123a 0x22042968b1d0e06) (w 0x1a1c06a828b05e7 0x155a145c2370c3e 0x15746b9890d05c2 0x14b4444804d123a)))) (q (q (q (w 0x27046c842e19102 0xa2c35380bd05c2 0x1c0c06a804d046e 0x8de30f8687163a) (w 0xeb42c981d105a5 0x2743b0808307f2 0x15ac654428b809a 0x88c11485b715ba)) (q (w 0x164c55e81d103aa 0x21bc3e983f9075a 0x23ec58e87050e06 0x1341b887290b32) (w 0xb86048804c85a7 0x78c2c881e51951 0x15ac2af822303a2 0x29dc48e82f30452))) (q (q (w 0x8dc17082d307fe 0x1f4c440859911f6 0x222406a804d10de 0x1ca458e87050e06) (w 0x8de30f868706e2 0x2942169c2cb0555 0x8da179c78305ae 0x207a11bc8890c52)) (q (w 0x265440443358c3a 0x71411482b9058a 0xc1c2c6804d0c3a 0x8a412981fa866f) (w 0xdae2058b8883f7 0x1a9a1f3c4ab1b2d 0x149208ac113022a 0x16345914443937a)))))))) (q (q (q (q (q (q (q (w 0x8dc20181388ad7 0x28d4173804d019e 0x914129824b110a 0xd0419f8df10f46) (w 0x1342b582ff0622 0x207c1838b22846f 0x211a11bc58d046e 0x2464190816f03ea)) (q (w 0xc8601b804d0682 0xfa20fdc1fb0099 0x94c4d7440388f6 0x15ae026881f18fe) (w 0x100e313840b0805 0x15ee0ff85731429 0x7122f1c28f12d5 0x29d418987e30512))) (q (q (w 0x45442488468627 0x1f8c2f58a3505fe 0xa5c174846f10a6 0x18245078d190bae) (w 0x17b42b785430c02 0x139c24e850d009a 0x1bbc2ae8b890f46 0xc4c40f80371bfe)) (q (w 0x1fec45f83931c0a 0x29dc4a881b71062 0x189444083710dfa 0x2f243e9886f013a) (w 0xe4e312809d117e 0x384a2f5c09d14a1 0x7bc09846a78ae6 0x18742eb8617036a)))) (q (q (q (w 0x207c302830714a2 0x69c14f803705be 0x28d40f180031a3a 0x1a5c04e804d10de) (w 0x2ad449383710e52 0x7dc09541ef83a2 0x8dc08281ef03ea 0x34a4273849d03a2)) (q (w 0x221445f8b890f46 0x189404e87fb0726 0x185c2c581ba8257 0x18142a685d7112a) (w 0x187415c81bf036a 0xdc40f830714a2 0x884423817d053e 0x21bc418887b0256))) (q (q (w 0xdc439486970dca 0x220424e8ab5124e 0x22fc22b84ed1a52 0xe4c442804d0e76) (w 0x4ae312809d0ff6 0x327c648846f0259 0x24245928361022a 0x4ac1e38cd30ae6)) (q (w 0x139c24e88711786 0x1341c98885117e 0x1fec5c487a30a5a 0x22fc5e48625013a) (w 0x207a08ac625013a 0x454114806311ca 0x18941b88697013a 0xdc434b88e480c7))))) (q (q (q (q (w 0xfe208ac09d0c4a 0xf74285412b85c2 0x4b61d683ff06c6 0x106c4218d630ec1) (w 0x6ee1ff804d0816 0x59c6ff84590e11 0x1d8411c84170822 0x8944c3808304fe)) (q (w 0x1f4c0be81ad0442 0x1ca404e886f1062 0x19dc2f6862506e2 0x8a402685c30b2e) (w 0x6fe03183ff022a 0x1b940df87ef0a9d 0x2b0443d86250e76 0xffc02685c50aba))) (q (q (w 0x6fe08a822900c6 0x22020f7c07f0099 0x7bc11181d10b26 0x189439e8705025a) (w 0x8a402685c30b2e 0x6fc73383ff022a 0x1fc112412d80c6 0x4b42a7817d03df)) (q (w 0x21ec2ae81bf1cce 0x1cec3728ac10b8a 0x8a403183ff0c4a 0x1b2096c04d022a) (w 0x16ac191804d0106 0x1c22036c12d1112 0x59c6ff867b095a 0x18b411c84170822)))) (q (q (q (w 0x6fe1b886971816 0xd440cd819d08e1 0x134114806d044a 0x6fc3b083710d2e) (w 0x18c08a812d1112 0x20c4437809d0c4a 0xcdc2f2406d8fa6 0x6742f588090576)) (q (w 0x8940be854f10f6 0x210c3b083630106 0x106c2d885b30376 0x8a403688850816) (w 0x13443787d3022a 0x1a5c39d86e5013a 0x1b6031862506e2 0xea40fc8c870685))) (q (q (w 0x21c42e28ac10b86 0xa2a08ac037009a 0x102c42188810b32 0x1cf43828115110a) (w 0x18c2b583ff0c4a 0x261a08ac06d103e 0x2b042e183a91232 0x106c44285c50cee)) (q (w 0x15ac1ff804d022a 0x1b440f803700c6 0x2e8c1018a34822b 0x22142e18e671232) (w 0x15ac40f88430816 0x4b603183ff00da 0x1714096807f1a45 0x210c733840b110a)))))) (q (q (q (q (q (w 0x1b42b583ff009a 0x1b143c1412d80c6 0x26ac43d837910a6 0xd8c29785c5110a) (w 0x20c11283fb02fa 0x1b943648923009a 0x15ac1ff86250e76 0x1b440f80371012)) (q (w 0x4b403181151112 0x8946a083fa8107 0x221401e85c48377 0x4b404187610836) (w 0xffc036856b022a 0x171201ec04d00c6 0xfc42aa40638376 0x2b0a036cac10ae6))) (q (q (w 0xae45fd88890982 0x207c375803d10c2 0x274026825308d6 0xcd2041c22910a6) (w 0x2a641514115813a 0x34c4290843908be 0x2f546c8412d9136 0x16dc40f855d04a2)) (q (w 0x1f442cc86fd0c3a 0x134296888106e2 0x22141148853013a 0x2182041c58d0106) (w 0x214a0ddc03d0a42 0xf44308871150a 0x7de19b881e837f 0x21844388949037d)))) (q (q (q (w 0xc443d141bf807a 0x2ad44b889e709f6 0xf443084e71102 0x6ec0df88850b1a) (w 0x33a42968c268377 0x24642b38343146a 0x1340dd81bf0106 0x80e01b85d2837f)) (q (w 0x6ec2608083037e 0x7dc01e886110a6 0x214c0dd84c11112 0x20e01e8861013a) (w 0xaaa0ddc3070c61 0x5f430f86871886 0x2b44191846b0106 0x22c0488c96837f))) (q (q (w 0x11cc02681bf044a 0x36220dfc52d0106 0x6fc404819d11da 0x14b40418473009a) (w 0x207c3338340837f 0x4d20fbc04d037e 0x1a1c15580d51a12 0x5f40cf858d0c3e)) (q (w 0x1341a182b903ee 0x6fc40f80371012 0xffc0488398837f 0x21c458087d11086) (w 0xf443082291102 0x94c442832318fe 0x244a0fbc04d037e 0x20246c48a1300ae))))) (q (q (q (q (w 0x11cc02682b915a2 0x7dc40f852d0106 0x6fc114809d0dd6 0x20e0fb881f08d6) (w 0x21844388c11134d 0x11ac68741bf807a 0x22120fbc09d0646 0x7dc40f82530fa2)) (q (w 0xffc440804d0452 0x18bc2ae8c9e846f 0x25d4421428b9702 0x2fac3c188530547) (w 0x127414588890982 0xd04041887b10e2 0xf443083430572 0x3044190428b8b1a))) (q (q (w 0x2184438828b0a42 0x8de11b8083007a 0x167c16282c115c9 0x186430d81c508a2) (w 0x139c0df8361181a 0x21bc3e98521147a 0xf4430809d10e2 0x1ca434b881f1102)) (q (w 0x1d82145c46b06e2 0x24741218d730b02 0xf443088710fa2 0x214a170c3ff0106) (w 0x2a1442184510362 0xb84442842513fa 0x1f4c145849d1126 0xf443088711062)))) (q (q (q (w 0xffc440808310f6 0x1afc1b886fd103e 0x8dc23585090d96 0x186c0fd8b5c8363) (w 0x11ac04e84e7037e 0x2c2415142378646 0x2b2444484c110a6 0x7442c983ad0f06)) (q (w 0x17142e183a90b2e 0x147c24e81f70452 0x1a5c3948705046e 0xc8c23583710e7a) (w 0xa7c041887b013a 0x218402681b11102 0x2ac43041f7807a 0x7dc40f8253007a))) (q (q (w 0x147a055c1b1009a 0xea40fc80ab0b52 0x207c12985c50b86 0xf4430804d03ee) (w 0x2ae0d8829f0106 0x7de01e852510c1 0x4ac6c8428b8362 0xbfc40f8df10b6a)) (q (w 0x1bf439489e7124a 0x1ea42c687a306e2 0x13443884e71822 0x6c4440803d10c2) (w 0x148c14580ab110a 0x2ae0d8803d10c2 0x2743c182c314a1 0x2762095c3710d2e))))))) (q (q (q (q (q (q (w 0x225c4db804100de 0xd5c1aa89fd04a6 0xb2c66288b88083 0x20c43d803d10c2) (w 0xa7c02088851112 0x207c3c1804d0106 0xf443080ab0256 0x29bc0fb406f90e2)) (q (w 0x2184055835500de 0x35ca037c871007a 0x1bc1ff8951178e 0x1344388041110a) (w 0xa7c041803d10c2 0x4ac40f80ab1102 0x10601e88611a8a 0x1e0a037c2cb1171))) (q (q (w 0x207c04e849d1592 0x2ae0208809006e 0x29bc4448b4d0f05 0x21ec01e886110e2) (w 0x202401b881f0106 0x2182095c49d0082 0x2aa0d8c03d0a46 0xdc235888906e2)) (q (w 0x228a055c0411012 0x8a405584c7037e 0x207c235809d120e 0x6c40208809006e) (w 0x4aa055c03d10c2 0x6c4055888509f2 0x1d82055c03d10c2 0x2214095842d17c6)))) (q (q (q (w 0x207c01e8861013a 0x2ac0208809006e 0xb5c34b8a508257 0x38fc444878306e2) (w 0x21c405588930256 0x11ac01e8861013a 0x1044048037103e 0x214c2238b048157)) (q (w 0x4c40e88bb3175a 0x29440fd81b50472 0x210c3b083070c3a 0x10bc21289fd086a) (w 0x274438886f07fe 0x20c43d803d10c2 0xdc434b80ab103e 0x142435f861f0c8a))) (q (q (w 0x104404803708d6 0x207c04e82f28107 0xdc23583710d2e 0x2f0c44480411012) (w 0xdc43948697046e 0x202401b881f08d6 0x2ac041851f0082 0x45201ec03d10c2)) (q (w 0x20e0208809006e 0x1d8452886430261 0x8a4121823b047e 0x274026886f0106) (w 0x19141b88697103e 0x11ac01e88850c3e 0xf60208809006e 0xbba020c091101d))))) (q (q (q (q (w 0xdc3ee8995051e 0x6744be8c96809b 0x17fc04880370fba 0x14b44d6890d009a) (w 0x5ac01b87dd132a 0x86c02889ad03c6 0xdc3ee852d070a 0x67473c8d14809b)) (q (w 0x127468a4083865a 0x20c49e8811174a 0x14b4196836308d6 0x35401b87dd033a) (w 0xfe44798c968107 0x20c2c485bd013b 0x2402a80590e7e 0x89461081f30006))) (q (q (w 0x67440b8385009a 0xdc3ee852d121a 0x20e01b8a8c809b 0x1642de80510139) (w 0x24345dc80831a3a 0x1344b58da70056 0x1f740ce852d065a 0x34741d54051806e)) (q (w 0x205c16f81f3191a 0x369c4aa896b033a 0xdc3ee852d009a 0x20c02a8050813b) (w 0x1f740268da7013a 0x2144ce404d806e 0x14601b87dd009a 0x323402880e702d9)))) (q (q (q (w 0x67411085890492 0x1342968c5d0326 0x360a028c0370fba 0x203c3a680838d72) (w 0x39c494808900ee 0xa7c02885ed121e 0x24342ae854308d6 0x14b462e832d06c6)) (q (w 0x884114899d00d6 0xdc3ee819d009a 0x1d34041804080a3 0x32341078247103a) (w 0x144631896b051e 0x8840c9806b0452 0x15741b1804d133a 0x11ac296890d065a))) (q (q (w 0xdc3ee819d102e 0x13625586408083 0x23ba028c2a5026d 0x2ac43a140778746) (w 0x6d40f38167014e 0x16dc2c982890bc2 0x166446688b912a2 0x1de43b887670abe)) (q (w 0x1c141b886fd093a 0x1e143bf86210e7a 0x226c1e683ad0982 0x1bd43c040838ef6) (w 0x12fc26083cf0106 0x1dec3b982671136 0x2a12041c77d0976 0x226c25f86f507ae)))))) (q (q (q (q (q (w 0x12ec3bd877304ce 0xd0c0f840898982 0x123c4d5817d056a 0x1df4260878506c6) (w 0x16dc11483f50572 0x1e042af85991172 0x1bf446380830112 0x127431083710e7a)) (q (w 0x12ec3bd877304ce 0x13043c2877d0efe 0x24cc1e68a848107 0x1dcc25d82670106) (w 0x2af2044c77b1136 0x2243c084450a4e 0x1dfc260873d0e0a 0x20c49983ad06f2))) (q (q (w 0x1dec3b984bb04ce 0x20c31087848107 0x165c37140838982 0x1f8c30b855d0f02) (w 0xf2044c77b0bee 0x1274044809d8bb2 0x1c5c26087850976 0x2263bf83710e52)) (q (w 0x2e4114891901a5 0x148c3c083d51602 0x1c0465587431736 0xc4418387650ede) (w 0x12ec44d808905fe 0x1dec345877f0106 0x13043c28621097e 0x2261888af68107)))) (q (q (q (w 0x3242053c5d90fc5 0xdc1298c9f1a7e 0x2e611987428157 0x1864188871d0ec9) (w 0x1484041877b09ce 0x188404183710e52 0x34e3c2809d0f0a 0x1a2a08ac0830a41)) (q (w 0x20c3bd81151786 0x20c29240d381a6 0x8543ec8d828257 0x281c49c86bd0aba) (w 0x1db44b0877d0e7a 0x1dac52d840f14f2 0x21402787430ee6 0x6a40358075010e))) (q (q (w 0x1dbc23580d30f02 0x4c438681348263 0x6a668887688327 0x6c6098870d0271) (w 0x64c0d884190351 0x4c604181310e1a 0x7120c9c2430e85 0x29420d4c46b03e2)) (q (w 0x18fa0d8c30715de 0x1ed434541bf87a2 0x20c3bd8115037e 0x456041852501a6) (w 0x45409588ad0a41 0x45606980830ef6 0x108420e84270259 0x1482095c0d30ef6))))) (q (q (q (q (w 0x20c3bd83570d16 0x24047138558825b 0x10e20f3c3970742 0x4b466a81e7147a) (w 0xf413a861f0d0e 0x1e1431480830ef6 0x4c401b876d022a 0x4ae06987810256)) (q (w 0x4b60418bc10a41 0x9d4295843d13fd 0x1db439d870f007a 0x4543c28629006e) (w 0x20c06987810256 0x20c292812d0262 0x1f946e382f68107 0x34e13a86870c8a))) (q (q (w 0x456087810d02c1 0x28a47078bdf0ed1 0x2e146ab8a728257 0xc8c56c83d2825b) (w 0x82417b41e78e46 0x1dfa0fbc2750fca 0x1dac6c082350fa2 0x44439181e71382)) (q (w 0x7ee19183d30eee 0x1df45e1852d12e5 0x1dd424e877f12a6 0x14b466842098ee6) (w 0x1dfc4a98ba50efa 0x3543b9876d0ed6 0x1dac3b68209041f 0x340c10742098eea)))) (q (q (q (w 0x18cc0fd87810412 0x1ac0f387751382 0x1c8c0968adf15aa 0xf4c3bb8111026a) (w 0x1c8c1e9812b0646 0x30fc3be412d8646 0xfa40be818706c6 0x9d434386bf055a)) (q (w 0xf4312861f0a12 0x1dcc06a876b081a 0x1ac04381350cbe 0x262c56a81110ed2) (w 0x1ddc095874315be 0x4b43b780370eda 0x28a44c5876883cf 0x1ddc0f38dcf118a))) (q (q (w 0x7ee01b894683cf 0x3f2104c62b0a35 0x21fc312885d10d2 0x83c3108a18841f) (w 0x86e0ec8623040e 0x4dc51080230125 0x133a049c037026a 0x136a11bc17902e6)) (q (w 0x1c433f4289958a 0x306c1ed88070ebe 0x11ac01b80690c46 0xa3e6f3868a8517) (w 0x201a151c6230ebd 0xa9623580370c46 0x216a170c6251b99 0x189442e42f38c4a))))))))) (q (q (q (q (q (q (q (q (w 0x238444e8cea8643 0xdc31287fc8647 0x1884405432d88d6 0xcde1b18680866b) (w 0x21e21a8c34108d5 0xdc19a43938c46 0x26ec170433588d6 0xe5e4cb846b1cee)) (q (w 0xe662358e61132d 0x248c4708b5f0fc9 0xbdc348868f1272 0xe860c3846b04ea) (w 0xbfc196821b007a 0x15cc32583968757 0xe5e4cb83ab05e6 0xeae01b852d1555))) (q (q (w 0x14a430185d70bcd 0xeac1798321007a 0xb9c19e8229040e 0xcb42358397132e) (w 0xc8c01e43cf8436 0xeac17983cf0aba 0x81c173833d0452 0xcb44cb83210436)) (q (w 0xb82179c39708d6 0xe5c23583991332 0x27144e442e185e6 0xbce235803705da) (w 0xe84190c80101f9 0x86c01b82f30aea 0xa5423582ff05c2 0x21f214ac46b0686)))) (q (q (q (w 0x219407e42f38c42 0xcb62968aab0647 0xb8414a846b006e 0x80c235433d840e) (w 0xc7418f84ce872f 0xcf41798e77072e 0xa561a8846b052a 0xb8219ec42507f1)) (q (w 0x11ac1038037065a 0xcb40c38320865b 0xcb6235803705c2 0xc8623580370641) (w 0x14a42c8860b0bcd 0x8443368a410aea 0xcb4190820f0646 0x81c01b852d1556))) (q (q (w 0xa5417082290b56 0x148a107c21b08d6 0x84621285831596 0x2a141ff8bad00d1) (w 0xc8623580370a46 0x16a429283a50b7d 0x1c41908e7d0d16 0x19cc35f82110a8e)) (q (w 0x8a412e82f311c2 0x8dc19a821b05c2 0xa5412f81a504b2 0x198a0d2c20f08d6) (w 0x1a2c29185bd0a5a 0x8dc12e8207006e 0x83c235829504b2 0x69617081a5159e))))) (q (q (q (q (w 0x155a107c94d05ed 0x1b8423542119462 0x2fac0888092846f 0x5cc72282370982) (w 0x254504820716f6 0x8de23581a508ee 0xd040fe84fb1681 0x11ac11b8b2f063e)) (q (w 0x84211bc1a51412 0xdc114828b0a5a 0x694312820708d6 0x2c7c1d083928423) (w 0xd4417f803d0a5a 0x17fc5f582890422 0x2a7429085230982 0x25450482a50436))) (q (q (w 0x694597817708ee 0x1494498863e8423 0x2545048477147a 0x11dc5048a7f034a) (w 0x8440d28b2f02ee 0x30b411b8c688423 0x81c1088b7b02e2 0x8460d2846b012a)) (q (w 0x5e40b981771931 0x86c53f83de8437 0x8441518a0908ee 0xcfc14d8605034a) (w 0x11dc2358b2f1932 0x10c43454237834a 0x95c100801f0513 0x11ac1ef82371bee)))) (q (q (q (w 0x11dc10882a30436 0xa8c72481a51412 0x69423b846b0422 0x133c1768c2c803f) (w 0x11da0d2c46b006e 0x11ac00f80130ac6 0x8040e580aa8403 0x11dc235801f0026)) (q (w 0x94c48c81a48157 0x11ac00f801308ee 0xa6c30280ab8156 0x13920d2c46b067e) (w 0x148c09a83cb0182 0x29bc649868b022e 0x2cbc0d284c70436 0x282412582451932))) (q (q (w 0x11ac00f801304a6 0xa411341cb8156 0x13040e5813915ce 0x282464c8b2f034a) (w 0xdc129824b048a 0x2ac235801f0026 0x72e00f8bae834b 0x32c06686231875)) (q (w 0x4041df8033006a 0x2ac24e8a6f0206 0x193409e821b1412 0xcc51e866e8067) (w 0x2ac0be82ab0d0a 0xa8c1c78a09054a 0x88400f801300fe 0xae44bc80d50067)))))) (q (q (q (q (q (w 0x2cbc0e5856703ca 0x11ac00f80130686 0x1a406f8032806b 0xd409a80c51572) (w 0x72c045808502d6 0xae459781e50ace 0x266c15289790686 0x7c00980371412)) (q (w 0xce0d280ab08d6 0x398464389bb108d 0x11ac01b83430682 0xcc0d28d510156) (w 0x321a019c01f0026 0x2ac1a1834103ea 0x11ac1298d510066 0x11aa01ac01f0026))) (q (q (w 0x7d41a840ab8686 0xcc01a80ab165e 0xcc5e78a04806b 0x7e00f8013006a) (w 0xd634380338c3e 0x4b43b740ab855a 0x32e0a58768818b 0x281a066c01f0a11)) (q (w 0x40e11a8101803e 0x772096cb651039 0x6960da82750576 0x72e1dd84fd1cc5) (w 0xd041148a33026d 0x9d41068ca483bb 0x3702100c01f19be 0x802108ca2300e2)))) (q (q (q (w 0x4dc09c810501aa 0x118c304420180d6 0x8de00f83308437 0x17f212bc01f0a35) (w 0x7c2fb428b803e 0xa6e00f85f8852b 0x186a151c01f0b71 0x7c2db42a5803e)) (q (w 0xbce00f861685c3 0x1862190c01f0a31 0x7c2dd4323803e 0xcc600f8aa4865b) (w 0xdc219ac01f1565 0x7c45d4351803e 0x4ce00f813286e3 0x2ad21c7c01f0e75))) (q (q (w 0x7c39e4393803e 0xe6600f8c12872f 0x311a1d0c01f117d 0x7c46443cb803e) (w 0xf4600f8af2879f 0x268a1ebc01f18dd 0x7c3fd43dd803e 0x104600f868c87e3)) (q (w 0x228a20bc01f1419 0x7c46f441d803e 0x10b600f87e0884f 0x271a217c01f1501) (w 0x7c4b04431803e 0x116600f8b22888b 0x2d4222fc01f13a1 0x7c49d4463803e))))) (q (q (q (q (w 0x11be00f8b5288d7 0x2dca23bc01f125d 0x7c051448f803e 0x133e00f8b808147) (w 0x1f3226dc01f17e1 0x7c14344fd803e 0x142600f8670850f 0x1baa285c01f1975)) (q (w 0x7c5454519803e 0x14ae00f8d368a37 0x337a2a3c01f12b9 0x7c5234563803e) (w 0xcce00f83328ad7 0x1e522bac01f1755 0x7c2a94581803e 0x162e00f8ba48aa7))) (q (q (w 0x9ea2c6c01f0ea5 0x7c05f427b803e 0x11b600f846c817f 0x14122d4c01f1129) (w 0x7c36a4505803e 0x71600f81c48b63 0x22da052c01f0149 0x7c28b45b5803e)) (q (w 0x1ce00f80728a2f 0x7b22dbc01f161d 0x7c5c841ed803e 0x16ee00f89368b73) (w 0x1bca2e2c01f151d 0x7c53245e1803e 0x179e00f8b388bcb 0x23c22f5c01f0e21)))) (q (q (q (w 0x7c0e045f7803e 0xa8600f82a08383 0xc4a16ec01f05b9 0x7c4ed4313803e) (w 0x6c600f81b08bf3 0x264200fc01f14d1 0x213440945fd911a 0xda41e7885c8c17)) (q (w 0x216c0be895b005e 0x318c01e82b5018e 0x39c10389430122 0x31e04580850f82) (w 0x71230bc0e70271 0xc1c0e24619860a 0x1c8c15c88130c37 0x204c30b807f018e))) (q (q (w 0x4343f940c7806e 0x185e09c81350102 0x272230fc0910dcd 0xd44394416f82de) (w 0x188e16181c48c43 0x17ea312ccb112bd 0x9d429688d70ae6 0x17ee157803d01aa)) (q (w 0xa442fd89c104d5 0x5c6001817102ea 0x2e12682470015 0x2c0440e824f0bf5) (w 0x8a440d82af101e 0x205c0b8800b0e9a 0x5c613a803c8017 0x5f41c78923055a))))))) (q (q (q (q (q (q (w 0x21406a800b044a 0x2c08c89828017 0x24a464781c68017 0xf2005c00b1316) (w 0xf4a0e3c10508de 0x2edc44c43d38262 0x3bc07483d3027e 0x5242d1800e87a7)) (q (w 0x3bc1e98d5f0e1a 0x5243b443d381d2 0x22c0428bdf195a 0x1fcc44c81308b47) (w 0xf4c09c807f0b46 0x32bc4c1815e87a7 0x2ba402c89788b47 0xaaa2fdc09114fa))) (q (q (w 0x5f437b4629806a 0x21413a8035055a 0x35454f82c30ed2 0x9d4198403581d2) (w 0xd606a80350c57 0x18b61cb85291c15 0x1540fc865f03c1 0x18be33a803280ab)) (q (w 0x1560fc805503c5 0x78e52582190d4d 0x1e720fcc3510d2d 0xe5a10cc79f079e) (w 0x157c69e46338e0a 0x1fd413a84d88c7f 0x190e5148e648c83 0x206440d8ceb0fe9)))) (q (q (q (w 0x193631387f88c97 0x1e0440382c30c55 0x9d40524667903a 0x1ff45fe87188cdb) (w 0x139c044880a8cdf 0x130433746718f1a 0x1e3424e84e70ce2 0x19c60a08ae28cdf)) (q (w 0xa5427982d11809 0x36540448aa305e6 0x12743fb87ab0622 0x1ca438b880b0f1a) (w 0x2e6c403867386a2 0x19bc26080830976 0x189c403466f9002 0x1ff424e86708cef))) (q (q (w 0x222337c78d0cde 0x19bc3b6467f89e2 0x1a061a886d28cdf 0x1fd2342ccc10ed9) (w 0x2a54537468d97fe 0xd943fc468f9002 0x76c00883ef0d12 0x11f417d895f0026)) (q (w 0x13940828119022e 0x10f41b187ab0ffe 0x1a3c3c68311100a 0x200453783bf09f2) (w 0x1b2c24280330c8a 0x1a424e858b019a 0x19c43b643658cde 0x1e3424e83650ffa))))) (q (q (q (q (w 0x1a3e045801286cb 0x41408b847d12be 0x191409c8135009e 0x13e1b280d50066) (w 0x148c3a58435100d 0x139c279805d1b66 0xbfc090811f05e6 0x3dc09a833f020a)) (q (w 0x36406e80f905a2 0x1eac3ff876d03e2 0x35415c880b0fee 0x6e439486510f1a) (w 0x36541a88717052a 0x202c551866f00d2 0x1e3202ec49d009e 0x366027880b0cfe))) (q (q (w 0x7ac1b781090d49 0xb44339863d0ada 0x1abc33d86ef0eda 0xc4434982f309ea) (w 0x1e343fb87ab0ffe 0x6e401986450e52 0xa542c5838d1546 0x36541a887171016)) (q (w 0x174242843f009e 0x33436580d90ffa 0x13e3378069093a 0x1761b083d50531) (w 0x11a4510809f186d 0x4d402e835b0976 0x13ec54e8523026e 0x366400809f8222)))) (q (q (q (w 0x30bc1a040f7809e 0x47e0a687f51c92 0x4860ca824d03dd 0x28a45ef8e0f12bd) (w 0x7be5fe87fc832b 0x1ff440083df0ba5 0x9363c6876d0282 0x8a4696827f0381)) (q (w 0x201c1ff880b049a 0x112429183df08a2 0x1db40a087fd0cd6 0x1e3440087f70f56) (w 0x1e320e0c78d0d0a 0x13e40e041ef83de 0xa2460c424d83de 0xc4457b803c84ff))) (q (q (w 0x1e340e084e71016 0x704400824d04fe 0x1a343c6868503de 0x36606c81c18f1a) (w 0x3640f7c9050381 0x93621a852481b3 0x23fc288822d14ed 0x15a45f98805054a)) (q (w 0xdc437e87290e0a 0xd441cb8aa3099e 0x22e440181210fb6 0x65468587f70f56) (w 0xd0c15c82ff1016 0x47c4f28c2f0356 0x1fd40a5874b1a5a 0x1db406c87fd029a)))))) (q (q (q (q (q (w 0x5bc40341218382 0x279461783430242 0x52c3a58d2d023e 0x1ff40a687f50382) (w 0x386a06cc76d01b2 0x5343a587fd01ee 0x1db40e088010292 0x48607b81ee823f)) (q (w 0x4843fe84b71545 0xcfc15c82e71016 0x70408f87f5063a 0x36601e80d90eda) (w 0x13ec29080f70079 0x4866978520823f 0x304428184211a61 0x25c417941218242))) (q (q (w 0x161c72241958d32 0x7be04d82f68383 0x11ba116c0710889 0x25943d2427f820a) (w 0x53406242899042 0xb9e4638396854b 0xd9640786190f25 0xfc21b7c30508dd)) (q (w 0x63c153438d87fe 0x28a4494418f8552 0x312a154cbdf1c1e 0xca40fb442181d2) (w 0x11a60a689cc88a3 0x3142348d5d1025 0x23144c587c088d3 0x50c47a447d9452)))) (q (q (q (w 0x200a242cc8d164e 0x37242cc862d04b6 0x1f6c1ad8355100a 0x132212dc3b701ee) (w 0x132620f8aab1266 0x122c0e58bf909c9 0x2bec29684c90faa 0x13fc1db841f0d06)) (q (w 0x13c400835506b6 0x2f6414a441f81ee 0x2004261880b1b2a 0x122e1c788a7093a) (w 0x2f6c1d68dc9084d 0x107c40288030916 0x1bbc099441f840e 0x229c14a83910cf6))) (q (q (w 0xe3c1d083c509d2 0x2aac4058d950e32 0x3643fb87ff0a86 0x201c07b87fd093a) (w 0xffc1d0448b8a5a 0x201c245841f0993 0x3dc3fe849d01b2 0x364264441f840e)) (q (w 0x132607b87fd093a 0x132403e857912bd 0x72c1d0841b0e96 0x13c400836108ba) (w 0x3dc3fe871909ce 0xeca03ec0d9093a 0x275c316858f03b6 0x166403e81cb9006))))) (q (q (q (q (w 0x1acc1c98a41100a 0xf14274841512f6 0x127406c83a10e32 0x1ffc07b87fd07b6) (w 0x72c402407d8fee 0x25ec40386b30b32 0xd5c1c4874914f6 0x20143fc87f70ffe)) (q (w 0x2445ee41cb8a5a 0x225c2b988f713ae 0x1f4403841f0fb6 0xf1426487f90396) (w 0x29041c786e50742 0x1ff438c84e90726 0x1f606c849d01ee 0x200c1b489d71655))) (q (q (w 0xe3c37287ff0397 0xe84202840b00d2 0x3dc3fe849d01b2 0xae428c87f48713) (w 0x2b046b2822904be 0x13241b084670712 0x201c40084c30bda 0x1bbc206874b0816)) (q (w 0x1ffc03e84050cf6 0x1c641e284e90fee 0x1ff424e80d90742 0x7b458c438981ee) (w 0x8a43ed87f516de 0x1ffc56084331752 0x1a5c06c87f70f56 0xe241d281cb06a2)))) (q (q (q (w 0x201c3a5867b0dde 0x1f4205840d080a 0x13243fb87ff09d2 0x3641d08719078a) (w 0x1b9407b87fd093a 0x130c03485ed071e 0xf4203ec8010eda 0x18920e5c43f08b6)) (q (w 0x4d456f848d1a2e 0x4442668bdf15aa 0x127438c807d09ce 0x3dc3fe804f01b2) (w 0x1f407b84d280fb 0x1f412d864c8713 0x127406c83a107fe 0x275a12dc0f70ffa))) (q (q (w 0x200a1e2c25b0916 0x17b4402848b177a 0xe3c38786e50712 0x1bbc1e283931482) (w 0x10141a986c31bfe 0x1f6c12d841f0ff2 0x1c6427487ff0742 0x3dc3fe80d9093a)) (q (w 0x96e3fb807d077e 0x2f7c312435397ce 0x96c02783531abe 0xd6c1aa80f70996) (w 0x30e4153407d80fa 0x28fc2b1832703a2 0xe4c493838f1246 0x19dc3fe40f784ea)))))))) (q (q (q (q (q (q (w 0x2a8a12dc0d90ff2 0x37c62043538596 0x1c3c1c743898ffa 0x107e06a8486878b) (w 0x3c3e0814f1251 0x122e4b782088867 0x1326045819f044d 0x13f2265cd690ea9)) (q (w 0x1b1c21844cd85ae 0x2c9414b851489ff 0x92612782491586 0x332127c2c507c5) (w 0x294c5e142979472 0xc1c541450392e6 0x15a631089e68a23 0x128425482bf11b9))) (q (q (w 0x1f0c29888cd1c86 0x25c4453855f1052 0xa0c1cb87030726 0x18b2141c38f0dca) (w 0x5343bd42bf8b32 0x12a6707894e8943 0x2c9a2b6c8c5129d 0x13740a48d570952)) (q (w 0x5dc0b9835902f2 0x12a63bd835f06ba 0x8cc2e38435164d 0x5dc0b981790452) (w 0x8d4436853f0a7a 0xae44da84d089bb 0x15e60bb817302f2 0x5cc646829f0c36)))) (q (q (q (w 0x21a22c3c17702f2 0x21b40be86cf0c7e 0xae437288e71a3e 0x374c0e2838f083a) (w 0x200429e853b121a 0x5dc64683070b0e 0x10722c3c17302f2 0xc1c2c3801309ba)) (q (w 0x5dc0bc8173191a 0x22442544587807a 0x5e40bb8587191a 0x10d424245d382e6) (w 0x21b4290852509f6 0x17645518283093a 0x161c0bb817302f2 0x15e44ea8875007a))) (q (q (w 0x1ef464685d31002 0xa0e0b9817902ee 0x15e42ab869d0079 0xa0c432890d1002) (w 0x5cc646853d0a76 0xe3c491817702f2 0x32341e985868507 0xa0c0bc817702e6)) (q (w 0x13742bc821e8507 0x5cc64682830026 0x15b210fc17702f2 0x5e4242898d170a) (w 0xd740bb817306b2 0x253a141c58706be 0xd741ac898d15be 0xa0e10f828306be))))) (q (q (q (q (w 0x161c64680030951 0xa0c0bc817702e6 0x53c30e421f843e 0x354411482550eb2) (w 0x5cc10f8859191a 0x1e6a141c17902ee 0x216443a867f15aa 0x53412b43d3843e)) (q (w 0x8dc34f891b0ef6 0x283c4da849d0572 0x216429e835f07a6 0x5cc6468307043e) (w 0x28401e817902ee 0x35441ff822904c2 0x5cc29f853d0b7e 0x27b2141c28302ee))) (q (q (w 0xf4e143835f81e6 0x16641898ad31c09 0x216441487c30a62 0x5cc646823f043e) (w 0xa0c436817702f2 0x32342f388e510d2 0xa0c436821f10b2 0x12840bc817702e6)) (q (w 0x374c1a886970dfa 0x5cc646821f10b2 0x2cb210fc17902ee 0x21b400986630952) (w 0x5e40b98c8d0506 0x15542ab802d02ee 0xa0e10f853b0a7a 0xa9c15c860309a1)))) (q (q (q (w 0x32342a080330d0e 0x5f40bc817702e6 0x200429d853d0aae 0xa0c486880104ea) (w 0xf410f853d0a76 0x1b3a141cd6b043f 0xdc40082b912ce 0x37fc33c42a7843e)) (q (w 0x14a456981d50ba2 0x14c44348599057e 0x1bf413a88290f86 0xe3c387803d06a2) (w 0x5f42ab8dd30306 0x5cc0bb853b0a7a 0x87c01b880102f2 0x59c0578638890b))) (q (q (w 0x177c18781db0baa 0x21542b482bf0a52 0x9d441487c30a62 0x1c3c10f80371002) (w 0x60c2428869071e 0x14f40be85571ba6 0x31043f2801b0a76 0xcc3438801054e)) (q (w 0x5dc0b98037007a 0xab2153c21f02f2 0x374c0c3844516ee 0xa0c11480130cc6) (w 0x1a1c153886d1aa2 0x14ec01e82750066 0x87c01b88010a7a 0xa9e0bc817702e6)))))) (q (q (q (w 0xafe10f803712ed 0x121623785c91881 0x8043f28b5f0889 0x374c0c380330d0e) (w 0x5cc0bb8207057e 0x87c01b880102f2 0xcc34384848403 0x244c0828801057f)) (q (w 0x4c048813901aa 0xf410f80370402 0x2c1c06f87bc8403 0x5e415c82ed0556) (w 0x2164400817702e6 0x1dec10f8037054e 0x4041f08444890b 0x1b3c3d8855f1356))) (q (q (w 0x20041c786e5030e 0xdc100883b0026 0xcc3438485043e 0xdc0098801030e) (w 0x8b43ac43e1843e 0x16fc6a884350452 0xdc400853f0a7a 0x20ec10f82a710b2)) (w 0x4c1f0886d0402 0x45b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,69823399047487725704314935),(6,8412584596254762442899),(7,657604719695413264),(9,1425454),(10,1116958685869383735),(15,335),(23,1753174),(24,673463562802440916150704545799),(25,432),(26,571996610391542078202509271095),(27,1581239),(28,544997684231667760),(29,9150512881256066572303),(30,114),(32,127005874454574),(36,8264789916149141086255),(38,7084094707692833284118),(39,977381185167450166),(40,6936786505969716838539),(42,1941675),(43,7896138809287613046923),(46,68916889240304328551669914),(47,13651113095330943262770),(49,72845455409661261185933454),(52,14362787926),(54,75264524642109966758838415),(55,4464621029226359218201),(57,463914196019830795),(59,91282754682830183748460558),(61,6494042137350181625991),(62,119309226369078),(65,15101255704),(68,66528171753501),(71,1040445325188653191),(73,7896134311185476698256),(76,203543699298603833271004418297796624095009789440016390),(77,136347495260187),(78,991349),(79,1026944424662712477),(81,614090803520885369427733446712),(82,58827227914266),(83,544998784414605372),(85,30239925518358),(88,6368958896100940936211556945182760),(90,101167352111273),(92,648554083757973528),(93,1080987070233444441),(95,7600761199081552543776),(98,123158187483160),(99,1008906933590188128),(100,114363102445713),(101,5387070839945555091473),(102,428),(103,869294244422115472),(104,1630361895557480459),(105,130872714015390714659536951),(108,12214255649),(114,1116978477213294620),(117,8486470661088258408595),(123,52895744001406654872821786),(126,136905372762337),(128,62129386946608),(129,508963937866752047),(138,94018781536390),(143,123707273224246),(144,1026944424528699549),(145,1085492869623111884),(148,67707483715257492971192353),(149,118208037265432),(150,886437612163876186140134916160),(151,544988887132012576),(152,123709488103448),(153,931039717331005828323848421448),(169,96768768565387),(170,80273610948643),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(183,132503567728809),(184,450611),(189,194621209362531),(196,2089335797133173826439968242941962),(198,10846928735012546469894),(199,767611684168065468537604784168),(200,411078048925822023393198867443441444667426),(201,648580473110798360),(202,176479401771068),(208,9150666030035837517881),(209,8523413684433464967302),(210,52174531574135881825911141957540126766),(211,1035927981128999046),(212,9150449851748313432096),(215,1612345298024603689),(216,114859759901112006355722272),(221,11806956639300933394464),(222,1441218405574565920),(223,9187559534127987933328),(224,1121521666642010269),(226,35738154893344),(227,10402365495),(228,34155733468823776454246414),(229,517967839459205205),(230,1085481321462112365),(231,1695883),(238,11142702718613079842858),(240,11678351531),(241,9187564043226314039467),(243,123159730987032),(245,172630640795674),(246,292759817054060569),(247,11585672236971910905883),(248,136352328237113),(249,1026919682966642856),(251,777520040665260330118545809455),(252,321),(253,9150666030585996492944),(255,1121528813870252205),(256,1876175),(257,136352395296924),(258,9187564043223428407462),(260,12987052816778656350240),(261,3288653839),(263,52174227238944534280821267149520715782),(264,69520835506133846053937167),(268,8486204898674880069660),(269,108208048306936699987476518),(270,12618036865563303231567),(271,1876160),(278,15369355367),(283,1441187618913452080),(292,75264524642111066874454191),(294,132506252411025),(295,11806461178467179749408),(299,1585320401054597152),(301,8855446074959027961910),(305,72542633523834856305410182),(306,1080963428250927248),(307,1026944424327389391),(308,1035933475129811008),(311,1116958682647896081),(313,132506252345520),(316,36272091640008663909163026),(317,963856088674467872),(318,15385107005270667796505),(319,85219869163575),(320,8855473096552094556231),(321,16175112367),(323,9150666050926625734753),(324,1116998271174115361),(325,1693419987324829752),(326,113809789468807),(327,1121520017106206920),(328,105563519238208),(330,1693419988130267224),(331,47834259308566),(332,990908476791406732),(333,1693419988130267192),(336,481920897947926575),(337,1657386792527724592),(338,1008911876157349921),(339,1876065),(340,968379483538202688),(343,113812339810368),(351,869257953692303382),(356,1117010915222438008),(361,11437526291493953937430),(364,1860035030454779926),(365,2434136759790973803798492227059736),(366,436897547668365329),(368,1657386792527921200),(369,156548666258980209387730866219538066784262),(371,359),(373,9187523502581048852648),(376,1286294),(377,208914994790460),(382,7870322672226120318008302663680034),(388,74961887183172657987985472),(390,14315123794699138383901),(393,8295785334684867015603541810364448),(394,7933045820878834753671),(395,1441187618644951072),(396,9187505493131885412552),(397,277330306866150144393750085666),(400,1585320401323032608),(401,208914994659388),(406,1657386792259289136),(407,85771571175457),(408,30790016974870),(409,7870367244415686452791706793541649),(410,544983387359035417),(411,936862531476611143),(414,1085491219147604110),(418,14020070494803673833564),(424,413),(425,544998782736457753),(431,118209782341767),(434,7600923335263932317728),(437,508960089508675613),(438,12322888955985366491143),(439,517949694966734874),(440,66528238829624),(442,132505044328583),(443,9150233644881339097135),(448,8412728729038313152669),(449,616563963332200838486138675369),(450,127008761110697),(452,767590530917966999241062023193),(454,114905475416096),(455,420),(457,416),(458,1504253408134668358),(459,424),(460,1441187618443493401),(461,75264635318065312367788238),(462,13356040329),(463,9187564043226247192749),(464,53332220182560),(465,1080969473349263407),(467,788223402808057895),(468,8597218666330316988586),(469,1121528813870129326),(473,1486230763086635018),(474,6774587281134563385326454354542662),(476,1035946125621125267),(480,1630361895557537869),(482,371),(483,1121528813870227632),(484,1630361895557636173),(485,19647073926779507122053142),(487,517972787932479526),(488,63779392733266),(489,74962256289208513494114401),(491,13577312602188029493265),(492,1121521666641600657),(494,35737349390365),(495,1121521666642116753),(497,1441187618913452064),(498,1504246261309063238),(499,12618117929805699014681),(500,1504246261309030414),(501,1504245711217672206),(502,8117513263266808783002),(503,113813011087535),(504,53332488618016),(513,826978101976098343806891646990),(515,1026926830530494635),(520,4026941466),(521,1117015863359905820),(523,58827899027503),(524,118761685377159),(526,35738154827808),(527,1540314091594899526),(528,1008924524165546080),(529,1121528814205788361),(531,517972787932512298),(534,26391433527334),(535,206716307021912),(536,11806208971939372072977),(537,67706930105748257946779681),(539,8265136755452319170704),(541,1080987070167130256),(545,8412728729037709107342),(546,463901001410535438),(548,132506252443793),(552,6369444173129997091771864366571553),(556,4026875930),(559,3579060206902842753046),(561,106394622638968621897580576),(562,8892375604000712237256),(564,123158188490785),(565,19647258394225192422604814),(566,4169428079254035374094),(567,63225945579546),(568,1035928528602734689),(570,9150670554527931392200),(571,34714700478037713882166367519380612268320157351965),(572,1116994424628740271),(574,123159731904608),(575,1360145914492403726),(576,1540279456911474758),(577,12617969311018801217558),(579,1540279456911376406),(580,1540278906820018198),(581,12655011423451884421152),(583,508963937799495697),(600,1116979029653635192),(604,864770300876505137),(609,1121521666105204940),(610,4169446099150103117853),(612,127005338452103),(613,1008885487341592592),(614,4464404825654161514513),(615,66527433523256),(617,136354476007629),(620,1035933475196633138),(621,208914457788445),(625,8486326528305781686406),(638,292764765259038737),(639,12654759199330011447313),(640,96768433111086),(641,9187564043226314358990),(642,106394327427987208902737999),(643,12987052816778052313120),(644,463901001343385614),(645,500915584819723041118006952914951292125218),(647,7932780074412939157537),(648,12886179901),(649,100953275899619970961244239),(650,75264524642111064458494120),(651,1010265461218782103974638534688),(652,35737886392352),(653,1072111387911702669827462397966),(654,14362001441),(661,71946493676246669047557932604545187854),(662,227),(663,136355079839911),(674,118207567044679),(675,292764765258981393),(681,12987052816778924843040),(689,63225609928730),(691,106114617548957),(692,62129588371516),(693,792356585258722879859044245536),(695,13282196222757367775272),(696,891425031574052344718489354278),(698,463919145969901590),(699,132506654736553),(701,75264524642109967228846253),(704,58830449360938),(705,9150634525732053311656),(706,8855365002463449587776),(708,9150666051479267508390),(709,48384350666774),(710,69521130482871455388450832),(720,72542633384203475841572896),(721,7932888173449453944978),(722,277331515939561726010775109666),(723,9187564041576979865757),(724,208914994782253),(726,1035951066443358295),(728,8855220860884947009568),(730,544999332492271641),(731,97311141593120),(732,64682844448573985682481184),(733,58827899002906),(738,30225580730829676394897434),(752,871584749544235018415329902624),(753,8523229028602338467990),(754,508942495779250208),(755,508960090381361184),(756,123159664476249),(757,19940712114008344720139738446880440354),(760,124526480408516941180502096),(761,118209782177926),(763,36574175444396339576037408),(764,544988887064903712),(765,69823399115038421580660870),(766,91280983714334314741415950),(771,1121523865060548665),(773,8855446067256674869280),(774,8486466157489234174016),(777,1360184403841900582),(778,79171951534113),(779,8265073695707928616993),(780,35737886261277),(782,4362469408),(783,8523422700980246274198),(785,292766964819165209),(787,508960090113040416),(788,30790016876566),(789,63225677144086),(790,517973337956999210),(791,303),(792,96722588789153246367678496),(793,363),(794,14351864145614343323654),(795,8486466158039661658246),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(800,8486367065098192576576),(801,8265109705263225643104),(802,3547451),(803,136903694032953),(805,886434588447329560670866243631),(807,3318043),(809,864791189852258327),(810,3318049),(811,14499591230488700059682),(812,14647165183078376472610),(813,132498466873425),(814,3187043),(815,11745312907),(816,3186983),(817,8560329705972183711912),(818,3350823),(819,8855301946572316475414),(820,127008090284167),(821,1026944424864284817),(822,517972784711065626),(824,53332219764761),(826,3547439),(829,14942313105852063088706),(830,9187577558973267247304),(831,66528171794461),(832,353),(835,3547447),(836,2332724718724998253256490438705158),(837,125359426871496),(839,9597673518),(841,1711434386572542012),(842,2271889873847502041422045460684834),(845,11142189231282564972561),(848,3547457),(849,1035908187906162790),(850,2028471242300489109506482273075206),(851,1121528813869990059),(852,1080944184179867760),(853,702641815480746012),(854,1116972981198831736),(855,15052993570294320398402),(856,80273610948714),(861,1044962122311065646),(862,3481935),(863,3514703),(864,616566985941785177053134708909),(868,3449175),(869,3514711),(872,175926222979120),(875,911181903773496907051444265040),(877,64685206127272410331078795),(878,14430101639),(880,136903694753961),(882,3449191),(884,8486430116046624153744),(893,13577312603838975057999),(895,105560230600737),(896,1026944424528289937),(897,3481969),(898,3481963),(899,616566985831280376637992591560),(901,8486326530506415587462),(902,118207634554904),(903,3449203),(906,136904768725208),(908,53332488683552),(909,126456119541907),(911,927808048926826553),(912,123708951314577),(913,123154966519841),(914,4464634545524142047297),(915,15101239507),(917,864776896872423488),(918,9187564043226448634056),(920,1950088878576943126),(922,508960090381549647),(923,67705232969259177191153689),(924,66528171884636),(927,100616455241874),(931,11806844054255702507552),(932,1121523315976560841),(948,80273610948632),(964,2454431560583041301546289728946210),(965,100067437764751),(979,8744783628215493673102),(980,1026942225639629000),(982,1121528812863414441),(986,123709555286161),(988,927821796849270862),(990,963869287847886934),(992,1008886590141939808),(994,927808049665204302),(996,1035943925054292115),(1000,62129588273200),(1009,63779258589244),(1010,1396179110161997862),(1011,727942899128487870845396770822),(1013,36574175444400737622622240),(1014,12685000875),(1050,13892821131),(1059,8486322025807343861928),(1061,12987016787981637378080),(1093,9150670554527931367533),(1095,196819561537603),(1097,125359158403281),(1101,1026944424662982860),(1103,9150621011627119288416),(1104,1117019166458298457),(1106,116010759012502),(1107,3449209),(1108,3088705),(1109,1080930438539321431),(1111,3383599),(1112,131956428611680),(1114,118209782194321),(1116,544997684231733304),(1118,136902151102633),(1120,9187514482735061278822),(1121,3383611),(1122,1187979),(1123,3481959),(1125,886401642377635721902182555727),(1127,554661819595834264948295598105),(1128,100615380738099),(1129,1396217599444803639),(1130,136904298914000),(1132,58278478815287),(1133,927808048926761015),(1137,508965587066937361),(1138,175926222913568),(1140,1080969474155085885),(1141,100617260548135),(1143,1360145914559586318),(1145,118209782169742),(1148,1414189110893363247),(1150,188022327369750),(1153,172636010537010),(1154,15101264029),(1156,1121528814205984944),(1157,7084297404314104045593),(1160,132506252411087),(1161,13892968602),(1163,6715272446999947296814),(1164,12953493680),(1165,3514721),(1167,132506252411081),(1168,35737282256913),(1169,3449143),(1171,3416379),(1172,864771402066083904),(1173,103915929870492),(1174,1020135437826175645975857856537),(1176,1026944424931369167),(1177,1040449725382910154),(1178,968389382498607239),(1180,3481903),(1183,96718234826095207838384153),(1184,12282282119),(1186,85770027606044),(1188,1085494519091962077),(1189,911196411547415061556221181999),(1190,247607957162471252242194317318),(1192,62129588469840),(1195,100615448510488),(1196,1044962121573064870),(1199,819735405792378934),(1201,98967590600728),(1204,11437526291494759424041),(1206,9150593984536427307062),(1207,2892119),(1212,113811266068650),(1215,1396163716931960851),(1216,824241204979908742),(1218,113811198787734),(1220,8486326528305781686415),(1221,1761427),(1222,1499283),(1223,1116977929001156728),(1230,1040432130981970062),(1231,58280626102301),(1232,544971292731113504),(1234,1035913683047817277),(1236,80274080710762),(1240,1035951067315855456),(1244,127006881923177),(1245,1121528813870096557),(1247,123158188392481),(1248,11745312913),(1253,7084382987553988771984),(1255,9187564042676491460815),(1257,103916265373852),(1259,1035927977571672118),(1262,824243954093621272),(1264,1441187618040840209),(1265,1080987069696835665),(1266,1116998823077920948),(1268,13872496542762679066649),(1271,1117015865104793657),(1272,968374536406941831),(1273,106115221545129),(1274,100949475365900790123339790),(1275,69823804979453883109982342),(1276,114363102060679),(1277,9187491977384731058360),(1278,1085492869623087313),(1279,1666398390298755122),(1280,1117016417009008840),(1281,1080943082922844193),(1285,864744460742484032),(1288,136343804387383),(1290,8560329705974331482318),(1291,1085473625417785500),(1293,1026944424058880157),(1294,136351656190009),(1295,1085492868750647503),(1296,117659959222411),(1297,8486322008206566809616),(1298,508942496047685664),(1299,13892763783),(1300,14429593735),(1301,1026919682631098536),(1302,13624287371),(1303,1666466560019808306),(1307,101167352037514),(1309,24294293571),(1310,15101264077),(1312,3416427),(1313,8486511180284925698087),(1314,132505044328590),(1316,1040428282691068039),(1317,1121528813870399654),(1318,7600923328665922953231),(1319,11142914363599129722894),(1320,175926222979104),(1321,75264524642109967430238414),(1322,132504104575133),(1323,9150292205975515480184),(1324,1121523315238314134),(1326,869293696008462448),(1327,1396207697464320022),(1328,74962256293718157952106630),(1329,7084094713191062831136),(1331,35737349365777),(1333,12282183827),(1334,132502963167313),(1336,8486470663288824971398),(1346,1085492869623152855),(1347,13356523686532559257642),(1348,8412710711340798935190),(1353,12282282131),(1355,990911229328965786),(1357,13872496542212252172313),(1358,15101296841),(1359,1040455773166362759),(1360,136353267228750),(1361,66528171720760),(1363,172627016982570),(1364,963886330949066886),(1365,9187564043226314096814),(1366,100949475365906288218857486),(1367,614091105974070521880817033358),(1372,1121520016703504534),(1373,1441187618644819997),(1374,1630365194696540234),(1376,1121528813870252208),(1377,1121528813870317752),(1379,132505110650929),(1380,1020135437826175646525613670425),(1381,132506722214096),(1382,9187564043776405471408),(1383,132506655137993),(1386,1286286),(1387,13577312604388730871887),(1389,1085494518957400233),(1391,1286279),(1392,8296332496021207130562548075782162),(1393,53332219789341),(1396,932341339932147846),(1397,132506722107595),(1400,4362485802),(1402,436884901674221593),(1403,66528171753532),(1404,39881505303169422041218592422609936416),(1405,114363102478471),(1406,15503646855),(1407,136901546647641),(1408,508965587066945553),(1409,12953452601),(1410,8486475169637500305608),(1411,136904567431383),(1412,8486466158589753508040),(1413,544988887400448032),(1416,123709823778905),(1417,8486331036855090659496),(1418,13208413754460270772294),(1419,932345737978658880),(1421,1121523315976364201),(1424,1040455772629491847),(1426,1121530463808970968),(1427,810742502202146832),(1428,62129588420650),(1429,7302553858654636807934968194465862),(1430,62126769430560),(1432,1040450275608510671),(1433,1121528814205984976),(1434,4464621008333423632416),(1435,1228939),(1438,1049465171377447046),(1439,911196411547415061556288290863),(1441,1441187618644795417),(1442,84672462856331),(1443,132504104665233),(1444,127000640020519),(1447,15101198541),(1451,12952510513),(1453,13208332681419566997542),(1456,12618009843415447429145),(1457,101167351947411),(1459,1666466560019808338),(1462,123314123386405015691821122),(1463,1441187618913386528),(1464,12282085511),(1466,1396193953568972838),(1468,279807395206457740615961870370),(1469,8855306451275415355536),(1470,1261591),(1471,221207),(1473,131955220652110),(1474,12282110087),(1475,113812742193291),(1477,188030850195478),(1478,1035933472109625382),(1479,132504104607790),(1481,12953550897),(1482,8117522258919379148940),(1483,571997215260460432665081200814),(1484,1585320400987529296),(1485,1085492869623152852),(1486,11806461196059701379097),(1488,55314075418129009113047068),(1491,8560329705974532849870),(1494,12322888959833724805134),(1495,96768432914478),(1496,114363101986955),(1498,297137346941367964621597106216),(1499,702641815950508060),(1501,824244503850336284),(1505,136905372664009),(1507,16711819465),(1510,101716571005070),(1511,1433739),(1512,544757697290793402271590924428),(1513,13892796561),(1515,11142315362309238030383),(1517,8486479672687237652682),(1519,14429692051),(1520,13892706350),(1521,62126769307665),(1522,1121528813870399686),(1523,14429839495),(1525,9187505493132019638479),(1526,1121523863249158325),(1527,13892763793),(1530,116009685147786),(1531,1116992769656299574),(1536,869290946491195534),(1537,8412683685340961161351),(1538,299615645683329272013247643682),(1539,819741454247182390),(1541,1441218405574549536),(1543,117269494144196338226946082),(1544,1026944424931295389),(1546,122105197422654854925770786),(1548,1121521666642018508),(1550,96768164479022),(1551,8486322025257252274310),(1552,96218408665226),(1554,1085463728604979342),(1556,114363102445743),(1557,106114483200145),(1559,7121294492848293650486),(1561,11585420055184255893551),(1562,6715258919705907961910),(1565,594245071879327059109264850984),(1567,15503769766),(1568,1396179110161997846),(1570,1950085030084952078),(1574,98416425255046),(1576,126454307012669),(1577,932341340536160394),(1578,96218408771726),(1579,1026938926433427591),(1583,10537255051),(1584,8117513261617339646090),(1585,1040432681274695830),(1586,13893157003),(1587,788210208669253766),(1589,1121523862846480534),(1590,14429569159),(1592,67707557569739948162424879),(1594,13893034119),(1595,911186135677808726171221499951),(1596,1630427866859126826),(1597,127007553347719),(1601,136904701386921),(1604,11745280135),(1605,8412526042313250930856),(1610,1085463729074913426),(1611,8523413693231168536710),(1613,12416573609),(1614,100949106403997718168084494),(1616,1116978476005138460),(1619,8486335539904828006570),(1621,1013422628717961364),(1622,96217066496016),(1624,968374534997622918),(1625,1121502422503882858),(1626,968374534997680271),(1627,9150512881256066981969),(1630,79172958330896),(1633,136904768495797),(1635,127008962691278),(1636,869298093920968847),(1637,123314123386405014953541657),(1639,15100256345),(1641,1040455770549117063),(1642,1026944424327389329),(1645,1008923428546789520),(1646,12987016787981905813536),(1648,96768768688143),(1649,1896078671618916402),(1650,8892357587952868196564),(1651,132506721984685),(1654,1630362445917470767),(1655,1116971876250738704),(1657,1040432681274703918),(1659,118761685573767),(1660,1040432123062132782),(1661,9150242661980829327447),(1662,851277098341736614),(1664,9150449852303505703046),(1665,136354474958935),(1667,1080981022584717456),(1668,11208450182),(1669,136354475982937),(1670,963883576465236046),(1673,1013425378637856907),(1678,96768768655499),(1680,9187523502031762817175),(1683,6774919088359350094986369808326673),(1684,136905372336297),(1685,8855364996965891448886),(1688,1026944424528707788),(1690,1026944424931434711),(1699,118209782104209),(1701,73753367367590581383118937),(1702,8486331036855224877224),(1707,12282208403),(1711,11745337483),(1712,508965588275159088),(1714,1121530463808970936),(1718,11745280145),(1719,13651707639209487368242),(1722,3506368),(1723,1116991675178483832),(1724,932345739924947091),(1726,100615649910926),(1727,11142481974604192743438),(1729,12322933991431280402446),(1731,124806650757288),(1732,8523413693231168676015),(1735,16443400372),(1737,106115221545105),(1742,12618009843414642122777),(1743,1035945575932190859),(1745,136903225057464),(1746,136347495292971),(1750,1085495068646301872),(1751,1040437628540108969),(1752,5756041752418271895585),(1755,1040449723772100783),(1757,98967590600810),(1758,131948911910955),(1759,927840490828922958),(1764,100059182391339),(1766,1008905284121591904),(1767,85771571437601),(1769,1035926881885814886),(1770,136346555850807),(1773,13651108582381641228307),(1774,1085495067438088337),(1780,1035886192102858791),(1781,11142869348493644128270),(1782,1441257440988823600),(1783,1630365194696540207),(1784,106115489980561),(1785,828762948562706598),(1786,132502896590993),(1790,1117005963795832910),(1791,14942313113000029519938),(1794,15052993577442286829634),(1796,6774938895399978805198602399047727),(1798,8523413693231168536719),(1799,10537279627),(1805,1026944424595398801),(1807,1116978477548707933),(1808,927827291655610446),(1811,1396207703839662130),(1812,1396207703235690551),(1818,10884029392041627942946),(1822,136902151151773),(1823,1121528813669064924),(1826,1121521666642018461),(1828,136902151053457),(1830,1085481321462112361),(1832,1286159),(1833,1085497259615461425),(1840,136905372475561),(1848,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f4116866310c9 0x5cc10f80370a76 0xf861768d92845b 0xd8c35e8d83164e) (w 0xa0c2aa839710da 0x5dc0b9853b02f2 0x20ec10f80370a7a 0x2164583822d0402)) (q (w 0xd442f84485854e 0x10e42078525093a 0x87c1ae83590eb2 0xa9c42c8b0710ea) (w 0xf842d582011076 0x87c11680370abe 0xa9c42c8b0710ea 0x5cc0bb84851ba6))) (q (q (w 0xa0c11643e182f2 0xa0c1f0886c8507 0xbfc0e3813687c3 0xdc400817913ca) (w 0xa9c42c8b07043e 0x331a0e3c3e100d6 0x35b21f0c1c70402 0x149424e848701aa)) (q (w 0xa0c43689f5164e 0xda41c786c9045a 0xf846e98bad07fe 0x5cc0bc81770f7a) (w 0x21641cb86bd1076 0x121610081c7054e 0x149406a849d0ae9 0xd741ac84390272)))) (q (q (q (w 0x80441d82a710b2 0xf846e981c70f7a 0xa0c0bc817302ee 0x27020b9c48500d6) (w 0xf401b880104fe 0x8b40b98df105fe 0x17e44104173843e 0x1b845bd41779026)) (q (w 0xe3c13a8ce282f3 0x71e35886a30a52 0x1c9c133420192be 0x1492116c173043f) (w 0x8b44fc8aa9091a 0xa0e26a851e845b 0x304141845d089d 0x2082116c22d01e2))) (q (q (w 0xba026c76f009a 0x87c116428381e2 0x15c09b421f82e6 0x3b4060809118ce) (w 0x9ec305405781e2 0x3c41ff80570026 0xdc10f8e0f08d2 0x8b421d844e845b)) (q (w 0x8b6078821f0182 0x1f04253814d0741 0x87c0608957162e 0x8b4153c28301da) (w 0x25bc241422d87fe 0xd8c14b435984ae 0x10f406a83fb06bb 0xf8611680870506))))) (q (q (q (q (w 0x2041fd839d0151 0x98c153841b001e 0xf843e081690d52 0x87c0608057045a) (w 0xac202bc0ed006e 0x2a4007422d8572 0x1a8418b84310452 0xe741f984830d9a)) (q (w 0x5a421e80d506c6 0xa0c2538ae90026 0x2c5c626822d029a 0x3040768bf512ae) (w 0x3242a3800e84c7 0x8b4574801304c6 0x2fd44ab8b17189a 0x120a131c0c101da))) (q (q (w 0x2041b1800f09fe 0x35413183f907ea 0x129c5748013087a 0x3134116814d0506) (w 0x3b45fa8957162e 0x1a8421842638182 0x10a412b800f0db2 0x534116826307fe)) (q (w 0x2c5c6268013094e 0x3045748bf512ae 0x98e02b828301da 0x2541ff85b904ad) (w 0x21c5d842a7829e 0xe7434082a6873b 0x95c16c86d2854f 0xffc21489bf0996)))) (q (q (q (w 0x87c06a8bb1087a 0x21c02b8283006e 0x352c1ac42d984c6 0xffc5c38363070e) (w 0xd5c22e84610db6 0x53c1538013089e 0x3b410f843d01aa 0x98c04380570506)) (q (w 0x15e16c80c101e2 0xff41ff836306b1 0x1dbc25383bb07f2 0xb6404a8057137e) (w 0x10f406a8263010e 0x15e1418037043e 0x10f4131c0d5052d 0x1f0463283630506))) (q (q (w 0x87c06080ed00ae 0x87e60f801280af 0x15c1fe80230345 0x14b421e80d506ba) (w 0x3d20d1c05700d2 0x14b426f81a31642 0x27da07ac0c100ae 0x3d4077849107de)) (q (w 0x3d629684df00ae 0xd8c248848900d1 0x8020d1c43d01aa 0x68c1fe8023010e) (w 0x10f407a80cd0d96 0xf426f80570182 0x15e0b987008047 0x10b401982111889)))))) (q (q (q (q (q (w 0x3d60b983608183 0x226a0d1c17304cd 0x5cc4fe420182e6 0x1e0b980068423) (w 0x2a12133c1730985 0x5cc5cd428382e6 0xb660b98892854f 0x315a1abc17317d5)) (q (w 0x5cc601435982e6 0xd860b98cd486bb 0x24c21c3c17319c9 0x5cc50f439d82e6) (w 0xf860b987a88777 0x2a221f7c1731915 0x5cc72243f382e6 0xff60b98a2a87f3))) (q (q (w 0x1a2a218c1731291 0x5cc1c0443b82e6 0x113e0b98c108703 0x19aa22ec1731c35) (w 0x5cc698446182e6 0x101e0b984068907 0xc620f9c17303e5 0x5cc5cb431982e6)) (q (w 0x121e0b987a6890b 0x1192244c1730e0d 0x5cc1ec446582e6 0x110e0b9844287b3) (w 0x1452246c1730e59 0x5cc00644a182e6 0x12a60b98aae801b 0x3f2261c1731435)))) (q (q (q (w 0x5cc09140fd82e6 0xf7e0b983de8247 0x3062268c1731c7d 0x5cc2d344d582e6) (w 0x137e0b9861e89bb 0x27a02ec17300b9 0x5cc090409f82e6 0x7060b981c08243)) (q (w 0x92227fc1731a69 0x113c153417382e6 0x105a124c35b06aa 0xdc3fe831102e2) (w 0xac2de855882e3 0x33c09c816d18f6 0x1e5a015c25f18be 0x1c441b802b02e2))) (q (q (w 0x5f4521821300d6 0x764019842d0cea 0x96400987551b9a 0x8a4129825d04be) (w 0xc32015c03710ba 0x42408384170c6a 0x5fc0c2866d04ea 0x5c60b88012819f)) (q (w 0x16ea0bfc0df05a5 0x217212cc2ff020a 0x5bc6e6417182e2 0x1e5c52a89190686) (w 0x326c1f7417182e2 0x2954169c9190686 0x339c36082ec861b 0xdc48c83411b9a))))) (q (q (q (q (w 0xac0b88c9b02e2 0x69a015c02b0686 0x5c601b8d290d4e 0x1ddc01e838900d1) (w 0x21404587c11316 0x31520d3c38f1246 0x1ff41c789231c52 0xd5601b81a7006e)) (q (w 0xd5409b8037034d 0xd561148b00834f 0xe260d3803713dd 0xb846e6855d17d9) (w 0xcfc114824b048a 0xd4437e83890686 0xae4015885f1162 0x18cc55e41a7834e))) (q (q (w 0xd342ec83d0848b 0x7642c0424b8696 0xb861a683490026 0x514252848b0901) (w 0x1094419874f104e 0x18c0b883ff0852 0x2444bc8791044a 0x94c1a58347061a)) (q (w 0x5162b382d280c7 0x18a0b8c4a70ee1 0x8c7384063853e 0x3a42fd43899662) (w 0x18c412848b89be 0xfaa031c253011e 0x160435f81d119c2 0x18c411808f819a)))) (q (q (q (w 0xd241a382e104a6 0xd1c0474063869a 0x20ca047c34d0692 0x25c2cb89a11666) (w 0xfac1f28a3b07fe 0x3341c986bf1482 0x18c4068349068e 0x23c11482550e9e)) (q (w 0x20cc1628b74811f 0x8341ff85971666 0xfac1f28a3b00d6 0x160435f86871482) (w 0xd1c6ba80330726 0x4c406834d0692 0x23e4118063011e 0x342204bc0df0ee1))) (q (q (w 0x297a0cfcc55033e 0x28843b88c210586 0x1b34343819f130a 0xa7c048809711fa) (w 0x23c1708063101a 0x5f41e5409788e6 0x109439189590ee2 0x8a412a85bd01aa)) (q (w 0xd6424584df1852 0xb8404b882506f2 0x18e0478063101a 0xc1c52881a511c9) (w 0x18e031882c811f 0x25e1a58347052d 0xb9c2a8419f904a 0xb0c3b841a5830e))))))) (q (q (q (q (q (q (w 0xf9432d858e85c3 0x1b9435e87050a96 0xd241a3838f072e 0x20b4031882b069a) (w 0xb840a7831685cf 0x170411480330d42 0x109441384290e9e 0x1b942a5855d0b7e)) (q (w 0x163c2cb8347071e 0x20b41a683970e0a 0x208c1a480631056 0x94c406414f85ce) (w 0x15742cb85c1029e 0x1b94382854b0b1e 0xd241a3838f072e 0x18c415882d069a))) (q (q (w 0x53c0d287de829f 0xd341a380631056 0x3ee07d877080c7 0x20b20a7c3c50ba9) (w 0x20bc1a68349048a 0x5c4240406380c6 0xfaa0b8c38f0d92 0x3c4178401f803e)) (q (w 0x5c20d2c0630fee 0x20940b8c34b068e 0x53a0d2c827034a 0x53e01e834b069a) (w 0x186440642e184da 0xb9e03187f7006e 0x3c417082b30572 0x1e440a38171104a)))) (q (q (q (w 0x1fdc01b880d034a 0x7a0b8c82700c6 0x67a00fc349068e 0x1ac09c80d501e2) (w 0x7e03187f7003e 0x13f43c8845d0e9d 0x12740b8880d05ce 0xdc06686cb0902)) (q (w 0xd1c1a580630fee 0x67c07f8770833f 0x25c06686cb0902 0x1a520cfc34b068e) (w 0x14642f284cf050a 0x1dc416b814f07a2 0xe2424e84c11066 0x7c411819f104a))) (q (q (w 0xd3c1a587b3069a 0xdc0b8803d101a 0x7e2a180630fee 0x20bc2ae83ff0205) (w 0x130459286010a4a 0xf442eb824b1066 0xf4406834b069a 0x5c403187f7006e)) (q (w 0x1b2c07d84808207 0xd2c1a380cd012e 0x1f7c0818825003e 0x154407888ea803f) (w 0x53c1c7826d0dca 0x7c415834d068e 0x20ca04bc0630fee 0x12742f7855d0c02))))) (q (q (q (q (w 0x175c3728481111e 0x3341e8838f0d96 0xf41a5834d068e 0x25c412801f1056) (w 0x20cc125803c803f 0x292c122882e812f 0xd341a4882d0a5a 0x18c3fb801f033a)) (q (w 0x13045c5401f812e 0x157415b860101aa 0x1b942a8888f02fa 0xe3c365826d0bae) (w 0x20ac066814f07a2 0xd2c1a68347003e 0x1fdc04b8171007a 0x9a42c0401f80c6))) (q (q (w 0x2e14707892880c7 0x91c03d40979aae 0x3ee25b835280f7 0x40e5ef8a2914ad) (w 0x17920a7c1f507f9 0xe2c14a417183e2 0x11e20cfc5650a96 0xdc48c834301fa)) (q (w 0x157c14541a584a6 0x5745ad87c6848b 0x1034265424782ae 0x82205fc27b017e) (w 0x129c12b4209894a 0x71212bc40d0497 0x1c2a142c81d11d2 0x6d405842b3840e)))) (q (q (q (w 0x1a843228b6f07c6 0xa046ce87808163 0x217c05d850485c3 0xc5e31788ee85cf) (w 0x21fc23f806b1af9 0xd1e08b83971272 0xd1c0be80e7056d 0xdc40e8af104da)) (q (w 0x20721a3c0131b7a 0xe5c49c8af103ba 0x45c43f841705fe 0xd1c40382750026) (w 0x77601e80131b7a 0x354610817d0155 0x45c00489850122 0x2ae01e827503ba))) (q (q (w 0x7740558d79100d 0x240c19d40ab822e 0x364c00942218442 0xd1e19584508677) (w 0xae419f89f30019 0x4d406a83310cce 0x26344038275022e 0x2fc42f4349807a)) (q (w 0x2621a5c8511082 0x1352018c01f0062 0xd2c01883ff169e 0xaf444383430452) (w 0x199c19a82b9058e 0x1ac428875f0662 0x4dc4c589c101aa 0x21ac3e780ad026a)))))) (q (q (q (q (q (w 0x19240558841022e 0x201c13a878106a2 0xd243d0803d131a 0x4f44e0875e8063) (w 0x45c1a487a10062 0x18e2018c1dd0f02 0x7c0004099803e 0x2ae00f867a8003)) (q (w 0x18d20eec01f0d5d 0x7c5704349803e 0xd3600f8b788697 0x6221a7c01f1809) (w 0x7c3c44189803e 0xd6600f8dfe86a7 0x25321e2c01f1c09 0x7c23b43cb803e))) (q (q (w 0xfae00f8cca87a3 0x2db21fec01f0a55 0x7c28b4451803e 0x11ce00f85c488bb) (w 0x83a23bc01f0bd5 0x7c067420f803e 0x33e01b8c2e803f 0x25a18ac9350629)) (q (w 0x13742684097806e 0x120601b8d0088f3 0x142005c29f0015 0x144451240098012) (w 0x122e119861c80a3 0xb7e63582df1a41 0x16a26ec46f0fe9 0x2a5a02dc1df03fa)))) (q (q (q (w 0x6f444141df85b2 0x285a0fec8051036 0x15141f4416f82de 0x137e610801285b3) (w 0x812282c2330d35 0xe542284205833a 0xd2e070847b0696 0x1bf40dc83010a15)) (q (w 0xd440808519083a 0x15bc05586ee872b 0xcb415181b90b36 0x14841ce85248373) (w 0x110e22185228547 0x342079c0f306b9 0x11417c40d18762 0x76440d435d85ee))) (q (q (w 0x1d6c0a5877c8763 0x32e065800e88f7 0x18ea285c8db1089 0x2443a845158692) (w 0xc74593451780fe 0xc9c17b452b863e 0xcc49186451882 0x18b2298c275071e)) (q (w 0xbfc664453b8b2e 0x9d408282f7026e 0x146229ec1d10ac6 0x99c592453f8572) (w 0x15cc5664541878e 0x151e2f18c628a8b 0x15561148c1519e5 0x2eda12fc25f0405))))) (q (q (q (q (w 0x16d22b6ca291316 0x15be3b18cbd096e 0x3642b780fb0205 0x3ee01e814b006e) (w 0x158c0f481d70a29 0x1fc082801308de 0x35c0d98139026a 0x31043f280d501b6)) (q (w 0xdc426786870bb6 0x1e643d282cb0066 0x3ec6e78ca10f0e 0xdc06c8141007a) (w 0x40e315803c81f7 0x143c51341e98596 0x3e4156456f801e 0xf207cc2750fca))) (q (q (w 0x4dc06a8105057e 0x15ba2bcc08117de 0x15e46e78bdf106a 0x15be0a5803701b2) (w 0x2304331855d0201 0x8a452e84450816 0x38f46158d87006e 0xae408144458026)) (q (w 0x35403584450686 0x392409a81371382 0x30ac6df81110207 0x15bc01b80d91c7a) (w 0x15b2222c0fb1c92 0x143a0a0c4450282 0x1cc2222c13918be 0x320c01982751446)))) (q (q (q (w 0x32c06a80090a56 0x44456f803d026a 0x2f7c2228cad0026 0x3640a08dcf1c7a) (w 0x79c07d814b006e 0x20c3bb40098a1a 0x3ee5ef86428197 0x20d42108a270f81)) (q (w 0x238c42f414197be 0x3ec3aa885d0056 0x4d42108d5f0026 0x240a088370222) (w 0x4f423e87548057 0x24065802b0f2e 0xf433686b08057 0xdc08280d91316))) (q (q (w 0x13044fd41419452 0xcfc1a186ad0142 0x9d419882b90596 0x4dc06a80e9007a) (w 0xdc06c8141026a 0x28a401580090196 0x3f40bc40a1918a 0xcc415c8cef0982)) (q (w 0x36409e803d04ea 0x81c00480cb006e 0x46409a80d50142 0x2b0c5bd41418056) (w 0x61c26086e10f3a 0xae416580f90f4a 0x9d401983310d0e 0x3e601b80d9040e)))))))) (q (q (q (q (q (q (q (w 0x241425d83810531 0x32c0a0803d01f2 0x4d406a80a10012 0x46409b804b0056) (w 0x974499858281f3 0x12fc260846507c2 0x1094488828304e6 0x1d7c09e87a08283)) (q (w 0x33bc45c875a8297 0x127426089330ec6 0x120c2918525079a 0x68c25d82a282f3) (w 0x1e720bcc1790347 0x130449987a500de 0x148c29283cd093a 0x5e409e81a30906))) (q (q (w 0xdc06c81410296 0x28401580090196 0x1d14471879e80df 0x5e603780a10f26) (w 0xf40df80890ec5 0x68e290852509ce 0x7ec10182651255 0x5e409e81a30982)) (q (w 0x28401582070b56 0x1be03780090196 0xa0c27f8a3d0245 0x24065806f0296) (w 0x852037c0a10056 0x5a4636806b08e6 0x81c1a18b7b0452 0xf2a0bcc0330cea)))) (q (q (q (w 0xbe422c81d303ae 0x440d1c0330c8a 0x5e417681ab02d2 0x7ec17f8037085e) (w 0x5e61a88717040e 0x35dc00881ab0345 0xc7c0bc86ad10e6 0x7ec08282ff063a)) (q (w 0xe04261824900ba 0x12ec25f84c10402 0x24145ef8207093a 0xdc06c80f900de) (w 0x1d8a037c0a10056 0xd0a050c7a5027a 0x3c1768dbb06aa 0x1aa43dc816d02d2))) (q (q (w 0x1304100824917ce 0x357c0908bdf006e 0xa3a07cc9050ace 0x2240724121978e) (w 0x28410182530296 0x4c07c803d0242 0x149400480cb00de 0x486015852109ce)) (q (w 0xac09084ff0a45 0x1d7409e879e82f3 0x52c10182290fa2 0x8040bc83ff0856) (w 0x32c07c81210982 0x1bc009802b0012 0x274c0fa82228013 0x37c4128807f00ae))))) (q (q (q (q (w 0x4c00480579b26 0x1e82004c02b00de 0xc5c42e402b81ca 0x32e3f6840680df) (w 0x133c41081490ec5 0x20c260855d03e2 0x1e401289bf0ab2 0x19a424e80090272)) (q (w 0x39657e80ef06fe 0x125c29084d70269 0x229418a40f981de 0x9403580ef1bd6) (w 0xa0c1d1808b0026 0xcc33a84bf0876 0x9c07c808b0026 0x3940048079137e))) (q (q (w 0x1d3409e878e804b 0x9409c4027865e 0x70c0f9402581de 0x139203cc225044e) (w 0x1482045c44d0226 0x28204fc4fb013e 0xf41b081bf15ee 0x139c27b8123073a)) (q (w 0x20c2908a3d0a4a 0x344c19789288143 0x12ec10084ff08c2 0x27c4c580250142) (w 0x1444004813501e2 0x2409a80f1013e 0x1aac09f81308143 0x28408c81110522)))) (q (q (q (w 0x2864c580250012 0xa44355836f01b1 0x41408c81110be6 0xf44c580250012) (w 0x5a409f896281cb 0x94355816d02d6 0x231419740ef9316 0x23143a640ef81de)) (q (w 0x1e3c4948083027a 0x262c012800901de 0x2a7402e84c28107 0x111c072808309f6) (w 0xa9449440838142 0x262c01280090f82 0x23144df40258106 0x260418009004a))) (q (q (w 0xe8a012c51108dd 0x4a041c2290b86 0x22441040a19bea 0xc435440e58f1e) (w 0x11bc193862a81df 0x44e31e81dc81f3 0x7c2090c2550025 0x1ab2091c2d70082)) (q (w 0x2f4c3dc810303d2 0x28a45ef88b512be 0x444707870d01aa 0xb0c314410385e2) (w 0x1a8c06a870d030e 0x2044fb80130272 0x28a40b2895f15d2 0x14240ec86b08263)))))) (q (q (q (q (q (w 0x4f65ef8e510d46 0x189c1ca838b07d1 0x1afc59a82350816 0x6f4356413f819a) (w 0x5b40b4816b0942 0xd4434b813f0d52 0x4f42a18ad500d6 0x5544af80090026)) (q (w 0x40c15481310f72 0x22d45148bdf1c1e 0x1a1c1d382aa8263 0xcc1618af501aa) (w 0x4c403f812b0272 0x257c0b081030552 0x28a45ef80fb1c1e 0xb6431340fb916a))) (q (q (w 0x24409880f0b0a 0x1e7a081c0cd0d7e 0x2b7c4d4412b933e 0x49c05b81348263) (w 0x2d1c43f873509ce 0x20fc28680090bd2 0x4f637f810d17a6 0x139c2bb873510fd)) (q (w 0x494093800d0672 0x21dc09e8135016e 0x4345e9883f0aea 0x147406f850d0bd2) (w 0x1bfc01b88050012 0x133a05bc1310efe 0x220c092c17d1372 0x37c15c8cb30556)))) (q (q (q (w 0xdc0198687100a 0x4f627384e4824f 0x49c5a3887f0e6a 0x20fc1de857510ee) (w 0x194098810d17a6 0x10f405b806100ce 0x1b2c6ce8b6106c6 0x1dfc2f480df019a)) (q (w 0xdc402851d0a1a 0x4ac30a80090dfe 0x1134074849480c3 0x33dc20c8c2080cb) (w 0x2f3c35840678006 0x12742f4806700ca 0x1b411140678a1a 0x51205bc25303c6))) (q (q (w 0x106c3cf875d04a2 0x21fc03083a115c6 0x5143cf412780ce 0x184093825315c6) (w 0x29b4267406780ce 0x14b424241278742 0x19c01b8389097a 0xae41b1821a8257)) (q (w 0x35401182ab0926 0x11341bd86b08047 0x4c60e784950932 0xe3c34386e50045) (w 0x1ac2011c1310066 0x1e7c2738afb0116 0xe84338871907fe 0x8c24e8267076e))))) (q (q (q (q (w 0x21dc0c3877f00c2 0x201403380130256 0x2e4a011c1cf006e 0x15fc3cf8deb001a) (w 0x21fc57586710ae6 0x2343ae86b10836 0xfec064805300d6 0xffc6ce836307ea)) (q (w 0xcc1d086cb0cea 0x1dfc4028061019a 0xdc42780670026 0x3628680230bd2) (w 0x189c43b83ab10fd 0x213c2f480df0aea 0xdc40280610a1a 0x19c006883f0efe))) (q (q (w 0x3fc000845c8047 0x1f9415680db01ae 0xf40c3807304ea 0x18443387cb10ee) (w 0x20fc3bf8037100a 0xcc34383510da6 0x1ce0338013001a 0x18242ae834d15ad)) (q (w 0x310415c82c7057a 0x464289803d01aa 0x12d403286690d62 0x212c205849d095e) (w 0x1a1c03983ab10fe 0xcc36986fd0d7e 0x1843e58351019a 0x20fc3bf8037100a)))) (q (q (q (w 0x360118067001a 0xd4438b809d13d1 0x344418037100a 0x641e7400d8efe) (w 0x11c2c04017802e 0x2ac2aa4019808a 0x11618386228047 0x712033c3030321)) (q (w 0xb5c38c83710c22 0x22e17f827e80e7 0x23a04ec56103b9 0xe4c49383510d2e) (w 0x1c64b408f965a 0x1e603c8c62800f 0x1e3440284c5100d 0x35843a340d78ff2))) (q (q (w 0x211206dc0330d42 0x63a07fccdd0aa6 0x8ac058412b9c6a 0x4fe18385ba8263) (w 0x1e60ce854700f1 0x11fa0a2c2d71685 0x156c1fd817d00d6 0x239445482948297)) (q (w 0x170c2df82290aba 0x2b1c14a41558bb2 0x1cbc35088a711ca 0x5542cb82f30e66) (w 0xba0aac5d9060e 0x58624e84a50712 0xc820b4c63d08a1 0x11720bcc40109da))))))) (q (q (q (q (q (q (w 0x5e4166863d07d6 0x37f438f87ea831f 0x7120c8c8451082 0x47c3c68305143a) (w 0x13ec28886928347 0x3fc44341ab89ce 0x124445240ff8aa6 0x267402c8c2083a7)) (q (w 0x14d429b8ad680b3 0x774256845c83c7 0xab20f3c1790a0e 0x12a400941e985ea) (w 0x1874183813083e7 0x4c6019886b1b7a 0x560d082c50029 0x16420d0c53f0569))) (q (q (w 0x15d20eac1d50b3e 0x152c0c685f50036 0x6e2948369079e 0x6362cb819507c5) (w 0x20cacb1102a9 0x11d419e41fb84ee 0xbca100c425148a 0x272a10dc5390a6e)) (q (w 0x294c5608ac302e6 0x88e2b98a150af6 0x18c2112c30708d5 0x1574303424983f2) (w 0xc1c4a887e314a2 0x97602a85c284ab 0x15041338d8f0929 0xae42a24265878e)))) (q (q (q (w 0x9fe4728a510452 0x2d20e9c1d30ab5 0x63448440b585ca 0xc1c15c85d7031b) (w 0x1f45618b2502e6 0xa3e323854a82e7 0x2c1433e843d16cd 0x57459487ca8533)) (q (w 0x1143c0415982b2 0x14843da843a82bb 0xaa60d38012854b 0x2aaa15ec7c51089) (w 0x2de01b852d016e 0xa8c21d83570a45 0xb2e1e186a4858f 0x8541eb8b491b05))) (q (q (w 0xf7c263843a85b3 0x2a7421c42a5854a 0x18442e42e58a46 0xae40be822080c3) (w 0xe3c4918331055a 0x2ca2110c0330c8a 0x275c40288071b92 0x36006885c85e3)) (q (w 0x142209ec43d0279 0x105a0f4c18703d2 0x91217ac2710616 0x20f4422850b057a) (w 0xe9456542459082 0x3f42918a01057b 0x50621281410546 0x314a17cc4e707e1))))) (q (q (q (q (w 0xcfa048c9130122 0x41417f813511a6 0xc2e13a866d11f2 0xc5601986450d0e) (w 0x2440098317801a 0x4d218ec03d039e 0xae406a833f0116 0x22e13a87e5055a)) (q (w 0x8a409b82590681 0x19d423f842d00d6 0x4da12cc1d90066 0x257c4a88117186a) (w 0x30fc2ab837d0aba 0x5f4293803d05e2 0x37243fe82591652 0x201c0e780910026))) (q (q (w 0x37aa18fc037001a 0x11c02185bb16ae 0x19642ce86b50766 0xbd431681d50b2a) (w 0x19d43d587ff13ae 0x200c1c98a410066 0x200c0c0803d006e 0x4c12c8dc907b6)) (q (w 0x10e01b81cf0122 0x3542c58363187d 0x31ec4af8117026a 0xbc4b6820907fe) (w 0x2dc03e880b0712 0x246c0be8043007a 0x4c0668259063e 0x1ff40e78091001a)))) (q (q (q (w 0x1ab2021c037063a 0xed2023c2c91912 0x102c66e836903c6 0x78205bc4a3093e) (w 0x3002065c0cb02ea 0x330c250417580fe 0x606730857319ce 0x197c06a8105057d)) (q (w 0x176402f41e1966e 0x1bea02fc83d108a 0x2f9c02386a30abe 0x82418580128413) (w 0x1bf401986450d0e 0x1c3c13a805f06a2 0x7a43364209871e 0x354009806b1142))) (q (q (w 0x46459b8bcf026e 0x35bc02f86270412 0xcc343898b04ea 0x7a6006838f0e1e) (w 0x17845d68e511c3d 0x17c313840b094a 0xbc07f82751ade 0x33448d86bf03d2)) (q (w 0x10c006838f0e1e 0x105400c86a480bf 0xe8438c83bf057e 0x29c424e826701aa) (w 0x2f9c2eb843d0736 0x4c0c585d10baa 0x9d4185808b0a52 0x20f441c87b71082)))))) (q (q (q (q (q (w 0x1c3c01986450d0e 0x28bc1cd41e9871e 0x71c351843d0a52 0x12745f3898b179e) (w 0x71e1c7870f0c4e 0x71c01881e10d51 0x9d4185801317ce 0xcc322868703d2)) (q (w 0x71e021800d00be 0x7542ef81db0a29 0x17442ea8441150e 0x22c29481830316) (w 0x20f441c87b704ea 0xe3c38780330d0e 0x76e01783931482 0x8a40358bad0371))) (q (q (w 0xae40828343026e 0x128c1a58c41057e 0x102c0f18cdd08ae 0x33448d86bf0c4e) (w 0xd4437e80330d0e 0xbc0ed824705c2 0x3402f85ed038e 0xe3c37280cd0d96)) (q (w 0x37bc009405f8086 0x3442f81a71362 0x17e02f83931482 0x4da0d3c9511081) (w 0x69c1f4806b18aa 0x5d42ae836313c6 0x4c0be85570ab6 0x14b4006830b0116)))) (q (q (q (w 0x191434380cd0d7e 0x17e02f80430066 0xd0a0bac25305a5 0x69e01b8253194e) (w 0x69c48c814f0681 0x33f41a0414f84a6 0x4c0be825302ea 0x1a1c322830b0116)) (q (w 0x17c00681758066 0x2fdc12d405f807a 0x33c1748bf6834f 0x96c11483430682) (w 0x1ff440387f91ac2 0x343fe80d7006e 0x33e01b805f0086 0xae42068b470e95))) (q (q (w 0x202c5fb8aa30742 0x376c05240d7806e 0x96417a818904ee 0x275c00981d501a2) (w 0x39840c0814f1006 0xe3c38780370ffe 0x33c06b83931482 0x17c00687f90ffa)) (q (w 0x10e01e80370086 0x17e24e83891141 0x33e2cc84f109b5 0xc445718aff0645) (w 0x35e1a8872909e2 0x1d1420982dd0f25 0x13c423141818eca 0x5bc42341818302))))) (q (q (q (q (w 0x7640098253006e 0x17c68541b983a2 0xc2c6f4808a80bf 0x71e01986450d0e) (w 0xf9c3bf41e18026 0x1ac11341e99106 0xf404881e08413 0x103c4a841e1839e)) (q (w 0x157c00787b90d62 0x2f3c02b804717ce 0x71c13a80131ade 0xe3c387803d1316) (w 0x14e4171404783c2 0x17442ea854b075e 0x35bc0c58abd01a2 0x1a1c13a808b0a52))) (q (q (w 0xe4c520870f0066 0x7a41c786e5048e 0x15e06686cb06d2 0xf20f4c2510025) (w 0x11c017824500ae 0x11e0f083510e2e 0xf4053809f18a1 0x11c43c887d10ee)) (q (w 0x6fc2904047806e 0xb1a053c4c111aa 0x27a0dfc2a3098e 0x76c41f409f806e) (w 0xffc1048bac83b7 0x2f1c26a41e18a46 0x76c0f0843b09f2 0x4c0be802f0a7a)))) (q (q (q (w 0x1afc0e3808b014e 0xcc3228687019a 0x31020e3c2a5037e 0x2c0406f82291606) (w 0x21e443b875b0efa 0x29c0e3802f03b6 0x1a1c15281bf007a 0x6e46ea41c78066)) (q (w 0x83409c80d50556 0x8a40608deb00d6 0x27c009820304be 0xcc3438675034a) (w 0x113a060c0370282 0x5061418381123e 0x32a0d2c16514c1 0x66c00940cb8a7a))) (q (q (w 0x6e610382608337 0x4a0cec19d0025 0x1fc0094085810a 0x78610386d680ff) (w 0x138a101c2070f91 0x319c0094209840e 0x9161038988844f 0x4a128cbcd0025)) (q (w 0xfbc0094253992a 0x96e68e801284b3 0x4a12fc9850025 0x36dc00942619ada) (w 0xafe6f980128507 0x3532163c2071625 0x81c38d42c9840e 0xb761038aaa85a7))))))))) (q (q (q (q (q (q (q (q (w 0x4a170cdf10025 0x292400942e3953e 0xc761c1801285d3 0x4a18fc3a90025) (w 0x81c07543399382 0x54e0a9801281d7 0x4a19ec2070dd1 0x211c009433f9226)) (q (w 0xabe15780128683 0x4a1a1c2070b61 0x3624009434b99a6 0xd566128012869b) (w 0x4a1abcd5f0025 0x81c04940d381a6 0x81e10385fc8127 0x4a1b0c5a30025))) (q (q (w 0xd400940f781ee 0x2e0058012806b 0x4a1b7c4c90025 0xc3400940c7818e) (w 0xdc662a8012861b 0x4a03dc07b0025 0x16c0094205840a 0xdee6d7801280b7)) (q (w 0x4a1bec5470025 0xf4c009437f8a2e 0x2d605a80128703 0x4a110c2210025) (w 0x1e4009405980b2 0x246048801280f3 0x4a1afc35f0025 0x53c009417382e6)))) (q (q (q (w 0xe0e5e78012829f 0x1472009c8bd0025 0x8459e43898012 0x73c04840218152) (w 0x246412882ec8153 0xdc0f4807f0676 0x76c02b847a83d3 0x7a405482a90012)) (q (w 0x5ba02bc0430712 0x5be5c7814f061a 0x15e0b780570079 0x36c40fa802900f5) (w 0x45c088813913a6 0xce403f82e10676 0x404e40298706 0x11542208781075e))) (q (q (w 0x152c6ce83e50a72 0x62c06885d10baa 0x1b94364852906d2 0xe4c520838f0e1e) (w 0x91c13a80cd0d7e 0xcc34381db0116 0xf4054838f0dca 0x53c01489e308f6)) (q (w 0xe2400480570026 0x10c05482a9001a 0x4c18a803c8027 0x383426f400d801a) (w 0x244296808b02fa 0x1a1c0048383007a 0x36021800d0066 0x4e052811d082d))))) (q (q (q (q (w 0x3601e83170019 0x10a003cd87000d 0x3601b800d01b2 0x12746ea8aa31105) (w 0xc2c15181bf0053 0x24401986870c8a 0x10e00681cf007a 0x11a02bc3630249)) (q (w 0x1622023c00d0182 0x333c551407b86f6 0x9f41a740918e72 0x22404884530536) (w 0x27c015877f1baa 0x55c1a887170726 0x1c3c13a89ff10fe 0xc2c44185d9071e))) (q (q (w 0x14b4045817d00f6 0x32c01986870c8a 0x3402380330c8a 0x5d4014402b807a) (w 0x2b3c21d803d0a42 0xa6023800d0056 0x3832015c36f192d 0x24c09b82210f16)) (q (w 0x11bc034810501be 0xdc2968275014e 0x1dfc3cf8311007a 0xa9404f81c70086) (w 0xaa023c00d0052 0x22c18580cb02fa 0x29c01986870c8a 0x3401480430a5a)))) (q (q (q (w 0x71c1528047007a 0x3407e800d0052 0x139c04440298052 0x47c3c6804f0a42) (w 0x34405803d006e 0x15a2015c0370052 0x47c027852109ce 0x1e34188803d006e)) (q (w 0xa44028807023e 0xac07e800d006e 0x194c034400d801a 0x14cc2e840298282) (w 0x41407b402b8a72 0xcba01bcbe1067e 0x144423781050672 0xd741a44043801a))) (q (q (w 0xbf4156897f01c6 0x13e2b08112808f 0x4aa03dc3350edd 0xc0c18081ad02ae) (w 0x1a1c0e285190fca 0xe3c387802b0066 0x1ec410408b84ea 0x34c114823680f7)) (q (w 0x8341fe40918d42 0x41420885630652 0x1f940158157026a 0x1a1c38780d501c2) (w 0xe24019838f0662 0x7dc368409384ea 0xc1c35086870c8a 0xd4434b827e813b)))))) (q (q (q (q (q (w 0x29e2608068813f 0x1dba060c10501f1 0x26fa065c5850496 0x44401240d38672) (w 0x137a012c00d020a 0x2f840e7825f1c4e 0x4dc06a80c081bf 0x9406940c18272)) (q (w 0x1a1c01280de81a7 0x13a06fc2750066 0x2c041d789510482 0x2af42ef85dd081e) (w 0x9a4320874d03aa 0x206440e880f1036 0x13e1c98a410f5e 0x1872070cbe30eb5))) (q (q (w 0xce402780450326 0x9d401580df004a 0x3414f838f0e1e 0x9419c804f02ba) (w 0x3413a802b01be 0x13e1c7870f053e 0x11ba06fc4c10735 0xd4434b824f03de)) (q (w 0x3de13a80330c8a 0x11040d9818b0a29 0x17542ef83cf0a96 0x190430681d501a2) (w 0x2064407881b04d2 0x2904372829f0f5e 0x1c3c13a802b0726 0x945be411d871e)))) (q (q (q (w 0xa7c00a8c41024b 0x2a408e80330d0e 0x3402780090712 0x21dc236875c802b) (w 0xcac15d8477107e 0x3540778c4102b2 0xce409a806b0d1e 0x17b41c180250182)) (q (w 0xac0198687002a 0x1c3c054811d04ea 0x13c0048389071e 0x16bc6764015801a) (w 0x206c134864b17ae 0x13e14f8819103a 0x1a5c43f893f0efd 0x290400a804f06a2))) (q (q (w 0x19d41c786e50726 0x1f92095c00d0066 0x105c0c38bd7064a 0x34027414f84ea) (w 0xe3c37280330cea 0x13e00a83931482 0x7643368b7f0a61 0x5760ec8af082af)) (q (w 0x11c1c4416f84ea 0x4ac04e8307030e 0xac0b787cb10ee 0x1c3c00a804f04ea) (w 0xe3c33a86870c8a 0x1fc4df40158066 0x1a415780ca808f 0x13e14f800b1026))))) (q (q (q (q (w 0x2b43aa836b0215 0xd84327807f06fe 0x4142808167175e 0x8a411d824303a2) (w 0x1874578846f06ba 0xcc3228159060e 0xe3c38782750056 0x32e04582c10576)) (q (w 0x21411481d1175d 0xc4354861d15e2 0x9d417180350196 0x1d5201ac52d0a86) (w 0x1fc1bf82ad0806 0x14045d7817d00d6 0x2bc4114824303a2 0x1afc01986870c3a))) (q (q (w 0x1aa2065c275019a 0x7441a58baf010a 0xc430e8af10452 0x13c01a80690196) (w 0x54296829f001a 0xd613a83510da6 0x147a027c00d00f5 0x157450a8ba70e2a)) (q (w 0x203c3a6840f12a2 0x13c01282af0672 0x2074005881b00d2 0x54296829f001a) (w 0x3ba01ac03504ea 0xd2c5d78193010a 0x1874578822903a2 0x22c16180250672)))) (q (q (q (w 0x150c2968275006a 0x340694035802a 0x4d47138e0c809f 0x9d401282af026e) (w 0x2400a852d001a 0x1ee01a80330d0e 0x38340be81250559 0x1ec13a80370182)) (q (w 0x5429680330d0e 0x2cfa00ac0350012 0xd640e874d0836 0x5e4425823102d1) (w 0x1a45e9880f01b6 0xa7c409803501f6 0xac1a886fd0da6 0x30cc3d7838f0e1e))) (q (q (w 0x41417a80330c8a 0x207413a8417061e 0x54006881b0cda 0xd1409e89fe806f) (w 0x203a03dc3ad020a 0x22e0e083d91296 0x164c01b807b1042 0x30cc0ec866d0b32)) (q (w 0x1bf4006881d1036 0xcc32283510e52 0xe4c520838f0e1e 0x21fa01bc275002a) (w 0x1c3c13a802b011e 0x9d401b815d071e 0x19540a84037802a 0x6dc5da81671b3a))))))) (q (q (q (q (q (q (w 0x31dc6b083af1732 0x1ebc1c4880f0b0a 0x25440e8599102a 0x1b4c01a8bd3006a) (w 0x33436583510dfa 0x23c0458812811f 0xc3c2c9807b1042 0xbd42cc8c33020a)) (q (w 0x76433684170026 0x3440e881b04ea 0x19141a887290dfa 0x29041c7870f0066) (w 0x4e01b80150726 0x1a5c00688d91bd9 0xdc0ab801306a2 0x4c1a380150026))) (q (q (w 0xcc3438645006e 0x297c1b84013802a 0x4c01e401581aa 0x4e400a81368027) (w 0xaaa00ac00d008e 0x15c1f34037830a 0x1dbc0f8817f0956 0x2e0058069008f)) (q (w 0x1e7a02bcb2d10fd 0xda03dc75d0286 0xdc412f403781c6 0x84064408b97c2) (w 0x1e3a010cddd0852 0x31043f28029003e 0x1a1c40a87af053e 0x204010401f8066)))) (q (q (q (w 0x19d40a7877e8043 0xa616180330d0e 0x31040be80d50115 0x176426c408b8fca) (w 0xc1c07b408f9042 0x3413a808f012b 0x74469483408183 0x32e30e8af10452)) (q (w 0x60c05780d10a29 0x1f94620880f0316 0x206c0ea87af0116 0x2cc04c408b801a) (w 0x9d414f84dd06ba 0xfaa04cc00d0f5e 0x184438c83210782 0x1bb42b8818b0132))) (q (q (w 0xb6c0b386570c7a 0x7542ea808b035e 0x136440c82690bbe 0x16ac3d7881b1026) (w 0x191434383510da6 0xe4c52086e50066 0x1c3c13a802b0bda 0x3400980c1071e)) (q (w 0x4c14f82750196 0x183c676408b8182 0x206c26c8269082e 0x26613a83931482) (w 0x5bc43b80290139 0xcc04580298132 0x276027808b801a 0x3404e816f0131))))) (q (q (q (q (w 0x1a2045c08b00c2 0x19042eb80df023a 0x23c21e82af053e 0x3413482750baa) (w 0x1a61c7870f0116 0xa7c13a80cb0129 0x26a04ac0690026 0x3e46208531058a)) (q (w 0x1a1c012813501aa 0x9604a80690066 0x22c00984790085 0x96012809500d2) (w 0x94019800d0051 0x1143c24025807a 0xa61a88697037a 0x9ca00aca110029))) (q (q (w 0x1d32021c4350242 0x203c088840d0672 0x5dc2a982af0e56 0x20841a886d31026) (w 0x940058820808b 0x33436580330d0e 0x2e014829f001a 0x4bc14a83910265)) (q (w 0x1bc40f3880f02c2 0x17644b485a90c7a 0x150c00985ab04ea 0x1ca438b86d3004a) (w 0x20543d7868706a2 0xcc32281d9154e 0x7a034c03d001a 0x34009829f03e2)))) (q (q (q (w 0x20840348813007a 0x341a8869703fa 0x2e014800b053e 0x9414f80471041) (w 0x1b2c0198687001a 0x7e0058389019a 0xc1c16280910079 0x1d8a014c033003e)) (q (w 0x54014804304de 0x4c0198687003e 0xdc10740158016 0x1b7c00cc17b0032) (w 0x16ec10d815b0c7a 0x2bc4553822b045e 0x76404982a1060e 0x1ca40128543058a))) (q (q (w 0xcc322868706a2 0x18400f80150712 0x197400c40298016 0xcac115822f0b76) (w 0xc1c5538157181e 0x21cc3eb8da50542 0x942a180610052 0xe2401986450d0e)) (q (w 0x6600f80150016 0x2c16280930079 0x1d8a005c01f002a 0x8a41198273086a) (w 0x6400588830542 0x2e0098015003e 0x2ccc5758487101d 0xe843a683ff081a)))))) (q (q (q (q (q (w 0x127423381210f16 0xae45618d650a8a 0x14b4525817d0fca 0xcc3438573053e) (w 0x4c012800b007a 0xf4027800d1026 0x2b0c32980a6802b 0x5f43f282ad0572)) (q (w 0xa7c29682751496 0x940058015007a 0x4c00680330d0e 0x6629682dc802b) (w 0x94009829f002a 0x94009809f0016 0x6401e804f0016 0x2c14f80250026))) (q (q (w 0x2b3c24684d0802b 0x4c012800b002a 0x1d740a4877e8017 0xeec22583ec8027) (w 0x5940af8a4a802b 0x9625c861c803f 0x110a014cbf7025d 0x2cb44034037884a)) (q (w 0xacc06182088087 0x201a023c0f111e6 0x2c3fa80d902e2 0xcda027c0a9001a) (w 0x2c540ec842707fe 0x26c442e82350072 0x204c42f886310b6 0x2a41c786e5001a)))) (q (q (q (w 0xfdc1ff81e08073 0x4b41d683630e42 0x208413481d9084e 0x3440e881b1032) (w 0xe3c37283510dfa 0x33ec57c40618152 0x3409c80e7039e 0x2a40278047005e)) (q (w 0x1e942588136808f 0x11c443823507ba 0xa1c054803900c2 0x341d84039809e) (w 0x11c4778056808f 0x1ac04083a30426 0xcc33a800d0072 0x31d402740398152))) (q (q (w 0x9b405240398072 0x23cc030c2b3020a 0x18409d406981e2 0x39c0e7892880c3) (w 0x3440d808b80c2 0x1da048c04f0152 0x24203bc06b0102 0xcc33a807716e2)) (q (w 0x13c054800d1036 0x2c59681308123 0x2a401c80910127 0x25651687208073) (w 0x4e407380130d62 0x1ec6ab86b08027 0x21740098081010e 0x1f0470787968027))))) (q (q (q (q (w 0x12ac051407b937e 0x26609b84b118be 0x26419780951775 0xc9c18289dd00f6) (w 0x4dc07381050b76 0xa1c00983890272 0xe400680a90122 0xa1c0098077009e)) (q (w 0x13c01c80330cea 0x31d4048800d0152 0x222c2c94013809e 0x1db201ccafb075a) (w 0x2fdc09783ff1592 0x1ff2027c3511016 0x1fd4009804f006e 0x62201bc00b001a))) (q (q (w 0x2b4109821503ae 0x257c11983010606 0x204043874b0ad6 0x1a5c33a803700d6) (w 0x343fa83510066 0x2a400588030ffe 0x13c2128a42806f 0x10a43a58233085a)) (q (w 0xdd46e488050072 0x1fd41c980371482 0x4c054800b001a 0x20c29d803c806f) (w 0x804035808111de 0x109433a881b008e 0x206418488130066 0xdc00980a9001a)))) (q (q (q (w 0xbc49687688073 0x23ba027c1411aae 0x35f4035808106ee 0x220c0e7898f0d5a) (w 0x20e019867508e2 0x109c183859f0161 0x1a431b83ad0b26 0x217442d885703b2)) (q (w 0x1a61c98a410066 0x20c009800b0402 0x24605480370072 0x1d12024c04900dd) (w 0x1a5c16b814509fa 0x8cc109406f86a2 0x35fa04acda50ec6 0x109404a804f00de))) (q (q (w 0x1ac04080870092 0xcc33a80830122 0xe401b801306a2 0x92c3c240398152) (w 0x33448d83ff0bf2 0x2bec1ba8474809f 0x234079802f009e 0x13e01c80370026)) (q (w 0x13c100813f10b9 0x2a4076828d020a 0xdc009808d162e 0xde01c80050006) (w 0x51c3568d570f49 0x185a01cc30908e2 0x13e63a87c101ce 0x1be0438d9f026d)))))))) (q (q (q (q (q (q (w 0x148c5ed82bd07c1 0xe402784251222 0x2406c8c7500de 0x2c0068013006e) (w 0x19d418080668027 0x8d40198a250bca 0x52c1d68c78806f 0xe60ec83791266)) (q (w 0xc1c2ec88cf0eed 0x201c1ff815480cf 0x1fd42a180370742 0x5843ff87ab001a) (w 0x2a4005880b0026 0x2c3fe8dc9007a 0x204527406f8152 0x34246be867500d6))) (q (q (w 0x16240d2803302fa 0x14b41c28afd0152 0x23ba041c1cf0026 0x1ac33a83910636) (w 0x1c5c39485a9052a 0xbd46be80330742 0xa4449483510bb2 0x2a400687af1036)) (q (w 0x5840e78afd0a86 0x4c03780830b56 0x2040398d7e810f 0x120408b8d7d00d6) (w 0x58404380330cea 0x1bc0098afd0152 0x19d404a4087839e 0x35f4019806b0102)))) (q (q (q (w 0x21c410898f0d5a 0x2bf4054800d039e 0x3932037c06f0026 0x146426787550452) (w 0x17c3bb82d709fa 0x204c0ec803710be 0x218c42b87bf10ba 0x2a4005800d00de)) (q (w 0x17e01e80130a86 0xf74212822904e5 0x1e341828a25100e 0x2c00687f5023e) (w 0x2a8a037c05f0152 0x20c037408791a2 0x39c2558086811b 0x73c240876f1866))) (q (q (w 0x2a4006801315fa 0xe41b9802f0986 0x19d43228a410296 0x3440d80330726) (w 0x4c212852d0152 0x109421881948073 0x1bc04680390026 0x28da01cc03d00be)) (q (w 0xae46d681cf0a5e 0x1e941ee8abb0452 0xd4434b83730986 0x1ac04a406f884a) (w 0x109403783fb0192 0xcc01b8675110e 0x21cc41087d71b4a 0x2c00680391016))))) (q (q (q (q (w 0x17c00985430152 0x4a404b84688073 0x355c41a848080bf 0x362037cc7508d2) (w 0x20e00580390106 0x1094567843b0a45 0xe406c806f0106 0x4e005800d0026)) (q (w 0x47c3c683051449 0x1be0e780ee8073 0x732007c9e1001d 0x3c30e862d0452) (w 0x7641a886970d46 0x273c5e18488801f 0x108c5844083884a 0x18b42138597075a))) (q (q (w 0x2a400582f0810f 0x206c03b808a811b 0xcc33a8c75001a 0x73c2d0408b8152) (w 0x15c03b806101ce 0x34019808b0cea 0x15e0468c750152 0x1fd2030c0970f1d)) (q (w 0x10e005800d0086 0x18401a408b8152 0x3440e881b019e 0x1ca404980358152) (w 0x2a430583510dfa 0x18600680570116 0xae40358b631af9 0xda046c5e50a36)))) (q (q (q (w 0x1eac3ff88071b92 0x150c005800d0fea 0x168201bc0a900c2 0xdc63a81cf001a) (w 0x23401940618152 0xd2046c23501ce 0xbea01ac6fd0e52 0x35f4082810d0a22)) (q (w 0xd445788c300ee 0x2a4006881b008e 0x18401880a9011a 0x2a4006860b006e) (w 0x8cc010874a806b 0x192010c61d0452 0x73c4af803d00fa 0x6401040378dba))) (q (q (w 0x2c00687f5006e 0x8600980350152 0x31d42f98a6b1961 0xbe42724037839e) (w 0x21c10183ad07fe 0x2064148892900c6 0x31d4006881b008e 0x4c01b80a9039e)) (q (w 0x1ac201bc0350042 0x2a40e78c75001e 0x23e2007c0350042 0x146c119875d060e) (w 0x35f4136806b0102 0x3c07381170566 0x2a40198645006e 0x6e2007c02118ea)))))) (q (q (q (w 0x54040806d03fe 0x34240af848d1afa 0x292c58d8be50e92 0x3429681cf001e) (w 0xd40108c750152 0x122007c03d0026 0x2c034806b0102 0x34409802118ea)) (q (w 0x2b0200ac0a9001e 0x10b2010c22918e2 0x842968a4b02fa 0x204c42e81d9002a) (w 0x2a40068035001e 0x704028400f8026 0x1fd401c8806802b 0x9e2010c00b001a))) (q (q (w 0x16ec20b845b020e 0x1e3c28887e30ad2 0x3440e881b0382 0x4c2f680a90016) (w 0xd400a8130806b 0x3c054800b001a 0xd602b80158026 0x3c01a80830025)) (q (w 0x1f8c2e58dee806b 0x290440d85111866 0x70401983930c8a 0x3c054800d103a) (w 0x378026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(3,69823362217048873356296358),(4,1761313),(5,55),(6,193),(7,15034081312),(9,2031823),(10,131955287801888),(11,517972787932028935),(12,1121528813870039087),(13,3992233582707386744269500476126972255016435752),(15,9187564043220945027206),(16,1080987617841242144),(17,314451482990778764171594129767994394812450),(18,7084198304780330213408),(19,864776900026048537),(20,74960115975938725703499808),(21,203417369485362),(23,1753174),(24,16107331696),(25,432),(26,15436734496),(27,1080977717740437536),(29,9150512881256066572303),(30,114),(32,127005874454574),(33,131953609531424),(34,74961665822190992217194528),(35,4295352363),(36,8264789916149141069838),(38,9150449799521846689814),(39,67707483715257492568801313),(40,7084252347973107048480),(42,1941675),(44,8523310093394624233518),(45,61057284817148273964965934),(46,8117522270465593417882),(47,8265073695710142529569),(50,14497276051),(51,67707741649881564745048096),(55,131955287965808),(57,4464548963384440389657),(60,1040432129304018990),(61,67706930105742757569241116),(62,119309226369078),(63,9731956782),(66,9597706286),(68,66528171753501),(69,131955288358944),(71,9150620994035067125810),(74,91283049614549384029397006),(75,100615851221056),(80,132502560841774),(84,1695790),(85,1824012830304206920),(90,136901479964718),(91,500954136914040568625366293155679532867616),(92,648554083757973528),(93,1080987070233444441),(95,4543789651820224060597919485124640),(98,123158187483160),(99,1008906931710722094),(102,428),(104,1630361895557521419),(107,1121497468794830877),(108,12214255649),(112,8486150854381987700768),(114,9150449837458017976384),(117,8486470661088258187311),(122,14228750536),(125,123159732002961),(126,16712081633),(127,871584749913088770774127009824),(128,62129386946608),(129,4868332967001364479728781003063310),(137,247613398103517349159771635746),(138,94018781536390),(143,123707273224246),(144,132503030603822),(145,74961924076626715378827289),(147,72844274430684240670031904),(151,544988887132012576),(162,1441218405574352921),(169,96767426256942),(170,72845455022314853686059040),(175,91819019944070),(177,98416089710726),(181,95117554827398),(182,99515601338502),(185,5050916748230382704392726963929120),(192,871584749322792992854504120352),(198,5050916748230161347967442479415328),(199,479134189942218013732409561801003679088665),(200,74962256181057244203851808),(205,100616522227758),(206,127005875298350),(207,113652235457531251960594505),(208,6752256010983573946400),(209,9150598470536016609312),(211,74962256262181967859818550),(212,9150449851748313432096),(213,14020538927444338352243),(216,114859759901112006355722272),(220,7084346956007787855919),(221,11806956639300933394464),(223,16711950543),(224,136904298848413),(226,35738154893344),(228,34155733468823776454246414),(229,517967839459205205),(233,8523413693781260034214),(234,199018786078765),(238,1837523629186318408),(239,977398231155163290),(241,1657386792058101839),(243,123323420653510604347793440),(245,172630640795674),(246,292759817054060569),(248,136352328237113),(249,74962293209700666021363758),(252,321),(253,15089954594291389120518),(255,1121528813870252205),(258,9187564043223428407342),(259,91280983579209279060885518),(260,8486326515111373619247),(261,3288653839),(264,132506252378321),(268,8486204898674880069660),(270,12618036865563303231567),(271,8486322022506594091054),(273,616566985868164851538708660368),(274,2398292928205429145614),(275,657603620183785518),(278,100617260679225),(290,8486326515111373692975),(291,1612415116274950179),(292,8523219982912391184416),(293,12986944724889504055321),(294,132506252411025),(297,1085462629093359662),(298,792356888744416792031225454624),(299,106389051186294267465375761),(300,810744701494034478),(301,96768164454446),(302,132505111232683),(304,10067517486),(305,83018967040070),(306,75264524642103917632946326),(307,136903762043084),(308,1035933475129811008),(317,963856088674467872),(320,8855473096552094556231),(321,1040449723772100654),(322,8855301932278463528992),(323,9150666050926625734753),(324,1116998271174115361),(325,1693419987324829752),(327,108208048306892169431007289),(328,105563519238208),(330,1693419988130267224),(331,47834259308566),(332,61481845719324408449308839558192717922),(338,16711950481),(339,132506252443860),(351,828762948562632750),(355,8486331036855090610223),(356,8486331036855224827951),(357,2028471242300452216018334853971974),(361,126456119320623),(364,61151262878699353175269125449089949710),(367,9187523502031762809013),(370,8855450586256848289936),(371,871582331471189812182235447375),(372,1040428280677720110),(373,9187523502581048852648),(377,208914994790460),(378,63229099679791),(393,8295785334684867015603541810364448),(396,1121520016703488200),(398,616563963332200838486138626094),(399,8597218666330316947502),(401,208914994659388),(406,1657386792259289136),(407,85771571175457),(409,7870367244415686452791706793541649),(412,10335952942),(414,8486430116044812189743),(417,8855085709465080946720),(422,8523413693231168675886),(424,413),(425,299613227610234533879222730786),(426,1085458779393343534),(427,10537230382),(428,1824012831176761416),(431,118209782013998),(432,7932852137505340932142),(434,7600923335263932317728),(438,12322888955985366491143),(440,91269868142638),(446,1040432131384459310),(448,74962256289208513493475374),(449,1138734),(451,1085491220020134100),(452,704545),(454,114905475416096),(455,420),(457,416),(459,424),(460,1441187618443493401),(463,9187564043226247192749),(464,53332220182560),(465,1080969473349263407),(476,1035946125621125267),(482,1837523630058872904),(484,1630361895557636173),(487,517972787932479526),(488,4237634335697963120381636660080629051138785309),(492,136904298438801),(498,1504246261309063238),(504,53332488618016),(505,995413729243398294),(508,136904298856605),(520,4026941466),(523,58827899027503),(526,35738154827808),(527,1540314091594899526),(537,67706930105748257946779681),(539,8265136755452319170704),(548,132506252443793),(551,123709890822301),(552,15052993577442018517068),(556,4026875930),(559,3579060206902842753046),(564,123158188490785),(566,4169428079254035374094),(568,1035928528602734689),(572,136905372737693),(575,1360145914492403726),(576,1116993322700849286),(581,35737282281489),(583,508963937799495697),(592,9187564043223227007144),(613,1008885487341592592),(614,4464404825654161514513),(617,136354476007629),(623,91268995694638),(641,9187564043226314358990),(642,11142189240628413808657),(643,12987052816778052313120),(648,12886179901),(649,100953275899619970961244239),(653,1072111387911702669827462397966),(662,227),(698,463919145969901590),(706,8855365002463449587776),(710,69521130482871455388450832),(722,277331515939561726010775109666),(726,1035951066443358295),(731,97311141593120),(754,508942495779250208),(755,508960090381361184),(761,118209782177926),(763,36574175444396339576037408),(764,544988887064903712),(773,8855446067256674869280),(774,8486466157489234174016),(777,1360184403841900582),(782,4362469408),(787,508960090113040416),(790,517973337956999210),(798,15089887040847405711394),(802,3547451),(803,136903694032953),(816,3186983),(818,3350823),(826,3547439),(831,66528171794461),(836,2332724718724998253256490438705158),(839,9597673518),(841,1711434386572542012),(848,3547457),(849,1035908187906162790),(852,1080944184179867760),(856,80273610948714),(861,1044962122311065646),(862,3481935),(863,3514703),(869,3514711),(872,175926222979120),(882,3449191),(897,3481969),(898,3481963),(903,3449203),(906,136904768725208),(908,53332488683552),(914,4464634545524142047297),(917,864776896872423488),(923,67705232969259177191153689),(927,100616455241874),(948,80273610948632),(982,1121528812863414441),(988,927821796849270862),(992,1008886590141939808),(1009,63779258589244),(1011,727942899128487870845396770822),(1050,13892821131),(1103,9150621011627119288416),(1106,116010759012502),(1109,1080930438539321431),(1122,1187979),(1123,3481959),(1125,886401642377635721902182555727),(1128,100615380738099),(1140,1080969474155085885),(1145,118209782169742),(1157,7084297404314104045593),(1163,6715272446999947296814),(1165,3514721),(1168,35737282256913),(1172,864771402066083904),(1180,3481903),(1184,12282282119),(1186,85770027606044),(1199,819735405792378934),(1216,824241204979908742),(1222,1499283),(1234,1035913683047817277),(1240,1035951067315855456),(1245,1121528813870096557),(1247,123158188392481),(1259,1035927977571672118),(1264,1441187618040840209),(1265,1080987069696835665),(1272,968374536406941831),(1281,1080943082922844193),(1285,864744460742484032),(1298,508942496047685664),(1312,3416427),(1317,1121528813870399654),(1318,7600923328665922953231),(1320,175926222979104),(1324,1121523315238314134),(1329,7084094713191062831136),(1331,35737349365777),(1336,8486470663288824971398),(1353,12282282131),(1357,13872496542212252172313),(1358,15101296841),(1360,136353267228750),(1361,66528171720760),(1366,100949475365906288218857486),(1372,1121520016703504534),(1373,1441187618644819997),(1376,1121528813870252208),(1377,1121528813870317752),(1381,132506722214096),(1386,1286286),(1389,1085494518957400233),(1391,1286279),(1393,53332219789341),(1400,4362485802),(1403,66528171753532),(1406,15503646855),(1413,544988887400448032),(1421,1121523315976364201),(1426,1121530463808970968),(1429,7302553858654636807934968194465862),(1430,62126769430560),(1442,84672462856331),(1453,13208332681419566997542),(1473,131955220652110),(1474,12282110087),(1478,1035933472109625382),(1482,8117522258919379148940),(1486,11806461196059701379097),(1488,55314075418129009113047068),(1494,12322888959833724805134),(1507,16711819465),(1512,544757697290793402271590924428),(1513,13892796561),(1521,62126769307665),(1522,1121528813870399686),(1527,13892763793),(1539,819741454247182390),(1541,1441218405574549536),(1546,122105197422654854925770786),(1550,96768164479022),(1561,11585420055184255893551),(1565,594245071879327059109264850984),(1583,10537255051),(1584,8117513261617339646090),(1589,1121523862846480534),(1594,13893034119),(1611,8523413693231168536710),(1614,100949106403997718168084494),(1621,1013422628717961364),(1624,968374534997622918),(1626,968374534997680271),(1627,9150512881256066981969),(1645,1008923428546789520),(1646,12987016787981905813536),(1660,1040432123062132782),(1661,9150242661980829327447),(1665,136354474958935),(1667,1080981022584717456),(1668,11208450182),(1669,136354475982937),(1670,963883576465236046),(1683,6774919088359350094986369808326673),(1685,8855364996965891448886),(1699,118209782104209),(1707,12282208403),(1712,508965588275159088),(1722,3506368),(1729,12322933991431280402446),(1745,136903225057464),(1758,131948911910955),(1782,1441257440988823600),(1796,6774938895399978805198602399047727),(1799,10537279627),(1807,1116978477548707933),(1808,927827291655610446),(1833,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7042888a2500dd 0x340458c75006e 0x54009800f0152 0x6e45658448802b) (w 0x3429680191636 0x2b041cf85730152 0x4c01a800f084a 0x2e845e9400f802a)) (q (w 0x20d4219804f17de 0x11a402f811b1aae 0x3c06c81bf18ea 0x3e005800d0026) (w 0xd7c07882910a25 0x33435f800f101e 0x4e006800b0fea 0x152c33280170fcd))) (q (q (w 0x18342288aad171a 0x9a41e48013005e 0x1b94520849d1036 0xe4c31383f10d7e) (w 0x10440c80cd071e 0x207440787f50b0a 0x3c005800d102a 0x3c00581a68027)) (q (w 0xd8c0e48190802b 0x125424d8031093a 0x1e4452873f00d6 0x3c1c080f1033a) (w 0x66c34784de802f 0xd3414380038006 0x5400b800f0a5a 0x1a5c12a40158026)))) (q (q (q (w 0x201403e801506a2 0x4c403800f1a56 0x2dc2d640178016 0x1bf436983a11a1a) (w 0x6606686bf06a2 0x179c03f8ad51c41 0xd6007840b13c6 0x3c41dc85f306c1)) (q (w 0x3c53888a5006f 0x5c01cc0f106be 0x74c2ff8494809f 0x13c0ce82830d76) (w 0x14b400a801701e2 0x3c68683a0802b 0xd600a8013006a 0x35841e2823f0625))) (q (q (w 0x33740f184a30032 0xd420582470c4e 0xe3c36986fd0dca 0x54017834d06a2) (w 0x5c009800f0a5a 0x1cfc0ce80368027 0x56007835f01e2 0x6606a80bb0ae9)) (q (w 0x21fc1e7817d0e7e 0x3c42088790502 0x4c0188015005e 0x14b41a64035802e) (w 0xc400a8035006f 0x4e00780170026 0x2c3fe80c70029 0x1ddc16b828a802b))))) (q (q (q (q (w 0x6ec431889f1a06 0x34409800b0ffa 0xbc1a887170d2e 0x5e009885f002a) (w 0x127430e85b304a9 0x5f439f80d50aea 0xda44d883cf0a96 0x20dc006881310b6)) (q (w 0x1b941a88697001e 0x217400587fd071e 0xbc00b80c7006e 0x4c3fe885f002a) (w 0x402009c00f0016 0x1f411a85e50c8e 0x4c69585f71016 0x201c00687f5001e))) (q (q (w 0x138424a40158016 0x189c035849d11e6 0x54078880f0206 0x144200bc00f001a) (w 0x1ac479800d0222 0x5c11a8a250a36 0x5407880130066 0x203c5058626802f)) (q (w 0x5c017800f001a 0x5c5968012802f 0x23a45ce8780802f 0x207412288f30222) (w 0xd4434b8887001a 0x3c400b80310026 0xe8c28d4035802a 0xde078806b196a)))) (q (q (q (w 0x2bf401b85f311e5 0x3440e8015006a 0x4c00b80330062 0xae41678022806b) (w 0x1e84142841d09d6 0x1aa41438e0f11d2 0x3fc4f18401170a 0x141c01a802f0bf2)) (q (w 0x5444383510da6 0x3440e886b0f9e 0x5c00788410062 0x13ac1158c3a8047) (w 0x23a43d08405083a 0x4441d08719077e 0xe6424c849d04ce 0xb4479869703da))) (q (q (w 0x82412283510f02 0x2104006881d0026 0xc4078873f001e 0x8e00a8023002e) (w 0x1ac65a83a30449 0x3440e85f311e6 0x5f40118afd0062 0xc400980f10e7e)) (q (w 0x822011c015002e 0x349c3af8019170a 0x1afc420803110f2 0x3c017800d1aea) (w 0x13bc2758c3a8033 0xb9c22f822b04e2 0x35420e8417036a 0x4ec47487a1050a)))))) (q (q (q (q (q (w 0x14143af80751c1e 0x207408c887f1b7a 0xd443698841001a 0x3c01780330cea) (w 0x8c00c8afd0d52 0x5c01880150026 0xf400680130c16 0x1a3c04289808027)) (q (w 0x4645a2401580f2 0x660d187f4802f 0x8e00680130016 0x231c196820b0a9d) (w 0x157c207846d0dfa 0x1d343068351072e 0x3440788191042 0x1e92016c02f001e))) (q (q (w 0x2e0c392403594ce 0x231c2af88cb1542 0x2f8c3b14037872e 0xb40708025006e) (w 0xe4017800f001a 0x33ec2ba40378046 0x39c08c86a30f72 0x98419c80d501da)) (q (w 0x3c01c802f006e 0x1a3c35440378046 0x13e018825b183a 0x207402782290341) (w 0x22ac2ba4057801a 0xf3c0be805701aa 0xe4017828110fe 0x21e400788410046)))) (q (q (q (w 0x147a01bc037110e 0x1c3c2608299178e 0x139c0d84057871e 0xd4402b86970e52) (w 0x130401c87f513ae 0xdc007800b001a 0x275c14740578026 0x1fe43c683691576)) (q (w 0x343fa811f00fa 0xe5c463800f0016 0x98a02fc0330d42 0x1ac1d7813b0d12) (w 0x103c236836d07ca 0x158414883390e9a 0x5f4068854b1282 0x183440d8b8d04d2))) (q (q (w 0x343d78815101e 0x231c35e802f001e 0xa5a030c3970e0a 0xda420887e30b9a) (w 0x4643dc86b10a22 0x3b407381050222 0x34130833901aa 0x2f8c3a84063801e)) (q (w 0xd6c02e4069801e 0x4441728a9d0a46 0x16bc1e8405d89f6 0x152c3ab87450ac2) (w 0x14a411f823b0486 0x1742888025083a 0x18c034824706d2 0x4c006805f00c2))))) (q (q (q (q (w 0xe5c38288c7005e 0xdc02b83510e52 0x4643514025801e 0x98419c80ed01ce) (w 0x90c4d2841c806f 0x206401b875b00ba 0x2c00680251006 0x1aa2012c013001e)) (q (w 0x201c01880030706 0x9601e800b004a 0x66005800d0031 0x355c1ab80030901) (w 0x4c0108024806f 0x81c2a48d828043 0x23145c2892880af 0x2e14240405f931a))) (q (q (w 0x123a030c98d118a 0x17c3a68a4d00ae 0x3440e880f1032 0x8b42f24057801e) (w 0x2e140af81630d52 0x1442031c98d118a 0x15c031834300ba 0x341cb89390d7a)) (q (w 0x84012800f0026 0x4e406a804c8043 0x24a4017860d00ea 0x1d345c282d31a8e) (w 0x2064410855f091e 0x3c006881d101e 0x15e1d1861c804b 0x1461ec800d00a1)))) (q (q (q (w 0xf545ca829d0c05 0x3d4227855d1956 0xffc6838da30202 0xc140d4406987f2) (w 0x34288824880db 0x8c01080370082 0x1e04091828480df 0x8c01b806f110e)) (q (w 0x89a011c021001a 0x1fc17480bd02a6 0x90c3a582610672 0x1e34182841d0452) (w 0x343fa8807023e 0x1be01080130016 0x1041a886970375 0x9aa03ac02100de))) (q (q (w 0xdc402c805b0672 0x3c4354831d010a 0xc4027801501da 0x8c037819d00ea) (w 0x84009800f001a 0xb62011c043002b 0xe8c021c74d149a 0x840118061009f)) (q (w 0x346ba86bf101e 0x541cb89390e06 0x16600a8b2d001e 0x383c3d081450f01) (w 0x3402b881c80b7 0x2e1402d86a880af 0x20741a8869700ae 0x1644438031001a))))))) (q (q (q (q (q (q (w 0x17a02cc023002a 0x84011804f001a 0x24e43818d750d7e 0x3c4078015072e) (w 0x1a42884021801a 0x179417f82b900a2 0x4c0108235144a 0x3c00a8059001a)) (q (w 0x207403180568027 0x3400a80230026 0x4c03080d88027 0x9406c40158016) (w 0x37b2010c0130016 0x8e441877f05ae 0xb4012c037065d 0x4c06c80150012))) (q (q (w 0x157c247402d8016 0xb5c3be87430ee6 0x1af434b8e090da2 0x3c1c4839706a2) (w 0x3400a83a30026 0x1202010c02d0042 0x11a2016cd571c1e 0x94020404f801a)) (q (w 0x34021880e804b 0x7640114043801e 0x120462f806b0426 0x1a5c021832f1aae) (w 0xd4438189390d7a 0x941d18afd072e 0x4c00580d90042 0x16a00ac00d002a)))) (q (q (q (w 0x20745c286a903f2 0x3640068031110e 0x2074501800b0026 0x5600a8013001a) (w 0x355c04b814d00f5 0x2e1406284690236 0x2c06c800d137e 0x4c00a82a50043)) (q (w 0x4c010805d002b 0x9c3b74023801e 0x540118025865e 0x3052009c013001a) (w 0x302c183869306b2 0x33e420e40158c3a 0x15f438a4023838a 0x111c10883870632))) (q (q (w 0x63a013c4c10026 0xc630e8a510456 0x2c00680410fe9 0x5cc29686ba8083) (w 0x4c2b9800b0082 0x1db425b81268087 0x343fe880b03e2 0x7ca028c0130016)) (q (w 0xce202ac01300aa 0x48402a4057822a 0x14400980a100fe 0xa2028c0130242) (w 0x1fe4405874b081a 0xa6007800b0ffa 0x34409806710c5 0xffc0aa8cb680ab))))) (q (q (q (q (w 0x3468583a1008a 0xe4017800f0026 0xd4c2a540458052 0x1a4c0ea83c90396) (w 0x21741838c0b06d2 0x20dc431885b1362 0xbc02287bf1026 0x1a5c014800d0072)) (q (w 0x1c1446383510e52 0xa6028800f072e 0x1ca400ac5070029 0x202c1a886970da6) (w 0x1eac3ff87fd0ff2 0x3c005800d0fea 0xc60f68030808b 0x20843eb88450f0a))) (q (q (w 0x2e14238405190e6 0x346ba891b00a2 0x14600783510d2e 0x67c60a84530155) (w 0x187418383230b9e 0x16541d782f50bb2 0x216c4d8885d03b2 0x1efc409883710c6)) (q (w 0x1ca438b800d10ae 0xe5c38288c706a2 0x166007838f0e1e 0x16e3ae89210f3d) (w 0x1763a889210f25 0xc1455d88d105ed 0x76402e85050e8a 0x19d41a8869700b6)))) (q (q (q (w 0x16e00780330c8a 0x34410803b0129 0x3440fd403b801e 0x9a4047881b03ce) (w 0x343d78815101e 0x1761cb8705001e 0x17e08882450275 0x44076805d00b6)) (q (w 0x14401d8471000a 0xcc48d867500b2 0xa4022800d1aea 0x1dcc2668750800b) (w 0x674036878c8023 0x484174835500ae 0x10400680a100fe 0x44a014c0130016))) (q (q (w 0x13b460584e90966 0x2c2c350823d0472 0x1034019861d025e 0x1ff43fc880b0e96) (w 0x3c00587ab0ffe 0xa0c1be82ee8077 0x14b456d834d01e2 0x3c00680290076)) (q (w 0xa600980050082 0x1a5c6ba891b0029 0x3c3fc83510e52 0x343fa87fd0052) (w 0x2c40587ab0ffe 0x204c39580e4802b 0x25140e2403b801a 0xfcc63040458cfe)))))) (q (q (q (q (q (w 0x1204032844d09a6 0x3c07885f3002e 0x1c640228e1e802f 0xec00b8d0b00aa) (w 0x5457e802d0a22 0x1d2a002c005001a 0x2c00687f50916 0x1d342068a62802b)) (q (w 0x3c006880f1042 0x11fc119875c802f 0x1cfc035817d0a36 0xb633a80f111e6) (w 0x17e420680730e85 0x355c016802f1a16 0x1b4c00881810222 0x5400783510066))) (q (q (w 0x122c3b14011802e 0xa400280170022 0x204c24587548023 0xa400680050022) (w 0x1494030807c800b 0x14009800b086a 0x120402981de8023 0x148c153852115be)) (q (w 0x560888d5715aa 0x4240f540178026 0xb442b283530d12 0x2a8c14a82f309ea) (w 0x10fc28885d90112 0x12ac2ba821d01ba 0x10401c8819005e 0x3c40788150f5e)))) (q (q (q (w 0xcc32287170ede 0x5c3c780cd0d96 0x20841a887290356 0x27c439f4029801a) (w 0xb60788209048a 0x171c0cb81e50371 0x242c104855d06a6 0x35414a83ff05a2)) (q (w 0x1342558bad1536 0xcf4016802f0c1a 0x1dbc3d780131032 0xe5c35e83510e2e) (w 0x1d34007880f00e2 0xee00688210bb2 0x5f464b80f1056d 0x11c619821704da))) (q (q (w 0x165c01d8afd0a5a 0x176427a84f305e6 0xa403880e50a22 0x19140d580170f1e) (w 0xd4401987290cea 0x3440788210e9a 0x1400c8011001e 0x13d400d85a4802f)) (q (w 0x1764044866105e6 0x1d0c01783330472 0x1de43be87670ee6 0xb5416b89450072) (w 0x71420e8023059e 0x1a5c39488c70a22 0x2c0068351072e 0x5c00885ab001e))))) (q (q (q (q (w 0x140098019006e 0x4c27d80148037 0x107416b80b8802b 0x440068511038a) (w 0x6400d8015002e 0x10245d6401b800a 0x14a41e78b2b0416 0xbc1b486f11106)) (q (w 0xb3401c887d0c7a 0x1af4463823d0472 0xe5c53381c50046 0x21143eb88730b56) (w 0x1e140088763001e 0x6401b87a5060a 0x6c00b80050026 0x5411980348047))) (q (q (w 0x5c00d87630046 0x1600280110032 0x25c0068015137d 0x46002800b01b2) (w 0x3145c28e0f0e6d 0x3646ab800d137e 0x54008800b000a 0x46005800501b2)) (q (w 0x56008804f0009 0x1124273851115ed 0x340128013001a 0xa2400a8011000a) (w 0x1600680050022 0x774000827715e1 0x275c40281d10792 0x257c48b803f043e)))) (q (q (q (w 0x12d4017851301d2 0xdb422b876d0496 0x1d2c20683a107e2 0x343fa8c070672) (w 0x3c3fc87ff0f56 0xd44369880300fa 0xe5c38286bd0016 0x10c00587fd15be)) (q (w 0x96411685b68003 0x5ac0af816302da 0x346ab83571252 0x840008003016a) (w 0x6002801308f2 0x204c3b782570e99 0xe007800d101e 0x1dcc3a18c9d0ef9))) (q (q (w 0x1b4c018876c8023 0x1fd401083510d2e 0x1ff43ff87ab001a 0x1fe4009800508f2) (w 0x56000800b001e 0x26ec66d843717a1 0x31ac02584a103fe 0x15cc52c81990276)) (q (w 0x32c4104873f021e 0x355c00980fb01e2 0x129c2ba4017801e 0x663dc87690d46) (w 0xc34b89e10ea1 0xbc00783510da6 0x6e265858c8007 0x1c4206824b0021)))))))) (q (q (q (q (q (w 0x6470780030036 0xe5c35e83510da6 0x122001c02f001e 0x15d470784cb00e2) (w 0x204c41b885b0f82 0x3410480d50006 0x5c017800f1aae 0x383c29682228007)) (q (w 0x3400b8003003e 0x1400984790042 0x400780151aae 0x2bf4076805e8007) (w 0x400a8d570006 0x741b382ca8003 0x173c2a585950362 0x4244eb88050a9a))) (q (q (w 0x157418f81d108b2 0x1c3c30286090bae 0x1a5c39488c70e0a 0xe5c1c782290572) (w 0x200c20e81c506a2 0x1f43c68043060a 0x1eac3ff80d90ff2 0x3c005800d0fea)) (q (w 0x4615c80d68007 0x3c3c9800d06ca 0x284090825c802b 0x3c13d80bf07fe) (w 0x54017850d0026 0xc28680210072 0x154200ac0050002 0xae415f817d1362)))) (q (q (q (w 0x10740e288c70452 0xbc1828369072e 0x204c41b879710b6 0x3c00680210072) (w 0x5400280010006 0x1407e8012802b 0x2a4c1294015802a 0x6741028009000e)) (q (w 0xc05a80150086 0x40028013001e 0xc1400881c48007 0x36400280010f1a) (w 0x1e005800d0fea 0x1d2c003824d0ff9 0x1e34182841d0466 0x343fa80d900fa))) (q (q (w 0xc00080130016 0xb1c14982c8800f 0x2600987ad0c0a 0x3c008c0eb0059) (w 0x16fc395838c802b 0x54306854b0aba 0x9a440d85910b2e 0x344098819008e)) (q (w 0xe5c38288c70026 0x440034015801e 0x2d6a008c00f0006 0x1e4a00bc85b1362) (w 0x216a00cc83715c6 0x15d43be802b031e 0xad415880d504da 0xda410c401b8572))))) (q (q (q (q (w 0x2b8c00b401d8f3a 0x91c00d817d003a 0xae4004849d0032 0x10740e2822f0456) (w 0x34008802f0a22 0xe5c46383510da6 0x54007838f0e1e 0x140008003000e)) (q (w 0x3c40138ab88023 0x394a00ac007000a 0x152c5d682130b2e 0x206c526860d0c5a) (w 0x203c40c804704d2 0xcc33a8013001a 0x3c1cb88c70d7a 0x127420f4017805e))) (q (q (w 0x1d44004836900b6 0x71411982b90eb6 0xbc00b8511083a 0x400682a5002a) (w 0x3343658011000e 0x1e0078003000a 0x1c004c0fd0041 0x632003c013000a)) (q (w 0xae42eb82eb0386 0x1e341828ac3164a 0x2c00687f500fa 0x992005c0130ae6) (w 0x3c433a88f30c26 0xcc0be8d0905be 0x14b45258be50a06 0x2bf42b98003001e)))) (w 0x2c0098007000a 0x240028001000e 0x1e8013000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h95 h97 h109 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1119 82),Z2013,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z335 79),(R (R Z4159 u117 117) u121 121),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1290 18),(R Z2191 u59 59),Z3575⟩,⟨Z588,(R u29 Z1501 29),Z2368,Z3828⟩,⟨Z924,(R Z1793 u97 97),Z2692,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),Z2042,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z389,Z1343,Z2226,Z3619⟩,⟨Z694,(R (R Z1551 u93 93) u126 126),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3863⟩,⟨Z963,(R u98 Z1837 98),(R u62 Z2767 62),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4110,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1201,Z2080,Z3333⟩,⟨(R u65 Z447 65),Z1399,Z2255,Z3697⟩,⟨Z790,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z4000⟩⟩,⟨⟨⟨Z275,(R Z4138 u121 121),Z275,Z275⟩,Z1229,(R u98 Z2151 98),Z3498⟩,⟨Z528,Z1425,(R u125 (R u109 Z2321 109) 125),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,(R Z3915 u121 121)⟩,⟨(R (R Z1071 u93 93) u117 117),Z1965,(R u62 Z2977 62),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4047 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1130,Z2018,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z342,(R Z4165 u121 121),Z342,Z342⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3582⟩,⟨(R u29 Z626 29),(R u29 Z1506 29),(R u63 Z2399 63),Z3832⟩,⟨Z936,Z1799,Z2699,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2047,(R u63 Z3269 63)⟩,⟨(R Z404 u80 80),(R (R Z1364 u31 31) u59 59),Z2231,Z3635⟩,⟨(R Z720 u80 80),Z1620,Z2499,Z3873⟩,⟨Z969,(R u98 Z1841 98),(R (R Z2804 u117 117) u126 126),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,Z2094,Z3392⟩,⟨Z455,Z1403,Z2270,Z3719⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2604,Z3900⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z2920,Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4144 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1233,(R u98 Z2158 98),Z3521⟩,⟨(R u79 Z551 79),Z1438,(R u62 Z2341 62),Z3791⟩,⟨(R u82 Z901 82),Z1763,Z2664,(R Z3921 u76 76)⟩,⟨(R u18 Z1081 18),(R Z1983 u55 55),(R (R Z3013 u121 121) u126 126),Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2026,(R u62 Z3196 62)⟩,⟨(R u79 Z346 79),(R u82 Z1319 82),Z2211,Z3594⟩,⟨(R u109 (R u79 Z648 79) 109),(R u62 (R u29 Z1510 29) 62),Z2450,Z3848⟩,⟨Z941,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3947⟩⟩,⟨⟨⟨Z146,(R Z4097 u121 121),Z146,Z146⟩,Z1189,Z2055,(R u63 Z3273 63)⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2239,Z3654⟩,⟨(R u79 Z761 79),(R Z1628 u31 31),Z2541,Z3878⟩,⟨(R u18 Z973 18),Z1868,Z2875,Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1216,Z2117,Z3451⟩,⟨Z492,Z1410,(R Z2274 u76 76),Z3757⟩,⟨(R Z798 u15 15),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨Z1023,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨Z310,(R Z4148 u121 121),Z310,Z310⟩,(R u29 Z1242 29),Z2166,Z3540⟩,⟨(R u79 Z557 79),(R u29 Z1453 29),(R u62 Z2345 62),Z3800⟩,⟨(R u82 Z907 82),Z1777,Z2673,(R Z3926 u76 76)⟩,⟨(R u18 Z1094 18),Z1991,Z3086,(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1156,Z2030,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z377,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3615⟩,⟨(R u109 (R u79 Z659 79) 109),(R u62 Z1519 62),Z2459,Z3859⟩,⟨Z952,(R u98 Z1827 98),(R u62 Z2755 62),Z3953⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4106,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1196,Z2060,Z3325⟩,⟨(R u65 Z437 65),Z1394,Z2243,Z3680⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1643,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨(R u18 Z985 18),(R u109 Z1887 109),(R Z2883 u55 55),Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1223,(R u34 Z2131 34),Z3489⟩,⟨Z516,Z1414,(R u125 (R u109 Z2310 109) 125),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R u29 Z1038 29),(R u98 Z1949 98),(R u62 Z2966 62),Z4014⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4154,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1259,Z2177,Z3561⟩,⟨Z571,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u109 Z2357 109),Z3813⟩,⟨(R u82 Z914 82),Z1789,Z2681,(R Z3932 u76 76)⟩,⟨(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R Z3093 u59 59),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2014,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z336,(R Z4160 u117 117),Z336,Z336⟩,(R u18 Z1293 18),Z2192,Z3577⟩,⟨Z590,(R u29 Z1502 29),Z2370,Z3829⟩,⟨Z926,(R Z1794 u97 97),Z2695,(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4079,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2043,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R Z400 u80 80),Z1344,Z2228,Z3620⟩,⟨Z717,Z1606,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3864⟩,⟨Z964,(R u98 Z1838 98),(R u62 Z2768 62),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4111 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1202,(R Z2086 u45 45),Z3335⟩,⟨(R u65 Z449 65),Z1400,Z2257,Z3703⟩,⟨Z791,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2594,(R Z3895 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z4002⟩⟩,⟨⟨⟨Z281,Z4139,Z281,Z281⟩,Z1230,(R u98 Z2152 98),Z3503⟩,⟨Z532,Z1427,(R u125 (R u109 Z2322 109) 125),Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2654,Z3916⟩,⟨(R (R Z1074 u93 93) u117 117),Z1969,(R u62 Z2978 62),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,Z2019,(R u62 Z3188 62)⟩,⟨(R u79 Z343 79),(R u18 Z1306 18),Z2198,Z3589⟩,⟨(R (R Z640 u15 15) u45 45),(R u62 (R u29 Z1507 29) 62),(R (R Z2404 u15 15) u45 45),Z3833⟩,⟨Z937,(R u34 Z1801 34),Z2707,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,Z2051,(R u63 Z3270 63)⟩,⟨(R Z405 u80 80),(R (R Z1366 u31 31) u59 59),Z2233,Z3637⟩,⟨(R Z721 u80 80),Z1623,Z2511,Z3874⟩,⟨Z970,Z1850,Z2859,Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,(R u109 Z2097 109),Z3422⟩,⟨Z471,Z1404,(R Z2271 u76 76),Z3722⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z2921,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,Z1234,(R u98 Z2160 98),Z3536⟩,⟨Z554,(R Z1441 u76 76),Z2342,Z3792⟩,⟨(R u82 Z902 82),Z1764,Z2665,(R Z3922 u76 76)⟩,⟨(R u18 Z1083 18),(R Z1984 u55 55),(R (R Z3016 u121 121) u126 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),Z2027,(R u62 Z3197 62)⟩,⟨Z349,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3596⟩,⟨(R u109 Z651 109),(R u62 Z1513 62),Z2453,Z3849⟩,⟨Z948,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3949⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,Z1190,Z2056,(R u63 Z3274 63)⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),Z2240,Z3661⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1629 u31 31),(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨(R u18 Z974 18),(R Z1874 u45 45),Z2878,Z3989⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4121 u121 121),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1217,(R u34 Z2122 34),Z3471⟩,⟨(R (R Z509 u66 66) u76 76),Z1411,(R Z2275 u76 76),Z3758⟩,⟨(R Z801 u15 15),(R u34 (R Z1729 u2 2) 34),Z2630,Z3907⟩,⟨(R u29 Z1025 29),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z316,Z4149,Z316,Z316⟩,(R u29 Z1247 29),Z2170,Z3542⟩,⟨Z558,(R u29 Z1455 29),(R u62 Z2348 62),Z3801⟩,⟨(R u82 Z909 82),Z1778,Z2678,(R Z3928 u76 76)⟩,⟨(R u82 Z1103 82),Z1997,Z3087,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4074 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1158,Z2031,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z378,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z671,(R u62 Z1520 62),Z2460,Z3860⟩,⟨Z960,(R u98 Z1828 98),Z2756,Z3954⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4107,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1197,Z2063,Z3327⟩,⟨(R u65 Z440 65),Z1395,Z2250,Z3683⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1653 u80 80) u95 95),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨Z995,(R u109 Z1893 109),(R Z2884 u55 55),Z3995⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1225,(R u34 Z2134 34),Z3491⟩,⟨Z520,Z1420,(R u109 Z2311 109),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u29 Z1043 29),Z1958,Z2969,Z4017⟩⟩,⟨⟨⟨Z332,(R Z4155 u121 121),Z332,Z332⟩,Z1264,Z2179,Z3564⟩,⟨Z572,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u109 Z2359 109),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,Z2682,(R Z3933 u76 76)⟩,⟨(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R Z3094 u59 59),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4045 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2016,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),(R Z4162 u121 121),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1297 18),(R Z2193 u59 59),Z3578⟩,⟨Z618,(R u29 Z1503 29),(R u63 Z2388 63),Z3830⟩,⟨Z934,(R Z1795 u97 97),Z2696,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2045,(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z401 u80 80),Z1349,Z2229,Z3632⟩,⟨(R Z718 u80 80),Z1617,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866⟩,⟨Z966,(R u98 Z1839 98),Z2776,Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,(R Z2089 u45 45),Z3339⟩,⟨(R u65 Z450 65),Z1401,Z2261,Z3706⟩,⟨Z792,(R (R Z1658 u80 80) u128 128),Z2597,Z3896⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),Z4004⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1231,(R u98 Z2154 98),Z3506⟩,⟨(R Z534 u15 15),Z1429,(R (R u109 Z2324 109) u111 111),Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,Z2655,(R Z3918 u76 76)⟩,⟨Z1076,(R Z1979 u55 55),Z2989,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,Z2020,(R u62 Z3194 62)⟩,⟨(R u79 Z344 79),Z1311,Z2200,Z3591⟩,⟨(R u79 Z645 79),(R u29 Z1508 29),Z2435,Z3835⟩,⟨Z938,(R u34 Z1802 34),Z2719,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4093 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,Z2052,(R u63 Z3271 63)⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),Z2235,Z3639⟩,⟨Z722,Z1626,Z2512,Z3875⟩,⟨(R u18 Z971 18),Z1852,Z2871,Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,(R u109 Z2103 109),Z3437⟩,⟨Z472,Z1406,(R Z2272 u76 76),Z3724⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2922,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z303,Z4146,Z303,Z303⟩,Z1235,(R u98 Z2161 98),Z3538⟩,⟨(R u79 Z555 79),(R Z1444 u76 76),(R u62 Z2343 62),Z3794⟩,⟨(R u82 Z903 82),Z1765,Z2670,(R Z3923 u76 76)⟩,⟨(R u18 Z1087 18),Z1985,Z3071,(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4071,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z353,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨(R u109 Z653 109),(R u62 Z1515 62),Z2456,Z3854⟩,⟨Z950,Z1824,(R (R Z2726 u55 55) u61 61),Z3950⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1191,Z2057,Z3317⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),Z2241,Z3665⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1630 u31 31),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨(R u18 Z981 18),(R Z1877 u45 45),(R Z2880 u55 55),Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,(R u34 Z2125 34),Z3473⟩,⟨Z512,Z1412,(R u125 (R u109 Z2308 109) 125),Z3762⟩,⟨Z830,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3909⟩,⟨(R u29 Z1032 29),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4150,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u29 Z1248 29),Z2171,Z3543⟩,⟨(R Z562 u76 76),(R u29 Z1464 29),(R u62 Z2349 62),Z3803⟩,⟨(R u82 Z910 82),Z1779,Z2679,(R Z3929 u76 76)⟩,⟨(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z3091,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,Z2039,(R u63 Z3235 63)⟩,⟨Z382,(R u82 Z1334 82),Z2223,Z3617⟩,⟨Z674,Z1538,Z2472,Z3861⟩,⟨Z961,(R u98 Z1829 98),(R u62 Z2761 62),Z3955⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4108,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1199,Z2064,Z3328⟩,⟨(R u65 Z443 65),Z1397,Z2252,Z3684⟩,⟨Z788,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u82 Z997 82),(R (R Z1901 u97 97) u117 117),Z2904,Z3996⟩⟩,⟨⟨⟨Z249,(R Z4136 u117 117),Z249,Z249⟩,Z1226,(R u98 Z2145 98),Z3495⟩,⟨Z521,Z1421,(R u125 (R u109 Z2312 109) 125),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2647,(R Z3913 u117 117)⟩,⟨Z1046,Z1959,(R u62 Z2971 62),Z4019⟩⟩,⟨⟨⟨Z333,Z4156,Z333,Z333⟩,(R (R Z1286 u93 93) u121 121),Z2181,Z3572⟩,⟨Z574,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u109 Z2362 109),Z3826⟩,⟨Z917,Z1791,Z2690,(R Z3934 u76 76)⟩,⟨(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R Z3096 u59 59),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2017,(R Z3121 u123 123)⟩,⟨⟨(R u79 Z341 79),Z4163,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3579⟩,⟨(R u29 Z624 29),(R u62 (R u29 Z1504 29) 62),(R u63 Z2390 63),Z3831⟩,⟨Z935,(R Z1796 u97 97),Z2697,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z403 u80 80),(R (R Z1363 u31 31) u59 59),Z2230,Z3633⟩,⟨(R Z719 u80 80),Z1618,Z2488,Z3868⟩,⟨Z967,(R u98 Z1840 98),Z2795,Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,(R u109 Z2091 109),Z3341⟩,⟨(R u65 Z452 65),Z1402,Z2266,Z3716⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),Z2598,Z3899⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R Z2911 u128 128),Z4005⟩⟩,⟨⟨⟨Z288,(R Z4143 u117 117),Z288,Z288⟩,Z1232,(R u98 Z2157 98),Z3515⟩,⟨(R u79 Z550 79),Z1433,Z2329,Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2656,(R Z3920 u76 76)⟩,⟨(R u18 Z1077 18),(R Z1982 u55 55),Z3007,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4067,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1150 u31 31),Z2021,(R u62 Z3195 62)⟩,⟨Z345,(R u82 Z1316 82),Z2205,Z3593⟩,⟨(R u79 Z646 79),(R u62 (R u29 Z1509 29) 62),Z2446,Z3837⟩,⟨Z940,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3946⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,Z1187,Z2054,(R u63 Z3272 63)⟩,⟨(R u1 Z421 1),Z1375,Z2236,Z3641⟩,⟨(R Z723 u80 80),(R Z1627 u31 31),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3876⟩,⟨(R u18 Z972 18),Z1855,Z2872,Z3987⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4119 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1215,(R (R Z2114 u97 97) u121 121),Z3447⟩,⟨Z491,Z1407,(R Z2273 u76 76),Z3756⟩,⟨Z797,(R u34 Z1714 34),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z1021,(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨Z307,(R Z4147 u121 121),Z307,Z307⟩,(R u29 Z1236 29),(R u98 Z2163 98),Z3539⟩,⟨(R u79 Z556 79),(R Z1446 u76 76),Z2344,Z3799⟩,⟨(R u82 Z906 82),Z1766,Z2671,(R Z3925 u76 76)⟩,⟨(R u18 Z1089 18),Z1988,Z3085,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4072,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2029,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z362,(R u82 Z1329 82),(R Z2220 u123 123),Z3614⟩,⟨(R u109 (R u79 Z657 79) 109),(R u62 Z1516 62),Z2458,Z3858⟩,⟨Z951,(R u98 Z1826 98),Z2753,Z3952⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4105,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1192,Z2059,Z3318⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),Z2242,Z3670⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1631 u31 31),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u18 Z983 18),(R u109 Z1880 109),(R Z2881 u55 55),Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,(R u34 Z2128 34),Z3488⟩,⟨Z515,Z1413,(R u109 Z2309 109),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R u29 Z1037 29),(R u98 Z1948 98),Z2965,Z4013⟩⟩,⟨⟨⟨Z329,(R Z4153 u117 117),Z329,Z329⟩,(R u29 Z1254 29),Z2175,Z3553⟩,⟨Z568,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u109 Z2356 109),Z3806⟩,⟨(R u82 Z912 82),Z1780,Z2680,(R Z3931 u76 76)⟩,⟨(R u82 Z1108 82),(R Z2006 u111 111),(R Z3092 u59 59),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4076 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z383,Z1341,Z2224,Z3618⟩,⟨Z692,Z1540,(R (R Z2482 u111 111) u128 128),Z3862⟩,⟨Z962,(R u98 Z1836 98),(R u62 Z2762 62),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4109 u117 117),Z194,Z194⟩,Z1200,Z2067,Z3331⟩,⟨(R u65 Z446 65),Z1398,Z2254,Z3686⟩,⟨Z789,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2906 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,Z1228,(R u98 Z2148 98),Z3496⟩,⟨Z522,Z1424,(R u125 (R u109 Z2319 109) 125),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2652,Z3914⟩,⟨Z1052,Z1960,(R u62 Z2972 62),Z4020⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4158 u117 117),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2183,Z3574⟩,⟨Z575,Z1500,(R u109 Z2364 109),Z3827⟩,⟨Z922,Z1792,Z2691,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z1115 82),Z2011,Z3117,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
