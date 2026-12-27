import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12953526425) (lf 4501501008774590709802) (lf 16107044954)) (node (lf 10134659219) (lf 5973352521) (lf 7986896983) (lf 10134659219)) (node (lf 990895282651873420) (lf 132506252353681) (lf 95667175669776) (lf 990895282651873420)) (node (lf 495421800352890894) (lf 549489738181656602) (lf 105565330604086) (lf 495421800352890894))) (node (node (lf 13356032135) (lf 103366643761306) (lf 7584211051) (lf 136355548954736)) (node (lf 5838675991) (lf 129206509478091) (lf 136904768684216) (lf 5838675991)) (node (lf 4362280977) (lf 16443449557) (lf 100065759117336) (lf 4362280977)) (node (lf 16174686383) (lf 1843407) (lf 123157785346106) (lf 16174686383))) (node (node (lf 13624369291) (lf 12953551032) (lf 132507057660081) (lf 13624369291)) (node (lf 119307280507017) (lf 1695823) (lf 1056891) (lf 119307280507017)) (node (lf 127005875364007) (lf 14430134423) (lf 102265050841116) (lf 127005875364007)) (node (lf 133603213598867) (lf 133056343859394) (lf 136352327729216) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 1745101) (lf 133605898215603) (lf 113809185431687)) (node (lf 102814874558611) (lf 53331750412305) (lf 3211577) (lf 102814874558611)) (node (lf 32438747488267) (lf 136904298930391) (lf 100067235512366) (lf 32438747488267)) (node (lf 101167352135846) (lf 66528037642313) (lf 126457662455886) (lf 101167352135846)))) (node (node (node (lf 1204363) (lf 1116998273120780440) (lf 129207851638955) (lf 128657893703776)) (node (lf 12013723795) (lf 13490512009) (lf 7986667575) (lf 12013723795)) (node (lf 237585) (lf 50033618231379) (lf 13087408144) (lf 237585)) (node (lf 792729753094504590) (lf 53332555817045) (lf 12214550582) (lf 792729753094504590))) (node (node (lf 10268844169) (lf 35738222026797) (lf 7449960551) (lf 10268844169)) (node (lf 100615582834835) (lf 1053955576127045770) (lf 8255332411) (lf 100615582834835)) (node (lf 811043) (lf 9003002018649834406036) (lf 113259898847256) (lf 811043)) (node (lf 12953460881) (lf 6510321753) (lf 133053390143546) (lf 12953460881))) (node (node (lf 112710479126669) (lf 680003) (lf 132506990543024) (lf 112710479126669)) (node (lf 119309428007049) (lf 495439944778072078) (lf 1007727) (lf 119309428007049)) (node (lf 1515687) (lf 66526426882133) (lf 117658213859356) (lf 1515687)) (node (lf 133053390676114) (lf 4353927054535982596166) (lf 14362894422) (lf 133053390676114))) (node (node (lf 783705509597364358) (lf 98531217821732469624815622) (lf 133605831098546) (lf 783705509597364358)) (node (lf 102265051635850) (lf 132505178595533) (lf 3293509) (lf 102265051635850)) (node (lf 129204361715851) (lf 136903762043033) (lf 13087653934) (lf 129204361715851)) (node (lf 1515577) (lf 136904835915977) (lf 136353267253326) (lf 1515577)))) (node (node (node (lf 4764852231) (lf 549472143847866394) (lf 1062978719843958954) (lf 128658296356966)) (node (lf 14161436819) (lf 14564270217) (lf 4722911483303528431672) (lf 14161436819)) (node (lf 532505) (lf 133605092925651) (lf 123154966773776) (lf 532505)) (node (lf 96218677297294) (lf 123709890928797) (lf 131953610063926) (lf 96218677297294))) (node (node (lf 900803498022609030) (lf 12953559227) (lf 7449927727) (lf 900803498022609030)) (node (lf 118209782161559) (lf 15906480331) (lf 16443613405) (lf 118209782161559)) (node (lf 56628540203047) (lf 531473140380483606) (lf 126454038577176) (lf 56628540203047)) (node (lf 1080969475564880016) (lf 15101272273) (lf 117660629778496) (lf 1080969475564880016))) (node (node (lf 3154255887) (lf 1728707) (lf 67627683438643) (lf 3154255887)) (node (lf 7969822186296669536392) (lf 14027448519) (lf 8658034785) (lf 7969822186296669536392)) (node (lf 1450121) (lf 66526426882073) (lf 126454307012636) (lf 1450121)) (node (lf 31339772796951) (lf 127008828350631) (lf 15705071722) (lf 31339772796951))) (node (node (lf 114908697043081) (lf 127007486173319) (lf 16443662549) (lf 114908697043081)) (node (lf 86322065875085) (lf 123709085573265) (lf 3318163) (lf 86322065875085)) (node (lf 128654538793098) (lf 136904298930377) (lf 123156980039726) (lf 128654538793098)) (node (lf 66524816023577) (lf 16712081641) (lf 126458199326806) (lf 66524816023577)))) (node (node (node (lf 11208351879) (lf 102816351084699) (lf 132507057873101) (lf 131957099724906)) (node (lf 116558434312338) (lf 50033081294923) (lf 136904835801273) (lf 116558434312338)) (node (lf 794689) (lf 14564368595) (lf 133050571571216) (lf 794689)) (node (lf 62125695688721) (lf 14832803997) (lf 13087752250) (lf 62125695688721))) (node (node (lf 10403045515) (lf 1581121) (lf 4722875450107926216752) (lf 10403045515)) (node (lf 963853893275631750) (lf 15906611405) (lf 16376496348) (lf 963853893275631750)) (node (lf 12282290311) (lf 119311441748167) (lf 136349643374616) (lf 12282290311)) (node (lf 63225878470707) (lf 106993846205060452603936802) (lf 126456722931776) (lf 63225878470707))) (node (node (lf 5301985295) (lf 1679555) (lf 4501537041969656250418) (lf 5301985295)) (node (lf 3959660571) (lf 1712209) (lf 8657838145) (lf 3959660571)) (node (lf 1908873) (lf 123709622509781) (lf 136349911810076) (lf 1908873)) (node (lf 531455546046595094) (lf 127558852591782) (lf 117661569302606) (lf 531455546046595094))) (node (node (lf 936845489248256140) (lf 8486466154191170060422) (lf 8121147495) (lf 936845489248256140)) (node (lf 121508719730837) (lf 132505178579089) (lf 3187075) (lf 121508719730837)) (node (lf 61026184060967) (lf 8265118743802991411352) (lf 131953073193006) (lf 61026184060967)) (node (lf 136902151184567) (lf 61030076604459) (lf 136353804124246) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 16711688377) (lf 130307900334283) (lf 16241279066)) (node (lf 10403094675) (lf 14027399367) (lf 7986896951) (lf 10403094675)) (node (lf 990895282651824268) (lf 8265082710607389065360) (lf 100065222246416) (lf 990895282651824268)) (node (lf 97318524510375) (lf 549489738181591066) (lf 13087719478) (lf 97318524510375))) (node (node (lf 7305658333200028598407) (lf 102816283967642) (lf 7584211047) (lf 136355683172466)) (node (lf 47832447000599) (lf 129206375243915) (lf 1121530463204868280) (lf 47832447000599)) (node (lf 6509764625) (lf 16443482325) (lf 102264782405656) (lf 6509764625)) (node (lf 106114751783057) (lf 1761487) (lf 126456320278586) (lf 106114751783057))) (node (node (lf 13624500363) (lf 12953551024) (lf 132506789224625) (lf 13624500363)) (node (lf 119309428007063) (lf 61028331806795) (lf 1056887) (lf 119309428007063)) (node (lf 127005338427527) (lf 14430036119) (lf 105563585773596) (lf 127005338427527)) (node (lf 102266796662930) (lf 133056612294850) (lf 13825065027) (lf 102266796662930))) (node (node (lf 113811198713999) (lf 116561924391106) (lf 134156727894226) (lf 113811198713999)) (node (lf 102814874558603) (lf 62127843434513) (lf 3178821) (lf 102814874558603)) (node (lf 58827831894059) (lf 123709622509721) (lf 102266258800686) (lf 58827831894059)) (node (lf 101167352135830) (lf 136905372803303) (lf 128656685744206) (lf 101167352135830)))) (node (node (node (lf 1597579) (lf 1531963) (lf 129758144512202) (lf 131956428636256)) (node (lf 14161207443) (lf 14564335817) (lf 66528440295513) (lf 14161207443)) (node (lf 532509) (lf 63228026216531) (lf 113259361976336) (lf 532509)) (node (lf 96768768688294) (lf 53332555817037) (lf 123157516910646) (lf 96768768688294))) (node (node (lf 110511187435657) (lf 35738222026781) (lf 7449960527) (lf 110511187435657)) (node (lf 118207768879251) (lf 1679437) (lf 8255266907) (lf 118207768879251)) (node (lf 1315106070263595042) (lf 1761367) (lf 117657945423896) (lf 1315106070263595042)) (node (lf 16174817457) (lf 576514084792107088) (lf 136351925076026) (lf 16174817457))) (node (node (lf 112159850864778) (lf 811075) (lf 132506722107568) (lf 112159850864778)) (node (lf 828746454143238280) (lf 495439944778039310) (lf 974959) (lf 828746454143238280)) (node (lf 1368201) (lf 66526963769431) (lf 10469720092) (lf 1368201)) (node (lf 3825639475) (lf 4353927054535982596134) (lf 1597530) (lf 3825639475))) (node (node (lf 927820697673220230) (lf 113812943986823) (lf 2007157) (lf 927820697673220230)) (node (lf 102264984453258) (lf 114912858316945) (lf 3211591) (lf 102264984453258)) (node (lf 129205167022219) (lf 136904298930389) (lf 113261375242286) (lf 129205167022219)) (node (lf 35737953558553) (lf 16712016103) (lf 14362034262) (lf 35737953558553)))) (node (node (node (lf 10134560903) (lf 549472143847800858) (lf 129207784521898) (lf 131956831289446)) (node (lf 7748434236364146507923) (lf 15638012041) (lf 4722911483302723125304) (lf 7748434236364146507923)) (node (lf 794649) (lf 133605092909203) (lf 126453501706256) (lf 794649)) (node (lf 1450033) (lf 15101305037) (lf 133053121708086) (lf 1450033))) (node (node (lf 9597722763) (lf 12685107357) (lf 7449731119) (lf 9597722763)) (node (lf 118209782145171) (lf 13758980237) (lf 16443613373) (lf 118209782145171)) (node (lf 12282355879) (lf 531473140380385302) (lf 128653061865496) (lf 12282355879)) (node (lf 1466419) (lf 123709823844560) (lf 12885639232) (lf 1466419))) (node (node (lf 5301739535) (lf 1859779) (lf 4501537042520553046098) (lf 5301739535)) (node (lf 972878684850667656) (lf 13893197967) (lf 8658034753) (lf 972878684850667656)) (node (lf 1908913) (lf 66526963769429) (lf 128653330300956) (lf 1908913)) (node (lf 65424633258023) (lf 127558852821190) (lf 16107724912) (lf 65424633258023))) (node (node (lf 114910844559497) (lf 127008023044231) (lf 16712114389) (lf 114910844559497)) (node (lf 121506572230805) (lf 132505178595473) (lf 3162467) (lf 121506572230805)) (node (lf 128655344099466) (lf 123709622395033) (lf 11677769774) (lf 128655344099466)) (node (lf 11511308769138242387992) (lf 16175145161) (lf 128657222615126) (lf 11511308769138242387992)))) (node (node (node (lf 13355835527) (lf 846779546229620890) (lf 15906726093) (lf 133056611369066)) (node (lf 116558702747794) (lf 58829979639883) (lf 136905574121688) (lf 116558702747794)) (node (lf 6509797401) (lf 14832804051) (lf 136349106503696) (lf 6509797401)) (node (lf 62126769446929) (lf 14832738461) (lf 113262180548666) (lf 62126769446929))) (node (node (lf 11476787339) (lf 576496490458316848) (lf 4722875450107926020144) (lf 11476787339)) (node (lf 963870385950048390) (lf 14832738445) (lf 16376496316) (lf 963870385950048390)) (node (lf 15503646887) (lf 14564384967) (lf 10469269532) (lf 15503646887)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 128655746220096) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 1745091) (lf 134706483716307) (lf 96216999387275)) (node (lf 6107144219) (lf 53331750412365) (lf 3162371) (lf 6107144219)) (node (lf 1044936280432230536) (lf 136903762043093) (lf 11677319203) (lf 1044936280432230536)) (node (lf 531454995955236886) (lf 127008761233574) (lf 13825163342) (lf 531454995955236886))) (node (node (lf 936845489248256136) (lf 8486466157489704943750) (lf 8121147479) (lf 936845489248256136)) (node (lf 121508719730829) (lf 132506252353737) (lf 3219847) (lf 121508719730829)) (node (lf 495422350444281894) (lf 9150562459341049888920) (lf 133052584837166) (lf 495422350444281894)) (node (lf 12416639129) (lf 4501501009324950700106) (lf 15033172058) (lf 12416639129))))) (node (node (node (node (lf 1204359) (lf 136902151184537) (lf 130307900334251) (lf 16643981402)) (node (lf 12013707411) (lf 14564270279) (lf 7986798679) (lf 12013707411)) (node (lf 1745010702) (lf 8855378520966094717072) (lf 102264245534736) (lf 1745010702)) (node (lf 97318524510351) (lf 549489187821797402) (lf 113261912113206) (lf 97318524510351))) (node (node (lf 84122371432583) (lf 1548349) (lf 7584211023) (lf 84122371432583)) (node (lf 5838659591) (lf 129206509461643) (lf 8255332459) (lf 5838659591)) (node (lf 6510092313) (lf 14832803989) (lf 105563317338136) (lf 6510092313)) (node (lf 132504104607919) (lf 15034138830) (lf 128655343566906) (lf 132504104607919))) (node (node (lf 86321394720907) (lf 12953518256) (lf 132506990739664) (lf 86321394720907)) (node (lf 119307280490633) (lf 43435743043599) (lf 1056879) (lf 119307280490633)) (node (lf 127005875298439) (lf 972895731106496662) (lf 13087506460) (lf 127005875298439)) (node (lf 133053390700723) (lf 827491) (lf 13826023502) (lf 133053390700723))) (node (node (lf 113811198697611) (lf 1630279) (lf 134156727894194) (lf 113811198697611)) (node (lf 85772310036618) (lf 62128917192721) (lf 3195205) (lf 85772310036618)) (node (lf 102816082649227) (lf 136903762043081) (lf 105564793733166) (lf 102816082649227)) (node (lf 101167352037526) (lf 132506789404873) (lf 131955220676686) (lf 101167352037526)))) (node (node (node (lf 1597587) (lf 32439015923739) (lf 129758144512170) (lf 133055940280416)) (node (lf 12013756563) (lf 15638077641) (lf 4722911483303528562776) (lf 12013756563)) (node (lf 794653) (lf 50033618214931) (lf 117657408552976) (lf 794653)) (node (lf 96768768688270) (lf 53332555816989) (lf 126456051843126) (lf 96768768688270))) (node (node (lf 13490069641) (lf 33539064438813) (lf 7449960495) (lf 13490069641)) (node (lf 100615582834823) (lf 14027432139) (lf 8255266875) (lf 100615582834823)) (node (lf 1368103) (lf 531473140380483654) (lf 10201284632) (lf 1368103)) (node (lf 16174686353) (lf 15101305049) (lf 13087801408) (lf 16174686353))) (node (node (lf 112160656171146) (lf 1630403) (lf 1085497268139327664) (lf 112160656171146)) (node (lf 972861642219094152) (lf 495439394686681102) (lf 70376932425838) (lf 972861642219094152)) (node (lf 1908903) (lf 53332287348761) (lf 123155772080156) (lf 1908903)) (node (lf 1499191) (lf 4353927053985891008550) (lf 15033983072) (lf 1499191))) (node (node (lf 927837190347636870) (lf 127008023060679) (lf 16712114419) (lf 927837190347636870)) (node (lf 1286173) (lf 132505178595529) (lf 3244369) (lf 1286173)) (node (lf 102266259726474) (lf 123709622493337) (lf 117659421818926) (lf 102266259726474)) (node (lf 66524816023607) (lf 15638257865) (lf 123159664394326) (lf 66524816023607)))) (node (node (node (lf 13355786375) (lf 549471593488007194) (lf 1941613) (lf 133056342933606)) (node (lf 86321931657363) (lf 8560262142083443769480) (lf 136905641238745) (lf 86321931657363)) (node (lf 532497) (lf 963886882651390098) (lf 128652524994576) (lf 532497)) (node (lf 35737416622097) (lf 123709890863261) (lf 136351656640566) (lf 35737416622097))) (node (node (lf 10403029131) (lf 12953559197) (lf 1974385) (lf 10403029131)) (node (lf 118209782145159) (lf 14832771277) (lf 16443482301) (lf 118209782145159)) (node (lf 11745419399) (lf 531472590289027094) (lf 131951596797976) (lf 11745419399)) (node (lf 32439284441139) (lf 1859683) (lf 123158187999296) (lf 32439284441139))) (node (node (lf 5301723143) (lf 11953940565911115726914) (lf 4501537042520553046066) (lf 5301723143)) (node (lf 972878684850651272) (lf 13893165199) (lf 8657969249) (lf 972878684850651272)) (node (lf 1515657) (lf 66526963769417) (lf 131951865233436) (lf 1515657)) (node (lf 531455546046693414) (lf 127558852821158) (lf 16241942642) (lf 531455546046693414))) (node (node (lf 792713258540826760) (lf 7896134315035445444742) (lf 136355885498580) (lf 792713258540826760)) (node (lf 121506572230797) (lf 132506252353741) (lf 3309923) (lf 121506572230797)) (node (lf 3288703019) (lf 136904298930329) (lf 126455514972206) (lf 3288703019)) (node (lf 12953526455) (lf 16712016073) (lf 131955757547606) (lf 12953526455)))) (node (node (node (lf 11208417415) (lf 103366643826858) (lf 16175177933) (lf 136355146301546)) (node (lf 1237015) (lf 50033081278475) (lf 136905574121656) (lf 1237015)) (node (lf 6509797393) (lf 16443416787) (lf 85772107743256) (lf 6509797393)) (node (lf 12953460911) (lf 1008927826794610844) (lf 117660227125306) (lf 12953460911))) (node (node (lf 13624270987) (lf 106115557171377) (lf 4722875450107657584688) (lf 13624270987)) (node (lf 1253401) (lf 15906480269) (lf 16376365244) (lf 1253401)) (node (lf 15503515783) (lf 14564384919) (lf 95667980976156) (lf 15503515783)) (node (lf 133603213631667) (lf 133606435250403) (lf 131954281152576) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 1679561) (lf 134706483716275) (lf 113809185431691)) (node (lf 50031738724379) (lf 53331750412361) (lf 3178789) (lf 50031738724379)) (node (lf 1400875) (lf 119311441764505) (lf 12885426211) (lf 1400875)) (node (lf 101717107957911) (lf 1908841) (lf 123159127523406) (lf 101717107957911))) (node (node (lf 936845489248239752) (lf 1646665) (lf 8121147447) (lf 936845489248239752)) (node (lf 990878240020267148) (lf 123709085524113) (lf 83572547584016) (lf 990878240020267148)) (node (lf 495422350444281870) (lf 9150593986187708924056) (lf 136351119769646) (lf 495422350444281870)) (node (lf 16711622839) (lf 4501501009324950700074) (lf 15435874394) (lf 16711622839))))) (node (node (node (node (lf 1597575) (lf 16711622809) (lf 130307900137643) (lf 126458870415456)) (node (lf 10403111059) (lf 15638012103) (lf 7986798647) (lf 10403111059)) (node (lf 237593) (lf 1728595) (lf 105562780467216) (lf 237593)) (node (lf 96218744414351) (lf 1810525) (lf 117659958689846) (lf 96218744414351))) (node (node (lf 10268778631) (lf 35738222026805) (lf 7584210991) (lf 10268778631)) (node (lf 5838921751) (lf 927853687049044106) (lf 8255332443) (lf 5838921751)) (node (lf 6510092305) (lf 16443416725) (lf 13087473688) (lf 6510092305)) (node (lf 132503030849681) (lf 1843297) (lf 131953878499386) (lf 132503030849681))) (node (node (lf 112710479093899) (lf 581699) (lf 132506990739632) (lf 112710479093899)) (node (lf 119309428007061) (lf 495439944778072134) (lf 1007735) (lf 119309428007061)) (node (lf 1450151) (lf 1777753) (lf 113260167282716) (lf 1450151)) (node (lf 133053122240658) (lf 1892455) (lf 14362001475) (lf 133053122240658))) (node (node (lf 113811198697607) (lf 56630687948871) (lf 134156727763122) (lf 113811198697607)) (node (lf 102265051635858) (lf 101553310987325458780586000) (lf 3227973) (lf 102265051635858)) (node (lf 129205167055019) (lf 119311441666201) (lf 11677491246) (lf 129205167055019)) (node (lf 100617260679318) (lf 16175145191) (lf 133054732320846) (lf 100617260679318)))) (node (node (node (lf 106662426919046) (lf 549472143847866410) (lf 129758144315562) (lf 136354475212896)) (node (lf 14161240211) (lf 15638143177) (lf 4722911483303528562744) (lf 14161240211)) (node (lf 204817) (lf 102158438002440724053245970) (lf 9664413712) (lf 204817)) (node (lf 96768768655502) (lf 15101305045) (lf 128655075131446) (lf 96768768655502))) (node (node (lf 13490135177) (lf 106115557187741) (lf 7449927759) (lf 13490135177)) (node (lf 118207768879239) (lf 14832738507) (lf 8255135803) (lf 118207768879239)) (node (lf 30239724199943) (lf 396364601467912214) (lf 123155503644696) (lf 30239724199943)) (node (lf 132504104607889) (lf 15101305041) (lf 113262583201856) (lf 132504104607889))) (node (node (lf 1171471) (lf 1663171) (lf 1990771) (lf 1171471)) (node (lf 972878684850667668) (lf 114912858300615) (lf 8658034801) (lf 972878684850667668)) (node (lf 1515697) (lf 66526426882121) (lf 10469810204) (lf 1515697)) (node (lf 31339772796967) (lf 128108608643239) (lf 15436636262) (lf 31339772796967))) (node (node (lf 1187857) (lf 118210990497927) (lf 136905641320661) (lf 1187857)) (node (lf 6241624093) (lf 114912858284177) (lf 3162451) (lf 6241624093)) (node (lf 128655344124075) (lf 136903762026649) (lf 11677679662) (lf 128655344124075)) (node (lf 66524279136281) (lf 136905372803273) (lf 14362124374) (lf 66524279136281)))) (node (node (node (lf 10134610055) (lf 103916399648939) (lf 16175177963) (lf 136354877866086)) (node (lf 117108525703317) (lf 1663051) (lf 136905641107641) (lf 117108525703317)) (node (lf 794641) (lf 1744981) (lf 131951059927056) (lf 794641)) (node (lf 62126769446959) (lf 15101304989) (lf 105565599039546) (lf 62126769446959))) (node (node (lf 11476770955) (lf 105565801365660) (lf 4722875450107926216784) (lf 11476770955)) (node (lf 819738705199775878) (lf 15906513101) (lf 15906611389) (lf 819738705199775878)) (node (lf 15503581351) (lf 14564384979) (lf 133051108442136) (lf 15503581351)) (node (lf 32439284424723) (lf 63229100089443) (lf 12885729344) (lf 32439284424723))) (node (node (lf 43433863536647) (lf 1646787) (lf 4501537042520552914994) (lf 43433863536647)) (node (lf 1269787) (lf 936862535504150670) (lf 8657969217) (lf 1269787)) (node (lf 1908921) (lf 66526963769369) (lf 133051376877596) (lf 1908921)) (node (lf 531455546046693398) (lf 1044962122311188646) (lf 16644595832) (lf 531455546046693398))) (node (node (lf 936828446616682632) (lf 8486430125394151096454) (lf 8121147507) (lf 936828446616682632)) (node (lf 121506572181645) (lf 123709085556881) (lf 3252619) (lf 121506572181645)) (node (lf 1433647) (lf 136903761928345) (lf 128654538260526) (lf 1433647)) (node (lf 106115288719513) (lf 1925227) (lf 133055269191766) (lf 106115288719513)))) (node (node (node (lf 13355901063) (lf 103366643826842) (lf 131957302051020) (lf 133057014022256)) (node (lf 3691192343) (lf 58829979607051) (lf 136905573990584) (lf 3691192343)) (node (lf 6510092317) (lf 14832836821) (lf 95667712540696) (lf 6510092317)) (node (lf 11879702673) (lf 1843415) (lf 12482986042) (lf 11879702673))) (node (node (lf 11476885643) (lf 106115490054320) (lf 132507057856689) (lf 11476885643)) (node (lf 119307280507029) (lf 8707854109071898132620) (lf 15839494332) (lf 119307280507029)) (node (lf 100617059360903) (lf 14430134471) (lf 100066027552796) (lf 100617059360903)) (node (lf 133602945163411) (lf 128658297348290) (lf 133053792796736) (lf 133602945163411))) (node (node (lf 96216999387271) (lf 1745097) (lf 134706483585203) (lf 96216999387271)) (node (lf 6107389979) (lf 62128917192783) (lf 3195173) (lf 6107389979)) (node (lf 32438747504683) (lf 123709622509769) (lf 14362001443) (lf 32438747504683)) (node (lf 100617327796375) (lf 66528037642343) (lf 13825253454) (lf 100617327796375))) (node (node (lf 5570256915) (lf 5436416071) (lf 7986896999) (lf 5570256915)) (node (lf 990895282651873428) (lf 132505178546321) (lf 85771570872336) (lf 990895282651873428)) (node (lf 495422350444249102) (lf 549489738181656650) (lf 102266795671606) (lf 495422350444249102)) (node (lf 136901614297241) (lf 4501501009324950503466) (lf 15704342618) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18960cc819b0ac9 0x189428081970a0d 0xb7c21282c68c4b 0x108c21285e08c4f) (w 0x18ae14582628c53 0x10f2316c4790791 0x109c2ba46258c4a 0x10c42bc462f8c26)) (q (w 0x5f2317c62f0846 0x4c41e6463180a2 0x18ce01d8068879b 0xf4a31ac28b06f9) (w 0xd9c1314637877a 0x18e60cd843c86cf 0x78a31dc4af0999 0x18fe0f3863d8292))) (q (q (w 0x190623c84230999 0xf2a321c1ed03a9 0x94c2054645825a 0xbbc1314647849e) (w 0x59c0c8464985d6 0x1936098817a8c97 0x167a327c0a903c5 0x17c2328c4ab095a)) (q (w 0x184a329c47908f6 0x17e232ac4210852 0x194e3298617090a 0x195e2be847b0ad9) (w 0x196623d84890b29 0x19642fc847d0b0d 0x11e423e858c8cb7 0x165424386168cbb)))) (q (q (q (w 0xf7c312465d8cba 0x197e0b1817c8c4b 0x198608c81150a21 0x124a331c1c1001d) (w 0x105c222466587be 0x139e27b84e68ccf 0x119a27bc3690941 0x8cc2cb466988da)) (q (w 0xfbc24d466b846a 0x19be2e4800e8cdb 0x1682338c1ab0489 0x172c00746738466) (w 0x167c07080e30ceb 0x19e62d6800e8cef 0x3a33dc5cd001d 0xe3c131467d8b32))) (q (q (w 0xd9a340c3930cff 0xe842ed436786ba 0x1a161d085d88d07 0x39e074800901cd) (w 0x3a62f4847d0b09 0x1a1e2d884890b01 0x17e2344c583001d 0x1a2e2d8858703da)) (q (w 0x183a346c14103cd 0x1a3e2c585b503da 0x4ac27084fb09bd 0x17b423d860e89bf) (w 0xd8c1ba865a89c3 0x1a4e01c81908d23 0x87234ac46d093d 0x62a34bc21f007e))))) (q (q (q (q (w 0x1074222469982ce 0x1a760b3840e8d37 0x1a7e2e084770b7d 0x1a862c0847d0b81) (w 0x1a8e2c5847d0c1d 0x1a962d884810b7d 0x1192353c1a5047d 0xef420646a988da)) (q (w 0x1ab6236849a8d57 0x1abe26784d70b81 0x1ac62fa83e30be1 0x1ace26784d50c1d) (w 0x170235ac41d0891 0x183a35bc5b509a2 0x1ade35b84d909a6 0x1ae609b83e707b1))) (q (q (w 0x1aee2c584d10b29 0x1af62ba83e30af1 0xdd435fc1530941 0x26a360c1f7048a) (w 0x17fa07cc32501f2 0xc9632885a5095e 0x642328c14107b1 0x10cc2d746c38282)) (q (w 0x94c1ed46c58aca 0x1a4c11046c7849a 0x15a4007469382ca 0x176421785f08d93) (w 0x1b362e2800e8d97 0x1b3e30384d10c2d 0x112a368c1650319 0x108c30c46d3829a)))) (q (q (q (w 0x6740c746d58852 0x17da36cc1330daf 0x188236dc48508fe 0x1ace359860b09a2) (w 0x1b7605481bb03c5 0x1b7e145828f0895 0x1b8630c842d0af1 0x1b8421384210aed)) (q (w 0x15b41a5857c8dc3 0x15c421686088dc7 0x1b9e1a884908dcb 0x1d2374c1b90421) (w 0x10da01bc0370076 0x6e40ed46eb87be 0x1bbe0b181808ddb 0x137426dc4f909b5))) (q (q (w 0x5f2378c12b0002 0x7ac0ec46f3832a 0x1bde0d981d68deb 0x14e237cc12d03b1) (w 0x15f20f5c1eb03da 0x124237dc5ab02c6 0xbb413146fd83de 0x1c0609881808dff)) (q (w 0x1c0e01f80410825 0x1c1601d803d0825 0x1152383c4170819 0x6e40ea470988d6) (w 0x1c2e20b84b883ab 0x11d2386c04f02f9 0x4c40bf470f8642 0x1c4e04f81d68e23)))))) (q (q (q (q (q (w 0x6e40eb471583de 0x1c660a3818c8e2f 0x8fa38dc41507f5 0x110420f471d83ea) (w 0x138c27c84ee8e3f 0x1c8611884bc89df 0x123a391c1ef0b81 0x54c224448f87be)) (q (w 0xa441314725888a 0xdc413147278642 0x1cae18d82628e53 0x115a396c1310795) (w 0x7a40eb472f8372 0x10e61ef84388e63 0x1cce24d8157093d 0xfea39ac1930879))) (q (q (w 0x149c0074737876a 0x426d84e28a4f 0x6dc378400184aa 0x53c12041b5836a) (w 0x98a26dc243036f 0x6f40f344e385f6 0x1ce61ef843c8de3 0x12e239dc1bd0445)) (q (w 0x3742a4473d8642 0xb4131473f8bd6 0x1d060de863e805b 0x126a3a1c32308c5) (w 0x18023a2c3f506ca 0x12ac3004747895e 0x1d2e0de84688e93 0xe023a6c4770999)))) (q (q (q (w 0xa0c1ec474f8616 0xef42314751851a 0x1d5626b84cc8ea7 0x111a3abc46b0919) (w 0xb7c16447598356 0xf8c225475b884a 0x1d7e06f83828ebb 0xb9c12a84e709d9)) (q (w 0xc34184800085cf 0xdcc1b682628003 0x139e1b58728861b 0xe0a271c2f509c5) (w 0x13b6255829b01b6 0x124a200c29b0801 0x1472249c3df06ae 0x642394c4fd0212))) (q (q (w 0x10cc26647198e32 0x1d8e23c84cc8ec3 0x8823b2c1bd08c9 0x11a409d81c30966) (w 0xa1c18a83d508c6 0xef4206827504be 0x1da616f84368ecf 0xf4c3b5c14d07b5)) (q (w 0x98a3b7c3bd0edb 0xcfc136846308e2 0xa8c020876f0ece 0xef42b48413054a) (w 0x5ac0e147678012 0x241de876708d2 0x1404014851e8ecf 0x1dc62b881170226))))) (q (q (q (q (w 0x15923b9c0a30665 0xd441994775848a 0xc8437b84668eef 0x1dda37bc09f068a) (w 0x27c37b856d04ce 0x1d9c2ba8009016e 0x158428f81ef08fa 0x35404b853c8def)) (q (w 0x4642b24777821a 0x15c43bb82010ef3 0x1dc61cf87708ef7 0x1dea3bec1170a01) (w 0x1bdc1cf835d0ee2 0x15ac2b4876704ee 0x54408a87748ee3 0x1dd6014850102aa))) (q (q (w 0x25c2b2810b0a79 0x1dd406980cd0402 0x241d280bb06da 0x1dc42b482770dee) (w 0xcca37bc7670ad6 0x147a3b8c561090e 0x99c3b8836f0146 0x1ccc1a3835b0ada)) (q (w 0x1dc62ba856108de 0x133c3bac4170af1 0x1dc437b857c8ef7 0x147a37bc7670ad6) (w 0x1ccc1b787718226 0x15c23bfc57108de 0x32a3c0c3a10226 0x91404b82d700e6)))) (q (q (q (w 0x159429e805d0402 0x45c08c810d0a02 0xe842b887810a3e 0x1e0e26a877480e7) (w 0xe8c13c80bb00e5 0x1d9c00485690dee 0x1bde11a824080e7 0x159429e87678402)) (q (w 0x1e1628f8119021a 0x1e061d085710f02 0x1e1e31683df0ee9 0xd1239dc16b0e75) (w 0x44c28f80b106ba 0xe8c039856904ee 0x118a3c4c39f0ae2 0x1e361de878b88e2))) (q (q (w 0x119a3c7c63b0ac5 0x1e343c4479188e2 0x133420b862e8f13 0x15bc2578575090a) (w 0x1e560d482448f27 0x1cec2b187930ad9 0x1e4e1ee83c88e77 0x10bc3cbc4850999)) (q (w 0x1e662b78563095e 0x1cea3cdc10d0a79 0x1cee039878d0f12 0x14f43cec1f70ded) (w 0x464086851f0aca 0xe842b8879f8226 0x119c0de87988f43 0x1e663c6857508de))))))) (q (q (q (q (q (q (w 0x104c3c3c3b50f0d 0x15ac133842f007e 0x15f43c685750ada 0x1cec3d0856b0f32) (w 0x1ce03987890ada 0x1ccc27387830ae1 0x1cee3bd857d08de 0x1ce130856900e6)) (q (w 0x1cc201c4030f15 0x984273877e80e7 0x1dfe23787330ad2 0x198c23484050445) (w 0x1e2610087948f07 0x1e162b881130f09 0x15ac217863b0add 0x15a43c185630f02))) (q (q (w 0x1e0e2ba857d08fa 0x3c3c1808d0f21 0x1e0e3bf856900e6 0x11a4209866302d9) (w 0x9842b4873a8f17 0x15840df87908e77 0x1e2c1de873b0f06 0x1ce2b48073001e)) (q (w 0x15d439dc42f0999 0x1ce20180728f07 0xe34201c2330a79 0x1e460fd81e48f17) (w 0x9023ccc0ad0272 0x1e8e10087a1845e 0xd7401282010eed 0x46428f85010aca)))) (q (q (q (w 0xe7c2b88113022e 0x11c43c3846286bb 0x1ce1ae80728eef 0x1cc2b682670eed) (w 0x15f43c0856b085e 0xf52039c5750efe 0x1e34039435d8042 0x18bc1ef862c80e7)) (q (w 0x1da23bbc5750af2 0x1dfe217876987be 0x1dda3c0c16b0cc5 0x8041224787876a) (w 0x1e9e0f781d68f4b 0x1ea63bb82670ad5 0xb5a37ec3510df9 0xcca13cc3a304f2))) (q (q (w 0x98a3d5c51f0142 0x15a403987ad8836 0x1ebe06f838080e7 0xcb23d8c31d0e65) (w 0x139c3d847b384ce 0xa5c1bf47b184c6 0x117c0fe81e28f6b 0x15841a083370e66)) (q (w 0x11e4243856d0afa 0x1ede2ba8073090a 0x1cc2b483110f59 0x12bc3a085628f5b) (w 0x2740538561099a 0x15bc39986e30662 0x106c1318319063a 0x15a426a87ad0ada))))) (q (q (q (q (w 0x18bc2bc8073060e 0xb641d947ad8f6e 0x53c0f247b7886e 0x15f41ef87b68f73) (w 0x98c3d883190636 0x1cc20a85690836 0x1eb42b8862f0af2 0x106c3d847b78aea)) (q (w 0x15c43db877b0afa 0x1eb603985690f5a 0x140428f81af0f49 0x46408b81130aca) (w 0x1eb620b87ac8f63 0x12823dbc2df0755 0x1eee1f583d50292 0xfac3dec13b07a9))) (q (q (w 0x98c18c87328f7f 0x15a4039841b08da 0x122e24584368f83 0xf4c1ea802104e9) (w 0x4f413883da8f87 0x1f1e06f82128f8b 0x15b432b86e30659 0x9940398307067e)) (q (w 0x1eb41de87c10eda 0x1f2619f80728f83 0x12f43e5c2170385 0xc6c15384650826) (w 0x79418a8261063a 0x55c0018005003e 0xe843e18275029a 0x1db403985690f92)))) (q (q (q (w 0x1f042b887ad077a 0x1eb61f1849a80e7 0x12e23e0c3870755 0x46c29e47c988da) (w 0x8523e6c7c90736 0x1a043e447cf81be 0x1f462b484d50ae2 0x13323e9c1270a01)) (q (w 0xec13c47d58c5e 0x1edc0b6856b0006 0xd1c2078571042e 0xe1c15782b50726) (w 0x1f2425d84670e66 0x98c03987d108da 0x95213cc5790ad2 0xed423147d789d2))) (q (q (w 0x1f6e133862c8fb3 0x133c1da875708c5 0x15e42ba83df08f2 0x1dde2b582670eee) (w 0xf7c23c84cf0919 0x1f063e084be891b 0x158c3e0878b0755 0x11e416f84cd095e)) (q (w 0x15e4267862f0aea 0xa8c0b5840e8f83 0xd1405780ab001e 0x13d41dd862d04ca) (w 0x147c12a84e909e2 0xd1c1ab835506a6 0x133425785630f82 0x15a42b9855b0ace)))))) (q (q (q (q (q (w 0xf7c23c84cf089e 0x15d415585790c5e 0x15c42b5856f07ee 0xd4e2be839f0746) (w 0x1d5c23382170975 0x133c150840f0f1e 0x1b8c3bb83df08f2 0x15f431785790aea)) (q (w 0x18b21aac3530ada 0x13a427884f50776 0x12341a7834904aa 0x99c34084b908d6) (w 0xd542b883a10ad6 0x113c2b9855b0ace 0xf7c31782ab07ee 0x15b42ba85790afa))) (q (q (w 0x15a4131827906a6 0x111213cc56f00e6 0x14c164435387e2 0x36c201856286ab) (w 0x13441d5440381be 0xbe43be857089d3 0x98c039872509c6 0x95213cc2790ad2)) (q (w 0x6bc28044ef89de 0x156e08c81170aca 0x1d7a316c0a703ad 0x99c1e44757895e) (w 0x12bc06e83828ebf 0x1df618f87328eef 0x9e423780730f92 0x102c02182a68f1f)))) (q (q (q (w 0xe3c25c47c1881a 0x118a3efc4710fbb 0x1e1e2ba82670f0e 0x13a43f0c3870971) (w 0x1e1c274c72505b2 0x15ac3ee85710dc6 0x1e6a3c3c56d0afa 0x15c43f1c4b90732)) (q (w 0x9e43c787870742 0x1e1e13c847100e6 0xe7c2b884710fc5 0x9e603982790f0e) (w 0x12e23c3c22f043d 0x85c0b6478f8d02 0x1e363c682788fc7 0x11a402187e3097d))) (q (q (w 0x1e3413182af0d56 0x1cc1de840b0ad2 0xf8c222427984f2 0x1f8e236857c8f1b) (w 0x1f960f1801d03c1 0x1f463e884cf0af9 0xf023f3c0530a01 0x21404d43c184a6)) (q (w 0xc5612883148fd3 0x9d213dc24d04f5 0x93c1534275849a 0x9de1268276854f) (w 0x9a2154c24f0551 0x9241874247848e 0xc3e09483b884d3 0x1892094c1290775))))) (q (q (q (q (w 0x92400043b98846 0x92626a877e8003 0x124a1ddc423086d 0xd343b9449389a2) (w 0x1dfe24484cc8c4b 0x952095c4dd0255 0x13e4279425589ca 0x95627d825489bb)) (q (w 0xc3a272c4f10fad 0x92c094430f8496 0x92e1e2830e8253 0xefa094c3c50251) (w 0x94c007430f84a6 0x13c615b871e878b 0x3a279c5cf001d 0x174c00744f98baa))) (q (q (w 0x1c7e2a2800e89f7 0x3a3ebc5d7001d 0x142400747eb8ba2 0x190e23e86428a13) (w 0x124a1dcc4cf0771 0xc743c7449388f2 0x15a4039827904c6 0x1cc2b4878e8fdb)) (q (w 0xd3c1a484e48fdf 0x15b41d087a88693 0x4a21a7c575073e 0x12341a4834f09ea) (w 0x15b42b385730af2 0x1c942be8575073e 0x116c20582ad08da 0xfdc22787ef08d6)))) (q (q (q (w 0x9e43f682ab00e6 0x158405383348253 0x1413a876a8693 0x1f0c1538261062a) (w 0x102c021839f0742 0x9e409483bd0d56 0x1332094c56900e6 0x12ac266434f8852)) (q (w 0x13d615c844889cb 0x5c23b5c41d0e49 0x22c31f47a9807e 0x1fbe01f80e48fdb) (w 0x5c411147f1843e 0x1fd6004808f0fe7 0xe123fbc0df0421 0x12141a747f98536))) (q (q (w 0xbd43e88578869f 0x1dac2bc47d1856e 0x1d0e18d87428ff7 0xc76232831d08d1) (w 0x15d41cf834f0ad9 0x4a42bb856f0956 0x12f42018384869f 0x1d0c2388463060e)) (q (w 0xa6c2b483bf04c6 0x15bc25583a10ad6 0x1fea3fec1290aee 0xefc23187e3099e) (w 0x1ff43e881290ad2 0x1fb41a4434f869e 0xd3c18383150122 0x121413387fd04c2)))))))) (q (q (q (q (q (q (q (w 0xe7c1d0856d0ad6 0x10ac27243498aea 0x1b8637084cc869f 0x13323f1c42b0999) (w 0x11ec26647ed8cae 0x1ff620f87dc8ff7 0x15da3ffc0a50001 0x11bc3d648018fc6)) (q (w 0xc043f382c89007 0xc1c3ec47e785b2 0x100c20a838507f6 0x1a0423884bd0fba) (w 0xa6c215856904c6 0x15bc25583a10ad6 0xc523ecc1290aee 0xb8c1aa47dd8122))) (q (q (w 0x201e0a281e4900b 0x5c2404c4ab0fd9 0x11f4266480b8076 0x203e1008240901b) (w 0x1f0c408c4150e6d 0x872409c3e3088a 0x1bc240ac21f0f52 0xe7c40448178276)) (q (w 0x15dc1d0856b0856 0x41c29e48098252 0x4442b24819846a 0xecc1ba851f1032) (w 0x1f2423684bd056e 0x20263ec83931012 0x133240dc231097d 0x20242b7481d895a)))) (q (q (q (w 0x1f9e3f383b29013 0x111240fc5690d01 0x15e420e882187ce 0x1f643e88349099e) (w 0xdd41d948239012 0x11b425e88190a3e 0x1f643e884d70aca 0x208c2be881f1012)) (q (w 0x206440985789033 0x15bc14d88230afa 0x15a41cf83a10ad6 0x13041a481290aee) (w 0x20243ec87d1098a 0x1f461db84528253 0x13323ecc3b508a5 0x204e2b088098906))) (q (q (w 0xe0233fc5690cfd 0x10a43af481981ba 0x207e25384cc8ebf 0xcc2411c415086d) (w 0x209e1a888258142 0x1094414c4a70e99 0x15f41d0856b1057 0x20b6094857b0af2)) (q (w 0x2092417c4250999 0x64007482588ee 0x15d40f886649063 0x20ce23584528ccb) (w 0x140411a81090a79 0x203c33f83b30602 0x15b418588270a3e 0x4a42bd8477073e))))) (q (q (q (q (w 0x209c08a8564904f 0x19fc1d983010a02 0x209233fc82d0afa 0x15ec2b6830b068e) (w 0xd641b6851f0252 0x15f42b482630cfe 0x19fe20b87c086b3 0x1332412c30b0f65)) (q (w 0x12a42664827894a 0xd661ac856e905b 0x15e23a6c74d0af9 0xc2c2294835905e) (w 0x20e62398732906f 0x98c1ac883b86d6 0x120426643598ad2 0x20fe0fb8240907b))) (q (q (w 0x10743704841845e 0x15ec2be84770836 0x12e2370c3590252 0x129c370484388ea) (w 0x98442181290af6 0x15bc1ac83930252 0x15943ce851e8dc3 0x11f42b081190226)) (q (w 0x15e41c6853d105e 0xb7c1d5856f0afa 0x1f4a3cec56b0af2 0x15aa3e9c44505f2) (w 0x5b420648459002 0x1f8425f845b0f16 0x116c2744847870e 0x13a613c80730afa)))) (q (q (q (w 0x102c15188470f69 0x9e418384e90f82 0x15bc2b4884500e6 0x1f4a274c6570af6) (w 0x12fc11a856507ce 0xe3429e8387083a 0x1f8440884628fa7 0x1f4c13184710622)) (q (w 0xb6441048118ad2 0x211620e88218756 0x2082134c4ef04d1 0xc4423183b50e36) (w 0x2044422826308e2 0xa6c3f184790aea 0x13be2bd85690856 0x211c22d82a30815))) (q (q (w 0xad4385471b8fc2 0x102a410c45b0e4a 0x1c6c41087b58f6a 0x9e4183831104c6) (w 0x15a4277857700e6 0x1e74274857b0afa 0x12fa274c56f0ad6 0x15e2277c3870f16)) (q (w 0xab4392471b8f6e 0x15a43e0878b8816 0x1cac385479d80e6 0x1c6c3ce845b1042) (w 0x15dc039827909de 0x13a425784ab0ac6 0x15ec2b7856b0ad2 0x11140d6830289d3)))))) (q (q (q (q (q (w 0xeaa277c3e7088e 0xb0e266837f0586 0x189c008c011048d 0x91e16f84250592) (w 0x1d32313c82b0af9 0x984277471b894e 0x15d42bb84171086 0x15e438d842f0856)) (q (w 0x113c2b583870c4e 0xb642ad844889df 0x15dc20b855b8756 0x20bc2bc871b0856) (w 0x11dc2b5857109de 0x15c427484a70afa 0xe6c13144e98ade 0x1cae25f84ef8732))) (q (q (w 0x46429e8565046a 0x105c3a6c569021a 0x100c395853c9043 0x100e1c1856901b6) (w 0x10ac2bc88210aed 0x15bc2b58829084a 0x122c266472b8afa 0x1ed2245c2df082a)) (q (w 0x1ed613c83bd060e 0x1ed42bb829b0805 0x133423c85750807 0x122e2b7848b1043) (w 0xc44422c73708c5 0x15dc131829b08e2 0x15a420a8073083a 0x15ac24585791042)))) (q (q (q (w 0x1cc3a6448b8ade 0x122c25585771043 0x15ec2be86e30ade 0xef43ce448b8e56) (w 0x10ac2ba85790aee 0x1e762b5842f084a 0x15ec3ce83a90915 0xea62b884e90e56)) (q (w 0x91e12a84eb048d 0x91e12383e1086d 0x2c41f0c13b0f21 0x122e18f873c886f) (w 0x210a274c42b1051 0x11d425d472b8916 0xe7408c8565046a 0x105c12e825f1086))) (q (q (w 0xf4a39ec3a70752 0x1cf2423c26d07ca 0x10ac2bb844f0582 0x189e38d86270af2) (w 0x15ea38dc1af0485 0x1582201c6270806 0x15f441a847d0f3e 0x1e7e1de88468e7b)) (q (w 0x212614382830889 0x10bc3ce879f0ae9 0x15dc39e82c1099a 0x189c2bd86e30fc6) (w 0x112414684468f3b 0x21363cf80729097 0x118c1a283d10f21 0x107413184710622))))) (q (q (q (q (w 0xf62427c0b10ad2 0x21461f2826d0276 0x213e2ba857b109e 0x1b24139814507b5) (w 0x1f0413c82a30626 0x15a41de879f0816 0x213c20185748f3f 0x1e7423c847d0ac2)) (q (w 0x15f41ab851f0e7a 0x100e31383470dc6 0x461648011058d 0xd14230814f03c5) (w 0x100c424884b108e 0x15d42b080b1109e 0xd1c3ce847908fa 0x147c313857b0dc6))) (q (q (w 0xb1e39e857d06ae 0x6bc22544038f6e 0x1b8e20e826288c3 0x1dd218bc569062e) (w 0x15d239ec8010806 0x9743e0873b077a 0x15ec160856904f2 0x1cf440082c3060e)) (q (w 0x1e7a161c2c70c4e 0xc5c134473d909a 0x15cc1c1837f00fe 0x1cdc423407f8ace) (w 0xeac16e82db00fe 0x11ec26582c7082a 0x158439e85770536 0x15f423c857508fa)))) (q (q (q (w 0x100c2bc82c30cae 0x156c16086270af6 0x1fe16384030af2 0x118a134c3bd0815) (w 0x211c40842c38622 0x15dc14d83fb076a 0xb0a163c415109a 0xef433f42c388e2)) (q (w 0x1f4c266842b0aee 0x15ec16085690aea 0x1fc313882f0af2 0x132c16342db8e76) (w 0x195c23c857500fe 0x189c2bd857d05b6 0x11c44288262858f 0x15a43e982c70fc2))) (q (q (w 0x195c313857b00fe 0x11f42b084790aea 0x42163c57d05b6 0x15cc12a84eb05be) (w 0xfb431b40118ace 0x4414d857704ab 0x15d42bd827d04da 0x15dc14d82468023)) (q (w 0x15cc20a801100e6 0xe2c313857b0ace 0x11e4265807f0712 0x15f416d847b0cae) (w 0x46163857905be 0x4425f82350ef1 0x1fc1c3838d0a7a 0x1fe15980768023))))))) (q (q (q (q (q (q (w 0x78a008c0110add 0xa1c1ea424783f6 0x8c4110428787b6 0x119c25a821e858f) (w 0xb76263832c85b7 0xef413482af0f81 0xe9c16083a4862f 0xdfe1378262865b)) (q (w 0xe26145828f0ccd 0xe2e25f82330f35 0xea21f6c26d04a9 0x18f437843a9874e) (w 0x92420a838a87f7 0x15e41d483ed0aea 0x158c2be82c10f62 0x15ec2558577095e))) (q (q (w 0xcb4008856f094e 0xe2e22d84ba8493 0x5ac1d4c0e30441 0x129c410857a8807) (w 0x442b784ab0aee 0x2bc05586c888b7 0x38404a809289d7 0xd1413786c90cc6)) (q (w 0xd1c1ab851f09d6 0x1ec42bc82df0756 0x15ec1c3857d0ad2 0x8cc201832d094e) (w 0x97c1d3825d073a 0x12ac2bb824908b6 0x442b784af0ac6 0x9be1c587c08127)))) (q (q (q (w 0x105420b87690af1 0x15d4119809304de 0x97412f83ed073a 0x15ec2bb824908b6) (w 0x12bc25384ab0ac6 0x44264832d0ade 0x15f41608569074e 0xd1c1b987aa8023)) (q (w 0x92604887f48127 0x15d2137c7a9043d 0xa6c13385770c6e 0x140402982c90596) (w 0xb6417e828d0506 0xe2e4158578865b 0x199c3e083e50781 0xbec40083ed882e))) (q (q (w 0x9742be84770ad2 0x15bc25382c10dc2 0xe2c2bd80110ae2 0xe2e2bd856f0afa) (w 0x90a22dc1bd03c1 0x15e2275c2310e6a 0xf94333455b8cca 0x10bc21585750aee)) (q (w 0x15ce1cf87ec8acf 0xe2c09482fb0ace 0x15d2313c0110ae2 0xc5c1ee83b50fb6) (w 0x105c33383b30f82 0x189c25585770712 0xb042b482fb0ace 0xe2c094825d0afa))))) (q (q (q (q (w 0x15c42b7839f0ada 0xcb409442fb8022 0x442b98570865b 0x159e17d8579084a) (w 0x24a196c4250659 0xa3c31b857504ce 0xeca049c129050a 0x70418a432d865a)) (q (w 0xef4258846308ca 0x20404d4573862e 0x156a040c0d301aa 0x2042adc51f06a2) (w 0x55c0a982450aca 0xa4e12f857d0526 0xee628082e30771 0xc5406687e905b5))) (q (q (w 0xc002801f01ca 0x97c015829504f6 0x15941dc855b04f7 0x15cc2ba8293075e) (w 0xe5c2b482c104be 0x158c2bb8093065a 0x159c255857d095e 0x195c17d85790ade)) (q (w 0xe2c094839f0ada 0x13aa16dc0110ae2 0x15e4212850105c6 0x9ec083851e8773) (w 0xf7c14982db0772 0xebc29e85730aea 0x15dc049832d072e 0x159c25784ab0ac6)))) (q (q (q (w 0x195c2b782fb0af2 0xb042b4839f0ada 0xe2c094825f0afa 0x1cea008c0110ae2) (w 0x79a049c57508fe 0x106420542938392 0xd941ad826285b7 0xf4c14287c285f7)) (q (w 0xddc1b78262865b 0xc7c15a862a86b7 0xee620c84448717 0x111c20cc14f0941) (w 0x156e20b83e309d7 0x159e20b83890e99 0x874110808d038d 0x15bc40f857a8ae7))) (q (q (w 0x18ae0dd81e68c4f 0x1eea2adc55b0021 0x204a32bc453076a 0x129c1f584a103fa) (w 0x19fe0fe84a08ccb 0x109433246c987d6 0x15ec2b7855b0af2 0xfc4275455b8022)) (q (w 0xa406944eb882e 0x129c2ad80928ccb 0xd622adc57b0ade 0x1af21acc25f04c2) (w 0x158235ec42f084a 0x138c33346e18146 0x189e21286268e6f 0x15dc2bd84a70fc5)))))) (q (q (q (q (q (w 0x15d22adc55b0ade 0x1b242b0473b87d6 0x156c23f84830aea 0x1dc22adc0110af6) (w 0x15c4240856d06d2 0x1cf6008855b0af6 0x1d3625386bd0999 0x1da6008857b0ade)) (q (w 0x156c31385670af1 0x189e19d83d28acf 0x1da42b383c3065a 0x156c16085690e7a) (w 0x11fc41245678ae2 0x129c2b380928e7b 0x1d32049c57b0ade 0x24c1b0856d0902))) (q (q (w 0x15bc2bd855b0022 0x20d427183b88acf 0x15a42738359094e 0x24c1b0856d0902) (w 0x15bc2bd855b0022 0x15b424088010ace 0x129c2ad809306c2 0x24e008857b0ade)) (q (w 0x15b21dcc0730f69 0xee42ba8485066e 0xcb419c82788773 0x15a431b83bd050a) (w 0x1cc3f083b88673 0xee6263828f04f2 0x15d424381fd0ac1 0xb041dc8339093a)))) (q (q (q (w 0xee6236873308da 0xfa403983170f91 0xee42b740738ad2 0x118a1dcc0110126) (w 0x4942b2455b866e 0x15e428084610acf 0xeac16c82df05c2 0xf1c1df855a88c3)) (q (w 0x8d42b343bf8ad2 0xe1c1c684bd0a7a 0x147c1df873b08c2 0x44236834706d2) (w 0x121439d43bf8126 0x14060fe849c88c3 0x15b4244856108c2 0x44049846d077e))) (q (q (w 0x1cca1dcc3b90ae2 0x24c1dc83bf88da 0x2b440343b98022 0x156e0de821e88c3) (w 0x1e0a1dcc3b90add 0xee404982c10672 0x106c3e6851e8ac3 0x15c42b482fb06d2)) (q (w 0x1eca2b3c0930022 0x1cc13c8575060e 0x15b41a382c1051e 0x147c0de86e080e7) (w 0xc1c13c846706ee 0x12bc16e85630666 0x15d41338561068e 0xee416080730672))))) (q (q (q (q (w 0x15b4049801108da 0x1392039c56f0ace 0x1cc2bb842b0772 0x4404983bf0ade) (w 0x118c3ee846480e7 0xb061e483b504f3 0xb0216ec4870999 0xe7c2b68267090a)) (q (w 0x15d435e83dd06b2 0xdc4236849b07d2 0x4404980730252 0x1ce15082628023) (w 0x210a049c3b70791 0xb6a160c2630836 0x97c1ce42db8542 0xd660fc82408673))) (q (q (w 0x1bfa1dcc49504f1 0x122c13142e985d2 0x112a245c4170712 0xf9c3ac4561829e) (w 0x159e0e082228ac7 0x128235ec1b308b1 0x1402370c3eb040e 0x1dac131450187d6)) (q (w 0x1cee18583308dff 0x1cea3a6c663043d 0x1dc624087698142 0x15aa160c6810581) (w 0x463c280110742 0xfc43bac1ab0895 0x1e0e101849c8ef3 0x15f426c87790ac9)))) (q (q (q (w 0x1de626a857909a2 0x98c10183210939 0xa2c1f88759083a 0x15f426c85650ad2) (w 0x1de426a857909a2 0x1e6e259823e8f0b 0x1d6422082030946 0x15943bc878507e2)) (q (w 0x15e4268857d09b2 0x1272220c57109aa 0x128e0d582030f36 0xe2e25c838b0935) (w 0x15da3bcc1b90e25 0x80c250478589da 0x12e424a84448f37 0x1da42bd4495883a))) (q (q (w 0xdc41ba81290a3e 0xe7c2b683470986 0x9123b4c0110882 0x1cac21f879d82ae) (w 0x15e43ba828f0252 0x15f426984cf0aca 0x11041d683b10ed2 0x128c3ac443f8022)) (q (w 0x10fe21f856e8883 0x159410181530489 0x10fc3cd801109ae 0x128e00884d70aca) (w 0x15da220c3f10881 0x99c2bd84eb0126 0xf8c1f785750692 0x15ac26284c307ba))))))))) (q (q (q (q (q (q (q (q (w 0x15c41cf856d0742 0x15e4220856509b2 0x24e008843f0946 0x128423984e30ac1) (w 0x15c404983498936 0x15e4220856509b2 0x10fc00885690946 0xecc221879c8127)) (q (w 0x110c1f986808887 0x13442b8843f0ad2 0x133c2bc84d30aca 0x110e00880930afa) (w 0xa6c21f84c50fcd 0x110c3ac877b0aee 0x134c2b284cf0af2 0x15c41d0856b0ade))) (q (q (w 0x44049857d09a2 0x199c3c2853c887f 0x10fc1c383af072e 0xe842b5856f0886) (w 0x134426785710af2 0x4600880930afa 0x24e00e808b001d 0x165221fc4ab0b1d)) (q (w 0x59c11141f183e2 0x128e1de84128887 0x98a29ec05902f9 0x1ad21c8c3950722) (w 0x11fc416456185f2 0xc8418c84628adf 0x15c611982208643 0x6322bac05f031d)))) (q (q (q (w 0xef41904577834e 0x15f618c83148af3 0xf5234dc3e30d35 0xf9c22546b5826e) (w 0x1dee0d3818e8ed3 0x104c20682b1054d 0x1e760e0821e8f0b 0x1e7e11980e101fd)) (q (w 0x40a3d4c4d90999 0x98a041c1010106 0xef42bc832d051e 0x1eae09b818a865b) (w 0x1ec6110808d0439 0x1cea3d9c2b90e49 0xa6c1c1473b8902 0xff60b183fc8707))) (q (q (w 0xf6a3dac8330935 0x5c00746f98df2 0x1af40f347c18112 0x1f36044800e8d7b) (w 0x7923e9c1c308d1 0x49429647db8282 0x16840b186088fbb 0x1f8e13983da8fc3)) (q (w 0x6cc0dc82230b35 0x12ec15c839c8fcf 0x64c0bd47ed897a 0x20060b1820e8feb) (w 0x201e00c801b07b5 0x112a408c19702f9 0x4c4303481382ae 0x20961f784449043))))) (q (q (q (q (w 0x12ec15787cb0821 0x9e2208c41b0972 0x244208825105f6 0xc84236846508c6) (w 0x104a208c46d0e66 0x142a158c40d0562 0x10f23e5c05900a2 0x20842c5482b85c6)) (q (w 0x29c24483309043 0x20ce08b8506905b 0x44c29648358b6a 0x21360a7849c9087) (w 0x16fa427c0590b5d 0x20c2428c5190346 0x1ec40c6818b0072 0xc2c22b48318442))) (q (q (w 0x12ec191847488af 0xb8c1dd4853897e 0x215614382748777 0x215e2dc82670b61) (w 0x62a42cc3bd07a9 0x71a42dc14f0292 0x217607f821f012a 0x217e0a781490311)) (q (w 0xb8617082e50bc9 0x14b2172c4930b79 0x112a430c60506ae 0x105c223486389c6) (w 0x177420085fa90cb 0x219e09f81e68803 0x2434c46d0975 0x107a000c29d0532)))) (q (q (q (w 0x59c3c2486b8572 0x21be0b3841290db 0x12f2438c2030489 0x90a439c4bb10d6) (w 0xe7c18a48758462 0x21e609a857490ef 0x67c09a805f0311 0xbdc17e826290f7)) (q (w 0x5c00e818e90fb 0x784440c7cd10ff 0x1a041ce488383ca 0x221619184ef056a) (w 0x10f2443c14d0939 0x9841814889884e 0x63c01d81729117 0x53c0a4885b111b))) (q (q (w 0x10c40cb8438911f 0x2246118823e8873 0x221625d8885097d 0x2062449c3e3088d) (w 0x53c2264819895e 0x225e1018890912b 0x125627382f50929 0xf2244cc2ff04c5)) (q (w 0xa1431b489b88fe 0x109c266489d851e 0xf540a9818e913f 0x228e267863a9143) (w 0x229613a80050629 0x229e2d583510a45 0x22a61a583510a5d 0x22a429c834d0c1d)))))) (q (q (q (q (q (w 0x17b41ab852a869b 0x22a60fa824486af 0x98418248ab833a 0xd5c2fc48ad84be) (w 0xec0c5434d869a 0x22be0ce823e86af 0x7940f080890391 0x792459c1331163)) (q (w 0x2bc06948b58266 0xd5c0c748b7804e 0xd415e804a86af 0x22e607f8103097e) (w 0x22ee0a9814d031d 0x9020cdc19b0875 0x4dc18748bd840a 0x8840b287cc917f))) (q (q (w 0x196c26648c1843e 0x231621684cc9187 0xf0a32fc42d0cbd 0x94404943c384a6) (w 0x20d633088348127 0x219a176c2ed1049 0x10944154867816a 0xff625683fc9057)) (q (w 0x1bf221cc4cf0871 0x135441746fd8912 0xfb612b83ec905f 0x1ed237cc47d0df1) (w 0x10c15347b58906 0xff2153c40b081a 0x109c40843fd885a 0x201621288049023)))) (q (q (q (w 0x9d21f6c25d07d9 0xd7631b83bd06ba 0x4cc31bc88d0315 0x23261ee83ca918f) (w 0x1282465c01703c9 0x11b444348cd87e2 0x1f063e081e0919f 0x5b2468c74304f1)) (q (w 0x103420580438086 0x1aac021826891a7 0x1aae0a388b08087 0xe1246ac3e30939) (w 0x21541ed48d78616 0x17ec39d85ec90ab 0x236e09981e091b3 0xde2163c039058d))) (q (q (w 0x21c10f48dd867a 0x1c760d5871c91bf 0x111a470c0b103c5 0x60c11f48e3880a) (w 0x239e10188ae91cb 0x1ec4110804101c9 0x1ec60b388308083 0x872474c13b0781)) (q (w 0x740f148eb837a 0xf62476c1bd08b6 0x127a477c30f04e6 0x1282478c473063e) (w 0xfd413148f387ea 0x232e00c88ca91eb 0xa2e146828b0941 0x2e2135c26b05ad))))) (q (q (q (q (w 0x4fc0c8428d86ea 0x86c04381e291ef 0x1c14325421b8376 0x1e4e133879291f3) (w 0x215247dc14103c1 0x92423348fd8276 0x23fe0fd88b48493 0x24062f081310b09)) (q (w 0x240e218842d0c21 0x1d7a06cc0d90a95 0x12723afc47f076e 0x10b41ff490588da) (w 0x17ea483c4ad02c6 0x1ba2484c5dd0536 0x37c06c490b8952 0x24361f7878e81b3))) (q (q (w 0x872487c29b0ead 0x8c425d49118462 0x245624386149227 0x245e053809f0a55) (w 0x24660dc848303ad 0x13f248dc4d10999 0x12a08ec11d0236 0x247608180ff006a)) (q (w 0xc00c81730319 0x14840508586923f 0x44c2884917922e 0xd443b84921821e) (w 0x24960dc86229247 0x762493c2f30895 0x65c11d4929814e 0x24b609c81e49257)))) (q (q (q (w 0x13323cdc3eb0f35 0xc2c397492f8862 0x24c617486668e5f 0x24ce24184890bed) (w 0x24d6219842d0bc5 0x24de26b84d30c41 0x15241ca85c90619 0x54403b436386c6)) (q (w 0x68c121493980f2 0x24ee0fa88ae8347 0xb2a49ec1bd08cd 0x63a49fc267085e) (w 0x208c2064941826a 0x384337494382ba 0x251e1438262928b 0x121c49983bd0be1))) (q (q (w 0x252e06f85ea9293 0x1b420b4c1690319 0x201c42a46d180b6 0x25361ee8888900f) (w 0x127a3e3c7c70bd5 0xd8c067494f86ea 0x14aa076c0ed01fa 0xa8420749518222)) (q (w 0x254e3fb85ea8543 0xc76234831d0629 0x1e92446c88d0f55 0x5741094955833a) (w 0x8424acc18b12af 0x10942fa473f8e7e 0x14341d081a70bb2 0x256e08c81150bda))))))) (q (q (q (q (q (q (w 0xbfc1ad880304c5 0x21923aec75d05f2 0x4dc2f8480387ce 0x105c2f986370852) (w 0x63c16a83da92bb 0x17cc2f88137077a 0x109421084230bb2 0x20742f942d58bea)) (q (w 0x12e423882e8903b 0x212c1f384ef0d96 0x17244ae8449088e 0x12bc2f542d585aa) (w 0x35404a80ba8d97 0x1b7c017891f01a6 0x105c1318637111e 0x12f425f8471083a))) (q (q (w 0xef4143491f8b92 0x98c24785f1026e 0x11c440e85c90836 0x11ac23685f90cb6) (w 0x12f42ce85f5097e 0x135c25e846d0d16 0x133240ec5b10bea 0x54c1ea495f89a6)) (q (w 0xfc41ad84a092c3 0x17244b1c207083a 0x259e18083b292cb 0x1f2420e84e70e65) (w 0x25a62fc85c908da 0x218a4b5c4af0fed 0xf3c24d496d87de 0x11b435485f112b2)))) (q (q (q (w 0x6cc32d84870d22 0x13342c381b90bee 0x17ac25780df033e 0x44429581150a1a) (w 0x17d2348c1190bda 0x1a4426984d712d2 0x6e42fb819f05aa 0x45428685870b3a)) (q (w 0x17b40858549072e 0x37c10885b10232 0x1a462ce85eb095e 0xdd4239887d0765) (w 0x17d41ba896692b3 0x259e26984d70bf2 0x67c16a891f1039 0x15241cb8691044a))) (q (q (w 0x14ac08a850d0216 0x16c408c85ed0222 0x259c4ad84cc85ab 0x44429581150a1a) (w 0x17d240ec1190bda 0x133425f842512ba 0x89416a8933103a 0x17ac25789670d22)) (q (w 0x15241d083970bb2 0x42c2f6852b0a1a 0x167408c8111022a 0x1cfa16ac5b10b0e) (w 0x12f2348c4a90372 0x7a4120473f88da 0x55c432888e903b 0x256e083852a923f))))) (q (q (q (q (w 0x90c11a85490f4a 0x241216ac2d5033a 0x121c497495d87d6 0x5ec0e9820e92cf) (w 0x15b4219868482f7 0x1b7c15c826283a7 0x245c0ec46858892 0x7560ea85f692d3)) (q (w 0x249a4b7c1b9041d 0x24cc2664971835e 0x58409781b492e7 0x121c3d4497582be) (w 0x16c42f686cb0862 0x1ea42f649778b0e 0x16723d4c431090e 0x25de16a856d12ee))) (q (q (w 0x17cc021c4170085 0x15b4213842d0bea 0x1364266897985aa 0x161c2ce81d50bda) (w 0x13340bc823a83ab 0x136416a856d03aa 0x196c36585f10bda 0x16742d8868b12ee)) (q (w 0x1b7c18c86e282f3 0x65c2fa87ad1126 0x17cc0b1817b0326 0x6cc35484671292) (w 0x10420bdc46d0b92 0x17ca0eac5871292 0x13340bd81d51002 0x25e40bdc5f10b0e)))) (q (q (q (w 0x15b42f684d90be2 0xba20eac59d05aa 0x105c3c6838b08e6 0x17d435885d90dc7) (w 0x17c42e484270866 0x1ac646285f3099a 0x161c0ea88939266 0x17b426c82d50ada)) (q (w 0x25261de841083ab 0x12b425485f30bee 0x25dc2f8817903aa 0x24ba0bcc5b10b3a) (w 0xf9449841d589b2 0x105c25f839909de 0x10cc2fa85f30bb2 0x24c62e48427085a))) (q (q (w 0x15b40ea85f1099a 0x8942f684d905aa 0x16740bc822b0a92 0x1674365865b0b62) (w 0xef41fe85f283ab 0x10541cc8279076a 0x17c423688690e7e 0x17b426c87a91126)) (q (w 0x1b2c1158549044a 0x16742d8817903aa 0x5e616a856d0b0e 0x17dc34882351261) (w 0x15b42c3859d12f2 0x17c4266817905aa 0x196c16a856d125e 0x1b2c2f685f909a2)))))) (q (q (q (q (q (w 0xb742c341d58b3a 0x11042fa84d5084e 0xff61f5878285bb 0x5e416e846d0be2) (w 0x75416a856d0bda 0x15b4213858712e6 0x11042fa84d505aa 0xb762f6817903aa)) (q (w 0x4c410188c91209 0x10444a483b50be2 0x12b425485f30bee 0x17d421382dd098e) (w 0x161c2ce81d50882 0x7560bc82d50ada 0x121c2f6891b0bf1 0x2440e142dd8862))) (q (q (w 0x17d426a84cc8d23 0x5e42f682dd0882 0x15b42c38431090e 0x105c42942dd85aa) (w 0x10b44bc85f50be6 0x89416a856d084e 0x196c26884cd03aa 0xb742f885ed0bf2)) (q (w 0x21a4435873e8f07 0x75411289490f53 0x17c43c181790882 0xb7435841d585ba) (w 0x17d426a82d50ada 0x17b40bc87830882 0x5e40ea893282f3 0x5e62ce86cb0b0e)))) (q (q (q (w 0x257a0eac4170891 0xc040ea42dd8862 0x6542fa850d0d63 0x17cc11d8193032e) (w 0x25e44af478389a6 0xb742f881b90bee 0x15b42fc865b0b62 0x21ae2ce858705aa)) (q (w 0x1a2c43588010f05 0x15b40bc85f90b62 0x251a345c59d05aa 0x17da3c1c3bd08e2) (w 0x1374125878308aa 0x17bc321812d0256 0x17cc2f885c90abe 0x12fc25e841b08d6))) (q (q (w 0x23141cb82dd0be6 0x8ac113854910d6 0x134c34582250452 0x15b42c3859d0b62) (w 0x196c2fc817905aa 0x10c44bc85f08257 0x138a113c2d50ada 0x6ac20b81d50fbe)) (q (w 0xc7c34242298b92 0x17cc0b187c68497 0x133426785f50452 0xb762c381b90bee) (w 0x8a42fa84cf0999 0x25a42c342298bee 0x1156112880f0cb6 0x8b40da829f0ead))))) (q (q (q (q (w 0xe1c1cb85490bd6 0x8b62af85ef0b8e 0x138c13183e50ee9 0x12fc25e841d08e2) (w 0x4bc2f8822d0b92 0x133c2fa84550262 0x89411485f3099a 0x17dc32d85f905ba)) (q (w 0x912097c5870372 0x412114c1e90fea 0x57c10681b500ae 0x17bc2e3822902c2) (w 0x17640e881cf0abe 0x17dc113812f0742 0x15b42c3859d0372 0x15e095817905aa))) (q (q (w 0x203c2c3891703ad 0x89440e8953044a 0x4ac32d859d12a6 0x252c485405780ae) (w 0x12ec1da87088257 0x58c2f984170e0e 0x4be112821502ba 0x126c1ee83cb02f5)) (q (w 0x57e4a8846d06ea 0x8ac39f83970a91 0x25d41094161844a 0x157c2f785c702be) (w 0xed40b0894b0b0e 0x5ea0afc1b30d52 0x5842c3815f090e 0x126c4b2890c82bf)))) (q (q (q (w 0x254423685c906ea 0x8440af84d70bea 0x57e2d8894b02c2 0x17d44a5812f0255) (w 0x161c0dc84cd09ae 0x74c0af85f71266 0xb542b685870b3a 0x4ae2d8805702f2)) (q (w 0x9e2097c205129d 0x1e3c20d83eb061e 0x2414273837106d6 0x172423682030d2a) (w 0x57e095805702f2 0x5864a5890b0b0d 0x22f448b881d0e2d 0x5862c38161044a))) (q (q (w 0x5820bcc2251215 0x4ac0af85f71266 0x1b2c2c3859d00ae 0xbe444c40578b3a) (w 0x7841ab88808257 0x247a0afc1410fb6 0xd5c44141618342 0xc840df831482f7)) (q (w 0x11dc2fb41b588c6 0x7460a98904839f 0x241439f828f09dd 0x4cc0c741d38d2a) (w 0x8360ab87bc840b 0x1e0a108c4150871 0xf7c44442278836 0xfa41bb84a08453)))))))) (q (q (q (q (q (q (q (w 0x4642f6422b83fe 0x98a14fc5b1045b 0x197c2f942d587e6 0xecc3b5830c85bb) (w 0x143429583970602 0x42c08a81110a92 0x115614f85b10b92 0x78c076808d0cdd)) (q (w 0x9406080c500b6 0x67c03e80790192 0x17241d9830d0092 0x1e64151806c818b) (w 0x12420d8939057e 0xc342b6805905ba 0x15c2e483b3018a 0x15242ce85d9053e))) (q (q (w 0x14ac08a850d0216 0x352064c5b10222 0x21f404b81fb0052 0x322076c5c90762) (w 0x3b4062856d032e 0x4442a4850d0a56 0x15c1d0810b022a 0x11542fa829f0b62)) (q (w 0x3260858548818b 0xa7c2d880c5072e 0x1e5402b81f5018b 0x1b5430840ed818a) (w 0x10ac2f3429f8caa 0x120431142dd8c36 0x4fc0bd445588f6 0x5941d444bb800e)))) (q (q (q (w 0x13761f389268753 0x1c622afc3471059 0x99c1e645c780ca 0x17be244862c879b) (w 0x1792321c19f10f1 0x145a32ac42b0842 0xb86170850b05be 0x1782342c14d03c9)) (q (w 0xf62345c4330862 0x7b40eb46cb87d6 0xa3c1bc46d5814e 0x1c2624f849d063e) (w 0xbcc1f881ad0895 0x1dae19583a48e2f 0x7c60f581f10a41 0x7ae0f587230a49))) (q (q (w 0x812391c32b122d 0x11b413c4205833e 0xd6c20d82a08eeb 0x9e41f58253061e) (w 0xdbc1d1846d120a 0x129c255861a8543 0x102c12780728f07 0x1ef648184cc80e7)) (q (w 0x129c3c1840309f1 0x1c5e38b860a8f8f 0x18723fac4310e21 0x16ea400c621082e) (w 0x109c21685bd082e 0x5ac152840e901f 0xbcc0d681d4854b 0x21ae054800e903b))))) (q (q (q (q (w 0x182a43cc4ab0c11 0x6b4223481d903a 0x106c1ad488187e2 0xfac13c830f04a6) (w 0x81c399890506de 0x105c2f2488388da 0x22262198935084e 0x178a449c81f0b65)) (q (w 0x16ea44cc5db0956 0x258c44048bd89ca 0x10cc21385e4918b 0x24361f387c29207) (w 0x24b248fc3f30895 0x1332493c1ff015a 0xc9c3f4492d8d4a 0x24c613b83448fd3))) (q (q (w 0x1a124a3c5cd12c5 0x252e0ff84f70162 0x2c44a8c1bd048d 0x6b436981e492a7) (w 0xbcc33346d383f6 0x25963bf853e92bf 0x199e0ea81530ccd 0x13324b4c13b1161)) (q (w 0x10cc31d4973864a 0x25de2e688c492eb 0x22c24bcc147088d 0x11f42ac48e991d2) (w 0x1a5c1e2497b8a7e 0x25f60de88ed063a 0x25fe2f580a70b11 0x2606129824d07a5)))) (q (q (q (w 0x1e0c2ff84a50c05 0x251607189448f07 0x260e10f84030cc5 0x128424f847311e9) (w 0x12407e48f586b6 0xd6c239849e930b 0xbae17782eb04c6 0x1f2046c08d0c9d)) (q (w 0x7fc47a464f8056 0x1a540a688b091eb 0x233c0e449878942 0x3f405f81e303ca) (w 0x261c3cc800f008e 0x32a023c39b03fe 0x2a40f281c98296 0x11e0ff8047012a))) (q (q (w 0x13da37dc6fb0c39 0x262e103898987e2 0xefa332c1fb0cc9 0x109c38b498d86d2) (w 0x11417589388e2f 0x13324c7c67b00ba 0xd1c39d49918e2e 0x444c883a49327)) (q (w 0x19842f684890c1e 0x135c4bb860a9323 0x1984307858b1322 0x249c4c749918232) (w 0xe940ff86dd0b9a 0x42c330854d1322 0x1b52493c1190c1e 0x6b426e46d588f6)))))) (q (q (q (q (q (w 0x10c4305860709bb 0x2646266898f884e 0x11ec2698011074a 0x46449385ed0cc2) (w 0x38c070867a924f 0x173410381d2932b 0x13bc177826a83a7 0x1842028409097e)) (q (w 0x8740708995063a 0x18b2030c5cd043e 0x6f40d9858b0d1e 0x183430481d300c2) (w 0x17ec25384ab0ce6 0xe94263820b0bda 0x249c08586610a9a 0x1d5430540618232))) (q (q (w 0x74e008871712ee 0x9ae0f180a90639 0x1532177c3bd0f7d 0x1adc4c844098216) (w 0x1224008866103a6 0x74e08c85ed0b16 0x19ea316c98f0021 0x12449c808d00ba)) (q (w 0x23d41758799008e 0x1332023c5cd03fe 0x198431680470d6e 0x11e08c806103a6) (w 0xbbc34a816f0541 0x12040ff86070c1a 0x17b402384e1090a 0x10240e9811900c2)))) (q (q (q (w 0x1d7428840478232 0x64c0cb81950c16 0x11c1d2405d8b9a 0x2361de88fc808f) (w 0x11c0b7c4af0bf5 0x11e08c80610b42 0x183c303805d0c19 0x17623e84870906)) (q (w 0x2212030c2f906cd 0x1d842ee41d38ea2 0x231430542a18746 0x198415086b709ae) (w 0xda437042a18b9a 0x11f4243860f0c0e 0x44023858b0542 0xfc430542a18232))) (q (q (w 0x1adc26b81ff09ee 0x5fc096879085d7 0xe8c2ee80590866 0x11c15080b10022) (w 0x18436942ef8232 0x1444030c0b10cca 0xbbc0cb81950c16 0x11c2e680110542)) (q (w 0x5241ea42a18232 0x26544c142ef82ae 0x4f43f144e18b9a 0x181a316c3bd027b) (w 0x19cc270862d0e22 0x164219810b0a9a 0x168400883a30bba 0x12ac30484a70c1a))))) (q (q (q (q (w 0x162c02385fb0542 0x3e406a44e18232 0x1c2c01481570382 0x2214188847108ce) (w 0x754425836704c6 0x144420b88650ac2 0x64c0cb81950c16 0x254c27040f98b9a)) (q (w 0x12ac306860901f2 0x442d082a1094e 0x3e608c80470bf6 0xa864a4865f0c11) (w 0x13862c5880d0c1d 0x138415088090c19 0x16421987f50c0e 0x17ec25783a30bba))) (q (q (w 0x74c3c642a18b16 0x5fc09681310c0e 0x1adc26b860b128e 0x16421985cd0542) (w 0x74e2c583a30bba 0x1ba430389490c19 0x18242c587f509c2 0x13ac30542a18cbe)) (q (w 0xa8435b84d706d2 0x74c112865f0c12 0xe8c2ee80590866 0x74e2fd80df095e) (w 0x181a150c7630c0d 0x794266813b08f2 0x252c175860f03f6 0x177421981d30162)))) (q (q (q (w 0x3e425780110746 0x74e08c80470bf6 0x162a02ec05d12e9 0x25dc35b805d00c2) (w 0x182c2fd83a30bba 0x17340ca8511032e 0x46402380f903a6 0xa406540478022)) (q (w 0x186441886880bb 0x17e207cc42d09c9 0x20520cac455039e 0x81c46641cf837a) (w 0xbae3a4861883a7 0xf3221fc43f0b11 0x3427943cd8912 0x7b42f444558016))) (q (q (w 0x25c06a45618b0a 0x19ce1f5849c8cc3 0x1b6c2f884810c29 0x47e08f85468d1f) (w 0x1192369c30b08b1 0x232232c4630d22 0x1e2c15346918f32 0x13942d946db882e)) (q (w 0x1c5e33585428dd3 0x129c3a4c9490b7d 0x1e2e4b385648ebb 0x1e2c3c8c4ab0b65) (w 0x1ca3c5c5b90b76 0x16e2039c2630836 0x87a3f1c58112ce 0x6cc234831d011e))))))) (q (q (q (q (q (q (w 0x4342a1823303b6 0xcac09884870b6a 0x12bc2cb8581014e 0x23e2d984a70b7e) (w 0x19ac404c10d0a85 0x1861958061101b 0xf741ef895f0b79 0x1842e088350796)) (q (w 0x129c2df808f076a 0x16d43b585b3095e 0x16e409884870862 0x602030c7e30b02) (w 0x16f416f83df1286 0x10c420885c10db6 0x16bc2c085b90262 0x23e2d984a70b7e))) (q (q (w 0xf741ef88650b79 0x17040bf83cb0326 0x16fc04783b5131a 0xe8c42785b3094e) (w 0x10c42da80610b62 0x16042dc8131090e 0x16042b2878b0fc6 0x262c1d24061808e)) (q (w 0x16d426a85bd0d6e 0x1444628506811f 0x14626a85bd0b5a 0x5d40e584df03e5) (w 0x5fc0c0892903b6 0xe8c2d880a700a2 0x15742db80bd011e 0x16e409884870862)))) (q (q (q (w 0x16d426886b70b02 0x146023856500c2 0x16b416d835b09d5 0x1eb43ad85bc80c3) (w 0xda43dd83c308da 0x1442da829b074a 0x159442785af0b76 0x23e02385b3008e)) (q (w 0x16cc2b280f90b75 0x23e023808f0d42 0x23c1d186870dd1 0x11c2b285bb085a) (w 0x3e636284cc811f 0x160407c84830e91 0x11c04780510eba 0x20d20bac0470b66))) (q (q (w 0x129c2d9417f918a 0x3e635080f88303 0x98c23487810561 0x18b43b6826d067e) (w 0x12bc1d285970586 0x16fc2d983bd0b5a 0x11c0ba80f90302 0x19e207cc08f00a2)) (q (w 0x100c3e2898301c2 0xef408685430cd6 0x129c25785bf0b2e 0x20d20bac5b30b5a) (w 0x133421385bd09ba 0x3e41d1868702ea 0x11c2b285b5011e 0x5fc2de405180a2))))) (q (q (q (q (w 0x16d402886b709aa 0x1a52028c0470b5a 0x10c43b1408f86d2 0x7fc44381e081f3) (w 0x10c423f889282eb 0x16fc2dc80470aca 0x24bc2b2417f808e 0x1dac04785b08397)) (q (w 0x23e028804703fe 0x7ce25789510b2d 0x7cc2b280f90b71 0x1dac2d880b10b66) (w 0x1440bf808f0b82 0x207c2df408f808e 0x12142d985650862 0x3e62dc83a30b62))) (q (q (w 0x16e42d884850395 0x5fe023808f0746 0x165c36e880d12f9 0x7ec0e5c5b3095e) (w 0x23c1d180f902fe 0x23e02380510b6a 0x1a54236836f04f1 0x5fe0ff898881f3)) (q (w 0x16d426a85bd074a 0x14404786b7008e 0x258c174872483e7 0x1f3a0bac17508e6) (w 0xedc36944dd82c6 0x16c426184c10b72 0x5d40d985b302fe 0x16d426a85bd03e6)))) (q (q (q (w 0x16b4028808f0d6e 0x11b40da44df808e 0xc3c26f85bf0d2a 0x5d40bf81ff0b76) (w 0x16d426a85bd03e6 0x16b4028808f0d6e 0x13bc11b417f808e 0xbb43e48869037a)) (q (w 0x5fc03084170782 0x13542de81f302ea 0x16b42da808f0d6e 0xe92030c051008e) (w 0x24b2047c0511296 0x12ac2b2842d1296 0x16cc0ff895d0b76 0x6f426e859682eb))) (q (q (w 0x1440ba806082ff 0xba434d4175808e 0x2354250847306b6 0x16d426a85bd07c6) (w 0x16f20dac1ff0b5a 0xf8c37141f3913e 0x16fc352881e85db 0x16f421385b31296)) (q (w 0xbb62b285ad05da 0x7fc17683bd01f1 0x23c0da81751296 0x23e0308051008e) (w 0x3e62d984e90b5d 0x6cc07c817f0b7d 0x23c2e086b711c2 0x16cc255856500a2)))))) (q (q (q (q (w 0xe3427640f9808e 0xe940fd80f882eb 0x3e602385bb00a2 0x16c42d9847b09c9) (w 0x16ec21680f90746 0x23c2e086b70aca 0x1b1444940f9808e 0x23c34f85bf0d6e)) (q (w 0x118447e417f808e 0x5fc1de8051036b 0x1440fd80f900c2 0x5fe0308051086e) (w 0x25a436e82a50cf1 0x159423084cd101e 0x17041d185b108f6 0x7ec2d985bf094e))) (q (q (w 0x18407c817f0d6e 0xa96023808f00a2 0x9ac0de804303e5 0xef41d185650396) (w 0xe8c2d8847b03f6 0x170407c817f054a 0x144030808f0d6e 0x1632021c0470b6a)) (q (w 0x164a023c48308fe 0x1872023c047122a 0x2012028c6190882 0x4342a540618536) (w 0x169c24785aa811f 0x80433840f98b46 0x181423e858882ff 0x7ce06b81048397)))) (q (q (q (w 0x9ae086811709fd 0xa9630e84ab0c09 0xbb630884ab0bf9 0xe362d381630c31) (w 0x10de2f281990a15 0x9aa26ec7890085 0x137602184dd0dee 0x15343c481090a21)) (q (w 0x80402186f709ba 0x4242a640438086 0x137e23d85e889bb 0x78e0f187e510d5) (w 0x13a62d0863b0bf5 0x39226ec4dd0a21 0x19c22c6c21f0d2e 0x4942de462d83ee))) (q (q (w 0x12bc2d4469f8a6a 0x44c29246c5894e 0x12a430146dd8232 0x148a254c6c50b3e) (w 0x1882371c52d095e 0x14da374c59108fa 0x15fa3a4c52d094e 0x1eea3adc589095e)) (w 0x6278c4e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516073564784185065478),(8,1425454),(22,954875284208885897),(27,792727552393306248),(32,914334090999971996),(33,15033811097),(35,133056343490679),(40,1053948423730757738),(43,117660227911766),(46,828746454143238289),(48,508965587872505873),(57,8670987644721400709314),(63,7674768884196946591880),(64,7969948304129068834952),(65,990895282651816076),(70,73450914551752541345341574),(71,10469777498),(73,116009685147786),(98,117660630597718),(100,117658213859393),(108,10469466139),(115,12483526811),(116,1117005969500332110),(118,117660227608662),(124,5030631862444568640833098671931448),(142,83572548182045),(143,927827291655487553),(148,1094498417932353582),(149,1085484072456175761),(151,1121530462734917785),(158,127008761372807),(175,8523269561548874842287),(176,132503634911407),(180,1058442681200525451),(183,123153557487675),(186,481938492550144029),(188,851243555451494426),(189,7158165463547868733606),(191,16174817433),(192,105561371598912),(202,136355683942519),(205,38689795687284129957158929),(209,106115489980561),(218,69823804974949733861089433),(219,12953551025),(228,828754150925975700),(229,136351656632410),(231,8966171565502290649262),(232,136905506619569),(233,136905372663961),(234,132506923434160),(241,7158165463548002771082),(245,1116998270905163831),(248,1116992773347090489),(249,10402054158),(258,100617059180686),(262,127008761127095),(264,8744301688622559010863),(269,6936818046012461760659),(275,74055672636498179599646886),(276,38690090848697359412887599),(277,1121523314298642585),(278,123159664312385),(291,100617260572822),(292,73753441168057331587858579),(293,8892326058356624605360),(298,1094503917571088582),(308,1094504467595583690),(309,10470162529),(311,8633923006042299809963),(314,963883583378350214),(315,1035941177416278150),(316,1099011914909532372),(317,22199143316502619494680201824810320253914600120465),(323,127008761258150),(325,136903225057464),(326,75263934283242612441890950),(329,8929061901822569136274),(335,131957100691567),(336,69521499345714030058520672),(338,136355146326136),(339,1062978719843991756),(340,128656686538890),(344,129207784546474),(352,74962330098708305973674178),(353,133605831139541),(355,869297543829381259),(362,1085495617529675970),(365,1085496717980852429),(366,1089999766509469807),(368,1080977169931051089),(370,594269251760900024081905549337),(371,2028478670243140771177216585777168),(372,1085484072456282306),(373,131957099815024),(374,128658296496230),(375,15503999161),(381,1121515618656944322),(390,1013429226861772953),(391,15705358563),(394,117661972979858),(395,73450951463264434129584322),(398,1094498968627724434),(400,133605831155925),(402,15704998011),(406,601709892007970333899510874306),(412,1008927826257715356),(420,9187564043776003080386),(422,1117015867252736089),(423,576525630670856271),(425,136905372827856),(426,495439944778072081),(427,96768768655499),(428,136902151209143),(429,1121515617918664857),(430,73450914556265487358607560),(433,8302030247994227081244),(435,977399330331181209),(447,7933054826979652026503),(449,4501487489728901668890),(452,132506923507913),(453,9187577556774378152130),(454,8855491099955487432747),(456,1013431425616593053),(468,846779546028187787),(476,75264598438093461523185876),(477,38689795678274733222780945),(479,16712098008),(480,16242229475),(481,16242262243),(482,124804368777350),(486,33249260510082084012220463),(496,127005875183766),(502,8929309628392195866825),(509,1094477526070608022),(510,136905574113473),(512,554659401781061525331895910442),(513,1058449279075721355),(516,123155772080193),(520,1121529913650462902),(524,136904768684209),(539,8855364976073895190575),(540,4464621031976145002543),(543,128655075270710),(544,16712081601),(545,1058448728716075162),(554,126456924520550),(555,36876591452328370083913778),(557,1094477526137757862),(560,1040432681274515591),(562,1099011914909302966),(581,1085496717376848066),(582,544999334170386520),(583,38690090871222506590363704),(585,4464621029226963206169),(586,9187564039927376847042),(593,1094503917571096746),(596,16241868923),(605,828762948562706567),(621,1581244),(622,123155772473440),(623,1117005965272211534),(624,74961665777177539824697440),(625,1085491219483205826),(626,576525630872313947),(627,1121520016837673154),(628,8264979084929233961056),(629,136905372819672),(630,481935743771074589),(631,121509458231453),(632,130307833077937),(633,1035908187906162790),(634,1085489020191482032),(635,1121523864993988761),(636,1089951383434608754),(637,1080944184179867760),(640,136905574113463),(644,657604719695413264),(659,684627416971264024),(670,495439392941662250),(685,1094478076094898330),(687,119302850756663),(688,9150512902143969075257),(689,132506990731457),(691,1094477525197996179),(695,576523981604839483),(696,102815746990234),(697,1089974476467519658),(698,792729752825897095),(699,1085463728873414798),(700,1094503917571219669),(702,119311374639250),(710,846779546229506194),(739,113811198918795),(759,47832514355250),(786,4353868498392762998809),(787,1121523866068074711),(788,126457662546031),(789,842273746773524627),(790,132504104657049),(791,131956831797359),(792,495422350444281873),(793,783720353071489158),(794,9150593986187708997784),(795,1053944579198673062),(796,38689795687281930933903377),(797,576525630872182843),(798,100617260687510),(799,12282380438),(800,576527830633816167),(801,11745239175),(802,6161744005855139651682),(803,15839617219),(804,954878033860771985),(805,1058448728514674830),(806,4058747597217511890986),(807,7674750854955567030412),(808,1044962120432017583),(809,136354878636151),(810,131955220668523),(811,616563962999745065610640253010),(812,136351656632407),(813,136353804632183),(814,136354878374007),(815,481917598943272974),(816,7969952807728763314312),(817,8965991420966902775942),(818,972878135094853777),(819,16175161552),(820,136905506832562),(821,103914385440826),(822,1121530463808848073),(823,963850593868234838),(824,16174817464),(825,136905574113464),(826,80273610948698),(827,707150362641645626),(828,864771402066083904),(829,1008886590141939808),(830,837749804301860922),(831,136904768684215),(832,123709890822338),(833,15100231758),(834,128105454166166),(835,963875885588340800),(836,819735405792378934),(837,126457662529583),(838,1040432131183337622),(839,133056343752823),(840,73450914551752541345341593),(841,846779546028261515),(842,136905506881720),(843,103366643826827),(844,1058448728581857446),(845,1121528813870252237),(846,1062978718233223343),(847,1080969473886650465),(848,1116998272918937664),(849,1117015865104982112),(850,1089988770453708864),(851,1085473625686343855),(852,136905506963634),(853,1089973376754573489),(854,136905507012824),(855,136352327802993),(856,1085496717913489553),(857,136355549806721),(858,127558852821167),(859,136354475802753),(860,132506654916783),(861,1117015865105063990),(862,453136230334535913870138818642),(863,136903694680241),(864,1121520015226888345),(865,1040432130981970062),(866,133053390217307),(867,15503745190),(868,136904701575351),(869,136904701427878),(870,927821796849270862),(871,1117019166458519654),(872,842269899086766219),(873,36876591447815424607707186),(874,544983388030165042),(875,106114617491598),(876,106115154436238),(877,132506923581646),(878,12886147169),(879,132505715417264),(880,136904701575321),(881,102264782938136),(882,1053965469784858720),(883,38690090871222504845148185),(884,1117024661198004336),(885,38690090848701209583083600),(886,4353949547791886106646),(887,4058765613814977445902),(888,1094477526070509718),(889,4058576456033222402062),(890,4353724365610353369110),(891,12953518237),(892,69823804902845401987997718),(893,9150639005139001606187),(894,4722911482202070376473),(895,1085484072389116098),(896,4058747597217444741134),(897,129207784136843),(898,129207784038539),(899,132506923581610),(900,75264635291046463315312792),(901,134156593750236),(902,644075223075119146),(903,136355885498585),(904,4058747597217511890958),(905,531455546046693401),(906,545000429789265945),(907,864795036599402524),(908,11745443982),(909,132504104698001),(910,132504104698039),(911,702641815480746012),(912,134155184119995),(913,100065759387671),(914,16175169744),(915,1103501219409182857),(916,85772108693528),(917,1117025764334338265),(918,35667370430758769427669039),(919,302093037177474007727421743159),(920,833230805940977686),(921,16712106200),(922,6530723924975274491984),(923,8892389116998885998786),(924,38690090848701209247350832),(925,517963990832963606),(926,4243215057748501389391),(927,136905506914492),(928,133603213631638),(929,133605831188693),(930,136905573982409),(931,131949650640955),(932,133051108515864),(933,1094498968359362743),(934,73449401725068866288173190),(935,4501523518525920698394),(936,127007620407462),(937,1099011915513651410),(938,549504033309442113),(939,50583642390587),(940,132506990739649),(941,102266796204086),(943,4243233079294843084879),(944,576527830432210991),(945,576527830633791591),(946,1099011914909311159),(947,12953297049),(948,132506654998704),(950,15503999174),(951,133606435250374),(952,517963990832963609),(953,4353827965996116664345),(954,1121529913046384852),(955,414381198463688733),(956,4353949547791953354777),(957,1085463728604979342),(958,136905574031573),(959,576527829895405623),(960,73450914385104509913620614),(961,16242262139),(962,1058470171071824010),(963,869297544366366874),(964,12953264273),(966,1121528814205984976),(967,1099008066551611586),(968,105561371533376),(969,70424282919606135317782607),(970,12953518225),(971,576527829895536727),(972,12282175623),(973,136904701575361),(974,1094478076094660755),(975,990894732896010387),(976,106115422945437),(977,106115422724249),(978,12953452697),(979,4464643520833666621462),(980,1121529913986072764),(981,127005405601962),(982,1121530463808970968),(983,549489738181656635),(984,8670843516337842946223),(985,132505983910093),(986,616564265231199967617458257975),(987,4722875442960026763343),(988,100617193570454),(989,136904701657304),(990,8634112124787297796143),(991,136904701657271),(992,58639691477378641496760458),(993,70126220951341723301773506),(995,599219805427435369604599210075),(996,136905507045596),(997,113259361722383),(998,873796744135131270),(1000,36876591452328371157786706),(1001,8966135548799832473746),(1002,8855473078960982540406),(1003,1116972981198831736),(1004,8375371313497647243346),(1005,1040432681274695830),(1006,83569394008129),(1007,133606502310101),(1008,8634085135073625366571),(1011,62265952296756033513513011),(1012,134702188167317),(1013,1053922586415644778),(1014,1099001468609331356),(1015,94018714427538),(1016,6936818042713121456274),(1017,8633918497494601515146),(1018,463901001410535438),(1019,549489186345279538),(1020,4501487489178541875226),(1021,576527830633791575),(1022,9003092100538791796940),(1023,2028466291749516060052333485285386),(1024,1117023007769755754),(1025,132506923622576),(1026,62127709175825),(1027,8523413693231168536719),(1028,105563586043968),(1029,128654538793103),(1032,508942495175229454),(1033,132505111306416),(1034,1053945679448522926),(1035,1094501715594895510),(1036,414381199000559645),(1037,129757137608891),(1038,8670978634769205428320),(1039,576525631207882843),(1040,8486511180284925698087),(1041,8744333213820420685904),(1042,1121528814205796553),(1043,576525631207882859),(1044,576527280475324507),(1045,4722875446807444717585),(1046,48384350765111),(1047,549504033309335631),(1048,7158183480145401471146),(1049,105562780737600),(1050,15033958544),(1051,36876591452328370553708631),(1052,16711876821),(1053,16711950549),(1054,576527830231138391),(1055,106115490046105),(1056,869297544701911193),(1057,10201342042),(1058,604188189162989173466075062346),(1059,1085494518957662409),(1060,132506990485703),(1061,132506990485680),(1062,136905574121649),(1063,927847080649941007),(1064,8929021365024385925136),(1065,136355684122812),(1066,8523413693231168536710),(1067,8486466149785069477952),(1068,1094503917638443174),(1069,12416573610),(1070,599229476871020902566990135449),(1071,101716571013262),(1072,1116976276981891161),(1073,8892375602350840627376),(1074,132506923630768),(1075,968374537145409671),(1078,8670987641421523443850),(1079,1058470170803527855),(1080,16711688368),(1081,134156526633148),(1082,12953542832),(1083,123709286932626),(1084,1053965466362183771),(1085,96218677125255),(1086,1013426478418247825),(1087,96768768532615),(1088,136905372827793),(1090,1062964424447901884),(1092,130305953226799),(1093,8265100726655300206736),(1094,8634116660276386717862),(1095,128655344214191),(1096,106115422945456),(1098,1085497268139327673),(1099,136902151200944),(1100,128656685883470),(1101,4243246590093725286470),(1102,1094503917571219657),(1104,1040455770481934478),(1105,4464643552723530899515),(1106,7896161342680993431751),(1107,9150422813659485626426),(1108,12953510064),(1109,12953510063),(1110,1080981022584717456),(1111,106115490054319),(1112,1089973376754573478),(1113,1089973376754573487),(1114,101167352111254),(1115,972895729361297543),(1116,990895282651824272),(1117,15637799054),(1118,70729244573705742060314688),(1119,128658095595687),(1120,58639839069350577686372486),(1121,9150548930944343949422),(1123,1053944579668443311),(1124,8596714223584733315110),(1125,101167351849095),(1127,136905506619559),(1128,1099011914909589718),(1129,1062978719843827886),(1130,1121530463808970936),(1131,4501523517975896342554),(1132,8265105178570498179094),(1133,101167352135855),(1134,8265118742702674083991),(1135,846779546229465235),(1137,8892389116999019921579),(1138,7121289990348647784615),(1139,136902151209135),(1140,1089995916877168823),(1141,1094478076094898346),(1142,1094477526137757831),(1143,8634121186418619629703),(1144,136904030462136),(1145,136903694819512),(1147,824254950485901447),(1148,8670987630975357599883),(1149,1040432681274720431),(1151,100617059246230),(1152,8486430115490425069607),(1153,131955220668463),(1154,136905507012792),(1155,486447588594638895),(1156,1008919573410086987),(1157,517946946456313882),(1158,72846304045474638944862402),(1159,481935743771074619),(1160,106115422896298),(1161,134156257861819),(1163,117659959230487),(1164,517946396499173398),(1165,549505682912428129),(1166,8117486230120816607376),(1167,132505111437488),(1168,15033565209),(1169,544998782938046489),(1170,9150674997644418801715),(1172,531472588544073766),(1173,4722875425365692973103),(1176,569517707998579937309006938246),(1177,133055269232695),(1178,128656685785135),(1179,136355549028417),(1180,114358941237388),(1181,106115490046127),(1182,1099011913835569335),(1183,463918595744325646),(1184,96768768458887),(1186,7896048723000072126550),(1190,8596759261228730548271),(1191,1121530462734844057),(1192,1094477526070403222),(1194,12953444505),(1195,770182610516664346),(1196,75264672189037659263541393),(1197,117657945423901),(1200,127008761061542),(1202,55011880753144454724640796),(1204,1089998115900424375),(1205,50031806079026),(1206,75264524615080672010715312),(1207,4501523500931586908202),(1208,1085495067438227601),(1209,1053944575976980590),(1212,132506990739623),(1213,1116992773615968284),(1215,117659958722583),(1216,15571148995),(1217,601709890642780653209114591366),(1218,8117490716677812420753),(1219,1121515066954809527),(1225,977344347165614102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec2e0846d0a01 0x140624286a50b72 0x5dc352c0430db9 0x8d426d475d874e) (w 0xfac48288b08ed7 0x1394299478b8276 0x43428e44e58a5a 0x105c2b147c58226)) (q (w 0x5dc02187c48f9f 0x7d412047e3874e 0xe0e25583828fcb 0x1d743f182350fc9) (w 0x147409184fe8ebb 0x21404c411d823a 0x1f8e0d488708247 0x203608b811309f9))) (q (q (w 0x1762338c1f50ce1 0x11ec2f544df89be 0x11ec2a4480f8c0a 0x46c2a348698ab2) (w 0x11ec310486b8a52 0x46c2aa48838bea 0xfd41bc48878a6a 0x224e48286950642)) (q (w 0x16aa44fc41711a5 0xf12462c5a308f2 0x1852466c0b3016a 0x188a470c47708f2) (w 0x2386470861708fe 0x23d630f84770c41 0x176a377c0590ddd 0x169a47ec59b095e)))) (q (q (q (w 0x36c2cf47478e8e 0x249e09d8960922b 0x1522020c0410825 0x1812496c551090a) (w 0x1872497c5fd08f2 0x734391494388f2 0x189e1f586268e47 0x24a246fc08911bd)) (q (w 0x11ec37349298912 0xcae19585008dcf 0x1cba1e6c42f0799 0x7041244501894e) (w 0x1cbe12f896c8493 0x1b124a3c1fd130d 0x7f43c546c58f8e 0x1f1e219817c8f17))) (q (q (w 0x14023fec4710ff9 0x95c39745018912 0x222e12f888a8e5f 0x2526286847b0a35) (w 0x143a454c1a91151 0x118a4a5c505095e 0x1aac122495384a2 0x257e08784fe92bb)) (q (w 0x257a4b1c1070aa9 0x1a62394c729020e 0x10bc2f246998266 0x57a4afc6290c26) (w 0x17724b3c1410d8e 0x13724b6c607085e 0xd2c246426b84d6 0x13764b185348697))))) (q (q (q (q (w 0x181a4bac1070a99 0x41c2ab46418c82 0x6740af49778a6e 0x7dc122415f83ea) (w 0x261e21585e092fb 0x26262d184af0bf9 0x12b62d084ad0c11 0x1f924c5c0dd0705)) (q (w 0xed432247e58462 0x5a602d81688c8b 0x26362a8848d0aa9 0x16fa4c7c6410c15) (w 0x18f431549918e76 0x217c22d462b8376 0x59411180390266 0x1e442dd463d837a))) (q (q (w 0x217e0ae88108f23 0x26562f384a70bb5 0x265e2cd863b0bb5 0x19f633e84af0ce9) (w 0x16ca4ccc0950195 0xc44233499b895e 0x266e4cd85968623 0x16ba404c1191011)) (q (w 0x4642dc499d8232 0x19e608c8678933f 0x18124d0c1191335 0x1faa4d1c5ab095e) (w 0x3424d2c4f30852 0x16ba142c2850512 0x261c308428990ae 0xfcc016829490af)))) (q (q (q (w 0x10a421785e2930f 0x49427e485790ae 0x4642d84127824e 0x26a60a7818e934f) (w 0x1e3e12e841b0f1d 0xc424d5c3f50cfd 0xc4c234431188e2 0x24624d7c1bf135b)) (q (w 0xedc44d49b183d2 0x26d60b287189367 0x1f4a4dbc5d304c5 0x26e61298251001a) (w 0xa9a4ddc2250475 0x11f42c749bd882e 0x27060f58580937f 0x270e32a84250c31))) (q (q (w 0x16023e3c1630f8d 0x1c4642785b90e22 0x13fe08a810b09fd 0x17824e2c47d069d) (w 0x1eba4e3c5e908f2 0x24243ab49c9860e 0x248429749cb8c12 0x26742ee480d901a)) (q (w 0x267608c85ba9243 0x4642d949cd8c12 0x2746088852e939f 0x272c2fd49d38b6a) (w 0x275e085854a93ab 0x27662a181070a49 0x14724edc10b0aa5 0x1f742d949dd8222)))))) (q (q (q (q (q (w 0x26fe4df861c8fbb 0x49c29781210a21 0x16bc21585ba8243 0x1fde0d987f6824f) (w 0x3a4efc1630a79 0x17ea0dfc05f037e 0xad427a49e1939e 0x16bc21785b889eb)) (q (w 0x1ece15a87b293c7 0x24c24f2c2a10c1d 0x19fa498c0050112 0x11e42dc49e787e2) (w 0x270c2f149e98b82 0x195626685e38caa 0x1d74455c8ab0021 0x262c2aa49c38c0e))) (q (q (w 0x121c2c8498b8c32 0x1afc43849eb8c26 0x42c4ee46bf8406 0x27b623c861293bb) (w 0x1d5a4f7c19d10e1 0x1774304829b070e 0x27ce105897293e3 0x142a4a1c9430c21)) (q (w 0x16ca4fac5af022a 0x16f24fbc60509a6 0x1dda357c6af126e 0x1dde304854d1212) (w 0x102640484090b69 0x242610583250f5d 0x24de2ee842b0c11 0x10c47fc0b111fd)))) (q (q (q (w 0x27b431049f9873e 0x16c0cf807493db 0x2ac0578679008a 0x9b44848307068a) (w 0x1b7401580430812 0x27ee1cf88351396 0x3324fec1a71095 0x19924ffc0950156)) (q (w 0xc1c4ff87d30162 0xac4fd830f1212 0xe1c4e586dd09de 0xe7c20488350416) (w 0x82c192891a8ccb 0x10ac1cf85fb0c0a 0x19944f045ff8bfe 0x105c4254665873e))) (q (q (w 0x27ee4b682a09097 0xef415c82c30739 0x27243a94a01862e 0x12bc1c383170962) (w 0x1adc30789fb1407 0x27ee33284af073e 0x27ec502c39f0bf5 0xce612e833893f7)) (q (w 0x19e2503c4af0f5d 0x27a42664a0980b6 0x105c4fe49e9895e 0x282e258846493fb) (w 0x283618b83bd13f2 0x28344af811913d1 0x273c36e804313fa 0xe6c1cc826313f6))))) (q (q (q (q (w 0xe7c35b88350812 0x16f21ccc20b0cca 0x18ea332c4d509b2 0xefc1cc49e993d6) (w 0x27ae48780e88733 0x13442f4890f00a1 0x243e4ea84d10c0a 0x27ee2f484cf0bc9)) (q (w 0x27f630e84cf0c31 0x283630284cf0c01 0x283e2ee84d10bd1 0x1822284c1090a11) (w 0x440b186fb09a2 0x13442fd4a118416 0x72c4174a138c0a 0x18ea417c5fb0c02))) (q (q (w 0x146a50ac6b31206 0x18da50bc4cf05c6 0x70c044834507a2 0x13d41ce87430622) (w 0x3a21e8c39f034a 0x1a8c4df897b02ea 0x243c0478a1993e6 0xf44008893513aa)) (q (w 0x82c21a839f070e 0x1f4c498846887a3 0xce410583d1061e 0x6bc13543d1873e) (w 0xf4418d839d09ea 0x70a1e8c39f0732 0xe7418d83111262 0x82c1e88a010f66)))) (q (q (q (w 0x246a1e8c39f0672 0x286430285fb0396 0x1acc10583250bc6 0x1974359863a921f) (w 0xe7c4878a0112be 0x23e04785fa9263 0xf44498c39f1262 0x8d40d2824287a3)) (q (w 0x119a50cc39907a2 0x2dc04485630962 0x9b41a283d9003a 0xf961cf804307ca) (w 0x12c404488490689 0xc3c23187d308d2 0x28644e484ef07ca 0xc941e88399070e))) (q (q (w 0x72c2ff43e58416 0x20321f2c3e50bb6 0x1acc4f945638346 0x27ac4df45ff8bc6) (w 0x20bc2ed45ff8bfe 0xe1c19283e50bfe 0x212a1f2c39f0416 0x25542b145ff8356)) (q (w 0x212611a839f105f 0x197418b83bd1415 0x82c4248011142a 0x17fe27785ff073e) (w 0x210a417c235105d 0x17fc2fd882f0086 0xe7c1cc83d107ca 0x1d0c0af830e87a3))))))) (q (q (q (q (q (q (w 0xe7c0d284f5073a 0x443ae89d487cb 0xe7c1c383e509eb 0x25ac3ae85fa87cb) (w 0x7d40a6817b0022 0x6bc11281b310ca 0xe7444588850622 0xf943d984170e4a)) (q (w 0x272a1f2c39f0672 0x1d0e1c3839f0f8a 0x1d0c417c7c50bf5 0xe1c27a839f11fe) (w 0x1acc4f244f5873e 0x1f143a1c4af12be 0xf9427a8a0111fe 0x210e1cf839907a2))) (q (q (w 0x210c008875d0e85 0xf441f284f51402 0xe7c047839f0732 0x13d611a871c87cb) (w 0xf4238ec75d1395 0x13d61cc83e509ea 0xf443a1c83f0ac5 0xe641f28235073e)) (q (w 0x210c38e80109087 0x1c761cf83d1070e 0x270a3a1c2350e85 0x1d743078a030ec6) (w 0x1c743a180111206 0xe641e883e5095e 0x1c761cf84f50d66 0x17ec30088610f6d)))) (q (q (q (w 0x13d4359871d0bb6 0xf441f28235107e 0xefc1cc8387073e 0xd7e1af86808733) (w 0x190208fc11f0b5d 0x1edc37443d1913a 0xeb420443e581d2 0x22744c744f58732)) (q (w 0x1adc30789cb0712 0xeb41c386dd095e 0x13d41cd836709de 0xe641d689e10732) (w 0xe1c1af87768713 0xe5c4f844f58732 0x1ecc24544f589ea 0x12bc50082a08c83))) (q (q (w 0x182c21286b30c1e 0x13d41cf85dd0c82 0xf4427742a18732 0x1904359860b0542) (w 0xe6427a839f0c1e 0x69412542a1895e 0xce41be83890086 0xe6418f839d056a)) (q (w 0x243a125c2a1074e 0xdf4125804311fe 0xe9c1cc831f0672 0x1c6c406424b8542) (w 0x92c15083a7046a 0x92c1cd83670712 0xf9426643d18732 0xe9c35985e3095e))))) (q (q (q (q (w 0x1d742b1801087cb 0x8d41b383d107ca 0xd1c1c3824b0736 0xa841d383890732) (w 0x10c47f89308497 0xce41ce837d0f66 0xa841d38399063e 0x1d743a1801087a3)) (q (w 0xe9c12583d10bfe 0x23a125c3890542 0x23e1cc824b06be 0xd9c29681130bf5) (w 0xe641af808f0736 0xd843bb408f8496 0x118c18389088497 0x11b41c3878d061e))) (q (q (w 0xc7c1ce82b9056a 0xa861cc808f06c2 0xeac08f82df0d3d 0xda41a382a10cca) (w 0xe1c1cc808f0496 0xeac16f8886823f 0x262c2f242a190d6 0xc3a150c2a109aa)) (q (w 0x110415042df87fa 0xd1c1c3824b023e 0x47e1cc808f06d2 0xda4296811b0a95) (w 0x23c1b0811f0bf6 0x23c1b284ef0732 0x37c4ab411b8732 0x20bc11284af081e)))) (q (q (q (w 0xe743f682b9055e 0xda42368361063e 0x13bc08d8399011e 0x23e1cc808f06ca) (w 0x12c420583830ba1 0x172c2e2846301be 0x23c1298251049e 0x27744ec408f870e)) (q (w 0x167c1c384ec8237 0x23c2a085a50b36 0x92e0838528823f 0x1c042c042a18a8e) (w 0x1d321afc84f0b72 0x50c2ba43658752 0xe0e070800e86cf 0x198c3f9438981c6))) (q (q (w 0x51405a86f08733 0x156c01f8382828b 0x4642d0439b91d6 0x197426643ab8b2e) (w 0xf9607083c487a3 0x24f409d83410de1 0x13d609b86ca87fb 0x50e139814307b5)) (q (w 0xd961d4838306c9 0x17742d781250a51 0xf9607183e48707 0xc6e18d83231279) (w 0x148a191c3230e65 0xe7c1d545638226 0x4342a04575811e 0x23c1cf85a10bff)))))) (q (q (q (q (q (w 0x68c02185628c83 0x190411a81170a0a 0x23c1cf85a10aea 0x19063a284ee8a0b) (w 0x198a34fc34f0b75 0xe7c20446e986ae 0x18041a786188e03 0x1d0e08c860e8e3b)) (q (w 0xd923a6c1190b15 0x27423bbc2330c86 0x20d43bb80430232 0x1dde3808505072e) (w 0x1a8435b81271179 0x20c40cf8832824f 0x16d409386a502ce 0x8cc1cb87770b66))) (q (q (w 0x14b2093c5050e02 0x2442350c5330956 0x136a352c2310fe2 0x141409387778462) (w 0x59c0ce8830824f 0xae420547b38462 0x1ede161839d055e 0x14423f8c14f03a1)) (q (w 0x17ec304860b00c2 0xc8e18f83228a23 0x1fce1f888951209 0xe0c03e811d0a21) (w 0xfac482814f02aa 0x1ccc19b8463061e 0x12dc15a82bb0fe6 0x11b419187ed073a)))) (q (q (q (w 0xda4399411d873e 0x476093846d023a 0x85c39983370cd1 0xe7425b82af081e) (w 0x1df41cf846d0fda 0x49c2368505023a 0xae417d8732823b 0x11b4282811d1226)) (q (w 0x49c2368641024e 0x3e646280f8823b 0x23c08f83970755 0x156c3f788ea823f) (w 0x49e4d78765096a 0xfe2ad803f11d5 0x1bc41a188cd0ed9 0xff215ac1410c7a))) (q (q (w 0xaee0de8697096a 0xe6440b80b301c9 0x3960a282b50576 0x47c072830f024d) (w 0x219c0b840e5823a 0x8cc1cd88eb007e 0x47408f81bd01ca 0x5ac4668740807f)) (q (w 0xe7415c82af081e 0xe7c08e831b0f6e 0x2d409c86f081cb 0x15d407282330736) (w 0x158a01fc11d007e 0x16843ae801111fe 0x396047811d073e 0x47407287e5007d))))) (q (q (q (q (w 0x39626889c4807f 0x1734072840b0ba1 0x12c423685d7073e 0x16643a584630d12) (w 0x3412785cb0b8a 0x94c00382510016 0x188a01fc08f007e 0x792047c47d0906)) (q (w 0x64208ec13310b6 0x6ec0ef800f002e 0x49e00b88f6823f 0x4e626a84410c3d) (w 0x51639783ef0831 0x20e413142af86e2 0xad61a985d5083a 0xad4273841d06a5))) (q (q (w 0x138a157c5d5055e 0x4215ac5d51076 0x63400842b99352 0xabe15a82ae8577) (w 0x98c15ac25312a5 0xbee3e4846d083a 0x76a18dc25309c5 0xdc417d43238262)) (q (w 0x11b433682fa8707 0x11bc39943838706 0xe0e157838306d6 0x5121ccc2670669) (w 0xad41c9868109ce 0x17bc2c2414588da 0x5141c1439d8bb2 0x5340c54145855e)))) (q (q (q (w 0x5f6262817c855f 0x1021fec2310ae5 0x1b84023404182ce 0x23c4998369039a) (w 0x12de202885a88fb 0x141623e81110a6d 0x16fc023879b011d 0x1832023c1cd0a0a)) (q (w 0x23c02383610226 0x11e23e85371266 0x1a3a047c2f50d35 0xdd437041cd873e) (w 0x9d21b0c1110a6e 0x13d41b887db003e 0x146223ec6c903fa 0x1b0429b88a9021e))) (q (q (w 0x11c2c983610b7e 0x7a411d41cd839a 0x7341cf81948477 0xd860218536839b) (w 0x1d7400888911165 0x73430680470b26 0x18343ae8011033a 0x11c2c981f9039a)) (q (w 0x57c47045058b7e 0x1d7400885d50a0a 0x183402385930b7e 0x11cc3d64047839a) (w 0x183408c804682bf 0x7362668047839a 0x412282c7610bcd 0x4542df451180b2)))))))) (q (q (q (q (q (q (q (w 0x158e05381048ab7 0xeca1b0c12506c1 0xe843064575861a 0x134409c86228c7b) (w 0x6742ad85188273 0x12a43c18699033e 0x49609285368ab7 0x19062ad875d0af5)) (q (w 0x25c3cf87990d89 0x8cc1cb857510fa 0x4542ab85370a32 0x1ddc2df810b0222) (w 0x1e0c20d86410c1a 0x180e2ea84a90c06 0x19061d689ab0d01 0xf021b0c3610c19))) (q (q (w 0x1e0c15389770456 0x12fc1c983970d02 0x175430183a110a6 0x42c2ab84a90466) (w 0xb321b0c55b06c2 0x59408e42cd80a6 0x6ec0438222823b 0x180e23586e68447)) (q (w 0x16e219ac2650669 0x1d742da4669891a 0x1a663a785be8cdb 0xe841538393097d) (w 0x21b41d480408d37 0xe244c140418742 0xcec1ec87108d8b 0x128414582e906f2)))) (q (q (q (w 0x53c23980110086 0xe2c0c981470342 0x1adc26283f1088e 0xba62da86650b5a) (w 0xa2c0f2804311b9 0x279c0a381a108e6 0xba4223838b03fa 0x19942d686b707e2)) (q (w 0x16d433283530b6a 0x10c09042e98d6e 0xfc444084470342 0xba426c84d70c16) (w 0x213422541218d6e 0xd6c0e942e987e2 0x10744e885cd06a7 0x4842da84d70c16))) (q (q (w 0xd4c36e438b8d6e 0x199426c841d0b5a 0x48635b81210716 0x12521a4c3f10691) (w 0x141a1a4c349075a 0x16b408783b310fa 0x11cc0838543072e 0x15921a9c1210e66)) (q (w 0xa6c4838905111e 0x8cc18785bb07d6 0x9e420a841b0cd6 0x16cc3e4846d0e7e) (w 0xdac08385431322 0xd4c1a383ad09ce 0xe7c2d885ad0142 0x4841d085af0b66))))) (q (q (q (q (w 0x102c15683b286a7 0x226c1db85bb0836 0x16fc1e0868104c6 0x20e423683dd07ea) (w 0x1ccc25085b90512 0x14941ba82070dc2 0xe7c2d684c506a6 0x1bfa1a9c1210742)) (q (w 0xbd612e826105ea 0x16fa1c5c2d50e6d 0xed41c587df106e 0x130420b82f5054e) (w 0xe7c2d885ad0986 0x1abc09083a10b66 0x1f442dc449586a6 0x16b426184c10f86))) (q (q (w 0xe7c2d8830b0742 0x26ca26cc1210b66 0xf741f385b90512 0x11c42df83c309b2) (w 0xe7c1d084c504be 0x16ec1a986af0242 0xb3226cc46b092a 0x6b414a850704ca)) (q (w 0x13141f9886302a2 0x11ac24a85bb0536 0x138c1d085af0b66 0x16b41a986af09b2) (w 0x136427186ff0242 0xd4c35785ad0242 0x37c06d8716859b 0xc2c42285be892b)))) (q (q (q (w 0xa6c24a8385060e 0x1c2c25e84150b76 0x131426082cd0972 0x16bc2d9839f0b62) (w 0xd4c35781210742 0x53c040811a859b 0xebc1f9844b02a2 0xb341cb838f0d02)) (q (w 0xd4c35781210b5a 0x141c0878524859b 0x112c20e81ad061a 0xd4c35785ad088a) (w 0x125609082cd0762 0xc3c39e83210b7d 0x54c2dc86ff03aa 0xec424a83e707e6))) (q (q (w 0xd4c35782cd068e 0x16cc1cf85b10b5a 0xb3609083a10b5e 0xc8626184c108a5) (w 0xc844c083b708a9 0x17242e585d10616 0xfc41c18349000e 0x243430b4353873e)) (q (w 0x11d4190825f076e 0x11ac227830b0786 0x146a1c1c5f90bae 0x218c0d68495822a) (w 0x188c238826307e6 0x175c40086050706 0xe7c20e841706a6 0x12fc26b84d30742)))))) (q (q (q (q (q (w 0x1f0a1c1c4bd08d6 0xc841db861307d6 0x107c30c83c304ba 0x17d430f830b0ba6) (w 0x130c26086568643 0xedc1cc8612876f 0xfd433f8591014e 0xc8420d84e7136e)) (q (w 0x1cfc239861f0616 0x18042e985e50bea 0x12f423583830d5e 0xe841cf84c3097e) (w 0x4841cb82cd09ae 0xdd43b885348643 0x14042c88947068e 0x169c235846d0c3e))) (q (q (w 0x44429a43838c02 0xe0c39983750733 0x31416684d70d5e 0x1cca1c1c121073e) (w 0x76a174c2e90762 0x165423280a7124a 0x18dc0968133117e 0xa6c48380110342)) (q (w 0x130c17488010bd2 0xd221dbc4150742 0x27da1fac5ab0b32 0xfd41db85cb0692) (w 0x31426b870b0972 0xb342698383073e 0x172c1a443b78242 0x111c1d8841887eb)))) (q (q (q (w 0x12cc20cc3f1088a 0x1124180849489b3 0x165224ac4d302a6 0x11c431188b10a02) (w 0x111c2718147029e 0x18142d58495088a 0x11ac25984d90bae 0x8cc0628383076e)) (q (w 0xb34269839f0642 0x1562190c121072e 0xede26983838216 0x125614d84c111ad) (w 0xc841db84b305d1 0xeda174c121059a 0x48416683210832 0x1d7c3f542e985d2))) (q (q (w 0x17242e2869b08aa 0xf74003800b001a 0x1e3422286810782 0xe7c25f83af104a) (w 0x174222ac44f0742 0xf741f786810ebe 0x105c1d684b10936 0x125606d849489a7)) (q (w 0x105c25e846b06a5 0xd4e1db814508aa 0x1eb430884950aa1 0xd4c1d684b109a6) (w 0xedc0a28455082e 0xe7c2e48348828b 0xe842e2834886a7 0x11540a283f488ab))))) (q (q (q (q (w 0x4841db82e906a6 0x1552090c321059a 0xc8409081458216 0x2602090c2cd09ae) (w 0x7c44e042cd87c6 0xba632385d083e3 0x1f0a190c4e30f19 0xede1f183539302)) (q (w 0xc82164c2d90591 0x484266415f82be 0xf8e21486088643 0xfd620b86471109) (w 0x115620582ad054d 0x5c420b892b0bc9 0x17bc0d9821d0d2e 0xe7c2ec89590ac2))) (q (q (w 0xe5c11984bf097a 0x15ac09085850b8a 0x14a411c89f51242 0x125608585470222) (w 0x179a269c7970bc1 0x11be24d846f107a 0x11bc26bc4df0999 0xe7c2ec89030762)) (q (w 0x25341d085c510fa 0x11be1d085e505b2 0x15ac1ec836704e9 0x133226cc90312be) (w 0xe7c26f85659132 0x1782308c3a113f6 0x1f7c1ae84150dd6 0x184426684a70bce)))) (q (q (q (w 0x55c0a4814f09b2 0x97c2ed85e505b2 0xe7c26f85e9115a 0x14a226cc3a113f6) (w 0x16bc01486118222 0x1252309c24502b6 0x11c422d84bd044a 0x11bc47e84a70bce)) (q (w 0x6a40cf85af0022 0x176c1d786130326 0x13641d089fb115a 0x14a4330854688df) (w 0x52c24ac1110216 0x11bc0a382450b5e 0x11be26c83a10762 0x54c12284950b5d))) (q (q (w 0xec426c846f02b2 0x1584494446f8742 0xf4a24ac1410b0a 0xb0226cc7c30506) (w 0xc1415b82ad04d2 0x11bc09b887d0ea2 0x240c2f1895f0ad6 0x179a309c3a10b8a)) (q (w 0xef42b24657903e 0x184c4fd85db0cae 0x195e1d0839f09be 0x137c30989fb0ac9) (w 0x27d2332c3a1073e 0x54c177887d048a 0xe7c32b84d908de 0x115226cc3a10b8a))))))) (q (q (q (q (q (q (w 0xb644fd86651046 0x13642f083df0c26 0x195e1d085e90bca 0x216c0b3863b0b35) (w 0x137c12283a10bb6 0xc3c30989fb073e 0x195e1d084d90cae 0x27ec32b86390b5d)) (q (w 0x17841ef861305b2 0x142c2f485e509b2 0xb644fd87350742 0x17942f083df0c26) (w 0x18e626c83a10bd2 0x18e400884370879 0xf7c30982d913f6 0xe842f485e50bc2))) (q (q (w 0x11bc43e443789b2 0x10de1d085c5086e 0x10f61d0839f09ad 0x5a40c586450f09) (w 0x16bc0cb856b02ce 0x10f447e889910ea 0xe7c26f85e907be 0x1eaa237c1930742)) (q (w 0x16bc0cb856b02ce 0xe8447e889910ea 0x4b424a44d78326 0x2a605483e0892b) (w 0x4b40a089290b09 0x178426b84cc87c3 0xe841cf84df08de 0xe3c258827888df)))) (q (q (q (w 0xef41cf83a1062e 0x11a410b869a862f 0x1db4452841b0562 0xecc44e832d0af2) (w 0x129c2f383bd062e 0xe7c21e88fd1132 0x10dc4fd85db0b8a 0x92a158c3a10bc2)) (q (w 0xe5c340854704f6 0xe841cf85c5075a 0x11bc39c82b0865b 0xe844fd85e90bca) (w 0x5640ab80808563 0x10dc083832d0a52 0xe5c2a3838f075a 0x176c40f85e70742))) (q (q (w 0xe844fd839f09be 0xc5c2b2432d878e 0xcb42f0881f0bce 0xe7c26f85db0b8a) (w 0x137c4cb83a113f6 0xcb61d089fb073e 0x29c29489510b09 0x16ba1e3c09d0142)) (q (w 0xf1c199446f8ac2 0xa0413f84cd11fa 0x176418585e709be 0x9fe1d085db073e) (w 0x11ac1de848d0bc1 0x180a140c93d0e96 0x17a4294858503de 0x1c8408885ae8667))))) (q (q (q (q (w 0x23f444c82810666 0x15d42948351087a 0x179c13f82e70556 0xe9c183830b0612) (w 0x176c2e185df0b8a 0xe841cf85e90bb2 0x157c1d9406f80de 0xe841cf85d90b0a)) (q (w 0xa8e151840e84ff 0x116c0f18147006e 0xecc20d80c10186 0xe842e28575048e) (w 0xd441984037837a 0xf1c13f80370a52 0x23f444c84a70bce 0x137c2f485d90bb6))) (q (q (w 0x1bc26683a1073e 0x137c2f282b1065a 0x10dc1d089fb073e 0x4241cb8546806f) (w 0x30e084854680df 0xe8401b806f0a15 0x27ec26f899680df 0x15920f1c3a1073e)) (q (w 0x137c11984bf0836 0xe842e2830d073e 0x1bc0f180c30766 0x142c21b89fb0a52) (w 0xcca01bc3a1006e 0x11c400283150502 0xe5c11984bd0d8a 0x171444c84a70bce)))) (q (q (q (w 0xe7c2f485d90bb6 0x41c2a384cd0742 0xdc05e8351132e 0x137c2f485d90bca) (w 0xde1d089fb073e 0xef43c2813711f1 0x27d2037c1670742 0x59c0c58841033e)) (q (w 0x151c06d8104817b 0x2f602785db017a 0xed405e809d0d79 0x59c3618141100e) (w 0x2f62ed85d90616 0xed436981f30fcd 0x137c325804f100e 0x161405381670bce))) (q (q (w 0x4dc2b541e38bb2 0x2f40f1895f1206 0x1bc2f389230a52 0x137c2f485d90bb6) (w 0x257c2f184c9073e 0xe8401b89030ad6 0xed4403819080df 0x85422c812d02ba)) (q (w 0x37c18581b903b6 0xe7c2ec80a70bb6 0x201c45040bd8742 0x9140c1878483c7) (w 0x7a40d9831d0012 0x12541f081db0b5e 0xe7c2ec80a709be 0x78c09683bd0742)))))) (q (q (q (q (q (w 0x161405e85e7077a 0x178c264839f09be 0xdc481856b12be 0x60e1d0806f0b36) (w 0x1ebc1c384b70971 0x116423581b311f6 0xc2c1da84df08a6 0xe7c2ec83bd0bce)) (q (w 0x5040f183a10bb6 0x15ac037859b0306 0x132448185e312be 0xde1d0839f006e) (w 0x1612037c1fd11f5 0x11640d9806f0372 0x179c1858481076a 0x2f42c2406f8bb2))) (q (q (w 0x2154002801f0526 0xdc2ed806f07b6 0x179c240859b11fa 0x1be1d0839f0bb2) (w 0x161405ec0a70dd9 0x166c037812d0282 0xe7c2ec85e70902 0x120405e406f8742)) (q (w 0x4b60fc8320817b 0x17642ed85010b35 0x127a0c1c3a1073e 0xdc0c1846b1326) (w 0xe842ed839f0bb2 0x17644598585014e 0x91e1d085e7073e 0x133413fc2030241)))) (q (q (q (w 0x1bc31482470503 0x120447e80370bca 0xe841cf85d90bce 0x161448080bc80df) (w 0x51c1228320817b 0xdc05e812d1162 0x179c240859b11fa 0x44481839f0bb2)) (q (w 0x25a405ec3a100de 0x60c2358672825b 0x179c01b812d0b0a 0x240c14080bd0742) (w 0x179c240806f0022 0x23f401b839f0bb2 0x9fc01b406f8742 0x44410185ae817b))) (q (q (w 0xe8401b82070a52 0x1e54087850a825b 0x1afa0c1c12d0742 0x60c294424786ea) (w 0x60e01b83a1048e 0x17642f2862909a5 0x11b40374247873e 0x253c308406f806e)) (q (w 0x16bc096803700de 0x91a037c3a10306 0x1e3c273412d8742 0x226423686ad0307) (w 0x2412123c3a10b8a 0xdc123812d017a 0x8c41018240825b 0x14a2149c1210503))))) (q (q (q (q (w 0xd1c1ba873b0142 0x129c14984cc8557 0x1784242812d0bce 0x17642ed85e50c52) (w 0x1bc01b83a1073e 0xf4c1da87b4825b 0x7fc2c280a7066a 0xc2c24084a706ea)) (q (w 0x176c1cf85d90bce 0xcd41e942938742 0x1f642ec85e70902 0x17642f3848108d6) (w 0xac4155849a8563 0xc2c14985290142 0x17642ed85e7094e 0x4b401b83a1073e))) (q (q (w 0x1944124857c8527 0xcbc2c28265127a 0x9261a385d9105a 0xc1c49e877f0b09) (w 0xd7405085e30492 0xdd41b884970a52 0x1bc1d0839f0bb2 0x2f401b8247025a)) (q (w 0xdc14986ad0526 0xaac48285e6817b 0x17642ed80bd0942 0x2f601b83a1073e) (w 0x482096c03707d6 0x13340a98247848a 0x2f42f2812d0c52 0xf3c22d412d8742)))) (q (q (q (w 0x121424485e10b0a 0x176403780bd025a 0x1a52096c3a1073e 0x171444c846d0306) (w 0xdac1dc42498742 0x9240968695073e 0x127a096c0bd006e 0x1d542d741838306)) (q (w 0xfac0a986291122 0xe7c2ec84810742 0x176c09685e7094e 0x179401b806f017a) (w 0xde05e81570742 0x1332037c3870701 0x94c3d940bd8d1e 0x1aaa020c2310082))) (q (q (w 0x4b61228241045e 0xf02124c22f0345 0x3c43683890ace 0x67c3d5816910f6) (w 0xa4e2e480ed02ce 0x1ea155c2f30891 0x2662158c05f004a 0x2304337802902ae)) (q (w 0x251422585c90752 0x16c406481a70562 0x8cc2a442e78346 0xb9c3d285b10216) (w 0x25f402b42e7834e 0x69c3d24309818a 0xb9c18085ed134e 0x1c6a173c1a70612))))))))) (q (q (q (q (q (q (q (q (w 0x14ac08885b10462 0x19c402b42e785ce 0x256a173c2e7018a 0x91411785490402) (w 0x3b40d7871b0613 0xcb408885b0865b 0x10c1808812865f 0xcc6197852b05ce)) (q (w 0xcb4199c10b0b61 0x114014807c865b 0xac1c88574866b 0xe0603c807b057a) (w 0xe041d0833500d9 0xc321c4c5c90086 0x5c03e80d3057a 0x11241c08389004a))) (q (q (w 0xcb42a480430602 0x1724197852b0662 0x90a173c1ad05ce 0x3b607681a90612) (w 0x7ec46143098666 0x48401480d5040e 0x2614186432d81da 0x12ac196432f875a)) (q (w 0x17ac03682930be6 0x25417385f5084a 0x1524088852b0cde 0xa4e07685b10612) (w 0x193a196c3951309 0x3f41c883af033e 0x230406643318b92 0xcce1c880fb0056)))) (q (q (q (w 0x1c40c7814901a9 0xcc41998575033e 0x17241978293018a 0xcb417380370742) (w 0x444295866f012a 0xc242a480ed0b62 0x1c411d80d48663 0x172407f8575044a)) (q (w 0x332038c095065a 0xe4407d802b11be 0xcbc062812100e2 0x444295866f012a) (w 0x65c2e483090a92 0x16c4198856d0bea 0x24e2038c2e701da 0xa4c03880fd075e))) (q (q (w 0x17243378095065e 0xb9c01b83090a92 0x16c4088852b0742 0x53c06a407181da) (w 0xe441d7802b066a 0x14ac2e4832f01fa 0xc242a480450222 0x15c207dc0ed0b62)) (q (w 0xcd40a880770076 0x11407d809710fa 0x152406285c900e2 0x16c4088852b0612) (w 0x1fd42f8403b81da 0x54c46583d90b0e 0x6c02783b3018e 0x15b403e81930032))))) (q (q (q (q (w 0x9400cc07700be 0x444295809710fa 0xc242a480ed0b62 0x34a038c03b0b92) (w 0x5c0388363029e 0xec012807700fa 0x444295809710fa 0xc242a480ed0b62)) (q (w 0x3dc2ba40718b92 0x25c43e80710092 0x14ac18485490b92 0x1c607685b10222) (w 0x65c1d789bb01fd 0x26a40a7856d00f6 0x3340f4801d002e 0x94038832f01aa))) (q (q (w 0x1724088852b0076 0x16c409082e70bea 0xee184854901da 0x7400b85110571) (w 0xec406a80cd013a 0x94173803701ae 0x25142d881110a56 0x31418485490076)) (q (w 0x53c065407181da 0x12403b807d002e 0x942e480710aea 0x25142d881110a56) (w 0x31418485490076 0x5c03b407181da 0xd8c1d780f5019a 0x444295802500e2)))) (q (q (q (w 0x152401d89450b62 0x1c607680c50612 0x3c4079887d0031 0x14ac0128071012e) (w 0x172401d89450222 0x152407685b1018a 0x3b42d8822d0612 0x143408b85ec8033)) (q (w 0x1e8c02b40258032 0x143408a85b10f32 0x4242a4403b8032 0xee00c850d0076) (w 0x143401d810f0a55 0x53c3d0403b8032 0x17cc04685f080e3 0x133c171865f0452))) (q (q (w 0x1b042fa812d0bf2 0x167402b862d03ee 0x1e942b6819300e2 0x14c2a4852b12aa) (w 0xe842ec8109021e 0xec01280190a1a 0x9408a85b0804b 0x1f200cc0190a1a)) (q (w 0x9d2012c04905f2 0x10c1bc403b8036 0x15e1f586ac80a7 0x1c609b89610f55) (w 0x1a52046c8cf0315 0xb4422540c586b6 0xa0c01d40c7829a 0x4dc3b4818f07ae)))))) (q (q (q (q (q (w 0x6ac12140ed87ce 0x3ce095844a81e3 0xea07ac4310c99 0x22fc35c818f0ea2) (w 0x3ee4bf810481ef 0xc8207ec1810b7d 0xb64165412d8472 0x7de3b581208303)) (q (w 0x1e2428b422992c6 0x155411485350212 0x1e120fbc12103ee 0x9240214229877a) (w 0x145c2aa85350b7a 0x45c08681130232 0xa6c1aa422d8c16 0x8ee14f84cc8473))) (q (q (w 0x5ea10dc8e50435 0x174c099819d03ea 0x17c08a85168493 0x13ec45a81331352) (w 0x9242de811d0376 0x16f208ec13303ce 0x7ec0fa82498732 0xae609981e10527)) (q (w 0x67428b81150b79 0x6440c5811f00b6 0x4742e982b903be 0xae614f8320823f) (w 0x59c14988fb0475 0x8ee08f8121042e 0x504049830f0e95 0xb460b2816708b6)))) (q (q (q (w 0x129447a86d90475 0x47414982d10c3e 0x8ee08f81670c32 0x8ec0c3818502f5) (w 0x61608f82930ba6 0x59414981870f81 0xae20c3c11d0ba6 0x23d40c7819d124e)) (q (w 0xb4430f84a50786 0x59c30c811d0526 0xc820c3c11f030e 0x4fc14f84fb0436) (w 0x5940c281870282 0xb4430f84a511ea 0x59c30c811d0526 0x88c27d413f823e))) (q (q (w 0xa4c08e88ed05a2 0x614413861e830b 0x2d427d41878c32 0x9c43e640b38166) (w 0xa7c0a083db03c2 0x174c1e181870bc6 0x50608e81850526 0x59c111812709f5)) (q (w 0x4840a04127823a 0x2cc2fa8481024e 0x2ce0c2861f023a 0x4742e987cd11b5) (w 0x85c0c441278526 0x5c0f0819d11ce 0xa4c08e8127003a 0x47a00ec0b3027e))))) (q (q (q (q (w 0x16ca00ec01d02ca 0x7b42cb40b393ae 0x1d5c2a0411d8b56 0xe0c2e0411f8a96) (w 0x49c23d8320824f 0x5061a88772827f 0x11a0c2c48b09d5 0xc1c1c2418788fe)) (q (w 0x78602387608313 0x1ec03e80330099 0x1fe156807e8067 0x59c0c681470c95) (w 0x88e08585568437 0x41c3a4423b872e 0x3f411882410402 0x12a41cb85570476))) (q (q (w 0x9c63bb84a88477 0x35c2ab823310b9 0x44408285370216 0x164c053823b0952) (w 0x17dc13880fd06c2 0xe844ca8059073e 0x15cc11982228477 0xd8411d857b02ce)) (q (w 0x1e0c254827101fa 0x10c08987488447 0x3f211dc2230c1a 0x59c2ad83fd0232) (w 0x12a4111860d0476 0x67c3d842238f06 0x275c08a82330a1e 0x1e0c11184a70b96)))) (q (q (q (w 0x172c3d9423b8952 0x1eac1e0886c8527 0x59c0cf806300b6 0xa4c07e42ad8436) (w 0x129c3c184a90476 0xe842fd423b8446 0xdcc1604293939e 0xe5c2fd42b986da)) (q (w 0x2652168c0b3139e 0x4426482930a7a 0x88c25382710476 0x12a42b9815d0326) (w 0xb9e11989d68527 0x9c407e84a90526 0x10a149c223094e 0x11441e689950742))) (q (q (w 0x13dc2f5897f03b6 0x131c0888749040e 0x44098827101fa 0x88c25385890476) (w 0x131c04f86f48613 0x76c22883ca865b 0x76e09884c70992 0x76c4bf839f0085)) (q (w 0xc241ee832d0e92 0x44098827101fa 0x88c25385890476 0x4c426381d883b7) (w 0x3f40f6823b0022 0x88c253858904e2 0x25fc4e78a0483b3 0x9c40ed860503b2))))))) (q (q (q (q (q (q (w 0x1db20ecc223094e 0x8cc25f8573080a 0x9c425480b305a2 0x129c0ec85fd0f06) (w 0xb3c20541d98446 0x75440183c108aa 0x7641498783082e 0x15cc02c885e83b3)) (q (w 0x273c11985fb0d06 0x8ec00884a90166 0x764300827101fa 0x14a0ecc223094e) (w 0xdbc1ba836906ee 0x8ec02141db8476 0x143c32089588527 0x172c26081971056))) (q (q (w 0xe844ca84a107ba 0x127c149823b0022 0x3f40ec81ff03b6 0xa4e11184a704e2) (w 0x76c14984eb0c01 0x76e11184a70f06 0x9c407e82e710a5 0x88c25384a903b6)) (q (w 0xa9a149c783082e 0x84630083a10422 0xe7c1d0846104e9 0x98410885fd0eda) (w 0x3f411d80110582 0x7640fd860504e2 0x129c2e581db0526 0x6d2108c7830446)))) (q (q (q (w 0x17f20dac1d903f6 0xa9c20a81b50872 0x180430283a1073e 0x4413880fd0526) (w 0x88c25381db0476 0x10c108825d0f06 0x8cc20141b58476 0x2a423086750166)) (q (w 0x1e0c0fd81b50782 0x7641388223094e 0x101c16b40a98952 0x2a40888748836b) (w 0x1a2054c27101fa 0x225c0d48633058e 0x85c0c54069802e 0x77c034819d11ce))) (q (q (w 0x3f6090882680d3 0x19ea0ecc86f0ad1 0x1faa0edc3a10cf2 0x1b443780fd81fa) (w 0x61c27c83c503b6 0x10c40ec41db89e6 0x1b1c27981db134a 0xf140ef81bd00d2)) (q (w 0x1a60dd800f049e 0x2694218864b0ad1 0xa3402941d989e6 0x115c3374053867a) (w 0x13e41cf80a90cea 0x10c089852683b7 0x127c23581db0cf6 0x95c0ee81b300a6))))) (q (q (q (q (w 0x6f4279818704b6 0x6ec0ef800f0d8e 0x21bc36b80fc80a7 0x13cc0c381d900a6) (w 0x13e41e281df0d8e 0x6ec007824f037a 0x2a4266405380d2 0x684347829f00d3)) (q (w 0x1b5c1e189270242 0x77c0de864b0976 0x77402980b51196 0x6b409087d481fb) (w 0x56c054880d0352 0xa3c1ec868f051e 0x4c05a81df037a 0x2b40ee80fd003e))) (q (q (w 0x61e0ee88f300a6 0x9740c384e711e5 0x61e0ee8053000e 0x9020ecc68f0641) (w 0x1efc0ec41db8462 0x1b2c1e042118786 0x106c25f8217081a 0x8440c1847304c6)) (q (w 0xd240ed80111206 0x2d400381df0d02 0x2a41d081dd003e 0x61c07e8053037a) (w 0x181c08985308423 0x8ee36e89d28447 0x1ef2127c80d0f2a 0x14c05a868f0152)))) (q (q (q (w 0x6a44064271837a 0x14c05681211122 0x2b6138821103ba 0x23c423987210641) (w 0x2a434783c100e6 0x7740c38007074a 0x14c05a81bd015a 0xb6c0c240738422)) (q (w 0x3f400380730c5e 0xe9405681bd0782 0x441088053016a 0x7c0ef86cb01fa) (w 0x1204023401f80a6 0x1ce054832080a7 0x484056c0a90179 0x11041a48834816b))) (q (q (w 0x113207ec00b035a 0x1c9c018841d05f2 0x3f40ad82910182 0x77c1f889e7093a) (w 0x77400f800b0006 0xe7c0ee824e8063 0x6ec00f80030172 0x3f611883588183)) (q (w 0x4400f81df0d25 0x616119840882b7 0x2d20adc0fd02b6 0x44018847d12be) (w 0x56c0de80b101fa 0x56404040b58182 0x253c1ba84730942 0xaf420f40c18236)))))) (q (q (q (q (q (w 0xe5c07184bf0202 0xc400f80c10806 0x1a2018c1dd0482 0x10c12740e380a6) (w 0x5dc0ee803102b7 0xd0c1ed4031816a 0xc41188408816b 0x3020c3c0310466)) (q (w 0xc40c382310466 0x1d441a403183ba 0x10c1d180b880eb 0xe8400186930173) (w 0x6ec0ef801f0062 0x85c2e380b88183 0xc41d080030182 0x56a00fc1bb003e))) (q (q (w 0x8c449d803183ea 0x3061d1803e8173 0x62c0bd864702e5 0x67409981f506ae) (w 0xad40bd415b8172 0x67409981f51166 0x2e40ad893b0966 0x56e14d82c88173)) (q (w 0x61e0a387f11161 0x1682018c0b90061 0x2e637d8a1109a2 0x98a0ddc441141d) (w 0x77617e82f10b8a 0x174a0efc45d03cd 0x139c2504211859a 0x93e20b85a68483)))) (q (q (q (w 0x9c633880370061 0x46a146c2d510c5 0x141a149c2330462 0xb1e27f85430212) (w 0x2732164c8790bf5 0xb3e1d389cf0956 0x205404186430fd5 0x21f42ba80490d2e)) (q (w 0x45423885330a2a 0x8cc1cb84bd0222 0x276c2e883250f06 0xb4616782c90b76) (w 0x21f440a819f0561 0x11c433b86a10a1e 0x12f410f8111022a 0x16cc0598233072e))) (q (q (w 0xb2416884ab0b96 0xc941058783059e 0x482105c3250eee 0xc409041398272) (w 0xb462368462859f 0x48216ac0c111a1 0xbdc0ee41bb8376 0xb5e454812083bb)) (q (w 0x57a16dc2610ff9 0x121c191415f859a 0xae61ba82b885cf 0x3b2178c25f130d) (w 0x278c1af40ed8342 0xfe01f827a85f3 0x50213dc25905e9 0xbfc17842f588ee))))) (q (q (q (q (w 0xbfe033894085e3 0xdea184c3eb061d 0x12ac2e8432384ba 0x12ac2a5432d8b96) (w 0x285c0fb432f8aa6 0x146c267851683ef 0xcce3f2895c8663 0xcca19ac2970945)) (q (w 0xc943b041f583ea 0x1552199c2710fca 0x27f21a8c559099e 0x283419881f70472) (w 0x18430e41f785ae 0x22a400c894908f6 0x7dc199880f1106 0x10cc018839f0ce2))) (q (q (w 0x57419a406184e2 0x25240cc8631100a 0x19c432988831152 0x9c42198031073e) (w 0x2452018c06103ea 0x228c2a0406181b2 0x4242a585590aaa 0x9c421987e50ce2)) (q (w 0x252c26641998062 0x19c40cc833103eb 0xc413884330fca 0xc63b588ab1152) (w 0x6662d384cf0b55 0x91401881f9030d 0xc601881f901fa 0x3f6106814903bd)))) (q (q (q (w 0x61e1cf80310811 0x77e3e289750a5d 0xf6a0fbc7050435 0x1d4c1de833f026e) (w 0x7de0fb886c83f3 0x181c4cf89550445 0x7e4385895e841b 0x10cc00883a30182)) (q (w 0x10bc1cf820c83f3 0x1ad2106c4330022 0x1c5429a422387ce 0x11a404280cf0366) (w 0xd0c19d833f09f6 0x5ec1ed83570b22 0x1ad409b82ef02a6 0x10cc00881430996))) (q (q (w 0x88c31084250ba6 0x44212820d077a 0x11b40fc40cf8866 0xc4413140cf819e) (w 0x18dc1ab841d0cc6 0x4dc223826d04e6 0x50e1f381a10d72 0x33c2f188570ba2)) (q (w 0xe8c219842b0022 0x17140a18856819f 0x24d400885e3019e 0x255429441438746) (w 0x177408c85af0226 0x33e1d1839f019e 0x1a2c48183bd0db5 0xe8c0a180cf0022)))))))) (q (q (q (q (q (q (w 0x50e07f811a819f 0x5ee3c287030441 0x6c01089a901a1 0x560578345002a) (w 0x59434981471061 0x39c01a81028043 0xe7c0ef403581d6 0x1f1411784da81cf)) (q (w 0x1b1c37441f98dba 0x83609b86b502a6 0x10a111c23306c9 0x8361cf81f9041a) (w 0x19ec021816500e1 0x1c60e0839f041a 0x189c30786a30f4d 0x162c038852f013e))) (q (q (w 0x6f40d9839f041a 0xaa415f4071827a 0x11a419f876c827b 0x1fe2038c071041b) (w 0x4ec1ed423981be 0x1c4189833f0386 0x2d40f2426d841a 0x1b7205ac2ef0276)) (q (w 0x1acc19284e1048a 0xacc03e806a84e3 0x234c22a82691176 0x9c4113815902a6) (w 0xf9c0a9815901a2 0x98c1ea846d1372 0xcec0ab89b9050e 0xe7c1d183d507b6)))) (q (q (q (w 0x2400282c3019e 0x2d43e98089010a 0x9b4231820d00e2 0x10741f3897881a3) (w 0x9c20acc84704c6 0x4dc021816d0452 0x3440ac82ef028e 0x33c1cf83a308da)) (q (w 0x244dc84630586 0x1c413680b50fa6 0x18044f485a680e3 0x1fa44d6809a816b) (w 0xc4c0e084688137 0x5660a387b881a3 0x1aa01cc03901d5 0x26b2075c0050012))) (q (q (w 0x143a0b6c099010a 0x8e42d541c1869e 0x836192897309a2 0x10c3c480eb0319) (w 0x13440d581130a72 0x3cc07542298242 0x3ae0d0818d055e 0x240b982290999)) (q (w 0xc9410683070fa6 0x283c26640f38cba 0x3ce32e832501e6 0x3ae004817301d5) (w 0xc94079891b0c39 0x246c30240f38cba 0xe8c067839f01e6 0x1f4a079c65d064a))))) (q (q (q (q (w 0x3ae4dc80eb0312 0x3ac00888210ddd 0x18242d080df0536 0xe7c07985fb0bba) (w 0xc941d182c3019e 0x3ae038846508da 0x3ce01883250641 0x58c10980df125d)) (q (w 0x89407988c51286 0x3ce0088325097e 0xcdc19f82f11019 0x12cc15a846304c6) (w 0x231c079841d0086 0x30406782c300e2 0x4ac48f4163873e 0x24740c3418984c6))) (q (q (w 0x1d8c2eb41878182 0x58c0c381890b9e 0x10c0b680f3083a 0xb0c06780c1118e) (w 0xe7c167832500e2 0x2c440640f381d6 0x3cc1cf8159035a 0x1d1417d40b181d6)) (q (w 0xb0c06080b108da 0x250c0cb89de8163 0x13344f688c5138e 0xc416783250cda) (w 0x3ce0cf880c81d7 0x33c0758011118e 0xe7c05883a300e2 0xcdc4a340eb93f2)))) (q (q (q (w 0x3ae07582d102b3 0xf420b1c63b0c09 0x1c41e841878d66 0x11b435980cf064a) (w 0x3ac058839f08ca 0x3ae3a185c08163 0x265a08ec11d0afd 0x143a0c6c6b30cba)) (q (w 0x102c14b863b06aa 0x674170823f0966 0x19743e280430f12 0x2c4232818d0d66) (w 0xe8c1cf80cf00e2 0x16aa0c6c6f70bfe 0x1b8c4c4849302c6 0x7a41008187016a))) (q (q (w 0x1c4359865d031a 0x181205ac39f019e 0x13344c484af091e 0x3e6359865d01f2) (w 0x3e42d3863b0c01 0x133207cc6b30cba 0x13320b1c65d1336 0x19740b181ed0eb6)) (q (w 0x1704257812c82c7 0x3e408e81630c0a 0x119423586b30cba 0x4764d084cc81f3) (w 0x1c406780b501f1 0xe7c35984e9073e 0x2d6038865d019e 0x168430784790c75)))))) (q (q (q (q (q (w 0x27e436e85fb0c0e 0xe7c1d186db0d66 0x1c406780b50062 0x2d61d180b10db6) (w 0x2d416881590821 0xcdc39940b18162 0x149205ac46d05a2 0x12f207cc5810e26)) (q (w 0x2c40608721030a 0x46407c412d873e 0x82c067832081f3 0x2c41cf804303ee) (w 0x566096845f0746 0x3440ac87a30d49 0x566096845f0162 0x7dc0b1c20b0999))) (q (q (w 0x46417c41858242 0x82c190418793a6 0x12cc0c3815d081a 0x1a940c280110b1a) (w 0x3441d180cf073e 0x1c405a865d0162 0x17041728524830b 0x274a0c3c5b50b72)) (q (w 0x61411984db03f2 0x1c41cf865d02b2 0x4b422f80b50162 0xd04096845f07f6) (w 0xa0c181412d8162 0x111c225841d0256 0x216c0214159849a 0x12fc40d82170412)))) (q (q (q (w 0x107c0b5817a830b 0x5ae001827704ba 0x26a402182430411 0x5640b586630036) (w 0x1c4161839f049a 0x1d2c23480b50746 0x63623184b30162 0x1d2c05784db0411)) (q (w 0x118c25980b50162 0x1a220f6c18d068a 0x6cc06881ed03ae 0x2c43a5865d08d2) (w 0x2740f48071016a 0x2da0ebc18d068a 0x75c00186930086 0x614259818d068a))) (q (q (w 0xe7c0a7814902ae 0x11a405a80d10182 0x2c4096874b08c6 0x8cc0a880808007) (w 0x636021869306ae 0x1b3434480e50fd5 0xe8c3eb867b0cea 0x1d2c05a80d1073e)) (q (w 0x8cc04040e58162 0x2c0c680210296 0x10c05781f701ca 0x4b4161839f0746) (w 0x274a010c0030162 0x2be0d9839f01f2 0x3e60bd82190285 0x2244057c1f1015d))))) (q (q (q (q (w 0x1c405a865d08d2 0x4b43a580210006 0xe8c07c418d8162 0x304161816d0162) (w 0xaf449c81b081f3 0x13c414a82630dfe 0x30425f82c301f2 0x5c003834309b6)) (q (w 0x1d2c01080b70026 0x6340a980b101a2 0x2ba009c12d08d2 0x11a400980178462) (w 0x2c4096874b0cba 0x3cc0108071016a 0x4e1cf8021031a 0x68413183f302b1))) (q (q (w 0x1332010c24d083a 0x139438980af887e 0x2de32e812103e2 0x5ec20d837f0f01) (w 0x93405883a30586 0x2da068c0c1097e 0x33c00b80d109b6 0x1d2c32e84690366)) (q (w 0xd1403880b50162 0x198a00bc12d0026 0x12fc010816b116e 0x5c02180710182) (w 0x4c1a2824d073e 0x2c409684690006 0x9da010c2c30746 0x8cc04d8285002a)))) (w 0xd1400b80430042 0x4b423180030026 0xe8c03882c3073e 0x38162))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2028466291749516073564784185065478),(1,133605831147735),(8,1425454),(12,1753174),(14,1080966727188471920),(15,1121499123834839191),(18,8892253978219175354504),(22,954875284208885897),(24,1581239),(25,7674764365754650468488),(26,8117414171427132833938),(27,16107970638),(28,102264984453263),(29,963883583378350223),(31,2709856361877761168782390861778742111221522577),(32,1058469620443734191),(33,15033811097),(35,16241320050),(40,1053948423730757738),(41,16241320023),(43,136905507004632),(46,828746454143238289),(48,102265050603547),(52,133049497862254),(55,995362593965752346),(56,133606166773975),(57,133053792829550),(58,8265006132916888109192),(63,923349533773119624),(64,7969948304129068834952),(65,990895282651816076),(70,9187573024583690084522),(71,1121528813870391501),(73,116009685147786),(77,74055672586947587306913941),(84,1982587),(86,1089997568023199854),(87,8633895952004915511350),(88,133605831139514),(89,12886179930),(90,136905506963671),(91,614088990132363137257294381106),(92,74962034901242087692312619),(94,8929260077246053302382),(96,16309264599),(97,113260167282705),(98,9187573035580014395545),(99,1085481323005870247),(100,117658213859393),(103,16309215343),(108,10469466139),(113,133049497796695),(114,73450877635746945813266566),(115,14429683864),(116,1117005969500332110),(117,136354475802744),(118,8892371099301103386799),(120,16174817468),(122,463901001410535466),(123,4888640140242279998579472374038703),(125,963870381855424526),(126,9039999097833140969622),(141,12886179992),(142,7084387464211822657633),(143,837755298772500508),(144,1572993),(145,116560246276245),(146,1089954680358576193),(147,136352328024184),(148,1094498417932353582),(149,1085484072456175761),(151,1121530462734917785),(156,133049564938337),(158,584378428820651199977258844298),(159,9150449837458487885911),(160,4464643538427195088921),(161,8117432186925086867604),(162,131951865233473),(173,7711234477599582969870),(175,9187564045975429062872),(176,132503634911407),(177,1053940177930469486),(180,1058442681200550027),(182,8966135551550356127893),(183,123153557487675),(186,481938492550144029),(188,851243555451494426),(189,8670987641421590651050),(190,580990743364321294),(191,16174817433),(192,941312800562135054),(193,9187577556224152453304),(194,614089594374038119227927740595),(195,614090803521236679886690058296),(196,8892285518812213018769),(202,136355683942519),(204,1117024661466521658),(205,38689795687284129957158929),(209,106115489980561),(218,71637525718743957326094478),(219,12953551025),(221,1085490669324083278),(223,601697498747260694643942219914),(224,5313238818859021623312),(228,828754150925975700),(229,136351656632410),(230,1089941486756053102),(231,8966171565502290649262),(232,136905506619569),(233,136905372663961),(234,132506923434160),(236,8929260077250348269678),(237,12953542840),(238,1013426478417846350),(239,15033663640),(240,8928800659505586757679),(241,8523413693231168610470),(245,1116998270905163831),(248,1116998272919207993),(249,10402054158),(250,6862837384142958477328),(251,1058470171071963311),(258,100617059180686),(261,15704932475),(264,136904701403248),(269,129205167054990),(273,8965991420966634496134),(275,74055672636498179599646886),(277,1121523314298642585),(278,131956429250672),(284,4501487489178541875259),(285,15033958552),(288,9187523507529656582328),(291,12349472897),(292,131954281480304),(293,113259898847261),(295,1067482316786237498),(298,1094503917571088582),(308,1094504467595583690),(309,15033663632),(311,8633923006042299809963),(314,963883583378350214),(316,1099011914909532372),(317,16175079629),(319,16711622785),(320,16711688379),(324,8486466157489234174016),(325,136903225057464),(326,8892344070006086582448),(329,12685107352),(335,131957100691567),(336,113260167888974),(337,1062978718434410635),(338,136355146326136),(339,1062978719843991756),(341,1085497266461343889),(342,1090000314990715025),(344,7674638264415126954119),(346,16376553667),(348,8929282601297477386393),(349,96768432914478),(352,74962330098708305973674178),(353,133605831139541),(355,12886179984),(356,128657893843040),(358,136905372786883),(360,136905506963666),(362,134156727894237),(365,1094506666551681237),(366,1089999766509469807),(367,1121530463339176129),(371,463901001544753174),(372,15839289450),(373,131957099815024),(374,128658296496230),(378,4464630027628312977433),(383,113811266068615),(388,136904903041251),(390,1013429226861772953),(391,15705358563),(394,117661972979858),(395,8966176092743968465090),(397,1085492319867273425),(398,1094498968627724434),(400,105561304514670),(401,9150562459341049929880),(402,15704998011),(405,864791741755744320),(406,15705071739),(407,128653330440220),(412,123160135016604),(420,136905372737730),(421,4464634545523806445655),(422,1117015867252736089),(423,576525630670856271),(424,1117024659453255708),(425,8560329705974331457736),(427,96768768655499),(429,1121515617918664857),(430,73450914556265487358607560),(435,1040428282691068039),(453,8892389113149722820802),(454,8855491099955487432747),(461,73449401725068868234485894),(462,7896134305131719491634),(468,846779546028187787),(469,123158188736570),(475,75264524642109967228846280),(477,38689795678274733222780945),(479,16712098008),(480,16242229475),(481,16242262243),(482,124804368777350),(486,3800470679781707800623),(497,1053965465556934752),(498,1022419930287661190),(502,8929309628392195866825),(506,1085496716839944380),(512,554659401781061525331895910442),(516,15033958556),(524,136905372827873),(544,16712081601),(545,1058448728716075162),(554,1062978719844016334),(562,1099011914909302966),(567,9150512907648506642489),(581,1085496717376848066),(582,544999334170386520),(598,1053965470590263392),(621,1581244),(622,131951865561200),(625,1085491219483205826),(627,1121520016837673154),(628,8264979084929233961056),(630,481935743771074589),(631,121509458231453),(633,1035908187906162790),(634,136904701427887),(640,4280162589091381600311),(642,73147612721771263837487151),(644,657604719695413277),(648,43433863626774),(689,47832447008782),(695,576523981604839483),(697,1089974476467519658),(698,8302025739450220822681),(699,1085463728873414798),(710,846779546229506194),(753,131957100494959),(759,47832514355250),(767,102265051160634),(786,4353868498392762998809),(789,102816619348115),(794,9150593986187708997784),(795,1053944579198673062),(797,576525630872182843),(798,133054799429728),(799,12282380438),(801,11745239175),(804,954878033860771985),(809,136354878636151),(810,8855491110951678066806),(812,136351656632407),(813,136353804632183),(814,136354878374007),(815,481917598943272974),(816,7969952807728763314312),(817,8965991420966902775942),(819,16175161552),(820,69520318722564816183689280),(828,864771402066083937),(830,837749804301860987),(832,123709890822338),(834,128105454166166),(835,963875885588340800),(838,1040432131183337622),(839,133056343752823),(840,73450914551752541345341593),(844,599221011954885490436028760090),(846,1062978718233223343),(847,70729244573705740785147968),(849,1117015865104982112),(851,1085473625686343855),(852,136905506963634),(854,136905507012824),(856,1085496717913489553),(857,136355549806721),(858,127558852821167),(861,1117015865105063990),(863,16711876801),(866,73450914385105060206190726),(871,1117019166458519654),(872,842269899086766219),(874,544983388030165042),(877,132506923581646),(878,12886147169),(879,132505715417264),(880,136904701575321),(881,102264782938136),(882,1053965469784858720),(888,1094477526070509718),(889,4058576456033222402062),(892,69823804902845401987997718),(894,4722911482202070376473),(896,14429978780),(899,132506923581610),(900,75264635291046463315312792),(901,134156593750236),(902,644075223075119146),(903,136355885498585),(908,11745443982),(909,132504104698001),(910,8855491068070053412943),(911,702641815480746012),(913,83568722632727),(914,16175169744),(916,10470228112),(917,1117025764334338265),(918,35667370430758769427669039),(920,833230805940977686),(921,16712106200),(923,8892389116998885998786),(927,136905506914492),(931,131953878589552),(933,1094498968359362743),(934,123157516656694),(936,127007620407462),(939,50583642390587),(940,132506990739649),(941,102266796204086),(944,576527830432210991),(947,12953297049),(948,132506654998704),(949,1581213),(951,133606435250374),(952,517963990832963609),(954,1121529913046384852),(955,1581243),(956,4353949547791953354777),(957,1085463728604979342),(959,576527829895405623),(960,73450914385104509913620614),(963,869297544366366874),(964,12953264273),(965,136904701329591),(968,128655746359360),(969,70424282919606135317782607),(970,12953518225),(972,12282175623),(974,1094478076094660755),(977,106115422724249),(978,12953452697),(980,1121529913986072764),(981,127005405601962),(989,136904701657304),(995,3947959048583220944910),(996,136905507045596),(997,113259361722383),(999,132506923622593),(1001,8966135548799832473746),(1006,105563317608538),(1007,133606502310101),(1008,8634085135073625366571),(1009,16711688337),(1014,1099001468609331356),(1019,806211409616011323),(1021,576527830633791575),(1023,2028466291749516060052333485285386),(1025,132506923622576),(1027,8523413693231168536719),(1028,12886179937),(1029,128654538793103),(1030,15033630864),(1032,508942495175229454),(1033,132505111306416),(1036,414381199000559645),(1037,129757137608891),(1038,8670978634769205428320),(1044,576527280475324507),(1048,7158183480145401471146),(1050,15033958544),(1061,132506923376816),(1063,927847080649941007),(1064,8929021365024385925136),(1067,128658297176175),(1068,1094503917638443174),(1069,12416573610),(1074,132506923630768),(1076,1117010365802012700),(1079,1058470170803527855),(1080,16711688368),(1081,134156526633148),(1082,12953542832),(1083,123709286932626),(1086,1013426478418247825),(1087,96768768532615),(1092,130305953226799),(1094,8634116660276386717862),(1095,128655344214191),(1096,106115422945456),(1097,75264598406567164418392216),(1103,1085496717980680366),(1107,9150422813659485626426),(1110,1080981022584717456),(1111,106115490054319),(1116,990895282651824272),(1119,128658095595687),(1121,9150548930944343949422),(1124,8596714223584733315110),(1126,1022435325195247754),(1129,1062978719843827886),(1130,1121530463808970936),(1131,4501523517975896342554),(1132,8265105178570498179094),(1135,103366643605651),(1136,136355684073591),(1137,8892389116999019921579),(1139,136902151209135),(1140,1089995916877168823),(1141,1094478076094898346),(1142,1094477526137757831),(1143,8634121186418619629703),(1150,113262180917326),(1153,131955220668463),(1154,136905507012792),(1157,517946946456313882),(1160,106115422896298),(1163,117659959230487),(1164,517946396499173398),(1168,123159128309838),(1174,1035945572509343772),(1178,128656685785135),(1179,1053965471932342368),(1180,114358941237388),(1182,1099011913835569335),(1183,463918595744325646),(1188,1117010364996706320),(1189,102264246067216),(1194,12953444505),(1199,131956832059503),(1202,55011880753144454724640796),(1203,1040432681274704047),(1204,1089998115900424375),(1206,1035951073422860384),(1207,4501523500931586908202),(1208,1085495067438227601),(1211,133051377188978),(1213,1116992773615968284),(1216,15571148995),(1220,126456320450662),(1222,72544035381779726984740892),(1228,6789108968389319221384),(1229,105565599522880),(1230,128655746220129),(1231,126456722931809),(1232,105565599522913),(1233,136351925100664),(1234,8634112134683976319087),(1240,833229156942012438),(1242,102816082411659),(1243,1080980472493310064),(1244,133603750527158),(1246,1085496717980844236),(1247,1117021362663121002),(1254,128657894408298),(1255,12885696602),(1257,123158188458080),(1264,15033958490),(1271,16711688367),(1274,113262583742542),(1276,14429905049),(1278,1117024664687747178),(1279,7969961800084342595720),(1283,50583642456123),(1284,58034896359533268515733601),(1289,136354475286618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a009c1c90315 0x26c19e801302a2 0x61410b82c30466 0x11a43a584630966) (w 0x2c405a8003066e 0x61a009c39f0182 0x274c14784450232 0xe7c1be863503e2)) (q (w 0x540098042802b 0xb0c1cf82310966 0x1d2c23180b500e2 0x4e00183370162) (w 0x22ba00ac33701c9 0x17c41a40178402 0x5401381350046 0xe7c00b87010752))) (q (q (w 0x4c001833b067a 0x561d180b103ee 0x97420f81a10dbd 0xe8c0fb801506fa) (w 0x2d405882c3073e 0x30400984bf0006 0x5e0218142802b 0x185c29c809f05cd)) (q (w 0x8fc0f484910b2a 0x107c0bd8219002e 0xd1c1d186df0d66 0x1974231846b0366) (w 0x12fc03880b10e96 0x11a400880c10026 0xdf412e816d066e 0x2d416180150086)))) (q (q (q (w 0x8a00bc003073e 0x5ec0ae87810e1a 0x51c0c98011083e 0x122c0d580b68043) (w 0x97414880170042 0x54021837d04ae 0x1d2c0d98013097e 0xcdc19e833b08d2)) (q (w 0x33c060839f0006 0x2c41d180710586 0x6fc0f34003816a 0x94c0998205119a) (w 0x48408e40138006 0x1974090839f09d2 0x62c0b384050f92 0x4c1de80cf0182))) (q (q (w 0x4e0cf81690006 0x102400ac0ab1331 0x190c007839f0476 0x4c0a4814b04a6) (w 0x20d40cf81690006 0x10c11d4013873e 0x4e009839f002f 0x861cf89f90475)) (q (w 0x1282011c39f0475 0x3a013c4f50676 0xd9c0148357002a 0x20d42048071833e) (w 0x8c021888f026e 0x4c1878253073e 0x1c411d40238006 0x4dc1cf88350812))))) (q (q (q (q (w 0x25ec0ba81ca80e3 0x82c26680e9137e 0x26c20086088137 0xc3c12980708137) (w 0x26a038c0030026 0x198c1e2820b13fe 0xf64477815d0676 0x554104885b06ae)) (q (w 0xe8c038814f02ae 0xed412980cf073e 0x4dc01180210242 0x860018013061e) (w 0xc3c27a833b00ad 0x5c00180210026 0x1e241354003873e 0x5e4aa80428027))) (q (q (w 0x22fc4464021873e 0x840014023861e 0x15e11a80e68043 0xc3b5802101cd) (w 0x860ce80228007 0x3fa011c05709b5 0x6cc3464035806a 0x113c1da83c108b2)) (q (w 0x16f421185b880af 0x26e263862480e3 0xc92017c02f0101 0x2a423682d5077a) (w 0x97410380c48157 0x2d627785fe8163 0x168408986e30162 0x168c133859b0742)))) (q (q (q (w 0x166400180190156 0x26c3ad40ab8152 0x64371870903fa 0x2d204dc0a90006) (w 0xeb42d0809b06ee 0x2a423685990e66 0x80c3ee409b8156 0x2c4384809b095e)) (q (w 0x12bc2fd800309de 0x2a423682b50136 0xde400982368137 0xc7c04d87ed0672) (w 0x1ccc054846d0006 0x1ab2009c0a908da 0xe841d688fd0f26 0xc941de89890026))) (q (q (w 0xc00c84c70992 0x2a423682d5076a 0x26e4aa88348027 0x13244c4872d0eb5) (w 0xc411d40ab898e 0x62c00880ab0163 0x224c1da8153080a 0x106c1ad83dd09ce)) (q (w 0x126400182b50f92 0x4c39983eb029a 0x8ea055c0a908da 0x1ccc20d84e706b6) (w 0x1f24101846d056a 0x2a400980ab120a 0x2ae4d18013864a 0x2d611988ed0735)))))) (q (q (q (q (q (w 0x48a04dc09b1019 0x2de07f821f064e 0xbdc02483a10279 0xdc414583b28183) (w 0x32e1d0895e818b 0xfdc20b82e90715 0xe841c9838f10ae 0x142438f40cb8196)) (q (w 0x33e003800b001a 0x804186802f0d01 0x3461c9838f072e 0x396289893f0a15) (w 0x30c084893f0aa1 0x1552061c7cb01ca 0x1332072c2e30212 0xe5c05940e78f22))) (q (q (w 0x613e80008167 0x47c3408055140e 0x153c29d85470a82 0x641cb83870742) (w 0x43ab40e9873e 0x1a0402a80019032 0x16dc2ae85af0b2e 0xe1c1d080e90216)) (q (w 0x134005839f0032 0xe4c1cb804f00ee 0x41202ac0b3075e 0xa7414c827d0ffe) (w 0x47c3408a0701be 0x14ec2a285470a82 0xe5c1c383a10a9e 0x1a02074c39f0032)))) (q (q (q (w 0x16bc2cb80a50002 0x4142d685b70aba 0x15407480610216 0xe1c1cf83a10032) (w 0xa9a000c0b3072e 0xf241da82790962 0xa241ee848500ab 0xc5c065803f0b72)) (q (w 0xe4c1c783970742 0xe7c2d883ad075e 0x1a62030c5ad0d02 0x13b42dd80610152) (w 0x150c2d885af01b6 0xe5c1c3839f0742 0xfb42aa40618166 0x15142a38681084a))) (q (q (w 0x2961d083af072e 0x151c052842b0aa5 0x2a402984cd0216 0x14fa052c3970742) (w 0x122449688690456 0xcbc340842b099a 0xe842a285470aa6 0x2ce0908397073e)) (q (w 0x15441ee826700a9 0xc5c065803f125a 0x15142a380b30d02 0xe7c1d080a50216) (w 0xebc1c9838f072e 0x40308121075a 0xe5c1cf80610192 0x237c2c640018002))))) (q (q (q (q (w 0x41cb82c6807f 0x36c06f85408003 0x1862d6868080ab 0x42c1cb85450d01) (w 0xe5c163802b00c2 0x1542cf40018002 0x1e24067402b81b2 0x6000839701a2)) (q (w 0x64037830b12ed 0x2a41cf83970002 0x152c083852c80c3 0x6a4016803280df) (w 0x12d415a8729005b 0xe4c00083af09b6 0x182019c397071e 0x1bc26d823100aa))) (q (q (w 0xce01983970002 0x4ec18a808b0de1 0x18ac2c64055927a 0xcc08d403f807e) (w 0x1a1a000c3970002 0x3b442b40338656 0x23a2030c4170786 0x14042c881e303f6)) (q (w 0x180430f895f026e 0xe7c00c842500c2 0x222400884bd08d6 0x18600084bf0742) (w 0x223c42b89690b09 0x176c2f384170a02 0xe7c00c8061006e 0x222400884bd08d6)))) (q (q (q (w 0x46c00084bf0742 0x109412785a480c3 0xe84030859b0856 0x4842668001097e) (w 0xe7c00c80530152 0x215c1e086da80c3 0x18611b806080df 0x29602780590575)) (q (w 0x15d2059c10b0b59 0x2cc2a240c990fa 0x89a059c2c70192 0x10cc4af8011026e) (w 0xc942f1813e8197 0x641d080b30836 0x1cfc25f811b073e 0x411b84bd08e2))) (q (q (w 0x25240fa40cf80c2 0x68407b844a81a3 0x215c00883e70d6a 0x11ec1a740d9926a) (w 0x172c2e285d70ba2 0x107423880b281b7 0x411b84bf097a 0x18606780610236)) (q (w 0x199a067c3010ae9 0x3a620b87df09c6 0xa32076c4e30e49 0x90c03040f3883a) (w 0x27f207bc061036e 0xc9426681990f8e 0x3e602c84330cb6 0x145c28d848d0a25))))))) (q (q (q (q (q (q (w 0x47407280c2823b 0x2041a380f910b2 0x5440a980110e52 0x8f40ce81a9028e) (w 0x20601880190326 0x234c061c13703c5 0xc8c01640e5877a 0xb6394887d0766)) (q (w 0x3b401b80810f4a 0x11b423880f70966 0x26e41cf83a108d6 0x20600080610062) (w 0x804456802f0609 0x294082402f8f12 0xbc48b87290352 0xc41cf802b0766))) (q (q (w 0x24026402f8742 0x119c0aa81c300fa 0x1ca418c81a90f2a 0xbc1d8830d005a) (w 0x26e4074841b080a 0x20401884650972 0xbe0008061073e 0x3e2026c1ab0ed1)) (q (w 0xb6c01687a50326 0xbc01080111372 0xe7c040803108ca 0x1ca2010c00100c2) (w 0x6ac02687a50602 0x1194017830f0042 0x8603080810062 0x4bc43881a90e51)))) (q (q (q (w 0x8603080810042 0xdc0d587a50495 0x1841d080210a8e 0xb61d082a08043) (w 0xbd41c282c50209 0x155c2ac853f0616 0x2a401881070a96 0x14cc3588728805f)) (q (w 0x14b429b830b0472 0x2a40158019005e 0xe7c01889170042 0x18422087a5005a) (w 0x16a44538770805f 0x110401785230b3e 0x1e94010839f0032 0x41c2a0402f80c2))) (q (q (w 0x13603087a50a46 0x41c212835112c9 0x1e9400c887109ba 0x188a040c39f0062) (w 0x109426684cf10e2 0x242a052c0a90c3e 0x14841858a0701de 0x294040852d0a3a)) (q (w 0x1e94016802f009a 0x2a401580610062 0xe7c00c802100a6 0xbe2b1857e805b) (w 0xdc0ce85110021 0x184015802d0356 0x160c15c858e809b 0x13404e80a701a6))))) (q (q (q (q (w 0x164394802f0cbe 0x53c0a88011006e 0x64c0ce81a90356 0xc41cf8019005a) (w 0x86010802b00c2 0x162401881110b65 0x814008402b81be 0x16044278507005b)) (q (w 0x6a4281402f809e 0xbc01882350486 0xac0888105021e 0xbe01083a10057) (w 0x13c02c802d09f9 0x14b406f8105022a 0x14a429080310a4a 0x1b6a016c3a1005e))) (q (q (w 0x14d4299801100ae 0x1334212842b0866 0xc2c01881210a52 0x245c050852d0a6e) (w 0x2a41d0802d013a 0xb61cf801900a6 0x641d080a10055 0x1b8c015c021073e)) (q (w 0x4ec07e81e4805f 0x14c43c58538809b 0x121423d802b0a42 0x4841cf8019099a) (w 0xae01780210ed6 0x257c00883bd0185 0xbe25c870b1112 0x39421285d30195)))) (q (q (q (w 0x4017803712be 0x199a02bc3a1073e 0x11c402b86db0636 0x41cf83a1005e) (w 0x18606c85e280af 0x15e1cf83a100ae 0x1dfa015c02d0056 0x444371402d8242)) (q (w 0x15c00c802d1336 0xb6010876b073e 0x20620b87df0715 0x14da016c02d0055) (w 0x12243bc409d9232 0x29408885be814b 0x1c8c01681eb013a 0x1dac015839f0032))) (q (q (w 0x1014403409d8042 0x58442d818f12be 0x53c4448011111e 0x64244814900e6) (w 0x109431d85ca814b 0x106c01b89b704c6 0x640158489082e 0x843b58121073e)) (q (w 0x425f809d08e6 0x30e2448072814f 0x30c2f183b710ad 0x641d080a70786) (w 0x1dac016802b073e 0x30a053c021013a 0x9041f783e912be 0x294053825704ba)))))) (q (q (q (q (q (w 0x6400083a1097e 0x1dac016802b073e 0x922053c09d0042 0x57a074c037084a) (w 0x1bc047821109ce 0x12cc06180e9086a 0xe7c00c83a1014e 0x2743b5802d0056)) (q (w 0x2354037408f8042 0x23c25c80a501d2 0x8404e876b0002 0xe841cf802b005a) (w 0x2a43b58121099a 0x640158489005a 0x165a015c021073e 0x1dac01585230222))) (q (q (w 0x843b3802b8042 0x12c01480cc805b 0x3fc0818009010e 0x1c3c1308097006a) (w 0x124064404b88ea 0xac00081031172 0x13446140878042 0x107c15b83b3017e)) (q (w 0x15d2026c121073e 0x36c026841d09c6 0x4841cf80190742 0x12f423884bf005a) (w 0x401588b900ae 0x1a443e9404d8042 0xc94026408f877a 0x21dc1cf83a1011e)))) (q (q (q (w 0x8401588b9012a 0x13600084bd08e2 0x194c02b802d0641 0xac25e804b009a) (w 0x23e1cf80010042 0x105c3a383df0775 0xc9405589891296 0xe84026808f11fa)) (q (w 0x12c20a802d0242 0x8401584bf097a 0x19f43fd404d8002 0x1c005800d0bae) (w 0x64000841b0192 0xb4090802b073e 0x27606d80c8811f 0x1dc08080830071))) (q (q (w 0x23c04e82b7057a 0x11c402b804d0052 0xe8425f84bd0096 0xac1cf80190002) (w 0xe601681210042 0x54c0a3803b07b1 0x9e403b807d061e 0x97413082b7057a)) (q (w 0xec067841e8077 0xe7c1d084b3056a 0xee01580290002 0x172c2cc87f708d1) (w 0xafa025c25304a2 0x1240608077007a 0x1f7c02580c910fa 0x8400083250076))))) (q (q (q (q (w 0xee0158029044a 0x13344c483cd0eb5 0x234c03683b50f32 0x194c01e819f0022) (w 0x39415f807d00ee 0x106c02482f7006e 0x6400083a104f6 0xb40908021073e)) (q (w 0xf6015802900ae 0xb64266893f1311 0xe7c00c80010aea 0x16401681210056) (w 0x19f40254049806e 0x12e003800b001a 0x44040865b0091 0x55c05d887f06ba))) (q (q (w 0x35404581fb029e 0x11c404b80cd0652 0xf4064830d04be 0x41d080290076) (w 0x15c02580210056 0x18ea01dc39f044a 0x4542cb403d8242 0x12e08a85b28093)) (q (w 0x12c01e81150065 0x48406880190092 0xec02b802d073e 0xb403940398072) (w 0xe7c00c803900a6 0x53c0a886608077 0x200c4c087370e56 0x1bc06c83e7082e)))) (q (q (q (w 0x41cf83a10076 0xee01c80210056 0x35413a815707b1 0x25c45680290c86) (w 0x4dc1d987510582 0x240c2e980110572 0xe8421285e312be 0x840158001073e)) (q (w 0x133401d80370072 0x14c01681210152 0xe61cf80190072 0x8401a800d010d) (w 0xe400084bd08e6 0x74c4af856e806b 0x17542cc87bb09e6 0xee12980070016))) (q (q (w 0xec13182070189 0x4841d08035012a 0x12fc15b873f005a 0x8401583750766) (w 0xe400084bd08e6 0xd625987328043 0x195422a86e10781 0xb409083a1006a)) (q (w 0xe41ba83b30026 0x14c010802b0002 0xdd40e9839f0032 0xdd41df802b0072) (w 0x762009c02b0072 0x1b840e981db12be 0x4c1cf83a1040e 0x1a1425040218152)))))))) (q (q (q (q (q (q (q (w 0x8742b9801f03fa 0xfc44af80bc803f 0x2da015c4a107d6 0x22e2016c7330432) (w 0xd600982330002 0x26dc2c184250efd 0xc0417e81dd10fa 0x6401a83b3056e)) (q (w 0x26409080a903fa 0x7c016821f01c2 0x8cc1cf876b097e 0x1ccc23983bf0042) (w 0x48401580010026 0x2a41cf83a10ed6 0x8408d401f877e 0x26da00fc01f077e))) (q (q (w 0x8621285e30836 0x424b82930979 0xc22015c3750026 0x1dd415a89050306) (w 0x2f2016c39f08da 0x2b201ac0a907d6 0xa04090836b005a 0xe6015839f0026)) (q (w 0xd4c273841b0785 0xdc41d080391302 0xac1b5802d006a 0xe7c00982810242) (w 0xa8c00d806a806b 0x4dc0c882ad09ea 0x38c00c401b82ce 0x4c1408121073e)))) (q (q (q (w 0xe61b5802b005a 0x844db801b0021 0x10942f1895f1206 0x4c1d080370072) (w 0xdac015802d06e2 0xb3403780348037 0xb400d83490832 0xa0400f836b0056)) (q (w 0x36200dc0130742 0xe8401b839f082e 0x16bc0858546803f 0x7c25f881b0466) (w 0x7e00980010742 0x1bc06c81a11005 0x10cc008839f0742 0x8cc0a2402b803e))) (q (q (w 0x1040b385bd0ae6 0x4401585e3003a 0xe8400f84250866 0x6c0ca80730026) (w 0x760098777073e 0xb1a00fc0c90a69 0x26f2015c11b019e 0xb61d0808104a6)) (q (w 0x17242eb832d0ff5 0x36401580358242 0x6c1cf83a1005a 0x8c40008233003a) (w 0x21a2015c27b0026 0x201c03f402d8216 0xd7413483bd029a 0x42c197403984ba))))) (q (q (q (q (w 0xa401c83210077 0xf6219811b058e 0xf4085898d024d 0x97401b83a10252) (w 0x1a740b1403d873e 0x198c2aa82b3084a 0x1b44321810b00fa 0xecc1a3803d033e)) (q (w 0x46c163802910fa 0x7400d839f005a 0x4c11881210466 0x964130802b006e) (w 0xb600084b908d6 0x109401ec12101cd 0x10401c86688083 0xa443e83b3068e))) (q (q (w 0x9841d0811b058e 0xa2201cc39f04b2 0x42020c2650ede 0x126027884f0436) (w 0xcc2e080390b79 0x12e4235802d0b62 0x8cc00e801b073e 0xdc00982310002)) (q (w 0xec266402d8056 0xc3c02a865b007a 0x106c259802104f2 0xe8412e8261005a) (w 0x8cc00e801b073e 0xdc00982310242 0x24c23340218056 0x216c0c5866301a6)))) (q (q (q (w 0xad40b386d10c86 0x64c0cb80110052 0x15d416c81450876 0xbc08d82c7061a) (w 0x1054259841f056a 0x8cc00e839f0742 0x4c11881210002 0x46a016c0210056)) (q (w 0xb43ef802f8166 0x8c40008233003a 0xa22016c0210026 0xba01cc26504aa) (w 0x4c11882330002 0x46c0c085748077 0xec16d80410092 0xb42d685bd084a))) (q (q (w 0x8cc01580370042 0x41cf83a10462 0x1d2a010c01d0026 0x1492015c8eb080a) (w 0xb2c16c86fd0aea 0x1443b802b0b02 0x16bc1cf85b10242 0xba015c5ad0742)) (q (w 0x98c01c802b0d8a 0x105c20d80490196 0x12f4238846b097e 0x16bc2d680130042) (w 0xe7c000801d0742 0xcc34f801b0b82 0x4842d885b30b5e 0x136a015c39f0742)))))) (q (q (q (q (q (w 0x6f401f402d8042 0x174c00f8516805f 0x16408a81111022 0x5740b38011006e) (w 0xb401584170836 0x8425f84bd08e2 0x7e0008013003a 0x7c10e845d02f5)) (q (w 0x8425e80130742 0xc8200fc01d0002 0x196c02c80fb0956 0x187436a858e8067) (w 0x2ba019c0190066 0x13c00c81210ac6 0x4441881470322 0xe7c32d80370066))) (q (q (w 0x88406b821d0366 0x4401989f48073 0x107414681ad0342 0x8840d980d70072) (w 0xac23884bf043a 0x8425e8061006a 0xb400f83a10002 0xe7c009801b003a)) (q (w 0xe60e085148067 0x12fa01dc2e30335 0x18401a847101e6 0xe840008021097a) (w 0x6c00e802d003e 0x196c0b1403d873e 0xe7c00f80610036 0x86401681210742)))) (q (q (q (w 0x3a01fc0330026 0x24e2020c1650c86 0xf2024c41f057a 0x1044058049035a) (w 0xd423884bf10fa 0xe8400084bd00c2 0xe7c00d802d003e 0xfc00e879d0066)) (q (w 0xe2020c0130042 0xe72024c65b0de6 0x4843e5804908de 0xf60d0803c8093) (w 0xdc38e803b0071 0x1040248011007a 0x57401f821f0366 0x12fc20a865b0066))) (q (q (w 0x84030802b0242 0xb400f83a10002 0x61cf80130036 0x2d41cd814f10fd) (w 0x6f431f81cf005e 0x7c03080350002 0x6c00e8021005a 0x6009839f0742)) (q (w 0x194a00dc0530031 0x110a00ec8e10006 0xc054401f8cc6 0xae0b785a08043) (w 0xb609084d100a1 0x852017c0651369 0xc023403382ba 0x4e426640398906))))) (q (q (q (q (w 0xf605481cc8077 0x14da01dc03b0c19 0x42408785570f46 0x80402e403f8a32) (w 0x11c39887948083 0xc42c98537013e 0x224042803f0082 0xfe01881c70366)) (q (w 0x10608487890a31 0x10602087a30aad 0x15ec30f84270079 0x25dc0f98786807b) (w 0x14dc0188593013e 0x18f201fc041007e 0x1642f3803d0272 0x3c201ec57b007e))) (q (q (w 0x183201ec03d045e 0xe8401e8557021a 0x15ec02380a90a0a 0x4e4000860c807b) (w 0x4c306403d807a 0x4a01fc03d0272 0xe842f34013807a 0x6bc20b82aa807b)) (q (w 0x10b4213861b0c3e 0x15ec2f38047099a 0x1462020c03f0152 0x4c3068041022e) (w 0x11c01f857b0ec2 0x7842bd40138152 0xee023803a807f 0xfe0098121007d)))) (q (q (q (w 0x4e00981250b7d 0xf6054803f0079 0x10a009c0130c1a 0xfd2009c013007a) (w 0x684009403d9096 0xee000803a807f 0x14dc2df88510f49 0x4c0898119022e)) (q (w 0xee054803a8027 0xe84009c0130c19 0x185421785e70083 0x187c16e88030076) (w 0xec02085e7084a 0xdc009403f807e 0xec01f861f084a 0xde01e81d48027))) (q (q (w 0x14ba01dc0030025 0x109c28f403d8232 0xfe38d81a30a6a 0x21d2020c0010b15) (w 0x13542c54047833a 0x13542fd40498b22 0x13543f0404b8c02 0x4405c8441071a)) (q (w 0xb626a802c809b 0x1360bb804d0241 0x134027c7770241 0xb4304404d8002) (w 0x1460d58120805b 0x5c2029c19302f9 0x1562b981c70012 0x7143d481210062))))))) (q (q (q (q (q (q (w 0xc400086b30f52 0x14602881770242 0x48401880550389 0xc2f7801880ab) (w 0xc422086bb00aa 0x8fc0f481b302ee 0x1aca001c0510242 0x48411f80030406)) (q (w 0x16aa001c00100a2 0x83a028c5a109a2 0x6cc0018225009a 0x8c422080510982) (w 0x14600080030242 0x24423682df05a1 0x1acc11881c3038a 0x402881210062))) (q (q (w 0x25bc00940038006 0x1560c980f480a3 0x40bb80431019 0x25c40ab824680af) (w 0x6ec0908057035e 0x13041ff40578002 0xa6c509405d898a 0xb402b804d00ba)) (q (w 0x14a02ec1210882 0x14e02b8059009a 0x1314224815b1425 0x14c090844100b2) (w 0x15c016805d082a 0x9bc488402d8002 0x169c26a85a080a7 0x155426a854c80af)))) (q (q (q (w 0x1760d4812080b3 0x12a030c0dd0095 0xc029805701be 0x854016812102ee) (w 0x13426080570372 0x14c01687a90026 0x409081770006 0xb400080488097)) (q (w 0x12c029c1210062 0x1aa423682de8097 0x134260805700a2 0x8c4112802d0006) (w 0x402981210096 0xb400086b28007 0x17440640038006 0x40bb80430002))) (q (q (w 0x48411a81de805b 0x9fc11f404b8002 0x5dc021802d0096 0x482016c0010242) (w 0x401686b30f9e 0x15401b404b8006 0x1b3c09080310d76 0x1acc383815d0096)) (q (w 0x1360018001005a 0x4840268231113d 0xb4359800302ee 0x23243ac404d8002) (w 0xc20b84c50986 0x1aec36781310d66 0x4840188001005a 0xe025804d076a))))) (q (q (q (q (w 0x1acc353804f02c1 0x409080030022 0xc4738010805b 0x912016c121005a) (w 0x4411886b302c2 0x4090802d0006 0x4c0ae808c8097 0x164030890b0426)) (q (w 0x80c000804900ae 0xc4260804b0882 0xb41188235044a 0x67400180110242) (w 0xe09080030022 0x4204402d899a 0x12e0ab80d48093 0xe92026c7e31019))) (q (q (w 0x1dfa027c04300c6 0xef400940518006 0x15622783c280a7 0x20a202bc44f0781) (w 0xc7400940598006 0x186227868e80bb 0x6a032c44f0151 0x88c009401b889e)) (q (w 0x1b61df801280d7 0x1a200fc01f0025 0x4a001c003089e 0x120c016401383a2) (w 0x1be086804080d3 0x160411a81a30085 0x14fa039c0010e9a 0x102037c07300de)))) (q (q (q (w 0x1be03785210226 0x1bc28181170081 0x1be33c85cc8083 0x1ce003800b001a) (w 0x1ba03bc99f0c0d 0x1dea003c0070016 0x102005c043009e 0xfc016406980d2)) (q (w 0x1e4022800e807f 0xb2037c1a70562 0x8bc121407d8842 0x2061f1860680ff) (w 0xb2028c0510031 0x1f43054083895a 0x10a4448808280fb 0x1a8c0d286090c0e))) (q (q (w 0x18da041c0310882 0x6940418891026e 0x162a041c047111e 0x182c210803100a2) (w 0x20c02384ad0c12 0x12b403e860880a3 0x11c018858b0072 0x1ad201cc0510106)) (q (w 0x11e1f387ab11c6 0x10a01dc03b0749 0x4c12240518002 0x411d40138406) (w 0x1922009c01300fb 0xa4031807b00e6 0x10c01d809b033e 0xdbc1ba804313de)))))) (q (q (q (q (q (w 0x7da009c01300da 0x1b6437821b05a6 0x50203dc1190b79 0x184016408388f6) (w 0x694409824480c3 0x5fc406408585e6 0x45c28b4087874e 0xe9c4aa880c8113)) (q (w 0x21c04484270022 0x2822043c3a7106a 0x11433c405f80be 0x202436e80790562) (w 0x17e1d3883500be 0x25c245804b10c9 0xa4404802504b6 0x68436e83a7106a))) (q (q (w 0x1c095805e8097 0x622003c3a7106a 0x940258007001a 0x20d436e88090052) (w 0x7da003c3a70342 0x215a012c04700ae 0x9a023c0550d6a 0x11a013c14f02a6)) (q (w 0x1eac0b385e307ce 0x215c012895e808f 0x9c4b34025808e 0x9e1cf804303fe) (w 0x168200ec01d0059 0x6a403f82451362 0x20340188041013e 0xc611d81df0a5e)))) (q (q (q (w 0x37c1d181790075 0x182a023c39f0bf6 0x177449b8425006e 0xe8c0108047005a) (w 0x940164037873e 0xc402180370b42 0xe7c1d1803b0042 0xec4fc8030804b)) (q (w 0x942c583a3073e 0x9c3074025873e 0x120c23b86070b16 0xe7c01d803108fe) (w 0x67c04d40278746 0xc401380250086 0x961cf83a30076 0x10c41a86430cf1))) (q (q (w 0x16c0148074804f 0x67c2048835008a 0x25541cf8043106a 0x52018c39f0086) (w 0x102401880270052 0xe7c0128017106a 0x1ec00389cc802b 0x1e49084250856)) (q (w 0x5c0038059139d 0xe7c01280430076 0x7fc03440278746 0x54003802701d6) (w 0xe8c01d8043002e 0x1e0128021073e 0xe7c00380230475 0x564d0802a800f))))) (q (q (q (q (w 0x8630584230059 0x8ea011c2650105 0x1c1a683470d7e 0x28446c40258002) (w 0x9400380190226 0x9e164802c804b 0x8e01180530df1 0xa601587770475)) (q (w 0x108c00880850c15 0x8c30340118862 0xec11d880d0022 0x7bc0518029005a) (w 0x196402081130c1e 0x9400380b10032 0x1b9401c823a8023 0x19640898011004e))) (q (q (w 0x400380b10032 0x4401e85248023 0x1c1d240238002 0x203411a803e804b) (w 0x43bb86e303be 0x1c295853908f6 0x6a008c0110046 0x182001c003000e)) (q (w 0x134008401b800e 0x812008c00100fa 0x18c10d402380c6 0x20d40088043004a) (w 0xed40198412804f 0x6e446b8459052e 0x2784020830b01be 0x9c1d580250046)))) (q (q (q (w 0x132c26480110086 0x20d400380190006 0x8b409b800a804b 0x9e0088043000e) (w 0x6e446b83f90429 0x10401383ab01be 0x1084490802313c2 0x10c01289cd0856)) (q (w 0x6400184c90022 0x6d2001c835000e 0x2c1558577018e 0x18c00381a705e6) (w 0xb2005c0110086 0x240b940238102 0x442bb82f300de 0xc032801a8013))) (q (q (w 0x2484005807a8037 0x21c4cf842f0846 0x1da012c0030036 0x944ce801b0852) (w 0x108c40e40258006 0x20d400d808112da 0x400180250c0e 0xc4aa80108007)) (q (w 0x42001c01100a2 0x4dc0c74017802e 0x20d40278043033e 0x2200dc011000e) (w 0x2600880430016 0x11ec08c80710059 0x1dc075847b0042 0xec00c801b0012))))))))) (q (q (q (w 0x5403980030092 0x440038835009e 0x2600b80030026 0x1c4d28035001d) (w 0x19c1f2801e8017 0x3e129830f0436 0xbb4175834b0549 0x64439846b003a)) (q (w 0x1c6410b829f000e 0x2c17f80670342 0x1b4009800700ba 0x102401d802f001e) (w 0x10c00180090036 0x34035400b8022 0x1024001800b000a 0x1600880430012))) (q (w 0x3c03682c90045 0x181c2428409005e 0x10c001803b0036 0x142f680090022) (w 0x40048777000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h16 h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z1437 84),(R Z2726 u181 181),(R Z4129 u109 109)⟩,⟨(R u65 Z434 65),(R u34 Z1810 34),(R u63 Z3030 63),(R u65 Z434 65)⟩,⟨(R Z721 u80 80),Z2057,Z3900,(R Z721 u80 80)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2299 u47 47) u173 173),Z4035,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2808 63),Z4163⟩,⟨(R u15 Z519 15),Z1881,(R (R Z3122 u123 123) u128 128),(R u15 Z519 15)⟩,⟨(R u16 Z794 16),(R u98 Z2157 98),Z3923,(R u16 Z794 16)⟩,⟨(R u84 Z1215 84),(R u127 (R u111 Z2416 111) 127),Z4056,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2901,(R u65 Z238 65)⟩,⟨Z600,Z1958,(R u63 Z3232 63),Z600⟩,⟨Z961,(R u111 Z2209 111),Z3945,Z961⟩,⟨Z1280,(R (R Z2538 u81 81) u114 114),Z4077,Z1280⟩⟩,⟨⟨Z333,(R u98 Z1739 98),Z2958,Z333⟩,⟨Z650,Z2020,Z3582,Z650⟩,⟨Z1037,Z2255,Z4017,Z1037⟩,⟨(R (R Z1389 u95 95) u123 123),Z2664,Z4108,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1443 u90 90),Z2745,Z4136⟩,⟨(R u65 Z446 65),(R u98 Z1829 98),(R u63 Z3037 63),(R u65 Z446 65)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2065,Z3905,(R u16 (R u15 Z779 15) 16)⟩,⟨(R Z1176 u95 95),Z2330,(R Z4040 u109 109),(R Z1176 u95 95)⟩⟩,⟨⟨(R u84 Z184 84),Z1502,(R u63 Z2817 63),(R u84 Z184 84)⟩,⟨Z541,(R Z1904 u109 109),(R u63 Z3137 63),Z541⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,Z3928,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1225 84),(R u16 Z2448 16),Z4062,(R u84 Z1225 84)⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z288⟩,⟨Z611,(R (R Z1982 u47 47) u167 167),(R u63 Z3238 63),Z611⟩,⟨(R u84 (R u82 Z998 82) 84),Z2226,Z3950,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2615 u179 179),Z4082,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z347 u79 79),Z1770,(R (R Z2964 u123 123) u125 125),(R Z347 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),Z2040,Z3639,(R (R Z668 u79 79) u109 109)⟩,⟨Z1065,Z2259,Z4021,Z1065⟩,⟨Z1394,Z2681,Z4112,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1470 u31 31) u157 157),(R Z2751 u125 125),Z4153⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),(R Z3094 u188 188),(R u65 Z452 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2093,Z3909,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2368,Z4046,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z189 u66 66),(R u126 Z1530 126),(R u63 Z2824 63),(R Z189 u66 66)⟩,⟨Z548,(R u98 Z1937 98),(R u126 Z3220 126),Z548⟩,⟨Z935,(R (R Z2193 u47 47) u171 171),Z3934,Z935⟩,⟨(R Z1232 u86 86),(R u111 Z2466 111),Z4068,(R Z1232 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 (R u65 Z1694 65) 98),Z2930,(R u15 Z308 15)⟩,⟨Z615,(R u111 Z1989 111),(R u63 Z3270 63),Z615⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2233,Z3955,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1344,Z2636,Z4094,Z1344⟩⟩,⟨⟨Z392,Z1791,(R u126 Z2997 126),Z392⟩,⟨Z702,Z2046,Z3756,Z702⟩,⟨(R (R Z1072 u81 81) u86 86),Z2266,Z4025,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1413,(R u84 Z2691 84),Z4118,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1490,Z2782,Z4158⟩,⟨(R (R Z509 u66 66) u90 90),Z1854,Z3117,(R (R Z509 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u98 Z2145 98),Z3915,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1192,(R u126 Z2374 126),Z4052,Z1192⟩⟩,⟨⟨(R u65 Z231 65),Z1606,(R Z2881 u184 184),(R u65 Z231 65)⟩,⟨(R Z560 u79 79),(R u98 Z1948 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z560 u79 79)⟩,⟨(R u84 Z951 84),Z2198,Z3938,(R u84 Z951 84)⟩,⟨Z1248,Z2511,Z4073,Z1248⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1731 98),(R Z2938 u185 185),(R u15 Z320 15)⟩,⟨(R u15 Z621 15),Z2011,(R u63 Z3274 63),(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2250,Z3959,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2645 u119 119) u123 123),Z4103,(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R Z403 u80 80),Z1796,(R u63 Z3023 63),(R Z403 u80 80)⟩,⟨Z716,Z2053,Z3866,Z716⟩,⟨Z1136,Z2271,Z4030,Z1136⟩,⟨Z1427,Z2716,Z4122,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1438 84),Z2732,(R Z4130 u109 109)⟩,⟨(R u65 Z437 65),(R u98 Z1826 98),(R u63 Z3031 63),(R u65 Z437 65)⟩,⟨(R Z723 u80 80),Z2059,Z3901,(R Z723 u80 80)⟩,⟨Z1156,(R (R Z2300 u47 47) u173 173),Z4037,Z1156⟩⟩,⟨⟨Z139,(R (R Z1499 u95 95) u125 125),(R u63 Z2811 63),Z4165⟩,⟨Z522,Z1888,(R Z3123 u128 128),Z522⟩,⟨(R u16 Z795 16),(R u98 Z2160 98),Z3924,(R u16 Z795 16)⟩,⟨Z1216,(R u127 (R u111 Z2425 111) 127),Z4059,Z1216⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2904,(R u65 Z239 65)⟩,⟨Z601,Z1961,(R u63 Z3233 63),Z601⟩,⟨Z962,(R u111 Z2214 111),Z3946,Z962⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2539 u81 81) u114 114),Z4079,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z336,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2959 u123 123) u125 125),Z336⟩,⟨Z652,Z2021,Z3632,Z652⟩,⟨Z1038,Z2256,Z4018,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),Z2678,Z4109,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,(R (R Z2747 u119 119) u125 125),Z4137⟩,⟨(R u65 Z447 65),(R u98 Z1836 98),Z3079,(R u65 Z447 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2076,Z3906,(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z4041,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z185,Z1503,(R u63 Z2820 63),Z185⟩,⟨Z542,Z1905,(R u63 Z3138 63),Z542⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2170,Z3929,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z2456 u47 47) u176 176),Z4063,(R u84 Z1226 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z612 u80 80),(R (R Z1983 u47 47) u167 167),(R u63 Z3241 63),(R Z612 u80 80)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2229,(R Z3951 u109 109),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1290 18),(R Z2616 u179 179),(R Z4084 u109 109),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z348 u79 79),Z1779,Z2965,(R Z348 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z2041,Z3644,(R (R Z670 u79 79) u109 109)⟩,⟨Z1069,Z2261,Z4022,Z1069⟩,⟨Z1400,(R u84 Z2682 84),(R Z4114 u109 109),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1471 u31 31) u157 157),(R (R Z2752 u119 119) u125 125),Z4154⟩,⟨Z455,(R u98 Z1841 98),(R Z3096 u188 188),Z455⟩,⟨(R u16 (R u15 Z784 15) 16),Z2106,Z3912,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1182,(R u126 Z2369 126),Z4047,Z1182⟩⟩,⟨⟨(R u65 Z221 65),(R u126 Z1536 126),(R u63 Z2826 63),(R u65 Z221 65)⟩,⟨Z554,(R u98 Z1938 98),(R u126 Z3221 126),Z554⟩,⟨(R u84 Z948 84),(R (R Z2195 u47 47) u171 171),Z3935,(R u84 Z948 84)⟩,⟨Z1235,(R (R Z2487 u80 80) u128 128),(R Z4069 u109 109),Z1235⟩⟩,⟨⟨(R u15 Z309 15),(R u98 (R u65 Z1695 65) 98),(R Z2933 u185 185),(R u15 Z309 15)⟩,⟨(R Z616 u80 80),(R u111 Z1999 111),(R u63 Z3271 63),(R Z616 u80 80)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2235,Z3956,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1356,(R (R Z2641 u119 119) u123 123),Z4096,Z1356⟩⟩,⟨⟨Z398,Z1792,(R u126 Z3003 126),Z398⟩,⟨Z704,Z2047,Z3765,Z704⟩,⟨(R (R Z1074 u81 81) u86 86),Z2267,Z4026,(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1420 u20 20),(R u84 Z2692 84),Z4119,(R Z1420 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1494 u95 95),(R u126 Z2787 126),Z4159⟩,⟨(R (R Z510 u66 66) u90 90),Z1866,(R (R Z3118 u123 123) u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨(R u16 Z790 16),(R u98 Z2148 98),Z3916,(R u16 Z790 16)⟩,⟨Z1202,(R u126 Z2375 126),Z4053,Z1202⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1628 u31 31) u160 160),(R Z2883 u184 184),(R u65 Z232 65)⟩,⟨(R Z564 u79 79),(R u98 Z1949 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z564 u79 79)⟩,⟨(R u84 Z952 84),(R u111 Z2201 111),Z3941,(R u84 Z952 84)⟩,⟨Z1273,Z2513,Z4074,Z1273⟩⟩,⟨⟨Z329,(R u98 Z1732 98),Z2946,Z329⟩,⟨(R u15 Z622 15),Z2013,Z3317,(R u15 Z622 15)⟩,⟨(R u84 Z1021 84),Z2252,Z3981,(R u84 Z1021 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),(R Z4104 u109 109),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R Z404 u80 80),Z1798,(R u63 Z3024 63),(R Z404 u80 80)⟩,⟨Z717,Z2054,Z3868,Z717⟩,⟨(R (R Z1151 u31 31) u151 151),Z2273,Z4031,(R (R Z1151 u31 31) u151 151)⟩,⟨(R u84 Z1428 84),(R Z2721 u181 181),(R Z4124 u109 109),(R u84 Z1428 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1439,Z2733,(R Z4131 u109 109)⟩,⟨(R u65 Z440 65),(R u98 Z1827 98),(R u63 Z3035 63),(R u65 Z440 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2060,Z3902,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1158,(R (R Z2302 u47 47) u173 173),Z4038,Z1158⟩⟩,⟨⟨Z172,Z1500,(R u63 Z2814 63),Z172⟩,⟨(R u15 Z530 15),Z1894,(R u63 Z3135 63),(R u15 Z530 15)⟩,⟨(R u16 Z796 16),(R u98 Z2161 98),Z3925,(R u16 Z796 16)⟩,⟨Z1217,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4060,Z1217⟩⟩,⟨⟨Z275,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z275⟩,⟨Z606,Z1971,(R u63 Z3234 63),Z606⟩,⟨Z963,(R Z2220 u123 123),Z3948,Z963⟩,⟨(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z4080,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z342,Z1746,(R (R Z2960 u123 123) u125 125),Z342⟩,⟨(R (R Z666 u79 79) u109 109),Z2031,Z3633,(R (R Z666 u79 79) u109 109)⟩,⟨Z1063,Z2257,Z4019,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),Z2679,Z4110,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1464,(R (R Z2748 u119 119) u125 125),Z4138⟩,⟨(R u65 Z449 65),(R u98 Z1837 98),(R Z3092 u188 188),(R u65 Z449 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2077,Z3907,(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z4044,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u84 Z186 84),Z1508,(R u63 Z2821 63),(R u84 Z186 84)⟩,⟨Z546,(R u98 Z1932 98),(R u63 Z3139 63),Z546⟩,⟨Z917,(R (R Z2191 u47 47) u171 171),(R Z3930 u109 109),Z917⟩,⟨(R u84 Z1227 84),(R u111 Z2462 111),Z4066,(R u84 Z1227 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z613 u80 80),(R (R Z1984 u47 47) u167 167),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R Z613 u80 80)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2230,Z3952,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1341,(R Z2620 u179 179),Z4086,Z1341⟩⟩,⟨⟨(R Z352 u79 79),Z1780,(R u126 Z2992 126),(R Z352 u79 79)⟩,⟨Z671,Z2043,Z3691,Z671⟩,⟨(R (R Z1070 u81 81) u86 86),Z2262,Z4023,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1401,(R u84 Z2683 84),Z4115,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1473 u31 31) u157 157),Z2753,Z4155⟩,⟨Z486,Z1850,Z3111,Z486⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z2112 u109 109),Z3913,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1190,Z2370,Z4048,Z1190⟩⟩,⟨⟨(R u65 Z225 65),(R u126 Z1542 126),Z2859,(R u65 Z225 65)⟩,⟨Z558,(R u98 Z1942 98),(R u126 Z3222 126),Z558⟩,⟨(R u84 Z949 84),(R (R Z2196 u47 47) u171 171),Z3936,(R u84 Z949 84)⟩,⟨Z1236,Z2488,Z4070,Z1236⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R Z1729 u2 2) 34),(R Z2934 u185 185),(R u15 Z318 15)⟩,⟨(R Z617 u80 80),(R u111 Z2002 111),(R u63 Z3272 63),(R Z617 u80 80)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2240,Z3957,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2642 u119 119) u123 123),Z4098,(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R Z400 u80 80),Z1794,(R (R Z3015 u90 90) u114 114),(R Z400 u80 80)⟩,⟨Z706,Z2051,Z3773,Z706⟩,⟨(R u18 Z1077 18),Z2268,Z4028,(R u18 Z1077 18)⟩,⟨(R u84 Z1425 84),(R u84 Z2693 84),Z4120,(R u84 Z1425 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R u126 Z2793 126),Z4160⟩,⟨Z512,Z1867,(R (R Z3119 u123 123) u128 128),Z512⟩,⟨(R u16 Z792 16),(R u98 Z2151 98),Z3918,(R u16 Z792 16)⟩,⟨(R u84 Z1213 84),(R Z2377 u109 109),Z4054,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1643,(R Z2884 u184 184),(R u65 Z233 65)⟩,⟨Z565,(R u98 Z1950 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z565⟩,⟨(R u84 Z953 84),(R u111 Z2203 111),Z3943,(R u84 Z953 84)⟩,⟨Z1274,Z2525,Z4075,Z1274⟩⟩,⟨⟨Z330,(R u98 Z1735 98),Z2947,Z330⟩,⟨Z628,Z2016,Z3488,Z628⟩,⟨Z1023,Z2253,Z3987,Z1023⟩,⟨Z1370,Z2647,Z4105,Z1370⟩⟩,⟨⟨(R Z405 u80 80),Z1799,(R u63 Z3025 63),(R Z405 u80 80)⟩,⟨(R Z719 u80 80),Z2055,Z3895,(R Z719 u80 80)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2275,Z4032,(R (R Z1153 u31 31) u151 151)⟩,⟨(R u84 Z1429 84),(R Z2722 u181 181),(R Z4127 u109 109),(R u84 Z1429 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u84 Z1440 84),Z2736,Z4135⟩,⟨(R u65 Z443 65),(R u98 Z1828 98),(R u63 Z3036 63),(R u65 Z443 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2064,Z3903,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1167,Z2329,Z4039,Z1167⟩⟩,⟨⟨(R u84 Z175 84),Z1501,(R u63 Z2815 63),(R u84 Z175 84)⟩,⟨(R u15 Z531 15),(R Z1900 u109 109),(R u63 Z3136 63),(R u15 Z531 15)⟩,⟨(R u16 Z797 16),(R u98 Z2163 98),Z3927,(R u16 Z797 16)⟩,⟨Z1218,Z2435,Z4061,Z1218⟩⟩,⟨⟨Z282,(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z282⟩,⟨Z607,(R (R Z1979 u47 47) u167 167),(R u63 Z3237 63),Z607⟩,⟨(R u84 (R u82 Z997 82) 84),Z2223,Z3949,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2594,Z4081,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z345,Z1763,(R (R Z2961 u123 123) u125 125),Z345⟩,⟨(R (R Z667 u79 79) u109 109),Z2033,Z3635,(R (R Z667 u79 79) u109 109)⟩,⟨Z1064,Z2258,Z4020,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),(R u84 Z2680 84),Z4111,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1469 u31 31) u157 157),(R (R Z2750 u119 119) u125 125),Z4139⟩,⟨(R u65 Z450 65),(R u98 Z1839 98),(R Z3093 u188 188),(R u65 Z450 65)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2088,(R Z3908 u109 109),(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z2367 126),Z4045,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u84 Z187 84),Z1529,(R u63 Z2823 63),(R u84 Z187 84)⟩,⟨Z547,(R u98 Z1936 98),(R u63 Z3140 63),Z547⟩,⟨Z934,(R (R Z2192 u47 47) u171 171),Z3931,Z934⟩,⟨Z1228,(R u111 Z2463 111),Z4067,Z1228⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),Z2912,Z300⟩,⟨(R Z614 u80 80),Z1985,(R u63 Z3269 63),(R Z614 u80 80)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2231,Z3953,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1343,Z2624,Z4092,Z1343⟩⟩,⟨⟨Z353,Z1781,Z2994,Z353⟩,⟨(R u16 Z687 16),Z2044,Z3697,(R u16 Z687 16)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2265,(R Z4024 u109 109),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1404,Z2690,Z4116,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1478,(R u126 Z2781 126),Z4156⟩,⟨Z498,Z1852,Z3113,Z498⟩,⟨(R u16 (R u15 Z786 15) 16),Z2117,Z3914,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1191,(R u126 Z2371 126),Z4050,Z1191⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1547 u86 86) u90 90),(R Z2880 u184 184),(R u65 Z226 65)⟩,⟨(R Z559 u79 79),(R u98 Z1943 98),(R u126 Z3223 126),(R Z559 u79 79)⟩,⟨(R u84 Z950 84),(R u111 Z2197 111),Z3937,(R u84 Z950 84)⟩,⟨Z1247,Z2499,Z4071,Z1247⟩⟩,⟨⟨Z319,(R u98 Z1730 98),(R Z2935 u185 185),Z319⟩,⟨Z618,(R Z2007 u119 119),(R u63 Z3273 63),Z618⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2242,Z3958,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2643 u119 119),Z4100,(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R Z401 u80 80),Z1795,(R u63 Z3019 63),(R Z401 u80 80)⟩,⟨Z715,Z2052,Z3854,Z715⟩,⟨Z1129,Z2269,Z4029,Z1129⟩,⟨Z1426,Z2700,Z4121,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),(R (R Z2802 u86 86) u114 114),Z4162⟩,⟨(R u15 Z518 15),Z1872,(R (R Z3120 u123 123) u128 128),(R u15 Z518 15)⟩,⟨(R u16 Z793 16),(R u98 Z2154 98),Z3922,(R u16 Z793 16)⟩,⟨(R u84 Z1214 84),(R u127 (R u111 Z2414 111) 127),(R Z4055 u109 109),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1654 u95 95) u128 128),Z2898,(R u65 Z237 65)⟩,⟨Z595,Z1955,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z595⟩,⟨Z960,(R u111 Z2207 111),Z3944,Z960⟩,⟨Z1277,(R (R Z2537 u81 81) u114 114),Z4076,Z1277⟩⟩,⟨⟨Z332,(R u98 Z1736 98),Z2948,Z332⟩,⟨(R u15 Z634 15),Z2019,Z3489,(R u15 Z634 15)⟩,⟨Z1025,Z2254,Z3995,Z1025⟩,⟨Z1381,Z2652,Z4106,Z1381⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1800 34),(R u63 Z3029 63),(R u1 Z424 1)⟩,⟨(R Z720 u80 80),Z2056,Z3896,(R Z720 u80 80)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2297 u47 47) u173 173),Z4034,(R (R Z1154 u31 31) u151 151)⟩,⟨Z1430,(R Z2724 u181 181),(R Z4128 u109 109),Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
