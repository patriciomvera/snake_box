import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 15637749897) (lf 101553310987325458780586000) (lf 1099011914909499570)) (node (lf 43432789811215) (lf 864788446778294416) (lf 66526426882133) (lf 3277117)) (node (lf 47832446984199) (lf 4362592311) (lf 6376087583) (lf 10940022812)) (node (lf 53328528744465) (lf 14564335817) (lf 108807751488355205353373736) (lf 126455514972206))) (node (node (node (lf 13355786375) (lf 15033303136) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 63228026200147) (lf 70376865300568)) (node (lf 927837190414786694) (lf 1482931) (lf 136904298930391) (lf 3244397)) (node (lf 396334361072533512) (lf 1630403) (lf 123710025212065) (lf 11677319198)) (node (lf 319523) (lf 927853687049044106) (lf 131407546245291) (lf 12214730806))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 131403519221931) (lf 14564368595) (lf 16376496348)) (node (lf 3422740499) (lf 12953510069) (lf 9150593986187708924056) (lf 105562780467216)) (node (lf 2213753419977885646860) (lf 1630279) (lf 133606435250403) (lf 11678277678)) (node (lf 1876149) (lf 15906480269) (lf 15906480301) (lf 13825065027))) (node (node (lf 11476885643) (lf 62126769446959) (lf 119311441748167) (lf 8657838145)) (node (lf 86321931657363) (lf 864791196094234776) (lf 12839366271999003951132) (lf 100065759117336)) (node (lf 18144022470673) (lf 127007486173319) (lf 57181517430822) (lf 15704809578)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 576522881690370096) (lf 16241942642)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 123709085573321) (lf 16712114419)) (node (lf 43432789794823) (lf 133602945179827) (lf 53332287348761) (lf 3293509)) (node (lf 118207768879239) (lf 4228309023) (lf 15101321431) (lf 13087506460)) (node (lf 106113677893785) (lf 14564270217) (lf 136904835670185) (lf 136351119769646))) (node (node (node (lf 11208417415) (lf 15704342629) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 133605092925651) (lf 16712114409)) (node (lf 2951695242168969052168) (lf 2007221) (lf 136903762043033) (lf 3277173)) (node (lf 14563877015) (lf 696393) (lf 123709890961617) (lf 1597470)) (node (lf 1400995) (lf 6241787981) (lf 131407411962027) (lf 13087801408))) (node (node (node (lf 900812294652502150) (lf 136355683172466) (lf 900812294652502150) (lf 900812294652502150)) (lf 131403384938639) (lf 16443449557) (lf 1056831)) (node (lf 12013707411) (lf 12953510041) (lf 4501428942933745877066) (lf 9664413712)) (node (lf 121506572230797) (lf 56630687948871) (lf 827491) (lf 12886237248)) (node (lf 56628540203047) (lf 423382350740144142) (lf 16040943791) (lf 737347))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 122609976631495) (lf 3293443)) (node (lf 954862087250813074) (lf 1116998272919339160) (lf 123709890863261) (lf 113259898847256)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 131407143526599) (lf 16241680498)) (node (lf 8486322021408760414342) (lf 44535523155985) (lf 63228563054643) (lf 13825163342)))) (node (node (node (node (lf 1597579) (lf 15435874394) (lf 1597579) (lf 1597579)) (lf 15772016811) (lf 123709085524113) (lf 16443662517)) (node (lf 96216999387271) (lf 16308953267) (lf 66526963769429) (lf 3211601)) (node (lf 819738705199775878) (lf 576496490592469024) (lf 1843297) (lf 123155772080156)) (node (lf 123708011454621) (lf 50033081294923) (lf 1925227) (lf 113261912113206))) (node (node (node (lf 1122313) (lf 16241279077) (lf 1122313) (lf 1122313)) (lf 26941189349415) (lf 963886882651390098) (lf 8255332459)) (node (lf 114910844559501) (lf 34088551858198) (lf 136904298930377) (lf 3187075)) (node (lf 1269787) (lf 1745091) (lf 1013431976714764448) (lf 15033171998)) (node (lf 1384611) (lf 14832738507) (lf 1071986469458493610) (lf 123158187999296))) (node (node (lf 2730307288387953983499) (lf 1071953480082833550) (lf 16443416725) (lf 70376932229182)) (node (lf 12013756563) (lf 16711606425) (lf 4501428942383386017818) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 1876195) (lf 14362632278)) (node (lf 100617059377319) (lf 114912858300559) (lf 1076488969238724782) (lf 1876163))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 999917878962176198) (lf 3195173)) (node (lf 17044108140551) (lf 1458346) (lf 1008927826794610844) (lf 10201374744)) (node (lf 53330676293663) (lf 5436416071) (lf 1071984270166999206) (lf 11677491246)) (node (lf 11879653543) (lf 53331750412305) (lf 549502383035138098) (lf 126457662455886)))) (node (node (node (node (lf 4764803079) (lf 16643981402) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 1008921229322158224) (lf 2039929)) (node (lf 113811198697607) (lf 4094074931) (lf 123709622509781) (lf 3162467)) (node (lf 963870385950048390) (lf 581699) (lf 4722803383716721328160) (lf 10469900316)) (node (lf 123708011454609) (lf 50033081278475) (lf 549498535348355114) (lf 12214640694))) (node (node (node (lf 92919001325703) (lf 15435956326) (lf 92919001325703) (lf 92919001325703)) (lf 279249568330465294) (lf 5704933397) (lf 16376496348)) (node (lf 7674638256168252850316) (lf 12282388631) (lf 8265118743802991411352) (lf 9663922192)) (node (lf 10537361555) (lf 1745101) (lf 1859683) (lf 917534)) (node (lf 1482921) (lf 15906513101) (lf 13429720636300764741676) (lf 128655746220096))) (node (node (lf 13624254603) (lf 26941189365777) (lf 423386749323591702) (lf 8658034785)) (node (lf 15944596496403) (lf 12953395353) (lf 53332555816989) (lf 85772107743256)) (node (lf 990879889489035404) (lf 127008023060679) (lf 1892455) (lf 1876131)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 576522881959002192) (lf 15705071722))) (node (node (lf 918828892453707914) (lf 864788446912544936) (lf 999917878962077846) (lf 3211559)) (node (lf 30238650327059) (lf 11946770586) (lf 6510338127) (lf 10201464856)) (node (lf 35736342732817) (lf 14027399367) (lf 1071983720075411622) (lf 11677679662)) (node (lf 11879653513) (lf 62128917192777) (lf 133605898215603) (lf 136353267253326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 101553901350691461164236816) (lf 133605831098546)) (node (lf 43433863553039) (lf 1466419) (lf 48934106603545) (lf 3178821)) (node (lf 100615582834835) (lf 4362592303) (lf 6376054863) (lf 95667980976156)) (node (lf 53330676293657) (lf 15638077641) (lf 136904835915977) (lf 128654538260526))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 63228026216531) (lf 66528238960728)) (node (lf 927837190347636870) (lf 12148170901) (lf 123709622509721) (lf 3309933)) (node (lf 10268893333) (lf 1663171) (lf 123710025179345) (lf 12214255646)) (node (lf 417827) (lf 1053954476615417994) (lf 130307900334283) (lf 133053121708086))) (node (node (node (lf 110512261243017) (lf 136355146301546) (lf 110512261243017) (lf 110512261243017)) (lf 97318524477583) (lf 14832804051) (lf 16376496348)) (node (lf 5570453523) (lf 12282405017) (lf 67626206978131) (lf 13087408144)) (node (lf 121506840682651) (lf 47834058006599) (lf 8634112179769926238370) (lf 12214255651)) (node (lf 1026919682631073954) (lf 1695823) (lf 1067481769849749676) (lf 13826023502))) (node (node (lf 13624369291) (lf 62125695688721) (lf 119311441748119) (lf 3162371)) (node (lf 117108257235091) (lf 1116998272919437480) (lf 15101305045) (lf 105563317338136)) (node (lf 35736342749213) (lf 127008023044231) (lf 56631426072614) (lf 917539)) (node (lf 127005875298439) (lf 8781650092016033906830) (lf 1990771) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 15033172058) (lf 1597575) (lf 1597575)) (lf 11611234443) (lf 114912858284177) (lf 136905641320661)) (node (lf 43433863667727) (lf 12148170899) (lf 66526426882121) (lf 3342661)) (node (lf 118209782161559) (lf 4228243487) (lf 15101321423) (lf 113260167282716)) (node (lf 123705863938201) (lf 15638012041) (lf 1117020816129425576) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 15705350250) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 118211795902611) (lf 16712114393)) (node (lf 88520417992845) (lf 1499191) (lf 136904298930389) (lf 3309941)) (node (lf 14563877013) (lf 11953940565911115726914) (lf 123709890961569) (lf 13825064990)) (node (lf 1466531) (lf 7315529805) (lf 129207851638955) (lf 113262583201856))) (node (node (lf 900812294652559497) (lf 792729753094504590) (lf 14564368533) (lf 1007711)) (node (lf 10403111059) (lf 16711688375) (lf 3468402267056396386330) (lf 123154966773776)) (node (lf 121506840682637) (lf 47834057990151) (lf 860261) (lf 1335363)) (node (lf 56628003266567) (lf 423382350740111374) (lf 16040911055) (lf 1597530))) (node (node (lf 86321394720907) (lf 106114751783085) (lf 122609976631447) (lf 3350935)) (node (lf 954862087519248530) (lf 1116998272785121432) (lf 15101304989) (lf 117657945423896)) (node (lf 53328528793625) (lf 8486466154191170060422) (lf 131407143526567) (lf 16644333688)) (node (lf 3288670247) (lf 53331750412361) (lf 549502933931933778) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 15704342618) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 1008921229322191048) (lf 16712114389)) (node (lf 113809185431687) (lf 133602945163411) (lf 66526426865689) (lf 3244369)) (node (lf 963853893275631750) (lf 12953460897) (lf 53332287299617) (lf 15369207836)) (node (lf 106113677861009) (lf 58829174317131) (lf 67627280850987) (lf 117659958689846))) (node (node (node (lf 13745036271623) (lf 16242221170) (lf 13745036271623) (lf 13745036271623)) (lf 2287612463763440320526) (lf 1089987672217763986) (lf 8255332443)) (node (lf 6493974569610265067656) (lf 34088551759894) (lf 123709622395033) (lf 3219847)) (node (lf 17044376608779) (lf 1679561) (lf 1013431976714698912) (lf 1875998)) (node (lf 1417379) (lf 15906480331) (lf 1062978719843958954) (lf 12885729344))) (node (node (lf 9597722763) (lf 1071952929991475342) (lf 1761367) (lf 1958111)) (node (lf 14161240211) (lf 12953493657) (lf 1810525) (lf 9664593936)) (node (lf 990879889489084564) (lf 118211393167559) (lf 1908965) (lf 737315)) (node (lf 96218610196615) (lf 131405666967751) (lf 62129722695761) (lf 15435874371))) (node (node (lf 112711552966797) (lf 106114751783057) (lf 8191327264458147414166) (lf 3260709)) (node (lf 30238650343447) (lf 1458330) (lf 1826911) (lf 15369175064)) (node (lf 18143888220177) (lf 5973352521) (lf 8781695141208057757862) (lf 13087653934)) (node (lf 1384615) (lf 62127843434513) (lf 134706483716307) (lf 128656685744206)))) (node (node (node (node (lf 4764917767) (lf 15369764960) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1008921229187940496) (lf 70926621024345)) (node (lf 783705509597364358) (lf 3557187605) (lf 136903762043093) (lf 3309923)) (node (lf 1253401) (lf 614467) (lf 4722803383716452892704) (lf 133051376877596)) (node (lf 864779649611399312) (lf 58829979607051) (lf 549497984988561450) (lf 15369420854))) (node (node (node (lf 110511187370119) (lf 133056342933606) (lf 110511187370119) (lf 110511187370119)) (lf 279249018239107086) (lf 7852466261) (lf 1999084)) (node (lf 7674638256168252850312) (lf 12282290327) (lf 9150593986187843240088) (lf 10939924496)) (node (lf 10537361547) (lf 1876173) (lf 63229100089443) (lf 16241279006)) (node (lf 1876137) (lf 14027432077) (lf 13429734148748914294828) (lf 12885819456))) (node (node (lf 10403045515) (lf 35737416622121) (lf 423386749323493398) (lf 8658034753)) (node (lf 29139004497941) (lf 16711688361) (lf 51133398294557) (lf 10200793112)) (node (lf 34636696870935) (lf 118210990497927) (lf 57731273252903) (lf 15435874339)) (node (lf 127004935774343) (lf 8191291231262545068174) (lf 576522881959002160) (lf 917571))) (node (node (lf 1171471) (lf 797232803100295312) (lf 999917328870719638) (lf 3309863)) (node (lf 30238650327047) (lf 35738221977629) (lf 6510338079) (lf 133051108442136)) (node (lf 53328528777233) (lf 14564270279) (lf 1908841) (lf 123156980039726)) (node (lf 15637815465) (lf 53331750363153) (lf 134156727894226) (lf 14362034262))))) (node (node (node (node (node (lf 1138823) (lf 14362214486) (lf 1138823) (lf 1138823)) (lf 58826892337163) (lf 123709085573325) (lf 2007157)) (node (lf 25840603750411) (lf 11289920812058490978322) (lf 53332287348809) (lf 3195205)) (node (lf 118207768879251) (lf 4362592287) (lf 6376054815) (lf 100066027552796)) (node (lf 53330676293649) (lf 14027399305) (lf 136904835915945) (lf 11677859886))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 50033618214931) (lf 70376865202264)) (node (lf 1187857) (lf 16443154611) (lf 136903762043081) (lf 3285391)) (node (lf 10805780631) (lf 1728707) (lf 123710025179297) (lf 12885426206)) (node (lf 811043) (lf 1679437) (lf 130307900334251) (lf 136351656640566))) (node (node (node (lf 756688309946753158) (lf 16241279088) (lf 756688309946753158) (lf 756688309946753158)) (lf 131403384971431) (lf 16443416787) (lf 1056891)) (node (lf 3025491222364862709779) (lf 16711606453) (lf 67626206978123) (lf 113259361976336)) (node (lf 86322065875085) (lf 56630151028807) (lf 8929260084949279064226) (lf 12215148598)) (node (lf 1368103) (lf 44535523139655) (lf 16040943847) (lf 14362001475))) (node (node (lf 13624500363) (lf 62126769446957) (lf 122610110881991) (lf 3187075)) (node (lf 99516339658901) (lf 1116998272919437464) (lf 123709890928797) (lf 10201096216)) (node (lf 53328528793629) (lf 8486466157489772093634) (lf 131407277777123) (lf 1335408)) (node (lf 6715398561535624495238) (lf 1712209) (lf 67627817787443) (lf 16644595832)))) (node (node (node (node (lf 1204363) (lf 827482) (lf 1204363) (lf 1204363)) (lf 15772000427) (lf 123709085573265) (lf 136905641320629)) (node (lf 96216999387275) (lf 16308936883) (lf 48934106505241) (lf 3162439)) (node (lf 118209782145171) (lf 1581121) (lf 14967038159) (lf 117658213859356)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 917605) (lf 13356032135) (lf 13356032135)) (lf 1062946280693907596) (lf 133604958691475) (lf 16712016089)) (node (lf 97316511015053) (lf 279253416822489110) (lf 123709622493337) (lf 3342709)) (node (lf 14563877001) (lf 1646787) (lf 123709890896033) (lf 14362001438)) (node (lf 1859747) (lf 7315628109) (lf 1071986469458690250) (lf 117660629778496))) (node (node (lf 1138699) (lf 1071953480082866342) (lf 16443482325) (lf 1007679)) (node (lf 12013723795) (lf 12282306713) (lf 4501428942933745877018) (lf 15369109520)) (node (lf 121506572181645) (lf 56630151012359) (lf 893029) (lf 1597603)) (node (lf 56628540137479) (lf 423381800648753166) (lf 16040911023) (lf 15033172035))) (node (node (lf 95118293049483) (lf 97318524526737) (lf 118211661586583) (lf 3178773)) (node (lf 1237015) (lf 12013887643) (lf 14832803997) (lf 10201284632)) (node (lf 35736342749201) (lf 8486466157489704943750) (lf 127008828350631) (lf 100067235512366)) (node (lf 7046766631) (lf 44535523123217) (lf 549502933931933746) (lf 13825253454)))) (node (node (node (node (lf 1597587) (lf 917594) (lf 1597587) (lf 1597587)) (lf 15771984011) (lf 941365585509941392) (lf 16712114357)) (node (lf 113811198713999) (lf 16308920467) (lf 66526963769417) (lf 3244381)) (node (lf 963870386017198226) (lf 12953452704) (lf 4722803383716721393744) (lf 126454307012636)) (node (lf 123705863905425) (lf 58829979623499) (lf 549498535348551754) (lf 12214550582))) (node (node (node (lf 40133852274697) (lf 16644874360) (lf 40133852274697) (lf 40133852274697)) (lf 279249568330498086) (lf 1744981) (lf 8255266907)) (node (lf 7674566190327676371080) (lf 279253416822489110) (lf 136904298930329) (lf 83572547584016)) (node (lf 50029859676187) (lf 1745097) (lf 1013431976446263456) (lf 15435874334)) (node (lf 1482915) (lf 13758980237) (lf 1071985919098699946) (lf 15369502784))) (node (node (lf 10403029131) (lf 1450033) (lf 48934106587207) (lf 1949918)) (node (lf 14161436819) (lf 16711688373) (lf 53332555817045) (lf 133050571571216)) (node (lf 990879889489084556) (lf 127007486189767) (lf 1941733) (lf 1335386)) (node (lf 127005338443943) (lf 122609439694991) (lf 62129454063665) (lf 15436636262))) (node (node (lf 918820095555379338) (lf 106114751766673) (lf 999917878962176150) (lf 3309861)) (node (lf 47830836387863) (lf 1392794) (lf 6510338139) (lf 126454038577176)) (node (lf 35736342732825) (lf 7047094345) (lf 1044962122311188646) (lf 113261375242286)) (node (lf 15637749927) (lf 62128917192781) (lf 134706483716275) (lf 13825343566)))) (node (node (node (node (lf 2582715319200744800263) (lf 126458870415456) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315267629) (lf 1728595) (lf 576527280542384216)) (node (lf 927820697673220230) (lf 7852171315) (lf 119311441764505) (lf 3211625)) (node (lf 396334361072549908) (lf 680003) (lf 123710025212121) (lf 136349911810076)) (node (lf 1008894837687255184) (lf 129206509478091) (lf 131407546245347) (lf 126456051843126))) (node (node (node (lf 110512261111943) (lf 136354877866086) (lf 110512261111943) (lf 110512261111943)) (lf 97318524510375) (lf 7852499029) (lf 1999068)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 9150562459341049888920) (lf 95667175669776)) (node (lf 85772310036618) (lf 1876181) (lf 106994141352965631956762658) (lf 16643981342)) (node (lf 1482925) (lf 15906611405) (lf 15906726093) (lf 133053792796736))) (node (node (lf 11476787339) (lf 26941189333009) (lf 423386199232135190) (lf 8657969249)) (node (lf 46731190542357) (lf 16711688345) (lf 51133398229021) (lf 10939990040)) (node (lf 1318945) (lf 127008023109831) (lf 57181517660230) (lf 15436374118)) (node (lf 100617059360903) (lf 8781587041621250719886) (lf 508966138500743216) (lf 1597552))) (node (node (lf 43431850270727) (lf 864788446912544912) (lf 1777753) (lf 3162419)) (node (lf 47830836371463) (lf 35738221912093) (lf 6376087639) (lf 136349643374616)) (node (lf 53330676293661) (lf 15638012103) (lf 66528037642343) (lf 11677769774)) (node (lf 1384585) (lf 62128917192721) (lf 134156727894194) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 114912858316945) (lf 13724904574675183108148)) (node (lf 25840603750407) (lf 12282405043) (lf 66526963769431) (lf 3227973)) (node (lf 100615582834823) (lf 4228309039) (lf 6375989279) (lf 105563585773596)) (node (lf 88521223381137) (lf 15638143177) (lf 128108608430249) (lf 133052584837166))) (node (node (node (lf 13355835527) (lf 15436914790) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 63228026183699) (lf 136905641238745)) (node (lf 44533509398537) (lf 1482901) (lf 119311441666201) (lf 3178869)) (node (lf 10268893321) (lf 1859779) (lf 123710025113761) (lf 548894)) (node (lf 1368227) (lf 5436448843) (lf 130307900137643) (lf 12885450816))) (node (node (node (lf 900812294115631238) (lf 16643981424) (lf 900812294115631238) (lf 900812294115631238)) (lf 131403384971407) (lf 14832836821) (lf 1056863)) (node (lf 10403094675) (lf 12953510057) (lf 67626072694859) (lf 117657408552976)) (node (lf 121506572230805) (lf 56630687899719) (lf 8929278099347788546210) (lf 12885426211)) (node (lf 56628540153895) (lf 423382350740144198) (lf 16040943823) (lf 14362894422))) (node (node (lf 15944059559947) (lf 62126769446953) (lf 122610110881943) (lf 3285391)) (node (lf 117108525703317) (lf 1116992775226982552) (lf 15101305037) (lf 13087473688)) (node (lf 18144022437905) (lf 7896134315035445444742) (lf 128108608643271) (lf 16241279011)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 64329148424243) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 1876058) (lf 1335435) (lf 1335435)) (lf 11745452171) (lf 123709085556881) (lf 16443662549)) (node (lf 113809185431691) (lf 12282388627) (lf 66526426882073) (lf 3293511)) (node (lf 118209782145159) (lf 576496490592567328) (lf 123160269340878) (lf 10469720092)) (node (lf 123705863938193) (lf 1663051) (lf 1117020815994978472) (lf 13087719478))) (node (node (node (lf 7305658333200028598407) (lf 1876080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 133605092909203) (lf 136905574121688)) (node (lf 114908697059469) (lf 34088551858214) (lf 136903762026649) (lf 3252619)) (node (lf 7969714099905612644488) (lf 1679555) (lf 1013431976714764496) (lf 737310)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1071986469458690218) (lf 12885639232))) (node (node (lf 5033517067) (lf 1071953480082866318) (lf 14832803989) (lf 778303)) (node (lf 14161207443) (lf 16711606441) (lf 4501428942933745811482) (lf 126453501706256)) (node (lf 720662262378037388) (lf 56630687883271) (lf 958565) (lf 13825761358)) (node (lf 88859811084653856798556166) (lf 114912858300615) (lf 16040714415) (lf 15033983072))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 122609976533143) (lf 3178789)) (node (lf 17044108140563) (lf 11946770586) (lf 14832738461) (lf 123155503644696)) (node (lf 53328528793617) (lf 1646665) (lf 1071984270166999238) (lf 105564793733166)) (node (lf 7046832169) (lf 62128917192783) (lf 549502933931802674) (lf 15369617486)))) (node (node (node (node (lf 873787397950750854) (lf 16241279066) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633859947400709554314) (lf 1008921229322190992) (lf 9150688575524852891828)) (node (lf 113811198697611) (lf 8929043885775664726162) (lf 66526963769369) (lf 3318163)) (node (lf 963870386017198214) (lf 1597507) (lf 4722803383716721393696) (lf 128653330300956)) (node (lf 123708011454617) (lf 58829979639883) (lf 549498535348551722) (lf 123157516910646))) (node (node (node (lf 84122371432583) (lf 128658296356966) (lf 84122371432583) (lf 84122371432583)) (lf 279249568330498062) (lf 6241820755) (lf 16443613405)) (node (lf 7674638247921714299016) (lf 12282388647) (lf 136903761928345) (lf 85771570872336)) (node (lf 50029859659795) (lf 1876169) (lf 1013430876934635680) (lf 15704342558)) (node (lf 1417385) (lf 14832771277) (lf 1941613) (lf 126456722931776))) (node (node (lf 11476770955) (lf 35737416622125) (lf 423386749323591750) (lf 8658034801)) (node (lf 7748434236364146507923) (lf 16711590041) (lf 53332555817037) (lf 136349106503696)) (node (lf 990878240020267148) (lf 113812943986823) (lf 2007269) (lf 15033720928)) (node (lf 100616656707719) (lf 122609439662223) (lf 70926083956785) (lf 15704342595))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 972895731106496662) (lf 3326245)) (node (lf 47832447000599) (lf 11946770586) (lf 6510338135) (lf 128653061865496)) (node (lf 53328528777241) (lf 7047159881) (lf 1071984270166769830) (lf 117659421818926)) (node (lf 1450153) (lf 53331750395921) (lf 134706483585203) (lf 133054732320846)))) (node (node (node (node (lf 11208302727) (lf 128657893703776) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 50033618231379) (lf 70376865300584)) (node (lf 927837190414786698) (lf 7852236853) (lf 123709622509769) (lf 3309929)) (node (lf 396334361072549896) (lf 811075) (lf 123710025212113) (lf 1335326)) (node (lf 1008911880453062800) (lf 129206509461643) (lf 131407546245323) (lf 128655075131446))) (node (node (node (lf 92919001391241) (lf 15704391786) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510351) (lf 7852433429) (lf 1933532)) (node (lf 1204243) (lf 100617260679318) (lf 9150593986187843141784) (lf 100065222246416)) (node (lf 1286173) (lf 1026937276964864194) (lf 106994141370980030466244642) (lf 11677319203)) (node (lf 1876141) (lf 14832738445) (lf 15906726061) (lf 136352327729216))) (node (node (lf 13624270987) (lf 35737416622097) (lf 122610110882003) (lf 8657969217)) (node (lf 10182981059645553156114) (lf 16711491737) (lf 12839352759550854397980) (lf 95667712540696)) (node (lf 18144022470681) (lf 118211393151111) (lf 57181517660198) (lf 15704342563)) (node (lf 127005875364007) (lf 8781650092566125297806) (lf 576522881958805552) (lf 16241279043))) (node (node (lf 25840603766799) (lf 864788446912512144) (lf 53332287348821) (lf 3277107)) (node (lf 47832447049751) (lf 1423171020843745308) (lf 6376087631) (lf 10469228572)) (node (lf 35736342700049) (lf 13490512009) (lf 108807456308923179341512744) (lf 15369355310)) (node (lf 1908905) (lf 101553901350691461298487368) (lf 134156727763122) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e36582630ef5 0x1dba426c54d0b71 0x1b02427c26304d2 0x213e42786bd04c2) (w 0x21461f784f9078d 0xf7a429c381067d 0x178242ac3e306f2 0x1fc11b4857909e)) (q (w 0x216e12f831090b3 0x209242ec1c90ac5 0x1bd242fc81d0afa 0x125c37c4861892e) (w 0x26a431c8471042 0x218440e409b80ba 0x9a41884861907a 0x219e2a0856e90cb))) (q (q (w 0x1872434c4a7067d 0xc043b6486b8afa 0x13ec28d486d8606 0x20e41fe86ce90df) (w 0x1ce41fe86b890e3 0x21d60f982be90e7 0x157a43bc301055d 0xc9c2d64879838a)) (q (w 0x7d42c7487b8646 0x21fe01183e090fb 0x22061f083af10a5 0x220e203840b067d) (w 0x16e434386af0d41 0x84412945b98656 0x22160e482348d43 0xbc2443c3e50a35)))) (q (q (q (w 0x98418848898522 0x205426c87189117 0x223e2438620911b 0x22461fe81810a35) (w 0x224e3c583090e49 0xf8a44ac10908f1 0x15f442b48819102 0x13d427d872e90af)) (q (w 0x202c2808730912f 0x5b43654897912e 0xa5400b489982e2 0xd74408489b8356) (w 0x1ac433e489d8ff6 0x227e13082348cfb 0x16c2450c57d0c49 0x18ea451c24f00be))) (q (q (w 0x1abc34348a5844a 0x22a60ef8570914f 0x70a455c6090bfd 0x1d4400b48ad85a6) (w 0x13f439748af8f8e 0x1f2c3aa80169163 0x22ce09c813b0eab 0x1d263d48749002d)) (q (w 0x1d5e3ab87cf002d 0x19dc195866b0d15 0x138c204833e916b 0x22de298853509ce) (w 0x14ca45cc35d07b1 0x12b419f84e7080a 0x22ee28588b70966 0x139c45ec4e3067d))))) (q (q (q (q (w 0x23061148314917f 0xb6445648c38c7e 0x21a624e8868915b 0x1f2c40788bb0fd1) (w 0x13fc28187fa918b 0x23262e78654918f 0x232e3d585cf0edd 0x1eac466c405067d)) (q (w 0x14143f348cf8f6a 0x5a463c8c70e56 0x155c31c47598eb2 0x32c08c48d18aaa) (w 0x1e3c3a2801691a7 0x235613583148e8b 0x1e5c3c984870f49 0xa14333867e91af))) (q (q (w 0x1d440e146678ce6 0x1a0c19547518ffe 0x6a40d582f091b3 0x15542ab863a91b7) (w 0x236e46d88ad11bb 0x19ae0d7866b0ced 0x5c33bc05b04a5 0xbd417880d1056e)) (q (w 0xc0439148df840e 0x238e284865491c3 0x1544472c5570bf9 0xbcc03082f091cf) (w 0x69c0d582be91d3 0x23b6108824c91d7 0x23be190832508f5 0x16c2478c3070edd)))) (q (q (q (w 0x18242fe48f38422 0x23de2a085ae91eb 0x133247cc50b0ca9 0x182431748fb8846) (w 0x195c32f87be91fb 0x1cc432e873891ff 0x195c32e88249203 0x1ec432c87be9207)) (q (w 0x198432d8824920b 0xf2c3fa4905920a 0x24261e58774920f 0x1c82485c3cb0e55) (w 0x1cb2486c7750a0e 0x14043fd48b19162 0x15da458c8b10a0a 0x94a487c1df0b9a))) (q (q (w 0xc0c390491183be 0xc2c3b749138e4a 0x15e2489c913060a 0x206248ac321064e) (w 0xc4248bc73d0a02 0xf2c3f34919860a 0x19dc17a491b88b6 0x5a33bc653041e)) (q (w 0x5a48ec7410ee6 0x3aa475c8ef11d6 0x247e063844f028e 0x1d3e3e1874f002d) (w 0x248639d853b0e6d 0x17ea151c2a301d5 0x8e2491c5510aae 0x10ac23a49258616)))))) (q (q (q (q (q (w 0x69c0f34927893a 0x208432c884683cf 0xa1c17849039206 0x18c2d885469253) (w 0x121c3c4492b8022 0xce420d492d8eee 0x3dc159441b866a 0x24c61b083e0925f)) (q (w 0xb9617481b905c9 0xba60db81bd05cd 0x2ca499c48f0c41 0x176202bc05700ba) (w 0x6f417149358afa 0x7244084937836e 0x125c31049398f2a 0x24f614182f09277))) (q (q (w 0x7fc1c6493f8406 0xc5412a82369283 0x251613185de9287 0xa84179494787fa) (w 0x252e101823a9293 0xaca4a6c6b10cc5 0x198c001494f81e6 0xa0c15a46638cca)) (q (w 0x254601583e08ccb 0xaca4a9c2830561 0x9541884955838a 0x25660e482b292af) (w 0x15124adc1c90475 0x16d22a2c1ad0aa2 0x17b24aec05d00be 0x18e24afc63b0c0a)))) (q (q (q (w 0x181431e49618c0a 0x15f413085e092c7 0x259e131823692cb 0x8e24b4c4490c2d) (w 0x3cc158496b8392 0x21a4082847292db 0x7c4127496f802a 0x25ce2db863e92e3)) (q (w 0x18fa4bac283055d 0x18143104977889a 0x25ee07b82b092f3 0x1b4a4bec57b0c49) (w 0x18924bfc78504be 0x9844bf4981891e 0x213c4bf4983845e 0x261632388a092ff))) (q (q (w 0x19524c3c6050c3d 0x126419f498989e6 0x262e23d847506a6 0x263639285010f5d) (w 0x127c4c7c35308f1 0x79e0f981e69323 0x264e2e5835d07c5 0x233a45cc5cb1171)) (q (w 0x233e3d587a90812 0x11ea4cac57d0c3d 0xcfa4cbc029005a 0xb423c4999888e) (w 0x267606584749337 0xcfa4cfc37b08e9 0x127c19f49a18892 0xd7c23d49a38932))))) (q (q (q (q (w 0x269e258833e934b 0x1ee24d4c1b705d5 0x6dc13e49ab8b62 0x14ec3dc427d84fe) (w 0x26b62be85da84ff 0x16324d7c2a105c1 0x17824d8c62f03fe 0x14e42ca49b384aa)) (q (w 0x233620488cc936b 0x5a4dbc1e7057d 0x11c236ec6e70dba 0xc524dcc53507a6) (w 0x26ee0dc81bd04f6 0xcac001894d0d05 0x36401a80330d07 0x5cc08e811f01ba))) (q (q (w 0x17342e48542929b 0x1b6036814e937b 0xb9a0d8c1b1002d 0x17f24dfc31503ee) (w 0xa4415f49c18a72 0x14d41db85309387 0x271e2be85e0938b 0xbe24e4c2630471)) (q (w 0x22d40d749cb8522 0x98c1f985de916b 0x273e1f989c6939b 0x274629983810a61) (w 0x274e3ba85030eed 0x150a4eac6090c71 0xdec1b345438aa2 0x27661fe851a93af)))) (q (q (q (w 0x17ea44ac8691129 0x129431749db889a 0x7fc31749dd8b12 0x267e4cf847a93bf) (w 0x1794333c667035d 0xefc05b49e1853a 0x171447b43bf876e 0x192e325845891ef)) (q (w 0x180a4f1c4d30a2d 0x103c29949e58522 0xe6434149e78332 0x15042fd49e98722) (w 0x27b6250847493d7 0x27be15285f70c2d 0x14bc298818f0829 0x19424f8c339066a))) (q (q (w 0x181430e49f38cbe 0x15bc2fd857b13eb 0x27e61f783c893ef 0x100419588a70d25) (w 0x109420f8682914f 0x12cc256833e8d07 0x269e25589a693f7 0x18d41cb8135099d)) (q (w 0x166e1cb859a93fb 0x146a4ffc2a505e1 0x125c3124a0187e2 0x116a502c57d1407) (w 0x1b62503c0f50912 0x11ea504c6b502c2 0x94a505c50d06ba 0xf7a4b8c5cf12e2))))))) (q (q (q (q (q (q (w 0x16b2506c06300b6 0x17f2507c39d0b7a 0xfbc2ec4a118522 0x16d403182f49427) (w 0x285e2a08653142b 0x127436f4a19842a 0x127607680f308ee 0x1b7c50dc0f708b5)) (q (w 0x287e247845a943b 0x17fa456c8c11159 0xb8c15488c18542 0x254c2ff4a21915a) (w 0xc2423b84491447 0xd2450f4a2581e6 0x4440798a250eee 0x1e0400684f30e42))) (q (q (w 0x28963b686df1432 0xc24158828305e5 0xfc41e44a278eda 0x289a515c0811453) (w 0xda43b68721093a 0x288224ec7731432 0x1e12510c03f032a 0x2044848a2787e6)) (q (w 0x1dfc3a08a210d7a 0x2886390877509e6 0xc2409784511445 0x1dbc4bf89189447) (w 0x288c0ae8195032e 0x46407f84ad1442 0x186400687210a1e 0x1dcc1b48a250eda)))) (q (q (q (w 0x1dd424e87770692 0x116a24eca190f02 0x3dc36f4a2189e6 0x1ddc1a48a21095e) (w 0x182c4d8847d0936 0x288e3c0876d0efe 0x116a512c6570f09 0x289424e4a2d81fe)) (q (w 0x28643ba8a230f12 0x14345108776893b 0x23c44383dc9443 0x5ac443c65309e6) (w 0x288e390850b0ef6 0x288c35e89d90f09 0x11f425786df02d6 0x13cc3bf860b1362))) (q (q (w 0x288e390850b0ef6 0x142c3bd8a050f09 0xfdc3418458945f 0x221c3bd43f789e6) (w 0xfdc28d48878a16 0xd1c1a788870d7a 0x1df439f87711442 0x1de43c0804d09e6)) (q (w 0x1c8407f850b0ef6 0x1dba1a3c50d0eee 0x5740b883f7915a 0x28bc36f8347110f) (w 0x1d045118789125a 0x1c8428687810efe 0x1e121a3c50b0ef6 0x1dec1a388ad8cba))))) (q (q (q (q (w 0x1274286850b06d6 0xd1e50c876d0ee6 0x12bc36f816b0a35 0x1dfc30589b108fa) (w 0x221c28d449d89e6 0x1e244968a2f0dbe 0x13cc3bf8741093a 0x1c84285877b0f02)) (q (w 0xf7445683e50a1a 0x1434285836b0ef6 0x16c50c86530ee6 0x126c4d8449d868e) (w 0x15f450948878c16 0x288e2db87851443 0x14243bd88870f12 0x28be3ba87810efe))) (q (q (w 0x26c423e84af1439 0x1db4279877f0c16 0x28c626c8516943b 0x143a519c16b0e41) (w 0x15f43c24a358a22 0x28743c48a378aba 0x14e451787770692 0x194c1a380610b6a)) (q (w 0x28643c0849d0eea 0x1ddc1a48a1c868f 0xd1c5128789110e 0x28643c0849d0eea) (w 0x27ac44343478efe 0x8544e5449d8c16 0x1424511877a910f 0x1e243c0850d0eea)))) (q (q (q (w 0x17ea24ec77f093a 0x28762a08a198c1e 0x145a1f5c3eb0a35 0x287424e4a2f892e) (w 0x28e60b28702893b 0x146a443c887068d 0x11f425786df1466 0x13cc3bf860b1362)) (q (w 0x1dec279851a9477 0x1dba51ec3e50a16 0x28cc0b886df0592 0xf9451d892d147a) (w 0x142c1ee87210ef6 0x17fa519c05b0ca6 0x28f63058a3b8522 0x16d451fc539146d))) (q (q (w 0x1dd41a4865300c2 0x1e2450e87810eee 0xdac4438a33147a 0xd1c50e8773093a) (w 0x1276456877a868f 0x1e2430589b1134e 0x28741a38887944a 0xd1e19c87730efe)) (q (w 0xd1e1a385a31431 0xbe2519c34908b5 0x226c3018a3d8b4a 0x183c2ff4a418ee6) (w 0xd1c00b8a4101a2 0x221a1a3c7410ee6 0x221e19c87730efe 0x182c4d884470c79)))))) (q (q (q (q (q (w 0x134c31e4a418efe 0x5c41fb86de9487 0x145c1fbc15d02d6 0x1dec496860f1486) (w 0x1d04286850b0e42 0x145a522c4f30efe 0x291e279860f1486 0x1c843bf874107ed)) (q (w 0x17ea1fbc5090ef6 0xd0451fc60f147e 0x125c36f810908ee 0x1dec1fb8a4708fa) (w 0xcaa1a3c3470a12 0x28e428b43f78d16 0x1ddc1a48a3e8d17 0x1e245228775068e))) (q (q (w 0x1db21a3c7811482 0x221c1a34a398612 0x21ac3c24347943a 0x28762e38654910f) (w 0x1e0251fc57d0ab9 0xc244b64a37946e 0x29160cb88ba9483 0x17ec523c59d0ca9)) (q (w 0x85444d4a498c1e 0x14c40ca84149497 0xd1c5244a4d8a5e 0x292629c8a36868f) (w 0x1af439080811211 0x14c4297819507ca 0x221c3c04a4f8eea 0x294e1a483c694a3)))) (q (q (q (w 0x1b7a52ac3e50bb1 0xac23a4a4f949e 0xd243ba4a5788e2 0xf6252dca3714b3) (w 0x26c252ec3df004e 0x8c1f14a5f8efe 0x28da530c9a506be 0x1a5c1a0869b0a7e)) (q (w 0xcac049868907c2 0xfe41fe83f50d7a 0x1df439f877107ca 0x11f42478a4e94c7) (w 0x295c1b48470949f 0xf6452e836a94cb 0x299e1f785de86d7 0x1db2534c4a10a5d))) (q (q (w 0x3d422d4a6b8522 0x29aa537c6df14db 0x16f419f4a6b8612 0x1dcc3bf834714e3) (w 0x29ce22289b0868f 0x1dfc2de833f0882 0x284a53ac3470ee6 0x29541b54a138cba)) (q (w 0x10a450987750b8e 0x1e242be85bd067e 0x1dfc3c2865d14ea 0x1e041a385b70ee6) (w 0xd2422b4a758ef6 0x11142208a5e94ef 0x298c3c24a5f868e 0x1dd41cf80170bb2))))) (q (q (q (q (w 0x297c3c4857d1426 0x178c3a087850cba 0x10d42cf85b70b22 0x1dcc1d9833f085a) (w 0x29d43c083470efe 0x59428c44358ef6 0x1d062e3836a8b3f 0x297e1de83b90a5d)) (q (w 0x10a42508a63867e 0x14bc23e845694eb 0x1ddc20e83bd0772 0x29ca53cc5c713a6) (w 0x29e2539c33f134e 0x29663bb85c714b2 0xdac3ba89d314ed 0xee4297847d14b2))) (q (q (w 0x107453983b3077a 0xd1c21a8a750eee 0x274e3c0877f0ee6 0x14bc23e88a10f11) (w 0xee41de8789144a 0x29d61f985d894b3 0x274c3c28a590869 0xe3c2644a598f02)) (q (w 0x1104221852e94f3 0x29643bf8773067e 0x15f452a8347086a 0x1e2451285b70f0a) (w 0x29c221ac78113a6 0xd1c3b9877f0852 0x5c418a876e93a7 0x1a5c3554a5582ba)))) (q (q (q (w 0x1aae19586070d12 0x24b42be865d0c49 0x110422289b10f12 0x1dfc4e985bd067e) (w 0x1e143c083470ee6 0x14dc0ca86bc93a7 0x142c3ba83e5144e 0x115c24786df0bb2)) (q (w 0x110422187890afa 0x1dfc2de833f14e6 0xd1c20e85b70ee6 0x1dd41a4878509e6) (w 0x1dec28487770a16 0x10d63c0843513a6 0x28943c485bd14e5 0x1dfc4e9877b086a))) (q (q (w 0x194221ac3470ee6 0xfbc28a49d39226 0x29662e28654944f 0x7cc2b84a73886a) (w 0x18f253ec58514f7 0x16f4304833f0886 0x1a1e343832a94ff 0x1dfc3b98a7f068d)) (q (w 0x15c4016836694ff 0xd842bc4a818ade 0x21f42bc4a8383b6 0x24b422b487d8ade) (w 0x13d453984690eee 0x21f41a08347083a 0x10d42a085c514fe 0x298a542c7790efe)))))))) (q (q (q (q (q (q (q (w 0x1dfc234842908c2 0x163a1a3c3470ee6 0x29cc2858a8103fe 0x29fc43e8773068e) (w 0x1dfc21a85410b8a 0x13321a3ca850ef6 0x5dc28b44358262 0x275426984ef0e06)) (q (w 0x29ce165891294c7 0x19743bd88bf13a9 0xdaa53fc7730efe 0xcfc2e388cd073a) (w 0x2a16304863a86d7 0x42c2604a87868e 0xcaa544c47108f6 0x28dc3c44a8b8d12))) (q (q (w 0x2a3e1a4855c951b 0xf641f184070135 0x16b429c855d0682 0x171c1ce8a610b62) (w 0x1dfc3b9833f068e 0x14e44fa85fa8137 0x1e143c0857d0cae 0x21ac269896094c3)) (q (w 0x11f4435c6570a2a 0x26c3ba8a6507de 0x1dcc1a3877b09ea 0x1e1454387890afa) (w 0x11f430e409b8f02 0x18e43028a1d14ca 0x1dcc1a3809b117e 0x1e242be86570efe)))) (q (q (q (w 0x26e3c08785150e 0x1dd41a48a61146d 0x1e243c0892d143a 0x195c30e4a618eee) (w 0x2a4e3c48a918afa 0xf94207819710ad 0x123c29785310dbe 0x1e2432b8a9308fa)) (q (w 0x22fc31c86050eee 0x1de404d8a610ef6 0x1dcc19f8781068e 0x26e3c28a870efe) (w 0x12442dcc21d0b71 0x21ac2ec85e1092a 0x15f432b877d0ee2 0xe943c283ef10d7))) (q (q (w 0x1dec3ba85910f02 0x13cc3c485090a1a 0x195c4fa863a94c3 0x1e0449689f58afa) (w 0x2a4e53087890f0a 0x1a5c34d853f0ab9 0x122c240832b0d12 0x22fc31c86051522)) (q (w 0x1dec28587750692 0x1df439f87711526 0x15f41d285910bc6 0x1ddc3c087850f12) (w 0xcfc543809b14c2 0x26e1a3877f0ee6 0x1602344c16b0a2d 0x7b62ae856303da))))) (q (q (q (q (w 0x125c23a81050dbd 0x29cc51c458188fa 0x2041e44a618e42 0x194426283c894e7) (w 0x2a4e32c8514950f 0xac254ac0810795 0xd1c31d4a9781fe 0x221a54cc09b0c16)) (q (w 0x1dcc50e8a65125a 0x181454c87890f02 0x16b2443c09b0892 0xd041e785c71492) (w 0x14bc3b9847114ca 0x15f4247861c879f 0x171c52687850dbe 0x1dec1e787770caa))) (q (q (w 0x1e2419c8347110e 0x112430287811532 0x18e21e7c09b089a 0xd1c1e7809b088e) (w 0x29360cb8912910f 0x2a3a535ca6b0e41 0x29943c287770afa 0x1e043b985c70eea)) (q (w 0x17ec29c8a990f12 0xf3e32a8887079e 0x16b4443c0650741 0x28e43904a8f8b5e) (w 0x2a6e27186389473 0x19643bd8a9d8c1e 0xd2452485fa953f 0x1ddc3c487750f02)))) (q (q (q (w 0x134c276868a9493 0x1dec4968a9f0c72 0x13cc524850b0e42 0x2a643c48a9f079e) (w 0x1e02345c3470136 0x142c547853914b6 0x292632987890ee6 0x29243bd892d14a1)) (q (w 0xce43bb868b0c0a 0x2a643c48a9f079e 0x1c0a345c3470136 0x18e427684d30b3e) (w 0x167e54f878507de 0x1e22524c4d30a31 0x1dd430787210b3e 0x1a2c284850d0ef6))) (q (q (w 0x1e2454f83cf09e6 0x26e1a3809b1532 0xf3e29984470a69 0x226a2cfc8bf0c71) (w 0x182c43e888706c2 0x19430185fb0672 0x18fa305c7730efe 0x182c19f868b8762)) (q (w 0x17142d687730efe 0xd1c04d88f70a82 0x182e1ae84708137 0x1e242be8a4f0c49) (w 0x1ddc1a488bf13aa 0x1e041a387730efe 0x1de427f87850ca6 0x1332443c5c70eea)))))) (q (q (q (q (q (w 0x139c19f4a4f826a 0x221c3bf87730852 0x221e1a3863f0136 0x294653f86570f11) (w 0x221e1a38785110e 0xa8a2a2c3270a89 0x6b42a142a38192 0x7960d381e48a87)) (q (w 0x185a218c3250861 0x6b42a346178aae 0xdb6190836c8a8f 0xd9a1b2c32106c9) (w 0x6ac14b43678642 0x10ce1928432852f 0xe8210bc1a9042d 0x69c0f443a18646))) (q (q (w 0xda6190836883d3 0x170a1d1c3230745 0x154c2c545c38aaa 0x16362a9858c8b17) (w 0x22e22c7c5530b1d 0xc344bf48b98a1a 0x25a62ab896892ff 0x275a4dec1ad1379)) (q (w 0x155c4f749d78642 0x29a62848a6893df 0x181a2bfc54b0afd 0x68c14246078a9e) (w 0x16ee2a685ba850b 0xd420e7c1a1039d 0x69429e43518632 0x6960d2853e8a7b)))) (q (q (q (w 0x269229fc105124d 0x14244c849278a1a 0x269632c893a9323 0x22da448c65d1121) (w 0x19744ec48b78a16 0x27c627289f093b3 0x24aa4f0c54f13c1 0x23bc4c5492b835a)) (q (w 0x29fe18482b09317 0x27a254cc4f708b5 0x198428b49e98636 0x2a8627c851a953f) (w 0x281a551c5071401 0xc743414a0789f6 0x288632e8a208d07 0x2a52552c4f50999))) (q (q (w 0x6cc46f4a958a0e 0x2a9e32c8a0491bf 0xc4250dc4891435 0x231c4854aa98cb6) (w 0x242648689089217 0x2a4a48dc8c71235 0x19a40014a93890e 0x19a633781ae8007)) (q (w 0x6ba337c671035d 0x19d40d746718ce6 0xcae342832a835f 0x1a32339c6b10d31) (w 0x1acc33746758d62 0xcae359832a8cdf 0x19c2342c6af0d0d 0x1a5c34746718d4a))))) (q (q (q (q (w 0xe34b80028d0f 0x5a346c6971515 0x6d400b41a7834e 0x6b60d68016836b) (w 0x5a0d4c1a9002d 0x6cc00b41ab8356 0x1a3e3a580168367 0x5a34bc71f002d)) (q (w 0x1da400b46998eba 0x1abe3b280168d4b 0x5a358c701002d 0x1d8400b46b38ed6) (w 0x5e35d80168e03 0x70a004c0090385 0x4c0e1400f801e 0x70e3a681c28027))) (q (q (w 0x69229ec31f0a79 0x152429e41a5863e 0x6962a481a48a7b 0x150a2a4c7d10eb1) (w 0x15442a346bb864e 0x1c7e2a889bc8a8f 0x6b23a5c44513dd 0xc5c34741ad864e)) (q (w 0x70e3e881c2862f 0x1a5a347c3b90b85 0x1f5434c46978e52 0x1a963f086a48d33) (w 0x1ac2357c7dd0d5d 0x1f9435946b18e12 0x1c063ec87008d67 0x27e200bc6c3002d)))) (q (q (q (w 0x68c4f0474d89f2 0x1d7632b88568eb3 0x262a3b0c0611255 0x5bc55147658a12) (w 0x1dae2828a2c8ed3 0x167a3e8c5031525 0xd1c04d833f088a 0x2a3242bc77f0ee6)) (q (w 0x157423e857b0c5e 0x10742fe853908ae 0x1a32495c7810136 0x19524c5c48b0902) (w 0x142c52d4887910e 0x26f63c085090eee 0x262c4de869b0349 0x1dc43be87851522))) (q (q (w 0x1e243c085090eee 0x178c49586050c12 0x35427983a50b22 0x26c42b83390862) (w 0x1ddc28587750692 0x215e3c088870a12 0x1a2c1d0488794b2 0x16b403288870a16)) (q (w 0x215c2a088f70b8a 0xe5c529468b868e 0x221e06a85fc90af 0x24ae00780090355) (w 0x221e2fd88870861 0x26f63bc85010e41 0x13224f0c6350ca1 0x18410b44c9872e))))))) (q (q (q (q (q (q (w 0x1c06789b693df 0x28b6030813c93f3 0xbca529c13d05e5 0x2a2e2188a5b81a6) (w 0x1342546ca250f11 0x29443c24a93872e 0x26064c086de94a3 0x180a4edc44313b5)) (q (w 0x180a551c5fd088a 0x3fc53f4a8b9516 0x2ab6307863c9557 0xf841ec805f0745) (w 0x2ac62e58654955f 0x2ab2559c4e30c79 0x1dfc55ac33f117e 0x33c2184ab78ee6))) (q (q (w 0x29ce1f98a729573 0x7fc2c74abb8d7a 0x103c0c78532957b 0x17410b4abf89d2) (w 0x2b0e4f087829583 0x3c00980091239 0x2b1e20e85fe958b 0x25e24dac5b71369)) (q (w 0x17044f74ac9891e 0x139c31f82f305e2 0x270c0ec82ea9597 0x1a2c5358aca959b) (w 0x1a2c55b878313c2 0x270614189c08d17 0xbca565c3631239 0x192c3284acf8522)))) (q (q (q (w 0x1a2c3bc4ad181ea 0x2b4e217847a8d17 0x2942345c9bd0d15 0x29463458ab7077a) (w 0x18f2345ca250d15 0x1e245288a258c12 0xd341e5468b8d16 0x109c4f4407d80fa)) (q (w 0x1c842118a4e869b 0x294629c85ea884f 0x22f2527ca4f0e41 0x2b1245ec7730efe) (w 0x2ade3bf82d505b6 0xc5256ac5b70bb1 0x17ba56bc1550162 0x3d422c4ad98506))) (q (q (w 0x1c8456ec48f15b7 0x6644e94adf8dbe 0x1a2c3c38633082a 0xaa40fb8ac493a7) (w 0x244c46183150c7a 0x18cc3288ae18efe 0x293456e86de95c7 0x22f43908ae30ca2)) (q (w 0x1e1c21186330f12 0x274c2974ae38d16 0x274e45e85090a62 0x2b8c3bb8509143a) (w 0x2b9643e878095c7 0x1e0c45e8ae113c1 0x2b6c3904ae195c6 0x108c5268ade95b7))))) (q (q (q (q (w 0x18f256fc68b0f0e 0xf4c2388ae3888a 0x195456f877713a6 0x1dcc3bf833f0a5e) (w 0x108c56e43d3917a 0xf4c28487770e42 0x1a2c3c38a4d0dbe 0x18cc3c48ae10ca2)) (q (w 0x18e21e9c68b0f0e 0x2b6c3bb48bd95aa 0x293601281a693a7 0x12b436f847d13a5) (w 0xcfc24c87770846 0x1a2c3c387730efe 0x2b6e319865093a7 0x1e021e9c9d307a5))) (q (q (w 0x18142f549d39142 0x2b8653b878095bf 0x15fa573c9630c41 0x29da2bfc66f0d3a) (w 0x14ec2ca469d8846 0x2ba6318865094ef 0x1dfc1a0834915c9 0x26f41e9877895cb)) (q (w 0x2bae1cb83c687a7 0x2bb63c38adb0ef1 0xf4e1e98a610d16 0x2872530c4150a5d) (w 0x184c31e4aef8a16 0xf4e4de83d295e3 0x27e2579c2c704f5 0x9c23d49f981aa)))) (q (q (q (w 0x2bde264878295eb 0x18fa562c77f1589 0x2b2c43e4af989a6 0x23dc2a085c5042a) (w 0x26c21783470efe 0x289e51387849597 0x2bee27684ef067d 0x11e423880cf0865)) (q (w 0x2bfe15282f295fb 0x15ba580c5390bd9 0xb4c5624b0386b2 0x219e2e28866960b) (w 0x1714583c5410b59 0x183c21485fa9613 0x2c3630885fc9617 0x1a5426f42898512))) (q (q (w 0xeb42dc44df8d0a 0xeb62be85d90bc2 0x11c22dcc35908e1 0x26c1ac8867070e) (w 0x2c463028a90961f 0x2c4e2bc837d0ae1 0x1e1258ac3ef0a35 0x130c28a4b1787de)) (q (w 0x29643c0834908ae 0x18d43c1878507de 0x24b43bb86510ef2 0x1f4657c87d09633) (w 0x76c48e8a4b142d 0x2c4c1468295158a 0x194c3b985410c06 0x24d43c04a178136)))))) (q (q (q (q (q (w 0x16dc2df8785142e 0x4a3e8cb170fa2 0x10c42df80d5161a 0x161c1998335151e) (w 0x1e042a0886715ca 0x107422b83410692 0x1dcc58c86530fa2 0x1ddc3c483c30efe)) (q (w 0x1e0c3198787125a 0x1f4632887790c6a 0x150458383b1151d 0x285e2fa863a926b) (w 0xcfa572c36308f1 0xd1c31f4af986b6 0x18cc3c386350f06 0x17f2583c6510ef2))) (q (q (w 0x2b1458bc611051a 0x219c54785870b7e 0x1dcc2a085c506b2 0x2b5431f4b198666) (w 0x2c6458dc7810afa 0xf0c3c283ef160e 0x18cc3c387d10f12 0x19443bc86350f06)) (q (w 0x270c0f98ac4960f 0x2c7e2f9863a963b 0xcfc435c3a510d5 0x2b2c1a384290f02) (w 0x1e243bf87730136 0x2c863c287870f06 0x854591c13b05e9 0x10bc44a891d164b)))) (q (q (q (w 0x11f424b84710dbe 0xccc19a84f10a2a 0x1e243bf87731642 0x14443c3878309a6) (w 0x1a6c0d28a369643 0x125424883a50d1a 0x2b2c2148a27067e 0x1df43bf87730136)) (q (w 0x18d43c187890ee2 0x160234dc6330f0e 0x289c592891d085e 0xccc19a835b09e2) (w 0xfbc59083410d36 0x1e0c28887890f0a 0x1de431987870c6a 0x2c1c26987d10ca2))) (q (q (w 0x1e041f7886a8b03 0x10a449a8785067e 0x1dfc3b9809b068e 0x18cc3c387890786) (w 0x19443bc86350f06 0x1f442c08653160e 0x424082891c8d37 0x4e407080d690d7)) (q (w 0x11dc1ad891d1136 0x11f424b86df10d6 0x1dcc3c283ef0a2a 0x18cc3c384d30f12) (w 0xccc2788b250fa2 0x2c1c34d83350a22 0x19443bc86350f06 0x288c58f8a8e8a2b))))) (q (q (q (q (w 0xccc58c87810a2a 0x1e0c2c086530d36 0x1de431986350f0e 0xf0c3b986510fa2) (w 0x12cc53745158f12 0x34218458188fa 0x1074570469b8742 0x21ae06a8a5a8fa3)) (q (w 0x288e179822113dd 0xd243c188670f01 0x2041e483cb072e 0x10441c183790d7a) (w 0x83417a4a2787ca 0xcd41bc8afc94df 0xcd41ac8afc951f 0x2b864d983149597))) (q (q (w 0x219c3c0857d0eba 0xf941c1841106f2 0x1e12583c7850d16 0x219c4e94b1f93a6) (w 0x14d423e837b070e 0x194431a8783160e 0x2bb434587790f12 0x274e3c285150ef6)) (q (w 0x1602513ca270d15 0x219c3c085818692 0x2c1e345837b070e 0x221a513ca270a6d) (w 0x24d42a08b218c6e 0x1b7c2478b1e964f 0x2ca60ff858a963f 0x1af43aec3f30eb9)))) (q (q (q (w 0x4bc15182f29657 0x14003802b027a 0xcd4020838d06da 0x147c5958b1f165b) (w 0x194c59387811652 0x13ac3b983c3066a 0x1c843c18b07144e 0x1de432886350f12)) (q (w 0x274c28487770f0a 0x14543bd8aed0d16 0x1af41f98ae0963f 0x2b1c5684ae18f0a) (w 0x1b7c308828d091e 0x2b8413a8b2d158a 0x2ca458f831503ee 0x147c59387810afa))) (q (q (w 0x1e0c5838a2709d6 0x1de43c286510c6a 0x194c28487770e42 0x1e241e1877313a6) (w 0x1dec576868b066a 0x18d43bc49d38a2a 0x2b1e1cb83c8944f 0xd2439080811211)) (q (w 0xf941e188670f02 0x104435e83790706 0x14543bd8aed0d16 0x17842bd88669213) (w 0x2a541a083490f02 0x65442786bd07e6 0x2bb428a877b032e 0x15044fb4ae193a6))))))))) (q (q (q (q (q (q (q (q (w 0x10741a083490f02 0x1e0c576845908b6 0x3d43c4848f0c6a 0x194c3908ae10dbe) (w 0x18d43c189090a5e 0x1e1428a877b0ef2 0x219c58d49098ca2 0xe0c1bc86350f06)) (q (w 0x1424297877907ca 0x1a2c3c489090eee 0x1e1457685150ef6 0x160439049098ca2) (w 0x1a2c484849f0eee 0x160628a877b15da 0x1e044338a270f05 0x24241bd83870b02))) (q (q (w 0x1dec576868b0ca2 0x107452745818a2a 0x25fc188490988e2 0x1e0c570878493ef) (w 0x1de439086510c6a 0x1e042e28b26944f 0x123c07a845b0692 0x1dcc2298a270dbe)) (q (w 0x1a2c19a87890786 0x194431a878315da 0x1dec2c087790e42 0x1d743c24a278a2a) (w 0x1e040cb81950d7a 0x1d761e1868b1632 0x181c10d866b0d59 0xc440e382990876)))) (q (q (q (w 0xac430f8625061e 0x2132527c0f30566 0x17842ec86a3043a 0x28dc1c883c50d1a) (w 0x17f420e85390996 0x1894302843b0bfe 0x293c3b682910c3e 0x178c39f87710efa)) (q (w 0x1b7c269815d06de 0x13ac38181350eba 0x274c3c2857d0e42 0x289c3bb8b190f02) (w 0x194434586350f06 0x14543bd85810ef2 0x8763c483c315da 0x17642db89870c75))) (q (q (w 0x1dbc0cc86bd07e6 0x1e043c2857d043a 0x1e0c51387771632 0x274c3bc86510c6a) (w 0x14543bd8aed0d16 0x146210ec3c30f12 0xd6c23c451587de 0x15bc01681e48b03)) (q (w 0x126c19f475d8ae2 0x160c581449b894a 0x274e0878ae4909b 0x289e2b7837b1501) (w 0x12be25b84af067d 0x214e22383b710a5 0x7b251bc5bf0c7d 0x18f2527c68d0d3e))))) (q (q (q (q (w 0x19e40e74ae18c2a 0xbd4068829695cb 0x1684583c2f11607 0x2c6e2e285449633) (w 0xbca58fc28f057d 0xce41e94b27850e 0x3dc3b64b29866a 0xf4c2c48ac49657)) (q (w 0x18fa596c5bd0b7e 0x142457e4b2f8b82 0xd041a487771663 0xd36210834c9667) (w 0x26a59ac4d3146d 0x17141bd8a2708c2 0x11863b988670a82 0x289e04d837d08e1))) (q (q (w 0x2cde148820d05e1 0x160c1a3893513a9 0x2a7a59cc7730b8a 0x174432a4b3b8306) (w 0x2cfe56a863a967b 0x18344604b4187de 0x16f453186de9183 0x1dfc3b9849b0952)) (q (w 0x2bb410e847d0ef6 0x2ce43e8809a94c7 0x1ddc23e83c3070e 0x1b7c1488b2a8fa3) (w 0x107404d85ff096e 0xd2423e84571532 0xf0c3e884610f02 0x2bb410e86090ef6)))) (q (q (q (w 0x1de45618a630eee 0x12de03780b288c3 0x18bc2bd8b410ef5 0x87457684610c12) (w 0x2aec39044618f0a 0x157429c88868fa3 0x15042e2884c94c7 0x2cae0ae83109577)) (q (w 0x2cb41508a470bf9 0x12c4304862f0c76 0x118410e8aed0d16 0x18bc2c183c3167a) (w 0x118434584b10c12 0x298a523c21d15da 0x2ca428487770692 0x18bc2c187810af6))) (q (q (w 0x118434584b10c12 0x876523821d15da 0x118610e8a1d0ee9 0x291e2e5835d0add) (w 0xcfa531c42308ad 0x21fc23c4b29873a 0x184c4d8487f86be 0x16fc31d4b2d866a)) (q (w 0x2cf6578833e9673 0x18ea5a0c3830c5d 0x6c1a84b438b6e 0x18fa00dc45908ae) (w 0x2bf222bc33f0b7a 0xf7a5a2c33506a6 0xe7c2da8b4780ba 0x21fc48e4b498b8e)))))) (q (q (q (q (q (w 0x35a5a4c5c71692 0xcd427840d781c6 0x994133866a81c7 0xcfc1ce8b089697) (w 0x1dcc55d8b0b068e 0x26621a3c5410efe 0x27843bc4abb8762 0x2d22230c4610f06)) (q (w 0x21f42178383070e 0x1dfc2a08b0f10ce 0x236a587c35d0b96 0x2b0a5a4c31504ea) (w 0x43423a4b4d8b8e 0x4040e74b4f885e 0x19ec14c82b1055e 0xc3c34683f70cd6))) (q (q (w 0x176c28983f504ce 0x1dc43be8b43167e 0x1214317857b0e7e 0x1db416e876f08fe) (w 0xb5c562821905a2 0x11f44ef84890dbe 0xccc1ce87408203 0x9dc13a8b048433)) (q (w 0x1af40b586df14aa 0xfde0b8876f02de 0x277c16b8b391589 0x24b424486090dbe) (w 0x14343bb851708fa 0x1184576821d0eea 0xa0c2fe44858ef6 0x156407f82b10a86)))) (q (q (q (w 0x1b7c16881010eda 0x145c49684890c12 0x1ddc3b98785090a 0x8743ba87210a1a) (w 0xfdc3bd846115da 0x15da080c77b0e42 0x10ca230c1e306c2 0x33c30544858882)) (q (w 0x144e1ae850d08f2 0x19ee2b7838710f9 0xfe446c86750035 0x7c40f2401b8a36) (w 0xd1e1a38b0e87f3 0xa942b781f51589 0x180c2fd83551626 0x6a04dc5410136))) (q (q (w 0xd1c3bb809b083a 0x1dc43be85590f0a 0x135426b821d0eea 0x1dec3bc8101166a) (w 0x2a443c2401b95da 0x290c30286090f12 0x6c3c08aed0202 0x1db43088b1c8037)) (q (w 0x192c07680ff1486 0x1ddc39086510986 0x1de459a801b0a1a 0x8743ba810115da) (w 0x290a00dc7791586 0x143432a409b8c12 0x2bb404d892d068f 0x1dd43bd801b0202))))) (q (q (q (q (w 0xce42e1401b843a 0x1dd45a6801a8137 0x116200dc779043a 0xfdc39041018846) (w 0x1dd447c877b0036 0x10bc238401b843a 0x226c17943f786a6 0x1d0607a81008e7f)) (q (w 0x1c8222bc8bf08ad 0x2d3400d477d8e82 0x6e3bc821d0eea 0x133a10ec3531211) (w 0x6643e8490989b2 0x1f4600d865f0ede 0x14d429984b1117d 0x2b0e2de863894ab))) (q (q (w 0x2bb64d386270a56 0xd245998a270eed 0x13342c1841d0f02 0x14bc26984e3117e) (w 0x1dd43bc864515da 0x1dcc3bf849d14aa 0x2bb65998780944f 0x1e1a582c6110c79)) (q (w 0x1a2c3bb86df0efa 0x11f425884a1096a 0x1de400d849d151a 0x1824513862e8efb) (w 0x4d43c08a951666 0x1af439085c507e6 0x1dbc1cb81990f06 0x138c29a865f0fa2)))) (q (q (q (w 0x1df429784eb0e06 0x1dd400d849d0caa 0x6c54687850ef2 0x2c3e1dc863e944f) (w 0x1e1432b8789134e 0x6c3bf877310a6 0x1a2c3048b40963b 0x17145788aec8d17)) (q (w 0xe5c35e8a950f06 0x14c43e881990e42 0x1e1432f876f07ca 0x1de43ba8b1d0d16) (w 0x6c24e8655144e 0x151453c85b295db 0x1e1c21186450b8a 0xc541108af70ef2))) (q (q (w 0x1ddc31b8ab70846 0x14b41c18a8f0c5e 0x1e1c57684d3117e 0x1e1432f876f0d16) (w 0x2c74322877f0ee6 0x6c24e8655144e 0x6c54687790eea 0x1a2e07682b0893b)) (q (w 0x109a456c8ad0035 0x644381801b0c8a 0x1de43c38b450eee 0x134c24e877d116e) (w 0x1dec3b9877f117e 0x8744434427915a 0x2bbc31785830a86 0x1de432284270c12))))))) (q (q (q (q (q (q (w 0x22fc27184d3093a 0x13ac38187730efe 0x1dec00d877d0a5e 0x197c3c2421d915a) (w 0x2a3400d821d0ede 0x2cf43c4421d8036 0x102429687850cae 0x1df445b821d080a)) (q (w 0x1dcc24e88ad0ef6 0x269a10ec01b0efe 0x28dc55b4427880a 0x1dbc3e883970f06) (w 0x1de428587750cbe 0x87400d865d0ef6 0x12744618ab6893b 0x127600d865f0ede))) (q (q (w 0x2adc3bfc2290c75 0x1e1a3e8c3150c52 0x1f44317860911f6 0x14842758703026a) (w 0x1c843bc849d09a6 0x1dbc3bd85090eee 0x6c322865f0cba 0x2a343c2877d043a)) (q (w 0x29ac3c3401b8036 0x127629c855e843b 0x16ca381c12b02b1 0xb2451c477d8bea) (w 0x22b62a0887c8fa3 0x289e01480cf034d 0x84412881e10a85 0x2a361af847894f3)))) (q (q (q (w 0xbd255bc6350f3d 0x80c11b4aed841e 0x2c76251847895ef 0x1462554c2611551) (w 0x84417c4b3389b2 0x2cfe03081a8966b 0x16d25a0c4970a35 0x11044404b4d8a82)) (q (w 0x2d46493835f08f2 0x22d25a9c08b046d 0x139419f48b58922 0xeac2dd4b5589d2) (w 0x4c007874496af 0x90c1fc4b598f36 0x245ac43f9804a 0x112422085fa96b3))) (q (q (w 0x2d76048825096b7 0x2d6a5afc21105e9 0x7a41294b618a82 0x7542b8497192e2) (w 0x2ae62208ab896c7 0xbc25b2c3af0745 0xecc1d04b67851a 0x12fa5b4c5b50b5e)) (q (w 0x2d6225dc4bb066a 0x9d418a44bf8f36 0x2dae14a82f296b3 0xc145b6c6610ca1) (w 0x554063815896df 0x556114863e818f 0x2dc6146860d0bf9 0xbc25b9c1d50499))))) (q (q (q (q (w 0x133a5bac2f501a2 0xb6425f4b77872e 0x7f40254b7985a6 0x5ec37f404b825a) (w 0x249c01183da82f7 0x24c1ed4b7b86be 0xa9414b4b7d86be 0x2e0656f862e96ff)) (q (w 0x26225c1c2690bc1 0x289c23c4b858b96 0x25542bc4a2788e2 0x1216242847892ab) (w 0xf825c3c0cd0355 0xdec1b44b6596ca 0x2e2e23d84751713 0x2e360d481a704a5))) (q (q (w 0x15bc2bc81f503c9 0x217e42f8820971f 0xd7c493844108f1 0x2e4e13088209723) (w 0x2e3a498c5cb1261 0xd8c2bc4b9586b2 0x2e660fb827a972f 0x15e25cdc3870aed)) (q (w 0xd042b14b9d86ba 0x2e864ac8800973f 0x13c25d1c359067d 0x2e9631e863b077a) (w 0x15442a98a47104d 0xe1c1be8478948f 0x2ea60418238974f 0x11ec23a80271711)))) (q (q (q (w 0x16843a5863a9713 0x15e25d5c2f505e6 0x8da5d6c025004e 0x36c0904baf84c2) (w 0x2ece0e4881c9763 0x22fa213c42714a9 0x8b40074bb586aa 0x2ee629d85ec976f)) (q (w 0x18ea5ddc6091421 0x126c4434bbd8b7a 0x18242fd8bbd064a 0x155431d4bbd96b6) (w 0x24aa5dec609177a 0x18bc15085531672 0xc9406a8bbd13be 0x2ef630485fd0bf6))) (q (q (w 0x2efe2d783b30b69 0x2f0632f83f31705 0x1ae25e1c3f31529 0x1b125e2c0830116) (w 0x2f1e5e2872b00fe 0xf2a486c90d0035 0xfcc2f04bc98692 0x21b4478878a9797)) (q (w 0xc2c183872290db 0x2ece5d9879691e3 0x24625e6c65d1629 0x3fc22c4bcf84c2) (w 0x1c940b786c097a3 0x9843d54bd38f62 0x1eac045872497ab 0x193c326890897af)))))) (q (q (q (q (q (w 0x876185821c9213 0xc1448988cb0499 0x9cc3de4bd98616 0x243524bdb8daa) (w 0x225eec833001e 0x2f725efc26f04d6 0x24aa5f0c26f04d6 0x23525f1c26f04d6)) (q (w 0xc243cb8b79032e 0x1ccc0094be58592 0x3c004875497cf 0x2fae0cb831497d3) (w 0x240d481a70499 0x3a5f6c1c3001e 0x225f7c6970e66 0x2f9e5f38bef0e66))) (q (q (w 0x1a5a5f7c4bf0612 0x934012805b16ea 0x192428c4bf1849e 0x1cc45f9c3ef0c9e) (w 0x2fd426c872e97eb 0x2fc42e7872b0e72 0x81c39886ff05ea 0x2fd626c879497e3)) (q (w 0x93c126805b1499 0x1e845fa8bf2949b 0x81c52685cf0f22 0x2a925f9c3090f1e) (w 0x2dd45f94aa58846 0x2f9438282f5040e 0x5740c48bf10612 0xb245f78207062a)))) (q (q (q (w 0x2f965f582d905a6 0x2f9416488f10fa1 0x155c19e88868fa3 0x4c34b4be58aa2) (w 0xc243998bdf001e 0xb4c164826b097e 0x28e225fc7d105b2 0xb2425f87d191e2)) (q (w 0x23c65ba8a4c897f 0xbd25f5c01317d9 0x2fb610388f191e2 0x2fc6394873317d6) (w 0x224e449830511c1 0x10ca2f7c4230bdd 0x113430b48e18886 0x2fd631f8bf38c76))) (q (q (w 0x2fde11482f10522 0x237a5fccbe70442 0x1ca45fc824d03ba 0x187a5fccbe7040e) (w 0xfcc35c4bfb8c92 0x16c34b80910bb2 0x18ec2db82290496 0xadc4c3872b0c92)) (q (w 0x15f41788b7505ea 0x173c2e687350e72 0x1cf45f3820717f2 0xb4416189130c92) (w 0x2fe625f8893059a 0x245fec0130e91 0x2ffe3da8207041e 0x2eb2600c6491329))))) (q (q (q (q (w 0x173412988df1602 0x1efc3268c010f6e 0x24ac15b828305a2 0x1ef43d487b516ea) (w 0xb345ff82f10522 0xc1444989130586 0x2932580c4bf17f2 0x1ea448985cd0efe)) (q (w 0x1b02600c2f516ea 0x1d242db809114ea 0x92c5ec805b0c76 0x30043db857d0efe) (w 0xadc4958b010c0a 0x19241788b7505ea 0xb443df87a90f6a 0x224c16182cd17fe))) (q (q (w 0x12fc5fc83051226 0x240078bfc94eb 0x29d43dd4b018f6a 0x12fe25f8bf9060a) (w 0x146253ac3970f5d 0xadc1714bd987e2 0x2b1a5fcc1f30542 0xba5fec64f07e2)) (q (w 0x108c3d64c0186c2 0x15042bc4c038f5e 0x1edc1a487ac980b 0x30262a08570980f) (w 0x7dc605c1f30499 0x16fc5f98a36981b 0x2a963268aa497e7 0x17fc607c4430861)))) (q (q (q (w 0x25de4bb86169823 0x4ba609c8a5044a 0xef42e14c158076 0x306631e863b182f) (w 0x8942e14c1b914a 0x307e2df85ae983b 0xa841784c218412 0x7dc0f9824a9847)) (q (w 0xfc41fe87f4984b 0x30a60d382be984f 0x1b62615caa70f75 0x1bb2616c71d092e) (w 0x1952617c819092e 0x12940254c318b9a 0x2e2a025c479005e 0xeec0ac44a58b9a))) (q (q (w 0x28c2619c4e90a66 0xb8261ac64f0c92 0x77415f4c3793be 0x30ee2e48b689873) (w 0x195261ec5c50aed 0x82c17a4c3f8b52 0x1dec18387969883 0x311632486209887)) (q (w 0x311e3d083070f09 0x31263c983070eed 0x150a625c6090efd 0x195457786030b96) (w 0xe641c886828a87 0x18ec1088c16989b 0x313e6118c178c7a 0xc2434b4c518552)))))))) (q (q (q (q (q (q (q (w 0x84461d4c538e8a 0x1a862e486a09877 0x2a6262ac2110b69 0xc243cb4a998912) (w 0xc2439c4c578e62 0xc544494c598f42 0x31761088c0c98b7 0x317e5b580d30bfd)) (q (w 0x1f42630c2a91831 0x313e15481bd189e 0x316c135826f17dd 0x313e44987d1189e) (w 0x44262dc5090e61 0x2d72631c47514ae 0x104419f4b5d83a6 0xa4128440f881e))) (q (q (w 0x22fc2784c658046 0x319e2268afb076e 0x105e20b83330831 0x194c11282290499) (w 0x31a613089ac8833 0x1cba635c041025d 0xc42636c73b0c66 0x142458e4c6f8cc2)) (q (w 0x18ec633863e963b 0x31c630a863a98cf 0x2cee28888971675 0x10cc57e800706d1) (w 0x31d61c3858e98e7 0x219a316c62d03fe 0x2c2263bc38706f6 0x16d263cc39d0b7a)))) (q (q (q (w 0x10b434b839f1496 0x150455185c50e52 0xd5463c833f1432 0x1504399872906c2) (w 0x28660ff8570885b 0x18fa55ecabd1501 0x10b42e28729126a 0x2f141e64c798b4e)) (q (w 0xe3c4ae8059016e 0x7c40ea87210742 0x180c15285bf17ce 0x2c4c463869b0bf6) (w 0xcd41bc835906fe 0x16bc216872b0682 0x15042e28c79177e 0x1458583668d37))) (q (q (w 0x2efc34d833f0742 0x1714399872918f2 0x2c2a34dc42d0a82 0x76450c48c78a82) (w 0x31e610a85b4978b 0x1ccc39488c714e1 0x1ca455e869b1612 0x10b621685410b8a)) (q (w 0x89430881f317cd 0x15042e285b51612 0xcd41ac8b13110e 0x15042e2869b085a) (w 0x1a6e2a08bbc885b 0xccc2c7442d885a 0x29c62a08b16918f 0x7d4538820d17cd))))) (q (q (q (q (w 0x219c2a085c50af2 0x2c5c5f34a71885a 0x219c2bc81f50b7e 0x150453885af085a) (w 0x2541ef442d8b8a 0xf72538c50b081a 0x1dea1edc3db0ca6 0x123c37043dd925a)) (q (w 0xe0c2c7492d8f4a 0x1b7424786b2957b 0x121c24786ee98f7 0x1bf4244882498fb) (w 0x125c3754c7d98fa 0xe0c2c64c7f8ffa 0x320e2e486549903 0x321619a83390829))) (q (q (w 0x2022643c64f10ad 0x22ba63ecc7d18fe 0x173448848eb91d6 0x11c41be8a649223) (w 0x1bec244882298ff 0x322e02e824c9913 0xce427185c30c85 0x273e4e7872a8c87)) (q (w 0x228a646c385008d 0x322c12848a38426 0xb6c16a8be69917 0x3246216873a991f) (w 0x1cda649c2690bbd 0xa2c1794c958612 0xbd41078b86992f 0xc043d64b8785e6)))) (q (q (q (w 0xdfc0234c998f26 0x1ae40c287309937 0x8444ff41859132 0x32760b28a309133) (w 0x233264fc05900f1 0x14d2650c5330932 0xce425c4ca39346 0xc9c2a34ca58666)) (q (w 0x1c7e193871e8a8f 0x2ae2347c2290d1d 0x34c470446388c6 0x23ce2e488f291c3) (w 0x2de24c9c50d1325 0x6145e94ab98592 0x2aee1918aba96f3 0x182a538c5cf14e1))) (q (q (w 0x14345be460b8a1a 0x24ae009892a96fb 0x2f425c8c50d1721 0x13f40804bd18a0a) (w 0x2dce2e68b7297a7 0x30e25cec5cb1739 0x15443b04c39821e 0x26e628689b88ec3)) (q (w 0x215a4fec4ff13f9 0xe04547485789fe 0x1a7627f869c951f 0x2d1243fc50d10fd) (w 0x13ec5b74b458a1a 0x2dee2868b7a89f7 0x1452252c6530949 0x6f45f945158cba)))))) (q (q (q (q (q (w 0x31a632b8c6897e7 0x2252451c5c91145 0x13dc50d48958016 0x286e19e8b2c89ef) (w 0x222a4b8c5cf12e1 0xc0c5d74b2d8602 0x329e0de8c50975f 0x19421b5c50b06d5)) (q (w 0x141c5394ca98cba 0x2b762828adc94e7 0x29e2655c4fd09a1 0x14043a04a798e3e) (w 0x32b618083108e83 0x29b25a8c00b16a1 0x196428d4a6d8a0a 0x32c62818a32995f))) (q (q (w 0x2b42659c3031115 0x195c31245058a0a 0x27c00280a095a3 0x4540038116813f) (w 0x16bc03283a08143 0x70c49541158b5a 0x24ae27e8a62822f 0x12921fbc50d07ed)) (q (w 0x13e428a44a58b9e 0x298e14a8c5e8a2b 0x2cb25e6c4f91799 0x63456b4b2d8cbe) (w 0x317e27c8ca895af 0x24d2654c4ff13c1 0x171445649358b8a 0x29e60058a78915b)))) (q (q (q (w 0x32ca5a8c50d16a1 0x195c1d64cb38cbe 0x32d603183a2875b 0x194257ac02315e9) (w 0x15f45684cb7860a 0xb1c1608bea95a3 0x32ee1d783a09973 0xcec65ec5550229)) (q (w 0x2b12660c551197f 0x11e2562c2c70582 0x34c3014cc386d2 0x331e1f78aa0998b) (w 0x33262b88b130b1d 0x1ae2519c64f1465 0xfbc1f987310332 0x333601181129997))) (q (q (w 0x1fac411869d1015 0x276c4434ccf903a 0xce42218a6099a3 0x14344644a61866a) (w 0x25e64bc863a99a7 0x335636583f30fd5 0x335e32684231955 0x336604c80970d2d)) (q (w 0x25462e7809912a1 0x1cea66dc5cf11f1 0x15f44244cdd97a6 0x4c5c64cdf9076) (w 0x70c5ef800f171b 0x1aca5efc26b04de 0x20d4004800f0026 0x9ac16082cb19c3))))) (q (q (q (q (w 0xe5c4d54ce383ee 0x25f448749ab871e 0x339e10788f099cb 0x11d2674c4971889) (w 0xe5c2cc4ceb888a 0x33be065813c99db 0xf6a678c0cb0221 0x1e2679c3330746)) (q (w 0xadc1784cf58782 0x33e606582f299ef 0xbca67dc30b0d2d 0x6f449489ef93de) (w 0x4c67d891c99fb 0x4f248ec009001e 0xbcc178886b0416 0xbc267dc2910bfe))) (q (q (w 0x18146224cff844a 0x340e27489a29a03 0x92a519c48f1465 0x341e02d8d0599ee) (w 0x32e2684c0070279 0x4c0d64cb999c6 0x338e2a88009001e 0x45a685c20305e1)) (q (w 0x4c0d34d0d850e 0x1b541f987f69a1f 0x325664a879e9a23 0x1c125dcc64d1771) (w 0x1a02689c6ff0612 0xc243ca46818ce2 0x18c09e4d158e5e 0x1caa68bcb7505ea)))) (q (q (q (w 0x1afa68cc7910612 0x313c66583f30612 0x2c1a665c89318b2 0x346e3e88bef040e) (w 0x347639a83090f39 0x1cf439680f71465 0x23c2519c6db0e46 0x315a68fc2110b92)) (q (w 0x313c1f78ccb0332 0xf6a665c89318b2 0x5f428c4d218ada 0x349628a87389a47) (w 0x3432693c09104a5 0x2c6c2d94d2984e2 0x9dc6864b1b8b62 0xb145f34d2b84ea))) (q (q (w 0x15dc01388de9a5b 0x173448a82071222 0x19245e54d2f83be 0x93413686b904aa) (w 0x34c610381df0b9a 0x2c7c699c0cb05dd 0x1cac69accd9051e 0x1ce4697857b1a62)) (q (w 0x2f9c10381df1222 0x94a697c2cf058a 0x34c610385cf1a6a 0x11dc3978c870e59) (w 0x18fc31d88e10c56 0x8c01384bf05d6 0x16c2d7809d0e6e 0x1cac35c83f31112))))))) (q (q (q (q (q (q (w 0x34d65e586b8990f 0x8c065805b0d2d 0x257a69bc2bf05f2 0xa0c39b853b0c9a) (w 0x1734178873512bf 0x222439d82290b92 0x34e6103826b1126 0x91c124895f1a6d)) (q (w 0x2eec39d85df0b6e 0x244c38f88930b92 0x9a42f0857d0e7a 0x92632483f30e4a) (w 0x2f9c16789330e79 0x1cb42ff89490c0a 0x1a5c08680cf0196 0x192414889c318ca))) (q (q (w 0x244c10782071126 0x1cb24afc4bf0db6 0x43439e80ed143e 0x1a5c1a08d2d163e) (w 0x193c5d685791432 0x1cba50cc4bf0db6 0x3b4396848f17a6 0x12fc36d8b1f021a)) (q (w 0x1cf44af88930e76 0x1cac34e872e943f 0x142450087309a6f 0x193c324841d08f6) (w 0x1cac35c817f0be2 0xa0c66c80270122 0x31940ee8c3904a2 0x83c392864d0d2e)))) (q (q (q (w 0x224c25f86db1226 0x18942be87389403 0x1cd269dc73d0c92 0x151c4498d3b1152) (w 0x34f648982110bc6 0x34fe39e864912f9 0x2f9c6a0c6bb1619 0xa444af81d103be)) (q (w 0x244c10382111126 0xb1469f8d3c92bf 0x224c10381d117ce 0x2e7c23c4d3d9226) (w 0x11f424b87310a12 0xb14490873d1a7a 0x77c15d8be70e6a 0x84410381c503a2))) (q (q (w 0x178c25f86db1226 0x316c23c4b9f9126 0x3194013847d092e 0x1cf450f86971402) (w 0x1cd449084bf0db6 0x2e7c2a382511432 0x8444498207041e 0x34b2490c5e31226)) (q (w 0x224c4908a01859e 0x34da490c913040e 0x1cf450f848f19b2 0x94450c87351402) (w 0x1b6c10782071126 0x8442f18547097e 0x2806490872d1226 0xb1439e848f1a75))))) (q (q (q (q (w 0x7440ef8be70e6a 0x244c10388931402 0x248439684bf0db6 0x28060de8c609243) (w 0x18f42908a030e61 0x8a418a8bfb0c0a 0x1cd42be865517ea 0x1b6c32485471992)) (q (w 0xb2c39e8739097e 0x2f9c17882b71112 0x238c3984a038582 0x1b6c24784970e5a) (w 0xb2c5f98a029433 0x280e1608be71112 0x192431086051149 0x12fc165873d1432))) (q (q (w 0x280e1608be71406 0xafc301856b0ba1 0x54065886b0a86 0x50c6748731027a) (w 0x2fd43028291159e 0x89460d83150c7e 0x1b6c10382210416 0xb2c39e82c1097e)) (q (w 0x238431e45438ca6 0xdec4cc486b8e96 0x266623a847b11de 0x1cba25dc52b0975) (w 0x1cec327864d11f6 0x21ac4cc872d0262 0xbc415c85c105ea 0x2fd431e87330ca6)))) (q (q (q (w 0x280c1608be71112 0x2f9c50185430596 0x2ee439a4a1f8582 0x6642978c850b96) (w 0x18dc4b48ce90e62 0xc5450f86050c2e 0x1cec5fa82830452 0x1cdc2a1888905e2)) (q (w 0xb2c39e84bf0db6 0x280c32982c117ce 0x8344448bf28a87 0x11d4499872c943f) (w 0xbc44b482b910d6 0x894302888905ea 0x150c269863f0c7a 0x12fc36d8649143e))) (q (q (w 0xb045f382cb0e7a 0x2f4a2a1ca030ca6 0x248439d4a03891e 0x321c39c492192be) (w 0x2fc4129822904da 0x81c17a8d31050e 0x257e48987331a1a 0x1a5c04882490d71)) (q (w 0x34e439c8d051a0e 0xbd439a854512be 0x34c41038d2f0e56 0xa3c15b8d0d05d6) (w 0x12fc3998291050e 0x306a124c5431226 0x81c1088be70552 0x150c489824905e2)))))) (q (q (q (q (q (w 0x7cc490824c8493 0x924163891303ee 0x306c3028bfa8a87 0x173439a857d0b92) (w 0x150c39c82cf0e7a 0x248612482c71226 0x170c5fd83bd12c5 0x6e4490888917ea)) (q (w 0x1cd42be85c9036e 0x1ce4167873d0b9a 0x92416389130a86 0x336c5538c568493) (w 0x12fc36d8a331a32 0x1cf412487d118b2 0xaa460e863a8a87 0x7fc2c782e70666))) (q (q (w 0x242c6658d189243 0x9441a083d700f6 0x1cd42e685770caa 0x323c49083130a86) (w 0x1f446278211040e 0x242e25f82491126 0x242c0f98c6105cd 0x12fc1038211191e)) (q (w 0x242e12488930fa2 0x18f42fd89db0861 0xb9c5f886090e3e 0x2dcc2a18d1c9243) (w 0x2dd414b892105b6 0x12fc4858c2305e2 0x224c62783130fa2 0x13ac09e45438492)))) (q (q (q (w 0x17dc62b863d1217 0x34746298af5154e 0xa5c32985cd00b6 0xbc45ba824d0496) (w 0x1f4462c8c2305ea 0x24864498c4f0626 0x315c284852b18c5 0x33b468a495f99d2)) (q (w 0xee41d98b7b1a32 0x257c31f85b70b86 0x12fc36d864d18a6 0x306430287370a86) (w 0x185a4afc249189e 0x26e60c8bf50136 0x1cf43a5829512bd 0x84460c820f0406))) (q (q (w 0x9243e884bf05d2 0x1c7c1b185768e97 0x24ec62b495f8d76 0x12fc36d86490322) (w 0x276e1248c4f1126 0x28642848c3518ad 0x34c2528d150caa 0xbcc09e80070196)) (q (w 0x344c107815d0e96 0x84460c860513b6 0xba436d85431242 0x1cf43e88c4f097e) (w 0xaa404d474b8492 0x24841088c190e96 0x12fc36d873d05d2 0x150e2a182490fa2))))) (q (q (q (q (w 0x16c3a5c1430279 0x18245ba824b0c7a 0x323c68d820705ea 0x1f442a182db05aa) (w 0x9244498c4f0626 0x50c002813c8a87 0x17345ba863d03d2 0x2fc410382f50c12)) (q (w 0x1f4416a8c8f1a36 0x9244498c4f0626 0xb9a490c54303e6 0x7cc49082e918a2) (w 0x12fc12487d10a86 0x150e1ab83da8493 0x16d2490c1dd04a5 0x17244ae49db8b92))) (q (q (w 0x15f469a872a9433 0x26c1148bf49467 0x2e7e13186b896f7 0x2dca5dcc2c717cd) (w 0xd243954bf184de 0x30d6243851697f7 0x2fc2628c42d0e6d 0x172c47c4bf18422)) (q (w 0xb141678ce291f3 0x17342d0821698b7 0x4c36e4c61844a 0x1bcc00486f3001e) (w 0x3c0048700990f 0x2dd266cc82b0026 0x240d44d2d840e 0x14343f44d2f8026)))) (q (q (w 0x3c004874e9a63 0x1e4269ac7ef0026 0x249269bc7f10392 0xe5c4054d3980fe) (w 0xd245034d3b8fd6 0x3fc07986ea940f 0x34fe0e485609a7b 0x1d5a6a1c6590ca1)) (q (w 0x351600780130012 0x5640a9805500ed 0x13fc280872a80ef 0x1b8407a87929a8f) (w 0x3cc37a4d3d9a7a 0xd498392 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,95663820357678),(37,5050869701673777107024439084695687),(43,6494024117452704669832),(54,6383294111765882896523),(59,66498447125093785481150608),(62,3800452661534907310087),(77,1117025764199792812),(79,113261375783055),(80,117659959230615),(99,990879889489027212),(107,64383048328715367900954771),(113,1008927826257715356),(128,4243174525351855054870),(138,8781713157805590560972),(139,1026919683100868776),(170,14765400237),(189,702614870398582801),(194,123154966519841),(210,194621209395299),(211,873790146729820294),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(231,10847144907794660253702),(242,819750800968704134),(243,126455515504774),(244,1035927981128999046),(246,891353100192596835057327996998),(267,1053937981860438154),(268,581901339890074823790534697154),(270,806239998461861919),(292,516126),(318,105564995960976),(319,8633940980853356912704),(322,1378164161628233746),(324,133605830877365),(331,1089971177462849682),(337,116560246309013),(370,136352328237208),(372,136351657074840),(395,80273610948675),(405,14499591248083033849922),(419,15973671119),(422,2332724719933924086383570313297926),(424,12027736546106405347334),(434,1035945575865450695),(435,963883583378350214),(436,1035941177416278150),(437,4766935778193287541307972288839874),(438,1035945575865442438),(464,113263389532298),(465,128656552321162),(470,20106865611006487074551378498111995970),(479,8154384215269987958920),(487,1013431976244936864),(489,8301953677456122576942),(493,936862535504150670),(494,9150593984535890436142),(501,38689205319405182030258208),(507,8966090515553747280019),(508,100067437764751),(519,8412728724089973784721),(523,123159329751184),(524,1067475718978773158),(525,123159598211216),(531,616563056637872162360201330848),(534,133606435250206),(536,117661972979858),(537,133055135768722),(538,5719040153687721467986),(555,8670996659067816575170),(560,8781695141206782566535),(561,14564352151),(578,73148203409443723760812178),(589,9187505488733838868674),(590,124801549918246),(594,8818512056613516525702),(599,9187505488733100589209),(603,53199119357155448965939336),(605,9150580475388960710808),(607,1253439),(612,36876185524866912287866959),(623,247616118703174372530829410332),(635,436896997308817433),(637,67076719386655),(642,38688873246483358190657561),(649,1040450275608486035),(650,508960090381475872),(670,194621209362531),(671,999917329071677587),(673,7674777890850203615367),(674,16242229475),(675,16242262243),(676,125903880405126),(703,2271889873848535090615370251567138),(704,8191327264457543041159),(709,136355080093864),(710,128108541313192),(711,136355079848104),(717,4501487493027436552234),(719,9003074082841747325122),(732,8523395679932775022793),(733,1639371844329504812),(737,130307833036972),(759,4501528034769931788338),(771,1675403390463148084),(773,1040450275608510671),(779,1117027414004367540),(790,1908953),(801,1099006967040090284),(805,553991138517336086),(817,14351864145614343323654),(818,806178421851078678),(819,282280554021248159845097685010),(820,14315123789751604543522),(821,15089887040847405711394),(823,14499591230488700059682),(824,14794739135668052885538),(825,3187043),(826,3187015),(827,122607291908235),(829,74962182506742967994884294),(830,3186995),(832,11695686131284848214050),(833,2028466291749516060052333485178886),(834,14647165200672710262850),(835,3318087),(836,38689205319407381657149465),(837,83017289097266),(838,14942313105852063088706),(839,130307833077937),(843,80273610948638),(844,1035908187906162790),(845,136905507037415),(846,4243215057748501389391),(848,129204361674894),(850,1089951383434608754),(853,289712427268365160154757873716),(855,80273610948720),(856,702641815480746012),(857,1116972981198831736),(861,15705358563),(878,684627416971264024),(896,1053922586415644778),(897,8117544761522809675916),(911,16040878255),(927,1094481372414820486),(928,4243161012903637934105),(930,819735405792378934),(932,864771402066083904),(933,995384038737985674),(934,508960089509019662),(935,927821796849270862),(936,963869287847886934),(938,80273610948698),(939,1008886590141939808),(940,4538425991329451671570),(942,71939646596776408078729384),(944,8929296118144344219787),(946,68917073721256414755258518),(948,4722803380417313628177),(949,396364600662482975),(958,74055672631994578025996458),(959,16376012973),(1000,12215238719),(1061,8264925050529462878257),(1062,9187550532427432255689),(1063,864786795631353905),(1064,508960089509019718),(1065,1026942225639678146),(1066,8781650092016033931406),(1067,3948067152569081397327),(1068,2287612463763440263185),(1069,4722659250933439135761),(1070,463924642386993199),(1071,1117019166458323040),(1072,9150621011629736509529),(1073,1117015863091658841),(1074,4722875425365826994193),(1075,1094503917638443206),(1076,8412692696941886718105),(1077,1117025762656280731),(1078,105565331505215),(1079,4722803380417380745247),(1080,1035907085978312785),(1081,79171347423262),(1082,100617260703894),(1083,35737819299878),(1084,91816201085026),(1085,130857723322563),(1086,74962182506742967994745030),(1087,8781623074816718921863),(1088,4827778053430401524721642693476494),(1089,8412670175645416308881),(1090,3800308532600855978026),(1091,1099011914909532372),(1092,16308953258),(1093,4722875425365827117088),(1094,85769423954013),(1095,576527280542326871),(1096,4169401061505165893649),(1097,12886392895),(1098,68916963040788673358667911),(1099,1835103),(1100,134705946468527),(1101,1094481374092542086),(1102,932354531118497878),(1103,4169256928722152669222),(1104,576527280341049432),(1105,1062978716488294539),(1106,16375980203),(1107,2028478670243140771177216585777168),(1108,8781695141208057634991),(1109,136905506832562),(1110,74962366992199753001402566),(1111,963850593868234838),(1112,1753183),(1113,86322065752154),(1114,164713282907295635618136637487778894250018),(1115,8412728726288862822560),(1116,1040449725382910154),(1117,8412728721340187803801),(1118,9003001970264611029072),(1119,1026944424931295426),(1120,136905506832565),(1121,120959232483488),(1122,1013397887356977230),(1123,136355079889064),(1124,14899863727),(1125,1076465869292830766),(1126,8412728724089973891266),(1127,8301989711202151415872),(1128,1876188),(1129,963870386218524806),(1130,106114617548960),(1131,9150593984536427307062),(1132,14315123807345938333762),(1133,12953419929),(1134,229),(1135,8781523978030515855494),(1136,133055739748507),(1137,15973753047),(1138,133606032556210),(1139,16309330098),(1140,1458315),(1141,67102135172563114608607318),(1142,1071985915743035558),(1143,122060220686486),(1144,1071963375754666154),(1145,129758144315567),(1146,136905506963634),(1147,1094504467595583658),(1148,15503990991),(1149,36876480672772091640733722),(1150,136905507012824),(1151,136352327802993),(1152,15033442334),(1153,16644833409),(1154,136354475802753),(1155,7600563013209016549390),(1156,3579078218551902052378),(1157,1013431422596300938),(1158,113261375111214),(1159,1044962120432017583),(1160,1040432130981970062),(1161,12886327359),(1162,130857387450534),(1163,16643981407),(1164,576496489652813855),(1165,64685131804301781553561614),(1166,8412526041213537943615),(1167,121508115734677),(1168,8781474434036232470663),(1169,16309330130),(1170,216198623187427342),(1171,968389382498336903),(1172,12282405034),(1173,517963990832963654),(1174,9150404799260976144438),(1175,391847256132993049),(1176,8523395675534191083655),(1177,576527280542244889),(1178,73450951463264434129584322),(1179,136352328237229),(1180,1035927975893524519),(1181,576527280542326809),(1182,1392691),(1183,417835),(1184,7969930299079226892424),(1185,7121163822480281124878),(1186,4722875449006535073809),(1187,4722875449007675924497),(1188,1482906),(1189,770149624295243790),(1190,16617134987543404260205553924482146314),(1191,279253416017125401),(1192,8191291231260732743815),(1193,98410451886102),(1194,71939609680754861305946134),(1195,797207507151339552),(1196,463904850170994710),(1197,3800308532600788828174),(1198,1071985919098216587),(1199,70730720759141332610760839),(1200,15839494261),(1201,1802357),(1202,38690090848697359413026863),(1203,4169243409676597600270),(1204,1117027414004408500),(1205,3800308532600855977998),(1206,279253416822431769),(1207,564567761230167837053526679699),(1208,69520872399639044158505094),(1209,1802349),(1210,98410451886118),(1211,1117027414004564148),(1212,129750963003480),(1213,391847256133091353),(1214,128101695561816),(1215,95667175825457),(1216,52593881539962056540348462),(1217,79169199677487),(1218,544997684231790680),(1219,134698765328488),(1220,1949791),(1221,122408203798455938494070850),(1222,12885680192),(1223,8191327264457946112150),(1224,1013428127551529110),(1225,1040449725315760270),(1226,576527280542457959),(1227,999917328870465671),(1228,68916963067816319242567830),(1229,8191327264455261339783),(1230,8191327264458147061907),(1231,999917328870744214),(1232,9039931536143424225474),(1233,8412728726839155589314),(1234,66528238903321),(1235,9187505493132019597506),(1236,1116998272785162392),(1237,589330792407513660247492878400),(1238,4722911480554212614192),(1239,864791196027125912),(1240,9187577553475574890696),(1241,797207510372909136),(1242,1067477914444718154),(1243,8486326530506415587462),(1244,72241619729702993593491616),(1245,869294245563072656),(1246,11677720622),(1247,9150454355355659141272),(1248,134156726853683),(1249,133602945056918),(1250,1013431976446238880),(1251,4722911480553876881456),(1252,4169243409676329164814),(1253,133602945089690),(1254,4722875449006467964945),(1255,510069986276425370615704436753),(1256,1013431976714641568),(1257,8523395679932774801543),(1258,136905507045596),(1259,977398780709625990),(1260,4169401061505165950993),(1261,1058470170803429546),(1262,1121530462063894697),(1263,136905573990569),(1264,576519582484488254),(1265,8154037394664548139040),(1266,133605831098551),(1267,8302034753246612430993),(1268,2028466290842674116885172300431366),(1269,1099011915513651410),(1270,9187491980683735875734),(1271,1053940181017919659),(1272,8302034751048126152861),(1273,549501283254935614),(1274,1062916040097063000),(1275,6420115526370372075552),(1276,1035943925054292115),(1277,8412728726838417309849),(1278,3948017612972643049501),(1279,16443154602),(1280,1917109),(1281,4464630029828476837910),(1282,4722911480553877020697),(1283,3800466176182080233497),(1284,5756068777307792465944),(1285,1040449725517127830),(1286,8781650092566124912779),(1287,1071985919098740941),(1288,134156727894199),(1289,508966138500882511),(1290,1071985919098437771),(1291,133606502326451),(1292,1058470168991228043),(1293,136904634466517),(1294,15772401871),(1295,136355213926573),(1296,4464621031976145264719),(1297,1053940181219262635),(1298,16712098012),(1299,67103352950434546278785162),(1300,3579091732100301332494),(1301,3579091732100301447185),(1302,94018714427538),(1303,38690090776634818377809945),(1304,38689205319406831901343773),(1305,510074822237994280462605221918),(1306,122609909481569),(1307,15772385453),(1308,100067235586094),(1309,134156727763127),(1310,1067482319538241690),(1311,544997684231815238),(1312,30239925461017),(1313,1998941),(1314,8412728721340188074137),(1315,125908511481958),(1316,8154037394664548073504),(1317,8966176072399915933830),(1318,71938244396500788295458962),(1319,19940691821695221934863472956981952578),(1320,1022384193407967314),(1321,97867005051018),(1322,75264044999740253590274208),(1323,999917878962176135),(1324,15772475614),(1325,14161428627),(1326,8781650092566125297799),(1327,1067476821644869837),(1328,68010268680586249780183184),(1329,16376553619),(1330,569519521424225367597751271618),(1331,4722875449007676186672),(1332,1121520017039089872),(1333,1094473127419174958),(1334,396364600662286361),(1335,15772000410),(1336,1013423729169260689),(1337,508950193568473105),(1338,864749957629435968),(1339,4501523527323087593546),(1340,8375614539217297850503),(1341,1071984270166999209),(1342,1121527164602957993),(1343,30239925461014),(1344,589329584920792352575284904130),(1345,8781690634858376011911),(1346,16712098028),(1347,316941063245322563421615931406),(1348,5030592245946530158944270576828599),(1349,1094498968628002994),(1350,8191327264457945694343),(1351,1089993170044461257),(1352,544999334170386520),(1353,36876185524866361928048666),(1354,360331405596811281),(1355,391847256133091359),(1356,436896997308571670),(1357,134156258123989),(1358,133606502310101),(1359,3579091739248066830368),(1360,4722803380417381130272),(1361,133605831123122),(1362,34760196396652087761952794),(1363,544997684231807001),(1364,4464621008333893394464),(1365,47832447205407),(1366,16309256405),(1367,71939720343210412343918790),(1368,15503966415),(1369,16376406229),(1370,8966144564246632530114),(1371,1053942376617959478),(1372,106114416058422),(1373,1026942225639629000),(1374,136355079921832),(1375,1013431975707648145),(1376,1053937981860438159),(1377,134156190974157),(1378,869295345074798638),(1379,3948026620171965292558),(1380,1103452285570834457),(1381,8929264585249633525961),(1382,614091710252350758871991779478),(1383,16308953242),(1384,66528037625944),(1385,8966117537150907105427),(1386,1067423488015138896),(1387,8117508750867732578449),(1388,806211411294183506),(1389,576523980530999358),(1390,544983389170819097),(1391,1103448986633388114),(1392,16711909557),(1393,14765695187),(1394,14462706746241732370438),(1395,120954869981272),(1396,576523981403439166),(1397,3948026620171965292614),(1398,11745312907),(1399,15772426447),(1400,16711909589),(1401,7121267468502153134224),(1402,999917328870269063),(1403,770149624362426382),(1404,68916704772860842610278535),(1405,1026942224498704541),(1406,8929224049554385174726),(1407,16443154586),(1408,864790096045736000),(1409,1089971177462849706),(1410,16309256373),(1411,133053122248874),(1412,1094504467595583690),(1413,133605831139541),(1414,133605830860978),(1415,14765662413),(1416,1103448436743397464),(1417,1071983720075436198),(1418,38689795628729638756933664),(1419,16309305525),(1420,8929300622294264496308),(1421,1090000867967975594),(1422,1013428126947156118),(1423,100616455241875),(1424,8966185097194175643860),(1425,11409793163),(1426,15771869323),(1427,12282405018),(1428,71032804572534009650282690),(1429,725149913113411632),(1430,508942495712141344),(1431,14765629613),(1432,8929237560353267286214),(1433,38689205319406831364472861),(1434,129204563075226),(1435,133606434857133),(1436,16376488109),(1437,436899747295928345),(1438,9187505490382368080066),(1439,873792346357121158),(1440,38690090776634817572503577),(1441,1998957),(1442,1089989871509561545),(1443,71939277558301698439864459),(1444,106113610752145),(1445,123616834470152191827386402),(1446,8966189605742276329642),(1447,8966117537701804040339),(1448,71939498950755776856178823),(1449,2914864813214439653407),(1450,8412728729037172129949),(1451,1639371844329545772),(1452,106114483224721),(1453,133605831155925),(1454,8781442908838773792903),(1455,15772016794),(1456,1094503917571219669),(1457,8781695141208057569449),(1458,589330189051575192122328989834),(1459,16308936874),(1460,8781708649256818393226),(1461,16308715667),(1462,549492487161913406),(1463,549492487161913375),(1464,136905506963637),(1465,1040428282691272873),(1466,1392787),(1467,36876185524866912287842330),(1468,123158188392481),(1469,1117025764199792817),(1470,7933036814230610911367),(1471,1103514961828012178),(1472,75264192533105464797053010),(1473,4722875446807511965713),(1474,15503843423),(1475,873794545313308806),(1476,69521425950599287017750671),(1477,69521425950599287017750662),(1478,39549157744366023161490262293113553030),(1479,71939609680754869359984774),(1480,968391031765778567),(1481,1008859097451601967),(1482,589329282504820461436558229638),(1483,8781690634858912858247),(1484,97318457409680),(1485,8781690629910171271334),(1486,1040455773166624934),(1487,648580472037040158),(1488,69521130221648381739393046),(1489,69823878766432928203858114),(1490,134155452711068),(1491,1049460773398061206),(1492,2914864813214439620625),(1493,1117024114999713946),(1494,1071983720074961031),(1495,508942495175229454),(1496,3246865665347264126984),(1497,8486511180284925698087),(1498,69823878811473872481214658),(1499,584376613956038117154964471947),(1500,869295345477451806),(1501,136905506963639),(1502,136905507037410),(1503,1071985919098724522),(1504,508963937799643153),(1505,508950193300037649),(1506,1071983720075288745),(1507,113259361722383),(1508,3800452665383265624078),(1509,4722875446807444717585),(1510,508960090113040416),(1511,4722875425364820361247),(1512,396364601467789343),(1513,517963990832963606),(1514,7600923311624432263215),(1515,927847080649941007),(1516,38689205319407381053177873),(1517,8929021365024385925136),(1518,8929034874177625145458),(1519,71939498851661743459262606),(1520,73147133340642768407642226),(1521,564559297937638673671957897362),(1522,16309330134),(1523,98967590600734),(1524,8412526040113757700186),(1525,71939498793112749145948328),(1526,1071963375754666157),(1527,819754099772031039),(1528,1058472918978519209),(1529,136355684114605),(1530,136355684122804),(1531,9150409318259672588458),(1532,136352328212647),(1533,927798153926205470),(1534,32342344752912631104413710),(1535,7084360468456138932288),(1536,69823103782471361639809159),(1537,963875881091752000),(1538,8966189605742276296870),(1539,8486466149785069477952),(1540,8966189605742343676070),(1541,1071953480082866345),(1542,130853629149353),(1543,121510397894802),(1544,9003105604190109843602),(1545,1117025760575856811),(1546,65289410570967669760229511),(1547,134152164049067),(1548,16376479916),(1549,16376479915),(1550,130307833036971),(1551,1071985919098462378),(1552,1071985919098478765),(1553,1482922),(1554,96218677321870),(1555,113256207884305),(1556,58639654561363699512197254),(1557,7084094716490738565145),(1558,9150287705671201398812),(1559,1116976276981891161),(1560,15503966383),(1561,8302034744997255028884),(1562,38690090776634818378260512),(1563,75264635255001721230229656),(1564,968374537145409671),(1565,1058470171071864970),(1566,1058473471284658342),(1567,129207851794603),(1568,11611095179),(1569,1008906383766847551),(1570,66528238829631),(1571,100067235987519),(1572,963870387493060671),(1573,136905506562221),(1574,2028466291749516073564784185065478),(1575,12215124031),(1576,133606165790750),(1577,819735405792378943),(1578,1071985919098699951),(1579,123157516910655),(1580,12214730815),(1581,136904432869548),(1582,130857655722153),(1583,549501283456376894),(1584,1076490618572988554),(1585,67103352950441142543122578),(1586,1071953480082710663),(1587,1062974870412394690),(1588,4464621031976145002543),(1589,65289410570967669760229521),(1590,16241352734),(1591,436884902143983648),(1592,16712040629),(1593,4908912643605128467963932409708744),(1594,136355079987368),(1595,1094503917571219657),(1596,1071985919098699915),(1597,74959009283906837427200087),(1598,1117015867252736089),(1599,576949579732942313738684973250),(1600,128108541386920),(1601,15772401839),(1602,117112015798416),(1603,810742502202212376),(1604,8929233021562488823895),(1605,1071953480082833547),(1606,941344690761965702),(1607,136902151077918),(1608,129208119345182),(1609,4722875449006535221265),(1610,128655075131455),(1611,12147966099),(1612,963875885588070463),(1613,896308694488260742),(1614,38689205319406831901335581),(1615,918845935957803149),(1616,4624946529753759811187359830524064),(1617,564568668182809485254904529056),(1618,1008925627905581208),(1619,1482927),(1620,576519582283063358),(1621,4501415429385480650778),(1622,576496490122706976),(1623,4464548966684519170080),(1624,463919145969901590),(1625,62126769430560),(1626,128656552321179),(1627,576527828821483551),(1628,71939498851663392592461944),(1629,114912791191690),(1630,8781708650907428307148),(1631,1071985919300223182),(1632,130857656164558),(1633,569519521424225365398324953222),(1634,1094498966211616915),(1635,4722875442959758254112),(1636,9150657044280012767398),(1637,100060994592831),(1638,963853893275631759),(1639,73148498597878544135290967),(1640,1099011914909589718),(1641,14430101679),(1642,8265069165717538734161),(1643,4243161012353009967130),(1644,1053941280395296874),(1645,15101190319),(1646,8928634007625864036374),(1647,9150675058121249792105),(1648,1116991675178483832),(1649,124806650757288),(1650,69822771817652971488878680),(1651,1071963375754666123),(1652,544999333096316953),(1653,9039904513996642492566),(1654,4501492001574866247722),(1655,85772310077578),(1656,819740354534367366),(1657,70729835225346106966786186),(1658,1067447680156934282),(1659,12282314919),(1660,11946614931),(1661,1099011912023515292),(1662,1053942930266800302),(1663,15906259117),(1664,134698295296063),(1665,68917073748281861346967709),(1666,824255500577489038),(1667,6752301060730790305931),(1668,85772309971079),(1669,1458219),(1670,1026921332368310440),(1671,564559297457987292910505246854),(1672,8929151952371149840465),(1673,100066027626524),(1674,12214550591),(1675,13624492188),(1676,113261912113215),(1677,1089971177462759487),(1678,126456051843135),(1679,129205636825263),(1680,69823841841416834479612046),(1681,38689205319407381120557085),(1682,436899746691678238),(1683,8781438402490166026375),(1684,68915524032606492477980817),(1685,8412584592956965920913),(1686,11745468563),(1687,68915929865476964667949194),(1688,122609975640142),(1689,97867944616083),(1690,927840490828922958),(1691,8486430115490425069607),(1692,216198623187427345),(1693,1008919573410086987),(1694,963870386016215063),(1695,468430990793433135),(1696,1094503367748001970),(1697,549505681503010878),(1698,8412724202895677128800),(1699,13825204315),(1700,69518842685763405895426071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352e3cf8ac70f21 0x35360b3816b0d95 0x35126a7c00f002d 0x4c5ee4d459036) (w 0x35460e4892497bb 0x20f26a9c48f0e81 0xf326aac7a50392 0x3fc1594d578a0e)) (q (w 0x157c30289c09ab3 0x307a4e0c61f10ee 0x80c11a4c1f841a 0x35760e4892e9ab7) (w 0x6a26afc169061d 0x24926b0c1050212 0x22c3f54d639726 0x359e04589249acb))) (q (q (w 0x24626b4c163179d 0xc141244d6b84be 0x35be18582489adb 0x35c62ab85530c5d) (w 0x35ce02e8053176d 0xf241a48397106d 0x213c3dd4d758796 0x7dc13c49839306)) (q (w 0x197c32d88469aef 0x13a43e389fa9af3 0x35ee25187ff0e1a 0x2e405a81f904f1) (w 0x9e6139831483f3 0xadc1264d7d8332 0x35fe103826b05e2 0x1dd416382c11a6a)))) (q (q (q (w 0x35b46b78d190f56 0x82c4444d818ca6 0xb5c16f8d349b07 0x361e06684749b0b) (w 0x362638f85a9042d 0x47a4d4c1bd1351 0x77c20c40198032 0x36360e982509b17)) (q (w 0x23c26c7c07f0e59 0x2b542d74d918422 0x2d2c3564d938406 0x36564fc84309697) (w 0xbc21f5c49507d5 0x4e44574495841e 0x84e109824e9b2f 0x3666285840d0a69))) (q (q (w 0x14d429884e5081d 0x367655f89fb1b37 0x16526cfc6c70e1a 0x367c3fe4da1872e) (w 0x5740b8816d02c6 0x5a437587c70ffe 0x180c55184309b3f 0x36960f881e89b47)) (q (w 0x18826d3c2d90ea1 0x71443b4da998fa 0x36b620289fa9b57 0x9bc13582a10ea1) (w 0x89c0a74daf862a 0x36ce22184f09b63 0xc426dac65f1009 0x112c0ac4db78cbe))))) (q (q (q (q (w 0x14cc20780b11b73 0x12b42074dbb8a62 0x2652256c5310a66 0x36fe3028dbd8cae) (w 0x2ea26e0c2611009 0x13a44d34dc38392 0x8ea6e2c5330a6a 0x5c43964dc78116)) (q (w 0x372e275863e9b93 0x20126e6cd3d0e59 0x151c2ba4dcf8cae 0x1fc4b34c3d987a) (w 0x88411485b09ba3 0x3756154863a9ba7 0x20124abc9570499 0x10ec3034dd79116))) (q (q (w 0x30626ecc61f0c4a 0x2b6c4034ddb8c2a 0x377e4f8840e9bbb 0x22fa6f0c9a70a61) (w 0x6542564de38822 0x37960b1872c895b 0x8ca6f3c2071a19 0x83c5914233838a)) (q (w 0x240078c289bd3 0x30a668681c30026 0x252a04ac0950a1d 0x89417a494b838a) (w 0xc6418e845c9bd7 0xbfe34082fe9bdb 0x1a0628b84c30c95 0x1e826f7c47d17a1)))) (q (q (q (w 0xd2442e4df18a2a 0x37d61388d8c9be7 0x2ef2693c2111a4d 0xa0c5554df78bf2) (w 0x37ee1388b5c9bf3 0x9ea6fec09904a5 0x1ada6ffc1b9037a 0x30d440c4e01826a)) (q (w 0x1b141f786d2986b 0x121c4234c27984e 0x38160a182f29c07 0x381e103826d049d) (w 0x114c69e80f70db5 0x9c40e882509c13 0x70c0078d2e9c17 0x383616f81169a5f))) (q (q (w 0x1e52707c88b0f41 0x18244434e119556 0x385613088449c27 0x1e5a70bc6330bdd) (w 0x3c09e4a97952e 0x18d44204e198026 0xc8c5944e1b8c66 0x276440a4b298b5a)) (q (w 0x16fc68b85b09c3b 0x1eea70fc653041a 0x388e3308e218cba 0x1ec4712c65f1041) (w 0x38443974e279c46 0x1b242438e1c9c23 0x2b6c3de4e1d9032 0x38ae24389d89c53)))))) (q (q (q (q (q (w 0x38b616682c31851 0x2082717c635103d 0x2bdc1784e319116 0x38d603d823a9c67) (w 0x2c0e0de82251605 0xa5c006821716e9 0x27be4f782f09c6f 0x38e641f8ae91089)) (q (w 0x16ba5eec83317b9 0x38ee3298ce31a5e 0x299a71ecae90e6d 0xa347064a6784c2) (w 0x309c28d4e0d8aaa 0x1fa431a87f29c7f 0x390e654881e9c83 0x45c1488deb17e9))) (q (q (w 0x2342722c8dd05e6 0x391e19d833d09e2 0x1cda724c1b71c89 0x17d42da4e4b9952) (w 0xbc45ba8d17052e 0x11441514e4d8ca6 0x393e28a87ba88a3 0x2052728c05b0279)) (q (w 0x11da729c719026a 0xf9c45a4e5586d2 0x203426f43e785f6 0x22d644586d289bf) (w 0x393431d4e5790b6 0x27f2726c5bf041a 0x386417c4e5989b2 0xf9c28b4e5b9a5e)))) (q (q (q (w 0x96c18783eb0a32 0x211c26c831104ae 0x1f6c40a8763105a 0x2dd409e43e78e32) (w 0x32a43eb4e5d85ea 0x252c4e14e5f8f92 0x3986085894b9112 0x1d62731c2610e71)) (q (w 0x22c11c4e658186 0x153c2a5861c9ccf 0x5c43308d6a9cd3 0x1fec07f87949ad7) (w 0x6c6b588b49cd7 0x22d60b88661060a 0x35ae0b886611231 0x39b61788cff1a5d))) (q (q (w 0x23747368b03022d 0xc9c190856e9607 0x5c43308bce9cdf 0xc1400d8815179f) (w 0x38ec1068b069ce3 0x356271dc69b1606 0x2f3c00d4e73860a 0x7247394e75860a)) (q (w 0x38ea739cbcf0f42 0x210446e82df05ae 0x19844454e3b9076 0x45c2df883e9cef) (w 0x38ec54282df1cda 0x18d431988dd05ae 0xc1400d8e7316de 0x6c6eb8e711cea))))) (q (q (q (q (w 0x375e0b88661060a 0x1942701cbcf1c05 0x6c7388e030d02 0x3fc0b88661060a) (w 0x2f3e5e788469c07 0xc1400d8e031c1d 0x375e6eb81710cc2 0x5c43308dc11231)) (q (w 0x3706182801b1bae 0x386c4098631102d 0x380e1688dc09baf 0x41c04981e31801) (w 0x4ec6cb4c01806e 0x2459b86ba9b2f 0x6b416682c31802 0x4ec1488da30aa2))) (q (q (w 0x222c71c4e1b8272 0x2fd47368d0d17e6 0x198418282cd0586 0x386e70d88dd02e2) (w 0x386c59382cd1c89 0x342270dc3050036 0x1ec6904d09800a 0x79c4f284070762)) (q (w 0x2c7c06984f11296 0x183c09e863f0206 0xa4467d88e919fe 0x386468483050036) (w 0x101e1668e470586 0x101c4a5cdd70ca1 0xb341618e191c3e 0x386c33083051c8e)))) (q (q (q (w 0x101e45a8dc11c06 0x396a67dcd0d05e5 0xb0c7248d21822e 0x386c2038e47059a) (w 0x143c6e088b51c06 0xbd4111814e880f 0xbcc592889a916b 0x240098d4e9b83)) (q (w 0x380e03881509a9f 0x6a70dc4ef165d 0x1fd25e7c305179e 0x145271ccd6b04c2) (w 0x198418283ef150e 0x2a12543c08b02e2 0x277c6718e3b8b7e 0x20fc16b8609177a))) (q (q (w 0x24fc11d4e45908a 0x39ce0e48e5b855e 0x39c431a86331c89 0x12a46b5826109f6) (w 0x2f3c182801b080e 0x391659b8e2c979f 0x302271cc50d1c71 0x72430f88390af6)) (q (w 0xa7c3298e5b038a 0x20fc422813f05fe 0xc141f3882d0ec6 0x22c30c81710cc2) (w 0x96c5b786350c66 0x39c46b5826104ae 0xc1400d84071c72 0x35ac13087a1179e))))))) (q (q (q (q (q (q (w 0xc3a1f3c3050036 0xf9c0b88661060a 0x375c5f98e2c87cf 0x2dbe30c880f09f6) (w 0x13ec3198a871089 0x6c0458e6116de 0x38e41f3810b060a 0x101c5e783050036)) (q (w 0xf9c7128cb687cf 0x4ec09c8756880f 0xc14718801a89f7 0x2a1e1f384070c8a) (w 0x18fc57d840b0a85 0x368c04985a50b56 0xbcc178813909f6 0x2a5a205c7cf1036))) (q (q (w 0x102c1488283060a 0x18cc31a8823103e 0x1c4428787fd1016 0x101c5438163030a) (w 0x1a4c201418587ce 0x16fc1d085b08807 0x14343298e1b041a 0x150e2d282f08817)) (q (w 0xaa458b828d0c76 0x194c0ff8a7a950f 0x1f3c27d8dc094f7 0x15040ed8b96952f) (w 0x25ac40e4b6f8ca6 0x2a1c6a28a9716de 0x58c3888b250816 0x14343f5808b1232)))) (q (q (q (w 0x208c32283050036 0x101c31a881f0c66 0xf9c3cb81851016 0x2a1c0858e44950f) (w 0x18d4411881f1726 0xc1400d84070c66 0xf9c0c2880b1036 0xc161818b6c830b)) (q (w 0x2da21f3c1c910ed 0x383417844078ca6 0x2a145de85bf0b4a 0x2a5e56d873a950f) (w 0xbc25b4c30313c1 0x1cd40e489751ab6 0x2a5c39b8303085a 0x33424bac66116d2))) (q (q (w 0x2da631d863d0b4a 0x38b408381030d2d 0x2e4e4448b37042a 0x1cbc39b86350609) (w 0x133c1a684cc860b 0xc0c4ba8722972f 0x198456d49758e5e 0x1ccc5c9873b0606)) (q (w 0x1c844ba83050e5e 0x6143908e63030a 0x19842438624860b 0x20fc31a88148cc3) (w 0x2ade55b879492eb 0x2e4e3fd86351005 0x2f3e00880150d31 0x1ac265bc6350e6d))))) (q (q (q (q (w 0x356e00780090026 0x3c00480130d5d 0x38360be870a9ad7 0xbc270dcca9107d) (w 0x39145f94a17942e 0x61418287309c4b 0xc164f087ae830b 0x1eba718c86d0ca1)) (q (w 0xc143dc4e398c6a 0x396e3298c1e860b 0x2ca619f85bd1651 0x368a3a6c74d0f75) (w 0xa0c730c60314b6 0x3fc22981c9056a 0x18cc3de878b0e4a 0x168c50b4e638f5e))) (q (q (w 0x15f43dd4e718b56 0x2a1c3df855f1ceb 0x1ef4731855f8a72 0x1edc0e487af0c66) (w 0x8ea543c6510f16 0x1eec1f7857d1b26 0x7243298bbd0f7e 0x1ef43d5878b0f6e)) (q (w 0x1ef42af87af0c66 0x14345eb87af0c66 0x7243d88a870f5a 0xc14328878b0f6e) (w 0x38840c2876f10da 0xbc22afc1850f62 0x21b4182476f8cca 0x18cc3d74305830a)))) (q (q (q (w 0x364e5258bbe950f 0xd64234833f0c06 0x2c5c5808b6f171e 0x194c2878b0b1cb6) (w 0x1ef42a087a90f6a 0x157c0c28e31150e 0x194c5414b6f860a 0x370409c87489507)) (q (w 0x5943838b251506 0x1efc58084870d02 0x150434d8e5b162e 0x1ebc3d486330f7a) (w 0x1e2c28687ad01fe 0x2dbc43687250ca2 0x6143d8855f060a 0xc160c287b11c42))) (q (q (w 0x27822afc3970e99 0x6143dc87af1226 0x2a0e1f787ba8e9b 0x2dbe3d789131c51) (w 0x37061668b371601 0x3702714c1650e0d 0xc143a68b6f0586 0x6143d88e21030a)) (q (w 0xc161108d2e830b 0x1d3640386311005 0xb4c581cb0317e9 0x2dbe0c282dd05b2) (w 0x1afc1cb8a730f41 0xe5c5394dc18f3e 0x1fac410880b1c43 0x45c0098da29c63)))))) (q (q (q (q (q (w 0x20fc4ca88429cc7 0x5bc35b4e79906e 0xb744814e7b82ca 0x39fe0de8c189cfb) (w 0x34dc0e48b771021 0x2ddc3ca4e81855e 0x39e673c8e810f22 0x3a0642186351031)) (q (w 0x3a0e3cf8e73106d 0x18d44088e730f29 0x39ce73c8bc71d06 0x7941c58029025d) (w 0x1d74664862d0b1e 0xa0c30285f51ce6 0xbc431d8131123e 0x88411482f509a6))) (q (q (w 0xb4c46d88c304ea 0x194c18a82dd05b2 0x18d44084e738036 0x17842be8e79906e) (w 0x1b22741c9751d02 0x1ae436886b71cb2 0x3a0c4ba8e4104c6 0x1ce2741cc270ca2)) (q (w 0x17cc23b4b9f973e 0x3a1e524863e9d0b 0x33242fa8a490c79 0x39b46f58d0903ca) (w 0x3a0c46e86531d0e 0xb7416c82d311b6 0x5740c48193184e 0x6145b7801b1ce6)))) (q (q (q (w 0x368a524c1851cfa 0x240c3284b6f822e 0x20c69d83c89ce7 0x236c13a86cb19aa) (w 0x6143f583151042 0x34ee524881f0036 0x1cc43658e31103d 0x61469d81931492)) (q (w 0x39ec0bd86b89493 0x1fd413186c482f7 0x6141648a489a77 0x350c3fc4a49897e) (w 0x39ee0c483149c63 0x338c3298cbf1a41 0x101c65f8d2e9d07 0xb4c65fcce30ca6))) (q (q (w 0x2c1c73884069d0f 0x39ec743820d1ba6 0x29241698653164a 0xb4c7414e87830a) (w 0x3a0c1698e4c9d07 0x29260c28a491d0e 0x1cf435c8e2b0e59 0xb645244e2b8e72)) (q (w 0x5843884a49830a 0x6141648a489c9b 0x39f43e886509493 0xb747394e7d830a) (w 0x1b240b78c349ce7 0x3a0e2438ad0986b 0x1944740888f1725 0x236c114863b0c0a))))) (q (q (q (q (w 0x143416e8e7b1206 0x6f43088c18911f 0x32de65b872e9d0f 0x3a2631a8c9d0e2d) (w 0x387618a81931c39 0x9d431f84d31869 0x1c3c0b28e1d0452 0x32dc74084871d12)) (q (w 0x375c7438d211726 0x223c16e89031cfa 0x23743e88a490a1a 0x39c472d488f830a) (w 0x39ec58188db1ba6 0x292632982d305ba 0x29265248e1f11b5 0x202c40f86351ce5))) (q (q (w 0x6143e88a49111e 0x29262868e2a911f 0x223e0c282d9111d 0x2c0e17988e90279) (w 0x6160c282c9111d 0x223e0b8816b0dc5 0x2e4e0b881830db5 0x30d637686330df5)) (q (w 0x1a0270ec65314f9 0x387e07a86510912 0x1c94371888f0f5a 0x144411781850f5e) (w 0x3382715c50d1ade 0xb046974e718582 0xc54444827504ee 0x22444024e73831a)))) (q (q (q (w 0x2dba739ce730d8e 0xb045b7c01319c6 0x63418a827504ee 0xea421b84de9cf7) (w 0x2b7428d851707f6 0x2fa21fdc7c90d92 0x9dc16084378026 0xfec0c6831504ea)) (q (w 0x35bc70f880f1032 0x1ffc73943fb827e 0x35bc1fd87fb1bba 0x1444117818518fa) (w 0x18440f98c2887f7 0x222450f8b69057e 0x1a0437b80ed0522 0x1bcc63e86510c6a))) (q (q (w 0x8bc0c286eb0dda 0x30d432846818a22 0x61416583fb0d02 0x14346b78511045e) (w 0x1ccc73d8a4887f7 0x2a5c1fd82cb0a1a 0xfee6b783fb0e5e 0x5ac35a8275190d)) (q (w 0x287c65b468182de 0xb2c340865117ce 0x57418a81f70582 0x1444117818507f6) (w 0x28c438e43fb9ade 0xa447364a499032 0x292432889791bae 0x348450f85111c8e)))))))) (q (q (q (q (q (q (q (w 0x391c63e82c1058e 0x8bc0c282cb0a22 0x14441fd850d1ade 0x5ac0b286d892f3) (w 0x1b6c0bb86fe9493 0xfec4bc8a499492 0xfee288822f030a 0x38aa4bcc82f1ad5)) (q (w 0x2c5440243fb87f6 0x28c46984a978fce 0x125c3fc4a318e16 0xfbc4464b698dd2) (w 0x28c651885170a36 0x30bc26c851510c5 0x6145188c2d16d2 0x28c651a8511045e))) (q (q (w 0x28c251ac3ef10c5 0x18d45bb4a318596 0x6145248a3096ef 0x25e2518c511045e) (w 0x6346134be9962a 0x145c28d84d31186 0x34c60c68b58985b 0x10da6b5cc2d1a69)) (q (w 0x30b45f44437901e 0x125c4214be99ad6 0xe5c2698a370dee 0x309c43183c90a2a) (w 0x30b65b485111a62 0x30b4643849719c1 0x2fa45b48c2f0116 0x61416082cb058e)))) (q (q (q (w 0x2fa65188511045e 0xfc436b84970d69 0x30b628b851916d2 0xc5416082c70d01) (w 0x8bc0c28be902ba 0x276439c46818a22 0x1cf469884970d72 0xb0416582c717ce)) (q (w 0x8bc0c286db1462 0x1cf2518c6810a22 0x9d45f34b419682 0xc5435c82c1058e) (w 0x1b6c518815d0302 0x144411781850d02 0x1ee456387ae8d03 0x2a0c28c84d3146e))) (q (q (w 0x8bc0c2888f1602 0x2a0c28d4a318a22 0x1b8c16787bf092e 0x14441178185111e) (w 0x1efc2698a2e9507 0x28c415482c50c7a 0x2f5c37187ab1506 0xfec3408725111e)) (q (w 0xfee288822f030a 0x3434340cd2f05e1 0x353a518c8dd145f 0x89458446cd8d9a) (w 0x145440a4a83969a 0x146451a8b6897d3 0x1b6a51ac5110a2e 0x1ad26a7c16f0302))))) (q (q (q (q (w 0x35ae6a786b902d6 0x377637481770e15 0x5de37c81770e31 0x1fe43fa8aa70fe1) (w 0x2a0c3dc4e2b8dd2 0x2052739c38f072e 0x23d258ac7e9162a 0xd245364e7b822e)) (q (w 0x387c2448b149cfb 0x204258ac16b1ade 0x172c40c88151142 0xfec32a8e1f162a) (w 0x12240b58d6f061a 0x8c4e14b158596 0x36c61898db09d13 0x3a2e15d846d0af1))) (q (q (w 0x6b2746c56b0d75 0x21f2747c10d021e 0xd74523867b1596 0xa1c67e4a478ab2) (w 0x3a462a9856e99fb 0xd74305844515f9 0x3a4e1ae8478888b 0x3a5608b8009136d)) (q (w 0x343a74bc1431a11 0x343e00781c30012 0xdec2b48b0b0981 0x306274cc47508f6) (w 0xdec260477f8efe 0x202274dc47508f6 0x3a7640088051142 0x185a440c3231101)))) (q (q (q (w 0x18f4675c96919d6 0x31844f1863e9d3f 0x18418683fb0caa 0x278e444829105e6) (w 0x16a414482c71a5d 0x222446e85d1166e 0x2d3c4e986b29d43 0x2a1423e849718fa)) (q (w 0x8bc7508c6113c6 0x19540b5811b0a22 0xbcc030830d07f6 0x6a24f1c8890522) (w 0x3a5e31f83151d2e 0x894110832513f2 0x172c35d821713ca 0xbcc03089e3143a))) (q (q (w 0x8bc32a82911112 0x18f24f1c30d07f6 0x2a5c751cceb1332 0xbc417a82b910d6) (w 0x26c5fa85c1044a 0x296467e88dd0596 0x2a5e117830d07f6 0xbd415c886b08e9)) (q (w 0x2fd463e822505e2 0x11f4752c2cb0136 0x8bc52c8cfd152e 0x2a5e18683fb0a22) (w 0x2fcc16082c7145d 0xfec11786550ba2 0x2a5c16588dd061a 0x2a5e1638e94945f)))))) (q (q (q (q (q (w 0x2c540b5811b145d 0x3a8c74e4a2f93c6 0xbc417a82b910d6 0x26c5fa85c1044a) (w 0x237450e8cfd0596 0x8bc18683fb1562 0x287467e8ea49d2b 0x278c5178e9508fa)) (q (w 0xfec288822f162a 0x1caa4f1c11b061a 0xb2c5a04a2f9a4a 0x1ce42e5872b07de) (w 0x278c18683fb0caa 0x353c69886b8962b 0xb1c5f38b151492 0x2c564f1811b0582))) (q (q (w 0xb2c39e8a050e71 0x278e4f18b150e6a 0x88411280d31d2d 0x360c44489e505e6) (w 0x8a413d4b158522 0x220644083e29683 0x1be2692c7131ab5 0x35bc444820312ce)) (q (w 0x16dc4a3496780fe 0xb2c4b38bf50df2 0x251e4f182c90582 0x2ac426985150dd1) (w 0x89435d86f90c7e 0x259e3738889162a 0x29244b38ae90df5 0x1bdc4a386b51a62)))) (q (q (q (w 0xb2c1638c87143e 0xc341fd82c10592 0x1b6a4a3c9e31ade 0x251e4f189470592) (w 0x259e37c84891009 0x145c0bb8c5f1bb9 0x2ba61d88cb493c7 0x360265ac22b19e9)) (q (w 0x13cc0c24cf58a16 0x29ae6b78a6a830b 0x2d324c1c22f1305 0xaac7044b4d8b8a) (w 0x310609d8c409a9f 0x22a2541c5c51505 0x140c5e448a98b9a 0x2bae27f8aea8a07))) (q (q (w 0x166a5e4c5cf1bf9 0xcbc10c4d5b8c6a 0x3360668cf88433 0x222a67cc3011abd) (w 0x13e41f54d5f8cbe 0x13e632b89ac87d7 0x216a4d6c1bd1c91 0x3104205485b8606)) (q (w 0x29862208a608817 0x32726c0c1871b39 0xc1c4b54c9d89ea 0x36762aa8e6c9b07) (w 0x2aa226fc7c909bd 0x14342224aa9860e 0x377632c8620888b 0x194227ec4fd1ae9))))) (q (q (q (q (w 0x13d40804d758a0e 0x37f618382b48203 0x389227ac4f51665 0x18cc5cb4b33837e) (w 0x291e2868a46972f 0xfaa6acc3091ab1 0x172469343eb8cb2 0x2dde27f8b769a4f)) (q (w 0x299a559c60f1565 0x196c6564a678cbe 0x38961858d749c13 0x2e5a27ac16509e9) (w 0x155408b44ff89fe 0x2e5e49485af05e2 0x121657a80270909 0x1ada724c5a10ca9))) (q (q (w 0x34ba736c6c909b2 0x45c3404e95844a 0x3a761a0838c9d2f 0x2a5a752c221042d) (w 0x172c2b84a9791ba 0x2fee5fd87349d4f 0x38f639d8d6f1c79 0x38f45f982c11771)) (q (w 0x22245648c1a9c7b 0x65c36d873d0e5a 0x3aa671e89470e62 0x1cd45cf89cf0e71) (w 0x38f4754842d15de 0x1cc439e81990d72 0x89404d49cf928e 0x252a71ecbf505ea)))) (q (q (q (w 0xb1c74a494b9ade 0xb1c6864ea991ba 0x2fd446e8ea905e2 0x252c754cbf30582) (w 0x207c52c881c9297 0x18141648da89d57 0x252c41288891836 0x29b43774da9928e)) (q (w 0x2a52756c7fd18fa 0x3ab40c986cb19aa 0x3aac41087eb0692 0x1ff46d48591143a) (w 0xafa4e7c9cf128e 0x540658b151d1a 0xbcc0308217027a 0x8bc6d4c2911112))) (q (q (w 0xd245e14e8d8caa 0x29645778ea09d57 0x19544e781911d1a 0x140a4a5c22f1296) (w 0x107428249cf8106 0x3ab619285fa9d1b 0x12f24a5c2cb1295 0xe821e7c535079e)) (q (w 0x16be58d85af0b8e 0xbc45ba813b0355 0x36e42984eaf85ea 0x59c3764db989ca) (w 0x1ada758c72f0d92 0x282436d4eb382ce 0x3ad64fd85349413 0x3ace504815f1d65))))))) (q (q (q (q (q (q (w 0x3a5475bcd0d05e1 0x23745fa8b7b0b7e 0x14c44b4863c9d73 0xb1c75c83149d77) (w 0x3ae6165894b0582 0x1f1275ec3f30a05 0x123c37b4ded9bda 0x8845184ebf9006)) (q (w 0xb1c1608889062a 0x252e75c894b1d83 0x23b2667cccf0ff9 0x3322476c1d10b92) (w 0x2e5a75cc1df0b9a 0x1cc25cbc5c90422 0x5ee0bd86cb1c9a 0x1c42726c4871521))) (q (q (w 0x98c3674ec382be 0xcc45444ec59072 0x8fc1ef4a898642 0x291e2e58a469d8f) (w 0x3b2637d815f0e35 0xcfa765c3411785 0xb244c045b98b72 0x1ddc3c487850afa)) (q (w 0x26064a587811296 0xbc415c886b1d45 0x2fd40db85c11d2a 0x237467e8e3d0136) (w 0x3a8e1638a3099fb 0x26064c08ea919f9 0x85c4f283251629 0xbcc0308a1d0d76)))) (q (q (q (w 0x195414888891d42 0x90449449819302 0x28843a74ea996f6 0x1abc34c86b30eae) (w 0x24471f8cce9443 0x34b40ae8c7d1442 0x64409e4a2180b6 0x16c2e78a21199f)) (q (w 0x3a546968d050caa 0x2fd45188e3d0b6e 0xc4c16082c9058e 0x23b2510c98111ba) (w 0x28c65f98b9704de 0x341415c886b1711 0x2fd471e8e9505e2 0x173c75482c1058e))) (q (q (w 0x151451888dd0caa 0xc541608b7a9713 0x15145188b891442 0x81c7514a219302) (w 0xa4444486bb161a 0x26064c08a211906 0x1ce439e8a330e69 0x155408b85fc9443)) (q (w 0x28c659c863b19c6 0x1ae2510cb9f1441 0x3acc50486ff02e6 0x2014243882082e7) (w 0x331c3ba4a09908e 0x252c3c283dd0ef6 0x26045588a5919fa 0x1e24622801a87bb))))) (q (q (q (q (w 0x1b7a519c94b18fa 0x35bc3c4877b19d2 0x3a3c2f9847a9713 0x251c3e78b150ad2) (w 0xb245198b890036 0x18410b8c1b0c0a 0xf74148888905e6 0x5744c08a590caa)) (q (w 0xc547608b7a87bb 0x29641ee847b8582 0x354c3bc43dd9302 0x1e243c386df0e42) (w 0x36a467e894b0eee 0x6444c08a590caa 0x8da1eec3dd032e 0x13ac75d4721973e))) (q (q (w 0xc54347863e9297 0x11ea519c4eb0a66 0x30c44c08a5907ba 0x14e443c43dd9302) (w 0x540658b8690f3 0x81c69749818226 0x322c1268549162b 0x2a222a4c28f056e)) (q (w 0x84a544c32d064a 0x3d437c4213811a 0x17fc2248e9a96f7 0x10bc5a78293021a) (w 0x223c5c987248893 0x2e1e0f389c2969f 0x2e26147810d136d 0x1ce20f3c1e7163d)))) (q (q (q (w 0x42c4754b9782e2 0x311635d8da291d7 0x331e24b84bf0dc5 0x33ea6a9c20f1111) (w 0x6a267dc2f50416 0x36a617a82f3051e 0x2eba71ec2911b45 0x18cc3f44e3f8406)) (q (w 0x38a43924e9b8fee 0x3aa62e783e29c53 0x276a759c4290bfd 0x18c6a98dd70a8a) (w 0x43458f4d5380c2 0x1b7647586dc9d77 0x6c40da811b05d5 0x1b762298a890dba))) (q (q (w 0x1bfa475c4871141 0x2a26714817d02e2 0x1caa714c1710d2d 0x1cd2760c7ab02e2) (w 0x1d22766c7b702e2 0x2a4c3d54e299c52 0xda2549c7b90f5e 0x5c439e4ecf86f2)) (q (w 0x3b4e1a487f69da3 0x10cc19a84411985 0x67e0cf812e8883 0x20ea5a3c065168d) (w 0x330e5e9845b1da6 0x180a220c4411715 0x36a2769c29313f2 0xa9431e4aed95da)))))) (q (q (q (q (q (w 0x3b5e60387aa9dab 0x331276cc6dd115d 0xf441d04cc581a2 0x1cdc5bb872a87a3) (w 0x3b760b88b009db7 0x351c39785070fd1 0x128423c835f0a0f 0x225c27988b1021e)) (q (w 0x28ce0c88a329a8f 0x2c5276fccb30e71 0x3b86128825303ee 0x2972771c2171845) (w 0x225c27985c7119a 0x10a457c4a5d8016 0x13cc4d18a5708f2 0x1cd257cc00b112e))) (q (q (w 0x2052772c8110a02 0x6441754ee79966 0x22fc0eb85331a12 0xa444e18b0d05e6) (w 0x264435d8d4709e6 0x249c219835f163a 0x2c44b88cd000e 0x22c408785071722)) (q (w 0x1ccc280880e9a8f 0x249a6a3cd471dd3 0x249e0038b910866 0x2972242c0070909) (w 0x167a1cec339073a 0x141a2cfc3330b7a 0x22c40878af9073a 0x141a1cecee91a8e)))) (q (q (q (w 0x22c4087839d124e 0x172c3168576873b 0x274c1b181e30a0e 0xe7645884f3073a) (w 0x274e34b85010ea9 0x19418982c7176d 0x7f405b406580b2 0x66c4d482eb1aee)) (q (w 0x16602f805900ca 0x66c18982c71ae5 0x18dc02c83db011e 0xa2445b852f09d6) (w 0x42c44b84f311ea 0x4344e980110a0e 0x23342ab839d1162 0x2a8c2ab846308da))) (q (q (w 0x141c44b85fd0c06 0x22c408689d30022 0x1ce202cc6bb073a 0x162032c8150a02) (w 0x141c5778cdb0572 0x183c7594059912e 0xa262e78b86811f 0x13cc231c8bf0a5d)) (q (w 0xe74144446d912e 0x16627980590caa 0xa4c144c42f0c05 0x16602c85068527) (w 0x43466d839d03cd 0x274c45888970a0e 0x1141c6439d873a 0x1642798cfc808b))))) (q (q (q (q (w 0x225c458850719b6 0x2be624f8b4494bb 0x225c50d88cd08d9 0x4452e84a108db) (w 0x141c57c8ee9073a 0x2bbc02c88971162 0xf6202cc8970a0e 0x11c21cec3210646)) (q (w 0x274a52ec3250642 0x1624e9c011002a 0x3a4433d4059970a 0xcb4190887c8cf7) (w 0x289c0d68b9c95f3 0x2b4a5c8c35d0a26 0x2b4e2a381ad1d1e 0x3a2a5dbcb0f1345))) (q (q (w 0x141a67ec60b0b96 0x14ec2ae405980b2 0x2636188898c9a8f 0x16439185010f29) (w 0x65c427898c8a03 0x8c5c88111012e 0x16444b864f0c8e 0xd7423c8a5d0a26)) (q (w 0x57445884f30a0e 0xa40928110909f 0xd742898b9d08f2 0x1284283805909e6) (w 0x141a02cc8b1112e 0x151c523435d970a 0x3b944c280648a27 0x13cc297847d0a26)))) (q (q (q (w 0x245c44b85071162 0x263600589d28a27 0x22c444b8a690a25 0x191c4c3863c8a27) (w 0x22c45238ee50afa 0x141c03289170a8e 0x274c02c846c93a7 0x102420289a3116e)) (q (w 0x141c45885470a26 0x1664c688971dd2 0x14bc24c849f08ad 0x264a22bc89709e6) (w 0x111431c85a3109e 0x22dc032840d148e 0x22c402c8457176e 0x141c44b8ee9131a))) (q (q (w 0x15f432388bc888b 0x19448b84451dca 0x3ba44c6845707ca 0x15f44c388b100b2) (w 0x191c48b84451dca 0xd74236444580ca 0x115c2048bb7088a 0x141c774898d00b2)) (q (w 0x373202cc8971162 0x261477244459a9e 0x245c23e806506ba 0x14bc458889714d2) (w 0x2332032c89709e6 0x141c44b80651566 0x16602c898d1dd2 0x21fc45c839f1721))))))))) (q (q (q (q (q (q (q (q (w 0xd4c45f40658b8e 0x115e68b85b486bb 0xaca236c47d0c49 0x72445f899101da) (w 0x172c2e78ee5137a 0x16444b864f1312 0x26342808ee90a0e 0xef42d640599162)) (q (w 0xf9c41c44998762 0x6c466444f38f42 0xd6c2394501834e 0x141e113807888e7) (w 0x144e4ef89af0bf9 0x1806221844d0c01 0x22da323c8650d69 0x83c4b8464f9346))) (q (q (w 0x20bc3ee833e909f 0x4bc15380ea912f 0x22e602c86509163 0x22f6013802308f1) (w 0x1ada48bcb770e2d 0x1caa4b8c16d02c6 0x13224c2c72f1c96 0x353439844c980b2)) (q (w 0x1faa4c4cd6b0dde 0x5c43dc498d9d82 0x5c43d74993903e 0x26f60b486ee935f) (w 0x16428c49d38f62 0x26be4d7872e8a33 0x1c3a4c9c9930e6d 0x1c92534c72f02c6)))) (q (q (q (w 0x2e1638386e302be 0x2e4639b81630e2d 0x145a6a6c1690db1 0x5a43d44d4f80b2) (w 0x32f62a88cbc9ad7 0x202a5ecc05917b1 0x2ddc40f4d73935e 0x248c2dc4dcd8fd6)) (q (w 0x392e20885348b73 0x17ea4d8cd711361 0x33622b3c62f0ace 0x159c2384e8b96ee) (w 0x35360b18d4c9d23 0x228641388a1105d 0x16437486890e55 0x133602c84cc8d13))) (q (q (w 0x3ace20881950a69 0x3b063d5865b0ff1 0x23fe47f8d790f75 0x1cc26bcc35b1129) (w 0x3b9640f871113fa 0x1ec438881630e61 0x362c31d47119512 0x3ae467182bf0bea)) (q (w 0xb0c08582cd03be 0x15ba544c509030a 0x15442a9892308d2 0x41409749238ca6) (w 0x1ab46ec4eb981c2 0xef458584f09dd3 0x38a775c9350a82 0xfbc39c40e38666))))) (q (q (q (q (w 0x43c2c04eed8e56 0x17f415c85128b03 0x2e9c35d8a55024a 0x35c445f85830706) (w 0x11da777c6090c5e 0x195c3fa45678ace 0x195c41f4ef18ff2 0x195c40a4ef39086)) (q (w 0x19643fc4ef59032 0x195c39c4ef78fd6 0xa45c74ef98e7a 0x15041ac8b1308f2) (w 0x6647254efb8b8a 0x20f432b88389c97 0x195c1f986d69dfb 0x3c0624f88be9dff))) (q (q (w 0x1ba2706ce0d0f55 0x20aa59dc7ab1676 0x1c62781c7ef1952 0x383462f87bb02fa) (w 0x1f6228bc0590a2e 0x27f43924c5f96ee 0x38363d587b90e0e 0x353436d81750dfd)) (q (w 0xc043284b85970a 0x270c4cd8b869a9b 0x2f1c4c182369337 0x3c1e65488429e0b) (w 0x1eec784ce210d81 0x3c36045895a9e17 0x3c3e36781c90d7d 0x3c461468207022d)))) (q (q (q (w 0x1cfa6c3cd8718c5 0x2da459d4f139bd2 0x1645154b3b8fd6 0xbd478882f29457) (w 0x4e40d48a4c9e23 0x43c4e14f158276 0x4e40d44f1783c6 0x3c664448acf00c2)) (q (w 0x30c278dcca90f71 0x4e40d64f1d8a12 0xd8c0f085789e3f 0x6a41784f218b9a) (w 0x37a4789889b0272 0xbd409d889a9e27 0x60c5964f2385e2 0x1eac3fa87910dd2))) (q (q (w 0x4ec78f4f258fd6 0x10d2793c2f31e3f 0x3c6221ac05909a6 0x31040074f299e2e) (w 0x35366a687909e57 0x23c2796c1430629 0xec44794f2f84aa 0x111c5324f31877a)) (q (w 0x113451d4f338886 0x7243d04f358886 0x3c3439c4f379072 0x1faa786c8390f42) (w 0x230461b46898d12 0x2702226c443089a 0x3ba279cc1c90afa 0xbf417d81c70cd6)))))) (q (q (q (q (q (w 0x196c0798cf90566 0x3ba663b8efa838f 0x19645ecc16f17b1 0x1eac7608d4c9df7) (w 0x3c0a6a6c0591c82 0x203c41a87b50cb6 0x3c0e70687ae9d83 0x1c7442189fd0e79)) (q (w 0x1c1c4fe87b88e3b 0x1c5c6b4883e9e77 0x1c3c6b488149e7b 0x3c0c4c28f3d1952) (w 0x30c4436801b11fe 0x353426980590a12 0x3c0e78388189ad3 0x1b42783cf1b0f5d))) (q (q (w 0x71c37b8eb310ca 0x20dc41f81630afa 0x1d7c41487170e6e 0x383428485e31952) (w 0x1c7626988ff0e3a 0x180a706c2691231 0x1d6430f4f1b9b0e 0x20340e386ec9e7b)) (q (w 0x71e40c857d0ea6 0x71c75988650d91 0x1cbc408881502c6 0x178c38e870f0f5e) (w 0x3c046a688ff0a12 0x71e6b48ec1117e 0x1c143cf89fd0e45 0x353426981c70f2a)))) (q (q (q (w 0x1646a141c79126 0x350e5b48c9c8e3b 0x38c26a6cc8b1135 0x35a602c87eb1c82) (w 0x32a441f8515103d 0x207a718c90509a6 0x38c4654871702fa 0x3a04328417d920a)) (q (w 0x202c1f78d228ca3 0x134c0be870f102a 0x24147838059120a 0x27820bec1c71ad2) (w 0x32a43cf41c780b2 0x5f6449817c93c3 0x15546188ee9067d 0x24d4585850909ce))) (q (q (w 0x2702691c5411dd6 0x1fd43f8857d1a6e 0x23fc3d587f90f22 0x139c44588969383) (w 0x370c3694e3189c6 0x1be4759897f1072 0x1ce40e482b301e6 0x25fe02c801b1072)) (q (w 0x2aa439e8d551ccd 0x6c284897f04c2 0x23fc7188059093e 0x1424641801b1382) (w 0x25fe02c817d1a46 0x2ea636089831751 0x3acc371894f0e49 0x22fc78081c91752))))) (q (q (q (q (w 0x27044bf87b50f6e 0x348c2848c830036 0x1e2a4bfc05902fa 0x6c47f897f1c1e) (w 0x1640be85091906 0x1c4c0b1873292ff 0x1bfc0bc86b89b87 0x14d4207817992e2)) (q (w 0x138c2848dc31e02 0x7245d4497182ba 0x3c0429a840f0f16 0x5744b887b50f6e) (w 0x138c00d89c112fe 0x5f42848c831a46 0x1424641886d00b2 0x32cc3fa497182fa))) (q (q (w 0x8445e83be92ff 0x1882010c47906d2 0x8423e85170eb2 0x13cc15980ed0182) (w 0x9544c1825b04ae 0x20e441081c90622 0x8648284d3108e 0x2aa412dc5151049)) (q (w 0x38c26980210a2f 0x37c43cb402192fe 0x6c4bf80210eb3 0x134c7998c8309e2) (w 0x25c4071817d1a46 0x8444ab402180b2 0x13c404782831b56 0x1cac6a181851e62)))) (q (q (q (w 0x1fac3f4870b0f22 0x3cbc18849c18ca6 0x13d26a1c2111753 0x194c6a14dab87de) (w 0x1ce44318c9c9be3 0x145c40a87191042 0x134c6f8801b030a 0x1c8a28bc059120a)) (q (w 0x1c143cb87a11b56 0x844e085170f2a 0x1c444b8890502fa 0x134c727402192e2) (w 0x1c440bec7b10f56 0x8644989710042 0x145428bce1b1029 0x2706721880a92e3))) (q (q (w 0x2cec3ba8d791e25 0x28d44e04b3b92fe 0x37c602c890509a6 0x6c3288aa90a2d) (w 0x2cec6f88d791e26 0x13ac48284ef09a6 0x16401088dd15f6 0x1e544f087908a2f)) (q (w 0x8427589050a2e 0xbdc14184f28a2f 0x35e435782150276 0x3cc4cc86f9085e) (w 0x1ce40e482b301da 0x211a279caa91072 0x13cc3ac425b84b6 0x6c774897f04b6))))))) (q (q (q (q (q (q (w 0x13bc26985171906 0x8446e8afb09d6 0x5c44c244f380b2 0x209228bc98d1382) (w 0x5c439146519da2 0x241428b49e18f2e 0x145e01084eb09e6 0x2cee40e8f391041)) (q (w 0x3b3477689650e71 0x6c7748b3b02e2 0x19444f085171906 0x241446e8afb09e6) (w 0x13ce02c802109d6 0x8427984eb02f9 0x32a459287b882fb 0x35e40208eb90e92))) (q (q (w 0x5745bc8b4f094e 0x1eac3d88afb02fa 0x13bc27987b50f5e 0x5f601084eb120a) (w 0x241038419142d 0x3c844af85871d0e 0x106646e8f1303c2 0x24144b889051381)) (q (w 0x134c01084eb1ad2 0x2c5c6fa800889e7 0x106404886bb1c0e 0x106646e86531e26) (w 0x145e5c989bd0e61 0x13cc5bc8419030a 0x5f446e8afb09d6 0x2de418844f38042)))) (q (q (q (w 0x954146811704e2 0x241410888f105e2 0x2c5c2c38cbe92cb 0x25c61ac854110ce) (w 0x16412d8a351675 0x25c428b897f0eb2 0x102c4b2801b030a 0x241426984f3164a)) (q (w 0x237457d865309d6 0x96e02c802102fa 0x10640c28b4f1469 0x1ee41cb8a2b0d82) (w 0x1c943d887ab120a 0x3bec360441980b2 0xbc4146811704e2 0x1b8a279c21111e2))) (q (q (w 0x6c0c281c9129e 0x102c4b887b709e6 0x1ec43928419164a 0x1ebc3d587bf0f16) (w 0x194c46e8afb04b6 0x8427584d302fa 0x1faa010c89300b2 0x34240d4417d9c56)) (q (w 0x17dc17882f3041e 0x2da44f1425b885e 0x16448187eb1c82 0x13ce1748c188833) (w 0x145e37b86350dd9 0x57451a8ee51015 0x10642798611137e 0x1faa20cc0591206))))) (q (q (q (q (w 0x20fa3acc80b1dca 0x71c38b87371b56 0x24145f48758920b 0x241648187591ad2) (w 0x24140ae8b4902f5 0x237426988bf0832 0x26ec4df44198042 0x17dc68482f2920b)) (q (w 0x15d24b2c4f30222 0x7943bf83830be6 0x35e416c83150a6a 0x11e42178965032e) (w 0xcd41ac8c310b72 0x259646e83331346 0x34dc395894f0dd1 0x96c78d494f8f22))) (q (q (w 0x3864788425b89e6 0x96c0cb82d911aa 0x259435d8b170ba2 0x106419980e31346) (w 0x1066010865511ba 0x25962d4859d142d 0x25ae39a8b9f12d5 0x25ac53f8d49055d)) (q (w 0x1e845e186be92d7 0x11e41a0896b0e46 0x2c0c68482830222 0x253c78d842f1756) (w 0x6c5e3865512ca 0x16ca4a7c0591906 0x9ec5a0820d1a2e 0x253c0cb82d9062a)))) (q (q (q (w 0x237445f8f011c96 0x10644b28c831a46 0x2c0a4a7c0210caa 0x13024b5c42f0bee) (w 0x8344b58a6511b6 0x2e941de83b10b66 0x253c58580e309e2 0x195420c8d2312ca)) (q (w 0x265c2ba44198042 0x3a646c38111070e 0x2dac17985f50bee 0x13cc30889bf0286) (w 0xe1e1ac84eb0caa 0xc5446d82211e45 0x13bc1c381891af2 0x1a221c3c8dd15f6))) (q (q (w 0x1a263f58ef716d2 0x253e3448c2d1381 0x11f47818ddd1381 0x13cc30285f71b0e) (w 0x50c17986891206 0x2c5c27584d3137e 0x8420c83870d76 0x236c1108eae870f)) (q (w 0x1a260c48d79062a 0x355430e8c2d10bd 0x17ec23e86050476 0x2eac5e382031b0e) (w 0x50c0c682f505e6 0x240c58b89bf02ba 0x171464189650036 0x13ac57d8689070e)))))) (q (q (q (q (q (w 0x134c32a841909de 0xe1e02c802111ba 0x26fc3ac815d1469 0x842698e871206) (w 0x106602c83870a12 0x3482344cbed11b5 0x1a243acc26b04de 0x237420c81851d0e)) (q (w 0xe1c28486530042 0x5740c6894e8833 0x134c7438903137e 0x8420c83870a12) (w 0x235446d468980b2 0x10643448189030a 0x10661c385090042 0xbc4478828d0eb1))) (q (q (w 0x1a2632988dd0422 0x342421780cd1ca9 0x23c1798b030982 0x9dc13a8d208eb3) (w 0xef420980b690bf 0x4f402a85b100b6 0x104e07182f51a2e 0x253e2fa85a50c75)) (q (w 0x1266585849909e1 0x28c442f81fd0825 0x26fc2fa894f033a 0x23743ac828d052a) (w 0x194c284849901c6 0x846918689030a 0x104e20c83870a12 0x23c4146826f022d)))) (q (q (q (w 0x1d6646e821105e2 0x217e58b85a51ba9 0x25961788e05137e 0x11ac1c681f5005d) (w 0x45431b85fb08be 0xbd420b809f129e 0xd6c01e8143031a 0xa3444d8117137e)) (q (w 0x2bec277850912ca 0x102c3ac8b2511ba 0xe1c32984190826 0x102c3ac81850042) (w 0x194c28484190826 0x96a01ec021070e 0x195438f88dd1e02 0x38c260825a870f))) (q (q (w 0x195438f8b0b070e 0x1f4212dc03d0fa2 0xf425f825b1906 0x24241cb8c9484b7) (w 0x92462b81350d12 0x344c68a87d11a32 0xf4010825b0a12 0x1afc1cb8a2a84b7)) (q (w 0xbd418482110f3e 0x1f4468c824918ae 0x13ac0a1818d1a2a 0x8401e8c4f04b6) (w 0xf62508eee8043 0x20843658e210e61 0x113212dc80b103e 0xe1e3048ba5088e))))) (q (q (q (q (w 0x2e92205c021007a 0x8430484139e66 0x338c73d441981c6 0x3a442218ba4889b) (w 0xf420584a90832 0xe1a01ec0210c12 0x8a447843878a12 0x277c6908207150a)) (q (w 0xe1c25482d7030a 0xf432985091c8e 0xbda01ec0210c12 0x2a1408885a51a12) (w 0x10bc6fb8a55024a 0x18bc63f8383174e 0x348c30484a1117e 0x8401e8bbd0aa2))) (q (q (w 0xe1c0718412870f 0x8401e8d230c12 0x14243048ba4870f 0x102c22389b08817) (w 0x348c1c3850901c6 0xf60108609007a 0x22fc6848111174d 0x342408843878a12)) (q (w 0x2e944d884430ace 0xbd45ba838701c6 0x277c16a82dd1d2a 0x23741de849b0c5e) (w 0x84304803d0c76 0x6ac09d814e807b 0x2e9c6bc8123024a 0x194c4788184870f)))) (q (q (q (w 0x23d42898295070e 0x1dfc60e86bb0456 0x126c31785831832 0x338a1c3c60911ba) (w 0x2ef42df85a51846 0x13bc27589dd070e 0xe1e46e8afb0c12 0x3a543bf8f2d05e9)) (q (w 0x27741c382d51462 0xf454288dd15f6 0x2cfa010c0210c12 0x3c0456788890b02) (w 0xa4c5088557117e 0x42c4d48c18807b 0xd642dc84790be6 0x154435d88bf1e02))) (q (q (w 0x8479a84e7007a 0x2b3c5168888870f 0x184444440b8526 0x106676c8413959e) (w 0x841c384531e2e 0x174461c84188a27 0x195414884530a26 0x2e2a20cc021070e)) (q (w 0x40c1498ad30ad2 0x1c0068449085e 0x8432a83870832 0x2b34086813c870f) (w 0x2a246ea84130e7e 0x142427883bd1e2e 0x1aec20544199e6a 0xe1e01083870832)))))))) (q (q (q (q (q (q (q (w 0x85c4d481851af1 0x23742098c39067e 0x13bc2758f191112 0x841488f35070e) (w 0x102e0b18310870f 0x238c20cc5a91111 0x144e0108387007a 0x266c08784130db9)) (q (w 0x2e1a224c4490982 0x42c16182cd0012 0x13c419d8f310892 0x3cd428980e31dd6) (w 0x11260108387166e 0x7c01280b31e09 0x244c48689c31aee 0x50c0a4810f0406))) (q (q (w 0x320c5678f191112 0x841c38b370892 0x270c0eb8b868167 0x375410a8d211d1e) (w 0xef41d88f310b62 0x391c24c8eeb09e2 0x194c0108b371e6a 0x217c17544498a12)) (q (w 0x43c4e18e4503ae 0x13bc65e8f191112 0xe1c05986530892 0x3a3c74240b38042) (w 0xf478086bb0ad2 0xf7432a8c1b1206 0x84209829105e2 0xf602c80b311ba)))) (q (q (q (w 0x15b41c3c4c108ed 0xa4c58f82c90d76 0x38c581896b021a 0xa4e79a8291174a) (w 0x14241498e0508f5 0x8414880b3007a 0x195452c8ea0807b 0xa4e14882f10422)) (q (w 0x3c64160810f152d 0x84414984491e52 0xa44178803d166e 0x6b201ec0210166) (w 0x10bc5dd8f170826 0x316a059c6091476 0x2eec05986bb166e 0x1dca010c021007a))) (q (q (w 0x2c244798bcf07ce 0xc0432d8ca90fb2 0x27943a283230f52 0xa0c0058011002a) (w 0x1f9419383250c06 0x128c29589be807b 0x2cc09484c08167 0xcc41968a5d11de)) (q (w 0xc0632c8ca88167 0x314c18085ad0fb1 0x2cc32985090f9e 0x18dc30487e5007a) (w 0x1f0c58b89e50bf6 0x4400a83230f96 0x84193800b064a 0x29947998c728043))))) (q (q (q (q (w 0x340c565403d8042 0x4340d440b396aa 0x146a1f3c2bf1872 0x164448444980b2) (w 0x133e02c84ce8933 0x116a265c0590995 0x16422e445b80b2 0x116602c845888bb)) (q (w 0xf22268c05909a1 0x1641e543c980b2 0xf1e02c83c68797 0x241a1e6c0590799) (w 0x16454f451380b2 0x159e02c89d88a37 0x1f22b4c05915b5 0x16400d407d80b2))) (q (q (w 0x160602c8cae8037 0x2db22dcc0591a95 0x16470f45f380b2 0xfee02c83fa8d13) (w 0x251a36ec05913e5 0x16447d473f80b2 0x224602c8ac690bf 0x37b247dc0591451)) (q (w 0x1641ee490780b2 0x242602c8a9287bb 0x30a202cc0591985 0x194c60689479846) (w 0xb3c162800e929f 0x2486011892092cb 0x21124b5c13109a1 0xe3c26749718cba)))) (q (q (q (w 0x26c60fb8bdc9337 0x1c8a4dec3271d59 0x116a222cd3d088a 0xd0422d49c181ee) (w 0x27760e48dfc93b3 0x1124f1c34908b9 0x2aac395404586da 0x1c8a1b6c7e70f22)) (q (w 0x2aac3ce49f38562 0x1b8250bc8010e6a 0x1ca2514c6db1556 0x940f44a2d9556) (w 0xb6c16a8bea83d3 0xe5c27e88029463 0x28d6520879489fb 0x11c2532c42308b9))) (q (q (w 0x3346314a898942 0x35444004a9388ea 0x1b2254bc72d0f26 0x363c3634a9f9c02) (w 0x2b363248236958f 0x28c2569c2d5160d 0x2b6e569820711ba 0x3444584c0810a05)) (q (w 0x201c42287f71076 0x2c5259dc73b0daa 0x2cfe16d8ad305aa 0x81c3a84b418fde) (w 0x2da616d8ad305aa 0x1b2475e80810e5d 0x6641a4845d0846 0x209e4138b3e96db)))))) (q (q (q (q (q (w 0x2b4c16a88dd1629 0x2db44134b1585b6 0x173459d8b4116d2 0x6640cb84450b9e) (w 0x120c527482795b6 0x144c53683e907da 0x1fd4040853b0692 0x1be436988051072)) (q (w 0x1ce43ed882d107e 0x17342e48b3b104e 0x66430c8adb0b9e 0x29842184513832e) (w 0x336c30485fb14c6 0x664413c71f0ca6 0x14845124a4f8a26 0x144e2898a4f0caa))) (q (q (w 0x293e1088d1713b5 0x1212289c3130a25 0x360438d44858046 0x2b6e15482e094c3) (w 0x6a59dc2d10335 0x23b42a34b3f9e3a 0x26a468681f7178a 0x2d060ef85cd057e)) (q (w 0x30e412582cf1bcd 0x43c5464b6d83ba 0x22c1e54a8d8a1a 0x2e9e1f28518973f) (w 0x44a5d5c1710e75 0x2e2a5ddc005001a 0x3a4a4fcc00713f2 0x197445c4bc58a1a)))) (q (q (q (w 0xb641698bdc979f 0x1b54614cb5917d3 0x1ef40ae873b02de 0x214c05e4c2d9756) (w 0x5ac39d4c39825e 0x30b661686fb18e7 0x31fe2988e4b16a9 0x32be29481490169)) (q (w 0x14cc058c0b102b1 0x2d541c48cae997b 0x112c65e8314995f 0x208c63f8533081e) (w 0x20cc3f0815d185a 0x30b44118c7f195e 0x112e41987e102ba 0x208c0ae8ad70a65))) (q (q (w 0x208c22584eb185a 0x13ac299444b985a 0x30b4411815d18ff 0x103c0578db8995f) (w 0x20cc3f0844b195e 0x2be0ae8c2d1046 0x2102225cc4d099d 0xb2c1ee4caf9636)) (q (w 0x1b540b3873a997b 0x1cea057c6fb015e 0x4ba057c0af1d92 0x1c6a661c531123e) (w 0x9d436a81611296 0xb741698be9062a 0x2bc616882302ba 0xee458d40af8e76))))) (q (q (q (q (w 0x1ef40b6873a9297 0x2982681c6d5015e 0x2bc3de873b02c6 0x208c4198d030fc2) (w 0x13ac6dd4a61985a 0x1bec0b4873a985b 0x2be05787bd14c2 0x222a530c64515cd)) (q (w 0x340e3268ae78c8a 0x340c689cc830035 0x375c32680af108a 0x211468187869a33) (w 0x1b7618186dc9a47 0x14da69bc08b1aad 0x201a6a4c19513f6 0xebc1e8447f88fe))) (q (q (w 0x352e6eb88b887a3 0x322424382df1091 0x14443f08065100e 0x1b743c3406588fa) (w 0x19746b786889913 0x355e6b78dd09aa3 0x61440386890df5 0x1e1c6b788230a1a)) (q (w 0xf8404986d49ad3 0x197428c83e507fa 0xd5c05785c71046 0x4e4352884506af) (w 0x20cc57d84eb09a6 0x20ea6c0c2150fc2 0xa2c5ee806512b6 0x1963c38d6f05e6)))) (q (q (q (w 0x198c1a9847f11b1 0x1ec042808707c2 0xfd405f87a300ca 0x14640d48da907ca) (w 0x211432e83571a9e 0x1d9c3ef88311b02 0x13ac411820309a6 0x1f844198afb06de)) (q (w 0x1e1c10a820d0b8e 0x2112032c0af0422 0x201c37d8c731aa2 0x1e1c032850d030a) (w 0x13ac41188170422 0x2164198eb680cb 0x23cc79887610741 0x16fc51b8e5b14de))) (q (q (w 0x303404240878ca6 0x2442042c2110ca6 0x21c479854507aa 0x21410885bf1cb6) (w 0x299c3fb40859bae 0x60c3c386451ad2 0x31b428881850df6 0x2143c3864507f6)) (q (w 0x385448c40bf902e 0x348a1abc73b0c8a 0xb1c5ee43f5810a 0x16fc1fa87bd0582) (w 0x26c418a43f59bae 0xb345ee447f8582 0x1bec275863d0552 0x1ef40b181690e36))))))) (q (q (q (q (q (w 0x1cec1fa815d08fe 0x16fc42280bf1046 0x2c6a05fc5b71bae 0x2f7410683f59a2e) (w 0x2fd431f84eb059e 0x1d8605f8dd71baa 0xf0c326815b1211 0x1ec1e6415b88ba)) (q (w 0x16440ad87248fbf 0x3af43dd415b8692 0x1b8c2448d4e92b7 0x26c626c8649097e) (w 0x3b82691c1dd0d41 0x279451d871f0552 0x17344ad87b69b03 0x1ef43a087ae92b7))) (q (q (w 0x1aec44982a91422 0x12fc37189130d42 0x32c44654d8f8e4a 0x35bc3da8d8f1dc2) (w 0x1b8c07a87b71226 0x1b026c7c725097e 0x92c3dd826d1d56 0x3b845808bff1196)) (q (w 0x123c3df82c5059e 0x35bc39287b51b1e 0x12fc37188931226 0x34b45804d8f8f6e) (w 0x1ea40ee81a7058a 0x36a6449891303a2 0x1eea252c4a511e1 0x8443dc853b147e)))) (q (q (q (w 0x11d41a080d305de 0x298c28487bd144e 0xbac66382a90f62 0x74423e8da90f7e) (w 0x12fc14781df0f6e 0x1ea448981dd034e 0x36a44d44cc79126 0x39d43124da9897e)) (q (w 0x77c3db8dab8c92 0x2c0416287bf198e 0x224c48981d11b52 0x362c4448544998f) (w 0x844479894f0b6a 0x1ed41c783970f72 0x7745e448f38ca6 0x81c6208d2d0366))) (q (q (w 0xa1c04c8ee09b17 0x194c58f82bf0352 0x3c545934da9841e 0x7740e8823d1602) (w 0x1ed46c5894f1b52 0x194c44989130f52 0x6a40868cc6847b 0x224c0ee87a9041e)) (q (w 0x7445808c231226 0x1eea593c8931226 0x1efc36084970ace 0x1b8c5a78965011a) (w 0x94c011810b0e92 0x194c48987b5129e 0x253e4498b271d76 0x1ec0488bfd0d81))))) (q (q (q (q (w 0xf9c3dc82871dc2 0x253c108820f0352 0x1ea43da8b271d76 0x1eac32988931226) (w 0x23cc515494f8a1a 0x1d24048810f0d82 0x1c9475d867704a6 0x14343d586531126)) (q (w 0x2596489894f040e 0x1b04593c08d1c0d 0x1c944798cc71456 0x1eac32988931226) (w 0x28ae4b2894f0a1a 0x43415e84950365 0x253c4b281dd1456 0x253e44989130f52))) (q (q (w 0x26c24b2c2bb1125 0x259411e87070e22 0x1ebc4a7850f0f5a 0x25c0d5423d8f62) (w 0xa1c77089659792 0x194c15f8b1f1b52 0x243c4be87be9363 0xac7708d8f058a)) (q (w 0x26c432986490046 0x1ed43d489131126 0x12fc37184891302 0x26c43d7894f0f5a) (w 0x1ed43d489131126 0x1ebc4a7850f047a 0xa3c699423d8f62 0xd044878c06929f)))) (w 0x298c66b87bc92fb 0x14243d681310f5e 0x9b1847a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,3246946730140288335879),(13,11677450286),(16,133605495595214),(30,569519521608697314683253227714),(34,315820256189040086022676158314906763001990),(37,5050869701673777107024439084695687),(43,6494024117452704669832),(44,73148498516750528387145750),(50,599234011560419632236458819615),(54,6383294111765882896523),(59,66498447125093785481150608),(62,463914747386011655),(66,8929228535009385603186),(67,8929282600197227405485),(71,133605092925618),(74,8265145765398272155791),(77,1117025764199792812),(79,113261375783055),(80,117659959230615),(87,133055806062625),(88,66498631615052520713519249),(89,4908915121298927841069898204201117),(95,8929291607394938216562),(99,990879889489027212),(102,1237139),(107,64383048328715367900954771),(113,123160135016604),(128,4243188036150737166358),(138,8781713157805590560972),(139,1026919683100868776),(170,14765400237),(173,475401317651681854328714821695),(185,85772108693537),(187,702645112270495777),(188,85771571175457),(189,123155772473377),(190,9150621011633360797774),(194,123160269013145),(207,4543794599349140874029354768793736),(210,194621209395299),(211,873790146729820294),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,70375925571646),(231,10847144907794660253702),(242,819750800968704134),(243,8486326528305781694598),(244,1035927981128999055),(246,891353100192596835057327996998),(252,515041091202301341315915432076),(265,8781708621766947119243),(267,1053937981860438154),(268,71032878404550149388493005),(270,806239998461861919),(281,6161491770187320737806),(286,1008928924962914367),(292,516126),(301,1053965467771469903),(316,106114617442449),(318,105564995960976),(319,8633940980853356912704),(322,1378164161628233746),(324,1094498968694833299),(329,8966176087794890842295),(331,1089971177462849682),(337,116560246309013),(370,136352328237208),(372,136351657074840),(383,30225396227354094496661532),(384,4464594004330261635134),(386,1026919682966642856),(395,80273610948675),(405,14499591248083033849922),(419,15973671119),(422,2332724719933924086383570313297926),(424,12027736546106405347334),(427,8928778137106114797600),(430,68917073748280761298510018),(434,1035945575865450695),(435,963883583378350214),(436,1035941177416278150),(437,4766935778193287541307972288839874),(438,963883582169399346),(451,5030592243830799285141530316308630),(462,1071978771065200835),(464,113263389532298),(465,128656552321162),(470,20106865611006487074551378498111995970),(479,8154384215269987958920),(483,43985767317574),(484,43985767317518),(485,43985767284750),(486,43435675926542),(487,614086269754220192650973413528),(488,114912589373578),(489,8301953677456122576942),(493,936862535504150670),(494,1117014766332076160),(499,532372856547274895651708911754),(501,544988886527975456),(506,1090000867967713436),(507,8966090515553747280019),(508,100067437764751),(509,8228072085981523083311),(513,119687788644910898784829456),(515,8670987650768647307402),(517,4722659250933506236445),(519,8412728724089973784721),(521,16308953227),(523,123159329751184),(524,1094506116862992567),(525,123159598211216),(531,616563056637872162360201330848),(534,133606435250206),(536,117661972979858),(537,133055135768722),(538,995380737988059218),(539,98967590600794),(544,599232500440074650135412490374),(546,117659959230487),(548,576514084523606048),(549,166074412273572296538840816186510748631046),(550,9187573048773214306472),(552,134702188167317),(555,1071985919098437788),(556,48384350765078),(557,48384350666774),(558,47834259308566),(560,8781695141206782566535),(561,68917073752784910748811458),(566,119305602539624),(569,67103352950441143818174599),(573,1117021363401842848),(575,8929093427020363464818),(578,1089993170043920519),(586,11946811531),(588,508960090112598033),(589,9187505488733838868674),(590,124801549918246),(594,532377692656372716590695891078),(598,68917073752787108832157841),(599,9187505488733100589209),(603,53199119357155448965939336),(605,9150580475388960710808),(607,1253439),(612,4501487489728901693519),(613,414381199000682522),(614,549489738181656602),(615,549489738181591066),(616,549489187821797402),(623,3431499767861029175324),(633,1117026863711436952),(634,4722803382066648178717),(635,436896997308817433),(636,544997684567400496),(637,1008892638596743264),(638,579425459515802144929881874446),(639,2332724720236450689190755142156294),(640,614090199095229369017886130310),(641,463918595744325646),(642,38688873246483358190657561),(643,918831641232777354),(649,75263934269720270768300193),(650,508960090381475872),(651,128653062004760),(652,576514084792041504),(653,436899747295928352),(670,194621209362531),(671,999917329071677587),(673,130307900334258),(674,16242229475),(675,16242262243),(676,589314773697722487774232510598),(687,58032387381633171166068750),(691,508960090112655377),(692,70376462442558),(703,2271889873848535090615370251567138),(704,544988887132012576),(709,136355080093864),(710,128108541313192),(711,136355079848104),(717,4501487493027436552234),(719,9003069579242119995586),(727,73148720008358026915692682),(732,70729761325719340385222670),(733,1639371844329504812),(737,130307833036972),(759,4501528034769931788338),(761,67076719386686),(768,1094498969097773234),(771,1675403390463148084),(773,1040450275608510671),(779,1117027414004367540),(790,1908953),(801,1099006967040090284),(803,376377297995137155585450180632),(805,553991138517336086),(807,68917073721254765286408352),(808,1117015860943790113),(816,544992736026746945),(817,14351864145614343323654),(818,806178421851078678),(819,282280554021248159845097685010),(820,14315123789751604543522),(821,15089887040847405711394),(823,14499591230488700059682),(824,14794739135668052885538),(825,3187043),(826,3187015),(827,122607291908235),(829,9150657044280013168838),(830,3186995),(832,1026919683033759912),(833,2028466291749516060052333485178886),(834,14647165200672710262850),(835,3318087),(836,316941969865882273801390252057),(837,83017289097266),(838,14942313105852063088706),(839,130307833077937),(843,80273610948638),(844,1035908187906162790),(845,136905507037415),(846,4243215057748501389391),(848,129204361674894),(850,1089951383434608754),(853,289712427268365160154757873716),(855,80273610948720),(856,702641815480746012),(857,1116972981198831736),(861,15705358563),(870,810742502202146832),(878,67077793128495),(896,1053922586415644778),(897,8117544761522809675916),(904,123158188490785),(910,67078330261566),(911,16040878255),(912,5312941542246589906958),(927,869295341987176495),(928,4243161012903637934105),(930,819735405792378934),(932,864771402066083904),(933,995384038737985674),(934,1089999767046414422),(935,927821796849270862),(936,963869287847886934),(938,80273610948698),(939,1008886590141939808),(940,73451025250220386123374764),(942,71939646596776408078729384),(944,8929237564199409770610),(946,68917073721256414755258518),(948,4722803380417313628177),(949,396364600662482975),(951,765646025204744214),(958,74055672631994578025996458),(959,16376479921),(1000,12215238719),(1007,78620383592518),(1043,75264598465114509329948816),(1061,8264925050529462878257),(1062,9187550532427432255689),(1063,69520872399639042279432326),(1064,508960089509019718),(1065,1026942225639678146),(1066,8781650092016033931406),(1067,3948067152569081397327),(1068,2287612463763440263185),(1069,576496489585704977),(1070,463924642386993199),(1071,4501523518525920698394),(1072,9150621011629736509529),(1073,1117015863091658841),(1074,4722875425365826994193),(1075,1094503917638443206),(1076,8412692696941886718105),(1077,1117025762656280731),(1078,105565331505215),(1079,4722803380417380745247),(1080,1035907085978312785),(1081,79171347423262),(1082,100617260703894),(1083,35737819299878),(1084,124805777784935),(1085,130857723322563),(1086,74962182506742967994745030),(1087,8781623074816718921863),(1088,589328375662890811123247399054),(1089,8412670175645416308881),(1090,3800308532600855978026),(1091,1099011914909532372),(1092,16308953258),(1093,4722875425365827117088),(1094,85769423954013),(1095,864774697848676383),(1096,481935193277063182),(1097,12886392895),(1098,68916963040788673358667911),(1099,116561924391024),(1100,134705946468527),(1101,1094481374092542086),(1102,932354531118497878),(1103,4169256928722152669222),(1104,1035953816967520344),(1105,1062978716488294539),(1106,16375980203),(1107,2028478670243140771177216585777168),(1108,1044962122311065775),(1109,136905506832562),(1110,74962366992199753001402566),(1111,963850593868234838),(1112,534854175943384603354314457224),(1113,86322065752154),(1114,779210707002671252),(1115,8412728726288862822560),(1116,8590934078),(1117,8412728721340187803801),(1118,999917878961627271),(1119,1026944424931295426),(1120,136905506832565),(1121,120959232483488),(1122,1013397887356977230),(1123,136355079889064),(1124,14899863727),(1125,1076465869292830766),(1126,8412728724089973891266),(1127,8301989711202151415872),(1128,1876188),(1129,963870386218524806),(1130,106114617548960),(1131,9150593984536427307062),(1132,14315123807345938333762),(1133,12953419929),(1134,229),(1135,8781523978030515855494),(1136,133055739748507),(1137,15973753047),(1138,133606032556210),(1139,16309330098),(1140,1458315),(1141,4722911480553877020759),(1142,1058446529558601897),(1143,122060220686486),(1144,1071963375754666154),(1145,4523452765904221373950858573209664),(1146,136905506963634),(1147,1094504467595583658),(1148,15503990991),(1149,436892599530430478),(1150,136905507012824),(1151,16644571265),(1152,15033442334),(1153,16644833409),(1154,74960522079070261150417040),(1155,14361845782),(1156,70729761370772379223457818),(1157,1013431422596300938),(1158,113261375111214),(1159,1044962120432017583),(1160,1040432130981970062),(1161,12886327359),(1162,130857387450534),(1163,70727916245988002899394586),(1164,576496489652813855),(1165,64685131804301781553561614),(1166,8412526041213537943615),(1167,121508115734677),(1168,8781474434036232544391),(1169,1094501718413795543),(1170,216198623187427342),(1171,1089989321216409735),(1172,12282405034),(1173,517963990832963654),(1174,9150404799260976144438),(1175,391847256132993049),(1176,8523395675534191083655),(1177,576527280542244889),(1178,73450951463264434129584322),(1179,136352328237229),(1180,1035927975893524519),(1181,576527280542326809),(1182,1392691),(1183,417835),(1184,7969930299079226892424),(1185,7121163822480281124878),(1186,4722875449006535073809),(1187,8412539550912774209686),(1188,1482906),(1189,8929282592500579123370),(1190,16617134987543404260205553924482146314),(1191,100616723685523),(1192,8191291231260732743815),(1193,98410451886102),(1194,71939609680754861305946134),(1195,589312355477089803850874339360),(1196,463904850170994710),(1197,591793373674505556003095977998),(1198,1071985919098216587),(1199,70730720759141332610760839),(1200,15839494261),(1201,1802357),(1202,512565815771121345115649622159),(1203,963853890657984601),(1204,1117027414004408500),(1205,698125018559299658),(1206,279253416822431769),(1207,564567761230167837053526679699),(1208,133049564938337),(1209,1802349),(1210,15704481904),(1211,1117027414004564148),(1212,98967590600816),(1213,391847256133091353),(1214,574468862844139809462886654016),(1215,927784408554266656),(1216,963866537726500998),(1217,105562780344367),(1218,1053955571092799518),(1219,134698765328488),(1220,123155504037921),(1221,122408203798455938494070850),(1222,1008919579114192929),(1223,8191327264457946112150),(1224,1013428127551529110),(1225,1053965470992777249),(1226,576527280542457959),(1227,999917328870465671),(1228,68916963067816319242567830),(1229,914297800740266010),(1230,8191327264458147061907),(1231,999917328870744214),(1232,9039931536143424225474),(1233,8412728726839155589314),(1234,66528238903321),(1235,9187505493132019597506),(1236,136352328163480),(1237,589330792407513660247492878400),(1238,136351724183706),(1239,105559626563617),(1240,604182143869956952793043959871),(1241,797207510372909136),(1242,1067477914444718154),(1243,8486326530506415587462),(1244,72241619729702993593491616),(1245,869294245563072656),(1246,16376553667),(1247,9150454355355659141272),(1248,396364600662482969),(1249,133602945056918),(1250,1013431976446238880),(1251,4722911480553876881456),(1252,4169243409676329164814),(1253,133602945089690),(1254,4722875449006467964945),(1255,3800421136337515962385),(1256,1013431976714641568),(1257,8265006119719660691487),(1258,136905507045596),(1259,977398780709625990),(1260,109407313256470),(1261,1058470170803429546),(1262,463901001544753174),(1263,136905573990569),(1264,1008906376451637281),(1265,463918595878543382),(1266,133605831098551),(1267,8302034753246612430993),(1268,2028466290842674116885172300431366),(1269,1099011915513651410),(1270,9187491980683735875734),(1271,128654807253164),(1272,8302034751048126152861),(1273,819689220397580310),(1274,1062916040097063000),(1275,6420115526370372075552),(1276,569519521387291332208130965651),(1277,8412728726838417309849),(1278,3948017612972643049501),(1279,16443154602),(1280,1917109),(1281,4464630029828476837910),(1282,4722911480553877020697),(1283,3800466176182080233497),(1284,1117015867252408409),(1285,1040449725517127830),(1286,8781650092566124912779),(1287,1071985919098740941),(1288,134156727894199),(1289,508966138500882511),(1290,1071985919098437771),(1291,1035945574254034994),(1292,1058470168991228043),(1293,136904634466517),(1294,15772401871),(1295,136355213926573),(1296,74961887246201611891367966),(1297,1053940181219262635),(1298,16712098012),(1299,67103352950434546278785162),(1300,819738700904022040),(1302,107208222629938),(1303,927794855726546974),(1304,75264413948116581597175980),(1305,1053966022762569885),(1306,819704613560377369),(1307,15772385453),(1308,100067235586094),(1309,134156727763127),(1310,1067482319538241690),(1311,544997684231815238),(1312,30239925461017),(1313,1998941),(1314,8412728721340188074137),(1315,9150675058678522634447),(1316,85772108308513),(1317,8966176072399915933830),(1318,71938244396500788295458962),(1319,129207784300700),(1320,1022384193407967314),(1321,97867005051018),(1322,75264044999740253590274208),(1323,999917878962176135),(1324,15772475614),(1325,14161428627),(1326,122060287959235),(1327,1067476821644869837),(1328,120954534436952),(1329,16376553619),(1330,517963990765715478),(1331,4169450602749730758703),(1332,85767947296801),(1333,133602676686911),(1334,396364600662286361),(1335,15772000410),(1336,1013423729169260689),(1337,508950193568473105),(1338,864749957629435968),(1339,4501523527323087593546),(1340,8375614539217297850503),(1341,127008761438377),(1342,1121527164602957993),(1343,30239925461014),(1344,589329584920792352575284904130),(1345,1094503917571096749),(1346,16712098028),(1347,105561371598912),(1348,9187491980683735875782),(1349,1094498968628002994),(1350,972895730905047175),(1351,1089993170044461257),(1352,544999334170386520),(1353,8191327264458147283096),(1354,360331405596811281),(1355,69521130654007139636731918),(1356,436896997308571670),(1357,134156258123989),(1358,133606502310101),(1359,702640708787593232),(1360,4722803380417381130272),(1361,133605831123122),(1362,34760196396652087761952794),(1363,544997684231807001),(1364,4464621008333423632416),(1365,47832447205407),(1366,16309256405),(1367,71939720343210412343918790),(1368,15503966415),(1369,16309297365),(1370,8966144564246632530114),(1371,128655075270710),(1372,106114416058422),(1373,1026942225639629000),(1374,136355079921832),(1375,1013431975707648145),(1376,1053937981860438159),(1377,134156190974157),(1378,869295345074798638),(1379,963849490866233359),(1380,1103452285570834457),(1381,8929264585249633525961),(1382,580990743364321294),(1383,16308953242),(1384,66528037625944),(1385,1121529361075716266),(1386,1067423488015138896),(1387,8117508750867732578449),(1388,806211411294183506),(1389,1103487474037227672),(1390,544983389170819097),(1391,1103448986633388114),(1392,16711909557),(1393,14765695187),(1394,14462706746241732370438),(1395,4538407984628731600928),(1396,128657693171867),(1397,481935193277063238),(1398,873798944769130630),(1399,15772426447),(1400,16711909589),(1401,7121267468502153134224),(1402,999917328870269063),(1403,770149624362426382),(1404,9150657044280147460291),(1405,1026942224498704541),(1406,8929224049554385174726),(1407,16443154586),(1408,864790096045736000),(1409,11946655890),(1410,16309256373),(1411,133053122248874),(1412,3800421136337515831313),(1413,133605831139541),(1414,133605830860978),(1415,14765662413),(1416,1103448436743397464),(1417,1071983720075436198),(1418,1121529361075716271),(1419,16309305525),(1420,8929300622294264496308),(1421,1090000867967975594),(1422,1013428126947156118),(1424,8966185097194175643860),(1425,11409793163),(1426,15771869323),(1427,1071952930192629899),(1428,589330491504476598005464105154),(1429,725149913113411632),(1430,508942495712141344),(1431,14765629613),(1432,8929237560353267286214),(1433,9150643507089294696598),(1434,129204563075226),(1435,133606434857133),(1436,16376488109),(1437,9187343340451931586704),(1438,9187505490382368080066),(1439,1040455223409623086),(1440,5030636814508507052026161404248214),(1441,1998957),(1442,1089989871509561545),(1443,8781650092566125043851),(1444,106113610752145),(1445,112736502093620529255030818),(1446,1094503917571096746),(1447,105563317608481),(1448,71939498950755776856178823),(1449,2914864813214439653407),(1450,8412728729037172129949),(1451,1639371844329545772),(1452,106114483224721),(1453,133605831155925),(1454,8781442908838773792903),(1455,15772016794),(1456,1094503917571219669),(1457,8781695141208057569449),(1458,589330189051575192122328989834),(1459,16308936874),(1460,75264561459018776893055062),(1461,16308715667),(1462,616563056268761617958406570119),(1463,8966144558197707735208),(1464,136905506963637),(1465,1040428282691272873),(1466,1392787),(1467,481935743771074586),(1468,123158188392481),(1469,684608721850195991),(1470,7933036814230610911367),(1471,1103514961828012178),(1472,75264192533105464797053010),(1473,4722875446807511965713),(1474,105563586494497),(1475,8966153548354129412230),(1476,8486470648443270488198),(1477,69521425950599287017750662),(1478,39549157744366023161490262293113553030),(1479,71939609680754869359984774),(1480,1053928081825734689),(1481,83569393803297),(1482,589329282504820461436558229638),(1483,61579161247777),(1484,97318457409680),(1485,8781690629910171271334),(1486,1040455773166624934),(1487,360331405596942367),(1488,69521130221648381739393046),(1489,69823878766432928203858114),(1490,134155452711068),(1491,941322697374924832),(1492,589318098059218428475059191840),(1493,1089933788496535585),(1494,1071983720074961031),(1495,508942495175229454),(1496,3246865665347264126984),(1497,8486511180284925698087),(1498,69823878811473872481214658),(1499,68917073743778261719720130),(1500,869295345477451806),(1501,117657945956491),(1502,136905507037410),(1503,1071985919098724522),(1504,508963937799643153),(1505,508950193300037649),(1506,1040450275608486038),(1507,113259361722383),(1508,932341341542989959),(1509,4722875446807444717585),(1510,508960090113040416),(1511,67077793390654),(1512,396364601467789343),(1513,517963990832963606),(1514,7600923311624432263215),(1515,927847080649941007),(1516,4722803382616336883729),(1517,8929021365024385925136),(1518,1089970077414260850),(1519,71939498851661743459262606),(1520,73147133340642768407642226),(1521,564559297937638673671957897362),(1522,16309330134),(1523,98967590600734),(1524,1089977224239718514),(1525,71939498793112749145948328),(1526,1071963375754666157),(1527,819754099772031039),(1528,1058472918978519209),(1529,136355684114605),(1530,136355684122804),(1531,9150409318259672588458),(1532,136352328212647),(1533,1035941169831927838),(1535,7084360468456138932288),(1536,8523328107792261324935),(1537,963875881091752000),(1538,8966189605742276296870),(1539,8486466149785069477952),(1540,8966189605742343676070),(1541,1071953480082866345),(1542,130853629149353),(1543,121510397894802),(1544,9003105604190109843602),(1545,1117025760575856811),(1546,65289410570967669760229511),(1547,134152164049067),(1548,16376479916),(1549,16376479915),(1550,130307833036971),(1551,130857656139949),(1552,1071985919098478765),(1553,1482922),(1554,96218677321870),(1555,113259362132049),(1556,8929093414374704554098),(1557,7084094716490738565145),(1558,564568668182714892617346424977),(1559,1116976276981891161),(1560,15503966383),(1561,8302034744997255028884),(1562,133051108515864),(1563,75264635255001721230229656),(1564,310374242490502703344517289643383903584392),(1565,1058470171071864970),(1566,1089998668676251814),(1567,129207851794603),(1568,11611119755),(1569,1008906383766847551),(1570,8966171588593846730898),(1571,100067235987519),(1572,963870387493060671),(1573,136905506562221),(1574,2028466291749516073564784185065478),(1575,12215124031),(1576,133606165790750),(1577,819735405792378943),(1578,1071985919098699951),(1579,123157516910655),(1580,12214730815),(1581,136904432869548),(1582,130857655722153),(1583,8633954479007049834522),(1584,1076490618572988554),(1585,67103352950441142543122578),(1586,1071953480082710663),(1587,1062974870412394690),(1588,4464621031976145002543),(1589,65289410570967669760229521),(1590,16241352734),(1591,436884902143983648),(1592,16712040629),(1593,1089933788496273433),(1594,136355079987368),(1595,1094503917571219657),(1596,1071985919098699915),(1597,74959009283906837427200087),(1598,1117015867252736089),(1599,1013431975908999325),(1600,128108541386920),(1601,15772401839),(1602,117112015798416),(1603,810742502202212376),(1604,8929007825088446079041),(1605,1071953480082833547),(1606,941344690761965702),(1607,136902151077918),(1608,129208119345182),(1609,4722875449006535221265),(1610,128655075131455),(1611,12147966099),(1612,963875885588070463),(1613,896308694488260742),(1614,4722803382067185049629),(1615,918845935957803149),(1616,4624946529753759811187359830524064),(1617,564568668182809485254904529056),(1618,1008925627905581208),(1619,1482927),(1620,576519582283063358),(1621,4501415429385480650778),(1622,576496490122706976),(1623,8929287092249566265450),(1624,463919145969901590),(1625,62126769430560),(1626,130302598029450),(1627,15704481822),(1628,71939498851663392592461944),(1629,114912791191690),(1630,122058744193152),(1631,71032620078056829302931594),(1632,130857656164558),(1633,4564091871487704361947860422541448),(1634,133605830647955),(1636,9150657044280012767398),(1637,100060994592831),(1638,963853893275631759),(1639,8301904116418469838986),(1640,1099011914909589718),(1641,14430101679),(1642,8265069165717538734161),(1644,1053941280395296874),(1645,15101190319),(1646,8928634007625864036374),(1647,9150675058121249792105),(1648,1116991675178483832),(1649,124806650757288),(1650,69822771817652971488878680),(1651,1071963375754666123),(1652,544999333096316953),(1653,74962440810696296556298390),(1654,4501492001574866247722),(1655,85772310077578),(1656,819740354534367366),(1657,70729835225346106966786186),(1658,123710024040511),(1659,12282314919),(1660,4722659249834464370713),(1661,1026921331629965451),(1662,69823804983961882461659287),(1663,15906259117),(1664,134698295296063),(1665,554004880936001568),(1666,824255500577489038),(1667,6752301060730790305931),(1668,10470252679),(1669,1458219),(1670,1026921332368310440),(1671,1026919682631073959),(1672,8929151952371149840465),(1673,129207514939438),(1674,12214550591),(1675,13624492188),(1676,1089993163869667393),(1677,1089971177462759487),(1678,126456051843135),(1679,129205636825263),(1680,1026919682631073948),(1681,1058446529491222663),(1682,810742502202245148),(1683,1058442130840756359),(1684,68915524032606492477980817),(1685,8412584592956965920913),(1686,11745468563),(1687,1026919682631098536),(1688,106114483200145),(1690,927840490828922958),(1691,355825057190502431),(1692,216198623187427345),(1693,927820693310414895),(1694,963870386016215063),(1695,468430990793433135),(1696,1094503367748001970),(1697,589330490249868271223199744032),(1698,1008905284121591904),(1699,517972787999858758),(1700,564568668108990981562980049041),(1701,133056611483710),(1702,601710797337104825738243391622),(1703,576514084792107040),(1704,279803768687320857308079317017),(1705,8486326528855872987259),(1706,9150620988537844391975),(1707,508932599234945041),(1708,47832447107103),(1709,481939042305957930),(1710,3800421126440300699673),(1711,508942496181903392),(1712,7932973744041330139274),(1713,67703387966041202870181902),(1714,8265069139324829949967),(1715,355810761995763743),(1716,40213690684428748982003248504066277407),(1717,878307482668359705),(1718,532543),(1719,516143),(1720,16711983320),(1721,123158187950113),(1722,576527827814826015),(1723,105564995961004),(1724,68916963040788673559994503),(1725,8302030247994227081244),(1726,123708011569297),(1727,1071962826468614317),(1728,73450656202742872726093966),(1729,463901001410535438),(1730,1121509568456892494),(1731,67103352950441142543343768),(1732,1076485117055426698),(1734,8781442908838773768327),(1735,69520318925241091321495615),(1736,1071985916951003311),(1737,601710798849949524909106815110),(1738,8486466160789045043374),(1739,963856642323038294),(1740,1013428677307007121),(1741,564568668182813981154997411985),(1742,130304208945320),(1743,8191318186330660544543),(1744,4501492001575336108111),(1745,1094498968627724434),(1746,1035927981732978822),(1747,7896075757243361075286),(1749,7084094716490134585407),(1750,68917073730263064254103705),(1751,7896075756693806645334),(1752,7121240444704224657556),(1753,1008927826727501980),(1754,117656401920065),(1755,508942496181911584),(1758,66528239034471),(1759,134698295500903),(1760,70728875710867016419557407),(1761,125904550895649),(1762,616563056637872157411526312093),(1763,2914864812664348262431),(1764,963823652343128097),(1765,15839535261),(1766,70730425516595134570651674),(1767,117656402206806),(1769,1071985917487882413),(1770,1933493),(1771,16242262139),(1772,13724954118120314568756),(1773,136904902615212),(1774,66528238903384),(1775,4624946529753612201201024460103825),(1776,616563056637872164009267445920),(1777,8412728729037776109713),(1778,963817603619627037),(1780,11745337483),(1781,15906218138),(1783,977328953398583327),(1785,3800470679781707800623),(1788,98412129607711),(1789,1071952929924194439),(1790,247725470450499606),(1791,99517682008208),(1793,66498483964537087903039633),(1794,121507981566109),(1795,1071952930192629902),(1796,544971292731113504),(1797,8781474434036165386382),(1798,4722875425363813720081),(1800,100061598638130),(1801,1121529913046384852),(1802,1089933786348920879),(1803,522480784801194034),(1804,8412526040113757782171),(1806,1121523315976691881),(1808,4169446095851568226321),(1809,12885958753),(1810,576527827814703135),(1811,15033958529),(1812,7084207325725359611937),(1814,1026921331898392726),(1815,1053965466362183771),(1817,801674821754019854),(1818,644048834728902694),(1819,73148645982665661381722284),(1820,105561371533376),(1821,136905507037357),(1822,1094498968627765394),(1823,770177663049785358),(1824,128656685883470),(1828,130307900293291),(1829,8302034751047320739985),(1830,4464634545523806445655),(1832,85772310036623),(1833,85769423413275),(1834,569517707998579937309006938246),(1835,5313238789718943326240),(1836,3948040130970779901981),(1837,129207784693933),(1838,11409784970),(1839,1053912686851022910),(1840,133605831131314),(1841,73450656274817509529845928),(1842,4538426008922107510824),(1844,70376865177688),(1845,963870381855465495),(1846,702640713217318928),(1847,130857454854339),(1848,9150454355904878149752),(1849,4929214862968606165671941969109056),(1851,4169401045560502640672),(1852,128658296496230),(1854,3800425643785433899033),(1855,16376479925),(1856,136355146326136),(1857,544997684231807063),(1859,16309371061),(1860,1094475325906215047),(1861,579410346393877243642778345498),(1862,63775559747519158736379929),(1866,1067478468093370536),(1867,125356406571176),(1869,133054732394574),(1870,8560262142083443261511),(1871,74962330040158762239950998),(1873,106115154477228),(1874,1053939631262097546),(1875,1044962122311262374),(1876,8191286724913870004366),(1880,83572548124705),(1881,8302034751047320412305),(1882,564568668182777957857818312857),(1884,65289927079803932852248712),(1885,118209782268051),(1886,4169428079254035374094),(1887,8634040080387332194393),(1889,8264843959342521901081),(1890,1035907085977919535),(1891,589326561757607513619772596395),(1893,896278453555552273),(1894,1035933474257379361),(1895,1035942827086372998),(1897,8966153571994233585811),(1898,14765433011),(1899,8486466157489234174016),(1901,8634004018602950508570),(1902,58035080944080237218766879),(1903,35737282281502),(1904,8781677098768578953358),(1905,1053941830285361290),(1907,49482385711136),(1911,41377150573763142554305088483531178176),(1912,136353267327054),(1913,136355146375274),(1914,16644055130),(1916,16644055070),(1918,136354877939814),(1919,9150233649832362909775),(1920,8412728729038313152706),(1922,7600923328665788735530),(1924,475412500584538248063121621023),(1925,58033752485730621946593311),(1926,69519949747130600958320682),(1927,8486322008206566809616),(1928,1094500065522024602),(1929,1094481373824262278),(1931,1094501717473943687),(1932,1094481374361133190),(1935,124805107114118),(1936,1040455773166362759),(1938,67707446821768796333260847),(1939,124806516416646),(1941,1026919682362548363),(1947,1035927977369919527),(1949,579413972580698003049355411487),(1950,316949828990590968460755664914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c0158ce51b1d 0x26c43a481dd057e 0x1efc3dc848f072e 0xaa44a48211041e) (w 0x19241438c23058a 0x1eb467a88931226 0x1b8c11e87af0a12 0x248408949b1897e)) (q (w 0x19dc15b84949243 0xbd4211896a892b 0x1d240ee89c30f7a 0x194c326892111e6) (w 0x1ebc28487ad19ea 0x12545ff84bf047a 0x34b448988931362 0x125648989b11602))) (q (q (w 0x3d4479c48f08b5 0x1b8c4be87bf1243 0x1c9425f81ff059e 0x8f428487ad19ea) (w 0x8f64498913092a 0xf2a24acb651d51 0x8f432a496b87e6 0x26c653a83c892fb)) (q (w 0x28ae44987b519f5 0x3434125826d1e15 0x28ac02d82f1057a 0x83c44987250f6a) (w 0x108c0ad42bd9226 0x29d62e685789457 0x25f2515ca2b0f59 0xafc1788913048a)))) (q (q (q (w 0x256c32a4b1f9126 0x1ee24adc23d1226 0x1eac211815b1876 0x1eac4ad86c082b7) (w 0x363c03d80990122 0x1ea40d582b71226 0x2c7c6188893051e 0x1efa4adc913047a)) (q (w 0x306c6124b659b56 0x256c3d68ceb05d6 0x12fc14382b70d42 0x2c7c1488913047a) (w 0x3b2c0254bfd9126 0x1eec004826d0d82 0x2ff446582cf16da 0x6ac6b787251dc2))) (q (q (w 0xa1c15b828f0f52 0x244c449823d163e 0x12e4ad87ad0f6a 0x12843d884990f75) (w 0x2d9423e84bf0dc6 0x22f4048847d0d82 0x1edc4ad87ad0096 0x2c7c14781ab1862)) (q (w 0x8f444989130f52 0x1ebc2208a2a8097 0x224c3da8b410f6e 0x1eac0068005047a) (w 0x12fc0258913012e 0x151450c44998f7a 0x1ed424c8b410f72 0x224c489804b097e))))) (q (q (q (q (w 0x12641678cfa8933 0x224c489820f1396 0x1266025805b0f6a 0x12644498cf704a5) (w 0x256e489804b041e 0xadc2208d8f0f59 0x34002823d0522 0x83c44984991222)) (q (w 0xbc448985cf0096 0x244c025820f12b6 0xbe402d87488097 0x224c02582b9129e) (w 0x114c6668d8e847b 0x224c02582bb097e 0x1106489897d0b9a 0x83c15e823d1849))) (q (q (w 0x8f608787490f5e 0x279406784410f5a 0x232c38f88930096 0x25f42e487b91ade) (w 0x3aec11e42bd9226 0x232c449804b0576 0x25f42e487b91ade 0x56c3d7423d9226)) (q (w 0x1ef411e87ad1776 0x173438f87b7057a 0x12fc025897d0b9e 0x12f452f404b9226) (w 0x8f61fd87b082b7 0xf841ed85c715d1 0x293a1fdc52d057b 0x11062858c3b1bd2)))) (q (q (q (w 0x194c1a0856f180d 0x14e453e8ed68933 0x194c32285eb08ba 0x108c4ef86050a16) (w 0x389c3d785090f5a 0x3d44ef86090f7a 0x389c39285090f5a 0x14e42ca87b8897b)) (q (w 0x221c4f58c4d0b6e 0xd2c1a189d50c12 0x116c20e87bd1dae 0x1ecc322845917a6) (w 0x1ebc28487ad0e8e 0x12ac713850b0f56 0x3d425e847d0a3a 0x389c28487ad0e4a))) (q (q (w 0x12f416f86e2897b 0x1edc76b8d46897b 0x12f625e88fe9127 0x2cf43de85831125) (w 0x16fc2e08a250f72 0x1ed42858ae11602 0x12f471385090f52 0x3c22449c8ff0af6)) (q (w 0x16fc11587b9017a 0x112c26648cb8452 0x112e22282b3039a 0x2c0416b82c50f16) (w 0xe2c09a87b71196 0x147c383836f0b06 0x134c27588bf0a42 0x1ed432486451126)))))) (q (q (q (q (q (w 0x1c943a387b30f52 0x1eac3d785090f5a 0x1eec25e8e270a16 0x9fc2ae489391fe) (w 0x2a143de8545022a 0x139c2c187b71dae 0x1ea43da8653117e 0x15ec713850b0a12)) (q (w 0x224c31f88ff1126 0x224e3228b8084ff 0x14744d3862b1585 0x1ed42f185471126) (w 0x1eac24c85390f52 0x389c284850b04fe 0x1ef443389088933 0xd0413f86450932))) (q (q (w 0x389c284850b1dae 0xadc25a82e08933 0x18242ff862f0542 0x126420e84230f7a) (w 0x194c1a08ed70aee 0x1ebc28487ad0a16 0x126613f84bd1c4e 0x14243d6847d08b5)) (q (w 0x29943de48939c4e 0x1264449862f0c12 0x389c3d785090f5a 0xb443c5427f84fe) (w 0x126607a80ff0dc6 0x14243d6872504fe 0x3a5213fc8ff1c4e 0x18fc31e82f515fe)))) (q (q (q (w 0x4c409a870709d6 0x1c943d784bd04fe 0x211213fce270f6a 0x20544028a250bde) (w 0x19146ce828311fe 0x181413f865f0a12 0x389c275863f0c7a 0x19145288a7c897b)) (q (w 0x278c41c45ef8ca6 0xb3c3d080ff0bde 0x289442284230bdf 0x23fc40a87f5100a) (w 0x18f430284bd0e72 0x9fc32f850b0a12 0x117225ece2709d6 0x1854423489381ea))) (q (q (w 0x389c27584bd0c7a 0x12f613f865f0cb6 0x1e82465c39709a1 0x191416b82c50896) (w 0x201441687630c92 0x16fc5bb883e8897 0x160c41c844b12f2 0x22fc4ef862f06de)) (q (w 0x1424269851d0c6e 0x1fd43ee882f102a 0x232c41f444b8a16 0x108c2f789790b7e) (w 0x181430a8609108a 0x1ce4322844b0c7a 0x201428587f5102a 0x28dc41f444b8a12))))) (q (q (q (q (w 0x1344266839709a6 0x16b441f45ef8c8a 0x17ac1c783970a72 0x2114211864509a2) (w 0x112c31d86050c12 0x20543fa88050897 0x12f439c8e5311fe 0x389c28585090ca6)) (q (w 0x29b213fc27f0cbe 0xec41d044bd9dae 0x3c0048b8c89a3 0x1abc32f87489197) (w 0x21fc1f083d900be 0x9fc2388479019e 0x171c7778afc90ff 0x35c4466852f10fe))) (q (q (w 0x389c13f8a5d11fe 0x389c466852f06ba 0x9fc52e88ff1ae2 0xb840de864290ff) (w 0x10a44ef854719fa 0x22dc30981250c16 0xcf413f8a5d1c4e 0x287447f8a1b178a)) (q (w 0x389a321c87f04fe 0x190e47f86430942 0x210c4248a771079 0x283409e487f8c8a) (w 0x3b1c10b491196ea 0x244e1108b470746 0x389c467865f112d 0xcc42718b3c919f)))) (q (q (q (w 0x102420288cf067a 0xcc647f83c31c4e 0xcf6422865f0f79 0x197c40284231029) (w 0x181460d494f9806 0x1edc4adc53b0bd6 0x20e24bec6450f72 0x25f432f883f12b6)) (q (w 0xcf24adc645129e 0x138c35d895b1c26 0x23fc1988e270a5e 0x2aba4adc27f0c86) (w 0x172c6b8839d176a 0x389c29784e712b6 0x2bbc47f827f0662 0x308c583495b9c4e))) (q (q (w 0x25e432f8b0092fb 0x13ac59d85349397 0x9fc47f8e270a5e 0x300c455833c93c7) (w 0x2aac14184cd083a 0x278c3c58725026a 0x19143d687af0e0e 0x13ac26988ff0c86)) (q (w 0x278e713827f0a5e 0x1334506c13105e9 0x221c19e894f1433 0x138c26986430c8a) (w 0x1aec32f8e27102a 0x23fc3178583143a 0x278c32f889712b6 0x9fc29784e309ce))))))) (q (q (q (q (q (q (w 0x394c266495b9c4e 0xcf44a788150e72 0x278c32f895b0c12 0x191429784d309d6) (w 0x389c47f864304fe 0x108c559833c92b7 0x23e450d49e39c4e 0x256c2048405119e)) (q (w 0x233e47f83c31c4e 0x256e47f84b11c4d 0x1ea419f4a1b919e 0x28ae44b865f0f6a) (w 0x2b7c71384e70c79 0x384c19e84230a76 0xdac3db87b90d76 0x28ac197833b0c8a))) (q (q (w 0x190c3d68a1b0956 0x233c713865f0f5e 0x293e71388f911fe 0x384c19e87410e71) (w 0x1be447c836b0d76 0xcbc5278805102a 0x12ac25a8a2b0676 0x11f432188ff1c4e)) (q (w 0x1c1a1b5ca1b119e 0x2052467c7190cbe 0x1c9250dc7af0cbe 0x1b8a527c7390cbe) (w 0x1eb2528c6f90cbe 0x1d0419e4a659b6a 0xf641d98a1b13aa 0x29445328a6d0682)))) (q (q (q (w 0x11f425089a7149e 0xdac29981950a5e 0x23fc13f85cb073a 0x108c19e439d91a2) (w 0x11645328a1b1c26 0x299410c80f50d76 0x12ac5158a4f14a2 0xe7447f84a10962)) (q (w 0x14bc299847d032a 0xe76713836b04fe 0x18244608a3b186d 0x133420e894f067a) (w 0x286c47f84d30c8a 0x293c09a86430767 0x233c50d895b1d66 0x138c27384eb1456))) (q (q (w 0xdac13f839d1c4e 0x3dc3c543318662 0x26d4709436b8dc6 0x197c41c439d93aa) (w 0x3d452746438f6e 0x128453284b514a2 0x108c22c8e2711fe 0x23fc2508a6508fa)) (q (w 0xe7419e49b59c4e 0x139c2508645136a 0x256c47f84ab1456 0x11621cec3971c4e) (w 0x159435d49b581ea 0xe761ce8a1a94ef 0xcc43d5865f0fe9 0x1a7452c86429587))))) (q (q (q (q (w 0x16f44ea833d1436 0x11f413f865f107e 0x28ac27384a114ca 0x389c4ad88ff0956) (w 0x293a34ecac3073a 0x275419e87af0e82 0xe7434e87b90b7a 0x294451584e71586)) (q (w 0x128425a84ab14ca 0x11f471388ff12b6 0x13ac0c78530873b 0x160c25e8a508957) (w 0x114c47f83311d66 0x12f613f839d1c4e 0x182425e88bf0c79 0xe745e9833d11fa))) (q (q (w 0x1ea43da8e2711fe 0x116462683c8897b 0x20454a834b0686 0x12f436083f30d3b) (w 0x12643dd87470f66 0x3acc1d9449991fe 0x114c3d487b5117e 0x389c25588cf026a)) (q (w 0x103a1d9c27f073a 0x23fc29784bd95e2 0x389c3da87a90766 0x272a1d9c27f073a) (w 0x1ee416f8a3705ae 0x23fc09f8e210336 0x14c41d986c10f76 0x256e713827f073a)))) (q (q (q (w 0x4dc34a84e10999 0xf241c889e90d0a 0x120c54a84550696 0x233c0c58a51091a) (w 0x9fc322853112b6 0x1ecc7138e23073a 0xfcc24c87a70e8e 0xecc36080810f76)) (q (w 0x2f0c22a84cc826f 0x134c27588cf026a 0x12641d986c1026e 0x4de3dd8e270c8a) (w 0x17242eb82370035 0x16cc08a83cb0406 0x13fc3dc838f0112 0x18bc31b8b77099e))) (q (q (w 0x15141a0837d026a 0x2b2c57e88cf067a 0x139c275802106de 0x191426988bf09c6) (w 0xe74198827f0c92 0x1ecc3d487b51c4e 0x4dc53287bb0e8e 0x12f4360437d91fe)) (q (w 0x1ed423883411786 0x4dc53287bb0f52 0xe741be852f11fe 0x66a1d9ce2704fe) (w 0x184c580840f05be 0x23fc51b863d0c2a 0x14c429787a90f6a 0x2424713827f073a)))))) (q (q (q (q (q (w 0xecc20e83310c8a 0xece1be813f026a 0x23f452c81ff1901 0xe5c1a087b915fa) (w 0x29943dd8a73152a 0x14bc1f288ff026e 0x63c360833113e2 0xdf429883b3119e)) (q (w 0x4de713827f073a 0x286a1bec0810791 0x11e209bca4f026e 0x17bc4e543b3824a) (w 0xd2c1a18c4d05be 0xd041e483b314ca 0x1b4c7298081152a 0x12b40c582d7149e))) (q (q (w 0x20b43b187dd11fe 0xf9409b865f105e 0x9fc1ce85310a5e 0x20fa1d9ca1b1c4e) (w 0x4dc32f839714b2 0x30c222ac27f1436 0x20c1e4448384fe 0x1154241801b091b)) (q (w 0x190c29783e50c92 0x4dc32f86d30692 0x12f4713827f073a 0x197c41787dd11fe) (w 0x9fc1ce852f026e 0x278c44944559c4e 0xe74297840f149e 0x344a241ce2704fe)))) (q (q (q (w 0x2bac1e5883f0106 0x115424186d30933 0x197c41787dd0c92 0xe7429783e5026e) (w 0x294450d8e2704fe 0x192424c43b38766 0x9fc713852f07ca 0x4dc32f8a1b073a)) (q (w 0x115609b865f0da6 0x20bc3ee84bd11fd 0x389c13f839d0a5e 0xd045128afc8907) (w 0x20142418c8508aa 0x197c47f83310766 0x9fc1ce852f026e 0x14e40f643b39c4e))) (q (q (w 0x27ac2fd869f0c86 0xcf4346834b0c12 0x253c20f8c4d0722 0x1334267883f083a) (w 0x29945278e5313fa 0x1d8c47f86190c8a 0xdbc269882d0fb6 0x197c41787dd117e)) (q (w 0x13ac4678a1b026e 0xf2a0f6ce270766 0xe4404486850806 0x66c05284cf09fe) (w 0x10742108999024a 0x1f6c3b18e230c8a 0xdbc27384d3105a 0x2bf41a0833d1436))))) (q (q (q (q (w 0x2a3c52a839d09c6 0x7b445f83310042 0x23fc3ee827f105e 0x4dc32f8a4f1ca6) (w 0x133471383b309d6 0x134c3228a4f1ca6 0x197c71384eb1436 0x1f1a044c3b3026e)) (q (w 0x184c54d412594ba 0x7b64fe86b0826f 0x134c29783e50791 0x2b0a13fc39716ee) (w 0x35b402540898112 0xcf631888b88663 0x6a1cec0891171 0xebc08a43b390da))) (q (q (w 0x5a465644038b5a 0xc440b4872a8843 0x25842f544558606 0x15ba241c7f70846) (w 0x17aa24cca8106f2 0x1fdc319842312c6 0x177c4618bd4897b 0x1fd42db83b90b86)) (q (w 0x12f42a0863f07ca 0x149c29c8ef10fd2 0x142c28487e70a3e 0x175e28f897289c3) (w 0x7140ef8d590f21 0x165c12a8203049a 0x39043f985d70bbe 0xf94778872b0fea)))) (q (q (q (w 0x194c28487e70a72 0x138628584e10eea 0x14e427085410979 0x142c28487e70fd2) (w 0x29ec2c744bd8a3e 0x194c25e84990706 0xe0e28587c30a12 0x15f41f28ef10bc1)) (q (w 0x1fe43fa83830fe2 0xc543d544998a16 0x1fdc29d8482897b 0x1fcc2ec8ab30b6e) (w 0x14243f387e91c82 0x15f428f83e51de2 0x1fe43fa83830fe2 0x142c3f787c3081e))) (q (q (w 0x120c56a84028907 0x15f41f28ef10ca6 0x1fe43fa83830fe2 0x9a425e44038a16) (w 0x126412a84030d8a 0x100e28587f50a4e 0xc52241c65318b9 0x2e0c3d544998a4e)) (q (w 0x15f41f28ef10932 0x1fe43fa83830fe2 0x3bc44d9850b0d8a 0x1fd43f8857d07ca) (w 0x12661c1850b0ff2 0x103c2ec85b71539 0x15f420185450932 0x1f0c1f283830fe2)))))))) (q (q (q (q (q (q (q (w 0x3bc43fc87f50fde 0x33d445c43838a16 0x12660cc83148807 0x84c1268879080d) (w 0x1eac13087750422 0x15f42018e410932 0x95428587f90ca6 0x1dd41088b728427)) (q (w 0x2c5c72d82611cc6 0x1fdc24c85410f56 0x1fbc2848e410c66 0x22e412a850b0fd2) (w 0x142c67a82130fe2 0xccc27580788427 0x275c02983670a6e 0x15dc05d80bd004e))) (q (q (w 0x194c0ff81f303fa 0xd9e28585090706 0x34d42ef85b71ba9 0x1eac5958367097b) (w 0x3bc43fa82130932 0x14da1b3c50b19ea 0x2f4020812d16aa 0x102c385412d80de)) (q (w 0x2cac1b389a9025a 0x1fbc3e184990f56 0xe0c109872b19ea 0x4b628587f51de2) (w 0x142c49a84e31641 0x1fc21b3c5410a12 0x1fda096c50b025a 0x372c38544e18ad2)))) (q (q (q (w 0x9d43d5831102c6 0x142c3958cf50452 0x4b40fb850b097a 0x142c3fa8ef10426) (w 0x29bc03184d0825b 0x12f63298dd3146e 0x1fd410989c70259 0x4b62858ef10ff2)) (q (w 0x1a4c342848113e9 0x13e42db83ab0802 0x1dd2109c7c10fda 0x12643d582611b22) (w 0x22e4720821304aa 0x194c28888bf06de 0x33d43fa87ef0f86 0x3bc428487f90fce))) (q (q (w 0x84e09680a50a16 0xd9c200ce411171 0x84c3f885690fee 0x3bc43f48cf50f86) (w 0x38b43c842138a16 0x3b407a80ff0dd2 0x28dc22d84f98fde 0xdcc1b884031c82)) (q (w 0x142c28487e70e56 0x150454887f08b2f 0x175e51d89e50c0a 0x17ae3fc8ac90dd1) (w 0x229c1d28d490c7a 0x1f0c288841f0b2e 0x1fa43f787c10fda 0x29428585090fce))))) (q (q (q (q (w 0x165e2478bd0874b 0x1ba40ca8def0a6d 0x1cac3f387910b2e 0x165e28585090ff2) (w 0x65471681290a6d 0x4a651b850b0fde 0x11620cac1391b45 0x165c09486e9091e)) (q (w 0x1f9c7208a3709f2 0x142c28487f90e56 0x4b410983a51172 0xe0c2858ef119ea) (w 0x4b643287aa8253 0x12f47204213832e 0x33d418a88db1172 0x584096850b0a42))) (q (q (w 0x1cac67a84eb0e16 0x1fd477881290d8a 0x4b628586e90a16 0x33d431f85bd0801) (w 0x142c3e187ef13f6 0x14da1d2c18b0a6e 0x18fc2de89fb0426 0x1c2c0b088b91c82)) (q (w 0x1f0c374812d074a 0x1cac67a87f50fde 0x4a436283831de2 0x37e42ff41298a16) (w 0x1fdc2eb87910bd6 0x22e420e84231c82 0x123c08d87e90a0a 0x33d43fa81290ff2)))) (q (q (q (w 0x3bc4284872b0fce 0xb2c1ce41298a16 0x1dfc2908314825b 0x34d43048b39144a) (w 0x142c04482db05aa 0x2f7c12842138252 0x167c4d343838ca6 0x1f0c720860911fa)) (q (w 0x100a1d2c50b0fde 0x84e09483a50426 0xc541d2c5210c7d 0x34d44be8221044a) (w 0x22416d82cb05aa 0x1fdc31988b90a16 0x142c3f48cf50426 0x2cbc69a42138252))) (q (q (w 0x160c2c288bf167a 0x4a428587ef0f86 0x98422a44018426 0x84404487ab121a) (w 0x34d43748c2305aa 0x18a43fa8b391b0a 0x84c0ff8cf50252 0x390420144558a16)) (q (w 0x1002201c50b08aa 0x4a4201808905aa 0x34d44528b068803 0x221c45c808905aa) (w 0x100435d858d066a 0x18a40ff850919ea 0x115472082130252 0x1154720812d0a16)))))) (q (q (q (q (q (w 0x4b62858cf50252 0x8ca109c4d30999 0xcc44e1808b04c2 0x33bc41f87831ce6) (w 0x3b6c5bb84cf08f6 0x14842758203040e 0x18fc54282f109a6 0x142c32988e919fe)) (q (w 0xa441798131025a 0x58c44542338d76 0x1c3c3bc83310f5e 0x13ac77a820708f6) (w 0x18fc54282f10a42 0xa4440a872f19fe 0x8cc6628da28803 0x142414882f30802))) (q (q (w 0x22419888b88467 0x100e5fa82cb0803 0x242c31f445599fe 0x1156119845489f3) (w 0xe741658ef51ae9 0x8a447887791ade 0x4b432982ed0806 0xe72201c72f0f96)) (q (w 0x1de416585059ade 0x100c4d682f5040e 0x230a201c4550466 0x21fa2c2c4eb0322) (w 0x22e432b8ef3072e 0x16dc16582b71992 0x16362a386530c7e 0x163223dc2cb08f5)))) (q (q (q (w 0x195c1e9458d9ade 0x1704096858d0f12 0x1494285858b008a 0x151c1658cc90a4e) (w 0x66428482b70ca6 0x148431f8deb1a12 0x116164858508f6 0x20141e9ce171089)) (q (w 0x18141418509008a 0x152423d85210c7a 0x18fc1148deb1a12 0x194c2c2847b0a42) (w 0x11620184550466 0x8ce19880891309 0x2c00881ed0fb1 0x6f4022840083db))) (q (q (w 0x386459a4403836e 0x11ec16382c1022e 0x348222ac8dd11aa 0x112292c8dd0582) (w 0x18fc29281bd0b7e 0xb1c32684550a42 0x11ec1608cbe88ab 0x11540c885851bd2)) (q (w 0x2c1a22ac50b058e 0x84419389ff0eb2 0x18f43298a370882 0x1104448879e8883) (w 0x332c68a85210102 0x35f422a8c4f0d7e 0x115667a82490612 0x35bc22a8ac50fa1))))) (q (q (q (q (w 0x1141658a1e8a4b 0x1f4429281bd036e 0x22e4022c64d08aa 0x724444879288ab) (w 0x149658d8b4d1002 0x149e04880370175 0xbd22a4cde50f59 0x163603580b900ba)) (q (w 0x1d422cbcdc90ff9 0x5745ac82c70582 0x1ffc3e38c2c8b83 0x175c5a9812c8baf) (w 0x57c3868c230406 0x1ddc12a8c4f0e5a 0xb4c375831504e6 0x1cb22e0c5c102ba))) (q (q (w 0x1bac2e087fd02d6 0x9dc18a45c185a6 0x5745ac85c10ea2 0x27ea2a4c5490b83) (w 0x54a2ebc51d1c06 0x33409745eb81c2 0x175c2f58b550082 0x5a437588af01c2)) (q (w 0x1ffc0ae85490e1a 0x1eb43968d9f0f8e 0x5740a745eb8b82 0x17be2a4870d00d6) (w 0x1d442c682711aed 0x17bc07380e5081e 0x1ffc3e385eb1882 0x1bac2a4870d02ba)))) (q (q (q (w 0x17043d6872d02d2 0x103c09585368b1b 0xbd41108d768bd7 0x57405a80bd0122) (w 0x39c207858d006e 0x1eb439681690dd6 0x1f1c2a4870d0b82 0x5346a445ef8ffe)) (q (w 0x39c20785ef00e2 0x152438687ff0f8e 0x1eb439681690dd6 0x147c0a945ef8b82) (w 0x8c3a881f70176 0x22d42eb812f1292 0x1bac2c680370bde 0x1f1c3968d9f02d2))) (q (q (w 0x17043d6815d0ffe 0x13f22c6c5490e1a 0x16dc10185250aee 0x8dc11c83c90af6) (w 0x98404585e10bbe 0x6c0588c6489fb 0x4bc014802b09fa 0x5741f285231976)) (q (w 0xcc409d8089100a 0x142c09686530ff6 0x5a437580371b3e 0x16346cb87ad0e5a) (w 0xa62e085490e1a 0xa46a4807102b1 0x1bac0ae87ff0f8e 0x1c343d6872d02d2))))))) (q (q (q (q (q (q (w 0x2d2014c5c10a92 0x147c0a4812f0046 0x367c0ae80291af6 0x1cb40b486eb006e) (w 0x1c342c68d970f5a 0x17aa014c5c10a92 0x1bac01480e7028e 0x1f1c2c6872d02d2)) (q (w 0x17043d6815d0ffe 0x1eb42cb85490e1a 0x5bc39640298b82 0x2c601486c70ffa) (w 0x1d420a3c4eb0a61 0x1eb416982d90b0a 0xa4363872d02da 0x58439640b18162))) (q (q (w 0xa436380b10e1a 0x1bac0b3872c8163 0xa601486c70162 0x1d441828c4b160d) (w 0x1ffc32b880905aa 0xc1417a40b183ee 0x1ddc65988048293 0x514011812e89fb)) (q (w 0x51601b80bd0176 0x189418885d50891 0x3ae22780ea8a47 0x1462227c0290621) (w 0x9ac478452587fa 0xe5c3fd4549840e 0x15042e28a7c8b1b 0x170656d862e8b2f)))) (q (q (q (w 0x2dc42a0860d1cfd 0x175e3048c188bab 0xac22cbc1b70b2e 0xb741418793088a) (w 0x1d4430488a505e2 0x178662485d50b2e 0x2243d68261089d 0x178662487770bc2)) (q (w 0x34b41038c4b1499 0x1d442f085cd1e22 0x1ffc3e385d50b2e 0x1756184872c8b2f) (w 0x18d43fd45e18f26 0x178440188b90bd7 0x177c2c98d568bc3 0x17822c9c2631172))) (q (q (w 0x165e2cb88090cae 0x396c58b8a7b0ea1 0x34c21845ef8a82 0x18be1468e608c1b) (w 0x165e2cb85ef14b1 0x22464c8ba90f59 0xa43e382110eb2 0x22422745ef8ca6)) (q (w 0x190e3d68c99089f 0x3064342cdbf1011 0x1a560db82db0d27 0x20242be89871831) (w 0x6dc2f786950112 0x175a34ac5971002 0x9a432145d7836e 0x175c34a469f8f5a))))) (q (q (q (q (w 0x2ea22ebc1b70bde 0x326404482070052 0x175c3a885490f5a 0x175e3e386530c5e) (w 0x7a612781e90499 0x1524136869f0d8d 0x2d9a2f7c6530f8e 0x17bc3a846958422)) (q (w 0x8443298695181a 0x17be2cb85d70d76 0x8442f78c0b03d1 0x165c32985d70d76) (w 0x17be13084208baf 0x32ca34ac5690ff5 0x35414b469f8052 0x1b162598eb281ab))) (q (q (w 0x1dda3a3c4ad117e 0x64c5ac469f8d3e 0x165c5d0475991b6 0x11143bb8c490f26) (w 0x1dd634f87ad0eb2 0x312418a80b11171 0x1ff2058c69f0f5a 0x18cc0588199179e)) (q (w 0x1eb46248775100e 0x80c4be40b18d3e 0x312454b82370b2e 0x1ddc3638263158e) (w 0x1dd6609897c8d3f 0x2c63fd80b10d3d 0x8841148a8512f9 0x1dde1698da68d3f)))) (q (q (q (w 0xc4413382651e79 0x30447a88090afa 0xacc40380290506 0x320c35d88b9055e) (w 0x1eb464c80890f26 0x201c2cb88010bae 0x17245d440c18162 0x22434a42658422)) (q (w 0x2f22060c0c11932 0xcf4401426783c2 0x195c5b488088d2b 0x175434a47b38162) (w 0x3043c985e30f66 0x178632e85e08bab 0x165c400868509e5 0x3042f087fd032e))) (q (q (w 0x1952342c5d5100e 0x175c0cc8685104e 0x3042ea80b1100e 0xc122f0c5e10ffa) (w 0xc5417881f7161a 0x165c35d85e11b5e 0x2c43ff85d5100e 0x175c64145d58182)) (q (w 0xf6a2ebc0b10baa 0x14842878ba50836 0x9cc350856d1906 0x36bc0a187c711e2) (w 0x8442e48b5f05e2 0x345c4ed863b0b46 0x2d7c0a18b751ca2 0x106e10882f11b5e)))))) (q (q (q (q (q (w 0x50c20d854508ad 0x2c1c6d782a51daa 0x17242eb8b5f05e2 0x2c406085d50422) (w 0xfcc5a185de8183 0x22bc3d98bc90fce 0x1b1c4ff805b051a 0x1d445af82f116ea)) (q (w 0x93412a826f04e6 0x8442e486a10a92 0x3040e280b10f8e 0x1f9c2c68a728837) (w 0x22bc0488bc90d8e 0x71405882ed01a2 0x16c20d88030182 0x18144ca456d8e5a))) (q (q (w 0x1d342cb8c191002 0x28c440486571172 0xbc4103823f048e 0x106c05887ff0ada) (w 0x15b63c9872d0612 0x1aec40088f50d25 0xbc4103841b0b2e 0x2f8c125458d8162)) (q (w 0x163417680d1051a 0x71405887ff0f8e 0x22e22b6c56d0182 0xc242b6874d0f66) (w 0x106e20d87930e5a 0x1e4c3bb8a410dd5 0xbd410382f30506 0x106e39680b10836)))) (q (q (q (w 0xe722b6c1bd1bb5 0x16362f5841b1932 0x93412a841b0c85 0x172406081c50422) (w 0x2c6058858d1006 0x15fa060cdd517e9 0xfe41f0441b83de 0x298c60743f98ae6)) (q (w 0x30422bfc63d0bfe 0x33b22c6ca63051a 0x331421845978c6a 0x110c30645a38c06) (w 0xbc410886ba8bab 0x2c605888048baf 0x17860448a331205 0xc122f5ca870f79))) (q (q (w 0x1e7a306c31503ee 0xdec55d464396ee 0x1b4c13c87848d0b 0x224349c0810116) (w 0x14cc34285348d2b 0x1fd409683df07c2 0xf8603d882f0d2a 0x1952342c921108d)) (q (w 0x6643698081025a 0x2241f2873907c2 0x1e142e787f487c3 0x1b4c03f80810d2b) (w 0x22fa363c1990e72 0x1d3641787dd06f6 0x178405a8b59193d 0xec455d89a70712))))) (q (q (q (q (w 0x1fc369874d07b6 0x1f742e785c70f0a 0x14d4299807b105e 0x178632980890d8e) (w 0x1b1c2f086930fe9 0xf941f087390112 0x116c1e284ce87c3 0x127c25888051dea)) (q (w 0x2dec23e84d30c8a 0x1f7478044b18966 0xe6c34145e1905e 0x133c266834f074e) (w 0x172c2e38839107e 0x1d8c25887f514da 0x11f42698645105a 0xdbc2f08805102a))) (q (q (w 0x22fc39c84b30df2 0x14d441787dd0a66 0x1ce21a7c3e50ca6 0x31fc38c834f026a) (w 0x20841f28653102a 0xdec4cd83d8869f 0x134c40a8e53117e 0x142c299853518fe)) (q (w 0x12c6322882f0fba 0x134c40a8e53099d 0x16541028b568d27 0x1a3441f86a30b36) (w 0x21141d485410d06 0x14e4501841f099e 0x116433d88151ca6 0xdc41a483c51072)))) (q (q (q (w 0x1f6c53683410696 0x1fd4322882d0ec6 0x123c07a83e50962 0x7dc4bc43a9908e) (w 0x161431e83150552 0x1a4a2cdc08909d6 0xea45368537078a 0x12c43fa8645091e)) (q (w 0xea61f2859b108e 0x69430d855d1071 0x2114339845b06ce 0x107c21188d901fa) (w 0xf141d38ef3189a 0x14d43498b77099a 0x2054729836f0966 0x1d8c3ed84d3117e))) (q (q (w 0x191441787dd105a 0x3f61f2859b108e 0xb4c46182d912f1 0x2241d486f901fa) (w 0x3f61f284b10fea 0x112a0d2c2dd0111 0x1f7452a88151ca6 0x12c43fa80fd105e)) (q (w 0x14d207ec59b07ca 0xea628485330bc2 0xea440280fd0e71 0x3f641083e5069e) (w 0x16ea1a7c541080d 0xd3c41f8595040a 0x13403380510406 0x19cc33186a30a7a))))))))) (q (q (q (q (q (q (q (q (w 0x1a341a583c51072 0x29b4658884511b2 0x123c501841f084a 0xfb41f480f515ba) (w 0x4b440a8e53100a 0x1d8c3ed850b0a12 0x2052026c719105a 0xe6c40a42058732)) (q (w 0x8143fa85c7107e 0x1c64099806700a2 0x1be4423804d0caa 0x1ce40cc86d3032e) (w 0x19141f080890322 0x6ba028c82101fa 0x29c12e82591762 0xe5c40a4067846e))) (q (q (w 0x8163fa883f0267 0x19c3c285cf0b92 0x1be438c882d0ec6 0x6440cc86d3032e) (w 0x1d8c3ed800302ba 0x364077811c80cf 0x19c078894c8733 0x20b43b187db0732)) (q (w 0x1b4c0cb86f90e32 0x5740c883a70332 0x72c2b040678e72 0x211441c8785069a) (w 0x3bcc01085c50b92 0x13341cb83c3078a 0x134c348881507fe 0x124c29788050656)))) (q (q (q (w 0x11f424783730c36 0x1f6c1d38e5300ce 0x19541f2882d0ec6 0x65c37c8847009a) (w 0x64439c81990da6 0x191432483e10112 0x19e028882101fa 0x3c60788033023d)) (q (w 0x16643fa85c71de5 0x72e32283ab07d2 0x236412c83ed0d29 0x48406d80dd035e) (w 0x20b43b187db014e 0x3740348140814f 0x166446c85bb043e 0x17243fa883f07da))) (q (q (w 0x1a641687db0b9e 0x1e1411b825d014d 0x198c35181cb00d2 0x11f41cc80f10006) (w 0x1d8c3ed86930a5e 0x13432a871907ca 0x1b4c0cb86f9108e 0x2240c887390332)) (q (w 0x191432483e102ba 0x1a672987388007 0x1a402880670005 0x208404480fd0322) (w 0x290444487a08007 0xbc44ff828312d2 0x1a4c29782030c7a 0x65c37c83e500a3))))) (q (q (q (q (w 0x2902033c7390322 0x1be40018203127a 0x22407e8739032e 0x342c00140699042) (w 0x173c09987f4814f 0x222445f8e9e81b7 0x20fc06d85d11322 0x36e101882f0fba)) (q (w 0x3762df877d1671 0x123c4a640f197e6 0xae406d880501ea 0xb04163897901e2) (w 0x1f6c03487a1014e 0xe3c101882d0ec6 0x19540018067074e 0x211c32283e1009a))) (q (q (w 0x64438c81970df2 0x22439c81990da6 0x812034c0fd1042 0x19c03485c50b96) (w 0x1be4423804d0caa 0x19140cc86d3032e 0x3f439c83e10322 0x19e00188210112)) (q (w 0xc033804f00a1 0x19141f28847009a 0x1b4c39c819107c2 0x3f40cb86f90332) (w 0x72001c0891042 0xdf200ec033039a 0x12944024033872e 0x181420e84230efe)))) (q (q (q (w 0x20fc29d85ed0be2 0x18c6a989db102a 0x1abc14188450a8a 0x20e45ba82f11112) (w 0x7743ee8aed03be 0xcc44ba88b8809b 0x81c69782c10112 0x744417804d0422)) (q (w 0x13e19e883e809b 0x270c42280518b92 0x5b41884067809a 0x9545f186d30f76) (w 0x19c129824d011a 0x1ce4006882f0fba 0x13410782bf050e 0x2f8c68382f480cf))) (q (q (w 0xafc14380670112 0x34026882f0fba 0x32f41984067841e 0x13403386490cee) (w 0xb1c2a48bea80cf 0xb2c1ee80698ca6 0xafc147828717c6 0x20bc3ee86490662)) (q (w 0x342417a408d809a 0x2fd44bc8191044a 0xf7448182c7062a 0x1a403386af1386) (w 0x134143828f17c6 0x1a616587dd105e 0x5b4044808d12ad 0x3b8404886d30e72)))))) (q (q (q (q (q (w 0x1abc4178287009a 0x1a43dd8067051e 0x19c108804e80cf 0x1a4044808d108a) (w 0x2114028804d1386 0x224046804d1386 0xb344bc404f80d2 0x280404d40518586)) (q (w 0x13402782be80cf 0x25d41638400809b 0x13e4bc81f711da 0x1340118ebb1301) (w 0x83c02d82ee80d3 0x1f740118069036a 0x1a602682b90576 0x3602046c20f1845))) (q (q (w 0x18c442280a79d1a 0x1ce4198848f0802 0x23461183e7100a 0x22403486a1107e) (w 0x1f74423804f0582 0x13415c82bb105e 0x25e2027c0510df2 0x13e02782c5059e)) (q (w 0xae4027820705e1 0x43c357404d809a 0x2f4c40a404f821a 0x23653487ae80d3) (w 0x24ac22d8e6b0e5d 0x3c61698d2081b7 0x22e207ec88f0f61 0x2aac39841219206)))) (q (q (q (w 0x50603d8d828267 0x209432b81c71015 0x306a0e3c81f1042 0x179c22c41cb8b42) (w 0x123c0798aab0c42 0x8163298d7e839b 0xb0410282c70d99 0x93624789c0843f)) (q (w 0x96618a8ca71bfd 0x3044be81f71d29 0x1f5a12cc31504b2 0x97618d831f0b2a) (w 0x922147c4871a9d 0xaa45ee42ef8612 0x31aa195c31503ee 0xccc6bc4373830e))) (q (q (w 0x2f74319843686fb 0x146426283c88733 0x66436a43a78c8a 0x80c1068d570656) (w 0x1b521d4c63b1636 0x8dc6ab82550932 0x34ac4be43ab8c9a 0x20cc0cc840f0172)) (q (w 0x34444a240b98fc2 0x16c05c83c58daa 0xbc45ba813d00aa 0x16dc1d5820305ea) (w 0x22c6eb86450752 0x2e627184eb1d36 0x2e42f58e150621 0x18cc3268645071e))))) (q (q (q (q (w 0x193432283108753 0x1c6c0b183568757 0x1cea1abc4eb0c66 0x320c3c343e18116) (w 0x13ac0c5853287d3 0x95457b897c87db 0x14ac4d3831507ba 0xf84273864d0c8a)) (q (w 0xffe41987e11d36 0x344463683a90791 0x2bc40b83ff1c96 0x1f8445f8e9b07c2) (w 0x8da1d4c8451066 0xd5c39d43e18c9a 0xea640b83a90bd6 0x17aa1ffca1d1bad))) (q (q (w 0x16941fc441f9a32 0xea44be8cdf0b8e 0xdec42483dd0c4a 0x295431688bf08fa) (w 0x66418a85330a6a 0x21143f088330c8a 0x9621fccdd7083e 0x20cc18a8a5515e6)) (q (w 0x244417a444b8fc2 0x171c32682370406 0x1fc0c884939bae 0x98c2df844b18da) (w 0x107c42283f90daa 0x177a225cdd7045e 0x1b54131844b1a22 0x211432285b707f2)))) (q (q (q (w 0x18fc50e83a887f3 0x3021d4cdd707f2 0xc541958cbd0d3e 0x191431d863f0a5a) (w 0xc521fcc3a9083e 0x138c296840f1732 0x6644a286d48897 0x16fc225863d0656)) (q (w 0xea41f283f90b6e 0x1914117841f108a 0xea63f088331bae 0x172412781f10d41) (w 0xea41f443f98422 0x350c3c343a99bae 0x1934322816306ae 0x1c6c6368653102e))) (q (q (w 0xea46eb87e109d6 0x169c05c801a86af 0xe6431d897d194e 0x12f40fb832b08fe) (w 0x21141ab85eb062a 0x142c6eb864d0a42 0x6a05cc3a918da 0xcac2208199078a)) (q (w 0x18f42db80bf108a 0x142c32686450c7e 0x375c05c8a370752 0x18f44ff8b06817f) (w 0x193411b820306af 0x3a6c04587610172 0x38541d48c6d0a16 0xd5a05fc0bf0bd6))))))) (q (q (q (q (q (q (w 0x1d8405f87870422 0x2e66eb83a90172 0x2fe2e487e11b21 0x1f8432686451a85) (w 0x208c0b88dd70b92 0x21121d4c73b0172 0xf1632285b70bbe 0x19141d48d6907fd)) (q (w 0x208c39d8171102e 0x21141f78e9b0172 0x18fa1f4c0b91046 0xea400d8e15078a) (w 0x21221d4c3e90c9a 0x30d45ee82db1276 0x28dc3028be90552 0x19141d485eb0c7a))) (q (q (w 0xea605c88231bae 0x36446368d690ca9 0x171c40b87e10c8a 0x208c42283ef1d36) (w 0x9541e2cdd70172 0x2e441186450a32 0x14621f4c3a909a6 0x134c05c88230c8a)) (q (w 0x35a463643ff8752 0xf1428c441f8c8a 0x134c05c88230c8a 0x2f843c343c58752) (w 0x2dd44be873f1252 0xf1405c88230c8a 0x149436a447f8bd6 0x20cc697884504ee)))) (q (q (q (w 0x8341e283a909a6 0x208c3228dd708fe 0x30d2252c5eb0172 0xcac42481931276) (w 0x83431d8c710c0a 0x208c3228dd708fe 0xcae25285eb0172 0x1ec249806518d9)) (q (w 0xfbc74d841f07be 0x169c2d083ff07ca 0x208c40b827b0656 0xf141f483a90172) (w 0x11fc108801b041a 0x12940dc864d1bae 0xfa41d54065908a 0x31cc61a406580ca))) (q (q (w 0x2bc05c8823030a 0x6045ed427b80ca 0xb4c58341818306 0xcac5d585ea8657) (w 0x2fc04281810df6 0x194057827b0422 0x1966eb80b91046 0xd5a042c30d135d)) (q (w 0x1b246c882f11a52 0x31b4534816d09d6 0x21440588bb010e 0x19431987cb101e) (w 0x5746eb82110b92 0x21e0b6872e810b 0x1b244d787471015 0x203c1868085010e))))) (q (q (q (q (w 0x21603286330f96 0x2142f582c912f9 0x2f8a042cdd70422 0xbc46c88b7505a6) (w 0x8442e487cb101e 0x21c1d585ea810f 0x17246c88255010a 0x19431987cb1bae)) (q (w 0x1f2c12a8d90810b 0x375c2e480650c66 0x375c2e48c5c810f 0x31b47588918815f) (w 0x90c02d87551a4e 0x364404380850c8a 0x19431987cb0b92 0x375c1088b7516be))) (q (q (w 0x77c2a28c20810b 0x1e52043c5c91a1a 0x1a840e28087055e 0x2bc1788283010a) (w 0x194319880f0c9a 0x2f8a042cdd70422 0xbc44078b75194e 0x8443e585c91b22)) (q (w 0x18cc6eb80850bd6 0x344728408580ca 0x2141f0801a810f 0x80c057c07b0c9a) (w 0xf8205cc08705ea 0x21400d82f50406 0x2fcc4a340bf8c9a 0x375c4be82cb058e)))) (q (q (q (w 0x6060328633101e 0x2fc17688b30046 0x1ec03286330172 0x30d41638a348173) (w 0x19431988db0732 0x28dc0a18086817f 0xa8463680bf14de 0xa0c05c8255062a)) (q (w 0x29ec52c40b99bae 0x2fd40e485a51022 0x34bc16382db0f2a 0x6c0328633101e) (w 0x375c106864d010a 0x26940cc880a8487 0x290413185e50d92 0xb543ca88151032))) (q (q (w 0x8dc11d82430582 0x21400d80650c66 0x236c61a82030c9a 0x90e6eb82f1041a) (w 0x1934042801b1286 0x1cbc178820300f6 0x2e605c80650c66 0x5744d788c51015)) (q (w 0x29041e18c351966 0x21400d8c6d0146 0x1e5405c85eb0c9a 0x3440a80650c66) (w 0x1943198297000e 0x3b9a13dc2a10506 0x1943198c3502d2 0xcae32680850036)))))) (q (q (q (q (q (w 0xea663680b90bd6 0xb441668bf30731 0x375c150827b0752 0x9ec68580ae84f7) (w 0x6c05c85eb04c2 0x38ca057c64d010a 0x17c1e840b98c9a 0x18cc057881484f7)) (q (w 0x4e40a740af80ca 0x2e613080b88753 0xeae16682c3086d 0xf1632285e51265) (w 0xbc44be82b90301 0x5ac6178d4e8303 0xf1455543d18c8a 0xf4440588e30ff6))) (q (q (w 0xb5431e881909a6 0xf1632986330552 0x169453d89591021 0xf141cc82db0182) (w 0x6c032863301e6 0x30d4636864d010a 0xf166eb820d11b6 0xf7e16382c1086d)) (q (w 0x36a1f0c57d1a7d 0x204444e8a47091e 0x6c1f1834107c2 0x1e54057864d010a) (w 0x19431988151032 0x90c14180be81b7 0x168406d8e9b0116 0xb6c06085a70b4a)))) (q (q (q (w 0x6c40783990c1a 0x30d4636864d010a 0xf7c3ca83c511b6 0x1943198dd7041a) (w 0xe2465a80b4817f 0x22fc27582590a6a 0x22c40582430896 0x36c2698e9b07a2)) (q (w 0x169c2d285a10c7a 0xa846ea82a905aa 0xf7c3ca83c5017e 0x1f2c40788db186a) (w 0x21400d80650c66 0x85463680af0c9a 0x2be0c08dd7041a 0x2344d784eb1015))) (q (q (w 0x36e2858184817f 0x6a0c0ccb30035 0x171c5944243965a 0x18cc573881484b3) (w 0x6c05785eb00ca 0x38fa1ccc64d010a 0x202c46283570116 0x5a44d780bf186a)) (q (w 0x1934042801b02ba 0x205405785eb18da 0x2161cc80650c66 0x2fcc1d540bf85a2) (w 0x1943198dd7017e 0x17ac636832b010a 0x11f45e64065815e 0x2be2e48c54810b))))) (q (q (q (q (w 0x2fe0328a370805 0x1bd2195c3311e09 0xe6639a881d02d6 0x1bbc398816901f9) (w 0x19445c40fd969e 0x207434486f48757 0xf1640887351002 0x100219ec33d103d)) (q (w 0x63c6f043df80ca 0x22da1f0cb55157e 0x139c1d143e3884e 0xfa62738b2e8747) (w 0x12a1d7c3af1295 0x19428243038606 0x1a6034880487ff 0x1ef2201c9671041))) (q (q (w 0xfd220fc8451912 0x2ddc40a43f5842a 0x82c1164427907e 0x309c66a882088ff) (w 0xf8e28583e28927 0x1e02252c1691115 0x1dec36f8785140a 0x208a258c1850f12)) (q (w 0x12c46b7873f067a 0x2fcc48185471992 0x6dc32982b70596 0x45a15bc291040a) (w 0xadc14388dd058e 0xcf632c873e856f 0x125c56288a91141 0x206c37986590e7e)))) (q (q (q (w 0x15440df8553106a 0x1a02258c2c90596 0x81616382c1040a 0x3514670833d1589) (w 0x38d219ec2c70582 0x1244e183bf038a 0x13c4677819d1a12 0x18fc3078e0501c6)) (q (w 0x80c474863b17ea 0xb246b78221044a 0xb1c16082f30c1a 0x12c4102833d05e2) (w 0x18ea1dfc2cb056e 0x1b7c3c484971a02 0x8941df801b0ef6 0x12c4102833d05e2))) (q (q (w 0x81615b82cb0592 0xade32983470041 0x207a19ec2c71ce1 0x1d0441143bf9122) (w 0x1bbc3fe87311016 0x1b2c4258d388963 0x1afc2e68e068967 0x1ec04580810036)) (q (w 0x149665987a08a33 0x14b60f989491a5d 0x133a29dc2ef1171 0x23243b6453d8262) (w 0x1e922a9c3090616 0x12fc51886e119d2 0x8fe2e7879b047e 0x15b435f88d70acd)))))))) (q (q (q (q (q (w 0x1e6c128838304e6 0xaa45f742738f2e 0x181411f827303e6 0x57462c82111836) (w 0x173c1988549189e 0x8fe3cb850d0f1e 0x4c43d184d31549 0x23c45f1828d1daa)) (q (w 0x8fc17882f516ea 0x14343cb87950f26 0x1e442e78553025a 0xc243b6879b0f1e) (w 0x8fe12483310616 0x19241ee81290409 0x8fc1658331047e 0x8fe45c81298662))) (q (q (w 0x1dfa139c4b30e61 0x195c67044b38c12 0x81465e44bf92f2 0x154c16589028aa7) (w 0x1f942a48cb88aa7 0x3bc432b85cf106a 0x4b402682cb07ba 0x3b4c09e45618aa6)) (q (w 0x82c11280c1159e 0x373c34286f88b2b 0x108c449459b8cae 0x166c37e88491012) (w 0xfee77c83fb0682 0x166e4248e171011 0x166c32b83d31b9d 0x21c1fd863d0c0a)))) (q (q (q (w 0x1d9414181911dea 0x222417a82b910d6 0x23740c8859505e2 0x287c35d83e90592) (w 0xb0416384bf1562 0x12fc50f847b07ba 0x3bc41ee82c1058e 0x15842a9812d07ba)) (q (w 0xac4e142c98596 0x121c224402b805a 0x960128e8887a7 0x27921fdcce311c9) (w 0x11ee0d481ad064a 0x2e1a2a9c889019a 0x2b3c662871f0ad6 0xa4400380cd057e))) (q (q (w 0x15ac20c86ba8ac3 0x106614882bf0caa 0x225431f84ef1a11 0x38f4546862b05d6) (w 0x222459b8e950ba2 0x158401581e30012 0xafc0f98acf0caa 0xa442fe82a90aae)) (q (w 0x165420981a68b2b 0xafc32a85610592 0xa4420c89e5064a 0x69c1228888834f) (w 0x69e32a8291057e 0x3982122c5cb1889 0x43c32a82910e3e 0x10660d384130aa6))))) (w 0xa440db8d891cc1 0x2c322cac8890826 0x166e4d482eb1b12 0x169e4f78a1d1a69))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1116963633604853841),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,3246946730140288335879),(13,11677450286),(14,255036806323886042834280759303),(16,133605495595214),(18,133602944868487),(20,14362001441),(21,133604018937991),(25,3948013103325701726225),(30,569519521608697314683253227714),(34,123710024982591),(37,12885426239),(38,12282355824),(39,968374535333167216),(40,100616857919600),(43,6494024117452704669832),(44,73148498516750528387145750),(50,1982587),(51,136355684106412),(52,963833549692796950),(54,6383294111765882896523),(59,66498447125093785481150608),(62,463914747386011655),(66,977343248056573984),(67,98416760938639),(68,1572993),(70,105563585986593),(71,133605092925618),(74,8265145765398272155791),(77,1117025764199792812),(79,113261375783055),(80,117659959230615),(83,2709850909549742843874872634872949040455344153),(87,129207784521903),(88,14362787926),(89,4908915121298927841069898204201117),(92,6567594895121536376846),(95,8929237564201893290157),(96,16644980972),(99,990879889489027212),(102,1237139),(106,1089987120515678387),(107,64383048328715367900954771),(109,122609439457433),(110,8966176076797962461354),(113,123160135016604),(117,995394484165582994),(120,8412584586908913598617),(126,123158188458017),(128,4243188036150737166358),(138,8781713157805590560972),(139,1026919683100868776),(144,136354475229246),(146,122060287795286),(148,639039),(150,15101321294),(153,1008859098928046130),(155,136905037193429),(160,644071375254192175),(162,4381515510643743258064598974210183),(163,1013431976445870237),(164,1026919682966618266),(170,14765400237),(173,5030624433294504206967720870740120),(185,85772108693537),(187,702645112270495777),(188,85771571175457),(189,123155772473377),(190,9150621011633360797774),(192,783688461932019744),(194,123160269013145),(202,8966135550998318653595),(207,4543794599349140874029354768793736),(210,16711360641),(211,1094496767523864654),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,1117021365481504830),(229,134156459548843),(230,38690090857695760896745497),(231,10847144907794660253702),(242,819750800968704134),(243,8486326528305781694598),(244,71939572589096243238879400),(246,579414879275305908951675691039),(252,515041091202301341315915432076),(258,123160269168823),(265,995362593965752346),(267,1053937981860438154),(268,71032878404550149388493005),(270,806239998461861919),(271,8228117152219601698832),(281,128656686448670),(286,67708074011067850603102255),(287,8590934094),(289,6419975880147105931296),(290,73451062139215929970933906),(292,516126),(294,544983388365709337),(300,71032804635587153480974530),(301,1053965467771469903),(302,128651048616003),(306,71031550027260371216613408),(307,1040445325121503367),(313,67706266013937359898664998),(316,106114617442449),(317,14027415695),(318,105564995960976),(319,557140121030885110659537911822),(322,1378164161628233746),(324,1094498968694833299),(327,4722911471757045719072),(329,8966176087794890842295),(331,1089971177462849682),(337,116560246309013),(347,133605629862103),(350,67103537386355034053369998),(356,12953509966),(370,136352328237208),(372,136351657074840),(375,516151),(383,30225396227354094496661532),(384,4464594004330261635134),(385,12885418031),(386,1026919682966642856),(395,80273610948675),(405,927847086018650154),(408,1572927),(414,1116998822742294648),(419,15973671119),(422,2332724719933924086383570313297926),(423,73450914551757489147560074),(424,12027736546106405347334),(427,133055672402090),(430,68917073748280761298510018),(434,1035945575865450695),(435,73450914551758589800456386),(436,1035941177416278150),(437,7084369463005371957271),(438,963883582169399346),(441,65289410557456870878118033),(446,8412715214939821908103),(449,68916999835184433292689550),(451,5030592243830799285141530316308630),(460,1035951069798907937),(462,12885901374),(464,113263389532298),(465,1053966022695542922),(466,129757473398945),(467,37178048031371698632917006),(468,720662261975376012),(469,16241393726),(470,20106865611006487074551378498111995970),(471,1090000316467355818),(473,105565331505198),(479,70730425021196425975422990),(482,569520125813064426754018885664),(483,43985767317574),(484,43985767317518),(485,43985767284750),(486,43435675926542),(487,614086269754220192650973413528),(488,614064203205029914138584014873),(489,4722911471756710117408),(493,936862535504150670),(494,1117014766332076160),(495,1982656),(496,616563056637872153013479776401),(497,9187505493131348426912),(499,532372856547274895651708911754),(500,15101173933),(501,544988886527975456),(502,1013431975908974745),(506,1090000867967598731),(507,8966090515553747280019),(508,129204361699470),(509,8966149043105503215784),(511,16241917999),(512,1572986),(513,1008923974476628057),(515,8670987650768647307402),(517,4722659250933506236445),(519,8412728724089973784721),(521,16308953227),(523,123159329751184),(524,1094496767524069454),(525,2271889873848535090615370587144226),(527,1089976674617868402),(528,4722659247085215539225),(531,1053903891630514202),(534,133606435250206),(536,117661972979858),(537,133055135768722),(538,995380737988059218),(539,98967590600794),(544,71032693941616309448392879),(546,117659959230487),(548,576514084523606048),(549,564568668145888967812401447084),(550,9187573048773214306472),(551,7896071201959505805360),(552,134702188167317),(554,1013432524657918074),(555,1071985919098437788),(556,48384350765078),(557,48384350666774),(558,47834259308566),(560,8781695141206782566535),(561,68917073752784910748811458),(566,119305602539624),(569,67103352950441143818174599),(573,8965941872572694085766),(575,1062946280693661835),(577,129207582974121),(578,1089993170043920519),(582,360331405865377809),(585,123159127916625),(586,589330189051575189372006416522),(588,123708011577489),(589,9187505488733838868674),(590,124801549918246),(594,38689795484596855743176729),(597,1013431976445845649),(598,68917073752787108832157841),(599,9187505488733100589209),(600,8929233055649899479128),(601,136905507029169),(603,53199119357155448965939336),(605,9150580475388960710808),(606,1058468521804439725),(607,1116991675178483841),(612,4501487489728901693519),(613,414381199000682522),(614,549489738181656602),(615,549489738181591066),(616,121509860958346),(623,3431499767861029175324),(624,8929151943573513027646),(633,1117026863711436952),(634,4722803382066648178717),(635,436896997308817433),(636,1062973217520631946),(637,1008892638596743264),(638,963865983540797472),(639,2332724720236450689190755142156294),(640,614090199095229369017886130310),(641,463918595744325646),(642,12885901359),(643,918831641232777354),(649,75263934269720270768300193),(650,508960090381475872),(651,128653062004760),(652,571983310657567420593396244495),(653,436899747295928352),(657,316949224232501751111798472736),(658,819690869933596704),(659,62870636662092568835793031),(662,1026915284517445786),(669,8590934071),(670,698125018626482250),(671,999917329071677587),(673,130307900334258),(674,16242229475),(675,16242262243),(676,1071963376895516845),(681,1094475324899541126),(687,58032387381633171166068750),(688,133606703292563),(691,508960090112655377),(692,70376462442558),(694,16712024245),(703,134156727795890),(704,544988887132012576),(706,123708011552925),(709,136355080093864),(710,1099011914573988021),(711,136355079848104),(713,316946806159425017480409767953),(714,1094506115453345961),(715,486447589735653418),(717,5030639292805109033385670141477002),(719,9003069579242119995586),(721,8966135551000600527003),(723,67102024618214857362440270),(727,73148720008358026915692682),(732,70729761325719340385222670),(736,75264192533143952200892568),(737,130307833036972),(746,121510397894811),(747,126459072364719),(759,38689795484593007452479513),(761,67076719386686),(768,1094498969097773234),(771,1675403390463148084),(773,1040450275608510671),(774,1026926829993549984),(779,1117027414004367540),(791,133605831131317),(801,70728875476679835796291610),(803,376377297995137155585450180632),(805,553991138517336086),(807,68917073721254765286408352),(808,1117015860943790113),(816,544992736026746945),(818,806178421851078678),(819,282280554021248159845097685010),(820,14315123789751604543522),(821,15089887040847405711394),(823,14499591230488700059682),(824,14794739135668052885538),(826,3187015),(827,122607291908235),(830,3186995),(832,1026919683033759912),(833,2028466291749516060052333485178886),(835,3318087),(836,316941969865882273801390252057),(837,83017289097266),(839,130307833077937),(843,80273610948638),(844,1035908187906162790),(845,136905507037415),(846,16617195864489124715944568878035812369),(847,136901412921517),(848,129204361674894),(850,1089951383434608754),(853,289712427268365160154757873716),(855,80273610948720),(856,702641815480746012),(857,1116972981198831736),(861,15705358563),(866,1013431975439179921),(870,810742502202146832),(878,67077793128495),(896,1053922586415644778),(897,8117544761522809675916),(904,123158188490785),(910,67078330261566),(911,16040878255),(912,5312941542246589906958),(927,869295341987176495),(928,4243161012903637934105),(930,819735405792378934),(931,8412728729586524954769),(932,864771402066083904),(933,995384038737985674),(935,927821796849270862),(938,80273610948698),(939,1008886590141939808),(940,12953264273),(942,71939646596776408078729384),(948,4722803380417313628177),(949,396364600662482975),(951,765646025204744214),(954,1117025760710131885),(959,16376479921),(1000,12215238719),(1007,78620383592518),(1062,9187550532427432255689),(1063,69520872399639042279432326),(1064,508960089509019718),(1065,1026942225639678146),(1066,8781650092016033931406),(1067,3948067152569081397327),(1068,2287612463763440263185),(1069,576496489585704977),(1070,463924642386993199),(1071,4501523518525920698394),(1072,9150621011629736509529),(1073,1117015863091658841),(1075,1094503917638443206),(1076,8412692696941886718105),(1079,4722803380417380745247),(1080,1035907085978312785),(1081,79171347423262),(1082,100617260703894),(1083,35737819299878),(1085,130857723322563),(1086,74962182506742967994745030),(1088,589328375662890811123247399054),(1089,8412670175645416308881),(1090,3800308532600855978026),(1091,1099011914909532372),(1092,16308953258),(1094,85769423954013),(1096,481935193277063182),(1099,116561924391024),(1100,134705946468527),(1101,1094481374092542086),(1103,4169256928722152669222),(1105,1062978716488294539),(1106,16375980203),(1109,136905506832562),(1110,74962366992199753001402566),(1112,534854175943384603354314457224),(1113,86322065752154),(1116,8590934078),(1117,8412728721340187803801),(1118,999917878961627271),(1119,1026944424931295426),(1120,136905506832565),(1121,120959232483488),(1123,136355079889064),(1125,589328374629706489465985630350),(1126,8412728724089973891266),(1128,1876188),(1129,963870386218524806),(1130,106114617548960),(1131,9150593984536427307062),(1133,12953419929),(1134,229),(1135,8781523978030515855494),(1136,133055739748507),(1137,15973753047),(1139,16309330098),(1140,1458315),(1141,4722911480553877020759),(1142,1058446529558601897),(1143,122060220686486),(1144,1071963375754666154),(1145,544983388365463574),(1146,136905506963634),(1147,1094504467595583658),(1148,15503990991),(1149,436892599530430478),(1150,136905507012824),(1152,15033442334),(1153,16644833409),(1154,74960522079070261150417040),(1155,14361845782),(1159,1044962120432017583),(1161,589330189051579697921382555819),(1162,130857387450534),(1163,70727916245988002899394586),(1164,576496489652813855),(1165,64685131804301781553561614),(1166,8412526041213537943615),(1167,121508115734677),(1168,544983388365512729),(1169,1094501718413795543),(1170,216198623187427342),(1171,1089989321216409735),(1174,9150404799260976144438),(1175,391847256132993049),(1176,8523395675534191083655),(1177,576527280542244889),(1179,136352328237229),(1180,1035927975893524519),(1182,1392691),(1183,417835),(1184,7969930299079226892424),(1188,1482906),(1192,8191291231260732743815),(1193,98410451886102),(1194,71939609680754861305946134),(1198,1071985919098216587),(1199,70730720759141332610760839),(1201,1802357),(1202,512565815771121345115649622159),(1205,508950193299922958),(1206,279253416822431769),(1207,564567761230167837053526679699),(1208,133049564938337),(1210,15704481904),(1211,1117027414004564148),(1212,98967590600816),(1213,391847256133091353),(1214,16241836202),(1215,927784408554266656),(1217,105562780344367),(1218,1053955571092799518),(1220,123155504037921),(1221,122408203798455938494070850),(1222,1008919579114192929),(1223,8191327264457946112150),(1224,1013428127551529110),(1225,1053965470992777249),(1226,576527280542457959),(1227,999917328870465671),(1230,8191327264458147061907),(1231,999917328870744214),(1232,9039931536143424225474),(1233,8412728726839155589314),(1234,66528238903321),(1235,9187505493132019597506),(1236,136352328163480),(1237,589330792407513660247492878400),(1239,105559626563617),(1240,7084031653450363699214),(1242,396364601467592729),(1243,8486326530506415587462),(1244,72241619729702993593491616),(1245,869294245563072656),(1246,16376553667),(1247,9150454355355659141272),(1249,133602945056918),(1250,1013431976446238880),(1251,4722911480553876881456),(1252,4169243409676329164814),(1254,4722875449006467964945),(1255,3800421136337515962385),(1256,1013431976714641568),(1257,8265006119719660691487),(1258,136905507045596),(1259,977398780709625990),(1260,109407313256470),(1261,1058470170803429546),(1262,463901001544753174),(1263,136905573990569),(1264,1008906376451637281),(1266,133605831098551),(1267,8302034753246612430993),(1268,2028466290842674116885172300431366),(1270,9187491980683735875734),(1271,128654807253164),(1273,819689220397580310),(1275,6420115526370372075552),(1276,569519521387291332208130965651),(1277,8412728726838417309849),(1278,3948017612972643049501),(1279,16443154602),(1280,1917109),(1283,3800466176182080233497),(1284,1117015867252408409),(1285,1040449725517127830),(1286,1392667),(1287,1071985919098740941),(1288,134156727894199),(1289,508966138500882511),(1290,1071985919098437771),(1291,1035945574254034994),(1292,765679013037039698),(1294,15772401871),(1296,74961887246201611891367966),(1297,1053940181219262635),(1298,16712098012),(1299,67103352950434546278785162),(1300,819738700904022040),(1302,107208222629938),(1303,927794855726546974),(1304,75264413948116581597175980),(1305,1053966022762569885),(1307,15772385453),(1308,100067235586094),(1309,134156727763127),(1310,1067482319538241690),(1311,544997684231815238),(1312,30239925461017),(1313,1998941),(1314,8412728721340188074137),(1316,85772108308513),(1317,8966176072399915933830),(1321,97867005051018),(1322,75264044999740253590274208),(1323,999917878962176135),(1324,15772475614),(1325,14161428627),(1326,122060287959235),(1327,1067476821644869837),(1328,120954534436952),(1329,16376553619),(1331,4169450602749730758703),(1333,133602676686911),(1334,396364600662286361),(1335,15772000410),(1336,1013423729169260689),(1337,508950193568473105),(1338,1040455772025512102),(1339,131407344902371),(1340,8375614539217297850503),(1341,127008761438377),(1343,30239925461014),(1345,1094503917571096749),(1346,16712098028),(1348,9187491980683735875782),(1349,1094498968628002994),(1351,1089993170044461257),(1352,544999334170386520),(1353,8191327264458147283096),(1354,360331405596811281),(1356,436896997308571670),(1359,702640708787593232),(1360,4722803380417381130272),(1361,133605831123122),(1363,544997684231807001),(1364,4464621008333423632416),(1365,47832447205407),(1366,16309256405),(1367,71939720343210412343918790),(1368,15503966415),(1369,16309297365),(1370,8966144564246632530114),(1371,128655075270710),(1372,106114416058422),(1373,1026942225639629000),(1374,136355079921832),(1375,1013431975707648145),(1376,1053937981860438159),(1381,8929264585249633525961),(1382,580990743364321294),(1383,16308953242),(1384,66528037625944),(1385,1121529361075716266),(1387,8117508750867732578449),(1388,806211411294183506),(1390,544983389170819097),(1392,16711909557),(1393,14765695187),(1394,14462706746241732370438),(1399,15772426447),(1402,999917328870269063),(1404,9150657044280147460291),(1405,1026942224498704541),(1406,8929224049554385174726),(1408,864790096045736000),(1409,11946655890),(1410,16309256373),(1411,133053122248874),(1412,3800421136337515831313),(1413,133605831139541),(1414,133605830860978),(1415,14765662413),(1416,1103448436743397464),(1417,1071983720075436198),(1418,1121529361075716271),(1419,16309305525),(1420,8929300622294264496308),(1421,1090000867967975594),(1422,1013428126947156118),(1425,11409793163),(1426,15771869323),(1427,1071952930192629899),(1430,508942495712141344),(1432,8929237560353267286214),(1433,9150643507089294696598),(1434,129204563075226),(1435,133606434857133),(1436,16376488109),(1438,9187505490382368080066),(1439,1040455223409623086),(1441,1998957),(1442,1089989871509561545),(1444,106113610752145),(1445,112736502093620529255030818),(1446,1094503917571096746),(1447,105563317608481),(1448,71939498950755776856178823),(1450,8412728729037172129949),(1452,106114483224721),(1453,133605831155925),(1454,8781442908838773792903),(1456,1094503917571219669),(1457,8781695141208057569449),(1459,16308936874),(1461,16308715667),(1463,8966144558197707735208),(1465,1040428282691272873),(1466,1392787),(1467,481935743771074586),(1468,123158188392481),(1470,7933036814230610911367),(1471,1103514961828012178),(1474,105563586494497),(1475,8966153548354129412230),(1476,8486470648443270488198),(1477,69521425950599287017750662),(1479,71939609680754869359984774),(1480,1053928081825734689),(1481,83569393803297),(1482,589329282504820461436558229638),(1483,61579161247777),(1485,8781690629910171271334),(1486,1040455773166624934),(1487,360331405596942367),(1489,69823878766432928203858114),(1490,134155452711068),(1491,941322697374924832),(1492,589318098059218428475059191840),(1494,1071983720074961031),(1495,508942495175229454),(1497,8486511180284925698087),(1499,68917073743778261719720130),(1500,869295345477451806),(1502,136905507037410),(1503,1071985919098724522),(1504,508963937799643153),(1507,113259361722383),(1508,932341341542989959),(1509,4722875446807444717585),(1510,508960090113040416),(1512,396364601467789343),(1513,517963990832963606),(1515,927847080649941007),(1516,4722803382616336883729),(1518,1089970077414260850),(1519,71939498851661743459262606),(1521,564559297937638673671957897362),(1522,16309330134),(1523,98967590600734),(1526,1071963375754666157),(1528,1058472918978519209),(1529,136355684114605),(1530,136355684122804),(1531,9150409318259672588458),(1532,136352328212647),(1533,1035941169831927838),(1536,8523328107792261324935),(1538,8966189605742276296870),(1539,8486466149785069477952),(1540,8966189605742343676070),(1542,130853629149353),(1543,121510397894802),(1546,65289410570967669760229511),(1547,134152164049067),(1548,16376479916),(1549,16376479915),(1550,130307833036971),(1551,130857656139949),(1553,1482922),(1556,8929093414374704554098),(1557,7084094716490738565145),(1560,15503966383),(1561,8302034744997255028884),(1564,310374242490502703344517289643383903584392),(1565,1058470171071864970),(1566,1089998668676251814),(1567,129207851794603),(1568,11611119755),(1569,1008906383766847551),(1571,100067235987519),(1574,2028466291749516073564784185065478),(1575,12215124031),(1576,133606165790750),(1577,819735405792378943),(1579,123157516910655),(1580,12214730815),(1581,136904432869548),(1583,8633954479007049834522),(1584,1076490618572988554),(1585,67103352950441142543122578),(1586,1071953480082710663),(1587,1062974870412394690),(1588,4464621031976145002543),(1591,436884902143983648),(1594,136355079987368),(1595,1094503917571219657),(1596,1071985919098699915),(1597,74959009283906837427200087),(1598,1117015867252736089),(1601,15772401839),(1603,810742502202212376),(1605,1071953480082833547),(1606,941344690761965702),(1607,136902151077918),(1608,129208119345182),(1609,4722875449006535221265),(1610,128655075131455),(1611,12147966099),(1613,896308694488260742),(1614,4722803382067185049629),(1616,4624946529753759811187359830524064),(1617,564568668182809485254904529056),(1618,1008925627905581208),(1619,1482927),(1620,576519582283063358),(1621,4501415429385480650778),(1623,8929287092249566265450),(1624,463919145969901590),(1625,62126769430560),(1626,130302598029450),(1627,15704481822),(1631,71032620078056829302931594),(1632,130857656164558),(1633,4564091871487704361947860422541448),(1634,133605830647955),(1636,9150657044280012767398),(1637,100060994592831),(1639,8301904116418469838986),(1640,1099011914909589718),(1641,14430101679),(1642,8265069165717538734161),(1644,1053941280395296874),(1645,15101190319),(1646,8928634007625864036374),(1648,1116991675178483832),(1649,124806650757288),(1651,1071963375754666123),(1655,85772310077578),(1656,819740354534367366),(1657,70729835225346106966786186),(1660,4722659249834464370713),(1663,15906259117),(1665,554004880936001568),(1666,824255500577489038),(1668,10470252679),(1670,1026921332368310440),(1671,1026919682631073959),(1674,12214550591),(1675,13624492188),(1677,1089971177462759487),(1678,126456051843135),(1679,129205636825263),(1680,1026919682631073948),(1681,1058446529491222663),(1682,810742502202245148),(1683,1058442130840756359),(1686,11745468563),(1687,1026919682631098536),(1688,106114483200145),(1690,927840490828922958),(1691,355825057190502431),(1693,927820693310414895),(1694,963870386016215063),(1696,1094503367748001970),(1698,1008905284121591904),(1700,564568668108990981562980049041),(1701,133056611483710),(1702,601710797337104825738243391622),(1703,576514084792107040),(1704,279803768687320857308079317017),(1706,9150620988537844391975),(1707,508932599234945041),(1708,47832447107103),(1709,481939042305957930),(1710,3800421126440300699673),(1711,508942496181903392),(1712,7932973744041330139274),(1713,67703387966041202870181902),(1714,8265069139324829949967),(1715,355810761995763743),(1717,878307482668359705),(1719,516143),(1720,16711983320),(1721,123158187950113),(1722,576527827814826015),(1726,123708011569297),(1729,463901001410535438),(1731,67103352950441142543343768),(1732,1076485117055426698),(1734,8781442908838773768327),(1737,601710798849949524909106815110),(1738,8486466160789045043374),(1740,1013428677307007121),(1741,564568668182813981154997411985),(1742,130304208945320),(1744,4501492001575336108111),(1745,1094498968627724434),(1746,1035927981732978822),(1750,68917073730263064254103705),(1752,7121240444704224657556),(1753,1008927826727501980),(1755,508942496181911584),(1758,66528239034471),(1760,70728875710867016419557407),(1761,125904550895649),(1762,616563056637872157411526312093),(1763,2914864812664348262431),(1766,70730425516595134570651674),(1769,1071985917487882413),(1770,1933493),(1771,16242262139),(1772,13724954118120314568756),(1774,66528238903384),(1775,4624946529753612201201024460103825),(1777,8412728729037776109713),(1780,11745337483),(1785,3800470679781707800623),(1789,1071952929924194439),(1790,247725470450499606),(1795,1071952930192629902),(1796,544971292731113504),(1797,8781474434036165386382),(1798,4722875425363813720081),(1800,100061598638130),(1801,1121529913046384852),(1806,1121523315976691881),(1808,4169446095851568226321),(1810,576527827814703135),(1812,7084207325725359611937),(1814,1026921331898392726),(1815,1053965466362183771),(1819,73148645982665661381722284),(1820,105561371533376),(1821,136905507037357),(1824,128656685883470),(1828,130307900293291),(1829,8302034751047320739985),(1830,4464634545523806445655),(1833,85769423413275),(1834,569517707998579937309006938246),(1835,5313238789718943326240),(1836,3948040130970779901981),(1837,129207784693933),(1838,11409784970),(1839,1053912686851022910),(1842,4538426008922107510824),(1844,70376865177688),(1845,963870381855465495),(1846,702640713217318928),(1847,130857454854339),(1851,4169401045560502640672),(1852,128658296496230),(1854,3800425643785433899033),(1856,136355146326136),(1857,544997684231807063),(1859,16309371061),(1861,579410346393877243642778345498),(1866,1067478468093370536),(1867,125356406571176),(1870,8560262142083443261511),(1873,106115154477228),(1874,1053939631262097546),(1875,1044962122311262374),(1882,564568668182777957857818312857),(1884,65289927079803932852248712),(1886,4169428079254035374094),(1887,8634040080387332194393),(1889,8264843959342521901081),(1890,1035907085977919535),(1893,896278453555552273),(1894,1035933474257379361),(1895,1035942827086372998),(1898,14765433011),(1899,8486466157489234174016),(1902,58035080944080237218766879),(1903,35737282281502),(1904,8781677098768578953358),(1905,1053941830285361290),(1912,136353267327054),(1913,136355146375274),(1914,16644055130),(1916,16644055070),(1918,136354877939814),(1919,9150233649832362909775),(1920,8412728729038313152706),(1926,69519949747130600958320682),(1927,8486322008206566809616),(1928,1094500065522024602),(1929,1094481373824262278),(1931,1094501717473943687),(1932,1094481374361133190),(1935,124805107114118),(1936,1040455773166362759),(1938,67707446821768796333260847),(1939,124806516416646),(1941,1026919682362548363),(1947,1035927977369919527),(1949,579413972580698003049355411487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c2b082910489 0x1cac25286e8848b 0x2cdc12287f50f56 0x16542cd82c50b4e) (w 0x41c08784190036 0x69c20988890aa6 0x22409482910caa 0x2246a541a78592)) (q (w 0x1066044823e848b 0x170c252c1bd160d 0x19146494595983a 0x16ee2c6863c8b4f) (w 0x298c35d81ad1e2e 0x375c20982a91422 0x1cdc01280a68bc3 0x1bdc2a988031d7e))) (q (q (w 0xb344e183e71086 0x81c66c81d1059e 0x1f64415864d0c8a 0x375c44484130bc2) (w 0x375c54282ea814f 0x1834667881e87cf 0x154c08383e70e7e 0x2b3c4158645019a)) (q (w 0xf9e6eb88890826 0x80c3268dc70591 0x193444f883e8bcb 0x71410185e50f72) (w 0x222411283e71386 0x29c00d89ef036e 0x1cdc6eb85e10c9a 0xf9e2098552814f)))) (q (q (q (w 0xc3a2a9c64d1b8d 0x193432287af011a 0x179e4448dd68bc3 0x243c32088c70b85) (w 0xb1410b86bb0b1a 0x6e40de8611161a 0x16366eb802b000a 0x9040fb83fb1dc1)) (q (w 0x17ac53c8da28bd7 0x1c00282bb042e 0x43c2c68dd7004a 0x1d2c31f42bb8bce) (w 0x6fc11289a90c1a 0x41c00380050576 0xaee2f3810f0b1a 0x2a142f5c5551d29))) (q (q (w 0x375c2c682bb059e 0x375c567810f0bce 0xfee1fd8d2e8577 0xaee6eb82bb07cd) (w 0xbaa2c6c4871bb9 0x2a140d38e4101b6 0x85c1128553037a 0x1cbc0e2864d0036)) (q (w 0x7cc44480610406 0x375c15d8acf1386 0xfea2a9c0a70c6a 0x7cc10381df1a82) (w 0xfee6eb82bb1386 0x17946eb88890aa6 0x1cbc44483fb0036 0x71405386350c9a))))) (q (q (q (q (w 0x29e6eb82bb1386 0x10fc3038b4b0835 0xc4408e821b053e 0x134c530429f861e) (w 0x1c940b086c08577 0x202a0bcc1790e0e 0x18d44c943fb9c5e 0x1c0221fc511135e)) (q (w 0x36744f780c71bf6 0xfa4038865311d2 0x1b442078d490e8e 0x5b4308860f0dee) (w 0x18fc39b863d02d2 0x20ac0ae8dd709d6 0xfec3dc8b910fb2 0x9c429340c7887e))) (q (q (w 0x145c364840f13de 0x183c45982251d2a 0xbc40b4816d0c22 0x18fc397863d05e6) (w 0x203c3d7808d09d6 0xfec06386350f96 0x31e0ae8dd7087e 0x1847528ca70c19)) (q (w 0xbc418a88dd05e6 0x4a2063c15d018e 0x81404445539996 0x179e51c801a8bcb) (w 0x30222f6c6090bf5 0xadc66845f18b8a 0x18b60038b888c37 0x8f2318c3071109)))) (q (q (q (w 0x17345b1423d8bca 0x190652e8a268bcb 0x79a2cfc33b0b3d 0x237463341e7800e) (w 0x19ce18582368cc7 0xaca33dc30b0475 0x197c70646858612 0xc2e18588588cbf)) (q (w 0x1252346c1c31195 0x144c04444958b9e 0x1a462848ca28a27 0x51220dc54b0835) (w 0x540f64145830e 0x7b60b58688830f 0xf2344c657138d 0x9244c2403d94ba))) (q (q (w 0x18063008a8a8d27 0x22e22d3c3f30b4d 0x196c291404b8096 0xf4608d83d08a47) (w 0xf121facb2507e9 0x3be451043998732 0x196e32d88b8878b 0xdf2197c32f0b3d)) (q (w 0x5b432f437d866e 0x43608689f88b3f 0x12a32fc16b1aa1 0x14a45db404b8112) (w 0x1a8e0de87748d2b 0x1882363cd6f1e19 0x116632284591cca 0x1cfe16c82d30011)))))) (q (q (q (q (q (w 0x1d2e2e780991b19 0x1ee23a6cd890ca9 0x18d441b47519c72 0x2374743860c8ec3) (w 0xfea3b2cdd705e2 0x1dd62908e810b1a 0x65c0e3858d1d01 0x1dd461889ef05d2)) (q (w 0x18143b280a70c9a 0x114c2bf86bb0c12 0x35f428741c79bae 0x15dc01383d7013a) (w 0x7cc0ff86550706 0x8942f58c6113de 0x237435d81c70c7e 0x184417882f300c2))) (q (q (w 0x168c6eb84530afe 0x114c2bf860f05e6 0x24cc28b41c79bae 0x18d43ec43d79d02) (w 0x37741fd45a38f96 0xef460e82f68ecb 0x182431e8a850baa 0x1dd674084531bae)) (q (w 0xcfc31e83bd1509 0x3a023bbc6090b06 0x1dd66eb87751156 0xc3c1bb82990835) (w 0x95c130861f0c42 0x1a1448c8aab0342 0x2f343cb425781fe 0x156c1a8477b8f42)))) (q (q (q (w 0x1df4061845c8efb 0x19f46ec82850002 0x19ac33486870d5a 0x7ac14c82fd035e) (w 0x3564555830f0622 0x7ac22c466981fe 0xc4424582fd0d0f 0x2aac3428669061e)) (q (w 0x1df607f864d0c8a 0xa6410d81eb05fd 0x1a14187821b8622 0x1df414cc0ff1556) (w 0x375c2f1864d0c8a 0x1d440538ab7018e 0x1d7c65b8775038e 0xa6217fc6351052))) (q (q (w 0x1d44063864d0c8a 0x29c55b8cb7038e 0x18d4414875f0efb 0xe4421284ca8f03) (w 0x19fc4c5828509ba 0x7ac33881af08b2 0xc3c18882fb05fa 0x1e0409a8aab0d0a)) (q (w 0x1d7c41487d705fe 0x178c32686450c6a 0x71c3a880c71bae 0x2adc65b80ff0eea) (w 0x95c0e741af814e 0x4061845d0692 0x19e42408607050a 0x19bc22c86ad0cfe))))) (q (q (q (q (w 0xc440f5866b0ce2 0x2aac34282fb05fa 0x20343a980ff0bc2 0x178c322864d027e) (w 0x29c55b80c71bae 0x32dc3ba81c70ea2 0x19343228299035e 0x32dc0e38751018e)) (q (w 0x20343a980a7156e 0x1d4c3be42ff835e 0xc421c8c1af101a 0xbf4334848b0d0e) (w 0x4fc2f08aab0d0a 0x1d4c40682ff0722 0x1d4465b80ff035e 0x19140e38775156e))) (q (q (w 0x375c2f180a70c9a 0x2cfc1fd41af818e 0x10f420d8d4f1966 0x1aec30385590652) (w 0x181433585fd0d5a 0x178c312862103de 0x375c05381af0162 0x1914063864d0622)) (q (w 0x191418782fb05fa 0x191473480c70c9a 0x32cc00081ce838f 0x19bc20d86670cf2) (w 0xddc0f782fb05fa 0xac418783110a96 0xaba000c6850c3e 0x199c3378cb315ca)))) (q (q (q (w 0x152c1bb81ef0836 0x430f80f901f6 0xc3c17e82fb0622 0x21dc07c82848003) (w 0x19f433881eb0d0a 0x10ec30386a70d52 0xbec17e80010a9e 0x19142ac830f0622)) (q (w 0x31c6eb85e30c9a 0x60e380a7156e 0x3e630f857d12e9 0x17f43028e790c8a) (w 0x66eb80010d76 0x68c0d088770e85 0x665b80a70002 0x3ee38b86350e1d))) (q (q (w 0x6866eb8f270c05 0x10bc380813b05e5 0x29c0d780b10342 0x89431f41a19bae) (w 0xfbc4ba41a3842e 0x73e2628bd8838f 0x1ec04883c90da2 0x31ba0f5c6350c8a)) (q (w 0x5120f7c64d04aa 0x2a5419f86d10772 0xbc1a0835b03de 0x145c084803903d6) (w 0x71c6ee847d092e 0x39040e986350fb2 0x2afc368414599a6 0x14244ba8c1d0b4e))))))) (q (q (q (q (q (q (w 0x334c720814507f6 0x16dc30286110012 0x81c179863f0c7a 0x239c04780c70346) (w 0x375c05381af0162 0x3ec31a81a1000a 0x5161788001196e 0x145c24b852312e9)) (q (w 0x13ac15b837d07f6 0x1f640d0814515f6 0x239c063864d0c6a 0x29c6eb81af0162) (w 0x145a0a2c00101f6 0x13ac1be83fb07a2 0x6863e584d315f6 0x33e4342821b0561))) (q (q (w 0x11f453041a381e6 0xd7c0d08479038f 0x18646eb88e70a1a 0x68c28b810901f6) (w 0x32dc0a28753101a 0x19340638001156e 0x29c0d780b10c8a 0x181407c8e788343)) (q (w 0x191453c85fd1e42 0x375c05381af0162 0x12441c984de81f3 0x2f643b488fb07d6) (w 0x24458e86c907f6 0xbc407c807b004e 0xc4412a81091026 0x68c28b81a11c82)))) (q (q (q (w 0x51455b8753101a 0x6bc0588001196e 0x1914063864d014e 0x6c681897481f3) (w 0x31e32680c701f2 0x51406388b305e5 0xfea000c00101f6 0x238c28b80c7934a)) (q (w 0x18fc1128c6111b6 0x1aec3028a0b0042 0x33bc2178cc50bfe 0x6bc05888b30eaa) (w 0xbcc03080a71bae 0x3e6000875105e2 0x306c5198605018d 0x258c4d240c78ca6))) (q (q (w 0x238c32a83fb056e 0x375c28b8d09018e 0xb4c0c4860c818f 0x1c0638b0301f7) (w 0x6bc05888e701f2 0xbcc17880a71bae 0x3422063c0010ea2 0x89446d40f981f6)) (q (w 0x1aec50580210c7e 0x3e4380842f198a 0x6bc05888e71ac2 0xbcc0308dd7014e) (w 0xfea07cc7d905e2 0x18fc4d28c6111c6 0x1aec3028a0b0042 0x10bc0668cc50bfe))))) (q (q (q (q (w 0x375c0d780b10e02 0xbc41798061014e 0x31c31a80f90a2e 0x1da20a2c0010ea2) (w 0x64436883fb092e 0x191465b8d09031a 0x8944f78cd31c82 0x18d407c851705e6)) (q (w 0xbc43068145018e 0x2c447380010ea2 0x18446eb80a7035e 0x334c010863d0c7e) (w 0x18d407c82e913de 0x2c46eb8751018e 0x430c80a7035e 0x28942778ba48003))) (q (q (w 0x1ddc47e849b0942 0x23d430483270d76 0x239c04780011d02 0x375c05381af0162) (w 0x31e0c885308003 0x3e6481820507b9 0x1b4a0a2ceff0005 0x22e20d0c6d70cae)) (q (w 0x9242df81a3996e 0x148431f82c11772 0x7ae07c8ef907ba 0x1d8c24780f50d39) (w 0x195c0d086f9105a 0x6640cb82c901eb 0xb220f7c1eb01f2 0x3e40cc8511028a)))) (q (q (q (w 0x20540f7c1ef040b 0x18e210dc657100a 0x155c2aa88330042 0xc448883e850b) (w 0x3e428882c90007 0x211217dc657102a 0x86c28482fb0526 0x195c07c82c90786)) (q (w 0x3141418b028437 0x136c4f480ef01b2 0x4341a2834d09fe 0x29646418efd00fa) (w 0xf2454a88050a12 0x1c64416876303de 0x3bd40d08e530df2 0x6440cb82c90786))) (q (q (w 0x195c0f580f90332 0x3bd203ec2050436 0xb2432b807d0006 0x2022001c0f90a22) (w 0x18fc77e80211612 0xb1c67085bf1506 0x14440a283c30582 0x38847798a73071e)) (q (w 0x1b5c40c82c9108e 0x3e400181eb0332 0x1f45f9833c80fb 0xb244238e211de6) (w 0x206407c81990dae 0x3e2001c1eb0006 0x1f600183dd074a 0x234428482c716dd)))))) (q (q (q (q (q (w 0xc1ee80f90a42 0x115203ec07d0b7e 0xc1ee807d00ca 0x29a03ec2c101f2) (w 0x1f422a80a78522 0x31607c800307ba 0x1f40628dd708a9 0xe07c800307ba)) (q (w 0x22c35e821f07b9 0x7ac16480030102 0x2040d080f90332 0xb240cc81eb0006) (w 0x237474b400381f2 0x32fc660800e80fb 0x18345fb8314818b 0x3a8c00182c1037e))) (q (q (w 0x3af440840038582 0x3663fd86c9102a 0x1dfa062c6530189 0x230c27183150c2e) (w 0x5140198ef281df 0x3e677a81a11df2 0x177c2ee855b1df9 0x16c45a682390b6e)) (q (w 0x2a54339838f0406 0x43613183f314e6 0x1bba001c2cb0005 0x28ba0f5ca491d86) (w 0x1bfc2868a4909b2 0x7be39785090e62 0x29d2102c95d07f1 0x3b5408b421b83be)))) (q (q (q (w 0x8161028c3a843f 0xa4e0ae81531709 0xb063298a15080d 0x11dc013802d1dc1) (w 0x3694478402d8212 0xb1e10786530cee 0xb260ae89bf169d 0x17940fd89151a99)) (q (w 0x194c6c942cb83aa 0xbf624b8bcc85f7 0x145c74089751c82 0xcfc1028b9485ff) (w 0x194c60f82fb018a 0xa444918b0b0a1a 0x240c17f88b885f7 0x339a17fc5090a1a))) (q (q (w 0x924198821d17c6 0x178c44d82fb05fe 0xb2414a89230ca6 0xc841c3421d8522) (w 0x142410e832d064a 0xa5414881111616 0x26f43138476843b 0x194c19283211cde)) (q (w 0x2e3c2a482e085f7 0x248c70e81170ca6 0xa54148811105f6 0x1d742a485c085ff) (w 0x119423485fb0c52 0x387408b82fb05fe 0x248c3298111043a 0x67a10ec2950522))))) (q (q (q (q (w 0x1144593819f808e 0xb7444d846f1e56 0x14240c28e6f0ade 0x45c2548653109a) (w 0x17ec31489231c3a 0xa8c0cf42fb843a 0x226c2a48f2b164e 0x45c17d832508d6)) (q (w 0x194c70e884d0952 0x8740c289231616 0x15245fc419f8a12 0x61432980110cee) (w 0x226a17dc1170a12 0x248c32982fb15f2 0x614165819f043a 0x67e2848653043a))) (q (q (w 0x8762f281fb16e5 0x45c72d8b2704b5 0x194c0c2820f043a 0x1d5c28687eb1246) (w 0x96e14a8509033e 0x315c12d896d0ddd 0x14240cf87310f2e 0xab20cfc2910506)) (q (w 0x1cc43cb86ef01e6 0x714079866484b7 0x2da165c6530af2 0x1afc38282fb80de) (w 0x1e7c1f283f11cb2 0x954101834f0b72 0x1e543c882390476 0x143416587910a32)))) (q (q (q (w 0x194c2bc81c50522 0xf9417d86b48597 0x39641e488fb0db2 0x80c1a786f7072e) (w 0x22c11c823b04aa 0x1416586ed0dd2 0x45c12d801f175a 0x15e40e2892303b6)) (q (w 0x61400d865306c6 0xa440cf8f2114d6 0x7e28685090506 0x10b465b89011171) (w 0x67c7908a6b003e 0x33fc31f401f8a12 0x15e40fa8d0f033f 0x7c30184690ade))) (q (q (w 0x7e49182b70ca6 0x96e21782950c05 0x724165c0f30d09 0x1c006809c85f7) (w 0x3a4064828885ff 0x6fc30682f48193 0xc3e00182ea8513 0x2892194c6510f7d)) (q (w 0x32a43d5433d856e 0x18f21a2c7b90f5e 0x4200434d856e 0x14342848185040a) (w 0xb641a685f70ca6 0xdde12d8b02869f 0x1edc3df8c2b0dc5 0x218c53043878f62)))))))) (q (q (q (q (q (q (q (w 0xe1c65988471172 0xb244e943918112 0xe9600088b88727 0x2241c8801b040a) (w 0xe4c39843d18662 0x1ce21c9c3d10592 0x1cd439e86db154e 0x265443043d18e62)) (q (w 0x73c53943dd9bba 0x206436b82ef1aea 0xf4448183dd0f4a 0x211c4318ddc839f) (w 0x20bec17d039e 0x315c45c833f0b7a 0x240c20b817d071a 0x202c1df87ea839f))) (q (q (w 0x7fc0fe81ce877f 0x18fc1c989bf031a 0x1424329834f06ee 0xa1400f8b0b056e) (w 0xc9419e850d0bc6 0xd342fb860508d2 0x73c0f989c2839f 0x2c3c19f41cf88d6)) (q (w 0x35321a6c32106f2 0x14243298185005a 0x180c28685e3050a 0x170c10a82c0805b) (w 0xd3e00283690666 0x5f44108cd5077d 0xd3401680b7178e 0x7c58582b70a12)))) (q (q (q (w 0x17ec30289e5067a 0x3b84535801b0642 0x14342f182850ca6 0xcfc1e085bd0c06) (w 0xd3c44d835b004e 0xa1400f8b0b0642 0x9e301850d0bc6 0xf440be8a7f0f2d)) (q (w 0xb60768cef031a 0x5f63cb8a410ddd 0x29fc3ca84f50e09 0x105c56b81ef02fa) (w 0x16f419f838d07ca 0x240c01682f5042e 0xa1458582b70a12 0x3b400f850d0bc6))) (q (q (w 0x319419e82e5137e 0xa0c329800b0212 0x17ec4f286050c06 0x1d12016c02708ee) (w 0x96c016869714fe 0x3b44f286030506 0x442016c02708ee 0xb40028677030a)) (q (w 0x7f431f802708ee 0x14240fb81f303fe 0x27940db825b056e 0xc043804027839e) (w 0x1d5c3aa874f18a6 0x96c284850d0d66 0x2082016c9e5067a 0x290437c41cf9966))))) (q (q (q (q (w 0xc0655b88b885cb 0xd363a88c6f07f5 0x4f46848011058d 0xb622f802c858f) (w 0x211a1a7c7651171 0xd3c3fc8825179a 0x142404483310e22 0x81419e860508fa)) (q (w 0x117c2fd86530a1a 0x6dc46d434f804e 0x9541a688b886ef 0xd365bc83310112) (w 0x23c4176812b02ad 0x21a404883c1069a 0x2c01c81d3005e 0xddc1a78de9005a))) (q (q (w 0x119c2f182850a12 0x9c22f860308ca 0x143410282b70c7e 0xccc2e1402d8ca6) (w 0x194c102802d0982 0xcf458585090a1a 0xadc31f8027036e 0x6141498390805b)) (q (w 0x3cc4ee40398036 0x18843d2883d0dfa 0xbc04f818d03de 0xbb401c89bf03e6) (w 0x240c2e182c11496 0x119c23e81b70a1a 0x17ec302828308ca 0xadc31f801f13ca)))) (q (q (q (w 0x117c3018a6b0036 0xe24199832d0192 0x2c2c01681850982 0x9e0138509067a) (w 0x1c72016c29105cd 0x24746a28ce10002 0x614016819f018a 0x18fc11481e8805b)) (q (w 0x3a5c0cf82070522 0xa1419e8027005a 0x143432985e3003e 0xe8200fc2b70a12) (w 0x8ac02a85b1076a 0xb60c282e0804f 0x7c15b85f50c79 0x27e30682f08073))) (q (q (w 0x67a064cdcd1015 0x7c67182b70072 0x55e21086ee8073 0x74e138865316b9) (w 0x36da0f7c8691d71 0x150a142c7250662 0xadc31e863f0bea 0x7dc4764293803e)) (q (w 0x9840ab8796867b 0x55e39887b11042 0xa121a6cd650e61 0x16dc533428584c2) (w 0x1aec0ec89c2869f 0xe2601c801f0526 0x11bc1c8c1ff0aed 0xe432981d90712)))))) (q (q (q (q (q (w 0xe2600f82930d76 0x322c4af889b0749 0xc9c32981f703fe 0xe40ea83310112) (w 0xe4e00f82930d76 0x1ee20abc08902ad 0x39da1d0c7af0abe 0x55c1d083b58662)) (q (w 0x27ba1dfc50901fa 0x356c11882ad0506 0x1be43d080f30842 0xefc39c8815107e) (w 0xe40db85390742 0x55c00f82930112 0xe4c0c283310036 0x1ba201cc5090712))) (q (q (w 0x1e443d587f50bde 0x22428680390e56 0x6c28481850712 0xed201cc3310726) (w 0x14241a68bd701fa 0x22c3fa41578a1a 0xe40ab82318e72 0x14341c981850036)) (q (w 0x325201cc3310a12 0x4840948d151b42 0x17d430485b70002 0xadc284863d0c7e) (w 0xa4c01c80030a72 0xadc582401f803e 0xaa431e4039803e 0x7245ce8e7882af)))) (q (q (q (w 0x21c15e4293838a 0x22fc46682f506a6 0x17dc31d88dd183a 0x138c0108039064a) (w 0xab600084eb09ce 0x114c092835d08e1 0xaf62fb863c856f 0x3a021aec0650002)) (q (w 0x168c78084a1038e 0x203c31a882a838f 0x8415682b68713 0x194000828d003e) (w 0x18fc156c389038e 0x11c41bc8ab4856f 0xd74146801f0a5e 0xab429782b70772))) (q (q (w 0xa3400f85a3038e 0x71e1c480650002 0xab60e487611271 0x19342e882930035) (w 0x1940008291156e 0x17dc3458474856f 0x7c141864d0c7a 0x41488ab7051a)) (q (w 0x17e4305435d80ca 0x259412943938d76 0x2641af84948743 0x168c1d0820f1136) (w 0x4146801f052a 0x1934157435f80ca 0x41488ab70506 0x173c1af43a180ca))))) (q (q (q (q (w 0xe840e282930036 0x19341ae80210726 0x1940008291156e 0xa3400f86548527) (w 0xa4a00fc0650002 0x71c1fd8975010a 0xb644df40859c82 0x230c31e81170c12)) (q (w 0xa44146815d087e 0xa4e1c480650002 0x414882ad156d 0xa4c04242ad80ca) (w 0x71c1fd80650042 0x173c35d82b6810b 0xe8400f80850b96 0x16b42f585b4803f))) (q (q (w 0x16b41d88114810b 0x45629a86530a6e 0x71e3dd83ef0f55 0xa4e20982171111) (w 0xade136827117cd 0xf821aec003137d 0x2aea1afcdc50822 0x29c46cc84ad0d8a)) (q (w 0x3841d443898a16 0x24401b84b68727 0x12ac4e889a08743 0x10346ef43a989d6) (w 0xed655f86911346 0xee63998729117d 0x1cea1dfc89118a1 0x2fcc07743dd8ad2)))) (q (q (q (w 0xf860de802101df 0x1eec3db89950f7d 0x4921f8c0890622 0x201a203c7c70a12) (w 0xe5c65744179662 0x14f417a441b871e 0x10961558b068843 0xc44094841b0841)) (q (w 0x1e8c16886fb02ea 0x6f404487bd084a 0x106c00184a48837 0x194269822104aa) (w 0x8a4542871b102e 0xc4220dc15509d6 0x10863d780890662 0x95437687af02ea))) (q (q (w 0x28620bac00305a2 0x134c11081750846 0x8a4542815500ca 0xbc42118ad882eb) (w 0x13ac11081750e1e 0x55431d860500ca 0x106c2528229150a 0x5d61148a850442)) (q (w 0x2c4001844f0f59 0x5d405880030662 0xc4c1ef417584aa 0x2bf445f83790a6a) (w 0x5d42298509080e 0x138c11481bf150a 0x845fa417582aa 0x23bc23c88bf06a6))))))) (q (q (q (q (q (q (w 0x6f44d489370216 0x3ba085c509037e 0x297445d40ef837a 0xc4c17480ef0042) (w 0x8a40df810b0006 0x3be284817502aa 0x230a085c6430f29 0xc474e4155832e)) (q (w 0x2f04054896b0af6 0x204018c26907e6 0x1cbc28e851f102a 0x2343d7850b0fd2) (w 0x1f2c40788bf09d6 0x23604684208153 0x149c03c8d2d0365 0x2ec05e877900a6))) (q (q (w 0x2054046825504c2 0x1ebc290851f09ce 0x2a4364804109d6 0x2363e5880f117e) (w 0xf72054c2a7025d 0x24da203c3310112 0x88c542841b9112 0x2f40298079196a)) (q (w 0x88420d44218176 0x7dc690441b82ea 0x10b60668b02884b 0x106c21280a9051a) (w 0x139c27584070842 0x23428e85210a3e 0x17fc1ee44078e66 0x32cc5f6878287bb)))) (q (q (q (w 0x106e0b18b77084e 0x10864d58751099d 0x2834210841b122d 0x32d4111812d0b62) (w 0x14c05684d100f2 0x13ac269850b0ca6 0x25240a4407989ce 0xbc2056c1f70262)) (q (w 0x28a0a4c2f5010e 0x3494003800d04da 0x522051c0a91162 0x234c1794223860a) (w 0x8c11182c30542 0xeaa051c1f70146 0x8c08c80cf0bfe 0x2a416182a10552))) (q (q (w 0x22428e85210a12 0x17c26842238662 0x17c6e9842080bf 0x102c3d58b010452) (w 0x2b40518223060a 0x1e405e825503ee 0x134c284850b0ca6 0x148428f84e309d6)) (q (w 0x23419880890a3a 0x17e19b832d080e 0x3c45882c30231 0x89c2838005001a) (w 0x17c05a80bb03ee 0x139c27184eb0a12 0xcdc28e85210a3e 0x28c20587a880bf))))) (q (q (q (q (w 0x13ac284850b117e 0x22428e852109c6 0x95402f84070662 0x1c4c20587b48147) (w 0x22427582550146 0x317a051c4070662 0x32d4384887b026a 0x2f40298079025a)) (q (w 0x13ac26986530146 0x101c04685210a3e 0x2f942b4883280a7 0x2ec2838011117e) (w 0x142402f8053016a 0x148428f84e709d6 0x14e04683310112 0x17e0dd81bf0501))) (q (q (w 0x2ddc3ec80af04f9 0x4d419383230f86 0x954044840a80f3 0xd9c60340a38662) (w 0x15a454a87bd0177 0x1b043dd83f31e76 0x224284812d0146 0x23402984eb00f2)) (q (w 0x1e628584d30662 0x22fc04080310e31 0x1c2438587070d6e 0x5e428e850b00f2) (w 0x147c029805f09d6 0x2f9c34f82e28063 0x10b40fb82a10572 0x22c41828b7480f3)))) (q (q (q (w 0xc40fb80790152 0x148427184eb00be 0xbca018c0530a3a 0x4bc05482a3123e) (w 0xa0c15c89f280bf 0xcc402f80ed085a 0x13ac28e852109c6 0x1ef405d8b9e80f3)) (q (w 0x3cec3dd856907e6 0x14243d486c10f56 0x6c275808909a6 0x395a051c50b0662) (w 0xcc400d81790112 0x14b2051c4eb0146 0x83c46e805f19de 0x28c128824f040e))) (q (q (w 0x138c329803100f2 0x14c046851d0a42 0xae417c403189d6 0x46404e805b00ba) (w 0xc417f88b10046 0x13ac284850b00a6 0xc628e852109c6 0x14e3d487b5117d)) (q (w 0x13ac3898709117d 0x17e042818680bb 0x17203cc5690d49 0x1041dc805302c6) (w 0x2f72042c4eb02f2 0x7040df8be50ad2 0x18bc171409d8a12 0xbd403c847b1c26)))))) (q (q (q (q (q (w 0xc9c0088015027a 0xfc01b809d117e 0x22427184eb0a12 0x1e604680310662) (w 0x39bc3ea8ebd112d 0x11c00b82010102 0x4400a87c70f86 0x142428586530016)) (q (w 0x2ee1dc84e709c6 0x2ec45f81bb0139 0x234198808900f2 0x6cc69040798062) (w 0x34b405140bb836a 0x2ec020808d1a42 0xcb419b80430076 0x61e275803100f2))) (q (q (w 0xaa405182651835 0x13ac05d818716ea 0x21404683310112 0x1040218337065a) (w 0x2ee01880790076 0x28a0c3c2a11605 0xcb4046865311be 0x10c690803b0082)) (q (w 0xc403c833709d6 0x129447e82e28147 0x348410580a30367 0x13ac05d800d030e) (w 0xe2c02183370a3a 0x8ca051c03100f2 0x82c0d982d11666 0x340c381271a42)))) (q (q (q (w 0x10c19b851d09d6 0x142c01880790716 0x34b442d801a8177 0xaa42ea83dc824f) (w 0x49c5f3828b1292 0x21404683310112 0x10435c85090086 0xec05180bb0d2e)) (q (w 0x301a021c03100f2 0x15a454a87bd10ce 0x1c9479d87bb07e6 0xdfc02186c10f56) (w 0xc403c838b0082 0x142c0448331011a 0xc627584d30a12 0x142c06284bd0629))) (q (q (w 0xc429082d905a6 0x24941568d748087 0xc545e3857704aa 0x235400d81e5025a) (w 0x114290850b0ca6 0x13ac07880a50006 0x1e601d837f0062 0x4c39f81191161)) (q (w 0xfcc21340858006 0xe341a0812d152a 0x147c269804300f2 0x22fc01882d90a3a) (w 0x2f2c47b89748087 0x8a431d88b912ee 0x162c18a860d04aa 0xe2c16e8085025a))))) (q (q (q (q (w 0x13ac28480430af6 0xb4c022851d09c6 0x22fc290803105b2 0x2aac141809e8087) (w 0x2c40428b590d7e 0x72436740798006 0x6c0f285770d0a 0x1afc36680ff11aa)) (q (w 0xe2c020803b06fe 0x13ac329804300f2 0xb4c022851d09c6 0xb6428480030162) (w 0xee45f85210062 0x31469a8e8b086d 0xe3c6e98ef28083 0x3bd418a84cf16ee))) (q (q (w 0x19140d28041025a 0x134c28586530076 0x148401882d905a6 0x4c4144807c8077) (w 0x35c425f809c8083 0x10401d81bf101e 0x11428e852105b2 0x17a01dc03105a6)) (q (w 0xc8c3e587c305b2 0x142c329803b064e 0xc416984eb09a6 0x1cd41df89768077) (w 0xfcc11485030c76 0x1ce416e8315178e 0x23545ac801b0d72 0x1cbc39582d917ce)))) (q (q (q (w 0x11416980b10076 0x142428580310006 0x5d44df40318a42 0xee00181bd062a) (w 0x26fa020cef91171 0xc5f3804385b6 0x123c2bf8cdc80bf 0xb5415082a90e7a)) (q (w 0x2c439786db00be 0x313202fc003088a 0x1dac1a584cf0686 0x1d9c3d186fb091e) (w 0x84c21187f71062 0x17c00180b109a6 0x148428e80310076 0x1e6032850b0a12))) (q (q (w 0x19403c885f1091 0xb5400180b109a6 0xc5428481c1015a 0xaa4150857f0a42) (w 0x107456e40798a12 0x21600180b10bfe 0x21440b8ef50399 0x1e43ca88190dda)) (q (w 0x2c416a82a10552 0xc401d805f0006 0x17e28485210a3a 0xc402f80030085) (w 0xec02f807d0a42 0x10e018851d0a42 0x6a02fc0650802 0x1c94198833d1dbe))))))))) (q (q (q (q (q (q (q (q (w 0x13ac0218031170a 0x142c02180890d26 0x1b6c479872c80f3 0x162447e4085888a) (w 0xd9c5fd8084811b 0x23439e80790d26 0xc402180890a3a 0x142c284872d0e52)) (q (w 0x9c11640798772 0x16fc537820d097a 0x68c013c50b0ca6 0x2dbc02183310112) (w 0x142402f8be500f2 0x2242d188b880f3 0x2241eb88b8811b 0x221c70986050662))) (q (q (w 0xc4021805f004e 0x23f204ec50909c6 0x27435d82eb0b06 0x9c04688bf0a3a) (w 0xc4021833116de 0x276284805f17ca 0x27405880a70801 0x2f945b78043004e)) (q (w 0x22fa013c05f0a12 0x18244ef409d8b06 0x10c406789c2813f 0x2051ca3b03b2) (w 0x22e455580a58506 0x1d4402540ad8216 0x6c40e98a9e8097 0x167c659801b041e)))) (q (q (q (w 0x394c5b582f50096 0x2c404680ad0262 0x2e14198808909a6 0x10b40e882be8097) (w 0x4b402582910526 0x10c01884eb0a12 0x17c01381b700f2 0x2c0c2a081e68097)) (q (w 0x142c31b8115085a 0x1474290851f09d6 0x12c013805f067a 0x28ec0518d9480f3) (w 0x138c284833d00f2 0x1e6025802700be 0x1e2051c48f1cf9 0xa7a03cc05f0522))) (q (q (w 0xd2460383430eb6 0x39a4499845b0c4a 0x90a056c089091e 0x1efc42387a504ca) (w 0x2c404480ad0fca 0x1be41328180815b 0x2ee04486e70dc6 0x194c1b3854115f1)) (q (w 0x17c04f850917ca 0x316013804b0a3a 0x111406280ad0175 0x27c025812d00f2) (w 0x142402f85e3004e 0x10c5c283310a3a 0x16ea013c4eb0062 0x2241d580318c22))))) (q (q (q (q (w 0x142401380430662 0x10e2f183aa804f 0x3522025c1630f51 0x12c384405f881e) (w 0xba2025c17900be 0x1e6013800302aa 0xe72056c1c51879 0x28941ae40bb8006)) (q (w 0x3160138b050322 0x1a02078c09f0899 0xf7a085c8d1043e 0x9c4688ae101e2) (w 0x9c315863c822b 0x2b8408582db022a 0x2fc42004115804e 0x19432982050a8a))) (q (q (w 0x49c1ff801a824f 0x55628580270216 0x5520c0c00306ad 0x55601381810662) (w 0x19cc07a8263108d 0x3be40d08ef5028a 0x65c0cc8bc71172 0x11430680b10036)) (q (w 0x55410183df0006 0x142c288810b024e 0x454032802711a2 0x1be207ac12d0a12) (w 0x55c07a412780be 0x165c41f40f5804e 0x3e41d54145902a 0x26c76a89ef1afa)))) (q (q (q (w 0x4b407a83df008a 0x3d608a80270a22 0xe42046c3310119 0x131c22e415583b2) (w 0x22b476b41579a6e 0xfe400d41818682 0x17a0c3c07b17ae 0x2e140bc804b0e52)) (q (w 0x3b5c2c388668097 0xcc40c3405f8682 0x24cc6a486e2830f 0xf2c4b583e50d82) (w 0x1eac28487ad0112 0xcfc02f87a90a16 0x18fc2de81870f76 0x1844085860f0c0a))) (q (q (w 0x3d428587a90c7a 0x1efc284802711a2 0x2241988345022a 0xbfc529405f8a16) (w 0x29fc1c186770506 0x35f41bb80c503e6 0x184408588d10a16 0x3fc01380f50c7a)) (q (w 0x31628480030162 0x29fa0c3c2770931 0x3fc06289ef0506 0x31628480030162) (w 0x4540628cb70081 0x6441ae40c5808a 0x1844085811505b2 0x69601380f50c7a)))))) (q (q (q (q (q (w 0x3143918dc10f29 0x184408581870006 0x4b401380f50c7a 0x1afc08687a0818b) (w 0xbc42fa8456821b 0x72453d8ec48367 0x194c08686730cf6 0x31441e2410d8006)) (q (w 0x6cc10185a5021a 0x1644220801b178e 0x61c09681a5018a 0x142c3298003008a) (w 0x1844085863f022a 0x11601380f50c7a 0x314439c8c690e69 0x10b443a40c58e7a))) (q (q (w 0x72412b410d8522 0x8ec13088470f42 0x22c08680b1046e 0x224284804b018a) (w 0x1b1a025c12d0662 0x61e0458baf0ab2 0x2ebc42382570f41 0x22c1988089030e)) (q (w 0x1f7409386d2830f 0x61c0b68169175e 0x1424058812d0116 0xcc4108801b018a) (w 0x17c2c885bd0406 0x18f4302860f008a 0x45407a863f0b6e 0x2b3a062c02711a2)))) (q (q (q (w 0x12c0628291032a 0x80c10885a50036 0x16dc08a88d10a12 0x1844085860f0c0a) (w 0x17c19880f50c7a 0x18fc2de8591008a 0x17d4160404b804e 0x18f4285804b05e2)) (q (w 0x1412025c0f5004e 0x39ac15840c58c6a 0x68c19880c50f2a 0x1e7a062c3310112) (w 0x2c406287371556 0x1b440b68298818b 0x1cdc414875f0f3e 0x14ec31a80d8822b))) (q (q (w 0x1ec08a80890602 0x7c41638253027e 0x6c478821d04e2 0x224329812d018a) (w 0x2dd428480b10662 0x17d417a82f10506 0x42c046805f05e2 0x12c013863d0c22)) (q (w 0x1b2206cc0f5008a 0x324a08ac6d10b2e 0x4b40a2811507e6 0x22417683a4822b) (w 0x364022804b0662 0x83c0e981aa824f 0x7e40ae8cb2830f 0x16dc2e181450782))))) (q (q (q (q (w 0x2b0409683310036 0x183c31f840f030e 0x1844085808d00be 0x12c01388d10c7a) (w 0x2dac06c8203008a 0x45409382f301ea 0x18fc2db80d90406 0x12c013805f0112)) (q (w 0x7dc632405f808a 0x21d4149810d1e32 0x12c046805f0522 0x18f4308810b008a) (w 0x116013865301ea 0x1140cf8291017d 0x1614046404b804e 0x194c5f6824f0292))) (q (q (w 0x18fc1128229146e 0x31202fc045004e 0x1f44512801b00f2 0x28dc1f485090b2a) (w 0x9c31f819f0506 0x9e025805f008a 0xc19880030489 0xc2004045946e)) (q (w 0x4a403280ba8097 0x16ba03cc3c300bf 0x16fc106854507ea 0x2fe1f4802714b2) (w 0x1544d3817508fd 0x4f41f481bf0022 0x1744696820705ea 0x6f40138bf50caa)))) (q (q (q (w 0x1e405f804509d6 0x195468285d0818b 0x89472e82f500b6 0x2fc03c80c50452) (w 0x16e013804509d6 0x1fa2062c9a31595 0x1e0a06cc12909c2 0x108c2b483030992)) (q (w 0x19542e6806509a6 0x1e405f80d9004e 0x11402d80030112 0xa427e87ac817f) (w 0x9c32a85cd017e 0x19420f800300b6 0x16c01386550b9a 0x14143bc40bf8006))) (q (q (w 0x19542e68065017e 0x2fe001805b004e 0x2243b98e250e51 0x31445f40f58006) (w 0x173406c80bf01ea 0x9c03c805b0caa 0xfa40018089037e 0x13e2022c04500ca)) (q (w 0x104c5678561044a 0x9c02286551112 0x31d455e8534808b 0xd4433a866c80b7) (w 0x10e414d803501be 0x2b74061811d023e 0x3cc5208019091e 0xa343064019891e))))))) (q (q (q (q (q (q (w 0x201ac2f305ea 0x2c4a05fcdd7051a 0xe41ac8c770c82 0x2ab2061c5c50a82) (w 0x36cc2fd40c589da 0xf4c39e40d98c7a 0x2aac46b844881bf 0x2a4206fc0b101be)) (q (w 0x3d63d087a511ae 0x2aac39e88eb0e71 0x2c406f887101ea 0x4cc3cb40df9206) (w 0x2c414180df01eb 0x42e2e28c0481bf 0x1952086c89b1669 0x4762e481158072))) (q (q (w 0x45a08fc03900c9 0x18242bf8b6705b6 0x4ce68682be824f 0x5165b08c77067d) (w 0x3f20bac5cb08c1 0xf0c20c41878006 0xc285823c832b 0x6961e1823e8347)) (q (w 0x6c0d181a70755 0xc04483c30252 0x6ce04c8d228347 0x68e00187490346) (w 0x68c00187510329 0x7f414382ea832b 0xc01782bf006e 0x6d62e78aae8347)))) (q (q (q (w 0x17a0e6c00316f1 0x1ce202fc3c3034e 0x1920e8c6d300fe 0x4a405d80a7814e) (w 0x3b8c18740bb8786 0xc1b081551352 0x142c0c28653000a 0xc04489f682ab)) (q (w 0x7340028007032a 0x2ec0d983c30252 0x222202fc05f0a16 0xac04983db0b56) (w 0xf9422481ce8057 0x61c63e86bb0056 0xa4428581851b46 0x6540018089034e))) (q (q (w 0x6c02f8005000e 0x1cf2015c3c30252 0xac03c40bb83da 0x5d40ff8abc8057) (w 0x1a442241758056 0x31f408580650dba 0x5d4498850b02aa 0xd8460081a301da)) (q (w 0x4a400d802b03c6 0x1400381950786 0x4ca015c05f0126 0x142c48989510676) (w 0x382c6938bc9081a 0x173c70381dd04a2 0x29c45c40698126 0x4a401581dd1a4e))))) (q (q (q (q (w 0x17c00180890786 0x1e2099c2d10057 0x29c28240798522 0xc178820d02ab) (w 0xb3c162800900f2 0xac1e181290036 0x155c50883de8057 0xae001802b0aa2)) (q (w 0x1a412a81870621 0xac2e781dd04a2 0x4a402f80930266 0x65400180890786) (w 0x249a015c005000e 0x287202fc02b021e 0x14340d340698a1a 0x17e1e1805f0056))) (q (q (w 0x2b3a03cc3fd0891 0xa444f28da301a6 0x79c10882f08127 0x24c2a082910196) (w 0x2ec40c40cb8072 0x2ee40488250dfa 0xa4400080cb159d 0x6b2065c3c3034e)) (q (w 0xe404980cb11d2 0x17c1e181a70522 0x25c42740cb80ca 0x370c3da4133800a) (w 0x1d240b186b082eb 0x6560138746830f 0x15c40d1c1ff1991 0x7362be86608367)))) (q (q (q (w 0x73e2998dad0a61 0x1bba0eeca5b1605 0xed20f3c797125e 0xbbc3d141f9831e) (w 0x22e4100c3310006 0xbd4101830a8417 0x34439d878704c6 0x30a2068c8450daa)) (q (w 0x80415842138326 0xc3d186fb01e6 0x1cec14180d10426 0x344150829681a3) (w 0x8041d540d18006 0x14c44f389a68427 0x88e16a860c843f 0x66439d8d570da9))) (q (q (w 0x208c17882030446 0x84c32b89711092 0x1e1c42280d11066 0x8ce4b8821281a3) (w 0x107a056c3410159 0x2c1a068c06501a2 0x8de0018211194e 0x73a105cdd70415)) (q (w 0x19520e7c50b032e 0x8cc411423d804e 0x6dc0f44243804e 0x1952122c5c3183a) (w 0x95e06885cd0486 0x34432b85131091 0x198a132c2331046 0x205a13ec7e10d1e)))))) (q (q (q (q (q (w 0x2122019c73b0066 0x21141228657026e 0x1fdc2e788cd080a 0x66436a820b0066) (w 0x208c06887e11066 0x210415582570466 0x9f418a827d07ca 0xce6eb8201073a)) (q (w 0x90c3f0883308c5 0x4de01982331046 0x208c3f08833117d 0x128413242018466) (w 0xaac10586571092 0x8042998137108a 0x90c11988230066 0x4de0cb8eb48067))) (q (q (w 0x208c40b8857082d 0x80612b883b0466 0x1ec403801d0d05 0xf6442a834106a6) (w 0xe3c1cd83950b9e 0x13344fe84cf0fee 0x1cec36a80f3026a 0x34441887670332)) (q (w 0x20ec11988230486 0x211200ec36f04ae 0x20cc52a88490cae 0x8cc41182430fc2) (w 0x201c0da8058826b 0x14bc23e849f06f6 0x95c068801d09a6 0x64438d88411bae)))) (q (q (q (w 0x4dc37d873b01e6 0x90c11988230666 0x4d440b88330fc2 0x8043fb401d8112) (w 0xf94204838106f2 0xcc19a820b003a 0x320c11988231082 0x84a00ec24301a2)) (q (w 0x743d180030112 0xce57786e8803b 0x1bf437c8657047d 0xce019801f0942) (w 0x11f430e8605065d 0x195c37986e71346 0x1bd425086fd0afa 0x1662848a590df2))) (q (q (w 0x279c2db89cd0d69 0x1b9c37988bf0c7e 0x1bf437c86570dbe 0x4d61f9848c81a3) (w 0x1ad455f8b851965 0x1bb43718397026a 0x34437c86df0dee 0x268c01980591862)) (q (w 0x128424f86f30dce 0x195c23640338a12 0x1bd425086fd0afa 0xcc2019c6f90066) (w 0xbbc37080598006 0x4d66c186f481a3 0x276512809d11f9 0x51e0ae81471709))))) (q (q (q (q (w 0x6d6207859f0d69 0x22406885690039 0x2bbc1d142018dda 0x4440cd800516fa) (w 0xfdc4c8864f034e 0x80401083c30812 0x1bcc27384eb117e 0x66e01985090dce)) (q (w 0x1bcc6c3808f0369 0x1b6c37186f90dce 0xcc0cd85090a5e 0x10a42078646811f) (w 0x22437386f3011e 0x34429781470dc6 0xcc0cd85090df2 0x297c2d08c1c811f))) (q (q (w 0x23c32a88890c7e 0x804284819b0066 0x72404089c8811f 0x320c37a86e90dbe) (w 0x3442848a5915de 0x1be404780030dc2 0x195c06885928103 0x51e37c86f70dfa)) (q (w 0xfcc37485cb0269 0x1b8403f8263028e 0x195404086f90006 0x1bb209ac08f0a12) (w 0x6c66d86e91c42 0x1bdc06886f9026a 0x22fc29840818102 0x1b9c37981991c96)))) (q (q (q (w 0x34604780330a12 0x34435a80810db5 0xec611807c8103 0x165201dc22305b6) (w 0x28945708a5f1632 0x1ba2068c0030c7e 0x1b6c5a28afd1d96 0xb542f582f4826b)) (q (w 0xfdc4c881111a12 0xc0108a85013e 0x66409a86b4828f 0x34445f84e3028e) (w 0x1bcc32a803b0322 0x1be401985090dce 0x72019c081011e 0xc34282403b8216))) (q (q (w 0x42e5c986ee8103 0x1be209acbbd0039 0xb6c643419b8cba 0x1bf432b86f8836b) (w 0x1b5c03c88468403 0x240c63e8933104a 0x170c199815a80f3 0x181411e807882b7)) (q (w 0x28c40588d1f1832 0xc540ae88dd0a92 0x14ec3d240798006 0x1e40cc89031266) (w 0x23c41768001062a 0x2c468f8c190c0a 0xc46e85491462 0x1bf432b853a80f3)))))))) (q (q (q (q (q (w 0x1e400086f90dc2 0x28c44788d1f05da 0x45400188dd0a92 0x3774013879680f3) (w 0xc60c86050caa 0x28c4520892d0f4a 0x2c41418a2911ba 0xac2105c003022a)) (q (w 0xa0c10587230492 0x152468f807905e6 0x1e608a8003088a 0xbb403e86110afd) (w 0x82e46e852d03e6 0xd24042c0850e79 0x24b465842138162 0x285c1b682131482))) (q (q (w 0xbc414184451452 0x17342e780b1048e 0x170c19983648427 0x18040d8863f005e) (w 0x2c5c03e82ed198a 0x29044968a6c8447 0x21400180b11452 0xa0c44d802f0682)) (q (w 0xc050822305e6 0x7cc60c860911b6 0x83c58b807d03fa 0x18240f982130496) (w 0x347c46d8c1900fa 0x173438f8b170b9e 0x17542f6402f8006 0x175415e4085944a)))) (q (q (q (w 0x17ec30280de8143 0xba40cb87590142 0x81c17a82f1010a 0xc2e6871f005e) (w 0x1e2017c31502ba 0xbe017854911b6 0x1dac342855b0c45 0x15fc3ea86050e52)) (q (w 0xc8410582ed14ea 0x2c0088c7b0fca 0x5419383250bda 0x2c446d86e701ee) (w 0x1e6001802f0f1e 0xbc46068b67022d 0xa0c5208728810b 0x1b9c042807905e6))) (q (q (w 0xc3c788dd11b6 0xa0c5164079805e 0xc3c7820705e2 0x1f5458887dc810b) (w 0x1e463d85cd137a 0x17b43f2808511b6 0x2c1928011002a 0xc058802f064e)) (q (w 0x2d9c3088c16805f 0xbc137826b00fa 0xc9c19180ae805f 0x25f4108806680f3) (w 0x2160178003162a 0xbc04282070949 0x5f4398402f8006 0x19745d98272810b))))) (q (q (q (q (w 0x37f2050c7d10036 0x6c05087a11e6e 0x19743cb40a18fa2 0x22e415880df8f42) (w 0x1f4417982831bae 0x8340018445005e 0x6f41128bf505ba 0x1bba0bec003094a)) (q (w 0x2aac480420b8336 0x2b4165420f81be 0x197424487390ed6 0x134c06440ad8336) (w 0x2b406f40c98262 0x1f4406488b90006 0x2c428786550ba2 0x18fc1068dd7005e))) (q (q (w 0x2fd416e88a50c52 0x12940be81bd044a 0x30f479b40ad8006 0x1dac3428341038a) (w 0x66c32e84890e72 0x3a9c5d940c98006 0x3243988685038a 0x2c422288b901be)) (q (w 0x6c1e181290006 0xbc05683c30252 0x18a41068dd70a8e 0x8945fa82dd114a) (w 0x2b600184a5037a 0x1cbc40a8d570d91 0x10d456c82f28193 0x6642f380c90846)))) (q (w 0x375c302863f015a 0x83445282250c1a 0x2c400e84a50406 0x6f401788dd0006) (w 0x15b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932475),(1,1581239),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,164713615011443249617939263883297801052177),(13,11677450286),(14,1982578),(15,15705235579),(16,133605495595214),(18,133602944868487),(19,1843423),(20,14362001441),(21,117661637206151),(22,67708074011067304337850536),(23,14362878127),(24,16309207221),(25,123709487775768),(26,1094500066729918618),(28,16309280983),(29,1058472919313989746),(30,69521425977624183921295560),(32,136347629633566),(33,8590876734),(34,15100993709),(37,1499258),(38,12282355824),(39,968374535333167216),(40,100616857919600),(41,1013431425616576576),(43,6494024117452704669832),(44,1499199),(45,9150634522983072596128),(46,123709890822172),(47,13893034119),(50,1982587),(51,136355684106412),(52,15772344527),(54,6383294111765882896523),(59,66498447125093785481150608),(60,15772180655),(62,12081004712),(64,8187813935),(66,1008906382290452530),(67,98416760938639),(68,1572993),(70,15705071808),(71,1013428126544494616),(73,133605831131319),(74,8265145765398272155791),(77,1117025764199792812),(78,75264598429087362316959938),(79,136905506881705),(80,569520124632571894026314596374),(81,4464575984433388314649),(82,15704481843),(83,15704973435),(84,7969808679346279465096),(86,133055269839021),(87,129207784521903),(88,14362787926),(89,4908915121298927841069898204201117),(92,6567594895121536376846),(93,74961665921305922442821694),(95,15704957051),(96,16644980972),(97,8966176092743297212554),(98,16309199005),(99,8302034753247350628509),(100,79170877382698),(101,13893034107),(102,1237139),(104,75264450828109876005896385),(106,1089987120515678387),(107,64383048328715367900954771),(108,9003105606939560214684),(109,122609439457433),(110,8966176076797962461354),(111,123157517180982),(113,123160135016604),(117,995394484165582994),(119,1013428677844017325),(120,9187573048775630291116),(122,1008906378532282418),(124,9150638982046237327439),(125,1026926829389455513),(126,123158188458017),(128,4243188036150737166358),(133,1008889883777048600),(134,73450914385097911165862022),(138,16309403863),(139,1026919683100868776),(142,133606435119279),(143,14967038075),(144,136354475229246),(146,122060287795286),(147,75264598415568864705609898),(148,639039),(150,15101321294),(153,1035941725963935883),(154,136904970092658),(155,564568668182777957857818583193),(160,644071375254192175),(162,73450914551760238665105602),(163,41377150551479012699960670176079478936),(164,11409784975),(170,128655746850863),(171,304560755936689072120994717718),(173,5030624436014698017594975771263128),(185,85772108693537),(186,125906967560225),(187,702645112270495777),(188,105563586428961),(189,123155772473377),(192,41210997076766814547912116151274496064),(194,123160269013145),(195,58034195383254618657267743),(202,1026944423118971025),(207,14765408429),(208,136349106577424),(209,9150657045379860414630),(210,13892583546),(211,133605562441806),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,128654806835287),(216,873791246241448070),(217,1117023564975587494),(218,9187347842403029680152),(225,107214464712872),(227,927847082864812096),(229,134156459548843),(230,4464621029226963460161),(231,68917073743772762752163993),(232,79172353777679),(233,1004398935513636999),(238,14161428636),(242,819750800968704134),(243,67706561197861989817761830),(244,71939572589096243238879400),(245,1008892088638775327),(246,38689205305893832251138073),(247,4624921765511848427887129443590280),(252,68917073752784360053121169),(256,136349643448344),(258,8781708649256818434217),(261,123155503915032),(263,1008906380746874930),(267,1053937981860438154),(268,71032878404550149388493005),(269,1040455772025577647),(270,1040455770481967273),(271,5050884559977448767558421291729041),(280,113257214238735),(283,133056679125167),(286,1949921),(294,544983388365709337),(300,71032804635587153480974530),(301,133605831139475),(302,128651048616003),(307,1040445325121503367),(316,106114617442449),(317,14027415695),(319,557140121030885110659537911822),(322,7084058666799642968094),(327,4722911471757045719072),(331,1089971177462849682),(347,810745251450986526),(349,67628086042712),(356,9150404814658366873633),(357,30239120154649),(370,684608719702867999),(372,136351657074840),(375,516151),(381,463901001343295513),(382,4464621025927220166681),(385,12885418031),(389,216198623455862801),(395,80273610948675),(404,1117015865776078881),(405,927847086018650154),(407,134156191015117),(408,1572927),(414,129204898619561),(419,15973671119),(422,1008919572671488015),(423,8744265651027836411951),(430,1116998822540869784),(431,616563056637872149712663191697),(436,1035941177416278150),(437,7084369463005371957271),(441,65289410557456870878118033),(446,999917328266371207),(451,9150621011632421273664),(452,564568667629312569306548215953),(457,720662262310920332),(460,69521499733040091156496446),(464,435807790716356108556700885127),(467,37178048031371698632917006),(468,4969754921562842013805036034039953),(469,16241393726),(470,20106865611006487074551378498111995970),(471,1090000316467355818),(473,105565331505198),(476,123709890822174),(483,43985767317574),(484,43985767317518),(486,43435675926542),(487,614086269754220192650973413528),(488,1117019166458707998),(496,614086269717331207003200397472),(497,9187505493131348426912),(499,133602944934022),(500,15101173933),(501,544988886527975456),(502,1013431975908974745),(504,74961887183135819516215328),(508,129204361699470),(509,128657893843040),(513,1008923974476628057),(519,8412728724089973784721),(521,16308953227),(534,11946655895),(536,117661972979858),(537,133055135768722),(546,117659959230487),(548,576514084523606048),(549,564568668145888967812401447084),(557,48384350666774),(558,47834259308566),(569,67103352950441143818174599),(573,8965941872572694085766),(577,129207582974121),(578,1089993170043920519),(585,123159127916625),(589,9187505488733838868674),(590,124801549918246),(599,9187505488733100589209),(600,8929233055649899479128),(601,136905507029169),(605,9150580475388960710808),(607,1116991675178483841),(616,121509860958346),(633,1117026863711436952),(635,436896997308817433),(637,1008892638596743264),(640,614090199095229369017886130310),(650,508960090381475872),(651,128653062004760),(653,436899747295928352),(657,36574175444400737622671392),(658,819690869933596704),(669,8590934071),(671,999917329071677587),(674,16242229475),(675,16242262243),(681,12214476863),(688,133606703292563),(691,508960090112655377),(692,70376462442558),(694,16712024245),(703,134156727795890),(704,544988887132012576),(710,66528238903383),(711,136355079848104),(717,5030639292805109033385670141477002),(721,15705071739),(727,73148720008358026915692682),(746,121510397894811),(747,126459072364719),(755,12215238702),(757,130304208887976),(758,136905506963666),(760,1094503917638443174),(761,67076719386686),(774,1026926829993549984),(781,1099011914909606109),(790,1035946124077547667),(791,133605831131317),(792,463901001410535466),(805,553991138517336086),(813,67078329999422),(815,34155733482338971839356953),(825,216198623455862798),(829,211692274780987406),(834,30239120154646),(836,544997684231667760),(838,71939498793112199188775054),(840,68917073721255315042222240),(842,8412728726839155630274),(843,80273610948638),(844,1035908187906162790),(845,136905507037415),(847,136901412921517),(848,129204361674894),(849,136355683680429),(853,289712427268365160154757873716),(855,80273610948720),(861,15705358563),(866,1013431975439179921),(870,810742502202146832),(897,8117544761522809675916),(904,123158188490785),(912,5312941542246589906958),(927,1026926829456531591),(928,4243161012903637934105),(930,819735405792378934),(932,864771402066083904),(933,932341891634372743),(934,1022439172747911306),(936,128655746359360),(939,1008886590141939808),(942,71939646596776408078729384),(949,396364600662482975),(951,765646025204744214),(957,8264961048537874219040),(959,16376479921),(1000,12215238719),(1007,78620383592518),(1064,508960089509019718),(1065,1026942225639678146),(1068,2287612463763440263185),(1069,576496489585704977),(1070,463924642386993199),(1075,1094503917638443206),(1076,8412692696941886718105),(1079,4722803380417380745247),(1081,79171347423262),(1083,35737819299878),(1086,74962182506742967994745030),(1088,589328375662890811123247399054),(1089,8412670175645416308881),(1092,16308953258),(1094,85769423954013),(1100,134705946468527),(1101,1094481374092542086),(1105,1062978716488294539),(1106,16375980203),(1109,136905506832562),(1110,74962366992199753001402566),(1116,8590934078),(1117,8412728721340187803801),(1118,999917878961627271),(1119,1026944424931295426),(1120,136905506832565),(1121,120959232483488),(1126,8412728724089973891266),(1130,106114617548960),(1131,9150593984536427307062),(1133,12953419929),(1134,229),(1136,133055739748507),(1137,15973753047),(1143,122060220686486),(1147,1094504467595583658),(1148,15503990991),(1150,136905507012824),(1152,15033442334),(1153,16644833409),(1154,74960522079070261150417040),(1155,14361845782),(1162,130857387450534),(1164,576496489652813855),(1165,64685131804301781553561614),(1167,121508115734677),(1168,544983388365512729),(1174,9150404799260976144438),(1175,391847256132993049),(1182,1392691),(1183,417835),(1184,7969930299079226892424),(1188,1482906),(1193,98410451886102),(1194,71939609680754861305946134),(1201,1802357),(1206,279253416822431769),(1207,564567761230167837053526679699),(1210,15704481904),(1212,98967590600816),(1213,391847256133091353),(1214,16241836202),(1215,927784408554266656),(1217,105562780344367),(1220,123155504037921),(1222,1008919579114192929),(1223,8191327264457946112150),(1227,999917328870465671),(1230,8191327264458147061907),(1231,999917328870744214),(1233,8412728726839155589314),(1235,9187505493132019597506),(1240,7084031653450363699214),(1242,396364601467592729),(1243,8486326530506415587462),(1244,72241619729702993593491616),(1245,869294245563072656),(1246,16376553667),(1247,9150454355355659141272),(1249,133602945056918),(1250,1013431976446238880),(1255,3800421136337515962385),(1256,1013431976714641568),(1258,136905507045596),(1259,977398780709625990),(1260,109407313256470),(1261,1058470170803429546),(1264,1008906376451637281),(1266,133605831098551),(1267,8302034753246612430993),(1270,9187491980683735875734),(1271,128654807253164),(1277,8412728726838417309849),(1279,16443154602),(1280,1917109),(1283,3800466176182080233497),(1284,1117015867252408409),(1287,1071985919098740941),(1289,508966138500882511),(1291,1035945574254034994),(1294,15772401871),(1297,1053940181219262635),(1298,16712098012),(1300,819738700904022040),(1304,75264413948116581597175980),(1305,1053966022762569885),(1307,15772385453),(1310,1067482319538241690),(1311,544997684231815238),(1312,30239925461017),(1313,1998941),(1314,8412728721340188074137),(1316,85772108308513),(1322,75264044999740253590274208),(1323,999917878962176135),(1324,15772475614),(1326,122060287959235),(1328,120954534436952),(1329,16376553619),(1334,396364600662286361),(1335,15772000410),(1339,131407344902371),(1341,127008761438377),(1343,30239925461014),(1346,16712098028),(1348,9187491980683735875782),(1351,1089993170044461257),(1353,8191327264458147283096),(1356,436896997308571670),(1360,4722803380417381130272),(1361,133605831123122),(1364,4464621008333423632416),(1365,47832447205407),(1368,15503966415),(1369,16309297365),(1371,128655075270710),(1372,106114416058422),(1374,136355079921832),(1375,1013431975707648145),(1382,580990743364321294),(1383,16308953242),(1384,66528037625944),(1385,1121529361075716266),(1390,544983389170819097),(1393,14765695187),(1402,999917328870269063),(1405,1026942224498704541),(1408,864790096045736000),(1409,11946655890),(1410,16309256373),(1411,133053122248874),(1413,133605831139541),(1414,133605830860978),(1415,14765662413),(1417,1071983720075436198),(1418,1121529361075716271),(1419,16309305525),(1421,1090000867967975594),(1425,11409793163),(1430,508942495712141344),(1434,129204563075226),(1435,133606434857133),(1436,16376488109),(1438,9187505490382368080066),(1441,1998957),(1444,106113610752145),(1448,71939498950755776856178823),(1450,8412728729037172129949),(1453,133605831155925),(1459,16308936874),(1463,8966144558197707735208),(1466,1392787),(1467,481935743771074586),(1468,123158188392481),(1471,1103514961828012178),(1474,105563586494497),(1475,8966153548354129412230),(1477,69521425950599287017750662),(1479,71939609680754869359984774),(1483,61579161247777),(1485,8781690629910171271334),(1489,69823878766432928203858114),(1491,941322697374924832),(1492,589318098059218428475059191840),(1497,8486511180284925698087),(1502,136905507037410),(1503,1071985919098724522),(1507,113259361722383),(1508,932341341542989959),(1510,508960090113040416),(1512,396364601467789343),(1513,517963990832963606),(1515,927847080649941007),(1519,71939498851661743459262606),(1523,98967590600734),(1526,1071963375754666157),(1533,1035941169831927838),(1543,121510397894802),(1546,65289410570967669760229511),(1548,16376479916),(1551,130857656139949),(1553,1482922),(1560,15503966383),(1561,8302034744997255028884),(1564,310374242490502703344517289643383903584392),(1565,1058470171071864970),(1567,129207851794603),(1568,11611119755),(1569,1008906383766847551),(1571,100067235987519),(1574,2028466291749516073564784185065478),(1575,12215124031),(1580,12214730815),(1581,136904432869548),(1585,67103352950441142543122578),(1588,4464621031976145002543),(1596,1071985919098699915),(1598,1117015867252736089),(1601,15772401839),(1606,941344690761965702),(1607,136902151077918),(1608,129208119345182),(1611,12147966099),(1613,896308694488260742),(1614,4722803382067185049629),(1616,4624946529753759811187359830524064),(1618,1008925627905581208),(1621,4501415429385480650778),(1625,62126769430560),(1627,15704481822),(1633,4564091871487704361947860422541448),(1636,9150657044280012767398),(1641,14430101679),(1649,124806650757288),(1656,819740354534367366),(1657,70729835225346106966786186),(1668,10470252679),(1670,1026921332368310440),(1671,1026919682631073959),(1675,13624492188),(1677,1089971177462759487),(1678,126456051843135),(1680,1026919682631073948),(1686,11745468563),(1687,1026919682631098536),(1688,106114483200145),(1691,355825057190502431),(1693,927820693310414895),(1694,963870386016215063),(1698,1008905284121591904),(1701,133056611483710),(1703,576514084792107040),(1706,9150620988537844391975),(1707,508932599234945041),(1708,47832447107103),(1710,3800421126440300699673),(1711,508942496181903392),(1712,7932973744041330139274),(1713,67703387966041202870181902),(1715,355810761995763743),(1717,878307482668359705),(1721,123158187950113),(1731,67103352950441142543343768),(1741,564568668182813981154997411985),(1752,7121240444704224657556),(1758,66528239034471),(1770,1933493),(1771,16242262139),(1777,8412728729037776109713),(1780,11745337483),(1785,3800470679781707800623),(1790,247725470450499606),(1796,544971292731113504),(1800,100061598638130),(1801,1121529913046384852),(1810,576527827814703135),(1812,7084207325725359611937),(1814,1026921331898392726),(1819,73148645982665661381722284),(1820,105561371533376),(1821,136905507037357),(1824,128656685883470),(1828,130307900293291),(1829,8302034751047320739985),(1830,4464634545523806445655),(1834,569517707998579937309006938246),(1837,129207784693933),(1839,1053912686851022910),(1846,702640713217318928),(1847,130857454854339),(1856,136355146326136),(1857,544997684231807063),(1874,1053939631262097546),(1884,65289927079803932852248712),(1890,1035907085977919535),(1894,1035933474257379361),(1895,1035942827086372998),(1899,8486466157489234174016),(1902,58035080944080237218766879),(1903,35737282281502),(1904,8781677098768578953358),(1912,136353267327054),(1913,136355146375274),(1914,16644055130),(1916,16644055070),(1918,136354877939814),(1927,8486322008206566809616),(1928,1094500065522024602),(1929,1094481373824262278),(1932,1094481374361133190),(1935,124805107114118),(1938,67707446821768796333260847),(1947,1035927977369919527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc452860905d1 0x2adc4b68cb682fb 0x195c6aa419b8a2e 0x3bc411c88f91e6e) (w 0x3bcc0d08b7700fe 0x9540cd80411172 0x134c3048637045a 0x17b404e86ba8083)) (q (w 0x664295804109e6 0xc3e8801b11ba 0xbc17882830262 0x1540088ab30862) (w 0x2dd40138a33027a 0x106056817d05ea 0xc18a869f137d 0x2894174409d837a))) (q (q (w 0x10470842138006 0xbc414180030162 0x2b404e821302fa 0x10468b80dc8083) (w 0xbc404e82130286 0x106056817d05ea 0x22fc4fd83851985 0x34240088119026e)) (q (w 0x18342758b75027a 0xc0cb80351186 0x9c05681bd11ba 0x1cf201ac04107d2) (w 0x3d42c687a51556 0x18ec14186050083 0x183416e822905e2 0x6f446e80b1062a)))) (q (q (q (w 0x48206ec003006a 0xa0c178820d0002 0xbc3e880b10082 0x10600182dd006a) (w 0x240c141828f01e9 0x181431e857f09a6 0xd405680b10082 0xb7406e815d0006)) (q (w 0x80c6ab88468083 0x3fc53f828305e2 0x1043d2873d0dae 0x1f4400d80b105ba) (w 0x3740c9802f0006 0x353c1fd88b88083 0x1245d380b681bb 0xc4c0718d09010e))) (q (q (w 0x674542822b09a6 0xb9c512820f0286 0xd417a81b7037a 0xbc4141809d02ba) (w 0x2c4056804102fa 0xbc414180f50006 0x2b401a804102fa 0x49a01ac0030162)) (q (w 0x2a1460c8bbd0b4a 0x10601a88dd0c12 0xd416a82db00f9 0x21e00189048093) (w 0x2b6339893f14fd 0x1fc35a8f0f125d 0x357439a40ad815a 0x356205bc6db0e46))))) (q (q (q (q (w 0x2dc0568ec50392 0x18145a140ad8006 0x195c131861d0bb6 0x1afc3d0879d0afa) (w 0x1114056892d0f4a 0xbc05885e70fa2 0x1dba056c0030092 0x2de0e4867b0406)) (q (w 0x37546118e491831 0x2b40cc89bf0552 0x12401a8003004e 0x20545688818815b) (w 0x15fc00e85691022 0x26fc15482a11206 0x2b463e8003189e 0x2ecc0f340f58092))) (q (q (w 0x48632f87948233 0xe6405d8e4d1029 0x134c261863d0c0a 0x111445c864b1a9e) (w 0x240c07a815d18fa 0x2b4017801b0232 0x46600180b10092 0x1e8206ec90301b9)) (q (w 0x311a093c6f901ee 0x4640948c43179a 0x2b463e802f0006 0x2b607a815d0092) (w 0x306200cc01914d9 0x26e4f7809b054a 0x1db405881210e45 0xc01787a10dc2)))) (q (q (q (w 0x3d447c879681eb 0x3d60018791015a 0x1e643a18c4d0f29 0x1e8208cc34b0686) (w 0x2b7408c83c907e6 0x2c4496872314da 0x20c37080490f4a 0x3d401780030eda)) (q (w 0x1e52041c0030d7e 0x1e8400e86570ad2 0x1e9462789bf0062 0x1dea08cc0030092) (w 0x20c08c815d0332 0xc058892d01ea 0x254c4f740838092 0x16944ec857281eb))) (q (q (w 0x17142f8897d0182 0x1f440f981ff01ea 0x240c1d540c18006 0xd4024807d0062) (w 0x31f422280c10fa2 0xbc02480ad0106 0x30601a80030162 0x6436440f58332)) (q (w 0x1d0440c40198e82 0x1bb200cc0190233 0x389400c412197a6 0x6432c81188033) (w 0x1cf200cc4b10242 0x116c5148a7f091e 0x22fc2c385750682 0x85c6fe8011038a)))))) (q (q (q (q (q (w 0x111404188dd0162 0x18fc00185e7015a 0x26c60c860f02b6 0x12401a8027005e) (w 0x3bc413f8ef28233 0x4c40cd88b91dea 0x18fc25d811905ea 0x23e403e815b178e)) (q (w 0x26c152860f0bea 0x2b402480351832 0x20c177802701ea 0xa0c001802f0bce) (w 0x26e01380ad14b2 0xbc01a8a5913dd 0x26e04d80ad004e 0x1cf439888730b01))) (q (q (w 0x159c7368d4e8233 0x3d40ae81188243 0x466024809b18fa 0x4de52c854114f5) (w 0x134c45c8a610175 0x2ee4818c7d01ba 0xd4018813700f9 0x7403280188063)) (q (w 0x156405880bb0062 0x12463e815d015a 0xc2400d80031a7a 0x67409f802f0106) (w 0x6607a809b0232 0x15cc725835513ad 0x342400a81e5117e 0xa8405688dd1606)))) (q (q (q (w 0x72c75285a5010e 0x3754611894900c2 0x16c154863d09d6 0x26fc18a81f7004e) (w 0x12401780190006 0x6601a88db0182 0xc2c365865d0da5 0x28940a388be805f)) (q (w 0xb742b684a1160e 0x9c00180191466 0xd625180ee8063 0xa340fb807d013a) (w 0x64178831512fa 0x12610180890006 0x15b418a84b3160d 0x22400180491206))) (q (q (w 0x29dc47e40498406 0xef40a1849b01b2 0x18245428a25137a 0x15b446e8b07022a) (w 0xc481801905ea 0x494018405b8112 0x6446e84530942 0x222030c089004e)) (q (w 0x18402d408385aa 0x25b2030c0490406 0x195c3d240878c92 0x26e04480030f42) (w 0xbc40198283010e 0x65c0308ef90032 0x124101808900b6 0x18612a8acc8093))))) (q (q (q (q (w 0x682043c64910b1 0x2b6324819910b2 0xc4df803511b5 0x3be405680890032) (w 0x361a01ac2550112 0xb7425080ad81aa 0x1dfc15280350966 0x12404480030032)) (q (w 0x347524035804e 0x1dfc2b68b0716fe 0x240c25980890006 0x38da01ac22f006a) (w 0xa8404480030d46 0x2a142f5805a8177 0x22448182db0542 0x1ce407980a08183))) (q (q (w 0x214071865d031a 0x194c286875d06d2 0x18ac314847708ea 0x3342f588a50c7e) (w 0x64569807d000e 0x3042a3829701aa 0x37c16d82dd0416 0xa0c11780031206)) (q (w 0xd404482a1062a 0x6406689ec810b 0xc14b80d50176 0x28601382a10112) (w 0x2a144de85eb0061 0xb92018c2db0c12 0x26c0d0808704c6 0x65c02480311df2)))) (q (q (q (w 0x28446e80890332 0x22418a82a1010a 0xd601a8283045e 0x82a042caab0161) (w 0x180c00e40878596 0x22408a80188143 0x18602480608177 0xc18a819705cd)) (q (w 0x7744ce40c18112 0x194c00c82f31606 0x16dc31f852b019b 0xc543298a33006a) (w 0x98c33940d58112 0x22400187a10d7e 0x18ac06640d98092 0xbc44f788a505d2))) (q (q (w 0x194c0448a330006 0x34ec1cb80c881bb 0x19cc76288f90b32 0x1b42077c0490c8a) (w 0x3ba07ac83f1aae 0x36407a823b0392 0x664024864901aa 0x6643908089062a)) (q (w 0x22418a80490c92 0x18ac4708a9281ab 0x894452817d0c7e 0x6417882f313de) (w 0xc06a890305ba 0x194c01a822f0112 0x36651182f081ab 0x282030c06101a9))))))) (q (q (q (q (q (q (w 0x35620e85390bd2 0x3be4bc865d1a89 0x3640de81b70181 0xd4117890313de) (w 0x36639483e28183 0x36403f86c307c5 0x15b403e40d9978e 0xb7411780dc81eb)) (q (w 0x37606080350112 0x1fc365865d03a1 0x9dc07741199202 0x21a09bc08904ea) (w 0x37c043c3150326 0x172c5d980890006 0x4dc4808003069a 0x3042b680610232))) (q (q (w 0x21a09fc0dd0112 0x19743fa85cb1e6e 0x22c08c8137027e 0xc06f80611202) (w 0x22406080dd0ada 0x21e18a808880c3 0x240206ec6311039 0x12430a8137005e)) (q (w 0x18411e877f04aa 0x9c0308654805f 0x38c6848e548093 0x50c470875d085a) (w 0x14340cf862b0c52 0xbcc32a88a50a8e 0xc00c82f10176 0x124077808905b6)))) (q (q (q (w 0xbc18a82db05aa 0x18401a822f0112 0xd673787d4805f 0x66452a8de3043d) (w 0x6fc25f4049804e 0x240a030c1c10376 0xbc06040bb847a 0x9c5448018805f)) (q (w 0x30619083250112 0x18e452a852901e1 0x20c2a8859d1672 0x9c5de8609047a) (w 0x246c3a08bfa81bf 0x80c22280d90192 0x12844d380b1075e 0x7452c800308fa))) (q (q (w 0x224024802f01be 0x9c52a83e507c6 0x34bc2d740c98182 0x32416d89c5001e) (w 0xbc52c80df0a8a 0x30402480271376 0x14c2064c089045e 0x3242de89a70896)) (q (w 0x2954017822f0112 0x22404e80c1004e 0x273c374409d91ba 0xf8c37a83e50d6a) (w 0x9c52c8a550092 0x27437980330162 0xbc04480030182 0x33401080ac8093))))) (q (q (q (q (w 0x238c0418a1d01a2 0x64400180190942 0x9c01780490112 0x804165809a8093) (w 0x1f72041c0491df2 0x3bf204ec7e50cae 0x20c04d81c914b2 0x126024802f004e)) (q (w 0x20e02482d90111 0x1a141f080ff0161 0xb4c25f85bf0c7e 0x26c0cb80031df2) (w 0x2740308089148a 0x26c77e81c90106 0x9c52c802f0092 0x9c52c4061805e))) (q (q (w 0x12416e80608107 0xb5407740498112 0x26e455801c80c3 0xf4071814314dd) (w 0x2ce4043863f0c56 0x1240178a59143a 0x22416d8060807b 0xf6024803d00c3)) (q (w 0x182043c02113a9 0xbc01e809d8b7e 0x274017403d8092 0x124030409d8092) (w 0xb740748db0815b 0xec4006806309e2 0x18fc3098b1b09a2 0x2b40de8b390442)))) (q (q (q (w 0x287401e809d010e 0xf6024802f0112 0xe4030820d15a5 0x224001802f007a) (w 0x240c04480190092 0x3e4778402f8092 0x144405d85c90b9e 0x6c48183150332)) (q (w 0xf60448649005e 0x172412089ff0efd 0x9ac13784bf0176 0x1924017801b007a) (w 0xb6c07a403d8112 0xbc00d803d04d6 0x2c52024c0890c92 0x1924017801b0bc6))) (q (q (w 0x16a031c0890006 0x18c00e8609114a 0xf416a82db01de 0x1260448049062a) (w 0xf416a88dd0061 0xf40018b150112 0x1924017801b0092 0x9ec52a40318112)) (q (w 0x34bc189802713b6 0x18467181c317be 0xf416d82d51462 0xbc00d85c90112) (w 0xf601888dd0c92 0x52c05583b100e9 0x8b445185b10c7e 0x9ac10485bf049e)))))) (q (q (q (q (q (w 0xc42e4803d11aa 0x224324802f0036 0xc62fe801c805f 0x22e201ecaa30039) (w 0x32c0d24049805e 0x265c129405b805e 0xcc400187a480c3 0x226c6eb406385de)) (q (w 0x1d600680070002 0x2e140ba87a90329 0x652043c71102f2 0x5d404381630e12) (w 0x21e3888179170a 0x2e140ba87290329 0x21e043871102f2 0x226304861b1449))) (q (q (w 0x18ec1148bed0059 0x104193865319c6 0x145a016c0270072 0x2adc01682df12f6) (w 0x2fc32680890bea 0x414880b10506 0x3b7415b40418072 0x612044c26d04e2)) (q (w 0x9b43464095812a 0x1ad204ec65304e2 0x1b6a055c6b902d2 0x2ae055817f02da) (w 0x3892056c02f0a75 0x23dc00e40bb805e 0x306146801c817f 0x72064c5fb0039)))) (q (q (q (w 0x150400e40cd8bfe 0x36644d801c81a3 0xc4206fc5f90039 0x178c21940e3805e) (w 0x3be017844881d3 0x7207ac02f1a9d 0x183c00e40f98c12 0x4de01786208233)) (q (w 0x187a09fc02f0c49 0x10bc00e4143805e 0x52e2fb801c828f 0x176a0adc02f0bb1) (w 0xa4400e4175805e 0x5fe14a801c82fb 0x720c9c02f1231 0xbc550419993ca))) (q (q (w 0x6764ea801c8337 0x21ba0cfc9c30039 0x2c2c00e41a1805e 0x6ee433801c834b) (w 0x2a3a0dfc02f0ad1 0x22b400e41c18bc6 0x7465ad801c8397 0x720eec5e31a35)) (q (w 0x2a1400e41e79112 0x806586801c83ff 0x72104c8c10039 0x298c00e420b962e) (w 0x84e512801c841f 0x397a10fc69b0039 0xbc64e4223805e 0x8a6017885a844b))))) (q (q (q (q (w 0x720f6c02f03d9 0x178c242422b970e 0x86010801c845b 0x72119cf130039) (w 0x3c6400e423f8826 0x90e0178ba88483 0x72122cf110039 0x2cdc00e42479c76)) (q (w 0x92e5b7801c8493 0x72127c5e312f9 0x17b400e42539c26 0x98e4de801c84af) (w 0x72132c8fd0039 0x17c400e426b8c5e 0x9c6017828e84db 0x720d3c1a70039))) (q (q (w 0x178c03242738c36 0x9ee2cd801c80cb 0x7213ec47b0039 0xf9c00e427f959e) (w 0xa1e2f18dd68503 0x72144c5610039 0x3c400e4025804a 0xa36582801c81e3)) (q (w 0x7204fc09f0039 0xbc02140398072 0x96e12d801c8087 0x720c0c1810039) (w 0x178c11b4115822a 0x316062801c846f 0x72061c0c30039 0x51400e428f96ce)))) (q (q (q (w 0x47608e801c828b 0x72086c10d0039 0x178c05940938126 0x178c0178d4a8167) (w 0x19e2f180668523 0x72017c02f0241 0x10400e402d805a 0x1060138530803b)) (q (w 0x42a090c4d301e9 0xb6c0ee41838306 0x6419841dd8662 0xa560ca86be8527) (w 0x1afa14bc16b0e45 0x5bc3c586e11692 0xa660ae817102d6 0x1c8a14dcd311571))) (q (q (w 0x13ac14fc70502be 0xa5e37082970f2e 0x5940b082950f2d 0xa5c391878f0f36) (w 0x1e5c0b7872282cb 0xa560b2870509d6 0x1afc4f0829b0f15 0x59438284eb052a)) (q (w 0xa643914165852e 0x1e3c3cd81950f2e 0xa5414f86e0852b 0x2afc1d4863c852f) (w 0x1c8c0b58797004e 0x1e6c14a86e1052e 0xa560b2815d0f1e 0x9c4fd812b1865)))))))) (q (q (q (q (q (q (q (w 0x5bc37087970082 0x1e3c3cd872302ce 0xa5435f816502ba 0x1c140b087228083) (w 0x10614a86bf0082 0x31a095c18f1b35 0x1a420b0c1911942 0x5845aa84e90812)) (q (w 0x16f44fd41618322 0x31c51989bf0c7e 0x31e27580270322 0x5960138b0f07d9) (w 0x34720c8c6050285 0x3b3440e42958006 0x4471487ce852f 0x540f742998016))) (q (q (w 0xb4c16c800e83df 0x1d5c0b780168537 0xc056804082df 0x2874010429f996e) (w 0x91c64742a18072 0xa840148e830e7a 0x10c39c8c910e6a 0xc02082ef053e)) (q (w 0x445d18b8e853f 0xa9c00742a3800a 0x2e6a152c31503ee 0x645c242ab86f6) (w 0x1bcc0af8712855b 0x1c242078690856f 0xadc156803302be 0x5cc0f584e309ce)))) (q (q (q (w 0x313c02142ad82ba 0x13ac07e82b78006 0x1cc2156c15d055a 0x3f427582ad053e) (w 0xaf65c282b989d6 0x5cc20886910031 0x139c1dc87290e66 0xaf415c82ad02ba)) (q (w 0xb065248730857b 0xab615682b9057a 0x104021c2ef0085 0xaf60bc82b98006) (w 0x1740b182b900a5 0xee401382ad0d8a 0xaf415680270d8a 0x1043bd879080a7))) (q (q (w 0xcb42c7803480bb 0x38a43ab40358ca6 0xab629a80fc82c7 0x33c6078ae30861) (w 0x1a5a15cc069019f 0x7c02442bd82de 0xf0c09482b9019e 0x14d422188cc819f)) (q (w 0x23741928197039e 0x237407d82f4832f 0x3a6074802081f7 0x4440c4806d0535) (w 0x48c46e8003000a 0x4ec00180050222 0x48e46e81f880db 0xcfa0c4c33901d1))))) (q (q (q (q (w 0x237445d41cf91ba 0xa6e46e886883f3 0x233215cc8dd12dd 0x23744d142c791ba) (w 0xb7646e887c8597 0x269a172c8dd1101 0x237400942e791ba 0x3e46e800e8027)) (q (w 0x2cf2004c8dd0011 0x237442942e991ba 0xbb646e84ae85d7 0x2bea0e5c8dd0395) (w 0x23745a842f391ba 0x45e46e811685f3 0x343217fc8dd081d 0x2374716430191ba))) (q (q (w 0xc2646e8d20860b 0x1a52185c8dd1a5d 0x2374770430f91ba 0x91646e82448623) (w 0x30e2189c8dd16a9 0x2374125433791ba 0xce646e86908497 0x220a0cac8dd0329)) (q (w 0x237412c433b91ba 0xcfe46e8d0e84b3 0x3c21a1c8dd0e7d 0x23741af40f191ba) (w 0xd2646e8388868b 0x5120c0c8dd0301 0x2374059414591ba 0x27646e809c8167)))) (q (q (q (w 0x582095c8dd0255 0x2374063416191ba 0x7be46e81ee818f 0xa92151c8dd0545) (w 0xfec02442a591ba 0xbbe001879705de 0x241a1a5c6350f91 0x1f021a8c7c501fe)) (q (w 0x34dc39342238446 0x1c9a1abc31b0632 0x15ec0c8435186a2 0xc7c18c885c8323) (w 0x21da1b2c7d306bf 0xd2c0244367927a 0xc1c0244369860e 0x87c1b6c77100ca))) (q (q (w 0xd943b883690fae 0xc6451f436f8ee2 0x5d21bbc7db063e 0x1f6c0e2826d0af6) (w 0x80c05f85b706ce 0xddc3e987db04c2 0x6ca0bac7710fae 0xc1c0ba8235038a)) (q (w 0x1f4c06887db04c2 0x1f5c3b887e306ee 0x1dc41b487a706de 0x76c01d417586da) (w 0x1dc42e283648367 0x172c111423582ea 0x8d4183835f0fa6 0xd920bac1750ee2)))))) (q (q (q (q (q (w 0x88e1ab87c10b96 0x195211aca3f0fa5 0x7b437243578446 0x1f243e287270f9a) (w 0xd5c286850b01b6 0x214206dc771060e 0x5d2183c31b0632 0x21443e641758032)) (q (w 0x1f6c18d831911c6 0x36c3e081750446 0xd4466980db8ee2 0x174c350825c82eb) (w 0xf341e381c500f6 0xc6c18c855d0ac6 0x1f6c3e980db063e 0x1f5a111c1750f82))) (q (q (w 0x1f7c350425d8696 0x5d43e080db0636 0xc6418f8563038a 0x5d6111825d0fa6) (w 0x5d41a8811f14b1 0xcfc6644223850e 0x87c1058c1f043a 0x87606885cd0422)) (q (w 0x5d4111825d01b6 0xb4437240db815a 0x5d606d878d0912 0xf0c111c0210425) (w 0x36c3c68653034e 0x60c244819a84bb 0xc3d387cd07de 0x1b943ed80db0f1a)))) (q (q (q (w 0x24c1688c5b008a 0x194c0d3825d0f8a 0x4540c1c0db0f1a 0x9760c186548337) (w 0x60c1e1823d0a1d 0x3d20c1c25d0336 0x1f1407c81751486 0x1e9c39381710336)) (q (w 0x1f3406d878d0006 0x4b612e8183025a 0x36c3c6810f0501 0x4520bac0ed120e) (w 0xc5a0c1c19f0ad6 0x78c0c1825b047e 0x36c3c68175033e 0x1f8c18f8319046a))) (q (q (w 0x1d32096c7db025a 0x8fc3e68027008a 0x4b4049830703ce 0x11606d878d0fb6) (w 0x32c2868cab0f89 0x4c402287c1034e 0x1e3418e831b04fe 0x1e32022c7c901b6)) (q (w 0x11403280db0096 0xb14167830a808b 0x59420a85328097 0x9c4e8819503f2) (w 0x17145c740db89d6 0x168c03c8199025b 0xc9c00583250642 0x596013852e8263))))) (q (q (q (q (w 0x22091c5090245 0xe42874175859e 0x29c61f80928307 0x66e03280cb0306) (w 0xafc0eb827b0ca9 0x60c0cd81e3821e 0x9f4025817d0196 0xc053820d00ca)) (q (w 0x5f408f81e28337 0x29c106804b00ca 0x16a411e404b8006 0x9f40cd804b0126) (w 0xc2a025c0a700ca 0x83402582cd0586 0x47c32a404b814e 0x16940d281ce8337))) (q (q (w 0x18b402541e38b7a 0x1934118823a8097 0x51c0d441f98406 0xa6c6b0837d08ea) (w 0x30fc12d42318666 0x318a11ac11f00ca 0x7e42e380cf05ca 0x6c08780231e6e)) (q (w 0x30c19a864d0422 0xd6c08f80650462 0x1f7410a82350352 0x171c03d82f88047) (w 0x80c39c81f90cf6 0x1f7411a81a90046 0x1934108801b1e6e 0x12c10a80650186)))) (q (q (q (w 0x19410882150186 0x78c010863e8047 0x8e3ee802300ca 0x8c025c11f1439) (w 0x1ee21580d68047 0x35e01c82930091 0x120c00d8b2d0f29 0x7416d82cf0f5e)) (q (w 0x7640a80d70c9a 0x1ebc37681690e5d 0x7600e82db05be 0x1b8c36081670e49) (w 0x9c07e40ab8156 0x35ac37340d785b6 0xb7c06b410f8e52 0x5a600a829881af))) (q (q (w 0xaac25c844705d1 0x98c04f8ca50ca6 0xb7c01381f301f2 0x74412941e38072) (w 0x78c35d41d18072 0xaca0e8c09f03a2 0x357c79b87a1024e 0x1c92093c0390162)) (q (w 0x49c3d886e303da 0x49e01c80b10606 0xb3c09384830765 0x329413181d1028a) (w 0x7401c809f01f2 0xb6c01382df01ae 0x135c26a86aa803b 0xf5410240d7808a))))))) (q (q (q (q (q (q (w 0x2bc72d824b07f2 0x2be01c826b0ca6 0x34413681910061 0xacc14181c50002) (w 0x4d40e540318562 0x34400283630186 0x49e01c8a588187 0x77202cc05918b1)) (q (w 0x81c60c80670552 0x1f42033c003049e 0x8dc03341458006 0x15f40ad4067828a) (w 0x18fc10985b700c6 0xe46188021052a 0xf0c02c82930aa6 0x1f4403380030252))) (q (q (w 0xb140ba40598006 0x16602c833080c7 0x19e1fd80498092 0xbc2094c0590561) (w 0x8fc02741458602 0x9240a2404f80ca 0x67c4db81d70046 0x13c093817d009a)) (q (w 0xbc2026c065014e 0x12c4ba404f8046 0x16f40d282a28097 0x171410e80bf01a2) (w 0x3b40a58b8a817f 0x1e8408f82b50c7a 0x1640268f370506 0x2fc0cd85c90036)))) (q (q (q (w 0x8c02687dd0356 0x12c027817f0042 0x2fe02c806512ea 0x30ec06f8af500c1) (w 0xaba030c0050b92 0xa0c02687a11e6e 0x13c05f80610036 0x25d403280230096)) (q (w 0x2fc0618059023e 0x8e024897500ca 0x128c0c581fd1d71 0x13603280488097) (w 0x100c446817701e9 0x1646ae404f9042 0x14c427282c680c3 0xa2432a40bf8a6a))) (q (q (w 0x3d414e80d681bf 0x6845558371026e 0x20b43dd81710ed6 0x35a0a2c8470f42) (w 0x4fc07a829d06ea 0x35e0d08129026e 0x38a094c0590471 0x16415940e380b2)) (q (w 0x56e02c82b4826f 0x6fa022c0450759 0x16400d417580b2 0x5de02c89548037) (w 0x7b20bfc059125d 0x1642f9418b80b2 0x66e02c865a8323 0x148a0d0c0590485))))) (q (q (q (q (w 0x1641f841ab80b2 0x2de02c80b6837f 0xc20e5c0590521 0x7c024403180b2) (w 0x20845cb87ba80b3 0x75e01c826a83a3 0x1b20eec02713a1 0x7ac160400d801a)) (q (w 0x586284816080db 0x2ca074c0e9181d 0xd245c240b38a12 0x78e0ae871102f2) (w 0x4b20f5c0ed02b5 0x3fc0ad412d8422 0x7ae0f588ee83db 0x72e13e820d0395))) (q (q (w 0x7640e182c505b9 0x72c10b85c50af2 0xc8419681ad0436 0x4b42b641c38352) (w 0x163c2b9412d8642 0x72e10885c503ca 0x85c2e681ad05b9 0x70c0dc812d0396)) (q (w 0x6b40d4832d0642 0x163c2ba412d837a 0x173410b81b703ca 0x81c0fa833e836f) (w 0xc845c78e6f0af2 0x4b40e181a9035a 0x4b42e281b6825b 0x6a4190832d035a)))) (q (q (q (w 0x10c12b412d8386 0x6a419281ad025a 0x442096c1c30e8a 0x6de4778a5d0946) (w 0x3243028dbd0d5d 0x4b434c82570fca 0x1340d481ad064a 0xe601c81b68193)) (q (w 0x32203cc0790b45 0x47c02440c9802a 0x4b611082f4823f 0x1bb204ec09d04a1) (w 0xe8400441a982ea 0x2de4714808903a6 0x2260c2815d0e22 0x6de08480370151))) (q (q (w 0x57414f828d06b9 0x4da0e1c16b009a 0x34c464741cb8392 0x5ac0e18a491312) (w 0xb540da416b8a22 0x14444c48d3102d6 0x8414641b59492 0x47c28b8a1d0592)) (q (w 0x1240da816b0006 0x1bba0b5c15d056e 0x70418940338066 0x57413c41b58042) (w 0x1ca40b386c28383 0x2cc34486ce8387 0xce403b83e50042 0xb5415386d71866)))))) (q (q (q (q (q (w 0x95413786cd0da6 0x235408f8167062a 0xcc0e1816102ba 0x2ce0e0817302d6) (w 0xa9c61984eb00ed 0x47c18a826f17ce 0x7040b980b311aa 0x474177407782ba)) (q (w 0xc02080770086 0x57418a407782d6 0x4765d981368167 0x2c00a80430071) (w 0x53a01cc0030246 0x1d5a09bc06b054a 0x351427d8137192e 0x202a09bc27504ee))) (q (q (w 0x30c06e416782ea 0x59c1478203042e 0x351412a8137000a 0x9d413b801b0072) (w 0xc020815d0166 0x1c52002c07702d6 0x57c0798a590396 0xcc0018041023e)) (q (w 0x1dc00d800502d6 0xb2c1dc89e68073 0x1de394811f093e 0x1dc2988e4b0771) (w 0x1b40ae811f0072 0x82002c059000a 0xc02080398086 0x5ac01981c302c2)))) (q (q (q (w 0x10e002898902e6 0x10c298830f0a65 0xcc00289890386 0x160ae811f02d6) (w 0x128c29881610071 0x47c2518a5d023e 0x128c02985308067 0x1040028033023e)) (q (w 0xd1a019c15d0006 0x14c401081971372 0x14019811f0946 0x5745a4403382ba) (w 0xb4c0024039800a 0x540b787288087 0xaf2029c00b0022 0x5ec0028105001a))) (q (q (w 0xc52006c0330072 0xae2036c343044e 0x4c03981ef1936 0x1b415e80d305b2) (w 0x47c0a9815900aa 0xe40bd800502ba 0x305202ac0430066 0x11e2036c4a70212)) (q (w 0x1ce08f84a706fe 0x1403982d9008d 0xbca023c00d0072 0x34023812f094e) (w 0x14c0bd800502ba 0x3602a80330072 0x1540ae806d05e5 0xcc01c817b00a6))))) (q (q (q (q (w 0x230a006c005001a 0xb6403e80fb123e 0x140bd8043001a 0x16019803902ba) (w 0x2502006c127003d 0x1bc0e7800906b6 0x2d2019c00b00e2 0x57408f8037117a)) (q (w 0xe429a8b788073 0xab4002815d023e 0xe6002815d023e 0x140ae811f0559) (w 0xc4c0a6806c8087 0xca023c00b0a6e 0xdc0db812f01ce 0x10c084804716f2))) (q (q (w 0xce002815d0072 0x47c01985350e21 0x2d2019c00502ba 0x1c44038815d004a) (w 0x34024402596f2 0x940208141052e 0x2f412a811f045a 0xdc05a80910036)) (q (w 0x2c14d807102ba 0x128c0028b790e22 0x48c055400d8066 0x3407e8025970a) (w 0x14c2006c00b000a 0x2de40bc84a30626 0x140ae811f0156 0xce00683850016)))) (q (q (q (w 0xdc07e81231709 0xce00580050066 0xde00580050049 0x14c418980e908e5) (w 0x1c08f80e7058e 0x424097800d0016 0xcc0ae80370946 0xe407585308073)) (q (w 0x42425180a9025e 0x1c0ae811f006e 0x2c3c0e740378066 0x42409780e706fa) (w 0x2c38880fd0066 0x574002811f001a 0x295c0e78189006e 0xcec003811f06fa))) (q (q (w 0x574084812f01ce 0x2de438880fd0066 0x340058005006e 0x57417587028067) (w 0x34005829b0776 0xdc07e80330e22 0x267c0e7400d800a 0x14c2019c11f11de)) (q (w 0x48a01bc0bf036a 0x12c64640398022 0x128c006815d1d72 0x5c0b687488087) (w 0x33c23840178d2e 0x12e0878024808f 0x15a029c0e5029d 0x31040b1405583ee))))))))) (q (q (q (q (q (q (q (w 0x340ae806f0726 0x145bc871101fa 0x14591871080af 0x14c007803f00aa) (w 0x1c4407e815d0276 0x3e02b800516f2 0x4c01f81f7066d 0x414070805302a2)) (q (w 0x57400781630272 0x2de438880fd001a 0x3e02b800502d2 0x73c009828b00f5) (w 0x4140708373007e 0x58c14d81ef0272 0x15c007806b00e2 0x3f43888b7902d2))) (q (q (w 0x3e006800502ba 0x57429f82ff0a69 0x128c08f8453024a 0x1a5c09581868027) (w 0x47c22981250026 0x3c251800d000a 0x5c02185348027 0x47c251801302f2)) (q (w 0x3c006800502ba 0x3600780050096 0x44007811b0049 0x32009c005001a) (w 0x14043800f0072 0x128c01b8534802f 0x23c00b8179023e 0x34008800f0026)))) (q (q (q (w 0x672002c00502ba 0x7ec2bb400d8b7a 0x7c00c400f83e2 0x79a00bc0490027) (w 0x822012c2c50bd6 0x9401689490baa 0x3e4139811f0c76 0x31f4012c01d0426)) (q (w 0x352016c11f009a 0x7246f9815b0506 0xb6013802c806f 0xe6026805b0305) (w 0xfe0c581ab1029 0x10e40c818b0e79 0x12e32980d102ed 0x14e3ca818b0e45))) (q (q (w 0xd04025803f07a1 0x1114021805309ee 0x47c058804d005a 0x3a04024403f8072) (w 0x66c15d80f48087 0xfe01f802d0086 0x1eba021c0190e49 0x2c4021818b0032)) (q (w 0xfe01f811f0072 0x1cc4342855b027d 0x9341a0804b103a 0x1e5c02480f707f6) (w 0xfc412811f0162 0xfe01c804d005a 0xfc08f801901f9 0x4e0098750807f))))) (q (q (q (q (w 0x1baa01fc027007d 0xfc016811f0202 0x12e01582408087 0x10c02580d70dc1) (w 0x47c37e86e70de2 0xb437682250db2 0x6443714043807e 0x47c22280cb007e)) (q (w 0x1bbc085850f0086 0xfc36d86e3023e 0xfe08f8019004e 0x89402f82410e19) (w 0x1fec01387fd0a1e 0x47c3e380b1005a 0x9c01c4043809a 0x82420e89b48073))) (q (q (w 0x10c026803f005a 0x13400e803905c2 0x4841094039807e 0x143a016c03f005a) (w 0x1cc2021c11f004e 0x10c026850b005a 0xb601380fd0072 0xb401cc11f0031)) (q (w 0xb601f80250352 0xb5c016403f8586 0x40c04b827c8087 0xac0cf831105e2) (w 0x194c0ef803f02fa 0xae026802d023e 0x614026821d1401 0xac171403f805a)))) (q (q (q (w 0xb40c2804d0306 0x194c04a809c8097 0x14e0168185023e 0x25d47408487005d) (w 0x2c40ea80530092 0x60c015821d023e 0x21c01f802d030a 0xae01f804b009a)) (q (w 0x15dc55e8cf30b1d 0x8cc1b0809903c2 0x194c0dc80351bd2 0xbe026821d0ab2) (w 0x92c10382670465 0x1564026811f006a 0x3c3a5402f805e 0x3e119865306c2))) (q (q (w 0xac01781d5122a 0x61402686530306 0x134012402b805a 0x4ca015c02b004b) (w 0x34c067813d060a 0x1aec44c8b35019a 0xb40de81d70182 0x1340f34035809a)) (q (w 0x34b409e404b840e 0x12c09981e9025a 0x47c329824b040e 0x1aea01ac035009a) (w 0x13408f8093067a 0x8440a483f880ab 0x6c202bc0350d76 0x7dc3a5405b811a)))))) (q (q (q (q (q (w 0x61402681830362 0x1d4024405f805a 0x15c057808d00be 0x60c01a80550266) (w 0xac0168185009a 0x75c06085d6806b 0x12c171405f809a 0xac02f811f0496)) (q (w 0x94026802d030a 0x26478f810c804b 0x1ae19386bb07f2 0x9543bf8605037d) (w 0x17c044805b0e96 0x4cc03580af003a 0xd40c1802500aa 0xb40c2804d0056))) (q (q (w 0x1c00a8232803b 0x61401a804d003a 0x134122401d805a 0x194c10381a0804b) (w 0xb40c287cf0f62 0x9a4365402b803a 0x754029882101c6 0x78c01f802b0612)) (q (w 0x1340c187cf0f62 0xae00e802d030a 0x1340c18043005d 0xbe015802d030a) (w 0x351427d820704cd 0xb40c2802f004a 0xac0268183003a 0xb40c2802b001e)))) (q (q (q (w 0x1340c1801d0f9e 0xae0578066801f 0x60c016818500ae 0xbe00e800f009a) (w 0x1e5c0e2828303d9 0x81c0258bc905e2 0x60c0128d4509f6 0x47c3fe8731009a)) (q (w 0x96016818500be 0x154099806b0055 0x60c007802f004a 0x740168185009a) (w 0x320c007c0270072 0x960078a1c803b 0x64a013c00f14b1 0x3c558402b84c2))) (q (q (w 0x3440d1826c805b 0x7600e801a805f 0x284a01ac00f0ca9 0x11201cc54b0a9a) (w 0x2f3428a83eb0922 0xf3a01cc03907de 0x48c0c782ff03ba 0xfe00784eb032a)) (q (w 0x10e14d898f039d 0x11e423881470221 0x76c19f4045801e 0x11c00780428097) (w 0x3c0e783530536 0x10e2e38a0f034a 0xc275828d018d 0x14e0078218808f))))) (q (q (q (q (w 0x69a02ac00f18c5 0x3c1a24057801e 0x17e00780de80b7 0x1402007c00f03d5) (w 0x8bc2e84067835a 0x1b61178b8e80d7 0x6a037c22f0455 0x44064401b80f2)) (q (w 0x1401440718016 0x91c16b80f08053 0x14c1db800c80e7 0xbb4277800c80a7) (w 0xd04036407580e6 0x7cc19f407788b6 0xc8c03885b280f3 0xd3c0ff4071864e))) (q (q (w 0x1c9439887390e56 0x1f6607821280f7 0x2263c888d71799 0x62046c07d04ad) (w 0x29c0244091822a 0x1c8c70487248127 0x7c1418084812b 0x60008ab7196e)) (q (w 0x25439e401f8092 0x24c00e801e810b 0x359c3fc401d803a 0xdc22e401f9aaa) (w 0xae015801c806f 0x7204ac2850e49 0xe7c63c40979966 0xdac54c40998b8e)))) (q (q (q (w 0x114c3d88ed70dc6 0x36451e863a813b 0x29e02680f9026a 0x29e053821505e9) (w 0x29c78f8cb3009d 0x2c404e8135003a 0x13410f822301fa 0x1e5c50386e0809f)) (q (w 0x1ec7928a7f142e 0xa0c0588445003a 0x87c111804d0136 0x13c003807d009a) (w 0x1ba003c04d0446 0x17c11180630226 0x13400e80270492 0x16942ea82f6809f))) (q (q (w 0xb8431d80c10412 0x4d407c809f0426 0x1e027800680bf 0x17c003832f05cd) (w 0x13407c804f0446 0x3441ac806c800f 0x13e026801d0b8a 0x8c0938cb3070d)) (q (w 0x7407e8007009a 0x1714068807680bf 0x18e058804d003a 0x1e84037cf371ab1) (w 0xe1c03bccb30e72 0x276401d407d81fa 0x82c60f800903b6 0x1f42e280d100c6))))))) (q (q (q (q (q (q (w 0x17c058844518fa 0x26003804d003a 0x1c943c582fb0f6d 0x59476780448077) (w 0x23c659803a808b 0x740048083000a 0xec371405f8046 0x31401f403b80ee)) (q (w 0xfe02680870156 0x20c02f80b10076 0x26003801d0012 0x1be44028a071071) (w 0x25c01187391042 0x13402b80fd070e 0x15f44b181428077 0xa8401187bf0f6e))) (q (q (w 0x17e0268007004e 0x8c02f803f012d 0x1c00480270076 0x1efc49087ac80bf) (w 0x18e39286e31dae 0x1be440280a31071 0x22c02480b9108e 0x74026805702fa)) (q (w 0xfc02f80631dbe 0x1c00480270076 0xc40244007803a 0x26026878b0f7e) (w 0x98442380310f41 0x13400e80bb0326 0x324400e800912fe 0x25c39c4009809a)))) (q (q (q (w 0x1ee40e389b08063 0x743d58bd7000e 0x2aac292403b8f62 0x6bc14180b1003a) (w 0x25fc058801d0176 0x3f400e800700b2 0x3f401d8edf0076 0x29405d403b803a)) (q (w 0x4c02440599482 0x145a02fc0070027 0x2adc00e80bb00b2 0x20202cc01d0176) (w 0x1c02f80591c82 0x16c01f4059803a 0xfe0ae80870156 0xec02c87250062))) (q (q (w 0x94003c0070126 0x2c4c025806c8063 0xf460f825906aa 0x15c00e80d10402) (w 0xee2e3804d0786 0x1e8437c8f3702fd 0x45c1b081b2807b 0x82c04c8c1f01b2)) (q (w 0x171c02680d10076 0x1e2c03087b68077 0x12e0588cb30dc6 0x1e2a016c02d000d) (w 0x1c1e18057015a 0xc43dc8e39009a 0xc600e80231966 0x74016804b0079))))) (q (q (q (q (w 0xf0c02b80310162 0x3f2003c04d000e 0x2072003c007007e 0x2f1c24980ef016e) (w 0x33c4684818d07a2 0x154019847d01da 0xbd41788b750296 0x16f42d0811906ba)) (q (w 0x8431f863d051a 0x171400c8223003a 0x1c001804d0122 0x1e9417e8796805b) (w 0xc01687910dc2 0x1c00c82230046 0x3424022402d809a 0x16f42d082cb05ea))) (q (q (w 0xc02380210c7e 0x6404885c50446 0x86016804d000e 0x860108017000d) (w 0x1c0108025002d 0x8400280188043 0x1340394007800e 0xd346b14021800e)) (q (w 0xb639887b11766 0xc600e806f0e71 0x1eac3db8ed7006d 0xb2019c0ff003a) (w 0x2c400e80330a36 0x3403d84d300ba 0x11f425482ed00a6 0x1c026801d0042)))) (q (q (q (w 0xfbc1d3400d804e 0x73c10a8bbe805b 0x96c0d2804f00ce 0x171402680d10186) (w 0x2607f80088067 0x2c401d804d1922 0x2243cb40378066 0x34019803b006e)) (q (w 0xdc00487a0806f 0x3401d80330162 0x1eaa004c04d1922 0x10a016cbd7005a) (w 0x15f4003802d093a 0x1343db81c90092 0x130c138402d803a 0xb4058848717a2))) (q (q (w 0x1ec43df87af0092 0x2600680090f16 0x7e1308aa9003d 0x7404a802b0011) (w 0x20840a280b08013 0x1ce40118a09102a 0x260068009009a 0x1eda006c2d1000d)) (q (w 0x25c3d887bf0072 0x1a015c04d00ae 0x34013802b00a2 0x13400485910492) (w 0x1c25a80208013 0xc2010c009001b 0x4a2013c01d003e 0x654360807f1306)))))) (q (q (q (q (q (w 0x1edc0e48007003a 0x24041801d0f16 0x7400f80228057 0x9c058401f8106) (w 0x840048083003e 0x8a435f401f8056 0x7400f8021832a 0x7e0158009000e)) (q (w 0x64a011cf0f0d09 0x2c407f802304be 0x1c00e819500d2 0x24015801f0106) (w 0x740108006803f 0x7e004802b003e 0x1ae412f800d0109 0x1c940048007032a))) (q (q (w 0x79a006c01d003e 0x15c1e1832b0406 0x1c0ca801d009a 0x1d2004c00d0012) (w 0x6ea006c007009a 0x55c1a081810b0e 0x26345808d730092 0x171401d8c1f0416)) (q (w 0x34002801d01a2 0xa407f804d010e 0x3a0c14b40058012 0xca401487b1000a) (w 0x2404381d1001a 0x1714026802e800b 0x307c1058d4503e6 0x21c00680d10b8a)))) (q (q (q (w 0x5c408e804d0012 0xa402080ff000a 0x1cd2002c01d0012 0x1c946488731039a) (w 0x3419481d1000a 0x24014804d010e 0x40c083827c800b 0x1e2006c007009a)) (q (w 0x834006819f0586 0x1c02681e7042a 0x1c0ae80da801b 0x24043800d000a) (w 0x60248001000b 0x74000800502a9 0xef417682648003 0x84c04681ff0aca))) (q (q (w 0xd410785cb0446 0x16026800701f2 0xc0028033002d 0x236a001c0010032) (w 0x6402682a1146e 0xc03580070002 0x40268091003a 0xc01280128007)) (q (w 0xc9c000c001061a 0x1600580008007 0x2003c3250001 0x5400040098022) (w 0x1f2c31981308017 0x1ea2006c0490002 0x1f94634800f0032 0x28412b81c90506))))) (q (w 0x664038878f0b6e 0x1f5435780650b46 0x1c0018001001a 0x124002800b0012) (w 0xc00d80488007 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h55 h59 h79 h92 h93 h94 h95 h109 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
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
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z2033,(R Z2962 u123 123)⟩,⟨Z309,(R Z1234 u120 120),Z2226,Z3602⟩,⟨Z532,(R u63 Z1560 63),(R u63 Z2398 63),Z3942⟩,⟨Z795,(R u98 Z1836 98),Z2673,Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4137 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2070,(R (R (R Z3094 u28 28) u59 59) u188 188)⟩,⟨(R Z351 u79 79),(R u92 (R u82 Z1316 82) 92),Z2255,Z3813⟩,⟨(R (R Z591 u28 28) u140 140),(R u98 (R u65 Z1689 65) 98),Z2465,(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u109 109),Z2730,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,Z1159,(R u98 Z2145 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u1 Z420 1),(R u92 Z1421 92),Z2275,Z3903⟩,⟨(R Z692 u142 142),Z1746,Z2525,Z3982⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R u126 Z2799 126),Z4079⟩⟩,⟨⟨(R u65 Z237 65),Z1191,Z2198,(R u63 Z3274 63)⟩,⟨Z486,(R u92 Z1441 92),(R Z2355 u62 62),Z3923⟩,⟨Z779,Z1791,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4008⟩,⟨Z962,Z2009,(R (R Z2884 u55 55) u184 184),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,Z2042,(R u126 Z2992 126)⟩,⟨Z318,Z1265,Z2230,Z3639⟩,⟨Z547,(R u63 Z1572 63),(R u127 Z2414 127),Z3948⟩,⟨Z815,(R u98 Z1840 98),Z2693,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2093,(R u92 Z3112 92)⟩,⟨(R Z378 u136 136),(R u92 (R u82 Z1329 82) 92),Z2259,Z3847⟩,⟨(R u92 Z601 92),(R u34 Z1720 34),Z2472,(R Z3968 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2739,Z4066⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4165,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1174,(R u98 Z2157 98),(R u63 Z3236 63)⟩,⟨(R u65 Z440 65),(R u92 Z1426 92),(R Z2297 u173 173),(R Z3908 u109 109)⟩,⟨Z706,Z1763,(R u34 (R u18 Z2551 18) 34),Z3988⟩,⟨Z935,(R (R Z1982 u55 55) u167 167),(R u127 Z2847 127),(R Z4083 u109 109)⟩⟩,⟨⟨Z261,Z1202,Z2207,Z3325⟩,⟨(R Z509 u66 66),(R u92 Z1445 92),Z2370,Z3928⟩,⟨Z783,Z1795,Z2632,Z4012⟩,⟨Z967,Z2015,Z2932,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4127 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1064 93),Z2055,(R u126 Z2998 126)⟩,⟨Z332,(R u93 Z1274 93),Z2235,Z3690⟩,⟨(R Z559 u79 79),(R (R Z1631 u28 28) u160 160),Z2435,Z3952⟩,⟨Z819,Z1854,Z2700,Z4038⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1130,(R Z2112 u109 109),(R u63 Z3135 63)⟩,⟨Z395,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2266,Z3866⟩,⟨Z618,(R u98 Z1732 98),(R Z2484 u128 128),(R Z3972 u79 79)⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R Z2750 u125 125),Z4070⟩⟩,⟨⟨(R Z218 u133 133),(R Z1180 u95 95),(R u98 Z2163 98),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u191 191)⟩,⟨(R u65 Z449 65),(R u92 Z1430 92),(R Z2302 u173 173),Z3913⟩,⟨Z719,Z1769,(R u98 (R u82 Z2577 82) 98),Z3996⟩,⟨Z948,Z1988,(R Z2855 u120 120),Z4090⟩⟩,⟨⟨Z288,Z1214,(R Z2217 u123 123),Z3489⟩,⟨Z517,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z2377 u109 109),Z3932⟩,⟨Z787,(R u34 Z1800 34),(R Z2642 u123 123),Z4020⟩,⟨(R u82 Z997 82),Z2020,(R (R Z2938 u59 59) u185 185),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4131 u109 109),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R Z2062 u120 120),Z3071⟩,⟨Z345,(R u18 Z1293 18),Z2250,Z3765⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2459 u176 176),(R Z3957 u120 120)⟩,⟨Z823,Z1867,(R (R Z2724 u55 55) u181 181),Z4042⟩⟩,⟨⟨⟨Z175,(R Z4154 u120 120),Z175,Z175⟩,(R (R Z1154 u55 55) u151 151),(R u34 Z2126 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z403,(R u92 Z1370 92),Z2271,(R Z3897 u79 79)⟩,⟨(R u93 Z650 93),(R u98 Z1739 98),Z2488,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R Z2778 u62 62),Z4074⟩⟩,⟨⟨(R u65 Z227 65),Z1185,(R (R Z2193 u59 59) u171 171),(R u63 Z3270 63)⟩,⟨Z460,(R u92 Z1437 92),Z2333,Z3918⟩,⟨(R Z723 u94 94),Z1780,Z2594,Z4004⟩,⟨Z952,Z2005,(R (R Z2880 u55 55) u184 184),Z4094⟩⟩,⟨⟨(R Z298 u66 66),(R Z1230 u120 120),(R Z2221 u123 123),Z3500⟩,⟨Z524,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u63 Z2390 63),(R Z3936 u120 120)⟩,⟨Z791,(R u98 Z1826 98),(R Z2646 u123 123),(R Z4024 u109 109)⟩,⟨(R u82 Z1008 82),Z2028,Z2958,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z2037,(R (R Z2964 u123 123) u125 125)⟩,⟨Z310,Z1235,Z2227,Z3632⟩,⟨Z541,(R u63 Z1562 63),(R u63 Z2399 63),Z3943⟩,⟨Z796,(R u98 Z1837 98),Z2681,Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),Z2076,(R (R (R Z3095 u28 28) u59 59) u188 188)⟩,⟨(R Z352 u79 79),(R u82 Z1322 82),Z2256,Z3816⟩,⟨(R u92 Z594 92),(R u98 (R u65 Z1692 65) 98),Z2466,(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u109 109),Z2732,Z4047⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,Z1161,(R u98 Z2148 98),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨(R u1 Z426 1),(R u92 Z1423 92),Z2282,Z3905⟩,⟨Z701,Z1751,Z2537,Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,(R Z2802 u120 120),Z4080⟩⟩,⟨⟨(R u65 Z238 65),Z1192,Z2200,Z3317⟩,⟨Z489,(R u92 Z1442 92),(R u126 Z2367 126),Z3925⟩,⟨Z780,Z1792,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4009 u120 120)⟩,⟨Z963,Z2010,Z2912,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4124 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1057 93),Z2044,Z2994⟩,⟨Z320,(R u93 Z1267 93),Z2231,Z3641⟩,⟨Z548,(R u63 Z1573 63),(R u127 Z2416 127),Z3949⟩,⟨Z816,(R u98 Z1841 98),(R Z2695 u120 120),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2094,(R u92 Z3113 92)⟩,⟨Z381,Z1341,Z2261,Z3848⟩,⟨(R u92 Z607 92),(R u34 (R Z1729 u2 2) 34),Z2474,(R Z3969 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2745,Z4067⟩⟩,⟨⟨(R Z193 u66 66),(R Z1176 u95 95),(R u98 Z2158 98),(R u63 Z3239 63)⟩,⟨(R u65 Z443 65),(R u92 Z1427 92),(R Z2298 u173 173),Z3909⟩,⟨Z712,Z1764,(R u34 (R u18 Z2557 18) 34),Z3991⟩,⟨Z936,(R (R Z1983 u55 55) u167 167),(R u127 Z2849 127),(R Z4084 u109 109)⟩⟩,⟨⟨Z275,Z1210,Z2209,Z3328⟩,⟨(R Z510 u66 66),(R u92 Z1446 92),(R u126 Z2371 126),Z3929⟩,⟨Z784,Z1796,Z2633,Z4014⟩,⟨(R u18 Z971 18),Z2016,(R (R Z2933 u59 59) u185 185),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4128 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R Z2058 u120 120),(R u126 Z3003 126)⟩,⟨Z333,Z1277,Z2239,Z3691⟩,⟨(R Z560 u79 79),(R u92 Z1649 92),Z2453,Z3954⟩,⟨Z820,Z1855,Z2709,Z4039⟩⟩,⟨⟨⟨Z146,Z4148,Z146,Z146⟩,(R Z1150 u151 151),(R Z2115 u109 109),(R u63 Z3136 63)⟩,⟨Z400,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2267,Z3868⟩,⟨Z620,(R u98 Z1735 98),(R Z2485 u128 128),(R Z3974 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R Z2751 u125 125),Z4071⟩⟩,⟨⟨(R u65 Z221 65),(R Z1181 u95 95),Z2170,(R u127 Z3260 127)⟩,⟨(R u65 Z450 65),(R u92 Z1432 92),Z2329,(R Z3914 u120 120)⟩,⟨(R Z720 u94 94),Z1777,(R u98 (R u82 Z2583 82) 98),(R Z3997 u109 109)⟩,⟨Z949,Z1990,Z2871,Z4091⟩⟩,⟨⟨Z293,Z1216,Z2218,Z3493⟩,⟨Z518,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2382,Z3933⟩,⟨Z788,(R u34 Z1810 34),Z2643,Z4021⟩,⟨(R u92 (R u82 Z998 82) 92),Z2021,Z2946,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R Z2063 u120 120),Z3088⟩,⟨(R Z347 u79 79),(R u18 Z1296 18),Z2252,Z3773⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R Z2460 u176 176),Z3958⟩,⟨(R Z824 u79 79),Z1872,(R (R Z2726 u55 55) u181 181),Z4043⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,(R (R Z1155 u55 55) u151 151),(R u34 Z2131 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z404,(R u92 Z1375 92),Z2272,Z3899⟩,⟨(R u93 Z652 93),(R u98 Z1740 98),Z2499,(R Z3978 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),(R Z2779 u62 62),(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z1187,(R (R Z2195 u59 59) u171 171),(R u63 Z3271 63)⟩,⟨Z471,(R u92 Z1438 92),Z2336,(R Z3919 u79 79)⟩,⟨Z736,Z1781,Z2604,Z4005⟩,⟨Z953,Z2006,(R (R Z2881 u55 55) u184 184),(R Z4095 u120 120)⟩⟩,⟨⟨Z300,(R Z1231 u120 120),(R Z2222 u123 123),Z3505⟩,⟨Z529,Z1512,(R u63 Z2392 63),Z3937⟩,⟨Z792,(R u98 Z1827 98),Z2647,Z4025⟩,⟨(R u82 Z1009 82),Z2029,(R (R Z2959 u123 123) u125 125),(R Z4114 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4120 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1033,Z2039,Z2965⟩,⟨Z314,(R Z1260 u29 29),Z2228,Z3633⟩,⟨Z542,(R u63 Z1563 63),(R u63 Z2401 63),Z3944⟩,⟨Z797,(R u98 Z1838 98),Z2682,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2077,(R (R (R Z3096 u28 28) u59 59) u188 188)⟩,⟨Z353,(R u82 Z1323 82),Z2257,Z3823⟩,⟨(R u92 Z597 92),(R u98 (R u65 Z1694 65) 98),Z2468,(R Z3966 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2733,Z4048⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4162 u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1168,(R u98 Z2151 98),(R u63 Z3232 63)⟩,⟨(R Z429 u137 137),(R u92 Z1424 92),Z2284,Z3906⟩,⟨Z702,Z1752,Z2538,Z3984⟩,⟨Z917,Z1959,(R u127 Z2843 127),Z4081⟩⟩,⟨⟨(R u65 Z239 65),Z1197,Z2201,Z3318⟩,⟨Z497,(R u92 Z1443 92),Z2368,Z3926⟩,⟨Z781,Z1793,Z2621,(R Z4010 u120 120)⟩,⟨Z964,Z2011,Z2919,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4125 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1058 93),Z2046,Z2995⟩,⟨Z329,(R u93 Z1268 93),Z2232,Z3642⟩,⟨Z554,Z1606,(R u127 Z2425 127),Z3950⟩,⟨Z817,Z1850,(R Z2696 u120 120),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4145 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1126 u94 94),Z2100,(R u92 Z3117 92)⟩,⟨Z382,(R (R Z1362 u28 28) u155 155),Z2262,Z3849⟩,⟨(R u92 Z611 92),(R u98 Z1730 98),Z2476,(R Z3970 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R Z2747 u125 125),Z4068⟩⟩,⟨⟨Z194,(R Z1177 u95 95),(R u98 Z2160 98),(R u63 Z3240 63)⟩,⟨(R u65 Z446 65),(R u92 Z1428 92),(R Z2299 u173 173),Z3911⟩,⟨Z715,Z1765,(R u34 (R u18 Z2560 18) 34),Z3992⟩,⟨Z937,(R (R Z1984 u55 55) u167 167),(R u127 Z2850 127),Z4085⟩⟩,⟨⟨Z281,Z1211,Z2211,Z3412⟩,⟨Z512,(R u93 Z1490 93),(R u126 Z2374 126),(R Z3930 u109 109)⟩,⟨Z785,Z1798,Z2636,Z4017⟩,⟨(R u18 Z974 18),Z2018,(R (R Z2934 u59 59) u185 185),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4129 u109 109) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1069 93),(R Z2060 u120 120),(R u126 Z3004 126)⟩,⟨Z336,(R u93 Z1280 93),Z2240,Z3745⟩,⟨(R Z561 u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2456 u176 176),Z3955⟩,⟨Z821,Z1860,(R (R Z2721 u55 55) u181 181),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,(R (R Z1151 u55 55) u151 151),Z2117,(R u63 Z3138 63)⟩,⟨Z401,(R (R Z1367 u59 59) u155 155),Z2268,Z3895⟩,⟨Z622,(R u98 Z1736 98),(R Z2486 u128 128),(R Z3975 u79 79)⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R Z2752 u125 125),Z4072⟩⟩,⟨⟨(R u65 Z225 65),Z1182,Z2172,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z452 65),(R u92 Z1433 92),Z2330,Z3915⟩,⟨(R Z721 u94 94),Z1778,(R u98 (R u82 Z2586 82) 98),(R Z3998 u109 109)⟩,⟨Z950,Z1999,Z2878,Z4092⟩⟩,⟨⟨(R Z295 u66 66),Z1222,(R Z2219 u123 123),Z3495⟩,⟨Z519,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u63 Z2385 63),Z3934⟩,⟨Z789,(R u34 Z1811 34),(R Z2644 u123 123),Z4022⟩,⟨(R u82 Z1000 82),Z2025,Z2947,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4135,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u18 Z1089 18),Z2064,(R (R Z3092 u59 59) u188 188)⟩,⟨(R Z348 u79 79),(R u18 Z1297 18),Z2253,Z3794⟩,⟨(R (R Z588 u28 28) u140 140),(R u34 (R u1 Z1668 1) 34),Z2462,Z3959⟩,⟨(R Z825 u79 79),Z1881,Z2727,Z4044⟩⟩,⟨⟨⟨Z177,Z4156,Z177,Z177⟩,Z1156,(R u34 Z2134 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z405,Z1381,Z2273,Z3900⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1742 98),Z2512,(R Z3979 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u126 Z2787 126),Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1188,(R (R Z2196 u59 59) u171 171),(R u63 Z3272 63)⟩,⟨Z472,(R u92 Z1439 92),Z2338,Z3921⟩,⟨Z777,Z1789,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4006⟩,⟨Z960,Z2007,(R (R Z2882 u55 55) u184 184),(R Z4096 u120 120)⟩⟩,⟨⟨Z307,(R Z1232 u120 120),Z2223,Z3553⟩,⟨Z530,Z1514,(R u63 Z2394 63),Z3938⟩,⟨Z793,(R u98 Z1828 98),Z2652,Z4026⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2031,(R (R Z2960 u123 123) u125 125),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1051 93),Z2041,(R Z2990 u62 62)⟩,⟨Z317,(R u93 Z1262 93),Z2229,Z3635⟩,⟨Z546,(R u63 Z1571 63),(R u63 Z2402 63),Z3946⟩,⟨Z814,(R u98 Z1839 98),Z2683,Z4031⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2083,Z3111⟩,⟨Z372,(R u92 (R u82 Z1328 82) 92),Z2258,Z3842⟩,⟨(R u92 Z599 92),(R u98 (R u65 Z1695 65) 98),Z2470,(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2736,Z4065⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4163 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1171,(R u98 Z2154 98),(R u63 Z3235 63)⟩,⟨(R u65 Z437 65),(R u92 Z1425 92),Z2293,Z3907⟩,⟨Z704,Z1754,Z2539,Z3987⟩,⟨Z926,(R (R Z1979 u55 55) u167 167),(R u127 Z2846 127),Z4082⟩⟩,⟨⟨Z249,Z1200,Z2203,Z3324⟩,⟨Z498,(R u92 Z1444 92),(R u126 Z2369 126),Z3927⟩,⟨Z782,Z1794,Z2623,Z4011⟩,⟨Z966,Z2013,Z2922,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4126 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1063 93),Z2052,(R u126 Z2997 126)⟩,⟨Z330,(R u93 Z1273 93),Z2233,Z3649⟩,⟨Z558,(R (R Z1629 u28 28) u160 160),(R (R Z2430 u79 79) u109 109),(R Z3951 u109 109)⟩,⟨Z818,Z1852,(R Z2699 u120 120),Z4037⟩⟩,⟨⟨⟨Z139,(R Z4146 u120 120),Z139,Z139⟩,Z1129,Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨Z383,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2265,Z3854⟩,⟨Z613,(R u98 Z1731 98),(R Z2482 u128 128),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R Z2748 u125 125),(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1179 u95 95),(R u98 Z2161 98),(R u63 Z3246 63)⟩,⟨(R u65 Z447 65),(R u92 Z1429 92),(R Z2300 u173 173),Z3912⟩,⟨(R Z718 u94 94),Z1766,(R u34 (R u18 Z2561 18) 34),Z3994⟩,⟨Z940,Z1985,(R u127 Z2852 127),Z4086⟩⟩,⟨⟨Z287,Z1213,Z2214,Z3488⟩,⟨Z513,(R (R (R u93 Z1494 93) u94 94) u95 95),(R u126 Z2375 126),Z3931⟩,⟨Z786,Z1799,(R Z2641 u123 123),Z4019⟩,⟨(R u18 Z983 18),Z2019,(R (R Z2935 u59 59) u185 185),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4130 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1072,(R Z2061 u120 120),Z3015⟩,⟨Z342,Z1285,Z2242,Z3756⟩,⟨(R Z563 u79 79),Z1659,(R Z2458 u176 176),Z3956⟩,⟨Z822,Z1866,(R (R Z2722 u55 55) u181 181),Z4041⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R (R Z1153 u55 55) u151 151),(R u34 Z2122 34),(R u126 Z3220 126)⟩,⟨Z402,(R u92 Z1369 92),Z2269,Z3896⟩,⟨Z631,(R u98 Z1737 98),(R Z2487 u128 128),(R Z3976 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2753,Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1184,(R (R Z2191 u59 59) u171 171),(R u63 Z3269 63)⟩,⟨Z455,(R u92 Z1436 92),Z2331,Z3916⟩,⟨(R Z722 u94 94),Z1779,(R u98 (R u82 Z2587 82) 98),Z4000⟩,⟨Z951,Z2002,Z2879,Z4093⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R Z2220 u123 123),Z3496⟩,⟨Z522,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u63 Z2388 63),Z3935⟩,⟨Z790,(R u34 Z1813 34),(R Z2645 u123 123),Z4023⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2026,Z2948,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),Z2065,(R (R (R Z3093 u28 28) u59 59) u188 188)⟩,⟨(R Z350 u79 79),(R u18 Z1306 18),Z2254,Z3799⟩,⟨(R (R Z590 u28 28) u140 140),(R u34 (R u1 Z1669 1) 34),Z2463,(R Z3962 u79 79)⟩,⟨(R Z827 u79 79),Z1894,Z2729,Z4045⟩⟩,⟨⟨⟨Z184,(R Z4158 u120 120),Z184,Z184⟩,Z1158,(R u34 Z2137 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2274,Z3901⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z2513,Z3981⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R u126 Z2788 126),Z4077⟩⟩,⟨⟨(R u65 Z233 65),Z1190,Z2197,(R u63 Z3273 63)⟩,⟨(R Z484 u2 2),(R u92 Z1440 92),(R Z2354 u62 62),Z3922⟩,⟨Z778,Z1790,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4007⟩,⟨Z961,Z2008,(R (R Z2883 u55 55) u184 184),Z4097⟩⟩,⟨⟨Z308,(R Z1233 u120 120),Z2224,Z3559⟩,⟨Z531,(R (R Z1525 u29 29) u62 62),(R u63 Z2396 63),(R Z3940 u79 79)⟩,⟨Z794,(R u98 Z1829 98),Z2670,Z4027⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2032,(R (R Z2961 u123 123) u125 125),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
