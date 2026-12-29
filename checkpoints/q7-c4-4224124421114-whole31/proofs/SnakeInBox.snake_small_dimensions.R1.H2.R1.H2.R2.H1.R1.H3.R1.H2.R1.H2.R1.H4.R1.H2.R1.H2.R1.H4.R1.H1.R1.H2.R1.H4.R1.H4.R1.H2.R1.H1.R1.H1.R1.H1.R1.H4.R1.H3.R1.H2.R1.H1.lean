import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16174686353) (lf 53332287348821) (lf 3440927)) (node (lf 10403094675) (lf 16980091067) (lf 139103053652125) (lf 3162467)) (node (lf 102815008776339) (lf 50033081294923) (lf 1630362445917274154) (lf 1245208)) (node (lf 15637749927) (lf 132505178595529) (lf 13724936101522781667380) (lf 123159932829786))) (node (node (lf 13356032135) (lf 7852236853) (lf 123709622493337) (lf 3326265)) (node (lf 1237015) (lf 1515697) (lf 12986944728738600517712) (lf 3375473)) (node (lf 14832345243) (lf 981897982156300426) (lf 62129722466349) (lf 123155772080156)) (node (lf 129205167022219) (lf 50033618231379) (lf 1693423835615526968) (lf 133057014022256))) (node (node (lf 11476885643) (lf 101716906541208) (lf 120410684874907) (lf 3342661)) (node (lf 963857191877664902) (lf 56630151012359) (lf 1892455) (lf 3506553)) (node (lf 1843359) (lf 14832771277) (lf 13577380161132188991568) (lf 138549069316126)) (node (lf 15906349229) (lf 1089988771796639890) (lf 1056863) (lf 15906349229))) (node (node (lf 3154370567) (lf 103366643761306) (lf 68725987057693) (lf 3408215)) (node (lf 50029725442059) (lf 5436416071) (lf 62129454243913) (lf 3539327)) (node (lf 1324083581899038726) (lf 1712209) (lf 1666395641519816754) (lf 133053390143546)) (node (lf 62125695639569) (lf 48934106587159) (lf 3326211) (lf 62125695639569)))) (node (node (node (lf 9799024774) (lf 1378133375302656018) (lf 5973401625) (lf 3195173)) (node (lf 12013723795) (lf 16980091061) (lf 6510338135) (lf 3408231)) (node (lf 120409073901723) (lf 58829979639883) (lf 129758144512202) (lf 123155503644696)) (node (lf 15637749897) (lf 132505178595473) (lf 138554908754132) (lf 133055537627226))) (node (node (lf 40133852274697) (lf 16443154611) (lf 977398781112287384) (lf 3506491)) (node (lf 47830836371475) (lf 696397) (lf 12987084341976316444752) (lf 3482023)) (node (lf 2080595991) (lf 5436448843) (lf 132507057873101) (lf 133051376877596)) (node (lf 1053944578930204810) (lf 50033618214931) (lf 68726792364093) (lf 1053944578930204810))) (node (node (lf 24740957921293) (lf 33539064422427) (lf 990912328639266970) (lf 3424585)) (node (lf 31337759301653) (lf 118211393167559) (lf 1612345848116068390) (lf 3391869)) (node (lf 1843357) (lf 1695823) (lf 132507057856721) (lf 1687630)) (node (lf 3288719399) (lf 6241820755) (lf 1056893) (lf 3288719399))) (node (node (lf 1187857) (lf 33539064504349) (lf 123709890978005) (lf 3391835)) (node (lf 32437673615371) (lf 7047094345) (lf 57731273269289) (lf 1179664)) (node (lf 95668787273862) (lf 53331750412305) (lf 16443662547) (lf 126457662455886)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 3514795) (lf 132503030849709)))) (node (node (node (lf 581639) (lf 133603213598867) (lf 6510288969) (lf 3211559)) (node (lf 14161436819) (lf 139100905906333) (lf 6376087631) (lf 3178857)) (node (lf 8043492070650799079562) (lf 12175328513094859710474) (lf 1941613) (lf 133051108442136)) (node (lf 58827831861259) (lf 132505178546321) (lf 1990887) (lf 131956428636256))) (node (node (lf 900812294115631238) (lf 16443154581) (lf 51133398278171) (lf 3277119)) (node (lf 118207768879251) (lf 1745101) (lf 123709823844560) (lf 3424627)) (node (lf 10671571094) (lf 6241787981) (lf 139104396091565) (lf 102265185058846)) (node (lf 4094042157) (lf 12470512453668838203410) (lf 14020102025498287898684) (lf 4094042157))) (node (node (lf 2080514059) (lf 11584834534455803985946) (lf 53332555817037) (lf 3457357)) (node (lf 7969822186296669536392) (lf 127007083520135) (lf 128108608413863) (lf 3506557)) (node (lf 1843345) (lf 5302214727) (lf 132506990739664) (lf 1884262)) (node (lf 96768768688294) (lf 16443416787) (lf 1056865) (lf 96768768688294))) (node (node (lf 10035389090457605734408) (lf 68723570860061) (lf 121510733455517) (lf 3318163)) (node (lf 87421711769739) (lf 15638012103) (lf 132506789404873) (lf 123154966773776)) (node (lf 3288670247) (lf 62127843418129) (lf 16309182643) (lf 138552290541646)) (node (lf 11879702673) (lf 14564384979) (lf 3244303) (lf 11879702673)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 123709622509781) (lf 3211569)) (node (lf 29139004497941) (lf 4228243487) (lf 6375989279) (lf 3441003)) (node (lf 10478164980977407000588) (lf 129207314784459) (lf 68726792478797) (lf 102265050841116)) (node (lf 129205167038635) (lf 8855446076609906966672) (lf 7852597337) (lf 133056342933606))) (node (node (lf 352267) (lf 3825541145) (lf 12765570287405265141786) (lf 3195205)) (node (lf 118208171532435) (lf 56630151028807) (lf 194621209395299) (lf 3375481)) (node (lf 10671562897) (lf 14027432139) (lf 1080994218401956012) (lf 126454441230366)) (node (lf 12684992683) (lf 133605361377491) (lf 139104597410012) (lf 12684992683))) (node (node (lf 5301854225) (lf 103916399583387) (lf 68725987057749) (lf 3490127)) (node (lf 32437673631771) (lf 963883583378350214) (lf 15503777959) (lf 3408255)) (node (lf 1482921) (lf 114363102478534) (lf 1990771) (lf 2064508)) (node (lf 1450033) (lf 16443482325) (lf 3195139) (lf 1450033))) (node (node (lf 3422740499) (lf 11658900734476825231388) (lf 139103322218709) (lf 3473761)) (node (lf 120407060603027) (lf 14027399305) (lf 131957033337000) (lf 133050571571216)) (node (lf 7046832169) (lf 123709085573325) (lf 7852679253) (lf 128657222615126)) (node (lf 16174686381) (lf 14430134423) (lf 3244315) (lf 16174686381))))) (node (node (node (node (lf 1138823) (lf 8855234388183685070992) (lf 53332287348809) (lf 3490079)) (node (lf 12013707411) (lf 139100906021045) (lf 8265136760400524181660) (lf 3309923)) (node (lf 120407194820755) (lf 58829174317131) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 15637815465) (lf 114912858284177) (lf 139104664576181) (lf 126458467762266))) (node (node (lf 891803995751907463) (lf 12416622771) (lf 123709622395033) (lf 3359035)) (node (lf 17044108140563) (lf 12617973936) (lf 12987084341976450695256) (lf 3408241)) (node (lf 14832607389) (lf 1053955576194228362) (lf 68726792233005) (lf 126454307012636)) (node (lf 837765199746654346) (lf 63227757764691) (lf 2072701) (lf 138554572243056))) (node (node (lf 13624369291) (lf 1531963) (lf 120960977617098) (lf 3162439)) (node (lf 963857191810515078) (lf 56630687883271) (lf 57731273482311) (lf 3187075)) (node (lf 10537345169) (lf 15906513101) (lf 13577380161132188991536) (lf 1425454)) (node (lf 15906218125) (lf 1089990970819895442) (lf 1056831) (lf 15906218125))) (node (node (lf 5301854215) (lf 846779546229620890) (lf 68725718556701) (lf 3424599)) (node (lf 50031738724379) (lf 5973286983) (lf 62129454243881) (lf 83572547584016)) (node (lf 96218610196615) (lf 53331750412365) (lf 1666395641519685682) (lf 117661569302606)) (node (lf 11215841098488869093392) (lf 48934106488855) (lf 3416479) (lf 11215841098488869093392)))) (node (node (node (lf 1105927) (lf 1378164161628233746) (lf 6510288981) (lf 3227941)) (node (lf 14161207443) (lf 16980091053) (lf 6510338127) (lf 3424615)) (node (lf 120409073868947) (lf 50033081278475) (lf 129758144512170) (lf 126454038577176)) (node (lf 1400875) (lf 132506252353741) (lf 138554908754100) (lf 138553095848026))) (node (node (lf 92918464454791) (lf 12685090997) (lf 1008925627905540248) (lf 3522875)) (node (lf 47830836371463) (lf 178126521466952) (lf 15101305049) (lf 3506545)) (node (lf 34636696870935) (lf 6241755211) (lf 132507057873069) (lf 138548935098396)) (node (lf 1053944579064422538) (lf 63227757748243) (lf 14020102025498824900700) (lf 1053944579064422538))) (node (node (lf 42333143965709) (lf 34638576115739) (lf 120410617757850) (lf 3162443)) (node (lf 31337759301641) (lf 127007486189767) (lf 1612345298024710182) (lf 3416479)) (node (lf 1253521) (lf 44535523139655) (lf 132507057856689) (lf 1753174)) (node (lf 3154468903) (lf 7852499029) (lf 8658067569) (lf 3154468903))) (node (node (lf 1140957193) (lf 68723570860085) (lf 123709890977997) (lf 3473755)) (node (lf 50031738740763) (lf 99135754527527676485877768) (lf 7584161865) (lf 113259361976336)) (node (lf 126455515512999) (lf 62127843434513) (lf 16443662515) (lf 128656685744206)) (node (lf 11879702697) (lf 12617996333166656798742) (lf 3547567) (lf 11879702697)))) (node (node (node (lf 2617434119) (lf 133052988022930) (lf 53332287234073) (lf 3309863)) (node (lf 7748434236364146507923) (lf 9298010295745849426076) (lf 6376087583) (lf 3309929)) (node (lf 8043618171440365453450) (lf 12175328519691929477130) (lf 68727060930667) (lf 138548666662936)) (node (lf 10994520702001000833034) (lf 132506252353681) (lf 1990871) (lf 133055940280416))) (node (node (lf 900812294652559497) (lf 9002857885867424759956) (lf 12765570287955625001034) (lf 3350935)) (node (lf 87421443301511) (lf 14228750536) (lf 1859683) (lf 3473779)) (node (lf 10671595673) (lf 7315529805) (lf 139104127393965) (lf 113260301500446)) (node (lf 7315267629) (lf 120410953392339) (lf 139104664527069) (lf 7315267629))) (node (node (lf 5301739531) (lf 11584825526706189451290) (lf 68725987057755) (lf 3359055)) (node (lf 1269787) (lf 127008023109831) (lf 15504007367) (lf 3539325)) (node (lf 1008893188419813520) (lf 12322848423588720623686) (lf 132506990739632) (lf 1917034)) (node (lf 11812593834) (lf 14295916693) (lf 8657969249) (lf 11812593834))) (node (node (lf 14027202705) (lf 68723570810909) (lf 139103053766861) (lf 3375457)) (node (lf 102815008792731) (lf 13490512009) (lf 132506789404841) (lf 126453501706256)) (node (lf 3825541159) (lf 62128917192777) (lf 1099011914909499570) (lf 119861129461846)) (node (lf 16174686383) (lf 14564384967) (lf 3522833) (lf 16174686383)))) (node (node (node (lf 13355786375) (lf 4094107701) (lf 119311441764505) (lf 3277107)) (node (lf 46731190542357) (lf 1432179320012783646) (lf 1843297) (lf 3457387)) (node (lf 10478164998020038606868) (lf 129207314800843) (lf 68726792478765) (lf 113260167282716)) (node (lf 102816082649227) (lf 8855446076609906933904) (lf 1693423836420964440) (lf 138553901154406))) (node (node (lf 614411) (lf 1405154423310975000) (lf 121510733439179) (lf 3227973)) (node (lf 118208171532423) (lf 56630687899719) (lf 15705358563) (lf 3408249)) (node (lf 1302681) (lf 14832738507) (lf 1135037413930401964) (lf 128653464518686)) (node (lf 15906218155) (lf 120410953375891) (lf 139104597409980) (lf 15906218155))) (node (node (lf 5301985297) (lf 102816351084699) (lf 53332555767837) (lf 3277139)) (node (lf 50029859676187) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3441023)) (node (lf 1482925) (lf 13960339658) (lf 64329148424243) (lf 117660227125306)) (node (lf 26941189365777) (lf 16443416725) (lf 3227907) (lf 26941189365777))) (node (node (lf 5570224147) (lf 12685107381) (lf 139103322218701) (lf 3490145)) (node (lf 102814874558603) (lf 15638143177) (lf 1925227) (lf 138548129792016)) (node (lf 7046897705) (lf 132505178595533) (lf 7852679221) (lf 131955757547606)) (node (lf 11879653521) (lf 14430036119) (lf 3375389) (lf 11879653521))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 6510288983) (lf 3522847)) (node (lf 14161191059) (lf 139100906021037) (lf 9298167940976408625308) (lf 3342691)) (node (lf 102815008776331) (lf 58829979623499) (lf 130307900334251) (lf 117657945423896)) (node (lf 12416524425) (lf 132506252353743) (lf 134706483601589) (lf 128657491050586))) (node (node (lf 1122313) (lf 12685058227) (lf 1008925627905638600) (lf 3391803)) (node (lf 47830433718291) (lf 630857) (lf 12987084341976450695248) (lf 3441009)) (node (lf 8117414155484147122316) (lf 1053962173263995018) (lf 13429788191944845393964) (lf 128653330300956)) (node (lf 1053944579064430763) (lf 63228026200147) (lf 68727329366077) (lf 1053944579064430763))) (node (node (lf 13624500363) (lf 34638710399003) (lf 120960977617050) (lf 3211591)) (node (lf 1253401) (lf 12027664488512367419398) (lf 1612345848116297798) (lf 3219847)) (node (lf 1286297) (lf 15906611405) (lf 13577380161132188794928) (lf 133052584837166)) (node (lf 1433647) (lf 1744981) (lf 778303) (lf 1433647))) (node (node (lf 5301985311) (lf 102816283967642) (lf 68725718491165) (lf 3490135)) (node (lf 32437673615379) (lf 7047028807) (lf 7047274569) (lf 85771570872336)) (node (lf 127005338443943) (lf 53331750412361) (lf 1666395090623021106) (lf 119860592590926)) (node (lf 11879702701) (lf 47834326425623) (lf 3449251) (lf 11879702701)))) (node (node (node (lf 188423) (lf 102816485367955) (lf 53332287332377) (lf 3309861)) (node (lf 12013756563) (lf 16980091037) (lf 6510338079) (lf 3457383)) (node (lf 120409073868939) (lf 58829979607051) (lf 129758144315562) (lf 128653061865496)) (node (lf 58827831877675) (lf 132505178579089) (lf 134706416484532) (lf 126458870415456))) (node (node (lf 110512261177481) (lf 16443187381) (lf 1008925627771322520) (lf 3244349)) (node (lf 10256777027746147745798) (lf 1679561) (lf 15101305041) (lf 3359091)) (node (lf 10551960982613777399830) (lf 7315497035) (lf 139104127639757) (lf 95668115193886)) (node (lf 4094009387) (lf 63228026183699) (lf 14020102025498824900668) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 32439015923739) (lf 1810525) (lf 3195211)) (node (lf 10330573028832560988168) (lf 113812943986823) (lf 15638257863) (lf 3441021)) (node (lf 15100747921) (lf 5436465227) (lf 132507057660081) (lf 1785946)) (node (lf 4228243495) (lf 14564368595) (lf 8658067553) (lf 4228243495))) (node (node (lf 3288473613) (lf 33539064438813) (lf 139103322218715) (lf 3490139)) (node (lf 85231410240267290920763402) (lf 14027399367) (lf 7584161833) (lf 117657408552976)) (node (lf 126455112851590) (lf 62128917192781) (lf 16309313747) (lf 131955220676686)) (node (lf 97318524493969) (lf 12617996332616565440534) (lf 3383707) (lf 97318524493969)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 6510288921) (lf 3244331)) (node (lf 1220629) (lf 4228341807) (lf 6376054863) (lf 3359083)) (node (lf 1286173) (lf 120410416455883) (lf 62129722712141) (lf 86871887822876)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 1892567) (lf 138553498501216))) (node (node (lf 1138699) (lf 1515577) (lf 12765570287955625000986) (lf 3547567)) (node (lf 118208171548823) (lf 1630279) (lf 63229100089443) (lf 3309941)) (node (lf 10671595665) (lf 7315628109) (lf 1135039063399416012) (lf 119857371365406)) (node (lf 7315365933) (lf 133605361361107) (lf 139104664395965) (lf 7315365933))) (node (node (lf 5301739527) (lf 11584834533905444192282) (lf 53332555816989) (lf 3408207)) (node (lf 17044376608787) (lf 118211393151111) (lf 15504007335) (lf 3359103)) (node (lf 160532187676712) (lf 114912858300615) (lf 132506990543024) (lf 1966192)) (node (lf 11812593830) (lf 14832836821) (lf 3162371) (lf 11812593830))) (node (node (lf 936845489248239752) (lf 68723570745373) (lf 121510733389981) (lf 3408225)) (node (lf 120407194837147) (lf 14564335817) (lf 132506789159081) (lf 128652524994576)) (node (lf 7046766631) (lf 53331750363153) (lf 2007157) (lf 123159664394326)) (node (lf 132503030849681) (lf 14564384919) (lf 3211543) (lf 132503030849681)))) (node (node (node (lf 11208417415) (lf 7852204085) (lf 123709622509769) (lf 3309875)) (node (lf 117108257235091) (lf 1548473) (lf 53332690051161) (lf 3244397)) (node (lf 10478164998020038606860) (lf 120410416439435) (lf 68727060930637) (lf 117658213859356)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 1693423836420964408) (lf 131957099724906))) (node (node (lf 5033385995) (lf 12416622745) (lf 121510733439131) (lf 3260741)) (node (lf 963857191877664914) (lf 56630687948871) (lf 16242229475) (lf 3424633)) (node (lf 15100797081) (lf 15906480331) (lf 1135039063399170220) (lf 131951999451166)) (node (lf 12685025453) (lf 133605361344659) (lf 139104597278908) (lf 12685025453))) (node (node (lf 3154370571) (lf 103366643826858) (lf 68725987057741) (lf 3342675)) (node (lf 32437539397651) (lf 1035945575462789254) (lf 1908841) (lf 3473791)) (node (lf 12081004712) (lf 13960339654) (lf 63228563054643) (lf 119859250413626)) (node (lf 62125695688721) (lf 9003002018649834406036) (lf 3260675) (lf 62125695688721))) (node (node (lf 5570256915) (lf 12685107373) (lf 139103322218653) (lf 3514795)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 11879653543) (lf 114912858316945) (lf 8389566549) (lf 133055269191766)) (node (lf 16174686377) (lf 972895731106496662) (lf 3522845) (lf 16174686377))))) (node (node (node (node (lf 1204363) (lf 63225878454323) (lf 53332287348761) (lf 3178789)) (node (lf 10403111059) (lf 139100906021021) (lf 6510338139) (lf 3359079)) (node (lf 120407194820747) (lf 50032947060747) (lf 130307900137643) (lf 119856968712216)) (node (lf 15637881001) (lf 123709085573265) (lf 139104664330421) (lf 131956025983066))) (node (node (lf 22541666230281) (lf 12148170901) (lf 1008925627905638552) (lf 3473723)) (node (lf 47830836387863) (lf 696393) (lf 12987084341976450662480) (lf 3457393)) (node (lf 1302559) (lf 1679437) (lf 139104396091627) (lf 131951865233436)) (node (lf 1053937981860438154) (lf 63228026216531) (lf 68727329235005) (lf 1053937981860438154))) (node (node (lf 15944059559947) (lf 33539064487979) (lf 120960977551514) (lf 3342663)) (node (lf 13745439023113) (lf 12027736546106405347334) (lf 1612345848116297766) (lf 3375485)) (node (lf 1286289) (lf 15906480269) (lf 13577380161131920359472) (lf 1523770)) (node (lf 3288719403) (lf 5973385299) (lf 210015311609918) (lf 3288719403))) (node (node (lf 9961593105863934033926) (lf 1548349) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 50029859659795) (lf 5973352521) (lf 7047274537) (lf 86871082516496)) (node (lf 127005338427527) (lf 62128917192783) (lf 16443662563) (lf 123159127523406)) (node (lf 97318524526737) (lf 12617996333166656897094) (lf 3482023) (lf 97318524526737)))) (node (node (node (lf 319495) (lf 133603213615283) (lf 5973385241) (lf 3162407)) (node (lf 14161240211) (lf 139100905971869) (lf 6376087639) (lf 3506535)) (node (lf 6862900449933387776138) (lf 12175256455500821782538) (lf 129207784521898) (lf 131951596797976)) (node (lf 58827831894059) (lf 132506252353737) (lf 138554908508340) (lf 128657893703776))) (node (node (lf 756688309946753158) (lf 16443220149) (lf 1794139) (lf 3309885)) (node (lf 87421443301523) (lf 1745097) (lf 15101272273) (lf 3391859)) (node (lf 10671579287) (lf 5167996941) (lf 139104396091597) (lf 1294366)) (node (lf 7315234859) (lf 12470404365078758055954) (lf 14020102025498824769596) (lf 7315234859))) (node (node (lf 918828892453707914) (lf 11584834534455804051482) (lf 53332555817045) (lf 3342667)) (node (lf 10330573028832560971784) (lf 118210990497927) (lf 15638257831) (lf 3473789)) (node (lf 1843353) (lf 5436465223) (lf 132506789224625) (lf 1835104)) (node (lf 97318524510375) (lf 14832804051) (lf 1056881) (lf 97318524510375))) (node (node (lf 5435957261) (lf 68723570860077) (lf 139103053766869) (lf 3244381)) (node (lf 87421711769747) (lf 14564270279) (lf 13282160193960348811304) (lf 119856431841296)) (node (lf 1384489) (lf 53331750395921) (lf 16309313715) (lf 133054732320846)) (node (lf 132503030849705) (lf 119311441748167) (lf 3211535) (lf 132503030849705)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 5973286937) (lf 3309867)) (node (lf 15944596496403) (lf 4228341791) (lf 6376054815) (lf 3391851)) (node (lf 10478020865789331144716) (lf 129206509478091) (lf 62129722712109) (lf 1277980)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 16242229462) (lf 131956831289446))) (node (node (lf 221195) (lf 3825639449) (lf 12765570287955624935450) (lf 3178821)) (node (lf 118207768879239) (lf 47834058006599) (lf 194620672491619) (lf 3252619)) (node (lf 1302685) (lf 100344827939109294114947084) (lf 1135039063399415980) (lf 123155906297886)) (node (lf 11879686315) (lf 120410819158163) (lf 139104127525053) (lf 11879686315))) (node (node (lf 3154370577) (lf 103916399648939) (lf 68725718605853) (lf 3457359)) (node (lf 17044376608779) (lf 127007486173319) (lf 127008828350631) (lf 3383707)) (node (lf 1417385) (lf 114363102478534) (lf 132506722107568) (lf 1982578)) (node (lf 11745444006) (lf 16443449557) (lf 3187075) (lf 11745444006))) (node (node (lf 1204243) (lf 11658617006051033448476) (lf 139103053766813) (lf 3440993)) (node (lf 102814874558611) (lf 15638077641) (lf 128108541313192) (lf 131951059927056)) (node (lf 3825606697) (lf 62128917192721) (lf 8389566579) (lf 126458199326806)) (node (lf 11879686289) (lf 14430134471) (lf 3522841) (lf 11879686289)))) (node (node (node (lf 13355901063) (lf 4094074901) (lf 119311441666201) (lf 3309881)) (node (lf 954848893111279762) (lf 1548465) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 12684861595) (lf 129206509461643) (lf 68727060930605) (lf 119857237147676)) (node (lf 129204361715851) (lf 1728595) (lf 1693423836420833336) (lf 133056611369066))) (node (node (lf 13624254603) (lf 12416524441) (lf 121510733373595) (lf 3293509)) (node (lf 963853893275631750) (lf 47834057990151) (lf 16242262243) (lf 3449251)) (node (lf 1302673) (lf 13758980237) (lf 1974385) (lf 133051511095326)) (node (lf 15906250925) (lf 981902380739747986) (lf 139104060407996) (lf 15906250925))) (node (node (lf 5301854219) (lf 103366643826842) (lf 53332555702301) (lf 3359063)) (node (lf 50029725442067) (lf 1646665) (lf 7584161895) (lf 3506559)) (node (lf 1368103) (lf 13893189830) (lf 1666395641519816786) (lf 123157785346106)) (node (lf 62125695672337) (lf 1761367) (lf 3293443) (lf 62125695672337))) (node (node (lf 5570453523) (lf 12685107357) (lf 139103053717661) (lf 3539297)) (node (lf 120409073885339) (lf 1663051) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 12416524455) (lf 123709085573321) (lf 8389566517) (lf 138552827412566)) (node (lf 132503030800529) (lf 1777753) (lf 3359007) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e961b3848b06a5 0xd6a3d3c2f50565 0xbb41ad47a986c2 0x1b5c34347ab86be) (w 0x17fe36b85fe8d0f 0x137c385c4150e15 0x1e4420a870e8f5b 0x1ebe1be835a8e1f)) (q (w 0x97a385c70b0f19 0x1afc35e47b181a6 0x1af435f86a48f67 0x107e20f82b28d4b) (w 0x1af43dac6bf0ced 0x167c3dcc4a70f6f 0x1ef626f859a8f77 0x171a3dfc5ff0ce5))) (q (q (w 0x1b523e0c5ed0daa 0x171c33987c38dae 0x188a3e3c4a70f8b 0xddc37947c98dae) (w 0xddc37347cb8f2e 0x19c430647cd8e7a 0x1f3e15581550c7e 0x132c346c5e70d19)) (q (w 0x1f0e3e186b88fa3 0x1f563de87d38b8e 0xd7a3ebc31b0885 0xb541af47d9856a) (w 0x1e9a3eec0090fb7 0xce41ae47df8672 0x1b5436b86a08fc3 0xdf41c182b28dab)))) (q (q (q (w 0x1f8e2f5860486fb 0x149431d86b70d39 0x6740eb45258556 0x1f961b0835c8d3b) (w 0x1b823f3c6df0b8d 0x181630285c70bd6 0x1dca3f4c377094d 0x1e023f5c4870912)) (q (w 0x1fb63f58775091e 0x1c1422a81330e39 0x129420284150ee6 0x8440044773894e) (w 0xbc426884f68fdf 0x15fc13585ac89a3 0xdec159426b8b92 0x74a3f8c2ed05b6))) (q (q (w 0x6ec2dd47f383d2 0x149c2a847f58372 0x1fe629385088fef 0x19d23fdc23d02b9) (w 0x19ea3fec6c90d96 0x1aa432b47ff8cfa 0x196633e86588caf 0x3e607c80fd0011)) (q (w 0x19cc333c6d70ccd 0x18a62f486289003 0x19b2401c6cb0c49 0x199c36346298c52) (w 0x11ac1bf82b2900b 0x1b6e36d85c6900f 0x202623d84790565 0x107a3fdc23f0ff5))))) (q (q (q (q (w 0xde4159441b8836 0x40c0838008883f 0x203635f86629017 0x16e2407c6d70cbd) (w 0x2046159858d0686 0xaca409c0870185 0x10143a5481588e6 0x203c33948178e9e)) (q (w 0x206e36586c89033 0x5722f4c5e90c05 0x18dc155460383ca 0x207e32f83ea903b) (w 0x180a410c08b0889 0x6dc12e460383d6 0x97a411c27d0546 0x42409848258502))) (q (q (w 0x1d7c244875a904f 0x41408080088eb7 0x20a608281308ebf 0xa8a415c19d0a19) (w 0x1ff4254482d83e6 0x20c624484a4905f 0x19cc419c6d70ca5 0x20de1c78808906b)) (q (w 0x1984334c6cb0cd1 0x1d0441b873c9073 0x20f6169835c9077 0x202441fc2c906b9) (w 0x1d6441b87549083 0x210e2e88736906f 0x110a422c5d10e9d 0x137c2644847863a)))) (q (q (q (w 0x212e25a873a9093 0x155a426c19b03a5 0xbdc27b47f18fe2 0x752427c5550aa6) (w 0x19f436f485183d6 0x173c2e887908dbf 0xbd417d855690a7 0xbd419c839c90ab)) (q (w 0x1a9a42bc35d06be 0x143425f46a78bce 0x115c3c0450d8086 0xbf2390c7210f2a) (w 0x14f242cc38109e2 0xac41ce485b8686 0x12243a7485d855e 0x1a5636b869490bf))) (q (q (w 0x1a942d048618d72 0xb5c1ae48638a82 0x219e0c7825090cb 0xa7412f486984e2) (w 0x55c0ad824090d7 0xad41cf83fc90db 0x21c60ec81d490df 0x974130808d0425)) (q (w 0x1ac635f86b090e7 0x154a43ac6d70d59 0xd0c29d48778a22 0x61c43cc5570aa6) (w 0x21f616a835c90f7 0x8a05ac0b50261 0x1234397487f85aa 0x1b32441c74f1103)))))) (q (q (q (q (q (w 0x221635e85af0bca 0x22443c48b0e91 0xc74444c0bb0172 0x1f2a445c44b0262) (w 0x12a428883610aaa 0x170439184610b56 0xd842aa877a8e47 0x16ac25485110a26)) (q (w 0x1f2e2e0871d08c2 0x16bc08482710e8d 0x1c5c1cf84611116 0x165439184b50abe) (w 0x1e72391c5c10f96 0x14441b083770aaa 0x1bd423085ab0952 0x1e82446c5c10e4a))) (q (q (w 0x144428983610aaa 0x1ca423085ab0952 0x22343e587230b26 0x179435686c90cee) (w 0x1aec35e85ed0bc6 0x17962e0859f0d72 0x1ab63bd85930f41 0x1af637c85930dd9)) (q (w 0x155c17884cd09ed 0xd741bb86ad10f6 0xdec29d46f986c2 0x1e62391c5570aa6) (w 0x1df2394c5950b26 0x1ca639487770b22 0x170428984df10c5 0x1dee156853a8eef)))) (q (q (q (w 0x21ec39184f7109e 0x1de42c9879e8e47 0x130439186ad0eee 0x15dc35e86f90e52) (w 0x4dc11a886d0bca 0x1d3c443813f0542 0x10542f2c88310be 0x8ac12f46ad8e9e)) (q (w 0x206c35d46bd8446 0x1eb4289859d0b56 0x1794391849d0e1e 0x21b438885770542) (w 0x1c1438685950b26 0x221c11a85c10d5a 0x220c09d885f0e9e 0x1d643a784870e9a))) (q (q (w 0x4c41fc888a893b 0x215c22083fc87f3 0x1ab60ca81d28bcb 0x69a35dc2ff0fb1) (w 0x1be612f82650372 0x1c363b384910f01 0x181c388c6c30ba9 0x167a391c1550002)) (q (w 0x1b2c35747778af2 0x1de62bb87408d5f 0x1d2c3d6c5930ead 0x175c2ea80008f97) (w 0x175e17682dc8bab 0x1f660018007017d 0x7540eb81e50351 0x21ee40d86a290c7))))) (q (q (q (q (w 0x4c2445c1f30aad 0x7c1ae488d8fb2 0x40c4108130911f 0x2246083888c9043) (w 0x158a42fc85f0e95 0x175c1ad48938aee 0x6dc0d445d786be 0x225e1e78484912b)) (q (w 0x6a444a81b90545 0x7cc42b4895893a 0xff444a81d300e6 0xb541af835d0882) (w 0x41c08481030012 0x215e42f83f9025e 0x5ac43f82f90065 0x7f414982a28067))) (q (q (w 0xca0b5c15702b2 0xd740b580bb0712 0x424081800905aa 0x217c2ca849d020e) (w 0x217a0b5c13710ae 0x4fc2f242f987f2 0x2405d82d506be 0xbe4083810302d6)) (q (w 0x1d3a0b5c13b10be 0x42422242f9910e 0x5ae0b582f8893b 0x1c34243848b0ec9) (w 0x1c36243874c8bcb 0x5ae0b588578e9e 0x220a43fc31506bd 0xe04159416b82d6)))) (q (q (q (w 0xd141ab853d110f 0x112c22383f70766 0x17ae2f5862a912b 0x16ba315c5770b5d) (w 0x22662e0846104e2 0x4c244dc4b30a11 0xc6c3ed489d8172 0x22860508130913f)) (q (w 0x104451c1030fb9 0xc6c28481bb112a 0x16543a488a5897a 0x5ac2ac874d0e96) (w 0x2204244848b090e 0xacc1c0835a914f 0x14240dd83450a7a 0x112c22383b50ada))) (q (q (w 0x13122b6c16b0636 0x16c42cc85111136 0x1b1c34484a91132 0x18942f685e30ce6) (w 0x94415a83610c46 0x1184138835f06b6 0x42407a875b0e3a 0x1df418d856d01a6)) (q (w 0x17142e0877f0ec6 0x62c440848b02d6 0x12a624488a70e52 0x12a42c988a50edd) (w 0x1304440848b02d6 0x12a624488a70e52 0x12a43f685930f11 0x1f2a254c487114e))))))) (q (q (q (q (q (q (w 0x134c1af456d8912 0x1d8c18d850f097a 0x12a4244848b02d6 0x1b1a2f1c56d0ab2) (w 0xc6c17c45ed8f92 0x178c2ca84bd0a1e 0x15b42ac84a902d6 0x12a623085aa82d7)) (q (w 0x5ae243816b0e99 0x15b602080430a1d 0xd7a0b5c16b0e9d 0x6ec44a45e38636) (w 0x12f418d850f0a12 0xe52311c5950b26 0x18962a9855505ee 0x1a261bb81dd0a8d))) (q (q (w 0x142a38ec4df0b41 0x840ea47298a4e 0x16fc1ec84828eb7 0x1df60ce81d28edf) (w 0x16ea3c4c28104b9 0x99c2de476f8ede 0x22061bb85468fdb 0x1d3244ac5270b71)) (q (w 0x1d3c24382f90636 0x226e04581309133 0x1d241fc81071145 0x1d3c24584890e96) (w 0x226642b88831132 0xd7c1ad82c90739 0x205623788149147 0x202c22548a58886)))) (q (q (q (w 0x1632453c3f7059e 0x8a42de48a987ae 0x22b608584449157 0x211a457c2d50011) (w 0xd7c1fb82c9102a 0xb2440a48b1863a 0x1a6a459c35f0886 0x22de31388b58d52)) (q (w 0x22e62df822f0b71 0x22ee0dd81bf03a5 0x6f60dc81bd03a5 0x74a45dc8bb0b7e) (w 0xfdc45948bd82fa 0x75a45fc35f1167 0x22cc42b48c18082 0x229c159485782d6))) (q (q (w 0x1794221846f08e6 0xfdc441816b10ae 0x16e4117858c88df 0x229e19e88578b7e) (w 0x1794191843f0562 0x10c2c9889902d6 0xac419d88a68bcb 0x164c44c816b064a)) (q (w 0x40c45785e4914f 0x4c42378043114e 0x942237c88307f6 0x22be0c78501116e) (w 0x6a42a681d30e8a 0x99c28881c10a72 0x1f7c1eb85bd0b72 0x1e7c3b0888907fa))))) (q (q (q (q (w 0x34c2c988990b8a 0xc540b588830212 0x10fc22085e506ba 0x11bc17f8043114e) (w 0x1d0c31388668e8b 0x153434d81d30bce 0x70429c84fd0352 0x16f42dc82670a22)) (q (w 0x12d41fe87df07ae 0x1d4c3a887471112 0x179418a835d0e8a 0x229c084843f0882) (w 0x5ac2e280d30086 0x11bc2ca88831132 0xfe4386416b85fe 0xfe644182f90e9e))) (q (q (w 0xfe22f2c6cb0d2d 0xd7c17c416b82d6 0x16f20b5c46f02d6 0xf041e882f98502) (w 0x11be1e883c087f3 0x16ea2f3c38106b9 0x8a410946278502 0x1a6e2a685388d2f)) (q (w 0x220b5c16b10bd 0x16fa059c0b3015e 0xf642df470d8a22 0x192e361864a8e8b) (w 0x12c23b0c469100d 0x1f7e236879f870a 0xd5a403c1d90a89 0x144c2d8485f859a)))) (q (q (q (w 0x220e00e813090cf 0x1512444c3b90895 0x1afc34548998a26 0xb4e169835e8d17) (w 0xd5a453c46b0565 0x40c09848b38592 0x15540c184f6916f 0x107415948c38aa2)) (q (w 0xe142aa48c58832 0x229e23488a6918f 0xd6a464c4090b3d 0x67c0eb48cb8086) (w 0x233e45a8500919b 0x107a468c2ef06b9 0xe141ab441f86fe 0x4388863691a7))) (q (q (w 0x8bc2c746378556 0xe3c159458f8b6a 0x1c4613e82608b6b 0x110a46ac3d70b71) (w 0xb415948d7879a 0x1aae33e86aa805b 0x16f246cc31b06ad 0x15c37448db88da)) (q (w 0x111246fc74311bb 0x4b2470c44b0676 0x12f2471c497014e 0x1f0c2cf48e589ae) (w 0x128a3e1c5770b8e 0x19a436c48e78f8a 0x114c2e3843311d3 0x332475c4870b9a)))))) (q (q (q (q (q (w 0x12f2013c0270472 0x18da066c5930b2a 0x16e2180c3010616 0x10c19148ed8382) (w 0x14ea477c4450886 0xe9c3a548f1868a 0x23d60fe855291e7 0x129a47bc51309f9)) (q (w 0x4b247cc3eb1032 0x18da47dc0eb052e 0xaca47ec3a90742 0x16d2210c4230842) (w 0x36c21b438b8716 0x6fc47844238612 0x9722dac5570aa2 0x129a47fc229045e))) (q (q (w 0x36409649018f7e 0x1ee42d04903852e 0x10da3dcc4df082a 0x22f40eb490588a6) (w 0x10d440084a2917b 0x1784319864e920f 0x1422484c0010622 0x243618b890b8a5a)) (q (w 0x1502355c6ab0cf5 0xd4a487c4e106e6 0x4b241ac4a7106a 0x1ed425149118c0a) (w 0x240409646638cc6 0x24061b385408f6b 0x239a489c365094d 0x1b7c3324915889a)))) (q (q (q (w 0x181447d46df8b8e 0x1b6636c85c68c0b 0x207a47dc46111cd 0x1b2c36c481f8dae) (w 0x1b2e2d586c98d92 0xaaa48bc45311cd 0xe141ad46418c82 0x199633e86649233)) (q (w 0x95448dc5eb0dc1 0xd841ab491d8b8e 0xac03a491f856a 0x19f436885b08057) (w 0x200425249218cf6 0xd141a184b09247 0x1b5636a85c6924b 0xfa2493c4df0989))) (q (q (w 0xaaa494c677101a 0x21ec2d5463b8c76 0x3ac12a492b8a82 0xc64235844284ab) (w 0x24be0758436925b 0x24c61f58819093d 0x149231fc63f0555 0x1edc2cd41b38366)) (q (w 0x1b7636e85c69267 0xea449ac3a10601 0xf9c2728013126f 0x197c26284cb06a6) (w 0x19f436b868f0ca6 0x127c498867b0ce6 0x19b2009c2bd0ba2 0x43422546538cfa))))) (q (q (q (q (w 0x19b648d85c68cbf 0x142c28480450641 0x19b6336824e8cf7 0x10d233ec7c50949) (w 0x1f5a347c5c711d2 0xe741ae46d788d2 0x246e13f825e91d3 0x166a498c2bd06a5)) (q (w 0x17b42d7493989ba 0x163e1ec858e8bdb 0x21623dec5cf0f79 0x121c48248598596) (w 0x1fa62e987e8920b 0x23e23b9c7eb0ee5 0x122c41a47eb8912 0x23e62438916906b))) (q (q (w 0x241a246c48d0f69 0x17443dc47b5890e 0x4e20280128f73 0x22efc5df0001) (w 0x176400045e18bc2 0x176e2ed80008bb3 0x552000c5dd0001 0x18240aa45dd8c0e)) (q (w 0x182630581548c0f 0xa6a0aac60d02a9 0x18e4155429b8c62 0xaae31e82aa8c17) (w 0xcda175c64905d5 0x1b842e343378ca2 0xbae35f82ea8b8f 0x17ca19bc6a9066d)))) (q (q (q (w 0x18d42fb45f38c6a 0x17f631a85fc8bef 0x190a306c6c30d01 0x1b0c30746318d86) (w 0x18d6362864c8c1f 0x181a2ecc6c50bb1 0x1b1430546078d8a 0x176e35b85da8c17)) (q (w 0x18ea304c6b70c11 0x1a7c00046398d6e 0xaae34f82aa8003 0x18fa2efc6710bbd) (w 0x18cc310463b8ce2 0x178631985e08c43 0x1a6a268c18109a1 0xa5443446338686))) (q (q (w 0x18fe2e887728c7b 0x23e2286c0410a19 0x125400946438b9a 0x10e409483ec8027) (w 0x1b6436d8669101a 0x193618489308c93 0x155a328c6690ca9 0x14ec0df815709ee)) (q (w 0x1f3a338c8c30cab 0x139c3e7468185ce 0x1040d3469b89ca 0x1c04786f88d3f) (w 0x1ade18a835a8d53 0x15442ab81bf0a75 0x16f40e085388d7f 0x2ac05485e08d87)))))))) (q (q (q (q (q (q (q (w 0x1b8640284368d8b 0x1dce27684eb0f9d 0x108a36ac6d50a81 0xcec1ad480588ae) (w 0x151443d85ac90d3 0x98446587ee90f7 0x241e002811291f3 0x16fa48bc0db11c5)) (q (w 0xe7c1f449318502 0x194632884329277 0x29c21a883907d1 0xd7241cc3a70812) (w 0x24f6192800305ba 0x201a49fc55b0b5d 0x144428448078a22 0x250e27687ce9283))) (q (q (w 0x143c4a2c1bb0a79 0x22142cf49478a12 0x252605383e8910b 0x12d43de886111ed) (w 0x2dc00448618aee 0x147c28e87ce9297 0x146428d87ce929b 0x178432382c6929f)) (q (w 0x16e636185b88c8f 0x10d2361c31b128d 0x16fa4a8c0db08ae 0xcec284422f845e) (w 0x255614685be92a7 0xaca277c17b09dd 0x2352240c47f0902 0x255e42b88d587aa)))) (q (q (q (w 0x15424acc5130b55 0x154a4adc2f105da 0x16024aec55505ee 0x8762cd85a1043a) (w 0x1606320805f0bc1 0x257e293852f11dd 0x2586198832b06a5 0x17824b1c1610995)) (q (w 0x25961a9803b001a 0xfac03d83b10cba 0xcf4191496787ce 0x166c277859e92d3) (w 0x18e4337846689df 0x19be1b387c688cf 0x15842af807f075d 0x14a418c8508875f))) (q (q (w 0xd4c01d831292d7 0x151c19a81b28627 0x25620d9c4df0a82 0x10fc12f496d8aee) (w 0x25c6140826092df 0x97a494c9290945 0x1184251497381fe 0x25de112821292eb)) (q (w 0x25ee132897984c2 0xbee17a82fb0fed 0xf023fbc0fb04c1 0x24b44bec447011e) (w 0x25fe158846b0632 0xf9a4c0c14f0851 0x2443544983857a 0x14240cc853c8d53))))) (q (q (q (q (w 0x14742a049858a1e 0xe3e1c784b08a3b 0x111a4c3c2ff088d 0x118425249898646) (w 0x11d423882b29317 0x143c1a2894488e3 0x248425244758a12 0xfb24a2c46104e2)) (q (w 0x1e9a4c6c3ab0152 0x15423d3c3d50682 0x25f4221498f8a52 0x242e18c890a92fb) (w 0x193a4c8c04f00e9 0xc4c02f80630bc2 0x157a4c6c2bd131a 0x10da4c9c6db0d62))) (q (q (w 0x155a4cac4a31002 0xe9c4c1499786c2 0x263e1c5898e9307 0x110a36fc6df1305) (w 0xaca4c1c345067a 0x14c42dd49998682 0x267613e82a29337 0x1b0c23a82b112f9)) (q (w 0x268618d835a933f 0x25f24d1c3cd0fad 0x6ec0d149a5862a 0x181e3038618934f) (w 0xc4230cc2ff06bd 0x1f5a4d4c81d0c96 0x26924d5c3d907a2 0xc6c4cf49a58562)))) (q (q (q (w 0x26b63558544933f 0x11c422349af894a 0xf9c00a82c69363 0x2354212401587d2) (w 0x268a163c52705f6 0x1edc251442587aa 0x268e30586448f6f 0x120a4d9c28902b9)) (q (w 0xc6c3d449b5855e 0x26e614685bc936f 0x13124ddc2f106b9 0xc5c3d749bd856a) (w 0x26fe19e85508f5f 0x22ca1bdc37b110d 0x235415948878702 0x195217dc52705f6))) (q (q (w 0x26fc35f4655867a 0x195632a88c29167 0x23561ae82f10d7d 0x168223fc47f0b79) (w 0x1fd40d349bf8f6e 0x270612f82610ad6 0x1ad230dc61b0411 0x1aac25349c38c76)) (q (w 0x101425349c58a82 0x272626e86be938f 0x1f924e5c2e90989 0xb5c1af49cd856a) (w 0x11124e8c009139f 0x24cc25349d3876e 0xac429788569267 0x275e158853893ab)))))) (q (q (q (q (q (w 0x151a4ecc2cd06b9 0x276e1bb87e90d56 0xf9a4eec3a707d1 0x137c2a349df874e) (w 0x1f4e3e985a093c3 0x9424f1c7ef04bd 0xfbc1ac46298c52 0x194432643ef8886)) (q (w 0x160c2de464d8612 0x27962f582508ca3 0x279e15983450aa1 0x16ea4a4c80d1291) (w 0x76415149e9837e 0x118449084a293d7 0x27b613d815c9243 0x26b61bb89ad0fd1))) (q (q (w 0x13243dc5c310f5 0x8e42d0404d867e 0x151a4f7c5c309da 0x27c62e1837309d6) (w 0x4c24f9c0e30869 0x74c3a149f58176 0x1c5c09a86e893ef 0x27ee077800893f3)) (q (w 0x1d0a4fec19d04c9 0x105432149ff80b6 0x1c5c07a874c9403 0x28160c581d29407) (w 0x280e23084531405 0x281e27584ed1299 0x992078c0f113f5 0x4d438b49fb8342)))) (q (q (q (w 0x1d22504c6e908aa 0x1943974a0b80ca 0x39407485e0941b 0x9841128264941f) (w 0x284e02c86e89423 0x157a50ac6330b7d 0x3fc1304a178aee 0x286e02c872e9433)) (q (w 0x74250ec4550f69 0x1643a44a1f899e 0x288e253874e9443 0x982512c1f503a5) (w 0x153c0ea4a27833a 0x2be05781308a9f 0x75a2a7c4cf0a9d 0x2422514c8bd02da))) (q (q (w 0x840eb49098076 0x28b60f981d49457 0x110a472c55911c9 0xd6a517c447011e) (w 0x7d40ea4a31864a 0xf541e684449467 0x12ec2b98596946b 0xd7c19c8324946f)) (q (w 0x20042194a3986ba 0x83c12e4a3b8946 0x142c19e8320947b 0xabc2154a3f8a1e) (w 0x270c10e4427884e 0x270e108825e8857 0x5b2520c595102d 0xfec05f4a4389b2))))) (q (q (q (q (w 0x16c3a44a45803e 0x7460b281d0948f 0x97213ec27d13d9 0x1d224f6c261011a) (w 0x1d3418d81091436 0x199c17f80d3120a 0x1d3407f87169437 0x19cc252845308c2)) (q (w 0x286e2e285c31436 0x29260ec81dd13ed 0x292e37483690e9d 0x29363aa836b0dd1) (w 0x293e2b483d10b19 0x219a528c15f03ad 0x1512417c377105e 0x6ec0e94a538a22))) (q (q (w 0x213a52ac53b0a9a 0x22da52bc15703d2 0x22400448b78172 0x111c1e7899894b3) (w 0x55c0d449998896 0x296e4318a2902da 0x55252eca290082 0x66c4bd4a5f83be)) (q (w 0x298e0f981d294c3 0x269e28789a70a11 0xd7c1ad82ed1331 0x299618d850e85db) (w 0x16f42dd83450905 0x268e4d182c494cf 0x158a534c3410739 0x7e44ce46af8d5e)))) (q (q (q (w 0x29b60e0853c94d7 0x111a44dc1031135 0x197e32f83c1079e 0xf02537c7a90a89) (w 0xb342f34a71879e 0x23561c088d48bcf 0x22162bb84151109 0x75a539c4b509fd)) (q (w 0x1243914a7589b2 0x12d42b04047808e 0x142c19e850e94ef 0x16c03286e694f3) (w 0x1ccc02b86ea94f7 0xdac2a34a7b94f6 0x174c1b389c494fb 0x29fe14c872e938b))) (q (q (w 0x142a540c0650e6d 0x174c480452b8a56 0x142c53682609203 0x248c21b4a6d94f2) (w 0x248e2e285c308aa 0x185e0c985df0c2d 0x2a0e288844d1261 0x572542c3a70f69)) (q (w 0x8fc11e8a878d5a 0x2a2653f8742847f 0x8fe11f8a8b8276 0x1cba546c2970e8d) (w 0x8fe11f8a8d0276 0x16ea547c3091245 0x16fc3ac4a918ad6 0x8fa549c44d08ae))))))) (q (q (q (q (q (q (w 0x2a34397423f8542 0x10f41e783c2951b 0x16ec1ec858c8787 0x1b844334a958b7e) (w 0x1b862e285c30612 0x1b8254bc17f03a9 0x40409846e188a6 0xc241b489229533)) (q (w 0x167a54ec0e31537 0x6f413047b78f6e 0x2a86048844a953f 0x972551c22b04b9) (w 0xa144394aa58426 0xefe1e783be954f 0x6ec3a2c7450b19 0x65454f4aa98fea))) (q (q (w 0x2a8e1118aa2953f 0x1db22c5c7450b15 0x1caa3a2c36906ee 0x26b2395c45308aa) (w 0x2aae2e285c303ba 0x1bf2556c5c31439 0x105438346fd882a 0x2ac61b587b8955f)) (q (w 0x1ee2559c38b0aad 0x280c41747b986ee 0x1d3c38b86e904e2 0x170c3aa87530eb2) (w 0x280e22a8716905f 0x74a55ac5270aa5 0x2ade14a87430542 0x221613884611109)))) (q (q (q (w 0x2ad42888a730ea5 0x1ecc2d084dd0aa6 0x170c33986770d2a 0x2ae6268835c94e7) (w 0xda42ab81d50e92 0x1d6255dc74306c2 0x2aec2538a73110a 0x1f2c3a887b90eaa)) (q (w 0x105455b818b0b2a 0x50438b86e90e9e 0x1c0409b82a1027e 0x8d42e285c3052a) (w 0x5b2442c3df047e 0x22143a34ab782fe 0x226431d8a5e910b 0x297e2e189ef09d6))) (q (q (w 0xc8a55dc30906a5 0x227255ec44b11c2 0x22dc0044abf8202 0x66c08489f5116f) (w 0x227644e80089583 0x1ba2561c10904c1 0x84c12f405b80b6 0x2b1e52c8130958b)) (q (w 0x1f2a562c6bd1589 0x19dc3d9859f0aee 0x164c5624ac98946 0xa744428009020a) (w 0x118420a8ac89597 0x170c38087170eb2 0x2b2611f82350b8a 0x2afe4428abf1595))))) (q (q (q (q (w 0x1cac38f84610f15 0x2b2e08489f48e57 0x2b362e285c30f6d 0x1d3c09b83df1591) (w 0x2a8c5524ac98282 0x128c3aa8a730316 0x10543e584550f72 0x1ba438087170ea2)) (q (w 0x164c2ca874f0e9a 0x8fc11a85c50b86 0x4fc150813707be 0x2afc0028141053a) (w 0x2afc56588851592 0xaf43a44885910a 0xd841af87eb14e7 0x1d5447a85570a0e))) (q (q (w 0x1ba440b87510f72 0x69c0c385910e02 0x2b1400f886d0482 0x97c1308089017e) (w 0x1d2c11a85c50b86 0x1af43a782a10142 0x27723dcc23f0fb2 0x4bc3dc46638cc6)) (q (w 0x4c4442813f0282 0x23d625a87508f73 0x674552c3450a71 0x75255fc5bd0b76) (w 0x59c0eb4ac982c6 0x2b3e564815c9597 0x74c568c19b0011 0x28fe0ce8a3e95a7)))) (q (q (q (w 0x28da56ac19d0a1d 0x1cac3904ad78b22 0x2b662c884ba8e43 0x23c4f68573033a) (w 0x144c39d4adb9386 0x16ec55285bc95bb 0x90256fc22d154b 0xd6c3994ae1952e)) (q (w 0x164c21e83be95c7 0x10544d643bf8ae6 0x2b960b381d4887b 0x6540cd8acf0011) (w 0x752567c27b03a6 0x20542414ae7803a 0xf6424083411012 0x86c198868095d3))) (q (q (w 0x16ac2a081b102ee 0x1a062e585430b5a 0xe661cc82ad0735 0x12921cdca7b0e59) (w 0x137c2a1472d86ce 0x2bb61438a1895d7 0x82610b80790411 0x225210bc2810545)) (q (w 0x16fa117c527045e 0xe6a574c5bb15d2 0x25741c8838103d2 0xa2c574439b8a62) (w 0x12c21cdc5310736 0x149c2dd438b8716 0x2bc61c4815295df 0x1040888adb034d)))))) (q (q (q (q (q (w 0x2bce107825d04be 0x97c020888b034d 0x222e2dd852704ba 0x2bd6111882d1511) (w 0x1ccc57bc3090e69 0xe441c48501102a 0x48433981530d2a 0x20ec445449f893e)) (q (w 0x2be62de853f0b46 0x127a57dc309086d 0x1cdc20a888b06c2 0x97412f818b15f2) (w 0x16f422686ff0b86 0x16ec293873b0a22 0x127c48a85bc893f 0x1cdc20a88430506))) (q (q (w 0x127e1418af90dfe 0x1b52445c0ff0889 0x13fa36ac5cb0a26 0xe6c2aa4915831e) (w 0x17242e887948737 0x12d43e886dc95f3 0x2bf60f281d28fa3 0x105457fc1410e9d)) (q (w 0x1c02580c701151a 0x90c5804b038812 0x2c1617b84f89603 0x1c2620284090e11) (w 0x1c243ba84150e09 0x79414582a28e0b 0x1dd609d8b008e13 0x1cba0cbc19703a5)))) (q (q (q (w 0x262a14bc775052e 0x514373871506ee 0x7e40ae47758296 0x6040ea498b83fa) (w 0x2352583c1831603 0xc943d548d5855a 0xa2450a4b09855a 0x22ec0d4815d03a6)) (q (w 0x20c245dc86302c6 0xbfc1b084371002 0x2006247835f06ba 0x20c654c88290011) (w 0x97c130819b14b1 0x11342228720942b 0x1c3638685449533 0x2c2e3aa83670e91))) (q (q (w 0x1c5a586c03f009d 0x7ec0ae4b0f81b2 0x237c3974b1183ee 0x190402e85e09627) (w 0x2c5e51086e8962b 0x18ca58cc5870565 0x23c1e14633837e 0x13601f804c8787)) (q (w 0x24ba521c0211485 0x172c44c492f8926 0x18ae2e4862a9133 0x2772433c5cb10cd) (w 0x124421149dd891e 0x254624989508847 0x2342402c4911009 0x122c4e248d185ea))))) (q (q (q (q (w 0x1cb62e9872c938b 0x1b7a41cc48f1071 0x173c3ea46df8922 0x1f0e2e487c28fab) (w 0x26b2495c5cb1255 0x174449949ad8ba6 0x10f62e8843c9267 0x19223bac5d30ee9)) (q (w 0x12644c646498932 0x2f400280c0931b 0x3062e9890e817b 0x1cb2487c48f13bd) (w 0x84456d472d8916 0x25b62e7896c8423 0x2bd24efc00714c1 0x17344a24a61844a))) (q (q (w 0x125624a864c928b 0x6ca326c13b0ee9 0x6ec29c41b38b9e 0x240b188508eeb) (w 0x98454f819b02ba 0x17c403348519512 0x8b41514adb8bb6 0x27b40ca81cf02ba)) (q (w 0x270a57ac16504fa 0x270e08584450b1e 0x270c544819d1611 0x1042b480090ebe) (w 0x270e2b5825f04ba 0xdfc3a788171265 0x1d541ae84df06c2 0x1d244e185e7059a)))) (q (q (q (w 0x16442c985c50ea2 0x15bc25e437f8aea 0x21b44ce49c389aa 0x10c21f83249637) (w 0x170c0a08a22963b 0x19cc511c2970b8a 0x258a58fc243151a 0x12e42c8875109d2)) (q (w 0x184434182eb0973 0x17642ef8029056e 0xe9c1858757126a 0x115407187b5086e) (w 0xa542e285c3153a 0x1c043438667052e 0x1c5c0a0874f0276 0x1545118677026e))) (q (q (w 0x90c546813f0dd2 0x1faa49ac077163e 0x1772450c5c31142 0x47408c81b5043e) (w 0xa7c31287549643 0x1d640aa85bb0a42 0x158431585750af6 0x1444590824b048a)) (q (w 0x9c40e804b066e 0x12dc47087570746 0x50443a84fb0b22 0x4fc374813b0e02) (w 0x17dc33c81370e2e 0x19d440d867f0bfa 0x1d441218a8d1446 0x2c7c40783e90d06))))))))) (q (q (q (q (q (q (q (q (w 0x1112122c2970b8a 0x2af4122824b889a 0x4c42ea85df0142 0xd2402983511136) (w 0xadc03b800700aa 0x1d3408188a1057a 0x1ba40a0874f126a 0xa5c1218a8d027e)) (q (w 0x8544f7804680ef 0x7cc30180710eaa 0x8c0ea802503b2 0x1d44083800902ce) (w 0x29415a82bd0262 0x17141f483e70142 0x4ec380880f052e 0x19fc2f981370e2e))) (q (q (w 0x15451186770f66 0x1dc58f813f0dd2 0x90c54682950e86 0x9416882fc8047) (w 0x1d6403885bf102a 0x13744f78a07008e 0x151c21383a30a22 0xe6410a87570a8a)) (q (w 0xa7c30185910eaa 0x59c0ea81d903e6 0xa543a182970b86 0x1ba409d87010282) (w 0x17cc09b8717027e 0x1ecc33c86a70cfe 0x2a341ef8a230cee 0x149c3aa40258486)))) (q (q (q (w 0x1774038850903c2 0x9b40638759097a 0x4644a28559043e 0xcb419783b1023a) (w 0x13ec18982a912c2 0x4fc374813b0e02 0x4dc38b81410e9e 0x288c33f85fd0be6)) (q (w 0xbfc2178243151a 0x259432e864f06a6 0x87e2e28b1f1066 0x33c0b9817b0991) (w 0x12403582690bba 0x116c04d81190236 0x87c3a98303103a 0x1fac1a980530baa))) (q (q (w 0x240128751057a 0x17142e180d3020e 0x4ec3808687052e 0x4dc38b81410e9e) (w 0x288c33f85fd0bee 0x4fc37480550692 0x1dc58f8833151a 0x1d42035c0230486)) (q (w 0x4c415e80bf004a 0x4ec14b806b1142 0xf7c1a481410e9e 0x1dc09f86e900aa) (w 0x1ae0118243151a 0x1d5c15e85910ea1 0x1ac05283ab07d6 0x203c14b85c50046))))) (q (q (q (q (w 0x2a3409d8701163e 0x24dc21b40238486 0x1d3422a80e30f6a 0xa5c2e285c30046) (w 0x1c5c0a0874f0cce 0x4fc3748055026e 0x8e58f8243151a 0x2a7448784b90ead)) (q (w 0x1c5c343880f052a 0x288c33b82eb026e 0x17144b286850052 0x15402985d90c22) (w 0x2c7c419813f0dd2 0x8c15b87eb014a 0x5043a785c3052e 0x90c546813b0e02))) (q (q (w 0x13a425a896280d7 0x41c00480250ea2 0x1d344b383131142 0x1764327861100d6) (w 0xbac02980a512ca 0xa415b87eb07ce 0x1dc01182a5054e 0xa5c2e285c300aa)) (q (w 0x1a1c4078833052a 0x1ba409d8701163e 0x19dc0a0874f027e 0xd241218a8d1446) (w 0x154c1a183948047 0x13843aa81f30aae 0xd2415c82eb09ba 0x16543a5402585be)))) (q (q (q (w 0x943a8806b8046 0x1ba409d87010052 0x4fc0a08a230cee 0x1d0c14b8243151a) (w 0x16543a84025852a 0x117c0da87ce8053 0x25c08c811708b6 0x137c3a8407781ba)) (q (w 0x7cc3aa854700d6 0xa543a185c303b2 0x2a3451186790d4e 0x14c391406b8486) (w 0x55431d804b00ee 0x29f44e2857903be 0x137c3de823700aa 0x16543a88ab113de))) (q (q (w 0xa5c2e285c30f96 0x4fc374813b0e02 0x4dc38b81410e9e 0x19e4353867f0bfa) (w 0x2a3451186770f66 0x94011874b0486 0xd044088292804b 0x25742aa81590562)) (q (w 0x14e4278a570c4a 0x1d4c25a8a0509fd 0x14444a287590a4e 0x1f2c2ca875100a6) (w 0x2c7c34a85c50b26 0x1c5c0a0874f027e 0x1ac1518349026e 0x2a34011874b110a)))))) (q (q (q (q (q (w 0x1d0c01287550486 0x38c5424023852a 0x131a012c2970b86 0xc4834053896a) (w 0x1eac05082dd0262 0x10dc15a82ff0fd6 0x170c3a680e31002 0x2c7c33382970b8a)) (q (w 0x4dc38b81410e9e 0x8c3a485910b26 0x15643e58243151a 0x7cc4f0875480d7) (w 0x213a03bc5c303b2 0xc5445d882f14aa 0xd7c1ae831b087e 0xa5c01081631106))) (q (q (w 0x75409b8141027e 0x19e4353875100ee 0x8c3a187491446 0x26e1218a8d052a) (w 0x296c05fc31b05d9 0x1ac448809b1016 0x2a3409d85930b22 0x1d0c01187490486)) (q (w 0x22c445b406b852a 0x1a6c49940cf951a 0x26402580490ab6 0x46c08e8253074a) (w 0x33c3a680e30f6a 0x1d64144815d02c6 0xa8c13381bd0c56 0x17142e18597110a)))) (q (q (q (w 0x1c0458f87c9052e 0x1d3c09f86e90276 0x17f409b87170282 0x288c33a881b0cfe) (w 0x7543a8806b0eae 0x90c54681d30316 0xa543a180230e92 0x19e4353875100ee)) (q (w 0x1d0c1218a8d1446 0x134c4a04049852a 0xc6c3aa835f0a8a 0x75443181d903e6) (w 0x288c33c86a70b86 0x1d3444882950e86 0x1ac3ab874b004a 0x5043a781370e2e))) (q (q (w 0x165409d80230e92 0x1de1218a8d0092 0x85428b85150f9d 0x1d540ae89f10a8a) (w 0x170c0ec81f303ca 0x1d4c0b286790d4e 0x9c26c835f0636 0x4fc374813b0e02)) (q (w 0xe8c511867f0bee 0x202c09880a107d2 0x1c5c012874d02ce 0x1d0c0a0874f026e) (w 0x8c3a4829500ee 0x2c7c4078243151a 0x1ac3ab82970b8a 0x33e02485950e96))))) (q (q (q (q (w 0x6e406ec86d0545 0xc6c06781d30352 0x224403b84d906be 0x16543a580250e9a) (w 0x4ec03587570092 0x4dc38b81410e9e 0x8c3a48243151a 0x22012c2950e86)) (q (w 0x2a342ca81671122 0x1ae45888908093 0x243a180490135 0x1d24230875900d6) (w 0x11543a688210276 0x5043a781370e2e 0x9422682950046 0x1d52011c243151a))) (q (q (w 0x7640f9829f0e1a 0x11843ac802303aa 0x19e43538025089a 0x4dc511874f0e2e) (w 0xa543a185c30282 0x2bfa011c243151a 0x7cc374875506ee 0x1260ea802583e2)) (q (w 0x1ae0f881f31499 0x1d0a03bc13f0dd1 0x90c54682950092 0x50452540498046) (w 0x90c546809b827e 0xddc3a740cf8046 0x5ce09f81410dd2 0xd7426885570eaa)))) (q (q (q (w 0x33c3a4802306c2 0x940248243151a 0xa543a18243151a 0x170c49040238046) (w 0xda437d40258b8a 0xda438d40498ee2 0x6ec0d440cf8dca 0x74c0dec507008a)) (q (w 0x6ec427421f86b6 0x1dec27b424583a6 0x19d440d886684a7 0x28e458482dc8527) (w 0xa5e02285d6852b 0xdac39b81510dcd 0x137c3cd42a586ce 0xf3c1cb84b0854f))) (q (q (w 0x1c2154c2af0562 0x1140d142b9808e 0x23f20d1c50b0a12 0x11544ca42eb8576) (w 0x1bc41b5876685fb 0xc4e25685bc8607 0x14f2197c31b0f55 0x1e621a0c50b14f2)) (q (w 0xc7c2eb435389be 0x207c35043958006 0xe661848502872f 0x170c17e43b18d2a) (w 0xabc16d42fd8b8a 0x21e40f9877c85b7 0x9ec0ae8a2d0302 0x7cc416899d042e))))))) (q (q (q (q (q (q (w 0x1fca25cc0230e62 0x3fc39a44d1832a 0x128c23084530e2a 0x168435e86c10ffe) (w 0x13740c38415150e 0x170c3a084d110f2 0x8fc37f82350b8a 0x7cc01187310efa)) (q (w 0x11344df44e18e9e 0x8b424f85bd09ba 0x1cc411a85c50b86 0x8fc37f84150046) (w 0x8fc35e8ae0893f 0x2a1c530849e89d3 0x1d3c14e81f3152e 0x127e011873109c2))) (q (q (w 0x138424f85310735 0x153c427439b83e6 0x249224fc1f30aaa 0x1cd4221897d07e2) (w 0x1ae434a85010612 0x170c39f87790b3a 0x2b8c19e82b10a22 0xab419e84f70b22)) (q (w 0x127c29d88f10a92 0x61c0ae8aa30316 0x1cec11a887909ba 0x1cc41cd86ad0efa) (w 0x127e25c81f30046 0x13c417883fd0b2d 0x11e457983c30566 0x1af42de88db0956)))) (q (q (q (w 0xa740c3815d045a 0x8b457044e18292 0x155c41d85178b7a 0x1df429f852f09c2) (w 0x8fc14e839b0d5a 0x127c2d184b903e6 0x1552290c0230e62 0x168c29089311076)) (q (w 0x14fc25c839b093e 0x127e011873103e6 0x1af40cd80870221 0x155c0c3815d1546) (w 0x168c29f883b08da 0x13da25cc1f30a2e 0xe3e2ca83f5071e 0x16541c788f1109d))) (q (q (w 0x2f425c8879030e 0xa743be823f093e 0x1cc41cd814903e6 0x8c39884d10046) (w 0x6745838878817b 0x85c043808904ca 0x7cc4ce827b02ba 0x1cc424f80bd105a)) (q (w 0x2b3c416429d8046 0x7cc0118731017a 0x99c41640bd853a 0x20b4583827c853b) (w 0x7cc2ab886b071f 0xe14510439b951a 0x2f40a886e90736 0x2a3a1cdc089010e))))) (q (q (q (q (w 0x112c3a643f581b6 0x1d4c19183f5093f 0xe240e98749033a 0x21c0038153071a) (w 0x1d3c38b8a8d0116 0x15d451b438d86c2 0x137427988171266 0x9f4132819d10f2)) (q (w 0x2c4416899d042e 0x17141b0838d047e 0x22c044808703e6 0x2f41cd874f151a) (w 0x1d6440b80248117 0x2c4416821704ce 0x2c63a781f3047e 0x99c3ac84150049))) (q (q (w 0x21ac0f9882d042e 0x155428880b10e02 0x1c5c1cd874f0116 0x2a34044808703e6) (w 0x2240438a8d1236 0x945698a8c804b 0x154a012c1f315ce 0x170c2d88511160e)) (q (w 0x1d640a2871708c2 0x20b4133827d042e 0x2a340a7874f047e 0x36c3a6408b83e6) (w 0x27408d82b31306 0x13d40688095010a 0xd842ab85550312 0x1ffc25184a507fe)))) (q (q (q (w 0x22c36986d10bfa 0x942e285c30012 0x51438b8461109a 0x99c13e82170eb2) (w 0x53c3a7823f105a 0x2b240f980bd151a 0x7cc11f882d04fa 0x7cc5644085951a)) (q (w 0xab4270853a8117 0x2560f9884f09ee 0x2542ab831310f1 0x1d3204ac82d03e6) (w 0xe442de83f5102a 0x1d4c2ab887906c2 0x152415689908163 0x1c5c0a980b109ee))) (q (q (w 0x284a189c74f109e 0x67404a8313028e 0x28b40b3801903a6 0x9041168003004a) (w 0x20b404281f309a2 0x2f4546808b04fa 0x21e423f837a8627 0x179c27b438d8aae)) (q (w 0x155c1c68af08737 0x59c0ce80950736 0xc4c3a481d503a6 0x20b42688241045a) (w 0x940f9808b04fa 0x54a012c085151a 0x13a04ac389070a 0x2ae40ea4313868e)))))) (q (q (q (q (q (w 0x21404a838d8aae 0x3dc12f439b83e6 0x9f40ae8a610736 0x2a340cd8009032a) (w 0x13a4416439b804a 0x7cc23fc27f01ee 0x94546819b0012 0x155c0c3838e8973)) (q (w 0x7cc1cd84b9012a 0x5b21c7ca8d010a 0x7cc0ea8b07099e 0xedc224439b804a) (w 0x1d342d982b30216 0x54c1fa80b10722 0xd8438b87530e9e 0x21e42a985570686))) (q (q (w 0x2bd40b640b1951a 0x12b42de81d502fe 0x85c14083230162 0x154c2ab88790686) (w 0x65404281f30736 0x94546819b0012 0x11fc05e838f0e92 0x2a340f9819b0012)) (q (w 0x1df40f981d3004a 0x1e02012c1f3151a 0x21c12f40859072 0x2f611c87ce8163) (w 0x16fa1c7c46d1261 0x162c4cd439b8a62 0x9454443f58a62 0x167420b8942804b)))) (q (q (q (w 0x1dca23fc5c30b3e 0x150c231846504e6 0x12e62e185ab0b5a 0x1ab2270c27502a9) (w 0x67428544e983ca 0x14860f2899c8a2f 0x14c63d185770f41 0x1526304862d04ed)) (q (w 0x1b1c2d680230972 0x1a9c2a184ed10ea 0x1c02276c5c30d66 0x5243a786e9087a) (w 0x1c5c0a3843d828a 0x17140d8851f04ea 0x84a0d8c0250eaa 0x2441dc8277042a))) (q (q (w 0x3fc445862f04be 0x11743a5874d0c76 0x104c206844d08a6 0x170c3f484a5080e) (w 0xddc13380230b8a 0x1d5c226896c842b 0x140417f8889088e 0x62c0ce87530a26)) (q (w 0x152213bc0ff04c2 0x22642d581e10442 0x78601185c30a26 0x286c5248a531055) (w 0x7843a9819d04c2 0x9dc3a6845303c3 0xddc1338a890b86 0x19e435386730d2a))))) (q (q (q (q (w 0x1c0410a86751036 0x1d3c0a386e9028a 0x1d540d887170292 0x1d4a28fca8d004a) (w 0x62c0ce82ff0a02 0x1d3407f82610892 0x99c22684530b52 0x29c1f4839f03c2)) (q (w 0x206c28f874b080e 0x19d440786950d4e 0xddc10a86730cf2 0x170c39786e90e02) (w 0x943aa8a890b8a 0x5140a381b104ce 0x2a3438b81490e9e 0x158c2b8875683c3))) (q (q (w 0xe7c28086990d62 0x11140c5820505fe 0x2a34130825f088e 0xe7c2768562842b) (w 0x1d42276c7570886 0x1d241b084b510ca 0x22d402c854511ee 0x147e2e186b30d4e)) (q (w 0x158425a8acb0ea1 0x1d5c27682ff0a3e 0x74c0ec8603041e 0x1ba43a9825d040a) (w 0x1b1c25c44ed82a2 0xbfc28086950d42 0xf4c1e882328973 0x8cc2b4858887a3)))) (q (q (q (w 0x12e422183d1013e 0x168c0ec82a10c06 0xf4e0c5814f022a 0xbfc25cc75b06bd) (w 0x1a5402c85010e92 0xa8c11a847f0d72 0x13b40c5825b07a6 0x2439786e90e02)) (q (w 0x2a2410a810d0216 0x6c413380250eaa 0x118c232844d04e6 0x53c0a885a90b4e) (w 0x2a343a984570e9a 0x8560f084610e9e 0x143c29e80cd12fd 0x75a1e9c19d1056))) (q (q (w 0x11fe29e850b1386 0x57410783d30632 0x9740e981e503d6 0x1d3c3a68215033a) (w 0x2a242d1846108ae 0x7841338025151a 0xf4e2bb8756842b 0xc640e981e508fd)) (q (w 0x11fe0128a890b46 0x1ae544806b0e91 0xc5443288c50b2d 0x15141b084b100d6) (w 0xf4c2d586cf0d4e 0x83c55182a303b2 0x2421f82150b86 0x11fc3a98513021a)))))))) (q (q (q (q (q (q (q (w 0x99c12e89ed04c2 0x11fe0128755151a 0x2a2457e88bd02b9 0x164c1e9447f88fe) (w 0x83c1e944ed8852 0x2a3410883d28a3f 0x21422a1c5751512 0x96c2a183d3041e)) (q (w 0x2b642b94543951a 0x97c22083d30a93 0x1b1c2d585750a86 0x1d4c28985010d2a) (w 0x170c23f818b033a 0x943aa8a8d1512 0x11fe17f821504ce 0x27b413080430221))) (q (q (w 0x1b3c27685aa8a87 0x144c28084b1116a 0xab415883390676 0x66c0ce83250ea6) (w 0x170c23f85430316 0x99c01287551512 0x53c10a81e1022a 0x29ba23fc2ff151a)) (q (w 0x13b62e1884d03b2 0x29322d0cb030e95 0x20ac3a945a7804a 0x27a2d4c5110a26) (w 0x8442b9823307a2 0x83c40d85ab0aea 0x15140ae84bb0d46 0x216c0ec81eb1056)))) (q (q (q (w 0x168c2e185210546 0x8540f0811504ce 0x1d5423f85a9029e 0xd845468a89004a) (w 0xa8425c85d68423 0x2a2423f85970422 0x62c47a84fe8423 0x76425c800913da)) (q (w 0x1a5435384ed0a8a 0x1d4c36386cf06a6 0xf4c4c285ab1256 0xde41088593019a) (w 0x99c2d185c306c2 0x1d5423f85a9042a 0x8465468a89004a 0xd6a1e8c4df0b39))) (q (q (w 0x1d5a108c47f0422 0x1d34397895111e6 0x16ac363866703c2 0x1d5423f85a907a6) (w 0x170c5468a89004a 0x2a8412f44b9842a 0x2425c86098216 0x1b3c35384ed139e)) (q (w 0x16442ca83d30b56 0x85413385c30422 0x943aa847f0b52 0x1682108ca8d1512) (w 0x137c2cf87510b2a 0x15140ec82a3046a 0x1b3c36686a70f66 0x99c2e185ab1256))))) (q (q (q (q (w 0x11fc2d4814f042a 0x169c54480250eaa 0x2a340a882110e92 0xaf41cb85408973) (w 0x1f2c2d084df014e 0x16443a8872f0e02 0x12e41e985590b26 0x170c10887490b4e)) (q (w 0x16a40a781510b8a 0x2a24012875508fe 0x181c0f14211951a 0x24042a2817982f2) (w 0x1d4a0f1c3670b86 0x7c40f185130efa 0x29fc5448a1300d2 0x1a9c0f082730362))) (q (q (w 0x854546872d0cf2 0x8443a780250eaa 0x144c3be873a872f 0x2a2437381e303e2) (w 0x78413981b114fe 0x2a3439686790d4e 0x1d3c0128755042a 0x1cfa0f1c3970422)) (q (w 0x12cc3018561041e 0x974285877d040a 0x144c2d2873b033a 0x21d41338a890a22) (w 0x854546872d0ce6 0x8443a780250eaa 0x27ac2a24397872e 0x1a40a9823f072e)))) (q (q (q (w 0x1cb433c86a703c6 0x943aa85c306ce 0x8540f0811504ce 0x26ba0f1c2110e9e) (w 0x7640f886e906ee 0xa8a1cbc5c50b86 0x4541338153047e 0x8443a7839703c2)) (q (w 0x85454480250eaa 0x15140bc854088ff 0x140417f87a90b86 0x74c0c5819d0ea6) (w 0x1a54353847f00d2 0x6c453f86730cf2 0x1d3c1cb81e104e6 0x943aa82150422))) (q (q (w 0x78c3a48a8d1512 0x5e620a870080d3 0x12941bb86e90296 0x17142e180690946) (w 0x1d3c10a80250eaa 0xc6c2a140698422 0x144c3a9819d1056 0x78c3a480690a22)) (q (w 0x2a3413381e1022a 0x1a601287551512 0x83c0eb81670979 0x74c0d8c0090c06) (w 0x2a24546825d13da 0x67414f81d283c3 0x6c20f1ca89151a 0x27b413081d30086)))))) (q (q (q (q (q (w 0x20ac28581e304ba 0x14442898753033a 0x943aa8a8d1512 0x57428f887a8363) (w 0x7640f281eb00d6 0x6c403480250eaa 0x1ae546825d1512 0x169c0f1c1510e9d)) (q (w 0x846012875506ce 0x1aa10ac1d31511 0xd62035c215053e 0x12f40eb885b09ae) (w 0x784107831f0a1a 0xd040ae825d04c2 0x2a240f281eb053e 0x1ac0e98a8d004a))) (q (q (w 0x1d5a035ca890b46 0x10f20f0c753096a 0x6c401287550b8a 0xe5e54481f103b2) (w 0xd741b083d310f5 0x43400481d70042 0x27b412e8261041e 0x943aa84570e9a)) (q (w 0xa7c0ec81b100d2 0x7ac0f2815d151a 0x8541cb87171512 0x10f60108008872f) (w 0x98446581d706ba 0xd845448a8d13da 0x219c36786a70a8a 0x8540ec829f072e)))) (q (q (q (w 0x1a401287550b86 0x85603587530362 0x34c07f86e10e99 0x9fc0a482610e9e) (w 0x1a40128755151a 0x8543a4806b0ea6 0x25c04c8046872f 0x284a04bc11d0236)) (q (w 0x46e3a4809982a2 0x1cb223fc72f042a 0x11fc3a784610526 0x8543a483970e2e) (w 0x943aa806b0ea6 0x1ea43a4406b80d2 0x140439684a505fe 0x1b1c36886950ffe))) (q (q (w 0x1d542e285c310ce 0x62c0d88069004a 0x2a34035819d0ea6 0x261c28042159512) (w 0x24ea149c6c70d2a 0xbfc3a58449014e 0x203c34a850104ee 0xa4c20a84a70ce6)) (q (w 0x3fc374870106ee 0x1d3413f8147028a 0x113423084530e2e 0x1d542e285c3042a) (w 0x1d4c0c581b1004a 0x2a24546806b033a 0x166452f42158e5e 0x9de2e185410afe))))) (q (q (q (q (w 0xd7422083f3146d 0x42c004886506b6 0x113422b84b10e9a 0x52438b819d0336) (w 0x1d24035825b06c2 0x1d3c0a886e906d6 0x943aa8a8d042a 0x1bc08e42939512)) (q (w 0x1be43386d30bfa 0x16242c9837f0851 0x113414984b107ae 0x168c069825900de) (w 0x1ac0ce875300d2 0x53c0a487171512 0x544374836b06c2 0x1d3c0128755151a))) (q (q (w 0x252434c4293842a 0xe7c1f885010e96 0xffc223844505fe 0x113422b84b10e9a) (w 0x1d4c0c581b10b8a 0x1cbc544806b033a 0x53c38081490e2e 0x8543a78a8d06c2)) (q (w 0xfb43a5437f8526 0x112c15a83f7073e 0x1d3428082ff06ae 0x36c095880f0d2a) (w 0xdfc433806f0d8e 0xd841b587490526 0x1a401287550b8a 0x6743a9818b0362)))) (q (q (q (w 0x1c5c3978a8900d6 0x1d3c0a886e90292 0xfa2037ca8d042a 0x1d2c2e2812b8b42) (w 0x1b6036811c8527 0xe7c03680db093d 0x1cbc3a580a70526 0x54437481490e2e)) (q (w 0x1f2a08ec14f0e02 0xf7c2ca8751096a 0x151417f8753023a 0x1a5435384ff0a02) (w 0x1b1c36785fd101e 0x1d542e188670da6 0x62c0d88069004a 0x2a24035819d0ea6))) (q (q (w 0x1bc54682150e9e 0x11141dc83d2823b 0x1a5403486c70b5a 0x113422382ff0a02) (w 0x1c5c08e84570e9a 0x62c10a874f0292 0x2a34035819d0ea6 0xa4e2e181b11512)) (q (w 0xa4c3a580a70255 0xe7c2808699101a 0x1d34223844505fe 0x171408e844d08ae) (w 0x6743a9818b0362 0x1c5c3978a8900d6 0x1d3c0a787010292 0x21c208eca8d042a))))))) (q (q (q (q (q (q (w 0xf4c2cb887b02ce 0x1a401287551512 0x4ae1ef806f0362 0x16b41cf85750a91) (w 0x1a8c407881b07d2 0x168426f85410d42 0x170c09585910ea2 0x1a401287550b8a)) (q (w 0x96c037819d0362 0x53c38080a707be 0x2410a874f0e5e 0x1ac0cd811d0216) (w 0x1512095ca8d1512 0x1b3c2fe86a700da 0x2a4c036c8670da6 0x1d542e1812b0e9a))) (q (q (w 0x14dc3a981b100d2 0x94544819d032a 0x1ba40a487170b46 0x1bc10a874f02a2) (w 0x2a3408e825901a6 0x170c036412b80d6 0x1b1c13b85ac80db 0x1a6434a87b30d42)) (q (w 0x118c2c981e109fe 0x943aa85c308ca 0x1d4c0c581b100d2 0x54437481490e2e) (w 0x1d44037814f0e02 0x1d3c095874b0b2a 0x2a34035819d042a 0x474069806d1512)))) (q (q (q (w 0x54438b86e900de 0x1d5410a874f0292 0x1d4c0d88069004a 0x2a24546806b033a) (w 0x1ae07f844680d3 0x1f3a036c15b15bd 0x275c2c6406f8afe 0x150a08ecaa5152a)) (q (w 0x6fc285412b887e 0x77437341b18682 0x856129887883c3 0x92a129c2ff0895) (w 0x32c15c424b873e 0x9de022835a8197 0xa4e2e486c90c55 0xae625187fd0c55))) (q (q (w 0x7421b5c1fd118d 0x97a0e8c19d03d6 0x10ec1ac437f8506 0xe5e47685bc86b3) (w 0xd7a1dcc0d90e3d 0x8c457443b948a 0x11fe01187468883 0x1d4a1dcc0eb0771)) (q (w 0x19f224fc747031e 0x17443e344b98ba2 0x38c075871489af 0x1c04053874a89db) (w 0x147e0a08b128a1b 0x14de28882ff0a01 0x152637780570e69 0x1b722c4c3890aad))))) (q (q (q (q (w 0x19b22ccc0230b96 0x67445e459f8046 0x169e54087668b4b 0x14f22d4c1b103a5) (w 0x18a421b4347868e 0x16ae22c863a8a7b 0x14722e2c19d15d9 0x1164320436d86da)) (q (w 0x1044489451d88ba 0x16ae22e85aa8c0f 0x13fa292c3350a49 0x114c2524611916a) (w 0x18a618d8a2e8c4b 0x2462316c31d06b5 0x8c3e0465d8636 0x144c30885988cdb))) (q (q (w 0x1a0e4f285c68b33 0x7a60f781e902b9 0x21da342c95b06b9 0x8451c46a389ba) (w 0x75c51480030d67 0xd2e1a584c48d83 0x752364c14f0a19 0xde435b46cd82ca)) (q (w 0x172c1bb86248d9f 0x87e10f85548c4b 0x20b2368c3431341 0x12c2112c2250446) (w 0x29a41ad46d3883e 0x173c1e846e18f56 0x8c22a867c87a3 0x21541a282b28e1b)))) (q (q (q (w 0x8042c447318aaa 0x18402e85de8eb7 0x1dce29385548ecf 0xefa398c3d50e61) (w 0xbb2047c573011e 0x16ea1dfc50f0082 0x155a3bcc22d0456 0x140a1c8c4f10722)) (q (w 0x1dee25a86d90bca 0x224a3ccc4f50565 0x65443c47b5874e 0x1f3e02b87408f93) (w 0x128a3f9c19b0fed 0x13cc2c447f7880a 0x79e0f386ac8ffb 0x1d0a356c36100e9))) (q (q (w 0x57c0e4880183aa 0x114c2d741c983b2 0x207e02b86f69023 0x271a067c0cf138d) (w 0x1fdc06784610092 0x1bac1b386f68093 0x1a43ac40cf8e8a 0x1bae505872e80d3)) (q (w 0xf8632983e10869 0xf1c19480611629 0xb9c21a8437075a 0x1b6433e88e70cd2) (w 0x24423a2c0db08aa 0xf8647387e707c2 0x2444332843107d1 0xe6a218c7e711ce)))))) (q (w 0x141c4b4439b850a 0x114c37747f7808a 0x3ac1f0482f8df6 0x19a4194843687c3) (w 0x20e622886d90cfa 0x20ee00180050221 0x426c22902b9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,255045270354451626542989181007),(10,6937391252185562137352696987500616),(17,516155),(18,16174530623),(19,10330573020586223779857),(20,1761382),(21,7674638261116055158919),(22,954875282531164297),(25,38219666114402621207803239570984796295),(35,15717511525130361974661126),(36,7140032164530623563781103084617815),(38,111611974123661),(41,13208386729564038815782),(45,9664323631),(52,16912728127),(53,990912328102273181),(54,9335133493863080468661),(55,37783248779414564717821992),(59,1302544),(66,4543799527835262103925777867423769),(69,132502896582791),(71,9003105606939358675099),(74,8892272009660182266008),(75,5760432126539666074735619711574022),(76,15100141599),(77,10670973007),(87,87421510426771),(88,846779546229465235),(89,87421443301514),(90,118208171557017),(94,25390246441296929262764057),(95,129207314800794),(96,13577312604388663763017),(101,3033010246829383721678415545872637485698392070),(102,1859799),(103,1080977169931051089),(110,103365905588376),(120,87421711769734),(124,120407060603014),(141,15101181983),(142,76473487395749536770457772),(149,547230857286301562250231775387),(170,222104838832168),(181,1835103),(185,10671235153),(188,10201342041),(203,129204428857517),(209,8707921672960638042284),(216,9298240006267967250602),(217,7464233777429623068099558614106184),(222,130305752514731),(228,401447),(232,1058472918575866025),(240,5829819707764255350814),(241,1187936),(243,102816082665617),(244,132503232192687),(260,1378133375638200343),(264,86866855059519),(266,623994626325274099663716581544),(267,139100771778736),(270,931043344366755119139971072084),(271,8892267506062434107567),(274,132503299317935),(279,1139543212648267957),(287,12416393279),(290,8892366568211067805864),(293,120406858768467),(297,120410617364555),(298,94904034426425421198606367),(309,1711436585125765173),(315,114363102224523),(318,12685107368),(329,4612203984067756539964),(330,70730646931632093517660294),(331,8486466158037581258886),(333,1801474489457164318),(334,132503500611645),(338,711630868967972894),(339,1135033558256984169),(340,72543851184605551442641040),(341,220457719136328),(348,316950433232108345336158421052),(355,9335137998014879834326),(361,127008023109834),(365,1035945026109628550),(373,255043154365291878823684554758),(374,120410416431258),(380,139104597278907),(381,1139543212648243404),(382,29319808829433625991946266),(384,27506161805062804009533446),(385,8265069165717538734161),(393,1067447680156934282),(407,129207314800841),(411,128452353245149422426865676),(416,9298240006267967209642),(419,1135039063398908045),(421,108202698242201285848326219),(425,1089997561312190569),(428,8154447284910453022918),(437,1085497267669557417),(438,111225898334040836526579789),(445,132505379938511),(446,116562259992721),(447,1139513522210095258),(453,1085491220020134100),(454,1085481873298555055),(455,1139540463198101691),(456,1085494517279621265),(458,1058472370632253579),(459,139104597278893),(460,13355924648408021327914),(461,1139543211641364653),(471,916177787583101432530488442964),(472,15237492543926395592746),(476,981870484633411611),(479,8670987648569691422859),(481,133055739748507),(488,1693417239149862968),(489,16241369205),(496,2596388618048186549767325765558303),(503,66499000730108219992170698),(506,9335142504910625865901),(508,76473487305666550650331282),(525,119311441690777),(527,123709286916303),(528,123709622419609),(529,104576031414278396255133725),(530,1058466323519676623),(531,123159866687640),(533,7626502961103991870879596248924232),(536,2596388618048149642768379464114198),(541,932356183741882514),(542,109412615340170),(544,32644945066126123295170586),(563,37480131907821365445066780),(567,1103514963975757970),(568,121510733349021),(570,9298240006267967611082),(575,1523775),(576,139103053611165),(582,316941969755170284161674199062),(586,264950301641537240492568870991),(590,990912328639144095),(591,128655343083563),(596,114852675792886373586575389),(604,436900847076114494),(616,132503701938349),(619,436900846807679038),(624,14905532195049333653533),(628,12550791341),(630,711654509138894875),(631,931039717589260245355782144072),(646,117657944973335),(651,1062978719843836079),(654,1837537373954220104),(655,15100919952),(656,102816686661805),(658,37480722275694266527842348),(661,1085496717980573866),(664,1135040163111411824),(667,1630433370859986986),(670,1906774311216278323433512003518490),(673,65893947393870761792094364),(676,981871589849776175),(679,1085495618804785327),(694,129207784136843),(704,25390357139784014957264902),(708,1085495067438088337),(709,1103514965451964596),(711,16443482301),(716,37783101309056862575353898),(719,4722789854223926706202),(720,14362542169),(722,129205167055017),(723,1008919576832639023),(724,9298240006267967234218),(725,1824026575072108616),(730,9298244509318241820880),(732,9335151511563212128460),(738,9335110967618539217053),(739,237503102304318),(746,213856219643910),(747,1035945575932575878),(748,216055242899462),(749,218254266155014),(750,213308745809960),(751,222652312666118),(752,224851335921670),(753,129207314800838),(754,3416427),(755,132505044328583),(756,3514655),(757,3547451),(758,11622025295916583059516),(761,3547409),(763,3547417),(766,3547421),(767,3383583),(769,12081045679),(770,38689094625415645897154582),(771,12987084341976450588745),(772,986399381686542483),(773,216059672625224),(774,3187043),(775,3186983),(776,1914089222441812010),(779,17531121683048928624328710),(780,13893156939),(781,1801471740275482642),(784,3350841),(785,9298217479472999424154),(786,106390084321065885277839377),(787,139104597409979),(788,1058466873409659027),(789,1711436585595797564),(790,120410483581067),(792,3187015),(793,130307833077937),(794,3219787),(795,3099395317538511470598),(796,218258695880776),(797,222656742391880),(798,94905289007684416478355482),(799,12987489730268706381904),(800,224306009833544),(801,563003285842886718),(803,30830486416546749686562822),(804,2596373760651725951946609912168479),(805,3187019),(806,106391117392786004835549214),(808,1139544311153000629),(809,3514715),(810,76171219020333936612565192),(811,3481935),(812,3514703),(814,1085496717913841871),(815,599229175598864247485581377675),(817,2596433184796368979650289248952342),(818,3514711),(819,3383643),(820,3416411),(822,227057741840443),(823,38689795628729638756933694),(824,76171219020333936612573384),(829,8707921672962785788108),(830,4722803383716721328190),(832,63145794036037720617211347521329856569),(833,38689094494810157191872538),(834,1085497266528706761),(835,3383655),(836,111225898279992692725637137),(837,3449191),(838,3481959),(839,38689094629935189986885658),(842,3383659),(843,134706416214162),(845,3874280172425214066732),(846,129205167055014),(847,1053937981860438171),(849,132502963200105),(850,3088753),(851,3481969),(852,1053958323832209555),(853,3023201),(854,792713258406576209),(855,1878064824006098994),(856,3449203),(857,8634058125025498710151),(859,120410483581133),(861,13892149319),(862,102816753819802),(863,9298244509318241714380),(864,8634112174271025766570),(865,76171182131347190535807180),(866,1842020078430904330),(868,123709419675671),(869,38690238436163497690366014),(870,127005405601961),(871,123709756661965),(872,1067482319001608397),(873,1013430876934668495),(874,37783101309060161110409278),(875,8670983144970466771151),(876,228707009282110),(877,230906032537662),(878,233105055793214),(879,316947410474810426097557692478),(880,8855446083207043825808),(885,13825720367),(892,8633918497494601515146),(894,702645111263797276),(898,123159664853081),(900,139100570378413),(901,1035951069798907993),(902,38689205319406831364694045),(903,1080987066072694873),(904,102815948423322),(910,13872528066311206142008),(912,1135030266030686301),(913,1918659564040838266886),(916,1139543212648317098),(917,1135026963334570077),(918,1585329197751697487),(920,1085489020795486384),(930,2596433184796368975130743951056925),(941,132506722099345),(943,102815008776326),(944,1013431426891784399),(947,222654258995218),(951,76473265962754263198695580),(953,1139543212648169648),(954,1080994218401956011),(955,13872528067409711112248),(956,139104060121269),(957,316947410622438425180424880170),(958,129205167063215),(964,139100771729578),(972,1085495617529675945),(975,1085491220020134095),(978,12322934001327489499206),(979,14832836817),(980,13893189713),(981,13893189833),(982,1761394),(983,129206509478033),(984,103366643826715),(985,3449209),(986,13651153627726515724338),(987,38689906309194081282752568),(988,56826413437432737830223935),(989,38689906309194081014251576),(990,1693417239149863000),(991,2892063),(992,227057741840446),(993,4612203984067488104504),(994,194072393007166),(995,4722803383716452892734),(996,623994626214584604382704558251),(997,933974),(998,8855148803293056737310),(999,1134993975837843473),(1000,316947410622438425180156444710),(1001,4722834908913844338744),(1002,4280153588489666625598),(1003,1058466873409683663),(1004,117657945956491),(1005,118211393175687),(1006,968387732895318154),(1007,9335137992516986142927),(1008,113813212455110),(1009,3547423),(1010,13893156945),(1011,235304079048766),(1012,12987016787982040104977),(1013,38689205292383034577305622),(1014,139104597278781),(1015,1094477525801844870),(1016,72846340956976084891861126),(1017,846779546028187787),(1018,139104596893867),(1019,130305953980587),(1020,1139543212648317130),(1021,12416549017),(1022,8892371088853192482961),(1023,3514721),(1024,11812519982),(1025,3416379),(1026,104576695564619044209549341),(1027,13577871088677286715472),(1028,139103322218696),(1029,120407194820742),(1030,3449175),(1031,3383639),(1032,114852675792886372848328764),(1033,963857192078991494),(1034,139103053766856),(1035,15034138713),(1036,2892119),(1037,3416445),(1038,213310893555784),(1039,1080943082922696735),(1040,120960977199251),(1041,102816686686381),(1042,139100771729562),(1043,120409073901718),(1044,102815008735371),(1045,1062978718233223343),(1046,132503769120943),(1047,9298140877039728304144),(1048,102815008735366),(1049,3383631),(1050,38689205292379186219532358),(1051,1013431426219999344),(1052,38689205319406831163392026),(1053,981871590655615111),(1054,127008023118031),(1055,118211460325577),(1056,9335065932723656458447),(1057,123155906568222),(1058,1835137),(1059,990912328639307915),(1060,1612350795918393382),(1061,8633787858466026315806),(1062,134702188298408),(1063,1085497268004847784),(1065,16107962497),(1066,132505715417264),(1067,1139543762471190740),(1068,8892371093803075444872),(1070,1080987070167130256),(1071,936862535504175239),(1072,37783175123059703584325706),(1073,1053944579131490442),(1074,127007553347719),(1075,14020088508102268911676),(1076,121509995208909),(1078,12416557208),(1079,972895727079022663),(1081,1089974476467503274),(1082,3383667),(1084,9298244509318241452204),(1086,118211460325511),(1087,120410416455878),(1088,111225898279992692725645329),(1089,91819892490375),(1090,118209916428351),(1091,1085485721589465289),(1093,990912328639144093),(1094,963857741767704715),(1095,114363102060679),(1098,1139544862318485724),(1099,9298167940976341516444),(1100,13577366650333239574576),(1101,120410684514451),(1102,968361341394960518),(1103,1058466323385409671),(1105,72543814286610505391489168),(1106,1139531116342493384),(1107,123709890977992),(1108,134706416525492),(1109,1139531664621740211),(1110,990912328639144083),(1112,1139531116678078603),(1113,9298244509318241714379),(1114,3481963),(1116,139104060407989),(1117,626468390156358621926326878343),(1118,11745444009),(1119,1139531116678078666),(1120,96218408771723),(1121,1085497268005109960),(1122,123709622509772),(1124,13872528067959399579673),(1125,114363102093451),(1126,129204361674891),(1127,1914089222441615402),(1128,14564319433),(1129,1085491219147604166),(1130,1135039612953682121),(1131,990912329109119178),(1132,1058466322915647686),(1133,1139544861244612796),(1134,9664061471),(1135,11678122015),(1136,120410617782426),(1137,10551929457416385806361),(1138,124807925784691),(1139,4722803383716721393726),(1140,72543814250580058836615312),(1141,4612122917624525439038),(1143,8634067138824709456076),(1146,126451555590243),(1147,13356005721448725102666),(1148,601701730873113600380110192774),(1149,38690238350587407786033181),(1150,27506272503542194532073478),(1151,134702725243050),(1153,10551960980964509982742),(1154,12765709902292852490266),(1156,3911061066183835009030),(1157,1139539913509396685),(1158,1139539913509298381),(1159,12618090910408166268998),(1160,4722789855321559089174),(1162,13355929156955920621615),(1163,86441553801714655652192281),(1164,132506252337354),(1165,102816283861146),(1166,38689094494809606832078874),(1167,113813010128967),(1169,29319808793404828972982298),(1170,130307229155533),(1171,1612350795918622790),(1172,316941969976585270539126980630),(1174,1058469622188753101),(1175,12765561280205473407007),(1176,139104060407995),(1177,4280113052794485407824),(1180,1693481561586827352),(1182,4746653365566915466453483746058440),(1183,940873120095320660024565923891),(1186,37782916796577929243353117),(1187,9298240006267967471818),(1189,968358042658816138),(1190,37783101318056363772248104),(1191,37782953735096574841094184),(1192,12765709898993713274909),(1193,1062978719844114637),(1194,139104060407965),(1195,1139543762471190745),(1196,114852675792886373922201692),(1197,132506990485703),(1198,132506990485680),(1199,76473450488742895968469198),(1200,12322848430735546228806),(1202,1012735900909727103666564030482),(1205,1085496717980950733),(1206,14020088509202183315548),(1207,8154447280511064170674),(1208,139100771664026),(1209,986391685037965469),(1210,106390195055573523063570461),(1211,133053592002706),(1212,8929066403223441719442),(1213,1089973925570625682),(1214,8929215044004330766538),(1216,1013429227533009096),(1217,130306826453197),(1220,70730278001249820706291850),(1221,16174710961),(1222,465561775549407417097021457150760446427167),(1223,8892389116998885998797),(1225,38689906390261073732845630),(1227,132506721845329),(1228,986403230916870298),(1229,1139544862318100653),(1230,102816686669997),(1231,623994928667413969166757707983),(1232,129207314809039),(1233,25995004526041467670028294),(1234,8929215044004330725581),(1235,8670987639222433071242),(1236,32039633624114613744893962),(1237,1103511116020621519),(1238,34156139337734042256015377),(1240,986399382491603098),(1241,139100905898152),(1242,8265136760399987286172),(1243,129207314800721),(1244,139104597278877),(1245,128107064975561),(1246,1612398074985767010),(1248,626471110755867013863351468170),(1249,15235178663),(1252,9298244509316631068777),(1253,13208332681419164295238),(1254,13892198471),(1256,1040445326933246090),(1257,990912328840200339),(1258,1139543762806735053),(1260,114363102470279),(1261,316946806048821131826755403793),(1262,12618090910408166268950),(1263,1089973925906169995),(1265,8965964399367460831366),(1267,8892375600151817486536),(1268,1139544858761240749),(1270,103366643761299),(1273,104575551798932480008347677),(1274,118208171556999),(1275,11812552750),(1276,10670538768),(1277,1058448728715903115),(1278,1058448728716075162),(1279,11677589521),(1280,563003285842673689),(1281,85768417288283),(1284,716125673307725840),(1285,13824811039),(1286,10603847727),(1287,1842004685268148230),(1288,102816485294234),(1289,9664323615),(1290,6936818041062713122950),(1291,1666400589322141778),(1292,986391685037899933),(1294,38689205305894383349112858),(1295,1049465718582927530),(1298,132502896590993),(1299,1058449279075868826),(1300,126455582638214),(1301,109413152407687),(1303,120960977551507),(1304,8634058125577939419274),(1305,132502896558225),(1306,120411087610010),(1307,9003065076741266096306),(1308,1053962173465280650),(1309,316941969976585272188461531210),(1310,1094478076094881962),(1311,71032730812578761746538634),(1312,15503982681),(1313,13356040359),(1314,109411608748178),(1315,13824811025),(1319,16443400372),(1320,11745443879),(1324,98416425255046),(1326,8634112156676692074630),(1329,16174669994),(1330,1058470171944542378),(1331,76473561110659443088392348),(1333,132503702012077),(1334,76171182131347188388020378),(1336,1089992620221554834),(1337,113256610586695),(1338,127006949105834),(1339,13651113095330943262770),(1340,129207784546474),(1341,113260302041135),(1343,10603716655),(1345,139100771164253),(1348,11678236735),(1349,11678195775),(1350,12483543103),(1352,1139544312226742451),(1353,1062952872394317853),(1354,1139543762470928564),(1356,9298167934925336166493),(1357,264948488215860274008162517009),(1359,102816082665626),(1361,102816753819818),(1362,9335151511563211866284),(1363,9335142475223274987690),(1364,9335142475773030801579),(1365,34156139337730742043402257),(1366,29319808829438024038457370),(1367,981868288160776281),(1369,1085495068646342832),(1370,1139543212648366256),(1371,126456253702278),(1373,100949253964441708053258310),(1374,8634062630277010899082),(1375,626471413208682846405227020459),(1376,8080642281020750913695),(1377,986391685037899935),(1378,8929070911222122234002),(1379,806231754809622662),(1380,96768768680071),(1381,127005338452103),(1382,4280081524847911886904),(1384,842269349062525062),(1386,1058470170803527855),(1387,9003105611336935686322),(1389,2877899250978227568646),(1390,8633787863964255625246),(1394,127005405601927),(1395,96768768532615),(1396,1139540462124204220),(1397,13577380161132188983344),(1399,1139544862318485692),(1403,8043492043707663343646),(1404,16913268865),(1405,104576031423286146071388186),(1407,1302624),(1408,128104917229737),(1409,10201276503),(1410,131957033410728),(1411,15637799081),(1412,1053962173465305226),(1413,131955220553809),(1414,918845935957803149),(1415,85765866643483),(1416,12081045649),(1417,11678236816),(1419,13825605663),(1420,1139545409590984885),(1421,102816149774488),(1422,1053963822531436699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42428c0eb0e8d 0x17d4056403d807a 0x7fe0ff87fc815b 0x1f42ed85f901d9) (w 0x3b6107825e80fb 0x17d63b585130ed9 0x18da224c44d0891 0xbac1f543a38746)) (q (w 0x63c12a42eb87d2 0x60c0db815c84ab 0x1ff614583f48bf3 0x216e0ad82891549) (w 0x80a0f0c1e10e79 0x1bea435c15902b6 0x207c39e47cf8f9e 0x7e60fc82a290e3))) (q (q (w 0x10c620380a70861 0x1c4a381c4150e05 0x11843b84877882a 0x1184393487b8e36) (w 0x101c3bf47278f46 0xd9c38747138e26 0x126c25184a50e06 0x17d43b847038f8a)) (q (w 0x1ecc1e5842a8eff 0x137c3ea83730662 0x10ae26b88e70db6 0x68a3e2c15b0ff9) (w 0xac421641a38a4e 0x22261ae8a7a8ffb 0x1e82393c3670e4d 0x7e2448c7a30f86)))) (q (q (q (w 0xa2445541f98516 0x22864f48aa49127 0x21e2455c4df0fa5 0x22be0ab81fd09e6) (w 0x1a2245bc1bf0405 0xc6c4d3468989be 0x1bdc2898aea918f 0x29da37ac6fb0dea)) (q (w 0x1e863d0879d0a62 0x1c82476c5130d95 0x11d44be48f1936e 0x175a18cc2b10632) (w 0xcec58e48f38086 0xc4e0e183129203 0x93a0e1c1c3068d 0x8c128424f8046))) (q (q (w 0xa6e011829a84a3 0x2aea036c22b00d9 0x22405843478922 0xdb62e5836c8163) (w 0x12a2245c48b0c0d 0x173c57544a98b9a 0x189624386248c0f 0xfd2344c5cf0d11)) (q (w 0xf3415443f582b6 0x14f6011853c8553 0x1eea483c0231239 0x1ee454447bb8ba2) (w 0x244e2e989da8f73 0x198a341c0230d05 0x4ac1304663890e 0x12624480488257))))) (q (q (q (q (w 0x1d12175c48f05d5 0x17442454487890e 0x122e2e688108913 0x952247c49115f5) (w 0x25ac18c42558046 0x12463d087968633 0xf041e782b11311 0x6ec0ae43cf957a)) (q (w 0x1e860718a1c8e8b 0x20542de89d51631 0x24760db81a69023 0x1e0c37786890f0d) (w 0x24ae289878e9243 0xa9a49ac81b12d9 0xa4a153c7d30f86 0x1e4e3c987950e42))) (q (q (w 0x1ef249bc1c10681 0x186a352c6070d4a 0xa9c1a9461b8002 0x1a042ce42a78fa6) (w 0x85610a884e86a7 0x268a153c2a71121 0x1bca00bc4c7002e 0x1db20eec79703ba)) (q (w 0xddc41744c780b2 0x65e0f281968b3b 0x1bce26f88810de9 0x28ba37ac19d0b51) (w 0x198a3dec31b08ea 0x113449447d388aa 0x213e2258447073e 0x175a440c4770889)))) (q (q (q (w 0x6e40d1489185fe 0xdec1ae41b98e52 0xbbc17980d09253 0xd5e1bd835685e7) (w 0x24ee39d848f0e65 0xe8a1ccc4b50731 0xe2431643a38756 0xc6c4cc88d88757)) (q (w 0x26ac08f88da8c5b 0x236e0cd8264823f 0x1ecc35086c706a5 0x23dc20786990d2a) (w 0x144c26f85c110c2 0x43432f4353896a 0x40c4e945c1800e 0xac419e897c8cbf))) (q (q (w 0xc7446584468d33 0x232e1dd88ac90c3 0xd0e462834312ad 0x126639784990e91) (w 0x24b24a0c3f11305 0x23121f8c8c507e2 0xfbc0b5892d862a 0xfbe0b584b10932)) (q (w 0x125e39784970e95 0x23140b543ef87de 0x5ac0a4810e9287 0xd4c3a84949810e) (w 0x1d643ab870107a6 0x5ac1c287550ea6 0xd541fe80871296 0x211c222844305fe)))))) (q (q (q (q (q (w 0xfbc2ca83791286 0x107a043c49902d6 0xfbc04383538766 0x1f5a043c49902d6) (w 0x12641f7808706a6 0x37429c408782d6 0x53c14089310c66 0xe1436b88471292)) (q (w 0x110c1aa83fd06f2 0x107c1d984450686 0x12640b583ef010e 0xd0e18e85c0810f) (w 0x1d32043c087092d 0x21c1a9c72f0926 0xaca043c4970b26 0x11ac2348379907e))) (q (q (w 0x1264043816b07df 0x125c043816b095a 0x150c287408786a6 0x11a64ff86e886a7) (w 0x21e0b58141010d 0xf020b5c0890261 0xd6425843c19136 0x1c5c31e874686b3)) (q (w 0x55c521446b8ea6 0x28a2249c8630352 0x149c33d44978336 0x18f604387c08933) (w 0x1b5e2e785c90f45 0x21c07182710a79 0x1f5e05d8a588f83 0x19b241fc351124d)))) (q (q (q (w 0x2b7439e466d810e 0x19f6043867c908f 0x1e1a495c92b0f21 0x239a4a1c76506ce) (w 0x25260438781155e 0x26d24a5c52712b9 0x10744044963855a 0x1c6c4a88732883b)) (q (w 0x83c0ca815c8e37 0x259e3f989e292a3 0x123c01b805500f9 0x129433986670866) (w 0x156043830906d2 0x1f6130895104bd 0x13fa02ac05900a9 0x13fe3b8876b0bea))) (q (q (w 0x1fcc4b380f70011 0x1fce49587948beb 0x20ae1a2833b1055 0x2236dc0870db5) (w 0x21c381492b95ca 0x2a944508b1a8e07 0x18f433949518502 0x1a3e043868e92cf)) (q (w 0x1cea4b4ca130e5d 0x25a43a4497f95ee 0x1ede04387b69307 0xf9a096c0870259) (w 0x21c25343e7810e 0x128e04384a2894f 0x10da3f4c0870fd1 0x21c21a4437810e))))) (q (q (q (q (w 0x10ce0438432886b 0x1282252c0870949 0x21c1f544a1810e 0xfb604383ec87d7) (w 0x10e21f4c08707d1 0x21c4734439810e 0x1f0e04387c291cf 0x171a481c0871205)) (q (w 0x21c36c45c7810e 0x1f9e04387e68db3 0x259236ec0870db9 0x21c4834965810e) (w 0x24460438910920f 0x25124b0c08712c1 0x21c4d64945810e 0x560438014930b))) (q (q (w 0x27ca3e3c0870f8d 0x21c36a4987810e 0x1f4604387d08dab 0x24ca4c4c0871325) (w 0x21c3dd4933810e 0x1f5604387d48f77 0x1b2a326c0870c99 0x21c14946cb810e)) (q (w 0x244e04389128527 0x14f22cfc0870b3d 0x21c26b453d810e 0x12e604384b889af) (w 0x1c322ccc0870b31 0x21c3bd470d810e 0xf8604383e08ef7 0x1a0a41cc0871071)))) (q (q (q (w 0x21c2184683810e 0x10ae043842a8863 0x22aa153c087054d 0x21c47648ab810e) (w 0x1e4e043879291db 0x23ea4bac08712e9 0x21c15c48fb810e 0x19be043866e8573)) (q (w 0x213a302c0870c09 0x21c51d484f810e 0xd6c19e893c810f 0xfaa4c8c3850aaa) (w 0x143439749938cca 0x26560f987428a1b 0xd6a3e0c4570f81 0x38c29e49999166))) (q (q (w 0x1d941d3871a81c7 0x1bda29ec7630ee2 0x6741a944c7898e 0x1034209864086a7) (w 0x104e05185e0881b 0x1b1a37bc10513f5 0x63c483471b8c7a 0x269e20a84a28ec7)) (q (w 0x26b617a82ef11b1 0x26be2e98a7f0861 0x158a4dac19d1451 0x1ddc2bc861d0412) (w 0x170c01183010bbe 0x59c41842098616 0x15e62028aac8ac7 0x15d41b084e51265))))))) (q (q (q (q (q (q (w 0xc1456b835b11fa 0xbf41cf82ff061a 0x15e61ef84050af2 0x10e23bbc3a70d1d) (w 0x8ac2de4831874e 0xc8619d83208457 0xd6c03a803f0625 0x1a163428808807f)) (q (w 0xa5a4dfc2771461 0x21ca14bc1a90006 0x2244bb49c59546 0x69c02285c0938f) (w 0x6d40d782508b83 0x273e23d89d4836b 0x10d20d2c5c10349 0x205432f45c1874e))) (q (q (w 0x34c488465f8566 0x275e2938ae893a7 0x19ee28483390cf5 0xfa24edc63d0d41) (w 0xfb2053c409014e 0x1c6c2d649e18cca 0x1abe35786d88e37 0xd4621c835107d9)) (q (w 0x1b724f1c3890aa9 0x114c25148cf919e 0x13ce279855693cb 0x1b72446c88d034d) (w 0x172c38d49e9916a 0x24410945cb8a26 0x27ae1bb84a48e37 0x14324f7caa91389)))) (q (q (q (w 0x2a0c2a249f18296 0x4724f9c37713d6 0x16ea4fdcaa50452 0xd7a502c28311fe) (w 0x281e48081d509b2 0x202423c84f11565 0x28762a581d29437 0x189a510c6590fcd)) (q (w 0x149c34f4a238b0e 0x1de63bc8aa30d7a 0x972467c309119d 0x143234fc25f0d3e) (w 0x28c60a78a2d8282 0x20b23e4c7c903a5 0x118415c423d847a 0x1d5c3ac874f102e))) (q (q (w 0x10e251dcaf90e2e 0x1d4c521c3a70612 0x1cfa524c74d0e92 0x1ccc39a873b1486) (w 0x7cc10084688e7f 0x1d642df88370aaa 0x21142e787550b92 0x25a60a089689487)) (q (w 0x7cc46f4a4b82a2 0x5043f88a4d8e5e 0xb2c16682f102a2 0x292c3a4835d1012) (w 0x1d644228479106e 0xbc62e787550b92 0xacc0a08a4d10a9 0x21140a8879f07ae))))) (q (q (q (q (w 0x16f42e787550a5e 0xbc62e4875905e2 0xbc423cca4b0e91 0x1a143a442f1908a) (w 0xbc42df8a43106e 0x1d642e78755108a 0x25a43a442f18b92 0x1dcc1b5c36b0726)) (q (w 0xe4e3aa87590a4e 0xa2c0ae836b0aa9 0x1d6417882891316 0x21142e785c90eaa) (w 0x1a1623c884486d7 0x28d43a180d30881 0xacc4c881d505fe 0x2314279818106b6))) (q (q (w 0x1e7c1c2855710aa 0x144429785b70d0a 0x5741c9875306d6 0xa2414587471316) (w 0x1d6417882670502 0x21142e785c90eaa 0x28dc046810e8303 0x28d420c867105f2)) (q (w 0x1e7c15883d7079a 0xa2e1c288a710c2 0xa2c15989410851 0x5240a088a70f3e) (w 0x155c0a784f309ea 0x28d2145c3850aaa 0x94214850d13a6 0x5040a785950e5e)))) (q (q (q (w 0x155c0c0885509ee 0x70406e42f1870a 0x24943ef814f0a76 0xe142aa828b05e2) (w 0x7cc100851e8383 0x164446141c18382 0x13344c8428b92ae 0xa7c2ab42f18a96)) (q (w 0xd741eb82f10b7a 0xa2c29788c50566 0x7041c2879f11a2 0xbc647c825c8517) (w 0x50438089170e5d 0x8c2e387e3029e 0x165c4df82f10e8e 0xb2c16685b70e96))) (q (q (w 0x1c5c1ae895b0592 0xa2c23e847b1012 0x7043a683850302 0xd7426686708383) (w 0x16d4434828b9376 0x26043cf42c9870a 0xac415681c10592 0xbc61f9835c859b)) (q (w 0xbc4166828b0d7d 0xe140e082c90f3e 0xd6c19d893c8383 0x27b421f89d08517) (w 0x70452042c984c2 0x23b435c87550b36 0xf4c3a981810c7a 0x1ee415141c18b22)))))) (q (q (q (q (q (w 0x5a426d84dd0382 0x162c2dd80050eb2 0x55c0db81bb0426 0x97c25f81a702b6) (w 0x1644226843f0636 0x7062c8834306be 0x1ec1e3803b0c6d 0x194c41c8987125e)) (q (w 0x36448887e7001a 0xb3633e88e705ce 0x1c8a173c329061d 0x94401c800d031a) (w 0x8c36c88031222 0x1004201864085e3 0x173c38e87508687 0x48c1408a3a86d7))) (q (q (w 0x97c560812384ce 0xf4c3ac4393887e 0x15d40d487f5078f 0x18cc2dd83c6879b) (w 0x95c52c888f15ce 0x15d409883cd0726 0xcec0228323087e 0x56c0b582128727)) (q (w 0xe4c0d581a70df2 0x25ea0b5c045087e 0x2244bb801f0382 0x164421f86f914b2) (w 0x1d1c19d83230b2a 0x24e426d41ab8046 0x2854164801d02d6 0xc8c2c884bf087e)))) (q (q (q (w 0x128c33b87b30676 0x2cc2d081810e9e 0x12b4091844d0b2a 0xc8c2c8859506ba) (w 0x99c51d41238676 0x285440a88a708e2 0x6ac09182d70596 0x16442ca80230e8e)) (q (w 0x10fc098833b0646 0x1d6449a87548247 0xfac40a88b30cc2 0xad41aa82cb099a) (w 0x1d2c2c88757089a 0x1d3a0b5c7530b2a 0xd7425681ab91ce 0x28405985a102d6))) (q (q (w 0x10fc22681310246 0xcec19181810b2a 0x5ae09d87d88247 0x10fc09181c18262) (w 0x7452c41238b2a 0x16a00ec69d13fa 0xb263a1805b827e 0x141c4e0863315cd)) (q (w 0xaf43a4835d06be 0x128c339880f07d6 0x6042dd82f9089a 0x2842c8856b0ea2) (w 0x1d3c203801f12e2 0x1f5c3a58a590282 0x2cc380828104be 0x223411288a08647))))) (q (q (q (q (w 0x149c435439382b6 0x85c2dd8393003a 0x1f5c56282130d2e 0x97c04489710646) (w 0x291c3a143238502 0x1140cd835f0727 0x97c0448a450646 0x4fc374828112e2)) (q (w 0x29dc3a943238276 0x98412f81a1040a 0x1d441e9862b04ce 0xf7c2ca85930f96) (w 0x89447443c78fb2 0x23840ad888d157a 0x7418d8392879b 0x127424282af079a))) (q (q (w 0x1d341cf844b11c2 0x29143a5866307d2 0x28404482130fae 0xf1c407813f0dd2) (w 0x19cc43a86751036 0x1734380841512ea 0x1c5c0a0874f08c2 0x4ec1918759026e)) (q (w 0x99c15c401d8eae 0x1054230801d04be 0x1d3c2e6813b0e02 0x1d5c09b87170282) (w 0x98200ec3230eb2 0x7600e8265138e 0x1444285894f0ea5 0x16bc2d8857d0afe)))) (q (q (q (w 0x994130856f04ce 0x166c1e2806e855f 0x130c242851b0a32 0xc94281849d0a02) (w 0x1d3c3ac85cd0ea6 0x15fc464406f85fe 0xcdc2918155046e 0x3842ef82eb0096)) (q (w 0xc6c3a689050752 0xbfc157818b00de 0xd741af83610672 0x9c1cf82b50e92) (w 0xfac16182bd0576 0x16443e5875107d2 0x1ecc1e3801d0ab2 0x199c34a88751036))) (q (q (w 0x19d433b85f7101e 0x25d433f86730cf2 0xc8c3ac84610b9a 0x1c5c09f86e90142) (w 0x5043a78415026e 0x128a00ec13b0e02 0x12e20a80278302 0x8c037c18111cd)) (q (w 0x743a38701082a 0x5560a0874f0276 0x22157c8c50f3d 0x164c05d80b913be) (w 0xaee09182ec8173 0x1d7c00ec01d0261 0x164425f84da8587 0x129c40c89dc85d7)))))))) (q (q (q (q (q (q (q (w 0x2a4c38b4323880e 0x1d3409b829f02aa 0x7443185e30a0e 0x7c57381d706be) (w 0xcde00181311106 0x44a1c9c39d06b5 0xcdc0028003026e 0x15c411943c78d3a)) (q (w 0x110c1e0809f0ad2 0x180c15086e110ba 0x7cc14f81410276 0x178c4d082d500e6) (w 0x7541e3831b01ea 0x6c204fc337000a 0x23fc4e1848305f2 0x7cc301825d10ba))) (q (q (w 0x44c0ce877d04fa 0xc09b8141027e 0x178c18b8163000a 0x27c010835f06ba) (w 0x118433e409f866e 0xc45d41138b9a 0x1d640898afe8363 0xd8407a87170362)) (q (w 0xd7c1ae8a39087e 0x1d1c43180230042 0x3d604f83370006 0x10d41d385790ead) (w 0x44c25286730cce 0x1d640a0874f0b92 0xd843198ae91526 0x1c5c58480d30016)))) (q (q (q (w 0xb543a5874d01e6 0x1d4c16b875103aa 0x840eb825b04b2 0x27c00181091472) (w 0x1d520d8c33701ea 0x22d428085130caa 0x2a4c21b87590cd6 0xa2c19e82ff0b7e)) (q (w 0x9640d889bf06b6 0xb5c01081d70316 0x28e4584871705aa 0x3d408480f30e9a) (w 0xcdc069809f0ea6 0x29d4514409f8006 0x3d4022849281eb 0x29120d8c35d06b6))) (q (q (w 0x1c02081310276 0x27c16180f50926 0x208415d816c8467 0x218c19281571016) (w 0xce402281a90012 0xb0c0d8823306be 0x48c410428b813e 0x1e82091c009064a)) (q (w 0xe9c38b874f1482 0x1f643a68133027a 0x48c0218131063a 0x16543ab81810e96) (w 0xce41458a290b22 0x1d1c0d8823306be 0x2bfa021c09f0586 0x28405987010646))))) (q (q (q (q (w 0x6042c887570262 0x1d341b085950e96 0xc7c1ae8a290bc6 0x27c02180f506be) (w 0x19cc31f8afe8167 0x2cc06984390cce 0xbfc1b0874d074e 0xd742f187570e96)) (q (w 0x3d42c8859506be 0x2ce021809f1452 0x1d1c01184550971 0x1c5c16181030e9a) (w 0x2cc0cf800901e2 0xd8457f809f0086 0x4dc501815481e3 0x1d3c05f80f58e9a))) (q (q (w 0x10c07881310282 0x3c609b8716817f 0x1dba07ac12f01e9 0x1f04071875904ce) (w 0x1d3c3a6871708aa 0x3bc07a813081c7 0xb0c3a3874f01c6 0x27c0cf80090316)) (q (w 0x141c18b82ff1342 0x10c05980bf06b6 0x264c3f340438282 0x27e2059c2bd013f) (w 0x206425387d306d2 0x8243f340bf93ba 0x1c0422a80a5010e 0xe9c09b813b0e2e)))) (q (q (q (w 0x243c15f82b7017e 0x1ffc40788750f66 0x21e0c086730cee 0x129c25183691411) (w 0x277a043c181010e 0x1d1c3a98a3f0ada 0x11541b4870d092a 0x4cc09c87170dd2)) (q (w 0x10543a884bd0e02 0x10bc1d380871482 0x1d3c0c080430e92 0x1c02043c5590282) (w 0x1d3c052c4150276 0x22441340bf8282 0x42451389fd12ee 0xf3c44d8abc8113))) (q (q (w 0x1d1c08489df0112 0x19cc1ef85590cda 0x1d341b480bf094e 0x5043a78181010e) (w 0x21e03b80430e92 0x1ba41b480a50f8d 0x2260c08023027e 0x62c3aa8a250dd1)) (q (w 0x1b64281872d1536 0x199c33488b50ce6 0xc2425a848f0cd6 0x1d3451f84550ea6) (w 0x60404487470212 0x1d4406681410e9e 0xc02187490b2a 0x1d2c05d813101a6)))))) (q (q (q (q (q (w 0x4c2052c0f1010e 0x2243a3875f0172 0x1d24043874b014a 0x21e0a0874f0086) (w 0x13a044c1010039 0x13dc03a8135055a 0x155c00481630032 0x28940fa819b03aa)) (q (w 0xd9c374875503ce 0x10c3a4836106d2 0x1d5c2c881410e9e 0x28fa00cc089010e) (w 0x11543a980130966 0x3cc41a87170612 0x205c3a781810262 0x1d4415e81410b26))) (q (q (w 0x10c3a487570b22 0x1d3400c80870f96 0x13e0c087ea8027 0x13c05088290025) (w 0x5042c988170e9e 0x1d5c2c88751057a 0x21c3e580430e92 0x1faa009c8270032)) (q (w 0x60400c80130142 0x5042c988170e9e 0x1d5c2c88751057a 0x21c3e580430e92) (w 0x10c04d87488027 0x6401187c68033 0x164c40b80130e8e 0x1d3c0c080870eae)))) (q (q (q (w 0x15dc36540138282 0xdbc1ba881c8033 0x9cc13a85dc8087 0x226036811c810f) (w 0x25e204dc9e90a05 0x1112052c6f70342 0x15ac2b4825f0b1e 0x2fe16884da8173)) (q (w 0x12ec31385050f11 0x38e2c885670ade 0xacc01682f500e9 0x20544d58894805b) (w 0xefa03ac38106f6 0x225c22540ef8636 0x1e9c39840f1888e 0x40e20386e281eb))) (q (q (w 0x2034473824b07d1 0xcfc58641238db6 0x33c1818790826b 0x4e62e887b6819f) (w 0xf8209ec0230c09 0x1af40ae415588a6 0x158c34e416382fe 0x743a3412f825e)) (q (w 0x132200ec72f0046 0x8dc065419f839a 0x46406380708197 0x32c5668221008e) (w 0xc1c34d4071812e 0x8d456682210e46 0x1c40ec81db0546 0x67c273809704ce))))) (q (q (q (q (w 0x1d4402783a90742 0xad416a82d70e96 0x1a1c1ad835f06c2 0x19cc17f85f30bfa) (w 0x12c17e8aad0cfe 0x2c3a68455082a 0x74069875f0212 0x4dc3a786e90e2e)) (q (w 0x1d243808141027e 0x8c3a1813b0e8e 0x4c397400b8e5e 0xc479400b8016) (w 0x224c090812a803b 0x13e140878912e2 0x8fc036817f0481 0xa040e7819d0546))) (q (q (w 0x13c2878aa480db 0x74c30182291386 0xa04012806d0f12 0x2ba2036c06909d2) (w 0x1c63d5835b0c66 0x2404498833d0ee9 0x180c114825f00e2 0x13a40ce8aa503aa)) (q (w 0x1b40eb80718502 0x1d0c0938069004a 0x1d2401187470532 0x1f841af400b8016) (w 0x25e2e7881e80db 0x1b32063c4731349 0x56c55340cb83de 0x67e3cc8ab28233)))) (q (q (q (w 0x6c623688c50715 0x7363ba81190a71 0x128a0edc2d510fd 0x2c409841e7880a) (w 0x82614389728163 0x2a119c0250ea9 0xac44c742118422 0x92e0cc852a847f)) (q (w 0x275213ac5cd12e9 0x174c4f5428b88e6 0xa862e689e4853f 0xc6215bc3450d31) (w 0x56c3bc42bb9216 0x7360e68534857f 0xae2161c5cd11f5 0x49c4d742b98b92))) (q (q (w 0x29600380a485a3 0x1bca17ac28513dd 0xa6424342fd8ba2 0xa9e36b82a68533) (w 0x22aa166c0230599 0x172400c43038b9e 0xc1e2e9866e8033 0xa6217ac15b05e9)) (q (w 0x2e42b942998ba2 0xbe4071808e8173 0x4e2047c28104be 0x43446d4319880a) (w 0x6c61d981b0863f 0x2512191c2890ca1 0x269a192c3670a26 0x1a219bc7371086))))))) (q (q (q (q (q (q (w 0x57219cca8d05f2 0x2c1c55a433f9126 0x15542fc8550868b 0xe0653c85290cf6) (w 0x1cd439b8a010e81 0x52c018438b8dfe 0x36c38b43a181a2 0x16fc40382a2877f)) (q (w 0xb3622a82cc8783 0x1dc21c0c3810931 0xf9a1e3c76508a6 0xb5451c43cd857a) (w 0x111c538844a87a7 0x54318869087c3 0x106610d84e087d3 0x103c20b82370179))) (q (q (w 0x1a74080843c817b 0xf543d389e6846f 0xf9c53987508853 0x1d543038750886b) (w 0x129c1b2851c887b 0x249429c44418946 0x36c276871888e3 0x1cfa1dcc3b90eba)) (q (w 0x11ee3f386531222 0x13ca243c18f0d05 0x21443a6449383fa 0x8fe11f88c4892b) (w 0x8aa00bc0170989 0xccc27e422b845a 0x23d43a943298652 0x127620287c68667)))) (q (q (q (w 0x128e21289ad0565 0x942256c0cd0a1d 0x254c24c44c38bda 0x9ec07644998a4e) (w 0x132613d8a3c81db 0x26f2270c3690f8d 0x3ac21c44ed89ba 0x195448c44f3874e)) (q (w 0x1bbc3da86fa89eb 0x1340e185088a33 0x70e0018496809b 0x142a24bc653086d) (w 0x1b5439e450b926e 0x16c005451b8e82 0x16e3a185a300d2 0x74413e812f04c1))) (q (q (w 0x168c034847f033a 0x12f2097c75100b6 0x7cc30185a90992 0x11fc291c19d0efa) (w 0x16c2d1812f0982 0xc2c0708922825f 0x1dc03440e18016 0x15439240778b46)) (q (w 0x414d40558dca 0xd1c247801101be 0x7143a981270016 0x8c09f805501c2) (w 0x129433986671066 0x4dc390800b06d2 0x170c21780690282 0x168c097805b00ee))))) (q (q (q (q (w 0x168c03481410e9e 0x1562ca850c8003 0x239c26b83730a39 0x1de0ce8aca80b7) (w 0x244206fc40504e9 0x3fc48d40e18f62 0xa6e07788c6825f 0x39c488807b0871)) (q (w 0x2412185c7e70ca6 0x13c439448f85fe 0x239a294c19d15aa 0xd9c089452b88aa) (w 0x15460ce88fe8a6b 0x15522b1c94b13ad 0x4622b3c95d15d2 0x2a41a84569832a))) (q (q (w 0x11451c43518752 0x104c20643a986be 0x104e2b18772881b 0x19cc1f589cd094d) (w 0x158e30085ff101a 0x15be0a082810a51 0x18aa2b8c1f30719 0x11142ea844d010e)) (q (w 0x35c06a8011073e 0x8e409680a701a6 0x1f0c36387e30cca 0x18f42e387e7013e) (w 0x1a41ff874d0e2e 0x9c414940d58b46 0x15e62bb85ca81af 0x1d5a1a3ca21068d)))) (q (q (q (w 0x114440e457d8b22 0x19cc4f9457f889e 0x163e31e858b8d42 0xbd412080cb0239) (w 0x5742c1808e85eb 0x7540b1817f04b6 0xa0415184e903a6 0x13242c18abe82c7)) (q (w 0x7cc0f581e502ba 0xd720b1c28102c6 0xc84533885d046e 0x15bc56a8529087e) (w 0xa0451381210ada 0x270c466417f85f2 0x796140819d04ba 0x12f40f280770011))) (q (q (w 0x2a940ce89ed02fe 0x7cc0f881630502 0x7c4009898280ef 0x1dc47f81cf00e2) (w 0x1de0f981eb02ba 0x1af41168a0705f1 0x6743fd859705ea 0x58c03b82a3138a)) (q (w 0x286c17c417f8502 0x210c2e8808483cb 0x54c1c8881108f6 0x1d5c3a5850d004a) (w 0x214080892a810b 0xbe4226812103ca 0xbd435e822d01a6 0x2243fd87010336)))))) (q (q (q (q (q (w 0x1dc15189c5033a 0x165c0bf828102c6 0x1de0b1856902c6 0xa0408c815b1551) (w 0xa040db80dc810b 0x1cbc04b89108243 0x2a243a181510a1a 0x484388807701a6)) (q (w 0x24c445b80dc812f 0x29aa06ec1570502 0x5040a7809710da 0x48618c874e812f) (w 0x1eec1cd88df0f99 0x1d3c0908405089a 0x4ec04b80770e96 0x1cf2090c2350296))) (q (q (w 0x237c0f086e7130a 0x266c288874f080a 0x1d2c09085750c4e 0x1dc3a180970502) (w 0x2a42090c14b0276 0x4844118217037e 0x2a042c0850502 0x1c1442981ab08d2)) (q (w 0x7e40fb80dd089a 0x21404b8077042e 0x56c0ab80850482 0x1ba40bc8aaa810b) (w 0x85a04bc74f0eaa 0xa0443989c510d6 0x48603b851e81bb 0x11340d5416382a2)))) (q (q (q (w 0x160c107808e82f3 0x15ac0bc82f882ff 0x58c42987050b2e 0xae0fd802a82f3) (w 0x3820d5c56b0b2d 0xa04286872f02f2 0x1ba2070c16310a6 0x1d544ed87510d12)) (q (w 0x1dc3a1874f10a6 0x386070813f02c6 0x5e600582c91511 0x92070c07701c2) (w 0x1d3a0dfc00b0592 0xafc0ae41e182c6 0x8043ad82a3030e 0x113425041e58502))) (q (q (w 0x155c2b5836105f2 0xa8c20981870d3e 0x165c0bf815d03fa 0x259c04280770502) (w 0x3840df81e1108a 0x38603b81630e0a 0x2b0c427831b0349 0x1d5c3e9874d0212)) (q (w 0xa0409b87170b22 0x1d2c581808500ee 0x2c4c0b1c5d101c2 0x1a7a0c3c74900ee) (w 0x158c09641e193f6 0x78418d884f01a6 0x1cbc168874d0b22 0x1d2c581828102c6))))) (q (q (q (q (w 0x38400587010e86 0x61c0f287550ba2 0x38603b80850e92 0x54407081210e9d) (w 0x1d3a070c0e10e9e 0x1c5c0c081410a56 0x143441381370e9a 0x2c0c00580e10142)) (q (w 0x174425340e18e96 0x38403b89fe8243 0x4fc50641638dd2 0x1dc3a180e102c6) (w 0x58e283804e81c3 0xcec114896f0905 0x58c49885bb1446 0x102438341638502))) (q (q (w 0x61e1f583ed074e 0x79629381630a11 0x20ec40885e714f5 0x574101816902fe) (w 0x85c3a1814502fa 0x2143fd813b0296 0x5a607080770502 0x5f641d80bf1021)) (q (w 0x204c17984290741 0x28142a584db02fa 0x1a7c12d8893044e 0x5740bf859703ca) (w 0x53c10b814503fa 0x2143fd81690276 0x5f607080770502 0x14b4283839305b1)))) (q (q (q (w 0x165c0f0887309b6 0x14b41ce888883cb 0x6ac55241f78e86 0x164416e81f70d3e) (w 0xd7c53d41ab83ca 0x27b4040850705e6 0xab429c856d0012 0x21ac40987430356)) (q (w 0x2292040c2030306 0x165c05f881507f2 0x16cc22141ab800a 0x141c0d5808f149e) (w 0x80c0c1886b04b6 0x4ec0b480811076 0x51410b814f0296 0xa0404287fb02fa))) (q (q (w 0xbe2040c0e100ee 0x21cc287856b0256 0x4ec0a2808104ba 0x85c03b817d10d6) (w 0xa0404287fb0296 0x15ac0f0408181c2 0x214040869f154a 0x2060be80770502)) (q (w 0x23e046856b0d2d 0x10fc19d89630565 0xf64047869f0a12 0x51404089310b76) (w 0x1dc1408085029e 0xd5c53d408181c2 0x2a541ec886b02c6 0x1d0c0a289310b76))))))))) (q (q (q (q (q (q (q (q (w 0x4ec0a5814f042e 0x1dc14080850ff6 0x141406e412b81c2 0x12f4269812b0a4e) (w 0x52c04080e3097e 0x163a040c0e100ee 0x1b9c39e87370ba6 0xe8206ec1d911be)) (q (w 0x120c4b180c307aa 0x14bc48e81a50006 0x834113862715de 0x262c19f817f0452) (w 0x25c441280dd03fa 0x53c0a5813b0102 0x2a2c0a287fb042e 0xa0403b808501c2))) (q (q (w 0x2060a7870080ef 0x344179801b0061 0x504397401b87fa 0x21610088dc8063) (w 0x714061c15111bd 0x3760a0872f01a3 0x165a070c2810d3d 0x1f1434f40e38ab2)) (q (w 0x58e1d384328257 0x93a0b4c14f0481 0x1da0bec269040e 0x8044f1417f8b2a) (w 0x14ec19e88d28307 0x6ae0c085c6834b 0xb0431c89cb068d 0x26c0c986170c2a)))) (q (q (q (w 0x60436d868b0612 0x1a3c363893e8327 0x7860c0863d0b3e 0x1ba20f2c0e706a1) (w 0x4fc37541f7948e 0x83c3ab41f983ee 0x8062c2875683fb 0x1d5a101c5830ead)) (q (w 0x15642c6420f8ae6 0x8de3f78756844f 0x84a120c559097d 0x6042cd42138ab2) (w 0xafe1da875684d3 0x1512160c3bd0ead 0x6042a042d18302 0xb760c085ac85b3))) (q (q (w 0x151a179c1810949 0x156423742f58302 0xc662ac84bc8613 0x123219ec5591151) (w 0x156442b433f8302 0xd460c08648868f 0x13ba1abc1810c79 0x60436d43918302)) (q (w 0xe6e0c086d88727 0x1b721d0c1810fcd 0x60410e43b58302 0xef60c08906843b) (w 0x25f21f5c1811221 0x60436f43ed8ab2 0x10262ac895687f3 0x267a214c1810cd9))))) (q (q (q (q (w 0x15644bd44698ab2 0x11ee2ac89de88df 0x1f421e1c5590785 0x6044c444838302) (w 0xfd62ac83f4891b 0x2a52250c5590a61 0x156408e44a58ab2 0x129e0c0877a823b)) (q (w 0x1a0a25ec1811071 0x60402444bf8302 0x10c60c084308093 0xa9a215c1810855) (w 0x15643c942a78ab2 0x14162ac881089df 0x124228fc5590f89 0x156415d44918ab2))) (q (q (w 0x4f60c0813c8577 0xada295c181109d 0x156414542b78ab2 0x14c62fa87568517) (w 0x1d5a29dc1811291 0x15644bb407d80fa 0x15160c0868e8a83 0x1dda2a3c559139d)) (q (w 0x15641e7454b8302 0x158e2ac89c4879f 0x1a5a2b5c55910e5 0x604178456f8ab2) (w 0x2ce0c080b285e3 0x233a04dc1810135 0x156439f45738302 0xb360c082cc8b07)))) (q (q (q (w 0x2692052c5590149 0x6040f345858ab2 0x48e0c0812283cf 0x27a0e6c5590399) (w 0x6040aa409f8302 0x31e2ac80c682ab 0x1d5a2c6c1810d5d 0x156408c40b98172)) (q (w 0xf862ac83e08233 0x1d5a2c7c1810e05 0x6043b143238646 0x164e0c089588b23) (w 0xf02220c1810881 0x156429443c18302 0x3b607687568a53 0x121a264c4c90ead))) (q (q (w 0x60426144878302 0x165e2ac871a8987 0x16a270c18109c1 0x604185405b8302) (w 0x15a62ac85688617 0x35224ec1810939 0x6042c540d58302 0x2262ac80888303)) (q (w 0x1d52095c5590255 0x43ca45598d4a 0x1e52277c4ef0f02 0x43ac458b90ee) (w 0x14bc58c40018e9a 0x1842297c5bf0b7a 0x1dac2cdc3b5096a 0xa722cfc00b0ed2)))))) (q (q (q (q (q (w 0x137c029429d846a 0x16a6226806e8b43 0x16b63aa83070e91 0xf0e1fe83c30f59) (w 0x10743a783ff0b51 0xb0c255874e883b 0x1c5c1ff841d0eb2 0xab4545842c883b)) (q (w 0xf5403484850026 0x4c16443d58956 0x21b404442c98016 0x7c414082170efa) (w 0xb240128a8902a6 0xb2620e83d50956 0x1d3439784230ea5 0x2a2c23980131056))) (q (q (w 0x1c5c1ea82c90836 0x9c33986670016 0xffc22684ab0e9e 0x1dc03442c9883a) (w 0x2a2c0a0842687ab 0x8c3a383d50026 0x76435280288847 0xcf4288822d042e)) (q (w 0x8cc19c89310aea 0xb240bc801300d2 0xffc01187470846 0x1d4c2cd80288593) (w 0x144447f85510316 0xa617c8931067a 0x1194231863b0831 0x5ec2c9857909d6)))) (q (q (q (w 0x7cc53588788673 0x1d643a983390eaa 0xb7219cc4dd046a 0x20b42a982670a22) (w 0x9f412e42dd83e6 0x15840e882050833 0xb7437a84b30632 0x9a426e8339033a)) (q (w 0x8d435c86c70d62 0x15dc3e183570726 0x1c5c1ff80290eb2 0x1d22014c2c9083a) (w 0x7461b08307107a 0x37601480dd0e85 0xb7638b83ff0585 0x14cc07043398592))) (q (q (w 0xbec2ac44238a5a 0x56c10b869f03b2 0x8a4288822d0846 0xbe44988575067a) (w 0xffc19c87590502 0x16543a880dd0e9e 0xa6164841d0052 0x1d4c199818b0135)) (q (w 0xb5417f83171452 0x237c2ca806d06b6 0x504525872f0e92 0xb244628151095e) (w 0x37615687fc80db 0x15ec173869b0695 0xebc27e8191031a 0x1a2c3a883330b36))))) (q (q (q (q (w 0xed445a83930d62 0x207432582ab0cb6 0xc1c3aa422d89f6 0xf7c2ca822c8557) (w 0xb9e16f83ff09ae 0x1d4c17d88d90b59 0x135c1b082ef05ce 0x16b2173c74d07fe)) (q (w 0xbbe1ff842505f6 0x16e427e84930665 0xbfc0ae82ef0ea6 0x16f41cb88a50512) (w 0xb9c15983d70766 0x1d34204851101ba 0x115422f845b06c2 0x135c45a8759089a))) (q (q (w 0xffc1da82c300de 0x31401487470592 0xb9e38b806d0e9e 0x9a06bc46101ad) (w 0x1b43a783ff089a 0xa43a384290ce6 0x7441b9822c85df 0x1444296875309ae)) (q (w 0x1d3414587550812 0xbbc013845508b6 0x10a433980d70eb2 0xb9c380841b064e) (w 0xa43a3806d0e9e 0xb2438b83ff07be 0x574588802c8053 0xf5c29c81351172)))) (q (q (q (w 0x56c113402d8b72 0x16e41eb83ed005a 0x1d2437485850946 0xb2429f83070fd2) (w 0x1c5c22a874d089a 0x155a016c02907fe 0xccc3a181f3143e 0x6f428084fd093e)) (q (w 0x1b6288875305fe 0x22d403688d707d9 0xa41648077076a 0xb43aa82c70812) (w 0x1d34226849b0052 0x4841b0871708aa 0xd5c339402d87fe 0x1ba016c2c9005a))) (q (q (w 0xb601682c907fe 0xe843328a3113b9 0x1d2c16483ff0e9a 0x1b6016874f0052) (w 0x102415b84211459 0xb43a7806d08da 0x240c018406d8052 0xe842f480770e8e)) (q (w 0xb43a782c90e2e 0x28c2016c06d0052 0xb743ac406d8052 0x2bfc06bc2c9005a) (w 0x277406a8700837b 0x199406b874f00da 0xb2401687590742 0x1cbc014874b07fe))))))) (q (q (q (q (q (q (w 0x35c3a7814f037a 0xb602f83a28053 0x2a32036c1490051 0x20341c940d587aa) (w 0xec41840d793ba 0x89e14883f4837b 0x12e4353844d0781 0x1014181422d876a)) (q (w 0xb1e0a68a128523 0xd8c05480ab0b01 0x1eb43a5849d0912 0xb2601183a10ffe) (w 0xb240f383c90799 0x126c3d6874b102e 0x8c1d087ff0cca 0xb263a3857d0ea2))) (q (q (w 0x143416482c70e9d 0x9a2163c7ad024e 0x168c1ff85771392 0xe42164c3930f66) (w 0xd8426b42dd8d26 0xb9e036874f07fe 0xe442bc821b0475 0x5ec31d861f0d26)) (q (w 0x15dc3e1826905d2 0x1b43a783ff08b2 0xe9c00a417b8662 0x1d2441e874b002b) (w 0x15dc16e421b8982 0x165421342dd8b56 0xf241f4839085df 0x18c410d42f98796)))) (q (q (q (w 0x1d2c17c8467103a 0x1ecc4068331107a 0x1bc1c984d705ce 0x45426083ff0b46) (w 0x2c036874f0052 0xb7210dc53f0e92 0x1d6403783930f66 0x13041ff853f0436)) (q (w 0x86e005806d0e9e 0x16540bd80c5084d 0x190c3a684a30ea6 0x135c03787490982) (w 0x1ecc036874f07fe 0x109a062c00b0726 0x135c1bb86e90286 0x1b43a787550052))) (q (q (w 0x135c0e883ff0016 0x2c036874f07fe 0x14143a641438eaa 0x1d2c0ae890f051e) (w 0x89c374883d03fe 0x86c16f837505c2 0x3140a1880d0eb2 0x1d241c984d705ce)) (q (w 0x1d3c01483ff0016 0x4dc01240c580da 0x5ee0a38b168287 0x74600583490e5e) (w 0xa40e8813305dd 0x15d44a8413380da 0x106c26f85291266 0x2a2401282330422))))) (q (q (q (q (w 0x1d4418c813701aa 0x1b43a783ff0266 0xa40118747050e 0x4dc01441338002) (w 0x15c007816083a3 0x5c15a84e70906 0x1d44199875306ba 0x1d24062860f05f6)) (q (w 0xda41ba80430eaa 0x1c04374843106ee 0x135c0148145028e 0x1bc228844f05ce) (w 0x190c3ac83930d16 0x1d34036874f0266 0x3e0e8872f07fe 0x119c1e583c90919))) (q (q (w 0x31425183330592 0xda41ba87550e92 0x4540a386e906ee 0xb9c007842f0052) (w 0x1d3c03784d70662 0x732062c3ff00da 0x2a2423b84090b8a 0xa40a1813700d2)) (q (w 0x3c06280230e8e 0x3c03680dc801f 0x572007c029028a 0xaac3a7406d960e) (w 0x40c37840c58e92 0x40e1a784d681bb 0x20a2099c9e10741 0x2c14175414382d6)))) (q (q (q (w 0x74644d83ce82d7 0x166a0ffc0130e85 0x107c1ac421b8a26 0x1aac31242278766) (w 0x115414f42879132 0x1d54374874d0e2e 0xddc14342ab8e9e 0xb262ca870a850f)) (q (w 0x142203ac0751341 0xb7618d86c30da2 0x15920b0c17502c1 0x22fa0bac4c510de) (w 0x28bc08742df8636 0xecc452410f888e 0x224c10942e78566 0x2a7c508815c85d7))) (q (q (w 0x1bfa177c19d0b4a 0x105403742f9866e 0x39c008864685f7 0xfac0998403006e) (w 0x9a2008c3a701ae 0xde27284c505c6 0x960df80130049 0x2dc2af839f0035)) (q (w 0x42c004815310ea 0xc7c10481810462 0x2134374815d104a 0x7640f881eb0aea) (w 0x8cc3848217154a 0xc642948333001e 0x1a42ca80250502 0x6e24d81790026)))))) (q (q (q (q (q (w 0x942b181950111 0x2de00980690502 0x6c3a78471071d 0xc6429480b70e12) (w 0x1a4140800f0b2a 0x11fc0bc80250026 0x144404b87428037 0x50410b886b094a)) (q (w 0x2a245458885027e 0x11fc0008281004a 0xec435040698036 0x76447f82f50316) (w 0x148410b811d154a 0x137c05b87530666 0x2c18c87510a52 0x8cc0008281004a))) (q (q (w 0x4c00d874d0422 0x6e2ca847f00d2 0x8c00d80770e8d 0xd240e88abc8047) (w 0x11fc0a181090016 0x424177801b01aa 0x5e423f801b01aa 0x352000c0230002)) (q (w 0x5e400080130f5a 0x2e24c822e8003 0xd1a009c1a10e51 0x1014090401b8fee) (w 0x96000849c8047 0x6aa034c0010741 0x41ab40978002 0x3562038120816f)))) (q (q (q (w 0xe0206bc00109ad 0x4475400b8016 0x4081809e81cf 0x4ce25a879c8207) (w 0x152a037c00100dd 0x41f541438002 0x4b6000812c82f3 0x190a0c0c00111c5)) (q (w 0x419f41ab8002 0x7460008350837f 0xe6a104c0010725 0x41da42118002) (w 0x8c600083f8845f 0x12e2119c0010905 0x43ea43038002 0xa4e0008292862f))) (q (q (w 0x12f218fc001094d 0x421543278002 0xa9e00082a6866f 0xc1a161c0010585) (w 0x429d43078002 0xcf600085448673 0x2ca00cc0010031 0x404d40b38002)) (q (w 0xcfe00085728137 0x48a089c0010225 0x404f41238002 0x5560008154813f) (w 0x163a1a5c0010b19 0x41c5434f8002 0xd5e000851a86a3 0x16a1acc00109c1))))) (q (q (q (q (w 0x4185405b8002 0xe0600085348617 0x64a0f0c00103c1 0x42bc41938002) (w 0xa4600082908717 0x8b210dc0010435 0x42cd422d8002 0x31600080c4871f)) (q (w 0x4217dc00105f5 0x19a410840018002 0xe4609383b88023 0xbf2095c2810255) (w 0xc7417642fd8a7e 0x5b60ab816c8727 0x33417680ef14b9 0xc7400182d30386))) (q (q (w 0x136446082ec872f 0xc1cb85d706be 0xa7c3744397863a 0xe521cdc7550e9e) (w 0xe4c020831d095a 0x1c5408987408083 0xecc45288dd0e6e 0xd6c2eb836106f6)) (q (w 0xc1d589190f56 0xe4c08380fd063a 0x721cac3970e86 0xc3a00ec3930f5a) (w 0x245404d864f0a2a 0x1d5424f87470bc2 0x179405483330ea6 0x22c43ac430f8422)))) (q (q (q (w 0x17ac07e80d308d6 0x1041c9810d012e 0xc3c3a583970e86 0xd2400e8179001a) (w 0x1d0c0698035085e 0x4340208395072e 0xe4c083872f0726 0x12fa01ac57d003b)) (q (w 0xc2424f87470fda 0x1d0c00388a5102a 0xb4c3d580d3072e 0x43401a831d003a) (w 0x9c425f40358726 0x127c38b87470eb2 0xe5c01a80418e86 0xe4c08680fd01a6))) (q (q (w 0xd426980ee806b 0x7618e801d06be 0xd600e86290011 0x8ba077c3070f45) (w 0xc0207ec0530d1a 0x7940e884030802 0x199415e8231074e 0x218a083c0690ca6)) (q (w 0x17820b6c1a902da 0x341d68641061a 0x5e419e8327086e 0x6a6034865301b6) (w 0x74614784810a5d 0x620f2c5d90159 0x118400c423188a6 0xb4e5128742851f)))))))) (q (q (q (q (q (q (q (w 0x48a0fac1f50e85 0x91414b412381a6 0x2592122c1d31602 0x1d0a14bc0a907c6) (w 0x6543a1430189d2 0xc2654f8742832b 0x104a187c0590a79 0x1b218ec51f1366)) (q (w 0x1d0a036cab50512 0xbbc3a142898a46 0xe4e059875085df 0x5243a683bf02f1) (w 0x54318857e872b 0x35c332890f05c2 0xf3200ac06900de 0x195c4b08365005a))) (q (q (w 0x1bc06b80ab101a 0xaf40598209045e 0xc9c4848830805b 0x2632170c0690ca6) (w 0x1cb41b382bd12c2 0xc9c3628342857b 0x35a00ac0150002 0x1a8c07e436586e6)) (q (w 0xdce0c5815f071e 0x1d3c24a81bd0029 0x563a580690ca6 0xcda0dec8170189) (w 0xcda1cbc40502aa 0xcdc3a843a1880a 0x1d4c1928754866f 0xc963a487470e2e)))) (q (q (q (w 0xe4a1d5c2c70e91 0xe4e3a58749102e 0x1d3214bc2970685 0xb363a38717059a) (w 0x1d9c30e43af8e9e 0x82e10c80790416 0xbce1b1845d05e5 0x18c3398a0f0686)) (q (w 0x40e08180b702f2 0x1b4c223811f021d 0x47e00e831b08da 0x1224320840b0881) (w 0x48c0bc436385e6 0xb9e44382e68247 0xdc00b43b185fe 0xef4227855d0ab6))) (q (q (w 0xec01c892f0872 0x1a432980b70d72 0xc4200bc2090d16 0x19c18585ef0c6a) (w 0xcac484431195b6 0x340a184f30152 0x122420581b28657 0x6ce1b383070e5a)) (q (w 0xc1e194851505b1 0x1d0a194ca5101f9 0x62c26141d783ae 0xed60a4874e86cf) (w 0x1b4a1bcc37d06f1 0x26dc011437d9012 0xe1446a84f48047 0x4b4069852a8773))))) (q (q (q (q (w 0xf061d087ca877f 0x104a1e4c475088d 0x6e439481a3036e 0x6de1a1802c8347) (w 0x2c2c08182f3052d 0x1d243a38759018a 0x1a432c80b70ce6 0x48415089428207)) (q (w 0xa5e0bd83ae8373 0x1ba2091c4050245 0x143401283690296 0x1d3c09385950e96) (w 0x1c5a150c74908f2 0xa844818b17028e 0xa863a380690bd2 0xefa179c7e501ad))) (q (q (w 0x53c00a43bf8f7e 0x14437440158e9a 0x9a417483a30296 0xedc04e83dd0aea) (w 0xad416582b307ce 0xd6c1ae8009062a 0xd8400e800f10ca 0x940f3844d0662)) (q (w 0x540a7874f102e 0x130409380ab00aa 0x10a435c86730692 0x1d2c03486650e8e) (w 0xbca00ac2a10b2a 0x1d3c40b809f056a 0x5448187170292 0x1d2c03485e90e8e)))) (q (q (q (w 0x562be82a10b2a 0x36438b81230769 0x1d1c3a58179092a 0x27e0a282cc813b) (w 0xc6c0118405077d 0x127c2cc87588543 0xb2e19987530eaa 0xbea166c47712a9)) (q (w 0x52c0878701089a 0x144417f86e9059a 0x1d3c1c7850300ae 0x17940c787510666) (w 0x49c00a82cb0422 0x43e5058753003a 0x81c13c85df0c5d 0x6d4030805d00f2))) (q (q (w 0x45409e8255090e 0xebc3a68495071e 0x25c2f5818f0ea2 0xb2c2d1810f002a) (w 0x22087c753002a 0x26c4160838310be 0x10208ac01d0896 0x15c3748147161e)) (q (w 0x168c1d040418e86 0x1d443a787550082 0x1d0c08787ad0e96 0x14dc2234041802a) (w 0x1122087c477059a 0xbfc2b28867073e 0x86c47b824d0492 0x6d606987510666)))))) (q (q (q (q (q (w 0x9263d681290139 0x1b1c3aa8753036a 0x179410486b1016e 0x6d63ac80150422) (w 0x9561af8a2b1451 0x95458b81470649 0x86c47b818b05fe 0x1043a787530666)) (q (w 0x8442f287550ea2 0x188411d4279802a 0xa44135805b02ee 0x1d2c0c08817087a) (w 0x144c0da82790f5a 0x1d443a787530eb2 0x2dc36386a10eaa 0x16e00a80690bd2))) (q (q (w 0xd2c3d688170fd1 0xe7c12685750dd2 0x220408785bd028e 0x36438b8477051a) (w 0x179405b867301a6 0xd0c037410f8422 0xec2df85e1089a 0xc7c288832d04ce)) (q (w 0x249a0bbc38f097e 0x2b6a0c0c56507ca 0x5c40db83431226 0x177427180fd060e) (w 0x17542f08181040e 0x2a40bb8191031a 0x1ac434580b70d42 0x3410885e50412)))) (q (q (q (w 0x103403740fd82f2 0xec2df81e5089a 0x1444196807904ce 0xe3c1de84bf0a06) (w 0x5e400682110bca 0x884271872282e3 0x15942b0817500f6 0x824358868b049e)) (q (w 0x28605080970bd6 0x91c17884e30651 0x6340508079040e 0x1d2c0b8818b0322) (w 0x714199800f01fa 0x5e400680150ea2 0x16c2d1810f0782 0x1d44020874f0ea6))) (q (q (w 0x1c02020c755002a 0x1fa4028840d028a 0x19cc00681470dd2 0x2dc1d7813d064e) (w 0x12543a687550e9e 0xa7c03340418082 0x17842f8851d0e5a 0x18c3d282e30bb6)) (q (w 0xbfc18d8749018a 0x1d5424a87590792 0x10a403486730cb2 0x1040e280150632) (w 0x16e07280e901a6 0x1eb43a580230379 0x16c05b8673092a 0xc6c58b405b8082))))) (q (q (q (q (w 0x1c5c23b8147088e 0x10402d80d901a6 0xcda02dc0eb0e9a 0x1d3a031c755102e) (w 0x182c056405b80b6 0xdb420580bd0822 0x15dc26f826907a2 0xf7c234810280cf)) (q (w 0x12fc03c826f00ce 0xd043ac818b077a 0x1ae43508319032e 0x1d543a8800d0852) (w 0x10402d801502f2 0xb7c0d9874880cf 0x2862d184fb0e96 0x52c197839d1341))) (q (q (w 0xf7c15e850d0e92 0x1d54033890b0142 0x1a8432c86650ea2 0x10a403481790ce6) (w 0x13ec00a81270632 0x19e217805b0082 0x1eb43a580230755 0x19c05b81790ce6)) (q (w 0x19e3a7804100b6 0x113c20881df0a49 0xa7c3f482f505b2 0x5c18883770c4a) (w 0x19cc14b84df0692 0x1d4400684290d42 0x5e43a7874d064e 0x5e27d81c5002a)))) (q (q (q (w 0x5c054810705c1 0x1d443a787550e9a 0x13ec00a8179001a 0x5e033805b0082) (w 0x1d543a683970f95 0x5c03380150ea2 0xa6c37540178e9e 0x1d0c02dc127092a)) (q (w 0x286208836480cf 0x19044d4830b0bc1 0x1d2c1bc83c50142 0xa6c3a683270656) (w 0x1ba4030805d0f5e 0x19402b81790e92 0xc64034865300ce 0x1d5400a874309f6))) (q (q (w 0x286226839a80cf 0x282c18d8115088e 0x125438b80b70ce6 0x8a056c0d301b2) (w 0x1d2c3a480b70ce6 0x1eb2011c7ad058e 0x10400b874f00ce 0x1d2c0aa8062817b)) (q (w 0x19c011874d017a 0x5402080170e9e 0x1d3c03380ad02f2 0x5e00b87430082) (w 0x62c01086190135 0x740e981d502da 0xccc0f98495162e 0xf8c4d14021802a))))))) (q (q (q (q (q (w 0x35c1e2832d05ca 0xe3c04d823300a6 0x62c0af836106f6 0x2c5c0e981d5071a) (w 0x840bc8059001a 0xccc37482090d16 0x7cc3a980150ea2 0x143404e4021802e)) (q (w 0x36438b87ad028a 0x265c0124041824e 0x7cc3d6874b048a 0x1ba402c8749002a) (w 0xe32010c0170042 0xdcc51240538712 0x7cc00a87511466 0x49c3d689f080b3))) (q (q (w 0x8402c804102f2 0x1d22010c753002e 0x144403288df0306 0x1d443a1818f071e) (w 0x1661248041802a 0x1644243820b02f1 0x843a1804100b2 0x188a010c0170ea6)) (q (w 0x1064b5831b05ce 0x36438b80d302f6 0x14ac18d874880b3 0x1643a5850d005a) (w 0x543a881270632 0x514380841501a6 0xb624a80d90e2e 0x1f2c28682a10725)))) (q (q (q (w 0x1c5c0a2802d0f5a 0x5409380d9092a 0x1d62016c0170042 0x99c2f0841306c6) (w 0x62c1de825100f2 0x17ac006805f03a6 0x16605b80970ce6 0x11342bb82710985)) (q (w 0xd40c587170eb2 0x227c53280f90ff2 0x5e201ac0410636 0x7cc01a874900b2) (w 0xae414e8138806b 0x9c41b381d28083 0x105438081450e2e 0x1d6422985770082))) (q (q (w 0xd1418e404183e6 0xd43a6804103e6 0xc640168021002e 0xd600a80e3002a) (w 0x51438b82c30eb1 0x20b403681270a1a 0x7cc093850d0ff6 0x87c3a44041832e)) (q (w 0x1040df80b306c2 0xd43d687cb102e 0x540f98751005a 0x16a01ac0170042) (w 0xd6a020c7430632 0xa6c1c4874d091e 0x19402b87490dd2 0x1a43ac86530082))))) (q (w 0x1063a183190346 0x5400b80350f5a 0x8c04f40598042 0xb402c81790a1a) (w 0x49c01080350082 0x1d1c3a78017002a 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,284757040223115861970487861270),(5,9335137998015014060238),(7,1777779),(8,347),(9,9335137998015013806219),(10,15503671327),(11,15033909279),(12,68727195140188),(13,76472675612894111827583091),(14,14698537099),(18,6510272592),(19,193520556802136),(20,14563901555),(21,936841640957542535),(24,1843230),(25,38219666114402621207803239570984796295),(27,13873563895874768879689),(30,12175328513094859710491),(31,71636529590043332133920904),(33,1747449987371507729),(35,15717511525130361974661126),(36,106394770212927811797917783),(37,193520556802073),(38,76171182131347187381174413),(39,9334966834837874622622),(41,1085481321462358161),(42,127004197453847),(52,428),(53,990912328102273181),(55,6510313560),(56,76473413460128614833283238),(58,1139543212648259791),(59,16980295867),(62,6936818041063652671602),(64,1843224),(66,132503029800991),(67,1747465378990456861),(68,76473413581726355199197299),(69,132502896582791),(71,16443138203),(74,8892272009660182266008),(75,432),(76,15100141599),(77,58830449360938),(78,117660226674710),(80,1585399025263943824),(82,8670811975195317854323),(83,1540278906819698713),(87,87421510426771),(88,846779544954421395),(90,118208171557017),(91,413),(92,68312389427989571186147442),(95,8560329705973458714759),(96,13577312604388663763017),(97,15100919839),(99,9335038907277064642675),(101,132506654728361),(102,1859799),(103,1080987069696835665),(104,15099879455),(106,1585320400987488281),(107,6510280784),(110,8264825971336050040848),(111,1585335794821423133),(112,9335106446426121814188),(113,15436791923),(115,563003285842837578),(118,102816485163122),(119,9298239945236414136399),(120,76170591763467142023053466),(122,132505983983792),(137,68725986951197),(140,1139513521673158771),(141,15101181983),(142,76473413581726354863652979),(143,626468692572326018811812069534),(144,193520556769360),(145,986341650546810902),(149,76473450475213952392740979),(150,157232243359766),(151,120409074057373),(153,8855491060922825105507),(154,111611974221965),(158,50031738740758),(161,517964540790104090),(176,1324116017894711302),(177,12765664863547799822410),(180,123707474739368),(181,72544183293550672729145510),(185,10671235153),(188,2080587798),(190,11585073224685896048666),(191,16980435131),(195,103371201042077302919839766),(201,1193230080741448620356065272052773300587347978),(202,102815948431406),(207,8892344070006086434985),(210,623994626325274096917018099884),(212,2332742052908194906570832765771805),(213,68725987041368),(216,76473450434699150415782092),(220,106394327545140724812750936),(222,131956429471950),(224,117658415743115),(225,126456387985547),(228,401447),(230,8855504637148823773299),(232,1139543210299138205),(235,11409866798),(237,986406529787338887),(238,8855473062466562695215),(240,37783175028475312430604314),(241,1187936),(243,193520556802135),(244,132503232192687),(250,132503030603822),(251,13825605679),(252,1687599),(254,102816485367922),(255,1302574),(256,134704470073458),(257,139104664068210),(260,420),(263,1099002567986659442),(264,416),(265,98968060182643),(266,76171219020333934464827560),(267,139100771778736),(269,4612203994514123972650),(270,113652751979875015265550420),(274,132503299317935),(275,68010158000122907034509510),(277,139102986379445),(278,9334899279189632622672),(279,424),(280,563013182588461147),(281,517972787932479526),(283,842271545871089778),(286,1085470876437438617),(287,8892389116998886039767),(288,15705333875),(293,1085496717980688557),(297,120410617364555),(298,1035941727306113194),(314,1585335794821431325),(315,114363102224523),(318,12685107368),(323,37783101309056312618123281),(324,1135036314150199342),(325,1139543211574403187),(327,563013182588461085),(329,68727195009084),(330,70730646931632093517660294),(332,4243188036147985244189),(333,8670987648569691291822),(335,1585329197751697425),(338,711630868967972894),(339,9298240003511738368056),(340,8855450582408893153424),(341,12987588814962026578064),(343,8892344074404871397580),(347,1067473522573025395),(349,8670987648570161209459),(351,120410819158130),(352,120410684416114),(353,68725987016733),(356,1008924524232360025),(360,1657386792527724592),(361,132502560841774),(364,1657386792527921232),(365,1035945026109628550),(366,9298240006267967594703),(373,1139531664017473651),(374,120410416431258),(375,129205166882862),(378,1657386792259289136),(380,12987516721079675224094),(381,6510313497),(382,911200039874400410935493402672),(384,12550774830),(385,6510313552),(388,102815948292142),(391,57494222524724273984581885460398465041),(393,130302598029450),(395,63779258556504),(396,15436898419),(400,995415378242396298),(401,139102986346610),(403,53332421484570),(405,57491443557272826046170042417432182807),(409,128658296430691),(411,8486060782939934564440),(412,1008926173499719770),(414,50583642456090),(415,486447589735653418),(417,1837521980254511180),(419,1139540462862499955),(423,1080977170467922012),(424,9298167939323516878878),(425,581900130816564151434351984796),(427,76171181784504590567866398),(428,53332220174353),(437,1693479911312523320),(444,968390482010407057),(445,132505379938511),(446,9335065929974676054216),(447,1139513522210095258),(448,563012082338488349),(453,563013182924087356),(454,1085481873298555055),(455,517973337956999210),(456,981886983817388059),(458,123709688111126),(460,109412029908202684592807978),(461,1585399025263312988),(468,1053962173465280683),(472,76473450407675353091375179),(476,9298244509318107635919),(481,8154433776309922652310),(483,9298140911124588765262),(487,579422134970316159343226077299),(488,1693417239149862968),(489,8634058129426229575815),(496,8080637785666051260531),(502,8117553798412569755763),(503,8302030249097900458191),(504,1058469622188810455),(521,1139543212648005808),(524,102816283967656),(527,123709286916303),(532,3383355),(537,1558296054712647754),(538,12618608887587232473170),(540,1558295504352788506),(541,932356183741882514),(567,842266599142604915),(572,1843406),(573,842269347921617011),(581,14020088509750865256508),(584,916151800253308249208303517746),(585,132506654998697),(586,119859249930267),(587,1932094823784333338),(591,128655343083563),(592,1135039055345377392),(594,1139540460714754163),(596,14020088509751603503133),(611,1080977169931173919),(612,102816485294194),(616,132503701938349),(630,1612416773058781282),(631,76170591758937148277653564),(639,896344759624742151614636867626),(642,76473450407667105478910067),(645,9298240006267967348906),(646,117658348617751),(651,1062978719843836079),(652,916151799441246122774821748752),(654,1837537373954220104),(655,139104395567219),(664,6936818041062914310258),(672,103915862507635),(673,65893947393870761792094364),(675,1139543211977056371),(676,981871589849776175),(679,1085495618804785327),(691,1139543212715114672),(692,1139513521807401075),(693,846779546363838579),(694,129207784136843),(695,134702188085363),(696,132505111486639),(702,1892466),(705,7018293144695921463842028973703194),(708,1085495067438088337),(709,1135030261601239129),(715,116010557792371),(718,76170370064718250629636177),(719,70730646877534465519370282),(720,13208386732862775025702),(723,1008919576832639023),(732,9335151511563212128460),(736,12765664863547799822362),(746,213856219643910),(748,216055242899462),(750,213308745809960),(751,222652312666118),(752,224851335921670),(754,3416427),(755,132505044328583),(756,3514655),(757,3547451),(769,12081045679),(772,986399381686542483),(774,3187043),(779,17531121683048928624328710),(781,2140056527769685803014),(789,1711436585595797564),(790,8670956116774760267930),(793,130307833077937),(797,222656742391880),(805,3187019),(806,12987196947361572855838),(809,3514715),(814,1085496717913841871),(815,9335038901779036364947),(818,3514711),(832,63145794036037720617211347521329856569),(837,3449191),(838,3481959),(846,129205167055014),(852,1053958323832209555),(854,792713258406576209),(856,3449203),(857,8634058125025498710151),(859,120410483581133),(861,13892149319),(862,102816753819802),(864,8634112174271025766570),(865,76171182131347190535807180),(868,123709419675671),(871,123709756661965),(873,1013430876934668495),(885,13825720367),(890,9298240006267967332527),(892,8633918497494601515146),(894,702645111263797276),(898,123159664853081),(903,1080987066072694873),(905,9298122867041077305433),(912,1135030266030686301),(915,76171181775491893016797263),(916,1139543212648317098),(917,1135026963334570077),(930,130304208887976),(941,132506722099345),(943,102815008776326),(944,1013431426891784399),(959,9298240005716868702286),(964,139100771729578),(980,13893189713),(982,1761394),(983,129206509478033),(990,76171182131347190535807123),(996,76171219020335034714685615),(997,933974),(999,1134993977180651567),(1005,118211393175687),(1006,968387732895318154),(1009,3547423),(1012,1585329197751664657),(1017,9298240005718076661856),(1020,1139543212648317130),(1021,12416549017),(1023,3514721),(1024,11812519982),(1026,104576695564619044209549341),(1028,139103322218696),(1030,3449175),(1035,15034138713),(1038,213310893555784),(1042,139100771729562),(1043,120409073901718),(1046,132503769120943),(1047,9298140877039728304144),(1048,12765664862997775466522),(1053,981871590655615111),(1055,13208377720165357969483),(1056,9335065932723656458447),(1059,8855491084563197567006),(1060,1612350795918393382),(1061,8633787858466026315806),(1066,132505715417264),(1068,8892371093803075444872),(1069,1139544862251368629),(1073,1053944579131490442),(1074,127007553347719),(1077,1080963428250927248),(1080,1080950781652107311),(1083,1134990677303369817),(1084,9298244509318241452204),(1085,9298086840441269624910),(1086,118211460325511),(1093,990912328639144093),(1095,114363102060679),(1096,1035945575932018763),(1102,968361341394960518),(1105,72543814286610505391489168),(1110,990912328639144083),(1111,1135039612953878697),(1114,3481963),(1118,11745444009),(1122,123709622509772),(1125,990912328974688403),(1134,9664061471),(1135,11678122015),(1138,124807925784691),(1143,8634067138824709456076),(1144,76170997614356407949959249),(1147,13356005721448725102666),(1150,27506272503542194532073478),(1152,128657693171867),(1153,1288061931101593622),(1154,12765709902292852490266),(1158,1139539913509298381),(1165,102816283861146),(1166,1053939631262097546),(1167,113813010128967),(1168,911196412949700897872745807919),(1170,130307229155533),(1171,1612350795918622790),(1172,132505379922118),(1174,8302021240799134081227),(1181,856725236946700783730016108570),(1187,9298240006267967471818),(1190,37783101318056363772248104),(1197,132506990485703),(1199,76473450488742895968469198),(1206,14020088509202183315548),(1208,139100771664026),(1215,8634058098081557733406),(1221,16174710961),(1226,16174686254),(1228,9298244509318241714383),(1230,102816686669997),(1242,1058472368820052102),(1244,139104597278877),(1245,128107064975561),(1260,114363102470279),(1265,1085497266461343889),(1270,103366643761299),(1274,118208171556999),(1275,11812552750),(1282,1139540460647653546),(1288,102816485294234),(1291,1666400589322141778),(1292,986391685037899933),(1294,1085497817961980074),(1297,1139540462392533173),(1300,126455582638214),(1304,15101247511),(1308,1053962173465280650),(1311,71032730812578761746538634),(1315,13824811025),(1316,104580717454789895864901658),(1324,98416425255046),(1329,16174669994),(1334,76171182131347188388020378),(1341,113260302041135),(1356,9298167934925336166493),(1362,9335151511563211866284),(1367,981868288160776281),(1371,126456253702278),(1374,8634062630277010899082),(1379,806231754809622662),(1380,96768768680071),(1381,127005338452103),(1384,842269349062525062),(1389,2877899250978227568646),(1394,127005405601927),(1395,96768768532615),(1411,15637799081),(1412,1053962173465305226),(1419,13825605663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x30418288fd0679 0x1a84289890508a6 0x860348653016e 0x1b0a011c1c905e9) (w 0xc6c284811f124a 0xb41f880e2805b 0x5418c8017024e 0x21241b88022805b)) (q (w 0x105c20782c5103a 0x9b408b402389be 0x8e406480470bba 0x1764322802306d6) (w 0x28c37480510baa 0x5f40a7870102a2 0x1a2c2f5800d0656 0x17ec35086b90ca6))) (q (q (w 0x2dc0348209012e 0x5243a684950e2e 0x13ec00b87510eaa 0xb400a83490e8e) (w 0x8c24a81788047 0x1b2400b4023805a 0x8e01187ad013a 0x8c016c479002d)) (q (w 0x8c32e84788047 0x15c40614035802e 0x10600b8023070a 0x15c2023c82d0e85) (w 0x78202cc017070a 0x1c5c3ac827108ae 0x1d1c0a4874d092a 0x5418c800b002e)))) (q (q (q (w 0x2e0118041006a 0x5c00587ad1461 0xd43a3874d027a 0x8e0a480168017) (w 0x1eb4431815f0b41 0x1d5438b89030a1a 0x740a787510ea6 0x1a2c03485e9024e)) (q (w 0x5c00580150412 0x5c08d80230e8e 0x1d0c0688016806b 0x1640614035806a) (w 0x5c23c8017006a 0xea40018a28806b 0x58426240039472 0xad430983330466))) (q (q (w 0x28c00185df0f5a 0x15c028800d11be 0x1d443a986e90e02 0x8240bc868b1462) (w 0x53c1c8800b002a 0xd4011801702a2 0x943a54003805a 0x38c1d885028017)) (q (w 0x3ba00ac3330516 0x79c1e384050372 0x8e0f98ae4802f 0x9606b811310ed) (w 0x1ffc01388f101ad 0x94c04d402780d2 0x8243588565073e 0xd65318742805b))))) (q (q (q (q (w 0x1c12020c3690605 0xa941ab40518592 0x1ce439d873309be 0x7c43a140598e7a) (w 0x17e0ce874280b7 0x1d0a031c1670e85 0x7140d3406783de 0x2760cd874280db)) (q (w 0x1d0a04fc1eb0e85 0x7b43a140a382ca 0x2ce0e78742815b 0x1d0a019c1c50065) (w 0x71435440bd917a 0x30e2a787428183 0x1d0a062ca290e85 0x180c3a140c988f6))) (q (q (w 0x39651f874281b3 0x1d0a074c69d0e85 0x2c1c3a140eb95ce 0x3e6564874281df) (w 0x21aa07ec2250e85 0x71414d4103838a 0x43e2988742820f 0x1be203ec07d0e85)) (q (w 0xd4c3a14115838a 0x46e11e8742822f 0x1d0a08fc5170e85 0x1f243a140cb8196) (w 0x4e60e2891c824f 0x1d0a045c08b0e85 0x1c43a1413d9596 0x5560f4874280e3)))) (q (q (q (w 0x1d0a0b0c6c10e85 0x1bd43a141658386 0x5b62b4874282cf 0x1d0a095c1c50255) (w 0xe343a14171943a 0x3860e280e082eb 0x1d0a0bbcad10e85 0x26d43a1417b89a2)) (q (w 0x14e029874282fb 0x1d0a0c0c2550e85 0x5cc00540238046 0x1d40838755019a) (w 0xc39781ff0e9e 0x4fc37481ff148e 0x2e3a980030e5e 0x1d63a78415004d))) (q (q (w 0x118403a80410e91 0x1c5c3a7800b0eb2 0x1c0409f86e9026e 0x1d4c001872f0276) (w 0x10622a82fa8017 0x1c0400580758e9a 0x4dc38b874f0276 0x155a005c0030e5e)) (q (w 0x87419184dd1316 0x1d5431d86b5002a 0x117c22d836106ea 0x127c09087e9089a) (w 0x1d3c0ff84150096 0x4fc37481370e2e 0xc397813b0e02 0x2dc35c86730b46)))))) (q (q (q (q (q (w 0x2c27d82110bca 0x4dc38b874f00ea 0xc397813b0e02 0xbc42c865e8017) (w 0x1d5443284930012 0x7406387e906c2 0x1d2c3a6840701aa 0x10a42ca80410ce6)) (q (w 0x1d3c005857d0052 0x4fc37481370e2e 0xc397813b0e02 0x118417d400b8e8e) (w 0x1c5c0058759002b 0x1cbc09d8701026e 0xd62005c74f0006 0x1d2409d8701082a))) (q (q (w 0x1cbc09f86e90016 0x26e2005c74f0006 0xc018402988fa 0x57c0eb40038016) (w 0xbe0fa80528017 0x1e5a018c31b07c1 0x6c447740418266 0x13ba025c46d0516)) (q (w 0xa029c7210606 0x5f400140758486 0x10fc1758788818f 0x59c063800508de) (w 0xc18c805f0a1e 0x23421f82ea818f 0x33600189710f12 0x35600187ad00ed)))) (q (q (q (w 0x1324083c0bd02b9 0x31c001805f0602 0x17c18d8180818f 0x33428741218006) (w 0x4ce1778002819b 0x1cbc067822d098d 0x85c02d80b300e2 0xa043a781950112)) (q (w 0x15bc55240718006 0x4643c489ed0113 0x1c6001828100e2 0xd7c0e6843f068d) (w 0x242c382d503b6 0x9640858aa5023a 0x2ce001809d032a 0x1c2005c00b0b41))) (q (q (w 0xbfc03540cf818e 0x144c00c8501089a 0x124401684b50f36 0x22d407f812f040a) (w 0xc10486b1045e 0x26c35d892680d7 0x62c117868d096a 0x1e6c289828e825f)) (q (w 0x1ac38b8755025e 0x4be0c587530e9e 0x12d427f883f0135 0x5ce11788b50d1a) (w 0x5cc3cd83810ed1 0x44c1a6809a82e7 0x5cc3b687a30082 0x1d4c3a7806b0e2e))))) (q (q (q (q (w 0xe3a020c12f0316 0x1c5a04dc78d0fe6 0xe2c25482671432 0x2c3cd85130aee) (w 0x2f420c41138006 0x1b1c0898491040a 0x1ac4117868d016e 0x1d4c3a780030412)) (q (w 0x10606380cf0082 0x2af205ec0d913ed 0x284413280c90b2e 0x86c3a040c78006) (w 0x26e04d878e819f 0xa089c20d0005 0x9ec001412f83fa 0x5f6141800282e7))) (q (q (w 0xa0c0c1990005 0x17c00141838342 0x63611b800280bf 0xa086c10d0005) (w 0x3fc001410b8216 0x426084800281ff 0xa082c1050005 0x3ec001418f84b6)) (q (w 0x3ce079800281f7 0xa080c1010005 0x3dc001419184fe 0x65e12e800281ef) (w 0xa0ccc2610005 0x97c001419b84c6 0x6861328002833b 0xa0cac1950005)))) (q (q (q (w 0xa04001409d813a 0x69e12b80028347 0xa0d8c2850005 0x1d7c00141b384b2) (w 0x6de35e8002836b 0xa060c0c10005 0x209c00141b9933a 0x70e4568002837f)) (q (w 0xa0e2c9ed0005 0x11bc00141c994da 0x3260648002839f 0x185a0e9c9710005) (w 0x85c00141d580ea 0x396072800283b7 0xa074c0e90005 0x222c00141df8612))) (q (q (w 0x7962a1800283c3 0xa0f3c27d0005 0xdfc00141e98c12 0x7b63c4800283d7) (w 0xa087c10f0005 0x454001407d80fa 0x7be2b58002822b 0xa08bc1170005)) (q (w 0x246c00141f1940a 0x47e08f800283e7 0xa093c1270005 0x288c00140a5814a) (w 0x7360e6800283fb 0xa103c8cb0005 0x92c00140b18162 0x2e605c80028417))))))) (q (q (q (q (q (q (w 0xa027c04f0005 0x3b400141198232 0x836264800281db 0xa10bc8250005) (w 0x1d430d416582ca 0x59e0b38002843b 0xa10fc2890005 0x5b4001407780ee)) (q (w 0x4ae095800282db 0x64a110ca110005 0x384001407580ea 0x5de0bb800281c3) (w 0xa0bdc17b0005 0x4c001417f82fe 0x1ec19985648007 0x77c083401380f2))) (q (q (w 0x10406a40798442 0x36606c80f880f7 0x64408780ed00fa 0xb0405c410f81fe) (w 0x1c5a05cc177031a 0x1d2c06fc75901be 0x19cc3a7810f0f5a 0x10603d8041016e)) (q (w 0x2f203dc0ad01f1 0x3bc43c40ad841a 0x26540d181e7017b 0x17c020819d02f6) (w 0x1d2c2028434821f 0x77e045815c8327 0x8361998a170eb1 0x8aa112c9950429)))) (q (q (q (w 0x11c07588550786 0x2428282cf132a 0x38c0d9809d0216 0x1040bd81df0082) (w 0x11e04e810b0012 0x5ec023808b0449 0x27408580090082 0xaca023c10f00be)) (q (w 0x3ae1bd85e70d6e 0x57415f8201041d 0x257a045c08b01d6 0x57403385670b66) (w 0x1ec10a40678406 0x83c033804903ea 0x1eb43a58193073e 0x2dc33980ff0366))) (q (q (w 0x2404580690cca 0x11c04e810f0216 0x17c020817b0976 0xd540ba40478e9e) (w 0x55407180f507fa 0x44c0f481c3157a 0x1040bb8a590122 0x11c0d3818f013a)) (q (w 0x3f4109404980be 0x104024800500cf 0x55407c4049808e 0x1240c6812f00fa) (w 0x274023818f034e 0xd402040478082 0x44c08e4041808e 0x1acc4004047834e))))) (q (q (q (q (w 0x1ee09980708093 0x1e2c208840b0351 0x1cac38b862b00de 0x1b1c133872f0322) (w 0x86c2c5407d816e 0x51c2ce408b80a2 0x51404580d700de 0x22c0a586fa81d7)) (q (w 0x1cac037896d053e 0x2dc363867301d6 0x12440c587530136 0x824358819d040a) (w 0x1d4c03e831902ce 0x59c0c5809b0082 0x25b437d407d8632 0x1ec03e40eb905e))) (q (q (w 0x1fec045870e80fb 0x22e0c58235054e 0x3ac3c182870f35 0x76402d875505fa) (w 0x1a843a9808b0546 0x26c0ca80b70d8e 0x22e18c81670316 0x1e0c3cd85130461)) (q (w 0x1d4410d875881eb 0x2e00580f481f3 0x122c10282670335 0x1e1c25084910f46) (w 0x59c3a9874f0016 0x1a3405b86c70632 0x1f410486b1045e 0x35403dc04100f6)))) (q (q (q (w 0x1243d6829480fb 0x3b40ae809f0093 0x17c0ca81650082 0x1f2a07ac07900f6) (w 0x2dc339807b002e 0x1d3c07a804100fa 0x22c02f807080f7 0x1f603d81b30082)) (q (w 0x1eb43a58405066d 0x3d603e80d48117 0x1d3418680210ea1 0x144c3d685010e96) (w 0x62c0bc808b001a 0x1d02010c22f116a 0x10401083510c9a 0x1ec05b867301a6))) (q (q (w 0x17c3a980f500fa 0x13c0f740218eaa 0xc640b3850f0346 0x1c40058754809f) (w 0x13c117868d0ea6 0x8405680410042 0x5f40d881068017 0x1d341cc87488043)) (q (w 0x15b407240418ea2 0x714044819680e3 0x2e005874e80f7 0x1a432988310e99) (w 0xd0c3f4407d8e96 0x1d5456d85e1064e 0xec3a680a90156 0x1f8c3a5807d025a)))))) (q (q (q (q (q (w 0xee05b8673012e 0x1f603880c901c9 0x41a045c77f0b3d 0x87c02f852703e2) (w 0x1f204bc00b02f6 0xe3c3a8407d8632 0x159c4fb85110316 0x26540d180d50ea6)) (q (w 0x41a054c00b012e 0x2f411240ab82fa 0x2c0bd80bd932a 0xd72005c0970152) (w 0x12d404bc99909da 0x4a40a140a986c2 0x50a000c4530002 0x7fc00540e588aa))) (q (q (w 0x81c3b083ee8017 0x3140bb80e30016 0x89c3b0844481eb 0xbb449682d506ba) (w 0x3d600580f501c6 0x17c0bb83bb1579 0x41c09980c6820f 0x31e07a80e30192)) (q (w 0x6e236801b088d 0x83206cc0d902b9 0xe7c00583b30036 0xf3c55e82090d62) (w 0x3d406481cf00be 0xaca00dc0c7000a 0x2e2063c41f13b2 0x4cc25d8079013a)))) (q (q (q (w 0x3b406c40b98036 0x6c05c81950193 0x69c049401b80f2 0x7342dc85bf07b6) (w 0xfec1f986d30562 0x2c241d4880907ee 0x2c09980e3013a 0x210415740938036)) (q (w 0xea205cc3850a8e 0x2e4049817705aa 0x2c00d813301c6 0x11e02382168127) (w 0x5541fe82db033d 0x44c0488a5902ba 0x151c07188c5042e 0x2c0998177008e))) (q (q (w 0x222023c09d032a 0x77a044c2170a82 0x224033819503d6 0x4cc0498047000a) (w 0x21243a84047832a 0xea440082b502be 0x33c39d4067813e 0x19c0ae40898e72)) (q (w 0x8bc346819502e6 0x2002033c133033a 0x1e12048c2a3156e 0x24e3c1878b0436) (w 0x69c0ae809f0121 0x5dc3aa80670226 0x61a033c01b032a 0xb540a7874b0a1a))))) (q (q (q (q (w 0x199403383a9056a 0x2c00d813300d2 0x11c00581330772 0x19c04c808a80cf) (w 0x62c02387550112 0x65405e800b0266 0x1e1a023c133008e 0x88c15140678126)) (q (w 0x1cd2045c5410426 0x1ce439d87330732 0x11e02380788123 0x12604e805f0091) (w 0x1643d6850d0729 0x57404f814f0092 0x35402f819501da 0x6e005801b008e))) (q (q (w 0x1ccc39a8847067d 0x352024c73b0e82 0x65400d80bd008e 0x20143a4401b80be) (w 0x5243a987170eb2 0x6c03c40478e9a 0x2cc15b81cc8037 0x6cc02f846d0b7e)) (q (w 0x1d4c07c87548127 0x226044873c8133 0x6c00580930131 0xdf2049c05f0316) (w 0x17c51c8b0907e6 0x4742c380e3013a 0x6cc0ca800b154a 0x24e049805f0036)))) (q (q (q (w 0x24c0c5805f0131 0x38c05c83b88127 0x24e02f800b0126 0x16fc0e6800f1249) (w 0x2f2007c09908da 0x2c00780e30096 0x6c0d981950316 0x1d4a025c05f0126)) (q (w 0x8bc45a804b0082 0x1060c5805f0126 0x12c2025c3190199 0x5c42a680e3047e) (w 0x27dc21f804b02ce 0xc64005850f023e 0xbac05581968097 0x42c005816d08da))) (q (q (w 0x1d52049c01b0082 0x57c3a887530b42 0xee4117868d03ae 0x6c020804b0016) (w 0xe2c3aa40b38126 0x99c05cc7530eb2 0x7540d680b8817b 0x3405e800f0072)) (q (w 0x34c00581790026 0x10402582090d62 0x24c02c801b0126 0x6c020804b0166) (w 0x312006c041006a 0x13c1c280e310fa 0x3402081610016 0x5b40d1807a801f)))))))) (q (q (q (q (q (q (q (w 0x34007807d0082 0x194c023800a8027 0x34007807d00d2 0x1f400980590026) (w 0x2c5a009c00d001e 0xe403a403585a6 0xcd41d283ad035e 0x24ec425843909fa)) (q (w 0x1ccc39a897f0122 0x4c01a87390e76 0x1a41178653116a 0x104006800f00fa) (w 0xa2006c01b01a6 0x7140cb8111011e 0x59400d800b0042 0x3e10f805f0242))) (q (q (w 0x5940a4883b0529 0x83c10080d88027 0x1b3c0bb80c7057e 0x63c0ca84bb0216) (w 0x2c00d800d001e 0x2c3d680128043 0x3c00d800d0042 0x3c00680ac801f)) (q (w 0x5e40a6850c801f 0x34c3978013962e 0x6c006800f0f5a 0x504005400d8016) (w 0x434004400b801a 0x1464376400d8216 0x28c04f8800801f 0x6540b9801b82ba)))) (q (q (q (w 0x13e2010c19d0016 0xd7426d82f701de 0x682014c06305ae 0x5640b540218042) (w 0x84c03182d710ca 0xd602f800b02ee 0xd400dc1130035 0xd600581950042)) (q (w 0x1a43ff80170e9d 0x5c0a4830e802f 0x22c024805b001e 0x8142ca874b079e) (w 0x5fc010809d0316 0x1ac403486530016 0x6c02f80350412 0x3e0058021032a))) (q (q (w 0x65400780c90319 0x3e03c8021013a 0x5740f380fd0339 0x3c005817f115e) (w 0xd72007c05f032a 0x18c16b84db0186 0x6e06f874e802f 0x2fa010c4cf1001)) (q (w 0x3c03c403589e2 0xe60bf800a801f 0x5e201dc03b0e9d 0xee01d814f0a1a) (w 0x1cd43a084570285 0xd2401c87170076 0xa40bb80f70216 0x90400585950e96))))) (q (q (q (q (w 0xa600780d300be 0xaa201dc0130379 0xbfc22183ed02a2 0x25b4280874f089a) (w 0x5fc3a085130702 0x1cf439d87330e2a 0x2c07f85950076 0x2dc363818b01a6)) (q (w 0x3c014822f116a 0x1654005403b80be 0x104524874a8083 0xa403486530076) (w 0xa602f800f01a6 0x3c085802302ed 0x1d3a011c00b0052 0x1d2c3a6871701ca))) (q (q (w 0x54c26681a48077 0x46c04a81270aaa 0x3dc01c800b132a 0x32c00b815d02ee) (w 0x6cc0ca800b005e 0xa402f8241001e 0x5dc0318034802f 0xbe00580f703a2)) (q (w 0xbc06980130075 0x5c2ca80cb02ba 0x90401481950016 0x4e011800f00be) (w 0x1d2c00980110b05 0x3c069800b0b2a 0x4600b802300be 0xa44ca8021024d)))) (q (q (q (w 0x15f402f80110016 0x3ec00440118016 0x23941af401381ee 0x5e08b81e503ae) (w 0x4c00b81190155 0x3c005813d001a 0x13540eb40218022 0x4c00b80210a16)) (q (w 0x3c005813d001a 0x3400740138022 0x36008800b027a 0x3403884d501d1) (w 0x4e005800f0026 0x3dc07d813d0011 0x144c22b8018802f 0x1d543a987590e9a))) (q (q (w 0x2c00b80390e2e 0x340098011001e 0x265400889f6801b 0x7fc005857d001a) (w 0x1bf422a8aae8017 0x1ea4006c30301ae 0x228c0a581470e9e 0x137c0ee400f80ee)) (q (w 0xd6c1b082d105b2 0x1a84007875502a2 0x2c0d181e9016e 0x340c286ac801f) (w 0x7ec3a7831303b6 0x29ec0a8814b028e 0x141c29681e9001e 0x14443a281bb00da)))))) (q (q (q (q (q (w 0x1c0d1800b094a 0x2412006c2170426 0xac3e7892101b6 0xd841ad82ff026a) (w 0x1cbc27787210606 0x1a432982670e2e 0x21f2007c0b70d42 0x115c2a44011870e)) (q (w 0x5e3e780138c56 0x1b1c00780e30022 0x57438b8267016e 0xb740f98009033a) (w 0x2c18c81830302 0x14a007c213001a 0x9dc00e8361070e 0x6741338191022a))) (q (q (w 0x1c5c00e80168023 0x1b1c1338191022a 0x21c200bc011016e 0x26c3a9805701d6) (w 0x6605b86c70112 0x84c00780170339 0xce2007c00d0016 0x1c5c39082f90532)) (q (w 0x1a43ff874f028e 0xc643de81510296 0x1f3c0098716802f 0x99c05b86c70322) (w 0x1ffc05081248043 0x1c841cd402380d2 0x8e03487ff0046 0x103c20b894d0d01)))) (q (q (q (w 0x12dc18b83d109be 0x9cc2b080870c1a 0x1c5c3e780130aee 0x8c3aa81490102) (w 0x840ce82050106 0x1b1c3588017009a 0x2dc10486a10d72 0x6043de815d02de)) (q (w 0x1e6a009c31909f6 0xb454c84b512da 0x124405b86c700d6 0x5e3a982090d62) (w 0x26c00b829900cd 0x165c0a381510e2e 0x460c58011040a 0x4540608205002d))) (q (q (w 0x6e200bc0070032 0x55c008801702d2 0x4c044813900da 0x62c005800f000e) (w 0x1c9c43d400f801a 0x52c2d3834f004a 0x4600581510e2e 0x29ea009c14714f5)) (q (w 0x3400780130022 0xc640e4400d8016 0x7ba007c00d03a6 0x3c00681d3017a) (w 0x12940dd811c801b 0x460c58198801f 0x84c209800700d9 0x85c0d1851f1316))))) (q (q (q (q (w 0x1e006800b03a6 0x574009c189007d 0x51c2c4838913c6 0x2c4c586eb11ba) (w 0x1cbc00683190416 0x86428e8292802f 0xee410e85e10e9e 0x1fc030805d0dd6)) (q (w 0xccc2bb8561006e 0x1d44397820d0eb2 0x82435c868d0d62 0x2c00b80b7045e) (w 0x7e2003c007001a 0x76c081807310fa 0x5438b400d80ee 0x5440a387010e9e))) (q (q (w 0x1ba400687590296 0x60c08980570012 0x5cc11081b7033a 0x3600580070e5e) (w 0x56c070822910b5 0x540088098802b 0x1c005800d02e6 0x6dc04282a2801b)) (q (w 0x1c005872f02e6 0x256c4944007801a 0xe244dd84f6801b 0x1d2402b86e90eb6) (w 0x564005872f00ca 0xe2400989e28023 0x1d24374875b028e 0x19402b815d1316)))) (q (q (q (w 0x2c00883190416 0x24140f140118e5e 0x1ebc3a6894705fe 0x1d643a486e905ba) (w 0x1a4032865300ae 0x4400380d30632 0xaca008c72f0016 0xcec19083d9001a)) (q (w 0x6cc2df85bb087e 0x1ca429380030ff2 0x51c0f240038632 0x1f72006c1a30a1e) (w 0x4e2b6810b0636 0x5e0d181fd0949 0x144428387a905b1 0xde400684df002e))) (q (q (w 0x1d543a880770026 0xc6448680070006 0x1d2435080570dd2 0x2c3978065016e) (w 0xd6c0fc40038022 0x22c0f889010c66 0x2340c7821305d6 0x3c0f7400d8256)) (q (w 0x2c00681a3002a 0x132a003c003000e 0x71c16882ff123e 0x26428988f70396) (w 0x1a2c05b86a10eaa 0xccc10885e50412 0x363ac87530ea2 0x1c0068389012d))))))) (q (q (q (q (q (w 0x15c03286e90e92 0x1a2c199872f0ea2 0xe00580030412 0x1bac005400782fe) (w 0x48c0a28054801b 0x1a43ff872f0036 0x3e3a785950e96 0x1d3c00780010e99)) (q (w 0x1d2c1a4872f0982 0x2c06887590b2a 0xc00680070e5e 0xe052889c8003) (w 0x73c109815b00d9 0x2b1c08a4007822a 0x40528008801b 0x7452c8114801f))) (q (q (w 0x1400340118016 0x2c09f81f6800f 0x27d400140138002 0x440df40038002) (w 0x4c4022843a8023 0x68c05881d30012 0x42004c0130002 0x4dc155401193ea)) (q (w 0x409f80690ffe 0x400980030022 0xc0c05482c8802b 0x1d3c104868b00de) (w 0x1d4c09b8721002a 0x2d44fa80090022 0xe00080130006 0x1292004c1b50001)))) (q (q (q (w 0x460d181ed0a0e 0x1c8403484970671 0xcc0ac82130022 0x4ec3ed835d05fe) (w 0x165405d82d5027e 0x34c009800b0012 0xc084810101e6 0xf4c0da40098002)) (q (w 0xc08281090012 0xc62001c0130002 0xab415d862d09a6 0x2603b831b01e2) (w 0x144008c0270e9d 0x1dc09b80130982 0x5600080af0006 0x1704325803d01cd))) (q (q (w 0xdbc3838043074e 0xc0c38984070802 0x10ca00bc0690ca6 0x5c3c083a71122) (w 0x1a4008865301ba 0x1c8427d874b0692 0x3c00480af002a 0x4c09f800300ee)) (q (w 0x1e02004c001026e 0x1a4181865302c6 0x1c841af836105fe 0x4c4018801f111e) (w 0x409b8009000a 0xc3a580770026 0x40e0800c800b 0x1c00180050016))))) (q (q (q (w 0x400580050382 0x101c13a40058006 0x1e043c5871f0e0e 0x4ec05b81430ce6) (w 0x34c08480f30e42 0xc03b874b000a 0x50400040038002 0xe3d680018006)) (q (w 0x1d2a002c00101a9 0x7843d6839f014e 0x6ac22687170e9a 0x203420a806f0586) (w 0x3443a740078412 0x1cbc3808759000e 0x1e000800b000a 0x1d2c3ac84070585))) (q (w 0x1c043a7800300ee 0x50400381370e2e 0x1e0a28003800e 0x1d6440b82c30e2d) (w 0x1c00087ad000a 0x1814f0e9e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h27 h55 h59 h60 h61 h80 h91 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1228 96),Z2224,Z3463⟩,⟨(R u65 Z437 65),(R u96 Z1530 96),Z2375,Z3765⟩,⟨Z656,Z1854,(R (R Z2724 u55 55) u61 61),(R (R Z3923 u27 27) u91 91)⟩,⟨(R u82 Z1000 82),Z2043,(R Z2990 u50 50),Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),Z2262,Z3587⟩,⟨Z512,(R u96 (R u80 Z1649 80) 96),(R Z2457 u16 16),Z3826⟩,⟨(R u80 Z701 80),(R Z1900 u97 97),Z2769,Z3952⟩,⟨Z1069,Z2065,(R u60 (R Z3096 u59 59) 60),Z4162⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1444 u91 91) u124 124),Z2320,Z3641⟩,⟨(R Z563 u91 91),Z1765,Z2594,Z3863⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1942 98),(R Z2880 u55 55),Z3980⟩,⟨(R u82 Z1120 82),(R Z2114 u97 97),(R u63 Z3235 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1497 u95 95) u125 125),Z2345,Z3718⟩,⟨Z627,(R u34 Z1800 34),Z2653,Z3886⟩,⟨(R (R Z938 u17 17) u27 27),Z2011,(R (R Z2934 u59 59) u61 61),Z4062⟩,⟨Z1201,Z2174,Z3327,Z1201⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1256 u17 17) u27 27),(R u60 Z2233 60),Z3489⟩,⟨(R u65 Z446 65),(R u96 Z1539 96),(R u63 Z2388 63),Z3786⟩,⟨Z660,Z1866,(R (R Z2747 u119 119) u125 125),Z3931⟩,⟨(R u82 Z1012 82),Z2047,(R (R Z3012 u114 114) u124 124),Z4130⟩⟩,⟨⟨Z159,(R u82 Z1323 82),(R Z2273 u124 124),Z3595⟩,⟨Z525,(R u34 Z1723 34),(R Z2461 u16 16),Z3830⟩,⟨(R u7 Z735 7),(R u34 Z1906 34),Z2782,Z3958⟩,⟨(R Z1074 u81 81),Z2077,Z3197,(R Z1074 u81 81)⟩⟩,⟨⟨Z261,Z1455,(R Z2327 u125 125),Z3654⟩,⟨Z568,Z1777,(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R u96 (R u80 Z819 80) 96),Z1958,Z2897,(R (R Z4038 u27 27) u91 91)⟩,⟨(R u7 Z1135 7),(R u34 Z2122 34),(R u63 (R u60 Z3265 60) 63),(R u7 Z1135 7)⟩⟩,⟨⟨Z353,Z1506,Z2356,Z3735⟩,⟨Z632,(R u34 Z1811 34),Z2657,(R (R Z3901 u27 27) u91 91)⟩,⟨(R (R Z964 u81 81) u91 91),Z2020,(R u123 Z2941 123),Z4108⟩,⟨Z1212,(R Z2193 u59 59),Z3337,Z1212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1280,(R u60 Z2240 60),Z3500⟩,⟨(R u65 Z452 65),Z1546,(R u63 Z2396 63),Z3793⟩,⟨Z666,(R Z1875 u33 33),Z2753,Z3937⟩,⟨Z1043,Z2056,(R u127 (R u123 Z3055 123) 127),Z4137⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1334 82),Z2283,Z3610⟩,⟨Z542,(R u98 Z1739 98),(R (R Z2482 u111 111) u128 128),Z3837⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1916 34),Z2794,Z3965⟩,⟨(R u18 Z1087 18),(R Z2089 u33 33),(R Z3201 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨(R u7 Z302 7),(R Z1471 u61 61),Z2331,Z3675⟩,⟨Z615,Z1782,Z2630,Z3878⟩,⟨(R u96 (R u80 Z823 80) 96),(R u7 Z1971 7),(R (R Z2906 u119 119) u128 128),(R (R Z4044 u27 27) u91 91)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),(R u63 (R u60 Z3270 60) 63),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z379 u16 16),Z1510,Z2362,Z3756⟩,⟨Z646,(R u98 Z1828 98),Z2679,Z3909⟩,⟨(R u18 Z971 18),Z2027,(R u123 Z2954 123),Z4113⟩,⟨(R u96 Z1216 96),(R u123 Z2199 123),Z3385,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),Z2250,Z3546⟩,⟨Z471,(R u63 Z1573 63),(R u63 Z2402 63),Z3805⟩,⟨(R Z693 u16 16),Z1886,Z2761,Z3945⟩,⟨Z1058,Z2061,(R u60 Z3085 60),Z4155⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u60 Z1414 60),(R Z2302 u61 61),Z3633⟩,⟨Z551,Z1752,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3858⟩,⟨(R u80 Z808 80),(R u98 Z1932 98),(R Z2802 u114 114),Z3975⟩,⟨(R u82 Z1107 82),Z2102,(R (R Z3224 u125 125) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1481,Z2341,Z3686⟩,⟨Z621,(R Z1794 u97 97),(R u123 Z2640 123),Z3882⟩,⟨(R u82 Z907 82),(R (R Z2006 u71 71) u111 111),Z2912,(R (R Z4049 u27 27) u91 91)⟩,⟨Z1182,(R u98 Z2160 98),Z3319,Z1182⟩⟩,⟨⟨(R u1 Z420 1),(R Z1526 u32 32),Z2367,Z3761⟩,⟨Z651,(R u98 Z1838 98),(R (R Z2699 u114 114) u124 124),Z3915⟩,⟨(R u18 Z983 18),Z2039,(R u60 Z2968 60),Z4119⟩,⟨(R u96 Z1223 96),(R u123 Z2212 123),Z3445,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1231,Z2228,Z3465⟩,⟨(R u65 Z440 65),Z1533,Z2377,Z3773⟩,⟨Z657,Z1855,(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨(R u82 Z1009 82),Z2044,Z2998,Z4127⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1316 82),Z2267,Z3589⟩,⟨Z513,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2458 u16 16),Z3827⟩,⟨(R u80 Z713 80),(R Z1901 u97 97),Z2773,Z3955⟩,⟨(R Z1070 u81 81),Z2067,Z3177,Z4164⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R Z564 u91 91),Z1766,Z2597,Z3866⟩,⟨(R u80 Z814 80),(R u98 Z1943 98),(R Z2881 u55 55),(R (R Z4017 u27 27) u91 91)⟩,⟨(R u82 Z1121 82),(R Z2115 u97 97),(R u63 Z3236 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1498 u125 125),Z2348,Z3719⟩,⟨Z628,(R u34 Z1801 34),Z2654,Z3895⟩,⟨Z949,Z2013,(R (R Z2935 u59 59) u61 61),Z4103⟩,⟨(R Z1203 u32 32),Z2179,Z3331,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1259 u17 17) u27 27),(R u60 Z2235 60),Z3491⟩,⟨(R u65 Z447 65),(R u96 Z1541 96),(R u63 Z2390 63),Z3787⟩,⟨Z663,Z1867,(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨Z1023,Z2051,(R (R Z3013 u114 114) u124 124),Z4132⟩⟩,⟨⟨Z173,(R u82 Z1325 82),(R Z2274 u124 124),Z3596⟩,⟨Z530,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u80 Z2474 80),Z3831⟩,⟨Z736,(R u34 Z1910 34),Z2783,Z3960⟩,⟨(R Z1075 u81 81),Z2080,(R Z3198 u61 61),(R Z1075 u81 81)⟩⟩,⟨⟨Z262,Z1459,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨Z573,Z1778,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R u96 (R u80 Z820 80) 96),Z1959,Z2898,(R (R Z4039 u27 27) u91 91)⟩,⟨(R u7 Z1141 7),(R u34 Z2134 34),(R u63 Z3266 63),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z354 7),Z1507,Z2357,Z3738⟩,⟨Z634,Z1824,(R u60 Z2664 60),Z3906⟩,⟨(R (R Z965 u81 81) u91 91),Z2021,(R u123 Z2942 123),Z4109⟩,⟨(R u96 Z1213 96),(R Z2195 u59 59),Z3339,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1285 u81 81) u91 91),Z2241,Z3505⟩,⟨Z455,Z1551,(R u63 Z2398 63),Z3799⟩,⟨Z669,(R Z1877 u33 33),Z2755,Z3939⟩,⟨(R Z1044 u17 17),Z2057,(R u127 (R u123 Z3056 123) 127),Z4138⟩⟩,⟨⟨(R Z193 u66 66),Z1337,(R Z2297 u61 61),Z3613⟩,⟨Z543,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3839⟩,⟨(R u80 Z804 80),(R u34 Z1917 34),Z2799,Z3969⟩,⟨(R u18 Z1089 18),Z2091,Z3220,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1472 u61 61),Z2332,Z3680⟩,⟨Z618,Z1789,(R u123 Z2634 123),Z3879⟩,⟨(R u80 Z825 80),(R Z1979 u55 55),(R (R Z2907 u119 119) u128 128),(R (R Z4045 u27 27) u91 91)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2152 98),(R u63 Z3272 63),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z399 80),Z1519,Z2363,Z3758⟩,⟨Z647,(R u98 Z1829 98),Z2680,Z3912⟩,⟨(R u18 Z972 18),Z2028,(R Z2963 u125 125),Z4114⟩,⟨(R u96 Z1217 96),(R u123 Z2204 123),Z3399,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1299 18),Z2253,Z3559⟩,⟨Z472,(R (R Z1574 u27 27) u32 32),Z2435,Z3806⟩,⟨(R Z694 u16 16),Z1892,Z2762,Z3949⟩,⟨Z1063,Z2062,(R u60 (R Z3092 u59 59) 60),Z4157⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1415 u27 27) u32 32),Z2307,Z3635⟩,⟨Z556,Z1754,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3859⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1936 98),(R Z2804 u114 114),Z3976⟩,⟨(R u82 Z1109 82),Z2103,(R (R Z3225 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1490,Z2342,Z3703⟩,⟨Z622,(R Z1795 u97 97),(R Z2643 u119 119),Z3883⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2922,Z4054⟩,⟨Z1185,(R u98 Z2163 98),Z3321,Z1185⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1527 96),Z2369,Z3762⟩,⟨Z652,(R u98 Z1839 98),Z2700,Z3917⟩,⟨(R u18 Z985 18),Z2040,(R u60 Z2969 60),Z4120⟩,⟨(R u96 Z1225 96),(R u123 Z2216 123),Z3451,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R u60 Z2229 60),Z3467⟩,⟨(R u65 Z441 65),Z1535,Z2381,Z3774⟩,⟨Z658,Z1860,Z2733,Z3929⟩,⟨(R u82 Z1010 82),Z2045,Z3001,Z4128⟩⟩,⟨⟨Z141,(R u82 Z1319 82),(R Z2270 u124 124),Z3591⟩,⟨Z516,(R u34 Z1719 34),(R Z2459 u16 16),Z3828⟩,⟨Z722,(R Z1903 u97 97),(R Z2778 u50 50),Z3956⟩,⟨(R Z1071 u81 81),Z2070,Z3195,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1450,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z565,(R Z1768 u33 33),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1948 98),(R Z2883 u55 55),Z4031⟩,⟨Z1129,Z2117,(R u63 Z3246 63),Z1129⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1499 u95 95) u125 125),Z2349,Z3722⟩,⟨Z630,(R u34 Z1802 34),(R u60 Z2655 60),Z3896⟩,⟨Z950,Z2016,(R (R Z2938 u59 59) u61 61),Z4104⟩,⟨(R u96 Z1210 96),Z2185,Z3333,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1267,Z2236,Z3495⟩,⟨(R u65 Z449 65),(R u96 Z1542 96),(R u63 Z2392 63),Z3789⟩,⟨Z664,Z1872,(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨Z1032,Z2053,(R (R Z3015 u114 114) u124 124),Z4135⟩⟩,⟨⟨Z186,(R u82 Z1329 82),(R Z2275 u124 124),Z3601⟩,⟨(R Z536 u27 27),(R u98 Z1735 98),(R u80 Z2476 80),Z3833⟩,⟨(R Z747 u16 16),(R u34 Z1911 34),Z2787,Z3963⟩,⟨(R u18 Z1081 18),Z2083,(R Z3199 u61 61),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1464,Z2329,Z3663⟩,⟨(R Z590 u16 16),Z1779,(R u123 Z2628 123),Z3876⟩,⟨(R u80 Z821 80),(R u7 Z1962 7),Z2901,(R (R Z4040 u27 27) u91 91)⟩,⟨(R u7 Z1146 7),(R u98 Z2145 98),(R u63 Z3267 63),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z356 7),Z1508,Z2358,Z3739⟩,⟨Z639,(R u98 Z1826 98),(R u60 Z2665 60),Z3907⟩,⟨(R (R Z967 u81 81) u91 91),Z2025,(R u123 Z2952 123),Z4110⟩,⟨Z1214,(R Z2196 u59 59),Z3341,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,(R u60 Z2242 60),Z3521⟩,⟨Z459,(R u63 Z1568 63),(R u63 Z2399 63),Z3801⟩,⟨Z671,Z1880,Z2756,Z3940⟩,⟨Z1051,Z2059,(R u127 (R u123 Z3061 123) 127),Z4140⟩⟩,⟨⟨Z194,Z1394,(R Z2299 u61 61),Z3620⟩,⟨Z545,Z1746,Z2499,Z3848⟩,⟨(R u80 Z805 80),(R u34 Z1922 34),(R Z2800 u114 114),Z3971⟩,⟨(R u18 Z1094 18),Z2096,Z3222,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z307 7),(R Z1473 u61 61),Z2333,Z3682⟩,⟨Z619,Z1790,(R u123 Z2635 123),Z3880⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1985,(R (R Z2909 u119 119) u128 128),(R (R Z4046 u27 27) u91 91)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3317,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z402 u71 71),Z1520,Z2364,Z3759⟩,⟨Z648,(R u98 Z1836 98),Z2692,Z3913⟩,⟨(R u18 Z974 18),Z2029,Z2965,Z4115⟩,⟨Z1218,(R u123 Z2206 123),Z3424,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1303 18),Z2254,Z3560⟩,⟨Z489,(R u96 (R u80 Z1644 80) 96),Z2436,Z3813⟩,⟨(R Z695 u16 16),Z1893,Z2767,Z3950⟩,⟨Z1064,Z2063,(R u60 (R Z3093 u59 59) 60),Z4158⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1432 96),Z2309,Z3637⟩,⟨(R Z561 u91 91),Z1763,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860⟩,⟨(R u80 Z810 80),(R u98 Z1937 98),(R Z2805 u114 114),Z3977⟩,⟨(R u82 Z1113 82),Z2109,(R (R Z3226 u125 125) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1495 u95 95) u125 125),Z2343,Z3706⟩,⟨Z624,(R Z1796 u97 97),Z2647,Z3884⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2932,Z4055⟩,⟨Z1192,Z2166,Z3323,Z1192⟩⟩,⟨⟨(R u1 Z424 1),(R u96 Z1528 96),Z2371,Z3763⟩,⟨Z653,Z1850,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u82 Z997 82),Z2041,(R u60 Z2977 60),Z4121⟩,⟨(R u96 Z1226 96),(R Z2218 u111 111),Z3458,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1242,Z2230,Z3488⟩,⟨(R u65 Z443 65),Z1536,(R u63 Z2385 63),Z3784⟩,⟨Z659,Z1861,Z2736,Z3930⟩,⟨(R u82 Z1011 82),Z2046,Z3010,Z4129⟩⟩,⟨⟨Z158,(R u82 Z1322 82),(R Z2272 u124 124),Z3594⟩,⟨Z519,(R u34 Z1720 34),(R Z2460 u16 16),Z3829⟩,⟨Z724,Z1905,Z2781,Z3957⟩,⟨(R Z1072 u81 81),Z2076,Z3196,(R Z1072 u81 81)⟩⟩,⟨⟨Z249,Z1452,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨Z567,(R Z1769 u33 33),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1950 98),(R Z2884 u55 55),(R (R Z4034 u27 27) u91 91)⟩,⟨(R u7 Z1132 7),(R u34 Z2119 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z323 7),Z1500,Z2354,Z3733⟩,⟨Z631,(R u34 Z1810 34),(R u60 Z2656 60),Z3897⟩,⟨Z962,Z2019,(R u123 Z2940 123),Z4105⟩,⟨Z1211,(R Z2191 u59 59),Z3335,Z1211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1268,(R u60 Z2239 60),Z3498⟩,⟨(R u65 Z450 65),Z1545,(R u63 Z2394 63),Z3791⟩,⟨Z665,(R Z1874 u33 33),(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨Z1038,Z2054,(R (R Z3017 u114 114) u124 124),Z4136⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1332 82),Z2276,Z3603⟩,⟨Z539,(R u98 Z1736 98),(R u80 Z2479 80),Z3835⟩,⟨(R u80 Z751 80),(R u34 Z1912 34),Z2793,(R (R Z3964 u27 27) u91 91)⟩,⟨(R u18 Z1083 18),(R Z2086 u33 33),(R Z3200 u61 61),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1470 u61 61),Z2330,Z3670⟩,⟨(R Z591 u16 16),Z1781,(R u123 Z2629 123),Z3877⟩,⟨(R u96 (R u80 Z822 80) 96),(R u7 Z1965 7),Z2904,(R (R Z4041 u27 27) u91 91)⟩,⟨Z1156,(R u98 Z2148 98),(R u63 (R u60 Z3269 60) 63),Z1156⟩⟩,⟨⟨(R u7 Z357 7),Z1509,Z2361,Z3745⟩,⟨Z645,(R u98 Z1827 98),(R Z2670 u50 50),Z3908⟩,⟨Z970,Z2026,(R u123 Z2953 123),Z4111⟩,⟨Z1215,Z2198,Z3384,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),(R u60 Z2243 60),Z3524⟩,⟨Z460,(R u63 Z1569 63),(R u63 Z2401 63),Z3803⟩,⟨(R Z692 u16 16),Z1881,Z2757,(R (R Z3944 u27 27) u91 91)⟩,⟨Z1053,Z2060,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4154⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u60 Z1410 60),(R Z2300 u61 61),Z3632⟩,⟨Z547,Z1751,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3854⟩,⟨(R u96 (R u80 Z806 80) 96),Z1929,(R Z2801 u114 114),Z3972⟩,⟨(R u82 Z1103 82),Z2097,Z3223,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1478,Z2339,Z3684⟩,⟨Z620,Z1791,Z2636,Z3881⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z4047 u27 27) u91 91)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3318,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z406,(R Z1521 u32 32),Z2365,Z3760⟩,⟨Z650,(R u98 Z1837 98),(R (R Z2697 u114 114) u124 124),Z3914⟩,⟨(R u18 Z981 18),Z2031,(R u60 Z2966 60),Z4118⟩,⟨(R u96 Z1222 96),(R u123 Z2210 123),Z3439,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1305 18),Z2258,Z3586⟩,⟨(R Z507 u66 66),(R u96 (R u80 Z1646 80) 96),Z2456,Z3823⟩,⟨(R u80 Z700 80),Z1894,Z2768,Z3951⟩,⟨Z1065,Z2064,(R u60 (R Z3094 u59 59) 60),Z4159⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1437 96),Z2311,Z3639⟩,⟨(R Z562 u91 91),Z1764,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1938 98),Z2859,Z3978⟩,⟨(R u82 Z1115 82),(R Z2112 u97 97),(R (R Z3227 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1496 u95 95) u125 125),Z2344,Z3716⟩,⟨Z625,Z1799,(R u60 Z2652 60),Z3885⟩,⟨Z917,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4056⟩,⟨Z1198,Z2170,Z3325,Z1198⟩⟩,⟨⟨(R u1 Z426 1),(R u96 Z1529 96),Z2374,Z3764⟩,⟨Z654,Z1852,(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨(R u82 Z998 82),Z2042,(R u60 Z2978 60),Z4123⟩,⟨Z1227,Z2223,Z3460,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
