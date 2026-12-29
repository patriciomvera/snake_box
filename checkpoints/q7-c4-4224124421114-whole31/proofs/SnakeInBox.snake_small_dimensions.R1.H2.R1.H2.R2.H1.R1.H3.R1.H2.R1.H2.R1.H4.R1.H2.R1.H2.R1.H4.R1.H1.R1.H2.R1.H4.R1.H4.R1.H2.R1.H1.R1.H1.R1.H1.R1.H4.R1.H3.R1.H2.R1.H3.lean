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
private def s1864909 : Store4 := (node (node (node (node (node (lf 90119) (lf 1515697) (lf 9298226494919463764140) (lf 14362722390)) (node (lf 15944596496403) (lf 14027432139) (lf 3260675) (lf 126458870415456)) (node (lf 417827) (lf 1540279456911376406) (lf 3408231) (lf 417827)) (node (lf 132503030849705) (lf 106993846205060452603936802) (lf 117657945423896) (lf 132503030849705))) (node (node (lf 188423) (lf 1876169) (lf 64329148555347) (lf 1876154)) (node (lf 10330428896601853558792) (lf 53331750412361) (lf 3522845) (lf 133057014022256)) (node (lf 1368103) (lf 5973286937) (lf 3539313) (lf 1368103)) (node (lf 7852236853) (lf 57731273482311) (lf 113260167282716) (lf 7852236853))) (node (node (lf 5033517067) (lf 7047028807) (lf 139104664576213) (lf 16107044931)) (node (lf 120407194820747) (lf 132506252353737) (lf 3178821) (lf 120407194820747)) (node (lf 102816082665643) (lf 120410617757850) (lf 3391869) (lf 102816082665643)) (node (lf 1515577) (lf 62129453998121) (lf 13825720398) (lf 1515577))) (node (node (lf 26939175837705) (lf 120410416455883) (lf 68727329366077) (lf 123159664394326)) (node (lf 10671579287) (lf 8929188018558074372242) (lf 3391835) (lf 10671579287)) (node (lf 15906218155) (lf 139103053717661) (lf 113259361976336) (lf 15906218155)) (node (lf 102816283967642) (lf 129758144315562) (lf 13825064995) (lf 102816283967642)))) (node (node (node (lf 9518817198302440800262) (lf 680003) (lf 1657386792527921200) (lf 1876142)) (node (lf 1237015) (lf 14832771277) (lf 3482023) (lf 138553498501216)) (node (lf 1466531) (lf 14564384919) (lf 3359083) (lf 1466531)) (node (lf 16174686381) (lf 8634112179769926238370) (lf 126454038577176) (lf 16174686381))) (node (node (lf 13355901063) (lf 1026937276964864194) (lf 1666395090623021106) (lf 16241868914)) (node (lf 10330573028832560971784) (lf 62127843434513) (lf 3309861) (lf 10330573028832560971784)) (node (lf 127005338427527) (lf 1008925627771322520) (lf 3506547) (lf 127005338427527)) (node (lf 16443154611) (lf 15638257831) (lf 15369207836) (lf 16443154611))) (node (node (lf 13624500363) (lf 15638012103) (lf 1135041812513980596) (lf 16913031292)) (node (lf 8043492070650799079562) (lf 1728595) (lf 3342667) (lf 8043492070650799079562)) (node (lf 129204361715851) (lf 68725718605853) (lf 3506557) (lf 129204361715851)) (node (lf 3825639449) (lf 1080992018976014504) (lf 1294437) (lf 3825639449))) (node (node (lf 1204243) (lf 120410416439435) (lf 1711436585663037500) (lf 131955757547606)) (node (lf 15100797081) (lf 14564368595) (lf 3318163) (lf 15100797081)) (node (lf 97318524510375) (lf 1843297) (lf 128652524994576) (lf 97318524510375)) (node (lf 1423171020843745308) (lf 68727060930667) (lf 14631067738) (lf 1423171020843745308)))) (node (node (node (lf 1597575) (lf 1728707) (lf 132507057856689) (lf 16241770610)) (node (lf 5838659603) (lf 1504246261309063238) (lf 3490065) (lf 16242221170)) (node (lf 1482915) (lf 53332287348809) (lf 3506539) (lf 1482915)) (node (lf 7717937171) (lf 860261) (lf 138548666662936) (lf 7717937171))) (node (node (lf 22541666230281) (lf 56630687948871) (lf 134706483716275) (lf 14362894422)) (node (lf 1270030489893355530) (lf 62128917192721) (lf 3309867) (lf 1270030489893355530)) (node (lf 11879653543) (lf 1558296054712582170) (lf 3424633) (lf 11879653543)) (node (lf 9002857885867424759956) (lf 15503777959) (lf 133051376877596) (lf 9002857885867424759956))) (node (node (lf 918828891648401546) (lf 14564270217) (lf 1892567) (lf 13825253454)) (node (lf 33537051025429) (lf 50033483997203) (lf 3440975) (lf 33537051025429)) (node (lf 8633859947400709554314) (lf 123709890978005) (lf 85771570872336) (lf 8633859947400709554314)) (node (lf 101716906541208) (lf 1630362445917274154) (lf 16107421808) (lf 101716906541208))) (node (node (lf 10134659219) (lf 8634004080183119200394) (lf 139104597410012) (lf 14630559834)) (node (lf 1286289) (lf 14832836821) (lf 3473761) (lf 1286289)) (node (lf 11745444006) (lf 193520556769360) (lf 85772107743256) (lf 11745444006)) (node (lf 16980091067) (lf 139104396091627) (lf 15704342563) (lf 16980091067)))) (node (node (node (lf 1335443) (lf 1679555) (lf 132506990739632) (lf 13825949774)) (node (lf 963857191877664914) (lf 13960339654) (lf 3522841) (lf 138553901154406)) (node (lf 1482925) (lf 53332287332377) (lf 3441009) (lf 1482925)) (node (lf 837768498751226002) (lf 1908965) (lf 11678220316) (lf 837768498751226002))) (node (node (lf 221195) (lf 118211393151111) (lf 2007157) (lf 1876163)) (node (lf 120409073885339) (lf 132505178595529) (lf 3522871) (lf 120409073885339)) (node (lf 15637815465) (lf 120410684874907) (lf 3539321) (lf 15637815465)) (node (lf 466967) (lf 62129454243913) (lf 1425566) (lf 466967))) (node (node (lf 148439304323078) (lf 58829979639883) (lf 206715971502136) (lf 131955220676686)) (node (lf 10478164998020038606860) (lf 63228026183699) (lf 3424599) (lf 10478164998020038606860)) (node (lf 4094042157) (lf 139103053766861) (lf 11678122000) (lf 4094042157)) (node (lf 102816351084699) (lf 130307900137643) (lf 1425571) (lf 102816351084699))) (node (node (lf 14161207443) (lf 6241755211) (lf 3162371) (lf 131956025983066)) (node (lf 1843345) (lf 9003002018649834406036) (lf 3162467) (lf 1843345)) (node (lf 1369121227708629008) (lf 15101272273) (lf 11678187544) (lf 1369121227708629008)) (node (lf 16980091061) (lf 139104127639725) (lf 1523886) (lf 16980091061))))) (node (node (node (node (lf 155655) (lf 12617973936) (lf 9298240007367613317292) (lf 14631157850)) (node (lf 29139004497941) (lf 14832738507) (lf 3293443) (lf 128657893703776)) (node (lf 811043) (lf 1540278906820018198) (lf 3424615) (lf 811043)) (node (lf 11879702673) (lf 106994141352965631956762658) (lf 119856968712216) (lf 11879702673))) (node (node (lf 581639) (lf 1745101) (lf 64329148424243) (lf 15436562534)) (node (lf 10330573011789929414664) (lf 62127843434569) (lf 3178789) (lf 138554706460786)) (node (lf 10847144904496058220550) (lf 123709622509781) (lf 3359091) (lf 10847144904496058220550)) (node (lf 12416622771) (lf 1612345848116297798) (lf 117658213859356) (lf 12416622771))) (node (node (lf 13624254603) (lf 7047159881) (lf 139104664576181) (lf 16107724912)) (node (lf 120409073901723) (lf 132505178546321) (lf 3293509) (lf 120409073901723)) (node (lf 129205167038635) (lf 1810525) (lf 3416479) (lf 129205167038635)) (node (lf 3825639449) (lf 132506789404873) (lf 14362591318) (lf 3825639449))) (node (node (lf 44531361882121) (lf 129206509478091) (lf 68727329235005) (lf 15369683030)) (node (lf 10671571094) (lf 8929206032956583854226) (lf 3440987) (lf 10671571094)) (node (lf 12685025453) (lf 139103053652125) (lf 117657408552976) (lf 12685025453)) (node (lf 1548349) (lf 1062978719843958954) (lf 13825761358) (lf 1548349)))) (node (node (node (lf 1138823) (lf 811075) (lf 1657386792527724592) (lf 15436464230)) (node (lf 1677910035) (lf 15906513101) (lf 3383707) (lf 15436914790)) (node (lf 1859747) (lf 14430036119) (lf 3391851) (lf 1859747)) (node (lf 16174686377) (lf 8929260084949279064226) (lf 128653061865496) (lf 16174686377))) (node (node (lf 13356032135) (lf 1630279) (lf 16443662563) (lf 16912957564)) (node (lf 1269787) (lf 62127843418129) (lf 3326245) (lf 1269787)) (node (lf 1035920284480454790) (lf 1794139) (lf 3252619) (lf 1035920284480454790)) (node (lf 12685090997) (lf 128108608413863) (lf 126454307012636) (lf 12685090997))) (node (node (lf 15944059559947) (lf 14564335817) (lf 1103514964915290292) (lf 117661569302606)) (node (lf 8043618171440365453450) (lf 50033618231379) (lf 3391821) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 68725987057693) (lf 3539325) (lf 129205167022219)) (node (lf 3825541145) (lf 1925227) (lf 1876126) (lf 3825541145))) (node (node (lf 5570207763) (lf 129206509461643) (lf 1711436585662906428) (lf 133055269191766)) (node (lf 1302673) (lf 14832804051) (lf 3375457) (lf 1302673)) (node (lf 96768768688294) (lf 1585320401323098192) (lf 131951059927056) (lf 96768768688294)) (node (lf 12685107381) (lf 68726792478797) (lf 15033172003) (lf 12685107381)))) (node (node (node (lf 1204363) (lf 1859779) (lf 132507057660081) (lf 16912859260)) (node (lf 5838659591) (lf 114363102478534) (lf 3522833) (lf 16913309820)) (node (lf 1417385) (lf 6510288983) (lf 3285391) (lf 1417385)) (node (lf 11289920812058490978322) (lf 893029) (lf 10604478492) (lf 11289920812058490978322))) (node (node (lf 40133852274697) (lf 47834057990151) (lf 16309313715) (lf 14631329882)) (node (lf 1270064574753816586) (lf 123709085573325) (lf 3391789) (lf 1270064574753816586)) (node (lf 12416524455) (lf 1558295504352788506) (lf 3449251) (lf 12416524455)) (node (lf 466995) (lf 1044962122311188646) (lf 138548935098396) (lf 466995))) (node (node (lf 5301739531) (lf 1663051) (lf 16242229462) (lf 15369617486)) (node (lf 51131384569877) (lf 63228026216531) (lf 3490127) (lf 51131384569877)) (node (lf 8633913990596238000266) (lf 123709890977997) (lf 10604380176) (lf 8633913990596238000266)) (node (lf 103916399648939) (lf 1630361895557480490) (lf 16241639538) (lf 103916399648939))) (node (node (lf 12013707411) (lf 8634058123378647646346) (lf 139104597409980) (lf 15369715802)) (node (lf 1843357) (lf 16443449557) (lf 3490145) (lf 1843357)) (node (lf 1450033) (lf 1585320401323098192) (lf 10604445720) (lf 1450033)) (node (lf 139100906021045) (lf 132507057873101) (lf 15704809578) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 1745091) (lf 132506990543024) (lf 14362820694)) (node (lf 963853893275631750) (lf 13893189830) (lf 3244315) (lf 131957099724906)) (node (lf 1876141) (lf 5973385241) (lf 3457393) (lf 1876141)) (node (lf 1089970077883973778) (lf 1941733) (lf 12483526684) (lf 1089970077883973778))) (node (node (lf 352267) (lf 127007486173319) (lf 8389566579) (lf 15436636262)) (node (lf 102815008776339) (lf 132506252353743) (lf 3244349) (lf 102815008776339)) (node (lf 15637881001) (lf 120960977617098) (lf 3187075) (lf 15637881001)) (node (lf 417831) (lf 7047274569) (lf 1523870) (lf 417831))) (node (node (lf 1187857) (lf 50033081278475) (lf 206715971371064) (lf 133054732320846)) (node (lf 10478164998020038557708) (lf 133605361361107) (lf 3473751) (lf 10478164998020038557708)) (node (lf 90673421238059478307651596) (lf 139103053766813) (lf 12483428368) (lf 90673421238059478307651596)) (node (lf 103366643826858) (lf 129207851638955) (lf 1523747) (lf 103366643826858))) (node (node (lf 12013756563) (lf 6241787981) (lf 3187075) (lf 133055537627226)) (node (lf 1008893188419813520) (lf 1761367) (lf 3309923) (lf 1008893188419813520)) (node (lf 11879702701) (lf 123709823844560) (lf 12483493912) (lf 11879702701)) (node (lf 16980091053) (lf 139104396091597) (lf 1425475) (lf 16980091053))))) (node (node (node (node (lf 286727) (lf 581699) (lf 1974385) (lf 15033811040)) (node (lf 46731190542357) (lf 15906480331) (lf 3326211) (lf 131956428636256)) (node (lf 1368227) (lf 14564384979) (lf 3457383) (lf 1368227)) (node (lf 16174686383) (lf 106994141370980030466244642) (lf 123155503644696) (lf 16174686383))) (node (node (lf 2617434119) (lf 1876173) (lf 1666395641519816754) (lf 15704997994)) (node (lf 10330573028832560988180) (lf 62128917192783) (lf 3195173) (lf 10330573028832560988180)) (node (lf 96218610196615) (lf 123709622509769) (lf 3424627) (lf 96218610196615)) (node (lf 12685058227) (lf 1612345848116297766) (lf 119857237147676) (lf 12685058227))) (node (node (lf 11476885643) (lf 7047028745) (lf 134706483601589) (lf 16241279043)) (node (lf 120409073868947) (lf 8265082710607389065360) (lf 3342661) (lf 120409073868947)) (node (lf 102816082649227) (lf 68725987057755) (lf 3441021) (lf 102816082649227)) (node (lf 3825541145) (lf 132506789404841) (lf 14631026778) (lf 3825541145))) (node (node (lf 44533509398537) (lf 129207314784459) (lf 68726792364093) (lf 126458199326806)) (node (lf 1302685) (lf 7852433491) (lf 3473755) (lf 1302685)) (node (lf 15906250925) (lf 8265136760400524181660) (lf 119856431841296) (lf 15906250925)) (node (lf 68723570810909) (lf 129207784521898) (lf 14362632278) (lf 68723570810909)))) (node (node (node (lf 1204359) (lf 1630403) (lf 1657386792259289136) (lf 15704899690)) (node (lf 1677910023) (lf 15906611405) (lf 3211535) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 972895731106496662) (lf 3441003) (lf 10773348927599370633250)) (node (lf 8855234388183685070992) (lf 8929278099347788546210) (lf 131951596797976) (lf 8855234388183685070992))) (node (node (lf 891803995751907463) (lf 47834058006599) (lf 16443662547) (lf 13826023502)) (node (lf 50029725442067) (lf 62128917192777) (lf 3309863) (lf 50029725442067)) (node (lf 7046832169) (lf 1558296054712647754) (lf 3375481) (lf 7046832169)) (node (lf 16443187381) (lf 15504007335) (lf 128653330300956) (lf 16443187381))) (node (node (lf 24740957921293) (lf 15638077641) (lf 1990887) (lf 119860592590926)) (node (lf 1286173) (lf 63227757764691) (lf 3457357) (lf 1286173)) (node (lf 6862972516324592599178) (lf 68725718556701) (lf 3383707) (lf 6862972516324592599178)) (node (lf 12416622745) (lf 1630362445917470794) (lf 15436333158) (lf 12416622745))) (node (node (lf 1812127763) (lf 129207314768011) (lf 1711436585126035516) (lf 138552827412566)) (node (lf 1843359) (lf 16443416787) (lf 3408225) (lf 1843359)) (node (lf 11812593834) (lf 193520556802136) (lf 133050571571216) (lf 11812593834)) (node (lf 12685107373) (lf 68727060930637) (lf 15033720928) (lf 12685107373)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 132506789224625) (lf 1523779)) (node (lf 118208171532435) (lf 114363102478534) (lf 3473689) (lf 128658296356966)) (node (lf 1482921) (lf 53332287348761) (lf 3375473) (lf 1482921)) (node (lf 133603213615283) (lf 958565) (lf 10469269532) (lf 133603213615283))) (node (node (lf 900812294652559497) (lf 98531217785703672605851654) (lf 16309182643) (lf 15033172035)) (node (lf 102815008792731) (lf 132505178595533) (lf 3211569) (lf 102815008792731)) (node (lf 15637749927) (lf 121510733439131) (lf 3473785) (lf 15637749927)) (node (lf 3825623063) (lf 1908841) (lf 1294371) (lf 3825623063))) (node (node (lf 5301739527) (lf 50033081294923) (lf 7852597337) (lf 126457662455886)) (node (lf 51131384569869) (lf 50033618214931) (lf 3359063) (lf 51131384569869)) (node (lf 3288703019) (lf 139103322218715) (lf 9663963152) (lf 3288703019)) (node (lf 103916399648923) (lf 130307900334283) (lf 16912728188) (lf 103916399648923))) (node (node (lf 10403111059) (lf 8634058124478159274122) (lf 139104597278908) (lf 126458467762266)) (node (lf 1253521) (lf 16443482325) (lf 3514795) (lf 1253521)) (node (lf 62125695672337) (lf 15101305049) (lf 10200834072) (lf 62125695672337)) (node (lf 139100906021037) (lf 132507057873069) (lf 16241680498) (lf 139100906021037)))) (node (node (node (lf 873787397950750854) (lf 1679561) (lf 132506722107568) (lf 14631256154)) (node (lf 963857191877664902) (lf 1712209) (lf 3277083) (lf 133056611369066)) (node (lf 1876149) (lf 53332287234073) (lf 3482023) (lf 1876149)) (node (lf 1482805) (lf 2007269) (lf 10469531676) (lf 1482805))) (node (node (lf 614411) (lf 8486466154191170060422) (lf 8389566549) (lf 15704342595)) (node (lf 120407194820755) (lf 132505178595473) (lf 3350935) (lf 120407194820755)) (node (lf 1400875) (lf 120960977617050) (lf 3219847) (lf 1400875)) (node (lf 319511) (lf 7584161865) (lf 1294403) (lf 319511))) (node (node (lf 3288473613) (lf 58829979607051) (lf 206715166064696) (lf 138552290541646)) (node (lf 14832345243) (lf 133605361377491) (lf 3490135) (lf 14832345243)) (node (lf 11879686315) (lf 139103322218709) (lf 9664225296) (lf 11879686315)) (node (lf 103366643826842) (lf 129758144512202) (lf 1523875) (lf 103366643826842))) (node (node (lf 14161240211) (lf 5436448781) (lf 3195139) (lf 138553095848026)) (node (lf 319523) (lf 1540279456911474758) (lf 3342691) (lf 319523)) (node (lf 132503030849709) (lf 1859683) (lf 13087473688) (lf 132503030849709)) (node (lf 1548473) (lf 139104396091565) (lf 1597614) (lf 1548473))))) (node (node (node (node (lf 548871) (lf 614467) (lf 1657386792527921232) (lf 1425509)) (node (lf 954848893111279762) (lf 13758980237) (lf 3350935) (lf 133055940280416)) (node (lf 1400995) (lf 14564384967) (lf 3506535) (lf 1400995)) (node (lf 11879686289) (lf 133606435250403) (lf 15369175064) (lf 11879686289))) (node (node (lf 11208417415) (lf 1876181) (lf 1666395641519685682) (lf 16107651184)) (node (lf 10330573028832560988168) (lf 53331750412305) (lf 3227941) (lf 10330573028832560988168)) (node (lf 127005338443943) (lf 977398781112287384) (lf 3473779) (lf 127005338443943)) (node (lf 12148170901) (lf 1612345298024710182) (lf 123155772080156) (lf 12148170901))) (node (node (lf 13624369291) (lf 14027399367) (lf 139104664330421) (lf 16241942642)) (node (lf 120409073868939) (lf 8855446076609772716176) (lf 3260743) (lf 120409073868939)) (node (lf 129205167055019) (lf 53332555816989) (lf 3473789) (lf 129205167055019)) (node (lf 466969) (lf 1049465172316979368) (lf 15033679968) (lf 466969))) (node (node (lf 10035389090457605734408) (lf 129207314800843) (lf 1711436585663037532) (lf 128657222615126)) (node (lf 1302681) (lf 7852499029) (lf 3490139) (lf 1302681)) (node (lf 15906349229) (lf 9298167940976408625308) (lf 123154966773776) (lf 15906349229)) (node (lf 68723570745373) (lf 1941613) (lf 14630469667) (lf 68723570745373)))) (node (node (node (lf 1335431) (lf 1663171) (lf 132507057856721) (lf 16107552880)) (node (lf 5838675991) (lf 1695823) (lf 3244303) (lf 15705350250)) (node (lf 1417379) (lf 1777753) (lf 3457387) (lf 1417379)) (node (lf 1466419) (lf 827491) (lf 133051108442136) (lf 1466419))) (node (node (lf 13745036271623) (lf 56630151028807) (lf 16443662515) (lf 14362001475)) (node (lf 50029725442059) (lf 62127843385361) (lf 3162411) (lf 50029725442059)) (node (lf 7046897705) (lf 1558296054712647706) (lf 3408249) (lf 7046897705)) (node (lf 16443220149) (lf 127008828350631) (lf 131951865233436) (lf 16443220149))) (node (node (lf 42333143965709) (lf 15638143177) (lf 1990871) (lf 123159127523406)) (node (lf 15944730714125) (lf 63228026200147) (lf 3359055) (lf 15944730714125)) (node (lf 8633913991695816810658) (lf 68725718491165) (lf 83572547584016) (lf 8633913991695816810658)) (node (lf 12416524441) (lf 1630362445917470762) (lf 15704768618) (lf 12416524441))) (node (node (lf 5570256915) (lf 8043708269824413548682) (lf 139104127525053) (lf 123159932829786)) (node (lf 1286297) (lf 14295916693) (lf 3440993) (lf 1286297)) (node (lf 11812593830) (lf 193520556802128) (lf 138548129792016) (lf 11812593830)) (node (lf 12685107357) (lf 68727060930605) (lf 15436374118) (lf 12685107357)))) (node (node (node (lf 1597579) (lf 1646787) (lf 132506990739664) (lf 1597626)) (node (lf 118208171532423) (lf 13960339658) (lf 3490073) (lf 133056342933606)) (node (lf 1876137) (lf 5973401625) (lf 3408241) (lf 1876137)) (node (lf 133603213598867) (lf 1876195) (lf 10940022812) (lf 133603213598867))) (node (node (lf 1812045835) (lf 127008023109831) (lf 1099011914909499570) (lf 15033983072)) (node (lf 120407194837147) (lf 123709085573321) (lf 3277107) (lf 120407194837147)) (node (lf 11879653513) (lf 121510733373595) (lf 3506553) (lf 11879653513)) (node (lf 466983) (lf 7584161895) (lf 1335454) (lf 466983))) (node (node (lf 148435143573510) (lf 58829979623499) (lf 206715971502168) (lf 128656685744206)) (node (lf 10478164998020038606868) (lf 63227757748243) (lf 3408215) (lf 10478164998020038606868)) (node (lf 4094009387) (lf 139103053766869) (lf 10939924496) (lf 4094009387)) (node (lf 103916399583387) (lf 130307900334251) (lf 1425443) (lf 103916399583387))) (node (node (lf 12013723795) (lf 1679437) (lf 139104060407996) (lf 128657491050586)) (node (lf 1843353) (lf 16443416725) (lf 3539297) (lf 1843353)) (node (lf 62125695639569) (lf 15101305041) (lf 10939990040) (lf 62125695639569)) (node (lf 139100906021021) (lf 139104127639757) (lf 16912769148) (lf 139100906021021)))) (node (node (node (lf 1105927) (lf 1745097) (lf 1990771) (lf 15033909344)) (node (lf 48929945346069) (lf 62127843434573) (lf 3490077) (lf 138554169589866)) (node (lf 1026919682631073954) (lf 6510288921) (lf 3506545) (lf 1026919682631073954)) (node (lf 7852171315) (lf 1892455) (lf 13087506460) (lf 7852171315))) (node (node (lf 5033385995) (lf 1646665) (lf 8389566517) (lf 15705071722)) (node (lf 102815008776331) (lf 132506252353741) (lf 3547567) (lf 102815008776331)) (node (lf 1342096881098178570) (lf 120960977551514) (lf 3375485) (lf 1342096881098178570)) (node (lf 1396146674166186006) (lf 7584161833) (lf 1597598) (lf 1396146674166186006))) (node (node (lf 5435957261) (lf 99739700883462732043010058) (lf 2072701) (lf 119861129461846)) (node (lf 8117414155484147122316) (lf 8043744303020015894674) (lf 3359067) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 139103322218701) (lf 13087408144) (lf 12684992683)) (node (lf 103366643761306) (lf 129758144512170) (lf 1597603) (lf 103366643761306))) (node (node (lf 14161436819) (lf 100344827939109294114947084) (lf 3227907) (lf 15369764960)) (node (lf 352291) (lf 1540279456911474710) (lf 3359079) (lf 352291)) (node (lf 11879702697) (lf 63229100089443) (lf 113259898847256) (lf 11879702697)) (node (lf 1548465) (lf 8855504637150434525356) (lf 13825851470) (lf 1548465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a2352c2a50521 0xa7414b46a78496 0xa6c12382968d53 0x1ab62a684fe8d57) (w 0x1632357c31f0b11 0x1a02358c685063e 0x2ac0ee46af8d5e 0x1ad629985308d67)) (q (w 0x14c435bc5330a31 0x1aee29984ee8d73 0x1afe1b886bd8a62 0xedc22b46c188b6) (w 0x1b16356852c8d87 0x43426184e90951 0x8ac14d46c7842a 0x1b2e11c829a8d93))) (q (q (w 0x1242366c54d0a29 0x51c0b8449189ea 0x1b4614e82988d9f 0x16ba369c0ab03bd) (w 0xdc22d7c679068e 0x65c00e46d58562 0xeac1e346d78212 0x1b3427f43ab8492)) (q (w 0x1ae420444ff880e 0x1b661f483b708ba 0x11ca36dc17d02d9 0x47a36ec15f02c2) (w 0x150c27646df839a 0x179400e46e18a82 0x13d427946e38c62 0x1b9e2a684de8dcb)))) (q (q (q (w 0x17a400e46e989d6 0x1b9c29f45e98c66 0x17dc324801c8dd7 0x17b431b801c8ddb) (w 0x185c2ee801c8bdb 0xd7c1ae82288bbb 0x185e0e786de86bf 0x7236fc2b30451)) (q (w 0xcea377c0bd0182 0x1362378c20f0422 0x153426a46f38a66 0xc0437bc52d0deb) (w 0xd6411446f988b6 0x1bee37a84ea86b3 0x47a37ec5430a81 0x179430081eb02fe))) (q (q (w 0x1bfe0b1861b0cc6 0x7c434985f70c2d 0x179408f470183da 0x4240ed45e58cc6) (w 0xe742394663820e 0x198c30b87038736 0x1a4c2fb811e8c2f 0x7340e786170bef)) (q (w 0x43424384aa8cc7 0x12ae0f881dc890f 0x30c05f80bb0bd1 0x1c1e05f80e28e0b) (w 0x1c2605f80bb0039 0x80a385c14707c1 0x1b841b9470d830a 0x1c3e2a684ce8dc3))))) (q (q (q (q (w 0xb041af471189d6 0x135c2a184e08e27 0x174238ac32f09c3 0x1c4e2e585d50e26) (w 0x134211ec20d0479 0xb4c33a47178a66 0x17f400e47198d2e 0x178c00e471b8bb2)) (q (w 0xdfc2e745e38c5a 0xdfc341471d8ba6 0x1c860a2816c8e3f 0x106c20c824d078d) (w 0x1c960bf816e8e47 0x93e125824f0839 0xa6c1258281058d 0x122428d424b8532))) (q (q (w 0x11c1f0838c8913 0xc4c3004727802e 0x1a241a4866e8e53 0xa2c201472b8b4e) (w 0x88c163472d8736 0x10ec22d472f843e 0x1cce2a685088e63 0x74239ac23b0531)) (q (w 0x149239bc1130232 0x1b3428445258a66 0x148e2a685228e73 0x107420c828b0801) (w 0xc3239dc1170276 0x145239ec20d0422 0x1af41b9473f8a46 0x1d0e296845c8e83)))) (q (q (q (w 0x1ce6205873907a1 0x7723a2c39b0801 0x14ba3a3c1a30356 0x5040b647498dfa) (w 0x1d3612986c88e97 0x7740f0815f02a1 0x1d4629d84788e9f 0x1d4e08680090946)) (q (w 0x14b23aac31f08b5 0x16123abc4250a46 0x17523acc0e7038e 0x11e4004475b8876) (w 0x91c11e447988f6 0x2c009809a88f7 0x7b40ae82028ebb 0x5c40bd81528ebf))) (q (q (w 0x14241e7476182de 0x1bf428b448b8916 0x1d8e0c2841c8a13 0x109a3b2c0290531) (w 0x11ec14b47678876 0x5740a9447b8536 0x41408381708ed3 0x30c19e47618ec2)) (q (w 0x1db60e387548ed7 0x1db23b7c09501c5 0x38a3a0c31f0e82 0xe5c1c547718112) (w 0x11c1f247738216 0x10ec3434775808a 0x1af422e4777889e 0xf7a3bdc3730ef3)))))) (q (q (q (q (q (w 0x1b34267477d87e2 0x1dfe015816e8d9b 0x76a3c0c14702d9 0x4dc01a478383e2) (w 0x4de183802d04a2 0xd62128c07901c5 0x6a423a430786ae 0x1e16062833c86b3)) (q (w 0x5b2287c51d0a1d 0x5b23c3c15f02c6 0x150c28541318262 0x71c07385808a17) (w 0xd5c16d833a8f13 0x10dc0d281988f17 0x7c423a419988ea 0x1e3e0f884728f1b))) (q (q (w 0x11da3c8c41307fd 0x8441a0479385ea 0xedc3bd4795841e 0xaec1bd477b8562) (w 0x1e661da83b28f2f 0x1d3e0f081070e9d 0x38a3cdc3e908d9 0xfa4205479d804e)) (q (w 0x1e8611b829a8f3f 0x38a3d1c3530451 0x4e41e347a5817a 0x8a220bc4170836) (w 0x1e8a191c323064a 0x11c14b432586a2 0x5260a481708f47 0xa6a15bc2b70dbd)))) (q (q (q (w 0x15dc00e420d841a 0x83c10645778afa 0x243a884c0841b 0xcc017857d842a) (w 0x29405380850102 0x1d4616082288dbf 0xe223d3c1ed03bd 0x13d428f4389872e)) (q (w 0x1eae1aa84748f53 0xcf23d6c4750c25 0x29a3d7c3410506 0xe2a3d8c0310396) (w 0x15f21c5c44f08a2 0x10023d9c25504b6 0x30c0ee4401851a 0x1ede0c584188f6b))) (q (q (w 0xf323dcc71106d5 0x1bec1b847bb87d2 0xb2c2be47bd8602 0xafc3a847bf85aa) (w 0x6a40d781da857f 0xc7c35f845c8ea3 0xcc23e0c3b70d7f 0x4c40b847c3868a)) (q (w 0x1f1612982968263 0x1f1e19786e906d9 0xa423d4c7a909e5 0x1f261b887118e22) (w 0x1f2e30783f10c25 0x1aee26c86bb06d9 0xdb23e6c2a5080d 0xe141d147cf863e))))) (q (q (q (q (w 0x37c2cc44fb89f6 0x119c234834903c6 0x184c0fb85988fa3 0xd143d68345068e) (w 0x131410a47ad8686 0x150c276836c898b 0xd1423387d38a82 0x10e422086130fab)) (q (w 0xd1415287ca8faf 0xc023e5c36d06e2 0x13540dec3a7037a 0x13ac27a854d0a0e) (w 0xdf41f247d989e6 0xa741bd47db82c2 0xe8c362845c8fbb 0x1b16305860f076e))) (q (q (w 0x152227fc4ff0745 0x5841f247df89ea 0x88c220842b0806 0x1f8e0e3845c8fc3) (w 0x1f961db82a509fd 0x1b5a3f3c4f509b9 0xf942fc87e98296 0x7823f5c5fd086e)) (q (w 0x10cc1eb85f90e12 0x1ca43eb85b90fd6 0x1c261f385fd0bb2 0x18143ebc0ed0b71) (w 0x180c22787090fd7 0x3a607485b88e13 0x1fbe18b87ed8af2 0xd04377c6ef0b71)))) (q (q (q (w 0x1c262fe85d90e12 0x184c21c83e70fa9 0x1ae420347d58882 0x182c30783b70d86) (w 0x134c3ef87d08d73 0x8c414887750086 0x1ae415d85ff04de 0x1f54302837b053a)) (q (w 0x182c11183e70bfa 0x180c30083d504a6 0xbdc1798439089e 0xaee220861305ea) (w 0x1ca418b87ed0c09 0x113c30082bb05ef 0x134e36b85f88577 0x7c42fc46b98bfa))) (q (q (w 0x26a3efc4750fa3 0x1dd42dc80e301ce 0x113c1ea86b90026 0x1c241ea82bb086e) (w 0x12e625f84b88d73 0x1bbe2fe85d90ddd 0x17f417a84d3086d 0x134c377833c89a7)) (q (w 0x1c241ea86b904da 0xdac36487d884db 0x13fa269c297053a 0xa5c14e829b0456) (w 0x8c43f244ff876e 0x181430784ff0bfe 0x1ae614b85fe89ff 0x1b2630187290fa9))))))) (q (q (q (q (q (q (w 0xc5c04781c70df1 0x17fc11880e90af2 0x1f8436486050f2e 0x180430586090576) (w 0xbd41798439089e 0x17e406185b88577 0xc0428e84da85e7 0x1b26179833c89b7)) (q (w 0xdaa15dc2f50576 0x1be620386ef8f52 0x1be414e82a50d71 0xf940b0814d0f5a) (w 0x183c27f83b706fa 0x2c30583e70bb2 0xa414d46b98c0a 0x5340ec85b901c6))) (q (q (w 0x134c1be843707ca 0x1072384c00b0bb2 0x80c075813b058a 0x6540e9811f0316) (w 0x176421983e5029a 0x1e5e1fa800b0c12 0x10dc1be87d90f95 0x17fc11885b90f2e)) (q (w 0xd141fa860b0e12 0x1ca435c83f10c26 0x9b422786010576 0x1ae630186050446) (w 0x1564384c0eb0b71 0x184a3cbc60f0562 0xd0c1a287ad0332 0xedc37c41998bb2)))) (q (q (q (w 0x182c1f3860f0f2e 0x1f0c0f186d28f2f 0x15342a484df08da 0xdb427984eb09ea) (w 0x17e422787290c06 0x6643cb83f10c26 0x1ae412983d507b2 0x341f386050e52)) (q (w 0x113c301826d0576 0x14040de41998fae 0x1f6c20141bd89ae 0x182c1f3860909fe) (w 0xf940ec814c87ab 0x76c2fc414d8866 0x152423644d783c6 0xdac27fc4f309ea))) (q (q (w 0xcec1a18297053a 0x15042a181bc8d73 0x1ae42ff823108da 0x10dc1be83d709ae) (w 0x1ca41ea83f5029a 0xd0c1a886130c0a 0x17641a0833b0f16 0x2c305822307ce)) (q (w 0x9b415d844f0c02 0x1aec180414d8332 0xd0c0738579011e 0x17e42dc80c3067a) (w 0x1b220dec6010e52 0x8c40de860506a2 0x6640a682670bfe 0x1134305844f0c02))))) (q (q (q (q (w 0x1ca415286f8829b 0x3a41934199868a 0xedc0cc860506f6 0xcec14b86030bfe) (w 0xa141f3860b089e 0xfcc307828b051a 0x53411483f70c26 0x3a622686090bfa)) (q (w 0x1f2a0a6c6e906dd 0xbf426a854d09d6 0xdea0ccc5ff0462 0x13020dec28d0516) (w 0xe1410a84f90a76 0x1b0c1d182a3087a 0x14542968507080e 0x135426e854d09ea))) (q (q (w 0x9b611883b705fa 0x101a151c3b70745 0xbf414f84d90d6e 0x9b61db823104da) (w 0xa7e27786f305fd 0x101c15dc50908cd 0x17fc17b826c86a3 0xfdc14582970c26)) (q (w 0x181c2eb85fb050a 0x180430583e70796 0xd143cb426d8c1e 0x100a17bc3f90c26) (w 0x182439482f70fbe 0xe160e387ec85ef 0x14d41c287ef08b9 0xa74203851b0a3a)))) (q (q (q (w 0x180c17b860506f6 0x8a416d82e905d6 0x182430783b704da 0xb241f3841f0bfa) (w 0x113430580e9085a 0x1f12136c44f0c02 0x138c1b5832d053a 0x13642a6853309d6)) (q (w 0x39c2dc42e989aa 0x23c1c2c57905ef 0xd1430082e905fe 0x180430587290332) (w 0x8a416d86030fd6 0x9b41f883f30c26 0x3a4164844d089e 0xcea074c5fd0c12))) (q (q (w 0x13ea0ccc26506a6 0x1efc24183b909d2 0x96c16a80210012 0x135435282fd0602) (w 0x13d42a68507099e 0x8c41b584f309d6 0x1bec1b54021854a 0x852174c30104db)) (q (w 0x1af422b42158986 0xb5416587b287ab 0xa4417e83bb004a 0x133c26a83a3074e) (w 0x13ac27a854d0a0e 0x8c41b582e909e6 0xb2e27a84e6804b 0x1a9216ac0c70681)))))) (q (q (q (q (q (w 0x1b441b543a38f72 0x9ba1ddc54d09d6 0xfce1ef83dd0092 0xfd61a284ef06d9) (w 0xfde30582a30c1d 0x184a260c7170a05 0x130e1a1834508e2 0x181c2eb85fb004a)) (q (w 0x10640c4811e804b 0x78c10144d58f6e 0x14140dc84da89af 0x921fbc3f70d8a) (w 0xfcc15284d986fa 0x136e19585fd0bfe 0xa426ec2c70531 0x1fa40ec80e301d6))) (q (q (w 0x137a273c3df086e 0x78405587c30776 0x8ac14d825307b6 0x139c1be843307ee) (w 0x183c26d85fd0bf2 0x113c30082230e52 0xd142dc80e90c16 0x11ca1ddc7d70c0a)) (q (w 0xeec1fbc6130fa2 0x13641f943bb81d2 0xfce19585fd0bfe 0x136605a81ef03b9) (w 0x14dc22e81b70749 0xf6c26941b78a0e 0x62408f81eb03b6 0x6dc1da84190f6e)))) (q (q (q (w 0x18242ec837d0866 0x17e422787290c02 0x62c09d820289a7 0x74c0ca811f0f6e) (w 0x134c1ef84370286 0x13d430485d90bf2 0xfcc1a2836b09e6 0x1f5c3028729053a)) (q (w 0x182c22786010446 0xeec30480e9082e 0xe8a1ddc0e907ee 0xd0c2ff8231054a) (w 0xd0419e825304ce 0x1804305860f05e6 0x113c3eb86050e52 0x1c421d1c3bb0c06))) (q (q (w 0xd0c2ff836b0462 0xd0419e825304ce 0xe8c20b829d05e6 0x181439483bb0c06) (w 0x182c07486090fae 0x6da1d1c44f0c02 0xdf41b584f309ea 0x98c14b83dd053a)) (q (w 0x17ec26180210bfe 0x18041e586070bae 0x182c30783b704ee 0x180c17987ae8043) (w 0x9430140218042 0x17fc1ee833b06fa 0xa7415a82810512 0x18143948021082e))))) (q (q (q (q (w 0x18241d182290fae 0x182c074841f0bfa 0x1a92010c44f0c02 0xfd430940258462) (w 0x99c11486030882 0x134401285ff04c6 0x182436185310a66 0x9612984390bfa)) (q (w 0x13ac2cc834b06d5 0x133c2dc854d016e 0x9bc118833d0522 0x2de12985fd0bfe) (w 0x14c422b83b509a9 0x99c30183f50a66 0x110417a8613016e 0xa741408229088a))) (q (q (w 0x1ca4012860f082e 0xf7402487d70c0a 0x8421c842b07be 0x3a42fe86090bb2) (w 0x113422786010c16 0x9610987728043 0xb7a05bc10b0711 0xe7422540e98422)) (q (w 0x98e085838c836f 0xb8a0cdc1090335 0x41c0a742b58422 0x54e0838152829f) (w 0x9ba0a8c10702a1 0x844170426f841e 0x4ae082812a85bf 0x1122170c3990755)))) (q (q (q (w 0x83c13942e3873a 0xe261cd83fe84e7 0x9d2138c20f04e1 0xe641e44275841e) (w 0xe761cd8402871b 0x1da21d1c399078d 0x42c1c543ab820e 0x97e103825e8717)) (q (w 0x4fa080c1010325 0x3f4091413f81fe 0x48e102823481fb 0xe020c9c1030705) (w 0xe6c3c842358206 0xe0e38086628703 0x1c9a1ddc5bf0e25 0xc2409b43c78216))) (q (q (w 0xf2610387b2826f 0x221f9c2090f7d 0x121400443f58906 0xffe23e800887ef) (w 0x22201c47f0011 0x128c08640098902 0x1126252810c888b 0x432225c4a70219)) (q (w 0x12cc0ad410d8952 0x11f6266827e82b7 0x56a13fc4cb04fd 0x150c13f415b8a86) (w 0x11f628e847c84ff 0x127a23fc4f5092d 0x12fc249448189ea 0x121625f84988907)))))))) (q (q (q (q (q (q (q (w 0x12ba249c4bf0941 0x14f41ff44978a76 0x112629e844887ff 0x112a201c52b0805) (w 0x144c263444b8a56 0x2628980088933 0x8521fac4e907e9 0x12f41fb421589d2)) (q (w 0x416082801c87ef 0x72088c1110039 0x41c00e410b8216 0x426084801c820f) (w 0x72087c10f0039 0x17bc00e449f8b6e 0x128e2fa801c8943 0x72252c5970039))) (q (q (w 0x155c00e44a78be6 0x3e007811e803b 0x47a00ac015023d 0x177c08f40198032) (w 0x64e1058192823f 0x64a11ac20b0469 0xe3c11a4193871e 0x12a610980b6846b)) (q (w 0xb82131c39704c5 0x84c1c542e1826a 0x42e109810a8717 0xe0208fc639023d) (w 0x16fc24f43818516 0x128631d84a0893f 0x1292251c6470945 0x18fc25344a58b3e)))) (q (q (q (w 0x762af801c894f 0xf1a257c1f10c2d 0x3c08443c7808a 0x1140a844b3802a) (w 0x77402280c8897b 0x4c03e874e897f 0x116c37b82fe8987 0x132e3758330898f)) (q (w 0x13361df83bd0d8d 0x11a2267c3f709f9 0x1c6a268c40b0a12 0x134e00a8019001e) (w 0x11da26ac00d0195 0xb641e444db83e2 0xf2604784c685b3 0x131e20386cd0521))) (q (q (w 0x1b1a26fc2ed08e9 0x23c17f44e7877e 0xf260e383c889d3 0xcfa267c4cf0469) (w 0x10ec30944f38186 0xfbc1f686c689eb 0x6be0d781b689f3 0x1b7a27dc18f03b9)) (q (w 0x6bc23b4503890a 0x182426941af88e2 0xd841b1822888e3 0xd8e227861086c3) (w 0x1062269c3e908cd 0x182a282c41b049a 0x144e3088507889a 0x6d621381b505fd))))) (q (q (q (q (w 0xd8a28dc28504e1 0x1f4c23543638876 0x134e21d84d28a3b 0x3f2295c1a9036d) (w 0x7c40ef40fd895a 0xa7e14f836c895b 0x66a298c34b06d9 0x14ce0f081df034a)) (q (w 0x14ee19f807d05bd 0x88c1a982650332 0xd4e03f84c28333 0xf941ee81430739) (w 0xb06160837a8287 0xdba261c271067d 0xa24353453d8696 0x14ec19d454185e2))) (q (q (w 0x77c03d819a8a77 0x125c09f454383b6 0x23c2bc4497888a 0xde01b857c8a9b) (w 0xcc2167c2cf05b1 0x106a16cc36d0dd2 0x1ea41b74557853a 0xa34142833a8abf)) (q (w 0x16de14482288b2f 0x11ca283c2310a0d 0x7b410145d987fa 0x112622484b48bbf) (w 0x13a225ac3f908e5 0xac41b744e9862a 0x17ce3d4840a8bdf 0xf322fac6bd06d9)))) (q (q (q (w 0x87c1b245fd8f8a 0x18e62fa845c8c2f 0x18ee20387a906e1 0xa6a323c31306e1) (w 0xf541b846638476 0xab615683bd07ab 0xe22352c02f0145 0x1ea420646a78446)) (q (w 0x1ae615886d50d6f 0xbf2362c2d305fd 0xb4c1e446c985a6 0x138418146cd8876) (w 0x1b9c1984303865a 0x1b4603f82de89c3 0x80a369c16508e5 0x3942dc46eb82e6))) (q (q (w 0xd2c27f836c8def 0xac42f986d489ff 0x14761a5851c8df3 0x1c060f186f70b32) (w 0x1b5435ec6bd0ed9 0x3c407785590af2 0x180416681b48e23 0xefc30584f908a2)) (q (w 0x115c361845b03ca 0x148c37e86b508d6 0x13ac27684ef0dea 0x1c442cc834b06da) (w 0x17ec303843b055a 0x6cc21241b58bae 0xab624384fd046a 0x116c1db843b0a25)))))) (q (q (q (q (q (w 0xdb427786b508ba 0x10fc21e84f88e23 0x1461438050887b 0x79c0f283bf0559) (w 0x134c22d84570d86 0x13ac291843b08d6 0x13bc35a84ed0dfa 0x10ec0da8466850f)) (q (w 0xefc0e5845c836b 0x6d41db8512855b 0x3ac2ac82b1081a 0x183c10181730b72) (w 0x13b437e84f10912 0x6d6309860506da 0xab421e83bd0fc5 0x11b42dc80e70af2))) (q (q (w 0x1ad40da81e30e02 0xdb427684ef0dfa 0x183c2eb85fb0c0e 0xe120dac6130c0a) (w 0x18140da843d863e 0xd2c37b8598836b 0x181430981b508af 0x184c388860e836b)) (q (w 0x115c30281b50382 0x15e418f86130c0a 0x4120dac60505ee 0x2da22bc02700f2) (w 0x144e0a3816f0252 0x782361c09701c5 0x30c1a046f7828e 0x77c0d281e08e03)))) (q (q (q (w 0x1c4e1a387c68e23 0x5ba38bc14703bd 0x5ba1d4c3a9082a 0x4ac0b847278762) (w 0xb4c38a474f8262 0x6140b747158d92 0xcfc03e833a8ed3 0x1e2e13982968ee7)) (q (w 0x119c1b983e70aad 0x14bc29b86fd0dca 0x2dc21b845286e7 0x1d0e37a87428aaf) (w 0xa6414d828104e5 0xdb4374832c8f23 0x1e5e0ca81da8dd3 0xf941ef828504dd))) (q (q (w 0x1ece0cb81dc8f5b 0xc2e014830b0135 0x76a3dcc12702d5 0xcf23dfc1df00f6) (w 0x1b843cd47c3860e 0xae414946e18562 0xae60d4819a8527 0x1e923e2c3e70815)) (q (w 0x1dc08447a5812a 0xcfc17585b68f97 0x44c0a945b78682 0x1143b0874f0256) (w 0x51429947d18e9e 0x1dee18f877a8fab 0x5c23ecc18502d9 0x17a23edc107020a))))) (q (q (q (q (w 0x16da3efc097012a 0x91e14d8297048e 0xd922dbc6ef0f3d 0x1bbe23a8473051a) (w 0xb1a3bdc1c70ef5 0xe3c3a947e18512 0x6242ef438f8416 0x140628585008fcb)) (q (w 0x1162285c3a707a6 0x2f412847e98e92 0xb7c175833e84a3 0x1aa420542d585aa) (w 0x1d263a484688fd7 0x1f0a3f6c2eb05bd 0x1e5410f835709be 0xdce1b9845a86af))) (q (q (w 0x137e025804d0ea5 0x1d4e056808101ad 0x1f0e1ef828507c9 0x18ea3f7c2a90819) (w 0x534198463b854a 0xfd4258414d868e 0x3c251413f827e 0x3a251c691002a)) (q (w 0x12ca258c17f02f6 0x5aa3f8c17f02f6 0x47c00a800f020e 0x1fce00a800f020a) (w 0x188400a800f0bb9 0x41c082816a8feb 0x1fce08f87f282d7 0x172a3fbc0c303c1)))) (q (q (q (w 0x1fee00787f981ce 0x1fec390811f02d5 0x5ac3fc801882d7 0xbdc0e781cd0e96) (w 0x5ac07385ba82d7 0x2fc0ef416b8402 0x1fce00c87f2839f 0xad23fcc5cb0e96)) (q (w 0x127a3fdc33505d6 0x642e5800f002a 0xbd40db47fd8b96 0x1e6a3ffc47708e6) (w 0x1162265c2590996 0x1d2422c47578eae 0x107414587448e93 0x4cc0b748018832))) (q (q (w 0x20161a284ca9007 0x532403c0bb01c5 0x116a404c259054e 0x1e1c0ef45f58bea) (w 0x202e03f83408f0f 0xe92406c1ab03b5 0x7d42a143a58d5a 0x204617580e8901f)) (q (w 0x5843c9c793036d 0x5043c346dd8dba 0x20360d1880c8f0f 0x1962171c79305c5) (w 0x16ca3c9c2a70562 0x18722d9c345068e 0x18642ad859b1012 0x2fc06088138c4a))))))) (q (q (q (q (q (q (w 0x2f440948158156 0x1c12409c0ab0176 0x178c25285dd1012 0x2054409801d094e) (w 0x2ec2f648138156 0x103240ac61f017e 0xc7c2b848178abe 0x206e18f85829033)) (q (w 0x107240ec8090c19 0xac43e042bf857e 0x182c302860f103f 0x13aa410c5790ab2) (w 0xd1c2cd448b8916 0x188400c48238c3e 0x140e28184f6904b 0x1062413c4510255))) (q (q (w 0x8040b6482987e2 0xd2c21d83729057 0x3941f8859b0c56 0x4ac391800b02a6) (w 0x189c0b6816f0266 0x11443148623103e 0x188439b81c1089e 0x5ac2bd831f0bf2)) (q (w 0xdce04686de8257 0x189c40f84510c45 0x17e40e0812b030a 0x64a095c16b0af6) (w 0xa420c9c48709fa 0x3b430f482d84b2 0x156a095c12b105f 0x4ae095883181d6)))) (q (q (q (w 0x20aa00ec0eb0039 0x4ac04b801d028a 0x13ac12c84e09067 0xc7c3c8836d0ac2) (w 0x51c2b4816f0056 0x15441a380bf0156 0x5b40618565016a 0x3ac076854f0ace)) (q (w 0x2fc0b5801d0402 0x76095883301c6 0x13861a087af04e1 0x743d7c0bb0edd) (w 0x1e94083401d8256 0x51406187950d86 0x1b0c3b781068f2b 0x1d023d2c12b028a))) (q (q (w 0x190a419c2a70696 0x136c32483e90836 0x13ac39983d107ce 0xd94153834706de) (w 0x8040768637058a 0x86410d821700b6 0x83431682590b3e 0x1e9431f859f8c66)) (q (w 0x1e540a3813d003a 0x207c33c462d8256 0x7042c1866f0cea 0x195440f86588c67) (w 0x7042bf864f0c7f 0x13ac35683a68c87 0x1d041b787130842 0x1a741538347063e))))) (q (q (q (q (w 0x162c33b86830d2a 0x1f22210c6570b5a 0x96415388091032 0xe9e28083a68c93) (w 0x1a04343837f0a15 0xf3a280c2590c92 0x1c8c1bf83e7074e 0x5ac33a86330cf6)) (q (w 0x122e1f3848a874f 0xd1c391837f06da 0x1954321865b063e 0x15fc327850b8b42) (w 0x5ac21083a70a02 0x193c285864c874f 0xdc2210c16b0afe 0x1cac1878501854e))) (q (q (w 0xd0c1648475061a 0xb2c37283310666 0x163c18f845c8597 0x7041bf83a10d0e) (w 0x2024340433382d6 0x14441e983330b56 0x113c12c82cb0a6e 0x122c1b842cb88a2)) (q (w 0xa9c18f872306fe 0x19bc33a86330cf6 0x5ac21082cb0b06 0x1f1a165c451089e) (w 0xc7c117814d059e 0x1a5434e82a7068e 0x16b42c586770d06 0xb2c2f8868d0cae)))) (q (q (q (w 0x1144227801f02d6 0x1e4408e81ad074e 0x484099802b03a2 0x5ac227845102de) (w 0x51c0a2813d003a 0x129a117c12b0f2a 0x3b411781070b3e 0x38405d81d70402)) (q (w 0x4f400e862d0156 0x4ac3ca8147028a 0x15a00ec82b01ca 0x77a02bc403091e) (w 0x2074302422f8186 0x156430185ff0b32 0x1d1c0cd81dc8597 0x1c6c05f844f059f))) (q (q (w 0x1ebc0fe801d0256 0xd8c22d43338256 0xc7c1b684ef0d6a 0x15e42cc86130696) (w 0x39400e816b0382 0x16941a5867c86c7 0x30c36143a18b66 0x741b18604874f)) (q (w 0x1b2c165436381da 0x11cc19883f104a6 0x17d427584390dce 0x208418f834706da) (w 0x5ac0e085790b32 0x181430182cf0156 0x39400e844f08a2 0x3407681fd01d6)))))) (q (q (q (q (q (w 0xe9c09583630666 0x1b3200ec12b0666 0x141c2ff412b862e 0xf6414e829b0f7a) (w 0x208439487b7083a 0x113409d816b0382 0xa439b81d102a2 0x77c03b809b059e)) (q (w 0x804044860103ba 0x5ac3ae87470c0a 0xcce35d86c48597 0x3ac07680e10595) (w 0xfca165c0e3003a 0xe221b1c25b04aa 0x11cc0a383a7851a 0x4940b7442188ea))) (q (q (w 0x123e09481708917 0xaea245c48b0ff9 0x1eb215dc79f0872 0x51c1f24507828e) (w 0x144622685568a17 0x155e12c82a90e71 0x1c2a2cfc08f0f79 0xe8439545b387ce)) (q (w 0x51c22680b68c5b 0x1ecc03e87bf086e 0x16cc2e740b78036 0x18ce22885cc8b67) (w 0xe9e23983a708e9 0x200c0e84643835a 0x195614b85c08c93 0x204233bc29d0552)))) (q (q (q (w 0x10dc2278335866a 0x1ab618f86f88d2b 0x41a35dc12902dd 0x5040a2848b8916) (w 0x1b2e0f5816d0b7e 0x16ce3cf85b30815 0xd92366c02702dd 0xd84144835f060e)) (q (w 0x4643fc428985ea 0xc4c36043618226 0x88c162471b8b86 0x1cae152836e8e53) (w 0x80a39cc3b70811 0xa2423b47a583e2 0x5f42dc428988e6 0x1ebe16985c28f5b))) (q (q (w 0x1eb61fe87ad0a09 0xa223d9c4510b85 0x172c2df87ad03f6 0xfc423947ad87fa) (w 0x32405b81508f6f 0x6540ed81dd008a 0x1143b181509023 0x11cc1f881db03ba)) (q (w 0x68c38685b88ec7 0x170412c85c49033 0xb0c15e83d1060e 0x37427580fb0e66) (w 0xeec3b142bd86d6 0xb0e23a840508be 0xaf21b5c2590661 0x171c18f8763053a))))) (q (q (q (q (w 0x76c0ee813d0586 0xd0c2b985cb0b7e 0xfc42e783e708ea 0xcf215ec1f308e6) (w 0xc5c1e442c38172 0x16fe3d6841a8793 0x148424281cb0151 0x121c01881770812)) (q (w 0x16d406981e703ca 0x3dc2b9837b061e 0x164c1a682af098a 0x172413d85bd01e6) (w 0xd0c14e80f90aa6 0x20c0e480a88397 0x5d40bb8065090e 0x151c24284890812))) (q (q (w 0x13140e584690a96 0x15cc2a9834d055e 0x3cc07b80f90b26 0xa7413d837b061e) (w 0xd0c2e485bd0b6a 0x131401980a880cb 0x5dc10184870382 0xc436341c982e6)) (q (w 0x4bc03241cb8066 0x120c24280670152 0x354069846508c6 0xefc20440658062) (w 0x11942e880650a42 0x124428f840a80cb 0x1314157803300ce 0x3dc2b98065090e)))) (q (q (q (w 0xd3406a81e703ca 0x17242de85b5069e 0x196232830f0ba2 0x5b2097c2d30605) (w 0xc5c2bd427b82f6 0x936126838c8607 0xe3618983170b09 0xe34330831f0b01)) (q (w 0x163c18a86868923 0x5ec0fd82028d8f 0x154c15888168ec7 0x80c2e881730306) (w 0xac429e47ad8e1a 0x3d407785530b26 0x205e09a816e8a7b 0x2543ed41398272))) (q (q (w 0x87413986aa903b 0x20d607685ce9057 0x2d407585071025 0x42c10680e30186) (w 0x201c38381050bda 0x8c43de450781da 0x41410685e2900f 0x77c0a287ca820b)) (q (w 0x84c131483783ba 0xe2e1cb838a84c7 0x115a1c0c1650701 0x1f43fd42118422) (w 0x10e021805088af 0x12ca028c39b0801 0x20943fa44018032 0xf1e1cb83c68967))))))))) (q (q (q (q (q (q (q (q (w 0x4fa1c7c103071d 0x89c1ab413f81fe 0xe4e1c984f886af 0x26604c800d0139) (w 0xf741ef804904dd 0x100608f8400813b 0x1f5205bc197016d 0x69440c41978026)) (q (w 0x144e008851289f3 0xe2229ec0e70a79 0x49439247d582c2 0x1e1c0a28401093e) (w 0x92392c5b903be 0x177a3fac3ad0866 0x10bc29547fb8e6e 0x11c19b82728a57))) (q (q (w 0x209616987129033 0x135241cc2370e9d 0x1cdc10144d58016 0x13ac39985fc9077) (w 0x1974153856e8bfb 0x154415385a0907b 0x1240b08152907f 0x8743a2484187b2)) (q (w 0x21160a9816c9087 0xe5c112839b0139 0xe641cd8418908f 0x197411886988733) (w 0x210e42183a28d33 0x8f2424c6fd0f35 0xc02415c7911056 0x1d0e11883b70e86)))) (q (q (q (w 0xaa42e380f90aa5 0xa1c33d484b854a 0xf3c1568192909b 0x13ac27787330d6a) (w 0x2a403080da909f 0x214e02983f490a3 0x193a16cc34705b1 0xe7242ac5670552)) (q (w 0x1f6a3e1c3df0f86 0x12c442bc0150032 0x21660bd817f023e 0x12c400a80190941) (w 0x1f12250c17f02f6 0x1b1433047c58912 0x2176343885b8cde 0x1e0242fc25907a5))) (q (q (w 0x4d44008861830a 0x1e940f587f30ed2 0x6141cc870d0bbe 0xc7c2fa41358b76) (w 0x1b6e0a086da90c7 0xd142c980b90b89 0x14dc372836d0696 0xc7c3fc845d0e8e)) (q (w 0x1b6c40083b50276 0x5ac2b981c10baa 0x171c0c285bb0f02 0xed41a1863890cb) (w 0x7040d682bd08ea 0x5ac2b9831f0b76 0x61440187f909f2 0x16ec43285c703fa))))) (q (q (q (q (w 0xaf41fe85be857b 0x1c8a15ec18510ca 0x6141cc841b0752 0x14ec18281bc8753) (w 0xf4412c85c50676 0x1d6c22c852d0e66 0xa1411183e70ba6 0xa141d1844d0caa)) (q (w 0x1d14028840f043a 0x1fcc406813d0752 0xe6440083b50276 0xd843c085cf0382) (w 0x4d40c285bb057a 0x9241868452837b 0x115c00d82290786 0xdd41ae88110192))) (q (q (w 0x1d1c23a87ab028a 0x4ec3f981ad101a 0x3cc0fe81850732 0x11d40d686488493) (w 0x92420e83bb060b 0xd843c0840507f6 0x6140b581fd057a 0x16ec0de845f026a)) (q (w 0x136c1dd841a8493 0xaf40de845f0492 0x16ec0c28405026a 0x51403a80c8826b) (w 0x4ec3f9880d0e8e 0x10141dd8355083a 0x614182845f0732 0xc2416083a2837b)))) (q (q (q (w 0x144391424988a2 0x200409d84510492 0x4d404c8399037a 0x6140fe878102d6) (w 0x1b6c2dd82bd01e6 0x4e440040518b76 0x1d403b81e1028e 0x177c0f587fd0f4a)) (q (w 0x4d4028870d030a 0x1b2c38640998b76 0x2640c285bb00a2 0x26618f84fe80a3) (w 0x1fca09ac2a70d7d 0x7720dec1ed03d6 0xfc426d407580ea 0xff417185d88493))) (q (q (w 0xc7c1a585f4857b 0xc1602885b88583 0x116c22c832109cd 0xd3c0f284cc8613) (w 0x119c2348409069a 0x1a4421d869286c3 0x1bb421d84a286eb 0xdd400780150032)) (q (w 0xe8e0bd874a86eb 0x42a1d4c14707bd 0xe5c00780150032 0x103e0bd85de8777) (w 0x15cc2ea812b0ba5 0x55c24b44cd8b8a 0x112c25d81e8892f 0x14fc234836103d3)))))) (q (q (q (q (q (w 0x122420483bf0a46 0x1ab42a944098a4e 0x3c418285d10ae6 0x12ee07985c701de) (w 0x5641f781e70b26 0x7a20acc3050ba2 0x1e7c23381770342 0x94c19841a187d2)) (q (w 0x2ac05c85b30b8a 0x51c3c081df02e6 0x122437e81a10b9e 0x13ac27884ed0dce) (w 0x5640f185b906de 0x154c15885c90b6a 0x164c07985c701e2 0x68618285d10b76))) (q (q (w 0x37c0d380730915 0xcfc021c20f0086 0x5140a084bb02e6 0x171405c81df03ba) (w 0x6841a1834508ca 0x164c07880f30b8e 0x1ce0f185bb0b72 0x174c16e83c90b85)) (q (w 0x143429284270ae6 0x63c12982c907a2 0x77419f833d027a 0x37e2dd80f703be) (w 0x203410181730811 0x10d42e9819b084e 0xc142e8818f03b2 0x119441a80df018a)))) (q (q (q (w 0x5640f2834308c6 0x16f41a485c503c6 0xd2c2e385c90b6a 0x68616485bb00e6) (w 0xf40188191071d 0x19c1e783d1084e 0x145424187330a46 0x5cc33b840b0a42)) (q (w 0x15cc00f83050ba2 0x4f407c855301ee 0x4341908214807b 0x12241b081770392) (w 0x14bc29a84850dfa 0x17440e083090a72 0x7940ac81e3060a 0x118c069834d069e))) (q (q (w 0x17242da85bd08ca 0x3e42a980f70ae6 0x19e039834b0b8e 0x10b416d80870361) (w 0x80c258803d0ba6 0xce40d081db00ce 0x3dc06685b90592 0x37c06380c5093e)) (q (w 0x11941a585c7106a 0x7941a180d508c6 0x17142dd81e302b2 0xf62e580730692) (w 0x5cc20580650fb9 0x19c39982030a2a 0xc142e8813d07a2 0x154c232834303c6))))) (q (q (q (q (w 0x1cc1a585c701f2 0xa0415b827080cf 0x6a40d3837b05f2 0xd0c0b987f100ca) (w 0x19c0ed816d0b96 0x154c01e833b04a6 0x1bc407c83050b72 0x20d406f80c7018a)) (q (w 0x118c232834b0b8e 0x17142dd81e30686 0x6c201ec0730692 0xa6a032c2ef05da) (w 0xe2c0cc40678efe 0x51c38583e5073a 0xf7c3fa817081a7 0x34c13280d5873a))) (q (q (w 0x5ec0bf87fd032a 0xf40a381db02da 0xd2c1a485c70b8a 0xc142dd85b908be) (w 0x174a01ec07303c6 0x5ec06a40d38eb6 0x16e422f826502da 0x117c06940d5860a)) (q (w 0x174442585c081a7 0xc8c22940df860a 0xdec06f82610e6a 0x151c244840b053a) (w 0x80c0b980d308ce 0xf408e8195101a 0x31c24f8337041e 0x77c06a883507d2)))) (q (q (q (w 0x16ec0f181db0f7e 0x1ff206ac3050ba2 0x3542dc827b0262 0xc9c22780d281ab) (w 0x6660ca80d28323 0x16e42dd80b701a5 0x45c39241a18872 0x68406981950ffa)) (q (w 0x16e42dd814103b2 0x10dc22684a88343 0x6840ee833901a6 0x1ccc29f84670872) (w 0x51c41a83e907a2 0x16ec2dc80d5027a 0xf40f183050ba2 0x11c06440d584a6))) (q (q (w 0x119a064c7bf03be 0xdec28785470322 0xa0414183e907a2 0x9cc41a821d0446) (w 0x32409e8145028e 0xc142e885b901aa 0xf403980cd03c6 0x35612985bb01ee)) (q (w 0x64639081730fd5 0x11f20d0c4cd0b85 0xc24155804f04ae 0x154c0e3845b0636) (w 0x16f42da85c90ae6 0x3dc07c83050ba2 0xc1442585d0834f 0xfa438588348393))))))) (q (q (q (q (q (q (w 0x19404341e987ce 0x10e405b84370362 0x145c0ca86fd08ce 0x1c2c20587fd0952) (w 0x80c396817302fe 0x3340f1845f081e 0x7a407b803d00e6 0x16e418285d101aa)) (q (w 0x11ea032c29d0b76 0x114c032820100ce 0x1712032c5b901aa 0x19c24f8773034e) (w 0x1ad40c8840b02e6 0x20d42a385450912 0xe2c069814308ce 0xddc1598065089e))) (q (q (w 0x7940ac845f053a 0x3540f4803d00e6 0x16ec2dc83050ba2 0x682032c0d5052e) (w 0x7720d0c0f708be 0x6840d3c0c51016 0x12240c88663093e 0x114406984670a8e)) (q (w 0xf40f18065089a 0xc142e880d503d2 0x1eca032c5bb0b72 0xedc22d85cd062e) (w 0x5cc10181c10ae6 0x151424486b50816 0x78c23383510a8e 0x3540f480f7007a)))) (q (q (q (w 0x7242dc83050ba2 0x3562dd80650b82 0x71c04783170e85 0xc142e885730b86) (w 0x113c22681a18b9a 0x1942e080d501a6 0x11240bc406581ee 0xa943e6840b025a)) (q (w 0xfa43c085ce81ab 0x16e42a980d50306 0x122403981e502b2 0xf42dd872b09e2) (w 0x1942e383050ba2 0x174a06ac5c90b6a 0xdf43f88425032a 0xf7c3c0820f031e))) (q (q (w 0x51c38581db0f7e 0xf9c1f484610b9e 0x13ac29181e30b72 0x174401e85bb0e56) (w 0x172c03285c7060a 0x564375840a82b3 0x35402d80fb02d6 0xa9439584f10912)) (q (w 0x3340f183050ba2 0x1942e3803d00e6 0x10dc19c806681ab 0x1ff40ca881103ba) (w 0x5bc2898141024a 0x1c8405b849f02da 0x34c2dc85bb0f02 0x33406a85c10872))))) (q (q (q (q (w 0x15ca033c1e300e6 0x1b9435a853d0eda 0x19c23385490a8a 0x171c01e83050ba2) (w 0xac42f9403d80ca 0x60c07d85530a7a 0x17442dc803d02e6 0x171c03980cd060a)) (q (w 0x99c064403d80ca 0xfa42e781470e16 0x3542e0803d07ce 0x16ec0f18073019a) (w 0xf618285d10b72 0x6540b881290049 0x5b4032c49f0fe2 0x16e42dd81db0f7e))) (q (q (w 0x7fc0b64067872e 0x1ce2dc85bb028e 0x77c0b6804700c9 0xe5c03981db0f7e) (w 0x51c38583df041e 0x16e41f383e90b9e 0x19618285d10b76 0x37c3fe819909a1)) (q (w 0x17440b9817b02fe 0x16e4032803d060a 0x50a039c5bb03b6 0x336109820f0432) (w 0x1ca06ac16d0b71 0xa52039c0d503fe 0x940b8872d075e 0x19c0ca826b078e)))) (q (q (q (w 0x1f0c3fe81db03be 0x3340bd817f03fe 0x5b42dd83050b72 0x1ce2dc845f00e6) (w 0x3360b980650975 0xa6414e80d309a1 0x31c24f81710056 0x1efc0ed81df032a)) (q (w 0xc142e883490b8a 0x7fc0b98065007a 0x5fc0bd87fd0b76 0x35406685930b72) (w 0xa64015849e8287 0x1efc0ef87a302e2 0x17320acc5b90b76 0xa740ac41798e3a))) (q (q (w 0x1e6c2a384890816 0x3540b981ff0286 0x19401e83050ba2 0x4fa06ac0730b9e) (w 0x102c011814382aa 0x1ccc244829107a2 0x151c05780ad0e1e 0xd243cd84cb0a7e)) (q (w 0x19401e83050ba2 0x3542e082590392 0x17120aac0730b9e 0x171c05580b9100a) (w 0x16ec0f780f303be 0x173c01e83050ba2 0x56606a85c100e6 0x204041801f09bd)))))) (q (q (q (q (q (w 0x31c06c80d7093e 0x16ec3df81df0156 0x20404184de803f 0x12720ccc0d901ae) (w 0x1732004c0b30012 0x1ff43dc81e9876e 0x15cc00f81ed03d6 0x171c07c80f70aa6)) (q (w 0x101c3958173025a 0x124c24486e50816 0x1e6c2a585470a92 0xc142e885bb0b72) (w 0x1cc2e78065007a 0x16d406a85c10392 0x164c0aa85c50b92 0x14ca00fc5bd02b2))) (q (q (w 0x78419e807f086a 0xd0c0aa85c50b76 0x16f40ac8593003e 0x16e424781a080e7) (w 0x31c24f80f70b82 0x5542e28073018a 0x164c00f834b0b8e 0x3542dd85bd02b2)) (q (w 0xedc0e3874880e7 0xf418285d101a6 0x113c22885cd00ca 0x3dc2b9807301ab) (w 0x164c00f834b0b8e 0x1aa42e0401f82b2 0x15cc046819880e7 0x171c07980f70b26)))) (q (q (q (w 0x17242da85bd06de 0x1144227817882ab 0x3dc2b9808f0b86 0x7c0a3834b0b8e) (w 0xcfa0acc5b90b76 0xd142e281798172 0x5642c980f30b8e 0x94c0bb81550686)) (q (w 0x1b941e783d10816 0x152424987330912 0x17442a5853f0a8e 0x4f4032803d060a) (w 0x16ec00f81470b9e 0x10c0ee41558b72 0xd142e280b9067e 0x7bc07980cd0b8e))) (q (q (w 0x16e400f8141028a 0x170a021c3430b76 0x15cc04780cd81aa 0xd2c2e380f701ab) (w 0x17443cd80430b26 0x51c2e7803d060a 0x10e2dc85bb003e 0x35c0cc809f0559)) (q (w 0x164c2b98159011a 0xf3c2e380f301ee 0x124c39986b50562 0x152c29f854502aa) (w 0xc142e8805b0086 0x173c09e8065007a 0x16e42dd801f028e 0x16e2e485b50b7a))))) (q (q (q (q (w 0x27c2a5849301ad 0x15cc1a584ff0f36 0x3c407a85c70b26 0x174402d855301f2) (w 0x173c032803d060a 0x16e42dd801f028e 0xdbc13e803680b7 0x152424986e501b6)) (q (w 0xc7418c809f0a96 0xd2c27f808d0f36 0x3d42e385930ae6 0xc142e880f901e2) (w 0x51c2e78065007a 0x16f42dc85bb003e 0x16c03685c90b6a 0xabc18d84c4806f))) (q (q (w 0x17242de83050ba2 0x16612c805880b7 0x174407b853d0b8d 0x1b9406a806d860a) (w 0xde01b80430a92 0x36c03180610815 0x10e240847f0142 0x14fc399805907a1)) (q (w 0xc142e8803d0f36 0x51c2e78065027a 0x12342dc85bb003e 0x1662da85bd07fe) (w 0x5dc12f81c90f3d 0x2406c8199009e 0x16f41fb84c900b2 0x122424085c90b6a)))) (q (q (q (w 0x14fc39983d10a8e 0xc142e8803d0f36 0x51c2e78065027a 0x154c2dc85bb003e) (w 0x18602e840a80b3 0x121c264825f0392 0x13402781c3038a 0x2043a980db0086)) (q (w 0xdc2e485b500b2 0xf442a384890902 0xf43cd853f0e66 0x19409e83050ba2) (w 0x16e400f81470b9e 0x36202cc5bb0aa6 0x1e7a01fc03f0096 0x122406c805d00be))) (q (q (w 0xc142e8879b0a8e 0x16e400f81470b9e 0x154c2dd803d0902 0x121c02d806080bb) (w 0x10c05181c3038a 0x1744067804d009e 0x11fc2e485b5060a 0x1e842e14043805e)) (q (w 0xee412083010b9a 0x85415784070486 0x2cc12c82570b82 0x5d4225810d0936) (w 0x16f418285d102ee 0x94c3f385c90b6a 0xa744258654809b 0x214041804d0f3e)))))))) (q (q (q (q (q (q (q (w 0xc02e804301b6 0xdc2a9803f00b2 0x94c2a384890902 0x1e6c29f873307a2) (w 0x4f418285d1007a 0x7c0a385cf00ca 0x1ca001c5b90b76 0x3e42e3836f0e56)) (q (w 0x171a01fc3050ba2 0xc2c980f30bde 0xf44129803f0aa6 0x17443cd853f0e66) (w 0x4f4032803d060a 0x16ec00f81470b9e 0xc7c36a40038b72 0x3c407985530b8e))) (q (q (w 0x33201fc3050ba2 0x11340694043862e 0x1b6429785cd08b6 0x854086817502b6) (w 0x29c02580830066 0x71c3d886df014a 0x19401e83050ba2 0x7c0a385cf027a)) (q (w 0x16d42de85b90b76 0x154c02180370b92 0xd342e380f90067 0x11fc001834b069e) (w 0x7a2001c03f0b26 0x34c0e3845d089a 0x14dc2a484690086 0xf418285d10006)))) (q (q (q (w 0xcc2c9400380ca 0x13dc24280f301f2 0x13ac39983d104f2 0x19423482e7027a) (w 0xc27686fd0f36 0x16ec00f81470b9e 0xc142e8803d0b72 0x17140bc85928067)) (q (w 0xcc2e383450696 0xf443cd82530686 0x13ac27687330dfa 0xf418285d10006) (w 0x51c2e7813d00ca 0xe2dc85bb003e 0x164c276834b1091 0x3dc077806d0b8e))) (q (q (w 0x51c2e780030ae6 0xc142e8803d003e 0x1e7a001c5bb0b72 0x190a00fc79b0a12) (w 0x200c3fc40338232 0x7f42ea87810066 0x16e400180510402 0xc5c36240378b76)) (q (w 0x1ffc35381b6807b 0xac4360403f874e 0x6ec1d24043863e 0x1c7422c87570a5a) (w 0x174c21c85d1076e 0x1440f883a70886 0x1e940bf87630ffa 0xdc2dd80030baa))))) (q (q (q (q (w 0x165c1c4404b8b72 0xb4c2e2835509b6 0x11442e183c90592 0x10c2e3804b0b9a) (w 0x60c2a985d1038e 0xe9c22185d30872 0x1d8c3fe805103e2 0xc2ea87a502fe)) (q (w 0x16e42dd8147006e 0x12c319871a809b 0x1d8c0f883a70872 0x3dc2e382b1028e) (w 0x60c2a9804d0ae6 0x16ec00185d50f4a 0x16e402885d1006e 0xf5411587988097))) (q (q (w 0x11442e183130f7a 0x110c131843902d2 0x1d8c3fe81f1074e 0x171c158814702fe) (w 0x154c026857301ee 0xc2ea87a50306 0x1442e880370b76 0x16602581b90b72)) (q (w 0x1c74206873f0849 0x6cc02c85cd076e 0x3dc2e382b10096 0x110c2e9804d0ae6) (w 0x17440a383a70872 0x1ff40b981f100a2 0x60c2a9817f0ec6 0x16ec00185d50f4a)))) (q (q (q (w 0x322025c5b9006e 0x644033404d866e 0x149c244840b01be 0x5cc2dc80510ba2) (w 0x11443d740598426 0x10a401287ab0b8a 0x63c23983e700b2 0x37402683e506fa)) (q (w 0x1d441d381df08ea 0x76c0ca85d300a2 0x5fc3b187fd03e2 0x16ec00185d50f4a) (w 0x1eb202dc5b9006e 0x16c2e386f908aa 0xf941be8059084a 0xd0c06e85d3009a))) (q (q (w 0xe9c0c7819507ce 0x77c0ed847308ea 0x1442e8804b0ea2 0x1d8c3fe817303e2) (w 0x1e940c1855302fe 0xdc2dd80030baa 0x5943ff40038b72 0x5941ef4037807e)) (q (w 0x210c400404b8f86 0x166024829680a3 0x16e0a3817f0f71 0x15da02ec1f303b9) (w 0x3c2c380150032 0x3c253405f8b0e 0x1863478019002a 0x18e00c800f020d)))))) (q (q (q (q (q (w 0x6400a800f0bc5 0x9b436240658ca6 0x17b2033c08f062a 0x1b600a8019001e) (w 0x1b2039c00b1089 0x64251406d8cfe 0x2ce0a38130813f 0xf42064c04b02d9)) (q (w 0x64a066c16d027a 0x1b8a067c43b087e 0xd2c2d140d38252 0x3560f181ef0f36) (w 0x35e0c0817d0bc9 0x36e09e817302d9 0x1c3206fc12702dd 0x20a2078c1a50346))) (q (q (w 0x1f8414b40f3878a 0xa3411440f58d56 0x3e6178841b049e 0x1f621b807d0d29) (w 0x5560d681ab08e5 0x20020acc2d30ecd 0xc4c1b6415b8282 0x5f61a2846a82f3)) (q (w 0x8b418882a10f79 0x64e41f86468323 0x64c1a5883d0c8d 0xa942b5417982f2) (w 0x17ba0c9c7930ac2 0x19320ccc34b050e 0xdb41b88345054e 0x47c00a80628343)))) (q (q (q (w 0x27e348809e80c7 0x1f320d2c3d90a35 0x1caa0d9c72b0f52 0x15920dcc2a50d6e) (w 0x2c20ddc56f068a 0x1bc058c4030936 0x3c00c84a48393 0x59c40041e9802a)) (q (w 0xe1c04e41678832 0x856166857c813b 0xaf2114c15d00c5 0x7e41d3424183f6) (w 0x4640c642438232 0x6241014115822a 0x5400785e8849f 0xc7c2bf40198032))) (q (q (w 0x66339801884bf 0x97c153831f0a9d 0x1e0a132c36d06de 0xc7c2c8426d80c6) (w 0x9ee18f857a84f3 0x9f62d0834b0cb9 0xdc41b683451079 0x9941a28278850f)) (q (w 0x164418a866c84f3 0x9e613c82868523 0xdbc12f82a50d61 0x19e2143c36906da) (w 0x169433e85e7109a 0x15fc31f8560852b 0x90608c82408543 0xb0c0ee83570da1))))) (q (q (q (q (w 0x68205cc0b906b6 0x9e40dd867d1036 0xa9c2b641a184ca 0x7ec12741bb8cb6) (w 0x9960fc8358849f 0x12d2155c6d3074d 0x7ec1fc82e303f6 0xabe411861c855b)) (q (w 0x632159c3c51001 0x16a40f4418d82ca 0x15ec18a861a83d3 0x166c21d82c0856f) (w 0xaf62bd862b0c52 0x1282161c2831031 0x6ac01942cd8d16 0x6ae08c82ac8067))) (q (q (w 0x1c8a03ac07700e9 0x3fc24b42ad8732 0x33e08180ce85b7 0x2e2165c2cb0b71) (w 0x1340ef40b983ee 0x7de3388294809b 0x3e2067c395019d 0x87c39440f98732)) (q (w 0xbac11184c2852b 0x18ba16ec4e105be 0xb8e10286450d92 0xb9e2b283470aa1) (w 0x1ae2136c40104d9 0xfa434142eb876e 0xbbe37e84d285db 0x166a178c3030c35)))) (q (q (q (w 0x27a17cc61d0692 0x187a184c1ed03d6 0x189c311855b05d6 0x14602882ac85d7) (w 0xbaa188c801102e 0x1f0a175c1730306 0x51c0644317820e 0xd143e9817c8633)) (q (w 0xc6e1a3833282fb 0xa7a18ec20d0fb5 0xd0419f82c90686 0xc8e153855a8643) (w 0xb5210ac2d70429 0x1e32063c013018e 0x1ccc06642d58872 0xcf60c48062864f))) (q (q (w 0x782000c00106e5 0x43c18b43498f2a 0xc5e27a8610821f 0xb7a087c10b021d) (w 0x20c0e542df84a2 0x1d3a0e5c0a5014e 0xdac33e434d828a 0x1a121a7c69f0cba)) (q (w 0x87430b42ed85da 0x6540a0840086a3 0xace08982b286ab 0xdac01c80550391) (w 0xdbc27586e7065a 0x77201cc259054e 0x215a0e4c1df06aa 0xbb4344400f801e))))))) (q (q (q (q (q (w 0x3be07781d086ab 0x1c2a1acc0b50d85 0x1aca146c28d0506 0x1aec3ed435b832a) (w 0xa86150864e86c3 0x7c41d382ab0ff5 0x7c425f878286e7 0x6143a584ae86f7)) (q (w 0xcf21bec1f10e1a 0x5fc200433d8316 0x51c3c1816d032a 0xdba1c3c1f10e06) (w 0x1e4270438f854e 0x1e1c00a4395818a 0xc0200ac1450262 0x4c618a85310df6))) (q (q (w 0x20b21cec1290a0d 0xa8e15482a30982 0x1e2a137c28304dd 0x20342a143a580b2) (w 0x54402480c6875f 0x40c1e940c7829e 0xf1420e414f81fe 0x7ac0f685e48773)) (q (w 0xf4e36e83ae878f 0x19b432f81f10f69 0x218a1eac34b068e 0x10e40d483d50f12) (w 0x160407285a3074e 0x170c076866101ce 0x1e7c3d485ee87ab 0x17941ea866d0696)))) (q (q (q (w 0x5cc0bf86ff02f6 0x3942d18667080a 0x198407585630562 0x13b21eac5c301da) (w 0xbbe1a585ef05de 0xdcc1fcc4390085 0x80c0e082ef0cda 0x3942d18667080a)) (q (w 0x3ac2b180e70b02 0xf542e180ed0cc2 0x17ba177c61b0c02 0x3541a585490dca) (w 0xbbc06ac1f10cda 0x3b42d185630cc2 0x186c2e180e501d6 0x7043e042ef8cce))) (q (q (w 0x198415880d50406 0x3b42d185810ac6 0x170c07280e701d6 0x1134332866707aa) (w 0xbbc30d86010cd6 0x76c37f816c81ab 0x10141c387c30866 0x180406a83a3028e)) (q (w 0x16c01242ef8c36 0x51c0f883c70f86 0xeb436743878746 0x51c20287c3075b) (w 0xe8c3e180250746 0x180406a82ef028e 0x5c21eac61b080a 0xf92069c0bf01a6))))) (q (q (q (w 0x1efc069804d075a 0x34e0a3871701ba 0x5c41a8802b09b9 0xcdc026826f01da) (w 0x943ba83e50dc6 0x99406e828d01a6 0x5b42a1818307aa 0xe1c38b81db0f7e)) (q (w 0x101406a814705de 0xfa069c61b0c02 0x50406ac3a70352 0x179406b80de851b) (w 0x5bc20983a481af 0x7cc3a8847285df 0xe1e0a3877c83e7 0xb720aac1550ffd))) (q (w 0xb141a880c3034e 0xed421c841d0f1a 0x124409a82a70d82 0x39407685630cc2) (w 0xdf42c0830501d6 0xfec138864b0382 0x5141c3820302aa 0xb160c281f102da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,381132868086438622484051445136945460682759),(1,158),(4,27203266064684118037315590),(7,8412589094907057373352),(10,8412557569709665632395),(12,981883686357368922),(14,14429921439),(15,37783101309053563100954672),(16,1094503916161794222),(18,16242229475),(25,1139542662825058485),(27,76473487395749536770457777),(28,2170458015767001613514229202255889),(30,12618090910408098652182),(31,76473487395749536770457772),(33,4280153585188581089297),(37,9298240006267967250602),(38,66800641758581733673123996),(40,76171219020333934464827560),(43,2435123350013669883910),(44,114363102224523),(45,1058472918575866025),(46,1139513522210095258),(47,810742502202212376),(48,1053941280395296874),(49,1026919682631098536),(50,927840490828922958),(51,34760196396652087762092057),(54,1008905284121591904),(57,8633913992795529773191),(58,103366643605651),(62,9003105606939358675099),(76,4612172460517484634137),(78,73450951463264433928257740),(79,1089970077414260850),(88,19948530528354027813552134),(89,129205167055017),(91,9003105586046356021395),(92,9335142492817742848157),(99,73148646149317538956542123),(100,9298240006267967234218),(102,13356235439114648641610),(103,4612212995665527406632),(105,14362222678),(106,76473487395749536770449580),(107,72846303991412749638139990),(109,11744452651),(111,127005405601961),(116,981902380739747986),(119,101716906541213),(120,132503299317935),(121,9335137998015349260457),(122,8855446083207043825808),(124,8892326058356624605360),(126,1819510327235371014),(128,1378164161628233746),(130,752181411381821518),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,14905419600110310195234),(135,76171182131329593450250374),(136,873797843311214726),(138,1080963428250927248),(143,107214464712872),(145,12027736546106405347334),(149,563013181447528473),(151,34760011924705551143452694),(152,37782510923159113797148694),(154,3837359659929909272593),(155,65592158611273731546415239),(156,15637799081),(159,2435168399753973153798),(161,2435190917752110006278),(164,129204361674891),(166,3579078221851175133210),(167,199018785882147),(168,1053937981860438154),(169,1053944578930204810),(170,1139543762470928569),(172,13651153627726515724338),(173,623994626214584604382704558251),(179,9298244509318241558704),(181,1515673),(188,106394770212927811797917783),(190,4612208489316584456252),(198,8855504605810728960144),(200,436896997912944662),(201,1080977169931051089),(203,1089973925906169995),(204,2535585960821338630282193953595409),(205,133052988022930),(208,106394770266998495654314081),(210,1067466375008968842),(211,986399381686542483),(213,139104463184045),(215,1139543762471190740),(217,4169450606599229636687),(218,138554573062318),(219,134706416484532),(220,4169432588352093806640),(221,8929151952371149709393),(222,8412566580757278351528),(228,73450656103665879947215002),(229,25577393810344079191474197003519500690074068238353),(231,846779545692659851),(244,810742502202245148),(249,1139540460647653546),(251,7160314585017706997022861365559384),(262,1695939),(264,116009685147786),(266,19109680895795185690677187267669344262),(276,1026919682966642856),(279,986391685037899935),(282,194620672491619),(286,1035945575462789254),(288,139104463233197),(289,1139544862251368629),(291,8412701699742960730266),(292,1139543212648267963),(293,8855446081008020537488),(294,131957033410728),(295,139104395657389),(296,120410684514451),(303,927825092632322126),(305,16242262243),(306,139102986346675),(310,9335079424828491792552),(311,995415378242396298),(312,1053955576194228362),(313,1053962173263995018),(314,1053962173398212746),(316,106394770212925612774662235),(317,102264782725209),(318,9298086840441269624910),(319,126034501605920164077453324),(323,12987588805061992259676),(324,76473265980763713637466300),(326,5132048865247069841195498600784043),(328,9298122867041077305433),(329,1085481323207401670),(330,1008923428546789520),(335,3579082729849721864214),(336,594280740356679543246790705208),(337,279806791444641315438356643857),(341,9335151511563211866289),(342,1085497268004847784),(343,1008926175781945437),(345,9298244509318174343337),(346,1089990970819895442),(347,963872585040011353),(348,134706416214162),(349,606628402351149900110441873456),(350,76171255697608616228692024),(351,72846340947976033335263408),(352,4612208489314235162649),(353,128657693171867),(354,5132048865549006265298012750602326),(357,846779546699415706),(358,1035926882221416550),(359,8929070911222122234002),(362,139102986395765),(364,3579078226249221644314),(365,3689623562909368254474),(366,599233709255209296722970951818),(367,8929210537655790100639),(368,15637995687),(369,12618662935181008764995),(371,8043483056850581823504),(372,29319845722928921377816598),(373,72544035688060239868190808),(374,8855491120847081283680),(375,4888647568788878002650818626805926),(376,117660227666009),(377,14698266779),(379,1425561),(380,981886983818158173),(385,102264782659671),(386,1974430),(387,9335079443522806939842),(388,1089975026223218802),(389,109411608748178),(392,76171219020333934464852140),(395,138554706870389),(396,9298240006267967332527),(397,34760196392146838866862102),(398,932341339932147846),(400,66196141802114400809312278),(401,837748702038335567),(402,8412728729038447247554),(403,15237803334633022906442),(409,34760196396652087829258262),(410,995413179554291858),(414,1085492866602901675),(420,66196621566123641020866714),(422,1035930730377601158),(423,856730678146176996341057290266),(424,1008927827197239452),(425,1053958323832209555),(426,9298240005718076661856),(427,1139531116543705242),(428,968376734893449351),(429,1094478076094881819),(431,9335079445721964413122),(432,8523269557150291214474),(433,2028466291749516073564784185065478),(437,12765628834750780792858),(441,9335151511563211858072),(442,9298248983227028275317),(445,76472601713312430122303634),(448,130307833077937),(449,842274846687830140),(450,1425432),(451,9335137998015013806255),(452,1080994218401956012),(453,1859799),(454,123155503587415),(455,1585320401323024401),(457,2535581007851665260734022372622370),(458,70730241049204429214081162),(460,16175112368),(462,8523238031402607042710),(464,1135026963334570077),(465,12550791341),(467,9335151511563211866284),(468,1062978719843836079),(469,1053944579265749130),(471,1089974476467544234),(476,1085494517749383337),(477,124806650757288),(483,963874236656844886),(484,63777513553945),(489,76473487161536517422612653),(505,2028466291749516060052333485178886),(506,14942159955973048975366),(507,15089733908562725388294),(508,9039413556205645406225),(523,8892393619499203035336),(528,626471413208682846405227020459),(542,11677737049),(546,14315123789751604543522),(555,133055739748507),(568,98967724851368),(572,14351864145614343323654),(574,128452353245149422426865676),(578,3547417),(579,15089887040847405711394),(580,3481969),(583,127005338452103),(584,123159664853081),(585,3547421),(588,3285319),(596,15705358563),(597,139100771729562),(598,139100771664026),(601,102266662387880),(604,3547447),(606,1053937981860438171),(610,15052993570294320398402),(611,34156139369251542462447686),(615,262474119589653374185372729350),(618,981886983818403975),(619,12349472829),(620,102816283877533),(621,139104060407995),(623,16616688715103144019930474951534026758),(624,8634062630277010899082),(628,1540284404713799705),(633,990912328102273183),(637,103366643630131),(639,4612172460519363936285),(640,1585320401054588945),(641,3936217655110472940055403155513522409217073162),(642,132506990485680),(645,1058470170803527855),(647,3481963),(648,73753441168072177142481074),(654,4612208489316382900253),(657,3383667),(661,16443408563),(664,1585335794821431325),(665,1089973925570625682),(672,1026942225639678146),(673,1089974476467503274),(678,95667712876567),(683,279807093823638639888784769041),(687,202866405638224),(702,2028448957264014187361744988487686),(719,3579064714900986707993),(727,8855419025868775497821),(731,309519165923789313520106602544),(750,102264380407942),(754,963869287847886934),(759,1585329197751697425),(761,1589832798117167152),(763,1135006073687965820),(766,13024338178568138612834),(790,1135030266030686301),(797,4169450606599229603919),(804,833264898922635416),(844,9298194954321929101383),(850,84628054112583101765001223),(853,13893189833),(855,1035951069798907993),(858,3449209),(860,4169432588351825117201),(861,127005405601927),(862,194071587725337),(864,522470888995160120),(865,118208171556999),(866,12618090910408166268950),(867,8929233021562488823895),(870,96768768532615),(871,129205167055014),(874,1585329197751664657),(875,8965991420966902775942),(877,132503701938349),(878,9335142475773030801579),(879,3122240455364105195389349438561857214248787978),(880,309519165923789313520106438673),(882,3514721),(883,3383643),(884,3579082731499056414794),(886,1134987379708313724),(887,76473561110659443088392348),(889,3449175),(890,3383639),(891,1058448728716075162),(892,4169450602750334599185),(893,2892119),(894,3416445),(896,986403780672577695),(897,16980418748),(898,842260551895662682),(899,102815008735371),(900,1425553),(902,132503769120943),(903,3383631),(904,102816485294234),(905,3579078226249758515226),(906,34760011924706101771681818),(907,1058449279075868826),(908,8929260079443331440723),(911,8634085096041432768608),(912,102816149790859),(915,127006949114031),(917,1585329197751697487),(919,1080987070167130256),(920,1693422187086282808),(921,3383659),(922,127007553347719),(923,12416557208),(924,1657386792527913008),(925,76171219020309195453202601),(926,118761685803158),(928,522470889263595545),(929,34155954829757059619553302),(930,1135037413930401964),(931,102816753819802),(934,13892149319),(936,134702725243050),(937,85837127803408787347546131),(938,1693417238075736089),(940,123155973406777),(942,117657945956491),(943,102816686645419),(944,1053944579131490442),(945,139100570378413),(946,114363102060679),(948,16174669990),(949,990912328639144095),(950,206715971444761),(951,118208171557011),(952,10671570967),(954,129207784136843),(955,1008924522420543584),(956,194070782345272),(957,4169428084752465993745),(960,129205167063215),(961,139100771729578),(962,990912328639144083),(963,102816082665626),(966,139104597278907),(967,139104597409979),(968,1053962173465280650),(970,8080642281020750913695),(971,1094478076094881962),(974,91819892490375),(975,13577366650333239574576),(978,139100771778736),(979,102815948423322),(981,1139544861244612796),(984,10330573020586223779857),(986,986391685037965471),(987,1139544862318485692),(989,13356005721448725102666),(990,3579064714900986707990),(991,103366643761299),(992,4169428084751660941337),(994,1914160141344309296),(995,3579082731499056414746),(996,3579064711052628934726),(997,873796744135131270),(999,193520556802073),(1000,8634112156676692074630),(1002,1080994218401956011),(1003,1843374),(1004,16174669994),(1005,873794544776331398),(1007,8043748777478558138458),(1009,206715166064665),(1010,132503702012077),(1011,3514711),(1012,209464750571576),(1014,1089992620221554834),(1015,13577312602188029493265),(1016,68915929865480813361356946),(1017,8412526042313250930856),(1018,15235178663),(1019,986391134678106271),(1022,98967590600862),(1023,1139543762470928564),(1024,9298244509318241452204),(1025,101716638163113),(1027,31133418919791602235465750),(1028,32342344752912628822786065),(1031,9335142475223274987690),(1033,579418203932035384258610643041),(1034,1008893738108371040),(1035,128104917229737),(1037,981868288160776281),(1038,64986920929204273545298054),(1039,4169428084750050074641),(1040,72544035688053641120448568),(1042,34760196392146838866862106),(1043,118208775643270),(1044,1139543212648366256),(1045,70730646931632093517660294),(1046,12322906976431257542726),(1047,12483551328),(1048,12483551248),(1049,37783211944474858836140049),(1051,58639839069350577686372486),(1052,7933032306231125295238),(1053,103365905588376),(1056,130305752514731),(1059,129207985979598),(1063,32245651169914938475065543592609363504748124454937),(1064,386607293668238145668766643469147292467217),(1065,122406654118801118360379398),(1066,8265069165717538734161),(1068,125356406612143),(1069,846818694760842776950768074774),(1070,846824135148410040490903928854),(1071,13355924648408021327914),(1072,132506923262127),(1073,522470889263398937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864909,get4 s1864909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c06183b105dd 0x6b43c682c3060a 0xe1c16280d70e8e 0x5541fd816d0482) (w 0x114c0f881850406 0x35e30d80d30cd2 0xd7c1ae83c3057d 0x19a4208816c82ab)) (q (w 0x104c3c042bf81a6 0x19a2162c14707be 0x1072177c0d3030a 0xf7c17782bf058a) (w 0x34c334861b028e 0xb16177816c857f 0xc14070839d02dd 0x17941e380f103ba))) (q (q (w 0xb140a082ef0566 0x34c334861b057e 0x50418842b381ae 0x186c3ec8185028e) (w 0xacc06b80d30cd2 0x98c0a382c481af 0x35e300861b01ae 0x7c40c588030405)) (q (w 0x19a430d85e50c02 0x113415642b381a6 0x35c08983fd0312 0xcd215fc0d30cd2) (w 0xfc40a88511016e 0x1743c7878d008a 0xacc0ca84430f06 0x19a431881f1057e)))) (q (q (q (w 0x11630d80d701a6 0x1760ee84bd03b5 0x186c3008139078d 0x51c2268050816f) (w 0x1c3436d816d0276 0x34c3348601030a 0x2dc022861b01ae 0x35e3bc8530816f)) (q (w 0x5b20a8c2ef0c01 0x2dc3c0815b82b6 0x5440698669008a 0x1c32022c61b0c02) (w 0x39c3ae40b7839a 0x1bdc01387ca81a7 0x98c1d941518d9e 0x1bec36241cd889a))) (q (q (w 0x932131c31506e2 0xace1d984150272 0x2c065c0e50195 0x39c18542bf801a) (w 0x45410142c581c6 0x7940f3844485df 0xcd6019803e8623 0x18121aec0e50005)) (q (w 0x143c39c83d101b6 0x18b419884e50912 0x1a2434282ed06ba 0xa0414284db082e) (w 0x11c1618273043a 0x1a04129867f0156 0x36e341866f089a 0xa6407180291055))))) (q (q (q (q (w 0xa04227844d0006 0x9d606d827304ea 0x77c30281ff0e41 0x36e06d82750092) (w 0x9d608983fd0559 0x12a43c783d70f05 0xd76226842b0866 0x81c10583cd0c79)) (q (w 0x3141a984e0840f 0x52c0e740c58026 0x73e15287c08297 0x1a0207cc54101f1) (w 0xde4125420b8e3e 0x2154342424b8532 0xccc33c43538326 0x4cc3a3806286bf))) (q (q (w 0x17e4380860280c7 0x4c6047813086f3 0x5bc075818501e9 0x188419285dd0056) (w 0x1c0419d80c1017a 0x1aac14d820d0682 0x15ec15b859e864b 0x11407680e70c3e)) (q (w 0x91c06085dd0472 0xb12060c22b0c42 0xc9412880c10186 0xa5c14e829b041a) (w 0xc5404783008183 0xb1c1f882bc848f 0x113c1ee828b038e 0x1aac26a87d10716)))) (q (q (q (w 0x91c022823701d6 0xabc1b784eb0dea 0xa5c14e80e50182 0x3b430f80e70af6) (w 0xc2a11bc29b0456 0x11411b80e3012a 0xdbc27586f5048e 0x39c157861f0af6)) (q (w 0xa6c11580e501da 0xc0608297053a 0x51441c875c846f 0xe343de428b8052) (w 0xa2c3ed8095008a 0x8ac10680890052 0xabe00180e701da 0x162c2c6879f0b21))) (q (q (w 0x13c437a8489048e 0x11dc316836f09d6 0x5cc0c2838101ea 0x5c40b786cf03ae) (w 0x1f6c11c802b008a 0xabc07187070176 0xa7414d822b041a 0x39407580c1052e)) (q (w 0xabe00180e701da 0x1a241aa82bb0361 0x1a1423b80870c5a 0x8a434180f50e5e) (w 0x6140bf82010702 0x1b3c0eb81d902e6 0x2054015817102de 0xa5c14e829b0176)))))) (q (q (q (q (q (w 0x19fc07380e501d6 0x7fc393408781da 0x3d64158029106e 0xa2c3ed8151012a) (w 0xabc04380e30052 0xa6c060823701ce 0x56a043c003041a 0x1cbc060c1bd0272)) (q (w 0xa043b58367106e 0x8340a882990f22 0x8de10688368453 0xb7c14683670ed5) (w 0x5fc39781dd0392 0x5c43c88281030a 0xa43b286cd02a2 0x8dc00580970f3a))) (q (q (w 0x3b407280eb041a 0x1b34082428b81c2 0xb1a14dc16f0e42 0xa2c3b28221044a) (w 0xa6c0c281ff046e 0x8de07080ed01d6 0x16942c181310cf9 0x54407a87908517)) (q (w 0x8f207ac20d01c2 0x89c0de8229024e 0x9843c28367043e 0x7fc0f8816f01ea) (w 0x4c04a807900ea 0x3ac0708237001a 0x163203cc0ed01ca 0x13ac123854f0bde)))) (q (q (q (w 0xcc427186e70de6 0x4bc34340f58516 0x161433780db011e 0xa1426d862d01ea) (w 0x1b3c0c282c304e6 0x8e4015804502de 0x36e05582530456 0x1fd43f882650095)) (q (w 0xd440c2814703b6 0x6140ff82c70442 0xa040a386cf02da 0x1f6c06d82990f22) (w 0x38c38380c30176 0x39407680e700f2 0x1e72025c20d01d6 0x99c13585dd057e))) (q (q (w 0x1e74413809a80f3 0x18740a680ab01c6 0x187c158859b04a6 0x16da06dc55b0c4e) (w 0xc3431582b70696 0xac19c824b08ee 0x17741c4879d004e 0xac406d826904c2)) (q (w 0x39c0ff859b0c3e 0x5fc0b980e501da 0x156c0c2862702f6 0x3d603c86250306) (w 0xbaa013c0270bb9 0xa43b282b70566 0x135430f80e3012e 0xf6c07280ed01ce))))) (q (q (q (q (w 0x1242ee83ab04ce 0x3d60c280f502e2 0x2ac05e814d0c39 0x4be35a876c817b) (w 0xadc21c86bd06e1 0x1dc04a80710362 0x7fc2bd80bd01c6 0x166c15880e70402)) (q (w 0x3d407680e50c3e 0x189c310885904a6 0x3d60c1855b030a 0x1c40d884390e81) (w 0x2f42bd80e300ee 0x39c10081ff0562 0x3b4072861f0b36 0x189c310885904a6))) (q (q (w 0xd0c0c1855b030a 0x9c3b0407181ea 0x41a013c26704d2 0xb1c0b880590eca) (w 0x39c013835101b6 0x83407680e301ca 0xa0c0c1817f030a 0x32a013c07101ea)) (q (w 0x1c40138337008e 0xab4313402781ea 0x13ac39983d107d2 0x11dc315834b06de) (w 0x39430f829d0b36 0x57c16180ed0532 0x1aec015812502c2 0x177431281530f3a)))) (q (q (q (w 0x4f40b7825300f2 0x11e013816d0092 0xa6431382e10839 0x1f8a024c29d0562) (w 0x48a02cc419076a 0x40401784b70932 0x207c0538423033e 0x8fc0e3876d037e)) (q (w 0x210402c8627058e 0x1bd435a828109d2 0x13bc14c84850972 0xdc411584f709d6) (w 0x25402282b70f7a 0x12405e80e30112 0x39c2ad859b0af6 0x3b430f80eb01ca))) (q (q (w 0x5b4090804700d2 0x94c025802702de 0x1e7a013c003010e 0x11e32e827d0abe) (w 0x126070839d0d9d 0xe8c03281eb0e2e 0x213a025c61900b6 0x5cc0ba816d027a)) (q (w 0x11c1f48199087e 0x186432883730cba 0x207c1b885a10bc2 0x71c36084390cb2) (w 0x12c32b825f0afe 0x3940c981c70542 0x3b432780eb0ac2 0x35a023c0e70afe))))))) (q (q (q (q (q (q (w 0x12e32e8801076a 0x16630c81f103da 0x1b9423a83430f9d 0x11740328537035a) (w 0xc82032c3b50276 0x1b0421c86ef0186 0x106414e8295034a 0x12c0b68065083a)) (q (w 0x7439b8045011e 0x97c0e380590e1a 0x193c07285a101d6 0x1c84073857f01da) (w 0x1e040238619030a 0x9c30c8047030a 0xf9c04c40278006 0x35a023c1e30836))) (q (q (w 0x10641da81c7063e 0x13b437e846d07ce 0x78c023829d06de 0x11e1a582f70af2) (w 0xc54098874d05b1 0x2ac06180450c06 0x11c10182cb003a 0x3942cc82f70af2)) (q (w 0x11e2fc80ed0c0a 0x841bc83330c21 0x13a411582c90526 0xbdc2bc808f0262) (w 0x14c427586f50696 0x3b430280e50b32 0x71c18b82c08043 0x184c17b8579089e)))) (q (q (q (w 0xb641ad86108097 0x94c13386030666 0x11c40ff834b0042 0x184c02381890316) (w 0x18140258045011e 0x17e4072859901da 0x11418a82f70af2 0x166417b85790096)) (q (w 0x86076860501ca 0xd0c21c81c710c5 0x8412481f10f6e 0x3b430282f70af2) (w 0x99c1bc40218bf2 0x13a401e82c90c06 0x11443088045011e 0x15e40e38821089a))) (q (q (w 0x3b430280eb05ee 0x17bc27586f50042 0x3ac2ac80210c1e 0x13ca010c0ed0c0a) (w 0xd0c1a3860304ce 0x181407285990042 0x1eea010c5f901da 0x213c06782db0082)) (q (w 0x1dec37083bf03ce 0x10ec18f80d707d2 0x1ccc0e382c1087e 0xf61a587cf09d6) (w 0x62c02e819508e1 0x11c020c18903fe 0xb0418b803d0c1e 0x15e430385d7038e))))) (q (q (q (q (w 0x1664075855905ee 0x17e4076860501ca 0x17fc30980210c1a 0x3b421e8604807b) (w 0x150c19e8036808f 0xdfc2fe403783e2 0x182c1f3838106da 0x99422884730686)) (q (w 0xdc08c805d0352 0x3b430286090c22 0x7410180470c1a 0xde22785f903e2) (w 0x10430783f90555 0x140a020c5f903e2 0xb641b6825704ba 0x2ac0618603068e))) (q (q (w 0x71c02087a50596 0x15e430385fb0bae 0x1664075855905ee 0x1834076860501ca) (w 0x23c02385f903e2 0x15e40108037008a 0xb2c3af404185ee 0x180c179822f018e)) (q (w 0x23c02086110636 0x7c40238037008a 0x16643028021007a 0xbdc2bc80e501da) (w 0xc01385f90bfe 0x2d441285988043 0xb2a013c5f90156 0x374026403783fa)))) (q (q (q (w 0x7c43c184ad04ca 0xa5c1c08288807b 0xa143ea40418d56 0x77402082c309b6) (w 0xe9c0b788590352 0x1060f883a3028e 0xd22025c18101bd 0x464407404d8186)) (q (w 0x19603a80e280b3 0x82034c0550041 0x4d401040719012 0x4e009839480eb) (w 0x16e203bc39901f1 0x1c0c1444047808e 0x21e2ab802080f3 0x8204cc8070041))) (q (q (w 0x47c00740bd8e86 0x5605f8014801f 0xf4a065c2090429 0x1400040cf83ea) (w 0x160a3828c8003 0x2067c119019d 0x84c21b4001800e 0xd7403e40078a22)) (q (w 0x1f60f881dd0f1a 0x36e0f8870304d9 0x160a07ac7450835 0xdbc18a8291068a) (w 0x11e207cc2fb06e2 0x71c0e741018046 0x48611882fc823f 0xd02091c2390f21)))))) (q (q (q (q (q (w 0x412098c33f0fda 0x41636780bb0056 0x48417f808f0b11 0x4d616983c88243) (w 0x94c12c83e10d39 0x5461f484068277 0x6ba0a9c18b0771 0x57e10d82190712)) (q (w 0x5e20b0c0ed0005 0x2b40a1418188be 0xf443cf8023015e 0x1ccc244882d06d6) (w 0x13ac278870f0dce 0x15ac1a983e90e56 0x159c1a5828f0aba 0x8c02b414384b2))) (q (q (w 0x2b4275870f105a 0x9640a6836f015e 0x96419384ea80af 0xa7420d83e704f2) (w 0xc0c280e700ae 0xa3c2aa855d0ab2 0x50c2b3834b08be 0x15c076855280af)) (q (w 0x18941bf862280af 0x66636b86f68287 0x15ba0cfc1eb0f2d 0xd320acc56502b2) (w 0xa3c0c041a58016 0x4ac2c241818042 0xcb437384eb0302 0x39407580e70c5a)))) (q (q (q (w 0x117c001832b01da 0xc5c3aa418185a6 0x11f20d7c44f038e 0x1ec436f84df07d6) (w 0x6c60e3845b087e 0x1ad417b81af0af1 0x1564153836f09de 0x394316802101d6)) (q (w 0xc07686050656 0x18320d7c04508be 0x11f41f383eb013a 0x2bc1f98277009e) (w 0x18443058363029a 0x13a40338231045a 0x16640d78069048e 0x1bd430385d70af2))) (q (q (w 0xa9c1b784eb09e2 0x3ac302862d0ab2 0xcac17b80ed01ca 0x84147845f0006) (w 0xc54047829e80d3 0x274073857a813b 0x18a4001834505a6 0x6f60ff81bc835f)) (q (w 0x211c0de804903bd 0x11340d7814700b6 0x8414780030656 0xb343c0404980d2) (w 0x162404e8719033e 0x124311814701ce 0xd1403480030656 0x1a5c0e387308093))))) (q (q (q (q (w 0x113c22885890d5e 0x39c13c84ef0d6a 0xda4010828f01d6 0x15ea0d7c45f0006) (w 0x3ac19180e70e82 0x18a400180210876 0x1240d78044839f 0x6be072859a8093)) (q (w 0x73e1a2844f039d 0x15ec15b808f05d1 0xd1400182a701ce 0x1240e780450462) (w 0x73e00188310042 0x2164064819f0049 0x3260a38781030a 0x1241cf81cf108e))) (q (q (w 0x84147845f0656 0x1efc088404980d2 0x7fc42c81290296 0x18dc3c086cf0192) (w 0xc0a380ed108e 0x1a44178021051e 0x117c00180490656 0x166c13d84fe8093)) (q (w 0x39407381e30c3e 0x52e001820301da 0x73e024862507d2 0x39417c85ef105d) (w 0xaa43cf851f0dca 0x73c0b981830ab6 0x189403480030656 0x1d20e7c0210092)))) (q (q (q (w 0x10640f6c1c7076a 0x156c1f3861f0af6 0x3ac0a580ed01ce 0xc0e78627030a) (w 0x1b941c7414b80d2 0x14dc30f82f90ab6 0x117407680e501d6 0x117c0c28801076a)) (q (w 0x113431441cf8382 0x189c05e86230256 0xcac0108737039e 0x15ec04782f10382) (w 0x124001801d008a 0x4ae0a5816b00d2 0x4fc196806f0661 0x145402a80530dce))) (q (q (w 0x7c3cf808702ae 0xbb42b3863504b2 0x39431680490d06 0x3ac20283530656) (w 0xc0768021051e 0x2142be401f88be 0x29c05480530116 0xe4400080310782)) (q (w 0x29e04588528063 0xfb400080210396 0x292054c3ef021a 0x4340548085014e) (w 0x6741c880010062 0x162c0bf817b00c2 0x18f42d6856901ce 0x12141f680490be2)))))))) (q (q (q (q (q (q (q (w 0x102c1f781b909ee 0x13c4244879f00d2 0x394316801f06de 0x10141a981730656) (w 0x3b4010828f01d6 0x162a030c45f0006 0x12243cf80e7038e 0x18b400f836f09e2)) (q (w 0xd4c0b9832b01ca 0x8414780eb080a 0x12422f800301da 0x21418f8060810b) (w 0x13c4244879f0b16 0x1240b9801f06de 0xcac072862d01ce 0xa3c075840506a6))) (q (q (w 0x117c00180ed0042 0x21618f868280c3 0x2c409681e505b5 0x11b4011803b00de) (w 0x53c10383d10816 0x1bf4416836b065a 0x1c3c37387330912 0x12427584f109da)) (q (w 0xd4c19580e50c5a 0x3b414780eb080a 0x9641c8845f0006 0x332053c3e90042) (w 0x96403080690a1e 0x282054c02107d2 0xc4423c808d005e 0x11b403780af01a2)))) (q (q (q (w 0x13942a3836b065a 0x7c0bb80a9092a 0x159c2d385eb0c6a 0x9641f480a70e56) (w 0x1240108391010a 0x3b4072862d01d6 0xbe195845f0006 0x8c01d806f027d)) (q (w 0x5d41b5832d07a2 0x159c00f86e70e66 0x131c0d98515040a 0x18b412c83e902a2) (w 0x10141a9832b01ca 0x3b4010828f01d6 0x214011c45f0006 0xee00180ed0092))) (q (q (w 0x2a42a384d708d9 0xbc04281c107d2 0x39431680490076 0xcac22f800301da) (w 0x29c011402f80c2 0x1242c2858b06de 0xcac072862d01ce 0xa3c075840506a6)) (q (w 0x117c00180ed0042 0x11e404686a48077 0x2bc0688311010b 0xcb4236812d00de) (w 0x17ac31a801f06d6 0x13942a385670b4e 0x29c054872b092a 0x3ac010825907d2))))) (q (q (q (q (w 0xc07680e50c5a 0xec017832b08be 0x2bc080401f8722 0x5343e486e900de) (w 0xef4262406f8042 0x212046c39105ca 0x23438980ad01a2 0x121c037825504b6)) (q (w 0x79c0f2812d088a 0xd4c27f86f908ce 0xbc010828f080a 0x18f42f883910076) (w 0x13b437e84f7090a 0x3ac2b485ad0bde 0x18b4024801f0d06 0x117c00180ed01ca))) (q (q (w 0x10fc0be406f8656 0xe4423c84450622 0xb441228392810b 0x22c19781e50146) (w 0xbc05687530102 0x121431e85f10076 0x13ac37384f70926 0x3ac2b485ad0bde)) (q (w 0x18b4024801f0d06 0x117c00180ed01ca 0x532040c06f0656 0x236010825b015e) (w 0x17c401780810109 0x1bc02a83ef0c7a 0x1a0c046803b0ad2 0x124072801f0b5a)))) (q (q (q (w 0xa3c075840506a6 0x20600180ed0042 0xfb404081c50061 0x17bc27b848500de) (w 0x18f42d686830ad2 0x18b4024801f0be2 0x84075832b01ca 0xbc22f800301da)) (q (w 0x20c428401f8076 0x22c23c84450622 0x11e2000c0010dbe 0x80c0f1875300aa) (w 0x40e081c3088a 0xfb40bb84850926 0x2340dc84f707de 0x1a0c2b485ef0c76))) (q (q (w 0x17c431e868d0b5a 0xec017801f0046 0xa3c202835300c2 0x18b407580490042) (w 0x117c00180ed01ca 0x71c03a40018656 0x8402b8568803f 0x8e00180eb0092)) (q (w 0x3fc081885f0be1 0x154401c85ac805f 0x8a018c5950b3a 0x1240108031003e) (w 0x3b4072862d01d6 0x7e195845f0006 0xe601082590301 0x6b405d80e9000d)))))) (q (q (q (q (q (w 0x1fcc38681c901e2 0x19fc09c8185037a 0x3b40ad83a305f6 0x3d2003c1850006) (w 0xe8c0038223052a 0x3b40758021051e 0x1a1a003c1850006 0x1a0c19580070072)) (q (w 0x3b400f86850092 0x422f80030256 0x1fa4235400780d2 0x1c340f187590eee) (w 0x1a140038045003a 0x3943168069003e 0xcac22f800301da 0x124406b40078002))) (q (q (w 0x6f438681c1003a 0x5b40a088010272 0x161c2c68571030a 0x12403480070b0a) (w 0x4ac07380e501da 0x1e000845f0006 0x6c200fc45f02b5 0x15405580ad0ee2)) (q (w 0x163412c8071063e 0x407386410d36 0x13c404680070722 0x13bc35a84f7090a) (w 0xdbc2758733005e 0x3ac0188023054e 0xc07680e50c5a 0x84024832b08be)))) (q (q (q (w 0x8c0c2801e8047 0xed4095804900d2 0x6140ad401f800e 0x1c1da801f0d0a) (w 0x12409580ed0002 0x1e22f800300d2 0xe640de80b70fe5 0x8e0a3848e803f)) (q (w 0x123c08580bf0ba5 0x16c18487bf03be 0xbe18c8025028e 0x1a7433586c70dc1) (w 0x15b437b87950696 0x39c07581b50d0e 0x19ec26c85b102c2 0x101435180030002))) (q (q (w 0x18a40ee81e303c2 0xe631481dd03e2 0x10140e980050c21 0x18a425680390c52) (w 0x14cc3ca82dc8077 0xbc0cb84e100fe 0xc000867b0c22 0xa3c01c803b0d46)) (q (w 0x631484050042 0x4ec0b987c509e1 0xd1c0a682030bde 0xd4c2d8856d0cf6) (w 0x39407580c30d0e 0xa3c1d7800302c2 0x76405584050042 0xbe000862903aa))))) (q (q (q (q (w 0x1a7435181470f05 0x15b433d8071000e 0x184406186870b62 0xc0b080e501d6) (w 0x18a400080ab005e 0x1e04038869c8003 0x1a1c05580c30cf6 0x3942d8862902c2)) (q (w 0x61418280eb0ada 0xbe00086a10c22 0x138433582c90139 0x1c1a5867b009a) (w 0xbc37b84ab0d46 0x163c2d881850e42 0x39c07286110d0e 0x84147862902c2))) (q (q (w 0xbe00086a1060a 0x124434b808f0131 0x27c00e804b0cd6 0x3c40e981410e1a) (w 0x6ec073858f005e 0xa3c31481610d0e 0x1a8418280eb0042 0x1a840c2816d0002)) (q (w 0xc02000c6110002 0x150a017c2310626 0xe60a3850b007a 0x106a01dc1470ea1) (w 0x50402c403d80f2 0x3b40f880388093 0x16440038582809b 0x15e227800080ab)))) (q (q (q (w 0x6140b3883b1001 0x1a6076857280c3 0xfa037c44d0001 0xfe06781d10096) (w 0x15c4025c0710b05 0x2ac00180e50f6a 0x162c15581a903ba 0x1d6034858503e2)) (q (w 0xf9c1a185f30bdd 0x51c01d81f30f1a 0x1a42c282b100ea 0x60c2a7858d02e6) (w 0x6140bd817f01b6 0x3ec3da804a80eb 0x2ac3c0858b0a9e 0x15ca025c3690ae2))) (q (q (w 0x1a42c2407981d6 0x1e3406e80790096 0x80c3a381a3035a 0x80c32481f100ea) (w 0x1f2025c1f100ea 0x4cc0ec80db0886 0x5bc0f8870300c6 0x7c410183a302da)) (q (w 0x67c221842080c7 0x6140bf817b01b6 0x142a034c1f100c6 0xa6203ac213041e) (w 0x1bbc147872f020a 0x142c01c833704de 0x1c5c06e8775009a 0x52201cc78d03e2))))))) (q (q (q (q (q (q (w 0x7c40a381db0fea 0x1340118108809b 0x1efc03a8039004a 0x7c41d3814703b6) (w 0x8e0c2818300d2 0x8ac3de87150cdd 0xd43ed802d011e 0x12441b283510432)) (q (w 0x30c07080bb0096 0xd0c06e800301ce 0x2ac02280690002 0x19bc0438684809b) (w 0x23c3de86830ace 0xd43ed802d0456 0x38405d804b0922 0xc02280e70186))) (q (q (w 0x57c1f38389043a 0x1a41a9804d09b6 0x4f4223818302e6 0x7743a88169028a) (w 0xec0c281f10352 0x5840bf80db0046 0x1c0c10680408077 0x1d440b4803b03e2)) (q (w 0x6140bf80db0046 0x1eac00d837a8047 0x7c438180ed02aa 0x30c182403b8f1a) (w 0xd82020c21b0dde 0xec02083050176 0x1d1c0d6878d01ba 0xe0c0a2803f01e2)))) (q (q (q (w 0xebc0a3833508be 0x7c403480230406 0x1a4024806908a6 0x16408c86dc8047) (w 0x57441d403b83e2 0x8c2dc403f83e2 0x136c0c6883a8083 0x102024c11303e2)) (q (w 0x8c17b404d81da 0xc4038860c80b3 0x8430285590c06 0x8bc1b2828307c6) (w 0x374220843101f6 0x59402484730686 0x8c3d2824f030e 0x76c3d380ab009a))) (q (q (w 0x7c401d8059007e 0x464089805903a2 0x11c01386048063 0x4543d240278c06) (w 0xee0f88543075e 0xfe221819500f9 0x262024c08f0b19 0xa9430580598a9a)) (q (w 0x11401086050c1e 0x1a602684910046 0x3ac2ac82a700b1 0x8418286050c16) (w 0x1c61a182d480b3 0x134248805900d1 0x172026c023008a 0x69c098405d81aa))))) (q (q (q (q (w 0x8ac0e640698186 0x1f6011870880f3 0x169409a80710665 0x1c418d860280e3) (w 0xc6c2c1407181ca 0x181407280710ae2 0x42488023008a 0x1e3a038c03f0082)) (q (w 0x1a40d480c707b2 0x10403887b5045e 0xc401181f1007e 0x181403c87bc807f) (w 0x3cc101829d0266 0x36c0c58153078a 0x8c0f88045007e 0x1534248804d0062))) (q (q (w 0x8c3eb8023008a 0x1b54173836c807f 0x1614047885c8083 0xdb402085ae80e3) (w 0x1e63f386e500e2 0x9e0f8802703b9 0x1a1402485af06bd 0x15c405784ce8093)) (q (w 0x10a404980910aea 0x1b1417184e90f8e 0x1244022860305a6 0x1db42c140818002) (w 0x1e3421c842705a6 0x13ac37a80810686 0xf2c026839f0082 0x7c4011803100ba)))) (q (q (q (w 0x1f403c85290a6e 0x58424880010092 0x63c3028045007e 0x1142dc80e5004e) (w 0x9e00081610046 0xd5c1ec852b08e5 0x3ec06187b500d2 0x17401d80270172)) (q (w 0x1f4018802303e2 0x1342268161007e 0x1ec21782b8804f 0x8c17b80268063) (w 0x44c077824e8047 0x107c22940278232 0x10622880228077 0x136270807f0fed))) (q (q (w 0x66a02ec41f036d 0x107c15a4069883e 0x9620f802480f3 0x65a03dc41f0a65) (w 0x107c22b407d883e 0x20620f82ce80ff 0x1ffa041c41f06e9 0x107c0fb4085883e)) (q (w 0x22e20f81aa810f 0x2046c41f0481 0x107c06340918392 0x26620f82dc8127) (w 0x1204fc41f0a85 0x6640004005883e 0x603180008143 0x1c201cc41f0071)))))) (q (q (q (q (q (w 0x1c3444063883e 0x47c33c40718cde 0x1b9c19785830cea 0x48a051c28709d6) (w 0x1dc186400b8016 0x1e940d6878d00fe 0xe6402880010fe6 0x49409486c3030a)) (q (w 0x4404b802b0746 0x75c00e82028003 0x21a03bc6c302da 0x1b9c187834f000e) (w 0x68416484eb061a 0x18b401080710146 0x76c018805706e6 0x403b81ff02d2))) (q (q (w 0x3ac05581290056 0x39c36180c30016 0x61ac809701da 0xc3401a821f00f1) (w 0x21a015c00d005a 0x1b9c1a780071036 0x18b403881a109d6 0x159c10582a2805b)) (q (w 0x1a043428683006b 0xd4c01087410cde 0x1a0c01a864e80ef 0xd633786810d0a) (w 0x16bc205812f0a31 0xd0c23b83e7006a 0xdcc025843900ee 0x4dc015822b005a)))) (q (q (q (w 0x5fc1a9845100ae 0x5bc3b481d702e6 0xd64005800102e2 0x3b436180c30156) (w 0x604b80eb01ce 0xe2c18c80310071 0x7fc0c281db00ae 0x3ac00081470f02)) (q (w 0x1e0c18c40018d86 0x5b4084810b030a 0x1d40a380bb017e 0x16c01280a08017) (w 0xe8c1cb83bb002a 0x51c005871100ea 0x544308318802b 0x40a3800b095a))) (q (q (w 0x86c194873c8017 0x6141cc80c0802b 0x44c39d40258016 0xac3a381d08057) (w 0x2c07380250e1a 0x1743774025830a 0x1e943b780808063 0x614012805703e2)) (q (w 0x12ac0028056804b 0x1601284ad03e2 0x83407181a51039 0x1f402640258002) (w 0x2e005879500f6 0x2543ef80070dd9 0x9400580e300fa 0x114402b80050002))))) (q (q (q (q (w 0x86c0768030800b 0x2e0f8809f020e 0x3b407380e10029 0x1bb40058111042e) (w 0x30c05a8705000e 0x1405d8001017e 0x68442d400180ae 0x1624887e70dca)) (q (w 0x2e30980070c05 0x141200ac01d0b75 0x46c18383fd0312 0x5c00885dc804b) (w 0x9402b80230036 0x58c03782748023 0x2341fe801108ee 0x106c1bb83648023))) (q (q (w 0xd4401e40178432 0x5c12781d101ee 0x46423b847305ea 0x7ec0c483fd0226) (w 0x8a008c0270022 0xc31180178002 0x9621d88328037 0x186430f855b0af6)) (q (w 0x18a013c62b0b36 0xc63f386e502f2 0x19201ac3b50fdd 0x34c38340398176) (w 0x51c12681cc807b 0x8ec094817f030a 0x12e35d8735091e 0x17dc0f4851d00d9)))) (q (q (q (w 0x7fc0b781270106 0x19424881e303d6 0x2ec07280ed01ce 0x12e01e804b063a) (w 0x1d401c848f021d 0x30c016404d828e 0xd40ac402d8156 0x734010851f0a52)) (q (w 0xa40188049031e 0xb4071809903ba 0xf402680450922 0x26a006c129001a) (w 0x3401680e300ca 0x3b407280e7009a 0x5cc0c1818503fe 0x3601e80230096))) (q (q (w 0x4a41ce80390135 0x17a014c0e702de 0x64c1d0801900ce 0x1c40f781eb01d6) (w 0x3b404d80130052 0x4a41ce812701ce 0x1e04025804502de 0x70429b845c8033)) (q (w 0xed4009870d000a 0xe64400809b037a 0x7c07680eb0922 0x4a41ce80890032) (w 0x340b78781024e 0x262002c0230096 0x31403d400d84a2 0x30c010828f0126))))))))) (q (q (q (q (q (q (w 0x4e01180050016 0x78c23084fb0849 0x13f406c827f046a 0x32c1fb8009009e) (w 0x124c291823300a6 0x13b43de825305ae 0xc8404e84f709d6 0x6441a58531054e)) (q (w 0x16642ac808f062a 0x39407585790c0a 0x4c1e582f702c2 0x181c309832b0186) (w 0x180400585fb0bae 0xe7c01180050042 0x6bc160882e8013 0x4e21d857b038e))) (q (q (w 0x108c1fa80fd037d 0x1ec417f806b00a6 0x121425c86f5014a 0x1b0427b84eb0466) (w 0x156c15383710f7a 0x185407680eb0c3e 0x15ec0e3808f0bb6 0x39c181801981ce)) (q (w 0x187a00fc021008a 0xa62ad80210a02 0x7e004839f003d 0x401e827109e5) (w 0x18241b386730752 0x1ff42fb80e5000e 0x45c1cb811d01b6 0xe6c11382250236)))) (q (q (q (w 0x84147862102c2 0x3a018c091005b 0xb40de400f805a 0xb601680c8806b) (w 0x38a01cc28f0041 0x1c8403884e10422 0x5a411780708093 0x30c038404b83fe)) (q (w 0x12601c804b0092 0x30c01880650131 0x5fc0ff814500e2 0x4024816f02e2) (w 0x187a018c61f0072 0x142018c031002e 0x1c44007402b8056 0x3e0a380b30f0e))) (q (q (w 0x15ec311811f0c4d 0x20a201cc0210c3e 0x8c4123404983da 0x15c03780450c46) (w 0x187c073857b0097 0x62026c02101da 0x84022808f005e 0xc14073827b0af6)) (q (w 0x96419f861c8033 0x204c0a183cd04a6 0x1cc09383e708de 0x18940b787330832) (w 0x12cc02484eb102e 0x3940fc855b0052 0x6400a870d01d6 0x15ec0c28021051e))))) (q (q (q (q (w 0x39c13d83690022 0x46182804d060a 0x9ec00886fb0051 0xc1407580e70c3e) (w 0x12a008c30501da 0xdbc27586f5004e 0xa9c315859b0696 0xa3c2bd861f0ab6)) (q (w 0x4407680e50042 0x4618280eb01ce 0x6143c0813900c1 0xc14008801701ce) (w 0xac002806e802b 0x1c343c080010e6e 0x4400b8015006a 0x16182818501ce))) (q (q (w 0xfc00580c3006d 0x17e417b8305003a 0x124402c4011800a 0x1407682f700de) (w 0xea00ac045060a 0x17e400887e50012 0x2600a8305000a 0x15c2cc80250c25)) (q (w 0x3ac2ac80e50042 0x141c280ed0c0a 0x180a004c009060a 0xf3409e8259045e) (w 0x18341f3837f079e 0x10e439987b70f1e 0x71c1b886c109d6 0x15c020860b008e)))) (q (q (q (w 0x18140758559054e 0x7c41c2802101da 0x142fc82f7007e 0x6d4002c009060a) (w 0x1a2004c5b901da 0x240f884ab00ca 0x462dc85f90186 0x3ac00881eb05dd)) (q (w 0x142dc85f9003a 0x5600080028023 0x5fc25940118022 0x3b407380388033) (w 0x16ec0028451004b 0x2a008c011004f 0x1be2005c0030002 0x45404283e7008e))) (q (q (w 0x1e942ac860502e6 0x183c00e80eb01da 0x2c0f880050b72 0x9c00a8011004e) (w 0x71c04780bc8017 0x6c073857b05e2 0x114001808b003e 0x8c00286270bf2)) (q (w 0x5ec00c40118016 0x5ac0e840158bf2 0x6a00cc1130ec6 0x71c04780bd01be) (w 0x12cc073857b05e2 0x11400180150032 0x8c00286270bf2 0xcc10140158016)))))) (q (q (q (q (w 0x540fc8011000a 0x10c21c82428033 0x60c2ad80ed0c3e 0xc2bd81c70032) (w 0x4400286270bf2 0x39c0058023002a 0x4c31540118006 0xc07380030022)) (q (w 0xa3c00684e08027 0x4c01e80c30042 0x30c007800b0006 0x4400480130006) (w 0x98c04380f88013 0x1c41d0808f062a 0x3941a9800900aa 0x4407580e701da))) (q (q (w 0xa3c0058003008a 0x2603780050042 0xe84047831505d1 0xf4270400b80aa) (w 0x27433a82c90186 0x16ac2c480070696 0x8414782310d32 0x11400b80e501ce)) (q (w 0x482003c0090002 0x124401083710df6 0x30c01e84e10592 0x39407380070016) (w 0xa3c0768353002e 0x11407580050042 0xb2000c0090002 0x40184007802e)))) (q (q (w 0xc0768009000e 0xedc18f86b88003 0x8c00e87a502e6 0x15641c280050c1e) (w 0x16e4076860501d6 0x140da80010c16 0xe00085b901da 0x3b400180410369)) (w 0x600280010b72 0x16ec00280090049 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h27 h31 h55 h59 h60 h61 h80 h91 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have good : Claims4 f s1864909 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 (R u80 Z1649 80) 96),Z2804,(R Z4023 u23 23)⟩,⟨Z460,(R u98 Z1932 98),Z3323,Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2195 u47 47) u59 59),Z3786,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1215,Z2511,Z3929,Z1215⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1737 98),Z2920,(R Z4058 u29 29)⟩,⟨(R Z586 u16 16),Z2016,Z3458,Z4162⟩,⟨Z917,(R u60 Z2243 60),Z3832,Z917⟩,⟨(R u18 Z1306 18),Z2597,Z3949,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1802 34),Z2997,Z4095⟩,⟨Z659,Z2054,Z3632,Z659⟩,⟨Z1051,(R (R Z2328 u111 111) u125 125),Z3874,Z1051⟩,⟨Z1394,Z2666,(R Z3969 u15 15),Z1394⟩⟩,⟨⟨Z365,Z1880,Z3195,Z4115⟩,⟨(R u80 Z751 80),Z2114,Z3735,(R u80 Z751 80)⟩,⟨(R u82 Z1109 82),Z2374,Z3906,(R u82 Z1109 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3993,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1668 1) 34),(R (R Z2881 u55 55) u64 64),(R Z4027 u23 23)⟩,⟨Z512,(R u98 Z1942 98),Z3335,Z4140⟩,⟨(R u82 (R u65 Z864 65) 82),(R u123 Z2206 123),Z3801,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1223 96),Z2537,Z3934,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R Z1745 u66 66) 98),(R (R Z2938 u59 59) u61 61),(R Z4062 u29 29)⟩,⟨(R Z591 u16 16),Z2021,Z3495,(R Z591 u16 16)⟩,⟨Z962,(R Z2275 u124 124),Z3840,Z962⟩,⟨(R u82 Z1323 82),(R u123 Z2629 123),Z3954,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R Z3013 u124 124),Z4102⟩,⟨Z666,Z2064,Z3670,Z666⟩,⟨Z1065,Z2339,Z3878,Z1065⟩,⟨(R u60 Z1410 60),(R Z2699 u124 124),(R Z3973 u15 15),(R u60 Z1410 60)⟩⟩,⟨⟨Z406,Z1893,(R (R Z3199 u61 61) u64 64),Z4120⟩,⟨(R u80 Z810 80),(R u98 Z2145 98),Z3756,(R u80 Z810 80)⟩,⟨Z1156,Z2435,Z3913,Z1156⟩,⟨(R (R Z1521 u29 29) u32 32),Z2755,Z3998,(R (R Z1521 u29 29) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1694 65) 98),Z2898,(R Z4031 u23 23)⟩,⟨(R u27 Z528 27),(R (R Z1979 u47 47) u55 55),Z3397,Z4148⟩,⟨(R u82 Z903 82),Z2228,Z3808,(R u82 Z903 82)⟩,⟨(R u27 Z1251 27),(R u34 (R u18 Z2557 18) 34),Z3939,(R u27 Z1251 27)⟩⟩,⟨⟨Z158,Z1763,Z2947,Z4082⟩,⟨(R (R Z639 u15 15) u29 29),Z2031,Z3524,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z997 82),(R (R Z2300 u47 47) u61 61),Z3860,(R u82 Z997 82)⟩,⟨Z1337,(R u123 Z2640 123),Z3958,Z1337⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1840 98),(R u127 (R u123 Z3061 123) 127),Z4106⟩,⟨Z677,Z2071,Z3683,Z677⟩,⟨Z1072,Z2356,Z3896,Z1072⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z2724 u55 55) u61 61),(R Z3977 u15 15),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z1901,(R (R Z3224 u125 125) u128 128),Z4125⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z2154 98),Z3761,(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3918,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1530 96),Z2781,Z4007,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),(R Z4053 u29 29)⟩,⟨(R Z561 u91 91),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3439,Z4157⟩,⟨(R u82 Z910 82),Z2236,Z3828,(R u82 Z910 82)⟩,⟨(R Z1282 u91 91),(R u98 (R u82 Z2583 82) 98),(R Z3943 u23 23),(R Z1282 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1790,Z2965,Z4090⟩,⟨Z654,Z2043,Z3579,Z654⟩,⟨(R u82 Z1009 82),Z2320,Z3864,(R u82 Z1009 82)⟩,⟨(R u31 (R u27 Z1347 27) 31),Z2653,(R (R Z3963 u15 15) u23 23),(R u31 (R u27 Z1347 27) 31)⟩⟩,⟨⟨(R (R (R u7 Z326 7) u15 15) u23 23),Z1866,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4110⟩,⟨(R Z695 u16 16),Z2083,Z3719,(R Z695 u16 16)⟩,⟨(R u18 Z1087 18),Z2363,(R Z3900 u23 23),(R u18 Z1087 18)⟩,⟨Z1490,Z2736,(R Z3982 u23 23),Z1490⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1910 34),Z3317,Z4129⟩,⟨(R u96 (R u80 Z823 80) 96),Z2166,Z3765,(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1203 u23 23) u32 32),(R u80 Z2479 80),(R Z3922 u23 23),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u96 Z1539 96),Z2788,(R (R Z4018 u23 23) u29 29),(R u96 Z1539 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2805,(R Z4024 u23 23)⟩,⟨Z471,(R u98 Z1936 98),Z3325,Z4136⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2196 u47 47) u59 59),Z3787,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1216 96),Z2512,Z3930,(R u96 Z1216 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u98 Z1739 98),Z2922,(R Z4059 u29 29)⟩,⟨(R Z587 u16 16),Z2017,Z3488,Z4166⟩,⟨(R Z940 u23 23),Z2250,Z3833,(R Z940 u23 23)⟩,⟨(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3950,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1813 34),Z2998,Z4096⟩,⟨Z660,Z2056,Z3639,Z660⟩,⟨Z1058,Z2329,Z3875,Z1058⟩,⟨(R u27 Z1397 27),Z2679,(R Z3970 u15 15),(R u27 Z1397 27)⟩⟩,⟨⟨Z366,Z1881,Z3196,Z4117⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2115,Z3737,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2375,Z3907,(R u82 Z1113 82)⟩,⟨Z1500,(R Z2751 u125 125),Z3994,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R u27 Z515 27),(R u98 Z1943 98),Z3341,Z4142⟩,⟨(R u82 (R u65 Z866 65) 82),(R u123 Z2216 123),Z3803,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1226 96),Z2538,Z3935,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1746,(R u123 Z2940 123),(R Z4064 u29 29)⟩,⟨Z618,Z2027,Z3496,Z618⟩,⟨(R Z967 u91 91),Z2276,Z3854,(R Z967 u91 91)⟩,⟨(R u82 Z1325 82),Z2630,Z3955,(R u82 Z1325 82)⟩⟩,⟨⟨Z249,(R u98 Z1836 98),(R Z3015 u124 124),Z4103⟩,⟨Z669,Z2065,Z3672,Z669⟩,⟨Z1069,Z2345,Z3879,Z1069⟩,⟨(R u60 Z1414 60),Z2700,(R Z3974 u15 15),(R u60 Z1414 60)⟩⟩,⟨⟨(R u1 Z415 1),Z1894,(R (R Z3200 u61 61) u64 64),Z4121⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z2148 98),Z3758,(R u96 (R u80 Z811 80) 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2456 u47 47) u64 64),Z3914,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1527 96),Z2761,Z3999,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1695 65) 98),Z2901,(R Z4033 u23 23)⟩,⟨(R u27 Z532 27),(R (R Z2005 u111 111) u119 119),Z3399,Z4152⟩,⟨(R u82 Z906 82),(R u60 Z2229 60),Z3823,(R u82 Z906 82)⟩,⟨(R Z1260 u29 29),(R u34 (R u18 Z2560 18) 34),(R Z3940 u15 15),(R Z1260 u29 29)⟩⟩,⟨⟨Z159,Z1764,(R u123 Z2953 123),Z4084⟩,⟨(R (R Z644 u15 15) u29 29),Z2039,Z3528,(R (R Z644 u15 15) u29 29)⟩,⟨(R u82 Z998 82),(R (R Z2302 u47 47) u61 61),Z3861,(R u82 Z998 82)⟩,⟨(R u31 (R u27 Z1342 27) 31),(R Z2643 u119 119),Z3960,(R u31 (R u27 Z1342 27) 31)⟩⟩,⟨⟨(R u7 Z304 7),Z1852,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4107⟩,⟨Z690,Z2076,Z3686,Z690⟩,⟨Z1074,Z2357,(R Z3897 u15 15),Z1074⟩,⟨Z1478,(R (R Z2726 u55 55) u61 61),(R Z3978 u15 15),Z1478⟩⟩,⟨⟨(R u65 Z440 65),Z1903,(R (R Z3225 u125 125) u128 128),Z4126⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z2157 98),Z3762,(R u96 (R u80 Z819 80) 96)⟩,⟨Z1182,(R (R Z2461 u16 16) u64 64),(R Z3919 u15 15),Z1182⟩,⟨Z1533,Z2782,Z4008,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1732 98),(R (R Z2909 u119 119) u128 128),(R Z4054 u29 29)⟩,⟨(R Z562 u91 91),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3445,Z4158⟩,⟨(R u82 Z912 82),(R u60 Z2239 60),Z3829,(R u82 Z912 82)⟩,⟨(R Z1285 u91 91),(R u98 (R u82 Z2586 82) 98),(R Z3945 u29 29),(R Z1285 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1791,(R u60 Z2966 60),Z4092⟩,⟨Z656,Z2045,Z3601,Z656⟩,⟨(R u82 Z1011 82),(R (R Z2323 u111 111) u125 125),Z3866,(R u82 Z1011 82)⟩,⟨(R u31 (R u27 Z1352 27) 31),(R u60 Z2655 60),(R (R Z3965 u15 15) u29 29),(R u31 (R u27 Z1352 27) 31)⟩⟩,⟨⟨Z353,Z1867,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4111⟩,⟨(R Z697 u16 16),Z2096,Z3721,(R Z697 u16 16)⟩,⟨Z1100,Z2365,(R Z3902 u29 29),Z1100⟩,⟨(R (R Z1495 u95 95) u125 125),Z2745,(R Z3985 u29 29),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1916 34),Z3318,Z4130⟩,⟨(R u80 Z825 80),Z2170,Z3773,(R u80 Z825 80)⟩,⟨(R u96 Z1210 96),(R (R Z2482 u111 111) u128 128),(R Z3924 u29 29),(R u96 Z1210 96)⟩,⟨(R u96 Z1541 96),Z2793,(R Z4020 u23 23),(R u96 Z1541 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u34 (R u1 Z1663 1) 34),Z2859,(R Z4025 u23 23)⟩,⟨Z472,(R u98 Z1937 98),Z3327,Z4137⟩,⟨(R u82 (R u65 Z859 65) 82),(R u123 Z2199 123),Z3789,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1217 96),Z2513,Z3931,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),(R Z4060 u29 29)⟩,⟨(R Z588 u16 16),Z2019,Z3489,(R Z588 u16 16)⟩,⟨Z949,Z2254,Z3837,Z949⟩,⟨(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),Z3951,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1815 34),Z3001,Z4097⟩,⟨Z663,Z2059,Z3641,Z663⟩,⟨Z1063,Z2332,Z3876,Z1063⟩,⟨(R u27 Z1402 27),Z2680,(R Z3971 u15 15),(R u27 Z1402 27)⟩⟩,⟨⟨Z372,Z1886,Z3197,Z4118⟩,⟨(R u96 (R u80 Z806 80) 96),(R u34 Z2125 34),Z3738,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u82 Z1115 82),Z2377,Z3908,(R u82 Z1115 82)⟩,⟨Z1519,(R (R Z2752 u119 119) u125 125),Z3996,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2884 u55 55) u64 64),(R Z4029 u23 23)⟩,⟨(R u27 Z520 27),(R u98 Z1948 98),Z3384,Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2218 u111 111),Z3805,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1231,Z2539,Z3936,Z1231⟩⟩,⟨⟨(R Z139 u71 71),Z1751,(R u123 Z2941 123),Z4080⟩,⟨Z625,Z2028,Z3505,Z625⟩,⟨(R u18 Z983 18),(R (R Z2297 u47 47) u61 61),Z3858,(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),(R u123 Z2635 123),Z3956,(R u82 Z1329 82)⟩⟩,⟨⟨Z261,(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),Z4104⟩,⟨Z671,Z2067,Z3675,Z671⟩,⟨Z1070,Z2348,Z3881,Z1070⟩,⟨(R u96 Z1432 96),(R (R Z2721 u55 55) u61 61),(R Z3975 u15 15),(R u96 Z1432 96)⟩⟩,⟨⟨(R u1 Z417 1),Z1898,(R (R Z3201 u61 61) u64 64),Z4123⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z2151 98),Z3759,(R u96 (R u80 Z813 80) 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3915,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1528 96),Z2767,Z4000,(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),Z2904,(R Z4051 u29 29)⟩,⟨Z551,(R (R Z2006 u71 71) u111 111),Z3436,Z4153⟩,⟨(R u82 Z907 82),Z2230,Z3826,(R u82 Z907 82)⟩,⟨Z1268,(R u34 (R u18 Z2561 18) 34),Z3941,Z1268⟩⟩,⟨⟨(R Z193 u66 66),Z1769,(R u123 Z2954 123),Z4085⟩,⟨Z647,Z2040,Z3546,Z647⟩,⟨(R u82 Z1000 82),Z2309,Z3862,(R u82 Z1000 82)⟩,⟨(R u27 Z1344 27),Z2647,(R Z3961 u15 15),(R u27 Z1344 27)⟩⟩,⟨⟨(R u7 Z307 7),Z1854,(R u60 Z3085 60),Z4108⟩,⟨Z691,Z2077,Z3716,Z691⟩,⟨(R u18 Z1077 18),Z2358,Z3898,(R u18 Z1077 18)⟩,⟨Z1479,Z2732,(R Z3980 u15 15),Z1479⟩⟩,⟨⟨(R u65 Z443 65),Z1904,(R (R Z3226 u125 125) u128 128),Z4127⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z2160 98),Z3763,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1198,(R u80 Z2474 80),Z3920,Z1198⟩,⟨Z1535,Z2783,Z4012,Z1535⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),(R Z4055 u29 29)⟩,⟨(R Z563 u91 91),Z2011,Z3446,Z4159⟩,⟨(R u82 Z914 82),Z2241,Z3830,(R u82 Z914 82)⟩,⟨Z1288,(R u98 (R u82 Z2587 82) 98),Z3947,Z1288⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1796,(R u60 Z2977 60),Z4093⟩,⟨Z657,Z2047,Z3613,Z657⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z3868,Z1023⟩,⟨(R u31 (R u27 Z1358 27) 31),(R u60 Z2664 60),(R Z3967 u15 15),(R u31 (R u27 Z1358 27) 31)⟩⟩,⟨⟨(R u7 Z356 7),Z1872,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4113⟩,⟨(R u80 Z701 80),Z2102,Z3722,(R u80 Z701 80)⟩,⟨(R u82 Z1103 82),Z2367,Z3904,(R u82 Z1103 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z3986 u29 29),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1918 34),Z3319,Z4132⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2191 u47 47) u59 59),Z3774,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1212,Z2488,Z3927,Z1212⟩,⟨(R u96 (R u80 Z1644 80) 96),Z2794,(R Z4021 u23 23),(R u96 (R u80 Z1644 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),(R Z4026 u23 23)⟩,⟨(R Z507 u66 66),(R u98 Z1938 98),Z3328,Z4138⟩,⟨(R u82 (R u65 Z862 65) 82),(R u123 Z2204 123),Z3791,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1222 96),Z2525,Z3933,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),(R Z4061 u29 29)⟩,⟨(R Z590 u16 16),Z2020,Z3491,(R Z590 u16 16)⟩,⟨Z950,(R Z2273 u124 124),Z3839,Z950⟩,⟨(R u82 Z1322 82),(R (R Z2620 u55 55) u59 59),Z3952,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1826 98),Z3010,Z4098⟩,⟨Z664,Z2063,Z3647,Z664⟩,⟨Z1064,Z2333,Z3877,Z1064⟩,⟨(R u60 (R u27 Z1404 27) 60),(R Z2697 u124 124),(R Z3972 u15 15),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R Z379 u16 16),Z1892,(R (R Z3198 u61 61) u64 64),Z4119⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z2134 34),Z3739,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u82 Z1120 82),Z2381,Z3909,(R u82 Z1120 82)⟩,⟨Z1520,Z2753,Z3997,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1692 65) 98),Z2897,(R Z4030 u23 23)⟩,⟨(R u27 Z522 27),Z1958,Z3385,Z4144⟩,⟨(R u82 Z902 82),Z2223,Z3806,(R u82 Z902 82)⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),Z3937,Z1235⟩⟩,⟨⟨Z146,Z1752,(R u123 Z2942 123),Z4081⟩,⟨Z627,Z2030,Z3517,Z627⟩,⟨(R u18 Z985 18),(R (R Z2299 u47 47) u61 61),Z3859,(R u18 Z985 18)⟩,⟨(R u82 Z1332 82),Z2636,Z3957,(R u82 Z1332 82)⟩⟩,⟨⟨Z262,(R u98 Z1839 98),(R u127 (R u123 Z3056 123) 127),Z4105⟩,⟨Z676,Z2070,Z3680,Z676⟩,⟨Z1071,Z2349,Z3895,Z1071⟩,⟨(R u96 Z1437 96),(R (R Z2722 u55 55) u61 61),(R Z3976 u15 15),(R u96 Z1437 96)⟩⟩,⟨⟨(R u1 Z424 1),Z1900,Z3223,Z4124⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z2152 98),Z3760,(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3917,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1529 96),Z2768,Z4006,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1730 98),(R (R Z2906 u119 119) u128 128),(R Z4052 u29 29)⟩,⟨Z556,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3437,Z4155⟩,⟨(R u82 Z909 82),(R u60 Z2233 60),Z3827,(R u82 Z909 82)⟩,⟨Z1280,(R u98 (R u82 Z2577 82) 98),Z3942,Z1280⟩⟩,⟨⟨(R u1 Z199 1),Z1789,(R Z2963 u125 125),Z4086⟩,⟨Z648,Z2042,Z3559,Z648⟩,⟨(R u82 Z1008 82),Z2311,Z3863,(R u82 Z1008 82)⟩,⟨(R u31 (R u27 Z1346 27) 31),(R u60 Z2652 60),(R Z3962 u15 15),(R u31 (R u27 Z1346 27) 31)⟩⟩,⟨⟨(R (R (R u7 Z321 7) u15 15) u23 23),Z1860,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4109⟩,⟨(R Z694 u16 16),Z2080,Z3718,(R Z694 u16 16)⟩,⟨(R u18 Z1081 18),Z2361,Z3899,(R u18 Z1081 18)⟩,⟨Z1481,Z2733,(R Z3981 u23 23),Z1481⟩⟩,⟨⟨(R u65 Z446 65),Z1905,(R (R Z3227 u125 125) u128 128),Z4128⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z2163 98),Z3764,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1201,(R u80 Z2476 80),Z3921,Z1201⟩,⟨Z1536,Z2787,Z4016,Z1536⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),Z2912,(R Z4056 u29 29)⟩,⟨Z569,Z2014,Z3456,Z4161⟩,⟨(R u82 (R Z916 u66 66) 82),(R u60 Z2242 60),Z3831,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1297 18),Z2594,Z3948,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1799,(R u60 Z2978 60),Z4094⟩,⟨Z658,Z2051,Z3620,Z658⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2326 u111 111) u125 125),Z3873,(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R u27 Z1365 27) u59 59),(R u60 Z2665 60),(R Z3968 u15 15),(R (R u27 Z1365 27) u59 59)⟩⟩,⟨⟨(R u7 Z357 7),Z1874,Z3177,Z4114⟩,⟨Z722,Z2112,Z3733,Z722⟩,⟨(R u82 Z1107 82),Z2369,Z3905,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3992,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),Z1929,Z3321,Z4134⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2193 u47 47) u59 59),Z3784,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1213 96),Z2499,Z3928,(R u96 Z1213 96)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z2802,(R Z4022 u23 23),(R u96 (R u80 Z1646 80) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
