import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 133056611369066) (lf 548875) (lf 548875)) (lf 12684992683) (lf 14430134423) (lf 3408193)) (node (lf 1204243) (lf 12685058227) (lf 128658297348258) (lf 3539315)) (node (lf 102814874558611) (lf 630857) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 1482915) (lf 13758980237) (lf 8658067569) (lf 113261912113206))) (node (node (lf 11208302727) (lf 11879702699) (lf 2040009) (lf 3490127)) (node (lf 29139004497941) (lf 100617327796375) (lf 127558852821158) (lf 3383707)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 132507057856689) (lf 117658348077086)) (node (lf 127005875314855) (lf 62127843434573) (lf 3514795) (lf 131953878499386))) (node (node (lf 2885902347) (lf 132503030849709) (lf 990912328639266970) (lf 3514795)) (node (lf 47830836371463) (lf 12550824107) (lf 132506789404873) (lf 119856431841296)) (node (lf 18144022470681) (lf 1908937) (lf 134156727894226) (lf 13825064995)) (node (lf 12416589993) (lf 118211795902611) (lf 3195173) (lf 126457662455886))) (node (node (lf 5301854225) (lf 133602945179827) (lf 14832738461) (lf 3457387)) (node (lf 10805780617) (lf 1532087) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 10805813401) (lf 120410282221707) (lf 2039929) (lf 1335420)) (node (lf 129204361732267) (lf 16443416787) (lf 3162419) (lf 128657491050586)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 1761493) (lf 3547567)) (node (lf 5570224147) (lf 16443220149) (lf 860261) (lf 3408249)) (node (lf 120409073885339) (lf 1745101) (lf 130307900154029) (lf 128653330300956)) (node (lf 98967590600866) (lf 1062970472097464460) (lf 1056881) (lf 126456051843126))) (node (node (lf 13356032135) (lf 1450033) (lf 1117010369560772760) (lf 3408215)) (node (lf 1237015) (lf 136901614297257) (lf 66528037642343) (lf 3506559)) (node (lf 18144022454295) (lf 127007486173319) (lf 16175136944) (lf 128653464518686)) (node (lf 127005875298439) (lf 1728595) (lf 3375385) (lf 13825065027))) (node (node (lf 11476770955) (lf 132503030800529) (lf 1810525) (lf 3342691)) (node (lf 118207768879251) (lf 846779546229620890) (lf 136905372803273) (lf 131951059927056)) (node (lf 2214846489) (lf 50033081294923) (lf 2007157) (lf 14630469667)) (node (lf 15637881001) (lf 120410953375891) (lf 3162407) (lf 136353267253326))) (node (node (lf 5301985291) (lf 133602945163411) (lf 6376087583) (lf 3309933)) (node (lf 32437673631771) (lf 1499295) (lf 129207851638955) (lf 131951596797976)) (node (lf 319523) (lf 129206509461643) (lf 206716776947816) (lf 113261375242286)) (node (lf 129204361715851) (lf 16443482325) (lf 3424567) (lf 14630748250)))) (node (node (node (node (lf 89070240874630) (lf 16644014200) (lf 89070240874630) (lf 89070240874630)) (lf 15906218125) (lf 2040023) (lf 3293509)) (node (lf 14161191059) (lf 1396146124410372118) (lf 57731273482279) (lf 3187075)) (node (lf 120409073868947) (lf 56630687948871) (lf 1974385) (lf 10469998620)) (node (lf 30239724199943) (lf 6375989319) (lf 3227907) (lf 12214829110))) (node (node (lf 40133852274697) (lf 3288719377) (lf 12765570287955625001034) (lf 3539287)) (node (lf 30238650343447) (lf 1531963) (lf 66527500754985) (lf 86871082516496)) (node (lf 2080595991) (lf 1035941177416278150) (lf 64329148555315) (lf 10604216350)) (node (lf 1384489) (lf 63228026216531) (lf 3277083) (lf 15435874371))) (node (node (lf 13624500363) (lf 63225610018867) (lf 68725718491165) (lf 3457383)) (node (lf 118209782145171) (lf 4094124061) (lf 1117020816129196200) (lf 85772107743256)) (node (lf 2214830097) (lf 58829174300683) (lf 68727597867093) (lf 15704342563)) (node (lf 58827026571307) (lf 1089988771796639890) (lf 3244331) (lf 126458199326806))) (node (node (lf 5301985311) (lf 8929043885775664726162) (lf 1810593) (lf 3441009)) (node (lf 50029859659795) (lf 175930450870320) (lf 129207784521898) (lf 86871887822876)) (node (lf 1368227) (lf 1053962173263995018) (lf 68727329366077) (lf 126455514972206)) (node (lf 1417261) (lf 52232641470487) (lf 3359035) (lf 16643981413)))) (node (node (node (lf 319495) (lf 3288719399) (lf 16711868569) (lf 3260747)) (node (lf 14161240211) (lf 1396146124410372118) (lf 1612345298024710182) (lf 3416479)) (node (lf 1286173) (lf 118211393167559) (lf 13577380161132188991568) (lf 100066161770526)) (node (lf 88859811084653856798556166) (lf 13893189830) (lf 3326211) (lf 119859250413626))) (node (node (lf 1138699) (lf 3288670225) (lf 121510733439179) (lf 3490139)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 108807456308923179341512744) (lf 102264245534736)) (node (lf 88521357615255) (lf 7047028807) (lf 1666395641519816754) (lf 12215148598)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 3440927) (lf 1015875))) (node (node (lf 2080514059) (lf 63225878470707) (lf 14832853149) (lf 3342697)) (node (lf 6715326495144419672198) (lf 68723570860061) (lf 58830516477995) (lf 100065759117336)) (node (lf 88521357598865) (lf 120410416455883) (lf 136905641320661) (lf 16241680498)) (node (lf 58827831861259) (lf 7852499029) (lf 3440943) (lf 136353804124246))) (node (node (lf 87970662154376) (lf 7852171315) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 85232590831888008332066826) (lf 581699) (lf 68726792478765) (lf 100066027552796)) (node (lf 368681) (lf 6241787981) (lf 14020102025498287898684) (lf 136351119769646)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3506491) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 14430036119) (lf 3440961)) (node (lf 1812111379) (lf 12148170901) (lf 133056343859362) (lf 3342709)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 119857237147676)) (node (lf 1417385) (lf 15906611405) (lf 1056893) (lf 117659958689846))) (node (node (lf 13355786375) (lf 11879702695) (lf 1646745) (lf 3277139)) (node (lf 46731190542357) (lf 12282290327) (lf 127558852591782) (lf 3408255)) (node (lf 8117414157133615939732) (lf 127007083520135) (lf 16175169768) (lf 119857371365406)) (node (lf 127004935774343) (lf 62127843434569) (lf 3547567) (lf 133053390143546))) (node (node (lf 5033385995) (lf 132503030849705) (lf 120960977617050) (lf 3162467)) (node (lf 47832447049751) (lf 12550824091) (lf 132506789404841) (lf 9664503824)) (node (lf 18144022470673) (lf 1646729) (lf 134156727894194) (lf 13825761358)) (node (lf 11879653513) (lf 133605361361107) (lf 3260709) (lf 128656685744206))) (node (node (lf 5301985297) (lf 133603213615283) (lf 995415378645057692) (lf 3539307)) (node (lf 12416393353) (lf 1532079) (lf 130307900334283) (lf 119856968712216)) (node (lf 10805813393) (lf 129206375243915) (lf 1693423836756607080) (lf 100067235512366)) (node (lf 129205167038635) (lf 14295916693) (lf 3277107) (lf 131956025983066)))) (node (node (node (node (lf 1204363) (lf 16107143280) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 16711868629) (lf 3178821)) (node (lf 3422773267) (lf 16443154581) (lf 893029) (lf 3424633)) (node (lf 120407194820755) (lf 14228750536) (lf 132507057627309) (lf 131951865233436)) (node (lf 1368103) (lf 1695823) (lf 3162371) (lf 128655075131446))) (node (node (lf 891803995751907463) (lf 3288719405) (lf 1794139) (lf 3424599)) (node (lf 17044108140563) (lf 833265998702641304) (lf 62129454243913) (lf 3539327)) (node (lf 2214846491) (lf 127008023044231) (lf 132506990739632) (lf 131951999451166)) (node (lf 6715398561535624495238) (lf 50033618231379) (lf 3424537) (lf 14362001475))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 68725718605909) (lf 3359079)) (node (lf 87421443301511) (lf 1548349) (lf 136905372803241) (lf 133050571571216)) (node (lf 2214846481) (lf 58829174317131) (lf 68727597867123) (lf 14631067738)) (node (lf 15637749897) (lf 133605092909203) (lf 3211559) (lf 13825441870))) (node (node (lf 3154370567) (lf 133603213598867) (lf 6376054863) (lf 3342701)) (node (lf 50029859676187) (lf 1433759) (lf 129758144512202) (lf 133051108442136)) (node (lf 352291) (lf 129207314768011) (lf 16712114409) (lf 117659421818926)) (node (lf 129205167022219) (lf 16443416725) (lf 3473719) (lf 15435874405)))) (node (node (node (lf 1105927) (lf 1433647) (lf 1761433) (lf 3342661)) (node (lf 10403111059) (lf 170427993702438) (lf 1612345848116297798) (lf 3219847)) (node (lf 120409073868939) (lf 47834057990151) (lf 62129722695761) (lf 10603487262)) (node (lf 56628540203047) (lf 12322848423588720623686) (lf 3260675) (lf 12482797626))) (node (node (lf 110511187435657) (lf 7583703087) (lf 12765570287955625000986) (lf 3359067)) (node (lf 47830836387863) (lf 33539064487979) (lf 57731273269289) (lf 9663963152)) (node (lf 52228882915351) (lf 1035945575462789254) (lf 64329148424243) (lf 11677319203)) (node (lf 3288670247) (lf 50033618214931) (lf 3391773) (lf 15704342595))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 12839352759550854397980) (lf 3506535)) (node (lf 118208171532423) (lf 8389107771) (lf 1117024664621220008) (lf 86871619387416)) (node (lf 2214797329) (lf 58829979607051) (lf 68727597867061) (lf 15704809578)) (node (lf 32438747488267) (lf 1089990970819895442) (lf 3309867) (lf 128657222615126))) (node (node (lf 9961593105863934033926) (lf 8929061900174174208146) (lf 1802400) (lf 3457393)) (node (lf 32437673615371) (lf 175930450870304) (lf 1941613) (lf 10469269532)) (node (lf 1400995) (lf 1679437) (lf 14020102025498824900700) (lf 128654538260526)) (node (lf 4094009387) (lf 47834326425623) (lf 3391803) (lf 1015909)))) (node (node (node (lf 581639) (lf 3154468903) (lf 2040021) (lf 3342667)) (node (lf 14161436819) (lf 12416639155) (lf 128108608643271) (lf 3441021)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 13577380161132188991536) (lf 102265185058846)) (node (lf 88859811120682653817520134) (lf 1695946) (lf 3350935) (lf 12483076154))) (node (node (lf 221195) (lf 7583703081) (lf 121510733439131) (lf 3539291)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 108807751456828358694338600) (lf 9664225296)) (node (lf 10805829787) (lf 1646791) (lf 1666395641519685682) (lf 12482723875)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 3490079) (lf 117661569302606))) (node (node (lf 3154255883) (lf 63225610002451) (lf 121510733455517) (lf 3359083)) (node (lf 7896026202252887867526) (lf 8389107765) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 10805829785) (lf 129206509478091) (lf 136905641320629) (lf 16643981347)) (node (lf 90067113590792198824411146) (lf 7852433429) (lf 3457327) (lf 14362312790))) (node (node (lf 96766755176584) (lf 4094074901) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 85232590957988797898440714) (lf 614467) (lf 68727060930637) (lf 102265050841116)) (node (lf 434217) (lf 7315628109) (lf 1056863) (lf 11677958190)) (node (lf 7315365933) (lf 1540282755446259734) (lf 3522875) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 15704490090) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 118211661586583) (lf 3473729)) (node (lf 1812127763) (lf 16443154611) (lf 133056612294818) (lf 3252619)) (node (lf 102814874558603) (lf 1679561) (lf 132507057873101) (lf 10469810204)) (node (lf 1482921) (lf 14832738445) (lf 8658034801) (lf 119858981978166))) (node (node (lf 11208417415) (lf 11745452199) (lf 2039961) (lf 3342675)) (node (lf 86321931657363) (lf 828762948696850582) (lf 127008761233574) (lf 3441023)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 132506990739632) (lf 10604027934)) (node (lf 127005875364007) (lf 62127843434513) (lf 3383707) (lf 136351925076026))) (node (node (lf 5033517067) (lf 132503030849681) (lf 120960977551514) (lf 3260771)) (node (lf 47832446984199) (lf 12550758555) (lf 136904835915977) (lf 126453501706256)) (node (lf 2214846493) (lf 15638012041) (lf 134156727763122) (lf 14362001443)) (node (lf 15637815465) (lf 133604958691475) (lf 3309861) (lf 131955220676686))) (node (node (lf 3154370571) (lf 133602810945683) (lf 6376087639) (lf 3178861)) (node (lf 6789122479188201341064) (lf 1532063) (lf 130307900334251) (lf 126454038577176)) (node (lf 10805780625) (lf 129207314800843) (lf 1693423836756607080) (lf 102266258800686)) (node (lf 129204227498123) (lf 1810645) (lf 3309875) (lf 133055537627226)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 12684992653) (lf 14430150809) (lf 3195205)) (node (lf 5570256915) (lf 1499191) (lf 958565) (lf 3449251)) (node (lf 120407194820747) (lf 1630279) (lf 130307833036972) (lf 133051376877596)) (node (lf 30239724216359) (lf 44535523139655) (lf 3187075) (lf 131953610063926))) (node (node (lf 13745036271623) (lf 3288719401) (lf 51133398278219) (lf 3473751)) (node (lf 30238247673875) (lf 1116994424628740248) (lf 62129454243881) (lf 83572547584016)) (node (lf 2214846487) (lf 1035945575865450695) (lf 1990771) (lf 133051511095326)) (node (lf 8486322024707362447522) (lf 63227757764691) (lf 3522841) (lf 14630469699))) (node (node (lf 11476885643) (lf 1466419) (lf 68725718605901) (lf 3408231)) (node (lf 118208171548823) (lf 4094124085) (lf 132506789159081) (lf 136349106503696)) (node (lf 18143888220177) (lf 58829979639883) (lf 66528306159669) (lf 15435874339)) (node (lf 1400875) (lf 133605361344659) (lf 3309863) (lf 119861129461846))) (node (node (lf 5301854215) (lf 6863008549520194945170) (lf 6376054815) (lf 3285391)) (node (lf 50031738724379) (lf 102266796621982) (lf 129758144512170) (lf 136349643374616)) (node (lf 417827) (lf 981897982156300426) (lf 16712016057) (lf 119858445107246)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3506487) (lf 15704342629)))) (node (node (node (lf 73735) (lf 26941189349415) (lf 16711868617) (lf 3211591)) (node (lf 12013723795) (lf 170427993702422) (lf 1612345848116297766) (lf 3375485)) (node (lf 6862900449933387776138) (lf 56630687883271) (lf 62129722695729) (lf 10940039198)) (node (lf 56628540137479) (lf 13893189830) (lf 3285391) (lf 113262180548666))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 12765570287955624935450) (lf 3391835)) (node (lf 47830433718279) (lf 33539064487963) (lf 66528037642313) (lf 95667175669776)) (node (lf 6375596059) (lf 1646665) (lf 63228563054643) (lf 11678277678)) (node (lf 7046766631) (lf 63227757748243) (lf 3359007) (lf 16107044931))) (node (node (lf 774704907479523466) (lf 63225475784723) (lf 14832853205) (lf 3539303)) (node (lf 118209782210711) (lf 68723570860085) (lf 1925227) (lf 10200834072)) (node (lf 88521357631633) (lf 99739700883462732043010058) (lf 112434528969722038816768052) (lf 16107044899)) (node (lf 58827831894059) (lf 6241820755) (lf 3326251) (lf 131955757547606))) (node (node (lf 5436088337) (lf 1482805) (lf 1859683) (lf 3482023)) (node (lf 50029859659787) (lf 1441222253529661472) (lf 68727060930667) (lf 10940022812)) (node (lf 1466531) (lf 6241755211) (lf 14020102025498824900668) (lf 131953073193006)) (node (lf 7315234859) (lf 1540282755446358086) (lf 3440955) (lf 128658296356966)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 1745049) (lf 3359055)) (node (lf 7748434236364146507923) (lf 12282388647) (lf 128108608413863) (lf 3539325)) (node (lf 88521223397517) (lf 113812943986823) (lf 13577380161132188794928) (lf 10603749406)) (node (lf 127005338443943) (lf 1695942) (lf 3449251) (lf 126456320278586))) (node (node (lf 352267) (lf 7583703057) (lf 120410684874907) (lf 3342685)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 108807751488355205353373736) (lf 113259361976336)) (node (lf 87971601793174) (lf 15638012103) (lf 1666395090623021106) (lf 12483584058)) (node (lf 11342766217) (lf 120410953392339) (lf 3522847) (lf 119860592590926))) (node (node (lf 2080514055) (lf 92487031301390908245950482) (lf 121510733389981) (lf 3391851)) (node (lf 1261025489527685140) (lf 8389107757) (lf 1630362445917470762) (lf 10201096216)) (node (lf 10805829777) (lf 113813212455051) (lf 134706483601589) (lf 16644333688)) (node (lf 90068884478223274941366282) (lf 1745107) (lf 3522863) (lf 14630559834))) (node (node (lf 96767761850508) (lf 7852236853) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 87421711769739) (lf 680003) (lf 68727060930605) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 25636634718) (lf 102266795671606)) (node (lf 7315234829) (lf 12617996332616565440534) (lf 3350935) (lf 15436054630))))) (node (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 118211594469526) (lf 3522881)) (node (lf 3422740499) (lf 16443187381) (lf 827491) (lf 3375481)) (node (lf 120407060603019) (lf 1745097) (lf 132507057873069) (lf 126454307012636)) (node (lf 1482925) (lf 15906480269) (lf 1056889) (lf 12214640694))) (node (node (lf 13355901063) (lf 96768768688294) (lf 16711753881) (lf 3359063)) (node (lf 954862087250813074) (lf 136901614297269) (lf 1908841) (lf 3473791)) (node (lf 1302559) (lf 118211393151111) (lf 16175169712) (lf 126454441230366)) (node (lf 127005338427527) (lf 62127843418129) (lf 3244303) (lf 12483264570))) (node (node (lf 10403029131) (lf 132503030833297) (lf 120410617757850) (lf 3309923)) (node (lf 87421443301523) (lf 102816351084699) (lf 136904835915945) (lf 128652524994576)) (node (lf 18144022437905) (lf 1663051) (lf 133605831098546) (lf 14362632278)) (node (lf 12416524425) (lf 133605361377491) (lf 3326245) (lf 133054732320846))) (node (node (lf 5301854219) (lf 133603213631667) (lf 6376087631) (lf 3244397)) (node (lf 1269787) (lf 1499311) (lf 130307900137643) (lf 128653061865496)) (node (lf 725166411895472272) (lf 120410416439435) (lf 206716776947828) (lf 11677491246)) (node (lf 129205167055019) (lf 2007253) (lf 3359031) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 16241361010) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 1761481) (lf 3227973)) (node (lf 12013707411) (lf 30239992635415) (lf 1892455) (lf 3539321)) (node (lf 120409073901723) (lf 47834058006599) (lf 131957301805228) (lf 136349911810076)) (node (lf 56628540153895) (lf 5302214727) (lf 3195139) (lf 136351656640566))) (node (node (lf 22541666230281) (lf 62125695688745) (lf 51133398278171) (lf 3490135)) (node (lf 17044108140551) (lf 1116994424628641944) (lf 66527500755017) (lf 85771570872336)) (node (lf 52229017165847) (lf 963883583378350214) (lf 64329148555347) (lf 136350046027806)) (node (lf 8486322021408760414342) (lf 63227623530515) (lf 3244315) (lf 827459))) (node (node (lf 13624369291) (lf 32439284441139) (lf 68725718605853) (lf 3424615)) (node (lf 118208171532435) (lf 4094124077) (lf 1080992019110232232) (lf 9664692240)) (node (lf 2214830105) (lf 50033081278475) (lf 68727329415221) (lf 15436374118)) (node (lf 32438747504683) (lf 981902380739747986) (lf 3162411) (lf 14362124374))) (node (node (lf 5301985287) (lf 8929061901273753084066) (lf 6375989279) (lf 3375473)) (node (lf 32437673615379) (lf 4094042145) (lf 129758144315562) (lf 10201563160)) (node (lf 811043) (lf 1053955576194228362) (lf 136905574121656) (lf 11677769774)) (node (lf 8633913990596238000266) (lf 52232641470535) (lf 3522871) (lf 16107044965)))) (node (node (node (lf 188423) (lf 3288719403) (lf 14430052505) (lf 3342663)) (node (lf 12013756563) (lf 170427993604118) (lf 1612345848116068390) (lf 3391869)) (node (lf 8043618171440365453450) (lf 98530627489893313900199942) (lf 62129454063665) (lf 95668115193886)) (node (lf 88858040197222780681601030) (lf 13893189830) (lf 3293443) (lf 117660227125306))) (node (node (lf 900812294652559497) (lf 7583703085) (lf 12765570287405265141786) (lf 3440987)) (node (lf 47832447000599) (lf 33539064422427) (lf 66528037642281) (lf 100065222246416)) (node (lf 10551960966121102983190) (lf 5436416071) (lf 1666395641519816786) (lf 12214255651)) (node (lf 3288670217) (lf 102157552558725185994768402) (lf 3408159) (lf 16643981379))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 14832853197) (lf 3178857)) (node (lf 118209782145159) (lf 68723570860077) (lf 59930564976683) (lf 95667712540696)) (node (lf 10805829789) (lf 99740291179273090748661770) (lf 112434676557187076642734132) (lf 16107462768)) (node (lf 58827026554891) (lf 7852433491) (lf 3359023) (lf 133055269191766))) (node (node (lf 97317584773261) (lf 4094074931) (lf 63229100089443) (lf 3539313)) (node (lf 50031738740763) (lf 175930450772000) (lf 68726792478797) (lf 95667980976156)) (node (lf 1859747) (lf 7315497035) (lf 14020102025498824769596) (lf 133052584837166)) (node (lf 4094042157) (lf 1540282755446358038) (lf 3473723) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 97318524510375) (lf 16711852185) (lf 3457359)) (node (lf 15944596496403) (lf 12282388631) (lf 127558852821190) (lf 3359103)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 13577380161131920359472) (lf 113260301500446)) (node (lf 100616656707719) (lf 13893189830) (lf 3482023) (lf 128655343566906))) (node (node (lf 614411) (lf 91882494582086001678942224) (lf 120960977617098) (lf 3318163)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 136905372803303) (lf 117657408552976)) (node (lf 1318945) (lf 13490512009) (lf 134706483585203) (lf 548899)) (node (lf 15637749927) (lf 133605092925651) (lf 3178789) (lf 13825253454))) (node (node (lf 3154370577) (lf 92487031319405306755432466) (lf 14832803997) (lf 3441003)) (node (lf 1261025489527685128) (lf 8389107741) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 88521223381137) (lf 129207314784459) (lf 136355885252788) (lf 1015843)) (node (lf 90068884532266470469812234) (lf 14832804051) (lf 3211569) (lf 126458467762266))) (node (node (lf 96767761850504) (lf 12416622771) (lf 133606435250403) (lf 3506547)) (node (lf 120407194837147) (lf 811075) (lf 62129722466349) (lf 113260167282716)) (node (lf 1417379) (lf 15906480331) (lf 8658067577) (lf 12214362166)) (node (lf 11879686315) (lf 14430134471) (lf 3375425) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e11e82330d69 0x16d2325c6a10c95 0x20562ff85b58d42 0x1a842ff4817826e) (w 0x206e07b81369033 0x1a2a303c5a30c0d 0x207e301881d8d1a 0x19c2410c2f70aca)) (q (w 0xbda411c68b0d1a 0x11fc24f4825847a 0x105e20b830a904f 0x158a414c6a10bad) (w 0x1a7c2be482b8952 0x1a84343482d8b4a 0x20c6350869e905f 0x124c419c64b0d0d))) (q (q (w 0x17c241ac4a91056 0x18fc2e245f18d42 0x1846181817d0c22 0x126441bc59f0ca1) (w 0x20c641886869073 0x20f6415883b8afa 0x175a41fc6870ac9 0x20bc2f345d79032)) (q (w 0x21061b2843e905f 0x19ba421c1bf09a5 0xd7418548458d42 0x21262d185bc908f) (w 0xbda425c1930439 0x1aa42be484d8466 0x15f42d186aa909f 0xb4438548518b7a)))) (q (q (q (w 0x2156186839c90a7 0x215e17982d10e05 0x216638b81e70e35 0x216e0ba826b0021) (w 0xbc22f0c6910bc1 0xa1c2af485d85a6 0x8742eb885c850f 0xb542ba485f8466)) (q (w 0x146a430c57f0aa6 0x9b2117c22f096e 0x17c42ff486384fe 0x219e3a3801090cb) (w 0x187a434c5a50d29 0x1904310486b8cea 0x17a62ce85e88c43 0x21b634b86990c01))) (q (q (w 0x1194391486f85ea 0x21ce350863290e3 0x17ca43ac5a10bf1 0x21de2db85f38d32) (w 0x4243ac8750c71 0x21cc34a474b8e96 0x21ee3b0801090f3 0xe5239ec73d0021)) (q (w 0x1a942be487d864a 0x105e206841690ff 0x2206233846b0f99 0x1f6a2edc59f0bb5) (w 0x1eea441c73108da 0x1c82442c71f08da 0x2216442846f08d6 0x159a2f3c6a10bcd))))) (q (q (q (q (w 0x179c2ff4887903e 0xaea445c2971113 0x1a34315488d849a 0xfec448c5b9111f) (w 0x225635086269127 0x17a42dc48978d0e 0x1ce639c80109133 0x1a5a2eec5a30bb9)) (q (w 0x16842dd489b8d32 0x97c2ca85e28b43 0x1d1c0c445958b86 0x170e3b081888b77) (w 0x166e0be859b0b8d 0x13b22e3c1e709dd 0x1a8430e474788fe 0x1d8634c86348c3b))) (q (q (w 0x15fc398489d8c52 0x1ff425f880a913f 0x228e192839c9143 0x1f42452c3190739) (w 0x18b2453c7d5097e 0x11b43b548a9906e 0xdf418548ab8e2e 0x1c5a456c473072a)) (q (w 0x1c82457c76908de 0x11a43e6487190e2 0x10fa438c87108da 0xec43ef48b186ce) (w 0xb4c16887109167 0xbd440c869e916b 0x22de16f88198afa 0x22e637b82df0ef5)))) (q (q (q (w 0x22ee39784690fcd 0x1f2245ec4a9092d 0x1f6245fc72f08de 0x42460c72f08da) (w 0x1d0c00848c38e6a 0x231623b87288e87 0x6fc29448c78e5a 0x190435448c98376)) (q (w 0x23361a085289197 0x196a467c59f0ce5 0x234e34388d18d42 0xaf246ac3290739) (w 0xab246bc2d903aa 0xbda156c2af030a 0x1a3433e42af8462 0x146c422865a8cfb))) (q (q (w 0x211635086788cb7 0xbca46cc3270739 0x1f7a46dc57710da 0x1a5246ec7850326) (w 0x238626d88df91a2 0x15a2434c8690cf1 0x1a6a471c5a50d0e 0x167634585770b3a)) (q (w 0xaea345c89b0d11 0x162a472c2f310ca 0xc2df88e78d22 0x7440eb88e982fa) (w 0x23b62a5872e91d7 0x1a1a33dc6990cf5 0x1a1c2b348ef908a 0x15ec33cc6790b4a)))))) (q (q (q (q (q (w 0xa54417856691e3 0x15ec478853b07e2 0x23b6476873087e3 0x162e2c6858b0005) (w 0x14ea2c6c5490ae9 0x20bc2b448f18a96 0xd9c1cd482f852e 0x23d643282bc91e7)) (q (w 0x1de20d6c1710359 0x17ea47bc7a503aa 0x64c24c45a38b46 0x120e0bb848291f3) (w 0x13c247dc59f0bd5 0x15d247ec04d009e 0x152c1f848ff89e6 0x2406254856887e3))) (q (q (w 0x23922cfc59f0c09 0x19ca481c57b05a2 0x241617b859f8b3e 0x96448149078a3a) (w 0x242e12c853c9213 0x110a486c8890529 0x19d4330490f8222 0x1942488c5f70cc3)) (q (w 0x96415d48fb91f6 0x244648882bc9227 0x138232ec6990cb9 0x168c15c491588ee) (w 0x24662798522922f 0x1f2a48dc5490acd 0xd94223491d8a96 0x20962bd8824923f)))) (q (q (q (w 0x24863ba82310d91 0x2482491c2130466 0x15ec48049219026 0x249627a85789203) (w 0xc2a493c31b0739 0x24a620383190812 0x111a495c3dd0615 0x13d428e492d878e)) (q (w 0x24c6346864e925f 0xc2a499c4570889 0x115421f493588ae 0x24e622b843e926f) (w 0xe5249dc3e50615 0x103c185493d8632 0xc2c22a8442927f 0x149c0e284d09283))) (q (q (w 0x102449f49438a46 0x25161938406927f 0xc2a4a3c15708e5 0xcec18549498842) (w 0x25361ef830a9297 0x24d24a7c457127d 0xd641cb493588aa 0x254e4a7844292a3)) (q (w 0x25564a9804f087d 0xa5a4abc04f0735 0xaaa47dc49711f6 0x23842bc495984fe) (w 0xcec1ce48e18af6 0x169434a857892b7 0xc473860a8b4b 0xc401688e78606))))) (q (q (q (q (w 0x37406f80a3013e 0x95c47440a3829a 0x119c3f3414d849e 0x119c3c0495d8f92) (w 0x119c371495f8f0a 0x11943dd49618dbe 0x1f4a4b1c8810f7a 0x1af24b2c7c308d6)) (q (w 0x28a4b3c6bf08d6 0x11ac3b5496980b6 0x11ac3e2496b8ed2 0x168c15d496d8faa) (w 0x1e5c232879892df 0x1f34076870092e3 0x1f4423287de92e7 0x1dac232876c92eb))) (q (q (w 0x1b8423286e292ef 0x1f5423287e292f3 0x25f61f4854092f7 0xe524bfc3c30886) (w 0x1164221498186ca 0x261619d84069307 0x261e14a888905ed 0x5f24c4c05f0d6d)) (q (w 0xdf422145958b2a 0x2cc09b498b888e 0x1a642db498d88da 0x15f44188566931f) (w 0x1a8a4c8c54b1063 0x264e2be84310ec2 0x239a017c02f01bd 0xdba4cac349069e)))) (q (q (q (w 0x265e221843f009e 0x26662c182df05e5 0x221e2c3888705e5 0x15f24cdc3830a19) (w 0x1694319499d8b12 0x136a4cfc4310c67 0xcfc01a49a189ea 0x263c31a433f8046)) (q (w 0xecc1d588e68c6b 0x124c2568196931f 0x1a9c2be41978932 0x19444d2c6751347) (w 0x18fc2e68197134f 0x11bc06080030b2e 0xff405d834f0622 0x124c00c84ab131e))) (q (q (w 0x1a34315864f0932 0xd3c188846f0d4a 0x107418540c18692 0x129c29441978846) (w 0x15a44d4c2290693 0x25224d6c2f71357 0x3ac21a49498836 0x82c4cd49af869a)) (q (w 0x4da4cdc5290a46 0xc9420349b181d2 0x26d61a3839a9367 0x15124dbc2670a85) (w 0x18435a49b9849a 0x26f644c82949377 0x4da4dfc57f0ef5 0x1282449c0c31126))))))) (q (q (q (q (q (q (w 0x49437b49c18986 0x15cc2ba844f0596 0x15f4465862e9387 0x206a4e2c3fb1197) (w 0x1a8c2be49c790a2 0x1a5c34c86a29393 0x15cc4e5c57d0d47 0x184e3098302939b)) (q (w 0x27024e7c6950ae9 0x68e0c4850f0346 0x4da4e0c0290941 0x269c24949d190a2) (w 0x15e24d3c7750952 0xc2449f486d90da 0x2756169876493a7 0x27124ebc6410c5d))) (q (q (w 0xb4c2d249d98186 0xb942be87650d3e 0x1a8c2bc45a58e2e 0x7ac42d46a38afa) (w 0xb4c4b786aa83d7 0x1d942be85a5085e 0x1dec31782e507ea 0x276438b884f0c82)) (q (w 0x1d8c1f38545049a 0x1da4188846709e6 0x269c3b8442f8ee2 0x3dc169896e934f) (w 0xba42be87170d56 0x7b24ecc77b12df 0x1c5a4edc26d0016 0x56c4eec6b500c2)))) (q (q (q (w 0x168c35549df82ca 0x278e2be82bf13c3 0x1c5a4f2c83d0ee9 0xf9c2a049e785ca) (w 0x26624f5c4e313d3 0x18242f749ed8c0e 0x15f414a86ab0bdf 0x1bda4f8c0b713df)) (q (w 0x25bc3b249f385b2 0x9344fbc26713eb 0x274c4bb83e70a8a 0x106c3bc49f98eda) (w 0x27e41cd842e93f7 0x10be3b689d30ed6 0x274e38b82e513a9 0x10be4f5842f0ef5))) (q (q (w 0x1da24eac2d90575 0x24dc21749f98736 0xb1c0f6442f93d6 0x24de09f8472858f) (w 0x10be217847f13d1 0x10be21789bf13f5 0x18bc32086a91339 0x1aa63b180b707f6)) (q (w 0x1dac36b831113ee 0x1dd42c08411084a 0x267612684670ee2 0x1a7e2be88e30d3d) (w 0x26743bc88e38952 0x1dec3b887750b02 0x14141cd876908ce 0x2676217830b06fe))))) (q (q (q (q (w 0x1c5c2de80b31035 0xb8417486090eca 0x1b5c2be86a90d56 0x1dac212813f0622) (w 0x16f6233841108e6 0x15242de883d0ef1 0x1da4233899d0a8a 0x16041c1837f0736)) (q (w 0x1dec28287710eea 0x2712354c42f0616 0x20f621286d70166 0x124a163c04d058d) (w 0x10fc3b6499d9262 0xc2c1c1837f0d52 0x7ac4ed46a9885e 0x127c25080290342))) (q (q (w 0xa140c4855f098e 0x11fc2a0854709e2 0xc2c1bf85090d52 0x19ca217c735085e) (w 0x1aa628c8673934a 0x4da4d2c39d0ed1 0x232c1fa49db8186 0x1da44b5831113d7)) (q (w 0xdfc3bd85810736 0x1dac1d487751292 0x27de3b8842f0822 0x27dc4fdc5051291) (w 0x27f6233869e93ef 0xf1c3b6839b0ed2 0x27fe3b887750952 0xc0c32186910c15)))) (q (q (q (w 0x124c1d1855108fa 0x1a1c32985191056 0x18bc35086410cde 0xc4425483f50c4e) (w 0x1dac1cd876912d6 0xdcc1bf877b13fe 0x14b43b787330ece 0x10bc1d484f309aa)) (q (w 0x27dc3bc8775137e 0xe8e217892b0ee2 0xe8c305c5051255 0x12a424943a3885e) (w 0xc2c28481888c4f 0x1282317c3e10ab6 0x150a350c4c70342 0x11124fbc55b04c2))) (q (q (w 0xe0c28484f1058e 0x11fc1e1830b06fe 0x127c1cd832e858f 0xf3c263837f000e) (w 0x1cd41f0862f0616 0x104421583a308fe 0xf741e7462f885e 0x18bc2a1809b13ff)) (q (w 0x10441d1847f0856 0xb140f6462f885e 0x14242788445009a 0xf0c185837f0706) (w 0x10bc39a862f0eda 0xc0a317c3a308fe 0xda4197460f8c1e 0x127c25080290022)))))) (q (q (q (q (q (w 0x60c10284d309e2 0x1284014832e9403 0x1292502c49f1407 0x210c2524a078652) (w 0x15244e14843893e 0x26c048877b0a86 0xf3c1c183870132 0x11fc21784f30616)) (q (w 0x10ba4e1c42b0746 0x18a41fa4a0987fe 0x270c34bc6970d32 0x1dac186842f0752) (w 0x210c504842b12ee 0x270e31783a308fe 0xc241e28a010a1d 0x282421787351386))) (q (q (w 0x18bc1d1847f1086 0x4426989c09387 0x11142af804d030a 0xdfc1c1854309e2) (w 0xf0c1e6830b058e 0x18bc42189c30eda 0xe8c23f842f0e6a 0xe8e1b4839a858f)) (q (w 0xb1e217860b058d 0x1dec2c089fb0ee9 0xb1e16389bf0ef2 0xae415f80f713a5) (w 0x182e1ad839a885f 0xc2a317c5810ef5 0x20f42d249c18c16 0x13ac23a84930a26)))) (q (q (q (w 0xc442de844906fa 0x15f4352868d0c9e 0xb1c3ba862f0ee2 0x10bc17287648b7b) (w 0xff4061828f0e2e 0x12642558195131e 0x13bc23a81cd0926 0xe4c1a3834f09d6)) (q (w 0x18ac327861f0b7a 0x182434686750bf6 0x15f435586a50d4e 0xdcc3b787330ece) (w 0xc444b587630616 0x10443b589c10ed2 0x1dc416387750c5e 0x10be1af8938869f))) (q (q (w 0xc2c1a785fb8eda 0x58c35a434f8ef6 0x2772315c3a508e6 0x11d4060464f82ae) (w 0x93430f85470726 0x1d94353896f0cea 0xb842de857d0e2e 0x1dbc399876705d2)) (q (w 0x25ac1a7828d0616 0x1dac4e087690622 0x1dc43ba862f0822 0x3063bd830b0bf6) (w 0x157a1a7c30d0731 0xe662a08547050a 0x1de4254858513f9 0x1da42fd87710eea))))) (q (q (q (q (w 0x306060830b0c16 0x158a2dec14f05e5 0x167c17a45fb9076 0x12640da84bc8c3f) (w 0x7fc0f641b58926 0x13ac27682c106c6 0x160c2be46a58a8e 0x124c32886750d4e)) (q (w 0x1dac18886a508ea 0x148c29384a70822 0x1cd4305876908ce 0x3041858771058e) (w 0x1dec06082c71286 0x7b40ff85268ca3 0x1cd44c582c5009a 0x19443b6835f09de))) (q (q (w 0x306163830b0182 0x252231cc6410c71 0x1d92320c0c10612 0x27842be465193ce) (w 0x1a9625384928ceb 0x1dc2353c0c30529 0xf9c060483b93ca 0x25be20480c09273)) (q (w 0x27c43b182e113e9 0x1db420e86d7131f 0x1dac2a2824d1082 0x24e41f2877b12de) (w 0x250c4d349c38182 0x1dac4e187690622 0x19043bc82c712de 0x24e42a084750ee2)))) (q (q (q (w 0x3ac076865092df 0x270e33a82ba8ca3 0x7b4174818704d9 0xb040268097022a) (w 0xd9422d84ef088e 0x10244b549dd9082 0x27960a7890293c3 0x27844ee840912ed)) (q (w 0x1cd449c854512de 0xdb2060c0c1058e 0x1cd627684eb00a2 0x19043bc89bf0181) (w 0x19061f284728183 0x281249cc9df0851 0xe644b7c4110ad6 0x15044f4830b06b6))) (q (q (w 0xb1c060847f09d6 0x277625f85228183 0x12024efc8b90aed 0x5d4139448182ee) (w 0x6ae0b881aa84e7 0x9c2242c1770909 0x5cc0f6427182ea 0x7be0b981ee83db)) (q (w 0x9ba0d7c171035d 0x5d4136426f82ea 0x218e0ba886284db 0x20aa0eec16b03b9) (w 0x122425c49e18b0a 0xd5e17d83568973 0x77a1aac2fb06a9 0x122425d41df82d6)))))))) (q (q (q (q (q (q (q (w 0x12f624484bc8977 0x15522abc48d0aad 0x5b412f4555891a 0x9760b6825c84bf) (w 0x1402281c48b0a05 0xbf41dd45018916 0xede17e83b68777 0x76a1dcc2fd0771)) (q (w 0x5a40cd41db82d6 0x6660b481988337 0x11ea18bc2f9062d 0x5bc23c447b82de) (w 0x11f60b7847c88f3 0x8ba40dc4691035 0x161441a422f8b0a 0x217e2c4885e906b))) (q (q (w 0x2652475c16b11d5 0xc14456499585f6 0x22de2c188b693d3 0xa0d1c0090345) (w 0x166400145978b2e 0x163e2c780028b33 0xa2c8c5910005 0x16fc0be40038b26)) (q (w 0x16fe2e0817c8b27 0xc0a0bec5c502f9 0x1aac2be43038c1a 0x16ce34c85b28afb) (w 0x16b22d5c68d0b55 0x1a4432145ad8c12 0x171634885c88b83 0x163a2e4c6910b9d)))) (q (q (q (w 0x1a4c2df458f8d26 0xc0e34983028b7f 0x183a2c8c6850b21 0x19b432245cf8d0a) (w 0x183633686188c13 0x165a001c66d0005 0x17f42ea45978c7e 0x16662fe85988bab)) (q (w 0x420b8c1710021 0x5dc00841818302 0x5ce0b9801082ef 0x420bac1750021) (w 0x1c54008417f82fe 0x183e3a780108bfb 0x4230cc7590021 0x1bd4008463f8eae))) (q (q (w 0x19163ae80108c87 0x622008c7530021 0x340c440098012 0x3e0078188801b) (w 0x11e20c4c2ff08f5 0xbfc23e447985fe 0x626243818888f7 0x11ea23cc48708f1)) (q (w 0x160c42e447b890e 0x19b623689da88fb 0x302342c8a90925 0xea44f5468d9256) (w 0x160c3bd46918182 0x1da418886910d27 0x1dc44bb876b1382 0x1dd2348c68d0612))))) (q (q (q (q (w 0x20742b484a91286 0x1dc4208877910fe 0x182c3b44699858e 0x1a66346869908ce) (w 0x1dd4355c4111285 0xb1c34886990c5e 0x4c41fe462f8eda 0x21fc3b0888f086e)) (q (w 0x80c1c446919392 0x111402682c503da 0x18bc1af84ef08ae 0x9b2317c68d058e) (w 0x12940c3868d8352 0xb041e7832b03da 0x1da234cc09b02ea 0x8a441046f59272))) (q (q (w 0x127c42184a70a4e 0x25bc3bc86f507fe 0x4fc34c85430a92 0xd6c184805108e6) (w 0x1d1c495835f06fa 0xb1c23f84eb0182 0xcac1e746f58c5e 0x1de238ac09b02ea)) (q (w 0x1a642a1896f0b0e 0xc241af835b0dea 0x1d1c02880c11256 0x18bc163847f09d6) (w 0x60c26885288c5f 0x250c34cc50d0416 0x1d3e07689d48deb 0x1d4e31784810a81)))) (q (q (q (w 0xc2c1ee830b07ce 0x3400481748eaf 0x1c5c07b898c8eb3 0x4fc0b081570dae) (w 0x21761ae839a8ebb 0x1bdc454c46108e5 0x27242f9874f1257 0x27bc05889e69273)) (q (w 0x119c456876892df 0x1d8a456c76d0612 0x25be126826712de 0x25bc3b289390ef5) (w 0xffc20986d7115a 0x26c1e7824d0eda 0xdf41cd48ad8612 0x1bdc4cc877a9273))) (q (q (w 0x27bc058871702ae 0x15f4303813f0ec6 0xd341cb876892df 0x275607b8437068e) (w 0x1bdc4edc2d105e5 0x1d944ea871702ae 0x18e4303896f04ce 0x4fc126884f0afa)) (q (w 0x25bc23389a492df 0x22b41ff84130dae 0x12042a1809b079e 0x1d5c184862f0ee6) (w 0x1d4e3a983a90eda 0x1bdc230875d08e5 0x27242d085f30e9e 0x26c2a1475d909e)))))) (q (q (q (q (q (w 0x25be20888ad879e 0x1da24d2c3830a4d 0x25bc3bc49d580c2 0x12043a98541137e) (w 0x1d4e31787570612 0x1a6c4b7c81d0ac5 0x279e2408398937f 0x27d631787570612)) (q (w 0x12be25784b10c21 0x1d9413389f10ec5 0x1dac4bb86d70eba 0x151c1268411084a) (w 0x18bc3b687570902 0x15da3aec9f50ef6 0x20b42ff49f393e6 0x19ce339851c93eb))) (q (q (w 0x1de24fdc2b709bd 0xffc1ce49fd9062 0x119c4bb87691403 0x1d742a4876d13fa) (w 0xba43b147538ea6 0x2cc05b89fd8e2e 0x1b5c42789d707ee 0x10943b589771413)) (q (w 0x1d741d487530822 0x1d762cb85e48ea7 0xaea3a9c6930ea5 0x43c3b28a0b85a6) (w 0x17cc2d0898d0e2e 0x25ac36b89c9109e 0x1044212877b0ed6 0xd64239813f0732)))) (q (q (q (w 0x151c21f80e7049a 0x115c18484811316 0x159c44b83f6941b 0x283e07482ba912f) (w 0xd641cd4a1185a2 0x11cc0ad84289427 0xc444a88768942b 0x285e46583f5061a)) (q (w 0x285c50cca1312d5 0x28341d483c70ed6 0x1d5c3a9862f0ee2 0xf7c4be47538d26) (w 0x150c1f085468eaf 0x25f644e843687c3 0x1d92506c49b0739 0x27c43b1826713b2))) (q (q (w 0x102420e876b0dae 0x1db41f38545049a 0xc2c1f2838b132e 0x82c28649d98c5e) (w 0x1dea286c5230a52 0x10743b586d7131e 0x1514126830b0812 0x268433089a2931f)) (q (w 0x5d250bc7730eea 0x110c458809711aa 0xf942a2898f0eda 0x1d4c4ec87690616) (w 0xc2c1ee830b07ce 0x276609d8442931f 0x286e1e183bf12ed 0x39c37b89e50ec9))))) (q (q (q (q (w 0x110c07f82e5049a 0x25dc45586d70a8a 0x286c204841d07ce 0x263e18583e5131e) (w 0x10d24f2c2dd0b35 0x113c076857910f2 0xc3c4734a1b85b2 0xb4c30f4a1d8626)) (q (w 0x287e22789ae8c3f 0x22e42278633135d 0xe9448346338dee 0x4fc0b186b51026) (w 0x22e422786a2920f 0x27d417b4a218dee 0x28840b188131447 0x11d44d04a21827e))) (q (q (w 0x289e0b18472944b 0x26ee4dd8a2988c2 0x1d9417286330e2d 0x18ce1a681191436) (w 0x147433b860705e1 0x1ad403089d31026 0x1bdc230862b1452 0x1dd427a898f0c66)) (q (w 0x15e2315c62f0ee6 0x21cc34a863385be 0x19462278651086a 0xe6c1be8a2108e5) (w 0x13d44c7862b0ed2 0x18ae31787730eea 0x274e1a3834d13f1 0xd1c1a6887d0ed1)))) (q (q (q (w 0x2886451876893f3 0x24ae09f81451255 0x28ae17b881f0ad1 0x149c2918229094e) (w 0x11cc0b086f6945b 0x28b427983830ca2 0x24ae38b892b13a6 0x8a42b4881f08f9)) (q (w 0xe0c4cd8527094e 0xb940ad876508e6 0x1dcc3bc84291256 0x24ae4c783090c5e) (w 0x8a4239813f1445 0x24ac25f85291336 0x1da2495c7530c5e 0x194443e86f71376))) (q (q (w 0x27e451684f306fe 0x26ac23e46518292 0x10443bc85ff0d0e 0x1c5c1728765105a) (w 0x104c3bc86d70ca2 0x18bc3b9892b0822 0x18ae4c7862b0ea6 0x934328c3a90a89)) (q (w 0x129c0c584a29257 0x17fc17b49ab861a 0x18ae315877a9377 0x1dcc3ba84f50d45) (w 0x274e25f899a8d47 0x2062339c4f50ce5 0x284c4ea49f99242 0x56c0b287170d6a))))))) (q (q (q (q (q (q (w 0x115c23983090852 0x1ad64c7862b0eda 0xe6423a8a2d142d 0xdfc09f87790ef6) (w 0x1ad41e3843f068e 0x115c184862f08e6 0x18be4c7862b0eda 0x1bdc16981090ec9)) (q (w 0x1c5a35ac99905e6 0x53c0a486f701fe 0x22e44fc46b58d6a 0x275609f815d02ae) (w 0xfdc07383a90885 0x275438b80b3131a 0x4fc42785a113ae 0x28be170876493f3))) (q (q (w 0x27e622b89f908e5 0x12fc29482291445 0x4fc21286d713f2 0x26324fcc45708e6) (w 0x27e43b5485190a2 0x18ac3b6862f0822 0x101a315c98f0ea6 0x119c510462f8796)) (q (w 0x101a4fcc76d12ee 0x230c0698a218656 0xd841ac88af0216 0x28641e3898b087e) (w 0x263c31589f908ae 0x15da315c6930ea6 0x21e421947539396 0x230e279873490f3)))) (q (q (q (w 0x267a44bc0b7112d 0xbca4c7c4f5069a 0x13cc293499f93ea 0x3b443c857693f3) (w 0xccc1ce487985b2 0x143a50cc371000a 0x28ce2788a31840a 0x27b434e4a3589d6)) (q (w 0x152c22782df0aee 0x24ec2394a37827e 0x16762ce85669473 0x12e625c85990cb1) (w 0x221c3b182d3145d 0x1dec517c54b112e 0x136c330862c9477 0xd34188847707ea))) (q (q (w 0xec451d4a3d8762 0x102420e876b0dae 0x1de41858a39027e 0x268251cc62b0eee) (w 0x152c23b89e111a6 0x1dec4fa86b491a7 0x51c4c646b58886 0x107435a86d69477)) (q (w 0xc2c51c876d07ba 0x28dc37b441d9276 0x221c2a5877a946f 0x1de4239813f05a2) (w 0x1d9437b862b0eee 0x22ac221810f01fe 0x107420483dd12ee 0x193a20ec93b0616))))) (q (q (q (q (w 0xb4c179464f82c6 0x20b451fc5ff1473 0x21e2521c13f1483 0x13ec3084879889e) (w 0xb4c44344fb89fa 0x107420d830a89fb 0x29161b28a348c23 0x291e075844f0865)) (q (w 0x1dda524c4a70a45 0x1dec3bc862b1322 0x264e1a689929497 0x10c2526c0e70279) (w 0x166c3354a4f8752 0x294e27a857294a3 0x246252ac4c1093d 0xcf42914a57894e))) (q (q (w 0x296e23f839894b3 0x2976189801707f5 0x13aa52fc0cd0279 0xdac2224a6188fe) (w 0x14dc23a849e94c7 0x14141af84ea94cb 0x29a606b8a2094cf 0xdee1bd837509b5)) (q (w 0x302535c59b0cb1 0x294a060ca5b060e 0xc142874a538a96 0x298427882c7040a) (w 0x13427842c788fe 0x29be1b58a6d888a 0x29c6252833d0941 0x11fc530837d0e69)))) (q (q (q (w 0x111404c83d094e7 0x115c1af842f14eb 0x65c36b4a778612 0xb643a94a798d6a) (w 0x152c22484590dee 0x28bc36b47538ef2 0x1de4239813f0846 0x1d4c53c83a90ed6)) (q (w 0x1dec3bb8a77083a 0x1bdc3278472883b 0xec43bd854b10f2 0x1d4e3bc876b0eda) (w 0x14ec21982b50aed 0x272433e87611136 0xec43a9844910fe 0x152c3b5841d0eda))) (q (q (w 0x10763bc877b0eee 0x27ca3a9ca4308e5 0x152c3a9844908b2 0x272444d87790eee) (w 0x96407b89fc90f3 0xec41a6853b086e 0x19f43b088790eda 0x10743b9887f1392)) (q (w 0x1dec3bb854b0ed6 0xd04286441d8ef2 0x107620e876490f3 0x22324f9c13f1471) (w 0x27f6221854501ce 0x148a517c23b08f9 0x226c2bc84f30682 0x112431582d91392)))))) (q (q (q (q (q (w 0x10743a984590dee 0x269a521c7650ef6 0x13ea4d3c7710622 0x15dc2a98551145e) (w 0x2724303889b0af2 0xb6452187750afa 0x1d4c22484590dee 0x1de439987670ede)) (q (w 0x18ac19a87650ef6 0xb4c40c4753883a 0x4fc46682291487 0x209a53cc62b08e6) (w 0x18ac2608a7b8676 0x2cc27985a494fb 0xd041fd86d70a46 0xc4443f888f0846))) (q (q (w 0x29e42248a7d0ee2 0x18ac3b2876b0ef6 0xc1443c45a5883a 0x16962d2841d0c56) (w 0xb1c0608347149d 0x7c40d9859a8183 0x13cc28788610a36 0x11ec24b86490e6a)) (q (w 0x269c18884a908ea 0x1dbc26a80c10ee2 0x1dec3bc838b0e66 0xc1429687650ed6) (w 0x1d4c3b6841d0c56 0x226c3b0887f1262 0x1dd44d188cf1392 0x27ec21a42c78b4a)))) (q (q (q (w 0x1dcc351834d09ea 0x1db43b2877b058e 0x272432e87610ea6 0xf3a163c5a50eea) (w 0x11ca20ec36d0016 0x27cc16385a58892 0x1dec3b2857d0c0e 0x1a8e279852a858f)) (q (w 0x1dec3bb89910ef1 0xc4405b89c48ea7 0x218618883f48ecb 0x1dc24d3c3411335) (w 0x108c53e86d70eca 0xb843b1862b0ed6 0x22e2163c753058e 0x11cc09f82f30c9e))) (q (q (w 0xb1c2be8607134e 0x277a163c7530c56 0x1ad23b2c44908b2 0x20ec36b8a650752) (w 0x19f4211833b0682 0x1d9435ac54b10fe 0x1dec2a589c91136 0x28da4d3c7770ecb)) (q (w 0x1dca327c7790c9e 0x112452985731186 0x14dc23a864f08e6 0xc144d3876d0762) (w 0x19f43b5838b1496 0x1dd44e4889b10fe 0x1dec3bb854b058e 0x204c45b464f8ef2))))) (q (q (q (q (w 0x4fc0b081650dee 0x1bdc2b889069027 0x1de4418899905e6 0x11cc09f857d0c0e) (w 0x230e16387750ef6 0x1b5c37b88b90b79 0x18ac2be86070846 0x16f646184590c9e)) (q (w 0x164c50b85c10311 0x15e43b982dd069a 0x15443b884fb0182 0x20c425484b70aa6) (w 0x1ccc3b3876f0ad2 0x21fc40e877b0ef2 0x1dd44e4889b0ec2 0xb1c31583350a5a))) (q (q (w 0x1db432788c30892 0x8ec17840c18b7a 0x15dc2a9855109f6 0x103c31542c78af2) (w 0x1432060c0c10ea6 0xc2a2dec3050982 0x28c222ec45d08b6 0x193e27584f10706)) (q (w 0xba401488c90355 0x1cce25f849f0942 0x128424f80290355 0xed405d83fc8ea7) (w 0x230e28284ea8edf 0xc2a483c4c90615 0x7b2205c4150816 0x13ac2788509009a)))) (q (q (q (w 0x127c19d8a04882b 0x109c20f830a934f 0x109e2828522883f 0x10fa4e2c0e90579) (w 0x40c22149df94ea 0x27ee16982f493e7 0x76e2c985c903b5 0x285e43f867d0a6d)) (q (w 0x14ac18884770d49 0x22dc39982290ee2 0x24c40ab86f713aa 0x4fc3bd877310fe) (w 0x262a352c0c108e6 0x4dc1fb80e70752 0x4fc35287170166 0x106c4ef837f08e6))) (q (q (w 0x121421286d708ae 0x29dc42789d70b42 0x10443b5876d1292 0x125a352c7770182) (w 0xc243084733894e 0x187c28f4771860e 0x1dce1d888608c3f 0x1dac1d884251411)) (q (w 0x1a943bb80c10822 0x218646587728d4b 0x4da45bc3cd0a8d 0xdfc21f48cb8162) (w 0x20dc24949d58706 0x22b645685409413 0x30435284210c55 0x1a961a3834e8183))))))))) (q (q (q (q (q (q (q (q (w 0x225443983f50862 0x217642e830a9463 0x2914327830913bd 0x292e1b2839a946f) (w 0x293e42083dd13bd 0xc2a532ca130615 0xd644ef4a758a0a 0x29f61ad830a94f3)) (q (w 0x177a53fc20503d9 0x124a11fc23f0b7e 0x28da2efc4a710aa 0xc6c1ca4a3786ca) (w 0x230e1ad88c29503 0x1852541c54b0aed 0x8ec2cd43038606 0x63c24a4a85846e))) (q (q (w 0x14cc14a4a878962 0x28c61d88a309513 0x124a545c3c50615 0xdf449d4a8d861a) (w 0x2a3e18689ea9277 0xefc548c5590a81 0x2a561bf85229527 0xe6a54bc3ff0729)) (q (w 0x13242864a9986fe 0x12044564a9b8616 0x2a7e061881a953b 0x299234cc37f0d31) (w 0x2a542864a658786 0x1a6634c8942952b 0x2a861ce833d0a19 0xe7a4a6c37d1299)))) (q (q (q (w 0x764270439f8652 0x281e0d48a069547 0xf4a4f9c3cd13e5 0xd044214aa587ba) (w 0x249c1854aa7893e 0x2aae18e839c9553 0x2a3a556c3b107ed 0x2a3e3b5839d0762)) (q (w 0x221a557c54b1075 0x28b441d4ab18a96 0x1de4214854b064a 0x18441bf862b0eee) (w 0x1dc41cd839d0676 0x1daa41dc0c10ed2 0xc3441d8411107a 0x1c5c0608769073a))) (q (q (w 0x11cc09f815702c2 0x256c3b4483b8ef6 0x1184308883d8182 0x22741fe483b9076) (w 0x20f43154ab38862 0x1de44a18aae907b 0x3043b48411064a 0x2abc27989cc955f)) (q (w 0x103c3bc854b073a 0x113c06087690822 0x20ec37b877b0eda 0x1db40608769151e) (w 0x20ee43a82bc8def 0x3043b48a13127d 0x25243b28778939b 0x1d9637b84570c22))))) (q (q (q (q (w 0x1da4547ca131291 0x204c2144aaf8182 0x1dc63ba8771060a 0x1de43b886b50c21) (w 0x27343b28473155e 0x143235ac77b0dee 0x18441a0833b1302 0x3043b486b51426)) (q (w 0x20f43bb40c18dee 0x115c4ef40c18182 0x10fa308c9490822 0x1a4c06046b5952e) (w 0x1a4e2d182bc8183 0x1bde18583830a45 0x265a3b2c8a31285 0xe0402b476987ba))) (q (q (w 0x1dc6076843280af 0x13c23bac47f1085 0x27d423e481388fe 0x273616c8578907b) (w 0x277e25a84b709f5 0xbca54bc0710f01 0x8b42c94aaf85b6 0x23d44fd4ab58456)) (q (w 0x3d42cb48f585a6 0x117c1854ab781e2 0xb341794ab988c2 0x8ac116817c9577) (w 0x2afe03086b6957b 0x2b06007800d0e71 0x2b02561c39d0f01 0xf742a04ac18012)))) (q (q (q (w 0x2b1e23f8ac587ce 0x2b262228099087d 0x2ac2565c4271291 0x25f43b94acd85a6) (w 0x22741fa47738762 0x28a40cb489d886e 0x1f40e1833e92fb 0x12a45154acf80f2)) (q (w 0x6fc0d74a2b8466 0x298423f8a32835f 0x2b461a0830a9467 0x2b4e23f8ac7134e) (w 0x2b56131855b0a85 0xc2a56bc0ed11ad 0x71c01b4ad98636 0xb6437840e381c6))) (q (q (w 0x2b6e4988494838f 0x14e256ec8790d31 0x62c4174adf84b2 0x20be24f84a5094e) (w 0xbda570c21509b9 0x2540ba4ae39116 0x1504142826c95cb 0x13e42ba4ae78a8e)) (q (w 0xb4444582f295d3 0xcec198488b8af6 0xf1c2a34aeb880e 0x1504142854695db) (w 0x7cc4744aef878e 0x2bbc136854695e3 0x15ec4c34af3878e 0x25064c58940930f)))))) (q (q (q (q (q (w 0x127c25281bf0355 0x3f607e813c8357 0x2512445c14f1115 0x54c4124af587ba) (w 0x13c453f84ea95ef 0x2be64c2894094ff 0x6aa57dc3250949 0xd942784afd864a)) (q (w 0x2c0623b853695ff 0x2c0e1a384f309dd 0xc5a582c5c90b25 0x2402181c2f90606) (w 0x19ec29d48339066 0x2c1e2ee821c8a77 0x872584c2590525 0x121c47445d78bae))) (q (q (w 0xb4c39e4b0b85fe 0x17fc2f38292961b 0x85610a82b8961f 0x2c46203831f1281) (w 0xf461e883df0889 0x36e002800b01b5 0x15d21f8c25907e1 0x12fc250468b8d16)) (q (w 0x93c16a82b89627 0x15ec05b8ae285ab 0x1b044bc823115c7 0x21c409f815d02b6) (w 0x54c5714b1588ca 0x31c065874a962f 0x32e4548196818f 0x1f8458cc60b032d)))) (q (q (q (w 0xb94073897111ae 0xbd42ff85f1027a 0x32c381815105be 0x2c5c37187e9018e) (w 0x11944b188710af6 0x24e40cb40c7962a 0x117c4a548d788e6 0x1c0c2398a29073a)) (q (w 0x235c4bc8ae3029e 0x11944b180c70d82 0x72c19f40c7962a 0x235c294807f073a) (w 0x8c411986c112f6 0x11944b180c70452 0x24ec23940c7962a 0xe6c1ce831b15c7))) (q (q (w 0x31c0c9897512c6 0x13dc3068354962b 0x1374270862300b6 0x1f841fc88eb0776) (w 0x128423f830d08ea 0x154425387e50946 0x159c2b48ab10aa6 0x225423287ad0fba)) (q (w 0x180c40e85ff11a2 0xd56118857b05ee 0x25ec1ed803109f5 0x15bc25f80dd01be) (w 0x1d243ee854904f2 0x11444b440318f5a 0x11943d687490fba 0xf6e17289708777))))) (q (q (q (q (w 0x15ec01883bb0aed 0x146c4bd403188ca 0x15242b784a7097e 0xd543f380310aea) (w 0x261c232888105be 0x16ac300889b016e 0xbdc30288cf0c06 0xf6a018c2310af6)) (q (w 0x261c3f4803104ae 0x1b044bc8231016e 0x55c0ae815b0e06 0x6344ba8b15027e) (w 0x31c0c581930322 0x1e12018c46510e2 0x21c401880c785d2 0x152c3f4403188ca))) (q (q (w 0x233453a43558fca 0x235c15643bb8a4e 0x21c4174803112c6 0x258c49c894887b7) (w 0x31a1edc3db08e6 0x16c05180c7816e 0x1c0c3d687490fba 0x16ac0ad897902ae)) (q (w 0x1b0411882f70c06 0x21c409f857b02ba 0x11944a4837307b6 0x16c17482ac80b7) (w 0x21c401883db02b6 0x162c27f85928063 0xb4050809f0a3a 0x28c06f80dd074e)))) (q (q (q (w 0x15a43f3405b8af6 0x15ec1cd835d1292 0x15ec2b442ad92c6 0x207425382ac87b7) (w 0xc42bd82f70c06 0x5743608231027e 0x2522156c87108ca 0x258c018839b06ba)) (q (w 0x27c01684b886bb 0x37406f805b0602 0x123c063802f0146 0x11943d687490fba) (w 0x744585402f8072 0xb448c84df09b6 0x37406f80a1013e 0x25ec1cd8347018e))) (q (q (w 0xe8c25484b10fc2 0xe43a4802f12ea 0x55c38189630062 0x16ac2ff88d1055a) (w 0x20741ed8605119e 0x4fc2bd82f70c06 0x1f9c0ae86c10462 0x56c4bc846506ba)) (q (w 0xcec423402d90e2 0xe74239839b07ca 0xb64b18031005a 0x2402017c33b0665) (w 0xe62bd82f7103e 0x21c401682eb12ed 0x16e23b8538805b 0x27e4318ad10add))))))) (q (q (q (q (q (q (w 0x60c0e085290a1d 0xc2c1a0856f0556 0xb0456a84ed083e 0x150c2a0809b013e) (w 0xdfc278409f958a 0x18439540a189da 0xaae3e286c9018f 0x8f4030861f0e61)) (q (w 0x1ab2156c589074a 0xab435886bf10a2 0x8f447a42ad8b12 0x221415686bd0f96) (w 0x18438d42ad8b12 0xaac15687950d72 0x1ec23980e7027e 0xcac38a833f088a))) (q (q (w 0xe6c0d382eb094a 0x6140e6817303da 0x26c160826d030e 0x6ac1ff832e8557) (w 0xab600281e90746 0x218c155816101c9 0x88401180270506 0x129438a8445022a)) (q (w 0x7b41758173034e 0x26c160826d030e 0xe1c28284cf055a 0x614182838306fe) (w 0x26c05082c104da 0x12942674027894e 0xffc11082250a4e 0xd7c1b188ad03da)))) (q (q (q (w 0x61c2b7802709d6 0xb041368863030a 0x26c04f83050142 0x9e56285430a82) (w 0x27e3e280630d91 0xaae03180710d61 0xaac38f805f0d79 0xfda19fc07b0667)) (q (w 0xd7c499435d8186 0x1c7c07486fe86c7 0x3a438543db8f2a 0x13b21fcc7a10e56) (w 0x162440544518a0e 0x143c18488ac8973 0x13432784eb088a 0x245c2be44cf80a2))) (q (q (w 0xf4a27fc2d309ef 0x17f21e9c43b07be 0x10ee0078009001a 0x544227886f1249) (w 0x1a2c2b2450785be 0x150c1f082868c1b 0x187e23f84a4850f 0x1252311c47f0941)) (q (w 0xf7c1e7468b8c96 0x13461a084d08fbb 0x62240fc0630f29 0xe4a423c59b0c92) (w 0xf2c5754851869a 0x111c4c5836e90df 0x38e1a180e286df 0x1ef21a1c3c10615))))) (q (q (q (q (w 0x1f1a1e0c6c100c6 0x152c3654881923a 0x1e2248bc0630d9e 0x1524328491d88ee) (w 0xc1418384628ca3 0xbc24b4c4731267 0x81421d4971961e 0x25de254851a92eb)) (q (w 0x2324250497b8466 0x92421d44cd899a 0x12fc29248c9848e 0x261e1a684348a4b) (w 0x1aa62c084f50d51 0x150c04d840b13fd 0x134a4ffc4e306fe 0x7262b681c90682))) (q (q (w 0x17940cd817b04b9 0x6404585970b9a 0x17c410e82b9057a 0x75417885ff1052) (w 0x17c401d82bc82f7 0xbc40bd85ff0337 0x7540cd417b83aa 0x15b60ea84dc8337)) (q (w 0xe6253ac34114f5 0x29fa53dc47f158e 0x6840ce826d0016 0x156c0f5843b15a3) (w 0x2c3e23f85410a8e 0x26c29f84cf0bf9 0xab615685fc899f 0x2c1e6803113d5)))) (q (q (q (w 0x6840ce8717055a 0x133c2a1855b0876 0x11fc0508b0f0752 0x1cc42c085090e42) (w 0x2b1c185835b14c2 0x133c2a140318e56 0xc425041a18a82 0xc2c46181a10ad6)) (q (w 0xc94186847f158e 0x2a2a018c31b0652 0x79453085fd06b6 0xc6c1948031040a) (w 0xc2c1e285fc8063 0xc427880a106d2 0xc618d832908fe 0x2c3c21d84c70941))) (q (q (w 0x2841ad8a610a12 0x15042ac855b0616 0xc6c194847f0062 0x68644a83f48063) (w 0x1bc422786970ae5 0x2643918871024a 0xab61d48721079a 0xab21e2c3a30bf9)) (q (w 0x22b42a4855f0512 0xe641e283cd0122 0x13cc1c183870e62 0xd6c3958a610b0a) (w 0x1cbc23f83091186 0x1bc416581248123 0x130c56884a0855b 0x28cc10281eb0876)))))) (q (q (q (q (q (w 0xf1623f8a6109e2 0x84410781250de1 0x1cc4279850f1436 0x244562830a899f) (w 0xc94194831b0062 0x29ea018c30d08fe 0xb9c0f640918136 0x1c541cc45098306)) (q (w 0xc4028836d0612 0x4940e3453f88fe 0x278c2f980e70572 0x10ec10182011392) (w 0x9b4398857f0a12 0xf0c2a0855d07d6 0x14fc1af830b0eae 0x17f41958323110a))) (q (q (w 0xc423f871b0122 0x93402881cd0e5e 0x1c1e740918582 0xf2c2fe41c7865e) (w 0xd7c0e342c18656 0xf342fe45098616 0x142418283230e6a 0x2442a383e10582)) (q (w 0xc423f84e700a2 0xf341b585fc8123 0xaaa20ec41d0a7f 0x10741cc469780f6) (w 0xc4183831f0646 0x1c5623f80910142 0x25c04a8b11065d 0x114426949eb800e)))) (q (q (q (w 0xcac0d18a050306 0x15042ae89eb0bfa 0x13b4018836b0786 0x28438a830b07c2) (w 0xab24f5c47f0122 0x1a542b98575089e 0x15241f5857f105a 0xcbc1df85410e62)) (q (w 0x119c002804b009e 0x1d5c4f5872306da 0x28427987150616 0x1c7c23f809109da) (w 0xf12048c72f0062 0xf841df85410aba 0xe62156c47f0612 0x1419782ad07fe))) (q (q (w 0xf1623f80910062 0xcac16082ad0731 0xe62156c09108fe 0xab4563847f038e) (w 0x68a1e2c031078a 0xc241e185410aba 0x14640d0866e8347 0xea403d86b1074a)) (q (w 0x134c1cc8585038a 0xc2c53383870e56 0xcbc25380230346 0xc343908885140a) (w 0x13cc39780310e3e 0x2442788a61040a 0xab2011c3c508fe 0xf14011892d009a))))) (q (q (q (q (w 0xcec23f809109e2 0x298426389748047 0xc2c2848a050142 0xc423f82c10676) (w 0x246011855b0ab2 0xa40ce81eb03d9 0x11fc21d84c70942 0x9a42fe419d8046)) (q (w 0x15ac25087530052 0x2840ce818303c2 0x8c2ad85590616 0x24419d847f0a8e) (w 0x150c13080268123 0x14220d0c47f033b 0x9b41738a7f158e 0x11fc2a085430136))) (q (q (w 0x68c13380268347 0x26c2fe83230342 0x2442a085430582 0x246011803108fe) (w 0x13c41b589ff0a81 0x8c04881e509da 0x15644a541a188fe 0x10ec0f280a10342)) (q (w 0x8c04882610d42 0x2844a541a188fe 0x15642ad826d03d6 0x244005800508fe) (w 0x68401381a10046 0x1a5a0d0c02308fe 0x10ec38b81bb037a 0x1c7c10281e90092)))) (q (q (q (w 0xc2c18f841c8093 0x1401884f10142 0x6841f085470122 0xc402441a388fe) (w 0x131c250805114c2 0x2440d181e50876 0x8c0d085430ab6 0x1304185402388fe)) (q (w 0xc1451940318a0a 0x156c024c03109a6 0x10ec130854307c2 0x7a40f28a610356) (w 0x12940df800500a2 0x246011882708fe 0x7b404d81a70bf9 0x156c56a85410a86))) (q (q (w 0x17f40d381ec8343 0x15042a1809b04c6 0x68c2ae80488347 0x814273843b0342) (w 0x209c23f84a5037e 0x7b2024c0910046 0x8720f2c1a505c2 0x21c12f85e1156a)) (q (w 0x17742f782970526 0x1c9438985650d1e 0x14b438b81ed0562 0x7340c58827094e) (w 0x1cc42bf854904ea 0x68c0f287190e5e 0x129404881870342 0x48a0f4c47f0046)))))))) (q (q (q (q (q (q (q (w 0x3b422486f102c2 0x18da0f5c4370862 0x225c36981eb12de 0x264391872110e2) (w 0x21642fe853f0796 0x1c640f48213034e 0x1cc41d4857f03ca 0x1574144828b0732)) (q (w 0x6840d1872f0a92 0x129c23f84a5030e 0xd1c0488023104e 0x17f2024c04914c2) (w 0x68e04d81a18d1a 0x150c1f0856b0abd 0x10ec0f180910346 0x11fc25281bf0092))) (q (q (w 0x6aa0d1c023104e 0x12940d0800704d2 0x6840d185468343 0x12421d81e103c6) (w 0x11fc25281bf0122 0x9b2024c023104e 0x2460c381a505c6 0x8c0d08369067d)) (q (w 0x1c5c23f804909e2 0x6962f782928347 0x1ac411a851b0cee 0x68c133871900f6) (w 0x150c12680910e2e 0x134c18383450abe 0x12940df818b094e 0x16042798023104e)))) (q (q (q (w 0x82c0c387310e56 0x13b4050850f0422 0x9a0d1c47f0092 0x209c262830b0ab2) (w 0x11fc02480a10046 0x68402784ce83c3 0x1c8c0f082670e36 0x1c841e183e3005a)) (q (w 0xf8454985410122 0x131418585590eae 0x143c2c081870346 0x8c25288270e56) (w 0x13c41a380a109da 0x246398847f0092 0x209c0488ac70061 0x11fc02484ed0046))) (q (q (w 0x10ec13283e08123 0x12940df84510062 0x1242768023104e 0x1dd20d0c09108fe) (w 0xc2a0d1c3070ab2 0x15040d18399098a 0x28401188270136 0x684048847f0092)) (q (w 0x157c0c3850e8123 0x150c1f0830b098a 0x13b405081a10122 0x11fc01188270092) (w 0x11dc41c89a28047 0x24643485748093 0x1cb20d0c305032d 0xc1455041a38046))))) (q (q (q (q (w 0x7a6265852883c3 0x186a0f5c1411195 0xba438d42358baa 0x24ec1cd426585c2) (w 0xa2e22c84728513 0x11ac4af894f0f05 0x57423942ad8716 0xb61f6802c8583)) (q (w 0x15a183c09907a5 0x160c4fd40578096 0xcbe2c0892e8647 0x2a0a19fc00f0eb1) (w 0x160449243c58afe 0xd76236835c87a7 0x26ba1f1c4651559 0x11a452343eb88ce))) (q (q (w 0x13162338a1e883b 0x2aba267c46d0edd 0x5bc58545098afe 0x17562c2897a8a7f) (w 0x218230dc30913d1 0x15fc4c8463788ce 0x1a362358a5c8cef 0x13ea34bc58311b5)) (q (w 0x119c3b944fb8916 0x1c56232889c8d43 0x277a3acc4651565 0x1224257476f8912) (w 0x7960f282a4895f 0x1842283c5890a0d 0x11bc34846118836 0x17ee2bf85fa8d23)))) (q (q (q (w 0x26b23b9c5871459 0x161452948398b0e 0x21862c188f490b3 0x264a426c5891099) (w 0x160c521486988ce 0x13fe2c184fe913b 0x28f2283c23d0a0d 0x162451548cb88d6)) (q (w 0x23d62328a3091b7 0x1ce2c885a700e5 0x169e1f0855f0a85 0x249600280070229) (w 0x280a497c2450a51 0x12524a5c82708fe 0x12740d7495f88ee 0xc4424b41af8052))) (q (q (w 0x1f2c18887fc893b 0x25d644d83d292df 0x25ee2508a7109a5 0x26463fe84a91021) (w 0x13b4275805103d9 0x12ee53584ba9327 0x26b627680a10a1d 0x26be3fc84a91019)) (q (w 0x277e3fa84a91005 0x24006800f0c89 0x1f5c2a587da93d3 0x27ee1a684e093d7) (w 0x24fa4ffc3450069 0x3c0bb4a0388c2 0x201a502c009001a 0x1f9a50fc80b0a96)))))) (q (q (q (q (q (w 0x76a515c70f089e 0xd644a44a2d83e6 0x28f61e385409463 0xf12521c1090889) (w 0x15da523c57f1396 0x1a54328c4330ca2 0x294e427882d0c72 0x1c7a52ec9f90ae9)) (q (w 0x8c3944a6b8622 0xa52541c72d14f7 0x24429c4a8b84b2 0xa9c1548a048123) (w 0xb4c12c8090854f 0x14449640918b06 0x103c14442a9809a 0x1b7a144c96112f2))) (q (q (w 0x25e6370846b073a 0x2a4e22a84571551 0x1154185833b12f1 0x115418588a508ae) (w 0x1b82144c28908ae 0x258436f846b129e 0x240b942898512 0x64c3c04979801e)) (q (w 0x3a43814aa18f82 0x2ab625f87529553 0x2aa240fc81f0d71 0x2c43704aa981ee) (w 0x64c47d4aaf8186 0x3b407b86f091f7 0x119c234871e9567 0x2c2e07586fa95a3)))) (q (q (q (w 0x1b6c38d80b30f2d 0x1b640598782961f 0x2c43724b11955e 0x243074b158326) (w 0x15f2004c00d001e 0x64c3fd4b07960e 0x17c3964b1b8f1e 0x17c3974b1d8d96)) (q (w 0xf1c57c4b1f8d9a 0x24b41a0893a9643 0x268a496c3c70886 0x30c14b4b238b02) (w 0x87401e8af0964b 0x8cc48285d495e3 0x2c9e0e6821c920b 0xbca594c23305e9))) (q (q (w 0x95c14c4b2b8292 0xaec02081dc965b 0xe1c2874b2f8572 0x18d631a841c9663) (w 0xbc2599c47d1009 0x21b259ac47d0972 0x20f2436c47d0b06 0x13d42b64b378b06)) (q (w 0x2cee23081969673 0x2cf637281490e4d 0x10d2133c2670a89 0x82c03e483b9076) (w 0x19a42804b3f8422 0x19a616d89e48a03 0x125a4f2c03d03bd 0x279410e449790aa))))) (q (q (q (q (w 0x2d060e689ac93cb 0x211e2a58553108d 0x5e40cc4b438aea 0x964584801d165e) (w 0x5e62f885e71516 0x146a597c01d0331 0x1fa5a2c5650ae2 0x6f63a981bb037a)) (q (w 0x2d1e3eb89eb15bd 0x13725a4c3cd121d 0xd945644b4b8cc2 0x2d3e0c385a6969b) (w 0x19d2079c0f30b15 0x8a444e46758b06 0x11cc273813f0a4e 0x1f3422c80e7088a))) (q (q (w 0xb4c33a82bd01ee 0x160c4714b51839a 0x2d4e25f856e91c7 0x11125aac39b1109) (w 0x27ac2b34b5788b2 0x1c025acc5830fb2 0x3dc07487cd16ae 0x15f42d182bd01ce)) (q (w 0x160c2a184e916aa 0x1f4c0e6872105a6 0x19d44e2870089d3 0x1f4447187d516a2) (w 0x1f643e981cd05a6 0x25ec01885268ceb 0x11fc11282210942 0x21c233ac7d30cea)))) (q (q (q (w 0x19d44e2c8851496 0x1c840c2855b0aba 0xf9c2af455d8fa6 0x2cac21286e08ceb) (w 0x2d5641685ff16a3 0x157416985830cea 0x1f4c39084e9138a 0x1576273839a89d3)) (q (w 0x207433ac42516b1 0x17fc59586e10bea 0x1f5c12c82b90be2 0x13a43c182d30b06) (w 0x2c8a274c1cd0e42 0x14a25abc4f51696 0x27e426e4b59941a 0x73411089a30cc2))) (q (q (w 0x1a4c2be49f988ea 0x2d5c4fc87d48d27 0x27e623a81cd0b06 0xe6c46a805110cd) (w 0x27e44428871079a 0x150c2a284d50902 0x1c025adc79709d2 0x112422c8697028a)) (q (w 0x14402683cf088a 0x169c0c381ef0016 0x1e5c16983e10a8e 0x137446f8574809b) (w 0x8845ac87d509ea 0x11d424089f9110a 0x7341698583009a 0x13a45ad854909aa))))))) (q (q (q (q (q (q (w 0x2972026c7970e42 0x160c41686950442 0x284c54d422185a6 0x884442887111bf) (w 0x137c4da88848443 0x15d434a88d1105a 0x160c11087d509ea 0x156426a81cd05a6)) (q (w 0x15243cb84e9009a 0x4bc2be404d96b6 0xb4c2c18a8b05e6 0x17a42ff87830fae) (w 0xae42fa85f10b46 0x73402687d704b2 0x1c843cb82d30f06 0x250c52c839c809b))) (q (q (w 0x14a4114847c825f 0xc42ba869d0c0e 0x13cc2a183e10a92 0xb4c2c1874708fe) (w 0x4bc271839a8443 0xf7c230830a89d3 0x51423981a10e02 0x2cac17986e1027e)) (q (w 0x13a4442882d0bfe 0x15142c182d30e42 0x272a2fac2210a86 0x13cc1b2857510e2) (w 0x160c274812f09e2 0x4fc2d2412f85a6 0x17fc34a82f30aee 0xb4c0978885105a)))) (q (q (q (w 0x8842fa85490b06 0x8865a789ac825f 0x11fc3e889c511c5 0x1f6409787d50442) (w 0x1c844e28b54825f 0x4bc3e9858305a6 0x17bc584412f8fa6 0x17342e981788443)) (q (w 0x7405c80410b2e 0xa4c54582b90576 0x7612c85e70be2 0x24424882210d39) (w 0x1f644f5860d0aea 0x1e0c3eb82d30b06 0x2a2c09982ba8123 0x160c2f385f1105a))) (q (q (w 0x4ce3eb825905a6 0x5e6442836510e1 0x13b427989490121 0x2463e884830142) (w 0x1a1c59586750dc1 0x1d143d5801d0bfe 0x1f5c39082d30b06 0x1f4c048848f0f06)) (q (w 0x148a00ec213025e 0x2b8c1cd4091941a 0x88609f85bd025f 0xf84509895b0615) (w 0x1354240888510e2 0x1afc4be870089d3 0x17d6370814b028a 0x18362ff8b2b05e6))))) (q (q (q (q (w 0x160c2748675905a 0x19d2274c72105a6 0x24233ac2d30b06 0x15142a3854911fe) (w 0xbcc300889b14ca 0x2462c185bd0442 0xe6c46a836710cd 0x159a110c545079a)) (q (w 0x15242ba869b103a 0x1f5427a85830442 0x88616984d50122 0x17fc46889b51341) (w 0x160c2a1847516a2 0x1a743038b508d37 0x1f6434d85490aea 0x2443ea84f50442))) (q (q (w 0x160c33a888510e2 0x13a426a872105a6 0x4cc306401d803a 0x1e0c39082d30b06) (w 0x4ce55887d68123 0x1e5c026801d0121 0x1360a485f4803b 0x2462a383e1079d)) (q (w 0x8862bc84d70869 0x194200ec2eb0039 0x29e21e7c89b0ec2 0x2caa26bc30908ae) (w 0x1e0c3708b11121a 0xb4c2c188e489d3 0x3dc14587cc8beb 0x58427445f58bea)))) (q (q (q (w 0x17c415d80e90e02 0x93411482f50bfe 0x1c841698583003a 0x162a274c13f0f2e) (w 0x734113460d817e 0xa4415c818b0ca3 0x2cac2ff85e70be2 0x160c3c186e11622)) (q (w 0x3a4472429185a6 0xa440b086758e02 0x74126813f09d2 0x1e5c39082d30b06) (w 0x19d42fa87208523 0xb4c2c1801d049a 0x13414887970e42 0x8a417a401d8e42))) (q (q (w 0x76175801c8523 0x155a274c95b0851 0x17142c943d787ae 0x132626485288aaf) (w 0x163200ec01d0fb5 0x16363a3802709e6 0x1cca2e2c01d05d9 0xce425e45f5861a)) (q (w 0x11f225ec4950932 0x2b1456c46758466 0x1a6e23f88c30356 0x4fc23984490b39) (w 0x160c3ec89eb0266 0x11ec543459d8fb6 0x162c2cb85930c8e 0xa5c0e981cf002e)))))) (q (q (q (q (w 0x20a42f3864b043a 0x17fc12c824f04ae 0xb4c2c1847d12e2 0x19041dd469d8326) (w 0x8c43ea86bf02ba 0x1a6a1ddc2290466 0x2b4a2cec59d11aa 0x166234dc47f14ce)) (q (w 0x644042864903a6 0x2a2c48984790572 0x1f5c5a382591612 0x258a370c7450f56) (w 0x1f4459b859d0d36 0x179c2f888450dc2 0xeec34e847d0bfe 0x1eac3e787450b8a))) (q (q (w 0x1f6c16987d909aa 0x1e5c3c1801d0ed6 0x25ec0c285a68b3b 0x87415c818b049a) (w 0x146c253875291c7 0x1d1c4d684f30306 0x16743ea88e3039a 0x211446786e108fe)) (q (w 0x1f4441485e70be2 0x11f434e85ff0c0a 0x1f3c3d584d50776 0x160c3b587830e8a) (w 0x743ed82d30b8a 0x11f22cec7d90f2e 0xe0c18545d78bae 0x1b8629388cd0d3b)))) (q (q (q (w 0x574466c64108e6 0x8a411886bf11c7 0x64c42f87d50bae 0x217e3e981d50fb6) (w 0x191c27c81890ad9 0x95c2c585970b26 0x66c15c82d504b2 0x6440c685f111a2)) (q (w 0xb4c23e85d70bfe 0x1a7423948e583aa 0x16f40ae85270c82 0x8cc11887d50d7e) (w 0x217c3e888e50452 0x1f3c3d5859d0fa6 0x17143b587830e8a 0x16763cb801d0fb6))) (q (q (w 0x12642598391062d 0x191c30b847b092a 0x162c2cb85990b26 0x179c3258297002e) (w 0x73c12c824f04ae 0x175c4b885ff03a6 0xb4c2c18b3708fa 0x1d143e787ab0326)) (w 0xe461dd84d50fb6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1035926881885814886),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(14,963872587053916246),(17,1094503917570736158),(19,9187577560622870315190),(22,14630510679),(23,126458200121478),(24,8892398125847945208020),(28,4464621029226828922912),(36,38689869460746878073749542),(38,117653515804703),(43,111611974123661),(45,13651113095330943262770),(57,193138595101796551330933850118),(72,8966135553199758000274),(79,1080977169931173935),(80,129207784546474),(81,46525008281619255220586300147805331466),(96,11677712430),(99,1080950779504353297),(101,10738704537),(109,963870386017198219),(113,12416319625),(121,963137300016918435382201303046),(126,720663362091008139),(151,13893173408),(153,73147907856165092404461600),(166,16616688732438838669006218255830958086),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,1058463573800632415),(189,174243515532930815652669529866404207386658),(190,14905419600110310195234),(191,95117554827398),(192,99515601338502),(196,194621209362531),(203,1671321),(204,10847144907794660253702),(205,15237492523033526919179),(206,9187577560622870315189),(208,1646745),(209,1058472916629209118),(210,238047958810662),(213,8523413684433464967302),(214,1035927981531660455),(215,128106460790951),(218,7302553858654636807934968194465862),(222,574474002033247264505651789969),(227,65894353330339971014918343),(228,16108036281),(237,2028384577127457100133599765872650),(238,10994736874783114616842),(239,10994736881380184383498),(240,132506856317129),(242,571983915489858026226276548746),(244,136905372336297),(245,86441664338046867269173273),(246,837765199746654346),(247,1053944578930204810),(266,94902890714777104454901799),(272,517286689427102108695301729244003095109658),(279,13577348635934796931113),(282,2711851),(287,2271877479334687806636249575604240),(302,11289920813158069854226),(303,11289920815357093109778),(306,12281397278),(307,1099011913835569335),(310,837769598330101906),(311,1089973376620331187),(312,1089971177462849682),(313,1089973376486105234),(323,1117026313418776754),(324,121506236194840),(325,14698152093),(328,1441249196128043040),(339,1121521114201645228),(340,1094495120404078731),(341,86871082917935),(342,995395579582996534),(343,1441222252657115153),(352,14765252753),(355,4237577170420660731499775367793933014593404962),(362,11585118260682304167978),(385,247614002861602096447494873094),(387,133055739748507),(395,12027664488512367419398),(401,1441220604195110944),(407,13577366650333239574576),(409,113260302041135),(415,98968060395688),(417,968389932053233811),(420,16174678121),(423,13893189703),(426,1089990964712218714),(427,12175328513094859710474),(430,1540278906819895327),(433,129207314784410),(439,8634062630277010899082),(445,1630361895557636173),(456,581896501862006645347651608623),(460,1117026313418997970),(463,127007486197895),(465,15772278923),(475,12470404365078758055954),(476,12470512451469814947858),(477,8670933572380692717615),(480,981897978128842799),(482,14020088512500852293692),(487,69290938346567771454956415572857290778),(488,73148092724475682144600210),(489,14020088508102268911676),(491,13724936103172250427444),(493,7600896314770914394139),(496,133605831123122),(497,1540294300586926102),(501,104576031414278396255133725),(504,37783396492989189209940023),(508,8855274911783164182555),(517,16711868620),(522,71032730754029767500349595),(523,14430077081),(526,12765709898993713274909),(527,16711778457),(531,132506923630797),(535,129207314825421),(541,810742502202261534),(552,1085496717980573866),(558,121510733349021),(572,194620672491619),(573,194621209395299),(574,175930249535536),(576,15705358563),(577,16242229475),(578,16242262243),(587,1612402473032278054),(590,13208337187767973437478),(599,2454431560583041301546289728946210),(604,16107184252),(605,2434149150677748454006948261855266),(606,891425031574052344718489354278),(610,104576695564619044209549341),(612,136905372541104),(614,1085494518957547689),(615,12618090908207934595091),(616,136355080093864),(619,1089991520709894349),(628,1117010369560830104),(635,4722789854223926706218),(637,2535581007851665260734022372622370),(638,563016481659904032),(639,563001634427650090),(640,14905473674646081077292),(641,13429788193594314162220),(643,4612194984015260000273),(644,1441220608355901472),(646,132506856521932),(658,1121528814205984944),(669,1878064824006098994),(671,29922832695026112912244742),(682,13724918087124272185396),(683,10884029392041627942946),(686,130307900170411),(694,13355929156955920621615),(702,28992077918),(709,14351864145614343323654),(710,517270574870402705300498406854174375387196),(711,14499438098204019736582),(712,14647012050793696149510),(713,14315123789751604543522),(714,2312442300355490579888528234397714),(715,14942159955973048975366),(716,15089733908562725388294),(717,15089887040847405711394),(718,1117010367815794774),(719,3023169),(720,3514655),(721,3547451),(722,1310813),(723,1117026313418735794),(725,3449113),(726,3547417),(729,3416349),(730,3383583),(733,963869287847886934),(734,132506856513737),(735,14499591230488700059682),(736,3187043),(737,98967590600828),(738,963872587053776982),(739,1062978718233223343),(740,3186987),(743,14647165200672710262850),(746,13577348635934797389871),(747,4611951757196836290598),(749,3481903),(750,3547439),(751,1612416773595652194),(752,3186995),(755,3383607),(756,3449143),(759,3547447),(760,3383611),(761,3416379),(762,1612416773058781222),(765,563016481660272734),(766,711649014735487006),(771,3547457),(772,3285347),(773,15772278989),(774,963137299869344482792256454666),(775,1035908187906162790),(776,136905439797450),(777,15052993570294320398402),(780,1089951383434608754),(781,113813212414112),(782,3383631),(783,1094503917571063974),(784,3514703),(785,1094503917638443174),(787,13208413754460270772294),(789,133604085973038),(791,1094492920239800467),(793,14020102025498287898653),(794,10588994098295986184221),(795,4722884453457749270607),(796,3514715),(799,1080944184179867760),(800,1745056),(801,702641815480746012),(802,1116972981198831736),(805,3383655),(807,1080993118353596618),(808,96768768655403),(813,13392912720395093475376),(814,3416427),(816,3481963),(820,15089999657227509891106),(822,10551929453568162258970),(825,38690238422652149052342320),(826,1441220607819079727),(827,68727597850718),(828,203967997878388),(829,3416435),(830,3449203),(834,1544791853705740358),(837,1860043827621675046),(838,188022327468039),(840,316940156329556390618482655263),(841,4722789854223926640666),(843,563013731270230048),(844,9150670556728431042760),(845,73451135930705171090948302),(847,70376865202270),(848,34760417753075173089165338),(849,132506721845357),(850,13892149319),(851,1396163716932059167),(852,4612194984016132948048),(853,1085497268005167304),(858,990912328974852298),(880,132505983942832),(890,9150670556728431050952),(891,1085495068377907400),(906,3357699279667662995482),(921,1612416766616059942),(922,8707921672962785788108),(924,819735405792378934),(926,837749804301860922),(929,927821796849270862),(931,1094504467595583658),(933,981864992377716826),(935,11585118278274758623261),(937,8560329705972183711912),(939,133605831188693),(940,27808651550416138681237526),(942,11326598117525976858630),(944,3416411),(946,9150670557826936070344),(948,8634067138824910782668),(951,2535600816102142132265419658395682),(952,104575551798932480008347677),(953,132506989830176),(954,74962367014719950362837190),(1006,995415378779332754),(1033,1094503917571096746),(1034,2629919),(1035,11843233051280771596310),(1036,576512433376854048),(1037,10551947470165694996502),(1038,3449209),(1039,927843787483856943),(1040,4722911482203211169824),(1041,3088753),(1042,1441214009541132305),(1043,1094503917638443206),(1044,3383599),(1045,13872528070710125273191),(1046,27717009502),(1047,69823804902849254640771094),(1048,70376865300574),(1049,1616858794263634015),(1050,4464634545523806453830),(1051,3481959),(1052,1693529397925978144),(1053,232760536037143348928926007322),(1054,576529478088876080),(1055,1855553423341944936),(1056,1058466873409683663),(1057,9150666051479267770566),(1058,3383667),(1059,2535600817310809674953263623241762),(1060,3547423),(1061,11142297321521979711530),(1062,175929444130848),(1063,28723642462),(1064,100949253964441708053258310),(1065,1080949679992578107),(1066,1695815),(1067,96722109052218387995254816),(1068,114852565094406983399596124),(1069,1094477525801844870),(1070,116562125717643),(1072,4611951757196500664346),(1073,837771247731761298),(1074,2629947),(1075,963850593868234838),(1076,4722848418613416312911),(1077,3481935),(1078,4612172457768705810480),(1079,73450730012249808406995078),(1080,119861130018911),(1081,3383643),(1082,2842939),(1083,2580767),(1084,132506856292553),(1085,80273610948732),(1086,127008023109834),(1087,28186771550),(1088,1089984367642452046),(1089,117658348388447),(1090,117661569892447),(1091,66528238600224),(1092,2629943),(1093,28714165179367012799029270),(1094,1414228693312036890),(1095,3449175),(1096,2810143),(1097,28412966809694823701012506),(1098,3383639),(1099,316949224343168704206558650393),(1100,2547999),(1101,3416445),(1102,563001634427633696),(1103,86870076629022),(1104,1121524408642306150),(1105,15503909071),(1106,14430101705),(1107,9187528005075795230806),(1108,13758627997),(1109,963865988372881454),(1110,9003105606939157643476),(1111,927837191353917486),(1112,990912328639307915),(1113,8486484121853924925523),(1114,10469482555),(1115,1094498968963268755),(1116,95667981099054),(1117,1117012564959494239),(1118,13208413754460270542886),(1119,1117005967889727583),(1120,1117010365936238687),(1121,1085496717980852429),(1122,8633787858466026315806),(1123,8929278060856559296542),(1124,8892141388778314014750),(1125,34760602292582301121044559),(1126,16174678176),(1127,3481969),(1128,3383659),(1129,37783396492999086157127754),(1130,15503843463),(1131,13892845721),(1132,14430101639),(1133,544997684231397408),(1134,8486484158686758821927),(1135,9187564044875112022223),(1136,309517654766519300482801418300),(1137,132502963609745),(1138,20771357904536894837801249829024030754),(1139,2028448957264014187361744988487686),(1140,2028404384168011861222355525255174),(1141,2170465435547780508135207559380998),(1142,1116979576859156510),(1143,3088755),(1144,13651153631026661179442),(1145,14698537099),(1146,15237942913235048685655),(1147,9150422825756194070571),(1148,13208332681418425950255),(1149,3837386676579804241942),(1150,129207784136843),(1152,1693419987928932447),(1153,3505147113872768081946),(1154,38690090848700109735452704),(1155,1121528814004502732),(1156,34760122461037210319953946),(1157,13651108582383788974135),(1159,990912328639144083),(1160,1634839654044090394),(1161,11585073225236054728730),(1162,13355960682153647882282),(1163,8928872716550070198319),(1164,16175136877),(1165,206724628742265),(1166,8486321992267675230262),(1167,1058466323049865370),(1168,131953073455153),(1169,131951059410991),(1170,837756402579759239),(1171,15503843529),(1172,968389382498779286),(1173,134156726722611),(1174,1094502817254269082),(1175,132506721837201),(1176,3449191),(1177,121510666248348),(1178,14832853192),(1179,1802273),(1180,14832754893),(1181,14832722120),(1182,118211393175753),(1183,1761484),(1184,120410617741466),(1185,1117025214578606280),(1186,968389382498336903),(1187,14765252765),(1188,2040012),(1189,73450914556265487358607560),(1190,121510196502728),(1191,14832853207),(1192,120410416455878),(1193,120410953367706),(1194,990912328974876811),(1195,13892804747),(1196,833265998635532440),(1197,1695945),(1198,1117012568180719711),(1199,13208386729564038815782),(1200,981897978665754648),(1201,119861130412127),(1202,1053959974374162527),(1203,963883579619401744),(1204,119860257620124),(1205,963883581632667694),(1206,1080981572138434655),(1207,1035941172315086919),(1209,8043744272225300602907),(1210,15385147569556775731260),(1211,111225898316026438285582384),(1212,810742502403670154),(1213,9150666051479267508390),(1214,10537345169),(1215,1094498968963555482),(1216,129207314800838),(1217,120410617389210),(1218,118211594494102),(1219,104576031423286146071388186),(1220,819734300642893855),(1221,120410617782426),(1222,10551929440923711389721),(1223,21270183513565901537836806884918157372),(1224,1117019159747502185),(1225,8707921672960638042284),(1226,2028466290842674116885172300431366),(1227,8634067138824709456076),(1228,175930249314333),(1229,132506856521949),(1230,1896072624640639046),(1231,70375052902432),(1232,13356005721448725102666),(1233,28455207006),(1234,132505983885488),(1235,1044962122311319758),(1236,16174096433),(1237,127000640020519),(1238,1080993118353195178),(1239,9150675058121249792105),(1240,86441664356061815668711446),(1241,1040449725517127830),(1242,1695819),(1243,1099011914909311159),(1244,134156727762995),(1245,226507985649696),(1246,157783609982998),(1247,1715941834893459560),(1248,129206845038792),(1249,4722789854223926706202),(1250,129206978855007),(1251,38689094625413994817773590),(1252,27918336094),(1254,114852675792881974466011165),(1255,15200693646216236204092),(1256,4722789838828884672534),(1257,1121528814071767261),(1258,130306826453197),(1259,3514711),(1260,990912328638931103),(1261,1441222253462421533),(1262,136905372827879),(1263,9150639029324163661929),(1264,1693419988130340967),(1265,4722789853673566847002),(1266,747805852612901954708832616486),(1267,9150679563927685857490),(1268,1116991675178483832),(1269,1089988765688963158),(1270,238052656283677),(1271,576512433041326102),(1272,4722789869067065245721),(1273,1094495670428213395),(1274,21542994014),(1275,1121529913046130869),(1277,13355924648408021327914),(1278,777500098112323837167787278395),(1279,1049431082355728518),(1280,14430134479),(1281,14832820381),(1282,124806650757288),(1283,1040455772629557383),(1284,1914087023150121030),(1285,1414199006430904346),(1287,11584825526706189361181),(1288,1414162721943052317),(1289,14698537165),(1290,9150575970139932000415),(1291,4722888963654916227154),(1292,579425459663930110101102878920),(1293,316950432973840415854866948125),(1294,16617114724944771795730637837180223498),(1295,1090003059340124272),(1296,1040449725516660871),(1297,70375052804128),(1298,13356465095208189386826),(1299,14765236369),(1300,13758603409),(1301,9150566931049000927325),(1302,2028392006581302911773276692037642),(1303,1441220607819079721),(1304,136903896195275),(1305,8966198612941531087050),(1306,1080993118353457354),(1307,73148867582310617599099087),(1308,1441222257891827744),(1309,10551929440373620023313),(1310,1099011914909573335),(1311,1855553423609913376),(1312,576529478088876064),(1313,990912328102273181),(1314,8855495625552529318092),(1315,4612231017210527318076),(1316,16175169641),(1317,15772377295),(1318,87971601760283),(1319,73148683047312037466726602),(1320,13466573562360965169186),(1321,4929066279031579845472555744329754),(1322,1085494518957547718),(1323,16174129257),(1324,132506990485703),(1325,9150679564477508780242),(1327,968361891486449817),(1328,1094504467595583690),(1329,1058466873409224843),(1330,1094495120135938248),(1331,1085496717980950733),(1332,1040449725516931207),(1333,7600770183740147687454),(1334,8670987649120252543115),(1335,1058470172011749515),(1336,127008761258150),(1337,73450951463264434129682638),(1338,133606435250377),(1339,1090000317138518221),(1341,1094501713648107550),(1342,1058462474557808840),(1343,8670987639222433071242),(1344,127007486197961),(1345,1040418382992457758),(1346,15089945614031377539106),(1347,13208413748962376736809),(1348,11437508310083813433366),(1349,1396179110363324438),(1350,1612398074985767010),(1351,16711901391),(1352,1121529913046376658),(1353,127008425861327),(1354,132506856521931),(1355,927841582420713503),(1356,15906496717),(1358,73753441168080973772538068),(1359,86441553801713007995387935),(1360,8486430115490425069607),(1361,13355924648406880313355),(1362,133055538421906),(1363,1117024664487215302),(1364,981870484633411611),(1365,13893181575),(1366,75264524642109965081100456),(1367,963853886832238615),(1368,563016481592803360),(1369,711654509138894875),(1370,14315123789751940145186),(1371,122407096840658888262115334),(1372,14832697501),(1373,1441222253462593568),(1374,14905419600110645796898),(1375,819734302320672799),(1376,819754099772031030),(1377,108863865602102),(1378,16309305557),(1379,133606435250389),(1380,120960977551507),(1381,136905372819688),(1382,563016481592795168),(1383,896304296978686092),(1384,113260301639771),(1385,8966176092743230144716),(1386,1121529913046163637),(1387,94905289007702009469853725),(1388,1040448076048335047),(1389,1896072624640639014),(1390,9150670556728431050955),(1391,13651113095330338922551),(1392,109411771653782901061181479),(1394,98416425255046),(1395,8966135548799832473746),(1396,114852675792886373519163437),(1397,8486470663288824971398),(1398,1094498968963571890),(1399,1094498968963571893),(1400,3367548648892260790728930442054176270729756678),(1401,73450582456316567458594962),(1402,968391031765778567),(1403,1441214009541074961),(1404,986406529988247702),(1405,1040455773166624934),(1406,69823804979453883109982342),(1407,1058470171944542378),(1408,13651113095330943262802),(1409,129204025663563),(1410,11031603344631304355874),(1411,4722789847626051567654),(1412,1396179110363324454),(1413,6862891406993494630427),(1414,6862846396840845221949),(1415,7896044219949998620695),(1416,963870386016215063),(1417,1121528813870399654),(1418,69518842685763405895426071),(1419,28715198197040638696038417),(1420,15772278937),(1421,9150620988537844391975),(1422,1089957980906864687),(1423,1116979578671136815),(1424,1094495120403939478),(1425,233104854622302),(1426,1396163716931960863),(1427,1360181098931675174),(1428,11806492730052850343968),(1429,1441222253529522201),(1430,11437247068317056942099),(1431,10847144907794660253719),(1432,131957301543053),(1433,1441280530733031472),(1434,1441283826180907056),(1436,109412398870107956040917039),(1437,14832345241),(1438,1035914785915191329),(1439,130303739035793),(1440,1080993118353195051),(1441,4237315833064323790512311869682493201234329634),(1442,7627097173532180577970737516093488),(1444,1094495670428459155),(1445,1914089222441812010),(1446,1058466873409659027),(1449,1121530463808970936),(1451,4612194984015730294826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea259c4bf1595 0x12840f8855b098e 0x165c23f817d004e 0x63412c82570fae) (w 0xaf401d818b0322 0x1eac2eb82b905aa 0xb4c3c187450f9e 0x7c623e85ff0be2)) (q (w 0x14e212bc47f0b19 0x19240be84790a9e 0x63404285990b2e 0x9645848a8b0322) (w 0x73c12b87d71226 0x226c0f881cd03a6 0x18042f385f1108a 0x1f3c3d5847d0bfe))) (q (q (w 0xb4c2c187830e8a 0xeec1c887d109aa 0x1f20f8c7db0f06 0x5742398949070a) (w 0x95e11482310d7e 0x95c2eb819311c9 0x16740f887d303aa 0x1d143e787ab0b8a)) (q (w 0x1f6c00e876b0f06 0x634149401d8f2e 0x3be07780f283e3 0x2e430640f38b26) (w 0xe4622b8948870b 0x182c4a443bb88e6 0x163622b81968a9f 0x75427b459d88e6)))) (q (q (q (w 0x1716230894889ef 0xf5c29e45d788e6 0x1a0c23c83d78a72 0x11e62c9859b0b82) (w 0x183603580650b2d 0x1c8230bca750615 0xf9437046479622 0x1b860ab85d68d3b)) (q (w 0x7242fc2e70039 0x13ba472c72105d2 0x2272105c1ff0416 0x142c48348ff8466) (w 0xae2483c5270a52 0xb9c3b5490d83aa 0x11dc29e4971803a 0x27e652885029397))) (q (q (w 0x14a2506c3770a05 0x8cc40c4a518982 0x272432e84e094bb 0x196425e4a7988ee) (w 0x160c4cf4a9b8b36 0x2cde3cb8ae385a6 0x5ec5a3c2290a4d 0xa343a287ab09e6)) (q (w 0x1e5c1698583003a 0x1a545a1856c82f7 0x17c4116822b0cc2 0x160c15e88610bee) (w 0x1f6a2b6c1d505a6 0xba44e245f7966e 0x1bd259bc5f7003a 0x22144388a1310f2))))) (q (q (q (q (w 0x17525a1c01d05d2 0x8cc27a83230b3e 0x1e5c3e88b430faa 0x17dc4b887d90fb6) (w 0x289a2cfcb370fa6 0x4d43904b4388b2 0x5ec2b6813585d2 0x14b400e87450f9e)) (q (w 0x4d4430417b8f2e 0x123c0bd87d50466 0x2cdc3e981d50b3e 0x1f643cb87db003a) (w 0x21c209ac5f712e2 0xb4c099417b85d2 0x1e5c3ed87d9026a 0x4d60b185d68267))) (q (q (w 0x15b64428a8f10e1 0x25cc430459f85d2 0x2a3c43882570dc2 0x22143ed87d303aa) (w 0x17dc42f876b05d2 0x743cb8133166e 0x95e13488b68267 0x17de303881d1071)) (q (w 0x221242fc9b509bd 0x2a3c442486185d2 0x25c60b28472916f 0x4ce099804d11c9) (w 0x3ea3aec75d04bd 0x1bfa07dc5910b5e 0xbf41fe45af80e2 0x22c3ae48e585f2)))) (q (q (q (w 0x8e417b475d82da 0x30c4de866c8473 0x26f616f86fe92e7 0x23e259bc0710f85) (w 0x1b407d4b4f8622 0x17c3644b5180ce 0x2d6602f86ce96ab 0x14a25adc3b10839)) (q (w 0x1c625aec4cb0492 0x1d2407d4a97952e 0x2c4405b86d28e93 0x78c2284b5f87da) (w 0x1f2c038873096c3 0x36006897896c7 0xcfa4bcc89107c5 0x1225b2c2470492))) (q (q (w 0x1caa5b3c1930622 0xb7c4054b6980e2 0x162c3324b6b8e16 0x1eb443487b296db) (w 0x1c438d4b6f85fa 0x1ae25b9c79516e3 0x2dc40604b7580be 0x2dde12689c296e3)) (q (w 0x2de63de80ed0dfd 0xb4c44e82170d25 0x30c3c24b7b81ee 0x3c447347cd8f9a) (w 0xa16142833e96fb 0x2dfe38782df1021 0x200a5c0c0f70ef9 0x22c30648f791ee)))))) (q (q (q (q (q (w 0x161c1198a229707 0x2dee2c18b7a970b 0x270a52ec58914b9 0x64c24e4b8784b2) (w 0x2e262e08ab4893b 0x14f25c5c0630d9d 0x10ca5c6c2590762 0x2e3e1d883e30252)) (q (w 0xd4e07a8353086d 0x2e460e281ff0019 0x1c9a5c9c19312bd 0x3c0484b9580e2) (w 0x20ac3d2400f867e 0x1f125cbc79d0f42 0x2dc43ca4b9996d2 0x1e840ea87fe96e3))) (q (q (w 0x1b3c03087309737 0x2d543954b9d8f96 0x2e7e02f86ac96ab 0xf6e36f83db1319) (w 0x1fa25d0c36514fd 0x1ae25d1c7a701ee 0x4dc02f86c101ee 0x34406b8176974b)) (q (w 0x202c33b8806974f 0x2eae1928aa69753 0x2eb63d381d51009 0x1c0a5d4cba91011) (w 0x13c25d7c9b11036 0x18c3e44bb182e6 0x72c4ff4bb38d9a 0x2cc61088b3093ff)))) (q (q (q (w 0x21425afc28d16bd 0x11a41a9485188ce 0x25de2c2897686a7 0x76a25dc4890975) (w 0x5ac51641db82d6 0x211e0b78846945b 0x1d22449c46d1125 0x122c4fc47498f5a)) (q (w 0x24162c4890493f3 0x2d9a0a6c16d0299 0x11945c74b6788d6 0xb1e2c482c688cb) (w 0x211a4c3c467130d 0xb4c4364847891a 0x2e3e2c382ae90db 0x19ca511c5871445))) (q (q (w 0x91c48346738b02 0x1f0444089e0920f 0x8140064bb58f8a 0x2ee60768708976f) (w 0x26c2535ca6b0e4d 0x19042144bbb8166 0x2efe0768710977b 0x2f0634f86771321)) (q (w 0x50639581410e15 0x1eaa5e1c95b1779 0x83c4d64bc591ca 0x1c1c07687de978f) (w 0x25dc41189e09793 0x1a7c5e089ae9797 0x1cac5dd870a935f 0x26bc5d44bbb8dd2))))) (q (q (q (q (w 0x1f545dd87a0935f 0x2eee17380c09753 0x1b220a0c1410dd1 0x24ac3b84bc180c2) (w 0x24ae2f888730576 0xf1c5e6c42f127d 0x2f461e3843e979f 0x1ef2507c2d9141d)) (q (w 0xf6c38f4bd3889e 0x2f5603086b887b7 0x2f5e5598aa90e45 0x8724d6c1731359) (w 0x1441cd4bd98466 0x1d443d984fa97b7 0x2f76174872a89f7 0x1de25efc2e916d1))) (q (q (w 0x2f863e4807105ce 0x272a4fac9f5055d 0x245440249cb8762 0x24563fe880f175a) (w 0x151a5f1c3651761 0x110204cc0970132 0x11b43e94be586b2 0x28c42224be78e52)) (q (w 0x2ce427a865a97d3 0x11bc3de465b8af6 0xba4568cad10e46 0x167e208859e9673) (w 0x1bfc3ca81511205 0xe2481c13308d6 0x4fc2fb4039827e 0xc2a2fbc6630cbe)))) (q (q (q (w 0xe42394beb9556 0x284c3938beb08aa 0x1cac11988c1110a 0x22142cf88d508da) (w 0xba409982e71156 0x19042fb84de8073 0x23544a1830b09e6 0xe6c555834706b2)) (q (w 0x167c46088850072 0xb9c4558be703aa 0x4cc236826505d2 0xb8417488851496) (w 0x157e204855e8073 0xe42cf8aef147a 0x2bd44a8830a8bef 0xe406b840f064e))) (q (q (w 0x2bd646d872a95df 0x1f2c27a82331795 0x11bc3e187c51102 0x11bc3e04af595ea) (w 0x24dc57a4bcb8e4e 0x22bc5e5859f117e 0x2fae0a486de95eb 0x24fc22b82e715e9)) (q (w 0x12042fb803915de 0x1cac23787c495eb 0x2bd61748af497db 0x2dcc2a581d51001) (w 0x207410e89150ace 0x17fc301882911a2 0xdfc295822905ee 0xcca295c57b068e))))))) (q (q (q (q (q (q (w 0x14ac222892502c6 0x14ae22b8473027e 0x2006369846f0dbd 0x1bc448ac2df1561) (w 0x9ca5b9c72d0e62 0x38c01b82a5030a 0x38e06b80070056 0x62c0cf84d10a55)) (q (w 0xffc492816301c6 0x250c34c89d5088a 0xc1445f88af05c2 0x167c24085f708e6) (w 0xe449f84570826 0x2ac2071caf515de 0x67e3bb877b1172 0x38e17382e901c5))) (q (q (w 0xcac1e384850949 0xe407181a914d2 0xd8c1af841481c7 0x38c5e78483127e) (w 0x105617382e10072 0x67c5da89170acd 0x15ec17b8603103a 0xb84139419f9242)) (q (w 0x134c0e48185054a 0x13bc10581ec8393 0xc417082e70a4e 0x103c49f835f0392) (w 0x29a419584a3077a 0x38c5e784150352 0x1c002803901ae 0x38e0bd80398b3e)))) (q (q (q (w 0x7263ef84690e4d 0x82e3f484690e61 0x9ce3ef84670f81 0x10563f184670f89) (w 0xd52268c4670d81 0x2b421aac88108ce 0x38c01c82e911b2 0x38e4518ad08073)) (q (w 0x17f2295c8b51219 0xb84099846d11e6 0xba424082570072 0x167e4308a4b10c2) (w 0xf1c2fbc29f0a8d 0x5d422b88b08ef7 0x95c01c877b1252 0x1d0a3bdc3c70a8e))) (q (q (w 0x2baa3a1c5fd08de 0xe42a3877b053e 0x11bc3e5477b878e 0x2f3424048b98e62) (w 0x167e2cf83c70ef6 0x1d2e2fe84690e95 0x24363f184690e55 0x1c5e3b684690e2d)) (q (w 0xe723b6c4030729 0x10441cc4917880a 0x2b4448b85f6924b 0x17de2cf817b01aa) (w 0x17dc24083690ed9 0xe4068874b15a2 0x3562cf817b01aa 0x11d418688351175))))) (q (q (q (q (w 0x151c20384110a92 0x9a613483cb0a8a 0x21722fbc4690f31 0x2434134874b077e) (w 0x35420780390392 0x157a1dfc59f02f6 0x151c2a082610822 0xefe2cf817b077e)) (q (w 0x1d2c1df83a30901 0x24340e4803904d2 0xba42cf817b01aa 0x1caa06ac59f1672) (w 0x5ee393872d11a6 0x17f2134c8d30fad 0x1c9a1dfc86708da 0x24122afc7d108da))) (q (q (w 0x11b4395459f89ea 0x211458045fd8faa 0x278441a868707de 0x11b439688c711da) (w 0x196c44143ef9182 0x22ac11988c10952 0x11b413288c71292 0x135c17082e70266)) (q (w 0x157c43880d5110a 0x120c51b8be70bfa 0x196e442887101aa 0x111a1f7c3ef17cd) (w 0xd0c49443d187a2 0x15ec4df4343881e 0xb84586476d8952 0x15ec2a5876d0aea)))) (q (q (q (w 0x4431f887b09ea 0x1044322485d8072 0xe430c860f10ba 0xd0a42ec65b01aa) (w 0x253c564486786b2 0x3441e48aeb10ce 0x217632d803910ba 0x234c0bd84690fc9)) (q (w 0x1c5a0bdc90d0392 0xb9c09f81c90b3e 0x167e486820b08e6 0x1f863f084690e51) (w 0xd0c3f089390b3d 0x2b4401c874b01a2 0x22ea2cfc65b10ba 0x196c42e859f0822))) (q (q (w 0x21765f187428b3f 0xf242178a4515d5 0x120c01c885d01a2 0x21762cf865b01aa) (w 0x1d2c068860b0685 0xe42cf885d15a2 0x167e47983438cb6 0x10fa3a5c76d10b1)) (q (w 0x10044aa476d86c2 0x219e23787c690bb 0x23444d088c708ee 0x15ec27a85190cde) (w 0x1ca423787c2918f 0x219e433872c922f 0x10fc42283a91601 0x231c28c83470cde)))))) (q (q (q (q (q (w 0x13d42bd84a90a96 0x196a28cc867122e 0x278242ec34310ba 0x22fc2a58b0111de) (w 0x2bac1d488c78822 0x2fb432d803910ba 0x245c06a88671172 0x1d2a2cfc59f1796)) (q (w 0x253c2cf474b8a96 0x120c536459f8cb6 0xd0c2cf80d506d6 0x120c2cf836b0c9e) (w 0x236a1b5c34301aa 0x24340e48473027e 0xdac45d82e70e2e 0x1f94234872c8b3f))) (q (q (w 0x82c224874a8e2f 0x24340e488bb0b3e 0xdac3f080d50e2e 0x2b441d1865b0822) (w 0x20d206ac34306d6 0x11ac3e443438d4a 0xba406a436b8fb2 0xbe017839c81ab)) (q (w 0x5e456e43a38072 0x21c450989490736 0x24d40bc88788b3f 0x21c450984730736) (w 0x11c434c86b48cb7 0x1ad2352c411081e 0x354352836508e2 0x1f964a784728d4b)))) (q (q (q (w 0x992352c3a30d4a 0x1c5a2fbc2e10bee 0xffc09f89251562 0xe0c240839d08e6) (w 0x24fc45d89430a0a 0x82c2088409081e 0x250c1c186f4906b 0x20d237ac39d0632)) (q (w 0x1a9410585f705a6 0xe6a1d1c3a301aa 0x4940b345f78d32 0x1a641a08a948d4b) (w 0xe8a41ac39b06ca 0x79c12543a385d2 0x217616f888683cf 0x1112430c3a310c1))) (q (q (w 0x2c02089c3610226 0x15ec4ea83a90cf2 0xb4c23787948cf3 0x219c45c8ab116e6) (w 0x219c2a5867890f3 0x141424089170ef6 0x103c49f89431172 0x2f2c06a8411117e)) (q (w 0x3561d1886115a2 0xe8e3f484670f95 0x1cb206ac2e901a9 0x4cc236871b159a) (w 0xd9c4ab84448cf3 0x39c168891086cf 0x11d422186f109c2 0x75412b83cd13e6))))) (q (q (q (q (w 0xd1c06a802317ce 0x220a011c8711592 0xd9c1df80230cf2 0x4cc455846d04ca) (w 0xb8401c88c105ce 0x11cc09f8871110a 0x22144388a930ada 0x2a644a4402381aa)) (q (w 0xba4011456d93ba 0x5dc5d3862e8047 0x228c06a462f890a 0xf2448746798046) (w 0x210a3bdc1130e86 0x21861e383ff090a 0x21e44688a250731 0x1d0c42681030bfe))) (q (q (w 0xb9c1a38361115e 0x22e43bd8443087e 0xe449f8473027e 0x19e401188bf0812) (w 0x1e54237871a91b7 0x245c43088da91df 0x8c2078bed01aa 0x41c43c48db8cf2)) (q (w 0x10bc56483c70e86 0x236c170835f06c6 0x8c239893f027e 0x41e01c8679117e) (w 0x41a3b6c76d132d 0x10441748023129e 0xe9436041078046 0x134435e487988ce)))) (q (q (q (w 0x19e40838b3889a3 0x1bfc2338702820f 0xb8427e88ee88cf 0x22fc43388b90a96) (w 0x8c239813f0822 0x18ba46dc67905d2 0x1db41cc8a950936 0x236c1e3842f087e)) (q (w 0x8c2088409127e 0xba4568810701aa 0x2b444a780390cf2 0x8e011867905d2) (w 0xe635e846f0d61 0x3563cb846d0e35 0x8c38c846f0f01 0x11cc09f84fc820f))) (q (q (w 0x104445f88b90a96 0x8403d446f910a 0x129401c83870a42 0xcac1578773093e) (w 0x23bc171877b115e 0x159c347860708de 0x219c2bd88b90a96 0x22fc239813f127e)) (q (w 0x8624288850822 0x2a2c16c80b10de1 0x1dec3a188ef0206 0x2184195898b0eda) (w 0x17bc49f840f1086 0x1a2444d85750d1e 0x221420988010ace 0x2fb448b84f5020e)))))))) (q (q (q (q (q (q (q (w 0x22e445f854b0af6 0x104443384850042 0x299c5534021910a 0x1a1c422853708ea) (w 0xea41ff854b0ace 0x15ec010842f1172 0x104445f893f10ce 0x1a6421f4021910a)) (q (w 0x1a1c4228b010752 0x15ec45c854b0ace 0x221420888bf081e 0xe65e58867122e) (w 0xe341ea87bf0605 0x1d2c46388d3066e 0x24fc1b983ed0a32 0x192c24a8627003e))) (q (q (w 0x12a444289010d0e 0x22e4433891708ee 0x104445f803917da 0x7e0108bcb110a) (w 0x96447782c50141 0x2404343884511e2 0x299c45c83a917da 0x120c00f842f06c6)) (q (w 0x219c49f80211796 0x221420888bf020e 0x861ac893e803f 0x8c23683f10e31) (w 0x7c01086b48073 0x1c642368782855f 0x11b439643038046 0xefc46a859e866f)))) (q (q (q (w 0x157c1f78268870f 0xefc1c385fd11aa 0x220c26b89491182 0x7c45882af17ce) (w 0x1cb2134c43f068e 0x7406a846d0072 0x243c13440398046 0x252446088830072)) (q (w 0xe6157801f09ae 0x65c01c83dd09d1 0xabc00f84d71292 0x7c0bc8a4e8073) (w 0xcda00fc2af0072 0xe644189eb0a96 0x8c38c84690f09 0x12240c98a2c82f3))) (q (q (w 0x12642ba84db008a 0x137412c82510926 0x16c18684f3150e 0x7241ce894308ee) (w 0x2344422889b1146 0x159c34386890c96 0x2b44438857b081e 0x1c5c45d854b02f2)) (q (w 0x5ea02dc01f0fc2 0x24342a58ad10686 0x2eac38b81c908ee 0x22ec568887100b6) (w 0x16e242801f0fc2 0x24fa0bcc35b127d 0x5e443e417b8a0a 0x5e60bc839a84d3))))) (q (q (q (q (w 0x82c02d8ad110e2 0x24fc438405b803e 0x21c4208805a855f 0x2154313401f803e) (w 0xcde09f877280b7 0xa543a180a91441 0x15242a2824d012e 0x197c2f7881d0ace)) (q (w 0x41e083857b0cc6 0x26845f6833708e5 0x10fc0278347020e 0x120400f83c70886) (w 0xc244ea839908ea 0x245c45f88b9132e 0x10fc010801f078e 0x136a083c01f078e))) (q (q (w 0x15a423a868711a2 0x2a5418584a7158a 0x15ec21f89d5068e 0x16f419b8a6509e6) (w 0x7c442847317ce 0xd0e2748884866f 0x742f78b5f0529 0x136c12682c30cc6)) (q (w 0x2b141f384750a8a 0xd1c1ac81970686 0x7c0118443087e 0x65a181c303110a) (w 0xc0c1e183431426 0x7c19b85fd09ea 0x220c4608be7110a 0x4fc4824303820e)))) (q (q (q (w 0x28e406a43378bfa 0x181c19b88ab05c6 0x17f427a89010d1e 0x4fc181855f106a) (w 0x2f9c442857b08e6 0x35608388831182 0x22da083cb5f0c8d 0x7a06ac0d50822)) (q (w 0x3544e280d5179e 0x354071887081ab 0xc0e500839881c7 0x104407184810812) (w 0x3545688871003e 0x3544388ad102f2 0x17f206ac94f003f 0x226c2b984f50cb6))) (q (q (w 0x26045f385670d12 0x11242bd84710676 0x115c18588851106 0x38e06a801f08aa) (w 0x1164380846d0de1 0x38a19bc0d5003e 0x230201cc0d50072 0x35422b80391292)) (q (w 0x10e41ca4039803e 0x1434240833d0732 0x292c22a84570b7a 0x115422b830b110a) (w 0x38e06a8039003e 0xe6423a82df11c1 0xc6c1ca83470872 0x115c18588850892)))))) (q (q (q (q (q (w 0x13d401c833708aa 0x35444180e30bfa 0x23cc1df40e3803e 0x115c1858885063a) (w 0xe5c06a801f08aa 0x12041cc8439079a 0x7c22a8be701c6 0x292c06a8039110a)) (q (w 0x115c4a480d5110a 0x228c37a4039803e 0xe45688871003e 0x2eac3a581c881ab) (w 0x1f8424280d5121a 0x82c38b88bb0892 0xe400f887115a2 0xe0c43e894281ab))) (q (q (w 0x21c4071c93f06fa 0x82e01c8ad1003e 0x24fc00f837d0c9d 0x35410582690906) (w 0xe44388ad1081e 0x21f41ff89e681ab 0x11c449f893b0c36 0x21c406a8ad107ca)) (q (w 0x21c44528039003e 0x193a105c03915a2 0xc763ab8399129a 0x189a19bc471003d) (w 0xabc30d830d1066 0x72401c8ad11176 0x243418e847508fe 0x21c400f833701c6)))) (q (q (q (w 0xe4568820b01aa 0x104401c8871081e 0x4ec00fc03910e2 0x7c0ae8bb28073) (w 0xdfc3b980d58ef2 0x11cc09f8039088a 0x38e00f82eb127e 0x1fe438389150ff9)) (q (w 0x218401c8af88393 0x21ec469860e8417 0x18fc32280110c32 0x67a008c34706c2) (w 0x7c0ae8157027e 0x221a06ac20b01aa 0x55c09f8a1f16d6 0xbac06a419f803e))) (q (q (w 0x2a9c00840d5803e 0x100409c84030882 0x7c06a80cf01a6 0x11cc071893f090a) (w 0xf1c01c89408023 0x2172008c4730022 0x1e5201cc3a306aa 0x11c02a40d59212)) (q (w 0x55c01c8466808f 0x11cc008895d027e 0x113c1e04055803e 0xbac31540e388ce) (w 0x1dcc279857901c6 0x180444d82df003e 0x15ec23383a31332 0x11cc0ae8157027e))))) (q (q (q (q (w 0x21e45e940e3803e 0x4e62bd851d0af2 0x154c09c84f509f5 0x134411e82df0aa2) (w 0x159c25b84b50746 0x226c40e88cf0ad2 0x209430086030c0a 0x134402a80e3082a)) (q (w 0x574008895d08ce 0x15ec239813f02ae 0xb943d34011803e 0x38e0a886ac80ab) (w 0x24fa09cc17b0ee5 0x11cc00f813b06c6 0xffc413417b8022 0x2574204803914b6))) (q (q (w 0x15a448084a704e6 0x2bdc01cc603103a 0x119c2688139082a 0x11cc09f815702ba) (w 0x2584008801f0af6 0x460bd895d0826 0x15ec0a780391331 0xe8c4ae841312c2)) (q (w 0x8c15687808073 0x15ec5b787a882f7 0x1dbc1e987508417 0x9cc3b9841484e7) (w 0x154c2a883830416 0x180444d8579110e 0x20742b482df0892 0x119c0a789990c06)))) (q (q (q (w 0x15ec1d1893f08c2 0x104c144894f12ba 0x4e420a420b8022 0x25740a7820b0072) (w 0x118423384130512 0x46008894f127e 0x258c49a8a15003d 0x26e448140398022)) (q (w 0x259c22180e7021e 0x55c0ae83c307ce 0x24d400f84730072 0x1f2a09cc01112c6) (w 0xc243b4420b88d6 0x444b189350072 0x1e0406a86fe8073 0x43c00e846b0f8e))) (q (q (w 0x4fc0ab844301ce 0x7c011847307ba 0xe453b830b12c6 0x444b189350272) (w 0x53c0a986ae8023 0x35609f89988073 0x4445184810605 0x17dc008410f8812)) (q (w 0x1b3c46986ca8273 0xe6c41283470d8e 0x67c480868f0c0e 0x57445181c90272) (w 0x4400f813f02ae 0x43e008812f021e 0x226c2bc84f30ec9 0x35428386011012))))))) (q (q (q (q (q (q (w 0x1c3c51586cd05be 0x7c2bd815702ba 0x200c40887e70022 0x356008812f021e) (w 0x42071c0e30da1 0x26b206ac0d502f2 0x24d435a410f82fe 0x4606a80110042)) (q (w 0xb406ac2e50039 0x4e600f80230022 0x4e20bfc02301a9 0x56c21483dd13b2) (w 0x24d4008801f08e6 0x23540bb40118272 0x4420789628273 0xb40bf8011114a))) (q (q (w 0x5dc087417f803e 0x67e0868a62821f 0x1f6a0e4c40f0021 0x11ac37f420b8416) (w 0x2b4c55042738e02 0x62c2518aa0855b 0x8c43c086df162e 0xbac00e896b08d6)) (q (w 0x259c1a0833b05ca 0x7c011815b02ba 0x1802157c1c90022 0x266c4cc896d12ea) (w 0x108c1448341029e 0x11244b2820b0022 0x7240bf845904e6 0xc0c15687c68607)))) (q (q (q (w 0x1e5416f83f11116 0x116423580b704e6 0x744b5828902f6 0xb94175842308e6) (w 0xc1400f80230416 0x7241b5817f0022 0x256c008417b855e 0xb7c1e9401182f6)) (q (w 0x44208896282f7 0x66c2d580a282ff 0x25942ff8603016e 0x1d043c086df0f2a) (w 0xd7c17a87bf0f52 0xb7c235823106e6 0x82c00e896b1292 0x1044222827312ce))) (q (q (w 0xb94175813b08e2 0x4fc00880230af6 0x7c0ae815b02ae 0x104406a40a382fe) (w 0x4400f8023005a 0x11c409d8be88047 0x4400f80a30046 0xb625f89a6803f)) (q (w 0x148c0e281ff03cd 0x1e9a051c52709da 0x1bec3cf87a102f6 0x12840dd81e881ab) (w 0xeea0bfcaad097e 0x460118011003e 0x1bea00fc03901c5 0x202a011c6db029e))))) (q (q (q (q (w 0x1fa201cc5850afe 0x38e40287cb130e 0xbca0cdcbbf0fd1 0x18e42ff80e30b06) (w 0x38e15e85f90be2 0x20220e4c011133d 0x1aba0f3c57f0b02 0x10ca0f4c14b028a)) (q (w 0x2f520ffc01101ee 0x226c110420b82c6 0x28e42ff860110e6 0x160c55c8b7901c6) (w 0x1f2c3de840f05a6 0x38e00884490f86 0x2ae436f814f0dfd 0x1c0a139c413081e))) (q (q (w 0x1c22144c723028a 0x52436842ad828a 0x3b416c883a855f 0x1a7c38743038022) (w 0xd3418143378022 0x261c15b83d28687 0x198431c869509be 0x1604591884f105a)) (q (w 0x294a15bc01109ea 0x118a1aac01116ee 0x29cc23f83830eae 0xdae076835486c7) (w 0x1a5c2ff85491255 0x442c182d91472 0xe365598354870f 0x205a1cbc01115c5)))) (q (q (q (w 0xe8e0088b2b0162 0x22721dfc88d079d 0x17c41df43c18022 0x250a1dfc5ff0c02) (w 0xb4c1aa43cf8706 0xade1a682b686ab 0x2eea1eec011131d 0xdaa1f7c01100e2)) (q (w 0x441df436b85b2 0xfc60c78296877f 0x1ffc3858b9b0685 0x1c406043438562) (w 0x38e13980e28803 0xcdc23e80ed077d 0x1a74253822905a6 0xd8c2c184491336))) (q (q (w 0xefc27a8bb884e7 0xb4c1198b3510da 0xbac06082730686 0x38c20885830892) (w 0xd52071c01106c6 0x160c22480e31566 0x1c0c0a7839681c7 0x280c20980e30dc6)) (q (w 0x9ce20786aa81c7 0x1c2c0a780ed070d 0x8cc41e43438dd2 0x160c00882eb0182) (w 0xaba1a1c4130686 0xd0c1c642af828a 0x9ce2c1827305a6 0x1b8c381814f1481)))))) (q (q (q (q (q (w 0x1124231838304e6 0x38c2c1841307ca 0x2682071ca030022 0x207448d4273869a) (w 0xbcc2ff86031256 0x112445a8587029e 0x440cd87110fd2 0x104c50188110dde)) (q (w 0x1002071c0e30822 0x4441643438022 0xe1e1228a5086ab 0xaea1c6c23305e1) (w 0x4440c43bf9566 0x160c2c388108803 0x26941148a228807 0xfac39744158022))) (q (q (w 0x21cc3e4870f1006 0x112417b85ff1446 0x288c5bf43eb8022 0x100c4d282290802) (w 0x8c20a442f8022 0x53c36944158f4a 0x10bc25382af066e 0x105420182e51336)) (q (w 0x38c1f2841308c6 0x9ce23a8272866f 0x1a541d488d10732 0x1e8416f80d507ba) (w 0x1e543cf87a70df6 0x8cc1f540d58806 0x100c17281c916d6 0x2dac5c28b7e87bb)))) (q (q (q (w 0xf7431543eb8022 0x112407180d505c6 0x1bc21eec3371266 0xb9420ac6d3029e) (w 0xabc20a442f855e 0x35421783dc855f 0x35622480e3066e 0x35219bc9bd0f95)) (q (w 0x24fa06ac4090826 0x27b42be43dd879e 0x10be37d84158022 0x1e9c21784130045) (w 0xbca217c40301c6 0x100c2be860707d6 0x171c31583dd0022 0x118c1c1837d085e))) (q (q (w 0x24cc06a83630812 0xd8e0a2871081ab 0x3541728413055d 0x100c20a40d5885e) (w 0xf7606a87030fd2 0xf740a282e50e45 0x35438180e30f32 0x38e20986da81ab)) (q (w 0x1ada1eec5830fd1 0x3521f5c6c50326 0x16f418540d58822 0x352217c45f08c2) (w 0x160c25c40d59406 0xe0c1be85c68867 0x64c58a8726887f 0xf7c1f482668883))))) (q (q (q (q (w 0xf7e1738b7084cf 0x26942778229164d 0x1e3222bc37d0706 0x2b6a22fc7f70326) (w 0x148c2ec8475094e 0xdf41c1845709d6 0x119e0088a2288af 0x11a637881510d61)) (q (w 0x11a21efc01107bd 0x22043e441e983d2 0x4de008813688d3 0x10d21fac01107e9) (w 0x4421844358022 0xfee00883fa8863 0xfda1fec01107f9 0x4421b43f78022))) (q (q (w 0xe4e0088392886f 0x26c2235c0110ced 0x444f7446d8022 0x11c600889f088df) (w 0x17ea251c0111061 0x442be44a58022 0x1346008887e8973 0x213a26bc0111391)) (q (w 0x444d144e98022 0x13ee008889689df 0x274227ec01113c5 0x4450d45078022) (w 0x30600880c08a33 0x1dc227fc01109fd 0x4435445218022 0x12600880488a6f)))) (q (q (q (w 0x7aa2afc011142d 0x4452341eb8022 0x15ee00889c28ae7 0x2d5a2bec0111645) (w 0x44110459f8022 0x13de00884f68443 0x23fa2d5c0110ce5 0x4453c45c78022)) (q (w 0x17ee0088b068bf3 0x23922fec0110d25 0x445bd46058022 0x186e0088b848c33) (w 0x2e1a317c01114b9 0x444d746458022 0x192e0088bae8c8f 0x2e9232dc0111751))) (q (q (w 0x4434f465f8022 0x19ce0088bc48cc7 0x271a33bc01113e9 0x18e427440118022) (w 0x30233cc583098a 0xdfc50c468985ce 0x203a349c5270736 0x7044ac46978b06)) (q (w 0x12fc5a98529054e 0x70628585050902 0x1e443fe80b711f5 0x160c3ed86ef12de) (w 0x1a6417483328d33 0x28145b282410c56 0x90621084250822 0x2e7234fc9d707f5))))))))) (q (q (q (q (q (q (q (q (w 0x1aa6122858305d6 0x90413086990182 0x132c4e084250822 0x27742918481094e) (w 0x15044a481c10a4e 0x70621284210a8a 0x41e58881070e31 0xfd2120c5830fb5)) (q (w 0x1a164b787fd0d0a 0x270425382410b06 0x108420884811596 0x2634398469988ea) (w 0x11cc073813f0276 0x136c1a683dd088a 0x18c431688490cc2 0x1e443e580b707ee))) (q (q (w 0xe6c2c188050dde 0x142c1bf82a70482 0x27745a9847f09e6 0x104423a89490d32) (w 0xa9e0e083a9084a 0x127c1b3832902e1 0x104425f802d0942 0x88c14e81ac8653)) (q (w 0x98c0ae82ec835b 0x59a111c33f0496 0x9b4053812505ca 0x29e0c38207048e) (w 0xa0c12282eb0d49 0x29c19f82230502 0x2d9401b802a814f 0x6b40538261053e)))) (q (q (q (w 0xd8429384cb02ea 0xdfc1c08a95087a 0x2a3c196809b084a 0x252423984210822) (w 0x82408e80468057 0xde293838900ee 0x1cc2023c29b10c5 0x212409b80a78b06)) (q (w 0x7408383f70c62 0x15bc265833f04c2 0x4ec01b850b008e 0xac22280e70586) (w 0x11cc4a4813f14ce 0x26c19483a9084a 0xa9c45681c10a86 0x160c3c8402b8822))) (q (q (w 0x11e2c186ee806f 0xc0a08ec5830ff9 0x18c315413b889e 0x2a541cd41758d9e) (w 0x90c1248174835b 0xe6c2c185c30f96 0x14a454a85230a16 0x15ac2ad84211292)) (q (w 0xac2b58acb0056 0x22b42ad800e8057 0x5d62c187ca801f 0x302015c41b0055) (w 0xac34b41c185d6 0x3042c18b8a8057 0xdc0c98456840f 0x241c00782e90902))))) (q (q (q (q (w 0x1aa40608b63040e 0xe6c26581750b06 0x277408e869d0a46 0x108449d89490706) (w 0x104401586970836 0xde44883fc801f 0x3e0158391001d 0xae38382d90f39)) (q (w 0x2c2a08ec8750a41 0x21f2103c1371036 0xbac396422386b2 0x92617287a28487) (w 0x1a22141c2e30181 0x17c344429b9652 0xf5404688e6853f 0xc0e1e489b2854f))) (q (q (w 0x2ac06e8083026d 0x54459d870c8107 0x181c23e43298d96 0x1ddc119832d8972) (w 0x1cb417282eb0f46 0x160c4be870d028a 0x15a21b0c329101e 0xbc4301881d1492)) (q (w 0x20341c185270452 0x1c34212819705be 0xca41b0880712fa 0x135a194c80f0b06) (w 0xca423943619136 0x5241214329827e 0x201a121c3290dd6 0x90c3bb823311c6)))) (q (q (q (w 0x1b2c0a4872d0452 0x90e19486eb02a6 0xd542ff847d0491 0xca437581490e5a) (w 0x90e121880f0b06 0x10da124c1d509f9 0x11dc40143298762 0x2cc4bc898c86cf)) (q (w 0xe4621286ef0292 0x10f65658485134d 0x18b41ce88371519 0x129c45083e308ee) (w 0x28c44028a9507ba 0x2cc5ce839b06b6 0x175c51481570e62 0x1044120800f0a22))) (q (q (w 0x100c4a48425008e 0x3ac1c840478866 0x3c1cd8a3107ba 0x1c4421984110482) (w 0x1521adc403008e 0xd6c05380470336 0x1c5202ac4031462 0xf741d8805510aa)) (q (w 0x90400783471462 0xe6c21984030822 0x11dc275880480ab 0x1ff424184a70d0a) (w 0xf744ee85230762 0x3c29689350706 0x252420882410842 0xd6e02a84330806)))))) (q (q (q (q (q (w 0x1dc12582eb02cd 0x149c1c484cb0412 0x252423984250a46 0xf7203bc4330806) (w 0x141440288cb0c22 0x14b43fe807709e6 0x11c2088241001e 0x25241ad805502ea)) (q (w 0x10f203bc4330806 0x3c2968077097e 0x15420184110866 0xf45b6850280ef) (w 0x1a3426d84e103ea 0x194c32689d70cba 0x129c3428493076a 0x3c40284770a46))) (q (q (w 0x1ee43af83730a22 0x25bc3fe834702ea 0x252403b837f13ba 0x100c20882410866) (w 0xb04051420980aa 0x3ac0cd80a70f4e 0x82453b83dd0d42 0x24ec4ee87fd0906)) (q (w 0x5d403b834706fe 0x14b4023871100aa 0x10441208421001e 0x160c21984031292) (w 0x15631c8986808f 0x1de0fd81f50579 0xff2051c3551375 0xd542ff40a78762)))) (q (q (q (w 0x192c103879882eb 0x7ee0a9867683eb 0xfda104c1490745 0x113c1b542418166) (w 0xd5c11a81dc8497 0x10dc0f9804506ea 0x18e415f82bb03fe 0x14f4340867f0b46)) (q (w 0x5244c641ff81ee 0xafe4eb83fc846b 0x135a1abc1450dfd 0xd4c5be435b8a76) (w 0x1d84226844b086e 0x135c4348313061e 0x157a187c34d0d22 0x1382189c48d090e))) (q (q (w 0xc3a1a9c16b02de 0xec4348831305f2 0xd3426b865d06a6 0x7ae07581ea861f) (w 0x13409982e50e41 0xc4e02384e8809b 0x721a9c0710505 0x1984277436b85c6)) (q (w 0x16041aa89ce86eb 0x86414b438989ea 0xe8e02680a28723 0x1dac11983dd808e) (w 0x10ce11980a28807 0xe6c1ce835915b1 0x115e2c48432887b 0x9dc24fc0870b29))))) (q (q (q (q (w 0x17bc1798293052e 0x12e411d82370c0e 0x9dc2ca44a18146 0x7417184028a17) (w 0x32e0b080ca8807 0x208229dc355107d 0x149c2918229094e 0x11c253853a8adf)) (q (w 0x184611483a28b87 0x27ac2e1862b8a52 0x11c20187d50fb2 0x192e02682f68b87) (w 0x12fc1ee82290a51 0x100c3ea84830b86 0x170e4f5853a87bb 0x8ac29f825b0525))) (q (q (w 0x1254034806f045a 0x16ec0c98275043a 0x170c3ec84cb114e 0x100c3ea8783094e) (w 0x12e42f785dd0fae 0x1dac3dd84ef106e 0x78c326c62b06d6 0x100c3ea801d039a)) (q (w 0x1f54228864c8ca7 0xf761ee86530806 0xdac3b582170745 0x8a405143a387ba) (w 0x2e4c45387d887bb 0x100c3c184a70b86 0x13bc41b876b0fae 0xe8c3e9862b06d6)))) (q (q (q (w 0x1f521d1c4030faa 0x170a315c4030c56 0x18ac25f87d9094e 0x125a2e1c4030faa) (w 0x129c1d184ef106e 0x1f443c181930c56 0x11c1b5876b0b86 0xe8e02381c886d7)) (q (w 0x97c23d86090bc5 0xa4c14b8495010e 0x13420a44978326 0x2e3a20ac7db008e) (w 0x1c044be86bf02ea 0x1dac023804d082a 0x11ba20ac01d05c6 0xbdc55e85071706))) (q (q (w 0x154c3ae45c38a12 0xa5c2b2803b0032 0x179c40e8137052a 0x170c2ff86030b6a) (w 0x1c843b58415020e 0x1d143e782e505c6 0xac43c1804d0f56 0x1f6c023836b0a5a)) (q (w 0x10563ec84a7003a 0x17843038ab505ed 0x21c24b825f0caa 0x97e0c982970526) (w 0x11442ff84750d15 0xb6c2dd82f303c6 0x1146023804d04ea 0x125417b8b8908f5))))))) (q (q (q (q (q (q (w 0x17ac2f388370bfe 0x1d143e7845104be 0x64c02382b1009a 0xd7c521425f89aa) (w 0x132c12f88a688a3 0x14b43ed84a7082a 0x1e0c20187d506d6 0x934149425f803a)) (q (w 0x125e1b587830a86 0x192c11889070d7d 0x1f5402384cb0b76 0x17bc24b85590806) (w 0xd5456a84b90bfe 0x1e0c0c9825f0902 0x12fc00e804706d6 0x100c20a88a70faa))) (q (q (w 0x184200ec01d0506 0x14a43ea425f808e 0x7612f801d0806 0x1cba0d2c1a50971) (w 0xd3421b425f913e 0x100e1b0857886d7 0x20e220ac04710ad 0x100224bc5ff0d0e)) (q (w 0x1a7c27444cb808e 0x9ec47445598622 0x3740db801503ee 0x37606f82f70106) (w 0x24ea0dbc2d30805 0x7de1cd839d0676 0x276a13dc4770fed 0x3741794403828a)))) (q (q (q (w 0x159602384d681bb 0x11ca1bac37509c1 0x11c05145bb83ee 0x1e6414484148b87) (w 0x17860a2870e882b 0x178e3f180f70f41 0x13f2304c449036d 0x18d40f5461184b2)) (q (w 0x18ae43b8a0e83d7 0x28e231ac58109d1 0x1eca325ca8b1112 0x193617d82ff09b6) (w 0x12a4329c0470cc5 0x81427381ee8d03 0x17ea0f7c22717b6 0x18241604227808e))) (q (q (w 0x8c429386cb09e6 0x90c40783c10452 0xb943d182eb0182 0xf642aa4609808e) (w 0x1a5416981b70aea 0x90c051455586aa 0x201c1198685808e 0x182617580c10c12)) (q (w 0x7ba345c2cd02f9 0x149c1cd839d035e 0x6be17382450a52 0xe1415d82cd0b25) (w 0x168c0a6846f0262 0x28fa0f7c0470972 0x203c1aa80470486 0x42346c7a3008e))))) (q (q (q (q (w 0x272c3dd46918162 0x1ef43e387c30f82 0xcbe119832e8d2f 0xc4a053c311014d) (w 0xa7c35c46998d3e 0x1a8605b83fa8d3b 0x11b20b9c09702e5 0x2fac38f462b8c56)) (q (w 0x1aa62c18a388d4b 0x235a355c5891651 0x161c11c46af82ca 0x196e0a0865a8d6b) (w 0x192a1e7c305079d 0x162414d464b8b06 0xa9e17e82a68537 0x191a2c4c5851689))) (q (q (w 0x161c2b740398072 0xbd602382f48adf 0xe20dbc583036d 0xec07d40398ac2) (w 0xb5e16b8ae88b07 0x15da2c3c5a10cb5 0x2e44291436186c2 0x191e05085050a4e)) (q (w 0x196e37180b10f09 0x1c7c3de80f70f29 0xdae07b836a8d7f 0x9ae1e5826b0a8d) (w 0x1cba1e5c0eb0df1 0x17f2365c7271056 0x64c0d246eb9566 0x2720d2c6e50db2)))) (q (q (q (w 0xb7c3d340c98192 0x202a37ac8b50df6 0xc441fa46ff892e 0x13ac5db84f08e03) (w 0x4be4b4812e8e07 0x1c9a38ac40f1285 0x1bda38bc7890186 0x2dc37243e587ca)) (q (w 0x1bde38083f70f12 0x302380c3a907ed 0x156c0ce474396ea 0x2484200419d8e06) (w 0x1d16514893e8ab7 0x1592007c00f04bd 0x1124395817b1136 0x5ee55c86f10e62))) (q (q (w 0xa6a12fc4bf07c9 0x11c21282af02ea 0x1cc455c86f105be 0x15ca0bac25f0e56) (w 0x1cc437883e585be 0x2b5c132474b8e5e 0xb9c06085650be6 0x29ec39886f10e46)) (q (w 0x2ae40ba874b0e5a 0x2d1a0bac449126a 0x17fc2bc82f109e6 0x11c2b283551136) (w 0x1cc422482df02f6 0x1d2e53d8ab90de2 0x1bac34a87610441 0x886559835509ae)))))) (q (q (q (q (q (w 0x244a3b2c24b0e35 0xb64559852110ea 0x1da621282ae8a43 0xb8c06082df0c5e) (w 0x148438d476b8de2 0x1044390876b0762 0xf9439745218de2 0x24d439184490a42)) (q (w 0x1cb438c8ab90de2 0x1cac39881750e96 0x1486208801c82eb 0x1cbc22485730e59) (w 0x1cc40ba874b04be 0x97e1d884fa82eb 0x1bc439882df02e9 0x11241f241759572))) (q (q (w 0x1cbc55c86f10e62 0xe6c38f43e58e5a 0x104449d87210c6e 0x5d439389350e46) (w 0xf9602383e50e5a 0x29ac23a8a0909dd 0x109c4e084eb094e 0xc241c1837d153a)) (q (w 0x14b40078727126a 0x5d4208872107ca 0xb7c1b043099292 0x1cc422483090a92) (w 0x14b40078ab90de2 0x13cc319430987ca 0xd5434a86f11286 0xf94296800f0612)))) (q (q (q (w 0x112455c873102ea 0x152416f8576801f 0x1a5455c86f10892 0x1cc4395858106aa) (w 0x11d402d4309801e 0x354208872f063a 0x20dc0ba8727126a 0x1cc4395858109de)) (q (w 0x1c6a02dc3e5001e 0x11d4013431d8506 0xd8645e84990e5e 0x64c1b083f3052d) (w 0x1c6c1338719063a 0xd1c21884351566 0x1c8c22489c10736 0x18d431c8ab9126a))) (q (q (w 0x12e42f781750e4e 0x1cac2c084ef106e 0xc241f2800f0e62 0xd8218ec05b0e42) (w 0x9921bec28d0326 0xdf438c87650562 0x2ae437889350e46 0x13bc41b81750e4e)) (q (w 0x3c398872b0b02 0xc2a132c3e50612 0x92c38d843f04ce 0x10d4022814c84cf) (w 0x1bac1df89cd00ee 0xb8c38d82d91566 0x1c641b0818f032a 0x29ac13280c104ce))))) (q (q (q (q (w 0x1c7402d8721063a 0x24d439184490e4a 0x18d431c8ab90de2 0xd5434a81750e4e) (w 0x13bc41b84b90b46 0x3c398872b0b02 0x1ca202dc30907ca 0x16e007805b02f6)) (q (w 0x189a03bc2e70f19 0x1bea0bac31108ee 0x2aa43cc80eb1566 0x5ee0ea85fc81d7) (w 0x1e12132c14b0d81 0x51438542679702 0x1c43743098e56 0xd8605e8b2c863b))) (q (q (w 0x3521bec47f0131 0x11dc3ce43bf9146 0x24743c543e58f3e 0x10fe0ea884a8863) (w 0x2ab2275cab9128d 0x13ee58985250376 0x1606364814b0e55 0x5240a580cb0d59)) (q (w 0x185e56386168c67 0x1c1a360c0f7086d 0x1c8a375c7fd05be 0x23b4365472d84ca) (w 0x1c8c4e587288d97 0x524397474b8e4e 0x8a42fd47658dda 0x3cc4c6476b839a)))) (q (q (q (w 0x1cac116822b1576 0x1ba43da87ef0eaa 0x12e4303862f0802 0x1db64eb83f681e7) (w 0x168407581350cbd 0x197e02383130a0e 0x1bbc3988ba31319 0x106e20d89c08edf)) (q (w 0x3cc11484c90d26 0x168400982d30646 0x11c25c86070626 0x235418985a10ede) (w 0xb9c06084250266 0x2c3c32f871a8027 0xb9c06084250026 0x4fc2eb82ae8027))) (q (q (w 0xba4212801301e7 0x4e1708a8f0822 0x7a206bc0d71289 0x134a191c2af0d5e) (w 0x128a0e5c3450396 0xbc433486130aa2 0x146c25a83550bfe 0x15d21a2c3550cde)) (q (w 0x1c3a264c2f10a2a 0x2f1c276455188d6 0x6ac2028ae68cbf 0x1a4e46c8afc880b) (w 0x1d4207ec15501f9 0x5560b5816f13f6 0x14c42aac6830aa9 0xb5426e84ff150a)))))))) (q (q (q (q (q (q (q (w 0x168c2be866109ea 0x1dbe16983890972 0xa522aaca850aa9 0x93c354857b0252) (w 0xb4c25c85ef0c0e 0x283c07b84528253 0x155431e82591226 0xb4c25c85a3150a)) (q (w 0x114e09481b706f2 0xfd43e48bab0265 0x188426c852f0726 0x5c1fd44d993ae) (w 0x10b404683b70b2e 0x1fec26c853d1342 0x1d6c30983390956 0x13a44eb87f10f6e))) (q (q (w 0x135c33d857d0cc2 0xe241ec851103ce 0x76427a81b705a6 0x12ea0ecc6250f4a) (w 0x764180837b08ee 0x6dc2be86610a2e 0x79c27a8555150a 0x8dc0be87a50a22)) (q (w 0x7663f8823b0eb6 0x114c180c2eb0e5d 0x244c24281d90a6e 0x1554060852d04b2) (w 0x1d6c19682330ede 0x79c25c85a30fe2 0xb4c1c483d90a22 0x1e9440184f5036e)))) (q (q (q (w 0x4a418088f6836f 0x12e42d181b705aa 0x4a63d2851103ce 0x6de09b805d01dd) (w 0x28a0ecc2e30d19 0x182458e40a3845a 0x11c1aa41e78eee 0x26641dbc5ff0603)) (q (w 0x90c0b1870d07f7 0x8a446681e7101e 0x10cc40341e78d0a 0x90c023877703ce) (w 0x141c044843683cf 0x90e274863901e2 0x2c428382b50529 0x79a216c4b90bde))) (q (q (w 0xad423741d983b2 0x72602385070392 0x173c12a83af0a79 0x27e433286670b16) (w 0x7e40dc85150a06 0x17ec19c803f0036 0x19ec277883712be 0x11dc1ba837709ae)) (q (w 0x7e62c1813683cf 0x95620886810dd9 0xdfc12a89430dd1 0x1b9449f840f0822) (w 0xad41cd86de856b 0x30215ac6df1146 0x1b921bfc2e70baa 0x141438a425584aa))))) (q (q (q (q (w 0x24fc20882550dd2 0x4fc114846684ab 0x149c20886ed08e6 0x14ea1d7c93f0a0a) (w 0xefc2bf81d90a96 0x129c1d789350dde 0x1bb449f840f084e 0x7621d7c2550822)) (q (w 0x109e20886ed08d6 0x109c3ba83ff14b5 0x954204840f0822 0x1bba12ac6ef075e) (w 0xb0c2a243af88d6 0x44e08983c706de 0x19e43688745173d 0xb9436982e30dae))) (q (q (w 0xad412a86e70dde 0x1b8c49a81128587 0x76425185490586 0x24fc2078047075e) (w 0x9541c584110dda 0xf1c4fe4113856a 0x129c48c86e88587 0xebe2b183890aea)) (q (w 0x15242a582c303b1 0x1b6c20886ed075e 0x12e42d1840f126a 0x44c1aa86950d0e) (w 0x1b6c16982550dce 0xb0e02386ef0226 0x13bc186886b10a1 0x14442c283a51086)))) (q (q (q (w 0xebe3a286ac874b 0x18ec29386070521 0x1464076843509e6 0xeba076c2d3089e) (w 0x1b4427586d300c2 0x103c239813f01da 0x1b8c1a681130db6 0x95437382b50586)) (q (w 0x104437686ef0afe 0x76416c857281db 0x112455c83bf0da2 0x1044376840f01da) (w 0x1bbc16181130db6 0xe94330827281db 0x1d14356857f09de 0x1ba427a85190da2))) (q (q (w 0xd34377857f01da 0x44c36d82c30dc6 0x1b9c20886ed081e 0xe22076c2b504aa) (w 0x1a0437441138a96 0x3b437284110dda 0xb4c1ea857684e7 0xb5c29c8253095e)) (q (w 0x1a1c34a867d0ac6 0x152c1aa84d10abe 0x76423b86ef0afe 0x1b941b986dd0daa) (w 0x13cc38a42538dda 0x9cc2bf82d30aea 0x1b6c2bf83550d2a 0x9ce20886ed01da)))))) (q (q (q (q (q (w 0x354239813f0d51 0x181c1398549147a 0xe2c377857f0972 0x1b6c12986ed0902) (w 0x95437382b501da 0x128a129c411127e 0x104437686ef0afe 0x9340d286d684e7)) (q (w 0x7644db854305c6 0x15fc13985490a96 0x3b424082530dde 0x3b620886ed04aa) (w 0x17ea0d2c61f03b1 0x3f2129c5fd05de 0x14c56740db81b6 0x229418540fd873a))) (q (q (w 0x96410a8b0884ab 0x9ce57681d8842b 0x41c148c0b101d9 0x7860f085f6856b) (w 0x762161c0b10db5 0x11d429a82d78a8e 0xa4455742d98752 0x10441f1801c874b)) (q (w 0xefe06583a4875f 0x100218ec31d03b1 0x11c3d088530612 0x109e12288cc8803) (w 0x7a4219c05b12e1 0x12be15784538846 0x12d602384b50cc5 0x128c25b85710689)))) (q (q (q (w 0x134440e82ef0b12 0x12ee02383550cde 0x128a178c04705e1 0x184c1788a850aa6) (w 0x12d425d82c70896 0x1c141aa85ff0d2a 0x51418486f30dfa 0xdcc2ce8289008e)) (q (w 0x12bc2f0819706c6 0xd563b482af027e 0x3020d0c1a10865 0x149c35782450b5e) (w 0x5144b881970706 0x7a41aa82af095e 0x1ef430c879486ab 0x1b121c1c0710f96))) (q (q (w 0x11f438d44338296 0x11c1c644af8e62 0x1ac40a486ac871b 0x54c0a586d28977) (w 0x277c3ff44bb8976 0x136607b8a0a89af 0xfae1f580631541 0x762274c74703b1)) (q (w 0x9840ec43c7878e 0x98e13181d884c3 0x762281c54303b1 0x15140ec45158a82) (w 0x11fe23f81d88a2f 0x121228cc85b03b1 0x11c17b44858a5a 0x9c6296827085ef))))) (q (q (q (q (w 0x15a2297c0470acd 0x11c2b14535808e 0xf0e1e181d88a6f 0x14721e6c3cd03b1) (w 0x11c2bc451d808e 0x146e023851a8a77 0x15da2a0c0470ae9 0x14b41374543808e)) (q (w 0xbce02382f284df 0x120a28fc0470a3d 0x25fc0ec44838a5a 0xe661cc81d88a8b) (w 0x11c2237c04708dd 0x296c0ec4471808e 0x158e41381d88a8f 0x12e2251c0470945))) (q (q (w 0x11c26844b9808e 0x13be02384ee89a3 0x76227ec04709f9 0xf840ec45678eae) (w 0x141e023850687c3 0x7622b4ca6103b1 0x14b453b4575915a 0x15e602386368aef)) (q (w 0x7622bfc77503b1 0x2b1c0ec4583958a 0x16be4f981d88b0b 0x7622e7caf303b1) (w 0x28cc0ec4027804e 0x17ee56a81d88bc3 0x762304c047105d 0x14b4183461f95a6)))) (q (q (q (w 0x1260238048860f 0x7622afc0470abd 0x169c0ec4287850e 0x18864a581d88b4f) (w 0x76231bcae703b1 0x11c2bd42a98552 0x18ee0238b2a8af7 0x76231ec92d03b1)) (q (w 0x11c27b46639642 0x19964fb81d889ef 0x762048c09103b1 0x2d240ec46679026) (w 0x17e602385f88cf3 0x8e22fec0470bf9 0x11c5b34239808e 0x1a360238b968d0b))) (q (q (w 0xe2322c0470c89 0x2f3c0ec40398a5a 0x19de02386768d5b 0x4212bc25703b1) (w 0x2640ec4011808e 0x82602382088133 0x76206ac0d503b1 0x11c12546d197a2)) (q (w 0x14b4234424b83b2 0x7ee02381fa88d3 0x1842201c0470805 0x11c2504611808e) (w 0x1a4602386908943 0x37236ac04713b5 0x188c0ec40dd808e 0x156602385588c47))))))) (q (q (q (q (q (w 0xdd2187c047061d 0x14b434b4375808e 0x1b5e2968aa48d2f 0x7621adc04706b5) (w 0x14b41e846f39522 0x14b6023855a87a3 0x922110c0470441 0x11c12f4249808e)) (q (w 0x9ae13581d884bf 0xf720cec19d03b1 0x11c05143dd808e 0x156e53a81d88147) (w 0x7620bdc04702f5 0x185c0ec437d86fa 0xcb6023832c8c2f 0x1daa202c40503b1))) (q (q (w 0x11c3654705808e 0x132602384c88d97 0x15521a2c0470689 0x11c2164555808e) (w 0x90e0238242885b 0x7620f3c04703cd 0x11c12941d98d36 0x94e2c68970808f)) (q (w 0xc4a2c6c8530f41 0x14da02ac44f00aa 0x4743a7469b8a96 0x13bc23b8b4a823b) (w 0x1e7c024879c8e1b 0x1e745c9877c8e2b 0x96423747478f3e 0x1d5e12c82488e9f)))) (q (q (q (w 0x1dae28b85490945 0x1e3a3b7c2e50e31 0xb943be477188d6 0x1be40a789988ee7) (w 0x109436c83010bfe 0x1dd63c887710f22 0x1840738be50f01 0xea409a86b71476)) (q (w 0x275c1f183f70f0a 0x118436c83130b42 0x2524212801d1622 0x1dd4235878f0822) (w 0xa2a230c7910e32 0x223c268477782ae 0x1e423bdc3e30ef3 0x11840ab85d70ee2))) (q (q (w 0xedc17844618eea 0x1df4230824a8ee3 0x94c3c2879105ca 0x51438c814f0db2) (w 0x1dd637c81510d6e 0x1dd23c1c053032d 0x1dca3cbc9371676 0x52438c879108fa)) (q (w 0x1e323b9c7970db2 0xbbc163853b0d46 0x1cdc3c387730452 0x1a543c787910efe) (w 0xd0421083010bfe 0x24dc2248ab9066a 0x3d406e42c78eea 0x1cdc3c380b3131a))))) (q (q (q (w 0x1dbc059c2c70efe 0x265452684348683 0xeac1d980a9016a 0x2cc37b85590e32) (w 0x17fc36c87370f0e 0x275c2d083010b52 0x2ce3c483130c72 0x2d600e86171586)) (q (w 0xb1c38c81070021 0xadc2de878c8757 0xdc41cd87810166 0x1e2c00e83ab01b6) (w 0x11643c28791016a 0x11245de83350676 0x4d4514846108e6 0x2ce0b1897d0e8a))) (q (q (w 0x17fc00e83410db1 0xc4c2d083010b52 0x1d1423984590f0a 0x2cc3be816312fa) (w 0x2d61cb87908167 0x1d8a06dc77d058e 0x1adc16382e30cee 0x1b42059c0b301b6)) (w 0x226c2a040db86be 0x296452a42b78c02 0x66b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1035926881885814886),(6,98967590625448),(7,1085489019654225950),(8,409860003831472150),(9,136903090692231),(14,14362787926),(15,85772108693537),(16,120410953343179),(17,837755302798901281),(19,9187577556224219463794),(21,8486340029207381065789),(22,9187564043226314358990),(23,126458200187014),(24,8892398125847945208020),(27,1292580927314640918),(28,131956831363187),(35,2176927492972508094490),(36,517972787932479526),(38,14362001441),(42,4612167953620597448730),(43,111611974123661),(45,121509457936414),(57,193138595101796551330933850118),(59,131953140301878),(65,10552798635651793887251),(72,8338910223695174844530),(76,124255217016946),(79,1080977169931173935),(80,129207784546474),(81,3154452512),(83,103367400792108542871592982),(89,12215099446),(90,100059517992992),(96,1425454),(99,1080950779504353297),(100,64987511238522682488291475),(101,1286297),(106,995415378846400626),(107,968389382498607239),(109,8670960626972464095346),(110,435608955238972840954431149745904334061578),(113,118209982709784),(117,8043618172539943247899),(118,14429650968),(119,117570471193471488694116358),(121,136899802103841),(125,1825580289944514897476308764278790),(126,7637875372410832879761),(131,963870386419859479),(135,1080993112984207494),(137,4612231017211802509372),(142,37782326473739374294351901),(148,74962034730071763123576887),(151,119860660273308),(153,14362820694),(154,16711393425),(155,1288047087694594070),(156,1040456322385068170),(157,4612095886679368613917),(160,8855148809893817745441),(166,2028404386284037923462673126735878),(170,1630431714076123171),(184,91819019944070),(185,806238351946498182),(186,886401642377635721902182555727),(187,124804368777350),(188,15772344527),(189,481918149437284378),(190,14905419600110310195234),(191,9187564043226314096814),(192,99515601338502),(196,194621209362531),(203,1671321),(204,10847144907794660253702),(205,981870488995717147),(206,9187537018878160076914),(207,1058466873409265803),(208,86871687438366),(209,1058472916629209118),(210,1058472919313989746),(213,8523413684433464967302),(214,132506856521935),(215,1085481322133446801),(218,7302553858654636807934968194465862),(219,7890565457472423925014783756255249),(222,574474002033247264505651789969),(224,1302574),(227,65894353330339971014918343),(228,265742616732360726),(229,136355549880457),(236,72846451641947976074117234),(237,247605539200129040543652315146),(238,10994736874783114616842),(239,10994736881380184383498),(240,1117025214444388559),(242,571983915489858026226276548746),(243,1382802750310584181911351040286974821047517218),(244,86871888756769),(245,37782289539703984942719001),(246,837765199746654346),(247,16616688732438838410733783526651543558),(248,1396146124410445865),(250,86446239720617418101612566),(251,1810639),(252,389297982911288827668288268795826355191814),(253,3154321425),(255,19109802617489906538005272892369387551),(259,86445058993852977741291542),(260,270246216292581401),(261,6862913961276924706847),(266,777520040665260331767813251119),(272,391236205133313091577095618619),(273,1040451924875927757),(275,26391433527334),(279,13577348635934796931113),(282,1288077324264357913),(284,175924612169745),(287,2271877479334687806636249575604240),(288,1540278906819698713),(289,409868250168680467),(292,481917599077490714),(293,563012631691485213),(297,14698094737),(298,118211728761036),(299,1017933924591100018),(302,11289920813158069854226),(303,36574286205931623916429337),(304,100617462112370),(305,102816485367922),(306,981863889644036127),(307,8043618185727237677083),(308,129208120172751),(309,1017931725836279922),(310,837769598330101906),(311,837769598330101875),(312,819754100241612915),(313,1017933926738837618),(317,8855473046524315656291),(321,1531950),(322,134702188298408),(323,1117016964818419826),(324,981871590655082529),(325,14698152093),(328,968357486459609111),(333,1441252493656293408),(335,12281176081),(339,2028471242300489109506482273075206),(340,986406527370879090),(341,86871082917935),(342,1053928081825472543),(343,86871888822305),(346,6715326495137976279063),(347,1445724207648178236),(351,1932092074401251350),(352,14765252753),(353,6862873374452841963543),(355,12214255649),(362,11585118260682304167978),(363,124258908258418),(364,97863179329587),(376,21475328048),(377,21475328032),(378,175925887369248),(379,21475229728),(384,413),(385,8523382168583599734931),(387,121510196109427),(388,1080950782457413665),(391,37783175096029308653264927),(393,428),(395,12027664488512367419398),(398,8486470661086043594866),(401,113810057953313),(404,12765664862997775466522),(406,8389091376),(407,13577366650333239574575),(409,113260302041135),(410,1085497268072366281),(411,113260167282749),(415,98968060395688),(417,11677589535),(418,20771641885508445931559944649900884002),(420,16174678121),(423,13893189703),(425,12550004767),(426,10604478497),(427,927827290380050463),(429,63779392602162),(430,1540278906819895327),(432,11437373171306787553299),(433,85770228736031),(435,9150638968851158327395),(437,104576031409769848825667615),(439,8634062630277010899082),(442,58830449360938),(445,1630361895557636173),(446,1058472916428152946),(447,13577627863510076457063),(449,8043708259918338588703),(450,117570471175457090184601610),(451,1085494517279613073),(452,563013732679901244),(454,175929444237359),(456,1396146124343336982),(457,1504246261309063238),(459,8389091360),(460,1117016966630621298),(463,127007486197895),(465,491552),(466,83566574952471),(471,12618694442787824951318),(475,321),(476,12470512451469814947858),(477,16711901344),(479,86315354021911),(480,68723436552224),(481,120410819158130),(482,14020088512500852293692),(483,120410953375858),(485,6715317454403549782043),(486,120410684416114),(487,1117025214175879373),(488,8080637785666051260531),(489,14020088508102268911676),(491,921139219441970303187357696050),(493,5801279234161443803774831741747232),(494,1450016),(495,927843790101921850),(496,124259109585010),(497,1540294300586926102),(498,8634112156672665083962),(501,8486430115494854254631),(503,12281569311),(504,1396172513025007638),(506,188022327492678),(507,188022327492630),(508,8855274911783164182555),(509,8388870173),(510,1540278906820018198),(512,8855274911783164182576),(513,175925820121117),(514,38386042735230309766337391595998986354),(517,16711868620),(522,11806898094158065664090),(523,14430077081),(525,136904969937096),(526,12765709898993713274909),(527,16711778457),(531,132502896509073),(534,2250768519609297657881),(535,1085496168560697501),(536,8634112154473641828406),(537,1035907085977788447),(538,1558296054712582170),(539,1558295504352788506),(541,810742502202261534),(542,127008291586255),(543,91277847448039477437923375),(544,69519064483545852848431127),(552,8670960626971792859293),(553,711654513299431454),(555,7583686688),(558,121510733349021),(559,8855473083357954695207),(560,12214755382),(562,856757874586225719177164103711),(563,8120565792),(564,1117005965138223182),(565,8389599347),(566,10551803340134145040406),(567,3691397142),(568,47832447205401),(572,4125806661722910743014263376384913609589063714),(573,194621209395299),(574,175930249535536),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(587,226515569549344),(590,108202698242195238399959087),(591,2312442300355490579888528234397719),(592,282284484801080869710603763744),(593,991348),(594,68727597858920),(599,1441254145943535646),(601,136905372819687),(602,8121098313),(604,432),(605,86871620321313),(606,891425031574052344718489354278),(610,104576695564619044209549341),(612,114859759342610678390005820),(613,4026925088),(614,1085494518957547689),(615,12618090908207934595091),(616,420),(619,9150666053128802877545),(620,11585118278274758623263),(628,1062978720179241074),(629,13423075485),(631,424),(635,481918149437308975),(637,75264524664630714949877934),(638,32438948806682),(639,68723436568618),(640,14905473674646081077292),(641,134155586650226),(643,17594266632214),(644,1441220608355901472),(645,2312442301262406305528384630046738),(646,132506856521932),(650,134155586912370),(651,134154512908402),(652,842271545871089778),(653,1657386792527921200),(654,1657386792527724592),(655,1657386792259289136),(656,16711598166),(658,1121528814205984944),(661,11585257898659300130863),(662,1080959577744703520),(663,25233924212),(666,25233924200),(667,206716307144808),(669,1711436585126035516),(671,29922832695026112912244742),(672,1711436585663037500),(673,1711436585662906428),(674,1017933926604423282),(675,9150643533480191475826),(679,16712032463),(680,1116978477884399644),(682,20771621605576233810990787261303758882),(683,10884029392041627942946),(684,56630687948822),(685,129208120057970),(686,130307900170411),(687,63779392733266),(689,1058473471284658290),(690,416),(691,124259646742642),(692,1062978720179503218),(694,136905372786895),(695,1085497260689489952),(697,563016481593065532),(698,9003029041347177382002),(699,1058466323318284403),(700,517970588104056911),(701,32989308665882),(702,28455182449),(703,74962256311735308865028210),(704,1080950781652107297),(705,15168348274),(706,129208120156274),(707,1062225097152077373564198781040),(708,931042135330241528719900909616),(709,14351864145614343323654),(710,1080966175620202557),(711,14499438098204019736582),(712,14647012050793696149510),(713,14315123789751604543522),(714,2312442300355490579888528234397714),(715,14942159955973048975366),(716,15089733908562725388294),(717,15089887040847405711394),(718,14698152089),(719,563012083009732650),(720,3514655),(721,3547451),(722,1310813),(723,1117016964482875506),(725,563012083009585200),(726,3547417),(727,990912325082046578),(729,3416349),(730,3383583),(733,1695904),(734,132506856513737),(735,14499591230488700059682),(736,3187043),(737,393248),(738,16711917725),(739,563012079788089376),(740,3186987),(743,68312389450507019835555954),(746,13577348635934797389871),(747,16711418013),(749,3481903),(750,3547439),(751,1612416773595652194),(752,8855495628300301713522),(753,8855419042361449373723),(755,3383607),(756,3449143),(759,3547447),(760,3383611),(761,3416379),(762,1612416773058781222),(763,9150670556728431075528),(764,517972787932512298),(765,1121520564580032626),(766,32989308600346),(770,188022327369750),(771,3547457),(772,8523413684429370351638),(773,15772278989),(774,14942159963120948469778),(775,1035908187906162790),(776,517946396431958042),(777,15052993570294320398402),(779,129208120082546),(780,4612095878432226017311),(781,66528037167136),(782,3383631),(783,8671010163818982113394),(784,71032952232058840738758770),(785,1058473471284396146),(787,13208413754460270772294),(789,37781108803955435071840278),(791,62126433886240),(793,86321326727199),(794,28723617905),(795,8338874179505261527154),(796,3514715),(797,175925887229977),(798,1049459124130234482),(799,1080944184179867760),(800,1745056),(801,702641815480746012),(802,517946946456313882),(803,1085496717980836020),(805,4612203964823819780118),(806,199027308986435),(807,1080993118353596618),(808,96768768655403),(809,991336),(813,8043600154838469697559),(814,3416427),(815,1080993118353334442),(816,3481963),(817,986406526230118514),(818,1121520564311597170),(819,1058472919582457970),(820,15089999657227509891106),(822,10551929453568162258970),(825,188030850195478),(826,1441220607819079727),(827,3154378769),(828,990912327095312498),(829,3416435),(830,3449203),(832,8121098343),(834,34760565381070958293868591),(836,1499182),(837,122105197404644304371384354),(838,113648177709826069249294394),(840,3357573164031870754841),(841,8523413693780991590574),(843,7505070978810781986970028349177906),(844,5839044630),(845,1693422187489157224),(846,837770145669005343),(847,235851083202582),(848,1540278906014588953),(849,132506721845357),(850,927828394858102817),(851,1396163716932059167),(852,175930249535520),(853,1441214007192444960),(854,129207314866290),(855,13892788369),(858,1441218403963764753),(863,8043708259925788049435),(864,12765556771658043711519),(869,113648177664750485792235550),(872,990912328974811250),(874,175925820129309),(875,119860928594035),(880,16711409821),(885,126454307012669),(889,1121520566325100658),(890,12483526717),(895,1855551224318656544),(896,188030649032726),(897,1058470170803470504),(898,97318255058982),(902,517973337956999210),(906,70730646787462470421659686),(907,8486322015906839584791),(918,981871589849776161),(921,1612416766616059942),(922,8707921672962785788108),(924,819735405792378934),(926,837749804301860922),(929,837765197866680351),(930,14429692049),(931,7261682063565781206096727329161263),(932,539769060099315557196938428422),(933,7505070978810781734718419558088734),(935,63225878470678),(937,8560329705972183711912),(939,4243233054552609906714),(940,27808651550416138681237526),(942,282270278373146871828672757766),(944,3416411),(946,1116979579208007713),(948,136899802136609),(949,115460667285618),(950,235851083300886),(952,491568),(955,14698143901),(956,343),(957,63228026216470),(961,86321931624589),(998,8043744286519219970071),(1006,995415378779332754),(1010,14698602656),(1034,2629919),(1038,3449209),(1039,927843787483856943),(1041,3088753),(1044,3383599),(1051,3481959),(1056,1058466873409683663),(1059,37783396502000237560561704),(1060,3547423),(1061,11142297321521979711530),(1062,175929444130848),(1065,1080949679992578107),(1066,1695815),(1068,114852565094406983399596124),(1071,1630416871810228266),(1074,2629947),(1081,3383643),(1085,80273610948732),(1092,2629943),(1095,3449175),(1097,3210048751038095417370),(1098,3383639),(1100,2547999),(1101,3416445),(1105,15503909071),(1108,13758627997),(1113,8486484121853924925523),(1121,1085496717980852429),(1122,8633787858466026315806),(1124,8892141388778314014750),(1126,16174678176),(1127,3481969),(1128,3383659),(1130,15503843463),(1132,14430101639),(1134,8486484158686758821927),(1135,9187564044875112022223),(1137,132502963609745),(1141,2170465435547780508135207559380998),(1142,1116979576859156510),(1145,14698537099),(1146,15237942913235048685655),(1148,13208332681418425950255),(1150,129207784136843),(1157,13651108582383788974135),(1159,990912328639144083),(1161,11585073225236054728730),(1167,1058466323049865370),(1169,131951059410991),(1171,15503843529),(1175,132506721837201),(1176,3449191),(1178,14832853192),(1179,1802273),(1180,14832754893),(1182,118211393175753),(1183,1761484),(1184,120410617741466),(1185,1117025214578606280),(1188,2040012),(1191,14832853207),(1192,120410416455878),(1193,120410953367706),(1199,13208386729564038815782),(1204,119860257620124),(1209,3209981194294905790490),(1211,13577348635934797389872),(1213,9150666051479267508390),(1214,10537345169),(1216,129207314800838),(1217,120410617389210),(1218,118211594494102),(1219,12765628834750780792858),(1220,819734300642893855),(1221,120410617782426),(1222,10551929440923711389721),(1224,1117019159747502185),(1225,8707921672960638042284),(1228,175930249314333),(1230,1896072624640639046),(1232,13356005721448725102666),(1235,1044962122311319758),(1236,16174096433),(1237,127000640020519),(1241,1040449725517127830),(1242,1695819),(1248,129206845038792),(1253,111829881547431942942285874),(1257,1121528814071767261),(1258,130306826453197),(1259,3514711),(1262,136905372827879),(1266,747805852612901954708832616486),(1268,1116991675178483832),(1279,128103306305670),(1280,14430134479),(1281,14832820381),(1283,1040455772629557383),(1286,13429788193594314154028),(1288,1414162721943052317),(1289,14698537165),(1294,16617114724944771795730637837180223498),(1299,14765236369),(1302,247606446115881703097323814922),(1303,1441220607819079721),(1306,1080993118353457354),(1317,15772377295),(1318,87971601760283),(1323,16174129257),(1327,968361891486449817),(1331,1085496717980950733),(1333,8486430102296889712670),(1335,1058470172011749515),(1336,127008761258150),(1342,1058462474557808840),(1343,8670987639222433071242),(1344,127007486197961),(1345,1040418382992457758),(1346,15089945614031377539106),(1347,13208413748962376736809),(1348,11437508310083813433366),(1349,1396179110363324438),(1354,132506856521931),(1355,927841589400092719),(1357,487304290122605574901487157182466651111458),(1359,86441553801713007995387935),(1360,8486430115490425069607),(1361,13355924648406880313355),(1365,13893181575),(1368,563016481592803360),(1370,14315123789751940145186),(1371,122407096840658888262115334),(1374,14905419600110645796898),(1375,819734302320672799),(1376,819754099772031030),(1380,120960977551507),(1381,136905372819688),(1382,563016481592795168),(1387,94905289007702009469853725),(1391,13651113095330338922551),(1392,109411771653782901061181479),(1394,98416425255046),(1400,3367548648892260790728930442054176270729756678),(1404,986406529988247702),(1405,1040455773166624934),(1406,69823804979453883109982342),(1407,1058470171944542378),(1409,129204025663563),(1410,11031603344631304355874),(1412,1396179110363324454),(1415,7896044219949998620695),(1420,15772278937),(1421,9150620988537844391975),(1423,1116979578671136815),(1426,1396163716931960863),(1431,10847144907794660253719),(1432,16108069005),(1433,1441280530733031472),(1435,1053955569616281631),(1438,1035914785915191329),(1439,130303739035793),(1440,1080993118353195051),(1441,14698127505),(1446,1058466873409659027),(1447,108202661326189092844003375),(1448,1825612478804273427332050008104978),(1450,1080950781652107311),(1452,79173159084063),(1453,104576695600647841765384221),(1454,136905372278929),(1455,711652309847171095),(1456,1085496717980688557),(1457,113260301877295),(1460,1080950779504353327),(1478,111829881506892948957519927),(1479,1441218404366417937),(1481,108203104088588605979025455),(1482,1035914782559559727),(1484,1080977170870698031),(1485,8855491099955487432747),(1487,684626311351885848),(1488,71032730817082911062605962),(1489,981886981669904411),(1491,1022435325195247754),(1493,9150666051479267893455),(1494,1053944575707963435),(1496,8670987639219748421766),(1499,130304208887976),(1502,1117010368755138712),(1504,1080943082922958879),(1505,1117010369224900760),(1508,8486484144393913065499),(1515,981871590654828571),(1516,1360149213027319846),(1518,131953677172766),(1519,1080964523399700527),(1520,1117005969567449119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a1a0c83709dd 0x2a6a1d5cb251612 0xb4432243b3845a 0xa5459782928843) (w 0x1d8e2f784b88def 0x8523b7c2e9058d 0x254331477385de 0x2562e782730132)) (q (w 0x160c1e384110731 0xcac35684808133 0x173e04c83c7080e 0xb1c06985070e31) (w 0x110c07385cf0152 0x144c29b45cf878e 0x234440e839309b6 0x1b542ff86030c3a))) (q (q (w 0x148c3c684110f1e 0x1e04198878b0936 0xc2c4ea835906be 0xc3419d854907ce) (w 0x1df420386f90a2e 0x19e404985af012e 0xd1c02785cf0e72 0xf1c16386d10886)) (q (w 0x13e4a7809908ea 0x49c0838253157d 0xa04137404f809e 0xa0633e84d08133) (w 0xc4a198c7610ac9 0x43439e42bf857e 0x13d4386433b8216 0xf9e0ea86888727)))) (q (q (q (w 0x126e268888f07ed 0x1e82289c4570d11 0xb8c3c945cf88ae 0x19e622b872a8c3b) (w 0xafa39cc4390fb9 0x13423bac39d061a 0x1d8c14b4797933a 0xfae1f582268ec7)) (q (w 0x19ca3d1c0b7052d 0xdd23ddc7ab0186 0xbfc17d80c103aa 0x1c723e7c7930f8f) (w 0x13cc4ee47d185ca 0x13542b2865d0c9a 0x148c25386528fa7 0x193427987d30f6e))) (q (q (w 0x148e26a85650cba 0x30c326c2eb0e39 0x14f433f89d70c0a 0x19fe17e82ff04b2) (w 0x48a3e9c0610d75 0x18723ebc45d0206 0x1814318884908da 0x58c21346058186)) (q (w 0xef422144278fa6 0x1eb43d580e7126a 0xb7c0f586050412 0x59401887b90dba) (w 0x23342938529027e 0x18435d8245070e 0x1ecc17e84270dfa 0xbfc48541658a46))))) (q (q (q (q (w 0x230c30b41eb85fa 0xc944c0424588fe 0x19fc0ff87ab0f5a 0xbf417f824504b2) (w 0x1ea410985230f66 0x1ea20b2c61d02ca 0xbec36041ff80e2 0xa040f543bd85fa)) (q (w 0xbe406182be83d7 0x9a43d5428185fa 0x7fc29187b30502 0x1f440b2c1650ece) (w 0x1eb409d86fc8503 0x25c2b38545024a 0x1ee4185826d011e 0x80410186470b4e))) (q (q (w 0x13ec4c981cd030e 0xa3417d84e9066a 0xbac140879308fe 0x59438e85230f66) (w 0x4942828616824b 0x4960f585230f66 0x1c7409282e50f25 0x24f422e412582ca)) (q (w 0x4ee1e383651082 0x1e4c1de8a4b0f59 0x18a43b0871d05c6 0xbac38e80c30ce6) (w 0x24bc35d41658f56 0x124c03084a70403 0x30c339862d106e 0x1ec43d582ff05f2)))) (q (q (q (w 0x5943d4864d024a 0x1ea4030820082cb 0x100c3d686fd0276 0x12e431c8607077a) (w 0x1e4c175871d0626 0x1e5c253816505c6 0x4943d882ff05f2 0x5961de864c8277)) (q (w 0x4ee30e81eb0275 0x1262100c1eb0f25 0x1d9c101c1930682 0x1ec417f82f90276) (w 0xbfc101413b824a 0x295c26d420385f2 0x13bc49886610926 0xbfc17d82f909a2))) (q (q (w 0x4ec3d981250f62 0xbfc17c88f8824b 0xa5c09687d08277 0x19844d087b88503) (w 0xbfc17d833589de 0x157a213c1250f6a 0x1ee417e82ff0a96 0x10443dd44fb8f6e)) (q (w 0xb9438e84d1111e 0xa0442644fb89f6 0x189c32a86070bde 0x1ed417f82f90326) (w 0x208c29b4505824a 0x164c253827d0a36 0x1ebc0c5818d0c46 0x9f609287b50e7e)))))) (q (q (q (q (q (w 0x129c35d81bd0c45 0x233c28e851b00ea 0x8cc14682810bd6 0x4fc23f81250f6a) (w 0x14143d884e909e6 0x13cc2e4827d0ece 0x7340f984e903be 0x1ed411982b10002)) (q (w 0x1ecc28287b1024a 0x152429740018ece 0x11fc149824d0a06 0x1ee20dec5e9103a) (w 0x62c31184a70b12 0x20a440e866f037a 0x9f609287b50bb2 0x1aea140c81d0a69))) (q (q (w 0x19c428f807500fe 0x129c0e581c50502 0x8740c5862312f6 0x1ed4119800104fa) (w 0x14143d8847f024a 0x4fc3d987670f6e 0x188c25382808003 0xbc430181bd0316)) (q (w 0x4943da82330002 0x1d9c3db85050f62 0x1ed42b0861b0f66 0x32000c767024a) (w 0x146c27984e903c6 0x11fc2fd84a7098e 0x60c5a08226801b 0x3431187530316)))) (q (q (q (w 0xc0433780010f6e 0x1ed43b38233051a 0x63d9847f024a 0x4006c2030f61) (w 0x63b3842709f6 0x1c7403182c10d75 0x18e1c580d500e2 0x4ec41b857d0f71)) (q (w 0x18c04a847f0f62 0x4943da8767051a 0x7ac00087cf0f66 0x802031c0010f26) (w 0x223c1fa40758002 0x1eac17e82f909a2 0x11fc349406380c6 0x1ea43b3828d001a))) (q (q (w 0x1f3c3d9807500c6 0xfd43d540018002 0xbf417c87790002 0x3619883bc8003) (w 0x18e10082e30001 0x403ac7bb0c99 0x24c431387b70822 0xbfc17c84d1111e)) (q (w 0x4ee09287b50f62 0x5943d6809500e9 0x11fc189863913ae 0x4ec03182e30f26) (w 0x1eca000c28d0002 0xbfc17d8001066a 0x1dfa000c1250f6a 0x1e4a031c00105ce))))) (q (q (q (q (w 0x43bf87c705c2 0x4170877e80eb 0x1d9c52581fe824b 0x1dfc174871d00c6) (w 0x18c03a413b8002 0x1bca031c13b0f66 0x9140ec40758786 0x98414381e48277)) (q (w 0x3438e4165830e 0x1e4c000877f05d2 0x603187ad024a 0x28401887050a4d) (w 0x16142ad830b0afe 0x30423f85630316 0x9a006c1a5034e 0x158c23f800d0ad6))) (q (q (w 0x185a006c1a50352 0x69411280638142 0x36006847f0356 0x18a092c39d06d9) (w 0xc142f0406388fe 0x19941f0803109a6 0x1442b4870304c2 0x158c0df847f00c6)) (q (w 0x140a018c00d034a 0x14623f829d0ad6 0xa8c14e81650b4d 0x158c0d2847f00a2) (w 0x492006c031001a 0xc400686670142 0xda4310400d88fe 0x25ec269802902e2)))) (q (q (q (w 0xc623f850f0306 0x29f2028c3ff038d 0x15ac31041258636 0x14428a85470822) (w 0xc14028c00d08fe 0x3423f81250e6a 0x49623f85830ad2 0x7b2028c58500a1)) (q (w 0x1d4c04882e10016 0x15d40dd821f050a 0xcf418f85e10a52 0x3423f830514e2) (w 0x18c092820509ce 0xe6c028400d8b0a 0x18c09284e7001a 0x4dc40a82f2801b))) (q (q (w 0x8f40a585c280a3 0x2461e48af880c7 0x4562228ac90229 0x2c92092cb951541) (w 0x34418141658bde 0x61e23f85a681a3 0x320d3c14f0da9 0x6ae1958407078e)) (q (w 0x6ee40586a90f41 0xaa4331817304e5 0x6ac30b80a1001a 0x115c3e2417388fe) (w 0x1bc034858a837b 0x9dc55a81bf8002 0xa5c1498467010e 0x1d543c6845f1012))))))) (q (q (q (q (q (q (w 0x17a40de84570fde 0x164a0dec3a309a2 0xa5c149838504ee 0x8ac116821900ca) (w 0x13441d184670bd2 0x20243c687550fde 0x228c00e41c58002 0x170c10c8164838f)) (q (w 0x450e41658972 0xa5444c81368397 0x3041728b9883b3 0x9419581a483c7) (w 0x165c28040258356 0x5c1bb803f03fa 0x10d408d853b0112 0x16cc44d8137083a))) (q (q (w 0x17fc30085b510e6 0x1a2208dc001089e 0x16341d141379732 0x1cac2c682088357) (w 0x7ae10b85fc83cb 0x7b62c687a10802 0x12020fec3090355 0x24c139831d1496)) (q (w 0x30c2834093812e 0x80612986c883ff 0x1c2c39581410286 0x50408881aa8283) (w 0xbca081c10b0206 0x80437441118c0e 0x1164385814f02a2 0xe8c08183cd0886)))) (q (q (q (w 0x50e3d0880b05a6 0x50c171891f03c5 0x12020a8c103079a 0x110c28b83e9087a) (w 0xf3416b815106de 0x1c00581430a32 0xba409b41438206 0x1f1417580c6826f)) (q (w 0x18ac38540c78d92 0x18aa0a8c13f02be 0x1f5c0d5c70b0282 0x9340a880e50066) (w 0x1c0058ae5011e 0x1cac061880b0e56 0x1e343d080c705d6 0x50c137827f0132))) (q (q (w 0x39401989408133 0x23c0818b6902b2 0x26c003800b15ca 0x264060809f0f8a) (w 0x50c09b826f04fe 0x93423840998faa 0x1f5404c878d0dd2 0x30204fc2e70133)) (q (w 0x1f1404c809f17be 0x27e5728af88133 0x40c04d80070016 0x40c57c8098818f) (w 0x26c003800b15ca 0x39627f880a8133 0x1e8417380c11736 0xb4c4054137923e))))) (q (q (q (q (w 0x5463ff87a109ee 0x1e8422c81ab0e55 0x1e3439580c30886 0xbac40587d5026e) (w 0x247c12681510182 0x31c04d81030132 0x249c49a890e8133 0x26c1d4835c8137)) (q (w 0x1f543c6872b13ae 0x10e41cd409b85ca 0x14ac2988542818f 0x112422d880b0dea) (w 0x1a542f9843d0f42 0x2e6c180856506ea 0x111c1a384430182 0x247c17081430ffe))) (q (q (w 0x2e6c34441378206 0x1ffc3fb847706ea 0x5460a18103123e 0xb840a882e7026d) (w 0x4de0818447068e 0x110c493845d10a5 0x202a0a8c7a10206 0x11141a384df0ae2)) (q (w 0x5441d480c706b6 0x2e6c27b84ef0cc2 0x1e8412c81030ffe 0x247a0a8c0c10286) (w 0x40c0a88b4d018e 0xea40618774818f 0x1cac1e487d502a3 0x1caa03bc07705d6)))) (q (q (q (w 0xf243ea82e502a2 0x89a0a8c2e10f1a 0x120c22f8ba11736 0xba43c68923018e) (w 0x54403b80c10016 0x1dc0608b550286 0xba45a181fc82b3 0x14f20acc15102b2)) (q (w 0x1e3412c80c704f6 0x1ffc2b2867b02b2 0x5443d080770752 0x4dc03bca4b0286) (w 0x1e3412c80e4818f 0x50c0608b9b018e 0x1e840818077123e 0x1d3c3d040c785d6))) (q (q (w 0x192a072c1430152 0x29437480b10292 0x1e840a180e5013a 0x202c04c80c70e56) (w 0x31c0fe810300ee 0x27409b878c813b 0x31e171809d80ee 0x1fdc22f88550091)) (q (w 0x27417087ff0136 0x247c06383130182 0x26e0a1810300ee 0xb2c172863b0e55) (w 0x105c37483010bfe 0x1dc081809d1316 0x27c16440e58136 0x11dc1ba81cd01ca)))))) (q (q (q (q (q (w 0x31c04d8afd0fee 0x2741708447068e 0x1dc48f87ff090a 0x50c081800b000e) (w 0x1de17181e30017 0x11dc3ff40998132 0x2c1f787c48137 0x15c222409d8e56)) (q (w 0x48c090820d0f06 0x15e052816108b2 0x11b42db85f31421 0x15c395870b0282) (w 0x15e03b87a10206 0x1f1414581631781 0x27c1fc81e4813f 0x96406180570dd2))) (q (q (w 0x1e84005809d0f1a 0x1f54395814300ee 0x1ba4058846e8017 0x15e3c682590e56) (w 0x15c06480a503f9 0x1dc3d08103013a 0x2c1e480990286 0x15e09f813c8017)) (q (w 0x5ca005c2e90015 0x7dc1604099819e 0x27e0c987a2813b 0x1602052c6190d11) (w 0x31e0a486e912fa 0x372064ca0308e5 0x16430388490b5a 0x39600083e30c62)))) (q (q (q (w 0x1642081c00111d5 0x400141218002 0x48e00085968007 0x184a09bc0010b31) (w 0x42c541418002 0x546000858e8287 0x2bc20acc001156d 0x430641ab8002)) (q (w 0x796000838483c7 0x3ba0a6c0010299 0x407d40ef8002 0x7de000875c81f7) (w 0x7ba0fec00116a1 0x406e41ef8002 0x1ce000807281bb 0x6da100c0010689))) (q (q (w 0x40f341b78002 0x600081f883cf 0x1e34060845f0ec5 0x80e1e3895283f3) (w 0x3aa0d7c2e3035d 0x49c19140eb824e 0x82609382b4840b 0x161a072c14701c9)) (q (w 0x18cc0f441478c5e 0x30c01b866c841b 0x2014354879e806f 0x87e12d8298843b) (w 0x5dc4798b4d1761 0x110a0bbcac911e6 0xd044af4225878e 0xc4c299876c847b))))) (q (q (q (q (w 0x2de05b84a308de 0x72a130ca890a5d 0x1fcc1b9869900ce 0x1f2c1da83ad0ebe) (w 0x16720e5c9490936 0xa7c3c8415b82b6 0x1bd41d1426f8e62 0xb842dd816304f7)) (q (w 0x1cc435786ef0292 0xa3413786cf16c6 0x11f2137c68905d2 0x17fc39786531352) (w 0x1c4352427d8602 0xc4426781fc84ff 0x51c1894281814e 0x51c357852c828f))) (q (q (w 0x236417380c106aa 0x250c2718582828f 0xe6c555800d1382 0x4c17481471496) (w 0x7b61fc81ec828f 0xaea142c3511545 0xc2214ec2b90082 0x4ca063c72b018e)) (q (w 0x9644b9829f9146 0x3ea151c5e30f42 0xec06f8083002a 0x20e0a18592802b) (w 0x1c3206fc47f0c6d 0x106436940fb83ce 0x96405881d883cf 0x244c43282f283b3)))) (q (q (q (w 0x73c0e9814c8553 0x12e42d182bb0bfa 0xad623f8752839f 0x1c4215cc1510c29) (w 0x117406d42bb8aa2 0xb5e36b840681b7 0x4fc09e830708e5 0xb8e069832b080e)) (q (w 0x1c08b813f0191 0x101c1e3800505ca 0x4f406982e30656 0x45a064c0d3027e) (w 0x1c00287450fca 0x13ac19082d6800b 0x7c069800701fe 0x4fc069813d0826))) (q (q (w 0x4fc09e82e5000a 0xacc35c400581a6 0x86c0a982f10526 0xc042ff82c707d6) (w 0x352069c4b90bde 0x1449f84731272 0x12041cc4117827e 0xf1c35684110812)) (q (w 0x160648005022e 0xabc064c7450975 0x1600281178826 0x7a2064c4130191) (w 0x32409ec2af04a6 0x33c08580908193 0x253c160801e8123 0x2be40668983019f)))))))) (q (q (q (q (q (q (q (w 0x53c20980ec819b 0x33408680ff0c86 0xb1a066c091000a 0xba419d86430842) (w 0x14073810d01fe 0x24606683c70122 0xa2c09f8a5f019d 0x246064813f0122)) (q (w 0xd2064c6f50c89 0xd603c807d0386 0x4fc20988a9003d 0x354239401f927e) (w 0x15cc3884079827e 0x280c37a814f0e1e 0x1e420889370892 0xd203cc41301da))) (q (q (w 0x4fc207893f0702 0x104c03c839b000a 0x1cc2002c01f0122 0x2f5c322401f86c6) (w 0x1bec0a2871a80f3 0x33609488108123 0x33e541814b0d8d 0x35606082e7058d)) (q (w 0xb22076c60b04a9 0x132429b410b84e2 0x141728116821b 0x45e5008406800b) (w 0x141a094c0c30021 0x6c024415381e2 0x10c1ba41c38032 0x93416c40418082)))) (q (q (q (w 0x7a60c98b4f0532 0x19b212ac3e30fcd 0xf2c2834015802a 0xfda138c0b30f0a) (w 0x20742f4888f04c2 0xabe09185cc84c3 0x956447826104a9 0x1e9a005c00b0c7d)) (q (w 0xb063f48791153e 0x2cc3c28b5b0df1 0xb662aa832c85af 0x13e061804f0f01) (w 0x1cc2171c5570ded 0x4dc32442eb872e 0x142455a42f188f6 0x1e9c23587a485f3))) (q (q (w 0x9ec1df80b285f7 0x1c406082e70022 0x112423242fd85f6 0xc4c239876113ae) (w 0x4fc002804d0aca 0x7da17ec2fd05ff 0xe94283846f00da 0x1bec06582e70efa)) (q (w 0x1d843d384c50a12 0x19c25c86070aca 0x341a1879f0f4a 0x100c37c430385fa) (w 0xc1e2098132860b 0xc7654f8309874a 0xc74182c0b30609 0x4403880c105ce))))) (q (q (q (q (w 0x12e42d086070606 0x10bc23943038626 0x34181813f06aa 0x196a17ec12705fa) (w 0x2332181c4150196 0x32c371431d82c6 0xc7e09382890292 0xb9c3c283030391)) (q (w 0x12e430380710182 0x49c17e8799063e 0xaa616982a885fb 0xc0e0f18abd0b85) (w 0x1e94190c301092d 0xcc64da83288657 0xcd617383830181 0x90435c86af0db5))) (q (q (w 0xc4c4eb833b80be 0xcf407b8330867b 0x4cc1d885650ec2 0xcd417380c11146) (w 0x1e5435487ca8663 0xb041ae82d6866b 0xcd445181330762 0x1d842d089d70c0e)) (q (w 0xcc42b283130972 0xb3c34542d785fa 0xcc609182f30d6a 0x179219ec0a51009) (w 0x97613b825d03c6 0x16402e827703ed 0x1761d1850708de 0x1e5413bc3970f95)))) (q (q (q (w 0xd0e451834185fa 0x924121825d02f5 0xd1c05280f70ebe 0x30419e828d0736) (w 0xd04122832b05ce 0x1bd4028425d85ae 0x2254350405181d6 0x14406586db092e)) (q (w 0x1df4061839d061a 0x97409983410f4a 0xcf606586ee8657 0x204416085b5092d) (w 0x1be422782208683 0x4a4169878b0166 0xcac00681270682 0x97416b83430266))) (q (q (w 0x4a419087e68253 0x1a9406583568253 0x1abc5e14221824e 0x14106822104bb) (w 0x49c17e8129027e 0xb5e0f285928253 0xb3c166803d0476 0x15ec27e85c30022)) (q (w 0x1d6c3c7880904b2 0x7ba17ec0f70fe2 0xfbc3ca43218476 0xfbc05287ca8657) (w 0xaa440543418656 0xd0417d80f70f1a 0xc8423342a98252 0xb4c3c8875f0fe6)))))) (q (q (q (q (q (w 0x19142304321859e 0xaa4033806d0642 0xd0417d80f705fa 0xc1c36f42a98252) (w 0x1e0412c81d912e6 0xd0417d80f70552 0x181c35487e883b3 0x764154c7990972)) (q (w 0x4a428987a083b3 0x144c052880a85fb 0x1fa2052c12905fa 0x12e4303829b05a6) (w 0x4a417e80a50fc6 0x4a4151878c814b 0x289a151c0a503b2 0xdc3ac80eb0892))) (q (q (w 0xc3409983b10186 0xe6c1ce88a3068e 0xa8c3be80630d72 0x1182151c1d9014a) (w 0x21244518133153e 0x2940ec82a30972 0x1f3432587e88547 0xa8c3cc87851146)) (q (w 0x31a0ecc1d9014a 0x30c3a742a3824e 0xbfe17f81d885fb 0xc1e396897d0dc5) (w 0x52409382ff0512 0x32c25d41d983b2 0x44061829e85ff 0xc860618308853f)))) (q (q (q (w 0x1f8c1f780110f1a 0xd0609487c50f42 0x1f2a1a1c3ef0f79 0xf9c15e434585a6) (w 0xd1414d85ff0be2 0xfbc3ca86bf0f86 0x7640068341024e 0x1bdc05f82ae8537)) (q (w 0x8ec121850b08de 0xbcc30d834d046e 0x1e943be879f08ce 0x19c2f786070f36) (w 0x159432e81550972 0xee40618304855f 0x90c1ea81370c4a 0x8741a6836b130e))) (q (q (w 0xabc07b801100da 0x12e4303806702aa 0x159432e83130c72 0x12e430382a9066a) (w 0x123c1a0800d0536 0x122c28d401183b2 0x76400641558912 0x4cc28586a68537)) (q (w 0xe6c1a388a30486 0xe8c2f782370476 0x1df43d084b908ce 0x4a43cd873b0f4a) (w 0xaa6052801103b2 0x44154829f0169 0x228c3e640b5814a 0x2d43cc87850392))))) (q (q (q (q (w 0x1b6a008c011014a 0x49c1aa86b912fa 0x29600881490296 0x2cdc038834502f5) (w 0x3dc00682e70182 0x2d61a181d9014a 0xd54067897d0dcd 0x1daa067c149024e)) (q (w 0x18e43e5836b0752 0x8a4328429f8626 0xa7c169847d0bfa 0x3de07b84b90c0e) (w 0x8cc038832d0f95 0x9340c580f70182 0x33c066846f164a 0x30c0ec80a50546))) (q (q (w 0x12e42f7804d058e 0x4405a829b000a 0x49c1aa83070252 0xd52052c0110292) (w 0xdc205ac12705fe 0xe6c18d80350096 0x23541ce86af01fa 0xd5409f829b016a)) (q (w 0x460528011024e 0x1f2c07782f90781 0x1c403587bf0e82 0xf0201ac4b90c0e) (w 0xfbc3e582d303d6 0x2f8417380c1006a 0x48c2e940358656 0x2042052c1dd0097)))) (q (q (q (w 0x1b40f740b5872e 0x170c11b823b00ce 0x188c47e863c819b 0x9413982a115ca) (w 0x192a067c47f02e6 0x30c13040ef8186 0x3f61cf817681ef 0x3be37c80ef0e21)) (q (w 0xe9205ac0b50f49 0xbec230874f0826 0x96c0fe4129806a 0x9ec283846f0232) (w 0x1cec3ca877d0186 0x30c0e441198856 0x4cc08c84610293 0x46600880350252))) (q (q (w 0x4408c80cf0275 0x193c39c85468253 0x264a09dc47f08aa 0x29c44bd80310306) (w 0x43c1af81a9034a 0x11fc12b80cf14fe 0x4a409d8a6f05ce 0x11fc00880cf04ae)) (q (w 0xdf406f40318232 0x33e23f85450786 0x1ae41d18b430de9 0x37e008879500c2) (w 0x37c13d81c90165 0x11fc04a8133009e 0xc600881190062 0xd9407e8a811269))))))) (q (q (q (q (q (q (w 0xc6008803101fb 0x43e09e8459126d 0xc600881270062 0x5c208cc6a91021) (w 0x281c4798afb01a2 0x105c161860881a3 0x26ca094c223064a 0x23cc1e380d1174e)) (q (w 0xc042ff840281a3 0x5a45ec875482e3 0x60e129833282ef 0x62e1d0822f0401) (w 0xcba0d2c28b0575 0x1e9c27a82330316 0x1e543d2879f0f42 0x6a6180866f0f36))) (q (q (w 0x49c008810f0069 0x129c34d86fe806b 0x2d434385110a1a 0xd40188a130602) (w 0x171c5ac40b58022 0x18bc37a8b430d3a 0x444798a070016 0xd424282e70182)) (q (w 0x812005c0b50062 0x2c05ac13f0516 0x2e7a005c0350022 0xf0c22180e7046a) (w 0x9ec0658b430852 0x34409983130b42 0x16f449a82e70182 0xd4008800b0062)))) (q (q (q (w 0x202c16981108017 0x2134068c4b90f42 0xc0417385ff0182 0xd405a800b021f) (w 0xc240e4400b8022 0x37c13d80b30292 0xd640cb40358016 0x2d6479811502ce)) (q (w 0x52010c0210da1 0x1a3c2dc86db0b5a 0x14bc07b80c30196 0x152c09986f505be) (w 0x1e943d381291562 0x1184242842b0e76 0x2c01a80110062 0xa5444482f2802b))) (q (q (w 0x3a444940df874a 0x4cc1ca80ef061a 0x37c0cb841306b2 0x118400a82590dea) (w 0x37e00580350022 0x192c2f384971021 0x37c06583a5052a 0x2c230801504b2)) (q (w 0x3be059827a81bf 0x72400a40f78016 0x2eac09980f70186 0xc401a848501be) (w 0x10a409c8582802b 0x2d401081610b5e 0xbb449a81af08e6 0x8205ac8f30b7a))))) (q (q (q (q (w 0x22c0394021929e 0x11bc00c80738076 0x12840b2850700ba 0xe2c3cd873b0f42) (w 0x4cc06181c90186 0x5405a80f70042 0x2c0188011024e 0xa2c1aa400b806a)) (q (w 0x2c00ac13f024e 0x28341ba400b8022 0x1a0c1eb82b309ba 0xb34167859b0cd6) (w 0x8f2008c4d10cfa 0x170c00881b90366 0x48a008c4770746 0x6dc05780ab00b2))) (q (q (w 0x860be8593047e 0x1b3a01ac4b10ca5 0x8402f80af863a 0x1bbc2e18229006a) (w 0x1bd416682cf0196 0x1d7c3f987a70a22 0x1ff41d183130b42 0x2042010c8110016)) (q (w 0x86010800b0072 0xc042ff86a90f49 0xd42358020806b 0xadc17940218042) (w 0x37e10b8688816b 0x156207bc18f0525 0x108c18541118262 0x1bbc08887cb06b2)))) (q (q (q (w 0xea41e181330482 0x11642218445044a 0xc4c4eb87fd0e22 0x2c5d187a701d2) (w 0xcc2074c0e70042 0x21345cc411580b2 0x4a618085ff024e 0x4de1dc81370c49)) (q (w 0x1fc02980330615 0x1b3c206815f00fa 0x4cc38881150dde 0x5c405c80b10452) (w 0x9bc3c884670582 0x141c00b85ff0b42 0x1fcc3af83010626 0xce3d380e91022))) (q (q (w 0xf1c04980d70e79 0xa1c152405391e6 0x92443d824d0052 0xe74240880504ae) (w 0x1c43e588f31496 0x141c05482e70182 0x3a4010800b0f4e 0x36c20b40298066)) (q (w 0xf1c04a89850902 0x2c438881330dde 0x1e9c3c881710186 0x2c01485070152) (w 0xa601980e90042 0x289c34e4033806a 0x1f628985e2806b 0xfbc1cb81790f29)))))) (q (q (q (q (q (w 0x6540ac407f8052 0x178c11d84a102fa 0x1e743cc82dd092e 0x1aa4179879b0e76) (w 0x17fc284826708ce 0x32c37a40938602 0x17fc3be82f3074a 0xc042ff86a90602)) (q (w 0x8401980930a0e 0x1fe014800b00fe 0x2c436d840d1381 0x2a408b83190efa) (w 0x25616e84ca8127 0xcc180849700f9 0xb9c357874280fb 0x49c58783ef0f2a))) (q (q (w 0x37c2fe40d78a0e 0x1f406b82d30782 0x7da03ec02900fe 0x2c9435380f5032a) (w 0x1e743cc877d0cda 0x1aa406bc0210016 0x16842f4850900fa 0xc0418984d10bfe)) (q (w 0xa4019807f0266 0x3ac50180348067 0x10dc2258136806b 0x19c1a689870486) (w 0x141c18980170c72 0x1e8427a837e80cf 0x1e5420785f700fb 0xc04337803500ce)))) (q (q (q (w 0x1e943ce87990f3e 0xcc014800b0e76 0xa41cb83ed0042 0x8ec0ed885e806b) (w 0x13d42ea8977046e 0x44435f84970bc6 0x1e6c337812701ea 0x17fc3d285090f32)) (q (w 0x32c37d40678602 0x1564c686db00aa 0x1543ca81e100f9 0x1e743cc879f00ce) (w 0xc0433781330f4a 0x19741cb83130b42 0xa400580350aca 0x142c14a40338066))) (q (q (w 0x3dc2c9403587e2 0xd405f81e503ee 0x38a01ac0f501e2 0xd428380558162) (w 0x1df428482f305ba 0x1cec3d2879d0f32 0x17fc26885e90f36 0xcc014800b0602)) (q (w 0xc042ff86a90042 0x142406b40358052 0xd409986a90f4a 0x13442ff85a10bd2) (w 0xa401983010626 0x89422c827a8067 0x1cf437a8146806b 0x247c22283cd08b2))))) (q (q (q (q (w 0x302033c8f306ca 0xe6417383a90676 0x1e5403384810a8a 0x39c01a81330222) (w 0x275c3ce80210066 0xf7a01ac00b0626 0xc0a029c66300a6 0x19e18085ff0a12)) (q (w 0x14c09980bb0d12 0xa401a85070152 0x1e6c09380330042 0xd600587a50e76) (w 0x1502029cabd05e9 0xd203ec48d0916 0xca01ac029072e 0xce07380210406))) (q (q (w 0xb7404583f10a15 0x13441d1846f0bd2 0xa401981330186 0x1e7439d879b0042) (w 0x8601a877d0016 0xd43be80550a0e 0xcc0ff81328067 0xe5c01a877d0042)) (q (w 0x25f459e40218052 0x51421987070053 0x2c0108033824e 0x1560958020806b) (w 0x1fe21a8b030a75 0x14026812d0ab1 0x2ee2a9810c8117 0x882014c0290865)))) (q (q (q (w 0x10d41a3808b0736 0xd541068a270892 0x1541898639024e 0x8418f8021006a) (w 0xa6014813c806b 0x540104055824e 0x8ec17b4015806a 0x1e3416986448043)) (q (w 0xd62f1880b0f42 0x1ff2045c3971009 0x167c3af40d789fe 0x36e0b5816f0ea2) (w 0x17fc06fc6a91015 0x2dc36d40e38602 0x3a609a8332816f 0xad2075c425020d))) (q (q (w 0x1f9a078c4c1099a 0x3d629c87e90a96 0x202c1d8844f0239 0x3c207bc7e30e16) (w 0x299c18540f188fe 0x17e2086c47f019e 0x7cc0524115868e 0x184405c816b007a)) (q (w 0xa62052c0170c8a 0xbc208bc0711542 0x1034076411d82de 0x2e415c831681db) (w 0x3ea05fc0c3017e 0x944081412d8726 0x17a414c806b04b6 0xc54081413789a2))))))))) (q (q (q (q (q (q (q (q (w 0x12b412d8251025a 0x64c3a382990e2a 0x1df43ce873b0f36 0x134449885e90f3e) (w 0x17bc0c98296825b 0x13c35681328273 0x51e2ac8794809f 0x1e743cc80a70f29)) (q (w 0x1b6a0a4c779014f 0xe520acc1930f46 0x23e4253830d152a 0x57e1f287470f3a) (w 0x2f2415e81cd00fd 0xae3ef879d0056 0x1fe12c8b8d01e9 0x47406281e9057d))) (q (q (w 0xc445a7806906c2 0x12e42f784d50326 0x1e9207ac4d11262 0x1a0439341618a6a) (w 0x1e54254849c82cf 0x5e63d0879d0f4a 0x63e3cc85790f29 0x1c9c46288ed15bd)) (q (w 0x25a402d41978e36 0x16e2eb84730776 0x2de09980b70f49 0x1d4a0d7c21305d9) (w 0x84c53f41b78426 0x5fe109817e8373 0x14b2060c3870181 0x84c34941c98426)))) (q (q (q (w 0x76e109840483b3 0x3c20eec21303f1 0x1402640f18426 0x7ae1258706809b) (w 0x58435089ab0f45 0x4745a741618db6 0x13442f7893106c2 0x8ac3b8411d8972)) (q (w 0xa5c043859505ba 0x17bc25885530526 0x12e4329846b0946 0x1cec3cd879d0326) (w 0x73e52681ce83ef 0x64c14b80a9018a 0x1dc411684b90bde 0x31411681ce83f3))) (q (q (w 0x17bc14b87710152 0xbac38d41cf8972 0x23320ffc01503fb 0x8163b882038452) (w 0x1cac109c2d3027e 0x1c6c0ff873102ce 0x8960e08223802a 0x238c35c42358c36)) (q (w 0x1aa447186ce8477 0x19dc23382290476 0x17fc11282350376 0x118a0ddc2230602) (w 0x11cc32083cf1496 0x1fc2488652846b 0x17bc33e818f1612 0x1a3203fc4b909a2))))) (q (q (q (q (w 0x1f1211ec7a70a96 0x74c159811d071a 0x16ec0bc8a4d008e 0xa4c14b80a9018a) (w 0x17fc09f82230326 0x24c425c85ef0602 0x89426a803909a2 0x1ff201cc1bb009a)) (q (w 0xe43ce87f70cea 0xe611283010bfe 0x32c0ad823500fd 0x4fc1118b090db6) (w 0x17bc04f81930072 0x6ec02682250972 0x8a423e815880ff 0x8d446680cb067a))) (q (q (w 0x89404f8039027e 0x1e9a04fc1bb009a 0x1efc0fc415983ee 0x11c0e982b3023a) (w 0x1fc04f8159149a 0xa4c14b80a9018a 0xc0425c85ff0bde 0x4fc11184d50326)) (q (w 0x11e11281bb009a 0x1fe3fe82d30409 0x6ec09f80470f3a 0x70439740398072) (w 0x132023c039002a 0xb4c354813f039e 0x2c6c18085ff1022 0x1cbc3d2828d008e)))) (q (q (q (w 0xe601c87f1002a 0x19b4353819500e5 0x1c6c3ce87a100c6 0x5a425c85ef1092) (w 0x1cec3cd87a10942 0x12342438538808f 0x77c043804a80e7 0xf400b816b03e6)) (q (w 0x212c5848293052e 0x63423c403d8326 0x9641678b09059a 0xe3401e879d0e9a) (w 0xf41c6404b8466 0x117c584409f8466 0x5660e0871a823b 0x4720bcc42501e5))) (q (q (w 0x17bc14685cf08ae 0x1cc025411d8972 0x1ac0f7404b84b2 0xb3c398875f00ca) (w 0x17fc35585c70042 0xd439541bb8602 0x12c40540358376 0x17bc2ee83010bfe)) (q (w 0x12e268867d0972 0x1ae20ddc0a900ad 0x77e09a81d380c6 0x104400e80c3040e) (w 0x16841468a4b0f32 0x1e9c01c87a10c6a 0x7ce105827a83df 0x30c33689990501)))))) (q (q (q (q (q (w 0x7bc3ca8411003a 0xc042d089d70bfe 0x1e9c3d0871b0c6a 0xe4146873b0f3a) (w 0x2e8c052850683df 0x135452583970e62 0x1f2a103c1ef014b 0x1d7c066c80b019a)) (q (w 0x19f403983970e62 0x7bc12c820709a2 0x4d435c41ef8382 0x1c6c048814b040f) (w 0x13417e87308123 0xc8c2e289368417 0x142bb89488447 0xb4c2eb8078844b))) (q (q (w 0x24411282358416 0x7bc11fc13f0072 0x115c06f41ef8382 0x173c06fc3010bfe) (w 0x8fe11f824183de 0x17fc3ce809f0f41 0x12e42f785dd0602 0x92e21286e48493)) (q (w 0x191407381bb08dd 0x92412c804b05a6 0x13540f78241047e 0x1bba025c0390ac2) (w 0xb04348801d01da 0x212414687310fd2 0x1ab400e40ed8972 0x292c3ca804f0ab2)))) (q (q (q (w 0x13e3ce804b051a 0xa3406180930039 0x24c0ef81f48127 0x1e8401c84b91092) (w 0x7d403082068127 0x13c04987950642 0xe425c88490e36 0x1d7c3f980cc809f)) (q (w 0x13c5258061872e 0x3b2049c04f05d6 0x18418085ff0d52 0x13c1758093009e) (w 0x13c3bb827a809f 0x7240ae812e80c3 0x1482049c6e10dea 0xa343fe87cb01ea))) (q (q (w 0x18404983970382 0xe402781c10b9e 0x3d43e5404f8096 0x4fc0fc40618ffa) (w 0x10940114093809a 0xeec4b4841a8047 0x13c09f82230dc2 0x109425d40cd8072)) (q (w 0x207c09a802281db 0x13c06681790382 0x53c125412f8072 0x7043bb80930e0e) (w 0x1b7c07a86e48393 0x4d449180d3084a 0x3340bc81c1025e 0x12c027804d051a))))) (q (q (q (q (w 0x7ac3ef40d38072 0x1f40e480d30126 0x704097806105a6 0xc0434a80cd02f2) (w 0xe4027804d0096 0x13e0c98b088097 0x12e42f780cd8ffa 0x3d62a7803881a7)) (q (w 0x30c2ac412f84ee 0x18ea0e4c7310ffa 0x17fc39886ef085a 0xc2d841df8602) (w 0xa7405e80c501f2 0x12e42d1846f0af6 0x17fc35480cc8007 0x33625c85ef0602))) (q (q (w 0x3e63ce8b4f0f29 0x1b426783fb0001 0x275c25c88490186 0x6215873b0626) (w 0x1c6c036c15704f5 0x63d383bb0002 0x405380c302b1 0x1e54208801d0622)) (q (w 0x275c07a828d0f3a 0x1912053c0390626 0xeec2eb86f50336 0x7417e873100da) (w 0xe405383970822 0x15e43cc406d851a 0x104400e83110002 0x3d4146879d0f2a)))) (q (q (q (w 0x603680cd0072 0x104400e81110cd9 0x1e7414681c10e36 0x3d425c88490f2a) (w 0x129c565406d8072 0x1b4208801d093a 0x1e743ca84d11262 0xa3401c804b01ea)) (q (w 0x4bc35481c88097 0x104400e83010bfe 0xe40e0828d0096 0x741cb806080db) (w 0x4025806d0822 0x607a8039051a 0x401c81c10121 0x1bd40e080788097))) (q (q (w 0x409f83bb0096 0x409f85d70072 0x63c3ce404b8072 0x6ec0c9829880db) (w 0x12e42f780791792 0x175c32280e704b2 0x12c03680d305a6 0x4fc1dd804d01ea)) (q (w 0x9a025c0390002 0x1e9c23a85430a92 0x112437a804d01f2 0x24c4180869508e6) (w 0x175c1aa81c109a2 0x12c000813f051a 0x24a013c03901ea 0x9c030802b00fa))))))) (q (q (q (q (q (q (w 0xc4c34a85a30c72 0x11240e083010972 0x175c23986f506aa 0x4fc02683bb0096) (w 0x601c80f50002 0x704000803103f9 0x6cc0b482e2804f 0x170c58482cf059a)) (q (w 0x1cc25c85ef0746 0xae12c84d10cfa 0x5442df82cf0539 0x15341d581990b96) (w 0x17bc06280bd096e 0x11bc32984a30be6 0x13412c85650972 0xe638d87250e26))) (q (q (w 0xc4247872f0e56 0x9e0e080270002 0x12e3978acd0e61 0x4fc25d80c11779) (w 0x32c2294061800a 0xc438d804b00c2 0x9e0e080270002 0x86c091803b0c21)) (q (w 0xb3458481f102fa 0x17bc06280bd059e 0x12e4237804d0ee2 0x1c9422b823304b2) (w 0xee395871b0e26 0x342025c4571011 0x9c02580270c36 0x39c10d86108097)))) (q (q (q (w 0x17bc0548b0900ae 0x15e12c84b908de 0x17bc2d1821508f9 0xbea030c2d30c0e) (w 0xc4013803b00ae 0x8ea01dc04b0002 0x1c6c23386770452 0x9c00080310f4a)) (q (w 0x2bc37a404b8076 0xbcc3548b8f0452 0xc042ff811908ce 0xee01d80270096) (w 0x12e402b80610e61 0x9c00080310097 0x76a013c2fb0076 0x11fc01281730132))) (q (q (w 0x61413681868077 0x151c26083cd036e 0x70423f80cf021a 0x187a02bc0310346) (w 0x67c0dc806d86be 0x15c2a383cd0276 0xec0068a4b019e 0x11fc01881a30382)) (q (w 0x9e013828d0002 0xd2018c4c7134d 0xa34268867d00e6 0x39436d403584b2) (w 0x14409a80cb0d72 0x1e643cd873b0186 0x9c208801d01fa 0x56401dc28d0002))))) (q (q (q (q (w 0x1c6a028c1c1014a 0x18bc01d86f50dc2 0xee01380510f42 0x14400080fd0069) (w 0x18bc07b40358076 0x96401a86e10dea 0x104400e80510076 0xa34000802701fa)) (q (w 0x2443708022806b 0x49c02581c08047 0x9c01a80230446 0xd601380010966) (w 0x1c6c0f985d704f5 0x4247802b0f2a 0xa340d78035004e 0xee2e781c1006b))) (q (q (w 0xd401d80df0381 0xd601380010966 0x244112813f0469 0x70401dc035004e) (w 0xec09380230096 0x67201ac035004e 0x1044525803100da 0x4013847f001a)) (q (w 0x17bc3534001806a 0x9e12c804d0972 0x9c38982d30005 0x134433e8477171a) (w 0x322001c04d04b2 0x28b2013c0e701fe 0x1141d1803185b6 0x843d383931342)))) (q (q (q (w 0x1e741f2879f0f42 0x197418085ff0f36 0x1fda01ac0010aca 0x69c384403b8136) (w 0xe5c0ef40458dce 0x12c065827a8097 0x1c5201ac1c1006a 0x1e5418889cb051e)) (q (w 0x1e743cf87990292 0x7043a540518002 0x134433e804d002a 0x1e9202bc2590002) (w 0xc043438023047a 0x540cb406d806a 0x704000822300f3 0x2a2c01381ba8133))) (q (q (w 0x12e42f78015032e 0xd403684d10cfa 0x4d436340278002 0x26e39482ad0296) (w 0x51406180030395 0x12ac15340a5809a 0x19141e9834b032a 0xb4c4d080490926)) (q (w 0x1c7c3988a6b050a 0x1a5423b853d014a 0x159432e89310602 0x19f412c8073009a) (w 0x1c9a052c0c709a2 0x36c04d80a50052 0x26401381c1018e 0xd403684d10cfa)))))) (q (q (q (q (q (w 0xc3ef40278002 0x1d2c04d8145061e 0x1a5c02b804d0416 0x134433e809904b2) (w 0xd4013800500da 0x1fda001c1c10002 0x474001402788ae 0x14f413c855e8053)) (q (w 0x2f45ec83f30206 0x64c47c84ad018a 0x1d1c3cf87a1025a 0xa343cd879d07ca) (w 0x19f449884b90bba 0xd6001800109a2 0x17fc3ff809f0fe9 0x12e42f785dd0602))) (q (q (w 0x1c5a02bc0030002 0x13c3a780e70376 0x13401a80570eae 0x12e42f7828d0052) (w 0x13c06b40038006 0x1cba014c25903aa 0x2e063800b0072 0x9ea01ac4110029)) (q (w 0x1e8400a8063040e 0xc247802b0e36 0x24400a40398382 0x123c005404f8e36) (w 0x1b3a001c0390006 0x1cc400f814b026a 0xb4c2d283d28017 0xc04d80c70016)))) (q (q (q (w 0x1a5401c813f009e 0xe0e080010602 0xa00fc16b02ed 0x213440540398b9e) (w 0x96404581d509fe 0xc18085ff0072 0xde410040398002 0x8c3d28859045e)) (q (w 0x1e9c119832f09ea 0x19bc3cd879f0f42 0x7c01c83010d2a 0xc00084b90bba) (w 0xc042ff8b3280af 0x1cc2031c0570002 0x1d3c073812b0376 0xe40318757065a))) (q (q (w 0x15c3b9800300ae 0x12e42f785a30072 0x540ac40038006 0x1e843a281d28073) (w 0x741c5804680af 0xe8c37a871b00ae 0x30c0a3828d0006 0xa343ce8057003a)) (q (w 0x11e38d83a30dea 0x137433680430061 0xd40c4801d1342 0x13d438d8047091e) (w 0x159432e83130b42 0xe8c3348649051a 0x1cec3cd879f0006 0x418085ff0042))))) (q (q (q (q (w 0x1bd437087a70f42 0x1e8422b80390746 0xc40e0804e8063 0xe9c04e86b8806b) (w 0x1e940d4822f0402 0x13d42d5866f0046 0x8cc02787a70602 0x1e7c3d08031006a)) (q (w 0xc6000873b0f36 0xbaa01ac191052d 0x109401880150382 0x115c0e080310096) (w 0x50201cc03101c6 0xf64423837b096a 0x123c11b8389150a 0x28bc16980bb07a6))) (q (q (w 0x1c943988167095e 0x1cbc39587290e26 0x226c32e8031002a 0xc0434385ff0aca) (w 0x3ac23740438002 0x13d403e82d9049e 0x36c005809b05a6 0x226c0218561018e)) (q (w 0xc4001828d0aca 0x7040008039000a 0x11bc04284fc808f 0xdd401f814d0286) (w 0x166c2c986490312 0x10fc5ec8019031a 0xb3416787f3175a 0x8cc1c6847d1666)))) (q (q (q (w 0xc042ff80310006 0x425c85dd003e 0x31401a4019808e 0x17040c48041029a) (w 0x5ec115822d156a 0xcb416a84ff03f2 0x202c3ff8b9b05a6 0xc02180190fde)) (q (w 0x168c2f7813f0062 0x13425c85dd003e 0xe02380010072 0x2b5c37482530fc5) (w 0x248c09a870b029e 0x6440587ff065a 0x11c25c85a30006 0xe00080310072))) (q (q (w 0x660e8822b1095 0x48c0f2825b08dd 0x164c32c84bd032a 0xb6c16e866902fa) (w 0x24c418085ff05e6 0x1d7c008403189a2 0xc042ff86a90056 0x96403985650cba)) (q (w 0xeca008c4d10cfa 0x17fc17985c305b6 0x6426889310602 0x1e743d381930057) (w 0x1cec3cd879f07ca 0x12e42ee80030a22 0x16401840358002 0x175c0b186b90472)))))))) (q (q (q (q (q (q (w 0xc28882f30dea 0x1e6c39d83010bfe 0x1e7400a85610f4e 0x70438d800107ca) (w 0xe600080788063 0x144401c85610021 0x19f4018808b0006 0x460e0800109a2)) (q (w 0x1441dd815b016d 0x134002813f009e 0x134433e80110132 0x4d41dd82888063) (w 0x2c02d820d09b2 0x19f425c85a30072 0x964008813f09a2 0xd2005c1c10062))) (q (q (w 0x4600587a708d6 0x17fc00880290439 0x425c85ef0602 0x57c07c40118016) (w 0x24c4001828d07ca 0x134005800109a2 0x18440240118022 0x17bc00580110052)) (q (w 0x1ae2005c0010972 0x32c0b183a500ba 0x2c17986f50bae 0x56400a83010bfe) (w 0xb6c116849e8023 0xbcc2e18293052e 0x12e42f783010bfe 0xc343998a948053)))) (q (q (q (w 0xa2018c39d0736 0x1e9c00881930032 0x1cec3cd879f0f3a 0x425c85dd0016) (w 0x77c06587108017 0xc042ff81710d52 0x70400582eb0016 0x1bc0a682928023)) (q (w 0x17bc01887cb00d2 0x1fcc00184d11262 0x10fc11680190326 0x12e42ee800b100a) (w 0x1aa400880010ffa 0x2e18085ff0016 0x10fc0c982ef039d 0x13409f87f30ffa))) (q (q (w 0x5410987308023 0x175c005804f0006 0x66005813f06aa 0x7dc3d240358382) (w 0x7e201cc0350f4e 0x1063f6880505a6 0x44169807d039d 0x13409f81930082)) (q (w 0x1774180869500fe 0xc01c813f0972 0x6401a800b0002 0x175c21280448073) (w 0x24c5e44041827e 0x104008817b00fa 0x175c1dd86f50046 0x177418086950bfe))))) (q (q (q (q (w 0xe400c80010972 0x2e005813f006a 0x1bd2008c07511bd 0x16f4179801989d6) (w 0xc042ff800b03fe 0x812011c0010006 0x2c0b080cb0dea 0x12e42f783010d0e)) (q (w 0x4fc001831313ae 0x1dc201ac023009a 0x4fc39882030032 0x5401180010b7a) (w 0x11f200cc0030016 0x17fc01a80190406 0xc011813f0602 0x12fc1ee85288033))) (q (q (w 0x8e001800b0032 0x8c09f89d308e5 0xc00580010032 0x3ba001c0d50003) (w 0x66344800b8002 0x1bc2011c00101aa 0x3c23940358196 0x115c3c6400f8b7a)) (q (w 0xe60118001058e 0x5439581670e5d 0x1cba01cc03905d2 0xe41808015092e) (w 0x2e174800a8073 0x9f439840398072 0xe409f85ba8083 0x23d434a83c48073)))) (q (q (q (w 0x1cc4391844905a6 0xe40d18a4b08e6 0x4fc00a871b0e5e 0x12ba021c1ff009a) (w 0x17fc39580458466 0x3c00a80230602 0x540ff813f0086 0xe6174800f8072)) (q (w 0xb1a007c00b001d 0x3e000800f0072 0x8a01cc0010edd 0x115c0114043835e) (w 0x12e168862e808f 0x17c364813503d9 0x7f40238023001e 0x42023c00f0446))) (q (q (w 0x104401740118902 0x4e00780430026 0xbe35881350de1 0x11c007856d0025) (w 0x2cc02586f88027 0xba4021c77d0f1a 0x11e00980230002 0x8c4466815d0d6d)) (q (w 0x1be416884cb0452 0x1b8401180010efa 0xba40238013001e 0x4009876f0026) (w 0x11a425287ca801f 0x13bc41b84a902ea 0x6400080428027 0x1140018023821e)))))) (q (q (q (q (w 0xba400a83010bfe 0xe0008023058e 0x8c163801517b9 0x1da2001c0030002) (w 0x3b40014043826a 0x8c00180430046 0x47a001c0230072 0xa011c097011e)) (q (w 0xe00a871b0082 0x10440014015884a 0x3c07483da8073 0x1c400183130b42) (w 0xe409980150032 0x5e4001400f83fa 0x1dbc0058003801e 0xac4000c0030002))) (q (q (w 0x1fec1c988108007 0x201426b869a8017 0x3e18086871006 0xf42005c00b1011) (w 0x403b87f7022a 0x661c98730802b 0x201cc2630001 0x42400040418a32)) (q (w 0x11608280008087 0x2023c1010001 0xb84000404b8592 0x1461418000809f) (w 0x202bc2e50001 0xc4f24059858a 0x186001874880bb 0x2031cb610001)))) (q (q (q (w 0x1144000406d84d6 0x1d61a9800080e7 0xa2000c10b0001 0x10c429e40038006) (w 0xa605c80870112 0x1e4203bc3670ff5 0x1f3203cc7890726 0xc4c28386390652)) (q (w 0x195c0da407d803a 0x60203fc1e5017e 0x6b2022c045008e 0x1ca2023c4770bbe) (w 0xbd200cc7270032 0x2cc37c879105be 0x21e233872e810b 0x1be43c884c50f01))) (q (q (w 0x22e3c280b30f16 0x1e63c580790f19 0x21200cc0190e55 0xcdc1d1408f876e) (w 0x24e00b85068123 0x1ff440289911725 0x110423740978f22 0x26626885e90526)) (w 0x14204dc1bd00a1 0x19e40e2809d88ae 0x52c051013f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,2535583481010590713603295122047008),(2,1761313),(4,1035926881885814886),(5,74962256289156282127835178),(6,129208120197234),(7,9150666053128802951274),(8,75264524655622965469765746),(9,614080523629888811676910542935),(10,4868347823491056700655860959764522),(12,72544183289019029984198686),(14,14362787926),(15,166042362306595),(16,175929444081696),(17,6936782004019558244492),(18,1058472920454586482),(19,1080990361251602464),(20,916146359717950851494646571027),(21,27587237364549848229505221950135171011674642858016),(22,9187564043226314358990),(23,1121483170647343120),(24,13208954252942988075046),(25,126450682568735),(26,86871686496284),(27,26297162157928485549760538),(28,12148170866),(29,8855491124144945102947),(30,6288294727676274688678202582630447),(32,98415552807026),(33,14698127515),(34,99516339675270),(35,108207753240108959116648551),(36,517972787932479526),(37,103366039781530),(38,704545),(39,183),(40,46),(41,1000352269497775491762478137376),(42,1035948317663830047),(43,159),(44,1400987),(45,136899936370718),(46,91284894117780385517895718),(48,65889777709046191922167814),(49,132506923581613),(51,309521583516948913875558064146),(54,124259243548786),(57,1058466873409642653),(58,647199),(59,9150639029324633497699),(60,72544183289032224123830314),(62,539806541374907979988367302682),(63,32702437332454480851705722888155690388986840408074),(65,247603725516224686323537100806),(66,1441251939940958240),(67,1116979572227964958),(69,104580717454789900360925215),(71,100059182399520),(72,113260167282720),(73,17594266632199),(74,68722698330144),(75,7261716727097430329842488660860975),(76,8486213926214093389871),(77,9150666050928169631776),(78,925728),(79,9150666024536668233760),(80,129207784546474),(81,3154452512),(82,1117024661198323744),(90,563013732343971872),(95,193140409412957761349448032266),(101,1286297),(110,53174921293819925693719580242392301578),(120,72846451641938078321229871),(121,136899802103841),(125,20605366676720917908702815054700265506),(129,264949393471234821048244518918),(131,963870386419859479),(137,4612231017211802509372),(139,6288116491816483679071804720406550),(141,436943330585811472800078864689718490275866),(144,1787947744971800582),(145,1823976541990764550),(146,69520835506141546326384679),(148,1080977163420958751),(154,16711393425),(155,19109822904840388723010964683852341270),(156,1950115267191627798),(158,120407127719969),(169,409845160357314579),(170,202317723639856),(178,391843407305375775),(185,1058472920454709362),(188,16711401505),(191,9187564043226314096687),(193,986401578696253487),(197,500916415749506926664019004609357670637602),(208,86871687438366),(209,1058472916629209118),(210,1117013114849484828),(213,411077715827796721407849408258558233034758),(214,132506856521935),(223,1751943688910815250),(225,63229100089351),(226,74962256072979097403523103),(227,127007486034006),(236,8523413693780991590447),(238,8855473083357954695190),(240,1117025214444388559),(241,1823983689890258962),(242,14351814606019314769930),(243,1121514515318685720),(244,7261870192064704909931283600498710),(253,3154321425),(256,2535600816102105216254874847871010),(260,819738698756382743),(271,11437499269896189689875),(272,113254932422687),(275,26391433527334),(279,13577348635934796931113),(289,409868250168680467),(290,1085496718316396658),(297,14698094737),(298,127248593081348227099713558),(302,1117010369224900753),(303,36574286205931623916429337),(306,981863889644036127),(308,129208120172751),(312,8043600100958507622422),(313,1017933926738837618),(319,7600770210675497902111),(324,981871590655082529),(328,968357486459609111),(341,86871082917935),(349,136349911769116),(355,12214255649),(363,2028377149487147582856308617043978),(378,175925887369248),(384,413),(393,428),(399,119852807495711),(404,12765664862997775466522),(407,13577366650333239574575),(409,113260302041135),(415,98968060395688),(420,16174678121),(423,13893189703),(426,10604478497),(442,58830449360938),(456,1396146124343336982),(457,4612203994514123972650),(465,491552),(471,12618694442787824951318),(496,124259109585010),(497,1540294300586926102),(510,1540278906820018198),(517,16711868620),(527,16711778457),(536,8634112154473641828406),(541,810742502202261534),(555,7583686688),(559,8855473083357954695207),(560,12214755382),(563,8120565792),(565,8389599347),(567,3691397142),(568,47832447205401),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(589,5839142934),(601,136905372819687),(604,432),(605,86871620321313),(613,4026925088),(615,12618090908207934595091),(616,420),(631,424),(643,17594266632214),(658,1121528814205984944),(663,25233924212),(667,206716307144808),(671,29922832695026112912244742),(686,130307900170411),(690,416),(695,1085497260689489952),(720,3514655),(733,1695904),(734,132506856513737),(737,393248),(747,16711418013),(749,3481903),(756,3449143),(759,3547447),(762,1612416773058781222),(771,3547457),(773,15772278989),(775,1035908187906162790),(779,129208120082546),(781,66528037167136),(784,71032952232058840738758770),(796,3514715),(803,1085496717980836020),(814,3416427),(815,1080993118353334442),(816,3481963),(822,10551929453568162258970),(828,1080950775141892126),(830,3449203),(834,34760565381070958293868591),(847,235851083202582),(849,132506721845357),(850,927828394858102817),(853,1441214007192444960),(855,13892788369),(869,113648177664750485792235550),(885,126454307012669),(896,188030649032726),(902,517973337956999210),(907,8486322015906839584791),(930,14429692049),(944,3416411),(945,3691298838),(946,1116979579208007713),(949,115460667285618),(952,491568),(957,63228026216470),(1051,3481959),(1059,37783396502000237560561704),(1060,3547423),(1061,11142297321521979711530),(1062,175929444130848),(1068,114852565094406983399596124),(1101,3416445),(1105,15503909071),(1113,8486484121853924925523),(1121,1085496717980852429),(1122,8633787858466026315806),(1124,8892141388778314014750),(1132,14430101639),(1134,8486484158686758821927),(1142,1116979576859156510),(1145,14698537099),(1148,13208332681418425950255),(1150,129207784136843),(1183,1761484),(1192,120410416455878),(1211,13577348635934797389872),(1214,10537345169),(1220,819734300642893855),(1228,175930249314333),(1232,13356005721448725102666),(1236,16174096433),(1259,3514711),(1268,1116991675178483832),(1279,128103306305670),(1306,1080993118353457354),(1317,15772377295),(1331,1085496717980950733),(1333,8486430102296889712670),(1345,1040418382992457758),(1347,13208413748962376736809),(1355,927841589400092719),(1357,487304290122605574901487157182466651111458),(1370,14315123789751940145186),(1374,14905419600110645796898),(1376,819754099772031030),(1392,109411771653782901061181479),(1407,1058470171944542378),(1410,11031603344631304355874),(1420,15772278937),(1423,1116979578671136815),(1426,1396163716931960863),(1432,16108069005),(1438,1035914785915191329),(1439,130303739035793),(1454,136905372278929),(1455,711652309847171095),(1481,108203104088588605979025455),(1484,1080977170870698031),(1499,130304208887976),(1502,1117010368755138712),(1516,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x29e395845f1649 0x8cc5ec884b0249 0x26c2ed82c71732 0x26e0288a4b09de) (w 0x212c46e87170ef5 0x13bc2ed823317b2 0x2a602882c7009a 0x27c02682c7014e)) (q (w 0x14404d84d10bd2 0x186c0e2409b839a 0x27e007800b0032 0x1b1459e897d0dd5) (w 0x25c02f83930226 0x3c0058019002a 0x27c00284ef106e 0x2a40ee400b80a2))) (q (q (w 0x27c02680c30016 0x14404d80790032 0x8c025400b839a 0x13b432f8b310002) (w 0xb2c126804a802b 0x51400a82ba8033 0x2c7a00ac13f0906 0x1444bb87650d5e)) (q (w 0x1f7c22682008047 0x1fec02a8859045e 0x5542b2889b0046 0x19bc02884f50466) (w 0x4c3e440238602 0x62c3e040138d0a 0xcbc01180130ff6 0x54007809709ea)))) (q (q (q (w 0x8cc00f81550d96 0x29402682c7014e 0x1a1c2ed88370bd2 0xc0427784d10cde) (w 0x172005c0510016 0x2c9400e4013960a 0x8cc04240158816 0x73404080008047)) (q (w 0x94414940558356 0x132c16e805c810b 0x4840f185d1157a 0x1f8c51a83470486) (w 0x1ac0328a4b0c16 0x1d5440584d51732 0x13bc2ed87ef0e56 0xec01587fe812f))) (q (q (w 0x17a404280970057 0x117c27784d10bb6 0x1fbc3c687f71016 0x14424184570eaa) (w 0x2c0bc800b0ac2 0x26e10c84668017 0x1b12052c2170b85 0x24053c05f16ba)) (q (w 0x1940f28ab48153 0x1fcc2338085052e 0x13442f488110ebe 0x122403340af8326) (w 0xa4c29b80b902da 0x17a40c98687052e 0x2ce028830109a2 0x119c55a81e5052d))))) (q (q (q (q (w 0x17a43df8741010a 0x2de032807109a2 0x144057854b0165 0x14fc55e80948167) (w 0xc34121849903c6 0x1f9c1cd839d068e 0x1f2404281b11496 0x2cc3f8875b13d2)) (q (w 0x2bc035807100ca 0x120c03180510326 0x17a427788370016 0x11ac3fe409589a2) (w 0x14ba04ac0950ff6 0xd2429b40b38d0e 0x119c18082290d0e 0x2c04a88ed0e5e))) (q (q (w 0xe6c1a38242812b 0x2a5c0338a4b0f0a 0x1e1c38c87910f1e 0x25602880950e6e) (w 0x75c0e882d7026d 0x11dc0248a8701f6 0x20dc3af87f3100a 0x17a40c9808509de)) (q (w 0x122429b40bb89a2 0xc04343802900ce 0x5b42a584d10cfa 0x17a405d82970526) (w 0x1f22014c19309a2 0x23e41868071073a 0x13bc41b802900ee 0x1ff42a580b28053)))) (q (q (q (w 0x14418080290ff6 0x13e401f808280ef 0xfe38683750386 0x96c01f801b0205) (w 0x2a1c47c8539010a 0x1ca439888c50326 0x1c9439388ed0e5e 0x13bc41b80770e26)) (q (w 0x144268867d0bd2 0x6c0f08a968037 0xfe0058051012a 0x1de061840b0039) (w 0x13442f481930532 0x17a400a408380a2 0x2a4028819309a2 0xfc323806300a2))) (q (q (w 0x15200ac4830016 0x8c417a82270596 0x176c18085ff010a 0x1ac426885e909de) (w 0x6c4392871316ba 0x64c031843b002e 0x2c01f80150e4e 0x17a414b80510906)) (q (w 0x54393819309a2 0x20dc018401580a2 0x5e028819309de 0x12419c807f052d) (w 0x1efc3a084771726 0x1c403280170f86 0x20dc2b085110326 0x14426885e909de)))))) (q (q (q (q (q (w 0x1c07089fe802f 0x84459f800100f6 0x6b4293820f176e 0x1f043628009048e) (w 0x5c038805f014e 0x20dc023400180a2 0x1e393872909de 0x23241c786a309b5)) (q (w 0x129c00383330e3e 0x1ca44628b9311f2 0x20dc33080010e4e 0xfc028801509de) (w 0x2d7435b40018016 0x1c640318ac100be 0x1e2c0238a96800f 0x1e242778837000e))) (q (q (w 0x120c028803f0002 0x30c3b140018016 0xb1c0288193009a 0x40198001000f) (w 0x1e00380328017 0x16c397846b0e61 0x11ac07d4015827e 0x2a1c14b80bd0206)) (q (w 0x20dc3928713010a 0xc5426885e909de 0x52018c1930092 0x1fda000c0010016) (w 0x64c04b400b909a 0x9d424184570fee 0xfe23080510002 0x4da023c339017d)))) (q (q (q (w 0x5ac2568071017e 0x2e4c19c848903ae 0x64c02484ef106e 0x3e007809f038a) (w 0x1d543f7802b1015 0x64c007856108ae 0x17fc00584ef0bb6 0x22429e400b8602)) (q (w 0x70c081825b0532 0x64c5c984ad17b2 0x1c9c3958729118a 0x176c13a800b0e4a) (w 0x19f42f484ef106e 0xd3c024400b89a2 0x1e44d0821b068e 0x10c43c58a970f22))) (q (q (w 0xfc00587890f1a 0x402884ef0cc2 0x3e0c982268017 0x1940f181e5043d) (w 0x2ad426885e90432 0x9d402885c3157a 0x1c9c3f5874d0002 0x12c16582f48057)) (q (w 0x7340508083049a 0xc042ff8483001e 0x17d41ce403f80a2 0x14fc47c40558a52) (w 0xe74041830d04b6 0x413a84831186 0x8ac116806500d6 0xac01f84ef106e))))) (q (q (q (q (w 0x45a03cc0510016 0x2ad40f181e504b6 0x1e43a087bf157a 0x17a40008275007e) (w 0xac032807109a2 0x2e410f403f80a2 0xe7405b87c880f3 0x1e429f8499061a)) (q (w 0xfc2e1822d0456 0x9d4035807100ca 0x13bc41b81930002 0x14401584d10bd2) (w 0xe8c00c8098807f 0x120c02880a1083e 0x1ee2ae85268033 0x2f405681e70039))) (q (q (w 0x1c7c0df825b0532 0x8a455a801900f6 0x2c00082750b86 0xac26885e90326) (w 0xfc392871300a2 0x21c4d485368033 0xfc00c872f11da 0x6618086870016)) (q (w 0x15201fc5d300b9 0x23c1148a970432 0x1e2427788370016 0x125200cc0510032) (w 0x8b4115853f0692 0x9d403c806b00ca 0x13442f484ef106e 0x2a6a02ac2290326)))) (q (q (q (w 0x1c94462822d0456 0x15842e180550e26 0x144400082750036 0x6427788370016) (w 0x6028802b0326 0xc34270821b0091 0x2a5c1cd839d068e 0x10c43c484ef0cc2)) (q (w 0x14400c80010f16 0x292c194831e8003 0x18e42788221068e 0xc4c0e6812b00e2) (w 0x120c0288033001e 0x4fc02d400b809a 0x17a401e87708033 0x1c9c27784d10bb6))) (q (q (w 0x135416380510016 0x16ec110400b8002 0x6e028813f00e2 0x231401880190e5d) (w 0x13400d87270e52 0x4163800b00a2 0x1e00380008017 0x17a414b81a1020d)) (q (w 0x64c11884d10d62 0x1402880070e4e 0x60058001058e 0x14a003c8b3006d) (w 0x1c1c37581e30236 0x236430780450102 0x1f7c1868007003a 0x135413a8a4b073a))))))) (q (q (q (q (q (q (w 0x1d3424188fd0a22 0x1c43e087fd0fd6 0x1e00080e700a2 0x24053846b0ff5) (w 0x120c03187fd000e 0x19c366400780a2 0x2602f86b30d86 0x121c03386af0dd9)) (q (w 0xe7418688f902de 0x230c03b80af0012 0x2e405884ef106e 0x1f22004c0510a0e) (w 0x1b7c3a080670832 0x7400487cb0f7e 0x141c06180b10172 0x39c0288071000e))) (q (q (w 0x72003c4830002 0xd1c3918329127e 0x407384f115fe 0x1ea004c4831186) (w 0x240e6800f0452 0xff2004c72700a2 0x6845af400b83d2 0x1c9c535800b001f)) (q (w 0x284205400b8e3e 0x48a00cc48300b2 0x21c55e829304b6 0x1bc005801d0032) (w 0x2438f82ab00d2 0x18e441b85e9010a 0xc4c27784d113ae 0x1c4c39287270326)))) (q (q (q (w 0x1e0008051000e 0xe6c1a3893f00f9 0x1c43c088c31496 0x120c02880070e32) (w 0x102a003c00101ce 0x8cc01f40098c16 0xe8c0e281e305ba 0x135400480af003e)) (q (w 0x141c05c84ef0bb6 0xc4c2d0866d003a 0x26028819301ce 0x1aac11980210355) (w 0x2e643df8741010a 0x2e401381930012 0x39c03885070126 0x176c18085ff0002))) (q (q (w 0x1c26885e909de 0xb74009400980a2 0x21435582330042 0x1c9c398872b0326) (w 0x135400487130e4a 0x13bc2ed83010bfe 0x14400384d10bd2 0x24011878c8013)) (q (w 0x14400383010bfe 0x23e40238494800f 0x13bc41b87550076 0x1abc37240098326) (w 0x17c03887c10d8a 0x39c28380b100a2 0x2c00b80288017 0x4e0008051000e))))) (q (q (q (q (w 0x2c00984570011 0x39c038850700ca 0x602880070002 0x1c7c1c780a509c1) (w 0x13bc4628661073a 0x64c3948049061a 0x14400380010e4e 0x19b40e3400188c2)) (q (w 0x2da003c4b91092 0x2603887c90136 0x2e62005c67900a1 0x17bc1c84013813a) (w 0xba00bc4b90b86 0x12e430381fb1332 0x1cc420c86d300a2 0x10c272804a8033))) (q (q (w 0x8a4378824d0a4a 0x170c4cc846f0596 0x6e25c86070746 0x275c00d83e30e45) (w 0x1cba00dc7210626 0x12cc009401f88d6 0x144004800100a2 0xb4007801a8043)) (q (w 0x14419980190e42 0x8400580010e62 0x3e0108731003e 0x22009c01300a1) (w 0x1214000801302fe 0x19e4004c00f00a2 0x5fc00f401380a2 0x2439880130033)))) (q (q (q (w 0x4028800f090a 0x3e00082690013 0xec43f4899900c1 0xc3400e84cf07fa) (w 0x4c41ce8a4b001e 0x12e400389d70c0e 0x19400080090626 0x142003c05100d6)) (q (w 0x5e0618013802e 0x12140ec801b803a 0x1440008009000e 0x22005c00b000f) (w 0xb7c05a40099496 0x1bc4397856f09e6 0x1cbc12f86d30196 0x3c39084b311da))) (q (q (w 0x1cc400580090e46 0x2a004c0070002 0x1cc400484850032 0x11840008051000e) (w 0x175c09e4001809e 0x992003c001027e 0x275c1d78289026a 0xb1c06180070626)) (q (w 0x692003c001009a 0x40a28007027e 0x2412a84d08013 0x13416380c3000e) (w 0x2003c04f0002 0x602b8007002a 0x11fc0b9806d01b1 0x4a40284007804a)))))) (q (q (q (q (q (w 0x185a004c0010346 0x341aa845900e6 0xe419f400b8002 0x188418584c307c2) (w 0x240318a6701e2 0x11fc003800d0016 0x12e2003c00100a2 0x1e043e082090272)) (q (w 0x26003805100ea 0x170c005c22b0005 0x3e39387310326 0x2438987250e32) (w 0x2600380510002 0xc4414b869f0bd9 0x1a940838b3d0326 0x24002804d058e))) (q (q (w 0x1e0278051000e 0x14403a81650f01 0x1af43a280908013 0x56028807100be) (w 0x9fc00a80090039 0x16f45de400980a2 0x58c3a281350e4e 0xb7c00186f10326)) (q (w 0xe8c358872b0456 0x1cc40fd84570b86 0x1c9438980510002 0x1daa00ac7190da6) (w 0xc4c12689d70e02 0x41c09a876508e2 0x1402683550976 0x243698719002a)))) (q (q (q (w 0x15c02780070002 0x5c04e878c800f 0x1044004c01d0cf2 0x1a00ac04f00a2) (w 0x5412284bf035a 0x1a00ac001000e 0xc9c4a840199496 0x413980410816)) (q (w 0x64240800911e6 0x54003804f00a2 0x2452580108013 0x2600a80070002) (w 0x3a008c04f0035 0x14400887130e4a 0x9c438c40118002 0x2420881070022))) (q (q (w 0x372004c04f002a 0x17fc2d4884900ca 0x12e439b87870db2 0x7408381650602) (w 0x1c02780511146 0x15c44238ae08023 0x8ac059865d0006 0xe8c05183010aca)) (q (w 0x2a0c3978731010e 0x4438987250e32 0x13c0048051091e 0x54c03340038002) (w 0x1e1c3c2878f0f22 0x14400c80130e6e 0x19a008c04f0012 0x1b643c787910156))))) (q (q (q (q (w 0x4414887370f0e 0x46027800900a2 0x14422b81e10389 0x240018011009e) (w 0x2340334011800e 0x1e3c3c885070936 0x41c00b87370f0e 0x240288011003a)) (q (w 0x2c2334011809e 0x402887250e26 0x1cbc39881930e32 0xc00887190e4e) (w 0xe02780510012 0x12ec002813f04b9 0x15c001800701e6 0x1c409c87c08007))) (q (q (w 0x7406180510972 0x1e2128002800b 0x292c02881830005 0x2e20980028013) (w 0x4004800d000a 0xa002c051152e 0x3a002c0051632 0x1c4c39287190346)) (q (w 0x13c0008051000a 0xd5406580028003 0x32c1aa40018002 0x1f241c88466800b) (w 0x2626885e900e2 0x14400e80171311 0x341298002801b 0x1abc004400f8016)))) (q (q (w 0x7400180510186 0x22a003c0070016 0x15943b080070d5e 0x3400780010006) (w 0xb7c01a40018016 0x68435882310996 0xc02880010e62 0x15c0278003000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h95 h97 h104 h108 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4159,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1107 82),(R u108 Z2200 108),Z3615⟩,⟨Z406,(R u82 Z1319 82),(R (R Z2537 u97 97) u114 114),Z3841⟩,⟨Z650,(R u34 Z1719 34),Z2776,Z3950⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R u63 Z3266 63),Z4038⟩⟩,⟨⟨(R u65 Z117 65),(R u95 Z1157 95),(R u112 (R u108 Z2266 108) 112),Z3686⟩,⟨Z471,Z1381,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z719,Z1781,Z2898,Z3970⟩,⟨Z952,Z2014,Z3337,Z4061⟩⟩,⟨⟨(R u1 Z211 1),Z1212,(R Z2324 u111 111),Z3763⟩,⟨Z530,(R u95 Z1484 95),Z2679,Z3908⟩,⟨Z778,(R u108 (R u98 Z1839 98) 108),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1007 82),Z2094,Z3489,Z4108⟩⟩,⟨⟨(R u7 Z309 7),Z1265,(R u112 Z2370 112),Z3806⟩,⟨(R u108 Z609 108),(R u127 (R u95 Z1592 95) 127),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u112 Z816 112),Z1887,Z3071,(R Z4016 u126 126)⟩,⟨Z1053,(R u98 Z2151 98),Z3553,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R u112 (R u108 Z2250 108) 112),Z3620⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨Z654,(R u98 Z1739 98),Z2789,Z3956⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1955 u104 104),(R u63 (R u32 Z3273 32) 63),Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R u108 Z2273 108),Z3718⟩,⟨Z512,Z1429,Z2652,Z3885⟩,⟨Z725,Z1791,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3976⟩,⟨Z963,Z2064,Z3432,Z4079⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2329,Z3774⟩,⟨Z542,(R Z1498 u125 125),Z2690,Z3914⟩,⟨(R u32 Z783 32),Z1854,Z2965,Z3997⟩,⟨(R u82 Z1011 82),Z2103,Z3498,Z4112⟩⟩,⟨⟨(R u7 Z316 7),Z1277,(R u63 Z2398 63),Z3816⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z2745,Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z1894,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4022⟩,⟨Z1065,(R u98 Z2160 98),Z3575,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4167 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1121 82),(R u112 (R u108 Z2255 108) 112),Z3639⟩,⟨(R u65 Z441 65),(R (R Z1362 u28 28) u31 31),Z2598,Z3866⟩,⟨Z663,Z1763,Z2859,(R Z3960 u126 126)⟩,⟨Z934,(R u7 Z1976 7),Z3321,(R Z4049 u126 126)⟩⟩,⟨⟨Z159,(R u32 Z1190 32),(R Z2297 u61 61),Z3724⟩,⟨Z518,Z1447,Z2656,Z3897⟩,⟨(R u7 Z735 7),(R Z1795 u97 97),Z2921,(R Z3980 u126 126)⟩,⟨Z970,Z2076,Z3446,Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1239,Z2349,Z3789⟩,⟨Z554,(R u32 Z1503 32),(R Z2697 u114 114),Z3918⟩,⟨(R u32 Z791 32),Z1868,Z2977,Z4007⟩,⟨Z1027,(R Z2114 u97 97),Z3521,Z4118⟩⟩,⟨⟨(R u7 Z320 7),Z1285,(R u112 (R u108 Z2474 108) 112),Z3828⟩,⟨Z631,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u97 97),Z3195,Z4028⟩,⟨Z1076,Z2183,Z3589,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1135 7),(R u108 Z2259 108),Z3666⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z671,Z1777,(R Z2880 u55 55),Z3964⟩,⟨Z940,(R (R (R Z2007 u71 71) u104 104) u119 119),Z3327,Z4055⟩⟩,⟨⟨Z194,(R u32 Z1199 32),Z2307,Z3739⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),Z2670,Z3902⟩,⟨Z751,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 Z983 18),Z2088,Z3463,(R Z4101 u126 126)⟩⟩,⟨⟨(R u7 Z302 7),Z1248,(R u112 Z2359 112),Z3800⟩,⟨Z559,Z1510,Z2719,Z3923⟩,⟨Z808,Z1880,Z2994,Z4012⟩,⟨Z1043,(R u34 Z2134 34),Z3539,Z4122⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R u18 Z1297 18),Z2511,Z3833⟩,⟨Z640,(R u34 (R u1 Z1663 1) 34),Z2762,Z3944⟩,⟨(R u18 Z890 18),(R u34 Z1916 34),(R Z3201 u61 61),Z4032⟩,⟨(R u18 Z1089 18),(R (R Z2194 u44 44) u59 59),Z3595,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),(R u108 Z2205 108),Z3616⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),(R (R Z2538 u97 97) u114 114),Z3849⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),Z2779,Z3951⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u63 (R u32 Z3268 32) 63),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u95 Z1160 95),(R u112 (R u108 Z2267 108) 112),Z3703⟩,⟨Z472,(R u95 Z1384 95),(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨Z720,Z1782,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3971⟩,⟨Z953,Z2017,Z3339,Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z531,(R u95 Z1485 95),Z2680,Z3910⟩,⟨Z779,(R u108 (R u98 Z1840 98) 108),(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨(R u82 Z1008 82),Z2096,Z3493,Z4109⟩⟩,⟨⟨(R u7 Z310 7),Z1268,(R Z2380 u126 126),Z3809⟩,⟨(R u108 Z611 108),(R u127 (R u95 Z1594 95) 127),Z2732,Z3930⟩,⟨(R u112 Z818 112),Z1888,(R (R Z3092 u44 44) u59 59),Z4017⟩,⟨Z1058,(R u98 Z2152 98),Z3559,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4164 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),(R u108 Z2252 108),Z3632⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2795,Z3957⟩,⟨Z917,Z1958,Z3317,Z4045⟩⟩,⟨⟨(R Z139 u71 71),(R u32 Z1184 32),Z2276,Z3719⟩,⟨Z513,(R Z1441 u96 96),Z2653,Z3886⟩,⟨(R u7 Z726 7),Z1792,(R (R Z2911 u104 104) u128 128),Z3977⟩,⟨Z964,Z2065,Z3434,Z4081⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),Z2335,Z3784⟩,⟨Z543,Z1500,Z2691,Z3915⟩,⟨(R u32 Z785 32),Z1855,Z2966,Z3998⟩,⟨(R u82 Z1012 82),Z2106,Z3500,(R Z4113 u126 126)⟩⟩,⟨⟨(R u7 Z317 7),Z1280,(R u63 Z2399 63),Z3817⟩,⟨Z622,(R u127 (R u95 Z1599 95) 127),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,(R u108 Z3111 108),Z4023⟩,⟨Z1069,(R u98 Z2163 98),Z3577,Z4141⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R u112 (R u108 Z2256 108) 112),Z3641⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z664,Z1764,Z2871,Z3961⟩,⟨Z935,(R Z1979 u55 55),Z3323,Z4051⟩⟩,⟨⟨Z185,(R u32 Z1191 32),(R Z2299 u61 61),Z3733⟩,⟨Z519,Z1452,Z2657,Z3898⟩,⟨Z737,(R Z1796 u97 97),Z2922,Z3981⟩,⟨(R u18 Z971 18),Z2077,Z3452,Z4093⟩⟩,⟨⟨Z288,Z1242,(R Z2351 u48 48),Z3791⟩,⟨Z556,(R u32 Z1504 32),(R Z2699 u114 114),Z3919⟩,⟨(R u32 Z794 32),Z1872,Z2978,Z4008⟩,⟨Z1037,(R Z2115 u97 97),Z3524,Z4119⟩⟩,⟨⟨(R u7 Z323 7),Z1286,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3829⟩,⟨Z632,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2753,Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R Z3198 u61 61),Z4029⟩,⟨(R u18 Z1081 18),Z2185,Z3591,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1141 7),(R u112 (R u108 Z2261 108) 112),Z3670⟩,⟨(R u65 Z452 65),(R u95 Z1368 95),Z2623,Z3876⟩,⟨Z695,Z1778,(R Z2881 u55 55),Z3965⟩,⟨Z941,(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z3328,Z4057⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1200 32),Z2309,Z3741⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),Z2671,Z3904⟩,⟨(R u95 Z753 95),(R u108 (R u98 Z1827 98) 108),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u82 Z997 82),Z2089,Z3465,Z4103⟩⟩,⟨⟨(R u7 Z303 7),Z1251,Z2362,Z3801⟩,⟨Z562,(R u32 Z1513 32),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u112 Z810 112),Z1881,Z2995,Z4013⟩,⟨Z1044,(R u34 Z2137 34),Z3540,(R Z4123 u126 126)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R u18 Z1305 18),Z2512,Z3835⟩,⟨Z643,(R u34 (R u1 Z1666 1) 34),Z2767,Z3945⟩,⟨(R u18 Z891 18),(R u34 Z1922 34),(R u63 Z3235 63),(R Z4033 u126 126)⟩,⟨(R u18 Z1094 18),(R (R Z2195 u44 44) u59 59),Z3596,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4161 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2211,Z3617⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R (R Z2539 u97 97) u114 114),Z3854⟩,⟨Z652,(R u98 Z1735 98),Z2782,Z3953⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),(R u63 Z3269 63),Z4040⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1166 95),(R u112 (R u108 Z2268 108) 112),Z3706⟩,⟨Z486,(R Z1391 u123 123),(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨Z722,Z1789,(R (R Z2907 u119 119) u128 128),Z3973⟩,⟨Z961,Z2021,Z3341,Z4063⟩⟩,⟨⟨(R u1 Z213 1),Z1218,(R (R Z2326 u111 111) u125 125),Z3771⟩,⟨Z532,(R u95 Z1487 95),Z2681,Z3912⟩,⟨(R u32 Z780 32),(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u82 Z1009 82),Z2100,Z3495,Z4110⟩⟩,⟨⟨(R u7 Z314 7),Z1271,(R u63 Z2394 63),Z3810⟩,⟨Z612,(R u127 (R u95 Z1595 95) 127),Z2733,Z3934⟩,⟨(R u112 Z821 112),Z1892,(R (R Z3093 u28 28) u59 59),Z4018⟩,⟨Z1059,(R u108 (R u98 Z2154 98) 108),Z3560,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1119 82),(R u108 Z2253 108),Z3633⟩,⟨(R u1 Z424 1),Z1341,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z659,Z1746,(R (R Z2804 u114 114) u126 126),Z3958⟩,⟨Z922,Z1959,Z3318,Z4046⟩⟩,⟨⟨Z146,(R u32 Z1187 32),Z2281,Z3721⟩,⟨Z515,(R Z1443 u96 96),Z2654,Z3895⟩,⟨(R u7 Z729 7),(R Z1793 u97 97),Z2912,Z3978⟩,⟨Z965,Z2067,Z3439,Z4083⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2337,Z3786⟩,⟨Z545,(R u32 Z1501 32),Z2692,Z3916⟩,⟨Z788,Z1866,Z2969,Z4005⟩,⟨Z1023,Z2109,Z3505,Z4114⟩⟩,⟨⟨(R u7 Z318 7),Z1282,(R u63 Z2401 63),Z3823⟩,⟨Z628,(R (R u95 Z1600 95) u96 96),(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u97 97),(R u108 Z3117 108),Z4024⟩,⟨Z1070,Z2170,Z3578,Z4143⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1130,(R u108 Z2257 108),Z3644⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨Z665,Z1766,Z2872,Z3962⟩,⟨Z937,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3324,Z4053⟩⟩,⟨⟨(R Z191 u66 66),Z1192,(R Z2300 u61 61),Z3735⟩,⟨Z521,Z1453,Z2664,Z3900⟩,⟨(R u7 Z739 7),Z1799,Z2932,Z3982⟩,⟨(R u18 Z974 18),Z2080,Z3460,Z4095⟩⟩,⟨⟨(R Z294 u66 66),Z1245,(R u112 Z2356 112),Z3792⟩,⟨Z557,Z1507,Z2700,Z3920⟩,⟨Z805,Z1874,Z2989,Z4009⟩,⟨Z1038,(R u34 Z2122 34),Z3525,Z4120⟩⟩,⟨⟨(R u7 Z362 7),Z1288,Z2488,Z3830⟩,⟨Z633,(R u32 (R Z1630 u31 31) 32),Z2755,Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R Z3199 u61 61),Z4030⟩,⟨(R u18 Z1083 18),(R (R Z2191 u44 44) u59 59),Z3593,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),(R u112 (R u108 Z2262 108) 112),Z3680⟩,⟨Z455,(R u95 Z1378 95),Z2630,Z3879⟩,⟨Z699,Z1779,(R Z2883 u55 55),Z3967⟩,⟨Z950,(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z3333,Z4059⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1202 32),Z2320,Z3749⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),Z2673,Z3906⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u82 Z999 82),Z2091,Z3467,Z4104⟩⟩,⟨⟨(R u7 Z305 7),Z1259,Z2364,Z3803⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 Z1515 32),(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u112 Z812 112),Z1882,Z3001,Z4014⟩,⟨Z1046,(R u108 (R u98 Z2145 98) 108),Z3543,Z4125⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R u18 Z1306 18),Z2513,Z3837⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),Z2768,Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4034⟩,⟨(R u18 Z1095 18),(R Z2196 u59 59),Z3613,(R Z4157 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z653,(R u98 Z1736 98),Z2783,Z3955⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R u63 (R u32 Z3271 32) 63),Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1178 u71 71) u119 119),(R u108 Z2269 108),Z3716⟩,⟨(R Z509 u66 66),Z1424,Z2647,Z3884⟩,⟨Z724,Z1790,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3975⟩,⟨Z962,Z2027,Z3385,(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z1224,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z539,Z1490,Z2682,Z3913⟩,⟨Z782,Z1852,(R (R Z2964 u123 123) u125 125),Z3996⟩,⟨(R u82 Z1010 82),Z2102,Z3496,Z4111⟩⟩,⟨⟨(R u7 Z315 7),Z1274,(R u63 Z2396 63),Z3813⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),Z2736,Z3935⟩,⟨(R Z824 u96 96),Z1893,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4020⟩,⟨Z1064,(R u108 (R u98 Z2157 98) 108),Z3572,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u112 (R u108 Z2254 108) 112),Z3635⟩,⟨(R u65 Z440 65),Z1355,Z2594,Z3864⟩,⟨Z660,Z1751,(R (R Z2805 u114 114) u126 126),Z3959⟩,⟨Z926,(R u7 Z1971 7),Z3319,Z4048⟩⟩,⟨⟨Z158,Z1189,Z2283,Z3722⟩,⟨Z517,(R Z1445 u96 96),Z2655,Z3896⟩,⟨Z731,(R Z1794 u97 97),Z2920,Z3979⟩,⟨Z967,Z2074,Z3445,Z4087⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2339,Z3787⟩,⟨Z551,(R u32 Z1502 32),(R Z2696 u114 114),(R Z3917 u126 126)⟩,⟨(R u32 Z789 32),Z1867,Z2972,Z4006⟩,⟨Z1025,(R Z2112 u97 97),Z3517,Z4116⟩⟩,⟨⟨(R u7 Z319 7),Z1283,(R u63 Z2402 63),Z3826⟩,⟨Z630,(R u32 Z1620 32),(R (R Z2750 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u97 97),(R (R Z3119 u123 123) u128 128),Z4026⟩,⟨Z1074,Z2181,Z3579,Z4145⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1132 7),(R u108 Z2258 108),Z3651⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨Z669,Z1768,Z2878,Z3963⟩,⟨Z938,(R (R (R Z2006 u71 71) u104 104) u111 111),Z3325,Z4054⟩⟩,⟨⟨(R Z193 u66 66),(R u32 Z1197 32),(R Z2302 u61 61),Z3737⟩,⟨Z522,Z1455,Z2665,Z3901⟩,⟨(R Z747 u31 31),(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z982 18),Z2086,Z3462,Z4099⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R u112 Z2357 112),Z3793⟩,⟨Z558,Z1509,Z2710,Z3922⟩,⟨(R u112 Z807 112),Z1875,Z2991,Z4010⟩,⟨Z1039,(R u34 Z2125 34),Z3536,Z4121⟩⟩,⟨⟨Z393,(R u18 Z1293 18),Z2499,Z3832⟩,⟨Z634,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2761,Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),(R Z3200 u61 61),Z4031⟩,⟨(R u18 Z1087 18),(R (R Z2193 u44 44) u59 59),Z3594,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1156,(R u108 Z2265 108),Z3684⟩,⟨Z460,(R u95 Z1379 95),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨Z718,Z1780,(R Z2884 u55 55),Z3969⟩,⟨Z951,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3335,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1205,(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),Z2678,Z3907⟩,⟨Z777,(R u98 Z1829 98),Z2948,Z3989⟩,⟨(R u82 Z1000 82),Z2093,Z3488,Z4106⟩⟩,⟨⟨(R u7 Z308 7),Z1260,(R u112 Z2368 112),Z3805⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1516 32),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨Z814,Z1886,(R (R Z3017 u114 114) u126 126),(R Z4015 u126 126)⟩,⟨Z1048,(R u98 Z2148 98),Z3546,Z4127⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R u82 Z1316 82),Z2525,Z3840⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),Z2769,Z3949⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R u63 Z3265 63),Z4036⟩,⟨(R u82 Z1103 82),(R u108 Z2198 108),Z3614,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
