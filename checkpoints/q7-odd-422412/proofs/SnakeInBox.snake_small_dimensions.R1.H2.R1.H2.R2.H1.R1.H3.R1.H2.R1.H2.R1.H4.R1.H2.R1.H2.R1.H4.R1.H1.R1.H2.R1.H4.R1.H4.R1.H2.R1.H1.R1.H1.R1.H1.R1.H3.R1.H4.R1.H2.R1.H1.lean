import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2567298 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 1089990970954113170) (lf 3359035)) (node (lf 5570224147) (lf 499765) (lf 16980353237) (lf 3252619)) (node (lf 50029859659795) (lf 516155) (lf 130307900137643) (lf 1294366)) (node (lf 10805813393) (lf 129206509461643) (lf 1892567) (lf 10805813393))) (node (node (lf 891803995751907463) (lf 96768768688294) (lf 12617996333166656897094) (lf 3342663)) (node (lf 954862087250813074) (lf 12282388631) (lf 14564335777) (lf 86871082516496)) (node (lf 120407194820755) (lf 1745101) (lf 139104396091565) (lf 119859250413626)) (node (lf 96218610196615) (lf 14832771277) (lf 139104060407996) (lf 96218610196615))) (node (node (lf 11476770955) (lf 97318524526737) (lf 14564384969) (lf 3490139)) (node (lf 118207768879251) (lf 11584834534455803985946) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 132506990739632) (lf 128657222615126)) (node (lf 15637815465) (lf 14027448525) (lf 3350935) (lf 15637815465))) (node (node (lf 5301854219) (lf 63225610002451) (lf 120960977617098) (lf 3178861)) (node (lf 7896026205551489900678) (lf 68723570860085) (lf 1621353597059530792) (lf 126454307012636)) (node (lf 1318945) (lf 15638077641) (lf 16309182643) (lf 131957099724906)) (node (lf 102816082649227) (lf 63228026200147) (lf 3227941) (lf 102816082649227)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 7852499029) (lf 3506491)) (node (lf 10134659219) (lf 16443154611) (lf 16980353181) (lf 3375485)) (node (lf 50031738707987) (lf 4228341815) (lf 129758144315562) (lf 1425454)) (node (lf 160532187676712) (lf 1053962173263995018) (lf 2072701) (lf 160532187676712))) (node (node (lf 92919001325703) (lf 11745444006) (lf 119311441748167) (lf 3457359)) (node (lf 17044108140551) (lf 450601) (lf 14765654176) (lf 113259361976336)) (node (lf 120409073868947) (lf 56630151028807) (lf 1135037413930401964) (lf 1523770)) (node (lf 127005875364007) (lf 15906480269) (lf 1056831) (lf 127005875364007))) (node (node (lf 13624500363) (lf 132503030849681) (lf 14564270233) (lf 3162467)) (node (lf 100615582834823) (lf 103916399583387) (lf 15638257891) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 1035941177416278150) (lf 64329148555315) (lf 138552827412566)) (node (lf 58827831877675) (lf 16174948559) (lf 3547567) (lf 58827831877675))) (node (node (lf 5301985287) (lf 102816619602099) (lf 1810525) (lf 3375473)) (node (lf 5972893719) (lf 4094009373) (lf 128108608430249) (lf 1277980)) (node (lf 2214846489) (lf 15638012041) (lf 1675403390463148084) (lf 1966192)) (node (lf 837765199746654346) (lf 63227757748243) (lf 3162407) (lf 837765199746654346)))) (node (node (node (lf 581639) (lf 15906218125) (lf 14295916693) (lf 3522881)) (node (lf 14161207443) (lf 1098981675319574676) (lf 6376087639) (lf 3383707)) (node (lf 87421711769739) (lf 4228309023) (lf 62129722712141) (lf 119858981978166)) (node (lf 12081004712) (lf 7315497035) (lf 14020102025498824769596) (lf 12081004712))) (node (node (lf 900812294652502150) (lf 62125695688745) (lf 118211661586583) (lf 3408215)) (node (lf 30238650327059) (lf 1405152774043533336) (lf 63229100089443) (lf 128652524994576)) (node (lf 8043618171440365453450) (lf 56630687883271) (lf 62129722695729) (lf 126457662455886)) (node (lf 1384489) (lf 114912858300615) (lf 1056881) (lf 1384489))) (node (node (lf 918828891648401546) (lf 1080961229026328744) (lf 12765570287955625001034) (lf 3506535)) (node (lf 100615985488007) (lf 103366643761306) (lf 15504007367) (lf 1245208)) (node (lf 2080595991) (lf 5973286983) (lf 1666395641519685682) (lf 133055537627226)) (node (lf 10994520702001000833034) (lf 14027432081) (lf 3522845) (lf 10994520702001000833034))) (node (node (lf 97317584773257) (lf 133603213631667) (lf 68725718605853) (lf 3539313)) (node (lf 972861642219094152) (lf 139100906021045) (lf 131957033337000) (lf 102265185058846)) (node (lf 2214797329) (lf 50033081278475) (lf 139104664330421) (lf 2064508)) (node (lf 1417261) (lf 118211795902611) (lf 3457327) (lf 1417261)))) (node (node (node (lf 13355786375) (lf 3288719399) (lf 16443482325) (lf 3227973)) (node (lf 7748434236364146507923) (lf 3691307031) (lf 6376054815) (lf 3506559)) (node (lf 102814874558603) (lf 11806492702015303843872) (lf 132507057873069) (lf 1490998)) (node (lf 56628540203047) (lf 14027432139) (lf 139104127525053) (lf 56628540203047))) (node (node (lf 352267) (lf 7583703085) (lf 1777753) (lf 3211609)) (node (lf 47832447049751) (lf 33539064422427) (lf 16242229475) (lf 138548129792016)) (node (lf 121506840682651) (lf 127007486189767) (lf 13577380161131920359472) (lf 1687630)) (node (lf 335881) (lf 13960339654) (lf 3260675) (lf 335881))) (node (node (lf 3154370577) (lf 63225878454323) (lf 121510733439179) (lf 3391851)) (node (lf 6715326495144419672198) (lf 4094124085) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 87971601793174) (lf 14564270279) (lf 16443662515) (lf 131956831289446)) (node (lf 96218878664843) (lf 132505178546321) (lf 3490079) (lf 96218878664843))) (node (node (lf 936845490254913676) (lf 1089973376486105234) (lf 14832853149) (lf 3506547)) (node (lf 32437673631771) (lf 139100905971869) (lf 1630362445917470794) (lf 126454441230366)) (node (lf 10805829785) (lf 129206509478091) (lf 138554908508340) (lf 10805829785)) (node (lf 4094042157) (lf 133605361344659) (lf 3309875) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 1744981) (lf 3391803)) (node (lf 3422773267) (lf 958517) (lf 14832803997) (lf 3449251)) (node (lf 32437673615371) (lf 516151) (lf 129207851638955) (lf 138549069316126)) (node (lf 10805780625) (lf 129207314768011) (lf 1892535) (lf 10805780625))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 12617996333166656897046) (lf 3244363)) (node (lf 954862087519248530) (lf 12282290327) (lf 14765719760) (lf 95667175669776)) (node (lf 102815008776331) (lf 14228750536) (lf 139104127393965) (lf 126456320278586)) (node (lf 127005338443943) (lf 15906513101) (lf 1139544861982818492) (lf 127005338443943))) (node (node (lf 13624254603) (lf 132503030849709) (lf 14564384921) (lf 3539291)) (node (lf 87421443301511) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 132506990543024) (lf 131955757547606)) (node (lf 1400875) (lf 132505178595533) (lf 3449251) (lf 1400875))) (node (node (lf 5301985291) (lf 63225878437907) (lf 120960977617050) (lf 3244397)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 1621357445551554600) (lf 128653330300956)) (node (lf 18144022470681) (lf 14027399305) (lf 1099011914909499570) (lf 1917034)) (node (lf 129205167055019) (lf 63227623530515) (lf 3260709) (lf 129205167055019)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 14564368595) (lf 3522875)) (node (lf 10403094675) (lf 12685058197) (lf 139103053717661) (lf 3391869)) (node (lf 50031738707979) (lf 4228341807) (lf 129207784521898) (lf 102266795671606)) (node (lf 1417385) (lf 1053962173398212746) (lf 68727329366109) (lf 1417385))) (node (node (lf 110511187370119) (lf 1450033) (lf 14564384979) (lf 3490127)) (node (lf 30238650343447) (lf 450585) (lf 14497218720) (lf 117657408552976)) (node (lf 120409073868939) (lf 56630687948871) (lf 1135039063399170220) (lf 138550948364346)) (node (lf 127005338427527) (lf 1695823) (lf 210015311609918) (lf 127005338427527))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 977398781112287384) (lf 3309923)) (node (lf 118207768879239) (lf 102816351084699) (lf 15638257863) (lf 128653061865496)) (node (lf 1302559) (lf 1035945575462789254) (lf 64329148424243) (lf 126458467762266)) (node (lf 32438747488267) (lf 14027448465) (lf 3383707) (lf 32438747488267))) (node (node (lf 5301985311) (lf 102816485367955) (lf 68725718605909) (lf 3408241)) (node (lf 720660063086346376) (lf 8389107757) (lf 132506789159081) (lf 138548935098396)) (node (lf 2214846481) (lf 1663051) (lf 1675407238955171892) (lf 138554572243056)) (node (lf 1053944579064430763) (lf 63228026183699) (lf 3162411) (lf 1053944579064430763)))) (node (node (node (lf 4765048839) (lf 1433647) (lf 14832836821) (lf 3547567)) (node (lf 12013756563) (lf 1499191) (lf 6376087631) (lf 3408255)) (node (lf 102815008792731) (lf 499761) (lf 13429788193594314162220) (lf 126456051843126)) (node (lf 1368103) (lf 5167996941) (lf 14020102025498287898684) (lf 1368103))) (node (node (lf 900812294652559497) (lf 3288719377) (lf 14430134423) (lf 3424599)) (node (lf 47830836371475) (lf 1531963) (lf 194620672491619) (lf 131951059927056)) (node (lf 8043618172539877081226) (lf 12027664488512367419398) (lf 13577380161132188991568) (lf 128656685744206)) (node (lf 335911) (lf 114363102478534) (lf 3162371) (lf 335911))) (node (node (lf 918828892453707914) (lf 1080961228892078224) (lf 12765570287955625000986) (lf 3309929)) (node (lf 118208171532423) (lf 846779546229620890) (lf 15504007335) (lf 138548666662936)) (node (lf 86441664369572614550798358) (lf 7047028807) (lf 1666395090623021106) (lf 1785946)) (node (lf 10994736874783114616842) (lf 132505178579089) (lf 3359007) (lf 10994736874783114616842))) (node (node (lf 792721505079361672) (lf 133603213598867) (lf 14832853205) (lf 3391859)) (node (lf 972865490711134344) (lf 103916399599773) (lf 1925227) (lf 113260301500446)) (node (lf 88521357631641) (lf 58829979607051) (lf 138554908754132) (lf 88521357631641)) (node (lf 3288703019) (lf 133605361361107) (lf 3522863) (lf 3288703019)))) (node (node (node (lf 11208417415) (lf 3154468903) (lf 14832803989) (lf 3293509)) (node (lf 1220629) (lf 11437260579116744491030) (lf 6375989279) (lf 3539327)) (node (lf 120407060603019) (lf 178126521466952) (lf 139104127639757) (lf 138550679928886)) (node (lf 56628003266567) (lf 14832738507) (lf 139104597410012) (lf 56628003266567))) (node (node (lf 614411) (lf 7583703081) (lf 1549287205720621080) (lf 3391835)) (node (lf 47832446984199) (lf 32439015923739) (lf 16242262243) (lf 85772107743256)) (node (lf 103914386186389) (lf 113812943986823) (lf 132507057660081) (lf 138552290541646)) (node (lf 860201) (lf 13893189830) (lf 3285391) (lf 860201))) (node (node (lf 5301854225) (lf 63225475784723) (lf 121510733439131) (lf 3441003)) (node (lf 7895918115861830975622) (lf 4094124077) (lf 1908841) (lf 113260167282716)) (node (lf 10738720922) (lf 15638012103) (lf 134706483716307) (lf 133056342933606)) (node (lf 129204361732267) (lf 16174948497) (lf 3522847) (lf 129204361732267))) (node (node (lf 936845490254913672) (lf 1482805) (lf 139103053766869) (lf 3277173)) (node (lf 50029859676187) (lf 139100905906333) (lf 1630362445917470762) (lf 128653464518686)) (node (lf 10805829777) (lf 129207314784459) (lf 1990887) (lf 10805829777)) (node (lf 7315267629) (lf 981902380739747986) (lf 3424567) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 5973385299) (lf 3440955)) (node (lf 5570256915) (lf 12685058227) (lf 16980353229) (lf 3187075)) (node (lf 50029859659787) (lf 516143) (lf 129758144512202) (lf 113261375242286)) (node (lf 725166411895472272) (lf 981897982156300426) (lf 1761463) (lf 725166411895472272))) (node (node (lf 92918464454791) (lf 11812593834) (lf 12617996333166656798742) (lf 3342667)) (node (lf 1237015) (lf 100617260679318) (lf 120960776274080) (lf 100065222246416)) (node (lf 120407194820747) (lf 1630279) (lf 1135039063399416012) (lf 128655343566906)) (node (lf 100616656707719) (lf 14027432077) (lf 1139544861982818492) (lf 100616656707719))) (node (node (lf 11476885643) (lf 97318524493969) (lf 119311441666201) (lf 3318163)) (node (lf 100615985504407) (lf 103916399648939) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 1035945575865450695) (lf 132506722107568) (lf 133055269191766)) (node (lf 32438747504683) (lf 14027448521) (lf 3482023) (lf 32438747504683))) (node (node (lf 3154370567) (lf 11289668611578937106450) (lf 120960977551514) (lf 3342701)) (node (lf 1253401) (lf 4094074909) (lf 132506789404873) (lf 131951865233436)) (node (lf 18144022470673) (lf 15638143177) (lf 2007157) (lf 138554169589866)) (node (lf 129204361715851) (lf 63228026216531) (lf 3309861) (lf 129204361715851)))) (node (node (node (lf 188423) (lf 12684992653) (lf 14832804051) (lf 3350935)) (node (lf 10403111059) (lf 16443220149) (lf 139103053652125) (lf 3416479)) (node (lf 85231410240267290920763402) (lf 4228341791) (lf 1941613) (lf 113261912113206)) (node (lf 1482921) (lf 5436448843) (lf 68727329366077) (lf 1482921))) (node (node (lf 110511187435657) (lf 3288719405) (lf 14564384967) (lf 3162451)) (node (lf 47830836387863) (lf 434201) (lf 120960776274080) (lf 119856431841296)) (node (lf 6862900449933387776138) (lf 47834057990151) (lf 1974385) (lf 117661569302606)) (node (lf 1035923583082487942) (lf 5302214727) (lf 8658067569) (lf 1035923583082487942))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 1794139) (lf 3424615)) (node (lf 100615985488019) (lf 103366643826858) (lf 15638257831) (lf 131951596797976)) (node (lf 18144022454295) (lf 1646665) (lf 1666395641519816786) (lf 128657491050586)) (node (lf 58827831894059) (lf 132505178595473) (lf 3490065) (lf 58827831894059))) (node (node (lf 82209907429036952849055752) (lf 133603213615283) (lf 68725718605901) (lf 3457393)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 131957033582792) (lf 95668115193886)) (node (lf 2214830105) (lf 50033081294923) (lf 139104664576213) (lf 1982578)) (node (lf 1053937981860438154) (lf 12470512453668838203410) (lf 3244331) (lf 1053937981860438154)))) (node (node (node (lf 10134560903) (lf 26941189349415) (lf 16443449557) (lf 3178821)) (node (lf 14161240211) (lf 3691405351) (lf 6376087583) (lf 3441023)) (node (lf 120407194837147) (lf 499745) (lf 139104396091627) (lf 128655075131446)) (node (lf 56628003282983) (lf 6241787981) (lf 139104664527069) (lf 56628003282983))) (node (node (lf 1138699) (lf 7583703087) (lf 14430036119) (lf 3473751)) (node (lf 47832446984211) (lf 33539064487979) (lf 194621209395299) (lf 133050571571216)) (node (lf 85837127663781805736280084) (lf 12027736546106405347334) (lf 13577380161132188991536) (lf 131955220676686)) (node (lf 401449) (lf 114363102478534) (lf 3187075) (lf 401449))) (node (node (lf 2080514059) (lf 1466419) (lf 12765570287955624935450) (lf 3342697)) (node (lf 118209782210711) (lf 102816283967642) (lf 127008828350631) (lf 86871887822876)) (node (lf 88521357615255) (lf 7047094345) (lf 16443662563) (lf 138553095848026)) (node (lf 10994736881380184383498) (lf 16174948553) (lf 3408159) (lf 10994736881380184383498))) (node (node (lf 936836693155217544) (lf 837769598330101906) (lf 14832853197) (lf 3424627)) (node (lf 972865490711117960) (lf 139100906021037) (lf 59930564976683) (lf 117658348077086)) (node (lf 88521357631633) (lf 12175256455500821782538) (lf 138554908754100) (lf 88521357631633)) (node (lf 4094009387) (lf 120410819158163) (lf 3211569) (lf 4094009387)))) (node (node (node (lf 13355901063) (lf 11142112670088899674150) (lf 16443416725) (lf 3342661)) (node (lf 86321931657363) (lf 100617327796375) (lf 14832836817) (lf 83572547584016)) (node (lf 120409073885339) (lf 1679561) (lf 139104127639725) (lf 113262180548666)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 139104597409980) (lf 10847144912192706764806))) (node (node (lf 2885902347) (lf 7583703057) (lf 14564384981) (lf 3440987)) (node (lf 87421443301523) (lf 11584834534455804051498) (lf 1892455) (lf 86871619387416)) (node (lf 121506572181645) (lf 127007083520135) (lf 132506789224625) (lf 119861129461846)) (node (lf 11879653543) (lf 1712209) (lf 3293443) (lf 11879653543))) (node (node (lf 5301985297) (lf 32439284424723) (lf 121510733373595) (lf 3457387)) (node (lf 7896026205551489900690) (lf 4094124061) (lf 62129454243913) (lf 117658213859356)) (node (lf 10738720918) (lf 13490512009) (lf 134706483585203) (lf 1884262)) (node (lf 102815948431499) (lf 8855378520966094717072) (lf 3178789) (lf 102815948431499))) (node (node (lf 1204243) (lf 434227) (lf 139103053766861) (lf 3309941)) (node (lf 50031738724379) (lf 851282596235411612) (lf 1630362445917274154) (lf 131951999451166)) (node (lf 88521223381137) (lf 129207314800843) (lf 1990871) (lf 88521223381137)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3522871) (lf 7315365933))))) (node (node (node (node (lf 1204363) (lf 12685025453) (lf 7852433491) (lf 3473723)) (node (lf 5570453523) (lf 12148170901) (lf 14832738461) (lf 3219847)) (node (lf 50031738740763) (lf 516127) (lf 129758144512170) (lf 131953073193006)) (node (lf 368681) (lf 1053955576194228362) (lf 133056343752886) (lf 368681))) (node (node (lf 110510650499207) (lf 11812593830) (lf 12617996332616565440534) (lf 3440975)) (node (lf 17044108140563) (lf 450613) (lf 14765719712) (lf 102264245534736)) (node (lf 120409073901723) (lf 47834058006599) (lf 1080994218401956012) (lf 131953878499386)) (node (lf 100617059360903) (lf 15906611405) (lf 1056863) (lf 100617059360903))) (node (node (lf 13624369291) (lf 132503030849705) (lf 14564368537) (lf 3514795)) (node (lf 118208171548823) (lf 103916399648923) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 1990771) (lf 1753174)) (node (lf 58827026571307) (lf 132505178595529) (lf 3514795) (lf 58827026571307))) (node (node (lf 5301854215) (lf 11289920815357093109778) (lf 120410617757850) (lf 3285391)) (node (lf 1677910037) (lf 8389107765) (lf 132506789404841) (lf 133051376877596)) (node (lf 2214846493) (lf 14564270217) (lf 68727329415253) (lf 133057014022256)) (node (lf 129205167022219) (lf 50033618214931) (lf 3326245) (lf 129205167022219)))) (node (node (node (lf 319495) (lf 15906349229) (lf 16443416787) (lf 3375425)) (node (lf 12013723795) (lf 16443154581) (lf 9298154428528259072156) (lf 3359103)) (node (lf 87421711769747) (lf 4228309039) (lf 68727060930667) (lf 117659958689846)) (node (lf 1482925) (lf 6241755211) (lf 14020102025498824900668) (lf 1482925))) (node (node (lf 900812294115631238) (lf 3288719401) (lf 14430134471) (lf 3342675)) (node (lf 47832447000599) (lf 335897) (lf 1859683) (lf 126453501706256)) (node (lf 8043492070650799079562) (lf 56630151012359) (lf 62129722695761) (lf 119860592590926)) (node (lf 1035927981128999046) (lf 12322848423588720623686) (lf 1056893) (lf 1035927981128999046))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 50033349713947) (lf 3457383)) (node (lf 118208171532435) (lf 103366643826842) (lf 128108608413863) (lf 133051108442136)) (node (lf 2214846487) (lf 5436416071) (lf 1666395641519816754) (lf 131956025983066)) (node (lf 58827026554891) (lf 16174948557) (lf 3244315) (lf 58827026554891))) (node (node (lf 114908697043081) (lf 102816619585683) (lf 51133398229021) (lf 3482023)) (node (lf 972865490711134356) (lf 103916399665309) (lf 128108541313192) (lf 100066161770526)) (node (lf 2214830097) (lf 58829979639883) (lf 134706483601589) (lf 138554706460786)) (node (lf 1053944578930204810) (lf 120410953392339) (lf 3309867) (lf 1053944578930204810)))) (node (node (node (lf 11208302727) (lf 3288719403) (lf 14564368533) (lf 3195205)) (node (lf 14161436819) (lf 3691405335) (lf 6376054863) (lf 3473791)) (node (lf 102814874558611) (lf 401441) (lf 132507057873101) (lf 131953610063926)) (node (lf 30239724199943) (lf 7315628109) (lf 139104664395965) (lf 30239724199943))) (node (node (lf 221195) (lf 3288702993) (lf 972895731106496662) (lf 3490135)) (node (lf 30238650327047) (lf 33539064487963) (lf 15705358563) (lf 1179664)) (node (lf 103914654638235) (lf 118211393167559) (lf 13577380161132188794928) (lf 133054732320846)) (node (lf 7046832169) (lf 13960339658) (lf 3227907) (lf 7046832169))) (node (node (lf 2080514055) (lf 32439284441139) (lf 12765570287405265141786) (lf 3359083)) (node (lf 118209782145159) (lf 1548349) (lf 15503777959) (lf 100066027552796)) (node (lf 87971601793174) (lf 14027399367) (lf 16443662547) (lf 128658296356966)) (node (lf 102816082665643) (lf 14027399313) (lf 3440927) (lf 102816082665643))) (node (node (lf 936845489248239752) (lf 1089971177462849682) (lf 16980353243) (lf 3473779)) (node (lf 1269787) (lf 139100906021021) (lf 58830516477995) (lf 119857371365406)) (node (lf 10805829789) (lf 120410416455883) (lf 134706416484532) (lf 10805829789)) (node (lf 7315234859) (lf 120410953375891) (lf 3277107) (lf 7315234859)))) (node (node (node (lf 13356032135) (lf 97318524510375) (lf 1761367) (lf 3293511)) (node (lf 117108525703317) (lf 12282388647) (lf 14832771233) (lf 85771570872336)) (node (lf 102815008776339) (lf 1745097) (lf 139104396091597) (lf 117660227125306)) (node (lf 100617059377319) (lf 13758980237) (lf 139104597278908) (lf 100617059377319))) (node (node (lf 10403029131) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3473755)) (node (lf 100615582834835) (lf 11584834534455804051482) (lf 56631493189671) (lf 100065759117336)) (node (lf 121508719730837) (lf 127008023109831) (lf 132506990739664) (lf 126458199326806)) (node (lf 15637749927) (lf 62127843434513) (lf 3326211) (lf 15637749927))) (node (node (lf 3154370571) (lf 63225878470707) (lf 120410684874907) (lf 3506539)) (node (lf 7896026202252887867526) (lf 8389107771) (lf 62129454243881) (lf 119857237147676)) (node (lf 10671571094) (lf 14564335817) (lf 16309313715) (lf 138553901154406)) (node (lf 129205167038635) (lf 1728595) (lf 3195173) (lf 129205167038635))) (node (node (lf 3422740499) (lf 4094074931) (lf 139103053766813) (lf 3342709)) (node (lf 32437673615379) (lf 1135011022027194524) (lf 1630361895557480490) (lf 133051511095326)) (node (lf 10805813401) (lf 120410416439435) (lf 1990839) (lf 10805813401)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3211577) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dce11e82350d45 0xeda3bac35f0645 0xd5c1db4777877a 0x1a442e947798776) (w 0x1dee348860e8ba7 0x1df6183810702a5 0xee2308c5c90c21 0x1114191477f86c2)) (q (w 0x172c34785aa888b 0x180634886008b97 0x62430d86450bc9 0x171432747818636) (w 0x11823c1c4c70c9f 0xe643ba478586fa 0xee23c3c3b90eeb 0x1a4433447898732))) (q (q (w 0x17242ed478b8d1e 0x173632385cc8f1b 0x8723c7c1e30451 0x1a642d547918332) (w 0x16ac2e4869a8f27 0xb7437445db8bb6 0x1e5e19283b88f2b 0x1e660ae808d02b5)) (q (w 0x1c2a3cdc0c302b9 0xeea3cec3010606 0xdfc1dd47878f0e 0x1e8613980088f3f) (w 0x57a3d1c17b02b9 0x90c11247a581aa 0x1ea6300860e8f4f 0x1dd23d5c5150a7d)))) (q (q (q (w 0x118c25384a90816 0x145428247ad88ca 0x1ec622484aa8f5f 0xb3a3d9c3c90955) (w 0x31c0ae47b585ee 0x1ee618083188f6f 0x12aa314c66f0c51 0x191c31547bb87aa)) (q (w 0x170e2e185fa8c57 0x17542fdc68d0c05 0x45c08c80088bab 0x43c08880088c07) (w 0x1efe1e283228f7b 0x129c25584850902 0x1f0e23a87be8f83 0x12a234ac6950b55))) (q (q (w 0x111c19184850782 0xc8a3e2c7c10892 0x11123e3c4850902 0x125c39e443f887e) (w 0x17142f844458926 0x1f261e083228be3 0xc6c31c86870c2d 0x18ce34186328c2f)) (q (w 0x1f2e21286398bae 0x189a2f9c5c90be5 0x76411246278c66 0x1f3623e832283b3) (w 0x1762345c68d0d15 0x1a1c2ef45c78b8e 0x56a2ecc1890bfe 0x16ec2fb45ff8246))))) (q (q (q (q (w 0x179a2ddc5e304ce 0x11922e0c1890b82 0x2f40ac45e786fe 0x223e8c11f0f9f) (w 0x1f5609187d3823e 0x14223ebc12302bd 0x3540ae47d983c6 0x1f7609081588fb7)) (q (w 0x89a3efc1210011 0x1a3431d47e18352 0xee23f1c6310c77 0x1f9e3e387e5866e) (w 0xa2c20d813f0145 0x4fe1bf84608147 0x1d2a3f4c1a90451 0x1baa3adc75b07ca))) (q (q (w 0x1a3a3f5c2df05ba 0x1a3e2d583190ef6 0xb74370477b85da 0x12543a947ed8e46) (w 0x126c39c47ef8e02 0x12643a347f18e02 0x176415847f38e02 0x176625886fa8563)) (q (w 0x78411247f58dfe 0x15041b084ee8fef 0x191c34c47f98a86 0xd7c1b285448d33) (w 0x17162e2866c8ff7 0xee232bc6910cad 0x734160466d8686 0xec429f469185c6)))) (q (q (q (w 0x19d634186748ffb 0x75c11246058c0a 0xb5410081ec8fff 0x1a142d94801859e) (w 0x62400085dd1007 0x201e0e381cf100b 0x1d1a339c68d0ce5 0x202e3ae88098b02)) (q (w 0x20363b6857d0e8d 0x2407c2550549 0xd2a2d9c5b50b66 0x1a2c33545b586ae) (w 0x1a2e00e83b88cd7 0x16d61dd85b5076d 0x1362408c1ff03dd 0x204411347fd8ffa))) (q (q (w 0xaac36848118452 0x20563d482c09027 0x205e39481cd0e11 0xeea40cc12708c5) (w 0xf1c191481b86ee 0x17262e4860a903b 0x57a305c0a502bd 0x664263481f819a)) (q (w 0x114023850a9043 0x20961be83ba9047 0x892413c5150a0d 0xb5c2cf482983c6) (w 0x20b628a859a9057 0x20be2bf85830971 0x11843e6c47b0f99 0x20ce20a85769063)))))) (q (q (q (q (q (w 0x20d621f80c1086d 0x118a41bc5650b3d 0x1f3409f48398252 0xdfc1dd842f066e) (w 0x1976337865c9077 0xa342cd46078c0e 0x82c112466f8b42 0x81c112483d840a)) (q (w 0x892420c201107f 0x1141144843837a 0xafa423c811108b 0x181c160484984be) (w 0x1962303c1cd09fa 0x103c1fe46598d1a 0x212e1e383b88d1b 0x2032426c53b0a4d))) (q (q (w 0xaf2405c80b0962 0x139429f484f8b92 0x214e20c85a090a3 0x1d4a316c6850c59) (w 0x11cc3e147df8fbe 0x21561e484a28f87 0x8cc359485788ee 0x84c11a88598e0e)) (q (w 0x1dce3b9885890b7 0xee242cc50f0b25 0x143c29b485d8672 0x1936341864c90bf) (w 0xc8a341c33f0775 0x104c191486188ea 0x2196022822490c7 0x94a433c12102bd)))) (q (q (q (w 0x8ac4144869831e 0x150c0e084ee90d7 0x1054191486d8a7e 0x10f4220832290df) (w 0x21ce10382fc90e3 0xc8a43ac1770951 0x11cc430487786b2 0x21ee02383b690f3)) (q (w 0x13f243ec1e50451 0xd641dc487f8cba 0x1f261e287c89103 0x1852441c6690a6d) (w 0x185618d80011006 0x200e12b825d1009 0x15e62cb828d0af1 0x165e39c84930ea5))) (q (q (w 0x56a442c3d50645 0xe842534887824a 0xc74190844b0956 0x1cbc248872c9113) (w 0x9c416a4445888a 0x12a41af84a69117 0x223e20a859a911b 0x1d02448c40b08c1)) (q (w 0x1aa2449c733092e 0x1cd244ac6ab092e 0x56a44bc743092e 0x5e43e8489982f6) (w 0x226e23b859e8fa3 0x62244ec0590d49 0xe6c23145bb8b76 0x2b40a9489f88ce))))) (q (q (q (q (w 0x135425c48a18932 0x228e31d869289ab 0x12e2452c5ab08a2 0x1852453c57d0b02) (w 0x166a1b6c36d06e2 0x11c1c34371841e 0x15da454c46308c2 0xf72455c2890aba)) (q (w 0xc7c25184a70302 0xe9c29448ad8642 0x13fc15d8552915f 0x22c628784f88577) (w 0x22ce22484470645 0x1152442c3cf1109 0x22ba45ac36f01f6 0x22de2a2853f0416))) (q (q (w 0x22e6144828d0599 0xc3618680f902a5 0x19e2421c8430451 0x19e6320854d0c8e) (w 0x54a45dc51b0a09 0xb5c16848bd8bb6 0x1f2e3e58152917f 0x10942d586990c6d)) (q (w 0x176e2ed877c8d33 0xc6a349c6930b55 0xc4434c461d8c3a 0xf241db46998172) (w 0x18de32386369183 0x1a6a461c1830955 0x16ac16188c58b92 0x23260b0815a918f)))) (q (q (q (w 0xee22fec6130bf9 0xef41d948cb8792 0xb8c15f48cd864a 0x23460bc879a919f) (w 0x54a469c5fd0535 0x1e2c2d548d58172 0x186630c831a8f17 0xc8c3e48379076d)) (q (w 0x23660b084aa91af 0x236e1bd847508c1 0x16aa18dc61b0635 0x191c320461b8d2e) (w 0x191e09584668c83 0x166a34bc8c50b55 0x1241c248c588f6 0x57246ec5070a0a))) (q (q (w 0x1a5c15f48df818a 0x238623987848d2f 0x15b4471c4810b35 0x16ac451845291cb) (w 0x12a420984aa9147 0x23a626d854091cf 0xeba475c7c70b35 0x8040f448ed8656)) (q (w 0x10642bc48ef858a 0x1df624a877c8af3 0x22b2188c31111a9 0x16bc3bd48ad8906) (w 0x16f62de80008ef7 0x22dfc5bf0001 0x16e400045b78b6e 0x16e62ee81888003))))))) (q (q (q (q (q (q (w 0x6222eec5df0311 0x178c0c445df8bc2 0x6262f281888bc3 0x17422d5c69b0b55) (w 0x1a1432445d18c26 0x179634285e88bc7 0x17722f4c6850bd5 0x1a042db45dd8d0e)) (q (w 0x177e34085de8b6f 0x22f5c6810c31 0x199c2f040018cce 0x184e322861e8bc3) (w 0xc6a2dec6450b79 0x18342df431b8c8a 0x183620788aa8b7f 0xc4230cc3a31099))) (q (q (w 0xc2c34843118932 0x187e24c86988617 0x18cc22b8151084d 0x191634986950c76) (w 0x1512324c36f11d9 0x14a4105818b09de 0x1a0607e88ce8ccf 0x1c12342c36f1149)) (q (w 0x1a1e37686a300b6 0x14da348c04503d9 0x16f42fc46998f16 0x1a8e1bb83b68d37) (w 0x21b2376c0fb0621 0x82c29447058a3e 0x149a3c5c53f0a8a 0x22962cf884d841e)))) (q (q (q (w 0xbac2e048ab91c6 0x2356088815a919f 0x23b606880cd0011 0x28245ac4711169) (w 0x50c0a380890516 0x604254408982b2 0x23ce24383d111e3 0x18ba47ac0d302b9)) (q (w 0x1409848f78b7e 0x23ee0e4878091f3 0x93a34cc50f0d31 0x150c2d084e7040e) (w 0x118247ec51f0a7e 0xfac1b648ff8732 0x1144320865086db 0xfae1b7832b0982))) (q (q (w 0x2406001834b0771 0x152c22949038712 0x167a340c5910d02 0x8142954905881e) (w 0x2426282850b120f 0x2372485c0a502b9 0x197431a490d8a2a 0xcac258842109f2)) (q (w 0x572487c3e506de 0xbc078491181a2 0x1ede0bc87b69227 0x1192452c8a50b35) (w 0x242248ac36b01ee 0xb7c347490986fa 0x11c407e8680922f 0x3ec23884528d03))))) (q (q (q (q (w 0x246e14685a09233 0x1142146c28d0aed 0xa342d046798cf2 0xe6c282428d8b36) (w 0x122c2468322923b 0x199248fc5a1091b 0x104c44749218b82 0x14fa491c28d111f)) (q (w 0x1502492c35b06ae 0x622493c54306c2 0xe741c3492985d6 0x24b614b82649257) (w 0x24be28b837b0a09 0x13e21cfc39f00e9 0x19521c7c397071e 0xbd40f649318b82))) (q (q (w 0x1574167493385aa 0x1554283455d8b3e 0x24de1428276926b 0x24ee16a893985a2) (w 0x24f61af83650f55 0xb4249fc3650a7d 0x2541fe49418232 0xdec46d894388ca)) (q (w 0x12a24a2c32108ea 0xcac2104947910a 0x251c21e84a69293 0xc74272878a9297) (w 0x253e1c38464929b 0x22a41fe8007012a 0x237427284b892a3 0x241a4a9c5150f56)))) (q (q (q (w 0x241e282850b074e 0x17b62ef85ed03a5 0x25561f480b3084d 0x11824abc5170a09) (w 0xb7c3dc49439286 0x22ee1bd88ba92b3 0x256e28e82f50b41 0xb34168809304ed)) (q (w 0x16e42f481d092bb 0x1a5433a854c83a3 0x131626d84c492bf 0x1eaa4b0c16102b9) (w 0xf841b64963910a 0xf861f2894886db 0x25261d3839d08c1 0x16724b2c3a10645))) (q (q (w 0xb8c34049678a42 0x241c19089428d03 0xdf41db49699212 0x25b61bb894292d7) (w 0x17d24b7c20503d1 0xeea11fc23f0bba 0x103c3c245dd86d6 0xdf44b445f58832)) (q (w 0x25c619c83b292d3 0x17024abc37912ad 0xee24b9c2390476 0xc9426049758996) (w 0xc6c33e856892ef 0x25e61cd88628637 0x20724bdc39d0a7d 0x223c191481d8786)))))) (q (q (q (q (q (w 0x25fe28a893d12fb 0x56a4c0c3590f0d 0x2e43be4983808e 0x199e1ce8666930b) (w 0x21b24bdc97b0f15 0xd6c3c546678cce 0xf341dc49878772 0x9962fb82649313)) (q (w 0xeea2fbc2550aa5 0xfd4231498b8686 0xc8428f828c931b 0x26461d18322931f) (w 0x167c2cd83a31099 0x264e1908526909b 0x108a4cac33b0771 0xf94210499787ca))) (q (q (w 0x266e3d082ce9333 0x109a4cec0cd02b1 0xed24cfc4510fc6 0xb02214c4610852) (w 0x25c1fe49a18b92 0x269607e84529347 0xb524d3c1e105a1 0x70c11249a983c6)) (q (w 0x26b60f382d49357 0x16424d7c06b0e19 0x16e22c8c2e70506 0x25624d8c22d045e) (w 0x16f240ac2df102a 0xc8a4d9c101020a 0x6224dac4870906 0xb524dbc22d045e)))) (q (q (q (w 0x16824dcc2d1050a 0x16c38649bb8902 0x26fe1248224937b 0x89a4e0c1e305a1) (w 0xfea4e1c4cd0a7a 0x6bc11449c58816 0xa142cf49c79086 0x272e00f82289393)) (q (w 0x218226ac54709a9 0x25423048618826 0xe241db49cd88ca 0x27461248226939f) (w 0x44c4e9c17702b5 0xeec1cc838893ab 0x5e40ae49d78772 0x115c3f1842093b3))) (q (q (w 0x141c1ce83848fc7 0x157423149db8a16 0x157623f811d05ee 0xb3a4eec3cb0951) (w 0xe6c43b49df84e6 0x6ba43bc3b70772 0x82c2d049e189ae 0x6fc0d749e3840e)) (q (w 0x279e0d1822293cb 0x27a616880930599 0x1424f5c2070a85 0x5160a18145041a) (w 0xeca106c7cd08c5 0xa2413b43b3878e 0x177e2ef862293db 0x188e0c582430ff1))))) (q (q (q (q (w 0x27be103828505fd 0x25924f8c08f0011 0x25962338465081a 0x271c0d7818b03dd) (w 0x6be4e380451022 0x20123eec0cf0fb9 0x78449d49f383ea 0x27de0d3881093eb)) (q (w 0x1ee616e816f0f71 0x25be285896f0a09 0x224fcc0cf02b1 0xd5c4b240cf819e) (w 0x154a4b2c3bb076e 0x65440249fb87be 0x18142a841958336 0xdac28685088337))) (q (q (w 0x17a62f485b88c0b 0x8724fec6730aa1 0x83c29549ff8be6 0x24ce49982ce9403) (w 0x280e1fe840d08c9 0x1c06f46478c8e 0x1ddc29b4a058006 0x212e19d884a940f)) (q (w 0x8324c3c3c7130d 0x11ee18f847b120a 0xaf2062c0c502bd 0x95e184825705c2) (w 0x129c25584830f91 0x2f4061800885c3 0x148e29185a08613 0x1f1a482c4910ea5)))) (q (q (q (w 0x104c43b4a099102 0xc1c085b490ef 0x28361ad834a9417 0x8a2507c3590695) (w 0xb2c1524a1189ae 0x12c42a74a138452 0x141c1ce850a942b 0x17403586a0942f)) (q (w 0x1bcc02c86a89433 0xd140104a199432 0x287605c84229437 0x123a28cc5190a0d) (w 0x4e625184ab0272 0x285c2838a0105a1 0x213e42785aa9403 0x16f42f74a1f85be))) (q (q (w 0x1f3e09087ce9443 0xb42511c2c90449 0x10341ff4a258246 0x10642bb445b88b6) (w 0x28a62d08a278b3a 0x15042a283a30a51 0x28b642082d09457 0xbd428e8a2712b5)) (q (w 0x257617a895c8a3b 0x15da513c40d07f5 0x76c408485390a6 0x14843114a2f8452) (w 0x28b60eb8a2c8c47 0x15122bac8530ae9 0x14542a04853910a 0x27e608789f89463)))))))) (q (q (q (q (q (q (q (w 0x227e233889f070d 0x1c4a519c32b0e19 0xe9c2934a358962 0x28e60d08226946f) (w 0x56a51dc1ab0451 0x78c4ed4a3d8faa 0x28fe00d815c93b7 0x142a520c3030e31)) (q (w 0x6c3c74a4383c6 0xc7418f848e948b 0x12da523c88d091f 0x27a42b181e30af6) (w 0x1bea524c9df012a 0x28dc2cf4a4b8a1e 0x6ac1134a378b3a 0x9140d08220949b))) (q (q (w 0xf441eb83228343 0x294600d8226949f 0x294e12382430321 0x24b613e807f1259) (w 0x253618f88851299 0x246e28a891b1059 0x128a52ac7c70b41 0x14542ce4a57910a)) (q (w 0x296e1b7845494b3 0x13ea52ec11d08c5 0xf2c1db4a5f839a 0x12c43c1861a94c3) (w 0x298e1b084f08f07 0xf72532c20f0ff1 0x22533c31f0642 0x149c2d24a69824a)))) (q (q (q (w 0x8922d2c3210902 0x22cc3dd4a6b83ca 0xf6c50c4a6d863a 0x6fc1134a6f8792) (w 0xc744c341bf8382 0xc741c48778930f 0x29ce3ea815e94e3 0x12aa3d6c4790f59)) (q (w 0x26f43524a7590e2 0x29de2b88322937b 0x1862430c44110c1 0x25422d46198416) (w 0x278600f89e088b7 0x2562462c56d1189 0x16b442f49598b5e 0x21662d6885890bf))) (q (q (w 0x265a50ec4991439 0x124c32449978922 0x246624a89188c93 0xf8245ac4931169) (w 0x12644aa43e18926 0xd7e1af88808933 0x205228ec18f0a39 0x12443f148158602)) (q (w 0x2556248899e8fc7 0x245a2c8c5af0b21 0xc0450f49178602 0xfae24b83ea933f) (w 0x38224dc49b0c89 0x266206ec0dd000a 0x9cc52440e18922 0x19162d7881484e7))))) (q (q (q (q (w 0x1a1240ac00713e9 0xc744a946858926 0x245e2d7891692a7 0x243a4ccc5af133d) (w 0x814293490f892e 0x11c22e8388933f 0xc002812c93eb 0x287e1be8a60825b)) (q (w 0x23e2524c4b10985 0xdf44b248f98006 0x1e06288878094f3 0x279600f84cf13c9) (w 0x1404024820503dd 0x29f618e852894f7 0x1d7a53fc193044d 0x13ba540c73b0656))) (q (q (w 0x43c4ce4a7d94fa 0x275c538834a9507 0x2a1e02485b4950b 0x7a2544c9790951) (w 0x7a628385050092 0x128a498c93109c1 0xdf43bc4a8b86b2 0x141c50b852a951b)) (q (w 0x69c06882a4951f 0x2a4e06688669523 0xd2254ac36f09fd 0x75c3d34a97863e) (w 0x2a66046812e8f4f 0xb3a1d4c3a900a5 0x28643434a9b811a 0x14842ba89668d0f)))) (q (q (q (w 0x2a7623b85a092cf 0x141a243c48710e1 0x9a40c84a9f83c6 0x1ba423887529543) (w 0x1b9c23887509547 0x7460fa81d08dcf 0x27a41688047025d 0x2a9e0568996954b)) (q (w 0x1c52554c4a1076d 0x1f66286850f0fb2 0x19ae42c866b10bd 0x128a555c2710599) (w 0x264c2bb4aad8896 0x2a924c9ca371452 0x9bc1664aaf88ba 0x2ace339854e9563))) (q (q (w 0x2ad64c9820b1451 0x2ade547820b0a0d 0x28aa55cc19f044d 0x1241db4a7d94fa) (w 0x2af61e485449577 0xb3a55fc32b0de5 0x11641da4ac185e2 0xdc61b8859e876b)) (q (w 0x3dc1ef819b0585 0x66e180846508c2 0x1c32161c1d713d1 0x1b7a561c7310332) (w 0xc2da4ac581f2 0x181e1808606958f 0x2b12564c4b10e95 0x2ac3624ac5820e)))))) (q (q (q (q (q (w 0x73438a46c58172 0x3ec36c4acb8e16 0x1bc4056871e959b 0x2b4387471f8d82) (w 0x1bea35fc6c50d7e 0x16aa362c6b100b2 0x6643ae470f93fe 0x16437f49ff8e32)) (q (w 0x1643804acf8d6a 0xf342a24ad18d6e 0xc042d6861a95a7 0x87401c89f295ab) (w 0x1a5e180869693e7 0x1e3a56bc1e31085 0x8d418c4ad9834e 0x2b76061815e95b7))) (q (q (w 0x89256fc25d0535 0x10542b94ab7956e 0x2b8618387008ae7 0x1da2571c0bd02b9) (w 0x5a437c4ae58b62 0x10542254ae78d92 0x1ec60bc87b095d3 0x2bae35580590de9)) (q (w 0x752467c2e7119d 0x672576c21d0072 0x16e42f2821d001e 0x67632e84fa801f) (w 0x13fa2f2c37d1399 0x180432b82c1122a 0x24561bf83b68c03 0x16ca539c1a714e5)))) (q (q (q (w 0xdf44604aef8206 0x2bce18085ca95e3 0xee24d0c9a10b55 0xde42844af5924a) (w 0xdec2844af78a2e 0xf2c2554af98a2e 0x2bf64c0832295f7 0x12ac2538483149d)) (q (w 0x2c0647988b315ff 0x12aa0abc16102ad 0x2c161e48b0382f2 0xc583c01f13ad) (w 0x1152584c229138e 0x89a27ac59309ea 0xf043514b0b8346 0xc8423a896c961b))) (q (q (w 0x2c3e1d1896a92db 0x22ca05bc0b70b65 0x139c5184b118782 0x2c5649387cc9627) (w 0x112a58bc7c90945 0xc0434749819302 0x101e203856a9633 0x57258dca4f0959)) (q (w 0x105c0a44b1d82ee 0x2c6616e8b188293 0x293a424c3011091 0x2c7e25384a9088e) (w 0x245a590c25f0d2d 0xc942624b23846a 0x131c1a984e2898b 0xe9c19144e38986))))) (q (q (q (q (w 0x2bba592c5430ff6 0x2c9e2dc8aef81fe 0xeda05bc0b1016d 0x7344274a899512) (w 0x101c2a9484f8602 0x19fc25984078a9e 0x2ca62dc85c10bc6 0x2cae032805f0b79)) (q (w 0x167a596c1c50439 0xd542704b2f8ada 0x7e40fe85370a6a 0x2cc628a854289c3) (w 0x5ec599c3db0951 0x23c61ed88f0966b 0x1bd259bc4890b41 0x104c5924b398d7e))) (q (q (w 0x2cee3e384a6964b 0x259259ec16111bd 0x154a59fc50b008a 0xf644284b418962) (w 0x248649085129687 0x15125a2c3910a25 0x247a1ecc4e507b2 0x196427f491f9686)) (q (w 0x1f825a1c4b10d26 0x2cac4db47e18456 0x2d262758322968f 0x99a58fc183163d) (w 0x7844a042678d36 0x25062738ad28d37 0xbfa5a5c2410ffd 0x2d3616782d50402)))) (q (q (q (w 0x8645a7c2270e11 0x99a5a8c22b0326 0x90411242678106 0x2d5617686da96a7) (w 0x1aca5abc2a70b71 0xb141124b5980b2 0x2d7602c869e96b7 0x10ea5afc3e51231)) (q (w 0x1ac39c443b8c2e 0x26be4d786ee8c2f 0x1af25b0c8130e31 0x2d8e20f86bf015e) (w 0x1a3a55cc2451571 0x147c2d04b65846a 0x642246c48d0646 0x1d8a125c24b049a))) (q (q (w 0x15425b3c7690a2a 0x1e0a41bc469106e 0x1ada5b4c1990656 0x2db618c8b6b8466) (w 0x24ae02485011255 0x1dae37282ed0ed5 0x1a9a5b7c0590d59 0x85c4d04b7180b2)) (q (w 0x2dce08382df122e 0x1cf639e80b90e21 0xcd25bac1010c29 0x14097433586a2) (w 0x2a8456043518006 0x205c3b14b778322 0xc6e1aa831a902f 0x2dca4a0c24d1281))))))) (q (q (q (q (q (q (w 0x2d925b9c3070b5e 0x173c0864b658b62 0x143c39a410d8b6e 0xf942a945b78e66) (w 0x83c51545cf84be 0x42c2de4b798a82 0x53422941098212 0x115a085c3e5132e)) (q (w 0x642082c10506e6 0x29220a6c1c103fe 0x1ac37c43738332 0x1ca40e6876296f7) (w 0x1ae402d870296fb 0x16de2db873a96ff 0x5040a3841b0141 0x50628a81e88143))) (q (q (w 0x2974167847b1345 0x1d520a3c11d08fe 0x1d1a0f4c72b020e 0x79c28549a38b0a) (w 0x1e1e19f87869703 0x28aa5c1c28904f1 0x7c0d64b8589ce 0x2e1e1be896e835b)) (q (w 0x2e2639c805b0d6d 0x2e2e186877d0dbd 0xc841bd89071285 0x241e02385b486f7) (w 0xc25c6c1211339 0x1ce039807906c6 0x1e635b805d0e71 0xea24fac39b13e9)))) (q (q (q (w 0xa4c5b142118422 0xafe18082be8753 0xaf2160c3010581 0x125408242bd8602) (w 0x12560ba88d4820b 0x22aa047c08f1535 0x63c4b348ab8902 0x2a6e08f881e92cf)) (q (w 0x231a0bec17d1601 0x61c27048c78602 0x138618089a0830f 0x51a4d0c49716d1) (w 0x2abc168414785ee 0x1a061808680955f 0x296a085c4910215 0x15b445544918926))) (q (q (w 0x15b62d686988927 0xdea34cc30f1341 0xc04300437b925e 0x22ae476815e8c03) (w 0xff42068321129d 0x64c152492f913e 0x26860ff81ec929f 0x2dc252dcabf0df1)) (q (w 0x17d45334abf81f2 0x226c41985770946 0x2b4186457788ee 0x2c0602c86f894cf) (w 0x2d8e25588e70895 0x129a5b4c88907ba 0x1b920a4c4830292 0x250a241c6fd02c6))))) (q (q (q (q (w 0x12aa3bac4a90eea 0x11cc23a8a4f1166 0x111c4a34b71963e 0x2d8a5c8c4a7171f) (w 0xcac3a54b939102 0x12aa5cac425132e 0x83c5474b939726 0x2e5e23b84a8951f)) (q (w 0x9925ccc26f0011 0x29f43fc40018002 0x1b32532ca6504cb 0x188419944838906) (w 0x188607c82be8667 0x8345624a7d85c6 0x8d410e4ac581ee 0x2ade0f18ab69737))) (q (q (w 0x2dda4cec1751339 0x2dda5cec2d105ea 0xb3a0eecb9d03ba 0xdf42da4b779732) (w 0x11fe23f86e8973b 0x225cfc1230011 0xf945a04ba1892a 0x2e8e38283229683)) (q (w 0x504413820112cd 0xc841e18ba28283 0x91c0cf82228787 0x269e4d38b76974b) (w 0x199a58ac5991629 0xa244e44b77863e 0x272640e83b88513 0x2e9e1ac835d01e1)))) (q (q (q (w 0x245254ac4b11529 0x5dc0984915879a 0x2eae0bd89109753 0xb025d6c0d102bd) (w 0x1ce23d4c7b90f52 0x183a5d7c747092e 0xb743dc84b10c02 0x169c35b86e90eda)) (q (w 0x734322877108ee 0x7343d446018e52 0x1c8c35786e10fda 0x1d8c38485a70c02) (w 0xa1415245a78ee6 0x223c44d820f05fa 0x7c225841516ee 0xf244fa83b90946))) (q (q (w 0x2e1c2d3884b1182 0x5844ec8bab0006 0x49c07b815d02ee 0x160c41780d102be) (w 0x15da2d3cbaf0afe 0x25a4129818d05fa 0x28bc408837d1182 0x15fc2d381a7044e)) (q (w 0x57c0bb8127105e 0x3445d58baf02ba 0x102c1fe45778006 0x15de2bb87f28b4f) (w 0x142c48482c91135 0xd0c412460186fa 0x1b0e0b486c28c8b 0x1d1a2bbc5850aed)))))) (q (q (q (q (q (w 0x15de2bb87a9920a 0x1ee618e851b11d5 0x24ca2bbc5850aed 0x4ac323426f84de) (w 0x280c2334647800e 0x1fb62c287f288cf 0x24ce11582250ee5 0x179a4c6c1211319)) (q (w 0xe744a145e7824a 0x2a4c3f64a038642 0x4941bf84669527 0x1fb42bb8a930012) (w 0x16145d785850afe 0x2e8a2bbc5850f52 0x11061e4843d0882 0x22333c667076d))) (q (q (w 0x207c00447a9910e 0x2a4e15082d48fdb 0x20e25bbc35b0691 0xe8c4914bb187ee) (w 0x23fc4544bb390e2 0x2ed61bb887091ff 0x1fcc25187f10852 0x2ede06580088853)) (q (w 0x1645dcc22b169d 0x22c432b866910be 0x1dc43b1880b0d6e 0x36400d87690e02) (w 0xec421b808d176e 0x4fc231846106d6 0x21c420f83cb0aee 0x10a41e483bd0782)))) (q (q (q (w 0xfbc3e440d98fe2 0x1fc421480d90caf 0x36432b878481b3 0x61206cc7f10852) (w 0x164384881114ba 0x1adc00480cb0036 0xec421b808d0e02 0x238409f846308c2)) (q (w 0x2ecc25387c907de 0x1fc421483cb01b2 0x4fe1bf864681b3 0x15f43f780d90fe5) (w 0xea459c40d98fe6 0xf0424987c88753 0xc8a214c3c90783 0x11d623a84730fca))) (q (q (w 0x1fc232bc7f101b2 0x1fcc32b80d90f86 0x195e176885881b3 0x1fba3c2caa50a15) (w 0x5bc34e40d981b2 0x1fbe2bb8b608fcb 0x2c0c5b047f18886 0x1fc63f880d90aee)) (q (w 0x22a23f9c45b02b1 0x2d82405c32107e6 0x15dc254885f82f2 0x1fc4222887901b2) (w 0x1fc624b873a888b 0x2c0e0b681710d3d 0x2ce606c857710bd 0x111459c8a890955))))) (q (q (q (q (w 0x1f963f286ba888b 0x1d22335c23d0cd5 0x125c36d47f18fe2 0x82402944978dba) (w 0x2d82029c07500f6 0x111406c85770f62 0xed61da84a28413 0x1c5436b830b0e15)) (q (w 0x111628784fc8617 0x10da544c7b701b1 0x127424f80d90fe6 0x5e425347f38412) (w 0x1fba5dbc0d90886 0x2a243684bbb81ca 0x2414544c7471776 0x2ef60f089c69777))) (q (q (w 0x23fe253842b11fd 0xe1a5dfc93705a9 0x31c5b04bc18732 0x15dc43c83570fe6) (w 0x23fc5dd820901b2 0x15f45dd82091672 0x15de3e1820886af 0xd5c2bb8bb70fdd)) (q (w 0xbb433543579776 0x22145278897112a 0xef424b88930fe2 0x11dc104846906ae) (w 0x1efc5dd847908e6 0x2eec10483a108e6 0xd5e1ab8bae8743 0x2424bc8d10fdd)))) (q (q (q (w 0x179c10487c9131a 0xe845dd80d906ae 0xe8642f815a86af 0x221a2bbc82302b5) (w 0x165c06c87ef02f2 0x125e24b80d88cd7 0x1f3c24b866b0011 0x165c3f780d902f2)) (q (w 0x165e3cd8008892f 0xdf43e185e7139a 0x5e424b8a89120a 0xd5c10480d90fde) (w 0x82658187e481b3 0xd5e360816d0db1 0x1da224bc0d90b95 0x59c34f45cb8b5a))) (q (q (w 0x1a1437d45e782d6 0x114a335c6f70de6 0x245a3f2c0d9020e 0x59c36f47ef81b2) (w 0x5a435d47f18dee 0x1fce06c8af28d77 0x1ac2443ca4b0df9 0x59c35d44918922)) (q (w 0x224e06c8b228d77 0x1aa244ac3d71185 0xf6244bc6f302d6 0x145449343d98492) (w 0x23fe0b786ac9187 0x1dc2347c0d90d1d 0x5b436a49058b5e 0x1cea35dc6bb0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x59c375473b96aa 0x245e1828ada8dd7 0x273613681d70321 0x266a525c18b1709) (w 0x2734167499b8d36 0x45c00449cd85a2 0x2b6e1238a389513 0x266e34d8a891335)) (q (w 0x1a52544c1e10011 0x5ec255469581b2 0x5bc35043d787ae 0x3644514af38daa) (w 0x2c8e28a8a549147 0x54a579c5e715e5 0x364210415381b2 0x115606c84548843))) (q (q (w 0x1142229c0d908a5 0x364212445181b2 0x109e06c8426884b 0x115a211c0d90845) (w 0x3641d7445781b2 0x1dee06c877a875f 0x16aa186c0d90619 0x36434945ab81b2)) (q (w 0x1e4e06c87928d27 0x19e230dc0d90c35 0x364463467981b2 0x22f606c88bc918f) (w 0x2662340c0d90d01 0x3644d2499981b2 0x1e0e06c8782934b 0x2c624afc0d912bd)))) (q (q (q (w 0x36434b4b1981b2 0x2b5606c8ad48d2f 0x213a27ac0d909e9 0x3642b6484f81b2) (w 0x2ce606c8b428adb 0x1382387c0d90e1d 0x3645b944e181b2 0x2d5606c8b649687)) (q (w 0x2e52590c0d91641 0x3645c54b6581b2 0x299e06c8a6696e7 0x176a3e5c0d90f95) (w 0xe7448140d981b2 0x176e1e48543076e 0x16a62d480ad0f95 0x1743e5c2250e11))) (q (q (w 0x2e2e31b8424970b 0xea635f83a90ddd 0x109a35fc97b076d 0x1df456646398c72) (w 0x64c271477d82a6 0x1e124bdc2270caa 0x2c94255478583c6 0x2c960f287e8959b)) (q (w 0x27aa10ec1b30439 0x6ec49849eb8a42 0x3e10e800e9263 0x1a2210ec1231359) (w 0x2e562c989ad892e 0x220a5d7c3a30a11 0xc145aa4883892e 0xc61b3803096ab))))) (q (q (q (q (w 0x231a5dbc22b0d1d 0x22cc2564bbb839a 0x2f1617689169787 0x8a242ec85d0f8d) (w 0xa8c06888ed150e 0x24444f4bc78b06 0x27bc1114bc98252 0x78c4e349ef853a)) (q (w 0x2f3655082d49797 0x115a5e7c3e51145 0x12c43b14bd187ca 0xfae25883ea97a7) (w 0x8425eac39b0709 0x10e1db80770086 0x21525ebc24900ed 0x2b941e484410fce))) (q (q (w 0x1f1a5ecc9050b02 0x2b9442a83c915ea 0x158c3b64bdb920a 0x2f7e1ef83e517bb) (w 0x39c05280f10da1 0x18cc09a84270136 0x2694321863d0ba2 0x11a437482dd01fa)) (q (w 0x1d4c3d981610912 0x11dc1dc835d064a 0xf2448288550f8e 0x2d8204dc74715ca) (w 0x171c3768701160a 0x15fc15f87190c12 0x1ba43b682dd01fa 0x26c1f28bdf04aa)))) (q (q (q (w 0x1ecc0b084890e8e 0xee419c84b70ea6 0x241442a87c708ee 0x4ba04dcae50792) (w 0xb444f487d510f6 0x26c3948ae50792 0x16642ca848917b2 0x2f6c28a83b90676)) (q (w 0x241442a87c708ee 0x29c2073cae50792 0x2f6c28a80e71576 0xf2442a84770f8e) (w 0x273a073c90515ca 0x12143df81359576 0x2a1a1aec9050902 0x7be0f785d18006))) (q (q (w 0x128a2e8c5d103d9 0xd7c07346438b2a 0x1c2400f88108f7f 0x206439486070012) (w 0x22cc09b8185131a 0x143420587630952 0x10542cf82d7111e 0x1c2209bc0f7120a)) (q (w 0xec409b498d8452 0xc8c205820d1196 0x24143df80e70f9a 0xdf41bf837706d6) (w 0x2304572413795ca 0x2b9209bc1370763 0x39c482837912fe 0xf0c48143798762)))))) (q (q (q (q (q (w 0x241457283c906f2 0xec409b87bf17b2 0x1c040bb86e8934b 0x2efa4e7c0fd020e) (w 0x2a1e482859f0b06 0x1ca41f289cf0fc5 0x1f8e2a38a870e8e 0x1f8c55dc57b0ed9)) (q (w 0xf241dc88e7064a 0x1d4c0038049008e 0x104c1bc838915ca 0x10e45ec8321082a) (w 0xec41b5813701ce 0x23f44824137934a 0x19bc0c8437995ca 0x14fc27383790486))) (q (q (w 0x22cc4bc839d0a86 0x2414572844b0792 0xec43df80e717b2 0x112a073c137134a) (w 0x4de18e83210f0e 0x1c221bcc85112f9 0x8441b5860717ae 0xec6286891508c2)) (q (w 0xee419285a90da1 0xbc43a38729158a 0xc7c20a840b0b3e 0xde4290819115fa) (w 0x1c044a0813710e2 0x128c21c890515ca 0x60c0c0817b02c2 0xc209bc0e70952)))) (q (q (q (w 0xbf409683b1031a 0x60c0c0817b0e52 0x1d8c447852101ce 0x3dc20a859f05ae) (w 0x2aa44808389041a 0x25fc09b84a90882 0x128c205831f0642 0x10a018cae5120a)) (q (w 0x240c88025049a 0xe24018883905e2 0x24044bf859f0a42 0xc8420a840b111e) (w 0x2aa40738181063e 0x128c57289050882 0x11044c081370952 0x60c251890515ca))) (q (q (w 0x9609b80e70952 0x39a018c0190771 0x26c39441378796 0x14541dc83370b2a) (w 0x943e3835f15ea 0xedc5578905026e 0x2bd428a859906ba 0x39c3e3835f07ae)) (q (w 0x4dc012848908ee 0x191a012cae5120a 0x1ce204dc1ed0092 0x223c4a340e7804a) (w 0x4de250849d120a 0x51219bc58316c1 0x9d404982fd000e 0xd76459833684eb))))) (q (q (q (q (w 0x2d6c13a435f879e 0x158c2cf82890afe 0x105429d852107b6 0x12844a3840b082e) (w 0xd7c25b83cf093a 0x9d648281370a2a 0x9d43b6890f0e8d 0x22a43a9835f0eba)) (q (w 0x1d8c4a388710816 0x4dc286851501ce 0x127421c8025120a 0x1e209bc4a1079e) (w 0x4dc38483db004a 0x1b440578718826f 0xd7e2bf8b6084eb 0x141a34379888e))) (q (q (w 0x15140de8a8709b2 0x6443ae81c309ce 0x1484178890f09fa 0x1ca4491859f0a1a) (w 0x18ec22b80f7139e 0x10e431a86310cba 0x4dc4738415063e 0x12ec3b180e706de)) (q (w 0x1d1c1bc876d07ca 0x25fc4548753087a 0x9420983210816 0x160c13a4347920a) (w 0xf843ae8447132e 0x10f43a380e7068e 0x1d4c1bc876d0872 0x104c205897f1152)))) (q (q (q (w 0xd1e1908905004a 0x11421bcc47712a1 0x143431d892308d2 0xf8448783e50c62) (w 0x1d1c1bc875306de 0x10e448288710eba 0xde63b180250e72 0xde21d8c485131d)) (q (w 0x24141d8897f06ba 0x2e8a1aec76d068e 0x4dc1a38905097a 0x27ac0c8434786ca) (w 0x4dc1a3875d09ce 0x14fc48285a10cde 0x22cc1af4137826e 0xd7448281370a3e))) (q (q (w 0x1f1c224835e826f 0x2b94482835d026e 0x5ec52784a8826f 0x12240c084a6868f) (w 0xd96313842686bb 0xde60bd83d71675 0x129a1ebc46f0c29 0x2cea1f0c48902ee)) (q (w 0x16145b044138f76 0x24143a3841302f2 0xf9420bcae5026e 0xd7e1af876c8883) (w 0x241409b841302f2 0x1fe2220cae50882 0x278c4138a310992 0x26ec17e82010316))))))) (q (q (q (q (q (q (w 0xe6445485151236 0x118440c8a570946 0x24143a983e108ee 0x1104223c137004a) (w 0x19e2220cae507be 0x97c38c446186de 0x1d1c17885850e52 0x136c27583eb0322)) (q (w 0x14342ce853f13d6 0x2b9425884f90aa6 0x19d431f865d120a 0x11041b784510c7a) (w 0x11be19b875c87d7 0x127c4a9876307d6 0x5e401284690f8e 0x241409b8ae50826))) (q (q (w 0xcda1f5c7530a8e 0x4dc572841302f2 0xf5c0864337920a 0xcbc1948037139e) (w 0xebc22b84510106 0x19d431586410aa6 0x12c427c865b0cbe 0x14341b783370eba)) (q (w 0x166c1de84030ec6 0xfac2518a57105a 0x2b9420984410296 0x20e3a98905026e) (w 0x18a41de8649082d 0x153423486770946 0x24343b184b108c2 0x4dc01284bd0972)))) (q (q (q (w 0x2b942a383b10882 0x20c2b28753120a 0x4dc209817908de 0x2632041c90515ca) (w 0x13ec0c981c30436 0xcac327865d098e 0x108407486d0821b 0x12c40868635084e)) (q (w 0x104c0bc84410656 0x436482813715ca 0x143408683370eb9 0x20b42cd87470ec6) (w 0x111c52b840f07de 0x2b94041844d08ee 0xd92041c905026e 0x1d1c32482750656))) (q (q (w 0x202c2be87530afe 0x942518a57077a 0x2b9420981790882 0x20c3b68905026e) (w 0x43619b87630eba 0x255413ac57f04e9 0x15f41b787470656 0x43423484770ea6)) (q (w 0x104c0bc84410ec6 0x1db4482813715ca 0x43619b875d0106 0x194431b8275084d) (w 0x12bc3a3832b0982 0x121426d890d0afa 0x239452b896308ee 0xcdc3ae810d0a2a))))) (q (q (q (q (w 0x110401280830eda 0x4dc572841302f2 0x127c4a94025920a 0x892041c4770f8e) (w 0xda403b82110082 0x128c2a285430f8e 0x1adc1ed835d0492 0x1c04035805b0e12)) (q (w 0x945728137120a 0x10604d81ea804b 0x772012c02501cd 0xf94229409b8246) (w 0x4361f2842681cf 0x4de22c89f50131 0x7765b9877d0e41 0x7ae282839911b9))) (q (q (w 0x22f2108c23d0a6d 0x76c5a942758172 0xca60b488a083b7 0x163a197c637084d) (w 0xbd42914337935a 0xebe012879286cb 0x19aa1ebc1670db5 0x1a4c1f28673106e)) (q (w 0x2b8401286f50dfe 0x105e4fe869287d7 0x11ac22b810516e9 0xcb4193863b08da) (w 0xdbc24d86930d0a 0xeb4213410587ca 0xf342a1432788ae 0x141c2698228865b)))) (q (q (q (w 0x110643f861a875b 0x111e53689b51721 0xa601480c901d5 0x114e0a985c7075d) (w 0x94222cc09d0285 0x186a128c18d031e 0x16b419b44618cba 0x5e43e243378a1e)) (q (w 0x11b604b827688d7 0x1f1c237c4491129 0x9424b449b963e 0x127e24484a6893b) (w 0x128617888b90b39 0x138a223c17f088d 0x18ac3c94295852a 0x11061b7844089c7))) (q (q (w 0x139e19187fb14ad 0x148e16786910599 0x16aa2d4cbb70449 0xdbc22b4607804a) (w 0x1c3438a861587ca 0x185437f46278e22 0x18a637986f70df6 0x240a315c1610d1d)) (q (w 0xdd2318c3b70736 0x724402438d871a 0x22f41608039001a 0x18d618086930bf6) (w 0x2812271c4e30c91 0x215231ec15b02f2 0x12ec26c463f90e2 0x6fc531457b8af6)))))) (q (q (q (q (q (w 0x271a323c4d90a7a 0xb7427046499422 0x1f445b0465181fa 0x197e012868e8cb7) (w 0x1e4a335c16f05ba 0x1fba337c32b1716 0x9434a4677847a 0x1a4616f8b948cf3)) (q (w 0x642390c3d510f1 0x1a4a3bec2f105ea 0x13fa3c3c02515c2 0x21dc254446188c2) (w 0x11244bc89dc8f7f 0x59c37447e395f6 0x1f8e3f18a608ff7 0x87610e81e71271))) (q (q (w 0x118a0a3c55d028d 0x15642ab82cf0af2 0x83c2cc88ae8abb 0x166646985aa8af3) (w 0x1a4a405c02508c1 0x944274819804a 0x62c29087f8906f 0x20e612f88c68ff3)) (q (w 0x29f219ec33d09b1 0x16b43c945d58baa 0x21de12389e6909f 0x1094213840507d9) (w 0x163c204856890ff 0x125c34482df0d22 0xafc16c85b88ad3 0x2d5a0a8c151016e)))) (q (q (q (w 0x200c0a888bd15de 0x19c01285ab0b92 0xc6416d82a900c2 0x54601284970c1e) (w 0x20b22c7c7bf0f65 0xf1c40e87cd0bea 0x1ece1be8b3e878f 0x3c21cfc399073d)) (q (w 0x7043d5402b8056 0x5dc44647bf9662 0x12240bf84a8912b 0x3bc1b388629173) (w 0x8ac589486381d6 0x23960f38a2491a7 0x2cc41e9832d11b9 0x2d04396432d8a2a))) (q (q (w 0x1cbc39b87330e62 0x23f6195810c87a7 0x1de03b820303d9 0x80e23b84850711) (w 0x2eba1b2c48506c9 0x28543a643998732 0x8cc3bd49018ea2 0x9418287929207)) (q (w 0x15441f28900920b 0xffe20783fe8aa3 0x1e1a3b5c76b0631 0x1bfc37c87f51566) (w 0x240620883fc8feb 0x24c206cc30101b1 0xd4c299490f86aa 0x265446b434f869e))))) (q (q (q (q (w 0xc1438445338f92 0x24561658a9091af 0x1e3a498c1a70452 0x2c94505493994e6) (w 0x2a124a0c0d511da 0x2409089538b0a 0x20424aac8ed02be 0x57c0d38229122a)) (q (w 0x160c4aa481191da 0xc0439489391022 0x1fa42c2834a9023 0x11c02283bb0ef2) (w 0x20460af88110006 0x204640880d5178d 0x245609181e11525 0x235c38088111481))) (q (q (w 0x24e600189069023 0x241e02287e9120d 0x1c7408f89310011 0x1c0446b8a410602) (w 0x1f5c380815f1022 0xc04408871d0e02 0x33448a80089263 0x204438e893101a2)) (q (w 0xc0438088d71482 0x1c740a58ae08e3b 0x1e263c483ba8e3b 0x50a2eac5d50619) (w 0x2824254481181ee 0x163e1e4858e922b 0x1ada0d6c1ad0771 0x24543e0493180b2)))) (q (q (q (w 0x2ba42cf47c18792 0x1b0c37949158b0a 0x25561238b0a8d87 0x214a4aec18f12b9) (w 0x21c452b49639692 0x2574293497988ee 0x49c5d6497d933e 0x206e1a0881a9303)) (q (w 0x2e5c20a8bb30ee9 0x23c0af4415894e 0x77e0ef85188eeb 0x299a249c3210925) (w 0x11f44c7451982c6 0x263e087899c88fb 0x21d248bc5b1122d 0xc3c3c848758912))) (q (q (w 0xc1e18383288f23 0x2f12194c3a71405 0x1c5e445b18b62 0x9be003826e933b) (w 0x2e6a4d2c1830fc5 0x22ec1bd49ad860a 0x19ae180866a86f7 0x1492348c3010d21)) (q (w 0xc145b6452592fa 0x876003821c92fb 0xc623b5c0250ed5 0x16bc34849bb804a) (w 0x1a4600189068b5f 0x158a107c20f0a51 0x5e40ad45298aba 0xd661ac80208abb)))))))) (q (q (q (q (q (q (q (w 0x128a2b1c2f10321 0xeda1e0c8550782 0x25e2483c7791322 0x25fc454497987de) (w 0x2e5c4a383cf0816 0x109621c8424928f 0x105c33985510eb5 0xa261448190882f)) (q (w 0x14fa295c52b11b9 0x145c0f58543029a 0xbdc4cd414d942e 0x3ee07d86d68a2f) (w 0x1a3a133c27d04cd 0x534486454395c2 0x1bf411e86a0829b 0x1b64176872a8aa3))) (q (q (w 0x29ec2a0475b8fd6 0x191a3f5c829044a 0x14ec1d68503043e 0xee44e183bb0fd6) (w 0x140e373876e875b 0x28cc38980b90df1 0x296c2118421143a 0x1dcc34744218842)) (q (w 0xf40f985ec8c8f 0x1aea2f6c2bf057a 0x4743d646e785ee 0x293c1ed88ac8edf) (w 0xd74446886e8fd7 0xf2c3f5486f8912 0x1fae4798a7510e2 0x109a456c9e50771)))) (q (q (q (w 0x3861f280e101d2 0x137c26e87810ec5 0x2f3a074c5390a6e 0x9430d4781804a) (w 0x26460128b1891bb 0x26f24cdc02512bd 0x13824e7c8bd0172 0x5ac35649e3839a)) (q (w 0x1bfc52d810c8d5b 0x91c589410d8dee 0x279e48b876893cb 0x27f637e81670dc9) (w 0x2d62108c3bf0421 0x1fd430d85c50a6e 0xf2c11287090ee6 0x49c4548ae10b06))) (q (q (w 0x256c2b28365004a 0x954290820b0a1a 0x814166860d05a2 0x128c1de82f50b42) (w 0xd960c783711066 0x1d3c3b08b410eb1 0x14da1dfc7430ece 0x17141df860d846a)) (q (w 0xc1434a861b0cea 0x943ff85830e12 0xfae03583ea8feb 0x954105850d0fe9) (w 0x14844ad8205059a 0x128c1de82f50b42 0xd940c783711066 0x24cc50343658b0a))))) (q (q (q (q (w 0x19d42e283bf14c2 0x942c286950c36 0x9544fa83ab0e3a 0x143410282cd05a2) (w 0xd942c1847705ea 0x147417a818f1452 0xbd40c78a2886e3 0x171410886b68feb)) (q (w 0x1ce446b80250c36 0x2f3a108c15d02f6 0x1d9c3a78707060a 0xa7c11182110e86) (w 0x9409785850542 0x3dc16689e908d2 0xfac3a9421185a2 0x9542c2883d0e12))) (q (q (w 0x814108809b059a 0xdc43fa850d0416 0xd9424484770a3a 0x1cb2111c18b05ea) (w 0x1cbc39b8bcf0b0a 0x84404d8ae10446 0x82c10282d101ee 0x940c587f50a1a)) (q (w 0x11dc244846905ea 0xbd44b3837106ca 0x126c35b409b8afe 0x62e0b6816f0da2) (w 0xaa44d88b2d0b71 0x2d456f4205854e 0x6ec0d984c2816b 0x8462458b2e8377)))) (q (q (q (w 0x88e39284b10e45 0x1e42150ca350e29 0x229c2854365839a 0x122e43d815e87d7) (w 0x147659887bf049d 0x2432383c46f10f1 0x1bf239bc515123a 0x1ada3a1c6b302d6)) (q (w 0x111c34e47bf82d6 0x239a3fac16902d6 0x25da3ffc3cb0302 0xf2434544db89b6) (w 0xb2c00e82a4907b 0x8a42bf84670776 0x143c3af48e7834e 0x13f627e8b39121b))) (q (q (w 0x1c743b18b390eb9 0x160c11481c3004a 0x1db40d383ab15b2 0x239e2bf88e706d6) (w 0xe440fe85df06e9 0x3c17486e083fb 0x6cc0fe84fb0962 0x16ac2f9870f0076)) (q (w 0xa0438e861b0cba 0x1abc1c9806c8367 0x6ec0dc838d06ea 0xfa42df88070c4a) (w 0x73c16682550aa6 0x193c0d981c309ee 0xa0434986730c36 0x2b3c38e868f05ae)))))) (q (q (q (q (q (w 0xfa42fb406d95e6 0x6ec0e18807059a 0x186c32784b11672 0x2c040d9c6930ce6) (w 0x6e634782d70502 0x2b3c0dc81b30d5d 0x1a3c16b828115d6 0x49c5758af300da)) (q (w 0x1b638e844d023a 0x2bac00781b3159d 0xb440e181ed03e2 0xa4c347828105ae) (w 0x942d585f30e12 0x118c4808144801f 0x3c0b08af308f2 0x119c5d6836b06ee))) (q (q (w 0x2c012829300da 0x1c242c189050b9a 0xeac2bf871d11ce 0x143447484c2801f) (w 0xdac59c84f9042a 0x1ad435784b11182 0x3c115885b0466 0x160c30d865d0c9e)) (q (w 0x9438e88e70e12 0x260436283ab0afe 0x2bb2007c8e70e12 0x17bc35782e5032a) (w 0xd0c323885b05d2 0x2094460869f0b7a 0x2bac059805900be 0x942d588bd0be6)))) (q (q (q (w 0x1c74384800b0566 0x2bcc07b84f30756 0x1b61be8467023a 0xf1c48385f50c01) (w 0x1b54119877b0e06 0xdec282806d0d42 0x47457986450972 0x3c1be8467076e)) (q (w 0x15fc38e88e70e12 0x167a007c9810756 0x241c16487cd0bea 0xf34282850b12d2) (w 0x25ac54684670972 0x1b62bf837d0c8a 0x11e425285a708c5 0x15fc0b0811d028b))) (q (q (w 0x25b401180528367 0x26040b081b30d76 0x6ce00783cb0afe 0x3a427c852f0981) (w 0xc1c36440e98962 0x3a20dcc6f90e7e 0x125c33484fd038e 0x3a630d865d0c9e)) (q (w 0x1d0437d83070d95 0x1d1418386ce838f 0x6e40e380e90dfe 0x3dc251844b0806) (w 0x1e4c2e382d1155e 0x3a611a836b004a 0x3a203bc9a100ed 0x160c38e83b70f2e))))) (q (q (q (q (w 0xb5c14083ab0afe 0x85c59c40e996aa 0x1dac3b387590ec2 0x18441db836b01d2) (w 0x942bf85830b56 0x1dc4ca83ab0e3a 0xc402981830e12 0x91455082a48063)) (q (w 0x69c1138b4b0d16 0x212c33340318062 0x4740c0814481d3 0x26044b680e90062) (w 0xf2c2bf806d0b06 0x2d52018c1b3001e 0x1de3848077117e 0x3a63af82ed0dc1))) (q (q (w 0xc600180050061 0xb1c5148ab50085 0x10a03bc52d00ee 0x1da20a2c86d0496) (w 0x2ad203bc21300ee 0x1c241148227058a 0x14c0b0814500ee 0xa941348031028e)) (q (w 0xcec00f8019003a 0xddc336806d0afe 0x1400783cb076e 0x3c1e583b90006) (w 0x1dfa007c003000a 0x176a018c4ed0676 0xc453884ef0382 0x1b600780030b06)))) (q (q (q (w 0x1de2c188cb0061 0x1aac36e89030e91 0x1d543bd86de828b 0x140c22a414797a2) (w 0x1adc11981470ea2 0xdac0a287930c82 0x44c16588270a16 0x24445d6816101ee)) (q (w 0x160c25c800f004a 0x1c7456c87090afe 0x5161528ad10756 0x1c2403b801f003a) (w 0x160c018806d15b2 0x1b635686f68063 0xac203bc4170d25 0xa04175875301c2))) (q (q (w 0x1adc0b5868f0ee2 0x943c986370526 0x2ad4380876d0e8e 0xa9416582c5175a) (w 0xc9400e818d0362 0x75c4eb822b04a6 0x69c1148ad9044e 0xeac2bf80030e3a)) (q (w 0xdc451b41b3801e 0x24440b08b5505ae 0x1ddc30641b98afe 0x16741d3850d0712) (w 0x71e00180250b3e 0xb5c17b8af3122d 0x16ac30881b9038e 0x1c7401284970cd2))))))) (q (q (q (q (q (q (w 0x2d0435841b98756 0x2d0437d41c78d5e 0x71a0e7c6f90dee 0x71e0e78b6f00b2) (w 0xef429b858d0ee1 0x2d540a3836b076e 0x2eb4089816101ee 0x15940dc81c71222)) (q (w 0x1dcc384874700ee 0x125c33487930c82 0x6cc3498673077e 0x3c2c180250e3a) (w 0x15fc3b683ab0afe 0xb340e1870e80ef 0x6e601282a50326 0x71e001801d13ad))) (q (q (w 0x9540e38b070549 0x1de007800300ee 0x2444286860d0e85 0x1a3c0e181610a0e) (w 0x6b416b870f077a 0xa940dc8193034a 0x1dcc384857f0972 0x1c7401284970cd2)) (q (w 0x1f1437341a58756 0x1a3c5008bad02c2 0x1c7416b88ef058e 0x1dcc00180250756) (w 0xdac07b8bd0835b 0x1c220dcc50b05a2 0x1d1a0e3c1b315a2 0xb2c3a9876d0372)))) (q (q (q (w 0x12e40d681c7175a 0x160c0d987930c82 0xeac2bf871d004a 0x2b420d6c077001e) (w 0x1dc0d681a501a2 0x1de2c181b30e12 0xf2403b41a5907a 0xe240de8144835b)) (q (w 0x14fc105839d049e 0x6940d683b70a8a 0xc400780030e12 0xf24333403180ee) (w 0xc456c884b0b06 0xf0c09a414580ee 0x212c2c181450792 0x2b6400781a70452))) (q (q (w 0xf2c018c0770062 0x1b44553870080ef 0x5163a3876d0ea6 0x27cc00084bf0aa5) (w 0xabc07080370202 0x8d45aa83070502 0x1b443b4870107ca 0x1d743a3876d0ea6)) (q (w 0x171c159800b0526 0x16ac2f989050c6e 0xeac38e86930ce6 0xc45d5800f004a) (w 0x1b440b487008003 0xc45d5800101c3 0x2f32000c57f0e12 0x10c0ef8501049a))))) (q (q (q (q (w 0xe740c0838906a2 0xee44368b630032 0xc4608bab1096 0x1dc0008031001e) (w 0xc44d2857f0972 0xc8455640018b06 0x29c41e581350c62 0x1e3c2c182290006)) (q (w 0x3c0188001034e 0x29841cf81348087 0x10c01183cb0306 0x40d382290f1e) (w 0x2282000c031001e 0x3e369870303d2 0xc64888ba91759 0x10e152857f04f1))) (q (q (w 0x2ef203bc00313ed 0x1fec36a41358006 0x4b6068812c834b 0x141a0d6c18d10d1) (w 0x2c4425341b3951e 0x34c06741b98952 0x34e2c18718819f 0x44400480d11639)) (q (w 0x2a0a0decae1021e 0x6f44e941c782ee 0x2b844ea8ae10f3a 0x73e0af8ae0837b) (w 0x48c4d389ef05a9 0x23b457080d103c2 0x6f60de858915c2 0x6f457087d3039d)))) (q (q (q (w 0x7a60d382a4839f 0x69c0f482cb0451 0x2b840af81bd039e 0x2b840de87d7037a) (w 0xc0439483030e32 0x73e1808728837b 0x15a20dec1bd11ad 0x26644b985490cfe)) (q (w 0x1974287825709f6 0xcdc2d585c915aa 0x14d20f4c30105be 0x26640f485490636) (w 0x19742e2825709f6 0x10242d585c915aa 0xe5418082df066e 0x23ea0f6c50f0b5e))) (q (q (w 0xaa41ca81ed06aa 0x2b542e2856d0a6a 0xc0416f83370812 0x1c220f6c50f0b5e) (w 0x8ac11a81e91356 0x1d8c29685cb03da 0x18aa0f4c2a70e52 0x26ac115815b0602)) (q (w 0x1c0439482b901ee 0x2bba0f6c025102e 0x15e180815300ae 0x16920f8c1810fd5) (w 0x293c4378149009a 0x13624484a911e6 0x20a0a4c2ad164d 0x21e45c840838772)))))) (q (q (q (q (q (w 0x1ecc5c341fd94da 0x92e56684a8842b 0x40445e808108ad 0x259a126c7930c82) (w 0x1a3a129c51d13d6 0x2c54416425790d6 0xae64618b2284f3 0x1382163c92714a9)) (q (w 0x9446342e5804a 0xf9c05983268603 0xeec02489d6860f 0x233c14183368637) (w 0x22b4113432792e6 0xce41d9433b8a8a 0xd6c0418a5686ab 0x21b418f87ab127a))) (q (q (w 0xc7438240838a2a 0x96c1f1855286e3 0x198433185b30bd6 0x6dc29885131242) (w 0xd4c01d801103f6 0x186c3278a490e1e 0x11841c886930ce6 0x15f43b641b78962)) (q (w 0x58424f86ba84b7 0x8f40b587ee86a7 0x16b4171869686f7 0x24f4447844a871b) (w 0x58447a43918a2a 0x109c1f287528727 0x24c2ac89ec872b 0x2d7455f88bc8127)))) (q (q (q (w 0x104c23b8946873f 0x1f1c5c743a78f82 0x1b421d9ca6d0826 0x6401743bf8156) (w 0xbe21b80f1174e 0x1db21e1c47708c5 0xd6c4e443c78962 0x161a1f1c4ef063e)) (q (w 0x200c15e43e78a8e 0x115e109896e882f 0x92a24bc6751651 0x15543b644a587b6) (w 0x130e49a859a897f 0x13860f680f90dd1 0x1d8c2be83c708c1 0x1c743ae81c303c6))) (q (q (w 0xd041dd836b0756 0x10fc5b043c7804a 0xc4eb845f086e 0x10fe1a083bb0f12) (w 0x143429d88830ed1 0x8ac453843f153e 0xf1c11482250036 0xee41de83ab0e3a)) (q (w 0x1dc21e3c0250682 0x14342c685650b46 0x19d432e84f90a9e 0x9416b86950c36) (w 0x1db412f84b11642 0x27d403b857d0e32 0xeac38e875d0ec6 0xd041dd836b01ee))))) (q (q (q (q (w 0x2c7221fc0250e52 0x209447c8133019e 0xd040028003087e 0x33c2c283c6819f) (w 0x27a416b8256819f 0x95e01283ab0e3a 0x1412b8953138d 0x95e25e8129000e)) (q (w 0x59436887e30d6d 0x58e374816102c6 0x45c08f870104ae 0x9d613a871884af) (w 0x1d742c085830e8e 0x45c380816304ae 0xeac38e80f7023e 0xba42dd4257804a))) (q (q (w 0xaa415383e5010e 0x183c14d84270632 0x175c2e985c30c66 0x64c19280b90622) (w 0x1ba411483bb0e32 0x1a443a381630ea6 0x1c040958119008e 0x28ec3ea80090b02)) (q (w 0xeac38e82b301ee 0x21e01282250456 0x24e4004800104e9 0xeac38e80f7083e) (w 0x1d8a13ac025010e 0x1db425c87831486 0xeec2bf8193064a 0x1c7402381350452)))) (q (q (q (w 0x11e012875d0756 0x2406782750e8d 0x16a2023c087008e 0x9416b83ab0e3a) (w 0x9d641189c0810f 0x6ec0e885dd09fd 0x1d8c3c184b1064a 0x2ac4004803504ea)) (q (w 0x186c140864f0cba 0x69c3ae84b90d1e 0x8a43f4822b0326 0x1c7410982b3044a) (w 0x21c555876d0756 0x17f430341d1804a 0x1c7416682550536 0x74438c80870756))) (q (q (w 0x642043c2290326 0x20fc0c841d19082 0x210c12b89e91372 0x26e40e882d084af) (w 0x11a13ac84303a3 0x81c0c882ef02c6 0xba612b82251086 0x38218cc257008d)) (q (w 0x2400d801701d6 0xc640b081630d36 0x52c4218191050e 0x9d417482cd0452) (w 0x5ac02342e984ae 0x89417482410d6e 0x1b42023c25704ea 0x58404380af13b2)))))))))) (q (q (q (q (q (q (w 0x69c3a3815d0e32 0x8a451d80cf0036 0x9d402387010faa 0x21e05c880c808f) (w 0x13e4342858b12bd 0xdbc0de861b0cba 0x5845b840af804a 0x692067c6bb15e6)) (q (w 0x1aba0d2c70102ce 0x5a434e41bd82d6 0x5ac35e42258d42 0xc1a112c22502e2) (w 0xa9c2f641018202 0x166212bc1b504be 0xc3c41c825f0436 0x15fc3b64275804a))) (q (q (w 0x9b6136876c85d3 0x1db2183c56f0ed9 0x151c25d430f8f42 0xf1e2af876c8633) (w 0x9da213c55b0ed9 0xfcc3b642778a8e 0xff62a383fc87e7 0x1db2200c5470801)) (q (w 0x15843b643f987f2 0x11860128536887f 0x14d225dc0250b25 0x155c3b644ed804a) (w 0x9c6138876c89df 0x1a3227bc0250a71 0x151c25c44fd8a8e 0x140e2a388328973)))) (q (q (q (w 0x1db2289c0250c3d 0x151c14644938926 0x1476462876c851b 0x2542297c0250d01) (w 0x151c4a145318a8e 0x14de2a389448a6b 0x1fca29cc5471245 0x151c40a4549804a)) (q (w 0x155e2a385748aab 0x1e0a22dc54708b5 0x277c3b64559804a 0x9ce139876c8ab7) (w 0x28a22afc54712cd 0x151c4c945618a8e 0x15b601286968ad3 0x25b227ac02509e9))) (q (q (w 0x940c3456f8a8e 0x15d6012870e830f 0x2c822bec0250d31 0x151c0a0457f804a) (w 0x36601280d88283 0x11f2194c5470651 0x151c09f447d8a8e 0x161e4e6876c827f)) (q (w 0x228a2c5c547126d 0x151c1d8458d804a 0x164e445876c8763 0x24ba020c5470081) (w 0x151c4f645998a8e 0x169601286348b47 0x19ba2d3c02512f9 0x9408245a9804a))))) (q (q (q (q (w 0x11060128440820b 0x8722d5c5470c51 0x94271421d8a8e 0x14962a3852489c7) (w 0x1db22b9c5470ae5 0x151c1e943c18782 0xd3e012834e87a7 0x10522d6c5471275)) (q (w 0x14a43b644158a8e 0xffe2a383fe8a53 0x119a2d7c54712b9 0x944e744678a8e) (w 0x145e28b876c8b77 0x19422e5c0250c8d 0x945dd45cd804a 0x150e01285428ba7))) (q (q (w 0x1db2086c5470219 0x944f142118422 0x94e2a382528bbb 0x18320a2c5470289) (w 0x151c5c145df804a 0x11b62a3846c8bd7 0x932214c4290ed9 0x151c041424d804a)) (q (w 0x6de01281b68107 0x1db2012c025073d 0x1c1c58f439f8986 0x16143db8b608987) (w 0x156c54482d08a8f 0x17b624e86888ab7 0x11c417184f50581 0x7944e344f581fa)))) (q (q (q (w 0x147c53b41e58006 0x1c3228fc5a10b3e 0x12c40ce45f58882 0x1cc4399819d91ba) (w 0x2b2427d45f78e3a 0x180646e865d0882 0x13b22fac5f50e29 0x1c2a306c461121e)) (q (w 0xdce392872306e6 0x174a30dc67b080d 0x116c12d461f84be 0x224429a445b886e) (w 0xc8c1d280888a6b 0x18a608a89d28113 0x218a315c49b16c1 0x2c6a20dc3210836))) (q (q (w 0x2f0a04fc09f027a 0xb44da804f00de 0x1e6c3de815a805b 0x22cc04f80ec80df) (w 0x60457f404f809e 0x26f40be8b60813f 0x5dc0378b6081db 0x4f407686ee827b)) (q (w 0x4f60bf8b6081db 0x6e417084491369 0x11265b081b982fe 0x110c25340ed81da) (w 0x22e41d185a08c63 0x7b415e43a385ee 0x18d655d87f883db 0x148423b85a1040e)))))) (q (q (q (q (w 0x97c40b82bc8c8b 0x50430385c90e52 0xb5c18184b90c46 0x506322855f05ea) (w 0x15fc2e484e10579 0xbd416b83030c0e 0x191412f855f05f6 0x19142af82f50e52)) (q (w 0x191c26485068c8f 0x81c10081410a82 0x50629086450abe 0x15820c5c18b0dd1) (w 0x204a0c7c18f05ea 0x2cda1d9c1610766 0x1d72264c2fb0a42 0x114a1b2c72906ca))) (q (q (w 0xa5420345078172 0x17842e0867b0caa 0xc8a14ac2a70552 0x153c1cc856511c6) (w 0x19e433a84af0632 0xe6441384e08733 0x27ac42482bd124e 0x157c16b82070402)) (q (w 0x132429082b304be 0x80618186070b92 0x1ca207ec0fd0ea5 0x63e290818f0402) (w 0x18d207ec0fd0dd1 0xecc32f418f831e 0x63e0c7822b0606 0x204c24d87b115a1)))) (q (q (q (w 0x221442886230e12 0x16842ce84190f8e 0x63e290818f05ae 0x14c03a803f02b5) (w 0xde41b38a4f02c2 0x12143e382090d76 0x1ba201fc4890902 0x2122029c6b702de)) (q (w 0x1d640c85fb062a 0x2ca2100c1230aa9 0x47c3ba439985b6 0x80400485630767) (w 0x12062c181a30356 0x18543a944c98f1e 0x2456e80f7024e 0x20645b0863b0fa2))) (q (w 0xc0c10087390ec6 0x160c3a387190992 0x1f541a189d689c3 0x196c5444521824e) (w 0x2a0c9d70686 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,963884132261617799),(7,47525012556328940686151559836126920736),(18,460560848034067975046206578710),(20,6752269527285920596103),(21,7969898747490334834823),(22,5903665252850925150345),(23,534855084482477764892679110800),(24,65893320182038862756921479),(31,139103053217825),(32,70730241085226080816947315),(33,6863013053118949802130),(35,113812004266154),(38,76473413581726353521352849),(39,48362825751357527879164040),(41,10470162465),(43,117578587760862821385158673),(54,981871589849776161),(55,87971601817753),(57,53198934889711963091337350),(58,4243030392569378119706),(59,1053944579668435079),(60,13825605679),(65,76473450479741193533268083),(67,62675854024727),(68,4462655062553777987662172801679512),(71,103366643605651),(73,134702389682331),(77,139100771770541),(79,14496800913),(80,465519862336850895076083253388),(81,121508719665298),(87,37783175096033157212422223),(90,93694961032858202682998803),(91,1751930493697449994),(98,100615985512601),(103,120407127719969),(105,1892406),(108,409860003831472150),(110,963870386419859607),(112,10604445729),(115,12765664863547799822362),(116,1135033560404377661),(118,12215099446),(125,6715317454403549782043),(126,119857236893723),(128,104584701379487241093767187),(130,309519770386672096487546535967),(132,1824007880823758854),(133,7018560508610361091499881717309471),(134,6937153602761000499104040775565334),(150,6863013039924072079495),(154,1035930730847658123),(155,579422739617679909790434885779),(156,76170370389031857075880091),(158,12215132317),(159,8080637788417044865139),(160,1139543211574140983),(162,103371201321324123679252568),(163,470992670922397623931455498364110084767770),(164,17833279332955296104652806),(166,76473450479738995181469876),(168,23878572599396683990958111),(169,10551816850933027127318),(171,87421510402081),(177,113809922727967),(190,10537345169),(195,13578424996245335941165),(196,222104838832168),(197,16979820577),(199,139104395567159),(202,31131758528153741401669642),(205,544759813427198308464242081834),(206,4243237584543737692202),(208,788223404620783751),(210,10604478497),(214,131953543487632),(215,70730646787499311108415622),(217,9298240006267967348906),(219,20605366681673887102344423472401563686),(220,13892821145),(221,196819494387753),(222,1035907085977788447),(223,15637799081),(227,100615985537171),(231,1523775),(232,842269348995596442),(236,96768768712843),(237,129204361732241),(238,708167595791297905581151739926),(239,1085496717980688557),(242,1058472368484507787),(244,1053944575775612983),(245,8707921672962785812686),(246,777497073694125312279914463259),(247,70730646913613845308473515),(248,14429692049),(254,132505849299097),(256,6899902034917492613235),(257,1139539363417907338),(258,117276946615295166697037862),(260,85772108693537),(262,1139531116342476954),(263,1135037413930401981),(264,1139527816330846322),(266,8670987648569691291822),(270,71031291804385585078034547),(273,8634112156672665083962),(274,86871620321313),(287,33851841631294956146851856),(293,132505111232672),(294,3357640721874572009491),(296,131953543487662),(297,76473450479729096623521907),(299,777461105199512725268774395950),(301,1761394),(306,76171219020333934464827560),(307,4206118885623523786758),(310,102816485367922),(311,76473192009125538680750227),(312,102816619585650),(313,9002857887516289294450),(314,4243016879570935824406),(315,819754100241612915),(316,76473561187229983072297136),(324,1139531664017686696),(326,1139540462862499955),(330,7505377955900190052787558052978732),(336,8634112154473641828406),(344,243222970133446680),(348,1139543212648005808),(349,7505387856700126030729720984199195),(350,1414163272303001642),(351,1414163272303001626),(352,1414163272302936090),(353,846779546028318867),(355,1139543212715114672),(368,118761148645533),(370,32989308600346),(372,1499250),(384,32438948806682),(387,134704470073458),(388,87421443301514),(389,6369256027706776000641441565368346),(390,10551803340134145040406),(391,842271545871089778),(392,10551929453568162258970),(396,15705333875),(397,1053962173465280683),(403,123617277250579846427713576),(404,1067473522573025395),(406,76473450479738995181224081),(407,1932092074401251350),(409,15052930516600733884422),(410,12027736552154121953286),(411,4612208498113751007292),(413,8892267506062165672111),(414,8560329705973458714759),(419,120960507437201),(423,1657386792527667271),(424,981871590655615111),(425,1139529463584981025),(426,1085494517682487497),(427,837755302798901281),(428,8006792242784579420295),(430,139102717714577),(431,1245298),(434,91282385720906767338438703),(438,34759974995184208725999622),(440,1139543212312625357),(441,7261682063565781206096727329161263),(444,139102717730961),(445,563012079787958289),(454,4612194957624229470234),(455,1630361895557636173),(456,9335137998014410047640),(457,118208171401249),(458,12618554794363857715222),(460,61479310108601461262201439950154907688),(463,9335115480016474161266),(464,12215115930),(465,9335043405927547117721),(467,139104395944096),(468,963870386419859479),(470,8892389116447922110639),(471,3506238),(472,139104395829363),(473,103366643671187),(474,8080646797816732704966),(479,83566574952471),(480,9335106464570614079602),(481,139102919475354),(483,15235178610),(489,7505070978810781986970028349177906),(491,927827290380050463),(492,1085494517279613073),(496,139102717730973),(497,1085495618737660072),(499,126458199982195),(501,129207046324394),(505,120410819158130),(508,120410684416114),(510,963886882650996851),(511,1103501769634365555),(512,981902380672106611),(515,112443752373284640605503538),(521,139104395919520),(522,9335156004166716096627),(523,6368825186185023938097789209231366),(525,995412626375909526),(528,846820507706706249576388157522),(529,1540279456911474710),(530,1540350375411367958),(531,134705409843314),(532,1139539362612633714),(541,400866551425204248),(543,14161436786),(544,3984978655114472964138),(546,13356005721448724906026),(547,16174522521),(548,13893025949),(552,1558296054712647754),(553,279240771163602966),(554,1558296054712582170),(555,8670987639222432776239),(556,66496823744058005826723980),(557,8154433776309922652310),(560,1657386792527724592),(563,8080637785666051260531),(565,139102113751193),(566,950359589014364275),(567,13490135185),(570,995415928602230991),(573,1139531116543705242),(574,1139543211574403187),(575,139103053766684),(576,626467482244355672005166751859),(577,8855148809893817745441),(579,121510599254173),(581,936862532618076299),(582,9335137985368885264541),(583,1135028616763613340),(584,856725234659007280464064102416),(585,1139542662825287794),(586,87421711687819),(587,8539201487027624505849935621881896),(588,12618090908207934595091),(589,16979796113),(590,3383358),(591,139102717739165),(592,1139540460647653546),(594,132502963617937),(604,15436898419),(605,1711436585126035516),(607,16443531378),(609,14698094737),(610,1612416773058781222),(612,626468692793542809965913432179),(618,124807925784691),(621,1612416773058781282),(624,5132021622707154713156036282540147),(625,32342566113845914806902846),(627,1085488470704095408),(630,1657386792527921200),(631,16443400306),(634,940939013525403961419945697309),(635,1657386792259289136),(638,1103499570611110003),(641,134704738500723),(643,3210012722241076453402),(649,396364600662482975),(651,9334894770645156020338),(652,10551929455767118389273),(654,1139540462795399282),(655,9335137989766931775669),(656,70730683775565798407626890),(657,8633923006042299809964),(658,72544293987523164351414387),(660,68312389427989571186147442),(661,623994324019996184319509495980),(663,940939013525403965817992208413),(664,579422437386274564424498511987),(665,129206845038727),(666,8117553800061971415155),(667,1058466323318284403),(668,1139540462862540915),(672,38884604653131658757797180162354438282),(673,86865445519392),(675,1761439),(676,3383355),(680,1080950781651591198),(682,6899902034917157068915),(683,1103511663695790195),(684,4243233078742872473638),(685,6936818041062712983666),(686,10671571097),(687,1139543209493766259),(688,1139540460714754163),(692,76473413581726354863652979),(694,32989308665882),(695,986405980031524979),(697,138554908549235),(698,279249568330498086),(699,1058470167984726155),(700,130307833176253),(701,1053969871657287846),(702,34760565381070958293868591),(703,517946946456313882),(707,6936818041063652671602),(709,851280397144834163),(710,414381199000584218),(711,16174932128),(712,208915598639157),(713,842273747041992818),(715,720663361822539914),(716,579422134970316159343226077299),(721,1103481976277581939),(722,2170366398229017461856369264246802),(723,1441231049622675488),(724,3800425643785434152982),(725,7018293144695921463842028973703194),(726,6899902032168378056819),(727,9334894774494520754291),(728,11806479219253095694365),(729,213856219643910),(730,1035945575932575878),(731,9298240005716868702286),(732,213308745809960),(733,510086307623423279368828608538),(734,222652312666118),(735,224851335921670),(736,224853617901608),(737,3449143),(738,3481969),(739,3514655),(740,3547451),(741,8855220860884745682976),(742,50031738830877),(743,111829881506892948957519927),(744,70730646913613844503167147),(745,481917599077490714),(746,37781108803955435071840278),(748,8633787858466026315806),(749,596757829582484924594896044208),(750,481918149437284378),(751,1657386792527724591),(752,220455571390504),(753,3187043),(754,1058466873409659027),(755,85771570913311),(756,164380478373928),(757,1103484175300837491),(758,3121214),(760,3481903),(761,3547439),(762,579418204780369403677260562474),(763,70730646877534465519370282),(765,3416379),(766,3547447),(767,102815075917963),(768,569518308771681508285745709098),(769,102814874558598),(770,129204025663563),(771,3539006),(773,10671570967),(774,111225344855151380770717740),(776,3547457),(777,3318087),(779,13824811039),(780,130307833077937),(781,120906233110587044828446770),(782,224306009833544),(783,4243233054552609906714),(784,11584825526706189361181),(787,7018293144695921571928420030791706),(788,14698143901),(789,16980033681),(790,3187027),(792,120960708771993),(793,3449175),(795,3514711),(796,1292580927314640918),(797,3416411),(798,7896026206101379932299),(799,1085488470905446604),(800,3514715),(801,1139545411805708496),(804,896316393150300294),(806,3449191),(807,3481959),(811,14020088508102268911645),(812,3416427),(813,102816552312979),(814,3481963),(815,34088887386144),(819,76171219020333936612597960),(821,32438814482449),(822,127007553347719),(825,3416435),(826,3449203),(827,563012079787966481),(828,3440702),(833,127008023109834),(835,113261375897744),(837,114363102060679),(849,120410483581133),(854,981863889644036127),(861,86871888822305),(863,9298244509318241714383),(865,927828394858102817),(883,9334903784441547784225),(885,1134992876326101023),(886,86441553801710807428620317),(910,639039),(911,7896044219949998620695),(912,132505984000209),(923,76473450479738995382894798),(925,1135020366264647741),(926,8043744286519219970071),(929,1080950781652107297),(941,138550948626493),(951,120409073909917),(956,13893189833),(957,562984041503260701),(958,139100906021032),(960,4243165518152533000218),(962,581900130816564151434351984796),(963,3408030),(964,13893214406),(965,9298244509318241714380),(966,3547423),(967,129205167055014),(968,11142297321521979711530),(970,10469482555),(972,10738720915),(973,87971601784967),(975,120410416398475),(977,10671538321),(978,118209782210714),(979,132503701938349),(980,986376289995866246),(981,1139543212648366288),(982,120407261946010),(983,1139543212648317130),(984,114362699473049),(985,1058470171944542347),(986,1139513522008596634),(988,139104597401805),(989,132505648308384),(990,87421711769734),(991,9663946783),(992,139104395845792),(993,121510733422799),(994,139102113759385),(995,16980353224),(996,14228791503),(997,11812552750),(998,139103053766856),(999,986376289995923603),(1000,102815008759955),(1002,102815008776326),(1003,102815008735371),(1004,500184299868763656465291255862),(1005,118209782218911),(1006,986406526632845459),(1007,716157562165182554),(1008,127005875363889),(1010,12765561280206010277919),(1011,1139532216189714639),(1012,127005875364010),(1014,824246153319104646),(1015,68723436552224),(1016,981871590655082529),(1018,1085453831523016735),(1019,102816149790859),(1020,1139543212312363181),(1022,596758434119240261596547211430),(1023,117111881179281),(1024,8633918497494601515146),(1025,17833685210871661313736710),(1026,1918659564040838266886),(1028,1892438),(1029,481939041164967978),(1031,100616455241779),(1032,8117288054694178029595),(1033,1245239),(1035,128655344123947),(1036,3407934),(1037,986406529787338887),(1038,132505379938511),(1039,100615985512595),(1040,13208332681418425950255),(1041,129207784136843),(1042,129207314800838),(1043,1139543212648317098),(1044,129205167063215),(1045,139104597278781),(1047,1859767),(1048,1139531116342493384),(1050,7933045819780329840787),(1051,481918149437308975),(1053,1139531116678078603),(1056,12685009069),(1057,11745444009),(1058,96218408771723),(1059,1053944579131490459),(1060,11585073225236054728730),(1061,132505044328583),(1062,9335151511563212128465),(1063,235303877877822),(1065,132506722140336),(1066,132505916866767),(1067,1139543211574493391),(1068,14020088508102268911676),(1069,131951059410991),(1070,1139537714150506703),(1071,12215132319),(1072,121510733488343),(1074,96768768565387),(1075,120407194779795),(1078,1085497268005109960),(1080,14564384972),(1081,851282596235452572),(1082,139102180860061),(1083,1085494515534741673),(1084,14832853192),(1085,114363102093451),(1086,129204361674891),(1087,846853145309220564801958363154),(1088,119310971953353),(1090,16174973137),(1091,8855491084563197567006),(1092,117661502800024),(1094,14765596832),(1095,139104060383445),(1097,563012079788089376),(1098,120959769239709),(1099,927828394321231905),(1100,10671571089),(1101,139104597270716),(1102,819734300642893855),(1103,8634062630277010899082),(1104,86441406115155582617075737),(1106,9335151511563212128460),(1107,1859799),(1108,8634067138824709456076),(1109,100615985512586),(1111,1135037413930541228),(1112,13356005721448725102666),(1113,14564294809),(1114,104576695564619044209549341),(1115,9298244509318241820880),(1116,139102180843673),(1117,1139539913509396685),(1120,16174932170),(1121,1139543212648112304),(1124,10671570977),(1125,16174932166),(1126,113813010128967),(1128,10671562887),(1129,9335137998015349202993),(1130,87971601817739),(1131,1425471),(1132,14497218593),(1133,129207314825421),(1134,3473470),(1135,100616052662425),(1136,1058466323251216591),(1138,1058449279075737739),(1141,139104597409992),(1142,100615985488010),(1144,132505916383377),(1146,118208238706823),(1147,186368428949510),(1150,103367400792108542871592982),(1151,981863889644036125),(1154,3506223),(1155,130306356666570),(1156,76171182131347190535807180),(1157,10738720791),(1158,9298194903193631940710),(1160,100616052662407),(1161,534850549461060152197859377286),(1162,76472675635408810423017624),(1163,1441214007192444960),(1164,12765709898993713274909),(1165,1139543212648267957),(1167,76473450484245341574242449),(1170,132506990485703),(1171,132506990485680),(1172,1819522973028483112),(1173,130305953980587),(1174,168229171781655),(1176,9664061471),(1177,131952805019697),(1180,1035945575932190859),(1182,1139543212648243401),(1183,1085497267132694729),(1184,8670902060383414247575),(1188,130306826453197),(1189,132505916858528),(1190,1135039612953878729),(1191,100617260548135),(1193,70730646931628243616350342),(1194,132506654728361),(1195,1085496717980852429),(1196,1441220604195110944),(1200,10671538209),(1201,1085484072120484009),(1202,120410416431258),(1205,129207314809039),(1208,1040445877025063113),(1209,224857711607857),(1210,128108608487631),(1212,9335137989218182783180),(1213,1010267277411767919088937746472),(1215,1139543212648243404),(1217,111611168940171),(1218,86441553801713007995387935),(1219,1135039612953682121),(1220,132505044304017),(1221,127007486197895),(1222,11409866798),(1223,824246153520504977),(1224,32438814507037),(1226,114363102470279),(1227,12618090910408166268950),(1228,68723436568618),(1229,522480785270915134),(1230,8634062628076712550547),(1231,1080994218401956011),(1233,1499222),(1234,13892788369),(1235,6936818045462168944774),(1236,1058448728716075162),(1238,1360149213027319846),(1239,927841589400092719),(1240,213308745850927),(1241,1824007878944710662),(1242,14832697501),(1243,222104838873135),(1244,102816485294234),(1245,1441185969645944864),(1246,927841588460568607),(1247,132502896590993),(1249,1085495618804785327),(1250,981904030141407378),(1251,1035927981598785670),(1252,132505379922118),(1253,109413152407687),(1256,132502896558225),(1257,10671595674),(1258,12550660253),(1259,1053962173465280650),(1260,10671562902),(1261,71032730812578761746538634),(1262,120960171901073),(1264,109413622153383),(1266,9335137998015349252265),(1267,1441283826180808736),(1268,103366643761299),(1272,98416425255046),(1273,50179614501320403205255507223513284614),(1274,128657693171867),(1276,968361891486474387),(1277,1666447868322136114),(1278,1080950782457413665),(1279,126456051392551),(1280,76171182131347188388020378),(1282,963870386017198219),(1285,1058472370632253579),(1286,1049465171377447046),(1287,1035947225669755014),(1289,6899906538517589876886),(1292,113260302041135),(1293,569517103203583678677785837703),(1294,12617969311018801094687),(1295,129207314800785),(1296,164378196393990),(1297,851283145722814619),(1299,995415378779332754),(1301,9298244509318241452204),(1302,102816082665626),(1303,837765749569536138),(1307,9335151511563211866284),(1308,96768768680071),(1309,127005338452103),(1310,102815075917958),(1311,91819959640199),(1312,1491007),(1313,1058470170803527855),(1314,1058448728514551943),(1315,1135026966354985116),(1317,9298244509318174343337),(1318,127005405601927),(1319,14228791441),(1320,96768768532615),(1321,132503232192687),(1322,139104060244156),(1323,132505916866772),(1324,1139544862318485692),(1326,990912328639144093),(1327,13355929156955920621615),(1328,13893189777),(1329,131957033410728),(1330,76171219020333935337275560),(1332,986375739971616902),(1333,129204428857483),(1334,132504641339545),(1335,132505178193967),(1336,1053962173465305226),(1337,6899906538517657018518),(1338,118211460300960),(1340,129207314800794),(1341,130305752514731),(1342,11585118260681968443421),(1343,11812593703),(1344,9298194954321929101383),(1345,824246703410618515),(1346,70730646931632093517660294),(1348,842269349062525062),(1349,120960239345863),(1352,824256600089026695),(1353,842273747041992855),(1354,109412029908202684592807978),(1355,1035945026109628550),(1356,8043492070650799120522),(1357,102816619421843),(1358,139104060399804),(1359,1062978719843836079),(1360,842273747646120104),(1361,119857237434461),(1362,65893947393870761792094364),(1371,9298240006267967332527),(1372,100617059377297),(1373,1892466),(1374,132506722099376),(1376,1139513522210095258),(1377,8486430115490425069607),(1379,1035945575932575883),(1381,8633913996085943459883),(1385,1085495067438088337),(1386,233104854622267),(1387,129205167055017),(1389,132502896582791),(1392,1294399),(1393,87971601784979),(1395,1035914785915191329),(1398,6126025544605040431963892701560870),(1400,132506923524303),(1401,86871888756769),(1403,1085496716705767594),(1404,1085496717511073962),(1405,118761148645521),(1409,85771570913305),(1411,8634058125025498710151),(1412,70730646931628243549544618),(1414,14698537165),(1415,1067482319001608397),(1416,119311039062169),(1418,9335137990317962666160),(1419,120960776306895),(1422,10671595670),(1423,14765203601),(1425,1139543212648104124),(1429,222654258995218),(1433,132505916407953),(1434,132505916399761),(1438,100615985504289),(1441,4612095878432226017311),(1442,13429788193594314154028),(1443,234214121812516882),(1446,9298001285247925452954),(1447,11812519982),(1448,401447),(1450,62126433886240),(1455,104576695600647841765384221),(1456,1491096),(1457,963884682889658520),(1458,846820508149126327687409426454),(1459,139104126632042),(1460,72543445311192783310225552),(1461,9664077871),(1467,1049465170840576134),(1468,9298244509318241558704),(1469,1035914782559559727),(1470,128655343083563),(1471,1134993977180651599),(1472,1058470170803527819),(1474,96768432398353),(1476,13825605663),(1478,986388934446801043),(1481,963884683359420568),(1483,139102919458976),(1484,842273747645841542),(1486,8671005662968670707846),(1487,842260551895761030),(1488,716158662213771398),(1490,1085468127255675049),(1494,100615985512583),(1496,990912328974688403),(1498,986407629835854027),(1500,11140472878),(1504,1053957225595887754),(1509,8671005645374336917638),(1512,12765664862997775466522),(1513,128650578813027),(1514,995415378242396298),(1518,1099002567986659442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567298,get4 s2567298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158e0af80910785 0x136429e81c114c5 0x15020e0c66d0686 0x2a2410085210ac6) (w 0x8a411384e10382 0x160c24084c90632 0x6ac0e044818e12 0xeb455b41c1949a)) (q (w 0x1e3c51d864909a6 0x221d6c58303c6 0x160c10084c98cb6 0x7061d683190382) (w 0x1322100c32f075d 0x89c3fb832f8356 0x30c5cf815a875b 0x2d840b089610fa2))) (q (q (w 0xeb61d6822b0cbe 0xeb2264ca4105ae 0x28ec00443ad9482 0xece0f188e50766) (w 0xcbc3eb81230c79 0x30c0bc8a3c865f 0xdbc3a944e196c2 0x1d8c0a3873b06df)) (q (w 0x3dc093811302c2 0x206431d815f02ba 0xecc520874709c2 0xeb419782270456) (w 0x44e24081c10992 0x39a093c7090b06 0x17b442c414788e2 0xcbe287819c8383)))) (q (q (q (w 0x7521d6c0a512c1 0x11e452e41d583ee 0x120612a89988767 0x4fe174813f0801) (w 0x50e0b0814315e5 0x1dc38483cb1261 0x36c000868b104a 0x36e21987010122)) (q (w 0x24406d80c90011 0x132620082e881b7 0x36e21980db0122 0x1e7c04884330991) (w 0x1c7410040db81b6 0x1d1c19283df0756 0x36e06d8431014a 0x12b61e581830959))) (q (q (w 0x1a2c3e483e707e5 0x138606d809101c6 0x9dc3848b4d0049 0x6340df88a50e02) (w 0x13c427e816102fe 0xf2c1e4845f094e 0x2aec1e287c31622 0x19b41dd87890af6)) (q (w 0x2941d5871d09c2 0x74412801b01ba 0x9606d809101c6 0x11441cb84dd0875) (w 0x190423084f70846 0x12741d786690c6e 0x1be437e86f70aa2 0x5fc0ee439787be))))) (q (q (q (q (w 0x4cc028814301ea 0x29441148a4503fe 0xc05283ab0e3a 0x1c2200ac0150036) (w 0xebc2e380151262 0x1a2c1de83970822 0xdac19083891576 0x38c00e80030776)) (q (w 0x289c20083fb0806 0x3940128091138a 0x29406d874701ba 0x271442a83ab0e3a) (w 0x560488025144e 0x544e28a270959 0x36c04880dd004a 0x1f241da40158866))) (q (q (w 0x217c253401b87de 0x1f2420680150816 0x12a443c89c4804b 0x37c0bc87b10956) (w 0x10c41dc40518122 0x54012868b00a2 0x1461fe82e8804b 0x35404884a3081a)) (q (w 0x14206dc015004a 0x35404880db0816 0x1d6a028c015004a 0xb5c23d8009027e) (w 0x13241d5871d0b96 0x102c253817702c2 0x29e420040db881a 0xf2c06d40dd85d2)))) (q (q (q (w 0x7ba06dc7c90792 0x24cc11381d90352 0x1d6c32f40df8456 0x16d41bf84010926) (w 0x5dc0b083ab0e3a 0x374206840b094e 0x37c2c18009027e 0x37406d8009027e)) (q (w 0x102c20684a702aa 0x1441e587c90792 0x24401280d101aa 0x5cc46a4015802a) (w 0x1460e182e4804b 0x101404288f707d9 0x19c19585a90402 0x2562048c453006e))) (q (q (w 0x21b206ac2df04ae 0x2c3c28240db924a 0x295a06ec37d1212 0x37e18f8477127a) (w 0x1882071c85d0945 0x111c1ee40f585ba 0x126c3e283a30952 0x2b0a099c489111a)) (q (w 0x2b5c0e8413f96f6 0x7c4112414383c6 0x99a0d4c6bb02ab 0x17f4188829b006e) (w 0x144c3a341d18f1a 0x279a0ecc325067e 0x7fe182849d0c1e 0x16c439489d50dd1)))))) (q (q (q (q (q (w 0x2d8424d87711126 0x1ac380805d0d6e 0xc1639c849d0c1e 0xcfe03480630b65) (w 0x246a182c3050ed1 0x79c41343978e6e 0x235c50981ce8747 0x2b845398ae102be)) (q (w 0x2a4a1dac8d7039e 0x73c46b8a9b1512 0x1f541da8ae101a2 0x73c57083b501a2) (w 0xed6495828c839f 0x73e18181cf0e31 0x73c3034303875e 0xfb60e7849c875f))) (q (q (w 0x3ba0a6c3970299 0x3be04e844302fe 0x120c0b284c30d65 0x15d20b2c6e50dfa) (w 0x13a1fdc1cf168e 0x2f44ec402d805a 0xff60e78780809f 0x5a4366817d0e85)) (q (w 0x29d424284a88803 0x10160e785068807 0x26ea205c1cf08a5 0x73c0a9440d839e) (w 0xa6e0e7829a82a7 0x2282208c1cf0ef5 0x73c33c4423839e 0x10ee0e788188863)))) (q (q (q (w 0x1562228c1cf11b9 0x73c4cd4453839e 0x11ee0e78aec88bf 0x197a241c1cf13e5) (w 0x73c2ba4485839e 0x12b60e7858c893b 0x16a20eec1cf03b9 0x73c0a844c9839e)) (q (w 0x4160e7810482a3 0x202a19bc1cf066d 0x73c22044e1839e 0x13de0e7884e8883) (w 0x16ea271c1cf09c5 0x73c2e54505839e 0x2d60e780b48a0f 0x3a102c1cf0409))) (q (q (w 0x73c126400f839e 0x6de0e781b6849b 0xcba193c1cf064d 0x73c100432f839e) (w 0x1d60e780748403 0x6720e0c1cf0381 0x73c300419d839e 0x14860e785f48a27)) (q (w 0x742048c1cf0121 0x73c18241d1839e 0xc1631d843a839f 0xfb430745419232) (w 0x44e2a381128aa3 0xdfc001841f0b69 0x158e3fa8af28ab3 0x15662c185591345))))) (q (q (q (q (w 0x25922bac0f905c9 0xdfc563458d86fe 0x16ee11584848b53 0x1ada2e5c75b0909) (w 0x6ba2f6c485047a 0x4d445389650f66 0x15641bf80030d06 0x135c4228964835f)) (q (w 0xc0d785b50776 0x18e418841af86fe 0xfac50544d78172 0xfae2c6804506fe) (w 0x24e22fac37f1181 0xdd2300c58d04b6 0x297c27086250a22 0x1c5c565870b0b7e))) (q (q (w 0x2e405982a10e2a 0x1c6a059c43b0cb2 0x46c07b830b1076 0x163409583af0b92) (w 0x6bc38483eb0ab2 0x137419984528617 0x1c8c1b981990b7e 0x1d92199c61f0e4e)) (q (w 0x1b8c12f8a7d1076 0xc2c05883330e4a 0x193400680b30e8e 0xebc218840b0b92) (w 0xd422683ab0c02 0x6bc384811b01ee 0x163409583eb0bea 0x3443f40b38ab2)))) (q (q (q (w 0x16e4401862d0662 0x7e431b82310e8e 0x127412d827f04ba 0x187c18085dd0606) (w 0x1bc437e81cd0332 0x113437786fb0df2 0x8c6130829a83f3 0x1c9403281990666)) (q (w 0xebc2fe82750e46 0x107c0a784310c9a 0x2cc38c86010b52 0xeac1f585f503f2) (w 0x6bc3848559006a 0x1634092812b01ee 0x1641e586a6806b 0xedc09580f704ea))) (q (q (w 0x1c6405c81af0e12 0xdfc01a86830e8e 0xd2059c5590b1a 0x27ec41841f99576) (w 0x19d43d98703095e 0x97c21886fb071a 0x2cc36a86f10c3e 0x1c642fa816503f2)) (q (w 0x46c07b81af0e12 0xdfc3bc81250256 0x10ea059c5590b1a 0xf7c47041658ce6) (w 0x12bc48381650aa6 0x97c37d87b30a12 0x3dc0d787090c3e 0xdfc2ac86ef008a))))))) (q (q (q (q (q (q (w 0x163409581250de2 0xb920b2c0351576 0x135c565870b1056 0x20c43e683df09fa) (w 0x3dc0d78709000e 0x2cc1dd83250ef2 0xd4341874702ca 0x4ac0fc855906fe)) (q (w 0xb8c17241f98b1a 0x2b2c36b870b0e36 0x6bc0fc84050e12 0x2cc095811b01ee) (w 0xd4341874702ca 0x2ce2ac858d06fe 0xeec05984d10f65 0x2201ac37f006a))) (q (q (w 0xc0a059c0350bca 0x4443ad411b8c6e 0x5e40fe41118246 0x43608686f482cb) (w 0x6be39484810549 0x1fba0fcc80f057d 0x226c3b8872901c2 0xba42f582850986)) (q (w 0x6b43d1822b054a 0x89c002878f0086 0x8c44441fd834e 0xc741a2802100e2) (w 0x1aec2e540718a56 0x1c429989a50ffe 0x10c0d687a30456 0x89c0028003145e)))) (q (q (q (w 0x1e3c2c2882f0b06 0x1c02038c1fd034e 0xe541f2871f0fca 0x18dc32083250ea6) (w 0x1f1c01383030042 0x1c424d828908d2 0xa942c282e90e8e 0x10c0d687a3031a)) (q (w 0x89c0028003145e 0x9e0d3878f03fa 0x1c61e4853b03d5 0x2d8c0f5c36706b1) (w 0x1e3400741fd8956 0x4e40af83af035e 0xc7418f81eb0e8e 0x7f40b082290386))) (q (q (w 0x89c2c184b900e2 0x9c3c782e90b0a 0xcc50d400f834e 0x2744021818d001e) (w 0x1401385850b06 0x21b2007c1a70f1e 0x4e6460884b0a02 0x27640d7caf30b95)) (q (w 0x2744115800f088e 0x89c25c80710272 0x9c3c782e90b06 0x4e41cb81a70452) (w 0x10c113822900e2 0x9c17485830972 0x3e0d3878f000a 0x21b2038c4771235))))) (q (q (q (q (w 0x128c29a8501127e 0x111c0b281ae8273 0xf541a280210066 0x89c11582290272) (w 0x16142c189d1031a 0x10c007807115e2 0xba40d3878f000a 0xa1c0154033804e)) (q (w 0x4e60d388b3054a 0x4e40fe81610909 0x1c8443c84790eb6 0x3c29b80710066) (w 0x10c01382e90b0a 0x89c115878f000a 0xabc0a4400f834e 0xb6c38186d302a6))) (q (q (w 0x1e3424287290fde 0x89c115800b075e 0x3c06480d1014a 0x1b1a013c1a70f1e) (w 0xb9407b81070f5a 0x5a436086d305be 0x9c35d870102c2 0x32406882290386)) (q (w 0x9e0d3878f001e 0x22340c882f91229 0xfc35d83531572 0x66a019c161044a) (w 0x159453d8753056e 0x167c2d080d90816 0x121416b87290e02 0x43201fc1c30912)))) (q (q (q (w 0xc0c3c6863703ba 0x13f42318043875e 0xb5c2a1410d8b3e 0x4b42c18005021a) (w 0xc5178033007e 0x34406b80c9004e 0x8a4113822b014a 0x4360d3878f001e)) (q (w 0x160c08684770085 0xc5178033007e 0x34406b80c9004e 0x89c115800f014a) (w 0xfe0d3878f0452 0xf1428082d714a9 0xfc1dc83bb0a86 0x74113822b0452))) (q (q (w 0x34406480270066 0xc3c78a2f001e 0xafa007c2e9034e 0x27f200ec2bd007a) (w 0x102a013c6fd0802 0x22019c56d052e 0xc5415e403d947e 0xfe12f83af0b92)) (q (w 0x23f2021c1b70339 0x20a438440c99216 0x436156856a81af 0x200a096c1db0e11) (w 0xafc17281c50396 0xc5415483af0b92 0x6a422188d88273 0x26d4253419b8726)))))) (q (q (q (q (q (w 0x5841128af30886 0x66e0cd83630726 0x66c01181f10d75 0xe4c0d440238726) (w 0x32c22180f28337 0x8e01181610336 0x18c2065c5850e31 0x33c0aa847902c2)) (q (w 0x11cc5278b0281e7 0x1b440b084a70956 0x21841a3820882ab 0x31c3148155087a) (w 0x8c534816102b2 0x31e07981610fba 0x1a9a079c10f08b1 0x26fc384415582e2))) (q (q (w 0x67637587028337 0x6be2a381f10349 0x3ba0dbc1e90ee1 0x1d412d40ef8182) (w 0x1b40b586a7020e 0x1c042a381af018e 0x1c22063c0cb0a8e 0x88438440cb93a2)) (q (w 0x1c220edc22b035f 0xd2422d41dd8492 0x30420d8a4e83d3 0x58425384ab0012) (w 0x22060c4430046 0x8c0608af301de 0x2bec57940238352 0x5840d481b90886)))) (q (q (q (w 0x16142aa86868183 0x96c0d2811903e2 0x8e0608023018e 0x30635b816b0e01) (w 0x22011c5470045 0x12540ba88f513f2 0x6341288072818f 0x3be0ec83b880e7)) (q (w 0x1c220d4cad70e11 0x75c38441d98486 0x7ae516870883af 0x1d4a048c0910e95) (w 0x50c38441fd932e 0x1b0c2648ae68287 0x1dc408287388443 0x89e3a987630e02))) (q (q (w 0x3b438880fb0815 0x8a6521870881f7 0x7f2121c31304ad 0xe6420641fd8c66) (w 0x9465a884528493 0x1c0c37d83e5015d 0x2be37a85d90dee 0x17ec1f6860f01a9)) (q (w 0x261439540d58876 0x1b5a12bc7550e36 0x976076871116be 0x93a130c3110c4d) (w 0x296448f8557031a 0x93e28a855f0572 0xbec20688d30321 0x93e12782d705f2))))) (q (q (q (q (w 0x1c645c4849b077d 0xeac06c858304eb 0xb7c424427f8e52 0x160c142c7190ee2) (w 0x41c13f87870bf6 0x42a13fc14b0e52 0x18ec31b84690872 0x1e1c18184a90956)) (q (w 0x8c3a3856307b6 0x2aec0a5827f02c2 0x3bc38c427f8ea6 0x1ce41e480e30872) (w 0x1ca2077c27f0b06 0x1d1c12b825d130a 0xc0c31d85c70b02 0x52c07785830f0e))) (q (q (w 0x171c4c2880881df 0x41c38c82850c12 0x1d4c0778aba84af 0x1b0c22383d681df) (w 0x111c5c9425d8296 0x158c1e6802302c2 0x9fc12e81630296 0x2dc2dc40ef81de)) (q (w 0xb6c16c80390476 0x15b4180815101b2 0x41c38c876904be 0x3660778768816f) (w 0x3bc2c180b70e51 0x277205bc7530e72 0x1ba2077c4890302 0x8f44c8823b8892)))) (q (q (q (w 0x18ac35b425d8e52 0x364394825704ba 0x2de3a98583016e 0x1d4c394810700e9) (w 0x2de05b85830e32 0x1c2206cc1b90449 0x2dc55d42578fc2 0x3840be86b6816f)) (q (w 0x9e4207820c84bb 0x11f415c88c30646 0x74e51081d2841b 0x16f213cc9e50321) (w 0x1724121427f80ce 0x1da40a883af046a 0x262c05941518e32 0x21e41ec8b888167))) (q (q (w 0x50448d8278850f 0x1b4422386e88283 0x5043b882ab0baa 0x2e412f8709050e) (w 0x1d1c39487190c2e 0x9e62238b608283 0x160c05b85810281 0x1ce40a887288283)) (q (w 0x2aec27985830282 0x21e43e189708283 0x2dc0a0837d0166 0x52c59985628167) (w 0x11e458f414182c2 0x33c2c180c116c2 0x2ce05b80b30296 0xce07c82dd0065)))))))) (q (q (q (q (q (q (q (w 0xe9c20a884d172d 0x253443c415188ee 0xcc4de41418282 0x1ca45b086e90986) (w 0x9e4143c583016e 0x4f414342978b06 0x2cc2c180b702a2 0x1da40db8718827b)) (q (w 0x2cc14b813d050f 0x169209ecabb0b06 0x3d4186827d00fe 0x121437481b501f2) (w 0x172418185c70eb6 0x22cc5b0427d875e 0x1c64019823a852f 0xce2c1813d0e52))) (q (q (w 0xa1a09ec1b70ed1 0x5042c1816102a2 0x2cc019816102a2 0x17da019cabb016e) (w 0xb742ba40b78a26 0x3e423f84648283 0x6541fd41b781ee 0x20dc08180ff04b2)) (q (w 0x1d8c38488170bba 0xd7442a8b8881ff 0x25fc0a086e90912 0x12e441383b10386) (w 0x13ec5a284e08207 0x199433f8407056a 0x19d416c82db0b82 0xf0c3a941958862)))) (q (q (q (w 0x9642d280f7020e 0x117c2a783df04c6 0x13ea11dc4310cea 0x3fa0e4c1c903f6) (w 0xa0c0e485c112f6 0x654242822b0476 0x1d8c258852d0376 0x40c218864d0eba)) (q (w 0x1e1c32c87290ee2 0x15a081c0330296 0x1b4435b8747015a 0x22e42dc818110e2) (w 0xef426f84a90946 0x143428d846109da 0xc4c37484890b42 0xb5c16e82d905b6))) (q (q (w 0x6043d640ad8e52 0x3dc08386e90ea6 0x268c36884230a32 0x90c35b87190936) (w 0x2b42428b55047a 0x171c1f686690e52 0x13cc1d785c90606 0x3401d85bc815b)) (q (w 0xadc15a840b09c2 0x62433f840704c6 0x19d416c82db0b82 0x6dc3a9403b8862) (w 0x169415d87e506d6 0x434131854b0812 0x126c33f86d1080e 0x8f414186b712e6))))) (q (q (q (q (w 0x6ec01d84850476 0x193418186410ee2 0x1d8c25884310cea 0x1da43c38659015a) (w 0x1d7439487710206 0x16f201dc0330296 0x15c05480a700aa 0x1560c485b9047e)) (q (w 0x3c202bc439013d 0x98c0e940a79166 0x85c0f98039001a 0x171c0a0830d01ea) (w 0xe61d785c90606 0xbf2026c1810099 0x1c459188730ff2 0x7cc02a407181be))) (q (q (w 0x171c0838b430582 0xb7c1d785c90606 0x2a615687ef036a 0x1adc02c823700a9) (w 0x2a43a9847911e2 0x1ba422386d1055a 0x1ca43f781b50072 0xec18185c70a5a)) (q (w 0xab402a40a989e6 0x111c13e4055836a 0x3fc10980550da2 0x1e1c2e386590392) (w 0xb7c3f783030962 0x52c3ae87290ec6 0x14b401d85890066 0x287c39c40558152)))) (q (q (q (w 0x41c0a4875300ce 0x1ca42c287470846 0x11a440840a9836a 0x9642c8802d0ada) (w 0x1b4415880bf013a 0x3c53580090152 0x35437487190302 0x224c38484f30072)) (q (w 0xfb4344837b0d6e 0x8e416f81b50456 0xb63b487290fde 0x187426e834f0981) (w 0xcdc193838f0ace 0x1d8c28784b10382 0x193c32e81b5005a 0x2b543f785c70b8a))) (q (q (w 0x1ca43b482df09ee 0xec01980550eba 0x293c4468b62805b 0x122424d81f10302) (w 0x1ca408387528073 0x1eb40bf835e8077 0x1ca407c80f70dd2 0x102a01dc02d0076)) (q (w 0xb41748719010e 0xd6c436402d8076 0x2c5a01dc5150f56 0x1dc38440558f8e) (w 0x21e175848480ef 0x2761e489870ccd 0x2a63ae88fd0ea5 0x6f4370817d15cd)))))) (q (q (q (q (q (w 0x6e407040ad82ce 0x115430284ba817f 0x6940b5825c81bf 0xb6016814b01c3) (w 0x1a9c360849b0e55 0x1ee421388ba81e3 0x11a44ee40f591b6 0x12a444683dc81f3)) (q (w 0xeec4e589c681ff 0x41e53f829a8207 0x41a086c3cd0675 0xa6a083c4310b86) (w 0xdc0cc806504ce 0x5063c685fd02a6 0x211a0a4c3f308c5 0xf60ad8799007a))) (q (q (w 0x1160ad8b09008a 0x119a064c0c90e8d 0x49600381250706 0x1d4a0a9c1e50b2d) (w 0x5fe39487710a5e 0xee1e4803b0771 0x252c24387bb1369 0x67e0cf8708832b)) (q (w 0x1c220dbc1e30e11 0x6ac38441a7834e 0x6ee12387088357 0x1c220dec1e10e11) (w 0x91438441a38346 0x72612087088383 0x1c220e9c21f0e11 0x211c38441e18fee)))) (q (q (q (w 0x796420870883c7 0x1c220f9c87d0e11 0x270c38441fb9086 0x8de4e38708843f) (w 0x1c2211dc5550e11 0x276c38441a18342 0x9061398708847f 0x1c22122c78f0e11)) (q (w 0x2a4438442478fb2 0x976528870884b3 0x1c22131c7e90e11 0x28e438441bf837e) (w 0x9ce161870884cf 0x1c2210ac2130429 0x269c384427d974a 0xa1e2c387088507))) (q (q (w 0x1742156c2131001 0x84c02042af8426 0xad63c287088083 0x1c2215bc8650e11) (w 0x84c13742bb9352 0xafe109852284df 0x1c22160ca9f0e11 0x2b6c38442c392aa)) (q (w 0xb9643b870885c7 0x1c2217cca3b0e11 0x250438442fb9446 0xc06109850685fb) (w 0x94a185ca530e11 0x2c2438442538426 0x4d609a8708861b 0x1c22189ca450e11))))) (q (q (q (q (w 0x145c3844047808e 0xcc65448708864f 0x1c22199c7a70e11 0x44c38443378ab6) (w 0xcee5e587088227 0x1ca007c00f0e11 0x84c12740738426 0x43608687088427)) (q (w 0x1c22083c1070e11 0xf4384415382a6 0x40e0818708807b 0x1d1a022c0450e11) (w 0x64506424f8046 0xd401e401980f6 0x8ac5c2403d808a 0x1ee16b8484808b))) (q (q (w 0x62a1a2c02d0e01 0xe421a3c161093e 0xf840bb8195088e 0x14602880de832b) (w 0x204c42f8ae302a5 0x37e01687010526 0x73e0e7846b16c1 0x223c3e4803900f1)) (q (w 0x21d41de85df0a1a 0x37c0e7818b07c2 0x1da401687010526 0x54a06fc3ed0cd2) (w 0x2d8442f87a3017a 0xb7c3b482930bda 0x23412e8008839f 0x8f435b87a31132)))) (q (q (q (w 0x43c029434f8456 0x54c05e87a302b2 0xa4c0e781611026 0x208412f84b4821f) (w 0x16cc05d80110536 0x93c10280b50bc6 0x27fc4d688930396 0x193406f8771021e)) (q (w 0xebc21885f30bfa 0x1c0439484f30526 0x463b4875d005a 0x12fc42f8a6d11d5) (w 0xb740a6857f16c2 0xec374807101fa 0x13cc1498b67032a 0x1c04008852d0e52))) (q (q (w 0x1443a9403b805a 0x111c0b280fd1546 0xc0c5b086890c82 0x1dc416f829307da) (w 0xb438087290076 0x217c25240118022 0xb7c3f785a70456 0x1460c98b4e8077)) (q (w 0x1b1a038c0a502ad 0x77408640df8372 0x43e0908a78821b 0xaa415382430491) (w 0x183c2e4867501aa 0x97c2a483af0862 0x4425e84f30e52 0x44059870081ab))))))) (q (q (q (q (q (q (w 0x80400981088243 0x192c1d680750536 0x1d4c1f285cf0966 0x93c25e84f30c52) (w 0x10c433a83af0bfa 0x3dc44c401384be 0x4c0c58053050a 0x4414983af0b92)) (q (w 0x4e394812101aa 0x2264502808d0261 0x14e01182090f46 0x9e2037c17300dd) (w 0x23fc36f40758526 0xa9c16d8496811b 0x224c5aa84310552 0x13cc394825f0ed2))) (q (q (w 0x3560098011097a 0x12cc2de83e90aa5 0x16e414d85e3032e 0x3dc0e280710312) (w 0x19d42b682bd003a 0xaa415385fd0b92 0x97c1d78431062a 0x1c0406a824f0e52)) (q (w 0x4405984bd09e6 0xde42d3401d8026 0xec4374897f05ba 0x1c0401d87710426) (w 0xa4c39485490c1e 0x7400980110166 0x1f040bd82528077 0x65c14d40718792)))) (q (q (q (w 0x111c07e40bb8176 0x204c380813902ca 0x2cc1d785fd0176 0x93c00e80130022) (w 0x2aec394825f0076 0x235400440118022 0x76008813c8027 0x21c201dc0110ec5)) (q (w 0x5ec1bc840307a2 0xaa42f0861a8167 0x97c21886750962 0x15fa05dc2db05b2) (w 0x441d785c903da 0x1d7405d80d584be 0x52c39485890076 0x7600e803b868a))) (q (q (w 0x1ba201fc1cd007d 0x204c38082dd00de 0x1ca4019c03301aa 0x19a4306401d803a) (w 0x2d541f682a705d6 0x1f3c3d440bb846a 0x2206ac1790f36 0x5e445983a501e6)) (q (w 0x941f088750912 0xb438081790f36 0x3ce3ca85ec804b 0x1ca4012849b0ed2) (w 0x4409e829316c2 0x293c5cb8052804b 0xe60b0849b0072 0x426358816f0dc5))))) (q (q (q (q (w 0x48635784e30d51 0x5bc36d84e30dc1 0x12a2090c24f0242 0xef43d881318f8e) (w 0x1bc04681090242 0x1be55d816101aa 0x8245b484891129 0xe4037802302c2)) (q (w 0x7455d803d0926 0xd1401281610022 0xe6008813d0526 0x18aa01ec98314c1) (w 0x6e450c406f8526 0x82206ac1a5044a 0x1e4235842910ea 0x9400e806f01aa))) (q (q (w 0x4409e80390022 0x11f44bc88a8803b 0x641dc402588ee 0x22ca00ccad3079a) (w 0x5e4209824b079e 0x1ca4019803a8073 0x272430c851c8067 0x263418689e10772)) (q (w 0xa4c0f787cb03f6 0x96c55d818f0022 0x242c212403b803a 0x204a06ac17707c2) (w 0x1ba44c8822b0072 0x1d7439c832b01aa 0x1d1c18186370e52 0xd1455d803b04b6)))) (q (q (q (w 0x4c201cc01d0066 0x29b40848121077a 0xa4c029849b011a 0x740b083a70022) (w 0x1ce419580d480a7 0xc0c31b80530eba 0x93c3808abb0076 0xce01680330072)) (q (w 0x1a44d882d9082d 0x2d439c833f00c6 0x31c0ba87470032 0x8b4115829313fe) (w 0xd9411986b7045e 0xebc2e485fd0be6 0x445be8729003a 0x6401f8aba8033))) (q (q (w 0x1bc2d340198316 0x183c03a86e905ba 0x74019872907da 0x2cd40aa86c08073) (w 0x3c201dc489088e 0xec36c816d02de 0x643b1403b8b12 0xcc1a280390076)) (q (w 0x663b8801d0022 0x59437484f50ea5 0x443b186d1088e 0xd1400c82ab003a) (w 0xebc2e483ed0d12 0x4639483030c82 0x661ed81dd0495 0x1b2a00ec44715e5)))))) (q (q (q (q (q (w 0x1c62019c6b102e2 0xee17480398022 0xd447688670011 0x14e00880d2807f) (w 0x16d41b58bd10ea5 0xc0c32085850e8e 0x57c07b800f007e 0xba401c834505fa)) (q (w 0x161401c40638072 0x57c151898c80d3 0x16d454289390092 0xd1403b803f00d2) (w 0xfe02980630072 0x18e1e480830f81 0xdac27c850d01b5 0x1be1e488c10772))) (q (q (w 0x207a03ac3251195 0x1d4c0048bd101ee 0x1d1c50585b506d6 0x190425c82150b0a) (w 0xfc01c83450606 0xc002803080ef 0x85401c834500ee 0x22018c03f0972)) (q (w 0xba203bc035021e 0x274a018c0390062 0x8d44c886e90f7a 0xd1401f87290ed2) (w 0x2364a789ac8107 0x2df43b185d304aa 0x57c07b87290ed2 0xebc2f9808301a2)))) (q (q (q (w 0xe41a28031007e 0xcc01e80088107 0x5840ae88df019a 0xf63de83568067) (w 0x3dc01e83150bb9 0xcc0b088df02b6 0x20c01f802d0e02 0x1c0448880310072)) (q (w 0xb401c808302c2 0xcc42f858e8067 0x123c52b403d868a 0x16141a58a0f063e) (w 0xba41dc817700e2 0xfc03b83c90b1e 0xfe1a2803d0066 0xf4037822305d1))) (q (q (w 0x10ec32c80330e4a 0x1c63ef87ec80df 0x80c1ca80a50915 0x1d1c507885510ae) (w 0xee417483250b0a 0xcc1e4809d1182 0xf401f83030c6e 0xc4037403f868a)) (q (w 0x1de1e4803280df 0x167c28f85030c85 0x27d400f81f905ae 0x1dc1db83b910da) (w 0x57c07b884b05d2 0xfc019834501a2 0xf401883af0b92 0xcc018809d00de))))) (q (q (q (q (w 0x89407786ba803f 0x7a018c1610f8a 0xb745aa401f80a6 0x22019c0ed0dae) (w 0x1c5a01ec495131e 0xce008870b0066 0xd3c35b866b0dd1 0x161439481250c52)) (q (w 0x3ca01fc3450072 0x1dc2029c15102ee 0xfc02986b70cee 0x29a201fc3450e52) (w 0x1e8c44c80d1019a 0xd1401c803f00a7 0x19ac58e86e8807f 0x1ca43d186b7047a))) (q (q (w 0x1de054873880df 0x1a43a3806f014a 0x7c01f83030c6e 0x22201fc769068a) (w 0x225425480c50642 0x5dc23c811501fe 0xe401f82e880d3 0xd12037c033007f)) (q (w 0x20e037805380a6 0x1bc00f80690dd1 0x1ca401f830105ba 0xf2034c083068a) (w 0x1ba401ec17b1222 0x1bc5aa872905ba 0x322041c345007e 0x1cd43ac874f0fb6)))) (q (q (q (w 0x7c18186370106 0x1bc1a2817b00d2 0x1e2034c06f05d2 0xfe034803f003e) (w 0xb400886ef0b06 0x226415b8308805b 0x17b41158b610f46 0x3b436b82dd090a)) (q (w 0x160c008870b0e2e 0x160c019803f005a 0xa8c0f9402d807e 0x1ce2019c7a311da) (w 0xde40a8843916ca 0x78a01fc24f02c2 0x1e8c44c80330546 0xce0088719068a))) (q (q (w 0x115c0048b8d0709 0x58400f88890aee 0x4401687190046 0x58448884b911be) (w 0xd14008802d0e32 0x4438c82e90066 0x584485803e80d3 0xb400f83030c6e)) (q (w 0x17740888008807f 0x574066815b01ee 0x244401f87290ec6 0x44016871902c2) (w 0xba40348033068a 0x4a019c0110e32 0xcc59e8209038e 0x1c641a281611222))))))))) (q (q (q (q (q (q (q (q (w 0x822016c011005a 0x160c016403391be 0x1212016c0110e32 0xf41a2403f84ae) (w 0x5fc0598746807b 0x1d4c07e86e901ce 0x1724320803d0e52 0xfb41d783030d12)) (q (w 0x4438c805308d2 0xf61a2802d166a 0x1134007812500e1 0x14c128876280a7) (w 0x16143ae87470656 0x7c39c866b007e 0x1ba416e803d0d6e 0xb40b28b610c52))) (q (q (w 0x1adc02e8729068a 0xfe01e801f0e72 0x4e54189110025 0x112029c34502ee) (w 0x1ba42e6866b0386 0x1ce4394803900a6 0x1adc01f8753003e 0x4c38c401f807a)) (q (w 0x4e0b083450022 0xb400980190065 0x7c38c8161068a 0x24445d040138022) (w 0x111c36881710d6e 0x1c640b0802d038e 0x461a28011003e 0x1724368816502fd)))) (q (q (q (w 0xebc0b686890c82 0x62c3748549120a 0x7c00980110e52 0x114a008c345005a) (w 0x4e3af87651502 0xacc008c0110075 0xb619d8010803f 0x440db837d0205)) (q (w 0xdf411484b905d2 0x50c00840338022 0xee2d18a368073 0xeec292845d0519) (w 0x242b883411036 0xb240948a370ad2 0xf600881bd03ae 0xfe3ae832f0ee1))) (q (q (w 0x1da2022c02307cd 0x11b444f403f807e 0x444dc82d50476 0x176197870280a7) (w 0x42034c2690021 0x9b4008406f84d6 0x20e178801080e3 0x42044c2ef0021)) (q (w 0x6dc00840a983ce 0x2d618780108167 0x42062c12b0021 0x47400840c78252) (w 0x33609180108193 0x42068c2cb0021 0x47c00840d38232 0x36e08b801081ab))))) (q (q (q (q (w 0x42077c2cd0021 0xb4c00840f185a2 0x3f6167801081e7 0x4207fc2f70021) (w 0x9c4008410385aa 0x43e0eb80108213 0x42088c1bd0021 0xbd40084115858a)) (q (w 0x4661798010822f 0x4208ec2c90021 0x784008411f8faa 0x48e4f480108243) (w 0x42092ca010021 0x17fc00841298476 0x4c611f80108257 0x24b209cc2410021))) (q (q (w 0x914008413d803e 0x52e0f580108287 0x420a6caa10021 0x2a940084153848e) (w 0x55e00f847a82ab 0x420accac10021 0xa0c008415d84e6 0x5b63eb801082cb)) (q (w 0x420b7c6030021 0x2d340084171850e 0x5d6156801082e7 0x420bfcb810021) (w 0xad4008418f8b26 0x65e15d8010832b 0x420dbc99d0021 0x9bc00841bd9526)))) (q (q (q (w 0x71e2508010838b 0x420e5c2bf0021 0x35c00841cd8582 0x6a60d4801081af) (w 0x42047c08f0021 0x149400841cf843a 0x7865d8801083af 0x420f1c77d0021)) (q (w 0x16b400841e785f6 0x77e0ef801083d7 0x420f6c5290021 0x26c00841ef8b5e) (w 0x7ce3b780108137 0x420fcc6e70021 0x40084135826a 0x80e18980108003))) (q (q (w 0x42102c9b90021 0xc9c0084047808e 0x84e19880108413 0x420eac01f03a9) (w 0xcdc00842158666 0x88e1d98010843b 0x42089c1130021 0x2e640084127824e)) (q (w 0x4ce09980108453 0x420e8c01f03a1 0x1ed400842338746 0x7e00f81408023) (w 0x154a0a0c1fb0321 0x2c403f80810542 0x8140a5814080ff 0x2d41fc81ec8103)))))) (q (q (q (q (q (w 0x11143b8414b8426 0x70413341ed8ec6 0x8ee2c2800083f7 0x119211ecbb90909) (w 0x6441c381bb162a 0x444059808308fa 0x9061718190847f 0x774121cb890e01)) (q (w 0x212c3518322848b 0xc1c5ee4247903a 0xb8c123819107e6 0x9265e9875c848f) (w 0x40c16b85bb03cd 0x184420641e781de 0x94618587ca8497 0x15a2129c1e700e2))) (q (q (w 0x97e08a825780de 0x1c6a134cb07169d 0x3c2135c713065e 0x96c542426d85ae) (w 0x1d8a138c26904df 0x9ce0f6873906de 0x1c4c3888a950e19 0x1d3c54a873484f3)) (q (w 0x208c09842838eb2 0x3ae10180ea850b 0x102c3208bd10e79 0x4c2143c7470606) (w 0x17da098c2850252 0x244397429b8b6e 0x14540e381408123 0x12e409842ab8166)))) (q (q (q (w 0xab604181408263 0x824108884b0919 0x6fc132420981fe 0xace11582119456) (w 0xad635f84db0771 0x45e0c8811702b9 0x57604481190321 0x11d215bc1111155)) (q (w 0x84c1f381e10f86 0x1f0c23141e1846e 0x2ed41a083b90036 0x7860f083e712ca) (w 0x2cc10983f7113d 0x8dc01c8052846f 0x14e0f083e70252 0x8de23b83b508c9))) (q (q (w 0xfe0e1803f0ec5 0x166444f83ef046e 0x78409481eb0166 0x8215dc053000a) (w 0x22dc493836903a6 0x221452b8879115e 0x10cc215842f0576 0x227c1f78237021e)) (q (w 0x7ac09480b30b32 0x860f08053000a 0x14e3e489950645 0x14a094c4730291) (w 0x20425b814b161a 0xce09480350066 0x204094c1110295 0x5260108039096e))))) (q (q (q (q (w 0x52e2328bc10945 0x10e412e802b16c1 0x1d1c18186370842 0x52c43c80a30b76) (w 0xc0c31b84210872 0xf7c00280fd05ae 0x1d1c01c8003113e 0x840a4803304b6)) (q (w 0x524001889f087e 0xe01080330072 0x168420e81150131 0x2c5c19081d7114a) (w 0x1f1c2178435085a 0xf9c0888a710636 0x15a2010c0030072 0x1f9c31f402b822a))) (q (q (w 0xc6a019c3c90762 0xcc01082130682 0x86001803907ce 0xb5c051c62b0bd9) (w 0x1da412f814981fa 0x2d841a4883483c3 0x6ec4b1831f07e2 0xf9c1d881590322)) (q (w 0xe4087821303c2 0x10dc54b896283d7 0x25c4f881910616 0xf9c43881eb00de) (w 0xe410981e10762 0x1da20f0c111021e 0x162c01d41498292 0x56412041498292)))) (q (q (q (w 0x2dc3b141eb821e 0x168c2ce82378a1a 0x140a481eb0b16 0xc01c802103c2) (w 0x1bea010c10f0386 0x1d3202ec6f900ba 0x5263a58755065e 0x78601c8021007d)) (q (w 0x7ae3a383a90729 0x8401c809d03c1 0x90654a890c83c3 0xa0a0a4c1490e9d) (w 0x5243b180b70482 0x114432e81c30536 0x2a5437b40b78072 0x90637c86fb0de6))) (q (q (w 0x3a42088a950ea9 0x1d8c22387390dd2 0x114432e8b61090a 0x840f080b70566) (w 0xc01c81c3021e 0x2cc13840218102 0x54c29040b78222 0x8400180b681d3)) (q (w 0x168416b824a816f 0xedc02987c7073a 0x2dc1158a71150a 0x124c0888003075e) (w 0x8412d80b30852 0xb5c0518768816f 0x1c40ac40a3843a 0x64413380a282a7))))))) (q (q (q (q (q (q (w 0x28e087802102a6 0x1c0405181c11711 0x840a98191016e 0x8413740a3821e) (w 0x2de00180b30222 0x18bc43f844f03d9 0x80401b80850b7e 0x18dc2e380b90622)) (q (w 0xde228865d0606 0x1b5c38d82ed0819 0xdc3b4408581da 0x1d1c0428701006f) (w 0xc6c11583250682 0x8405b800b04d2 0xfb430781110386 0x2de05980030146))) (q (q (w 0x2e40e880670e71 0x3a438d405180a2 0x8412d40678e22 0x1d1c02883ae81d3) (w 0x84074876900ce 0x2dc1c580a30386 0x19e08880b30006 0x1bcc37b88870881)) (q (w 0x872074c6fb0e06 0xa9c49441d180f6 0x2a044d982a9081a 0x2e418880370122) (w 0x744005825b0e8e 0x3a4033822b010a 0xc0c30785c7016e 0x8400180a307da)))) (q (q (q (w 0x176a005c0b30386 0x26f201bcabd09d6 0x14407d83a90936 0x6ec12d8747075e) (w 0x6440dd80370e02 0x43c059800302a6 0xe010800b04b6 0x8ac0dd807b02e1)) (q (w 0x43c00580030422 0x1c32001c0210166 0x1c5436b871b116a 0x202005c71101da) (w 0xca40eb40038006 0x2cc23b85a1007a 0x9ac38b4021823a 0x6c21b40378e2a))) (q (q (w 0xefc3a384430682 0x171c20580a50622 0x17437e401b8606 0x8401b801b007b) (w 0xc07b80c70426 0x152010c0b30386 0x2cc4eb8a71085a 0x15a42b883e70222)) (q (w 0xc08e810f146e 0xfa010c0210166 0x86010803f8166 0xf9c019c0330139) (w 0x1532010c0b30042 0x75c4a483df0492 0x11dc51b85a10aca 0x1aba028c4310cea))))) (q (q (q (q (w 0x2dfc35986b1065e 0x16c1df84c300ab 0xdc14d803d0816 0x914108405180a2) (w 0x1441f3802500bb 0x47408781c301ee 0x9605980210006 0x1c52028c09507fd)) (q (w 0x634017406784f2 0x15a424d828f00a2 0x7a2017c443146e 0x7c458f846f06a2) (w 0x16c02a80518886 0x9843a3802f0536 0x29418186410b8e 0x3dc2058067077e))) (q (q (w 0xbe228865d0482 0xd2418f824510a5 0xec404a883516ee 0x111c02e8351025e) (w 0x1d1c03383bf005e 0x9412082610816 0x11442e386410cba 0x44408e80210606)) (q (w 0x3dc0e180b3021e 0x2e22010c0470006 0x102c38c83bf0986 0x1c04001802101ee) (w 0x1c0413a840a804b 0xbe010800301ee 0x2941df80511711 0x984005840b0e8e)))) (q (q (q (w 0x19042e3800301ee 0x9401081310606 0x11a010c701005e 0x267c2d040258166) (w 0x2a12017c477161a 0x3dc18880ed06a2 0x1c04028c747026a 0x171c08e825b005e)) (q (w 0xc44042402f8606 0x64413387010456 0x14c1f98bdd060e 0x96c58682130e8e) (w 0x43c25b80f7018e 0xebc30883030b8e 0x84012802f01a2 0x96c028402f8006))) (q (q (w 0xbc38083030b8e 0xbe01280030042 0x43c06382470425 0x190c492405181a2) (w 0x4bc459834b0272 0x8241b8818506a2 0x27412d83c90f82 0x4341e480510772)) (q (w 0x84001811d005e 0xbe01284b7026a 0x11dc19188810781 0x212028c4930852) (w 0x1c041d7801b0c22 0x14403d80ef016a 0x3dc3e58b0d0456 0xbc09a80210006)))))) (q (q (q (q (q (w 0xbc012830d004a 0x6e010802f04a6 0x11841de82970945 0x226a017c24b0ce2) (w 0xba028c0ef0126 0xe7c286805105ae 0x8423b80f50ed2 0xc05987cb0456)) (q (w 0x2d840c180ea805f 0x6b41458143002e 0x642028c20705fe 0x1c45c4812d0382) (w 0x1c04059805101de 0x31c3e5802f0012 0x8400180c9018a 0x78a017c01b0166))) (q (q (w 0x841e380ef0352 0xc01782850166 0x8412d402f8036 0x14e202874680a3) (w 0x1c0202ac5510109 0x35c115805500a6 0xc07b802f00a2 0x12a44598184805f)) (q (w 0x73422e853b0946 0x77457c80c90a16 0x50a029c0b30f96 0x29c5b04017802e) (w 0x3bc101828b002e 0x14c1e380090322 0x31c3e58af90376 0x8540598003018a)))) (q (q (q (w 0xb200bc021005e 0x6ec0c8808906a2 0xa141e380d701de 0x2cc0178215002e) (w 0x5e00d80210006 0x141420584c30751 0xbe3a380f7005b 0xba016c02d0e8d)) (q (w 0xc010801b04b6 0xb438040218e02 0xea424d800a805b 0x171c282840b0622) (w 0xbe3a383030c82 0x3dc00d80210e02 0xe02880170006 0x69200bc0c90349))) (q (q (w 0x86001801b817e 0x892028c1050ebd 0x660b08019003a 0x4cc07f804d0449) (w 0x10e4110401d82c2 0x1efc127809f02fa 0x69438c824f0172 0x84c0fd8190809b)) (q (w 0x1343804053821e 0x1bca001c0030042 0x1d5a010c6f9015e 0x52414d88fd00a2) (w 0x1463058076809b 0x47a02ec3a10005 0xc033c1790f36 0x244a001c05d16c2))))) (q (q (q (q (w 0x4bc251808b091e 0x6e445989a51532 0x314004405d8792 0xc0078071818e) (w 0x12e4174400f8072 0x94001800f050a 0x54152400f8072 0x5940ae8223033e)) (q (w 0xc11d80350452 0xf0c1fa828c802b 0x4dc545402588ee 0x1f2419189650772) (w 0x84c586809907ea 0xa2c01a82290206 0xe6001823b02ca 0xc01c82a3169d))) (q (q (w 0x940b984850456 0x2c344cf816505ae 0xd411481030426 0x5400182e90476) (w 0x1eb40b14015801e 0x9400a803d02c2 0x70c1098b0d133e 0x3c01a82290206)) (q (w 0x5600182e90476 0x1214115812112a5 0x3c11d816505ae 0x5600d8003002a) (w 0x45c1fa81bb12c5 0x84c04e83c30106 0x5941148103161a 0xe6001823b006a)))) (q (q (q (w 0x2a14001803305d1 0xce001823b0222 0x76401ec14d0205 0xcc13e83e30a8a) (w 0x541e480030072 0x16140014015801e 0x166c29c84ee8073 0x11dc232814b1256)) (q (w 0xac203dc111113e 0x112c0a5409181ca 0x195c3b1409390f2 0x14c423487470026) (w 0x9ec0488093063a 0x67c0ae81910dd2 0x6d411c82a50326 0x1a243b48293090a))) (q (q (w 0x8a4087803907da 0x227c10983f5036e 0xc0b282d70222 0x4e25b812900f6) (w 0x1ee0b081f3019d 0x4e00780150026 0x4c002859905d1 0x5401c80030222)) (q (w 0x422002c081001e 0x179a009c0690056 0x8f4015c1f90936 0xba4228865d0482) (w 0x4416b8191033e 0xc00980fd02b2 0x70c002800f002a 0x9fc0c44013821e)))))))) (q (q (q (q (q (q (w 0x8e40c8827b0123 0x8f4242819f036a 0xa6c087876900c2 0x132049c2d70386) (w 0xc0c31b824f029e 0x13617481c30126 0x84c12781a70479 0xb5c026807d0202)) (q (w 0x18dc14d814901fa 0xba40e183030c82 0x69c004404d8006 0xba402680208127) (w 0x5400280130072 0x1ada026c00f0006 0x1340a6822903f6 0xba4010829b00b6))) (q (q (w 0x43c08880130072 0xc00780150386 0xac3804013800a 0x76c242402b81fe) (w 0xb5c0a6819f0056 0x4c04d80f10206 0x7240a6402b8006 0x69c11440398382)) (q (w 0x1adc01c8121035e 0x40c12a83d300b6 0x19d401585850042 0x14009818f0862) (w 0x16001800f002a 0x8f2009c09b0079 0x3f40c882d7033e 0x8a200ac10f02b2)))) (q (q (q (w 0x6400a814d05c6 0x4440878003000a 0x67c0e98264802b 0xb5c07e4021821e) (w 0xc2c108402b847a 0x54010802b00d2 0xc0028019021e 0x8ac5324015801e)) (q (w 0x942015c2d7090a 0x4c01580f300d2 0x64007801504fa 0xba2002c003000a) (w 0x2a7429385850652 0x474087800f0006 0x8ec4a94013800a 0x4c088800f0006))) (q (q (w 0x2a6400e840a802b 0x1cb200ec0f7014a 0x1154256834d06da 0x190423487c701ce) (w 0x34205402b8606 0x340b7818a801b 0x69c11b85a10056 0x16143a9801d054a)) (q (w 0x114432e80150482 0x34408881c301ee 0x1408e800f0006 0x4e00182e90026) (w 0x5620580a50549 0xc1748013007d 0x13f411d88a88027 0x31c23b889b0426))))) (q (q (q (q (w 0x1408e800f0006 0x15c42ca84e6803b 0x84c163808b0522 0x67c0d381d30322) (w 0x90420580a5054a 0x7401984510cba 0x70c07b800f0762 0x6408e80d1021e)) (q (w 0x14009858505d2 0x54380401d8006 0x1400c80d101ee 0x3c009801d0042) (w 0x4e0f3800f8006 0x240d080290449 0x4ec04481190322 0x34c06d81610006))) (q (q (w 0x59c37480ef000a 0x1600780130e02 0x14007829f1319 0xadc00140058006) (w 0x4e081800f800a 0x8a40b6829d1319 0xc5d6800f0026 0x964109400f800a)) (q (w 0x1400780d501a2 0x354049898d0006 0x14001800f019a 0x25941b581ec8007) (w 0x940cb84510cba 0xc2c0856f03ae 0x17b2002c769032e 0xc6c19281eb134a)))) (q (q (q (w 0x18dc001858105ae 0x1bb43a9400f8606 0x4e37487010e32 0x1da40cb800f01f9) (w 0x1600d81c3000a 0x13641b081bf09e1 0x3e0d583430772 0xc18c80050426)) (q (w 0x160018abb032e 0x140ac80530485 0x2240298b88802b 0x70c00a80e90026) (w 0x16643a383030b8e 0x3f42c08111000a 0x2bca00ac003032e 0x760ac801100a6))) (q (q (w 0x1ab435c81050d61 0x1ba40448053112e 0x74074816702d6 0x1d1c07e8599002a) (w 0x4440e180030b02 0x24200ac197000a 0x6d4153823900c2 0x1c6424287390ed2)) (q (w 0x1f400282d70e02 0x62a00ac0fd002a 0x1eb406740118022 0x19740e1827302c2) (w 0x1da4008819708a2 0xc55d8005002a 0x298c2bd40058206 0x6ac1a1866d031a)))))) (q (q (q (q (q (w 0x2cc001821304ee 0xce4274857a8023 0x7643c8462802b 0x5400e84490025) (w 0xc0c2e385810e8e 0x6440d180970166 0x14008810f00de 0x43c01d40118006)) (q (w 0x43c12b80b3022a 0x6b200ac0b3022a 0x2e40838b6102fa 0x166407480130016) (w 0x171c13b85810e8e 0x4400a83030c82 0x9540e180b30222 0x9ca005c003000a))) (q (q (w 0x4e04b8769113e 0x114432e80150016 0x1408881c30022 0x54002400b8166) (w 0x166413980268023 0x197401181110386 0x197400980b308a2 0x2c008801b08a2)) (q (w 0x1408880b30386 0x175a002c0031576 0x14040400b83fa 0x136410f83b8800b) (w 0x2d3a008c1ab0686 0x4e0598b79099a 0x83c3fe853d12e9 0xc0e9896506ee)))) (q (q (q (w 0x2cc18c80130166 0x1afa009c003000a 0x4c1e4831b0996 0xb0c0c8815901fa) (w 0x43c00280b30006 0x644008821300de 0x43c00280030586 0x292a009c0b30632)) (q (w 0x16042cc40158376 0x7605981110006 0x10e438c811b1439 0x1d1c4a6887914ae) (w 0xf7c00e83f507ee 0x14001889f047e 0x4c3808111021e 0xb0c0c840218166))) (q (q (w 0x1d4a011c10f02b2 0x1dc43b18739020a 0x1c0401085810e8e 0x2cc009802301fa) (w 0xcf2010c003000a 0x84c0d587c709ca 0xb0c0c8828900de 0xc6408780050006)) (q (w 0x1d1a011c0210166 0x1bc00e8581044e 0x8401180150322 0x43c00280030026) (w 0xc55d80810166 0x2e40058310800b 0x1f2407184390e32 0x16043a38a370ae2))))) (q (q (q (q (w 0x47408780f70e02 0xc640078213018e 0x2e00180050166 0x1c0c009c47107f9) (w 0x101438c40158dee 0x2c00ac6e9002a 0x3c10980db018e 0xc6400185810e8e)) (q (w 0x2e00280f70166 0x36c00585690029 0x1d1c0078213018e 0x43c07b80030b02) (w 0x2cc18c8005023a 0xc2c0802c8017 0x56002800b01ee 0x16aa00ec5810005))) (q (q (w 0x5400e874704c2 0x2c18185c70c82 0x2e059800501ee 0x1ba43f880130339) (w 0x84c06380db0062 0xc6407b8003001e 0x542007c24f0166 0x10e41a3401382c2)) (q (w 0x4c2d580b903fa 0x1b2009c24f01ee 0x27c23488970922 0x59c21c86e9094e) (w 0x16ac05c81fd02d6 0xc0c2188641002e 0x5841278719001e 0x2cc00280f70016)))) (w 0x17 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117661637206151),(1,1884206),(2,100066162589742),(5,8855256904531614523438),(6,17594266632199),(8,8892371099300633042990),(9,69957641618372450929149619531204190241),(12,132501754724385),(13,13892829217),(14,1761326),(15,1072090532207275337998464704534),(23,4746623653796751532686537748897818),(24,139102113742881),(26,14698537099),(27,623994323983120690773282439210),(32,70730241085224981237751855),(33,307043890308155370335036063782),(34,126456051949601),(35,13892927534),(39,10671562899),(40,846820508149536194290659516503),(42,1135007165279764512),(43,10537279577),(46,343044673271756854195496749342040184144006),(49,9335137998015282405491),(51,10671579289),(52,12282405043),(56,14698111110),(57,594265928653962824376141266991),(58,16174932039),(59,103371644061222677013782550),(60,13825605679),(61,14698135585),(63,916146359717950851494646571027),(65,16980091061),(66,11807051214339392798752),(67,68722698330144),(70,91280651690958685013925930),(71,12617703571),(77,16980041901),(78,1135039612953870543),(80,465519862336850895076083253388),(84,15771984011),(86,1035914782559182879),(89,15771983918),(93,37783101313562658608635936),(96,10604380193),(99,14698111123),(101,132502292406318),(102,10671579275),(104,12013887643),(105,10537361547),(106,10671579283),(108,932331994821558305),(110,9298240006267967594703),(111,981898528757071896),(112,10603470879),(119,12617924778),(120,12617859226),(124,113810192080989),(133,7018560508610361091499881717309471),(135,11611234350),(136,11476754478),(137,8523215511754665517102),(142,12684976283),(143,10671579270),(145,12617859219),(146,9298240006267967193242),(147,8523359626942741372974),(149,10738720907),(158,20535730199),(159,69520835506141546326384679),(160,98967590617134),(161,15771942958),(162,103371201321324123679252568),(163,104576695600647841765367834),(170,8043694750227223527580),(171,91284894117780385517895718),(183,10537361542),(186,1053940179675463727),(191,129207784521867),(195,13578424996245335941165),(196,222104838832168),(202,71032730812568864195575854),(205,132502560841774),(206,1134993977985957921),(213,127004801294382),(217,9298240006267967348906),(222,100616723710103),(226,9335106444225487724591),(227,139104060088490),(229,1053945678844493871),(231,8670789457197181001843),(234,1342132619454013450),(238,132503030603822),(239,132506923581613),(242,12684992558),(247,1139510772894089331),(255,131945422250016),(258,12148097178),(262,76473450479735144071774323),(265,94018043166766),(276,100617327558790),(280,11437499269896189689875),(281,1139543212648317067),(285,13893034119),(292,128658296430691),(294,409868250168680467),(295,704545),(301,1761394),(304,470998320466051795553780915749505871372314),(305,127005875322926),(310,11409768509),(322,8670987648019868114990),(323,539806541374907979988367302682),(330,7505377955900190052787558052978732),(336,8634112154473641828406),(341,1139543212647874606),(342,1139514621117677614),(343,70730646913613844368941103),(346,886441239347352598669689675874),(348,1139543212648005808),(353,132506654679086),(368,118761148645533),(370,1085494515199189038),(372,1499250),(380,127005002620974),(385,428),(386,347),(396,15705333875),(406,76473450479738995181224081),(410,12027736552154121953286),(426,1085494517682487497),(458,12618554794363857715222),(471,432),(472,139104395829363),(502,413),(515,112443752373284640605503538),(517,17594266632214),(518,175925887369248),(520,68722698223645),(536,420),(541,416),(552,424),(553,517972787932479526),(554,1558296054712582170),(560,1657386792527724592),(577,6125438744705404038538038238920710),(578,4026925088),(588,12618090908207934595091),(589,16979796113),(590,26391433527334),(604,15436898419),(610,1612416773058781222),(618,124807925784691),(642,62266394973562410019053594),(655,9335137989766931775669),(672,562999986703556637),(675,1761439),(686,10671571097),(688,1139540460714754163),(692,76473413581726354863652979),(697,138554908549235),(700,130307833176253),(702,34760565381070958293868591),(711,16174932128),(723,1441231049622675488),(725,7018293144695921463842028973703194),(728,11806479219253095694365),(730,1035945575932575878),(737,3449143),(739,3514655),(756,164380478373928),(760,3481903),(761,3547439),(776,3547457),(777,3318087),(779,13824811039),(788,14698143901),(795,3514711),(799,1085488470905446604),(800,3514715),(806,3449191),(807,3481959),(812,3416427),(814,3481963),(826,3449203),(863,9298244509318241714383),(885,1134992876326101023),(965,9298244509318241714380),(968,11142297321521979711530),(978,118209782210714),(983,1139543212648317130),(997,11812552750),(1016,981871590655082529),(1026,1918659564040838266886),(1028,1892438),(1033,1245239),(1039,100615985512595),(1040,13208332681418425950255),(1043,1139543212648317098),(1066,132505916866767),(1069,131951059410991),(1070,1139537714150506703),(1085,114363102093451),(1100,10671571089),(1102,819734300642893855),(1112,13356005721448725102666),(1115,9298244509318241820880),(1124,10671570977),(1126,113813010128967),(1128,10671562887),(1154,3506223),(1160,100616052662407),(1163,1441214007192444960),(1164,12765709898993713274909),(1170,132506990485703),(1176,9664061471),(1180,1035945575932190859),(1195,1085496717980852429),(1205,129207314809039),(1220,132505044304017),(1222,11409866798),(1234,13892788369),(1238,1360149213027319846),(1239,927841589400092719),(1241,1824007878944710662),(1243,222104838873135),(1252,132505379922118),(1260,10671562902),(1279,126456051392551),(1286,1049465171377447046),(1287,1035947225669755014),(1294,12617969311018801094687),(1315,1135026966354985116),(1324,1139544862318485692),(1335,132505178193967),(1340,129207314800794),(1373,1892466),(1374,132506722099376),(1385,1085495067438088337),(1403,1085496716705767594),(1422,10671595670),(1425,1139543212648104124),(1429,222654258995218),(1450,62126433886240),(1456,1491096),(1457,963884682889658520),(1461,9664077871),(1486,8671005662968670707846),(1494,100615985512583),(1514,995415378242396298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3e3a385050e01 0x6ac2c080110196 0x3dc00180c70426 0x2c0598319000a) (w 0x21741aa851e802b 0x4441d883c90712 0x43c1618191023a 0xc00580b3002a)) (q (w 0x132c45b4017800a 0x15cc14840218772 0x5c1e4802110aa 0x440c882130116) (w 0x47408780030586 0x2cc18c800501a2 0x3dc01740118016 0x2cc00180110b02))) (q (q (w 0x16aa00bc015000a 0x16043a38017060a 0x2cc00280f70006 0x2c00c8011002a) (w 0xeea005c0031576 0x6540aa898d09aa 0x440f782ac8023 0xc17c807102de)) (q (w 0x263200ac00b000a 0x4400a81b309a6 0xc17c807102de 0x12008c00b000a) (w 0x2c00182f900e2 0xa142698142802b 0x140088017802a 0xbe400440118006)))) (q (q (q (w 0x8e00580468043 0x3dc00182611011 0x19042e38015000a 0x9600880230606) (w 0x190401285ab1011 0x4400a80230606 0x5600280f70006 0x5ba011c1ef0555)) (q (w 0x2d8a012c00305f2 0x21ec02e8185148e 0x2bdc0cd82e50792 0xc17c801d00e2) (w 0x8c01280050016 0x5c0058015000a 0x2200bc003000a 0x71c091853b10f6))) (q (q (w 0x7bc3e581410106 0x1afa00ec00305f2 0xf244c683b9099e 0x2c00a8005003a) (w 0x3a00bc0170006 0x3dc3e5858103ba 0xc0058015000a 0x5600d800f802e)) (q (w 0x6740a380710fe1 0x93c07b816f0dd2 0x10c418186410026 0xc00a801105f2) (w 0x3c38c800b000a 0xc55d800f0032 0x2aea002c0030b06 0xc087800b8226))))) (q (q (q (q (w 0x794078400f800a 0x140078547024e 0x3e0018abb0006 0x334001810f0041) (w 0x3c005800501aa 0x98a005c0050006 0x142a38127021e 0xc55d80030016)) (q (w 0x1625c81248007 0x11442f889ff1359 0x26b43c8813e8017 0x2c001400f846a) (w 0x7fa005c1c30ed2 0x46005800304da 0x445b0849b0181 0x1d742be87388027))) (q (q (w 0x1c6400287630036 0x2c0098011049e 0x17a40ab40058006 0x7dc2f481d48017) (w 0x1d2c4d981888023 0x1d7c06e840b05d6 0x12743c8800f0532 0x19415382a916aa)) (q (w 0x3e22885f1046a 0xcb2009c2350109 0x183c11585a7041a 0x12e400183ed090a) (w 0x1428a856105ae 0x5e4ff8002802b 0x1d8c00cc04308a5 0x7d412482948037)))) (q (q (q (w 0x14b400d8217090a 0x10c433a84510c9e 0xc2c480170eba 0x1400a80178e32) (w 0x20144db8086802b 0xedc1b5824d1656 0x6c453c83cd0ea6 0x64439c86b7054e)) (q (w 0x194035805f00b2 0x77c00a80030ee2 0x1c6438080050972 0x1ac4c487388037) (w 0x16441086b7064a 0x1d74228864f0492 0x26ba00ec7010006 0xc00d801d013a))) (q (q (w 0xee200ac015000a 0x5200dc00314de 0x70c1024015808a 0x8e0cc849c8043) (w 0x6e56984c50035 0x2e15482eb0015 0x11442f88199090a 0x9600184f30ee2)) (q (w 0x8b440280b10461 0x19402f8025045e 0x170c0cc801504f6 0x96001875d0862) (w 0x1c02010c0210045 0x8ac0114025804a 0x20c41382b90386 0x12e4001875d004a)))))) (q (q (q (q (q (w 0x55a011c005002a 0x86400d40258bde 0x8ac02c86a5135e 0x193c377800500aa) (w 0xc011871308a2 0x9e49289c88037 0x29642b88b23135e 0x8c00d80830a2a)) (q (w 0x6e00280150006 0x7600d801d0009 0xc9427f821b08a5 0xf341db83b906d6) (w 0x114432e89af113a 0x1c5415086ef0e26 0xc002801b003a 0x1405686f8800b))) (q (q (w 0x5401087188037 0x1418b801b0006 0x24c44d286d0800b 0x1ce4001840b0156) (w 0x1407b800300d6 0x6e234863e802b 0xa1a00ac0150e01 0x1c441b584550036)) (q (w 0x255c1e6896b076e 0x241438686a50c82 0x54377806b00b2 0x1407b84b90006) (w 0xaa417380108037 0x1d645aa80bb001e 0x92007c4f30ebe 0x1da459582eb046a)))) (q (q (q (w 0x17c4279877103fe 0x3dc20580b108a2 0x17c00780030332 0xc00d80050972) (w 0x245c11a800a801f 0x1c0c37e8199054e 0x183c279800f0df2 0x6c22885f107da)) (q (w 0x4c38b400b8006 0x6c1f6860f0016 0x9c191400b8006 0x11741cd8bd50832) (w 0x1ebc08e85a10b3a 0x12e441385150466 0xa9c14c8482801f 0x1d6448b82350552))) (q (q (w 0x8d415484828023 0x6643b481ff054e 0xfb4307800d0022 0x102c05884510be2) (w 0x3dc001800b001e 0x2e38c8701000a 0x2d5409e8281080d 0x1c5a006c4310cea)) (q (w 0x17e4150800d002e 0x102c03f8b2b0cfa 0x1407b84310cea 0x54377800b0006) (w 0x233426340058b12 0x86c10b846106d6 0x1c5c01b850f1162 0x10c432683ed0cd2))))) (q (q (q (q (w 0x1c4c150843b0cb2 0xad2006c71b0e2a 0x1c34002800d079a 0x1c4c02c806b0d4a) (w 0x193400a82a10dde 0x16001800b0862 0x2e32981870311 0x3600186170e01)) (q (w 0xfa424c83351439 0x19a400586131656 0xfb415482a70c6e 0xeac0328b550606) (w 0x16043a387690006 0x16002800d097a 0x163c40981831261 0x1c04001800d000a))) (q (q (w 0x1ac00140058e32 0x3e2c180048017 0x1ce2008c5850009 0x1a42b4400b8016) (w 0x86400c40138396 0x8a40ba4015842e 0x5fa00bc003006a 0x23c04640198702)) (q (w 0xb5c07781c30012 0x6e114800316aa 0x641d785f30ed2 0x4a00cc23b0972) (w 0x543b040138136 0xb5c2068b550eb2 0xebc30885890026 0x269403980a08027)))) (q (q (q (w 0x1c00181810096 0x1ba4498801b01a6 0x2d5416b87710b62 0xebc2f980130c22) (w 0x3c3b480030032 0x3411d8005001a 0x45ce4007800a 0x1ba402b81448027)) (q (w 0xf9435b8919134a 0x1d1c3b8875300b2 0x4c32080630c6e 0x3400785850606) (w 0x4e0038003000a 0xd400b80c70011 0x3c449c812e802b 0x15e424482af0246))) (q (q (w 0xc7442a820b0f16 0xd2c5078abd0a7e 0x541e483b9141a 0x3c00980110002) (w 0x340028003000e 0x1603d80018e02 0x1bac37483e50a81 0xc4002824f0fe2)) (q (w 0x37a003c0010016 0x3e4085400d82d2 0x18dc0b082e10872 0x36412783030c82) (w 0x40058007001a 0x1e94000c701000a 0x40e78008800b 0x2e05e8b60800f))))))) (q (q (q (q (w 0x160c2da80490379 0x57c0058000801b 0x57a003c001000e 0x24054800b837a) (w 0x4003881f0002 0x26c020800a800f 0x2c02887468017 0xc18186370b06)) (q (w 0x2dac208400b8002 0x18a4007c7710dd2 0x29458e800e8023 0x1d1c2c1801100ee) (w 0x226400583030c6e 0x40038b610f4a 0x340af400b8006 0x400181c50012))) (q (q (w 0x1c0058b61000a 0x1ba42088770801b 0x5dc1ca807510b6 0x240af812b014a) (w 0x341818637002e 0x22645b080050e8e 0xc00380010016 0x160008b61103e)) (q (w 0x40028bad16c1 0x142ae8000800b 0x22002c0011192 0x47c0024007819a) (w 0x24445b040098002 0x2e000817b0012 0x2e00580790005 0x2c00088d10011)))) (q (q (w 0x2d8411d80088017 0x400280670016 0x96a002c2e90003 0x455d40098002) (w 0x3600f83ae8017 0xa002c00516c1 0x2e43ae8001001a 0x2c00487470e32)) (q (w 0xba438080e10e02 0x30c00340018002 0x5e402789d902b6 0x1000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h60 h61 h95 h96 h97 h112 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2567298 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),(R Z2116 u97 97),Z3589⟩,⟨(R u1 Z421 1),(R u28 (R u18 Z1299 18) 28),(R u112 Z2367 112),Z3854⟩,⟨Z631,(R u63 (R u32 Z1557 32) 63),Z2736,(R (R Z3979 u60 60) u124 124)⟩,⟨(R u112 Z818 112),Z1894,(R u127 (R u123 Z3061 123) 127),(R u112 Z818 112)⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1176 u71 71) u95 95),(R Z2191 u59 59),Z3651⟩,⟨(R Z509 u66 66),(R u123 Z1383 123),(R u112 Z2479 112),Z3897⟩,⟨Z657,(R u98 Z1739 98),Z2794,Z4055⟩,⟨Z949,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),Z949⟩⟩,⟨⟨(R u65 Z226 65),Z1211,(R u112 Z2254 112),Z3739⟩,⟨Z542,(R Z1471 u61 61),(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨Z718,Z1790,(R (R Z2907 u119 119) u128 128),Z4119⟩,⟨(R u82 Z1009 82),(R u112 Z2039 112),Z3328,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1251,(R (R Z2323 u111 111) u125 125),Z3810⟩,⟨Z563,Z1507,(R (R Z2671 u50 50) u60 60),Z3955⟩,⟨Z777,(R u98 Z1837 98),(R u123 Z2954 123),Z4158⟩,⟨Z1063,Z2070,Z3491,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),(R u34 Z2134 34),Z3595⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R u112 Z2371 112),Z3873⟩,⟨Z637,(R u63 Z1566 63),(R (R Z2750 u119 119) u125 125),(R (R Z4032 u60 60) u124 124)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1903 u97 97),Z3177,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z175,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2198,Z3684⟩,⟨Z517,(R u32 (R u28 Z1399 28) 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3906⟩,⟨Z663,Z1752,(R Z2804 u114 114),(R (R Z4063 u60 60) u124 124)⟩,⟨Z961,(R u98 Z1950 98),(R u63 Z3236 63),Z961⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R u112 Z2267 112),Z3765⟩,⟨Z546,Z1481,(R u123 Z2622 123),Z3934⟩,⟨Z723,(R Z1795 u97 97),Z2921,Z4123⟩,⟨Z1032,(R u112 Z2045 112),Z3339,Z1032⟩⟩,⟨⟨(R u7 Z319 7),Z1262,Z2329,Z3826⟩,⟨(R u28 Z575 28),(R u32 Z1514 32),Z2683,(R (R Z3959 u60 60) u124 124)⟩,⟨(R u32 Z783 32),(R u98 Z1841 98),(R (R Z2989 u50 50) u60 60),(R (R Z4163 u60 60) u124 124)⟩,⟨(R Z1070 u81 81),Z2080,Z3498,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1121 82),(R u98 Z2152 98),Z3619⟩,⟨(R u65 Z447 65),(R Z1337 u92 92),(R u63 Z2394 63),Z3881⟩,⟨Z646,(R u63 Z1572 63),Z2756,Z4040⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),(R Z3200 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z191 u66 66),Z1189,Z2211,Z3718⟩,⟨Z524,(R (R u28 Z1418 28) u60 60),Z2499,Z3913⟩,⟨Z669,Z1766,Z2872,Z4108⟩,⟨Z970,Z1985,(R u63 (R u32 Z3273 32) 63),Z970⟩⟩,⟨⟨(R Z296 u66 66),(R Z1230 u96 96),(R Z2297 u61 61),Z3791⟩,⟨Z555,(R (R Z1497 u95 95) u125 125),(R u123 Z2634 123),(R (R Z3938 u60 60) u124 124)⟩,⟨(R u7 Z735 7),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z4130⟩,⟨(R Z1044 u17 17),(R u112 Z2052 112),Z3458,(R Z1044 u17 17)⟩⟩,⟨⟨Z396,Z1274,Z2339,Z3832⟩,⟨(R Z615 u92 92),Z1533,(R (R Z2699 u114 114) u124 124),Z3965⟩,⟨(R u32 Z794 32),Z1867,Z3010,(R (R Z4167 u60 60) u124 124)⟩,⟨Z1076,Z2094,Z3540,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u7 Z1135 7),(R u98 Z2160 98),Z3635⟩,⟨Z455,(R u28 Z1349 28),(R u63 Z2401 63),Z3885⟩,⟨Z652,(R u32 Z1630 32),Z2783,(R (R Z4048 u60 60) u124 124)⟩,⟨Z935,(R u98 Z1932 98),Z3223,Z935⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1197 32),Z2223,Z3726⟩,⟨Z531,Z1455,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3917⟩,⟨Z701,Z1778,(R Z2884 u55 55),(R (R Z4112 u60 60) u124 124)⟩,⟨(R u28 (R u18 Z984 18) 28),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3323,(R u28 (R u18 Z984 18) 28)⟩⟩,⟨⟨(R u7 Z308 7),Z1242,Z2307,Z3803⟩,⟨Z559,(R u32 Z1501 32),(R Z2643 u119 119),Z3945⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),(R u123 Z2942 123),Z4154⟩,⟨Z1052,Z2056,Z3465,Z1052⟩⟩,⟨⟨(R Z403 u71 71),(R Z1286 u81 81),(R u112 Z2359 112),Z3840⟩,⟨Z621,Z1545,(R (R Z2721 u55 55) u61 61),Z3975⟩,⟨(R u112 Z810 112),Z1881,(R (R Z3017 u114 114) u124 124),(R u112 Z810 112)⟩,⟨(R u18 Z1087 18),Z2109,Z3560,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2117,Z3591⟩,⟨(R u1 Z423 1),(R u28 (R u18 Z1303 18) 28),(R u112 Z2368 112),Z3861⟩,⟨Z632,(R u63 (R u32 Z1560 32) 63),Z2745,Z3980⟩,⟨(R u112 Z821 112),Z1898,(R u127 (R u123 Z3062 123) 127),(R u112 Z821 112)⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),Z3665⟩,⟨(R Z510 u66 66),(R u123 Z1387 123),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3900⟩,⟨Z658,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,Z4059⟩,⟨Z950,(R u98 Z1943 98),(R Z3228 u125 125),Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R u112 Z2256 112),Z3741⟩,⟨Z543,(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z719,Z1791,(R (R Z2909 u119 119) u128 128),Z4120⟩,⟨Z1023,Z2040,Z3333,Z1023⟩⟩,⟨⟨(R u7 Z316 7),Z1254,(R (R Z2325 u111 111) u125 125),Z3813⟩,⟨Z564,Z1510,(R (R Z2673 u50 50) u60 60),Z3956⟩,⟨Z778,(R u98 Z1838 98),(R Z2963 u125 125),(R (R Z4160 u60 60) u124 124)⟩,⟨Z1064,Z2074,Z3493,Z1064⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R u98 Z2145 98),Z3596⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2374,Z3874⟩,⟨Z638,(R u63 Z1568 63),(R (R Z2752 u119 119) u125 125),Z4034⟩,⟨(R u82 Z906 82),(R Z1904 u97 97),Z3194,(R u82 Z906 82)⟩⟩,⟨⟨Z176,Z1182,(R u123 Z2199 123),Z3686⟩,⟨Z518,(R u32 (R u28 Z1400 28) 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3907⟩,⟨Z664,Z1763,(R Z2805 u114 114),Z4064⟩,⟨Z962,Z1958,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z962⟩⟩,⟨⟨Z275,Z1224,(R Z2273 u124 124),Z3773⟩,⟨Z547,Z1490,(R u123 Z2628 123),Z3935⟩,⟨Z724,(R Z1796 u97 97),Z2922,Z4127⟩,⟨Z1037,(R u112 Z2046 112),Z3341,Z1037⟩⟩,⟨⟨(R u7 Z320 7),Z1267,Z2335,Z3827⟩,⟨(R Z612 u92 92),(R u32 Z1515 32),Z2692,Z3960⟩,⟨(R u32 Z785 32),Z1852,(R (R Z2991 u50 50) u60 60),Z4164⟩,⟨(R Z1071 u81 81),Z2083,Z3517,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1129,(R u98 Z2154 98),Z3620⟩,⟨(R u65 Z449 65),Z1341,(R u63 Z2396 63),Z3882⟩,⟨Z647,(R u32 (R u28 Z1617 28) 32),(R Z2779 u50 50),Z4044⟩,⟨Z917,(R u34 Z1912 34),(R Z3201 u61 61),Z917⟩⟩,⟨⟨(R Z193 u66 66),(R u32 Z1190 32),(R u123 Z2212 123),Z3719⟩,⟨Z525,Z1447,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3914⟩,⟨Z670,(R Z1768 u33 33),(R Z2880 u55 55),Z4109⟩,⟨(R u28 (R u18 Z972 18) 28),(R (R Z2005 u111 111) u119 119),Z3317,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1234 u96 96),(R Z2299 u61 61),Z3799⟩,⟨Z556,(R Z1498 u125 125),(R u123 Z2635 123),Z3939⟩,⟨Z747,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),(R (R Z4131 u60 60) u124 124)⟩,⟨(R Z1046 u17 17),Z2053,Z3460,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z400 u71 71),Z1280,(R u112 Z2356 112),Z3835⟩,⟨(R Z616 u92 92),Z1534,Z2700,Z3969⟩,⟨Z804,Z1872,(R (R Z3012 u114 114) u124 124),Z804⟩,⟨(R u18 Z1077 18),Z2096,Z3543,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u7 Z1141 7),(R u98 Z2161 98),Z3639⟩,⟨Z459,(R Z1367 u59 59),(R u63 Z2402 63),Z3886⟩,⟨Z653,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2787,Z4049⟩,⟨Z936,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z936⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1200 32),(R (R Z2249 u48 48) u60 60),Z3735⟩,⟨Z532,Z1464,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3918⟩,⟨Z703,Z1779,Z2901,Z4113⟩,⟨(R u28 (R u18 Z985 18) 28),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3324,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨(R u7 Z309 7),Z1245,Z2309,Z3805⟩,⟨Z560,(R u32 Z1502 32),Z2647,Z3949⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1828 98),Z2946,Z4155⟩,⟨Z1053,(R u112 Z2057 112),Z3467,Z1053⟩⟩,⟨⟨(R Z404 u71 71),Z1288,Z2361,Z3847⟩,⟨Z622,Z1546,(R (R Z2722 u55 55) u61 61),Z3976⟩,⟨(R u112 Z812 112),Z1886,(R u127 (R u123 Z3055 123) 127),(R u112 Z812 112)⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3575,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R u34 Z2119 34),Z3593⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),(R u112 Z2369 112),Z3866⟩,⟨Z633,(R u63 (R u32 Z1562 32) 63),(R (R Z2747 u119 119) u125 125),Z4022⟩,⟨(R Z824 u96 96),(R Z1900 u97 97),(R u127 (R u123 Z3063 123) 127),(R Z824 u96 96)⟩⟩,⟨⟨Z173,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2195 u59 59),Z3670⟩,⟨Z512,(R (R Z1388 u92 92) u95 95),(R u112 (R Z2483 u111 111) 112),Z3901⟩,⟨Z659,Z1746,(R Z2800 u114 114),Z4060⟩,⟨Z951,(R u98 Z1944 98),(R Z3229 u128 128),Z951⟩⟩,⟨⟨(R u65 Z237 65),Z1214,Z2258,Z3756⟩,⟨Z544,Z1478,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z720,(R Z1793 u97 97),(R (R Z2910 u119 119) u128 128),Z4121⟩,⟨Z1025,(R u112 Z2042 112),Z3335,Z1025⟩⟩,⟨⟨(R u7 Z317 7),(R Z1256 u17 17),(R (R Z2326 u111 111) u125 125),Z3817⟩,⟨Z565,(R u32 Z1512 32),Z2679,Z3957⟩,⟨Z779,(R u98 Z1839 98),Z2965,Z4161⟩,⟨Z1065,Z2076,Z3495,Z1065⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1119 82),(R u98 Z2148 98),Z3613⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2375,Z3875⟩,⟨Z639,(R u63 Z1569 63),Z2753,Z4038⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3195,(R u82 Z907 82)⟩⟩,⟨⟨Z185,(R u32 Z1184 32),(R u123 Z2204 123),Z3697⟩,⟨Z519,(R u32 (R u28 Z1406 28) 32),(R (R u112 Z2487 112) u128 128),Z3908⟩,⟨Z665,Z1764,Z2859,Z4103⟩,⟨(R Z966 u81 81),(R u7 Z1971 7),(R u63 Z3266 63),(R Z966 u81 81)⟩⟩,⟨⟨Z287,Z1227,Z2276,Z3787⟩,⟨Z550,(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z3936⟩,⟨Z725,Z1799,(R (R Z2933 u59 59) u61 61),Z4128⟩,⟨Z1038,Z2047,Z3397,Z1038⟩⟩,⟨⟨Z379,Z1268,Z2337,Z3829⟩,⟨Z613,(R u32 Z1516 32),(R (R Z2694 u114 114) u124 124),Z3963⟩,⟨(R u32 Z789 32),Z1854,Z2997,(R (R Z4165 u60 60) u124 124)⟩,⟨(R Z1072 u81 81),(R Z2089 u33 33),Z3521,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1130,(R u98 Z2157 98),Z3632⟩,⟨(R u65 Z450 65),(R u28 Z1343 28),(R u63 Z2398 63),Z3883⟩,⟨Z648,(R u32 (R u28 Z1618 28) 32),Z2781,Z4045⟩,⟨Z924,(R u34 Z1916 34),Z3220,Z924⟩⟩,⟨⟨Z194,(R u32 Z1191 32),(R u123 Z2216 123),Z3721⟩,⟨Z528,Z1452,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3915⟩,⟨Z694,(R Z1769 u33 33),(R Z2881 u55 55),Z4110⟩,⟨(R u28 (R u18 Z981 18) 28),(R (R Z2006 u71 71) u111 111),Z3318,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R u7 Z302 7),Z1235,(R Z2300 u61 61),Z3800⟩,⟨Z557,(R (R Z1499 u95 95) u125 125),Z2636,Z3940⟩,⟨Z751,(R u34 Z1811 34),(R u123 Z2940 123),Z4132⟩,⟨(R Z1048 u17 17),(R u112 Z2054 112),Z3462,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1282 u81 81),(R u112 Z2357 112),Z3837⟩,⟨(R Z617 u92 92),Z1535,Z2710,Z3970⟩,⟨Z805,(R Z1874 u33 33),(R (R Z3013 u114 114) u124 124),Z805⟩,⟨(R u18 Z1081 18),Z2097,Z3546,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1151 u55 55),(R u98 Z2163 98),Z3641⟩,⟨Z486,Z1381,(R u112 Z2472 112),Z3895⟩,⟨Z654,(R u98 Z1735 98),Z2788,Z4053⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1202 32),(R u112 Z2250 112),Z3737⟩,⟨Z539,(R Z1469 u61 61),Z2594,Z3919⟩,⟨Z715,Z1782,Z2904,Z4114⟩,⟨(R u82 Z997 82),Z2011,Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1247,Z2311,Z3806⟩,⟨Z561,(R u32 Z1503 32),Z2653,Z3950⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1829 98),Z2948,(R (R Z4156 u60 60) u124 124)⟩,⟨Z1057,Z2060,Z3488,Z1057⟩⟩,⟨⟨Z406,(R u28 (R u18 Z1290 18) 28),Z2363,Z3848⟩,⟨Z628,(R Z1547 u96 96),(R (R Z2724 u55 55) u61 61),Z3977⟩,⟨Z814,Z1892,(R u127 (R u123 Z3056 123) 127),Z814⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3579,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),(R u34 Z2125 34),Z3594⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R u112 Z2370 112),Z3868⟩,⟨Z634,(R u63 (R u32 Z1563 32) 63),(R (R Z2748 u119 119) u125 125),Z4030⟩,⟨(R u18 Z890 18),(R Z1901 u97 97),(R (R u123 Z3068 123) u124 124),(R u18 Z890 18)⟩⟩,⟨⟨Z174,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2196 u59 59),Z3683⟩,⟨Z513,(R u32 (R u28 Z1395 28) 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3902⟩,⟨Z660,Z1751,(R Z2802 u114 114),Z4061⟩,⟨Z960,(R u98 Z1948 98),(R u63 Z3235 63),Z960⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R u112 Z2262 112),Z3763⟩,⟨Z545,Z1479,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z721,(R Z1794 u97 97),Z2912,(R (R Z4122 u60 60) u124 124)⟩,⟨Z1027,Z2043,Z3337,Z1027⟩⟩,⟨⟨(R u7 Z318 7),(R Z1260 u17 17),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨(R u28 Z568 28),(R u32 Z1513 32),Z2680,Z3958⟩,⟨(R u32 Z780 32),(R u98 Z1840 98),Z2971,Z4162⟩,⟨Z1069,Z2077,Z3496,Z1069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1120 82),(R u98 Z2151 98),Z3614⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2380,Z3880⟩,⟨Z645,(R u63 Z1571 63),Z2755,Z4039⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R Z3199 u61 61),(R u82 Z910 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1187 32),(R u123 Z2210 123),Z3706⟩,⟨Z522,(R u32 (R u28 Z1411 28) 32),Z2488,Z3912⟩,⟨Z666,Z1765,Z2871,Z4104⟩,⟨(R Z967 u81 81),(R Z1979 u55 55),(R u63 (R u32 Z3268 32) 63),(R Z967 u81 81)⟩⟩,⟨⟨Z288,(R Z1229 u96 96),Z2294,Z3789⟩,⟨Z551,(R (R Z1496 u95 95) u125 125),Z2630,Z3937⟩,⟨(R u7 Z729 7),(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z4129⟩,⟨Z1039,(R u112 Z2051 112),Z3445,Z1039⟩⟩,⟨⟨Z392,Z1273,Z2338,Z3830⟩,⟨(R Z614 u92 92),Z1532,(R (R Z2697 u114 114) u124 124),Z3964⟩,⟨(R u32 Z791 32),Z1866,Z3001,Z4166⟩,⟨(R Z1074 u81 81),Z2091,Z3524,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u7 Z1132 7),(R u98 Z2158 98),Z3633⟩,⟨(R u65 Z452 65),(R u28 Z1344 28),(R u63 Z2399 63),Z3884⟩,⟨Z650,(R u32 (R u28 Z1623 28) 32),Z2782,Z4046⟩,⟨Z934,(R u34 Z1922 34),Z3222,Z934⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1196 32),(R Z2218 u111 111),Z3722⟩,⟨Z529,Z1453,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3916 u60 60) u124 124)⟩,⟨Z700,Z1777,(R Z2883 u55 55),Z4111⟩,⟨(R u18 Z983 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3321,(R u18 Z983 18)⟩⟩,⟨⟨(R u7 Z305 7),Z1236,(R Z2302 u61 61),Z3801⟩,⟨Z558,Z1500,(R u123 Z2640 123),Z3944⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1826 98),(R u123 Z2941 123),Z4153⟩,⟨Z1051,(R u112 Z2055 112),Z3463,Z1051⟩⟩,⟨⟨(R Z402 u71 71),(R Z1285 u81 81),(R u112 Z2358 112),Z3839⟩,⟨Z618,Z1536,Z2719,Z3971⟩,⟨(R u112 Z807 112),Z1880,(R (R Z3015 u114 114) u124 124),(R u112 Z807 112)⟩,⟨(R u18 Z1083 18),Z2103,Z3559,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1156,Z2170,Z3649⟩,⟨Z498,(R u123 Z1382 123),(R u112 Z2476 112),Z3896⟩,⟨Z656,(R u98 Z1736 98),Z2793,Z4054⟩,⟨Z948,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),Z948⟩⟩,⟨⟨(R u65 Z225 65),Z1205,Z2253,Z3738⟩,⟨Z541,(R Z1470 u61 61),Z2610,Z3923⟩,⟨Z716,Z1789,(R (R Z2906 u119 119) u128 128),Z4118⟩,⟨(R u82 Z1000 82),Z2021,Z3327,(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1248,Z2320,Z3808⟩,⟨Z562,(R u32 Z1504 32),Z2654,Z3951⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1836 98),(R u123 Z2953 123),Z4157⟩,⟨Z1058,Z2064,Z3489,Z1058⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1293 18),Z2365,Z3849⟩,⟨Z630,(R Z1552 u96 96),(R (R Z2726 u55 55) u61 61),Z3978⟩,⟨(R u112 Z816 112),Z1893,(R u127 (R u123 Z3057 123) 127),(R u112 Z816 112)⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3582,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
