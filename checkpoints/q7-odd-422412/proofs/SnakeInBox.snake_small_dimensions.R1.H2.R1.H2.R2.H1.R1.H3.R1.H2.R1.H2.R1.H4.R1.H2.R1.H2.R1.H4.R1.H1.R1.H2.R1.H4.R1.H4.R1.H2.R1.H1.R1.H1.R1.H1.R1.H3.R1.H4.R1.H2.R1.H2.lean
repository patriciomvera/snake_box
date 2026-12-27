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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117661569302606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695816810658) (lf 5973385299) (lf 3350935)) (node (lf 114910844690577) (lf 8929043885775664726162) (lf 68725718605853) (lf 3244381)) (node (lf 32437673631771) (lf 1745097) (lf 15503777959) (lf 117657408552976)) (node (lf 10805829777) (lf 7315628109) (lf 1085497268139327664) (lf 12482723875))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 48934106587207) (lf 3309861)) (node (lf 14161191059) (lf 33539064422427) (lf 139103053717661) (lf 3441003)) (node (lf 120407060603019) (lf 113812943986823) (lf 58830516477995) (lf 1245251)) (node (lf 1417379) (lf 114363102478534) (lf 8389566579) (lf 16107462768))) (node (node (node (lf 1138699) (lf 16913309820) (lf 1138699) (lf 1138699)) (lf 11812593830) (lf 1777753) (lf 3506491)) (node (lf 47830836371475) (lf 4094124077) (lf 14765654176) (lf 3277173)) (node (lf 103914654638235) (lf 14564270279) (lf 68727060930605) (lf 102265050841116)) (node (lf 100616656707719) (lf 16174948559) (lf 1892535) (lf 133052584837166))) (node (node (lf 2080514059) (lf 132503030800529) (lf 12765570287955625000986) (lf 3457359)) (node (lf 118209782210711) (lf 516155) (lf 1876195) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 129206509478091) (lf 9298240007367613317292) (lf 102265185058846)) (node (lf 58827831894059) (lf 50033618214931) (lf 139104664395965) (lf 117660227125306)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 14832804051) (lf 3383707)) (node (lf 936845490254913676) (lf 16443154611) (lf 14832853205) (lf 3260771)) (node (lf 32437673615379) (lf 1876181) (lf 7047274569) (lf 126453501706256)) (node (lf 10805780625) (lf 13758980237) (lf 1666395641519816754) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 12617996333166656897094) (lf 3244331)) (node (lf 12013756563) (lf 11584834533905444192282) (lf 6376087631) (lf 3285391)) (node (lf 102815008776331) (lf 127007486173319) (lf 1630361895557480490) (lf 1245285)) (node (lf 1876137) (lf 13893189830) (lf 13724936101522781798484) (lf 16912769148))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 3288719377) (lf 119311441764505) (lf 3408193)) (node (lf 87421443301523) (lf 68723570860061) (lf 63229100089443) (lf 3424633)) (node (lf 121508719730837) (lf 14027399305) (lf 139104396091627) (lf 119857237147676)) (node (lf 8486285992611741450374) (lf 14027432081) (lf 958569) (lf 13825917006))) (node (node (lf 5301854225) (lf 1080961229026295952) (lf 121510733439131) (lf 3162451)) (node (lf 7896026202252887867526) (lf 4228341791) (lf 1892455) (lf 3506559)) (node (lf 10738720922) (lf 129206509461643) (lf 1657386792527921232) (lf 119857371365406)) (node (lf 90068884478223274941366282) (lf 120410953392339) (lf 139104597278908) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 16443449557) (lf 3522845)) (node (lf 3422740499) (lf 100617327796375) (lf 139103053766869) (lf 3408231)) (node (lf 50031738740763) (lf 56630151028807) (lf 132506789404841) (lf 138548129792016)) (node (lf 417827) (lf 15906611405) (lf 16443662547) (lf 14631067738))) (node (node (node (lf 110511187370119) (lf 15435874405) (lf 110511187370119) (lf 110511187370119)) (lf 3288719403) (lf 119311441748167) (lf 3211569)) (node (lf 86321931657363) (lf 102816351084699) (lf 6375989279) (lf 3457393)) (node (lf 120409073868939) (lf 1035945575865442438) (lf 129758144315562) (lf 16107372656)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 1135041812513980628) (lf 113261375242286))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 7583703057) (lf 14564368537) (lf 3547567)) (node (lf 100615985504407) (lf 103916399665309) (lf 1053968771944571042) (lf 3219847)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 139104127639725) (lf 128653330300956)) (node (lf 11879653513) (lf 132505178546321) (lf 2072701) (lf 1876150))) (node (node (lf 3154370567) (lf 1378133375235407890) (lf 990912328639266970) (lf 3424599)) (node (lf 119307280507017) (lf 401441) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 2214846493) (lf 1053955576194228362) (lf 13577312604388730732592) (lf 128653464518686)) (node (lf 129204361732267) (lf 133605361377491) (lf 25636356158) (lf 138550948364346)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 16443416725) (lf 3178789)) (node (lf 5570453523) (lf 100617260679318) (lf 14832803997) (lf 3178857)) (node (lf 120407194837147) (lf 56630151012359) (lf 1049465172316979368) (lf 1335448)) (node (lf 1466531) (lf 5302214727) (lf 16309313715) (lf 15436374118))) (node (node (node (lf 756688309946753158) (lf 16108003440) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524510375) (lf 118211661586583) (lf 3309875)) (node (lf 117110136316053) (lf 103366643761306) (lf 14564335777) (lf 3391859)) (node (lf 8043618172539877081226) (lf 7047028807) (lf 62129722712141) (lf 10469269532)) (node (lf 1324114368157466630) (lf 114912858316945) (lf 1990887) (lf 15369355310))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 52233044189267) (lf 3293509)) (node (lf 100615985488019) (lf 139100906021021) (lf 827491) (lf 3473789)) (node (lf 2214846491) (lf 50033081278475) (lf 9298240007368016167116) (lf 10603487262)) (node (lf 32438747504683) (lf 50033618231379) (lf 1711436585663037500) (lf 16241836146))) (node (node (lf 1187857) (lf 133603213615283) (lf 1810525) (lf 3391835)) (node (lf 972861642219094152) (lf 680003) (lf 128108608413863) (lf 12214992912)) (node (lf 88521357631633) (lf 6241755211) (lf 132506990739664) (lf 11677319203)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 3227907) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 119860592590926) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 6241820755) (lf 3482023)) (node (lf 792721505079361672) (lf 8929061900174174208146) (lf 68725718556701) (lf 3318163)) (node (lf 50029859676187) (lf 1876169) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 88521223381137) (lf 14027432139) (lf 1990771) (lf 12483584058))) (node (node (node (lf 13355786375) (lf 14630559834) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 52232775721031) (lf 3326245)) (node (lf 10403111059) (lf 11584834534455804051498) (lf 139103053652125) (lf 3457387)) (node (lf 120409073885339) (lf 127007083520135) (lf 1630362445917470794) (lf 13825671246)) (node (lf 1482915) (lf 114363102478534) (lf 7852679253) (lf 16241279011))) (node (node (node (lf 221195) (lf 128658296356966) (lf 221195) (lf 221195)) (lf 11745444006) (lf 5973401685) (lf 3522875)) (node (lf 47830836371463) (lf 4094124061) (lf 14497218720) (lf 3252619)) (node (lf 121506840682651) (lf 15638012103) (lf 110016382146554406048989228) (lf 10469531676)) (node (lf 100617059360903) (lf 14027448465) (lf 1761463) (lf 138550143057966))) (node (node (lf 5301739531) (lf 797232803100295312) (lf 12765570287955624935450) (lf 3490127)) (node (lf 118209782145159) (lf 516143) (lf 1908965) (lf 3408255)) (node (lf 88521357615255) (lf 129207314784459) (lf 1974385) (lf 10603749406)) (node (lf 58827026554891) (lf 63227757748243) (lf 139104127525053) (lf 119859250413626)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 16443416787) (lf 3244303)) (node (lf 936845490254913672) (lf 12685058197) (lf 14832853197) (lf 3309923)) (node (lf 50029859659795) (lf 125358554317000) (lf 7584161865) (lf 128652524994576)) (node (lf 725166411895472272) (lf 14832771277) (lf 1666395641519685682) (lf 14362001443))) (node (node (node (lf 891803995751907463) (lf 131956025983066) (lf 891803995751907463) (lf 891803995751907463)) (lf 8707709976289488486540) (lf 12617996333166656897046) (lf 3309867)) (node (lf 14161240211) (lf 103916399648939) (lf 6376087583) (lf 3375473)) (node (lf 120407194820747) (lf 1035945575865450695) (lf 130307900137643) (lf 1876120)) (node (lf 1482925) (lf 1712209) (lf 139104664576213) (lf 12215238702))) (node (node (node (lf 13624254603) (lf 131957099724906) (lf 13624254603) (lf 13624254603)) (lf 7583703087) (lf 14564384969) (lf 3440961)) (node (lf 100615582834835) (lf 4094009373) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 132507057873101) (lf 10469810204)) (node (lf 8486322021408760414342) (lf 132505178579089) (lf 958553) (lf 14362787926))) (node (node (lf 5301985297) (lf 1080961228892078224) (lf 121510733373595) (lf 3293523)) (node (lf 7896026205551489900678) (lf 516145) (lf 57731273482311) (lf 3539327)) (node (lf 10738720918) (lf 129207314768011) (lf 1657386792527921200) (lf 10604027934)) (node (lf 90068884532266470469812234) (lf 118211795902611) (lf 139104060407996) (lf 128655343566906)))) (node (node (node (node (lf 188423) (lf 119861129461846) (lf 188423) (lf 188423)) (lf 7315267629) (lf 14564368533) (lf 3359007)) (node (lf 5570224147) (lf 12282388647) (lf 139103053766861) (lf 3424615)) (node (lf 87421711769747) (lf 56630687899719) (lf 132506789159081) (lf 10470227996)) (node (lf 811043) (lf 14832738445) (lf 16443662515) (lf 1876003))) (node (node (node (lf 92919001391241) (lf 15436914790) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 14564384979) (lf 3309873)) (node (lf 117108257235091) (lf 846779546229620890) (lf 14832836817) (lf 3482023)) (node (lf 6862900449933387776138) (lf 1646665) (lf 129207784521898) (lf 16241590386)) (node (lf 1368103) (lf 12396576851988690042896) (lf 1135041812513980596) (lf 117659421818926))) (node (node (node (lf 86321394720907) (lf 138554572243056) (lf 86321394720907) (lf 86321394720907)) (lf 11216124826914795126800) (lf 14564270233) (lf 3178821)) (node (lf 118208171548823) (lf 139100906021045) (lf 1089997568963535010) (lf 3375485)) (node (lf 8117414157133615890572) (lf 1663051) (lf 139104396091597) (lf 131951865233436)) (node (lf 15637815465) (lf 16174948497) (lf 68727329366109) (lf 15436529766))) (node (node (lf 5301854215) (lf 1378164161560985618) (lf 120960977617050) (lf 3473751)) (node (lf 720660063086346376) (lf 1441185969645944864) (lf 1612345298024710182) (lf 9663963152)) (node (lf 2214846481) (lf 1053962173263995018) (lf 132507057856689) (lf 131951999451166)) (node (lf 102815948431499) (lf 120410953375891) (lf 3162371) (lf 13825065027)))) (node (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 9003002018649834406036) (lf 3195173)) (node (lf 10134659219) (lf 1531963) (lf 16980353229) (lf 3260777)) (node (lf 102814874558611) (lf 56630687883271) (lf 1080992018976014504) (lf 11678187566)) (node (lf 1859747) (lf 12322848423588720623686) (lf 16309182643) (lf 15704342563))) (node (node (node (lf 900812294115631238) (lf 16241279077) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 14430134423) (lf 3359035)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 14765719760) (lf 3424627)) (node (lf 1286173) (lf 5973352521) (lf 62129722712109) (lf 10940022812)) (node (lf 100617059377319) (lf 14027448521) (lf 1990871) (lf 126455514972206))) (node (node (lf 112711552868493) (lf 132503030849705) (lf 51133398278219) (lf 3342661)) (node (lf 118208171532435) (lf 139100905971869) (lf 860261) (lf 3506557)) (node (lf 2214846487) (lf 58829979607051) (lf 9298240007368016167084) (lf 10940039198)) (node (lf 58827026571307) (lf 63227757764691) (lf 1711436585662906428) (lf 16912924796))) (node (node (lf 97316510998665) (lf 102816619585683) (lf 68725718605909) (lf 3440987)) (node (lf 972865490711134344) (lf 811075) (lf 15504007367) (lf 102264245534736)) (node (lf 10805829789) (lf 7315497035) (lf 132506990739632) (lf 11678277678)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 3260675) (lf 15704342595))))) (node (node (node (node (node (lf 1204359) (lf 13825253454) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 6241853525) (lf 3514795)) (node (lf 936836693155217544) (lf 12685058227) (lf 68725718491165) (lf 3514795)) (node (lf 50029725442067) (lf 1745101) (lf 1908841) (lf 9664503824)) (node (lf 10805813401) (lf 14832738507) (lf 64329148424243) (lf 1335363))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 52232641470535) (lf 3162407)) (node (lf 12013723795) (lf 11584834534455804051482) (lf 9298154428528259072156) (lf 3244397)) (node (lf 102815008776339) (lf 127008023109831) (lf 1630362445917470762) (lf 14362542166)) (node (lf 1417385) (lf 13960339658) (lf 68727329415253) (lf 16241680498))) (node (node (node (lf 352267) (lf 131956831289446) (lf 352267) (lf 352267)) (lf 1450033) (lf 5973401673) (lf 3350935)) (node (lf 1252017190627065862) (lf 8389107771) (lf 120960776274080) (lf 3375481)) (node (lf 103914386186389) (lf 14564335817) (lf 110016824868412175078228012) (lf 113260167282716)) (node (lf 127005875364007) (lf 132505178595473) (lf 133056343752886) (lf 12483739706))) (node (node (lf 5301739527) (lf 1080961229026328744) (lf 12765570287405265141786) (lf 3244369)) (node (lf 7895918115861830975622) (lf 516127) (lf 1941733) (lf 3441023)) (node (lf 87971601793174) (lf 129207314800843) (lf 62129722695761) (lf 113260301500446)) (node (lf 58827831861259) (lf 63228026183699) (lf 139104597410012) (lf 12483076154)))) (node (node (node (node (lf 1335443) (lf 131955220676686) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 14295916693) (lf 3211543)) (node (lf 1204243) (lf 16443220149) (lf 16980353243) (lf 3342691)) (node (lf 32437673615371) (lf 1630279) (lf 13282160193960349040712) (lf 131951059927056)) (node (lf 319523) (lf 15906513101) (lf 1666395090623021106) (lf 14362632278))) (node (node (node (lf 84122371432583) (lf 133055537627226) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 12617996333166656798742) (lf 3457327)) (node (lf 14161436819) (lf 103916399648923) (lf 6376054863) (lf 3408241)) (node (lf 120409073901723) (lf 1035941177416278150) (lf 129758144512202) (lf 15436284006)) (node (lf 1876141) (lf 62127843434573) (lf 134706483601589) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 3288702993) (lf 14564384921) (lf 3473729)) (node (lf 118207768879251) (lf 8389107757) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 132507057873069) (lf 15369207836)) (node (lf 11879653543) (lf 16174948553) (lf 860249) (lf 14631223386))) (node (node (lf 3154370571) (lf 1466419) (lf 120410684874907) (lf 3359063)) (node (lf 7896026205551422750854) (lf 499761) (lf 1612345848116297798) (lf 10201726992)) (node (lf 10671571094) (lf 1053962173398221003) (lf 1657386792527724592) (lf 15369224222)) (node (lf 102816082665643) (lf 133605361361107) (lf 1139544861982818492) (lf 131953878499386)))) (node (node (node (node (lf 319495) (lf 14362124374) (lf 319495) (lf 319495)) (lf 7315365933) (lf 16443482325) (lf 3490079)) (node (lf 3422773267) (lf 12282388631) (lf 139103053766813) (lf 3457383)) (node (lf 87421711769739) (lf 56630687948871) (lf 1080992019110461640) (lf 10604445726)) (node (lf 1368227) (lf 15906480269) (lf 134706483716307) (lf 1876131))) (node (node (node (lf 110511187435657) (lf 15705350250) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 14564384967) (lf 3162419)) (node (lf 99516339658901) (lf 103366643826858) (lf 14832836769) (lf 3539313)) (node (lf 8043492070650799079562) (lf 5436416071) (lf 1941613) (lf 16912679036)) (node (lf 56628003266567) (lf 14027448525) (lf 1103514964915290292) (lf 119858445107246))) (node (node (node (lf 95117487743115) (lf 138554706460786) (lf 95117487743115) (lf 95117487743115)) (lf 97318524526737) (lf 977398781112287384) (lf 3227973)) (node (lf 100615582834823) (lf 103916399599773) (lf 1089999767986790562) (lf 3391869)) (node (lf 1302559) (lf 50033081294923) (lf 139104396091565) (lf 133051376877596)) (node (lf 1044931881915957384) (lf 8855378520966094717072) (lf 68726792364093) (lf 15704965226))) (node (node (lf 5301985311) (lf 102816619602099) (lf 120960977551514) (lf 3490135)) (node (lf 7969714099905612644488) (lf 581699) (lf 15638257863) (lf 10939924496)) (node (lf 2214830097) (lf 1053962173398212746) (lf 132507057660081) (lf 133051511095326)) (node (lf 129205167038635) (lf 133605361344659) (lf 3187075) (lf 14362001475)))) (node (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 1761367) (lf 3227941)) (node (lf 10403094675) (lf 33539064487979) (lf 14832738461) (lf 3359083)) (node (lf 120407060603027) (lf 118211393167559) (lf 1925227) (lf 1491096)) (node (lf 160535408902178) (lf 114912858300615) (lf 1099011914909499570) (lf 15704809578))) (node (node (node (lf 900812294652502150) (lf 16242221170) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688294) (lf 14430036119) (lf 3391803)) (node (lf 954862087519248530) (lf 102816283967642) (lf 120960776274080) (lf 3473779)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 68726792478765) (lf 95667980976156)) (node (lf 96218610196615) (lf 132505178595529) (lf 1990839) (lf 128654538260526))) (node (node (lf 918828891648401546) (lf 132503030849681) (lf 51133398212635) (lf 3244363)) (node (lf 100615985488007) (lf 851282596235411612) (lf 893029) (lf 3539325)) (node (lf 2080595991) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 95668115193886)) (node (lf 58827831877675) (lf 63228026200147) (lf 1711436585126035516) (lf 12482797626))) (node (node (lf 97317584773257) (lf 133603213631667) (lf 51133398294557) (lf 3473755)) (node (lf 972865490711117960) (lf 11953940565911115726914) (lf 15504007335) (lf 9664225296)) (node (lf 88521357598865) (lf 6241787981) (lf 132506990543024) (lf 1490979)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 3293443) (lf 16107044931))))) (node (node (node (node (node (lf 1335431) (lf 15369617486) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14564368595) (lf 3547567)) (node (lf 936845489248239752) (lf 12148170901) (lf 12839352759550854397980) (lf 3162467)) (node (lf 50031738724379) (lf 1876173) (lf 7584161895) (lf 15369109520)) (node (lf 10805813393) (lf 15906480331) (lf 1666395641519816786) (lf 13825064995))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 47834326425623) (lf 3211559)) (node (lf 14161207443) (lf 11584834534455803985946) (lf 6376087639) (lf 3342701)) (node (lf 120407194820755) (lf 118211393151111) (lf 1630362445917274154) (lf 14630977626)) (node (lf 1482921) (lf 13960339654) (lf 8389566549) (lf 16912449571))) (node (node (node (lf 614411) (lf 133056342933606) (lf 614411) (lf 614411)) (lf 3288719405) (lf 14564384981) (lf 3375425)) (node (lf 1252047976952643590) (lf 68723570860077) (lf 1859683) (lf 3408249)) (node (lf 121508719763613) (lf 15638077641) (lf 110016824881924623227781164) (lf 117658213859356)) (node (lf 127005338427527) (lf 16174948557) (lf 7852597337) (lf 1491011))) (node (node (lf 3154370577) (lf 1080961229026328720) (lf 121510733439179) (lf 3342673)) (node (lf 7896026205551489900690) (lf 4228341807) (lf 2007269) (lf 3473791)) (node (lf 87971601793174) (lf 120410416439435) (lf 62129722695729) (lf 117658348077086)) (node (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 139104597409980) (lf 15369453626)))) (node (node (node (node (lf 89070240874630) (lf 133054732320846) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 14832836821) (lf 3277079)) (node (lf 3422724115) (lf 1098981675319574676) (lf 14832853149) (lf 3359079)) (node (lf 50029859659787) (lf 47834058006599) (lf 132506789404873) (lf 133050571571216)) (node (lf 352291) (lf 14027432077) (lf 16443662563) (lf 14630469667))) (node (node (node (lf 92919001325703) (lf 138553095848026) (lf 92919001325703) (lf 92919001325703)) (lf 26941189349415) (lf 12617996332616565440534) (lf 3522863)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 6376054815) (lf 3441009)) (node (lf 120409073868947) (lf 1035945575462789254) (lf 129758144512170) (lf 15704719466)) (node (lf 1876149) (lf 62127843434569) (lf 139104664330421) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 7583703085) (lf 119311441666201) (lf 3522881)) (node (lf 87421443301511) (lf 8389107741) (lf 133606435250403) (lf 3187075)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 139104127639757) (lf 126454307012636)) (node (lf 15637749927) (lf 14027399313) (lf 206715971502168) (lf 1491045))) (node (node (lf 5301854219) (lf 63225878437907) (lf 120960977617098) (lf 3408215)) (node (lf 88520954929301) (lf 499745) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 1318945) (lf 981897982156300426) (lf 1657386792259289136) (lf 126454441230366)) (node (lf 96218878664843) (lf 120410819158163) (lf 778303) (lf 133053390143546)))) (node (node (node (node (lf 581639) (lf 15369683030) (lf 581639) (lf 581639)) (lf 11879686315) (lf 14832803989) (lf 3522847)) (node (lf 5570256915) (lf 12282290327) (lf 16980353237) (lf 3506535)) (node (lf 102815008792731) (lf 47834057990151) (lf 1080992019110461608) (lf 1245219)) (node (lf 1400995) (lf 1695823) (lf 134706483585203) (lf 15435874339))) (node (node (node (lf 110512261243017) (lf 16107044965) (lf 110512261243017) (lf 110512261243017)) (lf 11142112670088899674150) (lf 14430134471) (lf 3277107)) (node (lf 117108525703317) (lf 103366643826842) (lf 14832771233) (lf 3359091)) (node (lf 8043618171440365453450) (lf 5973286983) (lf 68727060930667) (lf 86871887822876)) (node (lf 1324083581831888902) (lf 132505178595533) (lf 1135041811574325428) (lf 11677769774))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 1794139) (lf 3260741)) (node (lf 118207768879239) (lf 139100906021037) (lf 1876069) (lf 3416479)) (node (lf 18144022454295) (lf 58829979639883) (lf 139104127393965) (lf 138548935098396)) (node (lf 1400875) (lf 1728595) (lf 1711436585663037532) (lf 16107618416))) (node (node (lf 9961593105863934033926) (lf 102816485367955) (lf 120410617757850) (lf 3359067)) (node (lf 972865490711134356) (lf 614467) (lf 15638257831) (lf 95667175669776)) (node (lf 88521357631641) (lf 1679437) (lf 132506789224625) (lf 138549069316126)) (node (lf 102816082649227) (lf 981902380739747986) (lf 3195139) (lf 1876035)))) (node (node (node (node (lf 10134560903) (lf 133055269191766) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 52232775721043) (lf 3260709)) (node (lf 12013707411) (lf 33539064487963) (lf 16980353181) (lf 3391851)) (node (lf 102814874558603) (lf 127007486189767) (lf 59930565173323) (lf 12483493946)) (node (lf 1384611) (lf 114363102478534) (lf 2007157) (lf 16107044899))) (node (node (node (lf 900812294652559497) (lf 16912449637) (lf 900812294652559497) (lf 900812294652559497)) (lf 11812593834) (lf 972895731106496662) (lf 3440955)) (node (lf 1237015) (lf 1548349) (lf 14765719712) (lf 3506547)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 68727060930637) (lf 12215091228)) (node (lf 127005338443943) (lf 114912858284177) (lf 1892567) (lf 131953073193006))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 12765570287955625001034) (lf 3342667)) (node (lf 118208171532423) (lf 1135011022027194524) (lf 958565) (lf 3359103)) (node (lf 6375596059) (lf 120410416455883) (lf 9298226494919463764140) (lf 12215107614)) (node (lf 32438747488267) (lf 63228026216531) (lf 139104664527069) (lf 113262180548666))) (node (node (lf 114910844559497) (lf 133603213598867) (lf 68725718605901) (lf 3490139)) (node (lf 1269787) (lf 1679561) (lf 127008828350631) (lf 113259361976336)) (node (lf 10805829785) (lf 7315529805) (lf 132506722107568) (lf 1491107)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3326211) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e128824b0ded 0x216617a82fb09d9 0x216e0c6819309dd 0xe9242ec3450615) (w 0xcfc1d2485f8756 0x215c2b748618752 0x1a3e370868e90c7 0x191a309c6e10c25)) (q (w 0x4440b048658dc2 0x181c327486785ca 0x21a607f82b68c9f 0x1aba435c6cb0d91) (w 0xe9a357c6c90d96 0x113c18546c9868e 0x21b617187aa889f 0x1fa2437c5070b9d))) (q (q (w 0x17c2438c8270222 0x1b7a439c6090dbe 0x1a3c36248758dc2 0x21de283886f09da) (w 0x188243cc6e10c75 0xbf40ce86590d06 0x21f6301869490f7 0x21d4362487f89e6)) (q (w 0x220643788758be2 0xea2441c36508dd 0xe0c42e4885861a 0xe9a444c3a7110f) (w 0x1b84355488b8706 0x15bc447c6df111b 0xefc18548918be2 0x181c30b43b98772)))) (q (q (q (w 0x187436186a4877f 0x90a2a2c19d0a8a 0x44c0b4489383f2 0x225e37485f0912b) (w 0x185c2f886070dd5 0x226616187528c2f 0x5a244dc30d074d 0x1d8244ec16b0146)) (q (w 0x5aa44fc75d03f2 0xb843e248a1819e 0x222644483a89147 0x218a452c3670751) (w 0xb843d648638a0e 0x9fc00748a785c6 0xf0c1d348a98332 0x22b60c0816a9157))) (q (q (w 0x186431ac6cf0c69 0x5b2139c19d04e6 0x95c11f48af81c2 0x21a615f88689163) (w 0x22ce10c821d0bcd 0x15e245ac8790c8d 0x101c44348b78a92 0x11d423984bf0982)) (q (w 0x22ee36186549173 0x121e24382fd0d02 0x130a340c5490a59 0xf0426148bd88a6) (w 0x230616c82b6917f 0x3a461c0d302d5 0xb8417948c58f1a 0x19863598660918f))))) (q (q (q (q (w 0x198a464c3cd0985 0x1b5c32446638d0a 0x233617988cb8daa 0x19da467c4a70ed1) (w 0x181432048d18dc2 0x18f636b863c8c83 0x3a320c6410cfd 0x234436947918f22)) (q (w 0x23563d4800e91a7 0xc2a3c1c783001d 0x126c24b88d78776 0x235a46cc4bf0986) (w 0x1b942f848d78916 0x126c1da84c08dcb 0x236422984510616 0x126c24b830a91b7))) (q (q (w 0x124c1af847491bb 0x1126224844e91bf 0x113e25484ad1025 0x12a440b88db1001) (w 0x180c31648e1894e 0x238e1da830a8c5b 0x23963bb84af1041 0x239e3b284af1001)) (q (w 0x239c25884ad0ecd 0x1f2c25387cc91cf 0x205c253882491d3 0x1e563ca800e91d7) (w 0x4ac00748ed8616 0x12b43c68813024e 0x137429148ef8952 0x139c2f248f189b2)))) (q (q (q (w 0x1b2c33848f389ca 0x19b6370866c8ce3 0xe342f248f58d8a 0x3a47bc30b0b6a) (w 0x1acc373477f8efe 0x18be303862e91f3 0xc2a0f7c1ef047d 0x1b5c36a48fb8926)) (q (w 0x1816302861491fb 0x1f6a30ac12902d1 0x23fe3e887c911b6 0x1e3640b878d0361) (w 0x240627284e70bcd 0x1ea642087a90361 0x18060ce86010c45 0x11ca311c36708e9))) (q (q (w 0x3240b34903814e 0x5b2483c125120b 0x4943c84909825a 0x8f2485c12d0252) (w 0x4a40b6490d83f2 0x24460fc8530921f 0x59a489c0e102d5 0x7141204915824e)) (q (w 0x24661e688dc922f 0xe9a33cc6d70cf1 0xc741d3491b864a 0x1f6c48c87d6923b) (w 0x52405e49198fa2 0x1eca0a4c28b082e 0x205a48fc75d095e 0x1d72490c76d095e)))))) (q (q (q (q (q (w 0x1d9a491c7b10962 0x12ac40948cf919e 0x11ba467c8cf095e 0x714121492586ce) (w 0x211c1ef8826924f 0xb1416187569253 0xbcc43286de9257 0x24b616788658be2)) (q (w 0x24be3f482c30e9d 0x24c63aa82c30fdd 0x24ce39e82cf0f85 0x24d617282e30eb9) (w 0x3a278c50709e1 0x1e24007477b8ef6 0x24de26487708f13 0x7dc11f49398eea))) (q (q (w 0x7260ca81c89277 0x15f42bd83470a31 0x1ba634286e8927b 0x15fa49fc2750569) (w 0x1ac24a0c3450696 0x89c29849438c06 0x1b8434e49458432 0xe9a4a4c6c5128f)) (q (w 0x18ec153494b8652 0x78415346098c12 0xe742bc463b8592 0x1aee36586ba929b) (w 0x223434e463f8c7e 0x2236292869d8ad6 0xe9a35bc6e10d6d 0x251c369494f864e)))) (q (q (q (w 0x1adc35549518a46 0x2556272855e92a7 0x8fa4abc8fd0d8d 0x22d4152495983da) (w 0xaf410c820292b7 0x1b3c2f9495d856e 0x674000861912bf 0x76e0ed81e312c3)) (q (w 0x1a420f1c6d70d71 0x1dda35cc6b90dae 0x16f440f49638b42 0x1f624b3c7cb12cb) (w 0x259c4b4c5c30b76 0x25ae136829892cf 0x17ce2fa85f30001 0x17042fac33f065d))) (q (q (w 0xd9c07483a9074a 0x1ab24b6c0030012 0x25b40b6496f91fa 0x25c601383a692db) (w 0x240e093890302d9 0x162a4b6c12b12d9 0x17d41d249738b42 0x85c10245f58752)) (q (w 0x25364a6850292eb 0x25d612189750481 0x25de0ca81970485 0xd7c1d4497592ea) (w 0x25ee1de830a92f3 0x176a303c6070c85 0x2fc0b646438b42 0x25fe06c816c92fb))))) (q (q (q (q (w 0x26060cd84e109a5 0x14ca4c1c2c50bb1 0xea24c2c04d009e 0x1524297498786ca) (w 0x180e301864c9313 0x8fa4c5c59f0bc9 0x180c358498d83f2 0x1ac615f85e88c07)) (q (w 0x5b24c7c5490bc9 0x17042694991814e 0x124447d49938b7a 0x16d24cac46f11f7) (w 0x33421f49978822 0x14d44c540cd8892 0x167c2f444498b0e 0x266609784729317))) (q (q (w 0x10dc18e88fb1249 0x1a8a4cdc3670752 0xa342f246a38d66 0x88c11f46b38bd6) (w 0x87c11f499d843a 0x17ac4d0c219133f 0x73411f49a3933a 0x73401281ca934b)) (q (w 0x90a4d3c23f0486 0x26ae4ba89a9809a 0x26b600789770ef5 0x11da34fc6d70d3d) (w 0xfe24d7c16d0876 0xef41d349b18816 0x26d62ba855c9367 0x26de15f85350bd5)))) (q (q (q (w 0x17aa4dcc6070545 0x1b3c33449bb882a 0x19a617e83e70ca6 0x235a4dec5a11021) (w 0x12fc26188d78912 0x27061e084ba937f 0xd9423b49c3891a 0xaf40cb895c938b)) (q (w 0x1efc124870c92bb 0x2726116824b138f 0x17724e3c857138d 0xc7c1d349cb8a6e) (w 0x273e29b856c939b 0xea2349c6cb0d25 0x122c18546cb864a 0x274e207830a93a3))) (q (q (w 0x5b24eac04d047d 0x6ac13549d7824e 0x15f40e9851893b3 0x104418549db8af2) (w 0x277e20884be93bb 0x2786223844b0615 0x13024f1c21f05b9 0xf042be49e582f6)) (q (w 0x27a61a0830a93cf 0x27424f5c9e1087d 0x69413349ed8912 0x1124291426784d2) (w 0x112602783a484d3 0x17724f7c1fb0485 0x1a8c293495192a2 0x27ce1a083a693e3))))))) (q (q (q (q (q (q (w 0xeec47149f58986 0x27de1e0839e91c7 0x27e63c884a71189 0x194a38cc719001d) (w 0x194e17e800112be 0x16de2f0828d0b6d 0xc2a0cfc19f001d 0x4ac0b445e1879a)) (q (w 0x1f3425487c892bf 0x130c1c584be93f7 0xbfc182845513fb 0x200c253880093ff) (w 0x12b4403444f889e 0x12b44624a01902e 0x9f415e4a038f12 0x13041a284be940b))) (q (q (w 0x282620885e4940f 0x206a505c40708dd 0x1bfa506c80b095a 0x1eca507c701095a) (w 0x2032508c7b1095a 0x1d1a509c81d095a 0x1ed250ac813020e 0x1c9a50bc7b3094e)) (q (w 0x5a250cc725094e 0x13842684a1b8302 0x256e4ad88c689a3 0xe7a483c17f120d) (w 0x12342f44a1d86ca 0x288603386f8943f 0x288e23b838508e5 0x1b8a27fc4ff1301)))) (q (q (q (w 0x17c422f8a258cf2 0x16ec2df84d2944f 0xd541ac865289a7 0x28ae11385e49453) (w 0x11cc237804f06e1 0xa242cb85b4945b 0x157e1c8855e945f 0x1992518c5370a45)) (q (w 0x19961d982fd1176 0x22ee1f083d90ca5 0x28ce22984510615 0x118a2f0c3c70bc1) (w 0x157a51ac3570206 0x28de2bf85790446 0x28e6144828d0569 0xba6174810102c1))) (q (q (w 0x1afa4d2c9a50485 0x1afe33f85870d0a 0x5aa51dc54f0a59 0x4640b44a3d82fa) (w 0x290630b8160947f 0x19d2521c2bf0571 0x219a374c5f10dd2 0x1b8c2f846178c2e)) (q (w 0x1b5636a86d70dc7 0x2e407c46d78bae 0x196e32d82fc8173 0x13b42f888f90d29) (w 0x177234ac7bf0a0e 0xf041d248cb9196 0x19d6342867491f3 0x3a2522c1890985))))) (q (q (q (q (w 0x291e0b4816d02fe 0x1d72524c5bd0f55 0x293637b8a4b80d2 0x1baa527c18902fe) (w 0x17c41548a518c0e 0x29560bf893494a7 0x295e43786af0ad1 0x29663dd87bf0a0e)) (q (w 0x1cf252dc16f02d1 0xf041d34a5d8592 0x29861d5856894bf 0x2282531c2c90549) (w 0x5fc3ae4a6582fe 0xe441c684ba94cf 0x223e44785f094d3 0x215c535c1890e35))) (q (q (w 0x29be533871a94db 0x1bda538c50709d9 0x195417e4a738312 0x15a44b785d68cab) (w 0x29de1b083a494eb 0x11ba53cc30b11c6 0x293253dc3630916 0xc341d14a4d82f6)) (q (w 0x29f608884628747 0xc4432cc65905f9 0x17c2188c4ed0d06 0x1a1433f46e78dce) (w 0x1a1609884768cff 0x1efa528ca510be1 0x1a543dd4a7f9102 0x29fe53f87ba8d2b)))) (q (q (q (w 0x1b7c37086ab10c5 0x1b7e3df87bb0be2 0xdba540ca6b07a9 0x2a0e297852d00a2) (w 0xa92542c0d102d5 0x29cc25e4a8794a2 0x229a539c3ab0762 0x1792453c935025a)) (q (w 0x28942304a89892e 0x103c2614a258be2 0x14142bd4a8b8982 0x2a3e46e85e4951b) (w 0xe6a548c3c310c5 0x293c22a4a93862a 0xaac10c81fe952b 0x23d647a8428952f))) (q (q (w 0x1b4c54cc9330bb5 0x40c23086770dc2 0x19de3e1873d0952 0x1342370c3ab1521) (w 0x66414144d18336 0x16c627385b08507 0x13522dac4e70b69 0x66414044d58336)) (q (w 0x7fe0cb81fe8503 0x812100c1970401 0x65c1014205832e 0x72e0ca81ca8407) (w 0x15722d9c4e70b65 0x138c28b455d89ca 0x145627185148a2f 0x158228dc4e30a35)))))) (q (q (q (q (q (w 0x13942ac456189ca 0x156e272855a8ab3 0x265a28cc4e30a31 0x66c4c9499789ce) (w 0x28be2738a2e9327 0x134a2dbc4150b6d 0x66454b44d38336 0x7a60c781e89523)) (q (w 0x16a2286c4db0a19 0xbdc1ae45a989be 0x7ae0c781ea86bb 0x6da138c19104e1) (w 0x13742a341b7831a 0x150e26e85428a8f 0x79a1f3c2f907cd 0x6340dc41e7831e))) (q (q (w 0x132e0c984ca8373 0x26d2266c1930999 0x12ac43349b589ca 0x25de4bb89a690cf) (w 0x76a139c19104e5 0xbdc51441db831e 0x22ee17c88ba934f 0x247bc8f311ed)) (q (w 0x17fc00045fd8bfa 0x17de2fb80008bff 0x22fcc5f90001 0x18640ce40018bf6) (w 0x186630d819c8bf7 0x67230dc61d0339 0x18840ce461d8c3e 0xbf632b82fc833b)))) (q (q (q (w 0x18422f8c6eb0be1 0x1b3c34346118ca2 0x188636786248c3f 0x18622fbc6d10bed) (w 0x1b0c2fc46198da2 0x186e361861a8bf3 0x1a22312c6c30ca9 0x1aa434d46518d52)) (q (w 0x635480008cab 0xbf230ec6a90c39 0x1a0c33542fd8d52 0x17f634185fc8caf) (w 0x17fa32cc6830cb1 0x65400745ff8c8a 0x68e0d1800e832b 0x3a0cdc19b001d))) (q (q (w 0x6640074197832e 0x6860d0800e8333 0x3a322c785001d 0x1e64007466b8eb6) (w 0x1a1e3d2800e8d07 0x3a344c7a1001d 0x1e74007469b8e76 0x3e37a800e8d53)) (q (w 0x6c2003c0070361 0x340d8400b8016 0x6c617d84ca801b 0x6c2265c2fb0999) (w 0x136426541b189b2 0x133627084d48997 0x16da26ac40b145d 0xe344da45b789ce))))) (q (q (q (q (w 0xb9e173863a8d87 0x18ee22284430cb1 0x1b3e1d583c910c5 0x10ba368c44d0e35) (w 0x19e4338846502ba 0x21ba0aec6e30dca 0xd5c54946eb91ea 0x69428c857e8deb)) (q (w 0x276c39dc9550446 0x1e160838a628eb7 0x15ac3ccc2ed0bb1 0x1b9c371894311fa) (w 0x2c00381988f3b 0x1e960c2871a8f43 0x289a47ac6790dc5 0xcec43d49b586ae))) (q (q (w 0x255e4ab886e944f 0x18e2514c50910f5 0x29742ed46398cae 0x28be02682028caf) (w 0x297600480ab12b9 0x1182531c8730c8d 0x19e4434c5db10d2 0x2a4e43986e30da6)) (q (w 0x149a54bc88f0ad9 0x1a7c2ec84650542 0x21cc37186d30cf2 0x2a6e1af83a48543) (w 0x276a54ec0ff02d1 0x2a743ae4a9f8aa6 0x225c33f8a3508c6 0x88c4aa4a9d86ae)))) (q (q (q (w 0x1572550c5790afe 0x2a962f48aa3844e 0x215c2b64a899512 0x1802553c3ab0786) (w 0x24cc1794aa9859a 0x9c0b54aab90ae 0x2abe08a8168955b 0x118c232847f1175)) (q (w 0x18c3ae816901fe 0x1bdc18b830f00d2 0x13041d583d30736 0x15a2031c7790f6e) (w 0x120451a488f911e 0x2ace1c283a49563 0x2ea465c8cb05e5 0x5340a8809b0516))) (q (q (w 0x17fc3464ab582ce 0x2ae60c384c0956f 0x5aa55dc49d0792 0x191c46340df81be) (w 0x34003877a957b 0xb2c4b04abf8016 0xbcc00980610182 0x21cc302864702c2)) (q (w 0x4da560c9c7112e 0x14dc3df4ac3800a 0x2a5e29b8a96958b 0x11ba563c9c710c9) (w 0x23f42ed4ac98706 0x2a0c37089330d5a 0x29d429b87bd0a6a 0x126423c87bf0a0e)))))))) (q (q (q (q (q (q (q (w 0x1f0c3e085a10912 0x1eec3dc830b092e 0x1ab61d58a491302 0x194a370c3e5134d) (w 0xd641aa8105088a 0xc5422f84610852 0x21b42e187b307be 0x19b4468887300ca)) (q (w 0x12a449985db0da6 0xf041e987b10dee 0x1de43d787b70d5a 0x126439e847907fe) (w 0x1f042d084890f6a 0xc2c24b87c31492 0x1c6a032c7bb0f72 0x1b4c43986ad94aa))) (q (q (w 0x1f0c2d089330bb6 0x2b2e2e187aa94ab 0x11e45458a55142e 0x29243e084890932) (w 0x29563dc830b092e 0x2952566c8d308c1 0x5fc38d406580ca 0x2b3e36a85da94ab)) (q (w 0x11e42e0893310da 0x29243e085a10932 0x1ee418584970f86 0x16fc50b4ad180ca) (w 0xc2c244806515a2 0x19fc34b40658f72 0xd5c18a84ed08be 0x285e29a857c8d2f)))) (q (q (q (w 0xb240838acd0bb5 0x2b3e1648ace95a3 0x117c2c3851f0bad 0x1b1c46886b711fa) (w 0xe9a28fc5a10d8a 0xdcc00186c7865e 0x1e142c2846091a3 0x9b42c545858bb6)) (q (w 0x1e163718a9303c6 0xe644d384450851 0x19d452080c10186 0x1b8c33c8465112e) (w 0x37406c877a9527 0x2b5620585e895a7 0x120416788cd0bb5 0xb642f448cd8b42))) (q (q (w 0x2b6610e856095af 0x233256dc52d0a66 0x2a9a536c16f14da 0x191c35582f3136e) (w 0x1f0c1e1885710e6 0x1e9439e8a8114da 0x1efc356816f00ca 0x12ec25f8a490f82)) (q (w 0x14d42b449b780ca 0x1f0c4a185e5154f 0x1bac21485a10ce6 0x2962339c507062a) (w 0x5aa375c5a10a6e 0x17043d54a59817e 0x2b7e228871a95bb 0x26de3dc830b136e))))) (q (q (q (q (w 0xc2c56f8065097d 0x15245414ae18f72 0x1ec4527871a95c7 0x5fc5254a4f9382) (w 0xf4c572c6f70e36 0x293e0328a4e95cf 0x293a55bcab70361 0xc2c4db8ae115be)) (q (w 0x1bac3df49b78f72 0x19435684be8dd7 0x2b8606e816a949f 0x132443789491461) (w 0x229c23949498b42 0x1ee41858a4f080e 0x229e4db87b500ca 0x1edc23980ff1581))) (q (q (w 0x293e37b87790f5e 0x2b1e0b782cf158d 0x30c0608061156d 0x3fc2e381610b0e) (w 0x250c23a88630ae2 0x14741b286130d6e 0xbcc2ae86470c9a 0x179415f82270a6a)) (q (w 0x102c56387c3143e 0x1d7439e8a4f07ae 0x61442b86f707aa 0x1ebc38d818902fe) (w 0x1943dc830b0ef2 0x5bc3df8a490f82 0x2a0425d45718756 0x1d72309c065097e)))) (q (q (q (w 0x27ac05f81631482 0x11cc07f8613073a 0x1ee418583e908de 0x19425f816f0976) (w 0x1d74560873c949f 0x1ebc3db817f030a 0x1c6c37b816f0ef2 0x2a061e1847301fe)) (q (w 0xd9433688850851 0x89c179855d0c8e 0x1f0c50f85e5057e 0xf0c0b78857158e) (w 0x2a041eb87a50e7a 0x184c540840b0f7e 0x12ec52787b30ae2 0x1943dc830b097e))) (q (q (w 0x184e29687bc8ae3 0x1ed2336c46d0749 0x15c645389b70ae2 0x1ec2442c03b01f1) (w 0x12ec25f89c115ce 0x15c62b88065114f 0x15c24dbc3ab0981 0x15c63dc830b15be)) (q (w 0x12ac3ae8a55097d 0x5fc4614a4f8f6a 0x2a06536873c9187 0x1dea491ca551245) (w 0x247c4f580cd01ae 0xe7438d87b902fe 0x11bc239804f1246 0x1dee25d84bf149e)))))) (q (q (q (q (q (w 0x1dec1f48a55123d 0x15c456f8a4f097e 0x19603287b90616 0x94a2b8c1871499) (w 0x1c6c318817f1496 0x176410985370c32 0x191c36982c505e6 0x5bc3bc87b710e6)) (q (w 0x120456846318b42 0x150429f887a8ef7 0x27ae1ef87b29247 0x2b6a525caa50bc9) (w 0xb144324a4d86ca 0x12040838584949f 0xbcc301856e8b0b 0x40c240846094ab))) (q (q (w 0x2ade14685ea954b 0x1f0c47bc6b311ed 0x1efc3d2873d14da 0x194182838d078e) (w 0x19da560ca490f82 0x1cf42e885a10902 0x19e423e84608cef 0x11f608186e31526)) (q (w 0x1cf2549c28d0b69 0x27f2536ca6d0f4a 0x9144664ac78d5a 0xe4424e857d0e7a) (w 0x29b43df83c70976 0x19456389fd02de 0x12ea466ca490f82 0x23343e1849b1582)))) (q (q (q (w 0x1ed403289fd158e 0x3fc13682b6919b 0x1afe35f845e94db 0x1ee4296899310d9) (w 0x28dc56285d69583 0x173c33f85050db6 0x1ef41ab851f08be 0x1ee43d983df1582)) (q (w 0x29243e085a10ba2 0xe2c1c2839108f2 0xd5c4a4451f80ca 0x276c29687bf0f7a) (w 0x147c2df84d30f76 0x1ee41c883850716 0x147e0328a490f82 0xf7c3398add0f75))) (q (q (w 0x1efc1d584410f66 0x184a339c4c1078e 0x19cc2df84d30dd6 0xeac1c1838d078e) (w 0x17442d8851f0982 0xc1452487c10f72 0x23da28fc44100ca 0x1f0c24d84c1071a)) (q (w 0x1941828a490a3e 0x147e46687b50f62 0x15e428288750b9d 0x29fa309c5a10a96) (w 0x1b6e2d0867395ba 0x13043de84791369 0xf7c36d83c70c26 0x1bae52487c100ca))))) (q (q (q (q (w 0x110437586d10f65 0x2a4c2f546eb8f62 0x13041c688758bca 0x147c37587c30936) (w 0x1ed403283051492 0xe14296451f919a 0x23de3dc8abe8dd7 0x128e25084a30615)) (q (w 0x1a9a0b2c0ff02c9 0x103c5044a938c02 0x175a55fc8751413 0x1a942a14ac18a6e) (w 0xd0c19f85788a87 0x15f41a3857a8d4b 0x133e267852c958b 0xe6a2d4c5a90b9d))) (q (q (w 0xdc2563c37d06f2 0x14342e74ad1870e 0x161c04c83e68a1b 0xd8c29643e78b12) (w 0xe240424adb8a96 0xe041bc852295bf 0x2b062d08ac086f3 0x2b9e15e82d70405)) (q (w 0x165e2f48597056d 0x6da2c7c58f0a5d 0xa141404ae98c42 0xaf4576c2b915d7) (w 0xd141a588b695df 0x2bce1a5857895e3 0x7f457ac11f0571 0x11d405583f895ef)))) (q (q (q (w 0x122c1b18a7b15f3 0x114c38d4afb860a 0x178457fc4bb15fb 0x1b6c580c3010f72) (w 0xb1c2ec46db80ca 0x1a3431d86010a7e 0x10842c381b10d16 0x1c6c539839b062a)) (q (w 0x1de43d787b70882 0x198c36d87af8b42 0x1b8c44b86bb11fa 0xd4c58087bf0dca) (w 0x19428e87b308de 0x123c567873c8db7 0x19ca539c5a108f2 0x1aec47e86630f5e))) (q (q (w 0x1efc37286e3112e 0x2ac23a83531602 0xc0453986db07f2 0x16843d98afb00ca) (w 0x19ce28e87c30f82 0xf1c46684410c25 0x1e9428f461380ca 0x178426046db872e)) (q (w 0x15c450386da8f5f 0x1f0c2d0877b0e7a 0x1b6e3d987b507be 0x162c230829f0bb5) (w 0x1b8c35d867911fa 0xf7c36d84790dca 0x16843d986730f6a 0x1eba339c7c30f82))))))) (q (q (q (q (q (q (w 0x18c63dc83050c62 0x1f043188b0100c9 0x14dc4c146318f7a 0x1f042d086310f7e) (w 0x18c63de86e311fa 0x18c423c848f0cad 0x1b8c47e87c10b42 0x1e9403187be8c63)) (q (w 0xa8423c873d0a6e 0xf7c1ab89b50ef6 0x19e433186310f6a 0x19cc3de86e3112e) (w 0x1f0c3e085a10f66 0xa861a58aa080c7 0x231a031c0630f59 0x2924031463182de))) (q (q (w 0x1f0457d861280c7 0x14d42c0461380ca 0x24b417682450bb2 0x173c0c285050e7a) (w 0x12ec0b7844108aa 0xc142d087b90f5e 0x1b944358065078e 0x26d232bc6e311fa)) (q (w 0x11e424587b507be 0x19430987bd0cae 0x2a62309c7c10f66 0x11e424786e311fa) (w 0x1f042d08b010caf 0x1e12339c7c30c26 0x1ed41ef8b0108f2 0x1f042d087b30ce6)))) (q (q (q (w 0x184e3e180630c26 0x19ce23c848f1531 0x1ecc1ef85710ced 0x1b6e06189a68cef) (w 0x184a3c2c3150851 0x61449946139492 0x260e26084bb08aa 0x11bc23a812f07f1)) (q (w 0x14dc2ec89830706 0x16842458afb0f7a 0x19418287c30f82 0x19dc53384549307) (w 0x260c3da851f119a 0x1f0c1cb8065060a 0x1efc37188fd00c6 0x2bfa33bc7c10c26))) (q (q (w 0x168437188fd0ce6 0x2b452e46738f86 0xf3c56e86de9307 0x1b7e3e086730756) (w 0x21a22b8c5711501 0x9b42b88a0708f2 0x1b7c3da83df0b16 0x1aec03187b30cee)) (q (w 0x1b8c47e86790dca 0x1f042d086130f7e 0x215c49640638f86 0x5bc0c281890e7a) (w 0x18e52480628ae3 0x1bdc39e81751555 0x169c491461394d6 0x184a2d3c5dd0bb6))))) (q (q (q (q (w 0x14fc2b446138f4a 0x111c25f4677875a 0x184c25f46df8f5e 0x193c36888a70f7e) (w 0x195c309c0630be2 0x195e3e187c10b42 0x147e28f844b1191 0xbfc18087a50949)) (q (w 0xe5c28f84b5119a 0x2604541486980c6 0x24cc29a849d0b7e 0x2b042ed85d70f7a) (w 0x21a43df86e311fa 0x168432b861308f2 0x18c3e183970f82 0x2a82031c0630b76))) (q (q (w 0x21d2309c2ff0a1e 0x1304032838d060a 0xc5c4d34657940e 0x2fc215842f0886) (w 0x40c082875d02ce 0x19e4230845f01fe 0xf7c37286e30ce2 0x41619987790f6e)) (q (w 0x250c3de8aa71505 0xeac28386e7153a 0x130c3df87bb1302 0x1ecc225851f0b7e) (w 0x123439e87b5020a 0x11e446e849b093e 0x18c1cb87b90cae 0x1b441fc41058f82)))) (q (q (q (w 0x11bc23a84bb0156 0x18c43a8387071a 0xc1454a451f860a 0x147c46686d100ca) (w 0x2b9228fc10500ca 0x147c08284bb079e 0x21a61b884748caf 0x28b41fc80090156)) (q (w 0x195c57e851e914f 0x11f623e8a6e8a3f 0x22dc541850f1301 0x28d453746578a92) (w 0x41423c88970cfe 0x12343da849f0e7a 0x11f2466c0630a3e 0x5bc3bc87b707be))) (q (q (w 0xec4128856e88fb 0x141c53586f70ef3 0x11f43d985bf0f76 0x195c3df86e71286) (w 0x1cf43da88cd0f7a 0x126c24f848d096e 0x1ee4082851f11ba 0x29243e08063072e)) (q (w 0x3f404d80bc80c7 0xe4456c409b81f6 0x7a205ec52d0a66 0xbca082c61b0c52) (w 0xd4c134447d848a 0x9a6239847507ae 0x147e1f180c1085d 0x1bde207838b10b9)))))) (q (q (q (q (q (w 0x11ba3dbc54b0af1 0x25142f5485d95f2 0xb1446348cd8aa2 0x25161b18a3a9267) (w 0x28ee2a882d70bd5 0xad415c80a90501 0x1b9435d858694bb 0xc04182806494cf)) (q (w 0x1b861ee86e094d7 0x1eda3c2c3df0f09 0x1ba43c247b78bc2 0x29ce1c5830a8f0b) (w 0x179a540c0570105 0xd4c1d14a958aaa 0x161616485848747 0x293405e830510b9))) (q (q (w 0x2a761b283a49533 0x2a9e441840710b9 0x220a555c54b0615 0xd7c42e4acf880e) (w 0x2b9610e81fe95b3 0x2be620a840b1105 0x21d254cc3651531 0x2b3a57ec30b0a9e)) (q (w 0xc7c1cf4acf881e 0x2c0e12786009603 0xe9a582c4f5074d 0xe144e94b078686) (w 0x2c2e1c385789613 0x25ea586c3870749 0x2824185497b876e 0x2222587c54915e2)))) (q (q (q (w 0x13c0b448898682 0xe1c39d4b118752 0x2c2e5858aa08e77 0x2a8239dc73b13b5) (w 0x9c2589c3a70686 0x9b42c64b158c6e 0xcf619e84ec962f 0x11ca58cc3290751)) (q (w 0x16cc20d4b1b87de 0xc142a98874963b 0x2c861c6830a963f 0x17a42f2838d1545) (w 0x2c8e182855c9547 0xd7c46f866d08dd 0x237e4e6830a8cdb 0x10aa592c321074d))) (q (q (w 0x27ac2324b2787be 0xe941d38353064a 0x2ca61ef842893d7 0x19253fc5a114fd) (w 0x22a415b4b2b93e6 0x238c3d284c0965b 0x1ee403187b114d6 0x2cc606c8166965f)) (q (w 0x1ec453588e313e9 0x127403287b900c6 0x2ca24fac7a5165e 0x1ba61d3830d0dd2) (w 0x18c3d88a6b1111 0x276c53f48898f72 0x1ec453588e3064a 0xc9622087b900c6))))) (q (q (q (q (w 0x1b5a53fcab30949 0x16841d383250a6a 0x1ec453588e30896 0x1ed424087b900c6) (w 0xc964fa873d0f86 0x110419286e90f65 0x18c3d88a6b11c6 0xa9a192c7b50f72)) (q (w 0x29fc25d46418c82 0x1ee453588e3064a 0xc964fa80630f62 0x29ac4718a9b13c1) (w 0x1ba63dc80630f62 0x19ce245867300c9 0x18c3d88a6b11c6 0x11524fac3250f72))) (q (q (w 0x1efc53582ff0ae2 0x15c457f80648ae3 0x29ac47189f50982 0x1ba43dc80630f62) (w 0x2a822b8c7c3064a 0x1941a58341143a 0x2a6c3dc8a6b11c6 0x1ec453588e30ae2)) (q (w 0xd2e19287b900c6 0x238c1a586730975 0x18c3d887b914d6 0x29243e04325864a) (w 0x237457e4325864a 0x1ee453588890697 0x132434a4571864a 0xe9c4f5830d0f76)))) (q (q (q (w 0x18c3d88a6b11c6 0x1b4422a46738f72 0xc9446e84c102fe 0x1ec43dc8a6b11c6) (w 0x40c339469580c6 0x1e9439e86950eba 0x29ac47188dd0982 0xc943dc80630f62)) (q (w 0x1ef44f988970cfe 0x1ec453588e30ae2 0x1f043da87b900c6 0x29ac471891a8ae3) (w 0x16d42f646738f72 0x62413181ab043e 0x276c0e9867308aa 0x154c260857d0af2))) (q (q (w 0x29ac471806511ba 0x18c3d883250f72 0x29ac471857113e6 0x15c63dc80630f62) (w 0x19fc230810314dd 0x2b2c3d983df112e 0x1f0423c84c30f6a 0x15c425d849f0e7a)) (q (w 0x1ec43dc8a6b11c6 0x15c6524832500c6 0x19ce23784310741 0x123425d866d1655) (w 0x29ac47183250ae2 0x18e03187b10f72 0xfe2192c607054d 0x88c2f34571815a))))))))) (q (q (q (q (q (q (q (q (w 0x5c40b4875e8cdb 0x7dc15c469582de 0x1ba6089877e8da3 0x1f6a3aec1f90579) (w 0x14dc44647a5859e 0x1ed616485dc8f63 0xa9c3dcc1d7047d 0x1ef628589228f77)) (q (w 0xaf2374c1150dd1 0x180c4e747c383fa 0x223603a87c89113 0x17f24f5c2470bf5) (w 0xc2a4fac10b021e 0x12ec524c49d0932 0x29be123819c94d7 0x29fe15c82850579))) (q (q (w 0x2ace43982c31579 0x1f44006800b0efd 0x126c3d2873e957b 0x1c55e4acb893a) (w 0x2bf603487c8957b 0xae257fc25d047d 0x15d411f4b2b83f2 0x902597c1f91222)) (q (w 0x3240b64b338aee 0x13dc5994b35824e 0x2cde20383f69667 0x2ce64d281cb0485) (w 0x9ca59dc2850bd1 0xa41214b3d8132 0x13fe2c184fe967f 0x2742553c365154d)))) (q (q (q (w 0x2ac23749d1881e 0xdcc1d24b4188ea 0x2d1612e82409687 0x45c5a3c17b02d1) (w 0xea41c183729693 0x33c38e4b4b874e 0x2d3e5038454969b 0x1c745a8c17f02d5)) (q (w 0x4a4092877e96a7 0x14bc1c3836e96ab 0x165c2394b578a66 0x165e24a812305b2) (w 0x130255ec7d11579 0x9fc15b4b598786 0xe9c1c289e896b7 0x46c0a749e9874a))) (q (q (w 0x14040e54b5d85b2 0x9c21e80e896bf 0x2d8e0e781ca96c3 0xad25b2c1bf0479) (w 0x15f25b3c2b90152 0x89402e4b69843e 0x16d2112c14d029e 0x11ca5b5c5910816)) (q (w 0x78c1344b6d91f6 0xa8439d4b6f8d3e 0x2dce4a9856896e3 0x14925bac3bd073d) (w 0x1ae42c34b778a6a 0xa025bcc4f30d73 0x186c32e4b7b8512 0x69412b893c8cbb))))) (q (q (q (q (w 0x13bc117852496fb 0x250c43e86a30ad6 0xb7a5c0c6d916ff 0x6625c1c21f050a) (w 0x10245394b85814a 0x812539c47708ea 0x25d459c81cb034a 0x24525c3cb39009a)) (q (w 0x7dc577491581b6 0x94444489329713 0x2e2e0e189749113 0x2e360cb81950485) (w 0x2e3e1618175118d 0x2b962998ae50a59 0xea41d2833f14e5 0x6d60da89609723))) (q (q (w 0x162a5c9c4c90b0d 0x14d4298463f8c7e 0x2e5e0f1858a972b 0x15825ccc62f046d) (w 0xb141794b9b844e 0x49c4c84b9d8492 0x2b9e57382b6973f 0x15b25cac1d71729)) (q (w 0x102423a4ba18756 0x1a163428ba387f2 0x2e96001800901d1 0x26ca5d3c85f0ad9) (w 0xef458949b38642 0x124456a8b6c9627 0x3440b644918602 0x130c24c88e295ab)))) (q (q (q (w 0x155c2f54ba9897e 0x233c0bf8a188aaf 0x37406c89f89757 0x168441749f9919e) (w 0x2ebe4f988dc975b 0x2aaa4f4c40f13d1 0x17d2555c57d1282 0xcba5d8c00306d2)) (q (w 0xd041974bb38686 0x5ac06888e8976b 0x2eac2538727119e 0x2ede28082429757) (w 0x2ee612182b10531 0x14ca5ddc4c90b11 0x1c325dec52f070e 0x1bc25dfc80d00d6))) (q (q (w 0x1bfa5e0c06b00ea 0x2f065e0876500ce 0x1d4a5e1c3b10add 0x2f163f687730202) (w 0xae25e3c54d0a5d 0x2e6e5de852f1736 0x26e616289b90be1 0x2f260f385fd0c55)) (q (w 0x20f400580070d0d 0x1c0cb823c9797 0x2c00381950016 0x65c0ca823c979b) (w 0x2f460938904979f 0x1f6a5e9c2af047d 0x2f5623c84810bd6 0x25645e6c00d1799)))))) (q (q (q (q (q (w 0xb943af4bd78eda 0x11a420483fa97b3 0x11a60e1824287f7 0x1db4003800b0cd5) (w 0x16d25edc76d001a 0x17ac20ac5e7082a 0x15fc1c6895497bb 0xf7c5bc4bdf8af6)) (q (w 0x268415c4b79862a 0x2f8e056847697c3 0xb5c2a884151475 0x1546158816c882b) (w 0xfda5f2c2d714b9 0x26ec2da4be78812 0x90c0f889749377 0x2fae2aa8b7c97d3))) (q (q (w 0x16ca5f0c1ed17c1 0x3445a845b39376 0x6b42a6893c9377 0x2fb62f0857e8a9b) (w 0x8125f7c3570735 0x288c1b84bf1809a 0xb8c47b4bf388ee 0x2fd609682b891ef)) (q (w 0x20b25fbc5a11099 0x27f42524bf98b42 0xc543e449fd897e 0x2ff626487d297f7) (w 0x20c045838f00bd 0x30061c8855c97ff 0x1c72601c2d30569 0x6f41204c059142)))) (q (q (q (w 0x30260e38242980f 0x2f62605cc0717b5 0x2d540b44c0d980a 0x2d5a606cbd9181a) (w 0x940b54c0f83f2 0x304e0fc85329823 0x129260ac0251125 0x281c60bc2ff0602)) (q (w 0x7e42dc84d09833 0x2d6c0558b670b3a 0x307629b87709837 0x30062f38c010bd1) (w 0x307e23c8441097d 0x7b40fb8c0b032d 0x22e43b44c0b847e 0x30863b684790902))) (q (q (w 0x308e12c81bd0475 0x30961e483cf0615 0x2f6a613c0250481 0x2f5a614c25b04ae) (w 0x2f5e11181a50356 0x267e13e899f0569 0x15a4108837d144d 0x8462b585d90bae)) (q (w 0x92c1bec5070ad5 0x97c1308bda944f 0xc042f086129857 0x152455b898e8c27) (w 0x30b646e85ea956f 0x1da2617c5e10975 0xd5c2314c3186ae 0xf461e8830a9867))))) (q (q (q (q (w 0x13b261ac12308e5 0x14dc44746b98d72 0x30de0f08524911f 0xe9261cc4790bd5) (w 0x21fc3734c3b8786 0x170c392487f8992 0xd1c28d4c3d8e3a 0x6b4113893c987f)) (q (w 0xc0418283d49883 0x49c09581949887 0x311e1ab884e988b 0x17b2624c1bb17b5) (w 0x312e18284970aba 0x2322626c1fb047d 0x2f02627c2ff1466 0x902628c3c107a6))) (q (q (w 0x2c4a0e7c1d3039e 0xdcc4304b1385fe 0x4940ca4c5385fe 0x2e1262ac16d0252) (w 0x315e15b82b903ee 0x22e262cc04b00bd 0x27842614c5b891e 0x317e05a80fc98bb)) (q (w 0xc2a57ecafd0df1 0x112c4e84c618b5e 0x324067877e98c7 0x264e270899298cb) (w 0x2eaa269c4e109a5 0x88c3614bab883a 0x2ae05583fa8d87 0x2d7a1fdc4e50abd)))) (q (q (q (w 0x344632455f8052 0x29f62558a7c96bf 0x2c9a3d0c00d0f41 0x33c51e4b27894e) (w 0x2fae0d68bea98cb 0x1bd251ac4a91469 0x12ac55246f58952 0x2ac62548ab0954b)) (q (w 0x105228fc4af0a3d 0x12a43c244158356 0x2e761718b9c8f0b 0x12425e4c18f1791) (w 0x6942a644918612 0x248e26e89228a9b 0x293a3dec4db0f79 0xb844dc4a4f85c2))) (q (q (w 0x6d60c681b49373 0x1a5a514c4db1451 0x12c40ae4697895a 0x39c00280ea82bb) (w 0x3ae2538b2881cf 0x2df213fc27f1835 0x245c44b29835a 0x26d625489b496fb)) (q (w 0x157232bc2ff0cad 0x182c03b4b89843a 0x16644c040778bf2 0x11ac1b945f989fa) (w 0x14099460b809e 0xd9461d4c1b8006 0x31a626484ee98cf 0x2e42561c0031585))))))) (q (q (q (q (q (q (w 0x13e45b14c6b86ca 0x740db4b638052 0x14410e820498db 0xbfc4aa4c6f8a56) (w 0x9040dd8bcc98e3 0x31ce102823e979b 0x15ea63acc4502d9 0x212263bc4e309ca)) (q (w 0x24f263cc811062a 0x90463dc1c50376 0x31c6638851898fb 0xcba63fc1131661) (w 0x17d2640cb4b18a6 0x11e44db4c8380a2 0x321658484c0936f 0x130a643c5071091))) (q (q (w 0x12ea644c4c113a6 0xc04182840907aa 0x323606881669917 0x14bc296805103fd) (w 0x323e31381b683ff 0xe82648c68f14e1 0x3745c64c9386a6 0xd944ba4c9581b2)) (q (w 0x32661a084ba992f 0x190a64dc5c10edd 0xd944304c9d8592 0x14bc5de8560993f) (w 0x328e28388469943 0x2e32652c5071085 0xa62653c00b001a 0x275a654c1c301ba)))) (q (q (q (w 0x16844104cab81b2 0x14a2657c81f195b 0xc041964cb186ae 0x22c60f688b09967) (w 0x176a65ac0a30269 0x17a65bcaa511a6 0x28c15b4395872a 0x32ee1ef85869973)) (q (w 0x2a562aa85b31529 0x210265ec48d0bd5 0x2f2a65fc83d0b42 0x2c00688d50b42) (w 0x14ba660ccbf000e 0x340cd4cc383f2 0x331627080070016 0x652663c2750f41))) (q (q (w 0x16844284cc9801a 0x12044164ccb90a6 0x254c2b54ccd8eaa 0x254e26485070b12) (w 0x4d2667c9630ee9 0xadc14781f7013a 0x13c09a4cd1856a 0xe92669cb670572)) (q (w 0x2f8c15b4cd58972 0x24443ea4be3825e 0x260266bc5350a6e 0x16f46674cd9838e) (w 0x336e614823e999f 0x337666381bb0485 0x25be4e5896f139d 0x331a4e7c9271301))))) (q (q (q (q (w 0x337e15e82b905aa 0xa641208259198d 0xad2670c0d50386 0x70c3354ce384fa) (w 0x14bc4cf89ce99cb 0xb843b081f917ae 0x273e6148934933f 0x173c2c384010421)) (q (w 0x21ac35d86ab0da6 0x141c29286a1128e 0x1dac3ac87631272 0x1a863ba87710a6e) (w 0x1a825ebcc270cd5 0x2f6a350c777199e 0x115425d4ce785ae 0x2f7459185b499d3))) (q (q (w 0x30a411e4b239802 0x120456686429853 0xb4c6734acd8bde 0x1dd41ef8acd0eee) (w 0x1da42de87670376 0x4bc2e182990e6e 0xafc07f80a30236 0x2f6413d8b67057a)) (q (w 0x2b32673c2e10ec2 0x339c49a4acd87be 0x3396672893499cf 0x2f641708761023e) (w 0x1da40988ce499d7 0x3fc15f8777159a 0x170c3b385bd0eea 0xaf4675873717b2)))) (q (q (q (w 0x339667382e10ec2 0x24d416982d71891 0x2f64170876119ca 0x312412189349893) (w 0x1db416b8cdc9893 0xb843b08c4917b2 0x1dc429b895299cb 0x8ec449876f048a)) (q (w 0x9b46148773124e 0x33944b1877704ea 0x2f64624827d0eea 0x1dca614c2e10ec2) (w 0x21f427785071652 0x89c49c85890d7a 0x714663876f133e 0x258c61481b30376))) (q (q (w 0x1dd4136876d19ca 0x1d845ec8c4904fa 0x24d2594c93505c2 0x24fc3b04c2999b6) (w 0x31265948bd905c2 0x30a266dc1e30b11 0x141c3b98c499892 0x1d8459482b499cb)) (q (w 0x88c5ee4ce785c2 0x88c2974ceb9646 0x267c66e4ced9942 0xb843b08bd90eda) (w 0x1864647499f926a 0x29c429d801d19bb 0xbac43e895309de 0x1dc449c85890d7a)))))) (q (q (q (q (q (w 0x339c13682e3133e 0x1d646728c490ee6 0x2ca467187750ed6 0x326c170876117b2) (w 0xf7c34b42eb97b2 0x267c675823e8d2f 0xad413a8563126a 0x338c3ba82eb12c6)) (q (w 0xb843b08bd91652 0xbac614877285d7 0x1d8459482b504ea 0x331a175cbd905c2) (w 0x2c8c3504953839e 0x7e40f681d70ee6 0x1dbc17582e10ec2 0x9024cfcbd90b82))) (q (q (w 0x9d4149899f139e 0x2ca6170876117b2 0x273c614c1bb0481 0xbac0f68bd917b6) (w 0x1c524e7c2e10ec2 0x2f640e1829901aa 0x25ec3b24c49926a 0x2f7c2bf8b790b5e)) (q (w 0x33440d982390b3e 0x46c09782990ed2 0x273c624866b0146 0x7dc0f68bd90eda) (w 0x1d8415b82eb03f2 0x1da24e7c93505c2 0x1a4409781e31976 0x6cc0e184ef0cd6)))) (q (q (q (w 0x1d8417581f717b2 0x338438a469185c2 0x904051826b0cd6 0x30042cf86910532) (w 0x267c3508507034e 0x2ca415b89cf0ee6 0x7dc0f681d70eda 0x24e42e187670eea)) (q (w 0x7e45ec85c10ede 0xbac1708761126a 0x33442cf8690933f 0x28c08d812f0532) (w 0x73c5ed8c490cd6 0x7dc0f68bd9056e 0xb843b082eb126a 0x267c4a985050ede))) (q (q (w 0x170c3b787671272 0x7b45ec876d0b82 0xb843b0893503f2 0x3122348c77505d6) (w 0x1d8417586910556 0x32c38a495385c2 0x24d40fb89530cd6 0x2f6417582e10ec2)) (q (w 0x267e6388bde92a7 0xb4c350877318f6 0x1db40dd823917b6 0x1d840fc81ed03ae) (w 0x2f6427482eb05c2 0x1a861a9847689d3 0x2f6427489530531 0x1d8449a86910556))))) (q (q (q (q (w 0x2f6464d82eb05c2 0xe92175cbd90b7a 0x1b5432144e980a2 0x1b561e0857e8d23) (w 0x173a49ac3150ec9 0x254e49187bd088a 0x16842838b810bb1 0xb4c15b49cf8a6e)) (q (w 0x12b41d387229653 0x16fc50c4b798e4a 0x246c5c0c72b11ae 0x122424588de9237) (w 0x1cac5c0891b1432 0xb3c12888ca91bf 0x60439886ed0a6e 0x1cbc2618b1302de))) (q (q (w 0x1c4c2f7847906ca 0x1cac244830b091e 0x1c5424687350916 0x232e1d28725095e) (w 0xc2c465834116f1 0x2474245872b0912 0x122c39584890616 0xe8623383a09197)) (q (w 0x232e4658bab1879 0x5d4167825114a9 0x1cd438985070bde 0x237439884990dda) (w 0xeec1e088e30786 0x237c39688cb0756 0x12b461e48cb8e56 0x1c62465c8cb0e46)))) (q (q (q (w 0x1c6246fc0d901ba 0x1c395800b001a 0x28ac2f4491b8e56 0xf5c31f82a89457) (w 0xb8423a846f01fe 0x2c00386a88553 0x2d9a31fc835001a 0x1c0cb4a5583da)) (q (w 0x1c3c44b79801a 0x2e06403800d0016 0x1a5a624c1010e91 0x132441346978992) (w 0x31260888c4898e3 0x1f5264dc16d0ee9 0x31ca668c7c503c2 0x44439b4c738006))) (q (q (w 0x40c3a04ce1820e 0x339e005800e99cb 0x2c00680070d05 0x345e54cef9066) (w 0x1c2c03387709797 0x2e665cc85f099e3 0x33ce38780670ee9 0x2a1a67ac5bd0f89)) (q (w 0x7e44d24a8785c2 0x33e60e1889299ef 0x8fa67dc24b05e5 0x10442d84cfd99da) (w 0x33fe17282ea8b63 0x32da680c537186d 0x239a65bc2cf0902 0x104422a4d0382fe)))))))) (q (q (q (q (q (q (q (w 0x341e0bf88bc9a0b 0x222320c64108c5 0x1d9a684c2290446 0x2312685c70100ce) (w 0x239a686c169022a 0x7aa687c8cf1532 0x6e20f5c237008a 0x17620dcc237002a)) (q (w 0x2412688c56b0b92 0x18840dc49058226 0x100c33441b98bf6 0x31b4277445988b2) (w 0x1a3c310850714e2 0x1a8c29246698bf6 0x344e1b28b4098db 0x17ca62ac1c318a9))) (q (q (w 0xd9447c410d821a 0x345e47388cf1a2b 0x150a68cc2e110e5 0x1a440045438c36) (w 0xf4c2be461b8e02 0x347629a87011a37 0x22e2192c3250be1 0xd842984d1f830a)) (q (w 0xd8c2984d218a96 0xd9446745318a96 0xf0c2614d2391ce 0x12fc24c8c249a4b) (w 0x349e55d8a330986 0x5cc0b887010e8e 0x34a6392881702de 0x285607f8b471429)))) (q (q (q (w 0xf04695c17f0985 0x34be0148b4a9a5b 0x34c61218b390006 0x5a2699c04d1189) (w 0x23be68188a111de 0x28c11f8c271a65 0x34d617087ba9a67 0x34d269bc1bf0481)) (q (w 0x2a6a528c2e114a2 0x122c56c4d35876a 0xed45194ad9860a 0x191c68c87e09a73) (w 0x34f651984be9a77 0x28ca69fcac511f5 0x238c25d4d41871a 0x351617088649a87))) (q (q (w 0x28fa6a3c48d119d 0x22846864a3f82ee 0x34cc0b44d0d920a 0x34360bb8d0c9a67) (w 0x2fc6a4c17b02d5 0x5ec5a784be9a97 0x34ce699816a969f 0x104c0a94d4d82f6)) (q (w 0x35161618d448827 0x12fc26084511849 0x35461258a4e9a9f 0xf4c5458aab0985) (w 0x92440e87010302 0x2aae40b82450496 0x15f44a083910615 0x2a2c3d784c31aa7))))) (q (q (q (q (w 0x1784244844e9aab 0x12fc26188171a5a 0x19c3804d5782fe 0x426084810c9ab3) (w 0x14d429b89e71039 0x279e1e18d58821b 0x3494642cc850749 0x1c403685fc9ab3)) (q (w 0x35762d585e89ab7 0xf4c6afc5490af9 0x92c124881d0e02 0xf4c2604d61848a) (w 0xf4c55c4d638302 0x354e2078d529acb 0x130425f8d41157d 0x127c68f4d41891a))) (q (q (w 0x40408887471026 0x12fa68fc81701fe 0x16f43e54d6791ba 0x35ae0b78a849ad3) (w 0x35b6299804d1721 0x9ca1e5c3cb07a1 0xb8415382a3012a 0xf46264858c8547)) (q (w 0x151a549ca930a8d 0x14a4300837b0d4e 0x141c4484547986e 0x1b8c34f85288d4f) (w 0x84c2a148918992 0x32bc34885d90702 0x21cc36985bd103e 0x1e2c40a8563149e)))) (q (q (q (w 0x1f8441082c505c2 0x22026b7c51d0f96 0x32bc0c48691183e 0x1c042de8725103e) (w 0x35bc40e8a4f04a2 0x1f8441082c505c2 0xc4260fc8190f96 0x100c400819d1452)) (q (w 0xde42c3810d0a7a 0x32bc34884c90bb2 0x78c3498d69103e 0x1b9412286d30d3e) (w 0x206c52788730dc6 0x20543fa8819183e 0x208416282e10f16 0x91448b43118fc2))) (q (q (w 0xc445318933122f 0x1f2c3f0882105c2 0x307e4dd88ce8623 0x2bec5198d571a2d) (w 0x16f440b8725183e 0x5fc3924d6f8f96 0x21bc23c8441097e 0x192c47e886b0c86)) (q (w 0x3444564d718c92 0x94438087251ae7 0x20746878d711266 0x207c65789811ade) (w 0x1f8441082c50b7a 0x35be40c83110f96 0xcde27683370b9d 0xde429e8a2908b2)))))) (q (q (q (q (q (w 0x190c2ec84030132 0x23f44358b931776 0x192c34789470d6e 0xde626486470c92) (w 0x27041a9847912a1 0x34d40868a3311f2 0x23bc473410d902e 0x1c9460f810d1002)) (q (w 0x13241bc8933048a 0x1fd42de881f195e 0x2084162878b102a 0x206418887cb0fc2) (w 0x19a2086cd6f1036 0x176449986d3049e 0x207c65784c906f2 0x43440e85370b7a))) (q (q (w 0x1fd440c8d6f1036 0x2084162878b102a 0x1ecc18887cb0fc2 0x1762086c7cb0b82) (w 0x1b4c12282491a3a 0x354440e8873149e 0xb141708d69195e 0xc4608687e11042)) (q (w 0x153222cc48f1571 0x15360ff852f042e 0x193c4998aab1a2d 0x153429a85d90dba) (w 0x260411687e1058a 0x92c6b889328c97 0x2604325881d1a1e 0x1f8441082c51032)))) (q (q (q (w 0x32bc40f8311021a 0x192e3e585c11ad2 0x1c94334c1891aa9 0x2074122870107a6) (w 0xde44e78933173a 0x205c40a87f50992 0x20621bcc2c50f16 0x206c1bc86dd8b82)) (q (w 0x35a440f8caf0c96 0x1f84410810d0622 0x35343a3410d8f96 0xde60c08d328623) (w 0xf52325ca150fc1 0x281c69385490a9e 0x6142f588db0982 0xb0c3a38725093e))) (q (q (w 0x23be40b88c7057e 0x23bc12282ed14a1 0x4440868d190c8e 0x186a4a8c7e11026) (w 0x1c940c288db1a4e 0xb8440b8ab30e8e 0xd5c2fa88008c37 0x70c0eb889106a6)) (q (w 0x186c1228241047e 0x207c3f082e11032 0x17043e5810d0b7a 0x204c3e589511036) (w 0xf041e3836e92a3 0x15242be852d189a 0x9441bc8700939f 0x273c514c81d06f3))))) (q (q (q (q (w 0x21cc32388ef048a 0x1f8417089510ece 0x273e3e5810d1326 0xbb45288d1f0e49) (w 0x294612287e1021a 0x17ac25f817b05b9 0x15245f58ab7161e 0x91452887671452)) (q (w 0x2514439864711de 0x17044c989cf091a 0x1f2c08682e1102e 0x343439249cf8fc2) (w 0xb845598a298e8e 0x1eec161831094a3 0x1b8c31e8a51048a 0x1d9c325831185c2))) (q (q (w 0x2fc2325c7e112a2 0x186c122823f1346 0x9a407f83110ece 0x1324371869f03c6) (w 0x192c24685c11032 0x16f440f89cf1036 0x4343e587e105c2 0x358453188ee84d3)) (q (w 0x9a43d9810d05c2 0x356c53743118fc2 0x1fd4529826f0c36 0x784170878b102a) (w 0x144c185461b8222 0x1f2c30d89648c97 0x1ecc188881b0fc2 0x1c92188c10d04d2)))) (q (q (q (w 0xc443b387cb1376 0x186e6b088ee8623 0x2d0423789b10bc9 0x224461b83530a6a) (w 0x1b8c40c869f0992 0xb842de881f0b82 0x206c3f081e10f96 0x204c2468d3b0c36)) (q (w 0x1f8413487b30622 0xb0c3a34269821a 0x186e176837c8623 0x5ec5a789df0bd9) (w 0xafc1618747093e 0x1f2c60f87248f77 0x268c16e495184d2 0xa3420584730282))) (q (q (w 0x17ac2f28875097e 0x16f44a8848d157e 0x18224b2c10d0f96 0xb844638647142a) (w 0x2382304c1e1119e 0x264c2a648e182fe 0x914304881b0b82 0x25943d983c10afa)) (q (w 0x23843dd87cb089e 0x43413488cf1026 0x16cc45949cf8fc2 0x7fc29781ab0432) (w 0x92c304881b1326 0x23843dd89cf103a 0x1f8440988cf0b7a 0x1ecc134810d0f96))))))) (q (q (q (q (q (q (w 0x153451645b392ca 0x2c7c4c98b6b1382 0x1f2c2de85c1157e 0x12342f585e5051a) (w 0x14b42ca8874851b 0x17946918af91106 0x57c153454d91ce 0x1d9c2a6881b03c2)) (q (w 0x57e2f582bf05c2 0x20641d5818110c5 0x2afc2e084bb097e 0x21e44a1815f0b7a) (w 0x92c46386470c9a 0x17ac15f828d103a 0x25943d985b3091a 0x9a408687cb0fc2))) (q (q (w 0xa36519872482bf 0x16ce40b854d9382 0x9040e1829718e9 0x229c20384bb0aea) (w 0x154c2d988e7145a 0x16f4246815f0a92 0x1f2c086895104d2 0xdf430188ee8c13)) (q (w 0x180e633870104a2 0x2b64301899d0ab9 0xde2301c81d0a6a 0x28fc3a34379848a) (w 0x193c17982c30e4a 0x239c1bc837d0d6a 0x2064304881d0c06 0x1f8417085bd0b82)))) (q (q (q (w 0x57c29a82690f96 0x1c921bcc10d12a2 0x28b445384071aae 0x154c2de85b311ce) (w 0x57c13487cb0a92 0x16ce0868951091a 0xbcc46d81850621 0x289c35a864f0e4a)) (q (w 0x1b7412582e1102e 0x57c29a87cb0fc2 0x1ecc2d9881d021a 0x340c6a0415f86f2) (w 0x25440af85bd0e4a 0x9a408687cb102e 0x57e0c48d4e821b 0x9a60bd81191171))) (q (q (w 0x43469489bb0ecd 0x1d5a086c7250f96 0x25ca188c7550b42 0x7dc57a437987be) (w 0x180e12a89588b67 0xadc15e821905bd 0x193603a87448c13 0x6cc119824100c5)) (q (w 0x95411f46dd848a 0x1eee033870c8f67 0x2a923f0c0670ddd 0x22343af48b387be) (w 0x231e12c8c28911b 0x2de2477c24b10c9 0x2c09a49518016 0x154c2f54965801a))))) (q (q (q (q (w 0x6724e7c4a30616 0x277e12582f30596 0x97e12f82610f41 0x262e23c898b0b15) (w 0x1dca50ac83d1795 0x14ac5684a3f80ea 0xb3c4294a5180a2 0x254415e4a538ea6)) (q (w 0x19c3814a638f42 0x2ace03587449557 0x194a55cc0670df5 0x1409a4ad18216) (w 0x331c5944af58006 0x346734b4f8016 0x4443e24b79800e 0x31e30680c6973b))) (q (q (w 0x13ca065c0cb0cd5 0x1142fe44f3862a 0xb541688bda8c1b 0x202c29b880c9797) (w 0x1c006869a97e3 0x343444c1f8016 0x21ea614c00b000e 0x21ee3cf88370ffa)) (q (w 0x31362bd822717bd 0x118253ac53714e9 0x319e1ef8b2702ae 0x43e087835b08c9) (w 0xd6e0e9821712a1 0x1dca63aca3f1019 0x1c3c84ce78f76 0x30a23c8c00d0016)))) (q (q (q (w 0xc544224c299072 0x1e4641287909a07 0x2ea5bcc70716f1 0x2fc4408409f813e) (w 0x208465785da9a1b 0x54420b80ba8bb7 0x15240ff40bb8296 0xadc248857082a3)) (q (w 0x7fe0918495186a 0x12563f88111105d 0x33222b8c1fd0a65 0x3002005c00b000e) (w 0xa24141466d8cda 0x14462888bde9993 0x2b920e4c0290391 0x332c5dd4d0f86ca))) (q (q (w 0x2fda68bc8511096 0x2c1c3ad4bf78a6e 0x1d2268ecaa109c6 0x1b5a68fc2e910ce) (w 0x65c2994d338a6e 0x307e3a68c1e9a77 0xc141b180bd10b9 0x15641c68d0886c7)) (q (w 0x13c2fa455b8ab6 0x35360938b309a13 0x20c04483490079 0x20e1c2860a807b) (w 0x237a114c2290729 0xb84152439581a2 0xa9e17082a6854b 0x2fba305c3030c25)))))) (q (q (q (q (q (w 0x5dc48246138952 0x43e255810e91bf 0x1eda5f7c179155d 0x29465c47b7860e) (w 0x24f663b893c814b 0x2a52544c4971511 0x101c6454a958356 0x32e6092897e9917)) (q (w 0x150a320c2e10c81 0x60c693454389ba 0x2a4e26e8a928307 0x7fa192c2e10649) (w 0xb842c241ff85b2 0x129e2538c668b0b 0x30ca627c303189d 0x16ac54444a98952))) (q (q (w 0x2a2663b8d528b57 0x277a1b1cadb06c5 0x3640cb49df85c6 0x30ce0b68adb81ba) (w 0x21a2633cd171089 0x2fcc1fc8409060a 0x345e14a816c90d3 0x2542693c37d1055)) (q (w 0x2c7c6304d4f843a 0x354e0d788fb0bd2 0x80a6aac1b30531 0x24d43b74d57842e) (w 0x2ae60808ab8926b 0x16d425d8af91885 0x35862468a1f132e 0x11526b4c0670edd)))) (q (q (q (w 0xf546b7c4c31516 0x104c25f4d7193fe 0x11e40af44138932 0x1304443885c8933) (w 0x309451984c29aeb 0x35de0af84890916 0x35e625f84510f5d 0x209a6bdc9f31add)) (q (w 0x35f62168b27062a 0x35fe2468abf097d 0xdf26bdcd7b0985 0x89c6504d818a6e) (w 0x361624684c09b07 0x1abe1be86af10dd 0x20226c3c27b0331 0x2c526c4c70900d2))) (q (q (w 0x267c49e40018002 0x17642408310933f 0xc462ec8bf90bba 0x203258acc41133d) (w 0x11742934bf980d2 0x846491821088bb 0x3272620c1010549 0x349c4134c9d8902)) (q (w 0x17ac29a86ae9a4f 0x1a437d4d8b8b3e 0x1a43764d8d8fbe 0x65c6504d8f8e2a) (w 0x8de12582369b23 0x2cc267ec1f919f9 0x243c344417982f2 0x45c6464b319972))))) (q (q (q (q (w 0x36562e1810c9b27 0x365e15c82d7169d 0x2d3a6ccc2910485 0xaf20f9cd9703e6) (w 0x9ec0cb4b4f970a 0x17d26cbc2b9056e 0x3440654d9b86ca 0x49408b869a8197)) (q (w 0x7e413d82bc8d37 0x674009860c9b3b 0x367e0dd800c8c1b 0xf4268bcd170579) (w 0x66415e43d187be 0xc2a6cecd9d03f2 0x86454a4a9f953e 0x2a7a0a8c1511312))) (q (q (w 0xa9a10cc305076e 0x6ec11e43b783ca 0x243424a9f84b6 0x2fd65fa8d9700a2) (w 0x2b9a368c6d11b2d 0x178c69f4d978332 0x1cea6d0cc771a7f 0x2cea6d1c3090602)) (q (w 0x25ec1d34b3b8512 0x369e10482729b4b 0x36a63b884a90ec9 0x32c2363cb130d8d) (w 0x5ec09b4dab8992 0x256e2f7895a9b5b 0x5b26d7c18115c1 0x12bc40d4db181ba)))) (q (q (q (w 0x14dc34e4db38ee2 0x322c1fc469d9a02 0x77c0ec89609917 0x191c1378879054e) (w 0xb0c1248b8f12b6 0x22d415341d982ea 0x75c43ccb8f03bf 0x70c1208243048a)) (q (w 0x1d1416181d91422 0x1fcc3ef8787101e 0x4408684ad100a 0x3fc08c8daf141e) (w 0x242406e816d0b7a 0x76439947f381ba 0x1c5c39486ed0e26 0x4438d871f0e42))) (q (q (w 0x5ac0bd8b511b5e 0x3740b6812d01fe 0xb746b041d98b7a 0x23e454c826b034e) (w 0x9045f4897506ca 0x264c2de81d90386 0x5ac0b6817b025a 0xc06e8daf0fe6)) (q (w 0x12bc0c2871483b3 0x2b9419489808fe7 0x22d60018365130e 0xfe2484cd8b0bd1) (w 0x1924318495b880e 0x1cdc5b788b90586 0x2422318c7611836 0x35fc220855d044e)))))))))) (q (q (q (q (q (w 0x351c31887f3137e 0x92c283869d0eee 0x239c56c89210ee6 0x12bc3ba84c90ec2) (w 0x28cc38a46319b66 0x1cec3f9cd471382 0x18c447c83c11366 0x343c08684af0ede)) (q (w 0x17044c989210006 0x247c47385bd15b2 0x50450f463183b2 0x2a645678af9137e) (w 0x31ac47c88e31836 0x70c4ba8365153a 0xc4c985bd0c62 0x5060ec88e71242))) (q (q (w 0x107e20f84230d71 0x1aba318c2d71211 0x1ae629b86af883e 0x242245cc9e70975) (w 0xbcc53882bf0846 0x1ad4355864f0d1e 0x28cc25d83ab10c6 0x17bc0b787150312)) (q (w 0x18c42ae4423895e 0x108c4df8d7f0882 0x92c47389211a8e 0x12bc49c891f0ee6) (w 0x333c35c88e48bdf 0x92c28389390bde 0x12bc3b9876f0eea 0x34d42de8db30282)))) (q (q (q (w 0x76448f88e70b82 0x351c14688b88c63 0x247c4738d351242 0xa3631881d90ece) (w 0x2641f3863904e1 0x161c5dd8ac10806 0x14dc5bf86bd0db2 0x141c14688e5195e)) (q (w 0x259c40c881d0992 0x50414d84570c62 0x247c2e085bd1b66 0x24843f9428d83b2) (w 0x10942c343e791ce 0x1b1434786b709da 0x2c2c282841f0b9e 0x1dd449c83e7199e))) (q (q (w 0x17042de84af0ede 0xf9e47383c111f2 0x239c4908d470a99 0x15344d9875a8a9b) (w 0x248414683c107ce 0x76447385c11a6a 0x2dac1808b6c851b 0x179443a82af05a6)) (q (w 0xf9e4908d470bd6 0x14dc28389390d5d 0x1dcc3b78775199e 0x15362e085bd095e) (w 0x207426485070f61 0x23942a689671032 0x16f46d98b8907ce 0x90c0eb85c11a6a))))) (q (q (q (q (w 0x5040e18241048a 0x15360ec88e7051a 0x1d6c00382d31aa5 0x15341e089b304b6) (w 0x70c121824103da 0x16f42e08d35051a 0x5040ec88e71242 0x29341578a1e851b)) (q (w 0x261a2a6c3650a66 0x15344c086318652 0x29cc4418af907da 0xeec1da88d711c6) (w 0xa341b288f9074a 0x76449088e70282 0x2d4450c41418b86 0xc46781d993f2))) (q (q (w 0x153c54741418282 0x170c0a0428d85fe 0x153e0fb82bc8283 0x18e646284af0cd5) (w 0x1a3e40c84af0edd 0x1abe40e84af0ee5 0x1b1421286b71725 0x109620f886f10ee)) (q (w 0x351c2118d410e29 0x2484283869d11ca 0x92c46788e715b2 0x24e43b084af123e) (w 0x239c56c84af0bde 0x108e6d986af119e 0x4bc2f7c27b15cd 0x18e44678423021a)))) (w 0x4238282 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949416075656205592248326),(3,1026919682631073927),(5,1026919682631073959),(6,1026919682631073939),(7,657604719695413264),(30,53198934889711963091337350),(49,95663820357678),(50,112163609231406),(59,193138595101796551330933850118),(65,128657693171867),(77,65289816489413132611166344),(79,954862089062776981),(82,103366643605651),(85,133055739748507),(92,7969952806079227412616),(93,465519862336850895076083253388),(94,9298240006267967611082),(99,1765458334472880134),(101,6752197464743073595422),(102,68916704763853643288092819),(111,118208238706823),(115,963870386419859607),(117,12618090910408166268998),(130,32040223775792190040850442),(132,117570471193471488694116358),(134,14362820694),(135,12765628834200420605963),(160,12282028127),(164,121508719665298),(168,76473487400253688703828142),(174,225331384312137681361747558431),(175,125359090770065),(178,87971601760283),(188,6752224489640446550161),(193,125354862911633),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,222108060057634),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194620672491619),(218,255045873673460613462607675402),(219,161631296610310),(220,6125540270296251788437642251943970),(228,1035937327380496551),(229,1035927981128999046),(231,15637799081),(236,8043744287073607172191),(237,32342455320769489149247494),(239,1445688469694529562),(241,3416435),(243,10994520702001000833034),(244,10994736874783114616842),(245,6126025544605040431963892701560870),(247,96768768712843),(249,76472970648196653763477643),(255,9335142492817742848157),(256,1053944579064430763),(257,1053937981860438154),(258,1053944578930204810),(264,4237642504136466491769223306672095225784582178),(268,76473450457222095818039496),(274,544755278406032920444406988938),(276,130302598029450),(283,11142342361366476963878),(303,8892357563211104788625),(307,131953275027600),(308,1026941676017672349),(312,168229171781650),(313,513465336524537874),(319,9003105586046356021395),(320,1089971177462849682),(321,1089973376486105234),(326,1139544861915775181),(336,76171219020326789786992841),(337,94904883147790148037869610),(338,1414163272303001626),(339,1414163272302936090),(340,544759813427198308464242081834),(371,94905289007684416478355482),(372,86441664356061815668711446),(373,10603716638),(382,14794739153262386675778),(392,940910601112730732725827108924),(402,423371354281426970),(411,113652235435006656753975369),(414,13208332681419164295238),(421,9335142501614775599304),(429,1049464069583937707),(430,12175256455500821782538),(433,76171255918323485374070989),(444,13651153627726515724338),(446,1657386792527913008),(458,100615985488010),(464,8154447284910453022918),(465,114363101438023),(475,11585037196439035527179),(476,1026937277300465809),(479,3547423),(485,1085492868750647441),(488,111829881547431942942285874),(499,5132048864037590736352247914152031),(509,1135037413930541228),(521,959370085461631116),(522,1139543762403811501),(527,287236849568908836341021352023),(529,344405969339219944229160544027360394797151),(530,2353044274388731882417148650053719),(548,114363102093451),(551,119861130412127),(556,120410483171473),(558,109411771653780155100643355),(564,100617059385479),(574,1441249191698858016),(579,247616118703174372530829410332),(584,1139531116543705242),(586,9298140900131283918875),(588,125354594410589),(593,1139536064882999453),(595,7018560508610361091499881717309471),(596,12765628834750780792858),(613,194621209395299),(614,16242262243),(615,1094504467595583690),(616,15705358563),(617,1859799),(618,16443400371),(628,114363102224523),(632,1612350795918393382),(633,13208332681419566997542),(639,124807925784691),(646,113652309221987349571502152),(648,76171219020334484220641449),(650,131957033582792),(651,131957033582760),(652,128108541313192),(653,131957033337000),(655,12618090908207934595091),(664,1085496717511073962),(673,4132561623149539852322),(674,37480722275698114281439266),(675,492749472607348386295151917373951203164194),(678,4949502225542595383057993164087451),(679,842270998598467723),(680,842271548085887126),(683,1139531665762648237),(684,1135039063399416012),(685,9298240007368015610001),(686,1080994218401956012),(687,109413622153383),(688,1135039063399170220),(696,1058470170803527819),(706,7708172398800109287982643586490397),(711,1103515515208163498),(715,1139544311085883549),(723,7707625168553300273467448931876898),(724,113652751979875015265550420),(725,9335147007963584700620),(728,138554908754137),(729,846779546028187787),(730,134706416484532),(731,16443482301),(749,114857251112391684953653308),(752,132506453704913),(759,626468388938756412872705859722),(760,28991799358),(761,14351864145614343323654),(762,1035945575932575878),(763,14499438098204019736582),(764,15235178663),(765,213311967035426),(766,14942159955973048975366),(767,15089733908562725388294),(768,224856839127074),(769,102816082665617),(770,3514655),(771,3547451),(772,9298001285247925452954),(773,1135039612953878729),(774,30225580658765484414656530),(776,3547421),(777,12322906976431257542726),(778,102815075917963),(779,28413114347620815381717014),(780,216060746104866),(781,1657386792527913021),(782,220458792615970),(783,3187043),(784,3186983),(785,990912328437547147),(786,14647165200672710262850),(790,3481903),(791,3547439),(792,1058472920723611783),(794,3186995),(796,7895918112562423578719),(797,14942313108601580388418),(798,3416379),(799,1053941280395296874),(800,232760536037143348928926007322),(801,1711436585595797564),(802,80273610948675),(805,8892380107599735521449),(806,927827288299659292),(807,3547457),(808,3285347),(809,2028448957264014187361744988487686),(810,3285353),(811,626470808782878213465190285513),(812,14942313105852063088706),(813,15052993570294320398402),(814,181975885643810),(816,3481935),(817,3514703),(818,247613398288011824690650169360),(820,8892357578604066054289),(821,711649014735487006),(822,9335151511563211866289),(824,3449175),(825,66499000730108219992170698),(826,3514711),(827,13577366650333038239821),(828,3416411),(831,3514715),(832,1139543212648317130),(833,1035908187906162790),(834,599229175598864247485581377675),(835,1089951383434608754),(836,1080944184179867760),(839,1035945572643422303),(840,4612203984067756539964),(841,3449191),(842,100065893163037),(843,284758551638698843234070356047),(845,6899798441129537486876),(847,3416427),(848,120410617364555),(849,3481963),(850,132506990485703),(851,4169428083102393548848),(852,1053922586415644778),(854,95668316659758),(855,1080981568917209183),(856,139104597278781),(857,139104060407989),(861,3449203),(863,287236849347507371761057022026),(865,130307833077937),(867,623994626214575612029004537990),(868,128106997817542),(869,127008023109834),(871,13577745003283970138215),(872,6936818045462168944774),(874,132506722099376),(875,4612208495364099768382),(877,136128068501605072126751667825461470355474),(878,51681207656487),(879,1085492869287567520),(880,2332724719933924086383570313297926),(881,27918057534),(882,28186492990),(883,28454928446),(884,819742553893200006),(885,1062978719844114637),(890,100949254004974105169363023),(891,125359158403281),(908,83572682735750),(925,623994626214575619725585899720),(942,1058448728716075162),(956,1657386792259280913),(957,37783211930970660580843549),(959,100065357152390),(961,837749804301860922),(962,34760417753075723381891134),(964,927821796849270862),(966,963869287847886934),(968,981883686357368922),(970,125903880405126),(972,1711436585663037489),(974,37783212016548400826400830),(976,1026919683100868776),(978,138550679412765),(980,1135006073687965820),(983,1085492869287542944),(985,96218878656657),(986,14020088505352482938909),(987,1085496718383546573),(988,11812593707),(989,1080943082922696735),(990,37783101318067909449760802),(993,1058448728715903115),(1008,702640709861367836),(1067,95667176218673),(1068,196819561537603),(1069,196819561537571),(1070,8929215044004330766538),(1071,13893189713),(1072,13893189833),(1073,13577587343757813801040),(1074,423372453860212768),(1075,10551947470165694996502),(1076,599233709255209296722970951818),(1077,3449209),(1078,12215238719),(1079,1693417239149863000),(1080,8486484160886587252763),(1081,27716730942),(1082,1139543762471190740),(1083,4280153588489935061062),(1084,18136064226216009152020497),(1085,8854941604723439501356),(1086,3481959),(1087,34760565381074805980643366),(1088,4280153588489666625598),(1089,1058466873409683663),(1090,534850549461060152197859377286),(1091,1026940026280878283),(1092,37783101309046964621672465),(1093,113813212455110),(1094,113261912768559),(1095,37783101309060161110409278),(1096,34760565381074806249078826),(1097,129205167055014),(1098,87971601817747),(1099,28723363902),(1100,1080949679992578107),(1101,13960339527),(1102,10738720915),(1103,8670739917045080899614),(1104,87971601784967),(1105,12483739711),(1106,120410416398475),(1107,599233709292125307270466224332),(1108,1094477525801844870),(1109,13893157009),(1110,10671538321),(1111,118209782210714),(1112,132503701938349),(1113,104576695600647841765384221),(1114,73148683042801838890270855),(1115,1139543212648366288),(1117,2028466291749516060052333485178886),(1118,114362699481241),(1119,132505648357536),(1120,1139513522008596634),(1121,14429708441),(1122,963850593868234838),(1123,100617059377297),(1124,132505648308384),(1125,14832304223),(1126,1139539913106604205),(1127,119861130018911),(1128,4746653365566915466453483746058440),(1129,3121499),(1130,1134987379708313724),(1131,1026942225773895887),(1132,1139536064547512480),(1133,1139536063943147673),(1134,139103523545288),(1135,87421711753363),(1136,9335016359038733246555),(1137,125358554357967),(1138,1135024764445753439),(1139,117661569892447),(1140,119861130215519),(1141,125908712865887),(1142,7822338331537795268742),(1143,4169387533112218869792),(1144,199018786103370),(1145,16980418780),(1146,23287545918),(1147,810743601982406719),(1148,16174932170),(1149,1139536064883155144),(1150,3416445),(1151,819743103380324430),(1152,16980418748),(1153,120960977199251),(1154,720663362091032723),(1155,102815008759955),(1157,842260551895662682),(1158,1058448728581857446),(1159,102815008735371),(1160,1062978718233223343),(1161,118209782218911),(1162,986406526632845459),(1163,127005875363889),(1164,995410428828811376),(1165,98967590600856),(1166,118211460325577),(1167,963865988372881454),(1168,125908443971679),(1169,37783101318056363772362786),(1170,990912328639307915),(1171,127005875364010),(1172,8929260079443331440723),(1173,138548934582331),(1174,4612109390880442679325),(1175,1035930179346415677),(1176,1089973374874959933),(1177,1441220604195110944),(1178,8486430102296889712670),(1179,8633787858466026315806),(1180,8929278060856559296542),(1181,102816149790859),(1182,1085497268004847784),(1183,846779546565255338),(1184,132505715417264),(1185,3481969),(1186,1139539913509396685),(1187,3383659),(1188,37783175123059703584325706),(1189,127007553347719),(1190,596758434119240261596547211430),(1191,118211460325511),(1192,1026919682631098536),(1193,7626495531045867648397989466619938),(1194,1135037413930401964),(1195,1715935237286715480),(1196,102816149790893),(1197,1089990421198299282),(1198,8633918497494601515146),(1199,120407261962379),(1200,30225580658760535538483206),(1201,1134993975368638494),(1202,564566551012904980684949651611),(1203,933974),(1204,1761394),(1205,100616455241779),(1206,8080637788415165923467),(1207,37783101309053563100954672),(1208,114363102060679),(1209,1666400589322010674),(1210,1053944579131490442),(1211,1035927981598785687),(1212,120410416455878),(1213,1085492868750647503),(1214,10671570967),(1215,100615985512595),(1216,16242229475),(1217,1053958323832209555),(1218,129207784136843),(1219,129207314800838),(1220,1139543212648317098),(1221,111834973213594453799485490),(1222,129205167063215),(1223,1139544862318485724),(1224,116009148301459),(1225,1859767),(1226,9335079442422691348680),(1227,134706416525492),(1228,990912328639144083),(1229,9335079442423026933899),(1230,15906234541),(1231,76171219020333934464827560),(1232,12685009069),(1233,139102986297517),(1234,11745444009),(1235,2028466290842674116885172300431366),(1236,96218408771723),(1237,1053944579131490459),(1238,80273610948654),(1239,986406529451417754),(1240,1103514963975757970),(1241,132505044328583),(1242,3948017612972844769342),(1243,10738180177),(1244,563001634427650090),(1245,12282224793),(1246,1135020363647705166),(1247,1026941126060925088),(1248,132505916866767),(1249,1139543211574493391),(1250,1058466323049865370),(1251,131953073455153),(1252,131951059410991),(1253,14020088508102268911676),(1254,127007553347785),(1255,76473450448206100000374941),(1256,1026942225773961416),(1257,1026942225639637192),(1258,96768768565387),(1259,120407194779795),(1260,1080963428250878096),(1261,8892393619499203035336),(1262,1103507267595632840),(1263,1000352269977570978914369798173),(1264,125358889951436),(1265,851282596235452572),(1266,120960239001757),(1268,1026942225639669967),(1269,1747451634289860642),(1270,125359158419656),(1271,129204361674891),(1272,1914089222441615402),(1273,119310971953353),(1274,122407096840658888262115334),(1275,132505044336838),(1277,119860593344607),(1278,9298140916629864972444),(1279,117661502800024),(1280,125908444364895),(1281,7896134285344537362527),(1282,1094477526070542490),(1283,14765596832),(1284,139104060383445),(1285,990912329109119178),(1286,1053959974374162527),(1287,963883579619401744),(1289,1080981572138434655),(1290,1089970077414260850),(1291,132505111232621),(1292,119861129969759),(1293,10671571089),(1294,1058466322915647686),(1295,139104597270716),(1296,100065222189087),(1297,120410617782426),(1298,3468402267056396288026),(1299,1657386792527913007),(1300,117658415185948),(1301,139104597278893),(1302,8634067138824709456076),(1303,1053937981860438171),(1304,13356005721448725102666),(1305,125358889861273),(1306,104576031414278396255133725),(1307,76171219020335037466517712),(1308,134702725243050),(1309,1139539913106481325),(1310,87421443293329),(1311,1080950779504353327),(1312,3468267126628559306774),(1313,102815746965565),(1314,118761215697041),(1315,7896026206101379891334),(1316,125359158263965),(1317,9335151511563212128460),(1318,76171182131347190535807180),(1319,563001634427633696),(1320,130305953980587),(1321,1135039057962598461),(1322,846779546028318867),(1323,35063018219430845698736208),(1324,10738720791),(1325,10671570977),(1326,8929070911221921120426),(1327,16174932166),(1328,1657439569421631592),(1329,8412557569709464420506),(1330,10671562887),(1331,4280162592940142247998),(1332,15906570445),(1333,1026939476256555165),(1334,103366642786331),(1335,1819509228327788578),(1336,1612350795918622790),(1338,37783212016547851070570576),(1339,129206576603341),(1340,1058471270986408136),(1341,129207314825421),(1342,12765561280205473407007),(1343,102816485294234),(1344,6494033124652764766344),(1345,8707921672962785788108),(1346,100616052662425),(1347,423371354281492506),(1348,1085489020795486384),(1349,14295892128),(1350,132506990280809),(1352,851278747542053002),(1353,4575296993366718644258),(1354,1139543762806472877),(1355,37783101309054662612598832),(1356,623994928667413969166757707983),(1357,120410483581133),(1358,129207314809039),(1359,1085468127255675049),(1360,9298244509318241714380),(1361,9335151511563212128465),(1362,12765709898993713274909),(1363,73148683047312037668110543),(1364,1842040973782655010),(1365,981863889644150815),(1366,109412145684615),(1367,87971601817739),(1368,104576695564619044209549341),(1369,927827288299634705),(1370,544757696257681158551681302668),(1371,1139543212648267957),(1372,6862837339606898417691),(1373,13758603409),(1374,100067639132328),(1375,1139543762471190745),(1376,14020088509202183315548),(1377,981886983818403975),(1378,132506990485680),(1379,12322848430735546228806),(1380,990912328639324365),(1381,121509793677373),(1382,309519769796358258534916530202),(1383,1058466323519676623),(1384,136128068440738034159215693611858126782470),(1385,6752292044734167334958),(1386,100615985512601),(1387,1139544860908806301),(1388,1089991520709894349),(1389,824252750724522122),(1390,15503573038),(1391,7674768884197953249416),(1392,100616052662407),(1393,76473450479738995181469900),(1394,8670987639222433071242),(1396,213858098929670),(1397,1089975025887764626),(1398,73146911988722182323912850),(1399,8929066404872709161106),(1400,1139543212648243401),(1401,1085497267132694729),(1402,981871590655615111),(1403,1058449279075721355),(1404,1103511116020621519),(1405,1090000317138518221),(1406,113261912653855),(1407,132502896590993),(1408,1040445877025063113),(1409,1842034376712790050),(1410,128108608487631),(1411,128107064975561),(1412,1026942225639629000),(1413,9298244509318241714379),(1414,130306088231117),(1415,9335137998015148269772),(1416,932353985255563403),(1417,1135039612953682121),(1418,76171219020333935337275560),(1419,1666430276136091730),(1420,127007486197895),(1421,990912328840200339),(1422,623994927929458630678025765012),(1423,1139543762806735053),(1424,1067478470241165512),(1425,76473487395749536770457772),(1426,114363102470279),(1427,12618090910408166268950),(1428,1139513522210095258),(1429,1058449279075868826),(1430,8965964399367460831366),(1431,8892389104352958570671),(1432,72542449083407470905311344),(1433,1085495618804785327),(1434,120407194804371),(1435,981904030141407378),(1436,1035927981598785670),(1437,139102986346675),(1438,513465338672078892),(1439,109413152407687),(1440,120960977551507),(1441,8634058125577939419274),(1442,132502896558225),(1443,10671595674),(1444,12550660253),(1445,1053962173465280650),(1446,100066229674119),(1447,6899847980176555196550),(1448,10671562902),(1449,12215115926),(1450,842273196547989638),(1451,8670987648019868237962),(1452,120960171901073),(1453,1094478076094660755),(1454,76472675500278829288685715),(1455,87421443301514),(1456,896316391606640786),(1457,128106460790951),(1458,1040428282691272873),(1459,103366643761299),(1460,1085497266528559277),(1462,9335079442422691332250),(1464,5111763977949803476796947828408523),(1465,1670897591410032720),(1466,1085481323207401670),(1467,1630433364417462314),(1468,810742502202146832),(1469,1103514961828012178),(1470,8929066404873044705419),(1471,1052283189531956009201350492207),(1472,927840490828922958),(1473,1135011021960126620),(1474,98416425255046),(1475,70730646787499311108415622),(1476,1080994218401956011),(1477,8633913996643820191879),(1478,96217066455174),(1479,1441184319573041169),(1480,1026941125456904346),(1481,13651113095330943262802),(1482,129206173147179),(1483,1878064824006098994),(1484,3468267135425726201894),(1485,76171182131347188388020378),(1486,837769592356200475),(1487,120410684514451),(1488,1657439569421631536),(1489,73148092724475682144600210),(1490,963870386017198219),(1491,13577735994431354273840),(1492,1026939476189118621),(1493,14630510679),(1494,1135026960717471834),(1495,9335079443522672787663),(1496,1058472370632253579),(1497,1049465171377447046),(1498,1035947225669755014),(1499,127006949105834),(1500,6899906538517589876886),(1501,13651113095330943262770),(1502,129207784546474),(1503,1080977169931173935),(1504,113260302041135),(1505,13577312602188029493265),(1506,8855274911783164182555),(1507,1085496717980573866),(1508,163425616307353245215308726278),(1509,6973711525362110013470),(1510,8412539555311223431340),(1511,792729751483662470),(1512,986376289995923603),(1513,851283145722814619),(1514,8707709979582654013469),(1515,53199193135121246081597470),(1516,12215107647),(1517,810742502202261534),(1518,1139543762470928564),(1519,9298244509318241452204),(1520,102816082665626),(1521,986399381686542483),(1522,76473487157030168680571050),(1523,995415378779332754),(1524,837765749569536138),(1525,1139543212312354989),(1526,1085495068847669424),(1527,87421711687819),(1528,8855491110951476633678),(1529,8634062630277010899082),(1530,4908885406505379406583762569609350),(1531,8929278042715557077101),(1532,1080977167783026705),(1533,927841585709375559),(1534,1035927977571737699),(1535,53199082463666751790989448),(1536,9335151511563211866284),(1537,1139513522210095274),(1538,100066296848519),(1539,96768768680071),(1540,127005338452103),(1541,56523923687580201645129758),(1542,102816552321087),(1543,71032730812578761746538634),(1544,91819959640199),(1545,1058470170803527855),(1546,1058448728514551943),(1547,1135028616763613340),(1548,1135026966354985116),(1549,837756402579759239),(1550,8633787863964255625246),(1551,810742502202245148),(1552,48362862649335527539720221),(1553,788223404620783751),(1554,125358554357905),(1555,96768768532615),(1556,1080962878159519856),(1557,8892141388778314014750),(1558,1139540463399272636),(1559,1085492869287575764),(1560,8043492043707663343646),(1561,824252750724546698),(1562,990912328639144093),(1563,13355929156955920621615),(1564,139104060145757),(1565,13893189777),(1566,1245270),(1567,131957033410728),(1568,11584825526706189361181),(1569,1080981022584717456),(1570,986380138286637190),(1571,9298212923638247186507),(1572,981870484633411611),(1573,76473561182725833286451372),(1574,9298244509318241558704),(1575,132504641339545),(1576,132505178193967),(1577,1053962173465305226),(1578,6899906538517657018518),(1579,6936818041062713122950),(1580,918845935957803149),(1581,1026941122302419098),(1582,1026938926500774048),(1583,7969808679346547925128),(1584,9335156008563756302517),(1585,1026942225773961431),(1586,87421443252359),(1587,916151800327122249307646722098),(1588,13208386729564038815782),(1589,1058471271456170138),(1590,1914089222441812010),(1591,130305752514731),(1592,8486484121854260568154),(1593,8633913992795529773191),(1594,1080977170870698031),(1595,16175112368),(1596,9298194954321929101383),(1597,72846488521905530851418279),(1598,8892393618396671246511),(1599,824246703410618515),(1600,70730646931632093517660294),(1601,8486466158037581258886),(1602,8412692693093797396640),(1603,1135033558256984169),(1604,1026935077941608608),(1605,73148867487726778214138000),(1606,824246703410593945),(1607,215507366371334),(1608,1860048775424000070),(1609,114363102445643),(1610,824254949747777674),(1611,66196326490280453752537226),(1612,120960239345863),(1613,1089955782286262302),(1614,14020088509200706527261),(1615,129207314800841),(1616,9298240006267967209642),(1617,1089997561312190569),(1618,1053968764226060393),(1619,8412526041763293757574),(1620,824256600089026695),(1621,120408805466259),(1622,1135024761694216278),(1623,1135040161366581334),(1624,13355924648408021327914),(1625,1035945026109628550),(1626,8043492070650799120522),(1627,4612208486017445126173),(1628,102816619421843),(1629,13651113095330339184727),(1630,139104060399804),(1631,138554707320949),(1632,9298248983227028275317),(1633,1062978719843836079),(1634,124806650757288),(1635,8412557571359201657000),(1636,1103514962096447634),(1637,1135040163111411824),(1638,8929206002164486258781),(1639,1135007722015465502),(1640,1053944579600277547),(1641,65893947393870761792094364),(1642,119310904803489),(1643,61057653792573688533360749),(1644,1089995916138832007),(1645,1878064824006230066),(1646,3689556004516642701318),(1647,68915671624569631903293594),(1648,711654509138894875),(1649,1094478076094898346),(1650,6862891406993494630427),(1651,1080950781652107311),(1652,8117531279314652823704),(1653,76473487395749536770457777),(1654,9298240006267967250602),(1655,1035926881885814886),(1656,1053929183887835183),(1657,1089957980906864687),(1658,16308977722),(1659,129205167055017),(1660,1058448729051619463),(1661,11806425148020893278240),(1662,9298240006267967332527),(1663,1294399),(1665,8855473044873370263623),(1666,1103501220080320664),(1667,114362699473049),(1668,8486466158036507517062),(1669,963857191340261423),(1670,9298240005716868702286),(1671,71032730817082911062605962),(1672,114861530230040104903606320),(1673,1058466873409659027),(1674,132506923524303),(1675,842273747042033818),(1676,27716730939),(1677,132506990280849),(1678,76171219020333936612597964),(1679,708167594684214036332414230550),(1680,1085496716705767594),(1681,1058463573800632415),(1682,118761148645521),(1683,111230030877649032968880176),(1684,117653515804703),(1685,118761215746201),(1686,1085486271344926873),(1687,8634058125025498710151),(1688,70730646931628243549544618),(1689,37783212016547850399481918),(1690,14698537165),(1691,127005405601961),(1692,1026940026079535257),(1693,8670987639219748421766),(1694,1026941675011047577),(1695,76473450448211049077776560),(1696,9335142497765880496281),(1697,1026941675816779983),(1698,423370803787333661),(1699,1139532216122196063),(1700,10671595670),(1701,10671595543),(1702,986388934446801043),(1703,1067478468093370536),(1704,4612194976866287083552),(1706,100617260548135),(1707,1053939631262097546),(1708,8412652160146925158545),(1709,14942159963120948469778),(1710,1139544311153205436),(1711,1139543212648169648),(1713,132505916399761),(1714,132505916383377),(1715,1139536064547455136),(1716,1035914782559297553),(1717,100615985504289),(1718,71032804635591001771688075),(1719,963884682889658520),(1720,72543445311192783310225552),(1721,100615985504401),(1722,599231895903395886976105873568),(1723,1026941122302386321),(1724,1085492869287116953),(1725,963884683359420568),(1726,6937153602757642903437406078885910),(1728,13577366650333239762992),(1729,76171182140359338062487722),(1730,139102919458976),(1731,842273747645841542),(1732,1035941173657387039),(1734,927843787483856927),(1735,86871620321359),(1736,623994324019996159026714984582),(1737,6899906530270782922905),(1738,12483747926),(1739,626468388938715869480406302854),(1740,824257149844930711),(1741,8671005662968670707846),(1742,71031291808897980798419078),(1743,68915524037108992392355987),(1744,9335137990317962666160),(1745,76171219020333936948150475),(1746,1085492868750631110),(1747,4206308036809350012946),(1748,856725236946700783730016108570),(1749,109412029908202684592807978),(1750,65893320082959671558815882),(1751,100615985438855),(1752,100615985512583),(1753,1053959971152937055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfc20f86cd10dd 0x12bc3ba8939199e 0x2664086469d8a0e 0x2e4c56083d708f2) (w 0x13245bf86bd0db2 0x14dc34e881f195e 0x16f448f842311ca 0x18e42838db3119e)) (q (w 0x108e34786af0282 0x25d44d185af1b3d 0x238c1f780b30836 0x248438a8a330976) (w 0x233c6a388e715b2 0x18e421185bd095e 0x2e241f340b38282 0x2b64097827b057a))) (q (q (w 0x4321f3c8cf11ce 0x18e42de83e70166 0x333c21240b38282 0x141c25787751272) (w 0x1b4c1868c9087cf 0x11e446b8ac1073e 0xdf220dc4c91682 0x251c35586d30f32)) (q (w 0x132420d83531462 0x14dc1f3881f195e 0x24846d980b311ca 0x1a3c46785bd11ce) (w 0x2ce0a086390d5e 0xd9454c8d471681 0x26040a086390166 0x2ce47388cf0b7a)))) (q (q (q (w 0xf9e00481310d09 0x342420dcba308ed 0x16f4467800906ce 0x2ce47381410166) (w 0xe628b803906a1 0x2982059c5c30165 0xd4c36683a51286 0x14dc220894910de)) (q (w 0xe8c43b43518a0e 0x20d465f84c91292 0x14dc52b43a3907a 0x141c41a8841197e) (w 0x91411f89c68847 0x14dc5b98b92884b 0x89c4cb8a1e88ef 0x145e2468abf0356))) (q (q (w 0x2afc28b8aa70ab9 0x2e3a31ccad9091a 0x1c4c38f86ed0c9e 0x1a3e42b88630d6a) (w 0x25b434789031719 0x6040bd817f0282 0xeac05988f3137e 0x12342de86390976)) (q (w 0x2e7c5c68d968d1f 0x4b423a847306ce 0x49c58d469d891a 0x1a3c4b686828d5f) (w 0x26fc0bf81410d3a 0x18e425d88e30d5e 0x2cc24688f30b7a 0x188a347c1411b36))))) (q (q (q (q (w 0x1a3c34446238256 0x18e425d88e30d5e 0x170c47985bd0282 0x18e6059848d0c46) (w 0x1a3e182838710b9 0x2d0420d812b1405 0xdac4818a028d3b 0x145c347855d0d6f)) (q (w 0x123431c869d157e 0x145e0a085bd0166 0x60462186b7114d 0x145c25d84bf0706) (w 0x2cc24686390d3a 0x145e2e181410b7a 0x1a0c34385a106a1 0x240c46a86890d52))) (q (q (w 0x260428b8a990282 0xd4605986230b7a 0x12fc0bf89030e31 0x2cc0a0862306a2) (w 0x18e665580b286a3 0x141c264841f12ad 0x1a1c2d085370bae 0x1a2446286a90d06)) (q (w 0xd9c20d441f91aa 0x50431c841f0256 0x260428b8a990166 0x170c1a884790b7a) (w 0x16f4645847286a3 0xd44501812b1436 0x33a220fc0b30282 0x1c8a2ebc2ff0706)))) (q (q (q (w 0xb7c5fa46b9895a 0x1ae40d381a5021a 0x34425a84b70072 0x145c2de816d02d2) (w 0x4ac50d848f0662 0x1224245830b0166 0x50431c8a03083e 0xe62e183511402)) (q (w 0x14414a82bd0219 0x50468485f502da 0x76405980391756 0x2ce2e180390166) (w 0xe405985c3089d 0x27045da83a68073 0xf040a0848d0167 0xcc646781d98072))) (q (q (w 0x248466a8d2316e1 0xd4646783c11536 0xe944e88d230541 0x2a6c49088bf0982) (w 0xc2a150c8cf0782 0xd444e084891626 0x233c1e08a9b0542 0xcc40a08d9b1242)) (q (w 0x11ba150c8cf0072 0x2c2a198c9f70862 0xe941a8c73b09c6 0xa862e182a0883f) (w 0xf040ec8d351a39 0x7660a08d9b0072 0x2eac40988e11431 0x286228bc1d90542)))))) (q (q (q (q (q (w 0x286231cc8eb1466 0x1b1c53b86391a5a 0xa8401c83c10282 0x15e20ecc1d90a2e) (w 0x762150c4e309ca 0x101c45341d98b86 0x16f458f8b0f145a 0x28042278039091a)) (q (w 0x257c501451783b2 0x12d625a86399a9a 0x145c35b8da3114d 0x50422785bd0d3a) (w 0x145e0ec88e70072 0x5fc28b83050bad 0x16f40a084c10d3a 0x12d40ec88e7089e))) (q (q (w 0x764473844f0282 0x5fc35c810c896b 0x25fc501451791ce 0x239c0a08517025a) (w 0x76422784b50986 0x1a7614a82bc8baf 0x1a1435bc0511a2d 0x145c09685d70012)) (q (w 0x113c25a84c30b7a 0x18e225ac1d911ce 0x113c47381410972 0x1abc35b8a028973) (w 0x1784244812d08ea 0x113c0a08a01096a 0x145c0ec88e70072 0x178424484b9097e)))) (q (q (q (w 0xe42278a01096a 0x266201cc5c303b2 0xe3455f414187e6 0x170401c41d993c2) (w 0x1d7c25887c88073 0x2b2451644b18072 0x12e61af89e0896b 0x108e41984231071)) (q (w 0xcc619882a10971 0x20cc41c83a31081 0x19cc2df84410972 0x19ca198c4b10662) (w 0x12c419888f30972 0x287421888828663 0xcc625d84b10662 0xe43af84af0f95))) (q (q (w 0x108a198c3310747 0x27842708a4d0b7e 0xe438e44318882 0x28c0998185095f) (w 0x68c58e88ec8a2f 0x28c25780d701de 0x11cc237839d087e 0xed421883bb124a)) (q (w 0x12c419883c10756 0x20cc283847681df 0x210441e8cbf106a 0xf5c1f488e31072) (w 0xf041d585bf01de 0x238a077c4b10662 0x220c52683e909c2 0x12fa23bc3b50782))))) (q (q (q (q (w 0xf041da843101de 0x12c419884770756 0x62c06b877e81df 0xf0c01c8517186a) (w 0x10fc0518925097e 0x11cc0ec846f073a 0x3bc47988e307d2 0xf9a06bc4b10662)) (q (w 0x35c1d140ef86ce 0x1d7c25587cc81af 0x16ec06b83318072 0x16ac47140d78746) (w 0x10c61e0839d876a 0x122c244891d0615 0x6a40d68abc88ef 0xe423b84ab835e))) (q (q (w 0x29d223bc4b101ae 0x32fc41988350a0e 0x293446b88391082 0x12c41e084d30b7e) (w 0x35c245848d08f2 0xe8c2dd84770756 0xe8e16789ca81af 0xcc223bccd30a65)) (q (w 0x5d437640d781ae 0x37e06f80d68663 0xd2c4f083f114f5 0x12ba223c44711e6) (w 0x34ac38e44b1889a 0x1e5228bc0d70072 0x12c428b45d7922a 0x2ae05581668963)))) (q (q (q (w 0x13040b3c17f0e39 0x28044f680d70072 0x2042227c4b1089e 0xe40b344b1895a) (w 0x3214261451781ae 0x1c4a227c44f0a2e 0x6846c843318662 0x19ce01c88e88c73)) (q (w 0x113e22780390955 0x18e2342c25112dd 0x12c441046398336 0x1d1c25687448963) (w 0x22c110805e8d5f 0x341c38e405f810a 0x113e22780d70072 0x1f221d0c3a10975))) (q (q (w 0x1ade01c87cb095a 0x1f5439f82e70f89 0x1ae63bc870a85cf 0x1be435ec7790fad) (w 0x6942af46c78f92 0x35a2afc975040a 0xe44fd46cd9186 0x35c055843e8db3)) (q (w 0x2ae22784b3096e 0x113439dc17f097d 0x108c4f0475b81ae 0x16fc1da83ab0882) (w 0x1a22211c44f0782 0x232a3cac1250252 0x1b6421184bf0d9a 0x2362211c5170b76))))))) (q (q (q (q (q (q (w 0x27823ccc0390956 0xed43cc84b311e6 0x1b6428b8423089e 0x7dc59c44238ce6) (w 0xf344f686de8f33 0x10cc25a46df889e 0x1b7c3eb44b5897e 0x12ac21180390a2e)) (q (w 0xe0c1b846df8072 0x2ac069871c8f63 0x35c01c89ed067e 0x145c25a8423089e) (w 0x2ae2dd8423089e 0x6044af80df0bad 0xc0c18383d501ae 0x113c36f85630156))) (q (q (w 0x235c22740ab8846 0xcfe3ad84ae81bf 0x1f4421180ab01be 0xb3c34240ab8072) (w 0x30945098a0f01bf 0x283450084b10bc2 0x11e405583ab0d5e 0x123c244848d089e)) (q (w 0x20e418544b18846 0x210406f874c896b 0x12d446b88350e0e 0x12c41e083c30776) (w 0xe2c2468489091e 0x108c22783ab08f2 0x2ae05586b68847 0x12bc0bf87d11a79)))) (q (q (q (w 0x2ac1da80d70072 0x5a2055c423089e 0x9a406b442382ce 0x12c60948a1a84d3) (w 0x12ba28bc98502d1 0x5fc4af45d78d9a 0x1a1636c80d7095e 0x1abe06b8a65095d)) (q (w 0x12b435786850f11 0x2f4401c85d70f96 0x1b6425780d702fe 0xe42eb87ca895b) (w 0x175e45086388073 0x138446b86231682 0xe45d58365149a 0x5fc25683b50782))) (q (q (w 0x2ac22780d7095e 0x123447982688073 0xabc09b42698072 0xda40b5816901b6) (w 0x13942f3852d0a5e 0x127c46c84e109ce 0x113c06b84b70966 0xcfc05584ad0072)) (q (w 0x90445a40db8ce6 0x69c0d1802904d6 0xfb450f82dd130e 0x23cc09688e315f2) (w 0x11d423788cd0c46 0xd9424682691682 0x12b41e083c301b6 0x35c22780ab0072))))) (q (q (q (q (w 0x1bba055c8730073 0x1dc206bc17302e2 0x36e3b48765136a 0x4de01c811108c1) (w 0x23d2134c039149d 0x5c43a4433f8072 0xe444ed43b58ed2 0x234c254438b8716)) (q (w 0xe468c444f9396 0x12be60e8772895b 0x3542311c1710e25 0xd5c51846738072) (w 0x1abe28387788d0b 0x1bfa35bc3cf1489 0x2b12366c76502e6 0x5d438146d98a92))) (q (q (w 0x1d6e67082a48dbf 0x1c523f9c03910c9 0x5c43ab48418c46 0x21961718cfa90af) (w 0x21ce13c81ed0f41 0x2cb2288c1a50a21 0x21cc15b48778b66 0x46c5e748738572)) (q (w 0x22a44ae48b5823e 0x232e12d8c069173 0x66a466c007194d 0x65c15a48cf8236) (w 0x16cc43b88a90236 0x233e08f88ce90ef 0x1b92469c1f7032d 0x60426146e58072)))) (q (q (q (w 0x5d437848e1879e 0x9845e048e58e6e 0x23a601c8a2491cf 0x30b2475cc310ee1) (w 0x23d648088ed8a92 0xf4c472c0d711c9 0x582484c16f0986 0xe421441618072)) (q (w 0x118e01c84628853 0x117a230c03908c1 0xe4216445f8072 0x10be01c842e885b) (w 0x1192215c0390855 0xe41cd44658072 0x245601c892c8737 0x1dea174c03905d1))) (q (q (w 0xe43ce477b8072 0x17c601c85f08f3b 0x225a371c0390dc5 0xe437348978072) (w 0x1afe01c86be8dcf 0x161248fc0391481 0xe456345858072 0x18e01c80629243)) (q (w 0x223a492c0391371 0xe443f488f8072 0x24b601c8a6690ff 0x22024a3c0391a89) (w 0xe436b48818072 0x1a4601c86908daf 0x19024a4c039150d 0xe454b46418072)))))) (q (q (q (q (q (w 0x224601c889092af 0x1b724b6c0391731 0xe419246dd8072 0x23be01c88ee864b) (w 0x35f24ccc0391a65 0xe468f49b98072 0x1a9e01c86a6937f 0x234201cc0390c2d)) (q (w 0xf042be83a5070e 0x1ac11f80628c2f 0x279e33a842c93a3 0x18a4fbcb0b0749) (w 0x41c32049f980ea 0x27ee18a842e8c83 0x219e0b0886719c9 0x298a500c06700c5))) (q (q (w 0x7e423b496592ca 0x280e54484c288ef 0x54a506c1fb124d 0xb3c3aa41538946) (w 0x9443874a0f90aa 0x284e0918cde9423 0x2866001800901c9 0x2152512c55516d1)) (q (w 0x3243434a318a6e 0x1bdc07e40cf819e 0x1f0e09487c29483 0x1774522c0ab0da5) (w 0x2ac36985a6949b 0x1f62527c2e1058a 0x5c43ba816f150a 0x295e41e81830eaa)))) (q (q (q (w 0x1c3c0b98a5b0ee9 0x22843434a6394ae 0x1d545318113022a 0x5cc3ba816f02ea) (w 0xc9252bca570e1e 0x295c3994a6383ae 0x23be17188ee94af 0x299e21f85bf0659)) (q (w 0x2372539c2cf10c9 0xd0450e4a75939a 0x320c1214345868a 0x170414b80dd192a) (w 0x2a1e0b78ae0943b 0x2a3e09780a717e5 0x2a5e1488b830479 0xb7a553c1f71b31))) (q (q (w 0x7e459c4ac1891e 0x19bc33c845e958f 0x2b2666382bc8cdf 0xe6a573c3df11d1) (w 0xf7c2324b0b8756 0x2c761c2836e9637 0xe94043804b0451 0x8a62748b428097)) (q (w 0x814596c0031905 0x2cb659682029687 0x12ea5b4c3c10541 0x8c1d34b6b8bbe) (w 0x80c02883e696df 0x2dc62de871c87cf 0x2dce10a820f054d 0x12fa5bfc49b163d))))) (q (q (q (q (w 0x359a5c1c49f030e 0x12fa470c18111c2 0x359a5c9c49f02f6 0x152451648c99192) (w 0x12dc32b4b998aa6 0x80232bc48d11ba 0x4a40f9420187ce 0xf9e1ef846083e7)) (q (w 0x2ba230c3df085d 0x1f8a5d1c4670106 0x2a0a433c9bf10ce 0x17924dfc52d0706) (w 0x2ac3554b999732 0x9442b64bab8ade 0x7c60f887b2979f 0x17623d9c675085d))) (q (q (w 0xb5c2ab4bf5948a 0x30760b887448aaf 0xf7c0f1898b01b5 0x33fc3b387750dc6) (w 0x262e5cb86e281b7 0x11ec232810f15a1 0xc5c187867908fe 0xd5c0ae86e3136a)) (q (w 0x137c26c892c821f 0x63c0c98528861f 0xc3c17a810e862f 0x1a7c18b83df02ba) (w 0x10ba087c3570dc6 0x33620aec4650732 0x272a17ac89304f2 0xb4045430f948a)))) (q (q (q (w 0x1d1c5a487668733 0x319425888c495a3 0x5c43928767120e 0x1b9a258ca29021a) (w 0x34a43b349f193e2 0x29246bc44b18962 0x5cc5684a29989e 0x12c4380810d02ea)) (q (w 0xbc06a80f28963 0x69c0d58264805f 0x2e5e35186e695a3 0x236a5fac53717e9) (w 0x2b41404c3182fe 0x1ade22986b69887 0x12fa641c15f11ba 0x322e0c28c85893e))) (q (q (w 0x179a648c5350c35 0x262251cc2d31472 0x15cc11f4ca783f2 0x28a60c28a288ae7) (w 0x1b12655c663112d 0xd5c4f84caf8156 0xc2c4a08c2e93e3 0xadc51782b49283)) (q (w 0xf7c1ab8464945f 0x1f343e487d5197f 0x1dd266ac7d9199f 0x1d943b48771197e) (w 0x33664f684be997f 0x30361708c0d0f89 0xe161d2838511a1 0x11400981dd12c1)))))))) (q (q (q (q (q (q (q (w 0x1b8c31e891f054e 0xc943e242a785c2 0x3fc15f81d7055e 0x258665586f491a3) (w 0x5b466fcb5f0e39 0x5fc5d24ce588d6 0x33940b6816919f7 0x2702672c5bf08d6)) (q (w 0x16e44bb4d0193c2 0x2e4268bc1f716fa 0x337a68cc7d119ca 0x337e5aa816d1a2e) (w 0x34762dc84cd0a05 0x118a68fcb4d02d9 0xb1433f87db1872 0x3fc19288d1112e))) (q (q (w 0x7e429587c503ae 0x303400187cd1696 0x941218d1f02c6 0x234601383a906a6) (w 0xea4468812d192d 0x347c0018025004e 0x140018dac91a3 0x224c468816b1a3e)) (q (w 0x21e616188789873 0x2a7439f80810df2 0x9143e28c390232 0x90c120889303ae) (w 0x23440b58d1f01fe 0x33f42cc82b49873 0x6ac51d89a114ba 0x20425b83c104d6)))) (q (q (q (w 0xe9c0de81f9131a 0x23440b58c390052 0x30e401489871b5a 0x5ac68f80050006) (w 0x1b0c3594c3991a2 0x6f44d18abd18e6 0x1f5a0dec00312ea 0x6041e086f91112)) (q (w 0x11ac1d581bd0fb6 0xa41d483a71696 0x347c00187c512ea 0x1f54468816b02de) (w 0x37c3eb41bd9872 0x2f543ed83ab0782 0x20436186f9185a 0x314c468816b0fa2))) (q (q (w 0x9043e681170e7e 0xa412182af0faa 0x30e4001812d1696 0x1f5a06fcd1f037a) (w 0x1a8c293853706a2 0x2f5423187db0cfa 0xe141c383530bd6 0xabc06f8229074a)) (q (w 0xca4014824303ae 0x2d2c629873f064e 0x6f409681170f9a 0x347c07f8c390faa) (w 0x2edc59c40df8006 0x6f4028855e837b 0x2d821a8c3a7074a 0x1340b6816902fe))))) (q (q (q (q (w 0x337c0de855f0012 0x34640e5455f81be 0xdcc0d28c451206 0x144102877f12ea) (w 0xd442af83a90706 0x240a102c0df19be 0x1ace3bf837319ca 0x13c5888cfb02d9)) (q (w 0x81459c85bf0d66 0xd442af83a90706 0x9aa102c0df19be 0x26940b483518102) (w 0x13f42978575133a 0x8fc1d382431672 0x157e06f8205037a 0x157c051835102d5))) (q (q (w 0xda44ce85750efe 0x13f41d483a70a5e 0x2ce412189a5037a 0x6f610280df047e) (w 0x1be43eb825110f1 0x1cfc0b581810782 0x1f1407f86e90146 0x7ec3bf81d719be)) (q (w 0xd4606f8205037a 0xb0c5c7810703bd 0x220c3eb87cd04a2 0x12dc1e086f90e7e) (w 0x29c3e2818102f6 0x337c1a8816d02d2 0x6f40fd877f03ae 0x22520efc0df040a)))) (q (q (q (w 0xb0c192435182f6 0xd4439f855f820e 0x1dfc0ef8a9d0f9a 0x8140de81d703f6) (w 0x37e06f8cdf0f8a 0x1f2c5ab833f19a9 0x72c2dc85bf09fa 0x298c06f8243134a)) (q (w 0x1f1445182c3020e 0x1c720dec7cd0012 0x1c720dec1bd120e 0x26ba0dec1bd166a) (w 0x5fc4bb8ba500a2 0x72e095816902da 0x41c19281d71671 0x6f43bf81cb0f9a))) (q (q (w 0x33520e5c7c50586 0x1fcc33f8695130a 0x13f407f812b112e 0x1344ea8243048a) (w 0x16e42df87cb148e 0x1dfc06f82c30396 0x37e3e282e1037a 0x37c5aa8d17121d)) (q (w 0x1cfc5a681bd0efe 0x6f612887f281bf 0x1dea06fc0df16a5 0x279c44b41cb8b42) (w 0x94413441df862a 0xd465a380de840b 0x5ec1a88c050dd1 0x1ec0a940df81be)))))) (q (q (q (q (q (w 0x168436b407b806a 0xd461e689ec82a7 0x1ace179824d0bf5 0x8fa223c44b088d) (w 0x1aec2c4859f0cda 0x33fc42586e50992 0x21444c0804f0a66 0xad4671868904da)) (q (w 0x1e540e2884516ce 0x24b2225c1c30da2 0x214441583df0992 0x167c67f812f103a) (w 0x300434485c30b7a 0x7e40f681f71096 0x1e540e288450896 0x30a2225c1c30da2))) (q (q (w 0x6ec22582d305ae 0x2bc1eb892c8897 0x7dc42586890992 0x19b642282bd0eba) (w 0x21fc48f84271259 0xabc650884b0992 0x33fc0b8866d01fe 0x21446658b310ee6)) (q (w 0x1d4c2de8993103a 0x30a4168828b0b86 0x6ec0d98839198e 0x714422844b0386) (w 0xa4c15e466d9342 0x19b40e186d08d87 0x46c08f86888daf 0x7b414982b48ef7)))) (q (q (q (w 0x13415a48798cda 0x207457388509107 0x20ac24085c30b7a 0x331c4418689025e) (w 0x214c0dd883910f2 0x1d4c07f866d0896 0x33fc0e186d70ef6 0x112e0e186d70f2a)) (q (w 0xaac121466d8486 0x19b42a882988daf 0x319a2a8c44b19fe 0x1b94591866d8d76) (w 0x9b4486823d0556 0x33ac33686e490f3 0x21e436b88930cdb 0x19b236bc26d034a))) (q (q (w 0x8f410f82230a5e 0x260436b8c2903da 0x154422585bd0b82 0x112c14c827504da) (w 0x1a243ca854e8897 0x153e22580d901ba 0x1dcc67f8171123d 0x90c0e1877b0ea6)) (q (w 0x2fc2a782bd01fe 0x153e2258d990896 0x1cc438681830ea5 0x9143f9817302e2) (w 0x1dcc41c82970482 0x7dc56d8cff057e 0x1cc22a8c44b0a9e 0xadc051868901aa))))) (q (q (q (q (w 0x154422581f7052a 0x33fc371444b8a9e 0x15460b889148a9f 0x19b607583df0cdd) (w 0x1f32294cb970a51 0x27a4260466f81d6 0x114c5848b588daf 0x1fb23bdcc3b1a4a)) (q (w 0x2bb23cac82b0222 0x7fa3e1c7c303fa 0x16dc23941ff8b2e 0x165e2c98591056e) (w 0x16de11385e307f5 0x1b8a43cc2c517e9 0x155449e488383c6 0xc8c2814889834a))) (q (q (w 0x225612d8b648647 0x23461b481fb0a65 0x263a36bc6d7117d 0xef44bd88fb15f2) (w 0x240e1b28d6c877b 0x3e2486c38315bd 0x74c45b40318062 0x614503493d9abe)) (q (w 0x268e1288ba092ef 0x13024d7c17b140d 0x274a4f3c49f030a 0x274e07980f7069a) (w 0xd2e22884530695 0x1e824f4c6f71511 0x2f0c3784a4784ae 0xf444004a898ee6)))) (q (q (q (w 0x200c407880b1012 0x1ddc257856a95b7 0xc542304adf8ee6 0xe261c48c5895db) (w 0x21e043821b0405 0x86e246849b06e5 0x20a22abc49b0aad 0x2452584c82d1776)) (q (w 0xb8c44b4b118492 0x162c1ef8b089663 0x294e52982f28b17 0x1dbc49c8cdb0a9d) (w 0x10341fc49398eea 0xe617080389613 0x29e64718b2514f1 0x2b4e56986ad02d5))) (q (q (w 0xb843d687ab0252 0x2b5438d47ad85d6 0xbac3d587ad166b 0x37c17547ad85c6) (w 0xac46544b4d8f5a 0x2d860e1824316a7 0x2ec25b2cc551125 0x28360708c95141a)) (q (w 0x49c5c7c5c31901 0x2e5e64a816d171a 0x70c1218b5312e9 0x2e5a5a9cc9502da) (w 0x1c7c5b28b530b82 0xcba5a9cb5105c2 0xea443089270b86 0x2d4c001804f009a))))))) (q (q (q (q (q (q (w 0x38450e404f82da 0x7dc34e404f809e 0x13c5a64a1d8252 0x3422027c7ad05d6) (w 0x249c6844b538006 0x2d845c64927809a 0x2d3417087df024a 0x5b402782eb0f5a)) (q (w 0x1f7c175890f05d6 0x1e225b0c2e1009e 0x2d8406e80d9143a 0x1eb45a6804f0fbe) (w 0x33fa027c2e105d6 0xea2027c04f02aa 0x2ebc26047ad9116 0xf0415086d69117))) (q (q (w 0x7260e483a68daf 0x236250ec0670dd9 0x222e1e082a11116 0x23662e18d050bd1) (w 0x34da5a6c9570eed 0x6ac5f24b6184b6 0x192e3258bec972f 0x2e8624689e1185d)) (q (w 0x2ebe5c48b970ab9 0x25e25dbc12d1b61 0x7646ba4979864e 0x76625f8d850822) (w 0x12fa208c4e51a9d 0x1eda5ddc17f091a 0x35406547b7860a 0x1a6e094869a8197)))) (q (q (q (w 0x2f1a4e6c3bb1399 0xc142d54bc383ea 0x124e2498b1e8b57 0x27920bcc11302f1) (w 0xd1c5834b1f893e 0xa36183828c960f 0x2a3a347c3910d1d 0x242f74a8f8012)) (q (w 0x2f1e0c4877a8bdf 0x27a211bc2e3046d 0xa8451b49e998ee 0x276e15089da946f) (w 0x18a480c9011859 0x25141b146ad8d5a 0xe2e17f838a86c7 0x1542082c18f0209))) (q (q (w 0x2ebc2ac42e585ca 0x34e0698a668aa3 0xe2a2acc0090f85 0xc493438b860e) (w 0x249e11389548f87 0x5a22cbc5970b39 0xd04015495582fe 0xb5c1698cc48683)) (q (w 0x27041ce84ba94cf 0x218459083a4873b 0x2e861f48ba09643 0x28b2585c3531615) (w 0x1ebc1e38407161e 0x13c25d7cd8511e6 0x1a45ed4bd58dba 0x24d42784be596f2))))) (q (q (q (q (w 0x30163b387730ede 0xdb2616c3790ed1 0x162c4944c398706 0x1e822c5c98b03c6) (w 0x158454149299676 0x15f41ad85788ac3 0xd6e5de854b137e 0x1f7a2a5c2d910ed)) (q (w 0x21de3b288030222 0x1fca622cc47105d 0x33841924c4799fe 0xd6e1ad8ae298b3) (w 0x1bc24e8c1d713a1 0x1fc2633c77304a2 0x24ae4958741059e 0x10a2523c25b148d))) (q (q (w 0x10442994c73862a 0xf0c6ac44118a5a 0xf042744c779832 0x325e1508a2889d3) (w 0x2032666cccd10a9 0x2fec3e94cd59a06 0xdf43e94bfb8852 0x271c3f94cdb8fae)) (q (w 0x338e104810499bf 0x339612a825917b5 0x316a67dc2d91081 0x106404f4d038246) (w 0x302a04fc14f056e 0x127c56b809f0236 0x33940b78cfb1082 0x27c3b68c82813f)))) (q (q (q (w 0x2c4520814e813f 0x22c3b68c0b0236 0x6945ff8ce50066 0x339460580090066) (w 0x2c620b80fc8067 0x1db4019818305bd 0xce04f816f034a 0x2f6a04fc381090d)) (q (w 0x24442574a418c06 0x23f42ee85351a36 0x11e44f68b1d0dc6 0x1db4175815f0d6e) (w 0x1dec3bb82bf1276 0xe24044477b8eda 0x2904169877a9223 0x24423bdc16f0e2a))) (q (q (w 0x24461e18c3b0c06 0xe2402d805506e1 0x27b422884be80ab 0x2241e78c251872) (w 0x2634488876d00aa 0x1db41e78cd880ab 0x1da4240830e80b7 0x320c3bb82cf00b6)) (q (w 0x30941e984510ee6 0x26343b8876d05d6 0xe26175830e8113 0x1dcc68d85351499) (w 0xbac16784810712 0xf3e4c687690ee2 0x1db41e78c830eed 0x2f8c49d866a879f)))))) (q (q (q (q (q (w 0x1540448399079e 0x5bc38a87370ef6 0x1c540d3803280ab 0x1adc4f684c08067) (w 0xe2624083888113 0x16a1e7c76d0111 0x1da41e78c2508a2 0x1dcc3b687710712)) (q (w 0x162202dc777059e 0x1dd437181e312c6 0xad4263826d04f2 0x8b402d889f1942) (w 0x974641829b05d6 0x16e3b68ce504aa 0xafc1758c21061d 0xc3e1698777055e))) (q (q (w 0x1da21c4c76d0931 0x25bc22783ab0112 0xc3c15e80ff0712 0x2f1c3b28773048a) (w 0x1dc414282bf0eda 0x97467282d30eee 0x32844c9875e861f 0x16c169830f113e)) (q (w 0x15412e825519ca 0x1c5414d822d0e6e 0x33b202ac03302de 0x339415a866b05ea) (w 0x263457b8b6704ba 0x16e14d822d113e 0x30ea17ac2750ebd 0x1a7c3b2852706a6)))) (q (q (q (w 0x1dc417586e313e2 0x2f2c02d8777095e 0x48c3b480550066 0xbd415a82b703ae) (w 0xc3e02a80331796 0x97445a83d30731 0x9dc5eb89d2879f 0x52c15b814f00b2)) (q (w 0x2d4187825d079e 0x16cc38a876d02de 0x16601980551796 0x15c11588b10ab5) (w 0x1646728bdb03da 0xcc5e5805b02de 0x3543af405980aa 0x46c335805b81e6))) (q (q (w 0x52e5e580b50b66 0x1ec0a582f51651 0x1ee05a8bcb0eda 0x2ca445a802d00b5) (w 0x6ac60080b50512 0xd462f405b931a 0xd63b684a313d2 0x16bc33583cb0731)) (q (w 0x16c01a8ad716ba 0x16cc3b680b500f6 0xb454040359796 0x33945ed8a550cd6) (w 0x2f2c02c85b3006a 0x5bc38a803300aa 0x2e0c50389dc8067 0xbac3484035893e))))) (q (q (q (q (w 0x1665b183a680ab 0x16e423c80550ee9 0xb3c3b688dd0eee 0x292439b88dd0eee) (w 0xb3c34840558eda 0x1cdc3bb847905d6 0x1dd43b688dd1492 0x31645ca87b480b7)) (q (w 0x18c59787610592 0x1bc43b8806b06a6 0xeac1e989610736 0x322203dc73705d6) (w 0x24d403d80b58716 0x2ac36986e70cc2 0x1d942dd876705d6 0x1ddc02a876f00b6))) (q (q (w 0x29244f6876911ba 0x2d203dc4790eda 0x1543b6807b0782 0x11e416785dc80f7) (w 0x14d452487370eee 0x1db446e805513b6 0x1ec1758a45096e 0x16c2de875e80ab)) (q (w 0xd4c26380bc80b7 0x198443e839b09da 0x1db40b8874c80f7 0x2f6283856e816b) (w 0xc540a5c4c914e1 0x8ae29b8568829f 0x6a40d682a104d5 0x40c67087408513)))) (q (q (q (w 0x127c3a688dc85d7 0x312417587e285eb 0xc3e161874485d7 0x24b21ccc1e10649) (w 0x5cc37c43cb8362 0x113e0b98702879f 0x1c3a24ccb9d0f99 0x12d2251c8510ef2)) (q (w 0x14d41d5838d0ad2 0x1dd449a8460896b 0x1e1439644618ed2 0x292a2adc7270e66) (w 0x15a617f83010b6a 0x1d3a2d9c8650fad 0x1d4a2dac7531102 0x2f3a3bdc77302e2))) (q (q (w 0x15b43dd47b58762 0x271c49c86e71286 0x17041e1823f00c6 0x155c0968a2d19fe) (w 0x88c29a8a3b0b3e 0x135415c826d0aaa 0xb5c2f5821d056a 0x28ac4cb84bb0756)) (q (w 0xf4442244d58356 0x2074428882b1096 0x227e125856c8f77 0x1b9c35d89430f76) (w 0x170403282e30dca 0x1d406d406592b2 0x14d42ab806481b7 0x87415a826d0446))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2aa8a3b0ad2 0x265c25d83ab05ae 0x170c26a81ab1456 0x30ec2128ba680cb) (w 0x1b9c35d89430f76 0xe5c02785c30dca 0xad415c826d0106 0x123416b8535043a)) (q (w 0x6ac5ee80650b82 0x2f7226ac41505ae 0x1bb22abc2d70356 0x15a637389430f6a) (w 0x1c8c2b482e30d59 0x15a60b58b510302 0x20ac3df82e315cd 0x8f42b4881d10a2))) (q (q (w 0x4d42e182950526 0x3fc15a8b6708f2 0x36c693423d8572 0x18c4a18a3f0496) (w 0x9b42e1899d0dce 0x8f40f98cff056a 0x155c29a8223043a 0x127c246841509aa)) (q (w 0x6940d682d700ca 0x204c0a7882681b7 0x170c40044159052 0x36c401880f15ce) (w 0x3fc11e81f319fe 0x14d4111821d0572 0xb5c0d681a50aae 0x194246849f08f2)))) (q (q (q (w 0x29b44c5406589aa 0x19206dc3df15ce 0x16f416b8a950b82 0x884042826680cb) (w 0x7ce3db89e0834b 0x4f4106808f04e5 0x2eea047c611027e 0x12846ae413d9466)) (q (w 0x1fac26487e8827f 0x8765fe87d4841b 0x88656783450615 0x279211ec4d30a65) (w 0x11240b643459492 0x357c49e82628943 0x15a635b89ec8aaf 0x18462a486eb15c5))) (q (q (w 0x1ab638681730ee5 0x28a21e7c3cf0ebd 0x5cc375c6ed0e0e 0x1efe0c48d248f6f) (w 0x24461e181871515 0xa644acc3c112e1 0x7b40d3827504d6 0x25be0e182410486)) (q (w 0xea415880270531 0x70c12185bd0836 0x277629b8848933b 0x254a4f2c5271122) (w 0x210c427837d17ee 0xffc4f287fb0f36 0xaac1908ceb0616 0xe5c02782990056))))) (q (q (q (q (w 0x1fee2e0824503ae 0x15bc65288910e59 0x1fec06a89710756 0x1b9c35586c50d46) (w 0x96c0e8844b0156 0x75c027896f119a 0x904122824303da 0xe5c2de8cf90b82)) (q (w 0x28c422541d18386 0xa6413a8a4719d6 0x1a8c399852701aa 0x21343f986e7057e) (w 0xd4c1af81d114ae 0x90c0eb804f133a 0x33e40e18241048a 0x26720e8c3970b7a))) (q (q (w 0x20d43fdc89106a6 0x75c027883d1066 0x33e42e081c30486 0x207a419c3970b7a) (w 0x74440c881b0ff6 0x33e40eb85c11066 0x16f402781c30486 0x19741ae41d1872e)) (q (w 0x197626e837b042a 0x13240dc82cb0e9d 0x63432e852509b2 0x17c4317896d008e) (w 0x11e02786e70d46 0x163426f83e303b5 0x148415a826d0b12 0x1b8c0f1804703ae)))) (q (q (q (w 0xbdc02787f3057e 0x2c5a023c8e519e6 0x75c0ed82b507c6 0x1b8c0f184c91122) (w 0x1fcc15f8d6905ef 0xf8c033876287c7 0x1bf417b870887c7 0xafc6858cf307c6)) (q (w 0x239402388f10fe6 0x115c091812d1a16 0x11e02786e70d46 0xbec0dc82f719e5) (w 0x14a41038d0b09ba 0xae40eb82030a4e 0x18bc03187f3057e 0x1b9c35183170be2))) (q (q (w 0x11cc5848224840f 0x81c0b788e5091e 0x106c6d8835306be 0x18c2e08011008e) (w 0xe5c2de804f03a2 0x14d454684ee808f 0xd4c4488523045e 0x1c3c38484c911f2)) (q (w 0x11c12289c90492 0x170437386a310fa 0x16f402781d100c6 0x18c5db8cf1072e) (w 0x11e1cb804f03a2 0x18ac38481b503d5 0xca466f89c90596 0x1bcc47c86ef0bfa)))))) (q (q (q (q (q (w 0x1b44c387050dfa 0x18bc68580c100ce 0x4414d85f1123e 0x14741cb804f00c6) (w 0x106c09188e501fe 0x2be42a641b586ca 0x24543bb83bd1642 0x6d437887370492)) (q (w 0x26041b1852d09ca 0xe9409188e50c62 0x18c02383650836 0xe5c2de804f03a2) (w 0x2be42f44047976e 0x139459082af11f6 0xf1429685331532 0x2a7464f841b1302))) (q (q (w 0x6d62de83650c62 0x123c25e895b08e5 0x16f40b7812303a3 0x2b64016805e83d7) (w 0x2edc0b781eb1082 0x7ae02383c30b7a 0x2f4291856509d9 0x21f405586ab0992)) (q (w 0x1cbc39986e70d46 0x81e12583530e5a 0x81a043cd57010d 0x170402783a51136) (w 0x2242103c3970b7a 0x2144422884b0462 0xe941a9820714a6 0x16f42e085f10c9e)))) (q (q (q (w 0x6240318397009e 0xe5c0278b6f00be 0xa6413a891a840f 0x904301897104b2) (w 0x17c0c482070386 0x26cc20f420796de 0x48c0c381d0844b 0x170456c8225040e)) (q (w 0x11c1e185bd036a 0x290c47741d183d6 0x1d3a043c063010e 0x7420f5c849059e) (w 0x12a0e8c003000a 0x21c1568bdd19d6 0x21e1cb804f0ac6 0x212c28f81db1121))) (q (q (w 0x21443b98845103a 0x12a103c7fd106e 0x89615089db04be 0x19d41168087040d) (w 0x21e1cb804f112e 0x90c12082ab19d5 0x5bc112808700c6 0x9d40e881ff00be)) (q (w 0xa401180270532 0x44027830d0642 0x6d41cb85bd176e 0xf0c1d2835f1296) (w 0x21e0018005008e 0xe9a0dac8f31251 0xf0c1d28353010e 0x11e0018005008e))))) (q (q (q (q (w 0x16342c483df1759 0x145419086c8810f 0x20ec65d881483a3 0x7fe26f84d91046) (w 0x185a000c0910001 0x744629851903a6 0x74e02380030b82 0x81e38183790e21)) (q (w 0x30b43bb42258e1e 0x8940338cf3045f 0xb2e37181e304bf 0xbde2e08a5f03a1) (w 0x1c043a38b111041 0x20bc48a8748862f 0x333423143639636 0x8941248363105a))) (q (q (w 0x225c371867f03c6 0x26242998353062e 0x5bc07f81170562 0x26040238ae11b62) (w 0x33e403185bd0b82 0xde61368397009e 0xb2e1cb804f0595 0xc4c48a9111e9)) (q (w 0xef41658d0a877b 0x9c14c826d06f2 0x18c17b83210052 0x13c0e881d319f2) (w 0x16f42e08981008e 0x113c3b441d1872e 0xb2e2c586e283a7 0x211c42a8d811099)))) (q (q (q (w 0x20bc2e580ea85ef 0x225c33a82cb0b42 0x20640a5881a8643 0xaac67582f70642) (w 0x1aac43e829904da 0x1b9c1868027034e 0x2d2c122826b0156 0x33e4225824103da)) (q (w 0xc02781c30486 0x170402383970b7a 0x76c5bb85e68297 0x45c2cf83e5062e) (w 0x1d9c2c4858d1b62 0x23bc03384c9057e 0x12c43fa88131036 0x18c00887011032))) (q (q (w 0x1eec0ff86e70d46 0x13c0a586e303c6 0xe5c2de80470b82 0xafc26a8c0083b7) (w 0x16f4570816f11de 0xdcc42f889e862f 0x17a42f383910a6a 0x239443243218006)) (q (w 0xc5c19082bf05b2 0x2ac35585f10c9e 0x1c2a190c397009e 0x1dc21dec70907a2) (w 0xf463b7876907a2 0xf4455580670779 0xe941d586a6877b 0x23bc1b181eb06a6))))))) (q (q (q (q (q (q (w 0x36c408b816f01fe 0x167c19083bd15c2 0x271c03181db0596 0x78c3dd88970cfe) (w 0x1704027814b0dc6 0x76e1cb85bd008e 0x22044ef85390c75 0x215418b859f144e)) (q (w 0x36c408b875514e6 0x295c40f884d19e6 0x76c3d187ff108e 0x17c432780630f76) (w 0x78c0ff80ab0d56 0x13c2e0814b0dc6 0x76e02383970b7a 0x6cc15a81d712d9))) (q (q (w 0x9c5a542cb8532 0x34bc14c43178006 0xc0ed826d062e 0x227c35641db808e) (w 0x5bc2978ae10a6a 0x25b41d587f303ae 0x6cc0e081c9057e 0x16f44c082990596)) (q (w 0x2ac35589c700c6 0x33ea0e4c397009e 0x36c40b784e511b6 0xab43f9852f1736) (w 0xe5c02782bf1522 0x2c6a165c9c70006 0x14cc15c835301fe 0xea401181d4862f)))) (q (q (q (w 0x19c11741d58822 0x7542958bdd044a 0x1b8c0f18d0b19e6 0x33ca0eac397009e) (w 0x14d46858d27062e 0x18c0e881d50a5e 0x225c33f8267138e 0x9b402780ab0d56)) (q (w 0x76c165829304ea 0x16f42e089810296 0x21420eac047072e 0x2072112c847144e) (w 0x89418b8819144e 0xac429785351a4e 0x260416581d51b62 0x225c33f89c700c6))) (q (q (w 0x17040a580ab0d56 0x11c1cb85bd009e 0x218c3b741d583b6 0xe9c1d58ce7143a) (w 0x72406e80d5004e 0x2ac35581db03aa 0x1704027814b00c6 0x7264ac814b872e)) (q (w 0x342a0eac3c10295 0x13c37181e304be 0xa6413683790b7a 0x98c1b981cd127a) (w 0x15fc2bc8223070e 0x18c0e481d5074a 0x11c0018397009e 0x107a0e4c14b03a2))))) (q (q (q (q (w 0x33e44d985c10782 0x8a20e6c14b0392 0x7341e082890432 0x90412189b30b82) (w 0x72467c80470386 0x7261e1814b8296 0xc4c1bf85a30cc9 0x92c3538a2710de)) (q (w 0x1c84399873101d6 0x19d403c87270e4a 0x2ac36286ab1662 0x52c37181e303fe) (w 0xe5c02780470e5a 0x289c1bf8664839b 0x1114221824b0d4e 0x13c39287210e62))) (q (q (w 0x1aac03c872d039a 0x1b8c0f181ff0156 0x52c0238397009e 0x16f41cb804f00c6) (w 0x14ac1308ac8839b 0xdcc57a804b1786 0x35bc0118387030e 0x26cc1d382a113b6)) (q (w 0x11c00188f91b5e 0x26040e481cd0296 0x243402f40238b7a 0xf140c488f9192e) (w 0x52c011802d0006 0x6940d482648097 0xf0c0c4808b178e 0x52c011802d0096)))) (q (q (q (w 0xc1467440238b82 0x314c1e18229070a 0x224c2e082430006 0x11c0a580230386) (w 0x30ec48682288097 0x12c01683c30312 0x8c0e182431126 0x36c2011c14b008e)) (q (w 0xa0a023cae11b5a 0x2e2a025c2990b7a 0xc3cc408b8006 0x6965e388e48297) (w 0x28ca0e4c0b51082 0x736261815f0726 0x2120e8c6b719b1 0x56423141cd839a))) (q (q (w 0x141c18a807a83ab 0xd5c3a885b90e9e 0x153c373867903aa 0x210405a8c8319fe) (w 0x1d4c23c873711ca 0x57c26187450756 0x210405a816f1a4a 0x1ee48483b511ca)) (q (w 0x1cdc311874d0349 0x37460d41a58e8a 0x76e0d389d883ab 0x1b4c0f1c5cd0421) (w 0x1ce43a580ab0d56 0x1d1a108c5a10e86 0x6c449683db0b7e 0x15043de86010d1a)))))) (q (q (q (q (q (w 0x1d0c39c874b02a6 0x22042e785a11332 0x158c2da8caf0b42 0xbb42b742198b42) (w 0x6c2112c50b0676 0x1d142fd861f0d5e 0x27f40e888e30dde 0x1ce43a5874d0986)) (q (w 0x24ac661873c845f 0x62439b86ef00ce 0x24b4263822f02fe 0x8441ff84010e26) (w 0x1aac29a8541044a 0x1104055869102a6 0x17444cc87510432 0x17043a742118b42))) (q (q (w 0x1fcc2ea873f0c36 0x5bc0c486ef04a2 0x1bba10cc0ab0d56 0x1d340af84c11346) (w 0x2ac35584790baa 0x11ec3de42258432 0x11342e78afb0e92 0x1d4425f84411466)) (q (w 0x1d341128bf50bb2 0x11e42c187430e72 0x86405586d30d8a 0x84638985a10422) (w 0x12fa10ccd830a5d 0x2c6a112c4c11a72 0x1c2a117c357020e 0x16941e5425f84a2)))) (q (q (q (w 0xd5c2fe89a70d16 0x37c436426386b2 0x99e67f85c104cb 0x4543c180dd1a91) (w 0x44e67f811305c2 0x2d1a141c17b18fd 0x2d2467f88a30226 0x5b467f411399fe)) (q (w 0xa861ca8cfe8513 0x4a43688a970579 0xa8467f80dd03ee 0x1a1a150c1130ba2) (w 0x49446285bd159a 0x33fc2e1828901fe 0xa62165c2cf0542 0xac412143138386))) (q (q (w 0xa8416581c30626 0xb2e1508cff02da 0x10bc2c680450001 0x1a8c33886bb1962) (w 0x1324232867d0cf6 0x1d543a883df06ae 0x1a6c00885bd16ca 0x1d1c18a828901fe)) (q (w 0xb2c3a787390e86 0xb842e182a1121e 0x44c1338cff009e 0x1c7a000ccff01be) (w 0x99e1708cff02fe 0x16f445142898002 0x4170871e8543 0x244c566810c8597))))) (q (q (q (q (w 0x59417087ef19fe 0xa2416580d10542 0x445187411256 0x174467f82e10226) (w 0x1eac5428cfe8003 0x33fc0bf800105c6 0x600082e30e36 0x63c0c98cb10f35)) (q (w 0x5962df810c8227 0xd420980571895 0x127c2608abb184a 0x15e0c38a10806b) (w 0x1f640b680d10e65 0x11a4343428999fe 0xb8c09487c10fb2 0x1fbc05482b119fe))) (q (q (w 0x1a1a150c28905c2 0x4943e087d91952 0x1fbc67f82e30252 0xa26150828905c2) (w 0x35e2150c3a70cad 0x343a165cc4f13da 0xbb415143139206 0xc5e50184c08547)) (q (w 0x214438783d30cd1 0x20f4122824b0492 0x33ca190c7330f82 0x1f0441e8c831376) (w 0x2f1c407433b8e66 0x364c3ba8cf300ea 0xb3c3f78755030a 0x1fcc19d88551266)))) (q (q (q (w 0x1f0441e87d90642 0xa2405586470e66 0x24c232432194ae 0x225c33f810b123e) (w 0x155c5128a948677 0xde627e898086c7 0x15121c2c5c10fb1 0x2a9c577437f86fe)) (q (w 0xc840fb80090eba 0x2e14051875c8727 0xef61908c150d0e 0xde444943938726) (w 0xc841de8393130a 0x295c144891e86f3 0x4a43ba80ff017e 0xef649d83208727))) (q (q (w 0x1fca1e5c2910fb1 0x90c1e582b3057e 0x7dc14483bd048a 0xace52b83930642) (w 0x2d3a067c0cf0e65 0xe4e15986870146 0x14dc29e82530fe5 0x18cc3aa82d910aa)) (q (w 0x58403989f50206 0x8b43ff87a300d2 0x225c30282bf0642 0x33c3ba42538512) (w 0x2a3c41689f104a6 0x2fc52b8289101e 0xe4c0eb8379109a 0x1a1c051832118ae)))))))) (q (q (q (q (q (q (w 0x11744e542538566 0x91436a88510a6e 0x215450a87f3039e 0x40c3aa82d905a2) (w 0x2ac3698321057e 0xef614486e70d46 0x272c1a18aa110a1 0x235c4f68855074e)) (q (w 0x11cc5118479091a 0x1dd40b083bd105a 0x2ac30286d3019e 0x295c144883d112e) (w 0x29c1bc884d017e 0xafc1c981ed03ae 0xacc34380a318ae 0x33a051c32104a6))) (q (q (w 0xa543ec40cf8006 0x9143f982bf056e 0x247c07f8321184e 0x28c0678775017e) (w 0x9a2051ca570512 0x298c11f40cf848a 0x1dd408082c90642 0x5863f788550eaa)) (q (w 0x21540b0816f019d 0x5fc39940cf8fde 0x263a067c0cf02c3 0xa2423e42539a7e) (w 0xace36c88ec852b 0x24021bcc6f5103d 0x328c2b74393958a 0x7b40328b96877b)))) (q (q (q (w 0xf4612e8d1a8797 0x5761f080c102b9 0xf8e1d480511695 0xcbc2fa805118a5) (w 0x15fc02c82408803 0xc7e18f8b7480b3 0x15e067805704d1 0x20f446e8a49141d)) (q (w 0xe14651822a819f 0xa5450b422b8756 0x127c4bb44138bba 0x33f402b87ee889f) (w 0x260452b832110aa 0x30ba02bc851070a 0x22dc57883430542 0x105c07b42a18602))) (q (q (w 0x152415089da81ef 0x15e458389da8543 0x1cca22ec3850782 0x11f641e84699466) (w 0x8a450a893f1261 0xd0c5f6825b052a 0x125c2f1849f074e 0x11f425d89c311ba)) (q (w 0x191c22e85530aaa 0xf0444582a10156 0xe1452b8289107a 0x2e22114c7d90642) (w 0x1c3c61d823f0a56 0x126c1be824504a2 0x214405586ab0642 0xa241c288470452))))) (q (q (q (q (w 0x2c3423e445d8a6a 0x21d422ec45d0976 0x12f625d847d060a 0x41c2af808f0549) (w 0x295c41d87ef1262 0x1d5414485f10c0e 0x131e2008242811f 0x100426380830d85)) (q (w 0x330c01183a5074e 0x123441685c3011e 0x117425e8479093e 0x1f641c283211302) (w 0x1c3c12883bc8803 0x1aac20083ab0786 0xa2411488510156 0x26ec3994229870a))) (q (q (w 0x8a440780690eea 0x10061e9870f0fb2 0x1aac3498bd50779 0x100442880ab0dca) (w 0xa241d58967062a 0xe144238229101e 0x128c6418732877b 0xe14423883d0a0e)) (q (w 0x10062b18229101e 0x117614480ab0d56 0x128e17f855313b5 0x12a451a80ff1935) (w 0x203c4c08611109a 0x11e433f83850452 0x1234416849f0eaa 0x100442840a38146)))) (q (q (q (w 0x1234416808f0146 0xef425d8479093e 0xa2405586ab112e 0xef4251847c8147) (w 0x117442880a3070a 0x1c3c0af87328147 0x28c41e82f704a2 0xe1442880ab0d56)) (q (w 0x15e05180570512 0x1d54167868f0621 0x276c22681850a6a 0x1b4c23e82ff0e66) (w 0x15c0518855070a 0x15e14480ab0982 0x1fcc23e82ff019d 0x27a41228a570512))) (q (q (w 0x330c426422980ae 0x33c41689cb011e 0x127424583910da6 0x214423e80ab05fe) (w 0xa2402b84790452 0x21541c289810642 0x33f43f740578146 0x8ac128884d04d2)) (q (w 0x2ac1e486ab0e1e 0xc84144885108fa 0x21541c2898114ae 0x11a2047c0570146) (w 0x20f402b808f078e 0x1a40b0877480af 0xf4c38783c1101e 0x170c1bc884c811f)))))) (q (q (q (q (q (w 0x177441685351986 0x12fc23c8351019e 0x2604423883d011e 0x15c0518855070a) (w 0x198c05586d30642 0xeac14487d9112e 0x23e1e0880f079a 0xa5412689d10545)) (q (w 0x23c3f782c504d2 0xf041e9880f0e1e 0x28c42a8a571076 0x17c430380ab0c8e) (w 0x295c209408f8512 0x1b4c32380a310aa 0x12ec23c82890156 0x1cca047c057011e))) (q (q (w 0x23c16787551452 0x23e0518855107a 0x9a43f78cfd05ed 0x21544c08a570642) (w 0x214405586ab0146 0x33e1448385011e 0x11e40c383a30ea9 0x223c1d584bb0986)) (q (w 0xc8467e884d1946 0x15c05188551302 0xa241c280ab0da6 0x214406782510e1e) (w 0x1ee41514057811e 0x91412780570fde 0x181c190883b019e 0xa2404788510be2)))) (q (q (q (w 0x84c2b38a9280af 0x1b9c43e8c6912da 0x23e264852906f6 0x2fd2051c2c90d21) (w 0x92437640cf8b42 0x8a620e8c3c82c3 0x184a115c3c1137d 0x321442042899956)) (q (w 0xbc42b7429582de 0xbde12886ec8547 0x363a188c4c90d09 0x1152190cb1f030e) (w 0xde62a48af11412 0x1c742de85c10ab5 0x8a422082e10e4a 0x341446e84071732))) (q (q (w 0x1c8c114872b08aa 0x119458d8b3c870b 0x181c33f82a50412 0x225c161855f0fe6) (w 0xc8438981070be2 0x1c94170872902de 0xc8639383570452 0x41c19fc33f0951)) (q (w 0x130423c849f0e26 0x1cbc17087270642 0x12345b888a68643 0xe1417f83010642) (w 0x1cc4391822906f2 0xde62dc80568643 0xe1621783df0e4d 0x2a6054859316f5))))) (q (q (q (q (w 0xe8e3f08ab9123d 0x222c464848d175d 0x10062468472877b 0x146418083431b49) (w 0x11762c185c48827 0x1792234c22d15c9 0x174c496447d8b1e 0x1b9c3518523136a)) (q (w 0xa22245c3570002 0x18a418c8625067a 0xd5c29481e71792 0x1fca0f3c6e50d26) (w 0xc663f688990ef6 0x239405a816f1aed 0x5c403d433d9082 0x21040e885bb0962))) (q (q (w 0x1ee0b788e5016a 0x74628583af0545 0x2ac35586d30b4e 0x320c3bb8389059e) (w 0x1d8c3ac87730eca 0x349403d87370ed6 0x239405a816f19fe 0x16c0af407b9082)) (q (w 0x114c47280b50713 0x74225ec84100f6 0x34420e8c0ab0d56 0x11ec17884c79246) (w 0x1b4c0e882ef0b4e 0x1d2c0d280ab0d56 0x5c43bd87390e86 0x309442b8089076a)))) (q (q (q (w 0x1ec22884bd1906 0x239405a816f19fe 0x2c0c263407b9082 0x313c1c440898cb6) (w 0x239405a816f034b 0x12f603d88410713 0x2f1c12e864d00c5 0x242451983910afa)) (q (w 0x33fc25e817102be 0x1ec1e98841016a 0x5cc384407b91ca 0x12f657e875e816b) (w 0x1c52263c2130a85 0x24b226ac6ed02e6 0xa9226cc3df0b42 0x572277c111058a))) (q (w 0x29c43f4415d8216 0xfc402b45158fda 0x14662de805687e3 0x15a13cc27900ad) (w 0x167402b451f8b5a 0xa43 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(3,1026919682631073927),(5,1026919682631073959),(6,1026919682631073939),(7,657604719695413264),(17,963884132261617799),(23,6752269527285920596103),(24,7969898747490334834823),(25,6899870500373311791134),(26,626470204061682447425381572753),(28,409860003831472150),(30,53198934889711963091337350),(35,65893320182038862756921479),(37,6863013053118949802130),(39,639039),(42,1085489019654225950),(43,1982578),(44,8892267506062165672111),(45,121509457936414),(47,62871669612204502599942280),(49,11677450286),(50,139100771770541),(59,193138595101796551330933850118),(61,133601267253281),(65,128657693171867),(67,111834936455214295537082418),(68,517290344743213575726065163039865290850338),(69,1053944579668435079),(71,20605366681673887102303882829082443810),(77,65289816489413132611166344),(79,269901155141203033518137425948),(81,4612203982966231621661),(82,103366643605651),(84,134702389682331),(85,3383358),(88,8154433775207860871304),(89,72846267124964893895811206),(90,1035907085977788447),(92,7969952806079227412616),(93,465519862336850895076083253388),(94,1657386792192180272),(99,1765458334472880134),(101,824242854582894622),(102,68916704763853643288092819),(103,4612203994514123636796),(105,534855084482648927517646463110),(107,85771570913311),(109,465521976333532556917394300990),(111,12215247007),(115,963870386419859607),(117,12618090910408166268998),(119,8929210537655454359691),(123,8154433775207860871318),(130,3911160128880882573322),(132,117570471193471488694116358),(134,14362820694),(135,309519770386672096487546535967),(137,1630431714076123171),(155,12765561280206010277919),(158,9335079442422288343193),(159,1139544310683238557),(160,990912328974688403),(164,121508719665298),(165,1035930730847658123),(167,108203104115611853010952271),(168,76473487400253688703828142),(169,563013182588420158),(174,104584701379487241093767187),(175,125359090770065),(176,83572547788847),(178,15503671382),(179,12215132319),(188,824246153520504977),(193,125354862911633),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,222108060057634),(207,92918531571846),(208,95117554827398),(209,99515601338502),(210,72846193067741831398301726),(216,194620672491619),(218,1139531664017686696),(219,161631296610310),(220,6125540270296251788437642251943970),(222,508940846780121105),(228,113810057953313),(229,4612203982417817985053),(230,8412652134305247666312),(231,15637799081),(232,508950193501618209),(233,981871589849776161),(234,6863013039924072079495),(236,76473598085217881895428256),(237,131953543487632),(239,3800425643785434152982),(241,517290344743221007295900143432810837327906),(243,655985174376424807583278212126523752513143075622105530378),(244,10994736874783114616842),(245,1135033560404377661),(247,96768768712843),(248,129204361732241),(249,8892389116999087366359),(255,1666464917665529957),(256,73148646149317538956542123),(257,1053937981860438154),(258,563012079787966481),(259,916151799441246122774821748752),(262,8634112156672665083962),(264,5755947164180303822876),(268,9298240006267967348906),(269,1139539363417907338),(270,1053968768856645731),(272,8670996655769617293516),(274,1026941675212374169),(276,1761432),(277,8892393622247847968977),(279,856689267750810177992959418397),(283,1360149213027319846),(286,129207046324394),(297,626471413245788026278073835696),(303,1053921485226065969),(305,93546610469670235823222379140397957382067596961136646),(306,12215115839),(307,12483567679),(308,68723436552224),(312,168229171781650),(313,513465336524537874),(316,102816485367922),(319,9003105586046356021395),(320,1089971177462849682),(321,100615985537171),(324,3948013103325702045758),(326,139104597401805),(330,1139529463584981025),(336,626470808782878220063602245793),(337,1657386792259289121),(338,1414163272303001626),(339,17780452848009836216964170560007520274),(340,544759813427198308464242081834),(345,9335137998015148032176),(357,1085492869220008089),(370,68722698215453),(371,777497073694674804765800914970),(372,10551803340134145040406),(373,8043618172539943247899),(378,139103053611036),(379,83572548313137),(382,14794739153262386675778),(391,927827290380279867),(392,896306371617738378730550288463),(393,71032804635591001771557038),(395,132505111232672),(396,72542412077327680983777328),(399,1085494517682487497),(400,76472564914415267637755963),(401,8560329705973458714759),(402,32989308600346),(408,85772108693537),(411,113652235435006656753975369),(413,3357640721874572009491),(414,120407127719969),(415,3948017612972643303450),(416,8006792242784579420295),(418,1026935077672837277),(421,9335142501614775640217),(424,1085492869354709201),(429,626470506330030860124707995828),(430,12175256455500821782538),(433,76473487400253687495770256),(444,1892466),(446,1657386792527913008),(447,37480722275698114616983586),(450,103371201042077302919839766),(452,8892042298041303310366),(453,132506587996365),(457,1139543212715114672),(458,100615985488010),(460,481918149437284378),(461,1504246261309063238),(462,76473524262212790038233295),(464,8080646797816732704966),(465,460560848034067975046206578710),(474,981871590655082529),(475,11585037196439035527179),(476,1026937277300465809),(478,1139543212178497696),(479,3547423),(485,1139543759182487725),(487,100066162507809),(488,132506990272657),(497,1053962173465280683),(499,12765664863547799822362),(504,120410953375858),(509,1135037413930541228),(512,139102919475354),(520,1058470170803470504),(521,8892380108700320915624),(522,7261682063566961941832633420562511),(525,8929210537655118545042),(527,76171219020333936612597960),(529,12215115930),(530,131952805019697),(532,1540279456911474758),(533,1540279456911474710),(534,1540279456911376406),(535,1540278906820018198),(536,9335147004664647131343),(547,9335110968170442858711),(548,114363102093451),(549,1080966727188471920),(551,139101711081625),(556,120410483171473),(558,126458199982195),(559,1558296054712647754),(560,6937183316949163745128716521685014),(561,1558296054712582170),(562,1558295504352788506),(564,8670987639222432776239),(571,581900130816564151434351984796),(574,9335147005764628611242),(579,247616118703174372530829410332),(581,37783175096033157212422223),(584,1139531116543705242),(585,1139543762806726861),(586,9298140900131283918875),(588,981886985562218523),(592,936862532618076299),(593,1139543212312625357),(595,7018560508610361091499881717309471),(596,12765628834750780792858),(597,1876150),(598,3383355),(599,8855491084563197567006),(600,14362001441),(602,111230030909170938604486760),(604,8412701705241391390923),(606,113261912768656),(611,4132561623149539893282),(613,194621209395299),(614,16242262243),(615,1094504467595583690),(616,15705358563),(617,1859799),(618,86871620321313),(620,4612203986266712891454),(628,132505044082827),(631,11585118278274758623263),(632,1612350795918393382),(633,13208332681419566997542),(639,124807925784691),(646,113652309221987349571502152),(648,9298244509318174343337),(650,108207716328594867174817850),(651,1058470167984726155),(652,1499250),(653,131957033337000),(655,134704470073458),(656,1099002567986659442),(660,481939041164967978),(664,1085496717511073962),(673,4132561623149539852322),(675,492749472607348386295151917373951203164194),(677,9335146978822566682758),(679,3408030),(680,73148867591322213893497014),(684,73148682898672905106964619),(686,1080994218401956012),(687,50031738830877),(688,623994324019996184319509495980),(692,1026942225773437073),(696,1058470170803527819),(697,1085497817961980074),(706,940939013525403965817992208413),(715,73450582456313818746601626),(724,113652751979875015265550420),(725,1139544312495554773),(728,138554908754137),(729,11806997171144266997792),(731,130307833176253),(747,623994324019698914304952778890),(749,114857251112391684953653308),(752,132506453704913),(759,76473192009125538680750227),(760,3539006),(761,14351864145614343323654),(762,1035945575932575878),(763,14499438098204019736582),(764,15235178663),(765,213311967035426),(766,14942159955973048975366),(767,15089733908562725388294),(768,224856839127074),(770,3514655),(771,3547451),(772,9298001285247925452954),(773,1135039612953878729),(774,30225580658765484414656530),(776,76473450479738995382894798),(778,102815075917963),(779,596757829582484924594896044208),(780,216060746104866),(781,1657386792527913021),(782,220458792615970),(783,3187043),(784,3186983),(785,85772107784223),(790,3481903),(791,3547439),(794,3186995),(796,9298240006262598221958),(797,14942313108601580388418),(798,3416379),(799,1053941280395296874),(800,27808651491857247890653213),(801,1711436585595797564),(802,80273610948675),(805,8892357580804968546473),(807,3547457),(808,3285347),(809,2028448957264014187361744988487686),(810,3285353),(812,14942313105852063088706),(813,15052993570294320398402),(816,3481935),(817,3514703),(818,247613398288011824690650169360),(821,711649014735487006),(822,34760011924706101771714630),(823,103371201177185291808202822),(824,3449175),(825,563012079788089376),(826,3514711),(827,13577366650333038239821),(828,3416411),(831,3514715),(832,1139543212648317130),(833,1035908187906162790),(836,1080944184179867760),(839,1090001416650145997),(840,563013181514432572),(841,3449191),(842,100065893163037),(843,284758551638698843234070356047),(845,842260551895662620),(846,842273747041992855),(847,3416427),(848,120410617364555),(849,3481963),(850,132506990485703),(851,508963388110913584),(852,1053922586415644778),(854,1080950781652107297),(855,1657386792192172049),(856,139104597278781),(857,960738188240652334562134982673),(859,13490135185),(860,111229809129352856005836879),(861,3449203),(862,13577884602223337005073),(863,35063091961364546388115530),(867,13577884615422711562344),(869,127008023109834),(870,927828394321231905),(871,13577745003283970138215),(872,6936818045462168944774),(874,132506722099376),(875,16174932128),(876,1139543212648112304),(877,136128068501605072126751667825461470355474),(878,4161151015),(879,981863889644036125),(880,2332724719933924086383570313297926),(881,3407934),(882,3440702),(883,3473470),(884,819742553893200006),(885,132501688418320),(891,125359158403281),(908,83572682735750),(925,120960775872665),(941,94906506713487256108621874),(942,1058448728716075162),(956,1657386792259280913),(957,1080950782457413665),(959,100065357152390),(961,837749804301860922),(962,34760417753075723381891134),(964,927821796849270862),(966,963869287847886934),(968,981883686357368922),(970,8855419042361449373723),(974,4612208498113818460222),(976,1026919683100868776),(978,138550679412765),(980,1135006073687965820),(982,13893214406),(983,1085492869287542944),(984,1053957225595887754),(985,1932092074401251350),(986,1657386792527716369),(987,1085453831523016735),(988,11812593707),(991,118761148588177),(993,7896138809287613046923),(1017,34088887386144),(1056,86871888822305),(1067,1134992876326101023),(1068,196819561537603),(1069,196819561537571),(1070,8929215044004330766538),(1072,13893189833),(1075,708167595791297905581151739926),(1076,599233709255209296722970951818),(1077,3449209),(1079,1693417239149863000),(1080,8486484160886587252763),(1081,73450656103665879947215002),(1082,1139543762471190740),(1083,8043708259925788049435),(1084,4612208498113751007291),(1085,8854941604723439501356),(1086,3481959),(1087,4243233078742872473638),(1088,522479686094880830),(1089,3039294),(1090,534850549461060152197859377286),(1091,1026940026280878283),(1092,1139543212312363181),(1093,139104395845792),(1094,113261912768559),(1096,4243233078743140909098),(1097,129205167055014),(1098,1085494515534741673),(1099,3506238),(1100,1080949679992578107),(1102,10738720915),(1103,1657386792527724591),(1104,87971601784967),(1106,120410416398475),(1107,599233709292125307270466224332),(1108,1094477525801844870),(1109,13893157009),(1110,10671538321),(1111,118209782210714),(1112,132503701938349),(1113,104576695600647841765384221),(1114,6899875013319594303622),(1115,1139543212648366288),(1116,73450877460084016599351430),(1117,2028466291749516060052333485178886),(1118,114362699481241),(1119,132505648357536),(1120,1139513522008596634),(1121,14429708441),(1122,963850593868234838),(1123,100617059377297),(1124,1139543212178473120),(1125,132502896582791),(1126,1026919682832433320),(1127,1022419930287661190),(1128,1058470171138973835),(1129,842269349062525062),(1130,1134987379708313724),(1131,1026942225773895887),(1132,76472675635408810423017624),(1133,1139536063943147673),(1134,139103523545288),(1135,87421711753363),(1136,1139536064547119249),(1137,125358554357967),(1138,86871888756769),(1139,8892258482369363951663),(1140,414381199000584218),(1141,8634058098081557733406),(1143,62126433886240),(1145,16980418780),(1146,1139543212648104124),(1147,810743601982406719),(1148,16174932170),(1149,1139536064883155144),(1150,3416445),(1151,819743103380324430),(1152,139104060244156),(1153,8670996659618042208395),(1154,720663362091032723),(1155,102815008759955),(1157,842260551895662682),(1159,102815008735371),(1160,117111881179281),(1161,118209782218911),(1162,562984041503260701),(1163,127005875363889),(1164,995410428828811376),(1165,98967590600856),(1166,118211460325577),(1167,279240771163602966),(1168,1504253408134668358),(1170,68723436568618),(1171,1135037413930401981),(1173,138550948626493),(1174,522480785270915134),(1175,1035930179346415677),(1178,8486430102296889712670),(1179,8633787858466026315806),(1180,73148646198826344638726174),(1181,102816149790859),(1184,8892357585203552157872),(1185,3481969),(1186,1139539913509396685),(1187,32438814507037),(1188,32989308665882),(1189,127007553347719),(1190,596758434119240261596547211430),(1191,118211460325511),(1192,1026919682631098536),(1193,7626495531045867648397989466619938),(1194,10671571097),(1195,4612194984014522073136),(1198,8633918497494601515146),(1199,120407261962379),(1200,32342566113845914806902846),(1201,1134993975368638494),(1202,564566551271195428713596698780),(1204,1761394),(1205,100616455241779),(1208,114363102060679),(1209,1666400589322010674),(1210,1053944579131490442),(1212,986406529787338887),(1213,1085492868750647503),(1214,10671570967),(1215,100615985512595),(1216,16242229475),(1217,1053958323832209555),(1218,129207784136843),(1219,129207314800838),(1220,1139543212648317098),(1221,522480784197009458),(1222,129205167063215),(1224,116009148301459),(1225,1859767),(1226,9335079442422691348680),(1227,134706416525492),(1229,9335079442423026933899),(1231,76171219020333934464827560),(1232,12685009069),(1234,11745444009),(1235,2028466290842674116885172300431366),(1236,96218408771723),(1237,1053944579131490459),(1238,80273610948654),(1239,120959769239709),(1240,1103514963975757970),(1241,132505044328583),(1242,3948017612972844769342),(1243,10738180177),(1244,846820508149126327687409426454),(1245,12282224793),(1246,1135020363647705166),(1247,8707921672962785812686),(1248,132505916866767),(1249,1139543211574493391),(1250,1058466323049865370),(1252,131951059410991),(1254,15503843529),(1255,76473450448206100000374941),(1257,68916926097736737762754708),(1258,96768768565387),(1259,120407194779795),(1261,1085497268005109960),(1262,9298194903193631940710),(1264,125358889951436),(1265,851282596235452572),(1267,139102180843673),(1269,1747451634289860642),(1270,125359158419656),(1271,129204361674891),(1272,3984978655114472964138),(1273,119310971953353),(1275,9298244509318241714383),(1276,95662813724703),(1277,12618036865013211848726),(1278,9298140916629864972444),(1279,117661502800024),(1280,95661672620049),(1282,1094477526070542490),(1283,14765596832),(1285,990912329109119178),(1286,8670902060383414247575),(1289,68916852234211894783967389),(1292,963857191877664907),(1293,10671571089),(1294,83572547772447),(1295,139104597270716),(1296,100065222189087),(1299,1657386792527913007),(1300,132506453254297),(1302,8634067138824709456076),(1303,8633923006042299809964),(1305,125358889861273),(1306,104576031414278396255133725),(1307,9298244509318241820880),(1308,1139540460647653546),(1310,87421443293329),(1315,8892357563211104788655),(1316,125359158263965),(1317,9335151511563212128460),(1319,309519165665512367493443182626),(1320,130305953980587),(1322,846779546028318867),(1324,10738720791),(1325,10671570977),(1326,8929070911221921120426),(1327,16174932166),(1328,1657439569421631592),(1330,10671562887),(1331,1139535512979595432),(1332,15906570445),(1333,1026939476256555165),(1335,1819509228327788578),(1336,1612350795918622790),(1337,11806479219253095694365),(1338,9335092958170114031823),(1339,129206576603341),(1340,1058471270986408071),(1341,129207314825421),(1342,12765561280205473407007),(1343,102816485294234),(1345,8707921672962785788108),(1346,100616052662425),(1347,100615985356833),(1348,911196410293036462894704099358),(1349,14295892128),(1351,8634062628076712550547),(1353,4575296993366718644258),(1354,1139543762806472877),(1357,120410483581133),(1359,1085468127255675049),(1360,9298244509318241714380),(1361,9335151511563212128465),(1362,12765709898993713274909),(1364,1842040973782655010),(1366,109412145684615),(1367,87971601817739),(1368,104576695564619044209549341),(1369,927827288299634705),(1370,544757696257681158551681302668),(1371,1139543212648267957),(1374,100067639132328),(1375,1139543762471190745),(1376,9298154429076471185580),(1377,981886983818403975),(1378,132506990485680),(1379,8671005645374336917638),(1381,121509793677373),(1384,131953543487662),(1385,6752292044733294305326),(1386,100615985512601),(1387,1139544860908806301),(1389,7505090787060779112545627602010162),(1390,15503573038),(1391,911200040096166688525549699102),(1392,100616052662407),(1395,4243165518152533000218),(1396,213858098929670),(1397,1089975025887764626),(1398,103367400792108542871592982),(1399,8929066404872709161106),(1400,1139543212648243401),(1401,1085497267132694729),(1402,981871590655615111),(1405,1090000317138518221),(1406,113261912653855),(1407,132502896590993),(1408,1040445877025063113),(1410,128108608487631),(1413,1504317188130594886),(1415,9335137998015148269772),(1417,1135039612953682121),(1418,76171219020333935337275560),(1420,127007486197895),(1421,12765664862997775466522),(1422,995415378242396298),(1423,139102180860061),(1425,76473487395749536770457772),(1426,114363102470279),(1427,12618090910408166268950),(1428,1139513522210095258),(1429,1058449279075868826),(1430,70730646913613844503167147),(1432,3506223),(1433,1085495618804785327),(1434,824254399991988270),(1435,981904030141407378),(1436,1035927981598785670),(1437,139102986346675),(1439,109413152407687),(1440,120960977551507),(1441,70730646913613845308473515),(1442,132502896558225),(1443,10671595674),(1444,12550660253),(1445,1053962173465280650),(1446,623969536539152526204673064990),(1448,10671562902),(1449,1035945575932190859),(1450,842273196547989638),(1451,8670987648019868237962),(1452,120960171901073),(1453,1094478076094660755),(1455,87421443301514),(1456,132506654728361),(1459,103366643761299),(1460,16175112399),(1461,1139545411805708496),(1462,9335079442422691332250),(1465,1414190210337841178),(1468,810742502202146832),(1469,1103514961828012178),(1470,8929066404873044705419),(1471,139104463233229),(1472,927840490828922958),(1473,139102717714577),(1474,98416425255046),(1475,70730646787499311108415622),(1476,1080994218401956011),(1478,96217066455174),(1479,70730646931628243616350342),(1480,1026941125456904346),(1481,139102717730973),(1483,9335142475223409205418),(1487,120410684514451),(1488,76473450448209949297893580),(1489,579422739617679909790434885779),(1490,963870386017198219),(1492,1026939476189118621),(1493,508963937866727472),(1496,1058472370632253579),(1497,1049465171377447046),(1498,1035947225669755014),(1499,986391135013560455),(1500,6899906538517589876886),(1502,129207784546474),(1503,1080977169931173935),(1504,113260302041135),(1505,1085496717980688557),(1506,8855274911783164182555),(1507,125358218354833),(1508,163425616307353245215308726278),(1510,8412539555311223431340),(1512,986376289995923603),(1513,851283145722814619),(1516,12215107647),(1518,1139543762470928564),(1519,9298244509318241452204),(1520,102816082665626),(1522,6641602578040927420495),(1523,995415378779332754),(1524,837765749569536138),(1525,1139543212312354989),(1526,1085495068847669424),(1527,87421711687819),(1528,8855491110951476633678),(1529,8634062630277010899082),(1532,1080977167783026705),(1533,103371644007166285533864018),(1536,9335151511563211866284),(1537,1139513522210095274),(1538,886437612163975312065207517214),(1539,96768768680071),(1540,127005338452103),(1542,12215124031),(1543,71032730812578761746538634),(1544,91819959640199),(1545,1058470170803527855),(1546,1058448728514551943),(1547,1135028616763613340),(1548,1135026966354985116),(1550,927827290380050463),(1551,810742502202245148),(1553,788223404620783751),(1554,125358554357905),(1555,96768768532615),(1556,1080962878159519856),(1557,8892141388778314014750),(1559,1085492869287575764),(1560,1139536063943139481),(1561,824252750724546698),(1562,990912328639144093),(1563,13355929156955920621615),(1565,13893189777),(1567,131957033410728),(1568,11584825526706189361181),(1569,1089987120515678387),(1570,9298212975317508284491),(1571,86865445519392),(1574,9298244509318241558704),(1575,132504641339545),(1576,132505178193967),(1577,1053962173465305226),(1578,6899906538517657018518),(1580,5829873738865894187050),(1581,1026941122302419098),(1582,1026938926500774048),(1584,9335156008563756302517),(1585,1026942225773961431),(1586,87421443252359),(1587,1080950781651591198),(1588,13208386729564038815782),(1589,1058471271456170138),(1590,1914089222441812010),(1591,130305752514731),(1592,8486484121854260568154),(1593,12618036865563303231567),(1594,1080977170870698031),(1595,76170739332917778520965265),(1596,9298194954321929101383),(1597,72846488521905530851418279),(1598,8892393618396671246511),(1599,824246703410618515),(1600,70730646931632093517660294),(1601,139103522988177),(1602,139102717739165),(1603,1135033558256984169),(1605,139102717714585),(1606,824246703410593945),(1607,215507366371334),(1608,1657454962584379453),(1609,114363102445643),(1610,824254949747777674),(1612,120960239345863),(1614,14020088509200706527261),(1619,9335137998015013806255),(1620,824256600089026695),(1622,1135024761694216278),(1624,13355924648408021327914),(1625,1035945026109628550),(1626,8043492070650799120522),(1627,4612208486017445126173),(1628,102816619421843),(1630,139104060399804),(1631,7018312956572696246439134701535258),(1632,9298248983227028275317),(1633,1062978719843836079),(1634,124806650757288),(1635,8412557571359201657000),(1636,1103514962096447634),(1637,1135040163111411824),(1639,856725237389638863760793460762),(1640,1053944579600277547),(1641,65893947393870761792094364),(1642,8855473096552094556231),(1643,61057653792573688533360749),(1645,13577884628616850800688),(1646,3689556004516642701318),(1647,8855220860884745682976),(1648,711654509138894875),(1649,3911160130530284232714),(1651,1080950781652107311),(1655,1035926881885814886),(1658,16308977722),(1659,129205167055017),(1661,9334903784441547784225),(1662,9298240006267967332527),(1663,1294399),(1664,8892357585203753509068),(1665,1026941124114383005),(1667,114362699473049),(1670,9298240005716868702286),(1673,1058466873409659027),(1674,132506923524303),(1678,1053969871657287846),(1680,1085496716705767594),(1683,111230030877649032968880176),(1687,8634058125025498710151),(1688,70730646931628243549544618),(1690,14698537165),(1692,1026940026079535257),(1693,8670987639219748421766),(1696,9335142497765880496281),(1697,1026941675816779983),(1700,10671595670),(1701,10671595543),(1702,986388934446801043),(1706,100617260548135),(1709,14942159963120948469778),(1711,1139543212648169648),(1713,132505916399761),(1714,132505916383377),(1717,100615985504289),(1719,963884682889658520),(1720,72543445311192783310225552),(1721,100615985504401),(1725,963884683359420568),(1730,139102919458976),(1731,842273747645841542),(1732,1035941173657387039),(1734,927843787483856927),(1738,12483747926),(1739,626468388938715869480406302854),(1741,8671005662968670707846),(1742,71031291808897980798419078),(1744,9335137990317962666160),(1747,4206308036809350012946),(1748,856725236946700783730016108570),(1749,109412029908202684592807978),(1752,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1332293c8a900ad 0x166402b44cd8b06 0x15162ca80568a5b 0x15a140c5830501) (w 0x160c1fc43ed87da 0xff62c183fc87f3 0x15a1fac3f500ad 0x164402b454d8b36)) (q (w 0x9f613e80568aab 0x26022abc5831361 0x160c4cb455b8b06 0x162e2d580568acb) (w 0x15a2c7c58310e9 0x160c45344cf899e 0x164e2c1885c8b23 0x2afa2cac58315f5))) (q (q (w 0x160c5be45998b06 0x16765ad80568b37 0x2a5213fc27f00ad 0x160c66545a38b06) (w 0x169e2c18cc08b4b 0x2c8a2d5c58317b9 0x33d402b45ad8b06 0x16e62c18d408b6b)) (q (w 0x5422ddc5830bb5 0x160c34741518b06 0x124e2c184928b7b 0x15a077c58301dd) (w 0x160c57545c590e6 0x175645c80568b97 0x15a2edc58316fd 0x160c10045e3940a)))) (q (q (q (w 0x180e2c188688403 0x2dea309c58314b9 0x160c65f46258b06 0x15662c185588c53) (w 0x16c22a8c5830aa1 0xe7402b45b18b06 0x18c62c18ada873b 0x762319c58315dd)) (q (w 0x160c1a541d98b06 0x19362c189388697 0x2e5a2cbc59700ad 0x160c20d46578b06) (w 0x152e2a580568837 0x15a230c58308c1 0x160c1b1413f827e 0x7fe2c181fe86c7))) (q (q (w 0x310a32ec5831991 0x10c402b46698b06 0xf2e2c183ca8863 0x15a150c5830541) (w 0x1ec02b447d88fa 0x1ee2b4815e80af 0x1c722b4c8990fd9 0xae22c1c5c31186)) (q (w 0xcfa2cec59d11a6 0x2ce219fc0010902 0x318233dc00303f6 0x6bc2f585e90aa6) (w 0x1a164f887c88cfb 0x1a1e37384c918d9 0x1a3602788091016 0x1a8c4f88c710a49))))) (q (q (q (q (w 0x1a143ea468f8dce 0x1b0e2838c688d0b 0x1c72364c26519fd 0x282c2c946f5889a) (w 0x1c3e64186f88dfb 0xe1c3da839f0f91 0x16643eb8535071a 0x320c46e86f90bb6)) (q (w 0x1aac3e884531466 0x19d4075830d0156 0x1f343e58441112e 0xe7e38e86c90dea) (w 0x16642de8a330e39 0xe7c24686f50fa2 0x1ebc4a987d6873f 0x190c2ec84790906))) (q (q (w 0x1c74228817f059e 0x1cfc3e887c70efa 0x168405586c50da6 0xe7c3ed86f50f96) (w 0xf1c2c046f58d92 0x9142b385350fae 0x141416782e50bb2 0x1bd43af871d1466)) (q (w 0x1b1436985a10b9e 0x1b241cf87db0156 0xb9622087d10e7e 0x17cc08483b70361) (w 0x150428641098c3e 0x176408486990bf6 0xb340674109858a 0x195430e81b10a1a)))) (q (q (q (w 0x42413886370ca2 0xce44b9892d09d6 0x1f1c3be87cf084e 0x181c37286bb0da6) (w 0x2ac36285cf0be2 0x30406184410b42 0x1f5c43c87c48213 0xf5c5148c350faa)) (q (w 0x1f4433784290b2a 0x1a420d8c7cb17b2 0xf6c32d84871552 0xce40848b270856) (w 0x1f2c52483770362 0x1f3c22684531466 0x4ec3e887c70efa 0x225c33a875f05ca))) (q (q (w 0x168405586c50b9e 0x1762084c44117b2 0x27e2d08643013e 0x2bf2084c1090e39) (w 0x1c740c28c83044a 0x1d7c08487db093e 0x1662084c2e50fa2 0x29245198345071a)) (q (w 0x42417287d108a6 0x117c23d82fc8277 0x24406282630c1e 0x2c9c07589730036) (w 0x1f1c3be87cf07be 0xddc22687cb02aa 0x225c33f86751466 0x8943e486e50d76)))))) (q (q (q (q (q (w 0x142c44084531492 0x4ec3ed85a10b9e 0x5ec60680ab0d8a 0xb9451487d70882) (w 0xfe200dc7d10212 0x464238814d0142 0xe0c1c7801b0f9a 0x28cc2288a49068a)) (q (w 0x5ec3e8844d08a6 0x2ad200dc2e50212 0x2d1a050c30b071e 0x6c38e40c58232) (w 0x1f440ba870e8037 0x127c39f40eb8e3a 0x1f4464140eb81d6 0x4ee5af816a8213))) (q (q (w 0xf3c084c1090e39 0x141c1bc87d28363 0x1f5c12882639756 0x2e4c51483ab0036) (w 0x1f440d8871d0982 0x1be4075816f181a 0x5d439f40eb8212 0x3ae08486f901d6)) (q (w 0x274a0d8c4cf0fa5 0x98a172c305082e 0x8fc57387ab0496 0x1f5c34a804d01fe) (w 0xf4c03f8b5f0f96 0x2a2c17280d30756 0x1adc606840f0812 0x31dc3e6815f08f2)))) (q (q (q (w 0x3ac0b8875f00f6 0x1be401687d102de 0x1fe39f871d02ea 0x1fc4fe80f11479) (w 0x5d437c807b02de 0x5c43af871d0fa2 0x309203fc0eb0e7e 0x1fc0e686f70162)) (q (w 0x5d438e86f902be 0x1fe0b787d10e7e 0x2c603f87d10305 0x5a2069caaf16bd) (w 0x141c0d840f18dd2 0xe344ab8bab0faa 0x114444383ab04a2 0x13043eb801b1466))) (q (q (w 0x1f441e78a290e76 0x3ac3ed816f181a 0x6c605886f900fe 0x341c1a480d301e9) (w 0x1f441e78a4908a6 0x6c4058807f02de 0x3c645080f081a7 0x5bc557816f0275)) (q (w 0x2c605884bd00fe 0x238c0d888bd1491 0x34c05b816f0fa2 0x1fe38e80b100fe) (w 0x2c63e881830e39 0x37c3af40b795fa 0x3c438e40d38f56 0x2ea43e440f182f6))))) (q (q (q (q (w 0x141c35587d10d7a 0x1f5c0788cff0156 0x3d405886f881eb 0x1c7207ac7d30036) (w 0x3d607a813b830a 0x6c63af89c115f9 0x1d7c03488f90f91 0x1f2c48e836c839b)) (q (w 0x117c3e283df1656 0x7343e6835314fa 0x225c033867f0f56 0x50c0a386f90ebe) (w 0x292424e848f096e 0x33fc3e881b108f2 0x3d4058801b01e2 0x50c45f8afc8287))) (q (q (w 0x3c43af80f50162 0x2dc3af40b18036 0x4ec25f40b781e2 0x2dc1dd8a490036) (w 0x273453540f18fa2 0x3c4058801b0fa2 0x114c52440b1816e 0x1c740c282251752)) (q (w 0x2de05b80f18fa2 0xb644f3838d0bd5 0x4ee24d830a81eb 0x17c042804902d1) (w 0x23841a68c2502de 0x237419888410e56 0x127c24b849b0e56 0x2de40ba8c1e8093)))) (q (q (q (w 0x114c01b809a80bf 0x5bc02f81a90276 0x3aa01bc4970092 0x341c1a480fb01a2) (w 0x125c0d7813b08a6 0xde0b78049006e 0x114c68383490135 0xdc0d581ad0276)) (q (w 0x239424b804902de 0xbd40b8805a806f 0x17e01b80490d6e 0x2c6c35483570f11) (w 0x2b742e080de810b 0x3ee3d988968137 0x201c54189611069 0x2094272830709c2))) (q (q (w 0x50e24688f28277 0x1a4424782cf0e99 0xa7c3f3414788f2 0xf7c57380db12e6) (w 0xafc35d8147104a 0x1ea42d386910dca 0x11e40d781ad0352 0x51e28c84aa81b7)) (q (w 0x160c3b640db81b6 0x7362e187d08363 0x78a06dc0db102e 0x23f44a18443088a) (w 0x1e3437186e71102 0x17042e185a719de 0x1e4c26b87d10a32 0x6b40d487a90fee))))))) (q (q (q (q (q (q (w 0xd4c1cd4263835e 0x4ec18a86610b26 0x14642e08cef0dce 0xc240d681a9035e) (w 0x138c2bc83ab01b6 0x20e45b4880709ca 0x36e3e8841d04c6 0x36c40b858317c9)) (q (w 0x15e41e98b69100e 0x6a40d782631072 0x36e27284e3035a 0x2edc2c88ac10da1) (w 0x14642e188f71986 0x1f9c1cb8825025a 0x13c0008cff0fa2 0x6bc3d480db05c2))) (q (q (w 0xc1c0d681a909c2 0x1afa000c4e50612 0x13241ab866d0b8e 0x20d418a869707be) (w 0x170c5418cef0f1a 0x1f441cb85190b82 0x6a427081af009e 0x11e42728307035a)) (q (w 0x40a1882511e6 0x205c51a81b081b7 0x26d437183df0cf2 0x23cc23c830305ea) (w 0x40a180db104a 0x944179413b906a 0xd4c61d8707006e 0x7343c683df08be)))) (q (q (q (w 0x17c4371864f0cf2 0x4ec4038b691072 0x127c0d681a9035e 0x139427385e7057e) (w 0x36c41288f308f2 0x2af209dc0010286 0x5bc024805f191a 0x330c157806311de)) (q (w 0x2da432088390fce 0x14bc541835303ae 0x13840d7813b0822 0xbd418381ad0352) (w 0x179c15f849f0606 0x23cc23c84e509ce 0x36c0008143104a 0x14dc3434001828e))) (q (q (w 0x19c03a83b281b7 0x50e2478c348277 0x24920a3c4410b9d 0x464141a984da) (w 0x6be0658714835b 0x162c3b98c671699 0xeac47183c107fa 0x13c1d483a706ce)) (q (w 0x6c60008771072e 0x3be28c80ef07f9 0x19c4217830d0361 0xe5c0278bb10dca) (w 0x29c05f83d70ece 0x19c421584410f7e 0xe5c02780cb0dca 0x32e05f83d70ece))))) (q (q (q (q (w 0x17040658a19035d 0x53447240cb8876 0xf0c50e414d82de 0x25c44c3808b00c6) (w 0xe5c02780e50046 0x39621d80cb014e 0x18c03388ab001d 0x13c07280d5171a)) (q (w 0x32e06580a7072e 0x29c072c3fd0a31 0x392065c43b0196 0x32c45280a70876) (w 0xe5c02780fa8197 0x43418683d7035f 0x10e405380bf01de 0x62426241b18196))) (q (q (w 0x339c03141cd8786 0xf5c0d788c484c7 0x10e401381b1061a 0x32e05f80a70196) (w 0x25c4471845d07d9 0x406580a701da 0x18c30483a2835f 0x73c525875f0502)) (q (w 0x155c0b78185034e 0xf0423684bf0a36 0xeec46b8d390786 0xea43d68d1d06f2) (w 0xe5c02781af1296 0x261c01280e7017e 0x32c05380ed004e 0x319c35341af8002)))) (q (q (q (w 0x219a0d8c76f0ee6 0x1740a680fd030a 0x90c60a82170272 0x2fc1cb804f184e) (w 0x7e00f80250006 0x181400f8a2100c5 0xeac0d8840d112e 0xc141b9837912e2)) (q (w 0x3b401380030752 0x2cdc5f383fd07ee 0x32c07381af014e 0x2cdc4e08397009e) (w 0x7e05381af17ce 0x7c59b8be70399 0x32c05380e7035e 0xf8c121401f8876))) (q (q (w 0xfa447183a0804b 0x59c25f405d8002 0x238c204801f080e 0x27b459b40cb8002) (w 0x5fc68384c30982 0x39e00080a701d2 0x25c40738439074d 0x1462065c01f0196)) (q (w 0x12ec20480e787f2 0x7c06580e1014e 0x3a420380e681d3 0x7c06580e1014e) (w 0x1c64077892a81cf 0x13c66f82bf0922 0x5ec0b780e5072e 0x3962048407097e)))))) (q (q (q (q (q (w 0x428c8c6b07f9 0xf041e180e481d3 0x2d0a072c00111c6 0x109412081ef038a) (w 0x24ac3f940ed848a 0x17d41b383fd0b16 0x5ec0b78397009e 0x3a42048407097e)) (q (w 0x3b42e08b8d01de 0x3a40728b8d01de 0x101c20484bf02c6 0x39c1e188e30782) (w 0x32c06880dd01c2 0x7e000801f014e 0xc2a027c177155d 0x446d40cb8002))) (q (q (w 0x39600088dc81c3 0x266a073c00111f5 0x406640e98002 0x3b600088e2819b) (w 0x1782077c00113c1 0x451940fd8002 0x36000800c8273 0x2c3a003c001000d)) (q (w 0x43d7414d8002 0x6be0008b9082c7 0x26520d8c0010f41 0x45b641c58002) (w 0x7be0008c2e839b 0x25ea10bc00111ad 0x45f642e58002 0xbf60008cc685eb)))) (q (q (q (w 0x16e2181c00118f5 0x40af43078002 0x60e000818282bf 0x12e2184c00112a1) (w 0x42e2430b8002 0xd2600089ec8673 0x23321b6c0011491 0x44b243778002)) (q (w 0xe3600088e08707 0x284a1c7c0011191 0x4514439f8002 0xe8e0008c5c8743) (w 0x30c21d9c001178d 0x462d43b78002 0xee600083b8878f 0x240a1a8c00106a1))) (q (q (w 0x432543db8002 0xfe60008bcc87ef 0xe72005c0010015 0x40ec439d8002) (w 0xff60008a7883b3 0x2e821a5c0010695 0x409e44078002 0x102600089ce827b)) (q (w 0x7ca206c0011a05 0x452341f38002 0x10460008c6a881f 0x350a1adc00106b5) (w 0x463e44178002 0xd160008344884b 0xb2a112c0010449 0x401a42cb8002))))) (q (q (q (q (w 0x109e0008430806b 0x94a189c0010625 0x411042538002 0xa8600082a08443) (w 0x250203dc00100f5 0x420944298002 0x69600081a48827 0xaca1dec0010779)) (q (w 0x453a42b38002 0x28600080a08857 0x3402218c0011751 0x463144398002) (w 0x11b635289da8003 0x1f1a238c8830b19 0x2bc40f744918a32 0x12ea24bc301091a))) (q (q (w 0xb0c620449d8856 0x1a4c2e488588957 0xbe417d892d0dca 0x243c32242f98922) (w 0x5fc06889071142 0x1f1c67f82e10fba 0x17043fc82f90e42 0xe841ea42f98f8e)) (q (w 0x6b407080f50982 0x1fb207ac49f140e 0x123c26242fb8896 0x11d45a081328923) (w 0x19ac5c689f88267 0x2cec14044b78f12 0x2f8453f83768973 0x17aa262c1f919ee)))) (q (q (q (w 0x31d403144cf88d6 0x13866338a8889af 0x138e109824b1525 0xb8c05586470b65) (w 0x2dc56584a489cb 0xffc0d6807b02be 0x6741d683af0cb2 0x336c3e982150d4e)) (q (w 0x1b9c4a1877d0f9e 0x1be417c871d0496 0x1f5c3e484e500d6 0xcde2848336875b) (w 0xb843e28a850e3d 0x184455b42e199fe 0x99e13382e0875f 0x99c67f81291669))) (q (q (w 0x2b4c67f42e185c6 0x99a170c2e105c6 0x33fc0b682e11772 0xb841338cff18aa) (w 0x32e4469869c85c7 0x33fc06e826705c2 0x4a438c42e185c6 0xb8c06e80d105c2)) (q (w 0x99e1338cff1972 0x992170ca510b1d 0x194a132ccff04ce 0x117c23280431242) (w 0xf7c2228443134e 0x13cc3cb404385f2 0x225a133c18d0326 0x9942f842e384ca)))))))) (q (q (q (q (q (q (q (w 0x2ae13280aa87ff 0x300a1adc3af06b5 0x135a273c00705fa 0x7d430944d78eba) (w 0x82430641f585aa 0x1e7c48f83250632 0x15a43f68773106e 0xc6613282f90ef6)) (q (w 0x4bc09380ff011a 0x112c4ae411d823a 0x13ce28c87d689d7 0x10043a980a310a5) (w 0x1fb42398479091e 0x13cc056811d04ca 0x142e2e187d68a13 0x1426284827b0fad))) (q (q (w 0x6ba286ca1b177d 0x9ec275446788ce 0x2f1418c427b8012 0x2344bf848f0633) (w 0x2714239827b023a 0x132423844eb823a 0xf5c3eb85c1108a 0x13cc08e84111096)) (q (w 0x5cc3f9447184ca 0x8fc00b824500ee 0x75c0f2829d10fe 0x21144ba88910366) (w 0x2413d85c105f6 0x8b41cb879f011a 0x212c053816d0ee6 0xd4c279811d0822)))) (q (q (q (w 0x1f5c17c826508e2 0x5e08e846708ea 0x264203bc26504c6 0x260a03bc077023a) (w 0x5e00b811d0822 0x2345cf84590631 0x5c1f780770772 0x5c27587d6802f)) (q (w 0x1de13d87d6802f 0x5c286801718e9 0x1d745f940a7823a 0x5c00480a700c6) (w 0x135a053c265023a 0x1dc132811d002e 0x14240538b9f023a 0x1de264884a802f))) (q (q (w 0x23418c8185078d 0x5e3988017023a 0x5c06c811d02d9 0xdb2053c7d7002f) (w 0x3245a8411d88a6 0x98e22d8c7283cb 0x225c33186750736 0x994406884519aa)) (q (w 0xa761328ae684f7 0x1ab217dc1e50e61 0x474112436d8766 0x2fe408ec1850862) (w 0x1dcc39881830e1a 0x994500439b85f6 0x1cc40c186ac8773 0x11c6046831888cf))))) (q (q (q (q (w 0x20741ef85a5196d 0x1d4c41588530a16 0xbec1cd80a70ee6 0xbec1cd8470814f) (w 0xe6c22583b88737 0x1dcc39881ad0e1a 0x29e05382fb0fae 0xe6e1d1849b0981)) (q (w 0xe8e3eb80a70a31 0xbca1dcc265123d 0x99448a42f384ca 0x126e132879c88e3) (w 0x1b8a26bc2650dc9 0x99437344eb84ca 0x142613289b489e7 0x17f2285c2f90c75))) (q (q (w 0xbe42ff450d85f2 0x164e17c865a8a5f 0x17da2d2c2f90be5 0xbe424345a785f2) (w 0x16ce1328784890f 0x2f22031c26500c5 0x99443f45b985f2 0x171e132892c8b8b)) (q (w 0x254a2f0c2651101 0x99434845f185f2 0x17de13287f28be7 0x1b722fec2f91ab5) (w 0x99435345ff84ca 0x183e13288e88c1b 0x6e2308c26510cd 0xbe452741b984ca)))) (q (q (q (w 0xa9e17c82a68c3f 0x1aca0a9c26502a5 0x9940ef463b84ca 0x190617c866483bf) (w 0x14a2087c265021d 0x9944f8452984ca 0x192e13289608c8b 0x337a329c2651315)) (q (w 0x9940de465584ca 0x78e17c81e2837b 0xcea108c2650421 0x994047433b84ca) (w 0xbe413281e6811f 0x22617c808883cf 0x1362144c2650511 0x99406744d984ca))) (q (q (w 0x74613281d0819f 0x28a06dc26501b5 0xbe404f40a384ca 0x3ee13280fa813f) (w 0x1a3a17cc2650d0d 0x994342465984ca 0x12de13284b68cb7 0x13aa132c2650759)) (q (w 0x199655283ad8cf2 0xbaa336c1750ea5 0x5540e442eb82aa 0x600084468393) (w 0x17d20d5c1ab03e9 0x7d61b38003083a 0x365220ec7b711c9 0x6ba0fac5c103ea)))))) (q (q (q (q (q (w 0x7d61b381f50262 0x6ba223c1010649 0x9142fb466f86ce 0x1a1649585f68ce3) (w 0x1a1e2fb82510df1 0x134c0d783db170d 0xd9c00186cb0296 0x26a40d744d383ea)) (q (w 0x134c2fa83a90a02 0x2ec2269c3670006 0x19bc0268367047a 0x8f61b388f8809b) (w 0x1406337896916a5 0x14a432f853906b9 0x33443e2852f186e 0x1df410e87d50fae))) (q (q (w 0xd76275869f0182 0x3fc17380e90fb5 0x4c41ff86070242 0x18c02681f50cde) (w 0x4c1ae87cb09a6 0x115c1cb85010772 0x134c03180ff0082 0x19bc098804d047a)) (q (w 0x7d43af807f03ea 0xde4020c66f0256 0x1f143588324809b 0x714073855719a2) (w 0x3fc26980630012 0xd9c02086cb10c2 0x19bc098804d03ea 0x1f6c1648324809b)))) (q (q (q (w 0x18c668873f0f8a 0x48407f84d3009a 0x1360fa866f0262 0xea402684fb07b5) (w 0x34ea020c3670082 0x1040cd80411a26 0xa9c427404d9682 0x16e2073c7a7107e)) (q (w 0xd5c6588523041e 0x4864ba806281d3 0x45609481151255 0x17ea0e2c17f0595) (w 0x1d9a0fac5f7059a 0x6a414c423d88c2 0x25ac15241a98e3e 0x1c7c4928734854b))) (q (q (w 0x1974142807b143e 0x75c14c851904da 0x224c02581db0486 0xb260e18241000a) (w 0xac03e802d13fd 0xb62b082ff0656 0xecc48888410d09 0x22b4122802d07fa)) (q (w 0xc5f4804b03b6 0x264c2e08241000a 0xb240e188930b86 0x1c7c09b8714805b) (w 0x1aac33f8d2707be 0x11e429a80ab05c6 0xb40d681b50bce 0x146432e8285021a))))) (q (q (q (q (w 0x69c12282990b86 0x2fa402581db115a 0x170412080050006 0xb60e188930592) (w 0x1f61e08575137d 0x130c6b7834d0681 0x75c0d48734826f 0x6a60e188930486)) (q (w 0x23e44d9852b13b5 0xb264728684850b 0x9140d483a116a2 0xb44498241168a) (w 0x1f414283af0386 0x156c02582410486 0x1401685190b82 0x2ada03ec1c31126))) (q (q (w 0x2bcc4ed41a9891a 0xa1625d86fd0a56 0xfc1d081c50591 0xa141e6832b0056) (w 0x69c12082450486 0x34542e185c1168a 0x14025807d0352 0xb428c81c31126)) (q (w 0xa641438030807f 0x17da142c1c30272 0x24ac142813702de 0xfc1a88349091e) (w 0x170c03e85950352 0x14025802d0a32 0x70c12082451126 0x1c7c1348734805b)))) (q (q (q (w 0xb406a8241048a 0x1c9a01fc1c31126 0xc9407f8111078e 0x5bc38f8735058a) (w 0x75c01f88410e2a 0xb406a80dd0486 0x236201fc1c31126 0x231c503837705b6)) (q (w 0x13540248841052a 0xa7c154407d82de 0xee42cf8c6f0e4e 0x1c542f485eb0072) (w 0x127c2fb82bf0e3e 0x184411e413783ae 0xffc17183bf0cea 0x17a42ab8473047b))) (q (q (w 0xa1415f8c46850b 0x4dc0ea85c1000a 0xfc0018be900fa 0x2fc06e80e301aa) (w 0xb41218241048a 0x8f20eac1c31126 0x4dc2e081d5091a 0xfc0018be900fa)) (q (w 0x2fc06e80e301aa 0x90c1208245005a 0x2402071c1c31126 0x311c1dd852b057e) (w 0x90c07183a70752 0x1f40138241048a 0xb406e80d5007e 0x70c001889317d2))))))) (q (q (q (q (q (q (w 0x228434440278a32 0xfe233877a805b 0x177203ec0450209 0x2e3206ac2c716e6) (w 0x23c17c40e39822 0x4de52c8aec811f 0x18a0eac98d00c5 0x169c06341f183e2)) (q (w 0x17cc2408210818f 0x1d5c1088752847b 0xa162e1807e8423 0x18a143caff00c5) (w 0x8ec0314295968a 0x2392154c245053f 0x18a163c4d5023a 0x2b4401e425d84ba))) (q (q (w 0x904031403d834e 0x42e08583b88593 0x18a165ccf700c5 0x7b4031425784ae) (w 0xb365f0806283db 0x18a173c4c500c5 0x5c344432b9826 0xd064f581f4802f)) (q (w 0x1ddc3b883df0915 0xd363b389370ed2 0xd463ea810f0f99 0x2dc3e688b30e7d) (w 0xebe05b873e86bb 0x8fc03141cb8396 0x5966678164847f 0x2bf21ddc5c10f89)))) (q (q (q (w 0xe5c0b2854907a2 0x19e403185c10222 0xeec0aa854f00ea 0x31643e78ce28223) (w 0x31a0b2c92b0bee 0x9bc28e87db06a2 0x24ac3ad81650322 0x1bc03a8039016e)) (q (w 0x5542a7863d00e6 0xe61dd81110b82 0x19d423c8441094d 0xb8c26084c30cf2) (w 0x12c420e83d30a9e 0x55401c816f050a 0x31e0848afc8073 0x1c9a01cc03906f1))) (q (q (w 0x4460aa83b50742 0xe601c85c10f99 0x12720b2c1ad0df5 0x1f241e083bf8036) (w 0x1c7a01cc0390b82 0x1f6a1e8c6fb0766 0x16fc086835d86ba 0xe42e0854f0cf2)) (q (w 0xb040ce403982aa 0xf6e2d2850d0c76 0x307201cc03906f1 0x1f5a22bc7230742) (w 0x2d6201cc0390b82 0x1cfa230c49f030e 0x119e34382c30162 0x1c74245c1ad0fb5))))) (q (q (q (q (w 0x16fc08683df0396 0x170401c83bb08ce 0xfa01cc5c10f9a 0x170403f41cb82aa) (w 0x135201cc03908cf 0x245c03144c5823a 0xe601c837889a7 0x136e26d84dd0ad5)) (q (w 0x19020dcc1e10371 0x73227dc4450886 0x1b6406582530816 0x1f6a0e6c4930566) (w 0x1434315425384d2 0x1cc28641e983d2 0x13658c804c8567 0x192447e86430fb5))) (q (q (w 0x24ac17a824505e6 0x1224247848d0a1e 0x2bf217ac4790692 0x102e00d84bb07a6) (w 0x102a280c3a10e39 0xbd62e0803905ea 0xb0c343815f0e39 0x412205c73f0fae)) (q (w 0x94c192824f00de 0x40403a87cf0fae 0x12343e482111256 0x2c42054105891e) (w 0xbd43e281050163 0xde401c851d0b82 0xd2410b8b00820b 0xe40828365009a)))) (q (q (q (w 0x1c74247815e809b 0x55419e85c1079e 0x1e7a026c039009a 0x18a082c18d046e) (w 0x20420c6cc51084a 0x2a8c6c242538ce6 0x76624683bd03b2 0x1fb43f882ef019d)) (q (w 0x1ec57e42f58fd6 0x170401c83cf8e3a 0x109606787da8817 0x1f3c3be8091054d) (w 0x1cfc08084ab05d2 0x181c17186051256 0x4e438e450d87fe 0x102c24989c30a57))) (q (q (w 0x1a1a01cc5c10072 0x1f5c24e82c30786 0xeec05b801b0e7e 0xe62e0840b0072) (w 0x4cc0c5835f0271 0xe41bc41338082 0x2dc28687d48073 0x170402680390f8a)) (q (w 0x2d6426a403988ce 0x1a32026c16f023a 0xb0c22343bb8cb2 0x9601280628787) (w 0x210c41887970371 0x102e2f88d948373 0x1492223c4c9066d 0x36320eec1dd0426)))))) (q (q (q (q (q (w 0xe3c15083c107a6 0x1d3c1d0872c893b 0x1a941d38b1c8a4b 0x23d42f58497079a) (w 0x8aa0fdc1fb0a92 0x91407f8d5f039a 0x75c2a485f7064a 0x7ec15f822b9312)) (q (w 0x1a042ed814d093a 0xe42ad81511312 0x24ac1d0873482a3 0x8c40228ce283f7) (w 0x1cd41d087570786 0x20fc3f881fb0bee 0x3e609c80f8879b 0x54628e81510799))) (q (q (w 0xbac1f3831d0219 0x11e407283a70fc6 0x128c09c89c11386 0x1bec03487df0782) (w 0xb8c33f83a1035a 0x77a1e6c0390e3e 0x13b40db85cd0032 0x127626483150b8a)) (q (w 0x1c8c1e0808b0165 0x127c0868627093a 0x1c4c114871d0c32 0x1a4c39787290e2e) (w 0x2ce116852509ae 0xbac18e829d0219 0x11e407283a70e92 0x128c09c89c11386)))) (q (q (q (w 0x1bbc03487450782 0x2cc1d0852f835a 0x61c44540b38072 0x158638987230dda) (w 0x279c2b5c1ad0ddd 0x1d462880670ac2 0xb0c0aa80b300c6 0xc0433e40b38582)) (q (w 0xc0c2a9849f0852 0x13240f085468607 0x1d443a787390e96 0xf340a880b283c3) (w 0x12ac13782a68167 0x1cbc39487170202 0x151e1ff86070e26 0x91429787b90785))) (q (q (w 0x78411883c28a5f 0x151c2978063048e 0xc0a0f0c5f70ac6 0x2fac1fc824105b6) (w 0x90605b82450072 0x90403182490dd5 0x17dc0f0849f1aca 0x153c34f83cd0166)) (q (w 0x2ce0a8803902aa 0x404255826f01cd 0x7ec39a83a10eae 0x2cc3f883ff0c0e) (w 0x8541bf40b382a2 0x141c176837d0ade 0x54605586ab01cf 0x2cc3f687810fca))))) (q (q (q (q (w 0x78628e80390fd2 0x17dc38f825102c9 0x14ec0338cdc82cb 0xbb40d6837d0df6) (w 0x1f9405586ab0e3e 0x145400e81650f02 0x7843f5820d0d86 0x2cc3f487ed02ca)) (q (w 0x78601c84d70d26 0x1ca438b80e70e59 0xd2c64541fb8e62 0x39a123c74f0483) (w 0xb6e2b487390e96 0x14740fd82470482 0x2ac35582c3048f 0x1f603e83c28607))) (q (q (w 0x1664260853514c1 0x1c4c24f8b83030e 0x92c12786ed00fa 0x1ca4396850704a2) (w 0xdfe05586ab0e62 0xf363a982510ad5 0x114009826f03d1 0x12ac0c782310412)) (q (w 0xb8c30283c305d2 0xf320f4c3ff0c0e 0x17dc1bf81e90482 0xe4059851d0606) (w 0x167c2f0424183c2 0x14d429c85ed0a16 0xdf4086819d093e 0x1ca438b872d0e26)))) (q (q (q (w 0x8a639787310452 0x1bbc3138067036d 0x6b430c8a71003a 0x1ce43a584c90d86) (w 0x1a4c2b4892f0ea2 0xafc176822909ae 0x3622174c0ab0d56 0xa72181c1ad023a)) (q (w 0x1e54415811d04f6 0x43418180bd04f7 0x12fc1d58441089a 0x127c0c289e703b2) (w 0x1aac176822905d2 0xb0416182bf0156 0xba600e8c8e817b 0x29c201ac1870069))) (q (q (w 0x774125861905d2 0x1c5c39684c90d86 0x77639787310e52 0xa9c0d986c31061) (w 0x9bc031823b0632 0x7a41cc818f03ae 0xf3408083c30956 0x181c26b869302aa)) (q (w 0x8ee2fb824507fe 0x9ec28384b50b31 0x11042268451021a 0x76425f83ab0606) (w 0x127c0c2844f13ce 0x2f42fb81dd0476 0x1aac05981e10482 0x1a7c26b86930156))))))))) (q (q (q (q (q (q (q (q (w 0x2f601c81550a9e 0x1e9c41f81511091 0x8420c2c51d10a6 0x7a439a87110306) (w 0x14740c285f704a2 0x2f442987f10072 0x4ec0db41858166 0x199c3138539066a)) (q (w 0x180430c837d0ade 0x20fc05586ab05da 0x7442788530f4e 0x29c436187f10582) (w 0x1a4c424884f0992 0x337209dc85309ae 0x4ec2fb88ef049e 0x13243618a71003a))) (q (q (w 0x214c6438185109e 0x2f4424883f0f4e 0x2cc01c84d70d26 0x278c44482dc803b) (w 0x2ce24b81a911ea 0x17cc2ec8485098d 0xe8449587410bee 0x158c2e887810e3e)) (q (w 0x2ac28e85a10da6 0x141442d40bd803a 0xe04292857b0a86 0x9140f485350426) (w 0xb1413485f30bb2 0x1b4c34985a1017a 0x7401c80ab09ae 0x187205ec51d0ac6)))) (q (q (q (w 0x24ac31b85d90a7a 0x174438f83a104e2 0x162404c87810fca 0x135c2e386d30d76) (w 0x16843f5820d0156 0x6163cd85428277 0x160425d8505028d 0x5540c6850c828f)) (q (w 0x6a40c680b68353 0xe041098185028e 0x91423c85d90a6a 0x9a42f986c50da6) (w 0x16842b185d10156 0xe405e813b058a 0x365205ec01d02aa 0x15040ce813b8a16))) (q (q (w 0x141c24d87c50a7e 0x1e043f487ed0bc2 0x173a0a3c5a10fca 0x1e5c2b3819d0276) (w 0x4ee10984dd108a 0x102a0c2c79f0a85 0x141c437885b080a 0x84405b813b030a)) (q (w 0x1a4c36285d103d2 0x84c2f9838109ae 0xb1405586d30bb2 0x21ea09dc2690b42) (w 0x13242e383370806 0x84c09d8537108a 0x1b4c34985d90702 0x135c13485f30d8a))))) (q (q (q (q (w 0x51c16285a10156 0x7600e8039017a 0x1c7a05ec24300c5 0x32442f5413b8742) (w 0x12620b2c165057e 0x1f7a0c2c01d0a32 0x1c7c63981ad0266 0xfb408681ef0882)) (q (w 0x12341de83d707e2 0x740aa813b0802 0xe417186750fd2 0x1fb424681648267) (w 0x1fa405586ab0266 0x1462099c0390fe2 0x4041d7813b803a 0x4ce0c280ff0266))) (q (q (w 0x276a0b2c01d0b69 0x1841ed41858686 0x15240c288b680c3 0x63609d80c6830b) (w 0x1df403081890df1 0x1c7406088ff0f9e 0x191c0098969021a 0xe5c09d80ab0772)) (q (w 0x594099801d031a 0x4ce1d9873480c3 0x18a0c6c0e5082d 0x1843ed408b8116) (w 0x2c4c20f40618276 0x29bc0fa41a98782 0x1b603685fd0b4a 0x6de26f84dd0bb1)))) (q (q (q (w 0x4ec0b28101075d 0xee40488da68203 0x6dc0808949064a 0xb1413480ab0da6) (w 0x7600e806102ca 0x57457680c30085 0x19d433185b3062a 0x27a030c2e30cfe)) (q (w 0x21c457687e3058a 0x321424a84450886 0xbac43b89b90882 0x12c40b7815502ae) (w 0x19d405586d302e2 0x135c35d81ff05c6 0x60c396409f850a 0x5c405a874f0203))) (q (q (w 0x55e01c801d0277 0x1784222844303c5 0x6b441785a102cb 0x4440e987271056) (w 0x12c4133815700c2 0x1a4c05586d30d56 0xa1426b86bb03fe 0x18601c801d02aa)) (q (w 0x11ec28385f10935 0xa7440689bd1022 0x20243c38457035a 0x18439186cd1006) (w 0x2ac36284b1013e 0xe400e828502aa 0xa8c29f84fa80c3 0xb142d085d90bc2)))))) (q (q (q (q (q (w 0x5660ac801c813f 0x8940aa804d0c45 0x12c414e847902de 0x27c41741dd850a) (w 0x1c9c41581ad0a0e 0x7743f1811103a6 0x1841cb81590276 0x1aac36986bb03fe)) (q (w 0xa1425880ab09ae 0x740aa81730072 0x5541d9841c80c3 0x77c22288ba813f) (w 0x11940ad807300de 0x1b6a039c2850962 0x116c63980fb088a 0x57423f847b00e6))) (q (q (w 0xc54171867f0cea 0x16a207dc2850962 0x118c1ec83550a16 0x19fc05586c50c1e) (w 0x1944360868b05c6 0x1cc28582628277 0x198c345813b1242 0xc54171867f0cea)) (q (w 0x1ca09dc2850962 0xc5425483571242 0x1fa039c2850962 0x5427841dd8a32) (w 0x5622284211176 0x21bc2e982f106f9 0xe408080b483c3 0x740aa806100ae)))) (q (q (q (w 0x12c40ad81de816b 0xe9422b4101850a 0x110423183530202 0xf4c6b284c308f2) (w 0x55402b816f083a 0x1fc20efc2e30cfe 0x7a637d871f035a 0x127c26083ab0545)) (q (w 0x132a0fac50702de 0x19fc33180730276 0x135c349885b05c6 0x204463c8a71107e) (w 0x12c401f850703ea 0x1aac0aa8057050a 0x1ce26b86930156 0x2d40ac81df0395))) (q (q (w 0x40209dc01d00c2 0x12c433b8359002a 0x216c05586ab050a 0x183c26b86930a0e) (w 0x56171867f08c6 0x40636681830e45 0x1cc0aa8057002a 0x18405a815903be)) (q (w 0x5609d8039003a 0x1f7c22282c50111 0x11fc23d80fb03c2 0x1b1435584b1002a) (w 0x77c03980ab0da6 0x141c42d806102b2 0x135c34980b50276 0x5601c801d050a))))) (q (q (q (q (w 0x22626e861b036d 0x1aac039813b002a 0x5640ef80ab0da6 0xe400e8061016a) (w 0xe60998710802b 0x15c0b9803f03ea 0x77c05586ab02aa 0x7403080b502b2)) (q (w 0xdb4398403f802a 0x13bc06a827280af 0x1b4c30783e107a2 0x1ce1ff86070156) (w 0x78422286410545 0x12c4039847f08f6 0x2ac36286ab02e6 0x2242838397050a))) (q (q (w 0x77c00a803f00ae 0x2d40aa806102b2 0x7405586d30d56 0x121c20281e0802b) (w 0x1aac0e886770c3e 0xfe28380ab0d8a 0x20bc01f83b31005 0x74c393882b035a)) (q (w 0x1f8c3c788230222 0x740aa8171002a 0x2c2c2374015816a 0x10bc22083d70922) (w 0xc540ad848f085a 0x198c14284b102de 0x55c08082e30cea 0x5400e8155067a)))) (q (q (q (w 0x55419e848f009a 0x251200ac015003a 0x7653d828d0a8a 0xf5201fc47916b1) (w 0x2ce202bc4c1140e 0x162030c3a9167e 0xfb42394059878a 0x227407189aa80e7)) (q (w 0x228446a408982d2 0x2e3205acaaf11be 0x43206ac89d0cf6 0xdac20d40e3826e) (w 0x1c9a07dc0090256 0x14a2080c7130b0a 0x1aec2c683d70d42 0x257c2eb411189ae))) (q (q (w 0xec4144413397a2 0x1c444088c79105e 0x6141d3413790a6 0x6ec031413b8782) (w 0x55e0fc806282ab 0x18a0acc1c300c5 0x96c0314173838e 0x61611682028307)) (q (w 0x18a0dbc1f700c5 0x96403141bb837e 0x70e12a8062837f 0x18a0e3c23900c5) (w 0x26ac03141cb9276 0x74e4d0806283a3 0x18a0efc9ef00c5 0x8b436741e1934a))))))) (q (q (q (q (q (q (w 0x7e6599806283ef 0x18a101cb3900c5 0x308c03142138b36 0x8e66078062844b) (w 0x18a11dc27f00c5 0x325403142419126 0x95666b80628487 0x18a12ccca900c5)) (q (w 0x73c031425b984e 0x98e6038062839f 0xc4a133ca5500c5 0x2a7c031426f845a) (w 0x9fe368806284f7 0x18a144c22d1b2d 0x22d4031428d9b3a 0xa9e19c80628547))) (q (q (w 0x175216ec22d12b9 0x8b459642e9845a 0x806116820085d7 0x18a176c37700c5) (w 0x275403142f188ee 0xc4e3ae80628607 0x28ba18cc22d0bdd 0x37c0314325845a)) (q (w 0xcd6225806281bf 0x18a19bccc300c5 0x2d840314339994e 0xd5646880628687) (w 0x18a1abc8cb00c5 0x30240314359912a 0xdb63e1806286d7 0x18a1bbcbd300c5)))) (q (q (q (w 0xcc031437f941a 0xe5e11686548067 0xd8a1d7c40f00c5 0x34c40314363845a) (w 0x52e0a580628763 0x18a1e2ccfd00c5 0xf2c03143cd982a 0xf462b980628797)) (q (w 0x18a1eac54b00c5 0x22c403143d991a6 0xf862ce806287b7 0x18a1f8c67b00c5) (w 0x9c03143f9958e 0xf6116803c804f 0x18a02cc05900c5 0x35403140898112))) (q (q (w 0x186030806281ab 0x1cd2031c2850961 0x6b45e041018202 0x100e12282c8845b) (w 0x4ca202c2bf0bed 0x884252413382fe 0x22fc2608a8b0716 0xedc38e42218782)) (q (w 0x1dcc33987768717 0x103e08e87268817 0x1a0a02cc25d00b1 0x106e0bb88a1120a) (w 0x2e4a093c1270821 0xdc39d44118696 0x2d201bc34b035a 0x5d438840b582ee))))) (q (q (q (q (w 0x1b7c3a441778eae 0xde20880368697 0xf04445818106c5 0x176c0a6838e8823) (w 0x5f60be8ba4829b 0x26b2129c2531019 0x543b0441d955e 0x1de03b8844883f)) (q (w 0x1c22210c01512c5 0x3ba102c849040a 0x6041c6839b0792 0xf263bc86ec8737) (w 0xb2082c18f0209 0x106a016c2fb155e 0x1d420c7c04f03ea 0x1bfa216c70b02ea))) (q (q (w 0x1d3a217c7090c96 0x10bc0ba87450c96 0x394260442f80c6 0x10b421783ab1a0e) (w 0x26ba0c7c18f0696 0x5bc1988d71093e 0xb4336434b850a 0xb60b787310e1a)) (q (w 0x28b205ac0b502ed 0x5de2468493080e 0x1cd2027c04f0835 0x60437640b5816a) (w 0xf4c12e8316880f 0x10b61d088e48837 0x4841d483670049 0x9627681b3061a)))) (q (q (q (w 0x1d7a06fc51901bd 0x97c13441218b82 0x275c4d6425f909e 0x5aa1b3c0410486) (w 0x2d4c0b4442f86fe 0x226142816f0112 0xf0c2fb820900f9 0x1f1428e807d8586)) (q (w 0x34c05b873f0f9e 0x338408e87148787 0xd4c1b287691636 0x9c2e1810d0bea) (w 0x54171867f0ec2 0xf0c28c84438786 0xd4c58d87268897 0x19fc2e1810d0bea))) (q (q (w 0x3fc013836705c6 0x112c1bf8b5102da 0xf0c28c837f8786 0x11ec22281e28787) (w 0x7d4210877710de 0xf7c58d845f19c2 0x18c1a983650ed2 0x1b14355876b0eb2)) (q (w 0x543b784ad0da6 0xb1a0f1c2e30cfe 0x543b981e31876 0x10bc28c83c3083e) (w 0xb1e1e1816f00fe 0x31a2069c01501a5 0x141c2648693004a 0x1dc43b7877309ae)))))) (q (q (q (q (q (w 0x34a012c2c7002a 0xa5c05e43c38b86 0x2d4c028816d083f 0xd9c1e185f51902) (w 0xb1c06980250116 0x2b7a012c0d30a32 0x141c4728c6703ea 0x170406942c78ee6)) (q (w 0xa844454025804a 0x14d423642a18782 0x23e41d383530a46 0x13ac34f83538782) (w 0x110c3b8876f0992 0x921e1c015004a 0x107c250413b8276 0x23e4251837309d2))) (q (q (w 0x4ec04583670782 0x22e1e180d3004a 0x94045837f0351 0x34c2e080d30a32) (w 0x34e1868a5e8117 0x22fc53b813909a9 0x5bc21783c10836 0x135422980548277)) (q (w 0xf0420d88bf0982 0x5bc012813b0112 0x170400a808b00fe 0x1392012c08b00fe) (w 0x1f5c3e9867302a2 0x1f143be87cf00fe 0x23ba02ac51d004a 0x1dac3b7867302a2)))) (q (q (q (w 0x543b987610eb2 0x19cc07388ee8113 0x1aac3c186830d12 0xffc31781050156) (w 0x29cc0fd408b804a 0x35245a888ef0e26 0x191c04580d9014e 0x7fc01280ab0d56)) (q (w 0x156c13785c31762 0x15404484d70d76 0x11a045c0250a3a 0x2240458003000a) (w 0x156c13780550a3a 0x49c0cd4047804a 0x226012826f0082 0x11e02a80470a31))) (q (q (w 0x543b081e30749 0x92c30683ab0a32 0x11c00a87730ede 0x5aa045c055004a) (w 0x2ec402a816f072a 0x11e02382850116 0x1d7c339838b0fb5 0x543e2807f0fae)) (q (w 0x279c39b4055804a 0x18344a387150756 0x1d843b7824b0816 0x22e01280150ee6) (w 0x1c7c4e489470e25 0x5ac6a48b510302 0xb041148734824f 0x23bc3398947057e))))) (q (q (q (q (w 0x1cc405586ab0496 0x11c09380d10e3e 0x22e045802500aa 0x2102093cd55046d) (w 0x141c56f81f501c2 0x5bc3b9876f0496 0x1cba09dc0ab0d56 0xe620a8c16f150a)) (q (w 0x5a407f871f05de 0x4ec0a8816f150a 0x1540458025002a 0xe8438a4047808e) (w 0x1bc2045c01500ab 0xbcc38a82490766 0x9404587370586 0x5405586470ec2))) (q (q (w 0x59c36b408b808e 0x7ba09dc08b008e 0xcbc5da8301182e 0xe9c0bd84110b86) (w 0x2241e086d70a32 0x22c09d8047004a 0xd4c10685188113 0x1a7c02387eb0276)) (q (w 0x2fc250415189d6 0x27044e1821b070a 0xc342e1810d176a 0x23e41d38519076e) (w 0x19d402383c10352 0x22c09d808905c6 0xd1468a8ac28113 0x3740b689b30782)))) (q (q (q (w 0x11c04580890276 0x11a0a8c15103c7 0x15945b541f58782 0xa9415f85e90cfa) (w 0xe9c4ed80830052 0x26cc28c81f5074a 0x22c06e816d01fe 0xffc3038089008e)) (q (w 0x6a40a8813b03c6 0x11a014c04703c6 0xa6014816f0dae 0x2102023c0150242) (w 0x5bc07084d508c2 0x9140b383168107 0x23bc3eb89470782 0x1f1405b873f0586))) (q (q (w 0xa42e08047004a 0xc5c0bf8406804b 0x11e2fb82450492 0x9601484670049) (w 0x2dc39f82c311dd 0x5e02080168053 0x5e4044c67311a9 0x224344408b97de)) (q (w 0x1f1401487d68113 0x190c1c687da8053 0x1b4c23c82c30d8e 0x2c439f85070d56) (w 0x2dc00d87d3095a 0x943e2875f0fae 0x39c2fb40b1802a 0x30142ff80e184d2)))))))) (q (q (q (q (q (q (w 0x1dac3ac851d0b86 0x1dbc25686ab0ee6 0x13cc43e80150ec2 0x3652090c0250162) (w 0x1d940908771029e 0x21f400a87730ede 0x48601280b109e6 0x1fc438f817f060d)) (q (w 0x141c1e4413b828e 0x5e609e872302a3 0x4cc49582f70bed 0x4f40bc872c8267) (w 0x1aac2ca80c50266 0x2c42e1813b095a 0x1cb2099c0250242 0x7640bf872302a2))) (q (q (w 0x126a09ec4ad0d56 0x53c4de881117e2 0x97c279887d0a0e 0x4ec099813d040a) (w 0x4842e1810d004a 0x4ac38c41338162 0x286c6b980dd01b2 0x4840588133115a)) (q (w 0x4ee2e180b08257 0x1f7c3f486af0df5 0x250c070413d804a 0x13cc43e850710b6) (w 0x77c046800e81c3 0x13c400c81b30086 0x1c0c18a8aed0b66 0x9c07082510dfe)))) (q (q (q (w 0x19fc33a86610a3a 0x21f4283885b05c6 0xc6c66e401989e6 0xdf42fb8a71042a) (w 0x202c12884c90d86 0x216c4a180250dfe 0x10e279887d0a0e 0x64021814f0d71)) (q (w 0x21f44a180250a0e 0x1cb200cc8ad09e6 0x9442fb892f009e 0x22b409e80190e12) (w 0x1cb200cc4f31286 0x10e1c28723062a 0x7fc00c80bf01a2 0x19d435d813b021a))) (q (q (w 0x9409582e309ae 0x1a2200cc1210162 0x13e17d80fb004e 0x22b416481db0095) (w 0x344398404b85f6 0x212c2e281b30096 0x170c0868cd5009e 0x211401281210162)) (q (w 0x2d44398404b8032 0x170c0868aed017e 0xb8c33a804b1056 0x48400c880d108a) (w 0x28200cc0250162 0x26bc2608ad5060a 0x5ec247811900ae 0x1bfc18781bc8097))))) (q (q (q (q (w 0xf3c3af404f804a 0x6428c80250143 0x1f419f848a8163 0x1cfc03486f90e3a) (w 0x2dc3e487cd0932 0x943e287cf0ebe 0x16c0af407d8162 0x2c638a805b8d6e)) (q (w 0x37c03e80190a31 0x1f601480198032 0x1ac38a805b0de1 0x9400a80df8eca) (w 0x6b438c40e18032 0x2b843c1808901f7 0x3840c08d4d12be 0xb6a044c01900fa))) (q (q (w 0x12c2b44119829e 0x9404483970266 0x146400c807d01c2 0x91c01a404b80fa) (w 0x94c18786730586 0x9427989430fbe 0x22600c88ef057e 0x22a090c14703d1)) (q (w 0x2b841418bef01f6 0x464497408b8302 0x48433982c30116 0x23bc489810d0112) (w 0x60403c801900fa 0x13cc43e894301c2 0x20ac48980e280f3 0x19d403c880d108a)))) (q (q (q (w 0x604025802505c6 0x1f428c807d01c2 0x81409b80e680f3 0x6e2044c4f31286) (w 0x2c7c123805703ee 0x250c26d8089093e 0x13cc31681051392 0xb041618673004a)) (q (w 0x1f42e1810d11de 0x15e070817b0032 0x15c377806b009d 0x23bc4a1813d0586) (w 0x1f428c801909e6 0x640128079177e 0x1d7c2e080198096 0xc0c5af404b802a))) (q (q (w 0x91438e88ad1436 0x1cfc16185f70d0e 0x17043e287d7016e 0x170401480190096) (w 0x2a1439840198032 0x5405840298302 0x12c35584e08097 0x943b28761095a)) (q (w 0x12e00a876f0a0e 0x12e02584670031 0x22b4121829703bd 0x11044dc8722809f) (w 0x18c0b7838d03b2 0x13c14b81d080af 0x1fc02588ad1436 0xeac44f404f8032)))))) (q (q (q (q (q (w 0x1242cc84c10a6a 0x1e60b7838d035a 0x11a431c8d4d06dd 0x5bc01289ff0a2e) (w 0x2a1400c807f050a 0x156c279894300f2 0x6403f816f15c2 0x1fc28c804f0096)) (q (w 0x296402b40798032 0xb8c33a816f035a 0x1fa02bc019004a 0x235203ec0191ad6) (w 0x3fc1cc82c5022a 0x1cbc0b580d902d2 0x2b8402b82f500fa 0x12c00c807f02de))) (q (q (w 0x1fc28c8079009e 0xdc1a5404f8032 0xa0c5578638806f 0x9401b8d6b0662) (w 0x12c0b78ae1009e 0x1fc28c801900fe 0x63c1a540378032 0x13cc4a1816f03b2)) (q (w 0x35ac067872e80af 0x4f402b80b5058a 0x1fc01284f31286 0x2a1419840578032) (w 0xdc02b851880f3 0x13c00c804b00fe 0xde00c807f0b82 0x1fc00a80290ee5)))) (q (q (q (w 0x543b9802d0032 0xe8400cc0370032 0x692014c0150e2a 0x12746ca402d8312) (w 0x1d943b0822b0ee2 0x1884279887d0ede 0x1d7c01686f10c76 0x2ac323876b0032)) (q (w 0x5401287150eb2 0x111c2c940378ab6 0x176424284830a86 0xdc3bb84210146) (w 0x153c47e876f0ac6 0x135c43584f310fa 0xb4378824d0c02 0x1d642fb80190e2a))) (q (q (w 0x543b082c30ed6 0xde00a875f0a32 0xb0c025c4d30bed 0xa439b80370ec2) (w 0x1bc201bc0150ebe 0x642fb8249005a 0x1c5400a87610586 0x5401b80290e6e)) (q (w 0x641d083888053 0x5438a8029002a 0xa603a8456802b 0xef422c892b008d) (w 0x60400c83d30836 0x2fbc38c4037802a 0x2b8400c83a10506 0x1422023c0150302))))) (q (q (q (q (w 0x6b4086872f07be 0x11e40c0839b029a 0x13e00a80191ac6 0x13c49586430fe1) (w 0x11e401287df0fc6 0x13e00a80191ac6 0x158c01281ad0641 0x13c0c083d30986)) (q (w 0x5400c80ab0da6 0x17dc122857c809f 0x13c252892b0722 0x358c01b80471516) (w 0x6041e984c30036 0x5201bc019002a 0x124c5164047818a 0x13e00c80250166))) (q (q (w 0x132463985cd09d9 0xf5c391872d062a 0x2cc027810d0e5e 0x9424685c10b86) (w 0x640e2871d018a 0x19d4279887d002a 0x12742a1404f85c6 0x28c31085d9090a)) (q (w 0x43431d824d0b42 0x1c5c39186ed0e6a 0x1c4c2e187290e5a 0x24ac2fb804b0e3e) (w 0x191c369887d009e 0x158c01280ab09e6 0x71438e80c5006e 0x17da025c0150032)))) (q (q (q (w 0xdc027892b02c2 0x640e2804b008e 0x24642614037802a 0x1cec0bf86d3193a) (w 0x1f3438e84ad0e7e 0x158c3e280b70036 0x2abc38c404b8032 0x5ec1d08c7f15c2)) (q (w 0x1cea027c0150032 0xc5c07e845101ee 0x1c7a02bc0d102fe 0x17dc12280570202) (w 0x181c012835b1256 0x19fc027855b07fe 0x12c05586d305c6 0x15e00a8019006e))) (q (q (w 0x1c8a03ec9bb0029 0x8bc3934089804a 0x1c7c2e1810d0e26 0x1f404480570e5e) (w 0x12c02782e30cfe 0x12c2e08037002a 0x107201bc015006e 0x5403f8ae118fe)) (q (w 0x106c03c404b82de 0x5bc00a80190096 0x10a025c03700fe 0x18c59886751a96) (w 0x641d08015004a 0x17040258037008e 0x23c03700fe 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139539913039618263),(3,98967590600839),(5,98967590600871),(6,98967590600851),(7,657604719695413264),(10,1523870),(11,8855423557510714409072),(12,1966266),(13,14564114547),(14,1139539913039519858),(15,14161666199),(17,963884132261617799),(18,1695930),(19,129204898291758),(20,1085480763048337439),(22,1085454381883727902),(23,6752269527285920596103),(24,7969898747490334834823),(25,6899793932026177134622),(26,9335133493863080239249),(27,12483190816),(28,138552357650448),(30,594265928653962824376141266991),(31,113810192080989),(32,14698537099),(33,846820508149536190439751344150),(35,12483534963),(36,139103053217825),(38,990905728079470625),(42,132501755633694),(44,1085481321864765486),(45,86871687438366),(46,8080646800015957287110),(47,1139532212364083233),(48,8486434630092149047342),(49,704545),(50,139100771770541),(54,309515234700982517364443725830),(57,990912328840200306),(59,8855491124144945102947),(61,14698094737),(63,1490977),(65,139102113742881),(66,57493857411620293063866376159171895322),(67,111834936455214295537082418),(71,307043890308155357140560953378),(77,15503450158),(79,1085481319917690911),(80,120410349158558),(82,103366643605651),(83,131951261278320),(84,134702389682331),(85,413),(91,1491101),(92,7969952806079227412616),(93,465519862336850895076083253388),(94,11409866798),(98,14698143901),(99,139102046830623),(101,14228750536),(102,7933045819780329840787),(103,563013182924087356),(105,16174932039),(106,71032878224376474190790702),(107,85771570913311),(109,4612203994514123972650),(111,113260301246494),(114,16980353224),(116,60149737269758787654810196241998233606),(117,16980033569),(118,14228791503),(119,14564384972),(120,13893025949),(122,1139513520800637081),(124,918818446690648200),(126,16174973137),(130,166042362306595),(132,16980033681),(133,409845160357314579),(134,14362820694),(135,37783175096029308653264927),(136,66194370739048437453832234),(137,1630431714076123171),(142,13892821145),(147,91280651690958685013925930),(156,14564294809),(159,1139527816330846322),(160,990912328974688403),(161,120410617634973),(164,121508719665298),(165,1035930730847363118),(169,68727195140188),(170,100616656707630),(171,129205167022126),(172,100616522227758),(174,104584701379487241093767187),(176,83572547788847),(177,132505916833952),(178,7708226811039760817527933022953506),(179,12215132319),(185,127004801294382),(187,76473450475231547062075507),(190,64684246689392452439253131),(193,132503030800430),(194,1053936882281431087),(198,1139529467209310408),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,222108060057634),(207,92918531571846),(208,95117554827398),(209,99515601338502),(212,1135039612953870543),(213,8670811987840976789619),(214,16979796113),(215,120410416431258),(216,98968060395688),(218,1139531664017686696),(219,102815813951534),(221,127004935774254),(223,97318121644078),(225,97318390079534),(226,132505849290905),(227,97318256042030),(228,113809922727967),(229,102816149495854),(230,76473450479735144071774323),(231,15637749806),(233,12684992558),(234,129205167063086),(237,131953543487632),(238,933921),(240,11409891374),(242,10671562899),(243,9774940824157369249809953751065154881345405730826),(245,1135033560404377661),(246,102815948431406),(247,132505916866772),(248,129204227285038),(249,1085496718383587543),(252,1085495618804785198),(253,111230030877612750159036477),(255,1666451723256750181),(256,70730241085224981237751855),(257,1035927981262946350),(259,916151799441246122774821748752),(264,1135039057962623004),(265,6899902023371278147630),(267,121510733422799),(268,9298240006267967348906),(270,1053968768856645731),(272,76171219024837536172474524),(274,765704855117422638),(278,1139523966026850351),(284,71032730812578761746235438),(285,9002857887514409975854),(286,5755947164180304060476),(287,11812552750),(288,129205166981166),(298,61057653792546199937327150),(299,132503030833198),(300,824256599015088174),(301,96767157788718),(302,132503030603822),(305,96768365748270),(306,8855473096556791848992),(307,846779545893888046),(312,168229171781650),(313,513465336524537874),(316,102816485367922),(317,1085468126920122414),(318,102816619585650),(319,6936818045460759494702),(320,819754100241612915),(322,1761313),(323,132502560841774),(324,626468388938625793089275478063),(326,71031291808886434852552750),(330,132502292406318),(334,517964540790104090),(335,96768433111086),(336,9335137998015282405491),(337,6899875003423855263790),(339,6936818037214422122542),(340,93469628833838),(345,14942218502769077272586),(355,911196413097004634485182177310),(356,11812519982),(357,129205167005742),(358,102815948292142),(366,8633918497493259206703),(368,76472675612894111827583091),(369,428),(370,132505379938511),(371,129205166882862),(372,70729060223369592003510319),(373,70730646913613844368941103),(374,98967590600750),(376,581900130816564151433211117614),(377,175925887369248),(380,517973337956999210),(382,842273747646120104),(388,98967590625448),(389,986407629835854027),(392,896306371617738378730550288463),(393,1058448728715903022),(396,76473192009125537338515503),(399,1085494517682487497),(401,8560329705973458714759),(402,8633923006042299793455),(405,1058470170803527726),(408,85772108693537),(410,1080966727187955758),(411,1062978719843835950),(412,9335137998015013806126),(413,409868250168680467),(414,120407127719969),(415,4612167953620597448730),(416,14315236406130769149984),(417,132506654679086),(420,14832853192),(422,5111746641952959591896167779786782),(424,579421831557904821954267439135),(425,13356528203333641265250),(426,1058470171138678830),(427,132502493650990),(428,1085494515199189038),(429,9335137998015014060238),(430,104581381537563355269226527),(433,76473450479729094610018351),(437,127005002620974),(438,7896138809286270738478),(443,851283145722650670),(444,1892466),(449,65893357062023359596052636),(450,103371201042077302919839766),(454,139102717730961),(455,139104395919520),(457,1139543212715114672),(459,1080943079433035808),(461,139102650622097),(462,9335106464570614079602),(463,8080516178031825715357),(464,16174522521),(465,16107331696),(470,347),(471,1085466478256726062),(472,70730646931628243549503534),(473,13892788369),(474,981871590655082529),(475,139102113751193),(476,17594266632214),(477,579425459663894030720105799722),(479,9335092947174058016883),(482,9298240006267967332398),(483,120407261946010),(485,1139513521672708142),(486,1058448726903808046),(487,120410349158431),(488,1085497817961938990),(490,9334894760748007702574),(492,842267148361449518),(493,132503701921838),(496,6936818029516498550830),(497,1053962173465280683),(499,12765664863547799822362),(502,120410819158130),(504,1058472368484212782),(506,120410684416114),(507,1085484072120484009),(508,8671005645374336581678),(509,1135037413930541228),(510,129206845038727),(511,432),(512,139102919475354),(513,11140472878),(514,12683968544),(516,9335137985368885264541),(518,120409073909917),(519,119860660248666),(521,1085495618737660072),(522,7261682063566961941832633420562511),(523,120960776306895),(525,132501889753134),(529,12215115930),(530,9297978731511298220092),(531,1139539362612633714),(532,1085488470704095408),(533,1139537714150506703),(534,1085454381883719713),(536,118761148645533),(540,1085488470905446604),(548,114363102093451),(558,126458199982195),(560,139102113734801),(561,1558296054712582170),(562,1558295504352788506),(568,68722698223645),(574,9335115480016474161266),(585,1139543211574403187),(593,1139543212312625357),(595,7018560508610361091499881717309471),(596,12765628834750780792858),(599,8855491084563197567006),(603,927828394455941254),(604,9335043393282626437235),(606,113261912768656),(610,932331994821558305),(614,15705333875),(615,9335115471219240435867),(616,15705358563),(618,86871620321313),(619,420),(620,563013181917323351),(625,4575283464424082759714),(627,76471457997162163891142791),(629,416),(633,424),(639,124807925784691),(640,16174727325),(645,1824012830639841356),(648,9298244509318174343337),(652,1499250),(653,131957033337000),(655,134704470073458),(656,1099002567986659442),(659,842271545871089778),(660,58830449360938),(661,14564294838),(662,15235178610),(664,1085496717511073962),(678,14161436786),(680,72544293987523164351414387),(682,16443400306),(683,1103499570611110003),(684,71031291804385585078034547),(685,15436898419),(686,1080994218401956012),(687,50031738830877),(696,1058470170803527819),(705,1761439),(709,1139542662825287794),(711,1139540462862499955),(712,579422437386274564424498511987),(715,68312389427989571186147442),(716,1139540462862540915),(721,1139543209493766259),(725,1139540460714754163),(726,76473413581726354863652979),(728,138554908549235),(731,130307833176253),(732,17531121683048928624328710),(733,114857250986236469561704508),(734,1067473522573025395),(738,517972787932479526),(739,63779392733266),(741,851280397144834163),(749,139104395829363),(752,63779258556504),(753,842273747041992818),(761,68727195009084),(762,1035945575932575878),(763,4026925088),(764,15235178663),(769,579422134970316159343226077299),(772,9298001285247925452954),(773,1135039612953878729),(774,62129319837744),(775,50583642456090),(777,6936818044912748806259),(778,102815075917963),(779,596757829582484924594896044208),(786,1103481976277581939),(788,7018293144695921463842028973703194),(791,3547439),(792,7505070978810781986970028349177906),(793,6899902032168378056819),(794,3186995),(796,9298240006262598221958),(797,117277610869219154427379729),(799,1053941280395296874),(802,486447589735653418),(805,3948067152569081397327),(806,70730646661362233630933022),(807,3547457),(809,63779392602162),(811,9334894774494520754291),(813,8634004068082115108906),(818,562999986703556637),(820,950359589014364275),(821,711649014735487006),(824,11878760480),(826,3514711),(830,9335137989766931775669),(831,3514715),(832,1139543212648317130),(833,1035908187906162790),(835,819734304602423328),(836,1080944184179867760),(838,70730646877534465519370282),(841,3449191),(845,842260551895662620),(846,842273747041992855),(847,3416427),(849,3481963),(850,132506990485703),(852,1053922586415644778),(861,3449203),(865,13208386732862775025702),(874,132506722099376),(880,2332724719933924086383570313297926),(908,83572682735750),(959,100065357152390),(964,927821796849270862),(968,981883686357368922),(978,138550679412765),(980,1135006073687965820),(984,1053957225595887754),(1056,86871888822305),(1067,1134992876326101023),(1079,1693417239149863000),(1086,3481959),(1090,534850549461060152197859377286),(1093,139104395845792),(1094,113261912768559),(1104,87971601784967),(1111,118209782210714),(1120,1139513522008596634),(1122,963850593868234838),(1127,1022419930287661190),(1130,1134987379708313724),(1138,86871888756769),(1139,8892258482369363951663),(1141,8634058098081557733406),(1143,62126433886240),(1157,842260551895662682),(1159,102815008735371),(1165,98967590600856),(1166,118211460325577),(1171,1135037413930401981),(1173,138550948626493),(1178,8486430102296889712670),(1179,8633787858466026315806),(1188,32989308665882),(1189,127007553347719),(1190,596758434119240261596547211430),(1191,118211460325511),(1194,10671571097),(1199,120407261962379),(1201,1134993975368638494),(1204,1761394),(1209,1666400589322010674),(1212,986406529787338887),(1214,10671570967),(1215,100615985512595),(1218,129207784136843),(1220,1139543212648317098),(1225,1859767),(1231,76171219020333934464827560),(1241,132505044328583),(1243,10738180177),(1246,1135020363647705166),(1248,132505916866767),(1252,131951059410991),(1262,9298194903193631940710),(1273,119310971953353),(1275,9298244509318241714383),(1277,12618036865013211848726),(1279,117661502800024),(1293,10671571089),(1295,139104597270716),(1296,100065222189087),(1299,1657386792527913007),(1302,8634067138824709456076),(1307,9298244509318241820880),(1308,1139540460647653546),(1317,9335151511563212128460),(1320,130305953980587),(1325,10671570977),(1330,10671562887),(1331,1139535512979595432),(1332,15906570445),(1336,1612350795918622790),(1337,11806479219253095694365),(1343,102816485294234),(1346,100616052662425),(1347,100615985356833),(1351,8634062628076712550547),(1357,120410483581133),(1360,9298244509318241714380),(1366,109412145684615),(1368,104576695564619044209549341),(1369,927827288299634705),(1378,132506990485680),(1387,1139544860908806301),(1392,100616052662407),(1396,213858098929670),(1398,103367400792108542871592982),(1402,981871590655615111),(1406,113261912653855),(1410,128108608487631),(1418,76171219020333935337275560),(1426,114363102470279),(1428,1139513522210095258),(1432,3506223),(1444,12550660253),(1445,1053962173465280650),(1449,1035945575932190859),(1450,842273196547989638),(1451,8670987648019868237962),(1459,103366643761299),(1461,1139545411805708496),(1472,927840490828922958),(1474,98416425255046),(1476,1080994218401956011),(1479,70730646931628243616350342),(1489,579422739617679909790434885779),(1497,1049465171377447046),(1498,1035947225669755014),(1502,129207784546474),(1504,113260302041135),(1505,1085496717980688557),(1519,9298244509318241452204),(1529,8634062630277010899082),(1533,103371644007166285533864018),(1536,9335151511563211866284),(1547,1135028616763613340),(1548,1135026966354985116),(1556,1080962878159519856),(1557,8892141388778314014750),(1561,824252750724546698),(1567,131957033410728),(1570,9298212975317508284491),(1574,9298244509318241558704),(1575,132504641339545),(1577,1053962173465305226),(1586,87421443252359),(1588,13208386729564038815782),(1596,9298194954321929101383),(1600,70730646931632093517660294),(1609,114363102445643),(1612,120960239345863),(1622,1135024761694216278),(1625,1035945026109628550),(1626,8043492070650799120522),(1630,139104060399804),(1634,124806650757288),(1639,856725237389638863760793460762),(1641,65893947393870761792094364),(1655,1035926881885814886),(1661,9334903784441547784225),(1670,9298240005716868702286),(1678,1053969871657287846),(1680,1085496716705767594),(1687,8634058125025498710151),(1690,14698537165),(1700,10671595670),(1702,986388934446801043),(1713,132505916399761),(1719,963884682889658520),(1725,963884683359420568),(1731,842273747645841542),(1741,8671005662968670707846),(1744,9335137990317962666160),(1748,856725236946700783730016108570),(1749,109412029908202684592807978),(1752,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc0b78a850029 0x257c46a404b806e 0x24ac60c85f31a9a 0xf4c23c80491ade) (w 0x1fc142816f1ac6 0x5402583310032 0x1fa023c047006e 0xdc0238015150e)) (q (w 0x213c63c85c4806f 0x71438e40479092 0x43200ac0150032 0x25a4048809913f6) (w 0x252433a820904e6 0x157c08382e30bee 0x1cfc16180150f9a 0x1f3c3e487d3016e))) (q (q (w 0x146401b80250f8a 0x77401b8379006e 0x6614d8015806e 0x182012c3f90029) (w 0x146400a815706ca 0x541b2832b0ab6 0x1261738014806f 0x163a025c6251801)) (q (w 0x25e41d4855108d6 0x16b40cb85af064e 0x7b4157812f1802 0x2fca027c015036e) (w 0x29fc15e82130cd2 0x36c3bb4057802a 0x1f6264884880f3 0x52044c2750029)))) (q (q (q (w 0x9e400a408b84ee 0x2c616980148147 0x52059c2d10029 0x55c00a40b583fa) (w 0x366293801481a3 0x52070c1310029 0x48c00a40e3825e 0x3de096801481cf)) (q (w 0x5207dc1290029 0xab400a41018562 0x43608f8014820f 0x5208ac1170029) (w 0x46c00a4117824a 0x46e15a80148233 0x5208fc2b90029 0xadc00a41218576))) (q (q (w 0x49616c80148247 0x9c2094c2bd0029 0x9f400a412b8032 0x4be0f68014825b) (w 0x52098c1b70029 0xb5c00a41338556 0x4ee16a8014826f 0x5209ec2af0029)) (q (w 0x72c00a41479216 0x53e5aa8014829b 0x520a8cb490029 0x84c00a415796ce) (w 0x5e600c85b882bf 0x520c7c6150029 0x8ec00a41a58472 0x6e61208014836f))))) (q (q (q (q (w 0x520dec2cd0029 0x95400a41c585fa 0x74666980148397 0x520eccb290029) (w 0x9fc00a41dd84ce 0x78e144801483bf 0x520f4c28d0029 0x1a6c00a41ed921e)) (q (w 0x7de467801483eb 0x520fec2a30029 0x182400a4205854e 0x83616e80148413) (w 0x52109c2e90029 0x178c00a42158ae2 0x8a61c180148437 0x52115c6130029))) (q (q (w 0xc4c00a422f85e2 0x8e65478014846f 0x5211dc69d0029 0xc6400a4241873e) (w 0x91e51c80148487 0x52126c3250029 0xcdc00a4253866a 0x97e19c801484ab)) (q (w 0x520eac1d50029 0x29400a42678596 0x9a62ac8014814b 0x52137c5510029) (w 0x299c00a41418282 0x9ce1bb801484e3 0x5213ac6330029 0x2f0c00a42778656)))) (q (q (q (w 0x9f62cb801484f3 0x5213fc6570029 0x19400a40338066 0xa0e206801480cb) (w 0x52144ccfb0029 0x52c00a428d95ae 0xa6e1e280148297 0x52011c0230029)) (q (w 0xf2c00a42a3879a 0xa9e53f8014854b 0x520f3c01903cd 0xf6400a42ab87aa) (w 0xabe1ed8014855b 0x52158c3e10029 0x361c00a41438286 0x3d607a8014856b))) (q (q (w 0x5215bc4e70029 0x6407441ab8356 0x5646080148033 0x1632074c1e105d9) (w 0x8760488093043a 0x6f615381bd01d1 0xab406c83f504f9 0xa9e0df826284fb)) (q (w 0x17da15cc5c30045 0x368423a42bb8806 0x124c18483710306 0xaf609880d10162) (w 0x32a160c3570611 0xb0e17289b31536 0x1c1f6851f0a41 0x9ca003c3570586)))))) (q (q (q (q (q (w 0x46c09482bf0ce2 0xb0e32782f284e7 0x28c162c3af047d 0x22c2d642cb84e6) (w 0xb22168c133059b 0x10943eb42d39a5e 0x1f4c06d87da85ab 0xb664b48c8085af)) (q (w 0x4dc07442db85a6 0x36ac3e442dd8162 0x2032172c7d30f9a 0xb9e422882b1b56) (w 0x46a174c9850349 0x20aa177c1570096 0x3ca178c803082a 0x57c0d240f38546))) (q (q (w 0xa8c0fb42f585d2 0xcec00c41f7996a 0xbde686868c8033 0x3442a4824701d1) (w 0xbd62ad82f485f7 0x102217ec0b101d1 0x494155813f1366 0x2f7c0e7899e827f)) (q (w 0x62181c2450557 0x21244278c450992 0x6603784f30d46 0x772183c2b91901) (w 0x3202006c00d026e 0x160c0a58b4b155a 0x4dc15180d4826f 0x51c19f878881ab)))) (q (q (q (w 0x45c07d80ff03ea 0x35606a816a826f 0x904059813b0611 0x7760988c3282d7) (w 0x50410b891d0691 0x50610182ad08ba 0xe9c02e821708e5 0x11740d7830b064e)) (q (w 0xfcc5f9405d8282 0x15a0a0c0d1055a 0x11740af81410092 0xb8423a405780ba) (w 0x25cc03e4141891a 0xafc091826d0222 0x5040eb87d505aa 0x135c35d83d707d2))) (q (q (w 0x9d4068860317e6 0x15c002805d02be 0xd3c0e3802a80fb 0xd241fd8a37158a) (w 0x10dc03e80fd03de 0x504097843b0866 0x3443018bf307d2 0x15c002827502be)) (q (w 0x2c94065402b80ba 0x1224039405781da 0x9f469a805680bb 0x10401b81bd09a2) (w 0x4c413e405d80ba 0x12426881bd00e7 0x1ec425d407d8056 0xc438e40fd88ea))))) (q (q (q (q (w 0x19d45fd844104b6 0x52433887cb05c6 0x2fec22080fd0692 0x48c15f82e30cea) (w 0xc5f983d7000a 0x1744b487cb0092 0x2fcc2a6802b00fa 0x174024807d0006)) (q (w 0x4cc05740038056 0x9bc52585eb0832 0x10f421a8417060a 0x314c1f180e5086e) (w 0xc024845d0262 0xc609985ac8057 0x10e41d3831d01c9 0xf8a02ec3c10bb6))) (q (q (w 0x17401582ad064e 0xae001804908ba 0xafc03ec1090d0d 0xe8c16881098246) (w 0x1c7419680cc8223 0x60c1fb830107d6 0x11742ed81d90612 0x12409782ad0222)) (q (w 0x10fc65983f6819b 0x2b45c28309075e 0x117407780cd0116 0x12415681110bb6) (w 0x1f5a066c131025e 0x172c02540ef8212 0x76416040ef81de 0xeec3ea4109825e)))) (q (q (q (w 0x172c31285e70a6a 0x33400280ef0212 0x75c00180490056 0x1e43b8402b825e) (w 0x36c41440798ede 0x1f52066c827105e 0x75c15683a305ae 0x1d7a06dc0490056)) (q (w 0xf8c19387cb06ba 0x124171867f01b6 0x1240d4802b0006 0x36ac4ee40db8056) (w 0x336066882a81df 0x1f541dd80ef05cd 0x1a8c0eb82f7019a 0x1da2077c04909e6))) (q (q (w 0x1dbc3b887651b56 0x11c46d5882e8213 0xe843e4873f03d6 0x1a8c38e85f70faa) (w 0x36c077830309e6 0x1240eb812f0056 0xb6a015c1bd0006 0x196a06dc13101a2)) (q (w 0xc06d40ef8396 0xafc16140db8056 0x15c07283870bd6 0x9146298c81074a) (w 0x4c400183ff01b6 0x25a406884270b16 0x1f41d140db8056 0x44615882ad057e))))))) (q (q (q (q (q (q (w 0x4420a0c0a303b1 0xac0a0830904c6 0x6fc57e4111825e 0xc2406d875f0222) (w 0x36e097802b0282 0x344098802b05b1 0xb3c17941118006 0x52605b873f0fb6)) (q (w 0x444169815f848a 0x36c05586470262 0x1f6a088c0d10006 0x75c3eb87cd01de) (w 0xc088837501b6 0x191206dc13101a2 0x1ddc3b28769095e 0x144c30b40ef8ee2))) (q (q (w 0x31c3af41118daa 0x50418481830222 0x25a409780d10006 0x812001c02b01b6) (w 0xaac1228183080a 0x34409780db0006 0x2ac43e440038056 0x2dc3ea873f0fb6)) (q (w 0xc0de402b8f9a 0x13c2de826e8007 0x4f4068848d0bd6 0x1f5416b87d6809f) (w 0x1e603c8772818f 0x75c001804f018d 0x10d40c6404f81a2 0x4c40688b4b18a6)))) (q (q (q (w 0x30042d685af08ba 0x344001813d025e 0x344063404f809e 0x6a2027c04f03ae) (w 0x13c22e805d80ba 0x6c534404f81a2 0x31c24685eb04de 0x191c0af82aa818f)) (q (w 0x11740bb80db8156 0x4f409781d7018e 0x446068804f0006 0x1a8c08882e50fa9) (w 0x75c068804f09e6 0x204133826a809f 0x117400084bb097e 0x156c12a822304be))) (q (q (w 0x11740f984ba8003 0x414d83d10aea 0x14cc12a823f08d6 0x1f43eb40018ab6) (w 0x20617e811a80fb 0x38c152848d0972 0x1f52088c003009e 0x5de15f814185aa)) (q (w 0x1140bc820b0281 0x8740098177018e 0x135c35d80ff0772 0xc088804f0002) (w 0xabc06d40c78ebe 0xc0008111018e 0x11841354001809e 0x940f081d515ea))))) (q (q (q (q (w 0x31e2ad829b054a 0xf0422e894f0405 0x13c00183b1018e 0xafc03e40c78002) (w 0xbd402782a505de 0xaa03ec001018e 0x31c17a82e30cfe 0x1f63af807d0002)) (q (w 0x79a06dc28715f9 0xf741f2820f008a 0x24dc23285230702 0x1da447581091b52) (w 0x1dac3b787710eca 0x19fc351807d01b6 0x31c17a82e309e6 0xc07f804f0002))) (q (q (w 0x2a424f828c8003 0xb740ab811b026a 0x34401b814b0006 0xd8409c80b8808b) (w 0x1c7401083fd05da 0x78403081b903a6 0xa6c0fb80d1004a 0xdc0a58003008a)) (q (w 0x13c296811a809f 0x11414d80d10002 0x270460b803a808b 0x32d40c5813901f2) (w 0x2cc1458af50442 0x3a40c180a30236 0xbec6908059047e 0x34401b8045055e)))) (q (q (q (w 0xee0a580010006 0x123469a8b890bd5 0x2dc57a8c80808b 0x25a4022804f8296) (w 0x57c1314045827a 0xfb4290851f0612 0x38c69a82ad00ae 0xffc327812f09a2)) (q (w 0x401d80450202 0x25a402740458006 0xec0018001008a 0x38c00382ac808b) (w 0x1a92003c101025e 0x4e419781b716d6 0x128c0c58af5026a 0x25a41e0888b027e))) (q (q (w 0xf0400383a70352 0xc09e804500b2 0xec268814b0002 0x32c4f9839c800f) (w 0x1162c58427091a 0x13e1ff864f0291 0x8fc69a8245008a 0xec401d80070002)) (q (w 0x1c16580070076 0x14ac25d40078002 0xb0c35a856d0756 0x46c0548a1e8077) (w 0x11415f803a808b 0x743eb847d0a6a 0x8fc1228001091a 0x3ca00ec00301a2)))))) (q (q (q (q (q (w 0x6e4010871d0312 0x87c16f81db0516 0x7c40df81b08077 0xec08d80a315fa) (w 0x7431c875f01a2 0x39c07080e3047e 0x1c06880010006 0x46c1338270803b)) (q (w 0xba406880010a5a 0x760038003003a 0x740ea8245009d 0x130409c818a803b) (w 0x95423585750976 0x97429880e70a66 0x6e201dc0d1047e 0x3e438e40218042))) (q (q (w 0x46c151828b0042 0xec296819b198a 0x38c11f85310306 0xabc068800301c2) (w 0x92010c001003a 0x60c66280b315ea 0xba429681d50236 0x34400e82af0042)) (q (w 0x600380010006 0xe3af8007079d 0x2bf438e81ad0055 0x1d7c00ec2e30cfe) (w 0x1fc00080070006 0x4742598d7a8003 0xa140b7804d0862 0x1e08788488007)))) (q (q (q (w 0x5bc20d842d09a9 0x96073833c8043 0x3d4092803509a9 0xcc163403582de) (w 0xd343b240338ede 0x1c421403b8ede 0x1e06682f715da 0x108a022c97d0085)) (q (w 0x352026c00101ee 0x13e026800102ce 0x6e42fc84050235 0xfc40d2823f048a) (w 0x136027804d01a2 0x192a02bc4230001 0x1e2434184a9136e 0x5fc45081470d52))) (q (q (w 0x3ec07f85830f96 0x19fc38e8001022e 0x15c027804d05c6 0xc443d4400180fe) (w 0x33bc31f8c291702 0x55414c404d8f22 0x4940588cb50452 0x2212027c0d10236)) (q (w 0x4d425d809d182e 0x47409c83b3196a 0x2cc48d40578782 0x1640c5822080b3) (w 0xa6c13d8057050e 0x7a408d8227009e 0x9545de8355056a 0x9c01b85190ab6))))) (q (q (q (q (w 0x12da01bc0d10002 0x9c027c0e301c2 0x9e02480370002 0x9c174855b0a31) (w 0x9e02480370002 0x50c0aa801f0531 0x10415a81df02d6 0x163a00fc0010572)) (q (w 0xde246840107de 0x6bc1d38ba31931 0x2bc1f780ed0196 0xad409482ad1a6a) (w 0xae40ef828b0082 0xa5c16440498002 0x17dc12280010092 0x77c15f80370412))) (q (q (w 0x4a41568d351712 0x146415c8041056a 0x7e013801f0002 0x1e40b783c70391) (w 0x34d45c48037003e 0xad409481d7055a 0x146415c80270082 0x5345c7401f8002)) (q (w 0x77c15f85f7048a 0x400f80270572 0xcc00181c8803f 0x9c00f80ab0d56) (w 0xfbc0c183f6803f 0x6a420080b1001a 0xad40948d35055a 0x415c804103be)))) (q (q (q (w 0x402e8518801b 0x415c81311902 0x1260e28128806f 0x9ec209857f04ae) (w 0xf04000800d006e 0x2006c027003e 0x16642aa401f8b86 0x11d407e8a510bca)) (q (w 0x1660988bf3091a 0x1ec38880cf0e15 0xd2422a80fc80bb 0x16ec2f9804680c3) (w 0x18417f859108f2 0x94414c81b300ba 0x2ac36982530bee 0xfbc11c82b5003e))) (q (q (w 0xafc0988bf3055a 0x1cc02c800103be 0xa0c19e404789a2 0x34023805982de) (w 0x180c28c4047804e 0x40988047000a 0x6f4013800d003e 0x224018812c800b)) (q (w 0xa240d680d6808f 0x1a8c08482bb00bb 0xc240aa851909e6 0x48c0ec8015057e) (w 0x9c0068001008e 0x5609781d7000a 0x17dc12782b30339 0x1a8c089825300de)))))))) (q (q (q (q (q (q (q (w 0x75c06682f709e6 0x56c0034047857e 0x1e171867500c6 0x1aec0ff81d7008e) (w 0xaea023c51909ae 0x574156806302b2 0x48c15f8047011a 0x19fc33a82f7019a)) (q (w 0x428c81d705c6 0x1861038700808f 0xea037c1590329 0x5400f8519008e) (w 0x9c000800d000a 0xad41538060808f 0x1a4023826d038a 0xec17b84d70d76))) (q (q (w 0x4c400a801f0a32 0x9c00681d7025e 0xca00ac0050002 0x11e092802700ba) (w 0x55402382a90bed 0x47c09482bf038a 0x5405586ab00ca 0x70c0e240478002)) (q (w 0x56415a405d837e 0x18402e814d053e 0x4a4136863100d2 0x1aec02385c30076) (w 0x1400a821b09ae 0x160008027001a 0xaea006c0650091 0x48c18482bf02aa)))) (q (q (q (w 0xad200ac12f03b2 0x8400a81c506ae 0x4c40978001000a 0x5540e3899e802b) (w 0xafc0914047825e 0xebc15540498576 0x5402380490112 0x40028021025e)) (q (w 0x91458a4015804e 0xb12024c2bf0bee 0x124090805d8112 0x9c00a827b001a) (w 0x1600080050042 0x15742e185bd0a31 0x4bc0138001197a 0x2e3a006c005027a))) (q (q (w 0x4c401380010572 0xd41dc4015801a 0xd607f80bf196a 0xccc400878b0dc1) (w 0x3941f384630c1e 0x186171867f08f2 0x29a442184410bc1 0x1a629a855d0776)) (q (w 0x17a009c0130771 0x17ac030801303fa 0xa640ac81c700d2 0x170c17881ff006a) (w 0x1a8c35d80150212 0x3fc27984d710fa 0x94c080813103ae 0x9c600859f0002))))) (q (q (q (q (w 0x34002813d025e 0xa62006c0010a32 0xd61dc8015817e 0x38c1568159004a) (w 0x1e4002810101fe 0x9c00081d7001a 0x9c183800080bf 0xb3c11e40618262)) (q (w 0x56414c40698422 0x640348119055a 0x1c1dc8013017e 0x33400f806105ee) (w 0x75c07f807900be 0x412980050202 0x428c800d004e 0x155c15c8a2c800f))) (q (q (w 0x38c2468a1f055a 0x1409e80270002 0x16bc2ef8428801b 0xab41c9809d051e) (w 0x5540ac81c70016 0x4241dc80bf0532 0x3401b84f30d46 0x75c07f80270bb6)) (q (w 0x8409e8101025e 0x1400385c30a32 0x2ba431d400d8002 0x1dc437882cf0b8a) (w 0x1cdc3b38777126a 0xd43ac876b0ede 0xae414a83ff0c9e 0x39c07182ad0022)))) (q (q (q (w 0x1464010810101fe 0x3402380050b86 0x460008027000e 0x4401b80350075) (w 0x14642e1800d008e 0x9c08080070042 0x1e00280ff0002 0x9ca006c1a301d1)) (q (w 0x41c2d64011800e 0x1c00280810112 0x14640008065004e 0x9400840138002) (w 0xdb46404019800a 0x1415c8011050a 0x7e00c80270002 0x67c112802f09a9))) (q (q (w 0x514059813b009a 0x4640b780270002 0x84408d8005021a 0x7c008803302e2) (w 0x1aac00980070032 0x9c27986a30156 0x464b1864c800b 0x1400382930179)) (q (w 0x1600085190002 0xafc058800b0575 0x122005c0650236 0x9ec005811b04f6) (w 0x9c00380050042 0x1c002805d0002 0x77400040058002 0x2e0948007800a)))))) (q (q (q (q (q (w 0xad40f682910179 0x46d880070016 0x9641564007800a 0x1400381170202) (w 0x45c03780bd0002 0x14000800701f6 0x51c04288c48003 0x8443d28140800b)) (q (w 0xd1c0e7851a800f 0x5cc19483a70a06 0xc240dd82ba8017 0xafc097800103b2) (w 0x48c11b82bf0282 0x4a4000837900fe 0x69c61f8d1c8027 0xa040b983291296))) (q (q (w 0x660688001055a 0x6404580d10061 0x1a00cc12f0026 0x6600c80d101e2) (w 0x344099812f0095 0x344099812f059a 0x8601580ee803f 0xb8c33f85bf0c06)) (q (w 0x3440988019003e 0x96000801303ae 0x940568bf30041 0x64171867f003e) (w 0x344009813103ae 0x4e0de800106f2 0xca428181f9074d 0x13dc164401982e6)))) (q (q (q (w 0x2c1200fc0d1189a 0xd7c493894d0aee 0x34400081c7035e 0x4c06884cd003e) (w 0x13d44fb401f8002 0x48c00f83c107c6 0x41a1830903b2 0x22c097801301a2)) (q (w 0xd0c1848019055a 0x133409780130002 0x60c288401f81a2 0x42df86028043) (w 0x7ba012c0d10262 0xfbc30583490036 0x45f982bd004a 0x7c098812f0026))) (q (q (w 0xd0c184401b81a2 0x1f22013c12f03b2 0x16fc3e587db06a2 0x9c091875f0036) (w 0x400980d1003e 0x1cfc081833e8037 0x1f543ed87c90f9a 0x143c19140278ebe)) (q (w 0x22c156817301ca 0x41a18309036a 0x344266812f0026 0x1404009402b8036) (w 0xc240458025004e 0x7c00d802b0042 0x34409780130002 0x4e0008379037a))))) (q (q (q (q (w 0x30042d780ed077d 0x34409e812f0037 0xa7200fc0010026 0x7c00340218902) (w 0x400582ad0232 0x1e00980d1099a 0x8443ed80210f99 0x38c08c80070b5a)) (q (w 0x16fc3e5800b055a 0x4f409780ff0002 0x1e06884cd0026 0x16fc000400b8142) (w 0x7c66787ca803f 0xb8c33f800b0043 0x34400980ff000e 0x6414a84bc800f))) (q (q (w 0x407182ad02e6 0x1c06884cd0026 0x10ac18f867c8017 0x4c42ed83c106e6) (w 0x4bc1a18309027a 0x400380d10016 0x13d451b40258026 0x16c41474027874e)) (q (w 0x941e080271382 0x6418482ad013a 0x4f409780010686 0x34426680130202) (w 0x34400e8007800e 0xeb431440198016 0x42df87cb0032 0x2c068801301fe)))) (q (q (q (w 0x1e0008379000e 0x38c070819b04ed 0x494115400b86ca 0x46408681a30c72) (w 0x2f427f83a88033 0xbf200ec22f03a2 0x6400e802584fe 0x4c000836b0016)) (q (w 0x13f405e4027800e 0x6400e80270432 0x4c000836b0016 0x13c0094019800e) (w 0x64003800106d6 0xba427e81b8803b 0x4c00c801d004f 0xdac3bf40198002))) (q (q (w 0x407180e1003b 0x72015c0070026 0x50200ec119021a 0x16b2012c2bf004a) (w 0x64012827f0036 0x54a00dc001000e 0x1f6c3e685370902 0x6c10887d70faa)) (q (w 0x1c0098001003a 0x8200dc02b0032 0x19fc015801301fe 0x6600c801b05c6) (w 0x3200dc27f05f5 0xdac0d58119021a 0x30646b7400d8002 0xf0422480570316))))))) (q (q (q (q (q (q (w 0x2c690828706b2 0x1c000836b003e 0x4c00d800d0026 0x9a005c0070032) (w 0x4009800b0056 0x15d422481988017 0x2c4123811b02ae 0xdac13f823f01d2)) (q (w 0x13e44fb400d8002 0x341e080bd074e 0x400380190026 0x97425e400b8016) (w 0x2c0038019047e 0x42e0800106f2 0x17da000c0010136 0xdec2d582bf09c6))) (q (q (w 0x174417c85290a6a 0xeac6498528800f 0x29c43068235061a 0x2e279887d0d86) (w 0x19c379870500d9 0x1a0409e84ce801b 0x4e1ad89890a92 0x288200cc88d0001)) (q (w 0x64000871d0766 0x1d400040198ebe 0x762e080188037 0x1c8a00fc5c30031) (w 0x86000801b045a 0x14fc2a0850b0339 0x20044de8a2710de 0x20244028811101a)))) (q (q (q (w 0x1aac362810500ea 0x841ff80ab0c5e 0x8600e8001003e 0x9601080df0001) (w 0x9e12680890b59 0x1b404b809512e5 0x135c35d83b900e2 0x24404986528057)) (q (w 0xbc038806c805f 0x7140ec40318056 0x7344738b810067 0x6c408801306b6) (w 0x156c012801904f2 0x23a01ac001003a 0x31a201bc2310466 0x1e00385c9046a))) (q (q (w 0x93413680890b12 0xdc2fb82bf0b46 0x1e1c408880b0992 0x1a4c35d801b1012) (w 0x9400c803509ae 0xc200dc01d0002 0x1d44028787137a 0x6e000801b0ba2)) (q (w 0x2f0413080331855 0x64009835b039a 0x156c13c80010036 0x1c52009c025003a) (w 0xb612486f1005a 0xb423880550e6d 0x401280130eee 0x1c32640138036))))) (q (q (q (q (w 0x168c126826d0112 0x1ddc01b85f7057e 0x1dc400c8759004a 0x4c26b8693126e) (w 0x6c00e876f0002 0x4ac31a8340800f 0x168400885c70132 0x4c49b80070ba2)) (q (w 0x1d643b5801d0ede 0x42a003c0010036 0xad410640118182 0x1b2009c0010082) (w 0x2084656802b005e 0xda410a401b80e2 0xbe0538688805b 0x75c0cb80a5024d))) (q (q (w 0x447782bf0236 0x18bc0178031856a 0xae42ad802d07fe 0x1040188016805f) (w 0x9e0328026802f 0xce38483b30e59 0x2e42784c90015 0x23bc42280371095)) (q (w 0x174401382bf05e6 0xffc31781050c9e 0xecc01e80ba806b 0x24000818700a6) (w 0x443814009821a 0xc2006c071001a 0x29cc108800d0012 0x6c15f80330016)))) (q (q (q (w 0x19c32788ef0496 0x170c0ff8105006a 0x18bc00b84d70d76 0x26000802f07fe) (w 0x20ac03b84d910a5 0x170c01a8009103a 0x41ff862f002e 0x64003801d005e)) (q (w 0x2600c80070572 0xac06080c300d9 0x21c3c5400b8036 0xe2006c1910326) (w 0x8c6cd400b8016 0x34033800a8023 0x170c00881ff0542 0x135c35d80090002))) (q (q (w 0x2e00c8007003a 0x38c1dc81950029 0x10400982b501fe 0x47c5a98134801b) (w 0x16dc24f82eb02ae 0xbfc4e082231542 0xcbc5da86d50af2 0x341e083a71766)) (q (w 0x74005801f0046 0x1c00c80010012 0x2e15c80308013 0x1cdc12484710eed) (w 0xecc1d086f106c6 0x2c3b983c10e2a 0x156c01683ff0c5e 0x240038001003a)))))) (q (q (q (q (q (w 0x38c335400b8032 0x258a006c0410026 0x1da41ef8587004e 0x170c3b38023001a) (w 0x24dc3b988ef057e 0x743b784d70d76 0x1c00080090016 0x13ac34f83530032)) (q (w 0x1dc400e876f126e 0x1e00380090016 0xa4010400980b2 0x1992005c0070002) (w 0xed442b821107be 0x2c041800900c6 0xfc253400d800e 0x19d40b784310882))) (q (q (w 0x131403182e30cfe 0x1c005800d081e 0xc42040098012 0x2c0048007013e) (w 0x210402d88e48007 0x1704001875e8013 0x1ddc4b181648017 0x2c3b780250106)) (q (w 0x1dcc05586ab0da6 0x1dac3ac800700c6 0x154004400b8006 0xe00180070016) (w 0xa003c19704e9 0x5f40b44009915e 0x664090400b82da 0x9a4003400d832e)))) (q (q (q (w 0x264c1ad40078006 0x56064871c8023 0x3c00682490809 0x14411d400d8002) (w 0xa007c5c10bea 0xc003816d002a 0xad40cb8128800f 0x5e11d816c802b)) (q (w 0x25fc0018015016a 0x5a003c003000e 0x1c9200ac0650402 0x19d42e08015008a) (w 0x56001800105c6 0x1cd4389816108e1 0x5a00dc0c5002f 0x6c02180bf1a92))) (q (q (w 0xb8c33a87250b82 0x1c744578a1b002a 0x560008003000e 0x90c0f1800f02d9) (w 0x1c7400480030002 0x1cd2007c007002a 0x34c4e4821108e2 0x63c05f817b070a)) (q (w 0x19d4009800d02da 0x24392800f05c6 0xc00a8a1b0e3a 0x1c744bf8001000e) (w 0x36c438e40078006 0xa003c003000e 0xc52d800712aa 0x68c16f811a800f))))) (q (q (q (q (w 0x3ec0cc81a1032e 0xc0038117022a 0x66c0cb8b568013 0x3dc08b800d81f6) (w 0x1c72007c003000e 0xc0c0800f15c2 0x1aac0fd8396801f 0x1c742e080110156)) (q (w 0x147407b80010ba2 0xc00381150662 0x3c1988017001e 0xc00381150002) (w 0x1aa409b88d4801f 0x1662008c11701f6 0xa7423c8d6304de 0x6044ff87cb0f9a))) (q (q (w 0x4c57080048027 0xe6c1c68b310cfe 0x3dc08b80fb01fe 0x604000800f000e) (w 0x2b8400440058006 0xc0c080050e3a 0x45c07d8718800b 0x18c2004c003000e)) (q (w 0x1bb414c826d00d6 0x170426b86bb0b86 0x2406e82b70382 0x3ec38e8065030a) (w 0x14000800f01ee 0x5a007c003000e 0x1400781150662 0x1600180070002)))) (q (q (q (w 0x2994001814f000d 0x5fc54280050006 0x32002c003000a 0xae4004400d81ee) (w 0x17ca004c0050e3a 0x45c46a8481059e 0x51c0fa80fb076e 0x14004817f1142)) (q (w 0x1464001c003000e 0x1e0018378800b 0x62002c0050e39 0x84a004c0030a32) (w 0x463280110016 0x2e14280050006 0xe3c072845102c5 0xedc0038265189e))) (q (q (w 0x14004817f0002 0x46c08a82de800f 0x65c0d081a30252 0x3e450818f01b2) (w 0x5fc0f28003000e 0x2aca003c0050012 0x3ac003401182ea 0x2c0068a1a8027)) (q (w 0x2e00281e518ca 0x40a880110df1 0x2400380130016 0x41db800e8003) (w 0x1400181e502fe 0x185190012 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h28 h32 h55 h59 h60 h61 h95 h96 h97 h112 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4103,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1071,(R u34 Z2119 34),Z3328⟩,⟨Z399,Z1285,Z2339,Z3745⟩,⟨Z621,(R u98 Z1736 98),(R u123 Z2640 123),Z3907⟩,⟨(R u112 Z812 112),(R u34 Z1922 34),(R Z2911 u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),Z2172,Z3495⟩,⟨(R u65 Z441 65),Z1455,Z2374,Z3805⟩,⟨Z653,Z1779,Z2719,(R Z3926 u12 12)⟩,⟨(R u82 Z902 82),(R (R Z2006 u71 71) u111 111),(R u60 Z2966 60),Z4010⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2223,Z3595⟩,⟨Z525,(R u32 Z1502 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3847⟩,⟨Z700,(R u98 Z1827 98),Z2768,Z3945⟩,⟨Z951,(R u112 Z2045 112),(R u127 (R u123 Z3062 123) 127),Z4031⟩⟩,⟨⟨(R u7 Z302 7),Z1227,(R Z2299 u61 61),Z3684⟩,⟨Z557,(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨Z747,Z1881,Z2805,Z3965⟩,⟨Z1038,Z2077,Z3222,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R u98 Z2148 98),Z3341⟩,⟨(R Z403 u71 71),(R u82 Z1323 82),(R u112 Z2356 112),Z3771⟩,⟨Z630,(R u98 Z1742 98),(R u60 Z2655 60),Z3912⟩,⟨(R u112 Z821 112),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R Z2191 u59 59),Z3521⟩,⟨(R u65 Z449 65),(R Z1473 u61 61),(R u63 Z2396 63),Z3823⟩,⟨Z658,Z1791,(R (R Z2726 u55 55) u61 61),(R Z3932 u12 12)⟩,⟨(R u82 Z909 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2990 u26 26),Z4016⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1190 32),Z2253,Z3615⟩,⟨Z539,Z1510,Z2499,Z3860⟩,⟨Z716,(R u98 Z1838 98),Z2781,Z3951⟩,⟨Z966,(R u112 Z2052 112),(R u60 (R u28 Z3086 28) 60),(R Z4038 u27 27)⟩⟩,⟨⟨(R u7 Z309 7),(R Z1233 u96 96),Z2309,Z3697⟩,⟨Z562,(R u63 Z1569 63),Z2594,Z3885⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1894,(R (R Z2880 u55 55) u64 64),Z3971⟩,⟨Z1046,Z2091,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,(R u18 Z1087 18),(R u98 Z2157 98),Z3458⟩,⟨(R u1 Z420 1),Z1381,Z2361,Z3786⟩,⟨Z634,Z1752,Z2680,Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R u123 Z2941 123),Z3998⟩⟩,⟨⟨⟨Z176,Z4141,Z176,Z176⟩,(R u7 Z1132 7),Z2198,Z3546⟩,⟨Z486,Z1490,(R u63 Z2402 63),Z3829⟩,⟨Z664,(R Z1798 u97 97),(R (R Z2750 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,(R Z3012 u124 124),Z4022⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1202 32),(R u112 Z2262 112),Z3620⟩,⟨Z544,Z1532,(R Z2537 u97 97),Z3868⟩,⟨Z721,Z1850,Z2788,Z3956⟩,⟨(R u82 Z1008 82),Z2056,Z3177,(R Z4043 u27 27)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1256 u26 26) u27 27),(R Z2324 u111 111),Z3719⟩,⟨Z600,(R u32 (R u28 Z1623 28) 32),(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨(R u32 Z780 32),(R Z1901 u97 97),(R Z2885 u64 64),Z3976⟩,⟨Z1053,Z2102,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R u98 Z2163 98),Z3488⟩,⟨(R u1 Z426 1),(R (R Z1388 u92 92) u95 95),(R u112 Z2368 112),Z3793⟩,⟨Z648,Z1765,(R Z2697 u124 124),(R Z3921 u12 12)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u7 Z1971 7),(R u123 Z2953 123),Z4006⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4146,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1156,Z2211,Z3560⟩,⟨Z501,(R (R Z1497 u95 95) u125 125),(R u112 Z2479 112),Z3835⟩,⟨Z670,(R u34 Z1802 34),Z2756,Z3941⟩,⟨(R (R Z941 u20 20) u27 27),Z2041,(R u127 (R u123 Z3055 123) 127),Z4027⟩⟩,⟨⟨Z288,Z1214,Z2277,Z3639⟩,⟨Z550,Z1536,(R u34 (R u18 Z2551 18) 34),Z3877⟩,⟨(R u7 Z726 7),Z1867,Z2800,Z3961⟩,⟨Z1025,Z2065,(R (R Z3199 u61 61) u64 64),(R Z4047 u27 27)⟩⟩,⟨⟨Z353,Z1268,Z2329,Z3735⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1668 1) 34),Z2630,(R Z3901 u27 27)⟩,⟨Z805,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3981⟩,⟨Z1064,(R Z2114 u97 97),Z3321,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,(R u34 Z2122 34),Z3335⟩,⟨(R Z400 u71 71),Z1286,Z2348,Z3756⟩,⟨Z622,(R u98 Z1737 98),(R Z2643 u119 119),Z3908⟩,⟨Z814,(R u98 Z1932 98),Z2912,Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),Z2175,Z3496⟩,⟨(R u65 Z443 65),(R Z1469 u61 61),Z2375,Z3806⟩,⟨Z654,Z1782,(R (R Z2721 u55 55) u61 61),(R Z3928 u12 12)⟩,⟨(R u82 Z903 82),(R (R Z2007 u71 71) u119 119),(R u60 Z2968 60),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4153,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u60 Z2226 60),Z3596⟩,⟨Z530,(R u32 Z1503 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3854⟩,⟨Z701,(R u98 Z1828 98),Z2776,Z3947⟩,⟨Z960,(R u112 Z2046 112),(R u127 (R u123 Z3063 123) 127),Z4033⟩⟩,⟨⟨(R u7 Z304 7),(R Z1229 u96 96),(R Z2300 u61 61),Z3686⟩,⟨Z558,(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2583 82) 98),Z3882⟩,⟨Z751,Z1886,Z2859,Z3967⟩,⟨Z1039,Z2080,Z3223,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),(R u98 Z2151 98),Z3385⟩,⟨(R Z404 u71 71),(R u82 Z1331 82),(R u112 Z2357 112),Z3773⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2664 60),Z3913⟩,⟨(R Z824 u96 96),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4129,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1126,(R Z2193 u59 59),Z3524⟩,⟨(R u65 Z450 65),Z1478,(R u63 Z2398 63),Z3826⟩,⟨Z659,(R Z1793 u97 97),Z2736,(R Z3933 u12 12)⟩,⟨(R u82 Z910 82),Z2011,Z2997,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1191 32),(R u112 Z2254 112),Z3616⟩,⟨Z541,(R u32 Z1514 32),Z2511,Z3861⟩,⟨Z718,(R u98 Z1839 98),Z2782,Z3953⟩,⟨Z967,Z2053,(R u60 (R u28 Z3087 28) 60),(R Z4039 u27 27)⟩⟩,⟨⟨(R u7 Z310 7),(R Z1234 u96 96),Z2311,Z3704⟩,⟨Z563,(R u32 (R u28 Z1611 28) 32),Z2597,Z3886⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1898,(R (R Z2881 u55 55) u64 64),Z3973⟩,⟨Z1048,Z2094,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1089 18),(R u98 Z2158 98),Z3460⟩,⟨(R u1 Z421 1),(R u123 Z1382 123),Z2363,Z3787⟩,⟨Z645,Z1754,Z2692,(R Z3918 u12 12)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R u123 Z2942 123),Z4002⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,(R u7 Z1135 7),(R u123 Z2199 123),Z3550⟩,⟨Z489,(R Z1494 u95 95),(R u112 Z2472 112),Z3830⟩,⟨Z665,Z1799,(R (R Z2752 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨Z917,(R Z2033 u48 48),(R Z3013 u124 124),Z4023⟩⟩,⟨⟨⟨Z275,Z4164,Z275,Z275⟩,(R Z1205 u20 20),(R u112 Z2267 112),Z3632⟩,⟨Z545,Z1533,(R Z2538 u97 97),Z3873⟩,⟨Z723,Z1852,Z2793,Z3957⟩,⟨(R u82 Z1009 82),(R u112 Z2057 112),Z3194,(R Z4044 u27 27)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1259 u26 26) u27 27),(R (R Z2325 u111 111) u125 125),Z3721⟩,⟨(R Z612 u92 92),(R (R u32 Z1630 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨(R u32 Z785 32),(R Z1903 u97 97),Z2898,Z3977⟩,⟨Z1057,Z2103,Z3317,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),Z2166,Z3489⟩,⟨(R u65 Z434 65),Z1447,(R u112 Z2369 112),Z3797⟩,⟨Z650,Z1766,(R Z2699 u124 124),(R Z3922 u12 12)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1979 u55 55),(R u123 Z2954 123),Z4007⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4147,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1176 u71 71) u95 95),(R u123 Z2212 123),Z3589⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3837⟩,⟨Z671,(R u34 Z1810 34),Z2757,Z3942⟩,⟨Z948,(R u112 Z2042 112),(R u127 (R u123 Z3056 123) 127),Z4028⟩⟩,⟨⟨Z289,Z1215,Z2281,Z3641⟩,⟨Z551,Z1545,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨(R u7 Z729 7),Z1872,Z2801,Z3962⟩,⟨Z1027,Z2067,(R (R Z3200 u61 61) u64 64),(R Z4049 u27 27)⟩⟩,⟨⟨Z391,Z1273,Z2335,Z3737⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1669 1) 34),(R u123 Z2634 123),Z3902⟩,⟨(R u112 Z807 112),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3982⟩,⟨Z1065,(R Z2115 u97 97),Z3323,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,(R u34 Z2128 34),Z3337⟩,⟨(R Z401 u71 71),(R u82 Z1319 82),Z2349,Z3763⟩,⟨Z625,(R u98 Z1739 98),Z2647,Z3910⟩,⟨(R u112 Z816 112),(R u98 Z1936 98),Z2922,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2181,Z3498⟩,⟨(R u65 Z446 65),(R Z1470 u61 61),Z2380,Z3813⟩,⟨Z656,Z1789,(R (R Z2722 u55 55) u61 61),(R Z3929 u12 12)⟩,⟨(R u82 Z906 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2971,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4154,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1182,(R u60 Z2231 60),Z3613⟩,⟨(R (R Z533 u12 12) u27 27),(R u32 Z1504 32),(R (R u112 Z2487 112) u128 128),Z3858⟩,⟨Z703,(R u98 Z1836 98),Z2778,Z3949⟩,⟨Z961,Z2047,(R (R u123 Z3068 123) u124 124),(R Z4034 u27 27)⟩⟩,⟨⟨(R u7 Z307 7),(R Z1230 u96 96),(R Z2302 u61 61),Z3691⟩,⟨Z560,(R u63 (R u32 Z1563 32) 63),(R u98 (R u82 Z2586 82) 98),Z3883⟩,⟨(R (R Z772 u71 71) u111 111),Z1892,Z2871,Z3969⟩,⟨Z1043,Z2083,(R (R Z3224 u125 125) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),(R u98 Z2152 98),Z3424⟩,⟨Z406,(R u82 Z1332 82),(R u112 Z2358 112),Z3774⟩,⟨Z632,Z1746,(R Z2670 u20 20),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,Z1129,(R Z2195 u59 59),Z3540⟩,⟨(R u65 Z452 65),Z1479,(R u63 Z2399 63),Z3827⟩,⟨Z660,(R Z1795 u97 97),(R (R Z2747 u119 119) u125 125),(R Z3934 u12 12)⟩,⟨(R u82 Z912 82),Z2014,Z3001,Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1196 32),(R u112 Z2256 112),Z3617⟩,⟨Z542,(R u32 Z1515 32),Z2513,Z3862⟩,⟨Z719,(R u98 Z1840 98),Z2783,Z3954⟩,⟨(R u82 Z997 82),(R u112 Z2054 112),(R u60 (R u28 Z3091 28) 60),(R Z4040 u27 27)⟩⟩,⟨⟨(R u7 Z314 7),Z1235,Z2320,Z3716⟩,⟨Z564,(R u32 (R u28 Z1617 28) 32),(R (R Z2615 u55 55) u59 59),(R Z3895 u12 12)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z1899 u97 97),(R (R Z2883 u55 55) u64 64),Z3974⟩,⟨Z1051,Z2096,(R Z3229 u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3465⟩,⟨(R u1 Z423 1),(R u123 Z1383 123),Z2365,Z3789⟩,⟨Z646,Z1763,(R Z2694 u124 124),(R Z3919 u12 12)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z2946,Z4004⟩⟩,⟨⟨⟨Z185,Z4144,Z185,Z185⟩,(R u7 Z1141 7),(R u123 Z2204 123),Z3553⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),(R u112 Z2474 112),Z3832⟩,⟨Z666,(R u34 Z1800 34),Z2753,(R Z3939 u12 12)⟩,⟨Z936,(R u112 Z2039 112),(R Z3015 u124 124),Z4024⟩⟩,⟨⟨⟨Z276,Z4166,Z276,Z276⟩,Z1211,(R Z2273 u124 124),Z3635⟩,⟨Z546,Z1534,(R Z2539 u97 97),Z3874⟩,⟨Z724,Z1854,Z2794,Z3958⟩,⟨(R Z1021 u92 92),Z2060,Z3197,(R Z4045 u27 27)⟩⟩,⟨⟨(R u7 Z320 7),Z1262,(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R u123 Z2628 123),Z3899⟩,⟨(R u32 Z791 32),(R Z1904 u97 97),Z2901,Z3978⟩,⟨Z1058,Z2109,Z3318,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z2170,Z3491⟩,⟨(R u65 Z437 65),Z1452,(R u112 Z2370 112),Z3801⟩,⟨Z651,Z1777,Z2700,(R (R Z3923 u12 12) u27 27)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z1985,(R Z2963 u125 125),Z4008⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4148,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2216 123),Z3591⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),Z3839⟩,⟨Z694,(R u34 Z1811 34),Z2762,Z3943⟩,⟨Z949,Z2043,(R u127 (R u123 Z3057 123) 127),Z4029⟩⟩,⟨⟨(R Z296 u66 66),Z1218,Z2285,Z3665⟩,⟨Z555,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨(R u7 Z735 7),Z1874,Z2802,Z3963⟩,⟨Z1032,Z2070,(R (R Z3201 u61 61) u64 64),Z4051⟩⟩,⟨⟨Z396,Z1274,Z2336,Z3738⟩,⟨(R Z617 u92 92),(R u34 (R Z1729 u2 2) 34),(R u123 Z2635 123),Z3904⟩,⟨Z808,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨Z1069,(R Z2116 u97 97),Z3325,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4107,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u98 Z2145 98),Z3339⟩,⟨(R Z402 u71 71),(R u82 Z1322 82),(R Z2351 u48 48),Z3765⟩,⟨Z628,(R u98 Z1740 98),(R u60 Z2652 60),Z3911⟩,⟨(R u112 Z818 112),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2185,Z3500⟩,⟨(R u65 Z447 65),(R Z1471 u61 61),(R u63 Z2394 63),Z3817⟩,⟨Z657,Z1790,(R (R Z2724 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨(R u82 Z907 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u60 Z2977 60),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4155,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1184 32),(R u112 Z2250 112),Z3614⟩,⟨(R (R Z536 u12 12) u27 27),Z1509,Z2488,Z3859⟩,⟨Z713,(R u98 Z1837 98),Z2779,Z3950⟩,⟨Z962,(R u112 Z2051 112),(R u60 Z3085 60),(R Z4036 u27 27)⟩⟩,⟨⟨(R u7 Z308 7),(R Z1232 u96 96),Z2307,Z3696⟩,⟨Z561,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z3884⟩,⟨(R (R Z773 u95 95) u111 111),Z1893,Z2872,Z3970⟩,⟨Z1044,Z2086,(R (R Z3225 u125 125) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4111,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R u98 Z2154 98),Z3427⟩,⟨(R u1 Z414 1),(R Z1337 u92 92),(R u112 Z2359 112),Z3784⟩,⟨Z633,Z1751,Z2679,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R u123 Z2940 123),Z3997⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,Z1130,(R Z2196 u59 59),Z3543⟩,⟨Z455,Z1481,(R u63 Z2401 63),Z3828⟩,⟨Z663,(R Z1796 u97 97),(R (R Z2748 u119 119) u125 125),(R Z3935 u12 12)⟩,⟨(R u82 Z914 82),Z2017,Z3010,Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1197 32),Z2258,Z3619⟩,⟨Z543,(R u32 Z1516 32),Z2525,Z3866⟩,⟨Z720,(R u98 Z1841 98),Z2787,Z3955⟩,⟨(R u82 Z1000 82),(R u112 Z2055 112),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4042 u27 27)⟩⟩,⟨⟨(R u7 Z315 7),Z1254,(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z592,(R u32 (R u28 Z1618 28) 32),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z777,(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64),Z3975⟩,⟨Z1052,Z2097,(R u63 Z3246 63),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1103 82),(R u98 Z2161 98),Z3467⟩,⟨(R u1 Z424 1),(R u123 Z1387 123),(R u112 Z2367 112),Z3791⟩,⟨Z647,Z1764,(R Z2695 u124 124),(R Z3920 u12 12)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,Z2948,Z4005⟩⟩,⟨⟨⟨Z187,Z4145,Z187,Z187⟩,(R Z1151 u55 55),(R u123 Z2210 123),Z3559⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R u112 Z2476 112),Z3833⟩,⟨Z669,(R u34 Z1801 34),Z2755,Z3940⟩,⟨(R (R Z938 u20 20) u27 27),Z2040,(R Z3017 u124 124),Z4026⟩⟩,⟨⟨Z287,Z1212,Z2276,Z3637⟩,⟨Z547,Z1535,Z2541,Z3875⟩,⟨Z725,Z1866,Z2799,Z3960⟩,⟨Z1023,Z2064,(R (R Z3198 u61 61) u64 64),(R Z4046 u27 27)⟩⟩,⟨⟨(R u7 Z323 7),Z1267,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R Z614 u92 92),(R u34 (R u1 Z1666 1) 34),(R u123 Z2629 123),Z3900⟩,⟨Z804,Z1905,Z2904,Z3980⟩,⟨Z1063,(R Z2112 u97 97),Z3319,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),Z2171,Z3493⟩,⟨(R u65 Z440 65),Z1453,(R u112 Z2371 112),Z3803⟩,⟨Z652,Z1778,Z2706,(R Z3924 u12 12)⟩,⟨(R u82 Z901 82),(R (R Z2005 u111 111) u119 119),Z2965,Z4009⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4151,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2218 u111 111),Z3593⟩,⟨Z512,Z1500,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3840⟩,⟨Z695,(R u98 Z1826 98),Z2767,(R Z3944 u27 27)⟩,⟨Z950,Z2044,(R u127 (R u123 Z3061 123) 127),Z4030⟩⟩,⟨⟨(R Z298 u66 66),Z1224,(R Z2297 u61 61),Z3670⟩,⟨Z556,(R Z1552 u96 96),(R u34 (R u18 Z2561 18) 34),Z3880⟩,⟨(R u7 Z739 7),Z1880,Z2804,(R Z3964 u27 27)⟩,⟨Z1037,Z2076,Z3220,Z4053⟩⟩,⟨⟨Z398,Z1280,Z2337,Z3739⟩,⟨Z618,(R u98 Z1735 98),Z2636,Z3906⟩,⟨(R u112 Z810 112),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),(R Z3984 u27 27)⟩,⟨Z1070,Z2117,Z3327,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
