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
private def s2521837 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 14228807826) (lf 3440955)) (node (lf 936845490254913672) (lf 434227) (lf 139103053717661) (lf 3277173)) (node (lf 50029859659787) (lf 516143) (lf 110016824881924623227781164) (lf 131951865233436)) (node (lf 725166411895472272) (lf 120410282221707) (lf 139104597410012) (lf 113262180548666))) (node (node (lf 11208417415) (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 3342667)) (node (lf 7748434236364146507923) (lf 450601) (lf 14497218720) (lf 3539327)) (node (lf 120409073901723) (lf 680003) (lf 62129722499121) (lf 10604134430)) (node (lf 1876141) (lf 13758980237) (lf 3260675) (lf 13825253454))) (node (node (lf 5033517067) (lf 3288719377) (lf 51133398212635) (lf 3490139)) (node (lf 30238650327059) (lf 103916399583387) (lf 1612345848116297798) (lf 9664610320)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 63228563054643) (lf 15704342563)) (node (lf 1384489) (lf 13893189830) (lf 3440927) (lf 15369715802))) (node (node (lf 5301854225) (lf 1080961229026295952) (lf 68725718605901) (lf 3457387)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 2214846489) (lf 15638143177) (lf 2007257) (lf 128654538260526)) (node (lf 32438747488267) (lf 132505178546321) (lf 3408175) (lf 15704342630)))) (node (node (node (lf 1204363) (lf 4094009387) (lf 6241820755) (lf 3350935)) (node (lf 5570224147) (lf 7852236853) (lf 6376087631) (lf 3449251)) (node (lf 85232590957988797898440714) (lf 4228309039) (lf 139104127639757) (lf 10940039198)) (node (lf 811043) (lf 129207314768011) (lf 1139544861982818492) (lf 12483084346))) (node (node (lf 9740205152083657170950) (lf 3288719399) (lf 12617996333166656798742) (lf 3490127)) (node (lf 99516339658901) (lf 1405152774043533336) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 8043492070650799079562) (lf 1745097) (lf 13577380161131920359472) (lf 442403)) (node (lf 30239724216359) (lf 15906611405) (lf 3449251) (lf 131955220676686))) (node (node (lf 11476885643) (lf 3288670225) (lf 12765570287955624935450) (lf 3162467)) (node (lf 47832447049751) (lf 103366643761306) (lf 1908841) (lf 10200834072)) (node (lf 86441664369572614550798358) (lf 13423403142) (lf 1666395090623021106) (lf 933923)) (node (lf 7046832169) (lf 132505178595533) (lf 3178789) (lf 14630666330))) (node (node (lf 5301985291) (lf 63225610018867) (lf 16980353243) (lf 3342701)) (node (lf 972865490711117960) (lf 8389107741) (lf 129758144512170) (lf 10469269532)) (node (lf 2214830097) (lf 1663051) (lf 2072701) (lf 12482723894)) (node (lf 90067113590792198824411146) (lf 50033618231379) (lf 3522863) (lf 131957099724906)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 14564368595) (lf 3522881)) (node (lf 10403094675) (lf 16443220149) (lf 6375989279) (lf 3391869)) (node (lf 120407194837147) (lf 1056829) (lf 132507057627309) (lf 113260301500446)) (node (lf 1859747) (lf 1679437) (lf 210015311609918) (lf 138550948364346))) (node (node (lf 110512261243017) (lf 96768768688294) (lf 48934106505241) (lf 3424599)) (node (lf 954862087519248530) (lf 33539064422427) (lf 893029) (lf 102264245534736)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 132506789224625) (lf 13825064995)) (node (lf 56628540203047) (lf 44535523139655) (lf 3383707) (lf 827478))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 120410684874907) (lf 3457383)) (node (lf 86871620378770) (lf 4094124085) (lf 13282160193960214593576) (lf 102264782405656)) (node (lf 10738720922) (lf 7047159881) (lf 13724904574675183108148) (lf 11677384750)) (node (lf 11879653513) (lf 16174948559) (lf 3309861) (lf 15704342629))) (node (node (lf 5301985311) (lf 63225878470707) (lf 139103053766861) (lf 3457393)) (node (lf 50029859676187) (lf 139100906021045) (lf 1941613) (lf 102265050841116)) (node (lf 10805829789) (lf 50033081278475) (lf 14020102025498824900700) (lf 14630469686)) (node (lf 129204361732267) (lf 63228026216531) (lf 3309875) (lf 138554572243056)))) (node (node (node (lf 4764917767) (lf 12685025453) (lf 14832836821) (lf 3293509)) (node (lf 14161207443) (lf 3691307031) (lf 14564335777) (lf 3408255)) (node (lf 102815008776339) (lf 1056801) (lf 9298226494919463764140) (lf 15369224222)) (node (lf 1417385) (lf 7315628109) (lf 3162371) (lf 933955))) (node (node (lf 221195) (lf 11745444006) (lf 1777865) (lf 3178841)) (node (lf 30238650343447) (lf 11584834534455804051482) (lf 1941733) (lf 15369109520)) (node (lf 121506840682651) (lf 56630151028807) (lf 132506722107568) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 114363102478534) (lf 3375389) (lf 16107044950))) (node (node (lf 2080514059) (lf 132503030833297) (lf 120960977551514) (lf 3309929)) (node (lf 1677910037) (lf 33539064504349) (lf 1080992018976014504) (lf 10201374744)) (node (lf 18144022470681) (lf 13490512009) (lf 16443416757) (lf 119858445107246)) (node (lf 1400875) (lf 14027432081) (lf 3162411) (lf 933989))) (node (node (lf 114910844690577) (lf 102816485367955) (lf 14832803997) (lf 3391859)) (node (lf 50031738724379) (lf 851282596235411612) (lf 68726792478797) (lf 10469810204)) (node (lf 88521223381137) (lf 120410416455883) (lf 139104664527069) (lf 15704342582)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 3522871) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 8633913991695749628042) (lf 14631461010) (lf 3473723)) (node (lf 1204243) (lf 7852171315) (lf 139103053652125) (lf 3309941)) (node (lf 50031738740763) (lf 516127) (lf 139104396091627) (lf 10469916700)) (node (lf 319523) (lf 129207314800843) (lf 139104597409980) (lf 12482953274))) (node (node (lf 13355901063) (lf 1433647) (lf 47834326425623) (lf 3408207)) (node (lf 15944596496403) (lf 450585) (lf 120960776274080) (lf 83572547584016)) (node (lf 120409073868947) (lf 811075) (lf 13577380161132188991568) (lf 138549069316126)) (node (lf 1876149) (lf 14832771277) (lf 3293443) (lf 15369617486))) (node (node (lf 10403029131) (lf 7583703087) (lf 50033349713947) (lf 3539291)) (node (lf 47830836371475) (lf 846779546229620890) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 15704809578)) (node (lf 335911) (lf 1712209) (lf 3473695) (lf 14630568026))) (node (node (lf 5301985297) (lf 1080961228892078224) (lf 68725718605853) (lf 3506539)) (node (lf 972865490711134356) (lf 8389107765) (lf 1630361895557480490) (lf 10201481240)) (node (lf 2214846481) (lf 14564270217) (lf 1908953) (lf 131953073193006)) (node (lf 58827831894059) (lf 16174948497) (lf 3440943) (lf 16107044966)))) (node (node (node (lf 1335435) (lf 7315234859) (lf 7852433491) (lf 3375425)) (node (lf 3422773267) (lf 12685058227) (lf 6376087583) (lf 3187075)) (node (lf 87421711769747) (lf 4228309023) (lf 139104127639725) (lf 95668115193886)) (node (lf 1368227) (lf 981897982156300426) (lf 1056863) (lf 128655343566906))) (node (node (lf 84122371432583) (lf 3154468903) (lf 12617996332616565440534) (lf 3277139)) (node (lf 117108525703317) (lf 1531963) (lf 15302680738) (lf 10939924496)) (node (lf 8043618171440365453450) (lf 1876169) (lf 132507057856721) (lf 1335350)) (node (lf 56628003282983) (lf 14832738445) (lf 3482023) (lf 13825359950))) (node (node (lf 13624369291) (lf 7583703081) (lf 12765570287405265141786) (lf 3359079)) (node (lf 47832446984199) (lf 846779546229620890) (lf 62129454243913) (lf 10939990040)) (node (lf 88521357615255) (lf 1646665) (lf 2007157) (lf 1335410)) (node (lf 860201) (lf 114912858316945) (lf 3195173) (lf 138553095848026))) (node (node (lf 3154370567) (lf 63225878454323) (lf 14832853149) (lf 3285391)) (node (lf 1269787) (lf 68723570810909) (lf 1062978719843958954) (lf 10940022812)) (node (lf 2214797329) (lf 50033081294923) (lf 68727329366109) (lf 548918)) (node (lf 90068884478223274941366282) (lf 63227757764691) (lf 3211569) (lf 15704408170)))) (node (node (node (lf 188423) (lf 11879686315) (lf 14832804051) (lf 3547567)) (node (lf 12013707411) (lf 16443154581) (lf 14832836817) (lf 3416479)) (node (lf 120407060603027) (lf 4094042145) (lf 139104127393965) (lf 10603905054)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 8658067569) (lf 704579))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 1549287205720621080) (lf 3473751)) (node (lf 1237015) (lf 32439015923739) (lf 958565) (lf 113259361976336)) (node (lf 85837127663781805736280076) (lf 125358554317000) (lf 132506990739664) (lf 13825761358)) (node (lf 56628003266567) (lf 5302214727) (lf 3293449) (lf 1876054))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 120960977617098) (lf 3506535)) (node (lf 83573018345606) (lf 4094124077) (lf 16175145161) (lf 113259898847256)) (node (lf 10738720918) (lf 14027399367) (lf 13724936101521842143284) (lf 11677491246)) (node (lf 15637815465) (lf 14027448465) (lf 3326245) (lf 15705350250))) (node (node (lf 5436088337) (lf 63225610002451) (lf 121510733389981) (lf 3482023)) (node (lf 32437539397651) (lf 139100906021037) (lf 68727060930667) (lf 113260167282716)) (node (lf 88521357598865) (lf 58829174300683) (lf 14020102025498824900668) (lf 827446)) (node (lf 129205167038635) (lf 50033618214931) (lf 3424567) (lf 16912449650)))) (node (node (node (lf 10134560903) (lf 11879686285) (lf 16443449557) (lf 3342661)) (node (lf 12013756563) (lf 30239992635415) (lf 14765719760) (lf 3441023)) (node (lf 120407194820755) (lf 11806492702015303843872) (lf 9298240007367613317292) (lf 10604036126)) (node (lf 1482921) (lf 14027432139) (lf 3187075) (lf 16912449603))) (node (node (lf 352267) (lf 1450033) (lf 14564270233) (lf 3359067)) (node (lf 47830836387863) (lf 11584834534455803985946) (lf 2007269) (lf 9664512016)) (node (lf 121508719763613) (lf 56630687948871) (lf 1085497268139327664) (lf 14631067738)) (node (lf 96218610196615) (lf 114363102478534) (lf 3490077) (lf 933974))) (node (node (lf 3154255879) (lf 132503030800529) (lf 120410617757850) (lf 3342697)) (node (lf 119307817394327) (lf 68723570860085) (lf 1925227) (lf 15369175064)) (node (lf 18144022470673) (lf 14564335817) (lf 139104664330421) (lf 11677769774)) (node (lf 32438747504683) (lf 132505178579089) (lf 3244331) (lf 1876082))) (node (node (lf 936836693155217544) (lf 102266662445218) (lf 16980353229) (lf 3424627)) (node (lf 32437673615379) (lf 1135011022027194524) (lf 68726792478765) (lf 15369207836)) (node (lf 10805813401) (lf 129206509478091) (lf 139104664527037) (lf 16107044918)) (node (lf 129205167022219) (lf 102158438020455122562727954) (lf 3309881) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 1744981) (lf 3506491)) (node (lf 1812127763) (lf 499765) (lf 9298154428528259072156) (lf 3342709)) (node (lf 50031738707987) (lf 4228341815) (lf 132507057873101) (lf 138548935098396)) (node (lf 352291) (lf 120410416439435) (lf 139104597278908) (lf 119859250413626))) (node (node (lf 13356032135) (lf 26941189349415) (lf 12617996333166656897094) (lf 3440975)) (node (lf 29139004497941) (lf 434201) (lf 1859683) (lf 85771570872336)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 13577380161132188991536) (lf 11677319203)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3326211) (lf 13825261646))) (node (node (lf 11476770955) (lf 3288702993) (lf 12765570287955625001034) (lf 3318163)) (node (lf 47832446984211) (lf 103366643826858) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 2080595991) (lf 113812943986823) (lf 1666395641519816754) (lf 16107044899)) (node (lf 7046766631) (lf 62127843434513) (lf 3490079) (lf 128657491050586))) (node (node (lf 3154370571) (lf 1466419) (lf 14832853205) (lf 3178861)) (node (lf 972861642219094152) (lf 4094009373) (lf 130307900137643) (lf 138548666662936)) (node (lf 18143888220177) (lf 15638012041) (lf 16443580633) (lf 11677876270)) (node (lf 58827026554891) (lf 8855378520966094717072) (lf 3457327) (lf 933990)))) (node (node (node (lf 1335443) (lf 3288702989) (lf 7852466261) (lf 3408193)) (node (lf 5570256915) (lf 16443154611) (lf 6376054863) (lf 3219847)) (node (lf 87421711769739) (lf 499761) (lf 139104396091597) (lf 10603642910)) (node (lf 1400995) (lf 1053955576194228362) (lf 1056831) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 11142112670088899674150) (lf 1777753) (lf 3342675)) (node (lf 810733705035423890) (lf 33539064487979) (lf 827491) (lf 95667175669776)) (node (lf 33537051025421) (lf 1745101) (lf 132507057856689) (lf 12482723875)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 3514795) (lf 138552290541646))) (node (node (lf 13624500363) (lf 7583703057) (lf 121510733439179) (lf 3408231)) (node (lf 87421443301523) (lf 102816283967642) (lf 62129454243881) (lf 95667712540696)) (node (lf 87971601793174) (lf 7047028807) (lf 68727329415253) (lf 16912449571)) (node (lf 11879653543) (lf 14027448521) (lf 3227941) (lf 835685))) (node (node (lf 5301854215) (lf 63225475784723) (lf 139103053766869) (lf 3375473)) (node (lf 17044376608787) (lf 68723570745373) (lf 129758144315562) (lf 95667980976156)) (node (lf 88521357631641) (lf 58829174317131) (lf 68727329366077) (lf 13825065014)) (node (lf 90068884532266470469812234) (lf 63228026200147) (lf 3309873) (lf 138554169589866)))) (node (node (node (lf 319495) (lf 12684992683) (lf 16443416787) (lf 3178821)) (node (lf 10403111059) (lf 3691405351) (lf 14832836769) (lf 3359103)) (node (lf 120407060603019) (lf 401441) (lf 9298240007368016167116) (lf 119857371365406)) (node (lf 1417379) (lf 7315497035) (lf 1056893) (lf 835651))) (node (node (lf 900812294652502150) (lf 11812593834) (lf 1777877) (lf 3490135)) (node (lf 17044108140563) (lf 94902964506261946789871642) (lf 1876195) (lf 9664380944)) (node (lf 88521223397517) (lf 1630279) (lf 132506990739632) (lf 704547)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 3375377) (lf 835670))) (node (node (lf 918820095555379338) (lf 132503030849705) (lf 990912328639266970) (lf 3178857)) (node (lf 86871620378758) (lf 4094124061) (lf 16175145129) (lf 10201251864)) (node (lf 10671571094) (lf 14564270279) (lf 16980549845) (lf 113261375242286)) (node (lf 15637749897) (lf 132505178595473) (lf 3162407) (lf 16107044965))) (node (node (lf 82209907429036952849055752) (lf 63225878437907) (lf 139103053766813) (lf 3539313)) (node (lf 32437539397643) (lf 139100906021021) (lf 62129722712141) (lf 10469687324)) (node (lf 10805829785) (lf 58829979607051) (lf 14020102025498824769596) (lf 1876022)) (node (lf 102816082649227) (lf 63227757748243) (lf 3473719) (lf 102816082649227)))) (node (node (node (lf 11208302727) (lf 15906250925) (lf 16443482325) (lf 3211591)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 14765719712) (lf 3473791)) (node (lf 102815008776331) (lf 581699) (lf 1974385) (lf 128653464518686)) (node (lf 1876137) (lf 14832738507) (lf 3195139) (lf 13825130574))) (node (node (lf 614411) (lf 3288719405) (lf 1777817) (lf 3391835)) (node (lf 47830433718279) (lf 11584834533905444192282) (lf 57731273482279) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 47834057990151) (lf 64329148555315) (lf 835619)) (node (lf 95668787273890) (lf 13960339658) (lf 3522845) (lf 16912449622))) (node (node (lf 5301739527) (lf 797232803100295312) (lf 1810525) (lf 3359083)) (node (lf 119307280507017) (lf 33539064438813) (lf 1630362445917470794) (lf 10201382936)) (node (lf 2214846493) (lf 15638077641) (lf 1135041811574325428) (lf 15369355310)) (node (lf 58827026571307) (lf 16174948553) (lf 3309867) (lf 16912449637))) (node (node (lf 936845489248239752) (lf 98968060313746) (lf 14832738461) (lf 3506547)) (node (lf 50029859659795) (lf 516155) (lf 68727060930637) (lf 10469818396)) (node (lf 10805813393) (lf 113813212455051) (lf 139104664395965) (lf 933942)) (node (lf 6862972516324592599178) (lf 120410819158163) (lf 3359035) (lf 6862972516324592599178))))) (node (node (node (node (lf 1335431) (lf 3288703019) (lf 5973385299) (lf 3522875)) (node (lf 3422740499) (lf 958517) (lf 6376087639) (lf 3252619)) (node (lf 50031738707979) (lf 4228341791) (lf 132507057873069) (lf 10603487262)) (node (lf 417827) (lf 129206509461643) (lf 139104060407996) (lf 12483076154))) (node (node (lf 891803995751907463) (lf 3288719403) (lf 12617996333166656897046) (lf 3457359)) (node (lf 86321931657363) (lf 335897) (lf 63229100089443) (lf 86871082516496)) (node (lf 6862900449933387776138) (lf 1679561) (lf 13577380161132188794928) (lf 11678277678)) (node (lf 1368103) (lf 14027432077) (lf 3350935) (lf 128656685744206))) (node (node (lf 13624254603) (lf 7583703085) (lf 12765570287955625000986) (lf 3514795)) (node (lf 30238650327047) (lf 103366643826842) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 6375596059) (lf 13826064583) (lf 1666395641519685682) (lf 16107462768)) (node (lf 401449) (lf 14027448525) (lf 3522847) (lf 131956025983066))) (node (node (lf 5301854219) (lf 32439284441139) (lf 14832853197) (lf 3244397)) (node (lf 972865490711134344) (lf 8389107757) (lf 129758144512202) (lf 86871887822876)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 16376463576) (lf 138550143057966)) (node (lf 58827831861259) (lf 1728595) (lf 3506479) (lf 16912449638)))) (node (node (node (lf 89070240874630) (lf 7315267629) (lf 7852499029) (lf 3473729)) (node (lf 10134659219) (lf 12685058197) (lf 6376054815) (lf 3375485)) (node (lf 102815008792731) (lf 499745) (lf 139104396091565) (lf 102265185058846)) (node (lf 1466531) (lf 1053962173263995018) (lf 778303) (lf 12483182650))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 48934106603545) (lf 3408215)) (node (lf 954862087250813074) (lf 33539064487963) (lf 860261) (lf 9664118800)) (node (lf 85835946946058649289785356) (lf 1876173) (lf 132507057660081) (lf 12483584058)) (node (lf 30239724199943) (lf 1695823) (lf 3547567) (lf 14630469718))) (node (node (lf 15944059559947) (lf 91882494582086001678942224) (lf 121510733373595) (lf 3424615)) (node (lf 87421443301511) (lf 1548349) (lf 13282128667113555558440) (lf 10200989720)) (node (lf 87971601793174) (lf 7047094345) (lf 68727329415221) (lf 16912769148)) (node (lf 15637749927) (lf 132505178595529) (lf 3260709) (lf 1876070))) (node (node (lf 5301985287) (lf 32439284424723) (lf 121510733455517) (lf 3408241)) (node (lf 32437673631771) (lf 103916399665309) (lf 129207784521898) (lf 10469425180)) (node (lf 88521357631633) (lf 58829979639883) (lf 68727329235005) (lf 704566)) (node (lf 102816082665643) (lf 63227623530515) (lf 3277107) (lf 16107061360)))) (node (node (node (lf 581639) (lf 15906218155) (lf 14295916693) (lf 3227973)) (node (lf 12013723795) (lf 3691405335) (lf 14832771233) (lf 3383707)) (node (lf 120409073885339) (lf 1056817) (lf 8855504637150434525356) (lf 10604027934)) (node (lf 1482915) (lf 6241787981) (lf 1056881) (lf 16107044931))) (node (node (lf 106507) (lf 11812593830) (lf 14564368537) (lf 3539287)) (node (lf 47830433718291) (lf 11584834534455804051498) (lf 1908965) (lf 119856431841296)) (node (lf 103914654638235) (lf 47834058006599) (lf 132506990543024) (lf 1335382)) (node (lf 88858040197222780681601030) (lf 114363102478534) (lf 3244315) (lf 15704342614))) (node (node (lf 918828892453707914) (lf 132503030849681) (lf 120960977617050) (lf 3211625)) (node (lf 86871553228934) (lf 8389107771) (lf 15638012073) (lf 119856968712216)) (node (lf 1318945) (lf 15638012103) (lf 16980549813) (lf 11677646894)) (node (lf 1044931881915957384) (lf 16174948557) (lf 3309863) (lf 16108003440))) (node (node (lf 97317584773261) (lf 92484965266054652776169490) (lf 16980353237) (lf 3359091)) (node (lf 50029725442059) (lf 139100905906333) (lf 62129722712109) (lf 119857237147676)) (node (lf 10805829777) (lf 99739700883462732043010058) (lf 14020102025498287898684) (lf 835638)) (node (lf 129205167055019) (lf 63228026183699) (lf 3506487) (lf 129205167055019)))) (node (node (node (lf 13355786375) (lf 15906349229) (lf 14832803989) (lf 3244363)) (node (lf 14161436819) (lf 450613) (lf 14765654176) (lf 3506559)) (node (lf 120407194820747) (lf 614467) (lf 62129722695729) (lf 131951999451166)) (node (lf 1482925) (lf 15906480331) (lf 3227907) (lf 119860592590926))) (node (node (lf 2885902347) (lf 3288719401) (lf 1794139) (lf 3473755)) (node (lf 47832447000599) (lf 103916399648939) (lf 57731273252903) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 56630151012359) (lf 64329148424243) (lf 1335398)) (node (lf 92370185240710) (lf 13960339654) (lf 3408159) (lf 14630559834))) (node (node (lf 3154370577) (lf 1080961229026328720) (lf 68725718605909) (lf 3391851)) (node (lf 720660063086346376) (lf 68723570860077) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 18144022437905) (lf 14027399305) (lf 2007273) (lf 11677777966)) (node (lf 58827831877675) (lf 14027399313) (lf 3326251) (lf 16913309820))) (node (node (lf 936845490254913676) (lf 1482805) (lf 16980353181) (lf 3178869)) (node (lf 32437673615371) (lf 516151) (lf 68727060930605) (lf 128653330300956)) (node (lf 10805780625) (lf 129207314784459) (lf 139104127525053) (lf 16912449590)) (node (lf 8633859947400709554314) (lf 119860996235410) (lf 3391803) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd612682430d59 0xef23fbc35b0665 0x192a3fcc3c106a6 0x1a5c305464b8d2e) (w 0xc0c08181488ff7 0xf2e1e583bc8ffb 0x1d42308c5af0c21 0x16423ffc30105fe)) (q (w 0x17f22d8c5b10d2a 0x19142e845fd8d2e 0x200619281930c32 0x131c328c5ab0ca1) (w 0x20161c184529007 0xefc403c39b0fed 0x202e1cd83be9013 0x203634a86970cd9))) (q (q (w 0x8e2407c5af0b8d 0x6c4116481183ee 0x205608581509027 0x1a8240bc69f0b21) (w 0x171e2e385910b5e 0xefa40cc2d50e01 0x2540a8481b866a 0x33c0a9481d82a6)) (q (w 0xbf417f8768903f 0x202640483c09043 0x54a411c3d3077d 0x94411a482582ee) (w 0x85410b8582904f 0x20ae2fe860a9053 0x1bfa416c5030a65 0x20be37b86f30706)))) (q (q (q (w 0x127424f8411100d 0x139a418c45908ae 0x10ec25048338a06 0x20de1e884a0906b) (w 0xc6a41cc737001d 0x19cc313483b85fa 0x20f621e85668c4f 0x18a241fc3dd0941)) (q (w 0x16a42f946298c8e 0x1a44349860c8b53 0x1c52306c31b0be7 0x1a5c31d4841890e) (w 0x210e2d686048c77 0x16fc2ffc6930bfd 0x210e4218640908b 0x1a3a39dc73b001d))) (q (q (w 0x1d3c00748478c76 0x1cbe397800e9093 0x11dc425c3cd0665 0x1274250884d88f6) (w 0x212e233884a909f 0x127a34dc69b0b21 0x10dc199847b078e 0xcca428c84f0876)) (q (w 0x1162429c47b08ee 0x1eba42ac47106f2 0x1e7242bc489091a 0x12243d9885990a2) (w 0x16ac2f2485b890e 0x21761e383328bcb 0x217e391848f0f79 0x2186388848f0f39))))) (q (q (q (q (w 0x2184248848d0e25 0x1dbc243877090c3 0x1ecc24387c090c7 0x46c08f800e90cb) (w 0x122424687370f5e 0x12e425d858090cf 0x18c6344863090d3 0x1cac007486b8b82)) (q (w 0x17a62d785e88e57 0x1a42238c4710665 0x16b42e2486d8d26 0x171608e81508b5b) (w 0x1cde3d987370349 0x160a437c6150649 0x692438c4b90976 0x174a3a7c7df0e9e))) (q (q (w 0x11622d3c1930b4e 0xbfc38645d3870a 0x21d604c845690e7 0x46443bc0cd029d) (w 0x21ee090815490f3 0x48408e81190e75 0x21fe0fb84ec90fb 0x18f2440c3dd10a5)) (q (w 0x221631788838d26 0x220438f4887888e 0x170a440c7190e46 0x194431945c38c4e) (w 0x127a445c4c51113 0x22361e383bd073a 0x223e385848f0ead 0x224638c848f0f65)))) (q (q (q (w 0x127c1db839d0665 0x21043894893878e 0x123c24587ae9083 0xfc43e148419082) (w 0x1c1244bc7e5112b 0x1a5244cc2d705aa 0x1a562c8831b0ff6 0xb5437e47fb85d2)) (q (w 0xb543c7489b8f12 0xba43b3489d8e06 0x1c9c007489f8dda 0x1cce399800e8e4f) (w 0x8d2450c4a70e39 0x3bc37e48a383ea 0x1a7a452c7890e36 0xd8429c469f8c8e))) (q (q (w 0x16ac33848a786b6 0x85410f84ec9153 0x197634b865c9157 0x180433dc6890cf5) (w 0x19de34b8676915b 0x1f0a34bc16d029d 0x1a3a457c7710362 0x1462458c4dd0cba)) (q (w 0x4840a848b38972 0x22de41582b8916b 0xb1c166821503fd 0x22ee34585989173) (w 0x22f60c980010b92 0x19e245fc1dd03ca 0x166400046798d26 0xd4c1a445998b36)))))) (q (q (q (q (q (w 0xc00480d28b37 0x19be436866e9183 0xefa461c8c102a9 0x21d40aa48c58046) (w 0x47c46148758236 0xf042cd83bc918f 0x8dc10982008b37 0x63411c48c98472)) (q (w 0x232646488cb8316 0x6f2466c82b0575 0x48422b41bd8316 0x23461e78332919f) (w 0x1b522d7c5af0c0d 0x2cc0aa46078546 0x23560d884c691a7 0x235e0c884b50955))) (q (q (w 0x2366024804b09dd 0x13a246dc3830781 0x16ac30748dd8a06 0x183e2a585808b57) (w 0x8d246fc025046d 0x16ac33848e183ee 0x19c628185808b57 0x11c2471c09902a9)) (q (w 0x13c4307447188da 0x48c22b460f8a86 0x1986339866091cb 0x19ce2c382910b01) (w 0x239e10b821d0469 0x854474c2190469 0x239e473858711d7 0x6fa476c1cd0469)))) (q (q (q (w 0x8d411c81cd0042 0x2324024823891df 0x23ce13882b891e3 0x23d600788cb0e4d) (w 0x100232fc6930cbd 0xf3c1df48f7882a 0x23ee297851691f3 0x23f63da84a70f75)) (q (w 0xb3c47fc4f10b0d 0x240e2d782b69203 0x212a482c4c90981 0x1274250884b88ca) (w 0x24261e8849a920f 0xe0c22d490b88d2 0xb340c688b8921b 0x1d8c12086be9173))) (q (q (w 0x24461118243121f 0x15da487c7f5121d 0x840aa491389e6 0x245e2798526922b) (w 0xcca327c6890c9d 0x1064199468988ce 0x246e08d81549233 0xcca48ec19f04c5)) (q (w 0xd54199491f8872 0x248e23286889243 0x97e130819904bd 0xef2130c60f09b9) (w 0x22c42bb460f8096 0x198427048b18b16 0x249e1aa83be924b 0xf3442e49298942))))) (q (q (q (q (w 0x1cec243883890bb 0x1b2e365800e9257 0xc9400088bb0c29 0x99c13788bc8c2b) (w 0x24b6209849c9177 0x542497c3dd0665 0xe8c24e4931823e 0x121c3ce49338942)) (q (w 0x1e8a42bc8570f3e 0x14ea49ac7b3091a 0xd6c24e49378476 0x106c2c04939893e) (w 0x1e9c24687b69277 0x1ad424686b2927b 0x1ee424687a8927f 0x1ebc07c86f49283))) (q (q (w 0x1d5c24387589287 0x1b5424386d6928b 0x252615186cc928f 0x118c2bb494b8ea2) (w 0x1f1a4a6c58b09e6 0x5424a7c7b9090e 0x5d443c495182ee 0x254e1c183b690f3)) (q (w 0x1aba4aac4690b09 0x25663a8895780be 0x256e22d839d08ad 0x257624780bb0291) (w 0x1a624afc6930b7d 0x164422289619106 0xdac1b8861492c7 0x259e10f858092cb)))) (q (q (q (w 0x115c229804b0719 0x14661d4851892d3 0xace27182b30a91 0x18f24b5c4f309b9) (w 0xfa430a463d92be 0x10dc19943e987e6 0x10d448f43f38876 0x24be1eb892e923f)) (q (w 0x257e1b780f10891 0x14e4299821d0a31 0xccc1d284ea92db 0xb12275c35b100e) (w 0x5224b7c28d0522 0x8e2183c30701de 0xda41de48ed91da 0xdec28484e692e3))) (q (q (w 0x25d60b9815292e7 0x5424bbc10f02a1 0x5cc0a649798222 0x25f62e3814892f7) (w 0x1a7e2c8869f0c69 0x171c3fe497f8852 0x260634c85908b8f 0x1a4634886930d31)) (q (w 0x25fa30dc61b0649 0x15da349c0c90616 0xf441de46998be6 0x18d6323863492ff) (w 0x1a462c886910aed 0x1c2a4c1c17f0941 0x5d4356898580c2 0x261e3aa849d02fe))))))) (q (q (q (q (q (q (w 0xaf44c4c5af0d41 0x55c0a8498b8b22 0x17e630985f8931b 0x1c2a4c7c3d1077d) (w 0xf0c1db499181e2 0xb8415c4993866a 0x265e0ba881e932b 0x126a4ccc0c90291)) (q (w 0x16424cdc3a9074a 0xda4277480d901a 0x185e30b8324933b 0x267e0ec836909d9) (w 0xccc42e837b0779 0xdfc23384529343 0xeee19a83ba9347 0x10f421480bb0d99))) (q (q (w 0x186419249a5885a 0x186634e8590864b 0x1a761bd83c90779 0x130426381c509a1) (w 0x26a634e8332934f 0x116a320c6470c81 0x26242c849ab824a 0x139c026838a9313)) (q (w 0x3ac0aa49ad89d2 0x26264c482b8935f 0x111a4d8c4770b01 0x258422349b381d6) (w 0x106425049618b22 0x214c2c049b5893e 0x26e619d83b4936f 0x9f22aec4bb0ab9)))) (q (q (q (w 0x6340fe427d831e 0x8060c6820083fb 0x6fa0ffc18d03fd 0x63c13d41bf8316) (w 0x80e0c6820284f7 0x136228bc4b90a2d 0x12e428d44d9896e 0x145625c85148a37)) (q (w 0x7aa255c1910955 0xc7c1bb41eb830a 0x7b60c281ec86ef 0x1342267c4af099d) (w 0x12cc2a944d1895e 0x154625985508aa7 0x6da13bc18704ed 0x12c428041b78306))) (q (q (w 0xfee19083fa8a03 0x7a21fcc32107f1 0x60c0dc41e9830a 0xd0e18e83428373) (w 0x23ea254c1890951 0x122c3fe48fb8972 0x232e46588ee8ffb 0x22fa477c30b1331)) (q (w 0xc7c4b248bf830a 0xfa619083e892cb 0x1fea449c3271125 0x123c4d247fb8b2a) (w 0x168e2d180009333 0x22d2c5a50001 0x167c000459d8b3a 0x62d080008b3f))))) (q (q (q (q (w 0x64a2d0c5c90325 0x17340c945c98b96 0x17362e781928b97 0x16420c9c5d10325) (w 0x191c2dd45918d42 0x16f630985bc8b77 0x17522e7c68b0c91 0x1a2c2ec45d18d16)) (q (w 0x1676346859c8bab 0x167a2e4c68d0b91 0x1a1c2e5459f8d0e 0x176634386168b97) (w 0x1732000c66b0001 0x19142d945cd8cd6 0x168e32285a28b67 0x177a192c6450649))) (q (q (w 0x18242d245df8c12 0x62e0c5800e8b4b 0x3a0cbc197001d 0x63400741918322) (w 0x63e0c7800e831b 0x3a0cac195001d 0x1cfc00746098e12 0x185e3a5800e8c27)) (q (w 0x3a322c747001d 0x1d0c00746478dd6 0x3e355800e8c93 0x692003c0070349) (w 0x340d2400b8016 0x12b419184a8801b 0x12a61d288fa834b 0x1a4a335c48f11dd)))) (q (q (q (w 0xcbc4494687891e 0x1a3644484c08d17 0x18c422581450855 0x1a4e4c0869b1106) (w 0x1d54350c36f1371 0x1bae44186228d57 0x1aaa384c5ff0571 0x2652355c3c307a2)) (q (w 0x1c0c7473f81f2 0xdbc4b147438016 0x1d2e1d485368e8f 0xef2406c80d0a4d) (w 0x3ac0a8488986f2 0x16fa477c4491127 0x3c433547098e12 0x258e442844a91f7))) (q (q (w 0x22ca4cac8930e15 0x26962998539043a 0x1d8c4b586610c31 0x87c28b49b98ec2) (w 0x149a4dec5851377 0x26fe1e183d30fea 0xc6a4e0c2e70b4d 0x211c22449c3913e)) (q (w 0xb8423180f90aee 0x271e0118152938b 0x272619e83370c29 0x257a4e5c10d02a1) (w 0xe741de495f88c6 0x1a6634c831a939b 0x11f41ec817d093d 0x27462d2862c939f)))))) (q (q (q (q (q (w 0x2c00680070e4d 0x274e002812a8e4f 0x25724eac1df1001 0x13cc34849d781e2) (w 0x2032348c7610ec6 0x243c34a480d89e6 0x270e0bd89c293b3 0x5dc0b8889f13b1)) (q (w 0xda447749db82ae 0x264422448ef89ce 0x139c1b4875911de 0x26461fb896491df) (w 0xfc435586eb0889 0xf443aa836f0912 0x13c444188ee8d57 0x1ffc2bb86911302))) (q (q (w 0x1bae3768767113e 0x16c4223830b1329 0x125c375868f0c76 0x1d5c1f8875108ba) (w 0x2522185c7650eb2 0x3c438586eb82ea 0x1ffc4c08883088e 0x1d5c1f8830b136a)) (q (w 0x11dc22e88d70ea2 0x11943ac84790dda 0x25143b2875d0666 0xc2e3ae833308ca) (w 0x130422286410ca5 0x159a477c36f0676 0x1d844d689498a56 0x1d7c3ac83d10d56)))) (q (q (q (w 0x265627885368d57 0x2776436823b0aee 0x227e44f89810ff6 0x1aac4da81570ffe) (w 0x11dc3b3845d0eae 0x235c23284790dda 0xccc20e84190616 0x11944a287650eba)) (q (w 0xefa185c75d0666 0xe3c355c0030692 0x111a4efc3bd128b 0x14fe2ba873f0a7e) (w 0x161239fc4f109cd 0x85c28d49e1882a 0x279627384ef13c7 0x19b418d8901137d))) (q (q (w 0xf4c3fa85b10c16 0x279e05981529203 0x26b24f4c30b0939 0x198431949eb8a06) (w 0x129c21284dd13db 0x27be1f8836f0676 0xef24f8c12108b1 0x57c4ae49f388a2)) (q (w 0xccc21a89e882bf 0x2fc21549e98eba 0xfc434d86cd0c62 0x1d443ab833b130e) (w 0x10d418587550ebe 0x1d643ff875d0666 0x26f42c049f58eca 0x252a4fbc555137b))))) (q (q (q (q (w 0x182c3fa89011386 0x126c3b183d30b62 0x10d418589f51212 0x27a40ab875d0666) (w 0x15542c047f58ffe 0xf9c1b484529203 0x18a421583b51387 0x2fc34d88170c62)) (q (w 0x1d5419d89870d9a 0x1d7c21a849b0786 0x27924f4c7570ea2 0x13cc4df49f58706) (w 0x16c433689f50ec2 0x7f24dfc7630ad2 0x116427788d90582 0x160410f85170706))) (q (q (w 0x26fc3b385550b0a 0x126c25589e91212 0x10d418587ff0fea 0x1a52255c75d0666) (w 0x3e429f47f585ae 0x16ac294453f88c6 0xba4306894c937f 0x26fc18d494d8b1e)) (q (w 0x1d44375888e937f 0xc2c21a84ab093a 0x111a185c75d0666 0x161a255c0f108c6) (w 0xe7427346eb8522 0x1c9e3ae8726911f 0x1d841b784a709b9 0xcca4f4c4f10a06)))) (q (q (q (w 0x19a2240c4810906 0x106449d44838b4e 0xd5c1a985329277 0x14dc1ae853493f3) (w 0xcf4009842893f7 0x27fe01c859893fb 0xed401e80130b49 0x10a404483fb0c5a)) (q (w 0xe7c1c6462d884a 0x280e14b82769403 0x2816282837f09cd 0xe661cc839309b9) (w 0x9f2503c5a70cb5 0xb34504c2c90516 0xd6c1b0882c9417 0x116404e840086c3))) (q (q (w 0x119c1bf89a3141b 0x24bc24f49a3865a 0x284619d8424941f 0x126c1ee83d70615) (w 0x28561c684589427 0x25a42008009013a 0x140c46b89ac942f 0xf1412685289433)) (q (w 0x3a404780b09437 0x169c34240b181ce 0x11cc2378332943b 0x13bc1d489e288df) (w 0x176c0f5447389ce 0x8ec18d49e38b96 0x1bb444f8766943f 0x28862868580913f)))))))) (q (q (q (q (q (q (q (w 0x11641f3836904c1 0x30c215426188ae 0x14142734a2387ea 0x289e2698332944b) (w 0x1fde20c83a30fed 0x114a514c5050a65 0x22ac2c34a0d941a 0xb5c41d48ab8a16)) (q (w 0x153c13585449457 0x1d6c2ef85a703d2 0xbcc2c345df8e4a 0xbc42c24a2d8a16) (w 0x26c13e4a2f8aae 0x2832518c2c50592 0xc2c1da832906d2 0x18a43ab89a30676))) (q (q (w 0x126c1e1875f102e 0x150a51ac7591467 0x177c1f3861b0a9a 0x114c26584cd040e) (w 0xdb4293852309be 0x19ec32f836906e6 0x1a6c4c089b90cda 0x1d6c3af84a70b62)) (q (w 0x126c1e187650ea6 0x1d9c51a876109e6 0x148e3ac8a130ec6 0x20fc2efc1751295) (w 0x284e22781509297 0xba43fd85210aed 0x14860ab85b10d1e 0x24bc41f8157113d)))) (q (q (q (w 0x1484250489f8eba 0x11cc1b483b50786 0x1d5c19d889f0ec6 0x11ac376845d0ece) (w 0x1d7c40b862911ae 0x148c23284670616 0x17540f445218eb2 0xdcc26f8a358b42)) (q (w 0x13cc17582e105da 0x252c3b186911372 0xcec26084c7038a 0x11743b387250eb6) (w 0x1a6c327846b0dda 0x1d8425389810cbe 0x119c185875f0eca 0x252e3ab87590a46))) (q (q (w 0xbac176836d1001 0x10ac34889b907d6 0x7143a880c9113e 0x1d6c19d84c1098e) (w 0x11743b387250ea6 0x18d41a5846b0dda 0x129c34d864f102e 0xc2c3af87650ec2)) (q (w 0x1d64291846508ce 0x14843ab894b0e16 0x7142348a32838b 0xe6c50642eb8eb2) (w 0x11a424d832d05db 0x150a290c759038a 0x285a291c69b0cf6 0xbac290830b0652))))) (q (q (q (q (w 0x1d641d781c508d2 0xcec2538904838b 0x1fec11d875f0a76 0x193c0b886ed13b6) (w 0x55c3b387610d36 0xf9c4ad42eb893e 0x2ec0a4842701d6 0x55c17585218e16)) (q (w 0x2834403839f093e 0x1b342338435085a 0x205c31a85ad087a 0x1d643ae891f1346) (w 0xbae3b281c50eae 0x5dc4ec89370635 0x1594167852102ae 0x127c2c0858702ae))) (q (q (w 0xbac5068807073e 0x205c30585ad0c6a 0x119c3ab86cd0b62 0x10b448f8435087a) (w 0x7163ae8759038a 0x1572175c4c90989 0xcb418542918522 0x11744d945218652)) (q (w 0x1b340ba8987029e 0x2cc06480bf0e16 0x205c31a86410856 0xfc43af87510676) (w 0x1d5c3b281c5075e 0x1c96497882c8d23 0x28421f6c3ed1321 0x24bc514475387e2)))) (q (q (q (w 0x200634f87528eb7 0x1a4421687570ebe 0x5220e2c765038a 0xe7c22946918172) (w 0xe8c199489f8752 0x24de1b483ba920b 0x283229fc2e10a7d 0x252e4fa8473065a)) (q (w 0xcca4c3c3830779 0x104440249918a0a 0x27661bc8a0c9367 0x20124edc21703f9) (w 0xcca508c41d082a 0xcb44ec49f793ee 0x11c4480833293b3 0x252e1c1894a9203))) (q (q (w 0xd24011801f01c9 0x26ce20c89b29453 0x169a512c37b1449 0xefa519c2470496) (w 0xcd42604a3786ae 0xc9434185509473 0x28ee1ce8918864b 0xeda50eca1d0aa1)) (q (w 0xdec1e54a3d86ae 0x28fe1cf85328797 0x26921e4c3c911a1 0x29061e788d189a6) (w 0x24ec1994a438666 0x54249dc50306c2 0x291e1e08a458096 0x2692524c0c90ff9)))))) (q (q (q (q (q (w 0xf541df4a4b947e 0x9de2f78276949b 0x138a2f7c34f0981 0x5b40a841e783ce) (w 0xef41b489b8949f 0x19f631a867c9373 0x26ea528c54b0a8d 0x26ee2c28581074a)) (q (w 0xde442a89f308a5 0x294e1a283be93e7 0x109252ac3f1084d 0x249c1854a5787e2) (w 0x1d5c34f899894b3 0x148442e83bf066a 0x1c2c3ae81c50eaa 0x217424d849f02e2))) (q (q (w 0x1d740e287550a42 0x148442e89289333 0xc2c3ae81c50eaa 0x10aa185c99908fa) (w 0x1d92494c445110a 0x1d5c05d892907e2 0xef41df8369066a 0x7143aa852110ba)) (q (w 0x5ec38586cd0eba 0x11ac3ac830b02e2 0x295a185c99908ba 0x1a7e1df83350d3e) (w 0x1d5a366c9cd0909 0x148442e842d0d3e 0x1d643ae81c50eaa 0x210e42182ba8d3f)))) (q (q (q (w 0x217434f86cd0935 0x7143aa875d0a42 0x222448f430b8616 0x1d54290885d0d9b) (w 0x2666185875d038a 0x252c3b084a71371 0x148442e875f11ae 0xc2c0e287550eba)) (q (w 0x261c52149b98ece 0x119c4dc875d14b7 0x217418589990936 0x1d740e287550a42) (w 0x119c506430b8eca 0x1a7c3b24999923e 0x3c42ef870a8d3f 0x1d643ab83f112c2))) (q (q (w 0x1bb43b2845d0942 0x217434f849b08fe 0x7143aa875d0a42 0x15e42b345df8616) (w 0x134c376c5330d3f 0x26e624d88530e17 0x11a424d89f314b1 0x148442e830b0bbe)) (q (w 0x7160e287550eba 0x1d9a185c5570acd 0x177e0e285218b2a 0x128424f843910a5) (w 0x1254284858093e7 0x160252cc91f0aca 0x165c3b14a5d8ac2 0x1a32530c1c514bf))))) (q (q (q (q (w 0x1d8419d8753094e 0x14cc2648a590ebe 0x247c28687570eca 0x27cc4dc875d085a) (w 0x177c3aa87590eba 0x14ac2c049b994c2 0x1a84314866294b3 0x19c43ab89e90ec2)) (q (w 0x1d542aa875f0b02 0x1d7449784770786 0x177c53089b90eca 0x16bc15d47598eb2) (w 0xccc1d485328ebf 0x14cc2b285808ec3 0x165c3b189b98a1a 0x10e448f8853078e))) (q (q (w 0x177c3ac81c50eba 0x165c385876293d3 0x27a424d875d10a6 0x297a385c5df038a) (w 0x1d640e2870b07a2 0x1d6604f84008e17 0xbe40908457059a 0x96c356898502e2)) (q (w 0x14ec10c81ff0e4e 0x155c2b285970ec6 0xe7c1c085870b02 0x247c21a89a3141a) (w 0x1d9c234849f0eba 0x71438587550b2a 0x247c21a82ec8703 0x16543b384690702)))) (q (q (q (w 0xbb638581c50eba 0xbb4385875d0d99 0x14ee1e3891e8703 0xbb6176875d0702) (w 0x71424d84690a41 0x24020e2c2ed0e16 0xf5c1ee85551292 0x1d742ef8a61125e)) (q (w 0x7160e282ed0e16 0x1c32176c0f9088d 0xe060ab815d02a2 0x14862d085d503d9) (w 0x1caa2efc2350ea1 0x7dc16646ad8216 0x1c2e03187508d9b 0x15da393c0490319))) (q (q (w 0x434356475585c2 0x1d760fd82cc8d5b 0x1db22d5c5ab122d 0x184127476380e2) (w 0x15d22f5c5c90bd6 0x16823b3c2e3050e 0x168a4c2c23d047e 0xcca4f4c0fd0202)) (q (w 0x126c52fc47d08f2 0x8f411f819294c3 0x2996090845a94c7 0x299e164828b0599) (w 0xb34475828b000d 0x8d411c81cd0592 0x34005872a839b 0x1db2534c0070eea))))))) (q (q (q (q (q (q (w 0x95c11a4a6b80c2 0x29be0fb82c894db 0x7dc43f852f0469 0x46c066815490ff) (w 0xffe20883fe94e3 0x29ce47681bf0471 0x221a53ac28b0b09 0x8e2443ca5707e2)) (q (w 0x10643444a77804a 0x116404e84528d13 0x29e61c783bc813b 0x1d6e21a875b123d) (w 0x54253dc257046d 0x29fe0878a7d82e2 0x2a0620c841108ad 0x2a0e090849502a1))) (q (q (w 0x2a0c22b80990801 0x208409081551502 0xd22541c3030e1a 0x1db41de880906b6) (w 0x1984271836906de 0xfc425384270c66 0x10b43ba877d0eee 0x1dbc54187710b1e)) (q (w 0x7dc21a87790166 0x1404b82cd03b2 0xe3a542c7ff1042 0x2a1e1df83c10736) (w 0x129c3a989ed09c5 0xdbc216877d0eee 0x7dc3bc8a870eda 0x8c0e68a8983b2)))) (q (q (q (w 0x36c54280d30006 0x20842c7877502a2 0x1dc4181870d0ffe 0x8e206dc76f1506) (w 0x1cac01080231512 0x163c06d811d012a 0xc0c38687ff1042 0x36e541876f0ee2)) (q (w 0x1dfa542c17502a5 0x258c3a94a898b0a 0x2214212496387e2 0x258c3be4a8b8896) (w 0xdbc0aa80eb0eee 0x1c342c7842d0eda 0x1dbc54187710606 0x2a22546c77901b6))) (q (q (w 0x221c2b0845d08c6 0x9411c82c10efa 0x2a1c377872b066a 0x3ac08e810f0232) (w 0x163c2168a8d02aa 0xc0c38687ff1042 0x36c3b78a830ee2 0x9424c83be910f)) (q (w 0x8e408e81190e56 0x2a260fb815502a6 0x1ddc46b899d12c5 0x7dc3ba81cd01d6) (w 0x47408c872a839b 0x13a41cf838a933b 0x26740aa4a8d89de 0x10b4544876d039a))))) (q (q (q (q (w 0x1dc4181870d0b1e 0x221c06d876f1506 0x36e3be88210ffe 0x127a0e6c77514d1) (w 0xe74490488787a6 0x502490c3bd077e 0x34a048c13f0122 0x73c0df413f8046)) (q (w 0xb2404d82c494d3 0x2a2610c85369507 0x1b9a238c47108ad 0xa3413e4a8f85d2) (w 0x172e2e5861e9523 0xbea30fc8cd1075 0x25c0c748cd8516 0x116420989049527))) (q (q (w 0x664100490588b6 0x2a564648a73037e 0x282a54bc2091179 0x16ac5154a9983ea) (w 0x62c11c45ab849a 0x5a441d4a9b831a 0x276c2734a9d85aa 0xcd426349db89de)) (q (w 0xef41a98904953f 0xe0c27743538782 0x6cc0d588bc9543 0xba430689129547) (w 0x2a9613885468c1b 0x1682553c4f109d9 0x13242614aa98baa 0x2ab633c85469557)))) (q (q (q (w 0x22f2557c5e90459 0x1f5a558c323095a 0x2ace25b84b90a66 0x238a148c57d0521) (w 0x11d422c457d8236 0x104c22c48e38222 0x26ae4d58ab58802 0x11c247cc34511f1)) (q (w 0x11c6194846d13c2 0xada4f0c3cf0691 0x99e182826705b6 0x21040ba82a3128d) (w 0x128423c885c85b7 0x2ade21e8305893a 0x1cee06680cf0e75 0x210415186d702a6))) (q (q (w 0x161a55cc2db090e 0xb6c43145138a26 0x213c29d89f285b7 0x2ae655c88629577) (w 0x248255ec92710a5 0x2afe3fb89218832 0x264629b88a71321 0x2b0624e853b093d)) (q (w 0xe1e00183870b35 0x10e41be83490771 0x215c0018865123e 0x2b0e25387c486fb) (w 0x1282562c3570691 0xd24523437d86fa 0x2104001837d079a 0xb6c55c837d90ae)))))) (q (q (q (q (q (w 0x2ae61aa8348948f 0x22f2431c2a310c5 0x1512027c04f00a2 0x134c2994051894e) (w 0x13a41cf84ee958f 0x2b2e030871e9593 0x1ea4566c0630d7d 0x18c03886a6959f)) (q (w 0x1c4402f86b295a3 0x3242134ad395a2 0x1c4407786f295ab 0x3bc3804ad78f02) (w 0x13a256cc78d0e3e 0x165c3f84adb8a0e 0x128409c848495bb 0x240c2c84adf8936))) (q (q (w 0x1772570c2d71207 0x185a571c1e90b46 0x2b963ed800b000e 0x2c003818d0465) (w 0x2b9e00580070316 0x1dea574c11b10ed 0x2bae1e183c50a6e 0x117423185870efd)) (q (w 0x2bbe08e82c895db 0x21ca573c00d15cd 0x2c30448738606 0x1c640068719000e) (w 0x14e41d288b295e3 0x23ac16448b38a6a 0x2bce1798a3091d7 0x23aa57ac50b09d1)))) (q (q (q (w 0x24bc29c48eb83de 0x2be62788aec95ef 0x54257dc36f0769 0xe9c0a04afd91e2) (w 0xe320a0c47d093e 0x1de257fc45b12b6 0x2a4c0aa4b0185fe 0x127449984849607)) (q (w 0x1dbc1848756960b 0x2c2619d876c960f 0xfa2585c4a70eed 0x145a1b5c37106d6) (w 0x6ec11b43e98752 0x2c3e0fb8a8c961b 0xf0c31386a10eed 0xdbc22484a10c7e))) (q (q (w 0x163c54380db0eda 0x20445808023023a 0x4843b881530042 0x1ffc4ce80eb0ede) (w 0x117406d849c8d43 0x840a940db8d42 0x54417f80da8d43 0x2c060fb84ee81b7)) (q (w 0x1212588c0211021 0x24e4589c3270652 0x160c1f48584962b 0x2c5e1de871087d3) (w 0x8c206dc0db10e5 0x94e12982318376 0xcca58cc43d0939 0x8da58dc3d907be))))) (q (q (q (q (w 0x7c456d4b1d8042 0x96412d8af083e3 0xa040438a02963f 0x140c37586709407) (w 0x2c8642985868dd7 0x2c8e2ab82f10b05 0x220421c84d50dd9 0x14742b4871910a6)) (q (w 0x22062aa85668ddb 0x1554592c92f0935 0x135438c8567164f 0x143448f4b298dda) (w 0x160a596c5811657 0x296424d4b2f8a06 0x155c18584d310a6 0x296638c8b2915e2))) (q (q (w 0x15fc2994b298ac6 0x155c59585829663 0x2cae38c87f71662 0x296459586ed15e1) (w 0x1c6459646ed9652 0x1bb63768a590ac2 0xcca52cc36f0891 0x45c22b43e187c2)) (q (w 0x2cae22e85869653 0x1862596c3d30779 0x24a2401c4a71006 0xcb41f2492987e2) (w 0xd7c0194b318652 0xc9c1f9883e8067 0xf441f18ad29667 0x295433e8548966b)))) (q (q (q (w 0x73c11b467d87e2 0xc9c52041cf83a6 0xc9c1c787f89483 0x2cde26a88b28ff3) (w 0x2a4a348c1590d21 0x2ce616382c903ea 0x15a59dc2ff0edd 0x11ac4184b3d808e)) (q (w 0x2a605480e8967f 0x1caa535ca6b0d5d 0x161a5a0c0cd019e 0x8742544b4385f2) (w 0xa4620e82908953 0x6fa28cc4b90a31 0x16545154b45804a 0x245e2c989169457))) (q (q (w 0x2b1a3a1c00d0e85 0x164c48943cf879e 0x2b562478ad49227 0x25d252ac48714a9) (w 0x122c2554b47819e 0x257e244895e8957 0x288a3a9c4890ea5 0x5644eb4a23891e)) (q (w 0x249e1ad892693af 0x1a2a558c1891561 0x12cc192468b865a 0x20062448800864b) (w 0x2b8a2d5c5970b55 0xcc42384ae3830a 0x2cde0cc8b3688e3 0x25324fec48d13f9))))))))) (q (q (q (q (q (q (q (q (w 0x12244b1494d8b26 0x2a2e2438a8a92c7 0x1fd23b3c5950ecd 0xbf457047f585fa) (w 0x2a8e0c18aa295c3 0x23ba4ccc4351331 0x124434948ef891a 0x34400280d48923)) (q (w 0x3562438a5681a3 0x1d1a349c0091531 0xc9c50c47478912 0x1fd62ca87f49433) (w 0x24a252bc59515c1 0x12344f74929890e 0x2a6610b851693df 0x2b86025844f071d))) (q (q (w 0x274a5a4c4a70985 0x2d2e0aa89d38006 0x29a25a6c38306a5 0x80411a4a69804a) (w 0x2d4619d84c4969f 0xe2a5a9c1a7046d 0x27841e04b558736 0x132445949e1877a)) (q (w 0x12dc25c853496af 0x1eb419d87e696b3 0x2a1c3fc834896b7 0x2d7e51d849e96bb) (w 0xcb420983e50935 0x1340fe4b618652 0x133a5b1c4e909ce 0xda41dc44cf940e)))) (q (q (q (w 0x2d961c188c8940f 0x146e2748ac90a35 0x2d9e005800d1535 0x209a5b4c36f09c5) (w 0xd9401a482783de 0xd9604a82c6806b 0x161a5b5c3f10a85 0x1541104b6d88d2)) (q (w 0x2dbe0fb84e880ab 0x1045b8c2091469 0x13242b34b73830a 0x237e46f83c096eb) (w 0x2a0c164804b0251 0x13641ae8a3c8097 0x2dde24c83bc947b 0x4c405180a5009d))) (q (q (w 0x19bc48b40a38266 0x113c02540a59226 0x146c10e84e88097 0x19be1b4845a8263) (w 0x14e25bcc04d0779 0xcec3884b7b87a2 0x18b619d862c96fb 0xa4614884950acd)) (q (w 0xef25bfc2f1058d 0xefc3694b819476 0x1a625c1c6d5091a 0x1a8c27982e9049a) (w 0x29040ab81770dc2 0x11741c186df0942 0x11ac362858f0b16 0x119c36d84650666))))) (q (q (q (q (w 0x123c36384690dca 0x2e0a34cc3bd0daa 0x1194199869906aa 0x1a664a384670db6) (w 0x5a4174824d137d 0x251a4dfc58f0b16 0x1a6636d86991096 0x2e0e369848d0da9)) (q (w 0x3436546998d32 0x1b6c00386db0016 0x259e4b38584970b 0x3400580070c91) (w 0x1c0c64b878fa6 0x1c3994b89801a 0x2e2e3d1800d0016 0x2e363d281b10ed9))) (q (q (w 0x166a5c7c0ef0ded 0x40c5c74b918006 0x2e4e0df8236971f 0x1b5202ac20300a9) (w 0x1de2101c0c90172 0x5525cac76903c6 0xc5a74b9781a6 0x3e408186e6969f)) (q (w 0x2e6e07886f09733 0x80c36780bb0edd 0x2e7e005800e973b 0x2c00680070c25) (w 0x345724ba18f9e 0x2abe557859095cb 0x2e8e360805f0e41 0x18625d2c3d50a71)))) (q (q (q (w 0x2a5a5d3c2fd0b26 0x1a4254bc22d0076 0xbf44c4469181de 0x2ea60fb88ec9313) (w 0x2bd25d5c15d0cd5 0x90c18d4af583e6 0x2ebe137829c975b 0x8d2042c2fd010a)) (q (w 0xa1c0c941318262 0x2a92143c4b30386 0x3bc4c44aa587e2 0x1c6a5d8c71310c2) (w 0x21825d9c6dd02c2 0x5d441a4bb582ea 0x210e4218448976f 0x2ee63d9892f0779))) (q (q (w 0x2eee35a805f0e25 0x20e24e0c2e31381 0x21825dec151021a 0x7b25dfc8411296) (w 0x206c2624bc18076 0x2f065e0822c898b 0x1c4a5e1c19f0a35 0x21da5e2c79d00e2)) (q (w 0x198426f48778216 0x2f2607f8598978f 0x237a5e5c38312fd 0xbf42d84bcd84c6) (w 0x2f4627283bc979f 0xe0c48484651771 0x16444308841177e 0x1b542b488d7087a)))))) (q (q (q (q (q (w 0x1dbc2ca82fd0546 0x1eec13882b70b5e 0xb5c3b782fd0f6e 0x2f1c5d34bb983b2) (w 0x1d7c2c84bbf89e6 0x2f4e0bd88308ebf 0x2f5622e87af0dea 0x2f5e12a82510e6d)) (q (w 0x2740bd8049024d 0x21041b48ac108b2 0x295c270845d10c2 0x19843d984f31226) (w 0xadc2fe868f0c06 0x1e0c0ec82d705fa 0x21841b4897e97b3 0x1ee447e8a5709c6))) (q (q (w 0x198415186d517b2 0x1eec13882b70c06 0x1dbc17e81d91772 0xefa5dcc78305ae) (w 0x8ec11a4bd993f2 0x14141bf84ec97b7 0x21841c1884086ff 0x2f7e1e984a097bb)) (q (w 0x40c0778bd50aed 0x16c44c4868f01d6 0x13c415186d517ba 0x1ecc46b84e909de) (w 0x1c4c16b859505fa 0x1dbc3dd82710f6e 0x2f8612686b497ab 0x128424e84791635)))) (q (q (q (w 0x2f964e783f317c7 0x58c0ae86b50dea 0x58c2d54be782ae 0x2fa61e183d30d6a) (w 0x17342a6862b07f1 0x3ec08185450a92 0x295c4c4867903be 0xb5c2ca82fd1302)) (q (w 0x18ae2328a4287f3 0x1ecc1e889091112 0x9342f98a9c97d7 0x117435a86f51226) (w 0x128424d817f02f6 0x10f45f587b917d2 0x1b541fc88611082 0x129c150829f0546))) (q (q (w 0x15a439a87b10f6a 0x136c38982d70b2a 0xfe63b787bb04e2 0x2f525f4c0150539) (w 0xfe63c18bb907f2 0x58436a87b317cd 0x5360ab814c9773 0x293e0758a4f1285)) (q (w 0x2784273852f11bd 0x128246fc383130e 0x2a1a4f0c3d102ea 0x29cc0018bd5804a) (w 0x12441c4be78472 0x25457e88cb0042 0x24aa5f6c15115fb 0x26244cb8a85019a))))) (q (q (q (q (w 0x2f6a495ca4f070e 0x295c3fa8a4f83b2 0x1654495885717b7 0x237c4a5492b85ae) (w 0x219c0a848df91ae 0x1e745ed8bb5103e 0x237e2b4892b11be 0x5d44cb837d1529)) (q (w 0x241a1bec78317b6 0x2a12495c175087a 0x24ac5ed8bb517da 0x9c43d988df06fa) (w 0x1e0c15186d50f76 0x207c303437d8ede 0x25457e88d91072 0x55c3b7815302a2))) (q (q (w 0xdf61fc88d706fa 0x8ca1fcc3c71111 0x250c4c44233834e 0x24ae303876e91bf) (w 0xfca4a1c0c70b31 0x8ec41d4a95878e 0x2ed642e849a95fb 0x154a5edc2fd0d29)) (q (w 0x5ec58c45538816 0x2fbe26a856697db 0x24240bf8be10f71 0x2ec441d843d10a2) (w 0xae42fe860b0f66 0x9c417e871301de 0x2ec616a876f0f76 0x1ad40bf83e30945)))) (q (q (q (w 0x10f4484879d00c2 0x1bd45d885970f72 0x1c4c1be87bd17da 0x9c43dd4be18f06) (w 0x2fce3b7878317e3 0x2f863b78be10c0d 0x22de07782fd116d 0x954269830b0e6d)) (q (w 0x1ee4429843d04a2 0x1ecc11d883b0b2e 0x31c01b85988617 0x210201bc3070182) (w 0xdc2d04bf588d2 0x16ec2d68133041a 0xa8414f82b90c0a 0x1cd43d887930636))) (q (q (w 0x3bc22e876f05fa 0x4ce2698af6806f 0x165c3dc885308ee 0x1bd445b830b006e) (w 0x2fd438987b308fe 0xb5423f86f4806f 0x1c243484037806e 0x11fc37a82d501de)) (q (w 0x2f845fa80370daa 0x1dbc3c182fd17e6 0x2ee4389837d0f7a 0x10d424e40378e26) (w 0x207c5de420d941e 0xdc185c16d10ee 0x2f6a2ddc76f0c0e 0x5d401b469185aa))))))) (q (q (q (q (q (q (w 0x22de17e88f28e13 0x1c2458c48f38f76 0x127c21b8b1a95ef 0x23041c64b19893a) (w 0x2bdc4954bbd82aa 0x1dbc384860695ef 0x262443388588e13 0x1ecc40f815101d6)) (q (w 0x1c243dd82710c0e 0xdc1be87bd0ede 0x1e0c2dd86f505aa 0x1c2613889888b77) (w 0x11dc4978bb70c0d 0x16ec2cb87b910a6 0xdf43de876f0f66 0x168201bcaf7006e))) (q (q (w 0x90c3fa42dd85ba 0x16ee1f1898286fb 0x90421e87b90d6a 0x2ee43fa892b0486) (w 0x1e0c3ab87bd0e26 0x51c4794859806e 0x219e0d887b4828f 0x28ac30585fd028d)) (q (w 0x2faa0a3cbb905ae 0xf8c4c38889123e 0x90c12087b90d6a 0x21644308841028e) (w 0x1dbc3c187b30e26 0x51e3de80370eae 0x1342175c33505d5 0x134626184c7069a)))) (q (q (q (w 0x17e413780851311 0x22f2042c2fd0b22 0xa7c0f081db00de 0x16442f4822d0542) (w 0xb5c0d8808505fa 0xa54116426f8b2a 0xbf42ca85910bd2 0x264425045fd94ae)) (q (w 0x1ad40bb83e3136a 0x8ec12182410f72 0xea419948598f66 0x1ad2453c537114e) (w 0x64c5ef85a300b6 0x9bc0f081db0f3a 0x1ec43c980850bfa 0x6c416b85950e6a))) (q (q (w 0x17fc5f882b680b7 0x21617e822d0bc2 0x2784497846510ad 0x5d424e84a10f66) (w 0x17f65ba89be84df 0x217435a86f5083a 0x10f43d98bdf156e 0x2f0c05848f38786)) (q (w 0x1194199835f11ae 0x1ee4479885708d6 0x16c04281d904de 0x10f449984a1093a) (w 0xa7c15186d502ea 0xb5c3d981b10542 0x1dbc3da88590f7a 0x21616b808480b7))))) (q (q (q (q (w 0x127c48f83ab00fd 0x1ad40bb83e30942 0x8ec12182410f72 0x219c042426f8f66) (w 0x16c3db81e304de 0xdc3ab876f028e 0xa7202dc7830f7a 0x3ec5e44085828a)) (q (w 0x6bc0d485a1028f 0xadc133808505be 0x16442d785f91316 0x3044a1408585fa) (w 0x2f7c4e7891e84df 0x2f7c5af83bc85bf 0xbf40f1890290b3 0x23ce48f883e90cf))) (q (q (w 0x2174481c91f0941 0x247a4a1c47908fa 0x264624f84a108fa 0x15224dac3e30941) (w 0x6942a9c5450aa6 0x16842d385cf0d0a 0x1ac03285a2834b 0x26fe0ed822c8b9f)) (q (w 0x127a55bc5030a6d 0x161a57bc17707c6 0x2e743894b5f88fe 0x229e20c88a696eb) (w 0x25525e1c0630d69 0x11fc5e94bc98aaa 0x3bc08186f50f5e 0x26225e9c7b301d6)))) (q (q (q (w 0x1bd416a8bb117ea 0x2f144288bb902f6 0x1dbc3dd82710f66 0x64a5d8c71317a6) (w 0x30411685cf03b6 0x17942d681490532 0xc5c45b86030c0a 0x2ec42c583190622)) (q (w 0xa7c15186d517a6 0x1e4c38987bb0542 0x1e0c17e87350f62 0x16c01b87570ede) (w 0x16242ab80ae806f 0x5041d383a50122 0x127448f843d086a 0x1bd423f81711322))) (q (q (w 0x2463d982cf05aa 0x2ccc057c8530939 0x237a0a0c43d02ea 0x11fc234859710ae) (w 0x21440a0849d0f72 0xa8c36a843d02ea 0xdc3dd82710122 0x16c3b787830f66)) (q (w 0x13bc0248352806f 0x24626a873680b7 0x506109821d09d9 0x14dc29c8511144d) (w 0xc441ed83e08623 0xc5e0f182b68623 0x1ad412d82590e6d 0x129c2a4431980c6)))))) (q (q (q (q (q (w 0xf6e2418500874f 0x138a1f0c3950a01 0x120e25389810cbe 0x13b62d3865b09a1) (w 0x298a288c3f30935 0x5d442d45898b9e 0x216e48f849c8c07 0x2c6246fc3d9123d)) (q (w 0x4444184a2782fe 0x24bc4c84b1982e2 0x37403d4bb188f2 0x2f4e0f788b2978b) (w 0xbea5edc0591179 0x2f8616382cd042a 0x4262cf85b70211 0x10aa2dbc0710f59))) (q (q (w 0x7125f5c31d0642 0x8ec0d38229046e 0x2fce19d88d497e3 0x4225fac29f0b41) (w 0x27a25fbc06700da 0xa8c3514bf980d6 0x96c29c4bfb8d5e 0x1c3212dc3d509aa)) (q (w 0x2fc3634bfd8ec6 0x90c34a4bff973a 0x2e260058b889803 0x29524acc0c912b1) (w 0xcec401486b90d6 0x1f6c5724c038362 0x3016038871e95cb 0x280602684e51401)))) (q (q (q (w 0x301e38080f10f8d 0x1bca604c5990cc9 0x1dc2605c79f01f2 0x1852606c7af0192) (w 0x140944c0f81fa 0x345cf41298006 0x40c3b44b9f800e 0xc961a783249823)) (q (w 0x111a600c5971801 0x2d421f6c44907da 0xcec2634b518362 0x1e9c27987a89827) (w 0x1eb403186c2982b 0x1c0068646982f 0x4344bd4c198016 0x306e23a858692f7))) (q (q (w 0x2c003800d0c89 0x41408385a2801b 0x4041ba844a983b 0x307e1098b888203) (w 0x6c45a44c2183a6 0x3096038871a9847 0x1fa2602cc050f51 0x1c8a613c78d03c6)) (q (w 0x1eb4614c6c300c2 0x1ac407786a49857 0x363eb800c985b 0x2e7a617c33b0fc5) (w 0x30543d64b9f8d72 0x30c603887a4982b 0x1d625b1c50316c5 0x11d459482c708e2))))) (q (q (q (q (w 0x40c3e54471822e 0x40c35847598f22 0x30ce0a4805f0d6e 0x13ba2aec41d0ab9) (w 0xda439f4c3583f6 0x30e61c189da986f 0x30ee18387fd0ded 0x2b8260cc6fb1831)) (q (w 0x75401a4ae1873a 0xa1e0c18286806b 0xaea15cc2fd0571 0xbf415e42bb85fa) (w 0xad617e82b4857b 0x2bea15bc2fd056d 0x165c50d4afb8912 0x40624581009437))) (q (q (w 0xd920b7c16f1395 0x12bc2674365812e 0x133e2088b608917 0x2dc251ac1851469) (w 0xbf44214b61830a 0x4ce19481329087 0xf6a5b8c17917c9 0xbf44c543db8962)) (q (w 0x22ee0c388ba9317 0x1d7a188c1a10621 0x1234601475f85fa 0x11c617a847097cb) (w 0x14fa025c04b0591 0x594051453f85fa 0x5961958b328147 0xc5a52cc48914b1)))) (q (q (q (w 0x121c33e431785fa 0x19f62c9880c890f 0xc42406cb59114d 0xc245f2431184b2) (w 0xfb624483ec914f 0x2852244c48d0c59 0x2bfc2008413065a 0x85e10b8b888c5b)) (q (w 0xc1a50acb7d0e35 0x3e43824b338176 0x1e1423186f096fb 0x300e22e8a2697cb) (w 0x30f638f81590e01 0x201e24f88071419 0x119c58d83f30941 0x283a61fca2708ca))) (q (q (w 0x1f0a620c49d086e 0x310e2148a550676 0x146a5f5cbeb0f25 0x3e43e14c45843e) (w 0x11a424f4c478dfa 0x600082769893 0xce250803301d1 0x1aea13bcc3d0dc1)) (q (w 0x1843d44c3d80c2 0x31360208a349897 0x1afa220c44109c1 0x1843904c4f80c2) (w 0x314e07782b898a3 0x1843584c5585c2 0x31660d388c898af 0x316e5cc8b8f0e29)))))))) (q (q (q (q (q (q (q (w 0x8b262ec18d0a35 0x7dc0984c5f8486 0x318654982cc8263 0x191e08c810f0c8d) (w 0x115a631c1730dc1 0xcec3d54c6588ea 0x61c0c4854898cf 0xe9e1f883a698d3)) (q (w 0x29542148c670fc9 0x237410a8b6298cf 0xa361468a7498d7 0x115253ac3c9077d) (w 0x129c5b44c6d86f2 0x31c61ea881a98df 0x1eda639c1710255 0x247a63ac71d091e))) (q (q (w 0x20ac15d4c7786f2 0x276a63cca9d1057 0x31ee001838311ae 0x255263ec13712a9) (w 0xe0c27789f50582 0x32060b086d298ff 0x1822641c8530935 0x1c6a642c839091e)) (q (w 0x1c7a643c7b5091e 0x26aa644c7b9091e 0x116a4d5c009024a 0x47c2e94ab5956a) (w 0xcb41cf8a0c8ba7 0x323655c83be9917 0x14ca647c1f704b9 0x1c3a648c4b70972)))) (q (q (q (w 0x22da3c1c783091e 0x123c3b74c93915a 0x123c3904c958e1a 0xfe4448891e992f) (w 0x26aa64cc49b10c2 0x123c35349ab870a 0x16ac3c14c9b8d6a 0x93448b4c9d82ae)) (q (w 0x129c4b5865d0cda 0x325e64b87ba993f 0xf0c2298369193e 0xf4c64d83d11912) (w 0x31d44308c9910be 0xe641bb4c9f990e 0x16941678621014a 0x1041328273058a))) (q (q (w 0x152418f818503b2 0x197433b896b09be 0x93427989170cda 0x32744d58c850022) (w 0xf9c1fe8c97094e 0x10fc63a8c87193e 0x322464a83c3075e 0xf4c64d885d07a2)) (q (w 0x21845608c9910be 0x235c4a5431f9122 0x218464c83d1063e 0xe6615186c6863f) (w 0x9c445b88ad0a91 0x123c46c8721094a 0x325401b8783024e 0x235c63f44a581d6))))) (q (q (q (q (w 0xf9c1678137094a 0x20142c2809d08b2 0x2b044fb855517ba 0xf1c448885d063e) (w 0x218464c83d1079a 0x2ffc5ba431f9082 0x1bd424786e6894b 0x296a247c31f08d6)) (q (w 0x119c232884b08d2 0x18864488861063e 0xda414a8a9f076d 0x197433b896b0a8a) (w 0x162c2b8868f0c96 0x22c22b8c4f3094e 0xd5c1db836905d2 0x129c2b8854b0ace))) (q (q (w 0x235c4a58c7509e6 0x325c64386211912 0x11a442f884b091e 0xccc22e8861192a) (w 0xc7c233891f08ca 0xba4489431f9122 0xc7e18f8840891f 0x1a8a2b8c04300a5)) (q (w 0x12343d6462182d2 0x59c0b586a48c97 0x54457083bc8cef 0x18843624783863e) (w 0x1afc0b586e08c43 0x217e0ca8c5c9083 0x21861c7860f1185 0x217a052c24d0149)))) (q (q (q (w 0x192c3de41918322 0x1bd424686f28c97 0x20410d805690bf 0x22d418f405780f6) (w 0x1dbc246876c8103 0x5d4448cb830546 0x84c64748ad863e 0x14dc274853303a6)) (q (w 0x5d443186989163 0x324452148c3863e 0x8040cc8b449357 0xa441634a439192) (w 0x2a6c0aa80971486 0xd141ab844f14e6 0x230c46383bf077a 0x25e456831f02ea))) (q (q (w 0x1edc3dc848f0f79 0x18343bd48c78dea 0xa8c3bf87790dde 0x55c2c7858b121e) (w 0x1a6422e817702e2 0x11944d5831f02ea 0x22b4461846908ce 0x113c01181548c1b)) (q (w 0xefc1de80970692 0x230c456831f0c1a 0x25e45688c3130e 0x1b6a306c863128d) (w 0x31dc34cc7750546 0xc7c0ba82db141a 0x25c24d8435115a 0x215c4328b80812f)))))) (q (q (q (q (q (w 0x25c250849f0872 0x127c49a892285b7 0x218e04b84a10872 0x25c24f82db0f06) (w 0xb6c4c38862812f 0x5d424e4097812e 0x46408e864485b7 0xa8c17486c48f07)) (q (w 0x245c33a86110636 0x25c1e1858f0b16 0x7d4539458b849a 0x5c452f8ac08b1f) (w 0x19d604b83cd063e 0x1ebc12681691299 0x1ad41e8894f0f6e 0x19d437a809707a6))) (q (q (w 0x19d6523885710ca 0x19d43de885313ed 0xf1c1e883cd10ca 0x19d604b8a4710ae) (w 0x2921c6c39b0719 0x250449f80a585d2 0x24d4325892f1636 0x11741e1885f127a)) (q (w 0x11ac2328469012e 0x217e3eb83328c97 0x1ae43ef80a50df5 0x5a42c548638fa6) (w 0x1b822c5c6a30d8a 0x22b63bd88658546 0x162e151858b0dbd 0x1da2461c31f02e2)))) (q (q (q (w 0x230c3bc86af0b56 0x230e0ab80970786 0x1dfc49ac2a30dc9 0x230e45688c3127b) (w 0x230a49fc84b1581 0x224404b83d307a2 0x19d43eb893e9187 0x159a49fc09707a2)) (q (w 0x21744a0c4bb096e 0x19d44a3c49308ca 0x2b024a6c891012e 0x2244461894d0d32) (w 0x230e04086748d33 0x125c22c839b1779 0xc7c09080971186 0x125c0a848c38cea))) (q (q (w 0x19d418f8121012e 0x25c1e888ac929b 0x162a4a7c6991186 0x230c04b8a7f07a6) (w 0x162e4a7831f0d32 0x162c35785fd0ddd 0x126453f83d30786 0x25c2be815111ee)) (q (w 0x484461894d08ae 0x253c18f86750d32 0xf344fb458b927a 0x21a404b83c707a2) (w 0x162c448867508d2 0x10f4325849c8b17 0x19d418f858b02ea 0x24fc43189068bfb))))) (q (q (q (q (w 0x11a423585fd07a6 0x5d421e849d08ba 0xf0c18f86750b16 0x2c6418f458b812e) (w 0x192e08e89508bfb 0xda33ac2a30d95 0x235c4fa4699948e 0xf441e3858b0d32)) (q (w 0xc7a34cc0971122 0x12d448248638b8a 0x1834090838313ea 0xf1c1e883cd0d32) (w 0x162c04b831f1122 0x18340ba89308c1b 0x183234cc857063e 0x1cca461c31f132e))) (q (q (w 0xdc24688c30d32 0x183418f817515d2 0x5d442b808110ae 0x642040c31f0c1a) (w 0x207c01b887910c6 0x162c18f860d02ea 0x123604b808107a2 0x2740c8c81f0321)) (q (w 0x27d425a884b0ba6 0xf442468a470706 0x18340ba8081078e 0x2062c58097063e) (w 0x20423488690bf9 0x12744d1891e891b 0x11a4434889102ea 0x162c040831f10ae)))) (q (q (q (w 0x1ebc301892a8bfb 0x180e523831f0102 0x94131823718f5 0xbe446d819b032e) (w 0x48442e8a1112aa 0x116445585d310d2 0xe0c234848d013a 0x17f41e883d30c06)) (q (w 0xc7c04b858b0102 0x25e33b86208103 0xc7e36881670de1 0x1f2a246c0810b61) (w 0x574352458b96fa 0x1d1c38e45b182c6 0x111a2e9c7150e22 0x315a2fec0810206))) (q (q (w 0x18f42fe460382fa 0x2043fa45fd8ffa 0x1b5c0b386f68c1b 0x1c540ae86f68c43) (w 0x19de0b086c48c7b 0x20407c82e11085 0x13542838af08d33 0x1d2a399c5390a6e)) (q (w 0x5061ce81410746 0x1d2e489884714b1 0x19da3fac081179d 0x2041be467782ba) (w 0x211e4418a5886fb 0x260a42bc36f12d5 0x58c359486387be 0x140c4fd46b38e22))))))) (q (q (q (q (q (q (w 0x22ae5cc82b89123 0x1b9a34ac0810d29 0x1c8a461c6c702ce 0x19dc4614905951e) (w 0x230e0ae87048cef 0x305a495c3011759 0x24fe0bb893d8b2a 0x1c424a6c5950f95)) (q (w 0x24aa255c6f30956 0x6c435745f38be6 0x954586494f8d76 0x26ae0038b669307) (w 0x2b722f9c5f31225 0x7d40c64a478b2a 0x1f8c0d8877a94b7 0x1a6e040869a951f))) (q (q (w 0x2a7e1ef81770941 0x2b0637381690d4d 0x2c824b0c08112c1 0x2b864388add8a06) (w 0x5222d8c5b11581 0x20421241498102 0x11260408448884b 0x1112223c081088d)) (q (w 0x20421444458102 0x10ae040842a8853 0x112a213c081084d 0x2041da444b8102) (w 0x1fee04087fa876b 0x1642183c081060d 0x2044c045918102 0x205e04088169303)))) (q (q (q (w 0x262a30cc0810c31 0x2044be498b8102 0x14fe040853e92fb 0x7124e2c0811389) (w 0x20452b41c58102 0xbb604082ec94af 0x148a401c0811005 0x20434845238102)) (q (w 0x262604089888d23 0x2e9a421c0811085 0x2045df4ac18102 0x219e0408866961b) (w 0x21233ec0810cf9 0x20424140858102 0x2abe0408aae8907 0x1d7a58cc08117e1))) (q (q (w 0x204600475f8102 0x1c26040870896cf 0x30ea5bac0811885 0x2046194b7d8102) (w 0x2cce0408b329703 0x319a5c1c08117d5 0x2042e34ba78102 0xef41cf89448103)) (q (w 0x29722e3c3d10a6e 0x26e448f4bad873e 0x134c21c869e977b 0x2f3e2ca87f2977f) (w 0xf4448f8563147d 0x2b1c5df849a947f 0x1f6c6414bbf8872 0x1f6c5df8853177a))))) (q (q (q (q (w 0x25242c04bbf979e 0x10d41ee88530aaa 0x2f3c5df87db125e 0x2f3e31a8428977f) (w 0x12965ce84a50e19 0x10925eec5950f79 0x1a365ad87e70d1a 0xf441de8c9118ed)) (q (w 0x86c09a857097d7 0x4d629b83ad00ee 0x1b922b8c5950efd 0x16543f34bf18b2a) (w 0x222e44584249803 0x1a623efc5950fbd 0x292c1de469988c6 0x30ee2ca87ac9867))) (q (q (w 0x1c4621c5950e45 0x31762ca87ec98af 0x1b0a633c33b0855 0x248c24d4c758b2a) (w 0xf5c29589ac98f7 0x16fc4418446990b 0x1d6e3ad8566990f 0x1eb43cf83f10955)) (q (w 0x1ff45cd44ab8f3a 0x20342504b9b8292 0x1e3c51587f29913 0x1fcc1748702991f) (w 0x325e12686c0992b 0x1026204808d0c29 0x122a30ac50f1511 0x161c3f9448b8396)))) (q (q (q (w 0x53c08586169513 0x185a4bdc97b168e 0x5be06680cf02de 0x326606780cd0c2d) (w 0x164264dc80d093d 0x36c3c74c9d901e 0x4743ae4c9f85fa 0x3286246868e8ebb)) (q (w 0x218c3604ca38aee 0x214c381843b02d2 0x11ca652c7db08fe 0x18a43f583b506d2) (w 0x1f9440b867d0676 0x1eac46b87bb193e 0x16545db83c3079a 0x32940b187210fe6))) (q (q (w 0x297c0b287ef049a 0x55c3ed81690e06 0x5bc4bd4ca78d82 0x1a3c553875482df) (w 0x1e3c64f87eb091a 0x12408e87c90e96 0x25444988a4501d6 0x1c0c174859508ba)) (q (w 0x1fcc0ab8ca702de 0x32640a9416f994a 0x2f7a0b7c15702de 0x54c64c8043178a) (w 0x5bc3d583d302a2 0x1c0a0b7cca702ae 0x1c840ae874b96e2 0x5be65387db02de)))))) (q (q (q (q (q (w 0x55c3aac43d0941 0x329c0b787ef07c6 0x5bc3ed8a2682df 0x58c4c6872082df) (w 0x185a4bdc16f0d82 0x25ec085810d103e 0x1c840ab81690e06 0x5be0b786c102c6)) (q (w 0x26424bdc1d90ebd 0x55c3ed84791636 0x59c381816b0d82 0x1f6c42d816f0dc6) (w 0x5ac36089cf02ae 0x5bc37181670e06 0x29161808b6682df 0x24aa553c1e31315))) (q (q (w 0xd544a94b6785d2 0x26457f435586b6 0x7dc539435b8246 0x2f1624b83be92a7) (w 0xed264fc3f112c1 0xfc42254ca58786 0x324e6498aa4994f 0x39a477c4a711dd)) (q (w 0x1b8435f817f005e 0x5244eb80610166 0x5fc1ec84a29953 0x1b8435f885310be) (w 0x16344eb80611952 0x21ac4ae43d98fae 0x10f437281610176 0x194451c44a3885a)))) (q (q (q (w 0x295425386331012 0x292c4a684c90fce 0xef41bd8c770fda 0x5c439180bb1856) (w 0x10b45df8991139e 0x10f45f88bdd086a 0x291c3ef891f07ae 0x253407884a290d7)) (q (w 0x2efc2c683bd18ee 0x1f7c48f83d717ba 0x128e4358705148e 0x20240aa80231589) (w 0x128c621843501d6 0x247c1eb837b1496 0x2a2a251ca470fbe 0x25341f884a31036))) (q (q (w 0x10b45df836918ee 0x1f7c48f83d717ba 0x247c1eb83bd148e 0x1fb2251ca470fbe) (w 0x132434684a709ce 0x14cc1f887e711ae 0x2efc34483a9129a 0xf5c5ee8439085a)) (q (w 0x128c52387df123e 0x25341f8888a8d13 0x100411c8455034e 0x14c12e8009008a) (w 0x132426a821b00ee 0x14cc09a8537075a 0x2f7421a842d177e 0x1f7c48f83d7093e))))) (q (q (q (q (w 0x26644a64045948e 0x13c428287ed13de 0x2efc3f38b5b008a 0x30ec4358bdd085a) (w 0x1f7c48f86890946 0x30242804045948e 0x1374271820b0076 0x193431a865f13fa)) (q (w 0x1a3426083f50ca6 0x1fb425385330992 0xe44216851d177e 0xda461d879b0e9a) (w 0x1141cf8b5b0fce 0x291c3ef891f07ae 0x22c2029c4a317ba 0x162c621879115ee))) (q (q (w 0x268c4a6896301e2 0x28ec3f388d700a6 0x30ec0228369073e 0x2efc43587050946) (w 0xf5c5ee8439085a 0x165452387df123e 0x14e2b18a4a808b 0x1de0cd855d0eb5)) (q (w 0x32412e81771885 0xcd45a289290472 0xef41b484e5077e 0x15c403b8987129a) (w 0x2dec299896d043a 0x242422e83d1106e 0x291c5df80450fbe 0xcd405d8928826b)))) (q (q (q (w 0x5fc62183bf17e2 0xf4441b8bbf02ee 0x134c491894d08ba 0x291c48487df026a) (w 0x28a40c0421b808a 0xccc20f8a61106e 0x4d426983bd073a 0x1f7c48483d117ba)) (q (w 0x15c210eca47008a 0x8744f08bf1017e 0x253422e83351252 0x24241de892306d2) (w 0xf440228bbf0fbe 0x291c5ee813509a6 0xef41b4821b077e 0x4d65238bdd07a2))) (q (q (w 0x310a10dc39d0715 0x2fc0648bf102ea 0xe2e2ca8790843b 0x190c2d788b70ae1) (w 0x2264382858b05da 0x2efc4a683f10b2a 0x24fc62142ed948e 0x11425085950b6e)) (q (w 0xe2c58781c5026a 0x235c22e858d05da 0x2f74022849b026a 0xbb6176838a875b) (w 0x8744948369186a 0x15c45238bbf129a 0x235c22e84a1075a 0x11424d8c010676)))))))))) (q (q (q (q (q (w 0xeb65ee81351876 0x18bc33c8a510eb5 0x300419d83e70856 0x87426981351876) (w 0x126c3ef89230ae2 0x1142508a47177e 0xa8c5f8445597ba 0x16b43358c4302ea)) (q (w 0x116c07582bd0c0a 0x55c27781d908aa 0x9c45ee84a111ae 0x2efc1d685710716) (w 0xd9a22aca47008a 0x760df801d168a 0x71412e817718ad 0xd9e02284a10b1a))) (q (q (w 0x8e440884e508a9 0x141c03b801d06ce 0x248c2698ac70266 0x126c09a8c3b075a) (w 0xd9e52380450fbe 0x742fe88110715 0x1dc5ce83f104ba 0x4cc621894d0a0e)) (q (w 0x5f40bd84d3158e 0xd9c52f817108d6 0x1174250815717ba 0x1145df87df0936) (w 0x23bc62e4077948e 0x134c491894d07e2 0x30ec5ee896d0992 0x126c600845d026a)))) (q (q (q (w 0x291c0228bbf0fbe 0x7dc176407780ee 0x14bc49e81c5046a 0x297c49188d7135a) (w 0x4d45ee858d08ba 0x1dc1ee83d707c6 0x1d6a12ec7df148e 0x18bc33c8aa50a96)) (q (w 0x253464283f10856 0x235c03b81350fbe 0x15c410e8a47177e 0x2f74022825d093a) (w 0xed44e1842a85db 0x17d42fb86270c6a 0x2e242ac875a86cf 0x7c411c82550a62))) (q (q (w 0x69c0d881c5046e 0x9c41768367053a 0xf0c09a8c3b0b1a 0x30043ef8077125e) (w 0x8745238bbf11ae 0x11412e849d0ae2 0x170c33541f197ba 0x115c1b480eb076a)) (q (w 0x24f40e242ed88a6 0x16344d6852f11c2 0x1dc1eb83e3026a 0x7c41c58a4711ae) (w 0xda443f81c486cf 0x30ec2c683b5127a 0x291c1f183c3026a 0x233c1768c42875b))))) (q (q (q (w 0x1894318842b07ce 0x7c41c58367075a 0x30ec5ee8571043a 0x55c03b83c3026a) (w 0x7c6022825d093a 0x2f7412ec33b1801 0x7c60f881351876 0xe2c2a482710ae1)) (q (w 0x25a462189f107ce 0x253403083691246 0x18a433c8afb076a 0x129c26086530c9a) (w 0x1f7c2648c010676 0x4d461d8bdd177e 0x31d41ee83d70786 0x3174523807707c6))) (w 0x2ed83e2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1080962878159519856),(7,657604719695413264),(14,8560262142083443523751),(25,65288193085858804795572358),(26,128103306305670),(27,1523798),(34,16913211521),(37,66800641758581733673123996),(39,16616688715103144019930474951534026758),(40,13651113095330943262770),(41,9298244509317235081419),(42,321265438430319699119964784956359499186314),(43,62871669612204502599942280),(45,71032804635591001771688075),(59,16913137793),(64,38688983814345163366719510),(66,174245343079359018887799839951105105870879),(72,1085495615381930070),(75,85772108693537),(78,120960977551507),(81,3166841946425577600608726120151796729356886022),(82,37783101309053563100700689),(84,7969808679346547925128),(87,1139536064547455136),(88,65289816489413132611166344),(104,10604445847),(106,12618090910408166268998),(109,12550668351),(128,12765628834200420605963),(132,1825580289944514897476308764278790),(148,981871590655615111),(152,9298240006267967332527),(153,132506453614768),(154,16913129601),(159,109411608748178),(160,1085496717645291693),(163,117570471193471488694116358),(164,10551816850933027127318),(166,87421510402081),(175,86441406115155032525709329),(178,132504641339545),(183,933921),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,623994324019698914304952778890),(201,14905419600110310195234),(202,95117554827398),(203,99515601338502),(210,503638508409663170661393010583121042931746),(219,10846928735012546469894),(220,10847144907794660253702),(222,11678318759),(223,11275657350),(226,11677450286),(230,98967590600758),(231,15637799081),(243,13355924648406880313355),(244,10994520702001000833034),(245,10994736874783114616842),(246,10994736881380184383498),(248,16913358977),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(257,83566574952471),(262,132506453770400),(267,1067478468093370536),(269,995415378242396298),(270,9297884163613959577623),(280,792729753094529159),(281,96768768688167),(297,788223404620783751),(301,132505044066449),(302,1134978030436474951),(303,131953275027600),(304,7505387898412236316570225952514146),(307,11585118260682304167978),(311,117570471175457090184601610),(315,8855148809893817745441),(317,12483723443),(318,12081062034),(323,222109200908327),(326,139102986346675),(328,127558181429409),(345,7505387856700126030729720984199195),(346,11584825526706189451290),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,1414162721943142426),(365,120960775872665),(366,960671695881713977011655163933),(367,1026934525232652433),(373,1612416773058781222),(374,16913342593),(386,1026939476189118621),(387,10551803340134145040406),(389,87421711753302),(392,132505379643537),(395,11585037196439035723823),(396,8892141388773481635887),(399,837755302798901281),(402,289712427452832603640900894772),(417,12027664488512367419398),(425,1026941125456904346),(426,1058466323519627465),(429,70730241049204429214081162),(432,1139543212648243401),(434,103366643605651),(437,2028466291749516073564784185065478),(443,12175256455500821782538),(446,563012079788089376),(447,1085496717511073962),(448,84666019487773),(451,15772278923),(454,1053957225595887754),(460,86871619592222),(467,111829881547431942942285874),(474,1504246261309063238),(477,114363102478407),(484,1085492868750647503),(485,129206509478033),(487,132506990534857),(492,214033720428662534036649137472663399584391726283071514),(493,307042983687456028022492430370),(496,13429788193594314154028),(500,9335151511563211866284),(502,57491443542417847953778846112267059206),(505,125358889861273),(508,14698537165),(509,12470512453668838203410),(511,119861331779730),(516,16617236416925606785221221818539524102),(530,1540279456911474758),(531,1540279456911474710),(532,1540279456911376406),(533,1540278906820018198),(544,109411771653780155100643355),(546,1558296054712647754),(547,1558296054712647706),(548,1558296054712582170),(549,1558295504352788506),(567,1026942225773822109),(568,139102919286941),(569,9298240006267967611082),(576,1139536064882999453),(577,38689869460746876731506730),(579,34760233285634986286137366),(580,3813882065134531181969828853543102339344777250),(581,3874275662226906251298),(582,27717009470),(583,14020088508102268911645),(584,2596373760651725951946609912168479),(594,10604445719),(596,130307833077937),(597,856730677555827116400691798094),(610,13208805619304965660710),(615,1080981022718935184),(616,108816532138533191453835302),(620,131957033337000),(629,71032804635589902595661994),(630,59485224696296469153607600217912557602),(640,13429788193594314162220),(648,1026941675279843481),(649,1139531665762648237),(650,1135039063399416012),(651,1080994218401956012),(652,1135037413930541228),(653,9298240006267967209642),(656,2150183023526277184971203076702218),(657,4722888963654916128830),(669,125358889902287),(671,7708172398800220013494626989596701),(680,1675403390463148084),(681,112443752373284640605503538),(696,16912490550),(702,120410684514451),(708,247607957051781782249547227154),(709,9298140883638609731611),(711,102816082387078),(712,28992077886),(716,14351864145614343323654),(717,13893189766),(718,14499438098204019736582),(719,14647012050793696149510),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,15089887040847405711394),(724,3449143),(725,37783101309046964621672465),(726,3514655),(727,3547451),(728,86871888756769),(729,3318025),(733,132505647915153),(734,3547421),(738,102815075917963),(739,8892384605701469175984),(740,14499591230488700059682),(741,12212194965348715659298),(742,14794739135668052885538),(743,14942159963120948469778),(744,3186983),(745,4746623651377128762795542876504094),(746,3186987),(748,14647165200672710262850),(751,96768432193582),(754,3481903),(756,3547439),(757,18611220377559431438428876180721778719),(759,13208332681419164295238),(761,316950433158366403935934472224),(764,3547447),(767,3416379),(769,6862913961276924706847),(771,10201251895),(772,711649014735487006),(774,68723436552224),(775,114363102093451),(776,3547457),(777,80273610948710),(778,1139543210836074669),(779,80273610948722),(780,28455206974),(781,15052993570294320398402),(783,316931390621136404740642701338),(784,981870490875019297),(788,3514703),(789,623994626214566608678778691788),(790,8634062628074497917066),(792,3449175),(794,3514711),(797,3383643),(798,981871590655082529),(800,3514715),(802,1080944184179867760),(803,6899798441129537486876),(804,1053922586415644778),(805,102815008694411),(807,3449191),(808,3481959),(814,3383659),(815,3416427),(816,3481963),(821,10551929453568162258970),(823,120410617364555),(824,1139544862318485724),(825,139104060407989),(826,684627416971264055),(827,86871888822305),(828,3416435),(829,3449203),(830,4612194984014522073136),(835,4722762847470307696671),(837,113813212414112),(840,576493191117930525),(841,102816082509963),(842,576494841190809632),(843,716158662750707862),(844,4612095886679368613917),(845,28186771518),(846,132506923425997),(847,1139541013423694040),(848,91819959640199),(853,114363102462091),(854,716158662817660982),(857,927828394321231905),(869,684627416971264024),(870,1058448728716075162),(885,1139543212648267957),(886,1139543208419901470),(900,4722884429816101527578),(901,95662813659153),(914,9335137998015416795348),(915,94018647244934),(917,80273610948662),(919,837749804301860922),(921,72846451538343741617324062),(923,98967590600790),(925,8043496572600890507354),(927,129207784521837),(929,1026919683100868776),(931,38689574245281106435366974),(933,1026904837411717148),(935,1135006073687965820),(937,103367400792108542938767439),(938,13959954585),(940,9298140900131283918875),(941,1099010816002031844),(942,1058448728715944075),(943,576493741612023834),(944,72846340947973834312122568),(945,113253321924639),(947,208915598639157),(961,8855279415932480438384),(1007,16913309825),(1018,27717009467),(1019,125359158403281),(1020,1053962173465305226),(1021,562984041503260701),(1022,10551947470165694996502),(1023,1425471),(1024,316947410474810426097557692478),(1025,38689869460746876463071270),(1026,1058466873409683663),(1027,8412706209940664647840),(1029,113813212455110),(1030,1085489020795486384),(1031,3547423),(1032,129205167055014),(1033,91277699689437103546294314),(1034,87971601817747),(1035,28723642430),(1036,1080949679992578107),(1038,10738720915),(1039,87971601784967),(1040,1523775),(1041,13893157009),(1042,10671538321),(1043,132503701938349),(1044,139104596893867),(1045,1445688469694529562),(1046,1139543212648366288),(1047,7490080713748104462364),(1048,1026941676017680538),(1049,1139543212648317130),(1050,114362699481241),(1051,132505648357536),(1052,80273610948694),(1053,11806492700915725107232),(1054,16376463513),(1055,132505648308384),(1056,1080947483117223969),(1057,27808651491857247890653210),(1058,2580767),(1059,15385066493217537122330),(1060,1134987379708313724),(1061,1026942225773895887),(1062,1139536064883073231),(1063,1139536064547512480),(1064,1139536063943147673),(1065,139103523545288),(1066,1139531116141191322),(1067,109412398870107956041179215),(1068,8412652160146925158545),(1069,125359091187872),(1070,125358554357967),(1071,1080980472493310064),(1072,579421832517504857892661223576),(1073,118760745934993),(1074,131951596798007),(1075,4722848401019082522671),(1076,16980418780),(1078,3416445),(1079,14315123807345938333762),(1080,16980418748),(1081,1294399),(1082,120960977199251),(1083,720663362091032723),(1084,102815008759955),(1085,120409073901718),(1086,842260551895662682),(1088,139103791939797),(1089,3416411),(1090,2842967),(1091,120960171901073),(1092,120410483581133),(1094,13893214368),(1095,1062978719844114637),(1096,1139543212648112304),(1097,10738720795),(1098,981847947531182163),(1099,119853613244499),(1100,138548934582331),(1101,102265051201597),(1102,102265051299901),(1103,130306826453197),(1104,8633787858466026315806),(1105,102816149790859),(1106,837756402579324955),(1107,316947410622438421332469669935),(1108,3481969),(1109,94906506713487256108621874),(1110,16107372656),(1111,119852807610407),(1113,9298244509318241452204),(1114,120409073909919),(1115,11585073225236054728730),(1116,8633918497494601515146),(1117,2028404386284037923462673126735878),(1118,2028404384168011861222355525255174),(1119,2170465435547780508135207559380998),(1120,10201784459),(1121,1134992876326101023),(1122,114363102060679),(1123,114857251103395485110206550),(1124,1053944579131490442),(1125,11745443991),(1126,1135011021960085660),(1127,990912328639144095),(1128,9298244509316631068873),(1129,10671570967),(1130,13208332681418425950255),(1131,227),(1132,129207784136843),(1133,129207314800838),(1134,1139543212648317098),(1135,125358889902225),(1136,129205167063215),(1137,1139531115805270173),(1138,990912328639144083),(1139,139102986297517),(1140,103915594293418),(1141,102816082665626),(1142,11745444009),(1144,1053944579131490459),(1145,1085492868213711008),(1146,80273610948654),(1147,16443400338),(1148,132505044328583),(1149,86441553801710807428620317),(1150,7181459542),(1151,139102986403949),(1152,9335115476168116633800),(1153,125358285881504),(1154,1134993977985441822),(1155,1026941126060925088),(1156,132505916866767),(1157,1139543211574493391),(1158,1058466323049865370),(1159,131953073455153),(1160,131951059410991),(1161,14020088508102268911676),(1162,91819892490375),(1163,13577366650333239574576),(1164,1026942225639637192),(1165,120407194779795),(1166,1080963428250878096),(1167,15302598860),(1168,1026942225639669967),(1169,125359158419656),(1170,1914089222441615402),(1171,14564319433),(1172,34760011924705551143452694),(1173,11806492730052850343968),(1174,118761551716512),(1175,132506453704913),(1176,120407261962379),(1177,14497194144),(1178,138548666662967),(1179,114363101438023),(1180,14765596832),(1181,9335137998015148269772),(1184,1876184),(1185,1026942224968188061),(1186,70730204164734479723225288),(1187,121510733422799),(1188,1099010816136118481),(1189,9298240006267967594703),(1190,138553095888986),(1191,79167991635984),(1192,10671571089),(1193,129205167054982),(1194,139104597270716),(1195,79168461463583),(1196,783705505838391319),(1197,120410617782426),(1198,86441406115155582617075737),(1199,104576695564619044209549341),(1200,4722780864068645797914),(1201,284757342233196325944452268058),(1202,2028466290842674116885172300431366),(1203,139104597278893),(1204,8634067138824709456076),(1205,13356005721448725102666),(1206,76171219020335037466517712),(1207,134702725243050),(1208,13960339531),(1209,1139539913509298381),(1210,87421443293329),(1211,102815075917981),(1212,120407261962397),(1213,770185909051547674),(1214,4722645723640808816662),(1215,16174932170),(1216,27918336062),(1217,132502896582791),(1218,14315123789751940145186),(1219,129207314809039),(1220,576493741612089370),(1221,576493191252230170),(1222,10671570977),(1223,16174932166),(1224,125358285521053),(1225,113813010128967),(1226,132505111232621),(1227,10671562887),(1228,125359024185546),(1229,15906570445),(1230,842260551895662646),(1231,129758143275051),(1232,1058471270986408136),(1233,15772377293),(1234,9298244509318241714380),(1235,891425031278863905493223014470),(1236,8892389114798990287048),(1237,1026919682832433320),(1238,8707921672962785788108),(1239,10671538203),(1240,139104597410005),(1241,1058466323519676623),(1242,132505647972497),(1243,1139544861982884040),(1244,9335137989768072790221),(1245,9335151511563212128465),(1246,9335151511563212128460),(1247,91276187042908412123127846),(1248,15089999657227509891106),(1250,38690238400125353480118301),(1251,109412145684615),(1252,16617114724944771795730637837180223498),(1253,87971601817739),(1254,121509995208909),(1255,13758603409),(1256,12507189738243388162054),(1257,981886983818403975),(1258,145657470096019569166547312004427082432546),(1260,120960977592525),(1261,8670987639222433071242),(1262,1032514838219060994814773788721),(1263,8634058125577939419336),(1264,1085486271344926873),(1265,2150183021712667094620374800023562),(1266,9298240006267967471818),(1267,10738720791),(1268,122407096840658888262115334),(1269,76473450479738995181469900),(1270,2974039),(1271,284758853980834210783664201807),(1273,139103523438752),(1274,76171182131347190535807180),(1275,76473413581748347780825288),(1276,132506990485703),(1277,132506990485680),(1279,14351864145614947368966),(1280,130305953980587),(1281,168229171781655),(1282,1085496717980950733),(1283,114363102445643),(1284,842271548018737298),(1285,102815746965650),(1286,120960977633482),(1287,1085492869287542944),(1288,1103511116020621519),(1289,995415927796531359),(1290,927828390495969310),(1291,8634067138824843673804),(1292,9335137998014477091017),(1293,1657386792259280913),(1294,289712427268365146958739079202),(1295,11806713414681063030816),(1296,1139544862318362829),(1297,12618090908207934595091),(1298,1085496717980852429),(1299,125359090770065),(1300,972887484030722196),(1301,1441220604195110944),(1302,1139539913106481325),(1303,139102986395829),(1304,103366643843242),(1305,15089945614031377539106),(1306,247605539200129040543652315146),(1307,128107064975561),(1308,1612398074985767010),(1309,1026942225639629000),(1310,1080992017566744744),(1311,1085492869086175435),(1312,1135039612953682121),(1313,8633972545088243720330),(1314,62126433886240),(1315,16913399937),(1316,86441553801713007995387935),(1317,9298244509318241714379),(1318,132505044304017),(1319,11744452651),(1321,114363102470279),(1322,12618090910408166268950),(1323,68723436568618),(1324,12765628834750780792858),(1325,842269349062525062),(1326,139104060408025),(1327,125359158263965),(1328,1026939476256555165),(1329,14905419600110645796898),(1330,986403780672577695),(1331,102816485294234),(1332,15637995687),(1333,113259361779743),(1334,132502896590993),(1335,1058449279075868826),(1336,120407194804371),(1337,11745443974),(1338,1085492868750631110),(1339,109413152407687),(1340,8634058125577939419274),(1341,132502896558225),(1342,10671595674),(1343,12550660253),(1344,120411087610010),(1345,103366643761299),(1346,10671562902),(1347,1053962173465280650),(1348,1062970470955974770),(1349,27506309415048039130251290),(1350,8670987648019868237962),(1351,131948911910951),(1352,16443138194),(1353,98416425255046),(1354,1026940026079535257),(1355,27586958531725566733702461551460960173513735553030),(1356,1080994218401956011),(1357,96217066455174),(1358,11806492700365230940177),(1359,118760745984145),(1360,1058470171944542378),(1361,2089335797133173826439968242941962),(1362,111829918476942290041921591),(1363,4722848400468722704410),(1364,11031603344631304355874),(1365,1612416766616289318),(1366,1878064824006098994),(1367,4722645732437975711782),(1368,29922832695026112912244742),(1369,15369633904),(1370,120410080493714),(1371,1139543212648169648),(1372,14564253830),(1373,139103523430560),(1374,9335079443522672787663),(1375,125359158403279),(1376,233104854622267),(1377,8634058074443668545626),(1378,15637995654),(1379,132506990543049),(1380,129207784546474),(1381,1080950779504353297),(1382,1080943082922958895),(1383,1080977169931173935),(1384,86871082917935),(1385,113260302041135),(1386,12617969311018801094687),(1387,7600896314770914394139),(1388,8855274911783164182555),(1389,1085496717980573866),(1390,9335137998015148130492),(1391,76170370389031857075880091),(1392,1139543212648104124),(1393,163425616307353245215308726278),(1394,98967590600818),(1395,8412526042313250930856),(1396,986376289995923603),(1397,8707655880860848537617),(1398,8707709930654252056605),(1399,846779545692659851),(1400,810742502202261534),(1401,1139513522142945450),(1402,1139539913509134509),(1404,6936466715207572832285),(1405,12322906976431257542726),(1406,11806713414680928804896),(1407,8634062630277010899082),(1408,1058470170803527855),(1409,806231754809622662),(1410,9298140916629864972444),(1411,11677646911),(1412,927798153926205494),(1413,63229100056630),(1414,4612194984015730008106),(1415,71032730812578761746538634),(1416,1058448728514551943),(1417,1135028616763613340),(1418,1135026966354985116),(1419,936859783771308062),(1420,4161151015),(1421,125358554357905),(1422,96768768532615),(1423,8892141388778314014750),(1424,1139540463399272636),(1425,139104060137653),(1426,1085492869287575764),(1427,9335156015712192659672),(1428,990912328639144093),(1429,139104060145757),(1430,13893189777),(1431,1139544862318485692),(1432,1080981022584717456),(1433,86441406101644783734988825),(1434,132505178193967),(1435,1135039612953428137),(1436,6936818041062713122950),(1437,704575),(1438,918845935957803149),(1439,1026941122302419098),(1440,716156463526002742),(1441,76473265944722270892425372),(1443,87421443252359),(1444,13208386729564038815782),(1445,8043618173089700036743),(1446,1058471271456170138),(1447,8633913992795529773191),(1448,108202698242195238399959087),(1449,11812593703),(1450,981899631557959818),(1451,9298244509314483322985),(1452,16175112368),(1453,1135020364117237831),(1454,1053962173464789126),(1455,139104060145821),(1456,247606446115881703097323814922),(1457,76473450479738993033724076),(1458,66196326490280453752537226),(1459,96718788498665282604367901),(1460,13355924648408021327914),(1461,13651113095330339184727),(1462,139104060399804),(1463,1062978719843836079),(1464,125354862911633),(1465,247610677466957843638193053736),(1466,103371200875429273300230166),(1467,119310904803489),(1468,114363102224523),(1469,132506722099376),(1470,86446239585456102966550550),(1471,1139513522210095258),(1472,5801308944721869720671272428625942),(1473,22951780374),(1474,810742502202212376),(1475,1053941280395296874),(1476,1026919682631098536),(1477,927840490828922958),(1478,113254932537383),(1479,981870484633411611),(1480,13893189771),(1481,96768768671878),(1482,1053944571010342955),(1483,716157013348991110),(1484,711654509138894875),(1485,708157923277643610149401911318),(1486,10200801303),(1487,810742502202146832),(1488,98967590600806),(1489,86871083204655),(1490,1085495067438088337),(1491,12618500737974256984086),(1492,129205167055017),(1493,10551929453568095133722),(1494,1139531666568093899),(1495,93694038682141518159069203),(1496,1085492869354225821),(1497,86871619977249),(1498,1026941675816779983),(1499,114362699473049),(1500,5771632671),(1501,86871082975279),(1502,9335137994166320701648),(1503,16174293106),(1504,6126025544605040431963892701560870),(1505,79170609209391),(1506,121509928026273),(1507,1914089222441812010),(1508,139102919499964),(1509,132506923524303),(1510,594273788221420419294094819463),(1511,1932092624492609558),(1512,1067482318263410859),(1513,623994626214584604382704558251),(1514,8634058125025498710151),(1515,1085466478122491990),(1516,1085497266528706761),(1517,16616688715104353167133543610252926982),(1518,16912490582),(1519,118761148645521),(1520,9298001285247925452954),(1521,1026939473034977425),(1522,8043618171438351753274),(1523,1053962173465092266),(1524,11437260579116744359943),(1525,132505849766095),(1526,14765236377),(1527,134156593594537),(1529,108202661326189092844003375),(1530,14315123791400871985186),(1531,1825612478804273427332050008104978),(1532,122407096840666035289055259),(1533,10201726992),(1534,113260301303855),(1535,711652309847171095),(1537,125354594410589),(1538,1080977170870698031),(1539,8855419025868774957083),(1541,8043708243427744768027),(1542,119852807479319),(1543,136128068440738034159215693611858126782470),(1544,837719562094108699),(1545,13208332681419566997542),(1546,9298240005716868702286),(1547,1135020365459718191),(1548,810742502202245148),(1549,1139540462795194525),(1550,122407096840672632358789126),(1551,1026919682966642856),(1552,1049464069583937707),(1553,108203104088588605979025455),(1554,86868264345647),(1555,8855491099955487432747),(1556,1134993977180651599),(1558,6862891436128740794384),(1559,1080925489059192903),(1560,113256543150111),(1561,9298244509318241714383),(1563,129207783759947),(1564,71032730817082911062605962),(1565,138552290582606),(1566,79171682951199),(1567,1026941122302386321),(1568,1085492869287116953),(1570,76171182140359338062487722),(1571,981870487519322139),(1572,139102919458976),(1573,1080977167783026705),(1574,247610677356250354299502420008),(1575,1080943082922958879),(1576,86869069651985),(1577,11584825526706189361181),(1578,11585118260681968443421),(1580,1053944579131260967),(1581,981871590654828571),(1582,138554169630826),(1583,11142342361366476963878),(1584,6899847980176555196550),(1585,8855162322341497536536),(1586,1139531116342124698),(1587,12618036865013211848726),(1588,203417369329699),(1589,76473450479738993235148974),(1590,8117553796213210980506),(1591,109412029908202684592807978),(1592,132505043869767),(1593,65893320082959671558815882),(1596,316930786121283566383327821841),(1597,1026941126060933320),(1598,9335151500013440573595),(1599,4949502225542595383057993164087451),(1600,927825091356794911),(1601,1139536064547520712),(1603,1292583676697788442),(1604,1085489020191244448),(1605,130306893635789),(1606,119310971953286),(1607,11807051216542442586144),(1608,16175112400),(1609,287236849089221411937397956634),(1610,138548935016509),(1611,79172488536113),(1612,716156463526002802),(1613,1085486821167988896),(1614,19261292606),(1615,38689869393186286123597850),(1616,25569525822),(1617,4722929492202868949052),(1618,1504317179809054790),(1619,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521837,get4 s2521837 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521837 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c4b484150acd 0xf741eb8135008a 0x291c03b87df125e 0x15c2176c2ed03e2) (w 0x10ac22e849d043a 0x18944418631088a 0xfc41b78afb0c46 0x291c5df82ed129a)) (q (w 0x4d461d8bdd008a 0x7c462e80770786 0x4d461d8bdd04ba 0x1de5bc8a78808b) (w 0xf3409ac59710bd 0x11dc23d807707a2 0x11dc4fb41f1808a 0xf341e381350662))) (q (q (w 0x1fba10ec3d1008a 0xfc43e3425d8b2e 0x1da176c5970f72 0x11410e849b08f6) (w 0x1e3416a8842843b 0xd9e2cb87c70e02 0x1f1c38080f90f19 0xef41b4859706ce)) (q (w 0x7dc022847f08ba 0x2fc215436783b2 0xedc0ba83350dc2 0x111447d83690e3e) (w 0x179c44186310b5a 0x6c411685e10bc6 0x1f1c38087e30ef6 0x71448885970f72)))) (q (q (q (w 0x55c12e82ed06ce 0x126c250845d08fe 0x8740ec80450b1a 0xa8c0ba86e086cf) (w 0x16b447d871f0717 0x243c0d8822d0bce 0x165c0ab858d038a 0x66c51e8566875b)) (q (w 0x1f8c1d681f705f2 0x11441481d90ef6 0xeb62cb87010f72 0xede3bd817b10c9) (w 0x213c2cb87c7075a 0x11dc2c2858109ca 0xcc40228555043a 0xd9c1e683c7026a))) (q (q (w 0xeb60cd8bcc86cf 0x19c222ac3cf1351 0x11542aa84a390a6 0x1141b38503079e) (w 0xf44648421d843a 0x8761b3821d08ab 0x14e428684d313bd 0x29ca1b3cab70a6e)) (q (w 0x15e424d4345868a 0x1576022852d0ace 0x23741c7839d0935 0xf3c1de88d70d56) (w 0x1141e883670aba 0x11c1de455d843a 0xa442bc822100aa 0xefc42983570ace))))) (q (q (q (q (w 0x126c23f847b0942 0x87412f8af30342 0x214a02ac0450aba 0x87402a83bf068a) (w 0x15602281a10936 0x15428588d709d1 0x3202ac045043a 0xb5464942218b2e)) (q (w 0x28c43bd878d01f2 0x135c2b382910a96 0x1ee43e3885f0e02 0x87402a82210b2e) (w 0x11fc23d84770942 0x157424d804504ba 0x159c51b84d880ab 0x11402a819b0aae))) (q (q (w 0xe2c42740558aba 0xf1c09a8331008a 0x165c3bd8055079a 0x9c43c642218aba) (w 0x9741b48ca6868b 0x220c46b89bd09de 0x1c7c60388fb0b7e 0x874380877b0442)) (q (w 0x213c0ab84770aaa 0xf1c09a8331008a 0x1f1c3dc8055079a 0x1dea10ec55d0b2e) (w 0x1b84110c5970546 0x213c2cb821d02f6 0xf1c09a8331008a 0x1562ae8055079a)))) (q (q (q (w 0x6340fe83ad05f1 0x2742778c7f026e 0xe0c285858508b2 0x27dc4808555070e) (w 0xfe443483cd026a 0x114234849b093a 0x108209bc05511ae 0x242c09b40ad815a)) (q (w 0x249c02ac04500aa 0x7f611c81c4826f 0x11a410ec869123d 0xbe6022805506f2) (w 0x11a4198c4351419 0xbe617c804500aa 0xef41c5c3c70269 0x25fc02a8137086a))) (q (q (w 0x24ec21a8134875b 0x4dc02a804506f6 0x8c4d7437b875a 0xefc19a8ab91516) (w 0x28fc02a44d7885a 0xbd42c1455d875a 0x1ff42a1878d0a96 0x18dc317880f0cf2)) (q (w 0x1c7c0c080bb14aa 0x9741f884a709ae 0x1f1c3f186e10fd2 0xe7c0ab855d0f72) (w 0x1141bd891f13e6 0xeb41b482f9085a 0x2acc02a843d0b2e 0xf441c542f98b2e)))))) (q (q (q (q (q (w 0x4dc02a843505f2 0x4de2cb870080ab 0x1c7a17cc5970f8d 0x165c370437b8b2e) (w 0x3c442a82f88717 0x1ee21d6c04501d6 0xfc412e44d78b2e 0x18c421383f905f2)) (q (w 0x16340ab895d0b82 0x4d40be8137075a 0xe2c05d8439086a 0x1540bb837b02fe) (w 0x127c5de842d09ae 0xeb602288690936 0x1dc22a1c3d300a9 0x24a42aec6d70546))) (q (q (w 0xdc5df86ed173a 0xcd454f886308ba 0x143c1df83bd06d2 0x214c234892717b2) (w 0x1542a183ad08aa 0x7c41de804b008a 0x2a7c5ec85030afe 0x15422a8853124e)) (q (w 0x150c1d6847f08d2 0xbb412e404b808a 0x7c62df8883088e 0x11742c684d712ba) (w 0xdec078838b05f2 0x27cc4318a9f02ae 0x4dc17c832b0872 0x11ec23f804b026a)))) (q (q (q (w 0x1141d6846908ee 0x2962025c54300aa 0x87402240558c82 0x285a10ec3d70926) (w 0x22143a943ad88d2 0xdbc1f887cf088a 0x1ecc3e987c108ba 0xeb448f87a310d2)) (q (w 0x10d4216804b008a 0x11ec4dc43ad977e 0xeb610e8045075a 0x20b425b85650945) (w 0x10e410e8045075a 0xeb62bc8532843b 0x2b8a251c5970fc5 0xacc10580150116))) (q (q (w 0x131c01c848709c6 0x1f8c253833b13de 0x18cc33086510f2e 0x18bc441844b0cf2) (w 0x165c1b783f1084e 0x135c12e8223085a 0x26bc4b142b3843a 0x2cc05d837b0946)) (q (w 0x135c216825d0566 0xdbc10e843d0716 0x5dc58d849e8567 0x1c41bd8acd090f) (w 0x4d423d832f0b2e 0x11410e8439086a 0xace2c682b3038a 0x10e409a847b1759))))) (q (q (q (q (w 0x283410e8045086a 0x10e421a813508f6 0x11410e82b305f2 0x12c2cb87a88567) (w 0x1fa42848a5c8a87 0x10d409a847b0b2e 0x150c15980450872 0x5f424e4135843a)) (q (w 0x2a7c057421d88fe 0x313c1bd42b382ee 0x8843708175144e 0x4d424e85970fae) (w 0x220c44984468ae3 0x39c37045798c5e 0x15e421580b3017e 0x125c1af825d05da))) (q (q (w 0x11a417c885308ba 0x4d43eb84d70ae2 0xe2a12ec597008a 0x214c12e8bb70442) (w 0x165c02287d70ae2 0x88419d84a28443 0x8862cb84d70ef6 0x301c0ae81f107b1)) (q (w 0x4d426b822106f6 0xbe42cb847708ba 0x15c423f813708d2 0x29fc37a4137808a) (w 0x5c424e41f1806e 0x20fc057422188fe 0x24bc1d68b24815f 0x159a12ec5550abe)))) (q (q (q (w 0x140c4b442ed89a6 0x14ac64142f98a1a 0x2c921bdc4b909a6 0x4dc25c837b0d3e) (w 0xdec4408045026a 0xdee0228135026e 0x9721c5c5551361 0x4d409b825d8976)) (q (w 0xeb609a8567008a 0x157c26984b7136d 0x11409b837b075a 0x11a450c8852826f) (w 0x1e8c1c58b2486f7 0x150c0258135008a 0x2c942aa8949026e 0x150c02587a30936))) (q (q (w 0xeb60228135026e 0x134c24b869f158d 0x4d405783ad10a6 0x150c02580450f46) (w 0xfc42234045826e 0x1e3c49487848097 0x4de42282ba826b 0x19dc09a8b8f16fa)) (q (w 0x274c0aa86ed094a 0xcd456280231452 0x2e245918037077e 0xccc46e841f03b2) (w 0x12041678615071e 0xda4355839d08ba 0x14b41de85810b06 0x324426984d50abe))))))) (q (q (q (q (q (q (w 0x213a09ac36711ae 0x4d42b343ad82ae 0x21841de43d98aae 0x71464e8b80888f) (w 0x29cc13e825b059a 0xc004800b0c1e 0x10aa240c3bd071e 0xeb424044a387e2)) (q (w 0x111c43986ed094a 0x1dc2878c91008a 0x4d441685330a1a 0x256424043ad87b2) (w 0xb34073803702ae 0x35c13e825b03a2 0x24005860f14e6 0x1bb41de838f0006))) (q (q (w 0x143c648804510e6 0x27841b3850d00ee 0x20b429983d9075a 0x1e12005c90b026a) (w 0x2a09acb7d1736 0x1ffc0e2436787a2 0x139c1cd89ac875b 0x50410a858687b3)) (q (w 0x16020a0c50f11ba 0xfc43cf846905f2 0x152c1f3879d05f3 0x19ec13885450a92) (w 0xd9c3b682ff0d36 0xf9c17c4447808a 0x152c1b3879d0f56 0x4845d5871085f3)))) (q (q (q (w 0x1bcc234826101d6 0x197c34d867b08e2 0x11440b85ad1302 0x111c3c0876d05fe) (w 0x9861b3879d0f56 0x11c61798bef1715 0x11c2240c585145e 0x327c07582c716fe)) (q (w 0x9843cf848108ba 0x152c17c854904ca 0x1db417f869b0cf6 0x1eac2238781008a) (w 0x1e7a17cc3670f3a 0xbe429183f104c2 0x1143b682ff0f3a 0x1eac25383670f56))) (q (q (w 0x86a130c3670f4a 0x13433882f988d2 0x1e9c46e850309ce 0x1c92223c36704c2) (w 0x161c10a8b8b09aa 0x111c2ab855505f2 0x1e8c46e84e7009a 0xd9c13087a70a06)) (q (w 0x9bc0a4426191ae 0x130a17cc15d00ca 0x93429344479632 0x120631a842a88e3) (w 0x144a25bcca10ae5 0x11440b44bb85e6 0x144e0ae86f289af 0x303a295caad1301))))) (q (q (q (q (w 0x118422f844b0202 0x1d1c19e83371106 0x4061b784911302 0xcde25984ad0a45) (w 0xcf60c2818909c5 0x124419b831d0201 0x260432f833d07e2 0xf5429b410186de)) (q (w 0x1bd453f8712866f 0x2d1c3258838867b 0x1b54389845f90f2 0x7c401b816702ba) (w 0x1186492861883e3 0x7c60f88bb90e25 0x12460b28a5f1881 0xdc0b481630679))) (q (q (w 0x135a0f8c1f10d6a 0x2dc219ec1490b5a 0x15c636a85438f66 0x12da2bcc6610c31) (w 0x137a25bc4f30b26 0x29122c6c96b189a 0x1bd40f887bd05d2 0x16fe0ba88508b6f)) (q (w 0x29fc3ce85b70c0e 0x1ecc35a8bbb00c6 0x117e22f86068b6f 0x17061e9817f0ea9) (w 0x1c4151879d0daa 0xdc2db845f0e26 0x264222fc7570ede 0xa8c2b845b782f6)))) (q (q (q (w 0x1dbc0f887fb0dea 0x170e04f827c8ae3 0x214c2f0c43b10c5 0x11424645e3944e) (w 0x146a2facb3b0bcf 0x23a4518451b91ae 0x7dc28d85f7833e 0x146e01b845f0a3a)) (q (w 0x159c3da88fd1555 0x1bd41e185b68bfb 0x15cc18682e90a4e 0x1a6c32785fd0a96) (w 0x1ecc28d87b709e6 0xa8c36a8b3b008a 0x17d4347866d0ede 0xa8c36a843d0f7a))) (q (q (w 0xb945ed451b8ede 0x25f434a80c70182 0x1c4c35a80f1049a 0x1ec442785bf02fe) (w 0x1ecc0f887930e6a 0xa409680748bfb 0x16cc02e84cb07da 0x161c0c987b508ba)) (q (w 0x1a542788211059e 0xf1450d824d0a4e 0x23fa014c9811106 0xf143d7852708d2) (w 0x7c439a87b10052 0x155442e4029849a 0x1eba03ac49b0b0a 0x1e7403a84690bfa)))))) (q (q (q (q (q (w 0x93418d82cf0052 0x7c437a85e30d6a 0xa7c1508b3b0f66 0x10f433685b50c16) (w 0x1b543dd85f50a36 0xa6022876f0546 0x5ec096c47f0939 0x1b5428d843d0052)) (q (w 0x112a014c76f0546 0xfb61b78b690a82 0x1ecc2f18c03118d 0x93436a86b50a86) (w 0x7c4167831b0546 0x182c26d851d0ede 0x146e0228b3b0d1e 0x1a041f482050b99))) (q (q (w 0x15a42a285530a96 0x67c2ab83e88b67 0x231c3d98c028b6b 0x1dbc303851d0a86) (w 0x1bd22a1c68f09b6 0xba41e186d50b6e 0x93418d89170546 0x7c43de85430d6a)) (q (w 0x2cec02287b30ede 0x16ca2a1c66d0c16 0xa7c14a87bb11fa 0x1dbc39a87b10542) (w 0x19ec26d80290a3a 0x146c0228b3b0d36 0x2cec022848d0a86 0x146c40887b68a37)))) (q (q (q (w 0xdc22f8029034e 0xbc44b785828053 0x146e0fb88dc88bf 0x13c459180910a69) (w 0x2460ec81ef09be 0x1b542a1c3f30acd 0xdc04882348b67 0x11459d86190cc2)) (q (w 0x16ca048c0290f72 0x2c8c151850d0a5a 0x129c0488bd70aae 0x1ecc3b780370f6a) (w 0x146c01487b90f6e 0xa43dc80370f76 0x146e29682348123 0x1d6a248c17b0921))) (q (q (w 0x1ecc274896f0a5a 0xa5426845b397ae 0x27042a2865b0b6f 0x1a54328867b0542) (w 0x1edc25386190d36 0x1ed40f887350f62 0x17d40fb85b28beb 0x205a2fec7b90476)) (q (w 0x194422346058c52 0x17d425386190992 0x7dc0f787b71166 0x11459d85fd046a) (w 0x1ee401b87bb0ede 0x1ed404887bd0052 0xce41e8879c888f 0x13e429b85a70c36))))) (q (q (q (q (w 0x137c0d684f109f6 0x194433084c10986 0x22cc25386190992 0x7640fb81ef0f6e) (w 0x1cd43d88037046a 0xa43dc876f0f26 0x1142a6854f0f6a 0x137a0d6c7bd1676)) (q (w 0x186434a86610ada 0x7640fb87b7094e 0x137a19cc7b503e2 0xa842b684dd16e6) (w 0x129c30c86950cc2 0x8ec19c85b30f6e 0x153c0228b3b035a 0x2443de87b5088e))) (q (q (w 0xaac3b781f10f62 0x1eec01487b9006e 0x1cda048c8d70446 0x1ee428185830aae) (w 0xdc39b82f10052 0xc2e1858bba835b 0x2f0c01483e30f71 0xf4404887570f3a)) (q (w 0x6b219cc0290f72 0x2adc41681f303a6 0xa43dc803711ba 0xac01341ad91ae) (w 0xa7415180b30daa 0x2ac404182731072 0x18c11f823d0d6a 0x8b4261806900de)))) (q (q (q (w 0x6c41a381bd04fe 0x13543da84d30e6e 0xa43dc876f0992 0x16442fc85e90f76) (w 0x1e7458386190ca2 0x2f0a015c0910eae 0x14e411d81bd8ae2 0x7640fd81f30056)) (q (w 0x1ef401487b9006e 0x2443ab8b07035a 0x6f2116c3390f3a 0xd1e0488757160e) (w 0x1f403f817f0069 0x1ad40158003008e 0xd1c11d82410a72 0x2443ab81ad0f7a))) (q (q (w 0x1ee456d83390f3a 0x235c11684ef0052 0x2c1c11381bc8057 0xac3de80910eae) (w 0xae19c879d035a 0x2c8c1d4852d0a85 0xc6401aca2f0aae 0x1ee43d982a30daa)) (q (w 0x132461187b4808f 0xdc023853900ff 0x1eec01487b90ede 0x186432887b70672) (w 0x1d5c3ce8b070056 0x1fc3b740478122 0x186432887570f76 0xd1a03fc091160e)))))))) (q (q (q (q (q (q (q (w 0x1ef403f85390476 0x1e7401587b7008e 0xae19c80290f72 0x1ee45258339077a) (w 0x11e26d83390052 0xa8c00583f30da9 0x1ecc3b780470a1a 0xa43dc85330056)) (q (w 0xc2c36a400b8672 0x15c43fd82a30dea 0x8ec3ab876f03e2 0x1ee441687bd0a72) (w 0xce400587b70052 0x1312005c091160e 0x132401586190ca2 0x1ed43b781b10016))) (q (q (w 0x24458387570672 0xdbc230400b808a 0xae02285908053 0x112a023cbd30469) (w 0x1de403fc3f106de 0x1c82048c7710eda 0x1c4438a871d00fe 0x6b6348876880ff)) (q (w 0x36e17e80db0ed1 0x6f61de839d1289 0xec00981df1179 0x26042ff897d0576) (w 0x1d7c3b4422d85fa 0x3ac16781d90582 0x7640f185de8617 0xb5434882bb0476)))) (q (q (q (w 0x1de43b485910b5e 0x18b215dc0eb02ae 0x2a4a18cc0050006 0xce640886cd0042) (w 0xd1e17e87690ffe 0x111e3ba83670c55 0x1dec24784690efd 0x1974377868f088e)) (q (w 0x138c22e8abf0276 0x129c4ad88cf06d2 0x1dd43bb8b5d0b36 0x1df416681d902a2) (w 0x2ce4549872b0132 0x55434983390ef2 0xf344804447933a 0x245c1e8877a88c3))) (q (q (w 0x197433684610efe 0x1dd43be84a709c6 0x2a1c25487770786 0x8ec0aa83390ef2) (w 0xe6e1e083690736 0x1bbc1c586990efd 0x1dc43ba817110ba 0x1da446488db09ca)) (q (w 0xf040ec83690736 0x8c58e88c50472 0xc0aa8151122a 0x1dfc59584488737) (w 0xc2c40b82d70c82 0x1140ec80eb0ebe 0x2a1c0fb84e50ed2 0x52c06d80030ee2))))) (q (q (q (q (w 0xda401082390736 0x2d92185c0230782 0x8c1e0830b0242 0xc2e1cd80030042) (w 0xe6c002800318e5 0x1186408830b02a6 0x114262c2d518f1 0x261c37780790d5e)) (q (w 0x8ec3b484610222 0x8e411b881103b2 0xc2c0a9839b01d6 0xf442fb826288c3) (w 0x6ec0fb88e100f2 0x54c2308025077e 0x9446d8c730616 0xe6c002800308c2))) (q (q (w 0x19ca230c30b02a6 0x239c0e68b4f0952 0x135600188c90376 0xf4435785ab0ef5) (w 0xf0c26a877f02ee 0xf041df8a87089e 0xc3b488c9004a 0xc2c0a981570736)) (q (w 0x1dea26ac4610ef2 0x1dfc1e183d1014a 0x12a43578b2115da 0xc2c0a9877500f2) (w 0x1dc408786ef0ff2 0x8e41608779046e 0xc0908a87004a 0xc2e1cd84d508c2)))) (q (q (q (w 0x143627184a70ef9 0x2bb4224863f0cc2 0x1dc1de839f06d2 0x8e40ec82c10616) (w 0x2a1c37780250eee 0x1354090810f0ee2 0xe6c07584610ef2 0x5d409f40778006)) (q (w 0x24024815502a2 0x1dc2238a731486 0x23240cc81be827f 0x4fc1e0804d0402) (w 0x1dc5398077088e 0x66603b8a72827f 0x1dec022824d0989 0x54c0bb83d10d5e))) (q (q (w 0x3ac35680950dde 0x1cac0ec84470ed2 0x1dc09f819903f2 0x2a7407c882a837f) (w 0x1143b8824d05aa 0x1abc37788050ef6 0x5dc0b8849707a2 0x5540a880990ed2)) (q (w 0x1cac0ec8447037e 0x1dc09f819903f2 0x8060b88814837f 0xc2e07c82d50ebd) (w 0x1dc402282010dde 0x7e439581bf130e 0x1da409f819903b2 0x29ca03bc077088e)))))) (q (q (q (q (q (w 0xb5409fc0f912f6 0x6663b880450ed2 0x129c21589ed16d1 0xcec0dfc77d07e2) (w 0x2c3bc81d90eee 0x2cc5498339059a 0x1dc40cc899d02aa 0x66600480770eda)) (q (w 0x181411d8aeb0769 0x232c19d84e50c1a 0xd1c35787690eee 0xda40bb877f0672) (w 0xe04234800b15fe 0x15f422d815102aa 0x1140cc811b10ea 0x66603b876d0012))) (q (q (w 0x5440aa81751181 0x7645394201823e 0x80409f8770868f 0xb5402281990e56) (w 0x2674349413f8ed2 0x4fe0cc872b027e 0xcec18c81bf0ee1 0x1db419c87790eee)) (q (w 0x6b400580b30006 0x11411c823b03b2 0x5540ab8021163a 0x66609f807702a2) (w 0x1da416a882b1075 0x1520d6c0eb0dde 0xa4278881715da 0x48416087790ee2)))) (q (q (q (w 0x1140b381ad1022 0x36c07580770eda 0x33c36781990296 0x8e40ec8b1d0476) (w 0x156377813f0042 0x1140d6c24d0d29 0x1da416a8821037f 0x140c3758b428403)) (q (w 0x11a447382010ef6 0x293c3af42018dde 0xaec100877f0c1a 0x1da4410812b05aa) (w 0x3ac09f80050006 0x54c0ab86ef0332 0x15402288250d5e 0x28e15380a28257))) (q (q (w 0xba452c86430b7a 0x1dcc100c77f08c6 0xaee3bc87290ed6 0x197452c8af909c1) (w 0x28ba18cc36f0c76 0x198c3208a5908ba 0x73415d83398a1a 0x1de40ec81ef06de)) (q (w 0x1ddc07588e1046a 0x214c24a801c8577 0x117c2c284a90a5a 0x734131896f05e2) (w 0x80411785f70eea 0x1ca43b587730ef2 0x235c587401d8d5e 0x1db40dd82bb003a))))) (q (q (q (q (w 0x1abc07580110006 0xce200ec7710d9e 0xba4051420186de 0x2bb442340a388c6) (w 0xcd457d84f10c46 0x1dec01383c50a4e 0x80460f825503a2 0x19b4051877f0eee)) (q (w 0x8ec3bc83190b72 0x8dc40881d90582 0x4843b8801d0472 0x1abc02286cf0256) (w 0x1540a98825150a 0x4fc008819901d6 0x1ca43b587730eea 0x7637780770eda))) (q (q (w 0x205a013c0450d29 0x28e19d8055979e 0x72095c24d0c19 0xcec3bb413f94fa) (w 0x1a6a0ccc3f10856 0x80631881d1808a 0x2cc005877d0332 0x4fc088877102a6)) (q (w 0x5c406d80770eda 0xb5c651401d803a 0x114439898080ef 0x6660ae87fa827f) (w 0x8be3f684630dfd 0x1bfa15dc57909c5 0x303438a431982ba 0x127a19cc0d50852)))) (q (q (q (w 0x28ec443439b9242 0x10a65968bdf0876 0x111e3ae81fb1411 0xaea22fc02316b9) (w 0x1144c04461808a 0x13160ec8a56892b 0x262a26ac04510cd 0x211462a450d84e2)) (q (w 0x15b62c988168a5b 0x15422b8c93b04c1 0xb5c03b8573081e 0x16822a8c48d0d1e) (w 0x51413782b905a2 0x25f40a38bf48af3 0x16442d788bb0af2 0x19c0368579808a))) (q (q (w 0x182c18d82d30542 0x20da2d5c045091a 0xe0c02d439b8736 0x2adc0e9882c80b7) (w 0x16ce0bd893883a7 0x37c07183631231 0x177e0fd8aee8b7b 0x2c8c2ab85090a85)) (q (w 0x17d63fb880c8a87 0x1e722fbc2510e85 0x1eac3d387a5074e 0x90c48b45fd8f3e) (w 0x273c0be885a8c0f 0xcec251460f94be 0xe861d08b3c8c2b 0x1f1225dc47b0975))))))) (q (q (q (q (q (q (w 0x1bfa311c7c900a2 0xc0440b405180a2 0xfc43114625808a 0x2dd43cf45478a8e) (w 0x20617e80808c47 0x189e02282430a51 0x18ae3b6885d1321 0xb7a245c34f0915)) (q (w 0x294c4d042df82fa 0x74439462f90ba 0xf02319c7ff05fe 0x14b418346379016) (w 0x18ee55e849e8a5b 0xe6e1e88c910735 0xf44648863b109d 0x18fe64087108c77))) (q (q (w 0x145c325c19f15e5 0x106c40345179532 0xd940aa441b893a 0x85e25c821686cb) (w 0x12e60ba84690939 0x2b6a323c11d0c8d 0xcac09941f383e6 0x5660ac8b328267)) (q (w 0x204a195c5971255 0xd7451b43098612 0xea61d48c8a8c9b 0xd6a2cbc59716cd) (w 0x5fc214435b8012 0x194e1808c5e8853 0x25b22facb590be9 0x21c4590465d9922)))) (q (q (q (w 0x17ce2c985f28cc7 0x662338c18513c5 0xbf403b41998606 0xc0e0d1854280ef) (w 0x174a28ac5170a29 0xc84204451790e6 0x102600484468643 0xbe2223c7750c55)) (q (w 0x11418d42f98602 0x1de2ca80768603 0x542084c0390211 0x44434b454382ea) (w 0x18ae0648c668ba7 0x25a2339c4af0985 0x283c1eb84111276 0x225a344cc4910d2))) (q (q (w 0x151e29586790a8e 0xf6429b8c210a65 0x1e021eccac90a0a 0x1416388879f0206) (w 0x27aa299c0f10ddd 0x934353468d87b2 0xba43c846978e3e 0x17da34cc8990de2)) (q (w 0xcec21245f784aa 0xe8e1d189cc8d3f 0x1aae58a83d310b1 0x1432356c21b09cd) (w 0x940c5450d808a 0x1ea20c5c8110232 0x32438d46b5985e 0x6c40fe46d58eee))))) (q (q (q (q (w 0x1fdc3b041fd834e 0x2fc36e44198832 0x1a7e34f84270eee 0x1b52016c02d01cd) (w 0x109c2128ad51612 0x1a52212c425142a 0x83c2d046f5921e 0xc6c0e385770ece)) (q (w 0xfc10386708637 0x22aa382c2b9056e 0x2cfa392c6e705aa 0x107c074472b822e) (w 0x26441ef860e81d3 0x1cde5f58c7a8e6b 0xefa3a1c6970d29 0x200458b475394d2))) (q (q (w 0x10b43fb8a3b0e26 0x1c64491871510e6 0x11123aac7210e36 0xfc41218309133e) (w 0x13c45b78713038a 0xba424785770e3a 0x14fc38785e911ae 0x1a3c390856d0c82)) (q (w 0x21cc2c885af091a 0x1c3438d871f0b26 0x1c8c491871508ba 0x1c6452f86e710a6) (w 0x15dc61b84448b27 0x260428b868f1106 0x20dc38983f1091a 0x248c38a845d10e6)))) (q (q (q (w 0x1143aa88d70e42 0x297c37382e90b26 0x145e38c88530e46 0xba44c089dd0ff5) (w 0x11428b8157092e 0x1c8c22e88730b26 0x1c6452f86e710a6 0x1c640ae86fa8a2f)) (q (w 0x1c660228c9e8b27 0x12523aac0450c31 0x11434847579106 0x1d6e02285228d23) (w 0x1bc23aec2d50dfd 0x214a3b0c0f11732 0x1e123b7c47f0df6 0x5223b0cb8f0ec2))) (q (q (w 0xb543794793990e 0x25f40648a6a8f2f 0x1e7615186d68f37 0x1dc23d7c1630d5d) (w 0x285425147b39822 0x1d0a251c7150e42 0x1c023a1c873008a 0x11c23dbc71f02ba)) (q (w 0xe9c3f143c5878a 0x1ee43f787c70fd2 0x1ef6121852688e3 0xa844c289bf0b41) (w 0x3145d747df853e 0x10d421c89a08ffb 0x72c0e184c2900b 0xf6650283d8900f)))))) (q (q (q (q (q (w 0x20263c584a70f11 0xc22405cb0b0ef1 0xd54199480d83c6 0x33439343559366) (w 0x25d40a88a6d103e 0x20462f089228e4f 0x204e281888f13d5 0x20561e983d11221)) (q (w 0x18c38d8a9f0d75 0x17cc3f1481b80e2 0x1f9c4c387e11482 0x117442e84a102ae) (w 0x119c48f892308ca 0x11a43f382e90f9e 0x1e922f9c46b0dfa 0x119c48f85f31036))) (q (q (w 0x6622f9c7cf1246 0x58c38f47cf8476 0x1ebc386481b8d7e 0x1a8c35c84908f5f) (w 0x28e235cc16102c6 0x2dac3d848218992 0x12cc25687bf0fb2 0x151e2a389808f63)) (q (w 0x1c6c38a83a70e39 0x163e001858e9053 0x164c33b84290b61 0x289c1d583f28853) (w 0x29ba1d5c07b0942 0x2472415c6cd119a 0x311427448398336 0x127c54a849c907f)))) (q (q (q (w 0x1dcc3b5822c9087 0xa040c28087052e 0x1d7c4c4897d0492 0x165416b82fd0c1a) (w 0x211612686bc8b2b 0x15423ffc01d0ffd 0x295c519853d0d0a 0x1984279826709be)) (q (w 0x12dc2c885af1582 0x14922a8c2fd05ae 0x295c2a8853d064a 0x1984454826709be) (w 0x103c2c885af1582 0xe5c17e82d7096e 0x2752133c4f300ee 0xa841cb8267069e))) (q (q (w 0x2b04454867d0a4a 0xbf416b84b7081e 0x19f203bc4f300ee 0x264436083c3049a) (w 0x325a133c7db0e6a 0xa8c3be42fd82fa 0xbfc3be43258dc6 0xe5e5a687aa869f)) (q (w 0xdea207c9210941 0x248c620437b877e 0x23cc49144b782ca 0x30e229ec20d08ce) (w 0x326c41b405b80b6 0x20de644849e8aa3 0x178c3f982e90e95 0x214a3a5c3250fb6))))) (q (q (q (q (w 0x1fcc30b8c99005a 0x227417488790b8a 0x171619287db0e06 0x171423f8977191d) (w 0x1d2c5d18175093a 0x123430587650d2a 0x10f40b78045069e 0x16ec36045c5864a)) (q (w 0x171412182410fde 0x16ee192843d0eca 0x168417c80ed0b31 0x22422542f98542) (w 0x205c32080fd12fa 0x21e42ef86168b8b 0xb3c21e8221113a 0x177e1928175103e))) (q (q (w 0x28323a5c8d711b1 0x29243e484751792 0x1644407816f0f76 0x22743be834f008a) (w 0xb3c2dd8b010f1e 0x1d9646b85df0e42 0xe0c0fe8a010b0d 0xabc3e4829d08ea)) (q (w 0x29bc3c7889d1492 0x1df4064866b01d6 0x203c2fc87650f76 0x16ec1a780450b22) (w 0x177c39082cf02de 0x1a4c2dd41fd8fca 0x2a4c04a86cc855f 0x177e2dd8b110c2e)))) (q (q (q (w 0xabe2ef874b055e 0x2cc0b7834f0679 0x177e08e872101d6 0x1df23a5c8a30b75) (w 0x2cc1a78265053a 0xb3c34a4765834e 0x8ec11c87650586 0xd3c2c885f90e96)) (q (w 0x177c02285bb03ea 0x326419241f582de 0x185c04a8c608587 0x70412745df83ea) (w 0x2b9427984fb0d2a 0x1c0c17a82ef0fe6 0x1b44f480f10bda 0x1e643a480610292))) (q (q (w 0x16b416785bb0446 0x1c82127c34f102e 0x1f24014824f0586 0x5bc1a787ab06b6) (w 0x76415787eb0166 0x16ec59c85df03de 0x7d430b8095008a 0x13cc22089128053)) (q (w 0x73c11d8b7b0fde 0xbbc3f98ae50d2a 0xb3c078870305ea 0x1984246868f0b76) (w 0x3c61a780450c32 0x244c1ab89a50fdd 0x212c49187f3077e 0x115c4ad845d08d2))))))))) (q (q (q (q (q (q (q (q (w 0x1c840a480f10f92 0x12342d6868f0586 0x5bc1a787db102e 0x26415787eb0166) (w 0xb3c2ef81ef03b2 0x185c04a80451672 0xa62dd802903ea 0x1b8a04ac0030585)) (q (w 0x2a4415183e9006a 0xb3c163877d04fa 0x2c74475823b0d2a 0x3ac00285bb0fb6) (w 0x1c84059804512fa 0xabc1a78029012a 0x5ec054403582de 0x1df415186e3087a))) (q (q (w 0x2a60bd8266812b 0xa8c12a86e30fde 0x1c0c04a877d15ca 0x8ec0f7869505d2) (w 0x16ec1a78b1d0472 0x8415787eb02de 0x1fcc02280290036 0x8ec306401b806a)) (q (w 0x16ec4bd82348053 0x1c0c39080ef05c2 0xd63c787f3008a 0x1fcc01a81570051) (w 0x5d419240298f1e 0xe5c3e440298052 0x287a01ac0eb00c2 0x224456e4095869e)))) (q (q (q (w 0x7d64fd866281e3 0x262a11cc0450ebd 0x7bc325424f808a 0x99e2ac842083df) (w 0xabe1e0804d150d 0xd242cd804d0ff1 0xb0e54c8234809b 0xb8629c8753046d)) (q (w 0xbbe01482fd0c19 0x325217ec2a30dc5 0xc963ed885314be 0x5ec38182e91511) (w 0x1b8c21e8325093a 0x11434a82cf0546 0x12a41adc16f069e 0xa8450e43978476))) (q (q (w 0x15d42bb840509f6 0x117419283330ece 0x1f643a4849d1266 0x123434787eb0fb6) (w 0x1b02220c34f008a 0x1f6c33e824d11be 0x2e9a29cc3c3069e 0x12242cdc6e3017e)) (q (w 0x1eac20284370f76 0x14e43f783d1125e 0x1e643a48441085a 0xf0c3f587e50fb6) (w 0x11440b86350c52 0x166c3e44441869e 0x24bc34484370f76 0x127421687db07a2))))) (q (q (q (q (w 0x1b04126835a886f 0xccc58d83a50913 0x127421b87ef086a 0x1f6c22087f310a6) (w 0xd3c02288170c6a 0x2c6c4cd8488874b 0xd6a21bc7db0666 0x16ec360824d0586)) (q (w 0x1fbc21b832d072e 0xbf2161c3a50932 0x5d4628435b82fe 0xb0c1e887ab05fa) (w 0xb0e1d2835b0d82 0x1fcc2bb80951329 0x1f6c22e8853064a 0x1b8a04ac04502de))) (q (q (w 0x126c1adc2a3087a 0x1234305868f012a 0x256161834f008a 0x114246868f091d) (w 0x117442987030fe6 0xd3c3ed849b14c2 0x2543f782c30fd6 0x178417e409586b6)) (q (w 0x1c0a1cbc0950587 0x2a61a782e90152 0x1c821d2c47f0b65 0x1f2407388fb02ea) (w 0x2b943dd84690062 0x7bc28a85b50b0e 0xe94381889d0036 0xa8c37180a90fe6)))) (q (q (q (w 0x93434a835b059e 0x16ec28e83970d82 0x25419387eb02de 0x2a61a78591101e) (w 0x11a43e488fb0f75 0xfcc5db8b250e42 0xca4497832702de 0x203c38182fd0fb6)) (q (w 0x2a43f7834f0b22 0x124417e435b812a 0x2a43f7835b05fb 0x1fbc49788d10fb6) (w 0xca419387db0152 0x10e424d4095812a 0x25602280948153 0x5441b580eb12c1))) (q (q (w 0xcec314805d076a 0x1d243e487bb102e 0xd2c3f2834f0fb2 0x11a4509847280bb) (w 0xf741e188d700ba 0xf7c36083cd0f56 0x314449c845d008a 0xf7c36083cd0f56)) (q (w 0x4c4177878e80bb 0x235c0b785bb0fe6 0x7f40d642ef8fde 0xbbc3f7816f069e) (w 0x11402e80950d82 0x17604a83dd07be 0x5bc1a781ad0d81 0x1fbc02281fd0586)))))) (q (q (q (q (q (w 0x2c920d6c09505de 0x20b41b0835706f6 0xbf401441fd8652 0x113c41540298fb6) (w 0xb0e1948327090a 0xb0c09d813914dd 0xa458081f30152 0x235c3ed81ad03fa)) (q (w 0x240c02e85bb012a 0xa63ed832700ba 0x1c8433588fb0069 0x5fc0ba87030d82) (w 0xd60b787db02f6 0x127402ec41f01c5 0x2b243dd8333006a 0x235c3ed801b03ee))) (q (q (w 0x10f401485bb012a 0x1a54527830a8037 0x297c19287c90e06 0xd3c3ed849d1246) (w 0x1eea054c16f0b76 0x6c3c780a9006a 0x25415186e3087a 0xd3c2c8880f0052)) (q (w 0x152200dc77d008a 0x16642ec826d07de 0x14041ed86650cce 0x5c10781c90a3e) (w 0x2d24557834d007a 0x260433c86190ca2 0xa625382bb072a 0x2bf201ac1090291)))) (q (q (q (w 0x13c432185370c22 0x118c4e280f90892 0x181457d409585ae 0x9340b1860c8153) (w 0x42612686a281c7 0x296209cc4a710ad 0x42c0c6413b8eae 0x78c042410b821a)) (q (w 0x26e04d8a90810b 0x18ec05784690d11 0x5be469829c821b 0x15420d6c46908ad) (w 0x150400d41c987a2 0x9b611189da83fb 0xb0e2168a550015 0xbbe14e85f90055))) (q (q (w 0x13743a3856b0a45 0xdbc31986190cc2 0x17bc05442fd808a 0x2b8c2ed833f0bb2) (w 0x193c1b782bb03d2 0x1a52054c0450d36 0x1143c688190f6e 0x164c0ab8c3e83d3)) (q (w 0x289a15dc6770b62 0x1aea0b2c1650a2e 0x29ac386430b82c6 0x1a9c0b086a2864b) (w 0x5ac0b186c6867f 0x38c3c2433f867e 0x40c16b82b8869f 0x9c414f870486b7))))) (q (q (q (q (w 0x18c5c64361838e 0x324005436b929e 0xe56022852686f7 0x14921cbc0450aed) (w 0x1142b943a5808a 0xf76022857487b7 0x20ea1efc0450a51 0x11434343ef808a)) (q (w 0x11060228746886f 0x2002224c0450a7d 0x1143fa4489808a 0x12660228802891b) (w 0x120a280c0451311 0x1145574483808a 0x149602288a68a47 0x202293c0450e11))) (q (q (w 0x1141164081808a 0x28e02280a2845b 0x152080c0450201 0x1142954055808a) (w 0x14ae022879a8a53 0xf1229cc0450de9 0x11455343c5808a 0xc6e022831a8a7f)) (q (w 0x151a03bc04500ed 0x1143de4547808a 0x15ae02285c48aa3 0xa22b9c0450c3d) (w 0x11404a4029808a 0x1160228084812b 0xc02042c811144d 0x168416982b5040e)))) (q (q (q (w 0x1844150829f052e 0x179c34742b58b5e 0x18cc231813a8aeb 0xc0fc8a728277) (w 0x1d542538bc683f3 0x18cc3d287a70aef 0x1e2c24c87888b23 0xc5c14485288b27)) (q (w 0xa2601585af04d6 0xc5e1ca848b0749 0x1e2c3c48c230ed1 0x166e34085528917) (w 0x1c622d9c2710a7d 0x1ffc43945bb81f2 0x17660ec84608b8b 0x5a436785e30d5d))) (q (q (w 0x1d6a2efc77502ce 0x74c510880b0a96 0x1de20e9c47b07ae 0x76401e83170906) (w 0x28c42d184f10a12 0xb3c17281930b0e 0x1dec1268027054a 0x28bc0e681c103a6)) (q (w 0x1dcc48f847b0976 0xfc43ba876b0e52 0x642ef85e70cda 0x1b3c05b86ef01aa) (w 0x135c31a8a55087a 0x2c21687710b8a 0x364027812e83a7 0xb5407c82a5054e))))))) (q (q (q (q (q (q (w 0x1ca43b981d30ed2 0x177c2f385b90ed6 0x2dc37780d50032 0x18d452a843d0d9e) (w 0x10b43b885c509ae 0x209435740198016 0x2cc21e84a50032 0x10b426b863514aa)) (q (w 0x662e287710016 0x1dd448f83a914b9 0x1dda00cc01908d2 0x119c4ec876d0146) (w 0x29543b88775123e 0x10b42e284d70c6a 0x6dc268404f8016 0x174432b87771016))) (q (q (w 0x91415285a10b92 0x1fec12682490482 0x268c24381670d5e 0x1dd4394877308ce) (w 0x3560e8864f0dde 0x16640ab82e90635 0x1c6407580f7029e 0x2f406a877108c6)) (q (w 0x10f436784a5016e 0x13c059891f086a 0x1dd43b587290ee6 0x179c347860b0dde) (w 0x171400580190efe 0x3ac636876c8033 0x183c357815f00c2 0x2954213877107ce)))) (q (q (q (w 0x1b3c26b85ad0c6a 0x10f40058b9d08fa 0x1dd4439891f0872 0x13e3868019085a) (w 0x109a05bc11114f9 0x135c1f8863513ce 0x1dc406d842d0016 0x13c00c8171016e)) (q (w 0x13e1008a548033 0x178a05bc1670ddd 0x2d040a940bd8eea 0x2f405b86ce81ab) (w 0x55c3ba8734816f 0x1ebc05bc0b7017b 0x3de21e822081b3 0x1abc06c816b0d9e))) (q (q (w 0x5a437740d9816e 0x2de05b86af01b2 0x36600585bb0035 0x4be196841f0b79) (w 0xe0408e80d90ed1 0x117406d812f1682 0x1c340428771144e 0x1abc3ba815702ba)) (q (w 0x1bbc0b386cf02d2 0x2c1406e897481b3 0x1abc042815701b2 0x59c367877502d2) (w 0x2dc377815d0e1a 0x1fdc0748b1a816f 0x1abc51380b70756 0x1bbc0b381690d9e))))) (q (q (q (q (w 0x2dc205bc1570eea 0x2d0206cc0b70eea 0x10f416d40db9396 0x38206ec0d90f5e) (w 0x10ec5db835f01b6 0x55c3ba87af14be 0x36e06e80d9016e 0x55c4e5815701a9)) (q (w 0x35606c8325016e 0x217406e883514bd 0x36c05581570eea 0x2da055c0d5016e) (w 0x5ac35740b7817a 0x2ae05586cf016e 0x1cd205bc17d17c5 0x20205ec77502fa))) (q (q (w 0x206055870d094a 0x3563a8801d0e19 0x11e400e870b088d 0x1abc00d8019093a) (w 0x29aa06cc171017a 0x1dd405e849d1286 0x36e00c80d90e1a 0x1de440584f30b19)) (q (w 0xc043b482e70262 0x38c15382a50ea2 0x1b3c357805f049a 0x198406d817b02fa) (w 0x1dfc2f387550c16 0x21cc38680ab0ee6 0x36e3bd88d701b2 0x19b416788ff0729)))) (q (q (q (w 0xf0c12685e7004e 0x11fc10e849b0d5e 0x21cc055877b01b6 0x29aa06dc01901b2) (w 0x1db206ec70d1212 0x386386806112fe 0xda422283f10015 0x135c32080e10ee2)) (q (w 0x37422e846b0d5e 0x2f400c80d910e6 0xeb205ec01b01b6 0x2c9a031c25100c6) (w 0x11a44b385650342 0x11a42c382190a6a 0x11ec19940d98a1e 0xbdc2878b5e81b7))) (q (q (w 0x3861f8852881bb 0x149a071c0c90679 0x16dc2a940e985aa 0x17342d386810cb6) (w 0x1cb4097c29f0542 0x8142b4851d0f0e 0xbfc0e8867b0c9e 0x4bc14a867282bf)) (q (w 0x160c2a58545030e 0x15a428e815f05e6 0x19ec327850f040a 0x15c20afc2ff03a2) (w 0x6840a089eb075e 0x15941e784188283 0x68413087a702d7 0x18c35e41b78a1e)))))) (q (q (q (q (q (w 0x6dc28781f50622 0xbcc2c385830aaa 0x143c0af84a71012 0x18e06c88d70282) (w 0x1f0c22088950f69 0x9840b587a482bf 0x161c2c1845d02be 0x18c3c487e105e6)) (q (w 0xbfc28781a10282 0x1bf2031c8d701b2 0x4ba074cc4701d2 0x7643df88dd1586) (w 0x22dc15b80f9030a 0x8142b4851d05aa 0xac2d7827111ae 0xbfc0e8867b0c9e))) (q (q (w 0x36406e806301d2 0x57e25386fe81f3 0x160c2a5814100a1 0x57c09740518a1e) (w 0x1be4028821511ba 0x19ec07480f90dd2 0x18c13881d10c9e 0x8142b4851d11ae)) (q (w 0x6c06c82ff01ba 0x1b6c0b386fa80a3 0x1ec021815080c7 0xd8c58d815700ae) (w 0x25c33b80630566 0x11dc23d806310a6 0x5a460c404388fe 0xc40584057973e)))) (q (q (q (w 0x15c0ce80db0876 0xc623b804302ae 0x159c0cd82930065 0x55c1af80e7019e) (w 0x36c21d8bb706ba 0x10c01884770346 0x2edc1af80b08063 0x67c0d080db0876)) (q (w 0x11dc02181570062 0x57428b40318b62 0xc402185e10ede 0x15e083850c8087) (w 0x12542ff830f116d 0x1ee145827a80c7 0x18b2058c48109ad 0x47c39740d98afa))) (q (q (w 0x15bc29440db8236 0x9c41f885270e32 0x3a62ba891281bb 0x1f0207cc2ff0ee9) (w 0x11a44344107809e 0x114c24983bc8283 0x13cc25384dd06d2 0x27d41f387d70fa6)) (q (w 0x197c3d1842708aa 0x74424a80a30c62 0x2fc08381410e9e 0x2504216843d0db6) (w 0x2e84005877501f2 0x67425a81a30036 0x15da07cc32f0342 0x82c0f6410789e6))))) (q (q (q (q (w 0x57e2358b288283 0xc020b3c0f90bc5 0xde4288416b921e 0x67607c83b9089a) (w 0x189c5f0891103d1 0x73c336827d038a 0x136422885e70336 0x159c26489f70782)) (q (w 0xf1c24e841502f6 0xf34425885d07a2 0x10f4042819d0786 0x8c46d80d10c66) (w 0x34607c809901ae 0x22e40ff819f04f9 0x2b6419e40d79416 0x34404c84028337))) (q (q (w 0x160413e8be081a3 0x8dc46484a91072 0x34c4608b4d0042 0x127416d81710296) (w 0x104420a83d107a6 0x100c068885d0826 0x24b2010c0f90132 0x67607c885d0822)) (q (w 0x35a0d0c09901a5 0x35e04c81a10006 0x35c0d0cb4d0805 0x2640ce81750296) (w 0x35e07c802101a2 0x3440a580990341 0x1a6429c414b81f2 0x55c0b8814b137a)))) (q (q (q (w 0x10541e383d107a6 0x84068885d0826 0x127407c80d70c66 0x3e442e84110826) (w 0x127c49183fe8043 0x34c0ba8bb70942 0x8446280f90132 0x5b44e5402181a2)) (q (w 0x289407c83d881a3 0x35e1b5852281a7 0x213a0a5c0f90665 0x3e4429419d81f2) (w 0x68e07c88308343 0x21720dbc0f9120d 0x3e427541cf81f2 0x7a607c892e83a7))) (q (q (w 0xfca0fac0f9123d 0x3e4003420581f2 0x85607c8900800f 0x11ba10cc0f913ed) (w 0x3e44f9421d81f2 0x94607c8a608493 0x14ea13dc0f91331 0x3e41a9428b81f2)) (q (w 0xa9e07c8b1a8527 0xf22179c0f91649 0x3e457342f781f2 0xc9607c89428623) (w 0x2642197c0f9144d 0x3e45b8433381f2 0xd8e07c892286a7 0x26aa1b5c0f914bd)))))))) (q (q (q (q (q (q (w 0x3e4159437981f2 0x2be07c80ae8567 0x24821c0c0f90921 0x3e42df43a981f2) (w 0xf1e07c8b3e8757 0x307a03ac0f900e9 0x3e42b843c981f2 0xb7e07c82de879b)) (q (w 0x106a1e7c0f90c1d 0x3e455d43d781f2 0xfce07c862e87b3 0x1caa1ffc0f90e6d) (w 0x3e420c441181f2 0x105607c86aa8827 0x1cd220cc0f91009 0x3e42fb441b81f2))) (q (q (w 0x111e07c8b4c888b 0x103a228c0f90d19 0x3e453a440f81f2 0x115607c8bb488a7) (w 0x12da233c0f91085 0x3e402d446f81f2 0x11e607c853c80b7 0x8321aac0f906a9)) (q (w 0x3e4042420d81f2 0x59607c8164810b 0x30fa086c0f90219 0x3e4481448181f2) (w 0x3c607c80f0890f 0x2132248c0f91761 0x3e405b449381f2 0x3e607c8304816f)))) (q (q (q (w 0x13542cc82d905b9 0x16cc13880f501e6 0xfea07ac1a9035e 0x2c4203808d13a2) (w 0xe4036833b0146 0x1a5c1f7408d867a 0x874089813c8147 0xb5c1b08a2a827b)) (q (w 0x131c14c8b82843b 0xc8c18e81d10c9e 0x80617f82010f2a 0x86216cc2090a41) (w 0xb5462942dd88da 0x806100876a85ff 0x27622c809d024d 0x9f2093cc251719))) (q (q (w 0x299c1bc428d851a 0xc160fb8ba911d6 0x294a09bc1370291 0x166218ec363128e) (w 0x1a6100806f00d2 0x1be1008bf90291 0x2bfa191c3c3140d 0x204c37540d981b2)) (q (w 0x7ee0fd88dc87df 0x10cc22589ff0c71 0x1cf21fdc20112ca 0x101e0c181891826) (w 0xaa219c63309ad 0x18cc2f3402b8c66 0xfbe1f784508897 0x1762228c2011391))))) (q (q (q (q (w 0x18cc00d8a83094e 0x18cc56781c488db 0x3ac07187b8896b 0x18cc3bd811b0e3e) (w 0x56c04286be81c7 0x56e380871f04ee 0x38e089811b01c6 0x1fc2089c15b0335)) (q (w 0x554565411b98ca 0x66e07186bf0f52 0x55c0bc852d0e01 0x1c040ad852c82f3) (w 0x5e406f802f027a 0x24549809304ca 0x1fc2017c71f000a 0x1c7c064802f02ce))) (q (q (w 0x24549819b12ea 0x1ec3bd878d000a 0x712017c8ad0f72 0x1f8c2418c27068e) (w 0x24343f4845b06d2 0x6d42d1407b8c66 0x804064829d050e 0x1403d40938c66)) (q (w 0xbc071809f0036 0x1ee23687e2805f 0x56a06fc8ed0019 0xafc03d413d82be) (w 0x9e422d836901be 0xbc071890d0fd2 0x38c01788eb013e 0xb3c2c4802680f7)))) (q (q (q (w 0x1d9c3ea87450106 0x80422e85e70d1e 0x84401340df8c66 0xd4270829f05f2) (w 0x1ac032822b0452 0x1d5433080c9053a 0x80431981d10b52 0x56c43d871e82b7)) (q (w 0xaac21f87d50e8a 0x4f20adc6250b5a 0x1ee209ec157029e 0x1ec0e2813d02b6) (w 0x994041890d0fd2 0x1dec00280091526 0x27c017845b06d2 0x53a03dc63301c6))) (q (q (w 0x5ac38f82a318c6 0x38c51882cf01be 0x179c30581c50ef6 0x9e447283050c66) (w 0x1ec09e87f115fe 0x24549809f005e 0x53a06fc0e3000a 0x71425a8c0502ee)) (q (w 0x1454980df03ee 0x27c004807b15fe 0x6b4319802f01c6 0x2b3a03dc0e3013e) (w 0x7142238c0512a2 0x18cc071807b0d9a 0x126414d842a81bf 0xa4c35a413d8c66)))))) (q (q (q (q (q (w 0x1ee41f38549027a 0x18d433c836908b6 0x129c26b849508c2 0x37c3f4877b0fc6) (w 0x1ec16681d90036 0xa4a03dc63301c6 0x113414940df86d2 0x152425387e2827b)) (q (w 0x1fa41f384950cf2 0x18cc00d80e3088e 0x76424187e282b7 0x1dec138878d059a) (w 0x1fa404f836902b6 0x18cc00d80e3088e 0x4f6071813d08b2 0x1c7c56c80450235))) (q (q (w 0x8043c687d50e8a 0x319452b87f0808b 0x5ba08dc0e3027a 0x11408d870101ea) (w 0x16a43bd82710b66 0x1d140e28c2703a2 0x24343f4801b0faa 0x18cc3c680e3027a)) (q (w 0x69c17740458402 0x240aa80b31192 0x114071813d121a 0x18cc00d878d04e2) (w 0x16a462c829c81eb 0x4f448680090c02 0x1e34138804501c6 0x46e31980b30036)))) (q (q (q (w 0x51c0e885a917d1 0x1d14150829f0b42 0x18cc3c6871f0faa 0x1fa40ef82710402) (w 0xae415b878d121a 0x6c13880b30236 0x31943f882d701ea 0x46e3c680e3027a)) (q (w 0x46c05080a710c9 0xbe071813d005e 0x1e341388347049d 0x1407a802f15b2) (w 0x1ec3bd80450036 0x11625387e8805f 0x1ea4030841b0d7d 0x2840be8c4e8143))) (q (q (w 0x1dec06481130f52 0x1ee438f807b005e 0x1dec4328a710c66 0x28621d836a805f) (w 0x1c62053c0cd1509 0x29c45640e38c66 0x1c7c07c8c4a814f 0x312a07ac0a70d7e)) (q (w 0x3d4102847d08ce 0x1c7c15186e10d7e 0xa8c3708353014e 0x286050846681eb) (w 0x3e207ac0f50ef5 0xedc07a40a18142 0x2860bd80a081eb 0x58437083531035))))) (q (w 0x3d4603833c8227 0x18cc01780a70e3e 0xbe05380f50f6e 0x1c7c01780c90f71) (w 0x29e3bd802f814e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,86),(6,1080962878159519856),(7,657604719695413264),(12,14563565622),(13,114),(14,11745353782),(16,14161666199),(19,34088887386144),(20,11327920130544305618217787722030965290764719144994),(21,432),(22,7969898751338826875015),(23,131951261253687),(24,1139532212229767201),(25,65288193085858804795572358),(26,3189129076009359265318758490172168045586432006),(27,1523798),(33,1139532212364083233),(34,8855491060922825105507),(35,76171219020335034714685615),(37,12765664863547799822362),(38,8634058125027646464134),(39,4243161012903638188054),(40,139104395567159),(41,9298244509317235081419),(42,396364600662540310),(43,4243160996958571937803),(45,8670987648569691291822),(46,8154433775207860871318),(49,4243030392569378119706),(52,1751943688910815250),(55,8215084018686747763401709110681622),(58,1139531666501001404),(59,20771479611373917140677596261791432738),(61,1080984319642722416),(63,856725237389638850564774412314),(64,711652310115639350),(66,14698094737),(70,155185874952025959905368638676399080857622),(72,856725237389638826925274611738),(73,421969577030705656456758333513648002187274),(74,596749967690269139897831129117),(75,85772108693537),(77,16443138203),(78,66499000662538279307149450),(80,13892821145),(81,792354166521639932313790054430),(82,37783101309053563100700689),(83,16107331696),(84,655985174376424807583278212126523752513143075622105530378),(85,442401),(86,4949452702198146668784348896100498),(87,139104395919520),(88,391858252256100374),(91,14496800913),(94,1286198),(104,87421711753355),(105,1085496717980836020),(106,3624255518),(107,7600707110802758688810),(108,8634062628074833526922),(109,8080511661237051899962),(110,309519769796358257985093820442),(111,120410416037963),(112,4280162589091381624882),(113,517964540790104090),(116,4612194984015327379516),(120,1139543212648005808),(123,139098892509337),(124,118761148645533),(128,309519770386672096487546535967),(131,37783175123059703584112682),(132,684626315781218328),(133,770202957992124550),(134,139104395944096),(137,8855148810440888557599),(147,927828391502405671),(148,981871590655615111),(149,563012079787966481),(150,139102717739165),(151,503677388511103851826673063300294013976610),(152,9298240006267967332527),(153,16174882992),(154,708167595791297905581151739926),(155,153522700935586343001455280150),(156,896306371617738378730550288463),(157,4612167953620597448730),(159,3408030),(160,10994750418568285085706),(163,117570471193471488694116358),(164,10551816850933027127318),(165,14228750536),(166,87421510402081),(172,10551929455767118389273),(178,8892051306340070596638),(179,16979796113),(197,71031734548770148672823434),(198,94018043199622),(199,98416089710726),(200,623994324019698914304952778890),(201,14905419600110310195234),(202,95117554827398),(203,99515601338502),(204,68722698215453),(206,139102718124192),(208,16980353224),(209,120960977207450),(210,503638508409663170661393010583121042931746),(214,139102919475354),(219,120411020452000),(220,10847144907794660253702),(222,8634071641874446803144),(223,508940846780121105),(228,132505044123808),(230,98967590600758),(231,14228791503),(232,3440702),(233,8670987647470515396778),(243,13355924648406880313355),(244,16174973137),(245,10994736874783114616842),(246,10994736881380184383498),(247,139100771705005),(248,704545),(249,1085496717980688557),(250,1777868),(252,15772016779),(253,9335137998015013806219),(254,6644457523),(255,1053937981860438154),(256,67),(257,83566574952471),(258,14564294809),(262,16175038624),(266,1139540462795325640),(267,130304208887976),(268,9335133493865228107976),(269,995415378242396298),(270,53175488817531951890484527190117826592),(272,139102717730973),(278,1193225992035504769351963476334033625973735442),(279,9298212941231439978587),(280,792729753094529159),(281,96768768688167),(284,32989308600346),(292,16980246688),(296,118761216082077),(297,788223404620783751),(301,132505044066449),(302,139104664559832),(303,131953275027600),(304,139104395919438),(307,8117540287063797440660),(310,8670987639222432776239),(311,117570471175457090184601610),(317,14698619082),(318,12081062034),(324,34760565286481620881547311),(325,14564335823),(326,139102986330258),(328,127558181429409),(329,120410416431258),(339,14228791441),(343,1053962173465280683),(345,139102717730961),(346,71952335094391536853286647774283251735),(347,1414163272303001642),(348,1414163272303001626),(349,120407127719969),(350,1414162721943142426),(353,1540350377290588182),(364,2150183024433192946639856491315210),(365,120960775872665),(366,76473413581743399508738248),(367,13892821137),(368,1085481873298555055),(373,1612416773058781222),(374,134156593594569),(377,132505916866772),(379,132505379938511),(382,37783175096033157212422223),(383,1414162721943052317),(384,1441185969645944864),(385,9335110974765364846745),(386,129205167055002),(387,10551803340134145040406),(388,11142297321521979711530),(389,79171682574367),(392,810744701695393960),(395,911158025053400111273719726114),(396,1053928081825472543),(397,64475265903537215234865255472750149664),(398,121510733406343),(399,837755302798901281),(400,2028471242300489109506482273075206),(401,113812741693515),(402,121509927714973),(405,1441214007192444960),(407,14765203601),(408,120960977674442),(409,13959954589),(411,1085497266461343889),(412,103371201069098900751310918),(414,279240771163602966),(415,86871620321313),(417,12027664488512367419398),(418,8855274888140710928435),(423,65893319920804791843020817),(426,1058466323519627468),(429,11585118278274758623263),(432,6368961373795883989433495669055534),(433,14832853192),(434,846779544954421395),(435,139104395919567),(443,12175256455500821782538),(444,98967791960232),(445,3691241495),(446,563012079788089376),(447,1085496717511073962),(448,16174522521),(451,15772278923),(453,16980476117),(454,1053957225595887754),(458,1657386792527724592),(459,1711436585126035516),(460,86871619592222),(461,16174932128),(464,111611974221965),(465,14832754893),(466,1657386792527921200),(467,111829881547431942942285874),(468,121510599196879),(469,139102113751193),(470,1425454),(474,1504246261309063238),(477,114363102478407),(482,1657386792527716369),(483,120407261946010),(484,98967926169768),(485,129206509478033),(486,1139543212648136782),(487,13423059089),(491,134704940146848),(492,16980238496),(493,1711436585663037500),(494,1711436585662906428),(495,1657386792259289136),(496,13429788193594314154028),(500,9335151511563211866284),(502,7343088965789655503642497999257626),(503,9335137998015014060238),(505,129206845038727),(508,14698537165),(509,3858165047414339973377920158115503457595179014),(511,1085487920679870664),(515,196818420490275),(516,1058448727440834699),(519,121509995208864),(520,120409073909917),(521,1085495068377948360),(522,9298140911678572953745),(524,15772360911),(525,10738704529),(530,12618500774807896514642),(531,1540279456911474710),(532,113810057953313),(533,1540278906820018198),(537,428),(539,396364600662482975),(544,3948017612972844769342),(546,1085466478256726191),(547,129207314800794),(548,940939013525403965817992208413),(549,413),(552,2028456387322359838346022978994186),(553,132505379922118),(554,120960776306895),(559,8634058125027646300298),(560,481939041164967978),(567,132505849299097),(568,13651671607113128214578),(569,9298240006267967611082),(572,16175030432),(576,120407261913233),(577,4243233078743140909098),(579,13960315040),(580,34760417753075723381891134),(581,108207494769468566795665455),(582,3383355),(583,14020088508102268911645),(584,132505983516829),(585,139103053684943),(586,3407934),(588,4243233078742872473638),(593,103371201285295322297516054),(594,10604445719),(596,130307833077937),(597,856730677555827116400691798094),(604,1139531116744794265),(605,139101979762861),(610,94016633266226),(615,1080981022718935184),(616,108816532138533191453835302),(618,481918149437308975),(620,131957033337000),(630,59485224696296469153607600217912557602),(640,32989308665882),(642,8043708259925788049435),(646,517946396431958042),(649,927827290380050463),(650,1080994218401956027),(651,121509457936414),(652,1135037413930541228),(653,1085497817961980074),(657,279249568330498086),(658,34760565381070958293868591),(659,517946946456313882),(661,62264992764293885437665306),(665,702611573272993819),(671,481917599077490714),(673,10671571097),(675,70730203750352728617369650),(680,1657386792527724591),(681,112443752373284640605503538),(686,14630977626),(693,3357640721874572009491),(694,235303877877822),(697,18740564079054366466899994),(699,4243237584543737692202),(700,1115127104774112050517557689388554705292050438),(702,120410684514451),(709,9298140883638609731611),(711,12550791307),(712,8634004031248475471914),(713,70729023154203670889316390),(714,37782879731918907835105297),(715,11806479219253095694365),(716,14351864145614343323654),(717,120906233110587044828446770),(718,14499438098204019736582),(719,14647012050793696149510),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,15089887040847405711394),(724,3449143),(725,16616952421096962606098828193041743903),(726,3514655),(727,3547451),(728,86871888756769),(729,4243233054552609906714),(730,1139542662825083061),(736,13892788369),(737,14161445043),(739,8892384605701469175984),(741,12212194965348715659298),(742,14794739135668052885538),(743,14942159963120948469778),(745,986375740105891990),(746,3186987),(752,13490135185),(754,3481903),(756,3547439),(757,18611220377559431438428876180721778719),(761,121510732546095),(762,132505983983792),(764,3547447),(766,13651644576718465384498),(767,3416379),(769,6862913961276924706847),(771,13577366650333239574575),(772,711649014735487006),(774,68723436552224),(776,3547457),(777,80273610948710),(778,103367400792108542871592982),(781,15052993570294320398402),(784,981870490875019297),(785,846816880928945627130434871318),(786,3506223),(788,3514703),(789,103366957998188231465033759),(790,8634062628074497917066),(793,63),(794,3514711),(795,13893214406),(798,981871590655082529),(799,927828394858102817),(800,3514715),(802,1080944184179867760),(803,842260551895662620),(804,1053922586415644778),(806,15638061257),(807,3449191),(808,3481959),(809,1360149213027319846),(814,9298244509318241820880),(815,3416427),(816,3481963),(817,139104060244156),(821,10551929453568162258970),(823,120410617364555),(824,262473513392659557448776220682),(826,684627416971264055),(827,86871888822305),(828,3416435),(829,3449203),(830,4612194984014522073136),(837,113813212414112),(840,32438814507037),(841,102816082509963),(844,138550948626493),(846,132506923425997),(847,12618257541945044385871),(848,91819959640199),(854,71335294344912791248945290),(857,927828394321231905),(860,1085453831523016735),(869,684627416971264024),(870,1058448728716075162),(874,86868264411159),(886,1139543208419901470),(914,94906506713487256041439262),(915,8892118861434395500689),(921,72846451538343741617324062),(925,8043496572600890507354),(927,129207784521837),(929,8855148803290573307934),(938,3473470),(940,9298140900131283918875),(941,522480785270915134),(942,1053928081825701947),(944,8043618172539943247899),(945,113253321924639),(961,8855279415932480438384),(969,227808473316451472254693490710),(971,927827290380279867),(974,119856968712247),(984,24832065637),(985,981886976972283931),(987,1080950782457413665),(999,97315167920157),(1007,7870322672226009646551059661111330),(1020,1053962173465305226),(1021,562984041503260701),(1022,93694961032858202682998803),(1027,196819494387753),(1028,1053944575104409658),(1029,128650578780214),(1030,91277847448039477437923375),(1031,3547423),(1034,114912857038895),(1038,10738720915),(1039,87971601784967),(1040,1612416773058781282),(1041,13893157009),(1042,10671538321),(1043,132503701938349),(1044,916146359275120907338318757918),(1047,7490080713748104462364),(1049,1139543212648317130),(1051,132505111232672),(1054,16376463513),(1055,9298240006267967348906),(1056,1080947483117223969),(1058,1053921485226065969),(1060,1134987379708313724),(1066,1139531116141191322),(1078,3416445),(1079,14315123807345938333762),(1083,720663362091032723),(1086,842260551895662682),(1089,3416411),(1091,120960171901073),(1092,120410483581133),(1094,13893214368),(1096,1139543212648112304),(1097,10738720795),(1098,981847947531182163),(1101,102265051201597),(1103,130306826453197),(1104,8633787858466026315806),(1106,837756402579324955),(1111,119852807610407),(1114,120409073909919),(1115,11585073225236054728730),(1116,8633918497494601515146),(1119,2170465435547780508135207559380998),(1121,1134992876326101023),(1122,114363102060679),(1124,1053944579131490442),(1126,1135011021960085660),(1127,990912328639144095),(1130,13208332681418425950255),(1131,227),(1132,129207784136843),(1134,1139543212648317098),(1136,129205167063215),(1137,1139531115805270173),(1138,990912328639144083),(1139,139102986297517),(1141,102816082665626),(1142,11745444009),(1144,1053944579131490459),(1146,80273610948654),(1147,16443400338),(1148,132505044328583),(1149,86441553801710807428620317),(1154,1134993977985441822),(1156,132505916866767),(1157,1139543211574493391),(1160,131951059410991),(1161,14020088508102268911676),(1165,120407194779795),(1176,120407261962379),(1177,14497194144),(1178,138548666662967),(1179,114363101438023),(1187,121510733422799),(1189,9298240006267967594703),(1191,79167991635984),(1192,10671571089),(1193,129205167054982),(1194,139104597270716),(1195,79168461463583),(1199,104576695564619044209549341),(1205,13356005721448725102666),(1208,13960339531),(1209,1139539913509298381),(1212,120407261962397),(1215,16174932170),(1217,132502896582791),(1218,14315123789751940145186),(1219,129207314809039),(1222,10671570977),(1223,16174932166),(1225,113813010128967),(1227,10671562887),(1229,15906570445),(1230,842260551895662646),(1233,15772377293),(1235,891425031278863905493223014470),(1238,8707921672962785788108),(1242,132505647972497),(1245,9335151511563212128465),(1246,9335151511563212128460),(1251,109412145684615),(1255,13758603409),(1257,981886983818403975),(1264,1085486271344926873),(1266,9298240006267967471818),(1268,122407096840658888262115334),(1276,132506990485703),(1280,130305953980587),(1281,168229171781655),(1282,1085496717980950733),(1285,102815746965650),(1288,1103511116020621519),(1290,927828390495969310),(1296,1139544862318362829),(1297,12618090908207934595091),(1301,1441220604195110944),(1302,1139539913106481325),(1303,139102986395829),(1304,103366643843242),(1306,247605539200129040543652315146),(1314,62126433886240),(1316,86441553801713007995387935),(1318,132505044304017),(1321,114363102470279),(1323,68723436568618),(1325,842269349062525062),(1329,14905419600110645796898),(1330,986403780672577695),(1331,102816485294234),(1337,11745443974),(1339,109413152407687),(1341,132502896558225),(1343,12550660253),(1344,120411087610010),(1345,103366643761299),(1347,1053962173465280650),(1350,8670987648019868237962),(1351,131948911910951),(1352,16443138194),(1355,27586958531725566733702461551460960173513735553030),(1357,96217066455174),(1360,1058470171944542378),(1361,2089335797133173826439968242941962),(1362,111829918476942290041921591),(1364,11031603344631304355874),(1368,29922832695026112912244742),(1370,120410080493714),(1379,132506990543049),(1380,129207784546474),(1384,86871082917935),(1385,113260302041135),(1387,7600896314770914394139),(1391,76170370389031857075880091),(1392,1139543212648104124),(1396,986376289995923603),(1400,810742502202261534),(1402,1139539913509134509),(1407,8634062630277010899082),(1409,806231754809622662),(1410,9298140916629864972444),(1414,4612194984015730008106),(1415,71032730812578761746538634),(1416,1058448728514551943),(1417,1135028616763613340),(1418,1135026966354985116),(1423,8892141388778314014750),(1425,139104060137653),(1430,13893189777),(1431,1139544862318485692),(1432,1080981022584717456),(1434,132505178193967),(1435,1135039612953428137),(1436,6936818041062713122950),(1445,8043618173089700036743),(1447,8633913992795529773191),(1448,108202698242195238399959087),(1449,11812593703),(1450,981899631557959818),(1451,9298244509314483322985),(1453,1135020364117237831),(1454,1053962173464789126),(1456,247606446115881703097323814922),(1457,76473450479738993033724076),(1462,139104060399804),(1463,1062978719843836079),(1467,119310904803489),(1471,1139513522210095258),(1474,810742502202212376),(1475,1053941280395296874),(1478,113254932537383),(1480,13893189771),(1481,96768768671878),(1482,1053944571010342955),(1483,716157013348991110),(1485,708157923277643610149401911318),(1486,10200801303),(1488,98967590600806),(1490,1085495067438088337),(1492,129205167055017),(1497,86871619977249),(1499,114362699473049),(1504,6126025544605040431963892701560870),(1506,121509928026273),(1509,132506923524303),(1512,1067482318263410859),(1514,8634058125025498710151),(1519,118761148645521),(1520,9298001285247925452954),(1522,8043618171438351753274),(1523,1053962173465092266),(1525,132505849766095),(1526,14765236377),(1527,134156593594537),(1529,108202661326189092844003375),(1531,1825612478804273427332050008104978),(1533,10201726992),(1534,113260301303855),(1535,711652309847171095),(1538,1080977170870698031),(1539,8855419025868774957083),(1541,8043708243427744768027),(1542,119852807479319),(1546,9298240005716868702286),(1547,1135020365459718191),(1549,1139540462795194525),(1550,122407096840672632358789126),(1553,108203104088588605979025455),(1556,1134993977180651599),(1558,6862891436128740794384),(1560,113256543150111),(1561,9298244509318241714383),(1566,79171682951199),(1571,981870487519322139),(1572,139102919458976),(1581,981871590654828571),(1588,203417369329699),(1589,76473450479738993235148974),(1591,109412029908202684592807978),(1592,132505043869767),(1598,9335151500013440573595),(1606,119310971953286),(1618,1504317179809054790),(1619,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521837 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf207ac3350d15 0x18cc180411b8c66 0x5263198148827b 0x1fea0adc6330539) (w 0x80445f415f8c66 0x5be31981d082d7 0x1d520bcc6330929 0x18cc220419b8c66)) (q (w 0x746100859e838b 0x1692127c2010b45 0x80443742778402 0xa1e100861a84f3) (w 0x167214ec2010b31 0x18cc24442bf8402 0xbe610089e885df 0x1262180c2011545))) (q (q (w 0x18cc3ad433d8c66 0xd4e3198bc0868f 0xdae3198201152d 0x9a1dbc6330cf9) (w 0x8042e740278c66 0x9be100826e8877 0x120a0a3c201028d 0x18cc29144418c66)) (q (w 0x116e1008bf6889b 0x2e6a233c2011839 0x18cc09a446d8c66 0x8b6100822c826b) (w 0x11f631982010af1 0x120e10086330b55 0x1182080c6330201 0x18cc2b644618c66)))) (q (q (q (w 0x15631980548913 0x6fa24ac6330a55 0x18cc3c941bf8c66 0x12d631987fc8933) (w 0x1f7a18dc6330635 0x80403b44b78c66 0x135e319854680ef 0x15aa000c2010001)) (q (w 0x18cc2b944eb8c66 0x80431980288a1f 0x80431980348053 0xad631982b4806b) (w 0x2a610086330151 0x41a06bc63301ad 0x18cc05841078c66 0x13e319804e8163))) (q (q (w 0x3a2031c63300c5 0x18cc2bb40e98c66 0x148631985928a23 0x372144c6330511) (w 0x18cc04640dd8c66 0x18cc09b408d8402 0x38631980e0826f 0x182a037c63300dd)) (q (w 0xb3c18d42018896 0x14a60a187608a47 0xc12248c4910419 0x9d429f418b8316) (w 0x14b635c85b08a57 0x2e4211cc0ef0471 0x8ec0134385870a 0x14e6139815a8a6b))))) (q (q (q (q (w 0xeb213cc29d04f1 0x19c228453b9192 0x1d343ee839100aa 0x1eb41fa83eb085a) (w 0xfae31a84328723 0x10b40fa8391084e 0x103e207849e8723 0x113433684bd0749)) (q (w 0x5d423744278896 0x11be251871288a3 0x116a200c4cf0801 0x128e30a833b1446) (w 0xae20f3c37303cd 0x1eda01fc2b7007e 0x46a089c71f0226 0x4ba15cc501052e))) (q (q (w 0x129c16986510cf6 0x1834013819b02de 0xdce3a287d50fd2 0x168225ec03b0ce1) (w 0x1a8454d44cf853a 0x16bc18782b68a7b 0x144229fc2710056 0x69c19e40298052)) (q (w 0xe1418e86448a8f 0xd143bd431d814e 0x159647083ac868b 0x56a15fc2bf0c39) (w 0x1a64293456b834e 0x8ec29b89108adb 0x15c646187228adf 0x1c3a2b9cc5b0a4d)))) (q (q (q (w 0x19122bac6f102ba 0x29ec1d64577805e 0xa1e2d382868af3 0xc0212bc2570759) (w 0xada2c4c44d0072 0x168425b81db052a 0xa8414f830f00d2 0x8dc1d642958bd2)) (q (w 0x3f607e811a846f 0x5e00a80170679 0xeb22c6c27102b5 0x23ac1d645939752) (w 0x2fcc0fe815a8b33 0xc141d641fd8362 0x1dc4299811a860b 0x13c3114533817a))) (q (q (w 0x6e412785d68b3b 0xd8618683608373 0x120a2c6c0c90b19 0x152c1a3459f86c2) (w 0x152c13284d68b47 0x19e41a284708b4b 0xd3c35b434582f2 0xbf21a7c7150f96)) (q (w 0x1c54391871d07e2 0x87217ec7131142 0x5e42ff844b0c16 0x8d611a83ac843b) (w 0x59c10144718476 0x1ac42e086d08b57 0x18fc1c085128b6f 0x5f444345b98286)))))) (q (q (q (q (q (w 0x59c3bf45bb88fe 0x12bc25883a48b7b 0x7ac12785dc8b7f 0x171610e87ac83d7) (w 0x92c033806d08f9 0x111a033c483048e 0x284463e45c981d6 0x67422a8459013a)) (q (w 0x2761c2838308d2 0xae20cec1df056d 0x1d1215cc0ef05aa 0x31222e7c1830ca6) (w 0x11a408683d71376 0xcc408a838c821b 0x11ac24f849d078e 0x284443833e822b))) (q (q (w 0xb5411c433182ae 0x8ce11983ac8473 0x137a1e3c1470b41 0x11821ebc1df09f6) (w 0x154c15684df07c2 0xb4c2d386690d0a 0xf860b7867b05a2 0x77e0ef820f09bd)) (q (w 0x83e37e83810db9 0x6b226fc1670d49 0x12f411c45a787ce 0x1c0412684de897b) (w 0x4c13a81ea89bf 0x61411382070076 0x16b411c830705fe 0x9d601585af0866)))) (q (q (q (w 0x8b204ec3550139 0x46c280808704d6 0x16413782b4845b 0x1aea15ac11b0056) (w 0x1afa17fc6dd02ce 0xbfa183c77b0b56 0x1cf43bb80b9056a 0x27215ac11b0f9a)) (q (w 0x12c41ed409d87f2 0x172433543558966 0x1b440b3879087b7 0x84c07844b18d62) (w 0x3c663588dd16c6 0x77e25381df025d 0x84e3e8821d0fd9 0xdca2d5ca570fcd))) (q (q (w 0x227c2c041df83be 0x15242a583e7137a 0x172625385818a8a 0x6243a08b0d0e99) (w 0x81c1e345d1830a 0x295c29382a1053e 0x1f543f8848305ae 0x120e138806d0e8a)) (q (w 0x56c0e181830371 0x127a0dcc27101f6 0x70e0db83630516 0x1dfa23ac4750085) (w 0x1de43bd8b95161a 0x29dc53945d79016 0xda422045d98782 0xec10481ea8bbb))))) (q (q (q (q (w 0x149c28680c1030a 0x2e340ad41eb8026 0x2d4c0ad45df80e2 0xb861ea82e08bc7) (w 0x178e0b785a90bc5 0x31c06082bf0685 0x41c01440c78192 0x9cc134816a857f)) (q (w 0x5bc2d4815b00d6 0xafc1a0816a8687 0x1484266827304d2 0x1e1c0d8848b02b6) (w 0x1e2c3b487890e5a 0xafe0b7864f0b52 0x1e243c286150f01 0x30b21f5c3eb0683))) (q (q (w 0x50c08d8ad700c2 0x37e06f84e08287 0x54440e853d11e1 0x5445f3804909c3) (w 0x20740fc8a9a8093 0xa2422182bc8a7b 0xa2601585af04d6 0x64c18084670a55)) (q (w 0x138c27b83750512 0x1ca43b9880b0a22 0x6cc0d581790cbe 0xe2455a41ab8eee) (w 0x1b5a08fc009023e 0x11820d9c6c50892 0x19ec2a483e70cde 0x274c0a8428982de)))) (q (q (q (w 0x3ac07142bd8a7a 0x1b4405f834086eb 0x2ba449881908713 0x6dc21c81c28323) (w 0x11e458a8516836f 0x121a0e1c491041a 0x197221cc3d10d3a 0x2fac1ff849b09a6)) (q (w 0x33c01643ff87a2 0x33e0fb83ac805b 0xeb20ddc1bb0759 0x88c0ff41f784aa) (w 0x956111825e83ff 0xeb212fc8f10759 0x23b41d6444391ce 0x14ae34983ac8893))) (q (q (w 0xeb2129c2530759 0xc441d645e7961e 0x17b659c83ac8623 0x16a2f7cb4f0759) (w 0x88c078405b8446 0x88e11188b881e3 0xeb22fbcb930759 0x1b341d6437986f2)) (q (w 0x7600e83ac8bff 0xeb2300cb6f0759 0x260c1d64047808e 0x8c611883ac8c0b) (w 0xeb2222c4450759 0x2f9c1d6418b8316 0x185e39383ac8c1f 0xeb22c7c58f0759))))))) (q (q (q (q (q (q (w 0x2c441d641318262 0x7be0f783ac8c33 0xeb228dc51b0759 0x209c1d6461b94b6) (w 0x7e60fc83ac8c3b 0xeb230fc9530759 0x178c1d642e185c2 0x138627083ac8bc7)) (q (w 0xeb229ec53d0759 0x1241d645d98bb2 0xaf615e83ac8093 0x13821d6c375029d) (w 0x14f2024c049070a 0x33447a44e1903e 0x11c60ec8470819b 0x93a311c2cf004d))) (q (q (w 0x10c24e46278196 0x642021c157025a 0x82c338412d82ea 0x103e1e9840e8323) (w 0x174c0a7810b1519 0x5b440f80cd02da 0x42e1b08026819b 0xac2d787a10f2e)) (q (w 0x614065836a8ba7 0x6c4184815b096a 0xb62156c2ad0c5f 0x1cb43c483090076) (w 0x18bc39e81a485b3 0xa1416c827105a6 0x17a41218a450542 0x5bc33d802b0bf2)))) (q (q (q (w 0x12cc25685448c5f 0x1c3c06481348967 0x1b441d5817b013a 0xf64015880f0546) (w 0x2924392409d8016 0x124c36286f7176e 0x1d423f81a108d2 0xd8401382cf05aa)) (q (w 0x203c13884b30546 0x5bc33d802b0b5e 0x25cc005809d03ea 0x169a03ac8d709b6) (w 0x19ac1f580b101d6 0xcec015880f0192 0x1ab204ec7890f02 0x10f416d84b909e2))) (q (q (w 0xa8c25886d1078a 0x1e0404e870f03f2 0x19b446b85690f1a 0x4d600580750896) (w 0x19ac00a8183078d 0x11fc5f644938b1a 0xb5424986e70d8e 0xa7c1b0802705a6)) (q (w 0x16bc2fc880f0546 0x19ec13884b30056 0x13c41e245a782de 0x11ec2e986a5135a) (w 0xb6c0b384b9019a 0x112c33688d7087a 0xd8401382d503f2 0x5bc33d82710966))))) (q (q (q (q (w 0x33626d802b0b5e 0x88423f85610b09 0xb3c16a80cd0d8a 0x169c1518361004e) (w 0xac2d784db0542 0x5bc33d82710966 0x88615085a6819b 0x15dc15189970dc1)) (q (w 0x4d4066822103f2 0x1d626d80750016 0x7d435882b30085 0x139c2788509078a) (w 0x1e0419d83b506d2 0xf640f887890f1a 0x3360ab82490786 0x7d419f89cf0ced))) (q (q (w 0xe52021c043087a 0xd8401f82b70322 0x136c18782a1053e 0x4d613885af0786) (w 0x10c0c8c89300c5 0x10cc3368629019a 0x235c03a81570896 0x17c25840758036)) (q (w 0x2a1dac70f0546 0x15a426d847b8c5e 0x11fe0b7867b0966 0x1c7c0ad805f060d) (w 0xed4138847f151e 0x1d401585f90ad2 0xa8414f82d8860f 0x1e1c3c68243148a)))) (q (q (q (w 0x11ea16cc02b0bd2 0xed60b7867b0966 0x39c0d0835f0491 0x1b8421e82db02ea) (w 0x2a3c0ad82a30166 0xc1c16c8271076a 0xac2fc856909b6 0x19b406640e780ea)) (q (w 0x235c21986290896 0x4c14e40cd81ce 0x16840d884b502b6 0xadc0c281db034a) (w 0xc3c150829f007e 0x69613884b303e2 0x15a426d80e7019a 0x19ec01585af0bf2))) (q (q (w 0x1d600d807502de 0x19ec259837d08f5 0x642066c27102de 0x17e40d240e782ae) (w 0x5bc33d802b0b5e 0x536059814c8323 0x1b420bec17d0835 0xd7e05083078546)) (q (w 0x1e1400580c908da 0x12242d688d71296 0xdf603a87910f1a 0x1b44126817f0d61) (w 0x180c34c82a3004e 0x68c22e831a876b 0x3ac076829d05d2 0x19ac1f580390946)))))) (q (q (q (q (q (w 0x1b41da800b0192 0x182c347837d0f02 0x122422585ad0c6a 0x1e243c8878d0e1e) (w 0x1b603a872d0f0e 0x1c8c3ac81eb0235 0x5bc33d84b3043a 0x136c4a580ed84e2)) (q (w 0x68e03688d700ea 0x1eb205bc0b70d85 0x1c8c3a687f100ce 0x5bc33d84b3043a) (w 0x136c03682710346 0x5d4270406d80ea 0x68e03682a30da2 0xb6c096821b08e5))) (q (q (w 0x28434c41eb887a 0x8741b086e5004e 0x16bc33d82a30966 0x136c138802b02de) (w 0x1b9218dc1a300ea 0x12cc10e82a303d6 0x9c418d816f0cf6 0x136c03681f90346)) (q (w 0x1ac2036c8d700ea 0x1c3c2ba81630836 0x1d6403141a382ae 0xc9419841eb8e46) (w 0xb5c2b9831b82ae 0x252c192c1a303d6 0xcc603688d700ea 0x11941bec2a70b61)))) (q (q (q (w 0x7d4243849d08d6 0x159a1dac1571346 0x145c2a5835d86ba 0x74c08180e1093a) (w 0x106c199834f1662 0x295c293857303b2 0xcc41da81eb05ae 0x1d408981a304e2)) (q (w 0x1b40f8815711ae 0xaf40fa80f881c3 0xc7a0e9c94b111a 0xaf60ab812d12f2) (w 0xb6c0a7845d06e9 0xfac1c480b3087a 0x18d40e982bd0f0a 0x1d43c8878d0912))) (q (q (w 0x1b40f8815711ae 0xa9c42042bd81c2 0x4b424e813508ca 0x55c4d181f5090e) (w 0x15dc40f8840825b 0x55c20d8333026a 0x185439d413583f2 0x25440a6814f012e)) (q (w 0x149c0758c0b188e 0x18d40f881570d32 0x4b409a814f8866 0x5bc336867b0966) (w 0x9c40e9844b0056 0x55c07081f9057a 0x1b646b807500da 0x5c407c828b0665))))) (q (q (q (q (w 0x32c01f829c81c3 0x3e625b815b096a 0x1d14547800b05ae 0x17e42f480cd0fe2) (w 0x9c4259802b0b5e 0x136c0b7867b05b2 0x11ba096c06d00ea 0x141414a80c501f6)) (q (w 0xb5c52b8527030a 0x68c13881a5064a 0x1d426d83b50f62 0x18d401585af0bf2) (w 0x1b40b7867b0866 0xa1a07dc12d03e2 0x13fc27e854d0996 0xf0c1cb83dd07be))) (q (q (w 0x10f416d84a108ba 0xc3c150829f0da2 0x1e443c682430546 0x19b439687870f12) (w 0x4d60ab844b0d1e 0x10f416d85f3115d 0x6bc0c986dd08ce 0xa8c150829f0362)) (q (w 0x76c075814d02b6 0xb5c52b8527030a 0x4d413884b30322 0x17e433d812d01f6) (w 0x136c036802b02de 0xf6c005406d80ea 0x1d6015880f0e46 0x1052036c06d0035)))) (q (q (q (w 0x2f7c35840fb82ee 0xc7c378843d02d2 0x25cc1e6412d82ae 0xf3403a4135875e) (w 0x3b410e83af140a 0x1b446b813509b6 0x5bc33d82710966 0xa740f0805680eb)) (q (w 0x12dc00584b50196 0x1f9c3e581b102b6 0xac2fc85e90e9a 0x5bc33d82710966) (w 0xa1415082ac80af 0x17e42f480270612 0x95c17040ed8056 0x14a41c0830682d3))) (q (q (w 0x1e1406483f10932 0x696005845d0e1e 0xf44243815700ea 0x2f2c34e81f51212) (w 0x23145a5407580da 0x3841df8b130692 0xf341e88bcb00ea 0xebc34e81f51212)) (q (w 0xc1a03ac01b00da 0x1c3c02f86b10b82 0x9bc1e786a683a7 0x12dc0ad85730266) (w 0x6140f0822506aa 0x17e416b823b0482 0x183452b868f0bd2 0x9c402b844b0056)))))))) (q (q (q (q (q (q (q (w 0x16c036813503a6 0x10e2099c07511ae 0x9042db41d382ae 0x1e44378815f0546) (w 0xa1e21e89e083b7 0x16bc32082a30365 0x112c01584330d1e 0x3840ed8057050e)) (q (w 0x235c09a805b0266 0x6c03681d300ea 0xb3c2ab8b2e80eb 0x224415b81f70792) (w 0x140c46e821503b2 0x32945634133940a 0x140c419821506d2 0x12cc2e24135940a))) (q (q (w 0x6ce138816f0cf6 0x184a0b9c1730c2d 0x5b60b6881f10ee 0x6c425a8069096d) (w 0x74e3d6874d0fce 0x298c25a862702b5 0xa7c0c281e1044a 0x12cc0e98a570c1a)) (q (w 0xac2fc85e904e2 0xfba0e9c16f0cf6 0x4d41f741338266 0x1ac40428306826b) (w 0x5d418341db80c2 0x11e40ed870f03c3 0x2f940ba83ac83b7 0x2cc06483810e1e)))) (q (q (q (w 0x76c3c283410712 0x2c19d81350f22 0x1d403687890f02 0x10cc31a862911ae) (w 0xac2d7859e826b 0x5bc33d82710966 0x8560ba893483b7 0x124434c858b0a4d)) (q (w 0x76c391821508f2 0x4cc10e81b30e9a 0x19ec09a82710966 0x136c015816f0b5e) (w 0x4ce03688d700ea 0x1b407881d30015 0x1d4099813511ae 0x17458240f18036))) (q (q (w 0xd041c480b3087a 0x11e4248820d07de 0x7c40ab807500da 0x53a02ec8d701e2) (w 0x17434c857303f2 0x11e41f784330c6a 0x3c40ab807511ae 0x3c40ab849100da)) (q (w 0x10141fd405d80da 0x31421e8351160a 0xbbc1f880bf0196 0xd041c4849116a2) (w 0x1cb43c487810f0a 0x193c21986410c6a 0x6c40ad413382de 0x17e42b98c47029a))))) (q (q (q (q (w 0x149c07582710056 0x4cc02b82d70922 0x5bc02e867b0f62 0x7c403a88d707de) (w 0x1b4078815708f2 0x3ac4a840578036 0x59c01882da80bb 0x56a018c0f7087a)) (q (w 0xe92036c0cb035e 0x38409640758486 0xc6c21440f18346 0x4b619482dc81ef) (w 0x11f425383d70aa5 0x3fc0dc829f0cfe 0x203c064866b028e 0x5e432f802b0bf2))) (q (q (w 0x5bc33d82710966 0x24c07f80628267 0xac2fc858d0306 0x1da031c27103e2) (w 0x18c38f8707062a 0x5e432f83d70a9e 0x15241fa84b30a8a 0x9c40b7867b094e)) (q (w 0x1724417406383e2 0xf0444d82d5089e 0x3ac08880250a4e 0x2cc48d815511ea) (w 0xe1429d81a702b6 0x19ec01585f9087e 0xebc138805702de 0x554011804c80ef)))) (q (q (q (w 0x764157850d01d6 0x13602b80770c1e 0x193c3a281df0fc5 0x9c425981790cbe) (w 0x2a03bc16f0cf6 0x4442b64135874e 0x2cc2b5411181d6 0x15c1c281550a76)) (q (w 0xf9c2d189bc828f 0x53623481ad10aa 0xac407866b0015 0x110c13185ee829f) (w 0x5dc06d825f0376 0x534075814f0e1e 0x11a402b8809021a 0x1c3c04e800a81b7))) (q (q (w 0x15c08680db03c2 0x36e1718b60813b 0x9c14f82471469 0x41c4b5804101b6) (w 0x1e34150809d0f22 0x1e1c3c488090f16 0x27602b81790cbe 0x53602682210015)) (q (w 0x1b7415a80a11149 0x534253871b0546 0x19c3d341a3809a 0x5ec36e41ad8e3a) (w 0x1c6c15a88a50546 0x9c425981ad094e 0x15c0c4816f0cf6 0x11602287e282f7)))))) (q (q (q (q (q (w 0x1b720d9c2a30dbd 0x5d40d984a70546 0x16040d1804502f6 0x5bc33d810d08d2) (w 0x5ee04e827100ae 0xae436e80a10df9 0x2a0d1c71b0546 0x153c36381bb8926)) (q (w 0x203c49a82a307ae 0x5e432f802b0bf2 0x5bc33d85450966 0x91c0dd41d384e2) (w 0x1a640138743053e 0x17e440780a1010a 0x19ec13884b30056 0xa840e982a102de))) (q (q (w 0xf1c29341bb894e 0xf5c2a781c70022 0x1c7c1b9857705ae 0x15140dd87450fe2) (w 0x5e432f81a3094e 0x5bc33d82710966 0x15c0bd8213070a 0x4440a341bb813a)) (q (w 0x9c401585f90376 0x1e920a3c17b013a 0x114253871b00ce 0x19ec13884b30312) (w 0x5c099418982de 0x1c8c16b80a28377 0x163400a81328147 0x74c042800b0146)))) (q (q (q (w 0x112c30585d10542 0x84c0c4802b0bf2 0x1c7c24187a88147 0x5ec04e80570146) (w 0x4ac35d40a3828e 0x24c457f412b8fce 0x424306413382ea 0xf9c09989350546)) (q (w 0x84c09584a70a92 0x51c051811112a2 0x5ec0b7867b04e2 0x4ca084c09d00ae) (w 0xbc15186e10802 0x28c08889510212 0x15c04e817b028e 0x53c1af8528805f))) (q (q (w 0x1c3c1d58306813b 0x2a204ec02f013a 0x151420583f70076 0x31bc0b7867b0a92) (w 0xdbc26e84f509ee 0x28d2051c1790cbe 0x13dc05182690076 0x1e04637836f09ba)) (q (w 0x1e1c0bc865f013a 0x1e143c588090f12 0x15c3c682a1005e 0x36c0df86b0813b) (w 0xda40208781165a 0x1e44083896b0272 0x1e343c282a1013a 0x1e1c3c488090f16))))) (q (q (q (q (w 0xbc02b81790cbe 0x2a051c14d013b 0x1ce438a82a10376 0x1340d180a3026a) (w 0x9c4017816f0cf6 0xb7c37b404d813a 0x1c543e3834f0572 0x5bc33d81a3026a)) (q (w 0x13401782710426 0x852051c09d00ae 0x28c024860f098a 0x9c40178057009a) (w 0x6b43f4404d813a 0x101c03340a38e82 0x193c00585fd1052 0x5bc33d82710966))) (q (q (w 0x12cc051807700cf 0x15a40b7867b04e2 0x15c017809d009a 0xb6c1a581a080ef) (w 0x10b420686df07f6 0xbbc05f80c50196 0x2c30a83f1154a 0x1d043d387e10f8a)) (q (w 0x12cc21986410c6a 0x15c0b7867b04e2 0x1e74264883c8147 0x17f41d3833b0982) (w 0x129c2a2854b0016 0x9c40b7867b0c9e 0x225422e81c48153 0x1b74005843d05b6)))) (q (q (q (w 0x2a43d287c30546 0xbc04e804d0146 0x19a03bc07700ae 0x27402b802f009a) (w 0x4ac02e80dc80cf 0x2a400587e70f86 0xbc026821300ce 0xd1404e805700ee)) (q (w 0x10a017c057005e 0x176078804d81ce 0xcec1d3829b0a41 0x1e2c3c283eb0f02) (w 0x134033c0570f12 0x5bc33d810d00ba 0x1360f8815700ae 0x106c18f405d805e))) (q (q (w 0x1e041e286b10902 0x1e4427980f100ce 0x112c336878b0f1a 0x55c02b816f0cf6) (w 0x1de02e802f03e2 0x55c02b804901ed 0x58c20d86bc813b 0x28e0ab871d0632)) (q (w 0xaec0318391016d 0x2a60f881630192 0xdb40da84cb0641 0xcf426085271226) (w 0x28540f382d712d6 0x152405487110e46 0x193c225868f094e 0x12cc0f881790cbe))))))) (q (q (q (q (q (q (w 0x44c0b7867b04e2 0x2ecc042830a8153 0x174405180a90e36 0x1dc04e80e70226) (w 0x2a602b802f00ba 0x28c08080630f85 0x17f40f881eb1052 0x19ec02e809d04e2)) (q (w 0xbc054807702de 0xbc03b80e700ae 0x1734139859a805f 0x82400b805d82d6) (w 0x1334195829f0ca6 0x122c3c5878d0362 0x1cb43c387891012 0xac2f4844b0c16))) (q (q (w 0x15c0b7867b0c9e 0x11ec3f44063805e 0x18c33d82710966 0x1de02b816f005e) (w 0x9c426a830d1019 0x119c60d88ae8153 0xc5c0c981af09e2 0x226c12182a10ca6)) (q (w 0xb4416980a90fc6 0x16cc26a85cf059e 0x9c4259807703c6 0x17a4225866d00c6) (w 0xbc0b7867b0056 0xa0c1a340638ad2 0x194c211816b0a92 0x235426680cb018a)))) (q (q (q (w 0x1e2c3c682bf0362 0x1e1c3c488090916 0x19ec327802b0bd2 0x1de017805702de) (w 0x1dc2b48191005d 0x14fa05bc06303e2 0x7c403b80b703c6 0x1e02031c02f00c6)) (q (w 0xda41d983c30772 0x23544b58607066a 0x20243c5878d0f22 0x193c225866d0f12) (w 0x15c0bc865f02de 0x1fa203bc063005e 0x1dc0178057019a 0x78c05485aa816f))) (q (q (w 0x3e40f840cd84e2 0x1f8405b82d70362 0x12cc06687410fda 0xbc031807704e2) (w 0x17a42fc85af0cf6 0xbe02b802b02de 0x19ac07f80150371 0x8d200ac58d0192)) (q (w 0x11c452b406383b2 0x106c36140778c1a 0x55c391857102c6 0x36e0c285ce816f) (w 0x37627982e7062d 0xc22017c02f0035 0x4ba078c1dd047a 0x16bc25383e1033a))))) (q (q (q (q (w 0x5e432f864f0056 0x5bc33d82710966 0x3440b640f98542 0x1ed4065815a81a3) (w 0x8dc2d081a7053a 0xfc11d824501e6 0x1bf444d8691116e 0x1b740b986bb01a2)) (q (w 0x17e42b4851d01f2 0x9c4259802b0b5e 0xa7c017816f0cf6 0xfa068c2a10546) (w 0x12d4076829d061a 0x1d0425b800b0196 0x17a40d880a902b6 0x12cc01585af0bf2))) (q (q (w 0x2a60b7867b04e2 0xe0401382e50de1 0x4bc25886d1048a 0x1e1c40487890546) (w 0xbc28e80570e5a 0x5bc33d864f0ad2 0x3e4169810a8197 0x163400a84930306)) (q (w 0xac2d785f9101e 0x5bc33d82710966 0x1d7200ac2a1053e 0xd8436f80270702) (w 0x9c4259802b0b5e 0x3b6151816f0cf6 0x1cf419e842302b5 0x3b4068818318d2)))) (q (q (q (w 0x147400580150dda 0xac2fc802f00a2 0x32c138816f0cf6 0x135200ac0570ad2) (w 0x2a43f0820f05aa 0x32c13882a3002a 0x13400d802f00ae 0x104c51040158036)) (q (w 0x9140af404d864e 0xfd400b80350126 0x152400583a70192 0xac2fc880f0a8a) (w 0xd602c816f0cf6 0x1dc3a680f90fcd 0x24e15084ec80ef 0x1e240d880f1053e))) (q (q (w 0x1cb43c3878b1012 0xac2f4802f0a3a 0x32e02b816f0c9e 0x2422054c0a90fc1) (w 0x1b4421e83ff034a 0xbc02b80150546 0x50c14b803481a3 0x257c3c280850d62)) (q (w 0xe0437880d10f02 0xbc38782a30da2 0x1e2c39684330c82 0x1e443c480571012) (w 0x5c42484035802a 0x121420f803281a3 0x11440b9881f1266 0x2cdc21e817505b6)))))) (q (q (q (q (q (w 0x9c151823b0da2 0x5401a80d10d32 0x1da019c02f00ae 0x9c4109802f0a3a) (w 0xce02b80150066 0x55c017847900cd 0x19ec019809d03e2 0x11e431e403582de)) (q (w 0x70c296835b0836 0xac2d7802f016e 0x9c40198157002a 0xcc01a80e7006a) (w 0x2a2019c0cb005f 0xac2f48033019a 0xd60178057002a 0x12dc01f84b50539))) (q (q (w 0x1fb43f082d70362 0x12cc03680cd0e82 0xd40f8803304e2 0x17e42d7867b005e) (w 0x54015816f0bd2 0x20da00ac01b00ae 0x16c2017c3e304ae 0x5400e40338702)) (q (w 0xfe403822c806b 0x12202bc32d0259 0x9d4013404982ae 0x19e00a876905aa) (w 0x81c12582810979 0xb5411c80270a02 0x1da426d806d81de 0x2f4377877b0ee6)))) (q (q (q (w 0x2ac00a80d5002a 0x147c2604077802a 0x208c1b4833509ba 0x197c12686af165a) (w 0x5bc0bc86910c9e 0x2f43778777094e 0x1da43bd87790036 0x3da04ec01500ee)) (q (w 0x12603b809d0092 0x2f2c3b889710129 0xebc1e6877f0ed2 0x12434e83d10dde) (w 0x172a03bc015017a 0xadc27c837704d6 0x18c1eb851109c6 0x16540e3823b0206))) (q (q (w 0x16bc32f8a2b05ae 0x5e402c860b0efe 0x202c24682610056 0x1dcc39487690032) (w 0x6c00a87770ef2 0x1241d781690d5e 0x5406a8077002a 0x24da024c0150156)) (q (w 0xb5452240598786 0x6a031c0bd0dde 0x1bbc05584db00ce 0x133a033c015017a) (w 0x1ac03280b5054a 0x143c09b823d047e 0x17043678067172a 0xb54077805f0d5e))))) (q (q (q (q (w 0x2ac38680bd0dde 0x543b487290ee6 0x1a0c2a940678092 0x1ac032843b0002) (w 0x1de14280dc8003 0x2561d7869d0799 0x162204ec0150ed1 0xda465382b1020a)) (q (w 0xb4c01b838704da 0x10cc013864105a2 0x1dec3bb87710486 0x16c04e80150ee6) (w 0x1dc202dc8d70092 0x1bbc0d5836911c6 0x90c348844d08c2 0x202c2eb8b950ef2))) (q (q (w 0x12403380150ef6 0x16e00d809d00b6 0x543b480630ef5 0x7240bb86ae80c7) (w 0xb54013823b0482 0x12400a87690dde 0x12602d806701a2 0x12602480150155)) (q (w 0xb5432884a7007d 0x1bbc0cd806d01de 0x1dcc38680bd0eee 0x1dec00a87690e52) (w 0x2e7201fc035002a 0x3bc0468495010a 0x2f43b686ef006e 0x543b487290e1a)))) (q (q (q (w 0x1ddc01f843f0092 0x4ec2de403f802a 0x184357808100da 0x1db43b887b30dde) (w 0x1dcc386877b017a 0xfc02480150ed2 0x178428b832e807f 0x18c01a803e80b7)) (q (w 0x18e0be8ad2807f 0xfa033c05b0d4d 0xa9a01fc0150156 0x1b61598249086a) (w 0x17aa040c17f02c9 0x140410381c70502 0x3bc16a8239004e 0x1ca43b9876d0dde))) (q (q (w 0x147402480150ed2 0x23601f8381007e 0x23402480150ec5 0x1bbc0ac86ce8093) (w 0x203c00a8769017a 0x1c3401b80490056 0xde00a80ab002a 0x185436e4035806a)) (q (w 0x1672024c6d30dae 0xfa046c4330c6a 0x26d204ec03701a2 0x9c12086af02ee) (w 0x2ac00c86ef05aa 0xfc01b80150ed2 0xcf200ac035013a 0xd63f387ed16b6))))))))) (q (q (q (q (q (q (q (q (w 0xaac00ac0150035 0xfe30f8014806f 0x176204ec44f0519 0x2a600a80cf0706) (w 0x27600a809d1415 0x2a0c04f857f11c9 0x5204ec015013a 0x2a441f440b5860a)) (q (w 0x19ac07582928197 0x110408383690efe 0x170c57f40cd8016 0x5453382cd0a56) (w 0x1f9c27980de81a3 0x1984015880f019a 0x177455a40cd8336 0x1ee00a807b0fc6))) (q (q (w 0x1c6c06ac1070e45 0x76408b807b019a 0xbc400a407b802a 0x33e067801481bb) (w 0x5206fc1250029 0x45c00a40e78246 0x3be090801481db 0x52079c11d0029)) (q (w 0x46400a40f9821e 0x40e162801481ff 0x52082c2c90029 0xb1c00a41098596) (w 0x43617a80148217 0x7b2087c2cd0029 0xb0400a4111806e 0x46643e8014822f)))) (q (q (q (w 0x5208eca2d0029 0x267400a4121945e 0x49653f80148247 0x52095ca830029) (w 0x179c00a412d8a56 0x4d601b8a028267 0x5209bc5990029 0x17b400a41399646)) (q (w 0x50e01b8a348277 0x520a3c03706a5 0xdc22d414d96fe 0x596323801482b3) (w 0x520b4cbe10029 0x88c00a416d8f06 0x5ce518801482e3 0x520bdc5ff0029))) (q (q (w 0x22d400a417f919e 0x62630080148307 0x520c8c5650029 0x164c00a4047808e) (w 0x68e2048014833b 0x520d2c5150029 0x299400a41ab8976 0x6d657a8014835b)) (q (w 0x520dcc3650029 0x7cc00a41bb9416 0x71e1818014838b 0x520e4c4110029) (w 0x163c00a418b8316 0x4c6098801483a7 0x520edc6190029 0x299c00a41df83de))))) (q (q (q (q (w 0x78e30d801483c3 0x520a0c0370281 0x7ec00a41e78c3a 0x7ae01b84a2802b) (w 0xde2000c0370001 0x6fc35740378892 0x202c2a441bf8ef6 0x21e06080870112)) (q (w 0xde0f08137006d 0x56a0f6c66b01d6 0x7be2fc80c90466 0xbdc47c88890295) (w 0x7ee308813c83e7 0x2a040f982f71919 0x151c2bc41f386ce 0x1b543bc876d0676))) (q (q (w 0x203c24a811b0cd6 0x2f5411b42078056 0x1ddc083877e8427 0x87619a8a86842b) (w 0x1ddc3b88c6f0ed9 0x88e46c81328443 0x32e09580cb0205 0x3032095c2090279)) (q (w 0x10cc08d8641194e 0x4b409942258016 0x19544d341338446 0x1642116c26f018e) (w 0x235c0994233982a 0x30cc41083be8267 0x2d72122c4a70473 0x9260e98a87138e)))) (q (q (q (w 0x6f41c7839f0b0d 0x198a125c7f9077a 0x84c3fc824b0952 0x76c29e421396ba) (w 0x2a1a0edc1530492 0x74c0aa80b508be 0x73c529814a8497 0x11641c6849a839f)) (q (w 0x1c6c06a871c84bf 0x1f2c08387c481ab 0x1c52135c7c70f86 0x1c6c38e871118de) (w 0x1dfc174813c84db 0x1db2138c0bd0dde 0x1de4377877f12be 0x1dea05ec771017a))) (q (q (w 0x1c7a10ac779042a 0x8540a780d581aa 0x1af408386ba84eb 0x80c0428c290d7e) (w 0x8cc06a811b00c2 0x8843bc4061842a 0x4a42dd8262820f 0xfe01f84490322)) (q (w 0x26e081809b12a9 0x602094c20104e1 0x14bc24d849f040a 0x3b42778189089e) (w 0x33c11a825706fe 0x46c04284a48403 0x81600580eb092a 0x46c30880c904e1)))))) (q (q (q (q (q (w 0x59c05e42218056 0x125408d866b094a 0x2c21986410b5a 0xfc410e842a8507) (w 0xdf4250428b8192 0x1f9a08ac157022a 0xcc19f41018202 0x1c42017c157005e)) (q (w 0x4c2019c71b05fa 0x5ec2778189013a 0x11a422a409d819e 0x75426c405780ae) (w 0x23dc20b856701ca 0xca423284570042 0xfe40fa81e3039e 0x1fb4422819881cb))) (q (q (w 0x39405380cd0dfe 0xfe40fa805703b2 0x21405088d7013a 0x7b416781be81cb) (w 0x10cc2d680e5020a 0x1d0a072c0850016 0x28404280e5120a 0x2741fc81f500ae)) (q (w 0x1f3c3f640a191ae 0xd64066807d0dfe 0x126c1d08363063a 0x15c1e9817d1046) (w 0x235c04e83f903ea 0xdc0ec81370526 0x60403d81b280fb 0xdc0ec821500fa)))) (q (q (q (w 0xfe40fa8057036e 0x1ee05088d7013a 0x28403d83990e19 0x2c3158c3c80f7) (w 0x97c23482150466 0x10cc31a843d010a 0x7640968aff07ce 0x1f646b809d01a2)) (q (w 0x21621684250015 0xcec0ac848f0fc1 0x10ac04180a716b6 0x80c08d800b0c5a) (w 0x31a4436843f00fa 0x85422e813f0cf2 0x3440ec84690466 0x2bfc1f3808504be))) (q (q (w 0x27409684330c6a 0x11a406a807b11ae 0xf9c0ec808504be 0x18d403d8aff01a2) (w 0x4b446b809d0866 0x2a40f983fe80f7 0xa44269836280fb 0x18d4042810b05e6)) (q (w 0x10cc1f383fd013e 0x1f405a8aff0c5a 0x1ee096807b08f2 0x1ec07581d904e9) (w 0x2a41fc81f500ae 0x88448281fa80fb 0x15c03e82350476 0x2c1fc802b03ea))))) (q (q (q (q (w 0x1ec07680eb0152 0x1e41ae83e480af 0x26c24d849d0af6 0x4c411a844f03ea) (w 0x33c2778ac90312 0x280413d899a80f3 0x2db4030407d834a 0x3ac0ec811700fa)) (q (w 0x235c03d805700f2 0x1ec02b820480c3 0x1d0c129860880fb 0xb3c06e807d15e2) (w 0x37c07381df0196 0x235c03d805700f2 0x1040a1406180c2 0x57c4b5829f048e))) (q (q (w 0x1c8c37388a10542 0x1c3438e80d50e3e 0x18410287170e36 0x15c03c813f0cbe) (w 0x10603d80ed11ae 0x15e1ff8beb1215 0x130411d84c9008d 0x285432888a102be)) (q (w 0x1c6c37687230dce 0x2c02b82070336 0x3b402081e70402 0x10646b807b01d6) (w 0x4c4285803f0169 0x235c06781890266 0x10b41968454807f 0xcd40d083390432)))) (q (q (q (w 0x18d40058a870ff2 0x74c020803f0866 0x354145821480af 0x74c219863504d6) (w 0x76401b40618016 0x10401f805700c2 0x42c2d283e8806f 0x59c47d86b680f3)) (q (w 0x301c02484df049a 0xb3c08682a3004e 0x2c14180c900f2 0x197c0ec810704da) (w 0x10cc31a85ad027e 0x77c01b8041007e 0x5140f7853280f3 0x20a401382830476))) (q (q (w 0x41413282cf0016 0x19e40158079021e 0xdc020803f027e 0x185408087e080f3) (w 0x7ba03dc26b0466 0x41413282cf0a6a 0x1ec0ec802b021e 0x18d444180bd0192)) (q (w 0xdc03c800b0866 0xcc020803f027e 0x10401f803700f2 0x2c141807e806f) (w 0x4fc441805700f3 0xdc0758041007e 0x1840ec860e80af 0xdc075805700f2))))))) (q (q (q (q (q (q (w 0x10401f813f1106 0x158c2b0804c806f 0x2fbc1bc403f83ea 0xbb40d0404d8242) (w 0x79c01f825d009a 0x784222404d806e 0x15e067817b046a 0x1860de864d0cb9)) (q (w 0x834484805316ed 0xe3a029c3d100c2 0xf4448483bd0746 0x2c10e843680c3) (w 0x1c5203cc42d03a6 0x10f403c84a5009e 0x104030842d0032 0x13e005803703a6))) (q (q (w 0x146c484841d0acd 0x62420c805715be 0xf4402780cf1592 0x13401b804111ae) (w 0x42c1478420809f 0x157c00282650806 0x2cdc2fb83110bc6 0x2f40f481e7008e)) (q (w 0xa0c0a2813f1106 0xdc026804f0266 0x15642b340478082 0x15e0fb853106f2) (w 0x42c14e85230069 0x99413981a708ba 0x8dc0238011030e 0x15c59b85f70bc6)))) (q (q (q (w 0xa0c05e8039028a 0x1844436888303ce 0x1343d8800b0056 0x13c099813f0cf2) (w 0xd601b81e90082 0x30f4203815f03d5 0x8ec12b84ab1852 0x1464563853704a2)) (q (w 0x220c0f380350936 0x19442198635027e 0x514046842d0336 0x2c09980330506) (w 0x13c0208037009a 0x4cc019828301d6 0x6c020804d009e 0x119409881148067))) (q (q (w 0x128424e894708ea 0x19da01ac15708f2 0x55c0e48035087a 0xde07b8032806b) (w 0x2dc1db831301d1 0xf0c02181130146 0x55c24e845d0942 0xd401b8133005e)) (q (w 0x152017c03311ae 0x7d4252808d01ea 0xbc01a842d087a 0xcc0f8815711ae) (w 0x235c098402f8036 0x2f141e88263023a 0x62c0ce8191077e 0x3bc11181db02ee))))) (q (q (q (q (w 0xbc0fc88d7016a 0xd5c148813a8067 0x251c1b183bf118a 0x92c0aa802102fe) (w 0x362010c02f02a2 0xbc0198021025a 0x2cc1518048806b 0x74219863502aa)) (q (w 0x6c01a80210016 0x1b4a010c02f0a86 0xcf436e40358546 0x2c411780bf0532) (w 0x14c13583f101c6 0xcd40ec81170426 0x183c00d8175003a 0x3ac0058249150e))) (q (q (w 0xbc07780f301f2 0x46200ec0210066 0xb6c40f845d01c6 0xde075843d02ea) (w 0x1e9c25383f1068d 0x9e201cc7a50f3e 0xdc436f8431085e 0x329c1f6869f0726)) (q (w 0xe43ce83f101c6 0x152c26b818704e6 0x45c0f183e90022 0x198431a80ff03b2) (w 0x10cc32080910336 0x5bc33d87b101d6 0xcc00e803701de 0x77c017800b0042)))) (q (q (q (w 0x1b2c11d82308023 0x374151813d170a 0xac30880cb059e 0x3fc07981df0022) (w 0x3ac21986410122 0xcc00e803701de 0x46017800b0042 0x38c653836f045d)) (q (w 0x190401a879d0073 0x38c3ce40358866 0x1814003812108ba 0xd40ef801111ea) (w 0x3ac0058091006e 0x190407f80f301f2 0x84077801d0866 0x4600d802f0066))) (q (q (w 0x440ab8183005d 0x2cc161849c803b 0x25c071882508ba 0x55c00580370c42) (w 0x8400d80f901d6 0x7421986350022 0x4c08d4011805e 0x194c18481268027)) (q (w 0xc2417f401d8486 0x412010c0110486 0xa8c010802f83b2 0x179402f8a45059e) (w 0x2010c0110336 0x1d421384bf1446 0x194c121844b0cda 0x1ba019c19b0bca)))))) (q (q (q (q (q (w 0x8440c983010186 0x66c2f286530066 0x16fc0328a45050a 0xbc225866d0486) (w 0x1dc40e6800b0382 0x1ddc3b68447036a 0x15a446b80710042 0x19e431286350b5a)) (q (w 0x66c2f280db027e 0xce0088a45059e 0x82401bcaa9028d 0x6c418482a10083) (w 0x136c019871b0e1a 0xa140cd85e501b6 0x19b412185bf148a 0xa22019c0110896))) (q (q (w 0x46c3b881d90116 0x404380fd020a 0x15a4010880b0ef2 0x179406d813f0cf2) (w 0x291414282cf0336 0xc22000c0330022 0x1c6c3868021805e 0x291412182cf0002)) (q (w 0x6008819b0bca 0xce1058aa90281 0x298c023c36b004d 0x32403780fd053e) (w 0x1f1c006800b0382 0x30140358447036a 0x18940cd85ad0bca 0x1c7c3ea874511ae)))) (q (q (q (w 0x40088a8f0ef6 0x1944078812e801b 0x4fc0cd86790bca 0x1f8c00680450fd2) (w 0x43a287d50ef6 0x64a000c0110ad2 0xb9c006c7c305f2 0xa643f3894b0236)) (q (w 0x29142268309003a 0x16fc035829f0542 0x36c225866d0486 0xbc00ec19b0bca) (w 0x12646b8a45059e 0x124026c24304e1 0x442024c44b0c16 0x168401d804f8baa))) (q (q (w 0xa8432982e705c6 0x1c3439181b1148a 0x12438387170e36 0x12626d819b0bca) (w 0x14e3f080770fcd 0x291406d82cf0042 0x1794225866d0486 0x1645fe40218336)) (q (w 0x181c4b5822b067a 0x1dfc40582150ef2 0x4fc32f80210eee 0x1c42010c44b0cda) (w 0xf0c1d883690772 0x86024802080ab 0x298c01382e7028d 0x13ac0e8843b0bb6))))) (q (q (q (q (w 0xf2c3e389e506d2 0x301403580651296 0x17c35f87f109b6 0x17943ea871f0e8a) (w 0x3c404940498336 0x12402bc0450fd2 0x66c2f28651053e 0x1f543bd87e3151e)) (q (w 0x235c00080210e8a 0x76408740018022 0x253c0be86fc8043 0x8202cc0110362) (w 0x1640ad865304ca 0x7c4064815d02c6 0x16a40cd85e50156 0x19a010c01102de))) (q (q (w 0x1b1c019855100e6 0x194c15182a10076 0x1c5c38d81b1053e 0x2ac26d80210e0e) (w 0x1794225866d0226 0x28a010c0110336 0xa84139806b02d6 0x16414f865302b6)) (q (w 0x90c0ae81630b7e 0x2ac0f880110192 0x66c2f2844b0cda 0x2852019c16f0b52) (w 0x181c4b583350646 0x1c8c45081b1067a 0x84019871b0e3a 0x112c32f866d0086)))) (q (q (q (w 0x2ac0f88011027e 0xf32000c0010226 0x71406986ed00e2 0x96c3d340438022) (w 0x1aa202cc6bd170e 0xa42788731066e 0x308c19e8511095e 0x1c402f823b00b2)) (q (w 0x4ba030c1b10612 0x129c61180f1095e 0x614038805f00b2 0x19442f2851d00c2) (w 0x1660b7867b0336 0x17c35d825b1861 0x164033cba100c3 0x98202cc56900a2))) (q (q (w 0x16602c801900e2 0x16438680510dd9 0x446b80110086 0x13ec01e84ce8087) (w 0xf62888461002e 0x16a40d8837b02b5 0x1342028c01102de 0x1be0d884c30396)) (q (w 0xefa039c0b10015 0x11a03bc011166a 0x1bc25682a1130a 0x147421d829d0cb2) (w 0x9cc2f2806500d6 0x66c328805104d2 0x1440c380110362 0x40e2801100ce)))))))) (q (q (q (q (q (q (w 0xb3c017404791ae 0x182c120813d089a 0xbe12d86a70896 0x2b4c58f8b350e65) (w 0x6c40e28af1005e 0x235c00080470e36 0x31c4039402f8022 0x1bc25385410d7a)) (q (w 0x61c139843b0cb2 0x194428e837b00a2 0x11e008805f0336 0xa04403816b0079) (w 0x8b408d815b0116 0x129c611833d069a 0x1e9c3d687a10e62 0x1ac0388065008e))) (q (q (w 0x66c328851d0362 0xf6008816f0b52 0x14dc10f821702e5 0x1aec5d083d504b2) (w 0x1c402f80610f4a 0x912023c011007a 0x440cd8651166a 0x2a030c71b0e3a)) (q (w 0x1860308067942a 0x11c38d88a111aa 0x44017819b0ca2 0x2ff2017c0010086) (w 0x73402f86af04b6 0x912023c70d038a 0x1de45fe895707aa 0x1c340cd8651008e)))) (q (q (q (w 0x44021802f0eee 0x16e2017c00111ae 0x1cc19a852d149a 0x10ec32c806f0a82) (w 0x56c0c3827300e2 0x66c0b786510b52 0x32428e80110362 0x401781f10156)) (q (w 0x5740b0820e8087 0xbc0008043008f 0x71437681c28087 0x1c42039c15711ae) (w 0x1cc38e85250736 0x7c405580430e36 0x4008802f02ae 0xbe0ec81e08003))) (q (q (w 0x10e02882650299 0x1d436e84c9038d 0x13c402187e30546 0x112c33680010272) (w 0x235c00e40438022 0x1f8c0d88048803b 0x10c0f081d9003a 0x44000827f11ae)) (q (w 0x10e02785a0803b 0x291415080410ca5 0x1c7c0d880418486 0x7438387170e36) (w 0x66c2f2800104fe 0xe9200ec4db0022 0x155c27885670992 0x13ac18040498272))))) (q (q (q (q (w 0xb9c0ec83690ca6 0x1243bf81e113ca 0x255c22383cb0ee2 0x90c522806517fa) (w 0x1ddc38680190ef6 0x9fc46b801d0ee6 0x1794225866d0002 0x31a00ec0110336)) (q (w 0x3742da404f869a 0x1c4063834280e7 0x12bc0f28185099a 0x66c3288c23069a) (w 0x10a03ac1b1067a 0x16fc104807500ca 0x291406d82a10ca6 0x1794225866d0486))) (q (q (w 0x15a021c1b10336 0x6c402187450faa 0x66c32885e504fe 0xb3c2da805280af) (w 0x1cf43f18243148a 0x14e225866d00ae 0x9cc0ad80890a91 0x1334329801702d6)) (q (w 0x1c7445081b11846 0x14c38b871b0e3e 0x66c32885e504fe 0x14e0b7867b0b52) (w 0xf0c1b483bb0679 0x854303896b0456 0xb3c5fe85b50efe 0x1dec4058779148a)))) (q (q (q (w 0x198400e80530eee 0x44225819b0cda 0x6c4226401d8002 0x524223800c80a7) (w 0x6a414c82e70f4a 0x9c03885ad035e 0x9fc0088433089a 0x1c6c3e6873d0002)) (q (w 0x9bc29c400d8fce 0x16a411480650876 0x34531898502de 0x1cf4000827f0022) (w 0x4017871b0f9a 0x342818138801b 0x4f2006c01d0002 0x1441328109059e))) (q (q (w 0x112c305805303b2 0xbac03b40578022 0x2ac446a4075974a 0x1dc028833504e6) (w 0x194035800104fe 0x66c328823d047e 0x4400e800d00ae 0x9bc13985de80a3)) (q (w 0x1e8453189850876 0x9fc02b80510e62 0x1c40b785a90002 0x146008800d00ca) (w 0x14a02bc0c10a71 0x1de008802f805e 0x1e619b83d517a1 0x9cc0ad80c50015)))))) (q (q (q (q (w 0x78403c871100d2 0x8ec12089850d4e 0x74000827f00ee 0x340b785a90362) (w 0x14438b87070022 0x2ff41148074801b 0x4a411d805f0d5e 0x66c328870d003a)) (q (w 0x146008800d0eee 0x2ff4034c9f908a5 0x140c597855b15c2 0x44006805101ba) (w 0x1ed2006c01d0002 0xb9c0c9843b1446 0xefc19a80270542 0x17c3d286bb07aa))) (q (q (w 0x18d413f801100e2 0x1f9c3e6873d0866 0x8a402b843a804f 0x413f802714c6) (w 0x440b785a9003a 0x9e38d87cd0e7a 0x14609083a904c1 0x17c3d286bb07aa)) (q (w 0x438d802700e2 0x442013c011003a 0x196c03784a70256 0x1ac0e882770bb6) (w 0x6140d8851d00ae 0x18419e403b8076 0x182c029803b0e3a 0x16a40cd86510896)))) (w 0x4401381b102de 0x30c01d001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,98966650962035),(3,98967590600839),(5,86),(6,1058432784186368032),(7,657604719695413264),(8,46),(9,17594266632199),(10,1139543212648317067),(11,63229100089351),(12,14563565622),(13,114),(14,1080950782323220512),(16,1080993113789644833),(19,5829864744863597518880),(20,20605366676720917908702815054700265506),(21,432),(22,7969898751339229552775),(23,6678414965654012952623),(24,139098892476449),(25,8633787858466696863775),(26,41875428490876227051553840682645250074),(27,50180507023902286943013824543859195938),(28,7018337715371194147915092969775130),(29,3992269003479113525705437722746850905925353503),(30,623994626214057637038692499487),(31,16980517081),(32,50180649015639300344243667702707929120),(33,4868063065241391220329595422375967),(34,1080992561147805795),(35,132497996521503),(36,13577943167715358154800),(37,12765664863547799822362),(38,11807051176406241632288),(39,259990984923097718137762799626),(40,9335137983170331713614),(41,463901001410535466),(42,7305622266465361649694),(43,11437499269896189763603),(44,76473450475210099873144863),(45,86871687438366),(46,276878198096094069708012885209620697684364234598924294),(48,76168156500466498449834016),(49,113260302147631),(51,113260301443102),(52,1085497266797142217),(54,139098959634577),(57,139104328958133),(60,8892389103251701981329),(64,1085454381883727902),(67,13651644520081872052243),(70,8043708220888427716630),(72,856725237389638826925274611738),(74,139104396075215),(75,85772108693537),(82,37783101309053563100700689),(85,442401),(86,4949452702198146668784348896100498),(87,139104395919520),(99,193140409412957761349448032266),(107,927820691297132586),(109,166042362306595),(112,13892837533),(113,517964540790104090),(119,14698143899),(121,10671579275),(123,13892829217),(124,10671595675),(125,9298140911678505844881),(127,10671579283),(129,12617924778),(135,11946770586),(139,12684976283),(140,87421577379930),(141,17594266632214),(143,129207314407563),(144,16980345013),(145,87421577379894),(146,1302685),(148,138542089371680),(154,20535730199),(165,14228750536),(167,30238717501466),(178,87421577379868),(179,16979796113),(180,1135006074090520730),(182,1080951332146298992),(183,420),(184,1053940179675463727),(185,12617941162),(188,416),(190,1286289),(191,120960977617055),(198,94018043199622),(199,98416089710726),(202,95117554827398),(203,99515601338502),(205,424),(208,16980353224),(209,129203287834763),(213,16980222125),(214,120410617757855),(218,139103993348269),(220,103364764582035),(221,11409768594),(226,132506923581613),(230,98967590600758),(240,12148097178),(248,704545),(254,7261870192064704909931283600498710),(255,1053936882281431087),(266,9298240005710761345066),(268,9335133493865228107976),(269,995415378242396298),(274,8043298370778590076954),(284,886441239347352598669689675874),(295,1823976541990764550),(298,131953274781743),(304,139104395919438),(307,8117540287063797440660),(312,1441290422847930400),(318,12081062034),(323,132505043984537),(377,132505916866772),(383,139095066214416),(405,1441214007192444960),(414,517972787932479526),(435,139104395919567),(453,16980476117),(458,1657386792527724592),(459,1711436585126035516),(469,139102113751193),(492,16980238496),(503,9335137998015014060238),(505,129206845038727),(519,13892845713),(524,15772360911),(533,1540278906820018198),(537,428),(541,1823983689890258962),(549,413),(554,120960776306895),(630,59485224696296469153607600217912557602),(649,927827290380050463),(673,10671571097),(681,112443752373284640605503538),(686,14630977626),(695,1062963870932803631),(702,120410684514451),(715,11806479219253095694365),(724,3449143),(726,3514655),(728,86871888756769),(739,8892384605701469175984),(754,3481903),(756,3547439),(762,132505983983792),(771,13577366650333239574575),(776,3547457),(784,981870490875019297),(785,12683968544),(786,3506223),(794,3514711),(795,13893214406),(800,3514715),(804,1053922586415644778),(807,3449191),(808,3481959),(815,3416427),(816,3481963),(821,10551929453568162258970),(826,684627416971264055),(827,86871888822305),(829,3449203),(857,927828394321231905),(886,1139543208419901470),(927,129207784521837),(974,119856968712247),(1020,1053962173465305226),(1029,128650578780214),(1034,114912857038895),(1039,87971601784967),(1049,1139543212648317130),(1055,9298240006267967348906),(1060,1134987379708313724),(1104,8633787858466026315806),(1122,114363102060679),(1126,1135011021960085660),(1130,13208332681418425950255),(1131,227),(1134,1139543212648317098),(1148,132505044328583),(1156,132505916866767),(1160,131951059410991),(1177,14497194144),(1192,10671571089),(1195,79168461463583),(1205,13356005721448725102666),(1215,16174932170),(1219,129207314809039),(1222,10671570977),(1223,16174932166),(1225,113813010128967),(1227,10671562887),(1266,9298240006267967471818),(1290,927828390495969310),(1314,62126433886240),(1350,8670987648019868237962),(1360,1058470171944542378),(1368,29922832695026112912244742),(1384,86871082917935),(1409,806231754809622662),(1450,981899631557959818),(1451,9298244509314483322985),(1483,716157013348991110),(1512,1067482318263410859),(1533,10201726992),(1534,113260301303855),(1535,711652309847171095),(1547,1135020365459718191),(1553,108203104088588605979025455),(1619,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521837 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x8f45588b570985 0x15c0358065047e 0x66c328827f033e 0x8ec0d8816f0b52) (w 0x8fc11e84ec80af 0x15c38387171142 0x1474000827f00c2 0x340cd8651003a)) (q (w 0x15e00880270362 0x14c0cf803b0dd9 0x66c328844b0c16 0x98201dc16f0b52) (w 0x1bb409080710bea 0xec11d819f0022 0x74000802700ae 0x8ac19e40278022))) (q (q (w 0xefc1b4833509c6 0x2ff44ab83d5077a 0x1c343bb819b0cc2 0x3401387791016) (w 0x1c6a006c011003a 0xbc023401d805e 0x2ac008801d0022 0x3200ec001001a)) (q (w 0x3200ec01d062a 0x1f8a010c01d0042 0x74010871b0066 0xbc055401d801a) (w 0x740088001001a 0x5ca000c00d062a 0x3ac0a7400d907e 0x329c005401d8002)))) (q (q (q (w 0x13bc55083690e2a 0x8646b800101d6 0x8ec12080790d4d 0x4401081d900a6) (w 0x7f421540218e36 0x9c0408bfe804f 0x2c388871b142a 0x16a4010871115a2)) (q (w 0x5bc31a86410ca2 0x4400e86250336 0xef41b482248043 0x1db435783d5130e) (w 0x84386807100be 0x8600080eb0022 0x90c15082e7006d 0x1c7c0d8829f0656))) (q (q (w 0x1c1c38b871b0e46 0x112c30584db003a 0x44010819b0bca 0x9c026877a804f) (w 0x44010844b0c16 0x1074034814a8043 0x160c227839d0436 0x5441981170b0e)) (q (w 0x5646b88dd0a06 0x10438f81c50dd9 0x136c0cd85e5053e 0x1c6c0d887170e0e) (w 0x8446b8011003a 0x93c2fd82a8803b 0x70400580c30176 0x29141428049039a))))) (q (q (q (q (w 0x19b40da80650486 0x235c225811b0026 0x64386872901d6 0x8400a877b0022) (w 0x31a009c01d0002 0x56611833d0996 0x11446a804f0985 0x6c40cd86510e8a)) (q (w 0x308c027833c803b 0x1ed2010c7a70e62 0x3ac21985ad0cd6 0x4009803d004f) (w 0x7414f8042805f 0x46c0328027005e 0x4c00080eb00e2 0x263c03340278022))) (q (q (w 0x6c438e833d066a 0x154303402f8e36 0xcd4017871f12d6 0x228439181b1067a) (w 0x19b4013871b0e3a 0x4c0cd86610896 0xa419e40278022 0xf5402880588053)) (q (w 0xf54354402f8d7a 0xcd41a683bf018e 0x19440178c23067a 0x82017c1b10336) (w 0x6c400a40218362 0x1f4414f8040802b 0xbc00e80db002a 0x19417f81b10042)))) (q (q (q (w 0x46c02f80710172 0x193c01585e901d6 0x17200ac01102de 0x308c33d80170396) (w 0xa40ee816f0c9e 0x228400bc1b1053e 0x1c6c38387170e3a 0x40138569002a)) (q (w 0x154a00ac0130022 0x19ec5228135050a 0xd9c3bd401d82de 0x1db400c880b003a) (w 0x10ec34185f100e2 0x5bc33d811b010e 0x4c008800101d6 0x15a400a870d0e52))) (q (q (w 0xda44c984c68003 0x25ac1158227072a 0x19b43bd821509e6 0x197c0b7864f0896) (w 0x1de43bb880b02f2 0xf5411c401d8efe 0x1abc3b68001003a 0x1c343bb805f00e2)) (q (w 0x5bc32780151016 0x42000c0110026 0x5f4289401380e2 0x3dc00080130d66) (w 0x16c2d840138002 0x400880630cee 0x600080f70026 0x48a009c18d0375)))))) (q (q (q (q (q (w 0x5607f80f30cea 0x6ec13e819f03fd 0x2c0c0b8401d82e2 0x165c36240218022) (w 0x9e15186e50dc2 0x4e00081a30025 0x188a014c6230371 0x129c00b402f8482)) (q (w 0x1b6436f86dd0d92 0xce4a88000802f 0x125c272856f0051 0xcc5818151021e) (w 0x4c2be81ad02fe 0xde000811f0022 0x235c06b83ef1221 0x99c179403b8022))) (q (q (w 0x86c39f8396807b 0x10b4488803d08ba 0x1a3c46b808d01ae 0x23c04c80b30896) (w 0xec0b48011182e 0x6e408782cf03b2 0x2c0198b0302aa 0xdc00080130346)) (q (w 0x2332019c001024a 0x5cc274800d0a0e 0xa201bc1e1021e 0x254400880951222) (w 0x2f442b7403b8002 0xdc0148011102a 0x44a8803b11ae 0x409280330026)))) (q (q (q (w 0x244401382708027 0xce5cb80008053 0x401980090041 0x9045fd40098026) (w 0x2544008801381ae 0x2400281bb03b2 0xe2c01440218002 0xf44272802b0c22)) (q (w 0xfcc01188c50782 0x6ec010815501c2 0x244a880050022 0xc008801d0002) (w 0x2001c009000a 0x44c680030a86 0x65c17d81028007 0x3cc0c78195031a))) (q (q (w 0x400180ff01f2 0xf8c5aa89e4800b 0x23421684a11266 0x235c0a9800b0166) (w 0xc07780f300da 0x40a004c00102ee 0x63c0c6800f005e 0xc07f80f30022)) (q (w 0x764009401d8002 0x3cc00888d7151a 0x24000800301de 0x9c048800a8013) (w 0x189401586410c22 0x4e07580ef01f2 0x12c37984630f59 0x860f886210072))))) (q (q (q (q (w 0x128400580350031 0x1904010801307c6 0x3bc0bb80eb0c4a 0x440bb806d01f2) (w 0x4e00480010006 0x2c04882a3002d 0x2431286410ad2 0xc075800101de)) (q (w 0xd400540178022 0x5c5fd82410252 0x4400480ef01d6 0xc07c8013012e) (w 0x265c00240098002 0x7401683e4800b 0xc405789330942 0x240ba8167087a))) (q (q (w 0x400480050002 0x155409080ac800b 0x100c00a83f308ee 0x3bc07f80f90832) (w 0x2600080050006 0x75a009c177081d 0x1c00f80250ac6 0xcb40d5863708aa)) (q (w 0x9543fc81a10432 0x5dc00a80f300e6 0x3bc004800507b2 0x1e00880010006) (w 0x141d7803f04c1 0x25c0144007800e 0x4401580130c22 0x14000800301f2)))) (q (q (q (w 0x38c2ae4009800e 0x1064005890908ba 0x400180ef01d6 0x1e72009c0050012) (w 0x8ec3208129194e 0x171c1b4800b0c4a 0x4400a88f912fe 0x1c07d809701d6)) (q (w 0x400180f901de 0x1e00980050012 0x1922004c8d70019 0x2400783c3014a) (w 0xa1c07d84a102da 0x63407c80ef087a 0x3fc4248463032e 0x4640b280f30756))) (q (w 0x140038175103e 0xd80030002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h95 h96 h97 h112 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521837 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3593⟩,⟨(R Z404 u71 71),(R u28 (R u18 Z1290 18) 28),Z2374,Z3847⟩,⟨Z633,(R u63 (R u32 Z1562 32) 63),Z2779,Z3957⟩,⟨(R Z824 u96 96),Z1887,(R (R Z3224 u125 125) u128 128),Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1126,Z2166,Z3670⟩,⟨Z455,(R u32 (R u28 Z1399 28) 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3886⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),Z2875,(R Z3978 u121 121)⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3323,Z4106⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1190 32),Z2285,Z3739⟩,⟨Z524,Z1481,(R (R Z2615 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨Z723,Z1766,Z2932,Z4007⟩,⟨Z970,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3463,Z4126⟩⟩,⟨⟨(R u7 Z309 7),(R Z1233 u96 96),Z2337,Z3806⟩,⟨Z613,Z1510,(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u32 Z783 32),(R u98 Z1839 98),(R u124 (R u123 Z3100 123) 124),Z4029⟩,⟨Z1037,Z2056,Z3538,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),(R u34 Z2122 34),Z3613⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u63 Z2396 63),Z3861⟩,⟨Z643,(R u63 Z1571 63),Z2787,Z3962⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R Z3229 u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨(R Z165 u2 2),(R u7 Z1135 7),(R Z2195 u59 59),Z3686⟩,⟨Z497,(R (R u28 Z1418 28) u60 60),Z2511,Z3898⟩,⟨Z666,(R u98 Z1736 98),(R Z2884 u55 55),(R Z3983 u91 91)⟩,⟨Z922,(R u98 Z1948 98),Z3333,Z4110⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1199 32),(R Z2300 u61 61),Z3765⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),Z2647,Z3920⟩,⟨Z747,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R Z2938 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨(R u18 Z983 18),Z2040,Z3488,(R Z4130 u121 121)⟩⟩,⟨⟨(R u7 Z316 7),Z1239,(R u112 Z2358 112),Z3817⟩,⟨(R Z617 u92 92),(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u32 Z791 32),Z1852,Z3177,(R Z4034 u91 91)⟩,⟨Z1044,Z2065,Z3543,Z4158⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),(R u98 Z2145 98),Z3619⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R u63 Z2402 63),Z3874⟩,⟨Z648,(R u32 (R u28 Z1619 28) 32),Z2795,Z3969⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4064⟩⟩,⟨⟨Z187,(R (R Z1176 u71 71) u95 95),Z2232,Z3719⟩,⟨(R Z510 u66 66),Z1455,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨Z694,(R u98 Z1742 98),Z2904,Z3993⟩,⟨Z935,Z1959,Z3341,(R Z4116 u107 107)⟩⟩,⟨⟨Z261,Z1212,Z2320,Z3789⟩,⟨(R (R Z561 u91 91) u107 107),(R u32 Z1501 32),(R Z2673 u60 60),Z3924⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1813 34),(R Z2989 u60 60),(R Z4017 u91 91)⟩,⟨(R u82 Z1008 82),(R u112 Z2045 112),Z3495,Z4143⟩⟩,⟨⟨(R u7 Z320 7),Z1248,Z2363,Z3829⟩,⟨Z622,Z1533,Z2753,Z3945⟩,⟨(R u112 Z807 112),Z1867,(R Z3198 u61 61),(R Z4040 u91 91)⟩,⟨Z1053,Z2076,Z3560,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1113 82),(R u98 Z2154 98),Z3639⟩,⟨(R u65 Z447 65),(R u28 Z1349 28),(R u112 Z2479 112),Z3882⟩,⟨Z656,(R u32 (R u28 Z1625 28) 32),Z2804,Z3974⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3317,(R Z4097 u121 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u124 (R u112 Z2266 112) 124),Z3725⟩,⟨Z518,(R Z1470 u61 61),(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z701,Z1752,(R (R Z2910 u119 119) u128 128),Z3997⟩,⟨Z940,(R (R Z2006 u71 71) u111 111),Z3451,(R Z4120 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),Z1224,(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨(R u28 Z568 28),Z1506,(R Z2696 u115 115),Z3932⟩,⟨Z778,(R u98 Z1829 98),(R u124 Z3007 124),Z4024⟩,⟨Z1023,(R u112 Z2052 112),Z3517,(R Z4147 u121 121)⟩⟩,⟨⟨Z399,Z1267,(R u112 Z2368 112),Z3835⟩,⟨Z628,(R Z1547 u96 96),Z2761,Z3953⟩,⟨Z814,Z1880,Z3220,(R Z4045 u91 91)⟩,⟨Z1065,Z2086,Z3579,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1075,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3594⟩,⟨Z406,(R u18 Z1297 18),Z2375,Z3848⟩,⟨Z634,(R u63 (R u32 Z1563 32) 63),Z2781,(R Z3958 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R (R Z3225 u125 125) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2185,Z3682⟩,⟨Z460,(R u32 (R u28 Z1400 28) 32),(R (R u112 Z2487 112) u128 128),Z3895⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),(R Z2880 u55 55),Z3980⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3325,Z4107⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1191 32),Z2294,Z3741⟩,⟨Z525,(R Z1494 u95 95),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨Z724,Z1768,(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨(R u28 (R u18 Z972 18) 28),Z2011,Z3464,(R Z4127 u115 115)⟩⟩,⟨⟨(R u7 Z310 7),(R Z1234 u96 96),Z2339,Z3808⟩,⟨(R Z614 u92 92),(R u32 Z1513 32),(R (R Z2726 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨(R u32 Z785 32),(R u98 Z1840 98),(R u124 (R u123 Z3105 123) 124),Z4030⟩,⟨Z1038,(R u112 Z2057 112),Z3539,(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1083 18),(R u34 Z2125 34),Z3614⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),(R u63 Z2398 63),Z3866⟩,⟨Z645,(R u63 Z1572 63),Z2788,Z3963⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),(R u63 Z3235 63),Z4060⟩⟩,⟨⟨Z172,(R u7 Z1141 7),(R Z2196 u59 59),Z3703⟩,⟨Z498,Z1447,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3899⟩,⟨Z669,(R u98 Z1737 98),Z2897,(R Z3984 u91 91)⟩,⟨Z924,(R u98 Z1949 98),Z3335,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1200 32),(R Z2302 u61 61),Z3784⟩,⟨Z532,(R Z1498 u125 125),Z2653,Z3921⟩,⟨Z751,Z1799,Z2965,(R Z4012 u121 121)⟩,⟨(R u28 (R u18 Z985 18) 28),Z2041,Z3489,Z4132⟩⟩,⟨⟨(R u7 Z317 7),Z1242,(R u112 Z2359 112),Z3823⟩,⟨Z618,Z1519,(R Z2749 u119 119),Z3942⟩,⟨(R u32 Z794 32),Z1854,Z3194,(R Z4036 u91 91)⟩,⟨Z1046,Z2067,Z3546,(R Z4159 u121 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1103 82),(R u98 Z2148 98),Z3620⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R u112 Z2472 112),Z3875⟩,⟨Z651,(R u32 Z1620 32),Z2799,(R Z3970 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u63 Z3266 63),(R Z4081 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),(R (R Z2249 u48 48) u60 60),Z3721⟩,⟨Z512,Z1464,(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z695,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3994⟩,⟨Z936,(R u7 Z1971 7),Z3357,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z294 u66 66),Z1214,(R (R Z2323 u111 111) u125 125),Z3791⟩,⟨(R (R Z562 u91 91) u107 107),(R u32 Z1502 32),(R u124 Z2690 124),Z3928⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1826 98),(R Z2991 u60 60),Z4020⟩,⟨(R u82 Z1009 82),(R u112 Z2046 112),Z3496,Z4144⟩⟩,⟨⟨(R u7 Z362 7),Z1251,Z2364,Z3830⟩,⟨Z624,Z1535,Z2755,Z3949⟩,⟨Z808,Z1868,(R Z3199 u61 61),(R Z4042 u91 91)⟩,⟨Z1058,Z2077,Z3575,(R Z4166 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1114 82),(R u98 Z2157 98),Z3641⟩,⟨(R u65 Z449 65),Z1355,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3883⟩,⟨Z657,(R u32 Z1630 32),Z2805,(R Z3975 u115 115)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3318,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1182,(R u112 Z2267 112),Z3733⟩,⟨Z519,(R Z1471 u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3912 u115 115)⟩,⟨Z713,Z1763,(R Z2911 u128 128),Z3998⟩,⟨Z949,(R (R Z2007 u71 71) u119 119),Z3456,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u7 Z306 7),Z1227,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z598,Z1507,Z2700,Z3933⟩,⟨Z779,(R u98 Z1836 98),Z3010,Z4026⟩,⟨Z1025,Z2053,Z3521,(R Z4148 u121 121)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1283 u91 91) u121 121),(R u112 Z2369 112),Z3837⟩,⟨Z630,(R Z1552 u96 96),Z2762,Z3954⟩,⟨(R u112 Z816 112),Z1881,Z3221,(R Z4046 u91 91)⟩,⟨Z1069,Z2089,Z3586,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,Z2117,Z3595⟩,⟨(R u1 Z417 1),(R u28 (R u18 Z1299 18) 28),Z2380,Z3849⟩,⟨Z637,(R u63 Z1566 63),Z2782,Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,(R (R Z3226 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z130 65),Z1130,(R Z2191 u59 59),Z3683⟩,⟨Z471,(R u32 (R u28 Z1406 28) 32),Z2488,Z3896⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R Z2881 u55 55),Z3981⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3327,(R Z4108 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1196 32),(R Z2297 u61 61),Z3756⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u7 Z735 7),Z1779,(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨(R u18 Z974 18),Z2021,Z3465,Z4128⟩⟩,⟨⟨(R u7 Z314 7),Z1235,(R u112 Z2356 112),Z3810⟩,⟨(R Z615 u92 92),(R u32 Z1514 32),Z2736,Z3939⟩,⟨Z788,(R u98 Z1841 98),(R u124 Z3111 124),(R Z4031 u121 121)⟩,⟨Z1039,Z2060,Z3540,(R (R Z4155 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1088 18),(R u34 Z2131 34),Z3615⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R u63 Z2399 63),Z3868⟩,⟨Z646,(R u32 (R u28 Z1617 28) 32),Z2793,(R Z3964 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),(R u63 Z3236 63),Z4061⟩⟩,⟨⟨Z176,(R Z1151 u55 55),Z2223,Z3706⟩,⟨(R Z506 u66 66),Z1452,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z679,(R u98 Z1739 98),Z2898,Z3985⟩,⟨Z926,Z1955,Z3337,Z4113⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1202 32),Z2307,Z3786⟩,⟨Z539,(R (R Z1499 u95 95) u125 125),Z2654,Z3922⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1802 34),Z2971,Z4015⟩,⟨(R u82 Z997 82),(R u112 Z2042 112),Z3491,(R Z4141 u115 115)⟩⟩,⟨⟨(R u7 Z318 7),Z1245,Z2361,Z3826⟩,⟨Z619,Z1520,(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨Z804,Z1855,Z3195,(R Z4038 u91 91)⟩,⟨Z1048,Z2070,Z3550,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1107 82),(R u98 Z2151 98),Z3632⟩,⟨(R u65 Z443 65),(R u28 Z1343 28),(R u112 Z2474 112),Z3880⟩,⟨Z653,(R u32 (R u28 Z1623 28) 32),Z2800,Z3971⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),(R u63 (R u32 Z3268 32) 63),(R Z4091 u115 115)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u124 (R u112 Z2261 112) 124),Z3722⟩,⟨Z513,Z1468,(R u98 (R u82 Z2577 82) 98),(R Z3907 u107 107)⟩,⟨Z699,Z1746,(R (R Z2907 u119 119) u128 128),(R Z3995 u107 107)⟩,⟨Z937,(R Z1979 u55 55),Z3392,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨(R Z295 u66 66),Z1215,(R Z2324 u111 111),Z3793⟩,⟨(R (R Z563 u91 91) u107 107),(R u32 Z1503 32),(R u124 Z2691 124),(R Z3929 u107 107)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1827 98),(R u124 Z3003 124),Z4022⟩,⟨(R u82 Z1012 82),Z2047,Z3498,Z4145⟩⟩,⟨⟨Z379,Z1254,Z2365,Z3832⟩,⟨Z626,Z1536,Z2756,(R Z3950 u107 107)⟩,⟨(R u112 Z810 112),Z1872,(R Z3200 u61 61),(R Z4043 u91 91)⟩,⟨Z1063,Z2080,Z3577,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1115 82),(R u98 Z2160 98),Z3644⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3884⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z2859,Z3976⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3319,(R Z4103 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1184 32),(R u124 (R u112 Z2268 112) 124),Z3735⟩,⟨Z521,(R Z1473 u61 61),Z2598,Z3913⟩,⟨Z720,Z1764,Z2921,(R Z4005 u115 115)⟩,⟨(R (R Z965 u91 91) u115 115),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3458,(R Z4123 u107 107)⟩⟩,⟨⟨(R u7 Z307 7),(R Z1229 u96 96),Z2329,Z3801⟩,⟨Z600,Z1508,(R (R Z2721 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),(R Z3016 u121 121),Z4027⟩,⟨Z1027,(R u112 Z2054 112),Z3524,Z4151⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1285 u91 91) u121 121),(R u112 Z2370 112),Z3840⟩,⟨Z631,(R u63 (R u32 Z1557 32) 63),Z2767,(R Z3955 u115 115)⟩,⟨(R u112 Z818 112),Z1882,Z3222,(R (R Z4047 u91 91) u121 121)⟩,⟨Z1070,Z2097,Z3589,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1077 18),(R u34 Z2119 34),Z3596⟩,⟨(R u1 Z420 1),(R u28 (R u18 Z1303 18) 28),(R u63 Z2394 63),Z3854⟩,⟨Z638,(R u63 Z1569 63),Z2783,Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R Z139 u71 71),(R u7 Z1132 7),(R Z2193 u59 59),Z3684⟩,⟨Z486,(R u32 (R u28 Z1411 28) 32),Z2499,Z3897⟩,⟨Z665,(R u98 Z1735 98),(R Z2883 u55 55),Z3982⟩,⟨Z917,(R u98 Z1944 98),Z3328,Z4109⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1197 32),(R Z2299 u61 61),Z3763⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R u7 Z739 7),(R (R (R Z1793 u97 97) u107 107) u115 115),(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨(R u28 (R u18 Z981 18) 28),(R u112 Z2039 112),Z3467,Z4129⟩⟩,⟨⟨(R u7 Z315 7),Z1236,(R u112 Z2357 112),Z3813⟩,⟨(R Z616 u92 92),(R u32 Z1515 32),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R u32 Z789 32),Z1850,(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4033⟩,⟨Z1043,Z2064,Z3542,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1089 18),(R u34 Z2134 34),Z3617⟩,⟨(R u65 Z434 65),(R u82 Z1331 82),(R u63 Z2401 63),Z3873⟩,⟨Z647,(R u32 (R u28 Z1618 28) 32),Z2794,Z3965⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),(R u63 Z3246 63),(R Z4062 u121 121)⟩⟩,⟨⟨Z185,Z1156,Z2227,Z3718⟩,⟨(R Z509 u66 66),Z1453,(R u34 (R u18 Z2557 18) 34),(R Z3901 u91 91)⟩,⟨Z692,(R u98 Z1740 98),Z2901,Z3986⟩,⟨Z934,Z1958,Z3339,(R Z4114 u107 107)⟩⟩,⟨⟨Z249,Z1205,Z2311,Z3787⟩,⟨Z543,Z1500,(R Z2671 u60 60),(R Z3923 u91 91)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1811 34),Z2972,Z4016⟩,⟨(R u82 Z1000 82),Z2043,Z3493,(R Z4142 u115 115)⟩⟩,⟨⟨(R u7 Z319 7),Z1247,Z2362,Z3827⟩,⟨Z621,Z1532,(R (R Z2752 u119 119) u125 125),(R Z3944 u91 91)⟩,⟨Z805,Z1866,Z3196,(R (R Z4039 u91 91) u107 107)⟩,⟨Z1051,Z2074,Z3559,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1109 82),(R u98 Z2152 98),Z3635⟩,⟨(R u65 Z446 65),(R u28 Z1344 28),(R u112 Z2476 112),Z3881⟩,⟨Z654,(R u32 (R u28 Z1624 28) 32),Z2802,Z3973⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),(R u63 (R u32 Z3273 32) 63),Z4095⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u112 Z2262 112),Z3724⟩,⟨Z516,(R Z1469 u61 61),(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z700,Z1751,(R (R Z2909 u119 119) u128 128),(R Z3996 u107 107)⟩,⟨Z938,(R (R Z2005 u111 111) u119 119),Z3445,(R Z4119 u107 107)⟩⟩,⟨⟨(R Z298 u66 66),Z1218,(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨(R (R Z564 u91 91) u107 107),(R u32 Z1504 32),(R u124 Z2693 124),Z3930⟩,⟨Z777,(R u98 Z1828 98),(R u124 Z3004 124),(R Z4023 u107 107)⟩,⟨(R Z1021 u92 92),(R u112 Z2051 112),Z3505,Z4146⟩⟩,⟨⟨Z393,Z1256,(R u112 Z2367 112),Z3833⟩,⟨Z627,Z1546,Z2757,Z3951⟩,⟨(R u112 Z812 112),Z1874,(R Z3201 u61 61),(R (R Z4044 u91 91) u115 115)⟩,⟨Z1064,Z2083,Z3578,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1120 82),(R u98 Z2161 98),Z3665⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1395 28) 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3885⟩,⟨Z659,(R u34 (R u1 Z1666 1) 34),Z2872,Z3977⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3321,Z4104⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1187 32),Z2276,Z3738⟩,⟨Z522,Z1478,Z2604,Z3914⟩,⟨Z721,Z1765,Z2922,(R Z4006 u115 115)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3462,Z4125⟩⟩,⟨⟨(R u7 Z308 7),(R Z1232 u96 96),Z2335,Z3803⟩,⟨(R Z612 u92 92),Z1509,(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨Z782,(R u98 Z1838 98),(R u124 (R u123 Z3099 123) 124),(R Z4028 u115 115)⟩,⟨Z1032,(R u112 Z2055 112),Z3525,Z4152⟩⟩,⟨⟨(R Z403 u71 71),Z1288,(R u112 Z2371 112),Z3842⟩,⟨Z632,(R u63 (R u32 Z1560 32) 63),Z2768,Z3956⟩,⟨(R u112 Z821 112),Z1886,Z3223,(R Z4049 u91 91)⟩,⟨Z1072,(R (R Z2112 u97 97) u107 107),Z3591,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
