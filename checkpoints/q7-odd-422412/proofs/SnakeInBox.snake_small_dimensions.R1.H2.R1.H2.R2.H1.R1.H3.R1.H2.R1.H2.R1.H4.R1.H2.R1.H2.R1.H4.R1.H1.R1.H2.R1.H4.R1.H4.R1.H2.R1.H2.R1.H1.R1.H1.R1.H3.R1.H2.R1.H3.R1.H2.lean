import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126456051843126) (lf 155659) (lf 155659)) (lf 3288670247) (lf 114363102478534) (lf 3162371)) (node (lf 5435957261) (lf 62125695688721) (lf 52232641470487) (lf 3440961)) (node (lf 6715326495144419672198) (lf 828762948696850582) (lf 1612345298024710182) (lf 3539315)) (node (lf 10805829787) (lf 56630687883271) (lf 1974385) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 132505178595529) (lf 3457297)) (node (lf 12013707411) (lf 32439284441139) (lf 48934106505241) (lf 3408207)) (node (lf 828750302635278484) (lf 136901614297257) (lf 66528037642281) (lf 3383707)) (node (lf 10805829785) (lf 5973286983) (lf 64329148555315) (lf 119857371365406))) (node (node (node (lf 5033385995) (lf 14362124374) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 50033618214931) (lf 3211559)) (node (lf 954848893111279762) (lf 6863008549520194945170) (lf 1794205) (lf 3391835)) (node (lf 50031738740763) (lf 846779546229620890) (lf 1117024664621220008) (lf 117657408552976)) (node (lf 434217) (lf 99740291233316286277107722) (lf 2007157) (lf 14362001443))) (node (node (node (lf 3154255883) (lf 16643981413) (lf 3154255883) (lf 3154255883)) (lf 1433647) (lf 1089990970819895442) (lf 3359031)) (node (lf 47832446984199) (lf 31339772796967) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 8043618171440365453450) (lf 581699) (lf 129207784521898) (lf 113259898847256)) (node (lf 56628540137479) (lf 7315529805) (lf 66528305946681) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 13893189830) (lf 3285391)) (node (lf 936836693155217544) (lf 7583703081) (lf 12617969311018801217558) (lf 3178821)) (node (lf 1253401) (lf 3825655849) (lf 127558852821158) (lf 3424633)) (node (lf 1318945) (lf 113812943986823) (lf 1657386792527921232) (lf 128653330300956))) (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 132505178595473) (lf 3391773)) (node (lf 14161207443) (lf 63225878470707) (lf 1794139) (lf 3162451)) (node (lf 1269787) (lf 833265998702641304) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 10805813393) (lf 14027399367) (lf 1666395641519816754) (lf 131951999451166))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 102158438020455122562727954) (lf 3244331)) (node (lf 47830433718291) (lf 8929061901273685835922) (lf 1679517) (lf 3318163)) (node (lf 87421711769739) (lf 1532087) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 1417385) (lf 129207314784459) (lf 8121131093) (lf 15435874339))) (node (node (node (lf 3154370577) (lf 136354877866086) (lf 3154370577) (lf 3154370577)) (lf 3154468903) (lf 12544308436063486623764) (lf 3506487)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 128658297348258) (lf 3457387)) (node (lf 10805813403) (lf 630857) (lf 7315742797) (lf 126454038577176)) (node (lf 127005338443943) (lf 15906480331) (lf 1693419988130136120) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 119859250413626) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 62127843434513) (lf 3416479)) (node (lf 1204243) (lf 132503030849705) (lf 14430126278) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 1908841) (lf 3219847)) (node (lf 2214846489) (lf 127008023109831) (lf 132507057856721) (lf 10603487262))) (node (node (node (lf 110511187435657) (lf 119860592590926) (lf 110511187435657) (lf 110511187435657)) (lf 90067113590792198824411146) (lf 16174948553) (lf 3490079)) (node (lf 7748434236364146507923) (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3359063)) (node (lf 50029725442067) (lf 32439015923739) (lf 136904835915977) (lf 86871082516496)) (node (lf 352291) (lf 14027399305) (lf 134706483716275) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 128657491050586) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 133605361361107) (lf 3408175)) (node (lf 47830433718279) (lf 7852204085) (lf 6376087583) (lf 3309923)) (node (lf 120407060603019) (lf 1499295) (lf 130307900334283) (lf 85772107743256)) (node (lf 1368103) (lf 129206509461643) (lf 134706483601589) (lf 16107044899))) (node (node (node (lf 5301854219) (lf 133057014022256) (lf 5301854219) (lf 5301854219)) (lf 11879702695) (lf 2007253) (lf 3391803)) (node (lf 100615582834823) (lf 101717107957927) (lf 860261) (lf 3408241)) (node (lf 18144022454295) (lf 1745101) (lf 62129722466349) (lf 136349643374616)) (node (lf 127005875364007) (lf 15906480269) (lf 16712106168) (lf 133052584837166)))) (node (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 15637815465) (lf 14027448525) (lf 3547567)) (node (lf 3422773267) (lf 797232803100295312) (lf 118211594469526) (lf 3260747)) (node (lf 101715094462601) (lf 8120639513) (lf 66527500755017) (lf 3441021)) (node (lf 2214830097) (lf 963883583378350214) (lf 132506722107568) (lf 102265185058846))) (node (node (node (lf 221195) (lf 131955220676686) (lf 221195) (lf 221195)) (lf 129204361732267) (lf 8855378520966094717072) (lf 3227941)) (node (lf 46731190542357) (lf 133602810945683) (lf 14698504347) (lf 3490135)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 132506789159081) (lf 100065222246416)) (node (lf 1400995) (lf 50033081294923) (lf 134156727894194) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 15435874405) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 133605092909203) (lf 3211569)) (node (lf 47832446984211) (lf 12416622741) (lf 1712289) (lf 3457383)) (node (lf 120407194820747) (lf 21475295280) (lf 129758144512170) (lf 95667712540696)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 136355885252788) (lf 16643981347))) (node (node (lf 5301985287) (lf 3288719405) (lf 52232775721043) (lf 3522875)) (node (lf 118209782145171) (lf 101717107859607) (lf 57731273482279) (lf 3359091)) (node (lf 2080595991) (lf 56630151028807) (lf 130307900154029) (lf 100066027552796)) (node (lf 8486322024707362447522) (lf 6375989319) (lf 25502318700) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655075131446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 114363102478534) (lf 3187075)) (node (lf 5436088337) (lf 3288702993) (lf 47834326425623) (lf 3473729)) (node (lf 7895918115861830975622) (lf 1515577) (lf 128108608643271) (lf 3252619)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 62129722695761) (lf 119857237147676))) (node (node (node (lf 13355901063) (lf 14630469699) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 114912858284177) (lf 3211543)) (node (lf 14161191059) (lf 63225610018867) (lf 66526426882073) (lf 3457359)) (node (lf 828746454143238280) (lf 136901614297241) (lf 62129453998121) (lf 3408255)) (node (lf 10805829777) (lf 7047028807) (lf 64329148424243) (lf 10604027934))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 63227757748243) (lf 3309863)) (node (lf 954862087519248530) (lf 8929061901273753084066) (lf 14698586269) (lf 3440987)) (node (lf 50031738707987) (lf 103916399599773) (lf 1925227) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 8121131123) (lf 14362632278))) (node (node (node (lf 2080514055) (lf 128658296356966) (lf 2080514055) (lf 2080514055)) (lf 26941189349415) (lf 1744981) (lf 3408183)) (node (lf 84023517546404981246148614) (lf 31339772796951) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 1279039888305635348) (lf 614467) (lf 1941613) (lf 117657945423896)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 66527500640313) (lf 113261375242286)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 7046766601) (lf 1712209) (lf 3293443)) (node (lf 936845489248239752) (lf 7583703057) (lf 12617996333166656798742) (lf 3195205)) (node (lf 48932092846103) (lf 3825655833) (lf 1044962122311188646) (lf 3449251)) (node (lf 18144022470681) (lf 127008023060679) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 16241279043) (lf 22541666230281) (lf 22541666230281)) (lf 32438747488267) (lf 16174948557) (lf 3359007)) (node (lf 12013756563) (lf 63225610002451) (lf 1558297154224275530) (lf 3277139)) (node (lf 32437673631771) (lf 1116994424628740248) (lf 136905372803303) (lf 3539327)) (node (lf 10805780625) (lf 15638012103) (lf 1666395641519685682) (lf 133051511095326))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 120410953392339) (lf 3309867)) (node (lf 17044108140551) (lf 1482805) (lf 119860996178076) (lf 3514795)) (node (lf 102814874558611) (lf 1532079) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 1482921) (lf 129206375243915) (lf 8121131061) (lf 15436374118))) (node (node (node (lf 5301854225) (lf 131957099724906) (lf 5301854225) (lf 5301854225)) (lf 1360113478899417126) (lf 1745107) (lf 3522871)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 133056343859362) (lf 3309933)) (node (lf 12684894365) (lf 11953940565911115726914) (lf 7315742765) (lf 128653061865496)) (node (lf 100616656707719) (lf 1712333) (lf 1693419987324829752) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 62127843418129) (lf 3449251)) (node (lf 1812127763) (lf 132503030849681) (lf 118211594469526) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 3825639449) (lf 66528037642343) (lf 3375485)) (node (lf 2214846481) (lf 118211393151111) (lf 132506990739664) (lf 10940039198))) (node (node (node (lf 900812294115631238) (lf 13825253454) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 14027399313) (lf 3522847)) (node (lf 1220629) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3408215)) (node (lf 32437539397643) (lf 172627285393450) (lf 136904835915945) (lf 9663963152)) (node (lf 417827) (lf 15638012041) (lf 134706483585203) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 131956025983066) (lf 42333143965709) (lf 42333143965709)) (lf 11068532859376786292748) (lf 133604958691475) (lf 3440943)) (node (lf 47832447000599) (lf 12416622771) (lf 6376054863) (lf 3342691)) (node (lf 102815008776339) (lf 1433759) (lf 130307900137643) (lf 86871619387416)) (node (lf 30239724216359) (lf 129207314768011) (lf 136905641074869) (lf 16107462768))) (node (node (node (lf 5301985291) (lf 136355548954736) (lf 5301985291) (lf 5301985291)) (lf 11745452199) (lf 1745045) (lf 3440955)) (node (lf 118207768879239) (lf 101717107957911) (lf 893029) (lf 3457393)) (node (lf 2214846491) (lf 14228750536) (lf 110016382146554406048989228) (lf 86871887822876)) (node (lf 127005338427527) (lf 1695823) (lf 136905574121656) (lf 136351119769646)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 132505178595533) (lf 3383707)) (node (lf 5570256915) (lf 1080961229026328720) (lf 66526426882133) (lf 3293515)) (node (lf 101715631349897) (lf 66524279021593) (lf 66527500754985) (lf 3473789)) (node (lf 2214797329) (lf 1035941177416278150) (lf 1085497268139327664) (lf 10603749406))) (node (node (node (lf 352267) (lf 133054732320846) (lf 352267) (lf 352267)) (lf 129205167038635) (lf 1728595) (lf 3260709)) (node (lf 86321931657363) (lf 133603213631667) (lf 120410617757850) (lf 3539287)) (node (lf 50029859659795) (lf 12550824107) (lf 136904835670185) (lf 102264245534736)) (node (lf 1466531) (lf 58829979639883) (lf 134156727763122) (lf 1335363))) (node (node (node (lf 918828892453707914) (lf 15704342629) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 133605361344659) (lf 3162419)) (node (lf 30238650327047) (lf 16443187381) (lf 1704096) (lf 3539303)) (node (lf 120409073868947) (lf 21475295264) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 2039929) (lf 16644333688))) (node (node (lf 5301985311) (lf 3288719401) (lf 48934106587207) (lf 3350935)) (node (lf 118208171532423) (lf 12282388647) (lf 1612345848116297798) (lf 3391859)) (node (lf 52228882915351) (lf 56630687899719) (lf 132507057627309) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 12322848423588720623686) (lf 3113076) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 131953610063926) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 13960339658) (lf 3195139)) (node (lf 82209907429036952849055752) (lf 7583703085) (lf 12617996333166656897094) (lf 3522881)) (node (lf 7896026202252887867526) (lf 3825655861) (lf 128108608413863) (lf 3375481)) (node (lf 10671579287) (lf 118211393167559) (lf 62129722695729) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 16174948559) (lf 3424537)) (node (lf 10403111059) (lf 63225878454323) (lf 66526426767385) (lf 3490127)) (node (lf 828750302635278472) (lf 136901614280857) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 88521223381137) (lf 7047159881) (lf 63228563054643) (lf 126454441230366))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 3424553)) (node (lf 1237015) (lf 8929043885775664726162) (lf 14698520733) (lf 3490139)) (node (lf 50031738707979) (lf 103916332548252) (lf 59930565173291) (lf 9664503824)) (node (lf 1417379) (lf 129206509478091) (lf 7852679253) (lf 14630469667))) (node (node (node (lf 3154255879) (lf 131956831289446) (lf 3154255879) (lf 3154255879)) (lf 3288719403) (lf 5973385299) (lf 3424567)) (node (lf 87421443301523) (lf 30239992635415) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 1279039888305635340) (lf 680003) (lf 7584194667) (lf 119856968712216)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 1693419988130267224) (lf 117659421818926)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 89464347826477860678582280) (lf 62127843434573) (lf 3326211)) (node (lf 936845490254913676) (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 3227973)) (node (lf 48929945329673) (lf 8120639543) (lf 127558852591782) (lf 3539321)) (node (lf 18144022470673) (lf 118210990497927) (lf 1657386792527724592) (lf 133051376877596))) (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 14027432081) (lf 3408159)) (node (lf 14161240211) (lf 63225878437907) (lf 1558297154224275482) (lf 3342675)) (node (lf 50029859676187) (lf 1116994424628641944) (lf 132506789404873) (lf 83572547584016)) (node (lf 725166411895472272) (lf 13490512009) (lf 1666395090623021106) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 14630559834) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 133605092925651) (lf 3391789)) (node (lf 30238650343447) (lf 3825639475) (lf 6376087639) (lf 3162467)) (node (lf 120407060603027) (lf 1532063) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 1482925) (lf 129207314800843) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 5301985297) (lf 133056611369066) (lf 5301985297) (lf 5301985297)) (lf 97318524510375) (lf 16443416787) (lf 3211577)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 133056612294818) (lf 3285391)) (node (lf 6936696433977169445004) (lf 1679561) (lf 7584194637) (lf 131951596797976)) (node (lf 127005875314855) (lf 15906513101) (lf 16712106216) (lf 128654538260526)))) (node (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 12416589993) (lf 62127843385361) (lf 3482023)) (node (lf 3422740499) (lf 132503030833297) (lf 14430126230) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 8120639541) (lf 62129454243913) (lf 3391869)) (node (lf 18143888220177) (lf 127007486173319) (lf 132506990739632) (lf 95668115193886))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 132505178546321) (lf 3178789)) (node (lf 15944596496403) (lf 133602945179827) (lf 14698569931) (lf 3424599)) (node (lf 50029725442059) (lf 172627285393434) (lf 136905372803273) (lf 10939924496)) (node (lf 811043) (lf 1044949476249747592) (lf 133605898215603) (lf 12215148598))) (node (node (node (lf 95117487743115) (lf 133055537627226) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 133605361377491) (lf 3457327)) (node (lf 30238650327059) (lf 12148170901) (lf 6376054815) (lf 3359079)) (node (lf 120407194820755) (lf 102266796621982) (lf 129207851638955) (lf 10200834072)) (node (lf 56628003282983) (lf 1053962173398221003) (lf 136355885498580) (lf 16241279011))) (node (node (node (lf 3154370567) (lf 136355683172466) (lf 3154370567) (lf 3154370567)) (lf 96768768688294) (lf 16443416725) (lf 3473723)) (node (lf 118209782161559) (lf 12416639143) (lf 958565) (lf 3482023)) (node (lf 2214846487) (lf 1630279) (lf 132507057873101) (lf 10469269532)) (node (lf 127005875298439) (lf 44535523139655) (lf 16712007864) (lf 102266795671606)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 15637881001) (lf 114912858316945) (lf 3211535)) (node (lf 5570453523) (lf 1080961229026295952) (lf 48934106603545) (lf 3342667)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 57731273269289) (lf 3539325)) (node (lf 10805829789) (lf 1035945575462789254) (lf 1990771) (lf 113260301500446))) (node (node (node (lf 614411) (lf 136353267253326) (lf 614411) (lf 614411)) (lf 129204227498123) (lf 50033618231379) (lf 3309861)) (node (lf 117108257235091) (lf 133602945163411) (lf 1794261) (lf 3178841)) (node (lf 32437673615371) (lf 12550824091) (lf 1080992019110232232) (lf 9664225296)) (node (lf 1859747) (lf 50033081278475) (lf 1099011914909499570) (lf 13825064995))) (node (node (node (lf 918828892453732493) (lf 16107044965) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 981902380739747986) (lf 3277107)) (node (lf 47830836371463) (lf 9002857885867424759956) (lf 1859683) (lf 3178857)) (node (lf 120409073868939) (lf 21475229728) (lf 129758144315562) (lf 102264782405656)) (node (lf 56628540203047) (lf 1679437) (lf 66528306077785) (lf 100067235512366))) (node (node (lf 9961593097067841011718) (lf 3288719377) (lf 48934106587159) (lf 3375425)) (node (lf 118209782210711) (lf 12282388631) (lf 1612345848116297766) (lf 3424627)) (node (lf 6375596059) (lf 56630687948871) (lf 130307833036972) (lf 10469531676)) (node (lf 8486322021408760414342) (lf 114912858300615) (lf 3113068) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 133053121708086) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 13960339654) (lf 3227907)) (node (lf 792721505079361672) (lf 3288670225) (lf 12617996333166656897046) (lf 3547567)) (node (lf 7896026205551422750854) (lf 66524279136309) (lf 127558852821190) (lf 3408249)) (node (lf 87971601793174) (lf 127007486189767) (lf 62129722499121) (lf 126454307012636))) (node (node (node (lf 891803995751907463) (lf 15704342595) (lf 891803995751907463) (lf 891803995751907463)) (lf 58827026571307) (lf 14027448465) (lf 3375389)) (node (lf 12013723795) (lf 32439284424723) (lf 12691900403601361141784) (lf 3244369)) (node (lf 828750302635262088) (lf 136901614182553) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 10805813401) (lf 7047028745) (lf 1666395641519816786) (lf 128653464518686))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 3162411)) (node (lf 17044108140563) (lf 8929061900174174208146) (lf 1745053) (lf 3539291)) (node (lf 87421711769747) (lf 103916332482716) (lf 59930564976683) (lf 126453501706256)) (node (lf 1482915) (lf 113813212455051) (lf 7852679221) (lf 14631067738))) (node (node (node (lf 5301739527) (lf 133056342933606) (lf 5301739527) (lf 5301739527)) (lf 3288719399) (lf 7852433429) (lf 3473719)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 133606435250403) (lf 3391851)) (node (lf 1279039888305586188) (lf 811075) (lf 62129722712109) (lf 10201374744)) (node (lf 88859811120682653817520134) (lf 1679563) (lf 1693419988130267192) (lf 119858445107246)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 62127843434569) (lf 3350935)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 118211661586583) (lf 3293509)) (node (lf 84626873552489231146975240) (lf 66524279136297) (lf 127008761233574) (lf 3187075)) (node (lf 2214846493) (lf 127007083520135) (lf 1657386792259289136) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 117661569302606) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 132505178579089) (lf 3440927)) (node (lf 14161436819) (lf 92484965266054652776169490) (lf 1558297154224209946) (lf 3391829)) (node (lf 32437539397651) (lf 1531963) (lf 132506789404841) (lf 85771570872336)) (node (lf 319523) (lf 15638077641) (lf 134706483716307) (lf 11677319203))) (node (node (node (lf 909820593553113227) (lf 126458467762266) (lf 909820593553113227) (lf 909820593553113227)) (lf 7315267629) (lf 118211795902611) (lf 3359023)) (node (lf 47830836387863) (lf 7852171315) (lf 6376087631) (lf 3260771)) (node (lf 102814874558603) (lf 1499311) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 98967590600866) (lf 120410416439435) (lf 136905641320629) (lf 15704809578))) (node (node (node (lf 3154370571) (lf 136355146301546) (lf 3154370571) (lf 3154370571)) (lf 11879702699) (lf 14295916693) (lf 3359035)) (node (lf 118208171548823) (lf 12416639155) (lf 827491) (lf 3375473)) (node (lf 1302559) (lf 1745097) (lf 7584194605) (lf 133051108442136)) (node (lf 127004935774343) (lf 1941709) (lf 136905574121656) (lf 131953073193006)))) (node (node (node (node (lf 319495) (lf 128655343566906) (lf 319495) (lf 319495)) (lf 11879653513) (lf 12396576851988690042896) (lf 3514795)) (node (lf 5570224147) (lf 132503030800529) (lf 14430027926) (lf 3244363)) (node (lf 101715631349911) (lf 8120639529) (lf 62129454243881) (lf 3416479)) (node (lf 2214830105) (lf 127008023044231) (lf 132506990543024) (lf 100066161770526))) (node (node (node (lf 1138699) (lf 128656685744206) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 16174948497) (lf 3195173)) (node (lf 29139004497941) (lf 133603213615283) (lf 14698569883) (lf 3473751)) (node (lf 50031738724379) (lf 172627285327898) (lf 136905372803241) (lf 95667175669776)) (node (lf 1368227) (lf 1663051) (lf 134156727894226) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 136354072559706) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 120410953375891) (lf 3522863)) (node (lf 47830836371475) (lf 16443154611) (lf 6375989279) (lf 3424615)) (node (lf 102815008776331) (lf 3825606689) (lf 129758144512202) (lf 10939990040)) (node (lf 30239321546759) (lf 981897982156300426) (lf 134706416484532) (lf 16241680498))) (node (node (lf 5301854215) (lf 1450033) (lf 1761367) (lf 3506491)) (node (lf 118208171532435) (lf 12416639127) (lf 1892455) (lf 3539313)) (node (lf 52229017165847) (lf 47834058006599) (lf 132507057873069) (lf 95667980976156)) (node (lf 6715398561535624495238) (lf 5302214727) (lf 25502318700) (lf 12214362166)))) (node (node (node (node (lf 13355786375) (lf 13825065027) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 14027448521) (lf 3244303)) (node (lf 10403094675) (lf 1466419) (lf 66526426882121) (lf 3359055)) (node (lf 720660063086346376) (lf 136901614297269) (lf 66528037642313) (lf 3359103)) (node (lf 88521357598865) (lf 1646665) (lf 64329148555347) (lf 117658348077086))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 63228026216531) (lf 3326245)) (node (lf 117108525703317) (lf 133603213598867) (lf 1794253) (lf 3359067)) (node (lf 50029859659787) (lf 12550758555) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 368681) (lf 99739700883462732043010058) (lf 133605831098546) (lf 13825761358))) (node (node (node (lf 2080514059) (lf 16241279077) (lf 2080514059) (lf 2080514059)) (lf 15906218125) (lf 1089988771796639890) (lf 3309875)) (node (lf 47832447049751) (lf 1499191) (lf 63229100089443) (lf 3211625)) (node (lf 6862900449933387776138) (lf 175925618933792) (lf 1062978719843958954) (lf 10201096216)) (node (lf 56628003266567) (lf 7315497035) (lf 66528306077753) (lf 102266258800686))) (node (node (lf 9961593105863934033926) (lf 7583703087) (lf 52232775720983) (lf 3408193)) (node (lf 118209782145159) (lf 12282290327) (lf 1612345848116068390) (lf 3473779)) (node (lf 10551960966121102983190) (lf 47834057990151) (lf 131957301805228) (lf 113260167282716)) (node (lf 1384489) (lf 114363102478534) (lf 3129438) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cda43bc4550921 0x13ea43cc28b04fe 0x13f243dc36106ce 0x101243ec1af036a) (w 0x163a43fc4090752 0x1a43a3488190f2 0x221639086d49107 0x19f4443c7210c55)) (q (w 0x194a445c17f1113 0x1c8433e488d8e16 0x22460a0817e911f 0x1a12449c41d0809) (w 0x22561af86858c32 0x1a04384c70b0e11 0x22661af85e7112f 0x141a44dc28b06bd))) (q (q (w 0x1c84327489d89ce 0x228628985e4913f 0x228e30d871f0bfd 0x1c7a452c7210e09) (w 0x1c8433748a78e42 0x1a3c364863c8cdf 0x1b62454c36b0386 0x22b628088ab8c2a)) (q (w 0x17fc453c8a70e09 0x193a450c8a1115f 0x2294330464f911e 0x22c61098540914b) (w 0x101a459c3930811 0x1c8437748b587ca 0x10742118372916f 0x22e630c86328847)))) (q (q (q (w 0x155a45dc1dd04d5 0x1ca42ff48bd8b5e 0x17fc30c872a917f 0xdd420346338c66) (w 0x230e07984969183 0x2202462c3cf0811 0x178c2c748818a26 0x6ec15f80108bc7)) (q (w 0x23262138406918f 0x18d432dc70f0cb5 0xb9a465c1c30562 0xb6c2ec48cd861a) (w 0x9ac3278358919f 0x125a469c27f11a3 0x22dc36a48d58752 0x106c1b946d58b12))) (q (q (w 0xb0246bc3a90736 0x19bc33e48d985a6 0x2376212859291b7 0x136a46fc7030d19) (w 0x1f0c00848e1884a 0x239630d871291c7 0x136a473c6f50d45 0x1b2c35248e98862)) (q (w 0x23ae30986648d4b 0x23b638a87170cfd 0x13343d048ef86ba 0x23ce39086be91e3) (w 0x19c247ac6170ced 0x23de31686718e2e 0x4247ac8f50d89 0x23cc38947c78f8e))))) (q (q (q (q (w 0x1ee63dc801091f3 0xffa47dc41f06e5 0x12fc47d48fd8722 0x23fe39285fe91f7) (w 0x240626784d3107d 0xdca32ac6150ca9 0x135441749038832 0x134c3cf49058f3a)) (q (w 0x1ff2482c90509ae 0x1982483c7fb099a 0x225c2f449098e42 0x2436484867c9217) (w 0x185c334490f85d6 0x1ad2334c63105d6 0x244e31789118e16 0x1c14358c7210d61))) (q (q (w 0x18be475862e922b 0x195a3dac7b50021 0xc3442546578c32 0x1c5c38a49178ff6) (w 0x185e30b86309233 0x70c33687110c6d 0xacc304865c8c63 0x1f0c0e746098c76)) (q (w 0x1f0e344836a8cdb 0x183e0e1860f0c7d 0x157231fc4570929 0x139c2ac423f847e) (w 0x184436084ac9237 0x1a7e390869e923b 0x1acc48fc7170d81 0x248e1c884069243)))) (q (q (q (w 0x210a492c385080d 0x1992493c8470a56 0x13543f2488d911a 0x135c3ca49298f2a) (w 0x23c43cf492b8fc6 0x1354268883e91e3 0x106420248f191e2 0x213a497c3c7125b)) (q (w 0x223c38f4931887e 0x215a499c5ff06ba 0x13fa49ac7ad09a2 0x135c41e49378a26) (w 0x135442549398f5a 0x18c418e493b8f5a 0x1ec4008431d90c2 0x1efe3df80108c63))) (q (q (w 0x1eac49ec4df0f4d 0xb5616a80c2927f 0x156a46bc8d70b31 0x156e1e282390af2) (w 0x16620fdc1b703f5 0x1ca22bcc20f0426 0x185437947298d96 0x250e39086e49283)) (q (w 0xcda4a2c395080d 0x72c1954947845a 0x9f41af432b865a 0x1bf638586fc865b) (w 0x11404349498ce6 0x162c45b86e49297 0x22de39086f88dcb 0xa624a6c393080d)))))) (q (q (q (q (q (w 0x8440fc494f842a 0x2546476835a83f3 0x77442749538bf6 0x23b42fd49558ffa) (w 0x25664a1871292af 0x1c5c331495b8a92 0x239437c495d8df6 0x1c1a4afc5fb11cb)) (q (w 0x25862f385f71232 0x258e1ad88db0669 0x18d44b2c70f0c01 0x8bc4b3c1c30006) (w 0x170c3d6422f844e 0x25ae38b86fa92d3 0x198c2f4847f05d1 0x1bec30d86110e0a))) (q (q (w 0x22942f446118df2 0x16ac240847905d2 0xc3443744798c22 0x180c30080028c23) (w 0x180e1d4839c8c03 0x101a331c9190de1 0x17042fc46f98046 0x22962e185aa8df7)) (q (w 0x180e20486030809 0xc343b8496d879e 0x236c19b496f8616 0x1fca4b9c35b12e3) (w 0x1f724bac81d045a 0x10841b94977861a 0x186630c867892f3 0x13aa4bdc1dd0a01)))) (q (q (q (w 0x19bc38944eb837a 0x25fe30a866692fb 0x2606024804b0ac1 0x11e24c1c5630bf1) (w 0xc341af44798b86 0x261e28985ea930b 0x262637986150d05 0xba24c5c2a90b59)) (q (w 0x1ba24c6c35b121a 0x25fc36c46e98dea 0x263e28082e712ff 0x1b9a4c8c2a90669) (w 0x108420346e78e2e 0x265630c83329327 0x164a285c1d10a15 0x1c3c35449978ac6))) (q (q (w 0x12f447d46a98d12 0x12ea4ccc4db11f7 0x9f43a5499b879a 0x128c2f5499d8fde) (w 0x98413f899c933f 0x267643c899c9343 0xdca4d1c5650bf9 0x269625e84bf10fe)) (q (w 0x107c4d3c387080d 0x26ae1c284969353 0x12544d6c46b06e5 0x115425d49af9356) (w 0x26ce2b2858c9363 0x10224dac70b0dad 0xe141b949b78722 0x12fc1b949b98802))))) (q (q (q (q (w 0x26f607c84949377 0xdca4dfc38507fd 0x15142c549c1897a 0x14fa2a2c26b09fa) (w 0x270e2c985970432 0x2236175888d04d5 0x175a4e2c8d51359 0x271e2f685f505b6)) (q (w 0x17a24e4c4bd1375 0x72414d49cb8946 0x12d4200429b853a 0x27361c2829d8922) (w 0xaa44afc95f0b55 0x27460c184da939f 0x25fe27f897f05d5 0x14444e9c5c10bd9))) (q (q (w 0x275e28885f493ab 0x1bbc32986d90a89 0x199c30d86130c2a 0x144c17586610cca) (w 0x14f22a2c1dd0622 0x184e2f685f1043a 0x17f22a2c2810a89 0x107c481461592b6)) (q (w 0x198621283fe8ca7 0x19963e384cd11c5 0x17f2333c7570021 0x240e30d87578e26) (w 0x186e30d86ef0b19 0xdac00189650d11 0x2d401680290d13 0x65408881130172)))) (q (q (q (w 0xa841538966805b 0x20f4267885692b7 0x2766235849492cb 0x1fe24edc43106e5) (w 0x1d924eec7fd099e 0x136a4efc761099e 0x133441749e187d6 0x17ba4f1c9011062)) (q (w 0x134c42249e58a22 0x134c39f49e7906e 0x134c3f249e98e82 0x134c41c49eb8fc6) (w 0x186419a49ed908e 0x203c266881093df 0x20fc09b878093e3 0x210c266884e93e7))) (q (q (w 0x1f9426687e693eb 0x1d8c266876493ef 0x1f74185875893f3 0x211c266885293f7) (w 0x61c025840893fb 0x280622a849493ff 0x1144501c4710b6d 0x281e1e683fe940b)) (q (w 0x8762f6821d0be1 0x2436174890d06bd 0x70a504c0690e71 0x94445446098c12) (w 0xc5418b846707c6 0x58c0b285fb0bfa 0x19f4313871306b6 0x119e1f384ba87c7))))))) (q (q (q (q (q (q (w 0x189e26a80cf02fd 0x17a2505c7170c59 0x170c453c5ff114e 0x283e48f8722941b) (w 0x44a508c5ff0956 0x1a2218dc02b0636 0xf8a509c3b9077a 0x14321f1c18f025a)) (q (w 0x16da50ac3af0752 0x23dc19b4a1789ce 0x242e485835a9433 0x1afa50dc3ef0af9) (w 0x287e2558a1d9206 0xd2510c5650a91 0x1662511c01f075a 0x282c3604a258a56))) (q (q (w 0x50425788911417 0xdac46f86a6944f 0x10f43444417882e 0x145c0f146898882) (w 0x17fa0f1c50109f6 0x237e37a86a78e4e 0x190c0f186d98db2 0x374001860b0d92)) (q (w 0x35c1de837d09ae 0x5c28a8689091a 0x1ad436b850109f6 0xdf426b87250e16) (w 0x16620f1c3b9077a 0x17ac514c2770a22 0x276a515c31906be 0x4b425749db8856)))) (q (q (q (w 0x96c50d4a2d8776 0x5fa50dc5990b26 0xedc2024a2f8256 0x28ce15d85b89463) (w 0x170451ac29f0b75 0x28e631782e8946f 0x142251dc577039d 0x1ca435c4a3d8a5e)) (q (w 0x28fe24587298bfe 0x17fa520c6331121 0x22c39b4a438e46 0x1c5438b8722948b) (w 0x291e2fb87158bfe 0x17e2348c69106d5 0x7bc51e4a498e26 0x12520f7c1cf0afe))) (q (q (w 0x18cc0bf4a3d85fa 0x1b6636c84fa8c67 0x16ea525c0f50eb1 0x184a51ec471147a) (w 0x28ee15b821d1476 0x28ec526c8d90be1 0x17342dd8495014e 0x293e47685fc9477)) (q (w 0x13ea528c4250809 0x1fbc28986d58daa 0xdd4202840b084a 0x11c42db84dd0922) (w 0x1ec451e8a3b0fe6 0x17b251dc7eb0ac6 0x2f40904a3d8b22 0x28ec1ce8408817b))))) (q (q (q (q (w 0x1ae636586b89477 0x1c7a51fc0df147d 0x231a481c5ff1206 0x158c4814a538486) (w 0x27ba52ac7e3099e 0x17fc3ca872b0282 0xaec3ef89ef86a2 0x1f9c51d8a5494af)) (q (w 0x29660d584da9477 0xce452dc6190e55 0x25f42fe43398bfe 0x440ae87df066a) (w 0x1ec4094829f0156 0x28ec25d84710b76 0xf44008497d8ac6 0x124424a839b014e))) (q (q (w 0x29761a687949477 0x25f64be85511405 0x19aa52fc68506b5 0xba4395866b8d0e) (w 0x34c1888a618bfe 0x2996212840694c7 0x8e24880230929 0xdd4533c40b07fd)) (q (w 0x267430d871e94d3 0x109421387ef0bfe 0x29542b184050816 0x25f43f3802313ee) (w 0x295619185f08c37 0x1e544bb80df14c1 0x1ec416087dd069a 0x1f944fb8a57053e)))) (q (q (q (w 0x173414f80230fe6 0x15442db85bf0ba2 0x25f400387e70c36 0x25f620287e28c37) (w 0x280a30dc4bd0c35 0x124230dc61b09ce 0x17d252bc0230736 0xfbc1b94a6b8642)) (q (w 0x13ea30dc61b14db 0x237c3794a6f936a 0x5fa46fc5890de7 0xfbc4d64a7181be) (w 0x144c27d461b8c36 0x29d617785f094e7 0x14cc28482110be9 0x14cc0f685088423))) (q (q (w 0x173c15a85b894ef 0x29ee235845c94f3 0xe62346c68d06d5 0x141c53ec509004a) (w 0x2a061ca850e94ff 0x22c628388b10a1d 0x1012541c52b0bd9 0x102c5184a8587a2)) (q (w 0x194c1e28404950f 0x2a2e1b98a571513 0x184a544ca8906e5 0x13ec2c185f70b82) (w 0xdf41f3855709ba 0x1b5c38f87210e26 0x1fac2ff87250e16 0x1f7a38fc61b0fde)))))) (q (q (q (q (q (w 0xb943ca8333069a 0x784344848d01be 0x88c27d85010a2a 0xef42ab855d09ba) (w 0x1a8c38f83fb076e 0x1bd433c86b50dae 0x1c9439386870e16 0x1ebc3f085ff0e56)) (q (w 0x1f741b983dd0fd2 0x2a243f1837d13d6 0x186c3f78a8b0fca 0x12fc3f346b58fd6) (w 0x1ad61b986b50daf 0x78a392c5c10bf5 0x1a8c2df83fb09ba 0x1c9c4f786f5053e))) (q (q (w 0x1c7c2ff87950fbe 0x1ebc3f083510692 0x1ad416f83730fd2 0x2a243f1837d13d6) (w 0x1fac3f78a8b0fca 0x100a0f1c3730dae 0x504257440386ea 0x1a3e347836a8d47)) (q (w 0x16da35ac3c51259 0xb5c2ec471f89ba 0x17aa393c5b70b7e 0xdf436c48af915e) (w 0x1334544892d8fc6 0x1fac3f787f30a26 0x1f940f1872709ba 0x78e1b986d71516)))) (q (q (q (w 0xc644f7c19706b5 0xf1420d84049517 0x14041028528951b 0x954122420589f6) (w 0x155c2ac833b0796 0x137436c43cb8b7e 0x295c3f2837d0796 0x10ac2c985970a22)) (q (w 0x1ec454687e3099e 0x78c1b987eb0c36 0x91412a85968797 0x119c19f804907d6) (w 0x2a3e1e4855d0f62 0x1f9a354c6a906d5 0xdcc0f183cb151e 0xbf452641e38c36))) (q (q (w 0x28ec008855d0486 0x1ec424a8023014e 0xcec19987de8797 0x1b12547c29f0446) (w 0x18ac0bf46c58d96 0x1e5439080df025a 0xca41af81a10cfa 0x136c3bb82770312)) (q (w 0xc0c21284c70b2e 0xb4c177892d0fba 0x184c10e85f10a22 0xf2c3f289f70bda) (w 0x13743f5861b0952 0x78c2e685bb0b6e 0x18ae0ae84ba8797 0xbdc51d8011149a))))) (q (q (q (q (w 0x125401185f1014e 0x2ac53a8a4c8d97 0x1c862ae84bb0676 0x1b62496ca5d0fbd) (w 0xdf44f585ed0a22 0x1f9439083cd0fc6 0x1b2e3f587b10d96 0x1f9a36cca5b0bfd)) (q (w 0x16ec30d83cb0d96 0x78c2e685b709ba 0x1afe44786be8797 0x78a365c0df05d1) (w 0x4dc496472188e2 0x131c3bb488f825a 0x15741db84af111e 0x1c5c33c86c1151e))) (q (q (w 0x17fc39587230d0e 0x186c39081e30b76 0x1a1e36c83348cf3 0x9141a881cd0581) (w 0xcec02480ab02be 0xf34261855d0976 0x19e425e87e682bf 0x295c4f5467983c6)) (q (w 0x223c0cb89628d83 0x25dc26387590eee 0xd341a880ef0fbe 0x27dc2688795092a) (w 0x19e4360815f0fce 0x1ec439085bb053e 0xf2c3f981e30c36 0x155c02683d682bf)))) (q (q (q (w 0xc6452541e38ab2 0x283c25643cb92ee 0xdf41fd46798bfe 0x1c861f383728db3) (w 0x57c27385571406 0xe44248415f8c36 0x1c8e29585928c37 0xd7a3d8c3191215)) (q (w 0x26b40af492d8616 0x102c213888092c7 0xb5605082d49103 0xb1a274c1bd09d1) (w 0x6dc0fb42c78376 0x13b60de84ec83ef 0x912162c1bb0589 0x6e412342458372))) (q (q (w 0x7f60db81fc848f 0xb0a164c1bb0591 0x6ec16042c38376 0x23660dd88d88583) (w 0x8ca0fcc1b703f1 0x13c429242338362 0xf061b183c08a4b 0x8d21dfc363077d)) (q (w 0x13c429342358362 0x14a627885288a4f 0xac2159c1b30565 0x6cc15742b18366) (w 0x15ce2798572855f 0x1112224c3650891 0xd94223444586ca 0x8c60d88230888f)))))))) (q (q (q (q (q (q (q (w 0x7920f3c1af03cd 0xd841c141e5835e 0x138e0da84e28707 0x1392270c1b509c1) (w 0x134444844e5836a 0x232e0d988ca9123 0x8ba18ec7d90639 0xd8c509422f8362)) (q (w 0x1a261b2868892ef 0xa0f7c00903dd 0x1834001460b8c16 0x181630280028c1b) (w 0x70a001c6070005 0x18dc0e146078c6a 0x18de31c81c28c6b 0x70a31cc63b0385))) (q (q (w 0x191410641c38c7a 0x94e3268252841b 0x11a21b5c68b06d5 0x1cac2ff44698d5e) (w 0x18a638b86288bff 0x11a2129c71704a5 0x1c2c31244698e2e 0x836385820c8c4b)) (q (w 0x1b32310c6f50c41 0x1c3c323463b8e1e 0x181638886048c7b 0xdaa31ac7110c69) (w 0x1c0c001436b8e22 0x18de38186368007 0x1b3a322c7030d19 0x1bb434c46478dda)))) (q (q (q (w 0x18e637686388c9b 0x182a345c6c90d35 0x1b24347460b8d92 0x183633d860c8d1b) (w 0x420dbc1b70021 0x6f400841c7838e 0x6e60dc8010837b 0x420ddc1bb0021)) (q (w 0x1eec00841c5838a 0x1a3e3c980108cf7 0x4234cc7cb0021 0x1f4c008469b8fae) (w 0x1b263ed80108d5f 0x42366c7cf0021 0x240e740118e6a 0x3600681ce8013))) (q (q (w 0x138a007c00f039d 0xd9c27041cf86ce 0x138e1b384e489c3 0x13820e7c4ef039d) (w 0x13bc27144e189de 0x139626a8a7089c7 0x28fa367c4d1144d 0x126c34646ed89aa)) (q (w 0x223c33c46f5893e 0x1c2e26487770e07 0x57e0af89630876 0x57c26786b50fc5) (w 0x258c25f87e712c6 0x1c3e0fa82c082bf 0x1b62388c3e71359 0x247c35046d98776))))) (q (q (q (q (w 0x109436c87e28d43 0x14fc2cc47178816 0x14fe2be825b0392 0x4dc19a472b9386) (w 0xbce17988d88e6b 0x1e4e0af84e90b6d 0x17e23ddc37308e2 0x11ac3dd47cb9232)) (q (w 0x240dd47bb86e6 0xf1c20247cf801a 0x29c49786308fa7 0x18c624a802314ae) (w 0x10643ebc3e70809 0x133c497c7e30fb7 0x1f9c3dd843b0e16 0x4dc3bb47938f26))) (q (q (w 0x25f24b1c4c9095a 0x2bc2dc497d899e 0xfbc2cb4a0f88ba 0x228c31889f69427) (w 0x1eec27485bf0e26 0x1e4c2e085fb02be 0x289e451867c8c63 0x1c2e21d870b0fcd)) (q (w 0x297251dc68506b9 0x1c2e3f3870b09a2 0x1c4c479897d12c5 0xfac38587df0bf6) (w 0x1c2e21d87e707ce 0x1eea4b1c6f30b19 0x1e4c31885c10e16 0x1c2e305865e8c63)))) (q (q (q (w 0x1e4e2f48915090d 0x10124bec12b0669 0x28fe20c83c38786 0x18c63dd84bf0c61) (w 0x16fa3ddc46b1405 0x12ba501c5b908da 0xeec45f86c5111e 0x1bbc145858c9497)) (q (w 0x1fbc39b85651146 0x292c3f18425084e 0x12ba526c7ed0816 0x223c45f86c51462) (w 0x2976281840694b7 0x29345258a5b0fc5 0x1f8a525c7ed0fce 0x293626789f70c36))) (q (q (w 0x11ac3f387771496 0x15f2525c4bd098e 0x296e2c9859904b6 0x1fbc51086e90d4d) (w 0x57c5254a718fda 0x12ba525c3730c62 0x2a3e09b85fd11f2 0x186a548c5cd1505)) (q (w 0x10ec38f4a93889a 0x10444a0858c8e3f 0x17f439b88790e36 0x28b239bc9e10346) (w 0x159439b8795143a 0x1b1a39bc4c90eee 0x9dc44784af1476 0x1ddc39b87ef0b2e)))))) (q (q (q (q (q (w 0xeec1f784c907d6 0x1fb452589e10312 0x289c1af415f82be 0x21e6527835c8e6f) (w 0x57e525815f125d 0x1b4a497c25b129d 0x198c2fc4a1d8c1a 0x27ee4fd87369477)) (q (w 0x14441af88970bd5 0x2a562cb859304ee 0x16ea54bc60d0d59 0x2a6e14f8a998876) (w 0x2a7628881d10a19 0x15944814a9f86ea 0x2a8e3f687ef1543 0x258a552c52b1435))) (q (q (w 0x57c36b49638aca 0x1064491415f9496 0x1f9c4fb84cf0fc6 0x18c4525815f097e) (w 0x18c621f870282bf 0x250444086c11145 0x11ac2fd87130e36 0xdcc0af87f10b86)) (q (w 0x12aa360c7eb0fde 0x133c21f87170d42 0x1b5e21287e30776 0x17ea381c37507f5) (w 0x1f8c26787178e2a 0x12f43f386c1084a 0x57c3f887f30b86 0x170c38b46c186e6)))) (q (q (q (w 0x292e0af87f11103 0x179c0c48a5f0e19 0x1d643ee831109b6 0x12543ca80ef01fa) (w 0x11ac52589f709a2 0x1fc42e184bd0fce 0x1fbc289837302be 0x23e42564a4b8fd6)) (q (w 0x12b4490848694bf 0x2a9e21f84a3019e 0xd6a554c88f0959 0x10fc3f284950796) (w 0x1c4c34288f31552 0x170c23585fb0e3a 0x136c0c4815f0fe2 0x12f43f384c70eee))) (q (q (w 0xf2e36083730fe6 0xc644a8c9510bed 0x6844e187590ac6 0x134426d87950312) (w 0x1f9c3608a4b0796 0x1fc43f985c3097a 0x1fca1e5c37302be 0x292e3f886c19102)) (q (w 0x29343f34aa982be 0x2aae2b181e2949b 0x2aa23c9c0d30f25 0x12f423583cb149a) (w 0xeec50f43cb86e6 0x18c43bb4a1f8aca 0x290c2d1891c8c63 0xbdc3ee8a610e2e))))) (q (q (q (q (w 0x1f9424a80c5111e 0x17c418187770c62 0x1f9c263847108d6 0x57c3f88373097a) (w 0x293430946318796 0x11c423584bd0c62 0x1fb2447c3cb06e6 0x295c0f187e50dae)) (q (w 0x11ac3f88425147a 0x13ac3f584bd0fce 0xdcc238815f1506 0x2476513835a8daf) (w 0x17f4526c5630b2d 0x2742556c2771553 0x134424a87950dae 0xf2c447863113ee))) (q (q (w 0xdcc25e87e708d6 0x4dc52f85fa8797 0x1b5e44a871c8c63 0x14447c39d080d) (w 0x12b24e8c3db112b 0x297e2fd87350b46 0x17ea557c5630aad 0x2ac62e188ef91de)) (q (w 0x15fa381c7030921 0x2ad62b08ab384ae 0xc443c94ab78aae 0x149430686e28f27) (w 0x15cc34686ea8a4b 0x15bc2b688a89573 0x24be49785929577 0x2ada55ec2f70be1)))) (q (q (q (w 0x10ec24a4abf879a 0x2b0e2e085f09583 0x4dc52f4ac58606 0x2b1e4c4858e94bf) (w 0x2b1c1ae4ac986be 0x2b2e09684ac958f 0x19e2558c2771561 0x14442c94acd825a)) (q (w 0xdd421d8490959f 0x2b4e1fd84ab15a3 0x2842223c6a9088d 0xaa43ee46a98776) (w 0x1252508c3510fbe 0x4a40c34ad581de 0x155c1db84aa95af 0x2b6e2b285f695b3))) (q (q (w 0x125c24880a908c1 0x141a56fc38b15bb 0x2b8e1c58ae18a5a 0x2b7a572c511132d) (w 0x60c24a4adf86de 0x2ba61c5850695cf 0x164a571c4e715c5 0x1652575c3ab0752)) (q (w 0x125a576c597075e 0x113424a4aef81de 0x2bce13b835e95e3 0x180257ac4e70e4d) (w 0x3bc0c34af78072 0x2bee273855695f3 0x152257ec3170385 0xf242ab4aff87ee))))))) (q (q (q (q (q (q (w 0xf41e04b018aea 0xdd424b43c187f6 0xe2c2484b0389f6 0x2c1e2e18ada960b) (w 0x14220a8c1511361 0x13ea584c50f0756 0xf9c0f14acf959e 0x125a585c4e715f6)) (q (w 0xe341b94b0d872e 0x2c4633e835e961f 0xd62589c9190bf5 0xd7258ac289062e) (w 0x2c5e13b84db0312 0x24642fe856315da 0x276c2ff8a430d0a 0x2c66525815f06de))) (q (q (w 0x172c2e48b151575 0x246458dc5fd0bf6 0x2c762ff8a430d0a 0x1f843f48b190fde) (w 0x57c1cf87f30f5e 0x1dc3444a4b9496 0x11721dcc3b9077a 0x25da58cc3d70016)) (q (w 0xdf42424b1f81ba 0x12ac09d8b1e9643 0x162258fc4ad091a 0x2b72591c40d0ada) (w 0x296a592c36f0752 0x2b02593c36d0a5a 0x10ec2d54b29818a 0x1044145858e8b57)))) (q (q (q (w 0x156411183329657 0x1f7c3ee85630552 0x1e541a683511206 0xdca481ca430ce2) (w 0x271a262c4c50986 0xfbc5594b2d8a62 0x17ba559c5570ac2 0x19241194b2f8b82)) (q (w 0x3ec5864b318c6e 0x2cce07d8496961b 0x7da4e9c53113a5 0xd345084b35804a) (w 0x142459a85069423 0x2cde18185f0966b 0x8442fa82f51669 0x35c24642f58a12))) (q (q (w 0x15d42ab4b398886 0x2cf629a83729677 0x2ba259fc5310a0d 0x11c44e34ae98a62) (w 0x2d0e2958a831683 0x2d161b78535138d 0x164a5a3c9ad14ad 0x2b141ad4b498aea)) (q (w 0x12d43814ac58bf6 0x16c0454703876e 0x14d42c487ee9697 0x16c5224b4d8a22) (w 0x9dc11d824300d6 0x1fbc2b1858f0abe 0x14d41d983af169a 0x271a121ca4b0a22))))) (q (q (q (q (w 0x240a2afc36f075e 0xf2c59687f109d6 0x292c3f384bd097e 0x24cc2c385fc9207) (w 0x161e0c488a30e26 0x1c403b860d0d39 0x1a761be8b390782 0x3141218a2f0fbd)) (q (w 0x1a743f284970e06 0x1fbc0c48b230b0e 0x2d1426d85110756 0x1ebc3f0855f138e) (w 0x1bbc27584c10eee 0x1ae435286171146 0x2cb43f587f1117e 0x1f9c25e84bf0796))) (q (q (w 0x90e48185431496 0x8c6303863d0461 0x1fbc2c385651699 0x157c4e38b4509b6) (w 0xf2c45186ef0fda 0x292c3f384bd097e 0x1bf42d342438486 0x28442d6458791fe)) (q (w 0x1a762a184f709c2 0x13fa381c3b7155d 0x240e2f687778a22 0x2b62508c2550531) (w 0x14ac27588bf0d8a 0xf2c1b88575138e 0x1fc421f8a4b168a 0xdc41e54a458486)))) (q (q (q (w 0x1b4434e4ad986de 0xfd458f868d0f2a 0x1ebc3f087e9081e 0x123234ec43f0956) (w 0x2aec3008377002a 0x162414482850c0e 0x171c04c869d0b1e 0x13742d385ad0b8a)) (q (w 0x1ebc3f087e90aae 0xedc25680411646 0xf2c1f7843f0956 0x23fc37e86c5165a) (w 0x228c37788bf0d72 0x1fbc56c89c70a22 0x1fc41218a4b148a 0x1714207897686ef))) (q (q (w 0x6c55785f70b12 0xdf424684ff0126 0xedc1bb87eb09d6 0x1b144da84ad0956) (w 0x23fc37787130d72 0x1fbc28888a3117e 0x1ebc3f48a45138e 0x1fc421f8ad91496)) (q (w 0x13ac2ab43778486 0xf2c295857507ce 0x140c2ab469d8756 0xeac1e583ef07ce) (w 0x271c12184a915ba 0x292c1bb87e515b2 0x14f40e585d68f5f 0x1a743d787e98c26)))))) (q (q (q (q (q (w 0x1f944e38add0756 0x292c12184a906ee 0x167c2fb437795b2 0x228c53887130d52) (w 0x159412183bb0fe2 0x14ac1bb87ed0fde 0x167e56c8a4b138e 0xdd41be8add0fc9)) (q (w 0x276c2a48563159e 0x290c53889b50dce 0x167c3f584df11fe 0x1fb41dd87f10952) (w 0x90e56c824306ee 0x2d221bbc43f1641 0x1ca41bb459f93b6 0x1a76205859686ef))) (q (q (w 0x16fa394c2111669 0x139c17a47af88b6 0xbbc19e82c085eb 0x5fa177c2d30156) (w 0xfac1b947ef819a 0x2abe21d8a56948b 0x2472507ca0f0b6d 0xc0c1d784db0312)) (q (w 0x292c121815f0be2 0x2b3e2e087168487 0x139c57442438486 0x2c7e38985fa95d3) (w 0x292c1218acf0bd9 0x292e0c489528487 0x18ec3034b2189b6 0xedc2014b4989c6)))) (q (q (q (w 0x1f4e3e983728807 0xdca5a6c3cd0809 0xe442834b4f8aea 0x100e205840296a3) (w 0x9125a9c3c506e5 0x18d432c4b5584ae 0x230427d428d851a 0xc0c2f946358a22)) (q (w 0x19661e68ab28be7 0x2d5e1b7838515b9 0x2cea5acc38707fd 0x170c2fd4b3b878a) (w 0x146c0ec84fc96b7 0x2d7e16688ca96bb 0x12ba5b0c3ab080d 0xffa5b1c8bf0d8a))) (q (q (w 0x11644de4b658756 0x2d9e2e685b6937b 0x56c25d4b69889a 0xf144494b6b88b6) (w 0x2db61f485929127 0x296a4bcc41b12f1 0xdcc2108b6f8a6a 0x26fe21089be96e3)) (q (w 0xbd25b9c4590929 0x29c46c4b758a56 0x85610a859896ef 0x22425bcc4e90f75) (w 0x10844924b7b81be 0x14fe1f4853e96fb 0x270a5b6cb6d14b5 0x17042dd453f8a7e))))) (q (q (q (q (w 0x101c1d58a5a96ff 0x2e0e21484069703 0x16e220dc41b0785 0x144452d4b85853e) (w 0x2e26154898c970f 0x29c620283b714e1 0x2e2e0fa83950a19 0xe4424b80a90c35)) (q (w 0x14cc19385f4971b 0x2cfe1c38b3e971f 0x101a5c8c9a706e5 0x10fc2424b938712) (w 0x2e5e32984da972b 0x2e6612187e315b2 0x170c4854b9b8352 0xe1422c8490973b))) (q (q (w 0x12ac490848c973f 0x27ee4ce89fa9243 0xf442a988c70681 0xd244fd8a5b0b26) (w 0x1f7c490843f0fe2 0xe243f280cf0d9e 0xedc1ba83850756 0x2b643298405080e)) (q (w 0x1d641e582430fc6 0x5ac0ce81a70f2a 0x1f9c5cc818902d2 0x5a65cd84c90982) (w 0x132a0b5c653080d 0x23d419b46cf8fae 0x2b6432986ce8fbf 0x5a60b482430fc6)))) (q (q (q (w 0x1f8c56c86531249 0x27ee25f83cb0486 0x19643f684df14e1 0x194c2ce87eb09d6) (w 0x5a412187e315b2 0x29c459686c094e3 0x2b6425f83cb0b3a 0x2d345b846c182d2)) (q (w 0x2cb63298b4c94e3 0x11ec2f24b9995b2 0x1bf438484fb0b4e 0x144426f88ff136a) (w 0x1fb45938a1b0fd6 0x29c43f985c31732 0xf2c36089fb0fca 0x2b643298169097e))) (q (q (w 0x5a21e5c2430fc6 0x2a8c12187e31732 0x1b0632984048bcb 0x2d8450d47eb95b2) (w 0x57c2f287eb079a 0x194c1e587f102d2 0x5a612187e315b2 0x1154121c3850921)) (q (w 0x179623883728797 0xdca3f5c619066d 0x172455d47ed8fae 0x4dc25649fb8b96) (w 0x2504288858e94e3 0x2b6627388b09547 0x2e662ec81cd0afd 0x2e6e01080a9036d))))))))) (q (q (q (q (q (q (q (q (w 0x20225d0c393092d 0x1b43ee4ba38632 0x2e9e2738560974b 0xf6a5d4ca2706b1) (w 0x2aea5d5c409083a 0x172c5d6c51f0a42 0x2ec64c489b2975f 0x18325d9c07b0ff1)) (q (w 0xd6a5dac139027a 0xb442fd4bb7862a 0x9ec3034bb986b6 0x25c41ae4bbb84f2) (w 0x1324263837292e3 0x2efe189835a977b 0x2f0613c827b0385 0x1ed25e1c06b0e71))) (q (q (w 0x2f16004800f001a 0x1e5a5e3c06b0ff1 0x158c34e4bc986a6 0x23410b8a228d3b) (w 0x84c0fe4a238112 0x2bec2738ab483fb 0x1ed446387ae956b 0xadc2e785b89797)) (q (w 0x1c7e38f8a20979b 0xdca5e7c137128d 0x2d042f64bd1870e 0x2f4e15485a89683) (w 0xffa3f4c7e9138d 0x18dc34b4bd58842 0x2f662b1858c97af 0x25762d3895d05d5)))) (q (q (q (w 0x2f6e2488b9b092d 0x162c27e82630a95 0x2f764a088ab0dd2 0xc2c4c64bdf8e36) (w 0x273e2e189ce931b 0xd7a486c30b1219 0x29c0dd490f921e 0x12ec2358a4497c3)) (q (w 0x2f8e16b82c0948b 0x16fa5f2c5bf0b6e 0xb5c2df4be788aa 0x16fa5f4c4550b6e) (w 0x2fae22a8be90582 0x2fb61458bb106b9 0x243a5a5c1cd1695 0x84c0fb4bef8616))) (q (q (w 0x1d0a5f8c5070a1e 0x9fc13e88530852 0xaa450e84e297e7 0x8b41158015012a) (w 0x9ac17582e70a02 0x19f444f8909110a 0xd7250ec1dd06be 0x66c44d4bf58332)) (q (w 0x9f40cd8a1c97ef 0x13742a74a1d8616 0x15845aa855697f3 0x1d8c07b866696ab) (w 0x2ff61c8850e97f7 0x28525ffc38b06e5 0xe445f84a1583a2 0x300e1e685609803))))) (q (q (q (q (w 0x7560ef81d512cd 0x15720efc4df0b4d 0x28ec2c54c058ac6 0x17d42f885110b82) (w 0x18f631e86069477 0x9aa603c27f17dd 0xaa41734c098cae 0x24b613f892c9817)) (q (w 0x9aa606c391092d 0x13bc4b3464f8c9e 0xeac24b4c0f86ce 0x19f448482e69823) (w 0x305613183329827 0x305e12b825f009d 0x301260cc27d06b9 0x11ac22f4c1b8446))) (q (q (w 0x11e6154847888bf 0x264a60ec0b70229 0x10845c049938712 0x307e29585089703) (w 0x2fba610c2a10665 0x27e413e8c2381a6 0x6240d181a10e86 0x308a612c4cd11e2)) (q (w 0x131c3294c238336 0x1f1a614c4db184f 0x2e5a615c0e501d6 0x30b66158121017e) (w 0x58404fc09f0241 0x30ac6168187069a 0x278c4788c230eca 0x136a0b0cc25099a)))) (q (q (q (w 0x30c63a18c2f884e 0x309426689e302c2 0x58413e8c3082c3 0x58661284cd13c6) (w 0x30b44fc819b1259 0x278c4788bf50f06 0x26cc428492d8502 0x30b6154885509ce)) (q (w 0x34c0c3809f0ec9 0x2f204fc4cd018a 0xba418587651856 0xe543328c2d013e) (w 0x163c288850d0a12 0x19f434189091282 0xa041a689f1125a 0x109c32989fd0e86))) (q (q (w 0x1334478840b084a 0x5840ee89f503a2 0x27ec2fd409f93c6 0x27c26d40bd8a3e) (w 0x15a432683be813f 0x152c2a786ab00c2 0x2144244822f0892 0x1424273837509ba)) (q (w 0x172428888550a1a 0x17a42f58b9d0b96 0x1334411884d0946 0x1c2433e89430d62) (w 0x18613e835f0d02 0x17ea244c34d13e1 0x162c4fe45e99586 0x215a326c5110a56)))))) (q (q (q (q (q (w 0x133448080610bd2 0xd7c33f891901a6 0x1222030c27d0616 0x34c4868061054e) (w 0x6843a189f904fa 0x27d404f81890346 0x7440ee81db03a6 0x18626688f102c2)) (q (w 0x18404fc3510ff9 0x2152030c4cd11e2 0x148405e41618b86 0x10944fe85fd0b1e) (w 0x24644a084db0816 0x9f41ac867f0d06 0x278c42b8c2f0e86 0x133441187c5109a))) (q (q (w 0x1a0a05ec0610606 0x11c41ac85ed1546 0x10943298bf313fa 0x278c05e84db0816) (w 0x2f60308303099a 0x2154244c2a91319 0x241c4f885cd01a6 0x6241a8834d0bda)) (q (w 0x23c40d089f9099a 0x10944fe858f0a22 0x6241af86831282 0x9f420580610606) (w 0x194c47881a30e86 0x199605e89e3099a 0xdcc480c4e70f75 0xf9c1c3885507b6)))) (q (q (q (w 0x27c420284070552 0x77417489f5069a 0x27e44f18c2501a6 0xd7c33e89090342) (w 0x13340d1874304fa 0x23c403083030312 0x133404f80bd0cca 0x34c04f466591e2)) (q (w 0x10944978598813f 0x24b61a8832a920f 0x18405e81a10cca 0x15c4303406191e2) (w 0x2dc05a858d0c02 0x44c08884130052 0x68449640bd805a 0x30740e1457191e2))) (q (q (w 0x342938249074e 0x182c18f83210dc6 0x32406887fd0c1a 0x1f1442680bd01a6) (w 0xc0c01b84cd1046 0x104c04240c98bb6 0xe9e306869100a6 0x44c05c80b501a2)) (q (w 0x3241058523022a 0x133441187c5109a 0xe9a064c303006e 0x82c08780b500ca) (w 0x214086816681a3 0x1b7c1b580530826 0x128423f80d10a4e 0x15c42ed80c9093a))))) (q (q (q (q (w 0x208c3e2884d09ee 0x6743c18061006e 0x19fc31481a113f2 0x18844a086810c4a) (w 0x624181835f0d06 0x13340d1874304fa 0xf44301405391e2 0x159c1294085800a)) (q (w 0x14613e822700a2 0x183c05b808102cd 0x9f41af867f0c52 0x11a424080bc8103) (w 0x20434880b9093a 0x163420985ed0b82 0xdc41187c5109a 0x1a0431281a113f2))) (q (q (w 0x214402886831282 0x19fc4f18061010a 0x1d0c13e818906be 0x23c40ce87830346) (w 0x2144288565099a 0x144c28b851510ae 0xc0c030805313ea 0x68c48389fd099a)) (q (w 0x1464f1826111e2 0x10141e8856510a1 0x14e2c7840b13c6 0x241c4fe80510b16) (w 0x25044f1806104c2 0x624181835f0d06 0x13340d1874304fa 0x15942c5405191e2)))) (q (q (q (w 0xd7c34189410103 0x1d0c13e81890606 0x214402885110346 0x1844788085099a) (w 0x225205cc4f713c6 0x27f421284070756 0x278c03084f70172 0x14c4fe40b980a2)) (q (w 0x215c029c52b0c9a 0x144405c89f5133e 0x1a0c384894100a2 0x184181835f0d02) (w 0x9f40d089f90312 0x23c426681a30e86 0x14e288805280a3 0x2e62128535111d))) (q (q (w 0x214428808113fa 0x25044cf885700a6 0xd7c34086830e12 0x6244f18061000a) (w 0x1d0c13e81a113f2 0x144447884cd0346 0x2061d5839c80a7 0x11c420083c70995)) (q (w 0x1404089e30be2 0x32648c8ada8103 0x163c30986f10b82 0x27f4040840b083e) (w 0x1404288510172 0x1444478819d13c6 0x6242058ac68103 0x34623885f08173))))))) (q (q (q (q (q (q (w 0x2e420283c706e6 0x204295853113fa 0x1444029831910ae 0x6844fc89e300c2) (w 0x13340d1874304fa 0x17d2029c05111e2 0x1492028c05300a2 0x2f41b480b50052)) (q (w 0xc6c01681110226 0x1f1442684f7013e 0x128c01b84cd1046 0x15241138c0e805b) (w 0x2d401489970a9a 0x27c0888113016e 0x21444fe8603076e 0x27d404285130a36))) (q (q (w 0xdc00287c5005a 0x6743c189e300c2 0x19f44a184a300a6 0x267c34189410c4a) (w 0x6241af86810e12 0xc640d1874304fa 0x27e4266805110ae 0x2f2014c8f10342)) (q (w 0x10944fe8521013e 0x18944a0899f0052 0xd7c34086830e12 0x14442b84a30632) (w 0x1e0c3a189f904fa 0x6240ce81a30342 0x133441187c5109a 0x278c4788061006e)))) (q (q (q (w 0xb621384048053 0x2fb201bcc2f13c5 0x214426d840b0332 0x278c47089fd07a2) (w 0x215a028c0370e86 0x17b42fe85fb175e 0x2b1c33f85111232 0x1f14426819917ea)) (q (w 0x1d0c14084711046 0x102c47089fd006e 0x10144f1865308c6 0x278c03084cd00a2) (w 0x30a43c140378052 0x13344f18029006e 0xd7c44b89868053 0x27da01bc3190946))) (q (q (w 0xa6478802906a6 0x14609880b502c5 0x164a029c4df0b51 0xfa42b040618a6a) (w 0x1ac3d440818ab2 0x20e4036874a813f 0x1b403d8730816b 0x1e74034873e816f)) (q (w 0x22c05ec0b70173 0x43e4958168821b 0x121a088c4110b1d 0x4ac3bf411381be) (w 0x1e2a08ac80d0f3a 0x4c640c87a90256 0xdca0b3c5770ab1 0x8ec040820b8f76))))) (q (q (q (q (w 0x17c416987cf11b2 0x16e42db80af043a 0xd2c086810e84a7 0x23645078abf069a) (w 0xc6e2dc85b7015e 0x3044194811709b5 0xecc1d7831b075e 0x97c12d825306de)) (q (w 0x8ec0b380810ab2 0x17c416987cf11b2 0x16dc05785ed043a 0x26542ff42538b72) (w 0xdae23584608637 0x3434743a7896e 0x268a1e3c00f0012 0x233a234c1990dae))) (q (q (w 0x15f223fc5b91406 0x12062ca859907da 0x143a24ecb090731 0x139c28444a189ce) (w 0x145e4ed8598896f 0x73a291c06d1019 0xfea292c60f0da6 0x119c1ec45278776)) (q (w 0x113c1b943d98976 0x159e2e1883a889f 0x1cb22b8c5c30e99 0x2784265462180da) (w 0x193626f88008c4b 0x132a332c5c11531 0x1e9a36fc36d06de 0x8c080488f8aca)))) (q (q (q (w 0x304c1ac4895892a 0x10b42198372912f 0x241e12b83c6885b 0x24b60c4840b09b5) (w 0x1a144a0835d0b1e 0x9fc2fd871d0e36 0x162a38dc34f0f2a 0x265613f892f8a26)) (q (w 0x142428383a90af1 0xa5c1e345398a72 0x16c42754997852a 0xdbc4ed8b268b63) (w 0x27d6295859493e3 0x152a10ac5370429 0x8b44fbca430dce 0x2a661dd84ae93fb))) (q (q (w 0xe6a551c43506e5 0xe6e2308add000e 0x16e246fc56511bd 0x2afe2a8825314ea) (w 0x197c0f381c10561 0x5c04c860b0c86 0x19bc1358333066e 0x8b41ac867d113e)) (q (w 0x19bc01c83368383 0xd640e0867d03cf 0x8b40f341c1845a 0x2b6e116854a83cf) (w 0x2c9e2dc84e70c25 0x144459385c10e35 0x2c5aa471b8f52 0x2c9e0f681e90582)))))) (q (q (q (q (q (w 0x16fc2e78a53078e 0xf1a5cec4e70b6e 0x14cc2844baf8422 0xf141f78afa97e7) (w 0x14bc59385089827 0x2ad412b8a53078e 0x2c9e2738afb0ac2 0x139c1c38c130415)) (q (w 0x307624a83989827 0xf1c12281e91612 0x30960268c1309ce 0x8e459a83ab1839) (w 0xaf40538c250392 0x139c00380af0572 0x154c5854c1d9826 0xf241054c259826))) (q (q (w 0x3074347838f184a 0x307619d804d09ce 0x30961cc800708b9 0x30ae1cb84590d1d) (w 0x30b61b983c91849 0xe3c0f1845b0d1d 0x280c6158c2d06da 0x154c0268c1d0b7e)) (q (w 0x1a3a60ecc1309ce 0x2c64618c45b07a6 0xe2c1c787271633 0x30740408c1306de) (w 0x3074040820b09ce 0x17445934c1d89ce 0xdc4501844d0b6e 0xe645368b2789ce)))) (q (q (q (w 0x307457d8c13000a 0x30ac59387269867 0x2c9e60e84e7072e 0x24042738c250e4d) (w 0x30966098c33164e 0x11442db85d103dd 0x127c3224c3386e2 0xf0424286970936)) (q (w 0x1624377869f0d62 0x10ec04587310822 0x1ea42a087270432 0xf7458083f107da) (w 0x144400f8c3306e6 0x1e7c4828a7f0732 0xdd42a187a30f36 0x158c3d68c130f3a))) (q (q (w 0x30742b08afb04ae 0x7e61284a909ce 0x7c4d88049164d 0x139c60e8561184a) (w 0x2f413b808a803f 0x195435343dd84d6 0x904022879507ba 0xea460e85610446)) (q (w 0xe2c6098905075a 0x139c00f8b0903a2 0xf7622d8726808b 0x1e5c0f8834916a9) (w 0x48c3a984a30f26 0x233c21d8b9b0146 0xf7450785c10e4e 0x1e7c48280450d1e))))) (q (q (q (q (w 0xe2c1c783ad1612 0x1eb460e801f06de 0x2eba00fcc1309ce 0x2c6457d856104ae) (w 0x304c273836d071e 0x11600f85cf0b9a 0x20457d8533120d 0x1141b98c2d14fe)) (q (w 0x173460984e71856 0x2e72022c01f0b9e 0xf1c2998509004a 0x7c2738afb04ae) (w 0x9415e868e8147 0x28a1c7c509166a 0x17341b9808107ce 0x28e273801f0b9e))) (q (q (w 0x156445185631491 0x139c0e4838f0472 0x14c41c58905175e 0x173c02285bf0146) (w 0x7c60984e70b82 0x16e415a8252808b 0xb021c7c4e70147 0x16dc2dc80af14ea)) (q (w 0xaec12943dd89ce 0x1142dc838f07ba 0x1582022c01f09ce 0x11411e8559157e) (w 0x17d21c7c4e7003e 0xdcc2988b0905e2 0x8f4040838f0b9a 0x11415a8a77078e)))) (q (q (q (w 0x1ca21c7c4e7003e 0xdcc29883dd8696 0x173c1608a530102 0x2c00284e70b9a) (w 0x94c1c7801f008a 0xe3e00f84e7071e 0x2041b9838b1631 0x1140028c130ac2)) (q (w 0x139c1c78a030b7e 0xfb411e8bae87db 0x1141c785b90b9e 0xdca00fc4e7003e) (w 0x2ad2022c5750a5a 0xe3e022854106da 0xad42dc8a030b9e 0x8f457d8bf1078e))) (q (q (w 0x84c002804d0482 0x7c44e84e70a1e 0x2bc0f9868e87db 0x2f342db85b9048a) (w 0x7cc12246458b9e 0x16e405782b70d1e 0x17441c746978b6e 0x154c1e386450d2e)) (q (w 0x139c287821304ae 0xe3e1f6801f113a 0x1a7e0f883490489 0xacc32d8bbb04d5) (w 0x19ac17582e7012a 0xc342f3870d0cae 0x91419787a30f22 0x2274288859d0f2a)))))))) (q (q (q (q (q (q (q (w 0x1704165822303a2 0x1a5c34f87970f5a 0x143c1f681cd0c8a 0x179a32dc4e7003e) (w 0x12ac3618709061a 0x30c422c87a111e2 0x1e5c32d81f30d1e 0x1744393843b0d3e)) (q (w 0x191434b87ad0b82 0x1444273850f039a 0xedc1f6801f113a 0x2fc22e8c38f15f6) (w 0x1c298852b0e36 0x11b42d9845d0bb2 0x84c2e883c70472 0x139c00f850f113a))) (q (q (w 0x196e387868e8c8b 0x2f6c3224697815e 0x176429883730792 0xfb434b85b91406) (w 0xf1c11d838f15f6 0x139c28782130ba2 0x2fc21c7c01f113a 0x143c32d8007057a)) (q (w 0x19141c785be8c8b 0x17441e382390476 0x139c287821307da 0xb021c7c01f113a) (w 0x7c60e681f10696 0x7c32283d10219 0x1e54273838f0ac2 0xc1c187863c821b)))) (q (q (q (w 0x9ac173803b046a 0x162c37b86570cd6 0x1e5c04587310502 0x1e54086832f0576) (w 0x17642dc829f03e2 0x15041b783af0766 0x150c3d187910f5a 0x143c10981d10a22)) (q (w 0x1ea42b1801f113a 0x97c12d8249039a 0xe3c2ac80810afe 0x14c4105410d89ce) (w 0x20400f889d021a 0x112086c4e7071e 0x7c44e810d0f76 0x436273838f0ab2))) (q (q (w 0x1141e382b91405 0x2274287821302ce 0x139c1c78559003e 0x173456c41f1821a) (w 0x14c41b9420b86de 0x16dc1058727061f 0x20400f889d015e 0x7c408684e7071e)) (q (w 0xdcc2988b98821b 0x7c408685b91406 0x22741c785590102 0x125a00fc4e7003e) (w 0x7341a3410d85fe 0x22b435341f1868a 0x4dc5b1420b89be 0x2074251875c868b))))) (q (q (q (q (w 0xe3e1d78540868f 0x136c4f083af0bc9 0x16cc05782c687db 0x23942fc45d185ae) (w 0x12441d58a568c8b 0x1a5e1db86c08cb7 0x1b0621284370179 0x16dc05382fd17c5)) (q (w 0x1b0e501844d092a 0x2e0237bc01f0f55 0x14dc240470f86da 0x1ca60c587ee8e37) (w 0x1e4e24883ab0be9 0x1fbe1a483510f31 0xb72456c7110809 0x17ec059829f0b82))) (q (q (w 0x19c448c8163066a 0x2f1c39c40b38c52 0x39407587b482c7 0xa623b8028919f) (w 0x233a1d3c0ad074d 0x134435148cf81da 0x1f3e00787ce8d47 0x28b2089c4d50225)) (q (w 0x133c36c4907899e 0x28b62688aca8db3 0x303a524c4d51671 0x13345534a53836a) (w 0x111e1b2844694eb 0x12221bbc4cf06ed 0x65c4c64489832e 0x1c6e0e4871a94ef)))) (q (q (q (w 0x2482553c4f31575 0x13c45d64921899a 0x27ee27989fa9577 0xc020eac1af03a9) (w 0x13345ca469f8d3e 0x1aa626786a8899b 0x1fa234c28b08d1 0x16e2001c0030c3e)) (q (w 0x145a03fca030bb2 0xf34016461f8526 0x22742738a7c957f 0x2b2e26f84fc94fb) (w 0x7f258cc3cd1349 0x13fa282c0250a0a 0x24644d14b2786fa 0x142458485409673))) (q (q (w 0x155c026824496c7 0xf3443f4b818ab2 0x1564040857e972b 0x219c2898874973b) (w 0x218c289886e90cf 0x127624e850e975b 0x17ea287c5c31091 0xd25d7ca2d11f2)) (q (w 0x10fc2d34bc78766 0x303e25a849097c7 0x6f253ac12d14e9 0x304e004800d001e) (w 0x175a60ec00f036d 0x170c438446d88da 0x309623887e88baf 0x14f629e83af16c9)))))) (q (q (q (q (q (w 0x16da5b2c5130bcd 0x11540114c2b88aa 0x18ae1e9862a985b 0x198e4d186631365) (w 0x1d4a618c3af0be9 0x25ac2d44c3381ea 0x12b433285fa986b 0x228c36287130ccb)) (q (w 0x29342fc4c37917e 0x30e61be879c949b 0x1eac00fc01f0f4d 0x144c5ef85f89877) (w 0xba25efc5650b86 0x19142d44c3d8552 0xc7c1908c128c8b 0x191615486448643))) (q (q (w 0xe6424e853903ed 0x1344d8449d97e2 0x186c4fc40498092 0x30fe32988fb08d6) (w 0x12fc5c84c419246 0x27e4621c4bd1723 0x21e261fcc3f1882 0x1db439685650516)) (q (w 0x136c38781890346 0x12f41b983cd0ed6 0x1d8c26a8753097e 0x12f41b98925080a) (w 0x17040ef4879897e 0x2f3c1a6875c9883 0x9f41ae867d0cde 0x68c39683530eb2)))) (q (q (q (w 0x13443a9819d0ea2 0x21e43b284db0312 0xf445fd8494988b 0x1dac4a684050e22) (w 0x136c0ce86df188a 0x13443a989f90052 0x2b1a43cc8790eca 0x144c4fcc1990516)) (q (w 0x1cb430987510ee2 0x109c3b68471098e 0x102c20f84250ca6 0x21e661f876910f2) (w 0x1d7421d89cf0ee1 0xd342488b410eb6 0xebc43b876f06a2 0xdcc26b87530752))) (q (q (w 0x134c3b184bf097a 0x273e43c89df0ec2 0x136c3ac81a30c41 0x1d8426b875306a6) (w 0x2d6a310c9cf10f2 0x3ec5fd487991da 0x240dc49cf88ee 0x243df4ac7801e)) (q (w 0x1fe25fdc00f001a 0x17d261fc83503ba 0x4ac3c14c458a6e 0x31262958b34988f) (w 0x1cea597c511165d 0x50462345238a46 0x26b64d68022988f 0x312e06f80cd0ec5))))) (q (q (q (q (w 0x12524bfc1dd12fd 0x5043b94c4d818a 0x13443ce4c4f826e 0x4b43bd4c51899e) (w 0x1e64067880e98a7 0x33c3fd4c558eba 0x1a6262bcc4b0eb6 0x3166006800f0012)) (q (w 0x21a2604cc090bfd 0x1eb262dc80903ba 0x166262ec74f00d2 0xeac43b4c5f8852) (w 0x318e1d4887698c3 0x29c0dd83cf0cb5 0x30b443b85bb0a06 0x31841b984710f76))) (q (q (w 0x11542338a011362 0x319e06f82ea98cb 0xd72634c12b0e51 0x6441ad4c6b84fe) (w 0xa9c1764c6d8616 0x8ca638c09318df 0x31ce1998335007e 0x70a1f8c3f10afd)) (q (w 0xc7c08042d185a2 0x31d60058005064a 0x17d263bca0b1459 0x6841f6c5f107da) (w 0x293e527835898f3 0xb0263dc56515b5 0x6443d24c7d8016 0xc3439b4c7f8ed2)))) (q (q (q (w 0xaee15d85ba8e6f 0x136a640c0a70929 0x1f7c2574c838342 0x1d04034879e8fbf) (w 0x15ce3758572990b 0x1bae2e185cb1691 0x2d2647886591209 0x17e42e185cb0a49)) (q (w 0x2a060f98a808a4b 0x6c63981bf03c9 0x242461e82a91816 0x1ec3cf41bf8cde) (w 0x32262b28a4e990f 0x2f4a4fdc3a113f5 0x1012645c8490a1e 0xe8458d4c8d8aa2))) (q (q (w 0x24643848a730bd6 0x290c47f88ab0d0a 0xe8628986a70bfe 0x1fa647c6e90a95) (w 0x1f2c33f4c91839a 0x2e6e1e78b9a8f97 0xb9a649c4291699 0xf3c2024c958cd6)) (q (w 0x326609e8600992f 0x294264dc2771265 0x14ac2f74c9d879a 0x21fc2288a888bdf) (w 0x212a64fc90511e2 0x2fca650c84916b6 0x1e020f4c4e703d2 0x4ac41f8bf38982))))))) (q (q (q (q (q (q (w 0x17fc30c83370282 0x16e42dd8555193e 0x155642282230f3e 0x241447884711659) (w 0x21142aa8acf1947 0x32962a984048aab 0x3284653c3250be1 0x1c4c10e8ca09953)) (q (w 0x212415483330cde 0x32a43364ca18ff6 0x31b43b187131942 0xaa4199866f0cfa) (w 0xc6a650c7fb1092 0x21241548ca11946 0x88c3cf87fb0aaa 0x120211cc8450472))) (q (q (w 0x211c49389f504ae 0x15944fb455589ee 0x109452e859893ef 0x328e21b85969943) (w 0x32ae2b18ca98e82 0x1ba41ad854b0326 0x9bc45186a70cfa 0x17fa656c4dd0446)) (q (w 0x32b442347eb8fd6 0x32b626e822313ee 0x10144a2804d11c5 0x23c422d84510ca6) (w 0x17bc48b4caf920a 0x27dc65688470606 0x1374111879f195e 0x16e42dd854309d2)))) (q (q (q (w 0x19b2657c80f0472 0x63c3c04cb1851e 0x2c22e84c112a6 0x16fc03f81cd048e) (w 0x25642fc4cb39406 0x328442385650a96 0x13a4656890504de 0x88c48b8cb309ba)) (q (w 0x8e465785c10a86 0x2932650c80f0f3e 0x2936451871304de 0x241447883c316e1) (w 0x2412526c9db149a 0x250c451854d0d2e 0x211c2b285f90e26 0x17342a18223149a))) (q (q (w 0x170440782391942 0x5dc2ff4697995e 0x212448b8c3d06b6 0x23ec2cb41778ff6) (w 0x158c2b2884704de 0xc6c2a5890511e2 0xccc33a86e909be 0x9b42844a4d8446)) (q (w 0x155642189270aaa 0xccc33787131345 0x1552650c80f0446 0x5dc6508543149a) (w 0x19bc30c88eb0cfa 0x13b415483330ce6 0x8e42a186971092 0x1e7c40787fb0446))))) (q (q (q (q (w 0x270c575840682ef 0x166413b83588473 0x227438e83a90d0a 0x17041b980450bf2) (w 0x158c2ba85b91406 0x29422aac91b09ce 0x19ce21282390aa2 0x1e0423584c906e5)) (q (w 0xd6c0c4818f11d2 0x19cc48288a30cfa 0x15542dc85bb0f3e 0x17e447887148d2f) (w 0x8e42b08563079a 0x1c5a11cc4250ce6 0x170411c8673920a 0x2e7211cc5550d2e))) (q (q (w 0xf3464f46979922 0x2dfc38bc90511e2 0xf342ae856312c2 0x144c1d0890511e2) (w 0x1a5c26e84e71086 0x212c48b8239108e 0x8e63e088411042 0xe862ba83c50ab9)) (q (w 0xc942cb85770cd9 0x1d042f8821d086e 0x31b41ad87630326 0x228c5d4867d04ee) (w 0x1a5e3cf85bb0e2e 0x17042e689db1641 0xf942cb46978d2e 0xdcc2bb828f0aba)))) (q (q (q (w 0x173429b85350cda 0xc0c2f885f50b9e 0x15c33646978d2e 0xebc0188325011e) (w 0x184c2f885ed043a 0x1d8c0c4818f0f02 0xa2c636835b0e82 0x228c5d4867d04ee)) (q (w 0x1e7c42385bb0e2e 0x23e3298b2080af 0x15c2e085cd0ce6 0x13f41708c7280af) (w 0x156431b84dd0c92 0x22ac2fc85630ade 0x17fc35387130c32 0x19ce18283091146))) (q (q (w 0x2a2432983ab140d 0x1444339890511e2 0x17c42fa85c10b9a 0x1a5c42380570606) (w 0x9843e088411086 0x24144514057908a 0xdcc2fc8b3f0e26 0x94c0408a030b82)) (q (w 0x15c48d84e70ac6 0x15e42287fb0472 0x6fa11cc66b1815 0xfc30586430c96) (w 0xccc19a801b01aa 0x242433782e7187a 0x8e438e401b8552 0x25842fc864509f2)))))) (q (q (q (q (q (w 0x212442589170a1e 0x5ec19a41bf8ff6 0x19bc451817b987a 0x8e642482a91212) (w 0x23c2322c5630eae 0x228c339c905079a 0x17c42e085f90e26 0x158c0df86450606)) (q (w 0x210c27585590ac2 0x29820dfc79f0ff6 0x30bc482868702e2 0xd6c0c481930e82) (w 0x1f04410801b0cfa 0x1fec42482a90f3e 0x16a426e8b488037 0x31ca322c8b71146))) (q (q (w 0x137432485a91292 0x158c2b785590c6e 0x170432287130bf2 0x17d42f8852b124e) (w 0xc0c48b8309060a 0x21040df84f70036 0x212415488450f82 0x6e13080570ff6)) (q (w 0x15e2128a5d0b25 0x6240c98c2f0e81 0x280c2e0808e837f 0x150c27489050b72) (w 0x18de263842c811f 0x1d043c0864589b6 0x19260c48193031e 0x228c34bc67d06b6)))) (q (q (q (w 0x23e3cf808f0e2f 0xdcc25a853b0a79 0x23c432983c316e2 0x32c42cb4949920a) (w 0x159442389db0a6e 0x228c38985f90ac6 0x17042e785f51292 0x245c2df85b91406)) (q (w 0x150c274808f0606 0x114420d8372811f 0x17044c180569293 0x24644a485bb0b7e) (w 0x27c40df835b0cfe 0x25141e788e280af 0x194c1458741005a 0x16ec228845b1912))) (q (q (w 0x6fe0df835a9293 0x17042fc871d0d0a 0x15c42385651292 0x62426d40578a86) (w 0x241402b88f09293 0x2fb202bc79f0e2e 0x102c21387410326 0x1d042168a588e2f)) (q (w 0x249c2b28a3b0516 0x1d8c2f885f50b9a 0x15c18189170616 0x6c3fd808f09ee) (w 0x23e11c869680af 0x18e42e286ab0889 0x4e40a085a90b5a 0xc6c343896b0452))))) (q (q (q (w 0x12f45b842399486 0x2fd2222c4250786 0x1e044d1828b11da 0x136c0d581a70e82) (w 0x23c422288470e2e 0xc2c3b18239120a 0x23c48b8309060a 0x1f04420884309be)) (q (w 0x212415485430f3e 0x5c41ad408f8ff6 0x228c3438a610cfa 0x1a5e28789528473) (w 0xaa4484866f02f5 0x5ec33e81be82f7 0xaa43cf8239120a 0xbb20bdc7fb1092))) (q (w 0x30bc48241bf802e 0x1d0438981ab1146 0x159451d828b0bf2 0x17d42f889270b82) (w 0xc0c48b830b0ec6 0x15c04784f702f6 0x203c3fd81770036 0x37))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,193138595101796551330933850118),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,64684394357931081261629526),(15,1094501713648107550),(17,14430126215),(20,14630510679),(22,13893189777),(27,36574175471421784489984025),(34,8892398125847945208020),(36,1094495120404078731),(40,10478160479027248439315),(41,13651113095330943262770),(48,1121528814205796553),(63,1117026313418735794),(64,129207784546474),(66,1058472370632253579),(79,1080950779504353297),(81,9187577560622870315189),(89,1032498819066746039932490588186),(90,1080977169931173935),(91,86871082917935),(92,927828394321231919),(94,113260302041135),(100,229255959945323),(104,16711852216),(134,118210789040295),(135,113261375897646),(136,13577312602188029493265),(137,12617969311018801094687),(138,7600896314770914394139),(152,8855274911783164182555),(168,8966104026352293486731),(175,133604085973038),(176,1089990964712218714),(177,927841588460568607),(179,1085496717980573866),(180,11677712430),(181,14228775110),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,1396146124410241031),(224,18943669410322359384823862392581906466),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(231,194621209362531),(234,2089335797133173826439968242941962),(239,13651113095330943262802),(241,8707921672962785788108),(242,10847144907794660253702),(243,1860045473935908875),(244,9187573052624927580329),(247,71637378225854510466957447),(248,12685099164),(251,819750800968704134),(252,1035929631336022183),(253,1035923583082487942),(254,1049465169229701254),(258,7302553858654636807934968194465862),(261,4243233078744483151910),(262,127243279689435022388150280),(264,136904701657257),(266,1121528812326559913),(270,16712106153),(279,2170465435547780508135207559380998),(280,2028384577127457100133599765872650),(281,10994736874783114616842),(282,10994736881380184383498),(287,1062978718233223343),(289,118211594543305),(290,837765199746654346),(291,1053944578930204810),(297,9187577560622870315190),(326,2271877479334687806636249575604240),(333,131953275027600),(334,986406529854464198),(343,11289668611578937106450),(344,11289920813158069854226),(345,11289920815357093109778),(349,1099011913835569335),(352,837769598330101906),(353,1089973376620331187),(354,1089971177462849682),(355,1089973376486105234),(356,1089973376620322962),(360,122105824769582096451960866),(362,116560246309013),(375,12416606363),(377,837771247530205330),(378,9187573052624995147950),(391,1121524415823773900),(397,51681006338090),(398,614054529363309102598229131288),(400,1121521114201645228),(405,136351858475160),(406,1441182670238515217),(412,423370803921633306),(418,423388397718429725),(419,9150422813659485626426),(437,133055538421906),(443,4243215057748501389391),(449,12027664488512367419398),(455,1117024664621293736),(461,599232500292500700848365093064),(464,1085496716705767594),(467,16242073755),(476,2028466291749516073564784185065503),(479,12175256455500821782538),(480,6775141880085588885621298107613254),(481,120410483581133),(483,810742502202261534),(485,1094495120404373705),(492,8634062630277010899082),(494,9187523510829667803318),(497,8356652368420498398775396960296989),(502,16711614624),(504,131957301543053),(513,113804889907271),(523,247613398288011824690650169360),(525,132505849684173),(529,116562259992721),(534,14228791441),(546,1121528814071668943),(547,282280555275775397087943393298),(548,12470512453668838203410),(551,968389932053233811),(559,133055269986450),(563,120410617782426),(564,508965585523286033),(566,134706416476340),(572,36574249222369283047620663),(575,1117026313418776754),(576,1085496168627437740),(580,4243016879569727856662),(590,596756922740528242235104673926),(592,1094503917571063974),(603,1094503917638443174),(610,14698479773),(614,12618090910408166268998),(624,194620672491619),(625,194621209395299),(626,10551929453568162258970),(628,15705358563),(629,16242229475),(630,16242262243),(642,128106460790951),(645,1044962122311188519),(647,1089988765688963158),(651,132506722140336),(657,927843787483856943),(658,7707615263521902538926897058086946),(659,100949253964441708053258310),(660,13282196226605859799080),(668,1085494518957547689),(670,8855486620551492485288),(671,74962293200719307437859016),(674,2454451368833296568934078905237521),(682,73451135930705168339124280),(685,8670987641972487217325),(687,136905439715529),(691,1089984367642452046),(696,1089950282781990928),(697,14905473674646081077292),(700,132505111175335),(707,522480785271013458),(719,1085496718383546573),(725,1666447868389384242),(728,134705611301043),(744,134704335896755),(747,1090003059340124272),(753,111225640025567413313937456),(754,16443343048),(756,25503408312),(759,1121530463808970936),(761,136905574121529),(767,3539038),(768,14351864145614343323654),(769,1035945575932575878),(770,14499438098204019736582),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,1117021357562339383),(777,1121530463741853896),(778,59380809351242),(779,3514655),(780,3547451),(781,127008023134415),(783,1085495067773624465),(784,10201325592),(786,119860995817628),(787,10551929440923711389721),(788,3416349),(789,1058466323049701515),(791,2547999),(792,4280068013498871275549),(793,423355959239458838),(794,13208918209852317950050),(795,14027038865),(796,14794739135668052885538),(797,3187043),(798,11031603344631304355874),(799,120410952876179),(802,10738704529),(803,3285347),(804,117653515804703),(806,8486321992267675230262),(807,1445681871819456550),(809,14228791503),(810,3481903),(811,3547439),(812,1080993118353580239),(813,1049465171444646094),(816,132505044336838),(817,62129588273200),(818,114860719104761350901686298),(819,684627416971264024),(820,1292563883072208918),(821,3547447),(822,963869287847886934),(823,3383611),(824,3416379),(825,1058463573800632415),(828,51683154083866),(829,80273610948675),(834,3547457),(835,51681006338074),(836,2028466291749516060052333485178886),(837,3318091),(838,14942313105852063088706),(839,711649014735487006),(840,15052993570294320398402),(843,8929187968521905569824),(844,1035908187906162790),(845,1089951383434608754),(846,132502963200081),(847,571983915489858026226276548746),(848,2842959),(849,1558295503815794719),(850,3514703),(851,3473502),(852,58829979664463),(855,1080944184179867760),(856,3383639),(858,15772278989),(860,3514711),(863,2842945),(864,132505178193967),(865,1094498968695120058),(866,3514715),(868,1116972981198831736),(869,11437373169657520209951),(870,1053922586415644778),(871,981901280959651996),(874,34156139369264188121284678),(875,209460723580960),(876,100949254004974105169363023),(879,14631379100),(882,1634868794391068720),(883,3416427),(884,3481963),(885,299616854498445912446888902690),(886,396364600662482975),(889,3022942),(890,122408203798455938494070850),(891,1058472916629209118),(892,114363102060679),(893,25503375468),(894,3449203),(897,129207783759947),(900,3449209),(901,11326598117525976858630),(903,132506856317129),(904,14161633480),(906,3121246),(909,1121528814071316649),(911,109416789780668749611425866),(912,14228742344),(913,1121528814205984976),(914,3113205),(915,1117026313418997970),(916,86441664338046867269173273),(917,74962293200719307437867208),(922,1414180314733232157),(923,544987235649716256),(939,3375212),(955,1612416766616059942),(969,1121514518809747640),(983,1094498968963268755),(984,544999332492083225),(986,819735405792378934),(988,837749804301860922),(989,16309305557),(991,927821796849270862),(993,14315123807345938333762),(995,981864992377716826),(997,21542895724),(999,98968060395688),(1001,954877484105007243),(1003,13960339661),(1005,1695949),(1007,3468397754109376413722),(1012,9187568551774012473544),(1013,51681006272538),(1014,116562192883912),(1015,12281397278),(1075,9150675058121249792105),(1083,133605361377478),(1084,21542936691),(1085,196819561537603),(1086,196819561537571),(1087,13893189833),(1088,8121114718),(1089,1035907085977903135),(1090,3383655),(1091,3383583),(1092,2629919),(1093,11843233051280771596310),(1094,16926990832651539952484374),(1095,1053929181807484958),(1096,10551947470165694996502),(1097,129206509478033),(1098,7933045807683017572498),(1099,252231819058348070),(1100,4464634540572849602592),(1101,1441214006923886609),(1102,1094503917638443206),(1103,3383599),(1104,4464634545523806421080),(1105,3383390),(1106,1666398390298755122),(1107,544999332895195192),(1108,2028448957264014187371642338213922),(1109,3481959),(1110,116012437070024),(1111,544992735825428536),(1112,9150666051479267770566),(1113,118211393175687),(1114,113813212455110),(1115,3383667),(1116,3547423),(1117,11142297321521979711530),(1118,9039999100585275711690),(1119,3506270),(1120,13960339527),(1121,118210788794503),(1122,120410416398475),(1123,1094477525801844870),(1124,13893157009),(1125,282280554095039643588122443794),(1126,1396182408629731366),(1127,716156463526002742),(1128,252227970566275110),(1129,508937547372904486),(1130,118211527385238),(1131,72846340956976084891861126),(1132,837771247731761298),(1133,2629947),(1134,132506990739663),(1135,508965588745044048),(1136,16174932128),(1137,963850593868234838),(1138,3121523),(1139,3481935),(1140,16174882976),(1141,3449143),(1142,3121473),(1143,7785021472),(1144,119861130018911),(1145,3383643),(1146,2842939),(1147,2580767),(1148,3121499),(1149,14698553551),(1150,1040449725382910154),(1151,3440734),(1152,133606435250389),(1153,13208990287230585585702),(1154,117661569892447),(1155,12765628834200219279389),(1156,3383607),(1157,544999332492279840),(1158,2029367054479845957654),(1159,2066283060625804623894),(1160,3449175),(1161,2810143),(1162,3088727),(1163,1117010367546572857),(1164,3416445),(1165,1094504467595583658),(1166,6308692000),(1167,3416411),(1168,3357699279667662995478),(1169,127008023118031),(1170,118211460325577),(1171,9187528005075795230806),(1172,963865988372881454),(1173,927837191353917486),(1174,663585),(1175,13577348635934797389872),(1176,8486484121853924925523),(1177,6308626464),(1178,1117012564959494239),(1179,13208413754460270542886),(1180,1117005967889727583),(1181,1117010365936238687),(1182,8633787858466026315806),(1183,8929278060856559296542),(1184,3481969),(1185,3383659),(1186,127007553347719),(1187,1414189110826229786),(1188,1703969),(1189,6494024117452704669832),(1190,118211460325511),(1191,833263249520951440),(1192,63778922627104),(1193,7785087008),(1194,8486484158686758821927),(1195,2629748),(1196,3121515),(1197,16616688732438838669006218255830958086),(1198,287236849347453308771902996502),(1199,63779392602162),(1200,544999333834850360),(1201,508965588073840688),(1202,1117012568180719711),(1203,2028404384168011861222355525255174),(1204,1116979576859156510),(1205,3416435),(1206,8486488679886424727686),(1207,136349642858551),(1208,265738769112760346),(1209,265743167159271450),(1210,9150422825756194070571),(1211,2028466290842674116885172300431366),(1212,132505379938511),(1213,13208332681418425950255),(1214,1414162721943052317),(1215,31435871654542306642878486),(1216,129207784136843),(1218,1441218404903419936),(1219,13872496541113814548536),(1220,3023169),(1221,13651108582383788974135),(1222,247725469443760150),(1223,31133455732197912253710374),(1224,1414193508872806426),(1225,132505044328583),(1226,13577348635934797389871),(1227,8892141388778314014750),(1228,14698537120),(1229,1058466323049865370),(1230,131953073455153),(1231,13872496536164938219545),(1232,131951059410991),(1233,25502294123),(1234,14698537162),(1235,127007553347785),(1236,15503843529),(1237,118211393167510),(1238,118211191832711),(1239,118211393192086),(1240,1094495120404332698),(1241,1657386792460615728),(1242,3449191),(1243,127008023109834),(1244,7933054829179212234954),(1245,14698578120),(1246,133605092679827),(1247,1085485721589465289),(1248,14698512584),(1249,9150670557827942711496),(1250,968389932388810902),(1251,136905439903956),(1252,1794248),(1253,13872496542762007986201),(1254,986406529854464201),(1255,7932816107608877383704),(1256,4746653365566915466453483746058440),(1257,136904701452405),(1258,16711065705),(1259,16711614569),(1260,14430150806),(1261,16174973137),(1262,981897980679020598),(1263,981897978665754648),(1264,1679520),(1265,119861130412127),(1266,136905573728361),(1267,1053959974374162527),(1268,963883579619401744),(1269,963883581632667694),(1270,1080981572138434655),(1271,175925618778137),(1272,132506856513737),(1273,8043744272225300602907),(1274,1121528814205984944),(1275,508965588342390826),(1276,508963937866457105),(1277,2454461274167221095462690596651042),(1278,3984978658963770269743),(1279,7637843847213575487627),(1280,133605361377430),(1281,133605831123122),(1282,133605831172309),(1283,1058466322915647686),(1284,819734300642893855),(1285,2842911),(1286,544998783139381304),(1287,9003105606939157643476),(1288,797232803033186448),(1289,132505111470256),(1290,127007620407335),(1291,1099011915513651410),(1292,157783878352922),(1293,132506856521936),(1294,2089261520731074994070952180129809),(1295,4169446097501641392207),(1296,1630365194696540234),(1297,7674741838960152158348),(1298,1121528813870252208),(1299,2629726),(1300,132505110650929),(1301,931027632500442595834974175257),(1302,1558295504352436253),(1303,86441664356061815668711446),(1304,13960339531),(1305,1099011914909311159),(1306,134156727762995),(1307,133604756594739),(1308,1292563883072307222),(1310,1121530463809020113),(1311,14698537165),(1312,3468397745861227175958),(1313,3407966),(1314,986403230916870298),(1315,7785513054),(1316,12618090908207934595091),(1317,10805477432),(1319,7248216112),(1320,16174932170),(1321,29922832695026112912244742),(1322,136905573720217),(1323,1035946125889749192),(1324,13959897233),(1325,1085496168627699916),(1327,940939013525358918276846411805),(1328,423369154989801494),(1329,4464535452035131523097),(1330,16174932166),(1331,113813011087441),(1332,113813010128967),(1333,136904768413865),(1334,15906537672),(1335,1896072624640639046),(1336,12765570287405265018909),(1337,13208413754460270772294),(1338,36574249204354882658869273),(1339,247725469242433558),(1340,1121529913046130869),(1341,119861130453138),(1342,73450914556265487358607560),(1343,8560329705974331457736),(1344,1040455772629491847),(1345,136905574195431),(1346,129206576603275),(1347,13892198475),(1348,129206845038792),(1349,175929980854297),(1350,132506923425997),(1351,3984920108318981578781),(1352,1121529914053157077),(1353,1094501717474189519),(1354,72846488431799447536992288),(1355,12507189738243388162054),(1356,12765628835850292420634),(1357,134156726722611),(1358,127006881423399),(1359,127000640020519),(1360,7584178270),(1361,1085484072456257681),(1362,1121528814071767248),(1363,279807395206457740615961870370),(1364,208923384217776),(1365,8670987648019868516461),(1366,208923384217649),(1367,1035946125621264467),(1368,97314900172832),(1369,131957167767754),(1370,8966198612941531087050),(1371,1080993118353457354),(1372,2271899778577775247328590166507564),(1373,299615645683329272013247643682),(1374,136905573720215),(1375,129207314800785),(1376,14429634643),(1377,16711614581),(1378,208928686153760),(1379,810742502403670154),(1380,4169432579003828797472),(1381,13208386729564038815782),(1382,423388398255071261),(1383,2007134),(1384,14429085767),(1385,856755460423944311859510370378),(1386,118211594150041),(1387,87971601760283),(1388,74962367014719950362837190),(1389,13355929156955920621615),(1390,1089990971021230278),(1391,1089998118048161993),(1392,1085494518957547718),(1393,8966203116541158547657),(1394,132505110683753),(1395,118211594166431),(1396,9187573052624927908041),(1397,132506990485703),(1398,132506990485680),(1399,118210788843673),(1400,133605092925590),(1401,175933739171872),(1402,9150679564477508780242),(1403,14351864145614947368966),(1404,968361891486449817),(1405,1094504467595583690),(1406,122105972343534686665277474),(1407,13355929156955920785479),(1408,1085496717980950733),(1409,13208837113166275862626),(1410,127008023134409),(1411,1711434386572714091),(1412,127008761258150),(1413,8966180598543021719758),(1414,127008022716551),(1415,968390481809039495),(1416,226503153811488),(1417,3416180),(1418,175929981542441),(1419,21476540593),(1420,15772377295),(1421,940931148387079206833329029154),(1422,36574175457914835509461026),(1423,3375220),(1424,13959594040),(1425,1657386792259280973),(1426,1089990971021205705),(1427,13208337187767973437478),(1428,14429085719),(1429,1657386792259280913),(1430,129207314841807),(1431,136901546647657),(1432,2150183021712667094620374800023562),(1433,118210788843655),(1434,8560329705972183711912),(1435,16712106041),(1436,27985322091),(1437,1085496717980852429),(1438,1121528814004502732),(1439,1121523315976560841),(1440,16712089832),(1441,136905439977703),(1442,136905439977673),(1443,1035946125621297352),(1445,515044718238032614434859466888),(1446,129207314809039),(1447,1085497818096500936),(1448,1044962122311327951),(1449,1058462474557808840),(1450,8670987639222433071242),(1451,1089990971021189321),(1452,1040445877025063113),(1453,25502359667),(1454,13208413748962376736809),(1455,282280554205729115229634494482),(1456,128107064975561),(1457,9150666051479267508390),(1458,13872496542763753201720),(1459,1121529913046376658),(1460,1121529913046393045),(1461,1094495119531794579),(1462,1085496168627699915),(1463,9187564044874373759177),(1464,9187564044874642219212),(1465,133605092409491),(1466,9187573055923731357870),(1467,837771247731761303),(1468,133606368133333),(1469,86441553801713007995387935),(1470,132505581248713),(1472,8707921672960638042284),(1473,132505044304017),(1474,134156727894067),(1475,1085496167017054313),(1476,4243016880121228558358),(1477,1044962121035997319),(1478,127008023109779),(1479,136904701190297),(1480,1040451924674609359),(1481,114363102470279),(1482,129207314800841),(1483,14228775072),(1484,9150688574425945243852),(1485,8080624277619236724887),(1486,1080993118353195178),(1487,1094492920844198035),(1488,118211392749703),(1489,1116992766971658265),(1490,819750794995089425),(1491,1094503917571096746),(1492,6308692016),(1493,70730204169238078947467402),(1494,9150639029324163661929),(1495,522467590057222173),(1496,1445717609974202416),(1497,927841582420713503),(1498,123615100291544634567647238),(1499,175929981050912),(1500,208928684548128),(1501,14315123789751940145186),(1502,1638557),(1503,175925417476121),(1504,14905419600110645796898),(1505,819734302320672799),(1506,819754099772031030),(1507,1049431082355728518),(1508,100067302621214),(1509,601707171482019217629267410998),(1510,1121529913046163637),(1511,11585037213481465929757),(1512,1040448076048335047),(1513,13651113095330338922551),(1514,1085481323207401670),(1515,12212194965348715659298),(1516,1657454962584191024),(1517,118210788909194),(1518,1052283189531956009201350492207),(1519,36574249303445074409701423),(1520,98416425255046),(1521,13651113095330339184727),(1522,8966135548799832473746),(1523,1094498968963571890),(1524,1094498968963571893),(1525,73450582456316567458594962),(1527,2029358041783033077782),(1528,8523413684433464967302),(1529,120410885242908),(1531,1441214006923829265),(1532,1630427866859126826),(1533,927840490828922958),(1534,1040455773166624934),(1535,1040449725651321031),(1536,69823804979453883109982342),(1537,1058470171944542378),(1538,129206173646957),(1539,34154183757651457591156758),(1540,423364756406353958),(1541,11437499272096421175334),(1542,127008023109782),(1543,120410953310406),(1544,128107534688406),(1545,124806650757288),(1546,11584821018158692687911),(1547,1067464173972308107),(1548,175925014822929),(1549,129206173147179),(1550,6641602578041531351174),(1551,1121528813870399654),(1552,1414162722278776874),(1553,3209981193195796766737),(1554,9187582063673077448904),(1555,14027448477),(1556,13892845725),(1557,1099011914909573335),(1558,133605361377415),(1559,13892845713),(1560,136903225057464),(1561,7932924197298468274200),(1562,1878064824006230066),(1563,1094472572294881306),(1564,7600770183740147687454),(1565,1040418382992457758),(1566,11437499272096421175318),(1567,8486430115490425069607),(1568,13651694059682874056786),(1569,127008291553487),(1570,136905372401833),(1571,981870484633411611),(1572,75264524642109965081100456),(1573,963853886832238615),(1574,14430126103),(1575,711654509138894875),(1576,113260301639771),(1577,6862891406993494630427),(1578,7896044219949998620695),(1579,963870386016215063),(1580,1035926881885814886),(1581,9150620988537844391975),(1582,1116979578671136815),(1583,1085495067438088337),(1584,1094502817254269129),(1585,1094495120404390089),(1586,1094502817254269082),(1587,11437373169657520111647),(1588,86441664356074460052430873),(1589,175929444130848),(1590,175925551685657),(1591,11437247068317056942099),(1592,11437247068317056983059),(1594,9187311814154826997899),(1595,1292583126337576989),(1596,136901546991769),(1597,13355951674954057474095),(1598,837769598330101899),(1599,1035914785915191329),(1600,118211594313875),(1601,13959946393),(1602,963857191340261423),(1603,963857187447889967),(1605,916148776979019541474863177783),(1606,1067482319538487503),(1607,1914089222441812010),(1609,1085496717511090321),(1610,1950089428668399654),(1611,120410483581067),(1612,963137300016918435382201303046),(1613,11879039008),(1614,132506923524303),(1617,132506990280849),(1618,1067482318263410859),(1619,136905573703833),(1620,8892393610699619352592),(1621,8892294510612599980048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc47881410d0d 0x109464140578f3e 0x16fc501845c811f 0x17f42a384ae82ef) (w 0x6e1a9801a82f7 0x199211cca9113b5 0x136a332c919123e 0x36c30046ab885a)) (q (w 0x260e11182748e2f 0xd6c18185e9122d 0xcd4337867d0e26 0x15c26087810256) (w 0x203c3cf801b053e 0xd7200dc79f0c92 0xd4c00d405784ee 0xc0c2f889168037))) (q (q (w 0x16ae2e085aa9477 0x17d2526c5350a2d 0x2a4428b4a5d924e 0x249e4218847124e) (w 0x246c12985630df5 0x2dfe00d83549693 0x14a23bbc3750eed 0x14a627e85010746)) (q (w 0x19ac1538c710d0d 0x1e44b34bed8bfe 0xc24182822b044a 0x17fc32b8ba904d6) (w 0xd625fac1dd17da 0xb841354c7184fe 0xc6c2ff86571752 0x2fc43dd8bd098e7)))) (q (q (q (w 0x1a5a5e8c4e71676 0x109442589171292 0x1b442718b5c8d2f 0x54300860b0c0e) (w 0x9ac175822b044a 0xa9c44f8909110a 0x225c33e82a90542 0x136a644c1dd06b2)) (q (w 0x327e0d18c91886e 0x9f44238ca18e82 0x10944a24cad84fe 0x2f9234bc69717a2) (w 0x140038b55096a 0x127600d84e7093a 0x24c369822b0c19 0x2644270833303b6))) (q (q (w 0x322c1548c0b187a 0x2f463e088211092 0x2ea434b849d13c5 0x19bc45b8bd11086) (w 0x32241ac867d1212 0x21043e08b7f195a 0x212c48b85431042 0x203c3fd801b0fca)) (q (w 0x2d8c0e5807e893b 0x9ac19981d1053e 0x162c2888b348d2f 0x246c5ce85630392) (w 0x127442386970446 0x22dc4a08bd109ce 0x210c44f89090cde 0xd64644867d0d06))))) (q (q (q (q (w 0x21044108543195a 0x2dfc3f287fb0f82 0x245c425880f0036 0x234413e8ca0893b) (w 0x8b40ee88d3108e 0x73c56d4697908a 0x182c30386d10ad6 0x308415482a70c02)) (q (w 0x19bc4a181e70666 0x234433e81db03a6 0x32b40f3c22d06b2 0x245c24e88450d2e) (w 0x1fec3e088411042 0x203c00d8b7f0fca 0x14741fc8382893b 0x1a5427184fd0a02))) (q (q (w 0x182c30686070da2 0x221417580150c02 0xaa415082a71212 0x225c33e822b044a) (w 0x7745d4835911a2 0x182c03287408543 0x89441781c3185e 0x2fb46398bf50456)) (q (w 0x7743e088411042 0x194448c85e880cb 0x12f44f143f984d6 0x68426d808f13b6) (w 0x11c44f289f88a3b 0x30a432987410f02 0xdca328c40b185e 0x19444f184bd1862)))) (q (q (q (w 0x136c032851d108e 0xc2c3b181a113c2 0xa841818309060a 0x150c3e088411042) (w 0x14cc3364065995a 0x94c28482490b9e 0x212430584e70386 0x76c0e982a9054e)) (q (w 0x308419b803903a2 0x210441088d10666 0x19f433787fb0f82 0x139c5a4424986b2) (w 0x13842e385a88543 0x183430586d30386 0x30f40ed81d30126 0x21244c882a91816))) (q (q (w 0x88c11582250542 0x19bc45b89190492 0xd6433e867f1212 0x1fec3e088411042) (w 0x1d8a049c8430a86 0x926181830b18f2 0x1fec65680650126 0x234418183f880cb)) (q (w 0x77412481e68127 0x21141168cad0126 0x20845bf849d00ca 0x1f943fd87c11082) (w 0x326200dc80f0036 0x24e30380658272 0xc6a0f3c0d50e2d 0xc0c1744249845a)))))) (q (q (q (q (q (w 0x2c6441742a1818a 0x182a1fcc7e500f6 0x9aa24ec07500de 0x68c26d451d844a) (w 0x194662b879e8a67 0x6a34bc4250b31 0xd4400d4717869e 0x23461a8879e912f)) (q (w 0x157244bc8970f3d 0x24ca469c25504b6 0x2796423891784fe 0x165c2cc857b1679) (w 0x15ec2178aa28af7 0x2a8e1168332885f 0xcdc199809916bd 0x6c1a787e49693))) (q (q (w 0x2ea626f85ac96ff 0x19f418b866f1691 0x706116835d0382 0x10d629684350b31) (w 0x203c3c0812b11a1 0x1b9c2a74bd18036 0x14a25f6c4df1486 0x2fd630786e38dc6)) (q (w 0x8b413186eb09f9 0x14442fc85c31692 0x10dc2cb85990ac6 0x26d41ad88470e82) (w 0x9fc13e827b04f2 0x19f4389861904ee 0x228c2ff893311fe 0xb7c3e088411086)))) (q (q (q (w 0x98e425880f0036 0x197c2aa83150561 0x25424e8223053e 0x5044488337066a) (w 0x155633788870b3a 0x20842aa83f9107d 0x98416f880f0f82 0xfe600d83510f3e)) (q (w 0x10d43dd8b4f0b2d 0x306413b8741086e 0x139c1fc867d06ba 0xfe6131884b13ca) (w 0x70413b827d1951 0x210441085630ad6 0x203c00d82df0f82 0x1c4c2928ada8383))) (q (q (w 0x19bc13d82790dd2 0x8b419b89710cea 0x20fc26287808a4b 0xd443cf81410256) (w 0x211c4f881c10a4a 0x16741fc8845122e 0x203c00d87c11082 0x2dfc13184f71096)) (q (w 0x9f465585f884c7 0x228c499871304ee 0x98c2878917108e 0x23c2131cb7f1096) (w 0xd443398905134a 0x1c9a1fcc2630036 0x23c452887bb096a 0x13a400d8351120a))))) (q (q (q (q (w 0xd744c489948aab 0x1554423827f0aca 0x98c5bf884b1086 0x1e7a2aac3f9108a) (w 0x14940bec35102fa 0x6c3e088410382 0x25c20e0c80f0b3a 0x704423827f02fa)) (q (w 0x2114116855509ee 0x212c407801b07f2 0x23c20bec26316fe 0x29643b141c186a2) (w 0x211c3a08319086e 0x21e45ef8c1906b6 0x2724478452589be 0x210c00d89f106a2))) (q (q (w 0x21241fc88450a4a 0x212c5bf826302fa 0x15943e5835c84c7 0x2114131884704fe) (w 0x2dfc0be850f07f2 0x6a426d417d9096 0xd721fcc42704c7 0x1f7c363868504ca)) (q (w 0xf3441f81410d46 0x321a292ca51076e 0x1c5c3f2801b06a2 0x1f944078525105e) (w 0x6c1a8879f0e2e 0x149638b87e513ca 0x2f422aac19d1851 0x27542fc46758982)))) (q (q (q (w 0x15742b1858b0dd7 0x1a0c11189191282 0x9fc1ae89710cfe 0x23c433a8a51108e) (w 0x14941a88673120a 0x5f440787170fca 0x10dc55445258036 0x9f438988470e82)) (q (w 0x25c4337827704fe 0x8b44688141066e 0x203c41f87170fca 0x19ce29288450036) (w 0x19bc19b812b17e5 0x10bc3364675845a 0x1c6c2748a790f76 0x1d04493884709ee))) (q (q (w 0xd7460c827704fe 0x203c00d86750cfa 0x19b6292884502fa 0x165c26f856313f9) (w 0xc0c423843714ba 0xd6c13b827f0e82 0x2124513835d1832 0x1494422817d101e)) (q (w 0x19d433688d08ceb 0x19b600d867316fe 0x211422289a3108d 0x15ea339c67f1232) (w 0x27cc4b8457b897a 0x23c44f18cad0aaa 0x211411686730ceb 0x28fc2be4673920a))))))) (q (q (q (q (q (q (w 0x211c21b85970af6 0x306413b827f0e82 0x19d4482867306ba 0x1f941a88845045a) (w 0x5f4292866d0e2e 0x2f020bec01b101e 0xaf43d74525893a 0x15f61a889048af7)) (q (w 0x5f60be8649112d 0x19b626389db09b5 0x1de2339c5c30f19 0x1c2c1594675861a) (w 0x1c5e13e89848e17 0x1d061b083650919 0x1c2e0d980990e15 0x1d8e184828706bd))) (q (q (w 0x1ebe06f8a3909c9 0x25ea3e0c07b106d 0xc1430347cb86fa 0x16cc2da82528fcb) (w 0x16d6034874a8b67 0x20f2407c43f1459 0xa5c2cc487980f6 0x1e5a44bc4290a6e)) (q (w 0x2e8c3ad48d19766 0x34c3a9492792de 0x59a4c2c47718ae 0x3456341678476) (w 0x1bce379858e9313 0x27560ee837d0415 0x1ce24f2c06d0e85 0x9f44f9c74f061a)))) (q (q (q (w 0x1ea24fec35d06b6 0x4b44294a3980f6 0x1aa44134a5d8f16 0x1e6253cc3651046) (w 0x1cea554c80d00f6 0xa7c3434ac780d2 0x20c409b877e95b7 0x24cc13287ea969f)) (q (w 0xc3448e4b7f8282 0x2ece3d687971747 0x1ff25e8c52b0be9 0x1f3a41fc83f01be) (w 0x5043fa4bdf85ae 0x25d64ba886e97e7 0x38a639c52f0b31 0x9fc39b40e38c46))) (q (q (w 0x31e615486868c47 0x1a3a643c4dd0a01 0x173c2f840e781ce 0x7745934325864a) (w 0x11ce239811e964f 0x182a644c37d0a01 0x159441c4c8b8076 0x19d43c74c99906e)) (q (w 0x1fe4186883c8ceb 0x32a633188029943 0x22a2655c06d0e5d 0x22a63e8885d1052) (w 0x32b60a181450c15 0x86610c82551311 0x1e9a657c1dd1595 0x1ec3d24cb180f6))))) (q (q (q (q (w 0x32d603d87a09967 0x32de3e7800f02ed 0x207265cccb51061 0x32ee40a881916ca) (w 0x5da65eca391071 0x4ac4a34cbf8f9e 0x251e40e878f0f5a 0x330640c822d10d5)) (q (w 0x330e39d812b0e5d 0x32fa2dac5b50f51 0x1f1a65fc00f1826 0x3e007800d0012) (w 0x20d2662cc990bf9 0x50439d4cc780f6 0x33260bf80690e86 0x21c24a3c94710dd))) (q (q (w 0x2e6c47e4ccb941a 0x22c41c7861b15be 0x22c65b1839116a2 0x307256fcccb10e5) (w 0x22ba004c00d0012 0xb5c1634b638a26 0x2e6e01281fa858f 0x1d3a379c5130de5)) (q (w 0x1e0a60ec83d00d6 0x291a665ca2f1122 0x6e42b04ccd8aca 0x33464d18852999f) (w 0x2f1a025c04b0c05 0x97c1f8421f843e 0x273e07789ce87e3 0x149a4c2c2df1309)))) (q (q (q (w 0x6c41184527899e 0x2ae62798ab88463 0x1912526c36f1499 0x6cc4ad4bc7834a) (w 0x275626989d492b7 0x10ba54cc4cf1531 0x95c4c4442f852a 0x30e661c87a499a7)) (q (w 0x33563a784a30e59 0x28ba66bc06b0ec1 0x62c3c54cd9819e 0x1d04410418b8f52) (w 0x337612e8b9c99b7 0x337e42284a30ed5 0x33863c38137109d 0x338e4578a0d10cd))) (q (q (w 0x1db43d48cd90f15 0x2b7e6718ade99b3 0x33664238cd91031 0x5a220ac4150d19) (w 0x62c3b64ce3869e 0x102c64b86cc8317 0x4442c785651932 0x1052088c513125e)) (q (w 0x10e426d44138826 0x325e035874a882b 0x23cc19a8a9b14e1 0x318c26d466f8cde) (w 0x115452b4a9b8dbe 0x339e55385f699cb 0x2ff460682131161 0x276421648b196a2)))))) (q (q (q (q (q (w 0x2c16582837293b3 0x29925a8c8790f59 0x1ac39d4ce98722 0x313c62387a099d7) (w 0x2e760dc8b9c99db 0x9aa677c0f90c7d 0x11c42dd4cf184fe 0x136026840499e7)) (q (w 0x180a67ac3510f51 0x3b40734cf7879a 0x3b6327835c81cf 0x322a327c3511471) (w 0x1fca645c1c3002a 0x1a842934cf9869e 0x33e603d8cf88d43 0x289c1964cfb907a))) (q (q (w 0x289e21f8ba8865b 0x6f40e381bb00fd 0x299e1db8a668377 0x48a0fdc57903f5) (w 0x92c46543ad875a 0x333e1e68cce9753 0x2e0a67ec4291509 0x26c43014cff86ea)) (q (w 0x3e45004603879e 0x340e1a4817c9a03 0x1a0c48c86eb17b9 0x9fc2b2835d0cfe) (w 0x1e9c3d4893f0dd7 0x137c3754d058f4a 0x210c42388451092 0x2112375cd0509aa)))) (q (q (q (w 0x1b92422c7a709aa 0x26ea372cc7b0aca 0x125424b844b071a 0x135c41849bb81fe) (w 0xd44628cc510f42 0x194c5c9837298f7 0xd444828a3f097a 0x341e07f8ba09a0b)) (q (w 0x8c24b844b161d 0x1e9426b8834961f 0x342e0c887609a13 0x20e24ddc9bb1a09) (w 0x2f2682c7a909ae 0x135c3b04d0d8352 0x1b43f94d0f8ea6 0x702688c74f107a))) (q (q (w 0x13443d24d139376 0x2e846284d15909e 0x26ee68980ff1376 0x344e42784cf1069) (w 0x20e24ddc3511375 0x1d0a68bc853099e 0x133c0b04d19899e 0x12c30141618ace)) (q (w 0x13544b6868e8097 0x15ec4dd834902fa 0x180e2be835109d2 0x15f430189bb19ed) (w 0x25b617e85be8c07 0x346e22a849508aa 0x347634784d70f7d 0x319450285f50e4d))))) (q (q (q (q (w 0x1e4c5cc4d1f88aa 0xbf417b855d0b76 0xf4c02484bd06e6 0x12fc4de8495037a) (w 0x180c22a8d1b09d2 0x13443e346039376 0x13443d447c78d1e 0x13443ca4b9990a6)) (q (w 0x194c1ff47958fce 0x1134247816a9a37 0x1d9426887529a43 0x3144690896c9a47) (w 0x25b630181c101fa 0x346e226848f1a35 0x2b2628983191591 0x16ec23886531509))) (q (q (w 0x13a41e88d1b05fa 0x3e43e38c5112da 0x180c0e080fd1376 0x34962e6861292db) (w 0x26f43e3844d0fa5 0x7044b689ab1376 0x7044b684950c06 0x2bc432947d38c06)) (q (w 0x7044b687d31a4f 0x180c63d83510c06 0x238c26a868e8383 0x210c26a87a48c07) (w 0x211c26a87a88fa7 0x24ec28986e49087 0x1baa372c92904fe 0x24fc37289990312)))) (q (q (q (w 0x5f449484d50fde 0x7044828349069e 0x211442187d311e2 0x23c40e084eb0cb2) (w 0x117c25d46e5920a 0x26ac227849488bf 0x29cc56881de889f 0x137c3898885116e)) (q (w 0x238e2b285c30bf2 0x1b364dd86cd0d5e 0x1fa41d5841f0539 0x1b3436484bd1682) (w 0x26ec34d86991a3a 0x1b9467786e50382 0x214426887a6853b 0x3e43ed844e8d37))) (q (q (w 0xa7462889bb0f8e 0x333c68e429d8dca 0x70427589bb19de 0x113a366c29d0dca) (w 0x31443e380f90d6a 0x1b944dd829d0d9a 0x1b9432989b8853b 0x12f425f829d079e)) (q (w 0x1b3626b883a8d6b 0x1f1e3d384d7106d 0x295a366c6cd0f55 0x31042f847db8896) (w 0x24ac5ee82f70dfe 0x70436684df1a0a 0x77a37fcd090f8e 0x13a3f4c5f711ca)))))))) (q (q (q (q (q (q (q (w 0x31d40068055046e 0x1fa42e085f1035a 0xe9c25a80f50dfe 0x304429d84db0876) (w 0x2d042af85110cb6 0x12fc1b984c10aca 0x238c49c84bd053a 0x34143e381c10d9a)) (q (w 0x3635a86e51a12 0x2aca02ac31912a5 0x13ac006823787a6 0x47a006c29d0382) (w 0x13443d543a788de 0x238c49a46b590aa 0x1ad45cc8d150dca 0x1bfe006869b0382))) (q (q (w 0x1bfc472cc250c25 0x343728c5116ae 0x305c2bf46e58382 0x2a144c085570832) (w 0x3462886e507a2 0x360e084eb053a 0x1d8201bc0370ec1 0x134c41e41c189a6)) (q (w 0x32372c84b053b 0xdc41e400d86a2 0x10e201bc4d3106a 0x1c3c1b946ff8abe) (w 0x23c421283c3097a 0x23c400689bb19ee 0x26fc1c28c0e8787 0x3425f84bd06e6)))) (q (q (q (w 0x3484248484b8786 0x270c1f7872a9257 0x12524b6c407070a 0x26e62358471157a) (w 0x25b44dc87d716e1 0x2af600683c3084a 0x2d5c07c83d10375 0x348a07cc9ab137e)) (q (w 0x12541ad80f50632 0xdcc38e846b0d0a 0x270c2b185750bfa 0x624212893501f2) (w 0xf0c42589bb11c2 0x1fb207ccabd001a 0x3e44dc81bb924a 0x3e61e1800d084a))) (q (q (w 0x3e21e1c53f0809 0x22b424a40f986a2 0x1d842e187b08a7f 0x5f4269883b107a) (w 0x1ec648281890342 0x1ec40be84a30539 0x24140d0817d0382 0xa7607c857c8383)) (q (w 0x1e4c2e080551271 0xbf417b8d0f0b76 0xa7422a849501ea 0xc0217bc0f918a2) (w 0x15dc4a783ad05aa 0x304457588d714b6 0x188407a81ab092e 0x170c1a781fb00aa))))) (q (q (q (q (w 0xbdc3668b451272 0xdcc00684db0312 0x26ec14e84bd097e 0x7ee07c8c510982) (w 0xb5640684cf1021 0x276a0fdc35103f5 0xa7407c8c510fb6 0xd4400681fb0862)) (q (w 0x241462188f0801b 0x246466240f9801a 0x27a418c889b0cfe 0x6240d081a30ec2) (w 0x3e20fdc4d313da 0x6f45fe40f986a2 0xa761c88b8d17b6 0xbde07c89230019))) (q (q (w 0xeb640684d70f31 0x170c26d818900a9 0x21dc07a86cd1a1e 0x12f41b9838b092e) (w 0x3e40068939097e 0x2d022bec35105ee 0xdcc1c5853110ee 0x342be84bf097a)) (q (w 0x133c3f340f981f2 0x346439f457d8fc6 0xbdc07c8c7a8f63 0x1dfc267878281f3) (w 0xebc086850c85ef 0x12fc25e83730716 0x3e4006890518a2 0x186c47d836a8fc7)))) (q (q (q (w 0xdae07c800d171a 0xdac425c8fb11e1 0x194a1b5c7e301f2 0x3e43f1800d1526) (w 0x3e43f1884b06d6 0x135c3fc400d86a2 0x142a07cc00d0f2e 0xc3407c436b8a22)) (q (w 0x142e06282e889af 0x1f8e18681dd121d 0x343cb84d50ff5 0x226e26a87aa9097) (w 0x20143ad8ac91001 0x170c44d49b9801a 0x1bac494489b8a1e 0x13443fe46eb8696))) (q (q (w 0xa72494c00d0f2e 0x26ee47e83d1129a 0x134640884d10f31 0x134255ec30d1251) (w 0x7743ca8ad18696 0x23064608a72971b 0x1942425c30d1095 0x1fa46844651930a)) (q (w 0x10ec2e085310aca 0x1e4c2f885f51a0a 0x1b3426b8939168a 0xdac2f34bdd8606) (w 0x1c64335870905d6 0x125c58380c50e3a 0x3e44f8838b1a0a 0x296a1b5c5c30f8e)))))) (q (q (q (q (q (w 0x179a607c4bf0cb6 0x77c45b8705170e 0x238c6828c0f0876 0x1f1c68485c3097e) (w 0x12fc25e837306d6 0x2e1e13b8a4e83bf 0xca40e6805b0116 0x130425f800d035a)) (q (w 0x17c408b8101000a 0x10ec22b87e90b82 0xecc29d85651a12 0x3414298865b1822) (w 0x77c49c8b45138e 0x13b4366800d09b6 0x12f41b987c717ba 0x13ac559405b897e))) (q (q (w 0x17d425a853103bf 0x135c49c8b450f26 0x16c25e84bf06e6 0x740fb43b38606) (w 0x14341da857904e2 0x179a0fbc52d0b32 0x19ac38282eb153a 0x13742d38701116e)) (q (w 0x12d406281f71566 0xe2c24884970876 0x1b5c2fb45a7801a 0x2bac46b856304ee) (w 0x62424880230cb6 0x144457985988047 0x1c6434287090bce 0x155c2b185f70e3a)))) (q (q (q (w 0x136c0c48023096a 0x12f41b985c30b4e 0x43a011c0f9097e 0x30f44bf83ad0696) (w 0x125424880c506ea 0x19ac07c8ab3096a 0x341428985e70e1a 0x169c68484eb0046)) (q (w 0x12f425f837301f2 0x1b342e183b300b6 0x13ac25a8ab28047 0x2d144e385310cb6) (w 0x12fc1b980231272 0xdca011c05b097a 0x8c25e84bf139a 0x1e4c08b88948047))) (q (q (w 0x345f38727014e 0x12fc1b98a9b092a 0x16e2608455097a 0x17d449c84d7149d) (w 0x26c40528895022e 0x16642b1855104ee 0x318424a800d15d6 0x16c27484c11536)) (q (w 0x12fc1b988770716 0xeb60118455097a 0x1c141748a370bcd 0x29cc36d88850cd6) (w 0xece07c84d70a26 0xc0c26bc5c112a5 0x1e4c36bc5ed0b4f 0xeb468283b31272))))) (q (q (q (q (w 0x2a6c0c4805b09ba 0x318424a80c50982 0x21dc1c58d0906ea 0x115425e84bf06e6) (w 0xf2c1b9405b8046 0x12f425f802300b6 0x1b34276836a8047 0x74426e895c80b7)) (q (w 0x3e402d850d1566 0x1b342e184910876 0x238c55987c680b7 0xc3402d8d0909d6) (w 0x12440628939096a 0x3e436688d50abe 0xea41d789db1a0a 0x8c25e84bf06e6))) (q (q (w 0xdca02dc02311f6 0x12fc011805b18c6 0x212c4a94023897a 0x226c48288e10312) (w 0x8c425405b8046 0x2114064870681f3 0x13ac28986590bce 0x210c44d89050fa6)) (q (w 0x14444b040c98046 0x13b442285070aca 0x3e40648387140e 0x23ec44d805b1086) (w 0x12f425f8373120a 0x135400d405b8046 0xedc51086eb127e 0x210c29d800d0a7a)))) (q (q (q (w 0x1f4c26d8189168a 0xeac50388450a62 0xdcc02d893b138e 0x241447d84bd097e) (w 0x250c3ab40c98046 0x281c42285650192 0x241447d89c70756 0x16c49d8b451086)) (q (w 0x8c25e84bf06e6 0x1c9c25a866080b7 0x27c452d84e90756 0x23ec5a684bd097e) (w 0x12f425f8373120a 0x1852064c02300b6 0xedc25a872709ba 0x241447d838707fe))) (q (q (w 0x16c25e84bf06e6 0x8c06488430aca 0xe2402586028193 0x12f425f8373120a) (w 0x116c200802300b6 0x3242748727096a 0x241447d84bd108a 0x12f4596802300b6)) (q (w 0xca2025c023120a 0x17b416d811b0436 0xe1c29883b50bea 0x254202dc4db001a) (w 0x17d42f683030b82 0x23ec02584db0312 0x101a064c023120a 0x3241d580f991f6))))))) (q (q (q (q (q (q (w 0x24145b888430aca 0x12fc1b9804b108a 0x17d2064c023097a 0x32450383ab0dae) (w 0xdcc02584db0312 0x12f4011890511f6 0x248c4b64023897e 0x8c62888f1084a)) (q (w 0x22c44718d148097 0x1a6c276804b1732 0x23c462886b5126a 0x23f44e140c98046) (w 0x2e3208dc3e707de 0x1c7433582eb187a 0x270c06285630bee 0x26ec24a8abd1a2a))) (q (q (w 0x109408d837308d6 0x24d42e1892911e2 0x2aca10dc02318a2 0x30f4568436b87ce) (w 0x25fc38687950cd6 0x8c4948abd0bce 0x125424880c506ea 0x144c1b5837308d6)) (q (w 0x170c4dd8d1509d6 0x32410d8b99126a 0x1ad44788c5116ae 0xff40ef436b8046) (w 0x194c23584910c36 0x2d5c064821b06d6 0x8c35a8c5111e2 0x170445685b68193)))) (q (q (q (w 0x1a6c2b28abd12c2 0x248c68a851309d2 0x2e644788c510192 0x249401189350096) (w 0x12e0118c5111e2 0x194c226861b16f1 0x23c40648c510096 0x7743ca404b8046)) (q (w 0xdcc64687ba8437 0x12c4dd811b1386 0x8c4788c510192 0x1c9c3888ab28237) (w 0x27ec4c3436b8f76 0x21ec5398b5d0bfa 0x221448c870910fa 0xd6c33e867f0d02))) (q (q (w 0x144c1b584dd12a6 0x26ec68a811b1732 0x24d44948189157a 0x314402588f10192) (w 0x26aa08dc4db0046 0x32408d83851256 0x46e0118c5111e2 0x157417682410435)) (q (w 0x1b5436d85630cd6 0xa7c5f0851314e6 0x16ec68a837507fa 0x31426e84e70922) (w 0x2e641b5844d08e2 0x107c3298d27135a 0x46c2058419084a 0x23c449a80c90096))))) (q (q (q (q (w 0x12e011892918a2 0x17c4064c4710fd9 0x8c0258c510606 0xbac062853e8237) (w 0x77427e86db0cd6 0x8c478892918a2 0x3144428b028437 0x13441ad8b890cfa)) (q (w 0x46c10d87950696 0x137c26d81891252 0x144434d8d150d6a 0x314402589231682) (w 0x1fb208dc02311e2 0x248c274811b0f76 0x46e01188f118a2 0xdcc1f383ef0aad))) (q (q (w 0xdd44bf421b88e2 0x11ac24a8491018a 0x17c418187d706e6 0x345449487950436) (w 0x314408d89bb09d6 0x23c40258b410a22 0xa4c5a5421b8046 0x87c00581ad0652)) (q (w 0x12542f881170202 0x1f5c1b9846b08e2 0x345a085370436 0x31444a68bbd09b6) (w 0x45e01188f10096 0xdd4181829f131d 0x12442f885bb09ba 0xdcc22684710f76)))) (q (q (q (w 0x24a43ca81dd0fae 0x314402589bb1a2a 0x46c08b802311e2 0x17c45bb85ba8437) (w 0xdcc2268471092a 0x45c10d87d70696 0x23c4628804b001a 0x32430941178046)) (q (w 0x314408d89bb022e 0x326025802311e2 0x40208bc1a70dbd 0x2e7c4d58117129a) (w 0x3426d80c916ae 0x32601188f118a2 0x11ac238861b0c25 0x46e212841f0ca6))) (q (q (w 0x23c4628804b0192 0x2e9439c40238046 0x8c0d1800d0ff2 0x3261a9857c8097) (w 0x214210dc1990e59 0x32642b28389899e 0x29e440f43ad9a2e 0xe261c488368767)) (q (w 0x344a1dac4e71709 0x8345ae81d1096e 0x7fc01584e30a82 0x12942098aa70da2) (w 0x1ef455d85eb13f2 0x344ee830d103e 0x159427987090516 0x17242ce83ad1a2e)))))) (q (q (q (q (q (w 0x2aea0ffc9650b96 0x133c59588230f8a 0x25942e485cb03fe 0x151c25841ff9a2e) (w 0x1445a78973088e 0x13d44188837101a 0x18a433e88f312a6 0xd6c33f89190bfa)) (q (w 0x4cc300405185ee 0xa3c00780b3025e 0x8340e981d702be 0x20442b581c30056) (w 0x14426787c510a2 0x344ee87c30d1a 0x254c27a86810766 0x19fc48c85fd075a))) (q (q (w 0x7c413b82f706b6 0x270c2cb834d0a5e 0x1ec419584770b26 0x172c2e485c30346) (w 0x15a41d6856302c2 0x19fc48c85fd0712 0x68431084a506b6 0x2ef44a985dd0046)) (q (w 0x277418684db0312 0x2a544e48965001a 0x24642fe8563075a 0x136c0c4835b0cfe) (w 0x259400689dd061a 0x270c0ff400f9392 0x25042fe85631616 0x1a0434188851232)))) (q (q (q (w 0x18843d8867d0cfe 0x6840d1835b12a6 0xc3401184db0312 0xbdc4b2800d13ba) (w 0x3e00789c9177a 0xc3400781611641 0x344e489dd12ca 0xae0fd8022801f)) (q (w 0x278a028c28b006d 0xed2007c00f1392 0x242c4c680370b82 0x27a406984a30516) (w 0x6240d081a30ec2 0xde18684d30046 0x2ce0cb819b0e5d 0x684097c92706b5))) (q (q (w 0x8c00681890267 0x75e1a9802283a7 0x15c42eb846910d9 0x7ee4a986730b86) (w 0x8c0ffc0f716e5 0x1d2c0cc81fa841b 0x86c3a843b38f16 0x1d2c0cd876c8437)) (q (w 0x8c57384da876b 0x111e2b889528827 0x3c209c8ad0825 0x8c07b844e801f) (w 0x7160e28b9c88d3 0xa4258c34d0035 0x2724011800d001e 0x134600684b0801f))))) (q (q (q (q (w 0x125a26ac0290046 0x14ee011838b0306 0x207c3de8a1d1019 0x15f424b837500da) (w 0x27741a683530306 0x68c3d889e3001a 0x133c42a453d8046 0x14f468944cf9076)) (q (w 0x136c4ef853b0a7f 0x3c4f180231906 0xa4268800f124a 0x316c48744d18046) (w 0x150600688090fe6 0x10442a3c28b0cc5 0x1d1c43288630ae3 0x175c2fd457d906a))) (q (q (w 0x1a0c48c89410222 0x1d3a088c35f0cfe 0x60c60845dd888e 0x44230ac0230c07) (w 0x1254587844708ae 0x15f4688899d1a3e 0xdb41a981810306 0x68449381a30312)) (q (w 0x286c274800d0046 0x8c0d0832b0c2a 0x3c268853b001a 0x158c5c385988223) (w 0x12d427585571566 0x18540c184951402 0x3401181a1124e 0x1344088800f0a76)))) (q (q (q (w 0x6061c684928223 0x712223c28b1591 0x44426d41c5837a 0x1f8c4f888348223) (w 0x134c01580d304fa 0xd4c00d804b13d6 0x27a40c4800d069a 0x1b9400780230346)) (q (w 0x8c0d086210222 0x2a542b18a4e8057 0x6c4f584a304fa 0x8c006834d06a6) (w 0x68c4f481890dca 0x1884088800d124e 0x1fe2025c0230342 0xd3400d84d3006e))) (q (q (w 0x1b94006804b13da 0xae01581110046 0x8c015834d0381 0x134c3bf402b8222) (w 0x2ce433f40378f02 0x2124269883a8097 0x7061a680228223 0x2494015c02b09b5)) (q (w 0x2d342684493801e 0x269c007453b8056 0x12d443f457d8056 0x15f4274836f0e4e) (w 0x14ec268802b001e 0xac387800e8a77 0x1c24433899e801f 0x1a042e1850f0bae))))))))) (q (q (q (q (q (q (q (q (w 0x249c0c4835b12a6 0x143e00680230342 0x21bc439804b03a5 0x15f45a6800f0a1e) (w 0x124c01584d10c42 0x136c29d80230342 0x2a0c58583ac801f 0x24642fe853f0ac6)) (q (w 0x254c2e0835b0cfe 0x6844ef830b0312 0x3c011800d13ba 0x254c4e98c3e8057) (w 0x9f43fc830b1846 0x27a400d89eb09a6 0x12f431083731402 0x6840c4800d097e))) (q (q (w 0x60c1a9834d0346 0xae015800f0046 0x1fe2025cbff10ed 0x74e00687fb09a6) (w 0x11342f888d90b79 0x67400686cf0b9a 0x248c274820d0046 0x26ba249c00f0056)) (q (w 0x7140de81831676 0x25340e08493150a 0x836106802b0046 0x124e01183931665) (w 0x8c006820d0961 0xc0c525420d8052 0xeac2db85f50b82 0x21fc20384e9096a)))) (q (q (q (w 0x3c5a689c900b6 0x2b72015c02b041a 0x137c27d846b06ea 0xeb45a18d1314ae) (w 0x2d0428884cf0712 0x140c24b405b93c6 0xd4c0c18d131702 0x18844f1853d069a)) (q (w 0x73402d80230342 0x8742fe83290ac6 0x170444289190be2 0xd6c4a9867d0cfe) (w 0x6740c486df1682 0x188400689dd0616 0x272202dc0230342 0x8c02d8b410c06))) (q (q (w 0x1ce45958804841b 0x76461144d18ff2 0x1ef441a882f154e 0x246420885fd103e) (w 0x171c33f828b13f2 0x254c1ad89ed0b8a 0xc2c1cf8b450a62 0x27a40e981111392)) (q (w 0x2d04288820d006e 0x18840d1819d0312 0x3c02d80230342 0x1224406405b8056) (w 0x3400d84d301a6 0x2d5c209420d83a6 0x34258802b00b6 0x3b2208c0290046))))) (q (q (q (q (w 0x2d844e4441383ba 0x16c208802b1682 0x268c40c400f801e 0x83c38d402b902e) (w 0x16e624852b0a12 0x582007c00f09b5 0x65c02a8a77146a 0x2b5424a89df018a)) (q (w 0xdcc17b846b08e2 0x27744f18023177a 0x259400783eb001a 0x344c50a888c8823) (w 0x345c2a28281045a 0x31421987b10862 0xc4400789e311aa 0x277c064800d13ba))) (q (q (w 0xea40e08aef05aa 0xe244f180230822 0x111a064c965001e 0x1bc2140c00f0816) (w 0x345c1d685891672 0x295c2f68a830a22 0x102c1b9846b08e2 0x32400783eb0712)) (q (w 0x23b45fb438993c6 0x17044ef83ad0bee 0x1ec42f68aef0606 0xebc1d48c311a2e) (w 0x3241c484310866 0x3264f1800f0046 0x102c1458bb117ed 0x113452b4389801e)))) (q (q (q (w 0x1c4468d43ad9522 0xe4430d829d13fe 0x124c26c841f0046 0x1eec329429d801e) (w 0x32414e84e9001e 0x10941d988728823 0xece00780c9084e 0x17741c481fb10dd)) (q (w 0x3449380b30766 0x3c0648427084a 0x107c2088bbd0212 0x194a0fdc0c9001e) (w 0x188456a83b388d6 0x324007802303f6 0x55c35741fb89aa 0x309c007415382a6))) (q (q (w 0x32408d81fa82af 0x2722064c4d5001e 0x324007811b98c6 0x104621889c883f7) (w 0x6644a94447801e 0x1304216878b0e96 0x12c62eb800f097a 0x111c4028873061a)) (q (w 0x135606481fb001a 0x1d3443683890edd 0xe242e1886e8a13 0x2cc28485dd12a6) (w 0xea45778621124e 0x12f426089c9085a 0x3240078023001a 0x3a0fdc1fb09aa)))))) (q (q (q (q (q (w 0x157a1c4c0c911f6 0x135600789c918c6 0x27a20fdc0c903f6 0x276c21689ed0a8e) (w 0x3c0fd840b13ce 0xd4c4ce41fb897a 0x143e260877e8a13 0x3261c481fb0191)) (q (w 0x5840fdca1714ad 0x2cc235847100aa 0x10c421b89db177a 0x1564f1800f0192) (w 0x132c235847103f5 0x3c1f580c90dbe 0xa0468941fb93c6 0xea43d8889d0336))) (q (q (w 0x7ec5de8433075e 0x1ec2140c0c9001e 0x65c0cd82f70c6e 0x345c140816112a6) (w 0x2774188800f00aa 0x14202ac965001a 0x27a4059801b113a 0x318c1d783a913da)) (q (w 0x344e489db085a 0x12f431080c9001e 0x12c443940518982 0x58600784bd13b6) (w 0x7445f7826b0fb9 0x8f44c4829b0442 0x88c0dc82dd03ae 0x3ec2ae82c90182)))) (q (q (q (w 0x235425a8457018a 0x324011800d0922 0xec41d483af13b6 0x12f421680b31392) (w 0x30631084c1001e 0x6e601b820d0221 0x227c4a08bd90181 0x177433e86830516)) (q (w 0x10b40b080b306b6 0x249c310800f0816 0x13040f8800d0656 0x1440dc84bd0baa) (w 0x14631080550982 0x1ec42f6819b09ad 0x2ef421983af0616 0x344ee800f03f6))) (q (q (w 0x1254062848880ab 0x2ef41b982f708d6 0xb5402a84cf164a 0xfac00689e313ba) (w 0x1b5c6184055801e 0x27a40ca800f075e 0x135401b89c9085a 0x14402a84bd0982)) (q (w 0x8c1a6800f0c42 0xa7c48689b880a3 0x31405985bb0a82 0x349c0ab8d2108e2) (w 0x18840eb899d0ca6 0x3c21384250816 0x344938051053a 0x154692865280ab))))) (q (q (q (q (w 0x14420f8425053a 0x12f45444055801e 0x3402a801b0052 0x3c028841f0192) (w 0x186c1e881de80ab 0x11a4249846b038a 0x109420c80c90ca6 0x15402880c1801e)) (q (w 0x15600680290036 0x55e02783f10ab9 0x14420f89c900a9 0x2b52028c1c1001e) (w 0x3c4ed805588d6 0x27841b941618046 0x3c56a88d5089a 0x8c4f180ef0342))) (q (q (w 0x27844ec84388373 0x3bc0b081b9164a 0x1440d0800f13c6 0x23544e441618046) (w 0x144007802301de 0x66411180ec8373 0xdc61f815713d2 0x12f42608ab5085a)) (q (w 0x6143df84bf07a6 0x32400780eb01ca 0x9fc006801b09a6 0x111c4f6835313d6) (w 0x8c0b081b900a2 0x1efc0aa8186806f 0x7e409240eb8046 0xea41d88ab5004e)))) (q (q (q (w 0x341f589c90972 0xd4c0d080c9001e 0x8c0288161088e 0xb640614027806e) (w 0x61a061c11f024a 0x8c02881a1004e 0x5640c34027806e 0x68401b802701d6)) (q (w 0x144006801b09a6 0x9e01181610372 0x157c3728ca108f1 0x203401381111392) (w 0x3c006801b09a6 0x7040b081b903a6 0x3bc69380c0804f 0x144006834d0036))) (q (q (w 0x3600780270046 0x9c00688fb0051 0x2cc10d400d801e 0x205c3508a98801f) (w 0xf5200dc811101a 0x3344428402387ce 0x246448f84ad004f 0x345d94029801a)) (q (w 0x25c411687c0806f 0x64c0c7872e80a3 0x1dec096801a8167 0x1d0a00dc7991022) (w 0x3452080c180d6 0x1e7435487a68193 0x50425640eb8f42 0x6a467540ed801a))))))) (q (q (q (q (q (q (w 0x30606087a08223 0xa60628ac10051 0x1ac0b482930e85 0x9dc3d08c4700a2) (w 0x63c3c14051801a 0x6443a841578f42 0x3409b87de82c3 0x6e60068aa0830b)) (q (w 0x1dec01588f9120d 0x67447441c1902e 0x2b6c61b41d3977a 0x1eec26541d7801a) (w 0x77e58584e707de 0x20c40e98b4f03ad 0x1b9c5fc8be483e3 0x8b43548a430876))) (q (q (w 0x7e6006832f0776 0x1e240fdc13703ad 0xd441a9816903f2 0x61465541f9801a) (w 0x1d0a0c2c3bb045a 0x6240cc84db086e 0x17fc186868506b6 0x1e0c42b83510ffa)) (q (w 0x30620fcc00d03f2 0x1e243a48a710d7e 0x10ec4f2800d030a 0x2a940c481a314ae) (w 0x7e41d689db0c4a 0xd4c0b481f103fe 0x6160e9800d0dbe 0x15742cb85371421)))) (q (q (q (w 0xfbc1f3859f1386 0x189426584d90346 0x1b7c0ef8a5708d6 0x6140e981f186a6) (w 0x19f42e0866e830b 0x7e6006835b12a6 0x63c6508b7f19c5 0x2abc5d741ff801a)) (q (w 0x17c42fa85c10a56 0x63c0fc830303fe 0x20c43ce877f169e 0x61462781d683f3) (w 0x8365d187fc83ff 0x284a10dc00d10ae 0xeb44ed84cb00a2 0x1ec0b4834f0436))) (q (q (w 0x7fc3d08783031e 0x340c286df03f2 0x304c18f835480a3 0x16bc12a826f0be2) (w 0x155c2ae85970a6e 0xfbc1f3859f1386 0x11ac31284cb09b2 0x1b7c02881df14ae)) (q (w 0x222a028c185065e 0x7e60068c6d019a 0x1fe41a780b9021d 0x69c0d4876103f2) (w 0x2ef40a088e90312 0x293205cc8310f3a 0x3401b8bbd1936 0x8860a081d683ff))))) (q (q (q (q (w 0x23a41a7818903fe 0x33406441ff977a 0x7fc3d087650ffa 0x6a40d38189069e) (w 0x24ca064cbbd11d2 0x7fe006873104fa 0x624064810f00f6 0x2e45de88e90352)) (q (w 0x24ca028c051030a 0x173c54140b9801a 0x14dc2bb83c68193 0x284a087c5990b2e) (w 0xfbc4e1418587d6 0x234c0c2423d87d6 0x1424499425587ce 0x2be4493426b801a))) (q (q (w 0xd6c13581a306a2 0x75c09485ff0d0a 0x1e22135c00d00a2 0x1d22140c78b0372) (w 0xed41ac81b90516 0x342ff8685124e 0x125c1c584148537 0x1aac0c4829b01de)) (q (w 0x131c135818906a2 0x75c09b82810992 0x6e43d3426b80a2 0x144135829b8f52) (w 0xa760068a1e84d7 0xb26006807b19c5 0x2c6a110c22104d5 0x21bc135cbbd073e)))) (q (q (q (w 0xeec3e6885b10d6 0x12ac662828106c6 0x1a1448f8919026e 0x342ff8a4303ae) (w 0x13a43dd87270876 0x9a110c0510442 0x3402882210e2a 0x2464135877e8443)) (q (w 0x17fc52181fb0d0a 0x343de881f1066 0x2b4a135c839107a 0x93c55c83df07c2) (w 0xd44402830d06b2 0xe7c0a085c90f52 0x2ef40eb85fd0bf6 0x9ac2a188290f16))) (q (q (w 0x17fc34281fb0442 0x1a945218919123e 0xb560068051117e 0x13fc3bc81e114a5) (w 0x172c1bc835109f6 0x5140a18c4f0ade 0x17f42fd8b1b0a26 0x1df458a878703ae)) (q (w 0x9ac0ef87850eea 0x17fc34281fb0442 0x23fc4da8a431232 0x50e00682d500a2) (w 0x1f245de839f154d 0x138c5394145904a 0x2c6c30783790da6 0x514289887d10f6)))))) (q (q (q (q (q (w 0x2c2c2b784f3162a 0x17ec2b185cb0b92 0x1a142a1859d0bfa 0x26d452189190bfe) (w 0x884135800d11fe 0x50e0a182d500a2 0x6740a2c43309b5 0x82465682d085ab)) (q (w 0xa2c595806706b2 0x15bc3d682d50e9e 0x75c2fe85fb0282 0x2184439878f177a) (w 0x1bbc0a187d9105a 0x228c0fd86851232 0x14413585ff1486 0xde41e04067801a))) (q (q (w 0x2c2c0e1884f0d16 0x103c2b1856f0b96 0x2c6c2fe85fb06d2 0x1a1448c86a5162a) (w 0x150c2ff8a43117e 0x20c43e2884d1046 0x88442b8853001a 0x17b2033c06700a2)) (q (w 0x50e26384c9061e 0x246414085fb0b82 0x19c0288a4303f6 0x2ef40ef41d7801a) (w 0x75e03381d715d2 0x1b7c110c7250c25 0xebc4a4835a84d7 0x17042f885ed0606)))) (q (q (q (w 0x24642ff86850bf6 0x9ac5de800d1486 0x75c0068a431232 0x141a0ebc05100ce) (w 0x2c14298838b0b5e 0x50e2648143177a 0x16da135c0a705e5 0x1ea2140c5ed0a06)) (q (w 0x1ec0b442d1911e 0x1ff4634876485ab 0xd4c1a781ab0f42 0x9fc14581690e86) (w 0xb66006818906ba 0x11c4140c2810921 0xb62179c46b05bb 0x9c38e86851172))) (q (q (w 0x214c3c181df0c4a 0x19c02882f30286 0x2b3c309402783ae 0x19c01380510dbe) (w 0x6a40604027801a 0x255c1ac40c1833a 0x17b4181828b0b82 0x10b41d78c310e86)) (q (w 0x131c5de80c109b6 0x214c4188067004e 0x1892013c1d700a2 0x63c0b040518312) (w 0x3061dd8a2080cf 0x586286810d03ed 0x1cfa0ebc43314b1 0xb520fbc79d0326))))) (q (q (q (q (w 0xe3446142d5801a 0xbde00688a285b3 0xcae006866902fd 0x2fc21b4c2930869) (w 0xe2c58484970042 0x313c19a437989ce 0xeb6493835e8713 0xed600681370cdd)) (q (w 0x6141e0c2770171 0x132c312818907ab 0xd34291816887c3 0x1056006810106a6) (w 0x17412f82590b29 0x6c19e833b009e 0x102c21b841515aa 0xdd42818a5b05fa))) (q (q (w 0x124452b8be1014e 0x1eec4d685bb092a 0xf841b8846b08e2 0x6e01186df004e) (w 0x250c39384dd0181 0xac14e87130876 0x8e40688171032 0x249c015c00d1239)) (q (w 0x9c0118349009f 0x65c3b9405d8036 0x19c1a682598ea6 0x19e033825885fb) (w 0x6c01182fd00b9 0x268405c405d804e 0x6ac1a5815f04b3 0x9c011805d0dbe)))) (q (q (q (w 0xa431940238036 0x1e22014c00d1486 0xa452e812d1542 0x1892014c00d006e) (w 0x2a843d440238046 0x176006818f0f4e 0x1aa437385c10e3d 0xbf61dd8a43199a)) (q (w 0x1743bf87890f16 0x144011405d801a 0x3044ac89a28047 0x14640688171032) (w 0x172014c34d0051 0x14415d8029069a 0x11ac23887bb09ba 0x8e013801b0046))) (q (q (w 0x1fd2014c23d168d 0xd4c1a881690c46 0x1e62028c00d004e 0x295c21d8051159a) (w 0x1dec0ef86df0312 0x295a028c00d004e 0x144312405d88d6 0xa4013881d1032)) (q (w 0x1b7c01181df00ba 0x17fc34283ac80a3 0x26841a480c1801a 0xcf60c481a10346) (w 0x1a1409781ab0179 0xd2400681890bfe 0xf9c11f815f067a 0xa436f84cb07de)))))))) (q (q (q (q (q (q (w 0x8c0ef805d00a2 0x77c02e86250dbe 0x832011c0230dbe 0x204400688570692) (w 0x1e82014c023004e 0x2044014818f069a 0x8e0118783004e 0x32d2014c00d05f9)) (q (w 0x1c4c5624051869a 0x1dfc516879c825f 0x1e2451687a6841b 0x34255820d0776) (w 0x20340e08798841b 0xbf61a583530383 0x205c40c85710e75 0xcf60d1834d101a))) (q (q (w 0x1e743fc812d03f1 0x20121f0c77f0ec2 0x31ac1ad876d0616 0x10ec2e08280882b) (w 0x23cc48c820d0bf6 0xd2420a867d0cfe 0xcf40e080bd0356 0x1b7c01382fd02be)) (q (w 0x70601181890036 0x57c140c8ed18d5 0x2144429834b1346 0x9c0e082fd9022) (w 0x7060c4801b0dbe 0x247c20ac00d1485 0x10ec19e820d0833 0x6240e082fd14ae)))) (q (q (q (w 0x70600d86df004e 0x1892106c2f31a49 0x1b7c00d820d0382 0x104c3cb401b8046) (w 0x32e41f0807b0f4a 0xa640af83210356 0x9dc469826f0be2 0x61429b82230b5e)) (q (w 0x7c42cf855d0aae 0x132c1f78a570e22 0x77c02e86250312 0x57e01186df0036) (w 0x7063a381dd0e71 0x2ebc3d4895718d5 0x57c45e861283e3 0x17438884cb07de))) (q (q (w 0x8c00d81df14ae 0x320444a401b8dbe 0x57e1a588108047 0xdca0efc46b19e5) (w 0x6c26384c913e2 0x20343548816841b 0x9c14cc34b04df 0x13a43dd87270876)) (q (w 0x343447442f3841a 0x6c0b48bbd03a6 0x2dba179c00d05e6 0xbf62648bbd13b6) (w 0xbca190c07b01d5 0x13a43dd801b05fa 0x1c942dc42f3841a 0x246447588cd053e))))) (q (q (q (q (w 0x1ff452188ff03ba 0x215c1a587e70692 0xbf4006884f1022 0x83427487bb05e6) (w 0x2c12106c01b004e 0x10ec179c4c70992 0x203440b8819053a 0x188c4968962853b)) (q (w 0x20e43fc827f05fb 0xcf6006883d106e 0xcf41f0c6a91961 0x3421d8169069a) (w 0xa741a582f30692 0xa76106801b004e 0x268a0a1c4c70285 0x50c14e42818502))) (q (q (w 0xbf43fe429d8036 0x3413f88570692 0x214c428834b0fce 0x9c14e81431022) (w 0xa620a1c20d0036 0x13a43dd87270876 0x20d214cc0270286 0x20f464c8839132a)) (q (w 0x5a445186ef07c2 0x10ec137834d0532 0x50c27487bb0e4e 0x9be0068027041a) (w 0xd2c3d0807b0fcd 0x9bc4188811069a 0xa440b426f804e 0x3042014c819101a)))) (q (q (q (w 0x17b414f83030a16 0x170447585b90be2 0x343fc8a4711fe 0xa662748c990692) (w 0x69c14ec3a909b5 0x10ec2df80230922 0xd2c0b4834d0642 0xa45de829909d2)) (q (w 0x8340a1826f004e 0xa41a4800d0036 0x57c014c20d004e 0x1444184143804e) (w 0x50c3f380271022 0x4443cc40298052 0x131c4ed835309b6 0x146013801b101a))) (q (q (w 0x202c40987b71639 0x50e0068819103a 0x14400d8bbd073e 0x74c1aa4051804e) (w 0x50e5de839f0286 0x6c0a183511551 0x34028802702d2 0xfbc1f3823e80a3)) (q (w 0x57e1a580508287 0xd344748d0d02d1 0x6c0af8051177a 0xde41b5420d801a) (w 0x2c6c41c426f89ce 0x2464419881f0f7a 0x34451867d1486 0x2f1c28984d08533)))))) (q (q (q (q (w 0x19f431183ad1002 0x3413f88a30dde 0x1d1c0c987a485e7 0x136c205842d0de6) (w 0x28e413f82f30312 0xd345a8800d0532 0x9bc2638051073e 0x6c5de8029041a)) (q (w 0xd24006815f02d2 0x11c415d405180a2 0x10b4675415f88d6 0xd4c3cc811109b6) (w 0x6740a2873a8223 0x4440b48aa900da 0x131c013800d101a 0x253a013c01b177a))) (q (q (w 0x29342fa81a90aee 0x276c29a88e900c2 0x53c1a1834080c3 0x78c1eb857f04ae) (w 0x17b424885af1566 0x343426d83af0752 0x1841a681690992 0x9c1a584c7177a)) (q (w 0x186006801b0052 0x8c24881170539 0x2ef41a680610b66 0x6c0148051004e) (w 0x6c1a480268037 0x21940ee88048037 0xa62388612804f 0x1cda028c4330a65)))) (w 0x6643984061801a 0x3433c41118ee6 0x2ce0598110822f 0x4460c484db086e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,193138595101796551330933850118),(4,98967590600871),(6,95),(7,85772108693537),(8,657604719695413264),(13,133605294268622),(15,1094501713648107550),(17,7933045807684426907800),(19,8855473083357954695207),(20,1121528264047370440),(21,458784),(22,13893189777),(27,1116992773749473310),(34,8892398125847945208020),(36,1094495120404078731),(37,8966158071747718054092),(38,114363102224523),(39,136351656902688),(40,13490184337),(41,13651113095330943262770),(42,118211795476633),(43,21476286496),(45,75264524655623515695136942),(46,1035946126091075784),(48,66524144861216),(50,117570471193471488694116358),(51,86871888822305),(63,1117026313418735794),(64,129207784546474),(66,1058472370632253579),(71,132505043984537),(73,16616688732437931716369072554770653190),(79,1080950779504353297),(81,9187577560622870315189),(89,86871888756769),(90,1080977169931173935),(91,86871082917935),(92,393248),(94,113260302041135),(96,1116992773346951200),(97,64078972100324597892792456),(100,1121529914053157045),(104,16711852216),(113,118477903405421912725274630),(115,6752197464743073595422),(117,8634058124475138457630),(118,1558295504352665631),(124,14698537158),(134,118210789040295),(135,616566986015657720641381187614),(136,132501755625505),(137,12617969311018801094687),(138,7600896314770914394139),(139,6107578394),(141,133605361377489),(151,226520872198176),(152,8855274911783164182555),(153,11807033199948064874528),(161,129206375112879),(168,8966104026352293486731),(169,8855279415932480438384),(171,981871590655082529),(175,133604958494903),(176,72846340961481334390857926),(177,927841588460568607),(179,1085496717980688557),(180,11677712430),(181,14228775110),(187,8966135553199758000274),(189,114860718492225621889212442),(190,14362820694),(192,968389382095683719),(194,16174915760),(197,8855148809893817745441),(219,91819019944070),(220,925803),(221,118211728769231),(222,124804368777350),(223,1396146124410241031),(224,8486322008206566809616),(225,14905419600110310195234),(226,1080993112984207494),(227,99515601338502),(231,194621209362531),(233,16174538909),(234,2089335797133173826439968242941962),(235,13490135185),(239,16309199026),(241,8707921672962785788108),(242,10847144907794660253702),(243,117570471175457090184601610),(244,9187573052624927580329),(247,71637378225854510466957447),(248,594258975706911807553818329117),(251,927828394321231905),(252,247715573772009497),(253,133596770164765),(254,1049465169229701254),(255,711647909116117022),(258,7302553858654636807934968194465862),(261,4243233078744483151910),(264,136904701657257),(266,1121528812326559913),(268,128105185681579),(269,1117012566569861152),(270,16712106153),(271,128103306305670),(272,1711504763706458312),(279,2170465435547780508135207559380998),(280,247605539200129040543652315146),(281,10994736874783114616842),(282,10994736881380184383498),(283,1080993118353580171),(284,1121529914053157073),(286,1117025214175748296),(287,1062978718233223343),(289,118211594543305),(290,837765199746654346),(291,1053944578930204810),(292,481936841134981167),(297,9187577560622870315190),(298,132506923409581),(300,131951059394592),(305,13959930001),(309,102266997989527),(320,62129588002848),(326,2271877479334687806636249575604240),(333,131957100101662),(336,1396217599444312114),(343,11289668611578937106450),(344,11289920813158069854226),(345,11289920815357093109778),(352,837769598330101906),(353,1089973376620331187),(354,1089971177462849682),(355,1103514962096447634),(356,12281569311),(360,1080992564033462302),(362,11677589535),(364,118210990121095),(366,9187573050424830894290),(375,12416606363),(378,9187573052624995147950),(379,413),(391,1121524415823773900),(397,51681006338090),(398,614054529363309102598229131288),(402,136905506594969),(405,16926990787607296603275286),(406,423369154452783121),(412,423370803921633306),(418,423388397718429725),(419,9150422813659485626426),(436,1085494517279613073),(437,9150679567226556399816),(443,4243215057748501389391),(449,12027664488512367419398),(452,11585266932798737309746),(455,1117024664621293736),(461,599232500292500700848365093064),(464,1085496716705767594),(467,7859263322892843270280),(473,14161682639),(474,15238109616789938200605),(476,2028466291749516073564784185065503),(479,12175256455500821782538),(480,1450016),(481,74962293200719307437891784),(483,810742502202261534),(485,1094495120404373705),(490,16174915616),(492,8634062630277010899082),(494,9187523510829667803318),(497,8356652368420498398775396960296989),(502,16711614624),(504,16108069005),(508,13892821137),(513,113804889907271),(520,16175030481),(522,416),(523,247613398288011824690650169360),(524,347),(525,132505849684173),(529,116562259992721),(534,14228791441),(535,1121528812594897041),(546,1121528814071668943),(548,12470512453668838203410),(551,968387733029568659),(559,8929210537655118545042),(563,120410617782426),(566,134706416476340),(569,959354691829022856),(575,1117026313418776754),(576,1085496168627437740),(590,14942159963120948469778),(592,1094503917571063974),(603,1094503917638443174),(610,14698479773),(614,12618090910408166268998),(624,194620672491619),(625,194621209395299),(626,10551929453568162258970),(628,15705358563),(629,16242229475),(630,16242262243),(642,128106460790951),(647,120410348306460),(651,132506722140336),(654,11142099159290017587238),(657,927843787483856943),(658,247607957051781782249547227154),(659,12322906976431257542726),(660,891425031574052344718489354278),(668,1085494518957547689),(682,13892837533),(685,8670987641972487217325),(687,136905439715529),(691,1089984367642452046),(697,14905473674646081077292),(700,132505111175335),(701,1094498968963309715),(707,522480785271013458),(719,1085496718383546573),(723,16443187232),(725,1666466566462398514),(728,134705611301043),(730,1080950781652107311),(744,134704335896755),(753,111225640025567413313937456),(754,16443343048),(756,25503408312),(759,1121530463808970936),(761,136905574121529),(767,3539038),(768,14351864145614343323654),(770,14499438098204019736582),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,1117021357562339383),(777,1121530463741853896),(779,3514655),(780,3547451),(781,127008023134415),(783,1085495067773624465),(785,4464621024276342235168),(786,119860995817628),(787,10551929440923711389721),(788,3416349),(789,1058466323049701515),(791,2547999),(792,4280068013498871275549),(793,423355959239458838),(794,13208918209852317950050),(796,14794739135668052885538),(797,3187043),(798,11031603344631304355874),(799,120410952876179),(802,10738704529),(803,3285347),(804,117653515804703),(806,8486321992267675230262),(807,1080964523399700527),(808,7896026205551489114135),(809,14228791503),(810,3481903),(811,3547439),(812,1080993118353580239),(813,1049465171444646094),(817,62129588273200),(818,15385679030046060929050),(819,684627416971264024),(821,3547447),(822,16174547101),(824,3416379),(826,1116992773615460380),(829,80273610948675),(834,3547457),(835,51681006338074),(836,2028466291749516060052333485178886),(839,711649014735487006),(840,15052993570294320398402),(843,132506722099376),(844,1035908187906162790),(846,132502963200081),(847,571983915489858026226276548746),(849,1558295503815794719),(850,3514703),(851,3473502),(852,58829979664463),(853,14228390033),(855,1080944184179867760),(856,3383639),(860,3514711),(864,132505178193967),(865,1094498968695120058),(866,3514715),(868,1116972981198831736),(869,11437373169657520209951),(876,100949254004974105169363023),(879,14631379100),(881,1010267275345448851108805279782),(883,3416427),(884,3481963),(886,396364600662482975),(889,4464621029226762076208),(890,122408203798455938494070850),(891,1058472916629209118),(892,114363102060679),(893,25503375468),(894,3449203),(895,75264561576121164908560528),(897,129207783759947),(900,3449209),(901,282270278373146871828672757766),(903,132506856317129),(904,14161633480),(907,11806461172968749006865),(912,14228742344),(913,1121528814205984976),(914,3113205),(915,1117026313418997970),(916,86441664338046867269173273),(917,74962293200719307437867208),(922,1414180314733232157),(928,1540282755446235158),(945,1441182120080048145),(955,1612416773058781222),(969,1121514518809747640),(983,26296202859679909463449626),(986,819735405792378934),(988,837749804301860922),(989,16309305557),(992,1053955569616281631),(997,108202661326189092844003375),(999,98968060395688),(1005,8486488680436583743688),(1010,117269494108169190139822114),(1013,51681006272538),(1014,116562192883912),(1015,12281397278),(1031,12765664862997775114269),(1055,8043744286519219970071),(1083,133605361377478),(1084,1117005965338992671),(1085,196819561537603),(1086,196819561537571),(1088,8121114718),(1089,1035907085977903135),(1091,3383583),(1092,2629919),(1096,10551947470165694996502),(1097,129206509478033),(1098,7933045807683017572498),(1099,1121528812259319953),(1100,4464634540572849602592),(1102,1094503917638443206),(1104,4464634545523806421080),(1106,1666398390298755122),(1107,544999332895195192),(1108,594245071879327059109264850984),(1109,3481959),(1111,544992735825428536),(1113,118211393175687),(1114,113813212455110),(1116,3547423),(1117,11142297321521979711530),(1119,3506270),(1120,108206535633355625212993634),(1121,118210788794503),(1122,120410416398475),(1123,1094477525801844870),(1124,13893157009),(1125,282280554095039643588122443794),(1126,1396182408629731366),(1127,716156463526002742),(1128,927841589400092719),(1132,837771247731761298),(1133,2629947),(1134,132506990739663),(1135,508965588745044048),(1136,16174932128),(1138,1121529364230226120),(1139,3481935),(1140,16174882976),(1141,3449143),(1143,7785021472),(1145,3383643),(1146,2842939),(1147,2580767),(1149,14698553551),(1151,3440734),(1152,133606435250389),(1153,13208990287230585585702),(1155,12765628834200219279389),(1156,3383607),(1160,3449175),(1161,2810143),(1162,3088727),(1163,62128715587616),(1164,3416445),(1165,1094504467595583658),(1167,3416411),(1168,3357699279667662995478),(1169,127008023118031),(1170,118211460325577),(1171,136351656902713),(1174,663585),(1175,13577348635934797389872),(1176,8486484121853924925523),(1179,13208413754460270542886),(1182,8633787858466026315806),(1183,8929278060856559296542),(1184,3481969),(1186,127007553347719),(1187,777501306705948902544131424303),(1188,1703969),(1189,6494024117452704669832),(1190,118211460325511),(1192,63778922627104),(1193,7785087008),(1194,8486484158686758821927),(1197,2028404386284037923462673126735878),(1199,63779392602162),(1203,2028404384168011861222355525255174),(1204,1116979576859156510),(1205,3416435),(1207,136349642858551),(1210,9150639005139001606187),(1211,2028466290842674116885172300431366),(1212,132505379938511),(1213,13208332681418425950255),(1214,1414162721943052317),(1216,129207784136843),(1217,96768768655403),(1218,711652309847171095),(1221,13651108582383788974135),(1224,1414193508872806426),(1225,132505044328583),(1226,13577348635934797389871),(1227,8892141388778314014750),(1228,14698537120),(1229,1058466323049865370),(1230,131953073455153),(1232,131951059410991),(1233,25502294123),(1234,14698537162),(1236,15503843529),(1237,118211393167510),(1239,118211393192086),(1240,1094495120404332698),(1241,1657386792460615728),(1242,3449191),(1243,127008023109834),(1246,133605092679827),(1247,1085485721589465289),(1248,14698512584),(1249,9150670557827942711496),(1250,968389932388810902),(1252,1794248),(1253,13872496542762007986201),(1255,968361341193633816),(1256,4746653365566915466453483746058440),(1258,34760565381070958293868591),(1259,16711614569),(1260,118211526967441),(1261,16174973137),(1264,1679520),(1271,175925618778137),(1272,132506856513737),(1273,1116992772810154000),(1274,1121528814205984944),(1275,508965588342390826),(1278,11807033199946923106336),(1280,133605361377430),(1281,133605831123122),(1282,133605831172309),(1284,819734300642893855),(1285,2842911),(1286,544998783139381304),(1287,9003105606939157643476),(1291,1099011915513651410),(1292,157783878352922),(1296,1630365194696540234),(1297,7674741838960152158348),(1298,1121528813870252208),(1299,111829881547431942942285874),(1300,132505110650929),(1301,931027632500442595834974175257),(1302,1558295504352436253),(1303,86441664356061815668711446),(1304,13960339531),(1305,1099011914909311159),(1308,1080950779504353327),(1309,1098995969037090873),(1310,1121530463809020113),(1311,14698537165),(1312,3468397745861227175958),(1314,986403230916870298),(1315,7785513054),(1316,12618090908207934595091),(1318,136905372541104),(1320,16174932170),(1321,29922832695026112912244742),(1322,136905573720217),(1323,1035946125889749192),(1324,13959897233),(1326,8855419025868774957083),(1327,940939013525358918276846411805),(1328,423369154989801494),(1329,4464535452035131523097),(1330,16174932166),(1331,113812741693515),(1332,113813010128967),(1333,136904768413865),(1334,15906537672),(1335,1896072624640639046),(1336,12765570287405265018909),(1337,13208413754460270772294),(1338,36574249204354882658869273),(1341,119861130453138),(1342,73450914556265487358607560),(1343,8560329705974331457736),(1344,1040455772629491847),(1345,136905574195431),(1346,129206576603275),(1347,13892198475),(1348,129206845038792),(1349,175929980854297),(1350,132506923425997),(1351,3984920108318981578781),(1352,1121529914053157077),(1353,1094501717474189519),(1355,12507189738243388162054),(1356,1558304301049831450),(1357,1094492920441208988),(1359,127000640020519),(1361,1414189110826254383),(1365,8670987648019868516461),(1366,208923384217649),(1368,97314900172832),(1369,131957167767754),(1370,8966198612941531087050),(1371,1080993118353457354),(1375,129207314800785),(1377,16711614581),(1378,208928686153760),(1379,837748699420811295),(1381,13208386729564038815782),(1386,118211594150041),(1387,87971601760283),(1388,74962367014719950362837190),(1390,1089990971021230278),(1391,614091408353108351236677763128),(1392,1085494518957547718),(1393,8966203116541158547657),(1394,132505110683753),(1397,132506990485703),(1398,132506990485680),(1400,133605092925590),(1402,9150679564477508780242),(1403,14351864145614947368966),(1404,968361891486449817),(1405,1094504467595583690),(1406,122105972343534686665277474),(1407,13355929156955920785479),(1408,1085496717980950733),(1411,1711434386572714091),(1412,127008761258150),(1413,8966180598543021719758),(1414,127008022716551),(1416,226503153811488),(1417,3416180),(1418,175929981542441),(1419,21476540593),(1420,15772377295),(1421,940931148387079206833329029154),(1423,3375220),(1425,1657386792259280973),(1426,1089990971021205705),(1427,108202698242195238399959087),(1428,14429085719),(1430,129207314841807),(1431,136901546647657),(1432,2150183021712667094620374800023562),(1434,8560329705972183711912),(1435,16712106041),(1437,1085496717980852429),(1438,1121528814004502732),(1439,1121523315976560841),(1440,16712089832),(1441,136905439977703),(1442,136905439977673),(1444,6368958896100904042723409526079528),(1446,129207314809039),(1447,8043708243427744768027),(1449,1058462474557808840),(1450,8670987639222433071242),(1451,1089990971021189321),(1452,1040445877025063113),(1453,25502359667),(1454,13208413748962376736809),(1455,282280554205729115229634494482),(1457,4464621029226762141752),(1458,13872496542763753201720),(1459,1121529913046376658),(1460,1121529913046393045),(1461,1094495119531794579),(1462,1085496168627699915),(1464,9187564044874642219212),(1465,133605092409491),(1466,9187573055923731357870),(1469,86441553801713007995387935),(1470,132505581248713),(1471,3468397745862233817119),(1472,8707921672960638042284),(1473,132505044304017),(1476,4243016880121228558358),(1477,1044962121035997319),(1479,136904701190297),(1480,1040451924674609359),(1481,114363102470279),(1482,129207314800841),(1483,14228775072),(1485,1035937327380496551),(1488,118211392749703),(1491,1094503917571096746),(1492,2312442299146564760276648040136722),(1493,70730204169238078947467402),(1494,9150639029324163661929),(1495,522467590057222173),(1498,123615100291544634567647238),(1499,175929981050912),(1500,208928684548128),(1501,14315123789751940145186),(1502,1638557),(1503,175925417476121),(1504,14905419600110645796898),(1505,819734302320672799),(1506,819754099772031030),(1507,10537345169),(1508,100067302621214),(1509,601707171482019217629267410998),(1510,1121529913046163637),(1511,11585037213481465929757),(1512,136905372786872),(1513,13651113095330338922551),(1514,1085481323207401670),(1515,12212194965348715659298),(1517,118210788909194),(1519,134702188298408),(1520,98416425255046),(1521,13651113095330339184727),(1522,8966135548799832473746),(1523,1094498968963571890),(1524,1094498968963571893),(1525,73450582456316567458594962),(1526,4243233078744483184682),(1528,8523413684433464967302),(1529,6863008500583537827867),(1530,487304290122605574901487157182466651111458),(1533,927840490828922958),(1534,1040455773166624934),(1536,69823804979453883109982342),(1537,1058470171944542378),(1538,129206173646957),(1539,34154183757651457591156758),(1540,423364756406353958),(1541,11437499272096421175334),(1542,127008023109782),(1545,124806650757288),(1546,11584821018158692687911),(1548,175925014822929),(1549,129206173147179),(1550,1117005966950203423),(1551,1121528813870399654),(1552,1414162722278776874),(1556,13892845725),(1557,1099011914909573335),(1558,133605361377415),(1559,13892845713),(1560,136903225057464),(1561,7932924197298468274200),(1562,1878064824006230066),(1564,8486430102296889712670),(1565,1040418382992457758),(1566,11437499272096421175318),(1567,8486430115490425069607),(1570,136905372401833),(1571,981870484633411611),(1573,963853886832238615),(1574,14430126103),(1575,711654509138894875),(1577,6862891406993494630427),(1578,7896044219949998620695),(1579,963870386016215063),(1580,1035926881885814886),(1581,9150620988537844391975),(1582,1116979578671136815),(1583,1085495067438088337),(1584,1094502817254269129),(1586,1094502817254269082),(1587,11437373169657520111647),(1588,86441664356074460052430873),(1589,175929444130848),(1590,175925551685657),(1591,11437247068317056942099),(1592,175929444204591),(1593,1085494517749383337),(1595,1292583126337576989),(1596,517965638153986074),(1598,837769598330101899),(1599,1035914785915191329),(1600,118211594313875),(1601,13959946393),(1602,963857191340261423),(1603,1612413468081176614),(1604,13208332681419566997542),(1605,2028404384168011874736454016098322),(1607,1914089222441812010),(1608,16174547089),(1609,1085496717511090321),(1610,1950089428668399654),(1611,1080943082922958879),(1612,1080992567254687822),(1614,132506923524303),(1615,16174538897),(1616,1117005969499996217),(1617,132506990280849),(1618,1067482318263410859),(1619,136905573703833),(1620,8633895943756027707440),(1622,122407096840672632358789126),(1623,108203104088588605979025455),(1625,1035914782559559727),(1627,73450582451812417672675496),(1629,931005871798895159290219675704),(1630,1080977170870698031),(1631,8966099522201434030248),(1632,8855491099955487432747),(1633,6862891436128740794384),(1635,1035941170838364191),(1636,5801308944721869864786460504481814),(1637,708167594684214036332414230550),(1638,63779258589278),(1641,130304208887976),(1642,9150269686874108518416),(1643,927825088202604561),(1644,47524769157510176551841460063268749344),(1645,1540348726613663766),(1646,8855504637700055998634),(1647,8634040080387332194393),(1648,8486484144393913065499),(1650,8966153568148090634440),(1651,7707602885632002750736850020007970),(1652,132506655056079),(1654,981871590654828571),(1656,1360149213027319846),(1658,131953677172766),(1660,1116993320955535391),(1661,1117005969567449119),(1662,1085496716705276043),(1663,132505043869767),(1664,1094495120404177043),(1665,14362796118),(1667,118211393020039),(1669,927825091356794911),(1682,9187573055373639852232),(1683,1094492920978464918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c52b805d0735 0x8362b3883c828b 0x12120bfc00d02fd 0x34257426f801a) (w 0xa7600684aa8533 0x123215dc00d0915 0x3424342f3801a 0xc8600684b285fb)) (q (w 0x283219ec00d07f5 0x345174343801a 0xe6e0068a6086f3 0x18c21d6c00d14c5) (w 0x3445343e1801a 0x104e0068a4687f7 0x23fa21ac00d0bfd 0x3445f4447801a))) (q (q (w 0x11e600686a688d3 0x18ca19cc00d0671 0x3452f4485801a 0x12260068a8e890f) (w 0xc6a0b4c00d02d1 0x341a2431b801a 0x122e0068a70868b 0x82a246c00d11bd)) (q (w 0x342c3420b801a 0x12ae00688a08927 0x2202256c00d0e51 0x3434344af801a) (w 0x12ce0068c688963 0x5ea263c00d13ed 0x34124417b801a 0x132600689168493)))) (q (q (q (w 0x2fb2267c00d0cc9 0x3460444d1801a 0x135600687ea89a7 0x2dfa26bc00d0e81) (w 0x343114509801a 0x14ce0068c788a17 0x2d8a29dc00d15bd 0x34666453d801a)) (q (w 0x15060068cca8a7f 0x33222a2c00d19b1 0x344574547801a 0x15c60068cda8acf) (w 0x1bca196c00d0659 0x34520457d801a 0x161e1a78168801b 0x165c20283e913a1))) (q (q (w 0x27240a243e9884a 0x165635c82ba828b 0x16be62b86510f2d 0x32da2d9cb6d0809) (w 0x5a22deca0f0b9e 0x244c17945c986a6 0x10ac2c881e28bab 0x122e47a848a8b23)) (q (w 0x175e0bf889118a5 0x2ff22eec06902d1 0xe441e684ed17b6 0xd2c0b445f7879e) (w 0x180e59483208bff 0x172230ac2db0651 0x31ac2c3462180da 0x18c603485868c47))))) (q (q (q (q (w 0x18ce002800b0205 0x96e391825b1449 0x18de34287131635 0x2d0421a82f710ea) (w 0x21c43ea882b10be 0x10d417b86368ca3 0x320c1d786508c6f 0x23a41cf81930f56)) (q (w 0x6240cc878d177a 0x17c443a46518e9a 0x17ec181830d0b82 0xbdc342871306b2) (w 0x201c3f8827f086a 0x63c3d5835106a6 0x19863288bc70f1a 0x19443308c9110e1))) (q (q (w 0x246420a46518312 0x19960c486448cc3 0x65c3c6819b0e9a 0x2ef2328c6510ede) (w 0x10fc08b466980a2 0x19ce21f83208cdf 0xc8233cc4df10dd 0x16745a046819416)) (q (w 0x1a1e1a585dc8d07 0x17d2345c2a91031 0x1b1454c4215842a 0x1a6e12683368d1b) (w 0x5a2350c2a905d9 0x196c2f646a783ba 0x1afe17b8b108d6b 0x19f2366c43f05e5)))) (q (q (q (w 0x175c40846cf85ee 0x66c19645418a82 0x155c1f281e28baf 0x7e60c881f887cb) (w 0x141e53f83a90a0d 0xbf236ac94108f1 0x178a067c4a3019e 0x178e23c86bf1282)) (q (w 0xbca36bc1910c4d 0x63c3bf46db8d72 0x1bae21f86a88dcb 0x1bc619083f705e5) (w 0x165a256c12d0959 0xedc14c46f38852 0x5f41a6879e8e03 0x22240bf46498c92))) (q (q (w 0x1c3603d85fe8e0f 0x17d238ac0ad038d 0x18542fa47198606 0x1ba423c46158bda) (w 0x1c7e13382ea8e37 0x1afa391c42714b1 0x108c5c8472984fe 0x14e2e080528e6f)) (q (w 0x11a23a0c1a70cd9 0x144444c47578d4a 0x1dd62cb859304ee 0x19723c0c9b5088d) (w 0x25415984e30c8e 0x77417382eb09fa 0x28ec324802a8567 0x179c2e582b28c8f)))))) (q (q (q (q (q (w 0xace38488eb136a 0x1704384c2f7163d 0x10d2323c6470f0b 0x19842fe4795992a) (w 0x5411489668f63 0x19c424283370076 0x1d5c36c47bf882a 0x19f43828a2a8db3)) (q (w 0x103c20686908f87 0x1f1e0cc80b8881b 0x11a21f0c5c307c1 0x104a2cac37d0b2a) (w 0x63c1ad47d38b86 0x1c6e38d854e8faf 0x20723efc18f0f11 0x63c3c747e3861a))) (q (q (w 0x214c0a088188fcf 0xce615483388fd3 0x25f2256cc770959 0x152441347eb91ee) (w 0xaa3f9c36306ce 0x201c18687fb8ca2 0xc82421c875069e 0x18b430d891f0876)) (q (w 0x31442a88910282 0x26dc60683b70bee 0x1eac1a5881b0ca2 0x50430145f786a6) (w 0x14fc43646039122 0x17043018855169a 0xedc2c086510c26 0x22e42038385080a)))) (q (q (q (w 0x109c20a8435123e 0xd2c40d88430bee 0x91a2fbc3530f56 0x9d402682570aa6) (w 0x165c1c881fd009b 0x253420284070b32 0x17dc43884290526 0x21b20fec34f0696)) (q (w 0x2dec42a8b4d1346 0xd3c1a988070f56 0x119422442478ca2 0x2e213ac2bb05e6) (w 0x194421b874d04fa 0xaa2fbc35302d2 0x6843b786038616 0xd44403865109b6))) (q (q (w 0x132443845f78bee 0x19441a981690bee 0x210e32880b88bef 0x7f44248427048d) (w 0xc2c5e3876e83fb 0x1944095878d06b6 0xbdc33e85f70f56 0x1c44ad8334848f)) (q (w 0x10d430c848501b6 0x22e40fe883b048e 0x20ac17b84350e26 0x17dc3d5865110be) (w 0x1fc43a6834f100e 0xa2413f828b050a 0x1320fec81b1086 0x1bcc20284070a0a))))) (q (q (q (q (w 0x10a41a7829318be 0x1342848168809b 0x1eac40d81fd10e2 0x1bca123c6510bee) (w 0xedc2a685630782 0x8b420a86e7080a 0x91c42a8c9310da 0x1944214804d02d2)) (q (w 0x91e0fe88711036 0x1f921e0c1790669 0xf04242839b00ca 0xf0621a861912b6) (w 0x1d8c1e082830171 0x17c03182f70cfa 0x19443ea885f1056 0xd3c40385f70f56))) (q (q (w 0x206c2fb87ab0bba 0x1582123c2470e9a 0x1e32120c3d10482 0x50409588550986) (w 0x31424a88488507 0x11ac141817f09ca 0x1eac40384351172 0xf52141c6510bee)) (q (w 0x158c3d843d58ca2 0xa0c1b98aed0a0b 0xd3c05c827707aa 0x91c41d807b0fe2) (w 0x1eac32881fd10e2 0xbaa0fec81b0bee 0x289c41742478616 0x20c441d8837106a)))) (q (q (q (w 0xf5613f89b28507 0xb463d482d10b15 0x20e22fbc37d0d99 0x30d420a465184fe) (w 0x1b363d587a5127e 0x1cea11cc23904b5 0x173c2f747638c62 0xc8c2fa431f863e)) (q (w 0x1f561a788088f1b 0x102215dc0d30575 0x1fac1bc47e5916a 0x206e5cd84068fd7) (w 0x20ae0348cd51909 0x166241dcd0b0f39 0x14dc2cc48458526 0x167e1b8859e8b33))) (q (q (w 0x1512073c0f101cd 0xdbc69245458316 0x1761b7805c9093 0x2cc211ec36d0479) (w 0x5bc415484b8362 0x164621285909057 0x1e5a29dc5db0a75 0x185c2a24851861a)) (q (w 0x9ae13585ba8a8b 0x78a42ac0fd15e1 0x8642c941e38afe 0x2042ba83e50b2e) (w 0x1d7418c881c8433 0x20c40a0880c8b27 0x31f412248678f3a 0x116415f85be90db))))))) (q (q (q (q (q (q (w 0x21d6096877888b3 0x1c2a43fc1731531 0xbb41758881859a 0x178e14585e2910b) (w 0x1fd2445c8510f59 0xc3443947e38fc6 0x2d943d6488d900a 0x313c26a488f8f4a)) (q (w 0x1d6c0ee87949133 0xc341ad47958ed2 0x1cc244fc8571137 0x2c2450c7a90516) (w 0xafc2dd48a381d2 0x334c2b042bf88b6 0x26a42f245578aae 0x167e295859f1506))) (q (q (w 0x5a20a8c3d302a1 0xa442cc45e5958e 0x28e2e780a28b33 0x267405c48a78aae) (w 0x2ee41278606915b 0xd741ad82070bfa 0x22c6125884a915f 0x22d619a8333007e)) (q (w 0x646580011095 0x22de3a983190f59 0x272245ec0fd1865 0x11ac0b548bf83ae) (w 0x186e1c8861b11a7 0x1ea20ddc6530375 0x29ac1e348d58372 0x235418f852b0472)))) (q (q (q (w 0x2954033431f803e 0x19f42fd86230b82 0x1ea420a82f71232 0xc7e5de831f1686) (w 0x1fba46bc4af0f59 0x5a420a8671179e 0x7c3b987a1069e 0x2ef418f88d70f56)) (q (w 0x328c059431f9392 0xd641ad856304ee 0xbdc48c867d0bfa 0x17042f748df882a) (w 0x2464181888b0bf6 0x2ef446a841511be 0x5ea2f7c01f063e 0x105444c8713123e))) (q (q (w 0x1e6246acc4f05ee 0x30bc05948e383f6 0x1eaa478c18911db 0x23e62f788f591ae) (w 0x9fc47ec2e106b1 0x5a411185ad19e2 0x2acc11f855d09ba 0x19f43cb829d076e)) (q (w 0x121c3cc896b0cae 0x27243d08415123e 0x2ef43b984350c32 0x1c4c2fe85630f56) (w 0xc7c2f7829b05ee 0xa8424a423f8f52 0x10fc2d186470be2 0x17ec2e0823f0876))))) (q (q (q (q (w 0x10d4389866b11f2 0x1e5c4e487a105ee 0x8fe18f85ef0f56 0x8fc2f78b4311e9) (w 0xbdc3898220847f 0x512110c8f5047e 0x1c0c14e42a191c2 0x3ac389891f0bfa)) (q (w 0x1e7c21f82f7082a 0x27243d082a111c2 0x88411f84eb0f56 0x2e43898aac81d7) (w 0x13640c4822105ee 0xc0c46f40eb81d6 0x9541e34221977a 0x17342e7853706e6))) (q (q (w 0x3ac11085f10bea 0x61413b88ee8443 0xdcc0c485f10b82 0x3ac11f84e90f76) (w 0x6ec00d42558442 0x1eec12a85a7141e 0x27240c4822109d2 0x136c0ddc0eb047e)) (q (w 0x13ec26e83e48443 0x11e428887a71156 0x1e7461c85ed0db2 0x8842058425147a) (w 0x6ec150879f0f0a 0x8fc3d289c90f42 0x226460d85fc8377 0xedc0b4834b0f32)))) (q (q (q (w 0xcf439887a700da 0x88620584370db2 0x9564e185630bf9 0x11e44738c390442) (w 0x6c3cf82f70e26 0x1e9407581bb0f3a 0x2ef44e487a1047e 0x6ec12a422191c2)) (q (w 0x88433084d9047e 0xdac26e88c08377 0x272400d86130f5a 0x11e4455823f0f4a) (w 0x3ac3c281bb0f52 0x9562ff87988443 0x14043d684dd04a5 0x120c44242a1926e))) (q (q (w 0x9540ee82a10702 0x4d43cc815f0f2e 0xedc14e8299189e 0x1e843cd8a89080a) (w 0x16745de87731392 0x8fc3d284690d8a 0x11e445584350cd6 0x1e1407581bb0f52)) (q (w 0xa8209ac2210f3e 0x1fba12ac2df03ba 0x9543cb88e3065e 0x2ef43b989c90f42) (w 0x11e4455823f0f4a 0x3ac3c281bb0f52 0x50c0af837284ab 0x256a0a1c1fb0f32)))))) (q (q (q (q (q (w 0x17f434d82990086 0x1e6462788990712 0xa840ec81e10696 0x9540b481430f2e) (w 0x8843cf81351872 0x27243d087a30f36 0x11a43628bbd0ee6 0xbdc389823f0f4a)) (q (w 0x11e445584350c32 0x1e1407581bb0f52 0x13f209ac1bb0536 0x13741a587970d4e) (w 0x7ec3dd87990fde 0x189430987ad0a26 0x22ac3c2813509b2 0x3ac0dd87a908f2))) (q (q (w 0x1e843b9823f0f4a 0x2aca09ac9c9177a 0xcf427d83b709ba 0x29ca0a1c8e71156) (w 0x1dea0afc37d09be 0x311c408812d189e 0x88625187c283b3 0x1ce211fc22d09a9)) (q (w 0x64c3a142558326 0xa865f987fc8537 0xc7e3d4818f0f15 0x214c4358a2710c9) (w 0x16321b5c84710e2 0x128c3a9438184fe 0x16745a243e58f5a 0x2eec28e86068907)))) (q (q (q (w 0x31ba26cc3050612 0x80c27e451d81b2 0xbbc2f845a38412 0x29142e684510b76) (w 0xbbe1e6842112f2 0x139c1c58bdb1611 0x169e491801a8843 0x23f210ccb010431)) (q (w 0xbdc12484d30cfa 0x137c40a45cf845a 0x193440145ef902e 0x198611688ba8c9b) (w 0x1a9e21384251341 0x1b43d280510e8d 0xa04432470380f6 0x6245a688630e1e))) (q (q (w 0x272425e865309b6 0xa0438188348503 0x64c3d442819392 0x9543cb47038e96) (w 0x64c3a0872c84ab 0x109c4a247ab8322 0x1fbe0a083208f87 0x210236ac6d50b1d)) (q (w 0x13bc426885f17c6 0xa6c3d0484189ea 0x217e4b4888e8537 0x1e943d08a270f4d) (w 0x1dc40c887ac910b 0x88c13b84d2911f 0x237e1e28b549183 0x30c42f8847506e5))))) (q (q (q (q (w 0x1b5c3b641238246 0x189a23ac7a90fd2 0x9ec13c8bbf0126 0x20a442e87d10f52) (w 0x1a1426480b90eda 0x14ac5c54093886a 0x267436a85b48c4f 0x109c1a7851102d2)) (q (w 0x102c31383511716 0x1f940914627928a 0x7ac012801d1036 0x3c4313834f0602) (w 0xf9c265401d8646 0x194c20284db034e 0x16c42e882c716ce 0x1c19185f1003a))) (q (q (w 0x2224448401d8c4e 0xedc528402586b6 0x7ae0d486448247 0x121430b81d90a8e) (w 0x14142cb42c788d2 0xd7404982770d4e 0x1a1423486170026 0x5a400e817d086a)) (q (w 0xb1c3cc4093869e 0x5a400e809318aa 0x30a40334093869e 0xd4400e80930312) (w 0x22fc033401d9a0e 0xd72049c4c106ba 0x2702163c4c10166 0xc060b486a71726)))) (q (q (q (w 0xc041a886cf0125 0xd2400e834f147e 0x10d434282c68127 0xd3c51f830106a2) (w 0x760498349003a 0x624049c9d909b5 0xb1e03380f50166 0x50a180c1730531)) (q (w 0x285c3c3851306fa 0x247c18083bb0f12 0x1dcc3f3841508f2 0x12343c441438f16) (w 0x184c2f68a170a22 0x102c238846b0286 0x75c26d86250efe 0x2cc0338189185e))) (q (q (w 0x50e088878b02ae 0xc0617b867d06b1 0xeee1ac85850bf1 0xf9e18a831719cd) (w 0x1562246c4af0f1d 0x1fdc3df45b199ba 0x6c404a82e30ffe 0x12c42428287059a)) (q (w 0xa1e05c802b09aa 0x17465f8848f17c9 0x260048c13183d 0x2ff460080211741) (w 0x169c54989788c4f 0x9ac2f846cf8036 0x9ae22685cd092a 0xdca10ac5370429)))))))) (q (q (q (q (q (q (q (w 0x102c57242dd85ba 0x206e0dc886e8a6f 0x18e0bf806300c9 0x1aa2208c41109b5) (w 0xd2c0fe443d887a 0x201c1a481fc8d53 0x7f63b787fb0616 0x21c43a681ab1921)) (q (w 0x1fc4421827f04fa 0x25c19041fd83fa 0x11a4362813b090a 0x7f635481fc8e9b) (w 0xaea354c31105d5 0x35c37842bb8946 0xe1c5ea44a38882 0xd3c4ca81688de3))) (q (q (w 0x1fc603d87588edf 0x15a3fdc1eb0e59 0x158c36385970d0a 0x15e24481370532) (w 0x1e52244c5c30a7d 0xd2c14f8759124e 0x170c0fe8a330b72 0x1c2427487710b82)) (q (w 0x115415f88948b73 0x7ac3d580b8857f 0xf8c304875104f2 0xbac28c851b012a) (w 0x111c33582b3119a 0xafc3b2843505ee 0x7f41a689270ea6 0x1c242e085c30b96)))) (q (q (q (w 0x1d541a5875903ba 0xcbc3b887670ebe 0x16e41a4875b0a86 0x60c08042b38ed2) (w 0x30b420885bb014e 0x1c4a15fc4551402 0x158c3a885fd076a 0xacc3ae89c3177a)) (q (w 0xafc00d84250eca 0x1c242e181fd0b82 0xafc00d8b7d0ee2 0x1c242e085c303fa) (w 0x33f40d642b38ee2 0xfbc265872b10aa 0x2df44e18bbd1392 0x341c47089bd0cce))) (q (q (w 0x7f2159c4250566 0xace3b882b3095e 0x6c13b8c610b35 0x6242b181fd0172) (w 0x23a421887b1095e 0xace3b882b3028a 0x1fc215fc1830ea5 0x1d8466b872d0c3e)) (q (w 0x23a400d8a01057e 0x51402e8535168a 0x4b4383405d8566 0x6240c1875306b6) (w 0x12542f88303018a 0x1fb4470846b08e2 0x27245de87650ea2 0xacc02e842516fa))))) (q (q (q (q (w 0x60e43b86ce80bb 0x2b744e4852d02c1 0x586248846b0306 0x2ac20c1c5630fa5) (w 0x60c2cb42b38312 0x7f45a187710566 0x5841c589c90b4e 0x149a0b0c05d09b6)) (q (w 0x12bc3b841838eae 0xace02e8b4303fa 0x1dac4e481830ec9 0x12441ba89010ec2) (w 0x276c21882b3089a 0x17467481610816 0xe4c036876080bb 0x586264876c80db))) (q (q (w 0x12a0c1c5c900ba 0xace30d801b097a 0x194c2be88490ee1 0xacc3b4811b0036) (w 0xafe205805d0eda 0x144418185f5124d 0x7f415486d50736 0x278413f840b057e)) (q (w 0x61c3ac80c509b6 0x1db40c1818906a6 0x1d6c1a6875d00ba 0x7ee0fd81fc8307) (w 0x5243b287510a66 0x1d6c0c1812902b2 0x5261a8834d0eba 0x61c0ce87c70ea1)))) (q (q (q (w 0x273c02e876d0516 0x68c0c341838292 0x5244e781830e5a 0x273c0d180928307) (w 0x1b433342bf8292 0x273c24b8495015a 0xafc39681830292 0x64c05c406d8b92)) (q (w 0xd5c2c741498516 0x64c3fd41838bce 0x1b6036875300ce 0x132215fc34f009d) (w 0x17602e876d00da 0x1740b4806d057d 0x1b433e8713158a 0x46c00d405d85ee))) (q (q (w 0xafe1f586fe80db 0xdd41f1c4a103f9 0x1f9402c8a2287d7 0x24941b94059883a) (w 0x305460543ef8846 0x2f9c0fe441d8552 0x1db406988048847 0x1286066805c8863)) (q (w 0x1c3c1e145198b5e 0xcae096832a8a4f 0x16942d3c5bf03f9 0xcd22d2c43b09ba) (w 0x2c2c0fe45b9854a 0x187e2508c4a8b7f 0x2dcc0fe46678e82 0x1b3e18f80b88d8f)))))) (q (q (q (q (q (w 0x1bfe61788bf0035 0x1c2603388bf0165 0x32612d80c90011 0x19c0c788bf0285) (w 0x184a0a1c6490166 0x17ec00f85c10dbe 0x22fc17b87131346 0x7e05980670f52)) (q (w 0x7c0a1c6ff0285 0x7e03380b30312 0x624059814300cd 0x163c1ab85668287) (w 0x147c24f840f881e 0x19f437787131636 0x1ea43ce87ad05ee 0x50c3d1879b0f22))) (q (q (w 0x62461786ff0c92 0x50e00f80670166 0xbdc377851f081d 0x147e4748134881f) (w 0x2cc0a181891921 0x20c4284880c8287 0x16640b4472b80f6 0x1d560c987468b33)) (q (w 0x1d5e39881910e59 0x1d5c0cd81930ea5 0x1d665d6886a8eaf 0x10fc3cac5c30925) (w 0x1f960a083348f8f 0xc823f6c56d0825 0x128a3f8c13f077a 0xc1445a44a38276)))) (q (q (q (w 0x7f23fdc2070552 0x139c05148079236 0x115622a81fc8147 0x7f215ac2b503f9) (w 0xae40fe42b7856e 0x16de2db81fc8573 0x7f22ddc5bb03f9 0x231c0fe44e789ce)) (q (w 0x13b62ce84ec9087 0x1182162c59d0589 0x11340fe44618b3a 0x114622881fc889b) (w 0x7f2229c45303f9 0x1674161445b88b6 0x17362e681fc8587 0x7f215ec2bd03f9))) (q (q (w 0x167427548559362 0x21c650281fc89d7 0x7f2393c72703f9 0x2a440fe48c795ea) (w 0x23a657181fc91c7 0x7f244ec89d03f9 0x280c0fe47bb8f76 0x23d65b481fc91df)) (q (w 0x7f247cc59d1685 0x2bec0fe48fd96ea 0x21de43b81fc91ff 0x157a17ac2f503f9) (w 0x1674592455f8b3a 0x241650781fc9203 0x7f2485cb6b03f9 0xf2c0fe490d95b2))))) (q (q (q (q (w 0x243e2ce8b568797 0x7f2489cbeb03f9 0x94c0fe491797d2 0x246e55a81fc84a7) (w 0x7f248ecbcd03f9 0x11fc0fe49259796 0x1fe03f81fc88ff 0x7f2494ca7d03f9)) (q (w 0x30ac0fe492b985a 0x1b0e36181fc9267 0x7f249acbe503f9 0x31940fe40498092) (w 0x24ee50081fc9273 0x7f20bbc17703f9 0x2e9c0fe44cf899e 0x7a60f481fc927f))) (q (q (w 0x7f229dc59d0a75 0x2a6c0fe494199ca 0x212642481fc9287 0x7f22bdc57b03f9) (w 0x34040fe494f9a4e 0x6e00d81fc92af 0x7f21dac3b503f9 0x1674472404b8096)) (q (w 0x8362ce820c91cb 0x7f24acccbf03f9 0x167423645bd8b7a 0x12de25b81fc88db) (w 0x7f2141c59d0505 0x167436642398472 0x25765b381fc8d9b 0xdaa22fc59d08bd)))) (q (q (q (w 0x1674075436b8b3a 0x5460a881fc81d7 0x7f2177c2ef03f9 0x229c0fe445988b2) (w 0x108621081fc914f 0x210216ec2dd03f9 0x17440fe48418b3a 0x9ae13581fc8ba3)) (q (w 0x7f24b0caf103f9 0xacc0fe41df83be 0x46e08d81fc8567 0xafa036c06d03f9) (w 0x1bfc0fe42bf8b3a 0x32606481fc8b3b 0x7f2192c32503f9 0x50c0fe401f803e))) (q (q (w 0x28e05181fc8287 0x179a0fec68d08d1 0x5ec19b468d8b86 0x122c39a417b826e) (w 0x11e426f8c8e8917 0x205c10588148dff 0x205465787f492c7 0xaa41cd4965902e)) (q (w 0x1db4402830b12cf 0x25c60d0892692db 0x1ce24b9c911088d 0x18843fc49798c42) (w 0xc0c13b83008c43 0x9fc2ae8ca892ff 0xfc402383530fba 0x11cc467894b010e))))))) (q (q (q (q (q (q (w 0x10dc402840b0c4a 0x65c3ad88bf09b6 0x1ce40c4818f0f2e 0x21e4bf87790332) (w 0x1fd433783b50cf9 0x1f741a6812918e2 0x2b541a981870c8e 0x11c440280870232)) (q (w 0x136c312843708d6 0x1d6c45f87fd0606 0x6240c78797032e 0x21e3bc81990e72) (w 0x34440484af03f5 0x1ff41a687f50c4a 0x1e5c0cb875b117e 0x66439c8189031e))) (q (q (w 0x2f1c043c0870ef2 0x4660188bbc81a3 0x2ef4641841f0c41 0x34439c808704aa) (w 0x10cc0cd873881a3 0x21c0c484db177a 0xac043c0d10eb6 0x66e5e487dc81a3)) (q (w 0x107c3fc81eb12f1 0x6760ce84db177a 0x1e5c0f58c2902c5 0xd2c3fa4163833a) (w 0x6a40a4873884ab 0x20140ce879702c6 0x1ac52887f882c7 0x1a8c12a43b58f2e)))) (q (q (q (w 0x1f741da87fd076e 0x1e5c23480690d8a 0x7ac0ce84c10e72 0x130400d416382c6) (w 0x9560d38c28833b 0x1e621dacaeb15c1 0x215a219cc671816 0x10d209bc78f026e)) (q (w 0xd4404344738cd6 0x233e0ed82ec8c43 0x252e3a781990f1d 0x244c21180a71275) (w 0x17d41818952814f 0x21c49c88710e4e 0x108e49985c108aa 0x29c0ae892b1249))) (q (q (w 0x29449d415d8846 0x244e1e589c88847 0x158c31689190bf9 0x1e5c3bc855d06f2) (w 0x5640a880490fea 0x12e405287b50c56 0x24ec062892b010e 0x2c4c316404988aa)) (q (w 0x1f741a587f506f2 0x17040b1877900f6 0x2f8407b85bb0f2e 0x12442a83d3037a) (w 0x24ac0ae8455010e 0x244c3fc893b018a 0x13a41c589c88093 0x126024887702ba))))) (q (q (q (q (w 0x5bc2d788bf1785 0x1bf422340a58092 0x2a0c16d800882bb 0xa44147800997a2) (w 0xa4636d8468837b 0x1ee216dc43f12bd 0x1bfa0acc15502b2 0x93411a44b98aca)) (q (w 0x39c00e83e4846b 0x2284331462b8d1e 0x101c20584250f52 0x244417983750f4e) (w 0x10ec3cf8085088e 0x2160738723018a 0x18cc315897305f9 0x2a421d80c5010a))) (q (q (w 0x24542f540858f3e 0x1eb445b851105fa 0x40c315801d1716 0x2a421d80c50c66) (w 0x1ea2073c0850f3e 0x102c21286a70daa 0x49a315c169080e 0xbe42f180330312)) (q (w 0x1ea439887ad03da 0x109c3c6850d08de 0x102c20f8653084a 0xdd431584070a22) (w 0x111c48882fd05e6 0x214073834f01e2 0xce062843b0f3e 0x21617b867d025d)))) (q (q (q (w 0x18da073c4db0312 0x12943c8879b0f46 0x6ea093c7a90a7a 0x22dc093412f96fa) (w 0x22f407a80e70f5a 0x4bc32989230f4a 0x1a02019c46b0066 0x1d0c39d85470282)) (q (w 0xedc00883cf0692 0x10243ab843b00d2 0x2a40198d0701ea 0x39e4648587018a) (w 0x244417e84271055 0x5f41a78169088e 0x40c00e83490df2 0xcc054843b018a))) (q (q (w 0x2324008410381ce 0x3c41a7816900d2 0x4601980a90206 0x231405480e714f5) (w 0xa4468140118022 0x26741ae40338876 0xdd4062803281cf 0x1be2008c011091e)) (q (w 0x44054810711f6 0x163a008c0a914f6 0xd2c405403384fe 0x40e186802a81e3) (w 0x44083c48f11a5 0x2a464181048023 0xecc00881070df2 0x29ea008c01106a2)))))) (q (q (q (q (q (w 0x77460340a9896a 0x41e1ba8290820b 0x1242093c0110485 0x29bc223412f8022) (w 0x90e230801a83db 0x86217cc47305d5 0x34c35442199676 0x26c54b84488767)) (q (w 0xdf42ca829108ca 0x26e242803900ee 0x37c3eb888906f1 0x22841ae4409831e) (w 0x208406f8570883f 0x5a4116871a8893 0x202c230c36706c6 0xcf434e87f288cb))) (q (q (w 0x11a420a86a50dce 0x11be2a1836306c2 0x1cf41a9806b0f35 0x1e6a149c46f0526) (w 0x119403d846f869a 0x1e6a149c29302d2 0xa4c40f447380f6 0x1e6c30d84488527)) (q (w 0xd3414984690d72 0x12961a9879a891f 0x1436247835308c9 0x1d7c20487410ef9) (w 0x2f44416454798da 0x1a142a38303061a 0x135e06f84d70d76 0x123c405850d0f36)))) (q (q (q (w 0x143630d8820891f 0x1cf2149c293091e 0x10dc131448f80d6 0x27244114263891e) (w 0x136c0d5875f095a 0x1ac39e843706d2 0x98e1b282630efa 0x123e1ad87fb06b9)) (q (w 0x12b61b283671315 0x207c30d84d71041 0x207a078c0f104c6 0xd8c3f7426380f6) (w 0x57425644d786ca 0x12b606f829082bb 0x98c286836506c2 0x11bc078c0f10fc2))) (q (q (w 0x8640e68b8088df 0xd4c36183730aea 0x139c078879b11d2 0x151e2378293104e) (w 0x73410c87bb06e5 0x11bc27383b51702 0x1e6c149882706a6 0xff42bc43b581e2)) (q (w 0x14bc29c8399096e 0x21b43e78bf1127e 0x15d4273807f03de 0x1eec02241ef8aee) (w 0x23f40f781cb166a 0x1e6c16f8353076a 0xa4c41384e701e2 0x7be0ae854708de))))) (q (q (q (q (w 0x1e6c0f7834d1015 0x26fc26240f181e2 0x2c6441141ef879a 0x1e6c1a5880b09ae) (w 0x37c2b886b3123e 0xa4e41083530f36 0x14441dac8450e79 0xcf427d806b0816)) (q (w 0x15c435b88e71156 0xd9c1b1836101be 0x129407888251042 0xed2149c293103e) (w 0x207c19e806b0816 0x1f5c411877d03de 0x10d4362868509ae 0xd8423c88e708d2))) (q (q (w 0x202c1a9879b06c6 0x7b428882930696 0x3c4412836706c2 0x7be26b84a483db) (w 0x1402149c15d1015 0x7b43f081dd0f02 0x3c4412836706c2 0xed62e6837283db)) (q (w 0x111c4da89d709f5 0xd9c1b0830d105a 0x7b418180f1104a 0xcf429b854883db) (w 0x26d447386e909f6 0xd8c1b0844708f2 0x209c078882506ce 0x144446e43fd83da)))) (q (q (q (w 0xd8422389b509f6 0x11e437485490ac6 0x20940f6882706ce 0xff440f836301e2) (w 0xd9c1b0897a81e3 0x64c322873c83db 0x7e0c4879b003e 0xff61b283670f29)) (q (w 0x11240f6861b1049 0x1ec48889b5103e 0xd343f0879b088e 0x12de1f9801a88df) (w 0x139c412878103d9 0x1f8416f84b7014e 0x5742378465104e 0x320a0aec46f1016))) (q (q (w 0x1e6c19e875f0816 0xa4403d88e701a6 0xd941b1836108f2 0x5760ae88210fc2) (w 0x1b1458c829d1045 0xd8c232882708d2 0x57440f846f06ca 0x7b620c84d682bb)) (q (w 0xd2c40589131046 0xd2c0ae441982ba 0x57420c84a488cb 0x11be1a9815c8833) (w 0x208423784ad0f35 0x10661b283610832 0x1064149c4650525 0x112622484a48833))))))))) (q (q (q (q (q (q (q (q (w 0x13ec19e85830f61 0x111c23c89b511ce 0x207c1b3836306c2 0x3c441488250832) (w 0x208c0538448867b 0x11a436286b903de 0xa4c1a5880b09ce 0x57616f815d067a)) (q (w 0x209c23c86e91441 0x20a41b3836302ba 0xd3c3fb40f181e2 0xf245aa415d81e2) (w 0x7d4584834906e6 0x1fdc273857b0cf6 0x141447f41ef81e2 0x7be25e81ef07a6))) (q (q (w 0x1fdc23083491015 0x7bc413829381e2 0x3c41a487f683df 0x1fdc1a781ee867b) (w 0x1e0453941ef81e2 0xd8e412836706c2 0x16041a8801f0171 0xd8c41687e104fe)) (q (w 0x3c43fb81ef02ba 0x1f8464e8262803f 0x20a41a8879b02ba 0x7e07887f7003e) (w 0x7c413815d0525 0x576228895c803f 0x7be07883510fed 0x1f82131c2ef1699)))) (q (q (q (w 0x1a7a149c35108e6 0xad60e682b508fe 0x1fdc1a881ed0f35 0x208c19e880b01e2) (w 0x7bc239401f803e 0xd941b0829083db 0x20b452a875e83df 0x9bc01585e10216)) (q (w 0x11a424986b90b82 0xd941b3836103de 0x143407887f7003e 0x1b52085c1ed103e) (w 0x20a4288840b04fe 0x20b454185ed09b6 0xd9c24985c107fa 0x42c0c4801f06ca))) (q (q (w 0x2c5c34b410b8fc2 0x17b441641ed884a 0x14440f6882914e6 0x170434289b510f6) (w 0xd842498435088e 0x209400f836506ce 0xa4c3fb401f8216 0xd3c00f881f01e2)) (q (w 0xe3a00fc0f10fee 0xf5c4a286530b9a 0x155c40380810aee 0x24d416b833b0f9e) (w 0x227410985b70b4e 0x7d42738007000a 0x139c3dd40f187c6 0x11446085968217))))) (q (q (q (q (w 0xdcc48680810856 0x3c4085845d0842 0x1c273889d03a2 0xf8c0f98169000a) (w 0x229c2e68720808b 0x139c02282530a62 0xf8c0fa889d0426 0x3c630d801a808b)) (q (w 0xe3c0f6c45312b9 0xf5c20386530b22 0x11720f7c213036e 0x7bc00589350216) (w 0xd2c139893f0102 0x139c5f8889d07c6 0x169a0f7c0f1008a 0x7ce1f184e705f6))) (q (q (w 0xf8c27382fb11dd 0x43422e41f583de 0x7bc1f181f303ea 0x1c442d3410d8016) (w 0x139c29888a705f6 0xad403f41f38426 0x139c0f982ff05f6 0x4340f7889d07c6)) (q (w 0x23bc15e81b683e7 0x2040b583d6836f 0x4340db81f3127e 0x139c1f1804503de) (w 0xbc42fa88c6808b 0x139c04083731612 0x24d41ee88c6821b 0x2c0bb845d021a)))) (q (q (q (w 0xe1c1d5838b07ae 0x139c040893f06e6 0x43627387bb008a 0x1142df838716a5) (w 0x5ae27387bb11fe 0x9120dbc10b14da 0x2cd40bb83490016 0x2414107826d17be)) (q (w 0xeac1c5891b0a2e 0x114273836d1612 0x4340b582570aa6 0xd6a022c1b70216) (w 0x20ba085c17f1112 0x1afa086c7610dae 0xdca0b5c28b0326 0xf241b941b78ba6))) (q (q (w 0x7ce6598c3e83df 0x19c0fac1eb0ead 0x84e214894c841f 0x2202122ca1902fd) (w 0x13941768c670072 0x95e00f88b90cd6 0x11203fc4e700fd 0x9b61cb849908aa)) (q (w 0x9be402889b10e5 0xaa139c93b0089 0x19f46358293911a 0x328439442b585ee) (w 0x1cc30042ef9072 0x2eec178c01f00f2 0x191c0628c0c85f7 0x1d4133825685ff)))))) (q (q (q (q (q (w 0x95e06f84350d7e 0x15a4454820106b1 0x137c2e28aff0ad6 0x124c2d68839059e) (w 0x124424b843b0022 0xeac1818acb09f6 0x17b42f8839f0a22 0x219443584df0c26)) (q (w 0x26d420a896b0dce 0x80621a8685088e 0x126c167c9770539 0x1af219dc43f093e) (w 0x25dc253832115ee 0x32243e44321803e 0x5fa19ec1af036a 0x32f2174c2e90c5e))) (q (q (w 0xd2c1b0c169069a 0x841cb83e286c7 0xd343d4402184da 0x182c2b9426d819a) (w 0x541ef803d04a2 0xa640b285fd012e 0x18a448c817f145a 0x19f433f888711e6)) (q (w 0x32f42c34165803e 0xd9613284d484a3 0x56c09488190d9e 0xd3c0b4814d02aa) (w 0x92c1038c8a86cf 0x135401586cf054a 0x21743e884850962 0x7c18f88190f52)))) (q (q (q (w 0x206409485328717 0x56e1b3880502b6 0x108c42380df0909 0x20140aa87a90252) (w 0x1d2a0adc15b06ce 0x62c0c68367917e 0x56c0c5c78b0f52 0x2d220a6c14d02aa)) (q (w 0x18641ae835b040e 0x4c40fc41558d0a 0x56e3b687a90982 0x56a0c6c4c10315) (w 0x56e49d80f701d2 0x24641c7c7250b75 0xde43f5862d053e 0x320c194439781be))) (q (q (w 0x17b410e82b9075e 0x39a10ec5bb0be2 0x17ec38e868506a6 0x1ea4028821d0b82) (w 0x13044e4878b072e 0x56c423881908b6 0x2f840c34051900a 0x105448c87250b76)) (q (w 0x53422d800b000e 0x1440c680510312 0x6641b3876c80a3 0xac260878b032e) (w 0x16ea073c2df111a 0x56e22d82bd0f0a 0x56c402805101cd 0xd2c4cd836080a3))))) (q (q (q (q (w 0x39e0a6845b00a2 0xd2c0b487370b69 0xf642dd847109d2 0x210c22d85a701ce) (w 0x534003800b00a2 0x942028c051069a 0xd4c04f40e786a2 0x1e2a04fc74b1072)) (q (w 0x56e0c481a50fd6 0x62e3c5818b0fd5 0x56c08e8031098a 0x2c5f080a1053e) (w 0x1ea406f87a9000e 0x201440c809f06a6 0xc602882c305a6 0x28451c819f0241))) (q (q (w 0x20e4003800b17c2 0xb4c0188169016a 0x211c02880e70586 0xeb42f888728063) (w 0xc4402876d053e 0x14416182d3108e 0x5a204fc34f0063 0x20e4018809f0c9e)) (q (w 0x27e0578c808063 0x2c5f084950061 0xc6a018c0af000e 0x20641a781691982) (w 0x92440c40b59336 0x62c3d440e790d6 0x37c08ec8190982 0x211c05a88050f52)))) (q (q (q (w 0xa7c073816906a6 0x2bc0a680311336 0xe1c07c4031813e 0xdd407c409f9392) (w 0x2d625a89a4815f 0x206455185a10bf5 0x105438d87130ce2 0xedc0b48cc105ee)) (q (w 0xd24028886b0976 0xe2a073c14d1336 0xd3c07340f98262 0x7c29284d281cf) (w 0x4c605a80e68243 0x4c440282a90635 0x266c02881691982 0xd4c40c814d016a))) (q (q (w 0x56e33884148263 0x19422388eb037d 0x1f4418483050c0e 0x7c40c87a910ba) (w 0x21ac11482a912ce 0xcd419988191336 0x14415480c502b6 0x20640a680b50262)) (q (w 0x3340c88b8882b7 0xc416b82c28317 0xc2c0c5403180a2 0x56c05880bb0eda) (w 0x4c43d4881900a2 0x53405a82df0062 0x144048813101f2 0x2c407388048163))))))) (q (q (q (q (q (q (w 0x39e1a580b1816a 0x219401380af0415 0x2c41a4886b013e 0x2d44cd80e702d2) (w 0xd8404fc051029a 0xb2401840af8696 0x1ea4057809f1072 0x2c626f886a8063)) (q (w 0x1ea404f82c91071 0x37c057811c813f 0x206404f88050552 0x211c3d48051015e) (w 0x21cc3c984c4816b 0xe6c3c583030622 0x1ea43b680cd0966 0x201415484690c2e))) (q (q (w 0x228c05d80f881cf 0x534048809f01ce 0xc402880af1032 0x1072018c0b508ae) (w 0x6240c3409f86ae 0x3940d08186816b 0x3960a680310177 0x211a018c3510061)) (q (w 0x25b406284310c7e 0x2bc40c80e50062 0x30142fe403180a2 0x33043898051876e) (w 0x135417b83450446 0x2064018812910a6 0x1c0a9835302d2 0x2ee05d81470f16)))) (q (q (q (w 0x27ba072c0f704e5 0x2ec3b6878b0616 0xd4440282f70cfa 0x175c334874a81cf) (w 0x2014185835302d2 0x39c05d876d06a2 0x39e0ee83b28177 0x1c0a07bc0e90d8d)) (q (w 0x7ac64b40f98e46 0x2ec3d48c291072 0x2ec31887a8823b 0x4c608e81a90e96) (w 0x4740d486870e95 0x7e20a3c0bb0f52 0x4c440281470fd2 0xc408e81a70eda))) (q (q (w 0x161a08ec0bb0f52 0x51e40c81318a12 0x6443b68bc70e05 0x1fa415482e8829b) (w 0x2974242415b9032 0xc405d87a9023a 0x61e05d811d063e 0x187c06281ab0125)) (q (w 0x1ea40c380df108e 0x1ea441c8c970176 0xd2c1c5418b8176 0xc452e80910bba) (w 0x1d2c08e80bb0f52 0x61c30f818b0e46 0x125205dc0bb0f52 0x7c117411d81d2))))) (q (q (q (q (w 0x62e00f86f4830f 0x18320c6c01f0c15 0x7c348419f803e 0x6a600f8600834b) (w 0x2ed20dfc01f0c09 0x7c0ea41f9803e 0x87600f849c83ab 0x256a0f3c01f03cd)) (q (w 0x7c032422f803e 0x94600f870a80cb 0x18da15cc01f1959 0x7c3df42bd803e) (w 0xb4e00f83c08587 0x103216bc01f082d 0x7c0014329803e 0xd1600f83e68007))) (q (q (w 0x26a031c01f00c5 0x9c17c401f803e 0x1ea204dc80502d2 0x19f404d835318da) (w 0x9b4402830b05ee 0x1c3441c426d900a 0x9b217cc9c90796 0x3bc233876d0566)) (q (w 0x1ea407e80fb02a6 0x3f649d845505f2 0xd8a0a9c34904d9 0x54e3b681530c36) (w 0x7c2136c0fd0035 0x27842e0878b0342 0x5a415a8613177a 0x26ac1a483730696)))) (q (q (q (w 0x3f4429826d0c36 0x54c24a844d0876 0x6245cb801a82a7 0x3f424a844d02a6) (w 0x169c1ba8c8681fb 0x26d4176829f0922 0x5a4013844711d6 0x4406288650696)) (q (w 0x186c1a4880501fa 0x13207ec34b06c2 0x5bc0ec404d8696 0x7660b788f082a7) (w 0x14620f8c24314f5 0xf3c4d2424382de 0xace264854484db 0x135217cc7ab0165))) (q (q (w 0xa2c4f9434b8256 0x13921b0c0b906b6 0x21ba1b1c0df0baa 0xbb21b3c8031136) (w 0x684208438b8556 0xeae1258b5e872f 0xd621e0c8a106b1 0xf9445b85671452)) (q (w 0xf2e17b867d0f5a 0x11a21e7c07b1075 0x1c8c45642b38566 0xd3c0b481430566) (w 0x15443dd42b39a0e 0x264c0228a891386 0xacc58c842514a2 0xcd200ec01d06a2)))))) (q (q (q (q (q (w 0xc7a159c333007e 0x12120a6c7a9029a 0x5f21ecc4b105c6 0x1ebc1eec0c5181a) (w 0x1fa440c82a902b6 0xf7e01d884a82b7 0x181a1f1c69b0bf9 0x139c49a43e58352)) (q (w 0xff6345880487cf 0x226a206c4f90b51 0x31ca20bc99111b6 0x6fc0714297852e) (w 0x1c4448807701c7 0x108628886d48833 0x1354112822b045d 0x108e21a8619066a))) (q (q (w 0x6563c781950e9d 0x1a4a215c4e71669 0x24040ce4431837e 0xe9c24a419d977a) (w 0x2c340a240c38186 0x2184211414585b2 0x51216cc30d0612 0x125a0a2c0fb1742)) (q (w 0x3c07d8bbd071a 0x3ec0c48093028a 0x3ee27487268127 0xec40498bbd0165) (w 0x7ac03341459292 0xbe0498145005e 0x602049c093041d 0x194c2608bbd03e2)))) (q (q (q (w 0x47c4a48007017e 0xbc0c4809301e6 0x62404980f30186 0x1c22017c02f000e) (w 0x12bc0ca40938982 0x23ec08d842d057e 0x62426d84bd0822 0x125407784c100ba)) (q (w 0x5642998086817f 0x1154017812906a2 0x1aac007402f817e 0xbc260818915f2) (w 0xbe04980bf0896 0x22404682170069 0x2260c489e0806b 0x2b52046cc290339))) (q (q (w 0x23400780ef138a 0x62404484db0312 0x9fc180400f805e 0x65c185878b0113) (w 0x191402e8437010e 0xd4c0b4818906a2 0x3c2168055001e 0x33b4299400f9292)) (q (w 0x1dec0c7879880ab 0x2fc02a8086817f 0x3c0178143058e 0x2ec35740c38cca) (w 0x3be4f084388177 0x2cc01781890119 0x1d22007c00f0186 0x16ea017cc3b0326))))) (q (q (q (q (w 0x26aa061c44d0b9a 0x3c4a4411b824e 0x1360268168801f 0x21a08fc11b1779) (w 0x692093c169069e 0xb141a041458c1e 0x6061dd85e682b3 0x624107825511d9)) (q (w 0x1f7c5558588832b 0x21fc24885110a06 0x1b1437786130bda 0x1b9423482f7091a) (w 0x55c2358471031e 0x75c45f842d01d6 0x27840598111063e 0x83c26d806d0816))) (q (q (w 0x232036c1950312 0x62426d806d0982 0x27cc0c9888a80db 0x3c1a6806c811b) (w 0x25141ca8baa801f 0xb841994005800a 0xbc430384d9044a 0x1b632b8309060a)) (q (w 0x3ae2428b29022d 0x7e2088c0df0019 0xdbc025419d80ee 0x4ec24241a585ba) (w 0x5c00c820a83e3 0xfc020871a842f 0xbb414f85a4807f 0xfaa020c1dd0f96)))) (q (q (q (w 0x21d424242bf83a2 0xed2162c1630ffa 0x63432142c7878a 0x37c35042dd83ca) (w 0x25ac1fe836a863f 0x5243a14353882a 0x19f4247436b8f42 0xdbe20a867105ee)) (q (w 0xe3640186eb0ff9 0x58c3fe880f0ef1 0xe9e264836e872b 0xf8420b81630ef1) (w 0x215c18684088763 0x165a1dac7fd0f06 0xdb41cc428f851e 0x200c0dc880486db))) (q (q (w 0x37c05287f88733 0x55613c8154814b 0xeee271819f0da5 0x2ef21f0cbb71775) (w 0x164c01543eb8a6a 0x1026257881c87fb 0x22c220bc9911011 0xa94103842d8ffe)) (q (w 0x2e402a88990056 0x10e620a86710712 0x38a224c66702c5 0xab42a1838d0632) (w 0x10e402a802b0366 0x1ec00684490712 0x1054338807700e2 0x5a41a7841702de)))))))) (q (q (q (q (q (q (q (w 0x50420a807b0ce2 0x324417c40e38812 0x5bc07183898312 0xe6c03b825081c7) (w 0xd3c3fa861f090a 0x2edc3bd87410b26 0x1a1420a891f120e 0x205c40e8071086a)) (q (w 0xb56071804505aa 0xd3c1c6ca9906cd 0xb540a0807b02d2 0x105421a891f0d0a) (w 0x5bc1c480e3008a 0x6443a0876481c7 0x1ff216ac16f02ae 0x1ec0b4834f0206))) (q (q (w 0x38c42b82d50873 0x37c139817c81c7 0x19bc0be4449818a 0x50400680c5181a) (w 0x48e09186728897 0x11461a7872b02d1 0x1cec229c7230eb9 0x33e03480cf08c3)) (q (w 0x119623486b9103a 0x48a233c61b02f9 0x105448f84650282 0x5a4674817d087e) (w 0x1fe2091c451069e 0xd1a228c83d1136 0x44c5bd877b04aa 0x5f421f8395145a)))) (q (q (q (w 0x1ae434284510c36 0x11a421a891f0c2e 0x44e0718123082a 0x185c4488b7b07b9) (w 0x50440484170cee 0xf7610e865e8247 0x1cec214822108a5 0xaa20bc2f700d2)) (q (w 0x38c40681311942 0x5a45c18ac688a7 0xe462298391069e 0x5a2232c2210eb9) (w 0xe440be834f082e 0x114a1c8c453103a 0x4c41c844178c36 0x42e0a9810a8263))) (q (q (w 0x1d7411086b10575 0x29941ba810b0e82 0x1fd43f180df084a 0x4c40be8453103a) (w 0x200c0b188d48723 0xe44022816f0222 0x4c4089841702fa 0x44e39187648223)) (q (w 0x1a43a184290442 0x5f41a7816905ee 0x44441888570c36 0x55405c413181c6) (w 0x1d04110876482ab 0xed43658909084a 0x38c418861b02fa 0x1ff41548857061a))))) (q (q (q (q (w 0x88608888110262 0x2994356837504e9 0x319c09c801703f2 0x33a40be883f09ca) (w 0x19f444389090d62 0x1ff418682211136 0x20c440888570262 0x44607181110f8a)) (q (w 0x5bc41d87410dc9 0x4c421484da8263 0x38c088818905f2 0x14cc40440e382de) (w 0xb2440641118282 0x8860f580bc83f3 0x9d621a86850c45 0x38c1c8c2c91072))) (q (q (w 0x179c2c287d2876b 0x18417b87050b86 0x20743fa87e31032 0x105c2578110882f) (w 0x215a088c0e3076a 0x44608888310872 0x5a439487230b25 0x38c40c8763069e)) (q (w 0x105e088844b0222 0x105c21cc27510a5 0x22340ad441781c6 0x105c08880e3100a) (w 0x48e091881c82b7 0x5f421f80df1241 0x101c30d83b706ea 0x5ac39d8427005a)))) (q (q (q (w 0x105c0ad87f50fc6 0x10fc1d8415b8222 0x56c0a0861b02fa 0x48e20b81110246) (w 0xc3430d883f1711 0x48c40888570ffa 0x532088c111082e 0x444071812382de)) (q (w 0x6341bf84cc82b7 0x1fc427086d10316 0x1bac3e387ed0946 0x11a435c86c50b86) (w 0x204c3db880d103a 0x504337418b887e 0x3c324815b0316 0x1d920adc4f70222))) (q (q (w 0x55c0c5c29b178e 0x4440c8816f02b6 0x3c337864882b7 0x56c230814106ff) (w 0xec608881930322 0xa6a20bc2550ead 0x6440ad83b10226 0x119a088c16f0222)) (q (w 0x20c2089c00d01be 0x226c3fa415b8592 0x10d4342881d0763 0x112c0a0838c8897) (w 0x11a436284350d0a 0x114e1da821a871b 0x1a14229838d08a1 0x44402283b5086a)))))) (q (q (q (q (q (w 0x13c4279858a871b 0x38c13a8146876b 0x1120a3c0e30872 0x51c22542758222) (w 0x44e08988088873 0x200c00680d70585 0xc5418b87ff0f66 0x5f40158141061a)) (q (w 0x9d421c81130c36 0x51c10d8147071a 0x1cec5e3875c801b 0x64c088816f0286) (w 0x1d3a089c00d0322 0x1f020a3c88f178e 0x1141a78169047e 0x56c08881130282))) (q (q (w 0xbc5e3876a82b7 0xbe0c8816f0286 0xd6426a82771305 0x86e0a084350d0a) (w 0x86c0b4827f0b9d 0x206c1868c6703a2 0x4440898123005e 0x10d43358649010e)) (q (w 0x340ad8275001e 0x5bc0a1818b01c6 0xbe00681910222 0x38e24f849b05ad) (w 0x44e0b784170285 0xe1c01a804707b5 0x23243918059080a 0x9d40898427128a)))) (q (q (q (w 0x4440b781430312 0x2e2006c02f001a 0x20cc3de806507c2 0x10d4342807b00ea) (w 0xbc1b280b8805f 0x7e467d834f02d2 0xd60f38062805f 0x11e119818d0c95)) (q (w 0x218440483a710e5 0x1c403b82d280b3 0x44605c82850512 0x21843ec880910e6) (w 0x27241b48c1c8227 0x14b4558851682b7 0x5a20c5c9c9097a 0x340c5887902b6))) (q (q (w 0x12bc02c881c82b7 0x1662a1802f02b6 0x12f455980a9118d 0x9c428b40a989ce) (w 0x272425e852d1612 0x62e273887082b7 0x56e273815b06a9 0x40c3bc812b0909)) (q (w 0x40c0b141d18226 0x56c225811303a2 0x139c053817d014a 0x5bc0068059005e) (w 0x319c15f82f28227 0x114433e89090d62 0x10ec08987f91942 0x5f4052818b118e))))) (q (q (q (q (w 0x164273802f014e 0x1bc44e4402f801a 0x272447d8b5880b3 0x340178113879a) (w 0x2344b3873a805f 0x5bc049408d810e 0xbe017800d02b7 0xd3c0b484af128d)) (q (w 0x7460b784350c32 0x19f409583d90fad 0x24ec0be41f985ee 0x6bc67887d08437) (w 0x6760ce84848467 0x3401784c103a1 0x12f425f804a83a3 0x9c645f80bc8097))) (q (q (w 0xe4413ac9f11391 0x50a15fc00d005e 0xafc0e882d78982 0x3215fc16f001a) (w 0x7621b2c02f04ea 0x33040aa41d98982 0x188c21a881910ba 0xbdc1a7867d02d2)) (q (w 0xd940e8802f05be 0x55600682bf03b2 0x25416141d18896 0x1ffc3d981d9859a) (w 0x4ac0fc897d06f2 0xac05c8675040e 0x10d430c84690c2e 0xb0e062893a857f)))) (q (q (q (w 0xafc0b181031035 0x19f4137836703a2 0x554017836505ee 0x2234186881a83a3) (w 0x1d721b4c02b06cb 0x2344b38387917e 0x64c0c8808706ca 0x3c32480df02de)) (q (w 0x74413a8155010e 0x1cea046c00d005e 0x23416b4155870e 0x360b7800d03a2) (w 0x504032884d0c0d 0x7461b787d4811b 0x152a032c0650c0d 0x4821c3c2290ad6))) (q (q (w 0x4f409c82a503aa 0x5a44ba823f0492 0x48643787d910c2 0x756114824f0a95) (w 0x8a63c387410ed1 0x32c063805f0319 0x70c303828d00c6 0x31e1e289ae80c7)) (q (w 0x11a065c3df0695 0x92c01d8015055a 0xde44be81b104ca 0x186423486170696) (w 0x92c0314047886a 0x185c0a08509066e 0x81c21a861908d2 0x19f45df835b0172))))))) (q (q (q (q (q (w 0x130442b424f85ee 0x1e3c3a08771049e 0x1f6440e80b9008e 0x150c257858110c2) (w 0x93e2b18950808f 0x18e103831300c5 0xb7c09585b90639 0x1dc43a082bf0f1e)) (q (w 0x754090826100c6 0x81c30b86190dce 0x137c21a84150056 0x207443780b908d2) (w 0x3443087d910d2 0x18e2023c0470b02 0xabc32e85f90ad6 0x1edc409830d062e))) (q (q (w 0x2edc2d4809d0056 0x124c33e87130dfa 0x205c2f782f7088e 0x12bc02340638b86) (w 0x21842a181d0808f 0x21cc40e84c902d2 0x11c25788731036 0x2761328586808f)) (q (w 0x7a090c6750055 0x25841b941d182f2 0x1c8c39c41d5870a 0xa141448000855b) (w 0x1f941ae8c6b059a 0x18b444386710cfa 0x5040128891048a 0x20241ec802a8003)))) (q (q (q (w 0x1f9414f84ce804b 0x504448862d0ce2 0x29443888494848b 0x9140628497070a) (w 0x712122c81d10ae 0x10141e883c5089e 0x40628d07129e 0x33e441e824510e6)) (q (w 0xb7c43080470a86 0x207442b8141004a 0x81c06b83aa8003 0x121426a84b10056) (w 0xb7c000817d0172 0x207442b8141004a 0x54a000c04710c2 0x31c202411f823e))) (q (q (w 0x47c43340c7929e 0x31a08fc16f096e 0x203424280c7818a 0x21344654245823e) (w 0x9ec13c8095059a 0x1214258802b0a12 0xb7c1a781690172 0x11c1648245023e)) (q (w 0xbdc33e83b0848b 0x135418b842c855f 0xabc05c835b1136 0x2edc2a1807b00e2) (w 0x408f82f70cfa 0x1142157c245008e 0x47c24282af018e 0x11c12282f70cfa))))) (q (q (q (w 0x1d042128464848b 0x1ca410e8afc855f 0x1edc409834f02d2 0x4ec17b867d176e) (w 0xc4c14280b88627 0x5f440882af0fd2 0xdaa189c15305ee 0xc763a087e90e46)) (q (w 0x5041ad83190eca 0x54c16488670626 0xbdc33e800102de 0x1c8c2f24313848a) (w 0x3154164880d069e 0x13521bcc48502de 0xde405c809d813a 0x942189c2450626))) (q (q (w 0x319c365813f03c2 0x20443fa87e309ca 0x786023800d102a 0x12c426a80d71751) (w 0xc5c15087ff090a 0x78405c835b1136 0x185c4758bb70626 0xbdc23484470cfa)) (q (w 0x11c000824502fa 0x20642b2876e8003 0x26ac4a783c3048b 0x121406281fd101a) (w 0x205c17b86ef023e 0x3440e88151022 0x8fc0470002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150643526331619606559),(1,23575750736072334194589702),(2,8634116677870652891271),(4,1121528813869957288),(6,136354945515551),(7,1761313),(8,14161666199),(13,119861197521010),(14,71032029692176126243299442),(15,2312449737668424247267662166745110),(16,1058472920454586482),(17,7933045807684426907800),(18,74960115971414232133787674),(19,8855473083357954695207),(20,1121528264047370440),(21,458784),(22,13893189777),(23,1117021915707818015),(24,131956093378672),(25,1657386792259289135),(26,7890565455356656166736593024065546),(27,1116992773749473310),(31,58830448975883),(32,7261870192064704909931283600498710),(34,129208120197234),(35,1116994969887047711),(36,986406528108871734),(37,127008291610738),(38,132505043869742),(39,136351656902688),(40,208922981253195),(41,13651694059682874056754),(42,8043492070648114012215),(43,72845454887184322930147357),(44,1085494518487834826),(45,75264524655623515695136942),(46,14429650968),(48,66524144861216),(49,70730646787465771976441888),(50,2028387053007461865898507810070534),(51,86871888822305),(54,71950834196086004564417656596814118930),(63,9150643533478043730034),(64,129207784546474),(66,2039840),(67,12214255649),(68,7583760431),(70,4421711386238358975924283461820422),(71,132505043984537),(73,14698135585),(77,72544035498902454085812246),(78,100609273765914),(79,777520040665255825968759955489),(81,1121525515335147634),(82,66196289502177125833367575),(83,8338914727845095194738),(84,614090803705735660668745564274),(87,1080984319642722416),(88,8855491060922825105507),(89,86871888756769),(90,87421510402081),(91,86871082917935),(92,393248),(93,8855058725804159402039),(94,113260302041135),(95,837756402578964513),(96,1116992773346951200),(97,1121514519010885746),(99,1058464123824521239),(100,9187564043225106022514),(101,2150183023828508648882609380909085),(103,6937096647844650548428113963245599),(104,12214272054),(113,299611715936464695078293176336),(114,8671010164365583343730),(115,93696215596118192817561625),(117,968323949811458074),(118,1558295504352665631),(119,8855378520965825953936),(120,127008224501874),(123,118207768846450),(124,8855369487375137636385),(125,9150639029330808291442),(126,1080982120619196528),(129,8120623136),(130,34155954681116278529400854),(131,109407246106646),(133,65893320060385040317800470),(134,86446092236734625036361754),(135,616566986015657720641381187614),(136,279804674938837614119545471007),(137,129208120205519),(138,7600896314770914394139),(139,6107578394),(140,86321931624585),(141,14430101705),(142,118211594100883),(143,614084153875655335474991726623),(144,1116992773615255580),(145,131948911796255),(147,3624255521),(151,118211393142935),(152,1085480765128712223),(153,11807033199948064874528),(154,13423067166),(155,9150566931048664883227),(161,86871888511009),(162,247613398103517349159771635746),(163,9150296715620778254352),(164,7583555601),(166,131951999451169),(168,8670956121169920614514),(169,981886983817388059),(170,986390576868032528),(171,981871590655082529),(172,465521978768795551508016021619),(173,14697111583),(174,1121520566727778418),(175,886401642377635721902182555727),(176,1080947476607008792),(177,12215099446),(178,6510930813380877811617714931998746),(179,1085496717980688557),(180,1425454),(181,62126165319697),(187,8338910223695174844530),(189,114860719424477891580616733),(190,14362820694),(191,1288047087694594070),(192,114861826256151610177495096),(193,931042135182645058132087799841),(194,16174915760),(195,264949393471234821048244518918),(197,1058472920723660914),(198,1823976541990764550),(202,13892829217),(205,100059182383134),(206,123615579906890551083130902),(207,1841990940500246534),(210,75264155653179249926963314),(212,1751918947952836614),(219,1121531011081502901),(220,925803),(221,132504574214174),(222,1121528813869998255),(223,1769933346462318598),(224,8486322008206566809616),(225,14905419600110310195234),(226,1080993112984207494),(227,99515601338502),(231,194621209362531),(232,2312449737668424247267662166745115),(233,16174538909),(234,7933032308981514813554),(235,13490135185),(236,145657469588912281005942810685676963708951),(239,14295646322),(240,421997659913390385221549134024715750604831),(241,72544220164525770350887084),(242,10847144907794660253702),(243,14351814606019314769930),(244,9187537021625127215218),(245,1286289),(246,1121520566324584562),(247,1058466323184050376),(248,409845160357314579),(249,69520835506141546326384679),(250,86871955931169),(251,927828394321231905),(252,265742616732360733),(253,62678270173213),(254,58829979639834),(255,711647909116117022),(256,616567892894606993431076954224),(258,7302553858654636807934968194465862),(261,517972787932479526),(262,1117005965138223182),(263,10604445729),(264,136904701657257),(265,1085485721588998279),(266,136905372598441),(267,63229100089351),(268,1085496717980836020),(269,986390583042785366),(270,1823983689890258962),(271,128103306305670),(272,113260302147631),(276,1085493960878817304),(279,247605841542286926641138581510),(280,247605539200129040543652315146),(281,1360219032015683619),(282,10994750418568285085706),(283,1080993118353580171),(284,1121528813869965426),(286,136355616964813),(287,58827831894042),(288,1058470171138973835),(289,819738698756382743),(290,911196411326229780755634774074),(291,1396146123604959254),(292,58827831918639),(295,130299912978464),(296,34456525915544701768908806),(297,9187577556224219463794),(298,13892821145),(299,282276625233717865230715060255),(300,131951059394592),(301,1121528813870252205),(305,9187564045424867795058),(309,1121514519010951282),(310,14698537099),(311,11807033231835310981152),(312,986401578696253487),(313,1058472920454709362),(314,132506856513755),(320,126458534871087),(321,7505070978810781986970028349177906),(323,55010072661427373574668305),(326,2271877479334687806636249575604240),(327,1085497266528444589),(328,47834259308566),(329,1117024661197946912),(331,1085494517749325969),(332,190221619118106),(333,981871589849776161),(334,190221619183690),(336,8043618185727237677083),(342,932345188691918864),(343,8356949506372197828942916441554976),(344,11289920813158069854226),(345,172627285393419),(346,1117024661197414432),(347,102816485367922),(348,14942272559708702466054),(349,12618117929805699014681),(350,544997684030275618),(351,74960116133570208810139679),(352,837769598330101906),(353,120410952581143),(354,8043600100958507622422),(355,75264672234066509316030578),(356,12281569311),(359,57491139283988454287905019370192125958),(360,111230030895630445860749342),(361,16616546745664767841152858179516841990),(362,1085487363003785247),(363,120407127375905),(364,74955577788643125043085318),(365,522480784801194034),(366,252553672137058329290067755014),(372,16926990841650492131721238),(375,74962256181103973447884832),(376,1751943688910815250),(377,1540278906820018198),(378,9187537022178641166450),(379,413),(380,1085454381278830623),(381,30226060310143497289351186),(382,1540279456911474710),(383,1040445325590577175),(384,458800),(391,1121524415823773900),(397,3959832618),(398,4422077856993208790211118036672539),(399,93695994163116321102151711),(400,31606311088120755985713068891482926538666960633862),(402,136901345615986),(404,15053052125886106181711),(405,225322014140726817328243908630),(406,30789479956497),(412,517946396431958042),(413,470970902724739800220033610110802264735750),(414,1612415116274950179),(417,66528171720760),(418,940871004143085929498698784802),(419,9150422813659485626426),(421,32438411845661),(425,4868357730336064831845895062315120),(432,11807033199946923647008),(433,26297162157928485549760538),(434,9150666053125581250615),(435,11807033228536776048672),(436,9150666053125581234208),(437,981871589849964634),(438,963883583713894534),(439,34760528474056617219178528),(443,4243215057748501389391),(447,63228025774106),(448,1657386792527724591),(449,12027664488512367419398),(451,1630361895557357613),(452,132501754617887),(453,11437499269896189689875),(455,208921303597170),(458,104580126996799920915529759),(459,132505849290905),(460,131957100298294),(461,30790016974870),(464,1085496716705767594),(467,34760786755517787174002720),(470,544983387359035417),(473,11437526309087280939033),(474,202317723639856),(476,2028466291749516073564784185065503),(477,34458297014635613919461382),(479,12175256455500821782538),(480,11806997157955764682782),(483,810742502202261534),(485,74962293083586130948579358),(487,7600770210675497902111),(490,1657386792460615727),(492,2176972536115204710426),(494,1382630926407950354),(497,1711540485686140954),(498,247603725516224686323537100806),(499,71032915243979706371031154),(500,596757829582484924594896044208),(501,136905372803229),(502,16711614624),(503,968390482010407057),(504,16108069005),(508,13892821137),(509,66528238829624),(510,1116994972370288672),(513,113804889907271),(516,136351925035066),(518,111829918476949987696984103),(519,4464621020979418177569),(520,16175030432),(521,950380),(522,416),(524,389298149470488493894053819065873750753298),(525,132505849684173),(526,777520040665255826518918438959),(527,11806997157955764486174),(528,128100688592944),(529,30225322453890247807942662),(533,71032952232041246404968562),(535,1121528812594897041),(536,1472695771055865862),(537,767579045237236939775961128998),(538,432),(542,481935193746874447),(546,1121528814071668943),(547,420),(548,71032915135853724371771415),(549,1116994974383554592),(550,118211795902578),(554,120410953375858),(556,1017931725836279922),(557,120410684416114),(559,8080637785666051260531),(560,932347381339586576),(564,428),(566,134704335847539),(570,708174246064032567532456902743),(572,424),(576,1085496168627437740),(577,136905372541043),(578,17594266632214),(579,114860719424482289627127837),(580,66528171925611),(581,409872650027286557),(582,136349911769116),(592,968357486459609111),(593,104584701379487241093767187),(597,544999334170386520),(600,3959832602),(604,517976086736068650),(611,62129588420650),(612,7583686688),(616,517972787932512298),(617,26391433527334),(618,3959767066),(620,7870322672225898957079418149060642),(624,194620672491619),(625,194621209395299),(626,10551929453568162258970),(627,129208120270962),(628,15705358563),(629,15436898419),(630,15705333875),(643,8560329705974331482318),(645,544997681010171936),(647,120410348306460),(654,11437373171306787553299),(655,132501889859614),(657,927843787483856943),(659,9150670556728431083727),(660,891425031574052344718489354278),(665,63225878470682),(668,1085494518957547689),(669,8855473049823051710520),(670,544997684231733304),(671,7785554027),(672,86446239720617418101612566),(682,13892837533),(685,8670987641972487217325),(687,136903225057395),(691,66527433523256),(702,544997684231667760),(707,1499182),(714,463919145969901590),(716,1121528812326428718),(718,968361891083722866),(719,1121528814138876111),(721,1612345298024603689),(723,124258908258418),(725,1666466566462398514),(727,963870386419859479),(728,1080993118353334442),(729,1085496168627699919),(730,1080950781652107311),(733,134154512908402),(734,616562451916671906465533198450),(740,1302574),(742,136905641074802),(743,481917599413043247),(744,38386042735230309766337391595998986354),(756,25503408312),(759,8634112156672665083962),(761,136905574121529),(763,103367400792108542871592982),(767,1531950),(769,3691249689),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(775,15089887040847405711394),(776,1117021357562339383),(777,1121530463741853896),(778,1121523862779265176),(779,3514655),(780,3547451),(781,15503909071),(783,83566574952471),(784,10670751777),(786,119860995817628),(787,8523413693780991590574),(794,13208918209852317950050),(797,3187043),(798,11031603344631304355874),(802,10738704529),(803,14362787926),(804,14362001441),(806,8634112154473641828406),(808,1080977165501472815),(809,14228791503),(810,3481903),(811,3547439),(812,1080993118353580239),(813,1049465171444646094),(816,91277847448039477437923375),(821,3547447),(822,16174547101),(823,63228026216474),(824,3416379),(826,1116992773615460380),(828,9150638968851158327395),(833,16712007795),(834,3547457),(836,2028466291749516060052333485178886),(838,1693419988063158328),(844,1035908187906162790),(849,1558295503815794719),(853,14228390033),(855,1080944184179867760),(858,9187577553474702426318),(860,3514711),(863,3758489632),(864,132505178193967),(866,3514715),(868,1116972981198831736),(870,70730646661362233630933022),(876,3948067152569081397327),(879,14631379100),(881,1010267275345448851108805279782),(883,3416427),(884,3481963),(886,396364600662482975),(889,1085497266461343889),(891,1058472916629209118),(893,25503375468),(894,3449203),(895,517973337956999210),(896,190229135450138),(899,1445673074652561430),(902,12550004767),(903,132506856317129),(906,950359037580492934),(907,11806461172968749006865),(908,16712007737),(909,58830449360938),(911,11437233557518913232918),(913,13892788369),(915,1117016966630621298),(916,62126165450784),(922,1414180314733232157),(928,16174522521),(934,409868250168680467),(938,1035907085977788447),(939,86871620321313),(940,9150666053128802877545),(954,72846488431799449416040480),(955,1612416773058781222),(984,108),(988,837749804301860922),(989,15168348274),(993,127007485730951),(997,108202661326189092844003375),(999,98968060395688),(1005,8486488680436583743688),(1007,1053928081825472543),(1009,1116994974383554617),(1010,1414180314733232159),(1011,1116978477548183583),(1012,8855419042361449373723),(1013,2176940998273362272278),(1056,1666451723256750181),(1057,842271545871089778),(1060,1121528264047370354),(1064,819742001720664094),(1066,986406529451376754),(1071,931005871429635979609993838622),(1075,8043708259925788049435),(1080,124259512524914),(1086,196819561537571),(1089,1035907085977903135),(1090,7505070978810781734718419558088734),(1093,1116992773749678110),(1094,1117024661197946937),(1095,1116979579208007713),(1097,129206509478033),(1098,7933045807683017572498),(1099,1121528812259319953),(1101,175929981067296),(1102,1058473471284658290),(1103,11807033219734508593184),(1106,1666398390298755122),(1107,9187537018878160076914),(1109,3481959),(1111,14316384944985584451616),(1113,118211393175687),(1114,6368939089060275454118814315561000),(1115,1116979579207491614),(1116,3547423),(1117,11142297321521979711530),(1119,14698094737),(1121,118210788794503),(1123,9150643533480191475826),(1125,282280554095039643588122443794),(1126,1396182408629731366),(1127,11437229051170372370439),(1128,927841589400092719),(1131,136350045986846),(1132,837771247731761298),(1135,71032730763038616022532234),(1136,16174932128),(1137,1121528813870293106),(1138,1121528264047263859),(1141,3449143),(1143,124259109585010),(1146,1121520566459342962),(1147,2580767),(1148,136905372786803),(1150,9187564045425672831090),(1153,13208990287230585585702),(1155,12765628834200219279389),(1157,986399381619105906),(1159,981902930159935603),(1163,1017933926738862194),(1164,3416445),(1166,1121520564580032626),(1167,3416411),(1171,136351656902713),(1172,71032952232058840738758770),(1174,663585),(1175,13577348635934797389872),(1176,8486484121853924925523),(1177,1099002568590942322),(1179,13208413754460270542886),(1181,120410952876146),(1182,8633787858466026315806),(1184,8486488680436113932402),(1185,968384431541944434),(1188,1703969),(1189,1116978479159509025),(1190,118211460325511),(1193,7785087008),(1194,8486484158686758821927),(1195,986406528176250994),(1196,8043744285425212391538),(1199,63779392602162),(1201,70730646787462470421659686),(1202,7261682063565781206096727329161263),(1204,1116979576859156510),(1205,3416435),(1207,136349642858551),(1208,1116992773951840313),(1209,343),(1213,13208332681418425950255),(1216,129207784136843),(1218,711652309847171095),(1224,1414193508872806426),(1226,13577348635934797389871),(1227,8892141388778314014750),(1228,14698537120),(1229,1058466323049865370),(1232,131951059410991),(1233,25502294123),(1236,15503843529),(1237,118211393167510),(1242,3449191),(1252,1794248),(1253,13872496542762007986201),(1258,34760565381070958293868591),(1259,16711614569),(1261,16174973137),(1264,1679520),(1272,132506856513737),(1273,1116992772810154000),(1274,1121528814205984944),(1278,11807033199946923106336),(1284,819734300642893855),(1296,1630365194696540234),(1299,111829881547431942942285874),(1304,13960339531),(1314,986403230916870298),(1316,12618090908207934595091),(1318,136905372541104),(1321,29922832695026112912244742),(1322,136905573720217),(1326,8855419025868774957083),(1330,16174932166),(1331,113812741693515),(1332,113813010128967),(1338,36574249204354882658869273),(1344,1040455772629491847),(1345,136905574195431),(1346,129206576603275),(1347,13892198475),(1348,129206845038792),(1349,175929980854297),(1350,132506923425997),(1359,127000640020519),(1361,1414189110826254383),(1371,1080993118353457354),(1375,129207314800785),(1377,16711614581),(1378,208928686153760),(1387,87971601760283),(1408,1085496717980950733),(1411,1711434386572714091),(1418,175929981542441),(1420,15772377295),(1425,1657386792259280973),(1427,108202698242195238399959087),(1430,129207314841807),(1431,136901546647657),(1434,8560329705972183711912),(1435,16712106041),(1438,1121528814004502732),(1439,1121523315976560841),(1446,129207314809039),(1447,8043708243427744768027),(1449,1058462474557808840),(1450,8670987639222433071242),(1453,25502359667),(1454,13208413748962376736809),(1458,13872496542763753201720),(1462,1085496168627699915),(1464,9187564044874642219212),(1469,86441553801713007995387935),(1472,8707921672960638042284),(1473,132505044304017),(1476,4243016880121228558358),(1479,136904701190297),(1482,129207314800841),(1488,118211392749703),(1492,2312442299146564760276648040136722),(1495,522467590057222173),(1499,175929981050912),(1501,14315123789751940145186),(1502,1638557),(1504,14905419600110645796898),(1506,819754099772031030),(1507,10537345169),(1511,11585037213481465929757),(1512,136905372786872),(1513,13651113095330338922551),(1515,12212194965348715659298),(1520,98416425255046),(1528,8523413684433464967302),(1530,487304290122605574901487157182466651111458),(1533,927840490828922958),(1537,1058470171944542378),(1541,11437499272096421175334),(1542,127008023109782),(1545,124806650757288),(1548,175925014822929),(1552,1414162722278776874),(1556,13892845725),(1559,13892845713),(1560,136903225057464),(1564,8486430102296889712670),(1565,1040418382992457758),(1566,11437499272096421175318),(1567,8486430115490425069607),(1570,136905372401833),(1571,981870484633411611),(1574,14430126103),(1580,1035926881885814886),(1581,9150620988537844391975),(1582,1116979578671136815),(1583,1085495067438088337),(1587,11437373169657520111647),(1589,175929444130848),(1592,175929444204591),(1599,1035914785915191329),(1608,16174547089),(1612,1080992567254687822),(1614,132506923524303),(1615,16174538897),(1616,1117005969499996217),(1618,1067482318263410859),(1619,136905573703833),(1623,108203104088588605979025455),(1629,931005871798895159290219675704),(1630,1080977170870698031),(1632,8855491099955487432747),(1633,6862891436128740794384),(1635,1035941170838364191),(1641,130304208887976),(1647,8634040080387332194393),(1648,8486484144393913065499),(1654,981871590654828571),(1656,1360149213027319846),(1658,131953677172766),(1663,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4943f4811906d5 0x54c0b78741034e 0xc0c18c876501ea 0x4660a088570056) (w 0xb3415883dd02d1 0x12c41a781b3012a 0x47c08c802b090a 0x206208cc04705be)) (q (w 0x67c1a383290e82 0x10f40bc80770b2a 0x4fc3db88130db2 0xedc016411f8276) (w 0xa2c118873b0a9a 0x265449782850512 0x219c15787e90aca 0x5bc0a9813f023e))) (q (q (w 0x2edc40888130dde 0xb617b867d103a 0x91408fc4250a4d 0x205c01681fd101a) (w 0x5f440e88151022 0x1fa2016c2f70dde 0x3740468741050a 0x54c05c8207003e)) (q (w 0x1d945db87c5109e 0xbdc33e835b0632 0xc74433408d8282 0x215c18c8765011a) (w 0xd6c0b781530282 0x2e404e82f70cfa 0x5f420a86e7005a 0x4023800d0232)))) (q (q (q (w 0x227a046c44b005b 0x1ff204ec2a10282 0xec00a80030832 0x8fc1ec81b3012a) (w 0xa1c24284b109aa 0xd6c4938109013a 0x11a430b8477011a 0x417b867d06ce)) (q (w 0x2edc0f04015805a 0x13940b1408d903a 0x5f404682bf013a 0x185c4758367002a) (w 0xbdc23484470cfa 0xff2000c001005a 0x74200ac93b01ea 0x743dc402d8952))) (q (q (w 0x9b44cd845b0982 0x10ec0678168803b 0x13a44388727069e 0x5f4016880d003a) (w 0x11c0008129002a 0x1ae440a881d0f6e 0x2e200ac00d08d2 0x2edc00ec21d1782)) (q (w 0x161c016c2f70cfa 0x31449d817d01ae 0x40238015090a 0x5640e87b71026) (w 0x3ea046cbc106b9 0x1e3c36484c307a6 0x17418c802a813b 0x215407a80ff013a))))) (q (q (q (q (w 0x4a422a89571276 0x4ac260878e813b 0x13d427985f8819f 0xbf42f085fa81eb) (w 0x13a443887270876 0x1c4c23486b91632 0xb24287817905ee 0x2740be802b019e)) (q (w 0x4023800d0256 0xa7c1c7409d802a 0x11543388919066a 0x18b4161817e819f) (w 0x3d446540cf819e 0x1c4c06b82cd0496 0x121425884d5040e 0x5f405c82f70056))) (q (q (w 0xb7c00a809d019e 0x112c00ac001008e 0x3cc07486c8813b 0x13a433a81511276) (w 0x12405381f91136 0x29e17b867d0056 0x20f458c811f06c9 0x21a440480df003e)) (q (w 0x29c0be84a90fb2 0x5404e802b124e 0x60238001001a 0x484000889b02c5) (w 0x27417b867d0256 0x2545d44001802a 0x12c426a8485062a 0x3d4000802507b2)))) (q (q (q (w 0xbdc01582070e26 0x11c00a809d0172 0x1dec0b2835a8003 0xe145a940158f6e) (w 0x11e0ea8496804b 0x15a04ec9ab06e5 0x37419d40579462 0x1ae41bb84a30bee)) (q (w 0x215a053c4690d8a 0x219c5ad88690bee 0x1c4c324816f02e2 0x3c23486b905ee) (w 0x20f40ba85f6819f 0x1ae4324886910ae 0x31fa06ec00f08d2 0x1d543c380e9978e))) (q (q (w 0x4079c16f031e 0x126c1a240fb801a 0x170c2558b65093e 0x3ec05382d510a6) (w 0x1c4c3828649067a 0x1bf442089b505ee 0x406e800f088e 0x19bc41840a7801a)) (q (w 0x3c32480cf014e 0x38a053c00d0002 0x17e425581830ada 0x5cc00040cf8b86) (w 0x1f9c12a888e81bb 0x144c06740e382de 0x3cc1bf82d510a6 0x29c1f980dd01c6)))))) (q (q (q (q (q (w 0x1c1438986fd1082 0x192417b84470dde 0x40c9800d001e 0x5bc39182f8814f) (w 0x1460288298819f 0x11ec3448017126d 0x127c20740e3893e 0x602079c00f0c92)) (q (w 0x1d5207dc3150b96 0x29c0a1800d01d2 0x51a074c00102de 0x5bc05381430326) (w 0x5d42ca40ff8002 0xe22084c00f0c92 0x4091811982de 0xef407181088243))) (q (q (w 0x1bbc00786491646 0x26d4289887d05ee 0x1b1414c8117088e 0x2f1c08640e388d2) (w 0x5bc0a180e303ee 0x3fc06e84690c2e 0x400780a701d2 0xbdc38980f50242)) (q (w 0x192407c847481c7 0x1bb446540f9801e 0xf8c07d837b093e 0x118458a87e5057a) (w 0x1c1433e81170882 0x10d430c82f70e26 0x111c4da851310fa 0x3c0c881930c92)))) (q (q (q (w 0x46407180f901ea 0x5bc05380ff01ba 0x185c17b871301d2 0xaf2053c00108d2) (w 0x1c8c41840dd81e6 0xa6c3b2885301ba 0x215c3e2884d05aa 0x40b78191014e)) (q (w 0x29c0ad8000814f 0x96c14b80088003 0x29e10a80c88013 0x2012064c28906bd) (w 0x38e3f488190a66 0x27d2064c3090191 0x6f418185c1049e 0xdba074cbd11506))) (q (q (w 0x14c43540f390b6 0x1f32029c8650402 0x3e60d881b5098e 0xc24182824b00c9) (w 0x2e41ad831b0a66 0xbdc33e87d110ba 0xb7207dc2a900ee 0x69207fc203035e)) (q (w 0xbb2084c455097e 0xaa461e813901fe 0x4362e685f081ff 0x45e29685390855) (w 0x460088be10b4d 0x214c3c5843f0915 0x4860c488e08233 0x48e26d84370e75))))) (q (q (q (q (w 0xdca08bc4e7022d 0x496273818b1602 0xbb209cc3b709a1 0xeea09dc07b187e) (w 0x10c41c1413f836a 0x36e06f80db01aa 0xbb417582cd04a1 0xe601c81dd00ea)) (q (w 0xdcc1c2812f0139 0x19ac01c817e813b 0x29410d40399172 0xc442f540a5818a) (w 0x20442fb880c825f 0x5464b98147902a 0x7743ae83b31039 0x4540358cc282b7))) (q (q (w 0x187208ac16f090a 0xffa03ec07d037e 0x25ec288837516da 0x5c62f78965102a) (w 0x338419b822300a1 0x472028c84f102a 0x104148411d88ae 0x1cc28e813f01c2)) (q (w 0x150c0ee837d0f96 0x111c4da84350cd6 0x5f627085ac82eb 0x4be3ae812f1039) (w 0x5fe3a884870ec9 0x606397817b0e85 0x170c605840d0bcd 0x13044a141838552)))) (q (q (q (w 0x144c59341a59282 0x206440a881d101a 0x364070833a837b 0x2044406814706ee) (w 0x74623486c50d72 0x1e9449e896917a5 0x1540fd41d58f32 0xd520f0c7730f42)) (q (w 0x156c0b4420184c2 0x85613088fc8407 0x2cd210dc26105e9 0x9845aa424584c2) (w 0x96e1308bf084a3 0x5a2148c2611701 0x98402d41e983d2 0x906120816880b7))) (q (q (w 0x174214bc2610c4d 0x98446f42af84c2 0xafe54081688563 0x5a204dc2610135) (w 0x984215428f851e 0x45e13081168587 0x1922074c0e902d1 0x7ec3c34169801e)) (q (w 0x96c1b683d684c3 0x2a7c1d942c984a2 0x1d741a3812f0576 0x10ec2dd412f903a) (w 0x34c14f85c105fa 0x191c66f83ad1396 0x11a435c82f70e0a 0x4fc3e542bb8ed6))))))) (q (q (q (q (q (q (w 0x111c33589b50a3a 0x138c4bd42d5886a 0x182413c830085bb 0x172c46682eb012a) (w 0xd0c1fd866b0a36 0x20540ee84350ace 0xbd618687b71026 0x38417ecad70845)) (q (w 0x19ac0ee82eb018a 0xc46180827b086a 0x9ec17e4313861a 0xbac18080c501c2) (w 0xda17ec4350cd6 0xaf218ac2df0002 0x1e8c3c8853d093e 0x1d043ab42bd8f4a))) (q (q (w 0xc5e26d8143086e 0x25ac382866b0306 0x62420a82f7086a 0x222c3d282bd0f52) (w 0x1e6418a816905be 0xc662e482bd8002 0x1c140c187b703a1 0x1bf421a866b05ee)) (q (w 0x111c37e8841088e 0x7462e18cba8307 0x30f418ec47d1149 0x1c1429d81d10552) (w 0x1bf421a866b05ee 0x268418041d1888e 0xb5463888388653 0x6f456b84d50456)))) (q (q (q (w 0x3140708329185e 0x62415e81dd05d6 0x10d433582f70cfa 0xc340e88447136a) (w 0x40c0b483190a86 0x6f46388864837b 0xc6417b867d061a 0xe5c4708182837b)) (q (w 0x62415e8c0b0eba 0x77418681bd001e 0xc6421a866b01ce 0x6f20c1c10302d2) (w 0xc4a0e8c1030242 0x39c1cb815b0ece 0xb3a073c4350cd6 0x204424d849f08fa))) (q (q (w 0x38440982f5101a 0xb544198312859f 0xb3c56b84d50456 0x3840c181d101ce) (w 0xbac0d98095018a 0x11a433586c505ce 0xaf42a181dd086a 0xc6408181690312)) (q (w 0x1d1a073c30d037a 0x60e13e84db086e 0x62418680e70602 0x39e0de83190206) (w 0x39c00085c90f59 0x25ec15484e2837b 0x6a4070801905da 0x5a426c851d0c76))))) (q (q (q (q (w 0x33c42648c710456 0x19ac4da85c918b6 0x10d4223867d0cae 0x20742a182df05ee) (w 0x21843ec80010f5a 0x746073887310d2 0xd6c4fe89711921 0x20f4617894a857b)) (q (w 0x14744b7806d0e82 0xaf40c4816905fa 0x10d433e866b0c32 0xb7c0de8c5b05ee) (w 0x1f6400087ad103a 0x1b60e880e710c2 0x17d42f885ab0cb5 0x13d427785a881cf))) (q (q (w 0x7462e48798837b 0x139400b81af00c9 0x132440c41af863e 0xc0c073864685ab) (w 0x13fc597895e81cf 0x125c24a83750876 0x10d433582ed018a 0x1ea217ac447136a)) (q (w 0xb7c58c84c901c6 0xc6626487a881c7 0x2d2194c2f50c8d 0x110c0be4335818a) (w 0x183c30381a90da6 0x1d74185816a82fb 0xcde1fc82550e76 0xcee26d855f11c9)))) (q (q (q (w 0x1d7414581ab0e75 0xcec1a1c6030172 0xdba1a2c06d1032 0xaa422386fd037a) (w 0xd161a28543068f 0xcec0d0860300b9 0xd3e322873a8677 0x6243cc80bf0326)) (q (w 0xd560c48c28817f 0xf042e083af0be5 0xdac0a082db026a 0xbdc33e864509b6) (w 0x24c16dc53300aa 0x1b40a680bf0552 0xd141afc1690312 0x132465e43458b92))) (q (q (w 0xdbe1a280e306db 0x3841bcc2b30351 0x1364176837b8a3a 0x9c323835b06ff) (w 0xb7c264833b0fa2 0x19ac32b82f70cfa 0xaa40de84350c32 0xdbc22386fd05aa)) (q (w 0xd7c19dc06d068a 0x171428a814486bf 0x17ec2c7856f0ada 0xc1426d840b0bfa) (w 0x2064638827f0612 0x19f43db8813102a 0x62417b87130dde 0xae41408954828b)))))) (q (q (q (q (q (w 0xc140ee81db0386 0xcd41cd82ed0612 0x14cc0d882250252 0x51415481bd0636) (w 0x19ac37e833b06be 0xb7c1a28435088e 0x20d400c84fe828b 0x1ec408880030b0a)) (q (w 0x2e422389b50292 0xf6409e871301ea 0xe17b867d06b6 0x1dc0ce813f0dc5) (w 0x4f400188651072 0x6cc22389b507b2 0x22d415382e305c2 0x81c21a8619060a))) (q (q (w 0x3d433e835b0172 0x2e2001c2f70e26 0x206455f873b0516 0x7c0d2864680ef) (w 0x1dc40680a50686 0x1edc0a282df0952 0x191a00fc819102a 0x1de16f80df018e)) (q (w 0x51403b83370a81 0x1de40c84351172 0xb7c06f801b0c8d 0x1504035834e814b) (w 0x1dc4068343014a 0x51440c8799003e 0xa00fc4351172 0x1b42ed85431632)))) (q (q (q (w 0x1d4a03bc01f028a 0x1dc301841f117e 0x1d9203bc2f70cfa 0xf640a08c4704aa) (w 0xbdc33e860306b6 0x5142ed85430006 0xe03b801f00da 0x180c20f8bc70ea5)) (q (w 0x7c03b800303c2 0xb7c10082f70cfa 0x180c45f876c8007 0x7e2e484c904b2) (w 0x68c61740778006 0x31e5e3878a814b 0x214c3a5876d03f6 0x1dc2648c190c06))) (q (q (w 0x172416a82f70cfa 0xb72001c1450006 0x136403e863b0032 0xd5c45d81b10456) (w 0x6240ee851d05fa 0x10d4335865702d2 0x5d40b78447136a 0x50a03bc1690a86)) (q (w 0x30bc39d407d86aa 0x4fe0c4877b0332 0x266436f80291511 0x6240a2807d0aaa) (w 0xee2014c06d0006 0x5ac07686a30e8a 0xe7c61883030782 0xcf42608bbd0536))))) (q (q (q (q (w 0x53432284db03ee 0x5a40c48143017e 0x11a436282f70cfa 0x1aaa03ec447136a) (w 0x1f2c26e82530b9a 0x62440a880d0a46 0x172422389b502d2 0xc014807d01db)) (q (w 0x5260a2806d05be 0x5d403b81990efd 0x1304140807782d2 0x30c45de416b8b92) (w 0x136c4d083590606 0xbdc33e81890c8a 0xc014807d0b92 0x213a0b7c06d028a))) (q (q (w 0x5ac0b7807704c2 0x1f42e4814901ea 0x51417b87130052 0x272001c06d0006) (w 0xe4c461402984d6 0x5162bb828e80fb 0x5265bd88f70fc9 0x5ae0868b3d0be9)) (q (w 0x19dc06f86170a81 0x33b436f89910376 0x54c00a881082df 0xba46268646802b) (w 0xc0c00a82a902de 0x54c238846b0be2 0x120c0dd8bbd06e6 0x6242c0854305be)))) (q (q (q (w 0x32742128a8d09b6 0x562e4806d0006 0x5be0d683eb0c29 0x5bc192814512b1) (w 0x1724014804d1632 0x2a342cc84db002a 0xc212806d05be 0x187c123875c802b)) (q (w 0x10d439d866b0e46 0x20543cc81dd00d2 0x1545268bbc828b 0xc0a280b904ee) (w 0x51600a8b1900da 0x2e4301827d08c1 0x1b14301817e82df 0x10d423487130c32))) (q (q (w 0x15540b7808f05ee 0x48400a8b19028a 0x23642f8408f8006 0xe742e681df000e) (w 0x155436f84070996 0x2a340148201169a 0xb7c2128015011e 0xdca00ac06d0006)) (q (w 0x2e22014c4830fb6 0x2032047c30b01a6 0x1faa090c8150f96 0x214036414581be) (w 0x5bc2e480be82df 0x5d42e4805482eb 0xc0b781890822 0xc0b781890cda)))))))) (q (q (q (q (q (q (q (w 0x1894231832082eb 0x34c07080d9074a 0x19b45938377087e 0x20544068811028e) (w 0x1b1435c85db0f6e 0x34e22389b508d2 0x338419a81dd05d9 0xaa421a866b00aa)) (q (w 0x34c33685330252 0x111c0ba86fd1082 0x10440b4800f002a 0x1b4001816f0312) (w 0x19b4076814281a7 0xc0b7818905be 0x1b6036801501a6 0x1b402880f500ed))) (q (q (w 0x11a438986190d8a 0x50c2e482f7086a 0x62420880d30cda 0xe001801502de) (w 0x1ea43cc87a3074d 0x1724001802f0a86 0x190415981be802b 0x364290843303ca)) (q (w 0x159c338866b01c2 0xaa420a84350736 0x1444b5831c80a3 0x21440b484150736) (w 0x1e64154879105be 0xbc27b87ad0f52 0x562e480150006 0x1d5a028c96912a5)))) (q (q (q (w 0x147a036c1891922 0x214402880778312 0xc01782df0f5a 0x1ea200ac5c9002a) (w 0xb7c3d688510112 0x34e264887280a3 0x5416f850b0525 0xce2069c01501a6)) (q (w 0x302c05a812904d2 0x10d41cd866b018a 0xc3418040b58552 0x5440c827f01db) (w 0x186420e8358828f 0x51a0b7c6850cd6 0x54028830d016a 0x51e0698003005e))) (q (q (w 0x13840c684430b59 0x181c176863b03b6 0x4a411283350386 0x1bf425883330566) (w 0xc24182866b0c32 0xaa405a8435088e 0x51c40e87d910c2 0x150c02880d302d2)) (q (w 0x54001802f09ee 0x1661e6805880a3 0x19f444d82bd0f59 0xc01782df05ee) (w 0x233a05ac051002a 0x8940be40d381c2 0x5d60b78434828f 0xb641cb8741026d))))) (q (q (q (q (w 0x5d44b7888b061a 0xb7c21a866b01a6 0x14400a8003005e 0x102415480b502d2) (w 0x9cc07282ae802b 0x1fa028c4e70042 0x116c12281cb0582 0x62c09288c70a5a)) (q (w 0xbc37b85c909ce 0x231c22d80a880ff 0x144022818b00fe 0xc01786f70b92) (w 0x214a00ac01505be 0x111c37e81bd074e 0x6c40a3402f8552 0xc1418483330566))) (q (q (w 0x1bf406981bd02ea 0x10d4223866b0c32 0x1dea028c2a902d2 0x17c412a85c1175e) (w 0x54181830b0eba 0x1fc5de810a80ff 0x204421f89a901be 0xc30d86470226)) (q (w 0x1e0a03fc1d105be 0x5240a2876504aa 0x95424587728153 0x2a43d08753087e) (w 0x44c30d8647011e 0x1fc15482df0006 0x23e16a807f8b92 0x462054c0e300fd)))) (q (q (q (w 0xaa405485550992 0x186c323807f011e 0x1fe16f80030226 0x23e05f8555027d) (w 0x23c0ca80510b91 0xc27b854300fe 0x14600a80030b3e 0x2e4301828b02a9)) (q (w 0x1fe2a183471032 0x19142a081e7115d 0x22e4038806b0e76 0x10d41a1867d0e26) (w 0x2064406879905ee 0xd1c02887b71026 0xb7c100807f0a86 0x14200fc01f00a3))) (q (q (w 0x1ae40c84c90b92 0x1cd412c80c70ed9 0xbc30c84c90c06 0x1ac15485c9086a) (w 0x23e42a18051003e 0xb6a00fc0150006 0x24c154814d0312 0x7c0b48015017e)) (q (w 0x102c2888032805f 0x1bbc26d86830b92 0xce0c4881905ee 0xfb2028c5c9005d) (w 0xcc02881750606 0x7c0c48015005e 0x7e001801511f2 0xbe12982c7114d)))))) (q (q (q (q (q (w 0x7b42de820306e5 0x9040e2801104e6 0x2cfc32c81e9057e 0x112408a401189ce) (w 0x136c45f8c3b034e 0x86c28386150b92 0x229c1e483730a62 0x62c08486590422)) (q (w 0x542738543008a 0xce00f82df0006 0x2c0f682b106e5 0x1ae2bf829080a3) (w 0xb0422e81cd06e2 0x4402883e702ee 0x462738659167e 0xcc02285c905ad))) (q (q (w 0x1aa028c003003e 0xdcc29882c30392 0x62c11b82510792 0x7340f1406b89ce) (w 0x5dc22e82c106e2 0xb22038c4e707ce 0x139c03880070016 0x3c008805100d6)) (q (w 0xb7c00180150066 0xea40534011803e 0x227410c85cd06e6 0x4429580a304a6) (w 0xc00a801f09ce 0x137c1c3400385be 0x139409e80ff05a6 0x10d433588b901be)))) (q (q (q (w 0xaa40de84150dce 0x8c2008c4470dfa 0xac05c8305050a 0x32425c8a210086) (w 0x20542f788171032 0x1b9c17b867d1026 0x219200ac003082a 0x9543c3401f8162)) (q (w 0x1e9418581f90ed2 0x6bc32340338056 0xe1c2e3875300ba 0x19ac45c82df0c06) (w 0x6f420a86e7086a 0xaa422386fd0b52 0xac59b83608087 0xbdc33e82df117e))) (q (q (w 0x176000896880a3 0x19f406480510085 0x137c2d485c105ee 0x14615484470dfa) (w 0x81c00980650a65 0x2ec1ad83870b8e 0x1443e887a90172 0x19f401984df0b52)) (q (w 0x6f420a86e705ee 0x9b422386fd0552 0x172400a800301e6 0x1e9408888348027) (w 0x6f40da801f09be 0x14622386fd0552 0x107c18f80170021 0x10c45f86b50c8e))))) (q (q (q (q (w 0x19f416f80f90192 0x10ec21a866b05ee 0x1442d485c10b5a 0xaa422386fd01e6) (w 0x1ea407d88388023 0x1442d4805d0022 0xc22386fd01e6 0x172400980150552)) (q (w 0x191c48786128023 0x4e2d48a270b82 0xdac0fc83f90f05 0x17400987a110a6) (w 0x1bf401984df0b52 0x4415480f3088e 0x172400a800305be 0x221419e81108027))) (q (q (w 0x26d416f86470506 0x111c37e82a9037a 0x170435a805c8067 0xcc2d685a90876) (w 0xaa422386fd00a2 0xc008801301e6 0x9ba009c5c9002a 0xaa4009835300a6)) (q (w 0x19f416f8011002a 0xc22386fd05ee 0x289c17289628023 0x20440a8880d06fa) (w 0x4e0018815102e 0x65200ac00103a9 0x19143a440338b92 0x6243d387df0326)))) (q (q (q (w 0x10c0dc814c8087 0xc00885c900a3 0x14e15482488023 0xfdc20584011019) (w 0x28841ea8375076e 0x17bc40b881912f6 0x26d417b86ef102a 0xc20a86e7088e)) (q (w 0x1324435405d8022 0x5a2032c0110006 0x1940b781dd06fe 0x6f402987cd10c6) (w 0x1bf4008805d0552 0x111c32b866b0c32 0x3fa008c003086a 0x139400bc13d002e))) (q (q (w 0x222a02ec31f01be 0xac16f800d0b92 0xc0c37d85f0801b 0x159417b87130056) (w 0xc40c8001102e 0x5c24240658f32 0x10d433582a905da 0x5c29f87a8802f)) (q (w 0x257c21d8495018a 0xc0c15485f10b82 0x22fc02a40178056 0x17420f8753178e) (w 0x3418580170c8e 0xb7c032802b01e6 0xbdc33e801109ee 0xc21a866b1172))))))) (q (q (q (q (q (q (w 0x268c0a6400d8b92 0xbdc389800d0086 0x8ca006c5c90006 0xb5400640118362) (w 0x6f41d3886a802f 0x2a8c22386fd0552 0x10d430c80170552 0xf5200bc003001a)) (q (w 0x1bbc40b8819125a 0x34001801705ee 0xc0c1f6836480ab 0xbdc33e82df06b2) (w 0x27c00b81890006 0x19ac30c801700aa 0x2062006c00d086a 0x5e00188170372))) (q (q (w 0xda202ac1db05d5 0x19f4562800305be 0x3ba02ec2f70e26 0x43435540659862) (w 0x1e22038c30300d7 0x1e9a03fc7490332 0x246400087a91346 0x172049c003082a)) (q (w 0x1462e4800300a2 0x38402a40898112 0x18ec0e7803f045e 0x8fc13c827b1776) (w 0x173c610831b0626 0x21744358cc110e6 0xb7c04983650112 0x19ac0c48017001a)))) (q (q (q (w 0x10d432b80110c32 0x144001805d02d2 0xc0c0c483ec801b 0x36006805d0112) (w 0x2f3c3b688bf10a5 0x2684322878b032e 0x1864006886b0b9e 0x1740c48051086a)) (q (w 0xbc2006c003002e 0x2e41248bbb054e 0x9e445d4011860a 0x14741bc4017844e) (w 0xbd41bd8646807f 0x14c17687cd09b2 0x19ac32b82df03ba 0xaa40de84350c32))) (q (q (w 0x14618184470dfa 0x1bf402acac30b51 0xc245fa405d888e 0x5c01583050113) (w 0x205c2f7881503ba 0x342c087b71026 0x111c4da84350cae 0x1440b740938006)) (q (w 0x54c075405190c6 0x2934222881107d2 0x1d743a080b904ee 0x4001802b0616) (w 0x17204fc00d0f32 0x204445f811505c6 0x1dec04f880d120e 0xc0c185875d0e82))))) (q (q (q (q (w 0x343cc80010056 0x17bc40b84690d8a 0x5202ec5c90006 0x2b0c36640158006) (w 0x92c303828d006a 0xc6c05c82b30362 0xac18183050612 0x186445c8581002a)) (q (w 0xaa40de800d086a 0xc22386fd00ba 0x104400940158b92 0xcc0b48189001a) (w 0x4e22386fd002a 0x1f94322841102ad 0x1864006851f05f2 0xaa400a8189086a))) (q (q (w 0x19b403f40138026 0x172400940158312 0xc03180928027 0x1441b340338026) (w 0x19f416f803300a6 0x4c001843505ee 0x48421281708067 0x26d400682df0bde)) (q (w 0x5a40098003088e 0xfc26c40358066 0x1f34431816f03ba 0xaa40de80d300a6) (w 0x4c0198169006a 0x195c33586190dfa 0x4e0018435088e 0x401583030bd1)))) (q (q (q (w 0x1b62019c2f70e26 0x6843cc40358816 0x1f8c0b5803313c2 0xac181830b0eba) (w 0xce009800d05be 0xfe438841b16e1 0x9dc181818502d5 0x4c18a80b906b6)) (q (w 0x14600682f70cfa 0xe5c3c7817b10ad 0xb7c1b387710e82 0x142029c00d0006) (w 0x180c029405d8b92 0xbdc389867d1136 0x11a436284350c32 0x1cb2029c0510066))) (q (q (w 0x341cb84110346 0x1d240d1806a80c7 0x6040528b4e8127 0x9240d9801103a6) (w 0xc0c0318093047e 0x3d4301835b1832 0xcc02e805100a6 0x1c4c33e8013001a)) (q (w 0x1b1421a861905ee 0xc42008c00308d2 0xc5a019c1690312 0x624009800d0b92) (w 0xd440840518022 0x205c40a880d1292 0xc5c006403582d2 0x14e00881890026)))))) (q (q (q (q (q (w 0xbac06c88e1059d 0x20743f181dd072e 0xb7c3db881502b6 0x1b1421a866b001a) (w 0x440b4818908d2 0x21ba02ec05300a2 0xbf2031c85b0626 0x18c330835701ea)) (q (w 0x18e0b4818903ba 0x18c43181830b9d 0x10d432b82f70e26 0xc006805d0312) (w 0x17602980510022 0xca01ac08f0069 0x216c431801500e2 0xd5c01940158312))) (q (q (w 0x8fc2e780f519c2 0x19b42088035002a 0xbdc3898013001a 0x14402e80530006) (w 0xc52008c0110312 0xaf418a40138b92 0xbdc33e82df0026 0x1d040594013801a)) (q (w 0x6240068c9100da 0x1d0415d40158026 0xc3400782df00fe 0x562e480148067) (w 0x1d043bd81990245 0xbdc3828011025e 0x11a435c84350cd6 0x4c0b48189001a)))) (q (q (q (w 0x308404c82fa806b 0x1ccc116823f0492 0x238421b80330e7e 0xd6407a827d09b6) (w 0x19f4186803502ea 0x10d430c82f70e26 0xc00a80130312 0x10dc3a74033801a)) (q (w 0x21bc2e7827d09b6 0x62400a8033103a 0xe00680030026 0x4e006801111f2) (w 0x4c47189db014d 0xe00680110006 0x1e5a006c4250b65 0x4600080030b0e))) (q (q (w 0x32a009c003024d 0xac1258289059a 0x4ac1a580b90962 0x1ffc3fa8543002b) (w 0xc0b18779100a 0xce2c380030336 0xf343d0843f0539 0x1b140008169076e)) (q (w 0x49c019403588d2 0x161c00183990006 0x327402b87fc8067 0xcc21287790fea) (w 0x66a028c00302c6 0xa945eb40538002 0x153c1998569077e 0x15202bc3870dfe))))) (q (q (q (q (w 0x81c0a080570662 0x1b9c1ae82870606 0x19f406886190dfa 0x10d4223841500be) (w 0x1ecc3fa864d05ee 0xc40088030ffe 0xfc15040558002 0x13439c8055050e)) (q (w 0x1fd401983f30002 0x14400184e91006 0x14a026c0030336 0x134001803301d2) (w 0x27c40dd40338b0e 0xc0938032809b 0x14626488048067 0x14e0198003010e))) (q (q (w 0xcc1a880010631 0xd4202405580a6 0xd6412a88b6806b 0x15f420580350286) (w 0x1ea43d687a504fe 0x15417b867d0002 0xd602983510066 0x1e9413f851305a1)) (q (w 0xbdc37787a90f5a 0xcc01a805306a2 0x7ac39840358002 0x43a088b7065a) (w 0x9f4391873080a7 0x1dcc545835d0ea6 0x19f43d6803300a6 0x14e01a800105ee)))) (q (q (q (w 0x14c01a813311c1 0x14c1a882f70cfa 0x624470803480a7 0x235c37b403580a6) (w 0x14fa029c001006a 0x9fc16883590bbe 0x1bbc33e87ad0f52 0xcc02987a705ee)) (q (w 0x4029804d0002 0x1361a88035806a 0xac212897109b5 0xcc00184c9100a) (w 0xce01a8351006a 0xc019804d010d 0xd600186208067 0xca01fc4e9007d))) (q (q (w 0x46c09a4033810a 0x14e0ca8032809b 0xc02986210065 0x83464c84128067) (w 0x14e23c88ab02be 0x14202ac1d70269 0xcc65e40578006 0x17e02a873080bb)) (q (w 0x12c4015828903b1 0x5409580b9090a 0x20140b187970ef2 0xc3fa87b30ffe) (w 0x15c00ac5c90b0e 0x18e264801480af 0x15c031835100b9 0x3743d64015802a))))))))) (q (q (q (q (q (q (q (q (w 0x1e743d18791002a 0x21c1a880330002 0x33d202bc003002a 0xc00a80870002) (w 0x11c4355405780ae 0x176322806714aa 0x1d5c26d832300c9 0x21c02b81890066)) (q (w 0x62402e8003002a 0xc00a808700ae 0x5b200ac015006a 0x147a01ac0ab0142) (w 0x9f439880578356 0x22dc00080150172 0x4600080110056 0x543a080570165))) (q (q (w 0xf2a02ec0110002 0x5402e8757086e 0x214000801102d2 0x4c2008c0130003) (w 0x54000801380f6 0x5428f80330022 0x1724000c0010312 0x9f464f87388023)) (q (w 0x400180870172 0x41a88011002a 0x21a2001c32f0003 0x184434640118972) (w 0x1c14401886f0eb2 0x44439401585ee 0x219409c845e8023 0x2019c001015e)))) (q (q (q (w 0x8ec000405d856e 0x196421800080c7 0x2036c14f0001 0xd0400040718296) (w 0x23e1a4800080ff 0x2049c5ff0001 0xcfc000409f869a 0x28e48580008143)) (q (w 0x1822052c91d0001 0x59c00040a78006 0x2ae22c80008153 0x95a057c0030469) (w 0x3f400040b18006 0x2ee3868000816b 0xe2000c1590001 0x19342d640038006))) (q (q (w 0xe606a8095012e 0x245c49987bb0bb1 0x25e33c8868812b 0x1e5a05fc4b91001) (w 0x1b7410240c780c2 0x71a064c1e701b6 0x16ca036c06d00e2 0x32e26f80718c6a)) (q (w 0x3463d284b90f4d 0x1fe2063c0c70f59 0x58c4018779120e 0x2fc40240d38ffa) (w 0x3443d440bf9006 0x376301876081a3 0x1ff43bc812d03f9 0x3863cb88030ff2))))) (q (q (q (q (w 0x24a071c4271299 0x223463340e5856a 0x7ca074c7a9004e 0x32f413f8cf11176) (w 0x11e40728655010e 0x3ae04984eb0cb2 0x25543d281730cdd 0x195413f8cf11176)) (q (w 0x24c043816908f2 0x5a404380e901df 0x3ac22388eb056a 0xca075c2230126) (w 0x3c00a80110912 0x26a007c093056a 0x37c00780ef111a 0x2fc06882b502d2))) (q (q (w 0x3e111809301d6 0x1fa008c5b100fd 0x16c41f88001006a 0x13ac0c7848d0ab2) (w 0x222c42f40338312 0x223c3918c5c806b 0x21a203fc093125e 0x105448c807f160e)) (q (w 0x1bbc049856504fe 0x14c41e407f85ee 0x3b4434405393aa 0xcc00a807f00a6) (w 0x21c074827f006a 0x1c1447580e502d2 0x24c00782f7088e 0x93431e80ae801f)))) (q (q (q (w 0x82c20188d0802b 0x200c1ea8a2104d2 0x1e72019c64d017e 0x102c1fa83b70802) (w 0xa8c18282e6806b 0xedc3a6801c80a7 0x224c4298ab7003b 0x1a43a58cbd0cb2)) (q (w 0x1fe42e87a90fa2 0x21ac00b80890055 0x14c03f8089803e 0x111c32a88ab11d6) (w 0x2014432802708f2 0x13ac26487d110ba 0x3e00785db0126 0x1e1a008c2230021))) (q (q (w 0x24c0ee81c103d6 0x33c414f8010804f 0x63c0c9802705da 0x21c0b484eb01be) (w 0x111c47584790caa 0x20c02f40118126 0xec3a980150702 0x14c678830b0612)) (q (w 0x1e8c3d281dd18e2 0x21c2a180110f22 0xbdc377867d029a 0x111c47584790caa) (w 0x61c02140118126 0xbb418482ab00ea 0x9c633805319e2 0x9fc0c78193076a)))))) (q (q (q (q (q (w 0x21c0b4809301be 0x11e432a82f70dde 0x30e200ac44711d6 0xf54510837514ce) (w 0x1e9c49e81dd0416 0x1bbc00880150f4a 0x24c20a82f70dce 0x3c0a6808702d2)) (q (w 0x9e1338060801f 0x331a01dc3271889 0x10e0348747112e 0x13c4016405f98b2) (w 0xb9c2f380d50366 0x774382830d05d6 0x24c17b844711d6 0x2eec0f382ea8107))) (q (q (w 0x20cc3de805300c2 0x1ec22388eb1942 0x170c04140af80de 0x215c00e84048107) (w 0x1d3c0298b190852 0x20c43087d9107a 0x24c0ee807b00d2 0x7622388eb001e)) (q (w 0x19f400e889b10d1 0x19f444d401d85ee 0x317c178879c8107 0x7600e803681a3) (w 0x1ff420283b70e99 0x23440168b190852 0x1e5c40480690e72 0x24c00e87b30ffe)))) (q (q (q (w 0xc1c173401d801e 0x13c42f340378546 0x1c1401c830d005a 0x170c22386fd05ee) (w 0xc3417582e70366 0xe60ee844711d6 0xdd403d8b831079 0x25c034897b0e9e)) (q (w 0xe623c88ab0072 0xbdc01c808310d1 0xf41f240838126 0x1bfc38d82170ad6) (w 0xf400c8186807b 0x25ec2d480370556 0x1e9c49e81dd16ba 0x1e8c3d289690f5a))) (q (q (w 0x11e445580830f22 0x24c22386fd11d6 0x6408f88d08033 0x760078093003a) (w 0xbb418180df0651 0x111c47581dd05ce 0x82463340378126 0x13f429483a30706)) (q (w 0x240a041c1dd12f6 0x125424b846d06ea 0x77406280df0c8e 0x275c27f40978126) (w 0x101a072c4791156 0x2e2074c0930d82 0x1a5404184ef1776 0x8740cf81a90dc2))))) (q (q (q (q (w 0x1bc03a85db0b02 0xdc15182ab00f6 0x111c47584791156 0x17c01b81b30126) (w 0x3c00e80a90126 0x225c0ff405f89d6 0x265c360810e81d7 0x2a41e380eb017a)) (q (w 0x13ac007801d00be 0x33fc072405f8126 0x1a5404184df0e92 0xc0c10e819f0dc2) (w 0xdc17581b30556 0x22ac2ed8581012e 0x77422388eb08f2 0x1a4037807b00ea))) (q (q (w 0x61c01e40838126 0xbb404c82cd0b46 0xe8c064848505d6 0x1ef426f8caf0416) (w 0x1bc04188371066 0x16040ee807500f6 0x23ac23c88ab0bb6 0xf6a01ec093088e)) (q (w 0x2c10f839d023a 0x97c000808b000e 0x165c1b8825d19a6 0x10bc20284070b66) (w 0x31643878429052a 0x1a402188350e8e 0x6049803d00f6 0x11e445586c10195)))) (q (q (q (w 0x1e3d287a70126 0x15242b186c10b35 0x2f43ce899707ee 0x32bc4bd8511000e) (w 0x43d287a7127a 0x17c23c88ab0dd2 0x6007801d0126 0x1a439c889711a1)) (q (w 0x1e3cb80a9178a 0x234450484290195 0x11e445580071006 0x7400088010f2e) (w 0x600784eb0126 0x249c03d80cf0261 0x37c22388eb05d6 0x21c04981dd02d2))) (q (q (w 0xbe45c18130800f 0x1c03d80e506ea 0x111c47582eb0606 0x21c06f809303ba) (w 0x1e007800102d2 0x1c0c781910451 0x403b8001001e 0x132403f4001801e)) (q (w 0x24c00082cb09d6 0x2e1d180da800f 0x13243e8885d0111 0xb2c0ee82b50bb6) (w 0x3e23c88ab0caa 0x3e00784c910c9 0x3c40080331009 0x11e437786e9000e))))))) (q (q (q (q (q (q (w 0x1e000809305ee 0x6da007c1dd09a5 0x79c1c5401d8906 0x23ac133806f043a) (w 0x2e45e08bbb088e 0x1f2400082cb0126 0x329a019c7a510b2 0x1ddc074401d803a)) (q (w 0x294c4bd405f98be 0x3a401b83750556 0x1bc03a80010596 0x11e4455827904f6) (w 0x24c00380330172 0x79c155813a806f 0x20cc5e08bbb043a 0xb2c05c80370f7a))) (q (q (w 0x1ec22388eb0002 0xe2a01bc09300de 0x2bc41e407f81aa 0x294c280837501d2) (w 0x2e413d827900fe 0x1d403d806f006e 0x77400380010596 0x111c47584791156)) (q (w 0x1d4a01bc0930066 0x88c1858081003a 0x20e049800f0d7e 0x74044c6030ea5) (w 0x3292045c4eb0102 0x39a04cc6f30852 0xaac17682e701b2 0x22c04c879d05e2)))) (q (q (q (w 0x9dc13e8bbb0e62 0x416584eb0106 0x1bf447581dd000e 0x1e440498033088e) (w 0x342041c0370f46 0x2eec15587310a22 0x233438b85e704ee 0x1eb44458969018e)) (q (w 0xdc3c887a30106 0x77400380010596 0x23ac17b87050cfa 0xde0498033088e) (w 0x1ce4468826700bd 0x1c05c827700d2 0x200423c88ab0f2e 0x1afa01bc093006e))) (q (q (w 0x1444240405f8e32 0x9ec13c8a5309fa 0x73403f807500de 0x23ac23c88ab0596) (w 0x1fe13b81dd088e 0x24f413d827917e9 0x2e403f87910f46 0x416580190bb6)) (q (w 0x11e445580070b02 0x24c01981dd006e 0x153c134820a8003 0x101420383b706ea) (w 0x1ba44688a090852 0x19343cb880108f2 0x1c01b80011006 0xe2403b40018126))))) (q (q (q (q (w 0x4400040078002 0x544324011800e 0x400380110f4a 0x4400a80008033) (w 0xf54543879c802b 0x1e9c49e89d51442 0xbdc377814d002a 0x5a400384790dd2)) (q (w 0x21c04980110032 0x24c41b140018002 0x8740b2808c800f 0x1a6403680910f0e) (w 0xdd400386470426 0x10a45a68407109e 0x150c16580690e8e 0x1f2427589810b02))) (q (q (w 0x24c03d883510b2 0x21a2003c0010252 0x1c62c80430206 0x1e04984eb0152) (w 0x465d087150929 0x1ccc3a2802d0e9d 0x2604008401580d2 0x460948485018a)) (q (w 0x20f400e80a10101 0x20cc3b087bd005a 0x354066807b0022 0x460948093090a) (w 0x13bc01687230ee1 0x101c1ba897b036a 0x22ac04b80150852 0x121406a80cd08f2)))) (q (q (q (w 0xec41e40198126 0x1d843de8bfb005a 0x191c00880191066 0x121406f80cd01aa) (w 0x4a4049807b000e 0x1e27580a90002 0x300c1db82990f41 0x13ac00081290ac2)) (q (w 0x9f404c87308023 0x44111800f04ee 0xbca007c7a50126 0x15c4c240118082) (w 0x1e743d28c390022 0x158401483d68023 0x13ac4c080a10102 0xb9c155818c8033))) (q (q (w 0x64063888b1782 0x1cc03c80110c8e 0x14c007879d016e 0x1ae436288ab11d6) (w 0x7742348479088e 0x1c3c887a30f4a 0x1ff2003c0010126 0x10a45a684050e02)) (q (w 0x11a43fc87390d8a 0x1c3cb807b00d2 0x1e00081290126 0x2e840e280ad0929) (w 0x191c24280c51302 0x4a4234861709ca 0x3c6358cbc801f 0xbdc33e800109d6)))))) (q (q (q (q (q (w 0x1c18c8093000e 0x31ac402400f8126 0x1c17b867d001e 0x2c27e40078126) (w 0x22ac3e8801f12f6 0x1da2005c1dd08f2 0x1ec41a87470e46 0x1214066809300d2)) (q (w 0x1fc1ae400f8252 0xbdc33e8039007a 0x40498007001e 0x44264800a8023) (w 0x1ec242806f001e 0x24c00380010252 0x99402f80c68003 0x29943ce83f70a9e))) (q (q (w 0x32bc288893d0dd2 0x82c1ba84791156 0x2e3d281dd0f4e 0x1ea4510803507a9) (w 0x77410583750016 0x43d287a7127a 0x11e437482f70dde 0x1402000c093000e)) (q (w 0x9942c683b714d2 0x2fc2b28a2104d2 0x26d417b86ef100a 0x193420a86e7088e) (w 0x1c2005c8031002 0x1ce43fc800b0852 0x1e5c400806900f6 0x111c4da80010c9a)))) (q (q (q (w 0x20e2000c093000e 0x3143238c0d0992 0x22e403d848509ca 0x139417f4007886a) (w 0x2e21a88b9090a 0x1ec41e8027015d 0x304335871e801f 0x24a008c96f086a)) (q (w 0x40c3d6401991a2 0x43608008803b 0x24c1b68093017a 0x3e049800f0013) (w 0x2600780090039 0x3e5dd830506b5 0x2200ec05b0039 0x24a00fc0010c36))) (q (q (w 0x7ac52e40278992 0x1c58c80270b6a 0xa600080090126 0x9b401887c30d5d) (w 0x96c21f81068063 0x16d4018800510a6 0x1c3238179004e 0x24c01484ed0c36)) (q (w 0x2e2002c0010012 0x10fc3e281a9001e 0x21043238a4905e6 0x3a458c801f06ea) (w 0x1ae434286fd02f2 0x11a421a84470016 0x1bc0008009000a 0x52003c09300ea))))) (q (q (q (q (w 0x440d5874303e2 0x16c034827511c2 0xa5c32380df000a 0x4004800709da) (w 0x9c3d440058126 0x93c3ba4007800a 0x167c4b487ad1116 0x40048007084a)) (q (w 0x740034009800a 0x24c002800909da 0x1e00c80058002 0x14004c0510125) (w 0x3e3918a088017 0x1de43fe8a750eb6 0x167c0b180591012 0x4630d86470126))) (q (q (w 0x1b144f889c90729 0x191c005801108d2 0x143cb80070c36 0x7c2000c08f0002) (w 0x102c210400581ae 0x53413f84db0d06 0x1e04980010312 0x2ec65086510601)) (q (w 0x24c0098093000e 0x40ca808f0002 0x19c02a80b2800f 0x1c00080930442) (w 0x1db2000c001032a 0x1e1ad830b18d6 0x402000c09f0001 0x8427382730156)))) (q (q (q (w 0x1d8418587f88017 0x229c29881ee8023 0x24c0ae82110586 0x402284e70027) (w 0x24c05d82ee802b 0x11200cc0010dee 0x1f3a00ec00105ae 0xdcc29788ef00ba)) (q (w 0x2a458081171252 0x11400a801d0032 0x404984e70016 0x1d4c18587968017) (w 0x660018434802b 0x2ec3fc88350486 0x5400580930002 0x7d40a1400b8056))) (q (q (w 0x23c000800b002b 0x1fe400880b08017 0x4604980010176 0x76024816301c1) (w 0x400e807b01b9 0x191a005c0930016 0x24c1e7800b0022 0x5404487968017)) (q (w 0x27c04780010016 0x4618587288017 0x6a00ac0010095 0x94203401b8002) (w 0x2a00fc653080a 0xc2c05840218c36 0xa60498001004b 0x17c42fa85cd061d)))))))) (q (q (q (q (q (w 0x443d440318002 0x582008c7530f2e 0x4400480930052 0x24c01080098c8e) (w 0x340054011811e 0x24c00882150a56 0x4a4383400d8002 0x2d340498a45000e)) (q (w 0x1e0058b95079a 0x266421381630359 0x22cc2d78b4d000e 0xf3413680a3038a) (w 0x1e0058001011e 0x1e5c3d481050f49 0x22cc2d780070ea6 0x23c1e680a3038a))) (q (q (w 0x24c005826d0002 0x2ac44a4007801a 0x24000808f08aa 0x23c049800709d2) (w 0x41314007801a 0x4003803f0013 0x1da2003c00d0016 0x8c06140118032)) (q (w 0x1ce444983ef089a 0x4047809300d2 0x1db4185809a8043 0x24c2d78027100a) (w 0x9e01380b48047 0x34000808f0046 0x24c30180108047 0x2f12014c4a10002)))) (q (q (q (w 0x405288f5085e 0xcc01084e88067 0xa40348739112e 0x34011808f0126) (w 0x2e005804d0016 0x9400080110125 0x404786470126 0x4604785af0112)) (q (w 0x16bc00882c50f2d 0x23c00680070016 0x27c107808f009e 0x1ec0018834800f) (w 0xe0498001086a 0x2e00080190125 0x4273808f0025 0x191c06f8002801b))) (q (q (w 0x4e54281c48023 0x2741e880650185 0x15dc1d0855d00fa 0x66000800700c6) (w 0x36000800d0089 0x24c4248b2d0179 0x1c45f800d0002 0x8400480bc8043)) (q (w 0x2600388bf0126 0x4424801f0035 0x64609401f801a 0xec00d86df005e) (w 0x4192801f0e82 0x1c8c4414019800e 0x191c06f80030016 0x1c00680930032))))) (q (q (q (q (w 0x10dc42440038012 0x1ce40d5862509b6 0x24001816300d2 0x1c0008093001a) (w 0x24c13880068007 0x6c00840099632 0x23440008009008a 0xcac397400d8126)) (q (w 0x463a181c113e6 0x3dc003401980d2 0x38c009401f8002 0x1d3a009c01f084e) (w 0x4c034801f8a16 0x4e0008093016a 0x11c062800b1105 0x24c0098723047a))) (q (q (w 0x340008045000e 0x1a009c0030012 0x7c2da40218e46 0x34049802100d2) (w 0x1c8c00c401f8006 0x191c06f801f0e82 0xc00380930026 0x340008009008a)) (q (w 0x2e413e82ac8007 0x1c049800d0006 0x1ea429a81ba8007 0xc0c44584c90bea) (w 0x23c04980030056 0x191405b81f68007 0x50c0c48093032a 0xe00080030013)))) (q (w 0x20f4650871f00c1 0x3622388eb00f6 0x2c058830d10d1 0x24c30d80bc8017) (w 0x27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1925278),(2,409875396994261011),(3,152),(4,10604134433),(5,5030607068581281380274949033549846),(6,614080525880121336402916139030),(7,7637771785764199587871),(8,2765605500620519202904453126991442149489426448),(9,127008022708368),(10,15503941847),(11,11142315362309238022189),(13,14631493838),(14,70730093475249091228090422),(19,131955824672800),(22,36573695603845150777008146),(24,136904701477048),(42,86871687438366),(48,66524144861216),(53,1121497473023615090),(66,2039840),(71,183),(73,46),(74,1117016967100424306),(79,159),(83,282280554021248159845097685010),(88,34457595844717575797997599),(105,104580717454789900360925215),(112,70730204155713533485744182),(120,127008224501874),(132,1121523315506864242),(224,8486322008206566809616),(245,1286289),(255,711647909116117022),(284,1121528813869965426),(300,131951059394592),(379,413),(402,136901345615986),(522,416),(547,420),(572,424),(628,15705358563),(718,968361891083722866),(803,14362787926),(810,3481903),(913,13892788369),(928,16174522521),(1119,14698094737),(1126,1396182408629731366),(1141,3449143),(1167,3416411),(1196,8043744285425212391538),(1273,1116992772810154000),(1284,819734300642893855),(1479,136904701190297),(1499,175929981050912),(1559,13892845713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x403489f30161 0x24c3238a090126 0x233413d80a68033 0x1845db801701aa) (w 0x70439987450e92 0x43a787470022 0x111c47582f70cfa 0x1a404984790caa)) (q (w 0x12fc01840118126 0x404980b10606 0x42445f86471412 0x5e00380010126) (w 0xc0c32380b101c1 0x7ac0358c2f0b3a 0xc00080930356 0x5c009801f800e))) (q (q (w 0x256411c82588027 0x2e3c00b801f0026 0x40038093064a 0x6445f80068027) (w 0x560098015002f 0x3200fc00101e2 0x1c04980df0e46 0x36009801f0c8e)) (q (w 0x247c006872301a5 0x540018007082a 0x36009801f0032 0x13a40008095002d) (w 0x4e00680850006 0x4200ac001004d 0x6c00a87410e46 0x2140018013000e)))) (q (q (w 0x3c00e4011801a 0x24c00380010022 0x37c00540038006 0xb2005c0010126) (w 0x1ffc40487fd000a 0xc323800b0f66 0x24c00680850026 0xc02a81fe8007)) (w 0x400480070126 0x9f011e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h7 h30 h32 h55 h59 h61 h62 h95 h97 h108 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4044,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z971 18),(R (R Z2006 u71 71) u111 111),Z3317⟩,⟨(R u7 Z357 7),Z1192,Z2183,Z3616⟩,⟨Z559,(R Z1391 u123 123),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u95 Z753 95),Z1766,Z2859,Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,Z2043,Z3395⟩,⟨(R u65 Z440 65),Z1236,Z2232,Z3682⟩,⟨(R Z614 u108 108),Z1429,Z2665,Z3881⟩,⟨(R u112 Z810 112),(R u34 Z1801 34),Z2921,Z3971⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,Z2077,Z3500⟩,⟨(R Z507 u66 66),Z1282,(R u112 (R u110 Z2359 110) 112),Z3735⟩,⟨Z634,(R Z1498 u125 125),(R Z2699 u114 114),Z3907⟩,⟨(R u18 Z891 18),Z1877,Z2965,Z3995⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4149,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1129,(R Z2115 u97 97),Z3572⟩,⟨Z532,Z1343,Z2511,Z3799⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨Z937,(R u34 Z1917 34),Z3087,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3324⟩,⟨(R Z401 u71 71),(R u32 Z1200 32),(R Z2194 u59 59),Z3632⟩,⟨Z565,(R u32 Z1399 32),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z777,Z1779,(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z146,Z4095,Z146,Z146⟩,Z1032,Z2047,Z3452⟩,⟨(R u65 Z447 65),Z1248,Z2276,Z3697⟩,⟨Z618,(R Z1441 u96 96),Z2673,Z3885⟩,⟨(R u112 Z818 112),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z2089,Z3521⟩,⟨Z516,Z1287,(R u112 (R u110 Z2370 110) 112),Z3756⟩,⟨Z646,(R u127 (R u95 Z1592 95) 127),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u82 Z906 82),Z1886,(R u62 Z2977 62),Z4005⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4156,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1141 7),(R Z2140 u46 46),Z3578⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3806⟩,⟨(R u110 Z701 110),(R u34 Z1719 34),(R u62 Z2761 62),Z3934⟩,⟨Z950,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4055,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),Z2021,Z3331⟩,⟨Z406,Z1215,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3641⟩,⟨Z588,Z1404,Z2647,Z3868⟩,⟨(R u32 Z783 32),Z1789,Z2897,Z3961⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,Z1044,(R u112 Z2054 112),Z3465⟩,⟨Z455,Z1259,(R (R Z2301 u46 46) u61 61),Z3716⟩,⟨Z625,Z1464,Z2681,Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z2947,Z3982⟩⟩,⟨⟨⟨Z261,Z4128,Z261,Z261⟩,(R u18 Z1095 18),Z2096,Z3538⟩,⟨Z521,(R u18 Z1303 18),(R u63 Z2398 63),Z3773⟩,⟨Z653,(R u127 (R u95 Z1598 95) 127),Z2732,Z3918⟩,⟨Z917,Z1894,Z3001,Z4009⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4162,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u95 Z1160 95),(R u110 (R u98 Z2160 98) 110),Z3591⟩,⟨Z546,Z1369,(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z725,(R u98 Z1739 98),Z2769,Z3938⟩,⟨Z961,(R u98 Z1950 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1009 82),(R u112 Z2039 112),Z3339⟩,⟨(R u1 Z423 1),(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3666⟩,⟨Z599,(R u32 Z1413 32),Z2655,Z3876⟩,⟨(R u32 Z791 32),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4110,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1053,Z2060,Z3491⟩,⟨Z472,Z1271,(R u110 Z2311 110),Z3722⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),Z2692,Z3901⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R (R Z2960 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,(R u82 Z1114 82),Z2106,Z3546⟩,⟨Z528,(R u82 Z1328 82),(R u112 (R u110 Z2476 110) 112),Z3789⟩,⟨Z659,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3922⟩,⟨Z926,(R Z1901 u97 97),(R (R Z3017 u114 114) u126 126),Z4013⟩⟩,⟨⟨(R u7 Z319 7),(R u32 Z1184 32),Z2171,Z3596⟩,⟨Z554,Z1375,Z2598,Z3833⟩,⟨(R u7 Z735 7),Z1752,Z2789,Z3944⟩,⟨Z965,(R u7 Z1976 7),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4045,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R (R Z2007 u71 71) u119 119),Z3318⟩,⟨(R u7 Z362 7),(R u32 Z1196 32),Z2185,Z3617⟩,⟨Z560,Z1394,Z2623,Z3854⟩,⟨(R u95 Z756 95),Z1768,Z2871,Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z2044,Z3424⟩,⟨(R u65 Z441 65),Z1239,Z2233,Z3684⟩,⟨(R Z615 u108 108),Z1430,Z2666,Z3882⟩,⟨(R u112 Z812 112),(R u34 Z1802 34),Z2922,Z3973⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,Z2080,Z3505⟩,⟨(R Z510 u66 66),Z1283,(R u110 Z2362 110),Z3737⟩,⟨Z637,Z1534,Z2700,Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R u62 Z2966 62),Z3996⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4153,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1130,Z2117,Z3574⟩,⟨Z536,Z1344,Z2512,Z3800⟩,⟨(R (R Z694 u30 30) u46 46),(R u34 (R u1 Z1666 1) 34),Z2753,Z3929⟩,⟨Z938,(R u34 Z1924 34),Z3091,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z986 18),Z2011,Z3325⟩,⟨(R Z402 u71 71),(R u32 Z1202 32),(R Z2195 u59 59),Z3633⟩,⟨Z575,(R u32 Z1400 32),(R Z2643 u119 119),Z3861⟩,⟨Z778,Z1780,(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,Z1037,(R u112 Z2051 112),Z3460⟩,⟨(R u65 Z449 65),Z1251,(R (R Z2297 u46 46) u61 61),Z3703⟩,⟨Z621,(R Z1443 u96 96),Z2678,Z3886⟩,⟨(R u112 Z821 112),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z2091,Z3524⟩,⟨Z517,Z1288,(R (R u110 Z2380 110) u126 126),Z3763⟩,⟨Z650,(R u127 (R u95 Z1594 95) 127),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u82 Z907 82),Z1888,(R u62 Z2978 62),Z4006⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4158,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1151 u31 31) u55 55),(R u110 (R u98 Z2148 98) 110),Z3579⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3816⟩,⟨(R u110 Z713 110),(R u34 (R Z1729 u2 2) 34),(R u62 Z2762 62),Z3935⟩,⟨Z951,(R u110 (R u98 Z1942 98) 110),(R (R Z3096 u59 59) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u82 Z1000 82),Z2027,Z3333⟩,⟨(R u1 Z417 1),Z1218,(R (R Z2218 u108 108) u111 111),Z3644⟩,⟨Z590,(R u32 Z1406 32),Z2652,Z3873⟩,⟨(R u32 Z785 32),Z1790,(R (R Z2906 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4106,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R u112 Z2055 112),Z3467⟩,⟨Z459,Z1260,(R Z2302 u61 61),Z3718⟩,⟨Z626,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2682,Z3898⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2948,Z3983⟩⟩,⟨⟨⟨Z262,Z4129,Z262,Z262⟩,(R Z1100 u30 30),Z2100,Z3539⟩,⟨Z522,(R u82 Z1316 82),(R u63 Z2399 63),Z3774⟩,⟨Z656,(R u127 (R u95 Z1599 95) 127),Z2736,Z3919⟩,⟨Z922,Z1898,Z3007,Z4010⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u95 Z1166 95),(R u110 (R u98 Z2161 98) 110),Z3593⟩,⟨Z547,Z1370,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u7 Z726 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2776,Z3940⟩,⟨Z962,Z1958,(R (R Z3121 u108 108) u123 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z2040,Z3341⟩,⟨(R u1 Z424 1),(R Z1232 u96 96),Z2226,Z3668⟩,⟨Z608,Z1414,Z2656,Z3877⟩,⟨(R u32 Z794 32),(R Z1795 u97 97),(R Z2911 u128 128),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4111,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1058,Z2064,Z3493⟩,⟨Z486,Z1274,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z631,(R u95 Z1484 95),Z2693,Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R (R Z2961 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4143,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2109,Z3553⟩,⟨Z529,(R u82 Z1329 82),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3792⟩,⟨Z663,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z2749 u119 119),Z3923⟩,⟨Z934,(R Z1903 u97 97),Z3071,Z4014⟩⟩,⟨⟨(R u7 Z320 7),(R u32 Z1187 32),Z2172,Z3613⟩,⟨Z556,(R u95 Z1378 95),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z737,Z1754,Z2795,Z3945⟩,⟨Z966,(R Z1979 u55 55),(R (R u62 (R (R (R Z3200 u30 30) u46 46) u61 61) 62) u64 64),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3319⟩,⟨Z379,(R u32 Z1197 32),(R Z2191 u59 59),Z3619⟩,⟨Z562,(R u32 Z1395 32),Z2630,Z3858⟩,⟨(R u95 Z762 95),Z1777,Z2872,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u112 Z2045 112),Z3434⟩,⟨(R u65 Z443 65),Z1242,Z2243,Z3686⟩,⟨(R Z616 u108 108),Z1436,Z2670,Z3883⟩,⟨Z814,(R u34 Z1813 34),Z2932,Z3975⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z2086,Z3510⟩,⟨Z512,Z1285,(R u110 Z2364 110),Z3739⟩,⟨Z638,(R (R Z1549 u96 96) u126 126),Z2707,Z3910⟩,⟨(R u82 Z902 82),Z1881,(R u62 Z2971 62),Z3997⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4154,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1132 7),(R u34 Z2119 34),Z3575⟩,⟨Z539,Z1355,Z2513,Z3801⟩,⟨(R (R Z695 u30 30) u46 46),(R u34 (R u1 Z1668 1) 34),(R u62 Z2755 62),Z3930⟩,⟨Z940,(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,Z995,Z2014,Z3327⟩,⟨(R Z403 u71 71),Z1205,(R Z2196 u59 59),Z3635⟩,⟨Z580,(R u32 Z1401 32),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z779,Z1781,(R (R Z2883 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,Z1038,(R u112 Z2052 112),Z3462⟩,⟨(R u65 Z450 65),Z1254,(R (R Z2299 u46 46) u61 61),Z3706⟩,⟨Z622,(R Z1445 u96 96),Z2679,Z3895⟩,⟨(R Z824 u96 96),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4125,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2093,Z3528⟩,⟨Z518,(R u18 Z1290 18),(R u63 Z2394 63),Z3765⟩,⟨Z651,(R u127 (R u95 Z1595 95) 127),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u82 Z910 82),Z1892,Z2994,Z4007⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4159,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1156,(R u98 Z2151 98),Z3582⟩,⟨Z544,(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3823⟩,⟨Z718,(R u98 Z1735 98),(R u62 Z2767 62),Z3936⟩,⟨Z952,(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1007 82),Z2030,Z3335⟩,⟨(R u1 Z420 1),Z1224,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3651⟩,⟨Z591,(R u32 Z1407 32),Z2653,Z3874⟩,⟨Z788,Z1791,(R (R Z2907 u119 119) u128 128),Z3963⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,Z2056,Z3488⟩,⟨Z460,Z1265,(R u110 Z2307 110),Z3719⟩,⟨Z627,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2690,Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1850 u108 108),Z2958,Z3984⟩⟩,⟨⟨⟨Z276,Z4130,Z276,Z276⟩,(R u82 Z1103 82),Z2102,Z3540⟩,⟨Z524,(R u82 Z1322 82),(R u63 Z2401 63),Z3784⟩,⟨Z657,(R (R u95 Z1600 95) u96 96),Z2745,Z3920⟩,⟨Z924,(R Z1899 u97 97),(R (R Z3012 u114 114) u126 126),Z4011⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4165,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1178 u71 71) u119 119),(R u98 Z2163 98),Z3594⟩,⟨Z548,(R u95 Z1372 95),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u7 Z729 7),Z1746,Z2782,Z3941⟩,⟨Z963,Z1959,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1011 82),Z2041,Z3384⟩,⟨(R u1 Z426 1),(R Z1233 u96 96),Z2227,Z3670⟩,⟨Z612,Z1418,Z2657,Z3879⟩,⟨(R u112 Z807 112),(R Z1796 u97 97),Z2912,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4112,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1059,Z2065,Z3495⟩,⟨Z489,Z1277,(R u112 (R u110 Z2356 110) 112),Z3725⟩,⟨Z632,(R u95 Z1485 95),(R Z2696 u114 114),Z3904⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,(R Z2962 u123 123),Z3993⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4145,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1120 82),(R Z2112 u97 97),Z3559⟩,⟨Z530,Z1337,Z2488,Z3793⟩,⟨Z664,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3924⟩,⟨Z935,Z1905,Z3085,Z4017⟩⟩,⟨⟨(R u7 Z322 7),(R u32 Z1190 32),Z2174,Z3614⟩,⟨Z557,(R u95 Z1379 95),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u7 Z739 7),Z1763,(R (R Z2804 u114 114) u126 126),Z3947⟩,⟨Z967,Z1985,(R (R u62 (R (R (R Z3201 u30 30) u46 46) u61 61) 62) u64 64),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3321⟩,⟨(R Z400 u71 71),(R u32 Z1199 32),(R Z2193 u59 59),Z3620⟩,⟨Z564,Z1398,(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨(R (R Z772 u71 71) u111 111),Z1778,Z2875,Z3955⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4093,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1027,(R u112 Z2046 112),Z3451⟩,⟨(R u65 Z446 65),Z1247,(R Z2249 u48 48),Z3691⟩,⟨(R Z617 u108 108),Z1440,Z2671,Z3884⟩,⟨(R u112 Z816 112),(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,Z2088,Z3517⟩,⟨Z513,Z1286,(R u112 (R u110 Z2368 110) 112),Z3741⟩,⟨Z645,(R (R Z1550 u96 96) u126 126),Z2710,Z3912⟩,⟨(R u82 Z903 82),Z1882,(R u62 Z2972 62),Z3998⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4155,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u7 Z1135 7),(R u34 Z2137 34),Z3577⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2525,Z3803⟩,⟨(R (R Z697 u30 30) u46 46),(R u34 (R u1 Z1669 1) 34),Z2757,Z3932⟩,⟨Z941,(R u110 (R u98 Z1936 98) 110),(R (R Z3093 u59 59) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z2017,Z3328⟩,⟨Z405,Z1212,Z2211,Z3639⟩,⟨Z586,Z1403,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u32 Z780 32),Z1782,(R (R Z2884 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z172,Z4103,Z172,Z172⟩,Z1039,Z2053,Z3463⟩,⟨(R u65 Z452 65),Z1256,(R (R Z2300 u46 46) u61 61),Z3708⟩,⟨Z624,Z1447,Z2680,Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2946,Z3981⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4127,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1089 18),Z2094,Z3536⟩,⟨Z519,(R u18 Z1297 18),(R u63 Z2396 63),Z3771⟩,⟨Z652,(R u127 (R u95 Z1597 95) 127),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1893,Z2995,Z4008⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u95 Z1157 95),(R u98 Z2152 98),Z3589⟩,⟨Z545,(R u95 Z1368 95),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z724,(R u98 Z1736 98),(R u62 Z2768 62),Z3937⟩,⟨Z953,(R u110 (R u98 Z1948 98) 110),(R (R Z3119 u123 123) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1008 82),(R Z2033 u48 48),Z3337⟩,⟨(R u1 Z421 1),Z1227,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3665⟩,⟨Z597,(R u32 Z1412 32),Z2654,Z3875⟩,⟨(R u32 Z789 32),Z1792,(R (R Z2909 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨Z194,Z4109,Z194,Z194⟩,Z1052,(R u112 Z2057 112),Z3489⟩,⟨Z471,Z1268,(R u110 Z2309 110),Z3721⟩,⟨Z628,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2691,Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z2959 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R u82 Z1109 82),Z2103,Z3543⟩,⟨Z525,(R u82 Z1323 82),(R u63 Z2402 63),Z3787⟩,⟨Z658,(R u32 Z1623 32),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨Z925,(R Z1900 u97 97),(R (R Z3016 u114 114) u126 126),Z4012⟩⟩,⟨⟨(R u7 Z318 7),Z1182,Z2170,Z3595⟩,⟨Z551,(R u95 Z1373 95),Z2594,Z3832⟩,⟨Z731,Z1751,Z2783,Z3943⟩,⟨Z964,(R u7 Z1971 7),(R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u112 Z2042 112),Z3385⟩,⟨(R u65 Z437 65),Z1235,Z2231,Z3680⟩,⟨(R Z613 u108 108),Z1424,Z2664,Z3880⟩,⟨Z808,Z1799,Z2920,Z3970⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,Z2076,Z3496⟩,⟨Z498,Z1280,(R u112 (R u110 Z2357 110) 112),Z3733⟩,⟨Z633,(R u95 Z1487 95),(R Z2697 u114 114),Z3906⟩,⟨(R u18 Z890 18),Z1874,(R (R Z2964 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4147,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3560⟩,⟨Z531,Z1341,Z2499,Z3794⟩,⟨Z665,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2751 u125 125),Z3926⟩,⟨Z936,(R u34 Z1911 34),Z3086,Z4018⟩⟩,⟨⟨(R u7 Z323 7),(R u32 Z1191 32),Z2177,Z3615⟩,⟨Z558,(R u95 Z1384 95),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R Z747 u31 31),Z1764,(R (R Z2805 u114 114) u126 126),Z3949⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
