import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 5704933397) (lf 1491102) (lf 1161964990027153418)) (node (lf 87971601793166) (lf 1941733) (lf 16913309820) (lf 87971601793166)) (node (lf 1450033) (lf 206715971502136) (lf 1450033) (lf 1450033)) (node (lf 13893181639) (lf 3490145) (lf 13893181639) (lf 13893181639))) (node (node (lf 13892722831) (lf 118761685926038) (lf 15435874339) (lf 13892722831)) (node (lf 10773348927599370633250) (lf 860201) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685090997) (lf 3449251) (lf 12685090997) (lf 12685090997)) (node (lf 119860593524939) (lf 3441009) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 10182981059645553156114) (lf 120960977617098) (lf 1491011) (lf 10182981059645553156114)) (node (lf 15503646887) (lf 8389500973) (lf 15503646887) (lf 15503646887)) (node (lf 101717040857256) (lf 3375425) (lf 101717040857256) (lf 101717040857256)) (node (lf 114912858267791) (lf 3539321) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 1270030489893355530) (lf 1585320401323098144) (lf 1523813) (lf 1270030489893355530)) (node (lf 128655344107691) (lf 133605898215603) (lf 128655344107691) (lf 128655344107691)) (node (lf 139100906021021) (lf 3359063) (lf 139100906021021) (lf 139100906021021)) (node (lf 941365585509941392) (lf 126453501706256) (lf 941365585509941392) (lf 941365585509941392)))) (node (node (node (lf 1368215) (lf 14295916693) (lf 14362591318) (lf 1368215)) (node (lf 18143888220177) (lf 1612345848116068390) (lf 18143888220177) (lf 18143888220177)) (node (lf 97318524493969) (lf 1711436585663037532) (lf 97318524493969) (lf 97318524493969)) (node (lf 15503909063) (lf 3309923) (lf 15503909063) (lf 15503909063))) (node (node (lf 13892837519) (lf 6510288983) (lf 1425475) (lf 13892837519)) (node (lf 1482925) (lf 1630362445917470762) (lf 1482925) (lf 1482925)) (node (lf 101717107859607) (lf 3244303) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448843) (lf 3539313) (lf 5436448843) (lf 5436448843))) (node (node (lf 12282224791) (lf 1810525) (lf 15033876576) (lf 12282224791)) (node (lf 12416524455) (lf 130307900154029) (lf 12416524455) (lf 12416524455)) (node (lf 103916399648923) (lf 3506497) (lf 103916399648923) (lf 103916399648923)) (node (lf 113813011087502) (lf 3416479) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 119859250970779) (lf 15101272225) (lf 16912957564) (lf 119859250970779)) (node (lf 12684992683) (lf 133605831098546) (lf 12684992683) (lf 12684992683)) (node (lf 466977) (lf 3490135) (lf 466977) (lf 466977)) (node (lf 63228026216531) (lf 1490968) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 40133852274697) (lf 16443416725) (lf 1876126) (lf 40133852274697)) (node (lf 2214797329) (lf 127558852821158) (lf 2214797329) (lf 2214797329)) (node (lf 133602945179827) (lf 14020088509751603462204) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399305) (lf 3359083) (lf 14027399305) (lf 14027399305))) (node (node (lf 26940249612303) (lf 123709622509781) (lf 15033811040) (lf 26940249612303)) (node (lf 1368103) (lf 129207851638955) (lf 1368103) (lf 1368103)) (node (lf 101167352037526) (lf 3244315) (lf 101167352037526) (lf 101167352037526)) (node (lf 14832738507) (lf 3506547) (lf 14832738507) (lf 14832738507))) (node (node (lf 48929945346069) (lf 105181121517887267174711324) (lf 15704965226) (lf 48929945346069)) (node (lf 15637881001) (lf 202317388120112) (lf 15637881001) (lf 15637881001)) (node (lf 103366643761306) (lf 3227973) (lf 103366643761306) (lf 103366643761306)) (node (lf 6510223439) (lf 3539325) (lf 6510223439) (lf 6510223439))) (node (node (lf 85837127663781805736280084) (lf 63229100089443) (lf 126458199326806) (lf 85837127663781805736280084)) (node (lf 15906218125) (lf 8389566517) (lf 15906218125) (lf 15906218125)) (node (lf 1679561) (lf 3473755) (lf 1679561) (lf 1679561)) (node (lf 133605092925651) (lf 15435874328) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 112161729937549) (lf 1540279456911376406) (lf 16912728188) (lf 112161729937549)) (node (lf 88521357631633) (lf 860263) (lf 88521357631633) (lf 88521357631633)) (node (lf 3825639445) (lf 3227907) (lf 3825639445) (lf 3825639445)) (node (lf 50033081278475) (lf 3506539) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 7674638256168252850316) (lf 1558296054712647754) (lf 15704899690) (lf 7674638256168252850316)) (node (lf 127005875314855) (lf 129207784521898) (lf 127005875314855) (lf 127005875314855)) (node (lf 3825541145) (lf 3309861) (lf 3825541145) (lf 3825541145)) (node (lf 15906480269) (lf 3424633) (lf 15906480269) (lf 15906480269))) (node (node (lf 84628054252200188107210760) (lf 139103322218709) (lf 13825949774) (lf 84628054252200188107210760)) (node (lf 129205167038635) (lf 1666395641519816786) (lf 129205167038635) (lf 129205167038635)) (node (lf 4094009373) (lf 3408207) (lf 4094009373) (lf 4094009373)) (node (lf 6510223433) (lf 11678122000) (lf 6510223433) (lf 6510223433))) (node (node (lf 88521357615255) (lf 133056343867619) (lf 126458870415456) (lf 88521357615255)) (node (lf 96768768688294) (lf 139104664576181) (lf 96768768688294) (lf 96768768688294)) (node (lf 125358554317000) (lf 3318163) (lf 125358554317000) (lf 125358554317000)) (node (lf 133055538430163) (lf 12483526684) (lf 133055538430163) (lf 133055538430163))))) (node (node (node (node (lf 1237135) (lf 14564368595) (lf 1523870) (lf 1237135)) (node (lf 87971601760398) (lf 2007269) (lf 128658296356966) (lf 87971601760398)) (node (lf 3288670225) (lf 206715971371064) (lf 3288670225) (lf 3288670225)) (node (lf 127008023109831) (lf 3514795) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 96217938927759) (lf 118761685827734) (lf 15704342563) (lf 96217938927759)) (node (lf 1417385) (lf 128108407095464) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 3482023) (lf 16443187381) (lf 16443187381)) (node (lf 128656686547147) (lf 3457393) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 14228553877) (lf 120960977617050) (lf 13825917006) (lf 14228553877)) (node (lf 1384489) (lf 110016824868412175078228012) (lf 1384489) (lf 1384489)) (node (lf 12416630964) (lf 3408193) (lf 12416630964) (lf 12416630964)) (node (lf 114363102478534) (lf 3187075) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 102815008792731) (lf 1585320401323032608) (lf 1876154) (lf 102815008792731)) (node (lf 4094042157) (lf 134156727894226) (lf 4094042157) (lf 4094042157)) (node (lf 1135011022027194524) (lf 3408215) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1728595) (lf 128652524994576) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1630359) (lf 14832836821) (lf 14631026778) (lf 1630359)) (node (lf 2214830105) (lf 1612345298024710182) (lf 2214830105) (lf 2214830105)) (node (lf 97318323159184) (lf 1711436585663037500) (lf 97318323159184) (lf 97318323159184)) (node (lf 5973352521) (lf 3359079) (lf 5973352521) (lf 5973352521))) (node (node (lf 13892968591) (lf 53332287348761) (lf 13825851470) (lf 13892968591)) (node (lf 1876141) (lf 1630362445917274154) (lf 1876141) (lf 1876141)) (node (lf 828762948696850582) (lf 3522833) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7315497035) (lf 3359091) (lf 7315497035) (lf 7315497035))) (node (node (lf 14429708439) (lf 68725987057755) (lf 1491045) (lf 14429708439)) (node (lf 15637749927) (lf 1135037413930598604) (lf 15637749927) (lf 15637749927)) (node (lf 102816351084699) (lf 3522881) (lf 102816351084699) (lf 102816351084699)) (node (lf 1712209) (lf 3441021) (lf 1712209) (lf 1712209))) (node (node (lf 1286173) (lf 15101206689) (lf 15435874371) (lf 1286173)) (node (lf 15906218155) (lf 2007157) (lf 15906218155) (lf 15906218155)) (node (lf 1441184869865881632) (lf 3359067) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 50033618214931) (lf 1523736) (lf 50033618214931) (lf 50033618214931)))) (node (node (node (lf 109962438246537) (lf 1761367) (lf 15436333158) (lf 109962438246537)) (node (lf 53328528744465) (lf 127558852591782) (lf 53328528744465) (lf 53328528744465)) (node (lf 133603213631667) (lf 2072801) (lf 133603213631667) (lf 133603213631667)) (node (lf 1663051) (lf 3391851) (lf 1663051) (lf 1663051))) (node (node (lf 82209907429036952849055752) (lf 123709622509769) (lf 1425509) (lf 82209907429036952849055752)) (node (lf 161630893957154) (lf 129758144512202) (lf 161630893957154) (lf 161630893957154)) (node (lf 100617260679318) (lf 3490077) (lf 100617260679318) (lf 100617260679318)) (node (lf 15906480331) (lf 3309941) (lf 15906480331) (lf 15906480331))) (node (node (lf 31338296188951) (lf 123709890978005) (lf 16241836146) (lf 31338296188951)) (node (lf 1400875) (lf 202317387923504) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 3293509) (lf 102816283967642) (lf 102816283967642)) (node (lf 53331750412305) (lf 3383707) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 85837127663781805736280076) (lf 106994141370980030466244642) (lf 15369715802) (lf 85837127663781805736280076)) (node (lf 97318524510375) (lf 68727329169461) (lf 97318524510375) (lf 97318524510375)) (node (lf 1745097) (lf 3490139) (lf 1745097) (lf 1745097)) (node (lf 133605361361107) (lf 15704342552) (lf 133605361361107) (lf 133605361361107)))) (node (node (node (lf 1171471) (lf 1540278906820018198) (lf 1425443) (lf 1171471)) (node (lf 123705863954589) (lf 7047274569) (lf 123705863954589) (lf 123705863954589)) (node (lf 7852204085) (lf 3293443) (lf 7852204085) (lf 7852204085)) (node (lf 129206509478091) (lf 3178861) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 5570207763) (lf 1558296054712647706) (lf 16241770610) (lf 5570207763)) (node (lf 12282355879) (lf 1941613) (lf 12282355879) (lf 12282355879)) (node (lf 466985) (lf 3326245) (lf 466985) (lf 466985)) (node (lf 1504246261309063238) (lf 3449251) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 1269787) (lf 123709890928797) (lf 14362820694) (lf 1269787)) (node (lf 129205167055019) (lf 1666395641519816754) (lf 129205167055019) (lf 129205167055019)) (node (lf 8389107741) (lf 3440975) (lf 8389107741) (lf 8389107741)) (node (lf 6510223377) (lf 12214992912) (lf 6510223377) (lf 6510223377))) (node (node (lf 88521357615247) (lf 133056612303075) (lf 15435874405) (lf 88521357615247)) (node (lf 96768768688270) (lf 134706483601589) (lf 96768768688270) (lf 96768768688270)) (node (lf 1630279) (lf 3375457) (lf 1630279) (lf 1630279)) (node (lf 1744981) (lf 126454307012636) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1368207) (lf 14832804051) (lf 1294403) (lf 1368207)) (node (lf 87421510402190) (lf 1612345848116297798) (lf 133056342933606) (lf 87421510402190)) (node (lf 401425) (lf 206715166064696) (lf 401425) (lf 401425)) (node (lf 14430101703) (lf 3539297) (lf 14430101703) (lf 14430101703))) (node (node (lf 113810124972175) (lf 118211594469526) (lf 1491118) (lf 113810124972175)) (node (lf 1482921) (lf 1925227) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 3547567) (lf 16443220149) (lf 16443220149)) (node (lf 128657491853515) (lf 3482023) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 1237015) (lf 120960977551514) (lf 14362787926) (lf 1237015)) (node (lf 3825606697) (lf 139104127639757) (lf 3825606697) (lf 3825606697)) (node (lf 12416630952) (lf 3440961) (lf 12416630952) (lf 12416630952)) (node (lf 114363102478478) (lf 3375485) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 120409073901723) (lf 1585320401054597152) (lf 15436562534) (lf 120409073901723)) (node (lf 7315267629) (lf 134156727894194) (lf 7315267629) (lf 7315267629)) (node (lf 499769) (lf 3424599) (lf 499769) (lf 499769)) (node (lf 50033618231379) (lf 1294360) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 1630375) (lf 16443449557) (lf 15033679968) (lf 1630375)) (node (lf 2214830097) (lf 127008828350631) (lf 2214830097) (lf 2214830097)) (node (lf 1466419) (lf 1711436585662906428) (lf 1466419) (lf 1466419)) (node (lf 15638012103) (lf 3408231) (lf 15638012103) (lf 15638012103))) (node (node (lf 113811198828687) (lf 5973401625) (lf 14362722390) (lf 113811198828687)) (node (lf 1876149) (lf 1630361895557480490) (lf 1876149) (lf 1876149)) (node (lf 101167352135846) (lf 3178773) (lf 101167352135846) (lf 101167352135846)) (node (lf 6241787981) (lf 3391859) (lf 6241787981) (lf 6241787981))) (node (node (lf 118209782210711) (lf 53332555816989) (lf 1876150) (lf 118209782210711)) (node (lf 12416589993) (lf 1135037413527748780) (lf 12416589993) (lf 12416589993)) (node (lf 103366643826858) (lf 3547567) (lf 103366643826858) (lf 103366643826858)) (node (lf 53331750412361) (lf 3473789) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 33537319477275) (lf 1013430876934635680) (lf 15704342595) (lf 33537319477275)) (node (lf 12685025453) (lf 8389566579) (lf 12685025453) (lf 12685025453)) (node (lf 614467) (lf 3391835) (lf 614467) (lf 614467)) (node (lf 63228026183699) (lf 15033171992) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 15944059559947) (lf 1540279456911474758) (lf 15704768618) (lf 15944059559947)) (node (lf 6509830169) (lf 127008761233574) (lf 6509830169) (lf 6509830169)) (node (lf 133053390684339) (lf 3162371) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033081294923) (lf 3441003) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 114909770817673) (lf 123159866671304) (lf 1876142) (lf 114909770817673)) (node (lf 100617059377319) (lf 129758144512170) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515577) (lf 3522845) (lf 1515577) (lf 1515577)) (node (lf 15906513101) (lf 3252619) (lf 15906513101) (lf 15906513101))) (node (node (lf 84628054144109948558278664) (lf 123709890977997) (lf 16912924796) (lf 84628054144109948558278664)) (node (lf 102816082665643) (lf 202317119488048) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548349) (lf 3342661) (lf 1548349) (lf 1548349)) (node (lf 5436465169) (lf 9663873040) (lf 5436465169) (lf 5436465169))) (node (node (lf 8117414157133615939732) (lf 133606435250403) (lf 126458467762266) (lf 8117414157133615939732)) (node (lf 96218744414351) (lf 112434676543674628493180980) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745101) (lf 3539291) (lf 1745101) (lf 1745101)) (node (lf 133605361377491) (lf 11678220316) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 148435143614474) (lf 119311441748119) (lf 1490979) (lf 148435143614474)) (node (lf 123705863954577) (lf 7047274537) (lf 123705863954577) (lf 123705863954577)) (node (lf 12416622771) (lf 3326211) (lf 12416622771) (lf 12416622771)) (node (lf 129207314784459) (lf 3375473) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 15944596496403) (lf 1558296054712582170) (lf 16912859260) (lf 15944596496403)) (node (lf 127005875364007) (lf 8389501035) (lf 127005875364007) (lf 127005875364007)) (node (lf 466969) (lf 3309863) (lf 466969) (lf 466969)) (node (lf 1504246261309030414) (lf 3473785) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 50029725442067) (lf 1843297) (lf 14631256154) (lf 50029725442067)) (node (lf 102266259734699) (lf 1666395641519685682) (lf 102266259734699) (lf 102266259734699)) (node (lf 103916399599773) (lf 3457359) (lf 103916399599773) (lf 103916399599773)) (node (lf 114912858316945) (lf 12483428368) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 88521357582479) (lf 1876195) (lf 15436914790) (lf 88521357582479)) (node (lf 96768768655502) (lf 1135041811574325428) (lf 96768768655502) (lf 96768768655502)) (node (lf 56630687899719) (lf 3440993) (lf 56630687899719) (lf 56630687899719)) (node (lf 5973385299) (lf 1294371) (lf 5973385299) (lf 5973385299))))) (node (node (node (node (lf 1630351) (lf 16443416787) (lf 13825720398) (lf 1630351)) (node (lf 1318945) (lf 1612345848116297766) (lf 138553901154406) (lf 1318945)) (node (lf 97318524526737) (lf 2072701) (lf 97318524526737) (lf 97318524526737)) (node (lf 15503843527) (lf 3162467) (lf 15503843527) (lf 15503843527))) (node (node (lf 11745353871) (lf 1777753) (lf 1523886) (lf 11745353871)) (node (lf 1876137) (lf 1630362445917470794) (lf 1876137) (lf 1876137)) (node (lf 101717107957911) (lf 3383707) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679437) (lf 3506545) (lf 1679437) (lf 1679437))) (node (node (lf 47830433718291) (lf 120410617757850) (lf 14631223386) (lf 47830433718291)) (node (lf 11879653543) (lf 139104127639725) (lf 11879653543) (lf 11879653543)) (node (lf 12416614568) (lf 3473729) (lf 12416614568) (lf 12416614568)) (node (lf 114363102445710) (lf 3391869) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 119859250954395) (lf 15101304993) (lf 16241868914) (lf 119859250954395)) (node (lf 11879686315) (lf 134156727763122) (lf 11879686315) (lf 11879686315)) (node (lf 499761) (lf 3473751) (lf 499761) (lf 499761)) (node (lf 63228026200147) (lf 1425432) (lf 63228026200147) (lf 63228026200147)))) (node (node (node (lf 891803995751956616) (lf 16443482325) (lf 1294437) (lf 891803995751956616)) (node (lf 6509830173) (lf 127558852821190) (lf 6509830173) (lf 6509830173)) (node (lf 102816619602099) (lf 1711436585126035516) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564335817) (lf 3506535) (lf 14564335817) (lf 14564335817))) (node (node (lf 1187857) (lf 6510288921) (lf 14631157850) (lf 1187857)) (node (lf 125356406571176) (lf 130307900334283) (lf 125356406571176) (lf 125356406571176)) (node (lf 101167352135830) (lf 3522841) (lf 101167352135830) (lf 101167352135830)) (node (lf 14027432139) (lf 3424627) (lf 14027432139) (lf 14027432139))) (node (node (lf 14429905047) (lf 68725718605853) (lf 15436529766) (lf 14429905047)) (node (lf 15637815465) (lf 202317388120144) (lf 15637815465) (lf 15637815465)) (node (lf 103366643826842) (lf 3178821) (lf 103366643826842) (lf 103366643826842)) (node (lf 5436465225) (lf 3506557) (lf 5436465225) (lf 5436465225))) (node (node (lf 51131384569877) (lf 1859683) (lf 15369683030) (lf 51131384569877)) (node (lf 15906349229) (lf 8389566549) (lf 15906349229) (lf 15906349229)) (node (lf 11953940565911115726914) (lf 3440987) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 120410953392339) (lf 1875992) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 24740957921293) (lf 1540279456911474710) (lf 16241639538) (lf 24740957921293)) (node (lf 6509830161) (lf 1908841) (lf 6509830161) (lf 6509830161)) (node (lf 4094107701) (lf 3187075) (lf 4094107701) (lf 4094107701)) (node (lf 58829979639883) (lf 3457387) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 114910844690577) (lf 1794139) (lf 15436464230) (lf 114910844690577)) (node (lf 12282306727) (lf 129758144315562) (lf 12282306727) (lf 12282306727)) (node (lf 3825639449) (lf 3178789) (lf 3825639449) (lf 3825639449)) (node (lf 15906611405) (lf 3375481) (lf 15906611405) (lf 15906611405))) (node (node (lf 84628054252200188107210772) (lf 139103053766813) (lf 1523779) (lf 84628054252200188107210772)) (node (lf 129204361732267) (lf 1990771) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094074909) (lf 3359055) (lf 4094074909) (lf 4094074909)) (node (lf 6510223437) (lf 10604380176) (lf 6510223437) (lf 6510223437))) (node (node (lf 8117414155484147122316) (lf 128658297356515) (lf 15369764960) (lf 8117414155484147122316)) (node (lf 792729753094504590) (lf 139104664576213) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1876181) (lf 3244381) (lf 1876181) (lf 1876181)) (node (lf 119861130461395) (lf 12215091228) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 10671497359) (lf 118761685926086) (lf 1523747) (lf 10671497359)) (node (lf 123156108116112) (lf 860233) (lf 123156108116112) (lf 123156108116112)) (node (lf 16443154611) (lf 3350935) (lf 16443154611) (lf 16443154611)) (node (lf 129207314800843) (lf 3408241) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 29139004497941) (lf 1558295504352788506) (lf 1523894) (lf 29139004497941)) (node (lf 15503581351) (lf 8389501005) (lf 15503581351) (lf 15503581351)) (node (lf 3825541145) (lf 3350935) (lf 3825541145) (lf 3825541145)) (node (lf 114912858300559) (lf 3506553) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 50029725442059) (lf 1585320401323098192) (lf 15033909344) (lf 50029725442059)) (node (lf 128654538801323) (lf 1666395090623021106) (lf 128654538801323) (lf 128654538801323)) (node (lf 139100906021037) (lf 3539279) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709085573265) (lf 123154966773776) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 87971601793174) (lf 1908965) (lf 15704342629) (lf 87971601793174)) (node (lf 96218677297294) (lf 206715971502168) (lf 96218677297294) (lf 96218677297294)) (node (lf 56630687948871) (lf 3473761) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852433491) (lf 1425566) (lf 7852433491) (lf 7852433491))))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea244c10507b1 0x63c0bc448b83a2 0x123624482d4831f 0xd2a247c3d30715) (w 0xeec1dc4325864a 0xee41dd83a08697 0x10c406d845e8923 0x12561dd837c8927)) (q (w 0xbfa24bc2650772 0xee418144998532 0x123c1db43218642 0xa6424c82850937) (w 0x127e06582a2893b 0x63e0e381af031d 0x3a0d7c3d30739 0x3fa0c8c1bf0322))) (q (q (w 0x128605d81bf81b6 0x4ca251c1130299 0x63c0e444a58162 0x123614c848c831f) (w 0x20a253c0bf0525 0x13404244a9813a 0x12b609182fc8957 0xe02257c0bd0521)) (q (w 0xe941ae44b18706 0xf1c1e4834286bb 0x12d61e9836a8967 0xc7c1aa44b786f6) (w 0x70a18fc33b02de 0xeec1b2433b8306 0x12ee1e983608973 0x111225ec0bd0265)))) (q (q (q (w 0xdea25fc4490452 0xf241e344c18976 0x130e23780ae878f 0x212262c28305c9) (w 0xb404244c780ca 0x132e13a82b48993 0xdec266c3d306ad 0xdb61e4836c899f)) (q (w 0xa4a1b1c23b06c6 0x2f407f44d1817a 0x12140f4847489a7 0xfd40ad843c890b) (w 0x105c138841489ab 0xc8e19183a289af 0xe42114c2290859 0x61c0e3439187a6))) (q (q (w 0x514052814289b3 0x5161dd83ae8287 0x68a1d5c3d30755 0x6c612182470362) (w 0x91e15383910789 0x53a1d7c3b70609 0xc5226dc11d0242 0x419b84dd8786)) (q (w 0xeac1db43378142 0xf241c642db85b6 0xeb616f828b075a 0x226fc2ed0831) (w 0x38218ac317062a 0x9f413c431781ce 0x138614c830484f3 0x3ea0d7c1af06ad))))) (q (q (q (q (w 0x18c04f44e381b6 0xe5e1d2839689cb 0x139e07480ed01f5 0x27a1c9c3c90725) (w 0x12ec1ce4025804a 0x13a613581c68793 0x912275c2690105 0x3411244ed84aa)) (q (w 0xb40e244ef8012 0x13ce135808289e3 0x5e227ac00d0445 0x892119c2310466) (w 0x28c0a344f7830a 0xbb4116830289f3 0x7060e0808289f7 0xb52123c247061d))) (q (q (w 0xf1418744fd8742 0x13741a74327864e 0x4ca26ec16f0002 0x44c0a944ff8226) (w 0xc7e18f80a08a03 0x99213bc27d04ed 0xe0c1d3450383b6 0x141610782e2874f)) (q (w 0x9e2283c1f30486 0x66426e4509851a 0x68c1204195832a 0x8e4193836a8347) (w 0xa5c17582fe8483 0xa9a193c28f05c6 0x130413244dd857a 0x59c168450b8432)))) (q (q (q (w 0x9041b583d3073a 0x4940a642418472 0x125c1824125823e 0x6821b5c299045e) (w 0x8f224bc17903de 0xc4c0b1450d8496 0x8ec25b826082c7 0xf9c09e83048a1f)) (q (w 0xe061d383808a23 0x76c04b8503091a 0x44c17243a787b2 0x144e02480848a07) (w 0x12561b2849504c1 0x5ba28ac22f07cd 0x14c1f3435586aa 0x145e11683e680a7))) (q (q (w 0xa3c28cc00d0521 0x147605182a30a37 0x9d417182f7059a 0x126c182451f82ea) (w 0x10dc290c299050a 0x10f40b2830a8a47 0x59617582f70602 0x592292c22b07cd)) (q (w 0xe2c1e983b7078a 0x3ac15c826f050a 0xaec21a82cd0532 0xb3a0b2c2f702ea) (w 0x10dc14c84990922 0x14a608984268a4f 0x884106852b85ce 0x2c110452d809e)))))) (q (q (q (q (q (w 0x14b4212452f843e 0x5ec0e581c28a5b 0x10dc15d81650a4e 0x5fc0b2453185d6) (w 0x14ac21b85310856 0x70a0b2c52d085a 0x1092295c1c5000e 0x14b4216851702ca)) (q (w 0xb440b3830a82cb 0xee41dd83a10796 0xbac21b82990932 0x10920b3c2f7087a) (w 0x14ce17485318a52 0x149a0b2c165055e 0xe0412f452783a2 0x52c06e425f859e))) (q (q (w 0x14d60a684268703 0x5960b284350a3d 0x21c080803907b1 0xbf2018c01b0062) (w 0x240974039823e 0x12b4212811f825a 0xb1428fc53105ce 0x59621a816502f2)) (q (w 0xe6171803905d1 0x97a29ac1550a69 0x14ac21581d10a2a 0xb140da843d0496) (w 0x10dc21882990576 0xb3c1e482148a6f 0x9921e4c1d102fe 0xdfc182821700a6)))) (q (q (q (w 0xe8c1d283bd06ce 0x14ac0e58053859e 0x10b411483c90856 0xa6429b817903e2) (w 0x5940f182bb086a 0xfd229bc431086e 0x55402d806d00ea 0x92c120406d810e)) (q (w 0x1d615d84370532 0x1274291811b05e9 0xe241d9817b04e6 0xd4c0108379038e) (w 0x76c0eb816f07b2 0x106c21481cb03b2 0x1d402984370866 0x8a414c83c90856))) (q (q (w 0x78c15d82a505ae 0x7c421681fb0326 0x59421a81b302f2 0x862188537086e) (w 0x99416980310379 0xeec1bd839d06b6 0x8541b0836507a6 0x5fc0f1852503a2)) (q (w 0x6d40dc852b0856 0x7cc0bc84310366 0x10bc0fa842d086a 0xaec21b81650042) (w 0xc600f80828043 0xe8416883ff0912 0x4f418283b90776 0x89c10e83e704d2))))) (q (q (q (q (w 0x1d609e83e680a7 0x4ca08dc3b70a21 0xffc089804d09ea 0xa640298425084e) (w 0xf0c1a74053886e 0xbbc139816f070e 0xb3c24c8285039e 0xe0c1ce83b7071e)) (q (w 0x8541b0836907a6 0x10ac28b817f0532 0x10f4029842d0a56 0x69c0d982c5036a) (w 0xb5c219841b0852 0x5940f182bb054a 0x1092029c4370042 0x26c03b80690226))) (q (q (w 0x904172824f07ea 0xa642958193055e 0x78c21b82070412 0x10bc21e826d0576) (w 0xb3407880ef03e6 0x5e410182050626 0x10d4029802102ca 0x85425d811a8043)) (q (w 0x84215817f0a2e 0x5e40f8842d0532 0x78c21b8053086a 0x14a4097402182ca) (w 0x1a60228135084a 0x85a077c3130879 0xef428b830500d2 0xb3c1d183a506ce)))) (q (q (q (w 0x8415d82990396 0x14c0bc81f1085a 0x10dc0b281e3086a 0x14e06681308043) (w 0xa42034c1930571 0x62414740f18172 0x10ac0e8825f052e 0xe04122411b8676)) (q (w 0x6cc0db82c90572 0x6de13a81f302f2 0x7da0dcc35102dd 0x92c13a82370236) (w 0xb140da8515087a 0xaec21a81790366 0xa3a08dc02102ca 0x6d615181b3830e))) (q (q (w 0x146a0d9c2750365 0x61c14a41cf852e 0x6d413a81b30196 0xd9c10a41b384ea) (w 0xa541d1817b074a 0xa5c15180cb059e 0x6cc21581d10a36 0x46c0f8842d0452)) (q (w 0x5940f182bb086a 0xa5208dc02104ea 0xbfa0d9c28f093e 0x6dc17282eb039e) (w 0xd841e983b704ea 0x7d42168229042a 0x5940f1811b085e 0x8413a81b302f6))))))) (q (q (q (q (q (q (w 0x7dc0b2411b886a 0x9d40d98189046e 0xb320dac021086a 0x6d40ba851d0626) (w 0x10d413a811b0862 0xa8c28c411b8042 0xb1417282fd014a 0x10bc0f98179036e)) (q (w 0x59421a81b30236 0x109a010c02104ea 0x5ba052c3ff00ca 0x134212411b86a6) (w 0xc1c28f416587fe 0x39427e41b5886a 0xe6c1dc82c30776 0xbac1e182ff0a4e))) (q (q (w 0x9bc13982e3070e 0xb5c219841b0852 0x74421b8299054a 0xdec0b4826481cb) (w 0xa14291838b07a6 0x5a60e884370532 0x10f418982350a5d 0x7741d341b7836a)) (q (w 0x73e21b819b0a56 0x10ac0bf80e502d1 0x69c21b8229039e 0xc4c21840e5885a) (w 0x10f40db80e502d3 0x39621a8179036a 0x1fa0d3c38306e5 0x6de04d81b58092)))) (q (q (q (w 0xaca0e7c53105cd 0x30c0a341d78342 0xcf405880b3025a 0xd4c1c58379050e) (w 0xedc0be816f07a6 0x59c17f849d057e 0x9bc21283e7045a 0x10a414c853105d2)) (q (w 0x10dc0fd84330836 0xbdc21e82fb05d6 0x1b418640b381ca 0xdbc1e582610a1a) (w 0x73a036c24b06fa 0x73a059c42d0166 0x14b407240c3841a 0x2741ff40b38166))) (q (q (w 0x59e15881c881cb 0x3720b7c17f0375 0x684121814b0a3a 0x5d410781b3030e) (w 0x37621a82e905c6 0x10d406e83130071 0x2cc26582750566 0xa5c17f40dd8042)) (q (w 0x109a0fac51b0452 0x68417485070296 0x61c19341fb82ea 0x8a403683bb0772) (w 0x87a036c2e305d6 0x67c217806d0306 0x844107843d03f6 0xb8c265820d05ee))))) (q (q (q (q (w 0x8413a82b30326 0x1b606e84310166 0xf4c1db818903e9 0x6cc0bd848b06ae) (w 0xb8c175842b086a 0x10c403681790336 0xacc0c9843501ba 0x1b601080b304ea)) (q (w 0x85c14380450949 0xedc1e983610716 0xf9c116813d060a 0xb941378299084a) (w 0x81c21b81e30a62 0x10b4036843502f2 0x37614184ac8167 0xa8a0c1c28305f9))) (q (q (w 0xa04166419b84fe 0x7ee14082ca83eb 0x6520c0c1810321 0xc6c000416d82da) (w 0x65618e80008323 0x282000c3190001 0xe0c19940a18672 0x8361a6832a8413)) (q (w 0xcd2108c34d065d 0xed4000421d869a 0x6e61da81b88003 0x46a0c8c3790321) (w 0xcfc0ca411b86f2 0x87e13e827a832b 0x1b40bc81f10165 0x13ac11140b3886a)))) (q (q (q (w 0x594099800d000a 0xffc298842503ee 0x674052824483e3 0x8a60ba81f104aa) (w 0x1b2120c0750601 0x6ca059c0b30452 0x5e40f981a1030e 0x6cc0c481f68343)) (q (w 0x10d40d08175033a 0x8413a82b300da 0x65c0b740218166 0x8413b853280db) (w 0x81c29882e48167 0x5e401082770166 0x62c18f40b3886a 0x53c07480de82df))) (q (q (w 0x7c401c418b82a6 0x8413b84350626 0x109a01cc0b302ea 0x2ce05285310316) (w 0x141201cc0210072 0x81c174418b840a 0x65c12341a185ca 0x62c21784d504de)) (q (w 0xaf4124825304b6 0x18c0a7418b887a 0xbac185815509aa 0xffc21383cd05ce) (w 0xaf426e83970a62 0x6820aac439087a 0x55413781f18a62 0x62c0d1842f032e)))))) (q (q (q (q (q (w 0x10d40bc83130856 0x37a0c5c0210872 0x53c0a983f502ba 0x8fc11c805b049e) (w 0x13741cc8427034e 0x78c21c826f05c2 0x10bc0cb81f102a7 0xc4c215843d03e6)) (q (w 0x5e40c580210872 0x83c0e7415d886a 0xc2c06985348317 0xe7c1c883c70552) (w 0x122416941a3873a 0x4ca0e7c1cb03be 0x70c0e2828d00fa 0x64c0d181cf04da))) (q (q (w 0xb9c13782eb02aa 0x14c41ff842505d2 0x62c21c843d057a 0x72203ec0c30626) (w 0xa40a98193030e 0x10f429883ff0342 0x1f40f9842f0626 0x10d40bc803902ba)) (q (w 0x304099407d8042 0x10940fb81650187 0x2a406f812482a7 0x14c40a982e70306) (w 0x5d401c8021084e 0xe6183823700fa 0x3ba03ec1e305cd 0xe4c15340398072)))) (q (q (q (w 0x10bc01080b281df 0x7b40b640218072 0xf2c1a582408073 0x10f412484d5061a) (w 0x10f421d82ed04b6 0x8421a817904b2 0x86a059c4370532 0x6cc03f817b008a)) (q (w 0xb6402d826f07fe 0x49621a81e90476 0x49421681650441 0xf1425d84b50756) (w 0x92413384d5061a 0x10f4010843b05da 0x10bc12d82050416 0x10d40bc825904a6))) (q (q (w 0xaec0eb40b38166 0xf1416c830904de 0x8ec1b784b5028a 0x65c077835882a7) (w 0x10e413882bd00da 0x3be217842b03ae 0x4920aac1a7071d 0xf1425d84b50756)) (q (w 0x576192816a824b 0x60e16781af0375 0x60a0c5c09b07fd 0xaec0fa80eb00d2) (w 0x9e414c817f03ae 0xc32034c42b086e 0xbb4127815b024a 0x109403181b481d7))))) (q (q (q (q (w 0xfd4092c42707fe 0x8dc03480eb0307 0x8421d8313087a 0xc8c24640698396) (w 0x3ac1868437079a 0x68e176824f02b6 0xffc03180290101 0xaec15941b3884e)) (q (w 0xb64184819304de 0x12d41d583c70472 0xfd20ddc3410686 0x68e0ef81a30366) (w 0x2cc13681cb00d2 0x8421d8313087a 0x122403a816a80d3 0x135412780e50376))) (q (q (w 0x1a4043818b07ea 0x7a4189843d05da 0x54a034c0210876 0x88403f81e300b6) (w 0x8dc12783ff02ca 0xc4c21e82ed0306 0x88a03ac0210876 0x54e1ff81650382)) (q (w 0x10b4059826d00ea 0x6ec0b5407580d2 0x122409e81e3049e 0xf9c11083f509aa) (w 0xffc0b2809b013a 0x1d4043843d05da 0x10ec034842d0626 0x3ac1fa40698042)))) (q (q (q (w 0x10ec0778125086e 0xc4c21e82370042 0x8421d81a30396 0x10b40e58313087a) (w 0x20c00f81e080eb 0x1d41ff816502a6 0x7ec10f80b304da 0x1d603483130042)) (q (w 0x5ac12784b30621 0x4f41fa84d50912 0xffc1f3809b013a 0xaf403a8087087a) (w 0x10e4189843d05da 0x1a6010843b00d2 0x109409980050105 0xb74022810d07fe))) (q (q (w 0xedc25d83ab042e 0x10f409e82ed0606 0x7a41f382270626 0x5e40348231085a) (w 0x9a4010843b086a 0x2940da406980d2 0xc8203ac3ff084a 0x5ac2168345045a)) (q (w 0xbb412184d503de 0x10f4052813d0136 0x21c18983ff0912 0x10ec03a80e507ce) (w 0x2cc21a81790042 0x20a010c069085e 0x12404140698096 0xb0415f831e80eb)))))))) (q (q (q (q (q (q (q (w 0x2ce0038224814b 0xb92072c435015d 0xddc12840eb85f2 0x12ec10b40ef8372) (w 0xa540c68290824b 0x5960c4822282a7 0x3920bcc17f0429 0x744131418382be)) (q (w 0x4c408e81148313 0x45602480c10266 0x820b2c04f02c9 0xe2010c17302ea) (w 0x12dc11e403983ce 0x7a40bc418d84c2 0x6ce089814e8347 0x47a0c1c1210305))) (q (q (w 0x78c112411f8226 0x6e60148084836b 0x85a0ddc20303f1 0x7a410a41c183d2) (w 0xa8409f83048387 0x76414f82d4827f 0x75e115842c839f 0x76608080fd0849)) (q (w 0xa5c14c8293089d 0x9941bf832305aa 0x110a0efc449097e 0xadc22841e183a2) (w 0xfa20f3c2bb057a 0x5741af41ef8122 0x7c6013842482bb 0x111c0f9c065087d)))) (q (q (q (w 0x7ee031843e83eb 0x1094102c00901f9 0x129c22742078202 0x65c0e484428417) (w 0x7740d2420f8326 0x82a0d2c1c70392 0xd7416a806d052e 0xc4c22a406d8646)) (q (w 0x93412781dd8892 0x74415e81dc8417 0xdc41cb806d0556 0x694221820b047a) (w 0xfdc2238451041e 0x18c03280d301b6 0x1114212843f01fe 0x7c402580090016))) (q (q (w 0x81a036c3db00b6 0x992036c06d03e2 0x80c0c741dd845e 0x63e27b81850446) (w 0x4040d284e30849 0x69400681d8834b 0x7c40ec41a583e2 0x1144107823c83b3)) (q (w 0x3ec1bd80db096a 0x340e8842503ba 0x16c03381a50886 0x82c08083e9010e) (w 0x111c0ec809907ee 0x20c254844903e6 0x3ee1ed81f100da 0x74411d84b703b9))))) (q (q (q (q (w 0x63c110844303c6 0x1134113822b088a 0x12a422483e900b6 0x2641fb820b010e) (w 0xf6c0f8806d0106 0x6a40d582d2831f 0x73c09f80a10236 0x55c0ac830303fe)) (q (w 0x1074220813d02d6 0xd2c287823d0896 0xdf419284b50646 0x9841c2837b06fe) (w 0xfa402d820b031e 0x112407d809907ee 0x20c04383db0952 0x1b60fa81f100da))) (q (q (w 0x27a07dc1fb07ed 0x974036802f03f6 0x4fe12680fa8237 0x4e402080170141) (w 0xcc02c8055026e 0x64418a8011065a 0x110c0e9819902da 0x7ac0f281930392)) (q (w 0x7cc223850f047a 0xdec1068211096a 0x10742208261070a 0x81c022805b0896) (w 0x1114115800b00da 0x46c04183e90096 0x460fa813f03e2 0xce14f82a10149)))) (q (q (q (w 0x5400b803b066d 0x1c411d81190276 0x87425a816b00e6 0xee1e883c5064a) (w 0x9bc11e8155050d 0xad40c980b1089e 0x36c0f380ff0996 0xaf4229803308a2)) (q (w 0xbbc17682f10576 0x109401d830d061e 0x1ac105815b00ce 0x7c4225841d0882) (w 0x414189845500b6 0x111c008844900da 0x1b40f780fb03e6 0x72c0e381e08023))) (q (q (w 0x7c400880850016 0x21c12e81d903be 0x12c00580090102 0xee0f88011010a) (w 0xb4c17782f10065 0xd2c1918303060a 0x5ac0ea8345068e 0x8b409e81050886)) (q (w 0xf6c0e383f702b6 0x274135809b08aa 0xfa401d84490626 0x1104025800b088a) (w 0x21c042844b083a 0x460f880110102 0x1002019c24d0a1d 0x7a41b1403b8022)))))) (q (q (q (q (q (w 0xc5c07f40418386 0x12ec1d7405581fa 0x1b610b829700b3 0x20613084b70471) (w 0xa22052c44d015d 0x4f414c83050936 0x4661db84e081f7 0x4c208dc1bb0445)) (q (w 0x80c111413b817a 0x136209fc18509ee 0xd400941558052 0x1400382948027) (w 0x55e1138222806b 0x6e20acc0490261 0x52c0994127824e 0xcda0c2c0ff02db))) (q (q (w 0x1c200ac015002e 0xb5200bc05d007a 0x674276405d83aa 0x6760138082831f) (w 0x3e20d2c4b10761 0x104405741a9800a 0x137c16d83008357 0x434089841709ae)) (q (w 0xb940d080dc838f 0x72e090814c81bb 0x73e06680c901f1 0x35e07f80d700a9) (w 0x72a0ecc2c70569 0x32407b41cb823a 0x8bc01940f7819a 0x77621783f507ce)))) (q (q (q (w 0xdaa0efc31308d1 0x47409941db83b6 0x78621381470176 0x324213802701f9) (w 0x24c0ed41e5819a 0x1340f281e08127 0x3408d41db887e 0x2ec0c241e189de)) (q (w 0x79e013808483cb 0x2ec09941eb8096 0x52c03c814303df 0x1a203cc1db03d6) (w 0x502034c079004e 0x1a401380f70396 0x2ec07f407983b6 0x1a403c802701ef))) (q (q (w 0x1e603d815080d3 0x76c06481cb028d 0x51c051816280f7 0x1094099811d0316) (w 0x50e0d282dc8283 0x10c417681d304ca 0xf6421e843b0856 0xa40038223044e)) (q (w 0x78c0a0809f02c2 0x1fc043810d09fe 0x4cc0a48085003e 0x1a421281db009a) (w 0x76c0a480850166 0x1a4212804d0266 0x1c08d80b28283 0x1ec0a080788167))))) (q (q (q (q (w 0x194059407983b6 0x1ec27f807900fe 0x76c0348425009a 0x19401081f880f3) (w 0x86212804d09fe 0x12ac01082690441 0x1340ed80790106 0x8603d8069084a)) (q (w 0x734194801d0379 0x8f40cc80390002 0x9841bd84cd096a 0x10c4019824d03da) (w 0x10bc21d842b07ea 0x5ec21984290836 0x88411284f7044e 0x9c415c8438803b))) (q (q (w 0x8ec1b7814505be 0x10ec1fa8431049a 0x59413c8437085e 0x5d4101813f092e) (w 0x78c0fc817302ee 0x18c04f802f003a 0x12ac043805b00ca 0x4340ed84ff0106)) (q (w 0x1094026807b0266 0x54200ec02100d2 0x50400e80b300ca 0x1340ed807b09fe) (w 0x4ca00ec069084a 0x1c255814b09de 0x50a010c04d044a 0x10ec21e826105da)))) (q (q (q (w 0x1dc12482570926 0x26c11a81710032 0x6606f8227010e 0x6404f818f0465) (w 0x51c05180a701be 0x7e4086811d0086 0x80c27f81330282 0x7c0038223000a)) (q (w 0x78c026807f010a 0x1a4212801d0042 0x774249401983b6 0x51c05480df04d2) (w 0x141118083010e 0x52c09980c9001a 0x6402d806500c6 0x13400e802103c6))) (q (q (w 0x6603481db084a 0x1f200ec4950381 0xc102402185d6 0x45c0d6816e805f) (w 0xc2416780e3018a 0x104a01cc2d10616 0x3840e74043850e 0x2541f240698146)) (q (w 0x1e60cf81c480ef 0x3f203dc22d07d5 0x7ba03ec0cf0196 0x7a4019404f809e) (w 0x27e00181308067 0x28e14881530335 0x5fc14c80590431 0x31605d815880b3))))))) (q (q (q (q (q (q (w 0x12a2065c24d0319 0x134420940238046 0x4aa06fc17b02fe 0x4ba071c0bb0092) (w 0x44c06e41178032 0x46e13e80ae81bb 0x52095c10f015d 0x1cc038803d007e)) (q (w 0x2dc095812e802b 0x1c14940098012 0xfe01580fe807b 0xc0416c81fd0071) (w 0x5141ce83c505fe 0xaa41ca83910696 0xff420284d70532 0x105c20a82bd081e))) (q (q (w 0x100401784fe8073 0x4ca039c40307fe 0x354208812b005e 0x5061ff84030802) (w 0x6c20a1c4bb0231 0x68c10a840b03c6 0xffc06d840101be 0x4620a8c4070806)) (q (w 0x1c0da82df0756 0x2ec02780fd021a 0x100409a83ff005e 0x54e09a84e08233) (w 0x10a0b1c1c9080d 0xedc05880bd091e 0xa5c06883050282 0x10e09a83ff0802)))) (q (q (q (w 0x6ac13b812305c9 0x44c03980b5017a 0xffc06a80db0802 0x2ec1ff40738806) (w 0x1c0ab41658802 0x104c26b8119005e 0x59410f80fd006a 0xb5c1ff840301b6)) (q (w 0x4cc0a58150800f 0x3440158143005e 0xd42098141045a 0xf9409a840101fa) (w 0x100c06d82d7043e 0xae003840907fe 0x5ec06f819302c5 0x123c1c8828b055a))) (q (q (w 0x8b40218153076e 0x2f407a841309ae 0x34c200802b0162 0xffc20180db082a) (w 0x1c20482d707ca 0x3b40d484e6800f 0x100c09081ab01aa 0x2a40a3402b87fe)) (q (w 0x105c26f80388087 0xc1c209827701ba 0xffc20180db01a6 0xedc0f181248073) (w 0xa5c10f830505ce 0x10242688295045a 0x4cc022804f0016 0x53406d8039017a))))) (q (q (q (q (w 0xffc1f281350806 0x10c09581ab0246 0xae20184110056 0x1e0398007082d) (w 0xffc0a6813301e6 0x57c0d540398806 0x43c0a340438242 0x80407740738806)) (q (w 0x85c13081ad00de 0xdac0b580570382 0xc9410884bb0962 0x5f41e083b7077e) (w 0x104c26b852102a6 0x101420b821f052a 0x2541168135081e 0xf9420c8313081a))) (q (q (w 0x78c03684d080af 0x15c07582e704ee 0x102407e822d0202 0x48c02780030016) (w 0x36c02281290356 0x1cc0a6803901aa 0xffc01584190086 0xae1f281350806)) (q (w 0x334064800701f1 0x1e200802b07fe 0xffa015c005013d 0x1004003802b01ee) (w 0x4b403e812a8073 0x1c20880bb0056 0x100c1ff80d50802 0xc4c20640438072)))) (q (q (q (w 0xa6409e81c70126 0x3f4095810907ae 0x104c05d802b025a 0x10441f28043095e) (w 0x87c06a8401000e 0xe420183ff01b6 0x10040038403023e 0x4c405c812a800f)) (q (w 0x841864039825e 0x13409d40218476 0x13e23e80ae8087 0x13e202bc0d903b1) (w 0xbc09d406d8152 0x2f405180cf01a2 0x1f4051402f895e 0x2ec07e406f8522))) (q (q (w 0x1f602484fe80e7 0x124289800509fd 0x111402481ee8127 0x144a04fc42d000e) (w 0x1c0a580a3804e 0x116c222809f085a 0x33e0e780c48153 0x33c095806d0189)) (q (w 0x1c216809f0152 0x27e22d846f088a 0x7da054c10500b9 0x82067c2e90342) (w 0x3c2010c3c706da 0x4e405040d381a2 0x4198806081b3 0x1860bf828a8003)))))) (q (q (q (q (q (w 0x3760bf82710759 0xfc206fc0e7015d 0x3040ac40e78456 0xc6024803081d7) (w 0x52076c04d022d 0x1940f040158112 0xac0414089809a 0x1ec22d40ef809a)) (q (w 0x117412783f880f7 0x3ce00c80c481e3 0x33a077c01901dd 0x2541ea40f58226) (w 0x7e427b4097812e 0x2441ef40f7827e 0x1fa048c09707da 0xc059409780ce))) (q (q (w 0x2ce09b80d88007 0x6f206cc05f0479 0x3e60e88265099e 0x96042802500fd) (w 0x4c2080c0bd0529 0x12e025811f0112 0x82084c10505a5 0x7441324021849e)) (q (w 0x5ac09c8014821f 0xdaa08bc24f02b6 0x75c218411983a2 0x7540de412387ce) (w 0x32426d80ae824b 0x18c01983f48253 0x53a096c42700b6 0x4b42174127824e)))) (q (q (q (w 0x10b404a812700ca 0x109c00c83e70246 0x48c096412784ba 0x23c025812d885a) (w 0x194031842f07ea 0x144a09cc25d084e 0x49c09c813f8052 0x92093c42b0876)) (q (w 0x109c0b0825d0092 0x10bc076812c804b 0x23c01280650292 0x974093816107ea) (w 0x5a421d842b084e 0x23e09f842a804b 0x9dc0c181670945 0x4bc060800d016e))) (q (q (w 0x33c024802909fe 0x44c076808f00ca 0x962158427004a 0x10c409181930195) (w 0x3b400684e90392 0x20c043811309fe 0x4d427d83e6801b 0x23e21e8425025e)) (q (w 0xad415d84d5061d 0x52c16f82710872 0x5141e2808f021a 0x8ec1b784b50696) (w 0x93c07b842d03d2 0x9e421b843b087a 0xa403183f5001a 0x16c032842f0092))))) (q (q (q (q (w 0x360038427084a 0x7240c080d10025 0x3ac0608293001e 0x340418155030e) (w 0x1c21280490052 0x6e40248424801b 0x10942158025001a 0x5b401f400d800e)) (q (w 0x152007c4c90176 0x124016800f0176 0x1172009c2a5001f 0xb400780790942) (w 0x13242508066801f 0x8dc035802d0092 0x540818116804b 0x8f41ba8325043a))) (q (q (w 0x124264805b07e6 0x9423f842308da 0x13c40c9815b011a 0xf72012c013001e) (w 0x4c01283e30942 0x1242794013805a 0x3340714025805a 0x15406a814b0216)) (q (w 0x132405d803f01fa 0x4a014c02d0092 0x34003803b004a 0x124279800e8027) (w 0xb401d8013049e 0x1a007c00d000e 0x9601d80138092 0xfe4014c4a10051)))) (q (q (q (w 0x3c01280830136 0x3401d8007005a 0x77c0168028801f 0x34003803b001e) (w 0x33408e80ae801f 0x2ec07e80d70266 0x1394231802d018a 0xec01284c90106)) (q (w 0x3c0068007005a 0x3840cf8066801f 0x132405d80ff02da 0x41c01b84f1005a) (w 0x12401680830132 0x1c016800f00e6 0x1162007c03b001a 0x3c006803b03ca))) (q (q (w 0x1c0138007010a 0x1c01d8049001a 0x4a408d84c4801f 0x324089850101d2) (w 0x4bc09981b30242 0x19405140258226 0xb602c800e8053 0xfaa01bc08b022d)) (q (w 0x31c029403f827a 0x15609e836a80a7 0x1661fc815b08d1 0x9e416f810d0979) (w 0x5e2033c2d704de 0x1a039c10f0982 0x75408440798032 0x23618984868107))))))))) (q (q (q (q (q (q (w 0x56c01b81030029 0x8740468015849e 0x65c11f8375064a 0x11d4242848300b6) (w 0xa427f84a1010a 0x26c1fd80bb004e 0x11ec011819d07c2 0x11c4007842108d6)) (q (w 0x119421b83f101e6 0x4aa011c44f000e 0x9fc098813301a2 0x89201bc13100da) (w 0x2fc037408d8376 0x6140424035806a 0x124037c0270176 0x2660738478811f))) (q (q (w 0x404005806f0229 0x1a408881468147 0x4c09d84bd09fe 0x6fa057c0bd043e) (w 0x9d423380b7804e 0xec00380bd015e 0x109c03e8006815f 0xec057843b0182)) (q (w 0x44c07680f480fb 0x10a057c4270876 0x47406f404380f2 0x1f401780ae818f) (w 0xbe00382370076 0xa54148800b006d 0x1c16b80a3084e 0x4c2005c0c1005e)))) (q (q (q (w 0x23411140378182 0x1e402681310a12 0xeac1db84fa80fb 0x4cc08682df011b) (w 0xdc09a83e70182 0x1f421681e904de 0x8dc00382d70016 0xde0038049005e)) (q (w 0xfac0f4808d00cd 0x1c0248135013e 0x2f40218159016e 0x1c005821f006e) (w 0x1c008802f05ae 0x11c0cc80008017 0x7a400e80810a1e 0x21c04d84310246))) (q (q (w 0x3c012807f0876 0xf9c20d842900d6 0x6216842700c6 0x109c2188063036d) (w 0xbe0138074803b 0x3140998053018d 0x2ec23180ff01fa 0xde0038049004e)) (q (w 0x10fa021c513000d 0x18c0f34037806e 0x1c0248007006e 0x1bc00340378076) (w 0x1c0088013008f 0x14e01f816a8023 0x4dc050805f0321 0x5ac14e82c1002a))))) (q (q (q (q (w 0x41402e8083002e 0x117c04e83dd07d6 0x87419184b10312 0xf441e683cf064a) (w 0x118420f8007001e 0x28200ac08708ae 0xa6c14e835505e6 0xc94059816a80bf)) (q (w 0x65402f80a90752 0x17e082800f0322 0x5c02f819901b1 0x5e0078209034e) (w 0x41400b834900a5 0x1c04e83dd07d6 0x21c22b8461083e 0xc3418782c1057e))) (q (q (w 0x1541f54015802a 0x3c00a845f03a2 0x3c41fc800b08ca 0xdc1838059046e) (w 0x25a00ac011010e 0x1ec01f802d008a 0x3bc04f8037046e 0x2c232843f002a)) (q (w 0x86a008c0070022 0x87425c807100a2 0x10411d837506de 0xac042401583d2) (w 0x109200bc425000e 0x49201bc0110026 0x7c1ec848902ba 0x4d403c842d02fe)))) (q (q (q (w 0xdc04280170036 0x2c21b8007001e 0xf9c045830709aa 0x10ea00bc01107ea) (w 0x7e21384250126 0x2c4216838d00c1 0x13fc13780ed0042 0x8dc21d80af0a62)) (q (w 0xfd40058437001e 0x5c024805b09aa 0x10941838007084e 0x5fc00a40218022) (w 0x1e40254015801e 0x16c0108015085a 0x93c1f3808b002e 0xc1c00383f509aa))) (q (q (w 0x109c0058437084a 0xc255400b8022 0x7c16b8425085a 0x1c125801c8007) (w 0x560058011084a 0x84c00a80370001 0x109c00580630006 0x1c11b8011084a)) (q (w 0xe0d7805c8003 0x2e09e822d0059 0x1c21d808f08a5 0x4740a3401188ce) (w 0xe0018124802b 0xfb403b80310075 0x4200bc0870122 0xb5c10f401d84ea)))))) (q (q (q (q (q (w 0x860898010803f 0x42018c2d704f1 0xb5c08a403789fe 0x12e08f80108083) (w 0x222028c5030021 0x94008405385ae 0x10f4000842e8023 0x5e04a8016804b)) (q (w 0x15625e814b09a5 0x16601380bf01fd 0x2140e18065085d 0xdec00d80450976) (w 0x74408780f90a16 0x5ec0b4800d012a 0x2e40688293045a 0x361f38425085a))) (q (q (w 0x3409580490185 0xe2006c425086a 0x109421a800d0092 0x16606d8058801b) (w 0x7e02c801f0069 0x34401e400d801a 0x21426d80e50172 0x109421a80490072)) (q (w 0x3400f802500ca 0x5c1158072801b 0x12bc027800f07de 0x1440f4847704fe) (w 0x3cc261827d0506 0x29c05680ab08c6 0x5e231802908e6 0x294072802908c5)))) (q (q (q (w 0x1c05580ad014e 0x41898480803f 0x1c00b801f08e6 0x2b405380a501ca) (w 0x1a000c0090156 0x26213843f005e 0xf7200ac0150265 0x2a200bc45f013a)) (q (w 0xfc14c83050922 0x2ec213401f801e 0x540984029887e 0x10fc00380290092) (w 0x2d40348158802b 0x542138007087e 0x34c020801c8053 0x2d4003802902b2))) (q (q (w 0x7621f8427002a 0xfc04f807b0059 0x1c0988045009a 0x109c21f8015016a) (w 0x7c00b401588ca 0xfac003800f0232 0x1e403d8009010e 0x742328015026a)) (q (w 0x5607580068013 0x12c02980050955 0x24003804d0262 0x242638006800b) (w 0x37402b8438802f 0x5c012842f03d2 0x4bc0158001021a 0x1c00780b10092))))) (q (q (q (q (w 0x10dc002842d0012 0xf9a000c0150062 0x409880450016 0x5421b8005085a) (w 0x402580088003 0x406280068003 0x4c02380088003 0x2c411680fa800b)) (q (w 0xf9c007817f006e 0xcc0b4400b8012 0x561f380138116 0x1c00c83130245) (w 0x2c00a80178002 0x124012842f07ea 0x18c032805b000a 0x4a005c0070012))) (q (q (w 0x9421783f5002e 0x18c032805b07ce 0x11e2009c0070012 0x8c0cb808b0196) (w 0x120c1f8847507f6 0x12401384a100aa 0x18c032805b001e 0x26200ac0070012)) (q (w 0x9c00a80550046 0x2400380130092 0x30421b40138016 0x84024803703de) (w 0x1c004800b0026 0x40038019013e 0x400c809e8017 0xa640014013800e)))) (q (q (w 0x10a001c00f020a 0x2741ec40158016 0x3c07c80030862 0x1c03f8087000e) (w 0x4c21b817f0016 0xf9c009822d001e 0x1c00a80490036 0x1b40064003800a)) (w 0x12400880010032 0xc0058009000e 0x76 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u34 Z2126 34),(R (R Z3964 u15 15) u27 27),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u82 Z2586 82) 98),Z4152,(R (R Z774 u95 95) u111 111)⟩,⟨Z1182,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1182,Z1182⟩,⟨(R u67 Z1779 67),Z3762,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z2219 u111 111) u123 123),Z4005,(R u67 Z333 67)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u60 (R u56 Z2665 56) 60),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1325 82),Z3333,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3828,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z2323 u111 111) u125 125),(R Z4036 u27 27),(R Z484 u2 2)⟩,⟨(R u67 Z963 67),(R u56 Z2768 56),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3614,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z1991,Z3864,Z1991,Z1991⟩⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R (R Z2458 u47 47) u64 64),(R Z4057 u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2958,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1536,Z3716,Z1536,Z1536⟩,⟨(R Z2060 u120 120),Z3912,(R Z2060 u120 120),(R Z2060 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z2152 98),(R Z3970 u15 15),(R u67 (R u65 Z128 65) 67)⟩,⟨Z788,(R (R Z2619 u55 55) u59 59),Z788,Z788⟩,⟨Z1214,(R (R Z3198 u61 61) u64 64),Z1214,Z1214⟩,⟨(R u67 Z1792 67),Z3773,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨(R u67 Z344 67),(R u60 Z2229 60),(R Z4020 u23 23),(R u67 Z344 67)⟩,⟨(R u82 Z910 82),(R (R Z2722 u55 55) u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1375,Z3385,Z1375,Z1375⟩,⟨(R u34 Z1906 34),Z3832,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u67 Z555 67),Z2329,(R Z4041 u27 27),(R u67 Z555 67)⟩,⟨(R u82 Z998 82),Z2789,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1479,Z3618,Z1479,Z1479⟩,⟨(R (R Z2010 u111 111) u119 119),Z3875,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u128 Z2480 128),(R Z4064 u29 29),(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1107 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z3722,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2076,(R (R Z3923 u27 27) u76 76),Z2076,Z2076⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z2163 98),(R Z3974 u15 15),Z159⟩,⟨(R u32 Z794 32),(R (R Z2642 u119 119) u123 123),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1265,(R Z3203 u64 64),Z1265,Z1265⟩,⟨(R u98 Z1838 98),Z3801,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z361,Z2250,(R Z4025 u23 23),Z361⟩,⟨Z917,Z2745,Z917,Z917⟩,⟨(R (R Z1392 u95 95) u123 123),Z3445,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1936 98),Z3840,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z569,Z2354,(R Z4045 u27 27),Z569⟩,⟨(R u82 Z1011 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3635,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u56 Z2019 56),Z3879,(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩,⟨⟨Z694,Z2499,Z4118,Z694⟩,⟨(R u82 Z1121 82),(R u60 Z2978 60),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1735 98),Z3738,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2093,(R Z3934 u76 76),Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z2195 u47 47) u59 59),(R Z3980 u15 15),(R (R Z296 u66 66) u69 69)⟩,⟨Z805,(R u60 (R u56 Z2652 56) 60),Z805,Z805⟩,⟨(R u18 Z1302 18),Z3321,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1867,Z3808,Z1867,Z1867⟩⟩,⟨⟨Z403,(R (R Z2297 u47 47) u61 61),(R Z4029 u23 23),Z403⟩,⟨Z952,(R (R Z2752 u119 119) u125 125),Z952,Z952⟩,⟨(R u32 Z1411 32),Z3495,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z1950 98),Z3860,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z590,Z2367,(R Z4053 u29 29),Z590⟩,⟨Z1058,(R (R Z2933 u59 59) u61 61),Z1058,Z1058⟩,⟨(R u32 Z1514 32),Z3682,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u56 Z2028 56),(R Z3900 u23 23),(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨Z751,(R (R Z2538 u81 81) u97 97),Z4135,Z751⟩,⟨(R (R Z1177 u95 95) u119 119),Z2998,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3756,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z3945 u29 29),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z2145 98),(R (R Z3965 u15 15) u29 29),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u82 Z2587 82) 98),Z4153,(R (R Z775 u95 95) u111 111)⟩,⟨(R u32 Z1199 32),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1789,Z3763,Z1789,Z1789⟩⟩,⟨⟨Z334,(R (R Z2221 u111 111) u123 123),Z4007,Z334⟩,⟨(R u82 Z906 82),(R (R Z2699 u120 120) u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3335,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3829,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z2325 u111 111) u125 125),(R Z4038 u27 27),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z970,Z2778,Z970,Z970⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z3615,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3866,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z647,(R (R Z2459 u47 47) u64 64),(R Z4058 u29 29),Z647⟩,⟨(R u18 Z1087 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1552 u96 96),Z3718,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2064,Z3913,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z2154 98),(R Z3971 u15 15),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z789 32),(R (R Z2620 u55 55) u59 59),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z3199 u61 61) u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u34 Z1810 34),Z3784,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u67 Z345 67),Z2230,(R Z4022 u23 23),(R u67 Z345 67)⟩,⟨(R u82 Z912 82),(R (R Z2724 u55 55) u61 61),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1388 u95 95),Z3399,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u34 Z1911 34),Z3833,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u67 Z556 67),Z2332,(R Z4042 u27 27),(R u67 Z556 67)⟩,⟨(R u82 Z1000 82),(R Z2800 u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1490,Z3619,Z1490,Z1490⟩,⟨Z2011,Z3876,Z2011,Z2011⟩⟩,⟨⟨Z671,(R u128 Z2481 128),Z4091,Z671⟩,⟨(R u82 Z1109 82),Z2965,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3733,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2077,(R (R Z3924 u29 29) u76 76),Z2077,Z2077⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z2170,(R Z3975 u15 15),(R (R Z193 u66 66) u76 76)⟩,⟨Z795,(R (R Z2645 u119 119) u123 123),Z795,Z795⟩,⟨Z1274,(R u128 (R u127 Z3293 127) 128),Z1274,Z1274⟩,⟨Z1852,Z3803,Z1852,Z1852⟩⟩,⟨⟨Z379,Z2254,(R Z4026 u23 23),Z379⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R (R Z2747 u119 119) u125 125),(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3456,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z3848,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z571,Z2356,(R Z4047 u27 27),Z571⟩,⟨Z1023,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),Z3639,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2020,Z3881,Z2020,Z2020⟩⟩,⟨⟨Z695,Z2513,Z4126,Z695⟩,⟨Z1156,Z2984,Z1156,Z1156⟩,⟨(R u98 Z1736 98),Z3739,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2096,(R Z3935 u76 76),Z2096,Z2096⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2196 u47 47) u59 59),(R Z3981 u23 23),Z300⟩,⟨Z807,(R u56 Z2653 56),Z807,Z807⟩,⟨(R u18 Z1303 18),Z3325,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1881,Z3810,Z1881,Z1881⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2299 u47 47) u61 61),(R Z4031 u23 23),(R u1 Z415 1)⟩,⟨(R u67 Z960 67),Z2753,(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3496,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3861,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨Z618,Z2368,(R Z4054 u29 29),Z618⟩,⟨Z1064,(R (R Z2934 u59 59) u61 61),Z1064,Z1064⟩,⟨(R u32 Z1516 32),Z3683,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u56 Z2031 56),(R Z3901 u27 27),(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z752,(R (R Z2539 u81 81) u97 97),Z4141,Z752⟩,⟨(R (R Z1179 u95 95) u119 119),Z3001,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1746,Z3758,Z1746,Z1746⟩,⟨Z2117,Z3955,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z2148 98),(R Z3967 u15 15),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2615 u55 55) u59 59),Z4155,(R (R Z776 u95 95) u111 111)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u67 Z1790 67),Z3764,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z335,(R (R Z2222 u111 111) u123 123),(R (R Z4017 u23 23) u27 27),Z335⟩,⟨(R u82 Z907 82),Z2700,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z3339,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3830,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z512,(R (R Z2326 u111 111) u125 125),(R Z4039 u27 27),Z512⟩,⟨(R u18 Z981 18),Z2787,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z3616,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3873,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z660,(R (R Z2460 u47 47) u64 64),(R Z4059 u29 29),Z660⟩,⟨(R u18 Z1089 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3719,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2065,(R (R Z3919 u15 15) u76 76),Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z2157 98),(R Z3972 u15 15),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z791 32),Z2636,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1235,(R (R Z3200 u61 61) u64 64),Z1235,Z1235⟩,⟨(R u98 Z1828 98),Z3786,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z346,(R u60 Z2233 60),(R Z4023 u23 23),Z346⟩,⟨(R u82 Z914 82),(R (R Z2726 u55 55) u61 61),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3412,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1916 34),Z3835,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z557,Z2333,(R Z4043 u27 27),Z557⟩,⟨(R u82 Z1007 82),(R Z2805 u120 120),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3620,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2016,Z3877,Z2016,Z2016⟩⟩,⟨⟨Z674,(R Z2483 u111 111),Z4093,Z674⟩,⟨(R u82 Z1113 82),(R u60 Z2966 60),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3735,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2083,(R Z3931 u76 76),Z2083,Z2083⟩⟩⟩,⟨⟨⟨Z249,(R (R Z2191 u47 47) u59 59),(R Z3976 u15 15),Z249⟩,⟨(R u32 Z796 32),(R (R Z2646 u119 119) u123 123),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3317,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1854,Z3805,Z1854,Z1854⟩⟩,⟨⟨Z397,(R (R Z2275 u76 76) u124 124),(R Z4027 u23 23),Z397⟩,⟨Z948,(R (R Z2748 u119 119) u125 125),Z948,Z948⟩,⟨Z1394,Z3458,Z1394,Z1394⟩,⟨(R u98 Z1943 98),Z3854,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z587,Z2357,(R Z4049 u27 27),Z587⟩,⟨Z1051,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1051,Z1051⟩,⟨Z1500,Z3641,Z1500,Z1500⟩,⟨(R u56 Z2021 56),(R Z3895 u76 76),(R u56 Z2021 56),(R u56 Z2021 56)⟩⟩,⟨⟨Z720,Z2525,Z4127,Z720⟩,⟨Z1167,Z2990,Z1167,Z1167⟩,⟨(R u98 Z1739 98),Z3741,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2102,(R Z3943 u23 23),Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u15 15) u23 23),Z2200,(R Z3983 u27 27),(R (R (R Z321 u3 3) u15 15) u23 23)⟩,⟨Z812,(R u56 Z2654 56),Z812,Z812⟩,⟨(R u82 Z1316 82),Z3327,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1886,Z3826,Z1886,Z1886⟩⟩,⟨⟨Z460,(R (R Z2300 u47 47) u61 61),(R Z4033 u23 23),Z460⟩,⟨Z961,(R u56 Z2755 56),Z961,Z961⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3505,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3862,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z625,Z2435,(R Z4055 u29 29),Z625⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2935 u59 59) u61 61),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1534,Z3684,Z1534,Z1534⟩,⟨Z2041,(R Z3902 u29 29),Z2041,Z2041⟩⟩,⟨⟨Z755,(R u98 (R u82 Z2577 82) 98),Z4142,Z755⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3017 u124 124),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1754,Z3760,Z1754,Z1754⟩,⟨(R u34 Z2119 34),(R Z3961 u15 15),(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z2151 98),(R Z3969 u15 15),(R u67 (R u65 Z127 65) 67)⟩,⟨Z777,(R (R Z2616 u55 55) u59 59),Z4157,Z777⟩,⟨Z1211,Z3177,Z1211,Z1211⟩,⟨(R u67 Z1791 67),Z3765,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨(R u67 Z343 67),Z2223,(R (R Z4018 u23 23) u29 29),(R u67 Z343 67)⟩,⟨(R u82 Z909 82),(R (R Z2721 u55 55) u61 61),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1370,Z3341,Z1370,Z1370⟩,⟨Z1905,Z3831,Z1905,Z1905⟩⟩,⟨⟨Z516,(R (R Z2328 u111 111) u125 125),(R Z4040 u27 27),Z516⟩,⟨(R u82 Z997 82),Z2788,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z3617,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3874,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u128 Z2477 128),(R Z4062 u29 29),(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1103 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z3721,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2070,(R (R Z3922 u23 23) u76 76),Z2070,Z2070⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 Z2160 98),(R Z3973 u15 15),(R u67 Z139 67)⟩,⟨(R u32 Z793 32),(R (R Z2641 u119 119) u123 123),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1262,(R (R Z3201 u61 61) u64 64),Z1262,Z1262⟩,⟨(R u98 Z1836 98),Z3791,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z353,(R u60 Z2242 60),(R Z4024 u23 23),Z353⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2732,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3439,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1932 98),Z3837,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u67 Z558 67),Z2339,(R Z4044 u27 27),(R u67 Z558 67)⟩,⟨(R u82 Z1009 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3632,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u56 Z2017 56),Z3878,(R u56 Z2017 56),(R u56 Z2017 56)⟩⟩,⟨⟨Z690,Z2488,Z4117,Z690⟩,⟨(R u82 Z1120 82),(R u60 Z2977 60),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3737,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2091,(R Z3933 u76 76),Z2091,Z2091⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2193 u47 47) u59 59),(R Z3978 u15 15),Z261⟩,⟨(R u32 Z797 32),Z2647,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u18 Z1299 18),Z3318,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1866,Z3806,Z1866,Z1866⟩⟩,⟨⟨Z399,Z2276,(R Z4028 u23 23),Z399⟩,⟨(R u67 Z951 67),(R (R Z2750 u119 119) u125 125),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R u32 Z1406 32),Z3488,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u98 Z1948 98),Z3858,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z588,Z2365,(R Z4051 u29 29),Z588⟩,⟨Z1053,Z2912,Z1053,Z1053⟩,⟨(R u32 Z1512 32),Z3680,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u56 Z2025 56),(R Z3897 u15 15),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z722,(R (R Z2537 u81 81) u97 97),Z4134,Z722⟩,⟨(R Z1176 u95 95),Z2997,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 Z1742 98),Z3745,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z3944 u27 27),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R Z2217 u111 111) u123 123),(R Z3985 u29 29),(R u67 Z331 67)⟩,⟨(R (R Z829 u76 76) u96 96),(R u60 (R u56 Z2664 56) 60),(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,⟨(R u82 Z1323 82),Z3328,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1892,Z3827,Z1892,Z1892⟩⟩,⟨⟨Z471,(R (R Z2302 u47 47) u61 61),(R (R Z4034 u27 27) u29 29),Z471⟩,⟨(R u67 Z962 67),(R u56 Z2767 56),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u60 Z1414 60),Z3613,(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z1988,Z3863,Z1988,Z1988⟩⟩,⟨⟨Z627,(R (R Z2456 u47 47) u64 64),(R Z4056 u29 29),Z627⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2938 u59 59) u61 61),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1535,Z3688,Z1535,Z1535⟩,⟨Z2046,Z3909,Z2046,Z2046⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R u98 (R u82 Z2583 82) 98),Z4143,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1763,Z3761,Z1763,Z1763⟩,⟨(R u34 Z2125 34),(R (R Z3963 u15 15) u23 23),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
