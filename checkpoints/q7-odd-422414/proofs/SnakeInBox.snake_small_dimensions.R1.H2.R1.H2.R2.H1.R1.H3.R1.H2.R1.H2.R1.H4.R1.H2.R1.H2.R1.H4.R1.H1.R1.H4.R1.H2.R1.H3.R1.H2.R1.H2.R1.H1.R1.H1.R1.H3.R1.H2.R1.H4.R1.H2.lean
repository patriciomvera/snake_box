import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7583703057) (lf 120960977617098) (lf 3391859)) (node (lf 1204243) (lf 846779546229620890) (lf 136904835915977) (lf 119857237147676)) (node (lf 8043618172539877081226) (lf 15638143177) (lf 8121131093) (lf 131953610063926)) (node (lf 127005875298439) (lf 133605092925651) (lf 3506479) (lf 127005875298439))) (node (node (lf 13355835527) (lf 133602810945683) (lf 14832738461) (lf 3408255)) (node (lf 47830433718291) (lf 1499295) (lf 129758144512202) (lf 10604027934)) (node (lf 10805829783) (lf 1053962173398221003) (lf 16712106216) (lf 15435874371)) (node (lf 58827831877675) (lf 7852499029) (lf 3473729) (lf 58827831877675))) (node (node (lf 13624270987) (lf 3691405351) (lf 106994141370980030466244642) (lf 119856431841296)) (node (lf 118209782145159) (lf 14228750536) (lf 131957302051020) (lf 14630469667)) (node (lf 10805813393) (lf 12322848423038629232654) (lf 3326211) (lf 128657222615126)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3162451) (lf 7315234859))) (node (node (lf 43433863536651) (lf 991285) (lf 127558852821190) (lf 14362001432)) (node (lf 50031738740763) (lf 118211393151111) (lf 1666395641519816786) (lf 117659421818926)) (node (lf 98967590600866) (lf 1679505) (lf 3490079) (lf 131956831289446)) (node (lf 1360113478899417102) (lf 14564384969) (lf 3457383) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 1466419) (lf 120410617757850) (lf 3375481)) (node (lf 3422773267) (lf 4094124061) (lf 1117024664621465800) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 136905641320629) (lf 113262180548666)) (node (lf 335911) (lf 133604958691475) (lf 3277107) (lf 335911))) (node (node (lf 1138699) (lf 6863008549520194945170) (lf 6376087583) (lf 3539327)) (node (lf 47832447000599) (lf 499745) (lf 129207784521898) (lf 133051511095326)) (node (lf 18144022470681) (lf 6241755211) (lf 7852630077) (lf 16643981379)) (node (lf 58827831861259) (lf 16443416787) (lf 3227973) (lf 58827831861259))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 133056612294818) (lf 131951059927056)) (node (lf 963870386419851398) (lf 56630687948871) (lf 62129722695729) (lf 15704342563)) (node (lf 417827) (lf 13893198023) (lf 3514795) (lf 14630559834)) (node (lf 12684992683) (lf 119311441748119) (lf 3359067) (lf 12684992683))) (node (node (lf 43433863667727) (lf 8120508441) (lf 1908841) (lf 15704342552)) (node (lf 87421711769747) (lf 1035941177416278150) (lf 134706483716307) (lf 128654538260526)) (node (lf 30239724199943) (lf 1080977173958426768) (lf 3227941) (lf 136355146301546)) (node (lf 1450033) (lf 16711885001) (lf 3359083) (lf 1450033)))) (node (node (node (lf 1543577607) (lf 32439284424723) (lf 6241869853) (lf 3219847)) (node (lf 10403111059) (lf 4094124061) (lf 59930564976683) (lf 10940039198)) (node (lf 18144022421519) (lf 129206509478091) (lf 136355885252788) (lf 126456320278586)) (node (lf 860201) (lf 133605361344659) (lf 3522871) (lf 860201))) (node (node (lf 2885902347) (lf 434227) (lf 1810649) (lf 9663963152)) (node (lf 30238650327047) (lf 614467) (lf 7315742797) (lf 12214255651)) (node (lf 2214846489) (lf 15906480331) (lf 208914457788476) (lf 126457662455886)) (node (lf 129204361732267) (lf 14564368533) (lf 3211591) (lf 129204361732267))) (node (node (lf 17043571204107) (lf 12282290327) (lf 958565) (lf 10603446296)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 202317723664432) (lf 16241279011)) (node (lf 1466531) (lf 13893214353) (lf 3244303) (lf 133055537627226)) (node (lf 15906349229) (lf 118761685827734) (lf 3244381) (lf 15906349229))) (node (node (lf 113810124955787) (lf 1414163272303001626) (lf 66527500755017) (lf 86871887822876)) (node (lf 120407060603027) (lf 7047028807) (lf 134156727894194) (lf 102266795671606)) (node (lf 88858040197222780681601030) (lf 63228026200147) (lf 3309863) (lf 88858040197222780681601030)) (node (lf 62125695688745) (lf 51133398212635) (lf 3285391) (lf 62125695688745)))) (node (node (node (lf 2617434119) (lf 92487031301390908245950482) (lf 14832853149) (lf 3441021)) (node (lf 14161240211) (lf 1532087) (lf 1630362445917274154) (lf 10603749406)) (node (lf 10551960966121102950414) (lf 129207314800843) (lf 8121032793) (lf 136351925076026)) (node (lf 15637749897) (lf 1744981) (lf 3522875) (lf 15637749897))) (node (node (lf 11476770955) (lf 12685058227) (lf 1859683) (lf 102264245534736)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 1335363)) (node (lf 2214830097) (lf 15906611405) (lf 3195139) (lf 136353267253326)) (node (lf 129205167022219) (lf 1761367) (lf 3342667) (lf 129205167022219))) (node (node (lf 43432789811215) (lf 450585) (lf 1612345848116297766) (lf 12214255640)) (node (lf 32437673615379) (lf 127008023060679) (lf 64329148555347) (lf 100067235512366)) (node (lf 1482915) (lf 1974479) (lf 3359007) (lf 16107044965)) (node (lf 26941189349415) (lf 66526426882121) (lf 3309923) (lf 26941189349415))) (node (node (lf 6420178585566483398790) (lf 12550824107) (lf 108807751488355205353373736) (lf 102265050841116)) (node (lf 120407194820747) (lf 14564270279) (lf 8121131123) (lf 119858981978166)) (node (lf 127005875314855) (lf 63228026183699) (lf 3309867) (lf 127005875314855)) (node (lf 3288702993) (lf 12765570287955624935450) (lf 3457393) (lf 3288702993))))) (node (node (node (node (lf 1138823) (lf 91882494582086001678942224) (lf 990912328639266970) (lf 3424627)) (node (lf 1812127763) (lf 1548349) (lf 136904835915945) (lf 10469810204)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 8121131061) (lf 133053121708086)) (node (lf 6715398561535624495238) (lf 118211795902611) (lf 3522863) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 133603213631667) (lf 995415378645057692) (lf 3441023)) (node (lf 17044108140551) (lf 1433759) (lf 129758144512170) (lf 126454441230366)) (node (lf 87421577519247) (lf 981897982156300426) (lf 16712106200) (lf 15704342595)) (node (lf 32438747488267) (lf 7852433429) (lf 3522881) (lf 32438747488267))) (node (node (lf 11476885643) (lf 3691405335) (lf 133606435250403) (lf 9664503824)) (node (lf 819742003734659206) (lf 1630279) (lf 130307833036972) (lf 14631067738)) (node (lf 88521290514576) (lf 1504253957890457614) (lf 3350935) (lf 131955757547606)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3342675) (lf 4094042157))) (node (node (lf 25840603750407) (lf 335897) (lf 127558852821158) (lf 14630469656)) (node (lf 50031738707987) (lf 127007486173319) (lf 1666395641519816754) (lf 119858445107246)) (node (lf 1368103) (lf 1974473) (lf 3522847) (lf 136354877866086)) (node (lf 1360113478899384334) (lf 16711885015) (lf 3178857) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 32439284441139) (lf 1810525) (lf 3424633)) (node (lf 5570256915) (lf 499771) (lf 1080992019110232232) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 134706483601589) (lf 117660227125306)) (node (lf 7046766631) (lf 133605361377491) (lf 3309875) (lf 7046766631))) (node (node (lf 1812062219) (lf 8929043885775664726162) (lf 6376054863) (lf 9663873040)) (node (lf 30238650327059) (lf 401441) (lf 1941613) (lf 136350046027806)) (node (lf 18144022470673) (lf 7315628109) (lf 208914994790492) (lf 117661569302606)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 3293509) (lf 90067113590792198824411146))) (node (node (lf 918820095555379338) (lf 12282388647) (lf 827491) (lf 133050571571216)) (node (lf 1269787) (lf 47834057990151) (lf 202317723697256) (lf 15704809578)) (node (lf 811043) (lf 113813011087502) (lf 3547567) (lf 126458467762266)) (node (lf 11611234445) (lf 118211661586583) (lf 3391835) (lf 11611234445))) (node (node (lf 81605370651179753903570950) (lf 1531963) (lf 66528037642343) (lf 16107044888)) (node (lf 87421711769739) (lf 1035945575462789254) (lf 134706483585203) (lf 131953073193006)) (node (lf 56628540203047) (lf 1728595) (lf 3309861) (lf 133057014022256)) (node (lf 3288719405) (lf 1794139) (lf 3391851) (lf 3288719405)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 12839352759550854397980) (lf 3375485)) (node (lf 12013723795) (lf 499765) (lf 58830516477995) (lf 95668115193886)) (node (lf 17044242358287) (lf 129207314784459) (lf 2039929) (lf 128655343566906)) (node (lf 11879653543) (lf 981902380739747986) (lf 3359035) (lf 11879653543))) (node (node (lf 5033385995) (lf 4094074931) (lf 1810593) (lf 10939924496)) (node (lf 47830836371463) (lf 680003) (lf 7315742765) (lf 12215148598)) (node (lf 2214846481) (lf 1810637) (lf 3129438) (lf 128656685744206)) (node (lf 129205167038635) (lf 16443482325) (lf 3293511) (lf 129205167038635))) (node (node (lf 17043571204103) (lf 100617260679318) (lf 1892455) (lf 286744)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 16175177961) (lf 16241680498)) (node (lf 1859747) (lf 1695945) (lf 3375377) (lf 136354072559706)) (node (lf 15906218125) (lf 118211594469526) (lf 3318163) (lf 15906218125))) (node (node (lf 113811198697611) (lf 1414163272302936090) (lf 66528037642313) (lf 10469269532)) (node (lf 120407060603019) (lf 7047159881) (lf 134156727763122) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 3326247) (lf 88859811084653856798556166)) (node (lf 3288719377) (lf 50033349713947) (lf 3375473) (lf 3288719377)))) (node (node (node (lf 4764917767) (lf 92487031319405306755432466) (lf 121510733455517) (lf 3473789)) (node (lf 14161436819) (lf 1532079) (lf 1630361895557480490) (lf 113260301500446)) (node (lf 10551960965571011592206) (lf 120410416439435) (lf 1693419988130267224) (lf 13825065027)) (node (lf 1400875) (lf 5973385299) (lf 3350935) (lf 1400875))) (node (node (lf 13624254603) (lf 12148170901) (lf 63229100089443) (lf 9664225296)) (node (lf 118209782145171) (lf 1679561) (lf 132507057873101) (lf 13825064995)) (node (lf 2214797329) (lf 1695823) (lf 3227907) (lf 119861129461846)) (node (lf 6862972516324592599178) (lf 48934106488855) (lf 3457359) (lf 6862972516324592599178))) (node (node (lf 43433863553039) (lf 991287) (lf 1612345848116068390) (lf 12482723864)) (node (lf 50029859659795) (lf 118210990497927) (lf 64329148555315) (lf 102266258800686)) (node (lf 1417385) (lf 1695889) (lf 3408159) (lf 16241279077)) (node (lf 26941189349391) (lf 66526426882073) (lf 3342691) (lf 26941189349391))) (node (node (lf 10035244966473436872712) (lf 12550824091) (lf 136905372803303) (lf 10469531676)) (node (lf 120409073868947) (lf 15638012103) (lf 66528306159669) (lf 12214640694)) (node (lf 127004935774343) (lf 102157552558725185994768402) (lf 3359023) (lf 127004935774343)) (node (lf 7583703085) (lf 12765570287405265141786) (lf 3482023) (lf 7583703085))))) (node (node (node (node (lf 1204359) (lf 1080961229026328720) (lf 120960977617050) (lf 3342709)) (node (lf 3422740499) (lf 4094124085) (lf 136905372803273) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 112434528969722038816768052) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 133605361361107) (lf 3211569) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 133602945163411) (lf 6376087639) (lf 3473791)) (node (lf 30238650343447) (lf 102266796621982) (lf 1062978719843958954) (lf 128653464518686)) (node (lf 720663361889681550) (lf 1053955576194228362) (lf 16712007896) (lf 16107044931)) (node (lf 58827831894059) (lf 14564368595) (lf 3547567) (lf 58827831894059))) (node (node (lf 13624369291) (lf 3691307031) (lf 128658297348258) (lf 126453501706256)) (node (lf 963857191810515078) (lf 47834058006599) (lf 131957301805228) (lf 15435874339)) (node (lf 319523) (lf 1504253957890424846) (lf 3449251) (lf 133055269191766)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3424599) (lf 7315267629))) (node (node (lf 43432789794823) (lf 991273) (lf 127558852591782) (lf 827416)) (node (lf 50031738707979) (lf 127008023044231) (lf 1666395641519685682) (lf 11677769774)) (node (lf 30239724216359) (lf 1646737) (lf 3178789) (lf 131957099724906)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 3309929) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 63225610018867) (lf 6241869909) (lf 3449251)) (node (lf 5570453523) (lf 33539064504349) (lf 1117024664621220008) (lf 136349911810076)) (node (lf 1302559) (lf 99740291233316286277107722) (lf 136905641074869) (lf 119859250413626)) (node (lf 401449) (lf 120410953375891) (lf 3408183) (lf 401449))) (node (node (lf 2885804043) (lf 8929061900174174208146) (lf 6376054815) (lf 85771570872336)) (node (lf 47830836371475) (lf 175925887369248) (lf 7584194667) (lf 11677319203)) (node (lf 2214846493) (lf 1679563) (lf 208914994790460) (lf 119860592590926)) (node (lf 90068884478223274941366282) (lf 14832836821) (lf 3342661) (lf 90068884478223274941366282))) (node (node (lf 918828891648401546) (lf 12282388631) (lf 860261) (lf 136349106503696)) (node (lf 17044376608787) (lf 56630151012359) (lf 1657386792527921200) (lf 16107044899)) (node (lf 1368227) (lf 1695949) (lf 3383707) (lf 128657491050586)) (node (lf 15906218155) (lf 118761685926086) (lf 3473755) (lf 15906218155))) (node (node (lf 81605370723237347941498886) (lf 33539064422427) (lf 62129454243913) (lf 16241279000)) (node (lf 102815008792731) (lf 1646665) (lf 133605898215603) (lf 133052584837166)) (node (lf 56628003266567) (lf 50033618231379) (lf 3326245) (lf 136355548954736)) (node (lf 62125695688749) (lf 51133398278219) (lf 3457387) (lf 62125695688749)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 14832853205) (lf 3391869)) (node (lf 14161207443) (lf 499757) (lf 1630362445917470794) (lf 100066161770526)) (node (lf 10551960966121102983190) (lf 120410282221707) (lf 66528306077785) (lf 131953878499386)) (node (lf 15637749927) (lf 1089988771796639890) (lf 3391803) (lf 15637749927))) (node (node (lf 5033517067) (lf 499765) (lf 1777825) (lf 95667175669776)) (node (lf 47832447049751) (lf 811075) (lf 7584194637) (lf 12482723875)) (node (lf 18143888220177) (lf 1941709) (lf 3162371) (lf 131955220676686)) (node (lf 129204227498123) (lf 16443416725) (lf 3342663) (lf 129204227498123))) (node (node (lf 43431850270727) (lf 450613) (lf 56631493189671) (lf 1335320)) (node (lf 50029725442067) (lf 118211393167559) (lf 132506990739632) (lf 16643981347)) (node (lf 10773348927599370633250) (lf 16174932169) (lf 3244315) (lf 15435874405)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3514795) (lf 8707709976289488486540))) (node (node (lf 113810124955783) (lf 1414162721943142426) (lf 66528037642281) (lf 95667980976156)) (node (lf 120409073885339) (lf 7047028745) (lf 133605831098546) (lf 113261912113206)) (node (lf 88859811120682653817520134) (lf 50033618214931) (lf 3162411) (lf 88859811120682653817520134)) (node (lf 7583703087) (lf 12765570287955625001034) (lf 3408241) (lf 7583703087)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 121510733389981) (lf 3359103)) (node (lf 1237015) (lf 1532063) (lf 130307900334283) (lf 117658348077086)) (node (lf 88521357615255) (lf 129206509461643) (lf 136905641238745) (lf 14362001475)) (node (lf 32438747504683) (lf 6241820755) (lf 3375425) (lf 32438747504683))) (node (node (lf 10403045515) (lf 16443154611) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 118208171532423) (lf 1745097) (lf 132507057873069) (lf 13825761358)) (node (lf 10805829789) (lf 43435743043599) (lf 3260675) (lf 14362124374)) (node (lf 3288703019) (lf 47834326425623) (lf 3490127) (lf 3288703019))) (node (node (lf 25840603750411) (lf 8120623129) (lf 1612345298024710182) (lf 548888)) (node (lf 32437673615371) (lf 127007083520135) (lf 64329148424243) (lf 11677491246)) (node (lf 1482921) (lf 16174932113) (lf 3440927) (lf 16643981413)) (node (lf 25841409253391) (lf 14564384981) (lf 3359079) (lf 25841409253391))) (node (node (lf 9731956877) (lf 12550758555) (lf 132506789404873) (lf 113260167282716)) (node (lf 120409073868939) (lf 1777865) (lf 7852679253) (lf 126456051843126)) (node (lf 127005875364007) (lf 102158438020455122562727954) (lf 3440943) (lf 127005875364007)) (node (lf 3288670225) (lf 121510733439179) (lf 3539313) (lf 3288670225))))) (node (node (node (node (lf 1335431) (lf 1080961229026295952) (lf 120960977551514) (lf 3252619)) (node (lf 5570224147) (lf 4094124077) (lf 136905372803241) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 136905641320661) (lf 12482797626)) (node (lf 3288670247) (lf 120410819158163) (lf 3162419) (lf 3288670247))) (node (node (lf 13356032135) (lf 133603213598867) (lf 6376087631) (lf 3506559)) (node (lf 47830836387863) (lf 499761) (lf 129758144315562) (lf 131951999451166)) (node (lf 1318945) (lf 1679437) (lf 7852630109) (lf 16241279043)) (node (lf 58827026554891) (lf 14832804051) (lf 3178821) (lf 58827026554891))) (node (node (lf 13624500363) (lf 30239992635415) (lf 133056343859362) (lf 128652524994576)) (node (lf 963870386419851410) (lf 56630151028807) (lf 1974385) (lf 15436374118)) (node (lf 352291) (lf 12322848423038629232654) (lf 3482023) (lf 136353804124246)) (node (lf 7315365933) (lf 119311441748167) (lf 3490135) (lf 7315365933))) (node (node (lf 43433863536647) (lf 991257) (lf 127008761233574) (lf 15435874328)) (node (lf 85232590957988797898440714) (lf 963883583378350214) (lf 1666395090623021106) (lf 126455514972206)) (node (lf 56628003282983) (lf 1974417) (lf 3195173) (lf 133056611369066)) (node (lf 11745452199) (lf 16711885013) (lf 3342697) (lf 11745452199)))) (node (node (node (lf 89070240874630) (lf 63225878454323) (lf 6241869901) (lf 3187075)) (node (lf 12013707411) (lf 4094124085) (lf 1925227) (lf 10603487262)) (node (lf 18144022454287) (lf 120410416455883) (lf 134706416484532) (lf 12483076154)) (node (lf 7046832169) (lf 133605092909203) (lf 3424567) (lf 7046832169))) (node (node (lf 5033287691) (lf 1482805) (lf 6375989279) (lf 86871082516496)) (node (lf 47832446984211) (lf 581699) (lf 62129722712141) (lf 11678277678)) (node (lf 18144022437905) (lf 14832738507) (lf 208914994659388) (lf 13825253454)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3162439) (lf 90068884532266470469812234))) (node (node (lf 1171471) (lf 100617327796375) (lf 893029) (lf 10469212184)) (node (lf 17044376608779) (lf 56630687883271) (lf 202317723697200) (lf 16107462768)) (node (lf 1400995) (lf 16174932173) (lf 3211535) (lf 131956025983066)) (node (lf 12684992653) (lf 118761685926038) (lf 3490139) (lf 12684992653))) (node (node (lf 113809185431691) (lf 1414163272303001642) (lf 62129454243881) (lf 16643981336)) (node (lf 120407194837147) (lf 5973286983) (lf 134156727894226) (lf 136351119769646)) (node (lf 56628540137479) (lf 63227757764691) (lf 3162407) (lf 136355683172466)) (node (lf 3288719401) (lf 51133398278171) (lf 3244397) (lf 3288719401)))) (node (node (node (lf 4764852231) (lf 92484965266054652776169490) (lf 14832853197) (lf 3416479)) (node (lf 12013756563) (lf 499741) (lf 1630362445917470762) (lf 102265185058846)) (node (lf 10551960966121102983182) (lf 129206375243915) (lf 8121131097) (lf 133053390143546)) (node (lf 15637815465) (lf 1089990970819895442) (lf 3506491) (lf 15637815465))) (node (node (lf 9597722763) (lf 958517) (lf 14765719712) (lf 100065222246416)) (node (lf 47832446984199) (lf 630857) (lf 7584194605) (lf 12483584058)) (node (lf 2214830105) (lf 1679501) (lf 3187075) (lf 133054732320846)) (node (lf 129204361715851) (lf 9003002018649834406036) (lf 3293515) (lf 129204361715851))) (node (node (lf 25840603766799) (lf 450601) (lf 1612345848116297798) (lf 11677319192)) (node (lf 50031738724379) (lf 127007486189767) (lf 1990771) (lf 16644333688)) (node (lf 1417379) (lf 13893181585) (lf 3375389) (lf 15704342629)) (node (lf 1433647) (lf 66526426882133) (lf 3162467) (lf 1433647))) (node (node (lf 113811198697607) (lf 12685107355) (lf 108807751456828358694338600) (lf 100066027552796)) (node (lf 120407194820755) (lf 1646791) (lf 2007157) (lf 117659958689846)) (node (lf 127005338443943) (lf 63227757748243) (lf 3244331) (lf 127005338443943)) (node (lf 62125695688721) (lf 12765570287955625000986) (lf 3441009) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 14832803997) (lf 3383707)) (node (lf 17044108140563) (lf 1499311) (lf 130307900137643) (lf 119857371365406)) (node (lf 10805829787) (lf 129207314768011) (lf 136905574121688) (lf 14630469699)) (node (lf 58827026571307) (lf 6241853525) (lf 3408193) (lf 58827026571307))) (node (node (lf 11476787339) (lf 1499191) (lf 106994141352965631956762658) (lf 117657408552976)) (node (lf 118209782210711) (lf 1745101) (lf 130307900154029) (lf 14362632278)) (node (lf 10805829777) (lf 1504253957890457670) (lf 3293443) (lf 126458199326806)) (node (lf 4094009387) (lf 12617996333166656897094) (lf 3539279) (lf 4094009387))) (node (node (lf 43432789794827) (lf 434201) (lf 128108608643271) (lf 13825064984)) (node (lf 50029859659787) (lf 127008023109831) (lf 63228563054643) (lf 113261375242286)) (node (lf 1482925) (lf 1974477) (lf 3473695) (lf 128658296356966)) (node (lf 1360113478899417126) (lf 136903762043093) (lf 3424615) (lf 1360113478899417126))) (node (node (lf 6493974569610265067656) (lf 102816351084699) (lf 132506789404841) (lf 117658213859356)) (node (lf 6862900449933387776138) (lf 1908937) (lf 7852679221) (lf 128655075131446)) (node (lf 127005338427527) (lf 120410953392339) (lf 3457327) (lf 127005338427527)) (node (lf 7583703081) (lf 121510733373595) (lf 3359091) (lf 7583703081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d23b8c38b0799 0x115a3b9c20103ea 0x11623bac2af056a 0xb023bbc1450296) (w 0xbdc1a5477985fa 0x1df63b984d08ef7 0x15623bfc61f0bb9 0x1e062ce85598c3e)) (q (w 0x16722bec60d0af9 0x1e0415647838c3e 0x1e1e07081148f0b 0x182a2d1c54b0b45) (w 0x18342fb47898c1a 0x110c23045f78c16 0x1e2e30f857a8c17 0x14ca3c6c46b0a35))) (q (q (w 0x18723c7c54d0c3a 0x187c2c947918c3e 0x1e4e2a385e08b27 0x894007479588ba) (w 0x14cc3c886088f2f 0x1e0c2bd47918f1a 0x1e6618c84008af7 0x1de23cdc1950919)) (q (w 0x187c2f9479d865a 0xd441ab82c08f3f 0x1e8e2a585628f43 0x17ca3d2c16b03bd) (w 0x189c29947a78f16 0x14cc2a586288f53 0x17ec2af45638ac6 0xa2434447ab8afe)))) (q (q (q (w 0x1ebe07081168f5b 0x1df23d8c79d0695 0x6940f0477d88d6 0x544113800e8f67) (w 0x161e30785868f6b 0x8660aa82190aca 0x1ede17b82fd07a1 0x1776265879f0bb9)) (q (w 0x1e723dcc5930b39 0x101421b87bb874a 0x181c2d447bd880e 0x104e20982b90ba2) (w 0x184a2d4c6bf001d 0x17ec2dd45d18a9a 0x1efe2ea85bc8d7f 0x15142c745818b02))) (q (q (w 0x185430b859e8a8b 0x1f0e212869e8f83 0x1f1607880f3001d 0x165a3e3c61f0b91) (w 0x185c2ca45978a92 0x173a3e4c55b0b2b 0x1b0c00745978b2e 0x1f2e3e386128d87)) (q (w 0x16b235bc6b7001d 0x15b415c87cd8a86 0x105c1a982c08f9f 0x1f4e31185328fa3) (w 0x184a3eac5470afd 0xd34160478b8f16 0x1a6c216872a8faf 0x10bc215869c8fb3))))) (q (q (q (q (w 0x82413847d98fb2 0x1f7630685c48fb7 0x1acc007455d8aba 0x15fc2fd86248d67) (w 0x1f7e0f1857f8a66 0x18522c1c54b0b05 0x15242b047e18c2e 0x15862d382b88a93)) (q (w 0x150e0aa85430ad9 0x10122b6c31b080d 0xe341e747e3812a 0x1f9e04b800e8fcb) (w 0x172a3f4c4430945 0x1afc2af47eb8c2e 0x163a3f7c3450fdb 0x10b4370457d8afa))) (q (q (w 0x10bc349458f8d26 0x1f0c34e47f18dbe 0x10b4214873a8f87 0xc6c20047c38f86) (w 0x1fd60be84648fe7 0x14cc15687830c39 0x1a123fbc2970f07 0x19d23fcc7110512)) (q (w 0xa5c34347fb852e 0x1aac21487528ffb 0x1aac21787388fff 0x1aac21687469003) (w 0x2016357800e9007 0x1a9235ec6bd001d 0x202635488078876 0x202e0f187ab0231)))) (q (q (q (w 0x189a0c2c14d0309 0x158c08c46278baa 0x203e2a385f8901b 0x204602284a70891) (w 0x17a2409c3350989 0x69413948158c3e 0x183430148178522 0xe401f807e8c07)) (q (w 0x1fe3cf85e88073 0x187c2ff45e9899a 0x14bc2e885fe8f3f 0x15f62be81e48ba3) (w 0x15942ffc60f0a69 0x69c40cc1550002 0x13e4355481b833e 0x180630b8600903b))) (q (q (w 0x79240fc79f0c11 0x96c3b44821834a 0x209614b82ac9047 0xab2413c2590cc1) (w 0xa2c2bdc1e10af6 0x14d4000482983e6 0xbdc17545358a6e 0x14de3f085f485d7)) (q (w 0x1982175c2eb0695 0x96c337482b84ce 0x1ee4139482d84b2 0x1c640d286ee8f73) (w 0x20c612d86d8905f 0xb02419c25d0ca1 0x152c2cc483586aa 0x20de0b5845c8a97)))))) (q (q (q (q (q (w 0x184a223c153088d 0x11425448398b26 0xc641a5483b8086 0xfc02084a8907b) (w 0x17e42a385a08083 0x20fe07d84048a8f 0x9c22f6c5fb0bd9 0x185c2f548418426)) (q (w 0x210e1d483948bd7 0x782422c54b04dd 0x183c2e047a78f4e 0x1f4620a87d08b83) (w 0xc642044847886e 0x1bac0f986489093 0x21360eb81f51097 0x14c2425c7731095))) (q (q (w 0x1d41a5484f895a 0xb541ee82c090a3 0xba2429c3d3079e 0x21561e983cf05f2) (w 0x215e1f082d507a1 0x133a42cc38b0811 0x18342ef485b895a 0x217e16f834a90bb)) (q (w 0xb02430c417080d 0x10542004863882e 0x219e20b840090cb 0xb02434c143086d) (w 0x1edc1e7886b875a 0x21be17c83ce90db 0xf42438c32f0809 0xf8416047bb8f76)))) (q (q (q (w 0xb841e9487387ba 0xb041d6840490eb 0x21e61f482c090ef 0x81243dc41510c5) (w 0x1392102c20702b6 0x81e10982910ba2 0x10da2e8c3490799 0x13dc28f487d8242)) (q (w 0x11a4292487f88d2 0x220e2f684989103 0x118a442c3a510f9 0xd4c3eb48878306) (w 0x7843c585308faf 0x204a3c5c1a5095a 0x222625084a9039a 0x14c232ac655001d))) (q (q (w 0x133a445c54d0c26 0x15362a6888d8be6 0xae400085ff0b4d 0x82c10888188b4f) (w 0x223e1b182c08bff 0x224637c84270de9 0x224e32f84270cc5 0x55244ac333086d)) (q (w 0xbf421b47cf8f9e 0x1b7c21586e0912f 0x226e2a582709133 0x227637084250dc5) (w 0x227e33084250cc5 0x228636c82590cad 0x228e12c816b0ccd 0x13ba452c38b079d))))) (q (q (q (q (w 0xe1420288a78766 0xb243eb86de9153 0xf4a455c4430dce 0x15c31b486f90de) (w 0x1022457c6d9115b 0x29c08a487190e2 0x88c27a48b1885a 0x22d630b855a9167)) (q (w 0x4cc13887c9022d 0x1fac31048b78516 0x22ee29983f51173 0x22f618283090b4d) (w 0xf3a45fc44309dd 0x11419248c187c6 0xda2461c4050802 0xafc15e84370282))) (q (q (w 0xfd444585c8918b 0x231e25684948b93 0x169a45ac8b50b95 0x5c21b6c37506da) (w 0x232622e845708de 0x17ec465c6250a65 0x23242f0c5e1119b 0x429f85d30ae2)) (q (w 0xc24164842f0166 0x11b41b683c5015a 0x117422b8345002a 0x17ec2e285df0b76) (w 0x10bc31186250c1a 0xc1618283090592 0x223a43cc3e710f1 0x34c1fc488f86be)))) (q (q (q (w 0xcd425248c9860e 0x129617e879d0582 0x193a467c0d10229 0xf4a095c62b0256) (w 0x7fc26648d185be 0x12f424648d388ea 0x2356285850702c2 0x5e446bc47f08c5)) (q (w 0xa0c085867491b3 0x236e295852d0822 0x189e29986270b8d 0x158c3c348dd8786) (w 0x2386310853291bf 0x14cc30a86170c41 0xae2472c52b11c7 0x184c29645ad8b5a))) (q (q (w 0x195a474c61f11cf 0x5ec46b48eb87b6 0x118a0bdc161098a 0x56c46a8461004e) (w 0x110c277850b02f6 0x158c08a48d7857e 0x17862f0845691db 0x23be28383df0a45)) (q (w 0x10e42eec5dd08ad 0x131423581cd0952 0xf3416183590dd6 0x1b9c15f84ab075e) (w 0x1bac23585dc91e3 0x21cc1e682c306b2 0x1bbc47884ef0872 0x1b9c15f84ab11de))))))) (q (q (q (q (q (q (w 0x23ce269851e91e3 0x23d628383e70a45 0x17e247bc28b0db5 0x233626585f9919a) (w 0xd6447cc6eb08d6 0x23c444e88f50dde 0xf32478c6e70956 0x23f615f88fb90e6)) (q (w 0x237247fc5d50b8d 0xa2c44548dd816a 0xa7429986db0c3a 0x6e43da488b8d26) (w 0x4f420886749203 0x237434984371116 0x109c25583af0766 0x18a2481c6df0592))) (q (q (w 0x222c1f7828b1136 0xa741df86db0a66 0x1a4c3d485d50b8e 0x240c279820911ba) (w 0xb2421384ab0db2 0x23a21f7c6e70dbe 0x1b6c299861d0516 0x12ac27b82990b8f)) (q (w 0x222e37186df084e 0x18a4070828b1135 0x226e15085330d26 0x824111c2230db6) (w 0xfbc44588dd89e6 0xba447e86e1084e 0x222e37188f10dbe 0x73425484390bc1)))) (q (q (q (w 0xafc37584c508d6 0x1bbc475888a91d3 0xba447e86e111ea 0x152c314488b91e2) (w 0x23f6299827511e3 0xa4413888390a61 0x25c00780fd0db6 0x1f1433a80cb0412)) (q (w 0x102c1d984f30d5e 0x12ac44584090802 0x24c18e800e8f8b 0x20e61e683cf05d2) (w 0xd64445c7910dd5 0xa7434949038dce 0x103c009836c920b 0xf0c1df834708e2))) (q (q (w 0x17142dd851b0a56 0x18342fd86090c26 0x187431186250c3e 0xc8c01485330592) (w 0x1ab436e89030dbe 0xc0c15f84ab0dca 0x1b9c28386ef09ee 0x23ac24e84ef0dc6)) (q (w 0x13bc28386ef113a 0x1012481c6e1093a 0x20e4481831f0fce 0x13bc27a83af0766) (w 0x1f163e2849d0d5e 0x11ac3c685f70995 0x164241cc6e70dd6 0x941e745918b4a))))) (q (q (q (q (w 0xafc4398903879a 0x12ac1ac8838920f 0x20e628386ef09ee 0x175402c85bd0689) (w 0xd9c3d486930c6a 0x1b7c16488e90542 0x1b9c28386ef1072 0x241c370889d11ba)) (q (w 0x18722dec7c50dc6 0x1bac299884b0a9a 0xfbc255835906b6 0x241c370889d0b7a) (w 0x1bba1f7c7c50dc6 0x16f6283854d91d6 0x1b842de85230a99 0xfbc1ea87c5120e))) (q (q (w 0xb8400e834a87df 0xa7447b454d90ea 0x88c41845bd8d26 0x82448186ef113a) (w 0x13bc27a83af0a0e 0x1f1437183ef093a 0x20e6148827087df 0x171a432c86507dd)) (q (w 0xebc481889904f6 0x13bc27a88a909ee 0xfbc432849d0632 0x8a21f7c7c50956) (w 0x2404262816111b2 0x60a2e3c443039a 0x110c46a8463049e 0x58c12486d88f8b)))) (q (q (q (w 0x131423f8463049a 0x185c2c687c502b6 0xec02288db0c2a 0x24c00785c70952) (w 0xafc25583cf013a 0x142c27b86af11ae 0x8241d983b5075e 0xfbc22184ef09ea)) (q (w 0x60c18e87968b1b 0x12a4230846305ce 0x110c0ad81cd11aa 0x18562c882488b8f) (w 0x11fc230835905cd 0x16342e384c502c2 0x1abc46b82bf0dc6 0x110c27784f50a16))) (q (q (w 0x1143f3458d87de 0xecc2c688a90802 0x110c46b84ef09ea 0xf321f7c6af07de) (w 0xf322c6c90305d2 0xf8c29145c787aa 0x19d409e86928f2f 0x1f9e19a82c08f8b)) (q (w 0xea429143ef87de 0x235605a811490cb 0x219246bc3810fcd 0xefa46dc2c110f2) (w 0x236a313c2c90c4e 0x195a46ec3ef066a 0x12ac47c48e984ce 0xb041c28381113a)))))) (q (q (q (q (q (w 0x237437783ef066a 0x23ac1df48f78dce 0x14cc311860d0b8a 0x1b841ac86df0592) (w 0xb041c28381113a 0x237437788f70976 0x23de37383ef06d6 0xfea47cc46b08ad)) (q (w 0x2b445e83470226 0x17142dd83c50166 0x185c30685fb0b96 0xd1e31086230c4a) (w 0x12a22e5c4830a49 0x5e423146178376 0x87427846218906 0xc17349078a12))) (q (q (w 0xc7417349098646 0x11842318027001e 0x56c0e6848d0952 0x118c01382e69217) (w 0x119a487c461121b 0x1e6c233491185c6 0x235c1f7479b88c2 0xe2448584c491af)) (q (w 0xfbc35787e7057e 0x237447b844311ae 0x237623d851e91af 0x119a30bc3230c2d) (w 0x185c00182e70306 0x11fc0b0821d043e 0x13c41ac8443121e 0xb041c283810752)))) (q (q (q (w 0x1abc46b84bd0976 0xfbe47b844307de 0x9bc13a80e10b79 0xf8c3eb858c84eb) (w 0x9d414e86da8c2f 0xf1405a82470d26 0x1174236816f06da 0x129c21c819b08ae)) (q (w 0xcfc18183090942 0x16642e285df0b76 0x18942d2860d0bf6 0x1b7429986290c46) (w 0xb0419386e50d5a 0x1b7c16488990db2 0x1bac30b86e10fae 0x219a46bc6e707de))) (q (q (w 0x23de37188678626 0x122a46bc2c111ae 0x13dc297490b832a 0xcfc21c83049227) (w 0x17ec10485bb09ea 0x1a4c36d86251136 0x1b7415082990a66 0x235c11f86e50d5a)) (q (w 0x1f5c36f82c91132 0x1b9c37586170dc2 0xae2182c2c111ee 0x10a429945ab8b56) (w 0x226e21c84ee8c2f 0x177c3c6845709ee 0x188c30f860d0c12 0x144246bc46b0c3a))))) (q (q (q (q (w 0x245627784f5047a 0x1bac37788d70a65 0x1f342b948d78dce 0x140413481710572) (w 0x18242ef878d08b2 0x1874311861f0c1a 0x1b74349825d0c2e 0x1bbc23586e50d5a)) (q (w 0x1b62134c9150872 0xf4c13480bf04ba 0x235c16182c7059a 0x1b9c37586ef084e) (w 0x16341ea865711ee 0xb04193834d0dbe 0xb242f04269860a 0x11ac21287d70dbe))) (q (q (w 0x10e437386eb0dde 0x9a43708305122a 0xab2134c2c111ee 0x62c23c42b98a8e) (w 0x16320c5c45708ba 0xd7c160430587c6 0x9d436d426984d2 0x9d6104819b04f2)) (q (w 0x9a22b9c5d50b9d 0x3f4204426991ea 0x175648286da8b9f 0x1b9a2f0c8f10a65) (w 0x1bba30bc8eb1116 0x9a613487cd91d2 0x175606980d70ba9 0x16322f0c5e104e1)))) (q (q (q (w 0x235e44c888b87ba 0x128c25080470645 0x1b9c47c86ea91d3 0x14cc45c83f691d7) (w 0x23c620a87989173 0x243a47ac2c9067d 0x6ec481815b091a 0x101404b827f001e)) (q (w 0x221a47bc0470646 0x6ec112815b091a 0x23dc17187b5001e 0xebc1d985070f36) (w 0x11c27a84ef057e 0x1fc402c88b6910f 0x47c36d86350d26 0x10dc065827f06ce))) (q (q (w 0x11c36f8323080a 0xecc44383590412 0x13d435782bf075e 0xcb4160427f89de) (w 0x110c250827f0d5f 0x9a61f782690fd2 0x45a13fc2df0799 0xb0c1a2488780b2)) (q (w 0x2742fd83d10b76 0x16ee299880d0c4a 0x1fbc08b45fb80b2 0x16431a462580b2) (w 0x22de1b383450fdf 0x18a42d2859904e9 0xfbc27684a30a66 0x166613486e304eb)))))))) (q (q (q (q (q (q (q (w 0x169615088310ddd 0xd1c47bc6930a3e 0xefc22b846905e6 0x188c30685c50bbe) (w 0x1ab436e82c90a66 0x1df21a3c6e70dca 0x17cc37585c586b6 0xd64299861d0c3e)) (q (w 0x1b7c46d86ef0dce 0x2274370836b068e 0xb041d483a50732 0x166427886e30872) (w 0x227413482c10752 0x11160a98444868f 0x60a116c1510459 0x54c2244183829a))) (q (q (w 0x8ae0a8822a8893 0x8a20ddc14f0375 0x51c0d6422982a2 0xc36158830c835b) (w 0x6ba185c2b10615 0x113423b41af828e 0x11e6226847888ef 0x86a282c4510a09)) (q (w 0x52410b421b8292 0x5c60a28170842f 0xdf225cc44f0971 0xacc1bd437d8566) (w 0x6ae0a381aa86f7 0x5ca0bac14502e9 0xabc1694173828a 0xb4615782d085a7)))) (q (q (q (w 0x10f221fc14b087d 0x52c220443d8296 0x166621487868883 0x231210cc1490431) (w 0x54c40845df883e 0x18760a3881a8c1b 0xdb230fc2b11179 0x10bc312436d8566)) (q (w 0x5ee003817a8c47 0x229fc53f0001 0x14e400045418a82 0x14ee29d80008a73) (w 0x552000c53d0001 0x159c0aa453d8aca 0x159e2b481548acb 0x14ca0aac56b02a9))) (q (q (w 0x183c2eb45338c52 0x15ae30785ae8ad3 0x15d22b7c60f0add 0x184429c45758c1e) (w 0x159630885648a73 0x159a29dc6070a75 0x17c400045678c0e 0x16be2e985b28003)) (q (w 0x14fa2d9c5d30b6d 0x174c2d5453f8ba6 0x15062cd85408b57 0x3a0a6c14d001d) (w 0x54c007415982b2 0x53e0a7800e82a7 0x3a0a8c151001d 0x1ae4007415782ae))))) (q (q (q (q (w 0x16de348800e8b37 0x3a2e9c6c7001d 0x1b3c00745d78da6 0x181e36b800e8be3) (w 0x3a307c6cb001d 0x1c0b0400f8c66 0x2e0058160800f 0x10fa006c00d02c1)) (q (w 0xad421e4161856a 0x10fe15a8440887b 0x10f20b0c44b02c1 0x112c21f443d8896) (w 0x110621688d4887f 0xd1a306c0430c19 0x9a41608381070a 0x1bbc1af88ea868f))) (q (q (w 0x115c1ea84690a3e 0x1f4c3ee885d077e 0xd1c1b584f10872 0x1282308c6e704d2) (w 0x18a62748625865a 0x9a41a383ef0c22 0xf641eb85aa8c23 0x1b7c16486108c67)) (q (w 0x1b841c987d70136 0xafc3738269113a 0x9d41344611868e 0x19d42ea88b884eb) (w 0x23da348c40b0842 0x18d429184890bf6 0x10dc1b0835f024e 0x94c36c44898d22)))) (q (q (q (w 0x1a4622c816304ba 0x1a44235835f0dd5 0x1bbc32b87d310ba 0x1a4637383e30792) (w 0x122435cc34d0dbd 0xdac27884390d22 0x9d613a8269068e 0x9a41a383ef0c51)) (q (w 0x109c35c427584ea 0x18441a382750913 0x1642de42758dc6 0xd8413983450c6a) (w 0x238446585950d7e 0x66c065827d0db6 0xc4c2538417080e 0x128445588990dbe))) (q (q (w 0xe2c18986e10fae 0xafc13483ef04ea 0x148c3cd4275868e 0xc8c0a7835905c6) (w 0xe141c483a50752 0x8a21a3c0470582 0xcb41a345bd8302 0x110c25082690fd2)) (q (w 0xe4a13ac27507de 0xd1e04d815105ca 0x132a1f7c30711e9 0x1ba4308c46b095a) (w 0x1bac46d86ef04ea 0xd641f786de8c53 0x1ae606b88388d23 0x1b1e13a844509dd)))))) (q (q (q (q (q (w 0x232c35f86910c2d 0x1b9c37186e1113a 0x1a4c05f88308d97 0x132c2f9878f0852) (w 0xd64375846b095a 0x1bbc36583cf0b1a 0x1b1c27b83af0a0e 0x1ba437182c10dce)) (q (w 0xa9c29646c784ea 0x238440787e1099a 0x1a4431446cb9196 0x1ba446586bf101e) (w 0xb041c086e104ea 0xe0444e86e30dce 0x163a314c2c10d8e 0xd6421b8617023e))) (q (q (w 0x1bbc0a889030dc2 0x13dc1d785070636 0x13bc04b84011186 0xe14454841509ea) (w 0x9d422282c10c52 0x2c00381508c2f 0x122624486e28c53 0x1dcc348c5f9099d)) (q (w 0xab42a384ce8d8f 0x12b421386c68d9f 0xd7c1a686eb0dbe 0x1ba4371861706c2) (w 0xa8436c46c784ea 0xf0405380a90d26 0x162a369c7a911fe 0xa2c138458b8a7e)))) (q (q (q (w 0x1df619684008daf 0x188c3494787882e 0x1b7c06582c9023e 0xcb41a68635080e) (w 0x1b9c44a812706c2 0x189c36f4623882e 0xd3444c4627869a 0x1b8431183d50c4e)) (q (w 0x1b9c3c3836b0716 0x229a30bc6170d8e 0xea427a4623874e 0x17541fc462789e2) (w 0x175618387a90ae6 0x17cc363c201099d 0x1e1e31a84ad0f1e 0x20461ac835b0dd6))) (q (q (w 0x1ba420585d50dbe 0x9fc36f45d58dc6 0x175440dc427113a 0x107c1d386e30cea) (w 0x6aa2eac3ad082a 0x14d41fd883181c6 0x16ac2b0836d0af2 0xb1425984b1005a)) (q (w 0xd0c24a849b0596 0x1afc2f68573067e 0x1b7437288cb0f52 0xdb618384390d5a) (w 0x240c126887d0185 0x1b82258c08f079e 0xe641db84b106da 0x88c36c436d89e6))))) (q (q (q (q (w 0x21e432b86ef04ba 0x88e279820906da 0x88c1b6c5070f99 0x1ba419d88c30dc6) (w 0x9d430b82c10baa 0xede40886e88447 0x88e11186df04ea 0x1bac46385ed1195)) (q (w 0xdb427744b18dd2 0x14d2111c2c10446 0x16ac2b085791062 0xb2c16281c10656) (w 0x126c1fa83fb005a 0x15cc1a1833f092a 0x232c3d486bf0bda 0xc1c35686dd0dca))) (q (q (w 0x35406d87c486db 0x1764165802b0a7e 0x5841a1833f07f6 0x1ea41b686bf0ae6) (w 0xc1c35686dd1196 0x114c37484d70dbe 0x175421b86e10732 0xe041d286e3076e)) (q (w 0xb04111836b070a 0x1b8a06ac2750c2e 0x226421383811186 0x47c20242238dbe) (w 0xdb613f889d0b1e 0xede1c283811139 0x163a1b6c36d086d 0xdb41ee88790b4a)))) (q (q (q (w 0x175406a8223076e 0x356160861704ea 0x88e1ad8773099d 0xfe21b6c2950a85) (w 0x104406b85310f96 0x141c46e43b78522 0xae614582b88b4b 0x17561b387ef0685)) (q (w 0x226a30bc4111191 0x15042e147c586d6 0x20461b584f28fdf 0x9d613a87870dd1) (w 0x1baa348c4ad0d21 0x3541b0835f04ea 0x1e1e14c86da84eb 0x20c620b838b0ef9))) (q (q (w 0xd34200838b1131 0xf4a41cc417065a 0x20e4244489985ca 0x169206ac0d504ea) (w 0x235c3c7427587ce 0x184c30d880f0b8a 0x107c20587fb0a5e 0x35437684f9074e)) (q (w 0x122637386eb0582 0xd122e2c7e10a5d 0x187a02ac055059a 0x238c29742cd86f2) (w 0x1b7c21383798ff6 0x107c205848906b2 0x1bbc27c84150dc6 0x122616080d50dda))))))) (q (q (q (q (q (q (w 0x13e420f840b06f1 0xb0406a86ed0dde 0xde440d86e286f3 0x10541d383ad0912) (w 0xc1c2e443798582 0xeb42914489895a 0xde61bc82c10766 0x14bc35c84dd07ed)) (q (w 0x238430985950fd6 0x137606b82910f1e 0x13122e4c4ab0941 0x1bbe254861b839a) (w 0xde421b47fb8942 0x20e604e83d09037 0xb2c44dc2c50c3d 0xa6405286d8913b))) (q (q (w 0x22ae18c8406914f 0xf3c48180911009 0xdfc2008405008a 0x1ea43df85d4900b) (w 0x29c09488ec8bab 0x231609788b0917b 0x1f3e25b84b50f9d 0xeec30f80db0235)) (q (w 0x1efc45b82cb058a 0x14cc3d485d50f46 0x18d402c86ad0dca 0x2b444d48b786ce) (w 0x20343ee83bf0036 0x1b943e985d5116e 0xd9c31a80590d5a 0x1f341f3881a916f)))) (q (q (q (w 0x229c36d481b8582 0x34c20884dd11da 0x4fc33a86930cae 0x206c09383690bbe) (w 0xb041f380d50dda 0xdcc45b44dd8f9a 0x206c09383990dc2 0x137436f80d50dda)) (q (w 0x1642dd82c10dc6 0x1b7c40d81270d26 0x1b8c26e83670c6a 0x13763e682c107ce) (w 0x13742ddc2a11141 0x1dcc44084d089bb 0xd6c375878f0be6 0x1f341f384dd06b2))) (q (q (w 0x1e1c45044dd8582 0x1a4c32b88bd01a2 0xda42ef813f0cea 0x1f3416083e71036) (w 0xc0c06584068db7 0x18d42ea88870f0f 0x175629987a306ce 0x1754450c5bb0d25)) (q (w 0x1b8440d86db024e 0x13743e683e7100a 0x175636f82c106f2 0xf9c36dc86511e1) (w 0x17cc25682229037 0x1bac40d86e90f1e 0xb0426e85d506b2 0xc643fd42238f9a))))) (q (q (q (q (w 0x17561b583ce89bb 0x228240dc54709a1 0xab2432c6e30852 0x16ec2c7481b9036) (w 0x219416083e7100a 0x88e1bc87cd0446 0xde6069841107ed 0xfd22ddc3071175)) (q (w 0x12b4295480586d6 0xf3404a839690cb 0x17bc25c48a187a2 0xaf416c88a08973) (w 0x229e17f84d48bdf 0x128245bc4431229 0x4c2a048bb8886 0x22f61a2833f005e))) (q (q (w 0x2326079831f080d 0x235625d83130941 0xd1419f802f0619 0x22660608898861b) (w 0x235e19583290929 0xf3246dc5430bcd 0xaf413448dd85b2 0x13e44324269916e)) (q (w 0x23d6079885891d7 0x23de20380430951 0xbec2314905863e 0xcbc474491788ce) (w 0xf4248cc4431176 0xb6c160491b85ca 0x101c04c8394923b 0x105c1898867123f)))) (q (q (q (w 0xaf44474921857e 0x24961af82229247 0x1f6a493c2bf111d 0x1f6e20284f30196) (w 0x2012494c28b0f05 0x241c948058606 0xd8c492492b8646 0x140413287ce924b)) (q (w 0x24b6298852f0a06 0x10da25ac4b50995 0x1752497c88f07ba 0xdac27245d5813a) (w 0x24ce18184069263 0x134249ac43d09c1 0x106c16049378402 0xce430d441d883a))) (q (q (w 0x6b230dc4a10952 0xf420d6c5670aee 0xb6c1e84939817a 0x118401381829277) (w 0x2b41e2493d88c6 0x12ec250493f86ee 0xf941ef82c09283 0x12fc02181ba9287)) (q (w 0x246a25fc4a10952 0xbe448749458182 0x11ec292494788c2 0xeb419987789293) (w 0x252e24285248ef3 0x10024a6c4810a49 0xa2c156491f923e 0x5c429f8570929f)))))) (q (q (q (q (q (w 0x254601180c282e3 0x4fc33a87730fed 0x149233ac127027a 0x17ec31a495385fe) (w 0x254c111892106c2 0x1bac33a8693024e 0x1f343718437124a 0x149423488cc8bf7)) (q (w 0x17ec37484ad0f9a 0x88a2fdc9250dd6 0x1b8c2fd841712a6 0x15d40d545fb8f9a) (w 0x180c27041ab8a7a 0x1e7448f46358fa6 0x1b8c43c841707ce 0x17ee3e685fb07c6))) (q (q (w 0x19d628f846908b5 0x254e15e82bf0445 0xb141e280851179 0x22f62ec85db0b56) (w 0x64123830902e1 0x116c19f8085030e 0x22f421e82c9078a 0x132c29384e109ca)) (q (w 0x1b74372840d09a2 0x5c625a83730d5a 0xb141e280130689 0x7ec29e87cf0a6a) (w 0x22426884cb03fe 0x138427384fd09fe 0x1b7437284a10872 0xc0c1fb80330d5a)))) (q (q (q (w 0x88c19a837307ea 0x180c0b88573129a 0x1efc47f87d310ba 0x11a43c785f30f52) (w 0x1f3449286eb0a4a 0x61e37685fb091e 0x61c22385c90995 0x180c0b883f50606)) (q (w 0x1efc47f857310ba 0x1e3c3d487d30be6 0x249429286eb08d2 0x1bb41b987cd091e) (w 0xae426841718bf6 0xcb422f84a0830f 0x228417d8223066a 0x254c29285fb07d6))) (q (q (w 0x88e3e681710dc2 0xae6245815d0a1d 0xbec49282230f2e 0x5c437085251142) (w 0x254c3e685fb07d6 0x88e21c84a282e3 0x1bac162c4ad1199 0x11a423d81710dd2)) (q (w 0x12c22e4c7cd0a4a 0x1724373843b111e 0x5c437483070dda 0xb320b8c9530bf6) (w 0xf5436942cd86e2 0xf8c37083730cae 0x17ec37681710f9a 0x12c62e5893c82e3))))) (q (q (q (q (w 0x4522e4c39109e9 0xccc16045fb814a 0x1b4e1b5858c8d5b 0x14940b882ff01a9) (w 0x1f340b880d507d2 0x186c15f891e82e3 0x12ec16046e589ba 0x1ba616f84608dcf)) (q (w 0x247a3e6c3a50f31 0xc4416048bd861e 0x24960e681ba919b 0x1612286c50d0a45) (w 0xb02101c2030aca 0xea43cc45658752 0xc6437245858766 0x255620e84068dcb))) (q (q (w 0x255e27f820d09c5 0x256615e82d51141 0x25023e6c3ad0f99 0x13e429749418622) (w 0x7ec0ff854292b7 0x257e05a811892bb 0x21aa4b0c2310431 0x2ec1e7486b865e)) (q (w 0x141c2774963871e 0xe4407d840892cb 0xd3e1a7883492cf 0x166241ac38f079d) (w 0x162410b4969816a 0x25ae171834a8b13 0x1192488c1811221 0x9fa4b6c18105c6)))) (q (q (q (w 0x25be16f83d1012a 0x25c623083010f35 0x22f24b9c3730781 0x254c3eb48bd882e) (w 0x247a0b8c1710dbe 0x1b7e43c83e3082e 0x254e1c582d50799 0x21e24bac54b04e5)) (q (w 0xebc2874977869a 0x25ee06b83f692f3 0x13124bec4430f35 0x5324bfc51102be) (w 0xf424c0c023012a 0x15d40d7498385c2 0x3a435949858a7a 0xc641c8840881d3))) (q (q (w 0x26261338704930f 0x14c24c5c4430951 0xe943d8498d8522 0x263e43a82e107a2) (w 0x11d623984750f9d 0x216a074c0eb01d1 0x3742a040eb8a8e 0x8dc297454781b2)) (q (w 0x7bc29e49918526 0x1ee44a7499383d6 0x37c29f47b98516 0x107c160499581b6) (w 0x7bc0aa49978842 0xe94277499983d6 0xa8c34a499b875e 0x267e0538658933b))))))))) (q (q (q (q (q (q (q (q (w 0x266a4d0c2a30db1 0xcd425349a38886 0x218e1d68862934b 0x269e20380990801) (w 0x118a4d4c3e7111d 0x110c37749ab82ee 0xc0416046ef9176 0x110c4d18947135b)) (q (w 0x1acc3da85c8935f 0x87c28484f09363 0x1f163e288c69367 0x26d60698429022d) (w 0x138a4dbc2910ce1 0xae429149b98426 0x26041e842b98a4a 0x76424b4981879a))) (q (q (w 0x1e4c2f684cd08b2 0x6943d349bb901e 0x13e410347a790b6 0x26f60498150840f) (w 0x102420383a70d59 0x26fe11e82288d5b 0x13d24e0c4f509de 0x8f427a49c38716)) (q (w 0x20624e2c38b09de 0x8a427a49c7837e 0x21da4e4c38b138a 0x3ac4a7487790e2) (w 0x6540c140eb8402 0x198a0c1c46108ce 0x4e415649cb84b2 0xe941e849cd8512)))) (q (q (q (w 0x126a4e7c2e110ea 0x21bc43b49d18872 0x2494250486f879e 0xb7c23349258952) (w 0x20a60d2882893a7 0x27561a582f70d59 0x60a4ebc2d90581 0x59c40c49d985be)) (q (w 0x10ec27049db82da 0xc0c25584a693bb 0x27862ba853c93bf 0x77a272c60109c9) (w 0x1eec46849e38b06 0x20623ddc2df10be 0x1ada4f2c2b50896 0xbec1e849e78516))) (q (q (w 0x74c02449e98602 0x27a42924049839a 0x7c010846693d3 0xf3c16c8876803f) (w 0xb641e8402187a6 0x27ae0f9894e90ef 0x192437588290ec9 0xe9c1ca46eb8e2a)) (q (w 0x58e0b181de872b 0x82e105828f04dd 0x272a147c41f0fad 0xa8437c4829884a) (w 0x20a621287c31052 0x10da373c2fd0dcd 0xc7417549cb92ee 0x26b429049ed8006))))) (q (q (q (q (w 0xcc425449ad9336 0xcd431243318946 0x1a43174625935a 0x15c31e49ad80b6) (w 0x20324d6c9ad0d36 0x2d41e049ef80d2 0x27ce189886093e3 0x1c2434d80d10cf9)) (q (w 0x1a9c068868893eb 0x12f425149f78e2a 0xc173818293f3 0x189429149fb8646) (w 0x27f60fa84cc8c4b 0xa2c422c8450a65 0x28061d3839693ff 0x34003800b0b6d))) (q (q (w 0x135419a84c29407 0x281622184668987 0xe4a503c44308c5 0x176c0b04a09874e) (w 0xc1c19f41618a86 0x283618383429417 0x1cda1c1c3830581 0x22542114a0f89f2)) (q (w 0x10ec37e4a11886e 0x204627b88109427 0x285615d82bd0845 0x12b43524a17912e) (w 0xf3c48180c29433 0x286e09d86508187 0x28761b083650581 0x242a50fc1cd1405)))) (q (q (q (w 0x242e29085230602 0x7d4510c46b0999 0x289617b84609447 0x1942513c47b09a9) (w 0x28ae34a8a2984b2 0x125a516c04501fd 0xfe2517c8e10bd6 0x3d42024a31860e)) (q (w 0x228400282e89467 0x127431242e9872e 0x28d60d28496893b 0x129c0dd804313e5) (w 0xf2404a83930626 0x242c160815b04a6 0x13cc22183a50916 0xa7c14c851d09e2))) (q (q (w 0xe450d862e9217 0x65c0dd8187024e 0x129c245815b0332 0x7d414c86971176) (w 0x11a4353829f0d26 0x148c28382c1065a 0xbe430540399216 0x2449241978602)) (q (w 0x5de0bc81770452 0x13d428489011406 0x22ea0bcc44309de 0x280a0ccc311066a) (w 0xd64377448b8b96 0x19c4141810a8d27 0x16dc18e86929217 0x5dc23146938712)))))) (q (q (q (q (q (w 0x7344808a0308fe 0x110c45d84a90dde 0x13bc285834902ef 0x66416086270d26) (w 0x66622182e305ae 0x1a54349c8330d55 0x6ea51bc2251067 0x245251cc15b053e)) (q (w 0x11c19182bf068e 0x26da1a3c4430332 0x32c13789b78216 0x72447088fd0b2a) (w 0x8a451c8a030396 0xe14277850b076a 0xd1c18982c10c46 0x16dc17282dd0fb2))) (q (q (w 0x6642218697146e 0x9e410480470336 0xb9c00283928393 0xb941c785b68397) (w 0xb0418981ca868f 0x23a41c885b6946f 0xd1c51b82bb05ba 0x11c0e484f50c4e)) (q (w 0x7260cc8443093e 0x24ac1c8831f0b6d 0x16062c081e29257 0xb6416e892b1229) (w 0x7241988199057a 0x841734a398886 0x8600280970126 0x243c0ad89f90919)))) (q (q (q (w 0x842db82e502f6 0xc7c1c284ef0a16 0xb0431384a30332 0x110c0e483311472) (w 0x14b4208890a8043 0xed43c786130a56 0xb9c1c084ef09ee 0x109c001803b008a)) (q (w 0x188c010869f0646 0xcc42558a390582 0x1a6c22181c90946 0x142c0bb40218332) (w 0xafc313838109de 0xb9c3f381778886 0x8445d81990006 0xd1c0bb89148393))) (q (q (w 0x5de010844305ca 0x72e22181cb1229 0xafc45d84d30ddd 0x7240bb890f0396) (w 0x72601081990886 0xe14277850b02f5 0x66417387e7057e 0x8425488bb039a)) (q (w 0x5da0e5c1c90886 0x7240e588590086 0xbdc22180210952 0x12a40e6848a8043) (w 0xbe416e892b1176 0x141c0cc84430576 0x287a0bbc0210a12 0x243c19888bb0906))))) (q (q (q (q (w 0xd1c0bb82c1146e 0x142428381990886 0x9c0bc41778042 0x734501848308c6) (w 0x5e601084431176 0x24f401382250b6d 0xcb40bc41c988c6 0x142428382c10662)) (q (w 0x26da0bcc4430042 0x184c295852d0816 0x1e3c25581d303a2 0x56c0e481b10946) (w 0x23c34b848b0886 0x1f642db87b5012e 0xbe424082d905ba 0x14240bb84f502f2))) (q (q (w 0x840cc844309ee 0x23e01084430c4a 0x6d4251849d0951 0x5de2218021011e) (w 0x141c16082f91299 0x280c0da833102ee 0x84047821d0c42 0xa6c25841778886)) (q (w 0xcc416082f90902 0x141c28482291202 0x23c00480030886 0x110c31281770042) (w 0xb6449541778042 0x66425483310582 0x189c27a808f0006 0x22ea0bcc44302ee)))) (q (q (q (w 0x5e40da80471026 0xbf42e54199811e 0x280c0cc84bb0582 0x5e402381b51176) (w 0x5dc27886270a12 0x862218021011e 0x23e25d847d0581 0x23c24682bb0ddd)) (q (w 0x13c4313850902ef 0x22ec0c18a03043a 0xc02381b7036a 0x182c2218467032a) (w 0x5fc2db41798042 0x13bc27881bb0136 0x6ea0ccc5091366 0x26c10f85b702fe))) (q (q (w 0x5da0dbc4ef09e2 0x280c0cc81b70a16 0x119c0ca81cd093e 0x5e4010860b0886) (w 0x5f414c81ba82ef 0x5e40af81991066 0x666221802108ce 0x120423d80390305)) (q (w 0x13ac1c98511000a 0x280c0d881770752 0x119c30581950332 0x16da01cc4430042) (w 0x72604d81b78b7a 0xb0418989810071 0x189c28884810a3a 0x22ec0bc81c909e2))))))) (q (q (q (q (q (q (w 0x66450181b302ee 0x182c2218467032a 0x8940c140398042 0x5de23381b7000a) (w 0x6cc0bb803909e9 0x5e40cc8a030362 0x182c2218467032a 0xbfc24640398042)) (q (w 0x182c233819502ef 0x18920bcc4430042 0x182c24082c10a0e 0x110c01c83310042) (w 0xd644fd417982f2 0xec022810a8333 0x19c40cc817f0b6e 0xe1434f87c3076e))) (q (q (w 0x8ec27786970702 0x142c10e821f0472 0x23c50186230c4e 0x6540bc847d13f2) (w 0xcc4010860b08ce 0x128c25584a90606 0x189a01dc4430072 0x27e40478a030442)) (q (w 0x843058467032a 0xec22180390946 0xaf4283897c8217 0x5fe24082c082f3) (w 0x26c2778179122a 0xe419880210c16 0xee085803b0886 0x189c160848112fd)))) (q (q (q (w 0xcc4085803b09e2 0x8430580390946 0x9441e840218886 0x10ec3ca88ca8073) (w 0xaf415f83688077 0xf3417d858c8137 0xd641b389ac8217 0x24c12689be82f3)) (q (w 0x266c1c083cf09de 0x8435441998c4e 0x14841d786e68363 0x19420d9c5250986) (w 0x121c26141b78152 0x72e09485fa8393 0x74e1e682fb0a49 0x87e14c82a10d2d))) (q (q (w 0x1bd2110c4190f79 0x267c37b422980d2 0x8ee1f088628473 0x18a216ec3b91051) (w 0x10b44f842f9801a 0xed62128972868f 0xde21dbc42707dd 0x10bc44343798852)) (q (w 0x1096213861687df 0x24fa243c4290f5d 0x10b44af448b885a 0x12c60a589e4893b) (w 0x7220e9c3e503a5 0x113c3e741c982b6 0x11d622684748a3b 0x1b7a2dec14513b5))))) (q (q (q (q (w 0x1406445fb87ce 0xf944ac40c7818e 0xf9621385ba8193 0x1b22ddc2890f05) (w 0x13c2036c53b0aa2 0x3fa278c6270a22 0x24322a8c003000a 0x116230bc60b0886)) (q (w 0xc644ea46218876 0x118c48b848c8c53 0x128402381ba8dbf 0x236c23b46e78946) (w 0x128c19884c488ef 0xde43e5852e8f2b 0x1ed61b984e08f5f 0x21ca3dec3db0ca1))) (q (q (w 0x9406247cf8842 0x143e1d4850e804b 0x1c12414c1bf0355 0xecc15c486389f2) (w 0x1de03b896a910f 0x240a480c38b09dd 0xc7c2e7490b8716 0x213c29b885a8b9f)) (q (w 0x24361f180c48a6f 0x1492495c03d0b6d 0x24aa49fc2ff05fa 0x7dc317401d803a) (w 0x256e471895a9257 0x184c1fb88110a5d 0x20463d4878f0ae6 0x1a924afc2c90d35)))) (q (q (q (w 0x1492010c6a90042 0xf6428d496b92f2 0x21624b9c51d08ea 0x227a4bcc043008e) (w 0x1f443bc83a704fe 0x80440d499f8fae 0x19bc2358139052e 0x18ac44f87970c9e)) (q (w 0x1f4433583b3083e 0x199c1ac87d706b6 0x81c337481b933e 0x149432c865b06d6) (w 0x19b4150829d079a 0x102c17b82ff0ee2 0x1064327842f0ca2 0x105c43984150582))) (q (q (w 0x224c32f842b0cc2 0x1c0a742079036 0x5ac37a400d801a 0x344340481b8e62) (w 0x267e08b8487113f 0x227a4d9c47b1279 0x294330489f81c2 0x69437f49b7816a)) (q (w 0x38433849bf8de2 0x10a434d49db81ae 0x34c33c49e5884e 0x1a5c053870a93e3) (w 0x26dc11c49fb8cb6 0x280e05286668473 0x283437a4a1f82d6 0x1eac2434a0d8dfe)))))) (q (q (q (q (q (w 0x14ca3d5c05703c2 0xe2c43749e393c6 0xbec1808770946f 0x54418d810a8603) (w 0x1dc4279845f0126 0x21ac1d986231216 0x28dc42c83010582 0xc061c5840510e2)) (q (w 0x78c0ef802d138d 0x28e606881ca90d7 0x92251dc1f50559 0x8dc0aa4a3d8422) (w 0x29062288189147f 0x1ecc37f816b0ebd 0x12b451a4a4383c6 0x199c09886a2948b))) (q (q (w 0xa5c20887ae948f 0x292604983ce8f5f 0x1eaa525c2c90689 0x15c34e47ab834a) (w 0xdb6149836c949b 0x6ba527c95d0c09 0x293c2824a51805a 0x29440f14a4f846e)) (q (w 0x140c0b04a5183be 0x540ba416189f2 0x1a72529c1df03c2 0x3d44554a558472) (w 0x295e09886609157 0x294e29e856f14a5 0x269a52cc5ed092d 0x1e1c24d4a5b8632)))) (q (q (q (w 0x164e2c9881504e6 0x14823c3c0dd0a69 0xe143eb452188f6 0x12e62b384b894bb) (w 0x28ba2b3c8270ded 0xd9c31f4827895a 0x25d64ba8532945f 0x297e3ec83190f85)) (q (w 0x10dc530c41f1439 0x18fc09980ea94c7 0x12441fc4a6586b6 0x9d444744918a62) (w 0x22f615f88bc94cf 0x1cea534c0b10a69 0x1cee06580e1080e 0x24c2535c5db0879))) (q (q (w 0xf9c21b493189ee 0x158c1f74a6d911e 0x117417884788ac7 0x7cc5174a6f88b2) (w 0x1e1e06c8786945f 0x2ac5344a718a7a 0x21160d2884494d3 0x138a539c28f1395)) (q (w 0x17640aa843d09f6 0x18c02e853e89f7 0x29de0ce81de94eb 0x29e60e181c7099d) (w 0x159a53dca7502a9 0xa842b34a7d853e 0x10c4ea4a7f8d3a 0x24a2540c4a90082))))) (q (q (q (q (w 0x2a163a18a8383ea 0x2582543c1a504dd 0x2586139826f0112 0x1e0a544c43b09cd) (w 0xa8434e4a8b83ea 0x19fc2b3870b01a2 0x2a3e2f38a6e951b 0x20ac3a34a918a86)) (q (w 0x20ae15087c28e8f 0x1c2a549c069090d 0x29f43708a2f1252 0x29f4370870b150a) (w 0x2a1609e8a72945f 0x1c2c54684190e75 0x2a3643f852c8e77 0x203c25384ab099a))) (q (q (w 0x167c2d0819b0fc2 0x1d0c0fa894f0f72 0xa2c1a6887906b2 0x297c3ec87c30e76) (w 0x1b8451782a10d3a 0x159c3a3870b14fa 0xd6453287428dc3 0xa843ec869d0e82)) (q (w 0x159c38586e1145e 0x1cee53a89988dc3 0x1f622e4c2250b91 0x21e421b47478542) (w 0x295e52b8a7e945f 0x107c44746e18dc2 0x6ce0d984d494cb 0x39a10dc58b0435)))) (q (q (q (w 0x86a073c53b0aaa 0x20da10dc1490112 0x95429e45558592 0x13ac27686248b17) (w 0x8a6114869494fb 0x262641689890cb1 0x6de1dc8239036d 0x29c53fc0690231)) (q (w 0x2e005800c952b 0x1342006c8cd0941 0x5ac3ef45f98bf2 0x7cc02d857a8fbf) (w 0x193412d86368af7 0x1a24069874e919b 0x5ac2c08a4a952f 0x2a6610485e08b03))) (q (q (w 0x2a6e39680d70cf9 0x25d42a481db090d 0x38414587a91252 0x2a7e13681e0953b) (w 0xb4a4dac5491369 0x8f417c4aa185de 0xc00281009547 0x1eae0f987aa8203)) (q (w 0x5d2417c82f0ed1 0x9222b7c9930ade 0x84c2f0457d8afa 0xfe416683f6954b) (w 0xfde164845c859b 0x117639984ad0e69 0x2a9e37a825b0e71 0x2aa6109837309cd)))))))) (q (q (q (q (q (q (q (w 0x2aae07180e50a7d 0x1a9a556c16b0c41 0x34440b492b9256 0x2abe38c868d0d56) (w 0x2ac638a81a50ec9 0x18e432387a70c91 0x1c2403486969567 0x1a5c3d386a6956b)) (q (w 0x2ade053866e8f4f 0x22c255cc9f511d9 0x14c24fac65f13ea 0xc644924abb88ba) (w 0x2ae64f78ab8957b 0x18e255fc04113d9 0x45402b864101c2 0x2abc3b44ac18232))) (q (q (w 0x2b0e0798402955f 0x2282562c1770dd1 0x2b1e16f827f0752 0x181a564c2df07a1) (w 0x11ac2fc4acb928a 0x233c2cc86808bf3 0x2b3e25688e4959b 0x1d3a568c14f0951)) (q (w 0x48c00e4ad3909e 0x48e0a28a40803b 0x292a0dbc23f036d 0x109c5054a418856) (w 0x11de22684769417 0x20a20d5c1470355 0x52c0b04829828e 0x12e622784b882c3)))) (q (q (q (w 0x17fa525c42b1529 0x10bc4f745ff8292 0x158e217856293df 0x28c200ec0910039) (w 0x11440b04a31884e 0xb3621382cc82c3 0x1a8a005c1cd0015 0xf6c31541cd92be)) (q (w 0x104433c43db8c9a 0x105444744278e1a 0x2a56097862c92bf 0x1a22095c12b0ca1) (w 0x2a5256ac6a70252 0x1e5254ac12b0252 0x35c3a541d183a2 0x17dc3c64ad78d0a))) (q (q (w 0x42c445f79442 0x162656a866a8003 0xb4241cc2c31071 0xe042c645b58b6a) (w 0x219c439858c95ab 0x14742654ad98716 0x274c0ca8ac495b7 0xe2c20046e98dd2)) (q (w 0x1a9449587a6958b 0x237416047a7935a 0x19c409a862e91bb 0x1a6a095ca950256) (w 0x227c34f413593ea 0x53c3ca49f593b6 0x1f9605d87e4952b 0x1c5a56ec1f503bd))))) (q (q (q (q (w 0x3cc4aa4adf8516 0x2b8e15086a695c3 0x139a572c31905d5 0x2a22573c1490296) (w 0xc645684a8986e6 0x11401e82ea95d3 0x25c04c84f495d7 0x2bbe187840295db)) (q (w 0x2512578c0bb146d 0x2bd64158af387c6 0x2bcc21682990dc1 0x272c093818695ef) (w 0x1a5c2a881f50832 0x11ec150858f0d4e 0x604171846508d2 0x2bd414c8af7053e))) (q (q (w 0x2bce579874715e6 0x148c2c280eb0d49 0x21e41ac87d70d4e 0x5043178127117a) (w 0x1e622c2c4191396 0x6943528af594ba 0x49c0f985850f72 0x10644e581410c5e)) (q (w 0x32c34b85510b1e 0x154421686e08aa3 0x15463a3829f0542 0x16843f08a8d1375) (w 0xa5c25682ad0b3e 0x1a9c404858583ea 0x1ee635186710d4a 0x1d043a2843b0b09)))) (q (q (q (w 0x10b439f867f0e86 0xa642a845858f72 0xb6c44782b88aa3 0xf3c48583d106fe) (w 0x2bcc2a880c107c6 0xa6415081008aa3 0x10b43a041018aa2 0x22a43eb45518d4a)) (q (w 0x10cc203467f8fb2 0x19fc4048a448e83 0x7d44a7859d102a 0x211c09386a30d4e) (w 0xd642a884450fb2 0x211c10f874114be 0xd343708879085a 0x1f6414f858f0202))) (q (q (w 0xc64356467f8542 0x291425685e88e83 0x7d43a085510bd3 0x10e421686a7043e) (w 0x1b84234848108f6 0x604171846508ce 0xa7c2c781010cfe 0x19fe14c82a10fb2)) (q (w 0xb6c160832d10c1 0xf8c1e783d106fe 0x406080867f0182 0x10bc396467f9056) (w 0xa843a0c9e50d3e 0xf8c1e882e10f73 0x406080867f0182 0x167233fc2670cbd)))))) (q (q (q (q (q (w 0x99c32845938b26 0x200c4ddc42d10c3 0x279615086e10202 0x29162328469030d) (w 0x14424f2c29913c9 0x242c4e2890107ba 0x1f5a288c9e50202 0x279406089c5939e)) (q (w 0xf441bf891c951b 0x17da48ec8731206 0x1cd450784ad03ea 0x17de430842f0e66) (w 0x2186351842f0e61 0x1c222fbc3d50bed 0x1bac559873301d6 0x1e9c4d6884d085e))) (q (q (w 0x17dc44a8127143a 0x218415f81011002 0x4c432f45f78fe2 0x247414f85f68dd7) (w 0x14444f280c1151a 0x10bc39a4511888a 0xa6428845f78d4e 0x10bc32f45118542)) (q (w 0x249c48e47a78ca2 0x144628889e50182 0xb941c5844908cd 0x279428881811132) (w 0xe2c433891c88cf 0x27cc18984be8a23 0x119c2888447123a 0xa7c14c89e50182)))) (q (q (q (w 0x94c14c822c897f 0xf84447848d02ba 0x2514172846506fe 0x144425f81811132) (w 0x144f280c108ce 0x10a435141018202 0x27143a044678e96 0x4064f280c10202)) (q (w 0x144e7839710e9 0x4061508100872f 0x2a1a25fc28b0f15 0x29743f945118516) (w 0x102c02784be8f17 0x7d418d878b05d6 0x10b410f86a70b6e 0xa6414f86e10b1e))) (q (q (w 0x11142e481010aa2 0x261a175c7470542 0x2af42168153003a 0x40414c829f0dc2) (w 0x1c408080c4803b 0x404572801d0012 0x1f444d3401d85d6 0x40414c8abd02a6)) (q (w 0x12fe175829f0632 0x13140ad818504a5 0xfc20484a709da 0x12fc0398aeb157e) (w 0x2b9418c834d003a 0x763a382eb0202 0xfe1c5824d09e9 0x214c0a884170fe5))))) (q (q (q (q (w 0x13d42e48101007e 0x10bc35e403f8716 0x93442a41518b6e 0xe2c08084f5007e) (w 0x13cc0e9897e807f 0x1054160824d094e 0x54c18f89790802 0x219c4398963079e)) (q (w 0x741c5803f088a 0x10a4361401d8202 0x10a4353403f8b6e 0xf743eb41858e9e) (w 0x12fe1c087d685d7 0x13b633184290ca1 0x1f5c28382670ffd 0x1d0425f824d09e6))) (q (q (w 0x7441580bf09da 0x12fe214870c817f 0xd343eb838110a5 0x1ee400e882b017e) (w 0x10b42db401d803a 0x10b435140bf8b52 0x10b435345a98e7e 0x11ac2f446bd8e86)) (q (w 0x17a62c781f51006 0xa2c4a784190b25 0x21e442381270b0a 0x87c40481a50bd2) (w 0x1b842c781f5085a 0x1f6445e8299053e 0x1af42d487c3003a 0x7422386e50aa2)))) (q (q (q (w 0x214a2c9c7d90f86 0x171a1c1c8570706 0x277428d82c306d6 0x1dfc3cf878911f2) (w 0x11ac21d86130c32 0x14b414c89e68b53 0x17c425684f90b52 0x10022e3c1010c1e)) (q (w 0x17a61bf85d18ba2 0xae2307c3e30fae 0xf8c307841506a6 0x174c0a885c70c0e) (w 0x164c00e81010bae 0x174e18783828b8f 0x21542e9823b134d 0x171c05d838d0fca))) (q (q (w 0xe0a2e3c5930202 0x164c3a080bb069a 0x1d3421486a48ba7 0x4042e9803e8baf) (w 0x2ba40a845c78b8e 0x219c26e88548ba7 0x4042e980bb071a 0x171c2c9801d088e)) (q (w 0xa6414f89248ba7 0xfc05d83830622 0x4042e385d30e82 0xfe2c9801d088e) (w 0x1fcc2e3c37f0fad 0x23aa2e9c03f0b26 0x1f442e945a98b52 0x21cc18a84008ba7))))))) (q (q (q (q (q (q (w 0x10bc39b43158792 0x231c404843b0c1f 0x12b426585f3102a 0x1a9421787328c33) (w 0x183e30786a88d87 0x10043cf836b13b9 0x186426583030be6 0x1b0c256846b09f2)) (q (w 0xdfc2c646198c1e 0x200449f82b90dcb 0x18662fb88610c32 0x7401f8593062a) (w 0x207c3c643158ba6 0xf8c40084f913ba 0x21541b5861907aa 0x17dc2c98101062a))) (q (q (w 0x2184361801d0c1e 0x13e42d443158ba6 0x105c49f82c08b53 0x16a44008619882a) (w 0x7430783150816 0x164c43085f70d86 0x111c47b43158ba6 0xfc18a801d063e)) (q (w 0x111c18a831f0c36 0x13b218ac03f003a 0xf844ac44ed84ce 0x13b627687fe8b53) (w 0x10a435445d3862a 0x22042ee44298ea2 0x17761d483cd0586 0xf8c3cb82b9095a)))) (q (q (q (w 0x119c2eb843b0ba6 0x164c3a085a9030a 0xae600e83150852 0x12841a680490989) (w 0xae418e80411076 0x111c01f83150e82 0x1fc265401d803a 0x3e42b6403f892a)) (q (w 0x12633f87388083 0x7203fc93f06d1 0xae61ac801d8542 0x87e14c84bf043d) (w 0x1b9218ac2b90e8d 0xae43a0888f10e6 0x741af8363062a 0x10bc34b401d8542))) (q (q (w 0xe423242b98e12 0x119623e82d9062b 0x11f6461831f0801 0x10541bf87e502a2) (w 0x1f643a082c110e6 0x4041ac836306be 0x101c02184a6897f 0x133c36184ab063e)) (q (w 0x16840a8880f10b6 0x49c21a894f0fca 0xae43a087d90202 0xa7c3f881f50532) (w 0x1e9a0a8c4bf0bee 0x10dc1f1880104ce 0xc520a8c7d902a2 0x105416082d905fe))))) (q (q (q (q (w 0x1d040a88431082e 0x18fa0a8c01d0fb2 0x1af40fb892b085a 0xc5621686968573) (w 0x1c2a2c9c6e1129e 0xdfc13f4315862a 0x741a687d710e6 0x1dcc0938a448b53)) (q (w 0xa7c21b821f04a2 0x16a40c2887307a2 0xd6c00e84bf05be 0x183210fc151069a) (w 0x269c20381530956 0x203c52f84dd099e 0x164c07585a10aa2 0x1b84216862f1436))) (q (q (w 0xa7c14c8773062a 0x40410f87c30d7a 0x5441a6835b097e 0x9fc3e88a00843f) (w 0x946218801d12de 0x54412887d10f85 0xe0413f421f843e 0xd3400e87d710e6)) (q (w 0x216a128c21f02a2 0x1fd42f9858f0572 0xfc24a8469102a 0xd2425685c90872) (w 0x10042a880bf0606 0x1f441c288f10fe6 0x9443e186bd0fae 0x12fc0a8835b043e)))) (q (q (q (w 0x76150801d0202 0x7434a842f0de9 0x2fe3be88c2807f 0x40601f82590f4d) (w 0x159a0a8c30f10e5 0x174210fc01d1376 0x171c080834d10e6 0x87c40142518202)) (q (w 0x18ba15cc251043f 0x159c18a842d01d6 0x1434003430f803a 0x12c0c1820503aa) (w 0xc3c07a829b04ee 0x17cc40a84990336 0xd2423084690996 0x1fcc20284010606))) (q (q (w 0x1f5c1a6835b003a 0x1af425689cb024e 0x1e4bb85cb06b2 0x12e31f842d0c5d) (w 0x7561c388430a45 0xae44bb87d7000e 0x130412885510892 0x1e0808359069a)) (q (w 0x154409380eb0629 0xa6c2c2858e840b 0x1af4202820501ea 0x25dc1ad804b06b2) (w 0xae408089cb024e 0x1f5c0ea8251000e 0xae4128810112ee 0x1f5c15c89770db6)))))) (q (q (q (q (q (w 0x12e27680078202 0x25bc4e9895107a1 0xf8c3a0801d05be 0x10ec2ee41018f86) (w 0x12b408084670a46 0x61421485d70892 0x1d043e183e30fae 0xf8c56385228203)) (q (w 0x22220c2c7410f86 0x148c1d483cd0692 0x1f5c0808185088e 0x1f0c02583e306b2) (w 0x1742003c0070e82 0xe2c20080bf02a2 0x2952025c21f000e 0x174405f4101836e))) (q (q (w 0x148a0c2c38b07c6 0x1f5c4bb81d58a0e 0x1c02581850fb2 0x94457a87d88097) (w 0x13b2025c0070096 0x1d043e187d711de 0x186a003c04b000e 0x974103404b888e)) (q (w 0xb0401f893f1002 0x1f440038415082e 0x616276803f800e 0x148a102c8870a45) (w 0xf8c3eb82078766 0xfc3e18741030a 0xfe08f8007800e 0x3ac3784185880e)))) (q (q (q (w 0x18aa10fc6ff0c6e 0x744c442518272 0xafc1c288c284ef 0x4dc09d862c8573) (w 0xc561518006861f 0x193a20bc0b91069 0x2e41c1425184a2 0x55c54a4383800e)) (q (w 0xb7400e856682af 0xfe01f84048853 0x55a216c2010a6d 0xa74003415782a6) (w 0x119e14b884e885f 0x1bd224ac9d70ee1 0x12fe00e86f70856 0x10ae32f842b0cc1))) (q (q (w 0xb8600382e11271 0x1bfc33b88170de1 0x12fe12c84be89db 0x19e438984670e29) (w 0x118c0c981c88a1b 0xf3a0c9c9b308f6 0xe0418241c990fa 0x224a231c3e30b4a)) (q (w 0x14de00e889104b2 0x81a2a8c997086d 0xa5c327420787c6 0x17f42d182ad04b2) (w 0x7222c2c20110b6 0x148c1d48007040e 0x14dc13b83e30fae 0xdfc05f41c98852))))) (q (q (q (q (w 0x21ec49740bf911e 0x96c3b6420786c6 0xf3229bc7010853 0xcb4192458f85ee) (w 0xb0443985e8864b 0x164e3e88353069a 0x100c196894906d1 0x164c18283cf023a)) (q (w 0xf8c30c8437027e 0x61421b411d800e 0x4741bf82c1065a 0xf8c0e48619127e) (w 0xa5c216411d84ee 0x47425f842a830b 0x1c0412e866a823b 0x193c09c858486d3))) (q (q (w 0x96433544038c56 0x74216c7010857 0x9642018668897f 0x7410f8007027a) (w 0xae210fc4bf024e 0xe1401f440390f6 0xfe0e484330fae 0xfc25fc7d11395)) (q (w 0x87a01fc2770392 0x87e08e835b06b2 0x87c13b84bf0391 0x726003829d023a) (w 0x1f5a10fc463111d 0xfc08e427791de 0x12840da8812807f 0xd2422389250952)))) (q (q (w 0xc5409083d105be 0x10d41ac81c9000e 0xb742b3803f023a 0xc740254121803a) (w 0xb841d3815704fe 0x1f5c4398383086e 0x4841ac834d0392 0xb742b3803f023a)) (w 0x1d803a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1294431),(5,130304208887976),(6,8707921672962383143112),(7,657604719695413264),(14,14631256159),(15,127008760782983),(16,1040418382992457758),(18,963879732268687506),(28,972895730301067431),(29,4243233078744483151910),(31,1990751),(32,990912328437588107),(36,16644685902),(42,12322888963681947885575),(54,1582191371073917348503010435743750),(59,1040445326933483655),(63,1121528262436683920),(71,8892398125847945208020),(77,131955691208848),(95,8892384606801786233038),(97,7969961829223346978962),(99,117659959279767),(100,9187568539678377894089),(106,133604085973038),(115,1825580289944514897476308764278790),(116,6715331001493094449206),(117,508965585724637201),(128,963870386419064855),(133,8597218685024632193230),(142,1687647),(145,222109200908327),(149,86871888756769),(154,708163969013848120573620240416),(166,91819019944070),(167,94018043199622),(168,986407629835854027),(169,124804368777350),(170,14905419600110310195234),(171,1080993112984207494),(172,99515601338502),(176,4464639043075850993704),(177,1360178899908419626),(184,11677712430),(185,10847144907794660253702),(186,10847144912192706764806),(187,136355549880488),(188,132501754732559),(189,71637378225854510466957447),(191,1121524415823773900),(193,8523413684433464967302),(194,508965587939205137),(195,508963936457326624),(197,7302553858654636807934968194465862),(201,75264524655623515695136942),(203,1094503917571219657),(204,1094498968695120058),(213,247605539200129040543652315146),(214,2150183021712667094620374800023562),(215,10994736881380184383498),(216,1058472916629209118),(217,1121528813937098924),(219,86867257516055),(221,837765199746654346),(228,1917023),(229,86441664338046867269173273),(230,8486430102296889712670),(232,8855504637700055998634),(233,136903627784393),(234,136905506881749),(257,2271877479334687806636249575604240),(258,75264561576132710787383496),(259,132505849749664),(261,1414162722278776874),(267,11289668611578937106450),(268,282280554095039643588122443794),(269,282270278373146871828672757766),(271,9187573055922388975816),(272,120407261946010),(273,129758144053347),(276,7600878300365559554063),(277,1089971177462849682),(278,1089973376486105234),(284,117659958239255),(285,121510733488343),(296,85771570913304),(308,74962366992199751793229870),(314,1121529914053157077),(315,136905506873551),(319,1040450275608510671),(327,14832754845),(348,8966171583096624423118),(354,62129588469854),(358,57491443542417847953778846112267059206),(360,12027664488512367419398),(361,12027736546106405347334),(372,4908912642396202648349303235002568),(373,14564384975),(380,98968060395688),(384,1094502817254269082),(386,9187514494833246453960),(389,12175256455500821782538),(390,827043686533885362014251483206),(391,85771570913305),(402,128656686538890),(408,129207784546474),(419,12617969311018801094687),(423,16174973135),(436,131953610137712),(438,1842027227269890082),(444,1558295504352436253),(445,12470404365078758055954),(446,12470512453668838203410),(458,1089992620221554834),(459,8929206034605582499975),(474,12618090910408166268950),(475,12322906983029065572431),(493,1116971878398484496),(498,481935743771099215),(503,10551893412126692425745),(507,13208332681419566997542),(513,8966171582546465898696),(521,247616118703174372530829410332),(523,1094493471136538771),(526,121510733349021),(530,12765628834200219279389),(531,981886983817895994),(532,136355548889143),(533,16107044919),(534,16107618416),(535,1531999),(542,194620672491619),(543,194621209395299),(544,10551929453568162258970),(546,15705358563),(547,16242229475),(548,16242262243),(558,1080992567254687822),(562,8892371093803612315831),(563,1711429987989159965),(570,299615645683329272013247643682),(571,297137347494716228791800496162),(572,13282196226605859799080),(574,8117553796213143863435),(579,10551947470165694996494),(580,279806791112572900514021892156),(581,12618090908207934595091),(584,7708172336237054321208571025776666),(586,73450766923757856256327884),(590,10551929453568162258958),(594,1058470171810365610),(600,29922832695026112912244742),(602,202317723664461),(604,277331515939561726010775109666),(607,136903896195232),(609,1085496168627437740),(622,8855495625552529318092),(626,1878064824006098994),(630,777497073694674804761036185626),(632,1117026313418735794),(637,549957784193497929607120731413282958934050),(642,13724918087124272185396),(646,114856808354489730037678138),(647,134706416476340),(648,1414189110826254383),(654,279807395206457740615961870370),(656,136905574195431),(665,3539038),(666,14351864145614343323654),(667,136355549462640),(668,14499438098204019736582),(669,14647012050793696149510),(670,14315123789751604543522),(671,14942159955973048975366),(672,15089733908562725388294),(673,15089887040847405711394),(674,3449143),(675,123615100291544634567647238),(676,3514655),(677,3547451),(678,968389382498762887),(680,118760678883485),(682,108202661326189092844003375),(684,3383583),(686,2810143),(688,14315123807345938333762),(689,355801964828901393),(690,134704336044232),(691,14362787926),(692,3187043),(693,3187015),(694,990912328437547147),(695,16949685320931284633034605010952142854),(697,3514715),(698,3186987),(701,2914855805465093472273),(702,16624574905800796888285198),(703,2482270),(704,255044061059638563850640809998),(705,3547439),(707,3186995),(708,1080950782457413665),(709,14315123791400871985186),(710,8486475169637500305608),(711,118761685926089),(712,3547447),(714,3416379),(715,2842939),(716,10551947470165694996502),(717,80273610948675),(721,3547457),(723,2028448957264014187361744988487686),(725,14942313105852063088706),(726,15052993570294320398402),(727,3318087),(729,3318091),(730,15052930516600733884422),(731,711649014735487006),(733,423370803787333661),(734,2089335797133173826439968242941962),(736,3187027),(738,229255959773244),(740,1094498968963309715),(741,136904701575337),(743,1058466323049701515),(746,118761684885527),(751,1080982672120594589),(752,423371354281492506),(757,3416427),(758,3481963),(759,8929264583050610270409),(760,1080944184179867760),(764,544997684231782448),(765,1121529362820833482),(767,2028404386284037923462673126735878),(768,3416435),(769,3449203),(771,1116972981198831736),(773,1094503917638443206),(776,1657391190910001255),(778,1950088878576943126),(779,73450914556265487358607560),(781,1080993118353596618),(782,2170465435547780508135207559380998),(783,2028466290842674116885172300431366),(784,13208386729564038815782),(785,133605831188693),(786,1121530463943221474),(787,133605831123122),(788,1058466322848104590),(793,122408203798455938494070850),(794,522480785271013458),(810,80273610948632),(826,108208048433055081739894822),(831,13825417294),(840,62129588387888),(841,136350045495326),(854,120410080870554),(855,14228742344),(857,819735405792378934),(859,837749804301860922),(860,1414180314733232157),(863,3481935),(867,202317723697169),(869,522479686430556254),(871,508966135547691040),(873,8486475169637231820883),(875,172627285393434),(879,9150666051479267508390),(880,14362820694),(883,8707921672960638042284),(884,9150666051479267893455),(885,113254932422687),(887,8966198612941531087050),(925,2028404384168196360188290884845583),(952,1094495120471548102),(954,196819561537603),(955,196819561537571),(956,1810649),(957,113813011112078),(960,2629919),(961,51681073430560),(962,157783945510944),(963,117570471193471488694116358),(966,13872496542763753201752),(967,3383390),(968,4464634545523806421080),(969,3481959),(970,1080993118353195178),(971,16712106199),(972,1058466873409683663),(973,9150666051479267770566),(974,14564360395),(976,14228775057),(977,3547423),(978,11142297321521979711530),(980,3506270),(981,32342123247850964247633937),(982,1080949679992578107),(983,522467590057222173),(984,977397681265098894),(985,11142315338119512449038),(986,13651113095330339184727),(987,14430052502),(989,1040449725315334286),(990,711635267551420446),(991,3514703),(992,3121473),(994,109416789780668749611425866),(995,3383643),(996,2580767),(997,3121499),(998,1058466323519676623),(999,121510599254173),(1000,14832853199),(1001,3440734),(1002,3481903),(1003,1736911),(1005,777500098112323837167787278395),(1006,3449175),(1007,3800452647788931833870),(1008,3416445),(1009,990912324880752787),(1010,986407080079843475),(1011,15906537672),(1012,1094504467595583658),(1013,3416411),(1014,2744607),(1015,12507189738243388162054),(1017,990912328639307915),(1019,51680267993117),(1020,1035930179346415677),(1021,1080993118353457354),(1022,128653330300989),(1026,12766097270135124099163),(1027,8633787858466026315806),(1029,232747236229651964539936358414),(1030,423355959239426062),(1031,3481969),(1032,73448811005867911578877978),(1035,11585037195888474431514),(1036,2028404384168011861222355525255174),(1037,8486430115490425069607),(1038,1116979576859156510),(1040,11142315338119445266446),(1041,136355146186807),(1042,175925081931805),(1043,508965588342390826),(1044,247606446115881703097323814922),(1046,2031671),(1047,9150639005139001606187),(1048,133605361377485),(1049,136351656951838),(1051,13208332681418425950255),(1052,118761684787223),(1053,129207784136843),(1054,1058466322848465038),(1055,990912328639144083),(1056,11585073225236054728730),(1058,3948026603128125538351),(1060,1058466323049865370),(1061,131953073455153),(1062,131951059410991),(1063,1711429987989159996),(1064,932356186828955783),(1068,1094495120404332698),(1069,202317723689008),(1070,3449191),(1071,1040449725315760270),(1073,1116992770998689846),(1074,1711431637659377756),(1075,129207314825421),(1076,990910675881787536),(1077,3367548648892260790728930442054176270729756678),(1078,995413729243398294),(1079,986406529988247702),(1080,120410617782426),(1081,14564384972),(1082,968389382498336903),(1083,1040450275608436886),(1084,16711885004),(1085,14832853192),(1086,120960775872663),(1087,136903694131305),(1089,1914089222441615402),(1090,990909030171140247),(1093,8486470664938361307336),(1094,226506979508272),(1095,1974484),(1098,14497194144),(1099,14765596832),(1101,16617195862012337906097615151594356742),(1102,2028466291749552967052931537059858),(1103,981870484633411611),(1104,8929206035155875692742),(1105,126447528566823),(1106,1094495120471548054),(1107,132506990485680),(1108,1094498968963555482),(1109,8670960626971927077021),(1110,6715263390866586460175),(1111,6715398548333900587023),(1112,10551929440923711389721),(1113,1094498968359362743),(1114,2842911),(1115,9150679564477508780242),(1116,423388948615282714),(1117,1094504467595583690),(1118,1089991520709894349),(1119,1099011915513651410),(1120,136903627784342),(1121,8634067138824709456076),(1122,10551929440373620023313),(1123,1630365194696540234),(1124,1058466873409249419),(1125,3473502),(1126,136351656837136),(1127,86441664356061815668711446),(1128,1040449725517127830),(1129,1657391190910009385),(1130,1085496717980950733),(1131,1630361895557636173),(1132,1085494518957400233),(1133,13318999609771288756258),(1134,8523368657785053659340),(1135,3468397745861227175958),(1136,3407966),(1137,3121246),(1138,63778922938460),(1139,226507180834876),(1140,8707921672962785788108),(1142,423355959239458838),(1143,136905506873557),(1144,1058466323251216591),(1145,1121530463809020120),(1146,8966104026352293486731),(1148,13208413754460270772294),(1149,118211594518726),(1150,423370803921633306),(1151,3514711),(1152,1099011914909573335),(1153,118761685926023),(1154,1058470172011749515),(1155,1121529913046130869),(1156,65894353303314524758671559),(1157,1094495120471548039),(1158,9187455916698049331334),(1159,8560329705974331457736),(1160,1040455772629557383),(1161,208923651702844),(1162,1117026313418997970),(1163,127008761258150),(1164,73450951463264434129682638),(1165,1040450275608019079),(1167,8929215044004330766538),(1168,1090000317138518221),(1169,1974473),(1170,8670987639222433071242),(1171,1974477),(1172,51681006321696),(1174,7707615265032985990425249738883106),(1175,132505916858528),(1176,1666466566462398514),(1177,120960977158219),(1178,111838699131638170830815314),(1179,202317723664401),(1181,972895730502123655),(1182,8560329705972183711912),(1183,2040009),(1184,1085496717980852429),(1185,136903762043084),(1186,1040450275608289415),(1187,8560329705974532849870),(1188,136905372786904),(1189,136905372664009),(1190,136904701575369),(1191,175925820260384),(1193,8966104026902922125513),(1194,986399382491603098),(1195,1666395090622799925),(1196,8929206035155875651785),(1197,544998783139414076),(1198,15089945614031377539106),(1199,16175046875),(1200,6368958896100940945218756199923752),(1201,1094493471136735379),(1202,1121529913046376658),(1203,1094495119531794579),(1204,86441553801713007995387935),(1205,1121531013631901876),(1206,1044962121035997319),(1208,9150666051479267909830),(1209,511804786775567017320404041085301027045410),(1210,423371354281426970),(1211,16711885007),(1212,1094495120404078731),(1213,104575551798932480008347677),(1214,74962367014719950362837190),(1216,972895730300936330),(1217,972895730904776839),(1218,2150183023526277184971203076702218),(1220,2031798),(1221,1094503917571096746),(1222,1711427238203187229),(1223,968387729405624455),(1224,25502122037),(1225,14315123789751940145186),(1226,122407096840658888262115334),(1227,14832697501),(1228,14905419600110645796898),(1229,133605831155925),(1230,100067302621214),(1231,708167594684214036332414230542),(1232,100066228879406),(1233,1094503917571219669),(1234,129206375235754),(1235,120960977551507),(1236,16712081625),(1237,1044962122311000233),(1238,927828394320977935),(1239,73450914551754191149842636),(1240,601707171482019217629267410998),(1242,15827716260403152658446),(1243,117651435413527),(1244,13651113095330338922551),(1246,98416425255046),(1247,8633913996085943459883),(1248,8966135548799832473746),(1249,1094498968963571890),(1251,16616688737389691836617105506075492358),(1252,73450582456316567458594962),(1254,1441184319573041169),(1256,1630427866859126826),(1258,986402131404865678),(1259,1040449725651321031),(1260,69823804979453883109982342),(1261,711654509138894875),(1263,129204025663563),(1264,11031603344631304355874),(1265,423364756406353958),(1268,1121515068901105814),(1269,1441184319505956881),(1270,8671005660219421343883),(1271,355810211233259542),(1272,6862891406993494630427),(1274,981871590654828571),(1275,8855274911783164182555),(1276,1085496717980573866),(1277,963872585442344983),(1278,1657386792527921199),(1279,51681006338090),(1281,1035883993079472151),(1282,1094503917571063974),(1283,1094503917638443174),(1284,995415378779332754),(1285,1504261105521385542),(1286,827014676003959744623005843470),(1288,981903480250957980),(1289,8486321992267675230262),(1290,121510666248348),(1291,119860257620124),(1292,1053929181807484958),(1294,1736849),(1295,8485749997727039873047),(1296,13577348635934797389872),(1297,13577348635934797389871),(1298,127558852821193),(1299,1121528814205984944),(1300,10603651102),(1301,12215107614),(1302,7490215850328657715346),(1303,136903963279520),(1304,12765628834750780792858),(1305,990912328639144093),(1306,13355929156955920621615),(1307,1094495120403939478),(1308,86441664356074460052430873),(1309,1441214007192444960),(1310,11437247068317056942099),(1311,14905496187692254560290),(1312,1504258906229694478),(1313,747786514375139103323181146126),(1315,126454441230369),(1316,972895731106341011),(1317,86441406191725022686732313),(1318,7895918079570966880271),(1319,297140974715081604424039538722),(1320,747805852612901954708832616486),(1321,411078048925814595148352666896638757109794),(1323,14362001441),(1324,1914089222441812010),(1325,1058466873409659027),(1328,14832345233),(1329,118757994504337),(1330,16175046813),(1331,136905507086567),(1332,117570471175457090184601610),(1333,224307486441571),(1334,136905372696736),(1335,891425031574052344718489354278),(1336,16616688732437931716369072554770653190),(1337,136903090503837),(1338,122406174417886809864421391),(1339,11142099159290017587238),(1340,202317723312173),(1341,16616688715105260009099230419714457615),(1342,1121529913650340019),(1343,86441664446142054620454934),(1344,8670987648569691422859),(1345,508958438899179552),(1346,136903090495645),(1348,111829881547431942942285874),(1349,508958438966288416),(1351,1010267275345448851108805279782),(1352,487304290122605574901487157182466651111458),(1353,86441553765684210439553055),(1355,8855419025868774957083),(1356,806196014372839450),(1357,8043708243427744768027),(1358,3468397745862233817119),(1359,91276150149420264703877134),(1360,12027736552154121953286),(1361,134702188298408),(1362,4243174508307478405146),(1363,136353267761230),(1364,111829881506892948957519927),(1365,122407096840672632358789126),(1366,108203104088588605979025455),(1367,777501306705948902544131424303),(1368,8855491099955487432747),(1369,594281947880267327916027805710),(1370,7600896314764337471503),(1371,1116958684124274711),(1372,4178636939805183951088451663945750),(1373,114856808354500720858873916),(1376,5801308944721869864786460504481814),(1377,8117553796212875042955),(1378,1094495670428688586),(1380,1040450275608486038),(1381,614088082921593175562328817784),(1382,708167594684214036332414230550),(1383,522479686363365468),(1384,8670987639219748421766),(1385,114856808282388700995469372),(1386,73450730016758360065032392),(1387,8486484144393913065499),(1388,73450914547251691101208776),(1389,7464206540027863899234917966741538),(1390,1360149213027319846),(1391,133053390143549),(1392,986399382491603083),(1393,131953677172766),(1395,203417369329699),(1397,8486466158036507517062),(1398,133605830647955),(1399,8117553796213210980506),(1400,8966104026351018393747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c03a82e31079 0x111c43d8041134e 0xfc00e831909ba 0xd641a681c9000e) (w 0x1e217811d06a6 0x94200ec3350941 0x4dc33c403f861e 0xcbc19040418cb6)) (q (w 0x1d6569874c8097 0x1a7c34d83e50d49 0x48612c865a823b 0x1bfc3af80690fbd) (w 0x1a020dac0070d4a 0x1a1a0e4c69f025a 0x4c43274251825a 0x28c4136884e85bb))) (q (q (w 0x17b42b986130932 0x12b446587a90f1e 0xa2c03a426d800e 0x14343e5842480eb) (w 0x2042170c7130cf2 0x108a187c0071532 0x246422183390c46 0x2a6c148830e862b)) (q (w 0x102c3968a650cfa 0x17ac4e889c08643 0x6941f288e106d6 0xcbe003826b060e) (w 0x1a1c19cc0d7061d 0xa841518171065e 0xcbe145840b000e 0x1be21c1c3670c81)))) (q (q (q (w 0x1d4c150842f84b6 0xc8420b821f065e 0x2842190ca65142a 0xc542c683a70866) (w 0xc845328a15065f 0x11ec36987ae8643 0x124291852509ee 0x105e396869b0cfa)) (q (w 0x102c14589db061d 0x10bc3a944338642 0x205c3e4899e886b 0x118e003889f00d2) (w 0x5c414f821f0869 0x1d34340812d08c6 0x285420b84330d3e 0x285419780070642))) (q (q (w 0x384145830e8643 0xc865328320865f 0x79220bc0071251 0x10ce003816b0afe) (w 0x9b2231c28b1575 0xa844c4426d860e 0x1a9c13686a48a1b 0x23843f084630a1a)) (q (w 0x9b600383210816 0x18aa231c0070911 0x15fe09984898262 0x9b6205832f04d9) (w 0xcbe4cb82ed1259 0x102c13688e300e9 0xce203ac0070642 0xcbc33e426d8522))))) (q (q (q (q (w 0x102c470826d0fc2 0xa2c35d871b0e5e 0xcbe39a8739000e 0x38435382a106d1) (w 0xc84205828b061e 0x19dc0b784b08673 0xb1c150845708b6 0x38c4ed84b70a06)) (q (w 0x14bc496846b01ca 0x994342830f0a62 0x1a0c339867b0516 0x9b403a832f062a) (w 0x217447087e10816 0x1c19c83210fa6 0x265c176851c81c7 0x23e2072c7210d8a))) (q (q (w 0x150c16385db087e 0x11ac3bb8775125a 0x113c205826501ca 0x140c2808919096e) (w 0x102c298852f0956 0x23843f0848f09ae 0x39600387d310ba 0x1c45b88050ddd)) (q (w 0xcbc14580e486d3 0x38c19c832100ea 0x6445558a3e81c7 0xd94326893700aa) (w 0x14bc1b484b70ec6 0x107c210830f0a62 0x1db434689970516 0x38c36a87290eba)))) (q (q (q (w 0x1fac3f087bf0be6 0x23843d4878f04da 0xc8403a832f0816 0x93c2784055800e) (w 0x131448b83d102be 0x38e48c844305b2 0x1d2c2d982c70619 0x12dc281891902aa)) (q (w 0x14c429782b70956 0x1f843df8265125a 0x123c20588e10f52 0x1cb436087490e3e) (w 0x1d4c3a780070516 0x15602a832100ea 0x107c210817f0a3d 0x148c145891280eb))) (q (q (w 0xbfc28f40e58816 0x1f84072417f89ee 0x148a072c00711c2 0x39402a426d89ee) (w 0xb64274846080ab 0x1d44cb88dd0902 0x147c22f84ee80eb 0xb1e50c86a681cb)) (q (w 0x265a186c0e50799 0x10c402a430f927e 0xb7609682dc80ab 0x18f2190c307118d) (w 0x1e3a197c69b0266 0x30449d4339800e 0x10c6003878286d3 0x2622211c3330845)))))) (q (q (q (q (q (w 0xecc279886d049a 0x93621182bf074e 0x26221d9c4390641 0x4dc338445f8532) (w 0x1f1216ec2dd0ca2 0x2b3c1f285eb09ee 0x222a230c30711c2 0xc5421184e9874e)) (q (w 0x108e0038460862b 0x87e50a821f0499 0x118633e83790d35 0xc1c34383790d49) (w 0xde600383f508c2 0xb8638482e10d2d 0x18e2230c29b0546 0x1c4c33c8715030a))) (q (q (w 0x1bd20c2c13f053a 0x10b2280c65f04b2 0xc32281c2971476 0xde4297836b09ee) (w 0x16742cf87c70fc2 0x193a186c2970a06 0xa64186867704b2 0x118406a818505c2)) (q (w 0x87c50a80550816 0xb8612683e3024e 0x119c06a87c11475 0x1d343a7829b052e) (w 0xb8406ac70d0d02 0x87c50a80550816 0x1c47042e1824e 0xde4230c7eb061b)))) (q (q (q (w 0x354182836b030a 0x154205812705c2 0x284410f824d142a 0xc5412683e311de) (w 0x5ac31b40d5942a 0x292406141858c8a 0x93614d870c843f 0x1c4a170ca6501a9)) (q (w 0xa6c182c70907ca 0x234c0b043158816 0x17b430983210a56 0xa542e687c7101e) (w 0x12b4183846307ea 0x1f3c46e4161800e 0xdac190c41f0842 0x1c4c38a871902c2))) (q (q (w 0x586229840b0e12 0x1cd41bcc1f50d21 0x1bfa231c0070e66 0xf94233c76904b6) (w 0xdac205817108c6 0xa6c1908299000e 0x15406a82e102c2 0x10841f1807482c3)) (q (w 0x1d606a8161083e 0x1b8c0b0c00706f1 0x1c343a7874d0536 0x1d6170805500ea) (w 0xc52182c40b0609 0x1114311891506d6 0x1cc218ac05500ea 0x1ce422e87351446))))) (q (q (q (q (w 0x6d40fa87648643 0x17cc19083e5036b 0xc5414c81710f1e 0xdac182829d0816) (w 0x1d42228623122a 0xc16003805505c2 0x1a40fa87df0df1 0xa6c34f86e30532)) (q (w 0x1c3a5874f053a 0x154182872d0e1a 0x108a182c07505c2 0x1c5438487130816) (w 0x1c13688e4862b 0x1afc1a1426d88ba 0x4741fa80690b9a 0x87c27a411d800e))) (q (q (w 0x6d4183811d06d6 0x111414d8171053a 0x15418a83e304da 0x102c1708075060a) (w 0x15418a8299000e 0x154126811d85c2 0x1f7c034869e836b 0x1c14c86f9053a)) (q (w 0x154386872d03ea 0x1d3c0da86e30e96 0x1d61708075023a 0x47638c825b0de1) (w 0x1d20dac055053e 0x59c4f040e381c6 0x78c14a8293035e 0x1f843ea892d03c2)))) (q (q (q (w 0xa8447088cb156a 0x1c540fa80e30e22 0x258c35b802906c6 0x265c176811d06d2) (w 0x35420584210f9e 0x1c3c35a8075091e 0x1540b887190e0e 0x15622f8007036a)) (q (w 0x15602a830f01a9 0x1d63b0816b0e01 0xba206ac0071171 0x38e02a858d09d2) (w 0x6d64cb87cf0bdd 0x46208ac0070229 0x1c1df4119800e 0x45e0038116849b))) (q (q (w 0xfe208dc0070235 0x1c1fa426d800e 0xba600383c285c3 0xf02182c0070789) (w 0x1c1fd430f800e 0xc860038342862b 0xd021a1c0070689 0x1c19f4341800e)) (q (w 0xd16003880c867f 0x1fda1b4c0071015 0x1c4674379800e 0xf0600386ca877f) (w 0x1f4a1e1c0070a65 0x1c3d443c5800e 0xfe600388ca87eb 0x23b21fdc00711f9))))))) (q (q (q (q (q (q (w 0x1c0b84423800e 0x118e00389fe82e3 0xb12281c00712f5 0x1c01d42c5800e) (w 0x14ae00386348077 0x1e42299c0070b75 0x1c0e54585800e 0x164e0038a0c8397)) (q (w 0x256a2cfc00711c9 0x1c2f045a1800e 0x16a600388108b4b 0x209a2d9c0071471) (w 0x1c24845bb800e 0x171e00388448923 0x2a0a2e6c0070d21 0x1c4f145d1800e))) (q (q (w 0x175e00387de8ba7 0x25d22c0c0070b01 0x1c54e45dd800e 0x17a60038a8a8bc3) (w 0x2b322f7c0071549 0x1c56045f7800e 0x18360038ab88bfb 0x237a2fcc0070bf1)) (q (w 0x1c53f460f800e 0x148423d896a800f 0x18664da83f48a43 0x5c231ac0a70cd9) (w 0x19ee0348661853e 0xba2071c87b01c5 0x40434a468191fe 0xa8c0b841018472)))) (q (q (q (w 0x15762ae83048d23 0x134e1af84d311d1 0x27c2281c5970a05 0x18fa2cbc1150b32) (w 0x16408c463f949a 0x1af602b81188d6f 0xc52361c8390685 0x10640da45d58baa)) (q (w 0x1b2e51d8660836b 0x2734369c781022d 0x3044c146db81a2 0x148c24285648dc7) (w 0x1a41a144858a4a 0x1b9606881168acb 0x1bde00180090189 0xe761ce808b0b4d))) (q (q (w 0x271a0efc18903bd 0x20c01880190312 0x46408b81e303c2 0x169e11a87a30b06) (w 0xab20efc1df14a5 0x5522d3c5a30b4e 0x6740d1853f04aa 0x78c0f0816502d2)) (q (w 0x1e8c1e1470b8b06 0xce4309892c8e7f 0x1f8418647418516 0x1d36133876e8e8f) (w 0x1a2c09d8a610c95 0x1d323b9c66d026e 0x49c3b9843710f2 0x19b409d864b06c2))))) (q (q (q (q (w 0x1dce0d283fa8e9b 0x19b23bec2971475 0x1fac18a477f814a 0x1e261b980d48f07) (w 0x1da23c5c3730629 0x22d418a478f8876 0x16fc3d181168f23 0x1e7e14f87008b7f)) (q (w 0x9223d3c1311495 0x16fc19047a98426 0x1ebe02b81168b7f 0x290c38885d70de1) (w 0x1f061b983048f73 0x1c323e1c3390b39 0x23a22cbc5f70b2e 0x243a2fbc4a1065a))) (q (q (w 0x203c1fc47c5944a 0x1f2e053865e8f8f 0xc123e7c1311161 0x4b433e47d391fe) (w 0x46c1de83408fb3 0x139418643bd8f7e 0x1f7e034811a89cb 0xc5408d833d0609)) (q (w 0x1fc614d8170867b 0x4523fac88307f1 0x2640ac47818f02 0x1fde2f683f882b3) (w 0x1ffe256833911cd 0x22aa400c7bf07e9 0x21741e24803883a 0x1fd618387f4900b)))) (q (q (q (w 0x9ee275827b0809 0x14c2275c3030641 0x68440c48098e8e 0x45c139802d0026) (w 0x16541fa85490846 0x20041db480b861a 0xb2434083f4876f 0x202614588088d03)) (q (w 0x10122cfc4f90b3d 0x19aa406c401145a 0x3042f848118262 0x1fdc24d40bb8176) (w 0x1fde12d87188937 0x1c0c354874d0939 0x1d3c07087149027 0x205e19584b8902b))) (q (q (w 0xfea30ac6150785 0x3842ea48198426 0xd743b545d58b32 0xc141cd837c903f) (w 0x964336482785d2 0x20d6150882b8e06 0x27bc31a83e30e89 0x18d641a86a90e9a)) (q (w 0x1bb4415c29f1055 0x141231ac6351073 0xa2c404852d0742 0x10c2282c3390c26) (w 0x162a41ec74d15be 0x1104032858b8f0e 0x1b443ad87271026 0x1c0c41a86a90e9a)))))) (q (q (q (q (q (w 0x9c414281549027 0x2c402f85ff0a7e 0x1e8c21181170156 0x1d42421c3c30a96) (w 0x1aa406580e10c52 0x7d441c4845906a 0x1cfc2434839907a 0x264c1428960907b)) (q (w 0x7ac0f780190f0e 0x1ecc1a281e5022e 0x152c3d18583034a 0x20e440f48478786) (w 0x211e11f8846903f 0x214e0b882a500ae 0x95c1438a71022d 0x10c43d180b104aa))) (q (q (w 0x14f242ac3c3068a 0x44c5348271050a 0xa142c58422850b 0xa161e1854b0bfe) (w 0x1c9c3b3882b10a5 0x1aa43a686d10eb6 0x207c3258717106a 0x1a2c1aa89548b17)) (q (w 0x1d4406580d10632 0x1aa43a68487022e 0xd562ce8559106a 0x45414f877f0e05) (w 0x13c02b88450dda 0x1d342ce855906aa 0x45a1aac8350d52 0x27ac0b844878e7e)))) (q (q (q (w 0xd5441587170e9a 0x1c5c40f864b0b16 0x1d121aac8390ed6 0x205a2c5c9690baa) (w 0x13dc296852f038a 0x96c3b786350a46 0x184c4a7818d04aa 0xa2c3a686d10b3a)) (q (w 0x1cdc14f87030672 0x13ac4aa45d5891e 0x32c068868b1246 0x1efc54981170ea2) (w 0x1a41e183f50f46 0x1aa43a685d502e2 0x175639b876b106a 0x75c03488470549))) (q (q (w 0x1d441bf88c28c6b 0x204c421874501c2 0x1d34368875b0e4e 0x1e8c39b88350d52) (w 0x192e15f87030786 0x126406589330ea1 0x6f40e282730fea 0x17ac1e1854b0386)) (q (w 0x6343254499861a 0x192e3b387370932 0x95c02f80650509 0x16741568855050e) (w 0x106c34547f58672 0x1a2e07080d10ea2 0x110404e83cf0e89 0x192c1d3868b022a))))) (q (q (q (q (w 0x1c0c3fa83c30f46 0x1d3441a86a90e6e 0x192e393875b0da2 0x1aa43fa818d1085) (w 0x1d6c368874d106a 0xcb4203468b8e4e 0x1a2c06580e10ea2 0x1aa43fa83330932)) (q (w 0x1d6c368874d106a 0x1dfc2cc43338e4e 0xeb41d288c30ea2 0x1c0c1e187a30c96) (w 0xeb63a688350d52 0x1aa43a683070b15 0x12143b74499906a 0x12643a888c304b6))) (q (q (w 0xccc1d682c105fa 0x1bb414f87030ed6 0x1d3441a86a90c6a 0x15cc393875b0da2) (w 0x1d9c1e187a307ea 0xd5439b88390baa 0x102c40442fd8e2e 0xb0445384ab05fa)) (q (w 0x1fd40f48333075a 0x18d4376829f0e06 0xd5439b85d50ece 0x1d6c39388390ed6) (w 0x20d4354874d0da2 0x1b4c15642fd8e2e 0xd5618c8a808667 0x1dea1d6c0910fc5)))) (q (q (q (w 0x4f444b44858632 0x162e03483408933 0xfba2eac1330d79 0x216a31ac2010f0a) (w 0x504517464b83ea 0x1f02345c99706c2 0xcb44d246bd8592 0x1b4e0fa87348da3)) (q (w 0x148a18bc317094d 0x1fb42c546ed921a 0x1a43514717800e 0x1cde3eb86f48e4f) (w 0x53a265c2f10995 0xc575414f812e 0xcb6196834a8e8b 0xf6e02b83db0c7d))) (q (q (w 0x19a231fc6eb0d35 0x4c4334474d84b2 0xe441c580c48ea3 0x11f63f9847c8ecf) (w 0x6b2274c2bd09d1 0x4b436d41ad828e 0xf6e08683da8db7 0x14821cec2b30739)) (q (w 0xd64269452182be 0x15c0f9833289a7 0x1dae3bd87e68667 0x14ba3b7c303067d) (w 0x2004520477f8e8e 0x39628380e48f0b 0x1be23f1c4bb0bed 0x1c623f6c663014a)))))))) (q (q (q (q (q (q (q (w 0x1c223f9c65b04ce 0x204e34d872d01c2 0xe3e1c7822709e9 0x205e35380690e69) (w 0x207e14582970cf1 0xe5620383950811 0x2e250800b0951 0x23d2415c31b15c1)) (q (w 0x21e42924835863e 0x142628486249073 0x26f4048815309e9 0x240c18f83cf080a) (w 0x2a421cac50716 0x71429e45098a12 0xab40c685311322 0xc40de81ac908b))) (q (q (w 0x1aaa423c27104de 0x882429c65104ce 0xd9434540f581ea 0x28741b385de86cb) (w 0xd861ad836110e6 0x1dfa2efc2970b41 0xa5c205877f89ee 0x148a42ac9970ce2)) (q (w 0x215642988550ef2 0x160602d81f70b01 0x1c3406989db0cf1 0xa2433e4857913e) (w 0xef62a483bc90c3 0x18d2436c1a50bb9 0x4cc32046358266 0x1aa40e687c09103)))) (q (q (q (w 0x4cc2d346a98d3e 0x1d64392884d0c92 0x1e9c33547c18d9a 0xfd41de87829107) (w 0xef60348307061a 0x1aaa3c1c1f5099d 0x249c43947bd8f7a 0x2226133864e910f)) (q (w 0x95c4c98a770a79 0x184219488b84aa 0x2bc51e48918346 0x6440c484589127) (w 0x226619a8a26912f 0xd3c28387cd0a45 0x227e39f86e48f9b 0x245a453c44315d9))) (q (q (w 0x110c16c81971302 0x1f8e46a87e29157 0x6942e382410ba5 0x10ec38848b18516) (w 0x284c37f48b58e26 0x230e0d287a49173 0xd02465c5e708f1 0x15e40d743418f7e)) (q (w 0x1cfe39f811a919f 0x234e1ad83591099 0x65e4d181970581 0x134246ec0e10629) (w 0x15c2d347c78f8e 0x1ed439e48df83e6 0x114422587490eb6 0x1d6e440869e8e7b))))) (q (q (q (q (w 0x1ed632480570d4d 0x1aae33781310d55 0x1a5a470c8df0785 0x3bc14589fb0846) (w 0x19aa471c0cb103e 0x239635388150f9e 0x152442b83650bf9 0x253a473c3f50846)) (q (w 0x5c41e185a311a6 0x239c34b48eb853e 0xa7c0b888eb13f6 0x23ae53982dc91cf) (w 0x239e47388ed824e 0x239a47ac3e30dc5 0x5c2473c8f50542 0x238c15648d391a6))) (q (q (w 0x148c1d48127080a 0x21ec43c82c1086e 0x239c14f834d11a6 0x1f0c1a988f50532) (w 0x169c12b8a7a869b 0x17a41e182950526 0x146456d48d383ea 0x13ea28cc26104ca)) (q (w 0x222434644fb8462 0x7460e884a29113 0x2b52471c0a50cdd 0xf8c473c88f06c6) (w 0x163e2c7858c91eb 0xf32075c0eb0c55 0x3964a182c101ca 0x176427e843d0a55)))) (q (q (q (w 0xc24183853f0c3e 0xc263028504860f 0x125c231895d09b6 0xfe42f684ad0416) (w 0xa2c3ff83c30a96 0xc264ae83088417 0x93439c86e90dc1 0x1efc24984d9067e)) (q (w 0x4c174433f91fe 0xc2c1bd853f0686 0x139c46383ed0116 0xbcc2368763067e) (w 0x1ca436a85ad05e2 0xfd447f87bf0eba 0xc3430083f90bda 0xa2c3ff83a1098e))) (q (q (w 0x1c640d484ad1012 0x11da0d4c5c30b72 0x6a415b88d70876 0x257440483f90bda) (w 0x55438c84ad0612 0x1d740ff86d503f6 0x84c4208449058a 0x1734105830909ae)) (q (w 0xf0c2a5875d0daa 0x1c643b484ad0516 0x14c3c341a984aa 0x29c2029c119022a) (w 0x257c536420b84be 0x1c0c14c82fc856f 0xc52162c66d04b2 0x15cc06d8423010e)))))) (q (q (q (q (q (w 0x2b419e42e987ea 0x8dc3ff42f386ea 0x1f1211bc95d06da 0x262217ec47b06b2) (w 0x4bc35b433d853e 0xf743eb865e825f 0x5c40fa85f8867f 0x199c1f1866f067a)) (q (w 0xdee447866a86eb 0x24d21f6c3dd06ea 0x11d429e83710ad2 0x16b20e3c4f9038e) (w 0x71c2cf840d06da 0x199432e8653046a 0x11cc0c883c50c06 0x11d42d584fa838f))) (q (q (w 0x14bc296840d096e 0x199432e8653038e 0x180c19c861309f2 0x71e2398191078a) (w 0xf1c270843912e1 0x71c331886706d6 0xf1430486030a36 0xf5416284f90672)) (q (w 0x114c2478873064e 0x19ac1f1866f07da 0xf1c45b41c7910e 0xf841f181c712fa) (w 0x71e44383ed07ba 0x1f6a193c3e308bd 0x1ffc1bd43718716 0x13e41b882c486f7)))) (q (q (q (w 0x19bc1ee837b09ee 0xf8443d865b07c6 0x19a419383c30a96 0xc9c32d828b038e) (w 0xb0c35f8a0a864f 0xdc6263879b07f2 0xeca1bdc3610c55 0x19ac1fc83710bda)) (q (w 0xf841938663110e 0xcfc0e3866907c6 0x71e443866b06ea 0x1942193c1f30c55) (w 0x194c093813d11c2 0x239a19fc6650cba 0xd8c071437186b2 0xece0e3835906eb))) (q (q (w 0x98421d84b90a59 0x7f4295840f0c26 0xce42d0843103f2 0x18ac1b5866309f2) (w 0xd9c2c7837f058a 0xd644478371024e 0x196c14583b3086e 0x71c329866f08be)) (q (w 0xc820fec667098e 0x194402c83ef07e2 0x49c208864f027a 0xc0c25086688767) (w 0x1fac1d982e107ca 0xfe418687a30d7e 0xdac33188f30786 0xdfc1d484470c56))))) (q (q (q (q (w 0x223c1b883670b1e 0x197c0fe81c7086e 0x7f61ac81c706ea 0xb1433784110bbd) (w 0xdd619e817085c3 0x18ac170864f067e 0x200450542e186ce 0x107c2ef864e867f)) (q (w 0x19bc170892f0816 0x7f44a482c5111e 0xeb432a42e1838e 0xdfc1e7890308fa) (w 0x71c170866310f6 0xb861af8363111e 0x19a4201833f0cc5 0xe3c061433f8cbe))) (q (q (w 0x664459862310fa 0xf34161833f0886 0xd8c1708381079e 0x71c0fe8359111e) (w 0x11a429289888187 0x195c0fa81fd8f8e 0x30c33581c70546 0x17a433042e18542)) (q (w 0x105a19fc0c30cd6 0x19621b1c2010266 0xb7406885ef067e 0xd8c31583610c9e) (w 0x1944061866b0516 0x134219fc2c505c2 0xcfc32d438f8556 0xb74099837a867f)))) (q (q (q (w 0x183a1bdc2e10ca2 0x242c48d8663013a 0xece0e38524875b 0x61c50e82010c55) (w 0x196c1d9846903aa 0x30c335833f06f6 0x22920c3c33d038e 0x2a4c0038663013a)) (q (w 0x1d9c2cc8662800f 0x197c564827f013a 0x253c2ce8559000e 0xeb40c3865703ea) (w 0xdec32d82e10ca2 0x71c061866b067e 0x61e2e8865a800f 0xdd4061866b06f6))) (q (q (w 0x3aa0eac33f04ee 0x30c33588ef143a 0x3ae1bd833f0cb6 0x19ac07586110cdd) (w 0x17cc00386670186 0x6b413940eb8672 0x9942ca81fb00be 0x105c41e828b04c2)) (q (w 0x199433785d1061a 0x197c061866b06f6 0x210c33180e103aa 0x71c19f80eb0cd2) (w 0x9de32d82e10ca2 0x287414586350c55 0x198c070827711de 0x71c07586691086))))))) (q (q (q (q (q (q (w 0xb8432880c30cd6 0x75432f833f0cb6 0x24b41d18a4e81d7 0x253c29780d10206) (w 0xbb420c864f103e 0x3ac20580e300aa 0x16742ab861303aa 0x135c1bd80070672)) (q (w 0x1974329865b067e 0x30c33581c70cca 0x1fc2003c2e10ca2 0x4542ac859d1476) (w 0x229420c809d05ba 0x1944061866b038e 0x87a071c00705c2 0xa6406a85a906d6))) (q (q (w 0xb840e380e30cc6 0x195a071c40b000e 0x6d416e829b0bd2 0x1c17080c30cd6) (w 0x149417d820481d7 0x354337836b079a 0x71c33180eb0b42 0x38c162840b0186)) (q (w 0x19bc04e89e881ab 0x19440e385a10846 0x1fc2075c2c505c2 0xb7407541038efa) (w 0x38c06a841910f6 0x1fc206ac40b05c2 0x1974329865911a6 0x19ac14c86510cca)))) (q (q (q (w 0x106432782dd019a 0x1c17086510186 0x149433740cd81aa 0x107c45082fb0b42) (w 0x198c069864f132e 0x19440e382c5019a 0x33606a840b05c2 0x10644cb835300a9)) (q (w 0x197c38b87f081c7 0xb0c16a809d0606 0x1dc4452887b10b2 0x193c16e80d30cc6) (w 0x32c00382e10ca2 0x35406680e3038e 0xa5c071864e819b 0x265416640d5819a))) (q (q (w 0x78c0b3816d02aa 0xa6c32b81f500d2 0xfd41e185730b06 0x6d44ac86670cbe) (w 0x198c17680d5058a 0xa4c3278419132e 0x194c0668297052a 0x19ac0e386650cba)) (q (w 0x1c17086510186 0x23843f840cd8816 0x356332865d0ca6 0x18ac1b081030c9d) (w 0x19441e185a301aa 0x30c335800705c2 0x3340e38437024e 0x16436186b6800f))))) (q (q (q (q (w 0x33650282c48187 0x118a06ac4ab1011 0x270c16240e38426 0x18dc02c86f481d7) (w 0x59e05280068207 0x178c53741b58202 0x75627a82c4838f 0x196a102c4030589)) (q (w 0x137c0ea41298252 0x9c213bc36b0872 0x26da146c28d041e 0xed42b3416782ce) (w 0x10c2166c3d507c6 0xb8638a87ad0b12 0xce42f98473071d 0xcf6034848685db))) (q (q (w 0x194219fc4890c5d 0xcfe19f813b0266 0xdee22184d30c2d 0x51c0a481450af9) (w 0xdcc27c852a8747 0xece07086d6875b 0xc82179c0db05e5 0x142c45f43c7913a)) (q (w 0x95442343cd916e 0x2b0a1f0c18d0426 0x18521f2c31b083a 0xfb640c821303ba) (w 0xb121f8c7e90589 0x135c116438b8716 0x87610e82c4845b 0xb12201c4ef0589)))) (q (q (q (w 0x110c162440d89e6 0x110e26b8448881f 0xb12115c4d70455 0xe1416243818702) (w 0xe261c482c4870b 0xb121c8c3910589 0x89c16244498a0e 0x89611282c4844f)) (q (w 0x111a22fc8590589 0x22cc162444789ae 0x11d645482c488e7 0xb1223bc9150589) (w 0x22dc162447d9062 0x9d613a82c48913 0xb12249c60b0589 0x188c162426984d2))) (q (q (w 0x134631382c48943 0xb1226cc8bb0589 0x135c48f44df8ee2 0x13ce4b382c489df) (w 0xb1227ac4d71241 0x266c16244fb92fa 0x141e4a982c48a0b 0x322285c4d70bf5)) (q (w 0x272416240c989ae 0x15f631282c48aaf 0xb122c7c6ef0589 0x26bc16245999362) (w 0x13c627882c48b3f 0xb122d4c6170589 0x240416245ab9216 0x6660cc82c48b87)))))) (q (q (q (q (q (w 0xb122ecc9c10589 0xc0416245df92f2 0x17e651b82c48603 0x22f22fdc9070589) (w 0x262c162460589ae 0x184656c82c48c17 0xe5a2e4c5c90589 0x2bc4162439789ae)) (q (w 0x185e57682c48c2b 0xb1202ac0550589 0x2b1416242b98572 0x125624a82c48c3f) (w 0x1482311ca7d0589 0x135c287452189ae 0x189650382c48a1f 0xb1213dc27b0589))) (q (q (w 0x2594162462794ce 0xe5626b83948c6b 0xb1232bc8430589 0x1f34162466d906a) (w 0x1aa626b86a88d87 0xb12284c5090589 0x229c16246d79156 0x65e0cb82c48ddf)) (q (w 0x1cf2072c0e50589 0x23d416244d789ae 0x1cf645282c48e07 0xb121b8c3710589) (w 0xf34162437b86f6 0xf363d68714858b 0x1044148849104e5 0x140c35c40d781ae)))) (q (q (q (w 0xfe421d8a588923 0x1c4c01d87108a07 0x1c4455686f08d73 0x84c3b947678e26) (w 0x10041d284ee8ee3 0x8041af870089df 0x287409b863706f2 0x21e41f386590cee)) (q (w 0x144c4c443799312 0x32c57786f48ee7 0x1a2c31b88c5025e 0xed418786f906d6) (w 0x19641fa854911fe 0xfa42b382390842 0x1dcc38283e310f2 0x4be34a837907aa))) (q (q (w 0x3be09e80ef0441 0x73c01b807d0099 0x1360828107024a 0xc0c44d88510de9) (w 0x13406580e90f16 0xb0c00d809d0142 0x23fc2b9824d061e 0xec42b383f506e6)) (q (w 0x1bec15f839907ba 0x1be432c83d50d62 0x4bc1bc813d01de 0x66c36889be809b) (w 0xa8c0b8813b0af6 0x2863ee83c480fb 0x1f432c40e9876a 0x287431b84990582))))) (q (q (q (q (w 0x3b402687d70dea 0x1bc4145812f06f2 0x3b6097837901da 0x42414e828300f9) (w 0xcdc31b86f501da 0x1341608a1d0fae 0xde4097813d0932 0x19da026c7790cb2)) (q (w 0x262203ec659026e 0x1f603e80ed86ca 0x196403e813b0c6d 0x41e49f855080fb) (w 0x265c3f0817f10c9 0x216c21b85f50816 0x4be08083448213 0x1b620e7c14114c5))) (q (q (w 0x16c02c8337933a 0xe66065848686f3 0x164a02dc05b1341 0x16c3c286fd09b2) (w 0x1cdc2b383f50f7e 0xf9c4bb879d066a 0x3b431b83e310f2 0x16e07786f91312)) (q (w 0x1bfc08481f71341 0x1c04076863709b2 0x16c09e843714ca 0xde43c241099312) (w 0x163c260810883ef 0x159c0fb86fd112a 0x107c39b828f00aa 0x3bc02d843714ca)))) (q (q (q (w 0x42609e80ed0c6e 0x1bf408484930095 0x1cdc02a856703ee 0x107c14782ff05ee) (w 0x3bc02d8437132e 0x12e09e80ed0c6e 0x2624025804d020d 0xa3c21b404b827a)) (q (w 0x1adc061810080ab 0x1a5403e80ed0c6e 0x1efc2a486f5009a 0x7f202dc04b07ea) (w 0xd6c31b804d0402 0x16e02d83590e02 0x18dc02583630d29 0x30e378870101da))) (q (q (w 0x3b4081807d025d 0xdc2077c04b0d2a 0x3bc1f1888f04ea 0x30c1ac80c300b6) (w 0xa6c49e40c39312 0xa6c47086d881df 0x30c37986b10df6 0x1a54076863700fa)) (q (w 0x904271404b8096 0x40e12c86668187 0x41e09680d30679 0x5c4084c3ed0e7d) (w 0x7de150807c825f 0x14f40b281f103c5 0x17e20b2c11114d2 0x155c07586170126))))))))) (q (q (q (q (q (q (q (q (w 0x21c441c84768127 0x11141c5830108ea 0xe2c1f1847683fb 0x9ec2e142758a0a) (w 0x7f213dc09301d6 0x16ac24a86b30b9e 0x89c1c588711286 0x16aa0fec09301d6)) (q (w 0x24c07e859904ea 0x12840fe8476844f 0x7f613d82270716 0xb6c17286110889) (w 0x7f41c583d310ea 0x2f42118694844f 0x32c113809d00fa 0x1e7205ec38b080a))) (q (q (w 0x25c39e840d075e 0x11405e86b30122 0x1161c5861f080a 0x141c43d40978476) (w 0x263205ec097008a 0xefc255855b0fc2 0x1bc434a8677094e 0x173c07c866d0bbe)) (q (w 0x1f41ff80910d66 0x2742d580450816 0x2461c580970e7a 0xefc14885c50ab5) (w 0x1c5c36c829b0de2 0x1a5427b804b0cee 0x54c4de80b9081a 0x24422f8303063e)))) (q (q (q (w 0x102c0fe838b00fa 0x137c16185ab008a 0x1bd404b873d013a 0xb6443d4091817a) (w 0x25c26f81fd088a 0x11611c8091008a 0x2461b783a10a55 0x139204bc6030789)) (q (w 0x1d1c42740b986e6 0x7f62568502817b 0x28ca113c1c1035d 0x174433042758832) (w 0x16dc1a687bc84f7 0xa3c050830e851f 0x2541b5809d0dee 0x1bb4429428f8d3a))) (q (q (w 0xf2437187d70752 0xd12147c095051e 0x13c03786550262 0x1b8c04a809d0696) (w 0x2741a242db8792 0x4aa19ac04f051e 0xdc19a8127020a 0xeac14782db007a)) (q (w 0x1e201bc7d7074e 0xf243718037053e 0xde1a5828f05b6 0x18e42fe80e10f21) (w 0x3c18d82990c82 0x15c1a2400f8606 0xdc19f836b001e 0x25414783c90dc6))))) (q (q (q (q (w 0x3e1ad8661013a 0x1f74187835b07b5 0xa7c0b88345078a 0x3141a682990dc2) (w 0xa3c04a836b013a 0xd6c19f400f801e 0xfd2007c00f006f 0xf2c01240798fa6)) (q (w 0x31c007c095001e 0xea43cb8988804b 0x2214012800f0fae 0x2822007c7d7074e) (w 0x25043f1402587fa 0x22c3f7837c812b 0xb2434080790736 0xd14211802b00ca))) (q (q (w 0x10c41d08a4e818b 0xd0a063c7ff017a 0xa643794105878e 0xb6e400858a851f) (w 0xac40b881a50935 0x3c5644335856a 0xdbe4a1827f84fe 0xde614583e1129d)) (q (w 0xdf615982b111b9 0xb6e15882af05b5 0xb7409983650c75 0x96432e439b8d32) (w 0xe9e0df89848743 0x195a1d4c3e304fd 0xdf21d5c50710f6 0xeac38f837d88c2)))) (q (q (q (w 0xa7c37943ab8e0e 0xa2c2d243af8742 0x101438382090196 0x1bcc207847303aa) (w 0xc4c49243b18742 0x60448b82990582 0x1bcc20785c90b36 0xe1448283bf8742)) (q (w 0x13621d8c40f0762 0xa6418f870701aa 0xec42058415077e 0x1c1a06ac3a10de6) (w 0xe8437983350532 0x35606a8723066b 0x352147c3a1051d 0x3561d086f3053e))) (q (q (w 0x23e21d8c2a10d31 0x1c8415a82af100a 0x1c1c1cd8416877f 0x1b740fa82990542) (w 0x3541d783bf0e52 0x197206ac3a10de6 0xacc1578079014e 0xe8437982a10d32)) (q (w 0x27438b871a8737 0x81c39e83ab024e 0x1c741c5886710e6 0xa6415086990736) (w 0xac415780d50e4a 0xebc36e83a10de6 0x1c8c1d7833481ab 0xe1431a40d581aa)))))) (q (q (q (q (q (w 0xa841be8698840f 0xa3c38383a10de6 0xec206ac0d50e3e 0xe84379828f85b6) (w 0x9fc1ee87b08563 0x99c32e42db85be 0x1c7413f83e30e52 0x1b74158871b0736)) (q (w 0x1ca41f1851e8563 0x11a41ac872511f2 0xf1427b885d0eea 0xacc15a82af0a56) (w 0xcd6158872101aa 0xe84379828f0db9 0x1ca2147c3350e36 0xf5428a84690a3e))) (q (q (w 0x13dc42e824d0eea 0xfd429583c511fe 0x35415982b5055e 0xa3c38e82b10e42) (w 0x3561d086f3053e 0xc8c3eb844902ed 0x2c1f88331097a 0x176411e827905f2)) (q (w 0x124c0ca840303aa 0x60420780050006 0x134c27d423d819a 0x103c15e84d10c46) (w 0xd7c27d424d8926 0x9341c986d70582 0xe0018005047a 0x120428484490d5d)))) (q (q (q (w 0x65420780030afa 0xb02001c0cd0926 0x79c0cc833105fe 0x60c24980cd0536) (w 0x18d2002c003081e 0x1f5c26981770712 0x8f60ca814d0646 0x242ec824d0725)) (q (w 0x79c3058331047a 0x60c24980cd0536 0x160028003081e 0x334207824b03a9) (w 0x103c12584d08307 0xe4a0eac005019a 0x65c0c181d50072 0x14066840f0662))) (q (q (w 0xaec2c740398012 0x17ec268808f091a 0x11c26c800b043a 0x124c0ca840f0072) (w 0x13c2005c005019a 0x5340dd822502be 0x5f4001840f0532 0xe600580cd000a)) (q (w 0x103c24086af0a11 0x124c0668039032a 0x1344112814c8073 0xcc43eb8322808f) (w 0x2c02380390c16 0x103c0668003000a 0xcc441c84888007 0xc8c0048393081e))))) (q (q (q (q (w 0xb0416b82fb05b2 0xc20783310c16 0x65c2248522800b 0x2e20780050662) (w 0x9c0a6831d0b51 0x13140ad86df091a 0xd644844027881e 0xfc41c48381004e)) (q (w 0xaf400183310c16 0xe6005840f000a 0x157c35f858b154d 0x49c0d881790232) (w 0xf3c497829d013a 0x26ac17385d904d2 0x2a8c0bd88d908fe 0xfc416189f906b2))) (q (q (w 0xcc40cb860b0606 0x134425082bd0006 0xb142078403000a 0x1762023c00b0072) (w 0x1b7c246824f01de 0x1314013815b079e 0x65c30583f1008e 0x134415e80030662)) (q (w 0xe4005840f000a 0x241a48322800b 0xc198860b000a 0x1f5c2fb4005881e) (w 0xd24474400b881e 0x103c26c800b057e 0x9e40cc40038006 0x13442c7835906f6)))) (q (q (q (w 0x127c20782bd057e 0xa005c0050006 0x163a01cc00b0fce 0xc24f82bb111e) (w 0xe01c800b000a 0x45a002c94d0581 0x1caa005c05f01be 0x7201cc65f0f9e)) (q (w 0x101200ec4dd0632 0x3fa023c37f09d2 0x206a047c407134e 0x219c43940df8e4e) (w 0x21da077c38b0cae 0xa07fc2c1032e 0x53617283d30716 0x65c07f8381079d))) (q (q (w 0x17e40a780ea81ff 0x3fc19880030bbe 0x14da07fc40f029a 0x53e19c859d1476) (w 0x35403380610a69 0x19e04e87ba80c3 0x11c422b82ef0a35 0x52c1fb86c482f7)) (q (w 0xb94066417d828a 0x1592011c14d0046 0x76c372414d9002 0xfd417085dd0a92) (w 0xf3434487150d4e 0x3ec06581838b12 0xa7c0b880f101ee 0x15240e5866a81f7))))))) (q (q (q (q (q (q (w 0x3dc35380cb07ea 0x3ec38080f10d12 0x3de05a842281e3 0x258205dc0bb10dd) (w 0x168c2a582ad031a 0x148c148877e81f7 0x21c420c88790d12 0xe4407884050816)) (q (w 0x4dc33541958e2a 0xa2c3bf41978d12 0x6661c88225081a 0x65638081950851) (w 0x101420581990e29 0x6561c8819501e2 0x6540ccc2990859 0x48c0b7853e832b))) (q (q (w 0x48e06a80b50492 0x1f5a0b7c0b50689 0x1f4441f41b1870e 0x144426d852e8377) (w 0x1c54205841b103e 0x245c42581628397 0x16540e582c10f42 0xc3424d86130faa)) (q (w 0x5c4558833907f2 0x1024181840510e2 0xa640ca84430eca 0x19820b1c0f11092) (w 0x1d8421d849b1562 0x65407888490eca 0x72c14f81628397 0x3c420483030532)))) (q (q (q (w 0x208439d85d282c7 0x72e06a83f90faa 0x1c020b1c1b102c5 0x5c4558816301c6) (w 0x3c40d88849032a 0x10ac3cf40e38e2a 0x38e0d881bb01c6 0x19aa0b1c0f110dd)) (q (w 0x2740b187431496 0xfd42a486a713de 0x58e14e80e30e6a 0x19ac09b82750d11) (w 0x1a9a09bc7f102c6 0x1d0c14d81711106 0xfd42a48137071a 0x4de14e80e30e6a))) (q (q (w 0x4c40b1c9ef0cc1 0x1d920cac66b014e 0x65439a41b18876 0x10b435380e30e86) (w 0x3c400480ba81c7 0x101205dc0e3071a 0x9743b681d3083a 0x1a9c33585b30d12)) (q (w 0x2ec38083f50a92 0xe3409b871501e2 0xaac38540bb81c6 0x494151804f02e2) (w 0x2ea071c0d5024e 0x10b205dc42d0542 0x204435340f18542 0x4de2f08660824b))))) (q (q (q (q (w 0x3c4353874f0e2a 0x5c20cac2990176 0x6ee14f80d511c2 0x3c435388110329) (w 0x35430e40f1885a 0x74e06a8632832b 0x14fa0eac0d50a75 0x3542a041e781aa)) (q (w 0x89606a8560843b 0x14d211ec0d50b59 0x35429c424b81aa 0x97606a8412849b) (w 0x2652134c0d50a39 0x3542a3427581aa 0xa3e06a85bc84f3 0x21aa14dc0d512e5))) (q (q (w 0x35453a42a381aa 0xac606a8a68855f 0x1e1a159c0d50bfd 0x35407342b581aa) (w 0x86e06a821a81cf 0x1d02162c0d50b4d 0x35438542d781aa 0xb9606a880a85c3)) (q (w 0x1fd2142c0d50509 0x35403642e781aa 0xbe606a88e080db 0x237a17dc0d50a31) (w 0x35410542ff81aa 0xc1e06a83068417 0x14a000c0d50001 0x3540b2405381aa)))) (q (q (q (w 0x31606a80c482cb 0x215a06ac559022d 0x4340da431d821a 0xcd65328a6c836b) (w 0x18321a4c3590e05 0x8b4129435f821a 0x19220aec17702ba 0x1a9c1e683330f42)) (q (w 0x5de14f81710196 0x5dc116c81f0bd1 0xa841c280f305ba 0xd3c14f81710532) (w 0x19cc17c4177870a 0xbe2129c62d0d06 0x227c31c870f0d6a 0x7cc299425384a6))) (q (q (w 0x94c31786970ce2 0xab2129c17105ba 0x160c08b837b953e 0xfd41e185490b46) (w 0xe1e18d89d486fb 0x13c037807304a5 0xc6c2038419070e 0x1dea129c2a10532)) (q (w 0x21ec129803d0636 0x94c0798177101a 0x5de00482990542 0x60a129c5e90d4d) (w 0x3e406583590bd2 0xb7440f829f02e2 0xa8416e438981f2 0x94e40f82528723)))))) (q (q (q (q (q (w 0x1c5434486db0c91 0x5c442682530bd2 0x13c037807100e6 0x1be40f839106b2) (w 0xe1a038c0d10bb9 0x23ea037c38900de 0x94e1f282bb05aa 0x94c00787b71055)) (q (w 0x5dc18d8009072a 0x2614c806f01e6 0x1be21882011199 0x1f5c20083a510d1) (w 0x1cc3bd835b10f6 0x5de07980f90636 0x94e05a855d0881 0xc6c039817713a9))) (q (q (w 0x5de3be867080e7 0x23c215dc7d10ad9 0x27b4223876b0716 0x10c18d8355094e) (w 0x1d1216ac2bb007a 0x3f416a84450126 0xc2a1c3c0090576 0x28d424d85b9095e)) (q (w 0x1c044df86f1043a 0x2b435888b90dfe 0xc2e18685eb016a 0x152c07980cb09d9) (w 0x2415d80fd0786 0xe26039817105aa 0x87423685b50075 0x1c4435a876702d6)))) (q (q (q (w 0x19a41c8c7710e2a 0xc2c1c480ab014a 0x152442e81170026 0xe1c1fa83c50846) (w 0x32c01483eb0676 0xb541ac807302e2 0xc2e00482bb01fa 0x17041678013104d)) (q (w 0x7c42b3853d0566 0x8cc10881c311fe 0xfd421985d30126 0x5ac3b883fb10da) (w 0x1a8c34b86a7034a 0x1a54350868f0d4a 0x19e20e1c44507d6 0x159c05a81090252))) (q (q (w 0x32c0e1830b00fa 0xa4004807302e2 0xe1c079835901f2 0x4a615d80fd05aa) (w 0xe440f8c2150491 0x1c44389806302d6 0xf0c2c881090e7e 0x592159c3c510ba)) (q (w 0x1c4c34381ed051a 0xe443dc86c90eae 0xacc05580b10222 0x152c42e81290772) (w 0xe1c1e183c50b06 0x70c185807d0b12 0xa419d82d506b2 0x32c03981710012))))) (q (q (q (q (w 0xaec07c80fd01e6 0x3cc1ad812a8053 0x23c2094c2bb01f2 0x25c273816586d6) (w 0xd5425384390ed6 0x5c43b882130d4a 0x1a5402180cb00e6 0x1a5c01e831b0012)) (q (w 0x25e15d80fd01f2 0x25c010829110d9 0x1cc0b886710d2e 0x3e407e80f30196) (w 0x177204bc2bb0052 0x26fc33b86f10522 0x32c03980f702e2 0x25c09480fd01e6))) (q (q (w 0xc6c014885f0ace 0x3de00482bb007a 0xb0c065816504a5 0x159c04b81290696) (w 0x129c3b5800910be 0xf418d80f70086 0x121a014c0290576 0x25c014835b115e)) (q (w 0x1cc15d80cb0252 0x296c56840098012 0x269c00481530012 0xf61c584048053) (w 0x196a021c8050c41 0x99429e40738f4e 0x25e1308431052a 0x1a5a07bc1310cb5)))) (q (q (q (w 0x1a72039c70900e6 0x27dc0c140f98d52 0x9bc018827081fb 0x169412184228253) (w 0x59601681ac82a7 0xa20c1c24b0a79 0x103c2ec41ad8632 0xb241a083f48387)) (q (w 0x11ec29081b283db 0x22644a189488367 0xa362ac811484a7 0x1f1a148c9990cc1) (w 0x9342d842b388d2 0xb3e12c807c8577 0x11da16ac0070542 0xd8419f430b888a))) (q (q (w 0x18e216ac2d505ba 0x27d42f7413b8276 0x19e409686968637 0xd2e15485ee8683) (w 0xd561c084490819 0xa021c3c4f90a35 0x4cc419422b8456 0xb141e14389919a)) (q (w 0x904137439183ea 0x18429e888b033a 0x95c12a82a905c2 0xb4a170c5830556) (w 0x9e2112c2250ad6 0xaf424a427980ca 0x108a072c94301ca 0x5c01d42d381b6)))))))) (q (q (q (q (q (q (q (w 0xcc24d4393802a 0x82413b43958062 0x9de0b585550492 0x77a1cdc3b50ea5) (w 0x79c2b841df850e 0xa9c1f0417382e6 0x1f7412d839a850f 0xe8605a87a88737)) (q (w 0x1c3205dc0bb0be1 0xe9634f864106c6 0x165419c859d06f1 0xeae2e88379861a) (w 0xebe0a3814503c9 0xa321d8c04b0ced 0x31a146c59d013a 0x1bfc38083b98516))) (q (q (w 0xefe37d86b10de2 0x3ea022c0b50089 0x8742ed43c783d6 0x9844c943c9887e) (w 0xa7c19e81708797 0x176c21e83ac879b 0xa2c42043ad843a 0xd9c2bf43d38e0a)) (q (w 0x1fcc549837487b7 0xdd61ed83f50a92 0xe0a1eec1310cc5 0xe0e3a486c105f2) (w 0xe0c0b8829f085d 0xdd61ba875307ba 0x183c41e804f00cd 0xe0e12c865e80cf)))) (q (q (q (w 0xdd438481370a01 0xd6439643e186b2 0x15fa1f0c3e106ea 0xdd41f2c6eb06ba) (w 0xd74375437587c2 0xfa607083cc87c3 0xc1a1f6c3750859 0xc8400882f507e6)) (q (w 0x80403d86b7126e 0x36c19c85f300b2 0x44c1c886608023 0x1c2438a83cd02c6) (w 0x1661ba870f0d6a 0x5c44d683610071 0x168c3658861053e 0xfd41e1883d0a92))) (q (q (w 0xfa439a80e1021a 0x1664c4837500b2 0x1d3c386828b0d95 0x1d4c21783c30b46) (w 0x18e202cc37500b2 0x1ee35a870f0376 0x1d3a09bc1370fe5 0xdd43f9813704f6)) (q (w 0x9fa0b1c3ed026f 0xd6c31c41bb85d6 0x9fe09b811c8403 0x1b844b4805b0ced) (w 0x1e8c027828905b6 0xd6c1e1883d00de 0x4dc02c816304fe 0x2042037c137086a))))) (q (q (q (q (w 0x1aaa0b1c06f06ea 0xf5c11242eb821a 0x3a408d82ef002e 0xf0c3d187df00f2) (w 0xfd42b983150652 0xeb208dc78906e6 0x2b40f087b3006a 0x7d408d81110166)) (q (w 0x2b9c175829f02e2 0x15cc300831509ae 0xf0c1fa830d0b06 0x58c32d80e106e6) (w 0x1bc16a8a570262 0x1bc098866308a6 0x196c070834a8237 0x96c3a941638262))) (q (q (w 0x1bc08d807d02c6 0x2d416d86e080df 0x46e41e860f009e 0x58e226844f0999) (w 0x1c12112c06f0005 0x2b4172411b8236 0x1bfc33b860f0512 0x99437d86b10096)) (q (w 0x1b84070825b04c2 0x89413f811b00ce 0x4dc21a813700b2 0x18fa033c0f700b3) (w 0xa7c0b88751077a 0x295c03380e10006 0x164037810d05aa 0x19e02c81310cc6)))) (q (q (q (w 0x2044037c25b0351 0x164033822500fa 0xd6c2bf406786ea 0x105a02cc06700b2) (w 0x1cbc35d82b50796 0x14a033c06900c6 0x79c2bc40f78562 0x17c03282848237)) (q (w 0xb9c1a281fb03fe 0x1b54382876d00bf 0xad41e541a98eba 0x27bc19e837d0166) (w 0x1a41c8422580d2 0x189441d830084ff 0x8c075824f137a 0x1002011c40f01fe))) (q (q (w 0x119443d888f06fe 0x1f9456540ff910e 0x93e189831f10e6 0xf44068828d0d95) (w 0x106416c868d103e 0xa1638c805910f6 0x1a42ce85590dc9 0xa7c14481710d96)) (q (w 0x181c14288c90d1a 0x16438c87e5128a 0x167403480d4850b 0xa2c14f86cb02e2) (w 0xa1411d84070196 0x1c6412780ff0eda 0x168206ac0590e72 0x3fe2058419103e)))))) (q (q (q (q (q (w 0x354127c267000d 0x1ce455b89ee81ab 0x32c19e42858dc2 0x3fe38480ff080e) (w 0xcf431e828b0665 0x257c20380cb06ce 0x3fe14f817101fe 0x1c2408689fb13dd)) (q (w 0xa3606a829f02e2 0x1a41fa87bf0641 0xa1407f83030cfe 0x16406a829f02e2) (w 0xa160fa866a81ff 0x5c44f7837d014e 0x354370867b053e 0x1cd2053c28d01fe))) (q (q (w 0x3fc14680a704f6 0xc0c2df40a79312 0x11d41c280cb0802 0x103c034895f111e) (w 0x29c14f81710092 0x94244404980b2 0x9620784150c36 0x1b7c013815b0dcd)) (q (w 0xc4c0c080cd122e 0x1724011892502ae 0x2414013c29f081e 0x8c2e48049004a) (w 0x8e053840f00b2 0x11d41c286ef0385 0x1264478025881e 0x96c33b80d10845)))) (q (q (q (w 0x96c02540cd8352 0x12408e81a9019a 0x103c04986e1008a 0x2a9c02c80a70046) (w 0xd640ae40238046 0x25b43cc800f14b6 0xc643e880290302 0x47405a8108801f)) (q (w 0x13ec0b8800f00b6 0xb8c065835900ee 0xa4203808f06a6 0x240dd86e10fa2) (w 0x43402c80230632 0x244107829a8047 0xce430484f909c6 0x782022c3c50c06))) (q (q (w 0x5c433d819b03ea 0x11421c829f0946 0x160c132852d0956 0x168419c83c30c26) (w 0x19ac329828b09f2 0xf6c0988a570d56 0x18fc01182d5021a 0x8c08681310cb6)) (q (w 0x4bc31c40459312 0xd6c03b80cb016a 0x3c014840700fa 0xb5452b80450632) (w 0x43416e84190266 0xe22007c0590046 0x106446483db004e 0x164086802305ba))))) (q (q (q (q (w 0x9c0128a1d001e 0xb7420c83db1192 0x3c02c810d0046 0x5c42d08aae801f) (w 0x4341e1854b053e 0x15c40ba4023903e 0x10c403182af0546 0x15bc0e5402786fa)) (q (w 0x6941328261004e 0x1c6441781de804f 0x8d40b8875d0daa 0x1261128660808b) (w 0x1b3202dc0b10231 0x108a047c14515ba 0x27ba053c34504f2 0xa440b881e70146))) (q (q (w 0x19bc12f8417053e 0x1ce41e680dd01b2 0x3363ae86d50e32 0x3c20584190045) (w 0x5e4330402380b2 0xeec1a1867e81ab 0x1efc08680d5068a 0xce4304838707ea)) (q (w 0x2fc370890f08d2 0x110c06689230046 0x1db2011c059001e 0x1d7436a873904fe) (w 0x1c5455a8390817f 0x336086870f0d6a 0x4641af83611359 0x3561fa8549021a)))) (q (q (q (w 0xebc07fc2b51325 0x108a084c11706f6 0xfd42a4811900ce 0x4342e8881680cf) (w 0x9c00c8820825f 0x3640fa87590eca 0x4bc08b837b075e 0x5c405f80cd00ce)) (q (w 0x15242c18023053e 0xce41fa83c30b3a 0x66007823f08a6 0x8e4918205111d) (w 0x1d64558828b01f5 0x4bc1be81f503d6 0x8c14f8171019a 0x6411f800f0786))) (q (q (w 0x3cc192401980b2 0x106421b822109de 0x3c02c810d05ba 0x8e00c82d5024e) (w 0x7d450e89ad1565 0x4cc14f8171024a 0xb7420c82b907b6 0x43402c80190046)) (q (w 0x8e1ac8019801e 0x2ec1ad85d100f5 0x5c402c80091222 0x3c00c8443053e) (w 0x12b432340278046 0x4cc033c35b0f06 0x110c48883db0176 0x5c419c85f30012))))))) (q (q (q (q (w 0x1640078027053e 0xa2c1e340278032 0x1c543ac8ab1082e 0x99c0c340598786) (w 0x16436581f5008a 0xa7c2ce858302e2 0x8fc22983390786 0x8e0118027001e)) (q (w 0xa7c2f9806702e1 0x4cc098866b0672 0x3c00c802307b6 0x54430f400f9312) (w 0x8e03785368033 0x1c12013c28900e1 0xad429e40458cc2 0x684259849680b3))) (q (q (w 0x83c14781ca80cf 0x21b42e380dd01b2 0x1b543ae8171105e 0x3dc101406f8ed2) (w 0xf4c12a80dd0a7a 0x1bc0eb829f0e0a 0x152c2f5818d00ce 0xf0c18684170a92)) (q (w 0x45a037c3f50876 0x27c10581e700a2 0x14f410180530146 0x594372405182aa) (w 0x14e1fa8549004e 0x178413981bd00a1 0x152c1fa854901c2 0x105c0c6828b0786)))) (q (q (q (w 0x7e4028407184be 0x97c1b3864d05f2 0x1c6420b818d0cde 0x1524263875d0daa) (w 0x11a43bb405187ea 0xcac33384d50972 0x63413384ab038a 0x105c2d0852d03d2)) (q (w 0x13e413087f30516 0xf14309885d00a2 0x123c263800f0672 0x1ee20c81ac80a3) (w 0x1c643b4828b00dd 0x3c3ae86d50ec6 0x8f2037c051098e 0x150c370817b0122))) (q (w 0x194c33380070876 0x217419c86090cd2 0x113c19581c5078a 0x63413082670a5a) (w 0xce420b85a10c26 0x1bc3f9828b09f2 0x28c00f00a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,129208120197234),(2,1121523315305513164),(3,1761304),(4,14698537099),(5,10551947481160811274251),(6,8707921672962383143112),(7,136354945515551),(8,249954599371508231792201499538604776944402607640895505),(12,8117553800062038564978),(14,1080993118353580239),(15,127008760782983),(16,1040418382992457758),(17,9150666053125850710071),(18,71032915284526946693070962),(19,32438411845661),(20,8670960626971927199878),(27,13892829217),(28,10552501493737053216794),(29,517972787932479526),(30,990912328974418034),(31,10470162465),(32,102265050841121),(33,517972787999858726),(34,136347495350318),(35,8486488680436583743642),(36,3711980569184118329260235840290847),(37,12215099446),(38,119309226369078),(40,9150670530332433055775),(41,17614299331203142851646336048474349597),(42,118761148645533),(44,2028387053007461865898507810070534),(45,10551785325735635435527),(47,2292159897098957734867316498489366),(48,14351922699557398528015),(51,1630361895557357613),(54,193132550029904561722414415878),(56,277328795302988699793770143769),(57,86445796998760752275210287),(58,8855473083357954695207),(59,1040445326933483655),(60,47834259308566),(61,1058466322848129158),(62,12214255649),(63,1121528262436683920),(71,1360219032015683619),(73,8338914727845095194738),(74,132506923581645),(75,14315218391732326776864),(77,131955691208848),(80,343),(83,123615579906890551083130902),(92,522480784801194034),(93,1080984316354281584),(94,62129588371516),(97,13651113095330338889767),(98,2312449737668424247267662166745110),(99,297140067983796383705364447264),(100,9187460451637516640371),(102,72543150073137538500132895),(106,64987363700540057837625366),(107,114860719424477891580616733),(111,569514684466311547505743290383),(113,71947690556316422744263195372386787346),(114,75264155653179249926963314),(115,222846737750257574251306500102),(116,517963990832963606),(117,1017933926738837618),(118,12215099537),(119,1058466873409724530),(120,16107331696),(122,120409073909917),(123,7890565455356656166736593024065546),(124,6937153602761295863205643621220374),(126,8855274911783164182575),(127,2028387053007646364864442297180166),(128,117659959279639),(129,15435874359),(130,6774572423133787505700802631188494),(131,409870999954382877),(132,435611613816658866293130945919305459548166),(133,8597218685024632193230),(138,1288047087694594070),(139,1288047087694594062),(140,1288047087694561294),(141,1346594981489491974),(142,136351925583930),(144,12482723895),(145,421969577030705656456758333513648002187274),(146,131951999451169),(148,1414163272303001611),(149,86871888756769),(154,708163969013848120573620240416),(155,9150566947545566937119),(157,837748699420696601),(166,43435407302687),(167,9150666024530091565088),(169,2213875031461878554650),(170,14905419600110310195234),(171,1080993112984207494),(172,950359037580492934),(176,7584178223),(177,202317723639856),(179,3691241495),(183,391843406298734606),(184,1425454),(185,252553672137058329290067755014),(187,96719895442921293625950238),(188,132501754732559),(189,113652235457531251960594505),(190,1612415116274950179),(191,136903694819445),(193,247603725516224686323537100806),(194,8486322008206566809616),(197,7302553858654636807934968194465862),(201,75264524655623515695136942),(202,264949393471234821048244518918),(203,131951865233441),(204,16107659376),(213,247605539200129040543652315146),(215,10994736881380184383498),(216,8855491060922825105507),(217,1121528813869990003),(218,100059249369111),(219,86867257516055),(221,15503909071),(227,960749673774033640112840310822),(228,981871590655082529),(230,8486430102296889712670),(231,14496800913),(232,1080993118353334442),(233,14942407690241203429452),(234,1787947744971800582),(243,1823976541990764550),(246,463918595677175822),(248,11437499269896189689875),(251,10670751777),(254,517976086736068650),(256,113811936198672),(257,2271877479334687806636249575604240),(259,1121520566727778418),(267,11289668611578937106450),(268,282280554095039643588122443794),(269,34456525915544701768908806),(270,1841990940500246534),(271,7969961829223347151006),(273,129758144053347),(275,10994750418568285085706),(276,7600878300365559554063),(277,465521978768795551508016021619),(278,837755300181565472),(283,123616834501696630471065634),(284,117659958239255),(285,121510733488343),(286,1837523629186318408),(293,1751918947952836614),(294,1769933346462318598),(295,1761401),(296,1053928081825472543),(297,1121528813870309552),(302,30226576990133590396829724),(308,34156176172663297475412002),(310,1558296054712582170),(314,14942272545964605792262),(315,7261870192064704909931283600498710),(319,34155844108738227463258143),(322,131944684052504),(323,777461105199692869253869215790),(327,255045873156951779398740230154),(337,411077715827796721407849408258558233034758),(343,14942074387581001416719),(344,14351814606019314769930),(345,15637291056),(346,14351832620417824284678),(347,136905372688544),(349,1472695771055865862),(354,1072086298937728802744458010638),(355,1080992564033462302),(358,103372345032980684209872918),(359,12214083609),(360,12027664488512367419398),(361,409845160357314579),(362,1761313),(363,36574175457913735997775906),(366,10604478497),(368,71950834196086004564408644998640443410),(370,145657469609199642671983077534381105168402),(372,409868250168680467),(373,136347495178271),(374,66528037380129),(377,856757880895007686586643243027),(380,3689560502618242146321),(381,111225640025567413582495778),(382,1121528813870399702),(383,130869909533786226404089873),(386,1540278906820018198),(387,156546838469044241108743050036489664741382),(388,2434171436923296868801944423374882),(389,9150639029330808291442),(390,416),(391,1540279456911474710),(395,1062978718434410635),(397,65892287042749350055206967),(398,981886983817388059),(400,183623744045070),(403,79168125919256),(406,113813212414094),(407,927828394321231905),(408,129207784546474),(410,136905372205213),(411,100059182383134),(412,413),(414,355810211233259546),(415,10604380193),(416,837756402578964513),(418,17594266599438),(419,12617969311018801094687),(420,1121528813803200626),(421,517946396431884314),(422,136903090692231),(423,16174973135),(426,1121514519010885746),(433,62126366646289),(434,16711393425),(436,14508844000472858901004302),(438,1842027227269890082),(439,1121523315238363340),(440,1085493968530759794),(444,34760528474056617219178528),(446,2176931999320511864846),(448,118211795902578),(449,13825065015),(450,120410819158130),(453,120410953375858),(455,202317723664417),(456,34155843964615892427595790),(457,517972787932028935),(458,58830448975883),(459,8043748803866770071667),(460,85214298890254),(461,1042420474522404676952757035030),(462,2028471242300489109506482273075206),(464,93695994163116321102151711),(465,247723820377620494),(466,8043618172539138613338),(467,2150183024433192946639856491315210),(468,136904701567183),(469,34760786755517787174002720),(471,166029410197518),(472,12214255644),(473,1414180314733232159),(474,12618090910408166268950),(475,481941791085092943),(476,297140067983796383705297338400),(479,594281947880438504288783089696),(480,63779258597480),(481,432),(482,420),(483,71946777714159531832676183560560132128),(484,34458297014635613919461382),(493,16173506591),(494,119852807495711),(496,1085447230024065055),(498,132496385908767),(503,10551893412126692425745),(506,428),(508,424),(518,134154512908402),(519,129208120270962),(523,3959816224),(529,17594266632214),(530,12765628834200219279389),(531,981886983817895994),(533,16107044919),(536,4026925088),(537,463901001343385614),(542,194620672491619),(543,194621209395299),(544,10551929453568162258970),(545,15705333875),(546,15705358563),(547,15436898419),(548,136905641074802),(558,1080992567254687822),(559,986406529451376754),(561,3959832618),(563,136355146809450),(570,1017933926604423282),(571,1117016966630621298),(572,13282196226605859799080),(574,120410953326706),(578,1058466322848489614),(581,12618090908207934595091),(584,3394610782212584783901),(585,1058473471284658290),(589,58830449360938),(590,10551929453568162258958),(594,1058470171810365610),(600,29922832695026112912244742),(602,202317723664461),(607,136903896195232),(609,1085496168627437740),(613,1657386792527667271),(619,1666451723256750181),(626,63779392602162),(629,183632065585166),(633,986399381619105906),(634,1058466323318284403),(640,13825917006),(641,517973337956999210),(644,9187537018878160076914),(645,1121516718302773363),(646,2031775),(647,134704335847539),(667,136355549462640),(670,14315123789751604543522),(673,15089887040847405711394),(674,3449143),(676,3514655),(677,3547451),(678,968389382498762887),(682,108202661326189092844003375),(689,355801964828901393),(691,14362787926),(692,3187043),(697,3514715),(698,3186987),(701,2914855805465093472273),(702,1121530463406276722),(703,9663946783),(704,34155954825249060334985233),(705,3547439),(706,544999334170386520),(707,3186995),(709,12322780866295170981919),(710,8486475169637500305608),(712,3547447),(714,3416379),(715,86446239720617418101612566),(719,71032915275520298536501362),(720,66528171753532),(721,3547457),(722,32989308665882),(727,3318087),(733,62129588420650),(739,481918149437308975),(741,136904701575337),(742,7584178224),(744,62126366777376),(745,26391433527334),(746,1288055334031769617),(747,463901001410535438),(750,32989308600346),(752,409860004838113311),(756,62126433886240),(757,3416427),(758,3481963),(759,517946946456313882),(760,1080944184179867760),(764,986406526230118514),(769,3449203),(770,986405980031524979),(771,1116972981198831736),(778,8080642278820318175346),(780,409845160357371918),(787,136905372786802),(788,1058466322848104590),(805,202317723689007),(816,1499182),(826,108208048433055081739894822),(829,100610615795727),(840,1302574),(841,136350045495326),(853,136350046027809),(854,120410080870554),(857,819735405792378934),(859,10551893412126692392977),(860,70730646787462470421659686),(862,103367400792108542871592982),(865,9187564045424867795058),(867,202317723697169),(871,508966135547691040),(873,1080977165501472815),(880,14362820694),(882,10551803340134145040398),(884,9150666051479267893455),(885,113254932422687),(926,986407080079573106),(927,17044175241230),(934,15704342583),(941,981871589849776161),(949,1067469673812541582),(951,183632065585222),(957,113813011112078),(958,1441214006319906845),(960,1445673074652561430),(966,13872496542763753201752),(967,9150638968851158327395),(969,3481959),(970,1080993118353195178),(974,14564360395),(977,3547423),(978,11142297321521979711530),(981,32342123247850964247633937),(983,10551749296938616569873),(986,8855148803294063091727),(989,1040449725315334286),(991,3514703),(992,130875075059018910893596686),(993,321),(996,2580767),(997,927789357228875799),(1000,14832853199),(1002,3481903),(1004,927827290380050463),(1008,3416445),(1014,981884780364947479),(1016,1531950),(1017,16644522042),(1019,136351924568119),(1020,1035930179346415677),(1021,1080993118353457354),(1022,128653330300989),(1023,63779258589244),(1025,8670956116774760177821),(1027,8633787858466026315806),(1031,3481969),(1033,8043708259925788049435),(1034,8855419042361449373723),(1035,8855364983772758269967),(1038,1116979576859156510),(1039,12483526717),(1040,11142315338119445266446),(1041,136355146186807),(1042,175925081931805),(1044,247606446115881703097323814922),(1046,2031671),(1047,9150639005139001606187),(1049,136351656951838),(1051,13208332681418425950255),(1053,129207784136843),(1056,11585073225236054728730),(1058,960756330244685100811729256480),(1059,52174349017582079009859655311515041832),(1060,1058466323049865370),(1062,131951059410991),(1063,1711429987989159996),(1065,16644292638),(1066,121509457936414),(1069,202317723689008),(1070,3449191),(1073,1116992770998689846),(1078,481918149437284378),(1084,16711885004),(1085,14832853192),(1087,136903694131305),(1088,981863889644036127),(1092,16644276252),(1093,960732748074450555184060088354),(1094,226506979508272),(1095,1974484),(1096,3800385095994014294027),(1097,11437373171306787553299),(1099,196819494387753),(1105,126447528566823),(1110,6715263390866586460175),(1112,481917599413043247),(1114,8634112156672665083962),(1116,8634112154473641828406),(1120,136903627784342),(1121,91277847448039477437923375),(1123,1630365194696540234),(1125,15053083657681976754216),(1127,14905446625006609326090),(1128,1040449725517127830),(1130,1085496717980950733),(1131,1630361895557636173),(1133,13318999609771288756258),(1137,1116958681976791063),(1138,86447051521488350528536663),(1141,1121510117407440929),(1142,136903090487329),(1151,3514711),(1165,1040450275608019079),(1169,1974473),(1176,1666466566462398514),(1184,1085496717980852429),(1185,136903762043084),(1187,8560329705974532849870),(1188,136905372786904),(1189,136905372664009),(1191,175925820260384),(1195,1666395090622799925),(1204,86441553801713007995387935),(1220,2031798),(1223,968387729405624455),(1225,14315123789751940145186),(1228,14905419600110645796898),(1236,16712081625),(1238,927828394320977935),(1244,13651113095330338922551),(1259,1040449725651321031),(1260,69823804979453883109982342),(1263,129204025663563),(1264,11031603344631304355874),(1269,1441184319505956881),(1271,355810211233259542),(1278,1657386792527921199),(1281,1035883993079472151),(1291,119860257620124),(1294,1736849),(1295,8485749997727039873047),(1296,13577348635934797389872),(1300,10603651102),(1301,12215107614),(1309,1441214007192444960),(1312,1504258906229694478),(1315,126454441230369),(1317,86441406191725022686732313),(1320,747805852612901954708832616486),(1323,14362001441),(1333,224307486441571),(1334,136905372696736),(1335,891425031574052344718489354278),(1340,202317723312173),(1346,136903090495645),(1348,111829881547431942942285874),(1351,1010267275345448851108805279782),(1352,487304290122605574901487157182466651111458),(1353,86441553765684210439553055),(1355,8855419025868774957083),(1357,8043708243427744768027),(1360,12027736552154121953286),(1363,136353267761230),(1364,111829881506892948957519927),(1366,108203104088588605979025455),(1387,8486484144393913065499),(1390,1360149213027319846),(1393,131953677172766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7424783790089 0x1163b687190ba2 0x8f423684cb08ad 0x1ffc11b88d709fa) (w 0x1da4256843b017a 0x1e4c2f6818d008a 0xa2c1fc8417101e 0x1b543b187190eda)) (q (w 0x74c37040458eba 0x199c003878d02aa 0xcac0e2866b0ca6 0x984133852d089e) (w 0x16843048613031a 0xa2c27c8339082e 0x3c02880450fe6 0x21410782e4808b))) (q (q (w 0x312028c4230b4a 0x2622037c1ed0226 0xa5c4224091826e 0x101c12580e70816) (w 0xc0c01980830166 0x16741f5806f018a 0x27e06583390c26 0xabc1258999012d)) (q (w 0xc2a04bc26100ba 0x1a34303841b063e 0x117c01e80c1049e 0x32c1c586150bf2) (w 0x5c441783c6807b 0x1bc39c8319053e 0x1a3420c84070606 0xfac3ae86d50ec6)))) (q (q (q (w 0x105c37080cb047e 0xa2c068803d0786 0x28e084866080df 0x21740be80c50ccd) (w 0x113c29640bd878a 0x5f402440bf88a2 0x184c05f83c510ba 0x972024c28b0672)) (q (w 0x145c296852f0656 0x1e418782ef07ae 0x111423a847706d6 0xfac1a2804f0c52) (w 0x184c05f83f511fe 0x2cc05140c18672 0x12432f80c10226 0x1bc1308267017e))) (q (q (w 0x167430985490b06 0x1b8419c83f50786 0x3c06580d1007a 0x1fcc1458091008a) (w 0x3bc205852e807b 0x3ac206844509ee 0x16543f082710412 0x6439c40498716)) (q (w 0x27439e823b0cf6 0x1242ad8115022e 0x2fc10c40198516 0x9840428049837a) (w 0x16942ee818d0c26 0x6420b83390846 0x12200cc28b047e 0x63430980ad0462))))) (q (q (q (q (w 0xce421185a50bba 0xf400c86e1082e 0x3c11f87f30516 0x664c48091008a) (w 0xf6065804f0c51 0x64022c10d148d 0xf5c17d4049801e 0x246070866280df)) (q (w 0x28e13689df0a61 0x1e3429382ab1441 0x2ce1758018815b 0x295a060c1111481) (w 0xe3a062c2d511ca 0x31423583390be6 0x12408680b307b6 0x31600c83f50a92))) (q (q (w 0xb5c12e839f0159 0x18242f982ed096a 0x295a056c46b0672 0x1612073c2d51482) (w 0x17cc38a82ed00de 0xf1442e817d0672 0x492037c2d514ae 0x1bc14580bf015a)) (q (w 0x184c1f58a5702fa 0xb541e2885d0672 0x64086812d07b6 0x2cc27c800f018a) (w 0xf5c134406f8092 0x16141e0826107b2 0x1cd435d826508d6 0x295c27c804900de)))) (q (q (q (w 0x2cc00c83db05aa 0x10141c28a1c80df 0xcba056c4190196 0x43408780ad01ce) (w 0xdac3b78400815b 0xb240608419060a 0x23fc3df82d514ae 0x124056803907ea)) (q (w 0xfd43df854900de 0x6408682dd05aa 0x640868037018a 0x160c1d782c48033) (w 0x1c0414585ee8073 0x16a024c8150e2a 0x364147405b80ca 0x7a40d9406581ba))) (q (q (w 0x1be19c859d129e 0x11c4a1894b0581 0x1632023c44711aa 0x192056c37f07be) (w 0x1ccc2e38821041e 0x7ac06580470516 0x1524384837d022e 0x5c41e1858307ea)) (q (w 0x643978731053e 0x177410780fe808f 0xa2c20b81db08c6 0xa7c0b8804700c6) (w 0x11e35d87090e5e 0x2522032c7cb0689 0x1d5c1bc40b3809a 0x3160d284628183)))))) (q (q (q (q (q (w 0x51c0a585bb0d91 0x6240a2817281cf 0x3be1b2863881d7 0x3961c5847d01c9) (w 0x275a079ca930fd9 0x3ee1e783d106fe 0x84c06c80eb0491 0x1561ea805481d7)) (q (w 0x1a241b984110921 0x52c1e440ff8e9e 0x2ac15d82d08213 0x652087c0b50162) (w 0x9240318215041a 0x4461e28545068a 0x18c12482310435 0x233a015c02b02d6))) (q (q (w 0x175c01881bd03ce 0x2ac05881130866 0x45401581188227 0x1c22015c7a30b22) (w 0x456388870d0d7a 0x160431c40a18142 0x153a08cc7110e12 0x28a035c06b049a)) (q (w 0x1fe456b82730336 0x1e2051c74b0e22 0x224c08480b704ee 0x5ac16485551122) (w 0x21741e18591091e 0x10f4273412f878a 0x18b406b86408263 0x196c054811481af)))) (q (q (q (w 0x201c40e89b88153 0x215208ac6970d46 0xcd453682b7142e 0x52e0eb82a4826f) (w 0x64a0a8c1d713b1 0x1dc0b8415b83ae 0x57616a8a5680ef 0x59621c8aa9081d)) (q (w 0x20da0b8c0191065 0x8fc0b84173887e 0x7cc1b3864482e3 0x148c498810a82eb) (w 0xb41d3410b8a4a 0x1ad438885d70f4a 0x114422584e282fb 0x224c05b824a8303))) (q (q (w 0x6263488696830f 0x110400a814500b1 0x5f202cc49d0742 0x7d42f4825704aa) (w 0xf0c2c1870f0e2a 0x42e1f1810a82fb 0xdac22d887f09c9 0x2741e883cf0586)) (q (w 0x21741e185910492 0x6041bc4193878a 0x123c0d0c3c50c06 0x12435341a98426) (w 0x174435340498ba2 0x6ce2e8842a835b 0x2bc07141c382fa 0x4c2071c15d013a))))) (q (q (q (q (w 0x14f412585db06ee 0xd9419f41318a86 0x6820e5c2dd038b 0x6a409041a18426) (w 0x75e12c800683a7 0x1a5c1a0813301dd 0x49c475882c81df 0x287409541df83a6)) (q (w 0x21e421b8419082a 0x4ae16a812709ea 0x2e421b817f10a9 0xe9404d84a501c2) (w 0xc6c0cd817f86ca 0x4ac14584630bde 0x494077821303be 0x574093882d088e))) (q (q (w 0x92a0efc69103a6 0x92444980b70252 0x1d42b3828b1116 0x8fc2e881d70d9a) (w 0xf0c2a585910b06 0x180c0be82130302 0x5f60ef848f078a 0xb8405780d901f1)) (q (w 0x118c2f781471026 0x3bc10980370516 0xf0c2a5812b09ae 0xf1430183f511fe) (w 0x57416a882d03be 0x228c12440af82fa 0x17bc0a380cb01c6 0x84c0c0828b08c6)))) (q (q (q (w 0x180c0be80af0242 0x77c1e183c50b22 0x54c01e8344815f 0x1cc400b845a807b) (w 0xc2402f806d0992 0x105c1e2885d06c6 0xd1412a8613017e 0xa2c19c815301ba)) (q (w 0x29c0848a8e80bf 0x17c3b0873500b6 0x21743d1815301ba 0x90c1208149078a) (w 0x152c12a88470422 0x2fc20b818d0786 0x17e14583390c26 0x1b62e885e10e9d))) (q (q (w 0x95401e8243108d 0xa2c20b80bf031a 0x152c19c8613091e 0x123c02f81210786) (w 0x484057882d0a26 0x2440a9403d9452 0xf4090828b04b2 0xf611f814b1452)) (q (w 0x123c01e81c30d21 0x15a400b8172807b 0x51c0d1888b00d6 0x224c15587a50bae) (w 0x16442c1815d02d6 0x4341e2885d0786 0x5e0ae848f025e 0x23b4542835b007d))))))) (q (q (q (q (q (q (w 0xb7201fc82d007a 0xd94020405f86ca 0x57438a811900d7 0xf401f81cb0d22) (w 0x4e433e4091905a 0x5e0ae812f002e 0x29e32f812f0ccd 0x72c3488091059e)) (q (w 0xf40ae823f007e 0xeca01ec82d015e 0xfe33189690f92 0xb02048c3590079) (w 0x2b64a1894b015a 0x71a057c0910705 0x36415a81090482 0x54c02d884701ba))) (q (q (w 0x1994328825704aa 0x96414586670ca6 0x131c289848f082e 0x21741e1854b0f46) (w 0x92202dc0af078a 0x1c22057c88b030e 0x42a06cc7110aaa 0x2ba07cc3c50c06)) (q (w 0x118c094814703b2 0x3e42b3828b082e 0x180c09082130302 0xf142c185910a96) (w 0x20b411f81d30786 0x50419a40af8122 0x1adc04f831d0c72 0xd242b380b50882)))) (q (q (q (w 0x1ad411f86910d2e 0x1e8c38487110e1e 0xf405780910786 0x1124447409f905a) (w 0x159c06c84390afa 0xf1442e809f0692 0x8fc416803d0122 0x1a4402d809f815e)) (q (w 0x16e41680af007a 0xd242b38259014d 0x8fc057809f00b6 0x16e048803d105a) (w 0x20b401e82b70151 0x16c0ae81270122 0x207c348831a813f 0xadc1fa88ff013e))) (q (q (w 0x20b401e805b024e 0x20b402d8127066a 0x23fc054409f807a 0x5ac12440a787ea) (w 0x164418d8ad701c6 0xf1430184d70786 0x17bc065821305aa 0xa2c2318147066a)) (q (w 0x24404f80a70426 0x16c09382b702ba 0x15f204fc82d007a 0x36421c852f09ee) (w 0x29b4205881f02ba 0xf1442e83390c26 0x49c19a82dd0d22 0x24404f803d00b6))))) (q (q (q (q (w 0x2fc00b40a7905a 0x152c2b980a70146 0xce41e183f50c26 0x207c16e840b0d22) (w 0xadc04f833514da 0xf4048805b024e 0x5a41244017905a 0x674098403d816e)) (q (w 0x120c4a385ca80b7 0x12611f80488123 0x9bc094814700b5 0x604154825504ae) (w 0x16442a58603007a 0x84c0ae83c3078a 0x294429480c2807b 0x160c3018575099e))) (q (q (w 0xf0c1e2853d0be6 0x17a412a82570672 0x1ad4387871503ea 0x52c03b405b891e) (w 0x101c21b8029023e 0x181418c88790fa2 0xfc32840298752 0xa41d4856704b2)) (q (w 0x84c11f8017105a 0x12201fc6910242 0x8fc00b882d0052 0x3fa024c121007e) (w 0x124542881f0bd2 0x159c01f81210426 0x5c41680290752 0x2a140204029847e)))) (q (q (q (w 0xf4348403f81de 0x123c014803f11da 0xd6400b882d08a6 0x26c3ce850a8053) (w 0x12620c8365086e 0x5040eb84f500fd 0x60414340778092 0xf14218854b0c06)) (q (w 0x1dc40f82130786 0xa4416848f0242 0x46008856280ef 0x109c2cb82b11089) (w 0x4431c8365103e 0x184c3d187bf0016 0xf0c1fa859d0aa6 0x1c3438486970672))) (q (q (w 0x114c35a870f0e2a 0x684014882d002e 0x8fc0a58077091e 0x29ac02d400b8d22) (w 0x2c2f4829506da 0x1ad4387871504ae 0x2e00b8453091e 0x2e00581b30351)) (q (w 0x2c008c9a91291 0x1d6a005c82d002e 0xc6c0bf816506ca 0x180c145819b1082) (w 0xf0c1e284630a96 0x84c0928127002e 0x57441680ef0256 0x196a014c0290016)))))) (q (q (q (q (q (w 0x10602083650276 0x10401e86910051 0x20b400b8453091e 0x5c41680110016) (w 0xc4c2cf80048017 0x39400e80910a12 0x20b42078003004a 0x16005823f002e)) (q (w 0x25422482f70581 0x1423d857d0926 0x5c416800b081e 0x48c06e834a800b) (w 0xf0c2c883a1028a 0x1732005c21302ba 0x19c00586a70556 0xddc271830d0bd6))) (q (q (w 0xf14301843b09ce 0x20a2005c15d0426 0x7ec0d540118526 0xd4008843104aa) (w 0x1c5412b81fd118e 0x1c3c38888b50e26 0x46002830d0bd6 0x159a00bc1b10ec1)) (q (w 0x13fc328800700b2 0x1e8c11f825900ce 0xc342f583c30b22 0xf1430184e30302) (w 0x40c21d82570426 0x1a4400880050182 0x2a2412386b88023 0x1c3405087090592)))) (q (q (q (w 0x9600287110e26 0x474363806b0c71 0x8fc3898715095a 0x4400283390be6) (w 0xd600c81148053 0xf6348800511da 0x8e002823f0045 0x4cc020c3650c8d)) (q (w 0x291a02cc6a504a2 0x8c34880590016 0x2e00280110052 0x4612c80050cd1) (w 0x84c2e382a71185 0x1c4c32587148053 0x16e00283390be6 0x84c06240678016))) (q (q (w 0x2c033801100d7 0x37400a80ea8017 0xe8405a849d0882 0x5600385670ca2) (w 0x52007c00f0d25 0x114c11f812104b2 0xf0c2c887a30016 0x3bc00c40158d22)) (q (w 0x3c00540678d2e 0xf9c50e833e8017 0xa2c427840b086e 0x19c0058059024a) (w 0xce43098015024e 0x23a005c691000a 0xeac3b2400f828e 0xf1430182130302))))) (q (q (q (q (w 0x2c0908213018a 0x16c0054015800a 0x16c458801080b7 0x2e00a82ab0016) (w 0x18e2008c0190311 0x31c40f83650d8e 0xce42f980110a26 0x12b438786b50016)) (q (w 0x4600287130e2a 0x5616f832d06dd 0x16e0fa83391119 0x140fa85cd0e25) (w 0x19a008c7150022 0x1c540b080110d22 0x19a2008c0050e26 0x2fc28980e70772))) (q (q (w 0x19ac14583390c26 0x2c008802304b2 0x7140b8400b800a 0x1a44005806785ba) (w 0x964458866880ef 0x1dc002801103ea 0x21341b2819680ff 0x8c03f87651162)) (q (w 0x14008800b00ee 0x90403088208017 0x10c42e389930422 0x4612a83c30b06) (w 0x1e92011c8db08f1 0x19a2030c19f03d6 0x9641e185830052 0x1de12b8a908053)))) (q (q (q (w 0xa603580290ebd 0xd2035c13d0669 0x3dc3284035800a 0x51c0de853d0406) (w 0xa2c23184170252 0x131c12a825904ae 0x2c1e1854b0f46 0x180c09082130302)) (q (w 0x1fda03fc691078a 0x49c0058025056e 0x180c03f803d02ba 0xadc0e44025878a) (w 0x4dc2bf83b306ca 0xf0c2a5800b006a 0x1fc09383c50c06 0x9634880250426))) (q (q (w 0x9400280290241 0x197c05e8566804b 0x111411f81670126 0x54c0708259004a) (w 0x198c09080050516 0x9640a980e106b2 0x28a4090800b0516 0x18aa014c691004b)) (q (w 0xd600582b7027e 0x1ac06b835b1535 0x21b42e381490022 0x9644f580350cd2) (w 0x94416828b017e 0x167400581210052 0xf0c2a583390c26 0x4600283f50ae6)))))))) (q (q (q (q (q (q (q (w 0xedc386402580ce 0x57438987110e12 0x9634880248053 0xd641182ab1185) (w 0xd43af81751161 0x2c3fb83c30b06 0xd60128011000a 0x22c2014c03f0051)) (q (w 0xadc014874d0556 0x9401a80050016 0x2522008c011024e 0x110c17e802587c6) (w 0x2c0028011105a 0x2c008882d0c4e 0x143308694800b 0x46330807c8017))) (q (q (w 0x6f40ff823100a5 0xa2401384310b4a 0x1bec378848f01a2 0x1402586770e02) (w 0x142014c005066e 0x1ac4378843103fe 0x144c1df80050df6 0x1c0434a801901a2)) (q (w 0x1bc402586770512 0x1a4400280290dfe 0x1400880298cc2 0x1b94327401186b2) (w 0xf62e88700806b 0x4400286f100fa 0x14600c8852807f 0xd6401f80538542)))) (q (q (q (w 0x19e00281f6807f 0x6b203fc14b0021 0x802036c01100da 0x1c3c34b83c305fe) (w 0x2ea047c0110d6a 0x44004807b045a 0x1ee01f807f069a 0x23b403d806d011d)) (q (w 0x1744008406d807e 0x1eac1ad864880f7 0x1d942f880090e9e 0x1fc1a6871501e2) (w 0x1b6008806d007e 0x1b6036807b011d 0x1b434b81ad0021 0x1b4476803e80db))) (q (q (w 0x1b6150803f86b2 0xf6002803d0de1 0x7dc1ac801100da 0x1a5a008c005007e) (w 0xa201fc011019a 0x174434b403d807a 0xf401482a10032 0x6601e801915c6)) (q (w 0xa40fa8417007d 0x1f0201fc03d0542 0x1a9c40b80fd06ca 0xfc15080110786) (w 0x66014803d0032 0xa652580690069 0x1400c805300f9 0x6201ac01900be))))) (q (q (q (q (w 0x640338035067e 0x8c41f782028033 0x16943d181bd031a 0xa241e180270862) (w 0x1bec37a867701a2 0x4400286f10d62 0x140258019098e 0x1cb40238370804f)) (q (w 0x1c2435d872f00e2 0xf8c00c84c70022 0x9e3308026806b 0xf600c837f111d) (w 0x1437880f30de9 0x53401a403f8022 0xfd42a48007007e 0x35404e83d10586))) (q (q (w 0x1441f180270022 0x35404e88c1007a 0x1e008802700a2 0x4d403283651359) (w 0x1441fa85490022 0xdf41b28326806b 0x152403480291496 0x1524039803507ea)) (q (w 0x9c028802987ea 0x1e00386e10022 0x1b8402880110051 0x2e003800a804f) (w 0x27ac014c3670c5d 0x1a5c00c83390b3a 0x2ca003c0070016 0x2e00c80050cc2)))) (q (q (q (w 0x640288025000d 0x1c028800b004e 0x6400380510c4e 0x1c03780188017) (w 0x96005869700a2 0x694145857b0051 0x1a6c01280210cc2 0x1c00586950d2e)) (q (w 0x1e00c8011000a 0x1c093833505b9 0x1a44003c01900a2 0x4628680068017) (w 0x64008806b000d 0x861b386368023 0x19dc144843103e6 0x6400286f100fa))) (q (q (w 0x1c150800b0022 0x1d8a003c26b000b 0x12005c76d03fa 0xa0400240118372) (w 0x9600381ae8033 0x12013c007042d 0x1fc400240298532 0xf614e8004806b)) (q (w 0x1201fc27d0009 0x1c528404789e6 0x14e401800480a3 0x202fc0f50009) (w 0x1c1134001800e 0x19e0cc800480cb 0x44a002c22b0009 0x1c015406b800e)))))) (q (q (q (q (q (w 0x21c45c84e6800f 0x1382015c0ab010a 0x1d8a036c8b910c6 0x7f437e406f8f1e) (w 0x43c2f1818a80e3 0x209433b40738562 0x34c1d8407b8096 0x19dc21286f480ff)) (q (w 0x21637c804b0dfe 0x1c637f80710e01 0x1cf2047c7c300f5 0x24604e810107c6) (w 0x108a02fc05f05b9 0xfd42a481170026 0x7843d280de8027 0x1c2049c1f515ba))) (q (q (w 0x2e233800b04b6 0x1ae1a2806b022d 0xa8a00cc1d10031 0x66c0ee80050102) (w 0x6fc4f080508137 0x7044f08064813f 0x286151843080cb 0xa543a5827502a9)) (q (w 0x24c122801d0846 0x95c2f485d30f4a 0x58c1c8806304aa 0x3c19c85f303ea) (w 0x26c049c3f90faa 0xa0c12a839100c6 0x17a4007825702c6 0xce42f9844703ea)))) (q (q (q (w 0x1ea04dc3f90faa 0x167404d807b83ea 0x15d4012409b8672 0xa4c29e802d0147) (w 0x95c56e81e3052a 0x29e0b581f50bd2 0x1a3c35086a30d2a 0x123c1fc87d50136)) (q (w 0x2a642d875e8137 0xa8c0cd80810009 0x18c054816b0f4a 0x58c162828304aa) (w 0x7d42f4800f04ae 0x1f5419c85f30786 0x192c37f400587f2 0xce42f980050103))) (q (q (w 0x2be32586a4800b 0x26c19c85f3000a 0x10c414a8050800b 0x75415785771332) (w 0x1d3c3fd830305d2 0x18c02e801d06a2 0x1924247806b102e 0x1d6435386cd05f2)) (q (w 0x1da04dc3f90faa 0x18600b876500c2 0x1f543c982550136 0x1d41fa83f90a92) (w 0x1b343ac87010ec2 0x144c01a8447000a 0x66c00c40059312 0x6141b286848033))))) (q (q (q (q (w 0x6203ac03502d6 0x1d41248add0412 0x111c05a812d0266 0xfe43ea807d02ba) (w 0x28a401a83c50a8a 0x16200cc12500fa 0x95c10a8063032a 0x95456e824903c6)) (q (w 0x4b4099816300ea 0x57401a80b503ea 0x1f5419c85f300fa 0x1661e2854507f2) (w 0xce42f98019015e 0x26240028125006a 0x1d65018344800b 0x7bc021844d0329))) (q (q (w 0x175c035802b0162 0x180c1fa8549068a 0x1de0a383c504aa 0xfd42a483af00d5) (w 0x2a9a035c3f90faa 0x96c3b140b380d2 0x162c4248aa6816f 0x115413a80330df2)) (q (w 0x1bec358816d051e 0x79401880248177 0x138c1b580bb017b 0x15d42c3802709ca) (w 0x20c0f589991326 0x123c1a281170072 0x15241e186fb0d62 0xfe43ea83f50f7e)))) (q (q (q (w 0x8a2013c3c50c06 0x87454740bb86ba 0xac058818f034e 0x180c1a285d70866) (w 0x1e4c0b58459078a 0xd7439c40bf87f2 0xbe405f864d00d2 0x1d7436a806f0ed2)) (q (w 0x2dc037c4c704b6 0xbc0c140b7806a 0x140c24d83930966 0xd6434d402f8866) (w 0x2de05b86928183 0x1684296832b0739 0x604680010466 0x40b6801b0075))) (q (q (w 0x15241a28117072a 0x180c271861307ea 0xfe43c9817b078a 0x8a2000c3390c12) (w 0x250c0c9408d86b2 0x5ac12480b50ace 0x30e01a83c50a8a 0x5ac22c819114dd)) (q (w 0x143c1618674818b 0x159c4a183cf07a2 0xd40b5809d016a 0x3360bc8034818f) (w 0x112c12b89930141 0xabc12585e5018a 0x1740318513098e 0x854247806b0faa))))))) (q (q (q (q (q (q (w 0xfe43c980c3041a 0x30c0a4803502d6 0x3461ae86448143 0x34e03480570e62) (w 0x25401a80a100ea 0x25622380051312 0x12a418183210181 0x5e435184330336)) (q (w 0x1404a83f50f7e 0x2fa04ac035088e 0x1f541d7806b0876 0xd7432340a187f2) (w 0xabc2f280c50876 0xafc0618149042a 0x1e4c28984c7069e 0x2fe01a805707f2))) (q (q (w 0x8c444b8195005d 0x1cc21182490112 0x10ec556803b05e2 0x2fc399872f0d76) (w 0x284031806900ba 0x1e4c28984c702d6 0xd41e2854507f2 0xbc0698075005f)) (q (w 0x67c0114073806a 0x5e42eb8433031e 0x2ab441b82f112ae 0x1a8435186a5100e) (w 0x1e4c30180730d1e 0xd404a83f9078a 0x144c48513098e 0x1bec17c80208047)))) (q (q (q (w 0x232a010c6950d62 0x6c178818f043a 0x6e01d804303c6 0x10e114835d1159) (w 0x1401a80230041 0x8e15585d68043 0xd4011806907c9 0x114002802100fa)) (q (w 0x1a4c03e40238042 0x8c039c127026e 0x1e52002c0050042 0x111c049402182be) (w 0x15240b5809a8047 0x66c011876107ea 0x1411784470042 0x28c29e4023806a))) (q (q (w 0x95c04f8adc80eb 0x5ac044c1f50bd2 0x1a3c35086a30d4e 0x1f54002822f0046) (w 0x8e247803507f2 0xc0c56e82e9051d 0x843fd82950336 0x22b431483510df2)) (q (w 0xe44027805d0452 0x1bf434a87010bd2 0x111c01186b10df6 0xfe43ea8005045e) (w 0xbc40874021806a 0x9fc08781108047 0x11340d3814708de 0xfe43c98aad05e2))))) (q (q (q (q (w 0x14dc01dc16b0076 0x1d2005c4670016 0x58c0df803b00ba 0x3c12b8add00ee) (w 0xce42f981f50bd2 0xee0b583f90faa 0xec366875900c1 0x8bc0b5800b0a26)) (q (w 0x2e1fc87930faa 0x2c3b081f50151 0x139a005c3390be6 0x65410a8249010e) (w 0x7d456e85d70726 0x201c0b58aad08de 0x1a8435186a70d4a 0x1e4c3ea822f0016))) (q (q (w 0xf14301854507f2 0x2c04087008017 0xd419c85f30042 0x5ac2e9400b800a) (w 0xfe43ea81e08043 0xc408d802480c3 0x123c066806a8063 0x1d601a800b0206)) (q (w 0x28a203bc0ab03e1 0x15e4028407580ea 0xd3c15e805280a3 0x2b40f685668103) (w 0x19dc46a80810dea 0x9d406780330df2 0x111c01a816d051e 0x2f437e86fb0d62)))) (q (q (q (w 0x123c1a281170106 0xfe43ea83f50a92 0x18dc2ba80bb006a 0xbe44cc899303d6) (w 0x2c002822f011e 0x1d434a86fb0d62 0x10c0134033806a 0x14117803310c6)) (q (w 0x1d437e86950016 0x6fc1564027806a 0x179c062843b004a 0x18c0ea821d0aee) (w 0x144c0b584c700ee 0x175c514802d028e 0x1e4c19c859d0042 0x40c1e2854507f2))) (q (q (w 0x2c01380b7006a 0x116423484c2804b 0x1740f781eb0962 0x57c03b80a100c6) (w 0xfe43c984c7045e 0x7a40b583c50a8a 0x7bc0f58a90805b 0xb434786a1100e)) (q (w 0x8bc05b8513004a 0x1e4c00584c7000a 0x40c0b5802707f2 0xac1474025806a) (w 0x78c1a281a7033e 0x180c1fc87d500c2 0x7ac147402d878a 0x131c11785130036)))))) (q (q (q (q (q (w 0x200dc6fb0d62 0x6c382806d10c6 0x45c016802b072a 0x1524117808d068a) (w 0x180c1fc87d507ea 0x1bf437d86b1078a 0x9437f88b90d2a 0x1401a800b004e)) (q (w 0x175c03483e08003 0x1cc01a857f008a 0x2005c00100fa 0x2622005c00b0556) (w 0x6600580010032 0x119a00dca470001 0x18c02c8257032a 0xf142a2822f00ee))) (q (q (w 0x175c010816b000a 0x58c000807d0036 0xd400c83390be6 0xce42f98125015e) (w 0x401a80190016 0xe64000c0010556 0x1402b80d0800b 0x32c01a833d0e62)) (q (w 0x5641e740058002 0x1932005c943131e 0x15c3188643012e 0x2504005801986ba) (w 0x1ac02780131076 0x108c055809d091e 0xcf432f80cb006a 0x32c01a8423014a)))) (q (q (q (w 0x250406380188017 0x1e4c247806b0026 0xd421180ab07f2 0x2942b3800b0cbe) (w 0xcf40028423016a 0x111c00080cb006a 0x6dc13b8304800b 0x2e34d86a3039a)) (q (w 0xcc425480ad0645 0x20cc223883b007e 0x15141ac800b0ace 0xfe41e288ff0f26) (w 0x401a800507ea 0x1bd41ae8636800b 0x1bec34a833d05f2 0x32c01a80050d62))) (q (q (w 0xa4c03240058002 0x17a402d809304ae 0x123c36287550ec2 0xc443b5800c8017) (w 0x2641e7894307be 0x74064839702ae 0x7d4028400d9076 0x53c29b82af052a)) (q (w 0x1f54247800d001e 0x108c055809d07f2 0x11042b38117009e 0x5ac06583f50a92) (w 0x95c151400d806a 0x95451d81f50033 0x3440b872f0d76 0x2ac02e800b02d6))))) (q (q (q (q (w 0xcf42118013022e 0x152400080cb088e 0x1f5419c859d07ea 0x2e01a800507f2) (w 0x1a8435180a70d4d 0x1f54247800b0d1e 0x2e01a800507f2 0x1674005807b0e01)) (q (w 0x1601a80050672 0x95c12a82450545 0x32c50184228017 0x20dc0118458801b) (w 0xfe43c986cd002e 0xbc037401382d6 0x401a8005001a 0x4c12a803a802f))) (q (q (w 0x45c02e800d002e 0x4065833d0846 0xd400283f50a92 0x76c267400d9452) (w 0x17cc3808071095a 0x1bd41ae86ff0672 0x1ebc19e81170c6e 0xf0c3d1800d0d2a)) (q (w 0xd400080050196 0x1b4c00585e8800b 0x159c3dd872f0e6a 0x108c220809d0156) (w 0x1e8c0348063009e 0x2e1e18583001e 0x552006c0150dd1 0x7c0a8401394f2)))) (q (q (q (w 0x78a006c035001a 0x2941428017848a 0xd41e183450b06 0x7e0b785668037) (w 0xddc2458aa1068d 0x58c00985af055e 0x23fc2c185f3001e 0xf0c19c825704aa)) (q (w 0x18c0fa85e907ea 0x1c041c880348027 0xd2010c6fb0d62 0x4418b402393de) (w 0x66c11184e28023 0x14a403081e30482 0x16c0fa85e90956 0xf1430183c30b06))) (q (q (w 0xd400d86a7004b 0x5c0f48252804f 0xd41e183450b06 0x6f40184017803e) (w 0x20b2015c1e303ca 0x5e0138005002e 0x22c27240279452 0x55404482af0482)) (q (w 0x12dc12b82550a52 0x2c02d85e90b06 0x1aec39788170786 0x123c01380cd00d2) (w 0x9e5148005006a 0x1a440b845d00b5 0x6e01380350036 0x56c12d88e30689))))))))) (q (q (q (q (q (q (w 0x56c0598443006a 0xd422180050036 0xb1c02d401b804e 0x9c01a802d8d4e) (w 0x56c419402f8036 0xd42218005005e 0xaa00dc01b004e 0x10e41b584e7048e)) (q (w 0x3c2b3800d11a2 0x2ac05a80b1022e 0x15242c18603013a 0xfd41e183c5068a) (w 0x7a013c48f006a 0x7e0138443001a 0x1400d80151059 0xcec0094015809e))) (q (q (w 0xd9429b4013806a 0x159c00987b5152e 0x2c0658629002a 0x7c0278453006a) (w 0x1ed2005c0050036 0x342b3801306b6 0xd400f800b0886 0x2e002801b08a6)) (q (w 0x361da83d51291 0x4e00b80cd0015 0x110c005815b1059 0x2e01a80050026) (w 0x94029804f0ef5 0xd41e185a302ee 0x1a9c00d83190016 0x90405c40138016)))) (q (q (q (w 0x28ec14985290112 0xf0c2c185a300b6 0x6ec34e80130d3e 0x1a3c00d80350d4e) (w 0x123c00580050d42 0x4c1ac801a8027 0xd4005802d0027 0x540ad8692802b)) (q (w 0xd400580130886 0x44359400b800a 0x246c07d838d0976 0x27411c804d079e) (w 0x4601a86f513de 0x1be402586190ced 0x1b3a008c0210022 0x101a009c1f5052e))) (q (q (w 0x248c042887b09d6 0xfd406587bf0ae6 0x8a40088021067a 0x1a5400280350dea) (w 0x168c03d40058016 0x2c01a87010786 0x16014800506b2 0x113422789fd0eb1)) (q (w 0x216c02087fc8017 0xce42f985e903ea 0x12416e4011806a 0x220200ac005024e) (w 0x149200bc1c906ca 0x23fc00b82cd0566 0x4940fa801507ea 0x140ae807d016a))))) (q (q (q (q (w 0x49c02f4015806a 0x73c4404017800a 0xb2c18383208037 0xdcc179807905de) (w 0x1efc2a480690036 0x3c1fa857311fe 0x17cc00583c30b06 0xe6c1ea80350672)) (q (w 0x2a9c0ae80b5078a 0x5409680171112 0x56229800500fa 0x3408283d70d55) (w 0x23fc30180db09ae 0xf1439f80e90f7e 0xe8c00b83dd07ea 0xd400a86eb00d2))) (q (q (w 0x57403e80b505aa 0xd94553400d800a 0x1cfc4d680690fb2 0x140ae807d016a) (w 0x3400080cb006a 0xb7400240018052 0xf1402a839a801b 0x57403e80b5024e)) (q (w 0x1400088ed002e 0x214a000c029001a 0x600080050396 0x964335877d0c9d) (w 0x601e8000800b 0x1be2003c0070785 0x2440258677020e 0x401a8023036a)))) (q (q (q (w 0x3651585011312 0x3416e80ed067d 0xe2006c03d0052 0xce41e185f30016) (w 0x5e1d4800c802b 0x19aa00dc40f0039 0xd412c866902c2 0x19dc2568012803b)) (q (w 0x74380804b0dfe 0x6c009c0350052 0x40018001001a 0x7400887008007) (w 0xf0c3d18a2b0baa 0xd400b81010006 0xe00683590052 0x1e02008c38b0a99))) (q (q (w 0x14c35680050196 0xda2002c319006a 0xd5c027884d1146 0x3401a8005090a) (w 0xd6c0258142800b 0x440808005097e 0xc64004804702ae 0x3400180010052)) (q (w 0x1600980291456 0xd3a004c0010d85 0x140048445040e 0x16001800d0002) (w 0xd412c80070ccd 0xa3c15140078002 0x18c02e825f052a 0x98c2f482d30b06)))))) (q (q (q (w 0x1bf437c83c3068a 0x1c35886fb0cb2 0x62004c03503ea 0x23c11a8a1f0156) (w 0x160c031800b001e 0xf0c2f480150be6 0x7d401480090672 0xa40338a2b006a)) (q (w 0x87a004c0050006 0xd3c1c0835507be 0x2400680010052 0x4040038a288003) (w 0x1fc21140078052 0x40400386950df2 0xa400180050002 0x32000c0291312))) (w 0x1e8001006e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h28 h32 h55 h59 h61 h62 h76 h95 h96 h97 h104 h112 h114 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1202 32),(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨Z406,(R Z1498 u125 125),Z2681,Z3951⟩,⟨Z670,(R u98 Z1839 98),(R u62 Z2977 62),Z4046⟩,⟨Z963,Z2093,Z3542,Z963⟩⟩,⟨⟨(R u65 Z127 65),Z1271,(R u112 Z2370 112),Z3882⟩,⟨Z516,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),Z3973⟩,⟨(R u95 Z756 95),(R Z1899 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4091⟩,⟨Z1032,(R u34 Z2134 34),Z3617,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R u28 Z1343 28),Z2513,Z3908⟩,⟨Z558,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2800 u114 114) u126 126),Z3997⟩,⟨(R u112 Z818 112),(R Z1980 u40 40),Z3327,Z4119⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨Z316,(R u32 (R u28 Z1407 28) 32),(R (R Z2641 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨Z634,Z1790,(R (R Z2933 u59 59) u61 61),Z4023⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 (R u104 Z2052 104) 112),Z3465,Z4154⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2254 112),Z3789,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,(R (R Z2328 u111 111) u125 125),Z3858⟩,⟨(R u1 Z423 1),(R u32 Z1503 32),(R Z2694 u114 114),Z3957⟩,⟨Z721,Z1867,Z2995,Z4053⟩,⟨(R u28 (R u18 Z972 18) 28),Z2100,Z3559,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨Z194,Z1282,(R u63 Z2398 63),Z3886⟩,⟨Z522,(R u32 (R u28 Z1618 28) 32),(R (R Z2752 u119 119) u125 125),Z3978⟩,⟨Z778,(R u34 Z1910 34),(R u62 Z3195 62),Z4099⟩,⟨Z1043,(R u98 Z2151 98),Z3635,Z1043⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3914⟩,⟨(R Z563 u76 76),Z1763,Z2872,Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 Z1985 104),Z3337,Z4125⟩,⟨(R u82 Z1107 82),Z2200,Z3733,(R u82 Z1107 82)⟩⟩,⟨⟨Z320,(R u28 Z1414 28),Z2647,(R Z3935 u76 76)⟩,⟨Z645,(R Z1795 u97 97),Z2946,Z4029⟩,⟨Z934,(R u104 Z2060 104),Z3491,Z4160⟩,⟨Z1182,(R u112 Z2266 112),Z3801,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1247,(R u62 Z2339 62),Z3868⟩,⟨(R u65 Z443 65),(R u62 Z1510 62),Z2710,Z3962⟩,⟨Z729,Z1881,(R (R Z3017 u114 114) u126 126),Z4059⟩,⟨(R u28 (R u18 Z985 18) 28),Z2109,Z3579,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨(R u1 Z211 1),(R u28 (R u18 Z1290 18) 28),(R u112 (R u104 Z2472 104) 112),Z3898⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),(R u62 Z2761 62),Z3983⟩,⟨(R u32 Z783 32),(R u98 Z1937 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4108⟩,⟨Z1053,(R u98 Z2158 98),Z3644,Z1053⟩⟩,⟨⟨Z302,(R u95 Z1384 95),(R u34 (R u18 Z2561 18) 34),(R Z3919 u76 76)⟩,⟨Z621,Z1768,(R (R (R Z2884 u40 40) u55 55) u64 64),Z4011⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 Z2041 104),Z3385,Z4130⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3745,(R u82 Z1120 82)⟩⟩,⟨⟨Z341,(R (R Z1470 u31 31) u61 61),Z2655,Z3940⟩,⟨Z651,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z938,Z2070,Z3505,Z938⟩,⟨Z1189,Z2285,Z3823,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1259,(R u112 Z2359 112),Z3876⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1592 95) 127),(R (R Z2724 u55 55) u61 61),Z3967⟩,⟨(R Z749 u31 31),Z1892,(R u28 Z3091 28),Z4063⟩,⟨(R u82 Z1012 82),Z2117,Z3596,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),Z2488,Z3902⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),Z2776,Z3991⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),Z3319,Z4112⟩,⟨Z1069,Z2170,Z3670,Z1069⟩⟩,⟨⟨Z309,(R u32 (R u28 Z1400 28) 32),(R (R Z2616 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨Z630,Z1780,Z2920,Z4017⟩,⟨(R u82 Z903 82),(R u112 (R u104 Z2045 104) 112),Z3460,Z4145⟩,⟨Z1130,Z2231,Z3773,Z1130⟩⟩,⟨⟨Z347,(R u95 Z1484 95),Z2673,Z3945⟩,⟨Z659,(R u98 Z1827 98),(R u62 Z2966 62),Z4040⟩,⟨Z952,Z2083,Z3524,Z952⟩,⟨(R u32 Z1196 32),(R Z2300 u61 61),Z3829,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1205,(R Z2324 u111 111),Z3837⟩,⟨(R u1 Z417 1),Z1500,Z2682,Z3953⟩,⟨Z694,Z1852,(R u62 Z2978 62),Z4047⟩,⟨Z964,Z2094,Z3543,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R Z2380 u126 126),Z3883⟩,⟨Z517,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),Z3975⟩,⟨Z761,(R Z1900 u97 97),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4093⟩,⟨Z1037,(R u34 Z2137 34),Z3619,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R u28 Z1344 28),Z2525,Z3910⟩,⟨(R Z559 u76 76),Z1746,(R (R Z2804 u114 114) u126 126),Z3998⟩,⟨(R (R Z824 u76 76) u96 96),(R (R Z1982 u40 40) u55 55),Z3328,Z4120⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨Z317,(R u32 (R u28 Z1411 28) 32),(R (R Z2642 u119 119) u123 123),(R Z3930 u76 76)⟩,⟨Z637,Z1791,(R (R Z2934 u59 59) u61 61),Z4024⟩,⟨Z917,(R u112 (R u104 Z2054 104) 112),Z3467,Z4156⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2255 112),Z3793,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1236,Z2329,Z3860⟩,⟨(R u1 Z424 1),(R u62 (R u32 Z1504 32) 62),(R Z2696 u114 114),Z3958⟩,⟨Z722,Z1874,Z3001,Z4054⟩,⟨(R u18 Z974 18),Z2102,Z3560,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1285,(R u63 Z2399 63),(R Z3895 u76 76)⟩,⟨Z524,(R u32 (R u28 Z1623 28) 32),Z2753,Z3979⟩,⟨Z779,(R u34 Z1922 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4103⟩,⟨Z1044,(R u98 Z2152 98),Z3639,Z1044⟩⟩,⟨⟨(R Z295 u66 66),(R u95 Z1378 95),(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z618,Z1764,(R (R (R Z2880 u40 40) u55 55) u64 64),Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),Z3339,Z4127⟩,⟨(R u82 Z1108 82),Z2211,Z3735,(R u82 Z1108 82)⟩⟩,⟨⟨Z322,Z1447,Z2652,(R Z3936 u76 76)⟩,⟨Z646,(R Z1796 u97 97),Z2948,Z4030⟩,⟨Z935,Z2064,Z3495,Z4162⟩,⟨(R u32 Z1184 32),Z2276,Z3803,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,(R Z2351 u48 48),Z3873⟩,⟨(R u65 Z446 65),(R u62 (R u32 Z1513 32) 62),Z2719,Z3963⟩,⟨Z735,Z1886,Z3071,Z4060⟩,⟨(R u82 Z997 82),(R Z2112 u97 97),Z3589,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R u112 (R u104 Z2476 104) 112),Z3899⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),(R u62 Z2762 62),Z3984⟩,⟨(R u32 Z785 32),(R u104 (R u98 Z1942 98) 104),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4109⟩,⟨Z1058,(R u98 Z2160 98),Z3649,Z1058⟩⟩,⟨⟨Z305,(R (R Z1391 u92 92) u123 123),Z2594,(R Z3920 u76 76)⟩,⟨Z622,Z1769,(R u104 Z2897 104),Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u104 Z2042 104) 112),Z3392,Z4131⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3756,(R u82 Z1121 82)⟩⟩,⟨⟨Z342,(R (R Z1471 u31 31) u61 61),Z2664,Z3941⟩,⟨Z653,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨Z940,Z2076,Z3506,Z940⟩,⟨(R u32 Z1190 32),Z2294,Z3826,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1260,Z2362,Z3877⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1594 95) 127),(R (R Z2726 u55 55) u61 61),Z3969⟩,⟨(R Z750 u31 31),Z1893,(R (R Z3092 u59 59) u64 64),Z4079⟩,⟨Z1023,(R u34 Z2119 34),Z3613,Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2499,Z3904⟩,⟨Z554,(R u98 Z1735 98),Z2782,Z3993⟩,⟨(R u32 Z794 32),Z1958,Z3321,Z4114⟩,⟨Z1070,Z2179,Z3684,Z1070⟩⟩,⟨⟨Z310,(R u32 (R u28 Z1401 28) 32),(R (R Z2619 u55 55) u59 59),(R Z3924 u76 76)⟩,⟨Z631,Z1781,Z2921,Z4018⟩,⟨(R u82 Z906 82),(R u112 (R u104 Z2046 104) 112),Z3462,Z4147⟩,⟨Z1132,Z2233,Z3774,Z1132⟩⟩,⟨⟨(R Z378 u40 40),(R u95 Z1485 95),Z2678,Z3947⟩,⟨Z663,(R u98 Z1828 98),Z2969,Z4042⟩,⟨Z953,Z2086,Z3536,Z953⟩,⟨(R u32 Z1197 32),(R Z2302 u61 61),Z3830,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1232 u96 96),(R (R Z2325 u111 111) u125 125),Z3849⟩,⟨(R u1 Z420 1),(R u32 Z1501 32),Z2690,Z3955⟩,⟨Z719,Z1854,Z2989,Z4048⟩,⟨Z966,Z2096,Z3546,Z966⟩⟩,⟨⟨(R u65 Z129 65),Z1277,(R u63 Z2394 63),Z3884⟩,⟨Z518,(R (R u95 Z1600 95) u96 96),(R Z2749 u119 119),Z3976⟩,⟨(R Z772 u111 111),(R Z1901 u97 97),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4095⟩,⟨Z1038,(R u98 Z2145 98),Z3620,Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R u28 Z1349 28),(R (R Z2537 u97 97) u114 114),Z3912⟩,⟨(R Z560 u76 76),Z1751,(R (R Z2805 u114 114) u126 126),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1983 u40 40) u55 55),Z3333,Z4121⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨Z318,(R u32 (R u28 Z1412 28) 32),(R (R Z2645 u119 119) u123 123),(R Z3932 u76 76)⟩,⟨Z638,Z1792,(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨Z922,(R u112 (R u104 Z2055 104) 112),Z3488,Z4158⟩,⟨(R (R Z1155 u31 31) u55 55),Z2257,Z3799,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1239,(R u62 Z2335 62),Z3861⟩,⟨(R u1 Z426 1),Z1506,(R Z2699 u114 114),Z3959⟩,⟨Z724,Z1877,Z3007,Z4055⟩,⟨(R u28 (R u18 Z981 18) 28),Z2103,Z3574,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R u1 Z206 1),Z1286,(R u63 Z2401 63),Z3896⟩,⟨Z525,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 Z2755 62),Z3981⟩,⟨(R u32 Z780 32),(R u104 (R u98 Z1932 98) 104),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4104⟩,⟨Z1046,(R u98 Z2154 98),Z3641,Z1046⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1379 95),(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z619,Z1765,(R (R Z2881 u55 55) u64 64),Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 (R u104 Z2039 104) 112),Z3341,Z4128⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3738,(R u82 Z1109 82)⟩⟩,⟨⟨Z323,Z1455,Z2653,(R Z3937 u76 76)⟩,⟨Z647,Z1799,Z2958,Z4031⟩,⟨Z936,Z2065,Z3496,Z4163⟩,⟨Z1186,Z2281,Z3806,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,(R u112 Z2356 112),Z3874⟩,⟨(R u65 Z447 65),(R u62 (R u32 Z1515 32) 62),(R (R Z2721 u55 55) u61 61),Z3964⟩,⟨(R Z747 u31 31),Z1887,Z3085,Z4061⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),Z3591,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u28 (R u18 Z1299 18) 28),(R u112 (R u104 Z2479 104) 112),Z3900⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),(R u62 Z2767 62),Z3985⟩,⟨Z788,(R u104 (R u98 Z1943 98) 104),Z3317,Z4110⟩,⟨Z1059,(R u98 Z2163 98),Z3651,Z1059⟩⟩,⟨⟨Z307,(R u32 (R u28 Z1395 28) 32),Z2610,(R Z3921 u76 76)⟩,⟨Z625,Z1777,(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z2043 104),Z3445,Z4141⟩,⟨Z1126,Z2223,Z3763,Z1126⟩⟩,⟨⟨Z344,(R (R Z1473 u31 31) u61 61),Z2665,Z3943⟩,⟨Z654,(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨Z941,Z2077,Z3517,Z941⟩,⟨(R u32 Z1191 32),(R Z2297 u61 61),Z3827,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,Z2364,Z3880⟩,⟨Z512,(R u127 (R u95 Z1595 95) 127),Z2732,Z3970⟩,⟨Z751,Z1894,Z3111,Z4081⟩,⟨Z1025,(R u34 Z2122 34),Z3614,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2511,Z3906⟩,⟨Z556,(R u98 Z1736 98),Z2783,Z3994⟩,⟨(R u112 Z807 112),Z1971,Z3323,Z4116⟩,⟨(R u18 Z1077 18),Z2185,Z3686,(R u18 Z1077 18)⟩⟩,⟨⟨Z314,(R u28 Z1404 28),(R (R Z2620 u55 55) u59 59),(R Z3926 u76 76)⟩,⟨Z632,Z1782,Z2922,Z4020⟩,⟨(R u82 Z907 82),(R u104 Z2047 104),Z3463,Z4149⟩,⟨Z1141,(R u112 Z2250 112),Z3784,Z1141⟩⟩,⟨⟨(R u104 Z383 104),(R u95 Z1487 95),Z2679,Z3949⟩,⟨Z664,(R u104 (R u98 Z1836 98) 104),(R u62 Z2971 62),Z4044⟩,⟨Z961,Z2089,Z3539,Z961⟩,⟨(R u32 Z1199 32),Z2307,Z3832,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1233 u96 96),(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨(R u1 Z421 1),(R u32 Z1502 32),Z2691,Z3956⟩,⟨Z720,Z1866,Z2994,Z4051⟩,⟨(R u18 Z971 18),Z2097,Z3553,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u63 Z2396 63),Z3885⟩,⟨Z519,(R u32 (R u28 Z1617 28) 32),(R (R Z2750 u119 119) u125 125),Z3977⟩,⟨Z777,Z1905,(R u62 Z3194 62),Z4097⟩,⟨Z1039,(R u98 Z2148 98),Z3632,Z1039⟩⟩,⟨⟨(R u65 Z239 65),Z1355,(R (R Z2538 u97 97) u114 114),Z3913⟩,⟨(R Z561 u76 76),Z1752,Z2859,Z4006⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1984 u55 55),Z3335,Z4122⟩,⟨(R u18 Z1094 18),Z2198,Z3722,(R u18 Z1094 18)⟩⟩,⟨⟨Z319,(R u32 (R u28 Z1413 28) 32),(R (R Z2646 u119 119) u123 123),(R Z3934 u76 76)⟩,⟨Z643,(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),Z4028⟩,⟨Z924,(R u112 (R u104 Z2057 104) 112),Z3489,Z4159⟩,⟨(R u95 Z1166 95),(R u112 Z2261 112),Z3800,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1242,(R u62 Z2337 62),Z3866⟩,⟨(R u65 Z440 65),(R u62 Z1507 62),Z2700,Z3961⟩,⟨Z726,Z1880,(R (R Z3016 u114 114) u126 126),Z4057⟩,⟨(R u18 Z983 18),Z2106,Z3575,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R u63 Z2402 63),Z3897⟩,⟨Z528,(R u34 (R u1 Z1663 1) 34),Z2756,Z3982⟩,⟨Z782,(R u98 Z1936 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4106⟩,⟨Z1048,(R u98 Z2157 98),Z3642,Z1048⟩⟩,⟨⟨Z300,Z1381,(R u34 (R u18 Z2560 18) 34),(R Z3918 u76 76)⟩,⟨Z620,Z1766,(R (R (R Z2883 u40 40) u55 55) u64 64),Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z2040 104),Z3384,Z4129⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3739,(R u82 Z1119 82)⟩⟩,⟨⟨Z330,(R (R Z1469 u31 31) u61 61),Z2654,(R Z3938 u76 76)⟩,⟨Z648,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4032⟩,⟨Z937,Z2067,Z3498,Z4165⟩,⟨(R u32 Z1187 32),Z2283,Z3813,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1256,(R u112 Z2357 112),Z3875⟩,⟨(R u65 Z449 65),(R u62 (R u32 Z1516 32) 62),(R (R Z2722 u55 55) u61 61),Z3965⟩,⟨(R Z748 u31 31),Z1888,(R u28 Z3087 28),Z4062⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3595,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u28 (R u18 Z1303 18) 28),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3901⟩,⟨Z532,(R u34 Z1719 34),(R u62 Z2768 62),Z3986⟩,⟨(R u32 Z789 32),(R u104 (R u98 Z1944 98) 104),Z3318,Z4111⟩,⟨Z1065,Z2166,Z3668,Z1065⟩⟩,⟨⟨Z308,(R u32 (R u28 Z1399 28) 32),(R (R Z2615 u55 55) u59 59),(R Z3922 u76 76)⟩,⟨Z628,Z1778,Z2912,Z4014⟩,⟨(R u82 Z902 82),(R u104 Z2044 104),Z3451,Z4143⟩,⟨Z1129,Z2226,Z3765,Z1129⟩⟩,⟨⟨Z345,(R u95 Z1476 95),Z2671,Z3944⟩,⟨Z657,(R u104 (R u98 Z1826 98) 104),Z2965,Z4039⟩,⟨Z950,Z2080,Z3521,Z950⟩,⟨Z1192,(R Z2299 u61 61),Z3828,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,(R u112 Z2368 112),Z3881⟩,⟨Z513,(R u127 (R u95 Z1597 95) 127),Z2736,Z3971⟩,⟨(R u95 Z753 95),Z1898,(R (R Z3118 u123 123) u128 128),Z4083⟩,⟨Z1027,(R u34 Z2128 34),Z3615,Z1027⟩⟩,⟨⟨(R u65 Z232 65),Z1341,Z2512,Z3907⟩,⟨Z557,(R u98 Z1739 98),Z2789,Z3996⟩,⟨(R u112 Z812 112),(R (R Z1979 u40 40) u55 55),Z3325,Z4118⟩,⟨(R u18 Z1081 18),(R Z2191 u59 59),Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨Z315,(R u32 (R u28 Z1406 28) 32),Z2623,(R Z3928 u76 76)⟩,⟨Z633,Z1789,Z2932,Z4022⟩,⟨(R u82 Z910 82),(R u112 (R u104 Z2051 104) 112),Z3464,Z4153⟩,⟨(R (R Z1151 u31 31) u55 55),Z2252,Z3787,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z400,Z1490,Z2680,Z3950⟩,⟨Z665,(R u104 (R u98 Z1837 98) 104),(R u62 Z2972 62),Z4045⟩,⟨Z962,Z2091,Z3540,Z962⟩,⟨(R u32 Z1200 32),Z2311,Z3833,(R u32 Z1200 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
