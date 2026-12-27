import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 133055538421906) (lf 3211559)) (node (lf 87420906365063) (lf 63225878437907) (lf 6375989279) (lf 3318163)) (node (lf 10330573015638421454868) (lf 4094009373) (lf 130307900334283) (lf 9663963152)) (node (lf 2214846489) (lf 129207314800843) (lf 13872528070710125199448) (lf 12215148598))) (node (node (node (lf 79187223900077411688054791) (lf 126458870415456) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703019) (lf 118211661586583) (lf 3506487)) (node (lf 7674638256168252850316) (lf 4094074901) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 50031738707987) (lf 175930450772000) (lf 15906726061) (lf 10603446296)) (node (lf 88521357631633) (lf 12322848423588720623686) (lf 1056863) (lf 15704809578))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 3288686607) (lf 66526963769369) (lf 3178821)) (node (lf 15944596496403) (lf 101717107957911) (lf 128108608643271) (lf 3408241)) (node (lf 8043492070650799079562) (lf 14430101703) (lf 132506990543024) (lf 86871887822876)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 3350935) (lf 131953610063926))) (node (node (lf 95118293082253) (lf 7583703081) (lf 120410684874907) (lf 3162451)) (node (lf 47832447049751) (lf 32439015923739) (lf 132506789404841) (lf 3424633)) (node (lf 10551960966121102950414) (lf 1712265) (lf 134156727763122) (lf 10603487262)) (node (lf 127005875314855) (lf 63228026200147) (lf 3391773) (lf 14630469699)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 7852466261) (lf 3408175)) (node (lf 113810124955783) (lf 133602945179827) (lf 12987084341976450662432) (lf 3490145)) (node (lf 32437673631771) (lf 12685107357) (lf 129758144512202) (lf 9664225296)) (node (lf 6509830175) (lf 119860593516682) (lf 136905641238745) (lf 13825064995))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 972895731106496662) (lf 3440955)) (node (lf 1812111379) (lf 16443154611) (lf 133056612294818) (lf 3359083)) (node (lf 87421711769747) (lf 811075) (lf 62129722695729) (lf 12482723864)) (node (lf 88521290514576) (lf 114912858300615) (lf 1056889) (lf 16241680498))) (node (node (lf 9597722763) (lf 166029477363726) (lf 16711950553) (lf 3162439)) (node (lf 17044108140563) (lf 12282290327) (lf 1044962122311188646) (lf 3506545)) (node (lf 10478020867438799962124) (lf 14430036103) (lf 64329148555315) (lf 102265050841116)) (node (lf 1482921) (lf 15101206735) (lf 3547567) (lf 113262180548666))) (node (node (lf 43432789811215) (lf 97318323159184) (lf 1794205) (lf 3359063)) (node (lf 100615985488019) (lf 1414162721943142426) (lf 136905372803241) (lf 3219847)) (node (lf 10805829783) (lf 1044953874766020744) (lf 66528306159669) (lf 10603749406)) (node (lf 1384489) (lf 63227757748243) (lf 3473695) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 123159932829786) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 47834326425623) (lf 3522863)) (node (lf 44533509398537) (lf 133602945163411) (lf 15101272273) (lf 3260771)) (node (lf 32437539397643) (lf 1532063) (lf 129207784521898) (lf 123154966773776)) (node (lf 2214830097) (lf 5167996941) (lf 136905573990584) (lf 14630469667))) (node (node (node (lf 13355901063) (lf 16241279077) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 53332287348821) (lf 3277117)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 958565) (lf 3506539)) (node (lf 120407060603027) (lf 1630279) (lf 13577380161132188794928) (lf 14630469656)) (node (lf 319523) (lf 114363102478478) (lf 3162371) (lf 12214362166))) (node (node (lf 10403045515) (lf 401453) (lf 50033349713947) (lf 3293515)) (node (lf 47830836387863) (lf 101717040857256) (lf 66528037642343) (lf 3424627)) (node (lf 10537312397) (lf 127007486173319) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 3691323431) (lf 123709085573265) (lf 3211535) (lf 12483076154))) (node (node (lf 5301723147) (lf 1466419) (lf 6510338135) (lf 3490135)) (node (lf 118208171532423) (lf 846779546229620890) (lf 59930565173291) (lf 3408255)) (node (lf 10671546511) (lf 58829979623499) (lf 13724918087123332661300) (lf 123155906297886)) (node (lf 7046832169) (lf 102158438020455122562727954) (lf 3244321) (lf 119860592590926)))) (node (node (node (node (lf 2617368583) (lf 131956025983066) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 12617996333166656798742) (lf 3359031)) (node (lf 97317584773261) (lf 8929061900174174208146) (lf 1859683) (lf 3424615)) (node (lf 50029859659795) (lf 175925887369248) (lf 59930564993069) (lf 131951059927056)) (node (lf 53328528744465) (lf 44535523139599) (lf 2007277) (lf 1335397))) (node (node (node (lf 92368641532038) (lf 133056342933606) (lf 92368641532038) (lf 92368641532038)) (lf 15906250925) (lf 66526426882073) (lf 3473729)) (node (lf 12013723795) (lf 170427993702422) (lf 1612345848116297798) (lf 3309933)) (node (lf 120407194820747) (lf 56630687883271) (lf 132506789224625) (lf 15704342552)) (node (lf 1368227) (lf 53331750412365) (lf 3260675) (lf 123157516910646))) (node (node (lf 13624369291) (lf 401425) (lf 12765570287405265141786) (lf 3457359)) (node (lf 47830836371475) (lf 1531963) (lf 13282160193960349040680) (lf 3277173)) (node (lf 17044242358287) (lf 1908935) (lf 134706483716275) (lf 128653330300956)) (node (lf 6912663591) (lf 16174948497) (lf 3293463) (lf 133053390143546))) (node (node (lf 5301854223) (lf 63225475784723) (lf 6376087631) (lf 3440987)) (node (lf 963857191810515078) (lf 4094124061) (lf 1630362445917470762) (lf 3539327)) (node (lf 18144022470673) (lf 58829979607051) (lf 16712114357) (lf 131951999451166)) (node (lf 15637749927) (lf 133605361344659) (lf 3227941) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159664394326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 1089990970954113170) (lf 3195179)) (node (lf 113809185431687) (lf 92484965266054652776169490) (lf 1843297) (lf 3375457)) (node (lf 10330573015638421454856) (lf 11658617006051033448476) (lf 130307900334251) (lf 10939924496)) (node (lf 53328528793625) (lf 120410416439435) (lf 1693423836756607080) (lf 12482723875))) (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 4094009387) (lf 118761685926086) (lf 3522871)) (node (lf 7674638256168252850312) (lf 7852236853) (lf 133606435250403) (lf 3211625)) (node (lf 50031738707979) (lf 581699) (lf 16175177901) (lf 286744)) (node (lf 123705863954589) (lf 12322848423588720623630) (lf 25636634718) (lf 16107044899))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 3288653839) (lf 15101272279) (lf 3227973)) (node (lf 46731190542357) (lf 12416639143) (lf 127558852821190) (lf 3441009)) (node (lf 1286173) (lf 15503843527) (lf 132506722107568) (lf 10469269532)) (node (lf 1384611) (lf 62128917192721) (lf 3449251) (lf 133053121708086))) (node (node (lf 94568470126730) (lf 7583703057) (lf 120410617757850) (lf 3277139)) (node (lf 47832446984199) (lf 1414163272303001642) (lf 16712016103) (lf 3449251)) (node (lf 10551960965571011592206) (lf 1908953) (lf 133605831098546) (lf 10940039198)) (node (lf 127004935774343) (lf 63227623530515) (lf 3359007) (lf 15033172035)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 3959775243) (lf 1761367) (lf 3440943)) (node (lf 711647915559436422) (lf 102816485367955) (lf 12987084341976450596896) (lf 3514795)) (node (lf 50029859676187) (lf 12685058205) (lf 129758144512170) (lf 113259361976336)) (node (lf 18143888220177) (lf 128657491845258) (lf 136905641238713) (lf 13825761358))) (node (node (node (lf 11208351879) (lf 15435874405) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 118761685827734) (lf 3473723)) (node (lf 1812127763) (lf 12685090997) (lf 827491) (lf 3391851)) (node (lf 87421711769739) (lf 827469) (lf 62129454063665) (lf 548888)) (node (lf 123156108132508) (lf 113813078204559) (lf 8657969249) (lf 16643981347))) (node (node (lf 10403029131) (lf 166029477330958) (lf 1794139) (lf 3211591)) (node (lf 30238247673875) (lf 828762948696850582) (lf 127558852591782) (lf 3539313)) (node (lf 10805813403) (lf 15503777927) (lf 64329148424243) (lf 10469531676)) (node (lf 1482925) (lf 16174948559) (lf 3383707) (lf 117660227125306))) (node (node (lf 5301739535) (lf 131953275011240) (lf 1843357) (lf 3408215)) (node (lf 118208171532435) (lf 12685107371) (lf 16175145129) (lf 3416479)) (node (lf 10805829775) (lf 1663051) (lf 64329148440629) (lf 113260301500446)) (node (lf 3288670247) (lf 63228026183699) (lf 3490079) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 12617996333166656897094) (lf 3162419)) (node (lf 82209907429036952849072136) (lf 133603213598867) (lf 15101272225) (lf 3309923)) (node (lf 50029725442059) (lf 1499295) (lf 1941613) (lf 9664503824)) (node (lf 53328528777233) (lf 7315529805) (lf 1121530463204868280) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 66526426882133) (lf 3350935)) (node (lf 5570256915) (lf 1499191) (lf 1892455) (lf 3539307)) (node (lf 102814874558603) (lf 56630687948871) (lf 13577380161131920359472) (lf 15033171992)) (node (lf 352291) (lf 114363102445710) (lf 3187075) (lf 113261912113206))) (node (node (lf 11476787339) (lf 7583703085) (lf 1558297154224275530) (lf 3342667)) (node (lf 30238247673863) (lf 136351858475188) (lf 62129454243881) (lf 3473779)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 6912548903) (lf 132505178595473) (lf 3490065) (lf 126456320278586))) (node (node (lf 2080497671) (lf 32439284441139) (lf 6510338127) (lf 3539287)) (node (lf 118209782210711) (lf 1548349) (lf 59930564976683) (lf 3441023)) (node (lf 720663361889681550) (lf 58829979639883) (lf 16712114419) (lf 10604027934)) (node (lf 7046766601) (lf 133605361377491) (lf 3293473) (lf 123159127523406)))) (node (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 837764100167843978) (lf 12617996332616565440534) (lf 3408183)) (node (lf 6493974569610265067656) (lf 1482805) (lf 63229100089443) (lf 3457383)) (node (lf 32437673615371) (lf 175930450870320) (lf 13429734148748914294828) (lf 133050571571216)) (node (lf 6509830169) (lf 44535523106831) (lf 2007229) (lf 15435874339))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 66526963769429) (lf 3506497)) (node (lf 14161207443) (lf 170427993604118) (lf 1612345848116297766) (lf 3342701)) (node (lf 120409073901723) (lf 12027664488512300269574) (lf 132506990739664) (lf 16107044888)) (node (lf 1400995) (lf 62128917192783) (lf 3285391) (lf 12214640694))) (node (node (lf 13624500363) (lf 925745) (lf 14698569931) (lf 3490127)) (node (lf 47832446984211) (lf 33539064487979) (lf 13282196226605860028456) (lf 3342709)) (node (lf 86441664234464075638292494) (lf 1630345) (lf 133605898215603) (lf 131951865233436)) (node (lf 6912532487) (lf 132506252353681) (lf 3490073) (lf 136351925076026))) (node (node (lf 81605370651179753903570950) (lf 32439284424723) (lf 6376087583) (lf 3473755)) (node (lf 963870386419851410) (lf 33539064504349) (lf 13355929156955920744490) (lf 9663873040)) (node (lf 2214846493) (lf 99739700883462732043010058) (lf 136355885498548) (lf 133051511095326)) (node (lf 12416589993) (lf 133055538446547) (lf 3260709) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 3959791659) (lf 5973385299) (lf 3309867)) (node (lf 113810124972175) (lf 92487031301390908245950482) (lf 53332287299617) (lf 3440993)) (node (lf 1269787) (lf 12685107381) (lf 130307900137643) (lf 100065222246416)) (node (lf 2214846481) (lf 129206509461643) (lf 1693423836756607064) (lf 12483584058))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 972895731106496662) (lf 3359035)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 128658297348258) (lf 3309929)) (node (lf 85231410240267290920763402) (lf 614467) (lf 131957302050988) (lf 1335320)) (node (lf 123705863954577) (lf 12322848423588720590862) (lf 8658034801) (lf 16107462768))) (node (node (node (lf 5033385995) (lf 136355548954736) (lf 5033385995) (lf 5033385995)) (lf 2886000655) (lf 136904298930391) (lf 3293509)) (node (lf 12080816274) (lf 12416639127) (lf 127558852821158) (lf 3457393)) (node (lf 33537319477275) (lf 13893165191) (lf 1085497268139327664) (lf 10940022812)) (node (lf 1482915) (lf 12396644407632502292496) (lf 3482023) (lf 136351656640566))) (node (node (lf 1171471) (lf 132503030833297) (lf 1843419) (lf 3293523)) (node (lf 84023517438318590189256710) (lf 1414163272303001626) (lf 136904835915945) (lf 3539321)) (node (lf 10805829787) (lf 1777801) (lf 2007157) (lf 100066161770526)) (node (lf 127005875298439) (lf 63228026216531) (lf 3408159) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 7181131819) (lf 48934106587159) (lf 3457327)) (node (lf 927820697673220230) (lf 133603213615283) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 32437539397651) (lf 12684992669) (lf 129758144315562) (lf 117657408552976)) (node (lf 2214830105) (lf 5436448843) (lf 136905574121688) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15704342629) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 118211594469526) (lf 3506491)) (node (lf 3422740499) (lf 12416622741) (lf 860261) (lf 3441003)) (node (lf 120407194837147) (lf 827477) (lf 13577380161132188991568) (lf 13825064984)) (node (lf 123156108116112) (lf 114363102478534) (lf 1056881) (lf 16644333688))) (node (node (lf 11476770955) (lf 166029074677774) (lf 52232909905947) (lf 3342663)) (node (lf 17044108140551) (lf 136901614297269) (lf 127008761233574) (lf 3359091)) (node (lf 10537361549) (lf 127008023109831) (lf 63228563054643) (lf 113260167282716)) (node (lf 98967590600866) (lf 14027448465) (lf 3522823) (lf 119859250413626))) (node (node (lf 2080497675) (lf 131953275011216) (lf 15034171548) (lf 3424599)) (node (lf 118209782145171) (lf 12550824107) (lf 16712016041) (lf 3359103)) (node (lf 10671579287) (lf 50033081294923) (lf 66528305913909) (lf 117658348077086)) (node (lf 7046766631) (lf 102157552558725185994768402) (lf 3522847) (lf 16643981379)))) (node (node (node (node (lf 1006706695) (lf 126458467762266) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 12617996333166656897046) (lf 3277107)) (node (lf 88520417992841) (lf 6863008549520194945170) (lf 15101206689) (lf 3342691)) (node (lf 50031738724379) (lf 12483739806) (lf 62129722712141) (lf 126453501706256)) (node (lf 6509830173) (lf 1695823) (lf 136904768684216) (lf 15033172003))) (node (node (node (lf 7305658333200028598407) (lf 128658296356966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 66526963769431) (lf 3375425)) (node (lf 5570453523) (lf 1396146124410372118) (lf 57731273482279) (lf 3178861)) (node (lf 120407060603019) (lf 47834057990151) (lf 132507057856721) (lf 827416)) (node (lf 417827) (lf 113813011087502) (lf 3195139) (lf 117659958689846))) (node (node (lf 13624270987) (lf 401449) (lf 1558297154224275482) (lf 3359055)) (node (lf 47832447000599) (lf 136351858475176) (lf 66527500754985) (lf 3506547)) (node (lf 1302559) (lf 1712327) (lf 1666395090623021106) (lf 10469810204)) (node (lf 56628540153895) (lf 16175079633) (lf 3162391) (lf 128655343566906))) (node (node (lf 43432789794823) (lf 63225610018867) (lf 6510338079) (lf 3359067)) (node (lf 118209782145159) (lf 4094124085) (lf 58830516477995) (lf 3473791)) (node (lf 1318945) (lf 50033081278475) (lf 136905641320629) (lf 126454441230366)) (node (lf 11879653543) (lf 120410953375891) (lf 3178789) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 1053944578930204834) (lf 119311441748167) (lf 3424567)) (node (lf 7674566190327676371080) (lf 4094074931) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 50029859659787) (lf 175930450870304) (lf 16175177963) (lf 136349106503696)) (node (lf 6509830161) (lf 52232104534031) (lf 1941693) (lf 15436374118))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 53332287332377) (lf 3522881)) (node (lf 14161240211) (lf 1396146124410372118) (lf 1612345848116068390) (lf 3285391)) (node (lf 120409073868947) (lf 12027736546106338197510) (lf 132506990739632) (lf 16241279000)) (node (lf 1466531) (lf 53331750412305) (lf 3293443) (lf 126456051843126))) (node (node (lf 7453250302387237781643) (lf 7583703057) (lf 14698569883) (lf 3539279)) (node (lf 30238650327047) (lf 33539064487963) (lf 136905372803303) (lf 3252619)) (node (lf 10551960966121102983190) (lf 1777873) (lf 134156727894226) (lf 133051376877596)) (node (lf 56628540137479) (lf 1728595) (lf 3522841) (lf 13825065027))) (node (node (lf 87420906365067) (lf 63225878470707) (lf 6376054863) (lf 3490139)) (node (lf 963870385950048390) (lf 33539064438813) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 53328528793629) (lf 99740291179273090748661770) (lf 2039929) (lf 136350046027806)) (node (lf 12416524425) (lf 119861130453138) (lf 3309861) (lf 133054732320846))))) (node (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 7181017131) (lf 7852433491) (lf 3359023)) (node (lf 113810124955787) (lf 92487031319405306755432466) (lf 12987084341976450662480) (lf 3473761)) (node (lf 17044376608779) (lf 12685107373) (lf 129207851638955) (lf 102264245534736)) (node (lf 53328528793617) (lf 129207314768011) (lf 1693423836756508760) (lf 1335363))) (node (node (node (lf 11208302727) (lf 133055940280416) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 118761685926038) (lf 3391803)) (node (lf 1204243) (lf 12685058227) (lf 133056343859362) (lf 3342697)) (node (lf 85232590831888008332066826) (lf 680003) (lf 1974385) (lf 12214255640)) (node (lf 123705863938193) (lf 12322848423038629232654) (lf 8658034785) (lf 16241279011))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 166029477363750) (lf 16711885015) (lf 3342661)) (node (lf 1237015) (lf 12282388647) (lf 1044962122311188646) (lf 3482023)) (node (lf 10478020867438799962132) (lf 15503909063) (lf 1990771) (lf 100066027552796)) (node (lf 1417385) (lf 12396716473473078755344) (lf 3514795) (lf 12482797626))) (node (node (lf 2080514063) (lf 132503030800529) (lf 15101288605) (lf 3342675)) (node (lf 84023517546404981246148614) (lf 1414163272302936090) (lf 16712081641) (lf 3187075)) (node (lf 88521357582479) (lf 1908873) (lf 66528306159701) (lf 102265185058846)) (node (lf 819747502366670982) (lf 50033618214931) (lf 3440927) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 7181000715) (lf 48934106488855) (lf 3506479)) (node (lf 1187857) (lf 133603213631667) (lf 12987084341976047943712) (lf 3162467)) (node (lf 50029725442067) (lf 1532087) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 53328528777241) (lf 7315497035) (lf 136905574121656) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 16107044965) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 1777753) (lf 3522875)) (node (lf 5570224147) (lf 16443187381) (lf 893029) (lf 3457387)) (node (lf 102814874558611) (lf 1459221260487196738) (lf 13577380161132188991536) (lf 14362001432)) (node (lf 1335331) (lf 936862535504150670) (lf 1056865) (lf 102266795671606))) (node (node (lf 13624254603) (lf 1450033) (lf 52232909840411) (lf 3244363)) (node (lf 30238650343447) (lf 136901614297257) (lf 1908841) (lf 3391859)) (node (lf 10805813389) (lf 118211393151111) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 1368103) (lf 132506252353743) (lf 3162383) (lf 123157785346106))) (node (node (lf 43432789794827) (lf 131953274978448) (lf 6510338139) (lf 3473751)) (node (lf 100615985488007) (lf 12550758555) (lf 1925227) (lf 3383707)) (node (lf 10671579279) (lf 58829174317131) (lf 13724904574675183108148) (lf 119857371365406)) (node (lf 3288670217) (lf 102158438002440724053245970) (lf 3178785) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 12617969311018801217558) (lf 3309875)) (node (lf 97317584773263) (lf 8929043885775664726162) (lf 123709555343520) (lf 3359079)) (node (lf 32437673615379) (lf 4094042145) (lf 62129722712109) (lf 128652524994576)) (node (lf 2214797329) (lf 44535523139655) (lf 1121530463204868280) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 131956831289446) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 53332287348761) (lf 3440961)) (node (lf 10403111059) (lf 170427993702438) (lf 57731273252903) (lf 3244397)) (node (lf 120407194820755) (lf 56630151012359) (lf 132507057856689) (lf 15435874328)) (node (lf 811043) (lf 1712209) (lf 3227907) (lf 119858981978166))) (node (node (lf 11476885643) (lf 7583703081) (lf 1558297154224209946) (lf 3440975)) (node (lf 30238650327059) (lf 136351858458792) (lf 66528037642281) (lf 3539315)) (node (lf 18144022454287) (lf 1777863) (lf 134706483716307) (lf 126454307012636)) (node (lf 3691307015) (lf 15101206673) (lf 3211543) (lf 131953878499386))) (node (node (lf 5301723143) (lf 63225878454323) (lf 6376087639) (lf 3391835)) (node (lf 819742003734659206) (lf 4094124077) (lf 1630362445917470794) (lf 3506559)) (node (lf 18144022470681) (lf 58829174300683) (lf 16443662517) (lf 128653464518686)) (node (lf 12416524455) (lf 133605092909203) (lf 3195173) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 15033213024) (lf 4764917767) (lf 4764917767)) (lf 1053936882281627786) (lf 119311441748119) (lf 3473719)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 50031738740763) (lf 1441222253529661472) (lf 132507057873069) (lf 10469212184)) (node (lf 87046200935750735069642768) (lf 52232104501263) (lf 16376496316) (lf 15704342563))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 3288686631) (lf 66526426865689) (lf 3547567)) (node (lf 14161436819) (lf 12416639155) (lf 1612345298024710182) (lf 3375473)) (node (lf 120409073868939) (lf 12027736550504384708614) (lf 1085497268139327664) (lf 16643981336)) (node (lf 1859747) (lf 62127843434513) (lf 3326211) (lf 128655075131446))) (node (node (lf 86321394720907) (lf 7583703085) (lf 14698504347) (lf 3244369)) (node (lf 47830836371463) (lf 33539064422427) (lf 16175145191) (lf 3375481)) (node (lf 10551960966121102983182) (lf 1908945) (lf 134156727894194) (lf 136349911810076)) (node (lf 88859811120682653817520134) (lf 50033618231379) (lf 3244315) (lf 14362001475))) (node (node (lf 113809185431691) (lf 63225610002451) (lf 6376054815) (lf 3539291)) (node (lf 963870386419851398) (lf 4094074909) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 18144022437905) (lf 99740291233316286277107722) (lf 66528306077785) (lf 12214255651)) (node (lf 15637881001) (lf 133055269986450) (lf 3326245) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c42424c3f30845 0x11cc1d0484b84ba 0xd541d8484d8776 0x96c299484f876a) (w 0x214e377869690a3 0x18d42f1c6ef0bc5 0x182a42bc15d10ab 0x134441448598dc6)) (q (w 0x110439b485b9042 0x217e377863490bb 0x211441284410e75 0x218e08f815c90c3) (w 0x1df43ed846f0312 0x14c0454865903a 0x18f62e4863c90cf 0x217441048698642))) (q (q (w 0x171c31d485d9076 0x1b82435c5eb0642 0x21be31b886d8dc6 0x1f3a438c3210b06) (w 0x128c2614873823e 0x21de377860690eb 0x1b8637086e30d09 0x13442c04879891a)) (q (w 0x21f62f1868290f7 0x21fe2e586ed0b45 0x1bb2440c6ef0dbd 0x168c34188838dde) (w 0x1892443c48d110b 0xf0c37f46258dde 0x171434d48898ef2 0x1b7a446c4bf1117)))) (q (q (q (w 0x223e2d188839106 0x1862303c85f0c0d 0x110439748819102 0x224e01483b29123) (w 0x1afa44ac35d0765 0x17242f648978dde 0x174e34585d29133 0x1afa44dc1d9048d)) (q (w 0x10e4399489d90ee 0x228612d8320913f 0x1be237bc6f70b45 0x17b62f685a30b92) (w 0x228e30686c70bd1 0x1cc2452c2f90eb5 0xcc41d948a781a2 0x11bc23888009153))) (q (q (w 0x200c23b88109157 0x47c0af48ab9156 0x8f2457c189115b 0x14c03f804904de) (w 0x214211ec00d039a 0x11d43b748b189a2 0x11ec3b848b388de 0x922459c8b31022)) (q (w 0x22de3b388b5841a 0x22e60c481850e21 0x4245dc6350641 0xeca45ec1bd0526) (w 0x1b9c30948bf87a2 0x184e0e082850bea 0x95e12b84d70a5d 0x23061aa835d0855))))) (q (q (q (q (w 0x58234bc8970d2d 0xa5244bc183019e 0x8cc2cf48c3854a 0x189431a48c5845e) (w 0x232618e82e3118f 0x14ea465c60b0495 0x1b7432148cd8a3a 0x23462b98560919f)) (q (w 0x234e18f885502c1 0x163246ac3cf092d 0x1e3c00848d789ce 0x236e345868891b3) (w 0x1b1c32c48dd8c76 0x237e1ea84968cb3 0x1cca470c5af0ee1 0x1a2c32d48e38b5e))) (q (q (w 0x1872472c60f0cb7 0x21f424548e78b86 0x56e23a815b10fb 0x19d2474c4770edd) (w 0x171c31648eb8dde 0x189e375862691db 0x1f3a476c8ed0cf9 0x16bc40848ef8b5e)) (q (w 0x1e4e3c9801091e3 0x42479c7970021 0x170432347858f0a 0x125a47ac5ff065e) (w 0xd341d648f78792 0x1bce37985a291f3 0x200247dc8dd063d 0x1fc247ec47908fa)))) (q (q (q (w 0x183247fc793010e 0x18e412589018b8a 0x23cc04387f29207 0x1fbc0438010920b) (w 0x241e48284710f1e 0x2426239847d1005 0x11fc3f74907920e 0x11f43b6490b8ed6)) (q (w 0x1862485c90b0902 0x220415d490d8dde 0x24464868634921f 0x171c31049138576) (w 0x19b248ac5eb0576 0x245e2f3866d8dc6 0x1bbc33449198832 0x179a48dc6df0cd3))) (q (q (w 0x1e04008491d91ce 0x183436386f48f03 0x247e125860d8b46 0x1f12308c5c90c21) (w 0x24863dc87b5086a 0x183a491c5c70bd5 0x171e2f5824b0b8e 0x17ec14385bb0c29)) (q (w 0x17ae3c781cc8b77 0x17fa3c7c641065d 0x16422e0c1c10b82 0x11c43b845ff8ae6) (w 0x21dc341492588fe 0x11c43e549278496 0x189c30d49298f9e 0x24b62b9855e9257)))))) (q (q (q (q (q (w 0xc7a497c4a30a15 0x1bbc32a49319206 0x19da499c6830cab 0x24de33589358dd6) (w 0x1df249cc3d50ef1 0x139c2ca493b8b52 0x24fe34c84bc927b 0x16324a0c5a9101d)) (q (w 0x19642f449438ae6 0x24fe2e1893e928b 0x251e2d285ab1051 0x25262d785a91051) (w 0x22a42cc8590c39 0x252e1d983ad00aa 0x1db24a6c91902c1 0x11ec40048e991d2))) (q (q (w 0x1bb2474c8e908fe 0x1bb62d1831f10be 0x253e3e982f90ead 0x25463ae82f90fb1) (w 0x5824a9c4d10979 0x1a5c299495590d6 0x1e2e3c580108d2f 0x249440184750ed9)) (q (w 0x208423a8774924b 0x1dec24d877692af 0x256e24d882292b3 0x25764ac8475104e) (w 0x1e5e3cb84750ec5 0x257e12588a302c1 0x25860fa81f90a85 0x258e2a0835f0a79)))) (q (q (q (w 0x1f4c3ba81090ead 0x259e2f6816092cb 0x251c41285a71089 0xd741b18542928f) (w 0x25ae2e286c492d3 0xeca354c6ef0d51 0x724169496d86a2 0x96419042d385aa)) (q (w 0x964481832085ab 0x1b8c368496f8b42 0xed24b9c62912e3 0x1bbc36649758716) (w 0x1bbe0fd82688d9b 0x25de3db81d91029 0x186a4bcc1d912dd 0x161a4bdc6cf0dd6))) (q (q (w 0xedc1d9497d8dbe 0xc7446382e492ff 0x260e0cd872e9303 0x20424c2c19d12dd) (w 0x16c24c3c7f308f2 0xc2fa89898dce 0x81c107898b8382 0x263e2678582931b)) (q (w 0x9324c8c6eb0d9d 0x181c18f4993841a 0x16c400149958492 0xc41d945b18b66) (w 0x265e09b88f28b67 0x266615d88810b0d 0xb9a4cdc6eb0c11 0x267e18e899d918e))))) (q (q (q (q (w 0x1ff24d0c20d0fb5 0x1eca4d1c82708e6 0x1fc24d2c7b908e6 0x261e4c3846f08e6) (w 0x10924d3c1d90575 0x76412649a98662 0x17262e4862e9357 0x129a317c1d9097d)) (q (w 0x171430f44a7837e 0x15c02c8510935b 0x26be1c083b480af 0x26c602980550a21) (w 0x26ce3f984710fdd 0x26d648488ab0702 0x14ca4bec4d112f9 0x26e61e189b784ba))) (q (q (w 0x13442c349bb8b42 0x26fe28e850a937b 0x1daa4e0c5c50c71 0x1dc24e1c47308ea) (w 0x270e4e187f30902 0x26024e2c8b30702 0x1b124c0c5a105f2 0x24ac15b49c19382)) (q (w 0x272613e8980938f 0x272e39084750e65 0x27363dc84750ec9 0x26ca4e7c27d0aa9) (w 0x1e5c00849099212 0xc7448882b88f2f 0x1b3e4cd86ce9367 0x274641184750eed)))) (q (q (q (w 0x1aba495c92b05c5 0x26b434d49d38d8e 0x275625f82b7135b 0x13f24ebc27d05c9) (w 0x1bac35549d9841a 0x13fc4eec61b13b7 0x23cc239878a93bf 0x278e1e583b293c3)) (q (w 0x1ab24f2c49b09fd 0x153c27b86d10dc6 0x1b462e482e28d5b 0x26ea4f3c4df0a75) (w 0x227412449e992d6 0x131e0e784c6913b 0x23fa355c99b0d55 0xe54044890508de))) (q (q (w 0x93c2a148ff930e 0x208423788149337 0x208423987f693d7 0x1904373866093db) (w 0x27be1c084628cc3 0x27c612d82590e31 0x16324f9c5a11379 0xd0c1d949f5899e)) (q (w 0x10b41ab842693ef 0x27ee1a0842a93f3 0xfcc23149fd8886 0x1a66371869893ff) (w 0xec2371c34d0769 0xcc2164a0180a2 0xd041d64a03805e 0x12ec278852e940b))))))) (q (q (q (q (q (q (w 0xd3c21644f1848e 0x282642c8246940f 0x10e42c24a0b8576 0x9bc0e3826c941b) (w 0x9be0b4849684db 0xaea507c1fb05a1 0x1632508c4bd135a 0x1a6c2784a138aca)) (q (w 0x170c2e286bf0c16 0x186430e861f0b96 0x7642d084d10576 0x170e15282d089e3) (w 0x13f2278c25d09e1 0x227429845c593a6 0x18661e783ac8b97 0xaea30ec7250021))) (q (q (w 0x2624320469b90b2 0x262a320c32f0006 0x12ea392c27304f6 0x1a5e26881d90d2e) (w 0x21663ff84791039 0x4234bc5a10d2d 0x11e43d941c38386 0x11e4398489d8f6e)) (q (w 0x12642af49898e5a 0x1fc423b87ee942b 0x23d40e048fd91fa 0x282650482bc942f) (w 0x286640384771029 0x1cc2504c1d91411 0x282250dc72f08ee 0x282641287b904b6)))) (q (q (q (w 0x28763fc84731045 0x122250fc0bb01f9 0x1641da48fb91f6 0x1b22510c08702e6) (w 0xfcc21346c98d16 0x28961c083ac9447 0x289e27684470b19 0x28a62c681ff0b21)) (q (w 0x244615c89110641 0x702515c0670e09 0x3440ae45bb8b76 0xa3c2b14a2d88fe) (w 0x28c637585e4945f 0x220e2d188830b09 0x1bc2519c8850911 0x168c2298a35926a))) (q (q (w 0xdb41ba8640946f 0xd7c1aa84ca9473 0x28f6251855c9477 0x247615c891d02c1) (w 0x28fe27f82e10aa9 0x19da520c4dd0a85 0x115c43186779462 0x233c32f4a31823e)) (q (w 0x19021e2c3c5065e 0x168a1f3c3e707be 0x233e36386f58dea 0x93c521c4cf0a85) (w 0x115a522c3210b0e 0x1bda523c3730216 0x19ea524c67d0d16 0x13fc22986af0d8e))))) (q (q (q (q (w 0x572363c3730d5f 0x21e42c34a4b8212 0x246243cc4d10882 0x246651680d1086e) (w 0x293637d81790e3d 0x252a527c34d0859 0x2802528c3b30056 0x1a2c36a4a0180b2)) (q (w 0x194a529c67d0a9e 0xc1be85bf0c66 0x295604283b286fb 0x23d2344c6c90d11) (w 0x172364c1c10812 0xeec29640998132 0x78427084c48a5b 0x295e220848891eb))) (q (q (w 0x168a52cc5ed10c5 0x191c19746f18de2 0x17b62f6815c8c8f 0x19c2362c8cf0d89) (w 0x172437c46718d16 0x296e2d182e9119f 0x1be4311c63f0c45 0x35452ec5a30572)) (q (w 0x108c018842694bf 0x298e0cd8a3294c3 0x29961d8802d0759 0x1652533c885090d) (w 0xeec2984a69859e 0x29b6070815c94d7 0x1052537c4d10971 0x1652538c6850cda)))) (q (q (q (w 0x29ce27284c503ee 0x29d627281e10989 0x29de2ba82890abd 0x299a321c643065d) (w 0xd442664a678776 0x29ee26e858c94f3 0x158253ec11f05d1 0x115a53fc5750512)) (q (w 0x19141974a81823e 0x2a0e44785868c8b 0x12e425f81ed09b5 0xe8c499848a83db) (w 0x19841974a8580d2 0x1986345867c865f 0x168a33ec13f08c5 0x217c33a48cf919e))) (q (q (w 0x217e26784b88ceb 0xb92543c0e10571 0x16c1c448cf919e 0x14ca544c50b0a12) (w 0x28d422a4a8b876e 0xd342114a358b46 0x2a3e26e853a951b 0xa62252c1bf0949)) (q (w 0x6e40f34299837a 0x12a60df84a883cf 0x86a14bc1bd052d 0x6ec10e421b8376) (w 0x87e0dd821e843b 0x230a14ac1bd0529 0x23fc45948c3837a 0x21ee2d2887a91ff)))))) (q (q (q (q (q (w 0x15ba26cc4ad09b1 0xc8c19f456f8962 0xdfe192837e867f 0x84a1bdc32506f5) (w 0x12b426d42138366 0x15c6258857089b7 0xa12143c1b5050d 0x6d41414285836a)) (q (w 0x146e257851a8507 0xfb21f8c32707e1 0xc9c1f743ed864e 0x77e0d881de87df) (w 0xcea19ec3230679 0x6dc24f433b8646 0x12760db849c893f 0x225a250c1b70941))) (q (q (w 0x241c492489788ea 0x218e23d8862920f 0x22ba12bc5a504ad 0x6d430948af88ea) (w 0xdf6192837c8c27 0x28e24c6c1b31319 0x16bc47d4a39864a 0x246623a891891f7)) (q (w 0x21e21f3c32707cd 0x16a445d48798b4e 0x16f62de80029523 0xa2dfc5bf0005) (w 0x16dc00145b58b6a 0xe2dc80028b6f 0x702010c5cd0041 0x17dc0e045b98bea)))) (q (q (q (w 0x17d62fc81c08b9b 0x7022fbc5fb0381 0x1be42d141c18bfa 0x178637585e08b47) (w 0x17722edc68b0bb5 0x18fc01045dd8c7e 0x17e6373868e8043 0x173a2fdc6e70c91)) (q (w 0x1b9c2ea45cf8dce 0x17f637486028bab 0x17322dac6e90b69 0x1b742db45cd8dd2) (w 0x17d636e85f48b6f 0x1a42301c6dd0c85 0x1af4001463f8d7a 0x17de35e85f68007))) (q (q (w 0x17ca2ecc6810bb1 0x1a0432845f38d02 0x192634086648c87 0x19122dec6810b79) (w 0x18cc2df46458d02 0x6e60dc80108b7f 0x420e2c1c50021 0x6bc00841bf837e)) (q (w 0x6ee0dd8010835f 0x420dec1bd0021 0x1e6400846338f0e 0x19963b180108ca3) (w 0x42340c79d0021 0x1e94008468b8f52 0x1a463a280108d1f 0x4235ec7ad0021))))) (q (q (q (q (w 0x1c0c00846dd8f42 0x2600481cc8023 0x732006c00d0399 0xca424f400f801e) (w 0x1276194849c839b 0x73224fc3290941 0x12ac24e41cd8956 0x127e255849e893b)) (q (w 0x28c2250c47f14d9 0x169445846e788f6 0x1bae0c189188dd3 0xa5237cc4330c89) (w 0x189c172470383ca 0x3400481bc8e8b 0x1e1e17c831c8ec7 0x1e661fe80bf0abd))) (q (q (w 0x18d23cec4d5142d 0x16f430b47a190fe 0x161448d84148f4b 0x1d163a285e48f53) (w 0xe2a3d6c2630a61 0xecc1d688b180aa 0x246e12d85309233 0x1a52518c7a10641)) (q (w 0x14c10f4a6d8b7e 0xc8443785869527 0x14ec12784cf152b 0x16fc3334a978a82) (w 0x133c0e784ca9533 0x31c0b94a9b8662 0x2a7e0858a2c953b 0x195a50ac2711429)))) (q (q (q (w 0xfac51c4aa192e2 0x2a9631e831c9547 0x1a723d4c0d50f51 0xccc25c84530cc2) (w 0x1e8418e4aa786e6 0x2aae32c83a69553 0x10aa556c8550639 0x35420a4aaf818e)) (q (w 0x2ace01581b89563 0x1a9a55ac6450d49 0x26442a74ab78b7e 0x2aee28e8a889573) (w 0x1a8e2e686a309b1 0x19ba55eca6d0939 0x126c20984f713a6 0x19be1f283730666))) (q (q (w 0x2aa2454c0651151 0x193419e4abf85f2 0xf742134ac18b7e 0xc844e085329587) (w 0x2b1e19984b8958b 0x10b2529ca5308a5 0xf742114ac9805a 0x146a566c3311597)) (q (w 0xfba567c4f7044a 0xdcc51b432f865e 0x2b4624c855487df 0x1222569c5c10d75) (w 0x1ac635888db0336 0x100256ac19b0639 0x2b5e21584230176 0xd1c56cc4df0985)))))))) (q (q (q (q (q (q (q (w 0x2b761a38ad695b7 0x2b6a56fc3470985 0xd5429d4ae18946 0x93c1904ae386b2) (w 0x2b9e251850895cb 0x157a574c3470995 0x2bb61448aeb8aee 0x130a577c3dd0ab9)) (q (w 0x2d41f64af18932 0x127205ac5510a9e 0xd5c2164af38d26 0xd1c2114af581da) (w 0x2be646e848895ef 0x137c4fc82c90995 0x4d44ff4afb868e 0x2bf61b583a2826b))) (q (q (w 0x2bfe26683590989 0x1572538ca710911 0x128c5444b018b32 0x2c161a9842a9607) (w 0x572583cae30845 0xd8c466487d90fa 0x9c415c4b0986ba 0x14745848b069617)) (q (w 0x2c362cc853a960f 0x2c3e2bb828d0abd 0x2c4654485570b3d 0x2c4e1c4800b07f9) (w 0x2b5a58ac3330825 0x2c2446f4b1786aa 0x2a2426f84a69633 0x26da58dc51d119a)))) (q (q (q (w 0x3c458249b7877e 0x2c7e078842a963b 0x79a442c8850915 0xce26284c30066) (w 0x2c861a384470855 0x29cc2ca82c30065 0x138c2614b23898a 0x2b7e2718ade964b)) (q (w 0x2c8a593c3570985 0xb342c74b2989ba 0x7dc1684b2b8af2 0x1bcc4b8854e965b) (w 0x2cc61668590965f 0x14f4599c1fb0b29 0x2cde28e84e9166b 0x143a59cc22d04d1))) (q (q (w 0xf54466450f86d6 0x2a8e1f08aa29677 0x2c5259ec9910de1 0x15d45984b1587ca) (w 0x2cfe53980329663 0x2c8a5a0c3f90ac5 0x33c0ae4b238946 0x15d414685609687)) (q (w 0x167c184846c968b 0x148c2cf4b478ae6 0x1e663cc855c9693 0x3da5a5c0ab0b79) (w 0xd342614b4d800a 0x2d461ab83ac969f 0x12e25a9c2330435 0x285a5aac3310936))))) (q (q (q (q (w 0x224c2154b5783d6 0x10dc5584893869e 0x104c00f833c9563 0xd0456b4b59882a) (w 0x2d7602983b096b7 0x1702370c6e10911 0x12ea5afc25f04c2 0x5825b0c4d503aa)) (q (w 0xdac1d84b6381c2 0x2d9e26784ca96cb 0xec25b4c3590759 0x3b42134b6b870a) (w 0xf2c5024b6d87ee 0x2dc61fb842696df 0x150a5b9c8690d19 0x22c41d94b7583f6))) (q (q (w 0x1632458c34d11f2 0x84427f4b7789c6 0x7960f28a7896f3 0xd3421580bb1519) (w 0x2f405b8a4e94f3 0x2df61b184c296f7 0xb9a592c3431649 0x7d40f34b7f85f2)) (q (w 0x2e0e1db88869703 0x2e1627282cf0b1d 0x12342c3852b0641 0x21fc46d886d0c6a) (w 0x14ca5c3c6f70de6 0xd141d94b898d12 0x2e361f284149717 0x104a5c7c12902e5)))) (q (q (q (w 0xfdc2114b9187ca 0x21fc4be4b938682 0x114c49b841a92fb 0x23b647682e6926f) (w 0x2e561f983410845 0x2e5e1ab8b091231 0x14ec5ccc5990b19 0x15e42c84b9b89ce)) (q (w 0x2e7e1ae858c973b 0x2e6a5d0c449092d 0x167a5d1cba10926 0x17241734ba58aee) (w 0x2ea631182ba974f 0x11525d5c2390b3d 0x2ec0dc4bad822a 0xd3c2154baf805e))) (q (q (w 0x1f1422087269763 0x1f1421c87269767 0x10b41d58462976b 0x63c3934bb787ea) (w 0x2eee25185109773 0x281c1a784610769 0x2ef644a842a88c3 0x46c2df4bbf869e)) (q (w 0x9542dc4bc1822e 0xe4c28d4bc384a2 0x2f1e17a831c978b 0x2f2612882550381) (w 0x2f2e007800d0f01 0x2f2a5c0c02b1701 0x3443934bcb8012 0xdf6020837c979b)))))) (q (q (q (q (q (w 0x1bda4a6c0d11299 0xd6c04e4bcf8b5e 0x96c2688a9497a3 0x2f4e1b380a4952b) (w 0x2f563c088bd1681 0x2f5e14685750abd 0x3f25ecc2350a81 0x11ec0af4bdb8016)) (q (w 0x23045124bdd8216 0x2f8618789cc97bf 0x64c3a04be383b2 0x10ac1ae8a6497cb) (w 0x2f9e4e18925069e 0x270a5f4c35d0845 0x28144924beb879a 0xeca5f6cbeb1386))) (q (q (w 0xeca1a7c34f0106 0x270c5f58bef8682 0x16741784bf1924a 0x99429d8315043e) (w 0x2e4076896906c6 0xeac211842d016e 0xd3c3cb83f517e2 0xe0c4e28beb124a)) (q (w 0x2fc64e188b317da 0x21dc26581cf0495 0xc8454a86350eea 0x16841d9806504b6) (w 0x10bc5f8877917d6 0x249421184470efa 0x11a43a0818f1386 0x1e5a5f8c8b30ee2)))) (q (q (q (w 0x2fce49280ed01ea 0x108c1b18bf11395 0x272e49289c30682 0x13441b484470ef9) (w 0xd3c3cb4bf1899e 0x2fac49289cb07ea 0x2fb44e188b30706 0x2fae1ae83ac9397)) (q (w 0x9f42a84bed8706 0x2fde1e583ac97eb 0x24925f3c02917cd 0x28925fcc9c30682) (w 0x2fee1a08be997d2 0xed401480530f2d 0x129c2888bf917be 0x27145fd83f507e6))) (q (q (w 0x2f7e45989c3124a 0x184434b8be1116d 0x14c42c686cb0efa 0x27442d085130b32) (w 0x1bfc12e84b317be 0xbcc2cf46979396 0x1684365863d063e 0x1ba45cf877c97c3)) (q (w 0xa5a374c3b717c2 0xbc418782978552 0x1b22374c6e90b36 0x145428b829f03e6) (w 0x1554049848f1376 0x236c35f84f90a9e 0x21dc4ed89910ba6 0x22dc10686090c1e))))) (q (q (q (q (w 0x97434b86e90ece 0xd7c3a087790326 0x144234835d0796 0x1945f3879700a6) (w 0x16841d683b5076e 0x1dcc3b487611386 0x27444e586ff0ee2 0x25743bd83f507ba)) (q (w 0x2f7c49288b307e6 0x17d432740938966 0x145c1bd829f03e7 0x153c2aa81d30a2a) (w 0x1b3412384f909fe 0x1b2c35f86110d52 0x1a5e06388c08ba7 0xaea364c5130a61))) (q (q (w 0x16342b2854f12f6 0x270c1a080928dd3 0x24e459845b124a 0x27e41d980291295) (w 0x270c49283410796 0x1a1a45bc0931396 0xd942478bf113d2 0x108c0c9842f06ba)) (q (w 0xf0c23483410e82 0x24942d088b70ef2 0x1bfc3b888b31386 0x132a049c0931396) (w 0x2a341ae836314a2 0x24c3ba834d1396 0x2df2247c9251386 0xd344e288b78952)))) (q (q (q (w 0xfcc4e180930eea 0x23e24bdc8b3124a 0x270c492897b06ba 0x25ee24780930eea) (w 0x21dc28686bf0d91 0x97412584a90d93 0xd7c0e78779169e 0x1e5c0298a3b16de)) (q (w 0xed45f383b700ca 0x272c37f85a111f2 0x270c0498775069a 0x249424783f307ea) (w 0x2ebc57f49bb9166 0x26ec4e283830952 0x123c1f9897b0856 0x24c3ba834d1166))) (q (q (w 0x10aa049c9251386 0x92a247c423175e 0x73c4cc46c98d92 0x25ee26184cd099e) (w 0x132c2c281cf121d 0x159422383631052 0x10bc06385a10ac2 0x1e5c05c8bf3139a)) (q (w 0x2a345f688950052 0x22cc0498475069a 0x22dc4e18925149e 0x24941a68a8d17d2) (w 0x108a45bc8b31386 0x243e4e1892517d6 0x1b944ddc623134d 0x255c2d084cf0b0e))))))) (q (q (q (q (q (q (w 0x24c23a8829085e 0x144c29d88248dcb 0x274c36f84f713e6 0xd744d3861f121a) (w 0x22dc4ab895d0dca 0x31c2178be913a2 0x2734223882906d6 0x243c2168bed17e6)) (q (w 0x249421188b31386 0x6f2372c09308ea 0x158c44a80b90052 0x10b42528bed0dca) (w 0x270c4928be90846 0x270c1a088b71166 0x26b425f46e5924a 0x184412448b78576))) (q (q (w 0x16642cd823c921f 0x10ac2c682cf17e6 0x216c2238b2b0b2a 0x24944e18341099e) (w 0x8f60498475104a 0x1b9422d8a051385 0x1b224d6c9251166 0x130c51d84a9039e)) (q (w 0x1f3a364c35f076e 0x1844106824b17c6 0x112c1ca86cb0ba6 0x209c1ee8795103e) (w 0x27441fa87970076 0x1b244ab8bdf12ba 0x19c460802910ce 0x20941e6884b0e22)))) (q (q (q (w 0x26b44e183410796 0x22cc37283f308b6 0x16840498475124a 0x27340ec86e88ba7) (w 0x174c299885b047a 0x1b244ab8bdf12ba 0xf742d0802910ce 0xedc22d83f3104e)) (q (w 0x31c1af834106ba 0xf2c412884b1182 0x1b941e6871100ce 0x270c4d688b3124a) (w 0x116c1da809308ea 0x22cc49286e50682 0x267418f40939386 0xbe42d089b2847b))) (q (q (w 0x1b2648983208ba7 0x6f2365c0f111e5 0xaa414a46e58172 0xc723cbc5630aba) (w 0x219e2d082f91226 0x209c459c3f30ac5 0x158a489c27104fa 0x24961f9855d0552)) (q (w 0x158a4abc2231315 0x25761f98925052a 0x2782488c5a11221 0x261c0498139026e) (w 0x3c40758792933b 0x13340fc81e6935b 0x21a436b49b38986 0x9f44d984990aaa))))) (q (q (q (q (w 0x1c3c40d819d04b2 0x23fc042808907ee 0x293c21583dd112a 0xd3440880930b42) (w 0x1b5e3db88ab130e 0x2f2413d81d70b79 0xc845e382b90576 0x13fc359863d0c46)) (q (w 0xdac1c28817041a 0xec1da84990336 0x26b40b889b30e62 0x1f3436b80c701e2) (w 0xd3418983110f6e 0x22ac4c380930b42 0x1f843c888131022 0x20641e9870e8daf))) (q (q (w 0x2ef24d6c25b04b2 0x18d448682bb018e 0x26b4398819b0642 0x6744bc49c38766) (w 0x270c03280850e1e 0xc4c3db81d90b42 0x29b424f49c38682 0x82c00b80ad04fa)) (q (w 0xaec15b84bf041a 0x243442982470496 0x1684190863510ee 0x66c39849c583b2) (w 0x261c4e180929397 0x1b5c4f588111156 0x133c2a188248daf 0x219e0c688669387)))) (q (q (q (w 0x273617c8191063d 0x1944b781970e65 0x24c4c380850e22 0x132a4e8c6d708de) (w 0xd3453c89e986c6 0x27440e781d91042 0x11bc18987b9130e 0x274645580930dae)) (q (w 0x27144f9c18d0e65 0xcc43ca87e314db 0x8ee11d806297bf 0x1c441e985410142) (w 0x93c12d8259104a 0x27ac3a9842d17be 0x5cc5bd8129017a 0x261c00580eb13a2))) (q (q (w 0x1f3c18987b91156 0x1b5c23780930622 0xd3c50088f293a3 0x964412871107a6) (w 0x29b43a949eb84b6 0x1f8c510812b0662 0x27ac18887cf0f2a 0x261c4e888ff02e6)) (q (w 0x24c18987b91156 0x20824f5c6d708de 0x23cc51089eb069a 0x22ac4c38093177e) (w 0x274447f86d708de 0x9640cb89c493d7 0x22ac1a089869443 0x2dee1e9871094db)))))) (q (q (q (q (q (w 0x2f7e12d8259104a 0xc84412819716f5 0x276c360863d0a66 0x126426784ff0d66) (w 0x76441089b30996 0x8345ef8a0b039e 0xedc1b583851046 0x1ccc53683b3076a)) (q (w 0x27ac06380f111e6 0x1ee43e789d111fe 0x1b5c23783130622 0x24c2d089871156) (w 0x1b5e09c89968d83 0x73c0ec8a3b1041 0x265e189809291ff 0x23fe4cb88ff0f71))) (q (q (w 0x83441183431449 0x155424c8afe93a3 0xf741fc882704fa 0x126427f49eb8d82) (w 0xeac41184cd14db 0x27ac231836b0702 0x92430489db1322 0x96418887cf13a2)) (q (w 0x2140448711120a 0xe54360809300ca 0x1ee40ec8821039e 0x20844fb88ff132e) (w 0x23fc4cb87b903b2 0x2746044896c8c13 0x208447f86090dae 0x1ee4360809303b2)))) (q (q (q (w 0x96c4e14609932e 0x222c12384bd049e 0x834173862b1202 0xecc1c083311046) (w 0xbe4082860914ca 0x4ec3e7812d0ea6 0x1b5c044896d1042 0x208247fc0930d82)) (q (w 0xed42518331138a 0x208c41383810a22 0xb94101820d04fa 0x18d443b8625048e) (w 0x1e543f185a1063e 0x6441e687109387 0xbe447f8bdf1386 0x1b5c3e787530112))) (q (q (w 0x24c082813b025a 0x18244cb87b90d82 0xaec0328a9c8daf 0x23fe43b890d0496) (w 0xbe44e1c4690ea5 0x18d454ec31b13d7 0x24c2d08bdf11fe 0x18244cb87b90d82)) (q (w 0x168454e4be18dae 0x23fc31a4a9d8d82 0x265c3dc8093153a 0xeca304c6d70c12) (w 0x1b5e04280a306b6 0x182412782590e22 0xc443e7809317c2 0xfd44fc46098126))))) (q (q (q (q (w 0x20403e88f311ff 0x265e04981711212 0x268c1ee8499139d 0x24244ff84630a22) (w 0xb44f48b04953b 0x208c54e8055011a 0x1b341248203041a 0x73c31a882110ee)) (q (w 0x65c4b7832112f2 0xc4c4d289090b42 0x5c403283110f9e 0x265c38882590126) (w 0x2a741068a1c92df 0x1b044b78732932f 0x1474504496f8c12 0xe1c2848a9d0406))) (q (q (w 0x26cc4f6849b1046 0x186c4c885550932 0x10844d1827d0572 0xc443e783dd07e6) (w 0x3c407589e1018e 0x24c18989a51212 0x2a761a389b29413 0x274c27f849b1042)) (q (w 0x12a413e82b90c3e 0xc4c4d289091346 0xc443e78a1d041a 0xbdc18d4be18126) (w 0x9cc2de8bc90382 0xae40e881d704f6 0x1acc31e86230576 0x2f844ae849909fe)))) (q (q (q (w 0xdac1c38a1d041a 0x278401d8a0908c6 0x5cc06380f101d6 0x1f8c36085a112de) (w 0x26944848795103e 0xc443e786090626 0x82c2de496f8126 0x172418d82e71792)) (q (w 0x1a7c13d82730c7a 0x7642d084bf13aa 0x244c4e382e493ab 0x27b40ec89d50932) (w 0x1f8c216833106a6 0x26944848795103e 0xd4c26649138026 0xadc0e781d91042))) (q (q (w 0x239c4b885550932 0x268c13e82e50c52 0xbe448983dd07e6 0x4b44ce816d0ea6) (w 0x26943e7896f020a 0x1b0404983130622 0x14220b6c6091212 0x13f2304c51116a6)) (q (w 0x27a425346298d56 0x25e44f649138a22 0x1d324b7c3630996 0x282617c89c788d2) (w 0x6744b74b53932a 0xac016870b0856 0x11c43f780650102 0x11cc0498313134a))))))))) (q (q (q (q (q (q (q (q (w 0x16845a9496f82da 0x244c2154b5384b2 0x287428884a7068e 0x1c2c0ce8b53041a) (w 0x1e2c03e805500a6 0x1fbc03286c107ea 0x24c18887c908e2 0x244e4b7816d08e6)) (q (w 0x244a5a9c1cf1309 0x1f43858b5307e6 0x25bc4fc83f50f16 0x1fbc03286c10126) (w 0x244e0b6847108e6 0x244a4b7c2591221 0x1872489c09302e2 0x13325a9c72f01d6))) (q (q (w 0x25e43408be1869a 0x241c0df80110372 0x224042808700ca 0x5c404949078126) (w 0x224043861c97c7 0x1d3a5f3c0931226 0x2fae17c8be988d2 0xe04404820d132a)) (q (w 0x9642d0846317db 0x4dc5db872e97e3 0x5b423886c117ce 0x2f9e5f180931226) (w 0x1554106820b1579 0x21dc366827d0492 0xfe40eb8635101a 0x26144bc832107ba)))) (q (q (q (w 0x24a40cc825917e2 0x1e343ef870d0f6a 0x4dc1898bb70622 0x11c436085a1014e) (w 0x244c042806502da 0x26165f38be30126 0x21c18989070f01 0x440cc80930112)) (q (w 0x2140448be7130a 0x5b40498913010e 0x1a2c0ca89c8920f 0x1e1434881bf12ba) (w 0x27544f646918f02 0x10b424c833106a6 0x27244d183f312ba 0x65417c89a50026))) (q (q (w 0x1f743c487c90e9a 0x11cc34884610fea 0x414188831302da 0x1b040b98139025a) (w 0x12fa230c093120e 0x126440381d10662 0x144425181c1076a 0x82c40485bd0702)) (q (w 0xb9c101820d040a 0x9ec31a862510a6 0x260418e880d04e6 0x4c0ca82f91392) (w 0x23643da89290e9e 0x24243c687df100a 0x414096813908c2 0x16840b983130622))))) (q (q (q (q (w 0x5b423886c10126 0x7645054461920e 0x28ec1e5880713e2 0xe04404820d079a) (w 0xc441d983b51252 0x1b04049802f0062 0x11c448480c7120e 0xe0c427469182da)) (q (w 0x3bc34887b49227 0x24c484891311b2 0x241c0b684710d82 0x126c4ef40ef88c2) (w 0x2574106868b0576 0x7640df83110f0a 0xe0434086dd0f02 0x6fc1da84cd06d6))) (q (q (w 0x31c1a089130372 0x27b2348c0f101e6 0x282c0e781d90996 0xd9404e870b04b2) (w 0xe1c50e820d06c6 0x108c231835d009e 0x3c44ce878b018e 0x269423983110f92)) (q (w 0x1b040b689070d22 0x118404980ef01e6 0x26162e989c69303 0xe1c4e3c3470949) (w 0xfcc4ff895d1302 0x66c4c2827d1346 0x269439683110f92 0x3c4348878b133a)))) (q (q (q (w 0x118406380ef01e6 0x5b423986c10126 0x73c51d40ef920e 0x188c1d982bb08c3) (w 0x129427f86b30686 0x2fa2348c5630932 0x1a44406827d0ba6 0xdac1c08809041a)) (q (w 0x1ed439784630336 0x2e405d89291212 0x5cc18880c701d6 0x241c07781370626) (w 0x5b423886c10126 0x5b61a689b281df 0x262a2e9c3810a21 0x163a348c1db03a6))) (q (q (w 0x1c1a14cc2990552 0x9f42a946c184ba 0x2606289850c920f 0x154a4c2c16901dd) (w 0x184412345539322 0x272613e82b6933b 0x22524eac34d1779 0x181c123441d883a)) (q (w 0x27ec20e89f893bf 0xca4255898a883b 0x28761a684ca93f7 0x24c07781690839) (w 0x2b8c1b1842a976f 0xd642154be38a76 0x2640d64be786c6 0x10ac5848469043a)))))) (q (q (q (q (q (w 0x2f9c2a182390622 0x3bc0b288c117c6 0x2665db89870126 0xcc41a389c513d9) (w 0x2f9c2a1824f0132 0x230418989a502ea 0x1f243c487dd01de 0x2edc049831108e6)) (q (w 0x18d448682b68133 0xd419081cf035b 0x10ac2a18365049e 0x2644f0834917ce) (w 0x11cc3e487fb04fa 0x269418881750b42 0x23044ff89a30626 0x261c04980ef02ca))) (q (q (w 0x80c4cb4035976e 0x261c43b86cd048e 0xc4c4d280ef02ca 0x13144f640998126) (w 0x15540e781d90932 0x18d43668099043b 0x2f9c2a1824f0642 0xd441287cf04fa)) (q (w 0x118c4d183dd1182 0x261c0ba85a113fe 0x269407781650622 0xd60498bb70626) (w 0x2434366821d056d 0x5d42d083210c6a 0xc443e7827d01de 0x2660498313134a)))) (q (q (q (w 0x5964c3845b13f1 0xd210ec23f05c5 0x228201acbb702ca 0x2bfc4f6416582ea) (w 0x126415b81cf03b2 0x18d448686cd0aaa 0x11cc3e4827d02ca 0xc4c4d283110b42)) (q (w 0x27e41f989a307ba 0x24c01a898701de 0x2f9c04c4165976e 0x268c01a825b02ca) (w 0x261c4fc83dd07e6 0x1ac1254035976e 0x261c47f80348133 0xd60498985176e))) (q (q (w 0x164451482ab05a1 0xac01684cc82cb 0x261e1a3842a930b 0x15524cbc3ab0c11) (w 0x5ac01a49a39322 0x14c201ac0ef0126 0x16845f649819302 0x260440449a582ea)) (q (w 0x18e4101820d12d6 0x1d3c17c89cd132a 0x168449489a508d2 0x22ac48480ef02ea) (w 0xf0c12e8471006a 0x26960028bda9303 0x260604983111301 0xec428983b70a61))))) (q (q (q (q (w 0x25ac40489b50a1a 0x265431c8203041a 0x5d42d082f9063e 0x96c01a890901de) (w 0x271418887ca938b 0x1c3404281a10e9e 0x242407780931302 0x24a4c0c471006a)) (q (w 0x26d442749c58622 0x27ea4dac0351212 0xf405882730a2e 0x13fc00c81d113c3) (w 0x91c17382e309fa 0x18d443b86250d52 0xc4c3da8beb063e 0x5d42d0884f06d6))) (q (q (w 0x8343c688ab1212 0x260403289b51012 0x11c412d89c51252 0x260601a809301de) (w 0xd44c089eb1155 0x1944da8822938b 0x21dc123824b041a 0x260412d831f0c6a)) (q (w 0x16844e280ef02ea 0x13fc4f084fc93d7 0x1aa412482e305ce 0x74410688770c4a) (w 0xdac411863503ae 0x213c4da831f13d6 0x24c2d087b902d6 0xd448480ef02ea)))) (q (q (q (w 0x27144c0825b0f2a 0x24a24c0c0930626 0xd404989810622 0x202c23888249303) (w 0x20824c0c981006a 0x5d446449c583b2 0x27864068beb04fa 0x3bc0ba85a10639)) (q (w 0x27b61a289e293d7 0x12642b183f911b2 0x1aa417184ff04e2 0x27844f586350c4a) (w 0xe0c4da8809041a 0x1ed40b5884f06d6 0x242418889290626 0x3bc01a88ab1302))) (q (q (w 0x24a45f585a10126 0xd445580930622 0xfe42528b0091b3 0xecc479834315c6) (w 0xe0c4da83cb13da 0x260446c8471109e 0x22ac04980ef02d6 0x1502455c0351212)) (q (w 0xc7c289824f17be 0x18944e9863509fa 0x5d42d082e30c56 0x24244c0884f06d6) (w 0x5ac4da8823041a 0x22ac413827d01de 0x1ee401a83111252 0x24c18988d908e2))))))) (q (q (q (q (q (q (w 0x1c4406a896e9213 0xbe43a981a10e66 0x22ac413827d1212 0x24a446c84710f72) (w 0x5d404983130622 0x131201ac03501de 0x73c123409389ba 0x22ae1db8a4281df)) (q (w 0x23662d080d50d91 0x6943878a1b04b2 0x11dc474803502ea 0x1cc40cb88d89213) (w 0xd5c1d948d988ee 0x125c01a83d11253 0x2364387808507a2 0x11dc47e88e9006a))) (q (q (w 0x1b5c38748d99212 0x23641278259135a 0x242423b88fd11d2 0x23661e480348daf) (w 0xd0c4f4496f91fa 0x1b5c0ec8a19039e 0xd44b7849711fa 0x124e24985949303)) (q (w 0xf742a585611035 0x133c2658331082e 0x10e42c285870aca 0x105e13884770b42) (w 0x105c40e84e30925 0x19a406a891108ee 0xc8431b886d0c6a 0x5d401a85a11436)))) (q (q (q (w 0x26040d2870f04b2 0x1b5c0e781d91432 0x105e23b88e9006a 0x105c249c3130f6d) (w 0x23da20bc47711d2 0x1b5e01a85a18892 0x23a418982d3082d 0x27da20bc8fd0dae)) (q (w 0x24240ec8a1902d6 0x105c4b788e911fa 0x105e47484770926 0xeca249c5730f31) (w 0x3040a346d786b2 0x126c2a840c1821e 0x2446273853a9213 0xbb428585210ec5))) (q (q (w 0x164451488c3054a 0x116c223879892df 0x15742af82ed0a22 0xd8c2c749818ae6) (w 0x25bc4c088c3135b 0x15cc2af855d017e 0x1ac03c86fe92df 0x1dac033870a9303)) (q (w 0x1e44b349b59302 0x27164e287b893c3 0x1d324f5c25b12a9 0x28663e4876b0212) (w 0x1f5c3bc81090eb5 0x290e08487529437 0x24725dbc0cf12a9 0xeec1d14bdb81c2))))) (q (q (q (q (w 0x2f8e12d852e97bf 0x168a296c5ab0a59 0x2434546d18da2 0x243c2468b801a) (w 0x10025f5c00f001a 0x343324bed88ba 0x167a5f8c00f0012 0x1b842c24bf38af6)) (q (w 0x2fe625184cc8dc3 0x2fca5fdc4a30989 0x142a5fec3070a42 0xf0c3fd4bff8a42) (w 0x110438f4c01877a 0x11043984c038ebe 0xf542a14c05903a 0x6641e18878980f))) (q (q (w 0x302632a83a290f3 0xe82605c51d0a79 0xfdc4fc4c0d86e6 0x304651482d0981f) (w 0x114c1988aab0cf5 0x304e2b9859e9557 0xf9a60ac49b0f79 0x167a60bc37506da)) (q (w 0x298407b45258a4a 0x6b418d4c19884e 0xdcc2868776835b 0x1ac12483a30406) (w 0x307622087209837 0x122a60fc1fb0a79 0x13442974c218776 0x15662ac84a69847)))) (q (q (q (w 0x2f62612c4dd0a79 0x2bf460d4bd98a46 0x1a3434186110caa 0x26d40ce85af0916) (w 0x1dc401a83b7049e 0x1bfc1e5876b07aa 0x2bf6291896307b2 0x64c60dc5af1109)) (q (w 0x2bf43b784690e82 0xf543b88035076e 0x167a0c9c3d90dfe 0x150a57ec579060a) (w 0x14d45cf4c2789ce 0x298e2d78a628a6b 0x1222614c483006a 0x1c842d7819b16e6))) (q (q (w 0x120c01a858d085e 0x11242c64c2b8af2 0x93c29b8c2b0ee2 0x15e457e8535184e) (w 0x16640fd85968a6b 0x1124274853b0a86 0x307a49cc5271272 0x13a451485950b32)) (q (w 0x30b62748b74983f 0x2c342c74c2f86ba 0x13a460f835d185e 0x30be0cd8720983f) (w 0x2fc259ecb3d0aa1 0x14d629a8c1f983e 0x1dd413e89591679 0x7dc16784c50eca)))))) (q (q (q (q (q (w 0x13a459b85950952 0x1d9c2b9877b0aca 0x120c01a85af0a6a 0x24e43b845359452) (w 0x15e42c645358a6a 0x256628e859e9273 0x14d45f884e71271 0x150c1278c2a8a6b)) (q (w 0x307c1ae84490ee2 0x115a29ac4e70a6a 0x111c1fe493986e6 0x92401e82e6967b) (w 0x307e10688770c4a 0x1c82615c20d09f1 0x21d2618c741031e 0x86a619c36306ae))) (q (q (w 0xd640194c3580b6 0x128c1488c35038e 0x30dc1a58664986f 0x199261bc2ed00b6) (w 0x158c1a58a8907f2 0x128c282805b186e 0xe1c33245058686 0x92a589cb1307f2)) (q (w 0x2c4c5804c3791ca 0x142c1a183470696 0x27a282c4a30a0a 0x93412389b5049e) (w 0xefc2a187789627 0x27c37f8981074a 0x2fc457680329303 0x183c32d898103ea)))) (q (q (q (w 0xcc44d8804d1626 0x80c57382330ed6 0xd641aa85050a22 0xd1c1a1890b06b6) (w 0x1362518aff039e 0x1ea2307c3f91601 0x158c1ee87210872 0x7843b286090526)) (q (w 0x15dc3bc8bf10b4a 0x144457382330a3a 0x183c3cc85650946 0x1db4485804d0cca) (w 0x2b9c1a3834b15fe 0xd0c251877d0a0a 0x1484462892e809b 0x157c1448a7517e2))) (q (q (w 0xd2e251857312de 0x2bb45f8404d809a 0x7e400282171366 0x13443a84a3099a) (w 0x157c146821a842f 0x8cc5f885058aee 0x21d425184cd03f2 0x1412307c217009a)) (q (w 0x141610b84a30396 0x26ca381c7030cc9 0x133438180070522 0x1de42d28a368e07) (w 0xf743078ae706d6 0x15cc1fb88e90efa 0x158c1fc876f0abe 0x2fc410a82170e06))))) (q (q (q (q (w 0x128c26681f90a0a 0x15023d4c04d10ea 0x21b42c1490b8326 0x1bfc12e82470c16) (w 0xd9c3328985013e 0x1de43d485a506be 0x15942b9877d1216 0x8c410a87030abe)) (q (w 0x183c2828bf1045a 0x73c2678203042e 0x21d425184cd03f2 0x1b6c2b74217809a) (w 0x94c2e0843f0463 0x14bc12b85870b06 0x187c486896b0dbe 0x1dcc3b08721056e))) (q (q (w 0x1d942d284cd039e 0x15dc2af82710512 0x1df43bc8bf10536 0x151c1a5851d0a42) (w 0x21d426681f9099e 0x85c2858513009a 0xb24215404d8946 0x94e1c083b0842f)) (q (w 0xa260cd85af1461 0xb2624d888d0de9 0x1ca21a5c3e5126d 0x227a21fc7db0872) (w 0x10dc4144505886a 0x200a305c5050e7e 0xf742b1460f9122 0x182c307880e8e07)))) (q (q (q (w 0x1cb421b87ee8f53 0x22461ac8422911b 0x227e1e783db1369 0x1c82026c04d0ef5) (w 0xe2c427490b81aa 0x26060bb8b42926f 0x28de18783130ecd 0x22e437f819d0ee1)) (q (w 0x2c0602780629173 0x1eca589c443092d 0x2f343da4b4380f2 0x191c03685be979b) (w 0x105e205841697e3 0x183a5f6c0bd17d9 0x11ec54045058a0a 0x1d8e00787628c1f))) (q (q (w 0x2e32540c3cb1221 0x11e45234b8d88ee 0x2c5e1ae8b16948f 0x2c52456c47b1159) (w 0x5dc54f4b1588f2 0x2e5e1ae8b96953f 0x2f3a5b1c47f16c5 0x6dc4fd4bcf88ea)) (q (w 0x30862d58c2093f7 0x2b525fec1cb17f9 0xc9c1974ad58b5e 0x1b1e23c86c6865f) (w 0x2f8a533c5ab14cd 0x6c43484be38b56 0x1e76256879c8d23 0x2a9a4a6c47f1299)))))))) (q (q (q (q (q (q (q (w 0x16a454b4aa788fa 0x29162d48a44952f 0x3ee07d800701fd 0x2e4207fc4711561) (w 0x111c5ad4ab188ee 0x2f7e2398bde9723 0x2282610c4731841 0x11cc5334c398b5a)) (q (w 0xfbe23c83ee88e7 0x19ba1a5c4770695 0x16b454a466f88fa 0x2a5617c86ec94cf) (w 0xccc1de806b0749 0x117c1c5447188e2 0xa4564405980b2 0x30ee24d84ba9593))) (q (q (w 0x12f261ec381109d 0x1a5424f4c3f8666 0x142c61a85089883 0x16c116821a986b) (w 0x1fca573c92f15ce 0x2102621c711077e 0x213a622c83509a2 0x156c2314c47870a)) (q (w 0xdcc27f4c498952 0x313605b80f69897 0x1c82627c3e50a9d 0x15ec5a44c518872) (w 0x315601880f898a7 0x24006800f037d 0x316600781b898af 0x2da2318c5f70c61)))) (q (q (q (w 0x13442c14b6986be 0x31761f9855c98b7 0x16fa62fc3f314c1 0xe1c33e4c61819a) (w 0x318e5af86468cfb 0x31961af835d0b29 0x2662633c25d0dfd 0xae24ccc43901aa)) (q (w 0xb3c62b4c6984fa 0x196c1d34c6b859a 0x119401a4c6d8dee 0xecc0b3842a98df) (w 0x59e1a0844311ee 0x31c620580f116a5 0x1872639c9030635 0x31d6004800d001e))) (q (q (w 0x3c00680090db9 0x924303831a98ef 0x3c00481ba8c0f 0x34004878a98f3) (w 0x7643d94c7b801e 0x4243a84c7d8fee 0x32060af88ad18ff 0x320e12386ab1855)) (q (w 0x18a610686291169 0x91a642c4dd0065 0x163a367c5510d9e 0xdcc4084c878ae6) (w 0x47c63f4c898fe6 0x322e248858c98ff 0x76461589dd056d 0x2ad24eec27d0936))))) (q (q (q (q (w 0x7c426d838f080e 0x12ec27f85550aa2 0x126c10689dd048e 0x187c4e9888b1202) (w 0x9f415b861b1322 0x1ac3fe49dd83b2 0x384067872e956b 0x28460ec8a10991b)) (q (w 0x323e3d7820d0f7d 0x28ca648c5a71109 0x1ca4649c5a70882 0x1cf264ac0350f9e) (w 0x324e01a88271926 0x34007800911e5 0x32662d38886992f 0x326e08a811f0e81))) (q (q (w 0x327623c847b0ed5 0x1ca43b380d10f95 0x2f366468bcc993f 0x764650c0cf0e6d) (w 0x329649a8a469947 0x228e12488a31159 0x3400780090d01 0x1a2e007868a994f)) (q (w 0x33c03381d912bd 0x1ca438387d30ece 0x92447283a29953 0x171e2e38bdc91cb) (w 0x168a451c0671145 0x76441d499d933a 0xf4c2a14cab8f8a 0x32be1f989f8995b)))) (q (q (q (w 0x32c61ac83631091 0x32ce1aa835d1091 0x255a65ac0e10575 0x255e1258247007e) (w 0xc6a65bc1091301 0x159450a49df93be 0x1a642c182b70976 0x2ffa50ac86d11ce)) (q (w 0x80c1234bff842a 0x32ee12d831e9973 0x14fa65ec1810e65 0x60418e453f87a6) (w 0x330613d82bc997f 0xb3407b4cc38156 0x2522662c00b000a 0x1e43f94cc78af2))) (q (q (w 0x332e03c895e9993 0x25524f5c17b13d5 0x241a666c25900ce 0x2fa4400490787ca) (w 0xccc1b9883497d3 0x20d2667c3a50746 0x92c45a87bf03b2 0x334e0fd826a99a3)) (q (w 0x33562d685a91089 0x335e39b81810ee9 0x109a147c28f0ac1 0xccc1d24cd98172) (w 0x23b6476845699b7 0x337608f806702bd 0x1db2451c20d1145 0x21bc18d4cdf80ce)))))) (q (q (q (q (q (w 0x338e3d4858699c3 0x1db25afcb5f0db5 0xa243974ce5979a 0x33a60c0872e99cf) (w 0x338e26284cf19c5 0x33ae18383050bd5 0x25b2676c0650765 0x1945b24cef8106)) (q (w 0x33c64e984f896cb 0x2eba679c1f50065 0xe045324cf58706 0x1fc1c183b099ef) (w 0x33ee08d85b099f3 0x168a67ec4dd0b1d 0x6245544ba7974e 0xf6c2a1447588ea))) (q (q (w 0x34061fe856299ff 0xd440787a91931 0x3742d84d039006 0x341e2708c0a9a0b) (w 0x263a684c52312c5 0xf04631498f8aca 0x342e33b8a4698c7 0x200c65b885515a9)) (q (w 0x1ea2686c2f9006a 0x115424483dd11a2 0x17942f189350d06 0x200c08f88630b5e) (w 0x11a4235880111d2 0x343e3b687cb179a 0x2eb41c880c3065d 0x24d40a481470182)))) (q (q (q (w 0x218c37385e50bc2 0x3434232880111d2 0xbe4084872f179a 0x20142a38d0f0e9e) (w 0x3063b687b50f96 0x2032061c4070ae1 0x1f2c138827d0182 0x1d1465b40c18f6a)) (q (w 0xe3432041478212 0x11944744149880a 0x139c603432f806a 0x37401f81488723) (w 0x1154244848b01ae 0x5740af82e90c1e 0x178c31288eb11b6 0x52608f86350c76))) (q (q (w 0x122417b840516ad 0xc841c68455056a 0x239c3418cbf178e 0x178c0a4887d126a) (w 0x1b9c2d785e50bce 0x2004401811f10c6 0x20143ef846908d6 0xbe40a341498f1a)) (q (w 0x1cbc5e681490e9e 0x1ed43e580c1065e 0x3063b68ce90eda 0x16e20a3c12314b5) (w 0x169462d414985fa 0xbf624c8c2a856b 0x93425f820d093d 0x17540728017003e))))) (q (q (q (q (w 0x9cc13d8bc30bf2 0x76415b82bb1392 0x136e26d84ba8ae3 0x188c13d8cc3119d) (w 0x138c2ca45e18b46 0x21f64b484968e8b 0x2d5e38681a507b6 0x2fd219dc39f0675)) (q (w 0x163440684990aca 0x13742248b23167e 0xf6c5d0439f8f6a 0x964405870d034a) (w 0x24ac15b4b2384b6 0x2cfe0e882b69257 0x33ea5fac20d1011 0x330e2dc8cb7822e))) (q (q (w 0x1c9267dc0d71a09 0x81410581d703a2 0x1b4610686d09a0b 0x1c942df8c4116c1) (w 0x31c15d4c4184f6 0x2660ec80989a1b 0xc6a687c5af08e9 0x188c34c8ad50ae2)) (q (w 0x168c379863d0c22 0x14744b14d118b5e 0x93c12d880b1a27 0x344268ac5af0636) (w 0xd43c688051a1e 0x202a688c7b51006 0x34443e54d179816 0x202428e892e9a23)))) (q (q (q (w 0x5c1268203041a 0x202c0e085d901ca 0x96c12a825104e6 0x2b5418d82b70576) (w 0x178431e86110c46 0x1e3440285a308ea 0x16bc01a87b50f96 0x188c2d144759006)) (q (w 0x1f2c23a880d1392 0x200c2d780350f6a 0x345427f880888eb 0x2f0c02285f9039a) (w 0xb8c17382730e4a 0x18f418d8251047e 0x1bc42d1862713b6 0x1e3440287df0a8e))) (q (q (w 0x200c2d780350f96 0x17863da81d103ae 0x18f4171823f0635 0x9f437885a30c4e) (w 0x1f2c23a85e1101a 0x200c2d780350f6a 0x202a23acd11100e 0x144c127825b184a)) (q (w 0x202410684f9048e 0x15522f0c4990946 0x1274061c5510186 0x16e42e085f90db6) (w 0x3456251896e9a23 0x1b42b8844114c5 0x91c00b82550e4a 0xadc15d82db049a))))))) (q (q (q (q (q (q (w 0x1bcc30886230d32 0xbdc2d781d90b46 0x11041e98a448ae3 0x1b403880e50fde) (w 0x1c94405870d0baa 0x96412a8bc3062e 0x934123801704b6 0xadc15d827b05b6)) (q (w 0xbdc3c688050fbe 0x263c2624d1985ea 0x22d24c7c4a30abe 0xe3c020851b04b6) (w 0x263c40484ff09f2 0x1f7c13882db0e4a 0xbdc40285c10d76 0x338a68dc2f50f1a))) (q (q (w 0x203c40185af0946 0x296c0228b4a99c7 0x338c404820d09fe 0x17e40e68d1b14ba) (w 0x75c0e881c10b72 0x188c4368d19039e 0x1bcc4ed863d0c22 0x16bc2a386f10b46)) (q (w 0x15c440382f505ee 0xd44018475101e 0x20143c687cb0f6a 0x82c0a34b4b8fbe) (w 0x159c05783ed0b7a 0x1bc44c885510aaa 0x2f1427e41478c92 0x66c0228d031872)))) (q (q (q (w 0x32dc05580e50b7a 0x51c24e820d14b6 0x17042ec85f90d76 0x2cfc0eb81c10b72) (w 0x276c31e86231392 0x9f437885a314ba 0x1f7c2b88b4b101a 0xd43da878d100a)) (q (w 0xbd417b88030b5e 0x51e40787cb08ea 0x1474405825b19cd 0x304c2348799094a) (w 0x12cc40180350ae6 0x15c44e4880c8ae3 0xd40ec85a30c46 0x1d3c17988030b5e))) (q (q (w 0x1ac4615457185f2 0x128c21788090e5e 0x138c3cc858d0932 0x15cc609851308d2) (w 0x201c40185af006a 0x48c23488008bb3 0x16f40908be88c93 0x12741068a5b0c92)) (q (w 0x17042fc86db0186 0x75c0e881c10b72 0x168c4c886231392 0x1764406827d0de2) (w 0x1e3440287df0ae2 0xbcc40185af006a 0xbe43a782f505ee 0x1f2c23a81470afa))))) (q (q (q (q (w 0x134468b41478f6a 0x92c25e824f099e 0x30aa23ac017003e 0x28ec4f344bd8a2e) (w 0x133c297880a8ae3 0x24bc26289bf0a26 0x15a42a846498946 0x1ac634981c1093a)) (q (w 0x16f2497c0170e49 0xa525a5c07300da 0x14742a04295817e 0x202c38683db17d3) (w 0x338e127825b04b2 0x214c62084750575 0x82c1028877121a 0x338c18d89df0c6a))) (q (q (w 0x1e3440287df1012 0x28a23ac1d90b52 0x31060d2849706ca 0x1f7c0328b4b0eda) (w 0x5d443e4ce78f1a 0x26ac43b8635063a 0x202c38683db19ce 0x93c12d82591792)) (q (w 0x9ec23a820d13be 0x16a43c6880504e6 0x338c5fa447583b2 0x11d2495c1ad1256) (w 0x7642d4892b04fa 0xbe4235874e88eb 0x24ba23ac4751357 0x160c15d880b09ae)))) (q (q (q (w 0x1594486886d137e 0x18dc101820b040a 0x31cc4ef855f0c6a 0x1f7c67184a30636) (w 0x9c42d4878d100a 0x150a497c27d101a 0x202c38683db09be 0x2fd6127825b04b2)) (q (w 0x24bc404820d13be 0x203c23a88070b52 0x24be3e587b5028e 0x16a46718ce1131d) (w 0x113c1ce837a931f 0x73461584ff0a32 0x16f42df86930ca6 0x307c43f82e70e4a))) (q (q (w 0x181c31a86250d52 0xe7613d827d0636 0x34144c7880917ea 0x24bc0e781d703a2) (w 0x1f7c138827d101a 0x201c2d4878d100a 0x1ed40a3880f08ea 0x1924406444f8f96)) (q (w 0x82c10285bd0d62 0xb9417180ab0406 0x1894366896b0572 0xc6c31a8639121a) (w 0x20143ef880919c6 0x73c23a88070f1a 0x16a449581d103ae 0x18d45fa831a8a33)))))) (q (q (q (q (q (w 0x146410682e30c4a 0x11d440385a9089e 0x1f2c3da8147101e 0x113e0a387cb1356) (w 0x8c62e084090461 0x202223ac3cf0a85 0x201c1ce85199a2a 0x277c0ec81d703a2)) (q (w 0x1ed43c688050fbe 0x12fc326833a873b 0x178406988070b7e 0x82c6828c730576) (w 0x9ec4968499073a 0x1e3440287df04e2 0x214c48688770f6a 0xc6c31a887f0d52))) (q (q (w 0x83428c880681a7 0x6b4171827b83b2 0x18d431287b501a6 0xf6c38640d38636) (w 0xcee0ba81971742 0x14742678c8b0a75 0x178440384a50976 0x29ea1cec4990ae6)) (q (w 0xe740ec88070892 0x202c2b98271125a 0xb8c13d82b6873b 0x189442986a9073a) (w 0xc6431a8877121a 0x34c2d6880b0676 0x1ed43e589ab0e5e 0x113c0a380c11646)))) (q (q (q (w 0x15ac22683ec81a7 0x199c24e85510aaa 0x16f42df8d110d26 0x2ac106820b040a) (w 0x21fc63489d705c6 0x74448686250d9a 0x6b431a81d903ae 0x20220d6c27d0636)) (q (w 0x7641068807073e 0x189436689c905c6 0xcec18c8635121a 0x6b42d6880b0e5e) (w 0x15f43c688050fbe 0x26ac3da827d1646 0x1f2c06080d3101a 0x23b2060c44f028e))) (q (q (w 0xc4c06040d386e6 0x128c57f41478eda 0x9ee4d8884e835b 0x17aa19dc3810c12) (w 0x14321cec2cd059e 0x309a1cfc22d0472 0x83417143ed87b2 0x99c13285ea889b)) (q (w 0x127603080a0889f 0x167a28cc24f0dd9 0x29122b5c2af0556 0x18d440787a91706) (w 0x200c2d7887f0dbe 0xd8c64345e1806a 0xd8c2c846078bfe 0x2bb2312cb2b0af2))))) (q (q (w 0xf644f346498946 0x161c204856e8ca7 0x2b4c28d46678b06 0x202c12d8a908d27) (w 0x16bc01a887f0bc2 0x146a2f0c80f1006 0x30ac27f88ed871e 0x2a94359492b93b6)) (w 0x131428984991856 0x78627081e10a7a 0x137c497c3d90a85 0x131f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,130868802688602808906743815),(25,1044962122311057576),(26,1835103),(38,1058472916629209118),(43,129207784136843),(44,15705137307),(73,1121528813870399654),(76,11142297334716589015057),(90,916177787583101432530488442964),(96,117660227911766),(97,112443752355270242096021554),(105,264947581521495561389027442714),(119,166037463367722),(125,117659959279767),(127,12618009843415447429145),(154,8966104026352293486731),(163,117660227125278),(164,960671695881713977011655163933),(173,316941969459806189157441781774),(178,1121530462130905270),(179,1013428127618687135),(182,8523413693780991590534),(201,1085482420772519966),(214,133606435250342),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,99515601338502),(230,194621209362531),(239,10847144912192706764806),(240,40047679062778287557183360296789958688),(242,1040455772629557383),(243,100066833784966),(246,891425031574052344718624047174),(249,12212194965348715659298),(265,10994736881380184383498),(267,972895730301067431),(269,102266125508746),(270,11584825526706189508647),(271,128654404575370),(280,289712427268387664956875931682),(285,130302598029450),(286,38687840102695747849551898),(297,1058466322915647630),(299,1657391190910009385),(310,16107577488),(311,1013428677374107799),(317,1058470171139195019),(321,11289668611578937106450),(322,11289920813158069854226),(323,11289920815357093109778),(324,53332622573593),(327,1099011913835569335),(330,950361788171845811),(331,1103514961828012178),(332,75264561540079722029277330),(346,1693419988130340967),(356,38689869460746878073749542),(361,16644513974),(362,175930450640913),(382,1630427866926506043),(407,14362591327),(413,1058470171944542394),(414,1468229558850871302),(415,1468229559387742214),(421,4243161012353010024470),(423,968388282986668167),(445,12175256455500821782538),(446,262466865186225991416331493382),(447,12175328519691929477130),(456,136905372737712),(462,9187442420744721891414),(463,129206173704365),(482,247617025176164644919093772304),(499,247615514129579597171806781446),(502,136905372336273),(503,576519582283087951),(504,12470512453668838203410),(523,14630510679),(526,118211392749710),(543,1116994968142667834),(550,1414189110893436978),(551,8892294512816187121750),(560,15503859751),(568,12322888965331752706065),(569,62128917250127),(570,1085495068646301872),(583,972895730300936330),(585,1121529913046417622),(590,62870636653085369849487502),(591,194621209395299),(592,10551929453568162258970),(594,15705358563),(595,16242229475),(596,16242262243),(606,13355951674954057474093),(611,1044962122311188519),(620,1621357445551800360),(621,891425031574052344718489354278),(632,299615645609533294565730205713),(642,123159664599129),(647,1062978719843696715),(652,797207509097480224),(653,1639371844329504812),(658,1099010266178748588),(662,13577312604388730871887),(666,1121528809910419486),(671,8892393620597305114769),(681,1878064824006098994),(684,134705611301043),(693,15839207605),(695,1675403390463148084),(696,132506990731430),(720,136904298848416),(721,28992077918),(728,14351864145614343323654),(729,936862532081139847),(730,14499438098204019736582),(731,14647012050793696149510),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,101717040849064),(738,1914089222441615402),(739,27504833454818269948256270),(740,3547451),(741,38689795678261535391957006),(742,14499591230488700059682),(743,3186959),(745,1058470171944542378),(746,3186967),(748,5050921697876100582022296470470715),(749,3514649),(750,3547417),(752,1117015867252195360),(753,3383583),(757,963869287847886934),(758,4722789838828884672534),(761,3318049),(762,14647165183078376472610),(763,14794739135668052885538),(764,3187043),(765,3187015),(766,3219755),(767,136905506881720),(769,1787984033285242946),(771,16712097976),(772,1058470170803519626),(773,136354474958935),(774,20335034462),(775,1558295503815794719),(776,3547439),(777,282280554095039643588122443794),(780,1085491219147604166),(782,80273610948632),(785,3547447),(786,136901547188405),(787,3416379),(788,3984978645767281836046),(791,1612345298024710199),(792,11695686131284848214050),(793,80273610948675),(798,3547457),(799,3285347),(800,247613398103490317664657686534),(801,3318091),(802,1824012830304206914),(803,1837523629186318402),(804,1094503917570941109),(808,80273610948709),(809,132506990731409),(810,3383631),(812,3481935),(813,3514703),(816,3514715),(818,711649014735487006),(819,113652751997893262736949300),(820,3383639),(822,3449175),(823,284758853980834210783664201807),(824,3514711),(826,2842945),(827,2842911),(830,1058466323049701515),(832,1035908187906162790),(836,3023201),(837,1089970077414260850),(839,1080944184179867760),(840,255045873673483131460744527882),(841,277331515718200797126260490274),(843,14430117911),(844,3449191),(845,166579702906902),(849,277330306866276245182980882466),(852,3383659),(853,2973999),(854,35063092006408789468790858),(855,32342381659918175750930474),(856,549957784193497929607120731413282958934050),(862,1116972981198831736),(864,837748703111888945),(866,24764219486),(867,3948044634570608992298),(868,4722614207239980056598),(869,67707778714526292569571424),(870,3383667),(871,35063091961341453757923366),(872,4722848419710847377458),(875,128107064975502),(878,1053922586415644778),(880,38690090862204860699967520),(881,1040449725315760270),(882,98416425255046),(883,3357640720225304567830),(884,5050894460773731803735194545209366),(885,3579060201952221806617),(886,576512433376854048),(887,101716705247376),(888,27918336094),(889,28186771550),(890,28455207006),(891,28723642462),(892,122408203798455938494070850),(897,133605830836307),(914,16616688732438838669006218255830958086),(930,136904701575352),(945,98968060395688),(960,819735405792378934),(962,837749804301860922),(963,1441222253462421533),(965,927821796849270862),(967,1747451636638908482),(969,981864992377716826),(971,8966135548799832473746),(972,1099011914909565142),(974,2454431560583041301546289728946210),(976,21542994014),(978,11326598117525976858630),(980,136354475982937),(982,13577380161132188794897),(1060,1094495120471548102),(1061,1008885488952279089),(1062,12322934001327489499206),(1063,13893189774),(1064,1657395039200673872),(1065,3383655),(1066,2629919),(1067,11843233051280771596310),(1068,1117012568180719711),(1069,9150621011627119288416),(1070,1117019166458298457),(1071,1612416766616289350),(1072,1117024664016519257),(1073,10551947470165694996502),(1074,708176663915671796788658708502),(1075,28714165179367012799029270),(1076,238052857741344),(1077,157788508913696),(1078,3449209),(1079,3088705),(1080,4722911482203211169824),(1081,8264979067335235330075),(1082,1094503917638443206),(1083,3383599),(1084,36574175471427285135073297),(1085,13872496542763753201752),(1086,1085491219214500000),(1087,27717009502),(1088,3088695),(1089,576527280542302296),(1090,576514084926259232),(1091,4722803383716452892704),(1092,8855148803293056737310),(1093,3481959),(1094,963883576465236046),(1095,25301090398),(1096,128107601912018),(1097,972895730972352647),(1098,119310904770702),(1099,10551974489564368805902),(1100,3547423),(1101,1360143716006101034),(1102,981897980679020598),(1103,1085491219281461263),(1104,175930451304480),(1105,32342123247851514003447825),(1106,1080949679992578107),(1107,981834202628743191),(1108,114363101405199),(1109,132502963167313),(1110,10551947470165694996494),(1111,10551974509357457203214),(1112,8634116677871190278351),(1113,1094498968963571890),(1114,1360145915297792014),(1115,3800470670434248212502),(1116,123155906691105),(1117,226507985649696),(1118,1094477525801844870),(1119,1013423728900579470),(1120,14430118038),(1121,837771247731761298),(1122,16375980203),(1123,2629947),(1124,4722636731286236250144),(1125,230900663369742),(1126,132506923630800),(1127,4722789854223926706202),(1128,136905506832562),(1129,316941062027643773381307973646),(1130,1085491219751624864),(1131,136905574195416),(1132,14027448415),(1133,3514721),(1134,2892097),(1135,132506252411040),(1136,123155906568222),(1137,15033442328),(1138,28412708595820634847920142),(1139,3449143),(1140,119861130018911),(1141,3383643),(1142,1639371844329496620),(1143,123157785616442),(1144,123159933100122),(1145,1008886590141939808),(1146,1085494518957400233),(1147,123709555335328),(1148,1040449725382910154),(1149,3579091737047164387360),(1150,119861130412127),(1151,120410952876179),(1152,3481903),(1153,176474837794830),(1154,67705712620638843091812430),(1155,111829918476942290041921591),(1156,13651113095330943262770),(1157,711616573571579927),(1158,3383607),(1159,238047488983054),(1160,136905372827856),(1161,120410415939723),(1162,157783609884694),(1163,2810143),(1164,1053962173532463302),(1165,1657395039200706640),(1166,28411786127989469291397134),(1167,576512432571465742),(1168,9150593984536427307062),(1169,3514655),(1170,1094498968963571893),(1171,194067023839246),(1172,119310971953294),(1173,1032552009146144692071865614378),(1174,136905506963634),(1175,132506721845393),(1176,4722636725238116909070),(1177,2892111),(1178,3416411),(1179,1053962173464821898),(1180,12765628835850292420634),(1181,136350046101534),(1182,136905372663992),(1183,1896072624640409638),(1184,136353804197974),(1185,136905507012824),(1186,2744607),(1187,136355549806721),(1188,16644833409),(1189,7674777888648294695046),(1190,26599578080260235488075790),(1191,1035930179346415677),(1192,1089973374874959933),(1193,13208413754460270542886),(1194,38689094431744367366684686),(1195,411077715929231053555777610326019267510278),(1196,134156593750204),(1197,8634085096041432768608),(1198,73450582456316567458594962),(1199,28411527819529241829228558),(1200,132505111175335),(1201,16175169712),(1202,8486340030308973068315),(1203,4722789838828884639758),(1204,16175014064),(1205,3481969),(1206,1040445877024571527),(1207,1121529913650462902),(1208,3449203),(1209,3039547),(1210,8634058125027579117706),(1211,1035947773277192231),(1212,3800457151387485216782),(1213,571996609764141094019411664918),(1214,4722911480553876996184),(1215,113812742193233),(1216,86441664338046867269173273),(1217,117654254436385),(1218,127008760782983),(1219,127008090284182),(1220,119860592631832),(1221,2028404384168011861222355525255174),(1222,264949393987766173110248816646),(1223,132506654736529),(1224,3416435),(1225,1360145915297710094),(1226,4722636725238385344526),(1227,71032730763035317487394954),(1228,38690090808156164995727385),(1229,132506722107441),(1230,576512432571498534),(1231,4722636731285699297306),(1232,1116994970223206443),(1233,1878064273109434418),(1234,117659959222411),(1235,170431214968854),(1236,972895731106103367),(1237,1013427569674395707),(1238,136905573998776),(1239,1058466322848465038),(1240,129207784038539),(1241,1040455772025569414),(1242,113260302041103),(1243,13577380161131920351249),(1244,13577380161131920498705),(1245,238051180077078),(1246,13872528070709923864664),(1247,132506923581610),(1248,3023169),(1249,123159999938588),(1250,1035951071812124711),(1251,128658095923399),(1252,1396179110363324454),(1253,119853277724705),(1254,11806492700365230940177),(1255,13651108582383788974135),(1256,1040445877024710791),(1257,3481963),(1258,1040449725315334286),(1259,11585073225236054728730),(1260,1630362445917274171),(1261,3416427),(1262,2434173912501107104704029318930487),(1264,4722789864667475075094),(1265,132505044304014),(1266,13355960682153647882282),(1267,132506990731472),(1268,127008157253798),(1269,38689795615184201298657294),(1270,132505043845255),(1271,1058466323049865370),(1272,16107307057),(1273,123151745032221),(1274,136905573990505),(1275,127007553347726),(1276,14430126230),(1277,29922832695026112912244742),(1278,123709488226454),(1279,1094495120404332698),(1280,114363102093451),(1281,118211594215559),(1282,118211460325578),(1283,968389382498336903),(1284,986401573326790715),(1285,247724370603327510),(1286,13872528070710125060121),(1287,101717040857265),(1288,468430990793433110),(1289,136904768684149),(1290,1042418960044743255793500348454),(1291,247613398103490327562007412770),(1292,7600896314770914394139),(1293,8855274911783164182555),(1294,1044962121573064870),(1295,963886330949066886),(1296,2089323418942223355135154800762897),(1297,1094495120471548054),(1298,1058466322915647686),(1299,136905573982377),(1300,136905573990569),(1301,819734300642762767),(1302,10551929440923711389721),(1303,1094498968359362743),(1304,70375052804128),(1305,576514084926324768),(1306,576512435457507354),(1307,12281397278),(1308,247615514018881117781284241414),(1309,15503859878),(1310,1099011915513651410),(1311,7505387856700126030729720984199195),(1312,1121528813870252208),(1313,8264843959344266731547),(1314,113650834045464184061886496),(1315,12765628834200219279389),(1316,23287824478),(1317,86441664356061815668711446),(1318,702640708921843736),(1319,1040449725517127830),(1320,7674777888648898789520),(1321,35063091961365645899743306),(1322,936862535235395729),(1323,106390195037559124553629721),(1324,38689094625413994817773590),(1325,4722789853673566847002),(1326,576512433041326102),(1327,4722789869067065245721),(1328,118761685926023),(1329,53332622901273),(1330,114363102478471),(1331,544997684231733280),(1332,1121523865061089449),(1333,111225898279994891749154864),(1334,1630427866859126826),(1335,13208413754460270772294),(1336,316941969976567255590525730838),(1337,1121523315976634537),(1338,1121523315976364201),(1339,1121529913046130869),(1340,1040450275608486035),(1341,1121530463808970968),(1342,11584965138294637936671),(1343,1121529911972389045),(1344,136905372827855),(1345,576527279736995928),(1346,2596388618047743773859212368797713),(1347,1396163716932059167),(1348,1062978719844090062),(1349,13577744960948678754352),(1350,1040450275608510671),(1351,1121528814205984976),(1353,128654404575375),(1354,4722789853673432547357),(1355,8892393607397393498144),(1356,12507189738243388162054),(1357,127000640020519),(1358,1040455773166420102),(1359,10551947485558790660121),(1360,3039567),(1361,284756435538809092576119111686),(1362,238052857839648),(1363,264950604278852041168223092815),(1364,70375052902432),(1365,60147527923586310206996494),(1366,157788509012000),(1367,118761685827607),(1368,12618090910408166268998),(1369,91819019985034),(1370,1089984367171870735),(1371,13318846477486608433158),(1372,1878064824006230098),(1373,1085496717980942542),(1374,262474119589653374185372729350),(1375,576512433309614109),(1376,252563344687434976083396608006),(1377,118761685434451),(1378,4722875446807511826464),(1379,13208337187768711700559),(1380,118211594018951),(1381,118761685827667),(1382,118761684885575),(1383,901329760518984575619112189995),(1384,1666456664415027250),(1386,175928370495513),(1387,1089990971088363718),(1388,132506655146182),(1389,132506655146199),(1390,1089998118048170199),(1391,136904701657303),(1392,1094507216374653143),(1393,16175169735),(1394,175933739761696),(1395,8966180598543021457585),(1396,127558852731046),(1397,133605830860978),(1398,133605830877365),(1399,134156727894099),(1400,127558852591715),(1401,222108463186019),(1402,977399330733744275),(1403,127008090284242),(1404,11843386209406458462240),(1405,1085494518219423927),(1406,136905036882101),(1407,15503999142),(1408,111611974221965),(1409,8966180598543021719758),(1410,1040450275608019079),(1411,132506923491538),(1412,16175161561),(1413,170436315242518),(1414,134706349539536),(1415,133605830910133),(1416,73450951463257286632915132),(1417,123709488234656),(1418,103367400792108542938767439),(1419,133055538454737),(1420,132506923573408),(1421,8929309628392866971854),(1422,1040450275608092807),(1423,972895730300870791),(1424,136904701567126),(1426,136904701657295),(1427,127558852821209),(1428,1121528813870399704),(1429,136904768413877),(1430,101717040857255),(1431,4722888963654916227154),(1432,1121529912375042229),(1433,1121523865061040297),(1434,9187564045975496097961),(1435,1121528814138753193),(1436,97318256050320),(1437,132506923630817),(1438,1121516168547033234),(1439,170427993702441),(1440,1094498968963268755),(1441,927841582420582415),(1442,1121529911972421813),(1443,9187573053174213984443),(1444,134156593365165),(1445,14942159955973921456143),(1446,819742003734659211),(1447,1044962122311327951),(1448,119310971953354),(1449,5866744734858665967640),(1450,13208765036330985783399),(1451,72846082630481665025818640),(1452,846849518089057878094811643982),(1453,1089990971088363727),(1454,936862535503929483),(1455,13761780040724289822754),(1456,13208413748962376736809),(1457,10551929453568162258958),(1458,114363101437967),(1459,127006881923177),(1460,15638061258),(1461,1058460275534053515),(1462,1094493471136735379),(1463,132505581248714),(1464,1094493471136465043),(1465,194072392630304),(1466,1085495067505270953),(1467,136905574113496),(1468,13355924648406880313355),(1469,8892339564757392293904),(1470,127008761389254),(1471,1414162721406165018),(1472,100067437764751),(1474,1121530463137489065),(1475,38690090848694061817856032),(1476,13023977838920633810992),(1477,114363101986951),(1478,12618090910408166268950),(1479,5903674262249538740366),(1480,1121529362753708239),(1481,1094493471136931987),(1482,1094495120471548111),(1483,132505782657231),(1484,136905104359640),(1485,136905372664016),(1486,136903694680245),(1487,136905574121681),(1488,136904298856608),(1489,136905372737744),(1490,133606502006965),(1491,4722789854223926640666),(1492,238047958712342),(1493,134153036505261),(1494,12765570287405265018909),(1495,116009685147786),(1496,972895730904776839),(1497,1116992769656299574),(1498,1116992769119412278),(1499,316941061843176332644212482062),(1500,819708462119526429),(1501,1094503917571096746),(1502,968387732626915470),(1503,968387729405624455),(1504,123615100291544634567647238),(1505,1747451634491203618),(1506,1639371844329545772),(1507,1441222253462593568),(1508,1819509228529131554),(1509,819754099772031030),(1510,117659958239255),(1511,28723388447),(1512,7674741838959682371724),(1513,8597119583838905966732),(1514,601707171482019217629267410998),(1515,1121529913046163637),(1516,132505111339181),(1517,28412966742138080511385614),(1518,10551947455322220896270),(1519,12322934001327489499150),(1520,1040455773166624934),(1521,1657386792527921249),(1522,5829873742162616893457),(1523,15638126742),(1524,132506923434160),(1525,837768498281513018),(1526,16242073755),(1527,118211460325518),(1528,2028448957263792682316023130611718),(1529,1117025764334076084),(1531,132505044336838),(1532,1094503917571063974),(1533,1094503917638443174),(1534,1117025764266959021),(1535,129207784399021),(1536,1080977166776803345),(1537,1116978476005138460),(1538,1117012560865607769),(1539,132506722246832),(1540,15237433987234829778958),(1541,132506923630768),(1542,100949253964441708053258310),(1543,133605092409491),(1544,9187577545776107536564),(1545,136905507045564),(1546,8486321992267675230262),(1547,247615514129579598823825883142),(1548,7969961829223346978962),(1549,53332622835744),(1550,711635268088307742),(1552,1585329197751590944),(1553,111225898316026438285582384),(1554,1121528814205984944),(1555,136905372598448),(1556,6510280729),(1557,1630362445917470779),(1558,1121528812326559913),(1559,86867928424478),(1560,711654509541335070),(1561,133606435250393),(1562,1062978719843827884),(1563,184171419189262),(1564,21475762208),(1565,13208386729564038815782),(1566,129207314800782),(1567,13208337187767973437478),(1568,8301971678659486032014),(1569,8265069165717538734161),(1570,9150639029324163661929),(1571,129206508961931),(1572,8634098664021563957402),(1573,13355924648408021327914),(1574,819742004003135622),(1575,13651113095330339184727),(1576,711635267551420446),(1577,9150675064173530349741),(1578,963879732268687506),(1579,124806650757288),(1580,6641602578041531351174),(1581,13872528070710125273191),(1582,1099011914909573335),(1583,1094495120471548039),(1584,1012654900665982928595003260938),(1585,2292159902540046377448017102250018),(1586,16711819448),(1587,711647913545441310),(1588,1396179110363324438),(1589,1121521114201645228),(1590,4722789864670293966862),(1591,1794143),(1592,968361341193633816),(1594,98967590600728),(1595,1053941280395296874),(1596,810742502403670154),(1597,927840490828922958),(1598,1035941176207327271),(1599,981870484633411611),(1600,708167594684214036332414230542),(1601,32644945174211963858010150),(1602,9187564043226314096808),(1603,136905507012792),(1604,8265123242997524987979),(1606,117651435413527),(1607,1053944579600334891),(1608,544988887534665760),(1609,1089994263247077408),(1610,1008908579233021984),(1611,1008905284121591904),(1612,4464548966684519170080),(1613,711654509138894875),(1614,113260301639771),(1615,963872585442344983),(1616,1035883993079472151),(1617,1035858153482477591),(1618,15385066492666975608861),(1619,1035926881885814886),(1620,4665414770292381319411465523167264),(1621,1117019163639873575),(1622,1085495067438088337),(1623,133605361377430),(1624,133606300934359),(1625,133605361377489),(1626,1396163716931960863),(1627,117570471193471488694116358),(1628,166037731803174),(1629,1441222257086529568),(1630,123151745032223),(1631,1441222253529522201),(1632,11437247068317056942099),(1633,16616688732437931716369072554770653190),(1634,9187311814154826997899),(1635,134705208270977),(1636,1008919572671356943),(1637,28412671562701106697199638),(1638,4722789838828884639761),(1639,6774904233074746505169469876854798),(1640,91282533493058972573630478),(1641,131953811923116),(1642,16644964481),(1643,126454441230369),(1644,972895731106341011),(1645,100949106390486919353589774),(1646,86441664500191847218667537),(1647,963857187447382031),(1649,1058469621852192817),(1650,963870386419318807),(1652,117653515804703),(1653,963874236656844886),(1654,114363102445583),(1655,1040445877024596103),(1656,1914089222441812010),(1657,8560329705972183736487),(1658,8080624277619236724887),(1659,1058466322915647623),(1660,986402681496150155),(1661,117570471175457090184601610),(1662,1121530463808970936),(1663,1085495068646047889),(1664,8966135553199758000274),(1667,1085496718316142761),(1668,16174678189),(1669,10588913033502492188701),(1670,170434436194342),(1671,6510051359),(1672,503637843795665278203456558679590902759458),(1673,16175161520),(1674,1121529913650503862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa24efc25b0dd9 0x122c1ce83b7046a 0x18ec21788db0bfe 0x304c179831f11f6) (w 0x2a4628e85af0182 0x16c10d822d1a11 0x129c569c9bf0a12 0x258a548c51d1522)) (q (w 0x2a4628e8a91049e 0x15cc3038b490739 0xe3c0e986929647 0x240461584ff048e) (w 0x126c37886f513b6 0xbdc17a8b23101a 0x1e3440286ed05e6 0x1f2c10685270182))) (q (q (w 0x24b413888c883a7 0x1aec28d48c98f96 0x30ac27f85c1071e 0x1b444ed82771707) (w 0x2324406849b0de2 0x834293878d100a 0x74c12882550f96 0x126c49586f09193)) (q (w 0x170459186bb101a 0x94446482f305ea 0x129410681d304aa 0x20144038a911012) (w 0x16bc06087cb0f1a 0x2dcc24541d38a4e 0x233460583b7049e 0x23260e984dd0b5e)))) (q (q (q (w 0x309429181e10bd5 0x2cac3e586ed049e 0x78640480c109ba 0x130c2f5852315c5) (w 0x1d3c2ec84a914ea 0x23240f082f305f2 0x74c25984dd1656 0x200c2d780350f96)) (q (w 0xc4c3b641d38182 0x16bc01a8a3083c3 0x74c405825b1006 0x96c51841d38bc2) (w 0x17862bc85248bb3 0x126c37889db09fd 0x200c4c181d28e9f 0x259c00e8cb683a7))) (q (q (w 0x248c03c824d02be 0x232637a89010dee 0x24ae2e086a709b5 0x22b24c1c31311d1) (w 0x16a41904a7580f2 0x338c591c7a11523 0x2dce40785a903a6 0x2f225fac5a910fd)) (q (w 0x22b45488c1f9696 0x296c49182770502 0x1e3440287df0dee 0x31ce08f820d0b52) (w 0x129457684eb0bd5 0x15042a1898f0a46 0x964405870d07b6 0x2034548824f04b6))))) (q (q (q (q (w 0x1f2c0e980c118e6 0x2dcc4048bf50c6a 0x2d5c4054b73901e 0x2a44127825b04b2) (w 0x2fd431a8b730eda 0x2d02548c80f03a6 0x11944004b418522 0x183a548c1d31522)) (q (w 0x1c341e883b106d6 0x19403c80670fde 0x1f2c189876d115a 0x200447585e30182) (w 0x2d5e0e9846503a6 0x1f2c67189ab0631 0x26ac18e4b7383a6 0x2d5c31a81d30f96))) (q (q (w 0x201c2678b5497eb 0x1fbc547853b0766 0x22b40328079113e 0x18ac316888b1246) (w 0x8340aa811f05ce 0x11241ce893c8c57 0xf544f3439d8a46 0x782316c493094a)) (q (w 0x200440487cb0c56 0x3041ce862d101a 0x74c5b985ad1016 0x74c3e58bf51356) (w 0x11945488b570c6a 0xdcc4ec41e183a6 0x7844c180c0873b 0x13f20e9c1d308ca)))) (q (q (q (w 0x33a40a341e196ca 0xf545d0414783a6 0x18ae035824883a7 0x32b2143c7a5050d) (w 0x13a43e0462d89c2 0xc9c20d47a59796 0x2c4143489f8646 0x243c2d14287836a)) (q (w 0xc0e31883029357 0xccc3174631853a 0x2a462ad896e93b3 0x2d8a5aac4ed0b29) (w 0xeec38c4b5780ca 0x16425b2cc010e16 0x99c2a14b73935a 0x1d925fac3d309d2))) (q (q (w 0x2f344854b439686 0x1e40b0490b8816 0x31e2639c0d11803 0x103422a4c79801a) (w 0x1b142994c8b8cc2 0x247e0ec891e8d8b 0x10141c6807317e1 0x115422b8bdd07d6)) (q (w 0x168c51989351132 0xfae08586f1110a 0x2fc613282670ec5 0x28cc37b8c8b0bd9) (w 0x96403589949917 0x29ae12d8a6a932b 0x338653586891841 0x14b661086890a59)))))) (q (q (q (q (q (w 0x1a261dd8b891841 0x2e263ad810b1031 0x228661088dd1141 0x2f72671c5b10d69) (w 0xbfc18e4ce79a16 0x1f841f787e69a07 0x10ec3c74d05864e 0x345e2d788029a17)) (q (w 0x16c268cc89917b9 0xe6422b84530166 0x322a68dc07700e2 0x30dc66d4c8b823e) (w 0x4543a64c3783b2 0x248c5e74d1d8fe2 0x57c16f89aa9a3f 0x12b42c049ab9a3e))) (q (q (w 0xb7c12445818962 0x348626e85949a3f 0x1272691c92317b9 0xe3422b449d84ca) (w 0x34963788885126a 0x50600280070281 0x127228cc2f30a31 0x47c3d7449d87a6)) (q (w 0x228e12c88a29a4f 0x26aa4d0c9a11081 0x150a4d5c1890b5e 0xa7415b4d2989c2) (w 0x39a696c3031a57 0xc3460940e78bae 0xb7c46445d78a42 0x26ac4918bc302be)))) (q (q (q (w 0x1e40c485af179e 0x16a42ec48c985ea 0x34be31a8ae49357 0x277a316c2670c59) (w 0x197c1e349df8b5a 0x197e06388d2878f 0x234e03d85b50ba1 0x4962db85df0249)) (q (w 0x1f0233ac67508a5 0x2a8c22a4d319842 0x76461f4aa388ae 0x16bc21a8586987f) (w 0x34d619984be9a67 0x34de186830b17d5 0x34004800f0d1d 0x34ee0ca874c9a73))) (q (q (w 0x34f613e83e50aa9 0x2a562d781951529 0x15742af80bf1185 0x48409185bc9a7f) (w 0x48e1dc83e68243 0x116253ec20d14f9 0x31e26a0c11d06f2 0x291c3a44d43845a)) (q (w 0x76461d4d458faa 0x5f468c867e9a8f 0x316c3ed4d19948e 0x1bf26a4c7d30fae) (w 0x1de26a5c17d030e 0x1d8c6804c6798ce 0x1f5c106883c9a9b 0x352c5f286fe9a9f))))) (q (q (q (q (w 0x1f2403c876697cb 0x1b0636087d69a97 0x35463fd825d0e15 0x172a6a9c17d1495) (w 0x1d4a2e5c2030a26 0x66c39d417982f2 0x30be0c48c2e9aab 0x35326abc4371465)) (q (w 0x1cfa007c00f18ae 0x5f438f4d4d81a2 0x17b2618cc310306 0xccc41b4d599432) (w 0x1cb422087fe9ab7 0x357e22087da9abb 0x1ca26b0c2cd1739 0x28645164d5f9abe))) (q (q (w 0x1e45ee4d638e5a 0x35741dd88609acb 0x359e24184890916 0x63e39d818f0eb5) (w 0x1822062c0c502a5 0x1d8c4964d698702 0x13b62768c869ad7 0x25326acc9e11ab1)) (q (w 0x147461a494d8666 0x2e3448b88629adb 0x35c64d88c469adf 0x221a4a6c0791299) (w 0x354c6014d738776 0x2df42154c039abe 0x1c3c08f87069aa7 0x35d60b0815d00ce)))) (q (q (q (w 0x35de07680f5037d 0x23e26a9c34d1aa5 0xd7c5468add19ea 0x2bfc1a68b4f16fa) (w 0x1a0c1de8c0899eb 0x35e61a6842a9813 0x3166006800918b1 0x1e46a5811f0fe1)) (q (w 0x14926bdc16102ba 0xd3444a45259756 0x35f61dd872c9757 0x35fe3a4810b0f99) (w 0x1b124dcc4d11371 0x1b4442046c589a2 0x2d2c30b4d818fb6 0x292c43187509b07))) (q (q (w 0x1cec21b880a9b0b 0x1d641ce874c9b0f 0x32543ed439d8ea2 0x26c1b080a09b13) (w 0x1c7403587fe86c3 0x2ad655a871a9b17 0x34da485c2b31215 0x11f466d4d378612)) (q (w 0x303623c8c0c99b7 0x2eb24dbc5ad136d 0x11ec6a04d8d88de 0x332e2408cca9a83) (w 0x26e2611c5a51845 0x72c62949b98b4a 0x11fe23f8bda98a7 0x333223ec47d18e5))))))) (q (q (q (q (q (q (w 0x12bc3494bdb830a 0x11de23b8cce8d27 0x2282392c1b50e49 0x12044f048a18b5e) (w 0x31b623c8c6c93c3 0xfaa639c4791a35 0x11e449c43eb88de 0x24e623d8cdc88df)) (q (w 0x29aa344c5ab0d11 0x16a416a4a6b8b5a 0x28c62d48a30999b 0x3382667c26507d9) (w 0x11e45514cdd8b5a 0x5f60be83ea9547 0x31e21f5c3bd0745 0x10e437d42338466))) (q (q (w 0x97438b4ce18e3a 0x1f2a68dc20d1a9e 0x5fc37e4d8f887e 0x2936526872082ff) (w 0x36463bc81770eb5 0x5de526817702fd 0x20520bfc89f0fbd 0x1f3a44fc757022a)) (q (w 0x1dc23e5c7cb086a 0x5e65f2871102f2 0x2aba5f2cd910e75 0x33d46a94aaf8662) (w 0x354e08482e499eb 0x77a6c8c42f1585 0x173430986010002 0x12bc6154001836a)))) (q (q (q (w 0xa740f580010956 0x29f4173824d044e 0x276c480820d116a 0x47c2f285e90c4e) (w 0x1d040c586fe83bf 0x5de0bb8601949a 0x2092309cd630ed5 0x2936422880b086a)) (q (w 0x1dba3e5c7cb0fb5 0x1cea6b1cc9b18fe 0x2bd45b64d9381a2 0x17c0d54af587ee) (w 0x91a6cac0a3013e 0x66c3944d9784b6 0x366e1898c2e9b33 0x29c623183dd14e1))) (q (q (w 0x2c8a6cec07f16d5 0x366c2ec4b2384b6 0x10d421381468bb3 0x21845194d9f885e) (w 0x1de26d0c5d90906 0x17646d081890626 0x31c60187208bb3 0x357c4318c049807)) (q (w 0x199a6d0c0c70e42 0x6243b54b5f96be 0x36960c487749b47 0x369e0ca819b0e3d) (w 0x1d7a6d4c1890cc9 0x355c39f4dab88d2 0x28cc6c884549b5b 0x31c6c8c6f70cc2))))) (q (q (q (q (w 0xbd41424daf8bda 0x36b66d6880e9b63 0x15523d0c7a105a9 0x2d726d9c1b5036e) (w 0x47c3904b5d80b6 0x36860798da09b6b 0x29126dbc40113f1 0x1a0c31a848d076e)) (q (w 0x17646af887f0dbe 0xc4c6da8d909b73 0x10d422081471b42 0x1bdc4918db91466) (w 0x8bc6294d91861e 0x129c117cd6d137e 0x6fc0dd89be9b6b 0x36ee6028a329b73))) (q (q (w 0x16744b14d919b22 0x36fe5f385429b7b 0x221460183b715ca 0x11040a3831308d2) (w 0x18d44918a33086a 0xc3c2ec887f0dee 0x36840a34ae59b22 0x300e21a84411b3e)) (q (w 0x36460ce819b0df5 0x367e3bb846f0ed5 0x3672572cd9b15c9 0x8bc4d04d9b87a6) (w 0x27926cec2590492 0xec442089a106d6 0x1c743ff822f07a6 0x22bc49c8a7500ca)))) (q (q (q (w 0x248c4ed830f0fb6 0x176440e86f70de2 0x20ec189877d0312 0x27965728847094e) (w 0x367267cc3d319f1 0x9dc3484d9d80ce 0x1fb44d08d81049a 0x1f6c2d186111066)) (q (w 0x1bb408b8251045e 0x1ffc03c88c902be 0x1f6c6ce871d19f2 0x168c4918611061e) (w 0x1fb43d585d90dee 0xc4c3be81891066 0x129c41d86bd0076 0x27964f28ae5108e))) (q (q (w 0x1164381c2710e05 0x1294420836b14fa 0x1ffc1e98d9b0762 0x24e453a80650e3a) (w 0xc3c3ed811f115e 0x168c49186610b92 0x1df40c485d90dee 0x1af440e89e50626)) (q (w 0x347c376493995ca 0x1c74032825902be 0x248c1c18cf9109e 0x27962d186110dee) (w 0x23263ff88c91a1d 0x20cc3f687ab13ca 0x24e418787db0312 0x1af4189877d0bb2)))))) (q (q (q (q (q (w 0x8bc49b46bd95ca 0x22bc53a80650ffe 0x1bdc491830f0fb6 0x1df40c485d9103a) (w 0x129c35e800b0626 0x93c29f48af95ca 0xeb403283590492 0x30ac1b58513109e)) (q (w 0x21044d0849b0e9e 0xf4c3ed88471076 0x1844253800b1ad2 0x232437889db0b46) (w 0xc3c3ed8d9d0e3a 0x1eac2ec85a30c22 0xc4c3be88330fda 0x22bc57284a70d7a))) (q (q (w 0x2bd40c48dac8a7f 0xc4c3be86bd0a7e 0x3b4657453f95ca 0xcbe189832e8d7b) (w 0x32743b784810fe1 0x129a3a7c3130903 0xe044d7860906a2 0x60439648af800a)) (q (w 0x14341cf821a9193 0xd24f2c5411273 0x31bc2408af593fa 0x1fda197c32f01ea) (w 0xcba64ec81508f2 0x11e43fd432f8626 0x11e43874d819032 0x199423d87929b37)))) (q (q (q (w 0x1e4e1e483ac88f7 0xeb46cec0550765 0x120401a83c90682 0x3cc19780ed08f6) (w 0x1e4a197cc6f1306 0x10846ce80350842 0x2bd23c9c0350792 0x1d3c6378983065e)) (q (w 0x110c5ad432f98de 0x108c3c9847a8e9f 0x1e4e1c28db888f7 0x260e3e484790f99) (w 0x240e61c825b1205 0x2f8257ac08716d5 0xd3453c848f037e 0x2dae6cd870a94f3))) (q (q (w 0x366e3a684790ea1 0x1ce24b9c97313ad 0x242c6724da1819e 0x258401381e69217) (w 0x339626f84cb06d2 0xb426d6c90b0571 0x16542c682af03fa 0x23a43a780349b83)) (q (w 0x11ea6e1cc6f0902 0xd045c989fd1126 0x23a46e180350886 0xd41e48c6f0902) (w 0x1bea23dcc6f0902 0x65c38f44818322 0x11e440b48e98dfa 0x9d415b44798ff2))))) (q (q (q (q (w 0x371621c872c9b87 0x371e0c681970df9 0x1c7a5b8c0eb16e1 0xc4406044818902) (w 0xd1c0b4842a9b93 0xd4221847b1b97 0x1e2451087c89b9b 0x25e4198806b0fba)) (q (w 0x227418881690856 0x2dac0ba88fd065e 0x327401a847b034a 0x110c24b89891b9a) (w 0xb9a4bcc03511fa 0xbe410689951a3a 0x11ec0b3897885cf 0x11ec1978dc9006a))) (q (q (w 0x5a45f34167882e 0x28c11b8062882f 0xc4423d4237813a 0x59e637816692f3) (w 0x157a4cac3471091 0x170e2c88a290b86 0x1ecc38289b70f81 0x372626e8b269443)) (q (w 0x83464e84611415 0xf546c084f104ba 0x31c01a83d716d6 0x22740b388fd1182) (w 0x11e44bc8983065e 0xd7c4a1447990b2 0xd42488479162e 0x59a23cc8fd02ce)))) (q (q (q (w 0x11e623c84f191b2 0x1f5a42cc3550845 0x31bc23c48d98622 0x25e61a889ae88f3) (w 0x3272505c3291579 0x366c43a886703b2 0xd4235835f06aa 0xcbc44e847902ce)) (q (w 0x11ec18889831312 0x2c5c47e81670d2e 0xd423288fd02ce 0x371c240403589e2) (w 0x1ca40c6874882cf 0x11e61068738865f 0x2aa223dca4908dd 0xa42154481806a))) (q (q (w 0x5ec37e44f1805a 0xfbc3bb4697830a 0x1152433c76f0ed6 0x19dc44ec035023e) (w 0x31c1ee88fd90c6 0x1cc46028c289307 0x66451949899022 0x1fcc385872d1aba)) (q (w 0x368c3f94199806a 0x2af60c488229553 0x2dae3f9819d0e15 0x1dda637c1890edd) (w 0x60c39d4abd957a 0x1d426c0c779193b 0x1c7a6cdc731031a 0x66c3964da38302)))))))) (q (q (q (q (q (q (q (w 0x37360cd87389b8f 0x237a6e7c0351465 0x19dc3074dd18346 0x33c42b4dd3915a) (w 0x208a42bc035197e 0x30242454dd59b9a 0x302601a83bd00d6 0x1c426ebc3dd07dd)) (q (w 0x36466c88733032e 0xd40ec860d0499 0x376663788108c1b 0x208a6edc1891979) (w 0x36ba23dc7f308f6 0x11ea6d7c11f006a 0x13a4534447b806a 0x37760c086fa94d3))) (q (q (w 0x35544124ddf830a 0x378e44e88669bc3 0x22726f2c3d7092d 0x5ec6d14de79492) (w 0x2bbe57783ee9b47 0x20626f4cc2f1465 0x1dc26f5c7f10776 0x267a6f6c81114ea)) (q (w 0x1fe417c818d041a 0x267e68e874d0e5a 0x1d6268ecdcb092d 0x372e01a83ef175a) (w 0x2dc421380f30f2d 0x1bc449a8dca96e3 0xb9c3874dcb806a 0x372c3138751102e)))) (q (q (q (w 0x2dc41ee82e78de2 0x5d40d28d1d094a 0x11ac16c899f092e 0xb9a68ec3d5006a) (w 0xb9e57b83dd006a 0x206438784d1136d 0x372c35f881d102a 0x2dc41ee803510fe)) (q (w 0x6944cf82e7094a 0x1c3a173c2d902ea 0x372c31e8751139a 0x267c4f880350b46) (w 0xf5c1aa842307ba 0x11ac68e82e7092e 0x132c10b8ce485cf 0x1d324cfc4df068e))) (q (q (w 0x36124dbc035157e 0xf743bb8427018e 0x24d464d8dcb08de 0xd437b89230de2) (w 0x11bc3c3875088df 0x26dc01a85a30c7a 0x5d46f2817688df 0x5de23582e708de)) (q (w 0x34a173c5a90ffd 0x21044d0811505f2 0xd416c85a90ebe 0x11be2d4881c81a7) (w 0x260e5f389831121 0xb9c4dbc0d308dd 0x21fa0bbc46b02ee 0xf640cc49cd806a))))) (q (q (q (q (w 0x295c39c4199933e 0xfbc46d88231082 0x204252bc0350dee 0x295c68ec0351b76) (w 0x267c1ec8d911292 0x252457b83dd0332 0x298c396419982ee 0xd43f98d5d14c7)) (q (w 0x295c1f78dd49b0b 0x36144c4c9491312 0x6642528b7107ba 0x30820ccc17705b2) (w 0x236c411883d1baa 0x252401a86f707de 0x295e6c28af707ba 0x347640889cb1a39))) (q (q (w 0x6640bb894914ae 0x372e01a8d6694af 0x1fcc37b88db1b8e 0x26246e3c0351292) (w 0x2dc41ee819902ee 0x66616c8a57094a 0x30c43a9817b0ee1 0x322430787709313)) (q (w 0x2e42b14a579046 0x37962138c318f2e 0x37940638c0310c9 0x12946f183dd084e) (w 0x221451983b7133e 0x1bdc49a892314ae 0x5dc4a482d90de2 0x295a432c0350332)))) (q (q (q (w 0x29240cc8177185e 0xd40bb894910ca 0x31bc01a8dba90cb 0x5dc4a488651022) (w 0x359c52b48658332 0x1bc437b893511b6 0x32f43b84c03806a 0x300c6ddcc2f197b)) (q (w 0x21940cc81771292 0x31bc1dd8c909807 0x1fc440e88111032 0x5dc0cc88651806) (w 0x24540ae4177806a 0x292452b4199806a 0xc4c54e4865806a 0x2cea524c4a3163a))) (q (q (w 0xc7220bcb19082e 0x168c31e8c39114a 0x295e0bb8417006a 0xd452b8abf0ea5) (w 0x252420b8cd494af 0x1d0252bc17714ae 0x109c0638a590f0e 0x24d431e845507ba)) (q (w 0xd464d86f10b46 0x260c59d4c0394ae 0x300c4a48cd51276 0x199a4c1c17714ae) (w 0x216c5af4a578db6 0xbd41278d13104a 0x1e5440f831d0642 0x21fc31e86df1052)))))) (q (q (q (q (q (w 0x5dc2a38a490b46 0x2d7e01a846b1292 0x24d40638ac31139 0x1dc408f86f10bda) (w 0x260c235894916be 0xd455f4983806a 0x28f41ee8de6957f 0x2b0e01a8b030b32)) (q (w 0x11bc2358abf0ea1 0x11b24c1c9831022 0x14645884b5f8906 0xd428e8b071a26) (w 0x1bdc46d8d670a33 0x5dc01a84831292 0xeec3bc49839306 0x14646d78c038ed6))) (q (q (w 0x11b228cc035110a 0x2eb44744d679632 0xf741eb86f70cc2 0x5d424b83550846) (w 0x23a64c1846d006a 0x2b0e5248ac30ee1 0x2c4412782f30635 0x378e28e8b071a26)) (q (w 0x764362839b12a5 0xc4c3dc825b123e 0x32f401a86f30d32 0x21fc31a8de3104a) (w 0x1fcc4148ac31042 0x260c0bb88e908d6 0x11ac6b3439b806a 0x1c3a362c94919aa)))) (q (q (q (w 0x125c3a883d70322 0x1b141cd881108d6 0xe6e0bb898302ea 0x99c6c848e996be) (w 0x2c44185830d18ae 0x14745448b071a26 0x29246174ac38906 0x2d7e02f8bd09493)) (q (w 0x2d4c0b883551b22 0x102c213842314c2 0x96c18d4a6182ea 0x2c441798d55197b) (w 0x29860cd848314c2 0x144c6e38a6b1aa9 0x1afc31a848314c2 0x2b0c0ba86c510fe))) (q (q (w 0x5dc4c1839b11d2 0x260c1cd8c2f006a 0x157c16085c28737 0x17fc2718be7094a) (w 0xe6c362c5730b1a 0xbe42d68aa491d3 0x11543a087790cfe 0x260e01a8c9b11fa)) (q (w 0xbe42d68aad1495 0x260c3a888190ede 0x2e84063817502d2 0x1634273835f17ce) (w 0xf7423680350ae6 0x16b46218ac49307 0x2d9460d4a61904a 0x27c46c8803514c2))))) (q (q (q (q (w 0xab4095815300be 0x25bc16881bf0616 0xfdc07980f102d2 0x204447e877082a7) (w 0xc2e2d78518855b 0xc2c3f888a11031 0x54c6dd80c7055a 0x260c23584e717ce)) (q (w 0x17fc474889107ba 0x15cc2c684cf1452 0x27045f141538736 0x2bdc25242ad9872) (w 0x37921cdc55d0617 0x16943bc430b8616 0xbc4d945198efa 0x128c1a38aff0856))) (q (q (w 0x14745888b0691d3 0x270606787309307 0x29ae0a9844308d9 0x15942ae820d14d9) (w 0xfbc44189db07ba 0x208c64487f30de2 0x54c2178829006a 0x29b6535846b1292)) (q (w 0x27e2552cc290e59 0x13fc1ee84991862 0x834552837307de 0x10bc51982d91baa) (w 0xc4c01a86f113b6 0x25242178de91292 0x54c536803508d6 0x25245848d1d14d6)))) (q (q (q (w 0x29b60a98a6b08d6 0x3cc1388a5d0f71 0x15944fc8561018e 0x21941f7888307ba) (w 0x20a401a88230fe6 0x30cc4be882090cb 0x10bc414882510ca 0x11ac5368cd502a6)) (q (w 0x298a432c03514d6 0x10bc5198d5508e6 0x33540a98a63806a 0x11ac68e886514da) (w 0x111c5368cd514d6 0xd4376415382a6 0x219665286f08ddb 0x368c390818d0e81))) (q (q (w 0x1d341f7875894d7 0x1bc449a84550216 0x2b12536c03510ce 0x19d461c4aa5877e) (w 0x1c540ec87048ceb 0x2a161de8a84955b 0x2a12562ccd91831 0x99c5f54a85806a)) (q (w 0xf744d44b1184ca 0x3342fd833e9353 0xc8460083a71786 0x1a0c31e88990caa) (w 0x1c9c22084890d1a 0xd43dd877f00f2 0x10ac1ee8aaa8bf7 0x1f3a555c035084e))))))) (q (q (q (q (q (q (w 0xfbc3ea4be39b32 0x4bc0df4c1b8f92 0x66c57c8c38825f 0xd43f987fb0e5a) (w 0x4be099812e95f3 0x2eda099c25b0d11 0x1dc4399825b00f2 0x1a2601a87b9104a)) (q (w 0x1de439d80cf1801 0x1a225dbc0350f82 0x1a263b887330302 0x30a638280cf0df5) (w 0xe9a542c1871509 0xd41b983ef159a 0x1f6c6cc8c94959b 0x33c39d4c318f9e))) (q (q (w 0x76465187749887 0x239c52e82b7192b 0x32e2652c0350de6 0x7643e04cb9849e) (w 0x347612d8cd9906e 0x1b143ed85a907dd 0xc2c1ee87d50f9a 0x170452b430b8886)) (q (w 0xc0417f886d03aa 0x33c42b85e70332 0xd40bd85a91302 0xc0620b83148333) (w 0x285431b832f0641 0xc043eb84d104b6 0x16a447487d303b2 0x34ba180c7af0fb6)))) (q (q (q (w 0x260411d809f0bc6 0x304c66284f10216 0xb4407b81a90ece 0x5d4394816902ca) (w 0x1f5c5d083f70b5a 0x2f9c1b3835f1122 0x17fc513858d09ce 0x1ebc3e683010ae6)) (q (w 0xc2c23587490886 0x8ee01a81530f92 0xc063ea84a515dd 0x1f243b38d4b1a31) (w 0xc042238b768617 0x1f344778c310ae6 0xc060a9823b0f92 0x14b2278c23b08d9))) (q (q (w 0x292443a87d7099e 0x30cc1a38ae10a26 0x26060a987c91606 0xbcc1278d5f11f5) (w 0x54c4c18d131586 0x28543614a49806a 0x295e268825b0a66 0x76452487d70776)) (q (w 0x1f4c3ed85a70f92 0x13c43d781531302 0x54c11d87cf0602 0x23a661988e889e3) (w 0x144c6cc852d0fad 0x16342b584cf09ce 0x111c5138c570bfe 0x15cc3e7846d0bae))))) (q (q (q (q (w 0x8ec18084f112de 0x1daa11dc1530f92 0x69415d872d019e 0x1e842d1870b0c46) (w 0x237c4cf817518fa 0xc0601a87b307aa 0x96c22a81450635 0xd457b83dd1356)) (q (w 0x43c1b88640828b 0xf7422a84530226 0x7742b284090aba 0x25f42688a150b06) (w 0x24d40a284a50fee 0x1bcc378863d10da 0x110c18087fb0b46 0x1d343fc82e70f66))) (q (q (w 0x1f743c487f10ffe 0x267a087c0350fea 0x2b32089c44307aa 0x32920a2c6f50cb2) (w 0xc062528a6d0e06 0xdc601a89151801 0x1dbc40a81d91382 0x237c0ba83010813)) (q (w 0x44c221810f0622 0x31c34d43018476 0xdcc12c8aab0496 0x2104655871d1b16) (w 0x2102278c1a50b52 0x1e42d4875f19ce 0x11bc278893b0a5b 0x237c0ba810f0602)))) (q (q (q (w 0x1d92180c1130886 0xf7452389f902d2 0x16a437883ef126a 0x1edc3e287470f7e) (w 0x43c22188df0602 0x27ac41e4301806a 0x2062278c0350eb2 0x13c41f7875113d6)) (q (w 0x3354188886700f2 0xd41a3842b018e 0x43c2218af707ba 0x2c2a278c23b0602) (w 0x27e42b18623018e 0xd41f783dd0b46 0xf5c0d284968c83 0x13440cc8738834b))) (q (q (w 0x1ddc41a883d0216 0x19043cf882d0eb2 0x1df234dc4a50a8e 0xd43af884110ca) (w 0x28c234dccd50d36 0x340c1434703806a 0x259c52e863d00ea 0xd4083817b0b46)) (q (w 0x204c39880cf0332 0x206440e84d10f22 0x1a6c3a8876f102a 0x8ec0a985470622) (w 0x43c1808cd51a0a 0x6943b2419989e2 0x25ac49a8a21148e 0x1f0426886f50de2)))))) (q (q (q (q (q (w 0x1f143a387bf0f7a 0x43c22181990f6e 0xd4278830119aa 0x13ac62b410f88da) (w 0x2a2418283071676 0x18da0ccc51d1306 0x1ecc63e8c39142a 0x125a143c7f709a2)) (q (w 0x28540ba86c31516 0x134412d8c7d050e 0x1ecc3fd87f70886 0x1c62180ccd50ffe) (w 0x192a04cc8370132 0xdd419f82130bfa 0xe94124822503ae 0x1ac298824b0746))) (q (q (w 0xcfe01a8715077e 0x92a1bac4d11429 0xcfc0ec83751b16 0x21dc32a896b0132) (w 0xc8431a86370c72 0x335420581a513e2 0x310c1b8433f8886 0x13c641b877903b2)) (q (w 0x17f63ab8d650ee9 0x178c2fe81d906e9 0x17f661c86350c6e 0x1df465580790b8d) (w 0x13c412d85fd0ebe 0x18da19fccd5067e 0x20640ec8c3906ea 0x54c19f881d102a)))) (q (q (q (w 0x6641808cd509de 0xcfe08788e90476 0x171e0d28aa50e09 0x1d9403c886b17b9) (w 0x110c268825b0b8e 0x1f143a387bd0f82 0xc0466a833f0f6e 0x43c474823b0332)) (q (w 0x1a5c1888600821f 0x5d4221849707ae 0x1fea087c23b021e 0x28520ccc7ff050e) (w 0x208442d863703b2 0x4ca143c8a11872 0x1ee43de87c109a2 0x43e087846c8267))) (q (q (w 0x1d4a180cd3b0fe5 0x367a19fcda713e6 0x1dc056876f024a 0xaec0d9803f00f2) (w 0x23ac123824b056e 0xc8431a8877121a 0x31c1b841259a0a 0x263c4b486ff0856)) (q (w 0x73c092824f04b2 0xc441a384df0996 0x4966c2894902a6 0xd441489ab1049) (w 0xfbc5318aca8b8f 0x171c4508819107a 0x25240a18d85024a 0x8ec087834708d6))))) (q (q (q (q (w 0x2f2c14d85fa824b 0x263c13387650a46 0x12cc20583110ca6 0x1ee460487050f8a) (w 0x2c8c3e045c788d6 0x1f143df83730b8e 0x252409287b70f66 0xd4087823b08d6)) (q (w 0x188c696831c824b 0x168c12a82510c6a 0x1ffc63e8a3110fe 0x171e01a87f50f12) (w 0x17ee40886411045 0x20d40ec8da106e1 0x190420445fd8eee 0x11ac4a483110bfa))) (q (q (w 0x50c0a985c7094a 0x494087846b1292 0x2ecc51941258476 0x11ac4a481250f72) (w 0x13c2092c035021e 0x1e44934287850e 0x32ac3be825b1842 0x4ca204c8451052)) (q (w 0x6641888409050e 0x2524092898311d2 0x43c11d830908d6 0x2740a882b0824b) (w 0x315c1b2828d05a6 0x148c0fa8b81133e 0x194c4c783d90b32 0x2b6c26f84cb1172)))) (q (q (q (w 0xd1c0ba846b0622 0xc4434441338612 0x546554823b185e 0x66641481890ef9) (w 0xa1e3dc81890ec9 0xc444a4813302a1 0x43c23581250476 0x31bc32087768267)) (q (w 0x4cc25285fb0312 0xc441438aa91292 0x43c23581250476 0x1e41ba88ca8267) (w 0x20943b881d904b6 0x76452b41519042 0x6246d28c030ef2 0x4cc4c188e902a2))) (q (q (w 0xc445548199050e 0x252411d8309024a 0x512087c10f08d6 0xd451a4125806a) (w 0x51622286c48267 0x2be20a8c1fb0c0d 0x11b2143c7f30b5e 0x35aa0a2c10f028a)) (q (w 0x50417842b198ae 0x5a460980f70a06 0xfdc5488ba102ca 0x1634448835f17ce) (w 0x25bc2b9823b088a 0x14ea0a2c10f028a 0x514236416589d2 0x138c25285c2828b))))))))) (q (q (q (q (q (q (q (q (w 0xdd62b984470b1a 0x2d94156815b0ef1 0x27c44da8a610b5e 0x2f9c5e980c71172) (w 0xc44082814b029a 0x315c1468cd305e2 0xdd44b785210a06 0x133c3038a270a26)) (q (w 0x1634273846b06be 0x2d1c1848573088e 0x8ec087814508d6 0x1f6c2d48c1a821f) (w 0x16a46eb839a828b 0x52e3e487d50fb6 0xf740928b711a95 0xf544cf8145094a))) (q (q (w 0x1f243ea87db0b52 0x2bdc1ee8674824b 0x223c6a44145806a 0xcbc0a58565028a) (w 0x1f543ed85a906e6 0xd409287d70f92 0xc4c18541258886 0x43c3a481250f9e)) (q (w 0x4960a987d50f9a 0x54c092846b1861 0x494187810e824b 0x5d4179865e824b) (w 0x93c51b8be71a96 0x2cec20b8b191306 0x57a0a2c0351a26 0x352c0bd810b10d6)))) (q (q (q (w 0x1f5c12d83130ece 0x1f6c2d487cd028a 0x54c08781250e92 0x1f3a092c46d006a) (w 0x43c092846b15ca 0xd40a987db0b52 0x24b2092c10f061e 0x138c5f384a50582)) (q (w 0x43c22385ff0b1a 0x25520a2c1250ae6 0x16b412d87671a96 0xcbc3eb80c701e6) (w 0x110c2c684e717ce 0x54c23680350ae6 0x2faa0a5c125021e 0x175c2238a271662))) (q (q (w 0x54c0a2814b0ae6 0x43c1878125021e 0x49601a86e0821f 0x5820a2c03502b9) (w 0xd4209414b806a 0x54e01a848c829b 0x57a0adc0350911 0xd40b1415d806a)) (q (w 0x58601a845682bf 0x114a0b1c03508a9 0xd4245423b806a 0xb0601a8486855b) (w 0x106a185c0350831 0xd420a4375806a 0x102601a84588737 0xe921d1c0350745))))) (q (q (q (q (w 0xd41d043a5806a 0xe9e01a83a68743 0x257a209c03512cd 0xd44aa4415806a) (w 0x106601a891c882f 0x292a20dc03511f5 0xd452e4453806a 0x115e01a8a5e88ab)) (q (w 0x168a22cc0351105 0xd43794487806a 0x122e01a86f08913 0x1bd2246c0350ded) (w 0xd452944f1806a 0x171e01a8a5a8b47 0x1aba2f6c0350bd9 0xd45ac45fb806a))) (q (q (w 0x180601a88868bfb 0xb22320c0351759 0xd459742c9806a 0x19d601a88788cbf) (w 0x2212144c0350511 0xd44724689806a 0x1a6e01a8c808d2f 0x233a357c0351951)) (q (w 0xd464c46c3806a 0x1b8601a8c908d8b 0x2672368c0350da1 0xd464546f1806a) (w 0x1bd601a891e8de7 0x349237bc035186d 0xd45d34865806a 0x21ae01a8bda90cf)))) (q (q (q (w 0x355a43cc0351529 0xd44d5487f806a 0x221601a89de9107 0xfaa443c03512f9) (w 0xd46ba43eb806a 0x232e01a8a82911f 0x35ea467c0351ab1 0xd40bf48e5806a)) (q (w 0x23a601a8ae482ff 0x17623d0c0350f41 0xd46b945d9806a 0x23ee01a8b8691d7) (w 0x300248ac03514b1 0xd4538491d806a 0xd601a853e923f 0x1a2a29fcd230919))) (q (q (w 0xf545d1468b83f6 0x257e06a8a1092ab 0x1d924b3c6710615 0x6a2485cbcd1216) (w 0xafc461497d8622 0x1abe35787ae9187 0x16542ba81fb001d 0x244427382390b1a)) (q (w 0xe7c2a0400f8722 0x283c2a2451f8a3e 0xf54224800e9303 0x111446b400f88ca) (w 0x1daa007c573001e 0x260e3f787b308fe 0x201c3ba847f0f79 0xdcc23b880888ff)))))) (q (q (q (q (q (w 0x267666f870c88ef 0x17924cfc0690295 0x2abc1d249ab9572 0x277e21e86469383) (w 0x210a4f5c2af05a1 0x27ce127825b19fe 0xab2507c07f0765 0x3d45d84a218d06)) (q (w 0x28c603c83a4944f 0xe92519c3b90559 0x4240ae4a35928a 0x292606485be946f) (w 0x3e2345c22d0d15 0x1cf2525c0050016 0x1a0c0a94a538336 0xfd45274a578bc6))) (q (q (w 0x24ce49982ac94b3 0x296e54782391481 0x32408080a90289 0x70417a831a8153) (w 0x75c102820b0b7a 0x1844125824903a2 0x236c1604a5d8c7a 0x297e2d38435091a)) (q (w 0x209a530c899090d 0x6343ae8a5308d6 0x22640a54a538e7a 0x29b610685c694c7) (w 0x29c6529842f1b9d 0x2a0e2f388e71969 0x2a2e1ae83571449 0x1552548c6690735)))) (q (q (q (w 0x24d420446cd8d9a 0x1b363668682952b 0x8ea552c4990d8d 0x4ca335c66b126a) (w 0x13ac59d4aab87ca 0x2ae61f28408955f 0x1df2483c973120d 0x19dc20449738a6a)) (q (w 0x2a9e24d8aa69587 0x146a54fca9f0e75 0x28d44cf4acb99c6 0xc4c0d44a3580d2) (w 0x2b862d78c96959b 0x2dbc1a087931231 0x224c232874f1726 0x1d3a3c9c949079e))) (q (q (w 0x2b823a7c465001e 0x139c291858d198e 0x24f43a781fb1502 0x1e4c1e58c270f26) (w 0x1542d6868e8e9f 0x2ec44983b3075a 0x20923c9c4230856 0x1e4a572c5af0b5a)) (q (w 0x1d3c1a08ae50792 0x209c4ee87b88e9f 0x207c3f188211046 0x111c3a747938b5e) (w 0x167c1838ae093bb 0x110c4a44aef95fa 0x1f6a3a7c74f13ba 0xbc46e989dd8b52))))) (q (q (q (q (w 0x26fc5ec859f0ab2 0x22c59c82690282 0x19402a816b1276 0xecc48c84eb06d6) (w 0x279c4b1853b0c32 0x5d41e7846b15c6 0x3354232846f11aa 0x16a442341419292)) (q (w 0x19fc31e83188ab3 0x16a43af82f90c82 0x11bc46a817508d6 0x24641ac8475049e) (w 0x33544a483cf08ca 0x16a43cc884695ef 0xb640a38af707ca 0x24641a184a508de))) (q (q (w 0x33544a483cf08ca 0x32ac070841495ef 0xc3c49d87c500ce 0x1d3c407871d0622) (w 0x1d3c57b89dd0b52 0xd0c2cc88d502ea 0x24641ac8475049e 0xf3c23281410a3a)) (q (w 0x87a0a0ccd51292 0xf2446ac22d16ba 0x23541e5826c95f3 0x2c2e1e48ae491ab) (w 0x2c2a591c4e915dd 0x16bc4104b0b8796 0x2d1e2d68842965f 0x20625acc58d0281)))) (q (q (q (w 0x2d962d6880b07ca 0x7b41ba801d156d 0xde44458671097e 0x153c2fd86d30daa) (w 0x206441e88370936 0x202c3d187e9105e 0x2d642b28b650b5a 0x6ec0538943168e)) (q (w 0xe2c1988a6506b2 0x80c2be8b5d1232 0x50446a8b0b184e 0xd0c48c43798e9e) (w 0xde658583790bf7 0x1b4e1d9816b0351 0x71c0d4831305a1 0x23544be821a91ab))) (q (q (w 0xd642c685950af2 0x125c5ae81410da6 0x2b941e48ae508d6 0x147454081408da7) (w 0x208a1bcc3790da6 0xaac57046d38b5e 0x139c5cc42ab97b2 0x5044beca8111ab)) (q (w 0x2d662d78826956f 0x24625aec5af0f71 0x2dc60a0859506b2 0x14842858745094d) (w 0x5042ff837916e2 0x1d162d68d3886f3 0x241e08a82f9120d 0x5041bc8b550e89))))))) (q (q (q (q (q (q (w 0xde60a08b9d156e 0x187c4808ced0495 0x20dc4f881d90576 0x3542c684e306b2) (w 0x15e4166873b0f82 0x1d3c40583790282 0x19ca3a2cab70b5a 0x20dc5b283751376)) (q (w 0x3541988343168e 0x1f0439d83691286 0x34e416781fd03fe 0x1d3c2d6880b0e8a) (w 0x7fe1bc8ab70282 0x2b942358acd092d 0x72c1bc82d1156e 0x2b941e481ff038e))) (q (q (w 0x119457241ff956e 0x5060a081ff12fa 0x7fe66a844915c9 0x163a1bcc5a91081) (w 0x11944a485990dde 0x25a41ae853b0a46 0x2e5c0a0836303fe 0x1cfa0a0c14103fe)) (q (w 0x245c1cd47458b52 0x2ade2d4875e922f 0x45408f893b0346 0x2d562d687d6959b) (w 0x20625b8c5ad0eb5 0x16b43bc4b878b5a 0x2e9e2d6873a9747 0x25225d6c5ad1015)))) (q (q (q (w 0x26fa5d8cae512fa 0xc5210dc38b0436 0xa2c1784bcb85e2 0x2a4c0e2862911de) (w 0xdac22f80650106 0x2e5c5fb8895141e 0x14742ce86d306ae 0x333c570824f0a26)) (q (w 0x2ec44b4894917ea 0x2a0457281411616 0xeca145c94915ca 0x117e2a08ae3012e) (w 0xd042cc8af713b9 0x237c22f851d1232 0xa2c2328141172e 0x18a614589551616))) (q (q (w 0x11bc2ac834b1281 0xc3c146890b0b1a 0x164006862905e2 0x25c1d8893706d6) (w 0xd6423a8af904ce 0x166448c83310682 0x117c291851d0b3a 0x5045cb88df034a)) (q (w 0x36585828b08ca 0x17fc5a2828f1821 0xf745b28b470ae6 0x28b42f2893502c6) (w 0x2e9c5c38cd5175a 0x2d1c5b4894280b3 0x23f43738b6506d6 0x2eb402c80d116aa))))) (q (q (q (q (w 0x2e9c5d1810b0e9e 0x7fc5d081a502ea 0x3466a8b71170e 0x504145846508d6) (w 0x16bc3f9400d9616 0x1ad428d4059801a 0x8441048aca812f 0x2fc46189ac8283)) (q (w 0x8262b9892d0aba 0x7ec5708b2b0f25 0x14ec2a1858f0a46 0x129410485270afa) (w 0x16644a48ae505b2 0x2b944a483631222 0x2bba104cae51612 0x147446681650b12))) (q (q (w 0x2c8a0b2cae51292 0x2b944a4853b0b12 0x19bc2498b588517 0x1644a4842f11e2) (w 0x29ac48e428f9a2e 0xc2c33984691132 0xc3c18888e11216 0xccc1478d1700b2)) (q (w 0xa2c28984471a2e 0x23bc0b286d3094a 0x25242178b2f0412 0x834641416580b2) (w 0xff422e82f111de 0x79c0028007043e 0x15841ab84cb039e 0x31ac1558ae1054a)))) (q (q (q (w 0x12a42b98c8703f6 0x1b4c2238b270932 0x296c466824f0a26 0x59426e8a41151e) (w 0x1b3a0b2cae51292 0x1c42104c1d904fa 0x164035828b8b5e 0x5961ae8164851f)) (q (w 0xaae0b2844906f1 0x20ea1a5c9550ab1 0x163e0b285a90892 0x1f12314c49102c9) (w 0x19be2d4873f01aa 0x19aa367c363164d 0xdcc58a866b87ca 0x163c4a0846508de))) (q (q (w 0xb9c0b2842f0886 0x1f122c7c379001a 0x12a436746e78b52 0x5941a58b090b1e) (w 0x20ea1a5c1650892 0xc444ee458f8b52 0x1e4106893b0e9f 0x1acc308824b048e)) (q (w 0x126412781cf09ee 0x1b3c4b484cb0a26 0xd5c1b1862913ce 0xaac232846f06e6) (w 0x5944aa82e71612 0x2c343cc4247801a 0x2c241b18247094a 0x18a41a584650886)))))) (q (q (q (q (q (w 0xc445aa416582ca 0x5960b281fe848f 0x1f020ffc5ad106d 0x60423e42ab8626) (w 0x1f041878b548697 0x342d687fa86c7 0xc4c0fb81e68c53 0xd7c1aa84cb18ca)) (q (w 0x1e4e0688a348d9f 0x2d1a47ec06b0749 0x9c41ee8b6511a2 0x188c33682b906ea) (w 0x35447e865d0cae 0x2eb42328cd5174e 0x59457281a50e32 0x2cb426546578b5a))) (q (q (w 0x138c2c685950af2 0x195c198833303fe 0x5945d68cd50f82 0xd8a32bc3130b5a) (w 0x184418c809905f2 0x12e44f8869f0c7a 0x133c271849903fe 0x119466a89430926)) (q (w 0x5940d287190322 0x2b942358b710b5a 0xc4c4af87c08133 0xc660ff85ad099e) (w 0x3457284651511 0xc642c68599094e 0x33545d68ba70132 0x126c2d1436382ca)))) (q (q (q (w 0x15941b1883d06e6 0x5940ff83190b1a 0x2e9c5d68b8719aa 0x2645a38b650b5a) (w 0x1f0218ccae508ca 0xc441898b55120e 0xc64271858d0aca 0x2e1c66a8099168e)) (q (w 0x2eb42358b7108ca 0x26657285ad02ca 0x132c0fe80270071 0x7fc271859506d2) (w 0xedc04c83310666 0x33540b281a50cae 0x7b2013cbad15ca 0x157435281ff0932))) (q (q (w 0x191419a8573147a 0xf7c60b836d168e 0x58441e83dd16ca 0x24d434c8a4702c6) (w 0x2e2454f85e50bce 0x15f45d680271746 0x20bc3f487a319aa 0x2dc42328b870b5a)) (q (w 0xe92013cae508d6 0xdb403a8603078e 0x24d432c81611546 0x6a42f285e9011e) (w 0xf844fc80c7028a 0x1fa43d185af07ba 0xcc45a38b87105e 0x2e840ba816515ae))))) (q (q (q (q (w 0x9c006810f162e 0x11945d18b8919aa 0x23e572846b0b5a 0x153c24d8a891079) (w 0x23c0b1867912e2 0x11ac5c38ba31712 0x2b7425381ff168e 0xd642c685990aca)) (q (w 0x1194006810f15ae 0x335401385ad15ca 0x80c287408f82ca 0x27c40358249074e) (w 0x25c42a7849b107a 0x19ec33c86110cb2 0x91a04cc7190cfe 0x2dc45c380990c82))) (q (q (w 0x129c0ff8b4708d6 0x16642b2833115ba 0x43c56b83590b1a 0x33540138465001a) (w 0x2b942d6808f034a 0x5a44fc409982ca 0x2e84047809907ba 0x1194013810f162e)) (q (w 0x9e0068cd515ca 0x237a047c5991301 0x76445b409982d2 0x2d743698b2f0936) (w 0x91e188814683ff 0x5942138099004d 0x83458386d28633 0x31a430d862705d2)))) (q (q (q (w 0xc644778b5d04fa 0x109c18880c701e6 0xf941ee8165048e 0x22442c642e9804e) (w 0x237c566874e8633 0xd8e01381651292 0x24f41ea858b011d 0x7fa047c57902ca)) (q (w 0xcc42a38b0715ba 0xc6404780c70846 0x7fe0b2842701e6 0xf941748363048e) (w 0x91e22583dd004e 0x230c286800b0711 0x1d8c28e88c50622 0x13742b084a5054a))) (q (q (w 0x250c2b9855d09d2 0x344aa8b590bfe 0x19bc50842e982ca 0x2cec18984cf0dce) (w 0x16a46c5436d9292 0xae430f8659074e 0x277451786e70cde 0x158c1b9827101a6)) (q (w 0x11ac1b684a506f2 0x279c2c78333034a 0x594087894107aa 0x342258949004e) (w 0x112c12382e90ab2 0x1d3a15cc02707ba 0x2524235851d01a6 0x112c12382e90572)))))))) (q (q (q (q (q (q (q (w 0x11ba069c02707ba 0x23a123c94908ca 0x594273858d0626 0xae601380d3048e) (w 0x594663856b0b2d 0x139c0b28b3286db 0x126c10443c7804e 0x1b4c594820d165e)) (q (w 0x8265ac81650952 0xf862a88aa10745 0x26fc286849906d6 0x167c14785650412) (w 0xf1c5708235045a 0xedc1ec824f04fa 0xc4c488896316ba 0x5944a18b5911de))) (q (q (w 0x91c15c84e706da 0x2e64188802701a6 0x594069824709ce 0x59446a40d3804e) (w 0x159410442479292 0xf1c57082350b3e 0xc4c4b18b5d049e 0x139c4a1824706da)) (q (w 0x23bc4a48165004e 0x24e468942478276 0x4ec09c82470a3a 0xf82123c02708c6) (w 0x159413e828f0932 0x8b42cf88ef137e 0xf1c57082350622 0xc4c1db83d916ba)))) (q (q (q (w 0x14744668d1306da 0x9c273894316b2 0x91c1b5894902ca 0x93c14786968573) (w 0x24444b183b707b2 0x9c4a488ef041a 0xae4369824706d6 0x5942738b990622)) (q (w 0x1632123c949004e 0x16644a4828f82ca 0xae64a4802709ce 0x16321e3c4e71291) (w 0xe7c10443e18b36 0xc4c4b18b5d049e 0x116c1f0859f0aca 0x23bc4a481651286))) (q (q (w 0x82459a8ae08413 0xf1c4a4836d02ca 0xc4401382470572 0x91e5718ad68413) (w 0x25240b2894307f6 0x9c2738209004e 0x139c01342b99292 0x284c356436d9292)) (q (w 0x250c5ac83730936 0xfea1e3c94902ca 0xf1c59784c3068e 0x1b4c1b689430952) (w 0x59415c85130a3a 0x23c44a480d3004e 0x12a459442b98412 0xc4c019436d8a3a))))) (q (q (q (q (w 0x13742ca81fb0952 0xba42a3836d184a 0x5944a482090572 0x1436743c7804e) (w 0x8b41e3850d0712 0x2a3c61281fb15c2 0x13742bc859506da 0x151c0b2800d14f6)) (q (w 0x8244a482b905d2 0x3455d43c7804e 0x15944fa8aa687c3 0x126c0ff85a31a2e) (w 0x5941f086d306e6 0x129c59788f101a6 0xae41748547078e 0x7fe01382091292))) (q (q (w 0x8260b288d5004d 0x82415cc3d50a75 0x2a3a104c02703fe 0x139c10442e987aa) (w 0x13ac1344209804e 0x167c29d896317b2 0x9c24d84f70a26 0x274c0b281ff034a)) (q (w 0x34c1b9823b0cf6 0xaec19884c6878f 0xc4c373866f06ea 0x163c26f8add1282) (w 0x19e4311866d078e 0x12a41b9823b0cfe 0x3424a8b1b06f2 0x59401388df01a6)))) (q (q (q (w 0x824237854703fe 0x19841b18408878f 0xdcc24d854f0daa 0x12cc2538abb06f2) (w 0x9c2a380d3001a 0xf1c2b2820908de 0xfee2cc89e686c7 0x8241b1858f07aa)) (q (w 0x11941e3802703fe 0x2a943cc436383fe 0x34c1fd846508de 0xc444ee820d03fe) (w 0x82401383630ab2 0xf1e0ff802707aa 0xfee28e8ae71a25 0xde41e38caf02ed))) (q (q (w 0xc4404c89dd07f6 0x59401381ff001a 0x26610483630ab2 0x8242358465136d) (w 0xc4410489dd03fe 0xdd4189866e82ef 0xccc25c869d0ce2 0x2aec08784991282)) (q (w 0x5dc59d8465099e 0xd8c2ac80990b1e 0x9c10480d3001a 0x125458d409983fe) (w 0x2c6c29640d388ca 0x11ac24a846f021e 0x26449d800d08ca 0x9c4a488df02ea)))))) (q (q (q (q (q (w 0x3443a2417782ca 0x163a0ffc1750296 0x2c0c2678499158e 0x14740698b3b1576) (w 0x7fc2f38699001a 0x237c0bb894108ca 0x24ec0b280271292 0x291c55b40d38132)) (q (w 0x179449a80d306f2 0x1194235846f03fe 0x252446f80991276 0x5dc4a08165004e) (w 0x34e04c893b00f2 0x23820bbc02712aa 0x5de04c817700f2 0x139c2c685990571))) (q (q (w 0x5945cd802683ff 0x230468b420981a6 0x7641b880c701c2 0x1e4a15cc09911c2) (w 0x26ac4cf43638666 0x10ac21180c707ba 0x126c47183631a2e 0x344c61286d3165e)) (q (w 0x250c5ac809911c2 0xa2c2c6856506aa 0x9c27383b707b2 0x2f2a1bcc16501a6) (w 0x2ec1628bed052e 0x166c0b2842b0846 0x2cbc2308cca852f 0x26447082b901c2)))) (q (q (q (w 0x132c1b18b2e8573 0xae45ae82c311c6 0x7ec59c82971a2e 0x16342cc8379049e) (w 0xf641aa828b18ca 0x139c4a18209076e 0x119423488e11312 0x34c04c802702ca)) (q (w 0x23840c088e28413 0x29cc59b84a88517 0x2dd214bc4e91286 0x13a44a18595162e) (w 0x11dc04788f08573 0x52c2f486590746 0x7ec2a2890b076e 0x2cdc51485950b32))) (q (q (w 0x14d453484e902ee 0xae414b8099038e 0x59401380d30412 0x23c04c828a811f) (w 0x594047817511be 0x2b5c68b408f804e 0xa3c069409987ca 0x5de069802709ce)) (q (w 0x12641b580990b45 0x302c1f08ae3073e 0x159410488f102ca 0x23c2bc8ae10b32) (w 0x139c0bb857316b2 0x345a047c02701a6 0x126c2d183e5048e 0x15940b28b29165e))))) (q (q (q (q (w 0x12a40138b590b32 0xdcc06981770ae6 0x824478808f0da6 0x26613281a8811f) (w 0x5de08f8ac31159 0x9c0698955011d 0x1640b281fe804f 0x9c314800d05ce)) (q (w 0x18ec46d82ac801b 0x1fcc5b582d5004f 0x333c17483b70e16 0x3463d852314b6) (w 0x16653d8579052e 0xf2c52d8c571649 0x29ec14b857900b2 0x23e4e688ba80b3))) (q (q (w 0x1eba069c06702b9 0x59666887d30dea 0x1a0a0ffc2890e6d 0x273431a4209939a) (w 0xa2e0068480848f 0x343e787870ea5 0x1c2c0cb87a0851f 0x29a46b08c7b199e)) (q (w 0x25f4396897d001a 0xedc4cd808e8573 0x139c3f983010d12 0xb9e4be800d08ca) (w 0xb241988d0d0851 0x239c3fb87ef18fa 0x159432f83dd0912 0xae43d98059001a)))) (q (q (q (w 0x1a221b1c97d0ffa 0x24443f98301076e 0xf943f8846508d2 0x342b2865f06c6) (w 0xd8e2cc897d0ffa 0x16342678c7d0975 0x122434c87f706c6 0x344be80590572)) (q (w 0xae42b985c286c7 0x1ff424d836286f3 0x1fdc27784a506f2 0xb9a1b1c05912fa) (w 0x142402d838908d2 0xd8c3fc89bf0a3a 0x139c4a142e792fa 0x16602c82e7094e))) (q (q (w 0xb9e06781810d91 0x130a1b1c18110ad 0x25ac278437986aa 0xf1e2ce850c873f) (w 0x28b21f0c0d10e59 0x19c41ba43fb8302 0x57c20883a68853 0x154c24544618cb6)) (q (w 0x6cc0db84fe88df 0x124e1e9854088ef 0x51c67483110ed9 0x143e2e284f0898f) (w 0x96452083d90e19 0x72c135452d849e 0x27ac2ca426b8392 0x274c27845458b1a))))))) (q (q (w 0x154e12182ba8a9f 0x342acc4c7011d 0x96c047458b84b6 0x165e1e689f68b1f) (w 0x1db4263890b082d 0x170e1e182ac8b3b 0x17b22e2c99d0b39 0xa742dd45e58216)) (q (w 0x72e0e585e08c37 0x141430088ab1195 0x301a282c4c71006 0x7c435145e189be) (w 0x189e32d848c8c3f 0x341c0fa8a3b1199 0xc1418385eb09c2 0x314c51d0b3e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,129),(7,136905507086561),(8,657604719695413264),(16,130868802688602808906743815),(19,1445725855640322080),(25,1044962122311057576),(26,9150620989088540393569),(38,1058472916629209118),(43,129207784136843),(44,136905372663886),(71,8590327840),(73,1121528813870399654),(75,1747458235386396716),(76,8892127875780610080924),(84,86448526675461624815624211),(90,916177787583101432530488442964),(96,117660227911766),(97,112443752355270242096021554),(98,56826155070416369027793036),(105,1288047087694594065),(115,118477903405421912725274630),(119,166037463367722),(125,117659959279767),(127,12618009843415447429145),(135,133605294268622),(137,132506655138007),(144,122407096840672632358789126),(145,16617317566374386972368890591663177734),(146,4722911482202741735456),(151,1022419930287661190),(153,70374851756058),(154,8966104026352293486731),(160,18611402988577760685609519626504519686),(162,1288047087694594070),(163,14362820694),(164,960671695881713977011655163933),(165,1288047087694561294),(166,1540279456911474758),(168,136905506562217),(169,12987084341976047943712),(173,1585337444088872992),(174,1288047087694594062),(175,1288046537603203086),(176,190221619118106),(177,190221619183642),(178,747786514375157185347024453646),(179,10470162465),(182,8523413693780991590534),(187,27506087995559712257204238),(188,1008893188419747873),(190,2596433185703174020308356240236573),(191,188030850195478),(199,1080949679992872993),(201,1085482420772519966),(204,1117015863494377505),(210,123709554942097),(214,133606435250342),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,99515601338502),(229,1121528264315601077),(230,194621209362531),(233,136905372737696),(239,5821333838919515698717910599196686),(240,109415461452963107158966287),(242,1040455772629557383),(243,100066833784966),(246,891425031574052344718624047174),(249,12212194965348715659298),(255,126450683093040),(260,2891904),(265,10994736881380184383498),(267,972895730301067431),(269,72846119541999056174022794),(270,11584825526706189508647),(271,128654404575370),(279,9150675064176684843194),(280,289712427268387664956875931682),(281,130304208887976),(283,62870046280705570134638728),(285,190221619183690),(286,38687840102695747849551898),(291,2629760),(297,1058466322915647630),(299,1657391190910009385),(309,16107610289),(310,16107577488),(311,1013428677374107799),(317,1058470171139195019),(321,11289668611578937106450),(322,11289920813158069854226),(323,1080987069696376910),(324,6509953049),(325,491552),(327,11806925115755695177760),(330,950361788171845811),(331,1121528813870317737),(332,75264561540079722029277330),(341,131952066560054),(342,1585337444088807456),(344,1121529909959033000),(346,1693419988130340967),(348,1121528812863414350),(352,1585337444088873040),(356,4722884455657577693222),(361,16644513974),(362,175930450640913),(371,4722614207239980048409),(372,1121528814205984993),(382,1630427866926506043),(384,1008919576698273825),(385,247606446115881701997610811420),(389,1540279456911376406),(396,1121530462131118290),(407,102265050841121),(413,1058470171944542394),(414,1468229558850871302),(415,15033663521),(421,1288077327485624345),(423,968388282986668167),(432,792721505079378060),(433,4722636729085937795097),(438,9187568552324238205144),(440,2914833282518483197974),(442,1540278906820018198),(444,127558852821201),(445,12175256455500821782538),(446,262466865186225991416331493382),(447,12175328519691929477130),(456,136905372737712),(461,1540279456911474710),(462,896339318646771018263444283420),(463,3022976),(464,1504246261309063238),(465,1504246261309063182),(466,1504246261309030414),(467,1504245711217672206),(482,247617025176164644919093772304),(483,129206173802666),(496,927789357228875799),(499,247615514129579597171806781446),(501,12322861933837510909966),(502,136905372336273),(503,576519582283087951),(504,12470512453668838203410),(509,1288077324264357913),(516,1558295504352788506),(521,576478346570022926),(522,1771058585456223633422),(523,4722582673246025596942),(524,2029367045683685801998),(525,436897546393485344),(526,118211392749710),(532,1932092074401251350),(543,1116994968142667834),(550,1414189110893436978),(551,8892294512816187121750),(553,10551803340134145040406),(554,70372435574806),(555,576508584750628889),(556,70376865300568),(559,8892393607403165458577),(560,8701861847966236941350088009269262),(567,576524531696025650),(568,12322888965331752706065),(569,62128917250127),(570,1085495068646301872),(571,199018785882147),(572,128646820225048),(573,70730425516612727025131546),(574,10551929466762301792281),(575,569517102317950776764293971982),(576,8590426144),(579,3539072),(580,3440768),(581,3408000),(582,3506304),(583,972895730300936330),(585,1085497266461343889),(590,72845418363038630533013646),(591,194621209395299),(592,10551929453568162258970),(594,15705358563),(595,16242229475),(596,16242262243),(606,13355951674954057474093),(611,14362001441),(620,1621357445551800360),(621,891425031574052344718489354278),(630,136905506619561),(632,3473536),(642,72846045736993515526627414),(647,576520133112578090),(652,1117024659587473438),(653,1639371844329504812),(655,1085496716772851885),(658,1099010266178748593),(662,9187564043225508003889),(666,1121528809910419486),(671,4722776328030002585614),(674,1121523865061081256),(679,2973824),(681,1396146124343132175),(684,117656334811184),(693,15839207605),(695,1675403390463148084),(696,132506990731430),(704,1693423836756484184),(709,14362222678),(711,8590860320),(715,127007485730958),(718,64684246675864606764040206),(720,136904298848416),(721,4280162592939940921418),(728,14351864145614343323654),(729,936862532081139847),(730,14499438098204019736582),(731,14647012050793696149510),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,12987084350772744552465),(738,64684246675873405675946032),(739,576493191252230170),(740,3547451),(741,71635164175162867347488782),(742,14499591230488700059682),(743,3186959),(745,1058470171944542378),(746,3186967),(747,1121529913650028701),(748,1117024661265186913),(749,3514649),(750,3547417),(752,132506655137968),(753,3383583),(754,4722776328030002585622),(757,963869287847886934),(758,576478346570055702),(761,3318049),(762,14647165183078376472610),(763,14794739135668052885538),(764,3187043),(765,1053969321029140687),(766,103375185313602399407587406),(767,136905506881720),(768,576514084523606048),(769,1787984033285242946),(771,16712097976),(772,1058470170803519626),(773,136354474958935),(774,576517380843585550),(775,1558295503815794719),(776,3547439),(777,708163969013848120573620240416),(780,1085491219147604166),(781,2312442301262406305528384630046738),(782,80273610948632),(783,277330306866276245183316459554),(785,3547447),(786,136901547188405),(787,2744448),(788,73753367385608828048859222),(789,1360130521396756497),(790,1085494517682217105),(791,1612345298024710199),(792,247606446115877198397983440924),(793,80273610948675),(798,3547457),(799,3285347),(801,3318091),(802,1824012830304206914),(803,1837523629186318402),(804,1094503917570941109),(808,80273610948709),(809,132506990731409),(810,3383631),(812,3481935),(813,3514703),(815,576524531696156754),(816,3514715),(818,711649014735487006),(819,113652751997893262736949300),(820,3383639),(821,1544797900214296650),(822,3449175),(824,3514711),(826,4464621029226962952209),(827,2842911),(830,1058466323049701515),(832,1035908187906162790),(836,70375254392864),(837,8929057396574412693618),(839,1080944184179867760),(840,255045873673483131460744527882),(841,33853944681719847509622818),(844,3449191),(845,86446239585456102966550542),(852,3383659),(853,2973999),(855,569508639837213497450352214048),(856,549957784193497929607120731413282958934050),(862,1094495120404177043),(864,1080966174814453809),(865,576493741612089370),(866,544988887132012576),(867,3948044634570608992298),(869,67707778714526292569571424),(870,1589833896957722674),(872,576519580202524722),(875,128107064975502),(878,1053922586415644778),(880,66526963695648),(881,1040449725315760270),(882,98416425255046),(884,5050894460773731803735194545209366),(885,3579060201952221806617),(886,70372771102752),(887,101716705247376),(888,70371965747238),(889,38689205305893832049819679),(890,576517380843634702),(891,31133049948876931300982798),(892,122408203798455938494070850),(897,8120565792),(914,2028404386284037923462673126735878),(945,98968060395688),(960,819735405792378934),(962,837749804301860922),(963,1441222253462421533),(965,927821796849270862),(967,1747451636638908482),(971,8966135548799832473746),(972,1099011914909565142),(974,2454431560583041301546289728946210),(976,8590196753),(978,75264229273503114548084790),(980,136354475982937),(982,13577380161132188794897),(997,9150593984536695742522),(1060,1094495120471548102),(1061,1008885488952279089),(1062,12322934001327489499206),(1063,13893189774),(1064,1657395039200673872),(1065,3383655),(1066,2629919),(1068,118761685926097),(1069,9150621011627119288416),(1070,1117019166458298457),(1071,1612416766616289350),(1072,1117024664016519257),(1073,10551947470165694996502),(1074,4722803382066446860314),(1075,576493741612023834),(1076,238052857741344),(1077,70370824732689),(1078,3449209),(1079,3088705),(1080,4722911482203211169824),(1081,8264979067335235330075),(1082,1094503917638443206),(1083,3383599),(1084,53330273763357),(1085,13872496542763753201752),(1086,1085491219214500000),(1087,576514084456103961),(1088,3088695),(1089,8121098272),(1090,7583793184),(1091,576527280341049432),(1092,8855148803293056737310),(1093,3481959),(1094,963883576465236046),(1095,86446239720610821031845910),(1096,128107601912018),(1097,972895730972352647),(1098,119310904770702),(1099,10551974489564368805902),(1100,3547423),(1101,1360143716006101034),(1102,1558295504352665631),(1103,8486484144393913065499),(1104,62128917176352),(1105,3948013091777675517969),(1106,1080949679992578107),(1107,981834202628743191),(1108,114363101405199),(1109,132502963167313),(1110,10551947470165694996494),(1111,73148683042801838890008711),(1112,8634116677871190278351),(1113,1094498968963571890),(1114,1360145915297792014),(1116,123155906691105),(1118,1094477525801844870),(1119,1013423728900579470),(1120,14430118038),(1123,2629947),(1124,113254932422687),(1125,70376865202264),(1126,132506923630800),(1127,510087517066062512720043040790),(1128,136905506832562),(1129,1582191367446992315706533235212294),(1131,136905574195416),(1132,131952066560058),(1133,3514721),(1134,2892097),(1135,132506252411040),(1138,708167596529302829294913052694),(1139,3449143),(1140,1116993321492750433),(1141,4722875442959758254112),(1142,1639371844329496620),(1145,1008886590141939808),(1146,1085494518957400233),(1147,123709555335328),(1148,1040449725382910154),(1149,4722911480553474293792),(1151,120410952876179),(1152,3481903),(1153,62124957368334),(1154,67705712620638843091812430),(1156,13651113095330943262770),(1157,117659959279639),(1158,3383607),(1159,238047488983054),(1160,136905372827856),(1161,120410415939723),(1162,4722776342873476685846),(1163,1292581477406097430),(1164,1053962173532463302),(1165,1657395039200706640),(1166,1288072926284996630),(1167,4442347877523953975019148354519062),(1168,9150593984536427307062),(1169,3514655),(1170,1094498968963571893),(1171,194067023839246),(1172,119310971953294),(1173,487304290122605574901487157182466651111458),(1174,136905506963634),(1175,132506721845393),(1176,4722636725238116909070),(1177,1508776250423509024),(1178,3416411),(1179,1053962173464821898),(1183,1896072624640409638),(1185,136905507012824),(1186,2744607),(1187,136355549806721),(1189,7674777888648294695046),(1190,31133086873890274568036377),(1191,1035930179346415677),(1192,1089973374874959933),(1193,13208413754460270542886),(1194,16712081633),(1195,411077715929231053555777610326019267510278),(1196,134156593750204),(1197,8634085096041432768608),(1198,73450582456316567458594962),(1200,132505111175335),(1201,16175169712),(1202,8486340030308973068315),(1203,1932092624492609558),(1204,16175014064),(1205,3481969),(1206,1040445877024571527),(1207,1121529913650462902),(1208,3449203),(1209,1085462078800461854),(1210,8634058125027579117706),(1211,1035947773277192231),(1212,8671010166567827783815),(1213,571996609764141094019411664918),(1214,136905372664015),(1215,113812742193233),(1217,529900603209179365515033051150),(1218,127008760782983),(1219,127008090284182),(1220,123155906789409),(1221,2028404384168011861222355525255174),(1222,264949393987766173110248816646),(1223,132506654736529),(1224,3416435),(1225,1360145915297710094),(1226,1094501717742649559),(1227,71032730763035317487394954),(1228,38690090808156164995727385),(1230,963857191340261391),(1231,10551893412126692392977),(1232,1117021362931564587),(1233,1878064273109434418),(1234,117659959222411),(1235,170431214968854),(1236,972895727079022663),(1239,1058466322848465038),(1240,129207784038539),(1241,1040455772025569414),(1242,113260302041103),(1244,13577348635934461796369),(1245,238051180077078),(1246,13872528070709923864664),(1247,132506923581610),(1248,100953275899579284265820174),(1249,123159999938588),(1250,1035951071812124711),(1251,128658095923399),(1252,1396179110363324454),(1253,119853277724705),(1254,3383424),(1255,13651108582383788974135),(1256,1040445877024710791),(1257,3481963),(1258,1040449725315334286),(1259,11585073225236054728730),(1260,13208332681419566997559),(1261,3416427),(1263,123314123386405014953541657),(1264,576504185160458262),(1265,132505044304014),(1266,72846488553444473883279498),(1267,132506990731472),(1268,127008157253798),(1270,132505043845255),(1271,1058466323049865370),(1272,16107307057),(1273,8929269090493762781233),(1276,14430126230),(1277,29922832695026112912244742),(1278,123709488226454),(1279,1094495120404332698),(1280,114363102093451),(1281,118211594215559),(1282,118211460325578),(1283,968389382498336903),(1284,986401573326790715),(1285,32040297801453765893636102),(1286,13872528070710125060121),(1287,936862535235281035),(1290,1042418960044743255793500348454),(1291,247613398103490327562007412770),(1292,7600896314770914394139),(1293,8855274911783164182555),(1294,1044962121573064870),(1295,963886330949066886),(1296,1855553421731037216),(1297,1094495120471548054),(1298,1058466322915647686),(1299,972895730905047175),(1300,136905573990569),(1301,819734300642762767),(1302,10551929440923711389721),(1304,1504246261309030431),(1305,12987084341975443939360),(1307,10551803340134145040398),(1308,247615514018881117781284241414),(1309,15503859878),(1310,1099011915513651410),(1311,7505387856700126030729720984199195),(1312,1121528813870252208),(1313,8264843959344266731547),(1314,113650834045464184061886496),(1316,1012654900665982928595003195398),(1317,117658348609675),(1318,9150666047630171045977),(1319,1040449725517127830),(1320,7674777888648898789520),(1321,16241279009),(1322,936862535235395729),(1323,10589007612393806233632),(1324,8523382168583599734931),(1325,1121528813870252205),(1326,71947061667895796344796043814839140366),(1327,66526963753040),(1328,2351232),(1329,1950076232918024206),(1330,114363102478471),(1331,544997684231733280),(1332,1121528812863414441),(1333,10604478497),(1334,576519580135342106),(1335,13208413754460270772294),(1336,1089990415426142305),(1338,10551947481162623221791),(1339,1121529913046130869),(1340,8523368657784717525126),(1341,1121530463808970968),(1342,11585037213481465954335),(1343,1121529911972389045),(1344,136905372827855),(1345,1292580925502439455),(1346,4722803375469175758865),(1347,1396163716932059167),(1349,129207314882767),(1350,1040450275608510671),(1351,1121528814205984976),(1352,1860035030454779926),(1353,128654404575375),(1354,1878051077896093722),(1355,8892393607397393498144),(1356,12507189738243388162054),(1357,127000640020519),(1358,1040455773166420102),(1361,856689267492555756559959015430),(1364,1008919576832491553),(1365,576523980329639962),(1366,1035927979517337616),(1367,132506923573417),(1368,12618090910408166268998),(1369,91819019985034),(1370,1089984369185931279),(1372,12765664862997775466522),(1373,1085496717980942542),(1374,1053965468711075873),(1375,70372703862813),(1376,252563344687434976083396608006),(1377,1292583126337929242),(1378,7969961829223347151006),(1380,118211594018951),(1383,901329760518984575619112189995),(1384,1666456664415027250),(1385,1085497268340801722),(1386,175928370495513),(1387,1089990971088363718),(1388,132506655146182),(1389,132506655146199),(1390,1089998118048170199),(1391,136904701657303),(1393,16175169735),(1396,127558852731046),(1397,133605830860978),(1398,133605830877365),(1400,127558852591715),(1401,222108463186019),(1402,1058460275534192779),(1405,1085494518219423927),(1406,136905036882101),(1407,15503999142),(1408,111611974221965),(1409,8966180598543021719758),(1410,1040450275608019079),(1411,132506923491538),(1412,16175161561),(1415,133605830910133),(1416,8892168412026620747834),(1417,123709488234656),(1420,132506923573408),(1421,8929309628392866971854),(1422,1040450275608092807),(1423,972895730300870791),(1424,136904701567126),(1426,136904701657295),(1427,127558852821209),(1428,1121528813870399704),(1429,136904768413877),(1432,1121529912375042229),(1436,97318256050320),(1437,132506923630817),(1438,1121516168547033234),(1439,170427993702441),(1440,1094498968963309715),(1441,927841589400092687),(1442,1121529911972421813),(1444,134156593365165),(1445,14942159955973921456143),(1446,819742003734659211),(1447,1044962122311327951),(1448,119310971953354),(1449,5866744734858665967640),(1451,10552181672741024563231),(1453,1089990971088363727),(1455,62871485144764315260272779),(1456,13208413748962376736809),(1457,10551929453568162258958),(1459,127006881923177),(1462,1094493471136735379),(1463,132505581248714),(1465,16712106168),(1467,136905574113496),(1468,13355924648406880313355),(1469,8892339564757392293904),(1470,127008761389254),(1471,1414162721406165018),(1472,100067437764751),(1473,492747478663925329136632426847865212829730),(1474,1121530463137489065),(1476,8855419025868774957083),(1477,114363101986951),(1478,12618090910408166268950),(1479,5903674262249538740366),(1480,1121529362753708239),(1481,1094493471136931987),(1482,1094495120471548111),(1483,132505782657231),(1486,136903694680245),(1487,136905574121681),(1488,136904298856608),(1490,133606502006965),(1492,238047958712342),(1493,1040450825364299918),(1495,116009685147786),(1497,1116992769656299574),(1498,1116992769119412278),(1499,86447051359343367693131808),(1500,819708462119526429),(1501,1094503917571096746),(1502,968387732626915470),(1503,968387729405624455),(1504,123615100291544634567647238),(1505,1747451634491203618),(1506,1639371844329545772),(1507,1441222253462593568),(1508,1819509228529131554),(1510,117659958239255),(1511,28723388447),(1512,7674741838959682371724),(1514,601707171482019217629267410998),(1515,1121529913046163637),(1519,12322934001327489499150),(1520,1040455773166624934),(1521,123157785034785),(1522,1080950782457413665),(1523,15638126742),(1524,132506923434160),(1525,837768498281513018),(1526,16242073755),(1527,118211460325518),(1528,1085466478256726161),(1529,1117025764334076084),(1530,1121528812259319953),(1531,132505044336838),(1532,1094503917571063974),(1533,1094503917638443174),(1534,1117025764266959021),(1535,129207784399021),(1538,1117012560865607769),(1541,132506923630768),(1542,12322906976431257542726),(1543,133605092409491),(1545,136905507045564),(1546,8486321992267675230262),(1547,247615514129579598823825883142),(1548,7969961829223346978962),(1550,711635268088307742),(1551,247607957051781775102520213519),(1552,1585329197751590944),(1553,13577348635934797389872),(1555,136905372598448),(1556,819734299099193360),(1557,1630362445917470779),(1558,1121528812326559913),(1559,10603995169),(1561,133606435250393),(1562,1062978719843827884),(1564,21475762208),(1565,13208386729564038815782),(1566,129207314800782),(1567,13208337187767973437495),(1568,8301971678659486032014),(1569,1080925486911315991),(1570,9150639029324163661929),(1571,129206508961931),(1572,8634098664021563957402),(1573,13355924648408021327914),(1574,819742004003135622),(1575,13651113095330339184727),(1576,711635267551420446),(1577,1117025764669620397),(1578,963879732268687506),(1579,124806650757288),(1580,98967590600871),(1581,13872528070710125273191),(1582,1099011914909573335),(1583,1094495120471548039),(1584,1012654900665982928595003260938),(1585,2292159902540046377448017102250018),(1587,1080950781651591198),(1588,1396179110363324438),(1590,4722776353871411855374),(1592,968361341193633816),(1593,963221926005094775715224895503),(1594,98967590600728),(1595,1053941280395296874),(1596,98967590625448),(1598,1035941176207327271),(1599,981870484633411611),(1602,9187564043226314096808),(1603,136905507012792),(1604,8265123242997524987979),(1606,117651435413527),(1607,1053944579600334891),(1609,1089994263247077408),(1610,1035914779405115415),(1613,711654509138894875),(1614,1080925489729904671),(1615,963872585442344983),(1616,1035883993079472151),(1617,1035858153482477591),(1619,1035926881885814886),(1621,1117019163639873575),(1622,1085495067438088337),(1623,133605361377430),(1624,133606300934359),(1625,133605361377489),(1626,1396163716931960863),(1627,117570471193471488694116358),(1628,166038135463974),(1629,1441222257086529568),(1630,175930451304508),(1631,1441222253529522201),(1632,11437247068317056942099),(1633,16616688732437931716369072554770653190),(1636,1008919572671356943),(1638,175929980878865),(1639,136905372311697),(1643,126454441230369),(1644,1080990366620844071),(1645,12322888959833724805134),(1646,508966138030972960),(1648,1116971878398484496),(1650,8892371093803142529206),(1653,963874236656844886),(1654,114363102445583),(1655,1040445877024596103),(1656,1914089222441812010),(1657,8560329705972183736487),(1658,1089998118585032911),(1659,1058466322915647623),(1660,1085487920612253835),(1661,117570471175457090184601610),(1662,1121530463808970936),(1664,8966135553199758000274),(1667,1085496718316142761),(1668,16174678189),(1669,117270269065098162682298434),(1670,170434436194342),(1671,6510051359),(1672,503637843795665278203456558679590902759458),(1673,16175161520),(1674,1121529913650503862),(1677,72544183090852946040463403),(1678,1080990366620327975),(1679,11142108172536653242382),(1680,1121528813870317752),(1683,6863008500583537827867),(1684,1085494517749383337),(1685,1396149423280922662),(1688,106394327382951211756339232),(1689,1693419987324903511),(1690,13208332681419566997542),(1691,103915124400186),(1694,111829881506892948957519927),(1695,9003105606937009922230),(1696,12765628834200420605963),(1697,98967926169768),(1698,856725236208822013031818412063),(1699,13208386729564038815799),(1700,931005871798895159291025457210),(1701,927843788423381007),(1702,1116958684124274711),(1703,1080992565912535083),(1704,1080977169930895409),(1705,11584825526706189361181),(1706,131948912320545),(1709,8855473044873370263623),(1710,1117005963795832910),(1711,1116994968679555130),(1713,981871590654828571),(1716,8670987648569691291786),(1718,1085496717980680364),(1719,284753715345052498618726211606),(1720,129207784562827),(1723,1022435325195247754),(1724,1040450275608486038),(1726,927803652155514904),(1727,8043618171433854951451),(1728,1080950779504500769),(1729,11326598117526849339407),(1731,1080981565830078553),(1732,1117015865372917792),(1734,12765583798204147130397),(1735,1117010367815032890),(1736,15033565217),(1737,1080925489058799639),(1738,554660008236435886282902691976),(1739,166033839439910),(1741,119857237147681),(1742,936862535571259531),(1748,5829828728713110102049),(1749,136354139668508),(1750,11437945196086341066802),(1751,64984485607668383379357727),(1752,92487031332919954129707026),(1753,203417369329699),(1754,9150675064176684875962),(1755,1089990971020722322),(1756,1085496712611577990),(1757,15033679905),(1758,16174784688),(1759,1085485721656361110),(1760,1121523865061081225),(1761,1396179110094872614),(1762,927808049665204302),(1764,1121528813870399705),(1765,106394622792125096169054240),(1766,128649974784033),(1767,70375254458400),(1768,1085491219751231645),(1770,128657893703713),(1772,1008926173902356513),(1773,15032655903),(1774,79167052046352),(1775,9663946783),(1776,131956428636193),(1778,73450582442805770187129014),(1781,8855419053355559501905),(1782,708169410360627974136431861792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x341c127844f0b89 0x113e2c5880b0392 0x194c4018a850e19 0x129c5fe805905d2) (w 0xba600684a90a3a 0x17161ec82691a25 0xdac2548b0905d2 0x93c267887085d3)) (q (w 0x150429d880f0c83 0x159422782e9151e 0xc443b6800d0c52 0x30425384c70a1a) (w 0x162c40584a90a3a 0x1504320853a85d3 0x15e440785c5089f 0x159400684c70bd6))) (q (q (w 0x162c405851d0b3e 0x7d457184ca8b8b 0xbac2e284e11a0e 0x8542c5880b0a3a) (w 0x129c25482e90182 0x150c127855883eb 0xf543448802842b 0xedc2c5880b098e)) (q (w 0x162c10a880a85d3 0x33ac2cf421585d2 0x1566263844f0aca 0x14dc40785e10a09) (w 0x138417480c10ab2 0x202c10a84dd101e 0x1a6424445058b16 0x14de40688091a8e)))) (q (q (q (w 0x18445f48cb9137d 0x8542678537090e 0x141440387b503b2 0x162c40581f505d2) (w 0xdcc28741f5801a 0x200c0138ccc842b 0xedc1ec83d50e1a 0x24ba013c4c7089e)) (q (w 0x3334190870d049e 0x9c40742e9898e 0x148c5a48c130aca 0x7d42c5880b060e) (w 0xba2013c0c1001a 0x17ac40784eb048e 0x162c40585770ae6 0x91e013800d03ea))) (q (q (w 0x2f622e80bd07f9 0x56c67d836f1a15 0x1aa446d891d09f6 0xba431a863b0bc6) (w 0x131c3ef878d100a 0x202c296859c86df 0x304188800d0b16 0x11741b7880e88bb)) (q (w 0x11943f7880300f2 0xec02d83fd109e 0x80c549821f0016 0x129426f80bd05e2) (w 0x1ed42af85610932 0x9c188876d001a 0x1474404851303ea 0x202c06082470b3e))))) (q (q (q (q (w 0x24346d6405b8b16 0x343da82e90c6a 0x9c42c5880b0622 0x202c27580c100b6) (w 0x16c14685eb0b16 0x87e01381f50182 0x321c4a181fb12d1 0x17ac10f880f09d2)) (q (w 0x162c405805b051a 0x9e01380c103ea 0x9c02dc2f30515 0x52c3b24027898e) (w 0x28ec1fc8ab28183 0xf3404541f588c6 0x7d44d981bf026e 0x28ea0fac3ad076a))) (q (q (w 0xeb41da81f50056 0x22e44f8893083eb 0x13c20fdc2f105e6 0x346c360421f9202) (w 0x7ec10f824b049a 0x79c0fb8593128e 0xf2c1af8a3b039e 0x2eec2318c490aae)) (q (w 0x1444d9835d0792 0x14029808700fe 0xed403283ad03ea 0x7ee218864683eb) (w 0x1f142d289bd0f79 0x18d436f8a44848f 0xdbe00686ec85d3 0x6460c8845d85f2)))) (q (q (q (w 0x13a619989670919 0x5411382a11315 0xc84054810103de 0x53200ac14b0206) (w 0x76c25f40a987ce 0x126c41b4101893e 0x25401180388207 0xda426583b303ee)) (q (w 0x138c1a184970b2a 0x5ec3c340238892 0x5600a831c8073 0x25607680f50d1d) (w 0x2ac20f7c00d0915 0x153c27f42a18cd6 0xf9e006808e86d3 0x1d043a8860f0e91))) (q (q (w 0x206408f87d689d7 0x141613e85c689f7 0x1f9a287cb0900b1 0x14b6192832909ee) (w 0x23a29bc00d0de1 0x220c421454f849e 0xedc156455994a6 0x1b6433384cf0a86)) (q (w 0x1a0c18e82f50bee 0x9544e6863d10da 0x121c244824f04a2 0x294c3d388310e06) (w 0x156400683110fb2 0x162e55f875c8aef 0xc443ec8a531ba2 0x15dc4138559001a)))))) (q (q (q (q (q (w 0xedc36288268aef 0x133c38d854313e6 0x1c0c465824f04b2 0x10bc2ac800d14a6) (w 0x68c2c545598aee 0xc443ec8a531742 0xf542ac8847001a 0x209c0068a708aef)) (q (w 0x1c9415b458b8aee 0x94412a807100ee 0x121c378860d0c46 0x20c43f5883f041a) (w 0x344a2c9c1d90fb2 0x8b64df8d6d045a 0xc4425388390b26 0x16400683130f86))) (q (q (w 0x164e2ac88470b16 0x18d41b5865507d5 0xc84286871b156a 0x12a4127868b07b2) (w 0xdb429e853b055e 0x13746908b2914f6 0x162c02c83950b26 0x345298577104e)) (q (w 0x23a157c559108e 0x210c12d800d14a6 0x1bcc40642af855e 0xabc3bd8a531b5e) (w 0x11ac23488271036 0x1bb400687d912a2 0xdb612d800d14a6 0xbd41428d831159)))) (q (q (q (w 0x219c2e3889901b2 0x341068487122a 0x147457143eb823e 0xecc40683eb107e) (w 0xf4c3d387eb17de 0xdb442183150566 0x294c157877b0fb2 0x14f653088ac87d7)) (q (w 0x1dec52983eb00ca 0xfae00687d9055e 0x289425384c11199 0x130667c83d31ad2) (w 0x7465b8bc71785 0x22d4209824d02ba 0x18444e68635041a 0x156600684871132))) (q (q (w 0xdac27e851315c5 0x156403283b10766 0x20fc106848b13b6 0xf4c1f5881b0982) (w 0x294c3d388310fd6 0x343ec82af0ef6 0x15621f5c36d1086 0xbd42dc44c180ce)) (q (w 0x11540ac8cfb05ca 0x3424385c90e4a 0x1fac260883e8aef 0x1dec52987a71062) (w 0xfac38d87d9055e 0x1306530815c87d7 0xf2c54089e71b69 0xdb442183eb0a3a))))) (q (q (q (q (w 0x162e1278d1287d7 0x34529848710d2 0x15622cec8430b27 0x1ff42ce883f00f2) (w 0x20c43f5836d07d6 0xabc3bd8a530f4e 0xd0c5fb436d8fb2 0x9ee1c0827a87d7)) (q (w 0x156644c80c70289 0x105a2cec0cf1229 0xd5c2ca45c5819e 0x18a603c83a68bd7) (w 0x9b2320c0670829 0x208211cc2391222 0x10dc37d465792b6 0x19be48488168cd7))) (q (q (w 0x209233fc00d0919 0x259c33f468b9b0e 0x1a7e0cd8d7c8d2f 0x1a8e48e89450c51) (w 0x77e08f81df02b9 0x15d6166857519f9 0xc2a352c9691a41 0x10543b846a981aa)) (q (w 0x267220ac8251096 0x2e5a356c06719c2 0x1daa364c8f708ca 0x6ac05246cf9192) (w 0x1b5621a815a8da7 0x1ce2041c08313d9 0xfcc07c46e78302 0x283c4a5470d87f2)))) (q (q (q (w 0x1d3e23489888e8b 0x8a3c6c5730ab9 0x16b465d40238792 0x170e2d585c28b5b) (w 0x17123c9c5a711d1 0x55447245c58302 0x4962d381248f6b 0x1ab230fc4ad0c3d)) (q (w 0x143a246ad82aa 0x1f660c1887e8e8b 0x23ea22fc3d308bd 0x6cc0a048038b5e) (w 0x201e2d48a148283 0xc7a227c5a9089d 0x15f43c9431f801a 0x16962d288868b53))) (q (q (w 0x23aa166c2cd0c49 0x169c0be45ab8b56 0x764268899882fb 0xc1c1828c568c4b) (w 0xcf625b833c8f27 0xd3a407c84f021d 0x2eac247434f879a 0x2f844c2834d000a)) (q (w 0x1ac38c481b82da 0x58c33b815c9097 0x1cc406787b68cef 0x1fc408f87c890af) (w 0x16743e748718ed6 0x1dc440887b90e66 0x1a6c6bf815c90ff 0xfdc14985628d37))))))) (q (q (q (q (q (q (w 0x61c1de8688910f 0x1dd462d877c916f 0x1de433a86fe9177 0x1dc43ba877d0e42) (w 0x8261048dca8ceb 0x1dc2461ca5702b9 0x357453348c59992 0x23563fb87fb0ffe)) (q (w 0x23863bc80790ff5 0x238e1fc82930ac1 0x118a472c3330299 0x8cc28843ff87fe) (w 0xcc415042338a12 0xa861d883b306d6 0x1dd2474cd5b0ff5 0xe6a475c7bd01c2))) (q (q (w 0xe1c09a48ef87ba 0x23c61dd87d6826b 0x2dba47dc1831299 0x23f61a083cb1b3a) (w 0x1db4485843909d1 0x24261eb8ba0920f 0x2c4a483c9070e41 0x367447c491187ae)) (q (w 0x1bda497c34d0792 0x1d2237bc06b04ba 0x31fc3e6810b1936 0x24e62b98a289263) (w 0x118249dc2f90e99 0x10e417444619246 0x25061068866927b 0x251638e84d10e29)))) (q (q (q (w 0xac24a4cd270f6d 0x614434494b9272 0x253600689f10e32 0x1cc24a8c34b0e75) (w 0x34400881d141a 0x19fc2308a949003 0x118603c837303de 0x1df23d6c3bf0f59)) (q (w 0x15453c495b98a2 0x23e644988f90766 0x219a4afc18d0e7d 0x1c724b3c11505f2) (w 0x18324c0c829033a 0x33024c4c20b00e2 0xe4c27b498b81b6 0xf2c613438d871a))) (q (q (w 0x266e5308a368727 0xd1c619848f15fd 0x2b5439f499d8946 0x26b6458810e9357) (w 0xfcc5018afb03cd 0x137c2658961135a 0x79e1ae8b09068e 0x1cca2c8cd3f0b21)) (q (w 0x1f4a0cac71f032a 0x1efa4d6c7d50936 0x83444d49b7982a 0x27760068486937b) (w 0x189a4f5c65b074d 0x18141094627801a 0x27d61f98ac893e7 0x19fa4cdc00d1335))))) (q (q (q (q (w 0xaea0afc15f1246 0x121c31188cb081e 0x28362688d4693ef 0x1442507c18d0e6d) (w 0x10222e5c5090b96 0x284e1f28a11823e 0xdea1cfc39f0a65 0x12bc1c7822b03e6)) (q (w 0x8ae12c886883e7 0x204c4188c4f1009 0x1de2257c4b10956 0x23a299c71900ce) (w 0x6043be480593e2 0x32dc1fd4a158e7e 0x2f1c1898bc30ef2 0x1fa441787a30fae))) (q (q (w 0x248c31e825b0e76 0x3433f8487011e 0xfec39d4a2f8026 0x330c5164a3589f6) (w 0x1de412a8251178e 0x1cec3f4882f0f46 0x121c31e88850dda 0xc3c5178146948b)) (q (w 0x291e338839a945f 0x242252bc3131b75 0x24c44478a61834e 0x3433f85ed1246) (w 0x29ce224897c94e3 0x29941b5846b09d5 0x29cc52283c905f2 0x4c33f89230cc2)))) (q (q (q (w 0x1d9a275c147001a 0x13ae2758c9f14e2 0x13ac522c1750b41 0x29962228a2689d7) (w 0x1194532831309d5 0x13b414c44eb861e 0xa413486ef0596 0x27b4041823914a2)) (q (w 0x1c1c9834509ce 0xa42d94083861e 0x20e18980828473 0x1c4214cc447144d) (w 0xf2c04142cb8f42 0x20c14c8a2e8107 0x2462041c4eb14ae 0x3d450342998796))) (q (q (w 0x4ac03e81728727 0x26cc210879689cf 0x316462b809289d7 0x27b667984c48b67) (w 0xd3447c8c331161 0xd3608783cb021e 0x195634186550741 0x1d6247cc1a109cd)) (q (w 0x26644144a079b1a 0x24424ccc7b90e66 0x2f1c6614a2f834e 0x97449385c294a3) (w 0x104c4e981e08b87 0x346e741e189e2 0x66c2418c92924f 0x33c48e4a658e7a)))))) (q (q (q (q (q (w 0x1f0c187836c94e3 0x17040ec8d2a86db 0x95452086471072 0xedc1dc824f04a2) (w 0x1204423843d11ce 0x373c24486890512 0x20c43f587a714ca 0x1cf40cd858f1086)) (q (w 0x10bc02c443d801a 0x120c6498dcf108e 0x340cd858f1086 0x10f61b6873d087a) (w 0x236c51989df1b9d 0x95404747c3891a 0x1e8600687a09073 0x163c4214847832e))) (q (q (w 0x29e600689cc94cb 0x164c5324a7b8c6a 0x12022c9ca53001a 0x41c2d88bc305fe) (w 0x3344068a2f0eba 0xd2c434815d0192 0x1c6c44c807913c2 0x20c4157877b0456)) (q (w 0x3424387a70fd6 0x1cf421e882714a6 0x104c12081e0820f 0x1d74067836c8ebb) (w 0x210c12784930a26 0x1ff41e8858f011e 0x1dec115871b020e 0x164c41f8487055e)))) (q (q (q (w 0x1cf421e882714a6 0x2bc204408f801a 0x123433081190bda 0xdac49983a2820f) (w 0x178c51042af88c6 0xabe157810502ba 0xe921b6c4390d51 0x10f62d583bb081e)) (q (w 0x164e52d84dd06f1 0x285a354ca4913bd 0x160c113843b0546 0x1224436831d1196) (w 0x115238dc9cd0c6a 0x342f6848105ba 0x1a5e21c86968903 0x180c13c83e30aa9))) (q (q (w 0x1a4c35a86b70b62 0x8a40f885290a36 0x93437880410036 0x222c24386111876) (w 0xe3c245899109e2 0x1bea13cc49b06d2 0x23f430e43e384b2 0x125408788931726)) (q (w 0x122e22188df08ca 0x5a4390800d0bc9 0x1cc446f80c702ea 0x110c232846b0e3e) (w 0xa7c2b3879c82d3 0x155439f838d044a 0x163460684b909ee 0x196444589d312e2))))) (q (q (q (q (w 0x1b1c33d86790aca 0x109c1ee823b0b46 0x1ce424d837302d2 0xcc41ac872d1636) (w 0x1cac3918ad716b6 0x1cc41ea8737011e 0x5a6245844308ca 0x11940b4844315b9)) (q (w 0x64437d41698916 0x96c23581a50e3e 0x1ca40b4873b0886 0x138c4a141918622) (w 0x24bc4ca810e844b 0x1256235871e8917 0x5a60b488850e75 0x5a60b482f90929))) (q (q (w 0x5a424ac46b14d5 0x2a8a0b4c7290322 0x12342f680170cc2 0x23c5ad872d0a7e) (w 0x125400687350e46 0x1194398810b0886 0x11ac38f81910e42 0xc3c44980f68a53)) (q (w 0x43c1e48b9313fa 0x64422184650a52 0x32cc087416982d2 0x1a44e0899e8323) (w 0x14a649a81ee80d3 0x23a17ec51305f9 0x305c1d0453f97f2 0x13a41ba858d890a)))) (q (q (q (w 0x1234338865b0666 0x1cec34f88508b47 0x133c699873f09ba 0x1b7c39b85e58996) (w 0x180e4e685a30d7e 0x58a2f2c5af0bc9 0xc5c3784163881a 0xcd41d2467b90ce)) (q (w 0x10c411d8a3900ee 0x2ac0b14335890a 0xccc472833506ea 0x336c03b85a282c7) (w 0x19840b18485081a 0x58e246865b0ce2 0xe9c1b98101182d 0xee43c785f918e6))) (q (q (w 0x198446d888b0582 0xf7c1f2867f09e2 0x1c8c33f865b0666 0x1ccc2d787350e56) (w 0x1c9c06389a68203 0x188c1ee831313f2 0x1ccc2d78c2f090e 0x2d7a080c1010e5e)) (q (w 0x108c42c8c7102e2 0x10bc0b1872f084e 0x16bc39a87230202 0x36443998c2f032a) (w 0x1c92080c3dd02ea 0x219c2e381d105ee 0x1dc02e82030cf6 0xe841d2836b08a2)))))))) (q (q (q (q (q (q (q (w 0xedc01d867f0cb6 0x1cd4395833117a2 0x1c9c1888be30b5e 0x1f409581750626) (w 0x364402f8733185e 0xd9404e403b832a 0xec211835d02c7 0x6541ee807d00be)) (q (w 0x1ccc61781751b22 0xc5c22886c28077 0x121c32d8a5d074e 0x18221d2c27d0cfe) (w 0xdac1b987390946 0xf7e33f865b074e 0x5cc03283a5011e 0xd4c30e80a70252))) (q (q (w 0xec638842d0662 0xc441898be30e4e 0x16bc39a872b0e46 0x5d43998c2f032a) (w 0xee080873707ba 0xb021d2c9a511f1 0x1dc038858d0246 0x23c39a872307be)) (q (w 0x196c4e6868307ca 0xaea091c5af091a 0xcc420885e5039e 0x1cdc1ca83110246) (w 0x1afc24386230202 0x1cbc39389cd0dbe 0x65401d83a50b5e 0xee6c88733185e)))) (q (q (q (w 0x53411d83970581 0x196c3388661066a 0x16bc4e6848d0d06 0x344c1f787388203) (w 0x2974127825b0e76 0x1cd43958723090e 0x2d4c0b980650b5e 0x1c8c30e80a70202)) (q (w 0x40661781750e6a 0xc401786030e5d 0x2040b980c718e2 0x1cd439181010026) (w 0xe5418987270b5e 0x1152009cc2f02ea 0x31c087808f04fa 0x16bc00988f9074a))) (q (q (w 0x112c61783130e4e 0x16bc0994013872a 0xc445f18013020a 0x30bc0ca83130076) (w 0x2952009cd910e66 0x234a01dc3cd0682 0x96c6cb86f50416 0xce452a83d30e76)) (q (w 0x7644c584bf0662 0x1c8c24c85970e6e 0x184439680850e56 0x13c444584870c46) (w 0x48e4b7808e8203 0xedc242873f0542 0x142c289891b1846 0x365c4de82030e72))))) (q (q (q (q (w 0x30bc04285af04b6 0xec2150c72703b2 0x112c1e9849d0436 0x31c242830a8437) (w 0x4a428981731236 0xe2c30e8061186a 0xec4677833117a2 0x30bc04285af14aa)) (q (w 0x142423c406182ea 0x130c0e783a91b2e 0x246c2678513098a 0x1cdc03083b7073e) (w 0x86c39d825b0542 0xec39783a50202 0x6740c4831117c6 0x121c30880850e4e))) (q (q (w 0x123433889cd0d7e 0x65418980130e5a 0x16bc0ba8d91185e 0x1cc2009c44b0e66) (w 0x1860ca801308d2 0x40613e821d1391 0x1dd20cac8b3011d 0x1de43be85190c4a)) (q (w 0x266210dc7210eca 0x2714410882509a2 0x1f0210ec9471052 0x54a150c73b01aa) (w 0x11942fd42c18b4e 0x3840338414866b 0xe5e3dc89c50e22 0x242c1d2c0cf02d1)))) (q (q (q (w 0x1941d989b48753 0xfbe2b1808e87bf 0x1502218c3e50475 0x1c94171447987aa) (w 0x12642a683ee890b 0x1b04357448787ba 0x1276581808e891b 0x3232284c8d1011d)) (q (w 0xefc37b43a5874a 0x1536607808e8a33 0x1f5c4528be50dd9 0x1e42604563801a) (w 0x35403044c1801a 0x168e0ce80108b1b 0xe7a2d3c00d1979 0x377437f439f801a))) (q (q (w 0x65c0c287208b5f 0x311441e45af8b5e 0x2ab40358c7c8bcb 0x189642587fa8c07) (w 0x23a34fcc1d0ef9 0xa3404743f387e6 0x157e2af808e851b 0x23a2aec55d011d)) (q (w 0x128c04745618ac2 0x1abe45e808e8947 0x23a254c5470951 0x155c047455b8ab6) (w 0xc8600683208aaf 0x100218dc00d0635 0x340a944018a8e 0x56e006815a82a7)))))) (q (q (q (q (q (w 0x16122b9c573011d 0x342c34585801a 0x160e00685828b0f 0x23a201c5470805) (w 0xfdc04743f987f2 0x14c6006853087ef 0xab2297c00d0a5d 0xa4c04742ad801a)) (q (w 0xa46148808e8527 0x104a18ec00d0639 0x3420b4413801a 0x1ade4ff808e882f) (w 0x1152253c547094d 0x3422b4455801a 0x1b0653f808e88af 0x23a363c54715ad))) (q (q (w 0x3422c46ed90ea 0x1226006848888b3 0x171a278c00d09e1 0x342f645c7801a) (w 0x1bc62a38adc8bdb 0x23a37bc849011d 0x2db4047472f8f32 0x1d76598808e8e7b)) (q (w 0x2e423bdcb95011d 0x345e347998a8e 0x1e9e4ae808e8f3b 0x18023f5c925011d) (w 0x2f5c0474601801a 0x20365ea808e8ffb 0x2fb22bdc5470af5 0x3416448278a8e)))) (q (q (q (w 0x197e006865e8593 0x23a418c92d011d 0x3174047483f98be 0x1a2600686889087) (w 0x23a424c54718a5 0x2bac047484b9826 0x21d62a38bf290a3 0x23a459cb45011d)) (q (w 0x3436147978f2e 0x22f60068cbe8d87 0x23a468ccb1011d 0x32bc04748d39966) (w 0x246e587808e91cb 0x1b42492c00d18d9 0x17fc04746d1801a 0x1926324808e8bff))) (q (q (w 0x23a496caed011d 0x3404047492f94ee 0x251e68a808e9267 0x1bca333c00d0ccd) (w 0x342c046f3801a 0xb5600682d48b03 0x278237ac00d0de9 0x34432495d801a)) (q (w 0x219e006886690cb 0x1f62435c00d10d5 0x346a447d9801a 0x26662a38cf492df) (w 0x23a4cfca3d011d 0x3446544ed89da 0x233e00688ce9197 0x23a2ecc00d0bb1))))) (q (q (q (q (w 0x151c11749a79682 0x24560068914845f 0x36da48fc00d123d 0x151c45749c18a8e) (w 0xd60068034915f 0xd8a35ec6bd011d 0x43c0474363801a 0x1836006860c821f)) (q (w 0x23a4e6cde5011d 0x265404745d78bae 0x201e403808e932b 0x4ca4bdc00d12f5) (w 0x5440474133801a 0x27860068a3282a3 0x2aaa434c00d10d1 0x3417349ff801a))) (q (q (w 0x285e0068a5c85cf 0x23a0b2c00d02c9 0x250c047478d8f1a 0x3e007808e9287) (w 0x87a01cc00d0071 0x34282421f801a 0x1676006859c8a0b 0x1e1a2e2c00d0b89)) (q (w 0x3400a4787801a 0x28865fd808e802b 0xda2274c00d09d1 0x7d40474369801a) (w 0x856006821483eb 0x23a36ac00d0da9 0x3423745758aea 0x1c36386808e88df)))) (q (q (q (w 0xffa407c80f011d 0x3446143ff8a8e 0x82600682089187 0x23a158c2b1011d) (w 0x344b3494b9296 0x241e006890692cf 0x29b23d6c00d0f59 0x3445d4a33801a)) (q (w 0x14f6006853c9177 0x23a49cc939011d 0x3443f4135826a 0x221e443808e90ff) (w 0x2622471c8e3011d 0xd340474989801a 0x79e0f3808e869b 0x20e22a7c00d0a9d))) (q (q (w 0x26740474839801a 0x181e303808e933b 0x23a4a0c00d1281 0x341654a3d9866) (w 0x11ee006847a8597 0x20122c7c00d0b1d 0x3445b4805801a 0x12be2a384ae916f)) (q (w 0x23a2a3c00d0f85 0x288c04744eb89d6 0x172e00685ca8f87 0x2942115c00d0455) (w 0x16440474a23801a 0x78600681e08b23 0xaba4fac9f5011d 0x3408342af801a))))))) (q (q (q (q (q (q (w 0x27de00689f6820f 0x1c6a11ec00d0479 0x6b4047471b801a 0x9e60068278835b) (w 0x23a245c48b011d 0x6440474225844a 0x36006867a8323 0x1f5a047cba5011d)) (q (w 0x126c625467b914a 0x13c424d8cf0914b 0x204421a881c9493 0x1f2410a87cc94a3) (w 0x1efc10a87b294a7 0x1f5416487d2842b 0x1dc4444853094bb 0xa8c2374a658ef2))) (q (q (w 0x27742e48277089a 0x25fe032897e88df 0x1f543e98d470f5d 0x4e0cd801294db) (w 0x115253bc9270f9d 0x2a063e08a7f84fa 0x1162542c27d1465 0x249a544c5610aca)) (q (w 0x4544ff4a8f9772 0x2a4e2178926822b 0x1ee45dc84430f72 0x1f0254ac7470886) (w 0x10bc5474a9f8b56 0xc443d74a8f8e8e 0x19c45c6890b022a 0x1edc013842f0cfe)))) (q (q (q (w 0x1ee42328747152a 0x19b42444115951e 0x45254acb8d151f 0x1a0c0a9411588d6) (w 0x11ac0c687469543 0x2a8e393819b0f72 0x104a552c2710ac1 0x4142f64aa780ca)) (q (w 0x212c11a8dbc9557 0x10d44934ab18a46 0x2ad623287ce9567 0x34224afc95f0ebd) (w 0x1162132cd9104ca 0x257c1ea8497085e 0x167c2b2826508d6 0x11e21eac1750a46))) (q (q (w 0xc3411a833f0a46 0x5d40e9423587aa 0xf560cd8060861b 0x8d611a830d04c9) (w 0x20ea132cae315b1 0x13c2186c7db137a 0x2ade25d84799116 0x1f2455fc2f90515)) (q (w 0x153c4b14ac78e9a 0x24aa11ac2350a46 0x21bc18e492b84aa 0x42c260486f8b06) (w 0x66c39b410b82f6 0x14f43b24acb9042 0x1692566c7af0f6e 0x1454e4ad5886a))))) (q (q (q (q (w 0x27a61ab89e8953b 0x29fa56bc62313b9 0x2b762638ad98b1a 0x2b74570c3131545) (w 0x2b762358dbb17c6 0x11ac56e83111b75 0x2f441b2842295bb 0x31c22a4ae5813a)) (q (w 0x3ac36544e789ce 0x402573c9c10d97 0x1724080ca17062e 0x5cc03289dd0c46) (w 0x1b2c57380a70252 0x1e540ba827d09ce 0x2b840cd87e3103e 0x1846c8831117c6))) (q (q (w 0x11ac2348add1b76 0x1c8c51c872c89cf 0x35425685670476 0x116433080db01c6) (w 0xf9433f8a951196 0x269402581728477 0x8ea025c237013a 0x10bc159804b010a)) (q (w 0x2e844af8365092e 0xcfc5358175092e 0xf5c57084c702ce 0x110c0b3833f14d6) (w 0x11940b38d9b034a 0x12e2738a6b067e 0x210a11bc9170295 0x29bc43d84990aca)))) (q (q (q (w 0x1bdc4ca83310f7a 0x8ec51e82468477 0x214c1f98b070f82 0x56c342886d0d06) (w 0x239211dc7c51546 0x91e3d381950172 0x110c3e281250f71 0x1594551842f088e)) (q (w 0x27a273c4a51086 0xef43e0870517e2 0x1954156409f8776 0x1ee204fcaa3013e) (w 0x13c04f865588ca 0xcc41ad87b300aa 0x20fc37b877b0f02 0x1adc1b588d309ce))) (q (q (w 0x91c0ca82930fd6 0x1e0433e804f894a 0xfcc223883f132a 0x27e12381950526) (w 0x56c346855913f1 0x20fc21784430f72 0x4fc09d880d0eca 0x4ee12383f31546)) (q (w 0x10bc264823b009d 0x234441f8a030062 0x27c23287b911ca 0x2a74027409f87e6) (w 0xfcc04f87810cfa 0x13e12381950526 0x13e02781050275 0x82204fc5651549)))))) (q (q (q (q (q (w 0x111c22187b91546 0x25a412783208277 0x1ee40ad868d0c7a 0x4ec2178aa30886) (w 0x31c07580c08277 0x13c1c188e5037e 0x1ee40ad868d1132 0x4ec2178aa30886)) (q (w 0x1d92060c9f500ca 0x28040ae81bf026e 0x27d406086b7020a 0xd74027892900ca) (w 0x1ee40ad868d1132 0x4ec2178aa30886 0x1ee209dc77b0183 0x1a0c23288cd1a62))) (q (q (w 0x1d943a384530bc6 0x19f409c81350f5e 0x20fc55180b70f02 0x22443d987c3018e) (w 0xfcc060813b10b2 0x1bc2df89de816f 0xe9c0ad83b900ea 0x178c32c86830742)) (q (w 0x11a43a341398bd2 0x1eec09c891c8413 0xcc455187b10efe 0x4ec37b87b3018e) (w 0x1d9439380a706d6 0xe1c02781bf01d6 0x20fc3e180b70d6e 0x13a05bc6550182)))) (q (q (q (w 0x2dc06086f7138e 0x128c28e8264809f 0x15cc58488d6816f 0x1a3431e831c8183) (w 0x4e62a083b7055a 0x249a09dc33114a9 0x4543dc842f1546 0x1a3431e8c38822b)) (q (w 0x99608288c28477 0x2a8c3d98a9f0f71 0xe864b8848886b7 0x1c421d3c88d0fe5) (w 0x364416544538cd6 0x16342c782a08993 0xa5c2a244e788aa 0x277431e831a852f))) (q (q (w 0x163663186888ab3 0x98e1e182630a61 0x22e403f8da911e5 0x1994041895a8bd3) (w 0x19ae547839a8cab 0xf740638a4b0caa 0x358a32ac76d0176 0x1d9c3b7813308d6)) (q (w 0x289c1ee830f0e1a 0xeb2342c655083e 0xf2434286c70706 0x107c51386650842) (w 0x163a342c0bb0caa 0x23f43bc86851b76 0x2ec20f8a270cca 0xf341d746558caa))))) (q (q (q (q (w 0xedc298468580fe 0xf246dd8aa68a63 0xed432a83ad018e 0x1c3608f8ac28d97) (w 0xc3c3878707111e 0x1c8e1b580110706 0x1c8c3c0c0670825 0x289c36585af07ba)) (q (w 0x31c05d8655083e 0x1c3638688628d97 0xeca391c58f0fad 0x1e9e365807f079a) (w 0xf343f5cced0825 0x1b2c3d3861d0302 0x2ec063841f144e 0xf443d446cb8caa))) (q (q (w 0x1224336839b0d5a 0xc3c11c81470826 0xf7406380f90106 0x3e636586550176) (w 0x36ea1e8ca3b0471 0x3e607c8655892a 0x3152214c4290cfd 0x3e605d80f90842)) (q (w 0x3ea12ec25d0c81 0xd3c07b40fb81f2 0x190607d80f90176 0x20644bb818704b9) (w 0x21fc48a876f0e1e 0x97633a88b9091a 0xb4c1008bff0011 0x48c12e891b04da)))) (q (q (q (w 0x8043c9859e891b 0x155c280826d05a6 0x31c4a1848d04ba 0xbc29f80250c82) (w 0xa41af83cb076a 0x3e407b88930842 0x1b1c07d841f0176 0x9607d841f0842)) (q (w 0x2992100c6610811 0x22644b5814b18ce 0x1054156868d0d0e 0x144c0e7846902f2) (w 0x14c253850d1476 0x26bc032838104f6 0x1442029ca25076e 0xf3402981bb037e))) (q (q (w 0xe04512802917ee 0x31c01283f3135e 0x9607d84210176 0x19944798da90295) (w 0x2ec06380650052 0x108433f8923076a 0x133c374405381f6 0xe7c24d81d90efa)) (q (w 0x222463387751372 0x1ddc37f87710ef2 0x26ec4ee41798eca 0x20840c3878084bb) (w 0x28ac20941878e2a 0x5e40c3825d1546 0x1a140b68a790d7e 0x31c5fb8053000a))))))))) (q (q (q (q (q (q (q (q (w 0x108420f80f907ba 0x9407d83f30952 0xa44ba405388b6 0x14c21080bb0cca) (w 0x3e45a6802501f6 0x2ec5a641798176 0x1944ba418781f2 0x108406388b90826)) (q (w 0x61c0bc802500a6 0x31c3f5426d81f6 0x9b41e681790842 0xe2c1d7417981f6) (w 0x940c380530842 0x9607d826d079a 0x2ec01280290bd1 0x3e407b402582f2))) (q (q (w 0xeca014c0bb0052 0x108401480538792 0x1de2012c02501f6 0x107c13740298b1e) (w 0x287a07cc3c9004a 0xc4c1e480f90472 0x19a455040f9804a 0x19c425b837481f7)) (q (w 0x83433f8537073e 0x208c3e7882104b6 0x2a443414179904a 0xf4c6c8845302a6) (w 0x920a9c3dd076e 0x116c1fe41878626 0xf4c165426d8176 0x9ee205826c84df)))) (q (q (q (w 0x163c412826f0765 0x9c0788421120a 0x9405d839504f6 0x3ea137c18701f2) (w 0x1ea411c839b076e 0xf74063802701fa 0x3ee0c380f90176 0x295402a87a10021)) (q (w 0x3c405d83cb0766 0x4601280fb0842 0x441ca841f00b1 0x1e840a9401184de) (w 0x4401380fd0472 0x61c07c80bb018e 0x163c3e0401184de 0x9401d880480ab))) (q (q (w 0x287a008c26d0022 0x61c07dc0310842 0x54e106860c81fb 0x4407e81710769) (w 0xf342d14011804a 0x3e405d88f30022 0x5c407d83b281fb 0x3ee07e8025030e)) (q (w 0x3f607d8baf07a1 0x9b625289af07f9 0x61c07c81230f51 0x31c335802501e2) (w 0x100c0c3802707ba 0xe2c05d802501e2 0x19c407f817884df 0x3644030867f07a6))))) (q (q (q (q (w 0x9b41378c3d0622 0xed401383b701fa 0x22401880f10472 0x2ec1ee80c701f6) (w 0x4455180f9004a 0xf346c84031830e 0x3e44d284210766 0xc40438011030e)) (q (w 0x10040874011804a 0x2774301890e804b 0xbec0a440318a6e 0x44408686d10b62) (w 0x7440eb8a8504fa 0x3ee06a82ba81f3 0x10140598a9907e1 0x1d419984e90852))) (q (q (w 0x2ce20985ed007a 0x9c41cd83dd0a11 0x35433f84550ce2 0x133c265877481fb) (w 0x232c0e78331096e 0x188c39080fb06da 0x256c33f867113ba 0x1ec207fc57d0eda)) (q (w 0x1714395410d861e 0x52c067872a8223 0x18a20a4c6b31132 0x124c3ee81798c4e) (w 0xc8c12782590e12 0x4443f48513064a 0x13bc0a4852d0b1e 0x1f7c070817e8223)))) (q (q (q (w 0x61e10683688293 0x1f1c136c329064a 0x9ee21b872a84df 0xb2e54680111af1) (w 0x18a4169c3110ed1 0xc8c33f826f0cb6 0x44217dc7dd064a 0xf3c38488b900ce)) (q (w 0x4463b4853b07a6 0x4421cdc4470595 0x276c296851309ba 0xebe27782fb03de) (w 0x232c21782cb0291 0xebc3f68111099e 0x144c33f86710ed2 0xbec0f789db0a5a))) (q (q (w 0x1582088c31109de 0x35439541498b36 0x5fe3ef817f05f7 0xc82088c11104dd) (w 0xca44e743af8b16 0xc9450843d1864e 0xe841e843f1864e 0xc9419181788743)) (q (w 0xc8c070842882f3 0x2c2416543d1864e 0x1f9c1e887df0807 0x5e43ee43d18222) (w 0xb4c1e8c3d1080b 0xb4c2518ad285a7 0x1f9c28e81110fce 0x1f1a088c3a10222)))))) (q (q (q (q (q (w 0xf443b481110622 0xc9c19184288223 0xb4e3ef82fb0fbe 0x12fa17dc3a10f8d) (w 0xca419181d908f2 0x44608883d18fca 0x102619483230c5d 0x30e420ac1810e55)) (q (w 0x29e431a81110fd2 0x14fa229c3110ed2 0x11943f1448d83c6 0x14461ca810e8a1b) (w 0x1a7432d884d0a19 0x91c25187e50812 0xacc19283230a22 0x9bc3f381110fd2))) (q (q (w 0x114c3e383a108a6 0xbee22982fa8223 0xcea088c11105a5 0x128c40d42d38946) (w 0x1f7415983d10743 0x9bc3f382fb0222 0x446547817f08a6 0xfc20bfca8b0ef5)) (q (w 0x11a43a542fb8a52 0x102618787c687a3 0x2a3c0a6426d84da 0x432229c3270646) (w 0xc4c3b4410d8222 0x96c43c83d08a1b 0x4343e384650fc6 0x53613d814c87a3)))) (q (q (q (w 0x23f413dc3d10fd1 0x239406386a287a3 0xc9419187690312 0xf443ee84650fc6) (w 0xf4407988e487a3 0x1ec21e8c1110f62 0x2392294c1110d7a 0x4443d8863301ea)) (q (w 0x1ec21e8c52907a2 0x114a294c1110626 0x1f8c1e887df086a 0x1d7462b43d188ca) (w 0x2d4419d851f14d2 0x1f9c3ee83cb0702 0x14a43b4826f02f2 0x4443d8830f04f6))) (q (q (w 0x2fa213dc3d10fda 0x23d432489bf1a86 0xbec3b443d18946 0x1f1c08887b10626) (w 0x43613d87e1021a 0xc9c19489a303dd 0xbe4204427b821a 0xbee08887b10516)) (q (w 0xc9c191814d0fbd 0xc8e17c8d52829b 0x1f9c3ee833b0fc1 0x1f1c137817907e2) (w 0x129c0f78935061e 0x1ec42948769021a 0x27540a6410d8222 0x31c33c80650cda))))) (q (q (q (q (w 0xc9438683f102ee 0x14a43b48189064e 0x1fa20a6c10d0fc6 0x94c38483d30b1e) (w 0x1da40c4806500ce 0x1fa20bbc7e30a52 0xb742d6834317ee 0x248c31e817702ba)) (q (w 0x6245e7827b13ba 0x4343f185290ed2 0x1f1c0a687e10702 0xc3c2948769080a) (w 0x1f9a086c1110f62 0x43408887b104da 0xbec235874a821b 0x1054286410d821a))) (q (q (w 0x43608681110f62 0x8cc1c483c912d9 0x7e42ae83ef0552 0x128c4c280050dda) (w 0x26741fe41118a7e 0x44600280070222 0x53608884a31365 0xfba029c0530711)) (q (w 0x5de29f84a3058e 0x28f40bb821707f9 0x5de005814d0a7e 0x179c33b886d1001) (w 0x11ac026869b1262 0xf7447b831302ea 0xe2402983ef00ca 0x6e430485650522)))) (q (q (q (w 0x2df4247830f0e5e 0x14fc0a681110946 0x14e37684e302ee 0xd0c2cc810f0e5d) (w 0x1272088c0530946 0x14e02981110686 0x572088c4e30a89 0x318208ec06f023a)) (q (w 0x1fba0a6c10d0192 0x15520bbc72d07f6 0xc820bcc4b91352 0x187a0fcc15d10aa) (w 0x161c2c282178ad2 0x29c442a88bc8467 0x218409242538302 0x9b62208926824b))) (q (q (w 0x1f02137c6231969 0x1c0a13dc58f09ce 0xaa64228719033a 0xb1e08683170b19) (w 0x5b416ec0ed14b1 0x95434942fb800e 0x1702114c22904b6 0xa2c41c8251053a)) (q (w 0x66c144854708aa 0x6343c3419b821a 0xb560cb82d4864b 0x92193ca3d130d) (w 0x2eac216802587e6 0x1c5828353130a 0x163c3fd43298946 0x1dc03885b087e3))))))) (q (q (q (q (q (q (w 0x10c67d4405821a 0x1de2204c10d0982 0x1f5c20484158622 0x2f0c202824d05b6) (w 0xadc38180ad053a 0x1f0466c88450576 0xfc42c7882f0f46 0x13c4480848911ce)) (q (w 0x310c20944098516 0xa742dc44538f82 0x1b415d82b719f6 0x94412a84530486) (w 0x1224145870311ce 0x21143e087a3105e 0x31c4ea4453821a 0x6845c7448f804e))) (q (q (w 0x151c41c85c0893b 0x60420a44b9821a 0x90c13744e78e76 0x38420989dd07ce) (w 0x46400d8ac08a1b 0x104c2f68429007a 0x157a00dc10d07ca 0x1e6a28fc2710aca)) (q (w 0x14a60d881b71a6a 0x2ba2296c4350581 0x94c39d455797ce 0x15761a9853e84a7) (w 0x15722c6c31101ed 0x232a017c329005e 0x33c20a432996ce 0x166633d828a8abb)))) (q (q (q (w 0x28da1b1c67b06c5 0x158c43389230482 0x1d6c3eb87790cfe 0x4f40828be50cf6) (w 0x1662098c131026e 0x2544fc413797ca 0x211409288248ac7 0x119c50d8362824b)) (q (w 0x49639d8779024a 0x2f940c184671049 0x142409243638ef2 0x1cec2b0856506c6) (w 0xfe447280eb0172 0x4946c38926824b 0x49623288250f82 0x4942d1c4651bc1))) (q (q (w 0xd8e1b1873a824b 0x6363ad818d0e75 0x20942e2ca4d124d 0xa4435e850908ca) (w 0xd8a2f3c3f9024a 0x49609285e70626 0x1de417882f304a5 0x27bc18885070ff6)) (q (w 0x1abc1f7830f0f82 0xfe42318125000e 0xda2129c00b0262 0x166c24c82f10406) (w 0xfbc129883d0ac2 0x118c1b581250d5e 0xfe4098800b000e 0x94e37289f8824b))))) (q (q (q (q (w 0x2d8a1b1c0e10825 0xf2403288251b02 0xcc43bc83ad109e 0x4c423183dd06ea) (w 0x1de407086711246 0x2f945ab83b286eb 0x166e3bc84670792 0x3604156897f16c5)) (q (w 0x236c491859b104a 0x166c52645e78ef2 0x248c1858b250686 0x1f043bc80e10ce2) (w 0x4941c084a91016 0x166c19885e68b37 0x202c1ba87c11016 0xab441243758f82))) (q (q (w 0xdd22cdc3b70792 0x67438c43758622 0xf241e6859b104a 0x1d6a2cdc343144a) (w 0x24044c980f908d2 0x1942cd883d09e2 0x20bc3d1845b109e 0x3e608681250fae)) (q (w 0x27bc25480071365 0x4c423183ab024a 0x264c18787d688b7 0xeac22d84cd039e) (w 0x12a441e846300ca 0x4c44f784f11202 0x27c407743ab824a 0x13c4480859715fe)))) (q (q (q (w 0x49425483ab1a9e 0x3be09889ef061e 0x20dc24d8d4f06d1 0x49409889ef107a) (w 0x118c1b5830f01de 0x297c41240ef8262 0xecc42283b70792 0x202c1d58343164a)) (q (w 0x29e434180f905f6 0x1b3207cc1250952 0x35a41ee859b0932 0x4c400580f913de) (w 0x3e609287d704fa 0xc443bc894d13b9 0x104c454842885f7 0x1de427383dd01c2))) (q (q (w 0xfd440583cd0622 0xbee17d830f0f82 0x33646b48d4f0a6d 0x1f044f880f9094e) (w 0x49417d800b0626 0x22d222dc5330757 0x139e41e821f843e 0x139c61e83ab0115)) (q (w 0x1f5c005800713e2 0x32da1d5c45b05f6 0x6240a5815d01be 0x1de409b8467104a) (w 0x19fc49187d70f46 0x307c29b445b821a 0x43427889011326 0x90c22d8bc28a67)))))) (q (q (q (q (q (w 0x20940c4853307ce 0xc4c3bc813708ce 0x202c41787a3014e 0x20f42378d4f07ea) (w 0x49417d87d707ba 0x3e4081855488b7 0x264422d87c104fa 0x1f5c1ee883d03de)) (q (w 0x129a07cc12505f6 0x3e46b48a250686 0x2c17d83ab079a 0x3be07780f9824a) (w 0x9f436884690cf5 0x20f409280ef0f82 0x1f5c09880f913de 0xcc418885e681df))) (q (q (w 0xdd441b8cd90592 0xc3c3e0883d1016 0x3e44f7867f01de 0x1de2081c1250262) (w 0x18d41798311117a 0xbee077873b14f2 0x80c17d825305e1 0x5b441b849b06d2)) (q (w 0xc3c231836b0206 0x27bc41e84a901de 0x4c4005800701f2 0x11f439d40ef824a) (w 0x257406389f91016 0x1fec33f89230ef2 0x3e62d1831101de 0xfd440589510ef1)))) (q (q (q (w 0x1fec33f892301f2 0x257207cc31101de 0x1fec39d80d10302 0x3be3bc80ef1016) (w 0x158a081c3b90d11 0x3be07783f50016 0x1de439d80cf08a9 0x1f5c07787c104fa)) (q (w 0x402077c12501f2 0x4340ba817300ca 0x3be18980ee8203 0x31c15088ff1015) (w 0x3e43eb80ef1502 0x265c4d940ef824a 0x139c37a88370946 0x2c003808513e2))) (q (q (w 0x3e603287d70f82 0x56a092c0eb064d 0xf745684131831e 0x27220c7ca4f02da) (w 0x1c0c7825399b2 0x26444ee862304fa 0x63e18987c103de 0xc9438c849d0eb5)) (q (w 0x29e431a80f905aa 0xb6439d818f0626 0xacc66c82ba831f 0x1cec192875a85f7) (w 0x1c621baca790c6a 0x2a0416a80f9093a 0x18d415082d90e76 0x63c405831314f2))))) (q (q (q (q (w 0x1a2c09840f986ea 0x128c49b4131904a 0xbec0b88a8107de 0x2e43e089dd0c46) (w 0x3e406380e90176 0x2112074c0ef0016 0x242405d842f1512 0x1c640d1849d034a)) (q (w 0x66c4238271104a 0x202c1508a8108aa 0x3a43fd882f0f46 0x2ee39d83130f82) (w 0x5cc24e81751009 0x2ee09480bb01d6 0x161c07cc2730c3d 0x211415084e908ae))) (q (q (w 0x694484880b085e 0x1f0439d87a3145e 0x12e20b8ca790dbe 0x20946aa818f8f3a) (w 0x18d450b825102e2 0x2340b58a7913ba 0x1f041ba80bb00ca 0x29c00580070626)) (q (w 0x1fec39d882f0f46 0xb5a05dc10d01d2 0x3ea074c83110a2 0x2ec46c416b83b2) (w 0x11ac5c485ec8177 0x2f9407780bb0ef2 0x1de41d280bb08d6 0x364c3bc41718176)))) (q (q (q (w 0x1de45c485ed0176 0x2ec2358be501de 0x66c221880a8337 0x2e24099881885ab) (w 0x3bc05d877908d6 0x2c04a842707ba 0x5c43e0819b1016 0x2b3c625409585aa)) (q (w 0x3b44fc413386e6 0x1a0c0ad40ed87ee 0x1a2c1fd81718bc6 0x62439d80ed1016) (w 0x25441280bb0ef2 0x1a0c345815a81db 0x202c41284a10bc6 0x1f0404a8825193a))) (q (q (w 0x66e05d877901da 0x310c0b8c1710289 0x2ec3bc8095104a 0x1de464e80ed0f82) (w 0x218404a88250176 0x2e428442d5812a 0x66c1fb842f084e 0x33c0b840b985aa)) (q (w 0x1f0405c873b0306 0x209405d877901da 0x4344c640b9812a 0x5c608686f881db) (w 0xa0c1c10d0b6d 0x4342de4003821a 0xb5608685be8337 0x1e3a16bc10d0c89)))))))) (q (q (q (q (q (q (q (w 0x43432342fb821a 0xe9608685b086eb 0x2f021d5c10d0b69 0x43434843f5821a) (w 0x109e086895687f7 0x33ea22dc10d1695 0x434392446f821a 0x5f6086817c8973)) (q (w 0x502090c10d0241 0x43450b4141821a 0x13a6086857689cf 0xf1200ac10d0029) (w 0x4340fd43c5821a 0x14ce086854683f7 0x1c6a2a3c10d1445 0x43413c4563821a))) (q (q (w 0x1216086848484f3 0x2ca2bbc10d0d51 0x2ea44ee40b3821a 0x165e3e08cd9021b) (w 0xc3c2aec7c10aba 0x225c01e81448b37 0x18f444c85dd002a 0x1f0439d815b0d1a)) (q (w 0x20bc47280c701ea 0x62441f842f0f46 0x163207ac415104a 0x3bc07a88e5061e) (w 0xcc435187fa81eb 0xdac22184230ef6 0x119c3ad817b08c6 0x5ec55583f301ea)))) (q (q (q (w 0x31c07a84670eb6 0x110c245855c82f7 0x3cc078868f0e76 0x3d4077817b0ef2) (w 0x3cc22187c281e7 0xc445db40f381ea 0xc3c3fd867f1246 0x110c39d859b0596)) (q (w 0x5d447b810e81eb 0x3d6079844301ea 0x10ac1a3859b0e75 0x3d46f088251526) (w 0x3d4063859681eb 0x1624422417b861e 0x73c2b28a1d08b2 0x239c13882bb0ac2))) (q (q (w 0xb2c217848908aa 0x1f0407a8011018e 0x115207ac17b061e 0x43a04fc459013e) (w 0x24c2079c0f501e6 0x120c00940f582aa 0x5ee0aa83a88027 0x233a1d4c43711f5)) (q (w 0x1e8437e441582aa 0x266c3d087068857 0x96422e442b8856 0x10ac37f87670e82) (w 0x347c18f442b94d6 0x18f4308815d063f 0x117633f89dd1246 0x1fc18780650855))))) (q (q (q (q (w 0x10ae18984691226 0x1dc2245c3430e89 0x1fc2d74397872e 0x122a2aec913010e) (w 0x8dc10d448b8792 0xd5c22486191216 0x86e1ee8027085e 0xe0c10d81a9092d)) (q (w 0x119c2ae807f00ca 0x21c215848b0792 0x28141c184631226 0xeb210dc3830792) (w 0xd041c180111182 0x1a22245c38308c6 0xf0e38287c10786 0x182c48f82370ee1))) (q (q (w 0xd641ab89431216 0x9c10d855d00ca 0xffc48980870856 0x118c1ee848b0016) (w 0x7642e142378706 0x1d943bc86ff0eea 0xf0c0328362892f 0x2fdc0fa8397092e)) (q (w 0x21c03f8065046e 0x9c10d855d1226 0x122c00583ff0856 0x144489407f8706) (w 0x89c30f405180fe 0x232c68783e70546 0x18aa03fc18908b2 0x11e461d41f584b2)))) (q (q (q (w 0x19fc2a58a468437 0x35606a845908aa 0x1ca211bc34b0e51 0x8dc3b3434b8302) (w 0xddc5bc42378f92 0x13e425a866686ef 0x170411486db1492 0xe0e27889d305ea)) (q (w 0x160c25a851b1855 0xfec35a82fb0ada 0x1b444a080b1074a 0xb921cbc4f113a6) (w 0x250a1e1c2e30086 0xe942dc442b97ce 0x125e25187968917 0xaba25ac1890ecd))) (q (q (w 0x9e4524451b8776 0xccc4f5867e84f3 0x114622884288a97 0xc722aeca8b0595) (w 0xb522b0c9d7118e 0x104c2f680750232 0x1dfc3dd8533029a 0x53633f8923023a)) (q (w 0xab2299c2671a51 0xa7418e42ad8d1a 0x21a415642838506 0x39a2b6c25b055b) (w 0x10ec17d40e78756 0x248c08e846f124e 0x33c4ae42fb8cfe 0x1c1c0c587488b13)))))) (q (q (q (q (q (w 0x81410584b88b1b 0x27742e482e510ce 0x1c5c0c5875885cb 0x166e22d81c08317) (w 0x1f3a2d1c9c50a6d 0x43a10fc823043e 0x10b2046c08d13ea 0x67441044018802)) (q (w 0x209c0b945b18e2a 0x65c38e45b582ea 0x5a422284cf1196 0x2040158d910996) (w 0x10b458e842f0b6a 0x43a015c0f106a6 0xfcc0b78197977e 0x3c40158353085a))) (q (q (w 0x204044808c82df 0x5d4015816f02e6 0x2c7a015c0f1000a 0x2046c8802d0886) (w 0x2f8c5428dd4805b 0x62c542858c811b 0x4b41a4840082df 0x5a4488816f0317)) (q (w 0xc4c5518007011a 0xb40b981050622 0x62a046c17501e2 0x5cc0b380f1000e) (w 0x5a60ba80f1005a 0x244419f812d0711 0x2efc046860902d2 0x129c01681730622)))) (q (q (q (w 0xac078800502ea 0xcfc096810e8057 0x2040b98bbf1222 0xb601580f102ea) (w 0x364401583c90321 0xb46c88b13005a 0x12d43e7402b82ea 0x29ac51785ae805b)) (q (w 0xae015808d9b76 0x23ca0b4c0eb11fd 0x11940b4802b07aa 0x31c53f416f811a) (w 0x26520c5cd9111f2 0x4d425288d302c6 0x17c551818b048e 0x36445f1831300fa))) (q (q (w 0x234232817502de 0x43a09ac465067e 0x4c4e5416394fe 0x17240804013826a) (w 0x4a408789dd0c46 0x23e401d88f3014e 0xc4c55181350056 0x4c3e7881f0f2a)) (q (w 0xec0b1402b867e 0x4c3e7802b018e 0x364409a83131546 0xae23581668027) (w 0x5d458941298026 0x4e094801307ae 0x29aa094c4430349 0x4c2d78013145e))))) (q (q (q (q (w 0x108a009c0131b76 0x4d64fe83410022 0x4e00983110119 0x23653c8635031d) (w 0x194400982510c3a 0x18720b1c78b035e 0xec3c281630512 0x43a01dc31111e6)) (q (w 0x3c40b9812d1392 0x2b5c0ec80810342 0xec04080f1177e 0x236046872682c7) (w 0x1eec3bf8867040a 0x2320b3c0130f66 0x1dfc3dd816705ee 0x4c0b187b90f66))) (q (q (w 0x5cc0828bbf0626 0xec04081a101e2 0x5cc0968196811b 0x58e07880810342) (w 0x5cc09683530802 0x59e04081a101e2 0x59c41a8a85021d 0x6840b98105025a)) (q (w 0x5be0788081177e 0x129c0c5c3890c11 0x1004193418f821e 0x2340b7818f06a6) (w 0x2efc0d08173025a 0xc4401d80f10102 0x5bc0b387bc82df 0x23601d808d0626)))) (q (q (q (w 0x1f5433f83730401 0x1004216802f07ba 0x59e3e680f106a6 0x129c198818b14b9) (w 0x1f4c0ec81630802 0x2343d787c902ce 0x2efc0b98105025a 0x68401d808101e2)) (q (w 0x36fa01dc3110626 0x96c05d408187b2 0x18240b2824f0102 0x129c4ee86110712) (w 0x1940b483130a9a 0x236075849d010a 0x96c12581cf0aad 0x19405d89dd0c22))) (q (q (w 0x155a078c0eb093a 0xc4c07880811702 0xec04680eb093a 0xd9c6e0403b8622) (w 0x99c29c85448103 0x206040809b013a 0x1ee4393826d0f89 0x3622046c3130026)) (q (w 0x23e4063801314fe 0x94188808d0076 0xec47c800b0022 0x941ec8ae4804b) (w 0xec02f807d0342 0x107c1ae8ae4804b 0x23e402f807d0342 0x6840408024811b))))))) (q (q (q (q (q (w 0x23402f807d0626 0x16c06240258076 0x2c095805f0026 0x9ac1b040818342) (w 0x1f402f80250102 0xfea012c1a10076 0x18d429b831f007a 0xee4ee861114f2)) (q (w 0x17e4fb893f0911 0x1a0c48a89e105f5 0x22ac465407d94f2 0xbcc18e40818c02) (w 0x14ac2a1883c811b 0xedc1278583099e 0x12ec56d88348137 0x188c25482b70a92))) (q (q (w 0x2024244869913ba 0x20d204ec57f086a 0xee43fc81d90596 0x20f404e81eb0ac6) (w 0x26c2bf8569058e 0xc84404828b0d12 0x20b43cf84350876 0x10bc53c86df0c6a)) (q (w 0x10c02283688137 0x31624c885e813b 0x3ae3c880b31029 0x276415e8271090d) (w 0xedc54b40f183b2 0x4b62518aba8257 0x176c49186350029 0xedc1278a40802b)))) (q (q (q (w 0x9f41f287cc82c7 0x59e439881082cb 0x219455c837d02b9 0x5a633f86611246) (w 0x133c2c388811391 0x62e077868e82df 0xb520c7c7cb124d 0x21940fd80d901be)) (q (w 0x35020c8c9270036 0x65e33f81910cc2 0x1f2c52886f30ef9 0x1a820d0c147086a) (w 0x6c41264201874a 0x24841ad42678366 0x9b65418b6284d7 0xb1e24f82d50d29))) (q (q (w 0x58219fc5811065 0x9a21a4c6890732 0x2564329857b0392 0xd4e28e88491a26) (w 0x1f443ed82fb0f5d 0xbee33f88db13c2 0x19fc491834902b9 0x1a621780688693)) (q (w 0xa6c076801f1249 0x1f545f58a5306e6 0x2fa469485130a46 0xd6e3e883950a82) (w 0x1b841278255076e 0x59c08c87db10d2 0xe5426087b5115a 0x277403c867f1246))))) (q (q (w 0xb41f2889c86c3 0x24d41b08013098e 0x21ba1b3c15503de 0x2f0c26c856705ea) (w 0xb541d286a706ea 0x18a216ac255003a 0x190c0cd837f003e 0xdd612682e10d62)) (q (w 0x95412882d51326 0x1ed418f811b022e 0x1f3440e81030982 0xd9c40988111bb2) (w 0x18f4308807904ce 0x27744c889230cb6 0x12cc0aa81ef0cfe 0x18fc3950a4e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,98967590600839),(6,265735470309449754),(7,136905372737650),(8,14161666199),(9,1761313),(10,71288207874337423652311625941165195274),(13,2332729671694228797331117286088726),(16,130868802688602808906743815),(17,136904701649103),(18,1008924524702572689),(19,14362787926),(20,131951998795806),(21,15100674081),(22,1008908581716049953),(23,1058472920454586482),(24,8486430115494854262826),(25,1044962122311057576),(26,1117019163707097185),(28,175925820121117),(29,17115838832783799473094385795219021842),(37,942113),(38,1058472916629209118),(39,986406528108871734),(40,14698537099),(41,1058472921126355058),(42,131953609588768),(43,129207784136843),(44,136905372663886),(45,1548320),(47,4464580496829645774886),(48,15032655896),(52,6775032974305175844178465715904529),(62,20106601917395091343323788918999220255),(63,36574138573435537686020127),(64,8892123343589384847392),(65,136903090692231),(70,21476384800),(71,129754990026866),(73,1121528813870399654),(74,131956496031856),(75,1747458235386396716),(76,8892127875780610080924),(77,579392512634829883031310229536),(78,58830448975883),(79,7748177509190992322582),(84,56826525286097205461726659307928371206),(89,2312449737668424247267662166745110),(90,916177787583101432530488442964),(91,132506923622514),(92,1080944732324888602),(93,131952066846832),(94,14363025563),(96,136905372819570),(97,112443752355270242096021554),(98,1612416774937829446),(105,1288047087694594065),(106,4464630028179209642009),(115,212942008510136900825406062598),(116,1017915232558055538),(117,4665493985154719288114523450630166),(118,32342455257716895141478406),(119,131956093378672),(120,886458763679773548575596142614),(121,1080982120619196528),(122,981886983817388059),(124,2271889873847022381039582982799394),(125,1396163716931960857),(126,9186992007449227485209),(127,963857189796503582),(128,39555389699240286043962857525161479241204752457746),(129,53331616178208),(131,409868250168680467),(133,50033080918045),(134,3691298838),(135,119861197521010),(136,1121523315305267368),(137,132506655138007),(138,119309226369078),(142,10551947481160811274251),(144,14942272559708702466054),(145,1121525514999611506),(146,8671010164365583343730),(148,123709487833233),(149,8892393559566423040032),(150,8892389116448660373618),(151,1022419930287661190),(152,12987588814961758142576),(153,901329760518984575620118863948),(154,123709555400911),(155,1080966175754780784),(156,8892393589803596611616),(157,936862532618035271),(160,277331515976455218006417620998),(162,1288047087694594070),(163,14362820694),(164,115461405950066),(165,1288047087694561294),(166,450639494108667310295430193177),(168,136901077311602),(169,481941788937347086),(173,193520556769312),(174,1288047087694594062),(175,17044175241230),(176,190221619118106),(177,1121528813869211697),(178,65893319875754501448589363),(179,8265123232001669980187),(180,1282437144757820672137991676139454007936696326),(181,1396172515172605977),(182,8523413693780991590534),(183,70424393622580326757228582),(184,14942407690241203429452),(187,10552501493737053216794),(188,61484056442545548688442607980019204146),(189,1013409975407730711),(190,299616249814161661050187145245),(191,1058466323385409650),(193,1787947744971800582),(195,58830449360955),(197,1080984316354281584),(198,131951865233441),(199,74961665921324612059611168),(200,1282431700738532139905783645206867781380947978),(201,1085482420772519966),(202,1017933926738837618),(203,10505736247035809134236324376068172590185231671322),(204,1117015863494377505),(205,1823976541990764550),(208,5030592244737567328719309455958048),(210,123709554942097),(214,129208119771250),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,99515601338502),(229,1121528264315601077),(230,194621209362531),(233,136905372737696),(239,2312459644815663473045341129138190),(240,515045622238861879591110434838),(242,1040455772629557383),(243,1085494518353682546),(246,891425031574052344718624047174),(247,416),(249,2211005499581924213504224828604426),(250,166031557738513),(252,216190376380416014),(253,15052993577442018517068),(255,126450683093040),(256,1625818158386462726),(260,120408737497116),(265,10994736881380184383498),(266,70729761325728686972256298),(267,2454461274771794757809082768654370),(269,517972787999858726),(270,74962256289213461228683351),(271,8634085135073625374734),(274,136904701575282),(276,490934144315301922),(277,29058400273),(278,132506923581626),(279,9150670557277918281843),(280,289712427268387664956875931682),(281,7626485627223284985439335576076322),(282,1974445),(283,10552465453950287142970),(284,114363102060679),(285,23690354720),(286,2213875027614258954266),(291,8338914727845095194738),(297,767595368392434640455949836343),(299,1657391190910009385),(302,6912663574),(305,1657386792527863825),(306,46849454574777929994330126),(307,20267163662),(309,74962256262186367517638710),(310,3209981187697836023822),(311,1950106471098531871),(316,284758551601791832739608313890),(317,8855446061758512775200),(321,96725355237781912846336018),(322,11289920813158069854226),(323,1080987069696376910),(324,6509953049),(325,491552),(326,102816485367922),(327,11806925115755695177760),(328,100617327632498),(329,102816350888050),(330,950361788171845811),(331,9187564043776405733558),(332,1085496167688167622),(336,1080963973643952151),(340,9150666003642860707888),(341,131952066560054),(342,53331683049504),(343,542281209391555010140188172302),(344,1121495274805854322),(346,1693419988130340967),(348,1121528812863414350),(352,12987052816778656350240),(355,34458297014635613919461382),(356,517972787932479526),(357,127008090284239),(358,16711606453),(361,8671010166567828144242),(362,90553455227922996393589467093328948240206136176951306),(363,222657816199244),(366,8523382168583600005267),(370,30225359365397191783038982),(371,247724370334834713),(372,15201202598604197003296),(381,337591016228111690787915248042127814549527),(382,1630433372470599739),(384,1008919576698273825),(385,247606446115881701997610811420),(389,1540279456911376406),(390,747790745615525802462866235440),(396,1121530462131118290),(397,21475328048),(398,21475328032),(399,5030634338628281024408257481531423),(400,21475229728),(401,1414162721943052317),(402,175925820104729),(403,1058472920454709362),(404,1040440376714797144),(407,102265050841121),(410,1053969321498902735),(413,1058470171944542394),(414,12027750056905220087814),(415,206724829847640),(420,104575662474886722212847642),(421,102258473967647),(422,1085494518420791410),(423,118211392708743),(425,9150670557278253842547),(429,22016444445127943148328566800024056271573822357518),(432,41210956502042878151952432094565892127),(433,391843406298734606),(436,58830449360938),(438,12618117929805699014681),(439,4026925088),(440,2914833282518483197974),(442,5616146127817463282272828748788228031794142815631115018207052873777248490771376619530),(443,13355924648407215857675),(444,127558852821201),(445,12175256455500821782538),(449,281367657005209178615998016089376526379906524967657506),(454,1630361895557537869),(456,136905372737712),(457,968389382498607239),(459,281367657060966486629142622346966107435540447448088582),(461,136904701567183),(462,896339318646771018263444283420),(463,62129386946608),(464,8671010164368804855922),(465,1504246261309063182),(466,1751918947952836614),(467,1008923978100318286),(468,3800466176182080233497),(469,1769933346462318598),(471,175938035605536),(481,1414163272303001611),(482,30226687643574785756725264),(483,129206173802666),(488,8892389116447989096562),(490,15033180193),(495,936857584748593167),(496,927789357228875799),(497,9664077848),(499,393248),(501,132506654990538),(502,136905372336273),(503,124258908258418),(504,131955220398112),(505,120410953375858),(506,15089702383366206349318),(507,118211661160562),(508,120410684416114),(509,31133529438102815655477258),(511,8080637785666051260531),(513,1085496718316462287),(514,1751943688038268943),(516,9150666050928169631776),(521,17594266599438),(522,7600896313663080882198),(523,216190376380383246),(524,2029367045683685801998),(525,436897546393485344),(526,118211392749710),(531,50180385232885341968700090921890496518),(532,47834259308566),(533,1121515068900687986),(536,1558308699096408138),(542,826978101976098343806891646990),(543,1116994968142667834),(550,1414189110893436978),(551,8892393607397393727520),(552,3357699275819103510550),(553,9150666024533581103135),(554,3691397142),(555,47832447205401),(556,8121122904),(557,1823976542863245327),(558,265738768441663502),(559,1085497266461221009),(560,3948013107173992423450),(567,14351814606019314769930),(568,12322888965331752706065),(569,62128917250127),(570,1085495068646301872),(571,199018785882147),(572,359),(573,8634085146068742004762),(574,10551929466762301792281),(575,569517102317950776764293971982),(576,265742616732360726),(578,52174227224088951577941800193437548550),(580,420),(581,247603725516224686323537100806),(582,8671010155020405497970),(583,8523328107241766830103),(585,1085497266461343889),(586,15100788769),(587,71032915243979706371031154),(592,10551929453568162258970),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(599,1666451723256750181),(604,247605841542286926641138581510),(606,13355951674954057474093),(608,43432857034778),(611,14362001441),(612,15033565280),(621,891425031574052344718489354278),(627,1072086299343593208859802615822),(628,16616546745664767841152857628687286278),(629,4685796232327918672635962653196402),(630,136901547073650),(632,424),(637,8855419042361449373723),(642,517946396431958042),(644,136903291977842),(646,47832447057951),(647,136905372819534),(648,119861196767311),(652,4169428079254035685393),(653,542281209981927381692559122446),(655,124252666609715),(658,1099010266178748593),(660,1612415116274950179),(662,12987052816778589241376),(663,1657386792527921200),(664,1657439569421631536),(665,1085494517749325969),(666,1121528809910419486),(667,3221569574),(670,409860003831472142),(671,1058472919313989746),(675,53171148218447224378777976373722177542),(677,463918595677175822),(679,1450016),(681,1396146124343132175),(683,127008022773910),(684,491568),(685,124808731189362),(686,1058472920723677391),(687,134155586650226),(688,4243021385370123370522),(693,15839207605),(694,62128917184544),(695,1675403390463148084),(696,132506990731430),(697,16712114290),(698,9187564043223428407410),(699,16617317561419300461217300369379508230),(706,206716307144792),(707,206716307046488),(708,355814609279770649),(709,16175161393),(711,925728),(712,75264635300050911911919730),(713,1121528813870399661),(715,1080990366620844054),(716,1080966175620202528),(717,247603725516224686324409581583),(718,3357573164031870754841),(720,136904298848416),(721,8486511180284925706282),(722,66528037625944),(723,21475762236),(724,12281913441),(725,508960090113040416),(726,175929444237344),(727,10604380193),(728,1035951069262037025),(729,9187564043223227007144),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(736,15089887040847405711394),(738,74962256262186361208709152),(739,32438948806682),(740,3547451),(741,71032730740470033236230158),(742,14499591230488700059682),(743,3186959),(745,1058470171944542378),(746,3186967),(747,1121525511442636914),(748,136355549470817),(752,132506655137968),(753,3383583),(754,9150666053128802877545),(757,136904768544952),(758,17594266632214),(761,3318049),(762,14647165183078376472610),(763,14794739135668052885538),(764,3187043),(765,1053969321029140687),(766,103375185313602399407587406),(767,136903694680178),(768,53332220182560),(771,16711614578),(772,1058470170803519626),(774,56628540162062),(775,1558295503815794719),(776,3547439),(777,708163969013848120573620240416),(781,2312442301262406305528384630046738),(783,33853797224860848480419874),(785,3547447),(786,1080977169931173903),(788,1504245711217672223),(790,1085494517682217105),(791,1612345298024710199),(792,247606446115877198397983440924),(798,3547457),(799,3285347),(808,80273610948709),(809,132506990731409),(810,1294369),(811,8634112177563386011744),(812,3481935),(813,3514703),(815,63779392733266),(816,3514715),(818,711649014735487006),(819,13873626949019069382708),(820,3383639),(823,916146359274931756155043266610),(824,3514711),(826,74962256289213459618463774),(829,1080966175620202557),(830,1058466323049701515),(831,428),(832,1035908187906162790),(836,6510215200),(837,1080987070233444441),(839,1080944184179867760),(843,544983388365463574),(844,3449191),(845,86446239720617418101612558),(847,1116979575516766238),(850,1121528813870055600),(853,2973999),(855,842271545871089778),(856,549957784193497929607120731413282958934050),(859,986406529451376754),(864,1121511768218574962),(865,32989308665882),(866,544988887132012576),(868,132506252337312),(871,113260301500449),(872,58827899101234),(873,554660008236435892330417979528),(874,1585333595798167584),(875,128107064975502),(878,1053922586415644778),(880,66526963695648),(881,1040449725315760270),(882,98416425255046),(883,128649974259743),(884,5050894460773731803735194545209366),(885,3579060201952221806617),(887,101716705247376),(888,1040451375187288179),(889,3579078225698459222047),(890,56628540211214),(891,986407080079966322),(897,8120565792),(913,131953878056992),(926,972895729294139506),(930,936862535235387531),(935,123160000446497),(945,98968060395688),(957,986407080080040050),(962,837749804301860922),(963,175925820129309),(966,136904365981810),(969,124807254859944),(972,1121516168412782707),(974,175925820301344),(976,262161),(978,75264229273503114548084790),(980,136354475982937),(982,1657386792527716369),(986,86446239810705903323439126),(993,986407080079573106),(997,9150593984536695742522),(1004,53332152672281),(1022,1121520564580032626),(1025,544997683829080096),(1026,16107307040),(1027,127243907139973097386860582),(1031,981902929823907954),(1048,136904365719666),(1052,335904),(1061,136905036890226),(1064,124256962101362),(1067,981884780364947479),(1069,9150621011627119288416),(1070,1117019166458298457),(1073,10551947470165694996502),(1074,436899196801646618),(1076,29058531360),(1077,2080555025),(1078,3449209),(1080,8043708259925788049435),(1082,1117022462577901683),(1083,3383599),(1086,1085491219214500000),(1089,8121098272),(1090,7583793184),(1091,1017931725836279922),(1093,3481959),(1098,119310904770702),(1099,10551974489564368805902),(1100,3547423),(1101,1360143716006101034),(1103,8486484144393913065499),(1104,62128917176352),(1105,3948013091777675517969),(1106,109412029908202684592807978),(1107,981834202628743191),(1111,71032472508611135775236211),(1112,8634116677871190278351),(1113,1121511768487010418),(1114,1360145915297792014),(1115,53331615801361),(1117,113648177664750485859344414),(1119,1013423728900579470),(1120,14430118038),(1122,1008919576832638991),(1124,113254932422687),(1125,8121024600),(1126,132506923630800),(1129,120410953359474),(1130,74962256289203559919632416),(1133,3514721),(1134,2892097),(1135,132506252411040),(1136,1080977170870697999),(1137,1098998718152204402),(1138,120410952876146),(1139,3449143),(1140,8855473096552094556231),(1141,8486322015906839584791),(1142,1639371844329496620),(1143,1540347076943732758),(1144,8855274878243026100282),(1145,1008886590141939808),(1147,123709555335328),(1150,132505581248651),(1152,3481903),(1153,62124957368334),(1155,64684246675860759614447646),(1156,136904298463377),(1157,117659959279639),(1158,3383607),(1162,409860003831472150),(1164,1053962173532463302),(1165,124257364779122),(1166,1288072926284996630),(1169,3514655),(1171,6510280736),(1173,487304290122605574901487157185215698616354),(1174,124257096343666),(1175,1121520564311597170),(1177,8338910223695174844530),(1178,3416411),(1180,136903694557298),(1181,927827290380279867),(1182,124528251687765581783891993),(1184,58827899101210),(1185,136904768684146),(1186,9150620967646654177296),(1187,1121525515335155826),(1188,8043618185727237677083),(1189,1121515066552057970),(1191,1035930179346415677),(1193,13208413754460270542886),(1194,16712081633),(1196,134156593750204),(1197,1116979574979878942),(1198,43432857034774),(1199,136349911810081),(1200,132505111175335),(1201,16175169712),(1202,8486340030308973068315),(1203,50031738830877),(1205,3481969),(1207,113648177709826069249294394),(1208,3449203),(1209,1085462078800461854),(1212,8671010166567827783815),(1213,69823804902845404135481366),(1214,136905372664015),(1216,1117015862554853409),(1217,529900603209179365515033051150),(1218,127008760782983),(1219,127008090284182),(1220,463914196288331787),(1221,11437373171306787553299),(1223,132506654736529),(1224,3416435),(1225,1360145915297710094),(1226,1040451924943102066),(1228,1040455773166624883),(1229,265729972281516046),(1231,1099007517198532722),(1232,1117021362931564587),(1235,1017933924591100018),(1237,1441288228254261308),(1238,8634112156672665083962),(1240,129207784038539),(1241,1040455772025569414),(1242,113260302041103),(1243,8634112154473641828406),(1246,11142315362309506523184),(1247,132506923581610),(1248,981902926334279795),(1249,123159999938588),(1250,1035951071812124711),(1252,1396179110363324454),(1254,68312278770055771986509938),(1256,1040445877024710791),(1257,3481963),(1258,1040449725315334286),(1259,11585073225236054728730),(1260,13208332681419566997559),(1261,3416427),(1262,432),(1264,1585320400450592800),(1265,132505044304014),(1266,72846488553444473883279498),(1267,132506990731472),(1268,15503925414),(1270,1044962122311057585),(1272,16107307057),(1273,14905446625006609326090),(1276,14430126230),(1277,29922832695026112912244742),(1278,123709488226454),(1279,63228026216474),(1280,114363102093451),(1283,856725235101792191927217176635),(1284,986401573326790715),(1285,32040297801453765893636102),(1286,108203325485551235583762487),(1287,126450682568733),(1289,104576326557677776622018591),(1290,136350046027809),(1292,7600896314770914394139),(1293,8855274911783164182555),(1296,1058473471284396146),(1298,1058466322915647686),(1299,972895730905047175),(1300,136905573990569),(1301,819734300642762767),(1302,10551929440923711389721),(1303,123709487816849),(1304,1504246261309030431),(1305,58827831918618),(1306,86447051521488347441324063),(1307,10551803340134145040398),(1310,129208120189042),(1311,7505387856700126030729720984199195),(1312,1121528813870252208),(1313,8264843959344266731547),(1314,136904298848289),(1316,517973337956999210),(1318,9150666047630171045977),(1319,1040449725517127830),(1320,9150593986729276547159),(1322,936862535235395729),(1323,15033884705),(1325,1121528813870252205),(1326,70730646787462470421659686),(1327,66526963753040),(1328,136904298438801),(1329,1950076232918024206),(1331,544997684231733280),(1333,10604478497),(1334,886435798775119776134854410298),(1337,136905372737743),(1338,10551947481162623221791),(1339,1008908577018429472),(1340,413),(1341,321),(1342,11585037213481465954335),(1343,63225878470678),(1346,517972784979566618),(1347,1396163716932059167),(1348,945853786403782744),(1353,14563418144),(1355,8892393607397393498144),(1357,127000640020519),(1361,12214255649),(1364,1008919576832491553),(1365,85214298890262),(1366,1035927979517337616),(1367,132506923573417),(1368,136905372311666),(1369,66526963752992),(1370,120409006276666),(1371,57181517660198),(1372,12765664862997775466522),(1373,1085496717980942542),(1374,1053965468711075873),(1375,3959685149),(1378,7969961829223347151006),(1379,927843788289327136),(1380,118211594018951),(1381,126458870415393),(1382,65893320177534707198853134),(1386,544997684231807063),(1388,8264659306811742412833),(1389,132506655146199),(1391,136904701657303),(1392,10670751777),(1393,16175169735),(1400,127558852591715),(1401,222108463186019),(1402,1058460275534192779),(1405,1085494518219423927),(1406,136905036882101),(1407,15503999142),(1408,111611974221965),(1411,132506923491538),(1412,16175161561),(1416,8892168412026620747834),(1420,132506923573408),(1424,136904701567126),(1426,136904701657295),(1427,127558852821209),(1429,136904768413877),(1436,97318256050320),(1437,132506923630817),(1438,1121516168547033234),(1439,170427993702441),(1441,927841589400092687),(1447,1044962122311327951),(1456,13208413748962376736809),(1463,132505581248714),(1465,16712106168),(1467,136905574113496),(1469,8892339564757392293904),(1471,1414162721406165018),(1473,492747478663925329136632426847865212829730),(1474,1121530463137489065),(1477,114363101986951),(1483,132505782657231),(1486,136903694680245),(1487,136905574121681),(1488,136904298856608),(1493,1040450825364299918),(1497,1116992769656299574),(1498,1116992769119412278),(1502,968387732626915470),(1503,968387729405624455),(1505,1747451634491203618),(1506,1639371844329545772),(1508,1819509228529131554),(1510,117659958239255),(1519,12322934001327489499150),(1520,1040455773166624934),(1521,123157785034785),(1523,15638126742),(1524,132506923434160),(1528,1085466478256726161),(1530,1121528812259319953),(1535,129207784399021),(1538,1117012560865607769),(1541,132506923630768),(1548,7969961829223346978962),(1552,1585329197751590944),(1555,136905372598448),(1556,819734299099193360),(1557,1630362445917470779),(1558,1121528812326559913),(1564,21475762208),(1566,129207314800782),(1567,13208337187767973437495),(1568,8301971678659486032014),(1571,129206508961931),(1573,13355924648408021327914),(1574,819742004003135622),(1579,124806650757288),(1580,98967590600871),(1588,1396179110363324438),(1594,98967590600728),(1595,1053941280395296874),(1596,98967590625448),(1598,1035941176207327271),(1602,9187564043226314096808),(1604,8265123242997524987979),(1607,1053944579600334891),(1610,1035914779405115415),(1615,963872585442344983),(1616,1035883993079472151),(1617,1035858153482477591),(1619,1035926881885814886),(1621,1117019163639873575),(1622,1085495067438088337),(1626,1396163716931960863),(1638,175929980878865),(1639,136905372311697),(1643,126454441230369),(1644,1080990366620844071),(1645,12322888959833724805134),(1646,508966138030972960),(1650,8892371093803142529206),(1659,1058466322915647623),(1670,170434436194342),(1671,6510051359),(1672,503637843795665278203456558679590902759458),(1673,16175161520),(1678,1080990366620327975),(1679,11142108172536653242382),(1680,1121528813870317752),(1689,1693419987324903511),(1691,103915124400186),(1694,111829881506892948957519927),(1698,856725236208822013031818412063),(1699,13208386729564038815799),(1701,927843788423381007),(1702,1116958684124274711),(1703,1080992565912535083),(1704,1080977169930895409),(1710,1117005963795832910),(1711,1116994968679555130),(1719,284753715345052498618726211606),(1720,129207784562827),(1723,1022435325195247754),(1735,1117010367815032890),(1736,15033565217),(1738,554660008236435886282902691976),(1739,166033839439910),(1749,136354139668508),(1752,92487031332919954129707026),(1753,203417369329699),(1756,1085496712611577990),(1757,15033679905),(1761,1396179110094872614),(1762,927808049665204302),(1764,1121528813870399705),(1766,128649974784033),(1770,128657893703713),(1773,15032655903),(1775,9663946783),(1776,131956428636193),(1781,8855419053355559501905),(1782,708169410360627974136431861792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263a17dc2fb0f9d 0x376c1b04367849e 0x51c528807e86c3 0x1e4429384b30a22) (w 0xc7c1b08811103a 0xd865178146863f 0x1c1c12783db06b5 0x1e8443482550232)) (q (w 0x277403c84c112ba 0x47c2604119863e 0x55424a811906b7 0x69c43e4119863e) (w 0x69e387824f07b6 0x1a6a1bec1810e61 0x1e43d08869034e 0xdf433f892313ba))) (q (q (w 0x26d208cc31f0232 0x5543e4853d0ca6 0x18b469b41a78a3a 0x1d243d083530e0e) (w 0x1f443c187db02fa 0x27fc0a3417d8f9e 0x14f4063806513aa 0x5f418fc11f122a)) (q (w 0x5f41e789e682fb 0x5f608c851d034e 0x9dc22d8bc907cd 0x14f42e48a7d0502) (w 0x1e243e487f913ba 0x22c20d3c1190fea 0x1c1c0c7827787a6 0x5f40d387cf0f42)))) (q (q (q (w 0x6445bd83b086a7 0xf9455c8db306d6 0x19c4ea8147095e 0x2644063806500da) (w 0x7bc48a853d126a 0x4641a9811f0966 0xcd20c8c17d034e 0x5f40d38191079e)) (q (w 0x7ac10884e882fb 0x14144e480dd05ee 0x245429e85610e06 0x21c43ff87f90f66) (w 0x5543fa87890f92 0x43a0c8c9dd0c46 0x116c30b41a782fa 0x36414e8285850a))) (q (q (w 0x245429e8a331282 0x1e2415981a7028e 0x1fe40aa88710f92 0x4b608c817d025a) (w 0x79c460834719c9 0x120406380e1028e 0x1f240be812d0f66 0xf2c1e8412d8232)) (q (w 0xf2c0be812d0bf6 0x2b4142412d825a 0xc520bec915053a 0x4b609681a782aa) (w 0x100c3d082770e1d 0x73c032899283cf 0x1cc213bc4cd0766 0x1e8438783d3127a))))) (q (q (q (q (w 0x20740f3814714f2 0x4b608c812d0fe2 0x2d3c21781cf02dd 0x8ca0b7c2cb17c2) (w 0x79e40e879114a2 0x23240ba86c91b75 0x46609681550232 0x1fca096c35b07e1)) (q (w 0x30142d542338982 0x4b43f888191022 0x1c8a096c1190e46 0x28bc0bb43538232) (w 0x18f42d6893b136a 0x19fc4ee853d1246 0xd6c3fd811f02aa 0xdf6096811906a6))) (q (q (w 0x1fc4260846b01e9 0x1f2a096c12d06fa 0x51a1bec42f0596 0xdfe21784350596) (w 0xc7e1a9831f0259 0x4641a9c58f1031 0x11ac09b431f863e 0x200c3e7438982aa)) (q (w 0xee61be83998fb6 0x604394811f13fd 0x1cc418f8013098e 0x1fea18fc31f0302) (w 0x1cea1e8c4fb0982 0xed40a383310dd6 0x1a3c1c289b10dc6 0x209405c84a303ca)))) (q (q (q (w 0x25040be81de8173 0x13ec05c883d1466 0xacc25987d70f46 0x1f3c1be89268173) (w 0x4642c780b882fb 0xe2205cc12d063e 0xd4c08c80b90b1e 0xee43eb40b98232)) (q (w 0x77e44187d6825b 0x163c05c811908a5 0x6b21a5c34b0173 0x2774308824b039e) (w 0x2aa4412825b00f2 0xe160c4815500a6 0xe1437384610d9d 0x131c08c834b023e))) (q (q (w 0x2e418f81550026 0xd2e05c81810e62 0x36ea1c2c1550929 0x2e418f815500a6) (w 0x145421983c48713 0x135c12b88cb073e 0x3417b82f50002 0x96c1068a331282)) (q (w 0x207c55e8a790d7e 0xb40cc882502ce 0x4c26381190966 0x6140c4831f02aa) (w 0xd2c15983950172 0xd0c45f40018712 0x184439c88b500ca 0x1ca46ef825b13ba)))))) (q (q (q (q (q (w 0x4641c480010e76 0x61a580b90302 0x1b40e882f70971 0x188c65a80190b4e) (w 0x57c4ee84550c7a 0xb44128167103e 0x2a8c070818902aa 0x41c28013098e)) (q (w 0x1c1a000c1190172 0x363e487cf116e 0x46c08b82d506e9 0x99c209867f0cb6) (w 0x94412a89dd0c22 0x1c7438981030982 0x117412c87110e16 0x7bc4c8800d136a))) (q (q (w 0x13bc22584b302aa 0x194a006c5270002 0x36006802d8a3a 0x1a205cc19b0c09) (w 0x19fc30088990cb6 0x236c610406993ba 0x211208cc5ad0c76 0x11a450d415f8b1e)) (q (w 0x1304006800102aa 0x357440142578b1e 0x3412b87ff0ff6 0xb562c7882484af) (w 0x2dc006c00d04ae 0xdac32e8bde84af 0xc7e12d85cb10d2 0x2774308826700fd)))) (q (q (q (w 0xc7a1a5c43500f2 0xc7e03c88450776 0xd2e21a85ab0695 0x12cc51e8995028e) (w 0x34251831f0002 0x1d4274431f84ae 0x104c12f826100de 0x95c16a406f87ce)) (q (w 0x2dc1f84075863e 0x2792006c00d00ea 0x1441c0851d0796 0x2de006800100eb) (w 0x95e03283b704c9 0x22ba132c0b702bd 0x62c1ff8cf704ae 0x163c028838101de))) (q (q (w 0x9942ae8147086a 0xb54000800d016e 0x2acc0a340b7816e 0x3405b82d281df) (w 0x1194000400d8002 0x5da006c00d016f 0x95e260867f1246 0x9962358abf0e8d)) (q (w 0xeb2169c0e10901 0x3218fc343079a 0x29aa1bac1551b76 0x40aa837508ce) (w 0x2b6c3e5400d801a 0xdd625487cf124e 0x11741b780791275 0x137c1bc8543049e))))) (q (q (q (q (w 0xdd600683750952 0x42450d8c210ea5 0x343a1c4c1550982 0x1a0c1c487f31276) (w 0x11a41ba872314f2 0x40aa874f0002 0x1d7c13e832286eb 0x1a21c4c7db0f8a)) (q (w 0x38453f4069877a 0xf4c1a18276873f 0x1f6c115871d04ef 0x12a44ee86111082) (w 0xb740dc43ad801a 0x6e60f2805117c2 0x6e40a38ab30759 0x400684a906ea))) (q (q (w 0x8ac13b871085bb 0x5f416e88230c22 0x341ba89dd0952 0x232c113821682fb) (w 0xdf4381831d08b2 0x45210bc4b30f06 0x3bc0b7c2cb02de 0xe7c3dc42778952)) (q (w 0x85c0b7814704ee 0xeb44ee863d02fa 0xdd400684a90a4e 0x7942c7818a82df) (w 0xdd40b7800100a2 0xe220bec00d0952 0x7964ee85c908d2 0x2acc3dc827d150d)))) (q (q (q (w 0x239c0be812d03ca 0x5bc4cc81470912 0xdd400684a90002 0x2bea096c1551b76) (w 0x4246d5416f87e6 0x6e46bb8a4e82fb 0x264a0dcc05107e6 0x73c27f80650d56)) (q (w 0xf2c265836b0766 0x7961a184df07d6 0x85e53c86350071 0x9de3ed80011b56) (w 0x4b4000816f031d 0x352c157418f8f9e 0xb763e4815507e6 0xb740a3823b0a59))) (q (q (w 0x1f3c0c787d70776 0x9dc000812d0f92 0x4b40b78000831f 0x8ee49d894082df) (w 0x56a16ec7f91432 0xdd653c86831aba 0x55416e84b30695 0x5bc0a38469001a)) (q (w 0x5be0008277031e 0x130416ec1091385 0x40b787f306fb 0x266c3ad416f831e) (w 0x1e415783bb073f 0x83412d823c875b 0x1fe450c893b0ff6 0xfcc2348155075a))))))) (q (q (q (q (q (q (w 0x51c1a583f0847b 0x3400084b3047a 0x5bc0c78277025a 0x5546dd816f05aa) (w 0x93c4c7870682df 0x1a63e4870300d2 0x1e0c03487cb00fd 0x1a629382770966)) (q (w 0x85c06784690e3d 0x232a03fc04f0902 0x1fc077418f8c3e 0x4b413b816f00d2) (w 0x85c4e140698002 0x1a600080690f9e 0x1a43eb8d5f0731 0x200c234859880ff))) (q (q (w 0x120406387c3085e 0xb4c135423d809e 0x403f823d028e 0x1a40b78277025a) (w 0x66c24c837680ff 0x276c17a81c1048e 0x98406e80d7028e 0xb4c0f7828b04be)) (q (w 0x1ee441283e700de 0x1f3c3ca881f0fe6 0x4034807f1046 0x376c0b7812d001a) (w 0x40dc80ee80d3 0x8340848b7e80df 0x27742e484690ea6 0x1f3c00688230002)))) (q (q (q (w 0x4b413b806900de 0x6c46cb87a280df 0x5546dd806e80ff 0x293c063809e80df) (w 0xb2c02783f3085e 0x409680ef013f 0x5be037806904ee 0x1ee404f82d3028d)) (q (w 0x1bc034816f0f9e 0x376c000812d04ee 0x28bc4da4001816e 0x248c0aa814b082a) (w 0x35143e440698cfe 0x11ec408406f8f9a 0x205c5038822816f 0x5be260823a825b))) (q (q (w 0x6e64088c891571 0x1f6c3e785a90f5d 0x205c53a87f88477 0x270211ec67f1246) (w 0x2da135c035000e 0x1ed4063826b02ce 0x129c55d867f1246 0x5540d08926816f)) (q (w 0x6840b381b88343 0x51c33f8661047a 0x2dc00084a71576 0x25241a440b78002) (w 0x2dc3db87b90f66 0x2de33f86610476 0x68600084a7045d 0x264c1c181db072d))))) (q (q (q (q (w 0x1d541288255041a 0x99c22e87590ebe 0x2594084811b0206 0x40aa84c100f2) (w 0x27743088a790dbe 0x1fe450c816e8373 0x6e4521416f82aa 0x8ec293816f0982)) (q (w 0x2de05b84690342 0x1f20b7ca7b075d 0x24ec0d987510eaa 0xe244eb8505042e) (w 0xacc07a806f051e 0x19fc3308a790c6a 0x18c2037c9dd0b92 0x22945b084550442))) (q (q (w 0x26b417d8703063a 0x1f243ed87d50fa6 0xacc3e687d10f06 0x122434c8a790c6a) (w 0x50c00081ef13b6 0x47c1a4406f80de 0x1fc203ec67f0cc2 0x1e40a941918322)) (q (w 0x37b403e8815102e 0x248c159806f0322 0x1be00081550cfe 0xbfc0e089e105ad) (w 0x15a414e855080fb 0x89c21d807d0606 0x1c0c18e892716c2 0x1f6c3e787d3135a)))) (q (q (q (w 0x18d43e887830f92 0x25c434c8a790d06 0x35c24541538912 0xbdc0ea81dd06ee) (w 0xadc24d848105ea 0x1d643a18755063a 0x239c53c86350eae 0x1d3410b827d0912)) (q (w 0x1bc0a9821708d2 0x2dc0d081ef13b6 0xdac5b7406f8002 0x1f2c4b1851309ee) (w 0x276c3818927049e 0x1f3c3ea89ad03de 0x68403780010fb6 0x13dc0838140816f))) (q (q (w 0x245429e801706d2 0xdac1e583b08283 0x219403289db0282 0x47c29e849b03de) (w 0x440e883b1082 0x1bc2d481538a4e 0x1c420c8c0b70342 0xdac1d883d31146)) (q (w 0x14f433080650c1e 0x6e640888230cfe 0xdac1d883b70dc1 0x7bc43289db0282) (w 0x1efc4db8acd00ca 0x54c0c887b71292 0x149c00081550372 0x50605b81a100de)))))) (q (q (q (q (q (w 0x27742e4827d14f9 0x126c2bf81788323 0x26c0c888150cde 0x3840408147085e) (w 0x1a644b8824f018e 0x9f424487030902 0x684037800102a6 0x208a0a9c0b70282)) (q (w 0x5040a98167150a 0xda20a0c0b70342 0x7b20a9c8411342 0xe941da86a10662) (w 0x37c06c80650082 0x51c0be85ed02ba 0x20cc293836b16de 0x1a6433f89230f56))) (q (q (w 0x210424d81530912 0x1efa0a9c0011076 0xf7451f41798b52 0x16a408a89b7084a) (w 0xecc032814b018e 0x19fc49183cb0682 0x39a0c8c48912e2 0x82419183250502)) (q (w 0x16a44db83690422 0x6442f6815d002e 0x248c53c86350816 0x11dc4ee85c90cfe) (w 0x64636a814681cf 0x5e453c868301ce 0xdac5b7819081cf 0x39e53c868301ce)))) (q (q (q (w 0x13dc27e821113f5 0x51c2898b6f06d6 0x7ac4b1809b01ae 0x249c2408a87003a) (w 0xadc12782f505ee 0x39c13e8703063a 0x7bc31a88e713b6 0x54c0008a790912)) (q (w 0x1bc0d080b70282 0x2dbc1b5818681cf 0x51c516873282a7 0x19fc491882302a6) (w 0x504073865705ba 0x403781a1016e 0x2de26083f080df 0x114a073c8831049))) (q (q (w 0x1bc2ec81418b1e 0xda2037c06f05aa 0x30c16d84f911da 0xbdc2e086bb0db6) (w 0x30e244897105ea 0x30c0f881eb0435 0x54e24d828b07ce 0x1a6a0bcc1ef13b6)) (q (w 0x61e0aa8d4b08ca 0x144c10d823f1491 0x93c23a8493099e 0x8dc1b081868373) (w 0xf9c3d087070372 0x1f5433f892302aa 0x40d0806f0fa6 0x126c1068b82830f))))) (q (q (q (q (w 0x1d643ab87430eaa 0xf9c12a846b0373 0x1bc17c82f505ee 0x7bc4ed81a10a4e) (w 0x61e14581870002 0x19ea0d0c46b0ead 0x29e431a846b1872 0x61c03781d58516)) (q (w 0x10ec16b86b880df 0x1a24493838d178a 0x7766af8926830f 0x3d40ee846b0f9d) (w 0x47c602892683bb 0x7ac235816683d7 0x1f2a07ac0f503ba 0xebc49384a5048e))) (q (q (w 0x1f6c03784830b52 0x2ad40008a790c6a 0xd0461087c883bb 0x249c21787cb0dee) (w 0x7743eb8ab50906 0x7760378a790d06 0x7ae12383af0949 0x1a0c31a85a90322)) (q (w 0x11944e141ed94f2 0x1bc00081ed03e3 0x3d40ee817d0212 0x10bc3bd874c83db) (w 0x11a43ad89271842 0x4240c88a790d06 0x7740be8a790d06 0x7c40f6806f01ea)))) (q (q (q (w 0x3d607a81dd0212 0xf4c1d8836b02c1 0x5540698d4b0e0e 0x248c0ae80650cc2) (w 0xa8c11841618cfe 0x16944b7826104be 0x5843eb87030516 0x3d40378a790dbe)) (q (w 0x1f4c3ed87830fa2 0x199a0b0c7cd0002 0x1ffa0bec5c10db6 0x289c01a41918982) (w 0xd0414c40359612 0x2c2409a882883db 0xd60c881ed006a 0xd40a38d4d0bd9))) (q (q (w 0x167439f403582be 0x440e80350f8a 0x95a01ac16101ea 0x23f46dc4161821e) (w 0x7b4584873d144e 0x23341ac83de8323 0x23320f8c711079e 0x7c41e982098dae)) (q (w 0x150a0f8c0650b52 0x2c1ac893317e2 0xf4c48c83b10716 0x7c4252892d0df6) (w 0x3440ae80d300ca 0x51c33f85ed1246 0x5860aa81610322 0x17b40aa810f1215)))))))) (q (q (q (q (q (q (q (w 0x646000806f02c2 0x1940c8841d1215 0x17b449180c702ba 0x40aa81610cfe) (w 0x30e4470416180de 0x64653c863502aa 0x3d401a8161016d 0x8462d4803483e3)) (q (w 0x31c2c789fd1049 0x51c2c78a34842f 0x17b44918211042e 0x3d401a81610cfe) (w 0x3d40b0814103e2 0x3144664035806a 0x77401a40c59576 0x31c472817682c3))) (q (q (w 0x19fc2f684c11246 0xe4c0de819482ef 0x7764d3805107e6 0x28cc4a086171b61) (w 0x1eac42081f188b6 0x19fc491815d0b52 0x7740a385ed01b2 0x8461598075094a)) (q (w 0x85e1f78b8b0379 0xecc1a2846511e5 0x19410886fb07a6 0x248c068815d01a6) (w 0x7740a3867f0bda 0x14403a84a5134e 0x31c472407582ee 0x1d405b41778bda)))) (q (q (q (w 0x7760328c3c816f 0x163c3d181f11079 0x51c06c80b703ba 0x17b4491815d02ee) (w 0x58415980750cfe 0xd407a806f0002 0x1d621785a48003 0xd40aa88e51215)) (q (w 0x42f680c700de 0xfcc583400181ea 0x1be6ed8000806b 0x1ba05bc15519ad) (w 0x302a000c001070a 0x426e806f8a9e 0x5861ec88cc81eb 0x372452086ef1a41))) (q (q (w 0x5de26e83790b26 0x296c520896104d1 0x3d4254817683bb 0x2cac64241f18002) (w 0x137452d85330b66 0x12a40f8821187b2 0x27a207ac00101ea 0x2e7c26e894303ba)) (q (w 0x407a84dd0ae6 0x16cc2ba831483bb 0x3d40aa8a5b0a66 0x7741ec81dd0002) (w 0x7c612d81f883bb 0x20940b38155118a 0x59c0f88824845f 0x15dc0ad41f1918a))))) (q (q (q (q (w 0x1cc2f188db10c6 0x7e431a863b00da 0x1f243c488710e5a 0xeec12d8c390fea) (w 0x37ac1e883c102aa 0x7c60ee815503e2 0x5a20fcc4470de1 0x36cc3f88871032e)) (q (w 0x1804207840d1462 0x25c4257865b02aa 0x1ed406c80df0912 0xb540a3867f1246) (w 0x7740f884b303f2 0x98419040d98002 0x65e47887c882d3 0x7c608786f3028d))) (q (q (w 0x1f5a0cbcdeb032e 0x7c440c42318ada 0x8bc0cb82310b1e 0x18a206cc1dd01b2) (w 0x4cc35a83a5066e 0x196c4ed89e1023a 0x7bc08386831246 0x1f5453c867f06e6)) (q (w 0x1e0c3e987c9135a 0x1e240bc87f8820f 0x42be87f70fea 0x41c08f84c1023b) (w 0x41e25385271576 0xdcc34c80c50fa9 0x1a242a58489076e 0x1f4c3e48d4b0666)))) (q (q (q (w 0x43c0a386f302aa 0x205a062c0d9020e 0x149c2be8abb02a6 0x129c40987910f9a) (w 0x40f789db102a 0x3aa083c0c501b2 0x1fc40878147114e 0x46c08b83fa81d7)) (q (w 0x31408380ea822f 0xd6c39140c581b2 0x20e417b859a81b3 0x1cb42d6879d0192) (w 0x29e448a853d0c6a 0x3643fa87fb0f12 0x3141a980c50e46 0x3140b38232818b))) (q (q (w 0x93c1db82ac818b 0x426e8c0b119a 0x12a410881768193 0x16ca064c0c90002) (w 0x15d42b98ab1170a 0x32600080c901b3 0x3243eb88a10f91 0xb0c16285568193)) (q (w 0x138c00084470b2a 0x11a41cf40eb8002 0x11f421e873a820f 0x196c491807912ba) (w 0x3ac07a81470cfe 0x18d450485ac81d7 0x3d407587fb14f2 0x41a075c0c9018a)))))) (q (q (q (q (q (w 0x406c80791142 0x3d606280c901d6 0x96c234893b0835 0x3643fd8225085e) (w 0x406480eb01ea 0x93c1f640c9818a 0x27743d088690e0e 0xbd40dc40d98002)) (q (w 0xe44ed825504a2 0x18d40f7845d0516 0x8b4293846914f2 0xe603c80d9094e) (w 0x11a4493875503f5 0x32401c80c481b3 0x1cec06685468073 0x96c12a8251105e))) (q (q (w 0x13044ae826708ba 0x277431a861100f2 0xe601c872314f2 0x472066c3e10825) (w 0x149c3e484a7045a 0xe6064803907e2 0xef43838b11184d 0x146c15787d7076e)) (q (w 0x2ca075c3f30d82 0x1f4c0758147193e 0x1e422581550f06 0x15cc22383188167) (w 0x40c06c40eb87e6 0x42406f852907ea 0x1224260895d0d32 0x405980eb028e)))) (q (q (q (w 0x2ce06280390192 0x333c15882cf09d9 0x406084a5125e 0x2cc01c87a10e16) (w 0xe605983f10192 0x3143f9837d0f9d 0xa2439440398072 0x30601c81a68167)) (q (w 0x31c0e783dd0dd1 0xd1c59084cb0846 0x242438340c589c6 0x36653a88568193) (w 0x1ca206fc1e318b1 0x19453140f581f6 0x10bc0ad8bab0d1a 0xfcc52780c70596))) (q (q (w 0x41e0e783288207 0x87a084cdc50ffd 0x1ca208dc8b51b9a 0x55c68f40d581aa) (w 0x47e0db82c6823b 0x2b414e828502b9 0x28cc4a085ed1246 0xce407641578cfe)) (q (w 0x134c13f827504f2 0x76453682bd14ba 0x1ebc3e987830fa2 0x122434c88e70faa) (w 0x8840cd89f282b7 0x56430686f50086 0x3d2021c0d701ba 0x16943ed40f583b2))))) (q (q (q (q (w 0x17420b3c7d30fae 0x34f20bbc07b0756 0x2bca0bcc0e31416 0x28920cbcd3d0242) (w 0x69e1e5851d15c6 0x47c07180f10851 0xccc4ec89891316 0x277431184ef03b2)) (q (w 0x1dd2078c4890d32 0x234c4f341b7920e 0x12642528c2b0a26 0x6e60f789db048e) (w 0x77621782cb10b9 0x7c641882950f19 0x232a0fdc5870fb5 0x8461b680fb096e))) (q (q (w 0x59a10fc8e90c5d 0x134461f41679b1e 0x1f5c3e987db0f92 0x47c10580308443) (w 0x30fc55b83391aa2 0x122434c84d112a6 0x277431181d91316 0x24407180208063)) (q (w 0x276466d86f5023e 0x23a431287191312 0x188c0ec898b0ff6 0x1ffc28c871c8043) (w 0x196c4ee80210062 0x8624486990cfe 0xc66c780d50fb5 0x4c2634091828e)))) (q (q (q (w 0x3fe07f877c81ab 0x311a08fc16b0e41 0x34f42514087810e 0xb2c013420b8932) (w 0x3ea117c42f086e 0x10fc0fd836d1536 0x41a0fdc7db0e52 0x1a7c2d241078662)) (q (w 0x1dc43be87750ef2 0x36ec1d742318002 0x8c61188a790c6a 0x17e0ec84d100bd) (w 0x98412f82f502f9 0x29e4381828b0dbe 0x166401285c482fb 0x8c44418233900a))) (q (q (w 0x101c2fe40e781ce 0x173436c864b0ade 0xbdc17a823b8bee 0x2b5426b85a70f36) (w 0x209211ec4ad086a 0x3541ea882100be 0xf540af405f81ce 0x14b202fc05f1052)) (q (w 0x17a073c4350256 0x27643f9412b82de 0xd408742579042 0x97e23c89d8806b) (w 0x133c46683b714bd 0x822130c4351196 0x3644104c3d3010a 0x9a602f812b0462))))))) (q (q (q (q (q (q (w 0x1224130869904ad 0x17c116849904d2 0x1ffa12bc12b01aa 0x20ec4c0820904be) (w 0x126409580d504ae 0x17e118805f045a 0x1832095c0250f95 0x414170817300ca)) (q (w 0x31c07182e502e7 0x188c0ec82b70576 0x8262ac825513ba 0xbe4118c46b0e81) (w 0x43b3805f0516 0xada12bc05f092a 0x220c2cc425f8a3e 0x18d41d7826188d6))) (q (q (w 0x242134c05f14f2 0x1d439d426b84fa 0x69213bc8f700eb 0x9dc110802100ea) (w 0x5ac24486990566 0xadc13589dd0c46 0x4c0ba84ef03b2 0x2774311826901aa)) (q (w 0x682010c05f04ae 0x17c1348021141e 0x9a40ba805f1632 0x1cb408482108043) (w 0x19fc33889dd0c46 0x686235895e80eb 0x211402f825b0642 0x8460108a790c6a)))) (q (q (q (w 0x126425d84cf1675 0x122434c883b045a 0x84401082b31956 0x3ac087402180be) (w 0x3ae159831480bf 0x163c108c2530fad 0x8864ee86230566 0xcc42678b9f0765)) (q (w 0x1a3c31784bb0112 0x163c05d883719b2 0x15cc0918499010e 0x1a6415980eb0442) (w 0x1542043c0210912 0x20da044c4b10956 0x9c2c780bb843e 0x884091849900be))) (q (q (w 0x122434c82b3010e 0x2b405c40878042 0x5c0d982230426 0x272415b82bb007e) (w 0x2e60ec86f51136 0x272417a81d11a21 0x1f4c3cd827d05ee 0x84e12d85a70172)) (q (w 0x184453c863509de 0x25c425789dd0c46 0xcec04380130912 0x844010857d094e) (w 0x87e4ee86230566 0x250c21780fd00c1 0x76455b406181aa 0x1842678acb01fb))))) (q (q (q (q (w 0xacc10f81230932 0x169a10fc0870042 0x13bc05cc25b0172 0x88c41582128447) (w 0x844010857d09de 0x184453c86350566 0x12244b889dd0c46 0x262c0ce81768423)) (q (w 0x1e2419c803f02aa 0x226c55487c90fe6 0x7644ec862f0dea 0x1a644ee86230c22) (w 0x96c56580d50912 0x8415981230932 0x84409184990176 0x1a6404380d5043e))) (q (q (w 0xfe01082b30912 0x2e840ba858f0b31 0x11244a1846b06be 0xfe010803f0422) (w 0x35406380db0201 0x322043c5c90c46 0x2ee0ba8767030a 0x1fca064c1a30b41)) (q (w 0x143a078c82101e2 0x143c0104155872a 0x4ea0bbc395007e 0x129c116413b87a6) (w 0x93c09c4185807e 0xbcc07e836f1042 0x1bc4258499099e 0x8401f851d045a)))) (q (q (q (w 0x27643e440fd830a 0x126409141398fa6 0x8424486990272 0x61407e80d50566) (w 0xf5407841a382ee 0x61407e80d50346 0x61400740f182ee 0x86078803f0042)) (q (w 0xfe1d788dd01cd 0x9140cd803d0a09 0x272459f84e70382 0x38c06d82f705ea) (w 0x115406a85590c46 0x163c12d827d13ba 0x1de43b387610ee6 0x3c60ef87da81cf))) (q (q (w 0x3f641289f10551 0x39c07e80250b31 0x3f64418021001a 0xacc07e827b004d) (w 0x9840af80f104fa 0x91427340f182be 0x4143618505062e 0x272404481b10202)) (q (w 0x17244b880c701b6 0x277424484550c46 0x24207ec27d01aa 0x3f407880918026) (w 0x3c4010800d01ce 0xaf2078c16f01cf 0x1ac2080c0e303ae 0x49c0a1895f167e)))))) (q (q (q (q (q (w 0x4040c1819b0bbe 0xb8c1e181b3040a 0x15944ac82f30d86 0x1554105855107d2) (w 0x188c2e489710112 0x12cc27789dd0912 0x8b424c827d01aa 0x24604880f0824f)) (q (w 0x39c010800d024d 0x25ea048c09101e2 0x31c24b8d5f0842 0x1341598327024a) (w 0x8404884a3001a 0x2fc0e140e78fb6 0x267c2af89d115ea 0x133c2b283b70066))) (q (q (w 0x34cc2c282c10f92 0x1f2c43688db0b56 0x39c31b863b004e 0x1343eb87cf1872) (w 0x128c11682b3001a 0x13aa05fc0210122 0x128c0178327024a 0x94417a818e81cf)) (q (w 0x1c0c14587a3149a 0x8b425980f18b1e 0x3402680e70946 0x2fc15980210122) (w 0x128c116815e801b 0x3600680210122 0x34029c46500a5 0x97a006c0910042)))) (q (q (q (w 0x2fe4ee84590c46 0x232c0e784cf1441 0x4c3d484a3017e 0x2fe0488021001a) (w 0x2fc073c3d51051 0x2440108053001a 0x3422380c4801b 0x3456f84990042)) (q (w 0x30e43eb40918042 0x2fc13e827a817f 0x9c1598a790c6a 0x1c62048c2b30122) (w 0x14ba05fc599004a 0x7dc2f540c584b6 0x49627284c50986 0xce0e384e30065))) (q (q (w 0x49e2b58a931739 0x348421786010991 0x23340b083b70dde 0x24426e82351816) (w 0xf54048c021001a 0x15440b2865e82bf 0x36ea0b0c48912e2 0x57c3e7809101fa)) (q (w 0x57e62c8afe8123 0x4940af857916ed 0x442019c0330892 0x119404841118892) (w 0x9c2b28160824b 0x126422481f91452 0x49415980910066 0x2440888021001a))))) (q (q (q (q (w 0xce1598021001a 0x24605d80c9065d 0xacc01089470019 0xc943ac400d8066) (w 0x24401840218e72 0x20f2018c0d50026 0x29e431a80339872 0x3260ec89c88177)) (q (w 0x3b42aa829f0cbd 0x38c06d8d970822 0x56c0ec862f09a6 0x26b453687d50fae) (w 0x184415987d10fa6 0x12244b8869913ba 0x2e441a4111801a 0x184453c8635107a))) (q (q (w 0x49600689dd0c46 0x1fc082808711d5 0x83454280c914fe 0x44413e8089024a) (w 0x1844159822101aa 0x12244b889dd0c46 0x4461b984308193 0xc423287c90f9a)) (q (w 0x198406a87d517c6 0x13d40bc40318cfe 0x29fc55c804701b6 0x34f433f86610a0a) (w 0x25c406a83e51b66 0x6cc03f40478912 0x249c117873a80ff 0x11a40888818824b)))) (q (q (q (w 0x7d438c8025004e 0x20943ad81250ff6 0x83436882f90b1e 0x277430882b30176) (w 0x2ee13e867f0cc2 0xbe42c7846b0eb5 0x32405d81118516 0x2ee39180eb001a)) (q (w 0x122a018c00d0062 0xbd417b80db03a2 0xf601e8a7f1b2e 0x46c1068a850da2) (w 0x25c404486111baa 0x188c13e81010912 0x96c06a800d13ba 0x205c0cb804681d7))) (q (q (w 0x11e06a848912e2 0x2a14368803d1169 0x3ac2328047041a 0x25c4044861104b6) (w 0x188c13e81010912 0xf606a800d13ba 0xc5c08e80870ef1 0x2a143688a7f020a)) (q (w 0x9f4044803d107a 0x324259807f0062 0x12244b889dd0c22 0x2e82018c0bb001a) (w 0xa9c0e5403d82ea 0x34159883103e2 0x96c05940478062 0x144c66e40878f9e))))))))) (q (q (q (q (q (q (q (q (w 0x2ce08c82f31096 0x59a043c0870fad 0x12943918013008e 0x13cc1d140bb801a) (w 0x7d43d6806b077e 0x1b7c0fd80ba80d7 0x19c44ee862314f2 0x2ee39180d50cfe)) (q (w 0x1f241eb806b0e0d 0x196c05d8091007a 0x277433f86bf0c22 0x1f5c00687d514f2) (w 0x210201ec0870e46 0x20b43cf85e502fa 0x1d7c17c89aa810f 0x21c12d830c8123))) (q (q (w 0x184401e80311106 0x2092043c00d13ba 0x401480870466 0x1dd456a8198810f) (w 0x2ee3bc80d50ee2 0x10d422c84730479 0x96c2d1830d1a66 0x1b7c31a80310566)) (q (w 0x19c44ee861114f2 0xf410680d50cfe 0x32600680871baa 0x20dc10483171379) (w 0x375405d80c9105e 0x1844043817501aa 0x34000803d13ba 0x1e8405f80f0810f)))) (q (q (q (w 0xf42c788450ef2 0x2ee04384b30002 0x17e42fa81cd0979 0x101205fc5ef0be2) (w 0x8ec22c40c981b6 0x29e436f8435067e 0x7ca06dc67f0ce2 0x145402081710152)) (q (w 0x199c61584ff067a 0x1a5432686db039a 0x36c40f85c10382 0x276c33f86710dbe) (w 0x74412d88b503de 0x18441068d9703ae 0x169c17b82f513ba 0x11ca054ca790c6a))) (q (q (w 0x115c0cf40db886a 0x36c40f80bf0972 0xbdc054806b00e2 0x7440eb82f905ea) (w 0x96c6cb85a7116a 0x18d406a84b300fe 0x27743088a790d7e 0x7bc4ed867f0cb6)) (q (w 0x2072035cdd5041a 0x104234807b1896 0x1a542e781cd09fe 0xbd417b85c10b72) (w 0x75c2d387ab1066 0x365c0ce88b503a2 0x1ac4af882904b6 0x18d430889db041a))))) (q (q (q (q (w 0xf453c89dd03de 0xc404384b30002 0x10600680bb1baa 0xc5c12880f90899) (w 0x1ae4ee85c91196 0x12e42dc80c908a9 0x2ec0208de080f7 0x144c02d884a8083)) (q (w 0x276c2c7883d1856 0x1264018803d03de 0x16e0068041008e 0x1dc43bc80b30ed5) (w 0x9cc114831a810f 0x212c179844d036a 0x276c6158513071e 0x7bc1b486350b92))) (q (q (w 0x37541068a7913ba 0x104023849900b6 0x10601e8031001a 0x89202dc10706d9) (w 0x11e02384a50892 0x2a602081110079 0x1942b285250145 0xd9445a845905e6)) (q (w 0x257c010842f0b4e 0x5d423583d7034a 0x27743088a790c6a 0xf4015849504b6) (w 0x11c00680a90082 0xae00680410062 0x104015846b0319 0xbf4262402b8152)))) (q (q (q (w 0xf4c1ac8a548063 0x10d4072403d995a 0x93c2dc80810baa 0x4145870305ee) (w 0x277431182b7003a 0x76015827d08aa 0x1dc4020c69f124d 0x36ec0008040808f)) (q (w 0x2a600080a38ee2 0x11943b789670461 0x1d9c3bb820d0152 0x370a054c001001a) (w 0x1f443e9830303b2 0x2acc01340bb8f06 0x27244e28aad004a 0x1e8405482b30176))) (q (q (w 0x9444ee86230516 0x2ee0a1870304aa 0x1f3c383812b0101 0x9c23481e6817f) (w 0x704282812115b6 0x2240d881d7047e 0x2fc17a827d1392 0x149c15980bb0966)) (q (w 0x29e436f87a10152 0x12244b889dd0c46 0x1c0c12a8251049e 0x34254802b0516) (w 0x3b40c38a488177 0x29740568275003e 0xadc3e887d5135a 0x253c0ec89c90576)))))) (q (q (q (q (q (w 0xa2c0158527001a 0x7bc4ed89dd0c46 0x2fe381825504a2 0x1e0c3e8807d0e91) (w 0x1d0c055801c80fb 0xbd46348a850eaa 0xdfc563807d05f2 0x20404d84410876)) (q (w 0x3405d828f017e 0x18d433f88db0516 0xac4ee862314f2 0x1c0c12a8251049e) (w 0x1c1c0958926803b 0x91c0f640818f9e 0xacc4938435004e 0x26e00684a50056))) (q (q (w 0x2a404d803d0e21 0x1c0c127802b0f42 0x91c08740bb803a 0x262c20240bf8566) (w 0x27143f98bc31326 0x2acc3ca881f1046 0x129405d80bf004e 0x1844381800d0566)) (q (w 0x20417a89dd0c46 0xa2c05487a1003a 0xd545788c2a8177 0x137c4c785430e2e) (w 0x20405d89630a26 0x276c3d080a9001a 0xac381824f03de 0x2f0c20289928103)))) (q (q (q (w 0x4b405681b5053a 0xaec15b84ad00fa 0x7644038ac707ba 0x253c04d81eb139a) (w 0xa2c244800d094a 0x184433f88db0cc2 0x95412889dd0c46 0x249c21d842f0e06)) (q (w 0x2041478ab3004e 0xacc0158a790c6a 0x6e41ce409b803a 0x144c03e82f90eb2) (w 0x26c1bf8963158e 0x249c559843b004e 0x95400e8081051e 0x18d44ed824f04a2))) (q (q (w 0x7bc381828b11b6 0x34159867f14f2 0xbd4242401d8056 0x10144c480771786) (w 0x9c01e898b0ffe 0x32ac3d58833004a 0x944127883b0566 0x24412c871d04aa)) (q (w 0xacc1868cab1326 0x20a442087db0152 0x184453c86351342 0x744ee85c90c46) (w 0x1c7203ec02b001a 0x2063d083e706ce 0x7603e802b003a 0x18bc09c813b0e0d))))) (q (q (q (q (w 0x1f3c3e989ad033a 0x3406a802b01fa 0x3b4128853680fb 0xa7c05680e30b76) (w 0x116426a82b70576 0x1f4c3e58d3303b2 0x1b7c3c187d10f9e 0x2464ee862314f2)) (q (w 0xf42d887130411 0x5d42ac824f04b2 0x26f40ff409b81aa 0xacc04d83170b46) (w 0x24410689dd0c22 0x2a4244869900fa 0x375400980d50056 0x1aa04dc00d003a))) (q (q (w 0x3540ba833f0412 0x6d42ac8a790dbe 0x82441040bb8da2 0x5d405d8435103e) (w 0x1ea05dcdd501aa 0x6600c807103a2 0x14dc3cd882b0fee 0xbdc17a89bd116a)) (q (w 0x184406a80bb062e 0x1ee6ea820d13ba 0x2ee18b89bd129d 0x1f4048809b00f5) (w 0xac29384890d32 0x375406a80130152 0x7203dc00d003a 0x187c699407d97c6)))) (q (q (q (w 0x67a048ca790dbe 0x70403585f30872 0x6d41398091103e 0x1b4412c825104aa) (w 0x1ae6ea80d50ab2 0x73c26f80310ae1 0x50c03583170a6e 0x12cc0f789db0a4e)) (q (w 0x199a018cdd5041a 0x156426786d905ea 0x734127853b0c7e 0x13f41b480a10a26) (w 0x2141d8836b1602 0x276c53c86df07a6 0xd9c2ac406b83de 0x1d543a18018810b))) (q (q (w 0xbe417a88b50a6e 0xc04042831705ee 0x3f40188d9100d6 0x1ec259807d041a) (w 0x5d40548001046a 0x27743088dd501aa 0x39c006801d0056 0x4a40134019803a)) (q (w 0x1f4c394870702d6 0x7600c80a90566 0x1d403b80710971 0xf430682b7004e) (w 0x1bf410681d90252 0x11ac3ac894f0eaa 0x1e84054801d0f0e 0x188c53c86350516))))))) (q (q (q (q (q (q (w 0x954128824f13ba 0xacc00680190e06 0x1c0c12785e10056 0x310200ec02b0032) (w 0x264c38e806507b6 0xc34655824f04b2 0x277430887db0152 0xacc00680191082)) (q (w 0xac00e80810056 0x35407a87d2803b 0xc64ee8623003a 0x227c0ec8d0d02e5) (w 0x8405d86d11282 0x1194054803108d6 0x29e431a801d02ea 0x644ee86230c22))) (q (q (w 0x11ac1974031801a 0x124428989e6807b 0x126423580211856 0x10bc46584cf164e) (w 0x18d44ed803111be 0x5d40068a7903de 0xac00c801d007a 0x6600c801d0342)) (q (w 0xc0a00eca9312f9 0x10bc53b402184ea 0xa94303403192fa 0x82035c83103e2) (w 0xf9c15b822704aa 0x864ee86230516 0x1c610382511135 0xf9c01082ff1255)))) (q (q (q (w 0xac29389ad0516 0x7643e887830afa 0x184403884890d32 0x1f543e9801913ba) (w 0x2a4c2c84071801a 0xacc25280710ae6 0x1a92038c019001a 0x131464289ed03ee)) (q (w 0x58c1f3407589ba 0xe6c02f40778c02 0x250c217807680f7 0x1c426e80750952) (w 0xac00682b30f9e 0x11a440a40718032 0x8fc5e485050242 0x7640eb875705ea))) (q (q (w 0x1e1c14583e70362 0x188c53c86351392 0x25c413e808913ba 0x129403580710912) (w 0x1c600c800d0566 0x1dc1f383670e21 0x12a44a1842f0f42 0xacc03884dd00ea)) (q (w 0x1c600c802b001a 0x250c65a81cf13d1 0xacc03d802709ba 0xf9c127839080f7) (w 0x1c6015801900e2 0x1c406a8ad917c6 0x125407e803c80fb 0x1ac01ec07100fa))))) (q (q (q (q (w 0x6400682b3094a 0x250c2248060801b 0x1c400684dd007a 0x3ea006c02b0032) (w 0x19c44ee862300b6 0x12a459240198cfe 0xf63c387468057 0x295a02dca370e3d)) (q (w 0x2a8c02a4061892a 0x40144071801a 0x18203ec0710626 0x186038807d0626) (w 0x1e8449e83610dfd 0x29e4000877d0e42 0x1d04192872080e3 0x18d43b383cf00e2))) (q (q (w 0x184051800114f2 0xedc17440718002 0x29e43e28bb30d8a 0x1ee4235803c80fb) (w 0x18d43d7806100fa 0x1c4189800d14f2 0x1843648a56807b 0x3401e8aa302ea)) (q (w 0x1860068ae0807b 0x1c600682650f5d 0xea03eca1306a5 0x29c17a82f705be) (w 0x199412d88851572 0x1f43bc87750ede 0x24d44c8836b095e 0x51c6b881ef0c12)))) (q (q (q (w 0xf418a80830f32 0xee39184a70676 0x4dc2eb8a931295 0xb3401d858f104a) (w 0x22a03ec03d062a 0x1441c08c3d063e 0x1cec0688d6e8103 0x163c3bc88190d16)) (q (w 0x2041cd81470e46 0x1f401e83150106 0x2142518b24810b 0x25203ec03d00fa) (w 0x212c0df82f3110a 0xafc07485210e8a 0x17fc49c894b06b2 0xb341e484491286))) (q (q (w 0xf403e83150106 0x1f401e80230076 0x8c5228dbb0047 0x54c41e4023807a) (w 0x1fc2c7882f106e 0x7bc4ee89db0c22 0x1c8c011803d0afa 0xbd417b81168077)) (q (w 0x221410681570a6e 0x1a040d7865104b6 0x269c0c586dd0f0a 0xf4041800d00a2) (w 0x13ec2e3407d894a 0x20c4138858f1a9e 0xf403e8723094a 0xa401d8023062a)))))) (q (q (q (q (q (w 0xae015803c8077 0x55c27d80510315 0xac391858f107a 0x344ee861100fe) (w 0x8c01d803d0106 0xfe42844023862a 0x6f42af402b8522 0x20c028802b037e)) (q (w 0x8c014402b8ae6 0xf45228dbb0047 0xf40aa80238046 0xf401880228077) (w 0x10bc49388228063 0xf400e802280fb 0x1e540a98820803b 0x276c03e801d103e))) (q (q (w 0xec293857d03de 0xc401e802312fa 0x130c16185ea803b 0x13740d384a90126) (w 0xf400e897d172e 0xa6200ec023062a 0x25f4015803b06ae 0x74011803d062a)) (q (w 0x7601e802314e6 0xf400e8a451b76 0x342c782aa803b 0xf2015c01d0047) (w 0x794252403182aa 0x16408a806b0932 0x323c3d7803d072a 0xac018800d0f7e)))) (q (q (q (w 0x74570801d0626 0x3043b2401d801a 0xa2015c01d001a 0x8c015801d0072) (w 0x1e402d402383aa 0x36ec011402b88fa 0xc424a80228063 0x340118aa30626)) (q (w 0xc649387708047 0xe6000846b008d 0x1d9c01c8abf0e81 0x302000c6550002) (w 0xae40114039803a 0x3643d9403b888a 0xf600e800d0f5e 0xec03c846b0d35))) (q (q (w 0x1a433f8923007a 0x11940008039003a 0x29844da403b8072 0x248c00e8613019a) (w 0xf8a01ec0010cfe 0xac23e845d14c2 0xf433f892300f2 0x433f8923046e)) (q (w 0xec0a38039003a 0x8b40a987768057 0x1d9c2be80230a4e 0x276c3ba87730ec2) (w 0x17c01cc4a703de 0xee000802b003a 0xe601580390001 0x40118ccf0a69))))) (q (q (q (q (w 0x1dd43b584710dfe 0xec2788659028e 0x3a01dc01d0056 0xac01d87710072) (w 0x296a01cc0010046 0xe401185350326 0x296a015c02b0002 0x137429a894306ba)) (q (w 0x5d40e98dba8073 0x601180010056 0x343e280ef0f71 0x1d1c19287268057) (w 0x29e431a802b004a 0xc4c000800d0f5e 0xef437040258002 0x1ee43d987c50e0a))) (q (q (w 0x94189801d001a 0xc4c03840258002 0x3457080250002 0x8a41b740258002) (w 0x30ac06184ff071e 0x8b44db87bf191e 0x18d44e988390f3a 0x149c2538a7909e2)) (q (w 0x1dfc3d780610afa 0x8c01280010f76 0x137414b402b801a 0x45401180250056) (w 0xae0008313001a 0x1ba01dcabf0f5d 0x147409385d70f4a 0x8c0068aa30a4e)))) (q (q (q (w 0x7c201ec0250056 0x1264418884b054e 0x9410a83690a26 0x1ecc3df83730056) (w 0xf4647800d003a 0x343dc84690f6e 0x1d1c551803a803b 0x3a006c00d003a)) (q (w 0x8c012800d0056 0xb64000c0010626 0x761468000801b 0x2011c3050001) (w 0x1abc00040258432 0xee09f80008057 0x201ec13d0001 0xc24000404785e2))) (q (q (w 0x186187800080b7 0x2034c3110001 0xbbc000406b85da 0x1c6175800080df) (w 0x203ec2930001 0x1ff40004083860e 0x22657e8000810b 0x2045c67d0001)) (q (w 0x246c00040919166 0x25609780008127 0x204dc7930001 0x221c00040a197fe) (w 0x29e47180008147 0xa0a000c0f30001 0x3402140a9801a 0x2ee006861a8087)))))))) (q (q (q (q (q (w 0x1552006c00d0041 0x35c05680af136e 0x33c0a687b28043 0x2be381877c815b) (w 0x248c0ae80170bd9 0xfe40a440178cfe 0xf401d81c4817f 0xadc64a84548077)) (q (w 0xa2060c48911ce 0x336465a40c38282 0x10c0ae40c98ef2 0x2e439b40438826) (w 0x1dd2066caa30302 0x240447380cd0172 0x29e427884890c6a 0x125442d40b99546))) (q (q (w 0x6240c087371a8e 0x1dd4506877c819b 0x239c06480b9019a 0x2a8c27884891116) (w 0x11a05cc0c301aa 0x32d401340c384e2 0x1944708c3d0f32 0x122449188e70086)) (q (w 0x1de43d180b90cfe 0x163c66c88370f82 0xbfc07640b989de 0xa2c12a802101ba) (w 0x9e400683e70b2e 0x20f40f782c91322 0x1f0441b8cd90172 0x163c3d1882f0ef2)))) (q (q (q (w 0x21d205cc655001b 0x129c4df851d00e2 0x328420940718172 0x76438182430193) (w 0x9fc22d40cd9956 0x20b45e480d1856e 0xed43c440d98f3e 0xcc4256836b04f2)) (q (w 0x126c164821b06d2 0x226c032807901b2 0x370c27889010c1a 0x3b206cc48911ce) (w 0x37412a821b095a 0x104c37a80430042 0x370c4b8867f1246 0x10e0d9848911ce))) (q (q (w 0x10c06dc24107cd 0x93206cc0d90087 0x2f2406e80ed08b6 0x1c0c0f482bb04fe) (w 0x20ec41a8ca7056e 0x370c06c879b1056 0x13c44808235019a 0x21d2066c48911ce)) (q (w 0x18d45248513011a 0x8fc43440e394f2 0x1854054855081cb 0x7c07680030ad2) (w 0x18d412084130042 0x1dfc244897114f2 0x135425f87bf041e 0x27743dd80e50976))))) (q (q (q (q (w 0x1ef4278888b136e 0x1f143df80e310d2 0x2a64ee80cd0f7a 0xadc17982030185) (w 0x1ddc14581d901c6 0x239c05487750eca 0x1c605c80710912 0x1c5c63b8bf50ff1)) (q (w 0x1e2424987008187 0x292425682790a26 0x93c0618d470592 0x183444d807900ce) (w 0x24040ec804303b2 0x1cda021c4f11116 0x1c545fa87f70b12 0x8d40218ca70456))) (q (q (w 0xe9404b404393ba 0x29241b481db071e 0x19e2788901049a 0xb2426d83370401) (w 0x9541288067047e 0x1e41f380ab013a 0x1efc02c84c112ba 0x1dfc3de8115136e)) (q (w 0x222c2be85270086 0x8d44b9404389e2 0x1c42be816f0086 0x23402340438172) (w 0xaea02ccc790ec6 0x370c3818bc308de 0x122447387f50f12 0x972033c06d00f2)))) (q (q (w 0x10c06a8aa301c2 0x352038c043016e 0x12244738aa3023e 0x10e02180710eea) (w 0x1c603f8833084d 0x14da046cc39106d 0x2404124409783b2 0x147404440ab89e2)) (q (w 0x113a044c00d0086 0x256459c856507b2 0x8c4df851d1a26 0x72425380891076) (w 0x44c00d0086 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955824672880),(1,1805962143481282566),(4,98967590600839),(6,8855473083361042260000),(7,136905372737650),(8,14161666199),(9,1761313),(10,71288207874337423652311625941165195274),(11,17594266632199),(12,8522940745993075220505),(13,2332729671694228797331117286088726),(14,12148170866),(16,916146359717950851494646571027),(17,1548469),(18,15771984011),(19,14362787926),(20,131951998795806),(21,98415552807026),(22,132506923622545),(23,1058472920454586482),(24,1008893183855427614),(25,1441283837858234400),(26,1085496717242646642),(28,9187564043221750136862),(29,120408671215750),(30,14698111123),(31,72846488553396638080229408),(32,1116979575516299294),(33,8486322028005226135667),(35,103366039781530),(37,942113),(38,1058472916629209118),(39,986406528108871734),(40,14698537099),(41,129208120254578),(42,131953609588768),(43,129207784136843),(44,11806726949676315263008),(45,1548445),(47,136903627751538),(48,183),(51,510067870434618871616544956431),(52,159),(53,1466539),(55,1400987),(56,411102310176438425179683363511296392839174),(58,1121528813870399670),(59,9187564043217656283168),(61,93700938584176979836592159),(62,12013690994),(63,20268843043),(64,8671010166567827914886),(65,1548461),(66,136904365744242),(67,616566683378365428064432947230),(68,581901338414083066621649010720),(69,129207314825355),(70,1441283837589766176),(71,129754990026866),(72,136903292002418),(73,15168086130),(74,124805107114118),(75,56628540211242),(76,8892127875780610080924),(77,15235260584),(78,58830448975883),(79,69823546725036851175825522),(80,15772434605),(81,124259243548786),(83,134155116634226),(84,5030634339535196587915228756574239),(85,3221569550),(86,510086305889447334345898663959),(87,1116979572227964958),(89,9186992021193794117664),(90,916177787583101432530488442964),(93,282280554353289553171869614098),(94,14363025563),(95,986392234189545586),(96,126454440845362),(98,202317723697256),(100,8485961671307103035406),(104,1002825127815177012255035482127),(105,1288047087694594065),(106,704545),(108,4746653354682930161633691783397407),(109,2885943311),(111,1040430481513177223),(114,238047153414176),(118,32342455257716895141478406),(127,1117010365935706142),(129,571994494771501847447356047391),(132,1117005963258945614),(133,50033080918045),(134,3691298838),(135,119861197521010),(137,132506655138007),(138,119309226369078),(145,1121525514999611506),(152,12987588814961758142576),(153,901329760518984575620118863948),(154,123709555400911),(160,1117024661197291551),(162,1288047087694594070),(165,1288047087694561294),(168,136901077311602),(170,136905372819663),(174,1288047087694594062),(180,175929444081696),(182,8523413693780991590534),(183,16175161376),(189,1013409975407730711),(191,1058466323385409650),(193,1787947744971800582),(200,1080977162414317583),(202,1017933926738837618),(205,1823976541990764550),(214,129208119771250),(219,69521130654046726954541086),(221,94018043199622),(223,124804368777350),(238,9150593985087860949081),(240,515045622238861879591110434838),(246,1085496167688233167),(247,416),(267,559612374037299512345994805362),(270,74962256289213461228683351),(282,1974445),(284,114363102060679),(302,6912663574),(305,1657386792527863825),(307,20267163662),(310,3209981187697836023822),(311,1950106471098531871),(316,284758551601791832739608313890),(323,1080987069696376910),(324,6509953049),(325,491552),(336,1080963973643952151),(346,1693419988130340967),(356,517972787932479526),(357,127008090284239),(371,247724370334834713),(389,1540279456911376406),(400,21475229728),(410,1053969321498902735),(422,1085494518420791410),(423,118211392708743),(433,391843406298734606),(436,58830449360938),(440,2914833282518483197974),(442,1117005963795742752),(445,12175256455500821782538),(461,136904701567183),(464,8671010164368804855922),(467,1008923978100318286),(468,3800466176182080233497),(471,175938035605536),(483,129206173802666),(499,393248),(503,124258908258418),(505,120410953375858),(507,118211661160562),(509,31133529438102815655477258),(516,9150666050928169631776),(521,17594266599438),(523,216190376380383246),(524,2029367045683685801998),(533,1121515068900687986),(552,3357699275819103510550),(553,9150666024533581103135),(554,3691397142),(555,47832447205401),(559,1085497266461221009),(567,14351814606019314769930),(575,569517102317950776764293971982),(580,420),(582,8671010155020405497970),(583,8523328107241766830103),(586,15100788769),(592,10551929453568162258970),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(608,43432857034778),(632,424),(644,136903291977842),(646,47832447057951),(664,1657439569421631536),(671,1058472919313989746),(681,1396146124343132175),(685,124808731189362),(687,134155586650226),(697,16712114290),(706,206716307144792),(707,206716307046488),(709,16175161393),(711,925728),(715,1080990366620844054),(725,508960090113040416),(727,10604380193),(745,1058470171944542378),(753,3383583),(758,17594266632214),(767,136903694680178),(771,16711614578),(774,56628540162062),(776,3547439),(785,3547447),(810,1294369),(820,3383639),(824,3514711),(826,74962256289213459618463774),(831,428),(843,544983388365463574),(847,1116979575516766238),(859,986406529451376754),(868,132506252337312),(873,554660008236435892330417979528),(874,1585333595798167584),(882,98416425255046),(897,8120565792),(945,98968060395688),(972,1121516168412782707),(980,136354475982937),(1004,53332152672281),(1027,127243907139973097386860582),(1031,981902929823907954),(1052,335904),(1064,124256962101362),(1069,9150621011627119288416),(1077,2080555025),(1078,3449209),(1083,3383599),(1089,8121098272),(1093,3481959),(1098,119310904770702),(1099,10551974489564368805902),(1100,3547423),(1112,8634116677871190278351),(1117,113648177664750485859344414),(1126,132506923630800),(1130,74962256289203559919632416),(1135,132506252411040),(1136,1080977170870697999),(1138,120410952876146),(1139,3449143),(1143,1540347076943732758),(1152,3481903),(1153,62124957368334),(1156,136904298463377),(1157,117659959279639),(1158,3383607),(1164,1053962173532463302),(1166,1288072926284996630),(1169,3514655),(1180,136903694557298),(1186,9150620967646654177296),(1187,1121525515335155826),(1189,1121515066552057970),(1194,16712081633),(1197,1116979574979878942),(1198,43432857034774),(1201,16175169712),(1205,3481969),(1208,3449203),(1209,1085462078800461854),(1212,8671010166567827783815),(1214,136905372664015),(1217,529900603209179365515033051150),(1218,127008760782983),(1219,127008090284182),(1223,132506654736529),(1228,1040455773166624883),(1241,1040455772025569414),(1242,113260302041103),(1243,8634112154473641828406),(1247,132506923581610),(1250,1035951071812124711),(1257,3481963),(1258,1040449725315334286),(1261,3416427),(1262,432),(1265,132505044304014),(1272,16107307057),(1276,14430126230),(1277,29922832695026112912244742),(1280,114363102093451),(1290,136350046027809),(1296,1058473471284396146),(1301,819734300642762767),(1331,544997684231733280),(1340,413),(1348,945853786403782744),(1355,8892393607397393498144),(1365,85214298890262),(1367,132506923573417),(1369,66526963752992),(1373,1085496717980942542),(1378,7969961829223347151006),(1380,118211594018951),(1393,16175169735),(1407,15503999142),(1411,132506923491538),(1412,16175161561),(1426,136904701657295),(1438,1121516168547033234),(1441,927841589400092687),(1465,16712106168),(1498,1116992769119412278),(1502,968387732626915470),(1503,968387729405624455),(1508,1819509228529131554),(1510,117659958239255),(1523,15638126742),(1524,132506923434160),(1548,7969961829223346978962),(1556,819734299099193360),(1558,1121528812326559913),(1564,21475762208),(1574,819742004003135622),(1579,124806650757288),(1594,98967590600728),(1598,1035941176207327271),(1617,1035858153482477591),(1621,1117019163639873575),(1638,175929980878865),(1644,1080990366620844071),(1673,16175161520),(1678,1080990366620327975),(1720,129207784562827),(1738,554660008236435886282902691976),(1757,15033679905),(1761,1396179110094872614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x344c101824f012d 0x342538089137e 0x2d0c57189e28113 0x80c127824900ca) (w 0x24044df851d1a26 0x34253808909e2 0x32412180d08113 0x10c14d83e71792)) (q (w 0x20ac3cd848911ce 0x9c415b40b78eea 0x239c04b8203008e 0x25e01181d90912) (w 0x9e413f801f01d9 0x1ddc16482b70576 0x95406c87610ee6 0xa6c05b81d9012e))) (q (q (w 0x22424488e70086 0x81c01083fa812f 0x2ac1258413041e 0x12244b884f11202) (w 0x13fc07282c88157 0xec41d9836b0662 0x1945a18a2b07a6 0x274c4ee829b0156)) (q (w 0x1d943de87bb09e2 0x12fa055c7bf136e 0x2740cd83fb003e 0x248c209815d0042) (w 0x25c4278888b0cfe 0x9e425f40218912 0x2f2401082430482 0x26dc3df80ab04a2)))) (q (q (q (w 0x1dfc3dd87bd0eca 0x224278888b012e 0x12c021829b001a 0x129c03789be801b) (w 0x174c5df81ba8043 0x129c02b8799007a 0x96c0b48070807b 0x114c1458dc31106)) (q (w 0x5c04681d9007a 0x13c44808a790c6a 0x35c063848911ce 0x1942f680e1004e) (w 0x8433f892302ba 0x33c396800d020a 0x3408284c10bda 0x30e41d78778802f))) (q (q (w 0x5e00b8a790c6a 0x5c006802100a9 0x8613c82c8802f 0x33c39b81d901b1) (w 0x8201ec1050bda 0x66a021c1d901b6 0xadc15d827f003e 0x370c021824b1792)) (q (w 0x83c4ee86230c22 0x1ddc0ec82c90042 0xf43ba87610ee6 0xea00fc017001a) (w 0xecc1d8838b068a 0x25f41e980a91402 0x1c1408a858f0f82 0x19426087b301a6))))) (q (q (q (q (w 0x2264006810502ba 0x7c3b2801713ba 0x275461c87fa801b 0x17b425080c7004e) (w 0x29e431a807900ca 0x114200bc9dd1132 0xe3c1da837b0662 0x276c1b484f906d6)) (q (w 0x14c40f0401f83de 0x1152010ca790d7e 0x193c00f89fb04ea 0x1cc03680650306) (w 0x744122815900f2 0x7c0588454803f 0x90c12280210a2e 0x2774308807f021a))) (q (q (w 0x2c94229401f82b2 0x12a44cc8027003e 0x644019800d002e 0x123a00bca790c6a) (w 0x277444c85ed0942 0x19c1218702803f 0xc82010c0790ffe 0x8400f81590aa6)) (q (w 0x18d4311801700ea 0x12a40068a7913ba 0x26140b6401780ca 0x18d461c873a803f) (w 0x8620980cf14f2 0x1144fd829b00b1 0x258c28984f909fa 0x73c11f84c509c2)))) (q (q (q (w 0x9441278105046a 0x4cc05a403384aa 0xcb43fa86b50cc6 0xc4fd84b10656) (w 0x370c10780ed08de 0x94412a8033049a 0x12a4010852707ce 0x25c43118a790c6a)) (q (w 0x35c0f789db0912 0x574308826701ba 0x104c07089dd1132 0xc00f89d48007) (w 0x33c07080270e72 0x5c2548413018e 0x5e0148003801a 0x3334127898f0dfd))) (q (q (w 0x8d403a8973015e 0x18d4254800d002e 0x2f32001c00314f2 0x104c0638115130e) (w 0xc00bc765001a 0xcd436a87b8803f 0x12a403a83d30f8a 0x29e434187651456)) (q (w 0x7c5a182cb004e 0x1540018115001a 0x7e0b780038006 0x25e404040338052) (w 0xf62c584168077 0x8600f80210065 0x2382021c363004d 0x7e00f80210b1e)))))) (q (q (q (q (q (w 0x3841ca84b30035 0xec2c788190f46 0x9c0aa804300ca 0xcc00680030736) (w 0x504019401b803e 0x6e001816f0036 0xb43e04017802e 0x1d9400b8a2b0b1e)) (q (w 0xe00680030036 0xa006c503008d 0x5e6dd800380c2 0x5a00dc507008d) (w 0xe0348003092a 0x11a00bcc7d0575 0x22c1c3855b078e 0x7e05381bf004a))) (q (q (w 0x11b402d800d0b3d 0x15cc091801f0056 0x124052400d8006 0x24e40fe835d1b2a) (w 0x2445b982d102a2 0x17c006800b07fa 0xc2b98123003e 0x1ee405987c08017)) (q (w 0x17403284191306 0x140c02382710056 0x16c2cf814f0a02 0x48c04385730356) (w 0xc02f8dbb1216 0x27c420b400b8016 0xc6dd8087136a 0x1a0c61c8130801b)))) (q (q (q (w 0x2540a285e30c6a 0x48c043800b020a 0x17c4858dbb001a 0x156c023400b8006) (w 0x167c280850308c6 0xd74369401f8ae6 0x26c4a5806302a2 0x7c011808300b6)) (q (w 0x160028003006e 0x11fc3dc83a90e4d 0x10bc14380790832 0x15cc5b982d11272) (w 0x36ec013890b010e 0xc28482710122 0x7e001894700be 0x7c1fe8aab0009))) (q (q (w 0x242c006800b000e 0x36ec043812300be 0x2f402340058006 0x167c00e80910a06) (w 0x17fc49c809b05a2 0x12003c1230ae6 0x18402f80071612 0x17c00384490006)) (q (w 0x6a002c00300c2 0x3dc37280a3017e 0xfcc35b88e50116 0xc08740078006) (w 0x1022003c0070017 0x14003800d805e 0x2a003c0031b76 0xc62689f907e6))))) (q (q (q (q (w 0x14001800d000e 0x2d0c0a540079b76 0xc2c339889904de 0x6b44d981cf0662) (w 0x9c00184a3009a 0x1f0466c826c8017 0x16ac3bc800d91c2 0x6e6dd821d11aa)) (q (w 0x1b7c48e85870ffd 0xc2c33986691132 0x288429f84cf0662 0x24c050800903c6) (w 0x6c251804d0016 0x1c013890b0f52 0x1e6dd80050006 0xf2004c0030069))) (q (q (w 0x1f643f9400b80f2 0x1ea4018800b0e5a 0x1c00480271216 0x14a003c0051b76) (w 0x119408740098006 0x105a005c0070006 0x2ed403c83711a3a 0x5a00dc95b0212)) (q (w 0x105c4868b4300f2 0x7661c825b0c6a 0x299c3be400d801a 0x6c00687790eea) (w 0x11ac04c8c56801b 0x26c4b188df011e 0x14745578abb1612 0x242c24a800d08ca)))) (q (q (q (w 0x1c004800b004e 0x16aa002c0050006 0x12003c7710d3e 0x33c12e400580c2) (w 0x2639687b30fee 0x13c3a3810b0f6d 0x163c000400b88d6 0x23941a6400d8006)) (q (w 0xc006895d018e 0x1fcc02f83748037 0x1eca00dc0030036 0x9c485895d0a1a) (w 0x6e6dd801b003f 0x7600e8ca31205 0x1834060829d01d9 0x1ce463a81e90516))) (q (q (w 0x33c06e87350e6e 0x411a895d01ae 0x6c2528093003a 0x36ec03c8003000a) (w 0x1edc0568412800b 0x1439387b9009e 0x246dd800300f2 0x242c4ae40058036)) (q (w 0x243403680148013 0xe9c00b826d0c42 0x1e2439687b318fa 0x9c48580090fea) (w 0x166dd801b000a 0x2600180390081 0x2404380070001 0x1dc43b58dbb0006))))))) (q (q (q (q (q (w 0x94405d4007800a 0x20e414582890182 0x1dd40ec810d0196 0x1d846dd8003000e) (w 0x1c843b287710ee6 0x2acc4b94007800a 0x9c2c78779046a 0x36ec0028771000e)) (q (w 0x2c0bd895c800b 0x9743fb40078006 0x5ec2c780010226 0x1400180070f66) (w 0x1e0028495003e 0x76405d80cb0575 0x94408987750182 0xf9c14586230ef2))) (q (q (w 0xc4ee88390b1e 0x1d9439087730ec2 0x3c00c877c8013 0x3c3be895b036e) (w 0x24013858f0ef2 0x1d94390876b0006 0x19c44778a888013 0x256c22b867f04e2)) (q (w 0x16bc4858909142a 0x240ba801301aa 0x1400387210eca 0x1603480610006) (w 0x2084414885b100d 0x1e00187b9138a 0x262c782a10b2d 0x441fb8b3d0855)))) (q (q (q (w 0x2b12005c00302fe 0x1840058509088e 0xad40ee400b8006 0x5fc236400f8b0a) (w 0x19440740138006 0x11c10185070492 0xc0bf801300b6 0x1cfc44b87c4802b)) (q (w 0x2ef445d800f00ca 0xfbc1a085650022 0xc03083a10abe 0x34c6148144801f) (w 0x41404a834f0cea 0x40078013002a 0x2c00180610742 0x3dc1ae8238801f))) (q (q (w 0x1842ad89f91832 0x312009c00300fa 0x144c1a78263128a 0x4c6b8850b0056) (w 0x21dc2f1800f00d6 0x18dc003886d0c6a 0xc8431c896b0742 0x412d80610016)) (q (w 0x4d2000c0050006 0x600280010886 0xd0c57f80df1365 0x18425188510142) (w 0x2401340078006 0x1d8c1a8848c8013 0x24c6b880a10056 0x1e00184a3000e))))) (q (q (q (q (w 0x1400380610011 0x445f340018002 0x261e588cd160e 0x93c3e28cab05cd) (w 0x2e28e8be9152e 0x14743b8803f0ef9 0xf4c3ec8710801f 0xf4c54b400b8016)) (q (w 0x21ac005873f0df6 0x9c28e87a9001e 0x11ac0d4400b9216 0x55400586c908be) (w 0x1c000851d0012 0x20a2000c00500c2 0xe6c0308103013e 0xb2c21780310006))) (q (q (w 0xb2c1ae80011162 0xb2c1ae8335000a 0xaa003c0050002 0xfcc0ca82171592) (w 0x28c1e581ed00a2 0xc0068007094a 0xa2003c001000a 0x1c01380550a1a)) (q (w 0xcc444a400980c2 0x19c40a5830b00ca 0x2e21786211246 0x2c03d80770f71) (w 0x2554013842f00c2 0xe4001800500c2 0x184003890b12fa 0x2e00280090006)))) (q (q (q (w 0x143439387d90f71 0x3fc3b2400d80c2 0x2c006c027001a 0xcd2005c061000e) (w 0x14000800b0792 0xb441e58c2c8017 0x1403080850c0e 0x2c25280090006)) (q (w 0x1c00640038002 0x1194004c0610006 0x1c9c34b87c48017 0x1c8434b877c801b) (w 0x2464198800d0a1a 0xc00483c90016 0x400380271216 0x1a432a800500c2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h100 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R (R Z2115 u97 97) u106 106),Z3500⟩,⟨Z331,Z1254,(R u63 Z2402 63),Z3756⟩,⟨(R Z588 u28 28),(R u32 Z1514 32),Z2732,Z3898⟩,⟨(R u32 Z783 32),Z1892,(R Z3092 u59 59),Z3984⟩⟩,⟨⟨⟨Z113,Z4135,Z113,Z113⟩,(R u18 Z1077 18),Z2211,Z3578⟩,⟨Z403,(R u18 Z1305 18),Z2513,Z3793⟩,⟨Z637,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u126 Z2788 126),(R Z3919 u76 76)⟩,⟨Z805,(R Z1979 u55 55),(R u63 Z3235 63),Z4008⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1132 23),Z2242,Z3632⟩,⟨Z460,Z1370,Z2623,Z3827⟩,⟨Z666,(R u100 Z1777 100),(R (R Z2909 u119 119) u128 128),Z3940⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,Z3328,Z4046⟩⟩,⟨⟨Z287,(R u32 Z1200 32),Z2320,Z3697⟩,⟨Z531,Z1464,Z2680,Z3860⟩,⟨(R Z749 u31 31),(R u100 (R u98 Z1838 98) 100),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨Z952,Z2070,Z3452,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u34 Z2131 34),Z3538⟩,⟨Z344,Z1265,(R Z2458 u46 46),Z3762⟩,⟨Z621,(R u126 Z1536 126),(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨(R u32 Z787 32),(R (R Z1900 u97 97) u102 102),Z3111,Z3993⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R Z2220 u123 123),Z3593⟩,⟨(R u1 Z411 1),(R u82 Z1323 82),(R (R Z2539 u97 97) u114 114),Z3801⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),Z2872,(R Z3924 u76 76)⟩,⟨(R (R Z824 u76 76) u96 96),Z1985,(R u63 (R u32 Z3271 32) 63),Z4012⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u100 Z2266 100),Z3642⟩,⟨Z513,(R u95 Z1384 95),(R Z2644 u123 123),Z3831⟩,⟨(R Z695 u46 46),(R u100 Z1781 100),Z2921,Z3945⟩,⟨(R u82 Z907 82),(R u100 Z2042 100),Z3339,Z4053⟩⟩,⟨⟨Z309,(R (R Z1229 u87 87) u96 96),(R u126 (R u110 Z2365 110) 126),Z3716⟩,⟨Z550,(R (R Z1473 u31 31) u61 61),Z2691,Z3868⟩,⟨(R u95 Z756 95),(R u100 Z1850 100),Z2969,Z3967⟩,⟨Z970,Z2080,Z3464,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4124,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,Z2185,Z3543⟩,⟨Z372,Z1277,(R u110 Z2472 110),Z3771⟩,⟨Z626,(R u127 (R u95 Z1595 95) 127),(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨(R u32 Z791 32),(R u34 Z1912 34),(R (R Z3120 u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),Z2224,Z3602⟩,⟨(R u1 Z423 1),Z1337,(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z651,Z1746,(R Z2883 u55 55),(R Z3930 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),Z3317,Z4036⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R u23 Z1184 23) 32),Z2294,Z3668⟩,⟨Z519,(R (R Z1441 u76 76) u96 96),Z2652,Z3837⟩,⟨(R u110 Z715 110),Z1791,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R u23 Z922 23),Z2046,Z3384,Z4057⟩⟩,⟨⟨(R u23 Z316 23),Z1235,(R u63 Z2388 63),Z3722⟩,⟨Z556,(R Z1498 u125 125),Z2707,Z3882⟩,⟨(R u95 Z767 95),Z1860,(R Z2991 u62 62),Z3972⟩,⟨(R u18 Z983 18),Z2089,Z3471,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4129,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,(R Z2195 u59 59),Z3572⟩,⟨Z393,Z1286,Z2488,Z3787⟩,⟨Z631,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2763,Z3914⟩,⟨Z795,Z1962,(R u126 (R u110 Z3220 110) 126),Z4003⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4155,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1115 82),Z2233,Z3617⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z659,Z1766,Z2904,(R Z3935 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2013,Z3323,Z4041⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R u23 Z1190 23) 32),(R Z2302 u61 61),Z3684⟩,⟨Z525,Z1447,(R Z2670 u36 36),Z3847⟩,⟨Z735,(R u100 (R u98 Z1828 98) 100),Z2947,Z3956⟩,⟨(R u23 Z935 23),(R u100 Z2056 100),Z3428,Z4062⟩⟩,⟨⟨(R u23 Z320 23),Z1245,(R u63 Z2396 63),Z3737⟩,⟨(R Z560 u76 76),(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨Z779,Z1872,(R u126 Z3004 126),Z3977⟩,⟨(R u82 Z1000 82),Z2109,Z3491,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4115,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R Z2116 u97 97),Z3519⟩,⟨Z333,Z1256,Z2435,Z3758⟩,⟨(R Z590 u28 28),(R Z1525 u62 62),Z2733,Z3899⟩,⟨Z784,Z1893,(R (R Z3093 u28 28) u59 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z404,(R u18 Z1306 18),Z2525,Z3794⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),(R u126 Z2794 126),(R Z3920 u76 76)⟩,⟨Z807,(R Z1982 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4009⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1135 23),(R u100 Z2254 100),Z3635⟩,⟨Z472,(R u95 Z1372 95),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z671,(R u100 Z1778 100),(R (R Z2910 u119 119) u128 128),Z3941⟩,⟨(R u82 Z901 82),Z2031,Z3333,Z4047⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u32 Z1202 32),(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z532,(R (R Z1469 u31 31) u61 61),(R u100 Z2681 100),Z3861⟩,⟨(R Z750 u31 31),(R u100 (R u98 Z1839 98) 100),(R (R Z2964 u123 123) u125 125),Z3962⟩,⟨Z953,Z2074,Z3460,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1037 23),Z2170,Z3539⟩,⟨(R Z347 u87 87),Z1267,(R Z2459 u46 46),Z3763⟩,⟨Z622,(R u126 Z1545 126),(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨Z788,(R (R Z1903 u97 97) u102 102),Z3112,Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4141,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z646,(R u34 Z1724 34),Z2878,(R Z3926 u76 76)⟩,⟨(R (R Z826 u76 76) u96 96),Z1997,(R u63 Z3272 63),Z4013⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2276,Z3644⟩,⟨Z515,(R Z1391 u123 123),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R u110 Z701 110),(R u100 Z1782 100),Z2922,Z3947⟩,⟨(R u82 Z910 82),(R u100 Z2043 100),Z3341,Z4054⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z1230 u87 87) u96 96),(R u126 (R u110 Z2371 110) 126),Z3718⟩,⟨Z551,(R u95 Z1475 95),(R u100 Z2692 100),Z3875⟩,⟨(R u95 Z758 95),Z1852,Z2975,Z3969⟩,⟨(R u18 Z971 18),Z2083,Z3465,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,Z1048,(R Z2191 u59 59),Z3553⟩,⟨Z378,Z1280,(R u110 Z2474 110),Z3773⟩,⟨Z627,(R u127 (R u95 Z1598 95) 127),Z2753,Z3910⟩,⟨Z792,(R u34 Z1917 34),(R Z3121 u123 123),Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2226,Z3613⟩,⟨(R u1 Z424 1),Z1341,Z2594,Z3809⟩,⟨Z652,Z1763,(R Z2884 u55 55),(R Z3931 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),Z3318,Z4038⟩⟩,⟨⟨(R u65 Z232 65),(R u23 Z1186 23),(R (R Z2297 u46 46) u61 61),Z3670⟩,⟨Z520,(R (R Z1443 u76 76) u96 96),Z2654,Z3839⟩,⟨Z718,Z1792,(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R u23 Z924 23),Z2047,Z3397,Z4059⟩⟩,⟨⟨(R u23 Z317 23),Z1236,(R u63 Z2390 63),Z3724⟩,⟨Z557,Z1500,Z2710,Z3883⟩,⟨(R Z772 u111 111),Z1866,(R u126 Z2992 126),Z3973⟩,⟨(R u18 Z986 18),Z2102,Z3473,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1070 u87 87),(R Z2196 u59 59),Z3574⟩,⟨Z400,Z1288,Z2499,Z3789⟩,⟨Z632,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2779 u62 62),Z3915⟩,⟨(R u32 Z796 32),Z1965,(R u126 (R u110 Z3222 110) 126),Z4005⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R u82 Z1121 82),Z2235,Z3618⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z660,(R Z1768 u36 36),(R (R Z2906 u119 119) u128 128),(R Z3936 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,Z3324,Z4042⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u23 Z1191 23) 32),(R u110 Z2307 110),Z3686⟩,⟨Z528,Z1452,(R Z2673 u36 36),Z3849⟩,⟨Z746,(R u100 (R u98 Z1829 98) 100),Z2958,Z3957⟩,⟨(R u23 Z936 23),Z2057,Z3437,Z4063⟩⟩,⟨⟨Z322,Z1247,(R u63 Z2398 63),Z3738⟩,⟨(R Z561 u76 76),Z1506,(R Z2723 u55 55),(R Z3895 u76 76)⟩,⟨(R u32 Z780 32),Z1874,(R (R Z3015 u106 106) u114 114),Z3978⟩,⟨(R u82 Z1007 82),(R (R Z2111 u97 97) u106 106),Z3493,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1025 23),(R u34 Z2119 34),Z3524⟩,⟨Z335,Z1259,Z2453,Z3760⟩,⟨Z618,(R u126 Z1533 126),Z2736,Z3901⟩,⟨(R u32 Z785 32),Z1894,(R (R Z3094 u28 28) u59 59),Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R Z2218 u111 111),Z3589⟩,⟨Z405,(R u82 Z1316 82),(R (R Z2537 u97 97) u114 114),Z3799⟩,⟨Z639,(R u34 (R u1 Z1666 1) 34),(R (R Z2802 u102 102) u114 114),(R Z3921 u76 76)⟩,⟨Z812,(R Z1983 u55 55),(R u63 Z3269 63),Z4010⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4163,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1141 23),Z2255,Z3639⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u95 Z1373 95),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z674,(R u100 Z1779 100),(R Z2911 u128 128),Z3942⟩,⟨(R u82 Z903 82),(R Z2033 u36 36),Z3335,Z4048⟩⟩,⟨⟨Z300,Z1224,(R u126 (R u110 Z2358 110) 126),Z3704⟩,⟨Z534,(R (R Z1470 u31 31) u61 61),Z2682,Z3864⟩,⟨(R u95 Z753 95),(R u100 (R u98 Z1840 98) 100),Z2965,Z3964⟩,⟨Z963,Z2076,Z3462,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1038 23),Z2174,Z3540⟩,⟨(R Z349 u87 87),Z1268,Z2460,Z3764⟩,⟨Z624,(R u126 Z1546 126),(R (R Z2750 u119 119) u125 125),Z3907⟩,⟨(R u32 Z789 32),(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨Z648,(R u34 Z1726 34),(R Z2880 u55 55),(R Z3928 u76 76)⟩,⟨(R (R Z829 u76 76) u96 96),(R (R Z2005 u111 111) u119 119),(R u63 (R u32 Z3273 32) 63),Z4014⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2289,Z3651⟩,⟨Z517,Z1424,(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u110 Z706 110),Z1789,Z2932,Z3949⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u100 Z2044 100),Z3349,Z4055⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1232 u87 87) u96 96),(R u110 (R (R Z2377 u102 102) u106 106) 110),Z3719⟩,⟨Z554,(R u95 Z1484 95),(R u100 Z2693 100),Z3880⟩,⟨(R u95 Z762 95),Z1854,Z2981,Z3970⟩,⟨(R u18 Z974 18),Z2086,Z3467,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4127,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,(R Z2193 u59 59),Z3559⟩,⟨Z384,Z1282,(R u110 Z2476 110),Z3774⟩,⟨Z628,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2756,Z3912⟩,⟨(R u32 Z793 32),Z1958,(R (R Z3122 u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R u82 Z1113 82),Z2229,Z3614⟩,⟨(R u1 Z426 1),(R (R Z1362 u28 28) u31 31),Z2598,Z3810⟩,⟨Z653,Z1764,Z2897,(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z3319,Z4039⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u23 Z1187 23) 32),(R (R Z2299 u46 46) u61 61),Z3680⟩,⟨Z522,(R (R Z1445 u76 76) u96 96),Z2656,Z3840⟩,⟨Z724,(R u100 (R u98 Z1826 98) 100),(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨Z926,(R u100 Z2054 100),Z3422,Z4060⟩⟩,⟨⟨Z318,Z1239,(R u63 Z2392 63),Z3733⟩,⟨Z558,(R u32 Z1501 32),Z2719,Z3884⟩,⟨Z777,Z1867,Z2995,Z3975⟩,⟨(R u82 Z997 82),Z2103,Z3488,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1071 u87 87),Z2198,Z3575⟩,⟨Z401,(R u18 Z1293 18),Z2511,Z3791⟩,⟨Z633,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u126 Z2781 126),Z3916⟩,⟨(R u32 Z797 32),Z1973,(R u126 (R u110 Z3223 110) 126),Z4006⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,Z2236,Z3619⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z663,(R Z1769 u36 36),(R (R Z2907 u119 119) u128 128),(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,Z3325,Z4044⟩⟩,⟨⟨Z244,(R u23 Z1192 23),(R u110 Z2309 110),Z3688⟩,⟨Z529,Z1453,Z2678,Z3854⟩,⟨(R Z747 u31 31),(R u100 (R u98 Z1836 98) 100),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨Z937,Z2064,Z3439,Z4079⟩⟩,⟨⟨Z328,Z1248,(R u63 Z2399 63),Z3739⟩,⟨(R Z562 u76 76),Z1508,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z781,Z1875,Z3071,Z3979⟩,⟨(R u82 Z1010 82),(R (R Z2112 u97 97) u106 106),Z3495,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1027 23),(R u34 Z2125 34),Z3536⟩,⟨Z341,Z1260,(R Z2456 u46 46),Z3761⟩,⟨Z620,(R u126 Z1535 126),Z2745,Z3902⟩,⟨Z786,Z1898,(R (R Z3096 u28 28) u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨Z406,(R u82 Z1319 82),(R (R Z2538 u97 97) u114 114),Z3800⟩,⟨Z640,(R u34 (R u1 Z1668 1) 34),Z2859,(R Z3923 u76 76)⟩,⟨Z818,(R Z1984 u55 55),(R u63 Z3270 63),Z4011⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u100 Z2257 100),Z3641⟩,⟨Z512,(R u95 Z1378 95),(R Z2643 u119 119),Z3830⟩,⟨(R Z694 u46 46),(R u100 Z1780 100),Z2912,Z3944⟩,⟨(R u82 Z906 82),(R Z2037 u36 36),Z3337,Z4051⟩⟩,⟨⟨(R u23 Z308 23),Z1227,(R u110 Z2359 110),Z3706⟩,⟨Z536,(R (R Z1471 u31 31) u61 61),(R u100 Z2690 100),Z3866⟩,⟨Z755,(R u100 (R u98 Z1841 98) 100),Z2968,Z3965⟩,⟨(R Z964 u87 87),Z2077,Z3463,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1039 23),Z2179,Z3542⟩,⟨Z353,Z1274,(R Z2461 u46 46),Z3765⟩,⟨Z625,(R u127 (R u95 Z1592 95) 127),(R Z2751 u125 125),Z3908⟩,⟨Z790,(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4145,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2223,Z3596⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z650,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z2881 u55 55),(R Z3929 u76 76)⟩,⟨Z830,(R Z2006 u111 111),(R u63 (R u32 Z3274 32) 63),Z4034⟩⟩,⟨⟨(R u65 Z227 65),Z1182,Z2291,Z3665⟩,⟨Z518,Z1429,Z2647,Z3835⟩,⟨(R u110 Z712 110),Z1790,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨Z917,Z2045,Z3382,Z4056⟩⟩,⟨⟨Z315,(R (R Z1233 u87 87) u96 96),(R u63 Z2385 63),Z3721⟩,⟨Z555,(R u95 Z1487 95),Z2700,Z3881⟩,⟨(R u95 Z764 95),Z1855,(R Z2990 u62 62),Z3971⟩,⟨(R u18 Z982 18),Z2088,Z3469,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,(R Z2194 u59 59),Z3560⟩,⟨Z387,Z1285,(R (R Z2486 u111 111) u128 128),Z3784⟩,⟨Z630,(R u32 Z1620 32),Z2757,Z3913⟩,⟨(R u32 Z794 32),Z1959,(R Z3123 u128 128),Z4000⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4154,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u82 Z1114 82),Z2230,Z3616⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2604,Z3813⟩,⟨Z657,Z1765,Z2898,(R Z3934 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3321,Z4040⟩⟩,⟨⟨(R u65 Z237 65),(R u23 Z1189 23),(R (R Z2300 u46 46) u61 61),Z3683⟩,⟨Z524,(R (R Z1446 u76 76) u96 96),Z2665,Z3841⟩,⟨Z726,(R u100 (R u98 Z1827 98) 100),Z2946,Z3955⟩,⟨(R u23 Z934 23),(R u100 Z2055 100),Z3424,Z4061⟩⟩,⟨⟨(R u23 Z319 23),Z1242,(R u63 Z2394 63),Z3735⟩,⟨(R Z559 u76 76),(R u32 Z1502 32),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z778,Z1868,(R u126 Z2998 126),Z3976⟩,⟨(R u82 Z998 82),Z2106,Z3489,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u87 87),Z2200,Z3577⟩,⟨Z402,(R u18 Z1297 18),Z2512,Z3792⟩,⟨Z634,(R u32 (R Z1630 u31 31) 32),Z2783,(R Z3918 u76 76)⟩,⟨Z799,Z1976,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4007⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1130 23),Z2239,Z3620⟩,⟨(R u65 Z452 65),(R u95 Z1368 95),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z664,(R Z1770 u36 36),(R Z2908 u119 119),(R Z3938 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,Z3327,Z4045⟩⟩,⟨⟨Z275,(R u32 Z1197 32),(R u110 Z2311 110),Z3691⟩,⟨Z530,Z1455,(R u100 Z2679 100),Z3858⟩,⟨(R Z748 u31 31),(R u100 (R u98 Z1837 98) 100),(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨Z941,Z2065,Z3445,Z4081⟩⟩,⟨⟨Z330,Z1251,(R u63 Z2401 63),Z3741⟩,⟨(R Z563 u76 76),(R u32 Z1512 32),(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨Z782,Z1877,Z3085,Z3983⟩,⟨(R u82 Z1011 82),(R (R Z2114 u97 97) u106 106),Z3496,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
