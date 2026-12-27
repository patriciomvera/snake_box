import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524477583) (lf 1630362445917274154) (lf 10200834072)) (node (lf 1204243) (lf 833265998702641304) (lf 70926621122649) (lf 16643981347)) (node (lf 120409073885339) (lf 14362927238) (lf 3359023) (lf 15369715802)) (node (lf 127005338443943) (lf 52233044189267) (lf 3424615) (lf 127005338443943))) (node (node (lf 9597689991) (lf 97318457409704) (lf 139104127639725) (lf 86871887822876)) (node (lf 1220629) (lf 102816351084699) (lf 139104597409980) (lf 138550143057966)) (node (lf 10478164998020038557708) (lf 6241755211) (lf 3440955) (lf 133056342933606)) (node (lf 15637749897) (lf 6376087631) (lf 3342701) (lf 15637749897))) (node (node (lf 5033385995) (lf 133603213631667) (lf 16309313747) (lf 10603487262)) (node (lf 47832446984211) (lf 8389107757) (lf 3350935) (lf 119859250413626)) (node (lf 319523) (lf 63228026183699) (lf 3342661) (lf 319523)) (node (lf 102816082649227) (lf 893029) (lf 3187075) (lf 102816082649227))) (node (node (lf 43431850270727) (lf 1499191) (lf 136905641074869) (lf 11678277678)) (node (lf 32437673631771) (lf 21475885104) (lf 3473695) (lf 827470)) (node (lf 1482925) (lf 16443416725) (lf 3473751) (lf 1482925)) (node (lf 12684992683) (lf 15504007335) (lf 10603446288) (lf 12684992683)))) (node (node (node (lf 1335431) (lf 96768768688270) (lf 129758144512202) (lf 102264782405656)) (node (lf 3422773267) (lf 1116994424494424216) (lf 1693423836756607064) (lf 100067235512366)) (node (lf 120407194820747) (lf 7047159881) (lf 3522863) (lf 136354072559706)) (node (lf 8486322021408760414342) (lf 12765570287955625000986) (lf 3211625) (lf 8486322021408760414342))) (node (node (lf 13355835527) (lf 63225878454323) (lf 1941681) (lf 100066027552796)) (node (lf 117110136348821) (lf 846779546229620890) (lf 25636634718) (lf 117659958689846)) (node (lf 17044242358287) (lf 52232104501263) (lf 3350935) (lf 136355146301546)) (node (lf 58827026571307) (lf 6375989279) (lf 3391859) (lf 58827026571307))) (node (node (lf 11476787339) (lf 8929061900174174208146) (lf 68727597867123) (lf 102265185058846)) (node (lf 118207768879251) (lf 139100906021045) (lf 3547567) (lf 128655343566906)) (node (lf 1368227) (lf 133605361361107) (lf 3408207) (lf 1368227)) (node (lf 6862972516324592599178) (lf 1941733) (lf 3416479) (lf 6862972516324592599178))) (node (node (lf 25840603750411) (lf 170427993604118) (lf 2040051) (lf 639011)) (node (lf 50029725442059) (lf 680003) (lf 3195173) (lf 16241279054)) (node (lf 1368103) (lf 52232775721031) (lf 3391835) (lf 1368103)) (node (lf 15906349229) (lf 66527500754985) (lf 12482723856) (lf 15906349229)))) (node (node (node (lf 89070240874630) (lf 3288719405) (lf 1941613) (lf 119856968712216)) (node (lf 10403094675) (lf 32439015923739) (lf 2072701) (lf 117659421818926)) (node (lf 6862900449933387776138) (lf 58829174317131) (lf 3359031) (lf 15704342629)) (node (lf 7046832169) (lf 14698561690) (lf 3391851) (lf 7046832169))) (node (node (lf 22541666230281) (lf 63225610002451) (lf 64329148424243) (lf 119857237147676)) (node (lf 30238247673875) (lf 4094124077) (lf 3162371) (lf 126456051843126)) (node (lf 1288081172555022350) (lf 12322848423038629232654) (lf 3473729) (lf 138555109113976)) (node (lf 58827831861259) (lf 106994141352965631956762658) (lf 3539315) (lf 58827831861259))) (node (node (lf 13624500363) (lf 12416622771) (lf 68727597867061) (lf 10604027934)) (node (lf 118208171532423) (lf 851282596235411612) (lf 3424537) (lf 639043)) (node (lf 368681) (lf 1089988771796639890) (lf 3539279) (lf 368681)) (node (lf 3288703019) (lf 57731273482279) (lf 3383707) (lf 3288703019))) (node (node (lf 43433863667727) (lf 12282388647) (lf 1990887) (lf 14630469667)) (node (lf 32437673615371) (lf 1867988) (lf 3326245) (lf 14362124374)) (node (lf 30239724199943) (lf 12617996332616565440534) (lf 3539291) (lf 30239724199943)) (node (lf 26941189316623) (lf 15638257833) (lf 827408) (lf 26941189316623)))) (node (node (node (lf 4764852231) (lf 3288670225) (lf 13429720636300764741676) (lf 128653061865496)) (node (lf 14161207443) (lf 1414162721943142426) (lf 14020102025498824900668) (lf 126455514972206)) (node (lf 51129237069837) (lf 58829174300683) (lf 3506487) (lf 16644874360)) (node (lf 15637749927) (lf 51133398229021) (lf 3539307) (lf 15637749927))) (node (node (lf 1812062219) (lf 102816619602099) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 30238247673863) (lf 68723570860061) (lf 3260675) (lf 138550679928886)) (node (lf 1302685) (lf 63227623530515) (lf 3195205) (lf 1302685)) (node (lf 102816082665643) (lf 1089999767986790562) (lf 3252619) (lf 102816082665643))) (node (node (lf 1171471) (lf 12685090997) (lf 139104664576181) (lf 133051511095326)) (node (lf 1261056275853262868) (lf 21475328048) (lf 3522845) (lf 15435874371)) (node (lf 1482915) (lf 7852433491) (lf 3342675) (lf 1482915)) (node (lf 7315267629) (lf 1612345298024710182) (lf 3506559) (lf 7315267629))) (node (node (lf 95667109314694) (lf 101717107875993) (lf 1892535) (lf 15436374118)) (node (lf 85232590957988797898440714) (lf 56630687948871) (lf 3162411) (lf 133055269191766)) (node (lf 88859811084653856798556166) (lf 66526426882073) (lf 3309923) (lf 88859811084653856798556166)) (node (lf 1360113478899384334) (lf 59930565173291) (lf 16643981328) (lf 1360113478899384334))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 1630361895557480490) (lf 10939990040)) (node (lf 1812127763) (lf 1116994424628740264) (lf 70926621024345) (lf 16644333688)) (node (lf 102815008776339) (lf 15436669062) (lf 3408175) (lf 126458467762266)) (node (lf 100617059360903) (lf 51133398278171) (lf 3457383) (lf 100617059360903))) (node (node (lf 11208302727) (lf 1466419) (lf 16980484269) (lf 10469269532)) (node (lf 15944596496403) (lf 103366643826858) (lf 16980541628) (lf 102266795671606)) (node (lf 12684861595) (lf 7315497035) (lf 3506491) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 6376087583) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 5033517067) (lf 133603213598867) (lf 16309313715) (lf 10940039198)) (node (lf 30238650327047) (lf 8389107741) (lf 3449251) (lf 12483076154)) (node (lf 352291) (lf 102157552558725185994768402) (lf 3211591) (lf 352291)) (node (lf 129205167055019) (lf 958565) (lf 3219847) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 30239992635415) (lf 139104664330421) (lf 12214255651)) (node (lf 50029859676187) (lf 175930450870320) (lf 3490079) (lf 1876046)) (node (lf 1876141) (lf 134154714497172) (lf 3490135) (lf 1876141)) (node (lf 15906218155) (lf 1044962122311188646) (lf 286736) (lf 15906218155)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 129758144512170) (lf 10201096216)) (node (lf 5570256915) (lf 1531963) (lf 1693423836756508760) (lf 102266258800686)) (node (lf 120409073901723) (lf 12101532535098123534344) (lf 3211569) (lf 138553095848026)) (node (lf 1384489) (lf 12765570287955624935450) (lf 3309929) (lf 1384489))) (node (node (lf 11208417415) (lf 63225475784723) (lf 1908913) (lf 102265050841116)) (node (lf 810733705035423890) (lf 102816283967642) (lf 8658067577) (lf 119858981978166)) (node (lf 52228882915351) (lf 1504253957890457670) (lf 3375425) (lf 138554169589866)) (node (lf 32438747488267) (lf 1859683) (lf 3424627) (lf 32438747488267))) (node (node (lf 13624270987) (lf 1482805) (lf 66528306159669) (lf 10603839518)) (node (lf 100615985488019) (lf 103916399599773) (lf 3383707) (lf 133053390143546)) (node (lf 1400995) (lf 120410819158163) (lf 3440975) (lf 1400995)) (node (lf 8633913991695816810658) (lf 2007269) (lf 3506557) (lf 8633913991695816810658))) (node (node (lf 43432789794827) (lf 1396146124410372118) (lf 2040039) (lf 1335374)) (node (lf 50031738724379) (lf 811075) (lf 3227941) (lf 16643981390)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3440987) (lf 30239724216359)) (node (lf 1433647) (lf 57731273269289) (lf 638992) (lf 1433647)))) (node (node (node (lf 1105927) (lf 3288719401) (lf 68726792478797) (lf 10201374744)) (node (lf 12013707411) (lf 1414163272303001642) (lf 68727329366109) (lf 119858445107246)) (node (lf 8043492070650799079562) (lf 58829979623499) (lf 3408183) (lf 15705350250)) (node (lf 10920940892388331929608) (lf 14698496154) (lf 3441003) (lf 10920940892388331929608))) (node (node (lf 40133852274697) (lf 63225878437907) (lf 63228563054643) (lf 10469810204)) (node (lf 17044108140551) (lf 4094124061) (lf 3187075) (lf 128655075131446)) (node (lf 10671579287) (lf 1728595) (lf 3522881) (lf 10671579287)) (node (lf 90067113590792198824411146) (lf 106994141370980030466244642) (lf 3178869) (lf 90067113590792198824411146))) (node (node (lf 15944059559947) (lf 12685058227) (lf 112434676557187076642734132) (lf 15369224222)) (node (lf 118209782210711) (lf 1135011022429913244) (lf 3522841) (lf 14362001475)) (node (lf 10773348927599370633250) (lf 1089990970819895442) (lf 3162451) (lf 10773348927599370633250)) (node (lf 4094009387) (lf 1612345848116297798) (lf 3408255) (lf 4094009387))) (node (node (lf 96217938911371) (lf 12282388631) (lf 1990871) (lf 14631067738)) (node (lf 50029859659787) (lf 1630279) (lf 3162407) (lf 15369683030)) (node (lf 56628540203047) (lf 14430134423) (lf 3318163) (lf 56628540203047)) (node (lf 25841409253391) (lf 16712016041) (lf 15435874320) (lf 25841409253391)))) (node (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 13429788191944442740780) (lf 133051108442136)) (node (lf 12013756563) (lf 103916399648939) (lf 14020102025498824769596) (lf 128654538260526)) (node (lf 10478020865789331144716) (lf 129207314768011) (lf 3522871) (lf 16912449637)) (node (lf 12416589993) (lf 68725718605853) (lf 3178861) (lf 12416589993))) (node (node (lf 2885804043) (lf 102816485367955) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 47832447000599) (lf 4094074909) (lf 3285391) (lf 12482797626)) (node (lf 1302681) (lf 63228026216531) (lf 3227973) (lf 1302681)) (node (lf 96218878664843) (lf 1876069) (lf 3375481) (lf 96218878664843))) (node (node (lf 17043571204107) (lf 12685058197) (lf 134706483601589) (lf 136350046027806)) (node (lf 1261056275853262856) (lf 175930450870320) (lf 3359007) (lf 16241279043)) (node (lf 1417385) (lf 7852499029) (lf 3359063) (lf 1417385)) (node (lf 7315234829) (lf 15638257891) (lf 3539327) (lf 7315234829))) (node (node (lf 26939175854093) (lf 136901614297257) (lf 1761463) (lf 15704342563)) (node (lf 102815008792731) (lf 47834057990151) (lf 3244331) (lf 136353804124246)) (node (lf 88859811120682653817520134) (lf 66526426865689) (lf 3342691) (lf 88859811120682653817520134)) (node (lf 1360112928808026126) (lf 58830516477995) (lf 16912449552) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 130307900334283) (lf 95667712540696)) (node (lf 3422740499) (lf 1116994424628740248) (lf 13872528070710125199448) (lf 16912449571)) (node (lf 120407194820755) (lf 5973286983) (lf 3457327) (lf 128657491050586)) (node (lf 127005875364007) (lf 50033349713947) (lf 3506535) (lf 127005875364007))) (node (node (lf 10134610055) (lf 32439284441139) (lf 1135037413930598572) (lf 10940022812)) (node (lf 29139004497941) (lf 103366643826842) (lf 16980476092) (lf 12214362166)) (node (lf 846763051944411276) (lf 7315628109) (lf 3522875) (lf 138553901154406)) (node (lf 1400875) (lf 6376054863) (lf 3482023) (lf 1400875))) (node (node (lf 13624254603) (lf 6863008549520194945170) (lf 1099011914909499570) (lf 95668115193886)) (node (lf 47830836371463) (lf 95509714816837451367415836) (lf 3482023) (lf 15369453626)) (node (lf 417827) (lf 120410953392339) (lf 3342663) (lf 417827)) (node (lf 129204361715851) (lf 1876195) (lf 3375485) (lf 129204361715851))) (node (node (lf 43432789811215) (lf 170427993702438) (lf 9298276040563618513076) (lf 12215148598)) (node (lf 50029725442067) (lf 581699) (lf 3522847) (lf 15435874382)) (node (lf 1876149) (lf 1761367) (lf 3539287) (lf 1876149)) (node (lf 12685025453) (lf 1908841) (lf 11677319184) (lf 12685025453)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 129758144315562) (lf 10201186328)) (node (lf 5570453523) (lf 33539064487979) (lf 16712114409) (lf 11677491246)) (node (lf 120409073868947) (lf 1663051) (lf 3162419) (lf 15435874405)) (node (lf 3288670247) (lf 12765570287405265141786) (lf 3342697) (lf 3288670247))) (node (node (lf 13356032135) (lf 32439284424723) (lf 15839592624) (lf 10469621788)) (node (lf 1237015) (lf 1548349) (lf 1056893) (lf 12214640694)) (node (lf 1288081172555055126) (lf 1504253957890457614) (lf 3408193) (lf 136355683172466)) (node (lf 58827831894059) (lf 63229100089443) (lf 3473779) (lf 58827831894059))) (node (node (lf 11476885643) (lf 4094074931) (lf 68727329415253) (lf 117658348077086)) (node (lf 118208171532435) (lf 139100906021037) (lf 3457297) (lf 136351925076026)) (node (lf 1466531) (lf 120410953375891) (lf 3457359) (lf 1466531)) (node (lf 8633859947400709554314) (lf 1892455) (lf 3539325) (lf 8633859947400709554314))) (node (node (lf 25840603750407) (lf 12416639155) (lf 2040023) (lf 14362001443)) (node (lf 32437673615379) (lf 696397) (lf 3260709) (lf 16912449614)) (node (lf 56628003282983) (lf 12617996333166656897046) (lf 3473755) (lf 56628003282983)) (node (lf 26941189349415) (lf 13282128667113555558440) (lf 14362001424) (lf 26941189349415)))) (node (node (node (lf 1543626759) (lf 3288719377) (lf 68726792478765) (lf 15369175064)) (node (lf 10403111059) (lf 1414163272303001626) (lf 68727329366077) (lf 11677769774)) (node (lf 1286173) (lf 58829979639883) (lf 3424567) (lf 16242221170)) (node (lf 11879653543) (lf 120410617757850) (lf 3457387) (lf 11879653543))) (node (node (lf 11275411590) (lf 92484965266054652776169490) (lf 1666395641519816786) (lf 15369207836)) (node (lf 30238650343447) (lf 8389107771) (lf 3195139) (lf 133053121708086)) (node (lf 10671579279) (lf 50033618231379) (lf 3547567) (lf 10671579279)) (node (lf 90068884478223274941366282) (lf 1053968771944571042) (lf 3309941) (lf 90068884478223274941366282))) (node (node (lf 24740957921293) (lf 12148170901) (lf 139104933028083) (lf 126454441230366)) (node (lf 7896026202252887867526) (lf 1135011022429847708) (lf 3244315) (lf 14630469699)) (node (lf 1384611) (lf 1744981) (lf 3277139) (lf 1384611)) (node (lf 7315234859) (lf 1612345848116297766) (lf 3441023) (lf 7315234859))) (node (node (lf 96217938911367) (lf 12282290327) (lf 1990839) (lf 1876003)) (node (lf 50031738740763) (lf 47834058006599) (lf 3309863) (lf 126458199326806)) (node (lf 56628003266567) (lf 118211594469526) (lf 3514795) (lf 56628003266567)) (node (lf 1360113478899417126) (lf 1117020816129425576) (lf 15704342544) (lf 1360113478899417126)))) (node (node (node (lf 4764917767) (lf 11879702701) (lf 16980484331) (lf 136349643374616)) (node (lf 14161240211) (lf 103916399648923) (lf 139104664527037) (lf 133052584837166)) (node (lf 10478164998020038606868) (lf 14631395466) (lf 3359035) (lf 16913309820)) (node (lf 15637815465) (lf 68725718491165) (lf 3244397) (lf 15637815465))) (node (node (lf 5033287691) (lf 133603213615283) (lf 16443662563) (lf 136349911810076)) (node (lf 30238650327059) (lf 8389107765) (lf 3293443) (lf 12482887738)) (node (lf 1286297) (lf 50033618214931) (lf 3260741) (lf 1286297)) (node (lf 129204361732267) (lf 827491) (lf 3424633) (lf 129204361732267))) (node (node (lf 43431850270731) (lf 16443220149) (lf 139104933028053) (lf 138549069316126)) (node (lf 828746454143238280) (lf 21475885116) (lf 3408159) (lf 14362001486)) (node (lf 1482921) (lf 16443416787) (lf 3408215) (lf 1482921)) (node (lf 90673421238059478307651596) (lf 128108608643239) (lf 10200743952) (lf 90673421238059478307651596))) (node (node (lf 1224988445433233416) (lf 136901614280857) (lf 1117025763931635894) (lf 15704809578)) (node (lf 120407194837147) (lf 56630151012359) (lf 3309867) (lf 138552827412566)) (node (lf 100617059377319) (lf 66526426767385) (lf 3359079) (lf 100617059377319)) (node (lf 97318524510375) (lf 1630362445917470794) (lf 85772107743256) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 130307900137643) (lf 100065759117336)) (node (lf 5570224147) (lf 1116994424628641944) (lf 1693423836756607080) (lf 16912769148)) (node (lf 102815008776331) (lf 7047028807) (lf 3506479) (lf 133055537627226)) (node (lf 127005338427527) (lf 12765570287955625001034) (lf 3178857) (lf 127005338427527))) (node (node (lf 11208351879) (lf 63225610018867) (lf 1941737) (lf 95667980976156)) (node (lf 46731190542357) (lf 103366643761306) (lf 1056863) (lf 12214452278)) (node (lf 1302559) (lf 43435743043599) (lf 3277117) (lf 133056611369066)) (node (lf 32438747504683) (lf 6376054815) (lf 3359091) (lf 32438747504683))) (node (node (lf 10403045515) (lf 8929043885775664726162) (lf 2007157) (lf 100066161770526)) (node (lf 47832447049751) (lf 103916399665309) (lf 3514795) (lf 126456320278586)) (node (lf 811043) (lf 118211795902611) (lf 3424585) (lf 811043)) (node (lf 129205167022219) (lf 1908965) (lf 3391869) (lf 129205167022219))) (node (node (lf 43433863553039) (lf 170427993702422) (lf 9150688575524852891828) (lf 12482723875)) (node (lf 32437539397643) (lf 614467) (lf 3178789) (lf 15704342606)) (node (lf 1026919682631073954) (lf 48934106587159) (lf 3359067) (lf 1026919682631073954)) (node (lf 15906250925) (lf 66527500755017) (lf 12214255632) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 1450033) (lf 129207784521898) (lf 117657945423896)) (node (lf 10134659219) (lf 33539064487963) (lf 136905574121656) (lf 11677581358)) (node (lf 120409073868939) (lf 50033081294923) (lf 3277107) (lf 15436914790)) (node (lf 7046766631) (lf 14698561738) (lf 3359083) (lf 7046766631))) (node (node (lf 13745036271623) (lf 63225878470707) (lf 1990771) (lf 117658213859356)) (node (lf 17044108140563) (lf 4094124085) (lf 1056889) (lf 15369420854)) (node (lf 1288081172555055118) (lf 1504253957890424846) (lf 3440961) (lf 138554706460786)) (node (lf 58827026554891) (lf 106993846205060452603936802) (lf 3506547) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852171315) (lf 68727329415221) (lf 119857371365406)) (node (lf 100615985488007) (lf 139100906021021) (lf 3522833) (lf 138550948364346)) (node (lf 1859747) (lf 133605361344659) (lf 3490127) (lf 1859747)) (node (lf 8633913990596238000266) (lf 57731273482311) (lf 3359103) (lf 8633913990596238000266))) (node (node (lf 43432789794823) (lf 12416639143) (lf 2039991) (lf 14362632278)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 3309861) (lf 119861129461846)) (node (lf 56628540153895) (lf 12617996333166656798742) (lf 3490139) (lf 56628540153895)) (node (lf 26941189349391) (lf 13282196222757233557544) (lf 14630469648) (lf 26941189349391)))) (node (node (node (lf 2617368583) (lf 3288702993) (lf 68726792233005) (lf 126454038577176)) (node (lf 12013723795) (lf 1414163272302936090) (lf 14020102025498824900700) (lf 15369355310)) (node (lf 51129237069845) (lf 50033081278475) (lf 3473719) (lf 16643981413)) (node (lf 12416524455) (lf 51133398294557) (lf 3506539) (lf 12416524455))) (node (node (lf 1138699) (lf 92487031319405306755432466) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 47830836387863) (lf 68723570860085) (lf 3227907) (lf 136351656640566)) (node (lf 87421510402190) (lf 63228026200147) (lf 3178821) (lf 87421510402190)) (node (lf 90068884532266470469812234) (lf 1089997568963535010) (lf 3342709) (lf 90068884532266470469812234))) (node (node (lf 11543879818) (lf 16443154611) (lf 139104664576213) (lf 128653464518686)) (node (lf 48929945346057) (lf 1135011022027194524) (lf 3391773) (lf 1876035)) (node (lf 1417379) (lf 6241820755) (lf 3293523) (lf 1417379)) (node (lf 4094042157) (lf 1612345848116068390) (lf 3473791) (lf 4094042157))) (node (node (lf 86871016292486) (lf 828762948696850582) (lf 1892567) (lf 15435874339)) (node (lf 85231410240267290920763402) (lf 56630151028807) (lf 3522857) (lf 128657222615126)) (node (lf 56628540137479) (lf 66526426882121) (lf 3162467) (lf 56628540137479)) (node (lf 1360113478899417102) (lf 1925227) (lf 16241278992) (lf 1360113478899417102)))) (node (node (node (lf 4765048839) (lf 11879702697) (lf 15906726061) (lf 138548666662936)) (node (lf 14161436819) (lf 103916399583387) (lf 16980541676) (lf 136351119769646)) (node (lf 10478164998020038606860) (lf 15705137290) (lf 3391803) (lf 128658296356966)) (node (lf 15637881001) (lf 6376087639) (lf 3309933) (lf 15637881001))) (node (node (lf 2885902347) (lf 102816619585683) (lf 16443662547) (lf 138548935098396)) (node (lf 47830836371475) (lf 4094009373) (lf 3326211) (lf 117660227125306)) (node (lf 10604478616) (lf 63227757748243) (lf 3293509) (lf 10604478616)) (node (lf 129205167038635) (lf 860261) (lf 3449251) (lf 129205167038635))) (node (node (lf 17043571204103) (lf 9002857885867424759956) (lf 139104933028021) (lf 11677319203)) (node (lf 1269787) (lf 175930450870320) (lf 3440927) (lf 14630469710)) (node (lf 1876137) (lf 14295916693) (lf 3424599) (lf 1876137)) (node (lf 11879686315) (lf 15638257831) (lf 10469212176) (lf 11879686315))) (node (node (lf 1225005488064790536) (lf 136901614182553) (lf 2039929) (lf 16241680498)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 3391789) (lf 14630559834)) (node (lf 96218610196615) (lf 1794139) (lf 3408231) (lf 96218610196615)) (node (lf 97318524510351) (lf 1630362445917470762) (lf 86871619387416) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac2bec5d10af9 0x136e2e884da8e67 0x174429547358a56 0x1ce607a812c8e6f) (w 0xb84299c4c90a65 0x16f62df85bc8e77 0x1744280473d8a5e 0x1d062ec84a88e7f)) (q (w 0x1d162718743898e 0x173c25447478262 0x1d262dd84cb8996 0x13ba28ec5d10a39) (w 0xbbc0a9853f0ae6 0x1d263a484888e97 0xf642c1c4c50b05 0x1d3e2dd84868e9b))) (q (q (w 0x1392280c7370a01 0x70c10644e58992 0x1d4e0b981f48ea3 0x1d5625484c90bb5) (w 0x1d5e16e82b30c61 0x423acc0f5025d 0x14323adc14d0486 0x34c09b450d8b82)) (q (w 0x1d7e15a82da8ebb 0x423b0c51d0a55 0x1cc00847638cde 0x15323b2c6870d42) (w 0x12b432e47678b4a 0x1dae2ba854e8ed3 0x14b2261c4c30a29 0xb7c28ac5c70b92)))) (q (q (q (w 0x159e2e885668edb 0x137428fc5c90a3d 0x19ce33980108edf 0x146a3b8c5d50951) (w 0xe9437747558eaa 0x131428247738742 0x1dde29881f90eeb 0x1de632583a70db9)) (q (w 0x1de41d483a50c99 0x41408480108ef3 0xe9433786ef0ef7 0x1744288477d8742) (w 0x1dfe39e84888a23 0x9a43c0c5110a55 0x1e1626385188f07 0x1e1e1e483cb093d))) (q (q (w 0x137c3c4c5bf0abd 0x17442ad478b86de 0xdbc3c7c5bb0f1b 0x130c26f47918912) (w 0x199633280108f27 0x12a428285a50bad 0x14223cbc1f90f2b 0x1e242a545098992)) (q (w 0x171a3cdc36f0f33 0x131c271479d8b92 0x8dc25d850e8f3f 0x19bc0b3423789da) (w 0x14dc17744bb8de6 0x1c7434381668cdf 0x54c26084f08d0f 0x13c604c83908983))))) (q (q (q (q (w 0x19ca3d0c10b026d 0x1e8e08581070206 0x4da3d2c1c3040d 0x10323d3c10700e6) (w 0x147c28947a98386 0x1eb63bb82de8f57 0x15743d7c5c90ad1 0x1ece257865a8f63)) (q (w 0x192a3dac4af0df5 0x1d9c27047b7865e 0xb623ddc32f0f73 0x1eec09847bd8f06) (w 0x1eda3dfc6450d1e 0x131c270854f0262 0x13162828507098a 0x1912263c78b0261))) (q (q (w 0x18fa282c68f0752 0x173a283c2b50566 0x173e25482df0e6e 0xacc36547378586) (w 0xb0c350478b8c76 0x198400847b78c4e 0x19ae33580108f83 0x19643e1c3ad0cad)) (q (w 0x1f1e1fa842c8f8b 0x1b1c32a80e10c6d 0x17662ba85d88f93 0x17442c744e389c6) (w 0xa1c0ae82848b1f 0xa1e10a82e0850b 0xb821fcc3f90931 0x5cc25382150eee)))) (q (q (q (w 0x1f2e2df85aa8eef 0x17442d347cd8a42 0x56c0b082828b4f 0x1f3e11f82a48507) (w 0x126c28ac51505b9 0x10961e484248fa3 0x1f4e23b84730e41 0x1f4c37a84710df1)) (q (w 0x1f563b082948fa7 0x1f6611787d785ba 0x7840e647db856a 0x12c23eec2a50556) (w 0xc27387df8b82 0x6a40d787e182a6 0x1f961f284868fc7 0x16a23f3c4490cb5))) (q (q (w 0xd341c847e98b92 0x112423586fa8fd7 0x1fb63e986fd0dea 0xa1a3f7c20f05c1) (w 0x17242bf47f18a56 0x11dc37d457f8b52 0x11b437a45a98e46 0x19722d4c5a908d6)) (q (w 0x11b437c47e78fce 0x11cc37d47f388d2 0x1be23fac7f30e5a 0x1ad23fbc6a908ea) (w 0x1fde3fb847b08e6 0x1fe60fb850105bd 0x12c625984b10005 0x4da259c22f0fa5)))))) (q (q (q (q (q (w 0x10e2278c10509e2 0x1eac13547fb8892 0xab416e47fd8526 0x5240a5820c8fff) (w 0x1d863b082969003 0x129c15a880385ba 0x201e0858390900b 0x1492404c0510555)) (q (w 0x112424d44c98992 0x202e23686ea8a4b 0x2b409b480d8dba 0x20460b983d8901f) (w 0x204e0a783c5076d 0x2056026804f081d 0x205e024804b081d 0x127a40cc41d0815))) (q (q (w 0xacc3eb481b888e 0x70c104481d894e 0x111c15684a2903f 0x208e117881c9043) (w 0x992412c52b05c1 0x107424f47ab8f56 0x11ac23483b6904f 0x11d423c83b69053)) (q (w 0x20b63c082669057 0x3241ba482f85ba 0x10d4208881a8193 0x20ce08683909063) (w 0x127a2cac5a50b29 0x82241ac4a504ba 0x82241bc1e303ce 0x129441cc1e103ca)))) (q (q (q (w 0x6541044837906e 0x65401581889077 0xa5241ec209041a 0x20043e0483f845e) (w 0x17242c848418022 0xe52421c5130b23 0xd421b9c13706e6 0xeb43fa484586ba)) (q (w 0x16fc2c948478b52 0x16ae21a83fd0b56 0xf8a424c4c90525 0x42c155484b82d2) (w 0x154e2e08552909b 0xbbc1a1884f8a6e 0x214e22486ec90a3 0x1f76155814b0fb9))) (q (q (w 0x160242ac2d70549 0x79416848578b7e 0x216e1bc848890b3 0x20c41fe485d8892) (w 0x217e2ca84009063 0x42430c77503ed 0xe8438046038c06 0x1f7c29b48638dc6)) (q (w 0xbc29bc2ef0006 0x29c051802f8066 0x1f82053c0d901b6 0x1c2206dc225045a) (w 0x423efc6eb0742 0xe84335415582aa 0xe8435348658ce6 0xe8430848678d56))))) (q (q (q (q (w 0xe7c36e48698c1a 0x1b8a3b9c7730dbe 0x1d8a435c6f3074a 0xaaa436c66b074a) (w 0xe9437b42418482 0xe942f5486f8dce 0xe9434848718bda 0x3ac31748738d1e)) (q (w 0xe7c34948758dde 0x5cc30b48778d22 0xed61e283b490f3 0xb823eac7d505bd) (w 0x21f6133887b8f02 0x4b211bc23702a5 0x137243fc3a7016e 0x11243a448818b92))) (q (q (w 0x22163d785d29107 0xeda443c4a9070e 0x14da1dbc47308ee 0x127a444c30f062e) (w 0x13c18f488b83d2 0x4c2446c391071e 0xb72447c2670f26 0xb72448c4ad0586)) (q (w 0xa923bfc4af0efe 0x22042b448938216 0xcf419a85368ad3 0xc54071838a866b) (w 0x95c12e82a2867b 0x2256070812c9103 0x12a241dc83b0419 0x138c09745d38ba6)))) (q (q (q (w 0x1d0c2b744e38952 0x1d563aa82668e87 0x1e1613387850ac5 0x169444bc5d70951) (w 0x1d1409648998a9a 0x1e4e3c982669137 0x1074350489d825a 0x22860328746913f)) (q (w 0x189a44fc4ab113d 0x12641cd82ad024a 0x17642b148a3892e 0x1ce22ecc36f0952) (w 0x17242e948a58e8a 0xbba24bc4970b8e 0x15d42e545418a82 0x172e2ba85628b8f))) (q (q (w 0x3522ecc0c70bb1 0x1812453c1370276 0x158c1b780bb0276 0x176432287410aea) (w 0x11cc34883a105f2 0x1a2434c86930d1e 0x31c3df456388ea 0x4ec2f2864500ca)) (q (w 0x13242ed47bf8d1e 0x181214cc4a90532 0x158c454c3790f7e 0x11a434f84750d12) (w 0xe84239869105f2 0x158e34c86930d1e 0x171c45148ab871e 0xcac40a80450a9e))))))) (q (q (q (q (q (q (w 0x1044347831d05f2 0x1a44202830d0d32 0x111c23988770d26 0x11622b86a106c2) (w 0x191228dc5350a35 0xbe42ec836f101e 0x153e40a804b0d1e 0x153c008809306c5)) (q (w 0x12a42ea85bf0abe 0x11cc34886890cc2 0x21dc34c8475088a 0x22ac202804508e6) (w 0x1a3c17c87be808b 0x21dc02283790c0a 0x1a4423a86890d32 0x116234869f08e6))) (q (q (w 0x19843bd85d90c89 0x1a7c34883911152 0x11434782f910e6 0x11cc23486890d22) (w 0x1e42022c69908ea 0x1efc30283790176 0x1a6443b868f05f2 0x11cc34884750d12)) (q (w 0x153e22384690d3e 0xcac1bc80bb0f35 0x21cc17c87bf0c0a 0x153c1c7830d0d1e) (w 0x1a4423a86890d32 0x153e234869f08e6 0x1914063878506dd 0x171e11186890216)))) (q (q (q (w 0x171c122825506c5 0x21cc17c83911152 0x22ac20284450d1e 0x1a4434f854f0ac6) (w 0x11d423984690d12 0x198434c8045000e 0x11a434f404588e2 0x1a5c1788045113e)) (q (w 0x916063812c808b 0xb7212ac53b05dd 0x4e42e8852b0f6e 0x17641b586450ab6) (w 0x21dc34782f91152 0x227c20e82f10692 0x1a6434486910d3e 0x11c423a847308d2))) (q (q (w 0x11634b80450666 0xdc2202c455093d 0x30619a88890182 0xfba19ac53f05dd) (w 0x63e1e983d9031e 0x15ba29dc84f05dd 0x1edc3bf453f8aea 0xc722a7c60506f2)) (q (w 0x156e205840900a2 0x1a842b7c457093d 0xc3c06045758956 0xcac1f38177062e) (w 0x16042a683d307b2 0x175c2df85a50abe 0x156c1d584a90baa 0x1a5432f868d06fe))))) (q (q (q (q (w 0x11a434f84750d12 0x1a4434782f906aa 0x226419540c188e6 0x304349838f061a) (w 0x1a4434c868f05f2 0xe22060c04508e6 0x10b2187c4a9110a 0x304178431787ca)) (q (w 0xbe419540c18d2e 0x11cc43980c08a9b 0x3042ba82f08183 0x11434b84690d3e) (w 0x19409740c188e2 0x1943dd812e8abf 0x160603285e48aeb 0x53c1da45c7865e))) (q (q (w 0x9260a68248876b 0xee2233c3cb08cd 0x53412343b9829e 0x7260a581c8848f) (w 0x73a0e5c14b0395 0x52c0e641cf8296 0x6260a48188839b 0xfd2232c3cb08c9)) (q (w 0x53c41443f5878e 0x17560a7882a8ba3 0x6d21dbc14f076d 0xefc1f641b58286) (w 0x6de0a181b687db 0x114a1f7c3bf07dd 0x51411a44538786 0x106e1e0841a846b)))) (q (q (q (w 0xd0a20cc3c10831 0x50c0d9434385d2 0x5ee0a0817a8367 0xbfa0bcc14102f1) (w 0x51c1d842ff85ca 0xebe0a383ae8763 0x1ce21d9c1470765 0x200441e45d78746)) (q (w 0x19860a187e28bb3 0x15d239cc2e71111 0x12b439b45758752 0x12f625e80028e6f) (w 0xa25fc4bf0005 0x12dc00144b5896a 0xe25c8002896f 0x54a25cc4e702a5))) (q (q (w 0x13ac0a944e789d2 0x13ae276815289d3 0x64a0a9c4ef02a5 0x13fc0ee419389ee) (w 0x13b629c82ee83bb 0xc2a177c53d05dd 0x176c254430b8a8e 0x135e2e484d68953)) (q (w 0x13420eec5c903b9 0x16fc18544d18b7e 0x13362d284cc8617 0x134a267c535099d) (w 0x14d426c44d38a6a 0x64e29a819289b3 0x13ca277c5c10aed 0x170427c44f38b82)))))) (q (q (q (q (q (w 0x12d62e184b489ef 0x13b2273c5c309cd 0x16e425b44ed8b86 0x13a62dc84e8896f) (w 0xa12ac5b904a9 0x168c27540038b46 0xbbe2d182ee89d7 0x12f227cc5730aad)) (q (w 0x15cc19a44bd8ae6 0x12fe29484be866b 0x420a4c1490021 0x53c008415982b2) (w 0x52e0a58010829f 0x420a6c14d0021 0x190c008415782ae 0x14a633c801089ff))) (q (q (w 0x4229ac67f0021 0x1a0c00845398c4a 0x4633e80108a7b 0x59a004c00902cd) (w 0x3c0b3400d801a 0x59e17583b0801f 0xeca1d7c2eb075d 0xef40b343b185d6)) (q (w 0xebe1de83ae82cf 0xee21d8c3bd0761 0x12b43af43b3878a 0x9161d382448773) (w 0xbc41a484410ab5 0x11606080450d2e 0x1a7a060c4ad0d41 0xc542a64441895e)))) (q (q (q (w 0x15363d785488a8f 0x155e00680090299 0xb7a2b9c2b305b9 0xfa43a54577841e) (w 0x1340e645a387ce 0x16e6265852a8b4b 0x16fe244878f06d9 0x11a434f84af0ac5)) (q (w 0xd24022888c8ac7 0x1162b1869705e2 0x14da2b1c2c10981 0xcb217ac2fb05ea) (w 0xe6c19e42fb8b02 0x16062dc82e0867b 0xcb22e0c4bf0af5 0x243e045c39132))) (q (q (w 0xe422e4c00d001e 0x11c402245db8666 0x18417e832e808b 0x16fe05d85be80c3) (w 0xb8a312c5b905b9 0xddc1b546438a66 0x2fc06283270e72 0x172c3cf889b025e)) (q (w 0x174c3d7838d0e82 0xdde1ae84a2818b 0x126a33cc22f1139 0x11241cd82c30eda) (w 0x19fe16784a28cfb 0x1892341c0270291 0x1d2e35084a3055a 0x10d22c5c3350b15))))) (q (q (q (q (w 0x10742ad476d8fd2 0x189c07180c48ef7 0x31609d813d0c8a 0x197c34a83790c0a) (w 0x197c34a80c48f0b 0xb744108488818b 0x15943c685330b76 0x1a2423c86988f1b)) (q (w 0xdb41b580bb05f2 0x181444186a10f1a 0x1a3c19d8785018a 0x19407184e2818b) (w 0x4ec09e86450c4e 0x106419a859e89c7 0x4e417d8644866b 0x224403086270e72))) (q (q (w 0x132c3a0852b0ed6 0x197c34a84770d32 0x31434885e50682 0x11434e868f06aa) (w 0x1a622cfc69705e2 0xf3c1fe478588ee 0x104420e84870d36 0x128c252832b088e)) (q (w 0xb7403082ad0e72 0x14ac2dd85910ed6 0x1a6426585d30e82 0x1a542cf86a108ee) (w 0x1a442f283410cbe 0x1a743478355018a 0x167e34b82f1008a 0xf9c17b830b0ee1)))) (q (q (q (w 0xcc1be84770d32 0x179427186050b3e 0xbc41aa80c50d22 0x11434e868f0d2e) (w 0xf3c2e386448067 0x1edc24384350272 0x1a6a185c4910892 0x111c20e8435075a)) (q (w 0xc2c35084a3094a 0x1fa43b582dd055a 0x174c3a0852b0b76 0x1a4401987850996) (w 0xbc41aa868f018a 0xce022869d0d2e 0x1d2a062c5950ac1 0xcc34f430b9106))) (q (q (w 0xf3e08583928067 0x4bc270876705f5 0xde43bf44e380ca 0x4ec2a7459f8c0a) (w 0x1d142af86450272 0x153e06f84910892 0x167a271c4e30bc9 0x111c27186450276)) (q (w 0x1074252849f055a 0xc3406f854f0d42 0x1a741c78391111a 0x153e2f2868f008a) (w 0x4ec32287450abd 0x18141bc830a8b3f 0x167e06f859f0617 0x19143a0876b05f5)))))))) (q (q (q (q (q (q (q (w 0xc34185868f0276 0x153c1ae859f0726 0x11434e869705e2 0x189217dc5e50d1e) (w 0x42c313868b0566 0x37c27186450272 0xd141c78391061a 0xbc434782fb0d22)) (q (w 0xcc349869f0d2e 0x1a4c1d0868e8067 0x11ec411868885f7 0x4e408586270d16) (w 0xc2e06f850510e6 0xe42271c22704c9 0xc2e34e82fb0616 0xbec185834510e5))) (q (q (w 0x1a5c17880450066 0xc2e15a82dc8067 0x1dfa2a7c2b50efd 0x2ec1b8459f8586) (w 0xcec3b886050f12 0x1a2434882f90f7e 0x11ac237846d0d32 0x1a7434980330d1e)) (q (w 0x37c1c845c7808a 0xc3406f83928c4f 0x1a5622e849e8d17 0x1a7e199830d071d) (w 0x1e243b583710656 0x181405d87710e82 0x1a6434782f90f7e 0x1a44237868908d6)))) (q (q (q (w 0x171e01985c708da 0x173a350c41f0859 0x11b44394745856a 0xe22019c0330b8e) (w 0x12921c4c0e30736 0x97423345c784ba 0x1e1618a88868e97 0x1d2e24f874b0949)) (q (w 0xff22e4c6970b91 0x1a6c18a878d875a 0x16823c8c411083a 0x167420c479b8982) (w 0x1ede20e888c8833 0x10dc21a808d0685 0xc9419083fc8f77 0x1f06260858c8f7f))) (q (q (w 0xe4a29dc53b0f75 0x200608787e38636 0x20a615582cd0399 0x91a21ec43d0815) (w 0x20f6153882b84a6 0xccc21c484f8556 0x2216186839290ef 0x274443c31f0725)) (q (w 0xd4644683510016 0x1d24410c82105b9 0x16da3a4c4a90a66 0xc3441848898982) (w 0x20c61c883930666 0xcfe19f80bf06e1 0x226619986270489 0x108621082cd0949))))) (q (q (q (q (w 0x117c44ec2c90945 0xa9c04d8246913f 0x13dc0d948a38546 0x1f2c21a48a98972) (w 0x77c11048ab8ee2 0x181405d86888443 0x4b213dc27b04fe 0x108c25048ad816a)) (q (w 0x86c273850a915f 0x10ec12784528437 0x117417844e7886a 0x22c610c84c08a17) (w 0x10da459c69505e1 0xf5245ac44f044e 0x99a45bc3e902de 0x31c09848b98862))) (q (q (w 0x22f606385d69177 0xe4245fc2430555 0xd242518445053a 0x143c11a429d88ae) (w 0x230e1a583909183 0x1dfa462c33b06d9 0x30401948c78892 0x232622c84a08183)) (q (w 0x165a465c427093d 0x1a6c2a388cd8ed6 0x127c41386910f22 0x1174235869908da) (w 0x1a7434b82f10d1e 0x1a4c0608441008a 0x1db42ae46938066 0x17425e85b48edb)))) (q (q (q (w 0xcbc03084e70462 0x146c3b387e904ce 0xdc42b285610aba 0x96434485c904f6) (w 0x11bc17c83ad0666 0x1a6434d888d091e 0x1a4421184270d3a 0x11423584a3104e)) (q (w 0x117423688b30bca 0x30424882f106aa 0x197c346869708fe 0xcc220868f0d26) (w 0x30615985ce808b 0x82213dc1c30555 0x71c1554441834a 0x172615e82dc8b6b))) (q (q (w 0x179610882130971 0x197e15a87610ebd 0x3be07780f30979 0x54a346c2af05b9) (w 0xaaa347c2110426 0x1992349c2a704a6 0x1a5e357800f001a 0x1a5a34cc2171161)) (q (w 0xf7c10346978012 0x1d7e16784a48d37 0x8223c8c1c3054d 0x22c60e187a90852) (w 0x832467c21d0411 0x128a468c83b0312 0x2741c748d384a6 0x2dc26348d58726)))))) (q (q (q (q (q (w 0xed4222847c898f 0xc5e208831691af 0x1ec61c687b106d5 0x236608381030cc9) (w 0x1a5a46dc31d081d 0x90c15246978d5e 0x7940f384a491bb 0x237e0cc818883cf)) (q (w 0xa8a470c181040d 0x4ba04dc2a70136 0x119a471c0e30746 0x10da21fc43f06ba) (w 0x15fc21a4467845e 0x56c10e87c68aff 0x239e253882e91cb 0x239a474c25305ad))) (q (q (w 0x1e0c17048eb8566 0x23be04b814c91db 0x213a3c1c78305b9 0x129c43e48f18382) (w 0x1e0e253878290fb 0x23ce0a581490419 0x21411785c10761 0xf640d681ab002a)) (q (w 0x7d40fc826904ca 0x14ac39f85110afa 0x17060b984a705c2 0x170247ac2b305bd) (w 0x8bc47345c1842a 0x1eae3d5829491ef 0x1f8247cc3330875 0x10d20b6c17502da)))) (q (q (q (w 0x8bc21c48fb875a 0x23fe3f4843891fb 0x7d2480c22f04c9 0xef43f045018a02) (w 0x144413242eb85d6 0xab43fc49038a56 0x26409b4905834a 0x32c3b14907820a)) (q (w 0x20a41524909819e 0xa9448282aa9053 0x1400580d4920b 0xdde1bb83909217) (w 0xade11282b70525 0x243638384490e15 0x1f82475c22f11d5 0x10da029c05300aa))) (q (q (w 0x1c42f04055875a 0x18c2f547e180ce 0xcba487c7e10c96 0x1e540fd491185f2) (w 0x244e03887468f2b 0x18b248ac0c706d9 0x245e35e864b01c2 0x223a48cc41f0815)) (q (w 0x2124254491b818e 0x12f427e4849856a 0x2429a41b38366 0xcb248ec715001a) (w 0x524103454d8a9a 0x247e00680090296 0x82410380470d05 0xe6c25286b88d07))))) (q (q (q (q (w 0x248e08382a69243 0x247a492c09b0d05 0x2494153491f801e 0x13fa493c1b9124b) (w 0x3c3298009001a 0x9b415149298ca6 0x1096212842c9257 0x24b6039807502b1)) (q (w 0x236a1cac09f0729 0x964151492f8baa 0x66c0cb82069263 0x228e16688a29267) (w 0x4da472c42311c9 0x20e4153493580ea 0x94449848398372 0x66c0cb820484a3))) (q (q (w 0x11962528464840b 0x107e0b1841f0f8d 0xcaa498c41d0859 0x1340e74937862a) (w 0x24d606889349273 0x42c49a87eb0295 0x42c153493b8382 0x3440148136927b)) (q (w 0x214e42986e8927f 0x1ac24a0c2470555 0x65c1054943875a 0x251e0e188da928b) (w 0xed24a4c47111ad 0x26c22281c308e2 0xb6a4a5c8dd013a 0xac10549039206)))) (q (q (q (w 0x6f448c494d804a 0x82c02481ce929f 0x66c0cb815b1266 0x10742e3882692a3) (w 0xe8418a85c28b8f 0x13e02781108b87 0x254e22f82c90941 0x9fc4aac2cf027d)) (q (w 0xbc422e848f0946 0x25661f9865312af 0x66c4adc50b091d 0x227c4ac892892bb) (w 0x85426281f892b3 0x243c17c80bb02e6 0x19343bc86450bc2 0x209c236865512a2))) (q (q (w 0x17fc178845d08d6 0x11bc323865304fe 0x194c1f9895b0c96 0x96425144c592b2) (w 0x256622f848f0c8b 0x24a4465c45f1196 0x11bc32344c5898a 0x256e18a864e9253)) (q (w 0xf4a4afc3150715 0xe414b457f8afe 0x6b439f851d03ee 0x258e0d683fe92c3) (w 0xb522dfc3790b7d 0x225a169c2d302c2 0x182216ac3ad0e9a 0x181a3a6c6cd06f2))))))) (q (q (q (q (q (q (w 0x14f24b2c6b706f2 0x1f1a4b3c60306f2 0x5224b4c16303d2 0x81a4b5c1050212) (w 0x82a4b6c20b0092 0x10920cec19d0332 0x1c4353496f87e6 0x25ce23182f092e3)) (q (w 0x17522e8c3c50ba1 0xf141db45d5878a 0x25d61b28772876f 0x155a069c0d31211) (w 0x12ac2924557801e 0x24261d389148a4b 0x2392462c39f1189 0x6f446748e582c6))) (q (q (w 0x151e1d08546922b 0x157a1c4c3a30711 0xe8419e455f8752 0x1d661d18758867b) (w 0x172219fc3a7067d 0xe9c45d45c98956 0x51e0a382ea9177 0x107a0d9c1430365)) (q (w 0x56c4b742eb82b6 0x220e2558882883f 0x1f4233ec4ab0cf9 0xe7c3d847d1895a) (w 0x5b60a0816c8f63 0x131a2d1c3bf0b45 0x90c4a544c7874e 0x197e256865e8487)))) (q (q (q (w 0x1e12478c00b11e1 0x12b43a247858742 0x212625688488e8b 0x252e1f084431025) (w 0x44600280070221 0x1b3c4b7c2c30fa1 0x203e02c880e92ef 0x73a4bcc3ad07a9)) (q (w 0x78e103896d03c6 0x25ee02c81690415 0x10b24bec57b0761 0x1c924bfc3c70792) (w 0x1f1a4c0c6ed05f2 0x1a0a4c1c18502fa 0x1440e4404d809a 0x1ec20e4c40b0812))) (q (q (w 0x3c47947b18676 0x60c0678276930b 0x34007853c930f 0x1bf24c4c7190012) (w 0x100a4c5c6f90892 0x70c492498d862a 0x26460de8206931f 0xa92023c04700ed)) (q (w 0xcec21a4993812a 0x108c23288ae932b 0x1c54224871c915f 0x3c0a749978e32) (w 0x26661e28009001a 0x5224cdc2390aad 0x74c454499d801e 0x13ae2758526933f))))) (q (q (q (q (w 0xd7e1af835d04bd 0x1ad4293c4490d6d 0x268e3f386589343 0xa924b2c9650d51) (w 0x14a1cac10d072a 0x47c08e80a3014a 0x11d423789a28147 0x4761bc88c4814b)) (q (w 0x1a0a08fc3f50849 0xbe432543f5821a 0x269611782669347 0x94612889331331) (w 0xb7a4d3c2c90549 0x129c47649a98586 0x222e44584a291db 0x3c00680090021))) (q (q (w 0x240a549ab8e26 0x2433549ad801e 0x26be371800f001a 0x26c637281730d4d) (w 0x1d644d9c0e10c61 0x3d44d949b5825e 0x258c42182649367 0x210e11783ad02e6)) (q (w 0xfbc19183590b15 0x10ec21b83070322 0x7d41ea83d90806 0x1dd41d681ad1086) (w 0x1fa428b85950b06 0x5cc11782650a26 0x210e03386e88b17 0x26de06380b50c1d)))) (q (q (q (w 0x1401381cf0411 0x3ac07a86209373 0xe841d1864a9377 0x192405b86be8747) (w 0x2dc35449bd8c12 0x185a4dfc9b70c0e 0x14a24e0c173016a 0x1c3c006800f0012)) (q (w 0x2476007891c9387 0x271635b81730e45 0x11d435f80c70d45 0x31c13449c788e6) (w 0x272e28082da9393 0xa4c14a803f0369 0x23f619d88fc836b 0xcb417c83150e3d))) (q (q (w 0x9fc4d749cd865e 0x4ec3bc49cf84fa 0x1aa44df867893a3 0x274e0bf820a8cf3) (w 0x24922b1c2bd0ac5 0x5440bc49d583d2 0x8bc480801b036a 0x54628e8511134a)) (q (w 0x119a0bcc01b02f1 0x21420dac6f91316 0xffa1c0c38106ae 0x1a2c20148518b2a) (w 0x1a2e28e858f052e 0x1062078c0f10961 0x12b416e441989d2 0x275e29582dc89d3)))))) (q (q (q (q (q (w 0x276615a84ad0c49 0xad427449db8ef2 0x277609e862e89d3 0x277e10f821d0975) (w 0x1afa4f0c7790c49 0xd0c21d49db93b6 0x13d427e815093c7 0xa520a8c03f097a)) (q (w 0x2772095c9a50256 0x147409544f581c2 0x18944eb822f0a22 0x20c00d81508257) (w 0x269448082950526 0xb7429585110a3a 0xd3c1c84151845e 0x1cc3b1877d069f))) (q (q (w 0xb7429584cb00ea 0xdf42a0477d895a 0x77420b80a706f6 0x12fc258820f0972) (w 0x5dc0b7820b00a6 0x4dc056878302d2 0x14b406f829101ce 0x12b416e852f09a2)) (q (w 0x29e1168225056a 0xeac08d88b700a5 0x116c1b184450142 0x12ec05c82f10692) (w 0x5a40ca821d04d2 0xa5c0d2820d0412 0x17b4307862f014e 0x1bc436989d10272)))) (q (q (q (w 0x10bc3fa866d0de6 0x135c2be851d0a22 0x132c3b9877d0a5a 0x1b7425682dd0a56) (w 0x89415a89db0dea 0x14e35486bf045a 0xa5405680df026d 0x1b743be805304ce)) (q (w 0x132c3b9851d0a22 0x12b415a82dd0a56 0x11c435486bf13b6 0x29e214840a80a7) (w 0x1bdc1c883ad11f1 0x46c05382068237 0x1dcc0b480df034a 0x132c48082950526))) (q (q (w 0x14ac288851d0b4e 0x8bc15a84ad05ba 0x204c37a86a90df2 0x6941078208814f) (w 0x29e05386be8237 0x1e7414983f90369 0x14ac296851d0b4e 0x19b4369815105ba)) (q (w 0x1be411782b5095a 0x7ac2d484910fda 0x1aa402980a7079a 0x16422040538d7e) (w 0x82a053c12f052e 0x5a4103415180b2 0x139426480a683bb 0x6940b487fc814f))))) (q (q (q (q (w 0x1bba148c2090416 0x26fc41743f98736 0x30c25844178d52 0xad425684168883) (w 0x116e28e89d6882f 0x4f431780e10fad 0x12b40298223082e 0x105e35f864d056a)) (q (w 0x1cc3b1809f0721 0x99c056813700ea 0x4e406f822310ea 0x14ac288851d052a) (w 0x14c11186a905ba 0x105c35f82b5095a 0x105e1f8893080a7 0x10b437d84470fc9))) (q (q (w 0xbc2202c405093e 0x116425144d788ae 0x12bc2c0477d8976 0x87410f877c8b03) (w 0x1e0e23886f48efb 0x237a053c0a70951 0x12bc3fa47d7804e 0x157c26d852b05ba)) (q (w 0xacc2f6842f0dba 0x193409e862f01c2 0x11a437d47ed8d7e 0x1ff615689e1095e) (w 0x1de444d828f0ea9 0x115437d84af13c2 0x1aa437e87fd0946 0x14c3f6864d137e)))) (q (q (q (w 0x6940ee44558d7e 0x114e1ac845283bb 0x123a3f6c4f30971 0x17b23fec27f07e6) (w 0x148c3cf86dd0abe 0x18bc15980e1052a 0x1be4117864d027a 0x148e35f86a908aa)) (q (w 0x1afc11784550df1 0x20b416c482f8d52 0x1aa432689bf041e 0x223c02c8290905b) (w 0x19344df88e7105a 0x111c43b42918d52 0x19e2416c4a30722 0x10e419987790c4e))) (q (q (w 0x175c37784a3088e 0x1464289879f0fd2 0xab422a86f9134a 0x1afc29189bf0522) (w 0x193402986fd0d52 0x127a148c139105e 0x97402986fd0852 0x10e60f2829105a2)) (q (w 0x20fc06f882d10e9 0x10e43be86f9045e 0x169c28e80530dfa 0xacc35482d90a56) (w 0x83c35f82910c5e 0xb440ae81888873 0x11560f481e31372 0x14c37e8405083a))))))))) (q (q (q (q (q (q (q (q (w 0x16f423884390522 0x18bc15982dd0a5e 0xa4a202c6bf0522 0x1be4117890103ba) (w 0x14ac288851d080a 0x18bc15986a905ba 0x77621c86bf0522 0x101637984d70945)) (q (w 0x144e0ee80530dfa 0x20fc3b980df1059 0x14ac28e85a70996 0x144c37c822f05ba) (w 0x14c37e86a903ba 0x1afc148862f0566 0x1274246842c83bb 0x127c4138454891b))) (q (q (w 0x128a22ac46b091a 0x12bc37d84550a16 0xa4402986fd0de6 0x16a2029c1dd0872) (w 0xc1c1f741dd82e6 0x22da148c3d507b2 0x12f425c85790762 0x6ac0d380150962)) (q (w 0x14442be81f504d2 0x8bc112822d0e7e 0xee448187ad0a56 0x10e60b982b5095a) (w 0x12fa22ac2150bd9 0x5c4041857b0356 0x269441f83af0526 0x1be40da822f1202)))) (q (q (q (w 0x169c3c1866d0da6 0xee429585110a3a 0x1bc433684550872 0xad437d83f70da6) (w 0x1aa402986910dfa 0x14041dc41b58d7e 0x1bf40b984550873 0x258a246c6f7035a)) (q (w 0x12e42bc841502ce 0x8bc11684b1097a 0x163c4b08293056e 0x14ac0b8816b0a3a) (w 0x6b415a83b90872 0x6d437b848d08aa 0x1aa433686f10da6 0x1afc02986fd0d22))) (q (q (w 0xfac19482fe82cf 0x15141d883d507b2 0x12f425f84b90af2 0x15f413480150962) (w 0x8bc112822d0a22 0x1eb429581ab034e 0x1d141dc84391206 0x6d60b982b5095a)) (q (w 0x147c149822f0fe5 0x6d2112c1f50a06 0x1bf433686f10da6 0x1aa42d4845507ee) (w 0xad411241b588fe 0x1bdc0d6845503ba 0x1aa40b3847f036a 0x1afc37e80530d22))))) (q (q (q (q (w 0x6d619686dc82cf 0x12e4076c0ed01e1 0x89605e844081e3 0x36c25f897d116d) (w 0x114c21d422d845a 0xf9449842b7886e 0x740fc83d7041e 0x112c21b4329802a)) (q (w 0xec62bc8153075e 0xfae03680690979 0x9a221cc4570945 0x14442be822d0652) (w 0x14ac0d581a70e7e 0x1bdc22a82db1396 0x12bc33686f10da6 0x11544e5422d82e6))) (q (q (w 0x5cc257822d035a 0xca622a8902845b 0x12bc194822f0459 0x1cfc412422d82e6) (w 0xa3422a844183ea 0x114e1168173095e 0x7d2246c41d0949 0x123437b81ad08aa)) (q (w 0x114c13285170eea 0x8b60b9822d055a 0x1a440b386fb0966 0x114e35f86a900a6) (w 0x69c25e83b10fa5 0xa5414980830356 0x144428e85a704ce 0x1b4c22a82db0a56)))) (q (q (q (w 0x5c4116866d0de2 0x5ae257832902d6 0x5ac0d6845b0525 0x59c37d84af08a6) (w 0x1afc35480530d22 0x5ae39d85b082cf 0x4f4116c9bf0c99 0x12bc43d82670272)) (q (w 0x114c22a86a90df6 0x1afc0b382b30c5e 0x21f20b3c0530d22 0x4f44df875508aa) (w 0x193409582b30c5e 0x1eaa095c6a9045e 0x8bc23f84f503ba 0x223c03185ec85b7))) (q (q (w 0xca6354822f137e 0xca416d82b313b9 0x1aa4326812b094e 0x1a4435f84690df2) (w 0x59a095c16700a6 0x4e431742db88d2 0x24021d8c2b30653 0xb64295851103ba)) (q (w 0x1aa4348845508fe 0x4ac16d86f90762 0x14e0b380530d7e 0xfcc25d412b88ea) (w 0x7761d6843a82cf 0x6d216dc5c713bd 0x24c43e3819d00b2 0x1074204830d05b6)))))) (q (q (q (q (q (w 0x6d63a0876b0de6 0xb6e4b681cf040d 0x1e6c20d445382fa 0x12ce191841a88b7) (w 0x130419185a10835 0x100a27ac9630806 0x14061d685d30b22 0x1304281c58d0521)) (q (w 0x1afc4ec86fc8a27 0x1f1c0cf842c8a3f 0x4dc10181ff04ee 0xa4c06980df0446) (w 0x6940e287790cbe 0x1afc15a86f30816 0x34e02984751026 0x34c10787e50859))) (q (q (w 0x1e742de84990822 0x14ac296852f0a3a 0x1bec35f82b5095a 0x1afc15a84ad05ba) (w 0x1bec37e84751316 0x1212069c51f00a6 0x168c1c083d3060a 0x23411487bf082a)) (q (w 0x154292849906ae 0x169c3ce85bd11f6 0x14b4297857d0b1e 0x15616e83ad0a56) (w 0x1b4c23a86f91316 0xad4256866d0de2 0x14c37d86bf0dfa 0x34c37b86f50a3e)))) (q (q (q (w 0x34e02984790d22 0x72420581df05d5 0x14cc22a83b8833f 0x67c20884990b9a) (w 0x7ac35f82b5095a 0x262c06986fd1026 0x14c23c86fb0256 0x1bc4369805481a7)) (q (w 0x15615a84ad0cda 0x1bdc02a84790de9 0x4ac37c898b01a6 0x1afc37e86fb0a3e) (w 0x156029846f00a6 0x1232069c4af05c1 0x83c053812b855a 0x154265852b01a6))) (q (q (w 0x1bbc07a86fb095e 0xc5436e40a78d7e 0x83c10481a50a02 0x1e7c3ac805901a6) (w 0x1bec25786f50e82 0x14c23a86f90d7e 0x1bdc265852b08f2 0x12bc3778053014e)) (q (w 0x12bc0da40a78df6 0xb420dac0550df6 0x23942e384a50272 0x17540da4293883a) (w 0xb720dac05308f2 0x14ac175c4af0762 0x12bc053864d0996 0x24e2053c6bf0df6))))) (q (q (q (q (w 0x83c02c8209106e 0xbac32680d3025e 0x16443f4883101be 0x14ac3a085d30f3e) (w 0x11e437a84cb075a 0x1be40da86f7014e 0x15402986bf08ea 0x34a053c6fb095e)) (q (w 0x1bec25784550b72 0x14a053c0a70d22 0x1de2053c0a708de 0x34e02984790526) (w 0x127c3a5835d1119 0x14c23a80d30ee6 0x29a069c0a700aa 0x67c44641b58ee6))) (q (q (w 0x14c23c85d5087e 0x6d4252849f04ba 0x4da069c05501a6 0x60c13a896b125a) (w 0x10a409c81e305a2 0xd441a5835d0946 0x10742118779111a 0x6d4053847501a6)) (q (w 0x1ffa0cfc05300aa 0xd742cc84a30a66 0xeb4446835112c6 0x11d423c86f90dea) (w 0x14c35f841d0dee 0x34c20880a7094e 0x67c3488055036a 0x7da02ac05308de)))) (q (q (q (w 0x6e421240a780ce 0x12dc26a80f881a7 0x7c4105804481f3 0x67e107805902d2) (w 0x9120dac21905c1 0xb120f1c0c70f26 0xb0c316425d89d6 0xb1617c88108527)) (q (w 0xbae035806f01f1 0x1fc21d8c33b0711 0x25c432343b98996 0x26fc05d85fe887f) (w 0x344d6445586ca 0x147e0b9879689d7 0x1fe2291c7151239 0x23f2292c21500ce))) (q (q (w 0x1aaa2bcc83f0f9a 0x44a2bdc6ef018e 0x1a8a2dcc005000e 0x135407b45cd81ea) (w 0xb1c25d40f7896e 0x10b40f4842489ab 0x197e3dc88ba8baf 0x25e20efc1df09d5)) (q (w 0x1d6432e467982e6 0x24339477d8d9e 0x3e380800f001a 0x1c2a0e4c41d0391) (w 0x3d4385477d8efa 0x244ce47838d9e 0xfc42124793801a 0x18ac07186c08f2f))))))) (q (q (q (q (q (q (w 0x1eae1b182f08f37 0x11523d6c8430bed 0xe94488445584c2 0x1f961d089368f9b) (w 0x1f1a04bc0971325 0x58445747c792fe 0x1fce0a188a88fe3 0xcd23fcc143133d)) (q (w 0xe9c48d43358782 0x10661e08418874f 0x116a1c0c2e90701 0xe7c4e6445b8782) (w 0x36e0a280da873f 0x257a3ffc3a91225 0x12bc143482d8742 0x210e0258392905f))) (q (q (w 0x21d606780cb0295 0x59443bc9730945 0x21f64d1865490f7 0x1afa447c0b71129) (w 0xbe438146bf8e9a 0x22be1b788c51153 0x237e31b80eb0e05 0x2302473c23f0299)) (q (w 0xde430b48c18006 0x19426348f98dea 0x17ec30f86ed1302 0x47a263c6fd0cba) (w 0x10c3f948fd92d2 0xae407082948087 0x240e0dc84ea8fe7 0x14e2488c17d12d9)))) (q (q (q (w 0xaaa29cc10301f6 0x1d72489c14d0296 0x41c29e475d80e6 0x2464474491b8206) (w 0x24b617c86e8923b 0x24de1558273026d 0x1c820eec33b03b9 0x2316462836f125a)) (q (w 0x1fc2488c21f1221 0x7260e4881903c2 0x24b610f817d040d 0x234a49cc14d1051) (w 0xeb44c6425784ae 0x1f5625387d491a7 0x1b7a4afc005110d 0xe8e1d1864f0752))) (q (q (w 0xfa4245836907ad 0x69c25e816d02a6 0x15f42de82970356 0x14bc11482330a3a) (w 0x85447a87d50a56 0x23d20d3c2b3094e 0x83410781a50ec2 0x21cc0c180750416)) (q (w 0x1b9431682b3034e 0x1b4435e86690dd2 0x1541d286eb0dc2 0x21c42378013094e) (w 0x11e423a80df01fa 0x1dfc0e4885281fb 0x18b430682b306f2 0x1d41d286eb0d7a))))) (q (q (q (q (w 0x257c09d813900aa 0x33c23780fd026e 0xb5a07ec4750baa 0x24f420581e9083a) (w 0x14ac39f81f7034a 0x8544828239050e 0x16403a813910e6 0x3f408587a112be)) (q (w 0x33c25388710baa 0x69e12c827681fb 0x1b8a07ec0fd0ef1 0x1b920d5c6530752) (w 0x240a0fbc6550752 0x66e105820d0336 0x3f2114c2c3118d 0x1b9207ec77308f6))) (q (q (w 0x17ba119c7030742 0xe8448643698742 0x11ec07e43d790a6 0x194e4bb862a81fb) (w 0x1d8627f83a90cd5 0x1f5632e83a90dd9 0x240e32985070fa1 0x1ba2482c10f0725)) (q (w 0x230a486c6590752 0x42443648c3820a 0x183246ac8d50726 0xe943754961874a) (w 0x18b24b4c6fb12c7 0x1ba437686eb0452 0x1de409c8055074a 0x1541bc89628453)))) (q (q (q (w 0x9cc15542298452 0x210c028893692c7 0x1541148960926f 0x1a2a4b0c7790276) (w 0x1af429583ad035a 0xe9416f86e50dd2 0xaac4398055042a 0x9d413982ad041a)) (q (w 0x424437813706ee 0x21b418d804b00a2 0x21c425388c311aa 0x11d407e886b05e2) (w 0x21b2139c7790ee6 0x42c1c988c3126e 0x1dcc07e886b05e2 0x11bc4b040fd8ef2))) (q (q (w 0x3f623a827301fa 0x9ce35e83a10d81 0x9d638583a10dd9 0x192207ec47b01f9) (w 0x17aa16fc6bd0752 0xe84318436986d2 0xea42f0468b8c5a 0xc6c1c7486f8bd6)) (q (w 0x11e407e431b911a 0x191c1d486a681fb 0x145424c43a981fa 0xd141784515894e) (w 0x6ac49bc88d11ab 0x2541ba49718ef2 0x1d863bc83030ec2 0x1f6e06f84a70fb5)))))) (q (q (q (q (q (w 0x1416282890f0eed 0xea4214840707ea 0x70c282497390de 0x1f6c16f89730816) (w 0xe440fb83a910de 0x6ac3bc88d5071e 0xa7c091811083ef 0x107440c8761094a)) (q (w 0xea614f84a485bf 0x1f541c8831b05bd 0xedc486847703ee 0x6ac46a89710ef2) (w 0x5cc47641ab8ef2 0x11cc0d583a283ef 0x8b622a822c8357 0x1b1a0d5c1ab0ef1))) (q (q (w 0x4e439086371046 0xf5c2cf42df8356 0xe8438243a384ea 0xd2444644558dce) (w 0x167e1d286ec8a0b 0x1eb23b0c3790c19 0x5cc3bb83d9075a 0x1ba41d087068ef3)) (q (w 0x1eb622487d08743 0x18b22cfc59f0df9 0x1e23eac62f074a 0x1ba23edc09f04f6) (w 0x4da437c6f9074a 0xb0c28a48ed91de 0x1aa41d286a6921b 0xe94307497181fa)))) (q (q (q (w 0x11b43b9460f8c1a 0x2ec47586bc92e7 0x25c407e8053074a 0x169c36a853a92ef) (w 0xdec1e084130736 0x24344b7852b06fa 0x4e434588910746 0x9d41d089750356)) (q (w 0xe841d687df07ae 0x25f609d81aa8a77 0x14ac2ac85a713c5 0xb7436a8671097e) (w 0x2c405c80eb01ce 0x8bc47588230566 0x21922acc975094e 0x1dcc0d580cd01a2))) (q (q (w 0x21941a383749303 0xd1e4c087730606 0x82c10684290751 0xa4016877905f6) (w 0x1dcc0d582f3127e 0xda407e886708aa 0x198434182fa8753 0xff40d282e70556)) (q (w 0x8c4208842907fe 0x127c1e1844b0446 0xccc1ae84350876 0x169c45b83a906ea) (w 0x1564139857d0b1e 0x4e434582f106aa 0x25f443488630356 0xe8422a83ad0ee6))))) (q (q (q (q (w 0x4c00380fd10ce 0x274c231891e8753 0x83c03a88e50946 0xb7417082fb055a) (w 0xd1c1d4852b050e 0xda417884a71302 0x1f7c431853b0356 0x11dc119897d10d2)) (q (w 0xd1e3b9847308aa 0x8543bb880f03ed 0xd1c08388f105f6 0xbc41aa855904e6) (w 0x21a409c868b06d2 0xe8411983ad12fa 0x1dcc0d5847308ee 0x3f4433886308aa))) (q (q (w 0x6aa0fbc77308da 0x24dc0fb42338272 0xccc0b588fa85f7 0x265c387820f111a) (w 0xbec389897f0e2a 0x7dc253847308ee 0x24f441582aa82d7 0x5ac3c3893685f7)) (q (w 0x4da0b5c46d03ee 0x21b406a83478096 0x42c461895f0726 0x6ac07e813b12c2) (w 0xbc40fb850502d6 0x21b21b4c16b10d6 0x257c1c982471012 0x183c4bb810b0592)))) (q (q (q (w 0x128c09c813b0faa 0xda444688c3108a 0x3f4178850510de 0x5ac43581f70356) (w 0xf1c140848e86d3 0xa060b2815f0796 0xe4c18f890b068d 0x6ac085816b01fa)) (q (w 0x11a443741f783ee 0x6ac09c87d512ee 0x7dc0b5860f06d2 0x1dca0b5c1ab0276) (w 0x25dc43741f788e6 0xe043fd43478faa 0xdf41e0839d0b4e 0x2434481852b0162))) (q (q (w 0x1a2c44888eb0746 0x8bc1eb827512ea 0x9cc07e88670742 0x7dc3ef81ab0272) (w 0x9ce3b9846d10d2 0x21ac178834906c5 0x111c26880d90142 0x2ec448854f0a5e)) (q (w 0x1f544b4837912e2 0xe9435e859f0466 0x3f4139847300a6 0x1702119c4730c1e) (w 0x20fc16f85f70db6 0x83428a80331342 0xc0c205802d0822 0xdd40a181a505e6)))))))) (q (q (q (q (q (q (q (w 0x37c09a8133100a 0xedc17883450722 0xb74295851d08ee 0x9cc0b584a7056a) (w 0x6ac07e82330452 0x76c06b807e8267 0xf4419a8269042e 0x13bc2a987bb075e)) (q (w 0x1334192866f090e 0xdf428885a70b7a 0x14c4329851506f6 0x1124463852b0a5e) (w 0x18ac36582c31122 0x1a8c36186bb0bd2 0xfdc25381330d9a 0xd94139837f02d6))) (q (q (w 0x4e407e82330452 0x23541c8407f8356 0x1b3c397882301be 0x4e403f86b90c7e) (w 0x8cc11482730356 0x39c25f407f81fa 0x2c405c881d0a82 0x18d41bd837d064a)) (q (w 0x153c3e8851511ee 0x19d41dd81ab0272 0x1abc11782b50dae 0x265c362871501fa) (w 0x8cc03f87190e3a 0x37c2ed87fa80ff 0x17f4295881d0b4e 0x129c15a813905ba)))) (q (q (q (w 0x181c117861d0356 0x187c304861b01fa 0x1fe139823300fe 0x4e41a340d788d2) (w 0x11b430781ab08da 0xbc203fc07f01ae 0x11cc1c8886b0692 0x1fc0d581f70216)) (q (w 0x156c1d587ba81af 0x1b5417785a70aaa 0xf041cd83250a56 0x22441bd837d0822) (w 0x1a2c1d1890d12de 0x25d40b581ab0272 0x1f7c1eb83a104ea 0x2152073c0d710d2))) (q (q (w 0x23540b28163048e 0x6ac08580fd0272 0x6ac0858391069a 0x70c29288728267) (w 0x1fec11182ab034a 0x14ac1bc85a70dba 0x21c416188910efe 0x6ac25381390faa)) (q (w 0x21bc4b4844902d6 0xccc099860f0b3e 0x35c073810b0722 0x24f2073c07f0356) (w 0x42c0b582ab123a 0x26c40fa41338356 0x70c01982150a4a 0x3f42538133034a))))) (q (q (q (q (w 0x2244295873f02d6 0x167c3ea88710586 0x204c4b9813908da 0x1fc073846b01ae) (w 0xce0d5813b0356 0xcc03fc3b70ef5 0x209a06bc77302d6 0x5ac3c380e789ae)) (q (w 0x239416841338066 0x171c20e81c908ca 0x4e40b58033104e 0x6ac23683b708ee) (w 0x101c17d41db8266 0xe441a2834d0e96 0x11b40ed810b0726 0x35c0b581ab01fa))) (q (q (w 0x209a07ec1330066 0xce019816b108a 0xcc00387db09e1 0x25dc08588010722) (w 0x5ac0d581390faa 0x3f4307886f01ae 0xce0d5813b0266 0xcc31240d78996)) (q (w 0x4ce019874481fb 0x1e520b5c0330e85 0x9a20d5c03302e6 0xcc42441db82de) (w 0x7de25786ea83eb 0x173a114c4af0e11 0x12bc39842338066 0xa4c3764273895a)))) (q (q (q (w 0xa4e256870a84eb 0xb7e2f981730bcd 0xbbe11e81b90aad 0xa9217dc15b0f2d) (w 0x274a177c2a705de 0x3ec49a4335843e 0xd360e0814a868f 0xb7410782ad1249)) (q (w 0x5cc4e0865486d3 0xe06019877086fb 0xb821cec0330b01 0xcc187436986d2) (w 0xe864ad8656861f 0xcc18a854d070d 0xe9642986ea8747 0x4c2096c0330259))) (q (q (w 0xcc1b541318066 0x4be019812e86d7 0xe1a1c5c0330715 0xcc1b743878066) (w 0xdc6019837086df 0xe321b6c03306d9 0xcc196438d8066 0xcbe019832e865b)) (q (w 0xcc2195c0330655 0xcc3a343318066 0xeee01987368753 0x22521e0c0331105) (w 0xcc3aa43c78066 0x101e01984a887af 0x1d0222ac0330ba5 0xcc44b44658066)))))) (q (q (q (q (q (w 0x12a601985be894f 0x226a14cc0330531 0xcc03044cb8066 0x116019804480c3) (w 0x22aa16ac03305a9 0xcc06044cd8066 0x134601988ac8183 0x26d224bc033092d)) (q (w 0xcc28044d78066 0x1456019851e8a03 0x22820cfc033033d 0xcc457451d8066) (w 0x1496019888e8a3f 0x23121dcc0330771 0xcc452452f8066 0xce01987488a77))) (q (q (w 0x1536256816b0679 0x1f322a7c4ad0e5d 0x11bc3fa86b50cbe 0x1964032846b0e42) (w 0x17dc374847f0272 0x69418a84008aa7 0x11444682070e0e 0xb641b882150666)) (q (w 0x152c29985910f12 0x1c9c37485510a92 0x19c0cd80448aab 0x2ec2aa87cd00b2) (w 0xb440cb827f0c36 0xab424782590a46 0x104421484270846 0x127c25186b505f2)))) (q (q (q (w 0x1c5423f846f0fea 0x11ac39088270dd2 0x155610480448337 0x66a2acc05900ce) (w 0x1c5417885f708ba 0xdba0cdc54f0aa6 0x8b432345538b96 0x12b437e422d937e)) (q (w 0x160625686b88afb 0x1c922cfc4ad0c3d 0xf1417845a7895a 0x1bb403385fa878b) (w 0x12b437645bf895a 0x173e0cf87cc8b83 0x1caa2e9c4690335 0x12b42fd45db895a))) (q (q (w 0x19541d386b08c1f 0x189c41f43a78dea 0xdc432386490666 0x139426487890262) (w 0xbe43e685510a96 0x82401381888c4b 0x191c3e282c48c4f 0x152c27288570262)) (q (w 0xe9a162c7cd0aa2 0xe9e35886c7045e 0x194e10387d70411 0x197e18a839f0ded) (w 0x4ba337c0650261 0x19d607088f50e6a 0x4ba345c7b9065d 0x22c29b46bb81c2))))) (q (q (q (q (w 0x139420346c586ae 0x1b5e03988ce8dab 0x14aa2dac1070b69 0x2c02646db81ae) (w 0x1c3e0d28802809b 0xca389c20f0465 0x1e3c42d4033895e 0x1cde0e188d08e3b)) (q (w 0xe3239fc33b061d 0x131432d47418676 0x1d161d687288e87 0x1d1e02a889f0975) (w 0x16022b4c5690719 0x4ec3b4474988de 0x167e05d80c70b3e 0x1d223aac4ad0d9d))) (q (q (w 0x152c3c483710b3e 0x169c17c87cd0e93 0x1642e0857d04e6 0x4ba3b8c27308d6) (w 0x1da43b9c55109ca 0xc3406f8135065a 0xcec149838f0722 0x9cc2e987710666)) (q (w 0x1dc602c85c10afa 0xdc42b2851b1349 0x167c2e982930676 0x15f4139846f0b02) (w 0xcac34f83708eef 0x145c28c87670b96 0x17043bb89a50d3f 0x11bc2c0859f0ba6)))) (q (q (q (w 0x9123bbc57d04e6 0xc3406f832b0f72 0x1f323bcc38f0722 0x158402287670b7e) (w 0xcec2148371103e 0x1dc42e082930ab6 0x10bc23588130b4e 0x11bc2c0859f0ba6)) (q (w 0x1ddc3aa857d04e6 0xc3445880448ab7 0x15f43e6832b0b7e 0x1de43b445bf8b82) (w 0x1e241b88333100e 0x1d542ad85bf0a96 0x11bc2c0859f0eee 0x15f4139846b0b4e))) (q (q (w 0x9ca2adc7710b82 0x156c17c85a708d6 0x26122adc5c10afa 0x24542dfc00d0012) (w 0x1da418683ce8ee3 0x1d9c3aa866f0656 0x15942b089a509ca 0x16042cf83710d3e)) (q (w 0x174c446833308de 0x183c2e0857d04e6 0x1d243f245818ab6 0x174c2c082930676) (w 0x176c2e0857d04e6 0x11ac2d342938ab6 0x15f4139829305f2 0x5b40d942938b82))))))) (q (q (q (q (q (q (w 0x194345866e8367 0x9cc23682928ab7 0xa4e25786cc84e7 0x1ca4396878d0e45) (w 0x1606257872c8afb 0x81a2cfc53305b1 0x9f424745a78c4e 0x1706257872884fb)) (q (w 0x1122edc4af1311 0x5642ed460f841a 0x18720aac15702aa 0x12bc31e4159895e) (w 0x3d43d981390c4f 0x11c42c0468b81d6 0x1d2629f882c8d3f 0x16aa3aac59b0835))) (q (q (w 0x1f2c1c184e706b6 0x24121adc3fd0b26 0x16023b4c1cd00a2 0x17544a4419b8336) (w 0x2ec35b4445888a 0x1ada3bbc4af0c3a 0xe742fc477984ce 0x57c0b185da8eff)) (q (w 0x12bc35b478d82ca 0x1e5625787228f1f 0xdc23b6c76d06d5 0x1d4402247978f32) (w 0x1eee1cc85368f33 0x14da22fc45f0c89 0xcac19682f700ba 0x14fc416839900c2)))) (q (q (q (w 0x9a202ec3150ed6 0x8bc11380370366 0x33406887790a7a 0xbcc17e8375015a) (w 0x1c5c3c782e90666 0x87c41a85da8367 0xf94022842d11ca 0x6cc1ec83d3138a)) (q (w 0x100c1fe841103aa 0x1742cb85190b0a 0x1a0438b863d0bf2 0x17042578315108e) (w 0xedc3ca81390ef6 0x9cc236847b08ee 0xcdc19d837f05d2 0x1dec13941b38682))) (q (q (w 0xfcc4ae842c83ab 0x10444a988a30976 0x165c20183fd034a 0x1bdc18a884700ba) (w 0x17442f685a903aa 0x1bc4194846f08fe 0x1ed402a86f30cda 0xdfc17482730366)) (q (w 0xd0419b833b085e 0x100c0d2884e80bb 0x5cc13485170b2a 0x3440aa88f1008a) (w 0x5563c780ad019a 0x5541ba893f0605 0x1e540ea85c1075a 0xa4c23d8477076e))))) (q (q (q (q (w 0x10bc1bf87b50d16 0x1ec090415581be 0xab405082d9065a 0x1dac17884a306c6) (w 0x16642cb853309b2 0x142c24f841107fa 0x17440ea86f7108e 0x1bcc09c862f0bda)) (q (w 0x554236847f04e6 0xcec02e83850706 0xbc202ec37f0666 0x9cc3c685810ade) (w 0x2aa03dc05d0ba6 0xd8c222809304ae 0x10741b282f108ae 0x1ec2c081390276))) (q (q (w 0x1742e9878d04e6 0x11cc3da407b8666 0x1742e9858100f6 0x24c41ed87c680bb) (w 0x7840ad81e71032 0x10742e384a505a2 0x8a409c8807111a 0x23343e6407b84e6)) (q (w 0x4dc0d2805907fe 0x24c04783ad0556 0x1c1438186ef0206 0x96c44682d10156) (w 0x128c41384110846 0x4e41788363093e 0x142c236846b0ba6 0x4ec199805d00f6)))) (q (q (q (w 0x176139878704e6 0x23e00580511281 0x1b4c17e80390961 0x16cc2a387e5065a) (w 0xe1c0a2808906b6 0x14fc236843b071a 0x164c2cb87cb0ed6 0xc5423f83ad07fa)) (q (w 0x1f9417a85a88143 0x39407483970732 0x1dac29f838d070e 0x18dc33b870d062a) (w 0x1eaa055c6d90272 0x20ac24e809f0126 0x1b1c15582a708de 0x24e1e480df11be))) (q (q (w 0x15b43b385590659 0x17cc2148093071a 0x10040d2846b0272 0xc5405080ab0b2e) (w 0x11ac208847f0922 0x9cc02e85d3085e 0x2861e482f08127 0x1d9c16c85cf04d1)) (q (w 0x15942b085330a36 0xab405d82f906e2 0x128c35586ef0157 0x28422e846f08da) (w 0x24c381813b0c22 0x24e139805d08d6 0x128c35980ab0ded 0xbc422e846f08da)))))) (q (q (q (q (w 0x24c38f813b0c32 0x174235841d0792 0x23c443409384e6 0x964168810b079e) (w 0x11bc22e84a3091e 0x1074213809305e2 0x9cc09c83c90846 0xbc2047c5d3085e)) (q (w 0x24e34a849f0796 0x9ca055c3cb0a15 0x212a047c08f0126 0x1ddc1b8826905e6) (w 0x39626187890f1e 0x8243bf81ef0089 0xcb40d280590ab2 0x3942c9854b0802))) (q (q (w 0x23c09d805d08f2 0x6ce23b87b48243 0x75618a808f0242 0xe434587bb01ed) (w 0x22417282fd05ee 0xcb41c68387028a 0x1dac29f843b0656 0x164c2cb83c30f96)) (q (w 0x1e541d683fd0b56 0xecc208831503aa 0x109c21483550b82 0x49c1788827093e) (w 0x10bc139878d00ba 0xe3207bc08f0452 0x14fc1ae854702aa 0x16b42d7874b0ece)))) (q (q (q (w 0xeb42d584350822 0x204c3bd85c1062a 0x9cc217805d079a 0x3dc223808f0452) (w 0x114033832c83ab 0x83c10f854b0efe 0x176c1f8842d01ca 0x1a2c1498479059a)) (q (w 0x9cc09d805d02aa 0x170418a842f0766 0x3943da4155811e 0xb342ed847707e2) (w 0x15ac149827308f2 0xab40aa838d0af2 0x111c09d805d094a 0x7543ca84790f1e))) (q (w 0x170418a842f0766 0xbc4231835d0452 0x9cc07b808f0f1a 0x109c214812082ab) (w 0x7543ca81550822 0x170418a842f0766 0x1e540d9808f0452 0xaac08f03aa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,981883686357368922),(8,1053922586415644778),(23,16617053857904989653505839888341221385),(25,16979533912),(33,247610677356250354299502420008),(34,1425454),(35,86871821639814),(38,96768768565387),(39,7490215850328657715346),(41,117660227911766),(42,14362820694),(46,87419832131663),(48,1504258905692315655),(61,1117008166980165722),(63,139103993282775),(71,136899869024335),(73,16980582636),(75,103366643605651),(77,103366643761299),(80,1941716),(81,3166841946425577600608726120151796729356886022),(82,1135007722015465502),(83,11142189231282564972561),(85,16980582645),(96,70372703993885),(98,2974039),(100,968389381894381715),(105,76170960756886063776391339),(107,3383424),(109,2028404386284037923462673126735878),(114,69955653890236905459075237874045214802),(115,139104530292964),(118,117570471193471488694116358),(119,122407096840658888262115334),(120,16616688732437931716369072554770653190),(123,9002992980108860350543),(124,1825580289944514897476308764278790),(126,1048636),(136,837756402579759239),(141,96216797290539),(142,103367622207080622914215958),(143,76171477274750966398550184),(144,315820422545269556918508778894506003652682),(149,16980467773),(150,157232243359766),(151,157232243359758),(152,157232243326990),(153,8389091376),(163,29922832695026112912244742),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,96768768655375),(169,14905419600110310195234),(170,8634058098634669318223),(171,95117554827398),(172,136349643448344),(179,9187528005080359206998),(181,2842752),(182,2089335797133173826439968242941962),(188,10847144907794660253719),(189,10847144912192706764806),(196,1035927981128999046),(199,891425031574011810672575840326),(201,15975348768584749072392),(205,16241401970),(206,128104850071694),(207,3288653839),(211,6973693518111768363158),(213,4722830383870988599310),(218,175930450714641),(219,10994736881380184383498),(228,76473708765686172845818030),(229,1053944579064430763),(230,1053937981860438154),(231,1053944578930204810),(234,8043496559404334768207),(237,1396172513025007638),(238,111829881547431942942285874),(239,1026919682966642856),(241,391843407506694170),(250,68723436568618),(251,16644055118),(258,833262149740863630),(269,247603725700719154157431570448),(272,97318457401512),(274,117570471175457090184601610),(276,136354072633434),(278,963870386419859479),(281,8590426160),(282,11289668611578937106450),(283,2312442300355490579888528234397714),(288,1094477526070542490),(289,9003105586046356021395),(290,1288077325875011610),(291,1089971177462849682),(292,1089973376486105234),(296,8375664084311025746090),(298,14647165200672710262850),(299,16980025523),(302,2515266397298923014271456770277404),(313,2064513),(314,138548934721597),(317,1058448728716075162),(318,1121530463204581529),(320,136904567079064),(321,136351858475181),(322,136351858475160),(323,175930450763793),(328,108816532174561988472799270),(329,136351925149754),(332,576493191252230170),(334,9335147000265996673211),(347,921139219441970303187357696050),(354,40213893406998890316393700931575922702),(361,138551150198940),(362,4722884455657577693222),(365,8633913992795529773222),(367,1035927973007777808),(373,14955417426364607916704153666395979791),(375,73450656103665879947215002),(381,1135035764461404329),(383,12027664488512367419398),(389,175930451402811),(391,576511335945879578),(395,11812053097),(397,14698561675),(405,183623744045126),(406,183623744045070),(407,183623744012302),(408,1504245711217672206),(410,96218609991815),(414,104576695564619044209549341),(415,12618090908207934595091),(417,12470404365078758055954),(419,7932942221043364503687),(422,842269349062525062),(423,133605360877715),(424,1089999767382704340),(431,7859263338288086687922),(436,1441254696841199744),(437,1540279456911474758),(438,1540279456911474710),(439,1540279456911376406),(440,1540278906820018198),(441,8080642289266014240910),(443,1139531116543705242),(446,69519064483545852848431127),(448,3440768),(451,1558296054712647754),(452,12765709898993713274909),(453,1558296054712582170),(454,1558295504352788506),(458,986399381686542483),(462,991280),(463,100953940049925980071518222),(464,8634058098081557733406),(465,3948017612972844769294),(466,1135043461780512846),(467,569517102465632846535715504142),(468,70370824732686),(471,194620672491619),(472,104576695600647841765384221),(473,16242262243),(474,15705358563),(475,1859799),(476,8590319633),(477,8389001245),(480,68727597850712),(482,1859796),(483,1288061931101593622),(487,120410080764063),(491,70372435574806),(501,122406174417886809864421391),(502,1621353597059530792),(503,1621361843598065704),(506,8080516174183870578843),(508,8043744255183340355613),(514,1139544310750347350),(515,3539072),(523,1139539913844588713),(524,32947139636544433371283490),(525,1639378441399271468),(527,1135044010999939241),(528,139103993028781),(530,1135035764528513196),(540,139104530112700),(542,1103515515208163498),(543,819741997224288271),(544,576487143736950822),(553,70729023460506727251017897),(554,3408000),(557,37480722140563735033741346),(559,139104932536501),(562,3506304),(563,13651113095330338922551),(582,16980467900),(587,576529479565672540),(595,3473536),(596,38690090862199362336251929),(600,14351864145614343323654),(601,1639378441399263276),(602,14499438098204019736582),(603,14647012050793696149510),(604,14315123789751604543522),(605,963869287847886934),(606,14942159955973048975366),(607,15089733908562725388294),(608,15089887040847405711394),(609,3449143),(610,1139547606466412574),(611,76170813101852736277676120),(612,3547451),(613,70370824765462),(614,576524531696156754),(615,3547409),(616,1288059732078313497),(617,3547417),(618,64684505060910222651138134),(619,10552519480646496935950),(620,3547421),(621,3383583),(625,1396179110094872614),(626,3547423),(627,921139219441970303187357958226),(628,21475860539),(629,1026919682631098536),(630,14499591248083033849922),(631,3187043),(632,120407194755214),(633,3186983),(634,4036603678768488501333539082732380446903304226),(635,3186987),(636,3318099),(639,711649014735487006),(640,4722884455657577725994),(641,123323642009937538569273382),(642,133606368043221),(643,138548934582331),(644,3547439),(645,139104933028068),(646,3186995),(648,3383607),(649,59485386955573298366970991795922845730),(650,4722830383871055749134),(653,3547447),(654,576504185093275665),(655,846820508149126327687409426454),(657,1089970077414260850),(658,10551929455767118389273),(659,9150404784419448447030),(660,1035908187906162790),(663,103372086837060417840930838),(665,3547457),(666,1089951383434608754),(668,6899798441129537486876),(669,576510784042164246),(670,1116972981198831736),(671,3514715),(672,15052993570294320398402),(675,12322906983029065572431),(678,4612167953620597465117),(679,138554706501746),(681,1932092624492609558),(682,96768432914478),(683,1026919683100868776),(685,355822855549796369),(687,1288072926217846801),(689,15089999657227509891106),(691,3383643),(692,1292583126337929242),(695,139104530301141),(697,175930450862109),(698,355822855549829137),(699,175933739761724),(701,8043744286519219970071),(702,896343550772709526475916542026),(703,35063091988392191936053318),(704,136355683246194),(705,3481959),(709,2434173910989802242703662124556335),(711,3383659),(712,3416427),(714,3481963),(719,29058629680),(721,2454431560583041301546289728946210),(722,1053937981860438171),(723,8486322025807343861928),(724,8053899350),(725,35063092006408789468790858),(730,1058448728715944075),(732,981871590655615111),(734,3449209),(735,8412526041763293757582),(736,136355146375274),(737,576519582283063310),(739,16980467893),(740,175930250043445),(741,3514711),(742,6863008500583537827867),(744,2040035),(745,16711164018),(746,1859767),(747,1135035764528619696),(748,8486322025257252348046),(754,14315123789751940145186),(769,684627416971264024),(775,93469629595694),(786,298118261665433864965397102006023586234382),(787,136349911883804),(801,238052857839664),(809,8597218666330316988586),(815,827014676889547573699067600910),(816,2170465435547780508135207559380998),(818,819735405792378934),(821,80273610948686),(823,1288072926217814033),(825,981864992377716826),(826,4722632221638019751950),(828,108203104088588605979025455),(830,4612231017210325631005),(831,139104597008541),(833,792729753094414482),(835,1135006073687965820),(838,175930450862133),(839,14905419600110645796898),(841,102816485294234),(842,139104932954325),(843,819754099772031030),(844,15089887040847741206545),(845,1049465718582927530),(847,136354945048690),(848,129208186962093),(861,1288061931101593614),(863,9150548933144977547322),(866,16617236416925606785221221818539524102),(874,2351232),(875,788225053955448971),(877,2629760),(903,770185909051547674),(905,11879317564),(910,12655042961845294653465),(921,2941249),(922,2629919),(923,71032878246906568029356166),(924,2028466290842674116885172300431366),(925,29059186736),(926,3088705),(927,4722884447410435317786),(928,12765664862997775466522),(929,1139505274328907806),(930,9150638968851158327395),(931,9335174015263536644182),(932,15827788350986566361114),(933,1139547061408858324),(934,9150422813659485626426),(935,1855553423341944936),(936,1058448728514674830),(937,11142297321521979711530),(938,1747464832456163372),(939,11806898077663377440827),(940,1288079525166702606),(941,1094477525801844870),(942,7932924206644854997131),(943,139104060137629),(944,684613669787197518),(945,963850593868234838),(946,76168193357941247314985006),(947,3481935),(948,8634062617630479843499),(949,3514703),(950,35063091961362347096424518),(951,2580767),(952,8670996634326321660046),(953,184170278240270),(954,3481903),(955,9150404799263660498967),(957,139103993348314),(958,86447494243346119557873678),(959,16643391504),(960,2629943),(961,9298140900131283918875),(962,4722848418613416312911),(963,2072805),(964,3449175),(965,1089973374874959933),(966,16644874369),(967,136351656714294),(968,1058449279075868826),(969,1026919682631073959),(970,136354877939814),(971,1508753709428424726),(972,1058448727910498350),(973,8043618171433854951451),(974,3416445),(975,3514655),(976,986391133402873998),(977,842260551895662682),(978,1058448728581857446),(979,842269348257251467),(980,1062978718233223343),(982,563016481593065532),(983,3416411),(984,34759975017706604842237978),(985,136350046101534),(986,136353804197974),(987,139104127508690),(988,2744607),(990,270246217433530390),(991,1630361895557636173),(992,13318999609771288756258),(993,8633787858466026315806),(995,1117022465396441256),(996,8486340030308973068315),(997,3449203),(998,1504258906229694478),(999,846779546565034131),(1000,68727262117948),(1001,7651246166),(1004,4722884429816101527578),(1006,8633918497494601515146),(1008,86866720579599),(1009,129207314366603),(1010,1504261105521385542),(1011,9298275992726473170974),(1012,3416435),(1013,120410952908947),(1014,10884029392041627942946),(1015,21476286592),(1016,1139547061408465069),(1017,11585118260681968443421),(1018,8053997654),(1019,7651115062),(1020,247606446115881703097323814922),(1021,13651153631026661179442),(1022,136905573605529),(1023,576504186167091222),(1025,576493741612023834),(1027,120410617634975),(1029,14429388878),(1030,8053768270),(1032,13208332681418425950255),(1033,16242229475),(1034,129207784136843),(1035,129207784038539),(1036,139103993348266),(1037,16980476021),(1039,1058448728581857422),(1040,175938840035445),(1042,27649900592),(1043,16980541675),(1044,76473192009122789901680778),(1046,12765628834750780792858),(1047,175929981001745),(1048,916185046192895401651203825762),(1049,120410617634963),(1050,16980476085),(1051,139099966382222),(1052,842269349196808334),(1053,96218677321870),(1054,73146911988722182323912850),(1055,11585073225236054728730),(1056,657603620183785518),(1057,120406859178123),(1058,1103514963975757970),(1059,65977879126102),(1062,986391134678106271),(1063,8929066404872709161106),(1064,1914089222441812010),(1067,3449191),(1068,851282596235452572),(1070,113643749973274493660618777),(1071,1914089222441615402),(1072,1914056233065988110),(1082,824252750724522122),(1083,139103523274933),(1084,8486186851289478258712),(1085,16980082869),(1086,1035914781552861214),(1087,1288077324264357913),(1088,134702725243050),(1090,14698102859),(1091,128657558552714),(1092,13761721467540317995042),(1093,16980541613),(1094,15705268434),(1096,21475860509),(1097,986391685037965471),(1100,10552523946314583957535),(1102,139104597008565),(1103,139104932552885),(1105,76473487157030168680571050),(1107,64684246680382504069873798),(1108,8486484108109022879815),(1113,139104932954340),(1114,13651153627726985224245),(1115,13208413748962376736809),(1116,11437508310083813433366),(1117,1288077325875011598),(1118,10551947485560669921311),(1119,1094477525197996179),(1120,1338782651207984607975840436797446),(1121,120410818732179),(1124,1139544312226742453),(1125,16980582581),(1126,2974031),(1128,8486322025257252274310),(1129,109412029908202684592807978),(1130,125359024169171),(1131,614092012594657280801826586802),(1132,6899902026121131114550),(1133,1058470171877130378),(1134,1094478076094660755),(1136,1040428282691272873),(1137,1288079523287638030),(1138,1139547060603052205),(1139,842273747645841542),(1140,1135011021960085660),(1142,6604650535400697315462),(1143,98416425255046),(1144,8929066404873044705419),(1145,788210208669253766),(1148,8486466127797655748697),(1150,76171477274750967270998184),(1151,1878064824006098994),(1152,1396179110363324454),(1155,986404327542382734),(1156,12617969311018801094687),(1157,963870386017198219),(1159,10603585551),(1160,100617059377291),(1161,842257802512646278),(1163,837756402579128347),(1164,129207784284330),(1165,9150427321111833264248),(1167,8412526042313250930856),(1168,71333560152741101678542877),(1169,846779545692659851),(1170,846779546095444138),(1171,846779546095444141),(1172,136899801301022),(1173,846779546699489450),(1174,100617059385513),(1175,8670996655217579475082),(1176,139103993397424),(1177,101716571013289),(1178,968370137823658119),(1180,626468388938715869480406302854),(1181,8080642281020750913695),(1182,986391685037899935),(1185,8486321992267675230262),(1186,833262699832221838),(1187,8670987648018593210506),(1189,15235178663),(1190,96768768532615),(1191,129207784300717),(1192,1053944579802652841),(1193,1139547610761617589),(1194,1139514622124212376),(1195,76473745614134473083134110),(1196,139104932921525),(1199,128657558552711),(1201,842273747041992855),(1202,9150548930945954291766),(1203,74959009283906837427200087),(1205,986380138286637190),(1206,96768768655499),(1212,13208386729564038815782),(1213,96768767614991),(1215,1876144),(1217,74962108706231131907154087),(1219,6789226075725204021383),(1220,1116991675178483832),(1221,9298249001915302977622),(1222,13355924648408021327914),(1223,1058449279075877039),(1224,1058442681200779430),(1226,13651113095330339184727),(1228,124806650757288),(1229,8412557571359201657000),(1234,1396179110363324438),(1235,1139513522210095258),(1236,1441222257891737629),(1237,1053941280395296874),(1239,98967590600782),(1240,1035927975088218151),(1241,981870484633411611),(1243,963853886832238615),(1244,70729023428980979902242951),(1245,711654509138894875),(1246,7896044219949998620695),(1249,1035926881885814886),(1250,9150620988537844391975),(1251,1094476967924981783),(1252,1396163716931960863),(1255,1121498023584800846),(1258,8744598960837414461610),(1263,963869288183488598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69402280a70efd 0x105c20687a9041e 0x10842da8999063a 0x269413382930446) (w 0x146c23b87b50eee 0xeac21a85b10a12 0x554231841d0ef6 0x1e5423c878f05e2)) (q (w 0x1e3409d805d03aa 0x3dc2238273011e 0x160c2c4818e814f 0xb9c18885ad09da) (w 0x10d41df84830612 0xbe42bf876d0b56 0x7cc30740f7875a 0xffc02c8169034a))) (q (q (w 0x160c2ca87cd07b2 0xb620aac2f90ece 0x17e427385b70d32 0x10ec2408145049e) (w 0x14c42b085ad06d6 0xeb407b83c302aa 0x23c02e849105f2 0x20fc14940f784e6)) (q (w 0x14841c983cf01be 0x4843c780e5061a 0x10a407b879508f2 0x17041d98411084e) (w 0x209c24f87b5055a 0xd541ae83450946 0x29c1bf807b05e2 0x1e3409d805d085e)))) (q (q (q (w 0x1a7c03dc273011e 0xbe43cb40a7811e 0x11d43da85470eee 0xbc428284730452) (w 0x16043c6813b00ba 0x23c2e0879500f6 0x1ec2c080e7014e 0x176139808f0f1a)) (q (w 0x22342be83150451 0x104421383e30b22 0x129417984dd06ba 0xb3c2ad866f0946) (w 0x1ecc178813f0bf2 0x1704139878d00ba 0xa4c13481690766 0x56405a819b134a))) (q (q (w 0x1ee02e87b30f1e 0x1ec20e89550949 0x9cc0cd89a50526 0x1743d98159016a) (w 0x1ee23984af0f1e 0x56405a866f0bf1 0x12bc02e87b30f1e 0x1ee03d85190f3e)) (q (w 0xcb418a807f0b81 0x8a447184e10ece 0x1743d9806504e6 0xcb43dc855e80ff) (w 0xe3c1c8830d01be 0x18f4178807f068a 0x12bc2fc8065027a 0x1fe02e87b30f1a))))) (q (q (q (q (w 0x1ee03f847b00f5 0xcb203fc4af0bf1 0xc3406f808f8ee6 0x1e3a053c38f0722) (w 0xf8c23c81691392 0xbcc17c84c30f2a 0x37c097857509be 0xecc03f807b0f6a)) (q (w 0x127c21388270692 0x1743d980a706ba 0x396139878d05e2 0x1e3c1d684790f29) (w 0x16443f488bb1062 0xcb42a8854909ca 0x17040728393061a 0xd741a488270336))) (q (q (w 0x1ed402e87b3014e 0x1e34178827300f6 0x56409e862681cb 0x39e09888e3016e) (w 0x111c1d589950335 0x1074413877b0ade 0x1d9c19683150b82 0x39c26e84e10fd2)) (q (w 0x1ecc17880e50452 0x1ed4139878d00ba 0x19403f407b80f6 0x1ee02e87b300f6) (w 0x1fe17884230d29 0x123c12c8945123d 0x108c21384290946 0xbc4459804508ba)))) (q (q (q (w 0x9cc02c8787121e 0x72a072c07b00ba 0xc3419840e78ed2 0x11406382c481ef) (w 0x247c4e187470d2e 0x11ac2e9842f01ca 0x222c2628429104e 0x11bc3db834500ba)) (q (w 0x22cc213848f08be 0x1ec3c382f108ba 0x18941d3412184e6 0x8b409f82cf00aa) (w 0xd14237812104fe 0x109c3db82ad091e 0x117423588b30946 0x9cc3c385d305e2))) (q (q (w 0x486072807b00ba 0x13844138767073d 0x1ac417888bb08ba 0x48407287030dea) (w 0x56c262846f02be 0x55603d827300ba 0x8b4071813d0c51 0x4c445d812f0af6)) (q (w 0x1314237812101ca 0x1ec139805d02b6 0x13843b387cc82b3 0x1520acc0e502b2) (w 0x57c02e827312ae 0x5520cdc07b07e6 0x1ec235819b02b2 0x1fa0aac07b08da)))))) (q (q (q (q (q (w 0x1ec139815982c6 0x109c4ac89aa8337 0x1a5a0d9c093083a 0x1d1c27282591176) (w 0x11bc23685510946 0x1174213832d091e 0x17426281b3062a 0x1ec07281550336)) (q (w 0x10d2050c0a104e6 0xcc42a487e91036 0xcec18a83ad05f2 0x3d42b487588397) (w 0x270c4a986c683ab 0x75419d85a883c3 0xc54235847f03c2 0x17426285d30366))) (q (q (w 0x28407281550336 0x23a02ec27300f6 0x11b43a3408f862a 0x6cc050805d0396) (w 0x3942e981550336 0x1ea02ec27300f6 0x3a050c2731196 0x17438080a100fe)) (q (w 0x9cc03d812102aa 0x9cc37188b280bb 0x11203dc05d03ee 0x1fe145858b12a2) (w 0x1a9c10a89b10f79 0x85c11388888143 0xcec16c826709ce 0x1b7c299851b0f96)))) (q (q (q (w 0xffc1c985990b26 0x25b40d2829f063e 0x1af405080451266 0x1a9c30680bb00fe) (w 0x11bc0c589cf032e 0x10a44d7848f101a 0x1ec2088423084e 0x1b9437382ad075a)) (q (w 0x11ac2f588270946 0xbc4465835508ba 0x19a436886e10922 0x1b8c0fb85d3095e) (w 0x209202ec27300ba 0x18c097407b81ae 0x28602e807a80ff 0x1741d440e5841e))) (q (q (w 0x55619d83708243 0x35a0cbc8c305e1 0x17407e419b80ba 0x249a0e5c2ad0367) (w 0x1edc24f41d5843a 0xccc406833b0dbe 0x8bc21b843b088e 0x1a9c1c087cb08fe)) (q (w 0x192a0f0c05d08de 0x20c406f810b048a 0x11542c883810f96 0x1a9c02e84650f3e) (w 0x1ba40f086bd08de 0x20820f0c47f101a 0x79e02e80d70a56 0x133419d81e10dbd))))) (q (q (q (q (w 0x17423f880d03ce 0x11a437483ad0dd2 0x1b9a0f0c46b0dca 0x1b8c28581e1104e) (w 0x79e0e1836883c3 0x1ebc0f9c05d08a9 0x8a602e846483ef 0x8bc127c05d07ad)) (q (w 0x9fe02e84cc84e7 0x1152149c65f0659 0x17411942c591fe 0xb663b384a6859f) (w 0x79c02242f5865a 0x12ea194c05d050e 0x81c47083dd0d42 0x129a199c1c313be))) (q (q (w 0x1e7c114434190be 0xb2c26a435b825a 0xdae107839c86c7 0x129a014c0290601) (w 0x67c13443018b2a 0xe1615680fc8707 0x1741cfc3b90bd9 0xea602e8514874f)) (q (w 0x8da1e7c09f048d 0x93411b43db810a 0x2634219838c846f 0x1b6c0f343dd862a) (w 0x108615682ce87e7 0x10ce16488810941 0x21da222c1c31031 0x35c29582dd055a)))) (q (q (q (w 0xa41f144578de6 0xa61f881810416 0x6e401484570975 0x14c06b852b06d2) (w 0xfc602e839d041e 0x6941ff84110949 0x165416e8369055a 0xeb406b84a70a56)) (q (w 0x1be402e83f10dea 0xfc602984450dee 0x10444a981670859 0xda40d281b907fe) (w 0x165406b852b00a6 0x14ac3f7805d094e 0x1bdc37a83ad01ae 0xfc437d846b00ba))) (q (q (w 0x59e02986f9088a 0x20ca1f8c3cd0b51 0x1d8c18e827b013a 0x2494013881704a6) (w 0x103c214881f0f4a 0x251a222c1c30816 0x1e4431788150202 0x1e7424c82ad0586)) (q (w 0x12ac10782e10a5a 0x14c0e1840b0822 0x238422284ba88af 0x14c4a781c308ae) (w 0x10b44ea8424888b 0x121c39e836888af 0x14c1b5845707ca 0x1bf422286fd0956))))))) (q (q (q (q (q (q (w 0xf9406b874e88bb 0x6e41b5845f884a 0x12ac4c5844508ba 0x59c37e805307e2) (w 0x70c0dc845e87e3 0x111637e84ab00a6 0x194c0ad83f30849 0x12ac02984450b4e)) (q (w 0xfc40b3836b0dfa 0x1176107807a87e7 0x103c18682f50db9 0x169c104841f00b2) (w 0x12f418c86dc85eb 0x5bc20a823102a6 0xf541ff8437003e 0x16543e583d30496))) (q (q (w 0xe041f284bb0b06 0x107c1d68501094e 0x70c0dc86f7084a 0x17422e82f5034a) (w 0x1aa4369866d0de2 0x59c37e80530df2 0xfcc37d83f10dea 0x150417b86dc803f)) (q (w 0x5bc20a84130982 0x16541e983d507fe 0xeb425383e50b06 0x70c0dc86f7084a) (w 0x1bc402982f5034a 0x1bd435486d30cda 0x1bec02e844d089e 0x17422e86fd0892)))) (q (q (q (w 0x1be40b383f1003e 0x59e1b586fa803f 0x9ec3e883f507f1 0xab41b182530c5e) (w 0x1bf44c58167124a 0xccc23586fb02ba 0x7c1d981c31026 0x1074219416780a6)) (q (w 0x204c19981c302ce 0x7e029801f0766 0x17400f839f0d21 0x59e1ce86fa803f) (w 0x7a129c3150681 0x128a17ac1cb080a 0xa8a199c05d070a 0x22421a0c2a50b4a))) (q (q (w 0x4ba1b1c05d0db6 0x11c408f439f8daa 0x1140ea89250386 0x14c17a801f074e) (w 0xc6411241d58396 0x1b742f6864d0a3a 0x1d8c25c840100ea 0x90c16084950b2a)) (q (w 0x111c22881b3094e 0x6740d284450dee 0x1bc449281c10386 0x7c35486d30cda) (w 0x14c17a86fd00ba 0x7540c586fb0396 0x6741d38690833b 0x17422e801f08d2))))) (q (q (q (q (w 0x7c2348166833b 0x1742034167841e 0x34e069845683ab 0x134341810300ed) (w 0x110c40b42438412 0x9c121827b0eb6 0x34c0e182070412 0x59c00f82f5033a)) (q (w 0x7e02983a70d22 0x9e16582c7123d 0x14e19d83150719 0x59e35586a70d66) (w 0x14c32c419d8d6a 0x14e325864f0cae 0x1d5a165c0c10d45 0x1a0c34442f580ba))) (q (q (w 0xa5c10781a5035a 0x101c26482b30182 0x30606f86b30d46 0x23ba14bc13b1215) (w 0xfc63a8827b0056 0x70447884710bb1 0xfe6299857687e7 0xf8e23883b307c5)) (q (w 0x7c46d816b0339 0x624238847707c2 0x15ca0b5c20d1076 0x1c3c0b5440580ba) (w 0x2c35182b301d6 0xe1a0b5c6ab00ba 0x1ebc06c819d022e 0x4742b2855d09a6)))) (q (q (q (w 0x1ad435b89650676 0x7c303847108d6 0x1aac35986a7062a 0xdbc223871c81b3) (w 0x17435b896511ae 0x263208bc01f0c0e 0xcec1d68371018a 0x45c062c4690d6a)) (q (w 0x69406c86b105f2 0xfc4155801f0d66 0x2b447780cd0132 0x5ac46c813b026e) (w 0x13c400586a70d56 0x242c02883728133 0x42409b813b0bb2 0x200c0d288d0822f))) (q (q (w 0x199408b86ab01d6 0x1a8c159805d0132 0x229c389804c81d7 0x17415980eb08ee) (w 0x13635180990cca 0x13446c83f30f4d 0x362026c0990cca 0x1d9c3f2409992be)) (q (w 0x7c4b2836f0ac2 0xbe44af86ab018a 0xfc435980990d62 0x7c05680050d4e) (w 0x83410781a50596 0x344015894d00ba 0x26602681370276 0x10742e382d10949)))))) (q (q (q (q (q (w 0x46c40140c5906e 0x30406286b90266 0x13400386a30566 0x174314809901be) (w 0xc410c81928183 0x136421280a307ca 0xe6c161882d0ae2 0x198c35286ad0d72)) (q (w 0x104449040318d66 0x159c2c7882d0802 0x17417140a3862a 0x111c2d18486818b) (w 0xe6444f84a30d6e 0x17433186a5072e 0x232435a40d98496 0x100c20083ad0822))) (q (q (w 0x1a5c018830101d7 0x6940dc829f062a 0x37c40f82090d66 0x220444e40318d62) (w 0x45e0fe821d0d2e 0xb0c41686430ae1 0x1acc08b86b90736 0xb8a08bc20f00ba)) (q (w 0xbe415683d90e66 0xedc4a5801f0546 0x7f408b89470756 0x5fc3588031041e) (w 0x143538169030e 0x1742f380df0026 0x1d22009c6ab0c0e 0x3ac15f859701b2)))) (q (q (q (w 0x16ec2958315018a 0xf941f140318146 0x7c3d8848b05e6 0x11dc35a86b712ca) (w 0x36602e847108d6 0x1ac4018821f03bd 0x16ec4d486b901b2 0x1acc18a80a30a56)) (q (w 0x1d440d2829f041e 0x1aac009820d0416 0x4ec02e80c10216 0x1abc026809901be) (w 0x4d4009c6290d4e 0xbe42a984648063 0x17436d8404809b 0xeb44c686aa8133))) (q (q (w 0xda435981a51276 0x35c2ca852b0652 0x1ac41b287f7094e 0x1a8c02e86a708ee) (w 0x28e31485e70132 0x19941c8834b06a1 0x4c018807500e6 0xbc03e40c18146)) (q (w 0x1ebc1c680e90232 0x15241cb8399099e 0xc5419683a30aa2 0x1acc06086ab0676) (w 0x1a9c33186a50d5a 0x4ec303808100b2 0x18a42f380a3003e 0x4c03980750cca))))) (q (q (q (q (w 0xfe42d8402f885e 0xeac4a5843b0f4a 0x1741bf833b128e 0xe44355407d8446) (w 0x9ec156809f00fa 0x28c00f802f0f22 0xc431480990d46 0x4c03980750cca)) (q (w 0x100418b848a805f 0x15242a585910b7a 0xd3c35583150662 0x70c0ff82f90d66) (w 0x1ac435b8965034a 0x1a9c2388469117e 0x1f600f805d00b2 0x28c03e802f0d69))) (q (q (w 0xc409d80990d46 0x4c03980750cca 0x1741c040138c52 0x4e09c8012805f) (w 0xe42018c449092d 0x9da027c38f009e 0xe6c31c407d9256 0xc0420140818e56)) (q (w 0x30617a86c08147 0x36635a88bb0cb1 0x20f2074c3250831 0x28a075c5b5038e) (w 0x108c3e3411780ba 0x8bc14c411982b6 0x4763b787f28237 0xc2a0b5c21f11c1)))) (q (q (q (w 0x11020c9c9a50f02 0xabc0a9419d80ba 0xa6636a875883bf 0x89414a82af0971) (w 0x132406d83d70252 0x1d4206dc05d080e 0x6560e18209032a 0xcc214ac1c71245)) (q (w 0x8742ab42cb80e2 0x8e4496820705c7 0x1b940ee86dc85e7 0xbd636f86e90dce) (w 0x1ffa026c05d0099 0xbe40aa430180ba 0xc2e16185de82ab 0xdba18bc1c30815))) (q (q (w 0x114c48f43298176 0x47608e83c68697 0xe421b9c1611145 0x25c09b4381868a) (w 0xe1e0838538812f 0x1b5a1c6c1bf1231 0x12ac42e41bb8376 0xe6e25781b4871f)) (q (w 0x64a1d1c15f05e1 0xba43624193895a 0xa610f80288757 0xc2075c00b01d5) (w 0x43c42140318956 0xf8e0e18918878f 0xe607c80391175 0x26621f8c0710089)))))))) (q (q (q (q (q (q (q (w 0x542166c2cd0592 0x22a43774151841e 0x3da149c293065e 0x95c2ab40f785f2) (w 0x184405a86aa87f3 0x1b7c07a86bc8803 0x6f42d3440b8c96 0x135c3cd812e8827)) (q (w 0x1c0058076888b 0xff4466832c80ef 0x18ac16186ce888f 0x87c171444d8a0e) (w 0x46e02e811a85c7 0xf5a227c1870419 0x17439f4451815a 0x115e02e84a688a7))) (q (q (w 0xc54196445f8b06 0x38c4dd862a8903 0x179a241c9b30d82 0x31c3cf86a70abe) (w 0xe8a245c4cb08ca 0xa4a1d1c41d0ade 0x1734355448f85b2 0x125e10f8416892b)) (q (w 0x17fa24ec05d05b9 0x1b1a256c65b06f2 0x1aca257c6c9075a 0xedc20744bb9286) (w 0x133e2c683ee8993 0x6da16cc05d05b1 0x139435d44d389fa 0x1d6c13d44d5880e)))) (q (q (q (w 0xd60d0803489af 0x1cea0d0c0e50415 0xb0c31b44d9842a 0x1e1c1fc44e18e4a) (w 0x17cc0ee85f487f3 0x139e02e873a83bb 0x21fa0eec1dd0bdd 0x13b630f865d0f06)) (q (w 0x92613b84750491 0x60c0dc821d040d 0x9ec474879084ef 0x13f602c881e89e3) (w 0x152280c46d003d 0x4e431e450588ee 0x4b402f80ec8a0f 0x1a34078405f8262))) (q (q (w 0xb0c2a780fc81e3 0x142e39781390c76 0x145603a80730a69 0xee228bc21300f5) (w 0xee434e451980ba 0x1ad2290c5f700ba 0x943a8452d88f2 0x170c393402b8056)) (q (w 0x83c09945318dd2 0x14de15a81b28267 0x82229cc3e1129d 0x38415c85210e1e) (w 0x1cbc02e863b0cb2 0x4cc39742b98d96 0x1352099c6cb0572 0x17432c813300b2))))) (q (q (q (q (w 0xca2099c6cb0c76 0x142c09942b986f2 0x2d433786e88267 0x83c27e812e8653) (w 0x174203823309ca 0x196415680df0a42 0x61c40989468467 0x42c083820d0a6a)) (q (w 0x70c11981350206 0x13a436542338a42 0x24c20f3c52103ce 0xf343e944d587be) (w 0x14d616c87e489fb 0x4ec13380bb0c35 0x78c29586590a22 0x37c111805d05c2))) (q (q (w 0x263c3c882a3041e 0x81a0f1c5210386 0x148c17185418a72 0x78c119827b0d26) (w 0x70c23c816b0d6a 0x78e27e85210e2a 0xb4a119c21d0a81 0x16426a80d90272)) (q (w 0x78c27e8209040e 0x148416e852b09b6 0x1962104c2ad00ba 0x9a44e480ad026e) (w 0xb4e29081690402 0x135609c85c70265 0xb4c106805901b2 0x136c0f184fd0412)))) (q (q (q (w 0x1ad416e852b0a22 0x8cc29182ad00ba 0x236a104c52102d6 0x61c1f0896b102a) (w 0x91432c8135041a 0x136c27e820901be 0x1ad429082dd0a56 0xb42104c2ad00ba)) (q (w 0x14840de813909aa 0x1ba403285f6837b 0x13f40de865901b2 0x17416e852b09b6) (w 0x11e40f18209055a 0x78c2468132837b 0x1cd41944133837a 0xad423c86b505ba))) (q (q (w 0x17dc02e848d0e5e 0x4f430d81390cb2 0x78c36581bd0266 0x3f414783d68267) (w 0xe720dec05d0996 0x1ad406c80c70706 0x146c272812709fa 0x1cb423c805d080e)) (q (w 0x4ec30d40d988d6 0x146c13480bb03c7 0x17427e8169080e 0x1e2a104c0d90cb2) (w 0xe4409c809f1126 0xab42988707020a 0x82c02c851501fa 0x17409985210412)))))) (q (q (q (q (q (w 0x117429680d90cb2 0xe5438340d980ba 0x12043c58515063e 0x67c09c820b12da) (w 0x1474134865902d2 0x101c28d87270a42 0x1ec37484650ed6 0x1c1a03dc0fd055a)) (q (w 0x10440d2893b04a6 0x142c3c584a506d2 0x2ec32c86f90272 0x3f4156807b016a) (w 0x14ac39385210c36 0x1c1a03dc6e901ae 0x238c19680df110a 0x18ec32c80650abe))) (q (q (w 0x1ba403d813d0276 0x1194272876b0bee 0x1ee072805d080e 0x79c156848d0e5d) (w 0x17406b852b01fa 0xde4019407b80f6 0x19432c81e3020b 0x174232876b0f9a)) (q (w 0x1fdc06c87210dd2 0x1ec35a846f0e5a 0x142c32c41338bee 0x11ec37c87cd00ca) (w 0x1dac09980d90e42 0x1ec35a805d08ca 0x10ea03dc5f70dd2 0x12c412a822b0672)))) (q (q (q (w 0x106c22d859b0b3a 0xf400c81d90322 0x25e40fd8441060e 0x129c2c184070a12) (w 0x28c19184550fd2 0xe409640d9875a 0x4ce239807a8073 0x1204041831901f1)) (q (w 0x1942af851d065a 0x180408a81390bfe 0x1d9c20384e50c16 0x22442fe40f9894e) (w 0x18342ee806101f2 0x101c25385330ece 0x12ac30b86190516 0x2492030c61f0c3a))) (q (q (w 0x171424c82ad0852 0xc5c22480d70822 0x70c23983b700f6 0x132206bc61f0956) (w 0x6ac19681a5061a 0x1d9c30685dd00ce 0x187430f84ab094e 0x35c302847b0c0e)) (q (w 0x18630b80610c3a 0x101c29984e90c11 0x18430e861f0956 0xbc2030c47708da) (w 0x1d7c30440678c2a 0x38c07a84110bfa 0xeb418a808f088e 0x1ec308877b0c32))))) (q (q (q (q (w 0x19430b84731026 0x18430685dd0bfe 0x23c1a280a6811f 0x177430685ff00ca) (w 0xcd43b8408f80ce 0x4d430181c90b8e 0x65c403888d08da 0x18541a283810636)) (q (w 0x18403384731026 0xaec3fc4067811e 0x28c10c803b0566 0xe742e183b901fa) (w 0x1774309846d0c3a 0x23c02e81390bfa 0xc5403d8617075a 0x11cc409877b0c32))) (q (q (w 0x19c30880610c1a 0x11c403d406188ee 0x23e234807a80cf 0x28e2f380650d4d) (w 0x29e2fc80650dd5 0xcec30883790e11 0x18206bc36f06e2 0x31c00f4061816a)) (q (w 0x18603089b681f3 0xa9a07ec43d093d 0x170c38441978396 0x1fd20cfc05d0e52) (w 0x124c26641c9818e 0x129c2ca83fd0f0a 0x65a0ecc05d062a 0x1d448d41e38386)))) (q (q (q (w 0x37c02c839e83cf 0x1740f181e70cb6 0x27c1c8819e83c7 0x1641c286eb054a) (w 0x1d429e81e303ce 0x221a0f3c05d00e6 0x157c06f81970382 0x1bac32d84650f3e)) (q (w 0x1740f385f903c6 0x8261e3888683cf 0x67a106c13d00c1 0x79c0f186eb00b2) (w 0x174038839e833f 0x79e02e851c83c7 0x1142115c21d1321 0x11d403d423380ba))) (q (q (w 0x8f611e807a84a7 0xeca12ac45900f5 0x110c03d42b5885e 0xb7602e82e085a7) (w 0xd4a123c42f048d 0x17424442e1885e 0xc7e02e84848637 0x1ea194c05d090d)) (q (w 0x17424c43398692 0xd2602e849a868b 0x21121a9c42f08f9 0x10bc409436f885e) (w 0xde62b7807a86e3 0x12a21c1c42f0e95 0x10bc1a8438580ba 0xa7614e807a86a3))))))) (q (q (q (q (q (q (w 0x170a1cac42f11e1 0x17416a439f80ba 0xece46e807a85ab 0x1ea1dcc42f0fe1) (w 0x17414343d7938e 0x6d602e81b4850f 0x14ba203c05d0fb1 0x17429d441b885e)) (q (w 0x6ae02e81aa887b 0x1ea1b4c05d06d1 0x17418742ef85de 0xe9621783a4861f) (w 0x19d2120c24100f5 0xd3c03d444180ba 0x14e2178052869f 0xbd2075c42f01d5))) (q (q (w 0x10bc42742f5885e 0xb1602e82c48887 0x123a1b9c42f06e5 0x174245444780ba) (w 0xe8e1d1807a88a3 0x1ea14cc05d0531 0x17428b44398872 0x116626b807a88ab)) (q (w 0x3c222ec05d09b1 0x10bc1e740f180ba 0x17602e80d8879f 0x68203dc0fd00f5) (w 0x211c4c640d980ea 0x168a07ec709101a 0x18b44bc8399072e 0x5141ee86e50da2)))) (q (q (q (w 0x1efc22d83fe872f 0x17bc16183ad0432 0x5141cb86310e06 0xc4422d439783ae) (w 0xeb410c840307fe 0x1c0c36f85ef0586 0xca2161c1d70c62 0x10c437283130b46)) (q (w 0xf741c582e9066e 0x3f41cb82c3061e 0x8a429f819b0b76 0x51422b85950b06) (w 0xd7c17040fd83ae 0xa7c07e89ab06ea 0x2840d981a50372 0x11b406f836506d2))) (q (q (w 0x66c295816908ee 0x99411382230266 0xd1c003813b050a 0xb40b4846d01a2) (w 0xbc26180d902fe 0x42c099847b0026 0x141db8947126a 0xa9a016c9350216)) (q (w 0x246a06cc3b3069a 0xd34236868306d6 0x244c07ec02d0206 0xc0c1ba417f805a) (w 0x3340168477050b 0x72c152402d82fe 0x3f40bf802d013e 0x1e9c03983f2805b))))) (q (q (q (q (w 0xb607e802d0eba 0x1403981c511a1 0x73c12b82a4819b 0xeb442840fd82c2) (w 0x2a4092417f88ae 0x1b2416a86c68153 0x7164488628824b 0x1aaa161c4770459)) (q (w 0x37c17b83810e72 0x1dac2af832d065e 0x8b405980af0f3e 0x28c1aa81210452) (w 0x198c35682f10d4e 0x179c09c86470d5e 0xb86358813d0c0e 0x179c337813d0585))) (q (q (w 0x1e7c35382e10c8e 0x462161c1390452 0x108c25281e500ce 0x72c1dc41e5811e) (w 0xb120acc1e502b2 0xd406e41e58676 0xb86063835a806b 0x169a174c2130a25)) (q (w 0x17e217bc15b0372 0x5e4132430f8a32 0x11dc00f417984ce 0xc4e22483848623) (w 0x113a197c1070729 0x80c04b433780ea 0x72c1a3c1030136 0x11e40c3832f0292)))) (q (q (q (w 0x87c166881886ab 0x251a166c1c30136 0xb340a6814f109a 0xcbc3d281c3066e) (w 0x19aa0a6c35508f2 0x463a08011062a 0xb3606f81030f46 0xb3207ec2c901f9)) (q (w 0xa400742cd83ee 0xa44d5400f856a 0xa44d7435f856a 0x3f4007835f073e) (w 0x16415a836b040e 0xcbc03a82cd033e 0xb341048479003e 0x11e400f832f00ea))) (q (q (w 0xd54235814d0342 0xad4014400f808a 0x5364bf84ea81fb 0x824339844903c9) (w 0x5320f2c2cd0eca 0x88c0f2823b01fa 0x11ac0cf82cd054a 0x81c0e18479003e)) (q (w 0x3f60398075001e 0x1e8c1c3867d0ec9 0x11ac153809b033e 0x3f410781ff00ea) (w 0x13c204dc1cb001e 0x1094121897f004e 0xa9c4a382cc804f 0xf841ef8027127a)))))) (q (q (q (q (q (w 0x80c0c0807300ea 0x26c0c2801f0402 0xd1c0a4400f801e 0xa5c3d34027830e) (w 0x3c0e581a1004e 0x18d2007c04508f2 0x11bc140813d1122 0x5940ea85330d0e)) (q (w 0x1282013c16302be 0xf241e580270396 0x1c641b5897e804f 0xb40224027804e) (w 0x1ce156849c805b 0xbc204dc2df04d1 0x9c00640fd804e 0x260138008801b))) (q (q (w 0x24ba0a6c0270aad 0x9c4cd415f804e 0x596013898282c7 0xbba0c0c02709d5) (w 0x9c2df4185804e 0x67e013834a830f 0xbca0f2c0270f25 0x9c46a4201804e)) (q (w 0x9e01382e28407 0xcc2095c12b0939 0xb64195420785b2 0x82617382e50da2) (w 0x139416e81510261 0x3cc09741518a66 0x1cd424e406b80d6 0x1cd416e412d825a)))) (q (q (q (w 0x69c1514243825e 0x13fc47983f0834f 0x91a140c0590cd6 0x1a4c0c3425784ae) (w 0x6560e181951072 0x27220adc15b0825 0x2840f882978a36 0xb36063812103aa)) (q (w 0xf9c1e98305063d 0xb8e2c683ec85b3 0x1982172c0b50325 0x82425b42e78412) (w 0xe104800285df 0x12fa178c2090979 0x82425842f38412 0xcae10484b4860b))) (q (q (w 0x5b2077c20901dd 0x8242d1416d8412 0xd1e10483ea865f 0x3b2112c2090449) (w 0x82417540ed8412 0x36e10480da85d7 0x2302078c20901e1 0x82402f434b8412)) (q (w 0x176104805c80bf 0x14aa01cc2090071 0x49c24142098336 0xd7e4dc82da86ab) (w 0x1b22115c5390455 0x9aa1b2c72b09d2 0x117c4bc436b8462 0xe0645c831a86eb))))) (q (q (q (q (w 0xe1600285d5128d 0x1af436389bd02a9 0x172c27684e90d82 0x754114852b09ca) (w 0x9e41c3c0550336 0x92623d815d0492 0x113422280a50689 0x11ec3be8387027a)) (q (w 0x754272819b0b8a 0x1dec12487c70822 0xdc4237815f03fe 0x1640c18007000a) (w 0x941c2847900ea 0x3dc1c940a584a6 0x2dc06f86170c1a 0x7542728121025e))) (q (q (w 0x131a05bc2290ed6 0x196c2568105071e 0x16ec09e80b70bfe 0x1f2409740b78336) (w 0x3de198887d05f2 0x1af432586bb0c59 0x4441c9830d01ee 0x8a4272876b016e)) (q (w 0x11ec052805503aa 0x1d4129847908de 0x69c00440a580b2 0x60c13b892d0402) (w 0x68401280a50386 0xc1425c40258306 0x17602e817e814b 0x127205bc2f9040d)))) (q (q (q (w 0x150a07bc235049a 0x6416a415f8656 0x10408b4017802e 0x6e40224019807e) (w 0x68641c80448083 0x1120d3c3690089 0xe041b64195832a 0x6e62de84c30f12)) (q (w 0x1320ffc019025d 0x31c4d2404d8176 0x87610e82f6840f 0x762124c3050b0d) (w 0x193c32e86570676 0x1b3a0ecc64d0f86 0x9de38586b9117a 0xb0c35583b10c51))) (q (q (w 0x50c0a081fa84f3 0xcae161862885ef 0x5e2198c24502cd 0x14dc32e41798fda) (w 0xdb622681b286d3 0x17a21c0c3310a09 0xe1609e806103ce 0xe141aa855f0bd1)) (q (w 0x8a43cf84790d46 0x3d40958380870b 0x14ac3d7879f08f2 0xe140cd81f30452) (w 0xdb410682c28703 0xe141c08479087a 0x4f4200420d80ce 0x11e435581bd0182))))))))) (q (q (q (q (q (q (q (q (w 0x30636081d50a66 0x136c337420d841a 0x4aa1c0c52b0bd2 0x36a1c2c1d50a66) (w 0x30c158818d0362 0x101c1ce811b1202 0x1b9c353843d0532 0x19a435e840b0dd6)) (q (w 0x75428d81270dc2 0x36e1068479070a 0x22f4315813d0e99 0x9dc13c83891212) (w 0x172c23b80550676 0x7cc11487af0f3e 0x77a06dc0db08f2 0xbc424e839b0562))) (q (q (w 0x30406d80668237 0x36e11284b88183 0x3f4413835d0721 0xd242e480e88363) (w 0x136c3ce852b068a 0x125c4c440e989ba 0x5ec01f81fa83bf 0x64e0638192841b)) (q (w 0xe0a0dcc0c70371 0x171c0ef4277883a 0x4f431e41df82b2 0x1cc4172811d0c3a) (w 0x31c117804503be 0x15436686b7061e 0xc4c26f8898823b 0x4f43a686090372)))) (q (q (q (w 0x4aa0dcc6cf06da 0x1a8c06381b90702 0x11dc08e80550d7a 0xd2095c0c108f2) (w 0x4442168283012a 0x216409f82d1009e 0xd741b083910246 0x9dc41385c7094a)) (q (w 0x64c31f4035883a 0x864074404f8c52 0x179c0978441042e 0x198c35c84490146) (w 0x113402780e1080e 0xb0c4db81bc809f 0x4ac01a804f027a 0xfdc23b8055023a))) (q (q (w 0xd623c81270182 0x19a027c23105d5 0x30c0984035806a 0xd441ae8332812b) (w 0xd40608477111a 0x13c35e403586da 0x93c090835b0cce 0x4f4030811504e6)) (q (w 0x3041bf80350586 0x12e201ac06708f2 0x13e07a80ed0dfe 0x1dac053832d0dd5) (w 0x1074204830d0452 0x12cc08b40a786e2 0x16dc15b828d07fe 0xabc15884c10b42))))) (q (q (q (q (w 0xdd2060c02f0f96 0x3040c880e1831a 0x3061d681b30142 0x29c39481f30b22) (w 0xd439186810e2e 0x4ba053c7310d9a 0x2bc07882f100b6 0x12e410d805f0166)) (q (w 0x8642fd405f82a6 0x17c28c85fa815f 0x4f430f80a1015e 0x1b3c22682af0562) (w 0x66c29586850e36 0x2be0d982290f3e 0x2ba059c0611349 0xddc07e40e9870a))) (q (q (w 0x1942af844501be 0x17a435e80ed827a 0xff2078c2290f3e 0x10441f4817f0086) (w 0xb6c0b4816512f2 0x10e0f586c90d86 0x134410d81e7122d 0x10c35188b700c2)) (q (w 0x1e7c093862b0576 0x1b0c01788570452 0x75c10786090cce 0x10a088c1eb0142) (w 0x93a021c19f0496 0x22dc030825d049a 0x44408a80430d46 0x1b0c017885711ca)))) (q (q (q (w 0x83c25786c70cce 0xab407880a103ae 0x3c6101888c8087 0x10c02285190bd1) (w 0x164407480a70366 0x18b2021c03503e6 0x3b609e85df01da 0x17f402f83e901c1)) (q (w 0x18e431b86230c66 0xb0c43d819e80bf 0x66c29580b300be 0xbc26182290f3e) (w 0x23940f580a1041e 0x17e114879f01da 0x17c41d681ad09e9 0x84c2fa85f30bc6))) (q (q (w 0x28402f8045042a 0xab415982af0562 0x7cc2c880e9014e 0x2bc0d98043006a) (w 0x14ac27486cc8087 0xc84196405f8336 0x1af420880650062 0xf94197842d0bd2)) (q (w 0xca4160820f06f6 0x18240d980a10782 0x1124114876b0b76 0x10c0cd852b0b92) (w 0x19601a86c70cce 0x1244032813d06d9 0x14ac274804300be 0x112021c0430336)))))) (q (q (q (q (q (w 0x4cc35f405f8416 0xd54366813d0066 0x992019c0430f06 0xa3c061804f02de) (w 0x12740de81d7055e 0x14ac07a8671073a 0x13e01784c30336 0x1c0c02782530929)) (q (w 0xd401980f50e12 0xce407e40338086 0x196021804f8722 0x192053c04304a5) (w 0xd6a019c03301be 0x196019804307ae 0x94c35b81c906b5 0x46a057c0330086))) (q (q (w 0x10c09940b380b6 0x198c05985e681c3 0x15412280bf0d5a 0x1e7c09780150266) (w 0x66c114835b0a56 0x1940198043014e 0x1a3c0504015815e 0x66c29585c9068e)) (q (w 0x2240ed82368067 0x6cc12784c30582 0x38402a80c7005e 0x199c3618043002a) (w 0x29c35180350d8e 0x3841708054806b 0x14dc05386a3006a 0x5543844015802a)))) (q (q (q (w 0x1bc04a40358e46 0x1963b587cc8087 0x1c92037c5370e55 0x1d84375409583ea) (w 0x10dc1ac8342814f 0x26c413540af8876 0x25ec13540b38602 0x2fe01784c30242)) (q (w 0x30c05e815f05fd 0x89c17340e1818e 0x484135806d0462 0x134a074c02f0986) (w 0xea401f81d105e2 0x2f406181290356 0x1b040aa86bc81db 0x4243f140f58d8e))) (q (q (w 0x182405d80f48213 0x1f0c3f384668223 0x11208ac6490caa 0x70c022411b82fa) (w 0x48e0c18044823b 0x1e203ac0750089 0x87c022407983d6 0x4ae0f581cc824f)) (q (w 0x112098c1c10089 0x20ec022415f83fa 0x5be34d804482cb 0x20a20bec3950089) (w 0x1a0c022418383d6 0x6e64a380448327 0x1120dec2050089 0xd7c02241c1930e))))) (q (q (q (q (w 0x72612880448387 0x1120e6c3f50089 0x7ac49c41d1925a 0x77e488804483b7) (w 0x1120f3c7a70089 0x7ac3ee4185830a 0x7f60f5822083eb 0x112073c1eb01cd)) (q (w 0x1e440224187830e 0x81613d80448407 0x112105c3e30089 0x7ac1a041bb8376) (w 0x4e009804483d7 0x11210bc3170089 0x263c02240298052 0x87e2d380448437))) (q (q (w 0x112069c0d30089 0x5ac0224221866a 0x67e0cf804482d7 0x112100c2010089) (w 0x8ac0224027804e 0x94622c80448457 0x112015c02b0089 0x8740224273869a)) (q (w 0x36606c8044843b 0x112066c0cd0089 0xb6c0224277866e 0x5460a8804484f3) (w 0x11213dc7370089 0x94022415b82b6 0x11605f8044804b 0x54324838506d1)))) (q (q (q (w 0xa0e09c844c817f 0xe1405f828d8366 0x14ac2028506817f 0x5432d86cd0336) (w 0xf0c1de8436851f 0x2d605a81508533 0x24a0a8c1731201 0xd8c01c4093883a)) (q (w 0x13940638043067e 0x199c11485cb03aa 0xa34324403986fe 0x192201cc6cf0072) (w 0x3d408880c70276 0x7c17c80930072 0x98436386bd08da 0xe605f82290b96))) (q (q (w 0x10e0ea851b040d 0x7c021828d0cb9 0xe4049853708da 0x2fc0478261017e) (w 0x6340a081788073 0x28448082b1055e 0xa640ea851b0366 0x10e117802f0f96)) (q (w 0xe601c846b017d 0x45205fc46d01f1 0x54404a40f5802a 0x10a04ac22f035a) (w 0xc6419640f9879a 0x73c2aa80590d7a 0x182405c8305006e 0x17a410c84b90276))))))) (q (q (q (q (q (q (w 0x9941348231044e 0x83c0eb827902d2 0xe740d9851b0ed6 0x199c0ac81d50452) (w 0x1b3401c86c90d86 0x9e201bc0150c92 0xe7405cc169041e 0x1c8a088c03904ca)) (q (w 0x44439486810182 0x75428d81590922 0x1f2c14c81f30b22 0xe401b822f005e) (w 0x3f201bc03701f2 0xdc0d982ad0872 0x3e641785e0806f 0x5432d819b0a56))) (q (q (w 0x4e42ef4111806e 0x146408885e9080a 0xde01b819b0a56 0x62c088c22704b9) (w 0x70c0b4818904ca 0x28410781d704f2 0x124401c82610366 0x146c361866702b2)) (q (w 0x1f041f7411583aa 0x25e40c583070283 0x70c0b48189024a 0xafc15d820f04f2) (w 0x11fc0ac81b30142 0x1b1c36486c30cce 0xe4047802f10ae 0x442092c261006e)))) (q (q (q (w 0x28413281d70426 0x4460ea851b0366 0x5460d482110ea5 0x28408882bb05d1) (w 0x11fc24884af0366 0x215c0b986c30cce 0x7542848151005e 0xe436486c7006e)) (q (w 0x240405c80a08223 0x75428d81590072 0x44409281148173 0x17ca05cc0b90223) (w 0x240405c828702e6 0x75428d819b0a56 0x11ac01b808f0222 0x16c0ff4037806e))) (q (q (w 0x93a02dc1d509ca 0x5dc17882250462 0x54c25c858d0522 0x127415e82c10ac6) (w 0xbc42b819b0a56 0x10c34280c08173 0x16440cd852b09d2 0x1f2c117829903e6)) (q (w 0x16c05c4043805e 0x66c29585e9036a 0xe436486c30cce 0x5423f80370d9e) (w 0x1b1c01c84af0c92 0xdc141849c80b7 0xdc146805a8173 0xe401b80f480b7))))) (q (q (q (q (w 0x30423f80428183 0xbc3e5805b00de 0xa32021c039006e 0x10e021806f806e) (w 0x14ac02d809506c9 0xdc0ea851b0336 0x5201cc0430072 0x1922021c039011e)) (q (w 0x66c29580430172 0xaf410983da8087 0x1274050826504d2 0x75428d819b0a56) (w 0xdc00a836880b7 0x10c01c808f006f 0xdc324403980de 0xb8a01bc06f002a))) (q (q (w 0x11ac01b40438ac6 0x11e432340378072 0x1a8a01cc015006e 0xb0c037c6290132) (w 0x83c16e4095806e 0x1b7c053841a8133 0xd447c851e814f 0xd606b80a705f2)) (q (w 0x464246887b033d 0x13a410782ad0cba 0x66c29580a10366 0x5432480370c8e) (w 0xe400a85e10a32 0x11bc01b806e802b 0x5201cc015027a 0x1494303406f88da)))) (q (q (q (w 0xdc35182c30c52 0x540ea84e508de 0x24a403780550072 0x17f200ac015006e) (w 0x1540828609080a 0x4ec04a813908f6 0xdb40cd852b002a 0x5614780150272)) (q (w 0x183430881550c2d 0x542378094806f 0x6ec0ef800c802b 0xe61458014801b) (w 0x5412b809f1065 0xaac1e7839080ab 0x52037c0150d26 0x8ec00a40958472))) (q (q (w 0x2e611e8014814f 0x52060c2c90029 0x6fc00a40d7858e 0x4460e3801481eb) (w 0x5208ac11d0029 0x43400a410f821e 0x4060808014821b 0x52085c10b0029)) (q (w 0xa8400a4107820e 0x3ee07d80148233 0x52081c1030029 0xa8c00a40ff81fe) (w 0x4961538014823b 0x520a8c2a90029 0xaac00a4155854a 0x5e601c81b682ef)))))) (q (q (q (q (q (w 0x520c4c0390469 0x4c400a40418082 0x63611f80148263 0x520cfc29b0029) (w 0x1e8c00a41ad853e 0x6de3d08014836b 0x520ddc29d0029 0x5f400a41bf9066)) (q (w 0x60e0c1801482fb 0x520e1c7cf0029 0x1e6400a41b98372 0x6860d08014838f) (w 0x520b1c1630029 0x72400a41cf934e 0x7360e680148393 0x520ebc3c70029))) (q (q (w 0x79c00a41db83b6 0x69e0d3801483bf 0x520c2c1850029 0x90400a41e783ea) (w 0x7fe101801483eb 0x52101c5b50029 0x201c00a4205840a 0x82e1058014840f)) (q (w 0x5210cc9630029 0x7ac00a42278866 0x1f603e801483d7 0x5210bc2170029) (w 0x34c00a421b8436 0x3ae075801481a7 0x52117c2950029 0x25c00a42018402)))) (q (q (q (w 0x8d62218014812f 0x5211cc38d0029 0xdcc00a423b9126 0x8fe33f8014847b) (w 0xd2a120c2510029 0xac00a42518072 0x65e0cb80148057 0x5212ec6930029)) (q (w 0x87400a427384e6 0x36606c8014843b 0x52016c02d0029 0x239c00a400f801e) (w 0x9ee13d801484f3 0x3da00ac1950029 0xe407640f78072 0x65601c823681db))) (q (q (w 0x61a01cc03900b5 0x12ec21d405b82ca 0x59605e8085010e 0x16e12e81a100b5) (w 0x12ec35c85270869 0x8de0ae82d68343 0x6fa141c7450e45 0x221a0dfc235013e)) (q (w 0x552145c08f02fa 0x754299828d80e6 0x1aac46986a6851f 0x20540dc42958d62) (w 0x74e0e980c48537 0xa7614d817d0371 0x8940708587031d 0x10741b8807a81c3))))) (q (q (q (q (w 0xa7203dc1151032 0x22ec280418f86e2 0x5561118154853b 0x5214fc02d06a5) (w 0x906066824100ea 0xa860678075026d 0x9ca151c18f0481 0x1be1a9806f0fd6)) (q (w 0x8d40be8115110d 0x1be027806f000e 0xa3c04f88ef0509 0x27e098827306a6) (w 0x27c0038257051d 0x47c0cc805e813f 0x26403b817d884a 0x14ac04f804104e6))) (q (q (w 0x1de037818f0336 0x195c32588d30c9d 0x91c14641998caa 0x284107811f02ba) (w 0x66c2958077000e 0x1bc0c78041013e 0x2e40e74077832e 0x2e61ce865a813f)) (q (w 0xa5c02c816900bd 0x28c471415d9176 0x57435582c30c52 0x7c11481d50f3e) (w 0x14d2051c1270266 0x195c325864f10fa 0x27c0c080a302bb 0x7c020811500de)))) (q (q (q (w 0xcaa04fc0770266 0x4bc45d857b01c6 0x8a43cf801f0242 0x192c1d080b68147) (w 0x5f402c80a30caa 0x10840c240b7803e 0x27c05b820f024e 0x1bc08a80410266)) (q (w 0xcf4353406f80ee 0xb0c35986290d72 0x1bc0cb40778d56 0x454078835280df) (w 0x2de14a86b2813f 0x44c04e83030191 0x2dc030813d0b72 0x664198835b003e))) (q (q (w 0x1e7c29f8595013e 0x454098822908ae 0x18603780df034a 0x69a04ec1cb0239) (w 0x1860cd852b00c2 0x4ca04fc451003d 0x3fc11b40c980c2 0x56c10d8193043e)) (q (w 0x10a410b40e3822a 0x71a078c115039a 0x17fa011c0210046 0x191c32d887d0572) (w 0x3742b2822d025a 0x96c15680230b3e 0x53c4cc811d0056 0x49c07881c905a6)))))))) (q (q (q (q (q (q (q (w 0x43c08681cd041e 0x87408a806f01be 0x8e0308133003e 0x35c2dc804704f5) (w 0x38c08e81271332 0x8c14d807b05a6 0x1840378115043a 0x197444886208047)) (q (w 0x11e06f809e8057 0x1ee32e83630c41 0x14cc01581bb01f9 0x40406f81d5013e) (w 0x18401183b50266 0x27c0ae406180de 0x8c03780df00c2 0x192a011c0c9003e))) (q (q (w 0x812030c65503b2 0x8c1458115037e 0x83c1f280d280df 0x160c3e183bb07a6) (w 0x1d0c32e862110fa 0x7c22884570caa 0x40410e80f108da 0x8c23f806f01be)) (q (w 0xab40aa406f86e2 0x61c3fe813e8193 0x28c02c88cb047e 0x8c262846d0156) (w 0xda055c21d00de 0x61c05a846104fa 0xde093842b02be 0xdc02282230519)))) (q (q (q (w 0x1dc094805900b6 0x1ebc10e809f0146 0x75429982290b96 0x8c055846d003e) (w 0x3f4037818f03e6 0x2ac236818f00c2 0x27c06f802300de 0x2ac0c7846d00c2)) (q (w 0x8c047802300de 0x180a01bc29f0047 0x2ec0db81df00ea 0x1cc11d4045815a) (w 0x146c02282670446 0x4c1a781d50a66 0xdc016801f0276 0x472022c0230216))) (q (q (w 0x83c0e3894b0842 0x40c0a7819300ea 0x45406682410372 0x11602280370046) (w 0x3640c280750441 0x16e01180370396 0x14a2037c13b0045 0x1363018967009a)) (q (w 0x19aa03bc09900bd 0x954251404d809a 0x24050820f02fa 0xab402680750442) (w 0x41c016801f0366 0x1bc009821d0206 0x8c01b804500b6 0x4e402a88e88027))))) (q (q (q (q (w 0xa8c105820503fe 0x4c01185d1011e 0x116085829a806f 0x4c01185d1006e) (w 0xdc1458012806f 0x6cc0648232809b 0x9cc05b8075026e 0x115c2ca8235034a)) (q (w 0x1560118037009a 0x78202dc1cb012d 0x4c114876b0526 0x1be011802d006e) (w 0x29c0a68027083d 0x16c02c806f051e 0xdc047804d00aa 0x1360118013043a))) (q (q (w 0x20202ac2750365 0x1be2298741062a 0x1bc38588910c61 0x14cc114853f00aa) (w 0x232c004405583aa 0x56409a88410442 0x3ec06f801f00aa 0x1340858103020e)) (q (w 0x8c0168013006e 0x205a009c013011e 0x8140fa827906e2 0x4540098025002a) (w 0xa041078242802b 0x43408781cd09fe 0x37c08a8013004a 0x175414d4023802a)))) (q (q (q (w 0x5600a80130046 0x4a011c16302ed 0x48c0a4402588de 0x8e0ac8022806f) (w 0x88401084270345 0x9e41368271094a 0x254013819f02c6 0x4c40208013051e)) (q (w 0x13609888868043 0x10408d815f023d 0x16422382f480ab 0x254013817d08f6) (w 0x84026828f0446 0x94c01787cb0082 0x23f2010c0150026 0x49415682cf041e))) (q (q (w 0x5401081d10046 0x86009846f0026 0x8e097805900ed 0x434251836f1119) (w 0x1be01081ad002a 0x24412f846301f9 0x48c13781e504e6 0x4bc02c80770236)) (q (w 0x1e7c29985950332 0x1bc11481d508ae 0x1040d280df002a 0x11ec12981ad0232) (w 0x8a037c0130042 0x75429982290f3e 0x754299802b0047 0x15401080df0202)))))) (q (q (q (q (q (w 0x1de009801500de 0x15403b802300c1 0x54129847b00de 0x5601080df0026) (w 0x9c0c94023813a 0x540118095031a 0x5601280210026 0xa8413981cb0385)) (q (w 0x860bb80150026 0x9cc03a80e500bd 0x8e0838103006e 0x4ec0de82590511) (w 0x33c03a81c100fa 0x2540068278804b 0x5400982a10042 0x4c00a8023001b))) (q (q (w 0x6d400887628043 0x14fc0108201004a 0x40c02280370452 0xdc400680df020e) (w 0x54016801304a6 0x532006c01308de 0xbea008c23d04ba 0x4540264013824e)) (q (w 0x1aac2a68628802b 0x191c35986b90d4e 0x3f402b80a88043 0x11dc01483f88047) (w 0x45415a8041001a 0x4c40114025851e 0x340098181033e 0x454012828f0082)))) (q (q (q (w 0x14cc063802a8027 0x4c01081d5049e 0x9400a8477003e 0x454006828f0446) (w 0x4600881768027 0x81412e822b0299 0x56009800d02d6 0x175a010c01302ed)) (q (w 0x49412e802702de 0x34010816b0022 0x3403380150026 0x21ec228807a8023) (w 0x11dc00f80290302 0x10406f800d0202 0x45415a8011035a 0x3423b80468027))) (q (q (w 0x7dc02940158022 0x3423b801f002a 0x4c08a801101be 0x14cc0d3800d00ce) (w 0x89c4cc401183aa 0x312009c819083a 0x11e40084015855a 0x9dc0ab4011801a)) (q (w 0x40c083800d0082 0x1040cb40218022 0x3c010802d001e 0x19c008802d001a) (w 0xdf4127400d801a 0x3e01784c304ca 0x4609080ed025d 0x7a010c22302a1))))) (q (q (q (q (w 0xbc261846d1392 0x5cc41785f28047 0x340cd852b138a 0x9941188346804b) (w 0x9e33d87110d1e 0xa61df866900b9 0x1c401382d506ea 0x115c3ba81ab0ea6)) (q (w 0x9e01784c309c6 0x84c1ba83bf05cd 0xea400881650186 0x1f2c114879f0242) (w 0x50c01784c309c6 0xde0f780a0805b 0x9e013802d805a 0x30c173834703f5))) (q (q (w 0x62c13482310d1e 0x1c7c4e18265073a 0x9c33b870d0e46 0x12440ac802509c6) (w 0xbc26184570eea 0x1cc2524025801a 0x66c295817f0822 0x1160f684e68083)) (q (w 0x112c28780f7086d 0x59400e82e70006 0x66c29581ef0242 0x6bc331802f0f96) (w 0xf541f483d90d66 0x12ec0ea86ad008a 0x139c35884570b06 0x1ac435b86b30082)))) (q (q (q (w 0xe00681d5004a 0x99415681a50041 0x195c0d981730082 0x130c00186550c8e) (w 0xe0068385005e 0x17d433c802905a9 0x5cc0d5807100c6 0x115c2c18173005a)) (q (w 0x8422e85f28043 0x1d52010c1d50922 0x45c0ba8323060a 0x115c3ba81fb02fe) (w 0xa4417e8248804b 0x84401281ed05aa 0x28404180190426 0x7840f1830100e2))) (q (q (w 0x198c35884bb0d66 0x160c23f84910042 0x5643a1402188ae 0xc23f80930042) (w 0xbdc0084003801a 0x115c3ba82290f3e 0x127406482648023 0x14ac01784c302e6)) (q (w 0x9a2010c00d0336 0x138c1ce85e5044a 0xbc26186e10cd2 0x10a014c06900e2) (w 0xf04194802d8612 0x270c224849d0316 0x19dc38687230e4a 0x66c29585bb0042))))))) (q (q (w 0x861b882390006 0x1274194802d0635 0x179a016c52b0b76 0x3401080418a32) (w 0x6a406d80e88043 0xb5445b805d035e 0x1a1438d872b075a 0x5cc27184570b06)) (w 0x21c02f0986 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76473044412653300526301299),(4,98967590600839),(6,46),(7,8486213926214093389871),(8,3911173644627768238094),(9,1139539909885116584),(10,21476384816),(11,517972787932028935),(12,58830448975883),(15,14362787926),(16,614089292363773003819205738611),(17,1121496366464679967),(18,1382802749978196040931287809183357161607118858),(19,38884584281565284410135375903233196063),(20,36574249042203306310754319),(21,1441290429828136990),(22,1020100375767650843154878627874),(23,420),(24,563016481593196636),(25,309521583516948913875490848783),(26,6937198172229635205717515674771478),(27,3154468879),(28,309519467896800624219152236578),(32,12214255663),(33,5111746613539771542893287929405471),(39,14698102898),(45,87421510377614),(46,20605366676720917908702815054700265506),(50,1932100870829891598),(51,1892466),(53,1288079526508879883),(60,78624343506991),(63,1288055334031802385),(71,2039922),(73,16980582635),(77,93700237342093039338962960),(80,48),(82,247603725516224686323537100806),(87,916177787546131378791088799762),(89,767592344306426179915729854486),(91,896339319089546933522122850346),(92,136350045437982),(95,1121496366464622615),(96,16980091061),(107,12685058205),(112,3991996743188942522148337431290417021144195082),(114,177),(115,1053962720872063023),(117,8670789457197181001843),(119,14942272545964605792262),(122,15772000427),(124,1441238750297710622),(125,10671595675),(128,14698127515),(129,10671579283),(130,139096341798937),(131,10671579275),(132,129207314407563),(133,14698143899),(136,15771984011),(139,58830449360938),(144,2080555022),(146,12617859226),(149,1053936882281431087),(151,157232243359758),(153,1761394),(160,297137347420929252496962289698),(163,29922832695026112912244742),(165,94018043199622),(168,103366039781530),(169,14905419600110310195234),(170,12617728051),(172,2072749),(178,916146359717950851494646571027),(179,856725237389530740534217719834),(182,255045873156951779398740230154),(187,11946770586),(188,1342130966025822218),(189,10847144912192706764806),(191,517973337956999210),(193,9335106441476708581423),(196,1378131176279400466),(202,282280554353289553171869614098),(205,413),(206,26391433527334),(208,7505115550092952816780514607906870),(213,463901001343385614),(214,12684976283),(216,139103993290906),(217,60),(226,1441251946786693174),(233,175925082038315),(234,432),(235,14698012811),(237,76473191860486407596326959),(238,916146359718112981084990226448),(241,43433863667738),(243,1053940179675463727),(245,1053945678844493871),(249,416),(254,97318256050223),(257,129204562944139),(259,14698561695),(260,321),(262,50184320121860138040179832348880232454),(268,100616723710103),(274,14351814606019314769930),(276,428),(278,963870386419859479),(279,129205234032779),(282,819748601005752435),(290,1288077325875011610),(291,819754100241612915),(295,3691397142),(296,16322417255883433553510406),(297,1499250),(299,1139510773296545907),(302,12148097178),(316,100617327558790),(319,63779392733266),(321,9150639029324633497699),(323,21475221521),(329,100953940049995807582707726),(332,203417369485362),(334,10552659106528328146958),(353,12215099446),(354,63779392602162),(357,12322780866295170981919),(358,47832447180831),(359,491568),(362,517972787932479526),(364,113652235457531251960594505),(366,2621488),(367,1035927973007777808),(371,264949393471234821048244518918),(375,1787947744971800582),(376,1823976541990764550),(377,1841990940500246534),(379,166029410197518),(383,12027664488512367419398),(384,43433863667734),(389,85770296074256),(391,16643981359),(392,15503638614),(399,1693419988130267224),(404,206716307144808),(406,183623744045070),(417,12470404365078758055954),(418,1711436585663037500),(419,14942074387581001416719),(425,1117019165787865203),(429,2080587798),(437,11437499269896189689875),(439,1103499570611110003),(440,15436898419),(442,517972787999858726),(444,139104060350578),(462,991280),(465,139103992881266),(466,1135043453391888462),(467,14362001455),(468,463901001410535438),(469,2028471242300489109506482273075206),(471,194620672491619),(482,1859796),(523,1139539913844588713),(524,32947139636544433371283490),(530,1135035764528513196),(543,819741997224288271),(554,385065),(555,424),(558,29058523153),(605,8634112154473641828406),(609,3449143),(615,1837534625711849512),(624,1135033560404377661),(625,1396179110094872614),(626,3547423),(627,3547184),(631,3187043),(633,3186983),(635,3186987),(636,3318099),(640,16711598166),(641,123323642009937538569273382),(644,3547439),(646,3186995),(649,59485386955573298366970991795922845730),(652,385041),(653,3547447),(659,9150404784419448447030),(665,3547457),(671,3514715),(705,3481959),(712,3416427),(714,3481963),(724,8053899350),(739,16980467893),(740,175930250043445),(741,3514711),(746,1859767),(754,14315123789751940145186),(828,108203104088588605979025455),(839,14905419600110645796898),(929,1139505274328907806),(949,3514703),(954,3481903),(957,139103993348314),(975,3514655),(982,563016481593065532),(993,8633787858466026315806),(995,1117022465396441256),(997,3449203),(998,1504258906229694478),(1008,86866720579599),(1011,9298275992726473170974),(1021,13651153631026661179442),(1029,14429388878),(1032,13208332681418425950255),(1034,129207784136843),(1036,139103993348266),(1043,16980541675),(1050,16980476085),(1067,3449191),(1072,1914056233065988110),(1082,824252750724522122),(1084,8486186851289478258712),(1086,1035914781552861214),(1091,128657558552714),(1114,13651153627726985224245),(1115,13208413748962376736809),(1117,1288077325875011598),(1140,1135011021960085660),(1142,6604650535400697315462),(1155,986404327542382734),(1159,10603585551),(1212,13208386729564038815782),(1252,1396163716931960863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbc445b83bf02a5 0x6bc0d483ad0cf2 0x6ac00881650186 0x160c3ba812105ee) (w 0x5cc27187cb08ae 0x140a022c02f0986 0x30c0c881af05e6 0x4841d481ab02ca)) (q (w 0x5cc1ea802f0f96 0xca2023c4570b06 0x16ec0b28033077e 0x112401787cb0336) (w 0x9a41328145008a 0x5cc01784c30086 0x84c0164043861e 0x1c8c3928449073a))) (q (q (w 0x66c02186770e1a 0xf40524045801a 0x5fc08b8017082a 0x7413440178356) (w 0x8c400b82e7007b 0x22dc408843709c6 0x195c32e87c302e6 0x194432a87e70cb6)) (q (w 0x115c2c180450c82 0x3401787cb0986 0xd1419283aa802f 0x234128824d0f5a) (w 0x5d400e82d4808b 0x4840978019008a 0x10dc2e282290f3e 0x160c16c802f0f96)))) (q (q (q (w 0x1160cd85bb08ae 0x1adc29386b3087e 0x191c0d086b90976 0x5c33186ad0d62) (w 0x34010802f0f96 0x2fc13540038006 0x3401784c302e6 0xc1c4e482fe8043)) (q (w 0x1360b9881107aa 0x8e00681730045 0x14e114879f0539 0x14c02ac0710dc9) (w 0x8e001800d0046 0x103c186832d0c95 0x243c32a81ab034a 0xdc401182290ed6))) (q (q (w 0xeb40234023801a 0x115c3ba82f70022 0xc1c0708268808f 0x19a41d6867905aa) (w 0x1c403486e70dc2 0x160c23f8173008e 0x3401784c308ae 0x11fc45d85a880a7)) (q (w 0x15402982290f3e 0x50202ac00d00a6 0xea40d581910352 0x17e43e850080af) (w 0x15432a87c31022 0x3401184570b06 0xbcc26740038006 0x7e400e83070322))))) (q (q (q (q (w 0x102011c2d506ea 0x972001c00d0006 0x5cc0ce4055834a 0x18e430845680c3) (w 0x2f413180ef015d 0x7c409088bb025e 0x8a43cf84f902e2 0xdaa037c02f0f96)) (q (w 0x7ec0348347044a 0xbc3ba84c300de 0x179427783af08ae 0x92c00680a10d1e) (w 0x1c3433b83f70006 0x15600180550caa 0x84111801502a1 0x66c2958061034a))) (q (q (w 0x8c40594015801a 0x1a3c2f28347044a 0x92c00a86690dc2 0x1c401784c30006) (w 0xfdc02a801100d2 0x2f41b54015801a 0x5401486ea8043 0x5cc1fb801100e2)) (q (w 0x55200ac00d00aa 0x54015826501ae 0x66c29581730006 0x3402a802f0986) (w 0x3402080030b8e 0x3428c85f2802b 0xeb40e981788053 0xbcc27d8545009a)))) (q (q (q (w 0x84036807105de 0xee01d814302e6 0xec32b805f05a9 0x66c29580610752) (w 0xbc26184570b06 0x5c006802902e6 0xf94212403b802a 0x84c108814707aa)) (q (w 0x84023806d00d2 0x115c2c1824b02c2 0x83c0b9802f0986 0x84c10885128043) (w 0x8432086510f86 0x92c00b847f0076 0x5422b85830006 0x5e006802902e6))) (q (q (w 0x6940a8822304c9 0x5cc01784c300c2 0x7417340218182 0x994134805d0462) (w 0x1904328865705aa 0x12440108213004e 0x92c0148173002e 0x5401784c30006)) (q (w 0x5940b64017801a 0x7e409081af0352 0x1f2c22b877500c6 0x8440b64021805e) (w 0x198c125847f0046 0x149c02240298d5a 0x6401486b70342 0x484097802102ca)))))) (q (q (q (q (q (w 0x1e7c12586b9087e 0x1f2c22b87750452 0x1ac43568663005e 0xa635984bb0c8e) (w 0x1ab4125843f0041 0x8635986470d62 0xbc40b6801d07b1 0x48409781650032)) (q (w 0x115c2c182290f3e 0xf6201dc02f0f96 0xec0f881ef00ba 0x124401082110d1e) (w 0x191c25d86b30052 0x5c33186ad0d62 0x3400a84570b06 0x1b92001c0030496))) (q (q (w 0xc06f800d03c6 0x5e224802c802b 0x1b8433480331015 0x31c05e801f0dda) (w 0x78c00a801106b6 0xfdc00180df001a 0xc74080802a8023 0x20540d581a5081e)) (q (w 0x66c29583710006 0x1f84008800d0caa 0x4600680110c96 0x4432381e30d4d) (w 0x4600180df001a 0x206420e81ad0949 0xc0088371002b 0x1c9401985a88023)))) (q (q (q (w 0x4bc00686770e1a 0x37c114879f048a 0x8402980428043 0x1f2c06f835b02ca) (w 0xc0068011005e 0x10dc11882e68043 0x6ac02b8449116e 0xc1c01787cb116a)) (q (w 0x160c33c817305aa 0x1904261803d08ae 0x5cc16a802f0ca2 0x7bc23680b88053) (w 0x21f4193801f0806 0x1f0c2ca80290c96 0x195c16a84570cba 0x44010865502e6))) (q (q (w 0x17416a4021801a 0x5cc24880268053 0x139406f807f0be6 0xa2013c00d03aa) (w 0xbc2015c173006e 0x9941348231003a 0x138c01581f90d1e 0x6bc0ea851b0a12)) (q (w 0xae0b982d50052 0x195432086510cae 0xc0108491004e 0x179a008c011001a) (w 0x1394008864700fe 0x3400180df03aa 0x139412283108007 0x7c4134401183aa))))) (q (q (q (q (w 0x4409482dd0043 0x66c0ea852b0a36 0xc42008c003001a 0xc0088121018e) (w 0x56407c87428023 0x44006819b0a56 0x82013c00d0082 0x860ea80a10a36)) (q (w 0x5a016c3010019 0x194432080b90426 0x7ea00bc65b0336 0x11ac00b403785ce) (w 0x484010800c802f 0x5c32e4021818e 0xc1e6800d0022 0x1040064003804e))) (q (q (w 0x4623c80038006 0x9fa00bc46f0005 0x5ec01b4027808a 0xde10985e509e6) (w 0x179417884f30419 0xee17b82130d1e 0xb2c0fd83fb086d 0x143400e801b0312)) (q (w 0x7ea01bc5e5006e 0x400d803d82f2 0x20c2f2803b09ee 0x1dac01b40018422) (w 0xbdc01787cb0452 0x6e03881d50a12 0xcc04580890ff5 0xbc3e5835b0242)))) (q (q (q (w 0x21404382c4806f 0x1dec00a81b08077 0x1bf40328228802b 0x1c400a872508f6) (w 0x1bb2020c00d06e2 0xdc40018041002a 0xc3419640158022 0x11ec14940418726)) (q (w 0x1c4114876b0082 0x10600681e301be 0x7421b844b05cd 0x7b40bb82d50446) (w 0x8441098025034a 0x139c06f80830032 0x1e7c0ea8121025e 0xeb401787cb0452))) (q (q (w 0x7bc0f88028803b 0x1bac373801d0142 0x10437286e10cd2 0x440068003002a) (w 0x17240004015802e 0x14cc386872309ce 0x32000c50905ee 0x1064018401d861e)) (q (w 0x1fec1a182ed06ae 0x179427c850d0312 0x139c10882130d1e 0x14cc2e4850905ee) (w 0x9423d86f0804b 0x8a43b582610f9a 0x754038802f0f96 0xa618081e30106))))))) (q (q (q (q (q (q (w 0x17940b684f70079 0x142417b84e70422 0xf4c17e82508063 0xc41df83bd0532) (w 0x742e4802900d6 0x78c17b80830002 0x1e7c13080710602 0x75428485330452)) (q (w 0x3401787cb10ae 0xf4418f400187ee 0x6243fd843706ce 0xfc286802503f6) (w 0x139c01885e501e6 0x1424114879f025e 0xbc3e5819b0b76 0xec0ea85330b92))) (q (q (w 0xec019801d806e 0x19a437583a5006e 0xfdc00086e50dc2 0x6248800d04c2) (w 0x8c0b682bd0365 0xa0c27380190422 0xbdc38b87290e46 0x20c0ea850900e2)) (q (w 0x139a011c30103c6 0x754386871f0036 0x6e18081e30106 0xbdc00e83ad004d) (w 0x7622481d50a12 0x25e400c817504a1 0xefc1de87110532 0x11242e4801b003a)))) (q (q (q (w 0x78c17b80830046 0x142429980710602 0xbc3e5885703aa 0xdc01d80328033) (w 0x19a437583a5003a 0x400c86e50dc2 0x5c00880150922 0x60018261001a)) (q (w 0xe05082150bc1 0x8d2000c001001a 0x1e447640118296 0x5840954015801a) (w 0x5e0f38235048e 0x56006801503cd 0x4600080eb0021 0x7ec23b821505bd))) (q (q (w 0x1640ea80630a12 0x69400680d1026e 0x660008007046a 0x77200dc5d50ef5) (w 0x1804015401d842a 0x8e30986190c2e 0x8d2012c1d7110d 0x241a013c0170092)) (q (w 0x34008820700f2 0x4da014c0010212 0x5dc43a802b80f2 0x34084802904f2) (w 0x1e402d40298002 0x4006801101d6 0x9e40a581768023 0xce10c81368063))))) (q (q (q (q (w 0x23a40f4840d0096 0xc40888203045e 0xaa01bc0010036 0xdc015c00b0196) (w 0x400680290022 0x26a008c0010272 0x164423b80b7050e 0x7540f985330a36)) (q (w 0x69402880ad0726 0x76c0138235026e 0xa600680110002 0x14640d9830b0bf5) (w 0x4e4014800d006f 0x9c09b40298002 0x44000802901aa 0x2c00a4027801a))) (q (q (w 0x2e0088001004e 0x39c01940158062 0xb3a013c159004a 0xab4111801d803a) (w 0x4dc024812502ee 0x9c1d38035015a 0xbc2e587cb08f2 0x4006846f0452)) (q (w 0xa609c8036804f 0x2c23d8015004e 0xac00680010022 0x2e000800d0016) (w 0x24c01b40118032 0x5c000800d0272 0x2c0038005001a 0x240728416802b)))) (q (q (q (w 0x4420e8353106a 0x1c11a80f5002a 0x3409c80370016 0x1400680170002) (w 0x209a004c00b000e 0xdc00d839106de 0x2409c800708f6 0x1e00680010016)) (q (w 0x11e409282ad0039 0x5640c1812b0446 0xe9c014802f0f96 0x4dc003847b004a) (w 0x2c0028009019e 0x2002c001001a 0x1032002c0050276 0x107418e84a5035a))) (q (q (w 0x4002810b020e 0x2607d8036800f 0x4002800d000e 0xa1c05d809a800f) (w 0x11b400f81670046 0x146c299849108d6 0x1c114853f03aa 0x1406f80010216)) (q (w 0x3ec0068037001a 0x2e2378001000a 0xab40ac825703d5 0x3400381030366) (w 0x17e2003c001000a 0xe9c28c85dd020a 0x2c006800708f6 0x4002800d0012)))))) (q (q (q (q (w 0x23c000c0010276 0x1e0008252800b 0x19a004c0010265 0xb0c0e2400b8002) (w 0xb3435340118d72 0x2400f822d005a 0x2c41344015801a 0x19540078173032a)) (q (w 0x6cc28d82110016 0x40ea84550142 0x17fc3288641001a 0x412980150c8e) (w 0xb040b980388017 0x184c300861f0c2e 0x7f43e3400f8366 0x10741d181590026))) (q (q (w 0x1382009c001001a 0x146c134813902e6 0x3405d81d50366 0x2400f8013001e) (w 0x2c000800d00ce 0x42c027400f800a 0xde41e240138002 0x4200ac41d0ef6)) (q (w 0x3c00980150412 0x21e2007c00b0002 0x88c12782650176 0x146c006815903d6) (w 0x41435b401183aa 0x6cc15680110c0e 0x19c0078009003e 0x3401480050002)))) (q (w 0x179a002c0070016 0x3400f802108ba 0x34001800903aa 0x12000c00104a6) (w 0x10276 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h61 h80 h95 h96 h97 h104 h112 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u112 (R u104 Z2045 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2051 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2054 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2057 104) 112) 120)
  have u111 := (R u112 (R u104 (R u80 Z2470 80) 104) 112)
  have u110 := (R u112 (R u104 (R u80 Z2476 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2481 80) 104) 112)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1161,(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨Z406,(R Z1441 u96 96),Z3083,Z4013⟩,⟨Z654,(R (R (R Z1794 u97 97) u100 100) u103 103),Z3536,Z4126⟩,⟨Z950,Z2277,Z3787,Z950⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1229 u72 72) u96 96),Z2788,Z3940⟩,⟨Z459,Z1490,(R (R Z3225 u125 125) u128 128),Z4033⟩,⟨(R Z697 u16 16),(R u34 Z1910 34),Z3593,Z4155⟩,⟨(R u82 Z1012 82),(R u63 Z2396 63),Z3817,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1274,(R u123 Z2952 123),Z3961⟩,⟨Z528,(R u32 Z1515 32),Z3328,Z4055⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3641,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1063,(R u34 (R u18 Z2560 18) 34),Z3866,Z1063⟩⟩,⟨⟨Z307,Z1341,Z3007,Z3982⟩,⟨Z621,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),Z3464,(R Z4106 u103 103)⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),Z3721,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),(R u123 Z2635 123),(R Z3897 u72 72),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1179 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨(R u1 Z423 1),(R Z1446 u96 96),(R (R Z3094 u28 28) u59 59),Z4017⟩,⟨Z659,(R u34 Z1813 34),Z3543,Z4131⟩,⟨Z967,(R Z2299 u61 61),Z3794,Z967⟩⟩,⟨⟨(R u65 Z127 65),Z1242,(R u120 (R u104 Z2901 104) 120),Z3944⟩,⟨Z504,(R Z1498 u125 125),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4039⟩,⟨Z735,Z1976,Z3613,Z4160⟩,⟨Z1027,(R u63 Z2402 63),Z3835,Z1027⟩⟩,⟨⟨(R u65 Z232 65),Z1286,Z2966,Z3965⟩,⟨Z542,Z1533,Z3339,Z4060⟩,⟨(R u82 (R u65 Z859 65) 82),Z2096,Z3682,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1070,(R u98 (R u82 Z2586 82) 98),Z3875,Z1070⟩⟩,⟨⟨Z314,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u127 (R u123 Z3045 123) 127),(R Z3993 u103 103)⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),Z3489,(R Z4111 u103 103)⟩,⟨Z917,Z2175,Z3735,Z917⟩,⟨(R u82 Z1120 82),Z2656,(R Z3902 u72 72),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1184 32),Z2753,Z3930⟩,⟨(R u65 Z437 65),Z1464,Z3177,Z4023⟩,⟨Z665,Z1855,Z3572,Z4143⟩,⟨(R u18 Z983 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3803,(R u18 Z983 18)⟩⟩,⟨⟨Z158,Z1251,Z2922,Z3951⟩,⟨Z515,(R u32 Z1502 32),Z3317,Z4044⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1984 u55 55),Z3617,Z4167⟩,⟨Z1043,Z2512,Z3841,Z1043⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2978,Z3973⟩,⟨Z556,(R Z1547 u96 96),Z3434,(R Z4079 u103 103)⟩,⟨(R u18 Z890 18),(R Z2114 u97 97),Z3688,(R u18 Z890 18)⟩,⟨(R u18 Z1077 18),Z2598,Z3881,(R u18 Z1077 18)⟩⟩,⟨⟨Z320,(R u123 Z1382 123),(R u127 (R u123 Z3055 123) 127),Z3997⟩,⟨Z632,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u102 102),Z3496,Z4116⟩,⟨Z934,(R Z2196 u59 59),Z3741,Z934⟩,⟨Z1135,(R u120 Z2680 120),(R Z3910 u72 72),Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1199 32),(R Z2776 u56 56),Z3935⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R Z3199 u61 61),Z4028⟩,⟨Z680,Z1868,Z3578,Z4150⟩,⟨(R u82 Z1000 82),Z2338,Z3809,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1262,(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z520,Z1510,Z3323,Z4049⟩,⟨(R u112 (R u80 Z807 80) 112),Z2074,Z3633,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1051,(R Z2539 u97 97),Z3854,Z1051⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2998,Z3978⟩,⟨(R (R Z588 u16 16) u28 28),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z3458,Z4091⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3706,(R u82 Z903 82)⟩,⟨(R u18 Z1089 18),(R (R Z2620 u55 55) u59 59),Z3885,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z1428,(R u127 (R u123 Z3062 123) 127),Z4006⟩,⟨Z643,Z1763,Z3517,Z4121⟩,⟨Z940,Z2233,Z3773,Z940⟩,⟨(R (R Z1154 u31 31) u55 55),Z2707,(R Z3916 u72 72),(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R (R Z2726 u55 55) u61 61),Z3921⟩,⟨(R u1 Z417 1),(R Z1442 u96 96),Z3088,Z4014⟩,⟨Z656,(R (R (R Z1795 u97 97) u100 100) u103 103),Z3538,Z4127⟩,⟨Z960,Z2283,Z3789,Z960⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u120 Z2794 120),Z3941⟩,⟨Z460,(R (R Z1495 u95 95) u125 125),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4034⟩,⟨(R u80 Z700 80),(R u34 Z1911 34),Z3595,Z4156⟩,⟨Z1021,(R u63 Z2398 63),Z3823,Z1021⟩⟩,⟨⟨(R u1 Z213 1),Z1280,(R u123 Z2953 123),Z3962⟩,⟨Z529,(R u32 Z1516 32),Z3333,Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),Z2086,Z3644,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1064,(R u34 (R u18 Z2561 18) 34),Z3868,Z1064⟩⟩,⟨⟨Z308,Z1355,Z3010,Z3983⟩,⟨Z622,(R u32 (R (R Z1632 u16 16) u28 28) 32),Z3465,(R Z4107 u103 103)⟩,⟨(R u82 Z912 82),(R (R Z2166 u108 108) u110 110),Z3722,(R u82 Z912 82)⟩,⟨(R u82 Z1109 82),(R Z2643 u119 119),(R Z3898 u72 72),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨(R u1 Z424 1),Z1447,(R (R Z3096 u28 28) u59 59),Z4018⟩,⟨Z660,(R Z1824 u40 40),Z3546,Z4132⟩,⟨Z970,(R Z2300 u61 61),Z3799,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1245,(R u120 (R u104 Z2904 104) 120),Z3945⟩,⟨(R Z506 u66 66),(R (R Z1499 u95 95) u125 125),(R u63 Z3265 63),Z4040⟩,⟨Z737,(R (R Z1979 u40 40) u55 55),Z3614,Z4161⟩,⟨Z1037,Z2488,Z3837,Z1037⟩⟩,⟨⟨(R u65 Z233 65),Z1288,Z2969,(R Z3969 u103 103)⟩,⟨Z550,Z1534,Z3341,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),Z2097,Z3683,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1071,(R u98 (R u82 Z2587 82) 98),Z3878,Z1071⟩⟩,⟨⟨Z315,(R (R Z1367 u31 31) u59 59),(R u127 (R u123 Z3049 123) 127),(R Z3994 u103 103)⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z3491,(R Z4112 u103 103)⟩,⟨Z922,(R Z2191 u59 59),Z3737,Z922⟩,⟨Z1129,Z2657,(R (R Z3906 u72 72) u103 103),Z1129⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1187 32),Z2761,Z3932⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z3194,Z4024⟩,⟨Z666,Z1860,Z3574,Z4144⟩,⟨(R Z995 u28 28),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3805,(R Z995 u28 28)⟩⟩,⟨⟨Z159,Z1254,Z2932,Z3953⟩,⟨Z517,(R u32 Z1503 32),Z3318,Z4045⟩,⟨(R u80 Z751 80),Z2064,Z3619,(R u80 Z751 80)⟩,⟨Z1044,Z2513,Z3842,Z1044⟩⟩,⟨⟨Z249,(R u82 Z1319 82),Z2991,Z3974⟩,⟨Z557,(R Z1549 u96 96),Z3439,Z4081⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u97 97),Z3697,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1081 18),(R (R Z2615 u55 55) u59 59),Z3882,(R u18 Z1081 18)⟩⟩,⟨⟨Z340,(R u123 Z1383 123),(R u127 (R u123 Z3056 123) 127),Z3998⟩,⟨Z633,Z1746,Z3498,Z4117⟩,⟨Z935,(R u123 Z2212 123),Z3756,Z935⟩,⟨Z1141,(R u120 Z2691 120),(R Z3912 u72 72),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1205 u56 56),(R Z2779 u56 56),Z3937⟩,⟨(R u65 Z449 65),Z1478,(R Z3200 u61 61),Z4029⟩,⟨(R Z692 u16 16),Z1898,Z3579,Z4151⟩,⟨(R u82 Z1007 82),Z2339,Z3810,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1267,(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨Z522,(R u32 Z1512 32),Z3324,Z4051⟩,⟨(R u112 (R u80 Z810 80) 112),Z2076,Z3635,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1052,Z2541,Z3858,Z1052⟩⟩,⟨⟨Z302,(R u82 Z1331 82),Z3001,Z3979⟩,⟨(R (R Z590 u16 16) u28 28),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z3460,Z4097⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3716,(R u82 Z906 82)⟩,⟨(R u18 Z1095 18),(R u123 Z2622 123),Z3886,(R u18 Z1095 18)⟩⟩,⟨⟨Z356,Z1429,(R u127 (R u123 Z3063 123) 127),Z4007⟩,⟨Z647,Z1764,Z3521,Z4122⟩,⟨Z941,Z2239,Z3774,Z941⟩,⟨(R (R Z1155 u31 31) u55 55),Z2719,(R Z3917 u72 72),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2732,Z3922⟩,⟨(R u1 Z420 1),(R Z1443 u96 96),(R Z3092 u59 59),Z4015⟩,⟨Z657,(R u34 Z1801 34),Z3540,Z4128⟩,⟨Z961,Z2294,Z3791,Z961⟩⟩,⟨⟨(R u65 Z125 65),Z1236,(R Z2804 u102 102),Z3942⟩,⟨Z471,(R (R Z1496 u95 95) u125 125),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4036⟩,⟨(R Z722 u110 110),(R u34 Z1922 34),Z3596,Z4157⟩,⟨Z1023,(R u63 Z2399 63),Z3830,Z1023⟩⟩,⟨⟨(R u65 Z227 65),Z1282,(R Z2963 u125 125),Z3963⟩,⟨Z530,Z1525,Z3335,Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),Z2091,Z3651,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1065,(R u98 (R u82 Z2577 82) 98),Z3873,Z1065⟩⟩,⟨⟨Z309,(R (R (R Z1363 u28 28) u31 31) u59 59),Z3013,Z3984⟩,⟨Z625,(R u34 (R u1 Z1663 1) 34),Z3467,(R Z4108 u103 103)⟩,⟨(R u82 Z914 82),Z2170,Z3724,(R u82 Z914 82)⟩,⟨(R u82 Z1113 82),Z2647,(R Z3900 u72 72),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1181 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨(R u1 Z426 1),Z1452,(R u123 Z3099 123),Z4020⟩,⟨Z663,Z1852,Z3553,Z4141⟩,⟨(R u18 Z971 18),(R Z2302 u61 61),Z3800,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3949 u103 103)⟩,⟨Z512,Z1500,(R u63 (R u32 Z3268 32) 63),Z4042⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1982 u40 40) u55 55),Z3615,Z4165⟩,⟨Z1038,Z2499,Z3839,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),Z2971,Z3970⟩,⟨Z551,Z1535,Z3395,Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),Z2103,Z3684,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1072,Z2594,Z3879,Z1072⟩⟩,⟨⟨Z317,(R u123 Z1371 123),(R u127 (R u123 Z3050 123) 127),Z3995⟩,⟨Z630,(R u34 Z1723 34),Z3493,(R Z4113 u103 103)⟩,⟨Z924,(R Z2193 u59 59),Z3738,Z924⟩,⟨Z1130,(R Z2670 u56 56),(R Z3907 u72 72),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1190 32),Z2762,Z3933⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),Z3195,Z4026⟩,⟨Z671,Z1866,Z3575,Z4148⟩,⟨(R u82 Z997 82),(R (R Z2328 u111 111) u125 125),Z3806,(R u82 Z997 82)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),Z1256,(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨Z518,(R u32 Z1504 32),Z3319,Z4047⟩,⟨(R u80 Z752 80),Z2065,Z3620,(R u80 Z752 80)⟩,⟨Z1046,(R Z2537 u97 97),Z3848,Z1046⟩⟩,⟨⟨Z261,(R u82 Z1322 82),Z2992,Z3975⟩,⟨Z562,(R Z1550 u96 96),Z3445,Z4083⟩,⟨(R u82 Z901 82),Z2117,Z3703,(R u82 Z901 82)⟩,⟨(R u18 Z1083 18),(R (R Z2616 u55 55) u59 59),Z3883,(R u18 Z1083 18)⟩⟩,⟨⟨Z343,(R u123 Z1387 123),(R u127 (R u123 Z3057 123) 127),Z4002⟩,⟨Z634,Z1751,Z3505,Z4118⟩,⟨Z936,(R (R Z2218 u108 108) u111 111),Z3763,Z936⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2697 u100 100),(R Z3913 u72 72),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z1212 120),(R u120 Z2781 120),Z3938⟩,⟨(R u65 Z450 65),Z1479,Z3221,Z4031⟩,⟨(R Z694 u16 16),(R (R (R Z1900 u97 97) u102 102) u103 103),Z3589,Z4152⟩,⟨(R u82 Z1009 82),Z2349,Z3813,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R u123 Z2940 123),Z3959⟩,⟨Z524,(R u32 Z1513 32),Z3325,(R Z4053 u103 103)⟩,⟨(R u112 (R u80 Z816 80) 112),Z2077,Z3637,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1053,(R u34 (R u18 Z2551 18) 34),Z3860,Z1053⟩⟩,⟨⟨Z304,(R u82 Z1332 82),Z3003,Z3980⟩,⟨(R Z615 u108 108),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z3462,(R Z4103 u103 103)⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3718,(R u82 Z907 82)⟩,⟨Z1100,Z2624,(R Z3895 u72 72),Z1100⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z1436,(R u123 Z3068 123),Z4008⟩,⟨Z648,Z1765,Z3524,Z4123⟩,⟨Z948,Z2243,Z3784,Z948⟩,⟨Z1156,(R (R Z2721 u55 55) u61 61),Z3918,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2736,Z3923⟩,⟨(R u1 Z421 1),(R Z1445 u96 96),(R (R Z3093 u28 28) u59 59),Z4016⟩,⟨Z658,(R u34 Z1802 34),Z3542,Z4130⟩,⟨Z962,(R Z2297 u61 61),Z3793,Z962⟩⟩,⟨⟨(R u65 Z126 65),Z1239,(R u120 (R u104 Z2897 104) 120),Z3943⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),(R u63 Z3235 63),(R Z4038 u103 103)⟩,⟨Z724,Z1971,Z3602,Z4159⟩,⟨Z1025,(R u63 Z2401 63),Z3833,Z1025⟩⟩,⟨⟨(R u65 Z231 65),Z1285,Z2965,Z3964⟩,⟨Z531,Z1532,Z3337,Z4059⟩,⟨(R u18 (R u1 Z840 1) 18),Z2094,Z3654,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1069,(R u98 (R u82 Z2583 82) 98),Z3874,Z1069⟩⟩,⟨⟨Z310,(R (R (R Z1364 u28 28) u31 31) u59 59),Z3015,Z3985⟩,⟨Z626,(R u34 (R u1 Z1666 1) 34),Z3488,(R Z4109 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2174,Z3733,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1115 82),Z2655,(R Z3901 u72 72),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨(R u65 Z434 65),Z1453,(R (R Z3123 u108 108) u128 128),(R Z4022 u103 103)⟩,⟨Z664,Z1854,Z3559,Z4142⟩,⟨(R u18 Z974 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3801,(R u18 Z974 18)⟩⟩,⟨⟨Z146,Z1248,Z2912,Z3950⟩,⟨Z513,(R u32 Z1501 32),(R u63 (R u32 Z3271 32) 63),Z4043⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1983 u40 40) u55 55),Z3616,Z4166⟩,⟨Z1039,Z2511,Z3840,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),Z2972,Z3971⟩,⟨Z555,Z1536,Z3399,Z4064⟩,⟨(R u82 (R u65 Z866 65) 82),Z2109,Z3686,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1074,Z2597,Z3880,Z1074⟩⟩,⟨⟨Z318,(R u123 Z1376 123),(R u127 (R u123 Z3051 123) 127),Z3996⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z3495,Z4114⟩,⟨Z926,(R Z2195 u59 59),Z3739,Z926⟩,⟨Z1132,(R Z2673 u56 56),(R Z3908 u72 72),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1196 32),Z2773,Z3934⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R Z3198 u61 61),Z4027⟩,⟨Z678,Z1867,Z3577,Z4149⟩,⟨(R u82 Z998 82),Z2336,Z3808,(R u82 Z998 82)⟩⟩,⟨⟨Z194,Z1260,(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z519,Z1507,Z3321,Z4048⟩,⟨(R (R Z776 u95 95) u111 111),Z2070,Z3632,(R (R Z776 u95 95) u111 111)⟩,⟨Z1048,(R Z2538 u97 97),Z3849,Z1048⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R u82 Z1323 82),Z2997,Z3976⟩,⟨Z574,(R Z1552 u96 96),Z3452,Z4088⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3704,(R u82 Z902 82)⟩,⟨(R u18 Z1087 18),(R (R Z2619 u55 55) u59 59),Z3884,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z1388 u95 95),(R u127 (R u123 Z3061 123) 127),Z4005⟩,⟨Z639,Z1752,Z3515,Z4119⟩,⟨Z937,Z2231,Z3765,Z937⟩,⟨(R (R Z1153 u31 31) u55 55),Z2700,(R Z3915 u72 72),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z1215 120),(R u120 Z2783 120),Z3939⟩,⟨(R u65 Z452 65),Z1481,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4032⟩,⟨(R Z695 u16 16),(R (R (R Z1901 u97 97) u102 102) u103 103),Z3591,Z4153⟩,⟨(R u82 Z1011 82),(R u63 Z2394 63),Z3816,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u123 Z2941 123),Z3960⟩,⟨Z525,(R u32 Z1514 32),Z3327,Z4054⟩,⟨(R (R u80 (R Z824 u72 72) 80) u96 96),Z2080,Z3639,(R (R u80 (R Z824 u72 72) 80) u96 96)⟩,⟨Z1058,(R u34 (R u18 Z2557 18) 34),Z3861,Z1058⟩⟩,⟨⟨Z305,Z1337,Z3004,Z3981⟩,⟨Z618,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3463,(R Z4104 u103 103)⟩,⟨(R u82 Z909 82),(R u98 Z2152 98),Z3719,(R u82 Z909 82)⟩,⟨(R u82 Z1103 82),(R u123 Z2629 123),(R Z3896 u72 72),(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z1440,Z3071,Z4012⟩,⟨Z650,Z1768,Z3528,Z4125⟩,⟨Z949,Z2276,Z3786,Z949⟩,⟨Z1158,(R (R Z2722 u55 55) u61 61),Z3919,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
