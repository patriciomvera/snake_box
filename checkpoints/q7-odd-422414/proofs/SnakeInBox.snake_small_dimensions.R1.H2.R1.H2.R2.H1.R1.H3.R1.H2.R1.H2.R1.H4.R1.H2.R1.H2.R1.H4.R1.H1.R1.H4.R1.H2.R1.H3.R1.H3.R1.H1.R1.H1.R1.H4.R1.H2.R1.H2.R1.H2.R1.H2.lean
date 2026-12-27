import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369715802) (lf 155655) (lf 155655)) (lf 11879686285) (lf 16443416787) (lf 1139544861982818492)) (node (lf 43432789794823) (lf 4094058523) (lf 139103053717661) (lf 3342663)) (node (lf 84122774184073) (lf 1646665) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 10805805208) (lf 12322848423588720590862) (lf 64329148555347) (lf 286750))) (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 14430126230) (lf 3490065)) (node (lf 114910844559497) (lf 8389107741) (lf 6241853473) (lf 3424599)) (node (lf 50029859659787) (lf 58829979623499) (lf 1630362445917470794) (lf 3408255)) (node (lf 1482915) (lf 62127843434513) (lf 68727597867123) (lf 13825761358))) (node (node (node (lf 110512261243017) (lf 138554706460786) (lf 110512261243017) (lf 110512261243017)) (lf 12685058227) (lf 1794139) (lf 3162407)) (node (lf 14161191059) (lf 630857) (lf 827491) (lf 3514795)) (node (lf 121508719730837) (lf 129206509461643) (lf 68726792478765) (lf 133050571571216)) (node (lf 1035920284480454790) (lf 1728595) (lf 136905641074869) (lf 16644333688))) (node (node (lf 11476885643) (lf 1368215) (lf 1810525) (lf 3506491)) (node (lf 47830836387863) (lf 56630687883271) (lf 1612345298024710182) (lf 3178861)) (node (lf 2214846493) (lf 14832738507) (lf 8855504637150434525356) (lf 133051108442136)) (node (lf 368683) (lf 120410953375891) (lf 136905574121656) (lf 126457662455886)))) (node (node (node (node (lf 1335431) (lf 133055537627226) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 16443416725) (lf 3187075)) (node (lf 113809185431691) (lf 172627352436762) (lf 1135028616360984732) (lf 3342667)) (node (lf 720660063086346376) (lf 7047094345) (lf 132506789404873) (lf 3424633)) (node (lf 319523) (lf 114363102478534) (lf 1666395641519816754) (lf 14362001438))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 16308936883) (lf 66526426882133) (lf 3490077)) (node (lf 7674638256168252850316) (lf 138551150149804) (lf 1585318752055656480) (lf 3359067)) (node (lf 120407060603027) (lf 58829979607051) (lf 130307900334283) (lf 3539327)) (node (lf 1482925) (lf 7583965201) (lf 68727597867061) (lf 14631067738))) (node (node (lf 1006739467) (lf 12416622741) (lf 12765570287955625000986) (lf 3359023)) (node (lf 12013756563) (lf 1679561) (lf 1876195) (lf 3408231)) (node (lf 8117414157133615939724) (lf 1053955576194228362) (lf 110016824868412175078228012) (lf 10200793112)) (node (lf 7046766601) (lf 63228026216531) (lf 9298262528114529304756) (lf 14362001475))) (node (node (lf 86321394720907) (lf 8120639541) (lf 6241869853) (lf 3408193)) (node (lf 10256777027746147745798) (lf 127007486189767) (lf 127558852821190) (lf 3285391)) (node (lf 2214846481) (lf 15906513101) (lf 1657386792527921232) (lf 10469269532)) (node (lf 7181000715) (lf 981902380739747986) (lf 2072701) (lf 136353267253326)))) (node (node (node (node (lf 89070240874630) (lf 15436914790) (lf 89070240874630) (lf 89070240874630)) (lf 20267188238) (lf 48934106488855) (lf 3293443)) (node (lf 113259362508934) (lf 499757) (lf 778271) (lf 3490127)) (node (lf 828750302635262088) (lf 13490512009) (lf 136905372803273) (lf 3375485)) (node (lf 1368227) (lf 113813011087502) (lf 134706483716275) (lf 15435874334))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 66526426882121) (lf 3473695)) (node (lf 1543675923) (lf 21475328056) (lf 1859683) (lf 3195229)) (node (lf 119857237680266) (lf 120410416455883) (lf 1062978719843958954) (lf 10939924496)) (node (lf 1368103) (lf 132505178595529) (lf 139104933028083) (lf 15436374118))) (node (node (lf 2885902347) (lf 9002857885867424759956) (lf 121510733439131) (lf 3522863)) (node (lf 1220629) (lf 1876173) (lf 1892455) (lf 3178857)) (node (lf 18144022421519) (lf 6241755211) (lf 132507057873069) (lf 113259898847256)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 66528306077753) (lf 16107044931))) (node (node (lf 1171471) (lf 11511308765289616048152) (lf 8389369933) (lf 3522881)) (node (lf 118207768879239) (lf 127007083520135) (lf 1908841) (lf 3482023)) (node (lf 2214830097) (lf 15906480269) (lf 132507057856721) (lf 119857237147676)) (node (lf 4094009387) (lf 5973385299) (lf 1711436585662906428) (lf 15369683030)))) (node (node (node (node (lf 4764852231) (lf 16108003440) (lf 4764852231) (lf 4764852231)) (lf 97318323159184) (lf 12617996333166656798742) (lf 3514795)) (node (lf 10035389081661512712200) (lf 8389107741) (lf 6376054863) (lf 3342673)) (node (lf 6107144219) (lf 1044949476249747592) (lf 9150634525732254580904) (lf 3506557)) (node (lf 434217) (lf 5436465225) (lf 134156727894194) (lf 16643981342))) (node (node (node (lf 92919001325703) (lf 133057014022256) (lf 92919001325703) (lf 92919001325703)) (lf 4094107701) (lf 8120901705) (lf 3195173)) (node (lf 3422773267) (lf 581699) (lf 133606435250403) (lf 3375457)) (node (lf 88521223397525) (lf 120410282221707) (lf 68727060930667) (lf 9664503824)) (node (lf 11342766215) (lf 132505178546321) (lf 139104664576181) (lf 16107462768))) (node (node (lf 13624254603) (lf 1515687) (lf 990912328639266970) (lf 3211577)) (node (lf 954862087519248530) (lf 56630151028807) (lf 56631493189671) (lf 3391851)) (node (lf 10551960966121102950414) (lf 5436448781) (lf 139104396091597) (lf 15369175064)) (node (lf 15637881001) (lf 133605361361107) (lf 1693419988130267192) (lf 117661569302606))) (node (node (lf 2080497675) (lf 16711622825) (lf 121510733455517) (lf 3293509)) (node (lf 963853893275631750) (lf 127008023044231) (lf 66527500755017) (lf 3391859)) (node (lf 2214797329) (lf 44535523106831) (lf 132506990543024) (lf 131951865233436)) (node (lf 12684992683) (lf 7852466261) (lf 139104597410012) (lf 133055269191766))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126458467762266) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 14295916693) (lf 1139544861982818492)) (node (lf 5301723143) (lf 4093992987) (lf 139103053652125) (lf 3162443)) (node (lf 101715094462601) (lf 5436416071) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 10805805200) (lf 12322848423038629232654) (lf 64329148555315) (lf 1335326))) (node (node (node (lf 10134560903) (lf 16912449637) (lf 10134560903) (lf 10134560903)) (lf 7717953587) (lf 14430027926) (lf 3211543)) (node (lf 6493974569610265067656) (lf 139100905971869) (lf 6241787937) (lf 3473751)) (node (lf 6107160603) (lf 58829979639883) (lf 1630362445917470762) (lf 3441023)) (node (lf 1417385) (lf 7583965261) (lf 66528306159701) (lf 14362001443))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170901) (lf 51133398278171) (lf 3211559)) (node (lf 10403111059) (lf 696393) (lf 860261) (lf 3539297)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 68727060930637) (lf 136349106503696)) (node (lf 3825541159) (lf 50033618231379) (lf 139104664330421) (lf 16912449571))) (node (node (lf 13624369291) (lf 101167016493206) (lf 6241869909) (lf 3522875)) (node (lf 47830836371475) (lf 98530627489893313900199942) (lf 128108608643271) (lf 3244397)) (node (lf 2214846489) (lf 15906480331) (lf 9298226494919463764140) (lf 136349643374616)) (node (lf 7181017131) (lf 133605092909203) (lf 16712106168) (lf 128656685744206)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 2886000655) (lf 1098999269653364884) (lf 3195139)) (node (lf 113809185431687) (lf 172626681348122) (lf 778331) (lf 3359055)) (node (lf 828750302635278484) (lf 7047159881) (lf 132506789404841) (lf 3449251)) (node (lf 352291) (lf 936862535504150670) (lf 1666395641519685682) (lf 14630469662))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 133602810945683) (lf 5973401673) (lf 3359007)) (node (lf 7674638256168252850312) (lf 138551150149788) (lf 1585318752055590944) (lf 3391835)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 130307900137643) (lf 83572547584016)) (node (lf 1876141) (lf 101553901283135817486237712) (lf 112434528969722038816768052) (lf 1335397))) (node (node (lf 1812062219) (lf 16443187381) (lf 12765570287955624935450) (lf 3408175)) (node (lf 14161240211) (lf 1745097) (lf 1908965) (lf 3424615)) (node (lf 8117414155484147122316) (lf 1053962173263995018) (lf 110016824881924623227781164) (lf 10200834072)) (node (lf 11879653543) (lf 50033618214931) (lf 9298276040562678857908) (lf 14630469699))) (node (node (lf 112709673787531) (lf 3825541145) (lf 68725718605909) (lf 3440961)) (node (lf 10268893331) (lf 113812943986823) (lf 127558852821158) (lf 3375473)) (node (lf 270367) (lf 14027432077) (lf 202317723697256) (lf 10469531676)) (node (lf 129204227498123) (lf 1089988771796639890) (lf 68727329235005) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 166029074677774) (lf 47834326425623) (lf 3326211)) (node (lf 113259295359110) (lf 499741) (lf 6376087639) (lf 3539279)) (node (lf 1269787) (lf 15638077641) (lf 136905372803241) (lf 3391869)) (node (lf 1400995) (lf 1712209) (lf 134706483585203) (lf 15704342558))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 3825639475) (lf 66526426882073) (lf 3490079)) (node (lf 1812127763) (lf 175925887434784) (lf 63229100089443) (lf 3244381)) (node (lf 119857170497674) (lf 129206509478091) (lf 129758144315562) (lf 113259361976336)) (node (lf 6912548903) (lf 114912858284177) (lf 136905641320661) (lf 15704342563))) (node (node (lf 5033385995) (lf 1515699) (lf 121510733373595) (lf 3162419)) (node (lf 86321931657363) (lf 1876181) (lf 57731273482311) (lf 3211625)) (node (lf 17044242358287) (lf 7315497035) (lf 139104127639757) (lf 117657945423896)) (node (lf 12416589993) (lf 120410953392339) (lf 66528305946681) (lf 16241279043))) (node (node (lf 17043571204107) (lf 12416622745) (lf 8389369885) (lf 3178821)) (node (lf 14429659287) (lf 127008023109831) (lf 66528037642343) (lf 3506545)) (node (lf 2214830097) (lf 8707854109071898132620) (lf 132507057660081) (lf 10469810204)) (node (lf 7315234859) (lf 6241820755) (lf 1711436585126035516) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 16241279077) (lf 2617434119) (lf 2617434119)) (lf 131953275011240) (lf 12617996332616565440534) (lf 3547567)) (node (lf 97316511015053) (lf 8389107765) (lf 6376054815) (lf 3342675)) (node (lf 2080595987) (lf 1663051) (lf 9150666052578913616040) (lf 3539325)) (node (lf 10773348927599370633250) (lf 62127843434569) (lf 134156727763122) (lf 16912449566))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 7852204085) (lf 5973286937) (lf 3227941)) (node (lf 5570256915) (lf 614467) (lf 1053968771944571042) (lf 3408225)) (node (lf 121506840682645) (lf 129206375243915) (lf 62129722712141) (lf 126453501706256)) (node (lf 15503532199) (lf 1080978823360118984) (lf 134706483601589) (lf 16241279011))) (node (node (lf 10403045515) (lf 1515671) (lf 120960977617050) (lf 3359035)) (node (lf 1237015) (lf 56630687899719) (lf 1612345848116297798) (lf 3441003)) (node (lf 10551960965571011592206) (lf 7315628109) (lf 139104396091565) (lf 126454038577176)) (node (lf 15637749897) (lf 120410819158163) (lf 1693419988130136120) (lf 119860592590926))) (node (node (lf 43432789794827) (lf 16711622809) (lf 139103053766861) (lf 3342661)) (node (lf 1253401) (lf 963883583378350214) (lf 66527500754985) (lf 3424627)) (node (lf 270361) (lf 43435743043599) (lf 132506722107568) (lf 133051376877596)) (node (lf 11611234445) (lf 7852499029) (lf 139104597409980) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 16443482325) (lf 3129438)) (node (lf 5301854223) (lf 172627352502314) (lf 1135028616763703500) (lf 3244363)) (node (lf 101715094446217) (lf 7047028807) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 10805772432) (lf 114912858300615) (lf 64329148424243) (lf 548894))) (node (node (node (lf 11208302727) (lf 16913309820) (lf 11208302727) (lf 11208302727)) (lf 7717937171) (lf 118211594469526) (lf 3277079)) (node (lf 7674566190327676371080) (lf 139100905906333) (lf 5973352481) (lf 3490135)) (node (lf 6107127827) (lf 50033081278475) (lf 1630362445917274154) (lf 3473791)) (node (lf 1482921) (lf 7583965257) (lf 68727329415253) (lf 14362632278))) (node (node (lf 900812294652502150) (lf 16443154611) (lf 51133398212635) (lf 3309863)) (node (lf 12013723795) (lf 696397) (lf 893029) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1053962173398221003) (lf 68727060930605) (lf 138548129792016)) (node (lf 7046766631) (lf 63227757764691) (lf 9298276040563618513076) (lf 16912769148))) (node (node (lf 13624500363) (lf 1515577) (lf 6241869901) (lf 3350935)) (node (lf 47830836371463) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3309933)) (node (lf 2214846489) (lf 13758980237) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 352267) (lf 133605361344659) (lf 136905574121656) (lf 131955220676686)))) (node (node (node (node (lf 1335435) (lf 138553095848026) (lf 1335435) (lf 1335435)) (lf 20267221030) (lf 1761367) (lf 3227907)) (node (lf 79174434898054) (lf 1548349) (lf 778327) (lf 3408207)) (node (lf 828746454143238280) (lf 14027399367) (lf 136904835915977) (lf 3187075)) (node (lf 417827) (lf 114363102478478) (lf 1666395090623021106) (lf 827422))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 16308920467) (lf 8120901719) (lf 3408159)) (node (lf 7674638256168252833928) (lf 138551150084252) (lf 1585318751787155488) (lf 3490139)) (node (lf 85772310036618) (lf 99740291179273090748661770) (lf 129758144512202) (lf 85771570872336)) (node (lf 1876149) (lf 132505178595533) (lf 112434676543674628493180980) (lf 1876131))) (node (node (lf 2885804043) (lf 16443220149) (lf 12765570287405265141786) (lf 3457327)) (node (lf 14161436819) (lf 1876169) (lf 1941733) (lf 3457383)) (node (lf 8117414157133615890572) (lf 1679437) (lf 139104396091627) (lf 10939990040)) (node (lf 12416524455) (lf 63227757748243) (lf 2039929) (lf 15435874371))) (node (node (lf 95118293082253) (lf 8120639529) (lf 68725718605853) (lf 3473729)) (node (lf 118207768879251) (lf 127008023060679) (lf 127558852591782) (lf 3408241)) (node (lf 2214830105) (lf 15906611405) (lf 202317723697232) (lf 113260167282716)) (node (lf 94569476931722) (lf 1089990970819895442) (lf 1711436585663037532) (lf 119861129461846)))) (node (node (node (node (lf 1543626759) (lf 15705350250) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3350935)) (node (lf 1187857) (lf 1024061) (lf 6376087631) (lf 3178833)) (node (lf 2080612379) (lf 14027399305) (lf 132506789159081) (lf 3416479)) (node (lf 1466531) (lf 5436465229) (lf 133605898215603) (lf 16107044894))) (node (node (node (lf 7305658333200028598407) (lf 136355146301546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094074931) (lf 8120901717) (lf 3522847)) (node (lf 3422740499) (lf 21475328032) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 129207784521898) (lf 117657408552976)) (node (lf 6912532487) (lf 132505178595473) (lf 136905641320629) (lf 15704809578))) (node (node (lf 10403029131) (lf 12416606375) (lf 120410684874907) (lf 3309875)) (node (lf 99516339658901) (lf 125358554317000) (lf 57731273482279) (lf 3342697)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 139104127639725) (lf 119856968712216)) (node (lf 11879653513) (lf 133605092925651) (lf 66527500640313) (lf 16643981379))) (node (node (lf 2080514063) (lf 16711622837) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 14429642899) (lf 118211393151111) (lf 62129454243913) (lf 3539313)) (node (lf 270365) (lf 1695823) (lf 132506990739664) (lf 126454307012636)) (node (lf 7315365933) (lf 7852433491) (lf 139104664527069) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 16242221170) (lf 4764917767) (lf 4764917767)) (lf 131953275011216) (lf 118211661586583) (lf 3383707)) (node (lf 97317584773263) (lf 4094009373) (lf 6375989279) (lf 3359063)) (node (lf 50029859659795) (lf 50033081294923) (lf 1925227) (lf 3359103)) (node (lf 1384611) (lf 7583965263) (lf 133605831098546) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 138554572243056) (lf 92919001391241) (lf 92919001391241)) (lf 7852236853) (lf 8120901657) (lf 3309861)) (node (lf 10403094675) (lf 680003) (lf 1089997568963535010) (lf 3440993)) (node (lf 103914654638221) (lf 129207314800843) (lf 62129722712109) (lf 128652524994576)) (node (lf 127004935774343) (lf 941365585509941392) (lf 139104933028053) (lf 16241680498))) (node (node (lf 11476787339) (lf 12416508055) (lf 120960977551514) (lf 3391803)) (node (lf 17044108140563) (lf 56630687948871) (lf 1612345848116297766) (lf 3457387)) (node (lf 1318945) (lf 6241755149) (lf 132507057627309) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 133604958691475) (lf 1693419987324829752) (lf 13825253454))) (node (node (lf 5301723147) (lf 136901614280857) (lf 121510733389981) (lf 3162439)) (node (lf 48932092846103) (lf 1035941177416278150) (lf 66528037642313) (lf 3539315)) (node (lf 270353) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 15906218155) (lf 7852433429) (lf 139104597278908) (lf 138552827412566))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 14832803989) (lf 3162371)) (node (lf 81605370651179753903570950) (lf 172627352502298) (lf 995415378645057692) (lf 3293515)) (node (lf 6789122479188201341064) (lf 5973352521) (lf 136905372803303) (lf 3375481)) (node (lf 1335331) (lf 113813078204559) (lf 1666395641519816786) (lf 13825064990))) (node (node (node (lf 13355786375) (lf 128658296356966) (lf 13355786375) (lf 13355786375)) (lf 11289920812058490978322) (lf 5973401685) (lf 3391773)) (node (lf 7674638247921714299016) (lf 103915929829532) (lf 1585318752055656528) (lf 3211609)) (node (lf 6107127819) (lf 58829174300683) (lf 1630361895557480490) (lf 3506559)) (node (lf 1876137) (lf 5436416017) (lf 68727597867093) (lf 14630469667))) (node (node (lf 1138699) (lf 12685090997) (lf 12765570287955625001034) (lf 3326247)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 958565) (lf 3342691)) (node (lf 8117414157133615939732) (lf 981897982156300426) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 7046897705) (lf 63228026200147) (lf 9150688575524852891828) (lf 13825065027))) (node (node (lf 7453250302387237781643) (lf 3825639449) (lf 8389369947) (lf 3375425)) (node (lf 10256524826167014998022) (lf 118211393167559) (lf 127008828350631) (lf 3342701)) (node (lf 2214846481) (lf 14832771277) (lf 1974385) (lf 10469228572)) (node (lf 876587) (lf 1089990970954121427) (lf 16712007864) (lf 133054732320846)))) (node (node (node (node (lf 1335443) (lf 15435874405) (lf 1335443) (lf 1335443)) (lf 20267221006) (lf 48934106587159) (lf 3260675)) (node (lf 113259362508938) (lf 499765) (lf 778319) (lf 3457359)) (node (lf 828750302635278472) (lf 15638012103) (lf 136904835915945) (lf 3219847)) (node (lf 811043) (lf 114363102445710) (lf 134706483716307) (lf 1875998))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 1089970077883973778) (lf 5973401625) (lf 3440927)) (node (lf 1204243) (lf 4094107681) (lf 1585317652275527712) (lf 3178845)) (node (lf 119857237680274) (lf 99740291233316286277107722) (lf 129758144512170) (lf 9663922192)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 112434676557187076642734132) (lf 15435874339))) (node (node (lf 5033287691) (lf 16443154581) (lf 121510733439179) (lf 3506479)) (node (lf 7748434236364146507923) (lf 1745101) (lf 2007269) (lf 3539303)) (node (lf 18144022454287) (lf 5436448843) (lf 132507057873101) (lf 10201096216)) (node (lf 11342766217) (lf 63228026183699) (lf 66528306077785) (lf 15704342595))) (node (node (lf 112710479126669) (lf 8120639513) (lf 8389369941) (lf 3506497)) (node (lf 10268893319) (lf 118210990497927) (lf 127008761233574) (lf 3457393)) (node (lf 2214830105) (lf 14832738445) (lf 202317723664464) (lf 117658213859356)) (node (lf 1417261) (lf 1744981) (lf 1711436585663037500) (lf 14362124374)))) (node (node (node (node (lf 2617368583) (lf 16107044965) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3482023)) (node (lf 10035389081661512728584) (lf 8389107765) (lf 6376087583) (lf 3211601)) (node (lf 50029859676187) (lf 15638012041) (lf 8855486620552901755048) (lf 3473789)) (node (lf 1859747) (lf 62127843434573) (lf 134156727894226) (lf 16241279006))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 7852171315) (lf 5973385241) (lf 3178789)) (node (lf 5570224147) (lf 21475295264) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 1941613) (lf 119856431841296)) (node (lf 10847144904496058220550) (lf 132505178579089) (lf 139104664576213) (lf 16107044899))) (node (node (lf 11476770955) (lf 12416606359) (lf 120960977617098) (lf 3326259)) (node (lf 117108525703317) (lf 1630279) (lf 57731273252903) (lf 3359083)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 130307900154029) (lf 10201374744)) (node (lf 15637815465) (lf 118211795902611) (lf 1693419988130267224) (lf 16912449603))) (node (node (lf 5301739535) (lf 12416524441) (lf 139103053766869) (lf 3227973)) (node (lf 14429642887) (lf 127007486173319) (lf 62129454243881) (lf 3359091)) (node (lf 2214797329) (lf 44535523139599) (lf 132506990739632) (lf 128653330300956)) (node (lf 11879686315) (lf 6241853525) (lf 139104127525053) (lf 131955757547606)))) (node (node (node (node (lf 4765048839) (lf 16643981413) (lf 4765048839) (lf 4765048839)) (lf 131953274978448) (lf 14430126278) (lf 3211535)) (node (lf 97316510998665) (lf 8389107757) (lf 6241853521) (lf 3408215)) (node (lf 2080595979) (lf 58829174317131) (lf 59930565173323) (lf 3383707)) (node (lf 1417379) (lf 5436465169) (lf 2007157) (lf 13825064995))) (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 12013707411) (lf 811075) (lf 1089999767986790562) (lf 3490145)) (node (lf 121506572181645) (lf 120410416439435) (lf 68726792478797) (lf 131951059927056)) (node (lf 15503515783) (lf 1080978823225868432) (lf 139104933028021) (lf 16643981347))) (node (node (lf 13624270987) (lf 1466519) (lf 120410617757850) (lf 3473723)) (node (lf 17044108140551) (lf 56630151012359) (lf 1612345848116068390) (lf 3539307)) (node (lf 2214846493) (lf 14027432139) (lf 139104127393965) (lf 131951596797976)) (node (lf 1400875) (lf 133605361377491) (lf 16712106216) (lf 15369617486))) (node (node (lf 2080497671) (lf 4094058539) (lf 139103053766813) (lf 3211591)) (node (lf 48932092846089) (lf 1035945575462789254) (lf 66528037642281) (lf 3228021)) (node (lf 88521223381137) (lf 12322848423588720623630) (lf 1990771) (lf 138548935098396)) (node (lf 12685025453) (lf 14832804051) (lf 139104060407996) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1522422c3df083d 0x123c1be4847898a 0xafc26d4849873a 0x63c26e484b8572) (w 0xc341c6484d8312 0xb5c26d484f8722 0x214e16b841e90a3 0x199c315c71f0c55)) (q (w 0x215e21e875a90ab 0xad242cc71f0ccd 0x10f43af485b90aa 0x48c0aa485d9076) (w 0x1e64245816b10bf 0xebc1c648619016 0x19c630d867090c7 0x215c4164865856e))) (q (q (w 0xadc30c866e90af 0x1c2c38448678c66 0x13a2335c66b10d3 0x1c7c324486b8972) (w 0x1c2438586bc90db 0x5ac24884ac8e13 0x21c627985d690df 0x1812439c62b0d71)) (q (w 0x21de30c88758e4e 0x21ee0ac88798c66 0x187630e871d0c09 0x1c7c38e487d8e0e) (w 0x12b443fc6050d72 0x196e38f865a9103 0x220e41483a90e75 0x22163ca83a90e5d)))) (q (q (q (w 0x66c33c86b70c79 0x21f42ed4887858e 0x1b3630b86cc9113 0x21f4438488b89c2) (w 0x192642c8648911b 0x146a447c33d08ad 0xa41c7489183a2 0x1c7438f86ea9127)) (q (w 0x225627986050ade 0x225e1d783b305a9 0x18d244cc33505a9 0x1c1437146358c36) (w 0x66c2a4863b1137 0x152444d8676913b 0x1b043104549858e 0x226e43686ea8c43))) (q (q (w 0x227e40384690ef1 0x228632686f10c61 0x108a451c2930ef1 0x12343f648a581e2) (w 0x48c0ab48a78916 0x15ba455c16b1153 0x12443c548ad89e6 0x79c10748af8916)) (q (w 0x22ce2ea856e9163 0x1ae437582b7095a 0x1c3432948b58cce 0x194e0cd82270c6e) (w 0x172a45bc2950561 0xc3421148b98496 0xbf41d682d49177 0x22840ab48bd861a))))) (q (q (q (q (w 0x7e40fe85fa917f 0x230e32d86669183 0x166a462c54d0ae9 0x21540ac48c78b62) (w 0x1c5435d48c9856a 0x14442ef48cb8e26 0x233e3d28010919b 0x1afa468c277020d)) (q (w 0x235633788d38d82 0x1bc434748d78956 0x1a46360869091b3 0x21cc25548db8c9e) (w 0x1c4c38a866891bb 0x1aa638f86a891bf 0x186433048e18d72 0x239638a865c91c7))) (q (q (w 0x238c35648e78c5a 0x1ea63d4801091c7 0xad2474c6a90e21 0x1f1400848eb91ae) (w 0xb1c30a867a91db 0xbcc1c448ef8c7e 0x1c8e391860491e3 0x23ce23d833108b9)) (q (w 0x193247ac8d50569 0xa9c2fd48f78c2e 0x6ac0d684cd099e 0x4c4005812e91f3) (w 0x1e1c24d87d8825f 0x127424c87888263 0x1eb400841318262 0xa1a47dc2d50f5b)))) (q (q (q (w 0x133c2fc48fd8442 0x1c2c35048ff899a 0x1064480c62f0d43 0x1a7638f869c9207) (w 0x186c37a49058e0e 0x1bc439249078ade 0x1942326c6050c9a 0x11ec16a49098c36)) (q (w 0x243638a87129217 0x18e230cc6190c65 0x18ce0cd86590e1e 0x19663f887a5035d) (w 0x17ea3d2c673058d 0x6ba487c4cd099e 0x18fa3e2c8250f8a 0x178a30ac19b0c2a))) (q (q (w 0xf84210463f8b62 0x244e2ac85749223 0x14ba48ac5b10b31 0x1c7c34549178972) (w 0x1aaa48cc6b90d17 0x1a7e34f891b8e2a 0x177a48ec2e7071d 0x2364318491f8b62)) (q (w 0x248e2ac85789243 0xe3c1c4805f0119 0x249e4818158924b 0x200a494c33f08ad) (w 0xa4c3bf492b8792 0x216438e492d852a 0x1dd238ec605056a 0xa4c3bd48598526)))))) (q (q (q (q (q (w 0x24c64338158925f 0x207c138c63304e1 0x1e863d080108c67 0x24ce24684910f11) (w 0x1e4a49ac4910f21 0x24e63cb89378966 0x90c06c493b8922 0x24fe248878e927b)) (q (w 0x165a4a0c4910f05 0x10824a1c4c9099e 0x6440e0494587ae 0x72c0e8857a8383) (w 0x15dc1898518928f 0x4543ba49498af2 0x1b04393494b8f22 0x132c26785e08e4f))) (q (q (w 0x253e30b86ee929b 0x25461d885090631 0x254e0fc82070a65 0x255626683690ac9) (w 0xefe16582cf077d 0x1c1c36bc71f0dad 0x256617b838e92af 0x256e14c81e70511)) (q (w 0x1bea4aec89b0ad5 0x17405146fb8e16 0x1c7c37b495f80ae 0x1c7e0e982188def) (w 0x258629086d70e21 0xc624b1c6f70dd5 0x1c1c2ee496583b2 0x25a6266856292cf)))) (q (q (q (w 0x18dc4b5c70d0c0d 0x1e624b6c19b0006 0x1c5437c496f8b42 0x25c60f382128df3) (w 0xad24b7c96f0f35 0xa324c20f0c92 0xbfa303c6090c0e 0x10f42574609861a)) (q (w 0x25d648686ec92e7 0x162a4bbc031071d 0x18241c649798b42 0x230c14446098722) (w 0x25ee1d882d49187 0x17c230dc61b0cc5 0xa642f846638b42 0x132425e497d88e6))) (q (q (w 0x196c38844bd832e 0x14d24c0c28712ff 0xe424c1c06100c6 0x17c29a4985867a) (w 0x13cc4b3498780ba 0x26261d4856e92cf 0x19b24c5c54d0a5d 0x12443c346178c2e)) (q (w 0x22bc19e898d891e 0x26462cf85f8931f 0x17f230bc6170ddd 0x26562cf8993851a) (w 0x1d224cbc54d0bf1 0x11dc48549998922 0x83a4cdc4571217 0x2504008499d92ba))))) (q (q (q (q (w 0x267e27883189283 0x26862c385371321 0x1b724d1c4910f25 0x197e32f86dd8de2) (w 0x26962ff824d0bf1 0xa224d3c1e70a49 0x26a60f385250cbe 0x148a36cc7150db1)) (q (w 0xfaa32fc2890cbe 0xec41c749ab8802 0x15ce2b98560935b 0x17fa4d7c4b30a4d) (w 0x186c14249b18a6e 0x26d628485749367 0x262444dc89b041d 0x26e620285fe936f))) (q (q (w 0x1a0a4ddc4f109b5 0x16843f546838e1a 0x26fe19e845e937b 0x17ca4e0c5bd0bf9) (w 0x13c42ef49c38a72 0x271e1ef845e938b 0x1b2a4e4c5390ad9 0x257410846cb8e16)) (q (w 0x257617983908e17 0xe224e5c05b0719 0x30c21049cd85ce 0x27461b0845a939f) (w 0x15d42bc81d70a31 0x275617a842493a7 0x17224ebc3ff05a9 0x27662ef85e70496)))) (q (q (q (w 0x8724edc4330bb5 0x107a10ec21f0346 0x2684290421f870a 0x277e27885e693bb) (w 0x177c2f181d90a2d 0x25864b085f293c3 0x83a44dc89b0ad9 0x241c32849e391ee)) (q (w 0x1d363a680108ca3 0xb1c001896b0ce5 0x6760ce80108ce7 0x17fa483c1e70cbd) (w 0x4643b7496b851a 0x132425d49e58fda 0x279e47a84a88977 0xe424f4c3a90959))) (q (q (w 0x1b0437949eb80c6 0x27be1ef842093db 0x116c4f8c4050b2d 0xcf41c449f387b2) (w 0x177c0ec85e293eb 0xd9c1b780a693ef 0x27464e8845e93f3 0x27ee24d80e102a9)) (q (w 0x18b24fec4e70979 0x168444449ff8e2a 0x280e43f84a89403 0x111c502c91b0e41) (w 0x122c2338a078c0a 0xc7419286729413 0xc4c18684ec863b 0x283625c85969417))))))) (q (q (q (q (q (q (w 0xd22473c8e70511 0x283e22d845700c6 0x171a508c2a10565 0x158a509c2450b26) (w 0x1074205456386da 0x13c42cf85d6942b 0x286629c8520942f 0x1aaa50dc5070af5)) (q (w 0xf0c33946ab93fe 0x1c9430249ff8796 0xada378c6f10e4b 0x80c2b14a1d84de) (w 0x1ab22b1c57b0aea 0x21cc256487790ee 0x287e08a815490e7 0x27ec070842f1205))) (q (q (w 0x2a401080449207 0xbcc2124021815a 0xe3c01589249443 0x272e03189ca924b) (w 0x1a22390c7210c09 0xc19686130cca 0x28962a9852c9447 0x27b435f4a278666)) (q (w 0x13d41d285688d7f 0x66c1fc88ee93db 0x1a3e378868e91df 0x552514c87902a9) (w 0x142c275487390e6 0x280a516c1bb1457 0x72c0e04a2f88c2 0x181439386a49463)))) (q (q (q (w 0x21e643c885e8e4f 0x1c82519c4731405 0x1c4e3898a358e2a 0x119c5014a378bda) (w 0x19ee33d82c69473 0x6bc2b281bd1455 0x28ae12f8420837b 0x1bba51dc8df0be5)) (q (w 0x1bc62b486ef8de2 0x1a924e2c9c509b5 0x186c39446a58d82 0x284251ec6050516) (w 0xc42104a118ce2 0x9ec2f24a3f883e 0xe3401683889483 0x291613d85e29487))) (q (q (w 0x275417a80290721 0x28fc17e841e948f 0xe2452182fe9493 0x293613c85e69497) (w 0x12aa527c39d0ad9 0x5ac2248a5191c2 0x1c9c20a4a538246 0x19e435b870094ab)) (q (w 0x136a52bc2c70b5a 0x1a8420b4a5989e6 0x94c2f146bd8d7a 0x13ac0e685e694b7) (w 0x94c2cc41cd8a1e 0x29760dd84ea84a7 0x16d452fc2290b31 0x19de33b82c694c3))))) (q (q (q (q (w 0x13a4275803305f5 0x299617b84ee94c7 0x2246274889109dd 0xa2432eca350cb9) (w 0x299e28385de946b 0x17e2534c02b071d 0xc6c2994a6b8b62 0x254c1534a6d83be)) (q (w 0x29c6091828a94df 0x292a539c0370149 0x74428b4a758666 0x29e6091844a94ef) (w 0x172a33cc679058d 0x29ee2cb859d048a 0x1412384c7090bad 0x141626d84e1038a))) (q (q (w 0x102a356c6c10d59 0x1974143440b81ae 0x29f623b85f88cbb 0x14bc2968065068d) (w 0x21fe43f84aa94ff 0x28163028a050891 0x107a540c2dd1091 0x141c2ba4a8385e6)) (q (w 0x2fe05f893c950b 0x8ba25dc1970975 0x133c2e3422f832a 0x172626785c88b8f) (w 0x7b225fc197097d 0x133c2e241ed8326 0x22e626788b88b8b 0x15822e5c4cf0b95)))) (q (q (q (w 0x132c28b4561899a 0x146e265851a8a2f 0x14622b2c4cd0ac9 0x133c50945198996) (w 0x14062618500927b 0xcba2d6c4c70b59 0xaec196432f8576 0xcae15d832a865b)) (q (w 0x16ba281c4c30a05 0x131c2d545af898e 0x89e0c682268b57 0x151a2a5c4c50a95) (w 0xaf41e84547898a 0x6de0c481b687a3 0xb8a172c2b905c9 0x63c25a42e38572))) (q (q (w 0x12de0c784b6896b 0x2542509c0ed1289 0x13342b9495185d2 0x217e24b885e8ae7) (w 0x194a455c4911155 0x1efc3194653831a 0x288e15d8a228c67 0x28e218ec2bb0639)) (q (w 0x12444814a398916 0x27fe15e89fe9207 0x6f2439c49110e5 0x184400141bd8012) (w 0x184e30980028c23 0xa305c60b0005 0x183c001460d8c1a 0x183e31b819a8007)))))) (q (q (q (q (q (w 0x66a31bc6390335 0x18f40cd46398c76 0xb1e33a82c68337 0x189a302c7290c09) (w 0x1b0431446278e2a 0x18ee386867c8c53 0x1ac231ec70d0c81 0x1c3c30546418e1e)) (q (w 0x18de38786368c17 0x1bfa163c70f058d 0x1c1430646758e0a 0x18e638286388c1b) (w 0xa33bc7050ced 0x1adc34340038dd2 0x184635b86108cfb 0x191a33cc6b70cf1))) (q (q (w 0x199432b46478cca 0x184e33286128caf 0x420c8c1910021 0x65c00841a18342) (w 0x61e0c38010832f 0x420c9c1930021 0x67c0084195832a 0x19963ce8010833f)) (q (w 0x42343c7ab0021 0x1ec400846b18f06 0x1b063de80108d6f 0x42374c7b90021) (w 0x1ed400846ff8f82 0x4639880108e0b 0x6ba004c009035d 0x3c0d7400d801a)))) (q (q (q (w 0x6be15f84b4801f 0x6ba25ac2bf096d 0x130425a41af8982 0x12de26484be896b) (w 0x15ca25fc4011279 0x594481457386d2 0x6f626681bc8e1b 0xfa2387c2d70711)) (q (w 0x1c56066819505f2 0x80c0d185190af5 0x1cc64e9872992d2 0x6523c1c0250381) (w 0xaca3cec00d0012 0x3342cc47ab8526 0xdb42bc47b187d2 0x1ee62ac89d28f6b))) (q (q (w 0x13ee27c84fb110d 0x15b23dec61d0ccd 0xa5414346ef8dde 0x240e19c845c8f83) (w 0x24f61498115050d 0x27c2543c3311495 0x10042ce49f187fe 0x24840ab4a898b32)) (q (w 0x17c1a54a8b8706 0x25a2546c38f0712 0x25a62ba857b0406 0x2a3e2fe82070ac1) (w 0x394548c0e30c25 0xa7c30a4a9382b2 0x17cc474844a853f 0x23a614c846d0232))))) (q (q (q (q (w 0xad254ac5b314cd 0xada54bc2950c2e 0x28ec15a4a998f7a 0x1a3e347837e9537) (w 0x19ae15b866b0bb9 0x1a6a54ec57509e2 0xf042cd469b8c26 0x2a861368652953f)) (q (w 0x2a6a4bfc97f0511 0x2a6e28385750a6e 0x862377c5390ddd 0x15e42ff850b03fe) (w 0x17c2551c5590aea 0x1ef41594aa58e26 0x161c28f85ec8f7b 0x17c228fc90d088e))) (q (q (w 0x8842c54aa78b0a 0x2aae20085fc9553 0x1592556c28d0e39 0x2ac629a8aaf83fa) (w 0x2a0c1c284bd0a5a 0x167c2c34ab3883e 0x2ade2a68a7e956b 0x2ae62a386790dc9)) (q (w 0x255c50c4abb83ea 0x255e2d084b310e2 0x2af62a28543110d 0xb9255fc5390ad1) (w 0x178a560c6130d02 0x2a3c2fc4ac384b6 0x17e2562c5bd151f 0xf042104ac78b7a)))) (q (q (q (w 0x2b2e2cf85e29593 0x2b3e2f88acd84ca 0x15ba568c2950e39 0x17fa569c2b70c2e) (w 0x9342e34ad5849a 0x2b66016842495af 0x17fa503c323140d 0x14b256bc5f915ae)) (q (w 0x5d44f34adb86c2 0x14060e3850095bb 0x2b7e240848305a9 0xf542054ae18bfe) (w 0x1854373440b8b6e 0x2b960bd82b295c7 0x108c20f80c707d9 0x151a574c2ed15cf))) (q (q (w 0x142427445478dc6 0x2b5a576c2ed15d7 0xbb42744aef8596 0xc3c186857495e3) (w 0x15e4189857695e7 0x2bde25c8a7a95eb 0x16b257cc4b90a59 0x165a57dc5dd0476)) (q (w 0x6ec2764afd87aa 0x2bf62db8afc95ff 0x108a57dcafb0bad 0xd441be4b0181e6) (w 0x9b40cd4b0386aa 0x175c28085da960b 0x19dc35984748a03 0x153c19b852c8d67)))))))) (q (q (q (q (q (q (q (w 0xdf4027832e960f 0xd94052432f8702 0x2c2e0bf80a49613 0x12a236ac6150da9) (w 0x9842764b0d9196 0x2c3e17685090842 0xdfa588c03d03b9 0xc3c2754b138636)) (q (w 0x1af42544b1589de 0x2b761498adc8d7b 0x29fa58bc24d0b95 0x2c6625c8af906c2) (w 0x107a58dc2f90845 0x23740aa4b1d95e6 0x2c762a68b1c91bb 0x33a58fc58f0bf5))) (q (q (w 0x2c7c53f4b2181a6 0x117406583ea963f 0x2c9613688b69647 0x2c9e1a3800b07d1) (w 0x1052594c2dd0829 0x174c2f84b2b8782 0x2af413682b0965b 0x17cc2f885a90b4e)) (q (w 0xb2c1868ae6965f 0x2ba61658ae89663 0x1172599c0db1591 0xd2422e4b358636) (w 0x283c1f5800b0196 0x22244ca82b28693 0x1814338826f132b 0x11f423c82d4966f)))) (q (q (q (w 0x14d41b68aae9673 0x167c2f04aaf8a5a 0xacc2f88b3b84ca 0x1b0c35d8671121a) (w 0x141c54d83930956 0x2a6e1ce887e8d77 0x108a59ec1d30bcd 0x8942c54b3f85de)) (q (w 0xf0418d89dc9683 0x108a4eec45b08ba 0x9942f14b4385da 0x9642f34b458566) (w 0xedc2ba4b4789d6 0x38c20d4b498a9e 0x153c2964b4b879a 0x2d3e28882d4969b))) (q (q (w 0x2bc25a8c50d09d1 0x3dc58d4af18a1a 0x2d561f0841e96a7 0x27625abc0e110e5) (w 0x141c5338b59880a 0xb2c28889d896b7 0x17c456682b296bb 0x2c8c22b4acd852a)) (q (w 0x15544a985fe9647 0x2d862a982d496bf 0x116a5b1c2950565 0xa5415a4b658252) (w 0x2da62838b4696cf 0x17825b5c22104c5 0x28925b6c5bf04ea 0x1bec2c34a25866e))))) (q (q (q (q (w 0x9d42f14b6f8e46 0x2dce15285fe96e3 0x143c5264b758aaa 0x144c59e857696ef) (w 0xf40874b3d8a9a 0x2a5e54b856e96f3 0x278428b81a50b91 0x2ca61e48b2896f7)) (q (w 0x16d45b847278e4e 0x2dfe1f2859c96fb 0x15f25c0c90b14d5 0xa5435d457d842a) (w 0x2e0e10385fc8d77 0x2e161b6836308ad 0x2afa5c3c36705a9 0x156c2fd4abf873a))) (q (q (w 0xb542ac8a6a9713 0x1ec63d885969717 0x1c3a5a3c4b9168d 0x1054223870f8636) (w 0x13a25c6c69d0d52 0xc6c1c44b8f85e6 0x2e4e1988b229723 0x288c34082c105c9)) (q (w 0x7402980b30c26 0x105c20a84470892 0x2e5e0fe81ec972b 0x108a2e0c5c10bc5) (w 0x2782449c2f51126 0xb525ccc2cb0b7a 0x1a0c1964b9b8802 0x10044474b9d8f4a)))) (q (q (q (w 0x2b1416a4b9f880a 0x2e4e1678b92958b 0x2b1e4858ac705a9 0x21fa5d0c0531739) (w 0x2ce422e4ba38726 0x105400e82e4974b 0xf245ca4ba7882e 0xb2c1738ae6972b)) (q (w 0x2eae02e838c9753 0x2d325d6c3410a6a 0xf4c5414b4d8666 0x2ec61658486975f) (w 0xb525c6c3c91719 0x1c042d54bb387ba 0x32422d4bb58cf2 0x2b265648448976f))) (q (q (w 0x2ed611e83f91769 0x10825dcc3410719 0x165a5ddc3e301ea 0x2ed42f64bbd8b66) (w 0xccc4314bb58be6 0x2efe199838890c7 0x25a24bdc3ad12f5 0x2f0616a83b10a22)) (q (w 0x10824e6c3b11399 0x141c5a34bc387c6 0x29d61648a74968f 0x1b0a5e2c3d90b2d) (w 0x74c2bd4bc790ca 0x2f2e1738a8c9793 0x1ca64e983630e51 0x275a5e6c59f0b35)))))) (q (q (q (q (q (w 0x21f42ee49d786c2 0x1a743548b9490fb 0x177a5cac4a90d72 0x8842c64bcf8a1a) (w 0x2f4e33c870097a3 0x2e3a5eac6bf0959 0x13c44b44bd78a0e 0xe3416b833109b6)) (q (w 0x7a42934bd9871e 0x29960df8a6497b7 0x2d925eec1bf09d9 0xbdc2764b6587ca) (w 0x31c5414bdf837e 0x2a0a5f0c2f30846 0x30c5104be38802 0xd040f64be58196))) (q (q (w 0x1c2638484ac97cf 0x2b5a5f4c28d0569 0x2d425f5c2cf0ab2 0x2fa42ff4b5185d2) (w 0x2fb61b482d497d3 0x2fbe28782790bc1 0x15ba5f8c1f10c29 0xea44f486bf8d7e)) (q (w 0x2fd606b810897e7 0x10525fbc3c9082d 0x18744b34bf98792 0x238e471828892cf) (w 0x2af25fdc2e7083d 0x11225fec5a90b4e 0x31c0c84bff8232 0xbd4211402f805e)))) (q (q (q (w 0x9bc5e384ac9803 0x301633882b49807 0x22d2603c29311e9 0xa4c38e4c098c3a) (w 0x119c46b8b669817 0x303625c853491af 0x303e27e84ff1579 0x184a30bc6171391)) (q (w 0x1842608c11b023e 0x2b72609c11d0242 0x99c1594add88d2 0x12044e04c15851e) (w 0x248e1db8922982f 0x17f260cc26d0c29 0x13c5114c1b8482 0x27f62bf89fc983b))) (q (q (w 0x307e22e80cb08ad 0x1052493c0e1124d 0xdfa34fc44d0d3e 0x2f4c57d4c219232) (w 0x19ae279866a97a7 0x308e0a480bd0299 0x2b40ed83170041 0x7fc10185fe984b)) (q (w 0x2be425c8ab0984f 0x30a60ff85789563 0x30ae08b849702ad 0x23cc616c2e905a9) (w 0x30c61f089ce985f 0x14cc3ca81df136d 0x12dc27883ad06d2 0x13bc276872f05aa))))) (q (q (q (q (w 0x22c1ef83d31176 0x250452380290056 0xbcc1c8807100b6 0x24cc49f8be511e2) (w 0x26de24888af131a 0x27d429688bb17d9 0x161c4c8879a97cb 0x264637a86fd1392)) (q (w 0x30ce4c68c011265 0x17fc30d828d0511 0x8844c049919322 0x14dc4c0c59b0be6) (w 0x256a559c5331566 0x268c4e187110cb6 0x250403082991566 0x30c51f879b0ece))) (q (q (w 0x10144858b390226 0x1e5422b845f08c2 0x22bc16a83d30842 0x87c49f8933131a) (w 0x24fc16a83d3131a 0xecc1da88af1266 0x1d9a10fc98d075e 0xa64483495b8532)) (q (w 0x17f437d8ab4920f 0x148c3cd828d0db6 0x14dc0f389070cbe 0x114409583730ece) (w 0xe3232fc3c10226 0x1b6e10f898d0112 0x241e17a808b0715 0x273c559c45f115d)))) (q (q (q (w 0x2ad649988af07c2 0x241c55a86db1281 0x1b6e10f898d1266 0x241e17a808b071d) (w 0x87c4838c311281 0x22bc36d833f1266 0x242c22d4ab5931a 0x1b3c1328a10986b)) (q (w 0x28463948bd90bc6 0x2ce4202876702de 0x24ec509899908b6 0x12ec19882d513e6) (w 0x1e6c1798935131e 0xe3c1738ab5186a 0x87c483894107c2 0x24cc4c686db067e))) (q (q (w 0x107a0b7c93f115e 0x25041f0816f070e 0xcfc10f8933120e 0x5be4c688af0db6) (w 0x2ad64998bfb1319 0x30de36c86f913b9 0xf8461cc9071281 0xcfc10f8933156a)) (q (w 0x2ad636d898d115e 0x250261dc41f1265 0x30ec17a8c3d939e 0x242c1e98c3f88b6) (w 0x24cc49f8ab505aa 0x22bc36d833f0662 0x256c4b04ab5931a 0x24ec22d84611672))))))) (q (q (q (q (q (q (w 0xb541f08c3113e6 0xb9c49a84bb1282 0x24cc49f82f305ea 0x22bc19f83310636) (w 0x2ad43cd8539131a 0x263c4d1816f0f2a 0x27cc53d416f8db6 0x10f44ab879707be)) (q (w 0x30e249ac79b0f32 0xcfc10f893316aa 0x5bc36d898d115e 0x1084061845e82df) (w 0x30ec17a88af1282 0x25ba10fc933131a 0x24344be859f168a 0xa6436786c90ce2))) (q (q (w 0x2d642ef46c98f36 0xe4c4b989988db7 0x1c642b180f311a6 0x25bc279897d0f2a) (w 0x136c27886db0f32 0x118416b879b0d92 0xb9c59c876702e6 0x24fc4578933131a)) (q (w 0x24ec3cb816f0e5e 0xd9c21082d513e2 0x12ec49f8ab31396 0x263461d82e709a2) (w 0x87c494821f1266 0x24d210fc8af131a 0x2844268879513c2 0x27c420287671276)))) (q (q (q (w 0x268c3cd84531672 0xe1418d84d10976 0x284c4cc8179070e 0x24fc173833105aa) (w 0x22bc10f833f1282 0x26344998c3b05ea 0x116a1c2c16f0e5e 0xcfc4a08385139e)) (q (w 0x30ec17a88af043e 0x276210fc98d1266 0x258c2b4438596f6 0x1e644b784f30b0e) (w 0x114e1d88388870f 0x1b3c364c9091161 0x1c42b184f109b6 0xcd44e5838d08ba))) (q (q (w 0xb9c4a088bd05aa 0x134449f82d705ea 0x24ec1e983e11346 0x24cc457821f07be) (w 0x224c4a04563931a 0x22bc4998389067e 0x24fc2b1897b131a 0x87c1e983e1131a)) (q (w 0x161a2b1c933115e 0x19c437b82b71676 0x5f44e486f50dd6 0x1b3e1d482d50626) (w 0xe1237bc0291865 0x1cbc49f86cf0592 0xf4c1e0879b02de 0x24cc45783df0f2e))))) (q (q (q (q (w 0xcc41c446cf8f2a 0x286249ac8af131a 0x15a437586d71722 0x5bc39783a9131a) (w 0xcfc4a049578a72 0x255c4cf80230712 0x1b3c49a82d50846 0xf84268898d127e)) (q (w 0x1cbc1d4838707a6 0x268c3cd853902de 0x1e5c49d85630f2a 0xf0449988af07be) (w 0xb9c1c24023843e 0xea429c83870046 0x1e5c49d85630f2a 0x87c1e083df07a6))) (q (q (w 0x2634499893f1346 0x13440b7872f115e 0xda45d640238f36 0xbd4173894105aa) (w 0x26342968933127e 0x273416a421f931e 0x87c4fa836912aa 0x12f4296853503fa)) (q (w 0x24fc1f083df07a6 0x263c457898d1266 0x14dc14c8980870f 0x18429a8533097a) (w 0x30c16a8941173e 0x1184523842106ce 0x1d9c4c7845f0226 0x24cc20f82e71672)))) (q (q (q (w 0x24fc457898d111e 0x158c4e58c3c8ac7 0x263c1c38a4708be 0x2634499879b0046) (w 0x266a011c4d1115e 0x25021c3c41f05ce 0x2f941c8802900ba 0xf4c25e8535043e)) (q (w 0x263c1c383e107be 0x22bc4c68933127e 0x8dc0e488ee843f 0x12bc4c4853b0a7a) (w 0x148c2c3858d012e 0x1be431088d30dd6 0x192c327886d0db2 0x1e540b988b103ce))) (q (q (w 0x11fc18083b10ece 0x23cc22e82d508c2 0x1c437b894100b6 0x24fc1c483910726) (w 0x1e343c28781131a 0xf044d1816f0e5e 0x24ec3cb83d307c2 0x87c49988af07be)) (q (w 0x1a1204bc4d10046 0x14dc2b641c98c72 0xda44c88794870f 0xf0432f8393117a) (w 0x11740f380550226 0xf7c49d87971346 0xbd44a084d1043e 0xb54011890b07c2)))))) (q (q (q (q (q (w 0xf4c4c6809705ce 0x25e49f88af1266 0xea42b6853717d1 0x1e541d88892895f) (w 0x30dc33486ed095e 0xb9c452899902f2 0x115422782d51282 0x24ec04b8331067e)) (q (w 0xf841ef83d30f2e 0x1cbc4c68933127e 0x87c4d188af02de 0x30fa04bc4d10046) (w 0x22bc4c689331252 0x2fec485416f812e 0x2634499893f02de 0x8e04b8023115e))) (q (q (w 0x26340118a830f21 0x1bac1c340979266 0x84425b886d0a66 0x6c40b7c795171e) (w 0x17450589cd0626 0x1c4479894105aa 0xe444db86f70726 0x1e44179893f11e2)) (q (w 0xf7c1f0898d0046 0x22bc499809707a6 0xb540178b14843f 0x263c198833f096e) (w 0xf7c1e98423043e 0xbcc457893f012e 0x24cc4c680230f22 0x107c0178422812f)))) (q (q (q (w 0xbcc25b84ef043f 0x263c49980230f22 0x21144c688af067e 0x8c3c882f3115e) (w 0x25021c3c933131a 0xe4420f86f707c2 0x8c3c8898d05e6 0x115649988af070e)) (q (w 0xf4c1b68b390911 0x12dc20f853308ba 0x25c49f8a0b09de 0x22bc4db89c711e2) (w 0xe1c1c8845500ba 0x8c3c8893305e6 0xc4c0b74097931a 0x11741b382d5139a))) (q (q (w 0xe4403888f10726 0x26dc49f89c705e6 0xe4422a805d115e 0x1e4449982f3070e) (w 0x25c0d8898d0046 0x24cc0118791175e 0x8e24888af131a 0x84204bc909041d)) (q (w 0xd7c1de416f8ca2 0x115646182b4870f 0x2e1a257c0c50329 0x158e22f845d07fe) (w 0x25b2325c3df0b39 0x185c5b3465183e2 0x197e17984228c2f 0x1b3e14981710569))))) (q (q (q (q (w 0x1082376c0d30215 0xc4c2f346f78196 0x230e33882b0915f 0x14b2477c36d0ac9) (w 0x13ba499c535172e 0xc44084493585e6 0x24fe18a81089277 0xe441c6830d0ac5)) (q (w 0x6d40d9896c9283 0x17ec1b6848692ab 0x9142f049578bfa 0x25d42b74961845e) (w 0x162e37c858a92c7 0x13242658b8f1021 0xafc260896c92e7 0x25f6187842292eb))) (q (q (w 0x2606015802d09dd 0xb524c6c5a10bb1 0x22ec5e5498f92fa 0x26c429249918592) (w 0x267e1ff83ea9333 0x268e32d86670569 0x30d24d6c2eb1359 0x13aa4d8c2d507b2)) (q (w 0x6c410649b78a0e 0x79c25985229393 0x276618782fe939f 0x27ce3058643036d) (w 0x14d2508c5110ae9 0x1cba50cc52f06c6 0x1cca523c077010a 0x2ace523878700ea)))) (q (q (q (w 0x21ea55ac2dd0701 0x30842564b3b810a 0x4543b64b45873a 0x4543bc4b558f0e) (w 0x15442974b598f2a 0x20a416e838296f7 0x26cc3024b878fca 0x1b025c8c2951367)) (q (w 0x2ebe40e800d0012 0x2f2e22883ff07d9 0x1e3c004800d0d61 0x22e25f2c78f001e) (w 0xd245cc5991512 0x2c5417d4be985ee 0x30c625c84ee9843 0xfa2619c4b909d5))) (q (q (w 0x26e42e34c3787fe 0x2e0e5c185f89373 0x171261cc4bf08a2 0xea43f245c59372) (w 0x11a43bf49b9873e 0x10f43a34c3b88ce 0x10f43aa47478efa 0x25f428c4c3d9016)) (q (w 0x31062a68576987f 0xb52621c32306f9 0x11cc4064c4587ae 0x1f9a61dcc3b0ee2) (w 0x16c42fd49bd937a 0x15861b68560988f 0x1e4a624c59f153d 0x15842fe4c4b8a72))))))))) (q (q (q (q (q (q (q (q (w 0x14cc3c945618bf6 0x83c1bf81df0646 0x7f45f24c4d80ee 0xd9c4858486989f) (w 0x1172628c40515be 0x22c3584c538256 0xe742554c558112 0x3166279856a98af)) (q (w 0x316e10a821717c9 0x183a62ec03f0211 0x2f8c4bd4c5f8c76 0x153456a899697c7) (w 0x17ec62885fe95ab 0x3186283857698a3 0x24243458b131899 0x5f425586c30d72))) (q (q (w 0x1e1c01183931566 0x11841dc872f0762 0x21fa589c55b0bfe 0x1d9c0b98c4d8046) (w 0x2c4c3c5847f0e5e 0xe4c2ad85ff08c2 0x7fc57a41738772 0x1e4a0b9c55b02e6)) (q (w 0xd9c32481e716be 0x5c414683bd070e 0x1cbc55982a50ece 0x1e3c2ad817318a2) (w 0x1254191868e870f 0x1e242168708877b 0x1e644a4859f17c6 0xe4c23b8ac70bf2)))) (q (q (q (w 0x8c3c7897b075a 0x12aa347c57709e2 0x1e2c589c469180e 0x5c41c380230d1e) (w 0x7fc1c981a30e5e 0x5cc62882a50ece 0x2c4a0b8c78f0ab6 0x18c096438782ea)) (q (w 0x284c22b8c350d1f 0x10b421e87890e92 0x1e3c2bb84f10e12 0x17e4200859f0f32) (w 0xe1c3c58ac708ee 0xedc01182d502ea 0xa940ff876702e2 0x1e3c1c9817318a2))) (q (q (w 0x144c5e441718ab6 0xe1e2898a4c82e7 0x2dc2526c54d0bf5 0xe1c5f28b138b7e) (w 0x2f26191844a96e3 0xbf25f1c3b905a9 0x301e1f68ae7000e 0x17f2378c5390de1)) (q (w 0x296c2cc4c638546 0x94a633c52918cb 0x66411342538972 0x18443228655036e) (w 0xa1414480170172 0x21b432d820d041e 0x6660f382b10cce 0x196c107804b0511))))) (q (q (q (q (w 0xac40cc866710da 0x79c291419983ce 0x166425c89e098d3 0x1744fc872e98d7) (w 0x7b446984a902fa 0x17c429987190046 0x1c6614a846106c2 0x257c4fcc17d0e5d)) (q (w 0xdcc1c98a9702ba 0x76c0eb81ed00ae 0x2be429985170346 0x17c24afc4f10f2a) (w 0x1e2c233839d12c6 0x257c19983370f0e 0x257e14a84f10f2a 0x15bc38c84a516cd))) (q (q (w 0x253c0d181db03ae 0x1c6c38b85170ce2 0x11841b085f115f2 0x1e6c16a829512be) (w 0x31ac2cf85b10b66 0x1c5e3ca878f09e2 0x2f9238cc4670f15 0x12e42cb85b50376)) (q (w 0x31ae0e68be492c7 0x31aa636c4b90b6a 0x12e463685990452 0x1ac41998bb298db) (w 0x31b40fe81eb15f2 0x2ece17482f70f1e 0xd0416a83dd0d61 0x1e3c5d985351432)))) (q (q (q (w 0x2ece17482f70972 0x258c5f2850f09d5 0xccc57c855712c7 0x165c2d985b505aa) (w 0xba425c878f1766 0x10a42188ba09767 0x1aa420a84470892 0x11b42f687110d3a)) (q (w 0x1e2c453814b0ece 0x1e343c283e50196 0x1ac25d0c3c10f12 0x9345d04c6d975a) (w 0x3043d8859f0b96 0x1e6c53d8c6d07ca 0xdb41b883690aa6 0xd341998af90a6e))) (q (q (w 0x12e428e878f059e 0x52a5d0c79906ea 0xa14636c767051a 0x1c8451e88e50232) (w 0x14d40ef806100ae 0x1e2c45386b10682 0x27c41ec840307ba 0x31be25c8a890442)) (q (w 0x2ac40fe8a2d17c9 0x31c625c8af90a6a 0x824103814b0ecd 0x1e6c29b856511d2) (w 0x31ce11686b091d3 0x16ec2db8c710682 0xb545448c6f0b2e 0xbdc1748bb31742)))))) (q (q (q (q (q (w 0xb5c25c878f05e6 0x2ece21082fa9743 0x2f92637c06503d9 0x142c2ff857903fe) (w 0x31de0d181ec98eb 0x1ec42dc8c750a36 0xb3c1af871514f6 0x14ac3c78b19068e)) (q (w 0x1ac417882f914c6 0x12e45d08065045a 0xa140a5895a8e2b 0x1c8451e88e50226) (w 0x31dc5f281fb03f2 0x16ec20485b70f36 0xb544f883d90b2e 0xbc40988715066e))) (q (q (w 0x1e3c11686b105f2 0x1940ef8ba10972 0x1c1f447158442 0xf8c358495b85f6) (w 0xcdc4ad4c7585f2 0xf943584c7785aa 0x31dc16482f114fe 0x1c542ce8a8918ea)) (q (w 0x12e43c7852b00ca 0xd0c358452b9742 0x84238acb2707ca 0x29c523838311b6) (w 0x236e18d898700b2 0x236c1a38bb70d61 0x15542fa8be50396 0x165c2ce8a7b048a)))) (q (q (q (w 0x2c5409881b10e2a 0xc3417682f10622 0x1e1c16b878f0596 0x14ac50c852f1742) (w 0x3145d948db8972 0x2dec28d40c5800e 0xbe40de8a630346 0x16ec2db80c50d62)) (q (w 0x2e841a183d90b2e 0x236c16a8a890a5e 0x12e43c7852b1432 0x17bc2368c6c818b) (w 0x102430e87110bda 0x2bf42cb879b0b3e 0x16403182fb07aa 0x1e2c1a38495000a))) (q (q (w 0x236c16a89f1018a 0x14ac2978a190a6e 0x2e843c384b90f1e 0x165c2dd8c70818b) (w 0x12e416783d515fa 0x14ae0ba88ea88db 0x1d9c61d8299073a 0x1664126824f0296)) (q (w 0xdb43c584950452 0x267246dc7950f36 0x75c0ed80a7148e 0x2f940dd84eb09e2) (w 0xda42a9879511b6 0xbec23682d50a9e 0x144c3806100ae 0x14dc5d087870f1e))))) (q (q (q (q (w 0x14d40ef8af903fa 0x29ea46dc4b9018a 0x1e3c63a846d16c2 0x11b60628af90972) (w 0xb544ad855314f5 0x8a40de48eb8972 0xb3c29a8af903fa 0x2f4a4adc4b91512)) (q (w 0x1c1c2b4839b072e 0x1054351869d129e 0x100c08687490866 0x146c2cb81d90782) (w 0x17a42a685b70f2a 0xc447583ef12b6 0x298c17d84f1004e 0x125446d846d0f12))) (q (q (w 0x1e343c2878f0f16 0x1e1c16b84b90afe 0x2be429b87991742 0x16dc0de4031818a) (w 0xb3c1ec85970b76 0x10a42188676837b 0x1a7419784150d0a 0xe842b486eb0d16)) (q (w 0x75c1e080a70e5e 0x154c3ca851b14f6 0xd34583837106d2 0x260401381bd05aa) (w 0x4c453182fb09e2 0x1e343c2878f0f12 0x2e843c382d70a3a 0x2be40fe85370f32)))) (q (q (q (w 0x110425c80c50a6a 0x18423640278062 0x14d40188027138e 0x832013c4b9018a) (w 0x14d40ef80318c9a 0xbb45d08131018a 0x12e40138b150362 0x14d40fe8c6a804f)) (q (w 0xb24178871515f2 0x16d42d98ba10972 0x143c62740c5804e 0x31dc5318a1915f2) (w 0x1e3c63a80c505aa 0x16d42d98ba10972 0x7f44b140c5804e 0x4c601384b915f2))) (q (q (w 0x6f6275803318e5 0xd841b18a8512be 0xb5450c813106be 0x16d42d9859f0f1e) (w 0x4c625c859d004e 0x4c428684b90379 0x9c25c80c50b3a 0x12e463240c58f36)) (q (w 0x245a062c027018a 0x7345f285551182 0x12e42d885990452 0x14bc63385348263) (w 0x9c09880c503d6 0x9542f341bd8972 0x16cc16a850d162a 0x2f940f58a19037a))))))) (q (q (q (q (q (q (w 0x3143c78229039a 0x6f625c80270262 0x286416a82ed0e29 0x145d0878f0a6a) (w 0x16740138131018a 0xbc625c81bd1512 0x16d417881eb18d5 0x4c406281bd0b32)) (q (w 0xb52013c4b9004e 0x2ac2062c54f0a12 0x16e4062851b0592 0x8a42cc8a890b6a) (w 0x1940f58af917ca 0x12e427781d10f1e 0x2e5c098c02710d6 0x4c40d481ec837b))) (q (q (w 0x1434283871685e3 0x6f420085930b96 0xdc6013886b05e2 0x3341cbc1bf0d61) (w 0xe841b885988743 0x12e427785e90262 0x8b41cb4371804e 0x11842ff43a189de)) (q (w 0x21d435684470853 0x7e40de8af90636 0x1e6c1f188a70782 0x16741f2878b06e2) (w 0xbc45f281310742 0x21ac25c84ef03a2 0x13bc0988397004e 0x297a098c0270972)))) (q (q (q (w 0x15545f281bd8b72 0x9c43584ef03a2 0xbc625c81310a5e 0xd040538ab30e15) (w 0x21ac27883a1130e 0x14d401384ef0362 0x12e4098852f0a6e 0xc4c18b85cb0b32)) (q (w 0x13bc0e8851b0596 0x6a43ca802710d6 0x28642b282090406 0x12e4098852f05e2) (w 0xe8403188e88413 0xf6420180230f16 0x16cc4f88a890b2e 0x1e3c104850d05aa))) (q (q (w 0x2864297802710d6 0x12e409885350636 0x8a4544420985e2 0x8245bd80c517ca) (w 0x21ac27781d10f1e 0x12e4098852f004e 0x3160318132804f 0xe32098c2610845)) (q (w 0x179c3cc4209867a 0xaac0d482ac85e3 0x2b7c15286028557 0x12cc4458724855b) (w 0xe5e189851a86e3 0xe86216842f0ec5 0x8ba236c43d0ea5 0x15a61228593019a))))) (q (q (q (q (w 0x1fea2c9c3c10b39 0x29a236c3a108da 0xc3c52445bb862e 0x7241964677883e) (w 0x1a7607987888d17 0x1a8e54483d51455 0x213a385c0270f2d 0x179a38ac2c90696)) (q (w 0x132c2ef4717861e 0x5ac4fc488b899e 0xd7c1b48532914f 0x23a606a811091b7) (w 0x344110859f04a1 0x243409a82870be2 0x34614c862711ca 0x94633d80790c25))) (q (q (w 0x14aa2e1c5c305a9 0x9f4474452b8526 0x146418b81108c4f 0x15ce101857291d7) (w 0x29da4adc0cb1795 0x16dc53e495f8996 0x260624b8a7892c7 0x28423cec00f0f39)) (q (w 0x124c5fb49f98762 0x22a624b88a8948f 0x2d7252fc4951651 0x126c5a54a77859a) (w 0x29f6248887494f3 0x29ea4bac18f12e9 0xb4c5cc49439286 0x2c9e15d8b9c94f7)))) (q (q (q (w 0xab2393c4950e4d 0xb2454342ad8356 0x2af62628abc950f 0x1a7a46bc48b11ad) (w 0x130c607469f8926 0x2d2e2628bfc9653 0x13ea4aac18912a9 0x126c49344fb8986)) (q (w 0x126e24d8a92924f 0x242549c48b1729 0x102a047c08f000a 0x124c5fc40918902) (w 0x2d762478c568817 0x2d1256ec48b15b9 0x12545034b45891e 0x124e2498b8c940f))) (q (q (w 0xb741cf80770701 0x172c2cc4077891a 0xa456c448d9512 0x14003812c8b97) (w 0x2d86135860e95b3 0x116a37bc0c30ded 0x7d44434b7b88c2 0x2e5625984dc971b)) (q (w 0x1d125cbc33d1281 0x29fa5ccc7eb073e 0x13342bb4b9d899a 0xb7441745778996) (w 0xbf42114ba18fd6 0xb5c18d869e9767 0x2c5428d469f871a 0x160426d4bb789d6)))))) (q (q (q (q (q (w 0x20bc27988429797 0x26c4485890297ef 0x26c6637852c9207 0x7dc0f64bf98a5e) (w 0x2ff648b8af900ca 0x27fa281c6d50a05 0x28642b246d585b6 0x13cc41f4c0f8a5e)) (q (w 0xa9c2fe4c4f9056 0x3400786fe98af 0x13ba632c8210012 0xd043044c219842) (w 0xc8c2934c67800a 0x31b6200842098d7 0x1d22022c3170089 0xf242c3469d8d3a))) (q (q (w 0x156c2e28b8898df 0x113e227841e8b8b 0x24006800f032d 0x3c0c84c718992) (w 0x172620085c898e7 0x31d641e85a11071 0x28fa1c2c4050709 0x188c0734c7787be)) (q (w 0x256c2fe4c798c16 0x3cc3a44c7b897e 0x2dee1e08b7a98fb 0x17c263fc7130cc5) (w 0x1c44624c4491892 0x320643a861d0d5a 0x232e25488cb0cc5 0x1e4a641c2dd0f0d)))) (q (q (q (w 0x175a013c797004e 0x10c655e8b290862 0x2af613a827918e1 0x3c00680090e09) (w 0x240c94b29902a 0x243d04c85801e 0x321e3ef800f001a 0x22a4644c1150ee1)) (q (w 0x4543bb4c8b82ae 0x2394142828703ce 0x1782646cc8b0c5a 0xedc16a45e18b62) (w 0x32260918c88991f 0x1d9a648c0db0841 0x22a208cc1190246 0x1ada649c20f1142))) (q (q (w 0x2044006800f0012 0x2ebe0078bae992b 0x15ea649c0751925 0x12745454c97876a) (w 0xb7404283829517 0x83402686509933 0x211c2b54c9b8422 0x12be2578420993b)) (q (w 0x131c0e1823b0335 0x50c03784848477 0x1d44984c9f828e 0x16ac32b87029943) (w 0x22da2d5c237044e 0x14e463446579476 0x2940ea821a9477 0x238c225421b8152))))) (q (q (q (q (w 0x328e230814891c7 0x8c3fd846d1805 0x2d9c3fe4c038ea6 0x1b0c3b7867115be) (w 0x1fc423084ab0a56 0x48c03a81568a57 0x324e0f38c92994b 0x17c2572c26f15c9)) (q (w 0xa6c14f4ca78942 0x11c4237867a8537 0x83c00b81b6853f 0x7cc4234ca9841a) (w 0xa441478c189957 0x50a60cc2b5056e 0x1c41044cad80d2 0x32c658a82d4995f))) (q (q (w 0x32ce307863d1951 0x280c65483fb10e1 0x183c48484350c7a 0x306414886050cf6) (w 0x9b413482b503ce 0x32ac654463d856e 0x19ec33c86470dca 0x13fc27e843506b6)) (q (w 0x15bc2b684ad0956 0x19b4337894f11a6 0x32ae038838e8c8f 0x152265ac08b12b1) (w 0x1b74291454986b6 0x32e619e8c1e996f 0x290a65dc33f005d 0xcfc1c64cbd867a)))) (q (q (q (w 0x47c3034cbf8112 0x151e31c85469983 0x1ef2661c27d0bc5 0x14ca662c49102d6) (w 0x33262a78cc78666 0x332e2ce8a8907d1 0x3126486891b1891 0x2c400a83070ce5)) (q (w 0x17c41ac804907fa 0x55c0aa84a90956 0x234c3888137026a 0x198432d86290c32) (w 0xa6408a8473050e 0x142c62040498922 0x17fc57a8ade8163 0x14dc21441358ab6))) (q (q (w 0x253c469856d0956 0x331209bc66d0cde 0xc542bd429984ca 0x10d433d4315862e) (w 0xff657a890a86b3 0x2ffa314c5b113ed 0x8c38e466188d2 0x16be1fa85ae999b)) (q (w 0x17f2667c59f132d 0xa5414c4cd18b62 0x3356042864899a7 0x330266bc50d0bcd) (w 0x33663078cc18236 0x26ca66dc439094d 0x230c30249b383ce 0x5ac3c448c38046)))))))) (q (q (q (q (q (q (q (w 0x337e2de897a99bb 0x16be2c485af0b19 0x16c46688bcf15bd 0x2b125e7c7f30fe2) (w 0x338616582cf13e2 0x338e03f80790c21 0x17f2672c1e10419 0x15342bc4ce78b6e)) (q (w 0x12e42db8cb099d3 0x33ae671819a9963 0x3122676c8a1041d 0x2502624c4670246) (w 0x33be29a898700c2 0x1ff4678c02315a1 0x33c2679c78902d6 0x23f46244cf582d6))) (q (q (w 0xc8c4c048fd8246 0x9d413c86589893 0xb1c353843e84eb 0x1a9e4aa820c887f) (w 0x14ca5e2c5b31789 0x166a67bc1f70406 0x296e2d983d914b6 0x15745a74cf985aa)) (q (w 0x2f8a2aec5790af6 0x15762ae8b4f876e 0x2a2142c1e70509 0x91c2fd4be380da) (w 0x28743a94cfb8496 0x8c30e86670ff6 0x180e146860299fb 0x2272467c0eb119d)))) (q (q (q (w 0xadc62c83a304da 0x1bac45a8291051e 0x33fe30e871d0cce 0x1712680c2651531) (w 0x1fca681c65903fe 0x33fe3d187ef19fe 0x340252ec1d914b9 0xfc0864d018046)) (q (w 0x16e455685fa9a0b 0x12f44d8898a9a0f 0x153401181a91a0e 0x8c55649b199e6) (w 0x17fc230887e9a0f 0x75c46283931a0e 0x33cc2a680230cb2 0x8440d882629a13))) (q (q (w 0x181443d890901b6 0x1cd42c8878900ea 0x7fc10a898b1712 0x33cc0118d0903ee) (w 0x2bd46838c509a13 0x1fc46848d0b99d2 0x26c4679854d1a02 0x7b40fc85c49a13)) (q (w 0x12f44c5852d00ca 0x33cc2a689b11a12 0x342625c81bc9363 0x1aa41448a6d0895) (w 0xa4c15a86670cb6 0x2b7c3f689e50ede 0x279623087f11216 0x2794536c3b91369))))) (q (q (q (q (w 0x33a2686c54d0432 0x2b542308d0d1746 0x33cc01181a50352 0x19640fc8c509747) (w 0x245c67480b115ea 0x2c62a687f117fa 0x232420480db0219 0x265c56b828d00ea)) (q (w 0x14ac6018c510f12 0x231439a83931416 0x142c0e5821703aa 0x153468080230fe2) (w 0x342c0588d030162 0x1fc42a689b11746 0x8c67f40b199e6 0x33cc28e87fb0bd2))) (q (q (w 0x2be20e5c0b10fee 0x14dc3ec891717ce 0x253c323856b073a 0x1f24333866d10da) (w 0x14ae268851d0fde 0x17fc2fe85531961 0xa34149876f15be 0x2c54278852b056a)) (q (w 0x1fc432c81bb09d6 0x14ae68484b90bd2 0x30641d183a506b1 0x234c33388b50952) (w 0x17fc327886d08c2 0x6c40ef81f9041a 0x68c2aa8bb7122e 0x1fbc3e484b90a56)))) (q (q (q (w 0xd663fb87fb0f46 0x10d45b783f30951 0x1b1c33d81af0b46 0x22d460c83a3074a) (w 0x1fe430e86670d72 0x1fdc0e584d106b2 0x1fbc3e4851d0162 0x1fec67980230f46)) (q (w 0x1041c983188163 0x196443f8af30a2a 0x17fc2dc846115be 0x1e22020c7f10bf6) (w 0x15c405541cb80ea 0x85c0bf803d03ba 0x6c402081cb0e6a 0x8343b7828d00e2))) (q (q (w 0x79c605871d1162 0x10613b86051212 0x17642ee83f90b59 0x106020865883bb) (w 0x85445881cb0e69 0x1fc40d1855b1292 0x1020e5c6051212 0x2b8c2a54041837a)) (q (w 0xa44147826d0633 0x1874333871d056e 0x12cc634852706a6 0x33f40e580410ff2) (w 0x17a43d187ef0ace 0x1b643f981e70ff6 0x18f2020c0230e42 0x1fdc45a83a3074a)))))) (q (q (q (q (q (w 0x187433387070082 0x1e8c3f787c90976 0x1063fa87fb0046 0x32ca0e5c3530a95) (w 0xa4414782b704da 0x181438e86671212 0x8c3d187ef0c3a 0xd6626881e70ff6)) (q (w 0xfe628483b90af5 0x2c402083590fe9 0x7fc674404199e6 0x18fc25582750726) (w 0x118415a866f11a6 0x15346238a6b051a 0x1dbc0fb81348163 0x194146829303da))) (q (q (w 0x12f44c5852d0e3a 0x2c62a687f10162 0x16c431f8b8904e9 0xd4c0d98318826b) (w 0x23dc6348527041a 0x12cc39087250db2 0xa4414781350ff2 0x1e8c3f7871d051a)) (q (w 0x1fd40f385670bd2 0x179a058c7f30162 0xd660ff813584ea 0x22bc2558265178d) (w 0xd642ff8c5108c2 0x15344628c410726 0xd6605885070fe2 0x2bcc5318cdf0559)))) (q (q (q (w 0x13a432c855b150a 0x1dbc5e784b7039a 0xd6438e828d0526 0x2c4268850716da) (w 0x15aa058c0230fe2 0x2fe41acc53713be 0x18fc25e861d0dd6 0x179a295c02304ea)) (q (w 0x1cd413280710b76 0xe4c1d482b7041e 0x77c0fb81fb11ee 0x14bc392887f0cce) (w 0x12f423089e50c3a 0x14ac2aa8c470bfe 0x7ee05887f70046 0x17ec2df8b770cb1))) (q (q (w 0x19b44a783590a57 0x2b7c4e0427584ea 0x4d4286835985aa 0xa4c3b7852b0aa6) (w 0x4d63f88275056a 0x1f64174825909d9 0xad409b839d0bce 0x2c9c22542598a1a)) (q (w 0x6c410681e50506 0x1f6421b82e909da 0x234c1ce83a30952 0x19bc09b886d0d52) (w 0x9ec15b87530cce 0x143418087ef04ca 0x1dbc23f87ed0bce 0x279428682590526))))) (q (q (q (q (w 0x4d42aa85ff08c2 0x8c28e8d0703f6 0x33cc02080b10fee 0x89438185ae826b) (w 0x13c4aa8615026f 0x149c458820d0386 0x1b6437c88f7056e 0x187439087250cce)) (q (w 0x1fbc3e487f90966 0x1ec20fdc1e70f46 0x16c46708cd108fe 0xa4c147876f03f6) (w 0x1fcc25d871d0522 0x1fd42e685e90fe2 0x9662df856083f7 0x2f3c25b81cd0cb2))) (q (q (w 0x134438e82930ede 0x8c0588aad03f6 0xadc13285e684eb 0x6c4106886d0cce) (w 0x1434570452b89d6 0xd62295c7f10a56 0x193410681b1162a 0x2f3c25b852b0abe)) (q (w 0x9d438e82930ede 0x79c55681fb09a2 0x10405881350fea 0x10667980230fe2) (w 0x149a058c27b19ad 0x4d625987210db2 0x22a2020ccdd0081 0xc8c4d341fb810a)))) (q (q (q (w 0xd6613988e884eb 0x14ae42184671015 0x325a2b0c2d709d9 0x186453e45718a16) (w 0x16ee04b86048b5b 0x17c20a5c0570295 0x155c299463d88ce 0x81c0ff8c608aaf)) (q (w 0x1ccc1ce873e8c8f 0x119c552464d9372 0x144c10b857a8c9f 0x6c42b0466d876a) (w 0x1cd604281588ac3 0x330a3a9c00d1909 0x16c43d8476f8b7e 0x1ec62a98cc68f47))) (q (q (w 0x1f66356840f0891 0x9423f6c3511445 0xf3c1f8834f00fe 0x18d4224844b1856) (w 0x1814501891b060e 0x45c234872110fe 0x85410b879c822f 0x21d43ec8a2884a3)) (q (w 0x110c20b43cf9406 0x21d45018a290d4a 0x1f6640e8bae8887 0x1cda3f8c39d1101) (w 0x2fa3fac74508ce 0x1c643cd40bf8812 0x1de4150883c8e33 0x23265e38b5c8543))))))) (q (q (q (q (q (q (w 0x1f3a4d3c6070dc1 0x26c615e87cb140e 0xf3a4dcc26d0535 0x88432e49c18246) (w 0x55c14185ba93cb 0x130c2eb45bb8b5a 0xa440cd4aa5898e 0x2b5e33c826904da)) (q (w 0x83a2d6c5ad03f5 0x19bc15a4ae38506 0x2ebe24f84489747 0x19ca5e3c5070bcd) (w 0xd5c55d4bcf823a 0x220255dc5ed0be2 0x2f8a5f3c42b074a 0xd3c2254be3842a))) (q (q (w 0x1c8443f891b17fb 0x6fc5f44c0388ca 0x2fa601b80ef0116 0xa7a60cc06d0291) (w 0x1c0994c2b8536 0xed45f14c41800a 0x3216037814498c3 0x31260cc2a51831)) (q (w 0x512658c3731846 0x331e23c8cc381ae 0x51a66bc0d5020d 0x1e82670c0d50546) (w 0x221a679c12b0252 0x119c4e04cfd88ca 0x20d267fc80b1086 0x38c5144d0383ce)))) (q (q (q (w 0x16ee0b585ba9a17 0x3a25bcc27716f1 0x2142dd46238c46 0x15c610b85708b77) (w 0x1fc6718c131a15 0x85c28a8c969827 0x342e03480a4992f 0x522686c1e1041d)) (q (w 0x5f43964cb19962 0x12c42704d0f82ea 0x344e07586b09a23 0x345625d81bf032d) (w 0x178a66dc39919b5 0x138268bc27d0b6a 0x14e43f24d1985ba 0x35c0854d1b8fc6))) (q (q (w 0x347e0ba8c0a9a3b 0x1ba2690c47f0bfd 0x348e0068009001e 0x1ffc3d387cb110d) (w 0x349e231867a9a4b 0x1e0a694c03f1a15 0x119c4024783839e 0x8140a24d2b906e)) (q (w 0xf1433942058552 0x184c601867a9a5b 0x1e403f815102a6 0x105405b8c789a5f) (w 0x1b5420c4c798832 0x13e457d46d5882e 0x184c23187010cf6 0x38c51c8a031826))))) (q (q (q (q (w 0x1fc03c86d502a2 0x1a8430e8707085a 0x53c5fe41518e46 0x5442328a03094e) (w 0x187439086b91236 0x79c538414f885a 0x1b5613d8bc682a3 0x29c609083290899)) (q (w 0x75c5fec1f70ea5 0x1f8c52f88269827 0x1e4c652873c9a63 0x1e1c65287329a67) (w 0x34de3ce8cca9a6b 0x27e050809f06e5 0x1e6a050c1e71061 0x58450f4d399152))) (q (q (w 0x77c29b889a9a77 0x34ce69988049137 0x1d2269ec9cf0ee9 0x1d2269fc16b02f6) (w 0x35063a8875503f6 0x110e21780e10885 0x34de0078c711a6d 0x3c00680090f51)) (q (w 0x348e40c8d229a87 0x35163a8843d0fd1 0x84427f818913e5 0x7ec40349f38ade) (w 0x350e4008d429a8f 0x352660681fd15f1 0x352e3b2843d1085 0x11ce3b684730fd5)))) (q (q (q (w 0x1ff26a6cca50e89 0x21726a7c765085e 0x12a42558d45073a 0x5a40bc87489aa3) (w 0x1cbc0b2872a82f3 0x346c2f9417982f2 0xcf44994d1b8fd6 0x35563ce89149aa7)) (q (w 0x2fe25e9c3fb17a5 0x261c6334d578a9a 0x117c2ca8aae9ab3 0x34e44064d5b88ba) (w 0x3576091880c9a73 0x1cda69dcd3b0e8d 0x5640aa80750246 0x3d407b81969abf))) (q (q (w 0x358e09584589ac3 0x1df269acd350fb5 0x1efc40f88430092 0x280441c40498faa) (w 0x2145a24d65907a 0x359e0f38836968b 0x2a0c5748cbb11e1 0x25cc5c78891072e)) (q (w 0xe5e5db84d105e6 0x2424109805102ad 0x1e443a86050c32 0x2cec4de88889123) (w 0x32ee6b2883a937b 0xbcc541840115cd 0x340048c729acb 0x2bbe57789d298e7)))))) (q (q (q (q (q (w 0x2146b4c1230fb5 0x171a6b5c15902aa 0xe945e945c798da 0x280c44687070746) (w 0x2f4e279861d1102 0x27ca636c1290dfd 0x13cc4c449f38036 0x35b601981c09313)) (q (w 0x1263be81610091 0x84408f811b13e5 0x1d41d4887b02ae 0x262443a861902d2) (w 0x187430286eb1212 0x27ce67186549313 0x1dc26b7c9550061 0x277250fca1f10be))) (q (q (w 0x14e451b49dd8966 0x6ec0eb84ea9ae3 0x35d60c985349ae7 0x43245fc8bf041d) (w 0x10bc3fb4d778806 0x270c4034d798ebe 0xe4c1c7864c9af7 0x35fe2d0888c9afb)) (q (w 0x8ea022c1db0089 0x126455a423b8312 0x310e24a8c42956b 0x29c2330c48b0cc1) (w 0x126464c4a71892e 0x15de2bb89488933 0x1712281c4c30a05 0x131455c45c58352)))) (q (q (q (w 0x151e26285469293 0x32822a4c4c50a91 0x131418c4ab982ce 0x124624888dc8633) (w 0x2cea2aec1ab0ab9 0x8245ec449d893a 0x23f624588fc91bb 0x336a08bc48b022d)) (q (w 0x12545e4448f891e 0x195e14a8656892b 0x157224bc4971949 0x122c327455d842a) (w 0x45e0b081168917 0xae43e9840b0f91 0x7f60fe87528c9f 0x2cee3bd8d3d0eed))) (q (q (w 0x273a5e4c4010bf1 0x1be428f49cf8a6e 0x134c2eb451f9236 0xf1411184fa89a7) (w 0x2dbc2c4853f0a82 0x1b742d084b318d2 0x14fe39186fb0e4a 0x2fda5eccc830f21)) (q (w 0x21f4627887d1402 0xc5618a80429907 0x1ff2641cc831975 0x2f4c41747fd885a) (w 0x1a26344832a9933 0x328627b84f5110d 0x329621e83a90e55 0xe5a26ac4d50061))))) (q (q (q (q (w 0x2e3c49a865f03a2 0x32ee1ef8456872f 0x194c3218001036d 0x22c2000c18d0c6e) (w 0x1e4231bc63111ee 0x336e3ca8799111a 0x1e4a69ec1e71479 0x10b46324d819162)) (q (w 0x10b43fb46598cb2 0x18dc0fd4d839076 0x13cc4c64d85810a 0x352c42e87070ec2) (w 0x320c30e843d10ae 0x303e0c98c0e931b 0x2ad26c3c0f51221 0x73c0e04ab5873a))) (q (q (w 0x2ac09e80a6839f 0x36265688764827b 0x1d943ad8d7f0ec1 0x362e641826f0ebe) (w 0x2a9456887d71931 0x20f264cc61d0e0e 0x36362bf8c9915a2 0x174c6c48295194d)) (q (w 0x263421e8d4b0e22 0x34fc6c68d8b0c3a 0x2cbc2508ad0931b 0xa5430e86670e22) (w 0x21743ab874b0e9e 0x263421e84391a96 0x221e3eb8886931b 0x1e443cb8d7f0f35)))) (q (q (q (w 0xa7c14d871c994f 0x1f0c4434d7f9406 0x1f3414d867a910f 0x13fc2a18c7f0f5e) (w 0x130c62784f317ee 0x1284252856f0ada 0x22342d186788537 0xe8c1d282910336)) (q (w 0x1f0c3eb882f1082 0x313e56888810e3a 0x313e627816b194d 0x35fc653c16b0f29) (w 0x20a463a85d709f2 0x313c3db87d1107a 0x320c552826d04d2 0x98a627c61d0e0e))) (q (q (w 0xa544434c7584ca 0x15ac1d184c503ea 0x17541368269116a 0x1bac33382b70e3a) (w 0x175621c84350c3a 0x10d430e86eb0536 0x5ac15a429b8872 0xa6c41e8795052a)) (q (w 0xa6e30e8667189e 0x36c07984190081 0x119c586863c910f 0x313e2e98b62961b) (w 0x2d2a641c57f1931 0x223462c856f074a 0x1bac279884b109a 0x1e6c39186cb0c3a)))))))))) (q (q (q (q (q (w 0x5ac3c8896704da 0x2246334c839906 0x320e641829a9933 0x2b426c5c12b1749) (w 0x320e641883d194e 0x5ac6c6c8950f21 0x320c2ea8d8f894a 0x199c2e988b68bab)) (q (w 0x201c14a861d0916 0x10841ef85d5107a 0x320c216804101e6 0xe2a14dc98d0536) (w 0x117420e890b0766 0x1756044833f08be 0x11941d2807f179d 0x220443d8a290b46))) (q (q (w 0x1caa4c6c88d1406 0x13cc3358bf304de 0x1e441378ab8979f 0x2ae65e7875b0e76) (w 0x22d45e7c62b02b1 0x1d825f9c39d010a 0x1d3c3a58757131a 0x14dc300498d8eaa)) (q (w 0x167c230828d18b2 0x2234501871d0dd6 0x45c4154c838c3a 0x203c3c887751006) (w 0x2f3a6c8c7af0f9a 0x329439588b500ea 0x23cc16a472b887a 0x3cc4674bcf85ce)))) (q (q (q (w 0x1d5c3a78bd2919f 0x1c72652c66b04de 0x26343a44d9390b2 0x19ac652826f0afe) (w 0x1e4443c8802931b 0x30f443c8748994b 0x2636652898d087a 0x1d242ea8bf30ea1)) (q (w 0x2ae4335826f0eb2 0x17546a2466b81b6 0x1d643a4872b17e6 0x1f82395c0db087a) (w 0x20443c885d517e6 0x26343958ab90cd6 0x2c14d85e901f2 0x32922eac0db008e))) (q (q (w 0x1af2335c42d1906 0x117c22e83c108c2 0x1cae2168c828d7b 0xcfc39587f10fc1) (w 0x104216866b0d7a 0xa6c06d85d501e6 0x19ae1d28d268bab 0x37425684a90c26)) (q (w 0x306410d46bd887a 0x2eba395c17f00d2 0x21d41e088b50d5a 0x1d2421081230c3a) (w 0x320c21e846d187a 0x21bc1d186bc8eb3 0x37c15b866f11a6 0x1d6c3c8880304de))))) (q (q (w 0x1ebc3e6880f10ae 0x11c2f4898d0eb2 0x1d665ea856e81bf 0x2e324c6c0891771) (w 0x21341368269098a 0xadc62c83a31096 0x199c37588b50d96 0x13cc30e87230e3a)) (w 0x320c21a84391573 0x171b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,515043509127709532471063355532),(17,95),(19,127001244287006),(23,116009685147786),(24,6308577318),(32,1753174),(34,128103306305670),(36,9298275991627162337311),(59,1504258906229694481),(71,13825605775),(72,9335146994218279608473),(75,29058482190),(79,71334740848004539675189385),(80,131957099724843),(88,136904701452441),(95,134702188167317),(98,119860391796882),(104,8458230325794783856397523855056922),(111,344406966057353054058723538692439680991264),(139,34760307072599182939512861),(140,10469728283),(151,14631010459),(152,14430027943),(154,4243233078744483184682),(155,1010270902270517682980094640147),(158,62871116281940435107168392),(165,66497856824778177679360139),(167,164715609178009956964555779183786007453711),(168,1414189112973738015),(183,508963937866530830),(184,1139543210903052318),(185,1121528812326559913),(188,10201727009),(195,80273610948643),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,34458333921652155225669666),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194620672491619),(219,1324114368224616454),(222,139104530219189),(224,126455112851590),(228,12212194965348715659298),(229,13429788193594314154028),(230,136904701657257),(231,126455045496966),(238,931043344219167655751412285492),(246,11544125578),(253,1288079526508888095),(254,1067478468093370536),(258,623988277693590458920372224148),(260,1058466322915647630),(269,72543223797119520225738892),(270,16107577488),(271,118210788909194),(275,1378164161628233746),(279,133052988022930),(285,1819518574713471015),(296,8892357563211104788625),(297,1099011915513651385),(300,76473745650166568704188588),(312,297135834677144667480610062360),(314,1630362445917413455),(322,172630506700850),(332,12415631391),(333,9298276037814033260638),(335,15053106169082238533698),(336,1135039057962598461),(341,16912982172),(342,9335151509361906786461),(355,14499591248083033849922),(369,12027664488512367419398),(370,12027736546106405347334),(376,127555697836062),(394,8892123369431062618246),(396,307042983687456028022492430370),(398,2028466290842674116885172300431366),(405,12175256455500821782538),(406,12175328513094859710474),(407,6775141880085588885621298107613254),(420,599233709292125307270466224332),(428,815239504021627016),(440,4243233078744483151910),(450,5111783788315420822729689170419912),(451,16712081577),(459,74962330121229603585056975),(464,136349643120727),(478,481935193277063182),(479,131955691233424),(487,28413151371728745157353498),(488,12470512453668838203410),(508,1085494517279621265),(510,76473450484243694521901232),(517,12618090910408166268998),(532,139104060145757),(536,4192710258614144095408718211193115768867061794),(543,2434136767347830231678982132613144),(545,3468397761254389964825),(551,995415928602190022),(553,1085481323207401670),(554,32988167667738),(566,136353804386393),(569,1135020366264770638),(581,68727262109756),(582,9298276039463032750258),(583,1585333595462557769),(584,3394561215127013769238),(585,1022601344229814078840305811543),(586,12765628834750780792858),(587,1288079523354763281),(588,12322888959833657655327),(589,8296213655892576140887563882840074),(590,43432857034774),(599,968389380619190406),(602,194621209395299),(603,16242262243),(605,15705358563),(606,16242229475),(607,136355885244595),(617,113643491678315168402178119),(618,472934592367280170),(637,2454431560583041301546289728946210),(640,931039717331005828323848421448),(641,297137347494716228791800496162),(642,7302553858654636807934968194465862),(651,1080992019110232232),(652,1117020816129196200),(653,1117024664621220008),(655,8458074324795659913752771180585042),(661,1135043460169924701),(671,20771641890459904041835615415018471458),(675,277331515939561726010775109666),(676,307042076882487431396084695084),(677,13429788193594314162220),(683,1058458625931321514),(686,1121528812594897041),(688,127558851551271),(689,8412701700842472407194),(690,1135039063399170220),(692,16443400371),(696,1085494517682217105),(697,130307833077937),(699,9150670557827942449320),(702,8892393620597372199057),(709,1878064824006098994),(713,133605830836307),(725,4427745561524495081490),(726,50033080926239),(727,921139219441970303187357696050),(733,51682348605471),(736,136903493353653),(737,9335156008563756302517),(738,9335169527061702738093),(739,9150688575523980214422),(740,1135041812513841332),(741,118211594018951),(746,337599989490780043245917308270279907852320),(752,1139547611231748280),(769,1139544861982818365),(770,3539038),(771,14351864145614343323654),(772,8486466158039661658246),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,563012083009585184),(780,3514655),(781,3547451),(782,3383390),(784,3514641),(785,14462634676551925514246),(787,9187293788211378331784),(788,139104933011625),(789,3383583),(793,74957828291418468139728920),(794,3547423),(795,19261120526),(796,14647165183078376472610),(797,3187015),(798,1711436585662898236),(799,139104933011640),(800,3219805),(803,1121528813870096557),(804,32988167667726),(805,1094498968963571890),(806,131955220938833),(807,12618662935181008764995),(808,16616688737389691836617105506075492358),(809,34458075442046894512341010),(811,68726725247032),(812,9150548929847785488473),(813,3383611),(814,51681073446938),(815,127008023109782),(816,190221619183645),(817,14020088512500852293692),(818,80273610948675),(821,1010193227901042117132342100034),(822,1121528812259319953),(824,3547457),(825,2028448957264014187361744988487686),(826,3252597),(827,1049465171444646094),(828,14942313105852063088706),(829,15052993570294320398402),(830,3318091),(833,3187019),(835,80273610948709),(836,15052948530999511834634),(837,17614299378252118969355661541422415882),(839,111610900471954),(840,3514703),(845,12507189738243388162054),(846,83018899505176),(847,4219253764885110406635521900691482),(848,3449175),(849,133605831139541),(850,3514711),(851,6125542746176477951163530834231306),(852,3383643),(853,2842911),(854,3514715),(856,80273610948638),(857,2515266406971510306941989988876316),(859,1035908187906162790),(861,75264524642054433837645856),(862,2157844274811577915536861032232456606719153239095339204614),(863,194071386456144),(864,1089951383434608754),(868,29059014670),(869,3449191),(870,3481959),(871,21475074065),(874,136905372786841),(875,3383659),(876,3416427),(877,9298280542513307353309),(878,3481963),(884,1080944184179867760),(886,6789122481387425939603),(887,563012083009699920),(888,4612194984016132948048),(891,14429675667),(892,3416435),(893,3449203),(895,1116972981198831736),(898,1053922586415644778),(900,36574286156393677350109216),(901,129208119345182),(902,391851652568793113),(903,114363101438023),(905,3121246),(906,8634058125027780444298),(907,136902688170168),(908,138553095594014),(910,6308724768),(911,101716705247376),(912,3407966),(913,3440734),(914,3473502),(915,4243215057748501389391),(916,5111781311226121239412233716981960),(917,42041703689759328102643204904159658123),(920,5111781311226121239412233716990152),(922,10551960991959693385750),(931,1116978479696125980),(934,684627416971264024),(937,1026919682631098536),(940,4169432586702557937696),(951,139104932503705),(961,15436406921),(974,1026919683100868776),(976,927821796849270862),(977,76473745663672971553325268),(978,14315123807345938333762),(980,981864992377716826),(981,175925618802717),(982,125903880405126),(984,1139539912234213546),(986,1085489020191482032),(988,626472622171585122908373622984),(990,51681073496096),(992,172631714578458),(994,1135006073687965820),(1004,1089970077414260850),(1014,262471398731836522570574807046),(1016,508958440845598752),(1018,1135026962529230864),(1022,1135024762164027481),(1058,133605361377478),(1059,13429788191944845393964),(1060,1504264403250921542),(1061,196819561537603),(1062,196819561537571),(1063,113813011112078),(1064,1612398074985767010),(1065,14430126151),(1066,2629919),(1067,1117019161626460249),(1068,126454307012669),(1069,19260735520),(1070,1117024659184681049),(1071,1288079523354763286),(1072,1288165847500521494),(1073,1058459725644046478),(1074,29058596896),(1075,19260702752),(1076,3449209),(1077,1094503917638443206),(1078,3383599),(1079,193519952723999),(1080,13872496542763753201752),(1081,3246987262537337356310),(1082,3506270),(1083,2842718),(1084,423388394899628054),(1085,423355959239426062),(1086,544992735825428536),(1087,51683221176352),(1088,51682952740896),(1089,1080990364070625361),(1090,131951059673118),(1091,12618262080179757842502),(1092,544999332895195192),(1093,2040037),(1094,4464634545523806421080),(1095,1058466873409683663),(1096,423359257841491979),(1097,118211460325511),(1098,544997684231782480),(1099,1026937277300465809),(1100,8412670174545636294795),(1101,1067447127514939406),(1102,2515288693821595256373964144181282),(1103,1080983767806247005),(1104,2482463),(1105,131951865233469),(1106,118210788794503),(1107,1179681),(1108,1288079523354763278),(1109,157236269932558),(1110,1657391190909968464),(1111,136903225057464),(1112,20267753486),(1113,13577348635933522133049),(1114,15200662114420298219552),(1115,21475860536),(1116,9298276039463032791218),(1117,118211527385238),(1118,72846267160992591470190726),(1119,3468177054636011896846),(1120,139104596893867),(1121,491576),(1122,1139543212648366288),(1123,1139547611231568050),(1124,508957340729802784),(1125,309521584070562937158926565408),(1126,136905574195401),(1127,689133765377704022),(1128,6235720156976914792584),(1129,3514721),(1130,2892097),(1131,68725584298016),(1132,3481935),(1133,129206643695786),(1134,7261726632732959085979889155498082),(1135,3121473),(1136,2892123),(1137,28413151371721600210911258),(1138,3416379),(1139,157783945461786),(1140,6789217058629136621704),(1141,614088687900872197106937569428),(1142,1134987379708313724),(1143,1135039063399309484),(1144,1040449725382910154),(1145,1139531116141191322),(1146,23689920544),(1147,3481903),(1148,16980418716),(1149,7822338331537795268742),(1150,126042102344546816096698399),(1151,16980418780),(1152,2810143),(1153,76473524235186243129000075),(1154,3088727),(1155,968388282986668167),(1156,3547439),(1157,1139536064883155144),(1158,3416445),(1159,16980418748),(1160,120410952876179),(1161,1139543212446843085),(1162,1139547611231699122),(1163,1094504467595583658),(1164,2892111),(1165,3416411),(1166,968388282987126926),(1167,139104933011688),(1168,2744607),(1169,1139543210634641553),(1170,936862535235461264),(1171,26599578080260235488075790),(1172,990912328639307915),(1173,8486484121853924925523),(1174,16912711741),(1175,133051376877629),(1176,3468240105030795051022),(1177,129207784521866),(1178,1040455773166624934),(1179,1053905541636317214),(1180,1089999759597133854),(1181,7416487421928285585556),(1182,172626681258013),(1183,7711644334306893152404),(1184,8412701699742960402574),(1185,9298276039463033012434),(1186,118211795402899),(1187,132505111175335),(1188,277331515939597768003812868140),(1189,126454307012635),(1190,16711983288),(1191,3481969),(1192,1085494517682479240),(1193,129206173802669),(1194,255045873673483131460744527882),(1195,9335151499467107565724),(1196,1040445877024571527),(1197,133055739748507),(1198,1040449725315760270),(1199,1080992019110232231),(1200,9187568547372878684306),(1201,1139544312226996437),(1202,7674750867052342616200),(1203,4464621029226762141752),(1204,9298244509318241714380),(1205,139104060407869),(1206,2028404384168011861222355525255174),(1207,1135043453391888414),(1208,166033436753934),(1209,125908511481958),(1210,29922832695026112912244742),(1211,936862532081139847),(1212,13651153631026661179442),(1213,1085492868750647503),(1214,128107534688406),(1215,209460991967258),(1216,1558296054712582175),(1217,129207784136843),(1218,1058466322848465038),(1219,129207784038539),(1220,4464621024277080301585),(1221,1139543212648317098),(1222,1058460275534078091),(1223,8597209677275420262550),(1224,8634058129426230091926),(1225,139104597278781),(1226,792358097817846380900806754336),(1227,1139544862318485724),(1228,109417121718520516639801386),(1229,9335079442422691348680),(1230,508966138500431886),(1231,1089992620221554834),(1232,111834973357709642949214290),(1233,21139783712),(1234,139104060407989),(1235,13466420430076284846086),(1236,486447588594647066),(1237,1103514963975757970),(1238,1085481323139809415),(1239,13355960682153647882282),(1240,1053962165746786371),(1241,58830180810802),(1242,1085497268072218825),(1243,1121528813870399654),(1244,123617277286604795088936994),(1245,1612416766616289350),(1246,41875590720416803360716766837693734934),(1247,1058466323049865370),(1248,3468402267056731586591),(1249,14020088508102268911676),(1250,13208990287230585815110),(1251,1094495120404332698),(1252,20268245034),(1253,114363102093451),(1254,1085485721589465289),(1255,1630433364954407015),(1256,120410617782426),(1257,74962293209726508034818248),(1258,968389382498336903),(1259,1026942225236975816),(1260,1049465171377447046),(1261,13872496542762007986201),(1262,7505387898412236316570225952514151),(1263,16711614569),(1264,9187577558973267345608),(1265,28521611278),(1266,98412599410714),(1267,423388948413775904),(1268,12987016786332369551377),(1269,932353984919879819),(1270,1657386792527913033),(1271,133605361377430),(1272,133605831188693),(1273,11326598117526849339407),(1274,1058466322915647686),(1275,16712106153),(1276,1121528814205788361),(1277,10551929440923711389721),(1278,124807925784691),(1279,2028466291749516060052333485178886),(1280,4612231017210527285304),(1281,51683221241888),(1282,423388948615282714),(1283,481935743771099215),(1284,68725584314442),(1285,127007620407462),(1286,1099011915513651410),(1287,8634067138824709456076),(1288,1121528814205796553),(1289,118211795427475),(1290,73752592532275843088703636),(1291,1693488165703065688),(1292,129207784546474),(1293,1121528813870252208),(1294,175929980878873),(1295,86446239585475344420036630),(1296,1040449725517127830),(1297,262466865186225991416331452422),(1298,1139539913509396685),(1299,1139539913509298381),(1300,423355959239458838),(1301,14430126259),(1302,132506655146153),(1303,121502343823392),(1304,126455716831366),(1305,563001636373659677),(1306,51681073381402),(1307,563013732344250460),(1308,68725584363552),(1309,1630371792169033826),(1310,51680402292762),(1311,14430126215),(1312,136905574121625),(1313,114363102478471),(1314,16712106137),(1315,12618090910408166268950),(1316,1035946125889749192),(1317,8486466158589753508040),(1318,1139544862318485692),(1319,202317723697231),(1320,1562800753918738464),(1321,3468402267056396435487),(1322,423386749323591750),(1323,2515308503280075497729613917339700),(1324,13208413754460270772294),(1325,136905506906325),(1326,127008761127081),(1327,103367400792108542938767439),(1328,136905506963637),(1329,8560329705974331457736),(1330,127008761307271),(1331,136905574195431),(1332,936862535235461255),(1333,1139547611231781084),(1334,1085497268072161425),(1335,1058456975791521948),(1336,12765628834200420605963),(1337,62870046267194771252543623),(1338,8671005660219488985293),(1339,1135044011537342665),(1340,12618090908207934595091),(1341,1139547611030405333),(1342,3506207),(1343,8707921672962785788108),(1344,12322934004626561294410),(1345,127008023134415),(1346,1121528814205984976),(1347,8486488679886492393677),(1348,133605831123122),(1349,23879015370781403396653070),(1350,8634058125577939419334),(1351,9335151511563212128460),(1352,1012661248707141040212998701062),(1353,156547503123609431374476603121202731696160),(1354,1121529914053157077),(1355,563012082808258592),(1356,6308692000),(1357,508958441114034208),(1358,72846488431799447536992288),(1359,134156727500883),(1360,299615947582526591968462864402),(1361,76473450461721297466007696),(1362,206716307021912),(1363,114852565067372739238002739),(1364,1666430276203339858),(1365,1139531666299707580),(1366,12684345376),(1367,9298240006267967611082),(1368,76171292834334579537576138),(1369,13825605647),(1370,12322934004626561294350),(1371,76473450479738995181469900),(1372,36574175471425635196928032),(1373,517249969260297448407461202620828797698114),(1374,136904432885932),(1375,13577366650333239771215),(1376,2068998919981883390543564107759622),(1377,16712106135),(1378,626472924366164552817562976456),(1379,76473745632148873740386504),(1380,104580016172208746046119962),(1381,16711614581),(1382,14020966784797604806688),(1383,14020646961052125724729),(1384,8389378080),(1385,508963937866678304),(1386,1139543212648267957),(1387,2454419175439955638654474899628066),(1388,10470252679),(1389,1062978719844114637),(1390,6107627549),(1391,1139536064882999453),(1392,9335115476166841434269),(1393,166030349656078),(1394,175929981108249),(1395,1089990971021230278),(1396,1089998118048161993),(1397,1085494518957547718),(1398,1085494518957662409),(1399,5132063721132262646179568813834448),(1400,1121523315976626377),(1401,132506990485703),(1402,132506990485680),(1403,623996742166823858302160109778),(1404,1094504467595583690),(1405,931043344219167655751412547668),(1406,1139544311555875029),(1407,127558852591785),(1408,14430027929),(1409,12322848430735546228806),(1410,122105972343534686665277474),(1411,1085496717980950733),(1412,62871706699349633019265160),(1413,62869935586730328995233928),(1414,37783211930970660983504928),(1415,1085494518219423945),(1416,70124486732194071539032209),(1417,16980582581),(1418,127008761258150),(1419,1135043461982617789),(1420,73450951463264434129682638),(1421,127008022642823),(1422,9335137998014275797193),(1423,5132051339918259620950751416254652),(1424,63475173277808086433841299),(1425,8929215044004330766538),(1426,175930250043433),(1427,262473514573395310948597170186),(1428,1053941280395296874),(1429,12618523257621661278278),(1430,114852565094394337404878905),(1431,517282369375258677201055587897399556145186),(1432,1089990971021205705),(1433,14429085719),(1434,120960977158219),(1435,76472675203004965367054361),(1436,1026942225773822109),(1437,109416715953224382845648924),(1438,1139547611097555113),(1439,118210990096519),(1440,1666395641519685651),(1441,127008023060630),(1442,4169360520861242884127),(1443,1121529914053189863),(1444,1085496718383489169),(1445,2535600817311215543840439949131810),(1446,1085496717980852429),(1447,1085492868750647441),(1448,1121523315976560841),(1449,15503908999),(1450,113260167282715),(1451,26599578125296231761788953),(1452,131951865233435),(1453,76171514204273961842016477),(1454,1585329197416046624),(1455,1139539913106604205),(1456,117269494108167540872331289),(1457,175930249510944),(1458,1094495670428213395),(1459,21475860512),(1460,136905372786914),(1461,101166211055667),(1462,139104932921525),(1463,522480785271013458),(1464,1139547611097038878),(1465,1139540462862180509),(1466,1139539913106366621),(1467,16711999657),(1468,761196308224721041),(1469,120406858768467),(1470,16712097973),(1471,1094498968963268755),(1472,76473745663678469782593736),(1473,139104597278893),(1474,130306826453197),(1475,6774919088359350094984720541106190),(1476,1139544862318100653),(1477,626472924476876542457211945160),(1478,9334597498981264900128),(1479,1044962122311327951),(1480,68725785378858),(1481,8929215044004330725581),(1482,13208386729564038815782),(1483,8670996655768945770638),(1484,1135020365459718225),(1485,1103507267192979656),(1486,8671001163217602461900),(1487,1103511116020621519),(1488,9298194954321929101383),(1489,28723085344),(1490,8412701696994047139994),(1491,6937391252185562137352696987500616),(1492,1089990971021189321),(1493,936862535503929483),(1494,1058470171206344843),(1496,995415378108162204),(1497,8486470661089399062662),(1498,517249969341432039186687935647780430217282),(1499,9150666051479267508390),(1501,16309215379),(1502,1121529913046376658),(1503,1058460275534569670),(1504,623997044324487280414646984908),(1505,133605092409491),(1506,1121529913046425813),(1507,136905372786872),(1508,1139540462862508243),(1509,108203177911593697836425286),(1510,133604757094517),(1511,626466576730762747728709083290),(1512,1666430276136091730),(1513,20605488388512722794080813832794030112),(1515,9187564043226314367183),(1516,1035941169831927838),(1517,1630361895557480459),(1518,127558852591751),(1519,127558852665479),(1520,127008023109779),(1521,72845455256526777952116878),(1522,98967590600734),(1523,508958440778440736),(1524,1040445323644903559),(1525,9335169527061703000269),(1526,1067478470241165512),(1527,136905574113449),(1528,123616354679158742481960994),(1530,7859033637662579933320),(1531,9298276032309361516649),(1532,129758144512172),(1533,118211594543305),(1534,1026919682966642856),(1535,12765570287955625000989),(1536,118211392749703),(1537,423388397919535130),(1538,29058629664),(1539,599232500292500700848365093064),(1540,544997683627687968),(1541,6308495389),(1542,1094503917571096746),(1543,623994324019996159026714984582),(1544,15089733908563597942790),(1545,1049464069583937707),(1546,175925417476121),(1547,1139547609218121885),(1548,76472675437228434505547921),(1549,1139544860908757171),(1550,262466865186225991416331493382),(1551,120960977551507),(1552,8523413693231168536710),(1553,8117414157133615882380),(1554,70427603630808318149271692),(1555,139102986313901),(1556,1085497266528559277),(1557,309515236398254127625273671714),(1558,8523422699330979070151),(1559,626467483757186866425871523994),(1560,1094503917571063974),(1561,1094503917638443174),(1562,9335079442422691332250),(1563,995415378779332754),(1564,76473708662090184122540187),(1565,138553096110173),(1566,1117012564556595289),(1567,9150634525731381903510),(1568,14631002247),(1569,12322906976431257542726),(1570,8412683687543608770707),(1571,1139547611231781052),(1572,12765628834750780792863),(1573,1053911039865626654),(1574,6174670880),(1575,11806479223655840292896),(1576,9335115476167445512380),(1577,990912328102027403),(1578,932325396946477086),(1579,9335151500564471578780),(1580,1657391190910009447),(1581,1085466478122246174),(1582,7416311777694326096017),(1583,12064621012759039246370),(1584,72845418363038630533013646),(1585,1139544860908757149),(1586,1116991675178483832),(1587,8671005660219421343883),(1588,199018853261410),(1589,13355924648408021327914),(1590,74961481197161656525832312),(1591,13651113095330339184727),(1592,124806650757288),(1593,1026919682631073959),(1594,97867676172345),(1595,133605361377415),(1596,465521898161861758626222702787429601984518),(1597,76473708765672976156090523),(1598,118207633670168),(1599,4612231017210527318076),(1600,601692660903777071975251804186),(1602,66498483964537087903039633),(1603,927840490828922958),(1604,119857236664347),(1605,86446239585475344420036622),(1606,4746623636263194528103375608995854),(1607,8892357580805304287377),(1608,14430126103),(1609,481935190055444497),(1610,1035926881885814886),(1611,1085481323140030609),(1612,8671005660219421368459),(1613,50180385245267462592221979176201240582),(1614,911233885738926308899611574316),(1615,5111707026057354508643886771110033),(1616,18777475348516194467834805788690710562),(1617,6936696433977169379421),(1618,8486484114706562023446),(1619,16107044897),(1620,1360248722520621096),(1621,114363102445583),(1622,56825417187140972093513867),(1623,1058466322915647503),(1624,4787193425973211725245748555784332),(1625,747746615026352885197634338850),(1626,1040445877024596103),(1627,1914089222441812010),(1628,1058466873409659027),(1629,1094495670428688586),(1630,1058466322915647623),(1631,986402681496150155),(1632,14351864145615215878150),(1633,66498779112442267255906444),(1634,4026990623),(1635,66196547657538609962229900),(1636,1085496716705767594),(1637,8966135553199758000274),(1638,491552),(1639,1139543212648267893),(1640,1139547611231649980),(1641,12416163871),(1642,355817358729936927),(1643,55617266144289887205113992),(1644,2028404384168011861222356397809670),(1645,74962256289154081695137822),(1646,14362001441),(1647,76473745672688417816322255),(1648,76472675473257231524511897),(1649,14942159955973921456143),(1650,20267245606),(1651,1139544311153205436),(1652,1139543212648169648),(1653,2028404384168011861222356397735951),(1654,19260588046),(1655,71032804635591001771688075),(1656,1024032),(1657,8080601732130087682126),(1658,1024031),(1659,129206173704365),(1660,9187573048775831814344),(1661,139104060121269),(1662,16617236436735065265426545372020670498),(1663,623996741243968665333524594719),(1664,1515552),(1665,136355146301483),(1666,7416419864085382987921),(1667,1548320),(1668,1139544312159985845),(1669,62870046285209169762017416),(1670,20267245582),(1671,10470162465),(1672,1612413468081176614),(1673,689133765377703966),(1674,1053967118582825098),(1675,136905506594969),(1676,13208332681419566997542),(1677,940910601039015841510602686524),(1678,7859141725703172726934),(1679,770077),(1680,1139540462795194525),(1681,1080962878159519856),(1682,539769061058762446553242501160),(1684,515043810768819082324989821067),(1685,1135035763588415581),(1686,156546505898354161178027518096747805097990),(1687,136128567043233127768858291591534608531471),(1688,6937163509908092047330395982331991),(1689,86446830160536372779925536),(1690,86446239810682817740390432),(1691,73450656238788712510881960),(1692,10552672637123050078222),(1693,708176661628122374074890706966),(1694,58830180728858),(1695,1245217),(1696,10552519508140528762904),(1697,981883686357368922),(1699,86447051521447663296053279),(1700,1094503917571096749),(1701,1135043455740772441),(1702,708177870111094030145604026399),(1703,1135024764043100249),(1704,871584749913088801010831032352),(1705,1058470171944542346),(1706,626472924476817994559859818664),(1707,1139543212648317100),(1708,8671005666816961405067),(1709,623995230898868868974619549850),(1710,1135026961186545691),(1711,86446239531432148891590678),(1712,124808999395466),(1713,8117553796212875042955),(1714,9039994594235728453839),(1715,138554169589803),(1716,981897973699174427),(1717,86446239810655325788561430),(1718,126457193234599),(1719,2089335805596171095094434671509514),(1720,4612208498113751269468),(1721,127008761061545),(1722,8670987639219748421766),(1723,7859263336086982803592),(1724,1080981568514555993),(1725,940906973449409311594649436220),(1726,1080972771884908625),(1727,2535548816877319591244604461301792),(1728,166041959514126),(1729,1117024663345430617),(1730,481935193209569311),(1731,14698602643),(1732,1134990675289571352),(1733,8412701696994047139979),(1734,8486047271590021431326),(1735,8486047271590021505057),(1736,1089997568291864678),(1737,1035913683048054816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c3f080890e55 0x22043f8873b08c2 0x1cae3e689891406 0x86c01f8adf1831) (w 0x5fc034873b814a 0x20441c988830112 0x2b7439587749313 0x21643568ba28e57)) (q (w 0x1f8424f89890892 0x10841e08c09073a 0x48c395842d0082 0x37c5c687911006) (w 0x279a06fc29b0baa 0x1cae230847f10b2 0xc6c19f8b450fc1 0x30224c4c72b08ba))) (q (q (w 0xf4c5e787e1073a 0x10b402084210846 0x2e3440887911312 0x37e14d85d501be) (w 0xebc56f8cc305a9 0x1a4044873b0766 0x1e1c1ce8d8c8bab 0x229c3b3878f0baa)) (q (w 0x5740ba816b1a7e 0x12b206fc29b01be 0x3a421689c10cd6 0x1af430980030c4a) (w 0x1864454807f00f2 0x187443a8c030d72 0x2442335c12310f2 0x168c44646bd81e6)))) (q (q (q (w 0x2ae4262843517a6 0x1b2c1d28c591096 0x187439188950dd6 0x5fc083473b89e6) (w 0x19ac3c8484b81a6 0x2bc40787cd0f5e 0x5fc3ad466b9006 0x220c15b814704de)) (q (w 0x2204333828d10b2 0x116c060861d0e3a 0x1af4020472b8e56 0x19ac395842d10ae) (w 0x37c14d8b8d0d6e 0x51c151800e8cd7 0xf401f8adf1832 0x3ac42586bd81a6))) (q (q (w 0x34fc453878f0ece 0x57443e82650d62 0x1e4444a84a509e6 0x37c335817502d6) (w 0x108402040df8536 0x2b7c300466b885a 0x29410d81ff007e 0x31641c985370152)) (q (w 0x180630e86eb112a 0xe9433c8b05056d 0x199c148828f08c6 0x1c7450188811806) (w 0x272c3f0472b8c3a 0x1cec6048393073a 0x215e14d80df0bd2 0x216651881cf014d))))) (q (q (q (q (w 0x203c3e687af0e55 0x364a395c5e90e76 0x19ac39588030252 0x1cec35b80c30196) (w 0xa6c06f81130bd2 0x233c3a6472b90ae 0x167c300473b8186 0x4bc3c8878f19b6)) (q (w 0x5ac0ae8d3f114e 0x16c02a829b0e56 0x4ac3b3460181be 0x363c0b581750c02) (w 0x2c9a300c0df0e56 0xfd6225844907ea 0x1ac43b381290f15 0x28d40f281e707ea))) (q (q (w 0xe741d183a50d5a 0x225443a82af0946 0x1e443c68cdb12ce 0x5d40898d8f0c02) (w 0x37e06f872b02d6 0x35ba1fac4170081 0x112e11a80b50522 0x20c405081510512)) (q (w 0x181430d88170fa2 0x5fc2ea46018246 0x21fc42e889f0bab 0x18044c6839310de) (w 0x21e424b87e50e7e 0x11c40c88071a8e 0x21d430c861d0d72 0x84c26c83828e57)))) (q (q (q (w 0x2843f28527010a 0xc6c1a1833f1062 0x220e68f877890af 0x1cac42b845d08fe) (w 0x1a4448486d90f2a 0xa6c43a86050e42 0x19aa395c0df1052 0x12f443782d507aa)) (q (w 0x218c29a83930766 0x1cfc300898d18ce 0x351c24b80db0fca 0x206440387951452) (w 0x16c0318113008e 0x186430e86b900c2 0x220a40cc82910ea 0x37c39588190256))) (q (q (w 0x2bec1818bca8e57 0x19ac27c88810bae 0x113423183c11a5e 0x1c0428e8a231302) (w 0x1e46718c030c02 0x22ac09180db00fe 0x201c3ca8d4710f2 0x2bc40b87d10f6e)) (q (w 0x1ab430c861d0e0e 0x180639186cb10ea 0x27d441880a10269 0x105424c82d70fca) (w 0xf841f280411072 0x117422d831b0782 0x2204501839308c2 0x206643a86a50d22)))))) (q (q (q (q (q (w 0x360c46783e10cd5 0x1e5440c842d10ba 0x180637485e90c02 0x9bc2c0841501d1) (w 0x21f42eb8afb09b6 0xeac16184f90606 0xc38086950c4a 0x1fc03c8ce30c0e)) (q (w 0x28a40ab8075010a 0x1a9436583550f2a 0x220450187070c32 0x1edc30e88750e46) (w 0x19ac08980af0fa2 0x1ba430080c30196 0x20a414d85e90e56 0x37e06f8ca701be))) (q (q (w 0x36c0798d3b0e91 0x1d2442f8c3c81d3 0x1a7214dc0db01e6 0x166a2c0c0db1452) (w 0x5ac3b3460187aa 0x574656869582ea 0x1a7611782410486 0x116a395c16b0f0d)) (q (w 0x5ac3c8481988fe 0x21760b586b090af 0x305443e829109f5 0x1874333826f15ca) (w 0x1c7456b82b69107 0xe9e30e8667074e 0x227e0bf803f0149 0x33f2488cad11085)))) (q (q (q (w 0x21fc1fb84f709ea 0x1ae41d489e90ade 0x326a1fbc61d0dd6 0x1d8c06e826b12aa) (w 0x21403f87e90baa 0x1efc3cc88611152 0x11c410881f0faa 0x1d0c405828f0522)) (q (w 0x1f543df880b07ee 0x242443a8619103e 0x1c7414782910c0a 0x199c15b8d1f0efa) (w 0xc21fbc83b0c3a 0x340c424852709b2 0xcfc1a187e9106a 0xfdc23f845d0636))) (q (q (w 0x347c34886d90efa 0x244441d88750e42 0x32721fbc0df105a 0x66c10684f703ce) (w 0x1e467189550dca 0x1e6409188a91806 0x2bc40f87d50f7e 0x186430e86eb15a2)) (q (w 0xa44302890910ea 0x4d226cc71d051e 0x1fa419e88351a06 0xf8441f87fb1502) (w 0x307c22d8b650636 0x210c26c880b08fe 0x347c56886910efa 0x20ec1fb86ff10ea))))) (q (q (q (q (w 0x32821fbc0df105a 0xad42b78291051e 0x18ac3338631129e 0x13d623f877c89b3) (w 0x2b222eac22d16fd 0x36c372c8750d5a 0x118c33949119452 0x21844e080e501c6)) (q (w 0x1efc4058c030f32 0x11c089881f0faa 0x26265f388750c32 0x4ac4f3cd1f0ef9) (w 0x1e624c4c7fb1312 0xfdc4c481131222 0x27a606f880b1076 0x340c38e844b02a1))) (q (q (w 0x186c43c881f0faa 0x14d4225c8350c0a 0x18c023882d097a 0xfdc405879900c2) (w 0x112c4164a2381be 0x37c4058799008e 0xf5464888608897 0x154c1c982d509b2)) (q (w 0x1efc29989cb109e 0x18c410881f0faa 0x7ea55cc06100b6 0x2ae43f4839d09b2) (w 0x202c40f87d50f7e 0x210c511844b0f32 0x27a4231846508ce 0xfdc4c4882d1016)))) (q (q (q (w 0x1df2225c0df1076 0x37c225812b1816 0xf3c3fd444b87ee 0x13661478226879f) (w 0x113451a8a3d0792 0x1954309804f009a 0x39423186790cf6 0x1e6443083cf1152)) (q (w 0x300c5f386190d5a 0x1f543df87fb10ea 0x202c0578113103e 0x112c37f883b0dee) (w 0x279a37bc3f701be 0x112c37f86f70252 0x1e621fbc3f701be 0x37c1fb844b82d6))) (q (q (w 0xfb41658bb281bf 0x6340c7858c87ef 0xb6c33d86130def 0x291c20580e501c6) (w 0x1945d549898792 0x9b427c8d7e93cf 0x21a42d08a010bae 0x26243cd49e98e46)) (q (w 0x1bec0238841105e 0x21d4352864f0e46 0x22a2511c46508c6 0x2b5e3cb8ab9829e) (w 0x262652f89890f0d 0x2b763f081fb0f21 0x102c16b8a8d1312 0x20ac3dd8ad695f7))))))) (q (q (q (q (q (q (w 0xe4c5118beb15f6 0x2a94230846308ca 0x28e450188810c9e 0x18640238041085a) (w 0x1bec43488750d4a 0x28d2511c0df0e46 0x149c18c81f5088a 0x9a413684b318d2)) (q (w 0x2a6469587c3105e 0x1c8436c8d671082 0x2b5e50184651472 0x28742c081230e91) (w 0x103430e866701e6 0x14dc5e483ec95f7 0x1e4c49c8c690842 0xe3417e4b058016))) (q (q (w 0xfb422682cb0636 0x1c421084230782 0x2bec58281231152 0x21d435686190016) (w 0x280c23087210db2 0x159c56b88810726 0x36c6524b0581be 0xa3455583ec968b)) (q (w 0x1e4409182890842 0x2c41381e7168a 0x280c2308ad7160a 0x181430d80df0ace) (w 0x1c6403a8d389557 0xed443f87f508ce 0x1cc63988b058726 0x1cc45bfcaad0bf9)))) (q (q (q (w 0xb2c16982cf05fa 0x108c1f6840107fe 0x2aac21e829b0cd6 0x2c43a86191446) (w 0x2dd46ab4a2381be 0x2e36420877b1557 0x26245d08aab1b21 0x2a945d68b8d0816)) (q (w 0x11a423283930c9e 0x21a437d846108c6 0x28e450188810d4a 0x12f402388750e46) (w 0x1082555c041085a 0x2eb457d83f787ee 0x12f400588810726 0x265c5828bac95f7))) (q (q (w 0xfdc1f6840107fe 0x2bec21e829b0cd6 0x2c06f88750c32 0x37c5118aab097a) (w 0x1e1444187489447 0x3cc5a288790f02 0x280c232846301b6 0x2bee13682b69557)) (q (w 0x1d142318465074d 0x220441187c30fae 0x28f21d3ca391406 0x34e2582c18b031a) (w 0x1e4a5a2c79b029e 0x2ae63d987cf1572 0x2e3641b81510f35 0x28f414684451331))))) (q (q (q (q (w 0x111623081e71366 0x21d430c8b8d1572 0x1c8436c86050c36 0x1c8c4348aa51472) (w 0x1e424ccc42d1406 0x8844cc882702a2 0x104302861b1996 0x2ae625d857f0016)) (q (w 0x19ec38e89b9056d 0x18743338a090642 0x111611084448643 0x98a3dcc7b905a9) (w 0x1a403888b910b2 0x1dfc1d38d390442 0x21d430c84bb171a 0x11a451c86050c36))) (q (q (w 0x26e644083931406 0x85c13184451a65 0x156c518800d03a6 0x1ee44be85750af6) (w 0xe4c4dc81bd11fe 0x280c4408aab08c2 0x21d430c84bb01be 0xc824dcc7210db2)) (q (w 0xaec091878d0f02 0xc862338a090dca 0x34e443c80b51a5d 0x1f0c3eb8b8d0f36) (w 0x186c43a86191046 0x48c3c94b8d8c0a 0x2e8e23383210dca 0x1e1c5d5c9910f71)))) (q (q (q (w 0x281c1c981230f1e 0x325d7c87f0dca 0x15ec69a855b042e 0x1ee44be899115e6) (w 0x127c47f8c43117a 0x1a4430c8baf08c2 0x2ebe21182d710ea 0x5fc45480710149)) (q (w 0x22f43dc8069007e 0x1ddc3ae8d330f26 0x2e340de8baf102a 0x108c1e086611746) (w 0x10d421c829b0cd6 0x1ab435189b9087a 0x2ae425d88750c32 0xada40ac0df1446))) (q (q (w 0x119c43f8abb0ba6 0x10d430e87110cce 0x282415d878d0872 0x19ac37283c10246) (w 0x159c43a86190536 0x10f423380df0a3a 0x205451c842d0082 0x1f0c4118b449573)) (q (w 0x7ec3f54b458fae 0x18641d3879b131a 0x2e8e440839310ea 0x7ec6a6898d0fd5) (w 0x108c1ea88bd0f36 0x10f43fe829b0cd6 0x209443a86191746 0x2ae4511881501be)))))) (q (q (q (q (q (w 0x265c50b88c4904b 0x220443484610726 0x279a50bc7231406 0x14b429984c9117a) (w 0xf5457982fd0682 0x10414d866b0846 0x285c30c842d087a 0x37c412854d10ea)) (q (w 0x1ee240aca23102a 0x1e1a412caf3117a 0x297c698898914e2 0x7ec3f349898792) (w 0x1e5a4c4c9890f2e 0xb5c038840b1152 0x1ee2511ca8d0c12 0x297e3c787491426))) (q (q (w 0x193c511898915b9 0x297c62a464f8082 0x1c40468a1d1152 0xada4c4c991071a) (w 0x15ec518826304ca 0x3341eb87b912fa 0x2aac4c483f70842 0x23fc5f5834b0c9e)) (q (w 0x118423184650726 0x2b5c25484ad154a 0x1ae433380df0ace 0x1a9430c861d0e0e) (w 0x1c8c37d88750d5a 0x25bc28f464f902a 0x1b9409187970f26 0x147e3908b8d08ce)))) (q (q (q (w 0xe4c0918a5f0d61 0x17e24c4c87f0dca 0x100438286c1139e 0x23fc5f582d507ae) (w 0x1c8436c898908c2 0x4340bf871e87af 0x15ec0608b3b0212 0xfb46a085370ab6)) (q (w 0x2ea4579897d0622 0x273e21182cb1662 0x204435b8beb1889 0x273c4c483d708c2) (w 0x19ac1e086610a3e 0x10d421c80410536 0x1b64327842d087a 0x21d439086190d5a))) (q (q (w 0x1e821ebc81501be 0x20ba28fc6b103f6 0x1114665464f968a 0x53c24d44458e0a) (w 0x135c3c3879f1122 0xae443a861905ba 0x19ec54686d30a02 0x175c15c82d7058e)) (q (w 0x167c20a82c90602 0x2a242cc83c10f72 0x23fc222822d0b3a 0x37c2b380410c9e) (w 0x1b6430c857f0976 0xe4c2308aa50e42 0x12a42318465095a 0x21d43528a390d72))))) (q (q (q (q (w 0x20541eb861d0e0e 0x23b41f18942829f 0x10841f1851e888b 0x111447f87b91322) (w 0xe4c0a786a31556 0x12a42568a3908c2 0xf5c25d881501be 0x21d430c861d0d72)) (q (w 0x26443dc87c4829f 0x67c1e0897b0642 0x1c140d0851f033a 0x2eec33586a30f5a) (w 0x10d421c80410536 0x18640a7842d087a 0x12ec40a80df10ea 0x1c4686414f87ae))) (q (q (w 0x9b41c7867b0c2a 0xb5c1818ba104d2 0x1f0c3eb840b1532 0x11941c988411046) (w 0x28e4352890908c6 0x21d43028a031102 0x7e42e24321885a 0x42a1ebcd571316)) (q (w 0x1d9406983a702fe 0x3d454c888304ca 0x23b441787c30fae 0x28e423184651876) (w 0x111619080411406 0x135e2d082951619 0x282422681230f35 0x19ac1e089330636)))) (q (q (q (w 0x21d430c86ad0536 0x12f41eb83210082 0x12f41eb8445087a 0xc8606f814f102a) (w 0x21d451c86190c9d 0x15fc2168a17085a 0x6544c5848c888b 0x14060cb81930342)) (q (w 0x53c06f84450081 0xc842808bbb0642 0x53e40a80df029e 0xb24168836313a5) (w 0x23b2190ca8d0712 0x1ee2222c6c109ae 0x1f6a26bc2cf075a 0x276426d838905ba))) (q (q (w 0x14dc401857509e2 0x12cc09a85230636 0x1b2c36c839303ce 0x1c8c3908881100a) (w 0x1f2c4f4880d142e 0x202440187a70ffe 0x53c06f8041085a 0x11841c98aee8a3f)) (q (w 0x14dc4008a031102 0x1c8436c81e70a46 0x20341eb88050966 0x200c06f84bd15a2) (w 0xdd4195464f9012 0xa6c3d283f70d06 0x193c21e84350872 0x21d430c87a9008e)))))))) (q (q (q (q (q (q (q (w 0x1b64293852306a6 0x20140f384b30e42 0x2024568880d07ae 0x12f43e587ff1006) (w 0x171c2fc464f81be 0x3d45018461134a 0x108c50988248d47 0x193c07a86a3187a)) (q (w 0x79c25985230a6e 0x2b4440683d7100a 0x200406f87210db2 0x193e40484bd1006) (w 0x31a228fc14f0a3e 0x167c29b85d709aa 0x10b414685fd0bfe 0x1c8436c861d0e0e))) (q (q (w 0x201438e84d583ce 0x1184568880d142e 0x200c020842d1406 0x187433389948d47) (w 0x16ee2dd871c8da7 0x1ee43c589910fb6 0x1b4c137875501e6 0x203450b84bb15fa)) (q (w 0x2204230839315a2 0x22c23d6c8011406 0x23143ed8805010a 0x1ee43c5897d05ce) (w 0xf5445e8ad1101a 0x10f414d866b0846 0x181430c89090f5a 0x37c351880110ea)))) (q (q (q (w 0x53e0a7851f0f5b 0x20464c581f91aad 0x61c33289e90d81 0xff240ac6870d6e) (w 0xb4c39443fd8bee 0x22041c983eb0596 0x26f42f5879a8e53 0x280c1378ae51112)) (q (w 0x3cc6c4861d0cce 0x132c4c745eb81b6 0x1ca41e985eb12d2 0x53c0058339067e) (w 0x17ae440839301be 0x1ca64bc818d13d1 0x1ca46b38135106d 0x22465b3882e904b))) (q (q (w 0x22444128ad11081 0x199c02084150572 0x1c8c37d88750d4a 0x209630e8707154a) (w 0xf8440ac81511d9 0xf0418d85eb104a 0x280c230845b08ba 0x1ca43f345eb829e)) (q (w 0x2e8415c889105ba 0x11741e0833d082a 0x1bec2308aa508b6 0x280c33387070d4a) (w 0x10430e88750e46 0xf841a188148e53 0x1ca4517845b08ba 0x17c22f5c14f0bd6))))) (q (q (q (q (w 0x2142394cc4f052a 0x3cc5b784230b9e 0x210441b87650966 0xf042308729105e) (w 0x1c44333845f08ba 0x173e39186cb0c3a 0x21046b389af106d 0x173c18d8ad1105e)) (q (w 0x10421e87210db2 0xd0c3a645cf885a 0x10f4335845f01e6 0x1ca621680411b0e) (w 0x1c443338c4f0bd9 0x1d9444f8b988bdb 0xb5443f83930bda 0x14dc23084891282))) (q (q (w 0x11744c38057099a 0x10f449985350a5a 0x23b22f6c61d160e 0xd0c2f6481595a2) (w 0x173c39483d3102a 0x17ac21680411b0e 0x173e06f814f097a 0x1d6c3b089dd0eb9)) (q (w 0x36c07983f48bd7 0x17b64a381c087eb 0x1d6e11782451835 0xfd42f68263019a) (w 0xf04132826f0bd6 0x11841c9845b0da6 0x1a940a78a031102 0x1b6439186fb10ea)))) (q (q (q (w 0x173c25e83d70e42 0x11fc07443f581be 0x10421e845b0cd6 0x93c2e34825885a) (w 0xa3413285fd021a 0x108c18882b5056e 0x23fc2f582d501e6 0x2aa413145eb97d6)) (q (w 0xadc49782650ba6 0x3a41c985ed056a 0x17ac230847f10fe 0x10441283c107a6) (w 0x1b641fa842d087a 0x1c8433386190df6 0xf5c30e88750e46 0x53c2e784bd01be))) (q (q (w 0x173e188810c87eb 0x17ae02082dd1121 0x2052428cad11741 0x1a9420a8851067e) (w 0xf7c020842d10ea 0x116c22e83c107ca 0x250a428c14f07ea 0x1ca407484bb08f2)) (q (w 0x186402083df0842 0x280c43a842d087a 0x2144230814f07ea 0x98c25f8b7e81d3) (w 0x36c36982650bda 0x21d43528041082e 0xe4c22d83c107be 0xf7c020842d1102)))))) (q (q (q (q (q (w 0x53c1fa80e908b6 0xf7c412472981be 0x280c30c842d0082 0x3a4394846110ea) (w 0xe22074c14f07ea 0x28e447643f592f6 0xa6c02047298f52 0x2096216843d0cd6)) (q (w 0x200c40489e91019 0x1c1c56b8aa50f96 0x1cc41fb48518c3a 0xa6c16582d3059e) (w 0x10406583ed0c9e 0x2144216843d104a 0x159c58288750c32 0x193e074811301be))) (q (q (w 0x1dda222c4450f51 0x28d40f38d671466 0x44c0958731925a 0x2054094873090a3) (w 0x28d244fc11310a2 0x44c5688d67125a 0x334c13149478256 0x6540c888ed0d62)) (q (w 0x1046c389470e76 0x193c44f842d087a 0x260c074464f81d2 0x98a44fc64f097a) (w 0x2a644a3c2650bda 0x30c06488810726 0x3a444f844501be 0x19ac0658132888b)))) (q (q (q (w 0x1114216843d0e76 0x1c72222c0e9113e 0x260c40a8129125a 0x3a43278445097a) (w 0x79c26a8a34888b 0x2dfa26ac7050d6e 0x135403184571356 0x280c23081130082)) (q (w 0x193e222851f01d2 0x30c06489470da5 0x280c44084610726 0x111406f80e90c9e) (w 0x18c02d86088c9f 0x173e2e782fe8e77 0x1b4c50e858118e9 0x44c4e581950322))) (q (q (w 0x227e30e8667081a 0x98a4b4cb370b01 0x25e6132828d18f6 0x25a42f686d30e3a) (w 0x227c507840d0226 0x11841c98d8717d6 0x193c0748a031102 0x193e06f84450a3e)) (q (w 0x17b438e8979056d 0x11441e988ff117a 0x187421084230cce 0x10b421e80410b02) (w 0x37c07481130c9e 0x11141eb84450a3e 0x209a222c0df097a 0x332c11089991a7a))))) (q (q (q (q (w 0x1a8c08984bb0afe 0x32c2ce44518082 0x12ec228851f8192 0x114622280e901be) (w 0x2940a6810504c5 0xa34110817f10b2 0x28f41d387650b02 0x118423188830512)) (q (w 0x16c41787d71ace 0x1cc430d839300aa 0x300c3948a391406 0x44c58286051102) (w 0x2bf44dc8132820b 0x3a420687ad020a 0x41625d8451088a 0x35041888b0b1a65))) (q (q (w 0x22f44e587b9175e 0x16c5c681bd11fe 0x119c097813300aa 0xf54372842308c2) (w 0x18d4412829b0782 0x3a408980df0c0a 0x11143d684510976 0x41421c8435087a)) (q (w 0x12ec22280e90a3e 0x10b44288814820b 0x12fc61c8c568537 0x36c369826504c6) (w 0x4ac22b83c1082e 0x11842f684d500c6 0x220450186a10726 0x6f421681130e46)))) (q (q (q (w 0x414020829b0976 0xa6e06f80e9088a 0x3cc5018d1f0e8d 0x4ac22b84610842) (w 0xf7c325819500c6 0x12ec082851f0536 0x251a082c0e9088a 0xa6e44088890726)) (q (w 0x11cc22b85eb1655 0x280c350867108c2 0x10421687230c0a 0x97c2cd43a798ce) (w 0x115c2448421080a 0x15342a783a707be 0x16c030812b0a66 0x37c074850100c6))) (q (q (w 0x4160a78445020a 0x166c335859f0535 0x41406480c30196 0x3a622280e901be) (w 0x4163c984950f0d 0xc84052831105fd 0x1e1a0a7c3b50112 0x1e2c3c887970e4e)) (q (w 0x1a40a7829b82d6 0x37c0ae88a70d2a 0x2174020842d01d2 0x24ec17f414f81d2) (w 0x10b414d83b50642 0x1a5466e80eb01a6 0x37c0a78d3f114e 0x122a0a7c0e902ba))))))) (q (q (q (q (q (q (w 0x1e5c3cd896f052a 0xf5c14dc16b0f16 0x3a425e80df029e 0x26441da89d2829f) (w 0x14dc29383230f0e 0x24e43c98c6903ce 0x1c8436c878b0f1e 0x3cc14d83d702d6)) (q (w 0x34fc4538857029e 0x53e25e80e901be 0x1e1c1da8c55071d 0x221c16b82dd02d6) (w 0x229c69f87230d42 0x9b443e429b885a 0x28d405c84fb0ca6 0x2a940f389b30a82))) (q (q (w 0xe9e14a861d0e0e 0x31e44a481b519c9 0x32643c382dd091e 0x169c1ab83a70f26) (w 0xa5424585f30b52 0x1ae438c879b094e 0x1c8c350861d0e22 0x10b402386051212)) (q (w 0xe9e3c087850f16 0x494148828f1add 0x79c1108a3d1366 0x1e2c25d87931996) (w 0x16e454f44458f0a 0xb7462d84150452 0x32645bc87870aee 0x5ac1d384450a9a)))) (q (q (q (w 0x104216829b154a 0x229c2bf815d0ace 0x18743838d3f01f6 0x11c42b87230d42) (w 0xe9e2338ac88537 0x1a9a222c3b51319 0x14b2228c1e70a82 0xc6c0da82df1a22)) (q (w 0xf042478447063a 0x1e4c22284210f0e 0x16a42d3853708a2 0xe9c24585f3024a) (w 0x1ae438c879b052a 0x1c8c365861d0e22 0x1c8448d86051212 0x1e143c6878b008e))) (q (q (w 0xed45d542df8f02 0xdf42cf84d2863b 0x118425084a30bf2 0x9d450385270a6e) (w 0x10843c383c10646 0x1c1c3c981e7063a 0x236439086d90c3a 0xc763c7878b0e4a)) (q (w 0xdf63dc897d1189 0xc741be88bb191d 0x5ac3c782df0122 0x37c42e829b01e6) (w 0x215c34a88a71a7e 0x49c226437d81d2 0xed41c480030636 0x1e0407387870c4a))))) (q (q (q (q (w 0xb8416e816b0f16 0x105420b82b905ae 0xf041f18041085a 0x8b407580d3019e) (w 0x1a8448d837d015e 0x215c07d87230e42 0x37c69f88a70d2a 0x14ca170c14f01d2)) (q (w 0xb7c048831d0a9a 0x18414d80f302d6 0x34fc06f885d018a 0x3a442b8695114e) (w 0x9945e685da8123 0x98c0e781068537 0x2f4065866b0536 0x1c1c04880c90186))) (q (q (w 0x53c1708d3f0c3a 0xe22048c0e902ba 0xb743c383b5067e 0x6d410840bd85ae) (w 0x2f420c8c79002a 0x1e043c28047085a 0x9cc62d404782d6 0x70461f82630af6)) (q (w 0x3cc2118b79117a 0x1a8448480470082 0x5ac3c787230c0a 0x21740348cc70d3a) (w 0x1a54453815d01be 0x24442b8d3f01f6 0x7bc5fc404781d2 0x11bc23885371292)))) (q (q (q (w 0x14fc63f85ef0f26 0x1e6c2eb829509f2 0x1e043c2856712de 0x10b430e87110e0e) (w 0xf5c4ee87928193 0x1020a7c79708fe 0x1b640a780c91b0e 0x1e5c39187210df6)) (q (w 0x37c25e804702d6 0x3a404888570d2a 0xd0c25d8942808f 0x32622d845f08fe) (w 0x10b40b580bd14a9 0x3241e083df0082 0x34fc0ae8069198e 0x2f642b8695114e))) (q (q (w 0xf9411680eb1641 0x37c02380bd10ba 0x3a404886951a7e 0x4ac094885c808f) (w 0x24434a8047017b 0x12cc635404781d2 0x3264f884848123 0x340a074c16b0f1d)) (q (w 0x2d9c107884307ae 0x73e1e68d2c829f 0x20d4681831b135d 0x1fa41eb83b5071a) (w 0x7ec42180710e86 0x1b6456888ab092e 0x202c43a87210c32 0x20b43cc816b01be)))))) (q (q (q (q (q (w 0xa6e023883f097a 0x53a16fc3b5197d 0x16ec3f4414f80ea 0x53c3a182df05c3) (w 0x187430286671212 0x1bfc3cc816b01be 0xa6e14d8047097a 0x54422682210b25)) (q (w 0xe3425d88350636 0x1d0c3f483b5088a 0x22ac24b81fb00e2 0x1864356861b0246) (w 0x5ac06f88750c0a 0x1bfc405829b0f32 0xa5447e429b808e 0x2b8c38e431d91ca))) (q (q (w 0xcfc4a0807102ae 0x242443a86191042 0xa6c0b582e10c0a 0xa6e02386ff0f32) (w 0xed41c684d70695 0x1c43f483d70e2a 0x22ac0fd87431086 0x199c484814f15a2)) (q (w 0x21d430e86050c32 0x5ac41080df1016 0x12f414d800b0f32 0x1c4107414f808e) (w 0x340c09a831b0c12 0x361c41f882d106a 0x242425e800b1aa6 0x1e640b582e10c0a)))) (q (q (q (w 0x53e0a780470536 0xc041da83dd0f71 0x34c6978743019e 0x1d8c3be88ab092e) (w 0x11a4231861901b6 0x21d443c8cff0886 0x1f543df87fb079e 0x2bc0b58821103e)) (q (w 0x37c5dd880b0246 0x1e6414d814f045a 0x16b43f442e1808e 0x5ac40582e106fb) (w 0x1262170c0470f32 0x20b43fd88750d22 0xf3607a89ee874f 0xc6c19e87e9074e))) (q (q (w 0xf942ce845f0976 0x1e640a7822d05c2 0x315a0a7c29b008e 0x158c4fa429b9706) (w 0xbdc25e42e1867a 0x1419e89851266 0xf3e07b8c00874f 0x15e42998cf703d9)) (q (w 0x11be496828488a3 0xe3a250c5b70c01 0xf5421044a380be 0x8b41f1859c897f) (w 0xb3c1b18b2289a7 0x132c266857489ab 0x87c0cb893489f3 0xe3c02f82f317c2))))) (q (q (q (q (w 0x4c609884ec843f 0xc4c098453f85da 0xe161c289e08263 0x164e16783d9141d) (w 0x169e0cb819f181d 0x29222ddc4f91781 0x145c2f345d787aa 0x17ae011861c8bb7)) (q (w 0x20121a2c3610689 0xa421145ed9af6 0x281c3c9402d805a 0x1122300c78b0f0e) (w 0x281a327c0230246 0x48c488466b8782 0x1a8e0be87328d3b 0x1e4a353c16b0f15))) (q (q (w 0x8c43b46e582d6 0xc8c08c88e28e2b 0xa0c4e1471d8046 0x1ab43888525092a) (w 0x1c9443a861d0dba 0x17b2393c0230a72 0x8c50145ed852a 0x201c62487948e53)) (q (w 0x8c4f28c808e63 0x1c760f3871c8e8f 0x2e723d6c2950e8d 0xb2c24244c98992) (w 0x16d453347fb8592 0x19ae33584208b6b 0x2cb240ac1230e8d 0x1c845018cc5121a)))) (q (q (q (w 0x79c66a48218046 0x34fc079866a90a3 0x33c439584610f26 0x33c43538cf102d6) (w 0x12e41b680c88cd7 0x15445f240c99632 0x21662bd85790a26 0xe4c25385d30561)) (q (w 0x234c2f9853713a6 0x21d42458671121a 0x11843cc86050e42 0xac6011878f052a) (w 0x2162441cb7d18b5 0xffc5be848506ce 0x1fec15888831492 0x33c4453866b0192))) (q (q (w 0xac62308295102a 0x2b3a1bbc3771301 0x8c3908cc5121a 0x85c10a8d428cd7) (w 0x1ed61b387b4902b 0xa54410866b1015 0x1184158878b0d4e 0xd9c1b689d28563)) (q (w 0xd8467b87b48cd7 0x246c1bb8d388f6b 0x1814390887f0c6a 0x5ac011879b101a) (w 0xac43cd87eb08c2 0xdde14a8d1a8563 0x17b2393c3230e4d 0x123c59745ed8e26))))))))) (q (q (q (q (q (q (q (q (w 0x13143d98831106a 0x14e43ca47138be6 0x26c414a85f30e26 0x2434469812306ee) (w 0x1c8443a87ad0ce2 0x17b423080230c0a 0x17b601182b108c2 0x1cc2389c64f0c01)) (q (w 0x1e7c34547278e4e 0x123e2478b4a8d17 0x213424747318f5e 0xaec345873109e6) (w 0x49c52483c1088e 0x150c2a285a9098a 0x48c3ca8b250046 0x19c43a385f30be2))) (q (q (w 0x1c84486891b0c0a 0x1c8c365887511a6 0x1e62247c2950046 0x123c0118721063a) (w 0xac423087fb0192 0xcba18ec5ed0a3a 0x66c401867d05b2 0x14dc2a285a91632)) (q (w 0x17cc2f882c10736 0x24343488b25165e 0x181439088750ce2 0x1ffc3e5851d08c2) (w 0x8c14a87db0f4e 0x17b418e880b100e 0x1c9c3c942d98562 0x48c48d890d06ee)))) (q (q (q (w 0xac423087ad0e42 0xcbe064831d8046 0xb444f0858f155d 0xffc22384850636) (w 0x246c2308a490782 0xcbc3fd831d0e42 0xb4601182b105b2 0x2782047c08f00cd)) (q (w 0x239447e42d99116 0xdbc612431d8c5a 0x138c2cb432f86ce 0x312c3ca43778bbe) (w 0x150e1bb841e891f 0x31322a2c02d14e5 0x1f6c1ce84610d4e 0xb4615882d1100e))) (q (q (w 0x8c0b58a511301 0xe7441b83230f36 0x20343f584610192 0x32615882d1107a) (w 0xe741e08a530f35 0x203423087fb1492 0xac4168883d0fd6 0x18f2064c0230192)) (q (w 0x7b429942b18e22 0x9d629c827485a3 0x1f6c2d4c39d100d 0x281c5ff87768bdb) (w 0x8c390891b0046 0x1a2e284853e8c5b 0x1e4c21080db143d 0x46431684950782))))) (q (q (q (q (w 0x21d430c87211236 0xbbc45244958046 0x1c9e0ba87708c5b 0x1cc63ed86610ed9) (w 0x4643c3872b1221 0x1a5424a47478046 0x214224ac4610e8e 0x20143c581750526)) (q (w 0x5d624a87db0ee2 0x125634584f915bd 0x108406d882510c1 0x186450187130782) (w 0x118439088751236 0x3cc210468b8046 0x34fc389c7130782 0x1a2c43b84610e8f))) (q (q (w 0x13ec0ee468b8046 0x7761598291051e 0x99427dc0f3021d 0x200c0bf803f03ba) (w 0x19e424a87370e02 0x10d41c98395073e 0x21fc3388707187a 0x1184302861d1406)) (q (w 0x1ffc3e585e90afe 0x2b7c180880b0f4e 0x1a9c0eec0231002 0x5d4064868b0fb6) (w 0x234c3898d5082eb 0x8c39088751236 0x246c3a3449588c2 0x118424a80230e42)))) (q (q (q (w 0x1a9c54d449582ea 0x5d424a87db100e 0x4220bac02308c2 0x347a24ac0d301da) (w 0x9bc2c0468b8046 0x1d9c3cc82930566 0xf0421080db10f2 0x181448d86710892)) (q (w 0x8c08c840d0e42 0x11262a68af48567 0x12e41b68afd090d 0xb245d845819632) (w 0xacc34587708e03 0x2ab458f42b388c2 0x1c4e011854d163a 0x8c400869d0f1d))) (q (q (w 0x1a76011869c8e8f 0x1dc63c3839d0f29 0x8c43f87130d3a 0x21fc0ee85a88e27) (w 0x1c4c3ed802308c2 0x120c230874715be 0x7760ba82b30192 0x121a159c0f7167d)) (q (w 0x1c04524866b07fe 0x16a62a688f91632 0x1de43ba839d1159 0x1ab45ff87310efa) (w 0x8c30e88750dd6 0x1c0452483c10e4e 0x77423085a90b02 0x5e22c0c0c902ea)))))) (q (q (q (q (q (w 0x74c0ea82170222 0xa8c0a082a518e2 0xb5458e8449163e 0x5742a68a7f0992) (w 0x2b7a0a0c4810906 0xfc47441d581d2 0x74412a879d0993 0x16644538d3f10d6)) (q (w 0xbb427785550bea 0xb340ae8b190972 0x1e543b8889483a3 0x8c42b816b0f32) (w 0x16040a081d503a2 0x506064817503ba 0x2d4c197808f033d 0x230413d836f0302))) (q (q (w 0x255c12382a703fe 0x150c1f183ff090e 0x16c42ef863f068a 0x23e0648141025e) (w 0x1e2c3c3871d0f25 0x7fc0108ab3191a 0xa3413d82a70302 0x88411f836706de)) (q (w 0x2bf42cc848712ae 0x18fc230808f0976 0x50438085b113ee 0x8634a80230192) (w 0x25f425d82570b31 0x18fc0108adf0a1a 0x5042d885df1116 0x16c412940218192)))) (q (q (q (w 0x275c1238a6e811f 0x222c2d8870112ae 0x201a0bac3ff0c7e 0x99438987db1192) (w 0x74413d8d3e83a3 0x5d42418adf0a22 0x1184010808f0cee 0x16c42ef888b0c7e)) (q (w 0x1ef2010c0c90282 0xffc524408f8046 0x50646f82b48193 0x270a0bac16b0c01) (w 0x8c39141418282 0x7560118a0483a3 0x15d20eecc711aa9 0x324603423f8a26))) (q (q (w 0x552064c0211492 0x8c0ac41558046 0x94e011841482b3 0x12a212ac0230959) (w 0x8c0ab42cd8046 0x56e011815a82af 0x12aa197c023088d 0x8c25343458046)) (q (w 0x1056011841886df 0x105a20cc0230835 0x8c22644178046 0x111e01188b48837) (w 0xe021bfc02306fd 0x8c1c143818046 0x1136011887a8707 0x2802243c0231261))))) (q (q (q (q (w 0x8c44444a78046 0x12ae01186048953 0x21d2256c0230e41 0x8c39245438046) (w 0x16a60118a3c8b03 0x2c0a300c0231451 0x8c35d46058046 0x19ae0118ba68c3b)) (q (w 0x220235dc023170d 0x8c5c847018046 0x1c760118bfe8e27 0xdc2378c0230de1) (w 0x8c5b743718046 0x1c2601187088e43 0x2232391c0231815 0x8c51b47258046))) (q (q (w 0x1cc60118c8a8e4f 0x19723a3c02318fd 0x8c4d9465d8046 0x1bbe01186ee8f1f) (w 0xc209ac0230269 0x8c4e040318046 0x1ef60118c028f5b 0x35423fdc0231469)) (q (w 0x8c22148018046 0x20860118bd28887 0x22fa412c0231a65 0x8c4b348518046) (w 0x21de0118d7090eb 0x357a43dc023143d 0x8c43e487f8046 0x22060118d6a90fb)))) (q (q (q (w 0x232a3acc0230eb1 0x8c02348838046 0x221e0118a98808f 0x1fc206fc02301bd) (w 0x8c44a47f18046 0x21e601188789113 0x1b4a39ac0230e69 0x8c0a746d38046)) (q (w 0x53e47f8b8a8047 0x15e2446c6a50829 0x17222a8c55119ee 0x92e5338bc70496) (w 0x106a2e4c0690289 0x10ec33d48959666 0x235412a489f886e 0x1b3c42a8156914b))) (q (q (w 0x2241c746cf822a 0x22b607a894490ab 0x22d6053806d0301 0x1bac1a2835b0ad9) (w 0x2e6a45fc3a30d72 0x23062f385e30a22 0x98a464c0850701 0x55a2b4c5e30ad2)) (q (w 0x37430948cb822a 0x238e676815891ab 0x23e6002800b01f1 0x23f631586b904a9) (w 0x23fe1f980bb0ce5 0x1942488c1c30419 0x2cc028801b0386 0x5640ab8211041e))))))) (q (q (q (q (q (q (w 0x6e11c86351212 0x30a2028c3e11441 0x22d405540b38ab6 0x142c13b8b1082b3) (w 0x16f453346518376 0x246648c8344916b 0x24c654282031435 0x211a452c8a5056d)) (q (w 0x140a49cc1e716ce 0x24446594503838e 0x18e613586389277 0x19c415b801b0569) (w 0xc3c4af85688037 0x9ec21184210bce 0xdbc2f586b89287 0x251e0b58796928b))) (q (q (w 0x12aa4a2c42d1289 0x22468549498c6a 0x257e48684ac92af 0x106a4b3c1e70b51) (w 0xf240ea49699236 0x25f6352840a92f3 0x106a4c4c3c90835 0x1c449346ab8d56)) (q (w 0x269c2a5492785ae 0x1a4c31a81568a97 0x26460b985e6931f 0x152a480c901082d) (w 0xa222a5c1e903c6 0x177a4cac1f503e6 0xd1a33bca670cee 0x301c1f349998016)))) (q (q (q (w 0x263e4c7837e87cf 0x2a2a4d3c5110af5 0x115c61a831b0226 0x26c62ad8b72935f) (w 0x247c0e68b3d096d 0x10a41a249b38a26 0x1a8c15b866f11a6 0x24c42ae86470726)) (q (w 0x26cc45a8c870ab6 0x2f1c1328a670b7e 0x15645a888fa8853 0x31c4007800d0012) (w 0x10a44bd8931150a 0x22d44d984cf0b7e 0x1b64634442994ce 0x1f6464a84b3095a))) (q (q (w 0x156c0b985bf1652 0x15d42f385df0a6e 0x14820b9c91f118a 0x1b2c36c84db0e1e) (w 0x1f6425981d1095a 0x1e745948c95122a 0x14dc2ad854d18e2 0x5cc28984f109f2)) (q (w 0xe3c03888b08c8f 0x242436584db05ae 0x12cc27884ab03a2 0x31c43ce89150fb2) (w 0x1d4c64a898b0e0a 0x31c4007800d0012 0x1a8e0b9851309f2 0x1c3e13288a7110d))))) (q (q (q (q (w 0x23dc412c8b11049 0x1c42a185810c32 0x272c19a88f300ce 0x178c2de82d5114e) (w 0x262c10082150e1e 0x15e40fb8c47097a 0x144432386a30166 0x55a387c4f902e6)) (q (w 0x1c3c0cf48f380ea 0x2341c6470f8d46 0x17fc2de82d506c2 0x2c28884f90bf6) (w 0x2cc0b982150e1e 0x1c3e32385790d46 0xb5447dc3611485 0x13e42fd85ff0b7a))) (q (q (w 0x2cc38781730a22 0x11320b9c6470d46 0x2c4c0b9464780e2 0x1a8e48585fc82e7) (w 0x5ca387c3c90831 0x229c04741738852 0xe4c62649b3851a 0x26e60b983b5114e)) (q (w 0x23a267c4cf19bd 0x9944d9408f851a 0x133c2fe85e3076a 0x5ce0b989b908c2) (w 0x221a267c54d18a1 0xd7c53f49b382ee 0x23c5c449b98a5a 0xab43a8876d02da)))) (q (q (q (w 0x178c288826504f6 0x2c4c643855b0bbe 0x26cc399408f870e 0x6cc018416d8aba) (w 0x31a429383530632 0xab625686d903ce 0x5b24dec5890446 0x2c4c643808f0b7a)) (q (w 0x7e42ff416d870e 0x1ed62ad898b0f6a 0x1ed43f184b30559 0x99c2f3851105aa) (w 0x159c2f4816d04ca 0x7bc3f087df0f3e 0x16c425e87e70b7a 0xe1c5898c87011e))) (q (q (w 0x26f20b6c42902e6 0x12cc3cf81d10df6 0xb543da87e30fce 0x1d4413d85e70a22) (w 0x1f7c2b385e902da 0x2c4c64381ef0fc2 0x12f42de859f070e 0x5cc214808f0b62)) (q (w 0x5b62308344811f 0xab62b785eb0dd5 0x10a6531830d09d1 0x22ca3dac2db09b5) (w 0x1f7e2c08887129e 0x16362c686f90959 0x1062459c16313f5 0x1a942a149bd8d4a)))))) (q (q (q (q (q (w 0x56c20983829383 0x162c25644138d22 0x62c0c785268b17 0x56c1bd8418939f) (w 0x23642c0437b8836 0x27761da857893af 0xe601c80ef11a1 0x422468c4670599)) (q (w 0x6c25549e18052 0x27a6285857a93cb 0x16024f8c0d30289 0xcc461649f78dba) (w 0x280644b838d071e 0x952501c3a90689 0x6a412c4a05873a 0x285e38f8bc684b3))) (q (q (w 0x106a50fc94902ad 0x257c2f94a238646 0x28be1b083889453 0x2dc1f8804f0ce5) (w 0x1ab43de871d1302 0x150c30c8157002a 0x1ca418381150c02 0x78c4b64307989a)) (q (w 0x55c144804d002a 0x23942a186190c02 0x10ac33d404d895a 0x199c50e4673884e) (w 0x223644685428e3b 0xa54514496d85ba 0x115c347845a943b 0x28a60af87aa8d1f)))) (q (q (q (w 0x28ce13982771a45 0x28d607a80f70dd1 0x201a4fbc9f70a4d 0x79c4fb4a378246) (w 0x68c2ad8576947b 0x217c09188948aef 0x12ac48d8635112b 0xb7c4048797095a)) (q (w 0x29261c6831b128e 0x1e411c829112e9 0x221c66681b50366 0x15d427884df041e) (w 0x79c4fb85250a6e 0x160447b81d10d96 0x354c44a8808836b 0x1b6431a81b51066))) (q (q (w 0x1e5c25684ab1236 0xb5c1c6831b128e 0x2bc179882b097a 0x29241c782f50d82) (w 0xb5460b883e836b 0x17fc29b836318b2 0xa34497884115be 0x16046668cf1129e)) (q (w 0x6d441c8895903a 0x20ac4a3838d05ce 0x22520dac38f05e6 0x20ac173838d128e) (w 0x14ba44ac38f05e6 0x1fe2297c5ff03f2 0x1e5c4a3869d0f5a 0xa54420847f1012))))) (q (q (q (q (w 0x251c6668461125e 0x28045cf88328d3b 0x17f449d874103ce 0xa34148828f00ea) (w 0x221c66689090036 0x1f4c67888410956 0x251c40e87bb1036 0x24be268869d0f2e)) (q (w 0x24bc500c07113c9 0x251c3dd881b0fa6 0x14dc527492f8f2e 0x1bac14685ff1493) (w 0x33c42f58ccd1082 0x294634e89470fce 0x31642b589df107d 0x99414685ff0a6e))) (q (q (w 0x221c66688410dd6 0x24bc4158cf10bd6 0x20ae528869d128e 0x15b41c98a011129) (w 0x1bac14685ff0a6e 0x33c42f58ccd1082 0x251c3dd881b0fa6 0x20fe528869d0f2e)) (q (w 0x14dc2b581c719d5 0x1fe445485ff01c6 0x18d41468291051e 0x333441f88410dd6) (w 0x21e42f584ab110e 0x1a74415880919e2 0x251c3dd881b0fa6 0xa3c0cd469d8f2e)))) (q (q (q (w 0x48c5cb88089057 0x20fe3cb881d0226 0xa3c11389f31151 0x1fec2d4863501c6) (w 0x48c0f384ab10f2 0xf5c27189d2912b 0x15344628af3011e 0xe3c3fc88951066)) (q (w 0x20743dd87d3036a 0x33c442083b506ea 0x251c3cb869d1072 0x22564a488a8836b) (w 0x1e5c4a381b500e2 0x99408a80d0836b 0x195c3bd82ab0cd2 0x21042308b3916ce))) (q (q (w 0x23143ec8c1f0a6e 0x15442b886c10aea 0x12f404582e909c6 0x354c10489f5067a) (w 0xed43cb8947103a 0x1b2425540d185be 0x210459c89a48557 0x1c8c67887d90ef6)) (q (w 0x27745798217042a 0xe3c18d85250a6e 0x1b641558071071a 0x34441981e7095a) (w 0x20741da81b51012 0x34634e8839128e 0x1e5c41980750555 0x17ca0dac0d10e82)))))))) (q (q (q (q (q (q (w 0x2bcc4208537052a 0x2e94230847f08a6 0x45419e877b08ba 0x22a40ab88090226) (w 0x18ac3cb8947103a 0x1d4334890d0cce 0x1d43cb46578f2e 0x1e5c4a3883f143e)) (q (w 0x1b060688741036a 0x27e44da84bd07ad 0x15342ff8adf0762 0xad4420877b051a) (w 0x251c40e8b670d9e 0x195c36080710f2e 0x20e40688741036a 0x2144f240d18d3a))) (q (q (w 0x251c3dd881b0fa6 0x34606887e70f2e 0x25ec4858b9f132d 0xcf467741b58762) (w 0x1a761af8b088caf 0x3172360c03b0219 0x75c46246c982fe 0xcf442741d799d2)) (q (w 0x1d0607788ce8d9f 0xe0a3bdc39312b1 0x284410e47bb810a 0x237c31e47d38406) (w 0x2dec20b47d9856a 0x1f9e0e886a10e52 0x1e543cd848f0ad5 0x1c3e16e870e9013)))) (q (q (q (w 0xad240ec40107d9 0x20742f142a18542 0x20fe19d85329067 0x1cd639a89210f75) (w 0x1f663f587d90fb5 0x22a60ae80a3114d 0x12da467c7191899 0x237e49a895d0682)) (q (w 0x18de091863702ad 0x179a490c3090a05 0x1439d492f84f6 0xe441af838e8e77) (w 0x7046b68a68928f 0x193c2c2863c93bf 0xf8c07a84248b0b 0x9ec36049e585e6))) (q (q (w 0x27ce23d8b928d83 0x1a8e16585bd0d45 0x952500c42d0599 0xf4c61a4a11885a) (w 0xacc16a4a518596 0x29561ba817294a7 0x7f252fc08b1359 0x206434a41fd899a)) (q (w 0x298e0778d12899b 0x194223dc47b17d5 0xb4c3514651842e 0x13561b684d48d47) (w 0x274a169c2d314a1 0x222c36d49d389f2 0x29464878c508db7 0x23fa0b2c1650885))))) (q (q (q (q (w 0xaf40e748ff857a 0xe164458384839f 0x24e22a5c18b0a95 0x173402341f383e6) (w 0x1b0607786c0808f 0x55a49cc0f31285 0x3624a1c07510b6 0x2fb41c640d98272)) (q (w 0x44c6514139909e 0x1d52534c41b065e 0xd142178d4f08ce 0xdda537c40d04aa) (w 0xc7445543778b66 0x25fc2f9431d852a 0x15e460985748be7 0x22ae50c854f1372))) (q (q (w 0x4cc09780550299 0x4be102814680ab 0x288a102cd690f0d 0xc74403497f8246) (w 0x16c09949b9907a 0x29ac103879c9447 0x1a523cec91519a2 0x2ada539c15d0292)) (q (w 0x1fc441d48ab9156 0x2acc4284a7f8fd2 0x33441038a6a9517 0x26e64dc879494d7) (w 0x1faa47ec8fd02ad 0x2143f24a9988ce 0x3b40674a9b8f2a 0x2aa62dc8c62953f)))) (q (q (q (w 0x1f6a02ac055028d 0xb741294a999532 0x11744cf845e9557 0x14b40fe8534933f) (w 0x2abe19f8d8a955b 0x2ab255cc46d082d 0x2b3e25c8ac9839a 0x43a11fc54f047d)) (q (w 0x3bc13d803b01b2 0x2984556403b8d82 0x9541cc829e81b3 0x9bc3cc4255859a) (w 0x128c4e6429f8e92 0x102251c2e712f6 0x291a568c42d18ee 0x13942b44a479382))) (q (q (w 0x3cc13d84230842 0x43c124810889cb 0x2b5e149876c8493 0x1fea209c6190825) (w 0x17c1b94add83ce 0x1cfc0b3801a95cb 0x2bbe3db88170fa2 0x57e3ca815f0ef1)) (q (w 0x12b42a1841312d1 0x872209c0850646 0x1d22100c201014a 0x23c210ec7990866) (w 0x216a10fc893043e 0x11a418344338526 0x216e4e38020860f 0x1372449c57f14ed)))))) (q (q (q (q (w 0x14ba26ec1c70386 0x25ec4d3452f8aaa 0x296c4bd496985aa 0x222c12381dc934f) (w 0x18a6668863f0c52 0x12be1ea84af1511 0x334252dc48119cd 0xa9e0de8a6b054e)) (q (w 0x86253bc42d0e01 0x172a0ebcce903ae 0x18d4465421987be 0x29ac31445cb8956) (w 0x153456d8ab68c53 0x14b444d8534956f 0x1cfc0b387948a5b 0x14d626788c482cf))) (q (q (w 0xf2444dc1230835 0x7d40e4832a95b7 0x6a0e4c4c506a6 0x1e45484af580ea) (w 0x1fe445987609523 0x31bc3f747618f2e 0x131c26087ff1036 0x131e21682528983)) (q (w 0x1cfe39f80750f29 0x1e5e3f98a111059 0x329c225888910ad 0x5fc05f85e28fdf) (w 0x8ba05fc10f021a 0x1dbe003876f0c7e 0x20343cd81230b51 0x24ca3f9ccf11ace)))) (q (w 0x29cc3f947f98666 0x88428b81a30552 0x1fce45387f29037 0x88440d857904a2) (w 0x4a3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,130869909619354619324129294),(16,1094496220117393614),(17,136354878144646),(19,127001244287006),(22,14429577351),(23,116009685147786),(24,344102),(28,761196308224704647),(29,616558220048960803032609734791),(32,1753174),(34,128103306305670),(35,15436136569),(36,9298275991627162337311),(38,145657469730896576173971670838614411132946),(40,8523382168583599734931),(42,66498963705985443386523794),(59,1504258906229694481),(71,139104932995150),(72,109412029908202684592807978),(75,29058482190),(79,71334740848004539675189385),(80,131957099724843),(88,136904701452441),(89,1139543210836074669),(94,986374640459890721),(95,75262421479058247246815368),(98,119860391796882),(100,8486497689285240144072),(104,1982578),(108,9187573052624592257192),(111,136355549855878),(116,1876001),(130,104580717400684026562592794),(139,34760307072599182939512861),(140,10469728283),(151,76170444013849974603464852),(152,1040449725449969862),(154,517972787932512298),(155,1010270902270517682980094640147),(156,8744783628215493673102),(158,62871116281940435107168392),(160,4612194984015327363104),(165,66497856824778177679360139),(167,76473745663681218024734920),(168,1414189112973738015),(170,1288047087694594070),(171,1288047087694594062),(172,62870636653080970997645448),(173,1288046537603203086),(175,131951865233441),(178,50033617788953),(179,131951059927073),(182,193528878202912),(183,508963937866530830),(184,1139543210903052318),(185,1139547611097325646),(186,8634058124470709272609),(188,10201727009),(195,80273610948643),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,34458333921652155225669666),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194620672491619),(218,76473450479740094760231119),(219,1324114368224616454),(222,139104530219189),(224,126455112851590),(228,2211005499581924213504224828604426),(229,13429788193594314154028),(230,136904701657257),(231,2332724718724998253256490438705158),(232,420),(234,50583642456090),(235,9335137998013805723792),(238,76473745663674068514472104),(246,11544125578),(249,13430670897469796474912),(253,1288079526508888095),(254,130304208887976),(256,72543223819644666194804872),(258,119860592492571),(260,1058466322915647630),(268,1094495120403849351),(269,72543223797119520225738892),(270,1116976276444995614),(271,1040449725382910150),(275,1378164161628233746),(279,133052988022930),(285,1819518574713471015),(287,9187564045424129581225),(292,815239503753166984),(293,9298280542513911357651),(296,188590347013637418550338771380770512860396428299813004),(297,1540279456911474758),(298,1010265462141132818458998226976),(300,9335174029561348718773),(312,297135834677144667480610062360),(314,13356005721448725045327),(322,172630506700850),(332,12415631391),(333,1139544860908748956),(335,136349642858526),(336,11807051246232075632672),(339,9335174031210079551644),(341,876558),(342,7584153680),(344,1855551773738754108),(345,14430052487),(355,14499591248083033849922),(358,193520221224992),(360,1062978718233100426),(361,1139531116678127770),(364,1121530463741853896),(367,1085487920612253835),(368,71032804604059206840533146),(369,12027664488512367419398),(370,12027736546106405347334),(376,127555697836062),(387,30226503095043413757911069),(394,8892123369431062618246),(396,307042983687456028022492430370),(398,1094443435034927118),(400,614091105900292572028834799814),(405,12175256455500821782538),(406,12175328513094859710474),(407,1558296054712647754),(418,193520221159456),(420,599233709292125307270466224332),(428,815239504021627016),(439,193520221225040),(440,517972787932479526),(443,9187573050424696651975),(445,57496048109911269118111202800784588822),(446,9150512868059980759071),(447,1504246261309063182),(448,1504246261309030414),(449,1504245711217672206),(450,76171514204273412019036360),(451,16712081577),(459,74962330121229603585056975),(464,136349643120727),(467,8929282597998270988423),(478,481935193277063182),(479,131955691233424),(486,133605361377427),(487,14430101639),(488,12470512453668838203410),(491,9335169527061703123170),(499,73148498570860252624437448),(506,8892357580805170086086),(507,599232500292500697545736077446),(508,1085494517279621265),(510,76473450448211049077776560),(517,12618090910408166268998),(521,3948013107173992423450),(522,1540279456911376406),(523,1540279456911474710),(524,1540278906820018198),(525,1558295504352788506),(532,8560329705974331482318),(536,4192710258614144095408718211193115768867061794),(537,19260506141),(543,2434136767347830231678982132613144),(545,409875396994261017),(546,1085496716705276043),(547,1855549574514081824),(548,1139543212648112304),(549,16643981345),(550,17594266599438),(551,995415928602190022),(552,8892393622246639878282),(553,1085481323207401670),(554,32988167667738),(566,136353804386393),(567,1414268831929294898),(569,1135020366264770638),(573,9335169527061702992077),(579,252219173399347214),(581,68727262109756),(582,9298276039463032750258),(583,1080992561818869790),(584,3394561215127013769238),(585,1022601344229814078840305811543),(586,7932820613957418115208),(587,1288079523354763281),(588,12322888959833657655327),(589,8296213655892576140887563882840074),(590,43432857034774),(592,1139544310817661106),(593,72846193315469501341966475),(595,563016481593032760),(596,66528238829624),(597,432),(598,416),(599,8966135551550423122054),(602,194621209395299),(603,16242262243),(605,15705358563),(606,16242229475),(607,133605092925590),(608,1666464917665529957),(611,1540297598853333062),(612,60755311652693745165607057),(614,1139531116342100001),(615,76473450479740094089068732),(617,133605831139475),(618,1090001416650145997),(619,626472622171585122908306514120),(620,1378164162232213522),(622,1612345298024603689),(626,1121524415823798425),(634,9335169515515353694236),(636,16175112400),(637,968375085693083784),(640,74962367019223544285446278),(641,297137347494716231541116469282),(642,7302553858654636807934968194465862),(651,1080992019110232232),(652,1117020816129196200),(653,1117024664621220008),(655,133605830647955),(661,1135043460169924701),(662,8670987639217533353998),(663,1139539913509404845),(666,76473450479742294387392700),(671,127558852731081),(673,428),(674,64987437370481044064665735),(675,277331515939561726010775109666),(676,307042076882487431396084695084),(677,2515296122368783587791313867784198),(680,1085496716772851885),(683,1058458625931321514),(686,1121528812594897041),(688,127558851551271),(689,8412701700842472407194),(690,1135039063399170220),(692,1121512318041374870),(696,1085494517682217105),(697,130307833077937),(699,9335169526511208628397),(702,8892393620597372199057),(704,424),(706,7708172341677995272725498113187871),(709,63779392602162),(710,63228495937586),(713,8966171583096624423118),(723,9298240006262598221958),(724,3355787290),(725,4427745561524495081490),(726,50033080926239),(727,921139219441970303187357696050),(730,1121529914053157045),(733,623997044324487271618285527244),(736,136903493353653),(737,9335156008563756302517),(738,9335169527061702738093),(739,9150688575523980214422),(740,66496823744058005491163275),(741,17594266656782),(743,569517102945257196904988704902),(746,133605831172243),(747,8966153565948933161160),(749,9187559539075186098344),(752,1139547611231748280),(757,413),(758,1080983771161509969),(761,4612172457768705671194),(768,17594266632214),(769,1139544861982818365),(770,1504253408134668358),(771,14351864145614343323654),(772,8486466158039661658246),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,563012083009585184),(780,3514655),(781,3547451),(782,9187564043219535364128),(784,3514641),(785,14462634676551925514246),(787,9187293788211378331784),(788,139104933011676),(789,3383583),(790,118210990121095),(793,74957828291418468139728920),(794,3547423),(795,481935190055444494),(796,119989577202300456515420185),(797,3187015),(798,1711436585662898236),(799,139104933011640),(800,3219805),(803,78617229123606),(804,32988167667726),(805,1094498968963571890),(806,131955220938833),(807,1558296054712647711),(808,1085494515131949201),(809,34458075442046894512341010),(811,8670996659618042208395),(812,9150548929847785488473),(813,3383611),(814,4026941466),(815,127008023109782),(816,190221619183645),(817,14020088512500852293692),(818,80273610948675),(821,846849518089030855946956030024),(822,1121528812259319953),(824,3547457),(825,15052993573043837698114),(826,3252597),(827,9187577559522016379086),(828,14942313105852063088706),(829,15052993570294320398402),(830,3318091),(833,3187019),(835,80273610948709),(836,15052948530999511834634),(837,29),(839,990912328638890130),(840,3514703),(842,1277985),(845,12507189738243388162054),(846,7564079388915934544008),(847,4219253764885110406635521900691482),(848,3449175),(849,1139547609620979900),(850,3514711),(851,14630469665),(852,3383643),(853,1292583126337929242),(854,3514715),(856,80273610948638),(857,2515266406971510306941989988876316),(859,1035908187906162790),(861,827016490278240978391219650574),(862,5132014178744612506526785484234889),(863,194071386456144),(864,1121506818402713735),(868,7416298266895443984529),(869,3449191),(870,3481959),(871,1058466322848489614),(873,9335043359741414146080),(874,136905372786841),(875,3383659),(876,3416427),(877,1135044011537268957),(878,3481963),(882,15704342561),(884,1080944184179867760),(886,6789122481387425939603),(887,68727060914256),(888,563012083009781840),(891,203417369329699),(892,3416435),(893,3449203),(895,1116972981198831736),(896,5906235424),(898,1053922586415644778),(900,4464634540574997348384),(901,129208119345182),(902,391851652568793113),(903,103367400792108542871592982),(905,8389017642),(906,347),(907,136902688170168),(908,138553095594014),(910,226507515756569),(911,101716705247376),(912,63779392733266),(913,262173),(914,544999334170386520),(915,68727262249052),(916,6174736416),(917,13825064993),(920,10552519480644684996622),(922,2914918868503589281814),(925,1035945575932190859),(927,131951059927055),(928,84122774093910),(931,563016481593065532),(934,684627416971264024),(937,1026919682631098536),(940,508963938403745824),(941,1139543761397112978),(944,10552627598929632837658),(951,9335173998771331866759),(952,131955220422686),(957,1040445322906624081),(961,15436406921),(967,7181140018),(971,106394622747093496196890656),(974,626472924476817994562544238760),(976,927821796849270862),(977,76473745663672971553325268),(978,14315123807345938333762),(980,981864992377716826),(981,175925618802717),(982,414381199335882783),(984,1139539912234213546),(986,13208337187768711700553),(988,626472622171585122908642083016),(989,1504245711217672223),(990,50032946708506),(992,172631714578458),(994,1135006073687965820),(1001,9187415407942648045712),(1004,76170370343943075518709792),(1007,544997683292143648),(1011,8080367507011749019670),(1014,262471398731836522570574807046),(1015,1117024664418910241),(1016,62128313196576),(1017,1135035763588726834),(1018,1135026962529230864),(1020,1058470171139219594),(1021,4026875930),(1022,1135024762164027481),(1024,106394622792125097779626016),(1028,13577938677313427013662),(1032,1139543212648317117),(1034,8892312527214696603738),(1036,1139531116342124698),(1038,1103514964244193426),(1040,2515318406800869481699317691990048),(1042,91284451972476833789902862),(1045,14905419605058112520226),(1049,9187568539678109270162),(1055,1062978718434410635),(1058,133605361377478),(1059,13429788191944845393964),(1060,1504264403250921542),(1061,55616380669045303061651592),(1062,196819561537571),(1063,113813011112078),(1064,189168778616193038),(1065,14430126151),(1066,936862535235281035),(1067,15435874337),(1068,75264524660114467851730974),(1069,8966113033551817031834),(1070,80273610948641),(1071,1288079523354763286),(1072,1288165847500521494),(1073,1058459725644046478),(1074,29058596896),(1075,19260702752),(1076,3449209),(1077,1094503917638443206),(1078,3383599),(1079,193519952723999),(1080,13872496542763753201752),(1081,3246987262537337356310),(1082,544997684231733304),(1083,563013732679901276),(1084,50029926801430),(1085,10552519480644684996630),(1086,66527433523256),(1087,10552519474047615229974),(1088,10552519508132475691030),(1089,37783396492987540009615392),(1090,131951059673118),(1091,458784),(1092,66528037625936),(1093,2040037),(1094,48384350666774),(1095,1058466873409683663),(1096,1441290434659532832),(1097,1135044011469906035),(1098,50029926801422),(1099,1026937277300465809),(1100,8412670174545636294795),(1101,1558295504352788511),(1102,2515288693821595256373964144181282),(1103,15052993573043099418649),(1104,2482463),(1105,131951865233469),(1106,48383880790048),(1107,1179681),(1108,792711609139134497),(1109,626470506330030860124707995828),(1110,14430150803),(1111,136903225057464),(1112,20267753486),(1113,1288077324264357913),(1114,1139547611097522389),(1115,21475860536),(1116,9298276039463032791218),(1117,118211527385238),(1118,72846267160992591470190726),(1119,226506979254304),(1120,9187564041576040202424),(1121,491576),(1122,1139543212648366288),(1123,1139547611231568050),(1124,1504246261309030431),(1125,1288047087694618638),(1126,136905574195401),(1127,1135026958233763870),(1128,1585335794418778144),(1129,3514721),(1130,1012654900665982928595003195398),(1131,68725584298016),(1132,3481935),(1133,129206643695786),(1134,7261726632732959085979889155498082),(1135,73148535450834849361936523),(1136,2892123),(1137,189168778616160270),(1138,3416379),(1139,157783945461786),(1140,6789217058629136621704),(1141,614088687900872197106937569428),(1142,1134987379708313724),(1143,1135039063399309484),(1144,1040449725382910154),(1145,1288047087694594065),(1146,23689920544),(1147,3481903),(1148,117657945956491),(1149,995409880751382663),(1150,3246987262537337356302),(1151,2028471242300489109506482273075206),(1152,1292581477406097430),(1153,76473524235186243129000075),(1154,3088727),(1155,968388282986668167),(1156,3547439),(1157,1139536064883155144),(1158,3416445),(1159,16980418748),(1160,166030081343529),(1161,1139543212446843085),(1162,1139547611231699122),(1163,1094504467595583658),(1164,184174372323360),(1165,3416411),(1166,968388282987126926),(1167,139104933011688),(1168,297137347494756763937762803746),(1169,1139543210634641553),(1170,936862535235461264),(1171,60149335690997480485543961),(1172,990912328639307915),(1173,8486484121853924925523),(1174,16912711741),(1175,16712007833),(1176,1121528813870252205),(1177,129207784521866),(1178,1040455773166624934),(1179,1053905541636317214),(1180,1121528264047386777),(1181,747746615026375407593951936546),(1182,172626681258013),(1183,7711644334306893152404),(1184,8412701699742960402574),(1185,270233571908861969),(1186,66526628208720),(1187,113813212414094),(1188,287),(1189,126454307012635),(1190,16711983288),(1191,3481969),(1192,1085494517682479240),(1193,129206173802669),(1194,255045873673483131460744527882),(1195,62871780292669494613074056),(1196,1040445877024571527),(1197,133055739748507),(1198,1040449725315760270),(1199,381),(1200,9187568547372878684306),(1201,1139544312226996437),(1202,7674750867052342616200),(1203,7181058074),(1204,75264524628591471295561904),(1205,139104060407869),(1206,463919145969901590),(1207,1135043453391888414),(1208,166033436753934),(1209,125908511481958),(1210,29922832695026112912244742),(1211,936862532081139847),(1212,517964540790104090),(1213,1085492868750647503),(1214,15827824379233628250182),(1215,12765628834200420999199),(1216,1558296054712582175),(1217,129207784136843),(1218,1058466322848465038),(1219,129207784038539),(1220,12765664862997775466522),(1221,1139543212648317098),(1222,1058460275534078091),(1223,24181431311140196295327758),(1224,1121528813937361065),(1225,139104597278781),(1226,172630640795674),(1227,1139544862318485724),(1228,981897982156300435),(1229,9335079442422691348680),(1230,508966138500431886),(1231,8929210537655118545042),(1232,111834973357709642949214290),(1233,21139783712),(1234,139104060407989),(1235,75264598474123358187954383),(1236,486447588594647066),(1237,1103514963975757970),(1238,1085481323139809415),(1239,344403642784541989143871934271339628847118),(1240,1139543211641249949),(1241,3758301201),(1242,1085497268072218825),(1243,1121528813870399654),(1244,9298253519815091027982),(1245,1612416766616289350),(1246,1932092074401251350),(1247,1058466323049865370),(1248,343),(1249,14020088508102268911676),(1250,13208990287230585815110),(1251,1094495120404332698),(1252,20268245034),(1253,114363102093451),(1254,1085485721589465289),(1255,199018785882147),(1256,120410617782426),(1257,9150670557827942711496),(1258,968389382498336903),(1259,335),(1260,1049465171377447046),(1261,13872496542762007986201),(1262,1085497266461343889),(1263,1035942277397414055),(1264,5903647235703502340231),(1265,28521611278),(1266,1094501717474140307),(1267,114363102224523),(1268,1085494517749383337),(1269,932353984919879819),(1270,1657386792527913033),(1271,133605361377430),(1272,66496823744058005826723980),(1273,9335142492817743012045),(1274,1058466322915647686),(1275,58830449360938),(1276,1121528814205788361),(1277,10551929440923711389721),(1278,124807925784691),(1279,2028466291749516060052333485178886),(1280,1585333595462623264),(1281,1585329197415661585),(1282,1585329197147611168),(1283,481935743771099215),(1284,68725584314442),(1285,127007620407462),(1286,1099011915513651410),(1287,8634067138824709456076),(1288,1585333595127021600),(1289,118211795427475),(1290,73752592532275843088703636),(1291,9187564043223025680528),(1292,129207784546474),(1293,1121528813870252208),(1294,8389492828),(1295,17594266632206),(1296,1040449725517127830),(1297,119857170497679),(1298,1139539913509396685),(1299,1139539913509298381),(1300,175925618794525),(1301,14430126259),(1302,132506655146153),(1303,995409880751382726),(1304,126455716831366),(1305,1080965626938466416),(1306,1080982118203474032),(1307,1080983764852793371),(1308,68725584363552),(1309,1630371792169033826),(1310,7181451338),(1311,14430126215),(1312,136905574121625),(1313,114363102478471),(1314,16712106137),(1315,517963990832963606),(1316,202326045237327),(1317,8486466158589753508040),(1318,1139544862318485692),(1319,202317723697231),(1320,1139540462124204220),(1321,1026938926769209479),(1322,139104932995279),(1323,2515308503280075497729613917339700),(1324,13208413754460270772294),(1325,1139544310683238557),(1326,127008761127081),(1327,1085481323139833991),(1328,136905506963637),(1329,84122774093854),(1330,127008761307271),(1331,136905574195431),(1332,856711332602670283501880361034),(1333,1139547611231649965),(1334,1085497268072161425),(1335,106394770266968804477763616),(1336,12765628834200420605963),(1337,990895282450432033),(1338,8671005660219488985293),(1339,66526292607008),(1340,12618090908207934595091),(1341,1139547611030405333),(1342,3506207),(1343,9150666037728257966112),(1344,12322934004626561294410),(1345,127008023134415),(1346,1121528814205984976),(1347,8486488679886492393677),(1348,133605831123122),(1349,7600707099806568538138),(1350,8634058125577939419334),(1351,9335151511563212128460),(1352,1012661248707141040212998742022),(1353,156547503123609431374476603121202731696160),(1354,1121529914053157077),(1355,563012082808258592),(1356,1135026966689980494),(1357,131955220676623),(1358,72846488431799447536992288),(1359,64987511238522682488291475),(1360,299615947582526591968462864402),(1361,76473450461721297466007696),(1362,206716307021912),(1363,114852565067372739238002739),(1364,1139544311152943261),(1365,12618036865563303231567),(1366,1058470170803470504),(1367,8412701699742826209419),(1368,76171292834334579537576138),(1369,13825605647),(1370,12322934004626561294350),(1371,76473450479738995382894798),(1372,103372308125965243355119638),(1373,517249969260297448407461202620828797698114),(1374,136904432885932),(1375,13577366650333239771215),(1376,2068998919981883390543564107759622),(1377,16712106135),(1378,626472924366164552817562976456),(1379,76473745632148873740386504),(1380,9187537021628550037684),(1381,16711614581),(1382,14020966784797604806688),(1383,9187573052624927801524),(1384,1094495115034959961),(1385,508963937866678304),(1386,1139543212648267957),(1387,113260167282749),(1388,10470252679),(1389,12765664862997775466527),(1390,7181139994),(1391,1139536064882999453),(1392,9335115476166841434269),(1393,166030349656078),(1394,71334740861516985543000203),(1395,1089990971021230278),(1396,1089998118048161993),(1397,1085494518957547718),(1398,1085494518957662409),(1399,15975961310915394265102),(1400,1121523315976626377),(1401,132506990485703),(1402,130869909619354619324129297),(1403,623996742166823858302160109778),(1404,1094504467595583690),(1405,175929980952608),(1406,1139544311555875029),(1407,127558852591785),(1408,14430027929),(1411,1085496717980950733),(1415,1085494518219423945),(1417,16980582581),(1418,127008761258150),(1419,1135043461982617789),(1420,73450951463264434129682638),(1421,127008022642823),(1422,9335137998014275797193),(1424,63475173277808086433841299),(1425,8929215044004330766538),(1427,262473514573395310948597170186),(1428,1053941280395296874),(1434,120960977158219),(1436,1026942225773822109),(1440,1666395641519685651),(1441,127008023060630),(1443,1121529914053189863),(1444,1085496718383489169),(1446,1085496717980852429),(1447,1085492868750647441),(1448,1121523315976560841),(1449,15503908999),(1450,113260167282715),(1451,26599578125296231761788953),(1452,131951865233435),(1453,76171514204273961842016477),(1454,1585329197416046624),(1455,1139539913106604205),(1456,117269494108167540872331289),(1457,175930249510944),(1458,1094495670428213395),(1459,21475860512),(1460,136905372786914),(1461,101166211055667),(1462,139104932921525),(1464,1139547611097038878),(1466,1139539913106366621),(1467,16711999657),(1468,761196308224721041),(1470,16712097973),(1472,76473745663678469782593736),(1474,130306826453197),(1479,1044962122311327951),(1481,8929215044004330725581),(1482,13208386729564038815782),(1483,8670996655768945770638),(1484,1135020365459718225),(1490,8412701696994047139994),(1492,1089990971021189321),(1494,1058470171206344843),(1498,517249969341432039186687935647780430217282),(1499,9150666051479267508390),(1501,16309215379),(1502,1121529913046376658),(1503,1058460275534569670),(1504,623997044324487280414646984908),(1505,133605092409491),(1506,1121529913046425813),(1507,136905372786872),(1511,626466576730762747728709083290),(1512,1666430276136091730),(1515,9187564043226314367183),(1516,1035941169831927838),(1517,1630361895557480459),(1518,127558852591751),(1519,127558852665479),(1521,72845455256526777952116878),(1522,98967590600734),(1524,1040445323644903559),(1527,136905574113449),(1528,123616354679158742481960994),(1530,7859033637662579933320),(1531,9298276032309361516649),(1532,129758144512172),(1533,118211594543305),(1534,1026919682966642856),(1538,29058629664),(1542,1094503917571096746),(1544,15089733908563597942790),(1546,175925417476121),(1548,76472675437228434505547921),(1550,262466865186225991416331493382),(1551,120960977551507),(1552,8523413693231168536710),(1553,8117414157133615882380),(1555,139102986313901),(1557,309515236398254127625273671714),(1559,626467483757186866425871523994),(1560,1094503917571063974),(1561,1094503917638443174),(1562,9335079442422691332250),(1563,995415378779332754),(1566,1117012564556595289),(1568,14631002247),(1569,12322906976431257542726),(1571,1139547611231781052),(1574,6174670880),(1577,990912328102027403),(1578,932325396946477086),(1580,1657391190910009447),(1581,1085466478122246174),(1583,12064621012759039246370),(1584,72845418363038630533013646),(1585,1139544860908757149),(1586,1116991675178483832),(1587,8671005660219421343883),(1588,199018853261410),(1590,74961481197161656525832312),(1592,124806650757288),(1593,1026919682631073959),(1595,133605361377415),(1598,118207633670168),(1602,66498483964537087903039633),(1603,927840490828922958),(1604,119857236664347),(1609,481935190055444497),(1611,1085481323140030609),(1612,8671005660219421368459),(1613,50180385245267462592221979176201240582),(1614,911233885738926308899611574316),(1615,5111707026057354508643886771110033),(1619,16107044897),(1620,1360248722520621096),(1621,114363102445583),(1623,1058466322915647503),(1624,4787193425973211725245748555784332),(1625,747746615026352885197634338850),(1626,1040445877024596103),(1627,1914089222441812010),(1628,1058466873409659027),(1629,1094495670428688586),(1630,1058466322915647623),(1632,14351864145615215878150),(1635,66196547657538609962229900),(1636,1085496716705767594),(1637,8966135553199758000274),(1638,491552),(1639,1139543212648267893),(1640,1139547611231649980),(1642,355817358729936927),(1643,55617266144289887205113992),(1644,2028404384168011861222356397809670),(1648,76472675473257231524511897),(1649,14942159955973921456143),(1652,1139543212648169648),(1656,1024032),(1657,8080601732130087682126),(1658,1024031),(1660,9187573048775831814344),(1661,139104060121269),(1664,1515552),(1665,136355146301483),(1666,7416419864085382987921),(1667,1548320),(1668,1139544312159985845),(1671,10470162465),(1674,1053967118582825098),(1675,136905506594969),(1676,13208332681419566997542),(1678,7859141725703172726934),(1680,1139540462795194525),(1682,539769061058762446553242501160),(1684,515043810768819082324989821067),(1691,73450656238788712510881960),(1692,10552672637123050078222),(1695,1245217),(1697,981883686357368922),(1700,1094503917571096749),(1701,1135043455740772441),(1703,1135024764043100249),(1705,1058470171944542346),(1707,1139543212648317100),(1708,8671005666816961405067),(1709,623995230898868868974619549850),(1710,1135026961186545691),(1712,124808999395466),(1713,8117553796212875042955),(1714,9039994594235728453839),(1715,138554169589803),(1721,127008761061545),(1722,8670987639219748421766),(1723,7859263336086982803592),(1724,1080981568514555993),(1726,1080972771884908625),(1728,166041959514126),(1729,1117024663345430617),(1730,481935193209569311),(1731,14698602643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94240dcaf50955 0xd8c1af83651882 0x1fca128c2c90662 0x9445218457075e) (w 0x15a42c88a650ff2 0x1411485e70bc6 0x98c3b7894d0442 0x178a128c27b01de)) (q (w 0x1c128822f048a 0x94613d80ef04c6 0xea469c8cf50e5d 0x26e42a182ad0c32) (w 0x2fc22d807102ba 0x144401d838f021e 0xb541758313062e 0x13c4122822f0b66))) (q (q (w 0x9442f385e30ad2 0x98c3b7894d000e 0x23ea01dc27b01de 0x4ec08740bf86ce) (w 0xb5424483170d82 0x178c202827b01de 0x1dbc01d80bf0bce 0x9ec0778263129a)) (q (w 0x178c20482d48077 0x251c445810d115e 0xac13d80ef13be 0x9401981b9037e) (w 0x22cc3af403b8076 0x6a09dc795146e 0x1d2433d86011522 0x22fc3ab874b0e9e)))) (q (q (q (w 0x109c2158d79085e 0x98a0dcc5eb0956 0x334401982458eb6 0x1ca41c98461071e) (w 0x19ca128c0070e02 0x1d2c3a787491822 0x10bc0dc88bf0eae 0x9420dcc5eb1af2)) (q (w 0x946380839312ee 0x3344014802b0489 0x6e4394846104a2 0x1040038013051a) (w 0x33045b041b98076 0x1e6c3b287d713f6 0xa540dc88230f86 0x221c66682910472))) (q (q (w 0x186401d80410026 0x2f7a0dccd010a86 0x16cc2cd42458a0e 0x97c4a382d507b2) (w 0x132c28682f70052 0x2d5c3af425197be 0x251c67c425f8f2a 0xbdc5ef84cb0a1a)) (q (w 0x2b4c6bc825e86c7 0xec69f826304ca 0x115c1c981130b2a 0x2fc1988a4308ba) (w 0xd8c10c804119f2 0x9142868a6504a2 0x2f7c0df84cb09e2 0x9940708486817f))))) (q (q (q (q (w 0x29143ca875f02ce 0x1044d582ad0bc6 0xe4c03884f1000e 0x223c045824513ea) (w 0x26141708ad91672 0x2f7c265850d05ee 0x2c6c53280bf096e 0x2fc25b89850052)) (q (w 0x2c6a05fca6505ee 0x59e53280051ac2 0x15bc37988d314dd 0x34fc0208bdf09e2) (w 0x86605f81670076 0x1e546bc8a3704bd 0x18fc69f821904a3 0x2fc0b3803b0082))) (q (q (w 0x9945694219848a 0x34fc5ef84f10432 0x164413142198076 0x6fc4ac85e30052) (w 0x1dec10c425f94ca 0x1c4045882486c7 0x199c315886d06c6 0xe4c12f8265056e)) (q (w 0xbdc0df8c310432 0x86605f803b1a7e 0x1d7c40381650f29 0x59c020803b0432) (w 0x1020b2c245017e 0x2daa10cc2ad04a2 0x1d840aa85af01b6 0x2b846ae42518b9a)))) (q (q (q (w 0x18e2128c2511912 0x19d412887490f02 0x14dc1ab88470dc6 0x2d9c2b584c10522) (w 0x186433886eb0df2 0x221c680828d0472 0x150c25585eb095a 0x12c4265850d199a)) (q (w 0x86453284b70a3a 0x6fc0b2803b1a7e 0x2f7c27880bf02ce 0x3844804219848a) (w 0x1e543af813b0792 0x8646bc8839100e 0x59c02081650076 0x27ea05fc245017e))) (q (q (w 0x4ee3b2879b1aba 0x25820b2c0750e89 0xa438f82630c7e 0x26b452f87d3124a) (w 0xb544b482eb0a22 0x2a1c27c80070b76 0x59e05f8a43067a 0x21046b38135106d)) (q (w 0xec69f8cf1105e 0x2fc521833d0636 0x59c25d8bc514aa 0x2fe05f8a43067a) (w 0x20343cd84430ec9 0x2fc52a8cf102cf 0xf3c020803b1a7e 0x23c6788d4e817f)))))) (q (q (q (q (q (w 0xec69f870106ea 0x2fe05f8393079e 0x2fe05f83cf0371 0xee05f803b1a7d) (w 0x225a05fc27319ad 0x6e603680a517ea 0x2fc0dc8b790011 0x22c01b869501d2)) (q (w 0x6e6077815d114e 0xb4210cc97b0641 0x3dc4ea424592a6 0x6e60dc8d3e81ef) (w 0x9461a089e70a65 0x97e06380c3137d 0x23c402d813105c1 0x4c619e895d05e6))) (q (q (w 0xcd403589e700cd 0x1c02033c0891396 0x76c28d406b8fbe 0x10b443a42d1862e) (w 0x1e6c378879485c3 0xc8630b8794862f 0xd8e6398c71136d 0x87a1b2c94705a9)) (q (w 0x15440f6421f85e6 0x10261d68cc90666 0x175a213c5131321 0x33c4476442f8596) (w 0xbcc4b983648887 0xd96470832e85e7 0xbca243c6610eed 0x332a179ca8307aa)))) (q (q (q (w 0x1afc1a244cb8452 0x11ac1e18a0689f3 0x11ae60a8cd88787 0x221a289c6571aa5) (w 0xd7404c456984d6 0x313438080ff113e 0x229204cc5430c42 0x3fe0bd826f087a)) (q (w 0x47430080b70835 0xdfa0bdc5430d5a 0x116c18d84611232 0x5b422b435d88be) (w 0x263c315831b0d72 0x5b61ae811302ae 0x2ce0eb80b30b89 0x133a0ebc3571139))) (q (q (w 0x38c1bd435d8892 0x10441c0437b8796 0x10f623086d28797 0xf2e3f8839d0795) (w 0x112649885070851 0x33a22cac8d5113d 0xba4229435d86ba 0xb242ac89d288a7)) (q (w 0x56e091815a8b77 0x342251c2cb0945 0x11943d245d79862 0x192c068461788c6) (w 0x16762ce80d08c43 0x1464165830f0431 0x1e2c08c81048a33 0x46658c80d0820b))))) (q (q (q (q (w 0x56a31cc8c701a1 0x2f0c068415b810a 0x228c0af8ccc8c97 0x7543888aa68caf) (w 0xd8a0eac5eb0cba 0x44233ac9310b6a 0x446168851b03b2 0x1bac27e839b0add)) (q (w 0x21450f41d98bd6 0x146e67887ea8737 0x9f42e046bf8736 0x1b0645b879a8b83) (w 0x1e6c39781770641 0x168439041778e92 0x48c3e046e38792 0x484192841a8de3))) (q (q (w 0xdee08e837a864b 0x1bce19f8b391ac5 0x298238fc91701a1 0xf7c06847498972) (w 0x8be2bf822e87bf 0x342114c22901a1 0x16e4068422b8456 0x16662cc80d08b73)) (q (w 0x3422cbc59701a1 0x12e4068459b8b36 0x12de2bf84b68973 0x3422c8c59101a1) (w 0x15fc1f6458f8b1e 0x16c62d880d087db 0x3422dbc5b701a1 0xf6406843d587aa)))) (q (q (q (w 0xf761ee80d087b3 0x3421f5c57f07d5 0xf8c06843e587ca 0x16ce2d980d087c7) (w 0x342116c22d01a1 0x15fc25e474b938e 0x1d3e57b80d0897b 0x3423abc57f15cd)) (q (w 0x2bf4068475b952a 0x1dbe43580d08ec3 0x3423bdca8901a1 0x15fc5ad47c192c6) (w 0x1f7e5a380d08fa7 0x2ba23f9caf901a1 0x211406848258afe 0xd262bf83489073))) (q (q (w 0x342420c57f1645 0x2df406848459776 0x21ae2bf8ba8908f 0x34243acb6501a1) (w 0x15fc36d488b9562 0x22762bf895a8db7 0x342452c8b901a1 0x123406848b7922a)) (q (w 0x22e663b80d0891b 0x1712463c90301a1 0x311c06845c58afe 0x17862f080d091ab) (w 0x342470cb8101a1 0x334406848fb93de 0x18fe31f80d09203 0x342481cd0901a1))))))) (q (q (q (q (q (q (w 0x298406841bd837a 0x245e66580d0922b 0x34248ccc0d01a1 0x15fc1cb49259a92) (w 0x171e2bf85c6872f 0x35924a3ca0d01a1 0x356c068494d8afe 0x134e26980d092a7)) (q (w 0x3422eac5d501a1 0x15fc1eb44a18942 0x13562bf84d487af 0x34223dc57f08f5) (w 0x15fc1fb45018a02 0xe9e2bf83a687ef 0x3421e6c3cd01a1 0x84068451f8a3e))) (q (q (w 0x164e2c980d08043 0xe124adccbb01a1 0x15fc12543858afe 0x258669b80d08497) (w 0x3421f3c57f07cd 0x247c06847a38f46 0x53e0a780d0923f 0x2e4a4b1cc3301a1)) (q (w 0x16d406849698afe 0x20ce2bf88328b6b 0x237a4b9c57f13e5 0x15fc40e48df8afe) (w 0x25de4f280d0903b 0x3421bbc37701a1 0x15fc4cf498f977a 0x267e53580d09323)))) (q (q (q (w 0x3420eec1dd01a1 0x2b3c068485b90b6 0x26e655480d09357 0x3423cec79d01a1) (w 0x269c06849c795a2 0xc7618e80d0934f 0x34206cc0d901a1 0x132c06849d594b6)) (q (w 0x2ce2bf80b28997 0x342260c57f0981 0x18a406842f385e6 0x12be25780d08aff) (w 0x34225fc4bf01a1 0x10bc06842a7854e 0x18a633a80d0885f 0x34233acd1701a1))) (q (q (w 0xa4415a40d18e92 0x277e27285e68e93 0x52a4f2c27b1272 0x15642e1414b80c2) (w 0x170e0d685ff0bfa 0x279e2c084b3196d 0xc24f7c42d1015 0x12ec48a49f38362)) (q (w 0x24dc63449fb8b6a 0x162a506c7910f26 0x186c1118285047a 0x4cc0a4423d8956) (w 0x13cc5ca41339846 0x15b4490856a850b 0x287e23087289243 0x262252dcd070bfd))))) (q (q (q (q (w 0x181c0908157009e 0x1c0439483030c2e 0x186452380e301ca 0x42a090c5430d5a) (w 0x7fc1544407880e 0x29ae089860094c3 0x1ca41d285d31769 0x17ac3888c4d0e4e)) (q (w 0xc240e38c2a8ba7 0x22fc2b585d30ada 0x17ac3758ccd110e 0x23540ff83fc8ba7) (w 0xff62ad81ab133e 0x15f2393c3931289 0x34042f343b98772 0xee628883b88afb))) (q (q (w 0x6ac1dc8adf1361 0x2bcc5754a6f8ab6 0x2a46132863e9513 0xfc0ae8cfb11d1) (w 0xf24115859a91d3 0x15342fa81750782 0x11fc353846111d2 0x2b7c01f84950082)) (q (w 0x34fc0ae88a701d2 0x146404d857a82eb 0x254406181430c12 0xd2c00786270492) (w 0x1c2a6855b0bee 0x12045a7847f0016 0x120c01f849501a6 0x3a04dcadf192e)))) (q (q (q (w 0x27e410a88eb19f6 0x26c53689dd0aea 0x2d3c56f815d192e 0x34c24088a701d2) (w 0x2b204dc1751a7e 0x15ea061c21500da 0x30c00782170a2a 0x2b7c5a7803f0136)) (q (w 0x57445380e91a7e 0x24a04dc6950902 0x4fc0348c5513c2 0x316a049c0ad0156) (w 0x2d3c01f809306b2 0x26c0ae88a71a7e 0x1204241816b05aa 0xb52049c0e90d2a))) (q (q (w 0x2c1c2a687c11512 0x16c4466409b8972 0x1c8209fc54d11c2 0x1ed20bac3c507f6) (w 0xf24335422b8612 0x150a240c63b06b3 0x257c4e14515937a 0xdc077810e8a33)) (q (w 0x3a60748ccc8aeb 0x15ee074828d121d 0x15ec3e2829501d1 0x3a60d581ad034e) (w 0x69e03889e30b01 0x6ae453808910b9 0x99c04c8bf1012d 0x12ac6668569110a)))))) (q (q (q (q (q (w 0x1c41e983f51366 0x17c3c087850f1a 0x25e074872f02fa 0x1cbc4d982651065) (w 0x13c423084f88133 0x2214467891f0afe 0x2641ea83f50f2a 0x17c20e8c7d012e)) (q (w 0x1e64397817d0d62 0x3a401480c7008e 0x8440d98270812f 0x33340f888f70472) (w 0x69c07d8581110e 0x1e44023809701f2 0xa43c0878d00e2 0x25e397817d018e))) (q (q (w 0xb940f881c318bd 0x83c108842b003e 0x23dc11c84170832 0x16044438ccd0d42) (w 0x1e341e0817d03a2 0x1e24268872f0f02 0x178a00fc07101b6 0x3a4098825b129a)) (q (w 0xe4c63e80ff0f32 0x7c358805f11e2 0x31c04b83750052 0x1e54278816e8133) (w 0x24d45eb8b8f0362 0x4c404c84b68263 0xe4c63e80ff0f32 0x7c358805f11e2)))) (q (q (q (w 0xdd406380970052 0x96c31f409980e2 0x1e6404c83df119e 0x23c463e839301fe) (w 0x1cbc0be8097003e 0xa41ba86b100be 0xec10e401f818e 0xc5a04bc6b114c6)) (q (w 0x100453d85e509e2 0x21541c983b5112e 0x744350841905ae 0x1e241e08c990f26) (w 0x23041df409981d2 0x1e6a07fc0e9059e 0xfac4bd863f0642 0x229c063839301fe))) (q (q (w 0x106416b838f01d2 0x319c3c981d10d42 0x1e6413d8099003e 0x1e241e080db008e) (w 0x105a04cca6301de 0x23e404b80ff9382 0x31c1e080db0132 0x10b407f40998f12)) (q (w 0x100452287890f32 0x31c1e080db07d2 0x105c48285dc81ff 0x2f7c3cc829f09e2) (w 0x23e407c80970076 0x1e2406383c101b6 0x315400f40978132 0x1a8420c82d70722))))) (q (q (q (q (w 0x36c07f833f03a2 0x298c3c480c70782 0x97446f4097812e 0x22404cc2d90bc6) (w 0x4c614f888681ff 0x4c407f801f0131 0xf5420080f31a7e 0x31c1e786b10596)) (q (w 0xd941a24099812e 0xe4c0a2876708d2 0xe3c18d805900c6 0xf0400f81850722) (w 0x31c1e786b1083a 0xffc20180f31a7e 0x3fe04b83d30f16 0x107407f83b510a9))) (q (q (w 0x31c04b83cf0d62 0x225c42a40998132 0x128c44c83f481ff 0x95c45b416f81d2) (w 0x3a407f417d8c7e 0x37c25d817c81ff 0x247c035879882fb 0x5dc0be821f0626)) (q (w 0xfb43c980ff110a 0xcd419f834105aa 0x5bc3ca80f31a7e 0x31c1e786b10132) (w 0x3fe0748097083a 0x107407f801f0721 0x225c1c5401f812e 0x26407f801f0112)))) (q (q (q (w 0x25c1e7841d0d62 0x191a00fc0e9018e 0x7c07980db1a7e 0x26603a844c812f) (w 0x1aaa04bc0970721 0x1cdc43f80ff8246 0x26418d8011067e 0x282c17940998782)) (q (w 0x2620b7c4d111be 0xf3c079809702f2 0x26606d80c7003e 0x8a07fc0ff10bd) (w 0xf54130883302de 0xf3c063838f112e 0xcfc04c808904b6 0x5be074809700c6))) (q (q (w 0x11320bbcc890c01 0x1ea41e988971956 0x5bc3a6816301fe 0x3cc04b831b0132) (w 0x31c1e080db079e 0x2ae204bc0e9003e 0x26602081d10d42 0xf0406d80f90076)) (q (w 0x290207cc097018e 0xecc32c84010a2e 0xe3c20b8897076a 0x206c03886a10022) (w 0x6741e0844d03a2 0x67c33281870d0e 0x3bc3a080e90342 0x7c06380db01f2)))))))) (q (q (q (q (q (q (q (w 0xf0404c40f9812e 0x3bc27781970076 0x36c07c84ef032e 0x5ac0178097018e) (w 0x6ac1c8402f803e 0x51204cc005067e 0x6ac453806913d6 0x3e634a815d000a)) (q (w 0x16602c80630289 0x30dc1f4840301f1 0x252443f40638132 0x1a453581448133) (w 0xe4204cc09902fe 0x2640bb40f98c8e 0x36c61b83e90806 0x25c01788f900c6))) (q (q (w 0x3e204cc0c7003e 0x31c00f806301b6 0xbc04c833f012e 0xb5c1e08514803f) (w 0x7c20e80db0082 0xbe0bf85c8803f 0x1e543cd848f0ba5 0x18e3c687850f02)) (q (w 0x1a5204bc7fd1085 0x8202cc15d00b2 0x168404b409987da 0x26207cc5d90bba) (w 0xb5204cc2cf08fa 0x3a445e40ff81d2 0x5be074890a82c7 0x3a0bbc0e90e9d)))) (q (q (q (w 0x3a4006400f81d2 0x260748008801b 0x1f4a0bec0e91781 0x3a4563418581d2) (w 0x67e0748ac4833b 0x2b7a0d0c0e91671 0x3a42b141a781d2 0x70e0748940835b)) (q (w 0x30d20f8c0e91335 0x3a4617421d81d2 0x95e074897a843f 0x1d4a12dc0e9118d) (w 0x3a45d2425d81d2 0xb5607487b884e3 0x2f3a179c0e909ad 0x3a45a7431381d2))) (q (q (w 0xc8607489ae862f 0x133a19ac0e912c1 0x3a45fe436581d2 0xefe07488968717) (w 0x31ca0dac0e90369 0x3a409c43e981d2 0xfae0748a528273 0x1e720eec0e903b9)) (q (w 0x3a455743f581d2 0x107607489a68807 0x22aa247c0e9172d 0x3a429a44cf81d2) (w 0xd8e074836289af 0x144a10cc0e90431 0x3a41ae451381d2 0x145e074862886bb))))) (q (q (q (q (w 0x128a29ac0e90de5 0x3a435e44a381d2 0x26e074809a8ac7 0xf42074c0e9027d) (w 0x14541f880bb0d36 0x12c04082dd12da 0x15fa05dc44d0c02 0x2bd4361413f88c2)) (q (w 0x1f3c22e84611406 0x5a60b488130f66 0x28f21e8cd01178d 0x197a1f8c2bf0576) (w 0x1eea2bdca83003e 0xaec44d45c993ae 0xae42e445d3857a 0x17663e385c98576))) (q (q (w 0x12421c1c9d70705 0x174a248c42101b6 0x21222f2c7850e2a 0xaec15c858111b2) (w 0x17de25c85128beb 0x131e15e82b9098d 0x1f52313c3f10f9d 0xa3452c847f1202)) (q (w 0x1a2c66686cd0ed6 0x1f5c15f82b90b02 0x18a63c2816b19e2 0x191e1f885f70f9d) (w 0x1f3432385f50f8d 0x11dc0cf45f58c52 0x17d62fa87d08c53 0x1e1423083930921)))) (q (q (q (w 0x1d2c68781131396 0xb7c19f89290806 0x12461ef85f50946 0x5ac47d80db0e69) (w 0x1f1c15d82b90f0a 0x361c33242b98922 0x131a15cc2b91172 0xae615c87c91382)) (q (w 0x15441c3884718e1 0xaee20e833d0a26 0xfc42e487cf0f8e 0xae43ea85f50f0a) (w 0x262c1c58ce88573 0xfc625c8a2d1206 0xae43e585d30f09 0x163215cc5430d5a))) (q (q (w 0xaf615c82bd057e 0x27f415fcd0104c5 0x5ac15c8071130a 0xa0415a42b98f0a) (w 0x88433882b902ae 0x29f415e84ab0c32 0x17943e5878502d6 0x7c53589be8573)) (q (w 0x1e140b582b901b6 0x1f2c28985e50f96 0x189c3c285d90bca 0xaf61ee898e8573) (w 0xcce174833301fd 0x258c11481bb1559 0x842bf441d8972 0x128e43381568923)))))) (q (q (q (q (q (w 0x4b622e8c1f0259 0x131e07f83d303e1 0x241a2a8c3e30325 0xffc210458d876a) (w 0x239c0aa43ff890a 0x121647f841682ab 0x295a0aac12302a9 0x172615c846508c6)) (q (w 0x3fa028c0f500a1 0x2c6c2a840f59686 0x154c3f9833b0842 0x12e43b080f51432) (w 0xf8c25781768aa3 0x3d20bbc4b90016 0x14b451b40f5897e 0x29c3268a8b1566))) (q (q (w 0x10746b981db14e6 0x261c246800d0552 0x1cc2053c70b0972 0x1f6404282131142) (w 0x93c539814b125a 0x16640d8859f162e 0x29c0d28229176e 0x15c42d854f0e16)) (q (w 0x7ac3f98369175a 0x5dc0c9806100ca 0x28640ef82cf1636 0x26aa02bc4b901ea) (w 0x12e407a833b122a 0x64a02bc55100ae 0x286458d805709a6 0x15e47d84b901ea)))) (q (q (q (w 0x12c08e80191581 0x113430085150856 0x19615c83c9148e 0x3fa053cab715a9) (w 0x34643d740f5869a 0x133a08ec189031e 0x275c46440a7814e 0x18ac33382a08297)) (q (w 0x195a0bbc79502ae 0x257c2f8418f8252 0x8b42cd82950b3e 0x1ca20c9c83d07ca) (w 0x11840c986391b06 0x8b40c783cd08b6 0x1c020c9cca707ca 0x4d20edc88d06f2))) (q (q (w 0x26fc41888290142 0x93e15588308453 0x24b423785830be1 0x118423b8479107a) (w 0x3fc4e48b148543 0x1c4447b88e50542 0x17ac2c084ad13ee 0xc6c22d89d10142)) (q (w 0x64c25b883108be 0x8a2150c18f137e 0xc6c1508193031e 0x123a114c18f08be) (w 0x2c003824f011a 0xafa150c73f031e 0x1e540b580310362 0x31e05080cd018e))))) (q (q (q (q (w 0x9c40af8b5902ed 0x1c425e821f05d2 0xcf42478d5313ea 0xf6c15083bf018e) (w 0x8a40c9818f0016 0x3362598830818f 0x205c3db8a9b0035 0x5ac25582b90f2a)) (q (w 0x192a063c795018e 0x3ac376415f81da 0x1e5439f84a282ef 0x64e15c881a831f) (w 0x87e3ca816b1999 0x15c3f28d851061 0x5ac063880712ee 0x33d441e42298f2a))) (q (q (w 0xa863ca827b0c7e 0x10c47e82e91af9 0x4340bf873f011a 0x360c1cd87e50216) (w 0x98c06f81bb0452 0x1e540b5822d0016 0xa8400380d301d6 0x43623087ac8087)) (q (w 0x63c0bf806d0266 0x5ac06388070016 0x99410f828d0f2a 0x10e3fb80431466) (w 0x1c021822901bd 0x87c45182a101d6 0x177418285c88087 0x20ec13789db0e1a)))) (q (q (q (w 0xb343178869102e 0x22cc31586b911a2 0x18fa0c7c16b0fee 0x63c4cf88b7157a) (w 0x2344230883d182a 0x18ac33386b9059a 0x21143fb8d791166 0x8b40b580430ebe)) (q (w 0x10e3ca80c7100e 0xa0c7c2b90c19 0xae430840038572 0x8a615c8612843f) (w 0x1aca150c2b90935 0xae433c42a98572 0xc1615c87a48557 0xb1a1bcc2b90cf5))) (q (q (w 0xae430342c78572 0xf8e15c860a879b 0x304220ec2b91525 0xae44aa446f8572) (w 0x66615c819888ef 0x326a218c2b90861 0xae467144798572 0x126e15c8cc0891b)) (q (w 0x2aea257c2b90a91 0xae408b44cf8572 0x134e15c8820822f 0x227a00dc2b90035) (w 0xae42a5452d8572 0x13615c804c8a93 0x19ca21fc2b9087d 0xae4183454b8572))))))) (q (q (q (q (q (q (w 0x95615c8254860f 0x11aa2a8c2b915e9 0xae430b446b8572 0x165615c85948b07) (w 0x2ea090c2b90241 0xb5c39a40bb8572 0x5860b083068573 0x24b40fa88d50c65)) (q (w 0x8e407e81c7051a 0x15b44438ccd085a 0xe4c20c8253055a 0xe441c6813905ae) (w 0x16c02083c1067e 0x74435085eb0dd6 0xf6409586950cae 0x95c1c641c787be))) (q (q (w 0xf6419f805b038e 0x1dcc3b48192838f 0x1d9a183c5cb0e5a 0x1a5418384198e46) (w 0x1726678879a860f 0x55c2e9cae30569 0x186433889090bb3 0x17242f2c5430956)) (q (w 0x1c4183847f0356 0x2c00282df0386 0x34a22f8c33f08ba 0x229c69f81ab077e) (w 0x140ae86950806 0xcfc0e145f58016 0x18e2f280628c0f 0x15940d181c1057d)))) (q (q (q (w 0x18c299888b12a6 0x11fc303807100ba 0x17d42f8801f000a 0xcfc22e845f07b2) (w 0x1c418340638592 0x18e03186070112 0x5046c081690e79 0x199c0508d6710da)) (q (w 0x1c404482b50c92 0x70c19f845d08c2 0x3fc496836d04a2 0x18c12d81ad0806) (w 0x117c1ec85f50be2 0x213a031c33f08ba 0x506031805b067e 0x1a5408989a3050d))) (q (q (w 0x166c11081f1125a 0xe341b380ff080a 0x1a3c0a0833f00b6 0x18c0e3800b0256) (w 0x1e4c4a1873c80c7 0x5a64968ccc8283 0x2fec29a41a38d2a 0x70645d8388835b)) (q (w 0x6b400f840305ce 0xcfc0058991067e 0x68e0d1812b00c6 0x7c0b783130381) (w 0x264422f845d05a6 0x68c031833f0016 0x22745fd816e835b 0x4e46838a508383))))) (q (q (q (q (w 0xf4c34a89cb109e 0x18c19f81c108ae 0x6b402d812b0346 0x43c1d087008383) (w 0xb7c34a83150306 0x139c2898a8f0ae6 0x904589824704c6 0x17e42fe829b034a)) (q (w 0x1044b9812b000a 0x1cec1c888410802 0x7040d18457003e 0x6b402d833f00c6) (w 0x7e0d689cb0726 0x16c00f884f02dd 0x7e0d1833f035a 0x35d2031c3d906ed))) (q (q (w 0x7c0cb801f1972 0x5ac3cd4183983e 0x6961ef845a8347 0x33a0d6c3cd0609) (w 0xbe45ee40cf8442 0x153c12884088383 0x4ac13841c7875a 0x96e00d84aa84a3)) (q (w 0xa1e181835511fd 0x2f6a0edc1db0899 0x1ec1d5429b864e 0xb1c1e6869700e6) (w 0xafe23184650b06 0x32f4169c33d0305 0x1b4152814c85bf 0xc1e6388aac85f3)))) (q (q (q (w 0xe0a189c39d02d9 0x17fc38c431585ba 0x13c4178432788c2 0x221c156844704ca) (w 0xc2c28142f18bd6 0xad415b8a050472 0x6b219fc6670d72 0xd3c02783c70872)) (q (w 0x260433082cd068a 0x186435688d302ae 0x69c2e141ad88d2 0xd44626434f8546) (w 0x150c348839506fe 0xdfe10b89e886ef 0x12ba1c1c0dd043d 0xd1452784370876))) (q (q (w 0x6c36186f5140a 0x160a1d0c39d010a 0xf8c31143c7879a 0x3c401b82488807) (w 0x10163a3844a8493 0x66a204c0d701fd 0xbe40074503891a 0xce413842f981a6)) (q (w 0x2ac1b580a28a6b 0x2417789648acb 0x1b6037806d01fe 0x34fc453815d0a89) (w 0x42406b806c85df 0x229c01b8249021e 0x5741778d3f01e2 0xdc69f406d8d2a)))))) (q (q (q (q (q (w 0x14cc37242ef914e 0x17fc0d186ef0a8b 0xe2c1b4869d0726 0x43c0e9800903fe) (w 0x18b407f85650492 0x35c18b8ca7005a 0x34fc17780f10212 0x574453806d0d2a)) (q (w 0x18b451f80ff0132 0x42406b83bf000e 0x34fc177815d01e2 0xb603688a70d2a) (w 0x1b61f0812908b1 0xb40368c5310b9 0x30c06f406d8d2a 0x22ec00682ed04f6))) (q (q (w 0x2fc5bc8423021e 0x68401f815d01e6 0x217403688a71a7e 0x68204cc695005a) (w 0x26407680d30d92 0x229c34a8d3f00da 0x4a426681a280db 0x13ea04cc69507c2)) (q (w 0x3401f80a303a6 0x35406b8c1901fe 0x164095805f0672 0x68c42e847f00d2) (w 0x34fc016815d0132 0x26603688a70d2a 0xbc0a480d514c1 0xc3422780c380d2)))) (q (q (q (w 0x3fc01f80a50146 0x1a402f8339198e 0x229c34a8d3f02ba 0xfc24a40a38bd2) (w 0x90409740f18342 0xf8454f80f1028e 0x574051885d01a6 0x229c34a8d3f005a)) (q (w 0x1b404c80bd0bd2 0xe32036c02d0d2a 0x1c641974099877e 0xc8c346891b12fe) (w 0x27c41f640a39886 0x2f6167836706d6 0x22b406b802f10b9 0x57405e80ff07fe))) (q (q (w 0x3cc4538695005a 0x52c38c40bd9a7e 0xeec125844b0e8e 0x2f406583ed059e) (w 0xa5405186e500ae 0x1b435383930bd2 0xb417e82d70e56 0xf0469f80f3061a)) (q (w 0xb3c4cb83ba8147 0x158a05ec3ed103a 0x15a078c4950196 0xa8c00640bd817a) (w 0x246c5348109854a 0x1b9462183230d1a 0x3c442e8069017a 0x2de405181a3034e))))) (q (q (q (q (w 0x1a541c9815d0782 0x1cac03686a7114e 0xc3401682fd05ae 0x3cc2108d3f01e6) (w 0xf5420f40a39a7e 0x28c5808d3e817b 0x122c2cf82d88147 0x37c53d81a3052a)) (q (w 0x3c62bd86a7005a 0xefa097c5b30b35 0x229c1da83b301e2 0x11a051c0a300da) (w 0xde2078c44b005a 0x167c43b41498c2a 0x31840d182d9194e 0xf401f800d034e))) (q (q (w 0x2244c689570dca 0x229c34a8d3f02ba 0x57c42e414b88c2 0xb401086750296) (w 0x9f400742499a7e 0x34c509810b0aba 0x17040be427d81da 0x21744c6814b00ce)) (q (w 0x69c1c2866d04fa 0x229c34a802d10d6 0x52e124815d1a7e 0x125413ec0f307ed) (w 0x9240a580c9007e 0x34fc4538695005a 0xb413e414b82ba 0x108436483e68493)))) (q (q (q (w 0x92407680d31426 0x92669f88a70d2a 0x108407f80cb1909 0x9f607680d31426) (w 0x108c40e82d71389 0x42453042d98842 0x4042f18055049a 0x74436582d90206)) (q (w 0x2a4372803d0966 0x6ac034898d12ae 0x924435827d10ba 0x215c4538695005a) (w 0x3c40ae814b1a7e 0x3fa081c06d0146 0x31410180d7013e 0x2984061800d029a))) (q (q (w 0x255c054803d007e 0x57442e81ab00d2 0x27e45386951a7e 0xbc5308a230151) (w 0x30a062c06900aa 0x30e05680a51446 0x3cc21182fd0622 0x57c42e809f00d2)) (q (w 0x52c081857f0cea 0x229c34a806d005a 0x3c40ae80a31a7e 0x30e03480c2813f) (w 0x3c0fc8a070a89 0xf040658143048e 0x1254210810b007a 0x1a9c06980ed02ba))))))))) (q (q (q (q (q (q (q (q (w 0xd842bd872b00da 0x284c07f806f06da 0x1b2413e8461013e 0x229c06980ed02ba) (w 0x139436d40ed8d2a 0x68c14a8461080a 0x15ec0108825034e 0x3c634a809f00da)) (q (w 0x312081c27b13bd 0x42c02a82470212 0x2de421083ed01ae 0x28c036815d01e6) (w 0x3b442e88a70d2a 0x2f2062c0f1005a 0x14dc4d440bd942a 0x42c05e80ff06e6))) (q (q (w 0x34191824d048e 0xf401f81ff0dca 0xa3405280a91232 0x1540898a2300c2) (w 0x28c0ae814500b2 0x15ec395806d0d4e 0x3b442e8069013e 0x3c44538695005a)) (q (w 0xe741de4055818a 0x246410b86e5049e 0x1c402f805d0212 0x40405680a50186) (w 0x1b435380a302ba 0x1a404f857b0e56 0x229c01680ed10ba 0x1a5402a80c501e2)))) (q (q (q (w 0x2b40e9810e80b3 0x2b94054405d807a 0x4240068a61040e 0x108c17680ff00ba) (w 0x27c051815d00b2 0xb4076885d00d2 0x35c06a80f1114e 0x32c202cc69500aa)) (q (w 0xfc00680ff0406 0x288c05280a9007a 0x35406b805914e6 0x217403480f100aa) (w 0xb40ae8695114e 0x34fc07680a300da 0xb62308746801b 0x11da02ac2410285))) (q (q (w 0x199c01885d30096 0x16625589090bd6 0x12ba02ec0db11f5 0xb04195405f83c2) (w 0x247c286816e80c3 0x12c44dd406d8afe 0x1e9c05d8802813f 0x29621e87288147)) (q (w 0x29a054c2911275 0x4844be40ad8972 0x7a41e640bb94fa 0x12c1aa8484817b) (w 0x1ca435283030032 0x150c4468601089a 0x291c3d387ff0e02 0x1f743cf82868187))))) (q (q (q (q (w 0x640ed87290e02 0x105c300844d0096 0x263a00cc5430d4a 0x6420a404b87b2) (w 0x160a00cc5430d4a 0x102c18183590c76 0x150c39487010d4a 0x3b63ad855c818b)) (q (w 0x6600c8bd91119 0xc52078ca710799 0x73c03d815700a6 0x236430283991556) (w 0x1c0407286350d42 0x12ac0e885810e52 0x55a029c2dd12da 0x18643de8989183a))) (q (q (w 0x23f2079c5430d5a 0x31c37441018226 0x23443e180ba8213 0x394114410b885a) (w 0x1943de854b01c6 0x1ab45384065818a 0x48c090c54300ca 0x1ebc401892b104e)) (q (w 0x1f843f888288287 0x50e0a187908297 0x160c07180e501e1 0x20d43df83c90f5a) (w 0x10b44f788610f32 0x2ea078c0410856 0x201a0a6c8050f66 0xa1205dc7b70176)))) (q (q (q (w 0x2ec17087250476 0x12cc0ba822b0556 0xd540e886cb029a 0x200a0afc7290e02) (w 0x62410941ab818a 0x10b426941d38316 0x1c6414a851883c3 0xa8c52641e98346)) (q (w 0x4a459041ff8b72 0x80e1f2822d01d6 0x81e5ae8a010fd1 0x31c2109caa5103d) (w 0x68a11dc9b1134a 0x6bc3718721199e 0x118437282290d8e 0x193c4bf832501ca))) (q (q (w 0x112c1e4837b02b6 0x13442d6800d0082 0x1a9430c84ad1236 0x242404281d30a86) (w 0x174c1cd415b8956 0x2424042815b0d4e 0x1b920adc4ab0ce2 0x1041ba80ad0826)) (q (w 0x28644cc4241801a 0x8840ef89171232 0x12e414a86f10ff6 0x9040d184130dca) (w 0x10409184ad11ca 0x56c1ba85ad001a 0x12ac042801a82b7 0x1a9c3ff87a70483)))))) (q (q (q (q (q (w 0x33c4406415b82b6 0x7e60fc8132848f 0xd3c0d385c7132d 0x19408b80410eda) (w 0x225403c879f0fba 0x2acc536860101b6 0x15342688205112a 0x262437b87ec822f)) (q (w 0x1041e4897901c6 0x36c03c807f0cbe 0x21e444a86ad0df2 0x9260918543095a) (w 0x45e0ad81170a3a 0x66c126c26d110d 0x8941118291091a 0x225430d815115ba))) (q (q (w 0x8143f487e30956 0x93e0ad87dd0f3e 0x13041e486f700c9 0x36c03c865f0082) (w 0x12b443c88950df2 0x56c13ec12309a2 0x45e08b824f050f 0x102127c15b0a35)) (q (w 0xa1c12742ab8af6 0x301437e4117822e 0xa1e2cf828d0b0e 0x20aa16cc69f071d) (w 0x87c15a8afb0522 0xed40b288fc85c3 0x33c441b41658726 0xf5451584a085df)))) (q (q (q (w 0x163c4c9815485fb 0x556211841f01b6 0xbb4271891301fd 0x854491415582aa) (w 0x28b45768c8701fe 0xbf418b8155037a 0x324c39981e70042 0x56c08b80ad0fc6)) (q (w 0xc36246865482ab 0xc8e11a8311844e 0x22544b38add01c6 0x1e7c0aa804110f2) (w 0x45c05687e3040a 0x142c57f40ad82b6 0xec4408836482ab 0x2a32192c3f10972))) (q (q (w 0x434020432b945e 0x269410a8334821b 0x2a342ac8aa30af2 0x9b44ba415582aa) (w 0x27dc36982350522 0x1df40f3896715ba 0x106c20784690eee 0x246c071838d0636)) (q (w 0x1eb4038807900fe 0x48c44a84ad10f2 0x15ec192810d0082 0x502197c117015a) (w 0x506146845503ce 0x15c455180ff13aa 0xcbc1a789b1066a 0x48c086815505d2))))) (q (q (q (q (w 0x45c05683250af6 0x4340a085fc865f 0xcbc1da82570b6e 0x2b4192857b0246) (w 0x2d418840ad822e 0x93a086c879046a 0x24941834141815a 0x12e400583410996)) (q (w 0xba4284876e849f 0x1404116877b01fe 0x29945a6857b049e 0x1d12188c4b9145a) (w 0xc8c56e432f99e2 0x48c3e1896702f6 0xed41c6831b19e2 0x18dc0388c93065e))) (q (q (w 0x2b40a0831105de 0x3ac20340ad822e 0x2b543aa80ff013a 0x9941378bbf071e) (w 0x138c40a8cb50f52 0x2cc4c689b5153a 0x153440588c519d2 0x284414688f4813b)) (q (w 0x2741c983b106ca 0xf5c04ec80b13de 0x6c403889708167 0x11d208bc4ef071e) (w 0x190c1108641127a 0xc40d881b704c6 0x5060f3826504da 0xb5c12983c5110e)))) (q (q (q (w 0xd5406d80e5022e 0x3c43948a770186 0x1cdc35286ad076a 0x150c48486350c36) (w 0x12dc40284ab0326 0x13442bd80410166 0x1f6c40587ff0f4e 0x2ce2f4815b015a)) (q (w 0x36c07283f30281 0x1b4c16b841504a6 0x29dc230835502aa 0x1a941da89ef0e52) (w 0x64c2a1861b0e6e 0xc9402088050956 0x13442f480b30af6 0x1f6c40587ff0f4e))) (q (q (w 0x2b4123815b015a 0x153411d83d6815b 0x2b60b580ac8167 0x5ea0aac39d00d5) (w 0x1a0c0adc1e7065a 0x194307893b0806 0x9a413682911212 0x1ef403c807f04de)) (q (w 0x221c66688790956 0x1f743cf87e904b6 0x8ee09184d10b5a 0x201a188c2690151) (w 0x8ec3ed880b02aa 0xea4223423b815a 0x197c03280408647 0x12ba032c0db00f2))))))) (q (q (q (q (q (q (w 0x1bd4166892108c6 0x23f400d83a50d86 0x22540328878864b 0x196091837509a2) (w 0x24ea196c81f0f7e 0x13044b381e7031a 0x197c12482690522 0x1be406d82b7056a)) (q (w 0x12b443c86711212 0x48c1ba84d10956 0xaae21682aa8493 0x92611d82490659) (w 0x2014196c3ef0665 0x79c1c7838d1a4a 0x24ec45f8393074a 0x221c035807104da))) (q (q (w 0xad4148828f04b6 0x12ac2f586711212 0x1ffc3d3823b09a2 0x92405688071016) (w 0xe6c3f2423b82d6 0xcbe0568249946e 0xcce1ce833f0add 0x32cc33e815b0919)) (q (w 0x9a413682910336 0x24244438ccd00f2 0x81444a84ab0f7a 0xdf42d687dd0f3e) (w 0x1ac405415b89a2 0xcbc056815b0bda 0x196c681828882b7 0x1d7a197c2b50cce)))) (q (q (q (w 0x251c16880db1aee 0x16dc4b188730e1a 0x29740208d8305ae 0x25741c881390376) (w 0x24943f983070726 0x1ba41a08bad130e 0x10c25c890314ca 0x2b7408686368087)) (q (w 0x20f4021883112ce 0x10e3db8a3719e2 0xf343de86e103e5 0x207c3df89211276) (w 0x333414888870472 0x1bac25589090ce2 0x62c145410d8bd6 0x84c16c865313fe))) (q (q (w 0x28442168393074a 0x1ae4255861b0f7a 0x9b409cc5eb0e0e 0x15c02080e3021a) (w 0x1c403f807901b6 0x225443c82390522 0x13440918887199a 0xa44147800080af)) (q (w 0xadc0a880311222 0x242430d8d03056a 0x207c41a84ab0ce2 0x38c09c400189a2) (w 0x1c406d865f0082 0x21e4134826d0522 0x33342f2807f00f2 0x15c0918001110e))))) (q (q (q (q (w 0x56c11d80ad0086 0x259c3d985028003 0x13142b540438ca6 0xcb469240578986) (w 0xe8c1d2838f071a 0x9b414880710726 0x33342f2806b04d2 0x436403880b110e)) (q (w 0x221c09cc1e71275 0x242415a8291051e 0x20140a8c4ab0ce2 0x56c268810d0477) (w 0x2b400087ff0f4e 0xbe06a802e8003 0x442000c16b0001 0x12e44b18b150812))) (q (q (w 0x77c2aa871e815b 0x6c40dd820d07d2 0x2acc2f240d59206 0xe542388344821b) (w 0x56e04285e48223 0x1534536816f14b5 0x242433885d28517 0x21428d42d98956)) (q (w 0xb6635f82d9060f 0x436000810d0516 0xcca145c39b0fd1 0x168c5a0432d8dd6) (w 0xf341bc8601016e 0x1be430786150936 0xe9403f80790522 0x12b4134826d0746)))) (q (q (q (w 0x221c035825b199a 0x1f743cf87e90667 0x43419ac15b0fca 0xce66788842821b) (w 0x1ae423781110a95 0x76c2f586010102 0x1d241964081889a 0x26c28d41db8cce)) (q (w 0x354056409b8002 0x2424512875102fe 0x12ac3f5826f15ae 0x19346788887199a) (w 0x1f943f484b900d6 0x4340ad809b0002 0x15340da84508137 0x122056c01f067a))) (q (q (w 0x97c0d082630442 0xb7c37f82e913fa 0xcf41da8be90712 0x12600f8513015a) (w 0x123c4c880070119 0xcf43a189430226 0x249c3b140d5803e 0x124104838908da)) (q (w 0x10419e80d5076a 0x2b442182950af6 0x232c0d0877c8093 0xe2416f807105d2) (w 0x18ac06a83b50412 0x1241328b630cce 0x15ec0568843052a 0x13c43844049867a)))))) (q (q (q (q (q (w 0xb7c0c1839317be 0x24b444140d5867a 0x168406a84610342 0xb7c089816481ab) (w 0x2b419e81a104e2 0x43450f812c821b 0x2b4020842d01aa 0xcf4229801f0af6)) (q (w 0x12604d80010092 0x40603883930201 0x1df40e183a718d9 0xcf412d868b00e2) (w 0x43df881f003e 0x4041d3410d8136 0x31c0848991197a 0x32ba063c01f067a))) (q (q (w 0x31c03585e50726 0x4342bd8041085a 0x17dc000809b0092 0x1faa024c0010136) (w 0xa54331406b8736 0x26e23080930346 0xb7a024c16b0091 0xcf41da84530342)) (q (w 0xba41d98388818f 0x4360d081828203 0x16240ba82230861 0x1bec2f587070b42) (w 0x1c44267412d83a2 0x11c42d085eb128a 0x2b5a0b2c2c1058a 0x6d62f28ccd010a)))) (q (q (q (w 0x1fa441a808512e1 0x12ac35c89091402 0x2c5402081b10bd6 0x70e02484b715da) (w 0x9c61768b011001 0x10450082071075 0x70c2f586b904e2 0x118400081b50342)) (q (w 0x341c2fe41b582d6 0x2bb407f41c38802 0x11ec50781c30692 0x5a402484b70002) (w 0xf4c6104169836a 0xd3c07f83e90012 0xb2c57683488013 0x11ec4d88a0f0012))) (q (q (w 0x952004c2d9096e 0x54c15081c38a96 0xe6c0408111023e 0x207c3df87e91086) (w 0x150c30c85eb0d72 0x12dc5168008840f 0x402481b502d2 0x454149832e8013)) (q (w 0x76c436820e82d3 0x1fa441d8d03010a 0xccc3f241b58f7e 0x56c12ac7dd0f3e) (w 0x12426881b504e3 0x2b72004c16b0012 0x1494089853712d6 0x307c1ed831b043a))))) (q (q (q (q (w 0x45c174816f01fe 0x340c2a88743076a 0x20d43df881f12e6 0x1bfc02884ab1212) (w 0xce400f84b714ca 0x12400084ad0db2 0x6c14e8502843b 0x19140db429d999a)) (q (w 0x6de03f848d08f2 0x7c49a80510321 0x6dc666405194ca 0x1c1405781b78bca) (w 0x242426887b30543 0x9b425b8a650956 0xf140a042c184d2 0x223412980db01ca))) (q (q (w 0x1b4c160811705ae 0x12dc22084d10bd2 0x12ac30d8909003e 0x50623085430d4a) (w 0x6de1368269036d 0x3e4160c3090551 0x3e61aa8b630f56 0x6dc0c687130f85)) (q (w 0x94c1e280f9058b 0x45c0f382d714f2 0xe4c1aa814105de 0x10b453b8a010426) (w 0x2424338844109a2 0x17ac38386b90956 0x10410e85430d4a 0x12425b800900a2)))) (q (q (q (w 0x340c05440f98002 0x50611c881f0f7e 0xaa416b83c504a5 0xe4c1d28213071e) (w 0x29dc500842d117e 0x1a942f587070d72 0x179414980710a86 0x221c666814119e2)) (q (w 0x11042688a650212 0x24240208001003e 0x2407c83970956 0x33a004c049096e) (w 0x1bc07f878f07b6 0x51c0a282e9051a 0x1c44484809b022e 0x12dc07585eb0956))) (q (q (w 0x34fc06986e502ba 0xed465a885d0252 0x26e34a801f114e 0xc82004c16b0011) (w 0x2c3c0b7808510a6 0x340c66a40cf87be 0x1040678843052a 0x11fc59a40cf8fd2)) (q (w 0x1b64681877d0a4e 0xe6c2568113022a 0x1fa441a84b1040e 0x124004844b019e) (w 0x11fc4d840f98002 0x6f408a8c650efa 0x3e451682070736 0x112c0008009019e)))))))) (q (q (q (q (q (q (w 0x13440da80490fd2 0x2882067c0490896 0x7c1ef80511ac2 0x3e603885e480a3) (w 0x1d0c18d83b5071a 0x12c4681819313ee 0x12441a87bf103e 0x175453286fe8283)) (q (w 0x1a242934145803e 0x214436f811f08de 0x11b43ac41478036 0x256401a839301de) (w 0x6d65ef84f105ee 0x1c44ce853b028d 0x2f7c27882d1036a 0x21d437f8d150026))) (q (q (w 0x340c678884308fe 0x50441d81690efa 0x7c02881450962 0x422080cf06ea) (w 0x112c3df881f0012 0x2b72067c049106a 0x1f8c5aa814195ae 0x172c3bc414582b6)) (q (w 0x2140b6839d028f 0x3334188888682d3 0x1e7c3f1890903ce 0x13440ad84ab0fba) (w 0x6d60b580cf0092 0xa820dec4b10b31 0x1ecc0c9873d196a 0x12ac484801f09a2)))) (q (q (q (w 0x180408987e6840f 0x74c0a98966843b 0x9a410381b7031a 0x242426886d304da) (w 0xb120c6c0e30956 0x242426882ef03ce 0xfec16042078956 0x12a443e8a2916c6)) (q (w 0x874071818d040e 0xe4c23083550426 0x29dc39486670e0e 0x12421684410bd6) (w 0x6d400080510082 0x221a024c009019e 0x12ac48487b3036e 0x33e0c4820c80a3))) (q (q (w 0x6e40c4c20310b9 0x240248d3f0d2a 0x600081b5003e 0x207c3df82410fd1) (w 0x126678883c8013 0x5020c6c4871009 0xf040c681418736 0x21ec06d8c890842)) (q (w 0x6362a186ad0c32 0x20d43d981ad0eed 0x13040718141100a 0x32240e886fb0082) (w 0x1864398887b002a 0xfda0a0c18d0a86 0x98a065c0230196 0x17f4117828d0532))))) (q (q (q (q (w 0xcc40e80c918c6 0x108406580070566 0x186444080db0846 0x217c4f740c98a86) (w 0x662a186190032 0x1e418186f7078d 0x1a9444a840b0792 0x1ca40e886fb0a86)) (q (w 0x14c3ed40cb8e02 0x3c406587a71006 0x13042a186ad0c32 0x38c07281d10df6) (w 0x29c00080410032 0x40648001097a 0x425e80a70282 0x425e83d68033))) (q (q (w 0x279a064c14500a7 0x1f840f384b31342 0x74437d815b0fc6 0x32423f8a0f0782) (w 0x400c847b00a6 0x3264e684c68033 0x27dc290817b0a91 0x50643c8895002a)) (q (w 0x1654185840d087d 0x1c041f784db01e2 0xe441c9825705ae 0x50418d8329071a) (w 0x186435686cb0db2 0x12b43de8071002a 0x21e42a184b303a2 0x20b441a8123112a)))) (q (q (q (w 0x440f87bf1016 0x29dc02041418ace 0xe341c8839305ea 0x144d682f30696) (w 0x50402380f9028b 0x14c00c85e90002 0x20d468189f68283 0x45427a845c82f7)) (q (w 0x184282418d8226 0xe44368868505ae 0x1c402783cd031e 0x18040ab80e501c6) (w 0xc6c0648041031a 0x207c22083750ace 0x1b2c2a186190f7e 0x20d4259817b03a2))) (q (q (w 0x18623d8001105a 0x5fc06b80391651 0x1d741e0868f069e 0x10b438e855b04a6) (w 0x1040b789d305ae 0x22c52f838f05aa 0x64c39e83b50b1a 0x204c3d98047000e)) (q (w 0x5ee2a186a50bd6 0xb920c7c3cf008d 0x78c12982c3026a 0x183c34083c108ea) (w 0x126c237845b0d5e 0x11842208113022a 0x183c05e8524835b 0x6b402682910632)))))) (q (q (q (q (q (w 0x9a413680e501c6 0xd5410980a5043a 0x10453b842d1402 0x159c2f489cf031e) (w 0x17ac38386b906ea 0x2f60bd85430d4a 0x29dc1c98a43008d 0x2f418d80c90082)) (q (w 0x425686d908f6 0x64029814100c2 0x8140aa8a368033 0x14c1cd825480a7) (w 0x3ca029c0190012 0xf3c06f406181c6 0x540308041017b 0x202c4308123112a))) (q (q (w 0xdd42a186190f7e 0x2b6c34582a880c3 0x290c1d285a30636 0xd5405d81ab10e2) (w 0x29dc2168a010726 0x11c1e780410982 0x1ab42f587070d72 0xdd40e886fb0a86)) (q (w 0x3072030c00100c2 0x25e456d80e306a2 0x18402940bb802a 0x18628e80190bd2) (w 0x22064c46506f1 0x18413884bd0a26 0x12f428980010032 0x57a030c00100c2)))) (q (q (q (w 0x31a440588070a7a 0x53407184b30196 0x13040a180f10186 0x37c00983cf0082) (w 0x1bec2a186ad0c32 0x18425686d903a2 0x14c1ba80010032 0x30e112847680a7)) (q (w 0x722065c0190669 0x148c03c828f09ba 0x12cc666888713ee 0x20b441a8d0304b6) (w 0x744365881f0f7e 0x2654126831881e3 0x11741e08113047a 0x148c18d835308ae))) (q (q (w 0x284259847f13ee 0x1edc41488310cae 0x1b64255861b0bd2 0x1ebc09c4141895a) (w 0x16a209cc827101e 0x126c1e681f3044a 0x131430a860f0dce 0x4e42798c59109a)) (q (w 0x179445f826d00f2 0x3334443828f0522 0x37c00980f10282 0x1b2c2f586eb0cce) (w 0x1b64255890903a2 0xdd42208001095a 0x14c00c80610196 0x752029c2d90033))))) (q (q (w 0x210c405852b0246 0x18642182950a26 0x208c085818f0081 0x33c42f586b9101a) (w 0x425e80610a26 0x1bc2029c0530032 0x196c354890d0b0a 0x18614a86670cd2)) (q (w 0x56c3f583b51485 0x64c4fb87450636 0x1f0c41180471ace 0x210c41788370966) (w 0x32e000801900a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644890655),(1,1805962143481282566),(4,1117005965338869791),(6,1761313),(7,98967590600851),(8,657604719695413264),(12,1139547052884361247),(13,15975330746489054158862),(15,14698537099),(16,995415378846400626),(17,136354878144646),(19,127001244287006),(22,995364245246730300),(23,66497598507309101627875467),(24,344102),(28,761196308224704647),(29,16711803015),(32,1753174),(33,38882231319007331089089371174653280271),(34,128103306305670),(35,15436136569),(36,138554572144672),(37,1121520566727778418),(38,17780452833152137192924103201905655826),(40,579392512302770476951470858258),(41,1117021907921928223),(42,54710497992602620552970380),(43,24696987749),(44,255045873156938267499876802578),(46,120410952581143),(47,37480722275694266527842347),(48,11843372708503046807583),(49,9187519000632098349170),(50,571990864304212291009181384735),(51,936862535705043083),(53,9298086822844720996378),(54,1139547610426335346),(59,1504258906229694481),(64,309515236176924706344018370582),(71,139104932995150),(72,109412029908202684592807978),(73,139104395960353),(75,1135043459901522009),(76,954876934013198478),(77,596757829619382912487879761953),(78,2821381867769869709634385576698947036819152928),(79,1612416774937829446),(80,131957099724843),(81,4665493985154719288114523450630166),(82,1139477232084254752),(83,9335137998015014060238),(84,747746615026393424741777358882),(86,1139543212648259791),(88,136904701452441),(89,626472622171607636505779216499),(93,470969905621178990970224874893613757292559),(94,1117024664420016335),(95,6678442016945168629896),(97,284757342565075569891080462346),(98,284757040333796326963105349664),(99,72846451641947975603953809),(100,15052993575243129454664),(101,9150670496247572594719),(102,8855491060922825105507),(103,20267221027),(104,1121525515335147634),(106,343043676614461051824881443818864160473120),(108,9187537018878160076914),(111,136355549855878),(116,9335174030111171895410),(118,9187564043222757023858),(121,156547502900490542402913964823707813822470),(122,14228717645),(123,118211594543239),(124,9596829727),(127,14228750536),(128,1040445326933696657),(129,136904701567129),(130,104580717454789898616406046),(132,1080984316354281584),(134,71032472508619935760752774),(136,1585335793613381664),(139,91282422794594435391340651),(140,71335294367430789385797746),(142,1612415116274950179),(144,1282438506718238404850092983708352096428613658),(150,20771641890461717578116471400564064290),(151,1121513419297931378),(152,136349642653726),(153,66498963705985443386458250),(154,517972787932512298),(155,1010270902270517682980094640147),(156,91282533493014991974334508),(157,86447494243327425578197024),(158,62871116281940435107168392),(159,139104931954781),(162,344406966280499197356711591460270632804384),(163,8855139778497253466126),(164,247613398103517349159771635746),(165,8855473096551423475744),(167,76473745654662473360932978),(168,481941241932824608),(171,1288047087694594062),(172,62870636653080970997645448),(173,5301862431),(176,450409992798068765),(177,8892366588004559020166),(178,309521584070644009649606156365),(179,9298140881439586705440),(180,72543629796623724222611487),(182,66196436616743308373516302),(183,139103053766856),(184,1139543210903052318),(185,1139547611097325646),(186,517967839459205205),(187,828750302903738515),(188,10201727009),(189,344406966280499197356748484936871232929823),(190,76171514199766512648708300),(193,8670960626971927199878),(194,9298280541963484373107),(195,80273610948643),(196,66194481590666710397894689),(198,76473708662085232359628827),(199,126458267295865),(200,91819019944070),(201,450378656582459409),(202,98416089710726),(203,124804368777350),(204,4206339590045026418722),(205,14905419600110310195234),(206,9335174027361318961352),(207,76473745650166570851860680),(208,121510733349021),(209,16912449569),(210,990912328974418034),(211,139103053611165),(215,194620672491619),(220,13892640801),(222,134152364900451),(224,127558852731015),(225,1010265462141132817909242495008),(227,132506923425997),(229,13429788193594314154028),(230,136904701657257),(231,2332724718724998253256490438705158),(232,420),(233,20267163662),(234,4612203982968177786906),(235,2515288693821595278891962281033762),(236,66528037429321),(237,124523787147847333574885408),(238,9335173996571838972018),(240,307045703955184262902748733472),(244,9298140859997968670750),(246,11544125578),(248,1139531116342493384),(249,13430670897469796474912),(252,544759510126079971256888819850),(253,1288079526508888095),(254,130304208887976),(255,9335137998011993661554),(256,72543223819644666194804872),(258,119860592492571),(260,1058466322915647630),(265,206724829847640),(268,614091105900292572029103235270),(269,72543223797119520225738892),(271,1823976541990764550),(275,1378164161628233746),(276,1841990940500246534),(277,13208332681419567013961),(278,12013690994),(279,98968060182643),(285,70730203687294087698071584),(287,9187564045424129581225),(288,450403395728310303),(290,1062978718233239690),(291,138553095569440),(292,8855419053356565659679),(293,9298280541963484291187),(295,581901641973955774305778360434),(296,986399382491603083),(297,1540279456911474758),(299,132505379938511),(300,9335174029561348718773),(301,450378656582459406),(302,98967590625448),(303,1058466322848080019),(314,13356005721448725045327),(318,571994192244484694799332671519),(322,108203325485551235583762470),(323,9039755839675749253152),(325,9150512868056021327898),(333,1630361895557521419),(334,8782530962106541917280197264252946),(335,136349642858526),(339,9335174021863827538034),(341,127007485534297),(342,7584153680),(344,1855551773738754108),(348,7342159966391041777686),(349,9187564045424867795058),(350,1121520566324584562),(351,152463117617017165790162741837097605390342),(355,1769969634775760968),(358,193520221224992),(361,1058466873409659014),(362,76473708761179823500034248),(367,1058466873409667279),(368,792318198838188673190609371142),(369,12027664488512367419398),(375,138554169442336),(376,62127775940638),(380,5131994377749018893908951772061841),(382,139102651064434),(386,1747451636638908488),(387,1135020357942763535),(390,1382623779380936719),(393,66196436765362096076742670),(394,463918595677175822),(395,132505379938449),(396,307042983687456028022492430370),(398,563012631691255822),(401,1855549574513688593),(402,6227620603929525259615284775404127169960210037017622826139662),(403,1062969371444092958),(405,8634071641874446803142),(420,579422437386274564424498511987),(423,1139543210299138205),(430,1139543212648005808),(433,9187564043223227007144),(439,193520221225040),(440,517972787932479526),(443,43435876941838),(444,1837523629186318408),(447,1085494517749325969),(448,1504246261309030414),(449,122404993754203550075928582),(451,16712081577),(461,43432857034778),(464,20605326109424923057541640205281517593),(476,9187564045973415370897),(479,116562259992721),(481,4612167953621134778447),(485,100949475293838794884833294),(486,1751918947952836614),(487,14430101639),(488,136905372786720),(492,120410819158130),(494,117112149532786),(495,120410953375858),(497,1769933346462318598),(498,120410684416114),(500,98967590600871),(501,118211728736391),(506,76473745587108476802629746),(508,1085494517279621265),(510,9335174030110097776754),(517,12618090910408166268998),(523,1540279456911474710),(524,10469244958),(526,19109802627393729415829663466943430688),(531,136905372598441),(532,8560329705974331482318),(535,1035946126091075698),(537,19260506141),(545,1134987379708313632),(546,1085496716705276043),(548,75264524642109967228846253),(550,17594266599438),(554,32988167667738),(565,53171148181307814053027016863780118534),(567,1841990941372801030),(569,1135020366264770638),(571,31133529438102815655477258),(572,6125535306748698934758688518455302),(576,7890704121567751854611087714009160),(581,68727262109756),(582,1823976542863245327),(584,9335174017465445892210),(585,1022601344229814078840305811543),(587,1288079523354763281),(588,12322888959833657655327),(589,1751918948825391110),(590,43432857034774),(593,252219173399379982),(595,563016481593032760),(596,66528238829624),(597,432),(598,416),(602,194621209395299),(603,15705333875),(604,129208120270962),(605,15705358563),(606,15436898419),(607,118211795402866),(608,1666451723256750181),(612,60755311652693745165607057),(617,307045703955184262902748741664),(618,1067473522573025395),(619,9335137998015416565948),(620,1378164162232213522),(622,1612345298024603689),(636,508963938672181280),(640,74962293205176722878677106),(641,247603725516224686324409581583),(649,129207784661199),(650,47834259308566),(651,9187564043225106022514),(653,138552290164768),(655,124255217016946),(662,1837523629521862681),(663,1139539913509404845),(666,8080597252170094690443),(671,127558852731081),(673,428),(675,277331515939561726010775109666),(677,1837523629521952844),(680,15975330746489054158865),(683,1058458625931321514),(686,1121528812594897041),(688,127558851551271),(689,626446022704158281875865084041),(692,2751725593),(698,828750302635237511),(699,9335169526511208628397),(701,15503909071),(702,16712007712),(704,424),(705,1747451637243011144),(709,63779392602162),(711,134705409843314),(712,134705409581170),(713,8634067138824910782578),(714,2028461336663004930983957629059078),(715,134155586912370),(716,134155586650226),(717,134154512908402),(718,124258908258418),(723,9298240006262598221958),(724,3355787290),(725,4427745561524495081490),(726,50033080926239),(727,921139219441970303187357696050),(728,139104933027954),(729,136905641074802),(730,1121528813870030962),(731,139104664330354),(733,9335169526511208890573),(738,9335169526508390031475),(740,16911695902),(743,569517102945257196904988704902),(746,124259511984242),(747,1058472919313989746),(748,11807276451493889433614),(749,9187559539075186098344),(752,1139547610493157490),(754,2147737614),(757,413),(758,1080983771161509969),(761,4612172457768705671194),(763,1058472920723611762),(768,17594266632214),(769,1139544861982818365),(772,8486466158039661658246),(775,14315123789751604543522),(778,15089887040847405711394),(780,3514655),(781,3547451),(782,9187564043219535364128),(784,1017933926738837618),(788,626472924366164547869290889416),(789,3383583),(790,118210990121095),(796,1139547609016713330),(798,1711436585662898236),(799,139104932528242),(806,131955220938833),(808,1085494515131949201),(809,34458075442046894512341010),(814,4026941466),(822,1121528812259319953),(827,9187577559522016379086),(835,80273610948709),(840,3514703),(842,1277985),(849,1139547609620979900),(850,3514711),(851,14630469665),(854,3514715),(856,80273610948638),(859,1035908187906162790),(861,827016490278240978391219650574),(863,1135020357942763546),(864,175938772336670),(869,3449191),(870,3481959),(871,1058466322848489614),(874,136905372786841),(875,3383659),(876,3416427),(877,1135044010866090099),(878,3481963),(882,15704342561),(886,6789122481387425939603),(891,203417369329699),(892,3416435),(893,3449203),(896,5906235424),(898,1053922586415644778),(901,129208119345182),(903,103367400792108542871592982),(905,8389017642),(907,136902688170168),(908,138553095594014),(912,63779392733266),(913,262173),(915,114907086028887),(916,6174736416),(917,13825064993),(928,84122774093910),(931,563016481593065532),(939,981902930495455347),(940,508963938403745824),(944,1139534964968824946),(952,131955220422686),(961,15436406921),(967,7181140018),(971,106394622747093496196890656),(976,927821796849270862),(977,76473745587107379573063794),(980,981864992377716826),(982,414381199335882783),(984,1139539912234213546),(989,1504245711217672223),(990,50032946708506),(994,1135006073687965820),(1007,1121528814138876018),(1015,1117024664418910241),(1016,62128313196576),(1018,1135026962529230864),(1020,1058470171139219594),(1028,13577938677313427013662),(1032,1139543212648317117),(1034,8892312527214696603738),(1036,1139531116342124698),(1042,1040451375120064627),(1049,9187460449436949430387),(1052,120410953269362),(1055,1062978718434410635),(1056,8117553798412569755763),(1058,14429610098),(1059,16711590002),(1061,55616380669045303061651592),(1064,189168778616193038),(1067,15435874337),(1068,75264524660114467851730974),(1070,80273610948641),(1071,1288079523354763286),(1073,1058459725644046478),(1074,29058596896),(1077,981902930159935603),(1079,193519952723999),(1084,50029926801430),(1086,66527433523256),(1088,10552519508132475691030),(1089,37783396492987540009615392),(1090,131951059673118),(1091,458784),(1092,66528037625936),(1095,1058466873409683663),(1096,1441290434659532832),(1097,1135044011469906035),(1098,50029926801422),(1106,9298276030114432434290),(1107,1179681),(1108,792711609139134497),(1110,14430150803),(1111,136903225057464),(1112,20267753486),(1114,1139547611097522389),(1119,226506979254304),(1121,491576),(1122,1139543212648366288),(1124,1504246261309030431),(1129,3514721),(1131,68725584298016),(1132,3481935),(1133,129206643695786),(1134,7261726632732959085979889155498082),(1137,189168778616160270),(1138,3416379),(1142,1134987379708313724),(1143,1135039063399309484),(1145,1288047087694594065),(1147,3481903),(1149,120410952876146),(1156,3547439),(1160,166030081343529),(1162,136904365744242),(1163,8338910223695174844530),(1165,3416411),(1166,968388282987126926),(1169,1139543210634641553),(1174,16912711741),(1175,16712007833),(1176,1121528813870252205),(1177,129207784521866),(1179,1053905541636317214),(1180,1121528264047386777),(1183,7711644334306893152404),(1186,66526628208720),(1188,287),(1189,126454307012635),(1191,3481969),(1197,990912328974811250),(1203,7181058074),(1204,8117553798412234236019),(1206,463919145969901590),(1207,1135043453391888414),(1209,9335038907277064642675),(1210,29922832695026112912244742),(1212,517964540790104090),(1217,129207784136843),(1218,1058466322848465038),(1219,129207784038539),(1220,12765664862997775466522),(1221,1139543212648317098),(1222,1058460275534078091),(1224,8080637785666051260531),(1226,172630640795674),(1227,1139544862318485724),(1231,1139547609687761010),(1238,1085481323139809415),(1240,1139543211641249949),(1243,1121528813870399654),(1244,1139531664151781490),(1247,1058466323049865370),(1249,14020088508102268911676),(1251,986362543550120025),(1252,20268245034),(1253,114363102093451),(1257,9150670557827942711496),(1260,1049465171377447046),(1262,1085497266461343889),(1266,136905305546905),(1267,517973337956999210),(1270,1657386792527913033),(1273,1368106),(1274,1058466322915647686),(1275,58830449360938),(1276,1121528814205788361),(1277,1121528814071357554),(1280,1585333595462623264),(1284,68725584314442),(1286,13356496678130075664414),(1288,1585333595127021600),(1291,9187564043223025680528),(1292,129207784546474),(1293,1121528813870252208),(1294,8389492828),(1299,1139539913509298381),(1304,126455716831366),(1306,1080982118203474032),(1307,1080983764852793371),(1308,68725584363552),(1309,1630371792169033826),(1313,114363102478471),(1315,517963990832963606),(1316,202326045237327),(1317,8486466158589753508040),(1319,202317723697231),(1322,139104932995279),(1324,13208413754460270772294),(1329,84122774093854),(1331,136905574195431),(1335,9335174030107010637969),(1337,990895282450432033),(1338,8671005660219488985293),(1339,66526292607008),(1341,1139547611030405333),(1343,9150666037728257966112),(1344,12322934004626561294410),(1346,1121528814205984976),(1347,8486488679886492393677),(1352,139104931954745),(1355,563012082808258592),(1356,1135026966689980494),(1357,131955220676623),(1360,299615947582526591968462864402),(1365,12618036865563303231567),(1366,1058470170803470504),(1369,13825605647),(1370,12322934004626561294350),(1374,136904432885932),(1375,13577366650333239771215),(1377,16712106135),(1380,9187537021628550037684),(1381,16711614581),(1382,14020966784797604806688),(1385,508963937866678304),(1387,113260167282749),(1389,12765664862997775466527),(1390,7181139994),(1399,15975961310915394265102),(1400,1121523315976626377),(1408,14430027929),(1411,1085496717980950733),(1417,16980582581),(1418,127008761258150),(1422,9335137998014275797193),(1424,63475173277808086433841299),(1427,262473514573395310948597170186),(1434,120960977158219),(1444,1085496718383489169),(1448,1121523315976560841),(1449,15503908999),(1455,1139539913106604205),(1457,175930249510944),(1459,21475860512),(1460,136905372786914),(1462,139104932921525),(1464,1139547611097038878),(1466,1139539913106366621),(1467,16711999657),(1468,761196308224721041),(1474,130306826453197),(1484,1135020365459718225),(1499,9150666051479267508390),(1503,1058460275534569670),(1507,136905372786872),(1512,1666430276136091730),(1516,1035941169831927838),(1519,127558852665479),(1521,72845455256526777952116878),(1522,98967590600734),(1527,136905574113449),(1531,9298276032309361516649),(1532,129758144512172),(1546,175925417476121),(1552,8523413693231168536710),(1555,139102986313901),(1566,1117012564556595289),(1574,6174670880),(1580,1657391190910009447),(1581,1085466478122246174),(1586,1116991675178483832),(1587,8671005660219421343883),(1588,199018853261410),(1592,124806650757288),(1603,927840490828922958),(1604,119857236664347),(1611,1085481323140030609),(1612,8671005660219421368459),(1614,911233885738926308899611574316),(1615,5111707026057354508643886771110033),(1619,16107044897),(1620,1360248722520621096),(1625,747746615026352885197634338850),(1628,1058466873409659027),(1638,491552),(1648,76472675473257231524511897),(1656,1024032),(1657,8080601732130087682126),(1658,1024031),(1665,136355146301483),(1666,7416419864085382987921),(1667,1548320),(1678,7859141725703172726934),(1680,1139540462795194525),(1692,10552672637123050078222),(1695,1245217),(1697,981883686357368922),(1701,1135043455740772441),(1707,1139543212648317100),(1708,8671005666816961405067),(1710,1135026961186545691),(1715,138554169589803),(1721,127008761061545),(1728,166041959514126),(1731,14698602643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c60f185410a45 0x32a085c4770061 0x2c046a540cb99e2 0x3bc01a4097812e) (w 0x1fac3b2808b006e 0x25c2ee87f104de 0xb5c5fb8843008e 0xa1452c87450362)) (q (w 0x20dc41e84b30646 0x17ac383882f1086 0x32c67881d10d96 0x6602980190002) (w 0x9fc29181cb13ed 0x185437387030b5e 0x74437d828f0522 0x54027821e806b))) (q (q (w 0x9fc300815713ee 0x1c0c2d782250502 0xa3c14886150336 0x74437d85430c32) (w 0x15bc0fa81d680a7 0x13cc134826d18b2 0x2d4111804c812f 0x116a026c6010cba)) (q (w 0x16241e08281005a 0x74437d85a10e42 0xd1c122402d8226 0x2054491835d13ba) (w 0x11c00281930e6e 0x1e9c644854d03fe 0x22c39b40cb8ffe 0x1e9c02381450326)))) (q (q (q (w 0x56c102880b0ffe 0x22e091880b0196 0xc1425f862d01e9 0x10e461e80410e82) (w 0x201c269842d086a 0x14009849b0116 0x1ffc3d38d5d008e 0x4091880b1006)) (q (w 0x325c16a408b8032 0x12643a187e9062e 0x20b43df881f0326 0x26c463285430d22) (w 0x162065c47f1372 0x340c666828f0522 0x2a043f4833d103e 0x150c348831b0236))) (q (q (w 0xf6402080cb1076 0xc6c23f8819034a 0x20b4421818d0efa 0x102065c1150226) (w 0x6940a983c1082e 0xb3423085d908b6 0x199c0898047138e 0x1a9430c85eb0d72)) (q (w 0x425589090a86 0x6404580cb0032 0x163c408408b8002 0x32e2a689970bfe) (w 0x3fa07ac1e10081 0x272a0a0c3bf123a 0xbf4011850104ae 0xb52011c845079e))))) (q (q (q (q (w 0x1d8412b821905ce 0xa2c011c0230976 0x319406b80388287 0x26c40bf82ff01fe) (w 0x160c3be83011372 0xe3c3d6816108c2 0x1d8c1e683b50b76 0x1c403c87e90e86)) (q (w 0x64c00a80e101c6 0x10430088950736 0x202c3df881f0286 0xe405e80088073) (w 0x11e425a84dc817b 0xa3c14886c508ee 0x33344438079091a 0x1b2c3df881f0a3a))) (q (q (w 0x35e255890903a2 0x245c0f382210b51 0x1c06b84bb106a 0x202c44a8015105a) (w 0x37c020860101c6 0x44218039017a 0x58a01cc08b0032 0xd7c20f8245000a)) (q (w 0x2c742db89d301fe 0x153406589970bfe 0x2d408540058042 0x259c03c828f0522) (w 0x1f740ab81e715ba 0xe6c30c87e10fc6 0xafa010c5430c02 0x55c3d68a110456)))) (q (q (q (w 0x1f843ed87dd0f3e 0x186436580e501c6 0x744300839b0d72 0x12c402085eb0a86) (w 0x159c01080a7000a 0x26b41c989d2800b 0x274a05ec0471422 0x153405e40cb861e)) (q (w 0x51402340bd80e2 0x18640ab8071017a 0x1042f585430d72 0x400c80050046) (w 0x8e03982e0800b 0x1ce2a680cb1189 0x1f843ee879f012d 0x2a6c1cd82b5056e))) (q (q (w 0x25e2f586eb0cce 0x8428e894902ae 0x22c01c80050002 0x14a4301865c8043) (w 0x16dc2cd85970442 0xbac12980ff0782 0x29d4521838f05ae 0x280450884610726)) (q (w 0x1ae40c78041085a 0x11c2a186a50bd6 0x1442698830817b 0x10b4110821312ce) (w 0x63c020891701c6 0x11c00380bd0976 0x1c42f587070c02 0x842a1861902ae)))))) (q (q (q (q (q (w 0x400c8039000a 0xa4455040058116 0x131462c4021851e 0xa4413681390086) (w 0x10e6668887051e 0x1afa028c4bf0281 0x85c3e240bd831e 0xdc5f180ab017e)) (q (w 0x8c3fa839302fe 0x4ec0718a011422 0x5843bf80bd0082 0x1c43e18823008e) (w 0x199c4068895002a 0x150c30c85eb0d72 0xe2011c60101b6 0x14000808b017a))) (q (q (w 0x64011883d01ea 0x4002882f1046 0x11d2002c08b0072 0x9b41d5829d0586) (w 0x2804052835504d2 0x1ad402389c714ee 0x10407182290d32 0x23cc00a807911f6)) (q (w 0x1fa43ee879f02ae 0xe6c35c861901b6 0x17ac2a184ab0c02 0x1882011c5670882) (w 0x7c1ef80f7032a 0x195426c40398baa 0x2f6246896715ba 0x2b72065c7bf106a)))) (q (q (q (w 0x29410989670042 0x1c1c02389c702f6 0x18640ab80cb0bd6 0x10430080e30a86) (w 0x8c05684bb0072 0x147404b80088043 0x262a1861902ae 0x2a02011c05d0c01)) (q (w 0x8a453f854b063e 0x1fa441a883b00f6 0x17640f87bf105a 0x52c10984d31535) (w 0x37c2f58707138e 0x54348800900ba 0x38c2a1861902ae 0x180401080230082))) (q (q (w 0x1e5c21680d68013 0x7c416b83c104a6 0x82436789850726 0x1a942f586b9067a) (w 0x17602080710a86 0x10c3db80bd1061 0x38c004805d0196 0x55c00a80230082)) (q (w 0x180437586191212 0x842f585430956 0xcc45282628013 0x17544b388ed0442) (w 0x8241c784bb106e 0x1fac3a2801f076a 0x55c038808511e6 0x20f447d80f48043))))) (q (q (q (q (w 0x180430c80db0042 0x20bc42188230a86 0x22c00c80010012 0xe4c16f4001800a) (w 0x165008a1108c2 0x26113830d02ad 0x200cc2b91071 0x10cc0ab400199e2)) (q (w 0x60b580008043 0x3384083827705f1 0x4a4069856301d6 0x34fc0ae81b910ba) (w 0x8e00f88a70d2a 0x135a019ca171435 0x3334132828d115e 0x2021c8c5110e))) (q (q (w 0x1124019405d87a2 0xd8a019c5070852 0x141c498837f16da 0x1ec45a831680f7) (w 0x22e213851680f7 0x3fa04bc59104c5 0xab457740a58b7a 0x193427884ab1566)) (q (w 0x2f6000857d00ba 0x6e48481d30035 0x99c30a852d0649 0x602065c4a304d6) (w 0x5646138201034e 0x1d440f780cb00e2 0x1f743cf8205190e 0x13442e6839d0746)))) (q (q (q (w 0x143c28683930bd2 0x428e805d0bda 0x32e05e805d0492 0x2b5c0ac81a7184d) (w 0x79c428845500e2 0xe741028c870fc6 0x114065850d0726 0x2c4c081850f16a6)) (q (w 0x1741248001017a 0x7ec24f80c4808b 0x17b42a186190f5a 0x74437d84c109a2) (w 0x17402280bd8082 0xf342c182cc808b 0x234c42f80dd0b2a 0x19bc03c807f0c56))) (q (q (w 0x8143a884a30cce 0xe9415b87dd0f3e 0x40c2f68249073a 0x179c132805d0002) (w 0x16f441280ff069a 0x2f400080450bbe 0x16f4561404580ba 0xe0416b87570846)) (q (w 0x2140fd863111b2 0x3f40f388e2817b 0x7bc3ac8ad30742 0x1ffc6a18755100e) (w 0x17a404280bd0f4e 0x2f60818b1316ee 0x99c27c86150191 0x7bc21d843704d6))))))) (q (q (q (q (q (q (w 0x1d44643875915a6 0x1f6c3ee87e50f3e 0x40c5898b77017a 0x23244328692817b) (w 0x22042ca886e818b 0x1e403f862b11a6 0xadc25186670cde 0x3143cf82050ea2)) (q (w 0x1d5c07f82d7069a 0x179c2ef82650b7a 0x209405e84c309e2 0x48407940bd8206) (w 0x232437b87db040a 0x1a443808411081e 0x3940e886fb0982 0x150c30c888101c6))) (q (q (w 0x11426880bd0082 0xad2022c00100ba 0x1fac54c829500c2 0x2d9c6ae40618fb6) (w 0x1842f5839b0cce 0x4fc3d64045808a 0x772030c4910082 0x11a44cf876d1372)) (q (w 0x201a05ec7ad08c2 0x16b405e40c580c2 0x76a05ec5b117de 0x2f43d387db0bd6) (w 0x173406284910082 0x2a6c18e40bd89a2 0xe7428d40c5907a 0x1aa062c5ed018a)))) (q (q (q (w 0x314123812311ae 0x402e8045017a 0x137401a804c808b 0x12cc36586d9110e) (w 0x1e7c3f181d1095a 0x42e687e10fba 0x17a405381230736 0x1aa026c4bd0ace)) (q (w 0x119c0ea405d8246 0x134091805d052a 0xe1c42387c4809b 0x1762178b990aba) (w 0x18609180610d7d 0x1360008045009a 0x221c26e80351999 0x203405388050966))) (q (q (w 0x1ffc3d385670b9a 0x200c0e886cb097a 0x425686d919e2 0x18fa035c04d008a) (w 0x3843aa80a784f6 0x1f6c24880410146 0x47c08d84768147 0x1ac0518246817b)) (q (w 0x1360268001008a 0x3742b482910a05 0x27943a882b5182a 0x17ac43c88950cce) (w 0x42d687dd0f3e 0xb6c205406b809a 0x8a41bc854b0296 0x118c027801501c6))))) (q (q (q (q (w 0x2b6c43c88950f7a 0x130437b81230f5a 0x74435286ad0df6 0x1ac02083c90a86) (w 0x1f6a00ac04d008a 0x1163d387ff0482 0x1840004015802a 0x116a00ac045002a)) (q (w 0xca022c1850496 0x2fbc1b1403380f6 0x1362da85b107fa 0x22c2c7839302d9) (w 0x12dc019406194ce 0x33ca019c5070086 0x11cc28380450382 0x10e04787eb0c3a))) (q (q (w 0x1165b18265178d 0x17ac01986670fd6 0x400a815b0086 0x31c41a18b5e8067) (w 0x2d4c6c38b13032e 0x10e286850f02de 0x1bd2035c47f028d 0x2a5c2b788230036)) (q (w 0x11bc0e1407b810a 0x20f4040811101ca 0x321a040c7b7102e 0x10c0b7852f1626) (w 0x179a021c50d0a1e 0x2b241a18b5f157a 0x2db46c387a10686 0x5ba045c0430382)))) (q (q (q (w 0x146c021808b0a7e 0x17fc2af8c868087 0x5bc0cf8d0704b2 0x12dc57884b7039a) (w 0x321a021c0430a36 0xd245ba8529039a 0x17fc42085bf09aa 0x1fac23f86a30bfa)) (q (w 0xad4146829515ae 0x56c02185eb0cce 0xce00a80010066 0x175c58a806301fd) (w 0x1b43ef85a7037e 0x245455683370686 0x10e25c81cd0baa 0x186042806116d1))) (q (q (w 0x14d2031c06d0001 0x6c255408b8256 0x1241ce807b0986 0x40308063010a) (w 0x146a00dc0150066 0x4019801b00da 0x7dc1ae401b802a 0xce408898b1aae)) (q (w 0x863ba894b0041 0x11fc39487730a95 0x2b34411404988c2 0x1c4433387290a96) (w 0x70c41740618bd6 0x2cd418a4063901e 0x184031846100db 0x8623f802080c3)))))) (q (q (q (q (q (w 0x150c34883cb0899 0x4047851a80c7 0x66c1c1860080f7 0x9ac147829108d6) (w 0x33343a8807f00f2 0x449c825b110e 0x17ac333879f0fba 0x8944ba408f80f6)) (q (w 0x73c27b85870b16 0x14dc2cf89ed0ad6 0x2b5c23f85ff0bfa 0x22fc146828f0522) (w 0x3334183807f00f2 0x1f94047804104b6 0x74437586fb00f6 0x1f843ee879f0bd6))) (q (q (w 0x1ee00d801502b6 0x20418d806b08b9 0x18c0ab86bb0226 0x1a4430c85eb0d72) (w 0x16c433b40638a86 0x36c00c406b87be 0xf7c22f88fb0636 0x1ac5b3805c8033)) (q (w 0x256c18d87ba80bb 0xfac212847d05ae 0x5a40958109146a 0x18ac46c866700ba) (w 0x6408981570c62 0xf7c217831302da 0x9e42f04019810a 0x53c151851107ea)))) (q (q (q (w 0x17f425d8593054e 0x862d880e90042 0xddc010804900d9 0x474237806100c6) (w 0x1b2c089811501ca 0xe6c24e83770d72 0x6402085eb03a2 0x1ec00d8001010a)) (q (w 0x2a444434015802a 0x5428d80010033 0x16cc2f1401580f6 0x614125888e8037) (w 0x12645886e48043 0x27d40bc80c1127d 0x4a41748101137e 0x97c19e815d0342))) (q (q (w 0x88c14b878e80bb 0x2d411a800880c3 0x259c56e86010c32 0xf8c30f40098a86) (w 0x340204063810e 0x1ee28880fe80db 0x20628680a50bc5 0x265c46284610e4d)) (q (w 0x12a443e859f09e2 0x1cc1c7408f885a 0x28e1f28b2080e7 0x2964358a7b01fd) (w 0x2b3205ac33d0219 0x17ac388866708ce 0x6c03d85e68183 0x316060878a80f7))))) (q (q (q (q (w 0x2f9202ec05d1971 0x129c3cd40c98546 0x179a047c42d011e 0x199c02240818102) (w 0x1fe407f40458bd6 0x18a2005c00b057a 0x33441440cb8596 0x35e000896e819b)) (q (w 0x3864b9816f033d 0x3fa067c18b019d 0x8840de40e585d2 0xa3429b878f18d2) (w 0x3fc2db85fd0bf2 0x3a61fc8923034e 0x5f2035c06b0921 0x201207ac257150e))) (q (q (w 0x12c07a40f78182 0x65c0c889b68097 0x32e16780ca81eb 0x3f644988ad01fd) (w 0x11a081c3dd025d 0x4083c7990372 0x3bc0bf810e821b 0x1d9c06f8885006e)) (q (w 0x22243918265053e 0x1e543cc8791110e 0x37e00081070002 0x141c980730e31) (w 0x63c0208a771402 0x37c2a188d30f32 0x25c2fd40058002 0xcc2a6828d097a)))) (q (q (q (w 0x221c3cd8265199a 0x14014802b16ce 0x37c02385eb0cce 0x274a002c0010f32) (w 0x290c18d85250a6e 0x26b40208a770726 0x11c25686d9031e 0x1e4c0f3879901be)) (q (w 0x3602014c001000a 0x2424002802900e2 0x1608680010956 0x15ac156835703e5) (w 0x1b9c0d785890ba2 0x32cc30a827f0d8e 0x199c37589090df6 0x744147829104da))) (q (q (w 0x333444385eb0956 0xc9c14389968053 0x2741e4841d08c2 0xcc2a680ad0962) (w 0xaac2bd804106ea 0x147438580290f2a 0x1e6426887810f1a 0xb4a039c001000a)) (q (w 0x28e4441878b08c2 0xaac039879b052a 0x400287990e16 0x142406a8718812f) (w 0x1e6c5ef82951106 0x1e5403980970556 0x134428e870b0052 0x1e343c08799000a)))))))) (q (q (q (q (q (q (q (w 0xa3c05440298002 0x12ac66688871212 0x1e343c084d100e7 0x14014879303ce) (w 0x120418240298002 0xfbc1ad84fd0f16 0x15b44a282ad016a 0xdd41c983b3077e)) (q (w 0x1bac2a186a50f1a 0x79400140978bd6 0x39c0388625041e 0x102c16b801d071e) (w 0x2bc02e878b148e 0xaac04b898d0d62 0x1a540dc88a701f6 0x1e043cc84d11a7e))) (q (q (w 0x1a94002870b00da 0xa425589090a86 0x24c059401d8002 0x124c15840978d2a) (w 0x1e6c38c80d7052a 0x31c155878b012e 0x1a5445383b50ca2 0xa403687991a7e)) (q (w 0x743ca80050e16 0xe4c156401d8002 0x35cc01e84f10156 0xb1a04ecbb709d6) (w 0xfbc30f82ad09fa 0xe3404c80870726 0x31a418d804f06a6 0x25404e84b113ee)))) (q (q (q (w 0x1e641ba8d3f114e 0x12b436c815d0f1a 0x83400b80710362 0x12ac48481e70f2a) (w 0x12ac48480051b02 0x4014801d0f26 0x102c16b8116809f 0x26e462d4087896e)) (q (w 0x8c3c5808701d2 0x150c352806d0126 0x12b436c84ab1212 0x229c1da86950f26) (w 0x26c043878a8047 0x24242a186a500da 0xed400e87930956 0xaac0278029114e))) (q (q (w 0x26e0008799000a 0x7c3588a630145 0x194c13686c0813b 0x122c50e82370a82) (w 0x26c04e878b0e32 0x2b7411081130172 0x8c3cd82950e26 0x34fc34a81b90556)) (q (w 0x79c3c68799000a 0x743c985eb0cce 0x1602780010052 0x183c37084f71939) (w 0xa4403f8079079a 0x96c05788bf051e 0x200c40387a9199a 0x33c2f586eb15b6))))) (q (q (q (q (w 0x16200ec4ab1212 0x2bc14782910506 0x1e2c3588ccd1312 0xc6c260801d0f22) (w 0x12b4499891b0df2 0x289c05280411ab2 0x1474002803b0bd2 0x20ca00ec4bd0a26)) (q (w 0x1040a08421115a 0x99406d80bb10c6 0x1d444386010e8a 0x1f0c6ae880d00e2) (w 0x33c448d86191a72 0x141ba84ad0a86 0x12f428980238a3a 0x1200ec01d0b92))) (q (q (w 0x13e00e80298032 0x2e1429981df08a9 0x44c094892d0912 0x8b41f28103137e) (w 0x7c19e81830b4e 0x1bb202cc0050076 0x319c09d85a702fe 0x99443180510082)) (q (w 0x1c43a280db125a 0x125c42f82b5056e 0x18643338d39101a 0x17242a185eb19e2) (w 0x7402c80050076 0x404046401d809e 0xcf40c1816f0d9e 0x1ec4040404f803e)))) (q (q (q (w 0x1304067807303be 0x12ac13286f91212 0x13c2688887095a 0x13e002803b0af6) (w 0x201a02cc27b0101 0x13c00e408180ca 0x27d427186da809f 0x60c2308c4d0726)) (q (w 0x1401d8513067a 0x8a04dc04f003a 0x13c2e4809b009e 0x15ec0ca89168047) (w 0x24540058aad0682 0x12e42fb81cd16a2 0x1401d801d0046 0xefc5df80fe803b))) (q (q (w 0x34c68e803f0b9e 0x326442e80eb1096 0x1a54006815d0076 0x8e69f827b114e) (w 0x144c00f805d032d 0x1401186950076 0x19c5ba81ec807f 0x16424187b1075e)) (q (w 0x5ac00e404f800a 0xe94215836e80b3 0xd4c4698127164e 0x28742a189790b4a) (w 0x1e5438c848b1412 0x68c14a80590f1a 0x14741ba83c9009e 0x229c34a8d3f00da)))))) (q (q (q (q (q (w 0xfc35380050046 0x93c42e404f803a 0x12e40e68b510016 0xec011803f009e) (w 0x2e00e800d000a 0xe3c198871701fd 0x42a00ec3bf0132 0x4439c81e7015e)) (q (w 0x1e409c801d0e7a 0xa44132807100ea 0x221c2f28909051e 0x7c01d84ab199a) (w 0x46002800b0196 0xa4c29b8d210ecd 0x4436c828d141a 0x4600584ad199a))) (q (q (w 0x1e44118d670215 0xa446788139015e 0x242411c84430bca 0x17242558ccd110e) (w 0x1401d800b0022 0xc0c1714011803e 0x137c156880501e6 0xc427b81e70506)) (q (w 0x74436584770336 0x1fc24683e30cfe 0x17ac375805700f2 0x10449c875c803b) (w 0x259c30080e301ba 0xfe00282250236 0x8e4148801d0271 0xdd466688870bca)))) (q (q (q (w 0xa2200ec4ab1212 0x28dc443891100a6 0x205c0508831019a 0x2424067803f003a) (w 0x173425684ab11ca 0x76008800b000a 0x4dc23b403f8bd2 0x6cc37c83290c2a)) (q (w 0x12b44fb82390522 0x79c4438ccd0062 0x1e4449b878b0f26 0x17a401f87810f1a) (w 0x4400580050b9a 0x1724678801c8023 0xa4405e40118022 0x79c0048031051e))) (q (q (w 0x1adc0c38687199a 0xec00f85d50e0a 0xbba00ec4bb000a 0xa401fcd5d0012) (w 0x242400e80cf19e2 0x76008800b0956 0x7467880190f35 0x359a008c0050022)) (q (w 0x15c039857b01c2 0xec00f810919e2 0x33c2f586eb09a2 0x12dc5a884ab1212) (w 0x19411d401d800a 0x17ac37584d100ae 0xa440b80808053 0x12ac48480cf003a))))) (q (q (q (q (w 0x1cc00c8d66803b 0x1bac2688cf100ae 0x42200cc0050bd6 0x20c40048a37003e) (w 0x2424067801d0032 0x44002803b0956 0xf9431c40198016 0x6542cc401d845a)) (q (w 0xec00f801d032e 0x19c072401d8b62 0x1e4a014c3bf071e 0x643c0878d02a2) (w 0x46005801109a2 0x79c259891100a5 0x2200cc4ab1212 0x5ac00840099aba))) (q (q (w 0x7453d87a2809f 0x34fc00f8188803b 0x139c195813280a7 0x3fc1df851f00de) (w 0x34741318c9f1a0a 0x217411680eb01a6 0x9ec453815d0016 0x440298d3f014e)) (q (w 0xa202bc0050076 0x229c02b80890036 0x140088d3f04f6 0x14e423385f28053) (w 0xc6c304405783ce 0x79c01d8857026a 0x24246c080710f26 0x14008800d0956)))) (q (q (q (w 0x1a9a02cc04f0016 0x3841c984a5010e 0x13ac2788809055a 0x24240d8805916a2) (w 0x12ac01886eb0d4a 0x1425b85eb0a86 0x1e54008806d001a 0x13c005879303ce)) (q (w 0x12ec00e81e880b3 0x14c3c98795001a 0x18a00ec03b0d2a 0x24246c0820d002e) (w 0x15c38d8127024a 0x68c38c828d1386 0x1a9c00e80a70052 0x229c04a805900a6))) (q (q (w 0xec1ba8d3f0d2a 0x1e543c08011000a 0x13c005879303ce 0x10407e88ec8017) (w 0x1c405d844510c6 0x64c44a891b0e8a 0x35744068879095a 0xec1ba87c31046)) (q (w 0x2c52a85130a3a 0x466788005097a 0xdd400281730015 0x221c00c8adc802f) (w 0x23407e86088033 0x7601d83b5075a 0x2242014cb6711d9 0xa400e831b026a))))))) (q (q (q (q (q (q (w 0x237200ec1e70076 0x74436584b301f2 0xa4678882e8053 0x17ac33382ef003a) (w 0x5c00880050016 0x3dc41b401d803e 0x357400c882e8053 0x142e687c31046)) (q (w 0x4400e802919e2 0xc2008c005002e 0x26dc0d880451ace 0x29540108005096e) (w 0x66002800b0022 0x641ba827d048d 0x14005801114aa 0x2c15d80048023))) (q (q (w 0x276449781668033 0xed4028838f0082 0x1804038874501b6 0x208c6ae8d390aa2) (w 0x5c005803b0f86 0x142a186190956 0x2d8c132807a803b 0x2c2f58667003a)) (q (w 0x2c0e38019000a 0xe4025401d8022 0x1f0c00440218976 0x74010802919e2) (w 0x140058011002e 0x95c5c28a848013 0xf942cd85b302fa 0x7c07a804d045a)))) (q (q (q (w 0x1f0c01f401d8076 0x1f7c00e8a55008a 0x44002800b0012 0x144c062879a8013) (w 0x1400584bd0066 0x6406240118012 0x1400880170f36 0xf844b440118012)) (q (w 0x17240f8816f033a 0x27e401d801f0d62 0x5c060879a8033 0x14dc18d80190f16) (w 0x2c49b89e713ee 0x1e4c0f38791000a 0x31200cc0090022 0x6400b879b0042))) (q (q (w 0x24002800b0022 0x5e022879a8023 0x14004801114aa 0x27e452540098016) (w 0x279c09a85370636 0x1574007885c8023 0x1ec00d89fb00ce 0x8c37281e70022)) (q (w 0x9ec006803b10ae 0x229c33683b51a7e 0x2c69f827b178e 0xe02002c009000a) (w 0xbc2004c2110ac2 0x543ca8787073a 0x1dc43f7400b800a 0x3e00080050016))))) (q (q (q (q (w 0xc40ba812d00bd 0x13b427481b10962 0x20c0e7825305ae 0x13c427f800900fa) (w 0x1a9452782ad06b6 0x251437588f711b2 0x17ac2c0854303b2 0x1e343c0851d0e16)) (q (w 0x10b400287710f0e 0x230a004c00b00da 0x13fc6598269051e 0x293c0f382ad0a7a) (w 0x1b942c0894f11ee 0x2c3cc87710012 0x43c3878d0f02 0x2600784d1000a))) (q (q (w 0x2600480010f29 0x3e3c18a311151 0x1a9c1e0834308bd 0x1a9416e870f0a2a) (w 0x152008c06d0a86 0x36c131822f0486 0x260c4c3800f0022 0x1a54002872b02ba)) (q (w 0x12f469f827b10ae 0x4ac4c8400f90ba 0x24409a86a70636 0x1a400786e503ce) (w 0x14395800d10ba 0x215c2c086dd0d2a 0x34fc13d815d0aea 0x176a007c0090016)))) (q (q (q (w 0x34c4258d05007a 0x9ec34a800f01d6 0x3e004800b1a7e 0x12c43728a490a61) (w 0x83427081df03ce 0x1b4002872b05ba 0x1c4c1058ab48023 0x662c088d90442)) (q (w 0xf042f3809f0b39 0xb7413180db0a2a 0x68a00ec5810d9a 0x74036863f0032) (w 0x2a0418d80110362 0x23dc46c86cd001e 0x215c13d8581129e 0x2c036872b1a7e))) (q (q (w 0x2a007c0050012 0x12c45e84011914e 0xba00ccc2104c6 0x23bc10d83e900b6) (w 0x20fc46d85570aa6 0x6c40dd820d03be 0x22c35383c90032 0x57468e80ff0676)) (q (w 0x160447b827b001a 0x1403681d10df6 0x24653800f0162 0x2c34a80691a7e) (w 0xe7415640198022 0x6413084ed09e2 0x2c417d872b10ba 0x440048ca7001e)))))) (q (q (q (q (q (w 0x2c00680051a7e 0x9ec34a815d02ee 0x660058d3f0012 0xdc13180bf045d) (w 0x57400381bf01de 0x79c4e484ee800f 0xbec00c86e5096e 0x160447b80b1000e)) (q (w 0x1a54008800f001a 0x34fc13d8ca7000a 0x7e200cc0090016 0x7f412e811903d6) (w 0x12e40688a19039a 0x7e0ae80050086 0x6c427684f1157d 0x1b5c48486eb041a))) (q (q (w 0x68c002872b0dbe 0x8600586e503ce 0x1a9c2ea808b10b9 0x8451d82750962) (w 0x14395800d05f6 0x2c37281a30d2a 0x3fc037801f0aea 0x6405380b10036)) (q (w 0x57469f869504f6 0x2c0048ca7001e 0x2de45f240098022 0x316c678879b0aee) (w 0x11c01b80ef017e 0x2e00087990012 0x2f941a782730991 0x400486510b8a)))) (q (q (q (w 0x3c15280c8801f 0x2c3288cf10f36 0x1722007c0090002 0x8c405440118002) (w 0x3a462d8ccd110e 0x12b42c086d911ee 0x13443c687810012 0x3c008802703ce)) (q (w 0x409880010016 0x2c0bf81308017 0x10d40a4400b8002 0x9a413682910872) (w 0x221c1bb8ccd0e02 0xe7c3c687810f32 0x143978ab30f0e 0x420c800b0002))) (q (q (w 0x79403e820e8017 0x2dc07386250006 0x25b435289091556 0x4c03685430956) (w 0x1e043cc8047085a 0x2c03680050f0e 0x34fc07d80010f22 0x27cc61040038016)) (q (w 0x1437284b703ce 0x12c4016400d801a 0x14dc0f7899517f2 0x5942f787190a8e) (w 0x25c0d180d70e8e 0x9b4003800d0a3a 0x159c461826504d2 0x1b43c687810f32))))) (q (q (q (q (w 0x12ac30d85eb0e22 0x445386510d2a 0x6fc27540078012 0x23c27884b7001a) (w 0x2400382af10fa 0x43cc806d085a 0x32cc0e28030800f 0x21f40cc8291051e)) (q (w 0x360f384ab1212 0x20c32280b9043d 0x32a43c78add00fa 0x34157826d1162) (w 0x10b4003802703ce 0x1b43c687810f32 0x1e1c255890909a2 0xc00580050002))) (q (q (w 0x52000c00b1a7e 0x8cc18c4003800a 0x149c01a831f0f1e 0x28340f3888709ba) (w 0xcc0f78793126e 0x242b385e916e2 0x1e1c3c687810b9a 0x1b3425686d90f22)) (q (w 0x1e25e80050b02 0x14678879b00d6 0x2e00480010006 0x1722006c29b0185) (w 0x1e0018001000e 0xee442c816f0209 0x5c4537821508c2 0x2dc40d4899f0ab6)))) (q (q (q (w 0x17240008009000a 0x1e1c03b872f000e 0x12b448d80410f22 0xc005858111b2) (w 0x5c44984007800a 0x2400b800916e2 0xe0018001000e 0x4499889304a1)) (q (w 0x68a003c0090066 0x12f4024803319ea 0x1cac04284ab1212 0x2e00280090006) (w 0x3fa007ca6f16e1 0xd0c4498a631a3a 0x12f40ae8b07000e 0x229c0078d3f04f6))) (q (q (w 0x400580030d2a 0x2b2c31e40078012 0x9ec2f587110d4e 0x1e3a008c2951a7e) (w 0xdc403080f1001a 0x4400386e5126e 0x229c007879b052a 0x1e1c3c680090d2a)) (q (w 0x12b436c8bd90f22 0xc03680050016 0x1b5469f40078002 0x400480070006) (w 0x2e049814e800f 0x8fc06c809f1691 0x126418d8049076e 0x242446c86cd010a))))))))) (q (q (q (w 0x215c16e84ab0b02 0x1ec002872b00da 0x240038d3f04f6 0x360008003114e) (w 0x16d4076865106c5 0x2d2404f8bf8801f 0x6c03d854f0aba 0x160436682dd04f6)) (q (w 0x3c42b80050e56 0x445380071a7e 0x46001806d0012 0x316c012802b0279) (w 0x245400e8a7310ba 0x1b4045847d0baa 0x1bc1648d3f04f6 0x229c00483b70d2a))) (q (q (w 0x16aa009c0050e56 0x4c353863d0786 0x1e3c08982210172 0x4437284bb15ba) (w 0x342f582950e22 0x2c0d1800f10ae 0x9ec03d801b0592 0x229c003872b1a7e)) (w 0x42e6800300da 0x9000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h59 h61 h91 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1114 82),(R u98 Z2151 98),(R Z3228 u125 125)⟩,⟨Z318,(R u29 Z1453 29),Z2374,Z3651⟩,⟨Z593,Z1799,Z2670,Z3848⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R Z1983 u55 55),Z2920,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3397⟩,⟨Z398,(R u32 Z1516 32),(R u48 Z2448 48),Z3719⟩,⟨Z633,Z1860,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u82 Z903 82),Z2021,Z2966,Z3994⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,(R u82 Z1319 82),Z2276,Z3498⟩,⟨(R u65 Z441 65),(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z716,Z1894,Z2762,Z3915⟩,⟨(R Z966 u87 87),Z2064,Z3007,Z4014⟩⟩,⟨⟨(R u65 Z237 65),(R u95 (R u91 Z1384 91) 95),Z2329,Z3595⟩,⟨Z519,Z1766,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u48 Z781 48),(R u98 Z1936 98),Z2802,Z3937⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2103,(R (R Z3119 u123 123) u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3318⟩,⟨Z330,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2381 u112 112),Z3670⟩,⟨(R Z613 u108 108),(R u34 Z1811 34),Z2679,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1265 91),Z2226,Z3456⟩,⟨Z403,(R (R Z1548 u93 93) u96 96),(R (R u48 Z2458 48) u64 64),Z3733⟩,⟨Z651,Z1872,Z2732,Z3886⟩,⟨(R u82 Z910 82),(R u48 Z2031 48),Z2978,Z3998⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1328 82),(R Z2299 u61 61),Z3536⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨Z721,(R Z1901 u97 97),Z2778,(R Z3919 u79 79)⟩,⟨(R u18 Z986 18),Z2076,Z3016,Z4081⟩⟩,⟨⟨Z275,(R u32 Z1407 32),(R u48 Z2333 48),Z3615⟩,⟨(R Z536 u27 27),Z1778,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u48 Z786 48),(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),Z3941⟩,⟨(R u29 Z1043 29),(R Z2112 u97 97),Z3177,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4142,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2179,Z3325⟩,⟨(R (R Z351 u79 79) u87 87),(R u32 (R u29 Z1502 29) 32),(R u63 (R u48 Z2392 48) 63),Z3686⟩,⟨(R Z617 u108 108),(R u98 Z1829 98),Z2690,Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),Z2947,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2231,Z3464⟩,⟨(R u1 Z408 1),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2488,Z3743⟩,⟨(R (R Z668 u79 79) u93 93),Z1880,(R Z2749 u119 119),Z3899⟩,⟨Z917,Z2043,Z2992,Z4006⟩⟩,⟨⟨(R u1 Z211 1),Z1337,Z2309,Z3543⟩,⟨Z459,(R u98 Z1740 98),Z2594,Z3793⟩,⟨Z729,(R u34 Z1910 34),Z2783,Z3928⟩,⟨(R u82 Z1000 82),Z2089,Z3086,Z4095⟩⟩,⟨⟨Z300,(R Z1418 u27 27),(R u48 Z2343 48),Z3619⟩,⟨Z547,Z1782,Z2647,Z3830⟩,⟨(R u32 Z791 32),(R u98 Z1950 98),Z2897,Z3951⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1229 u87 87) u96 96),(R Z2195 u59 59),Z3337⟩,⟨(R Z379 u24 24),(R u29 Z1510 29),(R u63 Z2399 63),Z3696⟩,⟨(R u29 Z628 29),(R Z1850 u108 108),Z2697,Z3878⟩,⟨(R u18 Z891 18),(R u48 Z2016 48),(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,(R u18 Z1299 18),(R u48 Z2240 48),Z3489⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2525,Z3758⟩,⟨Z698,Z1887,Z2755,Z3910⟩,⟨(R u91 Z951 91),Z2056,Z2998,Z4010⟩⟩,⟨⟨(R u65 Z227 65),(R u95 (R u91 Z1372 91) 95),(R Z2324 u111 111),Z3582⟩,⟨(R Z510 u66 66),Z1752,Z2610,Z3803⟩,⟨(R Z749 u31 31),(R u34 Z1918 34),Z2793,Z3933⟩,⟨(R u82 Z1011 82),Z2096,(R (R Z3093 u59 59) u64 64),Z4103⟩⟩,⟨⟨(R u23 Z314 23),(R u91 Z1429 91),Z2362,Z3639⟩,⟨(R Z560 u79 79),Z1792,Z2655,Z3835⟩,⟨(R u48 Z795 48),Z1965,(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4127,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),(R u98 Z2152 98),(R Z3229 u128 128)⟩,⟨(R u23 Z319 23),(R u29 Z1455 29),Z2375,Z3661⟩,⟨Z599,(R u34 Z1800 34),Z2671,Z3849⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R Z1984 u55 55),Z2921,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1242 29),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3424⟩,⟨Z400,Z1545,(R u48 Z2450 48),Z3721⟩,⟨(R u29 Z634 29),Z1866,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u82 Z906 82),(R u48 Z2025 48),Z2968,Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1322 82),Z2283,Z3500⟩,⟨(R u65 Z443 65),(R u34 Z1720 34),(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨Z718,Z1898,Z2767,Z3916⟩,⟨(R u18 Z972 18),Z2065,Z3010,Z4015⟩⟩,⟨⟨(R u65 Z238 65),(R (R u91 Z1391 91) u123 123),(R u48 Z2330 48),Z3596⟩,⟨Z525,Z1768,Z2623,Z3813⟩,⟨(R u32 Z783 32),(R u98 Z1937 98),Z2804,Z3938⟩,⟨(R u29 Z1032 29),Z2106,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1141 23),(R Z2166 u108 108),Z3319⟩,⟨Z333,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3680⟩,⟨(R Z614 u108 108),(R u34 Z1813 34),Z2680,Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2006 u111 111),(R (R Z2935 u59 59) u61 61),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1271,(R u48 Z2228 48),Z3460⟩,⟨Z404,(R (R Z1549 u93 93) u96 96),(R (R u48 Z2459 48) u64 64),Z3735⟩,⟨Z653,Z1874,Z2736,Z3895⟩,⟨(R u82 Z912 82),Z2034,Z2989,Z4003⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R Z2300 u61 61),Z3538⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨Z722,(R Z1903 u97 97),Z2779,Z3920⟩,⟨(R u82 Z997 82),Z2077,Z3017,Z4083⟩⟩,⟨⟨Z277,(R u32 Z1411 32),Z2335,Z3616⟩,⟨(R u91 Z541 91),Z1779,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1944 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3947⟩,⟨Z1059,(R Z2114 u97 97),Z3196,Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2185,Z3327⟩,⟨(R (R Z352 u79 79) u87 87),(R u32 (R u29 Z1503 29) 32),(R u63 Z2394 63),Z3688⟩,⟨Z618,(R u98 Z1837 98),Z2691,Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z2948,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1290 18),Z2233,Z3465⟩,⟨(R u1 Z417 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2499,Z3745⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,(R (R Z2750 u119 119) u125 125),Z3906⟩,⟨(R u23 Z924 23),Z2044,Z2994,Z4007⟩⟩,⟨⟨(R u1 Z212 1),(R u95 (R u91 Z1368 91) 95),Z2311,Z3553⟩,⟨Z486,(R u98 Z1742 98),Z2597,Z3794⟩,⟨Z735,(R u34 Z1911 34),Z2787,Z3929⟩,⟨(R u82 Z1007 82),Z2091,Z3087,Z4097⟩⟩,⟨⟨Z302,(R u91 Z1423 91),(R u48 Z2345 48),Z3632⟩,⟨(R u91 Z548 91),Z1789,Z2652,Z3831⟩,⟨(R u48 Z792 48),Z1955,Z2901,Z3953⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1230 u87 87) u96 96),(R Z2196 u59 59),Z3339⟩,⟨Z382,(R u32 Z1513 32),(R u63 Z2401 63),Z3706⟩,⟨(R u29 Z630 29),Z1852,Z2699,Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),Z2017,(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,(R u18 Z1303 18),(R u48 Z2241 48),Z3491⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),(R Z2537 u97 97),Z3759⟩,⟨Z710,Z1888,Z2756,Z3912⟩,⟨(R u91 Z952 91),(R Z2058 u112 112),Z3001,Z4011⟩⟩,⟨⟨(R u65 Z231 65),(R u95 (R u91 Z1373 91) 95),(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z512,Z1754,(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R Z750 u31 31),(R u34 Z1922 34),Z2794,Z3934⟩,⟨(R u82 Z1012 82),Z2097,(R (R Z3094 u59 59) u64 64),Z4104⟩⟩,⟨⟨Z315,(R u91 Z1430 91),Z2363,Z3641⟩,⟨Z565,(R Z1794 u97 97),Z2656,Z3837⟩,⟨(R u48 (R u32 Z796 32) 48),Z1971,(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨(R u82 Z1108 82),(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),(R u98 Z2160 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u23 Z320 23),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2376 u112 112),Z3665⟩,⟨Z605,(R u34 Z1802 34),Z2673,Z3854⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1985,Z2922,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1254 29),(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨Z401,Z1546,(R u48 Z2453 48),Z3722⟩,⟨(R u29 Z637 29),Z1867,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u82 Z907 82),(R u48 Z2028 48),Z2971,Z3996⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1323 82),Z2285,Z3505⟩,⟨(R u65 Z446 65),(R u34 Z1723 34),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z719,(R Z1899 u97 97),Z2768,Z3917⟩,⟨(R u18 Z974 18),Z2067,Z3013,Z4016⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R u48 Z2331 48),Z3613⟩,⟨Z530,Z1769,Z2630,Z3816⟩,⟨(R u48 Z784 48),(R u98 Z1938 98),Z2805,Z3939⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2109,(R (R Z3121 u108 108) u123 123),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2170,Z3321⟩,⟨(R (R Z347 u79 79) u87 87),Z1500,(R u63 (R u48 Z2388 48) 63),Z3682⟩,⟨(R Z615 u108 108),(R u98 Z1826 98),Z2681,Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2008 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1277 91),(R u48 Z2229 48),Z3462⟩,⟨Z405,(R (R Z1550 u93 93) u96 96),(R (R u48 Z2460 48) u64 64),Z3739⟩,⟨(R (R Z665 u79 79) u93 93),Z1875,(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨(R u82 Z914 82),Z2040,Z2990,Z4004⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1332 82),(R Z2302 u61 61),Z3540⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨Z723,Z1905,Z2781,Z3921⟩,⟨(R u82 Z998 82),Z2080,Z3071,Z4091⟩⟩,⟨⟨Z287,(R u32 Z1412 32),Z2339,Z3617⟩,⟨Z542,Z1780,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨(R u32 Z789 32),(R u98 Z1948 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3949⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2115 u97 97),(R (R Z3198 u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4144,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R Z2191 u59 59),Z3328⟩,⟨Z353,(R u32 (R u29 Z1504 29) 32),(R u63 Z2396 63),Z3689⟩,⟨(R u29 Z621 29),(R u98 Z1838 98),Z2692,Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2013 48),Z2958,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u18 Z1293 18),(R u48 Z2235 48),Z3467⟩,⟨(R u1 Z420 1),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2511,Z3749⟩,⟨Z694,Z1882,(R (R Z2752 u119 119) u125 125),Z3907⟩,⟨(R u23 Z936 23),Z2047,Z2995,Z4008⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1369 91),Z2320,Z3560⟩,⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3800⟩,⟨(R Z747 u31 31),(R u34 Z1916 34),Z2788,Z3930⟩,⟨(R u82 Z1008 82),Z2093,Z3091,Z4099⟩⟩,⟨⟨(R u23 Z308 23),(R u91 Z1424 91),Z2354,Z3633⟩,⟨(R u91 Z554 91),Z1790,Z2653,Z3832⟩,⟨(R u48 (R u32 Z793 32) 48),Z1958,(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3220,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1232 u87 87) u96 96),Z2211,Z3341⟩,⟨Z387,(R u32 Z1514 32),(R u63 Z2402 63),Z3716⟩,⟨Z631,Z1854,Z2700,Z3880⟩,⟨(R u82 Z901 82),(R u48 Z2019 48),(R (R Z2964 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨Z184,Z4164,Z184,Z184⟩,(R u18 Z1306 18),(R u48 Z2242 48),Z3495⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),(R Z2538 u97 97),Z3760⟩,⟨Z711,Z1892,Z2757,Z3913⟩,⟨Z953,(R Z2059 u112 112),Z3003,Z4012⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1375 91),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z513,Z1763,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z777,(R u34 Z1923 34),Z2795,Z3935⟩,⟨Z1021,Z2100,(R (R Z3096 u59 59) u64 64),Z4106⟩⟩,⟨⟨(R u23 Z316 23),Z1436,Z2364,Z3642⟩,⟨Z575,(R Z1795 u97 97),Z2664,Z3841⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1979 u55 55),(R Z2911 u128 128),Z3959⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),(R (R Z3226 u125 125) u128 128),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),(R u98 Z2161 98),Z3317⟩,⟨Z322,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2377 u112 112),Z3668⟩,⟨Z612,(R u34 Z1810 34),Z2678,Z3858⟩,⟨Z830,Z1997,(R (R Z2933 u59 59) u61 61),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1259 u27 27),(R u48 Z2224 48),Z3452⟩,⟨Z402,(R (R Z1547 u93 93) u96 96),(R (R u48 Z2456 48) u64 64),Z3726⟩,⟨(R u29 Z638 29),Z1868,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u82 Z909 82),(R u48 Z2029 48),Z2977,Z3997⟩⟩,⟨⟨Z194,(R u82 Z1325 82),(R Z2297 u61 61),Z3506⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z720,(R Z1900 u97 97),Z2776,Z3918⟩,⟨(R u18 Z985 18),Z2070,Z3015,Z4079⟩⟩,⟨⟨Z244,(R u32 Z1406 32),(R u48 Z2332 48),Z3614⟩,⟨(R Z533 u27 27),Z1777,Z2636,Z3817⟩,⟨(R u32 Z785 32),(R u98 Z1942 98),Z2859,(R Z3940 u79 79)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2111 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2174,Z3323⟩,⟨(R (R Z350 u79 79) u87 87),(R u32 (R u29 Z1501 29) 32),(R u63 (R u48 Z2390 48) 63),Z3684⟩,⟨(R Z616 u108 108),(R u98 Z1828 98),Z2682,Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),Z2946,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1286 u93 93),(R u48 Z2230 48),Z3463⟩,⟨Z406,(R u32 Z1618 32),(R (R u48 Z2461 48) u64 64),Z3742⟩,⟨(R (R Z667 u79 79) u93 93),Z1877,(R (R Z2748 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,Z2991,Z4005⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1334 82),Z2307,Z3542⟩,⟨Z455,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3792⟩,⟨Z726,(R u34 Z1906 34),Z2782,Z3926⟩,⟨(R u82 Z999 82),Z2083,Z3085,Z4093⟩⟩,⟨⟨Z288,(R u32 Z1413 32),(R u48 Z2341 48),Z3618⟩,⟨(R u91 Z546 91),Z1781,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u48 Z790 48),(R u98 Z1949 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3950⟩,⟨Z1076,Z2117,(R (R Z3199 u61 61) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,(R Z2193 u59 59),Z3335⟩,⟨(R Z378 u24 24),(R u29 Z1507 29),(R u63 Z2398 63),Z3690⟩,⟨Z622,(R u98 Z1841 98),Z2696,Z3877⟩,⟨(R u82 (R u65 Z866 65) 82),Z2014,(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,(R u18 Z1297 18),(R u48 Z2236 48),Z3488⟩,⟨(R u1 Z421 1),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z2513,Z3756⟩,⟨Z695,Z1886,Z2753,Z3908⟩,⟨(R Z941 u27 27),Z2053,Z2997,Z4009⟩⟩,⟨⟨(R u65 Z226 65),(R u91 Z1370 91),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z498,Z1746,Z2604,Z3801⟩,⟨(R Z748 u31 31),(R u34 Z1917 34),Z2789,Z3932⟩,⟨(R u82 Z1009 82),Z2094,(R (R Z3092 u59 59) u64 64),Z4101⟩⟩,⟨⟨(R u23 Z310 23),(R u91 Z1428 91),Z2361,Z3635⟩,⟨(R u91 Z558 91),Z1791,Z2654,Z3833⟩,⟨(R u32 Z794 32),Z1962,(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3223,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1233 u87 87) u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3384⟩,⟨Z391,(R u32 Z1515 32),(R u48 Z2446 48),Z3718⟩,⟨(R u29 Z632 29),Z1855,Z2706,Z3881⟩,⟨(R u82 Z902 82),(R u48 Z2020 48),Z2965,Z3993⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,(R u82 Z1316 82),Z2247,Z3496⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),(R Z2539 u97 97),Z3762⟩,⟨Z715,Z1893,Z2761,Z3914⟩,⟨(R u91 Z963 91),(R Z2063 u112 112),Z3004,Z4013⟩⟩,⟨⟨(R u65 Z233 65),(R u95 (R u91 Z1379 91) 95),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨Z517,Z1765,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),Z2799,Z3936⟩,⟨Z1023,Z2102,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u23 Z317 23),(R u29 Z1452 29),Z2365,Z3644⟩,⟨Z585,(R Z1796 u97 97),Z2665,Z3845⟩,⟨Z814,(R Z1982 u55 55),Z2912,Z3960⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
