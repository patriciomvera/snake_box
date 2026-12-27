import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2574600 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906513101) (lf 1876014) (lf 9518817198302440800262)) (node (lf 7896026205551489900678) (lf 1654938) (lf 138554706460786) (lf 7896026205551489900678)) (node (lf 94569476931722) (lf 7986667575) (lf 94569476931722) (lf 94569476931722)) (node (lf 103916399648923) (lf 133050571571216) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13355835527) (lf 16309199059) (lf 136351656640566) (lf 13355835527)) (node (lf 102815008776331) (lf 67627280850987) (lf 102815008776331) (lf 102815008776331)) (node (lf 1466419) (lf 8255332459) (lf 1466419) (lf 1466419)) (node (lf 139100906021021) (lf 133051108442136) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10671480971) (lf 119311441748167) (lf 1597552) (lf 10671480971)) (node (lf 1253521) (lf 4501537042520553046098) (lf 1253521) (lf 1253521)) (node (lf 12148170901) (lf 974943) (lf 12148170901) (lf 12148170901)) (node (lf 70372905386032) (lf 10940039198) (lf 70372905386032) (lf 70372905386032))) (node (node (lf 118207768879251) (lf 14564384921) (lf 16242221170) (lf 118207768879251)) (node (lf 1876149) (lf 139104664576213) (lf 1876149) (lf 1876149)) (node (lf 1515577) (lf 3195205) (lf 1515577) (lf 1515577)) (node (lf 118210990497927) (lf 12483584058) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 1597575) (lf 1712327) (lf 16241279022) (lf 1597575)) (node (lf 14563877015) (lf 63229100089443) (lf 14563877015) (lf 14563877015)) (node (lf 15906218155) (lf 4722911483303528562744) (lf 15906218155) (lf 15906218155)) (node (lf 103366643761306) (lf 86871619387416) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5033287691) (lf 133605092909203) (lf 15369453626) (lf 5033287691)) (node (lf 12550627467) (lf 1941613) (lf 12550627467) (lf 12550627467)) (node (lf 100617462112403) (lf 139104664527037) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135011022027194524) (lf 10940022812) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 12013723795) (lf 118761685926086) (lf 14362124374) (lf 12013723795)) (node (lf 1400995) (lf 134156727894226) (lf 1400995) (lf 1400995)) (node (lf 16443220149) (lf 8658067569) (lf 16443220149) (lf 16443220149)) (node (lf 1728707) (lf 13087522846) (lf 1728707) (lf 1728707))) (node (node (lf 118207768879239) (lf 16711885013) (lf 917606) (lf 118207768879239)) (node (lf 56628540203047) (lf 9150688575524852891828) (lf 56628540203047) (lf 56628540203047)) (node (lf 3825639449) (lf 3187075) (lf 3825639449) (lf 3825639449)) (node (lf 7047028807) (lf 1876131) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 1335443) (lf 1712333) (lf 13087719478) (lf 1335443)) (node (lf 32437673631771) (lf 1908965) (lf 32437673631771) (lf 32437673631771)) (node (lf 279249568330498062) (lf 136905641107641) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 4094124077) (lf 102264782405656) (lf 4094124077) (lf 4094124077))) (node (node (lf 13624369291) (lf 14564368595) (lf 133053390143546) (lf 13624369291)) (node (lf 1302559) (lf 130307430383788) (lf 1302559) (lf 1302559)) (node (lf 133603213631667) (lf 16980476092) (lf 133603213631667) (lf 133603213631667)) (node (lf 516127) (lf 13087506460) (lf 516127) (lf 516127))) (node (node (lf 14161436819) (lf 118211594469526) (lf 14362214486) (lf 14161436819)) (node (lf 1384611) (lf 133605831098546) (lf 1384611) (lf 1384611)) (node (lf 4353710855362368028694) (lf 1056881) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 1745097) (lf 10604068894) (lf 1745097) (lf 1745097))) (node (node (lf 118209782145171) (lf 14564270233) (lf 917610) (lf 118209782145171)) (node (lf 92370185240710) (lf 8121147495) (lf 92370185240710) (lf 92370185240710)) (node (lf 101717107875993) (lf 86871082516496) (lf 101717107875993) (lf 101717107875993)) (node (lf 15638143177) (lf 1335408) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 4765048839) (lf 1712273) (lf 12214648886) (lf 4765048839)) (node (lf 10537361547) (lf 531481937547378726) (lf 10537361547) (lf 10537361547)) (node (lf 62125695688721) (lf 136904768684216) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389107741) (lf 15369175064) (lf 8389107741) (lf 8389107741))) (node (node (lf 1171471) (lf 52232775721031) (lf 14362894422) (lf 1171471)) (node (lf 1302681) (lf 576522881690370096) (lf 1302681) (lf 1302681)) (node (lf 8929043885775664726162) (lf 1056863) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 4228243487) (lf 10469851164) (lf 4228243487) (lf 4228243487))) (node (node (lf 47830836387863) (lf 136903762043093) (lf 835685) (lf 47830836387863)) (node (lf 1482921) (lf 112434676557187076642734132) (lf 1482921) (lf 1482921)) (node (lf 101167352135846) (lf 3260709) (lf 101167352135846) (lf 101167352135846)) (node (lf 1630279) (lf 138549069316126) (lf 1630279) (lf 1630279))) (node (node (lf 118209782145159) (lf 14161633435) (lf 16241279088) (lf 118209782145159)) (node (lf 15637749927) (lf 7986896983) (lf 15637749927) (lf 15637749927)) (node (lf 1116994424494424216) (lf 117657408552976) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1663115) (lf 12214255662) (lf 1663115) (lf 1663115))))) (node (node (node (node (lf 1138823) (lf 1062963875027697804) (lf 835630) (lf 1138823)) (node (lf 7896026205551422750854) (lf 14094516378) (lf 138555109113976) (lf 7896026205551422750854)) (node (lf 102266058326154) (lf 2039929) (lf 102266058326154) (lf 102266058326154)) (node (lf 103916399583387) (lf 136349106503696) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 11208417415) (lf 14295916691) (lf 138550679928886) (lf 11208417415)) (node (lf 10671579275) (lf 549498535348551754) (lf 10671579275) (lf 10671579275)) (node (lf 63225878470707) (lf 8255332411) (lf 63225878470707) (lf 63225878470707)) (node (lf 851282596235411612) (lf 136349643374616) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 10671480967) (lf 119311441748119) (lf 16241942642) (lf 10671480967)) (node (lf 86871888822416) (lf 4501537042520553046066) (lf 86871888822416) (lf 86871888822416)) (node (lf 16443154611) (lf 778303) (lf 16443154611) (lf 16443154611)) (node (lf 581699) (lf 10603577374) (lf 581699) (lf 581699))) (node (node (lf 100615985504407) (lf 136903762043081) (lf 16644874360) (lf 100615985504407)) (node (lf 1026919682631073954) (lf 139104664576181) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 3825655833) (lf 3211591) (lf 3825655833) (lf 3825655833)) (node (lf 14430036103) (lf 1597603) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 1204363) (lf 13624729743) (lf 16643981358) (lf 1204363)) (node (lf 14564139161) (lf 125359560868002) (lf 14564139161) (lf 14564139161)) (node (lf 15906349229) (lf 4722911483303528431672) (lf 15906349229) (lf 15906349229)) (node (lf 102816283967642) (lf 10939990040) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403045515) (lf 16309182611) (lf 12483084346) (lf 10403045515)) (node (lf 6862900449933387776138) (lf 68727060930667) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 133602945179827) (lf 16980541676) (lf 133602945179827) (lf 133602945179827)) (node (lf 516155) (lf 10469359644) (lf 516155) (lf 516155))) (node (node (lf 14161207443) (lf 972895731106496662) (lf 15369683030) (lf 14161207443)) (node (lf 1466531) (lf 134156727894194) (lf 1466531) (lf 1466531)) (node (lf 1499191) (lf 1056893) (lf 1499191) (lf 1499191)) (node (lf 1859779) (lf 117658348077086) (lf 1859779) (lf 1859779))) (node (node (lf 118209782161559) (lf 14564368537) (lf 16241279078) (lf 118209782161559)) (node (lf 56628003266567) (lf 9298262528114529304756) (lf 56628003266567) (lf 56628003266567)) (node (lf 3825541145) (lf 3219847) (lf 3825541145) (lf 3825541145)) (node (lf 14564270279) (lf 835619) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1597587) (lf 14027432081) (lf 117659958689846) (lf 1597587)) (node (lf 87421711769739) (lf 1941733) (lf 87421711769739) (lf 87421711769739)) (node (lf 279249568330465294) (lf 136905574121688) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 4094124061) (lf 13087473688) (lf 4094124061) (lf 4094124061))) (node (node (lf 13624500363) (lf 16443416787) (lf 136351925076026) (lf 13624500363)) (node (lf 10671546511) (lf 576522881959002192) (lf 10671546511) (lf 10671546511)) (node (lf 133602945163411) (lf 139104597409980) (lf 133602945163411) (lf 133602945163411)) (node (lf 4228341791) (lf 117658213859356) (lf 4228341791) (lf 4228341791))) (node (node (lf 954862087519248530) (lf 1777753) (lf 133055269191766) (lf 954862087519248530)) (node (lf 1417379) (lf 2007157) (lf 1417379) (lf 1417379)) (node (lf 4353710854812276670486) (lf 3162371) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1745101) (lf 10604118046) (lf 1745101) (lf 1745101))) (node (node (lf 100615985488007) (lf 16711884953) (lf 16241279082) (lf 100615985488007)) (node (lf 3825541159) (lf 8121147479) (lf 3825541159) (lf 3825541159)) (node (lf 136901614297257) (lf 9664053264) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663051) (lf 16241680498) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11208302727) (lf 1728595) (lf 12214681654) (lf 11208302727)) (node (lf 12550643867) (lf 66528037642343) (lf 12550643867) (lf 12550643867)) (node (lf 7583703057) (lf 8389615731) (lf 7583703057) (lf 7583703057)) (node (lf 95509714816837451367415836) (lf 10201382936) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 25840603766799) (lf 4353854988144777773126) (lf 1876163) (lf 25840603766799)) (node (lf 1302673) (lf 1990771) (lf 1302673) (lf 1302673)) (node (lf 8929061900174174208146) (lf 1007735) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 4094107697) (lf 10469900316) (lf 4094107697) (lf 4094107697))) (node (node (lf 47832447000599) (lf 119311441764505) (lf 1876070) (lf 47832447000599)) (node (lf 1876137) (lf 139104933028083) (lf 1876137) (lf 1876137)) (node (lf 101167352135830) (lf 3326245) (lf 101167352135830) (lf 101167352135830)) (node (lf 12027664485213765386246) (lf 1335342) (lf 12027664485213765386246) (lf 12027664485213765386246))) (node (node (lf 6715326495144419672198) (lf 1720522) (lf 16643981424) (lf 6715326495144419672198)) (node (lf 15637881001) (lf 7986896951) (lf 15637881001) (lf 15637881001)) (node (lf 1531963) (lf 9664512016) (lf 1531963) (lf 1531963)) (node (lf 1679437) (lf 12482723886) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1204359) (lf 14027415751) (lf 868398) (lf 1204359)) (node (lf 1253401) (lf 6376054815) (lf 1253401) (lf 1253401)) (node (lf 4094009387) (lf 66528440295481) (lf 4094009387) (lf 4094009387)) (node (lf 103366643826858) (lf 138548129792016) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13355901063) (lf 16309215443) (lf 13087752250) (lf 13355901063)) (node (lf 12550660251) (lf 549498535348551722) (lf 12550660251) (lf 12550660251)) (node (lf 63225878437907) (lf 8255266875) (lf 63225878437907) (lf 63225878437907)) (node (lf 1135011022429913244) (lf 138548666662936) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 12013707411) (lf 119311441649815) (lf 16644595832) (lf 12013707411)) (node (lf 319523) (lf 4501537041969656250418) (lf 319523) (lf 319523)) (node (lf 12685090997) (lf 576527830432333886) (lf 12685090997) (lf 12685090997)) (node (lf 1630403) (lf 100066161770526) (lf 1630403) (lf 1630403))) (node (node (lf 118208171548823) (lf 119311441666201) (lf 16913309820) (lf 118208171548823)) (node (lf 1368103) (lf 139104933028053) (lf 1368103) (lf 1368103)) (node (lf 8120639543) (lf 3285391) (lf 8120639543) (lf 8120639543)) (node (lf 963880284776317062) (lf 14362001443) (lf 963880284776317062) (lf 963880284776317062)))) (node (node (node (lf 1335435) (lf 114362766901390) (lf 16912449582) (lf 1335435)) (node (lf 7969822186296669536392) (lf 958565) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8707709976289488486540) (lf 4722911483302723125304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1548349) (lf 10200924184) (lf 1548349) (lf 1548349))) (node (node (lf 11476787339) (lf 8929188018558074372242) (lf 12483117114) (lf 11476787339)) (node (lf 1286173) (lf 139104127393965) (lf 1286173) (lf 1286173)) (node (lf 133603213615283) (lf 139104597409980) (lf 133603213615283) (lf 133603213615283)) (node (lf 516151) (lf 100066027552796) (lf 516151) (lf 516151))) (node (node (lf 12013756563) (lf 118761685926038) (lf 14362132566) (lf 12013756563)) (node (lf 1859747) (lf 134156727763122) (lf 1859747) (lf 1859747)) (node (lf 65424767508519) (lf 8658034801) (lf 65424767508519) (lf 65424767508519)) (node (lf 11953940565911115726914) (lf 15369224222) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 100615985488019) (lf 136903762026649) (lf 16643981414) (lf 100615985488019)) (node (lf 88859811120682653817520134) (lf 9298276040562678857908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8120639513) (lf 83572547584016) (lf 8120639513) (lf 8120639513)) (node (lf 14564335817) (lf 1335398) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 873787397950750854) (lf 1712329) (lf 12214640694) (lf 873787397950750854)) (node (lf 10671595675) (lf 2007269) (lf 10671595675) (lf 10671595675)) (node (lf 3288719377) (lf 136905574121656) (lf 3288719377) (lf 3288719377)) (node (lf 8389107771) (lf 117657945423896) (lf 8389107771) (lf 8389107771))) (node (node (lf 774704907479523466) (lf 16443449557) (lf 138550948364346) (lf 774704907479523466)) (node (lf 87421510402190) (lf 576522881959002160) (lf 87421510402190) (lf 87421510402190)) (node (lf 133603213598867) (lf 1056891) (lf 133603213598867) (lf 133603213598867)) (node (lf 4228309039) (lf 15369207836) (lf 4228309039) (lf 4228309039))) (node (node (lf 1237015) (lf 66526426882073) (lf 136353804124246) (lf 1237015)) (node (lf 1482915) (lf 68727597867123) (lf 1482915) (lf 1482915)) (node (lf 101717107957911) (lf 3350935) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876181) (lf 133051511095326) (lf 1876181) (lf 1876181))) (node (node (lf 118208171532423) (lf 136903761928345) (lf 16643981418) (lf 118208171532423)) (node (lf 12416524455) (lf 8121147447) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297241) (lf 100065222246416) (lf 136901614297241) (lf 136901614297241)) (node (lf 1679563) (lf 16644333688) (lf 1679563) (lf 1679563)))) (node (node (node (lf 10134610055) (lf 14430150867) (lf 12214730806) (lf 10134610055)) (node (lf 102815008776339) (lf 136904835670185) (lf 102815008776339) (lf 102815008776339)) (node (lf 11879678096) (lf 8389615723) (lf 11879678096) (lf 11879678096)) (node (lf 139100906021045) (lf 10201415704) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 9731956875) (lf 4353854988144777773078) (lf 1597542) (lf 9731956875)) (node (lf 1286297) (lf 67627817787491) (lf 1286297) (lf 1286297)) (node (lf 12416622771) (lf 1007711) (lf 12416622771) (lf 12416622771)) (node (lf 70372905418808) (lf 136349911810076) (lf 70372905418808) (lf 70372905418808))) (node (node (lf 47832447049751) (lf 14564384969) (lf 1876074) (lf 47832447049751)) (node (lf 1482925) (lf 136905641320661) (lf 1482925) (lf 1482925)) (node (lf 101167352037526) (lf 3162407) (lf 101167352037526) (lf 101167352037526)) (node (lf 14430052551) (lf 12214255651) (lf 14430052551) (lf 14430052551))) (node (node (lf 7895918115861830975622) (lf 14094516378) (lf 16912449648) (lf 7895918115861830975622)) (node (lf 1400875) (lf 7986798679) (lf 1400875) (lf 1400875)) (node (lf 4501284810151336230938) (lf 9664544784) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 14027432139) (lf 1597486) (lf 14027432139) (lf 14027432139))))) (node (node (node (node (lf 1335431) (lf 1712331) (lf 917550) (lf 1335431)) (node (lf 12416393367) (lf 1769680) (lf 12416393367) (lf 12416393367)) (node (lf 12684992683) (lf 4722911483303528562776) (lf 12684992683) (lf 12684992683)) (node (lf 103366643826842) (lf 85772107743256) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13356032135) (lf 14430134419) (lf 117660227125306) (lf 13356032135)) (node (lf 12550627475) (lf 549497984988561450) (lf 12550627475) (lf 12550627475)) (node (lf 102816619602099) (lf 2072701) (lf 102816619602099) (lf 102816619602099)) (node (lf 1135011022429847708) (lf 86871887822876) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 10403111059) (lf 118211661586583) (lf 16913031292) (lf 10403111059)) (node (lf 1368227) (lf 134706483585203) (lf 1368227) (lf 1368227)) (node (lf 16443187381) (lf 8658067577) (lf 16443187381) (lf 16443187381)) (node (lf 1663171) (lf 102265185058846) (lf 1663171) (lf 1663171))) (node (node (lf 100615582834823) (lf 136903762043033) (lf 868454) (lf 100615582834823)) (node (lf 56628003282983) (lf 139104933028021) (lf 56628003282983) (lf 56628003282983)) (node (lf 66524279136281) (lf 3342709) (lf 66524279136281) (lf 66524279136281)) (node (lf 5436416071) (lf 14362632278) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 1597579) (lf 1712209) (lf 102266795671606) (lf 1597579)) (node (lf 1269787) (lf 1876195) (lf 1269787) (lf 1269787)) (node (lf 279249568330498086) (lf 136905641238713) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 4094124085) (lf 100065759117336) (lf 4094124085) (lf 4094124085))) (node (node (lf 11476885643) (lf 7852433491) (lf 12483166266) (lf 11476885643)) (node (lf 12684861595) (lf 138554371768524) (lf 12684861595) (lf 12684861595)) (node (lf 102816619585683) (lf 16980541628) (lf 102816619585683) (lf 102816619585683)) (node (lf 516143) (lf 102265050841116) (lf 516143) (lf 516143))) (node (node (lf 14161240211) (lf 118761685827734) (lf 14362165334) (lf 14161240211)) (node (lf 10773348927599370633250) (lf 1099011914909499570) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 4353710855362368126998) (lf 1056889) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1679561) (lf 10604036126) (lf 1679561) (lf 1679561))) (node (node (lf 118208171532435) (lf 16711885001) (lf 16912449638) (lf 118208171532435)) (node (lf 100616656707719) (lf 8121147507) (lf 100616656707719) (lf 100616656707719)) (node (lf 136901614297269) (lf 85771570872336) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638077641) (lf 1335402) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 2617368583) (lf 14027399313) (lf 15369420854) (lf 2617368583)) (node (lf 10537361555) (lf 531481937547378758) (lf 10537361555) (lf 10537361555)) (node (lf 7583703087) (lf 136905573990584) (lf 7583703087) (lf 7583703087)) (node (lf 68723570860061) (lf 10201374744) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 918820095555379338) (lf 1761367) (lf 14362001475) (lf 918820095555379338)) (node (lf 1302685) (lf 576522881958805552) (lf 1302685) (lf 1302685)) (node (lf 6863008549520194945170) (lf 1056887) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 4228309023) (lf 10469818396) (lf 4228309023) (lf 4228309023))) (node (node (lf 30238650343447) (lf 14564384981) (lf 138552827412566) (lf 30238650343447)) (node (lf 1417385) (lf 66528306159701) (lf 1417385) (lf 1417385)) (node (lf 100617327796375) (lf 3178789) (lf 100617327796375) (lf 100617327796375)) (node (lf 1026937276964864194) (lf 136350046027806) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 118209782210711) (lf 9150562459341049888920) (lf 16912449642) (lf 118209782210711)) (node (lf 11342766217) (lf 7986896999) (lf 11342766217) (lf 11342766217)) (node (lf 833265998702641304) (lf 102264245534736) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 13758980235) (lf 16912769148) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 11208351879) (lf 118211795902611) (lf 133053121708086) (lf 11208351879)) (node (lf 10671579283) (lf 128108407095464) (lf 10671579283) (lf 10671579283)) (node (lf 11879645328) (lf 8389615675) (lf 11879645328) (lf 11879645328)) (node (lf 139100906021037) (lf 10201464856) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 9731956871) (lf 4353854987594686316566) (lf 1597546) (lf 9731956871)) (node (lf 1286289) (lf 67627817787475) (lf 1286289) (lf 1286289)) (node (lf 12685058227) (lf 1007679) (lf 12685058227) (lf 12685058227)) (node (lf 70372905418800) (lf 138548935098396) (lf 70372905418800) (lf 70372905418800))) (node (node (lf 100615582834835) (lf 16711885015) (lf 1876080) (lf 100615582834835)) (node (lf 1876141) (lf 136905641320629) (lf 1876141) (lf 1876141)) (node (lf 100617260679318) (lf 3277117) (lf 100617260679318) (lf 100617260679318)) (node (lf 13490512007) (lf 12215148598) (lf 13490512007) (lf 13490512007))) (node (node (lf 7896026205551489900690) (lf 1720474) (lf 136355683172466) (lf 7896026205551489900690)) (node (lf 58827831894059) (lf 7986798647) (lf 58827831894059) (lf 58827831894059)) (node (lf 4501284810151336165402) (lf 9664593936) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 15906480331) (lf 14362001454) (lf 15906480331) (lf 15906480331))))))
set_option maxRecDepth 65536 in
private def p2574600 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121608d811706e5 0xae2243c2f1052d 0xec08842b9890a 0x122e08a81c08913) (w 0x75a246c11b0381 0xbc4183426584ca 0x6b41fc448f8536 0x5b40e04491835e)) (q (w 0x125607a815a8927 0x56a24bc2f10689 0x85c0eb449982c2 0x3a408742138426) (w 0x126e0988184842f 0x113224ec1170381 0x115224fc2f105e6 0x127e24f846d05fa))) (q (q (w 0x128617983010841 0x128422a82f50825 0xbc417a84188943 0x108417f846c8947) (w 0xa6c15c44a38946 0x129607f81108573 0x129e0d781ab07f5 0x12a606581350029)) (q (w 0x43a255c0770169 0xa6c18644ad822e 0x12c61788347095f 0x6fa259c13d026d) (w 0xf9c00a44b58362 0x6ac0df44b78872 0xfdc22380148973 0x10941f080148977)))) (q (q (q (w 0x10960fa828087c3 0x75a12dc25b04c9 0xa1422b42658422 0x4c05544bd87b2) (w 0xfa400a400f801e 0x71c0e4827a87d3 0xa4c14a832a897f 0x10441ef80148983)) (q (w 0x104c0b2845487bf 0x112c1f380e28987 0x11941fb80e287cf 0x33c1aa835a87ef) (w 0xd6e0fc828086ab 0x9cc262c2db062d 0x132614a82ca898f 0x89c12644cb851e))) (q (q (w 0x31c065815e899b 0x7140e48250899f 0x134e16d82ca89a3 0x13561e1828507fd) (w 0x112a0f2c1c503c9 0x9ea26bc3cd050a 0xa1421c44d983f2 0x64c1df44db8792)) (q (w 0xc6c1a243bf832a 0x10ac0c983b689bb 0x6c40d783c289bf 0xf5c142845489c3) (w 0x6c60d881c089c7 0xf6e1ed83fd0029 0x133e26884cf0029 0x13961ea828907a1))))) (q (q (q (q (w 0xb22029c14100a5 0x44a0a0c28f052a 0x31c07844e78372 0xbf417b845281e3) (w 0xa4414a831489d3 0x13b616a830a89d7 0x6f2277c05b02a1 0x95418544f18332)) (q (w 0x65e0cb817e89e7 0x13d609e8145030d 0x61c0c581070201 0xd5c1b4835289ef) (w 0xf5a000c0cf0002 0x5421a9c3d905aa 0x58c0a844f982ce 0x13f60c681bc89f7))) (q (q (w 0x13fe0b181650745 0x9fa280c16507f1 0x59c1854503814a 0x141e0b281c08a0b) (w 0xd0c19c81930379 0xb4c0c6832e8a13 0x143611a82e88a17 0x53a287c0e90225)) (q (w 0x92a288c16700ae 0x186009825b00c2 0xcc4195814905d1 0x144e119822c84b7) (w 0x6fa28ac2a90661 0x7241414517831a 0xb4c1854519838e 0x147602183da8a37)))) (q (q (q (w 0x62c27bc0c909ed 0xd0c19c848c8a3f 0x101c08a837e891b 0xdfa290c11706ff) (w 0xce4257437f890a 0x95c0eb44858682 0x12be128824d03ba 0x148e12e81dd049d)) (q (w 0xada141c2250505 0x125407845258556 0x8c0138250892b 0x7c013820c8a4f) (w 0xd0c19e81968a53 0x95c12e81d6832f 0x14ae0f1825084bb 0x13e61a1834109f1))) (q (q (w 0x92a296c26f03ad 0x35c0bc424b84ba 0xc640a382ea8a5f 0x3fc0cb41478626) (w 0x47c06b811c832f 0x47e0fa820c823b 0x14c614382050491 0x13e2299c29b0569)) (q (w 0x3ec14f44f981d2 0x100229ac313062e 0x8541324537832e 0x14e624a815e84cb) (w 0xe2e1c9838b0029 0xb32104c2090491 0x34400a451b8a36 0x14ee098815e81a3)))))) (q (q (q (q (q (w 0x62a089c1190225 0x8d4195453d8262 0x150616d832a8a7f 0x9fa145c28f0515) (w 0x64c25c45438442 0x151e1fd83ab0a8b 0x152619f83350379 0x3ee18980fb062d)) (q (w 0x8f22a5c03b06e9 0xb422a6c33d0676 0x2440bf454f8262 0x5fe1a584f08123) (w 0x13c60a182c705d1 0xd122a8c34f0379 0xaac151455386a2 0x9ac0eb4555863a))) (q (q (w 0x9a4296427184e2 0x125e24b84028a5b 0x5722abc1310595 0x101a2acc0ef02e2) (w 0xa6c243455b891e 0x157602080b4890f 0x100a2afc0b909c1 0x94126455b8ab6)) (q (w 0xbf41a245618492 0x159612f85348ac7 0x3c22b3c25f050d 0x15a60ac815b0046) (w 0x14d22b5c1ff04f5 0x804143456d8466 0x75c296856c8adf 0xb7c09582ca8adb)))) (q (q (q (w 0xd242a0840c85bf 0x3e607c829e8ae3 0x50c17645738632 0x6f22bac2c905a2) (w 0xd34183457782da 0xffa183c29b05e2 0x4c424845638ac6 0x2942534579894e)) (q (w 0x156c205457b89c2 0x15fe0b181c08afb 0x15c62b8834d0815 0xa2a022c04500a5) (w 0x32c09d4053819a 0xa2e14a82e88277 0x4e2174c29505d5 0x32408041398196))) (q (q (w 0x8b60e4822c8203 0xbb209bc0cb026d 0x32408142eb852a 0xac614982b08207) (w 0xaba14fc291053d 0x32c25942af8526 0x106020851c85db 0x1432259c1c90a25)) (q (w 0xa54278450d852a 0xa3614682d889e3 0x76a076c0c501d9 0x19c2ac41db8386) (w 0x12be26884ae85b3 0x53a288c1b70a21 0x6cc048414f836e 0x6ce1a584dc8123))))) (q (q (q (q (w 0x33a26ec3010689 0xd64067435786ae 0x7361b081cc819f 0x7321acc36906b9) (w 0xd9406741cd86d6 0x31e0638014819f 0x5206ac0d50029 0x32400a40cd819a)) (q (w 0x32e06580148193 0x52069c0d30029 0xfb400a435d8782 0xd961f9801486c3) (w 0x521b4c3f10029 0xfd400a436b8752 0x561f780148753 0x38a003c00701c5))) (q (q (w 0x44071400d801a 0x38e1f180e28023 0x14a1e0c43b07d1 0x8cc27843e38396) (w 0x3360e580cc87d3 0xd72071c43b01c5 0x10f41b0435d8792 0xd96221836486c3)) (q (w 0xdaa1b4c44106d1 0x11141d4436b8762 0x5621f80148753 0x144215cc34d0571) (w 0x157c1c643b185ea 0xd1c2ad849704aa 0x6ee0dd8308868f 0x8d4184c207050d)))) (q (q (q (w 0x88416483c984f6 0xff4029840103ae 0x6e00d80f087db 0xfbe00680070195) (w 0x4021f8c16d0a11 0x12c29c43f3805e 0x13c28f43f5800a 0x65425c443b8016)) (q (w 0x13c61088286888b 0x9ea280c5010615 0x7dc140450983ea 0x8c03e83db014a) (w 0x9dc188815902b6 0xa1c25384910abe 0x14c2bc82cb0422 0x8941f681d307fa))) (q (q (w 0x17411e44a78456 0x94c13b80b90786 0x4c41fc8211050e 0xbf410d83ed03a6) (w 0x1446201822507fe 0x22c044815b0a01 0x844143825304ee 0x14c28882cb05a6)) (q (w 0xffc17e81d307fa 0x100c1f68509044a 0x29421245018816 0x1424112850109aa) (w 0x8942b1450187da 0xfb428484a70806 0x101428083fb064a 0xa1c05c8276894f))))))) (q (q (q (q (q (q (w 0x74c25384d50422 0x129e1f68509044a 0xf0c0fa80410419 0x8ec11e81d900b2) (w 0xf0e108823b85fa 0x2ec052837f0a8d 0x13540fa8281016e 0x94c139838d0786)) (q (w 0x8ac1ff84a709e2 0x100c284821b044a 0xd3c20543c387da 0x101a278c3c3094f) (w 0x1032280c2010ae2 0x142616482db0696 0x142410d822b0475 0x94c13983ff071a))) (q (q (w 0x13c428082870ace 0x14c20183c30672 0xb4211dc3ed07fa 0x53a1e1c2cb0466) (w 0x42c158414f80ba 0x4021f6c32b065e 0x6640df44f1805a 0x4400383da8a03)) (q (w 0x13dc29e4509801a 0x15341a244f78262 0xa24160451180b2 0x144e0b1817e8583) (w 0x1476039806d07b5 0xc2a2a3c233065d 0x9ea285c1bd0a16 0x156610e85318a62)))) (q (q (q (w 0xd1a2adc20704f5 0x10321a3c33f05aa 0x156c119834707da 0x1024143855907fe) (w 0xff420081d70476 0x156616a8306868f 0xd1c118857b04fd 0x102c1fe840103ae)) (q (w 0x10141908344868f 0x157e11d840905de 0x102a2b8c1610381 0xcba1a3c3470abe) (w 0x1a41ed44fd89fa 0x2e426a824b00c2 0x1232030c40107fa 0x1841c6806982da))) (q (q (w 0x864102840706e6 0xa1c13d827f0062 0xdcc034840680c3 0x135405c80bb071a) (w 0x102a030c061043a 0x2541fd83ab07e2 0x135413f838d014a 0x18412b823104d6)) (q (w 0xff420081d7068e 0x15b413d40618816 0x1841348287040e 0x1861fe840103ae) (w 0x9ea034c2e507d9 0xfd2102c21b03e6 0x524145424b80a2 0x9ae18384028293))))) (q (q (q (q (w 0x52619581490661 0x14221a3c0b709c1 0x14fc0a443738802 0xfc617182ca8757) (w 0xfd60c5819f0201 0x61a284c1610379 0x4fc09c453f8136 0x75a2afc18b0312)) (q (w 0x4b4165456d83c2 0x13c116412d85c6 0x14421d45798502 0x15ee09881588877) (w 0xd122c0c37f0381 0x784127458385ee 0x57409e813a8b0b 0x9640eb413d82be))) (q (q (w 0x9b40eb425984c6 0x15e413d426384ea 0x25e04b827e84db 0x9d6173819d065d) (w 0x6140c4804d0271 0x100c2c184088af3 0x161e097815e8b07 0x1860e881d300c1)) (q (w 0xba20fec1fd0acd 0xcc214fc29f01b2 0x8ac1684589855a 0x1636085832e8b17) (w 0x9b22c7c131030d 0xb9429a459183ea 0xf41ed459383a2 0xbdc2014595807e)))) (q (q (q (w 0x1a603481d68b2f 0xd122ccc1d30b21 0x102420283210b2e 0x7360e683628b2f) (w 0xb3c1b1c18104fd 0xb3e1708221065e 0x82e128820b04f9 0x153204bc22b012d)) (q (w 0xb6c2be425180ba 0xc940be427d85a6 0x1094047818107f6 0x63408581210562) (w 0x1014195832f0596 0x1412029c05304fa 0xc742c1417d85aa 0x102a13ec40d080a))) (q (q (w 0x101418e826f092e 0x125e13e823b081a 0x158c11281dd0491 0xc7413e823b092e) (w 0x77620684050806 0xa1c12980530b2d 0xff4030826503ba 0x14411640538802)) (q (w 0x9a411d859080c3 0xff4137852d04be 0x84429641dd8802 0x14c0ee84a68477) (w 0xd24034840c83bb 0xa1c1088215080e 0x774253840107fa 0x12c063405380a6)))))) (q (q (q (q (q (w 0x78c12741dd8046 0x100e18e841a84fb 0x82a202c0fd0221 0x5b4210420b844e) (w 0x129e08d8544892f 0x6fa282c11b037d 0x341ef4563822e 0x15f600384170022)) (q (w 0x160e11a82310591 0x9ea2c8c13f065d 0x15f22cbc281009e 0xf41ef457d882e) (w 0x12a42c5459b807e 0xa922cec41107be 0xfc10642a581fe 0xa7c29a403f83c6))) (q (q (w 0x58c0de4147828e 0x167e02480ca853f 0xb441648143026d 0x168e11282d08b43) (w 0x894164814305a1 0x169409b82d08b4b 0x46c22245a7844a 0xd0c19c857e8b53)) (q (w 0x14ac118824e8b57 0xce40df45ad83c6 0x1bc1c545af8686 0x4ec0ad406f872a) (w 0x4f407880d901ea 0x3ac07380008b63 0x39e08b84b88003 0x3ae0e181cd03b5)))) (q (q (q (w 0x4f20e1c1170afd 0x4420e6c5b1003e 0x1b425b41db822e 0xfd40c3457f80e6) (w 0x16ce1f182ca87eb 0x12e22dac57f0169 0x1cc2cf45b78672 0xe522cfc15d02b2)) (q (w 0x151c13f45b982da 0xcf41a082c08a8f 0x7ae0f581e48b77 0x124e1a183390925) (w 0x8f22dec2890585 0x11f22dfc05d0602 0x89416445c186a2 0x3400383e08b87))) (q (q (w 0xd722e2c0110852 0x441e68007001a 0x67c2bc43cd879a 0xcae2c6832a8af3) (w 0x28c03b809f099d 0x171e03b84ce8b1b 0xdca10fc21f03ad 0x4e40c54373835e)) (q (w 0x172e16d832c8b93 0x1ea2e6c04b04fd 0x3e203dc24d0ac2 0x173e18a831703e2) (w 0xba411a81d10ae5 0x26414042358b9e 0x15ce08b853285d3 0xcba018c0310155))))) (q (q (q (q (w 0x26c13f45cf828a 0x174e17b82968ba3 0x6960d280dd034d 0x69e21982550721) (w 0x50c16380510275 0x27c05180c68bab 0x176626784b68baf 0x4ea2edc3e305a1)) (q (w 0x17760ae81590092 0x12ac050809d0bb1 0x46c15b409d80ee 0x17860d684128bbf) (w 0x7722f1c515056d 0xa4407c41dd8392 0x15fe03b857e81f3 0x1492222c34b0889))) (q (q (w 0x441f745258692 0x16fe14285be87df 0xa922dac4ab0b69 0xd342b942a5864a) (w 0x15d60a085748ae7 0x16a22c9c1d50b25 0x6b40e145a986a2 0x76e0d781da8387)) (q (w 0x1272000c0c50001 0xa1428840c5835e 0x1fc00280808a23 0x20607183ee80ff) (w 0x3120e1c3510385 0x42415840c586a2 0x171621485c487df 0x17961e182eb0595)))) (q (q (q (w 0x179e00180050155 0x4ea2f4c13f02b5 0x740ae413b809a 0x13e02782d08bd7) (w 0x2d40ad81430275 0x17b6026827e8277 0x68c19745ef80a2 0x3400883a88be3)) (q (w 0x115a2f9c463000e 0x9322fac45305aa 0x11c0c345f78466 0xfce1f981868bf3) (w 0x118c23082d508c9 0xabc01b810c8bf7 0x3400880cc806f 0x612086c28f000e))) (q (q (w 0x49c04042af81fa 0x17fe14482c48bfb 0x180623e82d508f1 0xa1a067c0cf06bd) (w 0x15821afc1f50a5a 0x2a40c54603844a 0x15ec011815a8c0b 0x17f40ad46078262)) (q (w 0xcba011c02301de 0x7c2f545fd87d2 0x7bc0f683188bd7 0x77e0ef820c83db) (w 0x13ba0f7c0470315 0xcc141416782ce 0x66428244ef805e 0x1ba282c3430672)))))))) (q (q (q (q (q (q (q (w 0xb32037c23700ea 0x1c00a46098876 0x182e22e8011001a 0x183600880070191) (w 0xc52152c2890549 0xc84216431585b6 0x15c1ca460f8646 0x164209461180ba)) (q (w 0x11b2308c611071e 0x9fa309c42101d2 0x1740a84615844a 0xaf615e82988c2f) (w 0x6c230cc02302b9 0xa44189461b822a 0xd3c23d4291852a 0x374297431386a2))) (q (q (w 0xcdc18282b48a5f 0xc16033815c856b 0x43c088801701d9 0xc5a00bc35706b2) (w 0x6ac1a240ed84e6 0xd660d5851686af 0xa3228bc265050d 0x131c261422f845e)) (q (w 0xc94227428d82c2 0x131e16d832e8987 0x11121abc32506ad 0x45c228461d822e) (w 0xffc21384450c3f 0x83c292462188ae 0xb0c11782c48a4b 0xb0e0288136845f)))) (q (q (q (w 0x131a162c6110795 0xd442284623831a 0x58c14683948c4b 0x17c25b428d8826) (w 0xb9e17385908c4f 0x8ba314c18d0969 0x41aa812506ce 0x129408780f30052)) (q (w 0x13a414481c1054e 0xf94224843708a6 0x131c07f83250356 0x113425c8191031e) (w 0x114408b8303064e 0x5140ac4001889e 0x9c41434029827e 0x8be1a78356824b))) (q (q (w 0x14ca153c1330b15 0xd3c178829b0376 0xc9e29685168377 0x145a1aac59905ca) (w 0xd6400043578b26 0x109a000c45106a2 0xad40e0422f845e 0x63419882a9045e)) (q (w 0xffc228844f01ce 0xd3c31084270356 0x187c1ff40e788aa 0xffa073c0e7045f) (w 0x39c31084270002 0xd641984001845e 0xce422685730552 0x1884000845107fe))))) (q (q (q (q (w 0xd5419740e7884e 0x12e40c68623056b 0x39c22a84390896 0x419c8621084e) (w 0x4542834001845e 0x62c08381a881cf 0x2a406341a9830e 0xd5608a84b4845f)) (q (w 0x11ca067c0cf0335 0x53a0cdc31d0636 0xd9e09083598602 0x10621f2c31d0845) (w 0xe3a1ffc30105fa 0xe2221bc4ff092e 0x10e611b861100b6 0x1832224c1af0719))) (q (q (w 0x53a071c0e3001a 0x59424e414f82ca 0x101620281848897 0x5621f9c3f30309) (w 0xc8422e4497818e 0xeec0cc847c894b 0x125a27fc1bd093a 0x18a419844978196)) (q (w 0x112e1a7844a8b17 0xf520a7c2f3029d 0x9d409c460d8642 0x17e02f835c84eb) (w 0x184623e831d08e1 0x15f62be81650be5 0xffc22682ff0825 0x1c008836a87ff)))) (q (q (q (w 0xbe4235400d801a 0x6fa008c4e9089a 0xbc41e7436b835e 0x3dc00d44e987ae) (w 0xbec17b84188037 0x1714192860a81ef 0x10c419284728b8b 0xc8422744318c1e)) (q (w 0xc8423b461f88a6 0x10cc19284748c43 0xf4419283c68c47 0xc7e18f842c8c53) (w 0x10b6192831d0869 0x18ae20783250835 0x18b61e8831d07b1 0xf42317c2f708cd))) (q (q (w 0xbcc1f3460d8c1a 0xc7e216831e8c63 0x10ba319c08109a5 0x14ea31ac471064a) (w 0x18842404637803a 0xc7c23b419b8336 0xc94233431f885a 0x151c030442d8856)) (q (w 0x18604d85d1030e 0x10ca240c5830ae9 0x11aa2a3c42b05e2 0x11fa2e8c2ef05e2) (w 0x17462e8846d05ee 0x109a310c2f708d1 0x17dc14544c38986 0x8d42ee428b8a1a)))))) (q (q (q (q (q (w 0x18042de423589d6 0xfda2dec47908e2 0xed400645dd8636 0x119c17e844e801b) (w 0x71c0fc84968bef 0x11a417e84508c73 0xedc17e83b28c77 0x196032806e8c7b)) (q (w 0x272037c14b0871 0x1242fc409d846e 0x17e618086168873 0x1272179c2f309e5) (w 0xd34299449d86a2 0x122e0d7848a89e7 0x59a299c1450bd1 0x4d4304416785ea))) (q (q (w 0x39e0d780e685eb 0x112a287c1b50a1d 0x6b4283444b836a 0x17a6178830c8a0f) (w 0x16f2030c1a100c1 0x6dc2fc45bd85e2 0x17e617083ec836f 0x141a073c34f01cd)) (q (w 0x18442de434f869e 0x38a283c47b08d2 0x18e414045bd8212 0x17ce31885f28c13) (w 0xe4230bc2a909e5 0xe42318c3a10646 0xb2231fc39d064a 0x69c21346418392)))) (q (q (q (w 0x113c12a839c834f 0xa6400c80ea884f 0x11a408c837a8033 0xa66112827a81d7) (w 0xcc2321c56b0661 0xc9421346178c2e 0x9aa0d3c1a70c46 0x101c205840905aa)) (q (w 0x17a614d85e884d7 0x312266c0710999 0xda41c5864582da 0x7e405182808717) (w 0x4c424a853a8c8f 0x4bc03885388c93 0x4bc24a85868c97 0x161e0198280892b))) (q (q (w 0x322326c1310316 0x193e0c48187025e 0x189a252c4a508c1 0x18c02f462780d6) (w 0x2a4053836880bf 0x194e06583f48ca3 0xe820a1c1430b21 0x119a2c8c39d0642)) (q (w 0x13a32ac46b0642 0x111425e404d809a 0xad41ec404f898e 0x2fc1b88115088a) (w 0xdc408a804f09ae 0x13540578009017e 0xc5a027c3c70bce 0x69401b413b8276))))) (q (q (q (q (w 0x1a410a8286806f 0x4ec0b78007006e 0xc08180090a5a 0x474002813d01de) (w 0xde03980430176 0xcb423281970851 0x10041da845d0346 0x38414a80df0526)) (q (w 0x2540478599006e 0x9e41328528806f 0x24168815f0786 0x131c1df410387c6) (w 0x140208ec5b7031a 0x17c209dc3430672 0x65e16d816f8656 0xf8c16582950205))) (q (q (w 0xebc09d84348207 0xb7c1bf8197023a 0x25405d83e3006e 0x13c1428000806f) (w 0x9941064037806e 0x9e400e8025009f 0x4c42a781030786 0xf8c26b80958012)) (q (w 0x4ea081c037014a 0x135c1ab411d822e 0xe9c08e83d28277 0xecc08e8450834b) (w 0x12f40d2c1a5050a 0x40c2cc852d0276 0x26c05284d709aa 0xcc201bc009006e)))) (q (q (q (w 0x40e0eb81470ade 0x57a09dc0050279 0xa44081813b0302 0x93c10e802703c2) (w 0x1e412f824d0c06 0x2d201bc009006e 0x4ee03981038086 0xa14227413d806e)) (q (w 0x7d4296414787a2 0xcae1af828085bf 0x135c004854304ca 0xc261848280865b) (w 0x2419685990a5a 0x4f609e84d7006e 0xf1c1e985a906e1 0x40d28285017e))) (q (q (w 0xa020d2c4bd09aa 0x8740f081d703fa 0x97c126824f0522 0xdc004813d00f2) (w 0xef42498386806f 0xe4209ec5af0326 0xdfc09e84330926 0x2d4052813d8172)) (q (w 0x10c05b80bb006e 0x124c1c441e180e6 0x7f608b8285017a 0xe9c0c981170b5d) (w 0xa141e983c709aa 0x138c0fe81e10002 0x414283d3006e 0x174a0fec1e109aa))))))) (q (q (q (q (q (q (w 0x22c13b42398472 0x9e413281df050e 0x4c42a784f70786 0xdc00480030c0e) (w 0x77e0fe81e109ae 0x9c4143820f0571 0x2424983890182 0x135c14283d3079e)) (q (w 0x45c2cc803709c6 0x78426a828507a6 0x9c42dc80c484ef 0x83c10c82b8865b) (w 0x13542cc832d050e 0x78426b803709c6 0x9dc22684510012 0x77e1f181df04ef))) (q (q (w 0x7c00e853b04ed 0x68a0efc1df03fa 0x2bc2f3859f0a5e 0xbac13f856b0662) (w 0x149c130825704ba 0x16942e1854f0282 0x2400182250c06 0x8320fec1df006e)) (q (w 0x75c0e6c1f5039a 0x148c0f185ad04ca 0x77c03c8009000a 0x9de1f181fd0982) (w 0x116c22f85fb060d 0x94c12e82b988c6 0xbac10881cc85d7 0x7f401b8009000a)))) (q (q (q (w 0x1e40f1824f07c6 0x8742b641cd83be 0x2412e8561049e 0x73613b81cc865b) (w 0xa0404d803f0185 0x15bc10081ff04c2 0x130419681d30292 0x7f40ef8079006e)) (q (w 0x10320a4c1cd07c6 0x13b423741cd84d6 0xce4283848508d6 0x17fc23f426b8682) (w 0x484135846d08ea 0x14a42f5815f02c2 0xbac10881f5041a 0xdc004833d0682))) (q (q (w 0x86c0a483e303fa 0x78c12782530a56 0xde0f081df00f2 0x15c20a4c199075d) (w 0x15141d341df86fe 0x42908285078e 0x15ec19c80bd0182 0xa1a0f0c03700fa)) (q (w 0xf0c13280898112 0x1f404381e102ae 0x135c26d8037054e 0x16020abc3e309aa) (w 0xd0c19c81610176 0x175c14041e182ae 0xdc0f081590c72 0x7860ab806d097e))))) (q (q (q (q (w 0xdc0f086470195 0x55e0ab806d097e 0x99410681eb050d 0x136414082210056) (w 0x32c0fc84d709b6 0x136c01b82a70a72 0x32a0f0c15707c6 0x28c2ae41fd897e)) (q (w 0xdc0fe85388147 0xa9c0ab81e10146 0x18e413d40a387c6 0xb44153803702aa) (w 0x13640654157844a 0xa9c01b815709a2 0x28c1f1822505a2 0x55e16e85648147))) (q (q (w 0x786099822905a1 0xd72135c55908a5 0xf3a13bc4b7050a 0xf4a196c44d050a) (w 0x17321abc451050a 0x11e01b8277008e 0xdc29c824b0bd9 0xd4c11c830686bf)) (q (w 0xa1414d83d509ca 0x4bc1fa423989c6 0xa242aa4353814e 0x9dc023835e874f) (w 0x12cc1f64047806e 0x9de005859909b2 0x6921afc0a90501 0x28c0fc835f04ee)))) (q (q (q (w 0x5e424b4047808e 0xdc06880d500d6 0x12fc02382370bb2 0x9942b341a5806e) (w 0x11c0d2825f0b26 0x12ba0d2c4c1097e 0x1c4113859703ea 0x69602384c1034a)) (q (w 0x148c009821f095d 0x87412185168027 0xe9a10fc4bf04f6 0xdc1e0821f03e6) (w 0xda425d82370bb2 0x8220f9c037002a 0x159c113c265043a 0xd8213bc25f097e))) (q (q (w 0x28c01b836503e6 0x4a0f9c1a5008e 0x97c2cb81f50572 0x7cc03884cd04a6) (w 0x4e0d280470146 0x87c14080a90b61 0x1304005803703f2 0x4c02380a3034b)) (q (w 0x10a429b83b483e7 0x23c10f845d08ca 0x2a404c85b10502 0x11c05180370502) (w 0x4c0fc81f30016 0x11e12f82908027 0x23e19c85fb091d 0x7160e481c50491)))))) (q (q (q (q (q (w 0xcba0f9c33d0545 0xeac06e810b0a1a 0x87e2cc83ab0562 0x4c05d80b70279) (w 0x4f40528308827b 0x4f600980a3043e 0x6942da820b099d 0xdc11b80770b1a)) (q (w 0x4f40d2c0130146 0xa1c103826c827b 0x166409e852d0b26 0x130425f80a3034a) (w 0x74c0ff826c827b 0x57c0318178834b 0x34406380cb092e 0x92c13f420781aa))) (q (q (w 0x12fc01b8207013e 0x3204fc0130c8e 0x3441ed80b7023a 0xda425f80d301aa) (w 0x4c09e80370976 0x8d2006c0130c8e 0x14e405d812903be 0xce4006806d092a)) (q (w 0x4f405180370686 0xdaa006c09f0026 0x7dc1af4013831a 0x27e0e382de806f) (w 0x6fa051c1f504b9 0xeaa08ec4450292 0x4a612f825d0402 0xe6a051c1c70145)))) (q (q (q (w 0x117a09ec3cf0762 0xbaa047c45b011e 0x15c27c414983ea 0x10ac219839103bf) (w 0x7de006840f078e 0x11c423c86010581 0x80619e834108d2 0xdd4155811909e5)) (q (w 0x46620d84190b36 0xce4235817d0735 0x82e2ac817d8682 0x82c1d081df07a9) (w 0x34100811902fa 0xfc08983828233 0xd0c23d83a90c26 0x77c1d24113801a))) (q (q (w 0x4641ec842308de 0xe401581cd0226 0xa0410d8241041a 0x340a4859704f6) (w 0x159c1308253097e 0x11e415284068233 0x4f20a4c46908e2 0x185c20c846b0246)) (q (w 0x44c2054123801a 0xdfc09181488227 0x5ec05580bf015e 0x48e04d80c28157) (w 0xe2a09ec1f707f5 0x4f40918595007e 0xe401581130156 0x9ec1408241041a))))) (q (q (q (q (w 0xeac05182a90b2e 0x9842b381190982 0xa14209402b850e 0xf5201fc00d078a) (w 0x8e413540ab850a 0x138c1298357065a 0x135c2cc84bf0a5a 0x14b410f802b097a)) (q (w 0xac26b8599097e 0x23c231402b850e 0x23e129825f04ba 0x44e155828903e5) (w 0x12fc108808f0411 0x16ec22d41198056 0x99423085fb08ba 0x12fc08c821b043a))) (q (q (w 0xa4413b41198056 0xac108808f0232 0x4a4113408f897e 0xac25f808f0982) (w 0x17d416a80aa811f 0x7e41af40ab897a 0x44c10285ba8233 0x12f41ab823908a6)) (q (w 0x23c0a384e30156 0xdc2055c08f065a 0xaa089c379050a 0x12cc29a41238ab6) (w 0x99410a81230446 0x135c25f802b0476 0x1232055c0ab011e 0x44c1ab803f02ca)))) (q (q (q (w 0xac04784e30432 0x23c26b80ab00d2 0x12fc01582150422 0x23e11982088057) (w 0x9ec0a080a3050d 0x822055c02b044a 0x50413d80ab0146 0xe52055c02b044a)) (q (w 0xfa089c389050a 0x12c41ab412382ca 0x12f42718123065a 0x156a094c2530156) (w 0x12fc14382650442 0x2ac09484d70056 0x9ec05185308157 0x2ac01584c1044a))) (q (q (w 0xce42f4832c8253 0xb12091c3570246 0x94c091406f80de 0x48e09484e3050e) (w 0x4a610885f904c9 0x12fc05584c10246 0x8242b340ab8056 0xfa091c22504be)) (q (w 0xd0c0a8811302c6 0x1bc26a80e90682 0x9cc196800d007e 0x2ac0158123050e) (w 0x8ec16e8534807f 0x135c01f821504ca 0xac25f80ab0246 0x3421b81c08057))))))))) (q (q (q (q (q (q (q (q (w 0x2ec1bf83430672 0x13aa01fc02b0172 0x1be07080db02ee 0x2dc1a183390239) (w 0x16ac1d240ab8056 0x2941bf80ab0846 0x1bc05d84bf0656 0x3401f802b0172)) (q (w 0x65c09f84d28157 0x12fc19580a507c6 0x3403780ab098e 0xac05c80b7007e) (w 0x1bc04f826c8157 0x159c01580b9001a 0x2ac01f828704d2 0x44e08d85250157))) (q (q (w 0x10741dd8513073d 0x476006834308fa 0x472091c11306d9 0xe7208ec02b016e) (w 0x58c24641238246 0x44c0bf836e827b 0x14141dc41138686 0x48c0b1811306fa)) (q (w 0xac05580b70432 0x14141d64113823a 0x864006811306ea 0x47401580ab016e) (w 0xe1409e83a48227 0x86408e81130846 0x1a2006c0ab001a 0x2ac089c211042a)))) (q (q (q (w 0x3425f803f0982 0x40a006c02b0172 0x341a2402b80ea 0x8400e824e807f) (w 0x1d617f803e8043 0xdd2055c2910a69 0xbc4234411d85fe 0x64c17883bc8247)) (q (w 0x124168413d89be 0x11ea024c24d0b42 0x5ec09e41238246 0x4fe03c8584827b) (w 0x147a0a0c1af0ac5 0xd2c2e041478952 0x11a4074841c8293 0x5de08d81b082a3))) (q (q (w 0x126a0bec10d0c65 0x8fa017c58f005e 0x3411e4193801a 0x6ce00681b2832f) (w 0x14a0e6c00d09b9 0x342a94053801a 0x72e0e58640801b 0x14620efc21b032d)) (q (w 0x2441db400f801e 0x12d2048c42b079e 0x6340a041f38236 0x99404785648283) (w 0x97c2218461042a 0x23e2e880110ace 0x1f20fbc07904f9 0x43a100c0030016))))) (q (q (q (q (w 0x142a00bc01701e6 0x32079c33f066a 0x294140400d835e 0x7be09781ee821f) (w 0xbca102c1310c09 0xcc1af420985a6 0xcbc25985028417 0xc4c14885168423)) (q (w 0x164c0a441c5838a 0x97c0e28313043f 0x12fc13241c58626 0xc4c148821f050e) (w 0x87c1378312843f 0xc4c260852c8447 0x52410f81c703ea 0x68c0a182ca838f))) (q (q (w 0xab4061810f07c6 0x150416d84c7015e 0x12fc260826d03ae 0xc4c13982690502) (w 0x524111821f038a 0xd441e941c5838e 0x87e1a8839e838f 0x65c10d809f04f5)) (q (w 0x71c10f862500b2 0x2ec060831304be 0x71419b828704a6 0x7120a4c1490982) (w 0x68a0a4c1490432 0xcc2e440af815e 0x52401f41c58016 0x87e1878568838f)))) (q (q (q (w 0x16220dbc165036d 0xffc01f4223833e 0xd2418d803e844f 0xb4c0dd8454846b) (w 0x52411341bb8552 0xcc211cc5e1044f 0x634263832f0376 0x115c226828d037a)) (q (w 0x52411c831d0c3e 0x15420ddc44f0bc2 0x6ec22841bd82ca 0x9ec018827e8377) (w 0x1c403c83688063 0x107c225847e8473 0x15e02b84fa8477 0x8f6053843b04fd))) (q (q (w 0x189a11fc33b01e5 0xcfc202424180ce 0x92608b83350282 0x15e19d833f00ad) (w 0x1f20f9c35103e5 0x7f2076c25f01da 0xbe404741fd825e 0x4401f424b807e)) (q (w 0x1e403984e10292 0x936098819b03fa 0x44c14385990a59 0xd8c321411389d6) (w 0x4c4089824c849f 0x7f40aa80790012 0x5240d7803e8227 0x93608b847c83fb)))))) (q (q (q (q (q (w 0x1822076c0ed062d 0x554134c0030152 0xdea089c12f0226 0x5560a483cf06aa) (w 0x38a135c31f007d 0xaca136c0f509ea 0xfea0f3c1e703d2 0x8420f4c1ab014a)) (q (w 0x61c09780410956 0x8460f481ab07f6 0x9be05a81190a39 0x6ac1fd812f0082) (w 0x6ac13783fa84ef 0x67c13b818b09e2 0x6ac1fd81e90422 0x9be2c3851e8423))) (q (q (w 0x6ac1fd853d0262 0x6ac1fd80a50422 0x7a60f484e08423 0x14740d5811907f5) (w 0xd1c0d4427787f2 0x104327812f0a66 0x9dc2ae80b50086 0xfe41fe81ab07f6)) (q (w 0x13841fc821103d2 0x7aa020c1af035a 0x10401f4043848a 0x6b6089815c8353) (w 0x9e01380250a75 0x10e200fc01f0c6d 0x13220f4c1ef020e 0x41c1368211821a)))) (q (q (q (w 0x51407a81310a7a 0x3340e4854e848b 0x126c21c80c98192 0x7bc0f4810084db) (w 0x9142c741e98016 0x7be098815b02be 0x7a600281e90c91 0xf0c027c279009d)) (q (w 0xb2c14a854f0392 0x7bc00f80270262 0x7bc0f4822f048b 0xf8c2a781c902be) (w 0xf8c04a422f8262 0x3640788028812b 0x32632680c88053 0x1cc05280d98a7a))) (q (q (w 0x12d2078c22f03d2 0xda41ae8053022e 0x2a40f481490082 0x7a406c80f1031a) (w 0xf0c14a804e81b3 0xf8c27b854f0596 0x9c00480030262 0xfca00fc0d9003e)) (q (w 0x37c04a402781ae 0x163c017826d07e6 0x7e098822f003e 0xcc2027c1490351) (w 0x66c0c4842507de 0x23204ac1870262 0x1840ae80450036 0x6e089817504c6))))) (q (q (q (q (w 0x87a022c4a5064d 0x3a402b4061853a 0x14c3068591083e 0x8cc1e44057867e) (w 0x2360cd859907da 0x15e206cc1430271 0x2a41b240f181ba 0x7a608b84e68353)) (q (w 0x11e40f480e90ca9 0x2c4060805683d3 0xec1c086550296 0x15e19f805303d2) (w 0x2c61f780f10561 0x12b432a82a10ae5 0x11e4239833f01ca 0x5b418283a081e3))) (q (q (w 0x11e4062847f02c2 0x114029847f01e2 0x7440e78443067e 0x4ea022c057083e) (w 0x37409c4057814a 0x1400183f50202 0x29402b80f18abe 0x10c40cd804507aa)) (q (w 0x45c2c54045800a 0x69411685030c1a 0x11e4218833503a6 0x3c202bc19b000a) (w 0x8ea078c005014a 0x14c02b813980d2 0x12940228479067e 0x11e202bc4430336)))) (q (q (q (w 0x110c25280450272 0x4e60cd833f00a6 0xe0410981e3023d 0x110c25280390076) (w 0x9d4124411f83a6 0x11e4218819b0476 0x15c0028139023e 0x3c4306833f00a6)) (q (w 0x16b202bc19b0862 0x1862046c08d00f2 0xcc42fe8311055a 0x47c1248181065e) (w 0x29413d81f70c1a 0x166421281f500f2 0x15c0cd84a508f2 0x47e19f80530862))) (q (q (w 0x15c08f808d03ad 0x11622184a5008a 0x25202bc35306c9 0x2a423c83350282) (w 0x66c218804500ae 0x2c105855e80af 0x23411e8364811b 0x15e02b80450862)) (q (w 0x10c402b80a70351 0x11619f8053008a 0x66a02bc2e5065d 0x6b40ac408d865e) (w 0x4e61348496823f 0x4e409dc00b06a5 0x12940b9811f0046 0xc840cf860b087e))))))) (q (q (q (q (q (q (w 0x10c40cd819d008a 0x10c409d82688047 0x15dc2c841418336 0xcd40a080d105b2) (w 0x182c0c6843f067e 0x8c23a819d033e 0x10c409d80450642 0xcfc19a85090336)) (q (w 0xcd414f4023831a 0x8c20d818d067e 0x194a09dc0450642 0x140c087843b038a) (w 0x1832078c0a501e2 0x304078837d06aa 0x8c0c6843f066a 0x67409d839d00a6))) (q (q (w 0x66c02283210862 0x3741f94023867e 0x43e218802301e3 0x5b428882bf05e5) (w 0xcfc19a8591084e 0x183402283210676 0x4ee30f8431014a 0x6140a0c5bd0661)) (q (w 0x66c25284310046 0x10c4011810f004e 0x11d409d8094804f 0xc8421880790226) (w 0x43e0138023008a 0x44e01180950861 0x44c09d828b065d 0x114190819b08ea)))) (q (q (q (w 0x10c401381270046 0x96409f410f821e 0x5cc08f411383ae 0x162408940ef81de) (w 0x182c15a811380ae 0x12940cd810f01de 0x8c0228321087e 0x43e2188027024e)) (q (w 0x3bc30585890035 0x6e093843f00ae 0x11c4183829b0579 0xcec0ae80e50caa) (w 0x114190847500ce 0xc8408781610036 0x10c401384a5008a 0x23202bc19b0046))) (q (q (w 0xcd423a830b05a6 0x8c02283210676 0xc8425280570036 0x9c0878023008a) (w 0x156a00dc19b0862 0xcbc15a828707d2 0xc8421f84a50336 0x94c0138023008a)) (q (w 0x44c145401b8036 0x6c16c832f0c16 0x12940cd810f00ce 0x8c0228321087e) (w 0x6e2188027024e 0x6c00a80a90129 0xc842188027025e 0x11d200dc023008a))))) (q (q (q (q (w 0x98412f843701e6 0x6c0cd833b04a6 0x2c2013c0450642 0xcc400d80270ade) (w 0x9e0cd80230862 0x7041be811b08e1 0x11d409d81650182 0xcfc19a8027056a)) (q (w 0x6c20d843f094a 0x66c01180450642 0x61c02880d8804f 0x10c40cd802704fe) (w 0xa200dc01b0046 0x6c07881450c0e 0x9e0c1826e8047 0x5430381610a91))) (q (q (w 0x14f40c680a9014e 0xee2013c01b004e 0x172c23b809b02fe 0x58400d833f02f2) (w 0xbc2c7826d00ce 0x12b423840298036 0x14ec07280fd067e 0x35c24d81090052)) (q (w 0x9c19f805307e6 0x56a011c01b0046 0xbc011860704da 0x9b2011c01b004e) (w 0xf8c2a74027805e 0x161c014c01b03ba 0x181c01381830af6 0xa4102801b02b6)))) (q (q (q (w 0xa600d857b02b6 0x6c24d818d0a91 0x402017c02902c2 0x13fc02940458006) (w 0x26c0b0833f066a 0x37408040518052 0x11401740578006 0x11603380290a5e)) (q (w 0x3bc2e582930b79 0x60c0288057008a 0xc28f802f0036 0x147c2778200808b) (w 0x114013802f0306 0x84407140518036 0x14403680c880af 0x41c02b81710306))) (q (q (w 0xbc0228027028a 0x1f2013c0290036 0x912017c22b044a 0x2a405380c707c6) (w 0x14ec011831d088e 0x8e00d802703de 0x1c0cf81410935 0x4b40e48295018e)) (q (w 0x29c1f1854f0596 0x14ec07a81ef0152 0x8c014801b004e 0x8e1f184d2800f) (w 0x9e003831f0036 0x5b41f182090595 0x431f80270c46 0x6c0ad807700c6)))))) (q (q (q (q (q (w 0xfc2014c007066a 0xc7c07a817907c6 0xc0c01480070036 0x86c28d4045810a) (w 0xa40b0833b032e 0x1140af80770002 0x11600383350036 0x3d40bc82e30b9d)) (q (w 0x6c003831f02be 0x69c02240298052 0x214014805500ee 0x168a014c303000e) (w 0x2e431f404587c6 0x65a014c0070052 0x8c311405184a6 0x1c18f801b0052))) (q (q (w 0x15e02c854c8053 0xb4c16d830b0c45 0xcd402b821b059a 0x18a418f801b0676) (w 0x6a02cc0070052 0x5b402c4063808a 0x188c31f84c3034e 0x1660318007004e)) (q (w 0x18e17082210599 0x1b61bb832506f9 0xcec19a84990615 0x186c109806c810b) (w 0xa4314815b02c2 0xb2c14a831f00c6 0x6c1f182d10392 0xcfc0298007066a)))) (q (q (q (w 0xa1c1298084811b 0xb2c16980270c46 0x234003801b07c6 0x7cc0c685e2804f) (w 0x84c03686350236 0xcd40138089041e 0x18c02c80290c52 0xb2c14a8007063e)) (q (w 0x6c1f182d10392 0x9e031801a800f 0x12ea014c1a10a7d 0x17a02cc015063a) (w 0xb6c164405f80ce 0x216002864a80c7 0x442044c1b5042d 0x7440ab408d8372))) (q (q (w 0x29e1a88176812b 0x71a058c1b90911 0xd3418640c78356 0x35e0a481be8193) (w 0x252021c0250085 0x99c301409583aa 0x184408b805281b3 0x11dc1dc8199037e)) (q (w 0xc7c04d833f066a 0xc74126840c8137 0xabc04440dd8136 0xc7c19f846f00a6) (w 0x6fc0c680070846 0xc7419f833501ba 0xf9420d40898136 0x2c608a80b08137))))) (q (q (q (q (w 0xc7c19a8013030d 0x45c30840898112 0x22619f80530112 0x37623a831d0905) (w 0x62c044858707e9 0xb6c27e40e3814a 0x22400d833f066a 0x18ac05c863f02c6)) (q (w 0xbca077c00701c6 0xb32078c163066a 0x69c07882d303be 0x18fc02d80ef0c46) (w 0x8dc00d833b0172 0x16e00380e30c56 0x18d202bc25500ad 0x18fc060806d014e))) (q (q (w 0x16c314821b00ae 0x15e003862b02ca 0x69c05e800f0a2d 0xb8414a805b04a6) (w 0xc0c11b8057059a 0xb4c185801b0112 0xcd40b28057059a 0x1c315801b0676)) (q (w 0x51408585c4801f 0x131407d832f0a82 0xb3410d825104a6 0x18a4007862305b6) (w 0x224003801b0c56 0x674086400f80b6 0xb6c07d832f033e 0x3c044801b09a6)))) (q (q (q (w 0xe8c060838280af 0x11ec12481c30076 0xf5c003842100a6 0x15c007833f00b6) (w 0x16fc210405784a6 0x86c02d800707ae 0x22400d802300ae 0x8c2ed801a8047)) (q (w 0x15e09482868047 0x6c25f82530112 0x22202dc0890982 0x16cc00d4027804e) (w 0x80c19483f280db 0xdc111803500da 0x10dc060827103ea 0x15c1328029047e))) (q (q (w 0x6c02d84bf0982 0xc0c0078089000e 0x6ea007c0270046 0x6c003800f008a) (w 0x3e24f803e800f 0x8e1e782fd0795 0x9e03c807101a5 0xb42014c11d06f5)) (q (w 0x10aa01ac229026a 0x150201bc40f05fe 0xdc2022c4c70216 0x107a02dc3d30236) (w 0xa02036c40f0646 0x7c403481ff015e 0x3ec2638541062a 0x11400381430102)))))))) (q (q (q (q (q (q (q (w 0xc7c16d81cb0982 0x25c0d140698036 0x204034817305da 0x131c02280070286) (w 0x1a618f84c10036 0x1c61c4816d07ad 0x176a040c01b007d 0x3ea044c1330452)) (q (w 0x484003409785b6 0x9541c440a786b2 0x6414b40af87ae 0xa440a2817c8033) (w 0x11426384c5012e 0x7c0a48080808b 0x14a40ae40978082 0x3be106802501c7))) (q (q (w 0x25e00f8011012d 0x38e077801d01c5 0x13a077c161023d 0x3ce04b80f180d2) (w 0x3cc07ac25f03ed 0x18f42a2842a81e7 0x2dc1bf80f305fa 0x25c00081490176)) (q (w 0x137c04840f381ea 0x3fc058837b017e 0x8c2fb842b00a6 0x1a4000804105fa) (w 0x1040a480f3007e 0x24607a809700d2 0x24412981f7034d 0x32400d80070262)))) (q (q (q (w 0xa6c19d863f02da 0x4c431a80910c46 0xb6404bc01b000e 0x4c409585c5085a) (w 0x10b2064c01b000e 0x6c0038131012e 0xc7c0048056812f 0x6c003813101be)) (q (w 0x25c04580578192 0x38c0fa82708117 0x37c04b808b0012 0x37c09480570192) (w 0x1c098831f0192 0x14aa02bc0090036 0x7c00d407980f2 0x25e09980068117))) (q (q (w 0x25c1f083250029 0x5600d80570116 0xc7c09583e902dd 0x9ec1408099000e) (w 0x6c0fc808b00d2 0x4c0c44015802a 0x15e24085608027 0x122045c14b0945)) (q (w 0x6ec112825f07c6 0x5ec17d808f0602 0xdb2024c14b0946 0x6bc20440978b52) (w 0x32404780808193 0x23e0a4848a8103 0xa1a040c1490101 0x28c14c40c98432))))) (q (q (q (q (w 0xaa412d40a38732 0xe9400c848703ce 0xa6c18382d505ae 0x94c11b8397069a) (w 0xe641c9825d03f6 0x97c1d182f104ae 0x204144839f0102 0x661ce839b0146)) (q (w 0x8dc01080850bb1 0x45c287839a8043 0xe3c01c839f071a 0x19405280b50042) (w 0xa0c04040218032 0xa0c2af406585f6 0x45c0a480128147 0x28a009c0a1005a))) (q (q (w 0xe3a016c1f90016 0x13bc00d406580ca 0xb40198065007e 0xc0508013013a) (w 0x11241cf838d0042 0x129c1c340138292 0xe7c05d80b706da 0x4e00983910292)) (q (w 0x860a48449007d 0x20401082f70735 0x18fc010402d8c62 0x861cd83a305e2) (w 0x159c1d28213012d 0xe4c1cc8095008a 0xb41c8839f0032 0x6406440218042)))) (q (q (q (w 0x177c0d08514805b 0xa1c1b680c3041e 0x840098149005a 0xe72009c019073e) (w 0xdb2010c3a5063a 0xe74155802d0bbe 0x83c1d28149073e 0x4e00c8013050e)) (q (w 0x4da00cc5a30101 0xb600381430bde 0x6a019c5e50101 0x2c00280070952) (w 0xfe18e8466800b 0x9ea032c1490399 0x83204bc1f9043a 0x25c0f2809d8432))) (q (q (w 0x7e401e800303a2 0x3e0a4800e812f 0x83400181eb0a2d 0x10f422d80970426) (w 0x20204bc03d03f2 0x12a404040a1844a 0x2d60a481c08147 0x202061c2db0101)) (q (w 0xb1c04040c98442 0x3ce0a482b681c7 0x6c207ac1490971 0x15d404040fb8292) (w 0x4062c1808081fb 0x202083c2cf0101 0xaec2d841098b4e 0x4362d280808217)))))) (q (q (q (q (q (w 0x202087c1490a89 0x134c04041118b3a 0x47630180808227 0x202093c5c30101) (w 0x185404041298aae 0x4b617a80808257 0xd52097c4c70101 0x52430d41318292)) (q (w 0x4615d80108267 0x20209ac2bb0ba1 0x7840404095812a 0x4fe15380808277) (w 0x202026c04d0101 0x51c04041418532 0x18e0318080828b 0x51e15d81490495))) (q (q (w 0x6a00fc01f0101 0x364040401b8576 0x55e0a4826a81b3 0x202017c02f0101) (w 0x5f4040415b8996 0x1b615d806c82bb 0x202044c0890101 0x52403a4035806a)) (q (w 0x5260a4858080eb 0x202022c0450101 0xbec0e3405780ae 0x57e07b81c68103) (w 0x10720b7c5c707bd 0x97c21080530c8a 0x4e24882610026 0x12440b8c01b038d)))) (q (q (q (w 0x4e00981bb05f2 0xfe20b9c0b9086d 0x2fc21b8375011e 0x2dc2708234811f) (w 0x5de211841d01ee 0x68419882a901e5 0x83c08d81c700da 0x5dc05f828706ea)) (q (w 0x4c05b84e1083a 0x6340f9401381ee 0xf142d48423025e 0x2fc1ba8013016e) (w 0x23a036c40f083a 0x1b6036808f817a 0x3ce05b84e1044d 0x105c12f80950a2d))) (q (q (w 0x4c04780f30822 0x41420180ce8027 0x2c4098816b02d2 0x10541fc80130266) (w 0x2dc1e280ad07ba 0x2fc1ba806d02f6 0x4aa009c0bd071e 0x1b6084804d809a)) (q (w 0x97c12e824f01f9 0x23e08080190142 0x9fc0548111023a 0x28420b841100da) (w 0x36c1b9409587c6 0x71c056c0df01c2 0x6541998464817b 0x2fe1498295031a))))) (q (q (q (q (w 0x15f2067c11708bd 0x36c070816109d6 0x9cc14840f381be 0xbbc05e406f80de) (w 0x13042ee804708c6 0x3841478295024e 0x6f2023c0df01b6 0xd9c0ad40bd815a)) (q (w 0x38406f80db0bba 0xed405b83cd038e 0x13041fb80bd0332 0xc04079806f08c6) (w 0x11c1f380ad0296 0x1be06d80e101be 0xf9c17c80ad0365 0x37c06d84c107ee))) (q (q (w 0xa3c14a812901c2 0x11e023806f082e 0x10a405f80ad01ad 0x33c0294047808e) (w 0x2ba023c0ad008e 0x1be1ae805f0122 0xf1c0118015018d 0x65a02fc05f0232)) (q (w 0x15402f820100de 0x8c1e5804b0436 0x71c2b384e88047 0x8c13280150082) (w 0x1c202fc0470392 0x2d2037c16101da 0x86402d806f0082 0x1ac02f8233050e)))) (q (q (q (w 0x12c011824303ee 0xf4109820c8047 0x8e430e84ba80b7 0x7c1d483e102ba) (w 0xd840e382f705e2 0x1654068802701aa 0x724020809d007a 0x90c0fb80150096)) (q (w 0x1ac0174027808e 0x18ba017c24303ee 0xf617b842b01fe 0x39409a80fb01de) (w 0x104273808d038e 0x14c290802f002a 0xe401180270082 0x28409c803c805f))) (q (q (w 0x2c40e381f70392 0xe60b080150082 0x3e40ac811f0ba9 0xe0c18b81ed0632) (w 0x58401c836d02da 0x8c0258041016a 0x14c290806b0486 0x104013802f041a)) (q (w 0x14c24e82388047 0x8c0fc81610082 0xc640718060804f 0x7e4011402f862e) (w 0x90c0fb8027092e 0x3a011c04b0392 0x12c020807d0122 0x13a013c023002a))))))) (q (q (q (q (q (q (w 0xd8417e8039802a 0x12c01380670482 0x14c26f8154804f 0x11c02d403d8082) (w 0x71c17e803c80b7 0xba40fc805b0082 0x400a81c90192 0x9c0fc80230232)) (q (w 0xf417c804e807b 0x9c08c8001002a 0x5d401740238046 0x1040f281eb001e) (w 0xbe40c9400f802a 0x15408c8001001e 0x9403e81d90436 0x3e01182470096))) (q (q (w 0x12dc06885f30325 0x125a013c0d501a6 0x86c0e4802702ea 0x9403e800f03b2) (w 0x1540258023048e 0x9940b880c8801f 0x8e02381c90082 0x9e10681f50249)) (q (w 0x9403f81c90046 0x12c04184a1003a 0x9a011c047001e 0xc5a013c0470392) (w 0x9c1328233010e 0x1fc0e4802304e6 0x12c041801d004a 0x71a00ec047001e)))) (q (q (q (w 0x1040af40238c5a 0x28400d800f004b 0x6c027400f803a 0x145a013c0f7003b) (w 0xbe02381c9043a 0x85405581730291 0x3c11880410466 0x11c0e482650432)) (q (w 0xbe121802e807b 0x6ec1ff8051050d 0xf410d8055005e 0x7e404f8206805f) (w 0x2cc106403d808e 0x7241438043007a 0x3c01780730096 0x1040a380c8807b))) (q (q (w 0x4642bf4043802a 0x3e00780770002 0x11c0e4804304c9 0x3e017803d001e) (w 0x1c18f8143026d 0xf60238258805f 0x23a021c0470a2d 0x2ec1bb4047808e)) (q (w 0x14625181fc8097 0x12da02ac04100c9 0x28c0888019027e 0x6409d80ca80b7) (w 0xbfc02d8001012a 0x35a02dc2fd05ee 0x1040a9405f8082 0x14e020805280c3))))) (q (q (q (q (w 0x5a032c04102cd 0x1040ab40178082 0x1ae020807480cf 0x202011c0410045) (w 0xf8c02340418082 0x11040958651023a 0x5431d804e808f 0x25c075810e80df)) (q (w 0x14c04c842b076e 0x28400f800105fa 0x14c00a806f001a 0x264018406f8142) (w 0x1bc323801f0016 0x3c085403186b6 0x1c609a804e80df 0x2c001806f04f5))) (q (q (w 0xe08c803103f2 0x13a018c09b009d 0x2a4001800b005e 0x1b41ff400b86b6) (w 0x2a41f1800b01ee 0x1b2001c00306b6 0x174030400b806a 0xd6045804e805f)) (q (w 0xca00cc0cb0031 0x13a019c0cd0196 0x1540dd406f8946 0x61ac800080ab) (w 0x1c200bc0170189 0x1e400c401b8036 0x6609f80030142 0x13c25f849f07c6)))) (q (q (q (w 0x54039c06f0036 0x4840b2800080eb 0x188c003862b00da 0x6c039807507c6) (w 0xb6016831e8003 0x1b608982c300c5 0x102035c06b079d 0xb9c03640418c1e)) (q (w 0x1040a5806d8226 0xd3c08d804a80e7 0x12e0008433078e 0x12c022825f00a9) (w 0x10bc020814b005a 0xde0a5803700ce 0xd2020c3e300e5 0x19c020814b005a))) (q (q (w 0x32016c0370092 0x600083d309d2 0xb4251862b03f9 0x4029403580a6) (w 0x1c2000c035002a 0xd201bc035002a 0x4f407a40398072 0x1dc0b7855d0126)) (q (w 0x151c24f81170112 0x401680390246 0x60298035006e 0x240278019093d) (w 0x541f180370002 0x940364001806a 0x108c000806907c6 0x1074207861d005a)))))) (q (q (q (q (q (w 0x2004c053005a 0xbdc006401581e2 0x4034842f0856 0x64400b401980a6) (w 0xfac22c80f5031e 0x18bc17b811701fe 0x14c01680150c42 0x12fc02d40178032)) (q (w 0x244001813f06c2 0x5c1f180010012 0x9cc0224001802a 0x5605480008013) (w 0x200bc0a50001 0x41c00040198302 0xb60968000804b 0x201ac0850001))) (q (q (w 0x51400040378ca6 0x7e00f80008073 0x2002c0050001 0x15c0194001808e) (w 0x2e050800b021a 0x2a00cc019025d 0x17a005c0a109b2 0x8402740338332)) (q (w 0xeb401984228083 0x6408940138026 0xd400183608033 0x44013809105ee) (w 0x7c008c01b003a 0x11ec0a880648037 0x31200ec41d073e 0x30c0934027886e)))) (q (q (q (w 0x4013801107c6 0x6008801f00a6 0x30c00c842507d9 0x7200cc01107c6) (w 0x6ec0298019004e 0x6008801f0002 0x58c062861103f9 0xc04020830100a6)) (q (w 0xf40fa81408033 0x7c050804d00f6 0x26c006401d8022 0x6ec1ff8019083a) (w 0x14c1f1801d001b 0x660008011003e 0x6400083e30015 0x7f200ec011003e))) (q (q (w 0x7c2518053014e 0x740dd80310022 0x6425184370002 0x128c0118011003e) (w 0x4008801f0032 0xc08180368033 0x18c016800f002e 0x3e00883e30186)) (q (w 0x26c01081c30c21 0xe4015800c803b 0x14c00f80170006 0xe00c800f0022) (w 0x4400f801d00a5 0x7c001806f0002 0xfc23740018022 0x14c30980608007))))) (q (q (q (w 0x53407d400d8946 0xbc0dd400f89ce 0x48402e800c802f 0x1c090814f000e) (w 0x40088008801b 0x413080428013 0x6400681ba8033 0x2400883e3004a)) (q (w 0x15cc15081da801b 0x108420c841d00a6 0x24006841b0a96 0x3600080c100a6) (w 0x36402c80150255 0x5c00880050002 0x3a400381210676 0x14c006809b0006))) (q (q (w 0x2c0db81ba800b 0xc074800501ba 0x14c006809b07c6 0x39c1eb40038022) (w 0x18b406083710012 0x40298003078a 0x14c00480508007 0x30400040058006)) (q (w 0x4540078012800f 0x1c02780290076 0x1602980050006 0xc002806b0789) (w 0x2e400040038036 0x4bf0006 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574600 : (runProg 5 (evenMask 217) (s2574600,get4 s2574600 0) p2574600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h80 h95 h96 h103 h109 h110 h111 h112 h123 h125 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574600 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1943 98),(R Z4027 u87 87),(R (R u1 Z18 1) u2 2)⟩,⟨Z563,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z4166,Z563⟩,⟨(R (R Z1072 u87 87) u117 117),(R u63 Z3037 63),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1479,Z3915,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z127 65),(R u109 Z2096 109),Z4048,(R u65 Z127 65)⟩,⟨Z658,Z2709,Z658,Z658⟩,⟨Z1235,(R u63 Z3135 63),Z1235,Z1235⟩,⟨Z1536,Z3937,Z1536,Z1536⟩⟩,⟨⟨(R u103 Z341 103),Z2198,(R Z4096 u120 120),(R u103 Z341 103)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z2933 u185 185),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u82 Z1322 82),(R u63 Z3242 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u160 160),Z3962,(R (R u32 (R Z1631 u16 16) 32) u160 160),(R (R u32 (R Z1631 u16 16) 32) u160 160)⟩⟩,⟨⟨Z542,(R u112 Z2256 112),Z4148,Z542⟩,⟨(R u82 Z914 82),Z2997,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1394,Z3633,Z1394,Z1394⟩,⟨Z1781,Z3986,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u119 (R u103 Z1990 103) 119),(R Z4031 u87 87),(R u65 Z27 65)⟩,⟨(R u80 Z598 80),Z2499,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u82 Z1109 82),(R Z3093 u188 188),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3919,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z2106,Z4058,(R u1 Z207 1)⟩,⟨(R u109 Z664 109),Z2753,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1264,Z3221,Z1264,Z1264⟩,⟨(R Z1552 u96 96),Z3942,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2217 u111 111) u123 123),Z4116,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2959 u123 123) u125 125),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3266 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3968,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z547,(R u112 Z2261 112),(R (R Z4154 u115 115) u120 120),Z547⟩,⟨Z935,Z3015,Z935,Z935⟩,⟨(R u32 Z1406 32),Z3866,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u34 Z1802 34),Z4004,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u112 (R u103 Z2039 103) 112),Z4037,(R u65 Z31 65)⟩,⟨Z621,(R u98 (R u82 Z2583 82) 98),Z621,Z621⟩,⟨(R (R Z1153 u55 55) u151 151),Z3113,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨(R u32 Z1502 32),Z3924,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2145 98),Z4062,(R u65 Z238 65)⟩,⟨Z724,(R (R Z2802 u117 117) u120 120),Z724,Z724⟩,⟨Z1274,(R (R (R Z3227 u110 110) u125 125) u128 128),Z1274,Z1274⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3948,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2222 u111 111) u123 123),(R Z4120 u120 120),(R u65 Z452 65)⟩,⟨(R u82 Z901 82),(R (R Z2964 u123 123) u125 125),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1366 u155 155),(R u63 (R u32 Z3273 32) 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1736 98),(R Z3976 u117 117),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z554,(R u112 Z2267 112),(R (R Z4158 u117 117) u120 120),Z554⟩,⟨(R (R Z966 u87 87) u115 115),(R u63 Z3023 63),(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨Z1428,Z3897,Z1428,Z1428⟩,⟨(R u98 Z1839 98),(R Z4010 u120 120),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u112 (R u103 Z2046 103) 112),(R Z4044 u115 115),(R u1 Z104 1)⟩,⟨(R u109 Z653 109),(R (R Z2616 u55 55) u179 179),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1192,(R (R Z3122 u123 123) u128 128),Z1192,Z1192⟩,⟨(R u32 Z1516 32),Z3933,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z300,Z2175,Z4082,Z300⟩,⟨(R u112 (R u80 Z810 80) 112),(R (R Z2884 u55 55) u184 184),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1285,(R u63 Z3235 63),Z1285,Z1285⟩,⟨(R u63 Z1573 63),(R Z3956 u117 117),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z519,Z2252,(R Z4141 u115 115),Z519⟩,⟨(R u82 Z907 82),Z2991,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3493,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1746,Z3980,Z1746,Z1746⟩⟩,⟨⟨Z558,(R u109 Z2320 109),(R Z4162 u120 120),Z558⟩,⟨(R u82 Z1000 82),(R u63 Z3030 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1446 u96 96),Z3907,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u109 (R u103 Z1893 103) 109),(R Z4017 u87 87),(R u109 (R u103 Z1893 103) 109),(R u109 (R u103 Z1893 103) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1955 u110 110),(R (R Z4028 u87 87) u115 115),(R u65 Z24 65)⟩,⟨Z564,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4167,Z564⟩,⟨(R (R Z1075 u87 87) u117 117),Z3071,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1481,Z3916,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z128 65),(R u109 Z2097 109),Z4049,(R u65 Z128 65)⟩,⟨(R u109 Z659 109),(R (R Z2721 u55 55) u181 181),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1248,(R u63 Z3137 63),Z1248,Z1248⟩,⟨(R Z1547 u96 96),Z3938,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨(R u103 Z344 103),Z2200,Z4098,(R u103 Z344 103)⟩,⟨(R (R u80 Z824 80) u96 96),(R Z2934 u185 185),(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,⟨(R u82 Z1323 82),(R u63 Z3246 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3963 u87 87),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z544,Z2257,Z4150,Z544⟩,⟨(R u82 (R Z916 u66 66) 82),Z2998,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1400 32),Z3644,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u103 Z1790 103),Z3992,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u103 Z1997 103),(R Z4032 u87 87),(R u65 Z28 65)⟩,⟨(R u80 Z610 80),(R (R Z2537 u115 115) u117 117),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u82 Z1120 82),(R Z3094 u188 188),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3921,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z2109 109),(R Z4059 u115 115),(R u65 Z231 65)⟩,⟨Z665,Z2755,Z665,Z665⟩,⟨Z1265,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1265,Z1265⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z3943 u87 87),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2218 u111 111),Z4117,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2960 u123 123) u125 125),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1341,(R u63 (R u32 Z3268 32) 63),Z1341,Z1341⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3970,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z548,(R u112 Z2262 112),(R Z4155 u115 115),Z548⟩,⟨Z936,Z3016,Z936,Z936⟩,⟨(R u32 Z1411 32),Z3868,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z1827 98),(R Z4005 u115 115),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u103 Z2041 103),Z4039,(R u65 Z32 65)⟩,⟨Z646,(R u98 (R u82 Z2586 82) 98),Z646,Z646⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R Z3118 u123 123) u128 128),(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R u32 Z1503 32),Z3927,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2151 98),Z4063,(R u65 Z239 65)⟩,⟨(R u80 Z755 80),(R (R Z2880 u55 55) u184 184),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1277,(R (R Z3229 u110 110) u128 128),Z1277,Z1277⟩,⟨(R u63 Z1569 63),Z3950,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R Z510 u66 66),Z2223,Z4121,(R Z510 u66 66)⟩,⟨(R u82 Z902 82),Z2965,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1367 u155 155),Z3317,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1739 98),(R Z3977 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z555,(R u112 Z2268 112),(R Z4159 u117 117),Z555⟩,⟨(R u18 Z972 18),(R u63 Z3024 63),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1429,(R Z3900 u87 87),Z1429,Z1429⟩,⟨Z1852,Z4012,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2064,(R Z4045 u117 117),(R u65 Z117 65)⟩,⟨(R u109 Z654 109),Z2652,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u32 Z1202 32),(R u63 Z3125 63),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1525,(R Z3934 u115 115),Z1525,Z1525⟩⟩,⟨⟨Z308,(R Z2191 u171 171),Z4090,Z308⟩,⟨(R u112 (R u80 Z812 80) 112),Z2912,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1286,(R u63 Z3237 63),Z1286,Z1286⟩,⟨(R u32 Z1617 32),(R Z3957 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z522,Z2253,(R Z4142 u115 115),Z522⟩,⟨(R u82 Z909 82),Z2992,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3496,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1768 u39 39),(R Z3982 u87 87),(R Z1768 u39 39),(R Z1768 u39 39)⟩⟩,⟨⟨Z559,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),(R Z4163 u120 120),Z559⟩,⟨(R u82 Z1011 82),(R u63 Z3031 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1447,(R Z3912 u115 115),Z1447,Z1447⟩,⟨Z1905,(R Z4018 u87 87),Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u103 Z1985 103),(R (R Z4029 u87 87) u117 117),(R u65 Z25 65)⟩,⟨Z565,(R u63 Z2401 63),Z565,Z565⟩,⟨(R u18 Z1081 18),Z3080,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3917,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z129 65),(R u109 Z2102 109),Z4052,(R u65 Z129 65)⟩,⟨(R u109 Z660 109),(R (R Z2722 u55 55) u181 181),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1254,(R u63 Z3139 63),Z1254,Z1254⟩,⟨(R Z1549 u96 96),Z3939,(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩,⟨⟨(R u65 Z440 65),Z2205,Z4100,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2938 u185 185),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1325 82),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3964,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z545,Z2258,Z4152,Z545⟩,⟨Z917,Z3003,Z917,Z917⟩,⟨(R u32 Z1401 32),Z3823,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z1796 u115 115),Z3995,(R Z1796 u115 115),(R Z1796 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u103 Z2006 103) u111 111),(R Z4033 u87 87),(R u65 Z29 65)⟩,⟨Z615,(R u34 (R u18 Z2561 18) 34),Z615,Z615⟩,⟨Z1126,(R Z3096 u188 188),Z1126,Z1126⟩,⟨Z1500,(R Z3922 u87 87),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z232 65),Z2114,(R Z4060 u117 117),(R u65 Z232 65)⟩,⟨Z671,Z2799,Z671,Z671⟩,⟨Z1268,(R (R Z3225 u125 125) u128 128),Z1268,Z1268⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3944,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2219 u111 111) u123 123),(R Z4118 u115 115),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2961 u123 123) u125 125),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1350,(R u63 Z3269 63),Z1350,Z1350⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3974,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z550,Z2265,(R Z4156 u115 115),Z550⟩,⟨Z941,Z3017,Z941,Z941⟩,⟨(R u32 Z1413 32),Z3895,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u98 Z1836 98),(R Z4006 u115 115),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u112 (R u103 Z2042 103) 112),Z4042,(R (R u65 Z34 65) u66 66)⟩,⟨(R u109 Z648 109),(R u98 (R u82 Z2587 82) 98),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u32 Z1190 32),(R (R Z3119 u123 123) u128 128),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u32 Z1504 32),Z3929,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z2157 98),Z4064,(R Z294 u66 66)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2881 u55 55) u184 184),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1280,(R u63 Z3232 63),Z1280,Z1280⟩,⟨(R u63 Z1571 63),Z3954,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z512,Z2233,Z4122,Z512⟩,⟨(R u82 Z903 82),Z2966,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1370,Z3328,Z1370,Z1370⟩,⟨(R u98 Z1742 98),Z3978,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z556,Z2269,(R Z4160 u117 117),Z556⟩,⟨(R u82 Z998 82),(R u63 Z3025 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1430,Z3901,Z1430,Z1430⟩,⟨(R u109 (R u103 Z1880 103) 109),Z4014,(R u109 (R u103 Z1880 103) 109),(R u109 (R u103 Z1880 103) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z2091 109),(R Z4046 u120 120),(R u65 Z125 65)⟩,⟨Z656,Z2693,Z656,Z656⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R u63 Z3126 63),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z1533,(R Z3935 u117 117),Z1533,Z1533⟩⟩,⟨⟨(R u103 Z330 103),(R Z2193 u171 171),(R Z4092 u115 115),(R u103 Z330 103)⟩,⟨(R u112 (R u80 Z816 80) 112),Z2917,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R u82 Z1316 82),(R u63 Z3239 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u160 160),Z3959,(R (R u32 (R Z1629 u16 16) 32) u160 160),(R (R u32 (R Z1629 u16 16) 32) u160 160)⟩⟩,⟨⟨Z531,(R u112 Z2254 112),(R Z4144 u117 117),Z531⟩,⟨(R u82 Z910 82),Z2994,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3498,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u103 Z1777 103),Z3983,(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨Z560,(R (R (R u109 Z2324 109) u110 110) u111 111),(R Z4164 u120 120),Z560⟩,⟨Z1023,(R u63 Z3035 63),Z1023,Z1023⟩,⟨(R Z1470 u157 157),(R Z3913 u117 117),(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u98 Z1932 98),(R Z4021 u87 87),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u119 (R u103 Z1987 103) 119),(R (R Z4030 u87 87) u120 120),(R u65 Z26 65)⟩,⟨(R u80 Z597 80),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u82 Z1107 82),(R Z3092 u188 188),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3918,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z130 65),(R u109 Z2103 109),Z4054,(R u65 Z130 65)⟩,⟨(R u109 Z663 109),(R (R Z2726 u55 55) u181 181),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1262,Z3177,Z1262,Z1262⟩,⟨(R Z1550 u96 96),Z3940,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2211,Z4102,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2948,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3265 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3965,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z546,Z2259,(R (R Z4153 u115 115) u117 117),Z546⟩,⟨Z924,Z3004,Z924,Z924⟩,⟨Z1404,Z3849,Z1404,Z1404⟩,⟨(R u34 Z1800 34),Z3996,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2011,Z4034,(R u65 Z30 65)⟩,⟨Z618,(R u98 (R u82 Z2577 82) 98),Z618,Z618⟩,⟨(R (R Z1151 u55 55) u151 151),Z3112,(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨(R u32 Z1501 32),Z3923,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z2125 34),(R Z4061 u120 120),(R u65 Z237 65)⟩,⟨(R u80 Z700 80),(R (R Z2800 u117 117) u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1273,(R (R (R Z3226 u110 110) u125 125) u128 128),Z1273,Z1273⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3945,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2221 u111 111) u123 123),(R Z4119 u117 117),(R u65 Z450 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2963 u125 125),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1364 u155 155),(R u63 (R u32 Z3271 32) 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R u98 Z1735 98),(R Z3975 u115 115),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z551,(R u112 Z2266 112),(R Z4157 u115 115),Z551⟩,⟨Z951,(R u63 Z3019 63),Z951,Z951⟩,⟨Z1424,Z3896,Z1424,Z1424⟩,⟨(R u98 Z1837 98),(R Z4008 u117 117),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u103 Z2044 103),Z4043,(R u1 Z100 1)⟩,⟨(R u109 Z651 109),(R (R Z2615 u55 55) u179 179),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u32 Z1191 32),(R (R Z3120 u123 123) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1510,Z3932,Z1510,Z1510⟩⟩,⟨⟨(R Z295 u66 66),Z2170,Z4081,(R Z295 u66 66)⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z2883 u55 55) u184 184),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1282,(R u63 Z3233 63),Z1282,Z1282⟩,⟨(R u63 Z1572 63),(R Z3955 u115 115),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z518,(R u112 Z2250 112),Z4123,Z518⟩,⟨(R u82 Z906 82),Z2968,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1381,Z3488,Z1381,Z1381⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3979,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z557,Z2273,(R Z4161 u117 117),Z557⟩,⟨(R u82 Z999 82),(R u63 Z3029 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1441 u96 96),Z3902,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u109 Z1887 109),Z4016,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2094,Z4047,(R u65 Z126 65)⟩,⟨(R u109 Z657 109),(R (R Z2696 u115 115) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R u63 Z3128 63),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z1535,(R Z3936 u120 120),Z1535,Z1535⟩⟩,⟨⟨(R u103 Z333 103),(R Z2196 u171 171),(R Z4094 u117 117),(R u103 Z333 103)⟩,⟨(R u112 (R u80 Z818 80) 112),Z2918,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨(R u82 Z1319 82),(R u63 Z3240 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u160 160),Z3960,(R (R u32 (R Z1630 u16 16) 32) u160 160),(R (R u32 (R Z1630 u16 16) 32) u160 160)⟩⟩,⟨⟨Z541,(R u112 Z2255 112),(R Z4146 u120 120),Z541⟩,⟨(R u82 Z912 82),Z2995,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3602,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u103 Z1779 103),Z3984,(R u103 Z1779 103),(R u103 Z1779 103)⟩⟩,⟨⟨Z561,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z4165,Z561⟩,⟨Z1038,(R u63 Z3036 63),Z1038,Z1038⟩,⟨(R Z1471 u157 157),(R Z3914 u120 120),(R Z1471 u157 157),(R Z1471 u157 157)⟩,⟨(R u98 Z1937 98),(R Z4023 u87 87),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574600 ok2574600)
