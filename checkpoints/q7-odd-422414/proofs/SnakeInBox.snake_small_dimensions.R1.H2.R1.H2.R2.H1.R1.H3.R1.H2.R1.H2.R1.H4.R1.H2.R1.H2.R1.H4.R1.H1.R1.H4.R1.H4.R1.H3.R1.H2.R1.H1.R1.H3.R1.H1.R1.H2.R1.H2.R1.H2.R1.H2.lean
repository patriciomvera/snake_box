import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 127008023060679) (lf 117657945423896) (lf 1161964990027087878)) (node (lf 10671595675) (lf 16309199059) (lf 12214640694) (lf 10671595675)) (node (lf 7046897705) (lf 827491) (lf 16242311280) (lf 7046897705)) (node (lf 7852236853) (lf 134706483601589) (lf 7852236853) (lf 7852236853))) (node (node (lf 43433863536647) (lf 1663051) (lf 10469769244) (lf 43433863536647)) (node (lf 87421577519247) (lf 48384350666774) (lf 16107651184) (lf 87421577519247)) (node (lf 129205167055019) (lf 127558852591782) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 761917) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1269911) (lf 1695823) (lf 10604027934) (lf 1269911)) (node (lf 6509830173) (lf 53332287234073) (lf 126457662455886) (lf 6509830173)) (node (lf 26391433527310) (lf 130307900334251) (lf 26391433527310) (lf 26391433527310)) (node (lf 103916399648923) (lf 3162443) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10671562903) (lf 62127843434513) (lf 117659421818926) (lf 10671562903)) (node (lf 1876137) (lf 1810525) (lf 15435874400) (lf 1876137)) (node (lf 132503030833297) (lf 62129655578672) (lf 132503030833297) (lf 132503030833297)) (node (lf 4026925088) (lf 9664225296) (lf 4026925088) (lf 4026925088)))) (node (node (node (lf 109962438246537) (lf 126458200129735) (lf 15704719384) (lf 109962438246537)) (node (lf 14698127515) (lf 16309248211) (lf 131953610063926) (lf 14698127515)) (node (lf 15637749927) (lf 1908965) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 66528238960728) (lf 12685090997) (lf 12685090997))) (node (node (lf 113811198713999) (lf 129207314784459) (lf 131951865233436) (lf 113811198713999)) (node (lf 87421510402190) (lf 972895731106496662) (lf 14362001475) (lf 87421510402190)) (node (lf 4094009387) (lf 62129454243913) (lf 4094009387) (lf 4094009387)) (node (lf 3825655849) (lf 3326211) (lf 3825655849) (lf 3825655849))) (node (node (lf 1728667) (lf 43435675926542) (lf 131951999451166) (lf 1728667)) (node (lf 88521357631641) (lf 136903762043081) (lf 136353267253326) (lf 88521357631641)) (node (lf 96768768688270) (lf 129758144512170) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826842) (lf 3342691) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 118208171548823) (lf 132505178595533) (lf 15369355310) (lf 118208171548823)) (node (lf 125356406571176) (lf 121510733455517) (lf 16643981408) (lf 125356406571176)) (node (lf 102816619602099) (lf 1085497268139327664) (lf 102816619602099) (lf 102816619602099)) (node (lf 680003) (lf 126453501706256) (lf 680003) (lf 680003)))) (node (node (node (lf 95118293082253) (lf 14564270279) (lf 86871887822876) (lf 95118293082253)) (node (lf 120409073901723) (lf 14832836821) (lf 13825949774) (lf 120409073901723)) (node (lf 15637881001) (lf 57181517660230) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 16712114409) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 6241755211) (lf 95668115193886) (lf 1187857)) (node (lf 2214846489) (lf 1777753) (lf 1916995) (lf 2214846489)) (node (lf 15906218155) (lf 108807751488355205353373736) (lf 15906218155) (lf 15906218155)) (node (lf 3825639449) (lf 3260709) (lf 3825639449) (lf 3825639449))) (node (node (lf 14295441557) (lf 114363102445710) (lf 1523747) (lf 14295441557)) (node (lf 88521156264080) (lf 136903761928345) (lf 16242098262) (lf 88521156264080)) (node (lf 3288719405) (lf 7584194637) (lf 3288719405) (lf 3288719405)) (node (lf 499765) (lf 3187075) (lf 499765) (lf 499765))) (node (node (lf 14429905047) (lf 132505178579089) (lf 16241770542) (lf 14429905047)) (node (lf 100617059377319) (lf 53332488683552) (lf 16108003440) (lf 100617059377319)) (node (lf 133603213615283) (lf 134156727894226) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745097) (lf 136349106503696) (lf 1745097) (lf 1745097)))) (node (node (node (lf 43433863553039) (lf 15638077641) (lf 10469531676) (lf 43433863553039)) (node (lf 6936696433977169445004) (lf 1761367) (lf 1523813) (lf 6936696433977169445004)) (node (lf 1342096881098178570) (lf 128108608643239) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 30239925518358) (lf 1121530463204868280) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 7674638256168252833928) (lf 15906480331) (lf 113260301500446) (lf 7674638256168252833928)) (node (lf 2214830105) (lf 53332287348761) (lf 14631419982) (lf 2214830105)) (node (lf 15906349229) (lf 136904835915945) (lf 15906349229) (lf 15906349229)) (node (lf 136901614297257) (lf 3350935) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 30238650343447) (lf 62127843434573) (lf 100067235512366) (lf 30238650343447)) (node (lf 811043) (lf 120960977617098) (lf 1917146) (lf 811043)) (node (lf 7583703081) (lf 1080994217999302828) (lf 7583703081) (lf 7583703081)) (node (lf 103916399599773) (lf 86871082516496) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 119307817394325) (lf 120410953392339) (lf 113261912113206) (lf 119307817394325)) (node (lf 100067236446375) (lf 1594329250314862626) (lf 136354877866086) (lf 100067236446375)) (node (lf 16308953267) (lf 133605831098546) (lf 16308953267) (lf 16308953267)) (node (lf 47834058006599) (lf 100065759117336) (lf 47834058006599) (lf 47834058006599))))) (node (node (node (node (lf 92919001391241) (lf 127008023109831) (lf 14630977560) (lf 92919001391241)) (node (lf 102815008792731) (lf 133605361377491) (lf 15369420854) (lf 102815008792731)) (node (lf 11879653543) (lf 860261) (lf 16644980856) (lf 11879653543)) (node (lf 12416622771) (lf 1117027413064843444) (lf 12416622771) (lf 12416622771))) (node (node (lf 43433863667727) (lf 1486229663507824650) (lf 15369207836) (lf 43433863667727)) (node (lf 87971601793174) (lf 47834259308566) (lf 1982650) (lf 87971601793174)) (node (lf 102266259734699) (lf 127008761233574) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617260679318) (lf 2040049) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1466519) (lf 43985767317574) (lf 15369224222) (lf 1466519)) (node (lf 2214797329) (lf 66526963769369) (lf 15705161806) (lf 2214797329)) (node (lf 26391433494542) (lf 130307900137643) (lf 26391433494542) (lf 26391433494542)) (node (lf 103916399583387) (lf 3162451) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12282175639) (lf 62128917192781) (lf 14631157806) (lf 12282175639)) (node (lf 1482925) (lf 6510321749) (lf 1917024) (lf 1482925)) (node (lf 132503030800529) (lf 62129655382064) (lf 132503030800529) (lf 132503030800529)) (node (lf 3758489632) (lf 113259361976336) (lf 3758489632) (lf 3758489632)))) (node (node (node (lf 109962438312073) (lf 7047094345) (lf 131951596797976) (lf 109962438312073)) (node (lf 120409073885339) (lf 14564368595) (lf 16241836086) (lf 120409073885339)) (node (lf 12416589993) (lf 1941733) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 66528238960696) (lf 16443187381) (lf 16443187381))) (node (node (lf 113811198828687) (lf 129207314800843) (lf 16241623068) (lf 113811198828687)) (node (lf 1318945) (lf 118761685926038) (lf 1785923) (lf 1318945)) (node (lf 11879686315) (lf 62129454243881) (lf 11879686315) (lf 11879686315)) (node (lf 3825655833) (lf 3350935) (lf 3825655833) (lf 3825655833))) (node (node (lf 1728691) (lf 113813078204559) (lf 16241639454) (lf 1728691)) (node (lf 88521357631633) (lf 119311441666201) (lf 14631485526) (lf 88521357631633)) (node (lf 96768768655502) (lf 129758144315562) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643761306) (lf 3211625) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118209782161559) (lf 114912858316945) (lf 126455514972206) (lf 118209782161559)) (node (lf 1368103) (lf 121510733389981) (lf 15435874405) (lf 1368103)) (node (lf 12282405043) (lf 134706483716307) (lf 12282405043) (lf 12282405043)) (node (lf 811075) (lf 15704653840) (lf 811075) (lf 811075)))) (node (node (node (lf 112710479126669) (lf 15638012103) (lf 95667980976156) (lf 112710479126669)) (node (lf 14698373275) (lf 16443449557) (lf 14362820694) (lf 14698373275)) (node (lf 15637749897) (lf 57181517660198) (lf 15637749897) (lf 15637749897)) (node (lf 30790016974886) (lf 16712114393) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 79724190736521) (lf 6241787981) (lf 100066161770526) (lf 79724190736521)) (node (lf 53328528793625) (lf 53332287348821) (lf 16107044931) (lf 53328528793625)) (node (lf 12685025453) (lf 132506789404873) (lf 12685025453) (lf 12685025453)) (node (lf 8120639513) (lf 3326245) (lf 8120639513) (lf 8120639513))) (node (node (lf 99516339658901) (lf 113813011087502) (lf 13825064995) (lf 99516339658901)) (node (lf 319523) (lf 977398781112287384) (lf 136353804124246) (lf 319523)) (node (lf 3288719401) (lf 132507057873101) (lf 3288719401) (lf 3288719401)) (node (lf 499757) (lf 3219847) (lf 499757) (lf 499757))) (node (node (lf 118209782210711) (lf 132505178546321) (lf 136351119769646) (lf 118209782210711)) (node (lf 127005338443943) (lf 53332488618016) (lf 1982693) (lf 127005338443943)) (node (lf 16308936883) (lf 134156727894194) (lf 16308936883) (lf 16308936883)) (node (lf 1745101) (lf 85772107743256) (lf 1745101) (lf 1745101)))) (node (node (node (lf 43432789794827) (lf 15638143177) (lf 113260167282716) (lf 43432789794827)) (node (lf 8117288054694580748428) (lf 48934106488855) (lf 1876154) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 127008828350631) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107859607) (lf 958557) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1269909) (lf 14832771277) (lf 117658348077086) (lf 1269909)) (node (lf 53328528777241) (lf 66526426882073) (lf 13825212494) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 9150634525732254580904) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136901614297241) (lf 3178821) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 47830836387863) (lf 53331750412361) (lf 12483674158) (lf 47830836387863)) (node (lf 10773348927599370633250) (lf 120960977617050) (lf 16107913328) (lf 10773348927599370633250)) (node (lf 7583703057) (lf 1974385) (lf 7583703057) (lf 7583703057)) (node (lf 103915929829532) (lf 95667175669776) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 6789122479188201341064) (lf 133605092925651) (lf 117659958689846) (lf 6789122479188201341064)) (node (lf 126455515512999) (lf 133606435250403) (lf 16108044400) (lf 126455515512999)) (node (lf 16308986035) (lf 2007157) (lf 16308986035) (lf 16308986035)) (node (lf 56630687948871) (lf 12483493912) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 110511187435657) (lf 117661570236615) (lf 10201333784) (lf 110511187435657)) (node (lf 120407194837147) (lf 14698602707) (lf 126456051843126) (lf 120407194837147)) (node (lf 12416524455) (lf 893029) (lf 12416524455) (lf 12416524455)) (node (lf 12685058227) (lf 2039929) (lf 12685058227) (lf 12685058227))) (node (node (lf 96217938927759) (lf 120410416455883) (lf 126454307012636) (lf 96217938927759)) (node (lf 87971601793166) (lf 119311441748167) (lf 16644522104) (lf 87971601793166)) (node (lf 128654538801323) (lf 1908841) (lf 128654538801323) (lf 128654538801323)) (node (lf 1515577) (lf 2031856) (lf 1515577) (lf 1515577))) (node (node (lf 1728663) (lf 43985767317518) (lf 126454441230366) (lf 1728663)) (node (lf 6509830169) (lf 136903762043093) (lf 131955220676686) (lf 6509830169)) (node (lf 25841342136334) (lf 129207851638955) (lf 25841342136334) (lf 25841342136334)) (node (lf 102816351084699) (lf 3318163) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14429659287) (lf 62128917192777) (lf 11677728814) (lf 14429659287)) (node (lf 1876141) (lf 6510321741) (lf 16107044960) (lf 1876141)) (node (lf 1466419) (lf 62129386946608) (lf 1466419) (lf 1466419)) (node (lf 581699) (lf 14630912016) (lf 581699) (lf 581699)))) (node (node (node (lf 2885804043) (lf 7047159881) (lf 16241590296) (lf 2885804043)) (node (lf 12550660251) (lf 14832804051) (lf 136351656640566) (lf 12550660251)) (node (lf 11879653513) (lf 2007269) (lf 11879653513) (lf 11879653513)) (node (lf 12685058197) (lf 66528238829624) (lf 12685058197) (lf 12685058197))) (node (node (lf 95668115996815) (lf 119860593524939) (lf 136349911810076) (lf 95668115996815)) (node (lf 2214846493) (lf 118761685827734) (lf 786499) (lf 2214846493)) (node (lf 12684992683) (lf 108807456308923179341512744) (lf 12684992683) (lf 12684992683)) (node (lf 8120639543) (lf 3178789) (lf 8120639543) (lf 8120639543))) (node (node (lf 945853788618670228) (lf 114363102478534) (lf 136350046027806) (lf 945853788618670228)) (node (lf 88521357598865) (lf 136903762043033) (lf 14362083414) (lf 88521357598865)) (node (lf 96218677297294) (lf 129207784521898) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816283967642) (lf 3309929) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12282224791) (lf 132505178595529) (lf 15704899630) (lf 12282224791)) (node (lf 56628540153895) (lf 121510263619740) (lf 1917157) (lf 56628540153895)) (node (lf 133602945179827) (lf 134706483585203) (lf 133602945179827) (lf 133602945179827)) (node (lf 11953940565911115726914) (lf 131951059927056) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1171471) (lf 13490512009) (lf 100066027552796) (lf 1171471)) (node (lf 103914654638229) (lf 14564368533) (lf 1786042) (lf 103914654638229)) (node (lf 8560118009301034123400) (lf 57181517430822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 30790016974870) (lf 16712114361) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 97316511015049) (lf 7315628109) (lf 12483543070) (lf 97316511015049)) (node (lf 2214846481) (lf 53332287348809) (lf 16643981379) (lf 2214846481)) (node (lf 15906250925) (lf 132506789404841) (lf 15906250925) (lf 15906250925)) (node (lf 101717107974297) (lf 3162411) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 954862087519273109) (lf 1712209) (lf 16107044899) (lf 954862087519273109)) (node (lf 352291) (lf 1117012018828214424) (lf 1785952) (lf 352291)) (node (lf 3288719377) (lf 132507057873069) (lf 3288719377) (lf 3288719377)) (node (lf 499741) (lf 83572547584016) (lf 499741) (lf 499741))) (node (node (lf 1253401) (lf 1728595) (lf 12483739702) (lf 1253401)) (node (lf 127005875314855) (lf 53332220182560) (lf 131956831289446) (lf 127005875314855)) (node (lf 12550856883) (lf 134156727763122) (lf 12550856883) (lf 12550856883)) (node (lf 125358554317000) (lf 86871619387416) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 43433863536651) (lf 14564270217) (lf 117658213859356) (lf 43433863536651)) (node (lf 1302559) (lf 48384350765126) (lf 15436562534) (lf 1302559)) (node (lf 129204361732267) (lf 127558852821190) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352135846) (lf 958525) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1466517) (lf 15906513101) (lf 14631026718) (lf 1466517)) (node (lf 2214830097) (lf 53332287332377) (lf 13825253454) (lf 2214830097)) (node (lf 1433647) (lf 9150666052578913616040) (lf 1433647) (lf 1433647)) (node (lf 136901614182553) (lf 3293509) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 47832447000599) (lf 62128917192783) (lf 11677491246) (lf 47832447000599)) (node (lf 1417385) (lf 120960977551514) (lf 1982682) (lf 1417385)) (node (lf 97318524493969) (lf 62129454063665) (lf 97318524493969) (lf 97318524493969)) (node (lf 4026990640) (lf 100065222246416) (lf 4026990640) (lf 4026990640))) (node (node (lf 7969714099905612644488) (lf 14430150867) (lf 14631223350) (lf 7969714099905612644488)) (node (lf 126456052383911) (lf 128658297356515) (lf 1982698) (lf 126456052383911)) (node (lf 4094074931) (lf 136905641320661) (lf 4094074931) (lf 4094074931)) (node (lf 118211393167559) (lf 10201096216) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 109961364504713) (lf 126457663258823) (lf 126454038577176) (lf 109961364504713)) (node (lf 12550643867) (lf 16309215443) (lf 15704965174) (lf 12550643867)) (node (lf 11342766217) (lf 1876195) (lf 11342766217) (lf 11342766217)) (node (lf 16443154611) (lf 66527500640313) (lf 16443154611) (lf 16443154611))) (node (node (lf 113810124972175) (lf 129206509478091) (lf 15704752156) (lf 113810124972175)) (node (lf 87971601760398) (lf 118761685926086) (lf 13825065027) (lf 87971601760398)) (node (lf 128655344107691) (lf 66528037642343) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655861) (lf 3285391) (lf 3825655861) (lf 3825655861))) (node (node (lf 1466523) (lf 43985767284750) (lf 15704768542) (lf 1466523)) (node (lf 6509830161) (lf 119311441764505) (lf 16242032718) (lf 6509830161)) (node (lf 96768768688294) (lf 129758144512202) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826858) (lf 3162467) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 100615985504407) (lf 62128917192721) (lf 11677769774) (lf 100615985504407)) (node (lf 1876149) (lf 6510321693) (lf 1982560) (lf 1876149)) (node (lf 168228769128482) (lf 16175177905) (lf 168228769128482) (lf 168228769128482)) (node (lf 614467) (lf 9664462864) (lf 614467) (lf 614467)))) (node (node (node (lf 5033287691) (lf 14027399367) (lf 136349643374616) (lf 5033287691)) (node (lf 14698143899) (lf 16443416787) (lf 1523779) (lf 14698143899)) (node (lf 12416524425) (lf 1892455) (lf 12416524425) (lf 12416524425)) (node (lf 16443220149) (lf 66527433523256) (lf 16443220149) (lf 16443220149))) (node (node (lf 113261375783055) (lf 128656686547147) (lf 10603487262) (lf 113261375783055)) (node (lf 53328528793629) (lf 118211594469526) (lf 15435874371) (lf 53328528793629)) (node (lf 11611234445) (lf 108807751456828358694338600) (lf 11611234445) (lf 11611234445)) (node (lf 66524279136281) (lf 3195173) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10537345173) (lf 114363102478478) (lf 12214255651) (lf 10537345173)) (node (lf 88521223381137) (lf 136903762026649) (lf 15705227350) (lf 88521223381137)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 3342697) (lf 1548349) (lf 1548349))) (node (node (lf 14429708439) (lf 132505178595473) (lf 131953073193006) (lf 14429708439)) (node (lf 56628540203047) (lf 53332488683600) (lf 16107044965) (lf 56628540203047)) (node (lf 12550840499) (lf 133605898215603) (lf 12550840499) (lf 12550840499)) (node (lf 1679561) (lf 16241524752) (lf 1679561) (lf 1679561)))) (node (node (node (lf 25840603766799) (lf 14564335817) (lf 12483526684) (lf 25840603766799)) (node (lf 121508719730837) (lf 16443482325) (lf 1523808) (lf 121508719730837)) (node (lf 1400875) (lf 56631426072614) (lf 1400875) (lf 1400875)) (node (lf 30790016876566) (lf 136905641238713) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 114909770817673) (lf 14832738507) (lf 10603749406) (lf 114909770817673)) (node (lf 6509830175) (lf 66526963769431) (lf 117661569302606) (lf 6509830175)) (node (lf 12684992653) (lf 136904835915977) (lf 12684992653) (lf 12684992653)) (node (lf 101717107875993) (lf 3277107) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1237015) (lf 53331750412365) (lf 1982499) (lf 1237015)) (node (lf 417827) (lf 121510733439179) (lf 15436824678) (lf 417827)) (node (lf 7583703087) (lf 130307900154029) (lf 7583703087) (lf 7583703087)) (node (lf 103916399665309) (lf 85771570872336) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 101715094462613) (lf 185823102918722) (lf 12214362166) (lf 101715094462613)) (node (lf 127005875364007) (lf 1859683) (lf 16242229350) (lf 127005875364007)) (node (lf 133603213631667) (lf 1099011914909499570) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630279) (lf 95667712540696) (lf 1630279) (lf 1630279)))) (node (node (node (lf 43432789794823) (lf 15638012041) (lf 14631010332) (lf 43432789794823)) (node (lf 88521357615255) (lf 48384350765078) (lf 1917114) (lf 88521357615255)) (node (lf 129205167038635) (lf 127558852821158) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135830) (lf 893021) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1728661) (lf 15906611405) (lf 10603986974) (lf 1728661)) (node (lf 53328528777233) (lf 66526963769417) (lf 15369617486) (lf 53328528777233)) (node (lf 26391433527334) (lf 130307900334283) (lf 26391433527334) (lf 26391433527334)) (node (lf 1116994424494424216) (lf 3342661) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 47832447049751) (lf 53331750412305) (lf 113261375242286) (lf 47832447049751)) (node (lf 1482921) (lf 120410617757850) (lf 16644784248) (lf 1482921)) (node (lf 132503030849705) (lf 62129655578704) (lf 132503030849705) (lf 132503030849705)) (node (lf 4026990624) (lf 12483428368) (lf 4026990624) (lf 4026990624))) (node (node (lf 7969822186296669536392) (lf 133605361361107) (lf 12214599734) (lf 7969822186296669536392)) (node (lf 7046832169) (lf 133056343867619) (lf 16644915320) (lf 7046832169)) (node (lf 4094107701) (lf 136905641320629) (lf 4094107701) (lf 4094107701)) (node (lf 127007486189767) (lf 113259898847256) (lf 127007486189767) (lf 127007486189767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90a282c283054d 0x85c0fa450784ba 0x142e0aa81e28a13 0x722286c0ef062d) (w 0x9ac127450f8082 0x144617d831c84d7 0x64a165c2cb03e9 0x8ac16c4193835a)) (q (w 0xcf6084833c8a27 0x14560318179033d 0x5e41bc831b0345 0x14660bb819e8a2f) (w 0x78a28dc25505e9 0x104052451d82ae 0xadc1c6451f814e 0x148e09084348a43))) (q (q (w 0x6941c645258862 0x14a604782da8a4f 0x3d419081110339 0x2dc05a83e68a57) (w 0x14b615b82f4816b 0x4fa297c18b0705 0x8ac213453182ae 0x11e2299c41f0836)) (q (w 0xb2a29ac4590056 0x3dc0d142cb858e 0x11ec15b848c8a6f 0x6b4274453988fe) (w 0xe9c1db453b88fe 0x7b20b3c3b102ce 0xeac1d943a78776 0x11c0e343ab81b6)))) (q (q (q (w 0xece08d83b18396 0x2341dbc0610145 0x14f618683728777 0x2a229fc2850555) (w 0x1bc05145418056 0x151617d83488a87 0xde22a3c08f0145 0xc341b8454985f6)) (q (w 0x9f4155454b860e 0x5d40cf454d858e 0x11ca2a8c0630a9f 0x65a2a9c461056e) (w 0x7540ef455580ba 0x156606480a28aaf 0x3bc26b406980d2 0x204051455b88fa))) (q (q (w 0x60c0c481c88abb 0x93c10782088abf 0x4ac093425384a6 0x4ae14682ec824f) (w 0x77a2b0c1650329 0x15960e48563839e 0x159e0d581ad081d 0xe322b4c1ad08b1)) (q (w 0x6bc1fa456b835e 0x15be13681f48adb 0x78a17fc30705fd 0x4840a44571835a) (w 0x15d614282de8ae7 0x11405145778126 0x15ee07781428af3 0xb6a2bec0590329))))) (q (q (q (q (w 0x40c0a4457f8126 0xf0e1e883c28207 0xf022c0c37b0719 0x8ac16f43c187a2) (w 0x85410981148b07 0x11bc0aa83ec8b0b 0xe2a2c3c13d02ae 0x12416e458986f6)) (q (w 0x81a2c6c2d90b17 0x163e15782ab0422 0xb7a2c8c1fd0559 0x4140cf45938506) (w 0x104155459581f6 0x2a22ccc2db0b2f 0x124155459b811e 0x8de11b82da8b3b))) (q (q (w 0x3ea2cfc0f9063d 0x16540d145a1820a 0x1b405180470b47 0x16062c083748b4b) (w 0x68a2d3c18f0705 0x5dc0e645a982ee 0xbf618382fc8b57 0xb6c2d6c29706e1)) (q (w 0x8ac12645af84fe 0x16ce15c82f08b63 0xe0a0b3c16701b5 0x16d61ba82ab0526) (w 0xb642dbc2e105e1 0x8dc16f45b98506 0x16ee0bb8378846f 0x7220b5c16b033d)))) (q (q (q (w 0xd140e645bd8122 0x170604882df0b7f 0x2a2e1c25d0489 0x63c0e345c5842a) (w 0xae415045c7830e 0x40c0a645c980b6 0x172e06680a68207 0xd7a2e6c17706e5)) (q (w 0x292132c32904ca 0x9741af4329810a 0x174602b82a08b9f 0x10c42e9c05f0541) (w 0x3d419a831e8bab 0x176612d82f48baf 0xa821edc25f07b5 0xb9c17845db83f6))) (q (q (w 0x104c21880af0bbb 0xefe1df81ec8bbf 0xaaa2e9c5d308b1 0xc9c18845e180e2) (w 0x179602182aa8bc7 0x77a188c2f70621 0x95417945e7818a 0xa5c02383748bd3)) (q (w 0x118c16f82d90bd7 0x118c02382da8bdb 0xcfc1b88379052e 0x31417845ed8bda) (w 0x17c605b81de8bdf 0xa9a2f9c0470b5d 0x82412645f5840e 0x3ee07d819c8bef)))))) (q (q (q (q (q (w 0x8fc11c82d908c5 0x17b623485ed03ea 0x118a2fcc1fb0539 0xa040fa45fb8512) (w 0x17fe2a982f08bfb 0x67a300c25d05dd 0x81418e4603808a 0xc7419e83228c0b)) (q (w 0x17b62fd85ec867b 0xaac05782b10b71 0x104c04780410862 0x8dc11482d905d6) (w 0x119423481f508c6 0x10c405782f28b73 0x117c12e845b0122 0xbac11d84130bee))) (q (q (w 0x8dc11482d905c2 0x11bc23481f508c6 0x181e11385f68bf7 0x16e62dc85fb08c9) (w 0xe0a0f6c3bd03d9 0xef61b88379030e 0x10409180e30b69 0x8dc1d18093008e)) (q (w 0x8a42dc85ed0696 0x17fc231846903ea 0xbac20984650182 0xe8c11482d905c2) (w 0x11a40fa85b908c6 0x16e616285e48b6b 0xd2c16f81c508b5 0x117c0fd8506838b)))) (q (q (q (w 0x7142fdc2210456 0x16e4230837d06ea 0x118c1d1846508de 0xdf41ba846b0bda) (w 0xd441af41c58b6a 0x16e602180a286a3 0x15a22ffc22d068d 0x116a2b4c38d02f2)) (q (w 0x182e1ba860982f6 0x2dc19d851b06d1 0x76c21880dd0266 0x116c0e385c10116) (w 0x11a43048379068a 0x11bc23181c50bda 0x7ec23285530a0e 0xb6c289822108be))) (q (q (w 0x182c1c0829705b2 0x118c23581c50b6a 0x144c2fa41c588c2 0x7143058293052e) (w 0xb7a0e2c5b508c6 0x17cc1bc451b8bf6 0x15a22dac1f3045a 0xdc41bd83790aa6)) (q (w 0x80c153447388e6 0xdf42da84730ad3 0xbec1a383710526 0x11ce23281c50bda) (w 0x11a419e81f70a0d 0x18122dac45f08de 0x16d41c983910bca 0xef22dac37906e2))))) (q (q (q (q (w 0x7d411385b50746 0x884234846508e6 0x17b40e282fb068e 0x11ce0d981de838b) (w 0x14ba2dac1ab03c5 0xc341c1452f861a 0xd6618583588707 0x169a19dc3090675)) (q (w 0xc0c19645a7852e 0x88e0f38222865b 0xcba08cc0d50231 0xc0c198432f8606) (w 0x9de0f482768663 0x153217cc0d905f1 0xea400045f380ca 0xea61d680da8003))) (q (q (w 0xf1a06dc3af01b5 0xf441da43ad87a2 0x36e1e980da875f 0x20f6c3c503d9) (w 0x7ac17c40018772 0xc342d342f98602 0xed602285a28603 0x7340e4812d0249)) (q (w 0xdca1e2c0490773 0xa342d643c78096 0xdcc147837887a3 0x169e02f819487a7) (w 0x67a2d6c1d30755 0xaba2fac17900da 0x1b405145fb850e 0x182e09883588c13)))) (q (q (q (w 0x183e1a3860d869a 0x11aa308c1ed0799 0xf2c19645f98bf2 0x9d414e40db81b6) (w 0x184e0d285568797 0xed2307c22b0c1d 0x40419643b58096 0x185602282a6865b)) (q (w 0xccc18e4617855a 0x67a30cc2fb0402 0xbec1de461b836a 0x187e17d83468c3b) (w 0x8ce11982310485 0x71213bc2770539 0x188623481f504fe 0xcb61c4832d0719))) (q (q (w 0xe261a98229068d 0x91c121800f0445 0x88e1418598801f 0x18821e7c3ab079d) (w 0x7c40e245998452 0x452311c4690c3a 0xa2431141158006 0x4c40f783588c47)) (q (w 0xbec30f834d0bda 0x188e31184708c4b 0x77a313c25d05e9 0x188c2364629834a) (w 0x7140f883828c47 0xdd417e83450b8e 0x10c42e981770b76 0x7ec16d82d90122))))))) (q (q (q (q (q (q (w 0x11c4311845b08d6 0x7222e9c4610aa6 0xdd417683010116 0x7140bb81ef03e2) (w 0x28a315c46d08b6 0xf6c17a45d18ba2 0x17542e880ab0196 0x11ac315845903f6)) (q (w 0x22c23085530c46 0x7140f781f105da 0x116c2e9847108da 0x17460c7838287b7) (w 0x174e04580910bbd 0x11ac0fd83cb07b5 0x118c2a984610c46 0x88c15885d287b7))) (q (q (w 0x11c422d828305b6 0x5ec0e6455387b6 0x164c2eac3450ba7 0x7c41de82ed0116) (w 0x11a423681c503de 0x154c22d84710506 0x1321edc46307b6 0xf6c2324469809e)) (q (w 0xf1602583c487b7 0xd622a9c51108d5 0x177e1a68347023e 0x67212cc25906a1) (w 0xb9c179435182ee 0xbac17481f48c47 0xd3411f860a8c57 0x974179423f868e)))) (q (q (q (w 0x3c1e083a68c17 0xf0615882f4801f 0xd1a316c3a308dd 0xb140fa462f86a6) (w 0xcdc18e42c58592 0xc7410886048c63 0xb4416781f48c0b 0xa4411d8508859f)) (q (w 0x18ce02d82a08a13 0x71231ac1750345 0xbec1088605054a 0x84c15342a58a22) (w 0x1892302c283038a 0xde22ccc3370b32 0x5dc0e446378512 0x18ee020819e8c73))) (q (q (w 0xa0c16481c508d9 0x18f6238846307b6 0x9d4114861f0bf1 0x118c0e285ed0c42) (w 0x11c4158821b08da 0x146a2f6c63d08c2 0xfdc31984310122 0xf2c15881c505a2)) (q (w 0x118c158846508b6 0x17b4152846b03f6 0x1184120847107b6 0x5c41ba41c58c7a) (w 0x71431642a586fe 0x154a0e2c46d07b6 0x3a1e5c1f703f6 0x180415a82b304b2))))) (q (q (q (q (w 0x9742cc846b03f6 0xc9422e846706b6 0x11b4231860508c2 0x9641cf835e84b3) (w 0xc941d1846f04ba 0xd7e2ea837884b3 0xa0c2cb817b0b26 0x10c404580a487ef)) (q (w 0x2ac06080b70826 0x974123801505e6 0x116c1fb84610796 0x119412c846308da) (w 0x18b41ed8471038a 0x189423543f787b6 0x141c007822104ca 0xd6c236845d08ce))) (q (q (w 0xb94171839f04ba 0xb8411184610796 0x964236846307ee 0x11c41ed8465038a) (w 0xdc20e2c3db0c5a 0x5dc07d4259878e 0x9c06580a481f7 0xe7e11f858c84cb)) (q (w 0xf2e12682110bed 0x48a1edc28b0a25 0xa3c28943f78262 0x80c30b4461852e) (w 0x11ae115839e88cf 0xb72237c18f0391 0xa441ed451b8c56 0x154e113862e87b7)))) (q (q (q (w 0x162e115858b0a25 0xb7a028c0510099 0x6ec28a45998512 0x178614385e08bab) (w 0x1f22f6c37d06e1 0x24c16f45f780c2 0x118c11585f98512 0x71422f847108b6)) (q (w 0x89c13541c588da 0x116e113824c84d7 0xaaa22fc2690add 0x7bc3034463850e) (w 0x15be0ff863088db 0x21c300c17b0391 0xc4e17b83128c0b 0xd6219ec2fb0679))) (q (q (w 0xfe2303c38301c6 0x2dc062843300c2 0x17062e083788c43 0xae423e85b705b5) (w 0x1bc030847b07f2 0x28631080a1008a 0x105421986210ab9 0x188605580c1016e)) (q (w 0x11f2312c081076d 0x502316c4750122 0x904017462f822e 0x1662018c031027a) (w 0x11f4243848b0456 0xc6316803108f2 0x32c2ccc5dd0829 0x188405080a30197)))))) (q (q (q (q (q (w 0xa641d1847f0a72 0xfe415c82f48c63 0x28412e80a3019a 0x18b431884890c42) (w 0xc41ee802708f2 0x4842e940a188fe 0x11d4243848b0c63 0x28605084590c5a)) (q (w 0x2fc05180810829 0x6cc24640bf8156 0x28c04085988c67 0xc41ee86210196) (w 0xc6050847b00de 0xaac065c28508f9 0x11ec03780310562 0xaaa018c47f0142))) (q (q (w 0x4840e643c18782 0x2fc06583c08b33 0x941ee853504be 0x11ec018845900de) (w 0xd32018c47f0142 0x56c0f040a185f6 0xb84294847c817f 0xc431680a9008a)) (q (w 0xae405280ab05e2 0xfe423f806f08f6 0xc431680a900c2 0x32e0ab81e08063) (w 0xf060a881530751 0xf760e581850399 0xa2e149828b06e1 0xa2a29ac1210395)))) (q (q (q (w 0x3f40a6462185f6 0x49c0a641038206 0xc421941278296 0xd2411c822c8c5b) (w 0x183231fc34d0c7b 0x18da306c61f05f6 0xdfc1b9464182f6 0xa4416d464382e2)) (q (w 0x9b4126464583ea 0x165e2cb859284db 0xa2e14585e507a5 0x163a2a3c06f0a8d) (w 0xa0c1bc45e5850a 0x8dc10886448c8f 0x1912324c2af0556 0x3dc0d04645846e))) (q (q (w 0xac03680a88c97 0xa4c1c983828c9b 0xc8c08480f88c9f 0xfdc1a340f9863a) (w 0x80c07c431d869a 0xc5e17b831687ef 0x16d21d4c3af0751 0x3bc18a43af82ae)) (q (w 0xaac1008644862b 0x55c0a04645855e 0x194e317834a8ca3 0x67232ac2b10559) (w 0x19660d086578086 0xdd232dc0ef09c1 0x5540f0465d808a 0xd2411c834c8cbf))))) (q (q (q (q (w 0x196e32d847e8473 0xa7a330c1570285 0xd541a4466380be 0x199e04881cc8ccb) (w 0x3a21dbc08f076d 0x46c07446698886 0xdcc1e9852e8cd7 0x19be17d831e8cdb)) (q (w 0x51a338c189038d 0x19c2339c10b020a 0x99c26246718306 0x23424b467584be) (w 0x19e624d80e88cef 0x19ee21682c307e5 0x19f626f82c30805 0x150a2c7c2870b1d))) (q (q (w 0x8dc1174543811a 0xb9c20f422f85be 0x11e2340c2f10cff 0x7ec242468383f6) (w 0x16e62dc81c88d0b 0xa82343c0870391 0x48431f46858d0a 0x15e62bc822e8c7f)) (q (w 0x722344c67f09a9 0x1a2e04982df0096 0x1a36300804906e9 0x7d2347c00500f9) (w 0x22c16d427384e6 0x9a6134845a8d23 0x116e10d82110a21 0xbec31084430779)))) (q (q (q (w 0x1a56079831c8d27 0xde41bf817b0cd2 0x10c234bc2fb06e2 0x93c07980150ca2) (w 0x112430f831f047a 0x19a42a982270672 0x110c1be837f03ea 0x7fc17d83c705f6)) (q (w 0x89c2fe423d822e 0x110c11e81310c3e 0x8e42fe423d83fe 0x7fc17d8443047a) (w 0x19a419c831e847b 0x89c30f83570d2e 0xdc41be837f03ea 0x7fc17d8443047a))) (q (q (w 0xef4144843c847b 0xd5e17d844303e6 0x19a419a8695063d 0xd34306813102f6) (w 0x10f2098c2fb0c3e 0x7d41e882810a26 0x110c0ff823d06ae 0x15b41c5423d85f6)) (q (w 0xdc41bd869300fe 0x444089844d05f6 0x48c079831f064a 0xef2088c2fb0cd2) (w 0x814322822d03e6 0x37408e859f0426 0xf402184330222 0x12c0b98179008e)))))))) (q (q (q (q (q (q (q (w 0x5ec11e82fb0886 0x7bc14485fe807b 0xf41bc8287040a 0xf611e82fb0686) (w 0xef4088c2890459 0x8e411e844303e2 0x812091c2fb007a 0x9fc02380430c8a)) (q (w 0x48c0fa83d3047a 0xbec221803d0472 0xbec01e8239045a 0xe04098403d847a) (w 0x7cc1e9827b06e2 0x110c14383bd05f6 0x8f4102803d05f6 0x15ac0cf8432807b))) (q (q (w 0xfc03f83f50576 0xef4297804b008a 0x85421d825906f6 0xf40f882110402) (w 0xf617d8443089a 0x7bc08883a30c19 0xa1c102803d047a 0x5ec21a403d847a)) (q (w 0xf617d803d06f2 0x7d201fc1f30459 0x96203fc3530666 0x67c07c411186fe) (w 0xe041de80450247 0x9640c3818b0886 0x148c17d803d0222 0xe0c1cb81228223)))) (q (q (q (w 0x19a408e828f06da 0x11428881090222 0xdcc17d803d0646 0x3e2091c2fb0096) (w 0x48c1bc413182f2 0x444334811d0262 0x144417d83230212 0x4f407c4111807a)) (q (w 0x19a40b983d281f3 0x424221866500fe 0xd2401e85110646 0xcf203fc2fb0222) (w 0x7d2084c1f106fa 0xdc408483bd066e 0xf428884430096 0x1fc17d81110472))) (q (q (w 0x7d419b86068213 0x1fc084837307a6 0x144408883490472 0xf622182fb007a) (w 0x101203fc22b049d 0x13a2084c2b70576 0x426084840f0572 0x134c26682c30801)) (q (w 0xae427341098212 0xbf41bc4111881a 0xf601e844a8247 0x4c617082db0d11) (w 0x2d41ec80c7087d 0x5ce0118478816b 0x17720c3c54b0779 0x23c2bc41f38182))))) (q (q (q (q (w 0x8b60bd868c8403 0xdca11ec0c508e5 0x1442147c3d30706 0x97c20d42bb840a) (w 0x6140cf431f87ae 0xc8e0408608830b 0x1b4199c1790345 0xcbe1e7832e867b)) (q (w 0xd0e1f382610975 0x8e61a4823906b1 0x19b21abc06b033d 0x3d417e436d82ee) (w 0xdf60bb8351051e 0x3a21c0c30701d1 0x4841d8438382d2 0xef61418370872f))) (q (q (w 0x71a1e3c08b05b9 0x42417843cf82ee 0x3dc02081a287a3 0x10c602081cc87b3) (w 0x4d611c81350691 0x672221c1750391 0x7ec21c419d81ee 0x13360d7855488e7)) (q (w 0x134e33886730701 0x3a2237c46f0b99 0x12fc074452389da 0x130407784788a97) (w 0xcc630883308ad7 0x10022b6c1fb0b91 0x11ea200c05f00b2 0x16e20083f900b6)))) (q (q (q (w 0x1412200c2830c91 0x141210dc2130436 0xdd2107c20f042e 0x86c0fa82970086) (w 0xa0c16d82370802 0x7ec011824888f7 0x167e02f81968af3 0xa240e683450b75)) (q (w 0x17322eec0930bf2 0xf3a2fec36d072a 0xa4c2974607823e 0x3bc266460d86ea) (w 0x17e4144835e899b 0x138c1afc17b0126 0x184624b84d509ce 0x77a30fc26f06d1))) (q (q (w 0xd9c09a46458162 0x19740cf41358692 0x10c32e436782f2 0x194601184ba8c93) (w 0xdd232ec0230285 0x7ec123466982ee 0x7b617181ec8cdb 0x16e22d6c1d10b59)) (q (w 0x4e41d846738106 0x8e609083490472 0x46228cc0450a31 0xb8c1df400d801a) (w 0x17f428c411985ca 0x195c32545198b76 0x340a1464b81ee 0xafc2ec400d827e)))))) (q (q (q (q (q (w 0x7b617281ec827f 0xec215fc2890afd 0x24c2e9457f839e 0xd9612e83648bb3) (w 0x133c249835f0995 0xa241ba435f89a2 0x195e0118144899f 0xd2a21dc05b0875)) (q (w 0x9c4139411d823a 0x9ce170860a84e3 0x77a1a5c0f10cb1 0x6b420a468d835a) (w 0x132412f82f28d27 0x64a34ac2f1056e 0x5542b8469782ca 0x7940f482a28ae3))) (q (q (w 0x1a6e0fd850c8d33 0xa8234ec1650b4d 0xfc20fcc1f9056a 0xfc634a82f1056e) (w 0xb9c216831f0a59 0x87c004431f87e2 0xf8c12e83ec843f 0xce419043ed8cea)) (q (w 0x5ce0b984328643 0xfc62b3863307f1 0xa6402d805d07e9 0x5840b180e88acf) (w 0x19d60d6851c8c67 0x51234ac62f038d 0x13cc074469f802a 0x1a8e0ea84288d43)))) (q (q (q (w 0x68218ac1fb0629 0x2dc0f141a1834a 0x1a9e1d081de8d4b 0x1a8e0ef851d0d45) (w 0xd5a354c1cf0275 0x4ea355c1b502da 0x4ee008811f06aa 0x1ab606080c707ad)) (q (w 0x1abe0d682b7071d 0x10b21d6c3ad0781 0x6b426443c18d26 0xadc150469388f2) (w 0x8c21a46b183f6 0x3141fa46b38922 0x2bc1f946b5816e 0x2ec20840af8166))) (q (q (w 0x3a2057c0af07ea 0x7ec27a40b389e2 0x12e400c83e48177 0x1ae6115831c8d6f) (w 0xaba230c4610a5d 0x87416a46bb8636 0x131c12f83ee8d7b 0x1c40ba85a28d7f)) (q (w 0x153e038854e8b47 0xb52156c2030559 0xb5615582af0422 0x5aa31dc63b0391) (w 0x1784084416b80c6 0x1a1e0bb86868d83 0xe7a361c42301d1 0xae420e439f8452))))) (q (q (q (q (w 0x23c30446c587e6 0xc26184847a8d8f 0x143a0c8c1910acd 0x5a4237447b8086) (w 0x143e0bd85dc88df 0x61209dc1610275 0xc0c19741858312 0xdf606f837c865f)) (q (w 0x4ea2b3c2fb06e1 0xe241cf413b83b2 0x11ce2398444873f 0x177624e81fb0921) (w 0x19b2364c0190cd9 0x1a64254426184c2 0x124c15b84968d97 0x1b3633d84208927))) (q (q (w 0x1292367c28305b1 0x11416f46d18926 0x1b56038853e8da7 0x1b5e17e846f051d) (w 0x16560bb85950b51 0x18c2a885a10c69 0x1b6606683ba8b43 0x3422e5c0250b95)) (q (w 0x33c03d46db804a 0xaac1af46dd809e 0x73236fc2b1056e 0x1b8e09086e182ea) (w 0x1b9606080b70821 0x1b92373c0b70871 0x7ec26346e9810e 0x73409086d68dd7)))) (q (q (q (w 0x1bac27b46d782ee 0x57c07881468dd7 0x6cc28a840282bf 0x7240e781df034a) (w 0x1bb626e849502ee 0xd7a1dac3b505b5 0x1b5615882b70daa 0x14ba301c04b0c05)) (q (w 0x5e42fa8375052e 0x16de36a85b68beb 0x1340c2809703b5 0x25e0ba81cd025a) (w 0x168c04b806307a1 0xed417084a30886 0x9b437540978dda 0x134415b829d03ee))) (q (q (w 0xbb4185851b0b46 0x9d416b828d068e 0xe2425183b5012e 0xbfc37683a509fa) (w 0x25e25184fd0dc6 0x9b637685b705b5 0x9b2126c45f0499 0x25e04b86ed0512)) (q (w 0x522136c0870d01 0x4d41a682af0496 0x48431f80410092 0xadc26541358b46) (w 0xbfc27e813504da 0x128c04b8093012e 0x11c0248378826b 0x92e12a83688293))))))) (q (q (q (q (q (q (w 0x67c36f837b0a4d 0x11c020804906ea 0xf5204bc097026a 0x182209ac0c7018a) (w 0x168435a426d8156 0xed605b8434851b 0x9b4146809704da 0x2ac2d2428d812e)) (q (w 0xf5637483b487a3 0x25c14683d1012e 0xf4605586c6851b 0x10f2265c6e309f9) (w 0x9b604b826d016e 0x20405380250d59 0x9b41ea80ab0082 0x132a053c28d012e))) (q (q (w 0xf441da828d0dae 0x1b940448097014e 0x25e04b80a707a2 0xffa053c1770a55) (w 0x42c335426d8162 0x17920a6c14b029a 0x1c42fd428d80e2 0xf560ab836087a3)) (q (w 0x14a20c8c1910875 0xc2c1a3443b8512 0x1b9c25d430b860e 0x111c05b84e2868f) (w 0x101406183e68997 0xc1c14740c3826a 0x2b421f413581ce 0x1f228dc6e50842)))) (q (q (q (w 0x1122293c04f00ca 0x1222294c43904ba 0x19aa295c40b0356 0x5c60e581c902e2) (w 0xee20e5c0710345 0x3cc19045a182f6 0x168e0d2851c8643 0x11e41ff80c5075d)) (q (w 0x77a2d2c4bb098a 0x3bc244457f8afe 0x2dc22645b789ea 0x2dc21945e589d2) (w 0x1b6c05445fb88fe 0x64421946098146 0xdfc074405b80b6 0x194231419184b2))) (q (q (w 0x118e0fd82a286ff 0x10aa31fc2210489 0xe8c28046238c46 0x1a0617082f28cd7) (w 0xefa363c1cf0195 0xd8a15ec2bd0582 0x8d613182f3046a 0x140a131c25d048d)) (q (w 0x6dc08a42c18746 0xcba08ac0f5066a 0x1574215432f8202 0x2ac05b844b0182) (w 0x314225840d00c2 0x142401c4335816e 0xcd4273403980fa 0x2e10e800a866b))))) (q (q (q (q (w 0xd3c110865309f9 0x32a10ec24506c6 0xb5c11f455d83aa 0x85c10885b085af) (w 0x194e04882dc842f 0x484218c1750861 0x1b5e09081028dab 0x18d236dc2b90c4d)) (q (w 0x6e40cf46e581ea 0x1bae046855e8dcf 0x16d22bdc1550af5 0x4842bf46ed8162) (w 0x1bbe0d6859e8aff 0xbd2378c0ad03c5 0xd761c781e306ba 0x1bb21c7c26705e5))) (q (q (w 0x3fc06d46ed82ae 0x3fe09281c681b7 0xefe15982b5077d 0xe0c0598189033d) (w 0x67a059c0f109e2 0x23422480ad0c26 0x2cc0ec84290382 0xbfc1a484fa8383)) (q (w 0x4e409681c10b56 0x2ce22180f70166 0x18d4059809309b5 0x7062b1847a8167) (w 0x3dc02282fd0b75 0x2ca1a4c12106a2 0x109a059c4fb0daa 0x6b42524383815a)))) (q (q (q (w 0x12542c1849e89e3 0x1b5615b82f08c27 0x872379c05f0545 0x1a3a10ec02304ba) (w 0x1a5c245468f819e 0x15f60d5857c8d2f 0x1a5237ac0870131 0x67a34ac1570d8e)) (q (w 0xb7a0b4c1b502d2 0x10fa095c2dd0256 0xb7635a84050162 0xfb61f6834309c9) (w 0xcba363c1d90d0d 0x642105c3610416 0x114301852f0dce 0x17342dd83d3061a))) (q (q (w 0x157c074419182ee 0x24c2374361820a 0x5aa237c177051e 0x5ae04986390312) (w 0x5ac1c081b706f9 0xbec2d58639025a 0x132425d80970126 0x106a0b5c3a308de)) (q (w 0x6dc0f983810d8e 0x5ae0b584b886fb 0x106c34381cf0479 0x5ac1ff846f83e6) (w 0x132425d84b7056e 0xb0c237416b8746 0xdf418d865488df 0xd5c035828f0346)))))) (q (q (q (q (q (w 0x25c23783ff0d56 0x5dc25d84c902d6 0x1ba40ef406b8746 0xecc37181cf011a) (w 0x6dc2ca82fd0702 0x18c0d285fd036a 0xbec27f416b8a2a 0x5ac147c5150bfa)) (q (w 0x17841af8109056e 0xa3a18dc3a30562 0xdec0c581bf071a 0x67c33480f5034a) (w 0x5dc02080490346 0x69435a81de837f 0x14dc326835100c6 0x18e40e7817701ee))) (q (q (w 0xee417d8190851f 0x18e40968177051e 0x80c1e841918b56 0xe8c0df8190851f) (w 0x5ac20741918636 0x18441d18191012e 0xd9c1b081a282d7 0x16ac09681770c92)) (q (w 0xafc26f41bf8c72 0x644308431b8602 0x19a402481be8323 0x1a1c0f9842c837f) (w 0xac4360431b8636 0x5dc09a81bf0636 0x1d43088191012e 0x1ae03583a302d6)))) (q (q (q (w 0x17f203ac51d0389 0x131426483270626 0x6fa09ac4c100d6 0x3ac25f8135072a) (w 0x19a417d83c4826b 0x66c0bb85370b9a 0x106c378843882d7 0x55c2d08087011a)) (q (w 0x13140bb8537038a 0x4e42a2419180d6 0x3a40c8811f0c0e 0x41409a816b0316) (w 0x4d625f81a50336 0x4e6218812d08f5 0x1b428a826d0871 0xd240e2815703c2))) (q (q (w 0x67c26281cf0862 0x11ec0358177026a 0x4d60bb8135033e 0x73c03686450871) (w 0x152c0db83ff08f6 0x11ec0c48431025a 0x4d42d48351034a 0x5ae1c0853c826b)) (q (w 0x5dc2d5812d06c2 0xe920c8c189020a 0xc1c0df819b872a 0x67c2fe8177033e) (w 0x1142dd426d82ee 0xd1434f82528627 0x3ac07a81c5024a 0x45c03883510692))))) (q (q (q (q (w 0x63c09c83810862 0x11ec1898307037e 0xc1c0df819b04da 0x1ac09a826d0626) (w 0x68c0c8863880d7 0x67a07ac177033e 0x62c0df41358692 0x13f41e780ff026a)) (q (w 0x19a2071c0e309da 0x38c0c784d90512 0x70c1dc40e389fa 0x3fc04985aa81ff) (w 0xbf207fc4d909fa 0x3fc27e814907b2 0x111c3228408826b 0x148c03681a5036e))) (q (q (w 0x3d42d5811b0692 0x13f40e780ff026a 0x11ec2d440ff81c6 0x38c08d852301e2) (w 0x38e27e80ff079e 0x3ac08b865700d5 0x7141e7847b0b52 0x38e27e80ff01c6)) (q (w 0x18e4071808d088d 0x3a2071c4fd01fe 0x38c24f40f182d6 0xa0c35d82fc81c7) (w 0xedc22340ff8c8e 0xac10041358812 0x7342658329024a 0x127c055808b03b2)))) (q (q (q (w 0x2e409a412589b2 0x2ac0928427015a 0x47c332412589b2 0x4560b18114826b) (w 0x25a06dc30301b5 0x4940e44097870a 0x22c1c14139893e 0x13642de84470272)) (q (w 0x127a092c49f024a 0xee409cc4d90126 0xe8c27f4163893e 0x58a0b5c1df035a) (w 0x5ac27d4163827a 0x7240e781e102b6 0x38c243849f0272 0x63c2674125824a))) (q (q (w 0x127c09c81c909b2 0xa24117415b89fa 0x3cc0ae814b0052 0x136427e815b01d2) (w 0x7340e4812d09da 0x58c0e2849f0272 0x13f2079c12507d6 0x3cc17e84d90c6e)) (q (w 0x496042855881e7 0x127a096c1ad0865 0x100a071c0e302ee 0x17fa09cc2f50572) (w 0x16423e415b86b2 0x1640cb415d8806 0x4b6096844c82c7 0xd0a0b5c4f108e9))))))))) (q (q (q (q (q (q (q (q (w 0x81a0c5c2450b86 0x19436e418f8b0a 0x66e16585268323 0xffa0d1c651087d) (w 0x13120dfc479075e 0x105a129c4490046 0x2ac191426d83aa 0x2ee05d84c48627)) (q (w 0xc6e242805f0889 0xf9a191c05d0bb5 0x2f63568421017a 0xe8c18882d706e1) (w 0x16c42ee849d064a 0xd7c109849f0432 0xcdc24a84a30436 0x3141fd42138722))) (q (q (w 0xd7c16485048433 0x128c0fb85110bba 0x71210dc49f092a 0x40e00a86b30206) (w 0x98e24b82630941 0x2ac05b83290869 0xb84250860b092a 0x125c1768263002a)) (q (w 0x86c0f881ef0746 0x160a131c4910426 0x183c1cc836b0112 0x84c1768263042e) (w 0xe8c25181ef03e2 0x17aa044c49f092a 0x18ac0fa812b04fe 0x84e115823f060e)))) (q (q (q (w 0x8ec23682830b2d 0x8ac11f82fb0426 0x23c05782f08427 0x14241e582cd0b26) (w 0xbec31582130562 0x128c115823f060e 0x127c24a83a305c2 0x1282057c4970112)) (q (w 0x30424884970c16 0x2bc24d862b082e 0x12541d182e1092e 0x1dc09240898112) (w 0x1774282835e80ef 0x184a057c49503ee 0x1242092c4950512 0x23c09242138c16))) (q (q (w 0x128424a84a30426 0x49624b83a305c2 0xf7c00280770bed 0x18ac10c80c705a2) (w 0x49405580c1082e 0x22424b849b092a 0x124412a807e800b 0xf7a03bc60b05e6)) (q (w 0x1dc0e284910052 0xb8428e860b071e 0xe8c250849f092a 0x1421a80b7034a) (w 0x19e2002c4970112 0x1de07380e101ca 0xb3c11480050b19 0x22624f849500ee))))) (q (q (q (q (w 0x128415886270921 0x22424b82190746 0x85c1ed82d2818f 0x22424f8495018e) (w 0x8a416240898532 0x128c044835f0d9e 0x1dc24f8495000a 0x128428384968113)) (q (w 0x8ac24882210746 0x86a063c495093e 0x88c1af85dd066e 0x128c00284950112) (w 0xfec2e4849681c3 0x23c21a822306be 0xb6c0a482fb015e 0x125424f822b000a))) (q (q (w 0x128c2ea84a30112 0x12842e184968113 0x124411083a30206 0x22424a849f0456) (w 0x23c0a482fb068a 0x127c251800505b6 0x3840634089892a 0x128c044827f03ea)) (q (w 0x127c11580770452 0x79c0074077892a 0x1252007c2430462 0x1600280770b1a) (w 0xa7433186830635 0x1de14e8473053e 0x462044c0c90651 0x2be17882f504b6)))) (q (q (q (w 0x31e1fa81b30899 0x6940cf835700e6 0x14942ec844a81c3 0x10d409e843d088e) (w 0x39e02786f481cb 0x5e4143828f0245 0xfa433683e28207 0x169c0b280f28233)) (q (w 0x4dc09783ce8247 0x4be0d983f2824b 0x52209bc17907b1 0x9ec145421385f6) (w 0xfcc06084048433 0x2e605c84208437 0x85e1ed821703e9 0xb2c16382270499))) (q (q (w 0x172a101c2ad0406 0x5ec2e0422780c2 0x8ee2d781868463 0x7d210fc113043d) (w 0x1aa11fc62108b6 0xadc14e424d8482 0x38e07184dc84c7 0x78c0ef814f0d51)) (q (w 0x10c40e186d284f7 0x93427e84dd0456 0x24c37041c388f6 0xa2e37282fe84ff) (w 0x140c2eb809709cd 0x1b9c145839f0bbe 0x110c025818501d2 0x9fc08f830b05be)))))) (q (q (q (q (q (w 0x13f426e822b0386 0x93426e8093049a 0x67a0e1c4a3030b 0x14144837508c2) (w 0x70c0bc80f3030a 0x12520e1c185092a 0x61424f424d830a 0x1140208582830b)) (q (w 0x6140e1824d04ff 0x9b41d981c4830b 0x70e0ef86a3039e 0x4c428d86c505e1) (w 0x1b42a8854f0082 0x10840ba819f008a 0xeec10d4175882e 0x16e2126c0ab018a))) (q (q (w 0x1084126808d0ac6 0x70430480748517 0x93404683a30852 0x10541f981ab0842) (w 0x73c05f407582ea 0x5ec21541758392 0x1d436c83d702ea 0x10a4210808d049a)) (q (w 0x10aa03ac4170746 0x1084170867f057e 0x1d428d842105e6 0x14cc2fc4075882e) (w 0x1d412e842b083e 0x105c1d184290842 0x6941d181c280eb 0x1084126817580ea)))) (q (q (q (w 0x94068828a8383 0x1b0c0de8105029a 0x1bac03a81a50846 0x3ca068c0750382) (w 0x1d433881830242 0x34428d8174829b 0x8b434584dc81a3 0xe540a680d103b6)) (q (w 0x168c03a40d180ea 0xe8c21480d1038a 0x536126851a81a3 0x1d2068c42101a2) (w 0x3440bac26d0c52 0x7140ab81dc8307 0x146c05e851f004a 0x34413681830156))) (q (q (w 0x1d40d283a30852 0x5360a6842081a3 0x7140e78397084d 0xe8c0a686a303be) (w 0x106a03ac075034a 0x53600a80270b86 0x147a03ac07502e9 0x2ac28d80bd029a)) (q (w 0xe8c214842100ea 0x8ea03ac0d10442 0x146a068c1490512 0x107a0a6c0ab0146) (w 0x1af20bac07501a2 0xabc03286490526 0xe920c1c287054e 0x19400541bd80ea))))) (q (q (q (q (w 0x3f2005c617055e 0xda207ec107012e 0x7d41a9826b006a 0x81c00485f304de) (w 0x2c10a85c50676 0x9b42f884108017 0xd0412783b1004e 0x5d4137861f067e)) (q (w 0x7d41a98368806b 0xd400385f308be 0x76c0c18215031e 0x374087810d0226) (w 0xa1c1e0800b01be 0xbf40de8423012e 0x1d421680fd02ea 0x2e17d8426800f))) (q (q (w 0x1084003803582ea 0x10a4125866c800f 0x51c20d834104c2 0x10742bd84130056) (w 0xd417e8425000e 0x5419e841502ea 0x24086821f07ae 0x106c34d84128057)) (q (w 0xbdc0158027004a 0x1094003841d02ea 0x9619e8415006a 0xfcc36683230835) (w 0x1d401b80cd04a2 0x4340a584128057 0xac1eb80090a16 0x1074012851f0156)))) (q (q (q (w 0x1c01a8209084a 0x1082004c33d082a 0x10b41c68025856e 0xdec015c075083a) (w 0x198a01ac0070c92 0x10b41ba8275004a 0xdec20e841100ea 0x105434e80070056)) (q (w 0x2420880350666 0x107a003c007083a 0x7c40f782ed057e 0x3f2003c417000e) (w 0x10b400384210016 0xf02003c17500ea 0x1c0d2812f0a2a 0xd7a003c075085a))) (q (q (w 0xac415b867b06fe 0xaba004c075085a 0x25a012c2870a2e 0x5d403a842d0016) (w 0x183403e400b8842 0x11c01d804900f6 0x2ac062814d07e6 0x1e210800700ea)) (q (w 0x10b400480490b01 0x1d400583c10842 0xf041c6842c8057 0xdd41bd80750016) (w 0x1044331841c806b 0x105420f80910506 0x159201bc2750016 0x105c03a800b0782))))))) (q (q (q (q (q (q (w 0x4c2015c02b000e 0x5d4015836f008e 0xac1b786df05e2 0x10840ba842d000e) (w 0x158420a400780ea 0x15c03a800b0782 0xdc01a402b800e 0xac0e7826d0392)) (q (w 0x1d400583c103be 0x31403083f28017 0x1e00384210a36 0x108400380090015) (w 0x7dc12440078856 0x2e1c985668013 0x1372015c27f05f9 0x12c01ac4fd0b06))) (q (q (w 0x134403282ac806f 0xee28182b1056e 0x1d61c6839d0479 0x1ee20681b30586) (w 0x131c23382ff08d5 0x13441d185010c16 0x13f42f782b10222 0x1ec281840d018a)) (q (w 0x41e1d081e081fb 0x19ac2388157018a 0x103403d850301fa 0x139a03dc4e709ba) (w 0x3f62388157043a 0x13f4086c58b09b9 0xcd42f484e6821f 0x1bcc268411185c2)))) (q (q (q (w 0x7dc01a828504ea 0x43c08885b10126 0x61424584dd09fa 0xd7201ac0fd098e) (w 0x140c17f81ad0076 0x139c03d80050d72 0x122c26e84fd066a 0xd407e84c7030a)) (q (w 0xcc315809a806b 0x33c027807d0d1e 0xee03282028067 0xcd436a82e10219) (w 0x1ec01d84d109ce 0x13f401a850109e6 0x85c019812a8077 0xbfc18e85530126))) (q (q (w 0x1fc115827f0076 0x13f426e807b09e6 0x512019c0350a02 0x11c404b848b01de) (w 0xd3408b84f709ce 0x131c01184fd05fe 0xaa201dc4710066 0x134416582850012)) (q (w 0x13cc01d82210af2 0xcc263802300f6 0xbfc1c484f708e2 0xd428084dd09fa) (w 0x1ac403284d08013 0x1ec27b800900ae 0x2601984c709ce 0x5f40a880db0715))))) (q (q (q (q (w 0x6540ef81e3073a 0xc3c01a8457035a 0x139c238813f0012 0xce19a8033098e) (w 0x15c01980630915 0x6842ab403b80f6 0x4d41b4842b0632 0x1a841aa81610276)) (q (w 0x122c08a84a302d2 0x13f403d83350066 0xec00480350a02 0xda418c86348067) (w 0x1a841aa8161026a 0x1ec08a84a302d2 0x1a9c178407d89fa 0x14fa07ec1ad019f))) (q (q (w 0xcd427380fd0562 0x122c02f84d109ba 0xd4280803b00fa 0x1342004c0090066) (w 0xcd427382790a5a 0x13cc138825509ba 0xce01a85010012 0x188a01dc63f05bd)) (q (w 0x128c019803b0116 0x95413784c70046 0xcd427384710012 0x2626e80350a02) (w 0x914110868105b1 0x140400482c08067 0x41c1794009806a 0xcd4273847102aa)))) (q (q (q (w 0x95401ac00907de 0x1afc016807e80fb 0x2404e84e7006a 0x2626e807d09fa) (w 0x112c03d80cd076d 0x324339402d8012 0x73c0ea84a30856 0x26004844b00f6)) (q (w 0x11c4016865f07dd 0x2626e8009066a 0x40410683870661 0xd60498534805b) (w 0x91a03dc1bb033d 0x415e407d8536 0x3f607b809680ff 0x131c12e804b0075))) (q (q (w 0x24c00a8599006e 0x13f426e84a30ae6 0x3f434b40378012 0x24c0a3859901d6) (w 0x2427e84dd0242 0x14041d185030946 0xcd40f04037806e 0xd40e78037029e)) (q (w 0x128c26e84fd0012 0x4cc269400989ce 0x3dc0a3819d038e 0x100c0428264806b) (w 0x30c20286b50436 0x2411883fa806f 0x21405180450402 0x1ad410d80ab0806)))))) (q (q (q (q (q (w 0x2201bc037080a 0x8fc111403b8c8e 0xf9c36484ba808b 0x12e1f6846509c2) (w 0x3f6205805d0911 0xbdc080c3790011 0x24c26f410784ea 0x43e2e98008821b)) (q (w 0x174c2814111821a 0x13f2086c10d0242 0x22089c0f302f6 0x174430041158b1e) (w 0x5ec0a4837307a6 0x43608681128257 0x35e06b80d30331 0x22097c1d70701))) (q (q (w 0xa0c00441318a8a 0x4d60b680088267 0x2209dc3730011 0xddc004414786ea) (w 0x53617d80088297 0x220a7c17b0011 0xa2400441618502 0x5b6143800882d3)) (q (w 0x220bac1770011 0x61c004417782f2 0x5ee30e800882f3 0x220bec6190011) (w 0x1414004418387a6 0x61e12c8008830b 0x2207dc0fb0011 0x190c004418f8bf2)))) (q (q (q (w 0x6863208008833b 0x220ddc6010011 0xaec00441bd86da 0x70e1de80088383) (w 0x220e3c3cf0011 0xa9400441c98cd2 0x776184800883ab 0x22100c20f0011)) (q (w 0x17f400442038802 0x8262878008840f 0x22106c6490011 0xafc00440a18142) (w 0x8562fa8008841f 0x220a4c1490011 0x1b3c00442178c0a 0x5c60b880088437))) (q (q (w 0x2210ec5a10011 0x1524004421f8876 0x8c63378008845b 0x22035c06b0011) (w 0x3d400440f181e2 0x3fe07f800881eb 0x2211dc5ed0011 0x88c00440a7814e)) (q (w 0x40e08180088447 0x22092c1250011 0x9400442138426 0x8fe3188008804b) (w 0x2210cc2190011 0x14640044137826e 0x3460688008848b 0x22005c00b0011))))) (q (q (q (q (w 0x4ac0044045808a 0x2540c680548013 0xaac0268079052a 0x150c0a781bb02da) (w 0x8fc089404d80de 0x82c1b14055811a 0x256178847e80f3 0x2b620a80ad0c59)) (q (w 0x2b405586250bf5 0xc40588432815b 0x8e2056c0ad07f2 0x31405c40b1829a) (w 0x10c10140b9806e 0x120c01dc03b0292 0x5cc09384588257 0x11e407f8249002a))) (q (q (w 0xa4c0fa82250452 0x14fc0a381f70422 0x23c0208047055e 0x86c16d8221041e) (w 0x252023c1330906 0x11c17082b1015a 0x4cc2b4802a811f 0xae047853f0256)) (q (w 0x25604780410a7d 0x95c00f801b00fd 0x1204121824905e2 0xb840568477089e) (w 0x61423c81f7008e 0x1941fc82210056 0x2542ba806f0866 0x6e23f808f0a7e)))) (q (q (q (w 0x1a200fc3cd0659 0xc1c0c3402b8102 0x1a60fa8047861a 0x5ea03fc0470595) (w 0x11c074408f808e 0x3a6023862a812b 0x5c207fc0470405 0x11c3194127808e)) (q (w 0xe602380388257 0x66a022c0470089 0x11c01d4149808e 0x12a402f86ca8077) (w 0x12d413184ac808f 0x11e023843682e3 0x70c03482970089 0x1160a6817d0712))) (q (q (w 0x7a40f283a302e1 0x5ee032853e82e3 0xac416183fd0956 0x5f625683a3096a) (w 0xbbc095825f07c1 0xcfc25383dd06d2 0x160c1008179068a 0x3a417481dd0aea)) (q (w 0x4cc348808b05c2 0x7cc20c84ab091e 0x3a625683a302fa 0x98c254412b8962) (w 0xe8c25a84ad0256 0x1622095c1e903ca 0x143422e4179864a 0x12d20bec1eb03ca)))))))) (q (q (q (q (q (q (q (w 0x68425541858bc6 0x12c40be84af029a 0x79c0f2850682fb 0x5f60be848e830f) (w 0x16720c6c14d07ed 0x5f4247823f0082 0x171c327419b8962 0x8fc0a78049028e)) (q (w 0x12c4247817d0242 0x15c34c419b8336 0x5f40cd84a90a82 0x79400281848377) (w 0x24409584b303d6 0x11c25784ab0376 0x141c25640478336 0x11c25381e703ca))) (q (q (w 0x123a023c12b0966 0x12c40be812b0162 0x53401d4047808e 0x11dc0c3806a8257) (w 0x12cc24784ad008e 0xa32074c0e902fb 0x3a40818071004a 0x5f2012c04708ee)) (q (w 0x9601284a902e2 0xe02023c3550239 0x11e023834d02be 0x49a012c0250955) (w 0x5b41554071825e 0x14613e805081d3 0x40e155829105a9 0x127a08ec6890c15)))) (q (q (q (w 0x5e409d41138226 0x3ac079814d0462 0x4be0ca819702ca 0x5340b68219011d) (w 0x3a40b6800a811f 0x534068400b811e 0x34604b84a4811f 0x36a074c1b90695)) (q (w 0x128206dc1510302 0x2dc272413b8126 0x16fc080415f8892 0x5a416f84a1029e) (w 0x46c07841718276 0x7541dc810f0642 0x51c14b806903fe 0xbf4117823705b6))) (q (q (w 0x53c0b4810102e2 0x85a078c13b0942 0x51c16d80f10602 0x5a4250814f0276) (w 0x51c14b823705da 0x4ec16d84a1029e 0x1bc00540f182d2 0x3c607884da8277)) (q (w 0xe9a000c0250001 0x940f64147804a 0x5e601282bc82e3 0x2ba0bec025077d) (w 0x9401640af804a 0xb604386e0804b 0x1ba2012c3030049 0x9040c54181811a))))) (q (q (q (q (w 0x61e09982da830b 0x7120bac1750c75 0x192c0e2418b844e 0x6e605585468337) (w 0x125a0ddc0ef032d 0xa40e241c3876a 0x7562e8820c8053 0x12520eec0650229)) (q (w 0x2620dcc1c30372 0x39a029c05303ae 0x6e4055801103b2 0x4605a851b05ba) (w 0xc0c8810b0071 0x13c029809b012a 0x6e4055808700ca 0x4405a851b05ba))) (q (q (w 0x2540b780508073 0x13c347800300d2 0x1fc0a4808700ca 0x2d400880390026) (w 0x6e405582dd0a36 0xe05581b90a86 0x3ca008c1ab032d 0x712009c1af0ac2)) (q (w 0x59408340398236 0x13e077869b0332 0x6cc11e839d0a41 0x14e28e848880a3) (w 0x49a032c57f0389 0x712038c07103b2 0xf0c0a340998162 0x8cc171825b04ee)))) (q (q (q (w 0x51204dc2f105ea 0xf22058c0d501a6 0x70a000c2f90002 0xb9417940b5813a) (w 0x5e405740e784ae 0x39c0d883ab015f 0xe6c0b8801e820f 0x1264187813f0daa)) (q (w 0xd7c368835b094a 0x7e24b8495008a 0x97409586d105e9 0x125424b801f0942) (w 0x84c2c1401f8922 0x2d424a801f02d2 0xc0c18285ce803f 0x7e00f849e808b))) (q (q (w 0x42e069853108a9 0x46e02f84630991 0x88a093c1350c35 0x189c30582b105c2) (w 0x7c06884968257 0xe341ce868c81a3 0x4fe25286d1026b 0x7440e980ed02cd)) (q (w 0x12640ef8197032a 0x5ac23a849d08a2 0x105a076c01f01a2 0x8a40f9821b05d6) (w 0xfec158807f092e 0x3b402b80590a7e 0x125400f803b05fa 0x5ac09f80d108ea)))))) (q (q (q (q (q (w 0x1a200fc0d108ea 0x7a068c07f0b22 0x5640f1401f816a 0x5b408040b58352) (w 0x2e0a6800b0086 0x342000c0d90001 0x1a40fe807f0c2a 0x7ec022800e80ff)) (q (w 0xad4159825d0c16 0x4e02e8012801f 0x712022c0bb0a19 0x4f401740bb8242) (w 0x34607b81c4805f 0x87206cc13d01f5 0x2cc0e240ed827a 0x3de11f81c48167))) (q (q (w 0x12a07dc1370389 0xd40e2404b827a 0x43608681c4806b 0x71202ac0550389) (w 0x4f40c640e581ca 0x11e02381c48243 0x712038c0710389 0x3a40e241378dae)) (q (w 0x4f6001835e81d3 0x1ab200fc01f0869 0x31401b818b0c4a 0x153403f413f8156) (w 0x51e249813480ff 0x105a0a4c06f01fd 0x27c04286df03e6 0x12542a381330292)))) (q (q (q (w 0x27c0d68146813f 0x11a204fc497003e 0x65c0b2805702d2 0x3bc04281ad0326) (w 0x4fc24e8495082e 0x7c06080c5006e 0x189405e4085813e 0x12940428496813f)) (q (w 0x11427a4085800a 0x961598024808b 0x30615081f701f1 0x1252050c63d0141) (w 0x252042c085011e 0xb340bd408f820a 0x1e61a78078820b 0x4fe03481610475))) (q (q (w 0x30a042c0050109 0x127a04fc0ab013e 0x7fc0344085810a 0x26e0fd809a80d3) (w 0xe92042c0850061 0x85410f4005800a 0x2e2042c08502d2 0xe8c00f40818102)) (q (w 0x39c057401f800a 0x1254042801e815f 0x63a002c0050746 0x1200fc0050456) (w 0x14049808581ee 0x39e08f80048187 0x1205dc0bb0009 0x24c00240f7829e))))) (q (q (q (q (w 0x22e04580048127 0x12048c0910009 0x23400240838106 0x21e0438004811b) (w 0x1208fc1cd0009 0xeec00240398072 0x53e31a8004828f 0x1206cc0d90009)) (q (w 0xec4002410f821e 0x5860ce800482b3 0x120b3c1a10009 0x6f4002416b8abe) (w 0x5be0e3800482db 0x120b8c1c90009 0x8240024179840e 0x62e36c800482f7))) (q (q (w 0x120c6c6730009 0xf1c00240ed81da 0x6463708004831f 0x120ccc6530009) (w 0x110c00240b38166 0x68623d8004833b 0x12032c0650009 0x3d4002406b80d6)) (q (w 0x6be2de800481eb 0x120d8c6950009 0x49400240a7814e 0x6ce1228004824b) (w 0x12004c0090009 0x4340024035806a 0x4460888004821b 0x120dcc6670009)))) (q (q (q (w 0x13400241818302 0x15602a8004809b 0x1204cc0990009 0xb4002407180e2) (w 0x6f62bb8004805b 0x1209bc1370009 0x5a4080400582ea 0x30e06181128203)) (q (w 0x47a0b4c17701e5 0x46c27c41758126 0x1dc29c82b7089a 0xbf4080411b86be) (w 0x5d2080c0f70176 0x192080c10101ee 0x19fc1c74065835a 0x21c0e1c3e502eb))) (q (q (w 0x43c26d81370052 0x30c26c80c30176 0x21402081148053 0x3c31341378052) (w 0xd7c26d84d70972 0x136401480c3026e 0x135407280b70186 0x19423e400f8186)) (q (w 0xe8c05d81110186 0x21c042400f801e 0x1362007c00f0a36 0x3e00780298186) (w 0x624297803f008d 0x104024819f02e2 0x6440b78241074a 0x30c05d806b02ee))))))) (q (q (q (q (q (q (w 0x3c06180e3001e 0x2ec016811c807f 0x1061d180b300d6 0x30c02082fd0365) (w 0x30c26a800f007e 0x6cc04380708083 0xfc07480410a36 0x60433b400f801e)) (q (w 0x40404284d8807f 0x146a007c00f011a 0x2ec0894041810e 0x1b52024c10f008f) (w 0x26401440658d12 0x1a3423e4029801e 0x24c0ac810d039e 0x1240208049008e))) (q (q (w 0x8140f881d48083 0x6740b58095014e 0x1ac1208659029e 0x3440bb81cb0072) (w 0x66c0b6803501f6 0x3e007804102ee 0x15400783a30051 0x4a41d4800c801f)) (q (w 0xa602782a2801b 0x2d4298800d0195 0xd60d3800d82ae 0x105201cc0d50215) (w 0xb9c11082e1031e 0x10623c85c30c16 0x54c08385ad03bd 0x13ba023c0af02a2)))) (q (q (q (w 0x126181830507aa 0xa2017c02f0149 0x9c04f402983f6 0xfc013c0ab014a) (w 0x13e11581bc807f 0x30202ac1a50d45 0x1c61af800f029a 0x78a042c51d001d)) (q (w 0x102c2778455008e 0x21e28e84e5098a 0x4a40bf80790261 0x5040f080d3022e) (w 0x55c18780230cba 0x6ac23c4079801e 0x1e4295409387fe 0xf400780870126))) (q (q (w 0x1e61c283a305ba 0x16c03c810900e1 0xb7404240798016 0x4ac32d408781e2) (w 0x55c007865d0ab6 0x26604980f1001e 0x27e1fa81ab0865 0xb7403c80870132)) (q (w 0x101c2758046810f 0x78c0cb865b01de 0x11fc02383f88133 0x78c05880990902) (w 0x7cc1f940998046 0x14fc07f82b10116 0x15c02c84050806 0x16400d815c80b3))))) (q (q (q (q (w 0x58a00dc00f0132 0x6c1ff84790ad6 0x10bc023401b801e 0x10fc0f1800f0882) (w 0x6e00d83f50872 0x21c00d83a307e1 0x16ca00dc07905ba 0x12ec1ff81df0742)) (q (w 0x1112023c00f0132 0x3c02384330376 0x6ac0148406808f 0x15b42424029801e) (w 0x27c014847f07f2 0xd7c02d80470126 0x6e03c82dd0036 0x53411681790c05))) (q (q (w 0x45c016404782ee 0x37407581db028a 0x36432c800501be 0x6840a74059801e) (w 0x5bc08b814501d6 0x1640d281df039e 0x11c007806b0046 0xe8c04b844c80f3)) (q (w 0x10fc02380850892 0x73c0658448810b 0x69406380050746 0x3c16e8079010a) (w 0x5942be40058036 0x1424380f30812 0x140b48005088e 0x6e0488148800b)))) (q (q (q (w 0x1e60488273030d 0x3c05c808301d9 0x24403680f4810b 0x22e1708198810f) (w 0x2a408f80150c5d 0x4ec08a4093801e 0x1be002806f000a 0x3a04bc14d02cd)) (q (w 0x31401b40998196 0x6bc0e78099006f 0x196c2984099800a 0x3c0dc81170132) (w 0xebc3424099800a 0xa428e409f8572 0xd7c007809f07f2 0x10141d7847e8053))) (q (q (w 0x10e0218098813f 0x102c008c5b70021 0x3c02b80430912 0xa403e86268087) (w 0x27c055835f04ba 0x2ac2cd8015001e 0x42014c0910146 0xa4244840b01fa)) (q (w 0x141af800f0086 0x1bc00780970b4a 0x7bc19c81c08023 0x584073815b012a) (w 0xa60a680a1029a 0x135401b825d0271 0xd7c00885a509b6 0x1e2008c00f00de)))))) (q (q (q (q (q (w 0xc28e40438006 0x10240d5847c80df 0x3c4007804300de 0x3c4001800f013e) (w 0xc0df80050022 0x1022001c00f01e2 0x13ec27184c30db6 0xd7c0088005010a)) (q (w 0x1d2001c3a30006 0x6c20184df0cfa 0xfc4002801b09aa 0x53400440118006) (w 0x73c2b081ae8013 0x103a021c05d0bce 0x1382021c043026a 0x3c20284e9099a))) (q (q (w 0x17401b804280bb 0x24084835f07e2 0xde00280030022 0xfe423f80510919) (w 0xc008835f006e 0x156c2aa8402806f 0x241af83f1001e 0xc401b80030022)) (q (w 0x4c2044037800a 0xdc001835f09fe 0xe00280310022 0x3d40cf808300a9) (w 0x140018177001e 0x46001800500da 0x44009c3130171 0x1a008c003000a)))) (q (q (q (w 0x38407a80830aae 0xde0bb809d00e6 0x20c00381f309a9 0xdc084806d01ea) (w 0x4400283a3010e 0xc00280130006 0x16029800e8007 0x13ea003c14d08d5)) (q (w 0x102400781ab0a3a 0x1ac24380070023 0x1e00180070482 0x100c00783af09b5) (w 0x1ac003847d0027 0x1e1d180030482 0x121a01bc01f0005 0x90403580370022))) (q (q (w 0x100a008c3a30006 0x10e23e800f0dda 0x10c1fa85b50865 0x1ac00784db02ae) (w 0xe8c00880030482 0x3c09081128087 0x146001824100d6 0x7c243812f09fd)) (q (w 0x10c1f8805100b6 0x146001824100d6 0x1ac1f880130009 0x1a2002c0030482) (w 0x3c07b80f90306 0x142a9824100d6 0x14426c8003029a 0x13c00140058086))))) (q (q (q (q (w 0x3c2ad819680a3 0x11f4029c24100d6 0x141f8805100ab 0xc120806b0086) (w 0x4cc081851280a3 0x10c028815d00ae 0x146001824100d6 0x14417e803b09b1)) (q (w 0xdc02a403b800a 0xfc401d805b000a 0xc120806b0086 0xdc0918486806f) (w 0x10c1f8803b06be 0xde001824100d6 0x16c223804f0879 0x10cc22280ef032e))) (q (q (w 0x10c1f88005006e 0xc120806b001e 0x24089400585ba 0x4c0184007800e) (w 0x1400f824100d6 0x3b2009c3a30006 0x136201bc00f0122 0x132008c0130022)) (q (w 0xee0028013811a 0x135c20184cd09bd 0x3c01d835f003e 0xc400180070022) (w 0xc120806b000a 0x20401340078226 0xe0018005000e 0x196c0d1866109c9)))) (q (q (q (w 0xbe40d383ac800b 0x13bc022859f0286 0x112412984550b6e 0x5cc0204007801e) (w 0xa008c47f0912 0x14ec2cf4027820a 0x1a9406d838c8077 0x6b415b868d0d5e)) (q (w 0x17c06b81f909f2 0x65c01282a08083 0x10407781fb062a 0x46c13a803304ae) (w 0xd7c02f800f0046 0x19b4094832e804b 0xd9406b81e10282 0x17c011825d03f2))) (q (q (w 0xbc2019c1a702ae 0x32c1d085ad02fa 0xcc25e8453046a 0x140ab86a50352) (w 0xd7c1c2800f000e 0x25c013800f0022 0xf242d681e0800b 0x55c18a82f90656)) (q (w 0x111422484390d36 0x1421784410866 0x3c013835f012e 0x1c2002c01f074a) (w 0xadc0674007856e 0x9e0ee80028023 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6643859462),(1,152),(2,8855495621701755191328),(3,581901641826237659244260941846),(4,16644923623),(5,15772475607),(6,279804674053362368986317340704),(7,46),(8,544988887064707104),(9,1761439),(13,14698602655),(15,15772377295),(18,22655840262449740704074768291466442411490236694559),(19,15436800206),(20,75264487766638967366795470),(21,118208171581593),(22,12282314909),(23,7600779221730224898095),(24,12215115830),(26,279804674127162856080037658656),(27,15705268383),(28,16106512419),(29,74960115863343235783245855),(30,129208119705630),(31,13892837409),(35,15772475575),(36,16106954799),(37,72544035606972351394799663),(41,8486484172428372533270),(44,126456186724366),(50,8043483044206198054944),(53,1499214),(59,69520835506141545387188306),(61,1121496924475826326),(63,968387733029593238),(65,10671595675),(68,986375740105891982),(69,120410080534621),(70,1302683),(71,101716906573991),(72,14698143899),(73,801728155182350384),(75,15772475611),(77,31133529640788991364685856),(86,12214255649),(94,10470162465),(95,62126433763345),(115,15772000427),(120,1966192),(121,1917106),(122,12282183830),(123,179),(137,234),(140,69520835334965726346870798),(146,12282339469),(147,100617461899414),(150,1116992773749678110),(158,704545),(159,136904365932744),(163,10738720921),(165,134155586912434),(166,15772475619),(167,12282282134),(175,131951999451169),(186,8043483039808151093265),(187,1499315),(188,15168118967),(189,15772377271),(194,648580474050527246),(197,10671562897),(198,103364831731869),(201,66524144877606),(209,927828391099752463),(216,801702859233296398),(225,8043483056851655598112),(238,126458267287705),(308,1085496716705767622),(309,1058459725644046478),(317,8707642418994327519264),(395,124801482539046),(399,74961001577306090384318496),(419,113260301500449),(431,1753174),(448,124806650757288),(502,131955220938833),(653,10604478497),(654,62126165450784),(660,8855364983771751915550),(668,1117010367546597430),(681,1085496717980852429),(685,1035947773276839975),(686,62125561348125),(695,1121523315976560841),(696,544965794635972625),(707,131951059410991),(754,136350046027809),(776,96),(813,1035927976296177703),(822,463918595744325646),(826,544997681010171936),(836,14631010397),(841,1117005969499996217),(845,3800470679781707800623),(850,53330072436767),(856,4464575989931483717654),(859,981897978128490511),(887,544983387358937119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x9434980110991 0x26a012c35f0c22 0x11fc23c84850a72 0x9c1af80250902) (w 0x141d1809706b6 0x440ee835e804b 0x94096843f089a 0x141d18003012e)) (q (w 0xd2002c17b003e 0x1114224851d01de 0x4621784410866 0x9600780f70361) (w 0x5c1f2826b027d 0x3c26d8025002a 0x53400580290ade 0x3200bc005007a))) (q (q (w 0x1a9402481a70072 0x13542ad84db02ae 0x5c002847d001e 0x3600780170022) (w 0x34007867509bd 0x136c002847d000a 0x18c03d400d800a 0x341d281770006)) (q (w 0x137a008c3a3001b 0x4400284d5000e 0x2c1af805f06be 0x12e2003c00508fa) (w 0x135426f84d70d62 0x11f4013835f00be 0x2e0088007000a 0x154c13481f7062d)))) (q (q (q (w 0x6b4029805700fe 0x11f426b84df0006 0x34002800f0ab6 0x2e0058011000e) (w 0x156c26f86ef08f9 0x1c005835f001e 0x1421e8011000a 0x39c1aa827a800f)) (q (w 0x6d40bc8381024a 0x8c02c81a5036e 0x11c0358003001e 0x1421e8007001a) (w 0x1e1d1815e800b 0x1405b809709a9 0x3c0d181428017 0x3400f84d4801b))) (q (q (w 0x2c05b865b02ae 0x14003800f000a 0x2dc005865b0076 0x1409e80ad001e) (w 0x84000869a800f 0x4f4294866d003a 0x3c056803d088a 0x7c1a383a3000a)) (q (w 0x10f4003843f000a 0xbdc0a54001800e 0x1dc34d837b04ea 0x64c0b2800f071a) (w 0x1114077801f068e 0x4b400780ad007a 0x4f400085e5056e 0x10f4003843f000a))))) (q (q (q (q (w 0x18c0014001800e 0x67c093808e800f 0xb40738007029e 0x146c000800302ee) (w 0x13fa000c113000a 0x51c0014005835a 0xf940648174800f 0x135426d8007019a)) (q (w 0x400183a3012e 0xbcc110808a8017 0x361338019030a 0xfaa005c00b0225) (w 0x15c05180cd0ae2 0x13fc0028091032a 0x3cc0b2848709b2 0xc007800b0012))) (q (q (w 0x2ac0a340058002 0x1405580068013 0x18404940058002 0xa003c0f70006) (w 0x1352005c0010316 0xac00d868905e6 0xf5a008c0010006 0x462006c41b001a)) (q (w 0x2240e78015017e 0xc00680c9031a 0x12e2006c00f0aba 0x3426b86b70cda) (w 0x4008835f0096 0x1400583ed001e 0x20c003400581e2 0x1c0e184d4800f)))) (q (q (q (w 0x7c007800b0b0e 0x7c26d8001000a 0xdc26c8005800a 0xc0048001000a) (w 0x15c426f40058002 0x6c004c03107ca 0x2c00083a3001e 0xc7c308400d800a)) (q (w 0x2c006835f0746 0x24401780c9000a 0x2c0008003001e 0x1400083a30012) (w 0x192004c00f0016 0x137c26a8155000e 0xe8c005800f07ca 0x14009801f06be))) (q (w 0x1362002c0010012 0x160008005006e 0x2ac01f8083005d 0x3c0058005017a) (w 0x23407a40058002 0xc000800500ce 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h59 h61 h62 h67 h69 h73 h95 h96 h112 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1780,Z3929,(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u73 Z645 73),(R u73 Z2100 73),Z4042,(R u73 Z645 73)⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2551 18) 34),(R Z4162 u57 57),(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),Z3001,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z319,Z1852,(R Z3952 u112 112),Z319⟩,⟨Z761,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z4061 u29 29),Z761⟩,⟨Z1064,(R (R Z2645 u119 119) u123 123),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u62 (R u61 Z3187 61) 62),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1958,Z3973,(R u73 (R u65 Z443 65) 73)⟩,⟨(R u32 Z793 32),Z2241,Z4108,(R u32 Z793 32)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2733,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1479,Z3661,Z1479,Z1479⟩⟩,⟨⟨(R u73 Z539 73),Z2021,Z4023,(R u73 Z539 73)⟩,⟨(R u82 Z909 82),Z2329,(R Z4135 u112 112),(R u82 Z909 82)⟩,⟨Z1224,(R (R (R Z2881 u55 55) u64 64) u184 184),Z1224,Z1224⟩,⟨(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z3904,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1796 u67 67) u97 97),(R Z3935 u53 53),(R (R Z190 u66 66) u67 67)⟩,⟨(R u73 Z651 73),(R u73 Z2109 73),Z4046,(R u73 Z651 73)⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z336,Z1886,Z3957,Z336⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2218 u111 111),Z4081,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2653,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 Z1399 32),Z3327,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3977,(R u73 (R u65 Z450 65) 73)⟩,⟨Z804,Z2257,Z4112,Z804⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3774,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z545,Z2040,Z4027,Z545⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2362,(R Z4139 u112 112),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1262,(R Z2908 u119 119),Z1262,Z1262⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3912,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1827 98),Z3940,Z287⟩,⟨Z660,(R u98 Z2154 98),(R Z4053 u29 29),Z660⟩,⟨(R u82 Z1011 82),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,(R u128 Z3108 128),Z1341,Z1341⟩⟩,⟨⟨Z353,(R u34 Z1910 34),Z3963,Z353⟩,⟨(R u32 Z783 32),Z2223,(R Z4093 u53 53),(R u32 Z783 32)⟩,⟨(R u82 Z1109 82),Z2673,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1406 32),Z3493,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u73 Z489 73),(R (R Z2009 u111 111) u119 119),(R Z3985 u29 29),(R u73 Z489 73)⟩,⟨(R (R Z829 u96 96) u112 112),Z2269,(R Z4121 u57 57),(R (R Z829 u96 96) u112 112)⟩,⟨(R u32 Z1184 32),(R u62 Z2767 62),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3866,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨(R u73 Z554 73),Z2053,(R Z4031 u57 57),(R u73 Z554 73)⟩,⟨Z948,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4146,Z948⟩,⟨Z1268,(R (R Z2959 u123 123) u125 125),Z1268,Z1268⟩,⟨(R u98 Z1736 98),Z3916,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨Z310,(R u98 Z1837 98),Z3947,Z310⟩,⟨Z718,Z2170,(R Z4057 u29 29),Z718⟩,⟨(R (R Z1048 u29 29) u53 53),Z2624,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z3121 u123 123),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R u98 Z1937 98),Z3969,Z405⟩,⟨(R u32 Z789 32),Z2230,(R Z4104 u45 45),(R u32 Z789 32)⟩,⟨(R u82 Z1120 82),Z2682,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1429,Z3613,Z1429,Z1429⟩⟩,⟨⟨Z518,Z2014,Z4017,Z518⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2323 u111 111) u125 125),(R (R Z4128 u45 45) u53 53),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1200 32),(R Z2805 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1534,Z3897,Z1534,Z1534⟩⟩,⟨⟨Z604,Z2091,Z4038,Z604⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2513 u53 53) u57 57),Z4156,(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1277 73),(R (R Z2964 u123 123) u125 125),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨Z1751,Z3923,Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1789,(R Z3930 u45 45),Z184⟩,⟨Z647,Z2102,Z4043,Z647⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2557 18) 34),(R Z4165 u57 57),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R Z3017 u126 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z320,(R (R Z1877 u45 45) u53 53),Z3954,Z320⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z4062 u29 29) u57 57),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2646 u119 119) u123 123),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u128 (R u127 Z3295 127) 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3974,(R u73 (R u65 Z446 65) 73)⟩,⟨(R u32 Z794 32),Z2242,(R Z4109 u53 53),(R u32 Z794 32)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2736,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1481,Z3697,Z1481,Z1481⟩⟩,⟨⟨(R u73 Z541 73),Z2025,(R Z4024 u45 45),(R u73 Z541 73)⟩,⟨(R u82 Z910 82),(R u62 Z2341 62),(R (R Z4136 u53 53) u112 112),(R u82 Z910 82)⟩,⟨Z1227,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1227,Z1227⟩,⟨(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z3906,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u34 Z1811 34),Z3936,(R (R Z191 u66 66) u67 67)⟩,⟨Z654,(R u98 Z2145 98),(R Z4047 u57 57),Z654⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z346,Z1892,(R Z3958 u57 57),Z346⟩,⟨Z777,(R (R Z2219 u111 111) u123 123),(R Z4083 u45 45),Z777⟩,⟨(R u82 Z1103 82),Z2654,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1400 32),Z3328,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1997,(R Z3978 u57 57),(R u73 (R u65 Z452 65) 73)⟩,⟨Z805,Z2258,(R Z4114 u45 45),Z805⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3794,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z548,Z2041,Z4028,Z548⟩,⟨Z917,Z2364,Z4141,Z917⟩,⟨(R u73 Z1264 73),Z2946,(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3913 u53 53),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨Z288,(R u98 Z1828 98),Z3943,Z288⟩,⟨(R u73 Z663 73),(R u98 Z2157 98),(R Z4054 u29 29),(R u73 Z663 73)⟩,⟨(R u82 Z1012 82),(R (R (R Z2616 u55 55) u59 59) u179 179),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R u128 Z3109 128),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z380,(R u34 Z1916 34),Z3964,Z380⟩,⟨Z784,Z2224,Z4095,Z784⟩,⟨(R u82 Z1113 82),Z2679,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1413 32),Z3496,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z497,(R (R Z2010 u111 111) u119 119),Z3993,Z497⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2271 u112 112),Z4122,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1187 32),Z2782,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3868,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨Z557,Z2056,Z4032,Z557⟩,⟨Z950,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4148 u57 57),Z950⟩,⟨(R u73 Z1271 73),(R (R Z2960 u123 123) u125 125),(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R u98 Z1739 98),Z3918,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z315,(R u98 Z1839 98),Z3949,Z315⟩,⟨Z719,Z2179,(R Z4058 u29 29),Z719⟩,⟨Z1051,Z2636,Z1051,Z1051⟩,⟨Z1375,(R u62 (R u61 Z3183 61) 62),Z1375,Z1375⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u98 Z1942 98),Z3970,(R u73 (R u65 Z437 65) 73)⟩,⟨Z790,Z2233,(R Z4105 u112 112),Z790⟩,⟨Z1126,Z2697,Z1126,Z1126⟩,⟨Z1430,Z3632,Z1430,Z1430⟩⟩,⟨⟨Z519,Z2016,(R Z4018 u29 29),Z519⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2325 u111 111) u125 125),(R Z4129 u45 45),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1202 32),Z2859,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3900,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨Z612,Z2093,Z4039,Z612⟩,⟨(R (R Z966 u67 67) u81 81),Z2525,(R Z4158 u53 53),(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1280 73),Z2965,(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨Z1763,(R Z3924 u29 29),Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z1794 u67 67) u97 97),(R Z3931 u112 112),Z185⟩,⟨Z648,(R u73 Z2103 73),Z4044,Z648⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2560 18) 34),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z3071,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z334,Z1880,Z3955,Z334⟩,⟨(R (R Z774 u95 95) u111 111),Z2198,(R Z4063 u29 29),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2647,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1394,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z1394,Z1394⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3975,(R u73 (R u65 Z447 65) 73)⟩,⟨(R u32 Z796 32),Z2252,Z4110,(R u32 Z796 32)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2745,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1490,Z3756,Z1490,Z1490⟩⟩,⟨⟨(R u73 Z542 73),Z2028,(R Z4025 u112 112),(R u73 Z542 73)⟩,⟨(R u82 Z912 82),(R u62 Z2343 62),(R Z4137 u112 112),(R u82 Z912 82)⟩,⟨Z1235,(R (R (R Z2884 u55 55) u64 64) u184 184),Z1235,Z1235⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3908 u45 45),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1813 34),(R Z3937 u57 57),(R u1 Z206 1)⟩,⟨(R u73 Z656 73),(R u98 Z2148 98),Z4048,(R u73 Z656 73)⟩,⟨(R u82 Z1008 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1900 u69 69) u97 97),Z3959,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z780 32),(R (R Z2221 u111 111) u123 123),(R Z4085 u112 112),(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),Z2670,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1401 32),Z3488,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z2005 u111 111) u119 119),Z3979,(R u73 Z455 73)⟩,⟨Z808,Z2259,(R Z4115 u112 112),Z808⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3799,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z550 73),Z2043,(R Z4029 u53 53),(R u73 Z550 73)⟩,⟨Z926,(R (R Z2381 u112 112) u126 126),(R Z4144 u53 53),Z926⟩,⟨Z1265,Z2948,Z1265,Z1265⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3914,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z1829 98),Z3944,Z300⟩,⟨Z709,(R u98 Z2158 98),(R (R Z4055 u29 29) u45 45),Z709⟩,⟨Z1021,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1021,Z1021⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R u128 Z3110 128),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z385,(R u34 Z1922 34),(R Z3965 u29 29),Z385⟩,⟨(R u32 Z785 32),Z2228,Z4099,(R u32 Z785 32)⟩,⟨(R u82 Z1115 82),Z2680,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1423,Z3517,Z1423,Z1423⟩⟩,⟨⟨(R Z511 u66 66),Z2011,Z4009,(R Z511 u66 66)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2275 u112 112),(R (R Z4124 u45 45) u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1190 32),Z2783,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3895,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨Z565,Z2064,(R Z4034 u29 29),Z565⟩,⟨Z952,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4154,Z952⟩,⟨(R u73 Z1273 73),(R (R Z2961 u123 123) u125 125),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3919,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨Z316,(R u98 Z1840 98),Z3950,Z316⟩,⟨Z724,(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z4059 u29 29),Z724⟩,⟨Z1053,(R (R Z2641 u119 119) u123 123),Z1053,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R u62 (R u61 Z3184 61) 62),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u98 Z1943 98),(R Z3971 u45 45),(R u73 (R u65 Z440 65) 73)⟩,⟨(R u32 Z791 32),Z2236,Z4106,(R u32 Z791 32)⟩,⟨Z1129,Z2699,Z1129,Z1129⟩,⟨Z1440,Z3639,Z1440,Z1440⟩⟩,⟨⟨Z522,Z2019,Z4020,Z522⟩,⟨(R u82 Z906 82),(R (R Z2326 u111 111) u125 125),(R (R Z4130 u45 45) u57 57),(R u82 Z906 82)⟩,⟨Z1214,Z2878,Z1214,Z1214⟩,⟨(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3901,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨Z613,(R u73 Z2094 73),(R Z4040 u45 45),Z613⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2537 u81 81) u97 97),(R (R Z4159 u53 53) u57 57),(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1293 18),Z2994,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1777,Z3926,Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1795 u67 67) u97 97),Z3934,(R (R Z189 u66 66) u67 67)⟩,⟨(R u73 Z650 73),(R u73 Z2106 73),(R Z4045 u53 53),(R u73 Z650 73)⟩,⟨(R u82 Z999 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1323 82),Z3091,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z335,Z1881,(R Z3956 u53 53),Z335⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z4079,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2652,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1395 32),Z3324,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3976 u53 53),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u32 Z797 32),Z2253,(R Z4111 u57 57),(R u32 Z797 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3765,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z544,Z2031,Z4026,Z544⟩,⟨(R u82 Z914 82),(R u62 Z2345 62),(R (R Z4138 u57 57) u112 112),(R u82 Z914 82)⟩,⟨(R (R (R Z1260 u9 9) u29 29) u57 57),(R u128 Z2900 128),(R (R (R Z1260 u9 9) u29 29) u57 57),(R (R (R Z1260 u9 9) u29 29) u57 57)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3909 u112 112),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u98 Z1826 98),Z3938,(R u1 Z207 1)⟩,⟨(R u73 Z657 73),(R u98 Z2151 98),(R Z4051 u29 29),(R u73 Z657 73)⟩,⟨(R u82 Z1010 82),Z2594,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1901 u69 69) u97 97),Z3961,(R (R Z349 u67 67) u69 69)⟩,⟨Z781,(R (R Z2222 u111 111) u123 123),Z4091,Z781⟩,⟨(R u82 Z1108 82),Z2671,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1404,Z3489,Z1404,Z1404⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z2008 u111 111) u119 119),Z3983,(R u73 Z486 73)⟩,⟨Z814,Z2265,(R Z4119 u53 53),Z814⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨Z1500,Z3800,Z1500,Z1500⟩⟩,⟨⟨(R u73 Z551 73),Z2047,Z4030,(R u73 Z551 73)⟩,⟨Z935,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4145,Z935⟩,⟨(R u73 Z1267 73),Z2958,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨(R u98 Z1735 98),(R Z3915 u57 57),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z308,(R u98 Z1836 98),(R Z3945 u29 29),Z308⟩,⟨Z716,(R u98 Z2160 98),(R (R Z4056 u29 29) u112 112),Z716⟩,⟨Z1023,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1023,Z1023⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z3112,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z397,(R u98 Z1936 98),Z3967,Z397⟩,⟨(R u32 Z787 32),Z2229,Z4103,(R u32 Z787 32)⟩,⟨(R u82 Z1119 82),Z2681,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1428,Z3559,Z1428,Z1428⟩⟩,⟨⟨Z512,Z2013,(R Z4011 u57 57),Z512⟩,⟨(R u18 (R u1 Z838 1) 18),Z2307,(R Z4127 u45 45),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1191 32),Z2789,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1532,Z3896,Z1532,Z1532⟩⟩,⟨⟨Z594,(R (R (R Z2089 u9 9) u45 45) u57 57),Z4036,Z594⟩,⟨Z961,Z2488,(R Z4155 u57 57),Z961⟩,⟨Z1274,(R Z2963 u125 125),Z1274,Z1274⟩,⟨Z1746,Z3922,Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z318,(R u98 Z1841 98),(R Z3951 u45 45),Z318⟩,⟨Z751,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z4060 u29 29) u53 53),Z751⟩,⟨Z1058,(R (R Z2642 u119 119) u123 123),Z1058,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R u62 (R u61 Z3185 61) 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1948 98),(R Z3972 u112 112),(R u73 (R u65 Z441 65) 73)⟩,⟨Z792,Z2240,Z4107,Z792⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2732,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R Z1446 u96 96),Z3641,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z531,Z2020,Z4022,Z531⟩,⟨(R u82 Z907 82),(R (R Z2328 u111 111) u125 125),(R Z4131 u45 45),(R u82 Z907 82)⟩,⟨Z1215,(R (R (R Z2880 u55 55) u64 64) u184 184),Z1215,Z1215⟩,⟨(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z3902 u29 29),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨Z615,Z2096,(R Z4041 u112 112),Z615⟩,⟨(R u18 Z983 18),(R (R Z2538 u81 81) u97 97),(R Z4160 u53 53),(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),Z2995,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1778,Z3928,Z1778,Z1778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
