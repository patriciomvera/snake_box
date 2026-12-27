import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659958689846) (lf 90119) (lf 90119)) (lf 15906349229) (lf 53331750412361) (lf 3260675)) (node (node (lf 9731956875) (lf 933984) (lf 9731956875) (lf 9731956875)) (lf 100067571941522) (lf 118211661586583) (lf 3547567)) (node (lf 14429642899) (lf 4094058523) (lf 1876195) (lf 3375473)) (node (lf 56628003282983) (lf 963883583378350214) (lf 13577380161132188794928) (lf 933912))) (node (node (node (lf 4764917767) (lf 15369502784) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 132505178595473) (lf 3293463)) (node (node (lf 10035244958226898321416) (lf 16107044970) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16443154581) (lf 66526963769369) (lf 3490127)) (node (lf 1269787) (lf 12953559197) (lf 1044962122311188646) (lf 3375481)) (node (lf 127005875298439) (lf 15638143177) (lf 13651113095330339110962) (lf 131951865233436))) (node (node (node (lf 5033287691) (lf 117661569302606) (lf 5033287691) (lf 5033287691)) (lf 106114751783085) (lf 14363033811) (lf 3326247)) (node (lf 10134659219) (lf 1515577) (lf 53332555817037) (lf 3490139)) (node (lf 8117414155484147122316) (lf 680003) (lf 136904835915977) (lf 9663963152)) (node (lf 12416589993) (lf 7315497035) (lf 66527500640313) (lf 786467))) (node (node (node (lf 95118293049483) (lf 131955757547606) (lf 95118293049483) (lf 95118293049483)) (lf 7084346957107568115856) (lf 14832836821) (lf 3211577)) (node (lf 117110136348821) (lf 66524279021593) (lf 106390194929471084095537232) (lf 3506535)) (node (lf 1466531) (lf 56630687899719) (lf 13429720636300764741676) (lf 10469212184)) (node (lf 94569476931722) (lf 44535523106831) (lf 2007229) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 15369420854) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 62127843434513) (lf 3449251)) (node (node (lf 13892722831) (lf 868453) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 118211594469526) (lf 3260741)) (node (lf 14429905047) (lf 172627352502298) (lf 1892455) (lf 3539313)) (node (lf 56628003266567) (lf 5436416071) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 12885835840) (lf 11208351879) (lf 11208351879)) (lf 26941189365777) (lf 1080978823225868432) (lf 3162395)) (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (lf 31339772698647) (lf 119311374647496) (lf 3293523)) (node (lf 6107127827) (lf 35738222010417) (lf 66528037642343) (lf 3187075)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 66528306159669) (lf 11678277678))) (node (node (node (lf 10403029131) (lf 15369617486) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 1744981) (lf 3440943)) (node (lf 10403111059) (lf 35737953558569) (lf 12839352759550854397980) (lf 3375457)) (node (lf 10335993998) (lf 630857) (lf 8855486620552901755048) (lf 105562780467216)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 13872528070709319761976) (lf 1876131))) (node (node (node (lf 112711552966797) (lf 827482) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 1761367) (lf 3391803)) (node (lf 116560313417877) (lf 136901614297269) (lf 12987084341976450662480) (lf 3342697)) (node (lf 1384611) (lf 56630687883271) (lf 132507057627309) (lf 12214255640)) (node (lf 4094009387) (lf 12322848423038629232654) (lf 16443613373) (lf 11677679662)))) (node (node (node (node (lf 1335435) (lf 12214747190) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 62128917192777) (lf 3383707)) (node (node (lf 113811198697611) (lf 933989) (lf 113811198697611) (lf 113811198697611)) (lf 7852236853) (lf 66526963769431) (lf 3211591)) (node (lf 31337759301641) (lf 4362575925) (lf 1612345848116297798) (lf 3506547)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 132506990543024) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 737347) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 63228026200147) (lf 3178789)) (node (lf 1204243) (lf 1396146124410372118) (lf 51133398212635) (lf 3473751)) (node (lf 10537361547) (lf 1441222253865304112) (lf 66527500754985) (lf 3383707)) (node (lf 3825541159) (lf 58829979607051) (lf 16712114357) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 13825359950) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 6241853525) (lf 3211569)) (node (lf 14161240211) (lf 66524279136297) (lf 6510338139) (lf 3539297)) (node (lf 12953297041) (lf 1876169) (lf 58830516477995) (lf 9664413712)) (node (lf 7181017131) (lf 15906480331) (lf 136904835801273) (lf 1335402))) (node (node (node (lf 1171471) (lf 16107044954) (lf 1171471) (lf 1171471)) (lf 3691405331) (lf 47834326425623) (lf 3522875)) (node (lf 30238247673863) (lf 136902151184565) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1482921) (lf 118211393167559) (lf 70926084186217) (lf 14362001432)) (node (lf 7315267629) (lf 113813078204559) (lf 8658034801) (lf 126455514972206)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 132505178595533) (lf 3522833)) (node (node (lf 13892968591) (lf 15435907174) (lf 13892968591) (lf 13892968591)) (lf 12685090997) (lf 53332287332377) (lf 3359055)) (node (lf 48932092846089) (lf 4094009373) (lf 128108608643239) (lf 3277173)) (node (lf 127005875314855) (lf 15638012103) (lf 64329148424243) (lf 10469810204))) (node (node (node (lf 109962438189190) (lf 868419) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446953) (lf 63228026183699) (lf 3309861)) (node (lf 5570224147) (lf 101167352135846) (lf 12765570287955624935450) (lf 3359067)) (node (lf 51131384569869) (lf 12953526449) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 7046897705) (lf 13691871370) (lf 66528306077785) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 14564368595) (lf 3424567)) (node (lf 15944596496403) (lf 66524279119897) (lf 6376087631) (lf 3359079)) (node (lf 417827) (lf 125358554317000) (lf 1630361895557480490) (lf 9664544784)) (node (lf 7181000715) (lf 15906611405) (lf 136904768684216) (lf 1335410))) (node (node (node (lf 43431850270727) (lf 1876064) (lf 43431850270727) (lf 43431850270727)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3440961)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 827491) (lf 3244397)) (node (lf 1876149) (lf 127008023109831) (lf 62129454063665) (lf 1875992)) (node (lf 15906218155) (lf 114363102445710) (lf 8657969217) (lf 136351119769646))))) (node (node (node (node (node (lf 155655) (lf 12214550582) (lf 155655) (lf 155655)) (lf 15906218125) (lf 44535523123217) (lf 3293443)) (node (node (lf 96216999387275) (lf 16643981408) (lf 96216999387275) (lf 96216999387275)) (lf 1482805) (lf 118761685926086) (lf 3178821)) (node (lf 118209782145171) (lf 4093992987) (lf 1908965) (lf 3457393)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 16643981336))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 96218677297294) (lf 132505178579089) (lf 3375385)) (node (node (lf 10035389090457605750796) (lf 933994) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 9002857885867424759956) (lf 103972048106303450790821912) (lf 3539279)) (node (lf 1946378259) (lf 12685058205) (lf 127558852591782) (lf 3424633)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1666395090623021106) (lf 10469916700))) (node (node (node (lf 2885902347) (lf 13825163342) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 117661972979858) (lf 3244331)) (node (lf 10403094675) (lf 35737953558581) (lf 53332555816989) (lf 3539291)) (node (lf 1269911) (lf 811075) (lf 136904835915945) (lf 10939924496)) (node (lf 15637815465) (lf 6241787981) (lf 13872528070710125199448) (lf 1335392))) (node (node (node (lf 95118293082253) (lf 14362230870) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 16443449557) (lf 3277113)) (node (lf 98966516703378) (lf 94300641405253634983526424) (lf 12986944728738600517712) (lf 3539303)) (node (lf 1859747) (lf 56630687948871) (lf 13429734148748914294828) (lf 286744)) (node (lf 95668988559498) (lf 12322848423588720623686) (lf 1941725) (lf 11677491246)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 62128917192781) (lf 3482023)) (node (node (lf 113811198713999) (lf 1876074) (lf 113811198713999) (lf 113811198713999)) (lf 4094107701) (lf 1777753) (lf 3293509)) (node (lf 118209782145159) (lf 172627352436762) (lf 57731273482279) (lf 3391859)) (node (lf 56628540137479) (lf 5973286983) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 1728595) (lf 3391773)) (node (node (lf 14026940559) (lf 16643981426) (lf 14026940559) (lf 14026940559)) (lf 1396146674501828646) (lf 136354006204616) (lf 3359063)) (node (lf 6107127819) (lf 1441187618913452080) (lf 62129454243913) (lf 3219847)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 13724904574675183108148) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 5973385299) (lf 3457327)) (node (lf 12013723795) (lf 35737953558553) (lf 14832803997) (lf 3440993)) (node (lf 1286289) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 9664225296)) (node (lf 1400875) (lf 6241755149) (lf 136905641238745) (lf 15435874339))) (node (node (node (lf 918820095555379338) (lf 1876058) (lf 918820095555379338) (lf 918820095555379338)) (lf 63225610018867) (lf 48934106587207) (lf 3440955)) (node (lf 1237015) (lf 106115288719529) (lf 1859683) (lf 3359083)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 15906480301) (lf 12885426200)) (node (lf 7315234859) (lf 114912858300615) (lf 134156258083004) (lf 11677728814)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 1360112928808026126) (lf 53331750363153) (lf 3326223)) (node (node (lf 11745222791) (lf 1876082) (lf 11745222791) (lf 11745222791)) (lf 12416622771) (lf 53332287348761) (lf 3342663)) (node (lf 48929945346057) (lf 4362575917) (lf 1612345848116297766) (lf 3539315)) (node (lf 100617059377319) (lf 7047159881) (lf 132506722107568) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 786499) (lf 13745036271623) (lf 13745036271623)) (lf 35737416605713) (lf 63227623530515) (lf 3195173)) (node (lf 5570207763) (lf 101717107859607) (lf 50033349713947) (lf 3490135)) (node (lf 85772310036618) (lf 1441222253865271344) (lf 66528037642281) (lf 3408255)) (node (lf 7046766631) (lf 99740291179273090748661770) (lf 16443416757) (lf 1335363))) (node (node (node (lf 13624270987) (lf 136353267253326) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 7852466261) (lf 3162419)) (node (lf 14161436819) (lf 66524279136281) (lf 6510338135) (lf 3162467)) (node (lf 12886179984) (lf 1745101) (lf 1630362445917470794) (lf 9664462864)) (node (lf 3154468875) (lf 13758980237) (lf 136905574121688) (lf 16107044899))) (node (node (node (lf 25839664226315) (lf 933978) (lf 25839664226315) (lf 25839664226315)) (lf 7717969971) (lf 12617996333166656897094) (lf 3277117)) (node (lf 47830433718279) (lf 136902151184553) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 1876137) (lf 127007486189767) (lf 62129722695761) (lf 737304)) (node (lf 7315365933) (lf 114363102478534) (lf 8658034785) (lf 11677810734)))) (node (node (node (node (lf 2617368583) (lf 12885639232) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 114912858316945) (lf 3277077)) (node (node (lf 7600842263877932630150) (lf 131956831289446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12416622741) (lf 66526426865689) (lf 3408207)) (node (lf 10330573011789929414664) (lf 11658630518499183001628) (lf 128108608413863) (lf 3309941)) (node (lf 100617059360903) (lf 13490512009) (lf 1666395641519816786) (lf 15369207836))) (node (node (node (lf 1138699) (lf 16107044931) (lf 1138699) (lf 1138699)) (lf 62125695639569) (lf 102157552558725185994768402) (lf 3326245)) (node (lf 3422773267) (lf 101167352135830) (lf 12765570287405265141786) (lf 3391835)) (node (lf 10478164980977407000588) (lf 106115490054320) (lf 136905372803303) (lf 3539327)) (node (lf 11879653543) (lf 1679437) (lf 66528306077753) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 15369683030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 14832804051) (lf 3473719)) (node (lf 46731190542357) (lf 35737953443865) (lf 6376054863) (lf 3408231)) (node (lf 811043) (lf 1630279) (lf 1941613) (lf 131951059927056)) (node (lf 90068884478223274941366282) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 16643981347))) (node (node (node (lf 43433863553039) (lf 15435874400) (lf 43433863553039) (lf 43433863553039)) (lf 100617462112403) (lf 119311441748167) (lf 3473729)) (node (lf 10256632912558071889926) (lf 1116998273120780456) (lf 860261) (lf 3309933)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 13577380161132188991568) (lf 15435874328)) (node (lf 12685025453) (lf 113813011087502) (lf 8657838145) (lf 105565330604086))))) (node (node (node (node (node (lf 155659) (lf 12214599734) (lf 155659) (lf 155659)) (lf 8707709976289488486540) (lf 62128917192783) (lf 3326211)) (node (node (lf 9731956871) (lf 15435874405) (lf 9731956871) (lf 9731956871)) (lf 3825639475) (lf 118761685926038) (lf 3195205)) (node (lf 12282159239) (lf 3422904347) (lf 1941733) (lf 3482023)) (node (lf 30239724199943) (lf 1035945575462789254) (lf 132507057856721) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 12885770304) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 132505178546321) (lf 3490073)) (node (node (lf 10035389090457605750792) (lf 16643981418) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1499191) (lf 136903762043093) (lf 3162451)) (node (lf 1946378251) (lf 12684992669) (lf 127008761233574) (lf 3449251)) (node (lf 8486322024707362447522) (lf 50033081294923) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 13825212494) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 14228807826) (lf 3359023)) (node (lf 12013707411) (lf 31339772813337) (lf 53332555767837) (lf 3244381)) (node (lf 1269903) (lf 630851) (lf 136905372803273) (lf 95667175669776)) (node (lf 12416524425) (lf 7315529805) (lf 13872528070710125199416) (lf 1876003))) (node (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827363070096) (lf 14564368533) (lf 3326265)) (node (lf 116558702747794) (lf 94300641436780481642561560) (lf 12987084341976450695256) (lf 3211625)) (node (lf 368681) (lf 47834057990151) (lf 16175177933) (lf 1335320)) (node (lf 1417261) (lf 12322848423588720623630) (lf 1941693) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 12214681654) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 53331750395921) (lf 3514795)) (node (node (lf 11745222795) (lf 16107044965) (lf 11745222795) (lf 11745222795)) (lf 3825639445) (lf 53332287348821) (lf 3342661)) (node (lf 963870385950048390) (lf 172626681348122) (lf 57731273252903) (lf 3424627)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 132506990739664) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 50033618231379) (lf 3490077)) (node (lf 14027202705) (lf 1396146674501828630) (lf 51133398278219) (lf 3408215)) (node (lf 10404368996933625331722) (lf 11806492703664571351088) (lf 62129454243881) (lf 3416479)) (node (lf 1384489) (lf 50033081278475) (lf 13724918087123332661300) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 13825294414) (lf 13624254603) (lf 13624254603)) (lf 106114751783057) (lf 6241820755) (lf 3506479)) (node (lf 14161207443) (lf 66524816023607) (lf 14832738461) (lf 3490145)) (node (lf 1581213) (lf 1679561) (lf 9150666052578913616040) (lf 113259361976336)) (node (lf 3154485291) (lf 14027432139) (lf 136905641238713) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 15435874394) (lf 918828891648401546) (lf 918828891648401546)) (lf 7717953587) (lf 48934106587159) (lf 3473723)) (node (lf 30238247673875) (lf 136902151184567) (lf 63229100089443) (lf 3391851)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 1080994217999302828) (lf 548888)) (node (lf 4094042157) (lf 114912858300559) (lf 1056863) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 12885450816) (lf 89070240874630) (lf 89070240874630)) (lf 97318524510375) (lf 62127843385361) (lf 3457297)) (node (node (lf 13892706439) (lf 16643981413) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 66526426882073) (lf 3162443)) (node (lf 48932092846103) (lf 4362575901) (lf 1612345848116068390) (lf 3178869)) (node (lf 127005338443943) (lf 14027399367) (lf 1085497268139327664) (lf 10469720092))) (node (node (node (lf 40133852274697) (lf 1876035) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 63228026216531) (lf 3227941)) (node (lf 1812127763) (lf 100617327796375) (lf 12765570287955625001034) (lf 3539287)) (node (lf 1286173) (lf 12953559225) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 3825606697) (lf 113813212455051) (lf 1117027413064843444) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 14362034262) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 5973385237) (lf 3359031)) (node (lf 7748434236364146507923) (lf 35737953542169) (lf 6510338127) (lf 3309923)) (node (lf 319523) (lf 1876173) (lf 1630362445917470762) (lf 9664503824)) (node (lf 7181033515) (lf 14832771277) (lf 136905574121656) (lf 16107462768))) (node (node (node (lf 43431850270731) (lf 16643981402) (lf 43431850270731) (lf 43431850270731)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3350935)) (node (lf 47832447000599) (lf 864792845495992488) (lf 15302680738) (lf 3539307)) (node (lf 1482925) (lf 113812943986823) (lf 62129722695729) (lf 786456)) (node (lf 11879686315) (lf 936862535504150670) (lf 8658034753) (lf 131953073193006)))) (node (node (node (node (lf 4764852231) (lf 12885688384) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 132505178595529) (lf 3162391)) (node (node (lf 26939175854089) (lf 15435972710) (lf 26939175854089) (lf 26939175854089)) (lf 16443187381) (lf 66526963769417) (lf 3440975)) (node (lf 10330573028832560988180) (lf 12953559221) (lf 127558852821190) (lf 3342709)) (node (lf 127005875364007) (lf 14564335817) (lf 1666395641519816754) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 933955) (lf 1812062219) (lf 1812062219)) (lf 62126769446929) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 5570256915) (lf 101167352037526) (lf 1810525) (lf 3440987)) (node (lf 10478164998020038606868) (lf 581699) (lf 132506789404873) (lf 9663873040)) (node (lf 12416524455) (lf 5436448843) (lf 66528305946681) (lf 737315))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 16443416787) (lf 3506487)) (node (lf 10182981059645284720658) (lf 66524816023593) (lf 53332555800657) (lf 3424615)) (node (lf 1368227) (lf 47834058006599) (lf 62129722712141) (lf 9664610320)) (node (lf 96218878664843) (lf 1695823) (lf 2007277) (lf 16644333688))) (node (node (node (lf 9961448974183116652550) (lf 868448) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 100067639189666) (lf 119311441748119) (lf 3506497)) (node (lf 10256777027746147745798) (lf 1116998273120764072) (lf 893029) (lf 3342701)) (node (lf 1368103) (lf 127007486173319) (lf 13577380161132188991536) (lf 868376)) (node (lf 11879686285) (lf 1712209) (lf 3162371) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214640694) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 53331750412305) (lf 3350935)) (node (node (lf 11745239183) (lf 15436914790) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 118761685827734) (lf 3227973)) (node (lf 14429642887) (lf 172627352502314) (lf 2007269) (lf 3506545)) (node (lf 56628540203047) (lf 1646665) (lf 132507057856689) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 941365585509941392) (lf 3522841)) (node (node (lf 10035389090457605734408) (lf 16107061360) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 31339772796967) (lf 136903762043081) (lf 3277139)) (node (lf 6107144219) (lf 1581121) (lf 1908841) (lf 3539321)) (node (lf 8486285992611741450374) (lf 58829174317131) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 14363025554) (lf 3408175)) (node (lf 14161191059) (lf 66524279136309) (lf 53332555702301) (lf 3318163)) (node (lf 1237135) (lf 696387) (lf 136905372803241) (lf 100065222246416)) (node (lf 15637881001) (lf 5436448781) (lf 13872528070710125068344) (lf 1335397))) (node (node (node (lf 112711552868493) (lf 786522) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 9003002018649834406036) (lf 3359035)) (node (lf 116560313360530) (lf 106115288719541) (lf 12987084341976450695248) (lf 3309929)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 16175177901) (lf 11677319192)) (node (lf 3288703019) (lf 12322848423588720590862) (lf 1810621) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 62127843418129) (lf 3547567)) (node (node (lf 13892706443) (lf 16108003440) (lf 13892706443) (lf 13892706443)) (lf 7852204085) (lf 53332287348809) (lf 3162439)) (node (lf 31337759301653) (lf 1548349) (lf 56631493189671) (lf 3473779)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 132506990739632) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 63227757764691) (lf 3522845)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 51133398278171) (lf 3424599)) (node (lf 10537361555) (lf 1441222253865304120) (lf 66527500755017) (lf 3359103)) (node (lf 3288670247) (lf 58829174300683) (lf 16712114389) (lf 12885426211))) (node (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (lf 132504104607919) (lf 7852433491) (lf 3522863)) (node (lf 12013756563) (lf 31339772715033) (lf 121510263619740) (lf 3514795)) (node (lf 1581201) (lf 1745097) (lf 59930565173291) (lf 117657408552976)) (node (lf 58827026571307) (lf 14832738507) (lf 136905641107641) (lf 868387))) (node (node (node (lf 918828892453732493) (lf 868442) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225475784723) (lf 48934106488855) (lf 3506491)) (node (lf 47830433718291) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 1974385) (lf 13825064984)) (node (lf 3288702989) (lf 114912858267791) (lf 25636634718) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 113262583201856) (lf 1105927) (lf 1105927)) (lf 97318524477583) (lf 62128917192721) (lf 3490065)) (node (node (lf 113811198697607) (lf 16644874360) (lf 113811198697607) (lf 113811198697607)) (lf 16443154611) (lf 66526963769429) (lf 3342667)) (node (lf 48932092846101) (lf 4094074909) (lf 1612345298024710182) (lf 3228021)) (node (lf 100616656707719) (lf 14564270279) (lf 64329148555347) (lf 10469769244))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 50033618214931) (lf 3260709)) (node (lf 3422740499) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3211609)) (node (lf 51131384569883) (lf 12953559217) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 7046832169) (lf 113263389532298) (lf 2039929) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 14362083414) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 7852499029) (lf 3408183)) (node (lf 1220629) (lf 66524816023605) (lf 6376087639) (lf 3342691)) (node (lf 352291) (lf 1876181) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 58827026554891) (lf 15906513101) (lf 136905573990584) (lf 933923))) (node (node (node (lf 25839664226311) (lf 827488) (lf 25839664226311) (lf 25839664226311)) (lf 7717937171) (lf 12617996333166656798742) (lf 3375425)) (node (lf 47832446984211) (lf 1116998273120780468) (lf 1876069) (lf 3178861)) (node (lf 1876141) (lf 127008023060679) (lf 62129722499121) (lf 827416)) (node (lf 12684992683) (lf 114363102478478) (lf 8657969249) (lf 11677876270)))) (node (node (node (node (lf 2617434119) (lf 12885729344) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 114912858284177) (lf 3277079)) (node (node (lf 44533509398543) (lf 136354877866086) (lf 44533509398543) (lf 44533509398543)) (lf 16443220149) (lf 53332287234073) (lf 3457359)) (node (lf 10330573028832560988168) (lf 12953559213) (lf 127558852821158) (lf 3252619)) (node (lf 127005338427527) (lf 15638077641) (lf 1666395641519685682) (lf 10469851164))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 91882494582086001678942224) (lf 118211795902611) (lf 3211559)) (node (lf 5570453523) (lf 100617260679318) (lf 53332555817045) (lf 3473755)) (node (lf 10478164998020038606860) (lf 614467) (lf 132506789404841) (lf 85771570872336)) (node (lf 15637749927) (lf 6241755211) (lf 70926621024313) (lf 1335386))) (node (node (node (lf 24740957921293) (lf 14362165334) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 14295916693) (lf 3522871)) (node (lf 117108525670547) (lf 66524816023577) (lf 70925010313297) (lf 3457383)) (node (lf 1400995) (lf 56630151028807) (lf 62129722712109) (lf 136349106503696)) (node (lf 95669055742114) (lf 44535523139655) (lf 2007261) (lf 100067235512366))) (node (node (node (lf 9961593089371192508422) (lf 16107044960) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 98968060313746) (lf 119311441649815) (lf 3522881)) (node (lf 12282159251) (lf 4094058539) (lf 958565) (lf 3285391)) (node (lf 30239724216359) (lf 127008023044231) (lf 13577312604388730732592) (lf 16107044888)) (node (lf 15906250925) (lf 53331750412365) (lf 3187075) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b63a982310fd5 0x1f82457c4fd0ac1 0x1d22458c231047a 0x22c64588745045e) (w 0x22ce20284d507c5 0x22d619e83430a21 0x22de0aa815b0a25 0xfda45cc39d06b1)) (q (w 0xe541fb48bb87fa 0x1cc436c48bd87f6 0x23063928648917f 0x231610688c38dba) (w 0x231e43d85291105 0x19da464c4a10ef5 0x12843bf48cb8e62 0xfda466c8a910fe))) (q (q (w 0x19fa467c08b0836 0x2346199867f8c1e 0x232644f88c910f5 0x19e4469c7250e45) (w 0x235619985c50cf3 0x1b2a322c7310c89 0x13a439188d78e4a 0x14a42e147238b8e)) (q (w 0x184439785ee91b3 0x2376398872091b7 0x1cba46fc7310d91 0x17bc36488e18e62) (w 0x1c82472c4e911c7 0x1cc433348e7917e 0x1d5a474c6c90ccf 0x1b7a475c89b082e)))) (q (q (q (w 0x23be28b88ed8c16 0x17bc470c8e10e41 0x1952479c8d911e3 0x12843b848dd91ba) (w 0x23de16082ba91eb 0xfe247cc1bf0a99 0xf3445c48fb804e 0x1c0247fc3f911fb)) (q (w 0x160c39789018e62 0x107c1ac49038bde 0x1c7c37c441b8836 0x59c2b08635083f) (w 0x158420f8686920b 0x1b3c30b441f8696 0x185e0c3820c8ac3 0x1dd2483c6450e01))) (q (q (w 0x8bc1994909892a 0x21c426187a09217 0x243e39c85ee921b 0xfe2488c3150f41) (w 0x105c274491386b6 0x245e04c8220922b 0x246626884d310a9 0x246442b84d710cd)) (q (w 0x23fe47f83fa9233 0x160a48dc1d5041d 0xccc27485c18b82 0x247633b86c90e02) (w 0x247e42a837910d9 0x9e431887290ca5 0x4240a4427982ce 0x248616682aa8ca7))))) (q (q (q (q (w 0x248e1cc851b0a95 0x249620c83b507e5 0x249e2c983d70b1d 0x24a61ca839d090d) (w 0xd6236cc9010db1 0x24ae1ca83830832 0x163a496c6670ced 0x116447e492f8a76)) (q (w 0x24ce0ce851e9263 0x1f843fd88230a76 0x5249ac82b104e 0x2643ff49378f76) (w 0x23400a49398fbe 0x1b3249dc7df0f5a 0x24fe33e893d8d9e 0x1c1434f494189ce))) (q (q (w 0x1a8636786a08d3f 0x182432c49438c9a 0x1ae639886b8928b 0x183433749478d92) (w 0x252e39686689293 0x206a4a4c9490d81 0x524a6c8670bf6 0x250419847bf8f7e)) (q (w 0x253e3d880149283 0x18da3e1c7c30029 0x3740b3861b0dfe 0xd2c303868c81bb) (w 0xde41f9461b8c76 0x1cd639a85ee92a3 0x254e3f480991085 0x25563df808f1085)))) (q (q (q (w 0x8444abc60b0c95 0x23c42249598cf6 0x2643f5495b8f86 0x1f2400a495d908a) (w 0x134443547c986b2 0x1cc432a495f90f2 0xabc4b1c67712c3 0x1836306865c92cb)) (q (w 0x1aaa4b3c7250d5d 0x1eb400a46ab8e62 0x25a638287368f5b 0x193a325c5ef0c96) (w 0x259c34e464f8c1e 0x2004166886492d7 0x67415f496d9032 0x2004248881292df))) (q (q (w 0x1aac3644971900a 0x2074166888292e7 0x1cac3194975900a 0x5ea330c1670cc2) (w 0x26410f49778482 0x216c3dd817a92f3 0x25ee341834a8f77 0x181e0b386070c75)) (q (w 0x18ee1a5828d0d1a 0x1efa4bbc24712ed 0xcc24bec7c309a2 0x23c4a7493f927e) (w 0x5740b082be92ff 0x260e04681489303 0x5224bfc97f102d 0x93c19d49858132)))))) (q (q (q (q (q (w 0x26264a58656930f 0x1b244c5c7310d31 0x263e39686ba931b 0x264e25b89918d5a) (w 0x26562f885f71105 0x265e40e85f31055 0x265c2fd85f51105 0x20142f98812932f)) (q (w 0x230646086589333 0x88a34ec7250d39 0xe1402c899b833a 0x267604883f907ee) (w 0x267e44e843510d9 0x17bc19888cb0e5d 0x268618a87a29197 0xb8a4d1c5290a29))) (q (q (w 0x52330c8950cc2 0x260400a47a98f52 0x1ede3db80149303 0x227a4d2c4ed10f9) (w 0x164a4d3c87b0be6 0xc940a049a99256 0x10fc24249ab899a 0x69e0ae81a6935b)) (q (w 0x16442c7839f0a95 0x26c614b827e935f 0x22a239cc6cf0e71 0x26ce4ca887f0be6) (w 0x26d628185070ba9 0x26de1ce83a10b25 0xfec1ce83cd0851 0x182c38149b987f2)))) (q (q (q (w 0xd3c1a984288e07 0x1c8439886ea9377 0x1cc61be83f88dd7 0xbde17d817105ed) (w 0xbee0b7817505f1 0xcca4dec22d0665 0x25662f6822d12b2 0x1c32483c9070af9)) (q (w 0xf341dc49bf8e4a 0x270e1fc83fb1383 0x9824e2c55b0b1d 0x61c43649c78382) (w 0x1cb432b49c99006 0x17224e6c70b1397 0x40400a49cf8e42 0xff41fc49d1820e))) (q (q (w 0x275633b832e93a7 0x275e42284d910cd 0x18c44ecc7290bf9 0x75c4edc167000e) (w 0x169c2e341cf839e 0x277625085c683af 0x84a4efc72d0e15 0xb7c3ba49e183aa)) (q (w 0x2796169877493c7 0x27362ce89cd0561 0x1a4f2c9e51105 0xe122fec5ff0bfa) (w 0x252c36d45ff872a 0x27a601783f893cf 0xfda46ec8dd0b91 0x7822ffc3fb0bfe))))) (q (q (q (q (w 0x1cb432349eb83ea 0xb2c166878293db 0x27c6496830a93df 0x1fe20d2c15d0349) (w 0xb343f049f383aa 0x135442149f58fbe 0xd624ebc9d709a2 0x9cc18649f7883a)) (q (w 0x27ee0c3821293f3 0x1dca307c60f0ce1 0xb4c4ee467185a6 0x27f6075814893bb) (w 0x196a4ffc1870a2d 0x72c1854a018c16 0x281616683329407 0x160a4e7c529139d))) (q (q (w 0x1722503c4170462 0x240434c4a098a52 0x24064c482aa8d33 0x168a505c2d30ee1) (w 0xb2c3ba4a0d84e6 0x241e483820e941f 0x1c2a508c4630b69 0x1c14378470b93da)) (q (w 0x156450ac66d1427 0x7dc0fd821e942f 0x286e0dd821e9433 0x27e2500ca010dbd) (w 0x61c0ea851713ce 0x9cc1844a1d89da 0x28860ea8556943f 0x195c511c72d0dd9)))) (q (q (q (w 0x289e2108152944b 0xfe2514c2eb0675 0x16242b64a2b883a 0x1c3439286ee945b) (w 0x28be2cd85530e1b 0xc1a518c70d0ab1 0x27b43764a338c1e 0x256c26889548ddb)) (q (w 0x25564eb83dd012a 0x164a4f6c1870555 0x13444364a35844a 0x13444374a3790f6) (w 0x1a9251dc87d1473 0x28f634186a58e52 0x1ea234ac7290d29 0x1d6a51fc0950132))) (q (q (w 0x8bc520c7f5045a 0x22c45204a43840e 0x28262f68a089483 0x174a522c17d055d) (w 0xb4c4154a478a4e 0x292e01681489493 0x1214526c3970705 0x134440d4a4f8912)) (q (w 0x294e01483f894a3 0x145a392c7250db9 0x6f415d4a559186 0xde41fd4a57834e) (w 0xb4018848894b3 0x2976230835894b7 0x297e1ea8929090a 0x2072530c4ed0a2d))))))) (q (q (q (q (q (q (w 0x2641fb4a5194a2 0x205c04a897e94c7 0x299638585a292ff 0x121a533c3970909) (w 0x153c2be49319262 0x152a534c20d0a26 0x29ae2c685910386 0x1fea536c0570771)) (q (w 0x29be16082d3057a 0x832538c37b0911 0x272c35d4a739182 0x272e13382be8d77) (w 0xd6253ac16f05f9 0x13b44124a7788b6 0x26241564a799046 0x1ec63d889d094f7))) (q (q (w 0x274628a8a01055d 0x176253ec5a50ba5 0x2a061608a7f8a4e 0x1c0432486df14d1) (w 0x196c30886090c16 0x14a415786550cb2 0x18260c385ed05a6 0x174c2eb81c70a91)) (q (w 0x160c36c85148c17 0x16bc2e946118bda 0x7040e185d88cab 0x88411181dd04ca) (w 0x1b6650985568cb3 0xafa534c09907f5 0x1d9400a4a5794ae 0x27e41398a7a8ecb)))) (q (q (q (w 0x1c4ec868294f7 0xd401986838696 0x47408f80db01b2 0x3660b48014806b) (w 0x59a06dc5270ba9 0x182443a41698c36 0x1dcc436887110de 0x49c3c9461b8fd2)) (q (w 0x29cc15849d990aa 0x2a0e066810c94e7 0x1392542c3970701 0x1b3c383493f927e) (w 0x174c0e385d68e0f 0x299e5338488950f 0x258e15689630665 0xaea544c2e712ed))) (q (q (w 0x25dc5448a8b84f6 0x17bc47085c692ef 0x2a2647184e491c3 0x12d4546c98f0e65) (w 0x1aec1564a8f8bde 0x1aee21a8273096e 0xe961d283ad0d05 0xeb61cf83950a45)) (q (w 0x2a462ac83050b45 0x2a4e240847f08cd 0xe254ac25b0b1d 0x714012c0250736) (w 0xe6e29d8592838b 0x2a5e23b897309d1 0x10b621b842d0d05 0x89421bc5270b25))))) (q (q (q (q (w 0x1a0e16f83330b92 0x12d437887050d7d 0x5ea378c3ab0ab2 0x67c0ca801503ba) (w 0x163c2b483589533 0xde42444a9b936e 0x286e50d8222953b 0x2a7e02b804f07ed)) (q (w 0x2a8625b894709c9 0x1b042cd86cf0e21 0x181433a86969547 0x1b3234bc0070766) (w 0x26341f146cd8e0e 0x1834359470789d2 0x1392552c2ad0c1b 0x15ea357c6af11ae))) (q (q (w 0x14fc28f48d7880a 0x10042744aa78332 0x2aae0dd81a69553 0x1ce62f787390d65) (w 0x1d9a399c7330bdd 0x1a341a54aad8942 0x17bc4b486de8d1b 0x1b7e3fa85290a22)) (q (w 0x174a4b4c08f0291 0x3d454b4aaf8b0a 0x1cbc46f84e09563 0x237e24987668e5f) (w 0x522359c6cf0d65 0x183c39d4ab3821a 0x197a55ac5ef061a 0xab439d865f8d02)))) (q (q (q (w 0x3d41698ab78bde 0x2aee34187e09573 0x2af6241802f0909 0x2afe1fb802b07e5) (w 0xcea39bc7370bdd 0xe0c2414ac184b6 0x2afc1c24abd957a 0xbbc2ec4ac387e6)) (q (w 0xaec01681a6958b 0x14a42884ac78572 0x2b2e0e082bc9593 0x1762566c0cd0575) (w 0x2b3e2a1851f037a 0x150c568c1990a3d 0x1a1e343834a95a7 0x147428f80310701))) (q (q (w 0x2b5e1be852495ab 0x23e628e88f90a49 0x19a6334872d0e65 0x14ec2e94ad98616) (w 0x2b760df854895b7 0x121256fc4ab0905 0x1a2c1a54ae18956 0x107e0f8841e8d17)) (q (w 0x144428b81b30a71 0x1cbe39785ee95c7 0x1b0251eca3d0695 0x23cc3fa46c18d9e) (w 0x1b7e36f87f095cb 0x1fc2573c06d0281 0x19a41844ae595ca 0x1a7634e86dc8cd3)))))) (q (q (q (q (q (w 0xcea36ec8e309cd 0x2a3425b4ae9861e 0xd8c1f14a8d8bde 0x2bb61b188b295d7) (w 0x1632577c3790905 0xd6c1f34af18a76 0x2bd6165833295e7 0x9fa57bc2ed0bad)) (q (w 0x5740d1427f82c2 0x6ae0ae81aa8347 0x13d22dac5070b69 0x57c0ef44f582c6) (w 0x7860af81e083bf 0xa020d4c15d0351 0x140c491428182c2 0x9f60b0827c9247))) (q (q (w 0x15b20f1c15f03c5 0x140c2a4456d8a0a 0x1536281854c8a93 0x26c22a5c5030a95) (w 0xc9c52049b182c2 0x28fe0478a3e9483 0x27aa508c5071421 0x55c0ed49eb82be)) (q (w 0x23662f888d883b7 0x16aa29ac4fb0a69 0xcf41b745ab89fe 0xece19f83b286df) (w 0x14e229bc4fb0a6d 0x13fc2d6453989f6 0x6360aa818c8b5b 0x10ea2b1c4fd0ac5)))) (q (q (q (w 0xd0421e443b8682 0x6460aa8190887b 0xdb20c7c155031d 0xcf41b5436d867a) (w 0x13c60ad84f086d7 0x13ca277c15b09dd 0x1a44d544f382b6 0x26ae2f989dc80d3)) (q (w 0x24524eec5051459 0x282c43249158bee 0x9e60ac8278945b 0x29ba330c7db0cc1) (w 0x4c4bb4a6f85be 0x2a660af8a9892ef 0x73a34bc33f0d2d 0x134c54b41cf82ae))) (q (q (w 0xe9619f83a4952f 0x1c1a49fc5fb127d 0xd04216470789aa 0x2a862688aa0885b) (w 0x2472558c4931561 0x23432c491d8bea 0x180e30180068cb3 0x1a302c605000d)) (q (w 0x18c40b340078c02 0x18c631981668c03 0x59a319c63502cd 0x18e40b346358c6e) (w 0x18de342834a82cf 0x17ba1a5c6890695 0x1cb431545ef8e76 0x185638286148c57))))) (q (q (q (q (w 0x18b2312c6cf0c49 0x1a0430c462d8d9e 0x189e34086268c33 0x1b4a317c6810c5d) (w 0x1ca434746398e52 0x1876394861c8d03 0x18f2314c7290c51 0x1cac318463d8e52)) (q (w 0x18de39586368c63 0x18ca342c71f0e2d 0x1c7c34346338e3e 0x1e37f80068d0f) (w 0xd2a31ac6ff0c69 0x1b1c310434b8dfe 0x1a2636386a88c43 0x1a2a301c6c70c05))) (q (q (w 0x19d4309468b8d8e 0x190633a86408c27 0x1812332c6750cc9 0x57400a46058cea) (w 0x5b60b6801482bb 0x520b1c1630029 0x58400a415f82be 0x5ae0b5801482c3)) (q (w 0x5233ac7b30029 0x1f3400a468f8f8e 0x1b1e3ec80148d53 0x52367c7d50029) (w 0x1f7400a46d38f0e 0x1c163e880148dff 0x5ea00ac7430029 0x440bd400d801a)))) (q (q (q (w 0x4e009817a8023 0x13ba0bdc34309e1 0xd0c27944ef8686 0x5ee27c817a89e3) (w 0x13c2277c4f909dd 0x140427a44f189f2 0x13d60df892289e7 0x267238bc3d713b9)) (q (w 0x135c35d471f8012 0x1ca61ad83f28d77 0x1a6a395c3ab15d5 0xa415f472d931e) (w 0x4400681608e77 0x1e1e18a832e8e87 0x2a3a3d9c98f0e65 0xf642c847c78756))) (q (q (w 0x14bc29881688f9b 0x2c0668a568a5f 0x1f5646d86768fa3 0xee23ecc56514d5) (w 0xfe41f987dd80a6 0x267650987369247 0x1ece09387b30971 0x181a4eec7d50665)) (q (w 0x19e42e44a8f836e 0x89429386798666 0x1ea2575c5910b1a 0x2be60088013001a) (w 0x4ca57dc109090d 0x48425d4afd8016 0x23de13388f695ff 0x2ba2580ca230aa5)))))))) (q (q (q (q (q (q (q (w 0x6ec15c4ae98582 0x1e41b383e69607 0x2c1e1ad83e2960b 0x144425a86c10dc1) (w 0x2be2584c3ab06c6 0x2c2e3f782f105e6 0x14c004838507f1 0x2c3e56183b9161b)) (q (w 0x572588c0f508e9 0x16942cd4b138052 0x2c5e34586e6962b 0x14d258cc68b0df5) (w 0x1ac258dc6310dca 0x11cc2a98b1d9426 0x10d41d5836309da 0x2c8602987a8963f))) (q (q (w 0x1762591c42b0909 0x34c3e84b2585da 0x1af2593c4450fa3 0x2a8c25a46bd937e) (w 0xd631380349547 0x149c2c647278e4e 0x154c0f585629653 0x1fbc57c4b2b8ab2)) (q (w 0x10f651e843c95f3 0x22cc51ec01d06dd 0x147a596c40507ca 0x10143974b2f82fa) (w 0x2cc60dc85348e5f 0x13b42cb88e10b86 0x1be4595873511a6 0x10c431b86870dca)))) (q (q (q (w 0x1ccc51183ab0f8e 0x7430286928b2f 0xf945968439007a 0x101425a84b91166) (w 0x132c2668358965b 0x2cd627585a29667 0x1bf259bc3530955 0x2a4425d4b398c0e)) (q (w 0x10041ff85969677 0x2ab427444e189c2 0x2cf621584828b2f 0x165a59fc1af02cd) (w 0x1fe4202890f127a 0x120c06684448b2f 0x14f428e4b41890e 0x1fe25a2c3771687))) (q (q (w 0x13843f94b47955a 0x1fb4487893d168e 0x13862cb87f90fc6 0x1d140a88abb0ecd) (w 0x24f427483fd080e 0x147255dc7f9121e 0x234c55d4b4989e6 0x1e242f787350cfe)) (q (w 0x165c3fa84e10986 0xddc28e44e1968e 0xe641ca858c8b2f 0x16441cf858e9577) (w 0xf9451e83e29697 0x2d3612f8592947b 0x170c2e4828f0b55 0x138627087f6969f))))) (q (q (q (q (w 0x2d461e183bf07c5 0xf8c02080190c09 0xb740b34b5387ce 0xede1e883b696ab) (w 0x171a5abc4010d15 0x18dc37285c31662 0x1a1c36284c88b8f 0x166c05f843a8993)) (q (w 0x13843f446c58b3a 0x2cc61cb84aa89c3 0x15ec2c183c9083d 0xd6c243441f8a52) (w 0xf241df855296b3 0x2d6e30386e8877f 0x2d7629283990a3d 0x2cda594cb290a21))) (q (q (w 0x33c15d4b37869a 0x2d861b1847296bf 0x2d8e1a783951681 0x2d961a783771681) (w 0x1faa5b3c0eb1645 0x8944e244e189c2 0x2dae160832e96d3 0x76a5b6c5a50ba9)) (q (w 0x14da0edc6330c86 0xbb419d4633962e 0x2dbe0a587888c87 0x147c28e80310345) (w 0xaf4149827e96e3 0x4140d08b73857e 0xddc253848696eb 0xb0424585d696ef)))) (q (q (q (w 0x2dee160833296f3 0x524243807115e5 0x2df62a2835895e7 0x2dfe25384a506b1) (w 0x165a5c0c5410a39 0xe5c56a45978a82 0x19fc5bd4b838a3a 0x11841ea88b8970b)) (q (w 0x18ce0db86329173 0x2e1e2d882e90ba9 0x166a5c4c44d0d19 0x14725c5c735137e) (w 0xd6c4594b8d8a4e 0x2e3e21584b30906 0x18125c8cacf15f1 0x12ec346803d0252))) (q (q (w 0xd7600e843506ba 0x2e4e191832515f1 0x2e4c2f585af1681 0x130c3c4835d0fce) (w 0x1f8c3f684bd097e 0xd761ad87f70f4e 0x1cbc21a838b1659 0x156c2ae835d0f8e)) (q (w 0x1014459857b07ca 0x142429d85430fea 0xeac27087a70fc6 0x236c38085270fd6) (w 0x1fcc48786c10d42 0x1812596c7f70fd2 0x1a3459d81d90872 0x1f8c3f684c1097e)))))) (q (q (q (q (q (w 0x1f1a5cac5590f4e 0xd7c3f38b95167a 0x14441ad836306ce 0x288c59687f109da) (w 0x1ccc3608725137e 0xeac3fb890f0e6a 0x149c3f587e90fe6 0x12e45c784b4965b)) (q (w 0x2e462b38b90971f 0x16042bd838d0c65 0x2e443fa84051166 0x16dc3f187ed0ab6) (w 0xff458346338a12 0x1482583c58d0a3a 0xf941ad835d037a 0x2c1c3fa84051166))) (q (q (w 0x174c2ec85b10c66 0x1f821aec4bf0982 0x9cc3ef82ed065e 0x1694160859d05fe) (w 0x13b42ac85d30bb2 0x26fc511835d0fe2 0x19dc38086a10d82 0x236c48787350e66)) (q (w 0x1fcc1d584f30fee 0x2cb427087eb0fd2 0x148658387f486bb 0xd641dd8633171e) (w 0x10d421887e716ca 0x1f1c38086a10d82 0x1fdc3f788db121e 0x1fa43f983ab09e6)))) (q (q (q (w 0x16c42d7835d0fd6 0x18ce2708b2d0ba6 0x174c2d283050b39 0x26fc51184b90ab2) (w 0x243c39a87330d82 0xd7431987f109da 0xeac3fb84e1165a 0x17aa1aec7e90fe6)) (q (w 0x156c3c486339726 0x1cbc2bd84bd0986 0x236c3fa8701080a 0x149c2e5853b0a86) (w 0x13841ae848b0fd2 0x22cc2b585208e5f 0x1474569835b15f2 0x13843f78b7f170e))) (q (q (w 0x243c350872f06ba 0xd741ee8b8289c3 0x164a290c4f30e5e 0x22cc1f187f507fa) (w 0x147c5b8835b0376 0x1a8429084e10a3a 0x138639784f3121e 0x1fa427083ab0fe5)) (q (w 0x10d45b044e18fd6 0x1b2427287ea8a43 0xd74397c48b11b6 0xd9c1af8b9486bb) (w 0x2e52459c4ed0756 0xfa428b84010036 0x13b41ae88b307c6 0x26fc51187f30756))))) (q (q (q (q (w 0x1ccc35086c10e4a 0x13843f8890f0e6a 0xd763fb87e90fd6 0x2dc2270c7390a41) (w 0xd4c25448b3959e 0x502596c34d160f 0xe8c3944b6181ce 0x2dbe0938b6e8e53)) (q (w 0x2b0a5c7c3790a39 0xdb25c8c3f3072e 0x181434b86930692 0x12dc0108045016a) (w 0xd2623a8473096a 0x1fc4349c4ed0a21 0xfcc4a8869786b6 0x1a4e1ad8692972f))) (q (q (w 0x10ac57786970905 0x8fc31886508d2f 0xdec47d8486847f 0x23ee2d7860a8ca3) (w 0x2e5c1d186970969 0x2be40f286068d2f 0x1f7c29582ef0d1a 0x163413682730fea)) (q (w 0x1e9c3f187ed0bba 0x10c41dd85b10a4e 0x166c2ce83590366 0x13b41ad83710a2e) (w 0x16942d787f11682 0x149c2e985d9171e 0x1fbc3f984f30d2e 0x243c360835d0fca)))) (q (q (q (w 0x1fdc39a89bf0e4a 0x23ee1a788fa8d2f 0xd625ccc18b0fbd 0xff436e4b9b88ba) (w 0x1a5e3f5872f0d2e 0xece4bd86950765 0x1a562a3853b034d 0x166c2d182890b59)) (q (w 0x1f9c46f8a888513 0x2c4234bc7eb0d2e 0x1a5c3f4472f8926 0x2c4601e89da8d2f) (w 0x25443288b2107f1 0x1b342c04b2186f2 0x11cc010836c973b 0x334243436d88ea))) (q (q (w 0x2c8657783791642 0x2d021a4c4350691 0x2a225cfc34f06e2 0x79c2aa4aad955a) (w 0x6c40b3855f0afa 0x16a42e485130d16 0x14a4208840b0b4e 0x1f8c3f687f515ca)) (q (w 0x1c8438084ed0f4e 0x288c39a872511b6 0x1a42572c7f10e66 0xc7457c46918c6e) (w 0xd3c2674ba1863e 0x8d411c86069747 0x14c40c18512974b 0x1fe455687ea8a63))))))) (q (q (q (q (q (q (w 0xa1413c46978d2e 0x2ab61d183f684f3 0x15f25d3c0290345 0x175419d8527044a) (w 0x29761e78a5c9753 0x16325d5c1030909 0x106429d895107a2 0x2ebe20c89f6975b)) (q (w 0xfe25d8c1c10b25 0x1f761bc89510fba 0x29da5d9c3711245 0x23c42e44a77879e) (w 0x1aac35c834891e3 0x1c6a1a4c4e50d92 0x1b342744bb58d16 0x12442744bb78af6))) (q (q (w 0x2eee29d8b8e9773 0xe442e34bbd968e 0x1b2439084e90b86 0x2efe0ec85588b8f) (w 0x1d145e0c08907f1 0x1b24274891507fa 0x1fd41ae87e511b6 0x2f1622c84449787)) (q (w 0x1ea40138bc7953a 0x254459083f900a6 0xde45e14b2186f2 0x2f0e1ae87e50fd6) (w 0xde424380cd15dd 0x2f0e5e187e69793 0xd4c0a080c715bd 0x25443ee8b2107a6)))) (q (q (q (w 0x118c57747dd86f2 0x16141ac85eb08ba 0x6fc5c987dd0832 0x149428e8bbb168a) (w 0x12f43f78bc309e6 0x1a5c3f484c30f12 0xd743f283790fd6 0x32454e47dd8fce)) (q (w 0x15c4e04adf81a2 0x2b7c5908a3f07f6 0x1f943f383790fba 0x8c28847dd86ba) (w 0x154c5ca85730a26 0x13b45728289095a 0x288c48786c10fe2 0x1cd4392873313be))) (q (q (w 0x1fd4208868b0e36 0x130425f87e30fda 0x13a43f986970fd6 0x15ce3f588db0d92) (w 0x1bf421c80230c09 0x2cec0ec85130a22 0x16340f585270ac6 0xe8c2b285530ab2)) (q (w 0x1e9c3f183f31246 0x13b42b787e90982 0x4bc06a4ae58fe6 0x37c2d282671526) (w 0x28fc2cd85a3087e 0xd641d184ad07ee 0x16342ad85650aa6 0xd6c1b885110a4e))))) (q (q (q (q (w 0x1c9427483fd15ca 0x1b243608a2313be 0x236c48787330e6a 0x1fc42b987f309da) (w 0x1f9c3fb87ef0fba 0x1fac3f484c30f12 0xd743f28697097a 0x68c15985d68ae7)) (q (w 0x117447c81bf005a 0x14745de8b41090e 0xde45778b650a4a 0x2e623eec48b0fde) (w 0x12b42428b950212 0x174c2d2859b0856 0x145c3fc85270726 0x1a5c3f586df0a22))) (q (q (w 0x243c36084ed0916 0x1c9439989df1446 0xa2236fc7f10e6a 0x8c2898529167a) (w 0x1a2c340871b06d6 0x1b7c1ad838b12f6 0x13043f187ed0fea 0x1f9c3f58697097e)) (q (w 0x277c276848b06ba 0x1fc439a87250e66 0x2a1c55786328dbf 0x10741ac8b470b5e) (w 0x12f43f78ae50832 0x122c3f484c30f12 0x166c2568b2a95cb 0x1b9c37d8ae30b72)))) (q (q (q (w 0xd6c28883930d16 0x1c9436f856f15ca 0x1cd43608a2313be 0x1fc4276890f0e66) (w 0x15cc3f984f30fba 0x1f943f187ed0fce 0x1fdc25f84c106ba 0x15ce3f586970fd2)) (q (w 0x1b7e28e83a111f1 0x1f764bd868106d9 0x1f72388c6b30e21 0x1b2435984e90822) (w 0x1fb43fa88db121e 0x68a571c35d0fc6 0x6ec0ff8af9170e 0x13a41fe85930b1a))) (q (q (w 0xdf423989670d96 0x14ec28e851f06b6 0x15942d2863286fb 0x147449185c30a7e) (w 0x11cc3ee835b071a 0x1b2436586ab11a6 0x1f9428487e30fda 0x1ae457f814095cb)) (q (w 0x16942da85c70542 0xe8c1e98b930bd6 0xfcc29f83530aca 0x1f8c3f6851d1246) (w 0x15bc28484f30fd2 0x2241fb42a18ff2 0x2dbc25d83a315ff 0x17ac29f8b929643)))))) (q (q (q (q (q (w 0x37c0a04b2b8b1a 0x28fc047812f00da 0x3cc019811a81bf 0x4a430280d70ece) (w 0x13425d803b0282 0xfdc1d183b900ae 0x15942f2835901be 0x104c3468b2b0ace)) (q (w 0x171c2d28b210e8a 0x1ab43558627131e 0xd6c1b984730d6a 0x1fbc57284e90542) (w 0x12f43d387e30fda 0x1fe42b784c30f12 0x12fc2848ae306fa 0x10d427986970982))) (q (q (w 0x1fac2b987f70fd2 0x18ca06fc35d0fca 0x149428e81990b0a 0x170c2d2814d13ea) (w 0x1f741ad838d0b92 0x1b2c35588d308e6 0x1fb41fe84e90d92 0xdf43fc85090fc6)) (q (w 0x142457180df0fca 0x12fc26084bd06ba 0x1fac34b84c30f12 0x1fa43fb8573086a) (w 0xec430240df89e6 0xd8405b868d172a 0x11d423985a30042 0x1acc3608a2313be)))) (q (q (q (w 0x1fc4276890f0e66 0x1f8c3f687f301be 0x1a5c25f84c10f4e 0x1fdc2b984350fd6) (w 0x1fac2b988df0fd2 0x37e1b98b80816f 0x68a079c3fd11c9 0x2ed4144411b8376)) (q (w 0xd761eb83588543 0xfca1bec52d0319 0xd4c2b6457387a2 0x17242bc83328b8f) (w 0x24f4469867709d2 0x189e487873511b6 0x105c48a86cd0b05 0x1a5e21a84748c67))) (q (q (w 0x273a356c43508e5 0x264423c46cd91b6 0x99c15c47a7896a 0xd341cb89228fbb) (w 0x273e09384b691bf 0x163419b85cb0bd5 0x161c19d49f58b22 0x159c2f28b0b0baa)) (q (w 0x1ae425c4a3f8bba 0x138c3c486c9024e 0x12f42308359099a 0x1fbc24589f50742) (w 0x17cc3fc8a3f0b1a 0x17dc3fa85fb0fc2 0x2b962d885d695c7 0x1d142038ae31616))))) (q (q (q (q (w 0x70c12a825f15f2 0xeac51f85910b1a 0x1fe42fd87e10fe6 0x2b8e2fb87f50be6) (w 0x2c2c57c85b10bb5 0x16342c9856704b6 0x151c5d0833a8bb7 0x17aa590c58b0ba2)) (q (w 0x9545d08af90b62 0x22e4590858f152a 0x109a590ca3f0fde 0x17ac1ea8b2b829e) (w 0x151c5d0833b0b9a 0x2cee51f839f0b16 0x163c2ec82551615 0x2b8c51f8b211676))) (q (q (w 0x1fe42fd87e10fca 0x1fac2fb87f50be6 0x2cee2d885d495c7 0x95412d8b0b15f2) (w 0x2b8e57187e8967b 0x2da5a2c6a10de5 0x28fc4fa4ae395c6 0xd641ec858c93eb)) (q (w 0xd2c38c85ac87b3 0x9cc21884130b3a 0x277c3ef84b709c6 0x49c15e86c1127a) (w 0x69c23f86e10db6 0xfcc5c88b970f12 0xeec1e784cd157e 0x1fc41ac828309da)))) (q (q (q (w 0x14ec2a28af90e8a 0xce412a825f0a4e 0x1fdc2c8858d0386 0x12f423087f3147e) (w 0x1f8c3f687ef13ea 0x1fe42fd87e10fd2 0x122c2fb87f50be6 0x1fe42fd87e11642)) (q (w 0x1d162fb87f50be6 0x9545858ae515f1 0x176c51f85470b22 0x2a1c5d085ea8bb7) (w 0x280428847ed947e 0x3ac1ad82ad13eb 0x1aea51fca5f0906 0x9cc51f87e701ea))) (q (q (w 0x13b409387df0ece 0x1fcc29382c105da 0x1fbc2e985d70fee 0x132c22d8789097a) (w 0x16bc56d87f10fda 0x176c20c841d06b2 0x1f843fc87f50e8a 0x1fbc2fd85f30bee)) (q (w 0x1fac57187e9016e 0x176e29d851c816f 0x1c6a3a2c2f30bb1 0x172c2c647678c06) (w 0x1fbe112833a8f13 0x1fc620b8b9d1229 0x12aa036c3d300d9 0x3340ae47f388b2))))))))) (q (q (q (q (q (q (q (q (w 0xdec24347f5805a 0xa3405980dc947f 0x6d40f7811708aa 0xcc409f813d096e) (w 0x19fc31786b9065e 0x2ce18a86d10d92 0x37640984a10ed1 0x7bc1e384550c75)) (q (w 0x45e09f813d036a 0x204a09ec12f0f59 0x72c10f41ef85be 0x121c22c88fe851b) (w 0x4f21e3ca7106f6 0x1284544413d8262 0x89c115860088ab 0x2b8e1e285628c77))) (q (q (w 0x2c8618882d5065d 0x2d1e113822b02cd 0x202400980110f59 0x2e06203874696df) (w 0x46a5c9c2dd0c0d 0x87208dc029042e 0x130c5504b95849e 0x2dbe0068b6e972f)) (q (w 0x8825ccc251043d 0x87a28cc5190b16 0x6a41114b9d848a 0x10d44c94ba19436) (w 0x27ac11149938d5a 0x78410e4bbb8442 0x2f0e1288220977b 0xfe25e5c1950a3d)))) (q (q (q (w 0x26442394bcd8132 0x2ed45a74bcf8976 0x2dbe4048b6e969f 0x19e25dac08b0441) (w 0x145233cc22f0a52 0xb7c29485c911ce 0x2f460df81a891cf 0x8721d3c3a70aad)) (q (w 0x7ec2c84bd3832a 0x2f5e007810c97ab 0x1f7c49c80871701 0x2ca64768b289703) (w 0x2f6637787250a25 0x15525edc2730b39 0x1fd42434bdd8ab6 0x9cc15647f58906))) (q (q (w 0x2806500851697bf 0x2f860b78245135d 0x2f625f1c58b043d 0x2644eb4bd982fa) (w 0x2f9e4f8833097cb 0xcca4b1c2cb12c5 0x2f142434be992ca 0x2fb61bd8a7117d7)) (q (w 0x54a0b0c0cb02c1 0x2fc64dd8bef849e 0x2fce004802d1775 0x2e840d4816f03c1) (w 0x2e8402a8bf59776 0x27064e083f897ef 0xbb40a94bf994d2 0xd4c46784ab17f7))))) (q (q (q (q (w 0x163c0fc8012919f 0x93c173821f17fb 0x282443f842102a6 0x13b428b88bf0e42) (w 0x2dfc44184f51102 0x2f9443c83eb119e 0x28dc1b8835b02fa 0x64c48c89d706f2)) (q (w 0x2ba45fc48b0582 0xba40a980130486 0xd4c1e984ab05da 0x9445f83f70772) (w 0x3440c982bb090a 0x5745fb812f019e 0x2fe41bd837906e2 0x52448c89d710f2))) (q (q (w 0x54a012c87d17ca 0x26c42ea48bf8672 0x184446388bf0576 0x2fbc112887f0a92) (w 0xde405681a9146e 0x29a410f8a1b06b6 0x15c02a83fd1252 0x240078131153e)) (q (w 0x24644eb817d004a 0x2eea012cbe50292 0x945f7c22300aa 0xfe2012cbe50292) (w 0x29c45348bff9262 0x29ec4404a7186f6 0xce42a485d913ca 0x54c0938247049e)))) (q (q (q (w 0x201407588670f2e 0xdc41bc81cb0212 0x298c0568a6908fe 0x1f0c111822100b2) (w 0x945f989190202 0x220253dcbe513ae 0x19dc4b082ad04e6 0x53452882cb0666)) (q (w 0x17b4110822514f6 0x424402877501d6 0x29ee5f280251232 0xde451b8a611101) (w 0x16443e8a6906b6 0x19dc1998225043e 0xabc32d896111da 0x17b40a68a510596))) (q (q (w 0x424402877501d6 0x2fcc48c81010f86 0x5f45f289d7004a 0x25941974a6194f6) (w 0x25962f683150596 0xfe44dc89bb1681 0x87c5d0824f06f2 0x195c4a589f90396)) (q (w 0x53c44082730562 0x2fcc0758965103a 0x20143ba8be513ae 0x5f448c80250212) (w 0x29843cb812714f6 0x7a44ed402590ce 0x258e2f6896292cb 0x88a4fcc19d0579)))))) (q (q (q (q (q (w 0x29c2530c15f02ba 0x2fea538c099020e 0xf4c0e284ab015e 0xee44f582bb06a6) (w 0x7161b883eb17ea 0x4c47382e910e9 0x1dcc128824310e2 0xaec4bb8a5102a6)) (q (w 0x286c5d0821f02fa 0xd6c24581c50446 0x34451b8489090a 0x1efc56f812f019e) (w 0x2640a485ed00ae 0x21ac269885514e2 0x7164eb802509a2 0x87c056897702a5))) (q (q (w 0x108443843d39742 0x17b4528815311ce 0x29a448f835b14c6 0x1214245812f038a) (w 0x275c04c814901a2 0x13443b984d310aa 0x2ff421443eb804a 0x152c1f5814f05ce)) (q (w 0x8544678b7f10ea 0xafc15d819302fa 0x34424283d306e2 0x1efc0a4812f019e) (w 0x7145318a6906f2 0x21ac269885514e2 0x275c04c802509a2 0x714534837917ee)))) (q (q (q (w 0x2640a4886b14e2 0x134c268885513ae 0x175425543d3804a 0x54c12789bb0a92) (w 0xaec4d880ad117e 0x4c40078371117e 0x29a41bc8ba11436 0x21ac269885514e2)) (q (w 0x87c056802509a2 0x298c0a483d300aa 0xfae4eb8099038a 0x4c40078bf10889) (w 0x714531821f015a 0x2640a483d300aa 0x21541f5848513ae 0x71601284d309a2))) (q (q (w 0xfdc1bc80591741 0x162c2e943d387f2 0xbd4132829d07d7 0x2b419c81c105ee) (w 0x258c139887285ef 0x424401877301d6 0x134c2688855038a 0x1c9c50448cf804a)) (q (w 0x176443a82d30942 0x10a443885490776 0x534123824f0f2a 0x11fc17b88cf14a2) (w 0x77402c8a6906e2 0x1ef44348a371742 0x200c3b980eb1062 0x2b43a882250076))))) (q (q (q (q (w 0x42408087bf07a6 0x21544358a71038a 0x13444eb809909a6 0x26e45b142f7804a) (w 0xf4c056824f0852 0x29a41da80990212 0x4043df82f706f2 0x134c42a8a71038a)) (q (w 0x275c01284d110d6 0x233e1658be88e4f 0x88c0be872714a2 0xbdc1bc8a6900b2) (w 0x3ac04c85ed044a 0x1efc08488030ee6 0x215453881c50202 0x94268886b09a6))) (q (q (w 0x280415842f793ae 0x247c439827309da 0x1644378a6906b6 0xbdc110821f02fa) (w 0x42440180eb0132 0x29c40e281010f7e 0x134443584d310aa 0x68a012c9d7004a)) (q (w 0x68e28e8525037e 0x20120e2c1d50419 0x10843a942f7941e 0x1c9e117822d10fe) (w 0x1cc2473c4eb0ab1 0x24041844731812a 0x1dc408087649203 0x25de1bc852492c7)))) (q (q (q (w 0x68a4f5c2cb0ec9 0x28744374a0186f2 0x283e01284d10fd2 0x5c40de827f0575) (w 0x200c53dcb73034e 0xd6c48f8379141e 0x15c090846907f6 0x940a1897d09a2)) (q (w 0x1d440a78a50941f 0x21ca5f2c231045e 0x2072507c4d1141e 0x1fac456822f029e) (w 0x28744024be9804a 0x50c090888114f6 0x276a5f8c0250fd6 0x21f25f9c1890302))) (q (q (w 0x28dc1fd835b17e2 0x25f402b8a0f14b2 0x28dc50e8880941f 0x201443e80250fd6) (w 0xd6c0128a570242 0x21ca5f8c1430912 0x1fa44018a39143a 0x12241ad8bf109a2)) (q (w 0x33c0688a3714ae 0x4840128a0f15be 0x257c1e34a0f8286 0x167a507c143141e) (w 0xe8c1fa4a1d84e6 0x84403b81ce9473 0x129447f4adf841a 0x283c0a44bf188fe))))))) (q (q (q (q (q (q (w 0x2fee4da889697eb 0x1a4619e869106d5 0x8bc467407780ee 0x2ff61ea8428919f) (w 0x300640284d11005 0x167a601ca0f0ca6 0x18244414c0593be 0x2f9430d460997d2)) (q (w 0x15bc012860909a2 0x23ec22246098a12 0x193c56f461b88fa 0x14b4371826b04ea) (w 0x16943088517139a 0x2e7c241860b06b6 0x13b40c385090ade 0x15bc439861b04eb))) (q (q (w 0x20c443480eb0a12 0x20cc13a8880939b 0x273430884d109f6 0x40430d818701d6) (w 0x15bc47d8b4106b6 0x83213ac95f0a12 0x22ec13a46118c9e 0x13443a842759806)) (q (w 0xed413a461b8ea6 0x2fc447d8b9f06b2 0x257c284856f0c12 0x29440a7861b0462) (w 0x300c0758187119e 0x1dca13aca3b0bda 0x1fa2304c77509a2 0x9d43f4c7eb09a2)))) (q (q (q (w 0x41c4be80250c12 0x9cc15542758202 0x283c13a81489177 0x140c5c7888684eb) (w 0x8bc57a49cd8a02 0x41c27981a295bf 0x941bc8a0f0ca6 0x1fa257ac275146e)) (q (w 0x24c454e47e9804a 0xde452c83f915ea 0x9d613a89cd146e 0xde452c8bff1539) (w 0x21fc26888709263 0x2204268887295eb 0x2794268887497cb 0xfe449289f697d3))) (q (q (w 0xd641da83f6924b 0x24941bc83711256 0xd0c27c89da86e3 0xac41398be4924b) (w 0x61c28a86e30cbe 0x30041ad8379146e 0x3ac3f48a0f0ca6 0x285a4fbc52717ea)) (q (w 0x28dc187830709da 0x7540d185eb04e6 0x116c51d84f317ca 0x120c1d1858508ba) (w 0x944fb83fb07f2 0x1fa450786531802 0x41c080897d06e2 0x257c13a8af517ea))))) (q (q (q (q (w 0xb4c2ec8be893ef 0x13444414a178582 0x13b45f24be990ea 0xfec1d1855897e3) (w 0x13b428b835b03aa 0x13cc5f28b8f146e 0x23b45098a3b0fd2 0x148a5ffc2af0cb6)) (q (w 0x5f40c38a3706f2 0x3ac5ff8c038fd2 0x300430489f7142e 0x27de507865317ea) (w 0x7544fd809d0419 0x19744ab8625023e 0x1fa40c382af0cb6 0x2fa4169848b01d6))) (q (q (w 0x18244af8371094a 0x28ec50786531802 0x186c083810112fa 0x27dc23f83f90842) (w 0x27613a8af517ea 0xabc2e485271805 0x1bd4377865f11a6 0x280427581d50ab2)) (q (w 0xe8c51d809d146e 0x11fc5f483fb05a6 0xdc44fb84a50916 0x30044af80250bda) (w 0x2bd43f48a0f0ca6 0x25f430480eb04ea 0x2765fa81070202 0x47e1d08399090d)))) (q (q (q (w 0x84213aca230db5 0x2744eb437180f6 0x12140158a4c813b 0xa45b946258912) (w 0x122c5ac497d94f6 0x2944537867893ef 0xac29245ed8bda 0x122c2f64a0f8052)) (q (w 0x51c21f84850c12 0x17b604e89550fd2 0x229a304c9550139 0xbb45704955882e) (w 0x9452b82bd01a6 0x2744eb8095028e 0x29544fd4a178c12 0x285c0a94a4d830e))) (q (q (w 0xfcc1ad8a4d1802 0x1c41ac83cf07aa 0x257c04e89d70112 0x121252aca370fd2) (w 0x2952537c43f08c2 0x1824537895f1666 0x2eca52ac09d028e 0x2954537c34d1252)) (q (w 0x75404e814713ae 0x282252aca3b0fd2 0x156c57a85550dd6 0xcd42a585eb0b26) (w 0x28dc45f815305d6 0x1bae5f4848b0582 0x2bd40e081c70b25 0x1bac0a685ed05fa)))))) (q (q (q (q (q (w 0x2dfc1ac8be91422 0x29bc51d895f0112 0x34c242827b07de 0x944eb809514ae) (w 0x293460082bd0c12 0x1c43f48a3706b6 0x4a2f6c09d028e 0x12ac0a982ef00d2)) (q (w 0x12142f68353142e 0xaf413d80c501a6 0xd6c5268c0114ae 0x2240a28071004a) (w 0x1fa44af8609012a 0x51c4eb8a6f146e 0x9cc53245ed813a 0x34c52b8c0113f6))) (q (q (w 0x2f942f684890856 0x51c038802514aa 0x182404e89d7012a 0x28ec3f481d5146e) (w 0x17b651d8a3717e2 0x2bd420c85730b21 0x15ce3f482250462 0x15cc57a89b706b1)) (q (w 0x1fa44af82250462 0x11644eb80890c36 0x2740a384870912 0x182627985248ae7) (w 0x17b64eb85ed06f2 0x15ce4eb83790ae5 0xa940d184eb1419 0x2f942158379004a)))) (q (q (q (w 0x51c4eb8095153a 0x15cc108864713be 0x1c43f485ed02fa 0x29bc2554573813a) (w 0xb044ac8a5105da 0x34c2b98c010576 0x1c454e8bc908b2 0x23c2f6815d02fa)) (q (w 0x186c3f48147012a 0x12ae04e89d70112 0x5f428b84ed1475 0x12241ad8be5146e) (w 0x12ac0d58a5701a6 0x23c2f6815d004a 0x2744eb8147012a 0x8c42c98af48ae7))) (q (q (w 0x15cc371864f0422 0x6ec069848907de 0x6ac0d38a57037e 0x943f4861b0956) (w 0x5740be808900e2 0x275c04a808f0bda 0x24da012c09d028e 0x2f5a04ec10501fe)) (q (w 0x2740a441ab8012 0xc1c0be87dc813b 0x193c30784ab841a 0xae408281608ae7) (w 0x61c43d45ed857a 0xdd61ba8a2a8c37 0x147a375c14d0f2d 0x5f410647dd8a76))))) (q (q (q (q (w 0x22fe20e83848fd3 0x246221bc3fd086d 0x3d43b94025804a 0x24de27685549233) (w 0x257e437895983aa 0x147a4ebc3cf0771 0x4cc0a449fb89e6 0xe641c24a0981d6)) (q (w 0x28ae1028010942f 0x276a51bc3970709 0x167202ec05d00be 0x15142c6405f89da) (w 0x17e4117890693b7 0x28ee1b183e6920f 0x84a526c4090b05 0x10145db4a518c96))) (q (q (w 0x186c4024a558bee 0x27b64f680b68c37 0x235a532c40507c9 0x28cc2f748d78bee) (w 0x1d7412688289467 0x4400686c694df 0x9040064af59126 0x9043a14b59848e)) (q (w 0x16444074bb3848e 0x57c0ae821c976f 0x2c4a5ebc011001a 0x2c4e10f821d009e) (w 0x2f5a5f2c4351541 0x4c4a74bd78026 0x2fa6410800d0022 0x5b25f8c3ab1035)))) (q (q (q (w 0xe025fac08d0126 0xd8c40c4bff96ba 0x6f410e4c019046 0x8ec0b34c038382) (w 0x159c5f0423b8d16 0x101c20b884e97c3 0x18940ce809a980f 0x1e9425087609813)) (q (w 0x21d425087729817 0x303e5318a4e981b 0xf8a608c11f0a95 0xeac1f24c138756) (w 0x305e0498148982b 0x3260cc1091301 0x54a60dc2f105e6 0x26c0a44c1d8282))) (q (q (w 0x2b82610c161183f 0x2b861a68353088a 0x1a5a611c461099d 0x13b440546af8d5e) (w 0xd442818ad4984b 0x67c1104c278a02 0xb41104c29941e 0xe8456e4c2b804e)) (q (w 0x109a616c5d50bae 0x10142734c2f86a6 0x88402881e09863 0x7040de816f1806) (w 0x30ce294857c9807 0x25ac1f14c35845e 0x17ec5444c3788e6 0x2ec261dc0251873)))))))) (q (q (q (q (q (q (q (w 0xa642ea4bb18a8e 0x12e261ec5b10bd6 0x10941ac4c3f8756 0x234611288d0884b) (w 0x11145a0800b0705 0x71c1d0854c9883 0x7542aa4c438ba2 0x311e2a1851e988b)) (q (w 0x2b0c1c283cf1245 0x2ccc19285ea879f 0x312e17682b89893 0x31362fd82cb13b9) (w 0x23be27688ef0e6d 0x1fd23d3c4350f4d 0x1532627c0090062 0x5742f64c51873e))) (q (q (w 0x2426248890898a7 0x24243c184931105 0x23d647a885698ab 0x152262bc0d304fd) (w 0x21925f1c39f17c6 0x210262ccc5511ea 0xae262dc76f0926 0xe6455e4c5d852e)) (q (w 0x124c3be4c5f8906 0x124c4404c6190fa 0xc7c19d4c638f02 0x14410e4c658482) (w 0xae4065827e98cf 0x2441e94c69857a 0x319e633822087a7 0x10d434b87110b45)))) (q (q (q (w 0x70c0df82208e23 0x285c5f183f898d7 0xd341dc88bc98db 0x44009870498df) (w 0xbcc178888b1836 0x120c1cc85d89837 0x122c2ec8c5898e3 0x140c25485d298e7)) (q (w 0xd461a8850706ae 0x31d612d825516dd 0x31de40784050ffd 0x1c5a4a0c3151281) (w 0x134036471783fe 0x2b762818adc80db 0x1d0a47ac90911e9 0x10744ed47438026))) (q (q (w 0x1a5e26b86969213 0x1caa5f0c17717c1 0xe745b1472b89b2 0x148626c852096c7) (w 0x295246fc39d11bd 0x194c04e4a5589aa 0x24960ad8924813b 0x30d2618c5f71861)) (q (w 0x17ec1974c358be2 0x31c62538c7098f3 0x10f2558c4d31561 0xd5c47d443d8682) (w 0x2dd60058b7491f7 0x13821d9c33f0765 0x241e944e189b2 0x30b64da8c2c87a7))))) (q (q (q (q (w 0x23ca624c1771891 0x136437848f38be2 0x2a6e0bb8a9a8de3 0x1fc25e7c4d7179d) (w 0x5545f947f18bee 0x14be27d852e97e7 0x302261bc4db186d 0x136c5844c098052)) (q (w 0x2bae2fa8aea9613 0xd22341c5f50d05 0x134c397434989a2 0x1ab626b86ac8e5f) (w 0x29925cfc4a7173d 0x13546184a6589aa 0x2ac62fd8ab09863 0x1f1a56fc5f915bd))) (q (q (w 0x135c4c947c789b2 0x2cf61278b3c9327 0x1e9a5fcc09917f1 0x136c58f44d789ae) (w 0x233e2fc88ce8f4f 0x31b233cc5f90cf1 0x17c420f4b1f9436 0x2ce09380b2883f)) (q (w 0x15b2636c3151195 0x1ec1f34c7b83f2 0x134e2698363080e 0x5a263ec19b16e5) (w 0x49c5f24c7f83e6 0x13b42894be58986 0x2bf60048afc9903 0x146c5e84c838292)))) (q (q (q (w 0x24f42724c858062 0x3226011818c990f 0xb9c645c31d0675 0x1e42647cbd7191b) (w 0x782648c73f080e 0x325602c8c9383f2 0x324e10e8c671925 0x2f5a64bc2e70675)) (q (w 0x145264cc2eb05ce 0x3fc5454c9b86c6 0x1c40be82209517 0x298c45f8a68993b) (w 0xbac1738af8917f 0x327e067827e94d3 0x31a413f800b034d 0x140c282858e9943))) (q (q (w 0x32962f2858e9947 0x121a653c3ef0a49 0x64c4d74ca98706 0x9c15e4cab833a) (w 0x32be0ce8c2c995b 0x52415d8297193d 0x32c66378384993f 0x1642ff4cb397f2)) (q (w 0x32de65782bc996b 0x1532589c0551625 0x4a2a6c51f16ba 0x130c3a84cb99516) (w 0x32f604583f89977 0x2920c6c63f0319 0x2d6c29b407980f2 0x32fe29d85d496b7)))))) (q (q (q (q (q (w 0x3306084897d0ca5 0xada661c09506e9 0x66c0ae4cc584f6 0x4145304cc78bda) (w 0x10244224cc981fe 0x58415c4ccb8ea6 0x333e13d82b8999b 0x33462ea82970575)) (q (w 0x334e44e85291155 0x4466ac01314c1 0x2d66120824716b2 0x3400880130dfd) (w 0x149266cc89719af 0x3fc5af4bff97fe 0x331c664898516bf 0x3fc0a44cc78132))) (q (q (w 0x219c34b885699b7 0x12ea66fc88119bb 0x26ec2544ce18756 0x33961d5855899c7) (w 0x1212673c13102a5 0x22c0574ce988ba 0x88427a83f8815f 0x28a612d8a2899d7)) (q (w 0x31a2676c4350b35 0x1ac1024cef837e 0x44009816280d7 0x1532678c501001a) (w 0x4c0ae4cf3833a 0x214267bc01119eb 0xa8a67cc75d0812 0x91c19d4cfb81ca)))) (q (q (q (w 0x13b45644cfd85e6 0x340629485c499ff 0x1a5a681cba50d19 0x11842eb4495892a) (w 0xa46564d058b5e 0x636318818c995b 0xaea683c1c30a99 0x67415c4d098206)) (q (w 0x14402c83f69a17 0x1ce639c86969a1b 0x175a687c10913f1 0x41c4b14d1185ea) (w 0x264675496388d2 0x44009876499d7 0x344e3bc800d0ef2 0x4c008800d0e09))) (q (q (w 0x340af4d159116 0x343db4d178026 0x1ede42480130022 0x346642581870ffd) (w 0x61c28982751889 0xc344f3851284eb 0x7543d68273030e 0x1aa463484ed024e)) (q (w 0x1b1c36987050f7e 0x21423d4c16d0f52 0x22041f984e3080e 0x1454276835b0eba) (w 0xc3268dc0250a26 0x22740ea8273024e 0x1c9449e8d1b0f3a 0x191c324864d1296))))) (q (q (q (q (w 0x230c2894d1b838a 0x204440584ed038a 0xc645f94d1b9a36 0x18bc48d813f00e6) (w 0x6040c4805d0c9e 0x104c348413f82aa 0x144421a84310756 0x1b8c4e784b909c6)) (q (w 0x62409f86c30da2 0x1d1c405812709da 0x1e2c40887fd100e 0x212a09fc025100a) (w 0x246c038807b07ee 0x49c186866d12ae 0x227444281cf04e6 0x5fc3ce88370eae))) (q (q (w 0x346c09f8187030a 0x61c4628512827f 0x21b440184ed03aa 0xeca09fc13f10e6) (w 0x74c21884070826 0xc344e784b909c6 0x19344a5898f127a 0x21320e7c1270c8e)) (q (w 0x844038807b07ee 0x21bc1398187039e 0x2224406887d1146 0x4fc3cf87591132) (w 0x33ec006413f804a 0x6960d287a90502 0x2c40098283027d 0x9405b848b034a)))) (q (q (q (w 0x4c34a8cce827f 0x292c2f641a58016 0x1a543d441cf995a 0x4fc0d28133039e) (w 0x162c29384bd044a 0xeec5998a5d0a76 0x2fec2ea854506b2 0x97c12a8d050b6e)) (q (w 0xcec2f585d71582 0x424254413f930e 0xa0467d41a594f6 0x240078011034a) (w 0x151429d8b33027e 0x34145fd85d50bae 0xcec12a85b70bd6 0x175209fc9871582))) (q (q (w 0x4fe19d813f0b0e 0x13b4622870d0b39 0x73e15c8c74834b 0x2dc20d2c2730349) (w 0x1c2c106462f8a76 0x13b40c386e38b3a 0xa94139862f0d52 0x5746788225039e)) (q (w 0x345412a8af903aa 0x4c008800d15ea 0x169428385b10e86 0x9545608987027e) (w 0x149c5b6413f8676 0x23b44df85130b3a 0x19b433584ed030e 0x75431783070d52))))))) (q (q (q (q (q (q (w 0x73e13982a5040e 0x34540e78b9515f1 0x33c457a815f061e 0x4c008800d02ba) (w 0xc7418f85b717f6 0xae45b741cf827e 0x4c006815d039e 0x16dc5fd80110e86)) (q (w 0x73e09f831d063e 0x151c2ea85e91529 0x21b209fc1cf027e 0xeac43341cf89da) (w 0xce42c745e9908a 0x2f5c13a87ec8e17 0x149c1768b6f0ab6 0x13b42e885cd0b0e))) (q (q (w 0x34363853b0d52 0x345428280110026 0x4fc17982f10ace 0x311451282aa84eb) (w 0x2854186470d830e 0x2f5c58581d5188a 0x2ccc3df86d3024e 0x1aa4276827304ea)) (q (w 0x156c2c385450a76 0x1b1c68a82ed16de 0x14140088013001a 0x4fc17882f30ace) (w 0x2be459e821c84eb 0x44006815f02ba 0xbc428285670026 0x57613a813f05e6)))) (q (q (q (w 0x1c3613984ed0e19 0x5741038b710d52 0x3468a86c704ea 0x2dbc67880110026) (w 0xb04282855b0ace 0x4fc17982ed05e2 0xf042278b1682bb 0x16741c681b70a72)) (q (w 0x144c28b85590b46 0x13b40ea870d041a 0x196c50988ed12ae 0x9cc155865713be) (w 0x2bd460d8275830e 0x1a3c33a86a90f53 0x2dbc16085b70ade 0x4fc17882f305da))) (q (q (w 0x16dc2b787a88d1f 0xbcc1768b6f0582 0x20d4443813f05e2 0xbc4347800d09ee) (w 0x221a347c13f05e6 0x4427b88350f52 0xb042db856f0d1e 0xbc417982ed16de)) (q (w 0x9d468a468f827e 0x13dc41a88871126 0x16dc2b7868f0026 0xbcc1788b6f0582) (w 0x81c317813f05da 0xbc41798cf105da 0x328c5eb468f827e 0xbc43478af9049e))))) (q (q (q (q (w 0x109a347c13f05e6 0x6a411080ab0132 0x6a463347a98016 0x1cbc3cb47ed82d6) (w 0x1aec32e81270d66 0x1aee07a843517be 0x23160be81cb0439 0x30ac6248133182d)) (q (w 0x1ea45a587ed0012 0x14ec2f580b707aa 0x163c5a585910b9a 0x9409f82f305da) (w 0x574347831f04aa 0x1ae0f1806a8f53 0x2174417885904e9 0x1ddc13a41e390be))) (q (q (w 0x1fb63b6877d0ef6 0x20c4434827510d9 0x78c3f686bb10de 0x1aee0c389d083c7) (w 0x158a3f6c811113a 0x15541d4849f1632 0x24f451184b909c6 0x144437086db0d82)) (q (w 0x20143b484ed024e 0x200c3fe88070f16 0x274601286bb101a 0x49c15689890619) (w 0x202c436879d04e6 0xd6c3f6c7ed13a2 0x754242848301d6 0x202c44e889903c6)))) (q (q (q (w 0x26260ea880c83c7 0x2aca35dc7ed0d76 0x1fb61fd848314da 0xe1435d80eb0909) (w 0x3c04787ed06b6 0x794213806b0012 0x11241fe84bd040e 0x53c1ea84cf08b6)) (q (w 0x133c224845b03c6 0x17441fe83d51892 0x2d2c2c885270a76 0x15bc25e85df0b1e) (w 0x4fc17682c10b6e 0x1a3c18f825503ca 0x163a0f1c7a902ba 0xc7c0f185eb0b9a))) (q (q (w 0x4fc0ae868f04aa 0x5762f986dc827f 0x78e4098275113d 0x225466b82e716e2) (w 0x15bc455883f114a 0x2672267c2c109e6 0x943868c451332 0x17cc22a468f89da)) (q (w 0x23244d38a888d77 0x1e023d4c02510f6 0x1aee01288810d76 0x44009800d0f85) (w 0x26762f988e48fdb 0x3468987c30942 0x274601280110026 0x21f4440868f10f5)))))) (q (q (q (q (q (w 0x1e0438687688d1f 0x23242508a158efa 0xb9c5b8868f133a 0xb0427984cf13a2) (w 0x204a267c025016e 0x20fc452889504ea 0x232450a84a11156 0x229444a81e293a3)) (q (w 0x27444ce88ab107e 0xbac0de851f0d1e 0x13cc2b780b7099e 0x1e920f1c0250582) (w 0x138c26184cf829a 0x9cc155865d127a 0x267445588751026 0x17ba4e8c0250582))) (q (q (w 0x1e043b488bb0cbe 0x214a50ac5f30942 0x14745c7835b1826 0x289462781a8944b) (w 0x204c45d865b0d3e 0x28544558875114a 0x13cc4e8848b18b2 0x27460be80250582)) (q (w 0xd6c42285e907c5 0x6a41f1c51d171e 0x942458c59189e 0xf8e01283e2942b) (w 0x2401481e1043d 0xd6c3568856944b 0x28940d4851d07c6 0x197434f86b3142a)))) (q (q (q (w 0x219c40288bb0cb6 0x5f44e8887d1102 0x78c64c8c031926 0x156c28282c109e6) (w 0xf8e51281a883c7 0x27464068c150ffd 0xce42c983fd03c5 0x78e09f870b0ace)) (q (w 0x1aa2385c8790fd9 0x221c0088013001a 0x83446088ba8fdb 0x21f443d81d5030e) (w 0x2da4460c881100a 0x329419d468f8d1e 0x16fc2894a1583c6 0x19244ab87250e6e))) (q (q (w 0x13b40c3868f041a 0x2204402802510f6 0x2dc443e81d51106 0x9405b84f3040e) (w 0x22ec2dd85128b7f 0x277c4a287250b3a 0x61c10686470c92 0x21b40ea827309da)) (q (w 0x21bc439880310ea 0x292e0098af48d1f 0x250e107894307c9 0x96c112813f0b7d) (w 0x215a2dfca15049e 0xaec0758109092a 0x252c4b3830d04ce 0x215a536c6470c92))))) (q (q (q (w 0x4242768c730e22 0xaf4133887b01d6 0x8340be82b90a3e 0x1e5c3ba812714da) (w 0x220c3f581d5029a 0x94440886710fa 0x78c279813f0b7e 0x16fe50a824f044a)) (q (w 0x31cc42886971081 0x3ac08281090bfe 0xe8c1d5851f057a 0x83425c807102fa) (w 0x255c35986c11236 0x754012866d0cde 0x17cc23b88648e23 0x19344b3893d09ca))) (q (w 0x31cc106835b0c92 0x3ac084817d0a3a 0x99c15d82b9158e 0x7540128711061a) (w 0xe23 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,95),(26,4828247463051697865716831886419456869456289802),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(52,923333041904107668),(53,4787153802823830214726680507973770),(54,111611974123661),(59,16617094442534865912609816581914107919),(60,82209907568657337390530567),(78,824243403734728790),(87,62871780364736984255660168),(89,58654781710055101314142536609743257629),(91,11677712430),(108,92918531571846),(109,136905573728361),(110,1116992769656299574),(111,1121523315976560841),(121,941322697374941272),(139,25942769225122153660684405521167855167062856146970),(141,100067437764751),(143,128107534688406),(158,819741454247182390),(159,16712081601),(174,544988887534764112),(175,94018043199622),(176,98416425255046),(177,124804368777350),(179,14905419600110310195234),(180,2028448957264014187371642338213922),(181,95117554827398),(182,99515601338502),(189,194621209362531),(198,2028374673607142817089751238328326),(199,10847144907794660253702),(200,10847144912192706764806),(209,8523413684433464967302),(210,35063092006408789804113967),(211,1035923583082487942),(212,1035927981128999046),(213,117659959222411),(226,1360145914559586342),(231,1035891143395270746),(235,113643749955256794804297784),(237,2150183021712667094620374800023562),(239,11678351531),(240,11544125578),(241,132506721984697),(247,9150404751430072582169),(285,153824246902122092289668271055942927532049),(287,2271877479334687806636249575604240),(314,19940752691209069401735408180477222959),(316,282280554205729115229634494482),(318,12215287987),(319,12081062034),(320,12215279762),(324,112443752355270242096283730),(326,96768768458795),(336,61479228978961233119319965065135325250),(379,100062001111097),(381,136351858475181),(420,1427404240209083502869363181046295735891935266),(421,14794739153262386675778),(424,16711983318),(430,1067478470241165512),(437,12027664488512367419398),(438,6937391252185562137352696987500616),(439,12027736550504451858438),(440,11142189231282564939793),(442,1085481323139809415),(446,727942899128487870845396770822),(461,1121528813870252208),(466,2028466290842674116885172300431366),(467,13355929156954645700650),(470,127007620407462),(473,262473514573395310948597170186),(475,130305953980554),(479,1630361895557636173),(483,8412683685340961161351),(487,69521389052606440527167622),(489,7933036814229268979851),(492,72846340947973834312122568),(497,69519950035413761051132071),(501,9187577559522083479729),(525,1026937277300465809),(527,500915750973232424705161973518060919259202),(530,8892357580805304320145),(534,2028466291749516060052333485178886),(539,132502963167313),(541,12470404365078758055954),(542,282280555275775397087943393298),(554,4722911471757179977753),(586,103367622207080622914215958),(597,777517625359825727984834568234),(612,247616118703174372530829410332),(615,136352394838044),(617,100949106403997718168330257),(619,34760011924705551143452694),(624,38689869442725882091987023),(631,194620672491619),(632,194621209395299),(633,227),(634,136355079839911),(652,72846377854976078946623630),(656,103367400792108542938767439),(663,2454431560583041301546289728946210),(664,13208413748962376736809),(666,13282160193960348811304),(667,13282196222757367775272),(668,13282196226605859799080),(676,1080992019110232232),(677,1117020816129196200),(678,9150666051479267508390),(688,3514641),(689,1639371844329504812),(694,131957301805228),(697,130873009199294453656182826),(715,1121523315976626377),(725,1675403390463148084),(726,1675405039931916340),(730,136355885252788),(735,132506721984608),(736,911162559004888571988586995760),(739,131957301878956),(749,1121528813870399686),(756,113256879095883),(758,101167352037514),(759,28992077918),(766,14351864145614343323654),(767,8486466158039661658246),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,15503769766),(773,75264635363109006095352008),(774,2810167),(775,3547451),(776,1950085030084952102),(777,3350799),(778,3481873),(779,11142297321521979711530),(780,3547409),(781,1035927976296177703),(782,3186967),(784,3318039),(786,8486470663288824971407),(787,316949224232501754411876884536),(788,3186971),(789,3416349),(790,3514653),(791,75264524642109965081100456),(792,14499591230488700059682),(793,316946806048821131826755403793),(794,14794739135668052885538),(795,14499591248083033849922),(796,3187043),(797,117269494144196338226946082),(798,3186983),(800,3350823),(801,1121502422705299632),(802,3383599),(805,20335034462),(807,3547439),(808,972895730972352647),(809,118209782169742),(810,136904768684245),(812,616566683083154481839636349067),(815,3547447),(816,614054529363309102598229131288),(818,3350841),(819,3383611),(820,576512433376870426),(824,66526493745207),(826,80273610948675),(828,36574175471422335386845231),(831,3547457),(832,3187015),(833,931027632500442595834974445593),(834,3252597),(835,14647165200672710262850),(836,3318099),(837,14942313105852063088706),(838,15052993570294320398402),(839,9150620988535831134255),(840,247614002861602096447494873094),(841,13208765036330985783399),(842,9187564044322335940742),(843,12618090910408166268950),(844,3023183),(846,2941263),(847,3481935),(848,3514703),(850,3187027),(852,1035908187906162790),(853,3383639),(854,12618090910408166268998),(855,2596433184796368979650289248952342),(857,3514711),(860,3383643),(861,8121106524),(862,3039579),(864,3514715),(866,916177787583101432530488442964),(867,80273610948722),(870,38690090848697360352739384),(871,1080944184179867760),(873,702641815480746012),(876,1914089222441615402),(878,576514084926357584),(879,74962256293719262833090758),(881,287236849347309189185243791398),(885,12952797212),(886,2973999),(888,32342381650910976496230442),(895,1116972981198831736),(897,3481969),(898,80273610948714),(899,38689205292379186219532358),(901,98967590600800),(902,34760602292582298771972143),(904,185596826195704712699779223282883875301499851715764250),(907,15906513073),(911,64685206127272410331078795),(913,316949224343182218854134317112),(914,3449191),(915,7711671320714378879023),(916,114363101438023),(917,100949254004974105169363023),(918,2842959),(919,12618009843415447429145),(920,127007553347719),(921,27918336094),(922,28186771550),(923,28455207006),(924,38689869402193485445652502),(925,824256598411174023),(929,1026919683100868776),(930,1121523865061171369),(946,80273610948632),(947,13761568335255637671942),(963,1441222253865271325),(964,9187582063123053093072),(979,284758853980834210783664201807),(980,136354877718620),(982,819735405792378934),(984,968379483135492160),(985,4722789871818260430877),(987,927840490828922958),(989,963869287847886934),(991,80273610948698),(993,80273610948704),(995,4722848418613416312911),(996,7822338331537795268742),(998,1085489020191482032),(1000,1035943925054292115),(1002,21542994014),(1004,74962293182703809416765640),(1006,1121528813870399654),(1012,1360178899908419626),(1014,1035926881885814886),(1015,106115490054193),(1016,34156139337734042256015377),(1017,136354006196424),(1018,972895730300936330),(1110,783705507583754289),(1111,1639370194860736556),(1112,864786795631353905),(1113,75264192600716640590938286),(1114,196819561537603),(1115,196819561537571),(1116,125359158403281),(1117,1396179110161997862),(1118,113813011112078),(1119,72846267097939447437975686),(1120,8486321981818891796527),(1121,2941231),(1122,96768767647783),(1123,1117019159009239136),(1124,136354877718617),(1125,576512433712496688),(1126,136355548889177),(1127,34154552728566677006131222),(1128,1950155954020950072),(1129,3449209),(1130,38690090862208707044245552),(1131,13577312604388730871887),(1132,13872496542763753201752),(1133,27717009502),(1134,11474451341127078051896),(1135,14564319433),(1136,4722911482202540408888),(1137,23690477662),(1138,576514084926324816),(1139,1630427866859126826),(1140,2892091),(1141,8855473062466563088465),(1142,3481959),(1143,38689869460746878073749542),(1144,4722911475605470642232),(1145,4464634545523806421080),(1146,14362288217),(1147,100615380738099),(1148,74962256293719262832951494),(1149,1121528264047395029),(1150,1026940026280878283),(1151,8412692695292820635790),(1152,2213861520664204460058),(1153,4722875446808451612720),(1154,269902968788123804504984715298),(1155,34156139369243293977493518),(1156,1121528814205788361),(1157,11806492730053185962031),(1158,1080949679992873053),(1159,28723642462),(1160,1080949679992610877),(1161,114363101986887),(1162,12987016787982040104977),(1163,113811266068646),(1164,49483862171671),(1165,1360145914559586318),(1166,1020099166546597750554042572848),(1167,932354531118497878),(1168,11437526296992653131814),(1169,114363102494918),(1170,29922832695026112912244742),(1171,132506722082992),(1172,118211527385238),(1173,72846267160992591470190726),(1174,2629947),(1175,1121528814205984944),(1176,8523422700980246069390),(1177,1044962122311065775),(1178,559606930624056423382736355374),(1179,13355960682703672369194),(1180,819733752497750062),(1181,6715272446999947296814),(1182,3514721),(1183,29319919527920163474604080),(1184,316941969976585266139603795997),(1185,232756908816962640674497576974),(1186,3449143),(1187,2892123),(1188,2842939),(1189,3416379),(1190,12885958746),(1191,864771402066083904),(1192,1040449725382910154),(1193,78621121822766),(1194,1080926589241925649),(1195,3481903),(1196,13355960682703672369199),(1197,657604169670852686),(1198,78621524475950),(1199,13355960682703403827247),(1200,3383607),(1201,118207634554904),(1202,16616688737389691836617105506075492358),(1203,3449175),(1204,113809789468811),(1205,2810191),(1206,9150548936445525671993),(1207,1040432131183337622),(1208,1117010367546597430),(1209,2892119),(1210,1116998272918749241),(1211,1040455773166624934),(1212,113811266068650),(1213,14315123807345938333762),(1214,8486326528305781686415),(1215,864771402401169472),(1216,824241204979908742),(1217,96217603424395),(1218,113811198787734),(1219,1085473625686343855),(1220,100059182391339),(1221,3383631),(1222,2892111),(1223,3416411),(1224,2842967),(1225,34760011924706101771681818),(1226,16644055153),(1227,16644571265),(1228,136351656714294),(1229,1040432130981970062),(1230,544988887534731344),(1231,126450683011155),(1232,85769557909565),(1233,13208413754460270542886),(1234,63228831621216),(1235,136354877939814),(1236,596757225119620152176533700742),(1237,13872496542762679066649),(1238,972895731307430035),(1239,74962293209726508034556072),(1240,16443138194),(1241,16644964481),(1242,16711983288),(1243,132505715417264),(1244,8855414550312466382990),(1245,131955691233424),(1246,11806492703664302841873),(1247,3449203),(1248,932356736584630410),(1249,113812742193290),(1250,132506721845357),(1251,7084382987553988771984),(1252,1035927975893524519),(1253,100616455241779),(1254,125908511481958),(1255,12765570287955625000989),(1256,827006212637382408263510179854),(1257,113812742193233),(1258,1855553419583389752),(1259,14832722058),(1260,117658213859355),(1261,1121528814205796553),(1262,576512433712463920),(1263,3416435),(1264,1360145914492403726),(1265,66526896463929),(1266,136345884762167),(1267,2941243),(1268,936862532081139847),(1269,5387070839943407804471),(1270,93698170950993854387904562),(1271,136343804387383),(1272,176475643133978),(1273,1116988373153439787),(1274,1400676665629884486),(1275,118207567044679),(1276,1040432681274695830),(1277,15571148966),(1278,10335928343),(1279,13208332681418425950255),(1280,69823804979453883109982342),(1281,172634801668122),(1282,11806492734451232464944),(1283,111225898279992692725637137),(1284,702641815749214231),(1285,963836846482595895),(1286,1666395090623021111),(1287,127008760782983),(1288,136355885293748),(1289,3481963),(1290,132506721984688),(1291,1049465171377447046),(1292,103915594293390),(1293,96218677321870),(1294,1666395641519685687),(1295,1414193508939915290),(1296,1630362445917274159),(1297,3416427),(1298,792729753228730503),(1299,1085482423054499996),(1300,1085473625686335657),(1301,4787213223945863495938016134922379),(1302,1117010361103884343),(1303,35063092006408789468790858),(1304,1670894292203814954),(1305,576512433376870442),(1306,132506722107441),(1307,1035947225669755014),(1308,936862535235256395),(1309,100949106390486919353589774),(1310,6775131975356348764950071230414920),(1311,972895730904776839),(1312,1080959577744744497),(1313,1080943079768596527),(1314,1396207697464320022),(1315,136905573990505),(1316,9150449786876590481433),(1317,1026919682631073906),(1318,111225898279992691517685777),(1319,8486470663288824971398),(1320,4722789847075960176654),(1321,936862535235461255),(1322,4169450606599229603919),(1323,8486326530506415587462),(1324,1040449725315760270),(1325,118211594215559),(1326,1026942225639629000),(1327,8412710711340798976150),(1328,788210208669253766),(1329,114363102478511),(1330,12322934001327489499150),(1331,118211594494102),(1332,7121276478999942758446),(1333,74962293209726508034818248),(1334,50348242756843389221265754395991293977),(1335,797233348962942992),(1336,1026938926433427591),(1337,16624574910307145563291670),(1338,1116998273120764077),(1339,1026942225236975816),(1340,1035933475129811008),(1341,8486326528305781686406),(1342,136904768684149),(1343,136903694680169),(1344,136903694032953),(1345,963886330949066886),(1346,977398780709625990),(1347,136905573990569),(1348,576514084926357592),(1349,101167352160403),(1350,4722789871818260496410),(1351,123616539322239865447612450),(1352,916185041101089603360561643547),(1353,73752592532275843088703636),(1354,1085497268139204777),(1355,38689205292383034577305622),(1356,69823878608786598065922194),(1357,8892375597952793968813),(1358,1040449725517127830),(1359,114363102093451),(1360,38689205310399632647012378),(1361,287236849347507371761057022026),(1362,1544765462205054998),(1363,1085494518957400233),(1364,106390194929471083827028041),(1365,1035925232752582790),(1366,114363101986891),(1367,9187577559523492823249),(1368,29319661219450040407744537),(1370,576512432705716250),(1371,4722789852024635015190),(1372,38690090763120168722120729),(1373,132506990485703),(1374,8486475169637500305608),(1375,114363102478471),(1377,8486466158589753508040),(1378,1121523865061089449),(1379,8486331036855090659496),(1380,13208413754460270772294),(1381,824256049930616982),(1382,950360688727310483),(1383,1121523315976634537),(1384,1044962122311065769),(1385,1121523315976364201),(1386,8560329705974331457736),(1387,1040455772629418119),(1388,576512433376804890),(1389,1121530463808970968),(1390,1080992019110232231),(1391,11806425149669825175577),(1392,1117010918846414994),(1393,1639371844329545772),(1394,136903694680245),(1395,4462635249165255837419295248351370),(1396,106114683740217),(1397,72846488431799447537066040),(1398,100949475365906288218857546),(1399,1040450275608510671),(1400,1121528814205984976),(1401,827009236169686802115452338255),(1403,1121530462130938039),(1404,810743601982406702),(1405,118761685827767),(1406,10470252679),(1407,114363102478481),(1408,1878060425422848074),(1409,828762948696940713),(1410,100949106390483070995275783),(1411,119311374590152),(1412,2170475350252355925755882562535503),(1414,69521130771167260804972683),(1415,8486466158589753524424),(1416,16616688715104353167133541411229655046),(1417,792729752087707787),(1418,1666466560019808338),(1421,2271889873848535090615370251567138),(1422,2974039),(1423,576949579437753854169768378502),(1424,1441222253865246745),(1425,118761685434451),(1426,1121523865061171383),(1427,1035944476689227950),(1428,128457260727661745998151750),(1429,941365585509941441),(1430,14564376781),(1431,127558852821031),(1432,136354006204615),(1433,125359158263965),(1434,1666456664415027250),(1435,16644776141),(1436,13466573562360965169186),(1437,136904768422069),(1439,122105197364106410166902818),(1440,118761685942470),(1441,1085494518957547718),(1442,2974031),(1443,122105197422654854925770786),(1444,15571148998),(1445,132506990485680),(1446,1085495067505336465),(1447,511805949951477851509452113648690531991618),(1448,12322848430735546228806),(1449,67963555842068352477073370509482319890),(1450,1000292125438272184708288053282),(1451,1002761658545695085601533558850),(1452,8412584591307564245134),(1453,2434149150677748454006948261855266),(1454,127008761258150),(1455,101167351947411),(1456,544757697290793402271590924428),(1457,14430118089),(1458,127008090284233),(1459,118761684885527),(1460,132506721296433),(1461,1441253594174595132),(1463,819754099772031030),(1464,8560329705972183711912),(1465,100616455241874),(1466,15503646855),(1467,1121523315238314134),(1468,136905572950073),(1469,1441253594174595120),(1470,9187564044325960188108),(1471,1121521666105204940),(1472,6715258910908740976686),(1473,8560329705974532849870),(1474,1950160352067461168),(1475,136904768413877),(1476,123314123368387317909225538),(1477,4722888963654916227154),(1478,127008761233513),(1479,1044962122311327951),(1480,8486479672687237652682),(1481,1012671525831125987457279295522),(1483,38689205305894383349112858),(1484,1085463728873414798),(1485,1103507267192979656),(1486,1085463729074946190),(1487,136903627759817),(1488,8486322025257252274310),(1489,121509726724252),(1490,123616834470152191827386402),(1491,819750800968704143),(1492,7464543302034975121872213387386988),(1493,972895731106373779),(1494,9187564043225576104141),(1495,1085492868750647503),(1496,1121528812326559913),(1497,68915892971992665942253714),(1498,932341891634348177),(1499,8707800051580771631158),(1500,106390195037559124554080336),(1501,96218408665226),(1502,792729753228722314),(1503,1630361895557480459),(1504,114363102445713),(1505,1085463728604979342),(1506,14564352146),(1507,8523373161384344993938),(1508,1040450275608486035),(1509,1044962122311000233),(1510,114363102445743),(1511,27506309415048039130251290),(1512,1049465169229701254),(1513,1040428282691272873),(1514,1085497266528559277),(1515,8412526042313250930856),(1516,1634898480936575074),(1517,1666395641519816759),(1518,1630433364417462314),(1519,1396179110161997846),(1520,1117025214175502509),(1521,70428415436174596618125454),(1522,38689869415704284327763997),(1523,4722659249833994698778),(1524,864790096045736000),(1525,968389931650171026),(1526,968387729405657223),(1527,96218408771726),(1528,864749957629435968),(1529,2089335797133173826439968242941962),(1530,99517547561103),(1531,8486322025256245641350),(1532,113812742463626),(1533,15369437304),(1534,1080985420631179408),(1535,8523413693231168536710),(1536,8486466149785069477952),(1537,12416573609),(1538,1878064824006098994),(1539,1080977166776803345),(1540,4361238061868040971532107659731082),(1541,1116978476005138460),(1542,136345952141401),(1543,569517405582648583514662027398),(1544,9150634525731381903510),(1545,100949253964441708053258310),(1548,968374534997622918),(1550,66498004475290311350943884),(1551,62266099870727869073277062),(1552,62266284428242797739458694),(1553,121510599164060),(1554,8486321992267675230262),(1555,127008962691278),(1556,1040455770549117063),(1557,96768768532615),(1558,9187577558973266985127),(1559,959381633421082768),(1560,1585329197751697487),(1561,111225898316026438285582384),(1562,111225640025577860217970735),(1563,26599578134329822517215302),(1564,436900847076180033),(1565,53332488683585),(1566,1121526065158389941),(1567,104576031423286146071388186),(1568,69521204589671502350762184),(1569,131957033476281),(1570,1630362445917470767),(1571,1121523315976249510),(1572,1099008064873668765),(1573,1121502422369714342),(1574,3579091724402445123609),(1575,118761685573767),(1576,1117024664621293736),(1577,828762946549137542),(1578,16643727447),(1579,14161445043),(1580,16644751449),(1581,963883576465236046),(1582,1103483076057931942),(1583,8597218685024632193230),(1584,7114268759),(1585,7651139671),(1586,106115221545133),(1587,96768768655499),(1588,101167352152230),(1589,128104850071694),(1590,576512433712398365),(1591,113812943519882),(1592,1121514518809747640),(1593,127557711626329),(1595,8855364996965891448886),(1596,1441205211435073592),(1597,131957301805227),(1598,824254949143756935),(1599,18112759891526742782501747786997104674),(1600,13208386729564038815782),(1601,85771974459527),(1602,128106460790951),(1603,15827882929327721644120),(1604,10847005300604660940839),(1605,106115221594288),(1606,106115154485424),(1607,68915892985501815422681256),(1608,7600761199081552486428),(1609,130303940485286),(1610,15906463915),(1611,869298094457921712),(1613,13208337187767973437478),(1614,96768767614991),(1615,1103483076057677966),(1616,69520023853918002529812648),(1617,16175112368),(1618,132506721951920),(1619,8523413690482456576143),(1620,69521204589668203077222534),(1621,614091105974070521880817033383),(1623,75264635363083714307678375),(1624,69521130766659259036942470),(1625,69521130766646064897409158),(1626,69521130766643865874161798),(1627,75264635363083714307678358),(1628,8412544060559849750675),(1629,648571678896660496),(1630,936862535235526801),(1631,1121530463808970936),(1632,8486470648443270545554),(1633,132505044328583),(1634,6789226077373867409555),(1635,932346290217803914),(1636,824254949210833034),(1637,927820695659610193),(1638,6789226069126523469958),(1639,828762948898177171),(1640,9187523484988258820246),(1641,1117019159076413545),(1642,564555066033151200969620537478),(1644,1116991675178483832),(1645,100615649910926),(1646,12618536779965952360470),(1647,1540348726748053526),(1648,104576031423285595711594522),(1649,8855414554161495736464),(1650,13355924648408021327914),(1651,105563519320203),(1652,1103500670391722134),(1653,9150634513636217192623),(1654,13651113095330339184727),(1655,1049439880529477801),(1656,124806650757288),(1657,74962256293718160435437736),(1658,68915413320611904489603206),(1659,8412526040113757872262),(1660,927820695726858321),(1662,1121502422705234089),(1663,108203325485551235583762502),(1664,113643749955257346237980728),(1665,18777373889419200718953653516160606242),(1667,74962256302728111354945702),(1668,968375087236792467),(1669,1040432681274720431),(1670,114363102224523),(1671,1040449723772100783),(1672,75264635255001721230229672),(1674,98967590600810),(1675,8412526040113959207050),(1676,8486430115490425069607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c32787e90571 0x1e942f98ab50bde 0x75401287110986 0x3ac24a87608e23) (w 0x1c432981490f26 0x17bc4b3864f1236 0x1e943d185f30e6a 0x943888121024e)) (q (w 0x184630885ee892b 0x1e2c3ce85f3030e 0x22aa388c0250f4a 0xc344cc85f304e6) (w 0x191c4ab894b0e6e 0x61c44f4ab3804a 0x24dc35d4ac19026 0x180c37d85630f52))) (q (q (w 0x12dc18580bf0632 0x288c19f83a90762 0x1ecc55a86c11296 0x2b042f9890f0e66) (w 0x246c10681550036 0x1c4426181271566 0x15bc0ea849516e2 0x11543be40bf804a)) (q (w 0x22943cf85f30986 0x894279813f017e 0x16fc01280b704b6 0x78c0a68a15049e) (w 0x2ad40918bf2817f 0x15cc1338319062e 0x147c3478ac710da 0x246c106807302fa)))) (q (q (q (w 0x7542f985ef0c9e 0x21a43a888750f2a 0x53405f886f1062 0x8940f184f3027e) (w 0x9405b825f04b6 0x2fe50a824f0b7e 0x164a0f1c0bd0b45 0xfc4b244558842)) (q (w 0xcc201fc211041a 0x16c44cb4495845e 0x1a3e21a8a1c8b7f 0x1c4628385030ba5) (w 0x1ea602880471455 0x22c652188b1104d 0x246c40681871131 0xb344ee49378422))) (q (q (w 0x277663385ec92cb 0x29d250ec0871731 0x2ccc3c94a2b82ea 0x17ec42d84bd1282) (w 0x29d616f8c789283 0x160c2be840b18fd 0x125c24e868a9567 0x16ac5d2871c95eb)) (q (w 0x17242e284970522 0x157457a4b0b865e 0x1cdc381857b133a 0x90c12487ba8af7) (w 0x2aa624e8aa88493 0x341a56bc19f15ad 0x64257ac933033a 0x646106820f0036))))) (q (q (q (q (w 0x22ba58bc01f031d 0x160c2be840b03d6 0x125c2d385c29633 0xc445c94ab39566) (w 0x8bc198890b0626 0x147c635854c967b 0x180431e819096db 0x64422b88d89727)) (q (w 0x193c24b863d1512 0xc4c2f7868d0c02 0xb5c19881d5167a 0x144a59ec90b05ba) (w 0x2e562948ac91912 0x305617f85750aa9 0x78260bc4c302b9 0x284c2aa4a2b9456))) (q (q (w 0x31d604b8bba9837 0x28aa644cc591511 0x311a64cc21d18ce 0x149c28f4195832a) (w 0x92c12287ba988f 0x271629389c4995b 0x261266bc65f1175 0x8f45264cfb8242)) (q (w 0x341e0be821c9a0b 0x944328c591339 0xbc42eb4d1390ae 0x34760a687929a37) (w 0x347e14a8293130d 0x2f42690c40b1a05 0xc0455b4d238052 0x349626189ce8603)))) (q (q (q (w 0x1802693c44f0b59 0x159c3dd4d298c7a 0x34b613988629a57 0x19fc697c0250bdd) (w 0xb2c699c32f1a63 0x34d640c88010ee2 0x34d469bc5fb10ad 0x34c41994d359032)) (q (w 0x34dc69cc2251a63 0xf9269dc7710596 0x210455a8407008a 0x87403880990396) (w 0x18040be85fd0442 0x3b407882371176 0x2adc626865f0d42 0x215c3a785ef121e))) (q (q (w 0x2164417814b004a 0x34f613982cb0f72 0x218a69fc12b1569 0x20043b88d3b1a7a) (w 0x34d418883131a6e 0x276450f4d3b9032 0x19dc3338d3d90c6 0x20043b882cb065e)) (q (w 0x206469d8793062a 0x27664ec86689a77 0x34ec69bcd371031 0x350613986689a77) (w 0x350e33b8667143d 0x21526a2c5e30b19 0xc643004c17982e 0x22f45fe83f69a8f)))))) (q (q (q (q (q (w 0x53460b879297fb 0x215c20b802510ca 0x21841268c178e9e 0x34aa6a4cd3b049e) (w 0x237445d4d2b9806 0x2854431817d0a4e 0x31642f588611926 0x53c516829d182e)) (q (w 0x215c2f9831d0676 0x130c64348dd90ca 0x316469e88550cde 0x9418783210f26) (w 0x34ec43288570be6 0x300c17c4a159002 0x200446e8a150676 0x340246ecd491a76))) (q (q (w 0x17cc6444a158be2 0x12f4432802510ae 0x1fc442b48dd91ba 0x156c2eb848b004a) (w 0xc742d882f10bd6 0x934120874f0f76 0x4fc4308225048e 0x305e20b86dc8fe3)) (q (w 0xac2643c4c30db9 0x2f4c078885d0316 0x49409181cb0c0a 0x218c1398a1f060e) (w 0x127c24c84c70d1a 0x239436e894b128a 0x216441787330e6a 0x1dc43a784170f72)))) (q (q (q (w 0xc843dd8793029e 0x17dc187831d063e 0x29a644c13f10c2 0x131c09c83170476) (w 0x44c30a849f0932 0x1cdc47286dd13b2 0x1ee442c882f156e 0x218420b87930bee)) (q (w 0x7944318273027e 0xbc43a787bb0ee2 0x53c67e814d0582 0x9442b8c890676) (w 0x34ec46e87f11002 0x4e62d88d1a8227 0x17dc0a78c170e9d 0x4fc430802510ae))) (q (q (w 0x34ec46e8113097a 0x8ee2318a9a8227 0x84c28b81d509e1 0x187407e80190042) (w 0x9a4138863b0c72 0x61c15582af1176 0x145c1c6853884d3 0x149c22a44f18a26)) (q (w 0xb440bf82aa8c2b 0x18ee50582ae85a3 0x217c3f8c1d51465 0x215246ec86304e6) (w 0x15941ac49d98256 0x305e2d78bae9467 0x32262ce8d270b45 0x18e4680c71d09de))))) (q (q (q (q (w 0xb0c68dc6010c0e 0x115c2d54d278592 0x9a425089ab1872 0x83411586070e3a) (w 0x1c9449088bb05fe 0x1cd4327865f11a6 0xc4c2fd81870bde 0x74c69f42698622)) (q (w 0x169c05c843b0c06 0x1ccc4ef859d0b46 0x2b8c2ab4d3b8d12 0x180c0228d1315be) (w 0x75455a80b501fa 0x18e437e8d3b09de 0x59c30086070c42 0x197c45d82d1030a))) (q (q (w 0x17bc55b8a230cfe 0x9a443182730e66 0x20043dc8859105e 0x17ec01281130fce) (w 0x34d4188831310ae 0x9a64b688651032 0x215422984571541 0x180c05c859f0b5a)) (q (w 0x1c740e983030032 0x59c303820d0422 0x22ec15882c90652 0x193c32f886304e6) (w 0x61c39985ef13be 0x943dc8859105e 0xc4418988570bf6 0x71469346218b6e)))) (q (q (q (w 0x9cc18982ab0652 0x180c0948854838b 0x13bc0ea8ab513b2 0x181c31c871d1912) (w 0x6140bf81670c02 0x277c327865f038a 0x218c13987330bde 0x1ee442c882f0c42)) (q (w 0xc4c42b85fb004a 0x34d413485b70622 0x44c3f388011032 0x9a60a7874e838b) (w 0x1886038812113f9 0x75418582130c76 0x252c327865f10be 0x18ee0c387330bde))) (q (q (w 0x16724b6ca0b1175 0x1b540b384ef0b52 0x180c0918d1c8dab 0x7344b681850daa) (w 0x1fc418382d103a6 0x197c4318273143e 0x1ccc2f7894b13be 0x1ee442c882f0c76)) (q (w 0x9408987e71002 0x215c43285f3038a 0x9446e880085a3 0x21842fb81130fce) (w 0x215c0e282d1027e 0x7b40e6820c85a3 0x2ad431082128c77 0x22ea46ec5ef0c9e))))))) (q (q (q (q (q (q (w 0x17cc2f7865f145a 0x1a041b5496d90ca 0x2c6420284110dee 0xdae2fb85150b06) (w 0xfc33180ed05c9 0x641b5852d0c6a 0x1fbc14581870422 0xac416088dd03aa)) (q (w 0x1c94380863b1176 0x1cd446d864f0cbe 0x4fc43085f70bde 0x218c139896d0b6e) (w 0x1ee442c882f030e 0x9408987e71002 0xc3c0e2832710ae 0x25b443142e585a2))) (q (q (w 0xdae400802510ae 0xc6e33981230635 0x180414889ab01f9 0x1c2fe81ed0c3e) (w 0x2f7c31080b51236 0x193c3dc8859105e 0x1cd446985ef0cbe 0x217c4ec8a0b0be6)) (q (w 0x218c13985f3156a 0x1b5c2d48606800f 0x34ec05c84ef0b3e 0x187e39989df0daa) (w 0x180c30f8a2d156d 0x7540e981cd0daa 0x5fc4318273000e 0x1ccc4ef836b030a)))) (q (q (q (w 0x216441788650be6 0x44c3f388010f72 0xb941688857004a 0xdae6968800800f) (w 0x1fa30fc6d71a01 0x160c20284170032 0x181c0da81b90422 0x7540e9861f0c26)) (q (w 0xaac158828b11ba 0x277c3dc88590c76 0x17bc32f864f0e66 0x1fe2fb88db0e02) (w 0x1884107823104d1 0x181c18c8d1c84d3 0x14da30fc7b910b2 0x7cc2c0857d0722))) (q (q (w 0xc6c492453783da 0x32244ec85370c6a 0xa2c30f86e90e3a 0x216455a82690602) (w 0x16dc19388010f72 0x193c4ef813f10c2 0xdac46d87010bde 0x2e45ef42698e66)) (q (w 0x13bc36b86050516 0x346c148859d0b3e 0x9a40ea81d3039a 0x218c03f818502fe) (w 0x17bc4ef865f06d6 0x1ee442c882f0e66 0x16dc16880251002 0x17dc08987e705ca))))) (q (q (q (q (w 0x714003813f10c2 0xbbc3dd400790ae 0x1adc251407f85d2 0x15a45be41138c6e) (w 0x10920e2c5910b26 0xb460e282698846 0x9e2172c1d5060d 0x2ee18583070176)) (q (w 0x58213cc5271265 0x27e415c8c671856 0x3cc3414301833a 0x19dc432877118b2) (w 0x215c2fd88db0e42 0x13b42d140f3804a 0xdae6338bbc8637 0x108e40c80f310c1))) (q (q (w 0x24f427384c310a9 0x1e4c18a832f0cfa 0x2d2c2e683fd1892 0x32b4695858f0b22) (w 0x17ec16082e900fe 0xc3c4654425800e 0x12f418785ea8947 0x122c54488cb0ad3)) (q (w 0x2e1c2d885870bae 0x21842fd8225195a 0x8ec3dd461f800e 0x149c5c385d90baa) (w 0x13b439a87250a26 0x21740be819310c6 0x217c30f830113ba 0x1c4308423084a)))) (q (q (q (w 0x206442b85fb004a 0x17ec1608d388477 0x2c2c199442390ae 0x10962fd86770e42) (w 0x187e003819d1931 0x8d41888d291729 0xccc19784ed0472 0x1cd433b84250e4a)) (q (w 0x216442e852911b6 0x17ec00382a50f72 0x108c30f442590ca 0x2064160885f084a) (w 0x1f9c11d8857004a 0x104455988628847 0x89430fc8cb123a 0x1c043dc8859105e))) (q (q (w 0x18ee2fd88db0e42 0x13b4045828d0175 0x18fc2028b951082 0x59c318874f0af6) (w 0x20bc11a823d0652 0x1f9c15287b910b2 0xb5c16e8529000e 0x1cd439285ef0c1e)) (q (w 0x187c42b85fb004a 0xb5c38087210c76 0x109429488db05ba 0x1ee442c882f10ba) (w 0x219442b85fb004a 0xc042798af48177 0x217c05d80070ade 0x1f9c11d88190846)))))) (q (q (q (q (q (w 0x144401186028177 0x15642ba83b10a26 0x322413b82ff0aaa 0x8e45d281670e3a) (w 0x1c94199832f1642 0x1cd433b8a2313be 0x215427688db0e66 0x2164417885d10c6)) (q (w 0x217c2db85fb0f72 0x1fc0f287710582 0x9e42c1428d800e 0x19ec20b84f30e06) (w 0x89412483330e9e 0x2502124c0070bf6 0x22c3a7823d082e 0x283c2e68bff0bd6))) (q (q (w 0x7dc279893316ba 0x924110821d1926 0xba403f828d033a 0x175a124c0070582) (w 0x2e1c2d885490742 0x2a242058b8884f3 0x9b4245860711ca 0x7942ce8b8b0bb2)) (q (w 0x1694293852b0a5a 0x64c61685130f76 0x21644178c6902fa 0x218c003856f0f72) (w 0x1cd4392873313be 0x5c413c428d90ba 0x217443184ed051a 0x15bc42b8025000e)))) (q (q (q (w 0x584056871e851b 0x5d4017838104ca 0x31a45698b5d0a4a 0x27e418082b909e6) (w 0x217c124828d033a 0x1f9c11d856f0176 0x215c2fd8025000e 0x71c56840bb9032)) (q (w 0x8ee3ea890a82c3 0x17142e484530b55 0xa3659c85628493 0x247420584111679) (w 0x1c840798861045e 0x216441788db0cee 0x9400382a50f72 0x217c43288570bf6))) (q (q (w 0x108e1e0856281e7 0x10965118c450ab2 0x1bd40e4867f16d5 0xe042758c45006e) (w 0x147c291855b075a 0x6642c7859308aa 0x3cc40c40378a7e 0x60414640f38176)) (q (w 0x31142ac820d0782 0x1ccc39b8a2312ae 0xc4c188886309da 0x15bc3dc88591196) (w 0x1bf42b141c983aa 0x31142ac86070782 0x1ccc3f88a2304da 0x1ee442c886309da))))) (q (q (q (q (w 0x89c11581d50ade 0x109439943ad8392 0x181c37e886309da 0x8ac11383ad0622) (w 0x217442f81d50392 0x15bc2fd87b910b2 0x159c01b87ba8393 0x894116892f0e9e)) (q (w 0x1c29d8b871196 0x305c624403790be 0x159c5788abb15aa 0x13cc569851d0f76) (w 0x2e1c01b83150f26 0x9442d81c90a76 0xde00388570bf6 0x128a0e4c5fb1195))) (q (q (w 0x32221d6c22f0bf6 0x181c13b84258e3a 0x8340d8804117e6 0x255c19985591236) (w 0x1cdc33b8a2313be 0x218c27688db0e66 0x7543dc8859105e 0x217446583130622)) (q (w 0x217c430822f0b6e 0x191433384aa88a7 0x8bc2fd83310cee 0x1c03f885f03aa) (w 0x1c41fb884088ab 0x241c52a83d707a2 0x122c2f5855b0ada 0x149c2a085d71666)))) (q (q (q (w 0x2b4c3dd8b870b62 0x115418a879309e6 0x217c0ea885b00fe 0xdc43083ad08a6) (w 0x9442b85fb000e 0x72611781c880ff 0x17642d783970951 0x19dc19982c10baa)) (q (w 0x14740be820d0c8a 0x8bc42b85fb0a3e 0x1d3a1cbc03710c2 0x101420b88411782) (w 0x1914380858307fa 0x31a40be851b041a 0x149c2a08c490b9a 0x1c42b85fb072e))) (q (q (w 0x5d401b8861045e 0xeb62fd864a872f 0x15f43848b8518d1 0x8340be851f0a4e) (w 0x13cc1cb855b075a 0x5d40e483150f26 0x217c0ea845300fe 0x3cc01b8861045e)) (q (w 0x17ec01280070176 0x240a01bc81910ae 0x288c2ac407f8a52 0xae205dc4ed0e66) (w 0x87a079c2950532 0xe5e0e581c9810e 0x31a21d6c3ab1441 0x1fa428f44538326)))))))) (q (q (q (q (q (q (q (w 0x1ec107445583aa 0x12ae34b86c68947 0x229a275c35b0a45 0x101c4294523848a) (w 0x15b627284e70922 0x15ee5b78547101d 0x16ae19e834108f1 0x5f41058221016d)) (q (w 0xcca105c22500e2 0x50230fc2c9046e 0x7ec497463b8096 0x12443af42018402) (w 0x2ee22b6c56d09ca 0x203a325c7a51922 0x1d6a331c80b0a76 0x199e603874d080a))) (q (q (w 0x1daa339c4070ead 0x101c421467b8926 0x11841d084a88cfb 0x164a35bc5d70baa) (w 0x1b56210854704ba 0x7be4f781ef0ed1 0x1c264f78a490ed5 0x1d42275c17d09d5)) (q (w 0x8bc4654771880e 0x1f9e0088d168f73 0xd223f4c1bb16e1 0x1e7c41c87cf0986) (w 0xd6c35643499146 0x1d1c20b880e8fdf 0x23764498a4a9003 0x15b62b684c30c95)))) (q (q (q (w 0x1d221dbc059076d 0x109a325c81700f6 0x17f437b490387aa 0x131c262868c920f) (w 0x25060cc8c68898b 0x25b627f84fb0b85 0xb5c16e831302cd 0x104c4de88cb0d16)) (q (w 0x5f416082bc9357 0x17624ecc2110666 0xef425c4a0b8a76 0x130439986dd131e) (w 0x21bc2488348877b 0x13040b44349914a 0x27ce4f988a49443 0x2592516c0090705))) (q (q (w 0x1ee2524c5f5045e 0x134c44f47b98bf2 0x130c21a8a8c89a7 0x292e43287a51156) (w 0x326a52ac17d0c21 0xd8c28b4aa1830e 0x1ffc16688529567 0x2dbc1668cd895a3)) (q (w 0x3400986d295eb 0x100447246d38022 0x4c3674b0b891e 0x168a58cc011001a) (w 0x31b259cc273086a 0x20c40b44b3d8bf6 0x5a25b5c8690f7a 0x2df63e9888d1076))))) (q (q (q (q (w 0x2e16094812b0c05 0x2e261ad8b8d11ad 0x1f9a5c6c4c30f19 0x61c6404b9583ea) (w 0x2ef609f88a49773 0x7544524c079142 0xc7c18e8cd898db 0x32b60ea88a09933)) (q (w 0x34060b8817504c5 0xcea689c9590f39 0x343df4d1784aa 0x2c623dfc0130022) (w 0xd8c44d4b19911e 0x1dbc25088529a3b 0x34ae20288e49a4f 0x1cf23dfc86b0f7d))) (q (q (w 0x349c203875f0942 0x2b92696c4e509ce 0x14a44114d3585d2 0x349c20288cc9a77) (w 0x238c69ec4e509ce 0x34fe249877a91c7 0x3526421807b0ea1 0x2192079c0f318d1)) (q (w 0x1d0a269c75f09a6 0x115c5a74d4b97f6 0x23cc20883c311a6 0x267454487350a52) (w 0x12240188a4e969f 0x101c3ae4d4d857a 0x7543084d4f90a2 0x23e26a9c85f1aa3)))) (q (q (q (w 0xde44e686df16ca 0x6844c046df8a12 0xc453d48f996e6 0x25025b2c7d116e6) (w 0x3556175894182e2 0x345a6abc379090d 0x3467a4d17863e 0x35666348cf58022)) (q (w 0x2fa6adcb330bd5 0x325c14b85eb0b0e 0x130c3c84d5d863a 0x2cc42444d5f9086) (w 0xde447f4b31890a 0x6ec2f086429ac3 0x35966348c2d1ac7 0x33a65088ce90b69))) (q (q (w 0x2a16017847f1509 0x98a52ac1d514a9 0xa7c3214d6783fe 0x14a4503429f9a02) (w 0x35a601881a6940f 0x18ca650cca1158d 0x1e6c36946338462 0x3c5af8c208da7)) (q (w 0x124c4304d6b84fe 0x105c3d04d6d8efe 0x318442f4d6f8e7e 0x1d84249879298c3) (w 0x314c0d085ec9ae3 0x35ce04789308bdb 0x23e45e480d1183d 0x23e6084848516ea)))))) (q (q (q (q (q (w 0x35d63af807b10a5 0x28ea458c2071161 0x136460944db89b6 0x304e2fc8d049477) (w 0x3342682c4d11a49 0x17e44854cd185d2 0x135626a8aa89217 0x281a554c5f11865)) (q (w 0x328c4d74a078be2 0x2d6e27d8b5a935f 0x26a2146c4fd0519 0x17cc39149a99946) (w 0x5960b285368e47 0xb420e2c1770389 0x134435742d182ee 0x13562f984d489a3))) (q (q (w 0x259226cc4d9187d 0x95c16845378bea 0x134e269885285a3 0x136a357c40707c9) (w 0xd3c6174965880e 0x26ee4dd8922985f 0xcf441e86ad105d 0x30fe00885ec9867)) (q (w 0x1cfa692caa910e1 0x1f9a6bbc7510986 0x105c65d47e783f2 0x2a24472890d1ade) (w 0x2e5e0938b969977 0x1eec46e8be50da5 0x344c3cf46d38f7e 0x257c4394be58f46)))) (q (q (q (w 0x257e5f284c310da 0x354c20281d50691 0x2a2448688e50c22 0x5f40dd8ca10a12) (w 0x8941038d0118d2 0x8442e18d748693 0x5f432788d307f2 0x17bc39a851b028e)) (q (w 0x2b1c15d82b90b4a 0x2a2425e8d5d0bd6 0x1b4c29385870b16 0xd2468b825b017e) (w 0x31640a7814d040e 0x257a1a4c33b044a 0x288c1fe85910ab6 0x3164544873311ca))) (q (q (w 0x32ec19b84f3154e 0x5340a78c590692 0xc7462c814d0da6 0x16421a4c349063e) (w 0xff4369895f8ace 0xb9c19c8cbb11ca 0x53c0a6834905d6 0x5f415b434998b2)) (q (w 0x344e29380be8da7 0xbb40b889411ac9 0x30fa6b2c13f1aa7 0x53465d4c3f9972) (w 0x4fc6bdc14f1af3 0x35446304d7d8692 0xc7c19d82251afa 0x31a4650817d187e))))) (q (q (q (q (w 0xd246b282ed136a 0x340464b4d51840e 0x53c6a88d65863a 0xd261a4813f040e) (w 0x33c0698a9d1841 0x34f2610c27f001e 0x30342618d05128e 0x12142158b6506f2)) (q (w 0x35ec2458c0b090e 0x81c1a4814d0212 0x5c41758cee9aa3 0x315c6a64d7d9822) (w 0x35f405f4c578576 0x35f6093879e9a9b 0xd240848d4d1aa1 0x2a743f988f89aff))) (q (q (w 0x121a47cc1091ae6 0x357427a8ae11846 0x345c15e8cb9187e 0x35540a681090576) (w 0x1222570c0bf0a06 0xafc27a84870fe6 0x47c57082e71842 0x35446bf80bf16ea)) (q (w 0x53c1a48109040e 0x30b46b18ca09847 0xaec13f800b1842 0x359408482ed057a) (w 0x81c611814f027e 0x157c0b343498692 0xb842d3868b10fa 0x170c207841505b2)))) (q (q (q (w 0x20cc2be858311e2 0x1cd446988770f82 0x184216cc7370e06 0x21f427981d5165e) (w 0x22b416c8527118e 0x53c3a9820710fe 0x220462a87751106 0x23dc18642e18692)) (q (w 0x149c09380eb11e2 0x259c05f886719be 0x7542f787350c1e 0x5343cb82e110fa) (w 0xd2442b8c551106 0x21f452a8c6885c3 0x21fc4568d6505da 0xd2410382e1027e))) (q (q (w 0xd8c43642e1829e 0x20ba207c4770d2e 0x231c47844158b56 0x49c43645ab91ea) (w 0x6fc1b545c38f3a 0x2956456887e91eb 0x8c3484b2f829e 0x308e5648c218a26)) (q (w 0x30fe63481bb1941 0x5a26a8c1090575 0x2bea6aec52d0a56 0x302c3cb4afb86b6) (w 0x280e501821e9ac7 0x114a61fcd01187d 0x122c591445382e2 0x35fe17584529ae7))))))) (q (q (q (q (q (q (w 0x34964368d2510e9 0x30fe19c814f187d 0xe3c24d80771591 0x246c2c18a4d0aba) (w 0x231c55486cd09da 0x21dc3ba887d0ea6 0x21fc440887b1106 0x1c0c05b814f165e)) (q (w 0x1cd439b864f0e4a 0xd2419d82c10bde 0x30fc05b82e108d2 0x21f44638c8080ef) (w 0x126e43f888110f6 0x3cc39a817d0e4a 0x2dc1a48077066a 0x2c0e5818ac680ef))) (q (q (w 0x325c463822505b1 0x220c3ba8753063a 0x32ec385887f1102 0x534632814f18b2) (w 0xc1a16cc0771afe 0x220a61fc30f0396 0xb0465d887f0b56 0xb640a78c59029a)) (q (w 0x1b341608c6485b3 0x308a2d5c87b0e16 0x14a446c84ed0b4e 0x23663f688dd1a2a) (w 0x169c3e5883702d1 0x1b342998cd30b52 0x319416088f111c2 0x101420888d903ca)))) (q (q (q (w 0x16ac54488e50786 0x1cd439288d312da 0x1e9426188748b57 0x2a2448a875f02a2) (w 0x2366487893d1106 0x35ec15e817d0935 0x1cd439282d90212 0x35fc46c85ab05ce)) (q (w 0x126e16c807708d2 0x23840eb85a90a5d 0x79463282c111e2 0x32341268d7883af) (w 0x1c841e181d71632 0x21fc46d8a8911ca 0x20ec454889b114e 0x1dc6bf849b0fa6))) (q (q (w 0x1e04349877c80ef 0x268a0ebc109090e 0x75a24dc35b02fa 0x1c94250848b0a52) (w 0xb6403b88c90e6a 0x1c9457d851083af 0x231c44084ed0e6a 0x122c0eb887b10fa)) (q (w 0xd2a0ebc2d900ee 0xa2436e8719098e 0x10ac20b8499093e 0x12143af87a50f06) (w 0x122c084814f029a 0x1ccc4ef8895107e 0x22ac452888309da 0x1dc16c81d7113e))))) (q (q (q (q (w 0x30c44a384d883af 0x233216cc1270986 0x353203bc07703ae 0x2dc03b82e10212) (w 0x32346bf8bd683af 0x75c1278be11946 0x1ec48d407780ee 0x193c0a78b2f0ea6)) (q (w 0x13cc36f88450bde 0xb8443e80b70692 0x75e03b80b70692 0x75c2798d7f19e5) (w 0x166455a41d780ee 0x17a409385c50976 0x2b8447c87970582 0x140c293814f029a))) (q (q (w 0x75417080bf0a7a 0x219c48786c110fa 0x220c440873511a6 0x1dc0eb80b70692) (w 0x34c6178b3085c3 0xfbc1c08103057e 0x257c015816b0156 0x2f5c2928c670442)) (q (w 0xb84127819d191a 0x355427985030a7a 0x1de03b81d7017e 0x75e3af8c591229) (w 0x136a170c059043d 0xb7c33c4381880a 0x242c69d85c88b33 0x1b44365867f11a6)))) (q (q (q (w 0x32c41fc45ab89d2 0xb7c36646cb8116 0x2366436881b0ee6 0x23e615f80d316e5) (w 0x2e324a3c4051475 0x42440c84d10296 0x12843b544d181d6 0x2bee043815295c3)) (q (w 0x19e431982df0e79 0xb7c2d546798a52 0x16ae33c877b11d6 0x8ee3bd82df0475) (w 0x207c40a84d1169d 0x208c29486330e92 0x2682268c81b016e 0x1ee446c86b30d2e))) (q (q (w 0xb7c3c04633921e 0x16ac0a586328cf3 0x42401b8c5909a2 0x134607580b700ee) (w 0xb7416b84fd18fd 0x30d420588b5116e 0x1c0448e87251216 0x236c39a87b90cee)) (q (w 0x29ea2d5c529045e 0x34f2268c00f09a2 0x1d240a58089171a 0x236c3648701140e) (w 0x206c07f814900ee 0x208c03b894f016e 0x23ca319c4d100ee 0x13f424b8b4f0b4e)))))) (q (q (q (q (q (w 0x104461a88b50b56 0x1cd403f87010e4a 0x16ae294822f11b6 0x2dc319823b016e) (w 0xfd434988248477 0x2d3c69583fd102e 0x14a440f8815133a 0x2b841fac7350e4a)) (q (w 0x18ce02b804f1046 0x206c261812f0f19 0x121401b46939512 0x1a4c503c48b0922) (w 0x18cc4a780c901a2 0x1a2c5aa890a8c67 0xc4c18884bf0822 0x2a244ce83bd0cee))) (q (q (w 0x20dc3e588db0f72 0x21b405b85ab110a 0x1aa406480d1140e 0x8ec31981210b56) (w 0x8ee26880b700ee 0x26aa268c0c90ec9 0x12fc0a5875b1486 0x267454483c3121a)) (q (w 0x19dc446883b0fa6 0x2dc466887111b6 0x8ee11d8077104e 0xd6c5a78bcd1095) (w 0x25b420a84770d2e 0x34ac39086b307fa 0x236446d890f133a 0x194c0758c59006e)))) (q (q (q (w 0x8ec03b808d0292 0x34ac6af8a88882b 0x268c59e879c8b57 0x88c10f817d044a) (w 0xfdc1fc805906b6 0x1cd439285ab0122 0x2aa22d5c99d07fa 0x2e9430388cb03e6)) (q (w 0xb7416b84570d1a 0x22d445b86cd11e6 0x1cd439287010a52 0x18ce46d872112da) (w 0x1a4e4d1817d16e5 0x1dc2d583f51045 0x1cd4392869287eb 0x424243835b1192))) (q (q (w 0xfd42458491006e 0x15c00780770262 0x104431943f5809e 0x16ae4ce8a890816) (w 0xfd620a83f50475 0xd6c4d1817d1775 0x205c3a4808b07f2 0x2674695891507fa)) (q (w 0x1cd439288db0d92 0x121c24d88f8882b 0xdc24dc103140e 0x253c20a848b0922) (w 0x1d9220ac7350e4a 0x124425080370936 0x1c9420a85ab0916 0x3ac4c244158e6a))))) (q (q (q (q (w 0x22c1fc835b08ee 0x1acc1fe88eb1096 0xdc487899d1a56 0x34ac4c2884a8937) (w 0x232403b849b0206 0x8ec03b84150d52 0x5b417e449b87ea 0x260206ccc5301b2)) (q (w 0x1aa42d584a109a2 0x2e3440d44d1929e 0x212a319ca890b57 0x34ac1fe88eb0d96) (w 0x3440648a07133a 0xfd420a849b09a2 0x189a349c0770476 0x208c3498d090582))) (q (q (w 0x3240688a07082a 0x8ec03b84d1019e 0x205a11dc49b07ea 0xfd6412881b19c2) (w 0x14ba20ac60f1405 0x29d459088f10626 0x1dfc46d867705be 0x20ec3e98871097e)) (q (w 0x2334544899d0786 0x8ec44d8077104e 0x14b42958a208477 0x24542c186dd08a2) (w 0x236c38086c9082e 0x13460a5875e8937 0x20fc3ed88750936 0x1ee41888313112a)))) (q (q (q (w 0x22a41178b3d0f4a 0x227c3fc80771056 0xa14681449b8476 0xef433484110896) (w 0x321c682832f1512 0xc542618b3d024e 0x243c36088db0cee 0x1b240a581d6850b)) (q (w 0x21d414287a511b6 0x194c3ed883f112a 0x20ac454849b0122 0x35720ebc0770476) (w 0x30c42c184c1097e 0xc440eb8853080a 0x20fc3ed88cb0626 0x1b2403b882b112a))) (q (q (w 0x22a444f88db0e02 0x13420ebc23b10ea 0xa143d281d7047a 0x225441f87db10ea) (w 0x8ec45480771056 0x1a4e046865283af 0x126c365c0ff1309 0x236611d81d70dfe)) (q (w 0x12b41d2801908f1 0x136c5768c31091a 0x10146958b0b06c6 0x1f6c43a88d910a6) (w 0x75c37f80b1112a 0x1a8446d86c910ca 0x22a444f890f0d66 0x35cc25b48d98476))))))))) (q (q (q (q (q (q (q (q (w 0x23ce48786c11512 0x1014695848b15e5 0x243c35086cb10a6 0x75c37f88d90206) (w 0x75e11d88a90936 0x21d414281310f49 0x126e44a883f0fb6 0x75a46cc10911e5)) (q (w 0x22a403b882b0936 0x4bc3d2449b8476 0x225441f87db050a 0x1dc41588a910ea) (w 0x8ec0eb849b0dfe 0x1ab4047891283af 0x138435983fd0f22 0x1e8c248890f133a))) (q (q (w 0x8ee261879d0f26 0x214224dc6830ee5 0x1f544de479386c6 0xd3c22c8ca891e7) (w 0x56c2d14459888a 0x1064037415982b2 0x244e0418b9880df 0x52218dc4350635)) (q (w 0x23bc41249ab95f6 0x26a2501c8231052 0x280c3ea8333044a 0x26741fe849a8fab) (w 0x236c33b873511a6 0x26a60eb8c0d0937 0x1a5c23b87931139 0x3c0848a7a8f27)))) (q (q (q (w 0xda41c4842c9443 0x1a5c23b84750fae 0x29ea1b4c697113a 0x25b41b480eb001e) (w 0x267435988d30982 0xec48787351512 0x293a216c0370922 0x2884216445988b2)) (q (w 0x3ac4c1442d80ee 0x13044b683691443 0x2a244ce86b311a6 0x124401d890f0e6a) (w 0x10b403b8693006e 0x10b63ec835886d3 0x12ae07580ff0955 0x17f40ea83b10175))) (q (q (w 0x3ec34187af104a 0x841c4897b0c3a 0xff44b686970d5a 0x1a0c3c047d99866) (w 0x2c43ec8a759052 0x19dc15284ab14f6 0x12fc48786b30e42 0x13a41fe84e50982)) (q (w 0xdc05b88db0d92 0x12ae03b81d706d2 0xdb409583af0975 0xe244bd86810bfa) (w 0x2c434b86ad0042 0x1aa444e899f1132 0xdc61984ab0f96 0xda448786c10d66))))) (q (q (q (q (w 0x12fc390896d09d2 0x236c36484e50982 0x179457344ab80ee 0xd5c1a98a6b0ace) (w 0x2740448b3102a6 0x31446f810308d2 0x1f4452b8485149e 0xda425580d90206)) (q (w 0xff427284bd03ae 0x1dc46d86c909d2 0x121c5b28a068957 0x122c24880370212) (w 0x1d92255c0770956 0x1c8433b894f0d06 0x124447283fd11b6 0x3ec341881695cf))) (q (q (w 0x2bb605882a50d96 0xd341aa83d114d5 0x2bb21aac92307e6 0x1a5c356802109c2) (w 0x208c34180fa95db 0xe244bd861d15da 0xa9434b86ad0042 0x29d4058896d07fa)) (q (w 0x13041fe8c3315ce 0x19dc39086b3097e 0x236c4878a8911ca 0x12ac01b849103ae) (w 0xfd207dc07706d2 0x205c21583ab1522 0x209427686cb149e 0x243c360810300ee)))) (q (q (q (w 0x1ccc5118735137e 0x304451a833294eb 0x23e468481930582 0x40c3658a4f01a6) (w 0x208c53a8828946b 0x239433b83fd146a 0x75c03b80d911b6 0x12ae1b484ab01f6)) (q (w 0x10b61a984190859 0x5f427a82c10fa9 0x34c47c835b1a12 0x122c5038487087e) (w 0x3ec06c81030956 0x3ee0eb836900ee 0x9fc14b82950bd5 0xfcc1b1884286d3))) (q (q (w 0x16342938a170a22 0x15541d1855b10da 0xff40ea84ed0176 0x239443787251446) (w 0x21cc43687350e66 0x126c40d44ab8922 0x1dc01b849100ee 0x26a440d449b83ae)) (q (w 0x332207dc0fb00ee 0x34c56647d5828e 0x28d63e88a7a9353 0xfca53acc01102d) (w 0x8ec24d4acd975e 0x116211dc0fb0266 0xff411d8109153e 0x3ec0998a8911ca)))))) (q (q (q (q (q (w 0x8ec09880d88477 0x54a11dc0fb00ee 0x29ec02a81311226 0x124401b810901b2) (w 0x1dc0eb80fb0476 0x2cf45f280b68477 0x31bc112855b0132 0x285c1c285930b1a)) (q (w 0x1f643ce449b86aa 0x12ac26184bf0f46 0x1d42255c3c3006e 0x28742b6867d8cfa) (w 0x12ac05b8be103c2 0x1acc51183fd0936 0x239433b86c90e42 0x236c48787331512))) (q (q (w 0x54a24dc0370c66 0x2f8404c81e11732 0x33c0078a4f14ae 0x126c09780d10192) (w 0x3c0eb82a5025e 0x3240688a070162 0x32603b80fb0476 0x17fa07dc8d10da1)) (q (w 0x20a2027c057009e 0x8ee412882312b2 0x205c24dc4ed19c9 0x3ac62c86968957) (w 0x2194269808f0292 0x1cdc4b3869f1982 0x1bfc43a88ab0e6a 0x30e2269c0c90ff2)))) (q (q (q (w 0x194c3d28c590986 0x20ac26980810296 0x32437f887500ee 0x316439c88aa8103) (w 0x1a4c4c1886501d6 0x32443a86ff0102 0x134e16086d28103 0x1fe411689f3041d)) (q (w 0x49c46c8a4a8adb 0x1d7c0a587a50986 0x21d42f7864f0ada 0x20407f814900e2) (w 0x15b606480771056 0x2c141f3838b0749 0x239435084bf0d5e 0x22543ed890f0dba))) (q (q (w 0x101c064889f0162 0x1b2c04388530ebe 0x3fc0a480710ada 0x20606488750102) (w 0x31f2058c19b18e9 0x2c5f643a58016 0x17be04c8a608adb 0x1632319c5df0ba5)) (q (w 0x25da369c5030a0a 0xde45e487f502c6 0x5860b0894082c7 0xee239cc27300bd) (w 0x304c40747d98012 0x2e0a3fcc7ff0e8e 0x5f445d48d18a76 0x244e55785ea91b3))))) (q (q (q (q (w 0xfea4a0c4f3159d 0x223c1ac4a078772 0x298604a81489497 0x1fea46dc02511b5) (w 0x324c2c84acf8e12 0xac013848695cf 0x194c24383830057 0x944874aed8212)) (q (w 0x2a2257dc93d121f 0xb7c3b74b0b804a 0x940c38a50965f 0xf561ea87cc94a3) (w 0x2b123e6cc0d1511 0x1c443054a898a8e 0x1b7601286dc8c17 0x2cc6421840510e1))) (q (q (w 0x945678ab70ff5 0x4cc516848696ab 0x219a099caed0212 0x2dc23e6c0250f9a) (w 0x28b628081730a06 0x2e8a4eac31513a9 0x8bc1964aed869a 0x2e8e14c82f4971b)) (q (w 0x2f262fb85fb104d 0x2f9642285f310a5 0x2fb638585f319b1 0x7544f985f310f9) (w 0x219a608c025016e 0x209a609c8750be6 0x1a041b749119222 0xdfc0cf852486df)))) (q (q (q (w 0x226c0c3880e833f 0x1cd6012873486ff 0x238a29bc0250a6d 0x9454648e3804a) (w 0x11ce0128472951b 0x1392274c02509d1 0x9448a44e5804a 0x12e601284b8922b)) (q (w 0x12d225bc025096d 0x9427344b5804a 0x138e01284e289cf 0x11e223bc02508ed) (w 0x9423a4479804a 0x12ee01284ba88eb 0xf9248ec0251239 0x941f343e5804a))) (q (q (w 0xfa601283e887cf 0x2ada49fc025127d 0x9455c4ab7804a 0x238601288e09573) (w 0x1cda399c0250e65 0x945514737804a 0x28f60128a3c9547 0x2ad25a9c02516a5)) (q (w 0x945824ab5804a 0x2d460128b50960b 0x2ca579c02515e5 0x9405b40b3804a) (w 0xdb6012836c816f 0x27b2472c02511c9 0x943d949ed804a 0x273e01289ce8f67))))))) (q (q (q (q (q (q (w 0x2e2a477c02511dd 0x943914b8b804a 0x308e0128c4c8e47 0x250a4e8c02513a1) (w 0x943344943804a 0x2676012899c8cd3 0x1fc20aec02502b9 0x9446547f1804a)) (q (w 0x30d60128c869197 0x184205dc0250175 0x941054611804a 0xef601283bc8417) (w 0x34b256cc02515b1 0x9459e4c39804a 0x29260128a48967b 0x35023dcc0250f71))) (q (q (w 0x945a74c4d804a 0xd260128348969f 0x103a366c0250d99 0x94357440f804a) (w 0x23c601288f08d5f 0x32203bc02500ed 0x9447940c9804a 0x280e0128a0291e7)) (q (w 0x1e4a1fac02507e9 0x940eb4793804a 0x31d60128d2a83af 0x1fa313c0250c4d) (w 0x94142407f804a 0x960128080850b 0x229a040c567125d 0x2da63ec5f7027e)))) (q (q (q (w 0x31fe038807b043e 0x11d2643c6b308ed 0x75430b4aa5954a 0x32a604c80b6992f) (w 0x275a65dc221016d 0xf3e1e78ac30012 0x6a24ebc3630fd9 0x25244e74cc18052)) (q (w 0x348c10f49498616 0x2a844014cc9843a 0x1a3242ac86d10aa 0xbd2550c499093e) (w 0x7544a14cd3853a 0x298c5934ce18756 0x4242428a7708b6 0xba462e85d694ef))) (q (q (w 0x317613d8d08964f 0x218a4d6c1031359 0xf242c04d0398c6 0x102c364870109ce) (w 0x28fe0858a3e9a13 0x22ac691c4a10f01 0x175c2a28b9a9a57 0x13042734b9b8bb2)) (q (w 0x47c2a44d2d87fe 0x34ee0e08452823f 0x22aa69ec1b10419 0x159c5ea4d418cf2) (w 0x35362d78ada97ab 0x7fe57881ff0735 0x357600587d1149d 0x2d6a6afc1d5115d))))) (q (q (q (q (w 0x34f45c94b5b8372 0x19fc32789d89af3 0xb0c188832c93b3 0x7340e9860302ce) (w 0x844107817f030a 0x21420e9c67f0c9e 0x2c9403b432d87e6 0x36060468b9c9af7)) (q (w 0x17aa589c00f1625 0x75455a4d838ab6 0x13a44c683e69b0b 0x118c2ea4d87880a) (w 0x147c06f81bd06b2 0x308c3c04d898a86 0x17cc63e88aa9b17 0x1cee39d8a5698fb))) (q (q (w 0xf926c6c6971035 0x1af425d472d8e5a 0x32441546bd8b46 0xfdc037805a9b1f) (w 0x136c4b5852080b7 0x25ae0ce852480df 0x10a26c8c0e901a9 0x10d45464d93815a)) (q (w 0x365e21a84ba9b2b 0x2e0a6ccc4ed1611 0x241c2b14d9b89e6 0x440068cd4920f) (w 0x277c54884ba99ab 0x13b434d898f1446 0xf4c05b4d9d8756 0x1a406384849b3f)))) (q (q (q (w 0x368609780130202 0x50c0348cd504c1 0x39c2228485028e 0x1c2a6d0c1531b42) (w 0x36826d1cbe90bf6 0x15142a383590b7e 0x368638885d90bae 0x159c2e985bf1b45)) (q (w 0x369e48485451b4b 0x17ec19583150f2d 0xf4c04c8bba8657 0x368c17481a91b53) (w 0xd645d68651138e 0x1c445d781c11b4e 0xbd26d5c9971b42 0x5d45ea85eb14ee))) (q (q (w 0x16342e68bad1b56 0x7046d383590aca 0x265c6d08711175e 0x16442a28a3294ef) (w 0x1c445d78a770b26 0x17e440e4a33932e 0x28cc53bcbc910fe 0x119c06080e29467)) (q (w 0x1c9c46040e3890a 0x9d43fd4bc98bf6 0x205441188251052 0x2d945e48da1903e) (w 0xfbc10f80b70902 0x121c08482f487df 0x7dc2f380e307de 0x159c6248bd503f6)))))) (q (q (q (q (q (w 0x15bc1a782991b46 0x175c1608a870b6e 0x29dc4cb8d4d0b5e 0x9d440240e39466) (w 0x20cc43d887d1102 0x17ec6d043ef90ee 0x2f2605b8b6587de 0xba40b681a918ce)) (q (w 0x161c2c28da30ca2 0x10fc22d85eb0ace 0x2a1c2e985b70ade 0x35342d785d70582) (w 0x2f7a6d0ca77132e 0x1fec4fac4ed13ea 0x36ae41188251052 0x21f444089f51009))) (q (q (w 0x149c6d585fb10f6 0x3ac2eb82c10ba6 0x1214241835b0212 0x16bc6a680e31b42) (w 0x38e5198a77132e 0x17ac5ea8c5d1b45 0x2f5413049f594ee 0x13344fa83689467)) (q (w 0x17442a382bb02a6 0x2dfc5d7858d0b96 0xda653b8109094a 0x5e40b981771b45) (w 0x2fdc23f814893eb 0x2fde5388bcd0132 0x9846d5cc4902a5 0x172c2a3836917ee)))) (q (q (q (w 0x15945d685910b1a 0x129c2528b7f175e 0x265c07189f514ee 0x162c32a8bae81c7) (w 0x195668681e086d3 0x27d41b441f583ea 0x7d64cb81f514ee 0x10d418a81271291)) (q (w 0xda62fd88810f2e 0x1ae4364867b09c5 0x1e344148435139e 0x72c1b486b9903a) (w 0x24465a4949897a 0x2eb60ef81e10012 0x10741fe8b331291 0x328c4a680e31a6e))) (q (q (w 0x208a4a4ca7703ea 0x17aa5fbc87b0bf6 0x2eb465ac56703ee 0x2ebc2d78d4d1292) (w 0x265c0718a771946 0xee4561494983ea 0x164c68685650a8a 0x252453b839b0b22)) (q (w 0x7d64cb80e303ea 0x252643e85fb1049 0x5f46d6c21d016d 0x23b4185851303aa) (w 0x341436186bf0c1e 0x1e3421a84ed024e 0xcaa35fc81d1052 0x754393830b125a))))) (q (q (q (q (w 0x1e5c0938979016e 0x368c62486bf0bf6 0x151c2eb82c10532 0x34dc0fa858f0a4e) (w 0x35345fb894d01c6 0x10641ac85af07d6 0x25244cb89f5083a 0xd642d78aaf061e)) (q (w 0x265c4fa841d0832 0x2ccc0ea83688657 0x16bc55785eb097a 0x27d420e841906b2) (w 0x25e405b86b91292 0x2abc2f584bd1666 0xff40fa83eb0656 0x16bc4a680e31a6e))) (q (q (w 0x27d420e841906b2 0x151458741f5932e 0x16441cd85930aca 0x2f5414c8da28657) (w 0x17341e785ea86d3 0xcac2a2853b0b0e 0xf3c6d2858c879f 0x7d45d880e306d2)) (q (w 0x17ec44043eb932e 0x2fdc2aa823b09da 0x176211dc94903aa 0xa340d246b98b0e) (w 0x220440282c90586 0x2ce20d2c5fb0f82 0x20a43fd84ed1462 0x32845b281d5034a)))) (q (q (q (w 0x368c0f28245016e 0x2fdc2eb85a50b62 0xeec69b894d1292 0x151c1d18b0d0772) (w 0x2424578858d1586 0x7d419583eb0d72 0x265c2db80e30ade 0x300c5e441a594ee)) (q (w 0x17ec41441f58582 0x2ec41b443eb9102 0x237c0d246b9932e 0x2426133830c8d87) (w 0x32fc4e3821713f5 0x7fc2b2835908c6 0xfdc195853b15e2 0x1b0c4fa89971586))) (q (q (w 0x2d22496c0e3034a 0x17ec49a49fb8a76 0x18bc45d8207100a 0x14242db856f05d2) (w 0x8042f54a318582 0x197c5188da30ace 0x147c356817d0d6a 0xd6c27983eb1b12)) (q (w 0x122c29d8cbf13f6 0x22e44a680e31a6e 0x27d45d784630832 0xb2c40249fb834a) (w 0x2dc6508b651463 0x1afc2fd877512f2 0x7ec2c785270ba2 0x32d42f58c49061e)))))))) (q (q (q (q (q (q (w 0x1b0c0ba816f0ace 0x38c69b85b70ade 0x25240d28463129a 0x843b341fb97ee) (w 0x2b1c51883ee8043 0x17ec3ba8979016e 0xa541918bad0d7e 0x162c6d185eb061e)) (q (w 0x175429385470b0a 0x252469b85b70ade 0x70465243ef97ee 0x6a235fc2991b46) (w 0x87c6d1802905d2 0x368a014cc031926 0x2dc5b282ef05d2 0x17ac2c48bad0052))) (q (q (w 0xfbc16085d10d7e 0x25342db856f03f6 0x27ec5d784631172 0x38c0d289f5125a) (w 0x17aa014ca77132e 0x16342e585471466 0x38c20c85650656 0x271c1f74589834a)) (q (w 0x38c1dc8b0d1036 0x29742c4835908c6 0x69401486c31042 0xc940088547194a) (w 0x13c02681410646 0x11941dc800901c6 0x2974103858906b2 0x69401486c31042)))) (q (q (q (w 0x16264cb8a7702a6 0x28dc5e7802f19f5 0x10d42458bcd06b6 0x38c40c83a307d6) (w 0x2dc0d280291036 0x2e1c008492d8b12 0x286c5f18d811742 0xfb41dc800900b2)) (q (w 0xa453b892d0832 0x265c4108589016e 0xa24077802087db 0x259c4df86970d5a) (w 0x174435f4021886a 0x154c2ad85eb07de 0x7ec27680210dde 0xee43ba803b07d6))) (q (q (w 0x23f420c844908c6 0x265c2fa83a30916 0x25340718d3714ee 0x29743e0883317ee) (w 0x21f436181a50052 0x861f685fb13ea 0x845868b070771 0xa436181a501c6)) (q (w 0x32fc35c8c1c8043 0xd6402b846308ca 0x29742b2806d0772 0x27d44fd8af103fe) (w 0x1b0c0d2899714ee 0x35f2010c0210052 0xb94184886f05ca 0x10d40938bce8053))))) (q (q (q (q (w 0x842108a7680db 0xba41608b6481c7 0x368c2db8af10bae 0x95c12880b7132e) (w 0x177c2c8858d0386 0x15bc07180210bc6 0x1ae42f541a594ee 0x95c6d185bf0bae)) (q (w 0x6944cb86d50b22 0x7ee53b802101c6 0xf3c14d8da108cd 0x368c1ac85d30bae) (w 0x159c2b285e50bba 0x265c36a8da703f6 0x27d40718021034a 0x284c11d41a594ee))) (q (q (w 0x1ac405b8b8716e2 0xcac35682510b0e 0x248c5bf835b1a6e 0x156c2b385651b46) (w 0x122c4fa84f301c6 0x1b541f5894d034a 0x7ee53b8021132e 0x2dfc51b87d91721)) (q (w 0xd6c47f423b9246 0x1c9449b851100e2 0xfb637a86ef0c9e 0xe8c1ed80a907ed) (w 0x8ec1a983ed0ab2 0x13b40ea8295158e 0x2fdc6d180b70bd6 0x94429385cb0ba2)))) (q (q (q (w 0x1634578822504ae 0xfac36a81fb0b22 0x38c01089971292 0x2a60d28a7713ea) (w 0x237c0548a5d15fd 0x8407189f5034a 0x205c2fd88448043 0x2ca435840a98042)) (q (w 0xd8c3d385210ab6 0x100c3a940e389da 0x113426f83410d0e 0x322418284d90976) (w 0x9143428da30506 0x158c05b86f904a2 0x28ec67281d103aa 0x1a843608a2313be))) (q (q (w 0x16dc28886e10db6 0xeac53b856f132e 0x69627e84ed0152 0x17f45c284390975) (w 0x7442b186f70df6 0x288c672815703b2 0xeac37086db0d82 0x10e413b86bc83f7)) (q (w 0x7640e8890684af 0xc2c2b484d8852b 0x1bcc30786c107db 0x95c14a8ce50dea) (w 0x115c2cd43ef8756 0x10c437786f1137e 0x17f414a897b19ca 0x22dc1f7812b0252)))))) (q (q (q (q (q (w 0xcf41af836703f6 0x29dc2b784fd034a 0x28ba0fdc4ed0152 0x26fc257828908ae) (w 0x207a14ac5530dde 0xfb21f7c8770bf6 0x95a1f6c12b03b2 0xa5425a42578252)) (q (w 0x1c7434684310976 0xd7c1f682570c0a 0x22dc28985110046 0x183c39286c1116a) (w 0x154c37a86ef0de6 0x149c2e5854703f6 0xeec2b285910b1a 0x13b40718d3716fe))) (q (q (w 0x16dc4fa8a770916 0x2a41d583ef132e 0x2fdc4a4894d07d6 0x15945bf8d9a81c7) (w 0x84071853b15e2 0x38e4fa8a77132e 0x7ee0c382730dc5 0x1ec32585fb0ea5)) (q (w 0x253212bc0a90042 0x2a414ac94919c2 0x38c11283fd07db 0xfac037894c87df) (w 0x29dc4cb892f17ee 0xeb2037c3fd0152 0xeac1f2869b1446 0x25241fe80a9129a)))) (q (q (q (w 0x129469b806f0ab6 0x27d41f7899704d2 0x1be0718a770916 0x100e2f585cb124d) (w 0x7541f28b450ab1 0x2a44a484ed0756 0xfac4978bf7129a 0xfbc037842707ae)) (q (w 0xff453b89970042 0x2fda037c0e3073a 0x30dc1ad83630bb6 0xff424583eb086a) (w 0xeac4cb84a51a6e 0x38c4a48269129a 0x13cc0548a7713ea 0x1be037825707df))) (q (q (w 0x65461e82451b45 0x29dc4cb853b125e 0x92c61e8da28863 0x29dc4cb858b048a) (w 0xf9434e851289b3 0x15a610e807102fa 0x87a2c4ccb51432 0x2f6463345698ad2)) (q (w 0x15a40e581e119ca 0x13b44a683ab0b12 0x163c29385cb1292 0x10c45fb84d90806) (w 0x109c1eb83eb09e6 0xe7403780b707de 0x2a407183fd1172 0x844cb8a7713ea))))) (w 0xdf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14362787926),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,13893107841),(18,74961887142624318423302241),(20,1414216048928243759),(21,118761685377159),(26,4828247463051697865716831886419456869456289802),(27,14362869846),(31,3367548648892260790728930442054176270729756678),(39,8486466158036507517062),(45,40047192331988312521137636160897663115),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(52,923333041904107668),(53,4787153802823830214726680507973770),(54,34759975017706604842237981),(55,14564196481),(59,136352395354240),(60,82209907568657337390530567),(63,4722911480553876881456),(64,1121528813869990061),(78,824243403734728790),(84,12885958734),(87,62871780364736984255660168),(88,932345739924816007),(89,7160007532965636818155544525422621),(91,1425454),(93,4722884455657577725994),(95,16175136961),(100,74961887142613322904313953),(108,9150449852303505703046),(109,136905573728361),(110,1116992769656299574),(111,1121523315976560841),(121,103916198355110),(125,1589867983831310392),(137,2434136767347830231678982132613144),(139,25942769225122153660684405521167855167062856146970),(141,100067437764751),(143,8855486620552029077654),(153,569517707998561919610821771410),(156,136903694753973),(158,819741454247182390),(159,16712081601),(172,203417369329699),(174,66526963794000),(175,94018043199622),(176,127008761110697),(177,8523368657784717525126),(178,911232676960712175905661231149),(179,14905419600110310195234),(180,2028448957264014187371642338213922),(181,95117554827398),(182,99515601338502),(189,194621209362531),(198,2028374673607142817089751238328326),(199,10847144907794660253702),(200,747804643539490373091471999016),(202,1121523315976298665),(207,1040455773166362759),(209,8523413684433464967302),(210,2141112486891124473100821632154566495627214918),(211,1035923583082487942),(212,1035927981128999046),(213,117659959222411),(226,9187564032779745624237),(228,96768768688273),(231,1035891143395270746),(233,589390329183402365469957920360253899292686),(235,74962256289190918019350625),(237,2150183021712667094620374800023562),(239,11678351531),(240,11544125578),(241,13651108582381641228307),(247,136351656190009),(250,569510453336731483976089141360),(253,287236849531992806552810938410),(255,1121528813870252205),(256,1121528813870096557),(261,3288653839),(285,75264118800224598531629260),(287,2271877479334687806636249575604240),(292,931043344366741608341088698420),(299,864770301949763599),(308,1085492868750647441),(314,19940752691209069401735408180477222959),(316,75264487744095128357609640),(318,12215287987),(319,12081062034),(320,12215279762),(322,2596428233943016878787258724139037),(324,112443752355270242096283730),(326,33853944681719847509622818),(330,58033198961804621570760718),(335,616568195125877223662843969680),(336,61479228978961233119319965065135325250),(360,1121528812594897041),(364,4169446099150908809245),(368,914327493124669579),(370,1414189110893363247),(379,100062001111097),(381,136351858475181),(384,1040432681274704047),(397,111829881547431942942285874),(405,9187564033879257505968),(406,936859786455957582),(420,869295341987176495),(421,14794739153262386675778),(424,16711983318),(426,9150670554527931424966),(430,1067478470241165512),(436,72845455342111115669995649),(437,96768768704678),(438,846849518089030855946956030024),(439,14352026303791855362054),(440,11142189231282564939793),(442,1085481323139809415),(446,727942899128487870845396770822),(447,8855473083357954695207),(448,100949475365906288218857486),(459,96768768483371),(461,1121528813870252208),(466,100617059221639),(467,13355929156954645700650),(470,13355929156955451023407),(473,262473514573395310948597170186),(475,130305953980587),(478,576514084724908058),(479,1630361895557636173),(483,8412683685340961161351),(487,616566985941897781339550613689),(489,7933036814229268979851),(490,132505983885488),(492,72846340947973834312122568),(497,69519950035413761051132071),(498,1504246261309063182),(499,1504246261309030414),(500,1504245711217672206),(501,12885958770),(502,7084130732640085336078),(506,12766074746088867758106),(513,616566986052605272327240253616),(519,103371643597287042329468950),(522,15975673097583686287386),(525,1026937277300465809),(527,500915750973232424705161973518060919259202),(529,1639371844329496620),(530,123324084731801904668377138),(534,74962293182703809349656776),(536,71335146770959650071634049),(539,132502963167313),(541,12470404365078758055954),(542,282280555275775397087943393298),(553,101167352111273),(554,91282459710610469839831087),(556,8486470661086043586694),(569,1540279456911474758),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(586,11806492730053185994799),(589,109412029908202684592807978),(593,11142189231282564972561),(597,7342742365850772844723108072390698),(602,1558296054712647754),(603,1558296054712647706),(604,1558296054712582170),(605,1558295504352788506),(610,123314123386407213708361757),(612,247616118703174372530829410332),(615,136352394838044),(616,136349978918928),(617,824256598410469415),(618,1585333595798102089),(619,34760011924705551143452694),(620,71334740866013440626778241),(621,12322888959833724805134),(624,38689869442725882091987023),(625,1585320401323098192),(626,1585337444088905816),(627,1585337444088905808),(628,1585337444088873040),(629,127558851551271),(631,194620672491619),(632,891425031574052344718489354278),(633,227),(634,136355079839911),(652,72846377854976078946623630),(656,103367400792108542938767439),(657,797233352922775664),(663,2454431560583041301546289728946210),(664,13208413748962376736809),(666,13282160193960348811304),(667,66524816007216),(668,13282196226605859799080),(676,1080992019110232232),(677,1117020816129196200),(678,9150666051479267508390),(688,3514641),(689,1639371844329504812),(692,3570137420639628598024645489844298),(694,118211392749703),(697,130873009199294453656182826),(701,75264229273503114548084790),(708,22290587508572581914658436784565139894686962016330),(715,1121523315976626377),(716,36574175471422335386771481),(725,864776896872423488),(726,1675405039931916340),(730,136355885252788),(736,911162559004888571988586995760),(737,126454307012635),(739,131957301878956),(756,113256879095883),(758,1040432681274458250),(759,932341339932147846),(766,14351864145614343323654),(767,8486466158039661658246),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,15503769766),(773,9187577558973267247304),(774,2810167),(775,3547451),(776,576487143736950822),(777,3350799),(778,1085481321462112361),(779,11142297321521979711530),(780,3547409),(781,1035927976296177703),(782,3186967),(783,11806492703664235683857),(784,1812127759),(786,8486470663288824971407),(787,38690090848694061415014456),(788,3186971),(789,3416349),(790,3514653),(791,75264524642109965081100456),(792,14499591230488700059682),(793,136904768725208),(794,14794739135668052885538),(795,14499591248083033849922),(796,3187043),(797,66497856824778177679360139),(798,3186983),(800,3350823),(801,1121502422705299632),(802,3383599),(805,7600923328665922953231),(807,3547439),(808,972895730972352647),(809,118209782169742),(810,114363102232747),(812,616566683083154481839636349067),(815,3547447),(816,614054529363309102598229131288),(817,9187527987483609186358),(818,3350841),(819,1080977169931051089),(820,70372771119130),(824,66526493745207),(825,8486150848334338334799),(826,80273610948675),(828,66528104423481),(829,864744460742484032),(830,927820694585819217),(831,3547457),(832,3187015),(833,931027632500442595834974445593),(834,3252597),(835,14647165200672710262850),(836,3318099),(837,14942313105852063088706),(838,15052993570294320398402),(839,13651113095329869389879),(840,247614002861602096447494873094),(841,968374536943911051),(842,9187564044322335940742),(843,12618090910408166268950),(844,3023183),(847,3481935),(848,3514703),(850,3187027),(852,1035908187906162790),(853,3383639),(854,12618090910408166268998),(855,12322861933837510909966),(857,3514711),(859,1121530462466654392),(861,8121106524),(864,3514715),(866,916177787583101432530488442964),(867,80273610948722),(869,932345739924947091),(870,4722911480553876947000),(871,1080944184179867760),(873,16175112400),(874,1121528812259319953),(876,1914089222441615402),(878,70375254491216),(879,9150666051479267893455),(885,12952797212),(886,2973999),(895,1116972981198831736),(897,3481969),(898,80273610948714),(899,38689205292379186219532358),(900,136352327213111),(901,98967590600800),(902,34760602292582298771972143),(904,16711983320),(907,15906513073),(911,64685206127272410331078795),(913,4464634536726706651192),(914,3449191),(915,7711671320714378879023),(916,114363101438023),(917,100949254004974105169363023),(918,1562793056464879630),(919,12618009843415447429145),(920,127007553347719),(921,3408000),(922,3440768),(923,3473536),(924,13651113095330943262775),(925,8486326530506415587471),(929,1026919683100868776),(930,1121523865061171369),(946,80273610948632),(947,13761568335255637671942),(952,648571678695759951),(963,1441222253865271325),(964,9187582063123053093072),(969,103371644007116257754800150),(980,584376614251204040031361687691),(982,819735405792378934),(984,968379483135492160),(985,576511335945814045),(987,927840490828922958),(988,62126769537071),(989,963869287847886934),(991,98967590600794),(993,80273610948704),(995,4722848418613416312911),(996,7822338331537795268742),(998,136348032532570),(1000,1035943925054292115),(1002,100617059229834),(1006,1121528813870399654),(1011,1067478468093370536),(1012,70126220951324129169359015),(1014,1035926881885814886),(1015,12618469225971206258775),(1016,576519580202450991),(1017,136354006196424),(1018,972895730300936330),(1020,911196412064095052748571549750),(1024,8855256889684113629238),(1066,886434589258986293865833160751),(1110,783705507583754289),(1111,1639370194860736556),(1112,1080969473349263407),(1113,75264192600716640590938286),(1114,196819561537603),(1115,196819561537571),(1116,125359158403281),(1117,1396179110161997862),(1118,113813011112078),(1119,72846267097939447437975686),(1120,8486321981818891796527),(1121,2941231),(1122,96768767647783),(1123,1117019159009239136),(1124,136354877718617),(1125,70373106745392),(1126,136355548889177),(1127,34154552728566677006131222),(1128,75264524642109967430238414),(1129,3449209),(1130,38690090862208707044245552),(1131,13577312604388730871887),(1132,1396207701423751223),(1133,3383424),(1134,98967590600818),(1135,14564319433),(1136,576527280542253112),(1137,9150666037728794910812),(1138,70375254458448),(1139,1630427866859126826),(1140,2892091),(1141,8855473062466563088465),(1142,3481959),(1143,4722884455657577693222),(1144,576527279736946744),(1145,576496490189807633),(1146,1049435481946030249),(1147,100615380738099),(1148,116010759012502),(1149,1121528264047395029),(1151,8412692695292820635790),(1152,2213861520664204460058),(1153,995410430440046736),(1154,269902968788123804504984715298),(1156,172635338391578),(1157,1441214007528063023),(1158,1080949679992873053),(1159,3506304),(1160,1080969474155085885),(1161,75264635367607107359219900),(1162,1585329197751664657),(1163,113811266068646),(1164,49483862171671),(1165,1360145914559586318),(1166,124523824041332732282282032),(1167,932354531118497878),(1168,11437526296992653131814),(1169,114363102494918),(1170,29922832695026112912244742),(1171,132506722082992),(1172,118211527385238),(1173,72846267160992591470190726),(1175,1121528814205984944),(1176,8523422700980246069390),(1177,1044962122311065775),(1178,559606930624056423382736355374),(1179,11142869348493644128270),(1180,819733752497750062),(1181,6715272446999947296814),(1182,3514721),(1183,3579082729848245289008),(1184,136904701575337),(1185,24181431311148993462222862),(1186,3449143),(1187,100949475383920686996774982),(1188,12885958762),(1189,3416379),(1190,12885958746),(1191,864771402066083904),(1192,1040449725382910154),(1193,78621121822766),(1194,1080926589241925649),(1195,3481903),(1196,13355960682703672369199),(1197,657604169670852686),(1198,78621524475950),(1199,132505111232685),(1200,3383607),(1201,118207634554904),(1202,100949106403997718168084494),(1203,3449175),(1204,113809789468811),(1205,1040455772025577647),(1206,1693423836756484184),(1207,1040432131183337622),(1208,1117010367546597430),(1209,2892119),(1210,1116998272918749241),(1211,1040455773166624934),(1212,113811266068650),(1213,14315123807345938333762),(1214,8486326528305781686415),(1215,864771402401169472),(1216,824241204979908742),(1217,96217603424395),(1218,113811198787734),(1219,1085473625686343855),(1220,100059182391339),(1221,3383631),(1222,2892111),(1223,3416411),(1224,2842967),(1225,34760011924706101771681818),(1226,16644055153),(1227,16644571265),(1228,136351656714294),(1229,1040432130981970062),(1230,66526963761232),(1231,126450683011155),(1232,85769557909565),(1233,13208413754460270542886),(1234,63228831621216),(1235,136354877939814),(1236,116010826260627),(1237,864787346192810134),(1238,972895731307700371),(1239,9150670557827942449320),(1240,16443138194),(1241,16644964481),(1242,16711983288),(1243,132505715417264),(1244,8855414550312466382990),(1245,8855396535914359996560),(1246,11806492703664302841873),(1247,3449203),(1248,932356736584630410),(1249,113812742193290),(1250,132502963200105),(1251,7084382987553988771984),(1252,1035927975893524519),(1253,100616455241779),(1254,125908511481958),(1255,1558296054712647709),(1256,100952906816085069752877070),(1257,113812742193233),(1258,1855553419583356957),(1259,69519876230419213707763783),(1260,1072111387911986405949902807054),(1261,1121528814205796553),(1262,828762948562706598),(1263,3416435),(1264,1360145914492403726),(1265,66526896463929),(1266,136345884762167),(1267,2941243),(1268,936862532081139847),(1269,5387070839943407804471),(1270,11437765008663691845682),(1271,136343804387383),(1272,176475643133978),(1273,136351119769643),(1274,15369502849),(1275,118207567044679),(1276,1040432681274695830),(1278,10335928343),(1279,13208332681418425950255),(1280,69823804979453883109982342),(1281,8486367035408291201062),(1282,11806492734451232464944),(1283,932357286340444298),(1284,702641815749214231),(1285,1121528813870317752),(1286,1666395090623021111),(1287,127008760782983),(1288,136355885293748),(1289,3481963),(1290,13872496542763753201720),(1291,1049465171377447046),(1293,96218677321870),(1294,132502896590993),(1295,1414193508939915290),(1296,96217603334167),(1297,3416427),(1298,792729753228730503),(1299,1085482423054499996),(1300,1085473625686335657),(1301,1116998273120690314),(1302,127008962429102),(1303,35063092006408789468790858),(1306,8486452634044761030790),(1307,1035947225669755014),(1308,936862535235256395),(1309,12322906976431257542726),(1310,827042477460455760500823244872),(1311,972895730905047175),(1312,1080959577744744497),(1313,1080943079768596527),(1314,1396207697464320022),(1315,136905573990505),(1316,544997681681326127),(1317,1080980472493310064),(1318,111225898279992691517685777),(1319,8486470663288824971398),(1320,4722830383870988599310),(1321,936862535235461255),(1322,1080959577744998449),(1323,8486326530506415587462),(1324,1040449725315760270),(1325,118211594215559),(1326,1026942225639629000),(1327,8412710711340798976150),(1328,113809789468807),(1329,114363102478511),(1330,12322934001327489499150),(1331,118211594494102),(1332,7121276478999942758446),(1333,74962293209726508034818248),(1334,50348242756843389221265754395991293977),(1335,797233348962942992),(1336,1026938926433427591),(1337,16624574910307145563291670),(1338,8486466157489234174016),(1339,16107700353),(1340,1035933475129811008),(1341,8486326528305781686406),(1342,136904768684149),(1343,136903694680169),(1344,136903694032953),(1345,963886330949066886),(1346,119310837670039),(1347,136905573990569),(1348,1121528812863414441),(1349,101167352160403),(1350,576511335945879578),(1351,123616539322239865447612450),(1352,916185041101089603360561643547),(1353,73752592532275843088703636),(1354,1085497268139204777),(1355,38689205292383034577305622),(1356,69823878608786598065922194),(1357,8892375597952793968813),(1358,1040449725517127830),(1359,114363102093451),(1360,123314123386405014953541657),(1361,35063091961364546388115530),(1362,26599578134316626766872598),(1363,1085494518957400233),(1364,13577348635934797389872),(1365,1035925232752582790),(1366,114363101986891),(1367,9187577559523492823249),(1368,29319661219450040407744537),(1369,13208332681419566997542),(1370,70372099964954),(1371,576491542320398358),(1372,4722911466257004249113),(1373,132506990485703),(1374,8486475169637500305608),(1375,114363102478471),(1376,9150620988537844391975),(1378,1121523865061089449),(1379,8486331036855090659496),(1380,13208413754460270772294),(1381,824256049930616982),(1382,8892357580805170086086),(1383,1116998272918487097),(1384,9150512902143969075257),(1385,1121523315976364201),(1386,8560329705974331457736),(1387,1040455772629491847),(1388,70372771053594),(1389,1121530463808970968),(1390,1080992019110232231),(1391,11806425149669825175577),(1392,864757655418904640),(1393,1639371844329545772),(1394,136903694680245),(1395,1085481871218172070),(1396,106114683740217),(1397,72846488431799447537066040),(1398,14832705692),(1399,1040450275608510671),(1400,1121528814205984976),(1401,100953275899619970961244239),(1402,74960116241692341310070841),(1403,1121530462130938039),(1404,810743601982406702),(1405,2891904),(1406,10470252679),(1408,1878060425422848074),(1409,8486331036855090684078),(1410,12322888955985366491143),(1412,2170475350252355925755882562535503),(1413,70375254491224),(1414,69521130771167260804972683),(1416,16616688715104353167133541411229655046),(1417,96768768565387),(1418,1666466560019808338),(1419,10847144907794660253719),(1420,1080962878159519856),(1421,2271889873848535090615370251567138),(1422,2974039),(1423,576949579437753854169768378502),(1424,1441222253865246745),(1425,118761685434451),(1426,1121523865061171383),(1427,1121515066753458342),(1429,941365585509941441),(1430,14564376781),(1431,927808048926826553),(1432,1080977166776877137),(1433,125359158263965),(1434,1666456664415027250),(1435,16644776141),(1436,13651108582384393183287),(1437,136904768422069),(1438,53330676416541),(1439,122105197364106410166902818),(1440,118761685942470),(1441,1085494518957547718),(1443,122105197422654854925770786),(1445,132506990485680),(1446,1085495067505336465),(1447,2596448045215476163395107301294146),(1448,1504253408134668358),(1449,8296332496021207130562548075782162),(1450,74960485185556818520588310),(1451,1002761658545695085601533558850),(1452,8412584591307564245134),(1453,297137347494716231541116469282),(1454,127008761258150),(1455,101167351947411),(1456,544757697290793402271590924428),(1457,14430118089),(1458,569510453225812301814404939823),(1459,118761684885527),(1460,132506721296433),(1461,27203930336646697224339496),(1462,74962256293718159898493070),(1463,819754099772031030),(1464,8560329705972183711912),(1465,100616455241874),(1466,15503646855),(1467,1121523315238314134),(1468,136905572950073),(1469,1441253594174595120),(1470,594245071879327059109264850984),(1471,1121521666105204940),(1472,6715258910908740976686),(1473,8560329705974532849870),(1474,14942272563556993163270),(1475,136904768413877),(1476,911193692718559914615343013959),(1477,576524531696156754),(1478,96718788444595699669467183),(1479,1044962122311327951),(1481,411078048925814595148352666896638757109794),(1482,1026919682966642856),(1483,4722803382067185467421),(1484,1085463728873414798),(1485,75264524628593670587252920),(1486,1085463729074946190),(1487,136903627759817),(1488,8486322025257252274310),(1489,864795044720591016),(1490,123616834470152191827386402),(1491,819750800968704143),(1492,7464543302034975121872213387386988),(1493,972895731106373779),(1495,1085492868750647503),(1497,68915892971992665942253714),(1498,932341891634348177),(1499,8707800051580771631158),(1500,108203104088588605979025455),(1501,96218408665226),(1502,132504104140906),(1503,1630361895557480459),(1504,114363102445713),(1505,1085463728604979342),(1506,14564352146),(1507,8523373161384344993938),(1509,1044962122311000233),(1510,114363102445743),(1512,1049465169229701254),(1513,1040428282691272873),(1514,132505111339181),(1515,8412526042313250930856),(1517,1666395641519816759),(1518,1630433364417462314),(1519,1396179110161997846),(1520,1117025214175502509),(1522,136353267327054),(1523,4722659249833994698778),(1524,864790096045736000),(1525,968389931650171026),(1526,1116991675178483841),(1527,96218408771726),(1528,864749957629435968),(1529,2089335797133173826439968242941962),(1530,99517547561103),(1531,126456723152998),(1532,113812742463626),(1533,15369437304),(1534,8855432564711244300430),(1535,8523413693231168536710),(1536,8486466149785069477952),(1537,12416573609),(1538,1878064824006098994),(1539,106110926061674),(1540,4361238061868040971532107659731082),(1541,1116978476005138460),(1542,136345952141401),(1543,569517405582648583514662027398),(1544,136351119843371),(1545,16644055130),(1546,896302744545095595916033155121),(1547,9187582063122516156623),(1548,968374534997622918),(1549,1914089222441812010),(1551,62266099870727869073277062),(1552,487301631484064890391735115939970007236679),(1553,436884901674221593),(1554,8486321992267675230262),(1555,127008962691278),(1556,1040455770549117063),(1557,96768768532615),(1558,9187577558973266985127),(1559,117112015798416),(1560,1585329197751697487),(1561,1540348726412509251),(1562,576514084724932637),(1564,106394622638968623977996380),(1565,53332488683585),(1566,1121526065158389941),(1567,172636010537010),(1568,69521204589671502350762184),(1569,131957033476281),(1570,1630362445917470767),(1571,127008760971369),(1572,1099008064873668765),(1573,1121502422369714342),(1574,576523978249003034),(1575,118761685573767),(1576,1117024664621293736),(1577,828762946549137542),(1578,16643727447),(1579,69521167655635563243274390),(1580,16644751449),(1581,963883576465236046),(1582,968375087236817043),(1583,8597218685024632193230),(1584,14362165337),(1585,7651139671),(1586,106115221545133),(1587,96768768655499),(1588,101167352152230),(1589,128104850071694),(1590,136347495292971),(1591,113812943519882),(1592,1121514518809747640),(1593,127557711626329),(1594,576522881220673615),(1595,8855364996965891448886),(1596,1441205211435073592),(1597,131957301805227),(1598,106111530057825),(1599,792726998207307791),(1600,13208386729564038815782),(1601,85771974459527),(1602,128106460790951),(1603,1932092624492609558),(1604,112443752355270242096021554),(1605,106115221594288),(1606,106115154485424),(1607,68915892985501815422681256),(1608,7600761199081552486428),(1609,130303940485286),(1610,15906463915),(1611,11142315362309238030383),(1612,1116998823144915064),(1613,13208337187767973437478),(1614,96768767614991),(1615,1103483076057677966),(1616,8486331036855224877224),(1617,16175112368),(1619,8523413690482456576143),(1620,13892706350),(1621,614091105974070521880817033383),(1622,131948911910955),(1623,75264635363083714307678375),(1624,69521130766659259036942470),(1625,69521130766646064897409158),(1627,75264635363083714307678358),(1628,8412544060559849750675),(1629,96768164479022),(1630,936862535235526801),(1631,1121530463808970936),(1632,1035927981128999055),(1633,132505044328583),(1634,6789226077373867409555),(1635,932346290217803914),(1636,8597218666330316988586),(1637,927820695659610193),(1638,6789226069126523469958),(1639,828762948898177171),(1640,1121523862846480534),(1641,1103487474238668968),(1642,8412526041763293757582),(1643,1950121864328568870),(1644,1116991675178483832),(1645,100615649910926),(1646,12618536779965952360470),(1647,1540348726748053526),(1648,32342123342444149682331662),(1649,8855414554161495736464),(1650,13355924648408021327914),(1651,105563519320203),(1652,1117027412192166038),(1653,9150634513636217192623),(1654,13651113095330339184727),(1655,1049439880529477801),(1656,124806650757288),(1657,74962256293718160435437736),(1658,1026919682631073959),(1659,8412526040113757872262),(1660,927820695726858321),(1662,1121502422705234089),(1663,108203325485551235583762502),(1664,1080963428250927248),(1665,14362230873),(1666,1558298803491717149),(1667,96768768688167),(1668,15200693639617891115056),(1669,1040432681274720431),(1670,114363102224523),(1671,1040449723772100783),(1672,75264635255001721230229672),(1673,16174817385),(1674,98967590600810),(1675,132504104665261),(1676,8486430115490425069607),(1677,503637843795665278203456558679590902759458),(1678,8855473044873370263623),(1679,1085473625216540847),(1680,153824247165813226898073070772647151149090),(1681,66528104685657),(1682,111230326070596805665177648),(1683,1117005963795832910),(1684,10884029392041627942946),(1685,136347093049433),(1686,12987084341976249262157),(1687,3539072),(1688,70373106712624),(1689,70373106745400),(1690,136903694672053),(1691,117660630130774),(1692,97315369525304),(1693,100617193644201),(1694,11142090152090762821673),(1695,1035883995898519639),(1696,136347092787257),(1697,1445718706331508762),(1698,132506722214096),(1699,117269494126181939113377821),(1700,927820694115704847),(1701,6789212565475876470904),(1702,1121528813870317781),(1703,927820695726727249),(1704,118209849516210),(1705,1121528261564096681),(1706,127006546518185),(1707,1040450275608486038),(1708,8412544060560386654376),(1709,9003074082840069505181),(1710,69521167655635012883234963),(1711,13429720619804533293099),(1712,69823878775441777262977166),(1713,136349911556124),(1714,8855306450726129352848),(1715,8855504605810728960144),(1716,1035937327380496551),(1717,510086913525598023529067053190),(1718,1080981565830078553),(1719,8855139796093801996316),(1720,963856088674541596),(1721,118207567044691),(1722,9150512881256066572303),(1723,702640713217318928),(1724,411078048925822023393198867443441444667426),(1725,1044953873759264896),(1727,106115154436265),(1728,1085463729074946187),(1729,134155184078957),(1730,576519579531337754),(1731,38689795628726339617996814),(1733,513463688196710448),(1734,103370241644737440403423254),(1735,614087779804550414239657631808),(1736,524950051904160597630254235795),(1737,1080978823225868465),(1738,4722884447410435317786),(1739,12765664862997775466522),(1740,2332742055024220923773504356761679),(1742,101251780625803937663565903),(1743,7933036814229268684846),(1745,864790096045736065),(1748,7933036814229268979878),(1749,9003074067446369722512),(1750,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a842898c9d07c9 0x339437786f30e4a 0x15a2071c3ab09da 0xeac27680e30396) (w 0x1dac07a87fa81c7 0x7cc0f5830a87df 0x16fe0f78ace8ad3 0x176e292835b07d1)) (q (w 0x260a34ec2731549 0x9cc48046b18356 0x1af61d588248d73 0x174a35fc933016d) (w 0x1ec4a146c38bba 0x1b8e1ad8b408dc3 0x2b6c378cc5f0ba5 0x14ec21888b28deb))) (q (q (w 0x17742ef8abb157a 0x1bc24180210dea 0x13cc2428109132e 0x10ac53b806f006e) (w 0x177c37a4431886a 0xfaa3d3c06f0042 0x18ca218c94d0862 0x95a319c99700de)) (q (w 0x25242d78ce104d2 0x89426c80b70ba6 0x18cc2c6858f07fa 0x27d44cb8a7700de) (w 0x31042204633929a 0x2d9421f81328fb3 0x1cac19280b71a6e 0xff42c58da301c6)))) (q (q (q (w 0x17ac16083690532 0x1f641a985af1736 0x1bc01089491b3a 0x16dc4fa84310ade) (w 0x151c2a28527129a 0x29dc319853b17ee 0x1f62071c99707d6 0x116c3ec41338b5e)) (q (w 0x18cc2a2853b01c6 0x265c53b806f0042 0x12ec1b38b8481c7 0x1c6c28888b7116a) (w 0x1bcc2d687250d82 0x13b42a98a2f0dde 0x2fdc224828307d6 0x151c29d83591b46))) (q (q (w 0x27d453b85270a8a 0x25241d589970b6e 0x13b453e8a2e86cf 0x265c03783eb0756) (w 0xd641bb844086d3 0xda45fb8d4d0a3a 0x15944a4836709e6 0x1bc071855b0ace)) (q (w 0x27d44cb843114ee 0x177456d40e3929a 0x8941fe829486cf 0x368c12280b704ae) (w 0x16c429d85d90382 0x2bc4134892f15b6 0x1bc4cb8d4d06ce 0x1b6a14ac9f514ee))))) (q (q (q (q (w 0xf0c28881a51602 0x34dc39583631612 0x16442938c5f1b3a 0x10c403780210b1a) (w 0x2524276894d0756 0x38c1f5829517ee 0x1cac69b41a594ee 0x1bc0108c5f1b3a)) (q (w 0x95c1f6436797ee 0x368c2d780b705a2 0x30f42e9822509b2 0x29dc03783670b1e) (w 0x10c40d283fd132e 0xfac14a8949129a 0x7d42ec41a581c6 0x2a244cb85b700de))) (q (q (w 0x15bc03781a50a8e 0x69653b8997052a 0x34dc2d28a471b31 0x69425e87a71546) (w 0x1bc4a483ab09da 0xa545fb894d0862 0x29dc4cb80e307d6 0xd8c37a8d36834b)) (q (w 0x169437787250a22 0xda451785530a4e 0x156c4a483ab09da 0xfac14a8bf7034a) (w 0x844cb894d01c6 0x862188a7700de 0x276a037c2330c0d 0x15142c940e38ace)))) (q (q (q (w 0x31242d782d0834b 0x33c0a441f58ace 0x3c005809b14ae 0x300c05b409b81fe) (w 0x2a2119c2c104ea 0x115442640218042 0x26f433b864509e6 0x1d3411282450fca)) (q (w 0x1edc2b382d1125e 0x14ec6a68021102e 0xb0456d85b11282 0x37c3e440a99416) (w 0x4c008800d0aca 0x2ebc0ff8af119e2 0x250428385b10152 0x1632054cadb1a9a))) (q (q (w 0x1ca42a942578d86 0x1ccc3928a230a22 0x1fb446e84ed0e6a 0x842ad85671a2a) (w 0xa5612b85470a4e 0x61c2bd8b7b18a5 0x1cd433b87250a26 0x149c0108af911b6)) (q (w 0x2fa400680110026 0x2f32168c8dd09da 0x1cd4392851106b6 0x237427685270042) (w 0x4c006870505a2 0x15bc36985470022 0x89412b85470fda 0x3442168c2950b22)))))) (q (q (q (q (q (w 0xed432983590b5e 0x23c54f83f7161a 0x151c2a286d302d6 0xf3a1b3c2d104ae) (w 0x2aac63487d11756 0x151c17a43698b22 0xfc4068814885eb 0x285c0808b41090a)) (q (w 0x177c1ac83db07f2 0x1b4c17a85d70b5e 0x24dc038854503fa 0xda405b873712ae) (w 0x2f5412b824506ce 0xa542c8822505a2 0x13b440842f58042 0xd9e28a8511030e))) (q (q (w 0x208c4058c230ef5 0xd9c406436990f6 0xda41bbc515030e 0x24dc03883f906b6) (w 0x1cd439b872512ae 0x95c2938021016e 0xb442c88245044a 0xf3c58143eb852a)) (q (w 0x1644328824517aa 0xbd400583eb04fe 0xa5612b829505a2 0x10fc0b68a9f12d1) (w 0xcac49184671526 0xd642c3829b0bc6 0x175c36985450aca 0xb4612b82950b62)))) (q (q (q (w 0xda41ad872506ed 0x2dc04483f90e6a 0x16441128da904c2 0xf3c32881a905a2) (w 0x5d42a385270042 0x16c42eb829905d2 0x11e212bc257052a 0x2a412b4295886a)) (q (w 0x20743c3879684af 0xb4636e82998042 0x2ebc59985af1225 0x141c60b42f5883a) (w 0x2fa447980148657 0x5ac0108013001a 0xbd425e82d0801b 0x2a1c1608ba31226))) (q (q (w 0x236c19586770bae 0xb4638883fd0042 0x281a17acdab17ad 0xda634a80310012) (w 0xdde005810516e5 0xee42ff89ad1831 0xf3c6d58010879f 0x174c544836906ee)) (q (w 0x32008c5d705d2 0x36ac3a1400d81fe 0x23c04a800d0e76 0x2ebc17a80b70022) (w 0x1c4420c841d0842 0x174c2c58aaf1512 0xb442eb82e90582 0x3605482570656))))) (q (q (q (q (w 0x10d442081090909 0x236c4ea40118856 0x15141608c490f22 0x1edc2b385d30bae) (w 0x1cd212bca891a6a 0x2e2a168c59d137e 0x213442184ed0022 0x8412b85a510a2)) (q (w 0x2a4006884b102e 0x10ac37a88408023 0x16742d18b390b4a 0x9cc2768735137e) (w 0x212c426884310a2 0x2a400680110ffe 0x236c38040a98042 0xe5428e42578b06))) (q (q (w 0xd8428842f595aa 0xda6568881686c3 0x1cdc69887030b81 0xf3e1178d30872b) (w 0x232a1f5cc050e65 0x1a7c39b43ed8042 0x10c6210859087e3 0x242a220c6d90e6d)) (q (w 0x14fc2c944558cee 0x174c66985d888cf 0x15ee509873689b3 0x170610f8cc10439) (w 0x61c155865f1a5d 0x1a5620284e88c67 0x2c6a361c4c30971 0x13d411046d9836e)))) (q (q (q (w 0x13c236dc09917f2 0x149c46a42a7854e 0x13c62c8858d044a 0x4fc17dc2fb1a2d) (w 0x11061d584408ddf 0x12ea37ac7f90ff5 0x2034382c4350756 0x1a32394c8030ffe)) (q (w 0x1caa39dc48d091e 0x1c8434147a787e2 0x17dc6c347c98cee 0x1b0e09386c28fa3) (w 0x1f96093831515b1 0xfb6193831507d9 0xd8c3fccc87121d 0x1a7621a869c9167))) (q (q (w 0xa3225bcb23096d 0x283c4cd48b58782 0x15ee2bd8558916f 0x2e3c52c858b05c1) (w 0xb86046810907a6 0x26ba46acab90ee9 0x25d247ec16f0ace 0x27c2480c2c10676)) (q (w 0x2ad2483c299062a 0x8bc106492d84e6 0x1cf4169875e9287 0x1540d589849293) (w 0xd0c2a98838929b 0xb2c3c04997867e 0x26be0ea8610935b 0xb423a1c2450e85))))))) (q (q (q (q (q (q (w 0xc6c42042d189da 0x210c428884d1096 0x26964d2887a9083 0xa524eac4930e79) (w 0x363440c429586c6 0x17e02f886e93e3 0x22cc3a749f590e6 0x84487474f8eae)) (q (w 0x281e6b6887e93f7 0x27d62cf843513e9 0x1112207c40f1085 0x11165e285d708ba) (w 0x285e3338ccb10fd 0x336453485f30691 0x286617582e70e16 0x2f92517c1bb18d1))) (q (q (w 0x10241f34a31827e 0x28ce1c88b5a8813 0x2ffc0048a0f1775 0x26dc2544a47833a) (w 0x29a665f8a0b08c6 0x11de24980f508ed 0x2a7a027c009009d 0x28da53bcb13015a)) (q (w 0x31946a54a7d88fe 0xaec65b8193052e 0x1dc17685b7057a 0x1dc1768c64950f) (w 0x32bc2d887b69527 0x2a4c03b82ed0326 0x2a7e30485489527 0xa5c54285d50742)))) (q (q (q (w 0x26d41238bb3164e 0x1dc62580cb05da 0x2a8c079833a9547 0x2a1c03b82ed1526) (w 0x2f5c0c9836a9527 0x3cc2f08cae9547 0x2a9603b82ed0676 0xde40af8ce31a19)) (q (w 0x26411189b9005e 0x2e1c1d0815f8a92 0x312c63480cb164e 0x2d62557c07705da) (w 0x2abc65782170b62 0x93403b82ed136a 0x2a1c5498aa5048e 0xfec1e683f8950f))) (q (q (w 0x175428d89b8879b 0x2a4e03b82ed15ee 0x26e46b083730951 0xf34214437388c6) (w 0x35ec2a0851b07f2 0x33dc1298a9306e6 0xbb44da8b030376 0xad615a802d00ee)) (q (w 0x21fc2c1814f1159 0xfe41fe88db0e02 0xd246bd85270a36 0xdcc5494429816e) (w 0xbb44da8429029e 0x1784616437380ee 0xbb415a833b06e6 0xa7c54942b580ee))))) (q (q (q (q (w 0x5c40d3814f00ee 0xa7e0a3802d056a 0xbb43218d0118d1 0x3cc14f814f00ee) (w 0x3ce14f807705da 0x252c186812710cd 0x21f40ea820d0c8e 0x26ba14fc3490f2e)) (q (w 0x53414f42b582fa 0x99c15e817d115a 0x1dc17680f30576 0x53c05b834910fe) (w 0x3cc1a4884481e7 0x392079ca87016e 0x2b9415184650182 0x190a060c5b1063a))) (q (q (w 0x26ca14fc31f04a6 0x264a1b9c0f31aa6 0x26cc079442986b6 0xe84667815e88c7) (w 0x2e1c5728cb7195e 0x57e1768d650b62 0x10d415d810910c1 0x49c1868d0504ce)) (q (w 0x191c3d0894b131e 0x894656820d029a 0x31940be8643016e 0x57c58c8c69063e) (w 0xbb443888a710fe 0x118c1b9814f109e 0x297445c83f28bc3 0x24221f9c5cb0bd6)))) (q (q (q (w 0x191c09382bb1296 0xf341068797028e 0x219c1ac81d5029a 0x2dc17689b510fa) (w 0xfcc57b85af02fa 0x359463489b50a36 0x89427980df05da 0x16bc25443f38c86)) (q (w 0xfcc2ea8b25171e 0x33dc18f86431ace 0x328427981a101be 0xbb46b289b518d2) (w 0x118c1b9814f108a 0x3ce07985e10bee 0x32bc1d08a85153d 0x16c45c38ae5196e))) (q (q (w 0xbb463287b707e7 0x6740af8c688bc3 0x9e46ac415f85da 0x3cc63285e102be) (w 0xbb44da8373029e 0x35a452940f388c6 0x17cc3af415f834e 0x4fc4f941a78ea6)) (q (w 0x13d42c583f886e7 0xaec15c80bf028e 0x21d2231c33b027e 0x99c18685e1824e) (w 0x83c323894b08c6 0x4fc64c833b044a 0x42426b886488c7 0x13d41d182bd01d6)))))) (q (q (q (q (q (w 0x130c1fc83f706b6 0x1c405f88750b16 0x17cc64c833b08c6 0x118e09f807718fa) (w 0x135e0b88cef017d 0x17cc3d2837308c6 0x286403b814d016e 0x135c0794373827e)) (q (w 0x51c662895a88c7 0x156458e8cde9213 0x42402d8c590746 0x5b415e80eb0286) (w 0x16e5558909199e 0x50e04a81051905 0x21f444089a500b5 0x215c62c806c80b7))) (q (q (w 0xfdc1ad83790746 0x219c4ad858b07f2 0x50c02d8a8b017e 0x118c3858c8d04be) (w 0x77c1b988810f2e 0x1dc608814d1432 0xd202dc0f3027e 0x1ab403686b50752)) (q (w 0x215c62c80eb06b6 0x194c01ac14907f6 0x21dc01d8049009a 0x1263ba88330f82) (w 0x16402a8a590069 0x219c3a98049040a 0x220443e87970eea 0xec43b87c11066)))) (q (q (q (w 0x5bc0bb81750f52 0x219462c8428806b 0x81201dca5907f6 0x130c01d804d00b2) (w 0x31f43d28875024e 0x1ac3d480350be6 0x257c16084310832 0x9542b388fd063e)) (q (w 0x5d40b781771a2e 0x4fc03b814d00b6 0x28c41a4403581e6 0x3cc05b8035108a) (w 0x28c409f8076806b 0x329c110403b81e6 0x23f44af819d09e6 0xb9c17682eb17ae))) (q (q (w 0x323a024c24f1946 0x124651805b98ca 0x5bc5514049849e 0x93c651804902e2) (w 0xd607980350076 0x206a01dc51b15b9 0x208c40c88290636 0xb444144049904a)) (q (w 0x1ae01088251046 0x1392036caa10f01 0x124427440f38922 0x8162a385928287) (w 0x361ee8b7f0019 0x1f9a12ac2cb0ef9 0x8bc65642d18a0a 0xdce63e802085d7))))) (q (q (q (q (w 0x82054c13f0151 0x17e424a44299462 0x12560ee8d8088c7 0x1a5228dc2ed1431) (w 0x17cc06445f98bee 0x1a562fb8d088193 0x363a369c6d314d5 0x55c0ed47a98042)) (q (w 0x1b6627d86d883b7 0x1fa3f3c0991965 0x1594201407f8be2 0x189e2fd86268807) (w 0x357a484c02116a9 0xbc4060495b83d6 0x4ce2e581328183 0xcc2278c5f509e1))) (q (q (w 0x29f2198c3270042 0x16dc06445f5805e 0x17c62f886cc8193 0x9e2366c0211405) (w 0x17dc63a427985d2 0x40e0818d5c935f 0x1fd2142c5fb0509 0x283c1bc80091ac2)) (q (w 0xfda2fdca0112ee 0x84a1aec8bd06ba 0x1e5a45ec5570dda 0x29b41074a03824e) (w 0x1e5c3ba807b024e 0x89412f814d0ea6 0x219c01a82e7191a 0x135c38542e7816e)))) (q (q (q (w 0x53c61744d79a2e 0x17ac2da833912be 0x135c28d83350ace 0x26cc4408c1105ce) (w 0xd41ee80770be6 0x319c3ea8ce88a37 0x159c0ce8a470bd6 0x2a8c19a8a1997c2)) (q (w 0x35fc1278c8d00b6 0x17cc43c84f30a36 0xd41ee80771366 0x884055842680b7) (w 0x32ac1ea8b4b0b22 0x140c01a83dd049e 0x178c03b89b3017e 0xf545a58b2a8157))) (q (q (w 0x135c385833912be 0x28a40558c1105ce 0x220402d85e30bce 0x26cc01a83dd1106) (w 0x1b0c267405b80ee 0x1d7a173c69b131e 0xeac2f986af029e 0xcd40a78d74866b)) (q (w 0xeac2f983dd05ce 0x323450c8bd685cf 0x35fc12780ab1932 0x21d460382e7016e) (w 0x13cc281805b0be6 0x1dc4ca89b3017e 0x15fa02dc03507ba 0x2e7405b40778ab6)))))))) (q (q (q (q (q (q (q (w 0x135e39684b88157 0x5bc28dcc651941 0x142402d82ed02ea 0x16c1768a2e8aff) (w 0xbb4634472d82e2 0x9e4385499580b6 0x2dc45682109433 0x193c4ca817d0326)) (q (w 0xf7466584db0d46 0x142450c8171006a 0x15fc0a7805b0bee 0x15fe1ee8cca89b7) (w 0x17dc3858d5510f5 0x352c67a82b89453 0x16c17685b717f6 0x12a42e385ea945f))) (q (q (w 0x171e02d82ed0d6e 0x171a35bca850c11 0x2b9418e82790a82 0x28a40b885b1170e) (w 0x136c234805b05da 0xf942f4887c89b7 0x17dc01a83dd1996 0x5f4108864d0d42)) (q (w 0xcec05b822518d2 0x5d414f831f18ca 0x136e02d82ed09b6 0x35aa01dc3990075) (w 0x5d46328c5716ea 0x42415d803507ba 0x28622e3c05b05da 0x6ec2e38263033a)))) (q (q (q (w 0xbb408482bd029e 0x26c53d426380b6 0x352c6aa81970326 0x98c3218c8d063e) (w 0x53c08482bb057a 0xbb42db803507ba 0x26e2fb885700b6 0x1ec3a9419389b6)) (q (w 0xd4632829f016e 0x28ba131c05b05da 0x4145ff429f9afe 0x28640ce89f909e6) (w 0x1d4c03d87eb1afe 0xd41ee8263029e 0x26c234805b05da 0x2c6204dc1930bee))) (q (q (w 0x2dc6328d7f07e6 0xbb401a83dd00f6 0x53c3ad419380b6 0x319414f41938326) (w 0x199a131c05b05da 0x49c1d584d7029e 0x21fc6038871121a 0x16c2db803507ba)) (q (w 0x64e04d8193026a 0x64c04d814d0f41 0x2b9435b82788137 0xaf401a83dd02e2) (w 0x28ba0c9c05b05da 0xbb439682790a36 0x64c517429f80b6 0xdc20c9cc65033a))))) (q (q (q (q (w 0x53c1b8c753115a 0x5f443f873712ae 0x26c05b89950692 0x32341318035191a) (w 0x16c1768192806b 0x64e01a829f0e5a 0x98e0c9814f1ac9 0x98c4ca82b510f9)) (q (w 0x26c0c980b70692 0x16c09f8035044a 0x16e1168752806b 0xfac4ef89f5133d) (w 0x2f2c0e18bd28137 0x98e5bf8ac48327 0x22a214fc1bb1595 0xad64078827059a))) (q (q (w 0xbb63bd86330ed1 0x332a1a4c9af1151 0x33921f9c3e514ca 0x349c2cc44db83aa) (w 0x212c427876f10a6 0x166629786d88a37 0x11ca2e3c24b0e85 0xb6c199463386c6)) (q (w 0x1a2c3468167174a 0x3d43bd46438226 0x1b6668e884e8d6f 0x1cb612682f11915) (w 0xf6623088b907b1 0xde01b8035000d 0x18cc23a86b71015 0x209c202881688c3)))) (q (q (q (w 0x81612582048c67 0x76a35bca411195 0xc24183804303ce 0x79e1608d5083b7) (w 0x15ca08bc38f022d 0xc2611381cd0626 0x17aa065c0cb0501 0x156c36947438f12)) (q (w 0x1e2600489c28da7 0x20944068a051149 0x84698881a8fd7 0x1cdc34f83e890af) (w 0xf961d583e4932b 0x267e3c88315102d 0xd2a4fac1d51099 0xb2c40d4a058776))) (q (q (w 0x118c15a4a198ee6 0x1d4215ac021065e 0x226a231c7590882 0x229c43888a10636) (w 0x154459c4a2990c2 0xfe40298162945f 0x1442328c65112a2 0xd244414a319842)) (q (w 0x26444e7434990a6 0x23ba4c8c4350d2e 0x21940be88ab06c6 0x8416081e7056e) (w 0x19f215bc0ff006a 0x2c2c4728c910986 0x134626887a48cfb 0x21960dc81b10a25)))))) (q (q (q (q (q (w 0x6961ac8baf0349 0x23924e7cc251019 0xc43c44a538922 0x1e2604c82231742) (w 0xeac0108c011329 0x18ba4cac81b104a 0x6ee3ee892f0376 0x29964158ae11339)) (q (w 0x2392535ccab0441 0xbc5b94a6d880e 0x4841338d8494fb 0x2a1e0828a61057e) (w 0x8440e867b11c9 0x2da545c3fd006a 0x8454340b18162 0x2a1e01a8825006a))) (q (q (w 0x6840cb8a8b02bd 0x253c0588207150e 0x2c601a8819006a 0x21a44488ced10b1) (w 0x1cca0afc4ff09f2 0xc6c3ac409b8136 0x50c43d41978eae 0x34c20a1c85d113e)) (q (w 0x245dd41a19482 0x244204bc0970336 0x34cc698822f0296 0x2dc01a80210342) (w 0xddc64f8c2c8343 0x68242cc095020a 0x2c05888590582 0x27a20d0c0970012)))) (q (q (q (w 0xc41bb4027804e 0x3ea42cc09507f2 0x26d465184e90582 0x122c5bf882110f2) (w 0xff401a8021147e 0x1d4a07dc8590832 0x8457d49e991e6 0x23cc39e4a3f806a)) (q (w 0x27a451f84e90926 0x10841fe80350042 0x2400580b110b2 0x3ec04b80b7006e) (w 0xf742458010947f 0x16142ea4a87806a 0xc3c599832b0bd6 0x1c9c1f688cb0f2e))) (q (q (w 0xb0454388e5083a 0x25c1a880b7147e 0x21641fe80fb0162 0xd4010800b0012) (w 0x15b6085856c81f7 0x3ee5ba80fb0342 0x209a0d0cbaf06a9 0x216640e8749122a)) (q (w 0x28fe01085f3180d 0x2e6c22e83b51599 0x2672543c9b50906 0x15321cac22f072a) (w 0x24c2545c51f038e 0x4bc37f4a938112 0xb846284a9f8262 0x2e3c50083d318d6))))) (q (q (q (q (w 0x33c43ee42e1820e 0xb41e34aa599ea 0xb64bb8a01174e 0x5aa555c3cd06b1) (w 0x5145078ba71306 0x273404c8d60941f 0x2ae64e685fa955f 0x2aae1bc89cd1555)) (q (w 0x18245ff800b14f9 0x34fc43d460989e6 0x5240a68afc94fb 0x1a645264ac3820e) (w 0x7dc1008cc88d33 0xce019807883ef 0x55c0ad8ce50f9d 0x2534170896880f3))) (q (q (w 0x25e436d85191626 0xda170cceb0132 0x22ac60488ef06c6 0x3fc69982b701a6) (w 0x66c046889f0dfe 0x87410f817d033a 0xd4010882b0392 0x25e44298303114a)) (q (w 0x34e4f981cb044a 0x27943c1811514d9 0x8740be82ab0562 0x204c112897910a6) (w 0x1e920e4cd2f0cbe 0x232a15bc14d0bc2 0xc0c3af8397044a 0xadc415802113e6)))) (q (q (q (w 0x232c06981c8872f 0xadc010882b072e 0xc0c18289f30396 0x55c0ad855481a7) (w 0x24c04686c68393 0xc0e35d88aa856f 0x2fa1cbc3731101 0x1b0c3d14519838e)) (q (w 0x130c0a687a28bc3 0x24f409f88ab01e6 0x318c48a46c7921e 0x53c3ae46db9102) (w 0x24f436388a70db6 0x22041cb8873121e 0x11dc27582ae8d8f 0xeca275c0f505a6))) (q (q (w 0x2c2c225843d000a 0x30d4682840d0826 0x1e8c3ae84c30f66 0x1b04448814d029e) (w 0x9c421e4005921e 0x104c6c28b0b0896 0x130c61a8d05081a 0x53c3d1875d024e)) (q (w 0xd44088891029a 0x21cc002890f0d82 0x9c604a8ac2800b 0xe5c3fb86c70009) (w 0x53c6a740059102 0xf740a687a3186a 0x21cc1cb80051102 0xece5568556800b))))))) (q (q (q (q (q (q (w 0x115c1c883ff0b31 0x23c4472829103da 0x34cc35d8d3111c2 0xb7c010883d0fae) (w 0x10f63c084a11052 0x1a2c550840111c9 0x8ac1888b470c0e 0xb2c6118d33044e)) (q (w 0x284c04483b28897 0x156c45181d50e6e 0xf3c45384210862 0x8441487f70596) (w 0x89461143b3800a 0x130422588510766 0x224441e87d7097e 0x1401088290fee))) (q (q (w 0x61c14382aa8767 0xe6c346889d0c0e 0xffc11282270456 0x126424f894507fa) (w 0x1b746118d331156 0x1f5c21e8b0b0e6a 0xf3c4538891107a 0x20a43c087f70596)) (q (w 0x2a2218c0050042 0x1aec58588ab0916 0x1fdc16583cf114e 0x10c400280211052) (w 0xece3c088730766 0x2c2c261814b0f45 0x10c643980050042 0x19dc34a83130c85)))) (q (q (q (w 0xf3c3dc88db05aa 0x224441e87d7045e 0x1441480210fee 0x112e250849f0932) (w 0x22ac2258011114d 0x10c42458c630942 0x2044002878107ba 0x122c48940118766)) (q (w 0x1b7447285af097a 0xc3c4af83fd04d2 0xccc63c88dd044a 0x224c16082e905de) (w 0x8446d86771052 0x2046504431800a 0x10f4455843111ba 0x4442880050ade))) (q (q (w 0x326a040c3b31022 0x110443185390412 0x18dc2ad82630dca 0x100444e85950806) (w 0x2a9c13484bd097e 0x228c2d78b0b11ca 0x2a242ea848b09e6 0x224c448883d0a8e)) (q (w 0x24f469687350e4a 0x22ac2b78021121e 0x20a43fb822b044a 0xeb44514263800a) (w 0x98c0408283051a 0x1cdc50987d7061e 0x15bc21e88ab0862 0x84487893d1a5a))))) (q (q (q (q (w 0xecc408801110a2 0x8ac113822510e6 0x20600288290fee 0x2c2c47284bf16ad) (w 0xb545a386071542 0x89c1158081065e 0x19dc448883d0fae 0x243c49e8d2d11b6)) (q (w 0x21cc41487810fee 0x14010801110a2 0x1418988288103 0x12fc200868c84c7) (w 0x34b45508b0b11ca 0x232a1d6c90f127a 0x20a43fb822704c6 0xcca131c0050042))) (q (q (w 0x1f5c30382d50102 0x22441d688db0cee 0x21cc0108263107a 0x20a43c0801110a2) (w 0xb6c6984081800a 0x318c22543b38456 0xecc04088a7135e 0x843fb801110a2)) (q (w 0x4600288290f02 0x46455083cb014d 0x243c2b086dd11ca 0x2c2c25f88728103) (w 0x10342098aa10d16 0x98c30381670102 0x20f43eb88f305aa 0x1d7411680211122)))) (q (q (q (w 0x1e043fb80051052 0x23cc3ae42638022 0x1e04008826305b6 0x1401088290fee) (w 0xf1448240059102 0x1e8c20b8c348023 0x21cc0a6875d1102 0x52c3ae4263829e)) (q (w 0x2684698823d05ab 0x2202131c2631052 0x20f46638cf90102 0x2063ae80051122) (w 0x18407385df0281 0x16bc040800f0262 0x9e446e8c69185a 0xb6c408860708a6))) (q (q (w 0x22443eb87810596 0x8f4199856f000a 0x18646d86770eba 0x12040c9ad1021) (w 0x342c40840e78132 0xf2e1608005135a 0x2044201cb871a81 0x91446e89ad0b0e)) (q (w 0x1412788290496 0x16c42a28d5a8863 0x224c3c082df1156 0x26b440884310806) (w 0x20a446e89a11a62 0x89412782450496 0x2202201c30f000a 0x181c2e580a9075a)))))) (q (q (q (q (q (w 0x1e0416f82db1156 0xb6e448883d0fae 0x227462f872b10c5 0xcac2e581330152) (w 0xb6c2e288ab0a76 0x228c2f585a510e6 0x16442938b3307fa 0x1a84449858f1696)) (q (w 0x4ce39a88d3121e 0x13a411b860700d9 0xff421088810eba 0xea442880e707ee) (w 0x20f43eb88730882 0xe8c451855b1122 0x228c2ab890f127a 0xc4c4d081330ab6))) (q (q (w 0x2b6418782870806 0x1b639b8a13156a 0x1e0400682df1155 0x21cc2208851117e) (w 0xe8c0368d310796 0x324c4518a250aae 0x4cc2ad85670aca 0x224c19383131342)) (q (w 0x1cdc509830f000a 0x2ad4201828704ce 0x14240bd406d95b2 0x324c2aa8a250352) (w 0x228c002855b0ace 0x12f436e88808267 0x4cc2c885eb07fa 0x9242d287150c72)))) (q (q (q (w 0x234c05f85270b8a 0xd439b8a130e6a 0x300c160813f1156 0x1b44148005130e) (w 0x2ad418782870806 0x5bc47a406d95b2 0x1b61cb806c8267 0x204468582791a81)) (q (w 0x34c413382c1135a 0x1b400288dd156a 0x5ee4148021044a 0x160c2458a7f1155) (w 0x1b2420b8915123a 0x20a469882c10e02 0x229c46d88810042 0x1d74010822500da))) (q (q (w 0x5ee0bd80050486 0x70469884530101 0x14010882902f6 0x14cc0b34081844a) (w 0x15a461e868b1156 0x160429383930ab6 0x183c25e84510b06 0x239436e87010d2a)) (q (w 0xdcc20b88db1a5e 0x224441e87d71102 0x29bc112806d114e 0x90446e8283064e) (w 0x2060028081048e 0xc3c19d82c104c5 0x1b4453808115b2 0x20f42508b4e8103))))) (q (q (q (q (w 0x245416a417b9122 0x8de46d86c91102 0x127c32183bd10e5 0x1f5c11b8c630932) (w 0x26844408891107a 0x229c46d86771052 0x229c44e888102f6 0x2b6418983110f02)) (q (w 0xe5c040882900da 0x29bc12789548103 0xbd20bdc0051052 0x25ba11bc1ff0a76) (w 0x1644e142498526 0x164637426387f6 0x2bca143c3850bfe 0x318c09788630202))) (q (q (w 0x87c4bc82b710a2 0x2d0216ac48b000a 0xd6c28482db91f6 0xe161d58a3b147a) (w 0x300c09086530351 0xec1bc85d90102 0x29c404c82630442 0xb540e5838510a2)) (q (w 0x218c455897b0d02 0x1e0463184a1093e 0x130426187a31146 0x144498891107a) (w 0x114424587370d3e 0x15bc1b988e50dba 0xdcc69588e48077 0xee01d88728103)))) (q (q (q (w 0x1b4094812b0c09 0x7416a868d0396 0xf9451d87a30716 0x1f5c43984c10986) (w 0x2a42288891107a 0x122c39b869f0102 0x229c1b986dd11ca 0x340a01dc8a30076)) (q (w 0x5f428a835b0fea 0x122c1b987350e4a 0x160c1788a7e80db 0x90412388a711ba) (w 0x236c3808005049e 0x8941b988e50916 0x2372094c0810076 0x149c0e185830a46))) (q (q (w 0x8940028ae50bb2 0x4a44148d310582 0x122c01d82250102 0xdcc46d870111ca) (w 0x2066c588108077 0x21441d180e707ed 0x1cdc50984410aae 0x24540d288a681cf)) (q (w 0x17ac3ae8d4f0b5e 0x5040fe820300c6 0x9fc06780c500d2 0x260a031c89302ea) (w 0x17ac2c38c531626 0x16c45c3827904f6 0xe9415d806311ba 0x4a6002845313f2))))))))) (q (q (q (q (q (q (q (q (w 0x161c10f8cb9056d 0x15f407388a70396 0x17ac293855b10e6 0x224c46e85b1170e) (w 0x228c25e88db0e02 0x125445340e7800a 0x52c07f806118a6 0x140ba8c690336)) (q (w 0x39c0318d0b00c3 0x1b2400284530252 0xc3c01d83fd11b6 0x12f469882c10516) (w 0x232c18989a11616 0x34c46a0808106e6 0x674030406386e6 0x34d42298c6911ba))) (q (q (w 0xc3c0028d231156 0x122c69882c10516 0x232c18989a100c6 0x3c036406186e6) (w 0x31a415d85271362 0x122c69a85d90bae 0xc0c00289f9113a 0x137469882c100c2)) (q (w 0x2041b9803b00c6 0x18e2c988a680c3 0x348c2e486270a4e 0xff41b9873511a6) (w 0x19e403082250076 0xf7c196406d9156 0x2061d183fd06b6 0xe3c24b829102d1)))) (q (q (q (w 0xcbc47885c503da 0x236c33b873511a6 0x21445da875c81cf 0x2b9c4538405082e) (w 0x1d72094c3fd000a 0x101420b8851197a 0x218a0b4c3fd000a 0x34d44288b7f06c6)) (q (w 0x159c2b28aa31246 0xd6c0b488a70b22 0x5f40ce889d0a2a 0x1c9400288930252) (w 0xec1fe83730e6a 0x14540be8ae68253 0x17040e585570102 0xe6c2ad88a3113a))) (q (q (w 0x1c9400282050b22 0xdcc39b8a130e6a 0x894094803b07fa 0xe8c2ab88a28103) (w 0x22c10f83f70396 0x105c2bb88510eba 0x1404088a7080a 0xff41b987371426)) (q (w 0x18a040c2250076 0x1b404085270af2 0x184112803b07fa 0x5442f0887280c3) (w 0x1d7404583f70746 0x229c202841710a2 0x1ccc4c78005027e 0x20a401d83fd06e6))))) (q (q (q (q (w 0x1284478406380c2 0xc7419d82c10f02 0x22ac1b9856711ba 0x164c293859100c6) (w 0xff4030882902f6 0x214420288a70076 0x21c635406d8076 0x1014453859300da)) (q (w 0xff400288511a9e 0x1b601d806102f6 0xde443184eb0f01 0x164c45389a3113a) (w 0xfe40be835b09ea 0x2514002808b0442 0xdcc39a872512ce 0xd4408817b07fa))) (q (q (w 0x18c45580611052 0xfe2040c06d0076 0x164a094c221190a 0x1d7420b88a719d6) (w 0x5ec031806d0102 0x1401d83fd00c2 0xee0948592800b 0x34ca002c0051101)) (q (w 0x18619380210b76 0xfa2031c099102d 0xd6c412881717e2 0x26401a87e112d6) (w 0x1c401087370d3e 0x1b601a87e109e6 0x25ac0ce8a85164d 0x1fe42458b268103)))) (q (q (q (w 0x8404089771032 0x674279896b06b6 0x20607580350fc2 0x162c1fb865317fd) (w 0x1645b980810a9a 0x2e54004800f00aa 0x58403682211776 0x13cc499819d1042)) (q (w 0x28aa036c0350fc2 0x2344cd4081806a 0x4a601a87e100da 0x2fa409480ff02d9) (w 0x67410e854d048a 0x1b427988b70326 0x1022094c0350fc2 0x205c3a481698d32))) (q (q (w 0x3fc4a780910106 0xa9409485b7126a 0x24cc29385090042 0x13cc45b896b06b6) (w 0x874112899b00e2 0xd43f0819d00da 0x1d240b480628107 0x2fa42e38243104e)) (q (w 0x20c4fc896f0526 0x8740c98071044a 0x149c1ad806d1336 0x84279893312d6) (w 0xd43f0819d1042 0x1b6458891a80c7 0x1a1c13784330b45 0xa3437b86f90bfa)))))) (q (q (q (q (q (w 0x7c40db85750ac6 0x18441c68041003a 0x34bc3278c810426 0x1ccc4ef873711da) (w 0x106276857b0782 0x28ea041c3790ca1 0x2314183409187e2 0x9cc32f860f1176)) (q (w 0x12fc260897a8253 0x5ee1178c9682db 0x17dc3c1813f0efd 0x17dc40241938be6) (w 0x64c3ba41a5901e 0x22b42f486e08327 0x21f43a9887f108a 0xa8a0fec0b7142e))) (q (q (w 0x17dc433420385e2 0x35dc272420590e2 0x3d466f426f922a 0x2354441427b8eea) (w 0xa8e2fb8a3e8527 0x21f215bc0f5000d 0xb560ea82a38546 0x82181c9610c45)) (q (w 0x230c5dc41938326 0x36e06d832d8c2e 0x137c4fe81210275 0x17405080a700e2) (w 0x3c4088810f059e 0x22543ed87a501da 0x17cc0c98949107e 0x1584155814d13ca)))) (q (q (q (w 0x1924326862b128a 0x97c112820d0c8e 0xa0c01a813f1332 0xd6c51c40a18042) (w 0x3c62798b70814f 0x43e0108503017d 0x44609f803505f5 0x9cc64089e7060d)) (q (w 0x186c18780050277 0x71c29f833b134e 0xd409f89990a4e 0x17cc05f802104b6) (w 0xbee01082a305aa 0xdce010853f017d 0x19b42c78a1317b9 0xc3c09d83070a4e))) (q (q (w 0x13b413982330676 0x14010825b0ade 0x20fc01a89990546 0x2b04010813f112a) (w 0xd417d8373134e 0x4ee010813f05aa 0x152c1cc841d06a9 0x4fc09d8429017e)) (q (w 0x31644c942338042 0x5343d284c3024e 0x1c09f88751106 0x68c1ad8021006a) (w 0x43c01680050e62 0xbe217dc021006a 0x161419d85eb0b66 0x2fc17d858b175e))))) (q (q (q (q (w 0x4fc64c810f006a 0x81c11984f30042 0x682119c13b0852 0x6862a5834f0732) (w 0x316407a82d30d39 0xd400389990326 0xc745f642fb8042 0xbea1a7c021063e)) (q (w 0x1427981a1005a 0x8cc2f980bf10ce 0x81c01a810f0276 0x43e010813f0852) (w 0x230438681a116d1 0xa8c2f982d310f2 0x64c21480351332 0x4ee010813f134e))) (q (q (w 0x2fb411280a114e5 0x9d41608d170676 0x61c09d883f112a 0x81c1388a01134e) (w 0x10a4151856f05aa 0x4fc4cc8273069e 0x2862798021006a 0x316417d8991099d)) (q (w 0x26640c9800701ea 0x2846098021006a 0x8409f810f097a 0x178c08740a1800a) (w 0x71c2f3833a8277 0x28412d813b152a 0x69a050c021021e 0x43e010807b029e)))) (q (q (q (w 0x13b410986ed0aa9 0xb544d38005030e 0x4fc01a89990546 0x1a842ed413b8042) (w 0x155c45e86f302fa 0xb542798c130756 0x8409f82a30142 0x2b0c17d413b8276)) (q (w 0x220c29281a30236 0xeac1f486af06b6 0x69c15180351826 0x4fc279800504be) (w 0x344c196411b8042 0xa8c103811b134e 0x193435080351332 0x1416a8225041e))) (q (q (w 0x8409f80a1021e 0xc340a68a028237 0x9cc1f286a30c1e 0x164460983fd05ce) (w 0x4fc08780351332 0x156c08d80050042 0xb54151810f0276 0x2860508021027e)) (q (w 0x8412d85190675 0x1e842fb8796821f 0x2c642fb870a8237 0x8412982590277) (w 0xb042d280da8343 0xcfc2b8827503f6 0x13ec51185590aaa 0x185c276832d0c8e))))))) (q (q (q (q (q (q (w 0x17dc44d40db8b6e 0x1fa428f41c790f6 0x8ce2fb884e83f7 0x53408d4253908a) (w 0x96e093820484b3 0x962138c14d0041 0x966050802104b6 0x138a173c3390041)) (q (w 0x7f450b85f7121a 0x1ab4003802d029e 0x81417385d70916 0x150c138800505aa) (w 0x81c51684f303f6 0xb9e0508021006a 0x285c0fe8a3b0465 0x8143478007005a))) (q (q (w 0xd451684f3000a 0x16c40d085a50042 0x5f4292835b05ce 0x1acc49e89bf041a) (w 0x19bc33589570d3e 0x150c12c830d0cda 0x9cc06d81c703f6 0x1411282d5006a)) (q (w 0x8410380a109e6 0x12dc2fb890c8343 0x2dc401685d103fa 0x22ec0758187038e) (w 0x19ac360894517be 0x46c12d830d0cde 0x9cc102814d029e 0x81c01a800509e6)))) (q (q (q (w 0x4ec0bb82c105aa 0x28401082f105e6 0x252c12d830c805b 0x3d41398bdf0cae) (w 0x53408d800503fb 0xb400382598042 0x68419d82c10326 0x28416a8021006a)) (q (w 0x8401a81a50546 0xd40d2402d8142 0x24920d0c0210142 0xb1400c80ed00e6) (w 0xac4109859d0452 0x5f42d2820d1176 0xb542a1851f0baa 0x8417981ad04e6))) (q (q (w 0x8a416288b48033 0x36c13a85590aaa 0x1d6c00c81c709da 0xb543e9888d1076) (w 0x6b415185b70142 0x36c00c81c6841b 0x8342fb88ad0ea6 0xa8c05082d5040e)) (q (w 0x284c4a289bf0326 0xc1c336866b12ae 0x14279813b04e6 0xc7c18780a105aa) (w 0x684010802d063a 0x640a780208033 0x4ea00cc0a11366 0xb601082f305e2))))) (q (q (q (q (w 0xd640a782e1185d 0xd414e85eb07aa 0x152c2c88ca3130e 0x93c087858f1696) (w 0x8400c80b71366 0x261c01a810f05f2 0x8400c80b71366 0x220c21f82fa8143)) (q (w 0x5145fa833501aa 0x72c10f8c7f028e 0x284c1d581a70aae 0x196c214814f0d3e) (w 0x32141ac88bb1246 0x14f42c28c1302fa 0x266405f8c93000a 0x328c15182c1006a))) (q (q (w 0x347c2b2855b049e 0x159c5f689870536 0x6405b80210142 0xf8c64940db9366) (w 0x8400c80b7006a 0x2dc010824f01b6 0x26cc05085670032 0x2572050c9b3021e)) (q (w 0x86c0a28af30466 0x3ac07a817d000e 0x197c34f8bdf1176 0xd40d287130e1e) (w 0x2dc4bc80210326 0x3540b540db8032 0x87c0468145028e 0x13b421581c71852)))) (q (q (q (w 0x3a406d859d0b3e 0x5d42d285af0b9e 0x25e450b8c650582 0x53c00c80b70482) (w 0xd409f81a504e6 0x341c45d40d58042 0xb040d287130cbe 0x2dc120803518ca)) (q (w 0x84050813f0032 0x129423d8d9081b7 0x14740a28147141e 0x8742e0821f1706) (w 0x31940ba82710ba2 0x28401a8cfd12f2 0x8400c80b70482 0x7f45178d9681d3))) (q (q (w 0x197400382050d82 0x32140a388bb090e 0x96c10e821f02fa 0x9c408d82a3034a) (w 0x36c0c98c650582 0x90401a85d3027e 0x2840108019016e 0x13cc13e80d501d2)) (q (w 0x5d413882a3000a 0x35601080a1006a 0x285c25c84e30bd1 0x19bc53186c1127a) (w 0x814576830d14ba 0x17ac12d84bd1172 0x46c151848b0b9e 0x53c632817704e2)))))) (q (q (q (q (q (w 0xb4400282730396 0x5d400c80b719fa 0xd4050813f034a 0x17a425d40db8042) (w 0x88421584c30132 0x3ac0be8485096e 0x1b044a28bdf1176 0xc34102866f0cd6)) (q (w 0xa8c12c800704b6 0xb0412082710236 0x6405b819318ca 0x28409f81a504e6) (w 0x1406d8021006a 0x21fa06ac0d50396 0x130c38085eb00ee 0x1de26b898b097a))) (q (q (w 0xd6c12983ab1476 0x285c0a4848900e2 0x39455780c3018e 0x80c06084650952) (w 0x1cb409f82710236 0x16c400c80b70042 0xf92060c5090142 0x285c12983ab00ee)) (q (w 0x33c0a4898500e2 0x152406080cb0502 0x175410285270742 0x16c409c822504b6) (w 0xb409d833b0e5a 0x2dc67e803501aa 0x9c408d82a30032 0x1de01080a1027e)))) (q (q (q (w 0x2fa050c021066e 0x2dc4d9834f0266 0x28401080770032 0x169409985d48183) (w 0x9cc33589bf0b3a 0x13cc0ca81c709da 0xc3c0028a1f0546 0x4ec0168019016e)) (q (w 0xc7418f80c1027e 0x96c050802100ee 0xc84060813f0236 0x69200cc02100ee) (w 0x8401a8999027e 0x8669780198032 0x1de158802d8cbe 0x243a050c0191719))) (q (q (w 0x6412b40c18032 0x9cc16181da8187 0x6419940c7836a 0x35600c84e88197) (w 0x172206dc01909c9 0x642e240e58032 0x43e00c858081d3 0x139a08dc0190af9)) (q (w 0x64197413b8032 0x5ae00c8582828b 0x2c2a0c9c019152d 0x6438341a18032) (w 0x69e00c8ab6834b 0x23820e3c01911b5 0x6439a41db8032 0x80e00c873283fb))))) (q (q (q (q (w 0x1f1a102c0190e6d 0x64270420d8032 0x2ce00c80b28437 0x2392114c0191641) (w 0x643d942338032 0x95e00c88ee84a7 0x1b7212cc0191715 0x64334425b8032)) (q (w 0x9d600c87f084e3 0x30d213ec0191195 0x640b242818032 0x2ee00c80ba82cb) (w 0x25b2151c0190c21 0x644de42d58032 0xb9e00c861e85c3 0x313217cc0191871))) (q (q (w 0x645cb42fb8032 0xcbe00c88f0865b 0x75a199c01911e5 0x6401241d78032) (w 0xcd600c8a50804b 0x2a3219bc0190f99 0x6469643398032 0xd5600c8d94869f)) (q (w 0x27621b9c0191a61 0x640e943858032 0xe3600c892c83a7 0x22ca1c7c0190f0d) (w 0x642bd43978032 0xea600c84408733 0x1e9a1dec0191751 0x6407943cb8032)))) (q (q (q (w 0xf7e00c87f881e7 0xfaa1f1c0190e9d 0x6423143eb8032 0x102600c867c8807) (w 0x1ada20ec01911c5 0x643f244298032 0x10ce00c8d328863 0x3612176c01905d9)) (q (w 0x643f5443d8032 0x112e00c8d388883 0x27a21d9c0190765 0x640a144638032) (w 0xf3e00c83ce8287 0x26a1cac0190729 0x641d6409b8032 0x11ee00c8a6c875b))) (q (q (w 0x39a24ac01917cd 0x640b440e78032 0x126600c8a5282d3 0x242020c0190081) (w 0x641f840918032 0x9be00c826e87e3 0x250a00cc0190525 0xa4e438886f03aa)) (q (w 0x1c41f088ff1099 0x84408d80c30a9e 0x255c381822f1286 0x17aa1f0c35b040a) (w 0x149c2e683d50b12 0x21ec4d283fd084e 0x24bc2c88b4b0b1e 0x17a400282450ace)))))))) (q (q (q (q (q (q (w 0x95c43e43d590fa 0x5f4604803706c6 0x1415e89a910f6 0x81c4ae809913f2) (w 0x24c04687c301fe 0xd41b9881c896f 0x3fc0a48b5f0582 0xb0448387968973)) (q (w 0x4845af812f0396 0x12e41128149043e 0x12e601a881d01fe 0x21fa267c3150865) (w 0x20741b9823d07aa 0xba400982c10ea6 0x2644ae84b705de 0x21e410384b9010e))) (q (q (w 0x26449843d5806a 0x17a41f883f2896f 0x24c56143f1908a 0x135e0e5838c8973) (w 0x12ae41184ab1035 0x260a26fc2cb0865 0x105436844e18262 0x105649f80db044a)) (q (w 0x25e2271c02d1175 0x26452c85ef00b2 0x139e0be84e289cb 0x112e273844b18cd) (w 0x1e2a273c1ef06e5 0xc9c37a83ed0296 0x101406143ed8d26 0xfb4165877f0eea)))) (q (q (q (w 0x1dbc0e383730e02 0xfb6293844b0596 0x1de075827300ed 0x8943b08b3d0ee9) (w 0x1dc0a484e11626 0x112c28f82cb02fa 0x1541f64077811a 0x319c1118977044a)) (q (w 0x14ec01682b102fa 0x1d94046807704e6 0x3ac0cf82cb0b7e 0xb608483270202) (w 0x3ac0168273034d 0x1de02a863a805b 0x2964046c3a90ffd 0x1ffc38b83d2833f))) (q (q (w 0x67c0d483a90442 0x2034004855b02e2 0xd542618804833f 0x1e2c093819f000e) (w 0x674304419f9006 0x8142768c1a87a7 0x112e425884d07db 0x284c1d481cf0aa9)) (q (w 0x112c0e5855b040a 0x2af20e7c55b0396 0x288414a44e98fb2 0x1540ef803710de) (w 0x30435981f903c2 0x1e7c0a6882489d7 0xe345ef81270596 0x3ac349880d0efa))))) (q (q (q (q (w 0x197c275886f08b2 0x2400780550042 0x73c44c81e103be 0x7e40e5855b0896) (w 0x1a4c016880c839f 0x1540e784f31306 0x1ac2225c1f903be 0x1540e7844b07a6)) (q (w 0x4ea1e9c1f903be 0x130c203830d11d2 0x1e7c43e8403024e 0x9cc437814d029e) (w 0xf4c0318825101a 0x72c2ad81df040e 0xf4e42681cf03f2 0x782201c64f0041))) (q (q (w 0x67a1e9c1f907a6 0xb0414d807709c6 0x1441db81cb130e 0x178c2f281f903be) (w 0x206c1d4881680ef 0x14140be8a9900ee 0x3c1e981cb0ab6 0x77c10381cf00c6)) (q (w 0x161c28f407783f2 0xb3445d429b9926 0x8443a88030cbe 0x3840a043b78752) (w 0x1ffc56884e281c3 0x72c2ad8077076e 0xa6c0ce817d07a6 0x73c0fc81df09e6)))) (q (q (q (w 0x2b6c5bf82f480ef 0x85403b853b0736 0x13cc28285650536 0x17740fc81df039e) (w 0xa6e23f898280ef 0x112e1398a210561 0x112c046c08d1005 0x5f40ce80210cbe)) (q (w 0xf4c0e781cb0ab6 0x112e0fc81df00aa 0x2ffc292829b0271 0x65416880090896) (w 0x7e40ef81cf09e6 0xdcc40b429b80aa 0xb041b9881b0752 0xa6c4c1847f0bae))) (q (q (w 0x324c2928bff044a 0x13cc0e5855b0896 0x15400483d3039e 0xa6e2ee81f903be) (w 0xb4642183b71035 0xea43ff83691175 0x22ec04642d185a2 0x197c168833b0582)) (q (w 0x5f40ce82150042 0x156c03b829b16da 0xf4c0e784f30396 0x17940fc81df00a2) (w 0xda03bc1f903c2 0x1dc002408d890e 0x200c558877280ef 0x4ea0e7c8671036)))))) (q (q (w 0x1e94261832d0166 0x22543ed88831056 0x3cc4b986ac8167 0x1ae210ac4c30922) (w 0x20744028127062a 0x1ab210ac2151202 0x9cc24889210c1a 0x8543c587970f1a)) (w 0x59c4350166 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,114),(3,14362787926),(6,75264524628593120563003584),(8,269902968788146322503121567778),(9,1026919682631073939),(10,657604719695413264),(12,1116945489984938034),(16,432),(18,9150620989089882620001),(19,114363102060679),(20,1414216048928243759),(21,118761685377159),(22,571996610391542078202509271095),(25,82209907568657337927475207),(26,1581239),(27,1753174),(29,72845455409661261185933454),(31,3367548648892260790728930442054176270729756678),(32,156548001685547136136507382776407676731426),(36,13651626560119993008178),(39,1035945575932190859),(45,648571127261962287),(46,16616688715103144019930474951534026758),(47,13651113095330674720818),(48,544999883389018172),(49,127005874454574),(52,923333041904107668),(53,1035933475196633138),(54,91282754682830183748460558),(55,1012665177679242374300435759121),(59,15906488491),(60,199017712181283),(63,544997684231667760),(64,1116994424695775370),(65,1040450275608494287),(70,118760544583766),(72,481935193277063238),(75,113811735830663),(77,1035891693687857202),(78,824243403734728790),(80,11806425149670160793647),(83,936862531476611143),(84,136905372663886),(85,1085462629361762350),(87,62871780364736984255660168),(88,7896138809285666750528),(89,2765553772716142285585802733343368396768067622),(91,1425454),(93,517972787932512298),(95,16175136961),(96,428),(97,62129386946608),(99,52174531574135881825911141957540126766),(100,1035928528602734689),(101,175926222979120),(105,136347495260187),(106,193520556769360),(108,9150449852303505703046),(109,193520556802136),(110,1116992769656299574),(111,1121523315976560841),(112,66498779238556251163148428),(113,1121528812326690989),(114,1693419987324829752),(115,1349336658593059352075972732727893606598508578),(116,1693419988130267192),(120,1044962119358202024),(121,1585333595798208599),(125,136903090692231),(129,8486470661088258408595),(135,1657386792527724592),(136,16174817453),(137,2434136767347830231678982132613144),(139,3166841946426044148030950735741819418986127386),(141,1657386792527921200),(143,8855486620552029077654),(148,130872714015390714659536951),(153,128104917229737),(156,136903694753973),(157,193520556802128),(158,819741454247182390),(159,16712081601),(161,12987624847057311547472),(162,175926223011896),(172,203417369329699),(174,66526963794000),(175,24832032869),(176,127008761110697),(177,8523368657784717525126),(178,111234457600773039487164461),(179,14905419600110310195234),(180,34155991682703462462791694),(181,1657386792259289136),(182,117269494288334069109948482),(189,91278068827006950388981807),(198,2028374673607142817089751238328326),(199,10847144907794660253702),(200,747804643539490373091471999016),(201,3579064714900986707990),(202,1121523315976298665),(203,916145147618989501822013947920),(207,322621250539789967544155905670096196386858),(208,6510313560),(209,8523413684433464967302),(210,3579064711052628934726),(211,30790016974870),(212,1035927981128999046),(213,117659959222411),(221,75264524664630714949877934),(226,9187564032779745624237),(227,413),(228,199018853261347),(231,7084369428920511627334),(233,71946493676246669047557932604545187854),(235,9150666050926625734753),(237,66528238829624),(239,11678351531),(240,11544125578),(241,13651108582381641228307),(243,118209782366265),(247,136351656190009),(250,9187564026180326891665),(251,616566985941785177053134708909),(253,8560329705972183736494),(254,420),(255,1121528813870252205),(256,1121528813870096557),(257,416),(258,424),(261,3288653839),(262,481935743771099215),(269,4243215057748501389391),(276,175926222954521),(281,6510280784),(283,75264524642109967228846253),(285,75264118800224598531629260),(287,2271877479334687806636249575604240),(292,8523229028602338467990),(297,50583642390557),(298,58278478815287),(299,517972787932479526),(300,63779392733266),(301,6510313552),(305,113812742430862),(308,1085492868750647441),(311,12987210468605815431256),(312,4026941466),(314,58827899027503),(316,9187559539074045223080),(317,12618536769520055017527),(318,4362567728),(319,12081062034),(320,53332421509149),(322,279804675603064522010559528989),(323,69521130766659260983132294),(324,112443752355270242096283730),(326,33853944681719847509622818),(329,11142914333913523806246),(330,103367400792108542871592982),(332,1441257444344594488),(335,100617193595030),(336,61479228978961233119319965065135325250),(337,26391433527334),(339,59822521210098784730594229708680224808),(346,792356587398761429513231892527),(347,963870379506606103),(362,206716307021912),(364,4169446099150908809245),(365,9187559539076260094150),(368,1441187618644942865),(370,1414189110893363247),(371,1441187618577784849),(373,1080899647985541163),(374,8486321959828256579608),(378,8560329705974331482318),(379,100062001111097),(380,12987624833858474352732),(381,63225945579546),(384,1040432681274704047),(385,2547993),(388,15975709130773584273453),(397,111829881547431942942285874),(405,1121531013564604623),(406,436899197540253725),(407,66527433523256),(408,175926223011888),(409,35737886384145),(410,463901001343385614),(411,16643752026),(412,50583642456090),(420,1117024662808625240),(421,14794739153262386675778),(423,1585320401255915597),(424,16711983318),(426,517964540790104090),(430,8744783628215493673102),(432,13208337187768711700553),(435,108205575952294483059064879),(437,96768768704678),(438,846849518089030855946956030024),(439,14352026303791855362054),(440,747768377314694175176274599974),(441,4362534960),(442,1085481323139809415),(443,12282282119),(446,727942899128487870845396770822),(447,8855473083357954695207),(448,100949475365906288218857486),(450,130872972157190267312922638),(454,63225609928730),(455,175926222979101),(458,4464621025927287545903),(459,463919145969901590),(460,58830449360938),(461,1121528813870252208),(466,100617059221639),(467,13355929156954645700650),(470,123314123386406114666496025),(473,35737282355225),(478,911199133549191299056666550380),(479,1630361895557636173),(483,8412683685340961161351),(485,3948067152569081397327),(486,113813212414094),(487,62126769504303),(490,1121496924274450528),(492,8892375604000712237256),(495,48384350666774),(496,37887399687674827439014510334654668838),(497,69521130482871455388450832),(498,12322906976431257542670),(499,1504246261309030414),(500,1504245711217672206),(501,63779392602162),(502,517973337956999210),(503,864791189852258327),(504,7600707138844265021454),(505,100952906644960378473758734),(506,12766074746088867758106),(513,303),(516,927827294809759832),(519,846820507706404471017958989846),(522,433321934195562145398640836634),(525,1026937277300465809),(526,1117024662808436828),(527,500915750973232424705161973518060919259202),(529,1639371844329496620),(530,123324084731801904668377138),(532,1080959577744744508),(534,74962293182703809349656776),(536,50032141484061),(537,4362567736),(539,132502963167313),(541,12470404365078758055954),(542,58827227914266),(544,11807033205447031865392),(546,136903359135890),(553,101167352111273),(554,1855545173246148655),(556,8486470661086043586694),(560,103371643899028217363316815),(561,648571127262019631),(563,1085494517749383337),(569,1540279456911474758),(570,1540279456911474710),(571,12618009843414642122777),(572,1540278906820018198),(573,53332220174353),(586,292766964349485082),(588,66526963753040),(589,109412029908202684592807978),(593,11142189231282564972561),(597,896338109278166472930401714218),(602,1558296054712647754),(603,8523422700980246274198),(604,118210453430407),(605,1558295504352788506),(610,123314123386407213708361757),(612,247616118703174372530829410332),(615,4362534941),(616,136347495137296),(617,824256598410469415),(618,1585333595798102089),(619,94015962144794),(620,9187523502581048852648),(621,13355924648408021327919),(623,35738154885145),(624,96217804750987),(625,63225677144102),(626,69823399115038421580660870),(627,136351656190000),(628,8486475169637634523336),(631,194620672491619),(632,72846488431799449416114232),(633,227),(653,614090803521155562861629022255),(656,103367400792108542938767439),(663,2454431560583041301546289728946210),(664,13208413748962376736809),(666,13282160193960348811304),(667,66524816007216),(676,1080992019110232232),(678,9150666051479267508390),(688,3514641),(689,1639371844329504812),(694,118211393020039),(697,130873009199294453656182826),(703,648580475191435343),(715,1121523315976626377),(725,864776896872423488),(726,1675405039931916340),(730,136355885252788),(735,136352328237113),(736,8486322025807343861928),(737,126454307012635),(756,113256879095883),(758,1040432681274458250),(759,932341339932147846),(760,544997684231733304),(762,126458401448087),(764,1585329197751664719),(765,571997215260460432665081200814),(766,14351864145614343323654),(767,8486466158039661658246),(768,14315123789751604543522),(769,14942159955973048975366),(771,15089887040847405711394),(773,9187577558973267247304),(775,3547451),(777,3350799),(778,1085481321462112361),(780,3547409),(781,1035927976296177703),(782,3186967),(784,1812127759),(786,8486470663288824971407),(787,4464621025927824416824),(788,3186971),(790,3514653),(791,75264524642109965081100456),(792,14499591230488700059682),(793,8855365002463449587776),(794,14794739135668052885538),(798,3186983),(800,3350823),(802,3383599),(805,7600923328665922953231),(807,3547439),(809,118209782169742),(810,114363102232747),(812,616566683083154481839636349067),(815,3547447),(816,614054529363309102598229131288),(817,9187527987483609186358),(818,3350841),(819,1080977169931051089),(824,66526493745207),(825,8486150848334338334799),(826,80273610948675),(829,864744460742484032),(831,3547457),(832,3187015),(833,931027632500442595834974445593),(834,3252597),(836,3318099),(837,14942313105852063088706),(838,15052993570294320398402),(839,13651113095329869389879),(840,247614002861602096447494873094),(842,1855545175393804336),(843,12618090910408166268950),(847,3481935),(848,3514703),(850,3187027),(852,1035908187906162790),(853,3383639),(854,12618090910408166268998),(857,3514711),(862,864741161536413760),(863,1044962122311065646),(864,3514715),(865,1558298803491651613),(866,916177787583101432530488442964),(869,932345739924947091),(870,1035933472109625382),(871,1080944184179867760),(873,9150670554527931367533),(874,1121528812259319953),(876,8855473096552094556231),(879,9150666051479267893455),(881,118761685942343),(885,12952797212),(887,132504104648877),(888,75264635318065312367788238),(897,3481969),(898,104576326629737570555781146),(900,136352327213111),(901,98967590600800),(904,16711983320),(907,15906513073),(911,64685206127272410331078795),(913,4464634536726706651192),(914,3449191),(915,7711671320714378879023),(916,104579684274942151886290970),(917,100949254004974105169363023),(919,12618009843415447429145),(920,127007553347719),(924,13651113095330943262775),(925,123314123386405015691821122),(929,75264524664624667032158396),(930,1121523865061171369),(947,13761568335255637671942),(952,648571678695759951),(964,1035941725963935914),(969,103371644007116257754800150),(980,74961887183172657987985472),(982,819735405792378934),(984,968379483135492160),(987,927840490828922958),(988,62126769537071),(989,963869287847886934),(991,98967590600794),(996,124528251687765581851271193),(1000,4169401058206027399182),(1002,100617059229834),(1006,1121528813870399654),(1011,8486466158037849686150),(1014,1035926881885814886),(1015,12618469225971206258775),(1017,136354006196424),(1024,8855256889684113629238),(1056,13651626560120932646962),(1066,886434589258986293865833160751),(1067,105559156523056),(1068,12987588797364873920576),(1074,1612345298024603689),(1111,1639370194860736556),(1112,1080969473349263407),(1116,125359158403281),(1117,1396179110161997862),(1123,1117019159009239136),(1124,136354877718617),(1126,136355548889177),(1127,34154552728566677006131222),(1128,75264524642109967430238414),(1129,3449209),(1131,13577312604388730871887),(1132,1396207701423751223),(1135,14564319433),(1139,1630427866859126826),(1141,8855473062466563088465),(1142,3481959),(1147,100615380738099),(1148,116010759012502),(1149,1121528264047395029),(1150,1117025214175510701),(1153,995410430440046736),(1156,9150449851748246241302),(1157,1441214007528063023),(1158,1080949679992873053),(1160,1080969474155085885),(1162,1585329197751664657),(1163,113811266068646),(1164,49483862171671),(1165,1360145914559586318),(1166,124523824041332732282282032),(1167,932354531118497878),(1168,11437526296992653131814),(1169,114363102494918),(1171,132506722082992),(1172,118211527385238),(1173,72846267160992591470190726),(1175,1121528814205984944),(1177,1044962122311065775),(1179,11142869348493644128270),(1180,819733752497750062),(1181,6715272446999947296814),(1182,3514721),(1183,3579082729848245289008),(1184,136904701575337),(1185,11142342363015744405542),(1186,3449143),(1187,100949475383920686996774982),(1192,1040449725382910154),(1193,78621121822766),(1196,13355960682703672369199),(1197,1639370192847233067),(1198,78621524475950),(1201,118207634554904),(1202,100949106403997718168084494),(1203,3449175),(1208,1117010367546597430),(1210,1116998272918749241),(1211,1040455773166624934),(1212,113811266068650),(1213,14315123807345938333762),(1214,8486326528305781686415),(1215,864771402401169472),(1216,824241204979908742),(1218,113811198787734),(1219,1085473625686343855),(1220,100059182391339),(1222,2892111),(1223,3416411),(1226,8486466149785069420558),(1227,24294293571),(1229,1040432130981970062),(1230,66526963761232),(1231,927847086824210493),(1233,13208413754460270542886),(1234,126451555524704),(1236,116010826260627),(1237,864787346192810134),(1239,62128917250127),(1242,16711983288),(1243,132505715417264),(1244,8855414550312466382990),(1245,8855396535914359996560),(1247,3449203),(1248,932356736584630410),(1249,113812742193290),(1250,132502963200105),(1251,7084382987553988771984),(1252,1035927975893524519),(1253,100616455241779),(1254,125908511481958),(1255,1035927977571672118),(1256,100952906816085069752877070),(1257,113812742193233),(1258,648571678628700176),(1259,69519876230419213707763783),(1261,1121528814205796553),(1262,828762948562706598),(1263,3416435),(1264,1360145914492403726),(1265,66526896463929),(1266,136345884762167),(1269,5387070839943407804471),(1270,11437765008663691845682),(1271,136343804387383),(1272,103371053648268698405306390),(1274,113254932537387),(1275,118207567044679),(1276,1040432681274695830),(1277,3506368),(1278,10335928343),(1279,13208332681418425950255),(1280,69823804979453883109982342),(1282,14795212040019890470978),(1283,131955757547609),(1284,702641815749214231),(1285,1121528813870317752),(1286,1666395090623021111),(1288,136355885293748),(1289,3481963),(1290,13872496542763753201720),(1291,131955220938833),(1292,105559156531255),(1293,96218677321870),(1294,132502896590993),(1297,3416427),(1298,792729753228730503),(1299,1085482423054499996),(1300,13651671604913836523570),(1304,59485062437019639940397353020015870024),(1305,297137347494756763937762803746),(1306,8486452634044761030790),(1307,1035947225669755014),(1309,12322906976431257542726),(1310,827042477460455760500823244872),(1312,1080959577744744497),(1313,1080943079768596527),(1314,1396207697464320022),(1315,8523413693231168676015),(1316,544997681681326127),(1317,1080980472493310064),(1319,8486470663288824971398),(1322,1080959577744998449),(1323,8486326530506415587462),(1324,1040449725315760270),(1325,118211594215559),(1326,1026942225639629000),(1327,8412710711340798976150),(1328,113809789468807),(1329,114363102478511),(1330,1116998267214364736),(1331,118211594494102),(1332,9187564043225508806832),(1333,614091105974070521880817033358),(1336,1026938926433427591),(1338,8486466157489234174016),(1339,932341340536184971),(1340,1035933475129811008),(1341,8486326528305781686406),(1342,126450683027543),(1344,136903694032953),(1345,963886330949066886),(1346,119310837670039),(1347,5050926654774266365506549070626955),(1348,1121528812863414441),(1349,9150666051479267647654),(1351,123616539322239865447612450),(1352,916185041101089603360561643547),(1353,8523422700980246069393),(1354,1085497268139204777),(1356,69823878608786598065922194),(1357,8892375597952793968813),(1358,1040449725517127830),(1359,1116979029653635192),(1360,123314123386405014953541657),(1361,8412539555311223431340),(1362,75264524642111064458494120),(1363,1085494518957400233),(1364,13577348635934797389872),(1365,69823399137573463825432678),(1369,13208332681419566997542),(1372,571996610391708742179544744038),(1373,132506990485703),(1374,8486475169637500305608),(1375,114363102478471),(1379,8486331036855090659496),(1380,13208413754460270772294),(1385,1121523315976364201),(1387,1040455772629491847),(1389,1121530463808970968),(1391,11806425149669825175577),(1392,864757655418904640),(1393,1639371844329545772),(1396,106114683740217),(1397,72846488431799447537066040),(1399,1040450275608510671),(1400,1121528814205984976),(1401,100953275899619970961244239),(1402,74960116241692341310070841),(1406,10470252679),(1410,12322888955985366491143),(1416,16616688715104353167133541411229655046),(1417,96768768565387),(1418,1666466560019808338),(1419,10847144907794660253719),(1420,1080962878159519856),(1423,576949579437753854169768378502),(1427,1121515066753458342),(1430,14564376781),(1431,927808048926826553),(1432,1080977166776877137),(1433,125359158263965),(1434,1666456664415027250),(1435,16644776141),(1436,13651108582384393183287),(1437,136904768422069),(1438,53330676416541),(1439,122105197364106410166902818),(1440,118761685942470),(1441,1085494518957547718),(1443,122105197422654854925770786),(1446,1085495067505336465),(1448,1504253408134668358),(1449,8296332496021207130562548075782162),(1452,8412584591307564245134),(1453,297137347494716231541116469282),(1454,127008761258150),(1455,101167351947411),(1456,544757697290793402271590924428),(1457,14430118089),(1459,118761684885527),(1461,27203930336646697224339496),(1463,819754099772031030),(1465,100616455241874),(1466,15503646855),(1467,1121523315238314134),(1468,136905572950073),(1470,594245071879327059109264850984),(1471,1121521666105204940),(1472,6715258910908740976686),(1474,14942272563556993163270),(1475,136904768413877),(1476,911193692718559914615343013959),(1479,1044962122311327951),(1481,411078048925814595148352666896638757109794),(1482,1026919682966642856),(1484,1085463728873414798),(1487,136903627759817),(1488,8486322025257252274310),(1490,123616834470152191827386402),(1495,1085492868750647503),(1499,8707800051580771631158),(1500,108203104088588605979025455),(1501,96218408665226),(1502,132504104140906),(1503,1630361895557480459),(1504,114363102445713),(1505,1085463728604979342),(1506,14564352146),(1507,8523373161384344993938),(1509,1044962122311000233),(1510,114363102445743),(1512,1049465169229701254),(1517,1666395641519816759),(1519,1396179110161997846),(1520,1117025214175502509),(1524,864790096045736000),(1525,968389931650171026),(1527,96218408771726),(1529,2089335797133173826439968242941962),(1532,113812742463626),(1533,15369437304),(1534,8855432564711244300430),(1537,12416573609),(1539,106110926061674),(1541,1116978476005138460),(1542,136345952141401),(1543,569517405582648583514662027398),(1546,896302744545095595916033155121),(1548,968374534997622918),(1551,62266099870727869073277062),(1553,436884901674221593),(1555,127008962691278),(1557,96768768532615),(1558,9187577558973266985127),(1559,117112015798416),(1560,1585329197751697487),(1561,1540348726412509251),(1565,53332488683585),(1567,172636010537010),(1569,131957033476281),(1570,1630362445917470767),(1571,127008760971369),(1572,1099008064873668765),(1575,118761685573767),(1578,16643727447),(1580,16644751449),(1581,963883576465236046),(1582,968375087236817043),(1584,14362165337),(1586,106115221545133),(1587,96768768655499),(1588,101167352152230),(1590,136347495292971),(1592,1121514518809747640),(1593,127557711626329),(1595,8855364996965891448886),(1597,131957301805227),(1600,13208386729564038815782),(1602,128106460790951),(1604,112443752355270242096021554),(1609,130303940485286),(1610,15906463915),(1611,11142315362309238030383),(1616,8486331036855224877224),(1617,16175112368),(1620,13892706350),(1621,614091105974070521880817033383),(1622,131948911910955),(1624,69521130766659259036942470),(1629,96768164479022),(1631,1121530463808970936),(1633,132505044328583),(1635,932346290217803914),(1636,8597218666330316988586),(1637,927820695659610193),(1638,6789226069126523469958),(1640,1121523862846480534),(1642,8412526041763293757582),(1643,1950121864328568870),(1645,100615649910926),(1646,12618536779965952360470),(1650,13355924648408021327914),(1651,105563519320203),(1657,74962256293718160435437736),(1658,1026919682631073959),(1662,1121502422705234089),(1663,108203325485551235583762502),(1666,1558298803491717149),(1670,114363102224523),(1671,1040449723772100783),(1676,8486430115490425069607),(1677,503637843795665278203456558679590902759458),(1680,153824247165813226898073070772647151149090),(1682,111230326070596805665177648),(1683,1117005963795832910),(1684,10884029392041627942946),(1693,100617193644201),(1694,11142090152090762821673),(1697,1445718706331508762),(1698,132506722214096),(1699,117269494126181939113377821),(1700,927820694115704847),(1702,1121528813870317781),(1707,1040450275608486038),(1713,136349911556124),(1716,1035937327380496551),(1719,8855139796093801996316),(1720,963856088674541596),(1721,118207567044691),(1722,9150512881256066572303),(1723,702640713217318928),(1724,411078048925822023393198867443441444667426),(1729,134155184078957),(1737,1080978823225868465),(1739,12765664862997775466522),(1743,7933036814229268684846),(1750,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab40cf8cd70d69 0x2a465f848b0582 0xdc07081cf0166 0x72c52c819d1532) (w 0x178c2f2800507ba 0x12c02a800f0bba 0xd6c1fe850506ba 0x2fc64a805107f6)) (q (w 0x1c5c633817d0b0a 0x77c0f080771a1a 0x10c43cb40b383f2 0x1e7c12b879c833f) (w 0x1b340cf8281039f 0x476181811c833f 0x21f43be82af0942 0xaba10ac8a5101a))) (q (q (w 0x202c3bd88c9023a 0x16fc075821504ae 0x35c232845f090a 0x35e07081411546) (w 0x67c4378257123d 0x17fc234800d01ae 0x2fc633817d0166 0xff42c2871706b6)) (q (w 0x14468683fb06ba 0x325400480550096 0x178c2b281e103be 0x72c28280050bca) (w 0x1952025c07703f2 0x1dc0258c7b07ae 0xa441f5404b83f2 0x84307826d05ca)))) (q (q (q (w 0x147c0e1833a80ab 0xb944e4830f0a9a 0x84307886f09e6 0x5f4002880304e6) (w 0x9cc33881a68167 0x35e00288751006 0x122c2358483006d 0x10ac5b582dd01ca)) (q (w 0x99c02f85a30b4e 0x206c63482b90506 0x21bc00284ed006a 0xb0442b40e186b6) (w 0x5ac1c4817d01c2 0x157c2ae8ac91902 0x21b469284ed0a52 0x13cc1128d3b19e6))) (q (q (w 0x23b4381887110de 0x234c10189df040a 0xd4002887503fa 0x319c040821c81c3) (w 0x319c66640818566 0x21b42948c8102fa 0x38461580810602 0x814476887110de)) (q (w 0x3ac06b800510ea 0x13b40f18bf28103 0x153421e886d007a 0xae4188817104ce) (w 0x13cc184857318d2 0x80c4ef88691062 0x8bc107829302fa 0x3ac06b80351036))))) (q (q (q (q (w 0x20405b81d510e2 0x14010864f10de 0xe242d38b6a81c3 0x60450a855d1592) (w 0xc4c18884ed00fe 0x2a2c050886d1a4a 0x8bc0be80e10582 0x206c04080b70526)) (q (w 0x13cc07580d7006a 0x193c33f887110de 0x81447687030042 0x1443a81fd11a6) (w 0x168c4e580d68103 0x121c01b846b08de 0x17c4564848b06b6 0x13cc545886d09da))) (q (q (w 0x814476887110de 0x1443a820313be 0x3202050c2c10102 0x33cc43680e18a52) (w 0xd440d8293016e 0x5f40de88bb1006 0x21bc27982c10142 0x8432f864f10e2)) (q (w 0x1443a820511da 0x206c14980b68143 0x4760be8035033a 0x200c0cfc6711175) (w 0x5f4070886d023a 0x197c327887110de 0x21d410288ed0042 0x197c0cf41df800a)))) (q (q (q (w 0xaf440188750042 0x14050808103be 0x11b41ad808c833f 0x17c456485a30916) (w 0x74a046c00509da 0x2d4189822f1622 0x2cc21e82e51036 0x4cc07480b70b52)) (q (w 0x147c0d685270386 0xaa4046886d0a9a 0x35c139819f003e 0x2840ef82bd1006) (w 0x23b44ef88d30102 0x81410181fd0c1e 0x1427988750042 0x21bc43487bd1062))) (q (q (w 0x19fc485408190e2 0x8c40a78750811b 0x23440d86211236 0x236010864f087a) (w 0xc5c40d814d0f29 0x18fc18386310622 0x8740c781e50396 0x1ef411281af06d6)) (q (w 0x84307827310d2 0x2dc0be8509000a 0x21c0b487508143 0x484310814912a6) (w 0x21c405b835b01d6 0x2e43b385ac8167 0x16742d1844f0522 0xe3417d854f03b2)))))) (q (q (q (q (q (w 0x234050811b0166 0x7c28f85250a4e 0x13cc45d82ad02fa 0x21c443787bd1062) (w 0x197c13980810b6e 0x277c10287030042 0x1d9a046c0050406 0x2862d18c890172)) (q (w 0x2ce0878a330235 0x1c5407c86a50875 0x28422780b901af 0x153c2ce85a31912) (w 0x7640e8828b0166 0x1c0c139838d05f6 0x3e610189df040a 0x3224050844f01ad))) (q (q (w 0x2cc2a7859d0b46 0x1efc632881a8143 0x2ce16082830586 0x9cc0ec81d10141) (w 0x80c4ef82050e06 0x219a050c0f9016a 0x122c2a08b3304de 0x16c409c85d50bd6)) (q (w 0x319419d824d0f7e 0x35e279819510d6 0x35c2ad85dd0779 0x284183830f1432) (w 0x16dc43787bd1062 0x24f4010860f04e6 0x142410287030182 0x13cc0ca80b30582)))) (q (q (q (w 0xc743df40a1800a 0x286407ccc650676 0x13cc0ca80a1044a 0x188421e40a18582) (w 0xaa405080b713c2 0x84327827310de 0x247c6a440a1800a 0x2f43ca84790296)) (q (w 0x157c30085fd0246 0x20c4105803d0236 0x30435988690f7a 0xf61ad82050e06) (w 0x894117833b1035 0xc3c145803d1236 0x193c0c2843d05ca 0xac40d882c10c1e))) (q (q (w 0xc1a01ec0210cbe 0x87440d81cb0652 0x3e6160822501f2 0x206c18a812d0719) (w 0x153c183830f01ae 0x63c64480030002 0x181c314863d0e3a 0x46c2ad855f0c02)) (q (w 0xf405b80b301f2 0x147c29285270a86 0x284158817d0362 0x13cc284808d0582) (w 0x21c443788690f7a 0x197c13980810b6e 0x30449e80210c1e 0x80c4ef82050e06))))) (q (q (q (q (w 0x70c0994001800a 0x2ee42a480b70007 0x17542eb85270742 0x814476808110de) (w 0x4436805f0b4a 0x1410189df04e6 0x14442388036807b 0x2360758527023e)) (q (w 0xd6c2388489006d 0x1a9a050c0eb0856 0xdc21d8b7f140a 0x284288852b1232) (w 0x2dc601808d0ba6 0x22ec15689c90172 0x1694227803d0582 0x21b4276805f0b46))) (q (q (w 0x197c47689df0002 0x9cc01082050406 0x20c44358005054a 0x204438886f10d2) (w 0x8a45d284248003 0xb043b9803d8196 0x1ef402f85a50baa 0xd440d85b710d2)) (q (w 0x236437800509da 0x284c0658c150865 0x131426440a1840a 0x30ec11983c3089a) (w 0x1efc0f2860710ce 0x96414980b708a6 0x31a424585a502fa 0x28416085d90baa)))) (q (q (q (w 0x14ac5c3808d04da 0x1ef441885270a5a 0x206c040887110d2 0x13b40008803006a) (w 0x193c0e3867710de 0x1410189df0042 0x2860b88278811b 0x32c1e781af0319)) (q (w 0x1efc3b981e50452 0x28463482c105de 0x3204288817d0046 0x81433b88ed011a) (w 0x1428481c709da 0x21c443788690f7a 0x200c01a881b0102 0x31243ca408d8002))) (q (q (w 0x89418a80b71926 0x17341b98433079e 0x206c438851f16ba 0x58417487bf0582) (w 0xd4279808d10da 0x2ce04080011006 0x6743228455016d 0x21c416080b3023a)) (q (w 0x440180351036 0x472059c08d10da 0x21b400088030806 0xf7c01b40d7811a) (w 0x3ac593848b08fe 0x149415e8c6906b6 0x23443680b301ae 0x13cc04080011006))))))) (q (q (q (q (q (q (w 0x20645c85ea8003 0x1ab4046c6b30181 0x122c279852506b6 0x2ce0008037000a) (w 0xe1d080030a91 0x96404d8273139d 0x10d42d285b118d2 0x10d423040d7800a)) (q (w 0x3e624580c10d66 0x24dc061807113a5 0x1240a781968267 0x2104099822f0462) (w 0x273c1398a2901f2 0x8432781fd137e 0x30435986ad06b6 0xdc24580050002))) (q (q (w 0x5a61d88bf281f3 0x320462280bb0abe 0x202c4c4827704da 0x2ce42d1880d101e) (w 0x284c392843501f2 0x3043598c33040a 0x26fc0af848b0002 0x31a4002803703fa)) (q (w 0xc2a480b702e2 0x35c2ea85270742 0x2ce01b80010166 0xb0413980f505d9) (w 0x1406086b308ea 0x5a206bc0b70916 0xc6c05d855f04ee 0x262402a8c81188a)))) (q (q (q (w 0x2034407880b139e 0x284c392843501ae 0x3043598c33040a 0x26fc0af848b0002) (w 0x2dc002803703fa 0x3114286804081f3 0x1eac40589cf1312 0x81450980d7101a)) (q (w 0x30cc07c80b7000a 0x1ab40fe89bf02be 0x421a80c10d66 0x35e01b848b000a) (w 0x3d445d850f0ef5 0x26fc4a282c11672 0x1acc23a86ad03fa 0x122c00284350182))) (q (q (w 0x98c3c440f9806e 0x86c3ff82071272 0x1acc356835b1016 0x35c07c80050182) (w 0x35e01b848b0002 0x21c3ab823d0195 0x3ac5b9800f1776 0x86c4c2884c81f3)) (q (w 0x2dcc06780f909da 0x3ac15f82670b46 0x3e6002843508ea 0x12407c83cf016d) (w 0xd415f82671452 0x19fc23a80eb01ae 0x7f401086b3137e 0xdc21a848b0182))))) (q (q (q (q (w 0x310c28f82c10002 0x2ce00284f30166 0x1e7206bc0890ca5 0xd441182850296) (w 0x3e641b88850f96 0x12fc0b4c4111a41 0x30ec61182330452 0x208a0c6c0210cfe)) (q (w 0x3e4405818d029e 0x226c43d89150eae 0x1f2c44288370ef6 0x30449e848b0002) (w 0x53c0a6826e81f3 0x63e060893d0916 0x5245dd81310b55 0x3ac3a480870342))) (q (q (w 0x9cc5ef891513da 0x122c002818f0ff6 0x2514060893d0582 0x35c3a4418f83fa) (w 0x23e448a80cf149e 0xddc08482bf16e6 0x24f4245818f006a 0x12f40d040d78182)) (q (w 0xc7c2b5818f8bd6 0x209c17982f11632 0x129c24580d71496 0x3e405985cf094a) (w 0x297c52e8c0e81af 0x3ac2f5842b0972 0xc7c2b585a313da 0x2014385827317be)))) (q (q (q (w 0xd6401a82f305e2 0x35c43c881d134a 0xb0425284a7000a 0x7f44df89450b9e) (w 0xa6206bc0f90166 0x31220cbc0210cfe 0x5ec402419f8ad6 0x21f460182ef016e)) (q (w 0x2014139803c82f7 0x67c0bd870b04f2 0x26943ba8359032e 0x21e443f87c110ee) (w 0x26fc16085b7000a 0x84327867f03fa 0x2564450403d864e 0x156c64980b7079e))) (q (q (w 0x89418784bd0bd6 0xf41b984330342 0x81450980f901ae 0x1294253848b000a) (w 0xf605985cf0582 0x35e3fd827300d5 0x202a07ccbb90ff5 0x20dc3bd889b031a)) (q (w 0x6320bdc7cb110a 0x1e143c587990f1e 0x67e261890d0ec2 0x6320d6c0a118d1) (w 0x1cf43aa87410e96 0x30449e89150e8e 0x228439c880e831b 0x5ec0cf814b031a)))))) (q (q (q (q (q (w 0x6360fe89bf0342 0x6344d28bdb1009 0x16940fe89bf01ae 0xf40d6848b0002) (w 0x3e4412418d800a 0xf8428a40f99046 0x2ee40c388a10a26 0x6c60fe8725000a)) (q (w 0x34620bdc17b10f5 0x26bc117835b0266 0x203c40283671902 0x3e40bd81b1101a) (w 0x17542938003016e 0x84392864f031a 0x1294245800103fa 0x6b405985b717f6))) (q (q (w 0x1e2a099c005007a 0x105c261874702a2 0x203c40282330342 0x53c6b7417b8002) (w 0x8cc0d084c3029a 0x10f405b418d8002 0x1e5c2ea81270006 0x26942ce814d0b4a)) (q (w 0x4139818d10fa 0x7f44df848b02f6 0xf40d68133000a 0x2440a78cca8007) (w 0x63443f887d108a 0x52c665403d8002 0xbdc4228091032e 0x443f887d103a)))) (q (q (q (w 0x199c0a5819e8267 0x411981a10c66 0x2a1415e803d0266 0x14944bb8c4306b6) (w 0x122c05980030a3e 0x9cc21e400389e6 0x2ce0938354807b 0x122c0d084c31005)) (q (w 0x26bc40741338f16 0x4ce099880482f7 0x1a5a049c093016d 0x2a3c1b9408d811a) (w 0x1842dd868d0626 0x2eda030c5a70b52 0x201411983fd135e 0x1b2406a418d8916))) (q (q (w 0x67e3718006832f 0x17aa0d6c0d3060d 0xc941d0839d1a8a 0x5d450885671892) (w 0x21f464b887a8363 0x3c401082330c9e 0xff41128245016e 0x122c2e587431536)) (q (w 0x17ac2d7816f054a 0x2d8c27440f18ace 0x1c139809a8387 0x70e1ee82a50386) (w 0x5bc49782450c5d 0x2dc347885483a7 0x13a41228527000e 0x16442c68725137e))))) (q (q (q (q (w 0x74c0e181fd13b6 0x13cc07880a907ba 0xa942f585a50b5e 0x3c61928567000a) (w 0x3c40bb80e31665 0x244395819e81c7 0x1a7c433887d10f6 0x132c25e820504b6)) (q (w 0x177c56d419f8152 0xa9407183fd033e 0x259c13d40e381e2 0x2dfc00381fd0342) (w 0x12f426680e30916 0x38e0bb82a501e2 0x2aec5a140f18362 0x67c0bb8b32833f))) (q (q (w 0x69a0cfc56709e6 0x3ac13981b18e12 0x9cc1f541c3890a 0x67c2f585a5086a) (w 0x1c8a0ecc567064a 0x13c41fe88670922 0x4440ec881b059a 0xc940cf85eb0b4a)) (q (w 0x70c00341d98ace 0x3c408882a503b2 0x38c0ba85b508ba 0x159c192819f0bd6) (w 0x121407581b08387 0x1c21a83ea8363 0x70c43a82730362 0x17ac2d285b508ba)))) (q (q (q (w 0x159c0ba82a5033e 0x3c407183250222 0x5d664b889e81e3 0x5d429b8c971045) (w 0x8433f864f0882 0x2f8447e80b7044a 0x38c152811101e2 0x3c6476820481c7)) (q (w 0x1bba071c0e30009 0x133c3c84111854a 0x49c01e4175902e 0x139c05b881b0f1a) (w 0x67e1528225048a 0x24410584e71035 0x5f4292835b07ce 0x13cc45d82050d3e))) (q (q (w 0x8432f82a50b7e 0x289c0ba41b187fa 0x67c47e85910362 0x16fc00280e30ace) (w 0x350a0bac111054a 0x2094093838f062a 0x5d40cfc86f0f3e 0x44407182a50b7e)) (q (w 0x9540cf4175800a 0x1408880e3104a 0xc546728794833f 0x170c18384ab09da) (w 0x8141c6860f1426 0x6c613983dd0042 0x6c405485cb0101 0x5bc2e081f70396)))))))) (q (q (q (q (q (q (q (w 0x74c08880e302ee 0xa9400284f302ea 0x159c2c78591033e 0x170c3928bb88103) (w 0x20405b803d03fa 0x74c071858f0a4e 0x159c00284f302ea 0xa8a040c19f054a)) (q (w 0xf40ea85c3030e 0x2041128245016e 0x13cc0ba81d301c6 0x67c1528567000a) (w 0x1ba41538c888103 0xb2431a86070e32 0xff412d40e38586 0x205c325899482eb))) (q (q (w 0xab458b82aa833f 0x159420c85908363 0x1a5c48a87508387 0x74e359893d19ba) (w 0x201424583fd0465 0x77e1b987fa83b3 0x1184290842f0991 0x23443fe88071016)) (q (w 0x1014200880f09e6 0x4cc09a848b07ba 0x2dfc00383c3100a 0x16c465f41e39012) (w 0x2f2c0658b6f0582 0x1fec279822503f6 0x4fc1cd81ff0a76 0x7de0e3867703b2)))) (q (q (q (w 0x7dc00087ef1245 0x20245bf800703b2 0x7f44b381e30ffe 0x122c40281a10466) (w 0x7e6404823a83ef 0x82e217845704b1 0x7e210ac39106c1 0x7640f187ff03ee)) (q (w 0x201424582330342 0xdb20ecc1fd12ce 0x2d340ef41e3886a 0x14d43a381b70372) (w 0x14242028407101e 0x20020efc52707fa 0x17ec10b808b0b22 0x25444bb8aab07a2))) (q (q (w 0x20243ff81e3000e 0xd4c1a683fd0a12 0xb744c4819083ef 0x204c3fd87df065e) (w 0x2bc4112825f04a2 0x203c3a385650b22 0x7dc202840703be 0x1a2c340863d0dce)) (q (w 0x1ff440384bf02da 0x7f44b3850909e6 0x68411983c307fa 0x84327848b100a) (w 0x77e0ec85be8323 0xcbc0ed839100c1 0x1eac40387fb03be 0x204c26082330ffa))))) (q (q (q (q (w 0x122c40281a103b2 0x186099814d1006 0x2cdc03041d9965a 0x26fc25682a083b7) (w 0x7f41cc8413097e 0x201c4e782330342 0x27420efc80d0ffa 0x101c03d80d5131a)) (q (w 0x77c2848ab90ffe 0xd4c3ef84f31312 0x6320efc5b70776 0x1d0c1918b6f04ba) (w 0x101440781f50aca 0x4cc266834d100a 0x2dba0c6c3fd00c2 0x15943a186d50646))) (q (q (w 0x7d6266834d03ea 0x26240c889cf0731 0x1f7c03083a3101a 0x20344c483ec8323) (w 0x25441ed880b0ab6 0x7d440784110322 0x1941fe818d0ffe 0x76c24581df0e8e)) (q (w 0x4cc26681d91006 0x8cc40280610fbe 0x1d1a032c8050916 0x29c43ff814b08f6) (w 0x19440288090916 0x11fc5e6418d8266 0xff45c087ff0292 0x52c3a3823308f6)))) (q (q (q (w 0x19410388050916 0x12a4099818d027a 0x1860308353069a 0x1963ff817b1009) (w 0x1dd43b984c30165 0x26fc0fe40b38ec2 0x5ee1898d1a8267 0x21120c6c32d0f41)) (q (w 0x27543a9419198b6 0x76e16f833283b3 0x282c56d829d1549 0x13620efc24b048a) (w 0xb340a241f59282 0x7e64eb809083ef 0x5e40b9827d17d1 0x328c112823182ee))) (q (q (w 0x12f40ba8d44849b 0x141c126830f0bd6 0x5d643c85050a06 0x93616684910c4d) (w 0x75c13cc10b0749 0x140c280893304f7 0x96a148c17510f2 0xd6c67f429382d2)) (q (w 0x1c445a089cd112e 0x684618848b1092 0x7f4392887906ae 0x2ff214dc175111e) (w 0x21241d180990296 0x1eec21a820d096a 0x71c36484bd0536 0xa143cd8203131e)))))) (q (q (q (q (q (w 0x5cc5f488350f8a 0x5d4447817702f2 0x75a106c87909ee 0x14044998351012e) (w 0xa6e0ba88790a06 0x202414ec72f0ef1 0x21e40fe89670536 0x4002843508d2)) (q (w 0x10140fc429b82ea 0x11a414d8849184e 0x21e40bb817302f2 0x222c0ba8001111e) (w 0x26d41488af483f3 0x7e442d81450582 0x19dc10685eb061e 0x2fa42828507038e))) (q (q (w 0x140bb817902e6 0x7e60ba888b0002 0x17f45c284390671 0xe6430081670762) (w 0x6c3f684ed0302 0x17ac48d851f097a 0xc44189864f02fa 0x8c401082a3061e)) (q (w 0x7e405b822f03aa 0x140400280011116 0x141428184f70a0e 0x5cc5f488350f8a) (w 0x5d4447817702f2 0x10d44b3829c82eb 0x2fc000800503fa 0x5dc40485030f76)))) (q (q (q (w 0x5cc0bc8175006a 0x21241ad894682e7 0x140444389cd0a3a 0x2b2444b41778a06) (w 0xd5c5a0871106b6 0x1414283818e82f3 0x5dc27681790916 0x444582050d3e)) (q (w 0x2fc44781fd0e4a 0x5d40b980050a06 0xbec093879a82e7 0x140b9830f0642) (w 0x202428180bf0002 0x2fe43c8175006a 0x5ce40e84991055 0x111a0bacd3b04c9))) (q (q (w 0x65a0bbc0cd0212 0xccc00a41798d56 0x110c1a983b8802b 0x334234818f8356) (w 0xbfc0d3419782ee 0xb2c4d283990866 0x7e6402887d0eea 0x13cc0fc802d0345)) (q (w 0x1c0838481000a 0x3ac402881d032e 0x5e20cbc3a302ee 0x9c23a817987fa) (w 0x3ac003810d18b2 0x68e0bb80cd0856 0x303426181411815 0x51406a813b061e))))) (q (q (q (q (w 0x1340e386770d92 0x117c22d83b900ae 0x2fc1fe8baf0832 0x2dc0298014809b) (w 0x1345e683f91782 0x68c2408107019a 0xf7423e80a8802b 0x270200ac197002a)) (q (w 0x4340d58095005e 0x5dc0668015009b 0x5dc066804c802b 0x2a1c4f587ac809b) (w 0x41c23e84810bae 0x5416085bf009a 0x299200ac177019a 0x12041fc83fd0152))) (q (q (w 0xf744bf819708fa 0x9a026c015019a 0x434249872f02f2 0x1dac3fd804d000e) (w 0x5dc066842b002a 0x61c4674015832e 0x17bc3d686a9016e 0x1b3c3d8816312c6)) (q (w 0x41c0bb80cd01d6 0x334222402788fa 0xabc026c2c10b7e 0x2b7c411405381d6) (w 0x14c0c3837f0ef6 0x203c02683ce80a7 0x7f44a280530ff6 0x2da026c1c70cee)))) (q (q (q (w 0x5dc02680539742 0x136013808f020e 0x28041cf8d9309c9 0x13404184f3171e) (w 0x11f40838177019a 0x5401383b500b2 0x9e1658372802b 0x5dc00a81ab0771)) (q (w 0x1341a98442809b 0x63a00ac0cd002a 0x12ea026c177019a 0x15e4338797024e) (w 0x13423e84811681 0x33625a83368107 0x8cc60684c31ac5 0xff409f80cd00ae))) (q (q (w 0x26ec06086c107f2 0xee4047814f029a 0xe8c215808306a6 0x560268481002a) (w 0x5dc01784811505 0x1340a383fa809b 0x2fc1ac4015802a 0x15e05f892a809b)) (q (w 0x2dfa009c0bf0025 0x2fc1e34083817e 0x33605f8b58811f 0x10b2083c0bf1955) (w 0x2fc134410d817e 0x50605f8cd48277 0x2e520a2c0bf0475 0x2fc20d4147817e))))))) (q (q (q (q (q (q (w 0x5de05f8cf482c7 0x320bcc0bf0bf5 0x2fc1ec400d817e 0x65e05f8aa4831f) (w 0x2a4a0d1c0bf14d5 0x2fc25b41f9817e 0x2fe05f81de841b 0x9cc4bb8019000d)) (q (w 0x211409f800509e6 0x5f430d820f00f6 0x75401082a30c9e 0x93c12f80b70ea6) (w 0xd4402887d044a 0x17f418b8d468033 0x9cc092812304ea 0x4960bf8185007a))) (q (q (w 0x21dc41987c1000a 0x5fe05b8035100a 0x9cc45d8ae904e9 0x2dc43e817f000a) (w 0xd440281fd128a 0x444402417f8dd6 0x27f45224111806a 0x7845898c6700a2)) (q (w 0x5f445d800480a3 0x2514028821d03bf 0x2014160811103fa 0x44600c817f006a) (w 0x4a618781290009 0x84094813f13c9 0x44419d8035100a 0xfc200cc01902fe)))) (q (q (q (w 0x25e410f811180e2 0x2012094c87d029e 0x8820bfc03503be 0x53c0bf81118222) (w 0x5fe43f81fd128a 0x3ac07a820d000d 0x264110817d055e 0x7f44a2877502fe)) (q (w 0xada07ac035100a 0x6a41578c2b011e 0x5fe04c822102fa 0x6a4157800b1411) (w 0x5fc088817d0432 0x53409481dd01ea 0x7f44a2814f0eea 0x6443f8035100a))) (q (q (w 0xfca07ac16f10fa 0x87c42280710bd2 0x251407a805112f2 0x53c06081fd0d42) (w 0x6443f8035100a 0x23645f7405190fa 0x69c0fe89fd128a 0xd4402800504e6)) (q (w 0x1d405140f58132 0x6cc0b3805d0c06 0x43c45d80ed0abe 0xa0c002803317be) (w 0x1c2c2b089450e02 0x3040fe81c70186 0x285c11282470482 0x211400c805110fe))))) (q (q (q (q (w 0x1e5c3ba875301ea 0x20cc3e0814d029e 0xd4402887d10ee 0x1c2c2938b3a8067) (w 0x319411282470186 0xd440289e50582 0x21fc0a7857f0066 0x2c1430140518032)) (q (w 0x7440ca816710f6 0xc1c38580430246 0xcec187831d05f6 0x1d4c16782c500a2) (w 0x53c4f2857f0eea 0x319443b88330f82 0xcc160814d0f2e 0x8430780c10d42))) (q (q (w 0x13cc43e801910fe 0x14601a880504e6 0x17667e8c3f1435 0xc4dc8c850ba9) (w 0x17438581390b62 0x9cc028884512ba 0x183c0a789e5000a 0x81c63280190042)) (q (w 0xcc1608035100a 0xce249876c8007 0x5657780151aad 0xd0c50640518106) (w 0x168a02ec1330682 0x17400240758266 0x259c019847280bb 0x464065403383fa)))) (q (q (q (w 0xd440a823d014a 0x186433f805d0ffa 0xcfc19e83e90d46 0x1a142d685a08147) (w 0x158c37c8229060a 0x12ec4cb855903d6 0xd141a1833f1062 0xd440a83470682)) (q (w 0x20e4002805d0ffa 0x263c351867f0146 0xfa434d89df1446 0x101c0d2833f067a) (w 0x1c43b6814b0e96 0x1ff419f833d0ca6 0xc45f540a380ba 0x4bc5b9867514b6))) (q (q (w 0x1743fe81090262 0x101c25081a4814b 0x1db419f833d0146 0x28e052814b0e96) (w 0x1f8c11683850041 0x2054051882d0132 0x1d2c3298071006a 0x1ff408480a50296)) (q (w 0xcf401940a380ba 0x28c41780338682 0xd0c03a40a39066 0x1d613380050682) (w 0x1ff401a84cf1029 0x1d415d82c100ba 0x1e3c019882f0212 0x20cc02e87fd0146)))))) (q (q (q (q (q (w 0x2342d28b788067 0xe6202ec3eb034e 0x2140a4407594f2 0x28e0198292810b) (w 0x7c4117822b0519 0x2c0a58c1e814b 0x3b607f812f001e 0x68411984c31661)) (q (w 0x71c33b82b481eb 0x4662df83ce8223 0xecc3034123864e 0x1f4c4468033075a) (w 0xc4c188887f0efe 0x56c55987ca8253 0x29f442e413382aa 0x5fe24980d482b7))) (q (q (w 0xe2c04841a5880e 0x6ce01984dd02da 0x77e41389110865 0x246a0f5c20714ad) (w 0x53441342198806 0x21fc503847a843b 0x8c627688a0843f 0x9a11dc48b15e5)) (q (w 0x36a013c8271162 0xb2c1704241921a 0x21fc503818c848f 0x6364388861086a) (w 0x2a74500842b1669 0x534120887e84bf 0xac41658115104e 0x2dc12f837f1176)))) (q (q (q (w 0x1b24139877f0016 0x277c010865f038e 0x2e8212fc80f0406 0x264106812109ae) (w 0x2c407825f130a 0x4bc16081de841b 0xd400786cb198e 0x29041c2400f841a)) (q (w 0x8432980710112 0x209c0058a57019e 0xcca0efc0b7006a 0x7e44d4875b0582) (w 0x3c05b81df153a 0x141068035104e 0xe3c47b8270801f 0x19dc3d08911024e))) (q (q (w 0x77e01a8827038e 0x290405b80710709 0x4bc0a589850292 0x209c438802103be) (w 0xb2c1c741df806a 0x3c0c6800483f3 0x52c0a68026801f 0x3c0978985016e)) (q (w 0x3e3bf81df101e 0x32c05b8225122d 0x5f40a5875b048e 0xb2c0fc82af0f42) (w 0x8432f821d0efe 0x3fc40781c70cee 0x902013c00f01d6 0x9c0c6c87f140e))))) (q (q (q (q (w 0x3c08081c70d92 0x8a403783ac801f 0x209c43f8c2305ce 0x19dc0a5814d0eb6) (w 0x1dfc44687d3038e 0xcc007884f10e2 0x52c10f875a804f 0x8ca037c00f109e)) (q (w 0x52c50b887f0476 0x3fc06086a100de 0x213c0978027101e 0x35cc6824027801e) (w 0x21c443f818d0482 0x281c07a406f8f42 0x1b0403740f590fe 0x4040e380c10d92))) (q (q (w 0x3c01387a101ea 0x9e019841e801f 0xd2a037c0330991 0xcc34540f58066) (w 0x77e019897a831b 0x17f20fcc0330d19 0xcc5a9420d8066 0x87e0198bf2843b)) (q (w 0xfa11dc0330a5d 0xcc5c2403f8066 0x97e0198284848f 0x44a132c0331541) (w 0xcc39d41138066 0x5a6019816884d3 0xeb208bc033022d 0xcc07342718066)))) (q (q (q (w 0x106019804081cf 0x4920b6c03302d9 0x4fc00640338066 0x496512836a801b) (w 0x5206cc03501b1 0x9dc21e4285978e 0x5d601a8174851b 0xf9a0b7c16f0351)) (q (w 0x27dc4d1429193ee 0x2eec05b42938be2 0xa7611684a28537 0x9a2078c0f11901) (w 0x3dc237821d16a2 0x23e085808e81ef 0x38a085c3af177d 0x13b418988ed137e))) (q (q (w 0x9f410281fd06e6 0x1f4c44688a10a6e 0xa860ea8824843b 0x1d32153c20d0c01) (w 0x2eea154c0870132 0x2d6a0b7c1e102de 0x32c2fc828b0726 0xaae33b86c90662)) (q (w 0x119a124c24913f1 0x7cc155425d84ba 0x7d2087c16b021e 0x86443e42af8cc6) (w 0x121c5e284888433 0x88c0e08146856b 0x299c02641478442 0xade50e80b68383))))))))) (q (q (q (q (q (q (q (q (w 0x2da045c08b016d 0xa444d742b984a2 0x1a8440e88170c66 0xa0443742918182) (w 0x313c0158bba857f 0x10dc197402b8012 0x301c16982d18466 0x22843be8035101a)) (q (w 0x1d6420b88a1049e 0x8cc261879f02a2 0x1e7a0a8c86f0342 0x101415f82d3829a) (w 0x12845de88a1109a 0x6a2170c1510efa 0xd46278bd10e8a 0x88409c80cc85cb))) (q (q (w 0xb8400a809905ca 0x122c63084a1114a 0x5e2066c77d02a2 0xd400a84a509e6) (w 0x53c1374139819a 0x9cc158814d022a 0x1df460380051176 0x203444c81870b6e)) (q (w 0x8432f81c70d92 0xd409c80cd016e 0x1d6420b8c06819b 0xff423b835b1782) (w 0x203406082330d66 0xd442f85b70efa 0x1d62066c0cd18c2 0x1e7c15f8407029e)))) (q (q (q (w 0x336066884d029a 0x128443784c30341 0x1df416980cd114a 0x22ec0c68b3e819b) (w 0x1f3c2d4886f0982 0x1274010865f1112 0x142c2774115892e 0x1b5c26086c51176)) (q (w 0x59c3038689031a 0xab45b3859e8273 0x3a40db813904d6 0x1c8444487cf022a) (w 0x197c10189df038e 0x125c24e848b0042 0x4560f6849110be 0x149c2bc85931141))) (q (q (w 0x3a61fe822501d2 0x21340c380151131 0x39c20683ff047e 0x16a405184e3035e) (w 0x45412d80e90b72 0x110442f843303da 0x3342488497104a 0x19dc15288890f9e)) (q (w 0x122c2db81c70e42 0x6c00e82568147 0x10c02283988037 0x1160da8d3c8087) (w 0x35e2073c245016d 0xc4c19840e98626 0x1aac1fe87c8822b 0x1a040b641398326))))) (q (q (q (q (w 0x1acc356838903c6 0x54606081a10466 0x31a0b6c08d081d 0x58467940c78652) (w 0x64e10d877082f3 0x6d642589af1135 0x27e20f1c4110465 0x10141e54147828e)) (q (w 0x21d4454889f114a 0x34a40d841ed90a6 0x84c17582108363 0x84e16a88948423) (w 0x51e0ce8249028d 0xfe40be807113c1 0x105c48e42218a4a 0x5401b423f847a))) (q (q (w 0x5aa122c48b0922 0x632135c4050556 0x46a155c167097e 0x189a156c4fb09fa) (w 0x9aa15fc80512e2 0x2cbc313426b8e02 0xb4e429884f1a4e 0x6c20bcc179016d)) (q (w 0xb8618983110472 0x45633b811504d5 0x20ac172cae1135d 0xbae24088f885cf) (w 0xbb61e48b8916a1 0xbc627d84fd11ad 0xc1a170c2e103ed 0x250c3e942f383a2)))) (q (q (q (w 0x68c05b430182aa 0x21d438288528347 0xc0e01280c90242 0xff41bd8499006d) (w 0x4341dc83f707f6 0xa4a182c00906ea 0x23e44d4817d0582 0xa4e13c8a4f08b2)) (q (w 0x30c426a8497004d 0x9e1788405135e 0x87a184c2630445 0xc2405b427784ee) (w 0xb3452482e08613 0x1f2c40582730a6e 0x71c33b889b110a 0x1a42170c1fd128a))) (q (q (w 0x574224849d077e 0xff40b182330932 0x108c1cc415d87ba 0x1c7464482ff0aaa) (w 0xc4418986070dfa 0x155218bc1fd137e 0x3c20f8c1d103e2 0xdcc18b81b7035e)) (q (w 0x420dbc4ed0866 0xca4554816b03e6 0x4629482d705ba 0x1bea0b5c38b03f1) (w 0x88c05b41f3831a 0x1ee400883ce8447 0xc7618280c88637 0x271a04bc097016d)))))) (q (q (q (q (q (w 0x23441cd8a0b017e 0x2fe29d82f5046e 0x65c1288b870c5d 0x14ec0ff839b04ba) (w 0xbd42528d4c846f 0x4ee29d82370276 0xaaa11bc4f31265 0x73624a893f039a)) (q (w 0x32e16482390195 0x149211cc2e918b9 0xbbc229425185d6 0x4ee279813a84bb) (w 0x7d629d806103e9 0x13b40db81f101c5 0x1c04087827c8557 0x10ac58a410f838e))) (q (q (w 0x872174cabd0c16 0x129455542ab8556 0x2a72175c509002a 0xbbe00a89b70fe6) (w 0x992066c0cd10f9 0x12740f142658c0e 0x10602089fe83c7 0xfac2ab85a51b05)) (q (w 0x288c25e84af0962 0x27c19a42f58406 0xc3204fc1d5192e 0x183c13680550966) (w 0x91c14640558042 0xec402a8167043e 0x273c1f685590abe 0x80c51187ab100e)))) (q (q (q (w 0x60640581890302 0x130425f81e31461 0x213c42984ed0a52 0x1c9442588471086) (w 0x104622418983fa 0x78e3408a3c8083 0x29543a9807b0431 0x374032421f816e)) (q (w 0x9061378240851b 0x9be01b84930165 0xc3624580151191 0xf41d18a63016d) (w 0xa0409386c307fa 0x3043608c0d1816 0x1e744758280863f 0x16942ce84ed10da))) (q (q (w 0x26fc5cf80150c16 0xc7c139826f03fa 0x30449e82410916 0x9060a6814f019a) (w 0x29540ea80330545 0x1f043cb8003016e 0x53c0a6824110ee 0xb640004033819a)) (q (w 0x302c69388cd0483 0x285c11980cd029a 0x2137c033029e 0x285c0a687910502) (w 0xb6a190c033029e 0x1e546b88a3b06b6 0x10ac37842db8916 0xdc2d185a50647))))) (q (q (q (q (w 0x21b40bf84ed00be 0x9cc16d82d90ee6 0x26fc060893d0d42 0x17e119848b03fa) (w 0x6cc0bf849f03c5 0x1a843ca87610756 0x8cc12d80c1127a 0xbc402f85090482)) (q (w 0x71c38080cd029a 0x9bc019814f142e 0x96c0a6890d0642 0x17e019814f142e) (w 0x17c001821f1089 0xe0028033029e 0xd412780990075 0xf404f85c28067))) (q (q (w 0x35dc1fe8033016e 0x193c18f80db01aa 0x3340608021127a 0xc09f814d029e) (w 0x8944e2403b800a 0x75464b8bb907da 0x131c163823a80bf 0x11440e880d301e2)) (q (w 0xbec18388c91816 0xff418781c90466 0x2a542c989870ab6 0x6a45e888bb1806) (w 0x93c1b5812502fa 0x2040a680cd006a 0x288c010860f0cbe 0x30449e82f90406)))) (q (q (q (w 0x53c001813f04e6 0x4dc3ce40998076 0x2dc01e827500be 0x193c0a680cd0132) (w 0xbe40fe87250042 0x4fc13980c1127a 0xee01d814f0006 0x1cfc6b1847b0f21)) (q (w 0xee01d800480bf 0x1e5204cc30d18b1 0x9d401b813702a2 0xcc05b8a01007a) (w 0x68411983fd0e62 0xd41ee80990426 0x1c842798509019a 0x53409f8273038e))) (q (q (w 0xce001803b000a 0xbe42618c0d0811 0x30449e803300be 0xc0a6814f027e) (w 0x2da001c0030032 0x92c05b40198336 0xee10382608067 0x2da02fc19d016d)) (q (w 0x85c05b4087810e 0x33612180b6813f 0x2da069c1dd016d 0x196405b40d58e3e) (w 0x4961038a7a81e3 0x25f20cdcbf9016d 0x2f8405b419d840e 0x72663380b68353))))))) (q (q (q (q (q (q (w 0x2da0eec985016d 0x2e6405b4107820e 0x85e5e680b683c7 0x2da057c0af016d) (w 0x1f9c05b421f9336 0x90658f80b68477 0x2da121cd0f016d 0x81c563424b93ba)) (q (w 0x986103862e849f 0x28d2137c2071941 0x1f5405b42c7840e 0xb6e4d580b685b3) (w 0x2da0cac195016d 0x81c6b442f19992 0x40e103810285f3 0x2da0a0c141016d))) (q (q (w 0x81c1b8430d94ee 0xc861038428863f 0x2da0ddc2070375 0x291c05b43258f12) (w 0xcc65e180b6864f 0x2da0fdc20703f5 0x2b5c05b4335882a 0xb601680b6866f)) (q (w 0x2da19cc3d5016d 0x138405b433b8bde 0xcfe5f780b6867b 0x3b21a0c36b016d) (w 0x5d405b40ed840e 0x5be0b780b682eb 0x2da103c249016d 0xaa405b402b8056)))) (q (q (q (w 0x9ee13d80b68493 0x2da11bc237016d 0xa4c05b425d84ba 0x51e0a380b68527) (w 0x17205bc279016d 0x4fc409405d886a 0x68420b84a1101e 0x200c26180350502)) (q (w 0x1d1c0a6878b100a 0xd40018769029e 0x124c00a80068007 0x23ec02640358916) (w 0x1672026cb9f0106 0x181a09fc4ff09f2 0x8a445d83130306 0x19dc13882cb09be))) (q (q (w 0x4fc010865f038e 0x53613981fd137e 0x207440d849102a1 0x6ac19e414f9056) (w 0x209c17288168307 0xdca0d5c82b103a 0x6c2138c753047a 0xc4c18881af02aa)) (q (w 0x197c21983731176 0x7f44df813f0042 0x8bc08d41af84e6 0x6c601a876a8237) (w 0x1ee406582c302f5 0x2b4078417b879e 0x5f46cf81c90b7e 0x2f7c158828702de))))) (q (q (q (q (w 0x77407585f5005e 0x72c131838d0242 0xa940018ca9064a 0xbe13980210cbe) (w 0x229442680271131 0x1c04364887d1142 0xb8444f4027838e 0x1694245832281e3)) (q (w 0x35c02485f90b46 0x6ac413881714f2 0x26fc0e386c9103a 0xc44153404983fa) (w 0x5540c580b9046a 0x22ec5ef83730866 0x9cc09f80210cbe 0x19dc06581fd137e))) (q (q (w 0xd7c04840d7838e 0x16f416588750226 0x17e4202810b01ae 0x4fc0e386c90312) (w 0x26fc2ce85a3089e 0x288c1df827303fa 0xa9407884ed0406 0x62412681ec8313)) (q (w 0x13540f88b7c8313 0x87442785310b52 0x10741df81891152 0x288c39281c70d92) (w 0x16742d1844f0406 0x26fc15280f109da 0x35a0c4c27303fa 0x25d443f88450216)))) (q (q (q (w 0x3c427685a30312 0x7f44df82a5004e 0x9e13982031446 0x2264437814d0ef9) (w 0x3c643e87cf109a 0x1e44119814b142d 0x210c378825f0916 0x26fc09f88410f6a)) (q (w 0x63438d414d83fa 0xb0c0038c89091e 0x122c1df80d70de2 0x5342fc8c310216) (w 0x1674215844f0b4a 0x1b2415284ed0b46 0x4fc1018a23038e 0x16dc0fe89bf04e6))) (q (q (w 0x24425f816a829b 0x10146188ba5069e 0x212c08a886d0586 0x5343e581af036a) (w 0x9cc09f81c70d92 0x3c42db81fd137e 0x1f4c155889a829b 0x4fc1018a230e4a)) (q (w 0x5ae0fe89bf04e6 0x168c08582f701ad 0x53443d8845134a 0x9c2db80f102d6) (w 0xa94001802f0092 0x80c51181fd137e 0x8c444d402784e6 0x7dc0d682fa805f)))))) (q (q (q (q (q (w 0x8430781c70cee 0x15d4622404984e6 0x209453c80f9192e 0x35e1528823104e) (w 0x19dc4508adf0ef9 0x288c01380d7038e 0x193c0fe87250406 0x22ea078c0030042)) (q (w 0x9d40c38c970652 0x91c00040f984e6 0x32c4a18167030a 0xc4c07c889b0197) (w 0xf413a83010622 0x4fc06b80f103aa 0x71c33b800304e6 0x1c94010865f0c9e))) (q (q (w 0x80c51181fd137e 0x53c0034027804e 0x207c28483dd0dbe 0x9c27982a50356) (w 0x22c42c40d78006 0x3c600a82eb0916 0x1c40d83ef00b9 0x9cc15280df01e2)) (q (w 0x206fc1c70d92 0x2078c38b0122 0x5362848a3d0756 0x53407b805d0001) (w 0xbb407881df0d02 0x18cc2fc8c3108a2 0x1ebc40e80df102e 0x1c043648273103e)))) (q (q (q (w 0x209c06086a1038e 0x3de1ad809081bf 0x9c27980df01ad 0x6ba06bc003104a) (w 0x1cf206fc50913de 0xbdc3bf808b122a 0x165c00a82eb0916 0x365c2a8887c8117)) (q (w 0x122c0908151071a 0x169407585d703ba 0x1c59c868f00ba 0x13cc15283dd0116) (w 0x30436081c70d92 0x7f44df8273027e 0x14240d782cb0582 0x31c07b848680bb))) (q (q (w 0x10142fc81150916 0x1e43ba82cd0d92 0x8430781c70ede 0x9cc09f82031446) (w 0x6bc16581fd137e 0xb2c279802d0efe 0xb602e8509035e 0x1dd203cc1511089)) (q (w 0x122c03c877f0bf2 0x1c34785a50bae 0xa94000805d005a 0x9cc09f81c70d92) (w 0xb2c16081fd137e 0x35c06f8509035e 0x55c180402d804e 0xbd40d881a080bb))))) (q (q (q (q (w 0x1e641282a51036 0x4dc037855d074d 0x30c4078845105ea 0x1e440b86330bf2) (w 0x71c3648027103a 0x26fc09f82031446 0xf40ea882703fa 0xc4128275061e)) (q (w 0x48a03cc02d04e6 0x52c521408b854a 0x22c3d088a90a6e 0x22e1528111062a) (w 0x71c33b817b1141 0x7f44df8273027e 0x31e010864f00ba 0x4fc0e386770195))) (q (q (w 0x193c02e81fd137e 0xc4401e81d50042 0x32e13982750626 0xbd40d080350efd) (w 0x52c3ad40d790e2 0x1e8406b884f053a 0xc3c18a80cb10fe 0x31c0ea803d04ea)) (q (w 0x1424152808b0b6e 0x1e413980210c9e 0x1401680270006 0xde41e68050804f) (w 0x2362028cca9005b 0xa9415c83410b7e 0xc1a03cc003004e 0x772045c1d10632)))) (q (q (q (w 0x205c063cca9067e 0x1284075817d08f6 0x16fc3b589091176 0x8432f80790e92) (w 0x9c4158081054a 0xc40e800304e6 0x311c4114079800a 0x12840be8187065e)) (q (w 0x13cc2df876b1176 0x8432f882b054a 0x2074002800300f2 0x124407e40798006) (w 0x89430082d10c3a 0x7c02485370626 0x69c010865f1242 0xd0200fc02704e6))) (q (q (w 0x14dc065c17d044a 0x38c0db40d79242 0x22943ed889f09da 0x15bc024831301ae) (w 0x8432f80790102 0x4fc1018a230e4a 0x9c13981fd137e 0x35e002807901be)) (q (w 0xe34123814b0ea1 0x5540c2820902ce 0xc4413988bb027e 0x26fc010865f0666) (w 0x14dc115822703fa 0x1e4166843301ae 0x1e1405a801e81bf 0xc445ef803d0f32)))))))) (q (q (q (q (q (w 0xb4405184a1062a 0xb3421980df0532 0x197c0e386770006 0x8ac11280270042) (w 0x1403c80d70a6e 0x27bc19984d0803f 0x4d400f80d700f2 0xc540248004807b)) (q (w 0x1e400f803d0f4a 0x6f40418a68803f 0x9840fd85651282 0xf629d851f0376) (w 0xcf400386250535 0x5f407583ef018e 0xc15288bb17be 0x10c05e812c800f))) (q (q (w 0x74403a838d0966 0x1c5438c86290c6a 0x1c16282cf1912 0x197c2db81350ed6) (w 0x20943d7813f0042 0xc53c85a30856 0x7c0fe89bf04e6 0x83438a8c88800f)) (q (w 0x205c5f4810b0506 0x2e41a080c70066 0x2f7c0be818b01d6 0x197c2db80811176) (w 0x1ebc1018a230042 0x9cc2d18003104a 0x7c01381fd137e 0x1c6404586348067)))) (q (q (q (w 0xcc14788651912 0x208c53c80070f1a 0xc3d7882500d6 0x1c94010860f0b6e) (w 0x7f44df8273027e 0xbcc0714007803e 0x22ec06583728067 0x9c010865f0102)) (q (w 0x13b418b80328087 0x288c39280210c1e 0x26fc139813f0406 0x15bc3bd82c903fa) (w 0xb2c013801f0b6e 0xb2c12a87630086 0x1e00280070086 0x16c445d82c1197d))) (q (q (w 0x65428f819702fa 0x1429d808109e6 0x9c010865f000e 0x61c0204007803e) (w 0x20944118a7903aa 0x80c51187250f5e 0x7f44df8273027e 0xe34123886c8067)) (q (w 0x6141888209168e 0x10cc1b98155030e 0x4fc010865f1176 0xcc0fe89bf04e6) (w 0x1df2020c003000e 0x8432f864f01f2 0x104165877b0596 0x1400380030066))))) (q (q (q (w 0xcc279803c8067 0x7c01382a5000e 0x7e07381c4800f 0x4bc19d80190535) (w 0x85a013c1dd1952 0x1d1c011835b02ba 0x8fc07085290a22 0x204c405880d139e)) (q (w 0x1fec403880f100a 0x1c940e380070006 0x8e1018a2303fa 0x14440be835b0611) (w 0x269443e88c701c2 0x75c43f887b1106 0x1c946548023012e 0xcf4013402383fa))) (q (q (w 0x8e0118004804f 0x203c40981ef057d 0x13cc0bc86df0ff6 0x8e0118003000e) (w 0x992019c16f00a5 0x144411489150a5a 0x1da43a3855d0abe 0x98c0a583ed06b6)) (q (w 0x97c192878b0396 0x203c40387ab0002 0x30449e89cf101a 0x1c9440581c70cee) (w 0x1fec4028ca903fa 0x1ec0070006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966170),(1,193),(2,114),(3,55),(6,1121528812796502220),(7,16107331696),(8,61146942257474661218891827075759939618),(9,98967590600851),(10,127008090284239),(12,100616522227758),(13,517972787932028935),(15,9187564032779745599534),(16,432),(17,136355549667374),(18,9150620989089882620001),(19,932345738716954670),(20,1414216048928243759),(21,118761685311534),(22,1121523315238363278),(23,1080990362124550243),(25,8486322007113162866734),(26,8523328107238746955801),(27,1753174),(29,7084346956007787855919),(30,8855473097106548219950),(31,411077715827796721407849408258558233034758),(34,1360118426701742121),(37,1941675),(38,9187559539076192919756),(39,1035945575932190859),(40,1121523315238363182),(41,8486322022506594091054),(42,34760565327021163950759978),(43,8892366588004559020166),(45,648571127261962287),(46,1360219033223684131),(47,127005875298350),(48,119309226369078),(49,127005874454574),(50,1080977172481114166),(52,923333041904107668),(54,91282754682830183748460558),(55,30226576990133590396829724),(59,15906488491),(63,544997684231667760),(66,84672462856327),(67,9731956782),(70,517963990832963606),(71,968387731620216967),(72,481935193277063238),(73,9597673518),(75,113811735502894),(76,136353334214745),(77,1035891693687857202),(78,824243403734728790),(79,97317987409966),(80,1121528264047124661),(82,32946032782360415232712738),(83,936862531476611143),(84,136905372663886),(85,1085462629361762350),(87,62871780364720491245666350),(88,7896138809285666750528),(89,85769625198616),(91,118209782013998),(93,517972787932512298),(95,616566985868164851538708660368),(96,428),(97,62129386946608),(100,1035928528602734689),(102,97318390079534),(105,95119232557102),(106,64685206127272410330783790),(108,1116993322700849286),(109,193520556802136),(110,1116992769656299574),(112,108203325485551235583762470),(114,1693419987324829752),(116,3367551376800496292246586264113355109792301090),(118,927842139089559599),(121,1585333595798208599),(122,1805998431794724936),(125,136903090692231),(129,8486470661088258187311),(131,74962293209700666021568558),(134,9150670554527864299720),(135,2434168957718266375670546225823778),(137,297135835857889432578000748568),(139,386577386038335467288713041540026365878298),(140,9150449851751534698543),(141,13577312604388730609711),(142,11142914411437013393498),(143,8855486620552029077654),(146,8486326515111373619247),(148,72539681657421262584520751),(153,1612415116274950179),(156,56995538679603557308529388907885961238),(157,1121528813870235793),(158,819741454247182390),(160,810742502202130478),(161,12987624847057311547472),(162,9187514495932623872204),(163,1040432129304018990),(168,284757040333823350210204196942),(172,203417369329699),(173,126458199326809),(175,24832032869),(176,127008761110697),(177,116562259992721),(178,111234457600773039487164461),(179,14905419600110310195234),(180,2292159902540046377447467346436130),(182,103371644007129451894333462),(185,1116998266543276096),(186,8855261411430716538926),(187,98967590600871),(188,9150666051479267631150),(191,1585320400987488281),(192,38218996562124561088056276913681154087),(193,963870386352644142),(198,1824012830304206920),(199,1085495068377948360),(200,117661569327182),(201,356561491731969616492093907023),(203,9187564043223227007144),(205,113812742160430),(206,8486326515111373692975),(207,69521130762151811252486191),(208,6510313560),(209,74962293209700666021363758),(210,12986944724889436889105),(212,1117025214175485998),(217,960673812940915499691307376719),(218,8855473096551423549528),(219,60150000983179944356001973506937389090),(224,968390482211733654),(225,132505044361392),(227,413),(228,96768164454446),(230,74837745199822246566396250951890948267435579601600538),(231,8486204898674880069660),(233,1062217236551385927838107099158),(235,9150666050926625734753),(236,79170810601488),(237,544971292194054161),(238,113809789468718),(240,11544125578),(241,1085460978416599086),(243,118209782366265),(245,8486326530504804843567),(249,1643868845209387080),(250,75264524642091273382944822),(252,1837523629186318408),(254,420),(255,1121528813870252205),(256,1121528813870096557),(257,416),(258,424),(259,1040432131384459310),(261,517967839459205205),(264,11142914320168420425742),(265,206724829847640),(266,13208332681419567013961),(268,52779779743758),(269,4243215057748501389391),(271,1040432130646196270),(272,747785607533317614725862613039),(273,93469629595694),(276,175926222954521),(281,6510280784),(283,127558852468782),(284,1121514516997644435),(285,8486466158035366625326),(288,576949579437753851419110195246),(289,1040449723772100654),(290,1040445321497026649),(292,78620316254224),(293,828762948562632750),(295,8486331036855090610223),(296,8523413693781260034214),(297,50583642390557),(299,517972787932479526),(300,63779392733266),(301,6510313552),(302,136901479964718),(308,15052993577442018517068),(309,68457675951880885720917222853313921058),(311,8486331036855224827951),(312,648580475191304248),(315,2332732150293099068549380750761994),(317,74962256289208513493475374),(318,4362567728),(319,12081062034),(320,53332421509149),(322,1040449725315334290),(324,112443752355270242096283730),(326,9150666037732418789430),(328,594276206220710150237466394638),(329,59487618297960308521250482874301079598),(330,103367400792108542871592982),(333,91268995694638),(335,100617193595030),(336,105557411618859),(337,26391433527334),(342,202317723639856),(343,616563963000060352768659734582),(346,118210788769938),(347,132502560841774),(348,132503030603822),(355,8486452634043150286895),(360,8892123343589384847416),(361,9150666037726714380353),(362,206716307021912),(364,100615448510510),(365,864776900698095662),(371,9150449813817309913152),(372,61481845719324408449308839558192717922),(374,7464753747913861870062463093432397),(375,74962293187200262151209110),(376,8597218666330316947502),(380,1035937326977835055),(385,57494141424794001620451750688401924183),(386,614091105752614994861387358305),(388,932353985658077230),(390,932330344748769326),(395,492748808054210104164257477497189914968098),(397,7464226349789387355821756234719266),(398,614091105752615017401845489761),(399,91279212552157270794166310),(400,1080943079768686639),(402,1035941725963894830),(403,8523413693231168675886),(405,1121531013564604623),(406,436899197540253725),(407,66527433523256),(408,1085458779393343534),(409,35737886384145),(410,351604291002770914896758816794),(411,1040455772629164078),(412,1121496922394984494),(413,932325396476641326),(414,86321730248750),(420,1117024662808625240),(426,517964540790104090),(439,14352026303791855362054),(441,4362534960),(443,12282282119),(446,727942899128487870845396770822),(448,100949475365906288218857486),(450,130872972157190267312922638),(455,175926222979101),(458,4464621025927287545903),(459,463919145969901590),(460,58830449360938),(461,1121528813870252208),(473,35737282355225),(479,1630361895557636173),(485,3948067152569081397327),(486,113813212414094),(487,62126769504303),(497,69521130482871455388450832),(498,12322906976431257542670),(501,63779392602162),(502,517973337956999210),(506,12766074746088867758106),(513,303),(516,927827294809759832),(536,50032141484061),(537,4362567736),(542,58827227914266),(546,136903359135890),(556,8486470661086043586694),(561,648571127262019631),(570,1540279456911474710),(572,1540278906820018198),(588,66526963753040),(589,109412029908202684592807978),(597,896338109278166472930401714218),(617,824256598410469415),(621,13355924648408021327919),(631,194620672491619),(633,227),(653,614090803521155562861629022255),(678,9150666051479267508390),(694,118211393020039),(697,130873009199294453656182826),(725,864776896872423488),(735,136352328237113),(758,1040432681274458250),(762,126458401448087),(767,8486466158039661658246),(771,15089887040847405711394),(775,3547451),(777,3350799),(778,1085481321462112361),(790,3514653),(793,8855365002463449587776),(800,3350823),(805,7600923328665922953231),(807,3547439),(809,118209782169742),(816,614054529363309102598229131288),(818,3350841),(825,8486150848334338334799),(829,864744460742484032),(831,3547457),(833,931027632500442595834974445593),(842,1855545175393804336),(847,3481935),(848,3514703),(857,3514711),(862,864741161536413760),(863,1044962122311065646),(864,3514715),(870,1035933472109625382),(873,9150670554527931367533),(876,8855473096552094556231),(879,9150666051479267893455),(914,3449191),(915,7711671320714378879023),(916,104579684274942151886290970),(969,103371644007116257754800150),(980,74961887183172657987985472),(987,927840490828922958),(988,62126769537071),(996,124528251687765581851271193),(1000,4169401058206027399182),(1006,1121528813870399654),(1074,1612345298024603689),(1111,1639370194860736556),(1112,1080969473349263407),(1123,1117019159009239136),(1135,14564319433),(1139,1630427866859126826),(1142,3481959),(1148,116010759012502),(1153,995410430440046736),(1165,1360145914559586318),(1171,132506722082992),(1172,118211527385238),(1181,6715272446999947296814),(1182,3514721),(1185,11142342363015744405542),(1192,1040449725382910154),(1197,1639370192847233067),(1202,100949106403997718168084494),(1208,1117010367546597430),(1211,1040455773166624934),(1215,864771402401169472),(1216,824241204979908742),(1220,100059182391339),(1230,66526963761232),(1231,927847086824210493),(1234,126451555524704),(1236,116010826260627),(1239,62128917250127),(1247,3449203),(1249,113812742193290),(1255,1035927977571672118),(1256,100952906816085069752877070),(1264,1360145914492403726),(1265,66526896463929),(1272,103371053648268698405306390),(1274,113254932537387),(1277,3506368),(1283,131955757547609),(1289,3481963),(1291,131955220938833),(1297,3416427),(1307,1035947225669755014),(1319,8486470663288824971398),(1328,113809789468807),(1338,8486466157489234174016),(1340,1035933475129811008),(1344,136903694032953),(1348,1121528812863414441),(1352,916185041101089603360561643547),(1358,1040449725517127830),(1359,1116979029653635192),(1363,1085494518957400233),(1375,114363102478471),(1380,13208413754460270772294),(1385,1121523315976364201),(1393,1639371844329545772),(1397,72846488431799447537066040),(1401,100953275899619970961244239),(1406,10470252679),(1430,14564376781),(1438,53330676416541),(1448,1504253408134668358),(1454,127008761258150),(1455,101167351947411),(1456,544757697290793402271590924428),(1465,100616455241874),(1466,15503646855),(1467,1121523315238314134),(1475,136904768413877),(1479,1044962122311327951),(1481,411078048925814595148352666896638757109794),(1487,136903627759817),(1490,123616834470152191827386402),(1542,136345952141401),(1548,968374534997622918),(1558,9187577558973266985127),(1559,117112015798416),(1560,1585329197751697487),(1578,16643727447),(1580,16644751449),(1581,963883576465236046),(1584,14362165337),(1588,101167352152230),(1590,136347495292971),(1592,1121514518809747640),(1593,127557711626329),(1595,8855364996965891448886),(1620,13892706350),(1622,131948911910955),(1624,69521130766659259036942470),(1629,96768164479022),(1633,132505044328583),(1640,1121523862846480534),(1645,100615649910926),(1650,13355924648408021327914),(1651,105563519320203),(1670,114363102224523),(1713,136349911556124),(1722,9150512881256066572303),(1724,411078048925822023393198867443441444667426),(1739,12765664862997775466522),(1750,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3043608a911b2d 0x80c51181fd137e 0x19c0574041886a 0xe40a980cd02c6) (w 0x1345cf802706a6 0x50407d80030212 0x9e12e8ca90142 0x3ac1598c730119)) (q (w 0x1640ee82230482 0xdc11d85ff009e 0x32a407d8001004e 0x9e002803d0046) (w 0xf740a880350ed1 0x201400088070a12 0x8c0288037000e 0x2b40ba4023804e))) (q (q (w 0x32ec14d80d31a1a 0x32a4011805f043e 0x270a011c005004e 0x13cc0bc40279962) (w 0xe606e899c806b 0xc940198d0d07fa 0x204c6548023060a 0x2a40038805000e)) (q (w 0x1c01183dd00c2 0x1840544033800a 0x3ac09c8478807b 0x1da40cd81dd06b6) (w 0xcb43c58183027a 0x20144b88803086a 0x204c0308015006e 0x8c3fd803d066e)))) (q (q (q (w 0xcc003800307ba 0x5da019c00509e6 0xc240558241170e 0x17fc0138a3700b2) (w 0x260201ec023012e 0x17d40a083b50472 0x10641e6801f07ee 0x8c01e800d094a)) (q (w 0xc34673400d812e 0x54a01ecca90ca6 0xcec0f0812f03c6 0x8c0018653007a) (w 0x21f201ec0971952 0x944d288670082 0x17fc01383a3009e 0x32a401e8097006e))) (q (q (w 0x9e01980230352 0x9c12e800d0151 0xcc01183dd1952 0x162c06a400d800a) (w 0x32a414d40278392 0x1afc4bb8b5d004e 0x3402f802309e6 0x52c57e400d8066)) (q (w 0x492011c105010a 0x42432981eb019e 0x1fec08c880e804f 0xce0068003000e) (w 0x75405d83fd014d 0x21f4117807f1592 0x21fc441887b134a 0x7f43928003103a))))) (q (q (q (q (w 0xc6c44c403d801a 0x71c38088891142 0x106010864f00ba 0x10e01981d70079) (w 0x102024c0030541 0x83c63680491236 0x10c03880891162 0x34010864f0006)) (q (w 0x3840be83768087 0x209c41288231056 0xcc0fe87250006 0xf3c2698942809b) (w 0x8540f98ae2809f 0x226c01783ed0416 0x10f41898267009e 0x84c1e181d50616))) (q (q (w 0xf424880f30932 0x24f4020856d006e 0x193c0e387210182 0x7f439280210c1e) (w 0x29840908095001a 0x10c0268033020a 0x10f4133804e807b 0xf44548c6d114a)) (q (w 0x4145308121009a 0x34010864f0086 0x99c21e40338066 0x194c01ec1eb0242) (w 0xf40a440418212 0x1c4044806c807b 0xce01980048087 0x2afc1d186d30aad)))) (q (q (q (w 0xa0408b80da809b 0x2cf41c784c3024e 0x30449e862d062a 0x1da2027c1c70cee) (w 0x3744ce83fd0f92 0xcc40281c71026 0x14600380030ff6 0x14400187a91039)) (q (w 0x19e02787a480b3 0x22543ed8875153e 0xe12012c0c9004a 0x2ec002406b845a) (w 0x75402085ff0746 0x94036c87d10f6 0x1d6006805100b2 0x83a02dc05b0431))) (q (q (w 0x1e6636875f045a 0x1fe038808900b5 0x164028802500ea 0x5fc3c14059801a) (w 0x30449e83fd0932 0x25418e803280eb 0x2292040c05100b2 0x1d40408c6d009a)) (q (w 0x25404780371986 0x80c51180590066 0xa8a026c051001a 0x1cc16b831304ee) (w 0x118c13e81d5087a 0x21f443b875300b6 0xff421087270286 0x2c40828a610242)))))) (q (q (q (q (q (w 0x240198095011e 0x30449e80590016 0x2e026800d00a2 0x43400583b9157d) (w 0x240198cc3000a 0x2e026888300b2 0x46c06183c512b5 0x1bf4277859d0b76)) (q (w 0x2e4c30382ff0dae 0xb74380864f137e 0x840fe83110626 0x8bc3dc83cf038e) (w 0x193c18880e88067 0x8bc01087b9079e 0x8841d188e6809b 0x1460ea837912a2))) (q (q (w 0x5401b81511005 0x201c28483dd00c2 0x1c409800b048a 0x560038805000a) (w 0x1c8408e821302a1 0x840e380370c9e 0x14241ee86df0a9a 0x91400a84f302c2)) (q (w 0xff402840598016 0x8cc01b864f1446 0x206c0a880210406 0xf74001881f104a) (w 0x1461228509001a 0x26a42c582c115d5 0x122414282ef0b0e 0x1ce1bc8109171e)))) (q (q (q (w 0x1a0c01b81510ee5 0x13cc28483dd00e6 0x8433f805100b2 0x1c84109823307fa) (w 0x2c1228015038e 0x1c4329803680a3 0x52c04c807902a2 0x843d2864f153e)) (q (w 0x20ac3ed8875009e 0xf740018051112a 0x2c5ba8509001a 0x89430a4015802a) (w 0xccc1b9832f0ea6 0x21fc04c877505be 0x21f440e81d5009a 0x5444188770f82))) (q (q (w 0x142400680070006 0x754026400b8016 0x1f0443e881d10fe 0x56003800310ee) (w 0x17aa005c00b0009 0x159c0ff82010656 0x604401405182ee 0x2624406822f0546)) (q (w 0x1c00187fb101e 0x124c4f84059801a 0xf401b80eb0ed6 0x209440e80430082) (w 0x30435980fb0006 0x2c00680210c9e 0x26c0138036807b 0x8442d282ff00e2))))) (q (q (q (q (w 0x31a40be8c2d1286 0x3ec1e787b90582 0x8432780590142 0x15ca020c00b001a) (w 0x1541608317014a 0xe640db88650782 0x32b4450802f07da 0x104446889b10e2)) (q (w 0x1c94511803d00ba 0x840fe82030c9e 0x2c02c800d0b6e 0x2d7c66d402f800a) (w 0xf3c1c282c100e2 0x203c4c4804c807b 0xc3fd87ab100e 0x340178509000e))) (q (q (w 0xdc33d81508083 0x207c40e897f005a 0x1428483dd0006 0x156005802f0002) (w 0x22ba02cc1091539 0x166c0b280450a9e 0x1b9c37d82e30236 0x63433285270b4a)) (q (w 0x124c13485d90bae 0x544245848f091a 0x111402c8037086a 0x1a5415682c10516) (w 0x1c11783cf0f72 0x14242db800d07ba 0x8432781c70e02 0x11600581fd137e)))) (q (q (q (w 0xb401b8a0702a1 0x11444688a10086 0x1428483dd0006 0x15401780410002) (w 0x2c00680210c9e 0xbc284800d002a 0xdc2d58354808b 0x336c0168121025e)) (q (w 0x10a016c00b0006 0xc412802d0806 0xb60008005001a 0x8bc07f803d0041) (w 0xf4016881c807b 0x104006802f0006 0x12016c045001e 0x2c1ee80a900c2))) (q (q (w 0xea017c02d000e 0x70c0a98069053e 0x70404480c5019e 0x9c09281eb058e) (w 0x340018109094a 0x2c1ee80a901f6 0xff45968144804f 0x2a424580270466)) (q (w 0xb4005802f07ba 0x2e1c0c78050804f 0x9c29d87dd15a6 0xf7405488df09e6) (w 0x9e005802f005a 0xbc07d807f00d9 0x9c001881d0016 0x1c9c1cd402f801a))))))) (q (q (q (q (q (q (w 0x5f4151403b844a 0xbc01d84f30fba 0x9c40e887d03aa 0x2c0068003005a) (w 0x10ac09083f48017 0x2dc0848a4f15e6 0x1b04350800b102e 0x1c3fd80630182)) (q (w 0x6c1be400d8006 0xe0436685110c82 0x3401b8a7504d2 0x122c4128a79077e) (w 0x96c35087251446 0x3040fe8203135e 0x1fec31980631046 0xc40f8827102e))) (q (q (w 0xa32006c00b000e 0xb4a00dc00b000e 0x3c245835b0fa2 0x2dcc03884850912) (w 0x42402f814711f2 0xa6a013c00b04f6 0xb600480190126 0x2c279832703ae)) (q (w 0x6e006801b004e 0xdcc21582c118e1 0x8a438c8ba50512 0xe1c08981f901ea) (w 0x16dc4e783bf05d2 0x18440788070f56 0x19dc2288469101a 0x288c0fe89bf038e)))) (q (q (q (w 0x9e00580070406 0x6cc00e838b06dd 0x142400083e50122 0x30412d86a1004e) (w 0x1ffc403801b00ca 0x340058c77101a 0x200a00ec469000e 0x1f2013c80b0796)) (q (w 0x1ca430983650256 0x9a411e809107ca 0x1424176810f0002 0x1c0435086c1004e) (w 0x71c03280c104b6 0x13cc406801d006e 0x201c40787ff18ee 0x3400580070f56))) (q (q (w 0x1d32000c01b0b6e 0x73c0fc814b16a2 0x9b418a823d174a 0x10cc1b9838709f2) (w 0xd6c1c1825907d6 0x176424385a50582 0x122c22881590ba6 0x8cc12d86a1137e)) (q (w 0x293c21580c103fa 0x21c50b81090016 0x5f422c80d10ca6 0x34527811f11f2) (w 0x2dc005801b04ba 0x121200ec0010212 0x90c35f82510ba2 0x4084801d00be))))) (q (q (q (q (w 0x8ca00ec4f30036 0x59a013c00b18b6 0x5a40c6837310ca 0x1dbc0d082290416) (w 0x2843db81e50322 0x13b401384110816 0x21343da88471096 0x4193825d001a)) (q (w 0x1c940e3867709e6 0x2c00e803703fa 0xf2c3b9400d8036 0x13cc1938c6102b6) (w 0x5fc202800b006e 0x1b240068405135e 0x400e8037038e 0x2dcc02f8458801b))) (q (q (w 0x6e00580b70212 0x2dcc0758a07072d 0x1b64450825702fa 0xdc005884f1136) (w 0x4006800f0036 0x9e2798326803b 0x34007801b003a 0x21ea000c00b0002)) (q (w 0x1c402800b0526 0xb040438270801b 0x1c940068243028e 0x6c19c888303fa) (w 0x207400388050212 0xb7c072400d8006 0x220c4638c550eea 0x20740038805006a)))) (q (q (q (w 0xdc0e387210006 0x3e000887f001a 0x3ac00ec29510cd 0xd8c12b817d16e6) (w 0x1acc005884510f6 0x21f400388050182 0xdc0078339004e 0x4402887f001a)) (q (w 0x30a000c00b000e 0x18411783cf1502 0x463b83951026 0x203c00187fb0016) (w 0xb9c40b400d800e 0x42007c00b0006 0x122c1a481b501c2 0x1c943dc82f9090e))) (q (q (w 0x71c38082ad03fa 0x84327805d045e 0xf3c16082bd02fa 0x10144cf40118212) (w 0x17b40988c6d072a 0x2d7c13f81710022 0x1c40be86531286 0x79c3278385057a)) (q (w 0xf3c3dc80210582 0x34084800b0006 0x3e000800f045e 0x30c4325814b0b55) (w 0x3408488170522 0x400189fb127a 0x4c44cf40118016 0x28428485ed04d6)))))) (q (q (q (q (q (w 0x33c4a1827f03d2 0xaf415d865302fa 0xe1402e82c100e2 0x4411783cf0f72) (w 0xc0e380210c9e 0x34084800b0002 0x27d2007c00f0b6e 0x19ec4d740118016)) (q (w 0xdc0058003102e 0x146c0004027801e 0x1982017c0270016 0x6e414584930626) (w 0x1ee44d783950186 0x1c0178405079e 0x9c117800f006e 0x754019402f8002))) (q (q (w 0x214c3da8847009a 0x43a019c00b000e 0x101411783950fb6 0x401785090066) (w 0x31cc0e9402f804e 0xaec0df80eb0296 0x3b413f826f18d2 0xc4fd899f0142)) (q (w 0x1ee41e782c10016 0xb8a019c0370002 0x43c134852d0cca 0x10144d780c302fe) (w 0xf3c3dc828b0d2a 0x8bc0e38701055a 0x14240088d78806b 0x17401a80330626)))) (q (q (q (w 0x1c04327828b055a 0x841e787b9127a 0xbc2db89fb038e 0x3c01b8027045e) (w 0x3400080070006 0x52c0948320801b 0x213c438804f0f42 0x343e9888d104e)) (q (w 0x3600580010006 0xc7a007c9e3079d 0x284634817d0296 0x2014005884510fe) (w 0x142400a4011800e 0x1e5c00788830022 0x1ee432782c1062a 0x207443f8021079e))) (q (q (w 0x140018001001a 0x11640188b728003 0x2c0848103056a 0xc03187fa801b) (w 0x8dc0fa400f800e 0x429d80070006 0x1da425082d08023 0xc40288130b7e)) (q (w 0x68a00ac001000e 0x21c15c80010096 0x1ea2013c001056e 0x9c00a4025804a) (w 0xe200ac0010572 0x1ffc4098747080e 0x9e0058007100a 0x6404981e10445))))) (q (q (q (q (w 0xc01240098012 0x36b42ad81068033 0xdcc0e58553044a 0x21f416f849b0756) (w 0x21ec4d2877510ce 0x6440e88451106 0x400181a90012 0x8145098015004e)) (q (w 0x126c40140098016 0x814509880d1312 0x2c00387ff1016 0x20ac6ba8078802b) (w 0x229200cc00b0006 0x3401b80c90606 0xc00589fb0d82 0x21f2011c0150046))) (q (q (w 0x211443389a509b6 0x9600582051426 0xbe0058003033d 0xc63b781db0e99) (w 0xc4019c1930ce5 0x642488499005e 0x8432780250046 0x2400a800d006e)) (q (w 0x81c17e40098016 0x2a9c19381090486 0x49c19a402389e6 0x1e2c25083150986) (w 0x201440988030ed2 0x21c0a5833100be 0x3e0078001000e 0xc0078023004d)))) (q (q (q (w 0x3e00080090016 0xe144f0822d0eb1 0x194c5b9807102fa 0x2742011c64f0212) (w 0x52c3a3807b080e 0x814027869f0f16 0x201c40287ff1006 0x1c00187fb0f56)) (q (w 0x94a012c00f0016 0x16ac40d878d0d7a 0x9e0058003102e 0x358c3b18777009d) (w 0x1d82017c4a1181a 0x1f243b18773009e 0xbc11982d507fa 0x9c0e387210002))) (q (q (w 0x19c43a40358296 0xd401cc8950fb6 0x21f201ac14b004e 0x219c3cb843103aa) (w 0xc0a58035103a 0x4245794035801e 0x36401b848b0262 0x3b40b9899d0d3e)) (q (w 0x1d240138407040a 0x2c00188171056 0x240128b75001e 0x1f2439e4027806a) (w 0x316424c83fd080e 0x640118031006e 0x2c07680d90262 0x945ba800f0002)))))))) (q (q (q (q (q (q (w 0x71c01380350012 0x1022004c0210c9e 0x2401c800b005e 0x16a004c027006a) (w 0x2074422875300f6 0xc00780350012 0x339403740098016 0x273c40681cb077e)) (q (w 0x2bcc080893b00a6 0x1da40bf849f006e 0x101c119825b08a2 0x4d409e814b0e8e) (w 0x18400587ff100e 0x1a7c00381c70d92 0xda007c2051426 0x1d1c203817f0056))) (q (q (w 0x1b2400787690296 0x20143ff8061038e 0x3e008800b000e 0x20743b581a50e91) (w 0x660058003102e 0x1dbc39e89650ef5 0x121c2e889268047 0x7c02b8929084e)) (q (w 0x23e4009809d013e 0x8e409789a9087e 0x42400d833d149e 0x974008800b08d2) (w 0x24000800f005a 0x13b414440138296 0x12fc0c6884d0e36 0x9244218413086a)))) (q (q (q (w 0x68401983c31096 0x1c4011849302fe 0x260419c812f0292 0x52c2db800b05b2) (w 0x1b2401b800f005a 0x57c102869f038e 0x2400881fd137e 0xa543bd400f8026)) (q (w 0x5b200fc76f0ee6 0x72012c0c10d66 0x940c8815b0926 0x3c19e80eb003e) (w 0x4c01b80c10d66 0x3e00480110016 0x14241574013802a 0x242b780030026))) (q (q (w 0x4e00380610002 0x804617890316c1 0x3344023819703fe 0x14ec5bb81990292) (w 0x30640928b730262 0x3b4000814b0212 0x10bc03740158016 0x1e4c23a84130786)) (q (w 0x6443a681a10466 0x2c06086b3108e 0x7641f1401f806e 0x101c0bf8022804f) (w 0x52c00f802700f6 0x1a7c0e386c9026a 0x8e01b800b040a 0x8c422801d10f5))))) (q (q (q (q (w 0x49406080eb0d66 0x5401b800b01da 0x52c27980be803b 0x40018015003a) (w 0x3c00580130012 0x130401f81cc802b 0x8a4116841301de 0x210c0d082330766)) (q (w 0x6443b7874d003e 0x8432786770f6a 0xdc0e386c90032 0x2c0fe89bf02be) (w 0x76410d8750803b 0x1ec035401f8eae 0x74422401f803e 0xdc3648019003e))) (q (q (w 0x48400681c70042 0xddc0ce817d0292 0x5c5ba81050296 0x3c00980ed002a) (w 0x200a007c00b026a 0x176417881cb0862 0x9f421982250582 0x1843c58011062a)) (q (w 0x4e00380030ff6 0xb6a00ac04f1085 0x42400d8a4f01a2 0x5e016800b0006) (w 0xadc15c80770b21 0x124c0bf840907fa 0x1b24000800b0166 0x4c00b8037038e)))) (q (q (q (w 0x145a00cc009001e 0xb04125817d134a 0x9f421988ed044a 0xdc18a8363040a) (w 0x2074422879710f6 0x4c0058003002e 0x4e00c8009001e 0x4a00bc1b70f3d)) (q (w 0x200a008c0090022 0x1e2c40387ab009e 0x1c00187fb001e 0x1e42003c007100a) (w 0x2c42287b5002a 0x93c14b826e8027 0x560008a890bae 0xc02484ab1049))) (q (q (w 0x6600582051426 0xe3c3cc80170f39 0x81450981c70cee 0x1e741b181ce802f) (w 0x122c07580248037 0x760058015057a 0x42b782c1002d 0x57c00981330b6e)) (q (w 0x81447681fd137e 0x99c0144017806e 0x6c07583150576 0x74245817d004a) (w 0x2c010860f002a 0x57c01b8013002e 0x7f44df8019001a 0x1c0048011001e)))))) (q (w 0x4ec0018152800f 0x3c00380010016 0x50012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h76 h79 h80 h95 h97 h112 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4039,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1120 82),Z2016,Z3323⟩,⟨⟨(R u79 Z328 79),(R (R Z4138 u112 112) u121 121),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1287 u93 93) u121 121),Z2211,Z3620⟩,⟨(R u79 Z551 79),(R u29 Z1453 29),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z924,(R Z1794 u97 97),(R Z2883 u55 55),(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3428⟩,⟨⟨(R Z374 u16 16),(R Z4158 u117 117),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1334 82),Z2242,Z3686⟩,⟨Z618,(R u126 Z1542 126),(R Z2644 u123 123),Z3858⟩,⟨Z963,(R u98 Z1839 98),(R Z2937 u61 61),Z3957⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4103,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1210,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3506⟩,⟨(R u65 Z434 65),Z1394,Z2331,Z3739⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2681,Z3898⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z3091,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z281,Z4120,Z281,Z281⟩,Z1229,(R u98 Z2154 98),Z3582⟩,⟨Z504,Z1414,Z2456,Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R Z2778 u62 62),(R Z3918 u76 76)⟩,⟨(R (R Z1074 u93 93) u117 117),Z1965,(R u126 (R u125 Z3210 125) 126),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4043,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,Z2021,Z3333⟩,⟨⟨(R u79 Z335 79),(R Z4143 u117 117),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3637⟩,⟨(R u79 Z557 79),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2594,Z3832⟩,⟨Z936,(R u34 Z1800 34),Z2901,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4076 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1185,(R Z2063 u112 112),Z3441⟩,⟨⟨Z382,Z4163,Z382,Z382⟩,Z1349,(R (R Z2271 u76 76) u112 112),Z3704⟩,⟨(R u29 Z637 29),Z1617,Z2652,Z3866⟩,⟨Z967,Z1860,Z2969,Z3982⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4107,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,Z2117,Z3539⟩,⟨(R u65 Z443 65),Z1399,(R Z2354 u62 62),Z3758⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1719 34),Z2696,Z3903⟩,⟨Z1021,(R u34 Z1922 34),(R Z3096 u59 59),Z4004⟩⟩,⟨⟨⟨Z293,(R Z4125 u109 109),Z293,Z293⟩,(R u29 Z1236 29),Z2170,Z3591⟩,⟨(R (R Z511 u66 66) u76 76),Z1424,(R Z2460 u16 16),Z3800⟩,⟨(R u82 Z901 82),Z1766,Z2795,(R Z3923 u76 76)⟩,⟨(R u18 Z1081 18),(R Z1984 u55 55),(R u126 Z3221 126),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4047 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2028,Z3341⟩,⟨⟨Z342,(R Z4147 u121 121),Z342,Z342⟩,(R u18 Z1306 18),Z2229,Z3644⟩,⟨Z573,(R u29 Z1501 29),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z941,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,Z2070,Z3488⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),Z2285,Z3721⟩,⟨(R u79 Z646 79),(R (R Z1630 u16 16) u31 31),Z2656,Z3881⟩,⟨(R u18 Z972 18),Z1872,(R u126 Z3004 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4111 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,(R u34 Z2128 34),Z3546⟩,⟨(R u65 Z450 65),Z1403,(R u63 Z2385 63),Z3764⟩,⟨(R u80 Z817 80),(R u98 Z1737 98),Z2719,(R Z3908 u109 109)⟩,⟨(R u29 Z1032 29),(R u98 Z1937 98),Z3117,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z300,(R Z4129 u109 109),Z300,Z300⟩,(R u29 Z1247 29),Z2185,Z3596⟩,⟨Z520,Z1433,Z2512,Z3806⟩,⟨(R u82 Z907 82),Z1777,Z2870,(R Z3929 u76 76)⟩,⟨(R u18 Z1089 18),Z1997,(R u63 Z3269 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,Z2040,Z3399⟩,⟨⟨(R u79 Z346 79),(R Z4153 u117 117),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1325 82),Z2236,Z3680⟩,⟨Z585,(R u29 Z1508 29),Z2624,Z3847⟩,⟨Z952,(R u98 Z1828 98),Z2922,Z3953⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4093 u117 117),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1200,Z2083,Z3495⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3733⟩,⟨Z691,(R u80 Z1649 80),Z2673,Z3885⟩,⟨(R u18 Z985 18),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3085,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,(R u98 Z2145 98),Z3575⟩,⟨Z460,Z1410,(R u63 Z2396 63),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),(R Z3913 u117 117)⟩,⟨(R u29 Z1043 29),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z307,(R Z4134 u112 112),Z307,Z307⟩,Z1259,(R Z2196 u59 59),Z3616⟩,⟨Z532,(R Z1444 u76 76),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u82 Z914 82),Z1789,Z2878,(R Z3933 u76 76)⟩,⟨(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3273 63),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4040 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),Z2018,Z3325⟩,⟨⟨Z329,(R Z4139 u112 112),Z329,Z329⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z554,(R u29 Z1455 29),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z926,(R Z1795 u97 97),(R Z2884 u55 55),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3432⟩,⟨⟨(R Z377 u16 16),(R (R Z4159 u117 117) u121 121),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1337,Z2247,Z3688⟩,⟨(R u29 Z624 29),(R u126 Z1545 126),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z964,Z1852,(R (R Z2938 u59 59) u61 61),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4104 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R (R Z2112 u97 97) u109 109),Z3521⟩,⟨(R u65 Z437 65),Z1395,Z2333,Z3741⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1669 1) 34),Z2682,Z3899⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R Z3092 u59 59),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z4121 u121 121),Z287,Z287⟩,Z1231,(R u98 Z2157 98),Z3585⟩,⟨(R (R Z506 u66 66) u76 76),Z1418,(R Z2457 u16 16),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,(R Z2779 u62 62),(R Z3920 u76 76)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z1979 u55 55),(R u126 (R u125 Z3211 125) 126),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,Z2025,Z3335⟩,⟨⟨Z336,(R Z4144 u117 117),Z336,Z336⟩,(R u18 Z1299 18),Z2223,Z3639⟩,⟨Z558,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2598,Z3835⟩,⟨Z937,(R u34 Z1801 34),Z2904,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,Z2064,Z3452⟩,⟨⟨(R u80 Z388 80),(R Z4165 u121 121),(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3716⟩,⟨(R u29 Z638 29),(R (R Z1627 u16 16) u31 31),Z2653,Z3868⟩,⟨Z969,Z1866,(R Z2990 u62 62),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,(R u34 Z2119 34),Z3540⟩,⟨(R u65 Z446 65),Z1400,(R u126 Z2374 126),Z3760⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 (R Z1729 u2 2) 34),Z2697,Z3904⟩,⟨Z1023,(R u34 Z1923 34),Z3111,Z4005⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4126 u109 109),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1239,Z2172,Z3593⟩,⟨Z512,Z1425,Z2488,Z3801⟩,⟨(R u82 Z902 82),Z1768,(R u126 Z2799 126),(R Z3925 u76 76)⟩,⟨(R u18 Z1083 18),Z1985,(R (R u126 Z3229 126) u128 128),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1155 u31 31) u55 55),Z2029,Z3390⟩,⟨⟨(R u79 Z343 79),(R Z4148 u121 121),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1316 82),Z2230,Z3651⟩,⟨Z574,(R u29 Z1502 29),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z948,(R u34 Z1813 34),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z146,(R Z4085 u112 112),Z146,Z146⟩,Z1196,Z2074,Z3489⟩,⟨(R u1 Z415 1),Z1375,Z2294,Z3722⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z1631 u16 16) u31 31),Z2665,Z3882⟩,⟨(R u18 Z974 18),Z1875,(R u126 Z3010 126),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4112,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,(R u34 Z2131 34),Z3553⟩,⟨(R u65 Z452 65),Z1404,(R u63 Z2388 63),Z3765⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u29 Z1037 29),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨Z303,(R (R Z4130 u109 109) u121 121),Z303,Z303⟩,(R u29 Z1248 29),(R Z2191 u59 59),Z3602⟩,⟨Z521,Z1438,Z2513,Z3808⟩,⟨(R u82 Z909 82),Z1778,Z2871,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3270 63),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4069 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),Z2041,Z3417⟩,⟨⟨Z349,Z4154,Z349,Z349⟩,(R u82 Z1328 82),Z2239,Z3682⟩,⟨(R Z587 u16 16),(R Z1526 u62 62),Z2630,Z3848⟩,⟨Z960,(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,Z1201,Z2086,Z3496⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3735⟩,⟨(R Z693 u16 16),(R (R Z1654 u95 95) u128 128),Z2678,Z3886⟩,⟨(R u82 Z997 82),Z1905,Z3086,Z3996⟩⟩,⟨⟨⟨Z244,Z4117,Z244,Z244⟩,Z1226,(R u98 Z2148 98),Z3577⟩,⟨Z472,Z1411,(R u63 Z2399 63),Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2753,Z3914⟩,⟨Z1046,Z1955,(R Z3123 u128 128),Z4013⟩⟩,⟨⟨⟨Z310,(R Z4135 u112 112),Z310,Z310⟩,Z1264,Z2198,Z3617⟩,⟨(R Z533 u15 15),(R Z1445 u76 76),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,(R Z2880 u55 55),(R Z3934 u76 76)⟩,⟨(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3274 63),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4041 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1126,Z2019,Z3327⟩,⟨⟨(R u79 Z331 79),Z4141,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨(R u79 Z555 79),(R u29 Z1464 29),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z934,(R Z1796 u97 97),Z2897,Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4074 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2056,Z3437⟩,⟨⟨(R Z378 u16 16),(R Z4160 u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1341,Z2252,Z3697⟩,⟨(R u29 Z626 29),(R u126 Z1546 126),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z965,Z1854,Z2965,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4105 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3536⟩,⟨(R u65 Z440 65),Z1397,Z2342,Z3745⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z1715 34),Z2690,Z3900⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R Z3093 u59 59),Z4002⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,Z1234,(R u98 Z2158 98),Z3587⟩,⟨(R (R Z507 u66 66) u76 76),Z1420,(R Z2458 u16 16),Z3794⟩,⟨(R u18 Z890 18),Z1764,(R u126 Z2793 126),(R Z3921 u76 76)⟩,⟨Z1076,(R Z1982 u55 55),(R u126 (R u125 Z3212 125) 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2026,Z3337⟩,⟨⟨(R u79 Z340 79),Z4145,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1302 18),Z2224,Z3641⟩,⟨(R Z562 u76 76),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2604,Z3837⟩,⟨Z938,(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,Z2065,Z3456⟩,⟨(R u80 Z399 80),(R (R Z1364 u31 31) u59 59),Z2281,Z3718⟩,⟨(R Z640 u15 15),(R Z1628 u31 31),Z2654,Z3875⟩,⟨Z970,Z1867,(R Z2991 u62 62),Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4109 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1216,(R u34 Z2122 34),Z3542⟩,⟨(R u65 Z447 65),Z1401,(R u126 Z2375 126),Z3762⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1735 98),Z2699,Z3906⟩,⟨(R u29 Z1025 29),(R u98 Z1932 98),Z3112,Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4127 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1242 29),Z2174,Z3594⟩,⟨Z515,Z1427,Z2499,Z3803⟩,⟨(R u82 Z903 82),Z1769,(R Z2802 u117 117),(R Z3926 u76 76)⟩,⟨(R u18 Z1087 18),Z1988,(R u63 Z3235 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4065,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1156,Z2030,Z3395⟩,⟨⟨(R u79 Z344 79),Z4149,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2233,Z3661⟩,⟨Z575,(R u29 Z1503 29),(R (R Z2619 u55 55) u59 59),Z3842⟩,⟨Z950,(R u98 Z1826 98),(R Z2911 u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1197,Z2076,Z3491⟩,⟨(R u1 Z417 1),Z1381,(R Z2297 u61 61),Z3724⟩,⟨Z671,(R u80 Z1644 80),Z2670,Z3883⟩,⟨(R u18 Z981 18),Z1882,(R Z3015 u121 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4114 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,(R u34 Z2132 34),Z3572⟩,⟨Z455,Z1406,(R u63 Z2390 63),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R u29 Z1038 29),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨Z304,(R Z4131 u109 109),Z304,Z304⟩,Z1251,(R Z2193 u59 59),Z3613⟩,⟨Z522,(R Z1441 u76 76),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3809⟩,⟨(R u82 Z910 82),Z1779,Z2872,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u82 Z1103 82),(R Z2006 u111 111),(R u63 Z3271 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4070 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2043,Z3422⟩,⟨⟨Z359,(R Z4155 u121 121),Z359,Z359⟩,(R u82 Z1329 82),Z2240,Z3683⟩,⟨(R Z588 u16 16),(R u126 Z1539 126),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z961,(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4097 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1202,Z2088,Z3498⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2329,Z3737⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),Z2679,(R Z3895 u76 76)⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z3087,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,Z1227,(R u98 Z2151 98),Z3578⟩,⟨(R Z483 u2 2),Z1412,Z2446,Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2756,(R Z3915 u121 121)⟩,⟨Z1052,Z1958,(R u126 (R u125 Z3208 125) 126),Z4014⟩⟩,⟨⟨⟨(R Z321 u15 15),(R (R Z4136 u112 112) u117 117),(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1283 u93 93) u121 121),Z2200,Z3618⟩,⟨(R Z534 u15 15),(R Z1446 u76 76),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z917,Z1791,(R Z2881 u55 55),(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z1114 82),Z2011,Z3317,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4042,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,Z2020,Z3328⟩,⟨⟨(R u79 Z334 79),Z4142,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨(R u79 Z556 79),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z935,Z1799,Z2898,Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R Z2059 u112 112),Z3439⟩,⟨⟨(R Z379 u16 16),(R Z4162 u121 121),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1343,Z2257,Z3703⟩,⟨(R u29 Z628 29),Z1606,Z2647,Z3864⟩,⟨Z966,Z1855,Z2968,Z3981⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3538⟩,⟨(R u65 Z441 65),Z1398,Z2344,Z3756⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1716 34),Z2691,Z3901⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R Z3094 u59 59),Z4003⟩⟩,⟨⟨⟨Z289,(R (R Z4124 u109 109) u112 112),Z289,Z289⟩,Z1235,Z2166,Z3589⟩,⟨(R (R Z509 u66 66) u76 76),Z1421,(R Z2459 u16 16),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R u126 Z2794 126),(R Z3922 u76 76)⟩,⟨(R u18 Z1077 18),(R Z1983 u55 55),(R u126 (R u125 Z3213 125) 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2027,Z3339⟩,⟨⟨(R u79 Z341 79),Z4146,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1303 18),Z2228,Z3642⟩,⟨Z568,Z1500,Z2610,Z3839⟩,⟨Z940,(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,Z2067,Z3458⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),Z2283,Z3719⟩,⟨(R u79 Z645 79),(R (R Z1629 u16 16) u31 31),Z2655,Z3880⟩,⟨(R u18 Z971 18),Z1868,(R u126 Z3003 126),Z3987⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4110,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1217,(R u34 Z2125 34),Z3543⟩,⟨(R u65 Z449 65),Z1402,(R (R Z2377 u109 109) u112 112),Z3763⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1736 98),Z2707,Z3907⟩,⟨Z1027,(R u98 Z1936 98),Z3113,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4128 u109 109) u117 117),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1245,Z2179,Z3595⟩,⟨Z516,Z1429,Z2511,Z3805⟩,⟨(R u82 Z906 82),Z1770,Z2859,(R Z3928 u76 76)⟩,⟨(R u18 Z1088 18),Z1991,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,Z4067,Z88,Z88⟩,Z1161,Z2031,Z3397⟩,⟨⟨Z345,Z4150,Z345,Z345⟩,(R u82 Z1323 82),Z2235,Z3670⟩,⟨Z581,(R u29 Z1506 29),(R (R Z2620 u55 55) u59 59),Z3845⟩,⟨Z951,(R u98 Z1827 98),Z2920,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,Z1199,Z2077,Z3493⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R Z2299 u61 61),Z3726⟩,⟨Z681,(R u80 Z1646 80),Z2671,Z3884⟩,⟨(R u18 Z983 18),(R (R Z1901 u97 97) u117 117),Z3071,Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4115 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,(R u34 Z2134 34),Z3574⟩,⟨Z459,Z1407,(R u63 Z2394 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨Z1039,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z306,(R Z4133 u112 112),Z306,Z306⟩,(R u29 Z1254 29),(R Z2195 u59 59),Z3614⟩,⟨Z528,(R Z1443 u76 76),Z2541,Z3810⟩,⟨(R u82 Z912 82),Z1780,Z2875,(R Z3932 u76 76)⟩,⟨(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3272 63),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3427⟩,⟨⟨Z363,Z4156,Z363,Z363⟩,(R u82 Z1332 82),Z2241,Z3684⟩,⟨(R Z590 u16 16),(R u126 Z1541 126),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z962,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1205,Z2094,Z3500⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2330,Z3738⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),Z2680,Z3896⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3089,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4119 u117 117),Z261,Z261⟩,Z1228,(R u98 Z2152 98),Z3579⟩,⟨Z492,Z1413,Z2449,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2757,Z3916⟩,⟨(R (R Z1071 u93 93) u117 117),Z1959,(R u126 (R u125 Z3209 125) 126),Z4017⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4137 u112 112),(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1286 u93 93) u121 121),Z2205,Z3619⟩,⟨(R u79 Z550 79),(R u29 Z1452 29),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z922,Z1792,(R Z2882 u55 55),(R Z3936 u76 76)⟩,⟨(R u82 Z1115 82),Z2013,Z3318,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
