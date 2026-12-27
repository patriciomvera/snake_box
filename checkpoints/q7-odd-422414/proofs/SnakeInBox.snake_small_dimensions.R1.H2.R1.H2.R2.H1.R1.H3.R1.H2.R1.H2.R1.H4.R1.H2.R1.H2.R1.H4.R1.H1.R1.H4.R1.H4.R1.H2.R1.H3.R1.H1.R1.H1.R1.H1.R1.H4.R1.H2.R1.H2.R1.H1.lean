import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s1959329 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023577) (lf 66527500640313) (lf 141838208024582)) (node (lf 3422773267) (lf 14564270279) (lf 3473729) (lf 3422773267)) (node (lf 121508719730843) (lf 1630359) (lf 102265050841116) (lf 121508719730843)) (node (lf 1360113478899384334) (lf 129758144512170) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 7305658333200028598407) (lf 102816351084699) (lf 139104597410012) (lf 7305658333200028598407)) (node (lf 1677910035) (lf 7315529805) (lf 3375457) (lf 1677910035)) (node (lf 106113677893777) (lf 190221686292506) (lf 131953610063926) (lf 106113677893777)) (node (lf 16174686383) (lf 62129722695729) (lf 16174686383) (lf 16174686383))) (node (node (lf 1207006482650996746) (lf 16980091067) (lf 3293453) (lf 1207006482650996746)) (node (lf 101715094462613) (lf 132505178579089) (lf 3482023) (lf 101715094462613)) (node (lf 126455515504774) (lf 6241853521) (lf 2031736) (lf 126455515504774)) (node (lf 133603213598867) (lf 134706483716275) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 95667176464522) (lf 106115490054304) (lf 3162411) (lf 95667176464522)) (node (lf 237595) (lf 5973385237) (lf 95667175669776) (lf 237595)) (node (lf 1450155) (lf 127558852821190) (lf 1450155) (lf 1450155)) (node (lf 101717107957911) (lf 136355885498580) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 9799024774) (lf 136902151184537) (lf 136905641107641) (lf 9799024774)) (node (lf 10403111059) (lf 15638077641) (lf 3178821) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 5973385241) (lf 131951865233436) (lf 8117288054694580748428)) (node (lf 96768768688270) (lf 68727060930667) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 109961364504713) (lf 102816283967642) (lf 3162371) (lf 109961364504713)) (node (lf 3691175943) (lf 15906480331) (lf 3490145) (lf 3691175943)) (node (lf 105563922071696) (lf 761941) (lf 126456320278586) (lf 105563922071696)) (node (lf 12953460881) (lf 1657386792259289136) (lf 12953460881) (lf 12953460881))) (node (node (lf 13758472331) (lf 139101174472861) (lf 3522845) (lf 13758472331)) (node (lf 119307817394325) (lf 131955422757008) (lf 3252619) (lf 119307817394325)) (node (lf 58827831894059) (lf 23623041104) (lf 136354877866086) (lf 58827831894059)) (node (lf 3825639475) (lf 134156727894194) (lf 3825639475) (lf 3825639475))) (node (node (lf 88520417992841) (lf 178126521466952) (lf 3506479) (lf 88520417992841)) (node (lf 483355) (lf 16443416787) (lf 1179664) (lf 483355)) (node (lf 1548465) (lf 1908841) (lf 1548465) (lf 1548465)) (node (lf 101167352135830) (lf 991335) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 10134560903) (lf 136352328261784) (lf 136905573990584) (lf 10134560903)) (node (lf 14161436819) (lf 8560262142083443769480) (lf 3162451) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 16711885013) (lf 105564793733166) (lf 8117414157133615890572)) (node (lf 35737416622121) (lf 16175177963) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10403029131) (lf 68723839311931) (lf 3293443) (lf 10403029131)) (node (lf 10268893319) (lf 15906611405) (lf 3359083) (lf 10268893319)) (node (lf 1368103) (lf 8389369885) (lf 1572928) (lf 1368103)) (node (lf 1080969475564880016) (lf 132506990739664) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 13758603405) (lf 1441187618913452080) (lf 3490079) (lf 13758603405)) (node (lf 119309428072601) (lf 1522279351851835410) (lf 3187075) (lf 119309428072601)) (node (lf 15772016811) (lf 15705358563) (lf 136355548954736) (lf 15772016811)) (node (lf 7852171285) (lf 68727597867093) (lf 7852171285) (lf 7852171285))) (node (node (lf 7674566190327676371080) (lf 14228750536) (lf 3506487) (lf 7674566190327676371080)) (node (lf 102265051635858) (lf 14832803989) (lf 105563317338136) (lf 102265051635858)) (node (lf 1941693) (lf 136905372803273) (lf 1941693) (lf 1941693)) (node (lf 35737953558581) (lf 843831) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 11208351879) (lf 1414163272302936090) (lf 1711436585662906428) (lf 11208351879)) (node (lf 117108525703317) (lf 129206375243915) (lf 3391835) (lf 117108525703317)) (node (lf 19193348110) (lf 16711884953) (lf 102266795671606) (lf 19193348110)) (node (lf 62126769446953) (lf 16980517101) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 13624270987) (lf 12953559227) (lf 3514795) (lf 13624270987)) (node (lf 819738705199775878) (lf 7583965261) (lf 3309933) (lf 819738705199775878)) (node (lf 127005338427527) (lf 138553297895628) (lf 1884262) (lf 127005338427527)) (node (lf 11289920813158069854226) (lf 1085497268139327664) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 3154239495) (lf 106115557171377) (lf 3309861) (lf 3154239495)) (node (lf 7969822190145161576584) (lf 1744981) (lf 3416479) (lf 7969822190145161576584)) (node (lf 102816082649227) (lf 128108608643271) (lf 102816082649227) (lf 102816082649227)) (node (lf 3825655831) (lf 136905641320661) (lf 3825655831) (lf 3825655831))) (node (node (lf 7674638256168252833928) (lf 126457260597382) (lf 3522875) (lf 7674638256168252833928)) (node (lf 10478164998020038606868) (lf 1777863) (lf 131951596797976) (lf 10478164998020038606868)) (node (lf 26941189349391) (lf 136355549880520) (lf 26941189349391) (lf 26941189349391)) (node (lf 66524279136281) (lf 8121131097) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 13872496542763149099064) (lf 1138823)) (node (lf 5570453523) (lf 15638012103) (lf 3506497) (lf 5570453523)) (node (lf 121508719763613) (lf 118761350283414) (lf 1277980) (lf 121508719763613)) (node (lf 1360112928808026126) (lf 129758144315562) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 84122371432583) (lf 103366643826858) (lf 139104597409980) (lf 84122371432583)) (node (lf 1677910023) (lf 5436448781) (lf 3408225) (lf 1677910023)) (node (lf 106113677861009) (lf 190221686226970) (lf 136351656640566) (lf 106113677861009)) (node (lf 106114751783057) (lf 1657386792527921232) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 86321394720907) (lf 139100906021021) (lf 3178773) (lf 86321394720907)) (node (lf 101715631349911) (lf 132505178546321) (lf 3506545) (lf 101715631349911)) (node (lf 126456052375686) (lf 193520221225040) (lf 2064508) (lf 126456052375686)) (node (lf 102266796662930) (lf 134706483585203) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 95667176464518) (lf 106115489988768) (lf 3359023) (lf 95667176464518)) (node (lf 3959660571) (lf 7852433429) (lf 100065222246416) (lf 3959660571)) (node (lf 1548459) (lf 127558852821158) (lf 1548459) (lf 1548459)) (node (lf 101717107859607) (lf 138554908754132) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 1543626759) (lf 105565532897432) (lf 136904835801273) (lf 1543626759)) (node (lf 12013723795) (lf 14027399305) (lf 3293509) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 8120901705) (lf 133051376877596) (lf 8117414157133615939732)) (node (lf 96768768655502) (lf 1639371844329750604) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1138699) (lf 1548349) (lf 3187075) (lf 1138699)) (node (lf 100615582834835) (lf 13758980237) (lf 3514795) (lf 100615582834835)) (node (lf 105563922038928) (lf 761933) (lf 131953878499386) (lf 105563922038928)) (node (lf 16174817457) (lf 132507057856721) (lf 16174817457) (lf 16174817457))) (node (node (lf 10537279629) (lf 16980091037) (lf 3359007) (lf 10537279629)) (node (lf 101715094446217) (lf 131955422724240) (lf 3309943) (lf 101715094446217)) (node (lf 1342104577880973322) (lf 1859683) (lf 138553901154406) (lf 1342104577880973322)) (node (lf 7852171315) (lf 134156727763122) (lf 7852171315) (lf 7852171315))) (node (node (lf 114909770817679) (lf 1679561) (lf 3522863) (lf 114909770817679)) (node (lf 102814874558611) (lf 14832836821) (lf 126453501706256) (lf 102814874558611)) (node (lf 1450125) (lf 136905372803303) (lf 1450125) (lf 1450125)) (node (lf 101167352037526) (lf 991287) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208302727) (lf 1531963) (lf 136904768684216) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 1663051) (lf 3277139) (lf 7748434236364146507923)) (node (lf 157231907782670) (lf 14564368537) (lf 1425454) (lf 157231907782670)) (node (lf 35737416622097) (lf 16980484331) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624254603) (lf 68723570860061) (lf 3326211) (lf 13624254603)) (node (lf 12282175639) (lf 14832738445) (lf 3391851) (lf 12282175639)) (node (lf 10847144912192706764806) (lf 8389369885) (lf 126456722931776) (lf 10847144912192706764806)) (node (lf 1466419) (lf 132506990739632) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 175926223011896) (lf 3522847) (lf 1171471)) (node (lf 7969714099905612644488) (lf 16309199059) (lf 3219847) (lf 7969714099905612644488)) (node (lf 12550758539) (lf 16242229475) (lf 138554572243056) (lf 12550758539)) (node (lf 1499191) (lf 68727597867061) (lf 1499191) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 15503794375) (lf 3359035) (lf 7674638247921714299016)) (node (lf 102265051635850) (lf 16443416725) (lf 1245208) (lf 102265051635850)) (node (lf 1941645) (lf 136355549880550) (lf 1941645) (lf 1941645)) (node (lf 35737953558569) (lf 1684412238985478198) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 13355835527) (lf 1414162721943142426) (lf 1711436585126035516) (lf 13355835527)) (node (lf 116558434312338) (lf 13691871370) (lf 3490139) (lf 116558434312338)) (node (lf 19193315342) (lf 136903762026649) (lf 105565330604086) (lf 19193315342)) (node (lf 62126769446929) (lf 16175177933) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11476885643) (lf 106115557187741) (lf 3547567) (lf 11476885643)) (node (lf 1253401) (lf 5436448785) (lf 3285391) (lf 1253401)) (node (lf 127005875298439) (lf 121510263619740) (lf 1917034) (lf 127005875298439)) (node (lf 102816619585683) (lf 1990771) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 106115557105825) (lf 3326245) (lf 96216999387275)) (node (lf 7969822190145161560200) (lf 5973385299) (lf 3506557) (lf 7969822190145161560200)) (node (lf 129205167055019) (lf 128108608643239) (lf 129205167055019) (lf 129205167055019)) (node (lf 3691405335) (lf 139104664576213) (lf 3691405335) (lf 3691405335))) (node (node (lf 1204243) (lf 5973352521) (lf 3350935) (lf 1204243)) (node (lf 10478164998020038606860) (lf 1777815) (lf 136349643374616) (lf 10478164998020038606860)) (node (lf 11142049619144025096206) (lf 1630362445917470794) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 35737953542169) (lf 8121131065) (lf 35737953542169) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 136902151184567) (lf 136905641238745) (lf 1204359)) (node (lf 10403094675) (lf 13490512009) (lf 3522881) (lf 10403094675)) (node (lf 121506572181645) (lf 1777753) (lf 126454307012636) (lf 121506572181645)) (node (lf 96218744414351) (lf 129207784521898) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 109960827576454) (lf 103366643826842) (lf 139104597278908) (lf 109960827576454)) (node (lf 3691192343) (lf 14027432139) (lf 3440993) (lf 3691192343)) (node (lf 88521156264080) (lf 190221015138330) (lf 138550679928886) (lf 88521156264080)) (node (lf 132504104607919) (lf 1657386792527921200) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 9731940491) (lf 12953559197) (lf 3391773) (lf 9731940491)) (node (lf 119307817394327) (lf 131955422757064) (lf 3539313) (lf 119307817394327)) (node (lf 3825606697) (lf 23623073880) (lf 131956831289446) (lf 3825606697)) (node (lf 133053122240658) (lf 133605898215603) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 95667109314694) (lf 106115221553312) (lf 3408175) (lf 95667109314694)) (node (lf 221203) (lf 14564368595) (lf 102264245534736) (lf 221203)) (node (lf 1400973) (lf 127558852591782) (lf 1400973) (lf 1400973)) (node (lf 100617327796375) (lf 138555110105300) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 136352328261814) (lf 136905574121688) (lf 2617368583)) (node (lf 12013756563) (lf 15638143177) (lf 3342661) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 5973286937) (lf 136349911810076) (lf 8117414157133615939724)) (node (lf 96218677297294) (lf 139104396091627) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1006739467) (lf 35738222026805) (lf 3227907) (lf 1006739467)) (node (lf 10268893331) (lf 14832771277) (lf 3539297) (lf 10268893331)) (node (lf 434217) (lf 1024093) (lf 136351925076026) (lf 434217)) (node (lf 16174686353) (lf 132507057856689) (lf 16174686353) (lf 16174686353))) (node (node (lf 112710479126669) (lf 1135012671898730652) (lf 3408159) (lf 112710479126669)) (node (lf 119309428007061) (lf 1728595) (lf 3424633) (lf 119309428007061)) (node (lf 12550791339) (lf 194621209362531) (lf 136355146301546) (lf 12550791339)) (node (lf 7852204085) (lf 133605831098546) (lf 7852204085) (lf 7852204085))) (node (node (lf 97317584773257) (lf 1745097) (lf 3162419) (lf 97317584773257)) (node (lf 102814874558603) (lf 16443449557) (lf 131951059927056) (lf 102814874558603)) (node (lf 1941681) (lf 132506789404873) (lf 1941681) (lf 1941681)) (node (lf 100617260679318) (lf 942183) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355786375) (lf 1414163272303001642) (lf 1711436585663037532) (lf 13355786375)) (node (lf 10182981059645284720658) (lf 7181262859) (lf 3342675) (lf 10182981059645284720658)) (node (lf 157231907782670) (lf 16711885001) (lf 131953073193006) (lf 157231907782670)) (node (lf 62126769446959) (lf 15906726093) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 10403045515) (lf 68723839311925) (lf 3350935) (lf 10403045515)) (node (lf 12282159251) (lf 8707854109071898132620) (lf 3506539) (lf 12282159251)) (node (lf 100617059360903) (lf 139103053717661) (lf 131954281152576) (lf 100617059360903)) (node (lf 63225878470707) (lf 132506990543024) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 3154255887) (lf 175926223011888) (lf 3178789) (lf 3154255887)) (node (lf 7969822190145161576596) (lf 16309182611) (lf 3375485) (lf 7969822190145161576596)) (node (lf 15772115115) (lf 16242262243) (lf 138555109113976) (lf 15772115115)) (node (lf 3825655859) (lf 13724918087124272185396) (lf 3825655859) (lf 3825655859))) (node (node (lf 7674638256168252850316) (lf 13490512007) (lf 3391803) (lf 7674638256168252850316)) (node (lf 102264984453258) (lf 9003002018649834406036) (lf 126454038577176) (lf 102264984453258)) (node (lf 1062952877965000844) (lf 131957033582792) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 35737953558553) (lf 2039929) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208417415) (lf 103916399648939) (lf 139104664527069) (lf 11208417415)) (node (lf 116558702747794) (lf 15705137290) (lf 3539291) (lf 116558702747794)) (node (lf 88521223381137) (lf 136903761928345) (lf 1490998) (lf 88521223381137)) (node (lf 12953460911) (lf 16980484301) (lf 12953460911) (lf 12953460911))) (node (node (lf 13624369291) (lf 139101174472891) (lf 3383707) (lf 13624369291)) (node (lf 48932092846103) (lf 7583965257) (lf 3375473) (lf 48932092846103)) (node (lf 100067236438150) (lf 138553297895580) (lf 1966192) (lf 100067236438150)) (node (lf 133603213631667) (lf 7718199347) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 106115288670369) (lf 3211559) (lf 96216999387271)) (node (lf 1269787) (lf 5704933397) (lf 3539325) (lf 1269787)) (node (lf 129204361715851) (lf 128108608413863) (lf 129204361715851) (lf 129204361715851)) (node (lf 11437233557518980268054) (lf 139104933028053) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 1543675923) (lf 7047159881) (lf 3375425) (lf 1543675923)) (node (lf 10478164998020038557708) (lf 1728711) (lf 138548666662936) (lf 10478164998020038557708)) (node (lf 1360113478899417126) (lf 1630362445917470762) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 35737953443865) (lf 8121032761) (lf 35737953443865) (lf 35737953443865))))) (node (node (node (node (lf 1204363) (lf 136901614297241) (lf 136905641238713) (lf 1204363)) (node (lf 12013707411) (lf 14564335817) (lf 3547567) (lf 12013707411)) (node (lf 6936696433977169445004) (lf 8120901717) (lf 128653330300956) (lf 6936696433977169445004)) (node (lf 96768768688294) (lf 1941613) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 109961364447366) (lf 103366643761306) (lf 139104060407996) (lf 109961364447366)) (node (lf 3691175955) (lf 14832738507) (lf 3473761) (lf 3691175955)) (node (lf 105563922071704) (lf 1810525) (lf 1523770) (lf 105563922071704)) (node (lf 132503030849681) (lf 1657386792527724592) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 10537246859) (lf 16980123837) (lf 3490077) (lf 10537246859)) (node (lf 101715631349909) (lf 114912656949392) (lf 3309941) (lf 101715631349909)) (node (lf 1400875) (lf 23623073872) (lf 133056342933606) (lf 1400875)) (node (lf 133053390676114) (lf 134156727894226) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 88520417992845) (lf 696397) (lf 3457327) (lf 88520417992845)) (node (lf 221195) (lf 14832804051) (lf 105562780467216) (lf 221195)) (node (lf 1941675) (lf 127008761233574) (lf 1941675) (lf 1941675)) (node (lf 101167352135846) (lf 991347) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 9597689991) (lf 136351858475160) (lf 136905574121656) (lf 9597689991)) (node (lf 14161240211) (lf 15638012041) (lf 3293515) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 8120901657) (lf 138548935098396) (lf 8117414155484147122316)) (node (lf 1450033) (lf 132507057873101) (lf 1450033) (lf 1450033))) (node (node (lf 1812062219) (lf 35738222026781) (lf 3260675) (lf 1812062219)) (node (lf 100615582834823) (lf 15906513101) (lf 3342691) (lf 100615582834823)) (node (lf 19596214312) (lf 761885) (lf 138550948364346) (lf 19596214312)) (node (lf 132504104607889) (lf 132507057660081) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13758505101) (lf 1581121) (lf 3473695) (lf 13758505101)) (node (lf 101715631349897) (lf 7718199315) (lf 3449251) (lf 101715631349897)) (node (lf 11745452171) (lf 133606435250403) (lf 138554169589866) (lf 11745452171)) (node (lf 7852236853) (lf 2007157) (lf 7852236853) (lf 7852236853))) (node (node (lf 6493974569610265067656) (lf 1745101) (lf 3309875) (lf 6493974569610265067656)) (node (lf 85772310036618) (lf 16443482325) (lf 100065759117336) (lf 85772310036618)) (node (lf 1548429) (lf 136904835915977) (lf 1548429) (lf 1548429)) (node (lf 1515577) (lf 942135) (lf 1515577) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 1414163272303001626) (lf 1711436585663037500) (lf 10134610055)) (node (lf 86321931657363) (lf 1486246156249423882) (lf 3359067) (lf 86321931657363)) (node (lf 19193348118) (lf 14564270233) (lf 136351119769646) (lf 19193348118)) (node (lf 62125695688721) (lf 139104396091597) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 11476787339) (lf 68723839311901) (lf 3482023) (lf 11476787339)) (node (lf 12282159239) (lf 1712209) (lf 3539307) (lf 12282159239)) (node (lf 127005875364007) (lf 139103053652125) (lf 136352327729216) (lf 127005875364007)) (node (lf 63225878437907) (lf 132506722107568) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 3154239499) (lf 175926222979120) (lf 3195173) (lf 3154239499)) (node (lf 7969822186296669536392) (lf 133055135768722) (lf 3391869) (lf 7969822186296669536392)) (node (lf 15771984011) (lf 1892455) (lf 15771984011) (lf 15771984011)) (node (lf 3825655847) (lf 139104933028083) (lf 3825655847) (lf 3825655847))) (node (node (lf 7674638256168252850312) (lf 15503777927) (lf 3506491) (lf 7674638256168252850312)) (node (lf 10478164980977407000588) (lf 1777875) (lf 128653061865496) (lf 10478164980977407000588)) (node (lf 1433647) (lf 136355080093896) (lf 1433647) (lf 1433647)) (node (lf 66524816023607) (lf 8121131113) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13356032135) (lf 103916399648923) (lf 139104664395965) (lf 13356032135)) (node (lf 1237015) (lf 5436448843) (lf 3318163) (lf 1237015)) (node (lf 106113677893785) (lf 1117012018828214424) (lf 126456051843126) (lf 106113677893785)) (node (lf 11879702673) (lf 1974385) (lf 11879702673) (lf 11879702673))) (node (node (lf 13624500363) (lf 12685107357) (lf 3244301) (lf 13624500363)) (node (lf 48932092846101) (lf 7583965201) (lf 3457393) (lf 48932092846101)) (node (lf 126456052433063) (lf 138553297830044) (lf 1982578) (lf 126456052433063)) (node (lf 133602945163411) (lf 134706483716307) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 79174434898054) (lf 106115490054320) (lf 3309863) (lf 79174434898054)) (node (lf 3959660571) (lf 7852466261) (lf 3383707) (lf 3959660571)) (node (lf 129205167022219) (lf 127008828350631) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107957927) (lf 138555110105330) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 3422740499) (lf 14027399367) (lf 3408193) (lf 3422740499)) (node (lf 121506840682651) (lf 1728663) (lf 100066027552796) (lf 121506840682651)) (node (lf 1360113478899417102) (lf 129758144512202) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 66524816023593) (lf 8120901689) (lf 66524816023593) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e0cb819b0a21 0x66c270819509cd 0x138614382708337 0x11f4273c4df0895) (w 0x11f22abc1170a23 0xc3c27c455989be 0x3a408b44f98aa2 0x121621d84848aa3)) (q (w 0x10e4241455b84ae 0x8922aec45104ae 0x133c266455f81ba 0xc5e18b8270899b) (w 0x1282267c4df08c5 0x137c239456189ce 0x151415f84ea8ac7 0x15662ac84628acb))) (q (q (w 0x7bc0f4456784ae 0x15ae15284e08ad3 0xf322b6c2b504e1 0x10ec229456f811a) (w 0x3740a3822688a7 0x112c231811902fe 0x65412b4571887a 0x15d619785088ae7)) (q (w 0x130623384c1089d 0x7a22b3c56702f9 0x3a408c4577813e 0xfa41f5851e8af3) (w 0x148c1f885488a3f 0x10041d4451f8a3e 0x128425e82570692 0x704004440188fa)))) (q (q (q (w 0x1154268846c8a93 0x9a236c12f0372 0x9cc0a0457b8026 0x9fc13c457d803e) (w 0x62401c83828aff 0x5440d083910b03 0x161626081188b07 0x94c08c822b0abd)) (q (w 0x10f421b847d089e 0x46a231c46308ce 0x59c211455f814a 0x158c23e458782c6) (w 0x162e1c683b08b13 0xdac2c6c13706c5 0x164618c84128b1f 0x46a2c9c3d70795))) (q (q (w 0x128a2cac2550a22 0x13522cbc4d709b2 0x12ac254443d887a 0xd1c2cdc4830b33) (w 0x10f621e844a8b3b 0x454225c561068d 0x135c26c847e822b 0x125e26f84968b3f)) (q (w 0x136423a45a18942 0x13522d2c44d0b47 0x5a413245a7892e 0x5b413145a984c2) (w 0xc5a2d5c247084e 0x4dc0c343178626 0x16be2cd82548b5b 0x3c2233c43708cd))))) (q (q (q (q (w 0x85a078c0f3000e 0xfac28e40f38366 0x11aa2d9c5410b63 0x53c0c4446b8876) (w 0x16de0ce82628b6b 0x4dc0f645b9848e 0x135e26c84d68b77 0x1042228c43908a1)) (q (w 0x8241eb85bd8632 0x10e425483468b7f 0x170624482688873 0x10d6097843508b5) (w 0x104222dc0350319 0x58411145c387ae 0x88a2e2c23904be 0x12822e3c2250076))) (q (q (w 0x56c1c145c9899e 0x146c1f585368b97 0x173e1eb83c88b9b 0x12622e8c34f0701) (w 0xe5c1da45d389b2 0x175e0d582628bab 0x6322ecc13706c9 0x8bc28745db826e)) (q (w 0x157408d45dd8462 0x56422d82268abb 0x604260811a88b7 0xcdc125810e8bbf) (w 0xecc14483768bc3 0x6ec0f445e3876a 0xa341db40ab8156 0x10dc25f45e5850e)))) (q (q (q (w 0xf41c183548bcf 0x58c0b883828bd3 0x12c626f84b08bd7 0x17b611981490431) (w 0x94a2f7c19304ad 0x85a2f8c4190b3e 0x17d612985f38b12 0x11542fbc4d10851)) (q (w 0x22fcc12f0002 0x1192214c42b0852 0x13ea215c47509b2 0x145a23ac1f503ee) (w 0x11e227dc52d0292 0x8cc20c443b8876 0x145e2b184d488f3 0xe122fdc3330829))) (q (q (w 0xe122fec03b007a 0x95a2ffc0370072 0xe341c0460183ee 0x10de21b84808c07) (w 0x12fa302c2ef0675 0x5a40c44437886e 0x136425944bf82c6 0x181e1c384268967)) (q (w 0xec2304c43b0429 0xbbc213460b86da 0x122426884908c1b 0x14540c984ec8923) (w 0x14560bb819509db 0x106a276c19b09d9 0x7e429b460f8712 0x18461c483a683f3)))))) (q (q (q (q (q (w 0xec2309c2eb04e1 0x6cc0f6437786ee 0x185e17382708c2b 0x18661b483cf0819) (w 0x103230dc3690825 0x17dc244461d86ea 0xf92244c2690002 0x83c130441f883e)) (q (w 0x187e0de81ec8bef 0x89a310c1bd0451 0xbb421046238472 0x16be2d783448c4b) (w 0xcf619e826f067d 0x130a19fc2bf0691 0xbbc1e346278956 0x17ce2f982548c53))) (q (q (w 0x18ae15682b300e5 0x18b605a80b70011 0x158608b85610689 0x1132317c1bd0799) (w 0x5c4210463189b2 0x18d611b82528c67 0x9a1bdc38906f5 0xeda00ac015050a)) (q (w 0x47c130428586d6 0x126631884988c6f 0x18c607483230aa2 0xedc31cc16d0761) (w 0x18f60a780088c77 0x17941d9839b04e1 0x190606f81168c7f 0x1e403a800f004d)))) (q (q (q (w 0x16862d083448c87 0x189c25446458642 0x189e0de83c88953 0xe12323c4a30689) (w 0x8ec31b464982ce 0x123624682688c97 0x94c326c59f0835 0x57c2a4464f8462)) (q (w 0x194e25483428ca3 0x740a046558746 0x109232bc1e703d2 0xde41b046338c66) (w 0x196e1b5840c8cb3 0xd1a32ec3d70841 0x3a410d465f8942 0x11cc26f865e8cc3))) (q (q (w 0x137e011807088e7 0x9a232fc0e90645 0xf941e3448b8916 0x19960b083b48cc7) (w 0x126a134c49104d1 0x26417a44918956 0xdfc01f829a8937 0xdac1d8403f8702)) (q (w 0x19a60fa82568ccf 0x19ae0f4801d03cd 0x272336c2050821 0x93c276466f810e) (w 0x107e177841e89db 0x22f0c0510bc1 0x10cc00044318862 0x10b621680008867))))) (q (q (q (q (w 0x4ba000c42f0001 0x115c097442f88aa 0x4be22c812e88ab 0x11121f9c4cb07e5) (w 0x12ac223444589b2 0x11262438448888f 0x115222bc4d108c1 0x1324216445589a6)) (q (w 0x625d8000885b 0x123a220c49f0881 0x127c2184459893e 0x118624f848a8863) (w 0x17a2219c47b0865 0x7840e1447b8076 0x122e15883b4890f 0x123e112803b01dd))) (q (q (w 0x127e11481630449 0x126408c408f811e 0x12ae1cb83768933 0xf3225dc2e70c51) (w 0x196a264c3c905d2 0x91413144cb87b2 0x134e326825489a3 0x6cc26cc2cd0795)) (q (w 0x18a610881e88bd3 0x15a2326c36b0c75 0x63c26945698366 0xdac1d883b7070e) (w 0x10f621e84148763 0x22269c3910769 0x6cc2bb46718032 0xe2c23084b88ce7)))) (q (q (q (w 0x12e611c82628717 0x37408b46758356 0x38419883208cef 0x19e612584268663) (w 0xb4233dc1690769 0xcdc138426984d2 0x19fe213867d866a 0x126a340c169084d)) (q (w 0x189224dc3db05a6 0xdb41b0462585d6 0x9cc1b0468384e6 0x130e21c84c28d0b) (w 0x1a1e1da82890765 0xed2344c36d0c75 0xd3c1bf468b835a 0x1a3e16983c68d1b))) (q (q (w 0xf6c347469185da 0x1a4e0d782648d1f 0x165e20c85970689 0x94c34ac59b0689) (w 0xfde1fb84148d2f 0x1a3234cc66f01ad 0xd8a34dc34f0c92 0x187a34ec3670506)) (q (w 0x8f4113469f8276 0x1a34153803e8d43 0x112c08b468d869e 0xa1c146858a8d47) (w 0x162e0768226850f 0x24404746a582be 0x8e40aa8226811f 0x11342e983308d4f))))))) (q (q (q (q (q (q (w 0x1aae0de81e68d53 0x103a324c64906fd 0x94c20c81ef079e 0x12b4251848509ae) (w 0xdac1d882b7068e 0x1ab6102825e8763 0xd8c1b0801f0279 0x1ac60e381ec8d5f)) (q (w 0x9c2359c3050821 0xc4413846b586e2 0xdbc34246b7862a 0xc7418d82708d0b) (w 0x1aee10482648d73 0x138617582ad09c1 0x109a35ec1690765 0x104a35fc3930bd6))) (q (q (w 0x8c412946c18412 0x1b1611882548d87 0x1b1e1c98241084d 0x716113808d0389) (w 0x115c0a546c98446 0x6ec0f6414b885e 0xc0a22bc0b5085f 0x10440f582e906ba)) (q (w 0x1b2e10380b30826 0x179c20a86190745 0x186625184d7094e 0x109a366c3930cf1) (w 0x8c42d746cf873a 0x6f40aa82228da3 0x1b5617b83c68da7 0x45a36bc1ad0771)))) (q (q (q (w 0x6f411246d9814a 0x108c121833a8db7 0x108a36ec3d70cba 0x8e412f46df8732) (w 0x1b8e0de86568dc3 0x108a372c36b0281 0xe4434546e78726 0x12a625483a68dd3)) (q (w 0x462375c26d0675 0x131c1ea46ed81ba 0xa9c30943d588c2 0x73c16f83d488c3) (w 0x106c20a82b9039f 0xb4c1ec83c6898f 0x106c0e784148c27 0x1bbe0a0861e839f))) (q (q (w 0xe34143862504e1 0x156e2ad84ac850f 0xf2230bc2a70c2d 0xa3432c46258366) (w 0x152411246f186c2 0x1bd600e80b88de7 0xf8a37bc16d0845 0x12a419f46f985da)) (q (w 0xa341bc433f857e 0x186e30d83a88953 0x1b4237dc0e30641 0x80429146d1865a) (w 0xcb42ce86c48a47 0x1bfe1a783848dfb 0x25621484430129 0x110e18782010d2d))))) (q (q (q (q (w 0x8d412981cd0831 0x3940738430839b 0x8b40fd825281cb 0x175616085d48e03) (w 0x62a381c191025d 0x6840c4470580ba 0x62c0b0818c8e0f 0x1c2e19383448e13)) (q (w 0xe141c082a90535 0x1c3e0d484d08e1b 0x442388c1c10449 0x190a042c10d010a) (w 0x88a389c079051e 0xdda38ac227011a 0x5bc08543778562 0x38c2f647178212))) (q (q (w 0x1c6e07081188e33 0x8cc2f685170c1d 0xebc0b381888a2f 0x17b615282c6875f) (w 0xf3238ec08b0011 0xb542b7471f8386 0x1c8609b81ea8adf 0xd9a391c1670765)) (q (w 0x10ac10c4725827a 0x10ae21582148e4f 0xcea329c6530c21 0x109421187298562) (w 0x145e19985168e57 0x19a2396c19709c9 0x15640be4669832a 0x10ae21581828ab3)))) (q (q (q (w 0x1cbe00c801b06cd 0x1852398c36b06c5 0xd740a046158262 0x1cd61eb86268e67) (w 0xaa61c082a90709 0x146a39bc05509d1 0x14e239cc53307e2 0x151239dc51d07e2)) (q (w 0x140a290c52107e2 0x1cf6293854581be 0x5c4113803d0535 0x55415483850702) (w 0x152c1f885248e7f 0xe940ca85308e83 0xe040b882268e87 0x1d1e0b181868e8b))) (q (q (w 0x6240c380350ce1 0x1d2611387150ce3 0xbbc1f0474b829a 0x684338474d8846) (w 0xf2426483e48e9f 0x1d4e0ef820c8ea3 0x9041c9874d0d8d 0xf7c30683e08d8f)) (q (w 0xf8615f853c87bf 0x143e196832f0a1d 0x7b2306c2cb0ad9 0xf5c211474d826a) (w 0x13661e784d88eab 0xabc14483ab0589 0x5c00e818a8757 0xab419d47578e3a)))))) (q (q (q (q (q (w 0xdd23acc2ef0cfa 0x1d6e2078411051a 0xb26164826b0595 0x61a165c26f058d) (w 0xd4a3aec16702da 0x8f412f475f8782 0x108c3ac84268ec3 0x1d8e1b583b28eb3)) (q (w 0x9c233dc3990cf5 0x102c25447658586 0x4cc09681b88817 0x204218845f08de) (w 0x5fc10a8219001a 0x11f4267856302fa 0x862040c14904a2 0x133c2b1817f005e))) (q (q (w 0x524128808108fa 0x2060a4837c805f 0x3d2096c2d50799 0x81437041b9807a) (w 0xf0c04881c688bf 0x97a254c1e908df 0x1da60ce8767848e 0x71a01bc037030d)) (q (w 0x1dae0f581e70116 0x62a0aec15d0b01 0x56438e4037806e 0xe9a2c0c225044e) (w 0x1db619386078c0e 0x126a3a6c0b70e99 0xc4436543138626 0x18400180628937)))) (q (q (q (w 0x18e19a831280c3 0xd12189c2370be1 0x59c0c346cb8b32 0x1dc6152829a8edf) (w 0x71e0e380050281 0xdf23b9c1370eb5 0x1dcc0f547758712 0x1de601d86708eef)) (q (w 0x1dee1b1869d06f1 0x103a3bec1610ba1 0x224077477f86d6 0x1e0e14780268f03) (w 0x89222fc1ab08bd 0x2cc0f447858112 0x23c0a980ee8f0f 0x6f41e582250446))) (q (q (w 0x1e2e1cc84268f13 0x1b823c6c1670445 0xba41f1478f833a 0x89c01e80ee8f23) (w 0x28c21947938e2a 0x1e5e11f82268f2b 0x7a23ccc1bd0445 0x740f4479b816a)) (q (w 0x108a355c1bd0d56 0x1e64363479d87be 0x88a363c23902aa 0x6f41f1479f8456) (w 0x8a401a84be87c7 0x5a401b47a18446 0x1e960dd879a8f47 0x226114808903d1))))) (q (q (q (q (w 0x18423d3c16d0701 0x136420c47a9897a 0x1be420944d98642 0x1ac02f47ab881e) (w 0xecc0b883af04c6 0x2e40d583b7000e 0x78c00e820b027a 0xbec180841306ca)) (q (w 0x1c9c0bf43af86d6 0x1eb610584108e4f 0x97a047c08f0795 0x141a3d7c2470356) (w 0x85410b814901be 0x141e2bc844d0b46 0x88a3d8c3d7081d 0x8f421147b3847a))) (q (q (w 0x101c0d583b28f6b 0xe6412387af0846 0x14741f7853e8f6f 0x1eee07085008f73) (w 0x13060bf84c10af1 0x13022e4c5c902fd 0xf9c28547bd80aa 0x1ef60a487bc8a17)) (q (w 0x61a128c55904a1 0x65412a455982d2 0x1f060fa82528f7f 0x15760c980550ab9) (w 0x10641a283cf0d65 0x14540cd85348f87 0x68e0d182628337 0x145611181df030d)))) (q (q (q (w 0x98a3e2c1bd0795 0x4dc3ae47c78352 0x5cc0b680748f93 0x3a402a81188f97) (w 0x18961e786248f9b 0x2be09d80af03d5 0x4ca3e7c3bb0ed5 0x360be817f001a)) (q (w 0xaf41d1827d0691 0x9f60ac87a08267 0x11fc26b832d0c1d 0xa4c32f43a384aa) (w 0xe861d0837c8f43 0x1b2a3e8c32d068d 0x10642f884db07fe 0xfec1fc86968d97))) (q (q (w 0x9ec13443fb8d96 0x135c2e984d88d2f 0x1b2e029818a89b3 0xa8413d82e307a9) (w 0x106c1a380f90832 0x1f423e9c333068a 0x132c13847d1857e 0xa1416082c30d72)) (q (w 0x1f5613d84888d73 0xb4171807d0016 0xd141a384190546 0x3ec07c8119022e) (w 0x111c228859909aa 0xccc10b84770ac6 0x1a8a171c23301be 0x95a3ebc0e9065a)))))))) (q (q (q (q (q (q (q (w 0x1a1c33e459d8b3a 0x50a3ecc399084e 0x76c10b47db8032 0xcbc37d41db8ac6) (w 0x1f7e1eb84248fbb 0x75612981d5042d 0x199e1c382b70ccd 0xed42f282b104e1)) (q (w 0x1df41d686ae8bcb 0xcb420c43ad869e 0x1f861cb82708efb 0x1f8e02c80570861) (w 0x1792048c0910385 0x3a426c45e585d6 0x1f9607480f3065a 0x1f9e0b0816d0705))) (q (q (w 0xe8e11881950745 0xed41db839b0d69 0x1d9616087648d6b 0x52410a46b58d6a) (w 0xb7c1ea81cb0716 0x135c20d84190542 0x11f423f827b0ac6 0x8c412a86fd0da2)) (q (w 0x27c2a841cb865a 0xb7e02580748543 0x1c840f380370ead 0x19cc10b438b826e) (w 0x11f427385630aa2 0x182a1eac0e904aa 0xb0c1db460b8586 0x1c2c21343b786da)))) (q (q (q (w 0x20412b838707fe 0x133c259859908fa 0xd34006846508d2 0x10d422a84af08ba) (w 0x19fa006c3bb0292 0x27c0f5434d8c16 0x1c9a22ac11b0262 0x4c06b445d8292)) (q (w 0x12be0c9860088cb 0x7ac0a3813102f5 0x8ac06e809f044e 0x114c12a81190236) (w 0x162a08dc48508d6 0x3b43cb417b82b2 0x18060b382268b17 0x1364226460b82e2))) (q (q (w 0x19fe28881188ce7 0xf4c1e8802d0129 0x8dc2f880fb01f2 0xb631a847f088a) (w 0x128422684d70f85 0x1542ca409589ce 0xf4e1a782a887a3 0x1c0a1cac3950705)) (q (w 0x8dc28141f183e2 0x14f41b585388da3 0x5c40b487628dfb 0x1ad60d686b48e17) (w 0xf42393c1550729 0xf8427443d18326 0x1b840b086228eaf 0x158607085608c47))))) (q (q (q (q (w 0x89215dc2bb0911 0xd12244c10301fe 0x67c0c447c3865a 0x16c0c447e9829a) (w 0x11d429184ee8fd7 0x11d40fc84f089df 0x1f7c394875483f3 0x13c612085c688eb)) (q (w 0x19f41388397084d 0x104420983dd06e2 0x1ca60eb81808a47 0x121423587ed8bde) (w 0x64c3e884ad0fdf 0x7bc2f747f180aa 0x46e0c984850236 0x15823c6c2410f19))) (q (q (w 0xc2c15d4561865e 0xd141a380e7060e 0x29c27385990232 0x157423e84830152) (w 0x712054c055095e 0x90430040e782ce 0xaee2e48346838b 0x1e72183c2410f15)) (q (w 0x71611281bd038a 0x17c404a81d9022d 0x14742988503046e 0xfc437e430b8a86) (w 0x147429884e90fe2 0x1644289855d8a86 0x140c070830a8b93 0x1806179866e8617)))) (q (q (q (w 0xc6420883cf0615 0x172408e850f023a 0x105433383468617 0x196c26b8599079e) (w 0x14f423f84830a72 0xcb43f885ef07e2 0x150c28e853109d2 0x199e22981188b93)) (q (w 0xaea37ec347095a 0xaee28987570336 0x3440f785c90a25 0x7443e9478b8616) (w 0x135c2cc83bb01f2 0x11fc24187b9088a 0x38411b86350be2 0xfd42a185310a06))) (q (q (w 0x142411b855283a3 0x1f4e01a80ee8f3b 0x7422cdc59b0ae5 0x7bc3c5811d0a1e) (w 0xfc427541d18616 0x66c2ce430b89c6 0x1fba271c5130eae 0x9e418144eb8326)) (q (w 0xcb40fb80a88b3b 0x1474298854109d2 0x114c37640a98a86 0xd1c0a384ad044e) (w 0x149215dc7570576 0xcb43c5c55507d6 0x164053802c8fdf 0x11f42738119022e)))))) (q (q (q (q (q (w 0x140c0fb80e10c6a 0x150c28e85310a82 0x7de11b83fa805b 0x2a408e850f0059) (w 0xb628980bb03a2 0x14e429f83d70cb5 0xaea054c3f107de 0x2a43ab853d0eda)) (q (w 0x13a40c984eb098a 0x144c39b851d0a62 0xb418c81290486 0x15c423e40a98b66) (w 0xf5c073878c8177 0xe1c1d28369081a 0x1b7c1ac861c81cf 0x9b425d82d30606))) (q (q (w 0xf5c20684750fbe 0x1ee42e180c30482 0xcea0e8c319023a 0x15ca15dc3b50582) (w 0x95a160c1950e52 0x139c20040bb8176 0xc1c17782ba8803 0x143215dc6df0732)) (q (w 0x6b415d430787d6 0x2a40e885b28577 0x11940a0402d805a 0x7ac18c849b0132) (w 0xd1a054c2070166 0x2a41f141d1864e 0x1e1c18c81290822 0xdd2232c02d040e)))) (q (q (q (w 0xc0c2be835d0a46 0x7ac054824305ae 0x2cc2c88129037a 0x2ac23287870632) (w 0xc0a054c02d040e 0x50424d835d05ae 0x7ac30080d70046 0x2cc2c881bd0822)) (q (w 0x2a408e87870632 0x2a601682070156 0xfec11583ff0175 0xcb408d84ad0f86) (w 0x150427485430326 0x4c40c1411b8e6e 0x1e6430f8463028e 0x46c2894183837a))) (q (q (w 0xb5e07580088237 0x6f43c343ff81da 0x2ec1f381ef0a7e 0x1cdc2a084e90326) (w 0x7bc3c344638a26 0x60e05981bd0306 0xb408d824308c5 0x46e29881290152)) (q (w 0x7de28181f70a85 0x1812231c50f0a82 0x108c02981610c56 0x9040c18799084e) (w 0x6f43c3878d019e 0x144c2a083e70a7e 0xb40548463023a 0xb6298811b023a))))) (q (q (q (q (w 0x2540d985770c81 0x14e435c853e8153 0x3143728412819f 0x81c0f481e70cd6) (w 0x119c23e87ec818b 0x15e40c9844f09ce 0x46e39b851d09d2 0x11bc181801f0e65)) (q (w 0x1e1c2c8841103d6 0xc6408d80b3040e 0x14442bc41838a26 0x150427484af08cb) (w 0x7aa23ac7370a3a 0x6042f7813103de 0x113c273846708fa 0x1cdc27485790326))) (q (q (w 0x168c11887e48937 0x11d4059849a895f 0xb428985270306 0x11d61f885288307) (w 0x11dc12a81790431 0xa8c3ea41798906 0xd1c1a282e100fa 0x166407c80fb0aa2)) (q (w 0xcbc0bc844708a2 0x15c2a28503045e 0xef434b407d80b2 0xd1416d80830546) (w 0x1f7407d8217068e 0x1514281822f065e 0x11342e985a3088a 0x1f42bc84e70942)))) (q (q (q (w 0x3e618384fe80fb 0xb4289807d0a4d 0xb62988183023a 0x186a07dc36b0825) (w 0x60e26283050682 0x1ba16dc1ad05bd 0x54c0b080090046 0x8fc02582270e22)) (q (w 0x113c23382c08047 0x89a160c4e708fa 0x1407742df82a6 0x15cc3ce42e18006) (w 0x54c3cb430784a6 0x89c0b281068683 0x17b41da4445847e 0x1407a44478d0e))) (q (q (w 0x2140dc44eb8006 0xcdc36744ff856a 0x13ec2a645118496 0xadc26f800889f7) (w 0x13401186a301da 0x1f8c13880e500f6 0xdbc1ec805300b2 0x104409785df0aba)) (q (w 0x7cc0eb81d90b22 0x14fc2a1832d03de 0x14741f8853907de 0x5542e840238632) (w 0x73c1c383890a76 0x1ee13d853f0572 0xadc03d82db0a79 0x135c2cc8345068e))))))) (q (q (q (q (q (q (w 0x2ec23f848300a6 0x14e401182570b92 0x8d428183f107de 0x144c2a1832d046e) (w 0x8e115851d0632 0x138c03a80530175 0x5cc1d5816d03de 0x170c32d840d064e)) (q (w 0x14fc1eb87df0eaa 0x8c1f883ef0a72 0xc64289802d0456 0x1ec29e40238a3a) (w 0xcb41d885af068e 0x120c2cc847f09ae 0x39c3aa407b84aa 0xf5c32d82410a7a))) (q (q (w 0x14fc2f3807b0a86 0xfc41f784810a72 0x147418c802304aa 0xfc41f780ce8047) (w 0x6540c9853d09d2 0x144c28e8023031e 0x1ee07683408047 0x4c30080bb8012)) (q (w 0x36406a80ab0822 0x2cc10381eb03d2 0x8e18c802d0046 0xa6c181800304f1) (w 0x33e1eb86de8157 0x1502072c06304e1 0x7bc2b340238046 0x187c3c381470262)))) (q (q (q (w 0xf9c29f81bd0f32 0x118a073c0b30456 0x1e640ebc241047e 0x4c40f78251028e) (w 0x14fc0de861f0f0e 0x7ce05983f507ce 0x7ca11ac3e70a7d 0x90436940e781ce)) (q (w 0x9463ec82ba83e7 0x94400480eb08c5 0x4ec0eb82250b8e 0x14e429f81bd0c3e) (w 0x2cc1fa83e907ce 0x6540c9853d09d2 0xfac28e80e7031e 0xedc3f0834c81cf))) (q (q (w 0x94619683fa83af 0x8e01180e70a25 0x11bc00987330605 0x1e1c20881eb01b2) (w 0x1f2a06cc2070b22 0xf5c3aa840d0756 0x39e02983ef0a7e 0xb0429f80cf0a79)) (q (w 0x150c073857907de 0x1474289822b0462 0x9540f88252819f 0x76c053847d0fc6) (w 0x3a40bc84510aa2 0x168c23e81d4814f 0x29c2bc844d09ce 0x14740748319019e))))) (q (q (q (q (w 0x144c29385410236 0x33e1cc8762814f 0x29e0168023014d 0x39e1c9824b0ea9) (w 0x1504059831901b1 0xb6011802d014e 0x1a32031c06303ad 0x29e29d86cd0726)) (q (w 0x14e40e981ff001a 0x361f3853f07d2 0x3660be86150435 0x52429d83930ba1) (w 0x133c2b180d9028e 0x14fc006825708fa 0x8ac1f483e70a72 0x150c074807d045a))) (q (q (w 0x14fa006c0b30462 0xfa41f3853900c6 0x340c781950a7a 0x2cc03e85430936) (w 0x149c11885130456 0x36011802d0b62 0xbc29c80a70a7d 0xf540f783e907ce)) (q (w 0xedc072402f83a6 0x14f42ea85390a7e 0x126c017818f032a 0x944059807d0a86) (w 0x3429383e707d2 0x8c01685b10a26 0x5541c88174801b 0xf8c20840238096)))) (q (q (q (w 0xbe2888270805b 0xe0a031c0130dc9 0x55403ec3930536 0xe2429e40a78a22) (w 0x1d7c3ad40d98a76 0x46e196854e81cb 0x2461e380910791 0x1a1c177867d0675)) (q (w 0xaa20e9c423084e 0xfa429941d58ca2 0x52433041d78a6e 0x7c60df800883b7) (w 0x1472006c00d0a61 0xc741ba41ff87de 0x8243db85c30f62 0xb063e684e884a3))) (q (q (w 0x343dc82510a3d 0xb6e123826084a3 0x74a18ec2470019 0xe6421383b5055a) (w 0x74e006831d0356 0x1d5c0c0843908d1 0x16ac0d483270e6e 0x8240c7877b0262)) (q (w 0x3418e826104c6 0xd060e982510a26 0xd36197844b0e35 0xede39b838981f2) (w 0x47c09187570b7e 0x10e610482da87ab 0x30408380dd0229 0xc5c1398303013e)))))) (q (q (q (q (q (w 0xedc19385110cfa 0x1cdc3ab8423077e 0x16ac0d4816b02da 0x10e4123826104c6) (w 0x340e983d50682 0x45612887b90a26 0x14320e9c1ab0d75 0x14b42a685550e32)) (q (w 0xbfc17b80d484a3 0xede2d4800c8683 0x12b421d85b104a1 0xadc287834707ab) (w 0x98c1228171076a 0x144c00681d30356 0x1c2c39d41d3822a 0x3410481ab04be))) (q (q (w 0xfe423c85188873 0x1284128834507d6 0x113427385a309ae 0x150c28183330e36) (w 0x47c09187370872 0x454289800d03a6 0x9840b486ba83a7 0x98221cc00d0412)) (q (w 0xea429e4463848a 0x43406e8667098a 0xde4135826d0672 0xf2a23cc75706d2) (w 0x25c17e83e50386 0x4c408383650132 0x11ac333818101ba 0x25c0e141078a3e)))) (q (q (q (w 0x9dc01280d30796 0x9cc18082fd05f2 0x13fc1f282710522 0x44408680cb0132) (w 0xd241a38305064e 0x147c23c8107095a 0x5b43ab82c90e6e 0x118c12c81a902d6)) (q (w 0x149204bc4d1031e 0x9441f583f90832 0x1c6c22685a309ae 0x8ac0b7807500a6) (w 0xd1c15b834504c6 0x1d5c0d480f907aa 0x25c28783d5068e 0x1ee4289800d0872))) (q (q (w 0x14ba04bc11503a6 0x15e428040998af2 0x12b4229834d020f 0x1cdc3ab850f068e) (w 0x25c08f812304a3 0x454289800d03a6 0x74e33a800c812f 0x9c212cc2090dc1)) (q (w 0xb341e782f50d12 0xe1c1cd83310bf6 0x11341da85d309ae 0x1e2c1a6871b056e) (w 0x31c19e851f01f2 0x47c12c86e101a2 0x74c09187370356 0x25c08a8513001a))))) (q (q (q (q (w 0x96611c826083a7 0xc1418142f58412 0xd842568343078a 0x9dc3338479065a) (w 0x1524058851f0f16 0x37439b875701da 0x1cdc11382230712 0x6a40b0816b0eae)) (q (w 0x12e40c782f50472 0x25c3dc8513001a 0x1bf2058c11503a6 0x82431180dd0a1e) (w 0x48c3ab87370712 0x25c0e980b1023e 0x25e289800d022a 0x1e1a058c20305b5))) (q (q (w 0x1d9a08ac0b30d32 0x6ac04b800d0406 0x52430441d3801a 0xb6e1a48527095a) (w 0x16640e8c1d1084d 0x4c40c0846902da 0x1d5c39b80b303d6 0x144c058812303a6)) (q (w 0x80c18e825f031e 0x1a4a058c00d012e 0x18c06b41d38246 0x19bc059831903d6) (w 0xecc34382c704de 0x97c0628171076a 0x80c0e98265023e 0x452031c00d012e)))) (q (q (q (w 0x9416d826f060a 0x1a1c05782b7058e 0x6cc0b885e3076a 0x47c29d80630f0e) (w 0x74c132825f0456 0x144c00680970406 0x16a2031c00d0356 0x3404b82030246)) (q (w 0x80c08f85a8815f 0x74e0a4842a818b 0x4c40e9872d0a55 0x2cc0f481eb0366) (w 0x1ea429542c78e6e 0x6040e984cf0a5e 0x7a40f581b30262 0x1cdc3ab82c70166))) (q (q (w 0xb1e059809683a7 0x114416dc73d0231 0x7ac098818108d2 0x8ac12f818f058e) (w 0x31439b853b03a6 0x144c0588063015e 0x18e00680970406 0x962057c2030dc1)) (q (w 0x13a2058c2030246 0xd1a062c53d032e 0x114437641978a1e 0x4c40c084690c46) (w 0x2bc0c780b303d6 0x144c03180b10e6e 0x18e00680970406 0xfc429f83ad0a71))))))))) (q (q (q (q (q (q (q (q (w 0x150c28182e3036a 0x17aa04bc5270a3a 0x48c12d8391088e 0x2bc04b825e815f) (w 0x18c1db811f0f5e 0xc7412f4097801a 0x181c2ba40af801a 0x179c2508347064e)) (q (w 0x47c16d844f09ce 0x48c3ab85130e6e 0x2bc006825b031e 0x25c12883b7012e) (w 0x144c1db8123023e 0x112c2bc4097801a 0x14641f5852c815f 0x25c10485b28163))) (q (q (w 0x3a424c4097801a 0x47c13141b58cbe 0x1e4c3f341d38476 0x192c11c825f02aa) (w 0x25c006806304a3 0x1b242e8851e84b3 0x8e40e9815502da 0x18c04b82590412)) (q (w 0x1bfc28f41d3801a 0x55436482090f26 0x18c12c823903a6 0x149a04bc097001a) (w 0x46422685a3042e 0x48c08f873d0e6e 0x5a413287870366 0x25c28982030456)))) (q (q (q (w 0x1c6c28141d3801a 0x1cdc234845104b3 0x7ac09887370302 0x48c31b85130166) (w 0x74c12f818f04c2 0x94400680970406 0x3404b820300c6 0x18e11c87c6801b)) (q (w 0x14ac17182330151 0x3da04bc5530a12 0xb4413382dd0082 0x10b4000843f0926) (w 0x6a4092400180ae 0x97c07bc2610153 0x100c1d0817c83a7 0x11ac25884cd0696))) (q (q (w 0xf340a383cf0262 0x12b425084a5059a 0x6f43cc87890c3e 0x14fc04f83450c8a) (w 0x14ec1f38561065e 0x94629e85030a82 0x96e33a82bb0249 0x99e279830f0a81)) (q (w 0x1b1c06e825b04a2 0x7bc0bb800d038a 0x1c6c3e6800084a3 0x191425684530892) (w 0xf9c05080a3068a 0x150439e8561065e 0x3427985270a06 0x944133800182ee))))) (q (q (q (q (w 0x9461238177001a 0x5dc12dc00d03a5 0x74a128c24704a2 0xfb429f42bb840a) (w 0xaea16ec539058f 0x5dc0068251048e 0x14fc34f853884a3 0x2405b83e707d2)) (q (w 0x4843ab42bb8a82 0x3b415d42f58b56 0x81412481c501d6 0xd2419382f481d7) (w 0x4843e341c5868a 0xbd60d587d88577 0x46427384a1038a 0x149c07482bb0e6e))) (q (q (w 0x92417a41c58492 0x3ac13381c485eb 0x9440bb800d040a 0x114c22a818081d7) (w 0x1d5c0e841c588d6 0x74612482f502da 0x74217ac2670689 0x97c1308121095a)) (q (w 0x63c39b81c50492 0x3ac130825f0242 0x3ae29882510492 0xd140e8c32d0a85) (w 0xb0427384a10493 0x1552128c5270576 0x94218ec4fd061e 0x8140bb800d04ce)))) (q (q (q (w 0x5dc006826684a3 0x81412880018002 0xb06160852684a3 0x9241a1c4ad08a6) (w 0xd0c19682f48713 0x5dc0068389063a 0xe2639b81c48687 0x60a1cdc4ad031e)) (q (w 0xd1c1968553038a 0x1cdc12481ab0eae 0xd0c1cd8183831e 0x94412f82610242) (w 0x944130825f0152 0x74a054c177001a 0xcb418e41c58242 0x9240c181d385ea))) (q (q (w 0x340e28177001a 0x60e12f826102ee 0x340e2c1d30491 0x60e0c1820502ee) (w 0x5dc130812104b5 0x74e12f818f0712 0x6f411ac2350a81 0x114c3768205044a)) (q (w 0x2a40c184ad03a6 0x1bb411342498e6e 0x92615d824884a3 0x143411281bd0a15) (w 0x96e08c871b01ba 0x1f1416882d907c9 0xb342a0823507ce 0xcc40508433092a)))))) (q (q (q (q (q (w 0x150c27982670ac2 0x96c02b80590a06 0x114c1248177001a 0x74c10284a1092e) (w 0x2a60548183095a 0x15c02c807f0865 0x15e41718641091a 0x149c28180950612)) (q (w 0x25c15c854309e6 0xd1c15b827b076a 0x143c0bb800d068a 0xa4c2f5853a812b) (w 0x3a410c83230292 0x128421d84970a4e 0x5c42878095095a 0x2a4115824502d2))) (q (q (w 0x61228000812b 0x2a411c80a9012a 0x81411c8000812b 0x14e2000c0a9012a) (w 0x106a04ac54107d2 0x14c204bc54301b2 0x1d5a000c0eb0002 0x1b4a054c1a90356)) (q (w 0x5ac08740eb8472 0x9a20c1c24504be 0xd140418309061a 0x174c25081db0642) (w 0x1134273829f0b46 0xcb42a886310fae 0xab419c408381d2 0x914023810e83a7)))) (q (q (q (w 0x96e090870e8493 0x98629483e90a59 0x9a61f383e90a8d 0x143213dc24f0001) (w 0xaee296855505c6 0xb4629781490a9d 0x45c16cc0e90a4d 0xcc612386e685c7)) (q (w 0x1daa1a1c0e9042d 0x1e5a0e3c657038e 0x16140bf4389828e 0xe861f4854a8737) (w 0x1bc03a828b004d 0xa2e12285d680df 0x1e120cdc1770335 0x1ec05343ad8116))) (q (q (w 0x8e0d68022814f 0x8a047c1c1011d 0x9b41654023847e 0xede0b082628597) (w 0x221eac23d0f32 0x4dc3bd43ed8376 0x100e12285b687e3 0x67409b874704c5)) (q (w 0x10b61a887508857 0x125c10b85e90df5 0x67412f44398ac6 0x85a223c245087f) (w 0xa8206fc23301be 0x15438d42a188a6 0x1e6a02ac50109ca 0x594037444b837e))))) (q (q (q (q (w 0x10c09344558312 0x89a021c07700e6 0xea2231c1530482 0x11f21d4c25707fa) (w 0x4a406943fd8872 0x10e6255827081a7 0x85a235c4bb0671 0x120c23b82530ad2)) (q (w 0x12060a6818c88f3 0x16d2249c2370a01 0x6fc0964495833a 0x4561038114825b) (w 0x149a24cc28304f1 0x105a06fc50301be 0x117220bc1470f3e 0x82c209445d845e))) (q (q (w 0x7e60fc851a8937 0xc8223ac4750a31 0x1dbc1da44a58ba6 0x1296252847e8957) (w 0x74a25cc0e90641 0xb2c19c44cd8596 0x14ec3de84e889a3 0x76403f846c89bf)) (q (w 0x154410b81450392 0x114c21d86c504a6 0x8c404b84dd090a 0x1fe2a1853101d2) (w 0x98c0c780a90ca5 0x128c26b80970456 0x14ec29e8543068a 0x63c356851c812f)))) (q (q (q (w 0x179c3eb83a7014a 0x129c3ab831f09e6 0xd140818121023e 0xcf41828327012e) (w 0x364175833904d6 0x155a04bc53d0a86 0x1362054c7c1014a 0x9b419c414581e6)) (q (w 0x64c26f41c984d6 0x1502236c53109d2 0x173426cc23107f6 0x1b14257847e89c7) (w 0xed40c7873909fb 0xd4425d83390562 0x133419384e30c9a 0x4dc0d084aa89c7))) (q (q (w 0xac40d083b489ff 0x13fc1a884bb0672 0x138c2368513099a 0xc9c32684d888db) (w 0x6e00d800889c7 0xab419c84cb09b1 0x1a2a271c32709c6 0x12ec19c82ad0562)) (q (w 0x14c423684e306a2 0xd3c158846a88db 0x3cc1e5446b8d1a 0x137417382ef0876) (w 0xe1c158841b0672 0x158c0a240f3864e 0x1b140a2c47d08fe 0x3a407983b5031e))))))) (q (q (q (q (q (q (w 0x13361188327099a 0x63c0d381cb0a25 0x162436141a7873e 0x10440d981ef042e) (w 0xce417382ef0796 0xfd40d383b5055a 0x133407480f3012a 0x8c4236846b0776)) (q (w 0xab424540f38a62 0x12ac09084d0834f 0x91409b8263034e 0x193426581d28397) (w 0xce40d581a683a7 0xe7e0e983510976 0x9ec28981a50395 0xcf42a083eb0a3a))) (q (q (w 0xce415683768397 0x72c1a884bb06ef 0x137c28941cb8392 0xfae0c781af034a) (w 0x72e079839f0395 0xce4269825b0595 0x3cc19e81ab034e 0x22c2ce40f38396)) (q (w 0x1aec38941cb800a 0xab40d781210772 0x150a0d7c2b30562 0x72c0e140f381e6) (w 0xb9c17783cb0cda 0x85c31284188397 0xc9c1dd807e873f 0x135c1fb407f81e6)))) (q (q (q (w 0x71413384a30caa 0x10ac090811f0eae 0x2542d9827b0a26 0xcf406c853d0a82) (w 0x1fe03f80f3064e 0x1fe03f846b0129 0x1d21dcc08b090d 0x13cc08e80d5020a)) (q (w 0x27c05e84e9056e 0xd1c0f7818f00a6 0x15e42a883450fa2 0x113425186c30d8a) (w 0x8c407484af028a 0x1d6193853d0a62 0xcf2082c2070f0d 0x1f9203ac0f300ea))) (q (q (w 0xfde22681458b46 0x10ae15682b30e25 0x11b62068359078d 0x13cc28e80a50105) (w 0xeec20882090a76 0x14c3ab80ae8107 0xd6c0ce825b0316 0x103404180910a26)) (q (w 0x1f42041c2130cda 0x96c26d84e90b32 0xf3c29e80d9082a 0xcf42358083015f) (w 0x1fc03a80f3064e 0x121e33680908107 0x13a43ab86190fa1 0x1872245c53d01b2))))) (q (q (q (q (w 0x8140f440af815e 0x1d5c3eb809f0e76 0x1f9c13144ab8242 0xdfc1e084ab048a) (w 0x9c415882a7015e 0xcf40e4861d0396 0x3cc10983270106 0x1d62a1807f00ea)) (q (w 0x1fe29884af0c8d 0x147435683eb012d 0x1f9408b822b014a 0x12b425184530876) (w 0xc9c27980e9068a 0xc9c03f4083860a 0x100a04bc075060a 0x3404b80af823e))) (q (q (w 0xbac0e4833d063e 0x10141e340f380ea 0xc14041807e8397 0x1d40798319064e) (w 0x11a422882c080ff 0x694289873702fe 0x84c0d785e5031e 0x81407281e88107)) (q (w 0x51c04b80830e76 0x1fc235837f0706 0x138423082b101e6 0xbec19e81c90672) (w 0x197a03ac07505d6 0x1d42a1407f8b42 0x684365857880eb 0x2cc09b847908a2)))) (q (q (q (w 0x8bc22184f3001a 0x14c42a085030b66 0x94a041c0e9064e 0x7b40f783c107fa) (w 0x2cc09b872107e2 0x8bc22184f3001a 0x14c42a085030b66 0x1564211409781d2)) (q (w 0xf04072c7c90b0e 0x2cc09b83f103da 0x20c04b40f3801a 0xc0a041c095064e) (w 0xd1416684ad0542 0x176204bc0e90c8a 0x99c00680f306da 0x16cc33e8273012e))) (q (q (w 0x20c04bc327012a 0x1a3c19d41a580ea 0x6be346834f0562 0x164a133c26b0dd5) (w 0x32150c2ff0772 0x82c0b48587030e 0xd6418182e70e56 0xc0a160c09106b6)) (q (w 0x125c25c436d88da 0x10ac3ab83470942 0xb9c19d872b02d2 0x81c093836d059a) (w 0x1034193836b0582 0x84c2e182a107ae 0x1cac0b481a68583 0xd4430e868f0676)))))) (q (q (q (q (q (w 0xb061eb82670582 0x14f42b984370e85 0x61c1c385130002 0x92c2c384230dee) (w 0xd441e4809103be 0xb0433e837106de 0xda42e181ef0426 0x1d40d283d7081a)) (q (w 0xa9c30b80aa8583 0x18741c687550bd6 0x39c1eb8267035e 0x6942e182a10582) (w 0x144a055c0750426 0x4dc13c40e784f6 0xc0c0ce818b003e 0x15442bc809f00a6))) (q (q (w 0x114c24b8321059a 0x3a417a84ad0942 0x1da200fc32704ce 0x7e00f81a58406) (w 0x93c00f80010a25 0x6be0ce818a803f 0x1d4055801f0b65 0x68a00fc075012e)) (q (w 0xa8418140978242 0xdbc1ac827105ce 0xcc43aa83510562 0x170c2068487048e) (w 0x84c055801f07ae 0x166c289401f80ea 0x25410085d9068a 0x14c42a0853d09e6)))) (q (q (q (w 0x138431c85e48157 0x68c05585b28347 0xcdc18b8305051a 0x7c17c80830cfa) (w 0x16ca041c32700ea 0x99c18f800d034a 0x20c00f82eb00ea 0x144c2ec80948157)) (q (w 0xa3414085b30002 0x93c00f80ab0cfa 0xf2a041c0750106 0x17a419040ab85ee) (w 0x12b421d80e90686 0xc141a284a1092e 0xf5c175872b0456 0xc9c03a801f0106))) (q (q (w 0x20c18a80750cfa 0x1b442a1401f803e 0x20e07086d880eb 0x14bc28086a900a9) (w 0x68e2cf87be80ab 0x89a0d2c0d90829 0x3fc0818213829a 0x93e0bd86f28207)) (q (w 0x1c12140c01f0a4d 0x8fc12742a18272 0x13840e942c187fe 0x152424f41d38c9a) (w 0x4ec05b861e8663 0x1b6c01d82d68687 0xd0c11f83b98f32 0xfae140833d0b66))))) (q (q (q (q (w 0x7241bb41d383a6 0xdde0e983510976 0x12ec19c81a1034d 0x1cea1fec1d306a2) (w 0x101c31d442b83a6 0xab421586270dc6 0xddc1fe82810672 0x74e0e983510976)) (q (w 0x5ee0bd82d7049d 0x52a127c2ff0c3d 0xdec1be8199052a 0x12c426b81cd04ae) (w 0x12b425084a3090a 0x147427981f5068a 0x14c429d80d90a7a 0x5c240414b8a86))) (q (q (w 0xb0413b81390606 0x14ec06c837c8333 0x53411141cd8a86 0x6660cc83c5047e) (w 0x8fc0a687990295 0xd2c0cc83050632 0x52e193852702ee 0x66613b813906cd)) (q (w 0x7c293814b0582 0x52e19e83eb03a6 0x147427986950cd1 0x199a0fac5310a7a) (w 0xc84038849d0e6e 0xb0619380dd01fe 0xdb40fac30503e9 0x89405c83c50782)))) (q (q (q (w 0x8961dc83ff0e22 0xb5e0cd87370735 0xacc03880dd028e 0x122424f8223055a) (w 0x104417783c10672 0xc0c00880170416 0x7c293834304ee 0x1eb2008c00d0a26)) (q (w 0xd0c0068011077e 0xd0c0fa801f0a4e 0x149c0068513044a 0x74c19e83eb0296) (w 0x149c11f8327003e 0x183a008c01f067a 0xffc19841a38346 0x896160849e83eb))) (q (q (w 0x4c18182cd0786 0x1cbc1b387ad003a 0x144c29382770686 0xab4006807b03ea) (w 0xd820fac5270566 0x7d417b82f90396 0x52c00884bb0672 0x4619e801f07d6)) (q (w 0x8ec1ff82df0661 0x4e41bc83648297 0x149c11d817b04ee 0x144c13d80b082f7) (w 0x7240bd814b0163 0xcf4008801f03a6 0x3fc10786228297 0x52c1a1800d0bee)))))))) (q (q (q (q (q (q (q (w 0x7240bd80b10476 0x440e9833d003e 0x84c07f84028163 0xc1419f414b8476) (w 0x14f4274848b018a 0x18a062c54301b2 0x144c19380c50242 0x4405885270296)) (q (w 0x460e9833d003e 0x1cea031c1590011 0x18c11440b18022 0x6f43a683b90202) (w 0x4c00c822480c7 0x144c17f86ef0c3e 0x4b431782cd00c6 0xcf429380b1037a))) (q (q (w 0xce415982ad003e 0x4600883510976 0x982031c0ff04c5 0x2c600f801108d6) (w 0x31615882a70b95 0x406008846b0a3d 0x48617382ef0f89 0xce40a5c2a70e4d)) (q (w 0x440e5c12102f7 0x11d2058c0b10202 0x406008846b003e 0x704081874f0889) (w 0xb9c17882ef0796 0x3160ad80c50672 0x5ec081c2ef0f59 0x118439386b682b7)))) (q (q (q (w 0xcf4062800d02b6 0x2c423584750392 0x1872062c01f0022 0x72419c86b705de) (w 0x11d4062814b8296 0x4423580b1003e 0x1a9c07f828a803f 0xcf400f81010296)) (q (w 0x7e008846b0162 0x7c00881cb0501 0x8f424787b28023 0x2c616a83c3003f) (w 0x1caa062c2eb0205 0x3161eb80c50482 0x5343aa816d0e91 0xa04062800d0482))) (q (q (w 0x2e2062c0110b66 0x1874173836d05c2 0x1a8438a82670e56 0x1adc2e1820902ce) (w 0x1edc11e87b50562 0x16cc1eb8281018a 0x1d2400640c58022 0x1adc37b81670f5a)) (q (w 0x40619b83d70486 0x59c37b80630d41 0xcd412186dd0202 0x16cc1eb80c5066e) (w 0x1e62031c0110502 0x22062c6db0076 0x3427882110896 0x69c21c83430342))))) (q (q (q (q (w 0x4061568121037a 0x18a2081c1bd09e1 0x2d4077414b837a 0x3cc08183310296) (w 0x31407740f38686 0x4b4313841f0db6 0xcec08080f306a2 0xa04090801104ce)) (q (w 0x3410840c580c6 0xee43a686ab01e7 0xa040de80c50486 0x18a062c0630022) (w 0x314140801103e6 0xd7c18f8302818b 0x4b4217820306a2 0x7c05887a5016a))) (q (q (w 0x4840de872b04ce 0x12241ea401f847a 0x6f400880c5003e 0xa0407580630502) (w 0x2200fc063018a 0x1f1416a83430206 0x7cc1a840b187ae 0x7c14087350162)) (q (w 0x116a008c01100c6 0x1f6c0c4401f8f46 0x15443dd4063830e 0xc3424640b1822e) (w 0x12c09340b58612 0x3741c440c580e6 0x40615282c481d7 0x1da081c0a10865)))) (q (q (q (w 0x1c3bc4077818a 0x48611b87be818b 0x1fa20a5c05f097d 0x6ec044415b80b6) (w 0x5a40b780788113 0x5ee153829a80f3 0x6ee0d087230e0d 0x19e20e4c4ef03f1)) (q (w 0x169410c41cb8732 0xdfc152803e83a7 0x7d60d0874a83e7 0x7e61c385d101b1) (w 0x12dc26e84170399 0x15ca112c54301b2 0x65422e422988fa 0x14c429e853b01c6))) (q (q (w 0x84a071c5030a4e 0x19da109c2550456 0x114c12b821303b2 0x6743a44213890a) (w 0x7d211dc14d0472 0xafc1a3423d8e16 0x1dfc37c80fa8487 0xa061a7870c84cf)) (q (w 0x6740a682390a29 0x2343e9428b8f1e 0x35c03480d4854f 0xac601c877080d3) (w 0x1602159c4e10bc9 0xd400b838b02d2 0x9b4146802c857f 0xb60de87ab06ea)))))) (q (q (q (q (q (w 0x6840c3428d83c2 0x78415f828d0583 0x49a146c15903ca 0x89c213807101fe) (w 0x1dc0b0816d02d6 0x6a43b040ff8482 0x167c3be40ff81fe 0x2dc1f641a984aa)) (q (w 0xb7e0de82dc857f 0xb7a160c1590581 0x7940de83550e62 0xa6414380fa85bf) (w 0x180c1c6838306a6 0xafc0de82df02be 0x1104020428783c2 0x3f409783470546))) (q (q (w 0x7f40fd84490b32 0xf4426e84db017e 0x8dc20c85970626 0x152c27a85050666) (w 0x27c05982c70a66 0x10441e7845f0a26 0x54c01582fb0b16 0xb040de828704ce)) (q (w 0x1060f282bf03c2 0xafc0ac81e50319 0xd4231828c817f 0x2fe28982bf017e) (w 0xb72076c0ed08c5 0xf741ce827106de 0x6f417d84130822 0x3fa07ec42703c2)))) (q (q (q (w 0x7840d880b30f06 0xcec156817504f6 0xc11380350062 0x104420e841307ba) (w 0x5dc07680fd05f6 0xafc0f08041017e 0x3b4110846281db 0x54c0ba40ed857e)) (q (w 0x3fe180836681fb 0x9ec22785e70e85 0x14f42a1811701b2 0xb41aa80fe82b3) (w 0x78402081e5037a 0xe942a9402d81da 0x113c26b85e7082a 0xf3c0898221889a))) (q (q (w 0x1dc208819b0e6e 0x1f9c3c182fb04be 0xda40bb809f001a 0xe0c1c383ab0a1e) (w 0x89c06e8035007a 0x1eac016815f0d4a 0xafc00181bd01da 0xb602080bf03c2)) (q (w 0x3b629a879d04a9 0x140c2a181210a61 0x165400041138a7a 0x49c321819b0e6e) (w 0xb1411c816902de 0x118c1f1826d04de 0x8ac04f8411001a 0x2fc0bb802d043e))))) (q (q (q (q (w 0xbec0f082bf0082 0xb410e821f0f2e 0x14c40ca81a8805b 0x402020c53d0a86) (w 0x17f43a240bf8512 0x114037410182be 0xa2c07340458006 0x109c00883de8243)) (q (w 0x9220afc2470846 0xf24264841d0136 0xd4400380c504d2 0x16e40ce81250726) (w 0x6740b3818900be 0xd44096826882ef 0x6240bb805b0012 0x59c10181df026a))) (q (q (w 0x6743ae87c90726 0x57e2a0815f0ed2 0x10b20bbc1210a4d 0x62409b81df02a2) (w 0x4dc134819d035e 0x150425f81af04be 0x152a0d4c19d02be 0xed41c387c9082a)) (q (w 0xd1c1a282b707f2 0x113427384d70942 0x87e1f4819d0af2 0x48e2b2812309e9) (w 0xc7427b81470ee9 0x80c0c3834b09f2 0xe2c09b83f10d36 0xd14149830f0246)))) (q (q (q (w 0x12cc250865f068e 0x15e422684e70ba6 0xf9c29f83e9033a 0x15040d48053043e) (w 0x12840e2412382be 0x143c04c811f09ce 0x57c0908123065a 0x15e204cc1a900a6)) (q (w 0x77c29f854b0ce6 0x61c1f383e9026e 0x143c074822b02c6 0x264201826504c6) (w 0x6740bb81a900a6 0x1d5a04cc54102be 0x150a091c2b7076a 0xf3c287815f8832))) (q (q (w 0xadc0cb41778ee6 0x135c0bb8171076a 0x111c27384a1089a 0x61c10287690456) (w 0x2640ce86ad02c6 0x12fc029871a82ef 0x111c25f8053020e 0x67409082050d5a)) (q (w 0x266073809902ee 0x39e2dd827d0f01 0x132c3bf831b0415 0x1842083c6b507b2) (w 0x4862a1850f0986 0x1882016c02d03d5 0x79a0bbc6db02c6 0xf5c1e3402d805a))))))) (q (q (q (q (q (q (w 0x45618c8114832f 0x36a0d4c19f08a9 0x90421240db8252 0x79e18081ea838b) (w 0x80e0ce84bf04c5 0x85c23b845105c5 0x8141e884e4840b 0x13ac0a081eb013e)) (q (w 0x6cc095810901ba 0x264000800d0cae 0x9c40d382058a26 0xf64006809b0eca) (w 0x5a41da816f0456 0x71c0df824d02e2 0x69e04c870b0cae 0xd441c183110ad5))) (q (q (w 0xd4022421f8daa 0xed40b1821e846f 0x1c2c0e3817102d2 0x69e1b881a70822) (w 0x69c38586e305b9 0x69c0b886bc834f 0x170c159865c834f 0x5a40d38241038e)) (q (w 0x1b520d3c1710e16 0x1c2c2b5838306a2 0xed41d9840502c6 0x7c20e3c17102d2) (w 0xb9416583cb00b6 0xecc20283b5038e 0x61c09a817102d2 0x5a40d381630e0e)))) (q (q (q (w 0x7c63b2805e838f 0x87e18181e50799 0x4d420883d903e1 0x87c17f84a88493) (w 0x9242c183510822 0x4d438581c70afe 0xed40b18707030e 0x71e0b48171034e)) (q (w 0x6f4044827d0011 0x58c0c38135038e 0x1c5a044c1a702d2 0x46c1cf41a78256) (w 0x135c10c82d10292 0x46e08c844d0b46 0x15e4228862d08f1 0x429385dd01d2))) (q (q (w 0xebc1fd84fa838f 0x168c23c82190a86 0x46c226845106a2 0x149c2ee80e90af2) (w 0x46e28980010a1e 0x170c2a6820109ed 0x94c17d814903de 0x86600084790432)) (q (w 0x86410fc22f0a05 0x139c22885a308fa 0x149c0748579089a 0x38c289811b0002) (w 0xd42071c0990a26 0x63c0f783cd0716 0x95412981b305fe 0x14c410f821708f2))))) (q (q (q (q (w 0x139c22885a308fa 0x149c0748579089a 0x140a08dc0e30132 0x11342a181450466) (w 0x1f7a0a2c5270af2 0xd4210cc65d02e2 0x10c41e383f306ae 0x2c0508295059a)) (q (w 0x3842b083230642 0x13cc28182590106 0x114c1fa83bb0a76 0xd142508497095a) (w 0xed43b883828017 0xe440a885830342 0x8c41fb85788467 0x17fc3d381888493))) (q (q (w 0xe3c0f9866484cb 0xe4401f42678552 0x50e0a1845a84d3 0x1dea13dc6130129) (w 0x4dc00480370342 0x340cc8613025a 0x834034428784f6 0x124a106c70900be)) (q (w 0x17343c583fb0bba 0x9408e850f0576 0x8343a980d701aa 0xa1c38f80070116) (w 0x1a44136800d0332 0xbcc30984c90366 0x9ec34782d3078e 0x3e4025810e841b)))) (q (q (q (w 0x1e2c2f883130456 0xa1e3f781c90b9a 0x17343c5831301f1 0x1fbc143812b0e2e) (w 0x4438f81c90ade 0xf1c17983cf0c26 0x3e6106868f05a6 0x3d407880310221)) (q (w 0x37e06f8542850f 0x140a145c2110e41 0xa3628980010626 0xa2e09b80ff0515) (w 0x149a146c28d0a85 0x144c2a1800109b2 0x9ec34786130516 0x1a3c0e880f9041a))) (q (q (w 0x83604c85b281f3 0x16ca07cc0f90c26 0x3e4309827b837a 0x7418140f98992) (w 0xc0a145c27706ce 0x9c41e182730de2 0xc0a14ac0110c66 0x1042151c3c7080a)) (q (w 0xaa615182f70786 0xd84392823b0416 0xab60e081bd0172 0x66c1c382210231) (w 0x37411b80fd0e6e 0x14ec15b812081fb 0x3f40c781b100e2 0x143c0a98227054e)))))) (q (q (w 0x3f609385130a7a 0x3f4090c22b0081 0x3dc37040fd8a26 0x101c00f80fd0472) (w 0xf3c1b4836b06ba 0x1abc11d849a81ef 0xbf41e3819701ee 0x75402482ad05f2)) (q (w 0x9c2a4827100f6 0x6f407c827b0d0a 0x34e01280d28093 0xc0403d860102b6) (w 0x341b086c10a92 0x7bc3190d0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12281446447),(5,616567893005287417187175989336),(6,1425561),(8,1990877),(10,13355909257),(13,109411206029450),(15,102816082608267),(17,1085496715363197073),(22,1121499123901980838),(23,139102449631389),(27,96768768655499),(31,129758144512204),(32,9298239982621084319791),(33,515041091275998237371667669128),(34,6493974573458757107851),(36,73450766955267108312907910),(42,76169189527157770170089519),(48,11678122127),(49,1035927981665935530),(52,65288783350142316842197135),(55,53198639705774138227523718),(58,138548934615101),(59,62871226962402128585408648),(60,936852637080494216),(61,12550643851),(62,1139539912032600202),(63,50583441063995),(64,13355929156955920621615),(65,157233853997081),(66,8117414157133615882380),(68,9187573055920643965111),(71,134156727574675),(72,1099011914909302966),(74,2031846),(75,869298093920854161),(76,1581239),(83,139103993028765),(84,292766964819116057),(85,134156727820466),(87,106114617417881),(88,157242646298646),(90,224306345377817),(93,102814874484870),(95,131957033410763),(98,96768768565387),(103,1139547611097522352),(105,4381495708438670378468979986530438),(108,131957099831405),(109,534848132199730245746365169800),(111,1414268833942962226),(113,601709588116155319227438530574),(114,9335151506611986882726),(115,69822365989285002300588187),(117,102814873640987),(118,96723363809152957745594416),(120,12483526811),(121,136352328261806),(123,41377191160867386517031002306847645830),(124,16309305557),(125,1121528813870317752),(127,127008760971415),(128,129207784398987),(129,1841985993033465862),(130,136901480038553),(131,75264598474125005643235473),(137,11807051246234491912239),(138,9187433412444143427720),(141,73450877455585364908638222),(144,9298239982625983725615),(145,129754184417361),(150,133605830877331),(151,27112407080),(153,1657518184503017545),(161,69520171445886089958613126),(162,1135040709243666446),(165,851276546505261190),(172,623994323982908978705278910486),(173,102816082436235),(174,1062978716488294539),(175,1711506404651270204),(187,133603213631642),(188,129357461045743320324849679),(189,14832722058),(193,8117436688325892325524),(204,127008761045127),(205,1080969473349263407),(209,37783101309053562094321711),(210,14020606488581078155356),(211,66498004335678723170926736),(212,6457081085311338004614),(215,106114617491598),(218,50582501416974),(220,111612913737874),(221,132506721837198),(226,139104597278907),(227,76169189648761560936865806),(228,1116998272919207993),(229,139104395952285),(230,13356577748428912345130),(231,7707625170669437038695704552898632),(232,2064477),(233,1292566082363932698),(235,136354878455872),(237,1414189110826254383),(243,109413756493990),(248,8892285521557569224838),(249,129758144512209),(250,132503769145519),(251,1134992876125257793),(252,8966198610738413543533),(255,1491059),(257,106114617442446),(258,313096335110131275101253633780186770145340),(262,2031809),(265,15975722637174419939376),(268,139104933011676),(271,85766269542459),(274,1069656365124695379660522815586),(276,1855545173246148655),(281,16175161519),(282,2031858),(285,12953542831),(286,1121528813870080175),(289,193521630543889),(292,1094443433290326030),(295,1094490720478617766),(296,1288132860071723022),(300,19194413070),(301,12953297041),(304,136354878406714),(306,1058470168991449227),(307,132506923581645),(308,132506923581644),(317,136355750830259),(318,102816284008587),(320,1094503917570834570),(322,1121528813870252208),(323,66497856892333821424468114),(325,1040455773233758343),(326,76169078927764720557195320),(330,42041866005991073260133420682664370326),(336,1040428282691068039),(337,75264598438093461053292694),(340,616567590404861626350564696214),(344,14027415695),(349,9298276008122253246514),(356,16107839632),(357,14295900304),(363,8855301925677031571482),(364,1523739),(365,157242646298638),(366,1982694),(368,10470252679),(369,19194658838),(378,193530690732124),(387,96723363809133160428929071),(389,126456052187152),(395,14564294809),(416,950360687183601812),(417,1094501715594895495),(422,5368946702),(452,102814874550315),(453,1040432681274704047),(458,129206375235754),(461,216198623455821838),(464,138553901154425),(465,4612194984013515415599),(468,111232981865750740874043440),(469,15906709713),(470,103366643605651),(471,1121528813869793431),(472,75264524642054433703206972),(475,106115489947808),(489,1094503917571121322),(496,16106790929),(502,842273747645841542),(509,563016480049340476),(511,102814874558598),(512,10588976095991970668592),(517,131957033476281),(532,213856219643910),(538,27447951400),(542,1292601820317581404),(543,106115490054319),(545,544986136809275417),(547,106115221545117),(552,3514655),(553,3547423),(555,102816619479187),(556,3318091),(562,21542428686),(563,3481903),(567,134704335896755),(569,21140045904),(572,129361814882671981649944602),(573,1090000867430719627),(578,3547457),(584,3514715),(586,106114617294987),(587,3383643),(588,128108541304966),(589,9187523502581048852632),(591,12550815898),(594,176477790945306),(599,1878134643665412155),(600,3383659),(601,3416427),(604,190221686292539),(607,12685009038),(608,265738769448386574),(611,63140865398124028405534711678618968136),(615,3383599),(619,3416445),(627,3383583),(629,12483518599),(630,1080959577744744497),(631,1116992773347090489),(638,1094443433290326064),(643,70727916101855220691492878),(647,16912711773),(651,37783101309035418944249882),(656,131956831862896),(676,1094477525801844870),(685,194068164837424),(687,157233853964302),(689,3383611),(693,119311240405195),(694,71334740879533037279838348),(695,133605830647955),(697,1441214007528063023),(700,19193618446),(701,109962371203209),(710,1044962122311065775),(711,9187564043226314105007),(712,136904768422041),(714,292766964349321230),(716,3514721),(718,8486475166888049688710),(721,3416379),(723,3121499),(725,139102986444960),(726,1040432131049119914),(729,2031798),(733,1040432131183337622),(734,136905573728409),(736,213310893555784),(738,106115422945458),(739,103366643826827),(743,1139547611231699122),(745,3416411),(749,1040432130981970062),(750,1134992872366907451),(751,216198623187353614),(752,1139523416203935892),(753,1117025214578606256),(755,3481969),(757,15772238013),(761,2398346977998832795674),(762,2398346977999235465242),(764,234209172063862790),(766,129207784136843),(767,129207784038539),(768,134702188167317),(773,15906332826),(774,594282553597862061690189906060),(782,9187577558973267247304),(787,1099011914909311159),(790,12282159242),(791,1094498968359362743),(793,16980541660),(798,96218744242310),(799,1085495068109471920),(800,157234122432534),(801,62871522110311706454532236),(804,15772434634),(806,136905372786896),(807,4612172457769041354808),(812,9150666051479267770566),(813,1121530463808970968),(817,9298276039463033012434),(823,116560246309013),(824,792729753094414482),(829,139104395854013),(830,139103053611165),(831,21542158350),(832,139104060407985),(833,132506655146185),(834,136904701657289),(845,133606435250378),(846,127008761258150),(849,50582903799830),(856,8929061901822569136274),(857,136905573728345),(858,136905372631185),(859,16711885004),(863,139103993299146),(864,1121523865061171353),(865,1441220604597854264),(870,139103993299101),(875,1085497268139327633),(884,132506923434129),(886,19194404878),(890,819746951604134034),(896,1441187618846318617),(897,1819489987075645487),(899,132502896590990),(900,11745411214),(901,136905372786877),(902,129207784259722),(907,990879889489084564),(910,98416425255046),(911,8966135548799832473746),(912,1040432681274695830),(914,8523413684433464967302),(915,129206375235771),(919,127008760782983),(923,9664061455),(925,1884342),(927,15772434619),(928,138553901629564),(933,103366643810479),(934,100617260753031),(937,1116998273120755879),(939,16107307089),(940,1139540462124204220),(942,15906234534),(945,1121528814205984944),(946,132505379938449),(951,130303940485286),(952,14027415690),(955,75264635363083714307678358),(957,1117024664487215270),(959,1121530463808970936),(960,85772310077578),(961,128103306305670),(966,139104127246514),(967,106115422945455),(968,138554908754131),(969,914334090999971996),(970,1841985993033531402),(971,102815746990234),(972,1094478076094898346),(976,190229135458363),(978,102816686727315),(979,129207784317098),(989,102265050841115),(993,23623344216),(996,130307631538351),(999,837770698042949747),(1000,193522436022289),(1007,1139547611231649980),(1009,222654258888719),(1011,15772238001),(1013,792729753094332555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1959329,get4 s1959329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1959329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x56c300802501b5 0x24006878f00f6 0x7041e380f7080e 0x9602483190d0a) (w 0x1ec0ad866f01a5 0x9417f85490476 0x3407c86850632 0x5b43a540258092)) (q (w 0xd043318241084e 0x8ec33781290ea6 0x4403d801f02b6 0x1242a4800d01f2) (w 0x7bc1544025804a 0x1260d981dd0b66 0x374025823f021d 0x20c08b87370a06))) (q (q (w 0x12423884510abe 0xd840de8011014a 0x6f428e83670262 0x8fc0b282508093) (w 0x20c376810e8107 0x1242794083847e 0x740e080f90136 0x34289827706ce)) (q (w 0x69200ec0250332 0x150c19683210b4e 0x1262e7836b004b 0x127c06e83c9079e) (w 0xf3416682fd06c2 0x9043c6842681a7 0x17f40aa828081b7 0x127c06d83e501a6)))) (q (q (q (w 0x3e4008801d0792 0x5b416482b4803b 0x53c0188671033e 0x13ac0dc80f50e4a) (w 0xb3416c804881a7 0xbf41b083c9079e 0x152024c01d079a 0x43c27687370982)) (q (w 0x4c04d853100ee 0x34289825f0e5e 0x5440b081630012 0xa941558299028e) (w 0xb34024869b07a6 0x101c0f480d30b9e 0x1a1413882ff0792 0xd9c1b0836b01f2))) (q (q (w 0x741e682d505fa 0x3cc0f440138022 0xbfc2d980990b76 0x6d2009c3cd0026) (w 0x4aa024c0550e6e 0x43c088803500e6 0x1d428783fa80ab 0xeac2a180550576)) (q (w 0x34008816d02e6 0x34e04c85130002 0x428781f70575 0x13f429340f38a26) (w 0x5d42a1818f01ef 0x44069810f0076 0x3cc02385130002 0x13cc196844281a7))))) (q (q (q (q (w 0x34c11585430a82 0x1e0c00082f70822 0x77c00480f90136 0x3423785130276) (w 0xb540e18367026e 0x4c0d982fd06c2 0x442378633003a 0xa52069c013003a)) (q (w 0xe641ce877b03ca 0x13cc197844281fb 0x144c00085410a06 0x5a42d68153801a) (w 0x109c115824b02c6 0x3f600883d701fa 0xd8c1b3840703cd 0xbe41ae8412832f))) (q (q (w 0x6e61518360834b 0x65c0f281df034a 0x3f41f24197878e 0xf1c00980f9032e) (w 0x74c2bc40fd81a6 0x141c293419781d2 0x1d940c385130e6e 0x19ec115816302d2)) (q (w 0xe743bd842704ce 0x9c41eb81b30bc2 0x15bc07c80110d3a 0x7407e871f010e) (w 0x74e06983c70026 0x12fa0eac2470ea5 0x109c09e867b03e2 0x7763418271072e)))) (q (q (q (w 0x1a4277846504a5 0x14c02f85310a4e 0x8ac0ea8247097e 0xe7432c842705f2) (w 0x77409e829504d6 0x3e400883d703a6 0x21c0038005078e 0x34c07e871f0116)) (q (w 0x512034c013003a 0x12fc12281d380a6 0x614033817483ab 0x11cc10a406780be) (w 0x11cc10d41858a4e 0xadc287852701d2 0x51c0b282b5021e 0xa7400880670312))) (q (q (w 0x62408781d280cf 0x98c033816702e6 0x44105819d03aa 0x17742fa4067827a) (w 0x77629380e90a62 0x1c5c087811d0295 0x19c36081dd00a2 0x19e0f7813d0022)) (q (w 0x19c0a5c1510501 0xbe409e835d034a 0x149c2ee853080cf 0xedc084850f030a) (w 0xadc035814702c6 0x13c0cf82b5030e 0x443ae870900be 0x145c281404f853a)))))) (q (q (q (q (q (w 0x14f4074853b0a86 0x484087406b8a4e 0x1ac02881830213 0x13e008804f0a26) (w 0x1cdc1cd81b50f75 0x1dc287806b8336 0x19412f810f004e 0x5840b1800d0a26)) (q (w 0xa4c05f82ab028e 0x13c34d82810296 0x19c1b1836b080e 0x198c34282710372) (w 0x15bc043808b00d2 0x3f438f8005000e 0x6cc06983c7079e 0x3e4008801d0026))) (q (q (w 0x1340b9803e8027 0x9e0a88062803b 0x154c29582490a69 0x13e009873a809b) (w 0x49c135864300d5 0x7cc01f82930a1e 0x59c32480f5021e 0x5840b1815702ca)) (q (w 0x2642898011028e 0x4b439f800d0136 0x150a031c0f9009e 0x1cdc16c8119087a) (w 0x43c287812700de 0x17fc019838702e2 0xe043d380030bfa 0x1cfc031870d070a)))) (q (q (q (w 0x4400685130136 0x13c04c812d01f2 0x4ac00e810e8067 0x994386401d8e2e) (w 0xce019806382a2 0xb6a033c0630019 0x11f402284e70e6e 0x7bc00e8307024e)) (q (w 0x7ac04c800102e2 0x50404883810f4e 0x4042fe85ff02ae 0x19c04d80130006) (w 0xf1c16a80f905fe 0xcc1e780630a26 0x190c024401d8022 0xa4c135850f024e))) (q (q (w 0x2640f9803f021e 0x5840b284eb0c92 0x240aa804f02ce 0x144c00e870d02c6) (w 0xb54033809b00c6 0xcc1e783c7059a 0x65a00ec0f90022 0x99c13440338bba)) (q (w 0xb640ac401d803a 0x150c1d1853c807f 0x18ba024c5270a76 0x48402a404f849e) (w 0x2413c804704fe 0x9c4028810880ab 0x4402a84eb04ea 0x3e404d80990026))))) (q (q (q (q (w 0x62a00ac015025a 0x5428980370036 0x102410381dd0606 0x3e41e38663079e) (w 0x6cc0278099025a 0x560f581ef03da 0x14c02e81a70235 0xdc0c5800901ea)) (q (w 0x200dc0990022 0x6c02ac5130092 0x7407c82070136 0x6e02781eb025a) (w 0x3c16482910ad9 0xa74004805d02ca 0xdc0c581870ede 0x6c1088373001a))) (q (q (w 0x4400a82f705fa 0x26400e801301f2 0x32007c1eb025a 0x5610885e30ede) (w 0x58c0b2810f0289 0x62c0c380f500a6 0x1c5c0e3401b806e 0x264008812b0e6e)) (q (w 0x8ac33f825280bb 0x38c38b80dd050e 0x435a812b0e6e 0x81c04d801b0a26) (w 0x3e4008800f002a 0x264096801d0026 0x3e0f581ef009e 0x4ac39b811101c5)))) (q (q (q (w 0x5ac0b481ad0a26 0x26c04c80110342 0x46a00ac1a1001a 0x67c029812b0222) (w 0x4404d8055031a 0x5840b4816b0132 0xd407a401b802a 0xb6c2008530806b)) (q (w 0x31c08740558576 0x13401a8055021a 0x6340cf80530eae 0x5400d800d040e) (w 0x63c0b5816902c2 0x7b40f581b3001e 0x26400e80f90022 0x144a007c04f025a))) (q (q (w 0x4ac0c686b5007e 0x44407a803b006a 0x1c5a00ac099021e 0x12c023812b01ea) (w 0x16540ca804c8037 0x1c74021800100a6 0x61c1448513040a 0x2240b4816306ea)) (q (w 0x4400d80150456 0x13c04c801d0026 0xda4096809b013e 0xf340f084130f06) (w 0x3e417f866305f6 0x5600780b70166 0x2c422685a301bd 0xbfc1e681b3002a))))))) (q (q (q (q (q (q (w 0x3e027800f013e 0x560f282ff0799 0x14c407484a504ad 0x53c0c48527031e) (w 0xa3404c81350012 0x7a416683cf03de 0x5409683cd0792 0x46c029850f001e)) (q (w 0xea40eb403b803a 0x63c24285e701da 0x62425684a70eae 0x6a40a782f50e0e) (w 0x3cc15d81350012 0x143c17b846f0822 0x46c0298099024e 0x17ca01fc1df0366))) (q (q (w 0x63c29880e90bba 0x4d431e81890a4e 0x1ad402440438132 0x144c0008737008f) (w 0x6cc01f86630086 0x3e408d80530076 0x3c096801d0026 0xa3c1e1859c8077)) (q (w 0x45408283190b22 0x4c07c83e5040e 0x3c0068135002a 0x1b40a787ea807f) (w 0xbdc06a80d70252 0xf241e3800903be 0xec0068135007e 0x4b404c80f9013a)))) (q (q (q (w 0x25201dc00f002a 0x4c1e481df0b7a 0x1264181403f801e 0x41418c85910786) (w 0x4d401f83e5040e 0x5400980f9001a 0xd425f403f801e 0x3d2021c1110e2e)) (q (w 0x12fc0c4810f029e 0x13e02d8008809b 0x13c00d819f0099 0x6c09a80430256) (w 0x11c02e40438132 0x504000800309d6 0x4c00880430a26 0x26c01d800f003a))) (q (q (w 0xe09680f9007e 0x5a40b885e30091 0x50400084eb021e 0x26400d80430a26) (w 0xec01f809b0006 0x7400980f90022 0x92001c00f025a 0x1e640b381610766)) (q (w 0x9f40a0401b847e 0x101c00d80ef05c2 0xf940f482cd01ba 0x6f43178177079e) (w 0x3c00a80030c4e 0x7400980f9025a 0xa72001c0130e76 0x135c0af400f8072))))) (q (q (q (q (w 0x58c12f4015889a 0x34104819d030e 0x14003805e8037 0x760748478800b) (w 0x7600e84510af1 0x4c00182190129 0xb840a140038022 0x4ac088401381de)) (q (w 0x84c26240258136 0x7e429e8531074e 0xd443ab851d0a86 0xee0cf818f037a) (w 0x9bc30e83190049 0x4c01e829b04d6 0x5ac01d834f0fce 0x1d2c11d81f5033e))) (q (q (w 0xf040e281bd0382 0x9ec11380110006 0x1e4c37480248027 0xe5415283750556) (w 0x103c35b8311062a 0x1dc2012c20b0822 0x5d41da83830062 0xa6a01dc1ab0722)) (q (w 0x5cc01883830556 0xbec17c80208063 0x96c30e80610052 0xa6c3c9800904d6) (w 0x860068227007a 0x1d0418584a10fa1 0x1cdc04184e70a42 0x2e400b82e100e6)))) (q (q (q (w 0x9b4141809b0606 0x103430e828f0756 0x1c9c3f383830d6e 0x9401d80310042) (w 0x7041e2834f027e 0x9ec11381c5037a 0xf040098513001a 0x1f0a00bc0110006)) (q (w 0x139c26b84a1039e 0x45c15e82b9089a 0x13cc19680a50d46 0x14742a181f90a7a) (w 0x18fa010c3f50776 0xdac188820b0356 0xd44010865b0efe 0x9ec009800d002e))) (q (q (w 0x7140de822701ba 0x4e00880030782 0x131a00bc7630b65 0x13541a387c30266) (w 0x12d42588599097a 0x14f406c81cd065a 0x16cc1fa83bb0a86 0x59c0b08351002e)) (q (w 0xd2c009814702aa 0xc1e081c5037a 0x1acc00540138022 0x143c10585b30043) (w 0xc5c20685b2804b 0x240ad82c9056a 0x61c007801906b6 0x704012800d097e)))))) (q (q (q (q (q (w 0x5bc0b4821d037a 0x441e081c502e2 0xd440098239047e 0x6f41a880170006) (w 0xc009817102d2 0x12b42428306801f 0x178c0e482f503ae 0x15ac1da83748033)) (q (w 0x10442078311062a 0x34289820b0032 0x3c1a785eb004e 0x8fc0b481710a1e) (w 0x6f40e280130472 0x3e00180110782 0x7a401380410a25 0xf3c1f283030812))) (q (q (w 0x9ac13783cb04f2 0xa6c3c082d5076a 0xb8401e80090ee2 0x8fc0b481710bd6) (w 0xd3c111822b0472 0x127c00880db02aa 0xb5a009c003001e 0x51c0b2816100de)) (q (w 0x8ac2e3822300ca 0x49c01083cf0082 0x37400685130416 0x4406d850f0026) (w 0x66007849f05c2 0xf2c1e780150231 0x8ac25f82d500a6 0x53413e82230012)))) (q (q (q (w 0x36c28780dd0032 0x3c24f82e10022 0x58431f849a802b 0x8f411182cb001a) (w 0x1c2c1b5864d020e 0x45c22982248033 0xf3c1df8303013e 0x732010c34b0822)) (q (w 0xd24012c4a10962 0xc1435b82b5056e 0x594006820b0042 0x9dc0a3814d02ce) (w 0x8fc1ff829d0446 0xd2c00c801500f6 0x3c06d849f01ba 0xc00983510022))) (q (q (w 0x6620480aa802b 0xb4c1b7825b0c19 0x23c1e5840d01de 0xa741a8849f0022) (w 0x88c0b281670b8e 0x862e280190472 0xc0c1b283ad0de9 0xadc01283468053)) (q (w 0x9c41ff82b50a1e 0x101c014827304ee 0x6401083bf07b2 0x59c0b281610ec6) (w 0x171c111829d028e 0x8ec2e28239001a 0x36c24f834b002a 0x4c1a88011001e))))) (q (q (q (q (w 0x14f200ac5b30006 0x110c0d185410762 0x14ec2a184f300ea 0x39c00685130002) (w 0x541a183ff0a1e 0x4400780db093e 0x3e001801306a2 0x2c422684b30399)) (q (w 0x6ec16a8303013e 0xd6c1af8009028e 0x6bc0c484950542 0x14c1078019024a) (w 0x7540a2843f04c6 0x67400780990696 0x104a009c00306a2 0xc6400d820906b6))) (q (q (w 0x4c0018351041a 0xadc32683e08027 0x13a419680a50d46 0x14742a182d909e6) (w 0x25c0578447041e 0x3c1a88013048a 0x9a009c0030132 0x6740098015869e)) (q (w 0x5a009c0990006 0x2041c381cd0356 0xb8a00bc1490132 0x114c28e84f3014a) (w 0x14ec04c8017096e 0x5e1a583510a4e 0x144c00b834f0e75 0xc0098019801a)))) (q (q (q (w 0x83a009c099001e 0xc0c18280d10016 0x12fc0d7843f06be 0x541a881d30406) (w 0xc1e283c1033a 0x26400781c30116 0xc00c850f0026 0x5a005c099001e)) (q (w 0x62414d85130706 0x9740b2817300a2 0x43c0c18005023e 0x2c122825b0216) (w 0x70c003808d010e 0x3c00180110026 0x30c181400b8132 0x9c410780d104e6))) (q (q (w 0xefc1ed835104be 0x1f7c1c9839d02da 0x91c2d58427084a 0xc00880990016) (w 0x4410c85b28017 0x150c07b85308027 0x14c200cc18f002f 0x128c00dc527095e)) (q (w 0x48c2a1832d068e 0x43406280088043 0x9608e804b010a 0x113432081d90d85) (w 0x14c400d850308fe 0x942a1851d0a4e 0x641a880210542 0x113400d85428043)))))))) (q (q (q (q (q (q (w 0x1d7409c802505b6 0xd4400880190042 0x150a012c053001a 0x177422684d70836) (w 0x143c29882db0a4e 0x32420985b2804f 0x9c087810d018e 0x14c01280050ce2)) (q (w 0x5cc3ae818906b6 0x44010838702ce 0x34009801906a2 0x16001800f0016) (w 0x30c06086710e2d 0x10341df8303015a 0xc00883190b22 0xd6c1af85b3001a))) (q (q (w 0x140b1824d030e 0xc1a880130032 0x16006800b001e 0x5b40b48427002d) (w 0x340028015031e 0x2c00780030022 0x13cc11880a8800b 0x147416c85270a62)) (q (w 0x3c002800b0a86 0x1f2434040058026 0xcbc03f40138716 0x1afc36682930a0a) (w 0x87c0a94015869e 0x12c41008228802f 0x14f421383870102 0x144c00b81cb0496)))) (q (q (q (w 0xd44009853b0a62 0xd2c18783e9002a 0x150400882190422 0x13cc29380110432) (w 0x94c05e81168027 0x11fc22684a3068a 0x14c400d832d0462 0x4c27980e90a86)) (q (w 0xcc29340138a4e 0xc0c066810f0a62 0x51c0b2816304ee 0x6401b81870012) (w 0x6fc02980350842 0x1c8438483c1078a 0x443e481370b76 0x7200ac0b3001a))) (q (q (w 0x5440c480530166 0x4c006801506a2 0x3c001800b000a 0x5e007800b0032) (w 0x41410383c10eed 0x5a00cc0b3001a 0x14b429b80178462 0xd4411980190aaa)) (q (w 0x2c009800d002a 0x6e0018005001e 0x640eb801704c1 0x3400a83510466) (w 0x14007800b0026 0x4c00a83a10006 0xc007800b000a 0x31c03c40178036))))) (q (q (q (q (w 0x2402f80930196 0x5a425f815d0562 0x3c421381e90e9a 0x1b341c983c1077e) (w 0xd4400b86330d7e 0x4c00680b3002a 0x44007800b000a 0xe40bd40038006)) (q (w 0x140c1178530800b 0x5ac03881b08017 0x1d8c1578284801f 0xe001853e8023) (w 0x14c2009c1030169 0x102c18140158132 0xcac2e0401786b2 0xeec1aa40198652))) (q (q (w 0x761dd847a8037 0xb72010c3bb0d61 0xeec11a40258776 0xa61dd8790804f) (w 0xc61b882c30dad 0xe64018867d0395 0xce05087948063 0x7f40fd80a30bf1)) (q (w 0xde2ad8242806b 0xd241a3832b0169 0x4435b865a8077 0x4435b80fa807b) (w 0x5840b482268023 0x9c2c7851c807f 0x8cc00d802507de 0x4dc07240418006)))) (q (q (q (w 0x149c00f83ec8087 0x150c0e880d90c9e 0x16ec0f784070086 0x6642c680ff0e42) (w 0x5409b80270036 0xc01283ef0a3a 0x7440f78036803f 0x18b421384e90e42)) (q (w 0xe40c78169033e 0x176c2d68383000a 0x5409b81510eba 0x941f7851d003e) (w 0x16020853d0006 0x178429d814700f9 0x23404381db0436 0x7b401081b3000e))) (q (q (w 0xc9c3d040078a4e 0x14ec1c986cd0706 0x4c40be81470292 0x133c2b18497000e) (w 0x4bc0fe825708fa 0x8c411685430e06 0x147400080990016 0x13cc29382d907de)) (q (w 0x142898003001a 0x12e415e8018802b 0x85c32683bd0a7a 0x9c12a847d0ac6) (w 0x14f200cc025056e 0x7e0c78195050a 0x166401d82b70032 0x10a400a84790922)))))) (q (q (q (q (q (w 0x27c05080330fc6 0x14740008027004a 0x13cc29382d907de 0x15c02c8003001a) (w 0x15ca00cc0050a26 0xebc29e87cf03de 0x11f422685a3000e 0x150c04c800b09ce)) (q (w 0x45c22881790462 0xfbc28e80010032 0x149c16c8025004e 0xc0028513001a) (w 0xf741b7802e800f 0xbec0f184110826 0x76c19582968043 0xb3c0db84b9064a))) (q (q (w 0x8400a84590fc6 0x2c1188543000e 0x11442d185d302f2 0x15c00c8117089a) (w 0x404c8027004a 0x149c16c83ef0a3a 0x1e00285130006 0x7c21a82b70075)) (q (w 0x7bc3e7400b8322 0x2c0c082570262 0x119c23e84a10e02 0x1c2bc844f09ce) (w 0xfbc013851d0002 0x144c0018527004a 0x1e002800d09e6 0x177c01580a10069)))) (q (q (q (w 0x1e94098813b0012 0x13cc12b81ef005a 0x144c0008007001a 0x9dc1ff400b800a) (w 0x59c28183030f2e 0xf41a682e905da 0xadc3b283af0ec6 0x65400f84e90a7a)) (q (w 0x56000818f0326 0x46412c80eb02fd 0x2c23e84e7099e 0x140068513002a) (w 0x744190400b800e 0xdac00b80a7059a 0x9dc1b383650036 0x88c06e83ff03be))) (q (q (w 0x18b411f80030f2e 0x9dc004401580f6 0x6c098836708ae 0x540a3815502fa) (w 0x133c289800300f6 0xa7c0094017892e 0xd141a38323022e 0x125c273832f01c2)) (q (w 0x4e241859908fa 0x4ec0be83ff0711 0x144c00b802d0262 0x59c00a4017899e) (w 0x65429e80110ec6 0x4c2818017031e 0x34279847d092e 0x15c02c8001000e))))) (q (q (q (w 0x4600285130016 0xbb4305828b07fd 0x1d8c01e801b0052 0x14f401180310eca) (w 0x95c2b9818f003e 0x4003800303de 0x14289800b0e6e 0x4ec05d40138022)) (q (w 0x1c009802d0f4a 0x15ec3ac800e8027 0xfc089801d0d0a 0x1140b4816d035a) (w 0x49c00385130006 0x4ec0048005001a 0x264003802d0f4a 0x144c005873700a6))) (q (w 0x1e0098011000a 0x63c03a80cf0a79 0x7bc12b82530ae6 0x40088013000e) (w 0xc01280050a26 0xc0ff8003004e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h84 h86 h95 h107 h111 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u45 := (R (R (R Z4104 u39 39) u103 103) u109 109)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s1959329 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1413,Z3091,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z423 1),(R u98 Z1827 98),Z3617,(R u1 Z423 1)⟩,⟨Z707,(R u111 (R u107 Z2214 107) 111),Z3945,Z707⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2748 u119 119) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1490,(R (R Z3224 u125 125) u128 128),Z139⟩,⟨(R u15 Z513 15),(R u34 Z1917 34),Z3758,(R u15 Z513 15)⟩,⟨Z817,(R (R (R u45 Z2299 45) u47 47) u61 61),Z4046,Z817⟩,⟨(R u86 Z1212 86),Z2872,(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u86 Z1535 86),Z3378,(R (R Z270 u2 2) u22 22)⟩,⟨Z594,Z2053,Z3830,Z594⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2446 48),(R (R Z4112 u39 39) u103 103),(R (R Z966 u81 81) u84 84)⟩,⟨Z1280,Z2947,Z1280,Z1280⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1655 u95 95) u128 128),Z3517,(R (R Z350 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z2132 34),Z3900,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2641 u119 119) u123 123),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1370,(R (R Z3015 u90 90) u114 114),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1439,Z3113,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),Z3632,(R u65 Z443 65)⟩,⟨Z719,(R u48 Z2236 48),Z3957,Z719⟩,⟨(R (R Z1179 u95 95) u119 119),Z2755,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1499 u95 95) u125 125),Z3317,(R (R Z193 u66 66) u84 84)⟩,⟨(R u15 Z529 15),(R u98 Z1937 98),Z3762,(R u15 Z529 15)⟩,⟨(R (R Z827 u79 79) u112 112),(R u48 (R u45 Z2330 45) 48),Z4059,(R (R Z827 u79 79) u112 112)⟩,⟨(R u86 Z1222 86),(R (R Z2884 u55 55) u64 64),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1542,Z3458,(R u86 Z283 86)⟩,⟨Z604,(R (R Z2061 u103 103) u112 112),Z3854,Z604⟩,⟨Z1038,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z4156,Z1038⟩,⟨(R u18 Z1290 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z384,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3542,Z384⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z2151 98),(R (R Z3906 u39 39) u103 103),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2647,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u59 Z3023 59) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1446 u84 84) u90 90),(R (R Z3120 u123 123) u128 128),(R u65 Z116 65)⟩,⟨(R u65 Z452 65),Z1850,Z3697,(R u65 Z452 65)⟩,⟨Z723,(R u107 Z2252 107),Z4019,Z723⟩,⟨Z1187,(R u86 Z2783 86),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z225 65),Z1504,Z3325,(R u65 Z225 65)⟩,⟨(R u107 Z547 107),(R u98 Z1948 98),Z3801,(R u107 Z547 107)⟩,⟨Z917,(R u45 Z2339 45),(R (R Z4067 u39 39) u103 103),Z917⟩,⟨(R Z1233 u84 84),(R (R Z2906 u119 119) u128 128),(R Z1233 u84 84),(R Z1233 u84 84)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1628 u31 31) u64 64),Z3465,(R u86 Z293 86)⟩,⟨Z610,(R (R Z2088 u33 33) u43 43),Z3866,Z610⟩,⟨(R u86 Z1053 86),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4163,(R u86 Z1053 86)⟩,⟨(R u18 Z1308 18),Z2977,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3578,Z401⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2161 98),Z3925,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2690,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1395,(R u63 (R u59 Z3036 59) 63),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1471 u31 31) u61 61),(R (R Z3200 u61 61) u64 64),(R u65 Z126 65)⟩,⟨Z498,Z1888,Z3735,Z498⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u107 Z2259 107),Z4034,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1200,(R u86 Z2794 86),Z1200,Z1200⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1528 86),Z3337,(R u65 Z233 65)⟩,⟨(R Z559 u79 79),(R u48 Z2025 48),Z3816,(R Z559 u79 79)⟩,⟨Z962,(R (R Z2376 u109 109) u112 112),(R (R Z4108 u39 39) u103 103),Z962⟩,⟨(R Z1259 u17 17),(R Z2911 u128 128),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),Z1643,Z3495,(R u15 Z317 15)⟩,⟨Z616,Z2117,Z3875,Z616⟩,⟨Z1063,Z2623,Z1063,Z1063⟩,⟨(R u59 Z1351 59),Z2994,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨Z405,(R (R Z1795 u97 97) u103 103),Z3596,Z405⟩,⟨(R Z694 u16 16),(R u111 (R u107 Z2201 107) 111),Z3936,(R Z694 u16 16)⟩,⟨Z1132,(R (R Z2699 u84 84) u114 114),Z1132,Z1132⟩,⟨Z1404,(R u59 Z3074 59),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,(R Z3097 u64 64),(R u65 Z24 65)⟩,⟨(R u1 Z426 1),(R u98 Z1828 98),Z3618,(R u1 Z426 1)⟩,⟨Z713,(R (R u107 Z2220 107) u123 123),(R (R Z3949 u39 39) u103 103),Z713⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z172,(R (R Z1495 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),Z172⟩,⟨(R u15 Z517 15),(R u34 Z1918 34),Z3759,(R u15 Z517 15)⟩,⟨Z820,(R (R (R u45 Z2300 45) u47 47) u61 61),Z4048,Z820⟩,⟨Z1216,(R (R Z2880 u55 55) u64 64),Z1216,Z1216⟩⟩,⟨⟨Z275,Z1536,Z3412,Z275⟩,⟨Z597,Z2056,Z3831,Z597⟩,⟨(R (R Z967 u81 81) u84 84),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z4113 u39 39) u103 103),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2948,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1656 u95 95) u128 128),Z3536,(R (R Z351 u79 79) u103 103)⟩,⟨(R u45 Z628 45),(R u34 Z2137 34),Z3901,(R u45 Z628 45)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2642 u119 119) u123 123),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1375,(R (R Z3016 u90 90) u114 114),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1441 u84 84) u90 90),Z3117,(R u1 Z99 1)⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),Z3639,(R u65 Z446 65)⟩,⟨Z720,(R u48 Z2240 48),Z3958,Z720⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2776 u22 22) u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1500,Z3318,Z194⟩,⟨Z541,(R u98 Z1938 98),Z3763,Z541⟩,⟨(R (R Z828 u79 79) u112 112),(R u48 (R u45 Z2331 45) 48),Z4061,(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1223 86),Z2897,(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1546 86),Z3460,(R u86 Z287 86)⟩,⟨Z605,(R (R Z2062 u103 103) u112 112),Z3856,Z605⟩,⟨(R (R Z1044 u17 17) u22 22),Z2488,Z4157,(R (R Z1044 u17 17) u22 22)⟩,⟨(R u18 Z1297 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z388,(R u98 Z1735 98),Z3543,Z388⟩,⟨Z650,(R u98 Z2154 98),Z3912,Z650⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2678,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u59 Z3025 59) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1447,(R (R Z3122 u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z455,Z1852,Z3703,Z455⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u107 Z2253 107),(R (R Z4022 u39 39) u103 103),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨Z1190,(R u86 Z2788 86),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z227 65),Z1510,Z3327,(R u65 Z227 65)⟩,⟨(R u107 Z548 107),(R u98 Z1949 98),Z3803,(R u107 Z548 107)⟩,⟨(R Z941 u17 17),(R u48 Z2345 48),Z4073,(R Z941 u17 17)⟩,⟨Z1235,(R (R Z2907 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z300,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3467,Z300⟩,⟨Z613,(R u107 Z2093 107),Z3868,Z613⟩,⟨(R u86 Z1057 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4164,(R u86 Z1057 86)⟩,⟨Z1341,Z2978,Z1341,Z1341⟩⟩,⟨⟨Z402,(R u107 Z1780 107),Z3589,Z402⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2163 98),(R (R Z3928 u39 39) u103 103),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2695 u84 84) u114 114),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1399,(R u59 (R Z3042 u43 43) 59),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1473 u31 31) u61 61),(R (R Z3201 u61 61) u64 64),(R u65 Z127 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3739,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2265,Z4035,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1202,(R u86 Z2795 86),Z1202,Z1202⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z3339,(R u65 Z237 65)⟩,⟨Z565,(R u48 Z2026 48),Z3823,Z565⟩,⟨Z963,(R (R Z2377 u109 109) u112 112),(R (R Z4109 u39 39) u103 103),Z963⟩,⟨Z1273,Z2912,Z1273,Z1273⟩⟩,⟨⟨Z329,Z1646,Z3496,Z329⟩,⟨Z617,(R u34 Z2119 34),Z3878,Z617⟩,⟨Z1064,Z2624,Z1064,Z1064⟩,⟨(R u59 Z1357 59),Z2997,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨Z406,(R u34 Z1810 34),Z3613,Z406⟩,⟨(R Z695 u16 16),(R u111 (R u107 Z2203 107) 111),Z3938,(R Z695 u16 16)⟩,⟨(R Z1150 u31 31),(R (R Z2721 u55 55) u61 61),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1406,(R u59 Z3075 59),Z1406,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1427,Z3111,(R u65 Z25 65)⟩,⟨(R u65 Z437 65),(R u98 Z1829 98),Z3619,(R u65 Z437 65)⟩,⟨Z715,Z2223,Z3955,Z715⟩,⟨Z1167,(R (R Z2752 u119 119) u125 125),Z1167,Z1167⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1496 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z518 15),(R u98 Z1932 98),Z3760,(R u15 Z518 15)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R u45 Z2302 45) u47 47) u61 61),Z4049,(R (R Z825 u79 79) u112 112)⟩,⟨Z1217,(R (R Z2881 u55 55) u64 64),Z1217,Z1217⟩⟩,⟨⟨(R u86 Z276 86),(R u86 Z1540 86),Z3452,(R u86 Z276 86)⟩,⟨Z598,(R (R Z2058 u103 103) u112 112),Z3832,Z598⟩,⟨(R u18 Z981 18),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z4154,(R u18 Z981 18)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2958,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1657 u95 95) u128 128),Z3538,(R (R Z352 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z2145 98),Z3902,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2645 u119 119) u123 123),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1381,(R (R Z3017 u90 90) u114 114),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1442 u84 84) u90 90),(R (R Z3118 u123 123) u128 128),(R u1 Z100 1)⟩,⟨(R u65 Z449 65),(R u98 Z1839 98),Z3641,(R u65 Z449 65)⟩,⟨Z721,(R u48 Z2241 48),Z3959,Z721⟩,⟨(R (R Z1181 u95 95) u119 119),Z2781,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z195 1),Z1501,Z3321,(R u1 Z195 1)⟩,⟨(R u107 Z542 107),(R u98 Z1942 98),Z3764,(R u107 Z542 107)⟩,⟨(R u18 Z891 18),(R u48 (R u45 Z2332 45) 48),Z4063,(R u18 Z891 18)⟩,⟨(R u86 Z1224 86),Z2898,(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨Z288,(R Z1549 u90 90),Z3462,Z288⟩,⟨Z607,Z2064,Z3860,Z607⟩,⟨(R u86 Z1051 86),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4160,(R u86 Z1051 86)⟩,⟨(R u18 Z1303 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z396,(R u98 Z1736 98),Z3553,Z396⟩,⟨Z652,(R u98 Z2157 98),Z3914,Z652⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2679,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3029 59) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1469 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),(R u65 Z118 65)⟩,⟨(R Z483 u2 2),(R u45 Z1872 45),Z3706,(R Z483 u2 2)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u107 Z2257 107),Z4030,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1191,(R u86 Z2789 86),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z231 65),Z1513,Z3328,(R u65 Z231 65)⟩,⟨(R u107 Z554 107),Z1955,Z3808,(R u107 Z554 107)⟩,⟨Z960,Z2374,Z4075,Z960⟩,⟨Z1248,(R (R Z2909 u119 119) u128 128),Z1248,Z1248⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3488,(R u15 Z308 15)⟩,⟨Z614,(R u107 Z2106 107),Z3873,Z614⟩,⟨(R u86 Z1058 86),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4167,(R u86 Z1058 86)⟩,⟨(R u59 Z1345 59),(R Z2989 u50 50),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨Z403,(R u107 Z1781 107),Z3591,Z403⟩,⟨(R (R Z670 u79 79) u109 109),Z2166,Z3934,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 Z1126 86),(R (R Z2696 u84 84) u114 114),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1400,Z3071,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1478,Z3220,(R u65 Z128 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1904 u97 97) u103 103) u109 109),Z3741,(R (R Z510 u66 66) u90 90)⟩,⟨Z814,Z2269,(R (R Z4038 u39 39) u103 103),Z814⟩,⟨(R u86 Z1210 86),(R u86 Z2799 86),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1530,Z3341,(R u65 Z238 65)⟩,⟨Z575,(R u48 Z2028 48),Z3826,Z575⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2378 u109 109) u112 112),(R (R Z4110 u39 39) u103 103),(R (R Z964 u81 81) u84 84)⟩,⟨Z1274,(R u59 Z2928 59),Z1274,Z1274⟩⟩,⟨⟨Z332,Z1649,Z3500,Z332⟩,⟨Z618,(R u34 Z2126 34),Z3879,Z618⟩,⟨Z1065,Z2630,Z1065,Z1065⟩,⟨(R Z1362 u31 31),Z3003,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩,⟨⟨(R u1 Z408 1),(R u34 Z1813 34),Z3614,(R u1 Z408 1)⟩,⟨(R Z697 u16 16),(R u111 (R u107 Z2207 107) 111),Z3939,(R Z697 u16 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1411,(R u59 Z3080 59),Z1411,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1430,Z3112,(R u65 Z28 65)⟩,⟨(R u65 Z440 65),(R u98 Z1836 98),Z3620,(R u65 Z440 65)⟩,⟨Z718,(R u48 Z2235 48),Z3956,Z718⟩,⟨(R (R Z1177 u95 95) u119 119),Z2753,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z524 15),(R u98 Z1936 98),Z3761,(R u15 Z524 15)⟩,⟨(R (R Z826 u79 79) u112 112),Z2329,(R (R Z4053 u39 39) u103 103),(R (R Z826 u79 79) u112 112)⟩,⟨Z1218,(R (R Z2883 u55 55) u64 64),Z1218,Z1218⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1541 86),Z3456,(R u86 Z281 86)⟩,⟨Z603,(R (R Z2059 u103 103) u112 112),Z3848,Z603⟩,⟨Z1023,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z4155,Z1023⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2959 u123 123) u125 125),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z381,(R u34 Z1723 34),Z3540,Z381⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z2148 98),Z3903,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2646 u119 119) u123 123),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u59 Z3019 59) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1444 u84 84) u90 90),(R (R Z3119 u123 123) u128 128),(R u65 Z115 65)⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),Z3668,(R u65 Z450 65)⟩,⟨Z722,(R u48 Z2242 48),Z3960,Z722⟩,⟨Z1182,Z2782,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z205 1),Z1503,Z3323,(R u1 Z205 1)⟩,⟨Z546,(R u98 Z1943 98),Z3774,Z546⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u48 (R u45 Z2333 45) 48),Z4064,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1228,Z2901,Z1228,Z1228⟩⟩,⟨⟨(R u86 Z289 86),Z1606,Z3464,(R u86 Z289 86)⟩,⟨Z608,(R u45 Z2083 45),Z3861,Z608⟩,⟨(R u86 Z1052 86),Z2525,Z4161,(R u86 Z1052 86)⟩,⟨(R u18 Z1306 18),Z2965,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z400,(R u98 Z1739 98),Z3560,Z400⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2160 98),Z3923,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2681,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1394,(R u63 (R u59 Z3031 59) 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1470 u31 31) u61 61),(R (R Z3199 u61 61) u64 64),(R u65 Z125 65)⟩,⟨Z486,(R (R Z1875 u33 33) u39 39),Z3733,Z486⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u107 Z2258 107),Z4032,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1192,Z2793,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1516,Z3335,(R u65 Z232 65)⟩,⟨(R u107 Z558 107),Z2011,Z3809,(R u107 Z558 107)⟩,⟨Z961,Z2375,Z4077,Z961⟩,⟨Z1254,(R (R Z2910 u119 119) u128 128),Z1254,Z1254⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3489,(R u15 Z314 15)⟩,⟨Z615,(R (R Z2115 u97 97) u109 109),Z3874,Z615⟩,⟨(R u86 Z1059 86),Z2594,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u59 Z1350 59),Z2992,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨Z404,(R u107 Z1792 107),Z3595,Z404⟩,⟨(R Z693 u16 16),(R u111 (R u107 Z2197 107) 111),Z3935,(R Z693 u16 16)⟩,⟨Z1129,(R (R Z2697 u84 84) u114 114),Z1129,Z1129⟩,⟨Z1401,(R u59 Z3073 59),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1479,Z3222,(R u65 Z130 65)⟩,⟨Z512,(R u34 Z1906 34),Z3756,Z512⟩,⟨Z815,(R Z2275 u112 112),Z4044,Z815⟩,⟨(R u86 Z1211 86),Z2859,(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1534 86),Z3375,(R u65 Z239 65)⟩,⟨Z581,(R u48 Z2031 48),Z3829,Z581⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z2379 u109 109) u112 112),(R (R Z4111 u39 39) u103 103),(R (R Z965 u81 81) u84 84)⟩,⟨Z1277,Z2946,Z1277,Z1277⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1654 u95 95) u128 128),Z3505,(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z621 15),(R u34 Z2131 34),Z3881,(R u15 Z621 15)⟩,⟨Z1069,Z2636,Z1069,Z1069⟩,⟨Z1369,(R (R Z3013 u90 90) u114 114),Z1369,Z1369⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1826 98),Z3615,(R u1 Z420 1)⟩,⟨Z701,(R u111 (R u107 Z2209 107) 111),Z3944,Z701⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1412,(R u59 Z3081 59),Z1412,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
