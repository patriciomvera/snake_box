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
private def s1966437 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981408) (lf 90119) (lf 90119)) (lf 1941675) (lf 7852433491) (lf 3490079)) (node (lf 13758505101) (lf 3825655847) (lf 138553297895580) (lf 3490139)) (node (lf 48929945346069) (lf 139101174472891) (lf 139104127639757) (lf 131951059927056)) (node (lf 19193348118) (lf 14564335817) (lf 66528306077785) (lf 12214362166))) (node (node (node (lf 4764917767) (lf 133057014022256) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 14564352151) (lf 3457327)) (node (lf 97317584773257) (lf 35737953558569) (lf 893029) (lf 3342697)) (node (lf 119307817394325) (lf 106115557105825) (lf 132506789224625) (lf 131951596797976)) (node (lf 811043) (lf 1679437) (lf 14020088509751603462204) (lf 12483076154))) (node (node (lf 9740205152083657170950) (lf 12953460911) (lf 16711885001) (lf 3326269)) (node (lf 10403094675) (lf 136352328261814) (lf 66528037642343) (lf 3391859)) (node (lf 50031738724379) (lf 696387) (lf 133605898215603) (lf 131951865233436)) (node (lf 127005875298439) (lf 14027432077) (lf 3326211) (lf 136352327729216))) (node (node (lf 13624254603) (lf 133602945163411) (lf 53332555817045) (lf 3342663)) (node (lf 1677910035) (lf 103366643761306) (lf 1630362445917274154) (lf 3539325)) (node (lf 51131384569883) (lf 15503794375) (lf 138554908754132) (lf 100067235512366)) (node (lf 10994736874783047434250) (lf 7583965201) (lf 3457297) (lf 16644595832)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1548429) (lf 14564368595) (lf 3227941)) (node (lf 79174434898054) (lf 11437233557518980268054) (lf 193520556802136) (lf 3375457)) (node (lf 48932092846101) (lf 12953559197) (lf 16980517101) (lf 85772107743256)) (node (lf 19193348118) (lf 15638012041) (lf 136905641107641) (lf 12214640694))) (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 1728663) (lf 3326257)) (node (lf 7674638247921714299016) (lf 66524279136281) (lf 7047274535) (lf 3506539)) (node (lf 119309428072601) (lf 106115489988768) (lf 132506722107568) (lf 10469269532)) (node (lf 827445) (lf 6241787981) (lf 139104597410012) (lf 133053390143546))) (node (node (lf 110511187435657) (lf 132504104607919) (lf 136903761928345) (lf 3473729)) (node (lf 14161207443) (lf 33539064422427) (lf 136905372803303) (lf 3252619)) (node (lf 6107127819) (lf 827477) (lf 133605831098546) (lf 12214255651)) (node (lf 126456052375686) (lf 8707854109071898132620) (lf 3514795) (lf 786499))) (node (node (lf 11476885643) (lf 133053390676114) (lf 68725718605909) (lf 3408207)) (node (lf 3691175943) (lf 35738222026805) (lf 129758144315562) (lf 9663963152)) (node (lf 88521223397525) (lf 5436416071) (lf 991287) (lf 13087653934)) (node (lf 15772016811) (lf 132505178546321) (lf 3211543) (lf 827482)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 14832836821) (lf 3162407)) (node (lf 1187857) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 10330573028832560971784) (lf 1135012671898730652) (lf 1974385) (lf 102264782405656)) (node (lf 106113677861009) (lf 7181279307) (lf 136905573990584) (lf 133053121708086))) (node (node (lf 13355835527) (lf 62125695688745) (lf 66526963769429) (lf 3424567)) (node (lf 1204243) (lf 66524816023593) (lf 128108608643239) (lf 3342701)) (node (lf 7969822186296669536392) (lf 680003) (lf 7852679251) (lf 105563585773596)) (node (lf 56628003282983) (lf 6241755149) (lf 1139544861982818492) (lf 13087801408))) (node (node (lf 1138699) (lf 16174686353) (lf 51133398212635) (lf 3178821)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 136355549880550) (lf 3449251)) (node (lf 102814874558603) (lf 1745091) (lf 112434528969722038816768052) (lf 737315)) (node (lf 7046766631) (lf 22414966854) (lf 3211529) (lf 15436636262))) (node (node (lf 15944059559947) (lf 7852171315) (lf 68725987057741) (lf 3162451)) (node (lf 100615582834823) (lf 68723570860085) (lf 68726792478797) (lf 105562780467216)) (node (lf 121508719763613) (lf 5973352521) (lf 1684412238985478198) (lf 126455514972206)) (node (lf 102816082649227) (lf 131955422724240) (lf 3244315) (lf 16241279066)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 166029477404710) (lf 14832803989) (lf 3309867)) (node (lf 88520417992845) (lf 100617260679318) (lf 133056343859394) (lf 3342691)) (node (lf 88520954929289) (lf 175926223011896) (lf 1657386792527724592) (lf 10201333784)) (node (lf 105563922038928) (lf 99740291233316286277107722) (lf 1711436585663037532) (lf 12482797626))) (node (node (lf 13745036271623) (lf 62126769446953) (lf 66526963769369) (lf 3473723)) (node (lf 3422773267) (lf 136902151184567) (lf 127558852821158) (lf 3457393)) (node (lf 1946378259) (lf 1728707) (lf 13651113095330339110962) (lf 10469769244)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 3219847) (lf 126456722931776))) (node (node (lf 5033517067) (lf 32439284424723) (lf 1558296054712647706) (lf 3293509)) (node (lf 117108525703317) (lf 102816351084699) (lf 1925227) (lf 3391869)) (node (lf 102264984453258) (lf 116561924391106) (lf 139104664576213) (lf 16107044899)) (node (lf 1400875) (lf 6510223433) (lf 3195149) (lf 16107724912))) (node (node (lf 10537246859) (lf 7852236853) (lf 139103053717661) (lf 3277145)) (node (lf 12282159239) (lf 68723839311901) (lf 13429788193594314358860) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 8121131065) (lf 136351119769646)) (node (lf 1053944579064422538) (lf 16309182611) (lf 3359007) (lf 15435874400))))) (node (node (node (node (node (lf 155655) (lf 16912449632) (lf 155655) (lf 155655)) (lf 1548465) (lf 6241853525) (lf 3522847)) (node (lf 13758603405) (lf 3825655831) (lf 138553297830044) (lf 3539291)) (node (lf 31337759301641) (lf 12685107357) (lf 16980484331) (lf 133050571571216)) (node (lf 19193348118) (lf 15638077641) (lf 66527500640313) (lf 13087719478))) (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 1777863) (lf 3506479)) (node (lf 114909770817673) (lf 35737953558553) (lf 958565) (lf 3359083)) (node (lf 101715094446217) (lf 106115288670369) (lf 132506990739664) (lf 133051108442136)) (node (lf 434211) (lf 5436448843) (lf 139104664527069) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 11879702673) (lf 14564270233) (lf 3350935)) (node (lf 12013707411) (lf 136351858475160) (lf 66528037642313) (lf 3277173)) (node (lf 3959644179) (lf 630857) (lf 134156727894226) (lf 133051376877596)) (node (lf 100067236438150) (lf 15906611405) (lf 3350935) (lf 138551351017536))) (node (node (lf 10403045515) (lf 133603213598867) (lf 53332555817037) (lf 3244363)) (node (lf 1677910023) (lf 846779546229620890) (lf 1630361895557480490) (lf 3383707)) (node (lf 10478164998020038606868) (lf 15503777927) (lf 138555110105300) (lf 102266258800686)) (node (lf 10994736881380117200906) (lf 62128917192781) (lf 3490065) (lf 16912449603)))) (node (node (node (node (lf 1138823) (lf 16643981413) (lf 1138823) (lf 1138823)) (lf 1941693) (lf 14832804051) (lf 3260709)) (node (lf 95667176464522) (lf 101717107957927) (lf 193520556802128) (lf 3408225)) (node (lf 48932092846089) (lf 16980123837) (lf 16175177933) (lf 10200834072)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 136904835801273) (lf 126456051843126))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 1630359) (lf 3162419)) (node (lf 7674638256168252850316) (lf 35737953542169) (lf 6913024071) (lf 3539307)) (node (lf 6789122479188201341064) (lf 106115221553312) (lf 1085497268139327664) (lf 95667980976156)) (node (lf 1315106070263562274) (lf 7315529805) (lf 139104597409980) (lf 136351925076026))) (node (node (lf 109960827576454) (lf 132503030849681) (lf 1117012018828214424) (lf 3506497)) (node (lf 12013756563) (lf 11584825526706189451290) (lf 132506789404873) (lf 3277175)) (node (lf 6107389979) (lf 11953940565911115726914) (lf 2007157) (lf 12482723875)) (node (lf 3288670247) (lf 183623811153990) (lf 3547567) (lf 1597536))) (node (node (lf 13624369291) (lf 3825639475) (lf 68725718605853) (lf 3457359)) (node (lf 10256632912558071889926) (lf 35738222026781) (lf 129207784521898) (lf 95667175669776)) (node (lf 121506840682651) (lf 5973286983) (lf 942183) (lf 11677679662)) (node (lf 12550758539) (lf 131955422757064) (lf 3277079) (lf 15435874394)))) (node (node (node (node (lf 1597579) (lf 133056342933606) (lf 1597579) (lf 1597579)) (lf 1360113478899417126) (lf 16443449557) (lf 3211559)) (node (lf 1225023080250834952) (lf 101167352135846) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 88520954929301) (lf 1581121) (lf 1657386792527921232) (lf 105563317338136)) (node (lf 88521156264080) (lf 7181393995) (lf 136904768684216) (lf 136351656640566))) (node (node (lf 11208417415) (lf 35737416622097) (lf 53332287332377) (lf 3211577)) (node (lf 1812127763) (lf 66524816023577) (lf 128108608413863) (lf 3285391)) (node (lf 7969822190145161576584) (lf 811075) (lf 64329148424243) (lf 10469531676)) (node (lf 30239724199943) (lf 7315496973) (lf 3162371) (lf 12885639232))) (node (node (lf 5033271307) (lf 132504104607889) (lf 50033349713947) (lf 3195205)) (node (lf 1220629) (lf 1414162721943142426) (lf 131957033582792) (lf 3187075)) (node (lf 85772310036618) (lf 1679561) (lf 112434676557187076642734132) (lf 786467)) (node (lf 3825606697) (lf 1712209) (lf 3227913) (lf 15704342595))) (node (node (lf 1207006482650996746) (lf 4094107701) (lf 53332555702301) (lf 3277139)) (node (lf 10268893319) (lf 68723570860061) (lf 68727060930637) (lf 9664225296)) (node (lf 6936696433977169445004) (lf 7047159881) (lf 2039929) (lf 128654538260526)) (node (lf 129205167055019) (lf 1728595) (lf 3375389) (lf 16643981402)))) (node (node (node (node (lf 2617319431) (lf 133056611369066) (lf 2617319431) (lf 2617319431)) (lf 166029410254886) (lf 16443416725) (lf 3326251)) (node (lf 88520417992841) (lf 1515577) (lf 133056612294850) (lf 3178857)) (node (lf 101715631349911) (lf 175926223011888) (lf 1657386792259289136) (lf 10201374744)) (node (lf 319523) (lf 129206375243915) (lf 1711436585663037500) (lf 13087752250))) (node (node (lf 22541666164743) (lf 62126769446929) (lf 12691900403601361141784) (lf 3506491)) (node (lf 5570256915) (lf 136901614297241) (lf 127558852591782) (lf 3482023)) (node (lf 1946378251) (lf 1859779) (lf 134706483716307) (lf 10469810204)) (node (lf 100617059360903) (lf 13758980237) (lf 3227907) (lf 128655746220096))) (node (node (lf 9814001136677395988491) (lf 92487031301390908245950482) (lf 1558296054712582170) (lf 3342661)) (node (lf 116558434312338) (lf 846779546229620890) (lf 59930564976683) (lf 3416479)) (node (lf 1286173) (lf 1630279) (lf 139104933028053) (lf 16241279011)) (node (lf 32438747488267) (lf 7583965257) (lf 3244301) (lf 16241279043))) (node (node (lf 13758472331) (lf 1499191) (lf 139103053652125) (lf 3359067)) (node (lf 819738705199775878) (lf 11658900734477227950108) (lf 139104396091627) (lf 9664503824)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 8121032793) (lf 138550143057966)) (node (lf 1450155) (lf 1089987672217763986) (lf 3408159) (lf 15704342624))))) (node (node (node (node (node (lf 286727) (lf 15435874405) (lf 286727) (lf 286727)) (lf 1450125) (lf 7852466261) (lf 3178789)) (node (lf 96216999387275) (lf 3691405335) (lf 53332555800657) (lf 3244381)) (node (lf 48929945346057) (lf 16980091067) (lf 15906726093) (lf 136349106503696)) (node (lf 2342938) (lf 14027399305) (lf 136905641238745) (lf 12214550582))) (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (lf 96768768688270) (lf 1777815) (lf 3522863)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 1892455) (lf 3391851)) (node (lf 119309428007061) (lf 106115490054320) (lf 132506990739632) (lf 136349643374616)) (node (lf 434217) (lf 6241755211) (lf 139104664527037) (lf 128655343566906))) (node (node (lf 110510650499207) (lf 16174686383) (lf 16711884953) (lf 3375425)) (node (lf 10403111059) (lf 136352328261784) (lf 66528037642281) (lf 3309941)) (node (lf 6107127827) (lf 827465) (lf 134156727894194) (lf 136349911810076)) (node (lf 126456052433063) (lf 14832738445) (lf 3449251) (lf 737347))) (node (node (lf 11476787339) (lf 102266796662930) (lf 68725987057755) (lf 3342667)) (node (lf 3691192343) (lf 102816283967642) (lf 129758144512202) (lf 83572547584016)) (node (lf 10478164998020038606860) (lf 1035937878814244998) (lf 991347) (lf 105564793733166)) (node (lf 12550791339) (lf 62128917192721) (lf 3522833) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 1941645) (lf 16443416787) (lf 3309861)) (node (lf 95667176464518) (lf 101717107957911) (lf 193520556769360) (lf 3473761)) (node (lf 10330428896601853558792) (lf 139101174472861) (lf 16980484301) (lf 95667712540696)) (node (lf 106113677893785) (lf 1663051) (lf 136905574121688) (lf 128655075131446))) (node (node (lf 10134610055) (lf 35737416622121) (lf 118761350283414) (lf 3309875)) (node (lf 7674638256168252850312) (lf 66524816023605) (lf 6912794663) (lf 3244397)) (node (lf 7969714099905612644488) (lf 581699) (lf 1990771) (lf 100066027552796)) (node (lf 1368103) (lf 5436448781) (lf 139104597278908) (lf 138550948364346))) (node (node (lf 109961364447366) (lf 12953460881) (lf 51133398278219) (lf 3522881)) (node (lf 14161240211) (lf 1414163272303001642) (lf 136904835915977) (lf 3309943)) (node (lf 85232590957988797898440714) (lf 1646787) (lf 68727597867123) (lf 12885426211)) (node (lf 3825541159) (lf 22415016010) (lf 3383707) (lf 1597541))) (node (node (lf 13624500363) (lf 4094074931) (lf 68725987057749) (lf 3490127)) (node (lf 100615582834835) (lf 68723839311931) (lf 1941613) (lf 100065222246416)) (node (lf 121508719730843) (lf 7047028807) (lf 942135) (lf 11677728814)) (node (lf 15772115115) (lf 114912656949392) (lf 3424537) (lf 15704342618)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 14564368533) (lf 3162411)) (node (lf 1225023082331250700) (lf 101167352135830) (lf 133606435250403) (lf 3162467)) (node (lf 84122774184073) (lf 35738222010417) (lf 1657386792527921200) (lf 13087473688)) (node (lf 105563922071704) (lf 6107521035) (lf 2072701) (lf 138550679928886))) (node (node (lf 13356032135) (lf 62126769446959) (lf 66526963769417) (lf 3359035)) (node (lf 3422740499) (lf 94300641405253634983526424) (lf 127008828350631) (lf 3375473)) (node (lf 7969822190145161560200) (lf 1630403) (lf 7718330451) (lf 13087506460)) (node (lf 56628540203047) (lf 14027432139) (lf 3187075) (lf 12885688384))) (node (node (lf 2885902347) (lf 1466419) (lf 1558296054712647754) (lf 3227973)) (node (lf 10182981059645553156114) (lf 103916399648939) (lf 136355080093896) (lf 3219847)) (node (lf 102265051635858) (lf 1745097) (lf 139104933028083) (lf 15435874339)) (node (lf 7046832169) (lf 6510223437) (lf 3457291) (lf 15705071722))) (node (node (lf 1207006483456303114) (lf 7852204085) (lf 68725987057693) (lf 3293523)) (node (lf 12282175639) (lf 35738221977629) (lf 13429734148749317144652) (lf 13087408144)) (node (lf 8117288054694580748428) (lf 5973286921) (lf 8121131113) (lf 131953073193006)) (node (lf 129204361715851) (lf 12470512450370236071954) (lf 3391773) (lf 16912449626)))) (node (node (node (node (lf 4764803079) (lf 136355146301546) (lf 4764803079) (lf 4764803079)) (lf 97318524510351) (lf 9003002018649834406036) (lf 3359023)) (node (lf 114909770817679) (lf 35737953558581) (lf 827491) (lf 3211625)) (node (lf 119307817394327) (lf 175926222979120) (lf 132507057856721) (lf 126454038577176)) (node (lf 352291) (lf 112163810721930) (lf 1711436585662906428) (lf 12482986042))) (node (node (lf 40133852274697) (lf 11216124826914795094032) (lf 16711885013) (lf 3522875)) (node (lf 5570453523) (lf 136902151184537) (lf 127008761233574) (lf 3506545)) (node (lf 3959660571) (lf 598083) (lf 134706483716275) (lf 126454307012636)) (node (lf 127005875364007) (lf 14832771277) (lf 3260675) (lf 131954281152576))) (node (node (lf 9597722763) (lf 102816619585683) (lf 1558295504352788506) (lf 3162439)) (node (lf 116558702747794) (lf 103366643826858) (lf 1630362445917470794) (lf 3473789)) (node (lf 33537051025429) (lf 6912811079) (lf 138555110105330) (lf 16643981347)) (node (lf 58827831894059) (lf 7584096337) (lf 3293453) (lf 16241942642))) (node (node (lf 10537279629) (lf 3825655859) (lf 138553297895628) (lf 3391835)) (node (lf 1253401) (lf 12953559227) (lf 132507057873101) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 8121032761) (lf 102266795671606)) (node (lf 1548459) (lf 1744981) (lf 3440927) (lf 16107044960))))) (node (node (node (node (node (lf 548871) (lf 16107044965) (lf 548871) (lf 548871)) (lf 1941681) (lf 7852433429) (lf 3195173)) (node (lf 96216999387271) (lf 3691307031) (lf 1585320401323098192) (lf 3318163)) (node (lf 48932092846103) (lf 139100906021021) (lf 139104396091597) (lf 138548129792016)) (node (lf 2342934) (lf 15638143177) (lf 136905641238713) (lf 12214599734))) (node (node (node (lf 10134560903) (lf 136355683172466) (lf 10134560903) (lf 10134560903)) (lf 96768768655502) (lf 1728711) (lf 3244337)) (node (lf 7674566190327676371080) (lf 31339772715033) (lf 7047274567) (lf 3457387)) (node (lf 101715631349897) (lf 106115490054304) (lf 132506990543024) (lf 138548666662936)) (node (lf 827433) (lf 7315497035) (lf 139104664395965) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 136903762026649) (lf 3408193)) (node (lf 12013723795) (lf 1531963) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 3959644171) (lf 827469) (lf 134156727763122) (lf 138548935098396)) (node (lf 126455515504774) (lf 15906480269) (lf 3482023) (lf 1597530))) (node (node (lf 13624270987) (lf 133053122240658) (lf 53332555816989) (lf 3359055)) (node (lf 3691175955) (lf 1548349) (lf 129758144512170) (lf 85771570872336)) (node (lf 10478164998020038557708) (lf 1646665) (lf 991335) (lf 11677491246)) (node (lf 11745452171) (lf 132505178579089) (lf 3326229) (lf 786522)))) (node (node (node (node (lf 1597575) (lf 128658296356966) (lf 1597575) (lf 1597575)) (lf 1062952877965000844) (lf 14295916693) (lf 3326245)) (node (lf 95667109314694) (lf 101717107859607) (lf 1859683) (lf 3490145)) (node (lf 10330573028832560988180) (lf 16980091037) (lf 1135039063399416012) (lf 100065759117336)) (node (lf 106113677893777) (lf 6107537483) (lf 136905574121656) (lf 131953610063926))) (node (node (lf 11208351879) (lf 26941189333009) (lf 1777753) (lf 3326259)) (node (lf 7674638256168252833928) (lf 35737953443865) (lf 128108608643271) (lf 3309933)) (node (lf 7969822190145161576596) (lf 614467) (lf 7852679267) (lf 102265050841116)) (node (lf 30239724216359) (lf 7315628109) (lf 139104060407996) (lf 12885450816))) (node (node (lf 109961364504713) (lf 16174817457) (lf 51133398278171) (lf 3547567)) (node (lf 14161436819) (lf 1414163272303001626) (lf 136905372803273) (lf 3342711)) (node (lf 102814874558611) (lf 1679555) (lf 68727597867061) (lf 1597475)) (node (lf 2751782921) (lf 22415016006) (lf 3178761) (lf 15435874371))) (node (node (lf 7453250302387237781643) (lf 3557187605) (lf 53332555767837) (lf 3539279)) (node (lf 10268893331) (lf 33539064504349) (lf 68727060930667) (lf 102264245534736)) (node (lf 103914654638221) (lf 4899528713) (lf 843831) (lf 11677769774)) (node (lf 15771984011) (lf 131955422757008) (lf 3522841) (lf 16107044954)))) (node (node (node (node (lf 106662426919046) (lf 138553901154406) (lf 106662426919046) (lf 106662426919046)) (lf 166029477404714) (lf 16443482325) (lf 3244331)) (node (lf 1225023082331250696) (lf 101167352037526) (lf 128658297348290) (lf 3309923)) (node (lf 101715094462613) (lf 1441187618913452080) (lf 13577312604388730732592) (lf 10201284632)) (node (lf 105563922071696) (lf 7181262859) (lf 68726792364093) (lf 105565599039546))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 53332287234073) (lf 3391803)) (node (lf 5570224147) (lf 106115288719513) (lf 127558852821190) (lf 3408241)) (node (lf 1269787) (lf 1663171) (lf 7718199347) (lf 10469720092)) (node (lf 56628003266567) (lf 14832738507) (lf 3195139) (lf 12885729344))) (node (node (lf 5033385995) (lf 32439284441139) (lf 12765561280206010400794) (lf 3260741)) (node (lf 86321931657363) (lf 103916399648923) (lf 136355549880520) (lf 3375485)) (node (lf 102265051635850) (lf 1745101) (lf 136905641320661) (lf 15704342563)) (node (lf 7046897705) (lf 7583965261) (lf 3178765) (lf 16107044931))) (node (node (lf 9731940491) (lf 4094074901) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 12282159251) (lf 68723839311925) (lf 13429788191944845590604) (lf 9664413712)) (node (lf 8117414157133615939732) (lf 7047028745) (lf 8121131097) (lf 133052584837166)) (node (lf 129205167022219) (lf 16309199059) (lf 3522845) (lf 827488)))) (node (node (node (node (lf 2617434119) (lf 138554169589866) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 1777875) (lf 3408175)) (node (lf 114909770817677) (lf 31339772813337) (lf 860261) (lf 3309929)) (node (lf 101715631349909) (lf 106115557171377) (lf 132507057660081) (lf 128653061865496)) (node (lf 417827) (lf 128656485138570) (lf 1711436585126035516) (lf 12483035194))) (node (node (lf 9740205152083120300038) (lf 11216124835161333628944) (lf 14564368537) (lf 3277117)) (node (lf 10134659219) (lf 105565532897432) (lf 1908841) (lf 3539313)) (node (lf 6107144219) (lf 630851) (lf 134706483585203) (lf 128653330300956)) (node (lf 127005338427527) (lf 15906513101) (lf 3293443) (lf 133053792796736))) (node (node (lf 10403029131) (lf 133603213631667) (lf 1810525) (lf 3211591)) (node (lf 1237015) (lf 103366643826842) (lf 1630362445917470762) (lf 3506557)) (node (lf 33537051025421) (lf 12027736542807803314182) (lf 136355885498580) (lf 16912449571)) (node (lf 10994520702000933650442) (lf 6510223377) (lf 3326221) (lf 16643981379))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 121510263619740) (lf 3473755)) (node (lf 31337759301653) (lf 106115557187741) (lf 16175177963) (lf 128652524994576)) (node (lf 19193348118) (lf 13490512009) (lf 8120901689) (lf 105565330604086)) (node (lf 1400973) (lf 5973385299) (lf 3473695) (lf 16241279072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b637c82370ed9 0x1d92417c4a109ed 0x1bc2418c2370476 0x20c641886eb046a) (w 0xd62419c3dd0795 0x1b8c2fc48358702 0x60c41cc645106f 0x20f621c871c9077)) (q (w 0xc6a41fc6e30c89 0x10e439048419072 0x60a421c8230ffa 0x172c32648458296) (w 0x1fe2423c31d0c9b 0x192a41ec815107a 0x2126300831d0b92 0x12da425c13705bd))) (q (q (w 0x110c1ac484d892a 0x213e371861c8887 0x61c428c8370d11 0x2156371863490a7) (w 0xf9437e48578d12 0x1a1c30648599022 0x216e1a581ab0cb2 0xa5242ec83f0c39)) (q (w 0xed441a485f8536 0x218e37186b490c3 0x1522432c3c906b1 0x172c30148678196) (w 0x195436486ac90d3 0x178a27bc34b09ee 0x7cc11445e38d22 0x21b60ec82e090d7)))) (q (q (q (w 0x18740c28217026e 0xa5a437c5cd0bf2 0x1392438c0f10376 0x213c35a48738a76) (w 0x21de11a831c90eb 0x21e63f784670e81 0x21ee31086bb0bfd 0xa6243ec0df0529)) (q (w 0x52c0c2487f835a 0x159c2b4878a9103 0x1e4c2b788149107 0x77410b48859106) (w 0x12342c1851a910f 0x191434486b5063a 0x222613180168b07 0x159c3f884950fd5))) (q (q (w 0x1b4c315488b8aca 0x18ae0d5825b0c0a 0x166a446c2ed062d 0x132447c54f05e2) (w 0xd840e348918052 0xde41b24893806a 0x225e1228524912b 0x2266112806709d1)) (q (w 0x226e0f4824509fe 0x212a44ec87b0309 0x17fc18c818505ce 0x18842e685c70c8a) (w 0x3940c3461d8c3a 0x7f410085aa9097 0x228642a8644913f 0x228e1768319059a))))) (q (q (q (q (w 0x148a452c18d0f69 0x6f425c48a789f6 0x1dfc3dc84c91153 0x22ae3e087bd0eca) (w 0x151a456c4450b25 0x13ec27248af8aaa 0xc6c41c81869163 0x1f0c17f87ac9167)) (q (w 0xc341838796916b 0x1b6c34548b5916a 0x22e624588b78db2 0x16e62dc86770875) (w 0x1a3a33bc5cd0dad 0x22f632588bb8d22 0x1aec33548bf8916 0x19b6348866c8cd7))) (q (q (w 0x171431848c18c46 0x17e633b85f88b8b 0x604318c8510915 0x1b6436d86468303) (w 0x230e371867a8cef 0x172431d48c58d12 0x232636d8636918f 0x231c34048cb8bf6)) (q (w 0x23363e38016918f 0x233e3ce814f02a2 0x5a468c8c30dad 0x1ec400b47e58fca) (w 0x23563e5801691a7 0xcaa46bc79b002d 0x236e19388d98406 0xc2c2d782070651)))) (q (q (q (w 0x110e21f844291bb 0xc6a46fc1bd0445 0x171c31048e1917a 0x238e32482190c43) (w 0x5560ab801102a9 0x1afa0abc255059d 0x5a472c51b0b96 0x172c31248e78f06)) (q (w 0x23ae0f3822491d3 0xc2c476c2410651 0x23c60de829891df 0x1802479c6db0db1) (w 0x11142c848f58b92 0x23e615e855511ef 0x1e1c3da82a51001 0x18cc36a860691f7))) (q (q (w 0x1a3c24548fd8356 0x172431148ff8b92 0xd2a300c6010432 0x170c30749018ca2) (w 0x18c11445c38356 0x32c14580170c1f 0x240e0f282e105ba 0xb72482c5550b21)) (q (w 0x241e17e832503f6 0x242616f806905b9 0x88a485c84f0d11 0x7cc274490d83e6) (w 0x24462b287be921f 0x15a43e049138f82 0x15a440049158efe 0x122c48cc787122f)))))) (q (q (q (q (q (w 0x15122e4c5c90d1e 0x1254273491b8aaa 0x247e471831a923b 0x1a24490c6e30ccd) (w 0x122c492c3cf1247 0x24a636d867c924f 0x24ae40b84c91049 0xf3c496c66b0bfd)) (q (w 0x24c62838526925f 0xc2c499c24f0651 0xd2c2dc8652926b 0x24de0de84ba8b73) (w 0x1d1a49cc1bd0451 0x1cf249dc2ed05d6 0x1ea249ec7a305d6 0x1dea49fc74305d6))) (q (q (w 0x207a4a0c72b05f2 0x12f24a1c73f05f2 0x61a4a2c3350676 0x23f415a49479092) (w 0xb824a4c80b11fb 0x5a307c1f10c1e 0x4fc3f3494b8ed2 0x7c4112494d8e72)) (q (w 0x86443d8186929f 0x11ec187817a92a3 0x14941c184d492a7 0x97414a49558a4e) (w 0xe1c29440ed81da 0x171c35c49578702 0x1ac274849a92b3 0x11ac3f3495b8026)))) (q (q (q (w 0x13a24aec7391006 0x1a8a4afc1fd0416 0x77416849618dc6 0x8cc18e496385e6) (w 0x259e471831c92cb 0x1a8a4b4c4ed0a49 0x97416f496b907e 0x167433b831892db)) (q (w 0x1e140da87ea92df 0xc6445082ce92e3 0x25d636985b292e7 0x25de0d580090c0a) (w 0x149a360c6db0d81 0x217418d49798456 0x8cc176885d842e 0x16d42d9800892f7))) (q (q (w 0x16d635184e08b67 0x16d2351c8f30d6d 0x1b6c30f45b58b9a 0x1c9231bc6370b9b) (w 0xb4235bc2a3054a 0x7743bc497d9142 0xa943b2497f8f56 0xb9c43649818ec2)) (q (w 0x172e2e5863c90db 0x1b5a31ec2f30b39 0x11d42cc498390aa 0x1a403584ea930b) (w 0x149c1c183ec930f 0x19c27549898a4a 0xa9418e498b80ca 0x263e27d84e6931b))))) (q (q (q (q (w 0x146c333c8630ccd 0x171e2e3864890c7 0x1ae24c8c41708fd 0x13ec2d445c78b8e) (w 0x2656209855e9327 0x8924cbc6bb0d4d 0x13824ccc1fd0406 0x1b6c352499b83ba)) (q (w 0x267e27685ae933b 0x148a4d0c5cb0599 0x21d410b49a38996 0x17362e686a490eb) (w 0x19c2352c4170b5d 0x16b2338c6510da6 0x8cc38049a58602 0x84411a89a78eea))) (q (q (w 0x269e41889a69353 0x1f024d5c4ef0b3d 0x13bc28c42a98552 0x26be2088358935b) (w 0x25e24d8c4d50a45 0x7743cb497989da 0x26d620583589367 0x16324dbc5610b19)) (q (w 0x164a4dcc4bf0a96 0x134c2c649bb897e 0x18964728624937b 0x5a472c1c70531) (w 0x25d432849bf8e2a 0x25da4bac34b0012 0x158a4e0c25704b2 0x260c16645a78b4e)))) (q (q (q (w 0xb0c19349c38b3a 0x271e12f8298938b 0xb824e4c25f05c9 0x104c2d449cb85fa) (w 0x23864708488939b 0x120624083570905 0x1af2241c3e50919 0x7b417249cf8d22)) (q (w 0x105c2a149d184be 0x3dc07c801693a7 0x101c1d9885a93ab 0x16742cf82ad0562) (w 0x1b5c18c816302ca 0x12221d9c6450be6 0x1522203c18310a2 0x12d424c45f384be))) (q (q (w 0x276636d85fa93af 0x276e1c7839512e9 0xece17c813f0765 0x27761c183790975) (w 0x16a24efc4950a85 0xbe418c49e18416 0x279629f855e93c7 0x279e1e68923090d)) (q (w 0x13bc26e49e987ba 0xac1bf804c93d7 0x27be264852893db 0x1e524f8c18d064d) (w 0x276433e49f385da 0x52c22d884513b3 0xe4c09f845a93eb 0x14a4103852293ef))))))) (q (q (q (q (q (q (w 0x27ee35d867e93f3 0x138c22a86a78d4e 0x79c00b49fd8726 0xd62500c1bf13ff) (w 0x280e4ab85250a16 0x614428c8510919 0x60a503c3df140b 0xcdc1ce4a09827a)) (q (w 0x2ac012804c9417 0x119422d4a0d815e 0x28464628488941f 0x273c3474a1388b2) (w 0x273e11c85148d1f 0x273a50ac25f0a89 0x140c2b149cf898a 0x286627f84d6942f))) (q (q (w 0x164450c4a1b8aae 0x150c2a284090516 0x117250cc3591436 0x144c0a586b913f6) (w 0x1db44e883dd0ec6 0x150a35cc76b07e6 0x13343ba86b9142e 0x70c50c83550996)) (q (w 0x1da425b84bd097e 0xc6235cc4ed092a 0xbfc17387651302 0x1d8c39589d105c2) (w 0x19ec507814b027e 0x1b5c36d86e30c8e 0x1dec23285990db2 0x152c2ab85590ef2)))) (q (q (q (w 0xd842a1876d06b2 0x13b43b586b9084e 0x139c1c6839b00d6 0x1ae624a876909d6) (w 0x10b24c0c2e705c1 0x13fc4de49d1887a 0x60a4fdc557087a 0xf742894a1790a2)) (q (w 0x155c4ef89fa9433 0x28760fb89c893f7 0x287e3bc85670ee1 0x7bc35c4a2193f6) (w 0x288e1ec848c8d73 0x1dd235cc6b91441 0x159c3bc4a2587ba 0x28a63458488944f))) (q (q (w 0x27ee4fd85690ef1 0x10b2515c20109d5 0x104c516c9d506ca 0x27ec3b082610a8e) (w 0x1ae400b8a2b092a 0x1da435c839d0ed2 0xc1c39546b986ae 0x28be17f89f093f7)) (q (w 0x27c232dc65b0695 0xd425c4a31861a 0x12542a18a1b096e 0x167a35cc6b91442) (w 0xf4c24546778cee 0x1632510c6891437 0x22dc2cc4a338a3a 0x28de0fb8888946b))))) (q (q (q (q (w 0x278a51cc3d30795 0xb3a51dc6930c9a 0x1a3c2434a3d85e6 0x167a520c513147f) (w 0x1d8a36cc6db0db2 0x199c2894a4385ba 0x12fc2178592948b 0x29261ee8518948f)) (q (w 0x71a525c42f0911 0x293614982950066 0x1ae4527c50506b1 0x231424546b98ed2) (w 0xb9c1768a4294a3 0x1a5436986509487 0xfdc52746518696 0xa5235cc6b90ed2))) (q (q (w 0x27842d64a4f8192 0x195632a834a93c3 0x294e28986a30b31 0x12da52ac57b0aee) (w 0x12fc2894a5789ae 0x296e264858c94b3 0x16a252ec14b0ec5 0x1a242454a5f8aaa)) (q (w 0x7641c684e894c3 0x151c2c4829494c7 0x299e0a582d294cb 0x299412a8a370ec6) (w 0x1dac3b48365085a 0x7643b8856f0ec2 0x299401a842c94d3 0x1d92535c25f138e)))) (q (q (q (w 0x95417682950572 0x1d8c0a582d305a2 0x1d843b58a6914d6 0x29a60ec87710ade) (w 0x2982536c2bb052d 0x29a431ac6350dc6 0x29a63b5876d08ca 0x13a453481ef13a9)) (q (w 0x1db41ee86b90ed2 0x1dc42b787610eea 0x5c1308a6494df 0x10b2516c9d5145a) (w 0x121c419842f06b6 0x1b8c36d86890cd2 0x52c22d867b0cfa 0x27545168a6b0ec6))) (q (q (w 0x1194537838d0736 0x1db41ee876b0ed2 0x1dc42b787610eea 0x76442b82cc8cfb) (w 0x10bc2748763090e 0xedc173825504be 0x16ac2a389bd08be 0x19f43bd855514be)) (q (w 0x1dc435c856f0ec2 0xd643ba876d07ba 0x4dc22d467d8ed2 0x215e2a5859c8dc7) (w 0xd2a516c14b08b5 0x19f450f46598cb2 0x287e2b185428cfb 0x299607a82b70529)))))) (q (q (q (q (q (w 0x257a535c3e70a4d 0x297c2d58a6f876e 0x180c0c34a718aaa 0x122a301c64f01be) (w 0xf7c539c3cd1246 0x13a4375838d14eb 0x29de29381fb04a2 0x27540c081f714b9)) (q (w 0xed42748a6901be 0x15bc3b08a7707a6 0x19f4538877b08ca 0x1dc435c876906b2) (w 0x27ec3b1467d8eda 0x289a4fdc14b027e 0x149a33ec7710cfa 0x19c41a54a7183f6))) (q (q (w 0x29e6492848c8ce3 0x1a0233ec67d0ed5 0x2c1ce46818d22 0x2744534836509d2) (w 0xf4c2b78761051a 0x1ae43b4846514ee 0x16443b689bd06ae 0x19f42ab8547087a)) (q (w 0xd944e846918ee2 0xe744fa800b01be 0xc144af8763071a 0x1da452f85ab08be) (w 0x19f42ab83570d72 0x19f4348877a8cfb 0xc6441f867a8cfb 0x19f633e876a8cf7)))) (q (q (q (w 0x1222348c0d90839 0x1b41ce483f9476 0x1dea51dc4e709ca 0x29a622f84650b52) (w 0x19f63b8867d144d 0xe72513c66d079d 0x24741ab806d0ed2 0x19f435c849509ca)) (q (w 0x260e4c1859c873b 0x1d8c3b282ed1385 0x161c0fd81ed064a 0x270e12a854b03b2) (w 0xd400b82610385 0x11944e184b70972 0x150c2d7877b143e 0x24742a4806d03fa))) (q (q (w 0xd643b583b70eda 0x12542728769073a 0x148a1cec67d0d72 0xd6c1e7467d8992) (w 0x29de151831c9387 0x29ee14a80330525 0x21fa53ec92f0309 0xae42c8487f81be)) (q (w 0x126619d849894ff 0x275a540c0c301b9 0xce41fd49d7866a 0xd9619a836487f7) (w 0x21821cfc337073d 0xc4c4d34861866e 0x169e20b85a6934f 0xd7a0f0c19d03c1))))) (q (q (q (q (w 0xcbc1cc435f865a 0x78e0ce81e28733 0x154a263c49f098d 0x128c2a845538946) (w 0x96e0cf825a8aa3 0x13d227cc4a109f1 0xcc41fa44f58942 0x77e0ce81de87eb)) (q (w 0x124a0dcc19b0371 0x68424844938342 0x254e04189528923 0x18aa44ac3351129) (w 0x1d744a4462b833e 0x276e19789da9293 0x222dfc5bf0011 0x16dc00445c18b82))) (q (q (w 0x16ee2dd80088b6f 0x16a004c5bd0011 0x18140d5405b8baa 0x175630381aa8b7b) (w 0x6aa302c6090355 0x18340d546078c16 0x1826329834a8357 0x15c21a5c6570695)) (q (w 0x1b342b8460b8d96 0x15c636785708c1b 0x17b22fac6db0be9 0x1aec2f045ed8da2) (w 0x16e35d805a8bc3 0x17ba2f2c64f0bc9 0x193c2fb45ef8c9e 0x193e36986948bef)))) (q (q (q (w 0x1842329c6d30cb9 0x1b4c30a46118da6 0x176636a85d88c2b 0x17522dbc6d50b6d) (w 0x1b5430445d58daa 0x174e36485d28c13 0x18122ddc6c90b75 0x1b2432a46058d92)) (q (w 0x2635980088cab 0xd2a303c6b30c0d 0x1a1c2ee434b8d66 0x195e34386748bbb) (w 0x19622dfc6870b7d 0x190c2ef46598d0e 0x179e32185e68bbf 0x18a230dc6430c35))) (q (q (w 0x190c31746298c86 0x190632186408c5f 0x124a2e0c6430b81 0xccc24844938666) (w 0x124e24e84928923 0x125a248c49d0921 0x10344f246438676 0x19d619d80168cbb)) (q (w 0x5a343c74f002d 0x1f4400b46958f9a 0x1aee3ee80168d67 0x5a364c7d9002d) (w 0x1f8400b46cb8e6a 0x1b3e3ea80168d9b 0x256a368c6f5002d 0x24a433446d380d2)))))))) (q (q (q (q (q (q (q (w 0x1b6e46482ce8dab 0x26c410384d50a51 0x1bd60a08a3c89ab 0xc624adc28d04c9) (w 0x50439549e585d6 0x2a0e1e18526947b 0x2a1600680c911c9 0x2a1e16f806902a5)) (q (w 0x2a2617281fd05bd 0xb242704a8b819a 0x116c26d85a0951b 0x232449488f305a2) (w 0x2a3e4ec81848b43 0x17ea548c1ad052d 0x141c4d84a938db6 0x274e20589d2952b))) (q (q (w 0x2a5e2a2840d0a91 0xf4454cc92d0309 0x2a764ec845c9537 0x116a54fc20b0b59) (w 0x11ac0a0859f11a2 0x155c52d4aa185e6 0x2a9618483289547 0x27da553c2b30631)) (q (w 0x256428c4aa988d6 0x2ab624784dc9557 0x151a33bc6770635 0xb9c2cf4aaf8ac6) (w 0x2ace1f985469563 0xb1414a4ab584aa 0x2a6654c83cc956f 0x13244fc4ab987c2)))) (q (q (q (w 0x217e12a885e9577 0x14a4276822b0ced 0x2a8233bc4c90a46 0x267426e4aa189de) (w 0x2afe18085ae957b 0x2b0607b80f91295 0xf2a561c8f30b39 0x193418c4ac586b6)) (q (w 0x17e62fc8598958f 0x19a2564cac30bf5 0x13b42934abd957a 0x2b362b287789597) (w 0x167437a853308b1 0x2b4641c8318959f 0x1dc2569c4ff0a4d 0x13b42724ad58ad6))) (q (q (w 0x2b66276851295af 0xbc00b4adb8b52 0x13d432c86ae95bb 0x2b86025813095bf) (w 0xca2571c13d0309 0x2b9e1278ae585fa 0x1bd2574c4ef0a25 0x11ac29b85311306)) (q (w 0x260e09b81828deb 0x1492575c55b13c1 0x152c2c84aed89fe 0x2bc62ce8aef8536) (w 0x2b3e2358141159d 0x2bce18e85c70a35 0x116257ac2b90b25 0x2a1257bc13f08d6))))) (q (q (q (q (w 0xadc4f84a85819e 0x5e406080da95f3 0x2a7c5344afb82fa 0xc3c3954a9f88be) (w 0x2bf622f84670b5e 0x2ab257fc4f909b9 0xc3c2d74aad89da 0x1cac22f85071603)) (q (w 0x80c2934b0388ce 0x19c633883f4960b 0xf32583c39308a9 0x22ec2434b0987ba) (w 0x11e423d83589617 0x1baa587c5af161b 0xf4c1ef852704a2 0x27ec587872a9623))) (q (q (w 0x116c589c769027e 0x13941c68454962b 0x2c5e1ce849507e6 0x2c5c3b983931629) (w 0x16ba58dca511633 0x29145844b1d8406 0x1dcc1c9857b163f 0x1dd457e84ed0d72)) (q (w 0x1a4257ec4850eee 0x27a2348c55907ee 0x2c8e3b98b218726 0x124c55e4b258d72) (w 0x2af632c86971612 0x2c524e6c4111399 0x2c9e24386891186 0x295a594c4850799)))) (q (q (q (w 0x1dc424a8b2b884e 0x15943bb839d0ace 0x1662596c7790ee6 0x1ab427a4b2f89de) (w 0xd8426584b689eb 0x2cce12983289663 0x1af259ac361096d 0x13b42bd851311fe)) (q (w 0x2c6c3bd4b3787ba 0x28ea58dcacd0eee 0x11541c98773092a 0xfcc24586891186) (w 0x2c6c1a98361085a 0x15a43b8876101ea 0x10bc3b48b370ace 0x10e43868acd0eee))) (q (q (w 0x2cde3ba83dd0ef2 0x2cb459cc3531475 0x13b42778773092a 0x2cdc2b38a550ee2) (w 0x2b343bb87790ed2 0x2cc2596c77507ba 0x2ec1fa4b37892a 0xdf41bc85229677)) (q (w 0x149c1c18524967b 0x2d0659b86b8967f 0x124c1fa86570d2d 0x283c22a84dd0176) (w 0x166436b88c312c2 0x2d0e284877a8caf 0x2d043b983930cae 0x2d163b8877709da)))))) (q (q (q (q (q (w 0x2d1e1b181c10979 0xe741cd83f91296 0x125459b84e51476 0xc743b24b498ed2) (w 0x19345a5c22b04a6 0xf7c34185270dd6 0x1dec58d8b1907a6 0x2d143b8857f0eee)) (q (w 0x10c459685670aee 0x115258ccacd0ef2 0x1baa58dca0f1676 0xf4c1ef85271696) (w 0x19fc326866b079a 0xd2c3398b1b0d06 0x1d9c3b7865709e2 0xc3c23f4b1b8726))) (q (q (w 0x10b429d85a90b56 0xd4c1aa8b3d1662 0x1dcc58d877b1632 0x1d8407a8b451692) (w 0x15a42bf85770ee2 0x10c421a842f0ace 0x10e43868acd0eee 0xc7258ccb2d0ef2)) (q (w 0x21345914b2d8456 0x2c945208361097e 0x2c963b883dd09da 0x1da424a8b39162d) (w 0x1dc44618b251646 0xf7424385670d12 0x2c6456687770ef2 0x2c9612985289647)))) (q (q (q (w 0xd642cc85070ef5 0x13b43b483fd0802 0x2cee5a08b489673 0x1a245a0c9210799) (w 0x2d261c989e6968b 0x258426e848f143d 0x2ce41ac86d70a0e 0x2ec1f9867107fa)) (q (w 0x1dbc3b4845b08aa 0x284427687770ece 0x1ddc3b88b3b0ee6 0x2ce626589f88177) (w 0xf4c1ec83d50176 0x1dcc1c98b191692 0x1dc42b487611676 0x2c8c3ba87790ace))) (q (q (w 0x149a05dcacd0eee 0x2c444f34b4b84a2 0x2cec3b983930176 0x159c2b487710ec2) (w 0x1de458c8b230eea 0x139205dcacd0eee 0xe4c3b98b19892a 0x2c8e3b88b29071a)) (q (w 0x2d361c985030ee5 0x144c35a89211652 0x1214232877b09da 0x119457e877a969f) (w 0x11744fd85ae95fb 0x2bf41b0842d07e6 0x1ad4289882f0726 0x2c8c33489211252))))) (q (q (q (q (w 0x1dec22f8775169e 0x1ddc242842f08ca 0x1dbc21a86550d5a 0x1dc423084630ece) (w 0x19a44ce8afe93f7 0x2cec3b983931652 0x1d8407a89fb0a22 0x15a42bd87710926)) (q (w 0x1c3435686970ace 0x10d421c86550cb2 0x1ddc3bc87670ede 0x11842328463159a) (w 0xfdc2a146978176 0x1ab24fdc4130d5b 0x11945a146ad8ab2 0x1cac22f8b010176))) (q (q (w 0x2ec232877b08ce 0x213435a8a5895fb 0x2af41e687731242 0x1dbc1ee87710eee) (w 0xd9c1b08b4d0ece 0x123252cc4ed0ee2 0x144c35e8aff9176 0xe4c55e84c31647)) (q (w 0x13b452c86b90ee6 0x2b343bb87670ede 0x11943bd846108c6 0x1de42b386970176) (w 0x2c0457e877507ba 0x1194233877b0e56 0x6aa05dc0bb08be 0x1a1423b44c38562)))) (q (q (q (w 0x94c19544778caa 0x1a5e1dd80a68d0b 0x1a823b7c00106bd 0x22dc24447798b86) (w 0x122255ec59d14b3 0x1daa566c319117a 0x2a0409840bb8176 0x2ca61c683cc95fb)) (q (w 0x2cee24a8a2b1631 0x2d0e25e837d0971 0x264a5a6c30105c1 0x28ea439c4fb10e6) (w 0x264e24a8b19076e 0x229a5a7c26705c9 0x16aa453c381070e 0x5441704b518a76))) (q (q (w 0x252c5aac1f716a7 0x2d465a88a3a96af 0x2d6625f835b096d 0x2a2a1d9c46b0765) (w 0x7b42754a8b819e 0x2d760f682e096b7 0x24a457b4b5f85fa 0x2ec3b64b618bf6)) (q (w 0x2d8e12f82928177 0x26da5b2c5c30d8d 0x8ac4b44b6786aa 0x2da614d831892d3) (w 0x163a515ca2b09c9 0xc642ce829b0a96 0x1a4c345864d11e6 0x19de33b83d30916))))))) (q (q (q (q (q (q (w 0x185e302861703c1 0x146233bc4c90ced 0xc925b5c3cd0cce 0x94c2934b6d8572) (w 0x2dc601a81c296df 0x12da5b9c5070b51 0xa625b8c4b916e2 0x10bc2c84b7584d2)) (q (w 0x148c12883ec96ef 0x133c1ac4b798a4a 0x110421e835896f7 0x2cd62668b3496fb) (w 0x2dfe224844706b1 0x26da5c0c2bd0655 0x132452d8b83882e 0x10441de8834970b))) (q (q (w 0xd5426789b6906b 0x2e2626689b6970f 0x14925c5c5610b21 0x13242d78b8d8406) (w 0x257c2d74b8f89f6 0xaf42c94b918a06 0xc7412787649727 0x2e5614d8b3f0456)) (q (w 0x41604b8105030d 0xc6a5cbc2ed0631 0x161456d4b9985da 0xc142d74adb897e) (w 0x32c1334b9b8a06 0x2e7e16e8b9d85c2 0x2e861aa8383136d 0x2b5a5d1c4bf096d)))) (q (q (q (w 0x25b44a54ad7871a 0x25b612e82989297 0xf4c4f74ba581ee 0xd5c27f8b78974f) (w 0x2ec2648b87136e 0x1034259842c970f 0x3d42c98591052e 0x26e42894ba98576)) (q (w 0x23cc34689590b32 0xfcc4e849b98d16 0x27460c1845901be 0x3e407b82e716ad) (w 0xfcc298842d0b3a 0x2d725abc56d0ec2 0x1cac0a587630606 0x12bc4e88137027e))) (q (q (w 0x1f40f6820e93a3 0xc744d387630456 0x1d9417382ed1282 0x152c14d82b90b3a) (w 0x1dec4e8858d0b26 0x25045c483589283 0x1dac05d87691476 0x1cac5ab87629283)) (q (w 0x20cc09f814b06b6 0x2484232845508b6 0x1a2c47986891186 0x37c1f9842c93a3) (w 0x1d8a51dc18308b2 0x28ec5abc14b03da 0xe3427484e5095e 0x25041ab89b713a2))))) (q (q (q (q (w 0x230c47989b909da 0x1a24345864d10d2 0x1d84232848b0d26 0x2ec3ba83dd0ada) (w 0x2e1c3bb877b0ed6 0x25063bb8ad50eda 0x2e524e8c5031601 0xef45bc848b117a)) (q (w 0x148c22f859307a6 0x1db427d8b8f0992 0x27443954b878176 0x28ea5c4c45f08ce) (w 0x114e1b08b0908a6 0x21a42298b130309 0x1a2446189210d26 0x1dac5c4848b0a06))) (q (q (w 0x2e1c3ba876d07ba 0x7b427444539282 0x52c1c687631477 0x140c229845908aa) (w 0x2e2424586891186 0x1dac5c3877507ba 0x1ddc56a89410eda 0x14bc4b089ea88a7)) (q (w 0x13bc2898a530d6a 0x1dc4264877507ba 0x1ddc05d84bf0ad6 0x1dac23287730726) (w 0x1b7c1e988fe8a5f 0x143c10385990a52 0x26e4245494189da 0xf745c7c4ef170f)))) (q (q (q (w 0x25045bc8775172b 0x16341aa83570a96 0x11943b980bb136e 0x1db43bd852f0ed6) (w 0xb8452e494188a6 0x14d40ec845d026e 0x230c4b084dd09c2 0xe4c27685130d6a)) (q (w 0x1dd41ee87770ee6 0x119c395830f0b5e 0x1dc426484bf08be 0x2c2252ec7770ad6) (w 0x2eae35a8b799242 0x2c7e1ee8393163d 0x2eb633489291629 0x13b45d7ca511629))) (q (q (w 0x1dd41ee8a5d163e 0x15ac3b884c9099a 0x1dcc1c98777097e 0x25043b6876b08a6) (w 0xf4c5624a5d8176 0x16ba562c523096e 0x2cd41ac8b1f8a1a 0x16343b8855b061e)) (q (w 0x117c233872b0ad6 0x114c24d876b0eee 0x2ec4a0876d0ed2 0x2eb45624bb194ba) (w 0x16342ad83590a1a 0xf745d74ac58ed2 0xd642868ac50eea 0x126c2c6855b166a)))))) (q (q (q (q (q (w 0x114c3b983930ed2 0x2ec4a0876d0ed6 0x1ddc56a8bb114ba 0x250623289e888a7) (w 0x139452ec4b1052d 0x13b44a0838d084a 0x13243ba83dd1482 0x10bc25f858b0a5e)) (q (w 0x15b43b0876b08ca 0x14be22980bb0eee 0x1dd437582510a51 0x25061e983dd07be) (w 0x16741738b551295 0x4dc298872b0ec6 0x126c0e0813f0296 0x12dc25d8a0f08aa))) (q (q (w 0x15b43b087690846 0x23cc34488c30eee 0x10bc23284870d16 0x2b1617688e09297) (w 0x13a417084ed1561 0x4dc0a5876303da 0xe341c98773030a 0x1a2c43488f31296)) (q (w 0x14bc4a084870d26 0x114c217876b08ca 0x117c1e18b268a5f 0x1234346895915b6) (w 0x10bc264877507ba 0x252e220876916fa 0x2e2424488c508b5 0x12dc24d85011626)))) (q (q (q (w 0x10bc3b584231296 0x2df43b6852f0ef6 0x114c05d84410ed2 0x29762c58a5c9297) (w 0x7fc41a808f0151 0x7045c881fb03de 0x1bac52e84bb1122 0x108c2128b13140e)) (q (w 0x1dcc28084e509d2 0x11144a5838d0726 0x15b43b08b7d0882 0x10bc3b587770ed2) (w 0x1db4297877b08a6 0x114e3bb8ad50176 0x2ec220841f0739 0xf74528452f88a6))) (q (q (w 0x1dd435c8b170dd7 0x1dec23284c9099a 0x2ac60f78ac09297 0x2b561ce837d0859) (w 0x2b541f98b5708b1 0xf4c2934ab19562 0x1d8c50e8ac095b7 0xfcc09b814b15aa)) (q (w 0xf74528845508b6 0x13a45288ab0943b 0xf7450e8ab1871a 0x2b065288454943b) (w 0xe741f98b111562 0x287650e8775099e 0x133c3ba83dd170d 0x119450e84ed0d72))))) (q (q (q (q (w 0x1dc42b787610ef6 0x2ec229852f1296 0x97c0f682dc9297 0xb9c17687631563) (w 0xa6c15c876512de 0x1dc424a8b7095ab 0x152c56a87610ade 0x11944a5858d0b26)) (q (w 0x1dec29784530176 0x284a297c76d0ed6 0xc1423d8763147a 0x297c2d58a6907e6) (w 0x2df42208501073a 0xe762aa8769085e 0x16342818b891439 0x252e2aa876d073a))) (q (q (w 0x133435c899314bd 0x252c3b046b98ed2 0x163435c87710ade 0x1dac2aa876d073a) (w 0xe7605d84530a5e 0x1dc44f384c91449 0xf742778a408a5f 0x252e20f85428d73)) (q (w 0x14bc50ec4a5092e 0x16141c984530ed2 0x2ec3b9842f08ca 0x25064a089e6944b) (w 0x11543b182ed0cf5 0x944295467b8eca 0x1dcc1c98940947b 0x28965128465085e)))) (q (q (q (w 0x1dea520c2ed0ced 0x28961ce876d144a 0x2872297ca9f0a5d 0x22f42464a1d8ed2) (w 0xc341ee87650632 0x16b4395877505ce 0xa6c22f84671606 0x2874297858f1282)) (q (w 0x1dcc1c9876916fa 0x114c05d8555085e 0x14be1ce876d144a 0xae41f9825f0cf5) (w 0x16442a185450536 0x19ee23280bb08a6 0x283a395c4651729 0x17cc3b1814b14a2))) (q (q (w 0xfcc560494188ca 0x1d842328b111282 0xd6428587710ade 0x15bc3b0867b0aae) (w 0x13242678771092e 0x114c3b4872b0eea 0x19ee3b983930176 0x279c4a0c3d313f1)) (q (w 0x1dec23287730726 0x195c2768b1a93cf 0x114c29684370866 0x137232bc4650726) (w 0x19344b0831d12d2 0x122a4b4c6930d12 0x1d9424789691282 0x1c3415d82bd16e2))))))))) (q (q (q (q (q (q (q (q (w 0xe4c3b889e70cae 0x1dd42c9829b08ca 0x19ec2c6854b0e56 0x195e05d87730ef6) (w 0x14ac33584ab1471 0x8040fd867f13fa 0xfcc521845503b2 0xbb43b185f304be)) (q (w 0x1d8415c876512de 0x195c252856f092e 0x152c14d872b0eea 0x114c3b4858d0b26) (w 0x11943b983930176 0x16aa32bc77b0cf6 0xc6428982e709da 0x1a4c346864d12b2))) (q (q (w 0xa6c15c87650916 0x256456c8b148cf7 0xf74344868d1186 0x15bc3b884cd0916) (w 0xe4c1ee867b0ec2 0x15542c684bf0b22 0x2b1a33dc0bb08a6 0x1d942d5868305ce)) (q (w 0xfcc15c850708aa 0x1ab42a1876106b2 0x133c3b884970ade 0x1da433d87750992) (w 0xa6c2c687730726 0x114c32b85550b22 0x195c2aa8a9f0176 0x1db405d84530a5e)))) (q (q (q (w 0x194424940bb873a 0x114e45d86a8873b 0x1daa24bc25f05bd 0xf7457440bb8176) (w 0x7b44af82e08a5f 0x16ac183847e8ca3 0x16aa32bc55514be 0xbf4192467b8a12)) (q (w 0x1cae12f8a4c8e1b 0x2b3a3b1c4951669 0x13240e3476985e6 0x1dc628185aa8edb) (w 0x2dc23b9c4ff1695 0xd623bac5930576 0xd5423f477b95d6 0x25a611c85c29283))) (q (q (w 0x18aa4f3c1370309 0x8ac28a49fd84d6 0x28762c78325097e 0xc9a512c18f064d) (w 0x1b142a84a398572 0xedc4d746c58cb2 0x290e4348844935f 0x1b12534cb650aa1)) (q (w 0x150a13cc279080a 0x166254fc3f70aae 0xd6213cc59f04f2 0x229e27d88a7139a) (w 0x149a423c8470d25 0xedc4da49cd849e 0x2b062648774936b 0x1632567c1d909c5))))) (q (q (q (q (w 0x9542a24ad5899a 0x2ba620483fa95b3 0x2bae25b838714ad 0x120c581c68f0a35) (w 0x222416f448387ca 0x2c4e46382d09623 0x27d258ac2550525 0x19b43544b1781ca)) (q (w 0x2c9e5478aa89637 0x3ea5abca8f13ed 0x81c2d54b658066 0x2eb611583249713) (w 0x163c5d7c4130ac1 0x2ece581848c9763 0x146a5dac38709ad 0x50422c49bb9376))) (q (q (w 0xcc0648016976f 0x2b162328ac48193 0x20fa5dcc1f105c1 0x11d4470483f88ea) (w 0xacc3c94bbb85f2 0x2efe349848a977b 0x2f0623288bf1731 0x26b25e1c49509d5)) (q (w 0xacc5664bc58b8e 0x10c442d4bc78872 0x50c0a385c09793 0xab417b83189797) (w 0xc6413a859c979b 0x8b42de4bcf85ee 0xbb44be8b988b7b 0x5140a485be97a3)))) (q (q (q (w 0x122c462845697a7 0x13e61d584f888af 0x2f5617482ab0631 0x6aa498c3e71261) (w 0xac42e14bd7845a 0xbc10f81c297b3 0x2f762338a1297b7 0x89a5d1c48f1745)) (q (w 0x92c1124bdf810e 0x2f8e0f982e097c3 0x2f962588521044d 0x275a5f3c2450449) (w 0x7ec11449d78a5a 0x117c2444be9844e 0x1224462845497d7 0x139c1dc8a0a97db))) (q (q (w 0x9345524bef89d6 0x2fce13182de97e3 0x5f25fac9ed014d 0x28325fbc1790182) (w 0x16ba5fcc0af0712 0x16625fdc203040e 0x32c16e45818b02 0xf0c4d84bfd85c2)) (q (w 0x5d4104817697ff 0x300e0a089629803 0x1c62602c13f0309 0x23ee15188fb088a) (w 0x862603c2e705a1 0x2e0c2c64c09835a 0x147c10082249707 0x189631282189817)))))) (q (q (q (q (q (w 0x21d64d681dd10e9 0x5a606c3b507d9 0x9942a44c0f818e 0x219e1fc88669823) (w 0x2e625a7c1f1169d 0xa5a5e2c23b178a 0x8042924c13837a 0x305e0e184bc982b)) (q (w 0x1e1a60cc63705a1 0x18dc16648fb91f6 0x306e2e684e08c6f 0x25da60ec1c716e9) (w 0x26b20d8c1b70362 0xf0c23f4a3f947e 0x1bba60fc5ad0b56 0x8d453b4c21846e))) (q (q (w 0x308e127870c94ef 0x309660e802f16e9 0x12f231bc6370435 0x2e62613c02f0062) (w 0x6b458a4c298466 0x30ae0da87f8962b 0x1fb2616c4c90971 0x12cc0e34c2f89d2)) (q (w 0x16dc30981b89863 0x1c603889769867 0x16aa61ac5551429 0x33c1328503060a) (w 0x30de2aa85450a86 0xee627383b909d5 0x30e63dc856f0efd 0x30ee3c3856f0ff1)))) (q (q (q (w 0x204261ec3e10a35 0x2c8a61fc78f0ade 0x2d142464b2387ba 0x1d02620c3dd168b) (w 0x1222621c7a7027a 0x3944a34c4588ea 0x312627f84e6988f 0x82c170806b1415)) (q (w 0x7b41dc84eb09ce 0x150c06782651897 0x15bc3ca4c4d8a8a 0x82c1704c4f902e) (w 0x7f41114c5189ce 0x315636a83cc98a7 0x2b72550c3931541 0x2b76112822300c6))) (q (q (w 0x79462bc2e117fa 0x26b433383cc98b3 0x16ac20b855e98b7 0x317e1228adc98bb) (w 0x31862a28a970ac5 0xb02631c3930f65 0x31745cd4c658516 0x12f262ec3050a06)) (q (w 0xc145cf4c6786b6 0x1a96352855e98d3 0x7a4635c50309cd 0x1576352855c98db) (w 0x1a9623284670e8d 0x31be3a284390e11 0x31c63f984390e2d 0x1cba639c3f110c9))))) (q (q (q (q (w 0x124a63ac79f08ce 0xf2a63bc5c30d32 0xe4c1e64c798726 0x31f612186fe98f7) (w 0x1fd263fc1bb0531 0x3206352873708ea 0x2fba641c5550b55 0x152c5594c8583e6)) (q (w 0x2576640895c9567 0x321e61381bf044d 0xefc1c1851d07d5 0xb401982268a3b) (w 0xa4c645cc0f1913 0xef423f4c8d852e 0x324620b8b0d191f 0x7f410085af113e))) (q (q (w 0x32560f48c489927 0x163c2c8838709a5 0xd542698592992f 0x104e64b85610826) (w 0x32661ba801b0081 0xfbe1f7835307e1 0x88a1f8c35707d9 0x122a64dc201040e)) (q (w 0x14f424c4c9d87ba 0x3286024812c993f 0x102651c3010649 0x12341e78375003a) (w 0x16ba020c3df012e 0x14921bac5ab1922 0x14245824c918992 0x32961c9845a960b)))) (q (q (q (w 0x2ed2653c3e906b1 0x77426f4ca98b16 0xe1c1bd884c9957 0x32be22f85ae995b) (w 0x562658c3f90a91 0x22e42ce4cb380d6 0x32d615c870c9173 0x32de586830f0b61)) (q (w 0x9a265cc2b90525 0x207a65dc53f019e 0x32ec14a4cbd8726 0x33061c480a8997f) (w 0x904661c30b0649 0x331e0328222998b 0xa5c14980c704d1 0x22660fa88989993))) (q (q (w 0x303a663ccc7044d 0x303e16f82e103e2 0x184430480070371 0x744263869b0d3a) (w 0xbfc1934007893e 0x267c28c469b857a 0x332e1ee878e933f 0x1232666c3dd1409)) (q (w 0xcec24d4ccf87ba 0x32619c80c88937 0x32624d7c337135d 0xce44da41cf839e) (w 0x1a6e0c6869a936b 0x31fa64cc1e917cd 0x10fc3484c7f81f2 0x23ee18988fa8d23))))))) (q (q (q (q (q (q (w 0x1b12338c3310ce1 0x10f45d446c58946 0x6c60cd81b09753 0x22e045800b0119) (w 0x1394273806d1415 0x23623c869080db 0x1bd2348c011169d 0xce45a846f585e6)) (q (w 0x2d46161870c969f 0x25ba668c1bb16e9 0x13ec3c74cd385f2 0xd425981c899ab) (w 0x336645d848899af 0x1b9a66dc3df0e0d 0x8041114cdd87be 0x4c00a88d299bf))) (q (q (w 0x338e1da8a0a99c3 0x3396134800d038d 0xa5a673c1bd12a9 0x6f464b4ce9805a) (w 0x338413089fe99d7 0x338627784de93ff 0xa5a210c4210a85 0x1a456e4ced99d6)) (q (w 0x12e45a184d699df 0x33ce07b801699e3 0x36a3bcc779098d 0x13242c74cf58836) (w 0x33e61f086f899ef 0x138a67dc39308b9 0x3140a94cfd8726 0x34060f4822299ff)))) (q (q (q (w 0x32d2681c3890099 0x31416f4cb5849e 0x341e07a82949a0b 0x138a684c25f18c1) (w 0xe4c5a046a78d4e 0x342e28485ae9683 0x3436284855d0cf5 0x1c32687c20105b9)) (q (w 0x10342b04d118482 0x34561f087029a27 0x345e3a2846b0fe5 0x54a31fc6070c7d) (w 0x34665fe82e100d6 0x13b4277890f0f19 0xcec19b8b5a9a37 0x4ec09c85c096b7))) (q (q (w 0x347e07185c09a3b 0x1a8e4d586a31359 0x8a2690c30305c1 0x97c16e4d23810e) (w 0x349e0c783289a4b 0xa5216dc14f05b5 0xcc14a4d2981ee 0x196a695c25f16c6)) (q (w 0x16242164d2d92d2 0x34c62ae85aa9a5f 0xbf40f68d2518b9 0x34d617382dc9a67) (w 0x34de32183630975 0x164a674c02f19d1 0x158269cc3830702 0x18c4cc4d3b84be))))) (q (q (q (q (w 0x331a69ec2dd05ca 0x9746944d3f8406 0xb9406282949a83 0x35161038d309a87) (w 0xa4a6a3c20709cd 0x1ad44d64d49837a 0x1164559859c9a97 0x2ec65d88af49567)) (q (w 0x164a6a6ca4b0b25 0x2226a7c58f175e 0x82c6058329013a 0x93c29480110a4a) (w 0xcc15f81c301f6 0x10ac2c984bb051e 0x85a605c4c9084a 0xafc2c84c199832))) (q (q (w 0xc5e47183169aa3 0x30f26a9ca8b0a8d 0x17fc53e8959094e 0x35561f088810296) (w 0x1e2a6abc1e517f9 0x1cda6acc7910ad6 0x6144408d5b827a 0x77460d88869abb)) (q (w 0x13742e682189837 0x357e2648b708b9b 0x3586185824f0649 0xb3c0ee813d0e7d) (w 0x35742fd88c9059a 0x35962aa858e9ac7 0x1e7c3ce84671691 0x1f9a5a4c7a50e5e)))) (q (q (q (w 0x15ac4074d678726 0x52c6ad4d699036 0x35ae1c989f49ab7 0x16aa6b6c30105b9) (w 0x7246634d6f8602 0x7641114d71802e 0x35d666388d69ae7 0x35642b6856f1025)) (q (w 0x161c12785249ab3 0x14241858d610b56 0x15ac2b6878a9aef 0x35ee2b687849af3) (w 0x1ffc6bec56d0f0d 0x209c2b687929aff 0x15942b487909b03 0x15944004d819b02))) (q (q (w 0x1fca6c2c7ff1b07 0x1cba6c3c7f10aca 0x15b43c64d89827e 0x363663d878c9b17) (w 0x363e10b887b1101 0x1ffa485c90b042d 0x6d44a84d918aca 0x364e38887a301ca)) (q (w 0x230610b88c10799 0x2d226cac5650e85 0x363a5a4c6ef07be 0x214c64e4d9783ba) (w 0x4c00a81589b33 0x31ae0f68c6a9b37 0xc6a6cec2030445 0xa8c18c4d9f846a)))))) (q (q (q (q (q (w 0xb3c02a81e09b43 0x74426341e1859a 0x3cc00b41d18952 0x8cc4a34da381de) (w 0x154431786c69b4b 0x2dda138c27104b6 0x15462ce84890a96 0x18be4d488310f79)) (q (w 0xca2363c01104c9 0xa2c1114247848e 0xd4450f483185ba 0x151a4d4c33b0672) (w 0x9341944da784be 0x36ae27d8b6e9b53 0x326a589cb1308b5 0x81c0554dad837a))) (q (q (w 0x11b432c4daf841a 0x36ce17b85c29b63 0x196a6dac1d909c1 0x1b126dbc47108da) (w 0x152c56c4db9880a 0x288e21a8a2295b3 0xa5a6d8c4711b61 0x33226ddc1c101e2)) (q (w 0x153c63b4dbd8a5a 0x1604243454d8a9a 0x16066d885988a9f 0x34f263bc4310cb1) (w 0xf744d64d3d83e2 0xc6c32489591b7f 0x370e0ec82d29b83 0x89227bc3af09ed)))) (q (q (q (w 0x11942454dc583ea 0x37262e08db69b8f 0x17046e5c66106bd 0x286456b8b089b9b) (w 0x223e44785c295af 0x25bc36f857f19b1 0x288c56f4dcf8b3a 0x192c47988bb0b36)) (q (w 0x15dc5664dd18c8e 0x228a2bccdcf0af2 0x51c2d94acd84aa 0x13d630284f49b9f) (w 0x25e62cf89790635 0x30f26e9c2011921 0x8ac1124dd58476 0x376656f82789baf))) (q (q (w 0xe8c1ff83710d89 0x1674245848904ae 0x1a241678a0f08b2 0x20dc464892911e6) (w 0x2aca1d1c4650bf6 0x24a559c8f31252 0x1a2464e4ddb8072 0x232c0c44ddd906e)) (q (w 0xf946e3418985a2 0x377e07485b29b8f 0xfa45bf8aa306b1 0x6126f0c9ef07ce) (w 0x4f4167863b11ea 0x22fc18e4de385e6 0x16bc59f8b0c9bcb 0x13b46574de78a12))))) (q (q (q (q (w 0x256445d85190916 0x196a657c6490c96 0x27644fb4de98862 0x37b601781c89bd7) (w 0x2eda6f7c8370309 0x13ec6484df188ce 0x231e4638a2c9be7 0xb3a6fac5550b59)) (q (w 0x149a6fbc31904fa 0x1dbc1cc4df99436 0x37ee1f3806c8edf 0x149c4ab83c306b1) (w 0x373e0a18dce9bfb 0x86a6efc0e71bbd 0x62431c82870c42 0x6bc4e0418985a2))) (q (q (w 0x16726ffc1db0366 0x141c1ac4e0188ca 0x30de24a8c369c07 0x268a702ccd90d51) (w 0x8ac10c49dd93ba 0x382606782649c0f 0x37f2705c4fb0a4d 0x8cc18b4dfd8822)) (q (w 0x383e43d82169c1b 0x3846232814b1565 0x288c6d8cdb117ad 0x384e32286891732) (w 0x38460a581571c21 0x182a70ac3931459 0x7a4274460b8696 0x7ec10384e89c2f)))) (q (q (q (w 0xbb411a8dc09c33 0x14a42858b7a9b83 0xf9c6534b7b8a4e 0x86a70dcb7b194f) (w 0x20dc427818710fe 0xc64451864504aa 0x13b46fc487f85da 0x38760ee82cc9bf3)) (q (w 0x23cc45d8df90b3d 0x27f26fcc6470c96 0x2e616882cd0172 0x16741ec83d51b71) (w 0x27f62458489179e 0xe641ae83d90795 0x21121e5c6650cb6 0x331c6454db981be))) (q (q (w 0x322e0de8c130526 0x3232261c4c30639 0x846e74c8d998e 0xdd270fc187030a) (w 0xfa44d14e21967e 0x132c1f485289c47 0x15fc5f585ae9c4b 0x1914655831d09da)) (q (w 0x188c427899d1176 0x1a6424982170c3e 0x389e29681dd0b86 0x164a587ce23161d) (w 0x388e15d84cd0892 0x13a2714c99d09c5 0x117c5164b299652 0x266e1c9899a9c57)))))))) (q (q (q (q (q (q (q (w 0x38b60d680df052d 0x77460c4e2f830e 0x1f0c11982169833 0x1e5415283189c63) (w 0x11943f94e338f86 0xa40984e359056 0x2636119898c9c6f 0x21b618d886d042d)) (q (w 0xa5c0ec81ad0425 0xb9c09b80df05c2 0x21a418d8185030e 0x2d4a109c64d11d2) (w 0x5446904b5383e2 0x38ee1ad84ba9c73 0x38f669081ff02f5 0x17c40a64e3f8606))) (q (q (w 0x21ec10d414d8b76 0x16fc5eb45bb830e 0x21ee10082e08be3 0x2acc2fd4e418416) (w 0x391618182de9c87 0x1542723c8390309 0x20dc34485fb11e6 0x18fe31f82fa8aa3)) (q (w 0x164409885571501 0x392e24a83b89c93 0x164a726c50509d1 0x122464e842f1256) (w 0x348e0f98d229c9f 0x394610582031921 0x3932729c2511c35 0x8cc4594e5583da)))) (q (q (q (w 0x396604e8be09caf 0x396e3c584c90f1d 0x39761ef83dd0e01 0x272a72fc38d1785) (w 0x101a730c70d03f6 0x5ac16f4407827e 0xf7c2464e6382e2 0x399e12182249ccb)) (q (w 0x34e46604e6983ca 0x3c0e189449983 0x39b604282249cd7 0x2ef635b8bbd0e1d) (w 0xaa635b82a90e25 0x53235bc1ad1c75 0xa6c5964e6f8ea2 0x5ac6fa8266965b))) (q (q (w 0x16ba738c307029e 0xc144844e738402 0xd6428385ae9ceb 0x164c2ad84cf161a) (w 0xa0410c4e778b22 0x23a473dc9651cf3 0x16dc2f44e7d8c9a 0xa6c4b245e981d6)) (q (w 0x39fe119864d0426 0x3a0641184fb1039 0x3a0e38084fb0dfd 0x343a742cbd317ad) (w 0x119c2034d0f860a 0x2e761008b9c880f 0x21ea5aec30516b9 0x242c245487b860a))))) (q (q (q (q (w 0x3a1e119885c9217 0x7ec2ad8e2116f5 0xc1443d82e10cf6 0x3a2e1828d0a9d13) (w 0x21da555caab0bfd 0x3a3611a83dd195e 0x1232524c2351491 0x256445d851b148e)) (q (w 0x34c2523c6490c96 0x21ee16f825f10f6 0xe4c22b4e8f860a 0x1e143c68e9188ca) (w 0x3a444074e938f2a 0x3a4c2b788170fd6 0x134c5bd83d31876 0xb7425e81fb03da))) (q (q (w 0x10342b0853f0a76 0xa4015842d07e6 0x4c41c4804b001e 0x3a462228591115a) (w 0x1b4423283df0301 0x3cc3f288cf11aa 0x53c0b48e9101be 0xb1c0cb830302a2)) (q (w 0x386c2694169826e 0x155c00980490142 0x2ff413381531c92 0x233e2c8818b05ba) (w 0x23c2168cc106c9 0x7fc0a9800d1516 0x62c467806903f6 0x3272467c8ad088a)))) (q (q (q (w 0x2a6a748ca490d1e 0x1fbc40c8e938726 0x32743478a189d2b 0xd6c2768e950d1f) (w 0x1dc050842d041e 0x99c0a98e490a7e 0x62c09b82dd17fa 0x22b425f84450b22)) (q (w 0xf744928c9c9c93 0x10b41ad8e959d2a 0x392403481531516 0x62c09b88cf0992) (w 0x372467c8ad088a 0xd5402481310182 0x30420d80dc9517 0x12f429d849a8183))) (q (q (w 0x134c74a835b085a 0x10c05181c30a4e 0x80c1058a8b0262 0x3044568137119e) (w 0x233e0c584450b22 0x2c0e1ee8b031939 0x1d043de82f91165 0x33041158b03104a)) (q (w 0x305c72984bf09a6 0x1644133853d0aae 0x39261c98a0e9983 0x80c05483d30301) (w 0x1dc0318cc11212 0x46421581530026 0x233c06f80f301de 0x22b4222818b026e)))))) (q (q (q (q (q (w 0x99c29e84ea8233 0x233e16e8bfd1a32 0x149c26984af0859 0x2a2c09880a30142) (w 0x54c06680ef0316 0x257c105806b09ce 0x62c06081ed119e 0x1ce45ab87fa8183)) (q (w 0x164406081190fce 0x4dc4ae8445115a 0x1fba060c1690316 0x122c28d882508ca) (w 0x188c42788bb0d6a 0x2ec72e862f042e 0x1c1c23286f68233 0x2a2e23287b282d3))) (q (q (w 0x122c0b482331c62 0x24844748689042e 0x270c2164b578cde 0x158429f8b571b46) (w 0xf4c1f68357069e 0x76408c84cf0a4e 0x46625f84450176 0x1fe467c84c90ff9)) (q (w 0x8cc6b3856f1182 0x1ed43c386f90ff6 0x111445685910232 0x8040f680bb03b2) (w 0xb8416f81fb03d6 0x4660cb80c10606 0x15425abc2351605 0x30144128cc185f2)))) (q (q (q (w 0x368e5ab87ef0e82 0x1a4a718c41b1501 0x28c24581310c06 0x3774602460387a6) (w 0x368c3d987310f7a 0x94430185269b47 0x22b425f80bb1b46 0x62c22285911c62)) (q (w 0xbe45648c048c07 0x200c3da87e70e72 0x11142c8854b0c06 0x2a24720818b12ba) (w 0x612060c0c10232 0x122c349811990d2 0x2dea6d1ce5d0c07 0x36cc007865b07fa))) (q (q (w 0x1b441e983d907aa 0x1bcc37486fb0e0e 0xc64245822b045a 0x1914344831d12ca) (w 0xf7c31846d19bde 0x1b443788ddd830a 0x4dc0a8814f1b46 0x18bc48546d18176)) (q (w 0xfb2485c0bb1cba 0x368e59f8527077a 0x7ec0ff817b1216 0x1b4472082e103b2) (w 0x1edc1a546d18606 0xf344b28679074a 0x100c33586450876 0x17fc41b832d06d6))))) (q (q (q (q (w 0xf7c0c28a7d140e 0x3a5409b8e3c9d2b 0x15cc368845f02d2 0x862368c0bb0606) (w 0x38f6322884f050e 0x1be411989651b4a 0x3f436887b50f0e 0x30408f829b0176)) (q (w 0xbe441246d1832e 0x18c0a94e958e82 0x8345fe8e978152 0xf4c74a85270402) (w 0xc7424582e70456 0x1914344831910ee 0x376274cc1371bde 0x12241ff838f07b2))) (q (q (w 0x2bdc507848b193a 0x23cc344856d13ee 0x6142fd88371252 0x1f0c3d987310efe) (w 0x4dc74c87b70f5e 0x8ac56d4dd98ae6 0x21dc18e848b1d2a 0x3a6632286890632)) (q (w 0x3a6e3a0813f0fdd 0x3a7664e88bd10ed 0x33c00b81eb00dd 0xd6c21680370672) (w 0x2741e683cf071a 0x149c0e283d3013e 0x27e72082511922 0x3a7404f8e9b0309)))) (q (q (q (w 0x390474c88371242 0x3a6605d8dd91512 0x1a2404f8c9d0f79 0x30142ff88370cd6) (w 0x2a2474c87b30e62 0x27e05d895d1bb2 0x25346ecce4713c5 0x27c40187b50e72)) (q (w 0x46c09386d10316 0x27e060829b0252 0x306376856f0df9 0x10b2368c2331cf9) (w 0x21a44f34e7d86ca 0x122c0ec869305c2 0x1c12485ce5d1216 0x3a7e1ef8e998ad2))) (q (q (w 0x122c34986d11d31 0x76472f4e9f9d3e 0x248410b83cd1b1a 0x1a4c344879111d2) (w 0x8cc24588850aca 0x1bb43c2879307be 0x15a43c24e5f9d3e 0x1194751c7f31d43)) (q (w 0x20ac2b487949d4b 0x397c752cea51d4f 0x25d272fc919122a 0x4e409d80e907aa) (w 0x22ec0c281870916 0x192c2188435106e 0xa9441f89e30c8a 0x1fa43a887c50e6e))))))) (q (q (q (q (q (q (w 0x1a244fe41398fe6 0x17ec41b88f30c8a 0x1d1417c8c050ada 0x4e609c85690fbe) (w 0x1e4c21ac2f90af1 0x2f2209cc1390e5a 0x8b44bac2f507aa 0x38cc511848b0912)) (q (w 0x20dc3228689063a 0x1e543a382a5180a 0x20343af882b0fea 0x257448a81390fc6) (w 0x397c0c589190273 0x296a04fc0bb013e 0x1b445df4bc98aaa 0x2f243814e3387be))) (q (q (w 0x397e2b7856d0dfa 0x73431f4ea99c66 0x259418d821904e6 0x122c349864d11d2) (w 0x1d2437683df0466 0x3aa44854eab8f12 0x16541638eab0176 0x4dc7444ea98176)) (q (w 0x122c3498869030a 0x1bc43d8890b07be 0x15b4404490b9d52 0xdac21d86790696) (w 0x123419783a50806 0x19bc34983cd079e 0xb82744c3df0da2 0x343a739c3071ce6)))) (q (q (q (w 0x117c2d78e731ce2 0x65c0ad83071216 0x3aaa485c09f088a 0x56c2ca82c71d3e) (w 0x11da738c0bb122a 0x15a474044778fd2 0x100c1b584770726 0x1234524832f074a)) (q (w 0x1a4c35f83cd079e 0x16541ef86d10cde 0x117c2d78e9909da 0x36345248cd49ce7) (w 0x3356276866f0d7e 0xc6c15882ad0c7d 0x335474fc64d12ca 0x1e143c983df0466))) (q (q (w 0x39cc3c487490dda 0x245422f85af0b2a 0x65c0ad83071ce2 0x27c48580bb058e) (w 0x1fe45e487fe9217 0x1fea5e4c56f0ada 0xe346b384ed1476 0x1ff467c83cd0a32)) (q (w 0x1b4433786bf1792 0x2ec22286f90466 0x27c48587870f6a 0x21be43786449477) (w 0xc1c51d8801131a 0x1e1c37c8233032e 0x27c05d890b0f6a 0x9fc47482189217))))) (q (q (q (q (w 0xf742458d990d26 0x6142768aaa931b 0x263422f81610b5e 0xf747468caf0636) (w 0x2e74687498d846a 0x7b446785aa9477 0x28ec2d748cf8a06 0x12fc5ab845f1477)) (q (w 0x3a3414d88ad120a 0x119c6f54aab888a 0x3a6c3f78819030a 0xf9c23f4b9d8e82) (w 0x9442ad8bc98a4e 0x39c6745867b0a12 0x119c6f5cdeb1809 0x1cc43d987bb1ce7))) (q (q (w 0x233c7388b9d1556 0x3aa62b687be919f 0x233e0c58305119d 0x39e611a8e7910ed) (w 0x18843c38e710ffa 0x61441b86450bfe 0x233c3da8305129a 0x21bc18e48cf8316)) (q (w 0x37a61ea8de890df 0x288c24584891a3a 0x192c41b88bb030a 0x11bc32d4d1d8c8a) (w 0x37a4244446f88e6 0x26343a244738916 0x160a4c6ce8d054a 0x1e4c6028583906e)))) (q (q (q (w 0x8d44c687850e5a 0x25d4244498d87ba 0x8b418c8a230916 0x20dc43786450d12) (w 0x208c0c28467054a 0x3a6c3f78759100e 0x25d63a0878f0fae 0x142474584171791)) (q (w 0xf9c4c84bc98cf6 0x13ec70585af0b56 0x37a62b4874487cf 0x25d45e4c2511791) (w 0x25d648a80bb131a 0x114427684db185d 0x2c245248c9d071a 0x24844ac88bb030a))) (q (q (w 0x192432581d9106e 0x8d418d885d0c8a 0x6141528ad08c93 0x26363c78e9b1046) (w 0x24644bac30512e9 0x27c485818b119e 0x38dc0e3409f8176 0xa5c2228ba901b2)) (q (w 0x122a467c2bb01ea 0x233c69d490b88be 0x11140cb8ad18b22 0x30be04f82bb1a0e) (w 0x224c2598e7709a5 0xc1c1fd842d066a 0x65c12f8297119e 0x341c22280f5115a)))))) (q (q (q (q (q (w 0x27c15d80ed185e 0x12cc1fd842c9127 0x10c0e38ba9185f 0x164414b8e310262) (w 0x111407a88ad04be 0x3b4449818b1a0e 0x11ca449c09f0576 0x84c2e186931446)) (q (w 0xbd4437829b0562 0x7c10c447385ce 0x22cc3228d1d109e 0x11ba239c4730636) (w 0x20dc2e186891446 0x58443781850562 0x11ba68ec2e705ea 0x2cc09d801f0b82))) (q (q (w 0x22ec0c282191446 0x19143258837109e 0x347668e831b1166 0x97c71bc49518c1) (w 0x39fc2328bbe9ce3 0x20ac38287f307be 0x1a4c2bf8488977f 0x336a109c29b0426)) (q (w 0x192c45d848b0af2 0x84c437831d05ce 0x7640d6821a9cef 0x97c69289c70c3a) (w 0x3ab62b287029d57 0x15e417383151d56 0x3d473b82330e0e 0x11447374e778176)))) (q (q (q (w 0x20dc02c81850166 0xb9c322802110ba 0x15fc437831d128e 0xf3c1e6848d065a) (w 0x8cc73f866f0d26 0xb1c73b816907be 0x16605d8bbf0176 0x5445dfc14f002d)) (q (w 0x1fe472281c11cdf 0x1ffc2b3825f138e 0x1643e588010aca 0x16e202cc15b01ea) (w 0x12341b583a508c2 0x1a4c1e783cd0916 0x1fcc1ef8e7f0cde 0x1f7c40588010e0a))) (q (q (w 0x84e109886e9c8b 0x97c755829b1a0d 0x8cc7564e7781ea 0x84e05d8e770426) (w 0xd5406c803515c1 0x19744ca855f085a 0x157e07a8d07052e 0xa6c4378509134d)) (q (w 0x117c2d785ad0abe 0x2ec1838e770426 0x157e1198e9e8427 0x39141098e771b21) (w 0x27c07e8059060e 0x16605d81971126 0x47c109c1371c7d 0x21a47318d07030a))))) (q (q (q (q (w 0x122c489869304be 0x125a4cac7b308ca 0x15940c287bf026e 0x289a570c69310d2) (w 0x97c4884a2786b6 0x122c22f85af1a1e 0x26543e188b515c2 0x1ed43e086f107be)) (q (w 0x224c163819700b2 0x21a46024059813e 0x167429889fc916b 0x23cc322868915ee) (w 0x30142fd88371252 0x20ac3f9874505f2 0x24464ae87df1002 0x2a2432281371bdd))) (q (q (w 0x341c173829b0632 0x36524cac25f1cee 0x20a24fec57905f2 0x26546c889fd0aca) (w 0x2d2a4cac95d1222 0x32741e988231d02 0x24a434489f70916 0x119c60285fb106e)) (q (w 0x27f640087f30e8a 0x1fc2570c3051ced 0x8ac1f34def8aca 0x2024410881b08e6) (w 0x27dc64e875b0fb6 0x20dc49486890aca 0xc146ca8c050bf6 0x3a2c3f743e79bde)))) (q (q (q (w 0x1f1439b8d1d046a 0xf9c22f87e90ea2 0x119c6ca447395c2 0x364457083e708e6) (w 0xf9e05d89fd15c2 0x27c44980bb132a 0x2b4a239c0590316 0x1eec1e987bd0456)) (q (w 0x27dc2458c9d0432 0x24a43108689035a 0x17ec2ff8837138e 0x159460284670f7e) (w 0x1ed43e087310f66 0x3d402c818b08e6 0x16604f80bb1126 0x1e8c23784c91a99))) (q (q (w 0x6bc0da829b0b86 0x1e643a58951128e 0x73447e409f8f42 0xc6c18e821905ea) (w 0x28220d7c6230c96 0x11ce2a8825510fa 0x20dc34485511c9d 0x61c14d8e2c90fb)) (q (w 0x23a443489650432 0xf7c24686930c9a 0x2eec397818b0dde 0x12342af86929127) (w 0x1bbc0cb83df02b6 0x2d2a4fec7a10e96 0x1db42c94bbb8a12 0xa541498a7b023a)))))))))) (q (q (q (q (w 0x2cfc6064d1d8576 0x353627d84e91c16 0x1eb4716c30f1be9 0x38cc22f84651d12) (w 0x38fe2b9879d01fa 0x8642168a270c45 0xa542c881ad1976 0x1df407a82bb052e)) (q (w 0xf7c11984451c7e 0x122c2bf8846944f 0x1e9a423c4651126 0x1e942bd88730a36) (w 0xe341c9845f085a 0xf3424587a906b6 0x1a4c35f8565079e 0x27f42af842f0cde))) (q (q (w 0x1df407a88470f5a 0xf7c51387ab0ad2 0x1e843ce86ef0466 0x157e0cb815b0e96) (w 0x211e31086451cf5 0x1fd43f782ed0c91 0xa0c1438e0c90e7 0x1e143fa82ed1cae)) (q (w 0x20dc42387949127 0x224c4408bc10bfe 0x3a22423c3df0466 0x15cc719845f1c5a) (w 0x19ac66a8b289127 0x17fc434878d03b2 0x1e144408d971b1e 0x8cc1ef88471126)))) (w 0x89381fa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,297137347494770285183347638311),(4,14794586003383372562438),(32,7140235206648326674794322409488401),(44,864793944470593689),(45,15680065752117033402379),(54,129758144512204),(56,16616688715103144019930474951534026758),(69,11678122127),(70,1139544310682984601),(79,263420418393048592329284650241843780740115327113994262),(92,6368958896100940945220406138454056),(93,1425454),(96,126456052187152),(100,116009685147786),(118,842274297670213779),(130,86448231532086434510086161),(140,3547162),(156,76171477085573392427130927),(166,1825580289944514897476308764278790),(170,12483526811),(171,1414228693312036890),(180,1134986277444886544),(192,436899746758737942),(196,2213875031462885277722),(213,1819509228529057826),(215,71116131911253092294913902682617126936),(216,255045873673483133110011969546),(220,10847144912192706764806),(231,1188999232510689289),(232,1621361843598065703),(239,1342104577880973322),(240,94911671576630870917136430),(241,1342130966965346314),(265,990894732896010267),(291,869298093920878737),(301,11289920813158069854226),(312,36272091640008663909163026),(316,517249969341432039186687935647780430217282),(340,1116998270905163831),(365,6936818042713054355603),(395,2398346976349431128102),(421,14794739153262386675778),(431,1468229558448218118),(434,126457260597382),(442,9335115465721481019580),(460,12175328519691929477130),(462,282281160255261593010564563010),(463,15705137290),(465,390664928846842927453434419240071281958938),(473,68457777383735339923533166142359355421),(476,129207784546474),(485,555396320233986056471815510634630354583562),(499,5132063704507392524902003492659265),(503,16107839632),(504,117112015749264),(506,1522279351851835410),(509,133055135768722),(515,436899197539819542),(521,9298280542513844240568),(528,1099011914909556887),(538,4612231007314788229149),(545,119310703411353),(553,2974049),(555,29319845736436971480891418),(567,123314123386407213708361757),(569,41375953785296415340883853274931159069),(571,307037240588872625725987373084),(576,16913244316),(577,4169432588351825117201),(584,194620672491619),(585,194621209362531),(587,1094478076094898330),(588,16242229475),(589,16242262243),(609,1000352270272718893990535364642),(611,13282196222757367775272),(618,1117025214175772872),(634,277331515939669825596508405794),(635,307042076882518961542083969090),(636,1639378441600868433),(654,15906709713),(663,13577366650333239771233),(678,309521584144385946649568280610),(679,7708187196958688130282974519984208),(680,86749614864629408065093692),(681,13724936103172250435636),(686,1117027414004564156),(687,3894683206260644474607191143694383),(696,1837534626316075062),(700,4612231007314788229180),(704,8215316761691995404733564278341698),(705,86744892178375570572714032),(720,8458074324795364698291946002014234),(723,136355885326525),(729,14351864145614343323654),(730,1860046026913169450),(731,14499438098204019736582),(732,297135835857880420980431011864),(733,25841342136342),(734,117269494144196338226946082),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665910306),(738,3449143),(739,3023169),(740,1932180591798354000),(741,3547451),(742,32644945174220210195259430),(745,3252489),(746,1769969632627982370),(748,3219725),(750,3318029),(751,3350797),(752,3481873),(753,3514641),(754,3547409),(755,3350805),(756,163424406938721689829441093638),(758,3449113),(759,3547417),(760,16616688747293212372292601787174699014),(761,1094498968359362743),(762,3416349),(763,3547421),(764,1292601820317581404),(768,157783140196390),(769,53332488618010),(770,1787984031137464354),(771,1805998429646946338),(772,14499591248083033849922),(773,2434171433598455644908287993331766),(774,1819520227806593078),(775,846779546028261515),(776,3186983),(778,3186987),(779,262473513392659556898819031050),(781,3350827),(782,1364693503376367672),(784,3481903),(786,4169432579003291918374),(788,3350833),(789,34458075451054643992657938),(791,8855301942176215605295),(792,157786428899408),(794,173179591688272),(795,2213875028714106208294),(798,14020088509750529450013),(799,307039355139028688265290203164),(800,3350845),(801,15705358563),(804,508960088569380911),(806,3547457),(807,3187043),(808,129206173786266),(809,3187015),(810,14647165200672710262850),(811,76473745663678468708729019),(812,14942313105852063088706),(813,15052993570294320398402),(814,136355885244595),(819,3023183),(821,3481935),(822,3514703),(824,34458075586179676921987090),(826,124804368777350),(827,616566985867709923647262564412),(829,139104597450940),(830,1121528814205984976),(832,3514715),(834,1085473625417711761),(835,80273610948643),(839,508966138500882524),(840,8929066404873044705419),(842,80273610948709),(843,62871706699349633019265160),(845,1121502422637977753),(849,37783101309053563100954672),(850,1134992874514653275),(851,1562807901146923050),(854,139104530219221),(857,1035908187906162790),(859,127558851551271),(860,37783101309060161311834200),(861,1089951383434608754),(864,3416435),(866,297140974714950986839901093940),(867,102266796662923),(868,1080944184179867760),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,1950094376470700049),(873,1090000867430719627),(874,2842959),(876,1878069771338743868),(877,1878034033922162714),(881,1558330689396105290),(885,190772851515484),(890,4612203982417885093917),(902,106115422945456),(917,8966153550553824026798),(945,1121529913650503881),(948,940939013525403965817992208413),(950,9187564044322335940742),(951,6694002338150963068786289970577479),(952,139104597401788),(953,132506923434129),(954,75264192600716640590872729),(956,297137347494842340577020018722),(957,9335174018564219273410),(1010,1134987379708313724),(1046,783705507583754289),(1047,1639378441399517260),(1048,56826413437437686773571754),(1049,1504264404458881094),(1050,121510599205058),(1051,3383583),(1052,2629919),(1053,21542158358),(1054,1117019161626460249),(1055,4612122915974116999197),(1056,157784281153584),(1057,1117024659184681049),(1058,157236270161942),(1059,76169041687449370225926161),(1060,157784281120816),(1061,19193585689),(1062,1094503917638443206),(1063,3383599),(1064,157786428866640),(1065,2891798),(1066,3383611),(1067,1711502556964552764),(1068,8855473062466563088465),(1069,247613398103517356856889901090),(1070,292766964349526058),(1071,100615380738099),(1072,119311240405195),(1073,1508768004556062768),(1074,584374197285134641396436189324),(1075,133605830647955),(1076,3547423),(1077,1058448728514674830),(1078,96725208244848651621761071),(1079,6936817980582996082735),(1080,828762948495417479),(1081,76171181509775664832012335),(1082,37783101309046964621803567),(1083,1441214007528063023),(1084,1080949679992873053),(1085,9335169497371264868506),(1086,710653754063751266550499999804),(1087,55312968226154127261294634),(1088,19193880635),(1089,15436529785),(1090,16644882614),(1091,1360145915297792047),(1092,8965991420966902775942),(1093,129207850967130),(1094,11806479192865622130736),(1095,8296446400106786553870087828602914),(1096,109962371203209),(1097,5050770648939549374428581024096273),(1098,126457864577158),(1099,132506990739631),(1100,1062978716488294539),(1101,132506923163787),(1102,2482202),(1103,16980541611),(1104,2629947),(1105,4611978784842518511658),(1106,725165861937872960),(1107,9335137998014409965762),(1108,1044962122311065775),(1109,559606930624056423382736355374),(1110,136904768422041),(1111,1139547611231568050),(1112,1139543212648317130),(1113,35738154827798),(1114,29058883613),(1115,3121505),(1116,4612208489316651499580),(1117,3514721),(1118,2892097),(1119,176478126571600),(1120,360328655341477930),(1121,3383643),(1122,2892123),(1123,1418684466264096827),(1124,3416379),(1125,2580767),(1126,80273610948698),(1127,9187437916044978790553),(1128,3121499),(1129,864771402066083904),(1130,80273610948704),(1131,837749804301860922),(1132,106115557163168),(1133,12953518240),(1134,139102986444960),(1135,1040432131049119914),(1136,3579082729848245289008),(1137,176474837868582),(1138,8486326530506415587462),(1139,819735405792378934),(1140,3547439),(1141,96768768458891),(1142,106115489980576),(1143,139101174358176),(1144,1040432131183337622),(1145,3416445),(1146,3514655),(1147,136905573728409),(1148,1139547611231428761),(1149,977381181140508729),(1150,297135834677153679077911314456),(1151,235851754471504),(1152,14315123807345938333762),(1153,58639839069356077190865030),(1154,1139547611231617208),(1155,106115422945458),(1156,103366643826827),(1157,193528878342224),(1158,1058448728581857446),(1159,1062978718233223343),(1160,1135043456009175105),(1161,136355683762240),(1162,136352328237120),(1163,16643784759),(1164,16644489312),(1165,1139547611231699122),(1166,1094504467595583658),(1167,292766964349526054),(1168,3383631),(1169,2892111),(1170,23690084422),(1171,53332488618054),(1172,3416411),(1173,9298280537558256320614),(1174,2744607),(1175,19260899398),(1176,1139543210634641553),(1177,132504104698016),(1178,139104395731104),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1182,8486340029205837258813),(1183,8929061886975671803965),(1184,121509726724252),(1185,9298212941231439749181),(1186,15503745190),(1187,35737886392342),(1188,74957828291419568188227608),(1189,134156727894233),(1190,10469769243),(1191,842269899086741643),(1192,26391433494550),(1193,1139523416203935892),(1194,1117025214578606256),(1195,132505715417264),(1196,3481969),(1197,837771247530205330),(1198,16912711773),(1199,15772238013),(1200,3383659),(1201,94905289007684416478355482),(1202,1441187618644942865),(1203,292764765326270502),(1204,123616834470152191827386402),(1205,2974017),(1206,842273746773524627),(1207,4612208486566060326968),(1208,1035927975893524519),(1209,2398346977999235465242),(1210,5132063706018697409411572462395489),(1211,247607957051741242705001398278),(1212,940931152814725640233459130428),(1213,4611978784841914466321),(1214,1445688469694529562),(1215,9150422825756194070571),(1216,102815746965565),(1217,19194404886),(1218,14020088509751603503133),(1219,129207784136843),(1220,1085497266260017296),(1221,129207784038539),(1222,74962256073003291021680700),(1223,1139543212648317098),(1224,134705007132828),(1225,8966180598543021744322),(1226,623996740100554293629346652207),(1227,3481963),(1228,12685009038),(1229,13355929156955450859567),(1230,3416427),(1231,111230510447942460804562992),(1232,1950091627960090666),(1233,1085497268072218825),(1234,1139544860908855483),(1235,1080959577744744497),(1236,138555110088899),(1237,14020088508102268911676),(1238,13577366650333239574576),(1239,121510599155912),(1240,9150670557827942711496),(1241,7084387452663326171179),(1242,121510196502728),(1243,9298280542513307254996),(1244,874060931337305936670510252112),(1245,111230362855973273595412528),(1246,9187577558973267247304),(1247,684627416971264024),(1248,2028404386284037923460473700827142),(1249,22415990864),(1250,9150454358654328242328),(1251,1094477526070509718),(1252,1094477526070542490),(1253,106115422830746),(1254,132506990543041),(1255,13577348635934797078569),(1256,139103993299101),(1257,133605831188693),(1258,106664910053514),(1259,124807925784691),(1260,2842911),(1261,247615514018863101733507317766),(1262,1085497268072161446),(1263,1099011915513651410),(1264,16980541660),(1265,1441220604597829661),(1266,1441187618846343197),(1267,2343067),(1268,508960090381549642),(1269,13356005721448725102666),(1270,13355909257),(1271,1121528813870252208),(1272,869298094524833945),(1273,9297978704020017471542),(1274,414381198463688726),(1275,1558304301117038621),(1276,16175136976),(1277,133605831155925),(1279,601696894284350887331099623488),(1280,8523269556600267137170),(1281,8892375597952794116272),(1282,53332220182554),(1283,53332219740177),(1284,157234122432534),(1285,13691871370),(1286,62871522110311706454532236),(1287,12765709902292852490266),(1288,190771777732696),(1289,3579082731499056414746),(1290,1099011914909311159),(1291,436897547735482390),(1292,1657386792527921249),(1293,193528073035868),(1294,911199133549191299056666550380),(1295,9298276039463033012434),(1296,226513421869148),(1297,193522167455817),(1298,869298094524833937),(1300,228704928890968),(1301,15772434634),(1302,1558296054712582203),(1303,869297544769020057),(1304,1139516820946133145),(1305,9187577559523492823249),(1306,1589839395724034140),(1307,73450914385104509913620614),(1308,1121502422705299616),(1309,9335142493365753831606),(1310,1085497268139327633),(1311,309519165923789313520106602544),(1312,616566985867709923647262564411),(1313,238050374803478),(1314,1508768004824694864),(1315,97025484331347158980231216),(1316,13577312604388260847663),(1317,193528609906780),(1318,1035929081647349934),(1319,950360688727310483),(1320,190771777732688),(1321,37783212016548400826384464),(1322,37783396483989137116569680),(1323,9150666051479267770566),(1324,209463475404888),(1325,1121530463808970968),(1326,75264229494205337832972438),(1327,1139547611231781084),(1328,226505905635408),(1329,129758143275051),(1330,106115154460825),(1331,1414180314733232170),(1332,297140974715023048830643142690),(1333,1085497266327126161),(1334,1121496923670519958),(1335,129207449002173),(1336,132506990543019),(1337,53332488618058),(1338,53332488568849),(1339,11806425149669825175577),(1340,53332220182598),(1341,101167352135815),(1342,5369282586),(1343,1121530462130938039),(1344,116560246309013),(1345,1085489020191482032),(1346,1035943925054292115),(1347,6936818042713121456274),(1348,12550815898),(1349,864759854442192960),(1350,109411771653769707727052827),(1351,2842650),(1352,101167351906343),(1353,1292566082363998234),(1354,76473708761179823231574216),(1355,133605831123122),(1356,5369315354),(1357,4966629402),(1358,1292583126337929242),(1359,136905506963669),(1360,4612194984015260246045),(1361,9187573055923462799573),(1362,106114684551325),(1363,1441218405574606873),(1364,1558314197728321565),(1365,42041886152211252515192384125105872943),(1366,1630433372470599754),(1367,9298276039462093471922),(1368,1094503914685292727),(1369,1032515441575152628765896966170),(1370,134156726722611),(1371,9150449852305653301398),(1372,62127373238289),(1373,136905372786896),(1374,4612208489316651565116),(1375,1139540462862344379),(1376,75264524642109967362801817),(1377,1878069771875614780),(1378,37782510941183410327478320),(1379,238048629981240),(1380,1292601820317450300),(1381,132505111232621),(1382,6604497364079528575018),(1383,1630397080533745738),(1384,41875732722062780304982824209632960665),(1385,132506923434160),(1386,1121530463137759433),(1387,111233498888057286883606625),(1388,133605830336563),(1389,132506990280785),(1390,7158129430352400441490),(1391,277331515939669829996165791810),(1392,76473524050518864042663983),(1393,19193618461),(1394,106115422879904),(1395,132504104689824),(1396,133055471313042),(1397,9150666051479267909830),(1398,132506923630768),(1399,136903694131257),(1400,114857140314784724117061689),(1401,4169432579004432842800),(1402,1121523865061171383),(1403,1558314196654506013),(1404,869298094457725081),(1405,66498742345056558871937164),(1406,534854176828931903333271257224),(1407,235851754438736),(1408,139104060407965),(1409,508963939007823920),(1410,139104395854013),(1411,1558304301117038674),(1412,183626025934922),(1413,1932097572630626384),(1414,1139532215182966941),(1415,626470506366937841476809498769),(1416,73449401725068866288173190),(1417,27808651491857247890653210),(1418,101167351095335),(1419,3394610777814538313753),(1420,1094504467595583690),(1421,2974031),(1422,139104060407985),(1423,139102986543292),(1424,4169446099150976016472),(1425,508966138500882520),(1426,1085495067505336465),(1427,563008783400542234),(1429,9150666051479267860680),(1430,175934277034049),(1431,14020088509751939129436),(1432,132506655146185),(1433,1085473625686147217),(1434,136904701657289),(1435,1094507216374653129),(1436,132506654998729),(1437,133606435250378),(1438,132506990485703),(1439,132506990485680),(1440,227056332529744),(1441,127008761258150),(1442,53332220182602),(1443,127008761110663),(1444,70729023338891939890790458),(1445,132506990542993),(1446,1139516821147566234),(1447,76473524271223836979593404),(1448,9150454358104572559512),(1449,846779546028187787),(1450,1058449279075721355),(1451,4169432588352093691951),(1452,127008760471623),(1453,15772180667),(1454,139103993028762),(1455,129205569806490),(1456,1292601818639646749),(1457,1094477526137757862),(1458,819746951604134034),(1459,9298280542513307254985),(1460,175934276116540),(1461,508966136890081328),(1462,1121502422705299632),(1463,1085497266528592017),(1464,1044962122311057582),(1465,1139544862318362829),(1466,8929061901822569136274),(1467,136905573728345),(1468,227056735232074),(1469,9187564032779745771696),(1470,136903761952962),(1471,1121515617918664857),(1472,1121502421899804825),(1473,9298280542513307295960),(1474,76171514204273961841959128),(1475,616559426170573551440616980560),(1476,139104597016753),(1477,9298280542512233480376),(1478,132506990739645),(1479,616559426170573550890861166672),(1480,139103993299146),(1481,1121523865061171353),(1482,75263601827462591661482076),(1483,1441220604597854264),(1484,1441220604597854256),(1485,139103993299131),(1486,1080992563899269217),(1487,1089974476467519658),(1488,9298280542512233455817),(1489,127006881423459),(1490,102816619479187),(1491,1121528813869989969),(1492,1121523315103948953),(1493,202867479421002),(1494,106115490054193),(1495,138554908754137),(1496,76171514204269011489194167),(1497,4169432588351825379376),(1498,136355549880537),(1499,12765561280206010277917),(1500,846779546028163211),(1501,139104395853969),(1502,1116992773347090489),(1503,7158178960051690094726),(1504,37782510941179012280967216),(1505,1094503917571096746),(1506,37783101309046965024546833),(1507,4464548965583463874585),(1508,9335137972173873053841),(1509,15089733922307694616582),(1510,1441220608355999797),(1511,14020966716625669070901),(1512,4611978784841981575194),(1513,14942272563556993163270),(1514,1441187618846318617),(1515,122105197422654854925770786),(1516,123617129618057371515781154),(1517,100067437764751),(1518,3579078226249758515226),(1519,792729752825897095),(1520,1085463728873414798),(1521,1058449279075868826),(1522,72846377854976078946623630),(1523,132502896590990),(1524,11745411214),(1525,193528878342232),(1526,3579082731499056414794),(1527,129207784259722),(1528,106113610784913),(1529,1094478076094660755),(1530,62871485144761566481203340),(1531,8117414157133615882380),(1532,70427603630808318149271692),(1533,16980345009),(1534,103366643761299),(1535,74962293182699961126068424),(1536,990879889489084564),(1537,94905289007702009469853725),(1538,19193880605),(1539,1414234190802927642),(1540,166037463367727),(1541,1121528813869793431),(1542,114912589840528),(1543,58639839069350577686372486),(1544,8966135548799832473746),(1545,1040432681274695830),(1546,132506721845419),(1547,8523413684433464967302),(1548,3947873480190300905498),(1549,3984978645767281836079),(1550,599232499111764944048062873734),(1551,1139544860371943580),(1552,6862837375892594237487),(1553,132504104689848),(1554,599232499111764944048062873743),(1555,127008760782983),(1556,11806479192865622056977),(1557,1035880694544719911),(1558,1121528813870399654),(1559,599233407466485261333368586386),(1560,1049448126262599814),(1561,2068969203979630533421375311396870),(1562,9335174031210079281335),(1563,9335174031210683621558),(1564,126456723587136),(1565,15436529760),(1566,1657386792259026961),(1567,131956831862896),(1568,62128917250122),(1569,1080966175620202523),(1570,1585335794821431325),(1571,292764765796040729),(1572,132506923581610),(1573,15772434619),(1574,1099011915513610422),(1575,138553901629564),(1576,1058470169796755610),(1577,103915661418662),(1578,23287431242),(1579,7158183480145401471146),(1580,873801694353686703),(1581,4612194984014522171440),(1582,1139547061408850107),(1583,8892204438074390962322),(1584,1135043461848514738),(1585,105560297529408),(1586,1116998273120755879),(1587,127008760971335),(1588,1139543759182545066),(1589,139103993348283),(1590,139103993348271),(1591,9150287705671201398812),(1592,1116976276981891161),(1593,4868362679073686009366039065919628),(1594,837755298839748666),(1595,1002768005516987078039959044162),(1596,1504261105521393734),(1597,183625623232592),(1598,1053939631328673808),(1599,100617260753031),(1600,138548934877277),(1601,1139547611231781052),(1602,1058470169796796554),(1603,1040455770549117063),(1604,96768768532615),(1605,8523269561548874842287),(1606,7158165463547868733606),(1607,121510263660700),(1608,1121528814205984944),(1609,1139525618113200299),(1610,132506923581615),(1611,1121530463741853880),(1612,132506923163790),(1613,15906234534),(1614,193521630584924),(1615,134705611301043),(1616,65289410570967669760229521),(1617,1139516821147680944),(1618,1558304301117038618),(1619,1085484072456175761),(1620,131957033476281),(1621,13355929156955920621615),(1622,1094503917571219657),(1623,97025631923314147166126128),(1624,133605830836371),(1625,111612913737874),(1626,1121528811319943351),(1627,9335151509361906958493),(1628,1121502422369714342),(1629,134704335896755),(1630,1135035757280059467),(1631,9039854957905986379926),(1632,710652844971044110869247565853),(1633,139101174431920),(1634,139101174431919),(1635,96768768655499),(1636,1089973376754573478),(1637,1080963972637270070),(1638,62128917250074),(1639,193521630584920),(1640,73146875099735434166681735),(1641,4612208486566060294173),(1643,128106460790951),(1644,235851754471512),(1645,1134986279256858705),(1646,702640713217220636),(1647,130303940485286),(1648,13356005721448725102634),(1649,14027415690),(1650,8929260061856313491623),(1651,74962293209700666021634215),(1652,101167351849095),(1653,75264635363083714307678375),(1654,75264635363083714307678358),(1655,7158129430351393734795),(1656,1117024664487215270),(1657,873798943158386822),(1658,134700376170642),(1659,1121530463808970936),(1660,79172421288017),(1661,1558304301049856026),(1662,1630361895557619754),(1663,85772310077578),(1664,129204428857510),(1665,128103306305670),(1666,846779546229465235),(1667,101167352135833),(1668,9298276039463032807607),(1669,139104395952316),(1670,1139547061408899260),(1671,139104127246514),(1672,106115422945455),(1673,138554908754131),(1674,1089950282312196177),(1675,1116978477884440669),(1676,914334090999971996),(1677,500184299868763656465291255862),(1678,75264524425910794151272601),(1679,123615100178949695544115210),(1680,102815746990234),(1681,8670811983992216232071),(1682,1094478076094898346),(1683,869298093987963025),(1684,101167352135827),(1685,1094477526137757831),(1686,18777373889419200718953653516160606242),(1687,9187582046078072463510),(1688,1139547061408858300),(1689,9335169523210190807223),(1690,102816283967549),(1691,1053969871388590215),(1692,136903225057464),(1693,9298262511619103187123),(1694,102816284008587),(1695,103915594236043),(1696,102816686727315),(1697,6899911046516069187731),(1698,1139547061408465073),(1699,129207784317098),(1700,1040432681274720431),(1701,15200680128819680116784),(1702,9335137998011658223760),(1703,1135044011537268920),(1704,9187577545776577298584),(1705,1099011912291991699),(1706,4169428081451716706321),(1707,103366643802259),(1708,16242229430),(1709,10469466139),(1710,19194413115),(1711,9187564043226314096814),(1712,139104395731128),(1713,8633778821027248619567),(1714,1139547611231748280),(1715,7181434955),(1716,133056612319338),(1717,481935743770910742),(1718,1139516821147631786),(1719,1139544861982597307),(1720,69520392784293677801554054),(1721,96768768655403),(1722,56221544654215406439940154),(1723,139104932995265),(1724,15436529779),(1725,12214755418),(1726,12214755424),(1727,16241836128),(1728,16644980918),(1729,16643940448),(1730,16644980832),(1731,16644980826),(1732,837755298705260571),(1733,128655075205226),(1734,12323478983612450865206),(1735,409860004905345066),(1736,16241336416),(1737,69520097501215630387707951),(1738,133051376934940),(1739,481935191867523119),(1740,62128917282838),(1741,13087752347),(1742,103915594268838),(1743,1441214007528095791),(1744,1441187618913443865),(1745,1085497267400867984),(1746,292764765258956817),(1747,1099011913835569335),(1748,106115489857681),(1749,9335137998013805895825),(1750,130307631538351),(1751,1067467471634702478),(1752,170157800778040553344717729201773397532706),(1753,123617277192009961460531234),(1754,1630397080600928330),(1755,123315045737123898500644930),(1756,157240296955963),(1757,1040432681274515591),(1758,837770698042949747),(1759,13577366650333239713840),(1760,37783101309056310873382959),(1761,1414224295198343194),(1762,1058442681200525451),(1763,12987070839973862924305),(1764,20771215915288153484462596383238602758),(1765,1837524727892598790),(1766,252561531298705554139634548742),(1767,14351864159359312551942),(1768,3579439765654551956539699665433716914592956476),(1769,1121528813869990059),(1770,1657386792259166225),(1771,96218677100593),(1772,562985691307548698),(1773,10035389077813222014983),(1774,53332488175633),(1775,14351864157160289263626),(1776,616567590700032047328494035089),(1777,68723436568605),(1778,3579082725450198745136),(1779,9335137975472475209885),(1780,136349911277596),(1781,58830046847005),(1782,126456052375695),(1783,16241336410),(1784,12765583798204147130397),(1785,9335174030111171993776),(1786,1139547611231649980),(1787,96725650417215588662698010),(1788,97025189147419779678306364),(1789,8892393622247847895185),(1790,8892326058356624605360),(1791,2028404386284037923464322595741730),(1792,14020088509750865256508),(1793,9335137999113586016450),(1794,199567870754904),(1795,166038134448166),(1796,116010960470195),(1797,1139543212648169648),(1799,157783140196394),(1800,1032536902406527520764768780347),(1801,4594123672187370753783784978114552469471485986),(1802,1558304301117038651),(1803,129758144315567),(1804,15772238001),(1805,9187564032778806100113),(1806,11585037196439035723823),(1807,14352854957876551573538),(1808,76473450484233247349244080),(1809,1121523314298642585),(1810,1085494517279621265),(1811,1551067338717983265656541540310680237975938651846191939618),(1812,1878059875062857770),(1813,1558366973212573755),(1815,157242512302119),(1816,134702188167317),(1817,3579082717203190374417),(1818,1135043453593067613),(1819,9298276039463637147826),(1820,102815746990219),(1821,127558852329543),(1822,1445685720177303575),(1824,15906332826),(1825,710651031360953757292124667930),(1826,614074783519772515562980499480),(1827,2629658),(1828,12765709907790813421594),(1829,1094503917571121322),(1830,129206375235754),(1832,136905372786877),(1833,1121528812595069073),(1834,129206375235771),(1835,292766964282212369),(1836,8892271992068801568913),(1837,9187527987483609186358),(1838,131951059804241),(1839,76473745654660269773086736),(1840,106115422945434),(1841,995398333932773533),(1842,193520556769297),(1843,96218677125262),(1844,102816082436238),(1845,127006680727726),(1846,792729753094332555),(1847,873801142584434822),(1848,76171477315286115515064503),(1849,58830382391325),(1850,139100771729547),(1851,73449180359634183055220783),(1852,11807276356388348420143),(1854,8486475166888049688710),(1856,9335169524304802873450),(1857,9335119933581074186256),(1858,16617195810013112862227187352484405254),(1859,292766964282376209),(1861,139104395952315),(1862,76471494575357098660921391),(1863,1139547057717436570),(1864,4169450602750603173935),(1865,58829979566106),(1866,9298239962829606625341),(1867,515036254834863527255426039944),(1868,136349105971216),(1869,131951865233435),(1870,4169401060404111015983),(1872,12214804570),(1873,16644489306),(1874,1135043457753817181),(1875,138555109589116),(1876,133053792387127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966437,get4 s1966437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfa1d1c2ed0745 0x397c61b862f110e 0x1bf438183a30e0e 0x17fc310856f0ada) (w 0x1bdc379814b1102 0x11142b988930dda 0x10b401a8c308de7 0x22b42c882971976)) (q (w 0x1bcc07a82bb1a0e 0x11da379c0bb088a 0x12341d288938862 0x19bc34983cd1446) (w 0x1e143e28e330da2 0x176a368c3df0fe6 0xec403a81cf0ba6 0x25c04a82190916))) (q (q (w 0x76c2f086210d12 0x363c50385ff106e 0x1654368814b1102 0x73e11983df108e) (w 0x73c2e9ce990dd9 0x6b414d8296839f 0x191410c89650bb7 0x1b462ff88370c42)) (q (w 0x22ec6e885770919 0x192c0ee846d08e2 0x30a44bd85110af2 0xf7c3fa887305da) (w 0x224a423c7c50fd2 0x288c245848d0762 0x178434483b1812a 0x1f141ef85ff106e)))) (q (q (q (w 0x178c45d83b090e7 0x85a1d8c7c507be 0x192c311831b0592 0x165443981850762) (w 0xec611987f3108e 0x8cc1d886d11101 0x8642ed831c8da3 0x23241768e10908f)) (q (w 0x13b44cd8e8290e7 0x2c641c986fe9127 0x149c1e98c0d079a 0x21cc3838893167e) (w 0x211c1158235134e 0x15942b387030dfa 0x2674310866b0c8a 0x22042fd85ff106e))) (q (q (w 0x3d436886f70e0a 0x3f42af86f3039e 0x65c0ad80590176 0x224e2b687fe8abf) (w 0x6d44fec7f9186e 0x289e40187fb0f0e 0x6b451380f514d9 0x1e1c07a8846944f)) (q (w 0x30a451388010ad2 0x365c31086450432 0x220411985ff106e 0x157c3cf87e70df2) (w 0x27a2afc0590176 0xc7418d827304fe 0x15bc3d1409f8432 0x27c11589ef04ff))))) (q (q (q (q (w 0xf4c32285ff0c42 0x301441b86890916 0x330470587ac813f 0x1df40d782bb0456) (w 0x1d2c07e8573013e 0x122c1e988f50f42 0x27e60288370d12 0xc7418d827317b1)) (q (w 0x196c3d68e0b0456 0x27c3d584310766 0xf4c1ea83d90f4e 0x122c2448c9d0f4a) (w 0x24a4322868913ee 0x31d460285fb106e 0x1e643d0879d0e5e 0x10c098409f8e96))) (q (q (w 0x341c14b8e310eda 0x1fac2b7878501ea 0xa6c45685910992 0xbac32483190fde) (w 0x20dc22286450e6e 0x21dc5ce43b39aba 0x155461b829b14b6 0x1d0c1d18747120a)) (q (w 0x1cb42b7856d0e7a 0x15cc41b86450e66 0x9f43c4862a8747 0x2f4116826f0a6e) (w 0xc6c18c82cf02c6 0xe8c17584671be2 0x17ec49488c90bea 0xd92137c8370c8a)))) (q (q (q (w 0x10b402480430966 0x16447188cbb0262 0xaec6838297115a 0xecc0a5826f01ea) (w 0xe8e05d8d5d088a 0x5940ed83d500e5 0x177423782cb0916 0x341c5eb85c304aa)) (q (w 0x1e14116829b055a 0x4f42b4831b0632 0x1f1439b8a2305d6 0x17d43f987e90ea2) (w 0x1a2432285fb1192 0x1cb20b2cd5d106e 0x382c3c641db9bd2 0x2634115827d07a6))) (q (q (w 0xc64167848b13ee 0xbac23386490636 0x24a4464813903b6 0x20dc34486450bf6) (w 0x31da09ccd5d0296 0x28b4165c489071e 0x118432c43b39446 0xece51183b308c6)) (q (w 0x2f5c15682e90631 0x1cec39487450766 0x95468345f58e66 0x1cce18c82cf0536) (w 0x3d442385f505d6 0xe8c0b2814b0272 0x24a431086450d12 0x17ec2ff88371192)))))) (q (q (q (q (q (w 0x16405d809f1aba 0xe8e2af818b0122 0xa6c13e8d070f0d 0x191416782550632) (w 0xbac2fd88371192 0x1f9c39c894d1102 0x157c0c583a30f3e 0x191442343a380b2)) (q (w 0x157e2ff88370c42 0x1f0a020c5d10081 0x122c22f846513a2 0xf341c987bb07be) (w 0x1ed4378819707be 0x370c5e145d18f66 0x244c33887b9017a 0x10ec2b985650ace))) (q (q (w 0xf641ff834b0cf2 0x1ebc3db848b0912 0xe341c784670296 0x37c44fb8a2d0f76) (w 0x17440c5873108ce 0x2324494866b0d12 0x22042fd85ff106e 0xe8c3da87970f66)) (q (w 0x164a02cc0fd00b2 0x1e2447e43a38992 0x6bc47a8c048877 0x6be3c487490e5a) (w 0xeae2cc83ab15bd 0x174619d8335096d 0x2e7a33cc2511c15 0x26ea47ecc3703da)))) (q (q (q (w 0x28ea4c6c42f090a 0x1afc4c649bb9bea 0x17fc3108e78944f 0xb8251dc8370c8a) (w 0x1f40bc4a6d83d6 0x3641a7847c9653 0x5e40b981eb002e 0x2f66181807d1a42)) (q (w 0x54a261cbd70985 0x3a52614c00b001a 0x139a63bc31910ee 0x2a02660ce4103da) (w 0x4ae099812b082a 0x1f466ac1fb0149 0x7ac6904dc39a42 0x10c6748dc29ba3))) (q (q (w 0xb840ff81728087 0x33643114dc38606 0x37a66d98db699b3 0x1f840218dd1002d) (w 0x11d43a1404381da 0xa5c014812a9c1b 0x149a078c0f114f6 0x562095cb3f181a)) (q (w 0x83a716c00b001a 0x9445764e3385ce 0x2c345bf8ca095db 0xc3c06b8bf708f6) (w 0x2fdc6594b7f80fa 0x11ec58f4ca18792 0x25fc40e4b1f861e 0x393e0a88dd09c7f))))) (q (q (q (q (w 0x21b60c2813710d9 0xa06140828312a1 0xc7471ece3d128d 0xb8273cc2811cbf) (w 0x13b409b83d314e2 0x22ec2cc81850916 0x188c3c788f311ea 0x8642a58b570c3e)) (q (w 0x10ec0e6859103ae 0xb9c17b886f0536 0x2d5e73c874901fa 0x10141ec89db07a1) (w 0x122c25681b7028a 0x1e2c0c282190b3a 0x213c49088f31176 0x191c3258677106e))) (q (q (w 0xc6c470878f0c8a 0x1e142328b570c92 0x2ec73c87890e92 0x15ac5558e5a836f) (w 0xa6c45689050f22 0x1e540d7830710de 0x111407e8e790f0a 0x6be05d8445036e)) (q (w 0x6de560833b1bc1 0x15bc2b687eb0fe2 0x1fbc5abc6f71557 0x17c273dc4450f0a) (w 0x13d22f8c8050f9e 0x196c13c83ff160e 0x122424583d507b2 0x20dc49488f30d12)))) (q (q (q (w 0x377a27ac4650bf6 0x13d40c381850292 0x1f5c6d985bd160f 0x8b411a88070eb2) (w 0x1f3c13c4ddf85ee 0x149c4f784ed100a 0x122c1e983d507b2 0x20dc47986890912)) (q (w 0x1d542f84e7f8bf6 0x22ec24583d313de 0xb840ec821b0c46 0x39c07481370292) (w 0x39fc0c38185050e 0x8ac2b7856d1bbe 0x39e17b82e708ca 0x15ac2458ba70f15))) (q (q (w 0x119441b84f50d12 0x1e3c3c087490f12 0xe4c0f6878c81d3 0x86c311866d07a2) (w 0xb8400f802103b2 0x61c0c2813717a6 0x1e046d98bd701d2 0xbdc07387890e92)) (q (w 0x8b411a822b05ce 0x21f43228b6881cf 0xc0c74d40e9906e 0x86c0ec8df905c2) (w 0x4dc18c8645109e 0x61c0c28283050e 0x8d4115856f01d2 0xcd421640e98b2a))))))) (q (q (q (q (q (q (w 0x61c70d80df0672 0x16442a887910aae 0xc643c5829b0ad6 0x1e3c3768df90cee) (w 0x111423280e701d2 0x39e11982350456 0x1d1a074ce410a4d 0x39022f8c3050606)) (q (w 0x206422f83930dc6 0x208447e8df51906 0x24aa371c8251022 0x14a44f7880f1c16) (w 0x122c22d83d30726 0x20dc34485fb1252 0x23f64dd892a90fb 0x26ec1e684ff1979))) (q (q (w 0x23f4294852507a6 0xf4c09b80e891fb 0x23f422f848b10fa 0x24a42b7856d0dc6) (w 0x1a242ff866b0bf6 0x168c64849bb906e 0x1e442b5878b11fa 0x1e543c7867b0aaa)) (q (w 0x26ee2ff866b1376 0x3a447e83d31215 0x24a433688bb0dc6 0xa1c10d861f0c46) (w 0x76405d856f0ada 0x545bf40e985c2 0x1cb433d855504ce 0x3a43ca878f0dda)))) (q (q (q (w 0x301406f813705be 0x3a64dd8187030a 0x16944108c911025 0x15bc2b6892b120a) (w 0x99c182879484cf 0x99e22288ad0b22 0x191441b8c050be1 0xb9c133829b0632)) (q (w 0x8ac73d80e701d2 0x1640d78233046a 0x2c1b240e78176 0x19ea074ca0b085a) (w 0x71a0d7c7910aaa 0xa412f841b185e 0x22b42c88133025e 0xaec14b829501da))) (q (q (w 0x16422280e701ea 0x16f42b68b0681cf 0x202c3ef82f71b66 0x99e11682350eba) (w 0x15b414184f5030d 0x37e418c829d0b86 0x202c3ef846504ce 0x208c116822b0eba)) (q (w 0x2341ac4267846a 0x389458788270a0e 0x1e4c3f088850ada 0x1c144ba830709eb) (w 0x208c13382331056 0x1fcc73c822b046a 0x169607387930176 0x4dc437829b0085))))) (q (q (q (q (w 0x157c6028745030a 0x1d1418187f301ea 0x3d43f9855f180a 0x13b420285988087) (w 0xf541ec85270cb6 0x1a24245848907a6 0x17c62fd883711e6 0xb7c00c825d17b1)) (q (w 0x17c40c2813717a6 0xbdc6d9899517ae 0x202c3ef859508ca 0x3f472287f30eba) (w 0x8d4411822d0456 0x379c1f346e385ce 0x1f8417386e31056 0x10c11a88230456))) (q (q (w 0x1642d280fd1c8a 0x26521f3c0e70176 0x1b3468681eb1c72 0x1b8e14d80ed1b76) (w 0x86c2f4c01f0bd1 0x5240a282e103b2 0x213c0c38185026e 0x1b8c18c8645106e)) (q (w 0x39dc413856b102a 0x1fcc3ae87df01fa 0xc1448846e384f6 0x15ac40a48fd8606) (w 0xf9c47e86e29223 0x391402182351046 0x2ec02c85a501fa 0xc14558404381ce)))) (q (q (q (w 0xf9e6f38bc881cf 0x16967128e03161d 0x21b2371cea10085 0x21b632688e910d2) (w 0x122423384650c7d 0xac415682c70afe 0x21bc15287490f12 0x2ec436869305ce)) (q (w 0x21b62b48042854b 0x22ec1e88a230595 0x86c31182cb8cda 0x7c170802103b2) (w 0x6140c3813717a6 0xbdc6d985f117ae 0x8b411582e708ca 0x23473585a491fb))) (q (q (w 0x220e44185650f22 0x15cc47e879512ea 0x1d243c4822b05ce 0x1bb411a878f0f02) (w 0x1b8c152823310da 0x17a2152c0bb0086 0x61410c8149028a 0x22cc3228837109e)) (q (w 0x11942bc486d8636 0x25d418388829377 0x1e3c2b989bb0f2a 0x8cc376822b0c92) (w 0x3f43a4878110da 0x10c37182a50ad2 0x374435d42a58176 0x1d0c09b80ed1b76)))))) (q (q (q (q (q (w 0x30140c2829b1026 0x157c43785650ace 0x202447e88208dc7 0x1b8c11a85650fb6) (w 0x3d41738e771bde 0x343441448838176 0x220c47ec5651042 0x37bc37182350ae6)) (q (w 0x2ec07a82e71cee 0x1b8c2b2875a8dc7 0x1b8e05d82e71cee 0x2652441ce771bdd) (w 0x1fc457089758606 0xa942b988830aca 0x86a441c0430176 0x23f2583c19d0336))) (q (q (w 0x2ec32485731cee 0x25d2371c6e31376 0xa942b986e3060a 0x10e44180430176) (w 0x8ac11a8aab0fdd 0xbac39b86f31cf2 0xa96222879d0176 0x39e4115823316ad)) (q (w 0x2ec15286490fde 0x10b2152c785088a 0x4cc65d80291862 0x22b46838591052e) (w 0xa9407a86e38576 0x37da152c7f3088a 0x17ec41b88c90c8a 0x1bcc17586e69107)))) (q (q (q (w 0x6dc3d348fd8dde 0x20a24bac7a30f52 0xbb44128817036e 0x8d411988fd12ea) (w 0x39e42b7856d0456 0x1df20dbc4450176 0x20420dbc1b713e6 0x21f44cd8819186e)) (q (w 0x37d4641845f09da 0x21f62fd899d0b2a 0x208440985091921 0x25d40a5888110fa) (w 0x8ac11a823311fa 0x2ec73c856f0ada 0x21f622281b705ce 0x3a3410c81cd0875))) (q (q (w 0x2bb424d48fd846a 0x15ac3c58e5b1582 0x1e3c33d81af0aaa 0x6bc3a488fc835f) (w 0x17fc13786210de6 0x1df40a5888105d2 0x3f422281b710fa 0x2ec02c8043054a)) (q (w 0x13d441141af85ce 0x28ec0e7882b0456 0x220417582ed1cf2 0x6bc3d587930272) (w 0x10c15280fd05ce 0x1bba0d7c0bb00b2 0x220c44041b792ea 0x8ac11981b70296))))) (q (q (q (q (w 0x2ec73c856f0ada 0xc64135843a836f 0x20dc4648645059e 0x52c440822d0bf6) (w 0x1d243c0877d10da 0x192422281b6839f 0x392c40e41b78176 0x2340ec897f06b2)) (q (w 0x52c0c48e251056 0x99c41387050272 0x1eac3f08823110a 0x15b41158233036e) (w 0x6bc32481cf1cf2 0x16402182a501fa 0xc3c64141398176 0x111437141af8a06))) (q (q (w 0x379c41541b781ea 0xb9c17582ed0e8a 0x9ac4a441cf8fc2 0x208c0e78319059e) (w 0x19141158235045a 0x17ec41b855f1192 0x6dc3d5814b1102 0xa9409c827b01ea)) (q (w 0x10c05d805901fa 0x73e2b4877c8273 0x1d243c083b30985 0x191434485690f12) (w 0xba42fd88371252 0x99e75081cf1102 0xc641d9826b17ad 0x24a43228689059e)))) (q (q (q (w 0x22042fd88371192 0x1e043be886d0296 0x99c2b487890e92 0x2342d242679d42) (w 0x2ec07e826684d7 0xf7433c87ee84cf 0x389c24687ed07a6 0x191418e82b10afe)) (q (w 0x85c311884f1176 0x1fa42af81850592 0x1fd417482e70ea2 0xbac1d886f705da) (w 0x15943f885670ae6 0x8d42d287ee84df 0x1fc4046826f0456 0x1bdc2b385650fd6))) (q (q (w 0xbb41d887370fea 0x3d42b982e705d6 0x222c624426f8f8e 0x21740ec81dd0fda) (w 0xf3a152c6490fde 0xf6441b89211c3e 0xac62bc8db71c26 0x1fd4164c30f1bcd)) (q (w 0xab42de85c30562 0x8ac32487ef0f8e 0xa941198165045a 0x9bc3f487510f8a) (w 0x2b7c44742ad8ae6 0x774238846d1b6e 0x191c479887f0af2 0x24c41ac42b18632)))))))) (q (q (q (q (q (q (q (w 0x288c15887f5011a 0xab418c864b1176 0x8b437b81651c4a 0x1fc4152822b0466) (w 0x1fbc2b385650fd6 0x1f143e3826f0c92 0x15cc3ce87e90ea2 0x5e445d8bea82cb)) (q (w 0x235c10c80790c46 0xa5c6dd8261035a 0x3d414d857f1a0e 0x15943d485670f46) (w 0x213c2f4821884df 0x514137831d0c8a 0x6140c381370292 0x3d413d80fd0abe))) (q (q (w 0x9be3cc874b02ca 0x13b44908a210a4d 0x78c1c984dd07a2 0xb2c31186a90436) (w 0x124c0a48021003e 0x6140c3861517a6 0x17c42de8bd70d32 0x8ac23282f71b66)) (q (w 0x1e6c2d242a5845a 0x1ea415287ad011a 0x1bbc2b385650f46 0x8ac11a82330f4e) (w 0x1e643d0809f04de 0x2ec13381650e96 0x140c4c9426f85ce 0xab61d98bd6854b)))) (q (q (q (w 0x24a43af880d0fc6 0x220441b86890bf6 0x17ec49482ac8563 0xab644088370d12) (w 0x201c404826b1009 0x2a6a135c7cd0df6 0xab2165c32d065e 0xac413582cb160e)) (q (w 0x8ac11a85f50ace 0x188432286890aca 0x17fc41b855f1252 0xbb444086d10bf6) (w 0x9bc0a582eb05d2 0x3d42b9805905ce 0x10c09c826702ca 0x1e6c1ac426b8176))) (q (q (w 0x1ea4712808d1262 0x1bbc2b385650f46 0x1e9c3d6822b0466 0x27c32489bb10da) (w 0x9ec07e874b0f32 0x27e05d826702ca 0x20dc46486450e65 0x27c0a588810bf6)) (q (w 0x99c05d816504d6 0x5a021c0430272 0x166a04fc90914f6 0x378437c413984ea) (w 0x8ac11a82330ffa 0x2c5410d41658f96 0x13fc3fd4267859a 0x9ae0ec81dd041e))))) (q (q (q (q (w 0x251c1738287062d 0x1e1c05d828110de 0x5943ff426f8086 0x15bc2b688010ff2) (w 0x123c63341658ad2 0x9d66b384e307a2 0x1e1c05d816504dd 0x9be021879f0086)) (q (w 0x2b42156cd3b0b21 0xb7c2b28801088a 0x1ce409b829b0ffe 0xbe40c2886f1cee) (w 0x3f4436855f05ce 0x2ec3f387c90ea6 0xac640180f504f6 0x233c2c88d3b1a0d))) (q (q (w 0xac218bc4450576 0x2c7c1ac42b18086 0x20043fc88cf1c46 0x30142b2856b0e72) (w 0x1f2c570855f0ffe 0xec607a80bb0fce 0xac21d9c0290ed9 0x10c137879f0762)) (q (w 0xa5c078876c8563 0x3d415d88ad062e 0x1ffc1818e7681e3 0x20043cf89950aca) (w 0xac411a87fd01e2 0x1e7c13780590176 0xc141f340f18086 0x8cc3fe86f901e2)))) (q (q (q (w 0x2ec158822b046a 0x3c6021879f0f96 0x7b42818a0b09d1 0x108c575426f963e) (w 0xed465081788563 0x14140418b191326 0x1f2c3b18a9f06b2 0xa044b743b1892a)) (q (w 0xec4626895d0a96 0x24642b687ff092a 0x1643c3856f0ff2 0xbb460c87fb058e) (w 0x1f9c078814b1006 0x22321d8c0430176 0x188432282190bb6 0x38da1f3c63910aa))) (q (q (w 0x159416787ff04aa 0x20042b387f907ce 0x1fec16380f5036e 0x52c40182ed1832) (w 0xee21f3c0bb0fce 0x125454f835903fa 0x15b43fc87ff0ec6 0x1e1c48c83b10ade)) (q (w 0x16460c87fb07ce 0x1f9c0a580bb0f96 0x3c4021880305da 0x1dcc24a8dfa8763) (w 0x6b413a87fb09fe 0x188433589970436 0xb442b386390ff2 0x83448e895484eb)))))) (q (q (q (q (q (w 0x7640ee826b0ff6 0x1fea135c80104ea 0x9d44aa81dd123a 0x9ac13ac20b03fa) (w 0x6dc40085650ffe 0x1ff437c81650f0e 0xec411582350466 0x2ec02c880305da)) (q (w 0x1f9c078814b058e 0x359c60d426b8086 0x30dc64187fb09da 0x15bc3fc89191126) (w 0x27f448c43b18f0e 0x30643fd87870ade 0x1f9c0a583b105ce 0xf9e2b387f88763))) (q (q (w 0x38ac2d7443b9002 0x306c30f84ed1252 0x130e3f38d67110e 0x140c27ac9930b5d) (w 0x1fec6c887cb0876 0x21b2261c8010986 0x9ec0db84c305ce 0x1d4c02c80fd0762)) (q (w 0x3c416380bb0f92 0xec613580430fce 0x1f2c2848e211775 0x1be411582350ffa) (w 0xb9c13a44c38466 0x6dc4008d911002 0x52c16381650f0e 0x8d43fe822b0fce)))) (q (q (q (w 0x59605d82330df2 0x130a13acd670ff5 0x3c413583b102ca 0x10e02c80bb0086) (w 0x3c627783dd14a5 0x16440978e311a0d 0x3d422282bb062e 0x123c714861e82cb)) (q (w 0x29aa10ac1ad042a 0x119440b426b89fa 0x4c00a86b2862f 0x130e45e8c9c8763) (w 0x216a2afcc9d1045 0x16963ac88070fae 0x1fb22edcc9f192d 0x139a2f4c81f08ca))) (q (q (w 0x38242a245f183fa 0x2c3423f45f58a86 0x16ac2d78b3f082e 0xcec19b8a2a8c73) (w 0x19ee32185428c93 0x17c427283b70b5d 0xb7429e85aa8da3 0x13740ec84ed0dc7)) (q (w 0x1bce247849b09c6 0x13d63e584f51a61 0x1b237dc3050de5 0x10c61c46d18da2) (w 0x149c12886f08e67 0x17d23b1c3d307be 0x1efc2aa8c83060a 0x1ad450c856d09da))))) (q (q (q (q (w 0x1ef425f8b091242 0x1db63bf8ac10eea 0x267437d89b309c5 0x296c3de8b090cd2) (w 0x1db4247849b0aaa 0x1ccc3da8393088a 0x1ecc02187650f76 0x1bee02189150086)) (q (w 0x12fc3de8bab0a5d 0xe4c22287751582 0x10c39987b30f6a 0x19f23b6c043122a) (w 0xf4c09b87971c82 0xf345078a2d0f7a 0xe4c33686811612 0x34d42ce486d88ca))) (q (q (w 0x296c3cb854b0a7a 0x138c3de81d903ba 0x21b435486df13d6 0x11941c9848f088a) (w 0x126c3d987b5122a 0x1ccc37d87c30eda 0x1bee02187650f76 0xe3458486d51459)) (q (w 0x13b40f68b190f2e 0xd642328a530772 0x313454f87c30a96 0x1ec42b687bf186e) (w 0x1ef41ee8b350efe 0x11143ba8ac1097e 0x10c37d87330f6a 0x3aa23b6c0430f66)))) (q (q (q (w 0x1bec399876d092a 0xee237dc0430efe 0x1bec48a4733946e 0x15ac3df46fb8086) (w 0x5923b6c0430f72 0xaec22281b7120a 0x1ee23bac6fb00b2 0x1dd4436c7c10ace)) (q (w 0x299a3b6c0430eda 0x2c7c06e477583ba 0x6dc1ac812f01da 0xaec5d4844501ea) (w 0x3b60db81651c46 0x3b20b2c5070cf9 0x1bec02187b100b2 0x14243b140598eda))) (q (q (w 0x27da076c3dd0f7a 0x3a3c3cb41b788ce 0xfcc22e81370296 0x110c1ac8361085a) (w 0x6dc398808d163e 0xf343df86691252 0x1ecc1c980ed0aca 0x1bec3d887b501ea)) (q (w 0x1eec02c87c10eda 0x231c3ba408d8086 0x3424630879704aa 0x7743538a2c90df) (w 0x21f610585248d4f 0x8640ec822b05ba 0x13b43b1487f8436 0x267433684dd079a))))))) (q (q (q (q (q (q (w 0x21fe43f861f0c46 0x1ef45848b1b13d5 0x271c0d684b110fe 0x123c353879704be) (w 0xe4c232891310de 0x1bec3da80f50f66 0x1f0c3b280590eda 0x23602187bb011a)) (q (w 0x21be02180591225 0x1b4243fc261002d 0x2c22446c4950a06 0xe343de8a0f0daa) (w 0x223e24a8bc31892 0x18ec1c68681141d 0x76410082d31632 0x1e5c12a814b111e))) (q (q (w 0x22343e18e7118c2 0x1ed443784950f66 0x23402c876d0df6 0x23442cc40438086) (w 0x2361858d0c80b3 0x2eb237dc2fd05bd 0x1e3c1ee88c10616 0xaf46bb81dd0726)) (q (w 0x15942b687930efa 0x35ec02180bb1b16 0x12fc0788e5a8edb 0x22b423280f18a96) (w 0x1e343ca82bd11ee 0x10c2b2856d0f26 0x35ec3b68d59094a 0xc9c15e8d448edb)))) (q (q (q (w 0x1e3a437c3010652 0x35dc1c9813f1572 0x1e4c3c6872d0dda 0x6446bd85650ada) (w 0x1db4021886f031a 0xca40fd8b9e90df 0x22b2446c2ff031a 0x1e5415e88f701e2)) (q (w 0x32042b2856d0f26 0x22344378d8b094a 0x3c60218d590eda 0xf74192822b1181) (w 0x2b040c4882105ce 0xaf4222814b0726 0x7742b488270fe2 0x126c05d80430f52))) (q (q (w 0x3c440d87911ab2 0x1db645a86828313 0x22343a18e730fe1 0x10c078881b0312) (w 0x4fc55c40f19afe 0x21be3f381898726 0x1124269488d8ffa 0xaf46bb89051aca)) (q (w 0x1e94571873e8893 0x224e6ae879c911f 0x112444248bd90d2 0x24ca224c04301e2) (w 0xc9a463c18d061a 0x323c29348cf8616 0xc2c12785090b5e 0x10c07888c70d5a))))) (q (q (q (q (w 0x23f61858042918f 0x16bc29383bd0c71 0x23f412786398a12 0x231e02188c70676) (w 0x397410c88ff0c45 0x6b446e824d08be 0xca415e822b19e2 0x2ec02188fd064e)) (q (w 0x301247fc8c70892 0x3a8c498c4670c62 0x397447c894983b6 0x233a47cc18d0322) (w 0x4dc0c04975857a 0x10b406f811702e6 0x2c7c586844306c2 0x16ac29d894908be))) (q (q (w 0x93410282071cba 0xc2c193832911ba 0x23e447f833b12ea 0x11240788043118e) (w 0x14246d18e8a8893 0x64419448c7849e 0x231e180824f118e 0x1fca47cc24f1701)) (q (w 0x207441587451806 0x107c09748ff8f56 0x236c02149758852 0x224c4fb888e92ff) (w 0x1a4c34488691186 0x25740ed848b132b 0xc24105852707a6 0x10c47c824f0652)))) (q (q (q (w 0x31ec44748f98892 0x1a2443489211126 0xf4c4ae848b0d26 0x93c192820b0a4e) (w 0x23e40c68449057a 0x301444949b38086 0x15dc31e877c9377 0x1a2447f84890ad2)) (q (w 0x17ec41b88c911e6 0x336c66e84751376 0x6340c889b31292 0x112405d804311f2) (w 0xc9c1018b808c7b 0xc9a47cc043057a 0x77440c49b38612 0x39243f749f38f4e))) (q (q (w 0x1afc28d88251032 0x5e409b81190d06 0x135c1a9835508fa 0x151a4fece5d097e) (w 0x35c213856304ca 0x6b40b984bb01b2 0x23a408c8219026e 0x35c1324a0f910a)) (q (w 0xd8c025812d0a8e 0xd8421584270846 0x1c1c43a8700946f 0xe2a51dc6ef0dfe) (w 0x32842b18359146e 0x5f40bc812301b2 0x1234245842f08be 0x22144fe8a0f0d26)))))) (q (q (q (q (q (w 0x8141038e5d07de 0x8ac4d9831f049a 0x76a06cc9a9154a 0x16743ca431f932a) (w 0x23cc47f85690aee 0xb9c4dd85fb1192 0x76c18f84890652 0xc7c2458e5d049a)) (q (w 0x10c47c80d912ba 0x112431e80f10176 0xc7e44087ac81b3 0x224c4988d5d0e5d) (w 0x2574245869310d2 0x6340c888939cba 0x1124021863d01b2 0x18f6573804281b3))) (q (q (w 0xd6247cc2bd0e19 0xfcc2a5841d1672 0x13b42858af7130a 0x17ec293892911e6) (w 0x3a8c4988c0507a6 0x120444281db1d4e 0x26a43868129023e 0x18f4127818d11f2)) (q (w 0x36422480f10086 0xaf417e8326883b 0x23e6217842c8c7b 0x12dc34984870a82) (w 0xd8c08c89fd08ca 0x3cc4428ea71d46 0x39744d481511112 0xb8416e8949026e)))) (q (q (q (w 0x9340fd82051cba 0x2b94115863d05fa 0x107406c80f10086 0x1afc4d6463d8892) (w 0x4dc4ae860291ff 0x39744a482bd1cc2 0x107431e818d0322 0x366021844901b2)) (q (w 0x245a20ec30b0651 0x93c224c7871702 0x27041cb805a8c07 0x96411781b300e2) (w 0xb4c10b821b05de 0x17fc464862105a2 0x1be409e81850bf6 0x1fdc0c681910e72))) (q (q (w 0x16e0ee87c90ea6 0xc2c1038c83122d 0x1fec3cf805b083a 0x6ce67c887480e3) (w 0x200c224822b049a 0x16c30187fd00e2 0x3c405d80430f3e 0x16e06c87870ff6)) (q (w 0x1c619382bd122d 0x20b4173895d0d45 0xbf403840f199f2 0x16c06c87870086) (w 0x1fec463888c80e3 0x1be40c6873900b6 0x10c038819101b2 0x1f9c3b68aa880b7))))) (q (q (q (q (w 0x63439c805b1006 0x10c06c87fb00e2 0x1c615b88ce80b7 0x1cfc1ef89310fd9) (w 0x2bf468340d98dfe 0xadc661422f81ea 0x10c127805b0086 0x1a4c0ee89a084b3)) (q (w 0x10762468b4905df 0x22ec224c90b0b5d 0x6b410c8623040e 0x96472e80f5052e) (w 0x8ac05d80710322 0x16c15b88fd064a 0x64434240718086 0xa5c1d9813084b3))) (q (q (w 0xd5c54080f5088a 0x149c2928b3f07da 0x6341928d1d0416 0x16c15b82590656) (w 0x10bc11743b38086 0xfb4025841d06ae 0x149c59f8dbb07a6 0x341c12a820b12aa)) (q (w 0xb9c0c680d90766 0xadc12c832b064a 0x93c05d804300b6 0x36fc62143b38086) (w 0xadc0c888da883b 0x236a301c04300b6 0x99a31ec2b7031a 0x18842fd88c903ba)))) (q (q (q (w 0x77431b42678bfe 0x18dc61087a68c6f 0xa5414b8255035a 0x352c3d3468581ea) (w 0x86431b884f0f5a 0xa5414b8255035a 0x18de72e868501ea 0x1d1a342c0f500b5)) (q (w 0x2540c2841d02be 0x213c2f188f50d6a 0xa5c0d682190c46 0xc941158a3b0d0a) (w 0x18f406c863705ce 0x1c41d986031cba 0x10c02d82b70176 0x36615b870c80e3))) (q (q (w 0x2574245415f849e 0x398447a89e68767 0xa5c0d682190c46 0x1c406c822b01ea) (w 0x10c02d82b70176 0xb9c5d6888680e3 0x3662ff82670c42 0x10760c68ae30e71)) (q (w 0x178e15b80d911b6 0x2ec2f1815f0f3d 0x10720afc7fb0086 0xcac19282e704ce) (w 0x1e7c1268267856e 0x4f460345e38ff6 0x187c39c83271192 0x3644438a31083a))))))))) (q (q (q (q (q (q (q (q (w 0x8ac2f181b31006 0xadc3cf81dd04ce 0x57c3fe87fb0086 0x36603880bb00b6) (w 0xc94401819101e1 0x10c5178ca30656 0x93443786f881e3 0x364517873901e2)) (q (w 0x1c43fd815f0ffa 0x16e021805b056e 0x1c627f812b12bd 0xf7c17985510ba5) (w 0x1a242458cdd19b6 0x24c206ccd5d106e 0x1bbc397879d07be 0x6446b0895d01b2))) (q (q (w 0x366021897f031a 0x3574078c9bb0e5d 0x10c47e83248257 0x117c4cf887882bf) (w 0x20dc4ac86890916 0x39740c6812b0bfe 0x10c190822b0322 0x224c4bf80d902be)) (q (w 0x25fc0c8818d01b2 0x76460340d98086 0x30aa0afcd4d064a 0x8ac190821909ea) (w 0x1e1c6bb84fb02be 0x1c4192415f8f3e 0xb3c6ff82190456 0x57c40182f305a2)))) (q (q (q (w 0x1e1c3e487530fee 0x145a0afc7390f3e 0x1fe427684bb097e 0x6b40da835b09d2) (w 0x86453e838d03b2 0x20b467c8ab9042e 0x2564310815f0ffa 0x4f42fd85ff1192)) (q (w 0x1e7c39c86f9083a 0x6340c880d90f0e 0x10c05d805b12fe 0x382c59f8c9281b3) (w 0x24d40c883231a9a 0x76a0afc64909f6 0xf3433788691376 0x257c1e9838d0367))) (q (q (w 0xca415e8aa50ee6 0xca2133c19104a6 0x18c46ae432180e2 0x15a43d5441d92ba) (w 0xf4c20e84f58efa 0xc840c684ff0a4e 0x3640af82bd04ce 0x10c127804300b6)) (q (w 0x10c06c82bd1232 0xed402483ea82bf 0x2ba024c0ab014a 0x19c047802519c6) (w 0xca4104895f0092 0x10c0af805b0322 0x157424a88848093 0xc2c28186d10b56))))) (q (q (q (q (w 0x10c06c82bd00b6 0x246472e81b284cf 0x6ce184895f071a 0x63448c8e5d1291) (w 0x16c02481b30652 0x10c06c82bd02be 0x16ac1db89908093 0x28b40a58a8e82bf)) (q (w 0x3a8c23284f50367 0xe3413389191d4e 0x10c06c82bd1c32 0xca2024c05b0092) (w 0x386206cc2ff031a 0xbf419281ed1a32 0x10c02d8267945e 0x247444243218092))) (q (q (w 0x3640f68207173e 0x12419082bd05fa 0x221206cc04300b6 0x2e7c15e8d191786) (w 0xc8417e80d903da 0x126024804300b6 0xadc12c820300e1 0x1c6021805b0092)) (q (w 0x3660c88e5d14e5 0x1ff437c894d1571 0xc2c1c6895d01b2 0xcac0c6819112be) (w 0x12415b80710406 0x3372038c04300b6 0x23d445d848b1376 0x357206cc2190c46)))) (q (q (q (w 0x200c39c82f31526 0x257406c879f129a 0x38640af85ae81b3 0x9540d680d9040e) (w 0x2ec07a8d07052e 0xc9c0c889f100b6 0xadc03883250456 0x16c13380430092)) (q (w 0x10e0218049056e 0x1266f182f308e5 0x16e41287410f4e 0x1e7439b80490fe9) (w 0x1c5c44087108093 0x1e3c2b4882280e3 0x1c3c2b7871c81b3 0x966126819282bf))) (q (q (w 0xc861928267864e 0x64a20ecccd1739 0x31c2239cae71792 0x31bc42183dd1262) (w 0x34cc09b8473083a 0x1076108804310f6 0x122424683dd10f1 0x11ce09588370d12)) (q (w 0x1a24244845f1a15 0x11ce239812b106e 0x1b9228bce811399 0x145c21c871f1b56) (w 0x32741e983df1086 0x31c423381b71262 0x17ec41b89290d12 0x10742398c6f0256)))))) (q (q (q (q (q (w 0x107618582110086 0x107418582b90641 0x397220ec2110086 0x3a2c239c8dd031e) (w 0x1a24244848d08be 0x21ec09b8185106e 0x19742164517861a 0x16bc2d68d0f051a)) (q (w 0x32741e7845f06b6 0x5ac57345e387ba 0x1a242f188431d16 0x6142ff88370cd6) (w 0x21ec09b8517085e 0xae418682110086 0x123422f84728a2f 0x63c6d444738912))) (q (q (w 0x1bbc44086f68bc7 0x13140cd8c328c07 0x66e11b851b0432 0x13163d388810fdd) (w 0x1eaa0cdc5670335 0x13140cd87f30296 0x38c02b832f0c06 0x61c0c283cd01c2)) (q (w 0x21a4490895900e2 0x1a4c344868d11d2 0x10c2f184731cba 0x26220cdc30d0422) (w 0x2c7c2f18509049e 0x66e0cd8473861a 0x2204262c4390f55 0x207231bcc7100e2)))) (q (q (q (w 0x2e4431ec71f0872 0x32741c6839308be 0x11cc72e8843079a 0x19ac344830d0bc6) (w 0x31c431b85ff106e 0x9ec15c85170336 0x66e20e82110086 0x86228bc16b0b5d)) (q (w 0x192647488691c5e 0x11cc1038e5d0891 0x10e43724449861a 0x122424583df0e0a) (w 0x63c349844888e7 0x19241868325064e 0xc340cd83250456 0x1794082419b883a))) (q (q (w 0x2d743dd410590d2 0x1ecc44083930f2e 0x24840c283cd026e 0x1076349868910d2) (w 0x1efc59a856b0f71 0x1f042aa849b0ef6 0x117c21c85ad13a2 0xc3c20e848b091a)) (q (w 0x1ec43898b1f01da 0x107610880430336 0x1cc407689310f65 0x24a076c19b083a) (w 0x198403a835f007a 0x16cc2e086ef0bae 0x5242f18567071e 0xf341e780e101c6))))) (q (q (q (q (w 0x6143a587990f56 0x21a40ad8881030e 0x1a2449086930bca 0xf7c2f186028337) (w 0x66e34988690336 0x12241ef85e302d1 0x21a4038441d891a 0x1074038c6930336)) (q (w 0x1c20cdc2110086 0x20aa038c2110086 0x11ca224c7270872 0x112423285e300e2) (w 0xae410880430336 0x66e434888080e3 0x21a4078865d8d26 0x257424486858d26))) (q (q (w 0x1b8443486368d47 0x18de63782f30b3e 0x210a262c4c50e21 0x327427683d316de) (w 0x1a1431b84730916 0x11241088043098a 0x1a8c4ae82110086 0x1c615c80710c6f)) (q (w 0xf4049c0750125 0x19842eb835f0686 0xf7c5e585b3079e 0x180c0a1814701c6) (w 0x178c2b38185030e 0x1d4438b87c50fe6 0x21a40ad82110086 0x1a2449086930bca)))) (q (q (q (w 0xd0e2f186f6807b 0xf7c246803d0f39 0xf603882b90686 0x257424488bd0d25) (w 0x8440218c710baf 0x207c3b988248c07 0x31c401e85d68d0b 0xae4108804300e2)) (q (w 0x1c63248692807b 0x1234244846519b5 0x11ca351c0710baf 0x1a8c224807108ca) (w 0x1922038c2110086 0x1b4634986a38456 0x11944128649144d 0x175c1278e5d0916))) (q (q (w 0x1c4368876d8456 0xf7c37b40718456 0x1234193818f10df 0x21d6108804318e2) (w 0x122c4c6824f0fdd 0x192443786bf091a 0x1b4443a86498456 0xc94193818f00e2)) (q (w 0x25740244071807a 0xc9403882588093 0x844021803d064e 0x1c672e848c807b) (w 0x93c038864918e1 0xc82038c2110086 0x10c0388321831e 0x1c619283270422))))))) (q (q (q (q (q (q (w 0x192623984650891 0x84402185d70eda 0x84402180710642 0x1232038c325064e) (w 0x2441a1432190de 0x31c4244832112ba 0x1c415c82110086 0xc9e32485d68643)) (q (w 0xd0e244841d0d49 0x30a45fe8d031d2d 0x149c7208201041a 0x210c12683d3164a) (w 0x178c3528c9d0916 0x10c19083270686 0x1c415c803d0422 0xc86351832480e3))) (q (q (w 0x279c16f825f1b0d 0x1a4c19082b910d2 0x12f21a1c03d00e2 0x149c4aa83d31386) (w 0xe4c256880e883b 0x397467883cd079e 0x7ec24d821b083a 0x2d7c145825f03b2)) (q (w 0x248416f82e11c82 0x23a41a189e70572 0x1a4c190868910d2 0xb8220ec03d00e2) (w 0x178c20e45d793ce 0xb7c12f8d94883b 0x61460281370e8a 0xae4434841d0686)))) (q (q (q (w 0xf403886930642 0xf41848048807b 0x149c64e805a8093 0x16e352848b07a6) (w 0x7741c6895f111d 0x3c40a582d108b6 0x1a2443485cb1186 0x124352805b0d26)) (q (w 0xb9c18482030416 0x18dc3014049807a 0xf4024805b8612 0x16a024c03d05fa) (w 0xf402482b905fa 0x1261ee8842807b 0x86202dc4890916 0x1c63f786f7046e))) (q (q (w 0xf7c3de87730de1 0x122c64e87bb07a6 0x20dc4948689194a 0x52c23288810bf6) (w 0xf43e187970f66 0x2cec3dd432181da 0x1f0a1a1c38d0726 0x72c0dc441d9516)) (q (w 0x1efc10b821b0ad6 0xb84309825f03b2 0x5242db830305be 0x2cc0718731026e) (w 0x21a40c38c05030a 0x9ec244869311d2 0x10743d987af0e9a 0xf410880430e26))))) (q (q (q (q (w 0x276465245e381da 0x4dc31bc1850c07 0x1dcc72087bb0c93 0xf7c3de86f10ec6) (w 0x1a8e2458c9d07a6 0x276c32d83d50799 0x2cc07181490b82 0x21a44908187030a)) (q (w 0x10dc35186930d12 0x10743d985e30866 0x1d3410880430e26 0x3b401e87b70f5e) (w 0x106406d403d8642 0x2cca076c17302f2 0xbf45584321831e 0xc94102817a883b))) (q (q (w 0x31c473245e38612 0xc9e239832702d2 0x289218fc31f0fe9 0x52c3fa44738612) (w 0xef423e46a38f5a 0xc2403c817a8d4b 0x1d8e0c78bf08da3 0x1db63d185670f55)) (q (w 0x112a437c14b0ddd 0x3e433a487586ae 0x159c409487b81ee 0xf74410488d8aca) (w 0x224e2b28704911f 0x1c0a45ec5670e09 0xc4c01e48c787be 0x20ac6f18744919f)))) (q (q (q (w 0x77440f48fd8f56 0x2444413490b8f5a 0xe1c5c54911911a 0xae45d884d306aa) (w 0x25264348186926b 0x20844bfc56b1021 0x26261c98c40930b 0x10862aa84211209)) (q (w 0x1dc24c6c5670d65 0x159c3d147718616 0x265663a879c9323 0x271a4cfc14b059d) (w 0x4fc3ce49a190f6 0x1c924ddc72f1367 0x2d6428d49c18aca 0x159c38e49cd879e))) (q (q (w 0x27f601a81c693e3 0x3322507c6b50a35 0x27c2512ca4d19ca 0x8dc24149f1892a) (w 0x282442287368907 0x28be0ec8d20944f 0x1c7244ec89d042d 0x26ac3f74a318ad6)) (q (w 0x28ee2b3880e946f 0x1fca533c567102d 0x1cfa535c7eb0ace 0xca24cdc7371336) (w 0x13243ec24f10fa 0x29605280ab070a 0x18ba055c3091265 0x35dc04643858422)))))) (q (q (q (q (q (w 0x18be0638d04811b 0x1de2137ce4f04dd 0x6842a64779893e 0x15361318d528343) (w 0x11da27bc4a109ed 0x136437944778f8a 0xe061c08ba08de7 0xf320d0c4a30341)) (q (w 0xd541f8493387be 0x29ce0a08bdc87e3 0x1fea53dc5cb059d 0xce42a14a8b89de) (w 0x2a960fd83289527 0x5a555c3011a4a 0x6f46784ab184ba 0x7cc5ad8c569583))) (q (q (w 0x6f44a28c8a95a3 0x23b618488ec95bf 0x9040de8c530651 0x2b960668adc95c3) (w 0x1ce2573c5671021 0x2ad45db4afd98de 0x2c1e42a88c3059e 0xc24587c2410649)) (q (w 0x2c662358ab2962b 0xbcc58dc13d059d 0x2ce6663887a9667 0x287a5a4c8691b71) (w 0xc0dc4b5793a6 0x67c2ea862b0c26 0x12742508caa8007 0x86c13681cb0006)))) (q (q (q (w 0x774443877505a2 0x23244ce86210007 0x67e0a585fb0bfe 0x1dd20e5c4c11645) (w 0x2b9c411426d84aa 0x32744628ca4893b 0x2ae2260c14108ce 0xa3c6ba46138296)) (q (w 0x2202315c0f901ee 0x67c6ae48c5833e 0x2b9e1208c8a833f 0x34a25acc8990f49) (w 0x2146e24b5b84c2 0x2b40b780a896d3 0x2dbe20b854682df 0x29662328a591c01))) (q (q (w 0x2dfe14c80cf16e9 0x25b25c5c3dd18f1 0xc141704b9d838e 0x21725d3c1eb1743) (w 0xb9416f81d905ce 0x2eb655882de9753 0x1a4c2be864d10ed 0x15f611a848d1766)) (q (w 0x15fc28d85c710ed 0x151a2bfc2350af6 0xbac5e34bb187ee 0x2eee4e48910976f) (w 0x191209cc1390631 0x1b5463c4b07960e 0x2f260cb812c8dab 0x1faa5ecc08517c1))))) (q (q (q (q (w 0x2a541ac4bdd8ace 0x2f861768578952b 0x36c25dccbb91759 0x33c5274bcd979a) (w 0x2a165428c1c949f 0x159c3dc8be1102d 0xc5c3f54be18eda 0x11f218bc56717c2)) (q (w 0xe3454d4beb93a6 0x8640ec84ad09d2 0x217c1674bf1842e 0x217e325863b0632) (w 0x1cba601c1e50451 0x15645d84c0785f2 0x306e12088ea9833 0xa5a60ec2611961))) (q (q (w 0xaec1174c21858a 0x30ae1be8364845f 0x238e43b823511c5 0x30be1a6833514ad) (w 0x1c7a618c2350a29 0x8ac6b94c3381ca 0x16d60ec85b49887 0x274c50f89b51455)) (q (w 0x1bb46ea878e989b 0x319e15f859298a7 0x546084c6f8992 0x3a9a63ac33b0672) (w 0x3292647c1db05e6 0xaa43bf46d58daa 0x207c65287f48553 0x328613f877c992f)))) (q (q (q (w 0x116451bca370fd9 0x32ae4798929192e 0x181a661ccdf0a4d 0x2f3c251867303a6) (w 0x167420083f51732 0x22043f643f58632 0x2f4432281dd106e 0x2a843e146078636)) (q (w 0x1ef439887b30f76 0x2a8605e83f48ce7 0x3e43678d6b1199 0x15a440e4ccd81be) (w 0x33960a5845899bb 0x1faa4ecc84513b2 0x1a92682c7850ade 0x33743c64d0b87e2))) (q (q (w 0x34361f8847c99bb 0x1fec38c8d67162d 0x3946b54b178f0e 0x1e342b7880e9a3b) (w 0x1b560a586d49a67 0xbb451688d11355 0x1ff43f387fb1ace 0x1a0442f4d358f6a)) (q (w 0x6ca6a5c0df1a8b 0x1f9c6a6c7fb1ace 0x35ce4618ca49aa7 0x230c36b89ab01b1) (w 0x5041798b129aeb 0x28fa6bdc3931627 0x2b1656287bd07ba 0x1d64403840114d1)))))))) (q (q (q (q (q (q (w 0x2e5c4d58e0103a6 0x2a326bfc2ed179e 0x35fc3de89ab09de 0x32941c98455158a) (w 0x258446186930c9a 0x122434588f30d12 0x1ecc1768a36958b 0xf7458586de9aff)) (q (w 0x3852585c7ef1afe 0x12246c3c6891186 0xbb405b83f49b17 0x1d5c3dd884519ca) (w 0x21a446188f31b16 0x1a4c344868b0c9a 0x86205bcb0b0912 0x38543f743f58d6e))) (q (q (w 0xe4c5468ca48d6f 0x1e12546c9611186 0x8ac5b68d959096 0x5c40c78e5d135a) (w 0x1a344ac869310d2 0x36a62b488e69b47 0x35ea51dca3b1039 0x7744bd4d7b83ba)) (q (w 0x25ee3f687b30dee 0x356c4b188cb1ab9 0x6ce1c981b29b57 0x52c17682330c0d) (w 0x25ec0d987bb0dfe 0x3684072883a8c0f 0x25ee0ab8ab29077 0x36c61a9835508f9)))) (q (q (q (w 0x36e637b81dd1d0d 0x6126ddc56f102d 0x52c48c88730bf6 0x28b26dfc9151d46) (w 0x230c439827584ea 0x37165cc86450c8e 0x149c1158d051872 0x190c4e9847d0786)) (q (w 0x342c22f8dbf1576 0x6f41228cc29b7f 0xf0c12285269ba3 0x374432189d308fa) (w 0x117c30380bb1a16 0x23cc4bc46079b7e 0x122c349868b0c9a 0x1ecc37b82ed07be))) (q (q (w 0x35cc40e49798fce 0x167c48c85790dae 0x8ac293814b09da 0xbb422f8abb1b8a) (w 0xb3c2e4863a9b7f 0x2a8c2a382550296 0xef423e840b082e 0xbb422f8dbf07a6)) (q (w 0x149c1158dc48b93 0x274c23e83bd0786 0x172622f85c90c86 0x22043fd88730bf5) (w 0x330a6dfc52d118a 0x36fc05d824b037a 0x5a6e2c4a504f6 0x331c2168dd18062))))) (q (q (q (q (w 0x322c0de828d044e 0x36fc13080bb0496 0x11f420584170a8e 0x9ec2528dc5077a) (w 0xef41e18b4a9b7f 0x190c4e9847d1697 0x172630385c91b7e 0x2ec42ec1dd10b9)) (q (w 0xf0c293822b0496 0x190c4e9847d077a 0x1fb42bc87f31482 0x117c17685c90fce) (w 0x6cc3dd45c98c0e 0x117c2e486078f66 0xa64043887e8b93 0xe14280029b7f))) (q (q (w 0x264c24a83c317d5 0x172c0ab854697d7 0x11f4370840b082e 0x117c27683c30b3e) (w 0x191c42a897a82af 0x21c64c497b8c8a 0x105c2a38261002e 0x9ac5b4847d0816)) (q (w 0xa6c5cb426b8496 0x1a4c20b864d0b22 0xf4c1de848b08fa 0x220264cc25115a6) (w 0x8ac5cc8645106e 0x2e5a6efc9551b8b 0x95414d82cf1142 0x102c20b85470b22)))) (q (q (q (w 0x371429383bd08fa 0x2fac0a581571bbe 0x2ea0abc2ed0b92 0x15bc3bf826b007a) (w 0x1ed422f8ddd0de2 0x52c2e48beb0f72 0x342c4bc415782ae 0x2a0a135c15708be)) (q (w 0x326413548a1877a 0x1ecc17685790fe6 0x172422f81570fce 0x35ac6a58ca482af) (w 0x9ae0a587fb1232 0x2284661818f1a19 0xc242e4c1bd0652 0x2a0e2478b5692f3))) (q (q (w 0x1a9655d8aa30d49 0x11f45abc24f1141 0x1a9464cc64313a6 0x2ec12489789a1b) (w 0xc843764979919e 0x1d8c38243218612 0x15a44bc83209a97 0x117c6a68ddd1a96)) (q (w 0x2ffa190c14b0902 0x2ffe23e8979877a 0xc846a5c64313a6 0xc860ab8d0d1b62) (w 0x11f4569876307e1 0x55c240824f1142 0x386445043218642 0x2c5405d4ad3876e)))))) (q (q (w 0x353646782b91a1b 0x371600680c71cf9 0x233c05d82490b91 0x12041848ea30902) (w 0x15bc3c245c98fce 0x36c42e48d4a9bbf 0x352e6a68dde8b93 0x12042e486a50fd6)) (q (w 0x2fac53545c98fce 0x55c19085c91a9b 0x17245f587eb1a96 0x12040ab83210fce) (w 0x2af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4036862325767564787853464871448047951907340311),(3,297137347494770285183347638311),(4,14794586003383372562438),(30,100611824025647),(32,7951576175374453117374040390172689),(33,1425561),(36,9150666008039900520529),(44,1562817797959811164),(45,12987624852550708895836),(54,129758144512204),(56,11142914363602015477798),(69,11678122127),(70,139104463233217),(73,673520382352982390459341029384),(79,58639839069355527435075730),(82,53198639705774138227523718),(85,132504104468637),(91,4868357718847838000700310881501243),(92,6368958896100940945220406138454056),(93,1425454),(96,126456052187152),(100,116009685147786),(108,136355549462640),(115,1139544312159625399),(116,69521204567149105630478486),(118,56825417187140972361957516),(120,157242646298682),(130,15975281232182994214929),(140,3547162),(149,19194658972),(156,114859759342606277121900597),(166,1825580289944514897476308764278790),(170,12483526811),(171,623995230935699305077450711099),(175,126456052252696),(178,9335174030110903369933),(180,1134986277444886544),(183,62871116281940435107168392),(192,436899746758737942),(196,508965587872096273),(205,29058883643),(207,386271750590960311667580649519),(208,4612231018310575874088),(213,1819509228529057826),(215,1139547611231772829),(216,255045873673483133110011969546),(217,58830046847035),(219,1558304301452582941),(220,10847144912192706764806),(229,4464621031976145264728),(231,102266796187706),(232,1621361843598065703),(237,136351656935452),(239,1342104577880973322),(240,94911671576630870917136430),(241,1342130966965346314),(265,990894732896010267),(266,68612701957576669935296554),(279,75263602219314245438480520),(291,869298093920878737),(300,869292045667369112),(301,11289920813158069854226),(307,7121289990348781879448),(309,614088985188185315506779553851),(310,11585361481452877209647),(311,139103993028765),(312,36272091640008663909163026),(314,12766200794102547308603),(316,517249969341432039186687935647780430217282),(319,126456319918135),(320,31339772772399),(338,9335147005214604370114),(340,9150449851754151936057),(342,623997043402050974995499638963),(344,1117024664487215321),(356,1139543209896444061),(357,548890),(365,6936818042713054355603),(375,13023883234188380749871),(395,76171477256715677838811233),(399,157247075729532),(403,12987642871347265273953),(417,8966158056895988457536),(421,14794739153262386675778),(431,1468229558448218118),(434,126457260597382),(442,9335115465721481019580),(448,1135044011537080521),(450,1080969473349263407),(460,12175328519691929477130),(462,282281160255261593010564563010),(463,15705137290),(465,1121528813870317752),(469,517249969260297448407461202620828797698114),(472,126456924520550),(473,1585405617769291856),(476,129207784546474),(485,555396320233986056471815510634630354583562),(499,15436030048),(503,16107839632),(504,14295900304),(506,11142878382632477261871),(509,133055135768722),(515,436899197539819542),(521,9298280542513844240568),(526,1094503915020837047),(528,9335174031210079256727),(538,4612231007314788229149),(541,16644882528),(545,119310703411353),(548,9298275989428407902297),(553,2974049),(555,29319845736436971480891418),(567,123314123386407213708361757),(569,106115221397649),(571,37480131907821365445066780),(576,16913244316),(577,4169432588351825109009),(584,194620672491619),(585,194621209362531),(587,1094478076094898330),(588,16242229475),(589,16242262243),(590,136355549855856),(608,4169446099150908645405),(609,176479200354396),(610,9150422813660022513722),(611,13282196222757367775272),(618,1117025214175772872),(634,136351925583930),(635,37480722275694266527842370),(636,1639378441600868433),(651,9335115454173991379099),(654,15906709713),(663,13577366650333239771233),(678,134156727574675),(679,7708187196958688130282974519984208),(680,86749614864629408065093692),(681,13724936103172250435636),(686,1117027414004564156),(687,12987624852548561412188),(696,1837534626316075062),(700,4612231007314788229180),(702,36574175444400738629328943),(703,4464621021529241034799),(704,8215316761691995404733564278341698),(705,86744892178375570572714032),(720,8458074324795364698291946002014234),(722,72539681625894416395173928),(723,136355885326525),(729,14351864145614343323654),(730,1860080661596823626),(731,14499438098204019736582),(732,297135835857880420980431011864),(733,25841342136342),(734,117269494144196338226946082),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665910306),(738,3449143),(739,3023169),(741,3547451),(742,32644945174220210195259430),(744,15571148995),(745,136351656837136),(746,1769969632627982370),(747,157242780770474),(748,3219725),(749,9187559539076998037683),(750,3318029),(751,3350797),(752,3481873),(753,8117436688325892325524),(754,3547409),(755,3350805),(756,1135035756072149085),(758,3449113),(759,3547417),(760,129758144512189),(761,1094498968359362743),(762,1099011914909302966),(763,3547421),(764,1292601820317581404),(768,157783140196390),(769,1292591923102179354),(770,1787984031137464354),(771,1053947872095502395),(772,14499591248083033849922),(773,2434171433598455644908287993331766),(774,1819520227806593078),(775,846779546028261515),(776,3186983),(777,508956790638469137),(778,3186987),(779,262473513392659556898819031050),(781,3350827),(782,1364693503376367672),(784,3481903),(786,4169432579003291918374),(788,3350833),(789,56221876731643029735268410),(791,103366643605651),(792,157786428899408),(794,173179591688272),(795,58830046847002),(796,1139543209896542384),(798,9150638986442740342873),(799,307039355139028688265290203164),(800,3350845),(801,15705358563),(804,85219332554843),(806,3547457),(807,3187043),(808,129206173786266),(809,3187015),(810,14647165200672710262850),(811,76473745663678468708729019),(812,14942313105852063088706),(813,15052993570294320398402),(814,23690174523),(819,3023183),(821,3481935),(822,3514703),(824,34458075586179676921987090),(825,76171182126824894981734459),(826,124804368777350),(827,616566985867709923647262564412),(828,1139543212648169617),(829,1099011915446534354),(830,1121528814205984976),(832,3514715),(834,9298095841595022508138),(835,80273610948643),(839,508966138500882524),(840,8929066404873044705419),(842,80273610948709),(843,62871706699349633019265160),(845,1121502422637977753),(849,138550948364315),(850,76171514208777561469329624),(851,32342381650910975959195695),(854,139104530219221),(857,1035908187906162790),(859,12766227824497411194939),(860,37783101309060161311834200),(861,1089951383434608754),(864,3416435),(866,297140974714950986839901093940),(867,102266796662923),(868,1080944184179867760),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,8117436673482283974795),(873,1090000867430719627),(874,3948017612972710477883),(876,1878069771338743868),(877,1878034033922162714),(881,76473524271219437389439146),(885,190772851515484),(889,109417121750045719400374346),(890,4612203982417885093917),(893,106115422896282),(902,106115422945456),(917,8966153550553824026798),(921,601709891823448838970495361158),(945,12953297041),(948,940939013525403965817992208413),(950,136354878406714),(951,6694002338150963068786289970577479),(952,139104597401793),(953,132506923434129),(954,11585037213481465954351),(956,36271648864101102147403810),(957,9335174018564219273410),(1010,1134987379708313724),(1046,783705507583754289),(1047,1639378441399517260),(1048,56826413437437686773571754),(1049,1504264404458881094),(1050,121510599205058),(1051,3383583),(1052,2629919),(1053,292766964819116057),(1054,1117019161626460249),(1055,4612122915974116999197),(1056,157784281153584),(1057,1117024659184681049),(1058,157236270161942),(1059,96725208226832054089023535),(1060,157784281120816),(1061,19193585689),(1062,1094503917638443206),(1063,3383599),(1064,157786428866640),(1065,2891798),(1066,3383611),(1067,1711502556964552764),(1068,8855473062466563088465),(1069,247613398103517356856889901090),(1070,3947895998738931777583),(1071,129361814882671981649944602),(1072,119311240405195),(1073,1508768004556062768),(1074,584374197285134641396436189324),(1075,133605830647955),(1076,3547423),(1077,1058448728514674830),(1078,136354878455872),(1079,837748701635239952),(1080,828762948495417479),(1081,126039482375448200147902523),(1082,1117012018358452376),(1083,1441214007528063023),(1084,1080949679992873053),(1085,124806851911818),(1086,132506721984672),(1087,8965991418767879520390),(1088,19193880635),(1089,10588723865274370416666),(1090,16644882614),(1091,1360145915297792047),(1092,8965991420966902775942),(1093,129207850967130),(1094,16242229369),(1095,1090003058870198353),(1096,109962371203209),(1097,136349106462736),(1098,126457864577158),(1099,132506990739631),(1100,1062978716488294539),(1101,132506923163787),(1102,26391433527322),(1103,16980541611),(1104,132505983885488),(1105,4611978784842518511658),(1106,725165861937872960),(1107,9335137998014409965762),(1108,1044962122311065775),(1109,559606930624056423382736355374),(1110,136904768422041),(1111,1139547611231568050),(1112,1139543212648317130),(1113,35738154827798),(1114,29058883613),(1115,3121505),(1116,4612208489316651499580),(1117,3514721),(1118,136349106364432),(1119,176478126571600),(1120,360328655341477930),(1121,3383643),(1122,34458333921665899053891631),(1123,1089950282312065105),(1124,3416379),(1125,2580767),(1126,80273610948698),(1127,106115153797167),(1128,3121499),(1129,864771402066083904),(1130,80273610948704),(1131,837749804301860922),(1132,106115557163168),(1133,12953518240),(1134,139102986444960),(1135,1040432131049119914),(1136,3579082729848245289008),(1137,508942495779250214),(1138,8486326530506415587462),(1139,819735405792378934),(1140,3547439),(1141,96768768458891),(1142,106114617442461),(1143,139101174358176),(1144,1040432131183337622),(1145,3416445),(1146,3514655),(1147,136905573728409),(1148,115462009700441),(1149,977381181140508729),(1150,9298276008122253246514),(1151,15938549891768062181424),(1152,14315123807345938333762),(1153,58639839069356077190865030),(1154,1139547611231617208),(1155,106115422945458),(1156,103366643826827),(1157,9298212957725321977899),(1158,1058448728581857446),(1159,1062978718233223343),(1160,16644980966),(1161,136355683762240),(1162,136352328237120),(1163,16643784759),(1164,16644489312),(1165,1139547611231699122),(1166,1094504467595583658),(1167,292766964349526054),(1168,3383631),(1169,2892111),(1170,23690084422),(1171,53332488618054),(1172,3416411),(1173,9298280537558256320614),(1174,2744607),(1175,19260899398),(1176,53332421509149),(1177,183624952004625),(1178,76171514204273412018806967),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1182,8486340029205837258813),(1183,8929061886975671803965),(1184,121509726724252),(1185,9298212941231439749181),(1186,15503745190),(1187,35737886392342),(1188,3547158),(1189,134156727894233),(1190,10469769243),(1191,842269899086741643),(1192,26391433494550),(1193,1139523416203935892),(1194,1117025214578606256),(1195,132505715417264),(1196,3481969),(1197,837771247530205330),(1198,16912711773),(1199,15772238013),(1200,3383659),(1201,94905289007684416478355482),(1202,1441187618644942865),(1203,292764765326270502),(1204,123616834470152191827386402),(1205,2974017),(1206,842273746773524627),(1207,4612208486566060326968),(1208,1035927975893524519),(1209,2398346977999235465242),(1210,950360687183601812),(1211,247607957051741242705001398278),(1212,9150670554528803823816),(1213,794830952076856124832513220634),(1214,1445688469694529562),(1215,131956831314032),(1216,102815746965565),(1217,19194404886),(1218,133057014972528),(1219,129207784136843),(1220,508965588275257432),(1221,129207784038539),(1222,1035908187906162809),(1223,1139543212648317098),(1224,126456320434234),(1225,8966180598543021744322),(1226,102265051127866),(1227,3481963),(1228,12685009038),(1229,109416420453971355838570524),(1230,3416427),(1231,1414180314800414770),(1232,8966140039754874667146),(1233,1085497268072218825),(1234,1139544860908855483),(1235,1080959577744744497),(1236,138555110088899),(1237,14020088508102268911676),(1238,13577366650333239574576),(1239,121510599155912),(1240,9150670557827942711496),(1241,102258473934875),(1242,121510196502728),(1243,9298280542513307254996),(1244,874060931337305936670510252112),(1245,102265050841115),(1246,9187577558973267247304),(1247,684627416971264024),(1248,136349643333656),(1249,22415990864),(1250,9150454358654328242328),(1251,1094477526070509718),(1252,1094477526070542490),(1253,106115422830746),(1254,111233498870042888373927984),(1255,13577348635934797078569),(1256,139103993299101),(1257,133605831188693),(1258,106664910053514),(1259,124807925784691),(1260,414381199000559638),(1261,247615514018863101733507317766),(1262,1085497268072161446),(1263,1099011915513651410),(1264,16980541660),(1265,1441220604597829661),(1266,1441187618846343197),(1267,2343067),(1268,508960090381549642),(1269,13356005721448725102666),(1270,13355909257),(1271,1121528813870252208),(1272,8966176090540045443096),(1273,8855491099955487432747),(1274,414381198463688726),(1275,1558304301117038621),(1276,16175136976),(1277,133605831155925),(1278,126457193283751),(1279,601696894284350887331099623488),(1280,8523269556600267137170),(1281,8892375597952794116272),(1282,53332220182554),(1283,53332219740177),(1284,157234122432534),(1285,13691871370),(1286,62871522110311706454532236),(1287,1855545175863590960),(1288,190771777732696),(1289,3579082731499056414746),(1290,1099011914909311159),(1291,436897547735482390),(1292,1657386792527921249),(1293,193528073035868),(1294,911199133549191299056666550380),(1295,9298276039463033012434),(1296,226513421869148),(1297,193522167455817),(1298,8929260061856649109678),(1299,157240632238102),(1300,228704928890968),(1301,15772434634),(1302,1558296054712582203),(1303,102814874550315),(1304,126454038683672),(1305,9187577559523492823249),(1306,1589839395724034140),(1307,114856808354456190638047292),(1308,1121502422705299616),(1309,136355147202666),(1310,1085497268139327633),(1311,309519165923789313520106602544),(1312,616566985867709923647262564411),(1313,238050374803478),(1314,1508768004824694864),(1315,97025484331347158980231216),(1316,13577312604388260847663),(1317,193528609906780),(1318,1035929081647349934),(1319,116010826260627),(1320,190771777732688),(1321,37783212016548400826384464),(1322,37783396483989137116569680),(1323,9150666051479267770566),(1324,4612208489316584456252),(1325,1121530463808970968),(1326,75264229494205337832972438),(1327,1139547611231781084),(1328,226505905635408),(1329,129758143275051),(1330,106115154460825),(1331,138553901154425),(1332,297140974715023048830643142690),(1333,16644882522),(1334,103366643630219),(1335,129207449002173),(1336,132506990543019),(1337,3579078226249758760989),(1338,53332488568849),(1339,11806425149669825175577),(1340,53332220182598),(1341,1950091627960090650),(1342,5369282586),(1343,1121530462130938039),(1344,116560246309013),(1345,9298276039462697451619),(1346,599232500034115663481835536518),(1347,6936818042713121456274),(1348,12550815898),(1349,1053911039865626720),(1350,124825575853866127322488891),(1351,2842650),(1352,101167351906343),(1353,134156727894211),(1354,626472622171585114112280559810),(1355,133605831123122),(1356,5369315354),(1357,4966629402),(1358,1292583126337929242),(1359,136905506963669),(1360,517282369375241339693017728694454197837858),(1361,9187573055923462799573),(1362,106115489947808),(1363,1441218405574606873),(1364,1558314197728321565),(1365,9335146982121907085472),(1366,1630433372470599754),(1367,9298276039462093471922),(1368,7158178974346951868550),(1369,1032515441575152628765896966170),(1370,134156726722611),(1371,9150449852305653301398),(1372,62127373238289),(1373,136905372786896),(1374,4612208489316651565116),(1375,1139540462862344379),(1376,9150666051479267631279),(1377,1878069771875614780),(1378,326702976251598103430010507911779232448571),(1379,238048629981240),(1380,1292601820317450300),(1381,132505111232621),(1382,6604497364079528575018),(1383,1630397080533745738),(1384,1058449279075877039),(1385,132506923540685),(1386,1121530463137759433),(1387,111233498888057286883606625),(1388,133605830336563),(1389,132506990280785),(1390,7158129430352400441490),(1391,1040432681274704047),(1392,1040437629077020832),(1393,19193618461),(1394,7785399794201909346459),(1395,8523269566496744333487),(1396,133055471313042),(1397,9150666051479267909830),(1398,132506923630737),(1399,136903694131257),(1400,114857140314784724117061689),(1401,4169432579004432842800),(1402,1121523865061171383),(1403,1558314196654506013),(1404,869298094457725081),(1405,66498742345056558871937164),(1406,1116978479696125980),(1407,235851754438736),(1408,139104060407965),(1409,508963939007823920),(1410,139104395854013),(1411,6511257670956995624020058755538970),(1412,183626025934922),(1413,4868357718847837924136368302915643),(1414,1139532215182966941),(1415,106115490054319),(1416,73449401725068866288173190),(1417,37782326473734976247775261),(1418,106115221545117),(1419,70728875746898563090309179),(1420,1032515441575152628214060523546),(1421,1414163272303001629),(1422,139104060407985),(1423,16980222109),(1424,4169446099150976016472),(1425,508966138500882520),(1426,1085495067505336465),(1427,563008783400542234),(1428,8117414157133615939729),(1429,9150666051479267860680),(1430,175934277034049),(1431,14020088509751939129436),(1432,132506655146185),(1433,1414199006430904349),(1434,136904701657289),(1435,1094507216374653129),(1436,8375646064964713889943),(1437,133606435250378),(1438,132506990485703),(1439,132506990485680),(1440,227056332529744),(1441,127008761258150),(1442,53332220182602),(1443,127008761110663),(1444,238054401597499),(1445,132505983885457),(1446,1139516821147566234),(1447,76473524271223836979593404),(1448,9150454358104572559512),(1449,846779546028187787),(1450,1058449279075721355),(1451,132505983885505),(1452,71333486338788292274503738),(1453,133603012305043),(1454,139103993028762),(1455,129205569806490),(1456,1292601818639646749),(1457,1094477526137757862),(1458,819746951604134034),(1459,9298280542513307254985),(1460,1058442681200550027),(1461,508966136890081328),(1462,1121502422705299632),(1463,1094496219781808306),(1464,1044962122311057582),(1465,1139544862318362829),(1466,8929061901822569136274),(1467,136905573728345),(1468,227056735232074),(1469,9187564032779745771696),(1470,136903761952962),(1471,8929174493463661822102),(1472,1121502421899804825),(1473,9298280542513307295960),(1474,76171514204273961841959128),(1475,616559426170573551440616980560),(1476,139104597016753),(1477,12322934006826255736902),(1478,132506990739645),(1479,616559426170573550890861166672),(1480,139103993299146),(1481,1121523865061171353),(1482,75263601827462591661482076),(1483,1441220604597854264),(1484,1441220604597854256),(1485,139103993299131),(1486,69520134534379144305860742),(1487,1089974476467519658),(1488,139100771664026),(1489,127006881423459),(1490,102816619479187),(1491,139100771532939),(1492,6899884008967802060847),(1493,202867479421002),(1494,58639839069354975732777094),(1495,138554908754137),(1496,134156727787698),(1497,4169432588351825379376),(1498,136355549880537),(1499,36573585126059735993524249),(1500,58639839069354977142194310),(1501,9150620991290852327578),(1502,1116992773347090489),(1503,7158178960051690094726),(1504,37782510941179012280967216),(1505,1094503917571096746),(1506,37783101309046965024546833),(1507,4464548965583463874585),(1508,534848131166699065170480726152),(1509,15089733922307694616582),(1510,3568289393054962089273142158938163622671933474),(1511,14020966716625669070901),(1512,4611978784841981575194),(1513,14942272563556993163270),(1514,1441187618846318617),(1515,122105197422654854925770786),(1516,1085463728873414795),(1517,100067437764751),(1518,15436030042),(1519,792729752825897095),(1520,623996741687014832855541620828),(1521,1058449279075868826),(1522,72846377854976078946623630),(1523,132502896590990),(1524,11745411214),(1525,9298253517067185266882),(1526,3579082731499056414794),(1527,129207784259722),(1528,91282607302509834101186586),(1529,1094478076094660755),(1530,62871485144761566481203340),(1531,8117414157133615882380),(1532,70427603630808318149271692),(1533,16980345009),(1534,103366643761299),(1535,76171477306276166810370248),(1536,990879889489084564),(1537,102816082608270),(1538,19193880605),(1539,6862891425685662310458),(1540,166037463367727),(1541,1121528813869793431),(1542,114912589840528),(1543,58639839069350577686372486),(1544,8966135548799832473746),(1545,1040432681274695830),(1546,132506721845419),(1547,8523413684433464967302),(1548,139104530112690),(1549,106114617294987),(1550,133605830877331),(1551,1139544860371943580),(1552,9150449852304847995030),(1553,132504104689848),(1554,599232499111764944048062873743),(1555,127008760782983),(1556,10470252679),(1557,128108541304966),(1558,1121528813870399654),(1559,1117024664487215299),(1560,13577312604388730609711),(1561,1053925882802397207),(1562,9335174031210079281335),(1563,9335174031210683621558),(1564,126456723587136),(1565,15436529760),(1566,1657386792259026961),(1567,131956831862896),(1568,62128917250122),(1569,96218407903275),(1570,1585335794821431325),(1571,292764765796040729),(1572,132506923581610),(1573,15772434619),(1574,76171477315286115179798728),(1575,138553901629564),(1576,1058470169796755610),(1577,111230030661435568656228406),(1578,23287431242),(1579,7158183480145401471146),(1580,873801694353686703),(1581,4612194984014522171440),(1582,1139547061408850107),(1583,8892204438074390962322),(1584,1135043461848514738),(1585,105560297529408),(1586,1116998273120755879),(1587,9187523502581048852632),(1588,1139543759182545066),(1589,139103993348283),(1590,139103993348271),(1591,75264524642104468194115736),(1592,1116976276981891161),(1593,4868362679073686009366039065919628),(1594,133603750527158),(1595,96723363809133160428929071),(1596,1504261105521393734),(1597,183625623232592),(1598,1053939631328673808),(1599,100617260753031),(1600,138548934877277),(1601,1139547611231781052),(1602,1058470169796796554),(1603,1040455770549117063),(1604,96768768532615),(1605,8523269561548874842287),(1606,7158165463547868733606),(1607,9298276005923229507643),(1608,1121528814205984944),(1609,1139525618113200299),(1610,132506923581615),(1611,12766281934764289785882),(1612,76171292838837629342163137),(1613,15906234534),(1614,193521630584924),(1615,134705611301043),(1616,126456320933946),(1617,1139516821147680944),(1618,1558304301117038618),(1619,1085484072456175761),(1620,131957033476281),(1621,1032518163946133919180303859738),(1622,1094503917571219657),(1623,97025631923314147166126128),(1624,133605830836371),(1625,111612913737874),(1626,1121528811319943351),(1627,9335151509361906958493),(1628,1121502422369714342),(1629,134704335896755),(1630,1135035757280059467),(1631,9039854957905986379926),(1632,129207784399002),(1633,1085481871218172070),(1634,139101174431919),(1635,96768768655499),(1636,1089973376754573478),(1637,1080963972637270070),(1638,70728912635910601759752251),(1639,193521630584920),(1640,73146875099735434166681735),(1641,4612208486566060294173),(1642,6309507128873169551496),(1643,128106460790951),(1644,166582521921624),(1645,1134986279256858705),(1646,136355146809450),(1647,130303940485286),(1648,13356005721448725102634),(1649,14027415690),(1650,1558296054712647739),(1651,74962293209700666021634215),(1652,101167351849095),(1653,75264635363083714307678375),(1654,75264635363083714307678358),(1655,7158129430351393734795),(1656,1117024664487215270),(1657,873798943158386822),(1658,134700376170642),(1659,1121530463808970936),(1660,79172421288017),(1661,1558304301049856026),(1662,1630361895557619754),(1663,85772310077578),(1664,129204428857510),(1665,128103306305670),(1666,15436529754),(1667,101167352135833),(1668,9298276039463032807607),(1669,138553297870992),(1670,106115221397550),(1671,139104127246514),(1672,106115422945455),(1673,138554908754131),(1674,1089950282312196177),(1675,1116978477884440669),(1676,914334090999971996),(1677,500184299868763656465291255862),(1678,3948017612971301068825),(1679,123615100178949695544115210),(1680,102815746990234),(1681,8670811983992216232071),(1682,1094478076094898346),(1683,869298093987963025),(1684,101167352135827),(1685,1094477526137757831),(1686,18777373889419200718953653516160606242),(1687,9187582046078072463510),(1688,1139547061408858300),(1689,128658296979562),(1690,72544183117864100927602747),(1691,1053969871388590215),(1692,136903225057464),(1693,9298262511619103187123),(1694,102816284008587),(1695,103915594236043),(1696,102816686727315),(1697,6899911046516069187731),(1698,104881067035475740862144538),(1699,129207784317098),(1700,1040432681274720431),(1702,76171477315286114844033114),(1703,1135044011537268920),(1704,9187577545776577298584),(1705,128649303654459),(1706,4169428081451716706321),(1707,103366643802259),(1708,16242229430),(1709,10469466139),(1710,19194413115),(1711,9187564043226314096814),(1712,139104395731128),(1713,8633778821027248619567),(1714,1139547611231748280),(1715,7181434955),(1716,133056612319338),(1717,481935743770910742),(1718,1139516821147631786),(1719,1139544861982597307),(1720,69520392784293677801554054),(1721,1860045476150861850),(1722,859205349520126897028248338492),(1723,139104932995265),(1724,15436529779),(1725,37782879880570133010571293),(1726,12214755424),(1727,940906974040006873023993561147),(1728,16644980918),(1729,16643940448),(1730,16644980832),(1731,1589829498508632123),(1732,837755298705260571),(1733,3948040131521341489211),(1734,12323478983612450865206),(1735,409860004905345066),(1736,16241336416),(1737,69520097501215630387707951),(1738,157242377322521),(1739,481935191867523119),(1740,62128917282838),(1741,13087752347),(1742,103915594268838),(1743,1441214007528095791),(1744,1441187618913443865),(1745,32247156643098058777838118696929428775252020379673),(1746,292764765258956817),(1747,1099011913835569335),(1748,819735405792379001),(1749,5755947159778633310237),(1750,130307631538351),(1751,1067467471634702478),(1752,16913244361),(1753,123617277192009961460531234),(1754,1630397080600928330),(1755,123315045737123898500644930),(1756,43525277514718128751730735),(1757,138553901154359),(1758,837770698042949747),(1759,4929105909737411996040937256116362),(1760,37783101309056310873382959),(1761,842261101785858196),(1762,8486475166888049926291),(1763,12987070839973862924305),(1764,20771215915288153484462596383238602758),(1765,1837524727892598790),(1766,252561531298705554139634548742),(1767,14351864159359312551942),(1768,896322988273688714),(1769,1121528813869990059),(1770,1657386792259166225),(1771,96218677100593),(1772,562985691307548698),(1773,10035389077813222014983),(1774,53332488175633),(1775,12214657114),(1777,68723436568605),(1778,3579082725450198745136),(1780,20771215915288153484462613428554760226),(1781,58830046847005),(1782,126456052375695),(1784,12765583798204147130397),(1785,9335174030111171993776),(1786,1139547611231649980),(1790,8892326058356624605360),(1792,14020088509750865256508),(1793,9335137999113586016450),(1794,199567870754904),(1795,166038134448166),(1797,1139543212648169648),(1798,8928926761944420720733),(1799,157783140196394),(1800,1032536902406527520764768780347),(1802,1558304301117038651),(1803,129758144315567),(1804,15772238001),(1806,11585037196439035723823),(1810,1085494517279621265),(1814,12483518599),(1816,134702188167317),(1817,1062946280492335165),(1818,1135043453593067613),(1820,102815746990219),(1821,127558852329543),(1822,11843102460087328178223),(1823,9150639005139001606187),(1824,15906332826),(1825,710651031360953757292124667930),(1827,2629658),(1829,1094503917571121322),(1830,129206375235754),(1831,12550643851),(1832,136905372786877),(1833,1121528812595069073),(1834,129206375235771),(1835,292766964282212369),(1836,8892271992068801568913),(1837,9187527987483609186358),(1838,131951059804241),(1839,292764765796040751),(1840,106115422945434),(1841,995398333932773533),(1843,96218677125262),(1844,102816082436238),(1846,792729753094332555),(1847,873801142584434822),(1849,58830382391325),(1850,139100771729547),(1854,8486475166888049688710),(1858,16617195810013112862227187352484405254),(1861,139104395952315),(1864,4169450602750603173935),(1865,58829979566106),(1866,9298239962829606625341),(1869,131951865233435),(1870,4169401060404111015983),(1873,16644489306),(1874,1135043457753817181),(1875,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x325c3418869063d 0x117c3fa814b058e 0x122c1e986848643 0x136444088370d12) (w 0x117c6ee87070642 0x1fd40a588030a22 0x3714132415782ae 0x105c2a38a7f0643)) (q (w 0x2b642ce45c98816 0x35d470a4ad9859e 0x1a2c2af4d4b99ba 0xbb469a88730af2) (w 0x295405b455f88be 0x1f043dd83dd09de 0x117c2af87b50f7a 0x15ec297455f8a5a))) (q (q (w 0x1fb458586dd12b2 0x1f9c3f78d7f0fe6 0x157e0ab845f0abe 0xf742778a8d14c1) (w 0x246406c8cdd1a96 0x2b840c6805a94ab 0x233c46180bb0d12 0x2c2e3fe86b71022)) (q (w 0x352e36b88c31459 0x16642ba85770d71 0x2c2c2778d531a96 0x15d61c98a550ace) (w 0x129c0ea836d0ef1 0x2564178852f135a 0x1b546a5867f1356 0x1d7441183dd145a)))) (q (q (q (w 0x15d61c985751002 0x63c35ccddd0dfd 0x52c05d880f15c2 0x1fec40e88cf0ace) (w 0x117c2408a550aea 0x24922bac55f02ae 0x135c49b8c9d06b6 0x159c46787eb0176)) (q (w 0x36c43f383dd1d46 0x157c2ba87ef0fe6 0x1fe22afc15708be 0xc5e1638567062e) (w 0x1f04439868b1939 0x2fac18b88011046 0xc5e2af815708be 0x15d60c78ddd0df9))) (q (q (w 0x1fe446780bb11da 0x63c6ee8704924b 0x200446780bb11da 0x22140a589250ace) (w 0x117c18b848117d6 0x2a403843178abe 0x282c03380bb040e 0x1b841c4838311d2)) (q (w 0x6b40de859f109a 0x13b41e1820d06c2 0x264c6268a2b1686 0x222c75185670fd6) (w 0x29563f9845f05da 0xc5e2af83171a99 0xb3a2afc3730ef1 0x1a2c2e58cab1542))))) (q (q (q (q (w 0x327445b8c9d0d26 0x2a861ec8670916f 0x230c45d84550916 0x29a2570c6450c96) (w 0x2e5c5cc8bcf03a6 0xe4c562840515c2 0x13c62cf859d09e2 0x29a61ff83d51541)) (q (w 0x230c45d84550916 0x2b1427886d70dbe 0x7542af44f18726 0x1ad44d684870a5e) (w 0x13bc54683dd0d12 0x1d343de87bb0f6a 0xb3a2afc2ed05e2 0x211427885cb016a))) (q (q (w 0x52c43986830bf6 0x14b43ac88070d6e 0x22da278c7bd016b 0x20643dd814b12f6) (w 0x2e8a35bc52d0eae 0x31e426e852f06b6 0x1b74490896112b2 0x26ac27783dd0dae)) (q (w 0x1adc27886dd8726 0x12945f5855f1a6a 0xc5c2b9815708be 0x157e1c98d3289e3) (w 0x32923a6c0c712b5 0x2d202cc4ef00b2 0x15cc69a86b7172a 0x1ade15d8d06816b)))) (q (q (q (w 0x13a40ec814b05a1 0x1b841e183b70b96 0x152c20b859d08fa 0x117c0ab8317016a) (w 0x36c42788317137a 0x234465240b582ae 0x22ec64e47579356 0x1674468c6df116f)) (q (w 0x1ed44de845f0a96 0x13c418b80b50f7a 0x1b1205ac1571b62 0x101423e835d0742) (w 0x2dc4e986d500b2 0x14b422f86430f76 0x1ef41ee87b90f5e 0x33921aec14b0f6a))) (q (q (w 0x101622f83f30dd6 0x7d41b2887b0859 0x139405d853d18fe 0xedc202803d09d2) (w 0x36c420b847d0786 0x26f43da81570f7a 0x1ee42b7877f06ba 0x36c405a82ed05e2)) (q (w 0xc5c2b9815709e2 0xbc64648e10816b 0xf145fc435d8bf6 0x12bc2a14405877a) (w 0x9b42a244f18b1a 0x1a9c341848f0b96 0x9b60a58393194a 0x1a0c2e582850ee9)))))) (q (q (q (q (q (w 0x16465289f50f1e 0x366236ac14b0726 0x1974245495b81ca 0x1d8c58b8e5d1543) (w 0x2b1653f8591057a 0x52c6ee8ca50dfd 0x397424586891186 0x1fea570c18f1aa6)) (q (w 0x28e405d86d50d72 0x52c184876311da 0x2fac562854b15c2 0x2d40ab845f0902) (w 0x29fc2fa46b9862e 0x2ec36a8d32958b 0x2b842698af511da 0xca236ac9bd0a96))) (q (q (w 0x2932585c3091c32 0x1bb25cac2b9162a 0x30ec2ba8ddd0ade 0x117c5ca818f0296) (w 0x1b54272853d1616 0x17241ac83c3076e 0x1ae42408db1137a 0x2d40ab82c708be)) (q (w 0x23446bf40b5862e 0x1fbc22f87e717d6 0x22e22bac0b502ae 0x1f9c1ee89bd0a96) (w 0x1ecc17685751b62 0x2d43f7831708be 0x2e3c3f6457582ae 0xf7418b845f17d6)))) (q (q (q (w 0x55c05a87ef0fce 0x1ae64ad87848b93 0x2e4c57a86d58e2e 0x36c43f385c909a6) (w 0xc5c05a87ef0aea 0x28b205ac15708be 0x15d61c9831794a2 0x2a822e4c23b1aa9)) (q (w 0x117c40188b987ba 0x2d40ab88250fea 0x2de05b8d34816b 0x1f0440088731451) (w 0x234654587fc82af 0x55c1f382c717c1 0xb3413e80b882af 0x2e40ec84e88173))) (q (q (w 0x19342e58b9703a6 0x238455e86930946 0xedc1e182ed0912 0x1a7205cc45f085e) (w 0x2a3436c427d8bb2 0x13bc24386890d16 0x17666998c3f07ba 0x37f236cc3dd0fdd)) (q (w 0x14b422f80b7048a 0x112c0218835085e 0x28a605a84111b62 0x1eca545c18d11d9) (w 0x2fac4bc815714aa 0x112c0218a8b1452 0x36c4240842f08be 0x55e05a841108fa))))) (q (q (q (q (w 0x190c514c5850a85 0x2da291cabb0a46 0xe4c4f540b78a5a 0x206468e878e94ab) (w 0x1d8c37f4a8d8e42 0x230c0a58a07194a 0x2a341ee84870d12 0x304c05d4a8d9aa6)) (q (w 0x354c54682b9007a 0xb9c51b4a8d8626 0x368c11588f30652 0xf742448a3f0d16) (w 0x1c5c3f387ed0fde 0x9041954a3f88be 0xae401e80bb15c2 0x28fc6a98a8d0bb2))) (q (q (w 0x2dc1898481084a 0x104423e83c30a46 0x117c217841f106a 0x2de05a8157088a) (w 0x148e41a8e191bf9 0x2ec14a8c9f19d9 0x1e1c5cb82350536 0x52c41d897b17a2)) (q (w 0x1ed438c87fd05da 0x7a405d45d98fce 0x1a4c0cd87b292f7 0x148c2ec84890172) (w 0x1094217852d08be 0x13945f58157088a 0x26bc05b84e903b2 0x104423e83c31b62)))) (q (q (q (w 0x22043f340b9816a 0x23d445d84890a47 0x92405d82170c46 0x10bc22f8dfd0456) (w 0xae42ed82948bb3 0x341432e84868bb7 0x176c61d8c3f07ba 0x13a40ec80b90bb2)) (q (w 0x55c05b8beb09ca 0x11f441a89af0786 0x10bc22f84251b62 0x28b205bc0b50822) (w 0x197424440b99422 0x1fd4217845f02af 0x2d605a80b71006 0x1d1205bca8b0085))) (q (q (w 0x176649e82eb0ace 0x176e44282c710be 0x35ac340893d81be 0x130448c4681994a) (w 0x284606c81db19ba 0x1ef22bfc57f0af9 0x28fe3dd87310982 0x1ed439c82eb04d5)) (q (w 0x20745db871e84d7 0x1a244618ca50e7e 0x39cc66e4a8d80b6 0x38946494aa183b6) (w 0x6f41258cc30446 0x2f1c38f804315c3 0x1cfc40e86ff05d6 0x6f45968cc295eb))))))) (q (q (q (q (q (q (w 0x2ec1e98c130c9a 0x231418b80df0d06 0x2bd41c98d6b194a 0x52c6ee84a50a5a) (w 0x39cc3984af584f6 0x2a8457a8b0b8f76 0x2bd605a845f04d6 0x16aa583cb070631)) (q (w 0x2cb66d6889f1b3a 0x6f456082990a7a 0x28fa5c7c04301ea 0x9ac5088b8f151a) (w 0x52c05a845f15ea 0x21b43408a3a84d7 0x9ae22f814b04d6 0xfcc3498b490859))) (q (q (w 0x1a060a58a130912 0x6f414c85410979 0x37c05d8361085a 0x159c6b588c50ff2) (w 0x24643fd8b0d0ad2 0x284e296845f1002 0x2c345988aad1345 0xc5c33f83d3132e)) (q (w 0x117c66e8393194a 0x231431e4a3f8296 0x1a0449b80bb0086 0x129429683610996) (w 0x284c22f8a3f04f6 0x33741ee85748c7b 0x197402d4a3f81b2 0x2c3431e8a3f171e)))) (q (q (q (w 0x28ea31eca1308be 0x117c135863d0366 0x2b845c7463d816a 0x1c5c7518bdd0086) (w 0xbac6ee8bc70dee 0x1f9c3f987371ab6 0x31c466c821a8cbb 0x2ec02181ad03ba)) (q (w 0x322a51fc9370976 0x8ac05d8a8d858a 0x31c41ee8b030afa 0x12fc2658b8f0fde) (w 0x159c3f58361147e 0x1fb432e8b0d1d46 0x18f43f987b30fce 0x17622bec0b508be))) (q (q (w 0x13ec59f45d9858e 0xf0c356847e8c7b 0x2d2556c993092a 0x20041f38ae1854a) (w 0xd4c4a04af58afa 0x29ee53d86929283 0x306424582e704aa 0x26c423f83d306ea)) (q (w 0x250422f84fb12f2 0x3d445d85da9693 0x2f1c408871d193a 0x176e2ec88850ace) (w 0x32740c088bb1279 0x2d242ed882307ba 0x117c556886d1ab6 0x28643f745db816a))))) (q (q (q (q (w 0x2d4152857c927b 0x2fc40fa80ba854b 0x17fc1c6862109d2 0x21ec42289f5107a) (w 0x52c44280df01ea 0x33941738d4493eb 0x27d421683f3169e 0x2cf4036822b0d02)) (q (w 0x52c44284fb0c7a 0x604024868093eb 0x52c06f842b01ea 0x27d445c849c8d03) (w 0x11e41ac845f10da 0x15f457a85db08f6 0xa9453582a5016a 0x15f62d185f4854b))) (q (q (w 0x1ed43fe8cf915e5 0x52c1758b069173 0x27d63f387b50e72 0x22be214874d115d) (w 0x80c44f82230085 0x10b42058c1f057e 0x2bd62fa84b1095e 0x1eca278c4f10859)) (q (w 0x1934461831919ca 0x397424586930d12 0x307c1738203080a 0x13c41f9840b08fe) (w 0x27d457a82bb032a 0x15542c6845f0992 0xb1c48288af0536 0x307c10188a0880b)))) (q (q (q (w 0x190c4de86ad08fe 0x10162aa8941080a 0x27d63fd826d0fcd 0x2862136c26d1031) (w 0x1fba2e3c8770b8e 0x27d401e85c704da 0x2e2411184ed0176 0xa2c187889f0b56)) (q (w 0x133432185450bea 0x117c2028b0d099e 0x12fc482829b058e 0x2d415285550b1a) (w 0xedc4da80e884db 0x26f427d8c8312be 0x6bc2aa8941155a 0xa9448288af04da))) (q (q (w 0x16ea074c0b5058e 0x2844751426d81ca 0x10165568884854b 0x11fa44fcaa11231) (w 0x3a8a4dac55916ae 0x37142a4489f913e 0x102c1908c189543 0x227c556897908fe)) (q (w 0xc864a080b5058e 0x101605a84050549 0x92416443218642 0x2d407483210593) (w 0x12ec01981c2960f 0x2d262658361085a 0x168c0638b3d0859 0x190c2a18c110a92)))))) (q (q (q (q (q (w 0x276259ecb0d1692 0x12943ba814b0006 0x172c4cb888519ba 0x3394341867f11d2) (w 0x2c1c05d8b3d07e6 0xc8405a852d08be 0x23ba001cea3058e 0x230c344805b031a)) (q (w 0x246466e8393145a 0x2c1e5a086888eeb 0x2c5c02d8cdd1cba 0x1dd402189c5031e) (w 0x117c0018ea3061a 0xe05a80e90642 0x2862190c24f0c79 0x12542be463d897e))) (q (q (w 0x2d416388851326 0x330a001c0030afb 0x6f41858c9b06ea 0x228423f89d30c86) (w 0x27d23bac9410492 0x1dd405d89b5119e 0x1f9a3bac0b508be 0xc2c1ba49b5919e)) (q (w 0x1dd455684fb1362 0x35723bac941016a 0x9d434189b190d2 0x16c4d8869284eb) (w 0x9d622f82751363 0x1f9a4fac2b71989 0x117c4fa82751362 0x1f9c2b3819e84eb)))) (q (q (q (w 0x2ec01e88010ff6 0x9ec189852d04ea 0x9d61208226833f 0x117c4fa89b10875) (w 0xc3ba819f155a 0x10ea4d8c0b501d2 0xc4c4d880bb007a 0xc3ba819f155a)) (q (w 0x284a0cfc0b501d2 0xb2405d8313007a 0x2d4074819f0006 0xc861908b0c8eeb) (w 0x2ec19087751369 0xc07480b50592 0xd8451d42c9833e 0x52c3408ca5085a))) (q (q (w 0x230c67283f3161a 0x117c509805b0d12 0x67c186800315f2 0x1a0605a82c901d2) (w 0x24923bac18f048d 0x20040a58ae10ace 0x2b024dac45f1363 0x377445e4a13892a)) (q (w 0x26d4509814b124a 0x2d4186845f0eea 0x2ec01e89b0917b 0xc4c22f8681117a) (w 0xb240748003033e 0x197c2b3835e8d03 0x51c0a180e30b6e 0x24840c28187079e))))) (q (q (q (q (w 0xd9c349868910d2 0x1c5c58683dd090e 0x1fcc3f387ef18e2 0xb2434087c50ea2) (w 0xc0cf830d15f2 0xe05a80e908be 0xd6420588af0859 0x190c1e184cd095e)) (q (w 0x2b1418587711906 0xc2aa89050b1a 0xe05a82c701d2 0x3a64a08aad12f1) (w 0x2cc411582150975 0x2c346fe838706f6 0x33740ee8393106a 0xf9a0cfc0bb110a))) (q (q (w 0x2c8406c4215995a 0x24dc75142c999ba 0x159c74e87eb0176 0x2ab42ed843a87cf) (w 0x1eca135c0b504d6 0x2d422f826b0cba 0x16de49b80ba84d7 0x9ec2b387f9118a)) (q (w 0x176e40087fb1232 0xe1c2968801042a 0x1a065de831c8cbb 0x2c3432e842f02ad) (w 0x2d4001842304d6 0xf9c3f7415788be 0x193418e822b1bfa 0x1c5c24482b30d26)))) (q (q (q (w 0x55c3f987b30fce 0x11ec5868443070e 0x117c211883504d6 0x55e001842f016a) (w 0x112c45082490085 0xc208894108fe 0x27d4021426b82ae 0x10444a0844b1232)) (q (w 0xf9e05a800302ae 0x2c341c3837b0bb5 0x2d4001852d07ce 0xf9c556843a87cf) (w 0x85458645db816a 0xc1f388010bb6 0x27d41524215816a 0x2504225826b0086))) (q (q (w 0x55c0018411016a 0x2ec01e819e84d7 0x85418989570492 0x9ac05a8157161a) (w 0x361c51d419f8006 0xf405d805b126e 0xe1c1bd819f0592 0x9ac23d8b0d0886)) (q (w 0xc4c001842f08be 0x67e10a80b502ae 0x3a402189f50809 0x2d44a0847f0896) (w 0x67c0ab80030822 0xf445e80ba81d3 0x3a423d88a70afa 0xc05a8215033e)))))))) (q (q (q (q (q (q (q (w 0x3a8a074c1570626 0x2504225804313ea 0x2d400181570822 0x28fc3f5415781d2) (w 0xe1c1bd8ea30ace 0x117c3f68157161a 0x1fcc05a80030fce 0x2ab45ee415781d2)) (q (w 0x2c346568bdc833f 0x3a43f98157033e 0x151a074c003016a 0xb3c12a8157883e) (w 0x50465286830b96 0x67e2aa87fb0e72 0x52c4cf8ab508b1 0x1a2446186930b96))) (q (q (w 0xb9c0cf842f0912 0x3a42aa8411183e 0x67e22f80b50006 0x856321842119d9) (w 0x8ac23f83bd1bf9 0x1f9c22f842f11c2 0x15542088c1f05ce 0x1ecc00180e9016a)) (q (w 0x2ec645821484d7 0x1e1413587ef046a 0x193418c829b0546 0x2384244822b0d26) (w 0xb9c217845f0f66 0x2d42aa8411183e 0x67c3f384450e2e 0x307c185800301d2)))) (q (q (q (w 0x3a42aa80030822 0x110405a8b0d016a 0x11fa0cfc00301d2 0x15542088c1f14de) (w 0xc07480b5033e 0xc0748441161a 0xd4423e4003816a 0x10bc05c40b5869e)) (q (w 0xcd419c8ccd085a 0xe4c3e580150026 0x168c27287c70faa 0xcdc63a8543016a) (w 0xb1c001833b0672 0x37ac397400388be 0x4fc0ed40e98f4a 0x8561598716833f))) (q (q (w 0x9ae3a389f7103d 0x213c1f08237141d 0x1c63f780710dee 0x1eb43978b6101e1) (w 0x2bdc39f40f18f3a 0x2c9a164c4550726 0x1cf21a7c8191d36 0x29d21bdc72d0ade)) (q (w 0x1bbc3cf83e78726 0x2aec22544058f4a 0xb82210cdb10822 0x5ac0b8857d83ca) (w 0x197622f84050bb7 0x92c2ed8a8d09e9 0x2c423a3c65d0316 0xc3a3477196a6))))) (q (q (q (q (w 0x15f43ce47478902 0x5ac0b880030e8e 0x6623a3c4810d4a 0x38c5e948bd8086) (w 0xc740c3818517ae 0x1224349864d10d2 0x15e426282b305ee 0x1e5c3cf87110f56)) (q (w 0x24963a587a10f32 0x255e322884f042d 0x2dba340c22b0d02 0x1a0445083590816) (w 0x2462171c2e303b2 0x37c0c3883714c2 0x28c04e84b1006e 0x149c292836307a6))) (q (q (w 0x274c7278e411112 0xb8c12888a106b2 0x5ac0b8845f122a 0x249424b818b0176) (w 0xc22f88bd0316 0x1a946d8816b02e2 0x28e3a380bb0902 0xb8e3ce84971d45)) (q (w 0x5c400186a50146 0x13d2051c48102d6 0x5ac0b880030afa 0x4740948c131576) (w 0x104423e83bd0842 0x246208ec0a30902 0x1a0631188bb0912 0x76410b82330ba5)))) (q (q (q (w 0x125c48a868105c2 0x2aec217845f080a 0x62c08e82e30176 0x11f41de8abb0842) (w 0x5c400180a30822 0x1a92051c48102d6 0x20dc75386891496 0x1c1c0c587271096)) (q (w 0x125c1c9879514ea 0x1fd43d6881f1006 0x117c0b8816b0146 0x36fa051c4810006) (w 0x322c1138cc70c56 0x2df208ec24b037a 0x15a43d586a51142 0x1bbc125811d0efa))) (q (q (w 0xe4c3cf845f14ea 0x33720b8c0030f4a 0x24642e98a750726 0xb122e9c45f05c7) (w 0x6f414c8b6301ea 0x5c42e9862b84be 0x2f7a2e9cd0b1576 0xc0c3b84681837e)) (q (w 0x92c34087479cde 0x12040b885d3117b 0x2aec3158ea282e3 0x22f4001879d1a16) (w 0x120400181710f3a 0x174e22f840482e3 0x8cc12f86491751 0x1fec3da86f905c6)))))) (q (q (q (q (q (w 0x61430186fe8c57 0x15e438246039bba 0x125c5d482e70466 0x22f612f8603026e) (w 0x25e63dd83e70de1 0x22f440f83e70e0d 0x2ec31582e312f2 0x117c2e98d0b1576)) (q (w 0x2492171c1710006 0x5c405d845f0086 0x1a922e9c0030f5a 0x174c315cabb106a) (w 0x22f64448a888ba7 0x2fcc03e804301d9 0x18dc09b857905ce 0x1222492c45f19ba))) (q (q (w 0x1a2422a83cd14d2 0x17fc41b89290cd6 0x10c39249798bf6 0x202c3c989791096) (w 0xe4c31b8145124a 0xb8c48c852d19ba 0x12040b885d30146 0x28e753891508be)) (q (w 0x5c60e080f9138d 0x349424b8069177d 0x24960b8830305c7 0x28e2e984810146) (w 0x111423e83bd0841 0x28c210c6a50822 0xb8c17385788147 0x1e743f98ea302e2)))) (q (q (q (w 0x1fd43d987e70c56 0x1204001845f0146 0x274c6d88bfe8147 0x22822e9c0a30c86) (w 0x274c23e862b848a 0x1012352c0a30c86 0xc22f847d1696 0x1016051864313a6)) (q (w 0x94406d81991b85 0x18dc09b8ba904c6 0x149c61c822b1a66 0xf0c1de845f0086) (w 0x274c240840508fa 0x1a9405d80a30c86 0x1cac2c389f892f3 0x11f41de8979142a))) (q (q (w 0x274c2e986a5080a 0x14aa202c0a30c86 0xc0c2c382dd03f6 0x1e1412f8a150e56) (w 0xef41e1862b0ade 0x1e743f58a6b08fa 0x28c32189d3080a 0x23b2051c4810006)) (q (w 0x101600187630cba 0x2ec3cf88cf039d 0xc24080a3080a 0xb0a0e7c0030f56) (w 0x2ac386816b092e 0x14ae17f8043049e 0x12040518405039e 0x73c2108c98839f))))) (q (q (q (q (w 0x176c19441cf8146 0x101617f852b0492 0x14ae12488a108f9 0xc0e784050f39) (w 0x377a202c4810146 0x14ac3f3876b119e 0x108432187eb13a6 0x28e05181cf080a)) (q (w 0x29542cc89cf0341 0x230c4ac89970dae 0x13bc1c984550cfe 0x1b5c2a7852e8343) (w 0x1aa44b088bb0d6a 0x29520e7c3dd09de 0xfcc3cf81cf1506 0x1e5c3d387ab0342))) (q (q (w 0x129422f87a50f5a 0x305c0198b428343 0x108626b8d36880b 0x53c33a452b837e) (w 0x174e5a987710a9f 0x14ae0d083030a56 0x14ac4e98b2b143d 0x2ef474e80d88a57)) (q (w 0x2ec0218919122a 0x197621489c68c57 0x14ac22f89250c55 0x120405181a11b62) (w 0xf7440c41a18006 0x18ae45b86a88a57 0x26b402a8d730d69 0x1a6430d896903be)))) (q (q (q (w 0x18ac4f584e10926 0x1b7427783dd05ee 0x1e5c3d3879f0726 0x1d2c3d287a10f5a) (w 0x300a352c211094a 0xd8c0df842d005a 0x22dc18185d2916f 0xc0c0f282dc916f)) (q (w 0x22e245bc8b70a82 0x8ac30187b511f6 0x7941078243026e 0x6fc69b84bf0afa) (w 0xc0c0f28d250ba6 0x22dc5be83c3078a 0x174e22f852d0d4a 0x180e1b181bf0979))) (q (q (w 0x1dc65a98bbf0ee1 0x1a942e986030e8d 0x28c001852d08be 0x29522e9c4810342) (w 0x1e9c3cf862b8c56 0x21da352c7a50f5a 0x1ff447d8a5512d6 0x1d1e40187fb0f6a)) (q (w 0x1e3440c8a770e3d 0x258445bccfd0f76 0x122434986890c9a 0x54417081d90e8e) (w 0x2496217848f0cea 0x14aa2a7c1510a9d 0x14ae1e883cf0726 0x1e3440c895b0e3d))))))) (q (q (q (q (q (q (w 0x25e6547845892d7 0x200a4cfc45f026e 0x249427849ad91a2 0xb7c07d85410a7a) (w 0xb7e171854f17e6 0x764492c3851139 0xef41e280a7026e 0x11f47318a8905ba)) (q (w 0xafc2c884170a7a 0xd8c2168027005a 0xc24786a502e2 0x9e22f80430176) (w 0x10c013853b1aa1 0xc24786a502e2 0x32944b5402788be 0xb840ec88b6878b))) (q (q (w 0x230c4b083c5026e 0x122434986890c9a 0x5c4013842f0e8e 0x1a9402180bb05be) (w 0x12040d085d3091e 0xc0c22f80030146 0x28c240848f0d4a 0x3a42013c45f0006)) (q (w 0x1e9c3cf80bb09de 0xb7e3d287ad0f2e 0x2302352c17105c5 0x1fec3fe839319f2) (w 0x22de73788bc8e8f 0x14fc460c99f1511 0x3544019842d07e6 0xb7c1b18171097a)))) (q (q (q (w 0x10c72788b708be 0x1c8216fc45f05be 0x363245bc78f1096 0x28a425b496b850e) (w 0x9c16f841f0846 0x120400181a10ba6 0x12fc34740278146 0x1dc41b181bf0976)) (q (w 0x1fbc3f684ef0606 0x684748876a8343 0x1fb43f784ef0fce 0x9c3fa879d0f66) (w 0x28c240800308be 0x39bc53688bc804f 0x1440ef41a185fe 0x1a641fc861b11ae))) (q (q (w 0x124c4e98a1f0c06 0x73c4f584e1091e 0x1eac3cf839309de 0x117c3d287ad0f4e) (w 0x73e10884a50a5a 0xd8c0df84d70975 0x73e0e782ff0ee2 0x1e7c05d88cf09e9)) (q (w 0x36c40e781a103bf 0x120401380030146 0x5ac1618e608343 0x6840b88043138a) (w 0x36c40e781df05fe 0x9c05184810006 0x6fc21086028343 0x3a8a0e7c2ff0ee2))))) (q (q (q (q (w 0x1f9c0e7876b119e 0xc0d0879d1b62 0x68601380a30902 0xb9c3ba8a750ddd) (w 0x18f20e7c3930dba 0x24842178b930d6a 0x256c58489e90e22 0x73c05d88cf0efa)) (q (w 0x1e9c3cf839309de 0x23b20e7c7a50f5a 0x77e17f857d02d6 0xb7e3fe882d0e8d) (w 0x248410d896b030d 0x1a4c34488e910d2 0x76416f44218916 0xbfc0b5818f05c2))) (q (q (w 0x7ec32482e085bf 0x117c3fd82df0652 0x76421042df85fe 0x5ac0c782e11cba) (w 0xf12210c2ff08be 0x7ec17043c5951e 0x108419483c5026e 0x1a6c17f845f05be)) (q (w 0x77c35282df8176 0x73e22f81cf05fe 0xbfc34d86a50da9 0x73c3ce87ef0fce) (w 0xc22f80270342 0x2212013c0a30902 0x9c321876d1a12 0x12ac52a41a18006)))) (q (q (q (w 0x1a2449089611066 0x1e941c9845f193a 0x73e3cf87ad0f4e 0x1e8a1e2c8cf1a19) (w 0x7c400b41cf839e 0x1b5c2da82e08843 0xe4c02c8599026e 0x30fc181849389de)) (q (w 0x12ae4de854b1a66 0x29643da88fb12dd 0x30fc2a5849305ce 0x10bc20f8d330a86) (w 0x190c6d88c4f0956 0x9c0d08003039e 0x124e22f84810146 0xb8c0b6842105c9))) (q (q (w 0x23020b6c25f18fe 0x124c12f85f307e6 0x190c00180a3039e 0x5ac1944421804e) (w 0x97c15c8a4c8927 0x73c21081df05be 0x9c05184810006 0x30740b641cf8342)) (q (w 0x1e743f584811bbe 0x9c3218003039e 0x1ecc74887e6804f 0x5b63fa84ef08be) (w 0x1c5c3f388cf0d71 0x9c3b5816d0d36 0x73c3ce87ed0fde 0xc22f80a30342)))))) (q (q (q (q (q (w 0x2fac3b640278902 0x315a051c003004e 0x5b618c822b05ce 0x6861e183b7121d) (w 0x73e0138beb1109 0x77e20584171b4d 0x11f416fc3b71ca9 0x9c255c1df0843)) (q (w 0x3282051c0a3039e 0x73e0138beb0006 0x98c2ed8c5f1b85 0x102c20c84170a8e) (w 0x6860f981a108fa 0x108420cc4171aa1 0x26bc72a8b7c8843 0x12040d080430842))) (q (q (w 0x28c5f58ca11b62 0x26f20d0c003004e 0x36c423e8b7d082e 0x68416fc2df0843) (w 0x2fac05180031942 0x5ac05541a1804e 0x6840e782df16be 0x9c5f580a30902)) (q (w 0x6861e989268157 0x2c5058e190a4e 0xa34216835b06ca 0x102c20b85910a8e) (w 0x117c27f8ad308fa 0x73e001879f1b62 0x28c0e78ad316f9 0x73e055802717d6)))) (q (q (q (w 0x25ec16fc235042d 0x76464e869311d2 0x10841e183b709d2 0x1e5c3cf81cf0f4e) (w 0x2fac051800308be 0x2ac01384ab004e 0xae41e2879e804f 0x97c17f809e839f)) (q (w 0x9c15c8b5b039e 0x120400180a30156 0xb9c1518ac6804f 0x122460f87110d26) (w 0x117c2178411088a 0x22bc57a409f8f3e 0x1df404f89050b1a 0x2b5204fc5550f2e))) (q (q (w 0x27c23d8b0d16fa 0x9c27a855504fe 0x13d204fc0030efa 0x29440db40a38006) (w 0x1e943ce845f0e5e 0x9c6bb87a707ba 0x2b5413f40ab8006 0x2ac23d8b0d16fa)) (q (w 0x9c04f80a30aaa 0x27e001879f0efa 0x27c0518c3704fd 0x27e01380030efa) (w 0x28e3988deb0f75 0x9a055c23b128d 0x301439e41cf955a 0x227c0e7888484ff))))) (q (q (q (q (w 0x5b60b6831c839f 0x180c0f28c9b0dc5 0xf161838771037e 0x212c20bc8690d55) (w 0x15a41c987250de6 0x10865988ea319ba 0x3a743498869116d 0x2ef4210891700b6)) (q (w 0x1a244b086f28843 0x10e43c784891662 0x1e343878e9d0726 0x10843c287930f0e) (w 0xf1405d8043177a 0x73c5868885060e 0x9bc22f8027013e 0x245401381cf013e))) (q (q (w 0xc045c48b508843 0xc045438d6c88fb 0x12ae1fc853f0903 0x35ba1e2c3c51109) (w 0x398c5a6853d0402 0x27144428b3102d6 0x1084180889f161a 0x10b20b5c027013e)) (q (w 0x22141b082b1080a 0x398c29f853d078a 0x2c340b5847d138a 0x27c2108301113e) (w 0x108444f80b7004e 0x2dc13781ce816f 0x1be205bc09f004e 0x1ce43fd87fd0312)))) (q (q (q (w 0x104420c416b8fce 0x6241828c1e8313 0x81c62b41898aaa 0x10c18281e51906) (w 0x9c05b809f0312 0x13c461480fa8313 0x250460f89bd0816 0xaf41008b4d17fa)) (q (w 0x35bc1e18b7d120a 0x27c0c48d770602 0x62601380b70aaa 0x10a0e7c15102e5) (w 0x2e241008d5118ae 0x11ec2aa830716fa 0x2e242498b4c8563 0xc1c32b82b10402))) (q (q (w 0x15540c4847b08f2 0x27e013809f016e 0xc3ce845f01d1 0x6b411585cc816f) (w 0x389424780bb09da 0x132c08e89a30976 0x1db41f483611662 0x1e7c3d28a750dde)) (q (w 0x32745bc8688823b 0xe4c08e87a70313 0x2dc586879f0f4a 0x9c001845f0f3a) (w 0x315422a40b7813e 0x1a4692411d8726 0x2d6c00b42b1892e 0x9140218e75058a))))))))) (q (q (q (q (q (q (q (q (w 0x97c4508a9502e2 0x39d21dec3bd03be 0x97c55b43c384be 0xf1407b8152878b) (w 0x5c45c783c3117a 0x125c1588152878b 0x190c60e8a150b4e 0x250423f83bd078a)) (q (w 0x27c05b81df004e 0xef602182c48563 0xc1c1718c7f1a56 0x9c05b825f0562) (w 0x2ab43b640b7813e 0xc05b80270563 0x131425f8b2285c7 0x2e3c42684ed0f4e))) (q (q (w 0x9c1b08993166e 0x1db4001879f013e 0x9c00182e3161a 0x39c04f42e3816e) (w 0x2de05b82e3004e 0x6dc397830d0ee9 0x131424486891186 0x29d405d86ef13ea)) (q (w 0x117c1c9879f007a 0xac43d242e38626 0x2dc013879d05c6 0x1db2158c003013e) (w 0x2ec15883211426 0xb8c3d2879f007a 0x9c18980030f3a 0x10b2158c09f016e)))) (q (q (q (w 0x190c25a82e38896 0x3dc60e896d056e 0x250424084ab1a82 0xc040ef825f183e) (w 0x77c7318aaa83bf 0xac412f8027016e 0x2dc158841d013e 0xfcc08e40b7813e)) (q (w 0xdf43d3842d07ba 0x24142c688af099e 0x1cbc23d8b0d16fa 0x117c3d2879f1ce6) (w 0x1e7401380b70aaa 0xf4c3b941df8006 0x1e7c397879d1262 0xc01380b7035e))) (q (q (w 0x26bc4af8c1e8563 0x1bbc15889bd0822 0x2504556813f1bba 0x77c0d7872f0f3e) (w 0x1554001845f0f3a 0x19d20d7c027016e 0xfe461a81710786 0x190a0efc5551b4e)) (q (w 0x6bc61a81df01ce 0x9e013809f016e 0x4c00a85f31b51 0x1f8419d8339001e) (w 0x1e6c05a85430aaa 0xc013833b0672 0x15a42b688268007 0xa6463f8cf2804f))))) (q (q (q (q (w 0xa6c12a8972813f 0x2d60de8c130532 0x1faa05bcd3f0c1d 0x1fe4073c73d1ce6) (w 0x17cc57282e4835f 0x39cc3ff41df84be 0x15ac158c7f10e86 0x6f432181df035e)) (q (w 0x315c18184d90446 0x77e19d8a92835f 0xc3619282fd04c9 0x2c4a190cd930ef9) (w 0x93c5bd43c388d6 0xc4012838a878b 0x3a6074879c880b 0x102e1118ded0449))) (q (q (w 0x10460c188451b11 0xf740c0813f0fe1 0x1ffc3a1872301ca 0x12ea20cc18f0322) (w 0x21da20ec4bf035a 0x1efa210c2351c7a 0x11ae11582351702 0xa0611a82810841)) (q (w 0x146c14389490d7d 0x345411b84218c4a 0xf743ff44798e06 0x11f4235842088fb) (w 0x2e4c25f84790322 0x111415e83a31042 0x1086013827b1ab2 0x11ae01382411701)))) (q (q (q (w 0x1ffc3a189310fe1 0x11ac0c8818d1a2a 0xe8c41084210176 0x111413d8d59057a) (w 0xa0c4a44421804e 0x8ec6ea8af30d7e 0x10843df87031a2a 0x356422283a31042)) (q (w 0x60a235c02704f6 0x1934434831b02c2 0x2c0c57986bf0506 0x1fc223fc3dd0a36) (w 0xbe42ce449388ce 0x132e14181868957 0xb9c49f81e5041d 0xd6404084cb0632))) (q (q (w 0x13b425588290ab6 0x21a44ac88f30a26 0x1a4c346868b0c9a 0x11fc1158493193a) (w 0x62c3a187ff07ba 0x10843df87dd08d6 0x16442a583a31042 0x11142c984cd097e)) (q (w 0x11ae13d8d59004e 0x2824142828312e5 0x1d0c49f813d1106 0x22043f8447f8f52) (w 0x169e0f28b9e8997 0x9ec26587a90606 0xe9420185b88997 0xf34246848b06d6)))))) (q (q (q (q (q (w 0x20dc3358689079e 0x1ffc46384cb0bfe 0x15a43ed88090316 0x1f740b644cb81fa) (w 0x257464e88208b6b 0x31a45cf8e510ffe 0x16d432588bb03ca 0x10843df847f03ca)) (q (w 0x16d6013827b1ab2 0x11ae235829b0996 0x13fc648822b1cbd 0xe8c6af829b0936) (w 0x11ac3bb82811042 0x9c222827b1ab2 0x102235c4210f7e 0x178433586890baa))) (q (q (w 0x8ec0c385ff106e 0x132e6898a5a8083 0x4bc47b841b0ac1 0x1f402545cd888a) (w 0xb9c1b1812d02fa 0x2e0c21683550836 0x161c689856112de 0x356414d85950a96)) (q (w 0x1586013844504f6 0x206c1738ad10f51 0x19342778319172e 0x2c0c34989b90456) (w 0x208425f83dd193a 0x16d42b08a5b0b1a 0x1fc423285cd0536 0x9c2228d590086)))) (q (q (q (w 0x165423584210f7e 0x130c410456184f6 0x356401386770632 0x11943f844c384f6) (w 0x1ea403c81ce8b6b 0xb9c17c82ed0e86 0xa6c08b85b50986 0x1aec23584210f7e)) (q (w 0x73e2b080f301de 0xbb43a18b530f51 0x206a235c2e705f2 0xc6c4d5822b16d2) (w 0x10432688f30e06 0xa7415086930d16 0x1d6c40484c3193a 0x2ec23580df01fa))) (q (q (w 0x35641d188210502 0x3cc07786bb039e 0x111421087bf0ac2 0x1ffc2da827b004e) (w 0xc5c44d888e8083 0x13a43d4838d1416 0x1fc44a081e904de 0x126c2c685a30086)) (q (w 0x35641a98b35099a 0x10441487ff04f6 0x3ce22f8027088a 0x11fc0e7c1e518d1) (w 0x9ec21087bf0086 0x3cc58680411052 0x3ce3ee80411052 0x16bc187830508fd))))) (q (q (q (q (w 0x3cc21087bf0543 0x1dea235c0411052 0x3cc3ee846b0a1a 0x11ae01380411052) (w 0x2cd424d85030541 0x3cc21087bf08d6 0x9ec6ac80411052 0x37a44144041804e)) (q (w 0x123452d855b086e 0xf4c5be83590916 0x32442948da1077e 0x8b432286891c4a) (w 0x1c0c41b84c90456 0x36940c38821128e 0x1f6c40487dd0502 0x9ec6ac80270eb6))) (q (q (w 0x10439182a301ca 0x2df463740f38ffe 0x92c6488529077e 0xc4c01387dd0992) (w 0x356407980bb0082 0x5ec3a1428184f6 0x43c17380d302ba 0x1a4c32685ef1b42)) (q (w 0x285c24683c1026e 0x1f742178b7d106a 0x1c8c15180e5004e 0x20dc42540d38082) (w 0x10dc32d415d8c8a 0x21a442542a18866 0x1d0a1e0c48d0d26 0x36cc17a8829163e)))) (q (q (q (w 0x36841e082a112d2 0x1f6c404823902ba 0xf7402087230eb6 0x3944a383a10ffe) (w 0x108602087230546 0xc4c57984bf18cd 0x169c3d4446b87ba 0x36844b482e705d2)) (q (w 0x2ec3ad815d0542 0x10845be846b01e6 0x1c8c15187ff0fba 0x1f6c13d80270082) (w 0x13cc5c3447f9012 0x2862261cdb31b6e 0x24844ac83cd074e 0xe9e1ee86890d1a))) (q (q (w 0xe941d78a450799 0x1a8426383a7193a 0x73c3d443a787ba 0x3684261882905d2) (w 0x25a41ee80f30176 0x11ac3ad8239074e 0x1ffc41087dd16fa 0x15a402087230546)) (q (w 0x1f6c13d856f004e 0x10dc23f815d1012 0x10439187ff0842 0x20841ee83c11042) (w 0x1ffc02087230502 0x14a40698c6e81e7 0x251c410822b0992 0x3cc38188c70156))))))) (q (q (q (q (q (q (w 0x9c18982a30ffe 0x1c8c13d80e51ab2 0x16d424540d38082 0x1ffc41483df01e7) (w 0x3940c388370d12 0x91a0aec0410e46 0x13fc24d8d5f1cb2 0x2c9464882011ca2)) (q (w 0x35dc0ae870304a6 0x9ec6ac80270992 0x26dc1ab83ea82bb 0x5741f541cf8702) (w 0x1dba129c0d30f7e 0x195430486630cbe 0x12342368465086e 0x14bc1e783cd193a))) (q (q (w 0x20dc4ac866b0d12 0x1062140c1870bfe 0x1ffa1d3c18f1c1a 0x12fc12983a10502) (w 0x20241e98381039e 0x1c8c072856f0fb6 0x9c0ae88210082 0x73e41480d30f7e)) (q (w 0x94e5068bf916cd 0x10412982090651 0x1efc381824d004e 0x9c1d387fe804f) (w 0x5744108829039e 0x9e38180d30f7e 0x10643ff84930e85 0x1efc0ae8821031e)))) (q (q (q (w 0x136c41741cf81a6 0x16ec11884c71432 0x23bc05d423192a2 0x197c1af80230462) (w 0x1964304869f0d5e 0x12341d28433086e 0x1a241e783cd193a 0x17fc41b89590cd6)) (q (w 0x73c23e87ff1096 0x1f6c40480270b2a 0x1c8c07285690ade 0x1efc0ae88210082) (w 0xf02013c70301a6 0x9c21787ff07ba 0x57441080410e46 0x24a013c0d30f7e))) (q (q (w 0x197c1af8001003a 0xe9432d86090bbe 0x32740ad8433086e 0x20243ff8193091a) (w 0xf8404887230fb6 0x124c4768742839f 0x15bc3ff81cf193a 0xf3441b86890bc2)) (q (w 0x61c2ff866b079e 0xf84020872301ca 0x1efc0ae8821004e 0x10744a841cf81a6) (w 0x73c3bb823708f2 0x17fc33583cf06b6 0x9c04883e1030e 0x34c3df815d1042))))) (q (q (q (q (w 0x1c8c13d80e51ab2 0x20e45cb40278082 0x2ea069c8810083 0xc6414d822b1916) (w 0xf3a0aec31b1b3e 0x23d442f41cf9c76 0x233c11a87be8463 0x94e3ff80270f22)) (q (w 0x652140c3890b25 0x19c21d3c0a900fa 0xebc28c43c187fe 0xf8c34486b50916) (w 0xf8e0218722875f 0x170a1ffc8270872 0x202418e82ab055e 0x4dc51744198eb6))) (q (q (w 0x61410b87430f52 0x20dc4278c051102 0xf54231848a883b 0x1a2420c865b0843) (w 0x1c8c3f8841d0c8a 0x84446787bf0086 0x9c3c887db1012 0xebc42d44198ffe)) (q (w 0x251c41b82ab055e 0x331405d43af830e 0x1ffc0138791119e 0x9c3c882b90826) (w 0x233c05d87dd15ce 0x9c3c882b90ffe 0x340220ec7bf0a22 0x6f4678849b0482)))) (q (q (q (w 0x2ec288841d1222 0x9c3c887bf119e 0x11940d9441d8ffe 0x794414881b0f52) (w 0x88c3f8808d03d2 0x20841248911037a 0x1e4446780bb083a 0x6ce3df87ff004e)) (q (w 0x208412481fd16d9 0x1ffc46780bb083a 0x9c3c887bf0366 0x29fc222819288d7) (w 0x1a2c479859d0a96 0x124c1e9809d0916 0x2c5410587430a4e 0x20a4173846b044a))) (q (q (w 0xae46bb8b6d0656 0x107441082490366 0x1e443df88cf0176 0x37120d9c7ff004e) (w 0x2247298355087a 0x107614a8011149e 0x1f7466081af1035 0x9a40d7c0270f22)) (q (w 0x126414a841d15ba 0x1e4464582250376 0x5d220ec7dd004e 0x124c2c8874319ea) (w 0x1234245842f08be 0x17434488c70332 0x5c56e883717b2 0x37c07a80f7030e)))))) (q (q (q (q (q (w 0x6cc18987ff083a 0x1e4411281bb0fba 0x378c414441d804e 0x16140bd85b10e86) (w 0x30c12a8dc5106a 0x5c6948a4f0196 0x2cfc29385250f52 0x7940ff81fd03ce)) (q (w 0x322c0dd841d0402 0x10763ee80270f22 0x33a4235c0f70d75 0x10741138cc7052e) (w 0x123220ec0270f22 0x178434480970216 0x17fc41b823b0156 0x2140c38703118e))) (q (q (w 0x1fc2055c1b30ffe 0x2ac475410b8296 0x1c8c07c80f70d76 0x37c013879101ea) (w 0xfaa055c41d1042 0x9a414a4479876a 0x4401387910156 0x12640d7447d929e)) (q (w 0x11f4032806304d2 0x1f7464582950022 0x6be01387910156 0x220423ec92d1611) (w 0x1fc440d847f8726 0x1ffc1108bef0987 0x1ea420e88210932 0x6ec0d780171a82)))) (q (q (q (w 0x1e4464580ab052e 0x15d226dc7dd004e 0x104c2d787f108be 0x1ea441087ff07ba) (w 0x266410081e91036 0x5c6a084db044a 0xa5c0dd841d035e 0x1e443ee8c8b0156)) (q (w 0x3e423540ab804e 0xf74429848c835f 0x10cc21b83ae883b 0x1d6c3ed8809083a) (w 0x1ffc0d980ab0456 0x1e4406f80f50e46 0x91441043af804e 0x12321d7c0ab075e))) (q (q (w 0x914055446b918e 0x544158881a89b7 0x9a42098ba7130e 0x136c24c82950022) (w 0x9c3c883af1826 0x4c41408b0c8563 0x5ec0cc8829088a 0x1ea449f81731732)) (q (w 0x5c6a080cb0186 0xf94523831b0562 0x90c10182050e06 0xa540dd84db1042) (w 0x2ac11583af052e 0x6cc18987ff0fba 0x2202055c0270f22 0xd6c3f883dd125e))))) (q (q (q (q (w 0x1ffc3ee8b7d085a 0xa341458b7f0f52 0x5ce01387910156 0x149459f858b1b89) (w 0xa0612285091922 0xc6432288551635 0x5cc4a98743127e 0x32c06182811042)) (q (w 0xa34145826916fe 0x2ac14d81b304aa 0x5ce3d480270f22 0x9c3c881af0531) (w 0xac612286388503 0xe341c984e51035 0x1fc422f83dd062e 0x12643d487ff0b5e))) (q (q (w 0x1e440de82b11042 0x130a1d7c7dd004e 0x1ea43ff83af0a06 0xac63ee82b11042) (w 0xebe38183e5195d 0x5ce0b982b10501 0x1fc40a58ca51035 0x6f424c8bef0926)) (q (w 0xc3c3a181fd0f52 0xb9c18c86451186 0xa6c013879102e6 0x88c0d987ff0156) (w 0x5ce0b9820303fa 0x1c0a140ccaf0639 0x8ac11d8225010e 0x1aec41083dd0502)))) (q (q (q (w 0xc141708d5718be 0xa6c3ee817303ca 0x5ce0d987ff0156 0x2c3ee83051205) (w 0xac601387910156 0xf74140822b15b9 0xa6c3ee8c5f1042 0x79c00881b30ffe)) (q (w 0x1d0a140c0ab02e6 0x231c0cc893101da 0xc4c3ff808500ba 0x1e4405582bb0366) (w 0x2082249c011004e 0x914121831d075e 0x1ffc055829b0456 0x124c3f843af8366))) (q (q (w 0xa041d781e7044a 0x20dc571428182e6 0xc3c18c87430c8a 0xac43d4828105ce) (w 0x6cc055829b02e6 0xa0604888c682e7 0x1ffc1408e670e05 0x3cc3ff428183ce)) (q (w 0x3ce14081731052 0x1934140cdd70639 0x6cc14d80f30d26 0x3b2079c0ab03ce) (w 0x278c18c874305ce 0x10dc6e442b18366 0x123424580e101c6 0x192c41b88bb030e)))))))) (q (q (q (q (w 0x66446382b10c8a 0x3cc042806300ba 0x1f6c404801100a2 0x1c8c14d83130eb6) (w 0x9c3c880ab0576 0x5cc41481b30ffe 0x3ce07085c080bb 0x61c02b84371b6e)) (q (w 0xf34246848b030a 0x202400c8087118e 0x20dc3ff875b0fb6 0x192c45d86451242) (w 0x36dc02b85c08563 0x9e21d7c48b079a 0xf741ea88211596 0x10dc1d783d3090a))) (q (q (w 0x15cc3ad87db1012 0x1e4405582bb0e46 0x5cc41487ff004e 0x124e2da848884f3) (w 0x6140c380e304f2 0x248441b87ff0486 0x22ec32388f30c8a 0xac435d80b10c96)) (q (w 0xaec39181731052 0x17401387910156 0xaec39182b10112 0x20a401387910156) (w 0xb6a058c05d02e6 0xbc111427984ba 0xb9c0f282790d76 0xc6411587430f52)))) (q (q (q (w 0x2c418e89e3172e 0x9c3c880ab0536 0x1740b988290366 0x1ffc2da8c9c80bb) (w 0x192c45d81731052 0xa6c5f388210502 0x17602e81b30156 0x191442a810b05a1)) (q (w 0x7943d482ed172e 0x5cc414805d03b2 0x1760d980ab0536 0x1c8c055c2b3128d) (w 0x6cc60980df01ea 0x6f4111822b104e 0x9c3c8805d1222 0x6cc06f89468163))) (q (q (w 0x192c2bd8afe8217 0x1c0c1f2831d15e6 0xa6c12282431042 0x1ffc111822b0162) (w 0x24440de88270366 0x2c6013879100ba 0x5ce0bd8b0d1051 0x32c5a1893f05da)) (q (w 0x2dd424d82cd0186 0x7a40ff81fd0f52 0x7640d987dd03ca 0x6f414c82550162) (w 0x9c3c8805d1222 0x140c64510aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990877),(3,297137347494770285183347638311),(4,14794586003383372562438),(19,16241279031),(30,100611824025647),(32,1292601816894627896),(33,1425561),(36,9150666008039900520529),(44,37783212016547850265255962),(45,12987624852550708895836),(46,136905439436914),(54,129758144512204),(56,8855085730907570954278),(69,11678122127),(70,139104463233217),(73,673520382352982390459341029384),(79,7158160957199395111050),(81,8633941003392607019072),(82,53198639705774138227523718),(85,544971292261163030),(88,133052652404850),(90,571983612963129057768741756954),(91,102816082608267),(92,3579082731499056349243),(93,1425454),(96,126456052187152),(100,116009685147786),(105,562999985562935352),(108,136355549462640),(115,1035913683383664737),(116,1053944577855815738),(118,56825417187140972361957516),(120,1135009371148402746),(121,123615100178949695544049670),(130,15975281232182994214929),(133,1089954130602426416),(140,3547162),(142,481935743771099216),(149,19194658972),(156,114859759342606277121900597),(166,1825580289944514897476308764278790),(170,12483526811),(171,134156727820466),(174,96722588838731328396992572),(175,126456052252696),(178,9335174030110903369933),(180,1134986277444886544),(181,1080992563899531360),(182,96721223748140282277273656),(183,62871116281940435107168392),(184,1094501715594895495),(185,40213203834791996038645662116479991922),(192,436899746758737942),(196,62128917282890),(205,29058883643),(207,1116992773615738907),(208,114905475416134),(213,1819509228529057826),(215,1089971725272170610),(216,255045873673483133110011969546),(217,16241279040),(219,1558304301452582941),(220,10847144912192706764806),(229,4464621031976145264728),(231,1504329834394075216),(232,1621361843598065703),(237,136351656935452),(239,16376553667),(240,94911671576630870917136430),(241,1342130966965346314),(265,990894732896010267),(266,684613669854126137),(279,75263602219314245438480520),(280,86747179741256303241551898),(291,869298093920878737),(297,1089933789570146351),(300,869292045667369112),(301,11289920813158069854226),(307,7121289990348781879448),(309,104581381609606656260014171),(310,247723820847513625),(311,139103993028765),(312,36272091640008663909163026),(314,106114617491598),(316,6936818045461833425043),(318,2957581),(319,1288155947734974555),(320,1445788533038170226),(336,123314123386405014953541657),(338,9150666053125582061627),(340,9150449851754151936057),(342,623997043402050974995499638963),(356,104580717175522187203534930),(357,548890),(367,1360149214235320362),(369,74961223181460147881050262),(375,13023883234188380749871),(376,126039482375448200147861563),(390,7121271974850895151250),(395,3579082731498519478331),(399,157247075729532),(400,69520097636375296456654895),(403,12987642871347265273953),(417,8966158056895988457536),(421,14794739153262386675778),(423,72544182955734515415998493),(430,86749393237972751969910843),(431,1468229558448218118),(434,126457260597382),(442,9335115465721481019580),(445,126456052285468),(448,1135044011537080521),(450,1080969473349263407),(460,12175328519691929477130),(462,282281160255261593010564563010),(463,15705137290),(465,1121528813870317752),(467,515041091276038773616806051976),(469,517249969260297448407461202620828797698114),(471,3925385792954811961981697960010489306407911430),(472,126456924520550),(473,1585405617769291856),(476,129207784546474),(478,136352328261806),(480,34458075608697675058839570),(481,4612095886679368613917),(482,9187564032779745771713),(485,555396320233986056471815510634630354583562),(497,133052584837144),(499,481938492617351185),(503,16107839632),(504,14295900304),(506,11142878382632477261871),(509,133055135768722),(511,9150675027334924083289),(514,8560262142083443318919),(515,436899197539819542),(517,1035927981665935530),(520,1288131758479073302),(521,9298280542513844240568),(523,2973983),(524,8928737588217263816751),(526,62128917250070),(528,193520556793933),(538,4612231007314788229149),(541,16644882528),(545,119310703411353),(548,9298275989428407902297),(553,2974049),(555,29319845736436971480891418),(565,12987597778173836402776),(567,123314123386407213708361757),(569,106115221397649),(571,37480131907821365445066780),(572,131955422748872),(574,157787502682186),(575,508965588275257403),(576,9334921798841399476370),(577,4169432588351825109009),(584,194620672491619),(585,12987597767728475938904),(587,1094478076094898330),(588,16242229475),(589,16242262243),(590,136355549855856),(597,14020088509750529499165),(608,4169446099150908645405),(610,9150422813660022513722),(611,13282196222757367775272),(613,76171514204273961841918163),(618,1117025214175772872),(632,75264635376620353927921814),(634,136351925583930),(635,37480722275694266527842370),(636,1639378441600868433),(651,9335115454173991379099),(654,15906709713),(657,19193921595),(661,12323506033797920153670),(663,13577366650333239771233),(678,134156727574675),(679,1022419930287661190),(680,86749614864629408065093692),(681,13724936103172250435636),(686,1117027414004564156),(687,1053968768856449099),(696,1837534626316075062),(700,4612231007314788229180),(702,103366643802266),(703,4464621025927287545903),(704,8215316761691995404733564278341698),(705,86744892178375570572714032),(720,8458074324795364698291946002014234),(722,72539681625894416395173928),(729,14351864145614343323654),(730,1089939836951601245),(731,1044962120432017454),(732,297135835857880420980431011864),(733,25841342136342),(734,117269494144196338226946082),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665910306),(738,3449143),(739,34156139369260887371612207),(740,4169428081452119449617),(741,3547451),(744,15571148995),(746,1769969632627982370),(747,157242780770474),(748,9150620974240502358075),(750,3318029),(751,3350797),(752,3481873),(753,8117436688325892325524),(754,3547409),(755,3350805),(756,1135035756072149085),(758,3449113),(759,3547417),(760,129758144512189),(761,1094498968359362743),(762,1099011914909302966),(763,3547421),(764,1292601820317581404),(768,157783140196390),(769,127008761045127),(770,1787984031137464354),(771,1053947872095502395),(772,14499591248083033849922),(773,2434171433598455644908287993331766),(774,1819520227806593078),(775,846779546028261515),(776,3186983),(777,508956790638469137),(778,3186987),(779,262473513392659556898819031050),(781,3350827),(782,1364693503376367672),(784,3481903),(786,4169432579003291918374),(788,3350833),(789,37783101309056862776950875),(791,103366643605651),(792,157786428899408),(794,173179591688272),(795,58830046847002),(799,307039355139028688265290203164),(800,3350845),(801,15705358563),(806,3547457),(807,3187043),(808,129206173786266),(809,3187015),(812,14942313105852063088706),(813,15052993570294320398402),(814,1094490720478617766),(819,3023183),(821,3481935),(822,3514703),(825,76171182126824894981734459),(826,124804368777350),(827,616566985867709923647262564412),(828,1139543212648169617),(829,1099011915446534354),(830,1121528814205984976),(832,1040428282691068039),(834,9298095841595022508138),(835,80273610948643),(839,508966138500882524),(840,8929066404873044705419),(842,80273610948709),(843,62871706699349633019265160),(849,138550948364315),(851,32342381650910975959195695),(854,139104530219221),(857,1035908187906162790),(859,136901480038553),(861,1089951383434608754),(864,3416435),(866,297140974714950986839901093940),(867,102266796662923),(868,1080944184179867760),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,8117436673482283974795),(873,1090000867430719627),(876,131947905630289),(877,1878034033922162714),(878,571966081251154743316080975932),(885,190772851515484),(890,4612203982417885093917),(893,106115422896282),(902,106115422945456),(917,8966153550553824026798),(921,601709891823448838970495361158),(934,102266997989527),(939,37783101309053563839152154),(945,12953297041),(948,940939013525403965817992208413),(950,136354878406714),(952,73449401725068867697614982),(953,132506923434129),(954,869298093920854161),(956,36271648864101102147403810),(957,9335174018564219273410),(1010,1134987379708313724),(1046,783705507583754289),(1048,56826413437437686773571754),(1049,1504264404458881094),(1050,121510599205058),(1051,3383583),(1052,2629919),(1053,292766964819116057),(1054,1117019161626460249),(1055,4612122915974116999197),(1056,157784281153584),(1057,1117024659184681049),(1058,157236270161942),(1059,96725208226832054089023535),(1060,157784281120816),(1061,19193585689),(1063,3383599),(1064,157786428866640),(1066,3383611),(1067,1711502556964552764),(1068,8855473062466563088465),(1070,3947895998738931777583),(1071,129361814882671981649944602),(1072,119311240405195),(1073,1508768004556062768),(1074,584374197285134641396436189324),(1075,133605830647955),(1076,3547423),(1077,1058448728514674830),(1078,136354878455872),(1079,837748701635239952),(1080,828762948495417479),(1081,126039482375448200147902523),(1082,1117012018358452376),(1083,1441214007528063023),(1084,1080949679992873053),(1085,124806851911818),(1086,132506721984672),(1087,8965991418767879520390),(1088,19193880635),(1090,16644882614),(1091,1360145915297792047),(1092,8965991420966902775942),(1093,129207850967130),(1094,16242229369),(1096,109962371203209),(1097,136349106462736),(1098,126457864577158),(1099,132506990739631),(1100,1062978716488294539),(1101,132506923163787),(1102,26391433527322),(1104,132505983885488),(1105,4611978784842518511658),(1106,725165861937872960),(1107,9335137998014409965762),(1108,1044962122311065775),(1109,559606930624056423382736355374),(1110,136904768422041),(1112,1139543212648317130),(1113,35738154827798),(1114,29058883613),(1115,1288161447038353520),(1116,72542633375177582339096624),(1117,3514721),(1119,176478126571600),(1121,3383643),(1122,34458333921665899053891631),(1123,1089950282312065105),(1124,3416379),(1125,2580767),(1126,80273610948698),(1127,106115153797167),(1128,1080992561818869856),(1129,864771402066083904),(1130,80273610948704),(1131,837749804301860922),(1132,106115557163168),(1133,12953518240),(1134,139102986444960),(1135,1040432131049119914),(1136,3579082729848245289008),(1137,508942495779250214),(1138,8486326530506415587462),(1139,819735405792378934),(1140,3547439),(1142,106114617442461),(1143,139101174358176),(1144,1040432131183337622),(1145,3416445),(1146,3514655),(1147,136905573728409),(1148,115462009700441),(1149,977381181140508729),(1150,9298276008122253246514),(1151,15938549891768062181424),(1152,14315123807345938333762),(1153,58639839069356077190865030),(1154,1139547611231617208),(1155,106115422945458),(1156,103366643826827),(1157,9298212957725321977899),(1158,1058448728581857446),(1160,16644980966),(1161,136355683762240),(1162,136352328237120),(1164,16644489312),(1165,1139547611231699122),(1166,1094504467595583658),(1167,292766964349526054),(1168,3383631),(1169,2892111),(1170,8855301925677031571482),(1172,3416411),(1173,9298280537558256320614),(1174,2744607),(1176,53332421509149),(1177,183624952004625),(1178,76171514204273412018806967),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1182,13577884561541406924890),(1183,8929061886975671803965),(1184,14832705692),(1185,9298212941231439749181),(1186,15503745190),(1187,35737886392342),(1189,134156727894233),(1190,10469769243),(1191,842269899086741643),(1192,26391433494550),(1193,1139523416203935892),(1194,1117025214578606256),(1195,176474837868586),(1196,3481969),(1198,16912711773),(1199,15772238013),(1200,3383659),(1201,94905289007684416478355482),(1202,1441187618644942865),(1203,292764765326270502),(1204,123616834470152191827386402),(1206,842273746773524627),(1207,4612208486566060326968),(1208,1035927975893524519),(1209,2398346977999235465242),(1210,950360687183601812),(1211,247607957051741242705001398278),(1212,50583642456090),(1214,1445688469694529562),(1215,131956831314032),(1216,102815746965565),(1217,19194404886),(1218,133057014972528),(1219,129207784136843),(1220,508965588275257432),(1221,129207784038539),(1222,1035908187906162809),(1223,1139543212648317098),(1224,126456320434234),(1226,102265051127866),(1227,3481963),(1228,12685009038),(1229,109416420453971355838570524),(1230,3416427),(1232,8966140039754874667146),(1234,1139544860908855483),(1235,1080959577744744497),(1236,138555110088899),(1238,1135039063197065312),(1241,102258473934875),(1243,9298280542513307254996),(1245,102265050841115),(1246,9187577558973267247304),(1247,684627416971264024),(1248,136349643333656),(1249,22415990864),(1251,1094477526070509718),(1252,1094477526070542490),(1253,106115422830746),(1254,111233498870042888373927984),(1256,139103993299101),(1258,106664910053514),(1259,124807925784691),(1260,414381199000559638),(1261,247615514018863101733507317766),(1262,1085497268072161446),(1263,1099011915513651410),(1264,16980541660),(1265,1441220604597829661),(1266,1441187618846343197),(1267,2343067),(1269,13356005721448725102666),(1270,13355909257),(1271,1121528813870252208),(1272,8966176090540045443096),(1273,8855491099955487432747),(1275,1558304301117038621),(1276,16175136976),(1277,133605831155925),(1278,126457193283751),(1279,601696894284350887331099623488),(1280,8523269556600267137170),(1281,8892375597952794116272),(1282,53332220182554),(1283,53332219740177),(1284,157234122432534),(1285,13691871370),(1286,62871522110311706454532236),(1288,74962256307204768249110587),(1292,1657386792527921249),(1293,193528073035868),(1294,911199133549191299056666550380),(1295,9298276039463033012434),(1296,226513421869148),(1297,193522167455817),(1298,8929260061856649109678),(1299,157240632238102),(1301,15772434634),(1302,1558296054712582203),(1304,126454038683672),(1305,9187577559523492823249),(1306,1589839395724034140),(1307,114856808354456190638047292),(1308,1121502422705299616),(1309,136355147202666),(1310,1085497268139327633),(1312,616566985867709923647262564411),(1313,238050374803478),(1316,13577312604388260847663),(1318,1035929081647349934),(1319,116010826260627),(1321,37783212016548400826384464),(1322,13356005721448725102683),(1323,9150666051479267770566),(1324,4612208489316584456252),(1325,1121530463808970968),(1326,75264229494205337832972438),(1327,1139547611231781084),(1329,129758143275051),(1330,106115154460825),(1331,138553901154425),(1333,16644882522),(1336,132506990543019),(1337,3579078226249758760989),(1338,53332488568849),(1340,53332220182598),(1341,1589803657770450970),(1342,5369282586),(1344,116560246309013),(1346,599232500034115663481835536518),(1348,12550815898),(1349,106114617417881),(1352,101167351906343),(1355,133605831123122),(1356,5369315354),(1357,4966629402),(1358,1292583126337929242),(1359,136905506963669),(1360,73450730061794905893175443),(1361,9187573055923462799573),(1362,106115489947808),(1363,1441218405574606873),(1364,1558314197728321565),(1367,9298276039462093471922),(1368,7158178974346951868550),(1369,1032515441575152628765896966170),(1372,62127373238289),(1373,136905372786896),(1374,4612208489316651565116),(1375,1139540462862344379),(1376,9150666051479267631279),(1377,1878069771875614780),(1380,1292601820317450300),(1382,6604497364079528575018),(1383,1630397080533745738),(1384,1058449279075877039),(1387,111233498888057286883606625),(1388,7708093149182888012823166202634266),(1389,132506990280785),(1390,7158129430352400441490),(1391,1040432681274704047),(1393,19193618461),(1396,133055471313042),(1397,9150666051479267909830),(1398,132506923630737),(1399,136903694131257),(1400,114857140314784724117061689),(1401,4169432579004432842800),(1403,1558314196654506013),(1405,66498742345056558871937164),(1406,1116978479696125980),(1408,139104060407965),(1409,508963939007823920),(1410,139104395854013),(1411,194070983696464),(1412,183626025934922),(1413,8633941003392942563392),(1414,1139532215182966941),(1415,106115490054319),(1418,106115221545117),(1419,70728875746898563090309179),(1420,1032515441575152628214060523546),(1422,139104060407985),(1423,16980222109),(1425,508966138500882520),(1428,8117414157133615939729),(1430,9335151506611986882726),(1431,14020088509751939129436),(1432,132506655146185),(1433,1414199006430904349),(1434,136904701657289),(1436,8375646064964713889943),(1437,133606435250378),(1440,227056332529744),(1441,127008761258150),(1442,53332220182602),(1443,127008761110663),(1446,1139516821147566234),(1449,846779546028187787),(1450,1058449279075721355),(1452,71333486338788292274503738),(1454,139103993028762),(1457,1094477526137757862),(1458,819746951604134034),(1461,508966136890081328),(1462,1121502422705299632),(1464,1044962122311057582),(1465,1139544862318362829),(1466,8929061901822569136274),(1467,136905573728345),(1468,227056735232074),(1469,9187564032779745771696),(1470,136903761952962),(1471,8929174493463661822102),(1474,76171514204273961841959128),(1477,12322934006826255736902),(1478,132506990739645),(1480,139103993299146),(1481,1121523865061171353),(1483,1441220604597854264),(1484,1441220604597854256),(1485,139103993299131),(1486,69520134534379144305860742),(1487,1089974476467519658),(1488,139100771664026),(1490,102816619479187),(1491,139100771532939),(1492,6899884008967802060847),(1493,202867479421002),(1494,58639839069354975732777094),(1495,138554908754137),(1496,134156727787698),(1497,4169432588351825379376),(1498,136355549880537),(1500,58639839069354977142194310),(1501,9150620991290852327578),(1502,1116992773347090489),(1504,37782510941179012280967216),(1505,1094503917571096746),(1506,37783101309046965024546833),(1507,4464548965583463874585),(1508,534848131166699065170480726152),(1509,15089733922307694616582),(1510,3568289393054962089273142158938163622671933474),(1511,14020966716625669070901),(1513,14942272563556993163270),(1514,1441187618846318617),(1515,122105197422654854925770786),(1517,100067437764751),(1518,15436030042),(1521,1058449279075868826),(1522,72846377854976078946623630),(1523,132502896590990),(1524,11745411214),(1526,3579082731499056414794),(1527,129207784259722),(1529,1094478076094660755),(1530,62871485144761566481203340),(1531,8117414157133615882380),(1533,16980345009),(1536,990879889489084564),(1537,102816082608270),(1538,19193880605),(1539,6862891425685662310458),(1540,166037463367727),(1541,1121528813869793431),(1542,114912589840528),(1543,58639839069350577686372486),(1544,8966135548799832473746),(1545,1040432681274695830),(1546,132506721845419),(1547,8523413684433464967302),(1549,106114617294987),(1550,133605830877331),(1552,9150449852304847995030),(1553,132504104689848),(1554,599232499111764944048062873743),(1555,127008760782983),(1556,10470252679),(1557,128108541304966),(1558,1121528813870399654),(1559,1117024664487215299),(1560,13577312604388730609711),(1561,1053925882802397207),(1564,126456723587136),(1565,15436529760),(1566,1657386792259026961),(1567,131956831862896),(1568,62128917250122),(1569,96218407903275),(1570,1585335794821431325),(1571,292764765796040729),(1572,132506923581610),(1573,15772434619),(1575,138553901629564),(1576,1058470169796755610),(1577,111230030661435568656228406),(1579,7158183480145401471146),(1580,873801694353686703),(1581,4612194984014522171440),(1582,1139547061408850107),(1584,1135043461848514738),(1585,105560297529408),(1586,1116998273120755879),(1587,9187523502581048852632),(1588,1139543759182545066),(1589,139103993348283),(1590,139103993348271),(1592,1116976276981891161),(1593,4868362679073686009366039065919628),(1594,133603750527158),(1595,96723363809133160428929071),(1596,1504261105521393734),(1597,183625623232592),(1598,1053939631328673808),(1599,100617260753031),(1600,138548934877277),(1602,1058470169796796554),(1603,1040455770549117063),(1604,96768768532615),(1605,8523269561548874842287),(1606,7158165463547868733606),(1607,9298276005923229507643),(1608,1121528814205984944),(1610,132506923581615),(1611,12766281934764289785882),(1613,15906234534),(1614,193521630584924),(1615,134705611301043),(1616,126456320933946),(1617,1139516821147680944),(1618,1558304301117038618),(1619,1085484072456175761),(1620,131957033476281),(1621,1032518163946133919180303859738),(1624,133605830836371),(1625,111612913737874),(1626,1121528811319943351),(1627,9335151509361906958493),(1628,1121502422369714342),(1629,134704335896755),(1630,1135035757280059467),(1631,9039854957905986379926),(1632,129207784399002),(1633,1085481871218172070),(1634,139101174431919),(1635,96768768655499),(1636,1089973376754573478),(1637,1080963972637270070),(1639,193521630584920),(1640,73146875099735434166681735),(1641,4612208486566060294173),(1642,6309507128873169551496),(1643,128106460790951),(1645,1134986279256858705),(1646,136355146809450),(1647,130303940485286),(1648,13356005721448725102634),(1649,14027415690),(1651,74962293209700666021634215),(1652,101167351849095),(1653,75264635363083714307678375),(1654,75264635363083714307678358),(1655,7158129430351393734795),(1656,1117024664487215270),(1659,1121530463808970936),(1660,79172421288017),(1661,1558304301049856026),(1662,1630361895557619754),(1663,85772310077578),(1664,129204428857510),(1665,128103306305670),(1666,15436529754),(1667,101167352135833),(1671,139104127246514),(1672,106115422945455),(1675,1116978477884440669),(1676,914334090999971996),(1677,500184299868763656465291255862),(1678,3948017612971301068825),(1679,123615100178949695544115210),(1680,102815746990234),(1681,8670811983992216232071),(1682,1094478076094898346),(1683,869298093987963025),(1686,18777373889419200718953653516160606242),(1687,9187582046078072463510),(1688,1139547061408858300),(1689,128658296979562),(1692,136903225057464),(1693,9298262511619103187123),(1694,102816284008587),(1697,6899911046516069187731),(1699,129207784317098),(1700,1040432681274720431),(1703,1135044011537268920),(1709,10469466139),(1710,19194413115),(1711,9187564043226314096814),(1712,139104395731128),(1713,8633778821027248619567),(1714,1139547611231748280),(1715,7181434955),(1716,133056612319338),(1717,481935743770910742),(1720,69520392784293677801554054),(1723,139104932995265),(1724,15436529779),(1725,37782879880570133010571293),(1726,12214755424),(1727,940906974040006873023993561147),(1728,16644980918),(1729,16643940448),(1730,16644980832),(1733,3948040131521341489211),(1734,12323478983612450865206),(1735,409860004905345066),(1736,16241336416),(1738,157242377322521),(1739,481935191867523119),(1740,62128917282838),(1741,13087752347),(1742,103915594268838),(1743,1441214007528095791),(1744,1441187618913443865),(1747,1099011913835569335),(1749,5755947159778633310237),(1750,130307631538351),(1751,1067467471634702478),(1753,123617277192009961460531234),(1754,1630397080600928330),(1755,123315045737123898500644930),(1756,43525277514718128751730735),(1757,138553901154359),(1758,837770698042949747),(1760,37783101309056310873382959),(1761,842261101785858196),(1762,8486475166888049926291),(1763,12987070839973862924305),(1765,1837524727892598790),(1766,252561531298705554139634548742),(1767,14351864159359312551942),(1768,896322988273688714),(1769,1121528813869990059),(1772,562985691307548698),(1773,10035389077813222014983),(1774,53332488175633),(1777,68723436568605),(1778,3579082725450198745136),(1781,58830046847005),(1784,12765583798204147130397),(1785,9335174030111171993776),(1786,1139547611231649980),(1790,8892326058356624605360),(1792,14020088509750865256508),(1793,9335137999113586016450),(1794,199567870754904),(1795,166038134448166),(1797,1139543212648169648),(1799,157783140196394),(1803,129758144315567),(1804,15772238001),(1806,11585037196439035723823),(1810,1085494517279621265),(1814,12483518599),(1816,134702188167317),(1817,1062946280492335165),(1818,1135043453593067613),(1820,102815746990219),(1823,9150639005139001606187),(1824,15906332826),(1825,710651031360953757292124667930),(1827,2629658),(1829,1094503917571121322),(1830,129206375235754),(1831,12550643851),(1832,136905372786877),(1833,1121528812595069073),(1834,129206375235771),(1835,292766964282212369),(1837,9187527987483609186358),(1838,131951059804241),(1840,106115422945434),(1841,995398333932773533),(1844,102816082436238),(1846,792729753094332555),(1849,58830382391325),(1850,139100771729547),(1854,8486475166888049688710),(1858,16617195810013112862227187352484405254),(1861,139104395952315),(1864,4169450602750603173935),(1865,58829979566106),(1866,9298239962829606625341),(1869,131951865233435),(1870,4169401060404111015983),(1873,16644489306),(1874,1135043457753817181),(1875,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c0658b4302e5 0x2dd449f849b172e 0x7940f481ff0f52 0x1f74140831905ce) (w 0xa6414d80b10366 0x17448881bd052e 0x2aa058c0270f22 0x3d466387230456)) (q (w 0x6f405880df035e 0x1e4402e8911104e 0x61a02ec1b3004e 0xb1466440ab9c1e) (w 0x32440d780f503d6 0xc4c01387910402 0xf4c1e740b18366 0x2c60fd80b082e7))) (q (q (w 0x12b410081730a4d 0x94c41080b11026 0x17fc310866b042e 0x1743bb81870b76) (w 0x2c60fd81d901be 0x1ddc05881ad0b75 0x2c60ec80df00ba 0x1ffc21b84330831)) (q (w 0x182a0b9c05d0eee 0x10e421b82818866 0xf34246848b074a 0xa0621c82808563) (w 0x43e087827717ad 0x18341598aa70216 0x1743bb81b30eb6 0xa0432285fd0bda)))) (q (q (q (w 0x1a2415883d907aa 0x61c2ff866b106e 0x3d439184a501be 0x1f6c01387ff0f22) (w 0x11843f842db9012 0x122416d8659074b 0xac41ec83d50502 0x1ffc3ed8809094a)) (q (w 0x9c3c880f50e46 0x20dc34485ff0cd6 0x1222140c0df030e 0x61c41b8689074a) (w 0x6aa158c7ff01be 0xc6216dc2ab055e 0x202416d810b021e 0x1743bb81b30eb6))) (q (q (w 0x9c3c880f50e46 0x20dc32285fd0bda 0x1962085c0df030e 0xea4158810b07b2) (w 0x1f6c404848d0912 0x61c41b86890ffe 0x36dc2ce410b81be 0xe841ac855b1052)) (q (w 0x170c32c84cf0a96 0xb6c18a85930b22 0x20243ee829b0556 0x17ec479875b0fb6) (w 0x10dc21780df030e 0x6cc11687ff0866 0x42c0b982531042 0x9c3c880f50e46))))) (q (q (q (q (w 0xa04488805d0eee 0xa061ea87fe821f 0xa0424584630fe1 0x61c41b86890ffe) (w 0x1dc107428181be 0xa846d988290a12 0x43c18c82e70502 0x8ac129822d1042)) (q (w 0x20dc322810b02e6 0x6bc07a8723030e 0x1e443ad87db1012 0x1ddc0d987ff004e) (w 0x2c605880df00ba 0x3d4391817308d5 0x8cc3ff80270f22 0x61c41b86890366))) (q (q (w 0x1743bb80b10e06 0x7344bb40b181be 0x85c0598055003e 0x23a40c381850432) (w 0xc6c085c27310d2 0x1f6c404810f863a 0x1743bb81b30eb6 0x1ffc24686930c9a)) (q (w 0x4441b7803e835f 0x3ac155831904ee 0x242e785bd0bd6 0x2cc01080570b66) (w 0x61c1e783cd030a 0x24840d78233045a 0x1a2432688690bde 0x1f6c404848d0d26)))) (q (q (q (w 0x6cc3ff80270eb6 0x1382004c05d0eee 0xe4c27c84611c0a 0x17040a686b10cb6) (w 0x1fc201fc3d507b2 0x86c00f803f0292 0x382c170881b03b2 0xbdc17a87a91052)) (q (w 0x1d6c3ed880905d2 0x241e985110ffe 0x23a409b81b30456 0x1ddc43481870166) (w 0xf4201fc2e700ba 0x36dc25684891246 0x15c10d863f0372 0x373c2df80550276))) (q (q (w 0x21a40c380b311d2 0xf8a075c6110b86 0x2f5c2de80eb01c6 0x1f6c4048319007e) (w 0x241ec80270eb6 0x61c0d9822d0ffe 0xfe02e877710d2 0x380a075cdb70af1)) (q (w 0x3ac41485271c4a 0x1f6c40487dd111a 0x86a075c1b30ffe 0x38c2df80551522) (w 0x18cc1fe80eb056a 0x2f5c2e185d50cb2 0x1e443ad87db1012 0x8b411580b1004e)))))) (q (q (q (q (q (w 0xa6c059805d0eee 0xf8a075c1b3062a 0xfc07581118556 0x6cc4748869030e) (w 0xf6402e88c707a6 0xfe3ff800907aa 0x3ae02e81110365 0x2c401382970f21)) (q (w 0x11bc03e87428223 0xbc05480eb0b86 0xa6c08881c70052 0x1ffc3ad87db1012) (w 0x6cc02e8777045a 0x2a2075c22b13de 0xa4017813b80fa 0x394a0a6c05d038e))) (q (q (w 0x2a20d7c42d081e 0x6bc1b2802b0062 0x4442c5807d02f6 0xb9c0b08743029a) (w 0x1f7426780eb0632 0x117c09b80b10366 0x8ac294822b13de 0x20a428485268057)) (q (w 0xac4138bcd01d7 0x202401f86930912 0x1ddc0d9875b0fb6 0xf6446383d300ba) (w 0xae11587ff0012 0x22ec07584930ffd 0x241e9802b0c96 0x36cc09c402b8456)))) (q (q (q (w 0x14244148db70b86 0x1d6c3ed880909da 0x8b429381b30ffe 0x12240d9805d0eee) (w 0x1914344822b0ffe 0x6142fd883711e6 0x241ec83d30056 0xe9432d402b8ffe)) (q (w 0x7c02a85c0807f 0x61410c82170166 0x7e41b884f030e 0x1ffc28485b51051) (w 0x20a42da87fe81d7 0x6cc18d82e70b5e 0x7c01f411188be 0x202407581110c8a))) (q (q (w 0x1743bb875b0fb6 0x1ffc00483d507b2 0x42c18e40098056 0x122447086930c9a) (w 0x1f6c404802b0012 0x1ddc0d987ff0eb6 0xe9c056400980ba 0x7c0318e40803f)) (q (w 0x10b40678a850d76 0x1e441b28d0311ca 0x2c40d98313004e 0x206a015c05d0086) (w 0x39043b981370c6e 0x20a423280b1184a 0x343ff87f10a12 0x149c29484cf0056))))) (q (q (q (q (w 0x1743bb82330e06 0x9c3c8822b0366 0xfe004842f1222 0x18dc5ba81371a41) (w 0x36bc40d8891032a 0x1e443b98201003e 0x2c40d98313004e 0xfc3f8805d0086)) (q (w 0x20a4232802b001a 0x14a43f88509099e 0x8ac11987030a4e 0x1743bb81b30ffe) (w 0xae004842f1222 0xac01fc17307c5 0xfa015c00900ba 0x27bc1ff403f80ba))) (q (q (w 0x1743ff803f0456 0x19da015c0090056 0x119441385711b66 0x10c39187f10872) (w 0x1ffc013875b1012 0x1ddc004803f045a 0x9e25281b300ba 0xffc056c55b14b5)) (q (w 0x10bc3ff80271052 0xfc1198703194e 0x6cc02e87770012 0x1d0a013c7dd0056) (w 0x28cc3f88cb71262 0xf4c3ff87dd0ab6 0x38c07089da8163 0x21a44908187079a)))) (q (q (q (w 0x119424586930d12 0x10c39187f1086e 0x9c48880b11052 0x1c0c1f48ca707fa) (w 0xac1e9803f0466 0x20243ee8009085e 0x1ddc0d987ff0eb6 0x13fc648400980ba)) (q (w 0xae0eb8778804f 0x43a01fc1ad12cd 0x23a442340b18c9a 0x1a4c24640eb8c9a) (w 0x1f6c40481730162 0x1ddc12981b30eb6 0x1c8c41087ff07ba 0x2602e80090086))) (q (q (w 0x29e2085c01119dd 0x3464274410f87ba 0x4e623284548223 0x39a20a6c0891331) (w 0x9746a14161810a 0x2dc1458d3c82e7 0x6ce1818278835f 0x14ba01ec03d0f69)) (q (w 0x82405741b992b2 0xedc50541cd8406 0x94e10c80ba845b 0x9e61228c1517cd) (w 0x1742140cd970ff5 0x2ef415442b18992 0xad62848b008553 0xba60a58a9d1101))))))) (q (q (q (q (q (q (w 0x1ffa17ac8cb05a1 0x1ce218ac7f90ad6 0xdbe3da879f13ca 0xe9651384110f39) (w 0x1e1c38c894d1075 0xed403643a78f6a 0x91462c43a989ca 0xf9611a8af287c7)) (q (w 0x1b2a1fec1f302d9 0x3c00987d513ee 0x11602280ae87ff 0xff64b283fd0175) (w 0x104629084b10445 0x3a220cc4650911 0xb9c2be4455932a 0xa0c4c1446b8636))) (q (q (w 0x1934434831d08d6 0xbf41208c568507 0x105c52a446b83ca 0x11be72883e2882f) (w 0x124e11a895710ed 0x130e105820715a1 0xe8a26dc46708b5 0x1dfa270ccf7175e)) (q (w 0x50426d44f398a6 0x13e624a8bee89b7 0x39742b0c3931531 0x34944c2456f9032) (w 0x15d60f281bd0ae3 0xa6c6ec457b860a 0x209409b82d7052a 0x1d0417e87bd0af6)))) (q (q (q (w 0x27244c2457b8606 0x6f40fe857b0b17 0x53c0a886c88af7 0x15d62bd85748b4f) (w 0x15d46ce457b852e 0x18c5dc45b183e2 0x16c400587d90452 0x11aa2d8c57503e2)) (q (w 0x309c49c45b58fb2 0x7944e3849b130a 0x15d42d8825d0d92 0x4dc72383fc8b9b) (w 0x348c6ce8be30e02 0x15ec14d81e50b9a 0x97436485b50f7a 0xa642d885750fb2))) (q (q (w 0x367416e43fd8aea 0xa3c14681e50aeb 0x3e4364428f87fa 0xff61fe857b81ee) (w 0x1f641018c8b1309 0xff4307828f16c6 0x7c4031858a851f 0x162e14781bd07fa)) (q (w 0x80c2c5894f07f9 0x6f41fe81f10ae2 0x28b4397428f851e 0x52c3d343fd8e6e) (w 0x14244aa45718fde 0xdbc175897c8b17 0xdbe39c82c70f6a 0x16c615c88d91471))))) (q (q (q (q (w 0x9040f282fd1061 0x13743e945b59a22 0x222e6c32f0666 0xed434b45cf8ad6) (w 0x11e02381308ba7 0x311a2eac4c5199d 0x26c09745db8546 0x19c671409b8262)) (q (w 0x17be58488028bd7 0x182e11d88410309 0x303a306c8351bf9 0x4c0168c8b0406) (w 0xe1c156461180c6 0x97c6a784d306aa 0x88a1c3c28d055b 0x18441c38633848a))) (q (q (w 0xe1e0f88291051a 0x97c2e789450761 0xec612e80170522 0x236c10385170325) (w 0x145e1828e611946 0x1fba308c385042d 0x54a1a7c741069e 0x18e65cd8b5d161a)) (q (w 0x18f64128ab90e0d 0x1faa1d8c0f90761 0x19262e78d690c6e 0x2e9c2d7813708be) (w 0xec412f8509060a 0x195e0f886328cab 0x97c24d8c2d0ca9 0x229c1d146558522)))) (q (q (q (w 0x13ec27484990736 0x97c32a81f7131e 0x13ee14683b10026 0x122c1d685dd00e5) (w 0x17dc45d81670356 0x1b7c08482af0556 0x2af46698e570dc2 0x1cf423a82f90b3a)) (q (w 0x1d54402871d0ff2 0x3d42e787b9102e 0x152c65a80bb01be 0x1442128e390b22) (w 0x97c27d84e103d6 0xa441d8828d0cae 0x1bf417c8e5680e7 0x4263dc88170e7a))) (q (q (w 0x1ed43fe89ad1861 0x7c4148822882cf 0x2e9c1c343ad8762 0xe1e1d883ad00c6) (w 0x2ea1d6c40d07f5 0x10c06d4387870e 0x5445d3440d82f6 0x173c0738d6889f7)) (q (w 0x18c054816b01cf 0x81c10684cd0712 0x1434100835905c2 0x14742c8855b0026) (w 0x1cc27d84250b26 0x2e6c146825f0762 0x7dc08845dd8b5e 0x206431b87ee8223)))))) (q (q (q (q (q (w 0x1fec31b87e68cab 0x198e32a8b030cbf 0x4dc02f820f0456 0x117c2c984bf05c2) (w 0x10942c885a30222 0xa3403984fb0bba 0xb645d341118762 0x83a088c3b10222)) (q (w 0x105406d44fb83d6 0x19c621584bc8bbb 0xa4412f82ad0936 0xab6088828d00e6) (w 0x25642cc85151049 0x5fc2fd85ff11e6 0x7c2c883850a96 0x38646818425064a))) (q (q (w 0x12fc10880df0086 0x13a4276851d12ba 0xb8409b806300d6 0x353c15681f716aa) (w 0xec4005825f0222 0x4460398387051a 0x5fe41282350f85 0xab657483ad0b21)) (q (w 0x28341c288b30079 0xbf41018209032a 0x34ec1aa835707d6 0x37c2c88043174e) (w 0x84408882d705ce 0xa341d88073070e 0xb5416b8d21084a 0x24b41e840738222)))) (q (q (q (w 0x33e43fe4111830e 0xe0c23c43879cba 0xec60a8895c875b 0x7de0fb898718a1) (w 0x1de00580770149 0x11e614b84e1038d 0x39e2e780e70ff1 0x97c7278e5112be)) (q (w 0x19403182e100ce 0x4dc1d8864880cb 0x1b4c4c384b90763 0x80c103852105c2) (w 0xb5c27d44e183d6 0x3034285807b00de 0x13840ca807707da 0x393c0f580650702))) (q (q (w 0x11e415d828b0572 0x19612f80730016 0x312429383b11c81 0x1de0f58abb0932) (w 0x1dc10183b105c1 0x19455d84991892 0x39a032c25f03d6 0x393c0de889b04be)) (q (w 0x104a032c0650cae 0x97c05b81af037a 0x1afc1ee816680ef 0x8d4075862501cf) (w 0x59c74d865482cf 0x12fc01e80bb12ba 0x97c6a780730176 0x1c34021825882cf))))) (q (q (q (q (w 0x12c40fb81670b62 0x6b414581c71a9e 0x1dc727800b04be 0x31dc01e416780ca) (w 0x3a6c64e894c835f 0x20dc45d895d030a 0x2ec0d786450c96 0x59c14b829b0572)) (q (w 0x1cc03280771c9e 0x1de2588d4e80cb 0x2ec0e088cf11a9 0x32d449a8065052e) (w 0x97412f82b900e6 0x33c448841678b6a 0xa2c15c8c5d0936 0x145a046c25f011a))) (q (q (w 0x10c046870d049a 0x59c6c2408d8b6a 0x16d412f80bb119e 0x7cc273408d811a) (w 0x23415c890682cf 0x9660468906835f 0x123c26f81190d55 0x26b42b287ff18c2)) (q (w 0x233c3fd81d9026e 0xbf416e81ed0df6 0x10b21c0c1af011a 0x219c4e38b9d096a) (w 0x33fc614844b019a 0x156473189410902 0x24242d58d310b5e 0x1bec55282b70402)))) (q (q (q (w 0x2342da82fd05ba 0x2682066c1af04b2 0x25546c88c610962 0x233c06683810a4a) (w 0xb740fd82011212 0x23604681af05fa 0x6bc04688cf1001 0x1572046c5b50176)) (q (w 0x3362d585af0006 0x36c36841af8616 0x22342a28a970b46 0x190c00980110216) (w 0x23bc12081930a06 0x90410082250112 0x1e9c26281ca84b3 0x307444641cb8f46))) (q (q (w 0x964042898d0c86 0xadc14581bb044a 0x326c6d685030402 0x6be0d78cc50482) (w 0xf740c28c7110a1 0x1d8c3a2813d1ce6 0x2c8c253810e84b3 0x52c1c98ab88703)) (q (w 0x964382838118e2 0x140c4118815103a 0x1eac27685091b5a 0x6bc66282b7011a) (w 0x3772066c30b019a 0x23b40c787050296 0x2343d587f308ca 0x9c20d7c0cd1056)))))))) (q (q (q (q (q (q (q (w 0x2af405e84010a66 0x966179846514e6 0xf04559868b0841 0x202c05e86f5104e) (w 0x9540a082f308ca 0xadc0808724817b 0x37c2fb829502c6 0x5046f889d90d06)) (q (w 0x1c9421b80bc8203 0x23f412a810114ca 0x1d1441582f308ca 0x29ea05ec08d0f56) (w 0x9ec05e8c4504b2 0x1d140a0882b05e6 0x1fcc0d7808d0f56 0xf9c5ac40bd819a))) (q (q (w 0x82c4cc86ef0112 0x21c419583250322 0x119412084c5056e 0x406066808d0f5a) (w 0x26640db8b590111 0xc9439781910416 0xadc4388b150656 0x13fc0e541af8482)) (q (w 0x7a427484ed1b5a 0x6dc22d87a5071a 0x6f44c841cb827e 0xf9c3d281e90446) (w 0x72c39787630dde 0x1a244618241035e 0x1eb423281010912 0x23405d80cd017a)))) (q (q (q (w 0x36b42cc88168203 0xf4c2bb852709da 0x23cc344848b0912 0x90444085fb106e) (w 0x64438e41af8ace 0x76467041cb90b2 0x123c42184490e3e 0x2b0459d82b70446)) (q (w 0x10e40e58c8b037a 0x28b42458489071a 0x20dc494899d0d12 0x159c12088810bf6) (w 0x6bc2b2805d1352 0xc9a0d7c0cd017a 0x1d8c0c688370d12 0x6bc232895d063e))) (q (q (w 0x22020d7c0cd011a 0xa2c02e88171c86 0x88c2b28567037a 0x32040a582e703fa) (w 0x6bc476832b0652 0x2f406682410202 0x105421641018176 0x5ec1b180db081e)) (q (w 0x1d341308137002e 0xc04f8d5d030a 0x7f466389a91916 0x1e740de822303fe) (w 0x31c4244869310d2 0x26a45ee8c8b056e 0x2f4120856500ba 0x39720d7c08d019a))))) (q (q (q (q (w 0x5ea0e5c3d30a4e 0x34716842d0bba 0x309c01882990a82 0x25743b180891912) (w 0x7fc15b856500ba 0x331c1118c8d03fa 0x9040de894504ea 0x3340d78bdd08be)) (q (w 0x2f41088101011a 0x2f61ee882480bb 0x4062ce80cd8916 0x6be675854b12ba) (w 0x82c29383d30765 0x1a242fd88f3035e 0x33141738b15106e 0x2db40fe82230572))) (q (q (w 0x4aa0d7c05d0482 0x6bc04682b9162a 0x215c675405d80ba 0x27435b8192835f) (w 0x149c4ae81ae84b3 0x23cc599825504b2 0x1ce457185fb1192 0xb9c10589991006)) (q (w 0x331458a832b191a 0x1f2c12082b916da 0x6be046805d0f3e 0x9662fd899d19f9) (w 0x7a43fd87e71102 0x2b04111848f03b2 0x1e7c120843b037a 0x9c60d7808d00ba)))) (q (q (q (w 0x7a415bc5610ff5 0x339c293822307a6 0x52c0d782710482 0x36b4046805d0f3e) (w 0x20043f385670ff2 0xf0a02ec05d035e 0x139c27281d9071a 0x9c623283e6835f)) (q (w 0xb3c31d88f51101 0x2343cf87e70296 0x14f42cb8a1c863f 0x16bc65c8cc91006) (w 0x28b410c845f035a 0xe3449489590c42 0x386427385fb0bfe 0x81c11582811102))) (q (q (w 0x1e7c3fe82b903f6 0x2db4046805d0176 0x2542195c7e705ce 0x247403b4381905a) (w 0x23244b187fb0be2 0x4f450488030bf6 0x1ce418581fd0416 0xe041268763064a)) (q (w 0x1ff4046879f0176 0xa4c0d6805d149a 0xc7c12a829501be 0x378a03bc2b90656) (w 0x394439c8a4d04aa 0x358419288030612 0x2343cf8077049e 0x2ec46782b900ba)))))) (q (q (q (q (q (w 0x140c2d7407780ba 0xe34516895d0616 0x1fe446287fb1676 0x15943ff85670006) (w 0x2b8c2fd89290fce 0x936400879f0e72 0x15941c68b3b0ffd 0x1f9c140814b1572)) (q (w 0x20b42b387f90df2 0x20043cf824d0ec6 0x9ec46787fd0176 0x23402e80bb00ee) (w 0x13fc1d48526849b 0x23143fd8495049e 0x15943fc87ff0fce 0x9ec3cf88010ace))) (q (q (w 0x23402e80bb00ee 0x17405d88cf049a 0x200c6bd873880bb 0x25743cf87e70ff6) (w 0x8d427787ba80ef 0x23628d851302fe 0x33fa0bfc34f1049 0xafa126c8f11a7a)) (q (w 0x155c5518cf7088e 0xf841e742819ca6 0xc7e15887d88573 0xcae1b4836d0a25) (w 0x116c1fe82f30fe9 0x17ec4648929059e 0x24c21b4cd5b1aba 0x1cc14b438187a6)))) (q (q (q (w 0xece0fe89c88763 0x1f0c0c28b190bf5 0x391c18c87310f66 0x19d419c85f28783) (w 0xecc24b43c3802e 0xa4e1d882928767 0x150a1d8c61d0435 0x4c08543ed8aaa)) (q (w 0x59e26181668217 0x8ba200c2b108dd 0x67430b422f888a 0x33e0678dc4881f) (w 0xa021ffc01507fd 0x56c6d542818562 0x105658b87e68827 0x4d2223c4650db9))) (q (q (w 0x11f40c34135832e 0x11e618285ac88df 0x11da23ec18b19a9 0x10c651184310722) (w 0x207223bc42b052d 0x20ac3a287f31552 0x345c6f5881c8903 0x125e41587450fe6)) (q (w 0x61a261c1dd0b75 0x266419444df81be 0x356c4d944e18482 0x359c0a58a9889f7) (w 0xe4c3ce45178fce 0x14ce25f852e8a43 0x37c2bbc8f5030d 0x71c70e82970c76))))) (q (q (q (q (w 0x954007879b0faa 0x18ea2d1c0bb149a 0x1bba2bbc2cf0aee 0xa5c06f85771cae) (w 0x5d409b8e2d038e 0x10c52682550332 0x228405d805d007a 0x36c2d18ca706b2)) (q (w 0x327c2ab8c490086 0x149c10481fd05ce 0x984188820b0406 0x1747288a4d144a) (w 0x13a421e88608aef 0x10622d1c94b0c86 0x1ed43dd879705de 0x168a177c7c30f66))) (q (q (w 0x82c101852703fa 0x15dc2c88e51144a 0x9fc3f54577899e 0x121c34988690b9e) (w 0x1cc4ae82ad11f2 0xc0c395831504ba 0x15dc728829313fa 0x82c101852707a6)) (q (w 0xe62243ce51149a 0x82c5c6439987aa 0x77c3064487890e 0x28942aa890514be) (w 0x39441018487060a 0x190c4a544878416 0x7f4728886109d2 0x80c29385250b0a)))) (q (q (q (w 0x21443f45778416 0x15dc20483f10a8e 0x14942c2852703be 0x88c0dd820b0406) (w 0x80c24381fd17ce 0x15de65380888813 0xa442a445a3802a 0xce432185b1885a)) (q (w 0x168c00b833709d2 0x6ec2c88557112a 0x16c42148cbe8b47 0x168c44d86430b22) (w 0x6ec7288409112a 0x149c0fe8be70446 0x1026101820b090e 0x34f433a80c90be5))) (q (q (w 0x102412f8173052a 0x80c0fe82230376 0x66460040c9890e 0x2b642f487fa82e7) (w 0x23cc168890b03ba 0x10260c285fb1192 0x121e3f68db90f65 0x168e243814b0811)) (q (w 0x16c63d982e90f2d 0x257403b8c9d02fd 0xb446cf89f28b6b 0x16d428685af05ce) (w 0x20dc46486450d12 0x11546ad8d5d0bf6 0x23d443d885e8b9f 0x24ec6ad8d5d0812))))))) (q (q (q (q (q (q (w 0x17401e895d01d2 0x302c2bc8e3e8bbb 0x24a442f82d1192e 0x17ec47a86431192) (w 0x24ec6ad8d5d0812 0xf44ae807701d2 0x1c7a03bc05d0176 0xa6c482881d0566)) (q (w 0xb4418c842503ba 0x102602e803d10be 0xbac2d784ed1335 0x1914204c40905ce) (w 0x20dc47a88c9133a 0x11546ad8d5d0bf6 0x1dc02e803d0006 0x10242da40778176))) (q (q (w 0x2674322868900ee 0x17ec41b88f51192 0xf422a8d5b1aba 0x1de02e80030176) (w 0x1d0439c8afd199d 0x102617382eb1bea 0xa6c2a48adf0c85 0xc6412a84290456)) (q (w 0x1024167885f0636 0x2c2c3da44098006 0x57432145b58f66 0x2b641a78d7f07fe) (w 0x10244ae893b192e 0x23cc32286890b6a 0x20dc47a88c91252 0x11546ad8d5d0bf6)))) (q (q (q (w 0x1fca1a7c07700ba 0x190c2768c91042a 0x2b642cf822b1566 0x325c18d831904aa) (w 0x24a44798645059e 0x35742fd88371192 0x856074893b1ab6 0xbcc12b86c50b39)) (q (w 0xf5421c84331bc6 0x1f1438b87370f0a 0x18dc39f425786e2 0x122412b82f105e6) (w 0x23cc3448c970916 0x17ec41b84151252 0x14b42da8d5d00ba 0x3a412bcd5b12ba))) (q (q (w 0x8564ae821506e3 0xffe52f820b1be9 0x23cc4f18aef0955 0x1026349868b0c9a) (w 0x27dc2038c330f19 0x18366ca87168957 0x230c34988690956 0x19ea30bc4890d12)) (q (w 0x102451b841f0cee 0x1a2c47987b305f2 0x3fe07f81628813 0x1c7c3dd82f9107e) (w 0x10244fb813f080e 0x1a4c2fb861700ba 0x58e24486891186 0x1a2446183ff04d5))))) (q (q (q (q (w 0x12fc5b9893c880f 0xa6c2c88d6516fa 0x37d427682e70632 0x101c3fa87b314be) (w 0x19340ef800300ba 0x101e34689590d26 0xe946d089a50f65 0x1e146fa80e505ce)) (q (w 0x101c25587f50e2e 0x21a4326800302c6 0x122434488c30d26 0x369c425872c82c7) (w 0xe4c1fe8bed07e6 0x58c39f87090e6e 0x1a24461869310d2 0x6f425e41638912))) (q (q (w 0x24741038224874b 0x180c00b81f51316 0x77c4ef849507f2 0x13e43638c60880f) (w 0x2b040f4816718da 0x13a2204c495192a 0x226c122852719c6 0x191a255c4ff03d2)) (q (w 0xbc61768b9905e2 0xbb41aec35d1101 0x262c6a382248c2f 0x13f41d48a708c3b) (w 0x13fc03646258772 0x1752324c3570c77 0x3ac74a879f0d26 0x7c1c2891f06d2)))) (q (q (q (w 0x257402e803d13da 0x9940d680430176 0x7dc678840902f6 0x82c008898b130e) (w 0x10ac1c68a0b040e 0x295c59d83eb041a 0x9541aa80030c92 0x106c3568a9f152e)) (q (w 0xd5c03683f70a86 0x23f42b381088813 0x17406f804d003e 0x99421680430176) (w 0x7dc1b2822502f6 0x2fbc005898b130e 0x834103820b0402 0x2a7c12a800307d6))) (q (q (w 0xfdc2a1841b0d5a 0x1024067835700da 0x13fc4fd8355152e 0x1e12084c35700da) (w 0x183a1f5c71701ca 0xf4c26a44098392 0x221226ac48b00b6 0x11946c545d5953e)) (q (w 0x159c5ee883d102e 0x13542d0868a8c1f 0x20ac232814b05da 0x28ec3b6860f0fe6) (w 0xd45f444d590da 0x3d421683650062 0x97c21d84d50086 0x27ec1aa85d500ba)))))) (q (q (q (q (q (w 0x150c2a58a97153e 0x1356356810907ee 0x5c663824519e1 0x2a7c1a88c1d037a) (w 0x168626a80430c06 0x2fa404482c10135 0x15e449d8c068583 0x257447e89151d4e)) (q (w 0x4c4097804b0316 0x4406382c118ca 0x10c30185a11822 0x2a5c12a89fb06aa) (w 0xfdc2a1841b153e 0x362160c4d50d5a 0x1a244908cdd1716 0x5ea2eacea300b6))) (q (q (w 0xb9c0ed860f80fa 0x2454753896f19a6 0x76a324cea50552 0x300448a8ea719a6) (w 0x219c75286490332 0x2a7c0018c110552 0xfdc2a1841b0a96 0x852324c2c10d5a)) (q (w 0x19ee2ce82e702ee 0xf3a34bc6a3192d 0x17c0be46999cba 0x270a34dc15902aa) (w 0x1a6c33d8a571cba 0x23cc34b859d05ce 0x1a2434589211186 0xd540018199064e)))) (q (q (q (w 0x150c20d854b153e 0x1354356810907ee 0xc9e3248c1d0582 0x6f433882c51825) (w 0x1fd446287ac8ce3 0xb9c307467b903e 0xacc3d546a192de 0x231440e46a58e22)) (q (w 0x1abe17685790fe6 0x1a9431b81370d41 0x1dc357879d0f4a 0x2ec33d803d0006) (w 0x19c429684a504f6 0x106c2a58a9f064e 0x1ab408483f70a86 0xc9e32482c109aa))) (q (q (w 0x1e7415981dd1145 0xf433d84650e2e 0x2ea350c5e904f6 0xc9c71a86a10ce2) (w 0x1ab429682c10c92 0x42454b8255153e 0x9d2160c4d5094a 0x2242ea852919ae)) (q (w 0x9041ad805d07e2 0xdc61898370864f 0x852193c3270ec6 0xb0c0e18cf10bc6) (w 0x2a7c0018ea5064e 0x135408485430836 0x219c008800d0d5a 0x17460880c7085a))))) (q (q (q (q (w 0x27ec1fb8a970582 0x35745648ea6864f 0x64412382e701d2 0x28443be45d580ba) (w 0x8042928ea30ad2 0x23f413a82250966 0x90402e85d50112 0x10c545895d0086)) (q (w 0x44063842d064e 0xb0402e8c11001a 0x95454f86ad13f6 0xfdc2a1854b152e) (w 0x2462160c4d50212 0x2a9c38c432780ba 0x246442a85a10c8a 0xc9c3da82ed059e))) (q (q (w 0x1f9c3cf88010296 0x2a5c12a82c11006 0x2462160c6ad153e 0x2a5c160825f153e) (w 0x2aa472781da864f 0x337470086d71186 0x76c17c89148b43 0xb9c62b87710482)) (q (w 0x7c412f8ea70b42 0xd443018ea31112 0xfdc2a1854b153e 0xb0412f84d50212) (w 0x168619386ad152e 0x1c9c39285790e25 0x19265e389148bab 0x1924415896f0f81)))) (q (q (q (w 0x272c324c2a90baa 0x3a9417382d505ae 0x308c26b42d784be 0x135e02182c316e2) (w 0xb8409b86371285 0x19c672781eb0146 0xd8c25e80330859 0xb5c33886488d4b)) (q (w 0x222412f8ea51d46 0x168402184d70d4a 0x1354160825f064e 0x2a7c2a1854b0212) (w 0xfdc4fd86ad152e 0x28a084c35506a2 0xb9c24b85d5178e 0x9aa051c46b07c6))) (q (q (w 0x16c34488c30592 0x393c4ae8ea30146 0xfcc2138c17080e 0x26a450f85631112) (w 0x10b2051c25f0212 0xd6429f836115d6 0x1e3a135c00313c2 0x15a43c687851312)) (q (w 0xe4c08842c18872 0x1e4c3f9881d01ca 0x15a438742c18582 0xd6c16082c98e4a) (w 0x3ec135835314ae 0x31ac745826304be 0x28e05181090006 0xd3419c833505c5))))))))) (q (q (q (q (q (q (q (q (w 0x97c07d81090146 0x161421640a384c6 0xcd42e881df0583 0xb042a142d78672) (w 0x107c29f85908583 0x305c23582bf0582 0x97c07d82d7096e 0x8d42da42e384c6)) (q (w 0x2ec0bf895d1606 0xbf4133870c864f 0x12cc2c380b7064e 0x319a133c4bf0992) (w 0xfb41338b7108d6 0xb8c21184270a86 0x22241ac8e4f0e66 0x3ec0518b3505ae))) (q (q (w 0x28e131825f0212 0x584133c04b1791 0x22242158e4f1c62 0x10c2e884b71726) (w 0x4d216bc445166a 0x393c0b08e310096 0x294a025c0431a22 0x1b2427783dd08ca)) (q (w 0x12c36788cd0fca 0x152c16b84bf0b0e 0x2cd4131854307da 0x10c2008167088a) (w 0x2a04133404b8146 0x22242358e4f02c2 0x111402583390852 0x28c0218109166a)))) (q (q (q (w 0x16bc1038c588097 0x31944ba8a1f060a 0x5842358a81032e 0xc0098e4f016e) (w 0x295a009c0430212 0xd3419a89a91d16 0x28c00180131112 0x5840b5404b8096)) (q (w 0x4c72781670802 0x98c02588d50086 0x1ed4151816c8027 0x1fea051c7cb08d6) (w 0xf441ac8d670e66 0x28c60b835b06c2 0x17fc41b866b0c8a 0x393c0f5894d0306))) (q (q (w 0x98c46a87cb0212 0x1e1c009871901ca 0x1c62009c04b04be 0x1c343da404b9096) (w 0x86414d82a30456 0x17fc2e286210512 0x1c64072804b0bfa 0x24cc11f40a38f0e)) (q (w 0x18141a186271612 0xa9c18687b30f6e 0xa2414d82a3053e 0x8ac0ce85c50cd6) (w 0x25442dd85fd0bfe 0x4d60728255030e 0x59e03e830302f5 0x6b4131825f0269))))) (q (q (q (q (w 0x4ec3964135897a 0xf4c1ef81b70dda 0x76427c8d8d0f1a 0x19ac10c821b0456) (w 0x17ec2ff89290c42 0x84c396419d8f0a 0x1e140ce8c05030a 0x6b412f8003026a)) (q (w 0x7fc2eb4135897a 0x279c0bd419d8606 0x676181819d0427 0x8fe0ce8c050e11) (w 0x1c241e9813b0dc9 0xe4c0db83cd1266 0x8ac0ec84f90e3e 0x188433582190436))) (q (q (w 0x8fc2fd85ff1252 0x2c00181350e2e 0x98c08480db184e 0x12f40d680a30052) (w 0x180c02180bb06c6 0x4e12a825f0026 0xf22051c5ef1255 0x242404183d3073e)) (q (w 0xb9c74a84ed08ae 0x14bc70085990f7a 0x19ac36b80a308ca 0xe4c22e867f1186) (w 0x4d65448137097e 0x4d43fa852f0fdd 0x1bac22c4135897e 0x4d43f685e91032)))) (q (q (q (w 0x5b209aca89026e 0x46435f413b83ca 0x161c1ac8907026a 0xc59a891b0992) (w 0x15142a58339094a 0x109c25b8a89026e 0x16ba08cc54907e6 0x13e209ac3051a1e)) (q (w 0xb720b6c98703da 0x19fc18189971b6a 0xe4c02c845d12ba 0x200c3fe88d10ff6) (w 0x13240b681190fce 0x2a2409b81350ac6 0xfcc213854b096e 0xc00985490a8a))) (q (q (w 0xfbc1e440138212 0x17c56e8243040e 0x32cc0ac8c1703ce 0x2f0437b41199c5a) (w 0x5b637786f10e0e 0x1a8c2b88c5b0bd1 0x39740b68a9914ea 0x306c112822b0486)) (q (w 0x1eca11fc38d00ce 0x5a4232879d178a 0x1a8c2b88a530bd2 0x15bc3f742679cba) (w 0x6142ff89591432 0x13b4105832504ce 0x87c04283ef0792 0x1ec60b823f00de)))))) (q (q (q (q (q (w 0x12f425b84bf0016 0x19ac1c980a280df 0x25e42ff85e908ca 0x6e43f7407b830a) (w 0x1ec2ff87ed0fea 0x132425f84a5030a 0xfac261407b9236 0x1e92051c7ed0f3a)) (q (w 0x28c0a58465023a 0x1ec351857107ba 0x5a03dc91b0992 0x152c3018a0100de) (w 0x161c14a81191236 0x2cd41ac84290a8a 0x12f425b84c90212 0x152419c83f9084e))) (q (q (w 0x2ea037c0030026 0xfcc037804300f6 0x15142c38295035a 0x109c25e84b70852) (w 0x3c2037c0130a92 0x5ec4d380711b1e 0xa406d85b1003e 0x10c05d8325184e)) (q (w 0x7a40fd81fd002e 0xed41dd839b03b2 0x1bc59d8e4b071a 0x246c0d684bf07e6) (w 0x15142c382950232 0x42459a83590852 0x109c25e84b70992 0x4c2a4833907f2)))) (q (q (q (w 0x103439c406f8006 0x6bc1dd81e903fa 0x1c659d8e4b0a0a 0x144c52a83db0739) (w 0x11a433f8959132e 0x1fec6b3805908ba 0x1ff40a5807111a2 0x1f243f3879f1006)) (q (w 0xe8408c806f0fee 0x13242c38359052a 0xc2968b351236 0xce400984a50212) (w 0x152c1fc842907e6 0x109c25b84bf0a8a 0xef414a406f8a92 0x33ea038c05d11e2))) (q (q (w 0xf4c22b407b8296 0x16bc233813f160a 0x28e15a850903b6 0x16bc2768bab1431) (w 0x47423381db061e 0xe4c05180d907ba 0xfcc48c8ea319ba 0x109c25b8071097e)) (q (w 0x17c42d740718852 0x318403880a38a06 0x1be001854900de 0x1c64ae836901e1) (w 0x2474281820b02f6 0x261c0f7838d00c2 0x2a40cc40f19676 0x4660bd817d00c6))))) (q (q (q (q (w 0x81c106851d00ee 0x47602e80430006 0x6120d7c04300ed 0x1a4107822b0c02) (w 0xc08e817b026e 0x4760d780790176 0x1fbc40c88c50f4d 0x329c2d186ee8373)) (q (w 0x8d411981b90a4e 0x80c105852d123e 0x9ec252811d05ce 0x340c078803d035a) (w 0x70400b810901b6 0x6f402180bb0672 0xfe4132805d097a 0x9541f98427096e))) (q (q (w 0x2784001801300de 0x1bc00980031976 0xa44617826a81e3 0x476284850d19e2) (w 0x80c48e88df035d 0x4742d7830f03fa 0x11da08ec0030aaa 0x8fe25c84bd0b0e)) (q (w 0x99e21184b30b25 0x99c144c2c1096d 0x150c11f82910516 0x8fc08e8562847f) (w 0x150c03780130212 0xbd46ae411d81e2 0x1314620423f9ab6 0x358c22a429f8f4e)))) (q (q (q (w 0x7f410182230176 0x33c42d7862505ce 0x155412a89530a1a 0xc63a8b4306b2) (w 0x304406188670212 0x150c0378013023a 0xc2c63242a781e2 0x2c142bb899885af)) (q (w 0xd6428385af0386 0x20e46ae42e39662 0x115404d8bbd0632 0xc2c4cc80890b6a) (w 0x16bc21182e705ae 0xd4c4a9850d14ae 0xb8c0e18c6d04d6 0x4240018555054e))) (q (q (w 0x440068c750a86 0x304406380c310ce 0x1bc00980f1023a 0xa9e4ae837084d7) (w 0x26410742d78612 0x105204cc0890442 0x1e9a166c2cd0c6a 0x1e743d687a5088e)) (q (w 0x162166c2cd0f3e 0x1e943d3872f027e 0xb4a02cc79d0f5a 0x1646ad84150c6a) (w 0xf240bd83d312ba 0x26411281d903fe 0xa9a04cc39f0006 0xca404c820d02f6))))))) (q (q (q (q (q (q (w 0xc15f824105ae 0x24ec4b940998386 0x257402c8d5b0ce6 0x5ec0c5814c854f) (w 0x2e4c15380831802 0xa6c0e180030132 0x5360f484f88133 0x53404c850b112d)) (q (w 0x108c0e184b304ce 0x3a449d85b48133 0x2a940ba895d059a 0xf4c04e81d903fa) (w 0x90c04d83c90446 0x326c5f480890102 0x19ca040c39f0006 0xdc44ae80590b9e))) (q (q (w 0x22da04dc00312ba 0x248443486b5011a 0x5bc1e983cf0cde 0x178c0bd81990406) (w 0x13404d808302ea 0x20402180bb011e 0xda44dd40818006 0x7c4ae8385113a)) (q (w 0x23c192817b009a 0x7ec0fe80430176 0xe341d683bb03b2 0x20459d84f9029a) (w 0x12e425f84c90b0e 0xa241ad84230132 0x9ac50f8b3506b2 0x4443380c3018e)))) (q (q (q (w 0x47463a8c11001a 0x95407885430a96 0x424001801300de 0x24844ac8ad68027) (w 0x1be64e86890d1a 0x20603f820d00d9 0x6140c3845107d5 0x13b450c86bf10d2)) (q (w 0x1a8a04cc38d09ca 0x11bc54c83eb08ca 0x30fc61d83dd0132 0x30ec0378c3e8133) (w 0x7a4205406f8132 0x26e0fd8d468133 0x3c67188cb101b9 0x1be4176814b0c15))) (q (q (w 0x200c3fe88a50f3e 0x1f0a08ec18b0fce 0x119440b87ad0b92 0x1e9c30b87bc829b) (w 0x2620b7c8250fde 0x129c3c5409b8136 0x30fc434810f1096 0x5d6246869302be)) (q (w 0x26a0e1c3f91541 0x25740c4409b8026 0x38b406d817b187e 0x4c0848003001a) (w 0x5d403742678086 0x2a40e18e5d085e 0x99c047804d002e 0xea4036838d06a6))))) (q (q (q (q (w 0x80461d8c751456 0x7ec0fe81ef03fe 0x136021801303da 0x257461f81891875) (w 0x18410580db02f6 0x139c0088987071a 0x10c0268bef09d6 0x4c08480030136)) (q (w 0x24a427d83fc809b 0x18441c2861f113a 0x25740ca8353141a 0x5ec1d4806d071a) (w 0x7fc1008a2b02b2 0x7640fd81fd03de 0x36c02e80bb0006 0x13460e8c4b0086))) (q (q (w 0x3a442b8406d8212 0x17e431e406f929a 0x654052806f030a 0x13b4105817b12ba) (w 0x261c4c5838d00c2 0x13ac2738d470016 0xf4625806d17de 0xc02180bb01b6)) (q (w 0x13402e8c1d0212 0x16640668802809b 0x17ec41b88f30d12 0x664040817a80c3) (w 0x18745f7406d9802 0x136026806f83d2 0x2212040c06f0085 0x20dc095409b84be)))) (q (q (q (w 0xa6c0368c770c8a 0xa5c02e803d0416 0x7bc0e385f509ce 0x4c00581f7130e) (w 0x424214808101b6 0x1bc05d854307f2 0x1b6001804d0a96 0x28ac0bd838d00e1)) (q (w 0x5c0f681ff1c5a 0x36c0368bef03fa 0x9541f983f90102 0x152c0ef85450a86) (w 0x1360848003009a 0x1acc4df81b504d9 0x98c2a4406d91ce 0x24ec11f406f87f2))) (q (q (w 0x134312863a80e3 0x2060b787fc809b 0x2342066c65d0be5 0x23cc1e7859b07ba) (w 0x1914323890b1242 0xb9c0408d9f0926 0xd9403c83790232 0x46619a835b002e)) (q (w 0x1fac40788c50f45 0x2041f288e30952 0x30040cc801f07a6 0xf408c8e2d0062) (w 0x13400980030a5a 0x42406d805d04f6 0x89a00fc9ed183a 0x7c05d8cc71ba2)))))) (q (q (q (q (q (w 0xaec153842d066a 0x150c50f854b0b12 0x17460e804d0212 0xa6c14c8255019a) (w 0x5cc1a7401f852e 0x89c00b8159010e 0x46602e8003198e 0x8d41f280eb01cd)) (q (w 0x2ec01e805d0102 0xaec25f80db0232 0x307402681090b1a 0xce414b829b00ba) (w 0x33400f8cbb083e 0xe2c43240e78532 0x940bac3ef0233 0xe7c00b808703fe))) (q (q (w 0x331c113822319be 0x39c16284d10086 0x7c19c841f084e 0x13400981090006) (w 0x7e14b8c1d00ba 0xb144aa8cdf0085 0x7fc0bd821481cf 0x331c111815903fa)) (q (w 0x66460085dc836b 0x77a0f7c05d0006 0x99e19c83351a5e 0x1a6c1738e470631) (w 0x66403b8c01026e 0x2ec01e82671ca6 0x39c15d80db036a 0x4c0848003003e)))) (q (q (q (w 0x33402e8c1d009a 0x1da00fc2970536 0x80c128819902fa 0x1740018245040a) (w 0x39e122804301b6 0x191403b88370425 0xc05d803d063a 0x5f41a741b580ba)) (q (w 0x36c0da82430332 0x814115805d0006 0x5620dac0e70406 0x160c2da421380c6) (w 0x5ea133c8fd0256 0x84c1338179023e 0x90c21d8e5d0102 0x6d402182bb0452))) (q (q (w 0x81410181fb01ce 0x95414d801f0456 0x4240018299052e 0x307402e804d0026) (w 0x165c28a401f819a 0x2ac33189591216 0x61c11a85ff1166 0x394c05d803d0102)) (q (w 0x1a410981990452 0x5f409b8d9b02b2 0x3002034c05d02f6 0x1f403c819902b2) (w 0x22cc11a808080f3 0x7f411180bb007a 0x1a417380c90406 0x174026800300f2))))) (q (q (q (q (w 0x307406d80df019a 0x15241468593097e 0x4242148a1f084a 0xd3a034c01f01ea) (w 0x3d403480ab842a 0x7e02680cd003e 0x1a614884290a91 0x39f2055c04d0155)) (q (w 0x111445683890a7e 0x158c15d822f0d6e 0x6ec03480130212 0x39b2064c01f0086) (w 0x4c40cb80a103ce 0x5c145841f025e 0x3240ef85450a86 0x37405580430376))) (q (q (w 0x1a460e805d0212 0xe4c17440a1803e 0x1fd43d6881f0157 0x29ac055876c8193) (w 0x1e9430b87ba8157 0x32405580cd8fda 0xa2c1f988f70876 0x13400985450a86)) (q (w 0x10b2055c01f00ba 0x1114456853f1856 0x2ac2b182bb0d6e 0x4c08480430376) (w 0x2662055c01f00d2 0x3760be8c010426 0x8940bd81e702b1 0x185c46b412f9332)))) (q (q (q (w 0x23543f288cd11a6 0x90c0974131810a 0x3740cc813100f2 0x37602e80790376) (w 0x5660408235123d 0x7bc729817b05ce 0xf4005800f1c5a 0x1e406e80bb038e)) (q (w 0x17402680130006 0x36c050801f035a 0x65e60e81090156 0x80c105895502b1) (w 0xf4716817b05ce 0x1e406e80bb038e 0x36c0cb81ad00ba 0x42400180a10156))) (q (q (w 0x1e600f8c1d0026 0x76405d83b10079 0xc0c00b8d250376 0x97c0d6805d1c9e) (w 0x30a469e81c68143 0xce414d80a102a6 0x97c2f983b3052a 0x307400f806900f2)) (q (w 0x2bcc61f401f8026 0x1f0c2328b0280f3 0x397403c87bd0f66 0x12fc2c8829b1172) (w 0x2df4216838b0a7e 0x107c1c5407987de 0xd6403c8a1f09a2 0x81c16e83ef0792)))))))) (q (q (q (q (w 0x39a41f1822b040a 0xc2358c5903ca 0x90c0ba40a19332 0x1a2a055c205040e) (w 0xdbc49d848b1956 0x257402c8d5b0ce6 0x4641e983ef08fa 0x102c0ec820103fe)) (q (w 0x164c14d8c670156 0x60403d83ea81bb 0x34cc3448d5b1186 0x30ec4ae848b00b2) (w 0xfbc06e82bd0ec6 0x8040ff811907a6 0x164c13c80ab0816 0x24ec655407b8006))) (q (q (w 0x1643458d5b0ce6 0x4bc72e895d0916 0x2c3c00180db1876 0x7fc05489990b0e) (w 0x1ec26983830816 0x3460883f3083e 0x2842fa854b0ac6 0xd4005839f0066)) (q (w 0x42402681c5001e 0x7c0e48029005e 0x14bc34b40dd8026 0x1a2434688c312b2) (w 0x4be2458c3f1a66 0x30fc279852f1b75 0x16e20acc68d12b2 0x53423887c50fd2)))) (q (q (w 0x1234201816f0192 0x5a40a6c5e902b2 0x3c408e8e5d025e 0x37407e80470266) (w 0x15cc20581ff0152 0x26642c38b0f097e 0x1ec269838306ce 0x3460883f3083e)) (q (w 0x2842fa854b0ac6 0xd4005839f0066 0x7240078029005e 0x4c026801f038a) (w 0xdd8212 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1990877),(3,297137347494770285183347638311),(4,1982578),(9,16309346530),(15,138554774405303),(19,1121528814138876080),(21,36271648864101102483046434),(30,105565397712943),(31,752136875657265199),(32,1292601816894627896),(33,1425561),(34,62871559003799853403832455),(35,65289410679054060817121415),(36,9150666008039900520529),(37,157240364105783),(38,138554774479074),(44,623994323982922518096094396474),(45,12987624852550708895836),(46,1581239),(48,10589566137364560838748),(50,9298280512273448853643),(52,1094498966547259543),(54,569507429804535191909641347114),(55,133605830910099),(56,1134992872366891050),(57,1121499123834839191),(59,73450877455585366116630680),(60,12656163645954363644780859049127343261627495235450869906473008),(61,849340764878058761650114982460609033656844716238114043448316260155474),(64,9298253519813346803824),(69,11678122127),(70,7464550728467797665528642026471471),(73,673520382352982390459341029384),(76,1058472368484516015),(77,1117026313687228595),(79,7158160957199395111050),(80,188590986375992729525740065290464699416585690655342728),(81,139103993348316),(82,53198639705774138227523718),(85,326709624318643654466014427086912962814088),(86,9335174030110903435477),(88,130869909619371662828232738),(90,571983612963129057768741756954),(91,102816082608267),(92,3579082731499056349243),(93,1425454),(94,1135039055814991953),(96,126456052187152),(100,1135035761441079378),(102,73450877482608609859551329),(103,1035946674974253203),(105,562999985562935352),(108,136355549462640),(110,9298253519815628423335),(115,601711705507357686892686876818),(116,1053944577855815738),(117,15975704609032015052847),(118,56825417187140972361957516),(120,9039999095086173618325),(121,123615100178949695544049670),(127,703177749821813142582290751511),(128,940940824627255037129076211772),(130,15975281232182994214929),(132,16309305557),(133,96768768565387),(135,62128917250118),(136,4966629398),(140,321265106447908639050821812313487859351688),(142,76171181910635070505558112),(149,19194658972),(151,41875550224955184880565987302724829264),(152,5111768917014615960156137508167814),(154,139102986395826),(156,12765709902292852555850),(157,11806790008317904691256),(166,849338296470572336691722334107249268327716243483441395636763455848465),(170,12483526811),(171,134156727820466),(174,96722588838731328396992572),(175,126456052252696),(176,102816082436235),(177,5050924179499314521597346040217688),(178,9335174030110903369933),(179,8117409651884519751825),(180,1134986277444886544),(181,1080992563899531360),(182,623979815102010527847522107408),(183,76171292834310937016926305),(184,1094501715594895495),(185,66498004335678723170926736),(191,1135039063197450352),(192,436899746758737942),(196,62128917282890),(205,29058883643),(206,1288150452257661076),(207,1116992773615738907),(208,114905475416134),(213,1819509228529057826),(215,8966171564402510512284),(216,255045873673483133110011969546),(217,842273747042017427),(219,1558304301452582941),(220,594281947880132255115270078511),(225,8966153571996448391315),(229,1062946278747152465),(230,936852637080494216),(231,1504329834394075216),(232,1621361843598065703),(237,136351656935452),(240,94911671576630870917136430),(241,1342130966965346314),(251,129207784398987),(265,102264984453263),(266,76171292838837626388840600),(278,14832722058),(280,86747179741256303241551898),(287,85765933981738),(291,869298093920878737),(294,69822365989285002300588187),(297,166037933129766),(299,76171292807269545761308731),(300,1292591923504832554),(301,11289920813158069854226),(311,139103993028765),(312,563008783803703313),(314,106114617491598),(318,2957581),(319,1288155947734974555),(320,75264598474125005643235473),(321,15975722637174419939376),(327,1080966727188471920),(329,1121499123901980838),(335,74962256091015489501347898),(336,123314123386405014953541657),(338,9150666053125582061627),(339,5111761502068322764302070474801202),(340,1116998272919207993),(342,1121529362283692178),(344,136905372786883),(346,139104395952285),(347,1053895095470391322),(348,183626025713681),(352,75264598438093461053292694),(356,136351656902680),(357,548890),(365,14905419607258008141849),(367,1360149214235320362),(375,5111746634093908431452936060944431),(376,73446855664506345747865648),(394,16242229344),(395,3579082731498519478331),(399,136904701403248),(400,69520097636375296456654895),(405,1657386792527667271),(421,14794739153262386675778),(423,73451099032688682616455320),(430,8965680623108684742715),(431,1468229558448218118),(434,126457260597382),(436,76169189527129182330904626),(440,623995230677318770760726282332),(442,9335115465721481019580),(445,126456052285468),(448,114905475407901),(450,1080969473349263407),(451,16107307089),(460,99740291264849180652822538),(463,15705137290),(465,1121528813870317752),(466,1040455772025577647),(467,7084369465208757551164),(469,517249969260297448407461202620828797698114),(471,3925385792954811961981697960010489306407911430),(473,133603213631642),(476,129207784546474),(480,623995229127724698075595735066),(481,8965959893568273334406),(482,9187564032779745771713),(485,555396320233986056471815510634630354583562),(497,1085474175442182319),(498,4169432579004432842799),(499,481938492617351185),(501,100065759412247),(503,16107839632),(504,14295900304),(506,11142878382632477261871),(509,133055135768722),(510,12765984654305782218780),(511,139104933011676),(512,1121528813870080175),(514,8560262142083443318919),(516,69520171445886089958613126),(517,1035927981665935530),(519,32040223802814887316750346),(520,72846377854976078946623658),(521,563008781253206045),(522,8633895965197578502203),(523,10588994110392292360283),(524,1585335794821455960),(526,62128917250070),(528,193520556793933),(536,58488547132940983066724032516501102620),(538,4612231007314788229149),(541,16644882528),(545,119310703411353),(548,9298275989428407902297),(553,2974049),(554,128655343976506),(565,106665581437103),(567,62128917135382),(569,106115221397649),(572,139104597278907),(575,508965588275257403),(576,12766281942468253679736),(577,4169432588351825109009),(579,70729244645747939579748399),(584,194620672491619),(585,508942495779250218),(588,16242229475),(589,16242262243),(590,136355549855856),(597,16175161519),(608,4169446099150908645405),(610,9150422813660022513722),(611,13282196222757367775272),(613,76171514204273961841918163),(621,12765583798203610259485),(623,2343063),(624,106114617442446),(632,75264635376620353927921814),(634,136351925583930),(635,37480722275694266527842370),(651,58830315192379),(654,15906709713),(656,102261762646074),(657,19193921595),(661,12323506033797920153670),(663,13577366650333239771233),(665,13577853045690468229217),(678,134156727574675),(679,1022419930287661190),(680,86749614864629408065093692),(681,13724936103172250435636),(686,1117027414004564156),(687,1053968768856449099),(688,58829979648026),(696,131953878499355),(698,842270998598598822),(700,4612231007314788229180),(701,1080964526017429616),(702,103366643802266),(703,4464621025927287545903),(704,8215316761691995404733564278341698),(709,1139547061341700272),(722,72539681625894416395173928),(723,8855279414832968810608),(729,14351864145614343323654),(730,128655746629696),(731,1044962120432017454),(732,297135835857880420980431011864),(733,25841342136342),(734,117269494144196338226946082),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665910306),(739,34156139369260887371612207),(741,3547451),(742,199027308986435),(745,7564079388915934544008),(748,9150620974240502358075),(749,35737819283481),(751,3350797),(752,3481873),(753,8117436688325892325524),(754,3547409),(755,3350805),(756,1135035756072149085),(757,14027415695),(758,3449113),(759,1504340822329270346),(762,1099011914909302966),(763,3547421),(769,127008761045127),(771,1053947872095502395),(772,14499591248083033849922),(774,157242377830490),(775,8117414155484147122321),(777,508956790638469137),(778,3186987),(779,8965680623108684783675),(781,3350827),(784,3481903),(788,3350833),(789,37783101309056862776950875),(791,103366643605651),(792,157786428899408),(793,132502896591014),(795,58830046847002),(796,76473228961166529441972362),(799,307039355139028688265290203164),(800,3350845),(801,15705358563),(806,3547457),(807,3187043),(808,129206173786266),(809,3187015),(810,1080992560946315290),(811,1085470326278897803),(812,14942313105852063088706),(813,15052993570294320398402),(815,128649303654426),(819,3023183),(821,3481935),(822,3514703),(825,76171182126824894981734459),(826,124804368777350),(827,616566985867709923647262564412),(828,1139543212648169617),(829,623992508823026418808634392623),(830,1121528814205984976),(832,1040428282691068039),(834,9298095841595022508138),(835,80273610948643),(839,508966138500882524),(840,8929066404873044705419),(842,80273610948709),(843,12766281934768450797660),(844,1504334226601549894),(845,66497856892333821424468114),(848,23021260236517715102855662842646873037375820677167),(849,138550948364315),(851,32342381650910975959195695),(857,1035908187906162790),(859,136901480038553),(864,3416435),(868,1080944184179867760),(869,702641815480746012),(870,1116972981198831736),(876,131947905630289),(877,1878034033922162714),(939,37783101309053563839152154),(945,12953297041),(948,940939013525403965817992208413),(950,136354878406714),(953,132506923434129),(954,869298093920854161),(957,9335174018564219273410),(1049,1504264404458881094),(1051,3383583),(1053,292766964819116057),(1058,157236270161942),(1060,157784281120816),(1061,19193585689),(1063,3383599),(1066,3383611),(1070,3947895998738931777583),(1071,129361814882671981649944602),(1072,119311240405195),(1073,1508768004556062768),(1075,133605830647955),(1076,3547423),(1077,1058448728514674830),(1078,136354878455872),(1079,837748701635239952),(1080,828762948495417479),(1081,126039482375448200147902523),(1082,1117012018358452376),(1083,1441214007528063023),(1084,1080949679992873053),(1085,124806851911818),(1086,132506721984672),(1088,19193880635),(1090,16644882614),(1091,1360145915297792047),(1093,129207850967130),(1096,109962371203209),(1097,136349106462736),(1100,1062978716488294539),(1102,26391433527322),(1108,1044962122311065775),(1109,559606930624056423382736355374),(1110,136904768422041),(1112,1139543212648317130),(1114,29058883613),(1115,1288161447038353520),(1117,3514721),(1119,176478126571600),(1121,3383643),(1122,34458333921665899053891631),(1124,3416379),(1129,864771402066083904),(1130,80273610948704),(1134,139102986444960),(1135,1040432131049119914),(1136,3579082729848245289008),(1140,3547439),(1144,1040432131183337622),(1145,3416445),(1146,3514655),(1147,136905573728409),(1149,977381181140508729),(1151,15938549891768062181424),(1152,14315123807345938333762),(1153,58639839069356077190865030),(1155,106115422945458),(1156,103366643826827),(1157,9298212957725321977899),(1158,1058448728581857446),(1160,16644980966),(1161,136355683762240),(1162,136352328237120),(1164,16644489312),(1166,1094504467595583658),(1167,292766964349526054),(1168,3383631),(1170,8855301925677031571482),(1172,3416411),(1176,53332421509149),(1177,183624952004625),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1186,15503745190),(1187,35737886392342),(1190,10469769243),(1194,1117025214578606256),(1196,3481969),(1198,16912711773),(1199,15772238013),(1200,3383659),(1204,123616834470152191827386402),(1206,842273746773524627),(1208,1035927975893524519),(1212,50583642456090),(1215,131956831314032),(1216,102815746965565),(1219,129207784136843),(1228,12685009038),(1230,3416427),(1238,1135039063197065312),(1243,9298280542513307254996),(1245,102265050841115),(1246,9187577558973267247304),(1248,136349643333656),(1252,1094477526070542490),(1253,106115422830746),(1254,111233498870042888373927984),(1256,139103993299101),(1258,106664910053514),(1259,124807925784691),(1262,1085497268072161446),(1264,16980541660),(1267,2343067),(1269,13356005721448725102666),(1271,1121528813870252208),(1272,8966176090540045443096),(1275,1558304301117038621),(1276,16175136976),(1279,601696894284350887331099623488),(1281,8892375597952794116272),(1282,53332220182554),(1283,53332219740177),(1284,157234122432534),(1285,13691871370),(1286,62871522110311706454532236),(1292,1657386792527921249),(1293,193528073035868),(1296,226513421869148),(1301,15772434634),(1304,126454038683672),(1306,1589839395724034140),(1309,136355147202666),(1310,1085497268139327633),(1312,616566985867709923647262564411),(1313,238050374803478),(1316,13577312604388260847663),(1318,1035929081647349934),(1319,116010826260627),(1322,13356005721448725102683),(1324,4612208489316584456252),(1325,1121530463808970968),(1326,75264229494205337832972438),(1327,1139547611231781084),(1329,129758143275051),(1331,138553901154425),(1333,16644882522),(1337,3579078226249758760989),(1338,53332488568849),(1342,5369282586),(1348,12550815898),(1349,106114617417881),(1356,5369315354),(1357,4966629402),(1361,9187573055923462799573),(1362,106115489947808),(1363,1441218405574606873),(1364,1558314197728321565),(1367,9298276039462093471922),(1368,7158178974346951868550),(1369,1032515441575152628765896966170),(1373,136905372786896),(1374,4612208489316651565116),(1375,1139540462862344379),(1377,1878069771875614780),(1382,6604497364079528575018),(1383,1630397080533745738),(1389,132506990280785),(1390,7158129430352400441490),(1391,1040432681274704047),(1393,19193618461),(1398,132506923630737),(1400,114857140314784724117061689),(1401,4169432579004432842800),(1403,1558314196654506013),(1405,66498742345056558871937164),(1406,1116978479696125980),(1409,508963939007823920),(1411,194070983696464),(1412,183626025934922),(1414,1139532215182966941),(1415,106115490054319),(1418,106115221545117),(1422,139104060407985),(1423,16980222109),(1425,508966138500882520),(1428,8117414157133615939729),(1430,9335151506611986882726),(1431,14020088509751939129436),(1434,136904701657289),(1436,8375646064964713889943),(1437,133606435250378),(1440,227056332529744),(1442,53332220182602),(1443,127008761110663),(1446,1139516821147566234),(1449,846779546028187787),(1458,819746951604134034),(1461,508966136890081328),(1464,1044962122311057582),(1467,136905573728345),(1468,227056735232074),(1469,9187564032779745771696),(1470,136903761952962),(1471,8929174493463661822102),(1474,76171514204273961841959128),(1480,139103993299146),(1481,1121523865061171353),(1483,1441220604597854264),(1484,1441220604597854256),(1487,1089974476467519658),(1488,139100771664026),(1490,102816619479187),(1492,6899884008967802060847),(1494,58639839069354975732777094),(1496,134156727787698),(1497,4169432588351825379376),(1498,136355549880537),(1501,9150620991290852327578),(1505,1094503917571096746),(1506,37783101309046965024546833),(1509,15089733922307694616582),(1511,14020966716625669070901),(1513,14942272563556993163270),(1514,1441187618846318617),(1515,122105197422654854925770786),(1517,100067437764751),(1518,15436030042),(1521,1058449279075868826),(1522,72846377854976078946623630),(1524,11745411214),(1526,3579082731499056414794),(1527,129207784259722),(1529,1094478076094660755),(1530,62871485144761566481203340),(1531,8117414157133615882380),(1533,16980345009),(1536,990879889489084564),(1537,102816082608270),(1538,19193880605),(1540,166037463367727),(1541,1121528813869793431),(1544,8966135548799832473746),(1545,1040432681274695830),(1547,8523413684433464967302),(1549,106114617294987),(1550,133605830877331),(1552,9150449852304847995030),(1556,10470252679),(1557,128108541304966),(1558,1121528813870399654),(1564,126456723587136),(1565,15436529760),(1566,1657386792259026961),(1567,131956831862896),(1568,62128917250122),(1569,96218407903275),(1570,1585335794821431325),(1575,138553901629564),(1580,873801694353686703),(1585,105560297529408),(1587,9187523502581048852632),(1588,1139543759182545066),(1593,4868362679073686009366039065919628),(1594,133603750527158),(1595,96723363809133160428929071),(1596,1504261105521393734),(1597,183625623232592),(1598,1053939631328673808),(1599,100617260753031),(1602,1058470169796796554),(1603,1040455770549117063),(1606,7158165463547868733606),(1607,9298276005923229507643),(1608,1121528814205984944),(1611,12766281934764289785882),(1613,15906234534),(1614,193521630584924),(1616,126456320933946),(1618,1558304301117038618),(1619,1085484072456175761),(1620,131957033476281),(1624,133605830836371),(1630,1135035757280059467),(1632,129207784399002),(1633,1085481871218172070),(1635,96768768655499),(1637,1080963972637270070),(1639,193521630584920),(1640,73146875099735434166681735),(1645,1134986279256858705),(1646,136355146809450),(1647,130303940485286),(1648,13356005721448725102634),(1649,14027415690),(1652,101167351849095),(1654,75264635363083714307678358),(1659,1121530463808970936),(1660,79172421288017),(1662,1630361895557619754),(1663,85772310077578),(1664,129204428857510),(1666,15436529754),(1667,101167352135833),(1676,914334090999971996),(1677,500184299868763656465291255862),(1678,3948017612971301068825),(1679,123615100178949695544115210),(1680,102815746990234),(1681,8670811983992216232071),(1683,869298093987963025),(1686,18777373889419200718953653516160606242),(1689,128658296979562),(1692,136903225057464),(1694,102816284008587),(1700,1040432681274720431),(1703,1135044011537268920),(1709,10469466139),(1711,9187564043226314096814),(1715,7181434955),(1717,481935743770910742),(1720,69520392784293677801554054),(1723,139104932995265),(1724,15436529779),(1726,12214755424),(1727,940906974040006873023993561147),(1728,16644980918),(1729,16643940448),(1734,12323478983612450865206),(1740,62128917282838),(1743,1441214007528095791),(1744,1441187618913443865),(1750,130307631538351),(1758,837770698042949747),(1760,37783101309056310873382959),(1761,842261101785858196),(1763,12987070839973862924305),(1765,1837524727892598790),(1766,252561531298705554139634548742),(1769,1121528813869990059),(1773,10035389077813222014983),(1774,53332488175633),(1777,68723436568605),(1778,3579082725450198745136),(1785,9335174030111171993776),(1786,1139547611231649980),(1795,166038134448166),(1803,129758144315567),(1804,15772238001),(1814,12483518599),(1817,1062946280492335165),(1818,1135043453593067613),(1824,15906332826),(1827,2629658),(1830,129206375235754),(1831,12550643851),(1832,136905372786877),(1833,1121528812595069073),(1834,129206375235771),(1837,9187527987483609186358),(1838,131951059804241),(1840,106115422945434),(1849,58830382391325),(1850,139100771729547),(1854,8486475166888049688710),(1858,16617195810013112862227187352484405254),(1865,58829979566106),(1866,9298239962829606625341),(1870,4169401060404111015983),(1873,16644489306),(1875,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1966437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39740b6814d025d 0x11c09980f1023a 0xfcc026801301fa 0x15cc0068c11083e) (w 0x42400f85f50ac6 0x2574097404786ce 0x36c61d817b1cba 0x8ac1028243008e)) (q (w 0x38b400184d301ba 0x1ec2c38b0f097e 0x3460883f3083e 0x2842fa85630a96) (w 0xa401a800b073e 0x424026800f0066 0x7140e4802f1332 0x3412023c013003e))) (q (q (w 0x1ee69980c107ce 0x32406ec4651a09 0x1e7a03dc07b01e3 0x1ec099c7fb0a2e) (w 0x9147298b7b07a6 0x30442b183f3008e 0xd41cf80a10bea 0x3c0198029005e)) (q (w 0x7140e4800b001a 0x7c02680130212 0x30ec729807a8053 0x4bc06e8c4e8067) (w 0x1340098c3b0066 0x7c2fa856318ea 0xb02019c4bf0212 0x304400680c71856)))) (q (q (q (w 0x4c01983f30a92 0x42400f85f50ac6 0x2ec6cf82ee8067 0xb9c10181fd0816) (w 0xd604185e302f6 0xd44ae8b2f0d2d 0x93c0b98214806b 0xd461f8e531406)) (q (w 0x1a2c32688c311e6 0x123469986930d12 0x16245be84451876 0x1340098003085e) (w 0x17d42b1854b18ea 0x30c12a80330212 0x7c60888670a92 0x327422783ea806b))) (q (q (w 0x21a43448185030e 0x30ec1e7866f1242 0x62c0444047987e 0x2e4c0968be9054e) (w 0xde44fc80470086 0x10b414d835b06fe 0x31c01a8593019e 0x954061800d0022)) (q (w 0x4c1f985491822 0x158c2a58029009a 0xcc084801f0bea 0x2240088c10808f) (w 0xfbc1c58405084e 0x84a03dc1270316 0x19c1cf40a190ce 0xfbc0438130819f))))) (q (q (q (q (w 0xd4c04181c30792 0x21c1f740dd8006 0x109c055838b1ae2 0x300409180d71822) (w 0xc06e835900f6 0x326c2228c750026 0x10c5f480cf0142 0xaf42c3804d0052)) (q (w 0x42400f85f50ac6 0x356c49d83c080f7 0xa9c07485b504aa 0xa6c15e807b12ba) (w 0x7c2fa85630a96 0x26b203dc04d0212 0x18447986890202 0x4ac030c5fb106e))) (q (q (w 0x257402c86731276 0x14941e9803280b3 0x10c64d82451986 0xa40268059042a) (w 0x16600f85f50a96 0x90411181fd0649 0xdc4055c043057a 0xa4026895d00b2)) (q (w 0x42400f85f50ac6 0x36642af83ea80b3 0x30fc06bcc3b0312 0x122c51a80c881bb) (w 0x17d4099854b008e 0x1494276804d003e 0x93c1e983250b0e 0x31d400980dd078a)))) (q (q (q (w 0x2ac02c804d0612 0x42400f85f50ac6 0x11c07840dd8052 0x37461d816907be) (w 0x1643b1804d0026 0x440444047803e 0x300406d80dd801a 0x30c2a440e98332)) (q (w 0x4c40fe83f902f6 0x90c03e80870446 0xca078c0a10006 0x1ec08e88ad1cba) (w 0x814101824502f2 0x3a400f85f50ac6 0xa45f480a101e2 0xc0848059008e))) (q (q (w 0x330c72e811c80f7 0x47c456803307a6 0x7f40ff817902f6 0x3c4074807b0446) (w 0xa40018be90142 0x42400f85f50ac6 0x32c203dc04700b2 0xca074c0db0186)) (q (w 0x80c1058c670396 0x219c608869b083e 0xc0cc8c3b1802 0x7c2fa85630026) (w 0x10c074804700b2 0xd202cc10900f6 0xf740198c67083e 0x1647298c3b187e)))))) (q (q (q (q (q (w 0x158c023807b0086 0x4c0848c750bea 0x59c0ca4033803e 0x36343c240358332) (w 0x394c06b817e808f 0x1b44ae8193001e 0x7ac16180bb02f6 0x39840ec81e503fe)) (q (w 0xc01a89cb05fa 0x1bc00f804d0026 0xd608480e90066 0x1664e582fd1549) (w 0xf2472e804506b1 0x11600783d30a4e 0x212c4b8813f0e59 0x23a4434821b030a))) (q (q (w 0x114245815f0d26 0x7ac0368c3b073e 0x2ec0ec81fb03fe 0x1164ae857d05c2) (w 0x24842da8da1008d 0x57c34986890c9a 0x5fa023c3a70916 0x11c1e9852707ba)) (q (w 0x1141738203074e 0xd46e1895d00b2 0x13400980031c82 0x3a4019806f003e) (w 0xe4c68240358212 0x1fd2022ca991a66 0x3ec1604047997a 0x3c19c83350a52)))) (q (q (q (w 0x22140608e5304a2 0x1bc1ef83dd187e 0x4dc0228c3b07a6 0x1340098109006a) (w 0x134201ac033003e 0x110c1ac811900f2 0xb741f7800f0792 0x22401680250062)) (q (w 0x8141018243048a 0x102c114822b0482 0x326c05b81e5073e 0xa401980350086) (w 0x13400981090006 0x11c2f7400f803e 0x1554442401f904a 0x4c00780258bea))) (q (q (w 0x39c52f89548053 0x4c08480030a12 0x29aa019cc1d001e 0xcc01440358296) (w 0x28ec11a885c8053 0x17401e849d0eda 0x5ec09b889c8067 0x28ec11a85d903ba)) (q (w 0xf4173849d0eda 0x356c118404580ba 0x1a422a85b50256 0x80c0fe81af0446) (w 0x13602e82e7061e 0x333a01ac03510bd 0x1fcc5848c9d0862 0x2b8c3f387ed0fde))))) (q (q (q (q (w 0x23d433688bb1102 0x11fc3d94059806a 0x1643de87b50f76 0x1da02cc05d0eda) (w 0x71c0748e2d02f6 0x4c08482250086 0x16bc103820d0402 0x1b60078003009a)) (q (w 0x424074817b069d 0xa402685af041a 0x1be050800f0006 0x29ac0a58e931475) (w 0x341c29f842d06b6 0x5ec0bc8121023e 0x17642da40798006 0x2843b6806f00f2))) (q (q (w 0x83402c85ad00ba 0xa41ff804d0b5e 0xc009800f0b2a 0x1b40218c2080b3) (w 0x80402e8059044a 0xffc02685af040e 0xca02cc00f0006 0x3a466f80bb008a)) (q (w 0x81c02c80f500d2 0xffc02685af041a 0x3c00981090006 0x3c00980250052) (w 0x2f542108d2c804b 0x256432286890a32 0xa61ee85ff106e 0x3c01280030145)))) (q (q (q (w 0x3c00183fe804b 0x1161ee8a988067 0x1022026c2b70fcd 0x4d202cc1531852) (w 0x3c01280330136 0x5f2007c0030026 0x2a62009c0db0332 0x18da012c7fd19f2)) (q (w 0x3a8c7538cdd08ca 0x4dc12f89190067 0x1194315406985c2 0x3a8c7538cdd00db) (w 0xe4c012406f81b2 0x1a203cc7e70ff6 0x14f423c809b092a 0x23fa034c003001e))) (q (q (w 0x1e143f787b30506 0x377203dc5610fea 0x97c03d8c7d0bd2 0x90c03c8e5d0456) (w 0x26f4222801280f7 0x1ac505835306ae 0x1ec24a8e1900b2 0x11ac1f18243040a)) (q (w 0x97c131833b18b2 0xc007853d08f2 0x16603482e1026e 0xeec68c87730025) (w 0x110472683b509a6 0x16442c78b7d087a 0x17c6714013857e 0x13fc107852709d2))))))) (q (q (q (q (q (q (w 0xeec505407b849e 0x17e106805f09d2 0x13c2128423006d 0xd4c3b189bd0116) (w 0x1ac5058d190cea 0x30ea01bc04305c2 0x341406086891b8e 0x67441b8c3f189e)) (q (w 0x3ec0168c290152 0xd541be80db085a 0x16344de83890a3a 0x395470c84e916fa) (w 0x4c03d805f006e 0x150419d8495038a 0xb8423c825f04c6 0x14f402c804300d2))) (q (q (w 0x1fba009c003001e 0x17a4232858d0a66 0x1a24246848b085e 0x17fc41b804712b2) (w 0x1952016c1851532 0xf7441287ef08ca 0x105c025402d805a 0x200c3c387fb0ffa)) (q (w 0xb601680378fce 0x10f415f824f1405 0xb452d8cf70992 0x16402180130c86) (w 0xcec170813700d2 0x14f423c825f091e 0x122a009c003001e 0x33742328cfd08a6)))) (q (q (q (w 0x24641e98ea71d46 0x2462016cc910a4e 0x119400f404f80de 0x61c45b83eb193a) (w 0x7e47a866d1176 0x36640238ce10bd1 0x32a427880df08de 0x12fc1ee808d1cc2)) (q (w 0x1fbc67e881880b3 0x6b425d86a900b2 0x7c31186bd0436 0xd8c016804f006e) (w 0x5c32180430176 0x80416c81fb03d6 0x4c0ec81ed03ca 0x98c2a0848f0676))) (q (q (w 0x3c29e847904be 0x2ddc0b140138006 0xafc1d3806f003f 0xb6007895d091e) (w 0x110c2c6806f02d5 0x19d40b083ef0792 0x88c067802f0962 0xcec01680431332)) (q (w 0xb9c12f8263091e 0x82c104820305aa 0xc0c001853d08f2 0x3c321801305fa) (w 0x3a8c0cf8032805b 0x14942088043074e 0x190c0168c910a4e 0x80c16a82e704be))))) (q (q (q (q (w 0xc29e84790416 0x3c00982fd0606 0x1a4c3268c76805b 0x2554154805b10da) (w 0x218429384d2805f 0x16442c7843d0882 0x2ec15f83a7005e 0x12544af80990086)) (q (w 0x80c105895d005a 0x4c17382fd0606 0xc29e825f08f2 0x397454c4013801e) (w 0xa540ca83a7141a 0x158c2168589088a 0xd4c1ab854706ca 0x282c67f83f90a4e))) (q (q (w 0xe34035867519c6 0x80c105895f1852 0x17c17382fd0606 0x4d40f6849505ba) (w 0x4c54481370006 0x1840c2402d801e 0x7ec0528924805f 0xb7404781d903fe)) (q (w 0x152c01782e71212 0x2ec15f8195003e 0x257401681370086 0x2a246148003026a) (w 0x152c017401f8026 0x19d417383f90a8e 0x7c0f28d3d05ba 0x4d44ae802d026e)))) (q (q (q (w 0x4c5448c290006 0x280c633401f801e 0xb741f8804303f6 0x132455d82810802) (w 0x2343f7402f9ca2 0x17a44ce895919fa 0x60c0c085fb0bfe 0x10b41e480df07a6)) (q (w 0x133429d855706b2 0xc6338591097e 0xde321848f0676 0x1a4c0d688e90435) (w 0xf4c2c2848d0976 0x2df420f83c90a8e 0x2ec15f8037085e 0x79410081ff0086))) (q (q (w 0xe7c16e836303b2 0x7c72783030a9e 0x2a2409b833b005e 0x190c0018013026a) (w 0x55a00fc00f005a 0x1d8c639402f8b12 0x16340a983f7099a 0x2a24001854d0a8e)) (q (w 0x24241cf833b0c86 0xbf416e81ff0402 0x2d9201bc907005e 0x16621684bb0c5e) (w 0x153c1e4895d0341 0xd6c1b0836306b2 0x14ec2ab858700b2 0x7ec648802f006e)))))) (q (q (q (q (q (w 0xb741cf820103fe 0x241c17e80431212 0x2a2419d801f08d6 0x190c0018013026a) (w 0x4dc019800f005a 0xc00981351512 0x2aec3fe401f805a 0x1344ce83d314aa)) (q (w 0x1f9c021804b0bf6 0x25743ab402f8ff6 0xb743fe82e70606 0x246401781e50802) (w 0x190c5448137091e 0x4d440187e7001e 0x7c3fd87870006 0x2bf200fc02d0026))) (q (q (w 0x5fc55d8481086a 0x122c64e848907a6 0x20dc4948689192e 0x257432f81850bf6) (w 0x93402180bb007a 0x7c02e81710a9e 0x4c09a8a89026e 0x3c01686430006)) (q (w 0x7e4ae83710027 0x2ac15e84b10b25 0xa9422a402d888a 0x14a2019c525005f) (w 0x4ac01788371442 0x904009805d0962 0x3c321802d12ba 0x1154647823e806f)))) (q (q (q (w 0x2aba025c22303b2 0x12a02cc41f087e 0x904009805d006e 0x7c0078643005a) (w 0x1bfc68e86ee803f 0x1e9201bc6ed0dca 0xdc6ee83e70296 0x336c3518a98806f)) (q (w 0xdc2f484650726 0x1d46ed835e8097 0xa8448085df0ca6 0xe5c1c8846d086e) (w 0x24cc1e7848b091a 0x20dc2f0866b0d12 0x1c5c42583df0bfe 0x1fb43fa87850dee))) (q (q (w 0x129402587c50fd2 0xc243ba8a8b00b7 0x4c321801f02b6 0x26200fc00f00ba) (w 0xf4c55d405f892a 0x2c5401281330586 0x17418487751516 0x359c3f3879f0296)) (q (w 0xb448c40258ff6 0x1e7c012895d082a 0x90402f8643003e 0x7e009805d001e) (w 0x1fec29181dd04b1 0x33f2012c7e70f3e 0x66c355402d83ba 0x1d8c025402d805a))))) (q (q (q (q (w 0x95a030c05d08aa 0xb42f480370ec6 0x9402e831300c2 0x95c3b1805a805b) (w 0x1fb43fa879d0826 0x123c3218025005a 0xdea016c05d0626 0x2acc06082f30ec6)) (q (w 0x52c02e84651bba 0x328444085fb189e 0x174682805d1876 0x10c05d802d092a) (w 0x7e009800f003e 0x17ec6ad82e70db5 0xdc422a8191048e 0xde4ae80dd0256))) (q (q (w 0xb0c0b184150f3d 0x12d4216842f0252 0x13844cc8275161e 0x90402f8643006e) (w 0x3c2a0853d04aa 0x1740098265018e 0x30fa01bc95d003e 0x76427484ff193a)) (q (w 0xe34464868905a6 0x4ac1b485fb106e 0x30ec6508d5b12ba 0x10c05d802d092a) (w 0x7c12a800f006e 0xb201bc05d0026 0x89450580bb09d2 0xc8c0ff820d0106)))) (q (q (q (w 0x5ec2f180dd031a 0xdc184876302ee 0x99400880cb0186 0x4c0078003003e) (w 0x46c216401f80ba 0xd64161812906c2 0x14ec2ac8643064a 0x37d4281850d040e)) (q (w 0xc2c46e85af0b5a 0xcec001805d003e 0x12c4019401f801e 0xc3c0fe820b0446) (w 0x5ec017402d8c86 0x2141f7838b022a 0x10b4077867515ba 0x89425884b5037e))) (q (q (w 0x14ec2ac844306b2 0x1434100820d1936 0xb42d785ad0a12 0x190c00980430676) (w 0x2fec001800f07fe 0x2f14290402d8006 0x20406684ef16d6 0x1e2019ce5d02da)) (q (w 0xde3f3879f0296 0x1ecc3dd814b0ac1 0x158440f405b8f2e 0xcc030c7f50d46) (w 0x90c01b8e5d00b6 0x3a8a019c22b048a 0x1bdc5e287ef1922 0x1a63f6879d0f66)))))))) (q (q (q (q (q (q (q (w 0x1be1f3886f0ac1 0x16c03788730f49 0x1a4232848b0d16 0xda02dc1cb00c2) (w 0xde02d813315b6 0x2e645cb829d12d1 0x1aac234864d0cb6 0x13741ed83d70eae)) (q (w 0xf4c29389ad0ffa 0xe4c3a987c90fee 0x13440182ed0ff6 0x1e1c3cf87b50296) (w 0x62c594405b8fce 0x32941c983fd026e 0x21cc3dd40619552 0x1a2c46180610f4a))) (q (q (w 0x186232848b0d12 0x1a2c64888f31afd 0x19d2034c48b1d46 0x1f45fb81790216) (w 0x1a43ce406f8316 0x1a24461869700c2 0xa146f140618916 0x1e3c40c87411ad6)) (q (w 0x1b6405e83dd0f4e 0x16c03083d30a4e 0x1bc4ae8033006e 0x190c24780370d02) (w 0x280c01740618066 0x3bc216843f088a 0xcec098806f07f2 0x326c0df84b50962)))) (q (q (q (w 0x190c001803300c2 0x167c34b402f8086 0x24ec2fd892911e6 0x25742da812b08aa) (w 0x33741c984dc80d3 0x185c377406f9d46 0x3a8c48a8cdd04e2 0x10b41f980c91232)) (q (w 0x47c08981210b26 0x2b74034817b02f2 0x12c425a802f01ba 0x8041068c9b044a) (w 0xcec001806109da 0x10c01680330c86 0xbe0078013003e 0x46c08b8add1801))) (q (q (w 0x163429d842d01de 0xcec0018445115a 0x14940278043001e 0xc4411184b1096a) (w 0xcc01781fd0416 0x3c2478643005a 0xb6021801f0026 0x341465086130181)) (q (w 0x39740b6402f8102 0xe34017404f8df2 0x80c70c85af005f 0x17c2558243040e) (w 0xc021802d092a 0xb600f8013001e 0xcc2748495005d 0xbe12281fb040e))))) (q (q (q (q (w 0x3740348add01d9 0x82c100820d044a 0x17c321803709da 0x66419d802f00c3) (w 0x1c5c2ed87b2805f 0x123c012804b0f0a 0x3042328ddc8097 0x1e6682814b189e)) (q (w 0x12a03dcc3b0642 0xbc05d807b092a 0x7c0168013001e 0x106c1328bb0805f) (w 0x8340be8bf701b6 0x190c10a80370416 0x664009800f0006 0xbc1c2822b005a))) (q (q (w 0x1e46504037803e 0x3c01b84951876 0x18405d40378026 0x664017822b006e) (w 0x7c009800f0676 0x160434f402f805a 0x7541b684c711e6 0x1a2c1978047093e)) (q (w 0x333c6208b23021e 0x1ed447d80d2806f 0xdc3f388030f3e 0x112c2a580378ae6) (w 0x30c2168547085e 0x2041fc84a5017e 0x158c21780368097 0x3142a3842d0a96)))) (q (q (q (w 0xd5c025817b0196 0x14a4287808106a6 0xc0348bf7013a 0x82c27684a5005a) (w 0x326c25a84b1041a 0x804112813107f2 0x190c3408013003e 0xbc007824300be)) (q (w 0x21a41c9860c806f 0x146402386bf019a 0x1c62025c3dd16d6 0x12c3c387b50bb6) (w 0x2fdc04e85290102 0x12c40988069006e 0x8041068c9b044a 0x4c00184ed0416))) (q (q (w 0x190c340802d003e 0xbc007824300be 0x5c04e8bf6806f 0x10445f28cc703fa) (w 0x1494293807d0962 0x190c340833b042a 0x11c022404b8486 0xa8c02040458d46)) (q (w 0xfac38b87b3030e 0x1b4020c7850f3a 0x16c030c045019a 0xc01b804b0102) (w 0xb400f8013091e 0x3c017824300be 0x1e7403687a4806f 0x39452186aa8097)))))) (q (q (q (q (q (w 0x1eb440f872719fa 0x30ea02dc7f50f2a 0x17e2478025092a 0x341465086171871) (w 0x242c02d4069989e 0xa0435384f480b7 0x33404084650726 0x125402d80610082)) (q (w 0x2ec02f848f00d2 0x4c007802f006e 0x2212017c01f005a 0x1ba01bc00307fe) (w 0x17ec2d7899d09da 0x39441d884505ce 0x3a8c3d587930296 0xad462080d88083))) (q (q (w 0x1df405c846703b6 0xe4c02084390ad2 0xb247518cdd122a 0xffc2478037092a) (w 0x7c016802f001e 0xffc48c80030026 0x2c72016c003005e 0x2ec017cadf1b5a)) (q (w 0x159c3fc8495004a 0xffc162848f1002 0xf742bf803c806f 0x1dc46282b51032) (w 0x14b4321802f0176 0xdc1ff82c504f6 0x2e2020c5670006 0x27441c6873d08ce)))) (q (q (q (w 0x159c02084951722 0x16e00180370872 0x129401788c50175 0x17e13d8643103a) (w 0x2e418b858b0091 0x1d142d784670406 0x2e444e88503071a 0x14b402d805f092a)) (q (w 0xc01b83ff058a 0xe4c15a829e8093 0x125401787a500ee 0xffc16280490eda) (w 0x6e201bc003006e 0x1dc0ee82b50926 0x159c01787ed0176 0x1fcc1598bdd1116))) (q (q (w 0x14b401b879d0f66 0xc1ff82c504f6 0x1c944f88040805f 0xffc01787170e22) (w 0x185c393402f8006 0x1c6438987170e22 0x336c1ee8684806f 0x52c1788a9907a6)) (q (w 0x391c5cc40418456 0x8ac0a580411006 0x90c53a804e8083 0x1f0c05d84650956) (w 0xe34020803d0f6a 0x10626c822b1c32 0x11942558c9d02dd 0xf43da87c30176))))) (q (q (q (q (w 0x10cc27b80288093 0x1a246678c9d086e 0x2f5c10c4029906e 0x10dc21984ad0cb2) (w 0x2ec1e9848d079e 0x20425584ff0a4e 0x1d7c40688170052 0xb2c26c84210c2e)) (q (w 0x17fc33586210296 0x20dc3228bd50d12 0x84420740299102 0x21ec12a8051149a) (w 0xb3c027c29b03a6 0x2e64069885f05a2 0xa43fb880305da 0x1914344804917aa))) (q (q (w 0x17ec41b88f51192 0xdc26c80411102 0xa60a5802f0c86 0xf7c3d387730ddd) (w 0x1262458c9d07a6 0x38c0c28e850161 0x146a028c869030e 0xf3c0d584a70472)) (q (w 0x61c0c280e317a6 0x2ec25587a707ba 0x25644798bcf00a2 0x1a2c32688691242) (w 0x12434986890d1a 0x1eb43cb87a308ca 0x1e7c3a587990f42 0xbc32180370052)))) (q (q (q (w 0x2f540278b988053 0x217c16882cf172e 0x20dc47a88c90c8a 0x190c26c81850bf6) (w 0xf2a024c2ed0fd2 0x15442e1847108da 0x2f545cc829b03a6 0x20dc3358645172e)) (q (w 0x61a027c2ed0bfe 0x74c0d585bf01c6 0x78202dcb971732 0x16f430c862d04b6) (w 0x61c07185b30b7e 0x6c448f405f89b2 0x1864316825b03c2 0x17c0c380e30b7e))) (q (q (w 0x136402d864510aa 0xe641e8405b85da 0x17e48f84ad079e 0x333c030c437075d) (w 0x1f143a887ef0db2 0x18424640698fd2 0x17c115852707a6 0x1a425584ff0176)) (q (w 0x191432589211176 0x2f2c332805b17aa 0x51c027818701c6 0xbb43f980490286) (w 0x1e743d9888b0fd6 0x1d443e287e90fea 0x9ec29680290fce 0xbc321803709b2))))))) (q (q (q (q (q (q (w 0x29041ae87f28053 0x19340ae403785da 0x185c6bf87ef0dc2 0xde30382ed006e) (w 0x76404f829b1599 0xcc6638223191a 0x10f45514049837a 0x121c0dc804f9ca6)) (q (w 0xbb402480bb1b82 0x17a42328e350f66 0x129413d852d006e 0x1e9c02786ee806f) (w 0x1e943d5804b04e2 0x123c19d80370f3a 0x1144124037892a 0x2ec6d680331922))) (q (q (w 0x14b401b867b1056 0xde24a84a504f6 0x137a022c03315bd 0x9543228295106e) (w 0x15e438b86a1154e 0x19ec01e82ed118a 0xbdc028404984f6 0x119420c85790d26)) (q (w 0x1e643d08711098a 0x12e2b9879d0e96 0xbb42bc80490bd1 0x2ec01e867b0096) (w 0xdc2b982c5008a 0x1254252827b0a5a 0x6f40198b38806f 0x52c17680bb016a)))) (q (q (q (w 0x200c3cf87b5004a 0xa424a80370fce 0x1152012c48f005e 0x4940bd85b500e2) (w 0x7fc0fe8363085a 0x331c111801703b2 0x98410985a90066 0x304c5f4853d0a82)) (q (w 0x12546d681bd11e2 0x3d4021833b0006 0x1641aa8e7c8053 0x9842a386b70ac6) (w 0x9401480f507f2 0x3c009801f005a 0x23d44408a6a805f 0xce07a86b7006a))) (q (q (w 0x10ec1ad866d0d31 0xa2c47b842d006a 0x110c019853d0a82 0x19d409888990a0a) (w 0x88c11281bb005e 0x7a425580f50676 0x9402180290c86 0x4c007801f005a)) (q (w 0x1f9c5bc87ee805f 0xc6c1c680410c8a 0x12ac017822b1c32 0x9402180290c86) (w 0x3c009801f005a 0xaec29e8cec805f 0xce07a80430d6e 0x1f04017c2ed005d))))) (q (q (q (q (w 0x12ac019882b0f56 0x9402180290c86 0x3c0168013003e 0x21b4017876c806b) (w 0xa432184ab0066 0x4c00f80250086 0xa4533800f005a 0x4c00f802d004a)) (q (w 0x732017c035001e 0x2240688123023e 0x266444c85eb002e 0x16bc14a8c7f0406) (w 0x140c29e853b02aa 0xbc4f08b9113a2 0x10c07a80290c86 0x4c00f802d004a))) (q (q (w 0xe007833b0006 0x8b2007cb970f39 0x356c4dd401380ce 0x960018910803f) (w 0xa664883bf13dd 0x3342016c2330161 0x8ac719402f801a 0x2eca019c31d0632)) (q (w 0x7943194035846a 0xc00440378376 0x862022c56d0083 0x12611b851b03a2) (w 0x30f2025c21f039d 0x3cc150404f8cce 0x1660df8d2280a3 0x15d202dc1bd0c65)))) (q (q (q (w 0x12fc431405f837a 0xc41f084bb079a 0x90c481838d0de2 0x8ac43582031c32) (w 0x1ef40de87b10446 0x16e02e81f300b6 0x97c02d82931225 0x7cc02f805d037a)) (q (w 0x6f470c822280b7 0x12a02fc93900ce 0x18661e804b897e 0x3dc02e805f11a5) (w 0x7d404f405f91e2 0x1740de87b100be 0x321c4ff405f98fe 0x19e0de805d0446))) (q (q (w 0x19c0fd82071239 0x10b2033c05f092a 0x9a2034c4af1952 0x17c49c824301ba) (w 0x34040fd805b00ce 0x16e02e8765037a 0x16c3dd8c6307a1 0x1743b283a506b6)) (q (w 0x1ad429787c280bf 0x17c49085ab0f6a 0x244c2b285871156 0x87456f8cdf03fa) (w 0x1eec0de84a504f6 0x126c45484bf0012 0x2fa402e876500b6 0x17e02e8765037a)))))) (q (q (q (q (q (w 0x1ef4378804f0571 0x88c11582450486 0xe9425f835b00be 0x1d940de849b1152) (w 0x13e001805d00b6 0x16e1768af1172d 0x17e23084631201 0x19e4e489391221)) (q (w 0x1d143f981b71231 0xa0c341406d903a 0x2f0c60d87c100da 0x42c3c98d810456) (w 0x1ac0a880631272 0xe1c5794063804a 0xa6c31984bf1046 0xc467480870976))) (q (q (w 0x88c1158ba50d9a 0x84449c81bd009e 0x3602018c063004a 0xc601880638006) (w 0x180c24d820317c5 0x6f41118ba50d9a 0xc401280631392 0x304c101890280d7)) (q (w 0x19ac030406d8fc2 0x37c0c385ff12b2 0x195c41183e100da 0x1c1411581bd0016) (w 0x19c0de8223010a 0x186031806b0062 0xc40308bbb1109 0x1b32030c1f30063)))) (q (q (q (w 0x321a031c087010a 0x24440f88017043a 0x18424d87e10062 0xe04880dd0006) (w 0x2fca033cba51b01 0xc411080670606 0x1fcc7398745029e 0x1c140318061103a)) (q (w 0x1ee2001c8010006 0x61a018c03d009e 0x126a030c3df0c62 0x14b41fd40638a5a) (w 0x1ae296849880cf 0x2e12036c52d136d 0x14b4348406f8a5a 0x1de296855c80e3))) (q (q (w 0x2dfa03ccb3b0011 0x14b46c0407b8a5a 0x20663a800880fb 0x2e7a041c52d0995) (w 0x14b418a40858a5a 0x22e2968d4e810f 0x22046c52d0559 0xecc00440998786)) (q (w 0x26e2968c688013 0x122a017c52d005d 0x1e1c3c2878d160e 0x357c03e40a18ada) (w 0x296222807c8147 0x1a2446189f70f19 0x3954054c42f0912 0x2df41db87870f0a))))) (q (q (q (q (w 0x1f4396878308be 0x26e0f2809a8157 0x14c44618af70f09 0x11d46228abd0d12) (w 0x10bc04d879505f2 0x21205ec7870e5a 0x2fe1808abf0402 0x1e0c05e846b0efd)) (q (w 0x8ac014878e817b 0xc043bf88e11b3e 0x1224349864d05ce 0x16bc28080a88183) (w 0x1e142338d790182 0x2f405d80ab085e 0x1cb43c3878316fa 0x21a460287848153))) (q (q (w 0x2a43ca8c450d26 0x1f4396842f0f0e 0x1cb423387848153 0x4f407f8a088157) (w 0x193443485f70632 0x1c3c05584890d26 0xbac217807d088a 0x1e1c054877d0e5a)) (q (w 0x1e0c5be807c8157 0x3061a98874817b 0x30e01482491abd 0x30c3c784c10f09) (w 0x2a43be878d00c6 0x1e0c5be872d0f0e 0x35e4055877f00fa 0xb4c53184da8157)))) (q (q (q (w 0x1a4c34485cb1186 0x29cc23385370912 0x10bc28087850282 0x1cb43c380a90efa) (w 0x2ac3c1807d16fa 0x23cc3b487848157 0x1a2434585cb1186 0x2ac3ca8c450d26)) (q (w 0x2a43be872d085e 0xf1c57d40a98f0e 0x2df421e847b0b5e 0x346c05d40ab860e) (w 0x2fb43c7838d1b3e 0x167c3bf85310cee 0x119417382ff14b2 0x1a4c326807d1af2))) (q (q (w 0x30e20c868b11e6 0x31626783e91479 0x14240628b0d0569 0x18c051878e818b) (w 0x75c139863e8147 0xf7443b8d9f006a 0x31e66786930c9a 0x23a449083f5079d)) (q (w 0xf4c24686930d12 0xa427e822b0cfa 0x10bc3c78e5b0146 0x1f43b080bd0f0e) (w 0x12ea051cd790ad6 0x8ac5d984bf1812 0x1a4c47483dd0ec2 0x11cc3bf40c9999e))))))))) (q (q (q (q (q (q (q (w 0x10bc25f8ca9006a 0xc2469340358a22 0x6b410c82350efe 0x23a43b080c90976) (w 0xd42118ccf0d26 0x35e43b080a907de 0x28c3c383dd0a22 0x224425d40c9885e)) (q (w 0x2ba053cbf5014e 0xd6c25d8bdb1122 0x2c2053c0a7021e 0x29c0c7877f046a) (w 0x1d243c4807f006a 0x1a4c1ee83530f02 0x12201ac42f199e 0xddc029807504fa))) (q (q (w 0x8dc04a80971266 0x32401a86ed0906 0x23a42f2892112b2 0x333c34986890d1a) (w 0x2a40ad842f07ba 0x1d8405e83a10f0e 0x28c03e84450ae6 0x11ec05f40359af2)) (q (w 0x4dc5f1878c8093 0x1e14503827100a7 0xbfc37680490f2a 0x153a024c787031e) (w 0x1666428be300b2 0x12dc25f852f1cb5 0x256402c878d00c6 0x35e4061868d16a6)))) (q (q (q (w 0x1663c284190ad6 0x108c02c809b0f29 0xd43c380a9085e 0x304024819900b3) (w 0xd405e80a9085e 0x30c0294049814a 0x1e143768a0704e2 0x111405580590f2a)) (q (w 0x1e1c0548783085e 0x30201ac049006a 0xd601a80bd014a 0x10643ca81651995) (w 0x281441b83d30d12 0x10bc0a58d791102 0xd43be80bd0f0e 0x13a01ac07d0f0a))) (q (q (w 0x4c2d74049807a 0x1ebc4c08d9e8027 0x7640ee8799169a 0x6143f1813709c6) (w 0x267447a864513d6 0xcbc30f8623109e 0x4dc165404f8666 0x76444387991742)) (q (w 0x22029c04f042e 0x12a400387810aca 0x61428a8287026e 0x258443486b5030e) (w 0x1f8c27789eb0d56 0x221c10c879900a6 0xcfc199832f009e 0x4e2003c341067a))))) (q (q (q (q (w 0x1f3a004c331065e 0x1f8a027c0410ad6 0x8d400487d71be6 0x1f7c07589290456) (w 0xf442b2866f0cd2 0x1ebc020832f065a 0x1e0402787c900ba 0x442004c7c5008a)) (q (w 0x2406f832f065a 0x1ebc11a80068013 0x1e022878100ba 0x13b40d68e071921) (w 0x26743eb85cd185a 0x19a400387df11d2 0x18c1e885650cde 0xcbc19680090fa6))) (q (q (w 0x146a003c04f0082 0x267435a84e31886 0x20cc1ee86691242 0x15943ef8c2d0fae) (w 0x1f24199832f065a 0x18c45484bf037a 0x1143c0804109b2 0x2602780070ece)) (q (w 0xcbc196866f07a1 0xc741158d0080a7 0x61c06f8c130536 0x1e040de805d0f5e) (w 0x13c0038767008a 0x21a432680090fa6 0x15ac018400780a6 0x2602280410efe)))) (q (q (q (w 0x347a018c1490309 0x3732027c00701c2 0x2cc010836d00ae 0x310420e810f140a) (w 0x612010c00707ba 0xa3c3d340539092 0x1934019800880af 0x261c03840338cde)) (q (w 0x2c1c2104059990a 0x1fac40282a107aa 0x149c4084071800e 0x1c45a28c4107a6) (w 0x641c9871d0b82 0x794558880f0086 0x7ec7208a891982 0x1d543e88d211c9e))) (q (q (w 0x1c3fc87eb00d6 0x5240a287a30e7a 0x35e43f5814b027e 0x7b40424019826e) (w 0x6542e940718606 0x1b2404783870366 0x39541c6839b168a 0x108c52e84bb1122)) (q (w 0x10c02e87fd085e 0x1ac1a9878f051e 0x1b2203ac0410772 0x275c4b68e550736) (w 0x1041dc8075085a 0x275c5f740758f1e 0x192008c01112da 0xa642c683590ab6)))))) (q (q (q (q (q (w 0x1ac4eb84af06c2 0x1b240fb8b7d0082 0x1d45be842d0022 0x1043ec878f03da) (w 0x1942008c0410ada 0x11945058979026e 0xfcc033882506ae 0x12ec26680690c72)) (q (w 0x70407c8293097a 0x15b44bf878f06c6 0x1f6402087ef0ffa 0x2b0a005c00d0016) (w 0x25e474a85fb0a62 0x209409b85a7030a 0xb940328ab0801b 0x1f644128465001a))) (q (q (w 0x15ec0398e74801b 0x21e44bc83f30022 0x345d081370b4e 0x1fbc3fe878f03da) (w 0x2e020800b008a 0x1222006cc7b1031 0x22fc5cb401190f2 0xc4027404588ca)) (q (w 0x1c2e040658306 0x1a6003834a80cf 0x2402039c0070cb1 0x1c3044075800e) (w 0x21600385b280ff 0x13da047c00717a5 0x1c1d54095800e 0x28e00380b08137)))) (q (q (q (w 0x16e2052c0070541 0x1c01640a7800e 0x17e003805e805b 0xf2003c00700a1) (w 0x174024403d80ba 0x122c23180a48093 0x1a8c54d4051891a 0x20400b4047808e)) (q (w 0xe9451581f88103 0xcd433a856d0f06 0x7e2054c017066e 0x2a404083a500f2) (w 0x5c19b83350cea 0x235420c80c680f3 0x10b43f0842f063e 0x188c06f88bb0aca))) (q (q (w 0x1a54343821b0b76 0x25140d683350672 0x2ec02e88d3058e 0x56c33a8335074a) (w 0x30143e340818f8e 0x6b410d862311ea 0x76404086cb128a 0xe9405d80790132)) (q (w 0x20633a8017066a 0x19d419a81e5182d 0x5e0408079002e 0x5c359856b0081) (w 0x5604f8c7f002a 0xaa00bc9470011 0xc74667827306e6 0xae32286890636))))) (q (q (q (q (w 0x1e60318b350ef5 0x16602c84b11219 0xac40148b7d0745 0x7ec10182e08053) (w 0x36f414d80528103 0x237a04cc1bd0456 0x6f4596409f83ca 0x36f405b89d48153)) (q (w 0x36f2055c041052e 0x212057c1ad0536 0xad439e4085828a 0xad43a240b19576) (w 0x1042b2856b0162 0x205c55d882a8163 0x1042b2856b0162 0x274458f80788163))) (q (q (w 0x4441280798082 0x15943ec882312fe 0x117c23380b10082 0x612008c4890832) (w 0x2de2b580b38032 0x117c23284670161 0x14d45678d208163 0x2e45f681370f56)) (q (w 0x159440e8393194a 0x2c460287450ee6 0x1042b28abb0e0a 0x38c0278dca8163) (w 0x15c400581870a56 0xc402e80090ad6 0x1042b288230eb2 0x2dc05881850173)))) (q (q (q (w 0x21a449088c312c2 0xf6400886930d12 0x32008c04107a6 0x208c50285710016) (w 0x17400480410aca 0x2e24686891242 0x1bc20d8e510c1d 0x329c21e8a5b015a)) (q (w 0x360208abb0562 0x31ec1c686511039 0x4dc00687ab079a 0x2046e9406f8296) (w 0x1bc44986ef1a42 0x15ac09b814b0032 0x2814056c0410aca 0x2c624686891242))) (q (q (w 0x324205bc56b04fd 0x7c3a282511c82 0x15945028137027e 0x12343498869016e) (w 0x301437340b78082 0x21a400580b1016e 0x2e008848d0d26 0x4666788b50d25)) (q (w 0xb840f68c7b0e7d 0x28141738137003e 0x19341ee873502ba 0x333c34489210d26) (w 0x7041738bac803f 0x1e9425e815d1c9e 0x2ea058c0630faa 0xcac16f84ed1c2e))))))) (q (q (q (q (q (q (w 0x198430c835f03c6 0x19443a5804f011e 0x38c1c6835b0162 0x61c62083cf18f6) (w 0x17400480410ad6 0x2484474864d07ba 0xc434689590d12 0x4dc667869310d2)) (q (w 0x24008801f0296 0x461ee8a0500ba 0xf7400880191409 0x2e020856b0016) (w 0x4618e8103012d 0x304c49b84c90589 0x8cc11d80bb00ae 0xf3c06f835b0022))) (q (q (w 0x19342f2892100c2 0x64349868908a2 0x281c2468b450296 0x15ac07e800b07be) (w 0x2e02e80090082 0x331c0448037005d 0x2ec02b81bd044e 0x8ac119801901be)) (q (w 0x4140c281871102 0x24020856b10d2 0x24a008c09100ba 0xd7c2ff80390bc2) (w 0x11442ef8653030a 0x122c028839500ea 0x1a4c49983cf0842 0x7e1ef89310cde)))) (q (q (q (w 0x7c082823b0021 0x24020856b07be 0x2c21b843300ba 0x19040d182fa8023) (w 0x119423180a5000e 0x194c03a401f81c6 0xf3c1e6835f071e 0x7c24586891242)) (q (w 0x61c07181070632 0x193443480311102 0xf7449884370866 0x131c04a8a18803f) (w 0xac28d402f8472 0xd7c41b8005005e 0x1144329869d030a 0x122c03a807f08ca))) (q (q (w 0xf3c1e68c7b0842 0x7c33786930d7e 0x15ac1ee84370866 0x22c440740058aca) (w 0x7e0358811102e 0xd7c53e81490109 0xae21b805f0ca6 0x35242a982550a71)) (q (w 0x14c05d829b0556 0x7a4031402f8432 0xc602083a511be 0x86c5eb8bd503c5) (w 0xbc11580310176 0x11342288491003e 0x31ec1ad8023071a 0x19ac32283cf079a))))) (q (q (q (q (w 0x17fc41b86c10c42 0x407181870bf6 0x142b2856b0056 0x1194020805d0012) (w 0x17c30a864f00e6 0x10dc23180690d86 0x1d72000c00b0866 0x1d643748729018a)) (q (w 0x119c000874f0ebe 0x14008856508ca 0x10402e80090016 0x1a4c43480b88003) (w 0x2bb2011c6891242 0x1b9c3a2873f0992 0x6146028023015a 0x4421b85651682))) (q (q (w 0x174004800b000a 0x248434988690082 0x2cc000848b0d12 0x4245869310d2) (w 0x7a000c0410ad6 0x116c298838d0136 0x24a44798459194a 0x15ac00c80650bf6)) (q (w 0x207433c84488033 0x159407e8abb0e0a 0xb4c3d3401f8082 0x140c27481d903da) (w 0x26c00f8819104a 0x116c2988537071a 0x24a44798459194a 0x4403285fb1192)))) (q (q (q (w 0xf54052801907a6 0x240028001090a 0x2c219843700ba 0x86c11e40198082) (w 0x69415581e3063a 0x19145e781aa803f 0x61c2fd88f3106e 0xabc01d810c8047)) (q (w 0x179c5e780d50046 0x17f42f685fb11e6 0x8e0c388370c8a 0x6c1e88393003d) (w 0xbec13b810d003a 0x191401182db0632 0x20dc2f686210cd6 0x19c0c385fd0bfe))) (q (q (w 0x5240a2813f009e 0x1400880190296 0x1214020805d0012 0x186c21b843300e6) (w 0xf5405286410c52 0x1d72008c00b0002 0x443ac87551576 0x2c002800107a6)) (q (w 0x15942b5805d0012 0x396c63340018082 0x1e5403c872c800b 0x2e22f846508ce) (w 0x3f40008313057d 0x16c02c877c8023 0x8d432688f30176 0x284349868b0456)))))) (q (q (q (q (q (w 0x1e54232848b1606 0x15b401a807d1af2 0x1cb200cc4bf07ba 0x156c1ac8b1f1262) (w 0x164c26680190037 0x141ee80110b22 0x35e42b580fd0626 0x401a878300fa)) (q (w 0x6a002c0410ada 0x1672008c5910f06 0x8ac479832505ce 0x11942458b030d16) (w 0x13341ee80110f2a 0x164c3c7854b097e 0x4601a83a30b22 0x220439680710ef9))) (q (q (w 0x6634988691262 0x11941ee8c9d0142 0x2dc200dc56d0f2a 0x804031809d044a) (w 0x1b4648802707e2 0x396c1278abb10fa 0x1f42b5801b0f1e 0x1042b68d79006a)) (q (w 0x2784586872c803b 0x1e0c5b885871262 0x1cb45868078803f 0x7c235877d0982) (w 0x1e0c031878d166a 0x1e3c1ee80410022 0x6464e40119aee 0x4428185af08be)))) (q (q (q (w 0x35dc185878f07ba 0x1f40028009003a 0x1042b680011af2 0x10cc21b80948003) (w 0x1afc667848b1492 0xf7411a80a30d26 0x13a41018012800b 0x2ec0f488df1272)) (q (w 0x165426c8503000a 0x2a42c380aa800b 0x2732004c1bd1152 0x8d4051866f0d7e) (w 0x1403180090176 0x15943f987510f8e 0x1e142b587eb0092 0xf74020856d0002))) (q (q (w 0x2ec0168692800b 0x944122848b0dee 0x14242d78c9108be 0x1fbc55d83d31ca2) (w 0x15943f98751000a 0x1e142b587eb0092 0x16020856d0002 0xa2c32682dd001d)) (q (w 0x374c1e78c2d0cde 0x2bb4128835b00c6 0x1b404183f1085a 0x22c14d87f50092) (w 0x3e1e98e510082 0x142c0fd84e900c5 0x2df44308a03096e 0x302c007843d0846))))) (q (q (q (q (w 0x3e3e380411576 0x11c402a80e3000d 0x124c02980170042 0x1b6411a83e51d3a) (w 0x22c14d800f0fde 0x15943f9875101fa 0x15ac3f5804900ba 0x1fd4020856d0f0a)) (q (w 0x1e05d8001000a 0x8d405186bf0a35 0x12fc26487ef0db2 0x1fcc3a880bb000e) (w 0x15ac3f580490aca 0x1042b680010f0a 0x54566879c800f 0x237c04f8cc703b2))) (q (q (w 0x2bca007c1bd0092 0x1b6449c80330096 0x9140fd82050fde 0x2ac14d800f0456) (w 0x1f1c00381bd1b5a 0x15ac3f5804900ba 0x1fd4020856d0f0a 0x36f2000c001000a)) (q (w 0x1602081bd0526 0x169439d83811575 0x10bc5be8b23163e 0xd1c25087cd093e) (w 0xd241a281a9034e 0x20142b2880b0fd2 0x1e02080010ad6 0xd644988b1f0e75)))) (q (q (q (w 0x201c266855b07ba 0x1c1d185930b22 0x159440587e90f9a 0x104000856b100a) (w 0x8ac01f89dc800f 0x39442848c9106ea 0x127c2e385a51576 0x69c1a384a10f9a)) (q (w 0x1241a483450352 0x15ac40285651016 0x104000856d0f12 0x2bca007c0070536) (w 0x201c46f83dd0456 0x2403184ab03d2 0x1c14d800f0176 0x202c02487cd093e))) (q (q (w 0x1e242b588050aca 0x1e02080010ada 0x169445d8a1b1575 0x11942cc868f0dbe) (w 0x20144058007101a 0x6a41a283490fd2 0x127c2508347034e 0x15ac2b280010946)) (q (w 0xaec00240018082 0x132404540078086 0x28c349400f8082 0x3c3908235193a) (w 0x1c5c024859508ca 0x4003870b0e36 0x7c0050176 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,794649),(1,1116995523670302840),(2,1121523313157791919),(3,136904701304985),(4,76473745609629774414012591),(5,616563962188358530798646419510),(6,9187564043221683355793),(7,9187518981388630990945),(13,9297978731511298138203),(18,2031846),(19,1121528814138876080),(20,1121528813870055600),(22,15975330763532491046929),(30,12281446447),(32,114),(33,1425561),(34,37782510941179012280967224),(35,1135035761441079366),(36,15503646784),(38,128649303556122),(41,35737886392346),(46,1581239),(49,15705333875),(55,6774921564539852488362785719844891),(59,1117027413601517683),(60,9335174024612606918813),(61,7785363769252576936051),(62,16644489331),(64,12550807706),(67,15435980896),(70,1121512318041210995),(76,571984519952763331586745180186),(79,1040434330542145711),(81,15975330763532558262306),(83,36271464338120168576712728),(87,837770143722840103),(90,571983612963129057768741756954),(93,1425454),(105,562999985562935352),(157,11806790008317904691256),(297,166037933129766),(311,139103993028765),(329,1121499123901980838),(442,9335115465721481019580),(466,1040455772025577647),(497,1085474175442182319),(528,193520556793933),(597,16175161519),(657,19193921595),(731,1044962120432017454),(784,3481903),(806,3547457),(821,3481935),(827,616566985867709923647262564412),(1051,3383583),(1076,3547423),(1080,828762948495417479),(1110,136904768422041),(1130,80273610948704),(1135,1040432131049119914),(1168,3383631),(1176,53332421509149),(1179,1044962120432017583),(1190,10469769243),(1248,136349643333656),(1256,139103993299101),(1267,2343067),(1271,1121528813870252208),(1304,126454038683672),(1312,616566985867709923647262564411),(1319,116010826260627),(1373,136905372786896),(1391,1040432681274704047),(1398,132506923630737),(1414,1139532215182966941),(1434,136904701657289),(1443,127008761110663),(1492,6899884008967802060847),(1498,136355549880537),(1537,102816082608270),(1540,166037463367727),(1557,128108541304966),(1580,873801694353686703),(1596,1504261105521393734),(1608,1121528814205984944),(1614,193521630584924),(1680,102815746990234),(1692,136903225057464),(1724,15436529779),(1726,12214755424),(1729,16643940448),(1734,12323478983612450865206),(1750,130307631538351),(1778,3579082725450198745136),(1831,12550643851),(1832,136905372786877),(1870,4169401060404111015983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1966437 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1a4c245845f00f1 0x8d449880a30e12 0x1c2c38d871707ba 0xdd2008c0010e2a) (w 0xa469c851f1ca2 0x1c9c00887211576 0x12400280bb001e 0x3e00080070e2a)) (q (w 0x324422f822b1bc9 0x394428483d30b5e 0x3c14d80491576 0xd8426685b68023) (w 0x1e422f8b0d1d3a 0x3c14d87150092 0x1c00080110e42 0x4c49887088027))) (q (q (w 0x1c5c008872107ba 0x4ea008c0070002 0x1a4c05d87110c9a 0xf7464e8e9d008a) (w 0x1b92009c4650e2a 0xb4490818500de 0x1a4c34480bb10d2 0xbe424583e30e12)) (q (w 0x290433b83d30e22 0x4c3908abb1ca2 0xa6c008872708ca 0x1c6c3858715001e) (w 0x402480070e2e 0x293c04640078ae6 0x22b42228c2b085a 0x10c07a82bb10e2)))) (q (q (q (w 0x402080071462 0x11a007c025000f 0xbb40f480770b56 0x26405a88df05ce) (w 0x1eac216814b06b6 0x36b40de804900f6 0x15943f9804301ea 0xc60140118082)) (q (w 0x3c0de85650022 0xe02180070082 0xe945da84ab00c5 0xc2118025126e) (w 0x270400380410086 0xe0008041000e 0x1e32003c56d0e1d 0x1cb41b58c7913a2))) (q (q (w 0x119423380a70f2a 0x1234210845f0806 0x20dc33586890916 0x2a007c7890bfe) (w 0x15b46bc87850f06 0x1df2005c04100fa 0x614031814b04de 0x1cb403c8b0d166a)) (q (w 0x35e400787831262 0x15b42b2807d0f0a 0x3e00180410002 0x6c3c784ab1b19) (w 0x2484007856d0f0a 0x10c005848b0d12 0x1040008003000e 0x1044f78d788017))))) (q (q (q (q (w 0x10c125807d0f1e 0x1bb40208001000e 0xf743c783d307be 0x1042b680030016) (w 0x7a403180088003 0x237c14d80d31006 0x15943fc8801000a 0x1743da87cb0ad6)) (q (w 0x1043f3856d0f0e 0x1440040038002 0x1594002c29b0ff2 0xc11580530ad6) (w 0x1e1c02e87b50296 0x1043f3879f0ada 0x2bc02940038002 0x1e1c02e87b50432))) (q (q (w 0x148c2ff86210ada 0x1e7c0a580030176 0x1e00080410fce 0x13241e98aed0099) (w 0x8cc3fe86f91576 0x1fe44008007046a 0xc05d856b0aca 0x15b43c3805d0f6a)) (q (w 0x1f9c020879f0296 0xf4c02640038002 0x8d43fe8abb004e 0x1ed4001809f0176) (w 0x1fe42b2880100ba 0x1e00080410ad6 0x1ff437c800d010d 0x1ed402082350466)))) (q (q (q (w 0x44a6813700ba 0x2ec1818c588013 0x44a687cb0012 0x3482003c003000e) (w 0x1c6c1400983ca 0x2d1a003c0010082 0x393c0f688d500c6 0x9742b587f91a42)) (q (w 0x1743da80411752 0xc09b8001129a 0x2c00480ba8017 0x40018137129a) (w 0x6b41294009800e 0x20043fc829315be 0xa6c31085650ad6 0x240c280530bfe))) (q (q (w 0x1ed40018041000e 0x1046be800100ba 0x302414940078002 0x17fc14d88010c42) (w 0x2c0c280530aca 0x2ec2b68787007a 0x8ac00180010082 0x15ac0024009800e)) (q (w 0x20dc3228565063a 0x24003822b0082 0x16000805d0f6a 0x1c00189e70101) (w 0x1040008d7d000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h16 h39 h55 h59 h61 h84 h86 h95 h107 h111 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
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
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s1966437 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4139 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),Z3465⟩,⟨(R u86 Z289 86),(R u59 Z1350 59),(R (R Z2378 u109 109) u112 112),Z3739⟩,⟨Z569,Z1530,Z2787,Z3914⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1836 98),Z3085,Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u107 Z2200 107),Z3540⟩,⟨Z396,Z1399,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z604,Z1646,Z2904,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z3202 u61 61),Z4057⟩⟩,⟨⟨(R Z165 u2 2),(R u86 Z1210 86),(R u107 Z2257 107),Z3604⟩,⟨(R u65 Z437 65),(R (R Z1442 u84 84) u90 90),Z2652,Z3835⟩,⟨Z628,(R u34 Z1716 34),Z2958,Z3957⟩,⟨Z963,(R u98 Z1944 98),Z3327,Z4077⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2330,Z3651⟩,⟨(R u15 Z513 15),(R (R Z1497 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨Z681,(R u107 Z1780 107),(R (R Z3016 u90 90) u114 114),Z4017⟩,⟨(R Z1046 u22 22),(R u39 Z2021 39),Z3395,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1119 82) 86),(R u98 Z2145 98),Z3491⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1362 u31 31),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3758⟩,⟨Z581,(R u86 Z1540 86),(R u86 Z2794 86),Z3918⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1841 98),Z3113,Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),(R u111 (R u107 Z2209 107) 111),Z3551⟩,⟨Z402,Z1404,(R u59 Z2603 59),Z3808⟩,⟨Z610,(R (R Z1656 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),Z3941⟩,⟨(R u18 Z898 18),(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z4062⟩⟩,⟨⟨Z185,Z1217,Z2269,Z3617⟩,⟨(R u65 Z447 65),Z1455,Z2678,Z3854⟩,⟨(R u15 Z633 15),(R u34 Z1726 34),(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨(R (R Z967 u81 81) u84 84),Z1955,Z3337,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1286 u81 81) u90 90),Z2335,Z3682⟩,⟨(R u15 Z529 15),Z1501,(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨Z698,(R u34 Z1800 34),(R u63 (R u59 Z3025 59) 63),Z4021⟩,⟨(R u86 Z1053 86),Z2056,Z3424,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u98 Z2154 98),Z3498⟩,⟨Z353,Z1381,Z2511,Z3763⟩,⟨(R Z591 u16 16),(R Z1549 u90 90),Z2859,Z3924⟩,⟨Z820,(R u39 Z1855 39),(R (R Z3120 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z127 65),Z1189,Z2235,Z3575⟩,⟨Z406,Z1412,Z2624,Z3817⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R u59 Z2915 59),Z3946⟩,⟨Z924,(R u34 Z1923 34),(R Z3229 u128 128),Z4066⟩⟩,⟨⟨Z194,(R u86 Z1224 86),Z2285,Z3632⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R (R Z2695 u84 84) u114 114),Z3861⟩,⟨Z652,(R u98 Z1732 98),Z2989,(R Z3997 u109 109)⟩,⟨(R u18 Z974 18),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3352,Z4092⟩⟩,⟨⟨Z249,(R u18 Z1297 18),Z2343,Z3697⟩,⟨Z546,Z1507,Z2761,Z3903⟩,⟨Z713,(R u34 Z1810 34),(R u59 (R Z3042 u43 43) 59),Z4028⟩,⟨Z1063,(R (R Z2062 u103 103) u112 112),Z3445,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 Z2161 98),Z3524⟩,⟨Z381,(R (R Z1393 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3774⟩,⟨Z596,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R Z3931 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),Z1877,(R (R Z3198 u61 61) u64 64),Z4051⟩⟩,⟨⟨Z146,Z1200,Z2242,Z3594⟩,⟨(R u1 Z423 1),Z1427,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1694 65) 98),(R Z2937 u61 61),(R Z3952 u112 112)⟩,⟨Z941,(R u98 Z1937 98),Z3320,Z4073⟩⟩,⟨⟨(R u1 Z213 1),Z1247,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z498,Z1490,Z2700,Z3874⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2997,Z4009⟩,⟨Z1023,(R u39 Z2016 39),Z3373,Z4096⟩⟩,⟨⟨(R u86 Z281 86),(R u18 Z1306 18),Z2374,Z3729⟩,⟨(R u107 Z558 107),Z1516,(R Z2779 u22 22),(R Z3909 u112 112)⟩,⟨Z721,(R u98 Z1826 98),(R u59 Z3075 59),Z4032⟩,⟨(R Z1075 u81 81),(R u107 Z2106 107),Z3460,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4140 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u86 (R u82 Z1113 82) 86),(R u34 Z2128 34),Z3467⟩,⟨(R u86 Z293 86),(R u59 Z1351 59),(R (R Z2379 u109 109) u112 112),Z3741⟩,⟨Z573,(R u86 Z1534 86),(R u86 Z2788 86),Z3915⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z3091,Z4037⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),(R u111 (R u107 Z2201 107) 111),Z3542⟩,⟨Z397,Z1400,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z605,Z1649,(R (R Z2906 u119 119) u128 128),Z3937⟩,⟨(R u18 Z887 18),(R u34 Z1906 34),Z3220,Z4059⟩⟩,⟨⟨Z172,(R u86 Z1211 86),(R u107 Z2258 107),Z3613⟩,⟨(R u65 Z440 65),(R (R Z1444 u84 84) u90 90),Z2664,Z3847⟩,⟨(R u15 Z630 15),(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1948 98),Z3328,Z4078⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2331,Z3665⟩,⟨(R u15 Z517 15),(R Z1498 u125 125),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R Z694 u16 16),(R u107 Z1792 107),(R (R Z3017 u90 90) u114 114),Z4018⟩,⟨(R Z1048 u22 22),Z2025,Z3397,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4149,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1120 82) 86),(R u98 Z2148 98),Z3493⟩,⟨(R (R Z350 u79 79) u103 103),Z1369,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3759⟩,⟨Z585,(R u86 Z1541 86),(R u86 Z2795 86),Z3920⟩,⟨Z814,Z1850,Z3117,Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u111 (R u107 Z2214 107) 111),Z3553⟩,⟨Z403,Z1406,(R u59 Z2608 59),Z3809⟩,⟨Z612,(R (R Z1657 u95 95) u128 128),(R Z2911 u128 128),Z3943⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1218,(R Z2275 u112 112),Z3618⟩,⟨(R u65 Z449 65),(R Z1468 u31 31),Z2679,Z3855⟩,⟨(R u15 Z634 15),(R u34 (R Z1729 u2 2) 34),Z2965,Z3985⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3339,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),Z2339,Z3684⟩,⟨(R Z536 u43 43),Z1503,(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨Z701,(R u34 Z1801 34),(R u63 (R u59 Z3029 59) 63),(R Z4024 u109 109)⟩,⟨(R u86 Z1057 86),(R (R Z2058 u103 103) u112 112),Z3427,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1150 u7 7) u31 31),(R u98 Z2157 98),Z3500⟩,⟨(R (R Z375 u7 7) u16 16),(R (R Z1389 u95 95) u123 123),Z2512,Z3764⟩,⟨Z592,Z1606,(R (R Z2880 u55 55) u64 64),Z3925⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1866 39),(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1190,Z2236,Z3582⟩,⟨(R u1 Z417 1),Z1413,Z2630,Z3823⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2922,Z3947⟩,⟨Z934,(R u34 Z1924 34),Z3317,(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z201 1),Z1228,Z2294,Z3633⟩,⟨Z459,(R (R Z1473 u31 31) u61 61),(R (R Z2696 u84 84) u114 114),Z3866⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),Z2991,(R Z3999 u112 112)⟩,⟨(R u18 Z981 18),Z2011,Z3353,Z4093⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u18 Z1299 18),Z2344,Z3703⟩,⟨(R u107 Z547 107),Z1510,Z2767,Z3904⟩,⟨Z718,(R u34 Z1813 34),Z3071,Z4029⟩,⟨Z1064,Z2064,Z3451,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4159,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),Z3525⟩,⟨Z384,Z1394,(R (R Z2539 u81 81) u114 114),Z3793⟩,⟨Z597,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R (R Z3199 u61 61) u64 64),Z4052⟩⟩,⟨⟨Z149,Z1202,(R Z2247 u43 43),Z3595⟩,⟨(R u1 Z424 1),Z1430,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1695 65) 98),Z2946,Z3953⟩,⟨Z960,(R u98 Z1938 98),Z3321,Z4074⟩⟩,⟨⟨(R Z218 u7 7),Z1259,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1494 u95 95),Z2710,Z3875⟩,⟨Z671,Z1746,Z3003,Z4011⟩,⟨Z1037,(R u39 Z2017 39),Z3375,Z4097⟩⟩,⟨⟨(R u86 Z283 86),Z1341,Z2375,Z3733⟩,⟨(R Z559 u79 79),(R Z1525 u22 22),Z2781,Z3910⟩,⟨Z722,(R u98 Z1827 98),(R u59 Z3079 59),Z4033⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2115 u109 109),Z3462,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4141,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u86 (R u82 Z1114 82) 86),(R u34 Z2131 34),Z3488⟩,⟨Z329,(R u59 Z1357 59),Z2446,Z3745⟩,⟨Z574,(R u86 Z1535 86),(R u86 Z2789 86),Z3916⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1838 98),Z3111,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1179 u95 95) u119 119),(R u111 (R u107 Z2203 107) 111),Z3543⟩,⟨Z400,Z1401,Z2594,Z3803⟩,⟨Z607,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z3938⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3221,Z4060⟩⟩,⟨⟨Z174,(R u86 Z1212 86),(R u107 Z2259 107),Z3614⟩,⟨(R u65 Z443 65),(R (R Z1446 u84 84) u90 90),Z2665,Z3848⟩,⟨(R u15 Z631 15),(R u34 Z1721 34),(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z1949 98),Z3333,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1282 u81 81) u90 90),Z2332,Z3670⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3895⟩,⟨(R Z695 u16 16),(R Z1795 u103 103),(R u63 (R u59 Z3019 59) 63),Z4019⟩,⟨(R u86 Z1051 86),Z2031,Z3399,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1121 82) 86),(R u98 Z2151 98),Z3495⟩,⟨(R (R Z351 u79 79) u103 103),Z1370,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3761⟩,⟨(R Z586 u16 16),Z1542,(R u86 Z2799 86),Z3922⟩,⟨Z815,Z1852,(R (R Z3118 u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z125 65),Z1187,(R (R u107 Z2220 107) u123 123),Z3560⟩,⟨Z404,Z1407,(R u59 Z2614 59),Z3813⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),Z2912,Z3944⟩,⟨Z917,(R u34 Z1918 34),(R (R Z3226 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1222 86),Z2281,Z3619⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2681,Z3856⟩,⟨Z643,(R u98 Z1730 98),Z2966,Z3987⟩,⟨(R u18 Z972 18),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3341,Z4089⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),Z2341,Z3686⟩,⟨Z541,Z1504,Z2753,Z3901⟩,⟨Z707,(R u34 Z1802 34),(R u63 (R u59 Z3031 59) 63),(R Z4025 u112 112)⟩,⟨(R u86 Z1058 86),(R (R Z2059 u103 103) u112 112),Z3434,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3517⟩,⟨(R (R Z377 u7 7) u16 16),(R (R Z1390 u95 95) u123 123),Z2525,Z3765⟩,⟨Z593,Z1617,(R (R Z2881 u55 55) u64 64),Z3927⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1867 39),Z3177,Z4049⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2240,Z3589⟩,⟨(R u1 Z420 1),Z1418,Z2636,Z3826⟩,⟨Z617,(R u98 (R u65 Z1689 65) 98),(R u59 Z2926 59),Z3948⟩,⟨Z935,(R u98 Z1932 98),Z3318,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨(R Z484 u2 2),Z1478,(R (R Z2697 u84 84) u114 114),Z3868⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1736 98),Z2992,Z4005⟩,⟨(R u18 Z983 18),(R u39 Z2013 39),Z3366,Z4094⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u18 Z1303 18),Z2345,Z3704⟩,⟨(R u107 Z548 107),Z1512,(R Z2776 u22 22),Z3905⟩,⟨Z719,(R u34 Z1814 34),(R u59 Z3073 59),Z4030⟩,⟨Z1065,(R Z2088 u43 43),Z3452,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1158,Z2166,Z3536⟩,⟨Z388,Z1395,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z598,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2897,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u103 103) u109 109),(R (R Z3200 u61 61) u64 64),(R Z4055 u109 109)⟩⟩,⟨⟨Z159,(R Z1205 u22 22),(R u107 Z2252 107),Z3596⟩,⟨(R u1 Z426 1),Z1439,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R u15 Z621 15),(R u34 Z1714 34),Z2947,Z3955⟩,⟨Z961,(R u98 Z1942 98),Z3323,Z4075⟩⟩,⟨⟨(R u65 Z221 65),Z1273,(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨Z677,(R u39 Z1752 39),(R (R Z3013 u90 90) u114 114),Z4013⟩,⟨Z1038,(R u39 Z2019 39),Z3378,Z4098⟩⟩,⟨⟨(R u86 Z287 86),(R u59 Z1345 59),(R (R Z2376 u109 109) u112 112),Z3735⟩,⟨Z565,(R u86 Z1528 86),Z2782,Z3912⟩,⟨Z723,(R u98 Z1828 98),(R u59 Z3080 59),Z4034⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2117,Z3463,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4145,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u86 (R u82 Z1115 82) 86),(R u34 Z2137 34),Z3489⟩,⟨Z332,(R u59 Z1361 59),(R (R Z2456 u47 47) u64 64),Z3756⟩,⟨Z575,Z1536,Z2793,Z3917⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),Z3112,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1180 u95 95) u119 119),(R u111 (R u107 Z2207 107) 111),Z3547⟩,⟨Z401,Z1402,(R u59 Z2602 59),Z3806⟩,⟨Z608,(R (R Z1655 u95 95) u128 128),(R (R Z2909 u119 119) u128 128),Z3939⟩,⟨(R u18 Z893 18),(R u34 Z1911 34),Z3222,Z4061⟩⟩,⟨⟨Z176,Z1216,Z2265,Z3615⟩,⟨(R u65 Z446 65),Z1447,Z2671,Z3849⟩,⟨(R u15 Z632 15),(R u34 Z1724 34),(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1950 98),Z3335,(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1285 u81 81) u90 90),Z2333,Z3680⟩,⟨(R u15 Z524 15),Z1500,(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨(R Z697 u16 16),Z1799,(R u63 (R u59 Z3023 59) 63),Z4020⟩,⟨(R u86 Z1052 86),Z2053,Z3420,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 Z1126 86),(R u98 Z2152 98),Z3496⟩,⟨(R (R Z352 u79 79) u103 103),Z1375,Z2488,Z3762⟩,⟨(R Z588 u16 16),(R u86 Z1546 86),(R Z2800 u114 114),Z3923⟩,⟨Z817,(R u39 Z1854 39),(R (R Z3119 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z126 65),Z1188,Z2223,Z3561⟩,⟨Z405,Z1411,Z2623,Z3816⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R u59 Z2914 59),Z3945⟩,⟨Z922,(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z4065⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u86 Z1223 86),Z2283,Z3620⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2690,Z3857⟩,⟨Z650,(R u98 Z1731 98),Z2978,Z3990⟩,⟨(R u18 Z973 18),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3351,Z4091⟩⟩,⟨⟨Z244,(R u18 Z1296 18),Z2342,Z3688⟩,⟨(R u107 Z542 107),Z1506,Z2755,Z3902⟩,⟨Z711,(R u34 Z1803 34),(R u63 (R u59 Z3036 59) 63),Z4026⟩,⟨(R u86 Z1059 86),(R (R Z2061 u103 103) u112 112),Z3439,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4157,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2160 98),Z3521⟩,⟨(R (R Z378 u7 7) u16 16),(R (R Z1392 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3773⟩,⟨Z594,(R (R Z1628 u31 31) u64 64),(R Z2882 u55 55),(R Z3930 u109 109)⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1868 39),Z3197,Z4050⟩⟩,⟨⟨Z139,Z1192,Z2241,Z3591⟩,⟨(R u1 Z421 1),Z1426,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R u59 Z2928 59),(R Z3951 u109 109)⟩,⟨Z936,(R u98 Z1936 98),Z3319,Z4071⟩⟩,⟨⟨(R u1 Z212 1),Z1236,(R Z2298 u47 47),Z3637⟩,⟨Z486,Z1479,(R (R Z2699 u84 84) u114 114),Z3873⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1739 98),Z2994,Z4007⟩,⟨(R u18 Z985 18),(R u39 Z2014 39),Z3372,Z4095⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1305 18),Z2354,Z3726⟩,⟨(R u107 Z554 107),Z1513,(R Z2778 u22 22),(R Z3908 u109 109)⟩,⟨Z720,(R u34 Z1815 34),(R u59 Z3074 59),Z4031⟩,⟨Z1069,(R u107 Z2093 107),Z3458,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u111 (R u107 Z2197 107) 111),Z3538⟩,⟨Z394,Z1397,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z603,Z1643,Z2901,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u103 103) u109 109),(R (R Z3201 u61 61) u64 64),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),(R Z1208 u22 22),(R u107 Z2253 107),Z3602⟩,⟨(R u65 Z434 65),(R (R Z1441 u84 84) u90 90),Z2647,Z3832⟩,⟨(R u15 Z622 15),(R u34 Z1715 34),Z2948,Z3956⟩,⟨Z962,(R u98 Z1943 98),Z3325,Z4076⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2329,Z3644⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3878⟩,⟨Z679,(R Z1770 u43 43),(R (R Z3015 u90 90) u114 114),Z4015⟩,⟨(R Z1044 u22 22),(R u39 Z2020 39),Z3380,Z4099⟩⟩,⟨⟨Z288,Z1349,(R (R Z2377 u109 109) u112 112),Z3738⟩,⟨Z568,Z1529,(R u86 Z2783 86),Z3913⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1829 98),(R u59 Z3081 59),Z4035⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2119 34),Z3464,(R Z4138 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
