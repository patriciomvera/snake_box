import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 113813011087502) (lf 139104664395965)) (node (node (lf 5301723143) (lf 16644874360) (lf 5301723143) (lf 5301723143)) (lf 7852204085) (lf 12765570287955625000986) (lf 3326259)) (node (lf 10268893331) (lf 4094124061) (lf 1876195) (lf 3539303)) (node (lf 103914386186389) (lf 13490512009) (lf 64329148555315) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 63228026183699) (lf 3187075)) (node (lf 114909770817677) (lf 1396146674501828630) (lf 68725987057755) (lf 3375425)) (node (lf 101715631349911) (lf 1135011022429913260) (lf 127008761233574) (lf 3482023)) (node (lf 10551960966121102950414) (lf 129206509478091) (lf 66528306159701) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 352271) (lf 7852433491) (lf 3162391)) (node (lf 14161191059) (lf 8120639543) (lf 139103053652125) (lf 3408207)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 58830516477995) (lf 3391869)) (node (lf 6509830173) (lf 6241755211) (lf 139104933028053) (lf 10603749406))) (node (node (node (lf 147339658502154) (lf 136354072559706) (lf 147339658502154) (lf 147339658502154)) (lf 133602945179827) (lf 1720470) (lf 3178789)) (node (lf 117108525703317) (lf 33539064487979) (lf 106390194929471084095537184) (lf 3539291)) (node (lf 120409073885339) (lf 15503794375) (lf 16980484331) (lf 12483428410)) (node (lf 160535408967714) (lf 15906480269) (lf 13872528070709319761976) (lf 13825064995)))) (node (node (node (node (lf 1204363) (lf 113261912113206) (lf 1204363) (lf 1204363)) (lf 1035927981061849222) (lf 1513254010252525640) (lf 139104597278908)) (node (node (lf 87420906365063) (lf 133056342933606) (lf 87420906365063) (lf 87420906365063)) (lf 16443154611) (lf 121510733439131) (lf 3473719)) (node (lf 100615582834823) (lf 4094074909) (lf 1892455) (lf 3342697)) (node (lf 6936696433977169445004) (lf 1044949476249747592) (lf 1666395641519816754) (lf 119856968712216))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 16309199059) (lf 3260675)) (node (lf 936836693155233932) (lf 101717107957927) (lf 68725987057749) (lf 3522881)) (node (lf 828750302635278484) (lf 12483739806) (lf 1621361843598295112) (lf 3473779)) (node (lf 10805829775) (lf 129206375243915) (lf 68727597867093) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 15369617486) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 7852499029) (lf 3293467)) (node (lf 12013756563) (lf 8120639513) (lf 1135028616763637916) (lf 3244369)) (node (lf 50031738707987) (lf 1745101) (lf 1630361895557480490) (lf 3383707)) (node (lf 88521357598865) (lf 5436448781) (lf 9298276040563618513076) (lf 10604027934))) (node (node (node (lf 112710479093899) (lf 15435874400) (lf 112710479093899) (lf 112710479093899)) (lf 133603213631667) (lf 66526963769429) (lf 3309861)) (node (lf 954862087519248530) (lf 1414163272303001642) (lf 63229100089443) (lf 3408225)) (node (lf 120409073868947) (lf 127007486173319) (lf 139104127639725) (lf 1179744)) (node (lf 1417385) (lf 44535523139599) (lf 16712106168) (lf 786467)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 114912858284177) (lf 25636634718)) (node (node (lf 113810124955783) (lf 136355146301546) (lf 113810124955783) (lf 113810124955783)) (lf 12685058197) (lf 990912328639266970) (lf 3359035)) (node (lf 12282159251) (lf 103916399665309) (lf 1612345848116297798) (lf 3457387)) (node (lf 8117414155484147122316) (lf 58829979623499) (lf 134706483585203) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 1053936882281627786) (lf 16309248211) (lf 3350935)) (node (lf 1543675923) (lf 101717107859607) (lf 68725987057693) (lf 3227973)) (node (lf 1269787) (lf 466977) (lf 136904835915977) (lf 3342709)) (node (lf 1318945) (lf 129207314768011) (lf 112434676543674628493180980) (lf 128653330300956))) (node (node (node (lf 13624254603) (lf 136353267253326) (lf 13624254603) (lf 13624254603)) (lf 63225475784723) (lf 14295916693) (lf 3490077)) (node (lf 15944596496403) (lf 101717107875993) (lf 6510338079) (lf 3293523)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 129758144512170) (lf 3506559)) (node (lf 319523) (lf 14832738507) (lf 2039929) (lf 133051511095326))) (node (node (node (lf 112711552966797) (lf 16912449632) (lf 112711552966797) (lf 112711552966797)) (lf 8929061901273753084066) (lf 66526963769369) (lf 3162411)) (node (lf 17044108140551) (lf 12685107379) (lf 133606435250403) (lf 3539297)) (node (lf 8043618172539944263826) (lf 5436416071) (lf 9298226494919463764140) (lf 15704653930)) (node (lf 1876149) (lf 12322848423588720590862) (lf 2072701) (lf 15435874339)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 941365585509941392) (lf 8658034785)) (node (node (lf 79724190736521) (lf 138555109113976) (lf 79724190736521) (lf 79724190736521)) (lf 31339772796951) (lf 120410617757850) (lf 3506491)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 128108608643271) (lf 3244397)) (node (lf 18144022421519) (lf 58829979607051) (lf 134156727763122) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 15435874371) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 1089990970819895442) (lf 3547567)) (node (lf 5570224147) (lf 828762948696850582) (lf 139103053766861) (lf 3342663)) (node (lf 50029859676187) (lf 680003) (lf 15638012073) (lf 3449251)) (node (lf 53328528793625) (lf 1053962173263995018) (lf 136905641320629) (lf 10603487262))) (node (node (node (lf 11476885643) (lf 15369715802) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 1098999269653364884) (lf 3440927)) (node (lf 86321931657363) (lf 136901614182553) (lf 53332555800657) (lf 3391835)) (node (lf 102814874558611) (lf 12027736542807803314182) (lf 1941613) (lf 10604380190)) (node (lf 1368227) (lf 15906513101) (lf 66527500640313) (lf 12215148598))) (node (node (node (lf 43432789794827) (lf 15705350250) (lf 43432789794827) (lf 43432789794827)) (lf 3825639475) (lf 51133398278219) (lf 3522863)) (node (lf 10256524826167014998022) (lf 12550758555) (lf 827491) (lf 3359079)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 1933520) (lf 85772107743256)) (node (lf 6912663591) (lf 114363102478534) (lf 14020102025498824900668) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 1712209) (lf 139104127525053)) (node (node (lf 5301854223) (lf 16912449637) (lf 5301854223) (lf 5301854223)) (lf 7852236853) (lf 12765570287955624935450) (lf 3359031)) (node (lf 87421443301511) (lf 8389107771) (lf 1908965) (lf 3178857)) (node (lf 121506572181645) (lf 15638077641) (lf 64329148424243) (lf 102264782405656))) (node (node (node (lf 10134610055) (lf 12483035194) (lf 10134610055) (lf 10134610055)) (lf 10994736881380117200906) (lf 12470404363979179180050) (lf 3195139)) (node (lf 720655664502898824) (lf 1396146674501730326) (lf 53332555816989) (lf 3408193)) (node (lf 101715094446217) (lf 1532087) (lf 1908841) (lf 3359091)) (node (lf 10551960965571011592206) (lf 113813212455051) (lf 66528306159669) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 119860592590926) (lf 5033287691) (lf 5033287691)) (lf 319503) (lf 6241853525) (lf 3211543)) (node (lf 10403111059) (lf 66524279136281) (lf 1135028616763703500) (lf 3457359)) (node (lf 32437673615371) (lf 1679561) (lf 1630362445917470794) (lf 3416479)) (node (lf 6509830169) (lf 7315497035) (lf 139104933028021) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 138553095848026) (lf 86321394720907) (lf 86321394720907)) (lf 102816485367955) (lf 14094483606) (lf 3195173)) (node (lf 117110136348821) (lf 33539064487963) (lf 106390194929471084095471648) (lf 3293533)) (node (lf 120407194820755) (lf 13490512007) (lf 15906726093) (lf 1179715)) (node (lf 1384611) (lf 8707854109071898132620) (lf 136905641238713) (lf 13825761358)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 14027448525) (lf 139104060407996)) (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 12685090997) (lf 121510733373595) (lf 3506487)) (node (lf 10268893319) (lf 8389107765) (lf 57731273482311) (lf 3359083)) (node (lf 8117288054694580748428) (lf 1663051) (lf 1666395641519685682) (lf 10201333784))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 14295916691) (lf 3285391)) (node (lf 936836693155233928) (lf 101717107957911) (lf 53332555767837) (lf 3547567)) (node (lf 828746454143238280) (lf 499769) (lf 16712016103) (lf 3539315)) (node (lf 10671579287) (lf 129207314800843) (lf 68727597867061) (lf 10469769244))) (node (node (node (lf 9597722763) (lf 126457662455886) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 7852433429) (lf 3326235)) (node (lf 14161240211) (lf 11511308765289750364184) (lf 1135028616360984732) (lf 3260753)) (node (lf 50031738707979) (lf 1876173) (lf 130307900334283) (lf 3408255)) (node (lf 88521223381137) (lf 7315628109) (lf 9150688575524852891828) (lf 15369224222))) (node (node (node (lf 112711552835723) (lf 15704342624) (lf 112711552835723) (lf 112711552835723)) (lf 133602945163411) (lf 53332287332377) (lf 3326245)) (node (lf 1237015) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 120409073868939) (lf 15503777927) (lf 16980484301) (lf 1179749)) (node (lf 1876137) (lf 43435743043599) (lf 136905574121656) (lf 1335392)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 14027448465) (lf 8658067577)) (node (node (lf 711647915559436422) (lf 138554169589866) (lf 711647915559436422) (lf 711647915559436422)) (lf 16443220149) (lf 120960977617050) (lf 3391803)) (node (lf 10671546503) (lf 139100906021045) (lf 1612345848116297766) (lf 3506539)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 133605898215603) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 14698569875) (lf 3449251)) (node (lf 5570207763) (lf 12282388631) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 17044376608787) (lf 1441222253529727008) (lf 136904835915945) (lf 3252619)) (node (lf 2214846493) (lf 1053962173398221003) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 138552290541646) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 16443482325) (lf 3522845)) (node (lf 46731190542357) (lf 136901614297257) (lf 6376087631) (lf 3342675)) (node (lf 87421711769747) (lf 56630151028807) (lf 1062978719843958954) (lf 3539327)) (node (lf 352291) (lf 15906480331) (lf 66528306077785) (lf 136350046027806))) (node (node (node (lf 918828892453707914) (lf 15435874405) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929043885775664726162) (lf 66526426767385) (lf 3309867)) (node (lf 30238650343447) (lf 12685107371) (lf 1053968771944571042) (lf 3162467)) (node (lf 8043618172539944263818) (lf 5973286983) (lf 15906709713) (lf 16241524850)) (node (lf 1026919682631073954) (lf 12322848423038629232654) (lf 68727329366077) (lf 15436374118)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 3959775243) (lf 1728595) (lf 1056889)) (node (lf 114908697059469) (lf 31339772698647) (lf 1810525) (lf 3522875)) (node (lf 48932092846101) (lf 139100905971869) (lf 127558852821190) (lf 3309933)) (node (lf 17044242358287) (lf 99739700883462732043010058) (lf 133605831098546) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 15704342595) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 1744981) (lf 3383707)) (node (lf 3422773267) (lf 1515577) (lf 121510733389981) (lf 3162443)) (node (lf 50029725442067) (lf 811075) (lf 9150634525732254580904) (lf 3187075)) (node (lf 6509830175) (lf 1053962173398212746) (lf 139104664576213) (lf 10940039198))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 92484965266054652776169490) (lf 14161600663) (lf 3473695)) (node (lf 99516071190675) (lf 833265998702641304) (lf 53332555800609) (lf 3440987)) (node (lf 120407060603027) (lf 13893181639) (lf 68726792478797) (lf 1179683)) (node (lf 1400995) (lf 14027432077) (lf 13872528070710125199448) (lf 12482723875))) (node (node (node (lf 5301723147) (lf 16241279077) (lf 5301723147) (lf 5301723147)) (lf 4094074931) (lf 51133398212635) (lf 3162419)) (node (lf 10256632912558071889926) (lf 846779546229620890) (lf 860261) (lf 3408231)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 1900752) (lf 86871619387416)) (node (lf 6912532487) (lf 936862535504150670) (lf 14020102025498824769596) (lf 16241680498))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 819747502366670982) (lf 53331750412365) (lf 139104597410012)) (node (node (lf 87420906365067) (lf 16913309820) (lf 87420906365067) (lf 87420906365067)) (lf 12416622771) (lf 12765570287405265141786) (lf 3408183)) (node (lf 100615985504407) (lf 68723570860085) (lf 1941733) (lf 3211625)) (node (lf 121508719730837) (lf 14027399305) (lf 63228563054643) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 12483076154) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 12470512450370236071954) (lf 3219847)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 68725718605909) (lf 3440961)) (node (lf 6789122479188201341064) (lf 1532063) (lf 66527500755017) (lf 3391859)) (node (lf 10805829787) (lf 129207314784459) (lf 68727329415253) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 13825212494) (lf 2885902347) (lf 2885902347)) (lf 2886000655) (lf 7852466261) (lf 3162395)) (node (lf 12013723795) (lf 3825639449) (lf 995415378645057692) (lf 3490127)) (node (lf 50029859659787) (lf 1745097) (lf 1630362445917470762) (lf 3539325)) (node (lf 88521357631641) (lf 6241787981) (lf 136905641074869) (lf 119857371365406))) (node (node (node (lf 95117487743115) (lf 827488) (lf 95117487743115) (lf 95117487743115)) (lf 133603213615283) (lf 1622166) (lf 3227941)) (node (lf 810733705035423890) (lf 33539064422427) (lf 106390194929471083827036192) (lf 3318163)) (node (lf 120407194820747) (lf 15503843527) (lf 15906726061) (lf 13825605710)) (node (lf 1417379) (lf 1695823) (lf 16712106216) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 12214599734) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 114912858316945) (lf 1139544861982818492)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 12416622741) (lf 120410684874907) (lf 3522871)) (node (lf 12282175639) (lf 8389107741) (lf 57731273482279) (lf 3391851)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 1666395090623021106) (lf 10201374744))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 837764100167843978) (lf 133605361361107) (lf 3293443)) (node (lf 936836693155217544) (lf 12416639143) (lf 68725987057741) (lf 3178821)) (node (lf 828750302635278472) (lf 4094107681) (lf 15638257865) (lf 3277173)) (node (lf 10671546511) (lf 120410416439435) (lf 66528305913909) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 128656685744206) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 14832804051) (lf 3375389)) (node (lf 14161436819) (lf 101717107974297) (lf 6510338139) (lf 3162451)) (node (lf 85231410240267290920763402) (lf 1876181) (lf 130307900137643) (lf 3441023)) (node (lf 88521290514584) (lf 7315496973) (lf 9298262528114529304756) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 16241279072) (lf 95118293082253) (lf 95118293082253)) (lf 133603213598867) (lf 66526963769417) (lf 3211559)) (node (lf 17044108140563) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 6862900449933387776138) (lf 1035941177416278150) (lf 16980484269) (lf 1876112)) (node (lf 1482925) (lf 12322848423588720623686) (lf 16712007864) (lf 1335397)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 14027432081) (lf 8658067553)) (node (node (lf 927820697673220230) (lf 136355683172466) (lf 927820697673220230) (lf 927820697673220230)) (lf 1499191) (lf 120960977551514) (lf 3440955)) (node (lf 12282224791) (lf 103916399599773) (lf 1612345848116068390) (lf 3539307)) (node (lf 1302559) (lf 50033081278475) (lf 134156727894226) (lf 133051108442136))) (node (node (node (lf 110512261177481) (lf 14630469699) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 16309182611) (lf 3482023)) (node (lf 1812127763) (lf 100617327796375) (lf 139103053766869) (lf 3342661)) (node (lf 17044376608779) (lf 581699) (lf 16712016073) (lf 3375481)) (node (lf 53328528793629) (lf 981897982156300426) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 14630518874) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 14832803989) (lf 3359007)) (node (lf 46732801187861) (lf 136901614297241) (lf 6376087583) (lf 3211609)) (node (lf 87421711769739) (lf 56630151012359) (lf 129758144315562) (lf 10201727000)) (node (lf 417827) (lf 13758980237) (lf 66528306077753) (lf 138549069316126))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 8929061900174174208146) (lf 12691900403601361141784) (lf 3359023)) (node (lf 30238650327059) (lf 12685107355) (lf 1089997568963535010) (lf 3309923)) (node (lf 8043618172539877081226) (lf 7047028807) (lf 15839592656) (lf 16644178040)) (node (lf 1368103) (lf 114912858300615) (lf 68727329235005) (lf 15704342563)))) (node (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 7181131819) (lf 63228026200147) (lf 1056865)) (node (lf 88520417992841) (lf 30239992635415) (lf 53332555817045) (lf 3277117)) (node (lf 84122774184073) (lf 139100905906333) (lf 127558852821158) (lf 3342701)) (node (lf 10551960966121102983190) (lf 99740291233316286277107722) (lf 2007157) (lf 10469269532))) (node (node (node (lf 1006739467) (lf 16241279043) (lf 1006739467) (lf 1006739467)) (lf 1062952877763674252) (lf 5973385299) (lf 3178765)) (node (lf 5570256915) (lf 3825655861) (lf 139103053766813) (lf 3293515)) (node (lf 50031738724379) (lf 827469) (lf 1925227) (lf 3219847)) (node (lf 2214830105) (lf 1679437) (lf 139104664576181) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 128657491050586) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 1720518) (lf 3490079)) (node (lf 117108257235091) (lf 1116994424628740264) (lf 53332555735073) (lf 3473755)) (node (lf 102814874558603) (lf 127007486189767) (lf 1639370194860933196) (lf 1335440)) (node (lf 1466531) (lf 15906611405) (lf 13872528070710125199416) (lf 12483584058))) (node (node (node (lf 2080497671) (lf 16242221170) (lf 2080497671) (lf 2080497671)) (lf 7852171315) (lf 50033349713947) (lf 3277107)) (node (lf 87421443301523) (lf 1548349) (lf 893029) (lf 3424615)) (node (lf 85837127663781805736230924) (lf 14027399367) (lf 15839592656) (lf 10200834072)) (node (lf 56628540137479) (lf 114363102478478) (lf 14020102025498287898684) (lf 16643981347))))) (node (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 53331750412361) (lf 139104597409980)) (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 12685058227) (lf 121510733439179) (lf 3424567)) (node (lf 10671562903) (lf 68723570860061) (lf 2007269) (lf 3309929)) (node (lf 121508719730829) (lf 15638012041) (lf 1666395641519816786) (lf 113259898847256))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 14698586323) (lf 3227907)) (node (lf 936828446616682632) (lf 12416639155) (lf 68725718605853) (lf 3506497)) (node (lf 720660063086346376) (lf 1499295) (lf 1621353597059760200) (lf 3424627)) (node (lf 10805829783) (lf 120410282221707) (lf 68727329415221) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 13825253454) (lf 5033385995) (lf 5033385995)) (lf 166029074677774) (lf 5973385237) (lf 3244315)) (node (lf 14161207443) (lf 8120639541) (lf 1135028616763703452) (lf 3539279)) (node (lf 50031738740763) (lf 1876169) (lf 1630362445917274154) (lf 3359103)) (node (lf 88521357631633) (lf 7315529805) (lf 139104664330421) (lf 10603986974))) (node (node (node (lf 112709673787531) (lf 1876064) (lf 112709673787531) (lf 112709673787531)) (lf 133602810945683) (lf 14094483606) (lf 3260709)) (node (lf 954862087250813074) (lf 32439015923739) (lf 1859683) (lf 3375457)) (node (lf 120409073901723) (lf 13893165191) (lf 139104127639757) (lf 14630912090)) (node (lf 1482915) (lf 44535523139655) (lf 136905574121656) (lf 14631067738)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 14027448521) (lf 1056863)) (node (node (lf 113810124955787) (lf 133056611369066) (lf 113810124955787) (lf 113810124955787)) (lf 16443187381) (lf 120960977617098) (lf 3211577)) (node (lf 10671546515) (lf 11658900734477227950108) (lf 56631493189671) (lf 3441003)) (node (lf 8117414157133615939724) (lf 58829174317131) (lf 134706483716307) (lf 15369175064))) (node (node (node (lf 92918464454791) (lf 136351925076026) (lf 92918464454791) (lf 92918464454791)) (lf 1053944578930204834) (lf 133604958691475) (lf 3326211)) (node (lf 1204243) (lf 12416639127) (lf 53332555702301) (lf 3195205)) (node (lf 828750302635262088) (lf 499745) (lf 15638257833) (lf 3309941)) (node (lf 720663361889681550) (lf 129206509461643) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 11476770955) (lf 133054732320846) (lf 11476770955) (lf 11476770955)) (lf 63225878454323) (lf 16443416787) (lf 3391773)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 6510338127) (lf 3277139)) (node (lf 85232590831888008332066826) (lf 125358554317000) (lf 129758144512202) (lf 3473791)) (node (lf 1335331) (lf 14027432139) (lf 9298276040562678857908) (lf 128653464518686))) (node (node (node (lf 112710479126669) (lf 16643981408) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3309863)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 8043492070650799079562) (lf 1646665) (lf 15906480301) (lf 15436218470)) (node (lf 1876141) (lf 12322848423588720623630) (lf 136905574121656) (lf 1876131)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 1044936279962468488) (lf 14027399313) (lf 1056893)) (node (node (lf 927828394254614662) (lf 138554706460786) (lf 927828394254614662) (lf 927828394254614662)) (lf 31339772796967) (lf 990912328639266970) (lf 3473723)) (node (lf 12282159239) (lf 139100906021037) (lf 1612345298024710182) (lf 3178861)) (node (lf 18144022454287) (lf 58829174300683) (lf 134156727894194) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 786499) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 133605361344659) (lf 3514795)) (node (lf 3422740499) (lf 12282290327) (lf 121510733455517) (lf 3211591)) (node (lf 32437673631771) (lf 614467) (lf 16712016041) (lf 3424633)) (node (lf 2214846489) (lf 1053955576194228362) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 16443416725) (lf 3408159)) (node (lf 10182981059645284720658) (lf 136901614280857) (lf 6375989279) (lf 3359067)) (node (lf 120407194837147) (lf 12027628456416746422278) (lf 129207784521898) (lf 10470162460)) (node (lf 811043) (lf 14832771277) (lf 66528305946681) (lf 12214255651))) (node (node (node (lf 2080497675) (lf 15704342629) (lf 2080497675) (lf 2080497675)) (lf 1482805) (lf 1794139) (lf 3457327)) (node (lf 30238650327047) (lf 12550824091) (lf 1089999767986790562) (lf 3342691)) (node (lf 1286173) (lf 5973352521) (lf 1933544) (lf 16912613500)) (node (lf 3691307015) (lf 113813078204559) (lf 14020102025498824900700) (lf 15704809578)))) (node (node (node (node (lf 11208302727) (lf 113262180548666) (lf 11208302727) (lf 11208302727)) (lf 7181000715) (lf 63227623530515) (lf 3162371)) (node (lf 114908697059465) (lf 1396146674501828646) (lf 53332555817037) (lf 3350935)) (node (lf 101715094462613) (lf 851282596235411612) (lf 127558852591782) (lf 3285391)) (node (lf 10551960966121102983182) (lf 120410416455883) (lf 68727597867123) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 16643981379) (lf 1812062219) (lf 1812062219)) (lf 352295) (lf 6241820755) (lf 3277077)) (node (lf 5570453523) (lf 3825655833) (lf 139103053717661) (lf 3359055)) (node (lf 32437673615379) (lf 827477) (lf 59930565173323) (lf 3375485)) (node (lf 53328528777241) (lf 5436448843) (lf 134706483601589) (lf 102265185058846))) (node (node (node (lf 7453250302387237781643) (lf 133055537627226) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031319405306755432466) (lf 14094483606) (lf 3522847)) (node (lf 99516339658901) (lf 1531963) (lf 106390194929471084095537232) (lf 3490139)) (node (lf 120407060603019) (lf 113812943986823) (lf 1639378441399468108) (lf 12214992950)) (node (lf 1859747) (lf 14832738445) (lf 13872528070710125068344) (lf 1335363))) (node (node (node (lf 43432789794823) (lf 16643981413) (lf 43432789794823) (lf 43432789794823)) (lf 3825639445) (lf 12765570287955625001034) (lf 3309875)) (node (lf 100615582834835) (lf 4094124085) (lf 958565) (lf 3457383)) (node (lf 86322065875085) (lf 15638012103) (lf 1990771) (lf 10939990040)) (node (lf 10847144912192639614982) (lf 114363102445710) (lf 139104664527069) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144244dc43108b9 0x144a44ec3350676 0xff244fc1d103ae 0x1172450c40106fa) (w 0x1d2437c48a386a2 0x19563a486548df3 0x6ec452c1470339 0x21843e9882f099a)) (q (w 0x22a620683fc914f 0x1cda354c6390d51 0x22b635288ab8e72 0x146a457c1471045) (w 0x1d2433a48b189e2 0x1cdc39c86ea8ceb 0x22ce2ef84e50e6f 0x184245ac6550dcd))) (q (q (w 0x1cd245bc63b0e8e 0x1d243a348b98e92 0x22ee30886e70e8f 0x1d2434848bd89ca) (w 0x1acc37286688d23 0x23061a088bf83c2 0x145c461c6350dfd 0x1d1e3a38734918b)) (q (w 0x22e434148c78c22 0x23261d5848e9173 0xffa465c431091d 0x10441a748cd8046) (w 0x3242cd48cf881a 0x234e31c865e91a3 0x1d4a3a8c7510c21 0x197e32f86110c72)))) (q (q (q (w 0x235633b87210cb5 0x67a46bc10b08c9 0x236e0dd88d9828e 0x237626684d10f89) (w 0x237442a84d50f8d 0x23860dd876891bf 0x238e0ee826d001d 0x19ea472c36510b5)) (q (w 0x974330867b8e76 0xb0414f425d83c2 0x23a614785ce91cf 0xd3a475c37d08c9) (w 0xdf41b688ed8816 0x23c6142826e91df 0x23ce11982350c0d 0xba447ac6910d41))) (q (q (w 0x18540dd83030666 0x23e62b0857491ef 0x153a47dc5610aa9 0x1d0c37448fd8ac2) (w 0x1b5423a48ff8e82 0x1bbc37644758c4a 0x1b0a36ac6a70c4b 0x18743e346c38e42)) (q (w 0x240630e878a8ddb 0x1a1a362c6ef0d89 0x22d427146338c66 0x56c0af800e8d0f) (w 0x24163a486d69207 0x18dc34c49078dce 0x1a4e3a186929213 0x242436f490b8cae))))) (q (q (q (q (w 0x243630e88229213 0x2152487c61710e1 0x240c41049118c3a 0x1f9c00749038fba) (w 0x5840ac815d0fcf 0x200c00749039206 0x24563f5800e9227 0x5543eec7dd001d)) (q (w 0x1c7c333491782a6 0x35e06b81e10c7e 0x184231fc36507f1 0xe7c24a474d8e9a) (w 0x23c42149198972 0x18d433b491b8fce 0x24540478844923b 0x248615d82a2923f))) (q (q (w 0x5c60b9800902e1 0xd3c0b9c7ef001d 0x219c26688588fdf 0x21c426688629247) (w 0x1a0e3a48682924b 0x177a45cc8b90545 0x1a0c3504927915a 0xbaa495c2a31253)) (q (w 0x18dc345492d8492 0x24be32e82a30d17 0x24c628285070c09 0xa92499c6330cb1) (w 0x3a345c65d0d16 0x1c843a747d98fb2 0x19e233bc6110cee 0x12e41a746798c72)))) (q (q (q (w 0x24de3a18740926b 0x21ba31bc6370cb9 0x24e6406865d8582 0x784347873d0cc5) (w 0x97c315867c8d1f 0x1ab41a0462b8cce 0x141428386069277 0x221440181f2927b)) (q (w 0x784318866a9007 0xd0413f88be8c63 0x22fe06384928cd7 0x100249fc5b50bd1) (w 0x10cc230494188b6 0x25162b585749287 0x15424a3c5b50b2d 0x1d2435f494989e2))) (q (q (w 0x1d0c36c46bf8dce 0x25362da85e49297 0x15e24a7c6c30cb5 0x186c43749518ad6) (w 0x11d435749538c3a 0x15c04944758682 0x123a357c3ff07f2 0xc043db4955875a)) (q (w 0xc043d749578606 0xc0441649599052 0x1a3c165495b8f66 0x1f8c00742cb90fe) (w 0x21a426887cc8d1f 0x257627487ce8fc7 0x13a4435495f8fa2 0x257c268886d12c3)))))) (q (q (q (q (q (w 0x1f2c268886692c7 0x1fac26887ba92cb 0x1eac09c88548fd7 0x1404283859492cf) (w 0x25ae477857a92d3 0x81a4b6c42b08c1 0x83c2bd420783b2 0x15dc1c1853a92df)) (q (w 0x4dc3d749718af2 0x6824b9c8290f9a 0x141c2f349758cbe 0x129c42a49778a06) (w 0x15524bcc7ab10e2 0x1c2a4bdc2330472 0xda41ff470b8e92 0x25fe10e82ec92fb))) (q (q (w 0x1ce43934981860e 0x13c02a80a29307 0x1c8e3a48722930b 0x15ec2bb83d90ae1) (w 0xb723a4c1eb0426 0x1d9a4c3c1e903da 0x133c2668843011a 0x202c0fc885a9313)) (q (w 0x1c2e385873e9317 0x10024c6c427069d 0x84c1c4498f86ce 0x15c628285709323) (w 0x23d619988f505d5 0x264e42284d310a9 0x19844cac73b0c3d 0x87c4cbc1e10002)))) (q (q (q (w 0x266e23885de9333 0x1c924cec59f0fa5 0x874123499f8e86 0x1c943a186fa9343) (w 0x268e16088908e4b 0x24cec99d0fa9 0xffa30fc6210c3e 0x167c2c546218052)) (q (w 0x269e0b18914934b 0x26a615f82c10f2d 0x213a4d5c21d105d 0x20224d6c86d099e) (w 0x21c24d7c80d099e 0x124a4d8c853099e 0x133c42149b382ce 0x117a4c9c993099a))) (q (q (w 0x103c1a749b586a2 0x18e631c869a936f 0x1a6e2a785590bf9 0x145a161c2c31335) (w 0x140427a499b83f2 0x1a4439f44f583be 0x18d631a86889373 0x26ee02c805b0aad)) (q (w 0x155a4dec1131229 0x15424dfc05500ae 0x13443e149c18ac2 0x135c3e349c3899e) (w 0xeac4e1c9c3108a 0x167430249c591be 0x183c18088f4938f 0x272612a882291eb))))) (q (q (q (q (w 0x16744e5c2fd0c11 0x273e2b08604939b 0x1e2a47ac25511e9 0x1ef24e8c77b09a2) (w 0x16324e9c80d09a2 0x174c2c349d584aa 0x24d625a893493af 0x10cc24c49d9891e)) (q (w 0x1fac00749db82d2 0xccc49482a08fd7 0x1b3439d86609253 0x15644e349dd83c2) (w 0x5a424949c78b0e 0x21ac26887ce93bf 0x1c46390871093c3 0x1c8630582930c09))) (q (q (w 0xa7c31ac6350dfd 0x95417546ff8a2e 0x279610e854693c7 0x1a14386c7430e19) (w 0x133c34749e78a92 0x103c1ff49e9922a 0x27b6274854893d7 0x27be17e85590c15)) (q (w 0x1c9e39387390e1d 0xba24f8c5870a86 0x14b42ba49f38c72 0x247c266891a93eb) (w 0x246e4c983e50122 0x27de41084cd1045 0x27e643484cd10b5 0x212a4fdc4530c15)))) (q (q (q (w 0x1b324fec869099e 0x27fe35686cd8e76 0x214a35dc73b0d75 0xeac24c4a018b3e) (w 0x1c2e38585fc9407 0x1262502c35b08c9 0x1ce437e4a078862 0x1ce61b284008dfb)) (q (w 0x1182504c05307f9 0x22e42ee4a0b8222 0x28361ad83f89173 0x124a507c0c308c1) (w 0x109c22e4a1187a2 0x28561b384669427 0x173250bc44d069d 0x28662f285ed051e))) (q (q (w 0x118250dc0cb08c1 0xf5c1a78a1d889a 0x150a50fc35b092a 0x18d41514a21938e) (w 0x16742f24a238a2a 0x289e14282da944b 0x3a514c7110a8d 0x1cfc2fe477f8efe)) (q (w 0x2654356463b8c76 0x265a356c3410002 0x3a4cac24b04a6 0x141c50c41e383c6) (w 0x139c2cb4a2b8bca 0x13ce28084f2945b 0x28be0f58035069d 0x28c642684cf10d5))))))) (q (q (q (q (q (q (w 0x131e26383490991 0x124a264c05b0801 0x10c42304a338862 0x28de2298594946b) (w 0xfe251cc42d0926 0x84c2f44a3b8756 0x18ac0f04a3d8bca 0x112c1e688c08c57)) (q (w 0x5ec2fd85fd058e 0x193439f833302f2 0x284424c43cd8d42 0x9a6134859a8c9b) (w 0x177a508c7430cad 0x167c3a3c6110e8e 0x290645d84e0947f 0x11fc521c94b0e95))) (q (q (w 0x18542508a458c22 0xe543564a47899a 0x4e41e64395871a 0xf3630d81b3061a) (w 0x29261c1837d0a3d 0x1812525c4f10b29 0x16c1db4a4d8472 0x682527c493091e)) (q (w 0xcca528c2a11266 0xcca529c617061a 0x1632493c61b124e 0x1b5a52ac54905ce) (w 0x176a31dc47f0c76 0xe236bc5230b3a 0x84452bc0210702 0x296e295857a94b3)))) (q (q (q (w 0x15ea36cca110db1 0xb242f08a118a46 0xe4c09c848294bb 0x298609b819c94bf) (w 0x298e1a784270769 0x2b4054801d0071 0x29961b28466803b 0x2822533c4a10905)) (q (w 0x84401b4a0980b6 0x29ae2b3854e94d3 0x1472536c08d07fd 0x1392537c2010a5e) (w 0x11c42704a71880e 0x29d632f88a494e7 0x290253bc74b0c21 0x12845204a798962))) (q (q (w 0x1d043a1874a94f7 0x1d2e2fb87418c22 0x118235ac6b50681 0x197c0ce4a7d8566) (w 0x1b7c37787508cbf 0x1d3e3a7861094ff 0x238a540c5730bc9 0x18e43a94a838456)) (q (w 0x2a1e30882ef150b 0x17f2544c36d08b9 0x2a2e18382eb1372 0x1a32546c6a914a5) (w 0xa843a9868d8d56 0xa42304a8f8c22 0x70c5204a9188ba 0xff401283f89527))))) (q (q (q (q (w 0x2a5e0118400952b 0xa9254cca1506ce 0x2a445444a9b8d1a 0x2a7616985ec9513) (w 0x14cc28e820b0bd9 0x2a861538596953f 0x2a8e29982010a39 0x2a962dc82610b2d)) (q (w 0x1482358c6b10681 0x14ac2f24aa786d2 0x2aae2da86049553 0x292556c14705dd) (w 0x16742fd4aaf805a 0x2ace0a384829563 0x173a359c6b30681 0x2ad62ca859b0512))) (q (q (w 0x176a463c8c70bc1 0x14a428847378e6e 0xd064ff8340956f 0x126236fc6ef0dbd) (w 0x2a1430849ff82d6 0x2ae60708458950b 0xed255dc4b50c09 0x2af62a8854f00ba)) (q (w 0x1202542ca8505d5 0x1172521c6111486 0x14ac2ba4abf86ca 0x13ce0ef84f29583) (w 0x81213ac1dd04e9 0x764104420583b2 0x172e28385ca8413 0x13da2e6c5070b99)))) (q (q (q (w 0x77413944f783be 0x8b60ed822c84e7 0x8c2117c1db045d 0x141c2e4423183b6) (w 0x9c60ee82708b93 0x23a2137c1dd04dd 0x141c2e748e98a0e 0x14ee281853a8b9f)) (q (w 0x237a478c1dd11e1 0x13ec293491b9236 0x16c627f85b08a4f 0xe721acc33506b1) (w 0xcdc1cd439d866e 0x88e0e982228737 0x16ca294c4fb0a51 0x13fc2d745b389fe))) (q (q (w 0x97e0ea825e8b5f 0x157a12dc1d504b5 0x13f42ae455f89fa 0x108e19c84228abb) (w 0x7fa212c3390849 0xcd41ab41ff83a2 0x13b60eb84ec86af 0x13ba275c1d709d5)) (q (w 0x4044b644ef83ae 0xb0e30c82c29587 0x299a452c4d51149 0x134446d4a67899a) (w 0x9760ea825c91b7 0x2372165c7fd0595 0x74c4cc48dd9312 0xe5619b83949313)))))) (q (q (q (q (q (w 0x24ccc4cd14f5 0x18bc000462d8c5a 0x188e31180008c5f 0x2313c6270001) (w 0x19840f040018c52 0x198633181e08c53 0x782331c66503c1 0x19a40f046658cce)) (q (w 0x18463a9861083c3 0x1942327c7430c9d 0x1aac32946518dde 0x199e39d86f28ca7) (w 0x1912320c73b0c81 0x1cec33846458e76 0x188e39e86228cd3 0x189a330c73d0cc1))) (q (q (w 0x1ccc33146278e66 0x19c639986b08cc7 0x2355c71f0d95 0x1c7c33240018e3e) (w 0x192637286488ccb 0x1b42358c6e50d79 0x1b9437146bd8dca 0x18b6372862c8d97)) (q (w 0x192a359c6e50d65 0x1a7c340464b8d3e 0x18be34f862e8d03 0x3a0ecc1d9001d) (w 0x77c00741e783ce 0x73e0e7800e83bf 0x3a0edc1db001d 0x79400741dd83ba)))) (q (q (q (w 0x1a7e3ef800e83cb 0x3a368c7ed001d 0x1fcc00746e38f76 0x1bbe3fd800e8dcb) (w 0x3a379c79f001d 0x1fdc007471f8ffe 0x3e3ae800e8e67 0x7ca003c00703e5)) (q (w 0x340f9400b8016 0x7ce19d84ec801b 0x13ba275c33b09d5 0x13e40f944ed8676) (w 0x13ae27c84ea83e7 0x13da276c4f909d9 0x18544cc44ef8a02 0x1cee1a883f889ef))) (q (q (w 0x15c40f4853b0af5 0x23c23a1c5790e7b 0x31423047538556 0x2c00381dc8ebb) (w 0x1eee18083328f3f 0x23023efc3dd0af1 0x22dc35047ed8a4a 0x1fde07584608fe7)) (q (w 0x28da3fdc62d0cfd 0x113c2cd47ff889a 0x253c0cf49998b2e 0x15c1dc4a3787e6) (w 0x2afa53dc3ff07f2 0x16dc5544ac58852 0x2b2602a8230958f 0x924565c41b0b31))))) (q (q (q (q (w 0x28b61248a2c959b 0x150a4dcc9b905d9 0xdac2334acf8e1a 0x2b4e210839495a3) (w 0xcca56ac7410bf5 0x15642bc47f38fe6 0x161c29f85f695af 0xfca56cc93708fe)) (q (w 0x160c2fd4adb8d86 0x2b7622786088b07 0x1c6a56fc3190c11 0x149a570c55d0d66) (w 0x1252571c6610e0a 0x17043024ae58756 0x2ba620d846095cf 0x1202575c59d0bd1))) (q (q (w 0x182a576c139094e 0xa4c2e54aef8526 0x1b6e4c186da95e3 0x182a579c02508cd) (w 0x1172578c60515e2 0xf442a74af58836 0x2be62af854295ef 0x29121a0c3410849)) (q (w 0x41c2304a458726 0x12fc260834e95f7 0x16ec2148ab895fb 0x2bfe318871c9573) (w 0x10e2580c1c30665 0x2c0e232845d018e 0x1c642ae4b0586c2 0xd84296851a8abb)))) (q (q (q (w 0x2c161a28b04960f 0x1192584c4e70b11 0xd842324b0b821a 0x2c3e3678424961b) (w 0x15d2588c4f1160d 0x15da589c37f06fa 0x11921c1c5790706 0x10a42304b15820e)) (q (w 0x2c661b588d6962f 0x6ba58dc4f11569 0x13c42a74b1d820e 0x2c862148594963f) (w 0x2c82591c2010a3d 0xa6412d4b258b76 0x2ca620d8594964f 0x16242c380bf0845))) (q (q (w 0x158c1d2854e9657 0xf561ea80a4965b 0x2b42597c1cb0149 0xd442324ad1822e) (w 0xf2c1e085429663 0x2cd631887089667 0x138259bc36108b9 0x2ce62fd88ff91fe)) (q (w 0x1b5619986d509c1 0x14b423082b70a3d 0x8cc1164b3b86c2 0x2cfe0af8a06967b) (w 0x2d060b583b10929 0x147210bc031042d 0x1ab25a1c52106fe 0xf4455e4b4580f2)))))))) (q (q (q (q (q (q (q (w 0x11925a3c4f1163e 0xd8c2324b4986d6 0x2d36589845c9697 0xa825a7c6870339) (w 0x15845a64b518492 0x2d4e2c78606969b 0x2af25aac0d9019d 0x175c2fd4b5396a6)) (q (w 0xf3625383cc96af 0x2d661a2837d1605 0x162a5adc0eb15d1 0xe2c24a4b5d8836) (w 0x2d862b58af096bf 0x27363a389cd0665 0x2d8e25d84b7069d 0xaec5b2c59d0bcd))) (q (q (w 0x1aa449b83330bf6 0x100c27186f10dd2 0x44c5a446e994b6 0x2da6089846496cf) (w 0x138a374c52b0dd1 0xac10248bb9176 0x2db62b5860496d7 0x125420d838b1441)) (q (w 0x2dac28d4a218926 0x2dbe54f8b6b8a3a 0x2a7c2f682ad16d5 0x158c2a742ad8a3a) (w 0x2dce29a834e96e3 0x2d225a2c4051689 0x114c50c4b75822e 0x2de62958aa916ef)))) (q (q (q (w 0x28661a285351431 0x2dee2b4897b0c15 0xcca5bec567069d 0x56c2494b7f8606) (w 0x2e0e29582ac9703 0x2e162e182cf0bcd 0x1822535c3a514d5 0x161a5c3c5c30626)) (q (w 0x2bea5c4c74d1306 0x148c28a4b8b8836 0x17a25c7c5e5171b 0xc743054b91859e) (w 0x2e562e085e49727 0x15845cbc5370aed 0x2e6e018812c9733 0x2b4a5cec3511605))) (q (q (w 0x100c2bd441d883a 0x2e7e4c1874c95a7 0x166a5c8c5b91721 0xc0c3744ba1886e) (w 0xa9c17b826e9747 0x123a5d2c2850192 0xd3a5d3c3dd07a6 0x9942cc4ba987ae)) (q (w 0x1b40514bab8b72 0x2ebe2b68606975b 0x2ec61a7856b1555 0xab25d9c42d126a) (w 0xe2c39d42ad89e2 0x2ed62b1834e8e77 0x17a25dbc2350459 0x15342bc4bb98b8a))))) (q (q (q (q (w 0x23342324bbb85f6 0x21c20048cd86ce 0x2efe227834e977b 0x2f06229844f1191) (w 0x2f0e2f682d516dd 0x2b9e49a8ae7069d 0x16225e2cb630929 0x2c0a5e3c5a7049a)) (q (w 0xff25e4c34506b6 0xebc2ab8bcb80aa 0x2dc61d08b70979b 0x17ea5e7c0dd019d) (w 0xd142624bd18b3e 0x2f5620188f897a7 0xff25ebc27904b9 0xd442884bd98716))) (q (q (w 0x1acc39785ae97b7 0x2ba6574848097bb 0x2f7e141844517b9 0x282a5f0c3af07f9) (w 0x16dc2ca4a0b886a 0x17da5f2c42917c7 0x12625efc5fd17be 0x22a25f3c43702d2)) (q (w 0x102c4db48a98742 0x2fa629a857a936f 0x28325f5c34f081e 0x10d42304a0d881e) (w 0xab629582ac97db 0x1cf25f7c35b14f5 0xe0a39ec57907a6 0xf4450b4bf18ac2)))) (q (q (q (w 0x2fce33e825a942f 0xffc1a88a110a21 0x2fde110854897eb 0x147a553c203154d) (w 0x10dc5c042038406 0x11940638abe886f 0x1cdc2724b8186ca 0x2d861a48b608e6f)) (q (w 0x14cc5fcc2d90bd9 0x2ff61ec834e97f7 0x2ffe29982d30bcd 0x6ba600c35f07fd) (w 0x4040934c0382a6 0x2f262bf8bc8980b 0x17a2484c90905d9 0x11345444c078b86))) (q (q (w 0x302e0798a509813 0x15d4606c5ff0bc9 0x18e41764c0f8a6a 0x304e31a85109823) (w 0x76260ac13d0901 0x119260bc027018e 0x2cc06b4c1986ce 0x120408d844704fe)) (q (w 0x194c482833302f2 0xc0437886e70d52 0xf24223866a8167 0x1f6206bc17b02f2) (w 0xfdc24c411b82a6 0x9fe0b1843308ce 0x1e02223c2c91031 0x11c427b4653820e)))))) (q (q (q (q (q (w 0x206423886528cd7 0x307618385fc9837 0x28541b3848d0801 0x46e0aa811a983f) (w 0x1b52610c3931015 0x18ba36ac4710592 0xcca611c13f0286 0x17ea612c2c70616)) (q (w 0x309e18583330502 0x30a60a081450c59 0xcca615c3c70abd 0x2542616c2ff058a) (w 0x8542f64c2f882a 0x1f6252cca5714b2 0x1c408800d0016 0x30ce273851a9863))) (q (q (w 0x123a61ac2870c11 0x15e261bc4950196 0xf3c1dc4c398ac6 0x15441e983b49877) (w 0x30c64088c30987b 0x1f6261fc61d0ea1 0x2e82620c08b010e 0x165a621c7d911c6)) (q (w 0x2602622c2650b72 0x28243ec4c47827a 0x13540cf4c498186 0x8644dc4c4b8272) (w 0x13cc2ce85550bf6 0x31362198a0e9373 0x23ac5fe4c4f91be 0x270a628ca3b0a9e)))) (q (q (q (w 0x30c3f54c538826 0x270c04383fc98ab 0x22c1fd4c5798a6 0x126446f4c5986ce) (w 0x316e46f8433141e 0x316462d8c570fd5 0xffa62bcc531386 0x1faa62cc3670116)) (q (w 0xeb46298c59189a 0x316e4e188df18ae 0x2a3262ec9350925 0x2fd42f487010576) (w 0x114c3cd81bf0e7a 0x27443e3849316c6 0xd3c51c89631586 0x1f8c4e284f3073e))) (q (q (w 0x316c62e87d506ca 0x1fac21983ff06b6 0x315c1d68c5318b2 0x6fe4b288df1386) (w 0x10cc0df83f708b9 0xeb46298c590fd6 0x6fe4e188df18ae 0x1cf608881170fd5)) (q (w 0x124a546cb770bc9 0x9542c44a0f941e 0x1c96392858696ef 0x2f320dfc1bf0eb1) (w 0xd6c3f5834f07b2 0x270c2a7896506ce 0xd6c4ec4c53938a 0x1543f54c5788ba))))) (q (q (q (q (w 0x314c62884010046 0x10c421384f50aae 0x25944e28c570866 0x1192628c8df1386) (w 0x270a60bc45d182e 0xc1c4dc4c53957e 0x324411859b0b32 0x28243d587eb02d2)) (q (w 0x21c424d83d716c6 0x2e9c4ec848f0262 0x2594307839f0c9a 0xd9c62981bf09a2) (w 0x237c4e1845d06b6 0x208c2ac8a8a9373 0x1fac02c816b0aaa 0x4c43d580c30492))) (q (q (w 0x126c25b84610b32 0x23245e08a0710e2 0x314c30789c518a2 0x26e41a788df06ce) (w 0x25944e1845d06b6 0x1faa464c1bf09a2 0x1ffc23080c512aa 0xd3c46484f31332)) (q (w 0x314c46f89651372 0x270c22e835b06ce 0xa8c31a85169193 0x258c0fc82bf0c6b) (w 0x3ac39e89d30fc6 0x314c464835108c2 0xd9c3f58ac313a2 0x1eaa39ec9c308ba)))) (q (q (q (w 0x126c25b85fb060e 0x21c430789551373 0xd6c39e83ad13b2 0x13444b288df1386) (w 0x144437d8937037e 0xd4446489630a46 0x2bac62987e308ba 0x12dc3d549d18bda)) (q (w 0x274e09881370922 0x18e42a285f305d9 0x87437d870d0e02 0x2a2e3f185230a22) (w 0x27644648a8d12a9 0x270c22e835b075a 0x2a3639e896511be 0x57c146811f01c9))) (q (q (w 0x24dc4dc849108b2 0x178c54585110df6 0x27444e98a8d0a46 0x258c4f083510c1e) (w 0x2462987e31192 0x1cf41d689d910e2 0x237c4e1845d06b6 0x11840df84d112ca)) (q (w 0x2cac12789dc81cb 0xc1c31c872305d6 0x26e43d587450e7e 0x237c23b860f096e) (w 0x6fc26887e910ca 0x21bc4aa859f0876 0x27fc41189d301ca 0x1cf41d689d910e2))))))) (q (q (q (q (q (q (w 0x1f8c46f896512c6 0x270c22e835b18a6 0x6fc26888c910da 0x118402c8c5481cb) (w 0x3944e285570932 0x270c22e836711be 0x39662988c909ea 0xf5c5048c4f0fd5)) (q (w 0xe7c24c8367091e 0x11741ad80e5069e 0x39646f89c312ca 0x47e1fc8a0d11d9) (w 0x11663f580530929 0x1bee23284010046 0x109c1a7840b1385 0x1c8e4b288df01ca))) (q (q (w 0x1c8c466845907f9 0x237c07284331386 0x11641ad86fa88b3 0x237c07284331386) (w 0xd3c208876888b3 0x259407284270df7 0x270c22c839f09a2 0x1fac46681bf11be)) (q (w 0x10cc4e18459075a 0xd3a22cc8df01ca 0x25941fc835b0fbe 0x116424389c3084e) (w 0x1bea391c8df01ca 0x394213845907ae 0x270c391896511be 0x1062072c1bf09a2)))) (q (q (q (w 0xc1c4d841bf879e 0x219c5b189350f56 0xafc49444599326 0x1c8e18086fb8c1e) (w 0x2ea239ec0c503b9 0x1f8e24c8495089a 0x16543f5c28904dd 0x10d446848c98b36)) (q (w 0x237e61d83fe91a3 0xc0415f892b0665 0x10c42cd48ed8c1e 0x1654144859a9253) (w 0x9bc2cd492b8862 0x27a24b1c4311256 0x264c072816502c6 0x44c08787e692cb))) (q (q (w 0x148410782049373 0xd9423249c38a36 0x18b24e8c993138b 0xa8c0f0825303ee) (w 0x1aa43468c2d0542 0x217410e85490e2a 0x70c15f838b075e 0x1e2401d840109ce)) (q (w 0x41c4dc81ad1386 0x20844e880eb0226 0xd9419383251016 0x21544c980e50c1e) (w 0x274641a87e510ae 0xffc4e9c4130ecd 0x27740d6846493bb 0x14ec10a80aa93bb))))) (q (q (q (q (w 0x1f9a4f0c57b0ece 0x14452c834f1586 0x15e405480ab07a6 0x23744e9876707fa) (w 0x2782545c35b06ce 0xd6c54588dd13a6 0x264c49180e513ba 0x1e2246ec9d110aa)) (q (w 0x10d45aa49d18386 0x2776046876893a7 0x237426680e51326 0x278450d81ae93c3) (w 0x24524f0c0e5021e 0x1da42098c591412 0x2bec22881289517 0x39454581ae951b))) (q (q (w 0x237426689e11236 0x1440544a8b9326 0x264c3b4841307fa 0x278408989151236) (w 0x237426680e51516 0x246e209876891bb 0x5944d349e187fe 0x2a2e19380e4934f)) (q (w 0x1bea4eec9dd01c9 0x16640de886d04aa 0x2d8c22987ab12ae 0x31c3c5849318ba) (w 0x24541a780fd018a 0xd741cf83ad1046 0xff419280eb06d2 0x3944ee81af07fe)))) (q (q (q (w 0x7e4434886711ba 0xda648d8a8b101a 0xda44d3809112f9 0x3940fc88691236) (w 0xda6545880d11ba 0x230c4eeca110a29 0x21ac10e82ed0d2e 0x2a541ff83ab06a2)) (q (w 0x1eac180813106d2 0x21a40b3882302ae 0x23744d3809112fa 0x24521b4c91b01ca) (w 0xff408180fd075a 0x295c46e80e5035e 0x234055821507fe 0x39448d87690af6))) (q (q (w 0x250c48a436986d2 0x3940d68089010a 0x106c27389d48d2f 0x281c24c8557135a) (w 0x2a2e01288d694af 0x1a5e46e86970ed1 0xba418185611361 0xec42a78a570432)) (q (w 0x270c4fe84e910d6 0x1a4c4cf858d09ce 0x26b412a82a10d0a 0x208c20d843108b6) (w 0x43c4f480eb064a 0x41c3c582bf0226 0x26c60728327135e 0x116443483611385)))))) (q (q (q (q (q (w 0x1a4c2a482e909d2 0xa8434486850e22 0x26bc4d684ef04aa 0x208c518821d064e) (w 0x265222cc0e5064a 0x1a3415182a103ee 0x258c27385490e2a 0xec4518821d08b2)) (q (w 0x26c424c84930716 0x1e2c4f482bf0076 0x3ac0898107021e 0x20dc46e8697035e) (w 0xc9c4d787e910ca 0x394192882306d2 0x78410d862c88b3 0x94c125863905da))) (q (q (w 0x7e428b86ff0e02 0x21a41b585208d2f 0x24e237fc1f503f2 0x1bfc14f82bb0bd2) (w 0x16342c584e70b3a 0xbac34a86331306 0x106c21889ad04aa 0x6ac3d5830108c2)) (q (w 0x1164098815712ca 0xc9c19289af1046 0xda61b488dd01ca 0x11662ab8bb70a9d) (w 0x1d9234ac02508c9 0x2374219868f010a 0x1a541b484cf01ca 0x1a5607281ad08c2)))) (q (q (q (w 0x148237fc10f0efd 0x6b4072470186ca 0x244046800e9363 0x9fc34a80e5011e) (w 0x26c4072869511ba 0x4a421380e88123 0xaec15f877f15f6 0x9fc0e088f484ff)) (q (w 0x77c0f389630dde 0x9fe3ec87dd0de6 0xd441b5869713f9 0x10c44b1846709ce) (w 0x26bc00888f5135a 0x8409646958602 0xaec15f878708ca 0x207c3d381c10d2a))) (q (q (w 0x211c41987e1135e 0xda4267827f183e 0x55c0988325064e 0x24446e81af02ca) (w 0xdf43f1427f81ca 0x59434ac40107fa 0x13a44f34697875a 0xafc10e86ef0546)) (q (w 0x77c19287dd12c6 0x1b9439987d903f2 0x1004290838b0756 0x23d634b81d903be) (w 0x70c4768b630de5 0xc940d587dd0926 0xd6c22d86e503f2 0x1bfc07588f506ca))))) (q (q (q (q (w 0x1a5c08a87d9020e 0x18cc15246978226 0x5944a0849891db 0x5cc34b48f5875a) (w 0x63a34bc11311ea 0x1d940318853097a 0x1bec3d382fd0606 0xd841a746fb8e46)) (q (w 0xec427984530e47 0x1664249864d08ba 0x26b42188a0712c6 0x70c37d824904aa) (w 0x26bc3c38325103e 0x1a5c424868f12ca 0x3ac08a81070226 0x133c46e80e504fe))) (q (q (w 0x6ba13fc09106d2 0x24413f8163021e 0x270a048c8dd01ca 0xeac2ab427f86ca) (w 0x1a5e0fd899686d3 0x182430383dd0989 0x237627485868df7 0x69604881a501c9)) (q (w 0x23d604881a701c9 0x25061fe8a1f0801 0x162a4b2c1a70121 0x13343b349b1933e) (w 0x13343c449e78ed2 0x95414f49e98f16 0x2034266880a93fb 0x21b4266885e943f)))) (q (q (q (w 0xc0c30489249463 0x39419289f705fa 0x279c0e489e8924b 0x6c43078333057e) (w 0x21824f3c0e50122 0x1976160865d099a 0x197414f82551461 0x1be428a85230bca)) (q (w 0x24944f386a10d06 0x27dc214844f089a 0x19760fc80e5064a 0xff437cc3d30af1) (w 0x19741a788ef124b 0x1184232835106b6 0x248c60c89c513f2 0x19760728327143e))) (q (q (w 0x248e19d84f9132d 0x39404881a70cb9 0x109c50287ee8cbb 0x14142bb47ef88c2) (w 0xe7c4a049e78a06 0x25023f7c7ef02e6 0x10cc3f783ad13ce 0x197447a8c1908c2)) (q (w 0xdfc23241a5834a 0xba23f7c57b0cbb 0x1a4414f88f5847e 0xc0419986a10d06) (w 0x1e2c3d58941857e 0x9543b481c9038e 0xc940d8860f1046 0x10c44d68327135e))))))))) (q (q (q (q (q (q (q (q (w 0x264c072809108c2 0x1e1c4a087a693d3 0x6c43b281c9038e 0x27a4267881f04aa) (w 0xc9c4d783250c1e 0x2442308431135a 0x25940d2899301ca 0x19741a741a581ca)) (q (w 0xd0c4758bee8c1f 0x3940d481a49283 0x12f424a40918122 0x7e443440e582ae) (w 0x6a61af89ea834b 0xd7e1a7842d18b9 0xba24b2c52b0a39 0x21724c9c24b060a))) (q (q (w 0x3440bc49ad89d2 0x13a42c440d18276 0x26be29a85748277 0x1e7c2b483170c0d) (w 0x179447882850a06 0x165406685e9147a 0x155a4f4c5b50b2e 0x1d624f5c55107a6)) (q (w 0x25d24fbc7650106 0x69440649f98106 0x287e2188594834b 0x207c3e181370f4d) (w 0x295e09b87aa9463 0x23825d4c5650aa1 0x2ea25dbc1b1015a 0x1e7c4788bef844e)))) (q (q (q (w 0x140c51e85e9050a 0x165c2ca80cd0bca 0x27ce4f98610983f 0x1c3774c3b8606) (w 0x1f72627c87d0016 0x34413800b000e 0x1c00586e298a3 0x314e3e5800d0f96)) (q (w 0x23a62cb899911d1 0x15ec62ac3d90ae1 0x13c42904c578aee 0x317e278851c98b7) (w 0x17262e489fb0b95 0x27ee25084a30f6d 0x31863da84710ef1 0x318e43084710f11))) (q (q (w 0x1e8a632c65d0a75 0x15da633c8230946 0x1bdc0f94c698ac2 0xe4c1f64c6b8c62) (w 0x31be1a883f298db 0x31c624c864d076d 0x11fc1a88adb0db9 0x2b6e215834e8dbb)) (q (w 0x27ec3d484b110c5 0x2806500884e93f7 0x168c40087ed1119 0x181a639c4fb0b3e) (w 0x13a44094c758b6a 0x2b2e2ce8aca98ef 0x4624bcc9fb12f1 0x13124fdc4611522))))) (q (q (q (q (w 0x114c57e83d7126a 0x31ee0af849498f3 0xd2420c4c7d8762 0x21c04586e298ff) (w 0x320e01981269903 0x2c9e13c80b7164d 0x2bbe2b08aef139d 0x31e63038c790c15)) (q (w 0x15e2642c52b0aed 0x105c3ac4c878ada 0x1d4436283ee9913 0x2902645c4d30726) (w 0x128c09e84e30166 0x18740e087c90f72 0x5b602d816c8167 0x1dec561848f18ba))) (q (q (w 0x15dc291873708e2 0x113c2ce87d30f96 0x1f1457384b50c0a 0xd3c0e0861d0166) (w 0x1d6420a80910f8e 0xc5c18e87bf0f36 0x1f2c2018c8918f2 0xc4c30340b38ada)) (q (w 0xefc46047378b86 0x1c4427185431913 0x22dc3a7846f0dce 0x1dec0e0861d1482) (w 0x31142f4895f05ae 0x9dc3e487c10f72 0x1632646c7cf0122 0x13cc6464c8f9306)))) (q (q (q (w 0x131421d8aa90f9a 0x1f1c0bb849b08ee 0x24d457e87c50f36 0x170c3e5857b0a6a) (w 0x15842ac8b8707ba 0x18745494c8d8e6e 0x1792648c0911527 0x2a046464c938b86)) (q (w 0x1622646c5c30e6e 0x2bd45c44b9f973e 0x1f341a7895f06fa 0x15dc2bd851d0ad6) (w 0x13bc04887c70c3a 0x16d42e0820b0fa2 0x2e6451e85ed0b3a 0x1f2c6468c530a6e))) (q (q (w 0x9544af8b9e95eb 0xb4c28e87bd0f9a 0x2e642f684ef0416 0x16d43e8859d0a6e) (w 0x24430e8af50f7e 0xd02105c7c7147a 0x9541e480d306ee 0x5ec0bc84e309c2)) (q (w 0x18941758c1501a2 0x1a9c34889050c9e 0x4f419986a10d46 0x2bf43e2879b0602) (w 0x70c304849b126a 0x1ef404887c70c3a 0xa2c16b82cf0ef6 0x1f243e087cb0576)))))) (q (q (q (q (q (w 0x324c2f485350b86 0x1efc1058c530b86 0xe4c3e240d195ea 0x82e1c9848281a7) (w 0x124a327c417069d 0x1c942884af582c2 0x2c0c002836c8e4b 0xc6c3044b9f8872)) (q (w 0x165c15385e8991b 0x307a2a5c54b183e 0x1512550c4f11542 0x12843e24c93843a) (w 0x9bc0048458992b 0x2a0c6298c978402 0x13c42ca859b0b72 0x1e6c17e81909933))) (q (q (w 0x14bc64b851c9937 0x155c11a8a8318a6 0x1d7264bc4f1163e 0xdac3714c9d819a) (w 0x328602e8c9d193f 0x328e1b584350dc5 0x13c402e8ca10b36 0x10b43ae8c9e9943)) (q (w 0xd841a789990762 0x13c43e58ca113d6 0x17e42538c9a8ebb 0x184c45b873f0bee) (w 0x16543ea859d08ae 0x14402d8429164a 0x1d743e283b509a6 0x15641b0834f0ffe)))) (q (q (q (w 0x1f2c650855113d6 0x1f4c1b287c309e2 0x16542df8c968ebb 0x325e27889990852) (w 0x2c7c3e58003176a 0x2df455a4c9b8eba 0x1f2c1b58ca3192e 0x326c3ae8b1f09e2)) (q (w 0xac64c475d86c2 0x8d462985330a3a 0x14ce3ae84f1163e 0x14cc1e783d31581) (w 0x16dc3e5834f13d6 0xd84278875d0b72 0x328c2ca45339946 0x155a299c4f10a66))) (q (q (w 0x14cc11485510a96 0x17b22a5c4f10eba 0xd3c2988b430552 0x8a44f5854b0b6e) (w 0x1f2c1308aa318a6 0xaa6278875d0a66 0x27ac1a7853116dd 0x16dc2dc826f1506)) (q (w 0x2400184f10f96 0x307c154875d0a66 0xaa63ae84f10552 0x26643e589eb0e45) (w 0x314a2a5c4f10552 0x16e42a58229153e 0x1d7429982a90b2e 0x14b41a742a989e2))))) (q (q (q (q (w 0x9844cc85338ac6 0x8a458f89c318a6 0x83c3e5800300ba 0xaa445884f10a42) (w 0xaa42788521182e 0x98621a859a8453 0x14cc62985bf1641 0x148410787cb1752)) (q (w 0x8a42a882a91162 0x16c0ba420f89e2 0xaa615b84648453 0x243a15bc3ab07f9) (w 0xc7430645218c3a 0x23143a7453395fa 0x11c43bd454b89d2 0x164406682748ebb))) (q (q (w 0x106c2cd48b18512 0x243e1c98892918b 0x2a0e22e837f1511 0x165406282b30fd5) (w 0x1fae4cc842908c2 0x315a551c20f0fa1 0xdfc2f64b218a6e 0x23843ac4b6f88ba)) (q (w 0x2df6041880891c3 0x2ea635a80770c5d 0x1f622e3c5c7069d 0x320264bc0fd0206) (w 0x41464b4c81811a 0x2aee2dd8aba820b 0x1e7a559c4d51565 0x103c4d7479f801a)))) (q (q (q (w 0x2f463098bd0992f 0x2bb252fc4d314bd 0x135446c4aed89aa 0xd1e1a38a1889ab) (w 0x30fa46cc6131849 0x75c4914a1989a2 0x2c0630e8b009247 0xd0255ac9691569)) (q (w 0x13fc5ee43418672 0x14ce0f7853297bb 0x28fa590c1e91641 0x186436a4a3f8c26) (w 0x309630b8c268dab 0x1fb234bc1d10d2d 0x168463947ed89f6 0x297630d8a5c984f))) (q (q (w 0x291255cc4bf1571 0x70c36a4a4589a6 0x30ee30b8c3a8dab 0x1ba25d1c61d1745) (w 0x122c1dc46e98c3a 0x209c6284c3f80b6 0x26642e7859698a3 0x2bce0118af298e7)) (q (w 0x144a64cc49b0925 0xeac34a4c9b89d2 0x32861a18570993f 0x315a651c3cf0769) (w 0x141455e4ca58a46 0x32a61b68464994f 0x8b229dcca10a75 0x32862a8854f00ba))))))) (q (q (q (q (q (q (w 0x1dea655c5e70fa5 0x3438f4cad821a 0x32be44080070016 0x1182658c3930a91) (w 0x30c0b74cb3889e 0x32d61c3803882df 0x2eba039c3e100e5 0x77a65bc56d0b92)) (q (w 0x1404003800b001a 0x32ee00681d89973 0x1a722e6c44f0b99 0x167c40c469d8cca) (w 0x32fe2188a90997b 0x4ce09a81330c5d 0x1252660c0f10c5d 0xec44ff4cc382c2))) (q (q (w 0x2ac655885e8998b 0x181a030c06102f9 0x17042f4417d8b92 0x14ee29d8c568b93) (w 0x2f4264cc41b1931 0x17ea3a0c6130e82 0x1cfc565c4811596 0x331e3a888b70dbe)) (q (w 0x1f3a664cc990b15 0xa82107c7d1041e 0xb4c65c4ccb84aa 0x1b141f94ccd859e) (w 0x1745034ccf8ea2 0xb6c2f44cd180b2 0x335608986fe99a7 0x1e3c005800d0efd)))) (q (q (q (w 0x182266bc78f000e 0x1c3994a4d949a 0x336643c800d0016 0x336e006800703b5) (w 0x3400580070d1d 0x7e44044cdd9092 0x14dc2f64cdf9096 0x338e09b87a899c3)) (q (w 0x1622672c19f09aa 0x9542748c930e4e 0x339e2958b6a8e4f 0x1ec25b2c52316c9) (w 0xba4175821d026e 0x33a667286570d26 0x33ae422839310a9 0x338a676c415069d))) (q (q (w 0x11345484ce3828e 0x7e45114cef869e 0x201410e88149447 0x33ce30c88ba99e3) (w 0x33d630c84711481 0x33de04888230f06 0x2444368cf50f29 0x34003891499eb)) (q (w 0x1c0074cf98016 0x22f267dc00b001a 0x51c3cd4cfd8c32 0x4e43d14cff827a) (w 0x7e407987909a03 0x34164a58a5e9a07 0x33e2683c1b90ed1 0x1c3724cf990ce))))) (q (q (q (q (w 0x342643a800b001a 0x222a627c00d189d 0x15ea685c81903f2 0xdfc44d4d0d8826) (w 0x34461be889a9a1f 0x3140ee83ad1505 0x32fc44d85990a32 0x343c1a784530ffe)) (q (w 0x124c3268a35140e 0x135c51b4d138862 0x345639e8460946f 0x239c289859d1459) (w 0x22ac31986fd0bba 0x40408581da945b 0xb5c16781189a2f 0x254a68cc0090006))) (q (q (w 0x211268dc5210b86 0x1bc2614d1d8106 0x179268fc18d0312 0x9ba690c5070a06) (w 0xb6466e4d238012 0x24242414d2585ae 0x349e11d80a89213 0x1aca694c49b031d)) (q (w 0xb245804d2b8952 0x34be18586309a5b 0x34c625684a90d69 0x34aa538c46d14e1) (w 0x16ac6354d2b895a 0x2f41a04c6b8b3e 0x34d603181889a67 0xffa572c16115c9)))) (q (q (q (w 0x22c4be4d3780ea 0x34e6388854492fb 0x22dc39f8b571481 0xccc53886311a62) (w 0x1a8445b86e711b2 0xeac54a4d3b916e 0x21c1d683fc9a7b 0x350621e84249a7f)) (q (w 0x179a6a1c1430c3d 0x198c2ae45e78a56 0x15362a683fc8abb 0x1fca331cc110c21) (w 0x1552608c4d10376 0x15526a2c5630742 0x16ba6a3c563074a 0x252c5654d498e62))) (q (q (w 0x3dc30f4acb926e 0x4c1bb86ac9a97 0xf2401e844b0162 0x67427084e30bf6) (w 0x1cfc0bd8179033e 0x1a4432886370c4a 0x4dc25882eb0d32 0xf630a84d1060e)) (q (w 0x31a2058c3410901 0xe0c57e41798a5e 0x24d20bdc56d0c16 0x128c60a43c98706) (w 0x1a6622085b28897 0x18225aec59d16b9 0x128c45d4d4d8b6a 0x35462018ac09a9f)))))) (q (q (q (q (q (w 0x2e326a9c4070a51 0xdd42944d5586a2 0xa926abc5130a2e 0x350a6acc2470336) (w 0x3d46a54d43827e 0x356e23684de9a97 0x24824f9c21d13e5 0x15ac1a7492181d6)) (q (w 0x357e2e089b69abb 0x1a662c486990b19 0x18c4333873109d6 0x168c2c44d618c52) (w 0x358e37a81e109d6 0x18b26b2c48d0aad 0x18226b3c07d00ee 0x15842bc4d698b76))) (q (q (w 0x12840a38aca9ad7 0x26fc02c86949597 0x34ac0f04d6d8aae 0x51c4968aca9adf) (w 0x15ec2b78b72925b 0x10543274acb8af2 0xba25b9cacb0c9f 0x2ec5eb4d71843a)) (q (w 0x2a25ebc2ed05d2 0xa2c3034d7380da 0x2cb45734d75851e 0x35e620b89f49aef) (w 0x16c26bdcbd70665 0x35f62ee85e1088a 0x157a57fcaff0abd 0x105c2bd4d7f8786)))) (q (q (q (w 0x63a6c1c52d1b03 0x1c742af4d858396 0x646a14d878786 0x20c123819f12ea) (w 0x1d3c48e87510c6e 0x362e3848d569b13 0x2ed42bc4d8d8c62 0x363e04184d4976b)) (q (w 0x2e826c8cd6703c1 0xe4c4f24ba184d6 0x1ecc2cf87b693cb 0x365616087a09b27) (w 0x218212fc7fb04bd 0x34323fdc8990942 0x191c0a84d978a5e 0xf1c2fe4d998c4e))) (q (q (w 0x366e15e81e10d66 0x23560d088d5048d 0x97a6cec5371861 0xc3a12fc1d50176) (w 0x1a7613d830f8d3a 0x18a26cfc4a10bf5 0x164c60f4da1857a 0x8e464245938b22)) (q (w 0xde1c380369b47 0x15ea1c3c4a115a9 0x36962098ad58a6e 0x1e025becb7d0f79) (w 0x3662223c9a9088e 0x20c0d04d998fca 0x336e0058cda9b4f 0x170c6d4c2d70bd1))))) (q (q (q (q (w 0xefc03e8ba89b57 0x120c6258421087a 0x252c1bb88d30902 0x29dc45d86111482) (w 0x313a5d4c1390946 0xb043af4c4f90fa 0x36be1998dad8eea 0x1d9a6d8c52315a5)) (q (w 0x1f526d9c7770942 0x187c38b4c95992a 0x12bc25586b49b6b 0x20d4522883a8957) (w 0x234c62544af8672 0x36e61248a849b6f 0x198c31b824109a9 0x36ee0a383030ea2))) (q (q (w 0x36f627f84fb0bb5 0x1fca6dfc383037d 0x37063e987bd0582 0x312a6e1c52b0bd9) (w 0xf1c5704dc58c6e 0xefc2414dc78bee 0x127c53b88bb1296 0x372e036818e9b93)) (q (w 0x34c26e6c4030159 0x104c6b94dcf9a5e 0x374e0a388049ba3 0x372a6eac06f0315) (w 0x3840c54dcb863a 0x37c0924dd7896e 0x37c18d818c9bb3 0x57c0ad868e9bb7)))) (q (q (q (w 0x26ae4d588909bbb 0x377e187827b11cd 0x3ea5cdc2d11735 0xc043ab4de18c86) (w 0x379606f81289bc7 0x18a40cf82e51b11 0x6ec30e8a190c6e 0x28da172c2ff0106)) (q (w 0x36ea6c4c335066e 0xa042fc4dbb8c2e 0x379e03180a48503 0x1b411385650479) (w 0x37ae12a8a849bd3 0x53631386470299 0x145a313c1c10ead 0x101c6ad464789ce))) (q (q (w 0x120c20e84809ab7 0xb5c2dc85e8883b 0x37be020862c9bdb 0x21426cacd950f69) (w 0x32ba6f8c8090582 0x31426f9cc310582 0x1e9a6fac31d0636 0x20d44604df78382)) (q (w 0x21726fcc8570fca 0x62a6fdc8930942 0x23c211bc321046e 0x37f62ca8597019a) (w 0x37fe0a4814b0c59 0x125a700c3170f3d 0x372435a44978836 0x1f40cc819b0c5e)))))))) (q (q (q (q (q (q (q (w 0x874556419980ee 0x380e2518a5e955b 0x326a702c82b0f46 0x4dc0cf4e0783f2) (w 0x6d46db86e09c13 0x1a1c62546e19c06 0x6d43ab46878946 0x1ed462388608eaf)) (q (w 0x311e41788911132 0x1ed43e981371301 0x1f526dbc82f1132 0x1d62701c83109aa) (w 0x20c3df47578eae 0x6d45304e0b903e 0x109636684249c1b 0x1dea707c4e91925))) (q (q (w 0x1dea708c1bb0386 0x1e1c3c487831b1e 0x2c00387e69c27 0x11c44284e15801a) (w 0x216470a4e178f0e 0x3866238882e9c2b 0x226270dc2cf180d 0x1e0a70ec79908e2)) (q (w 0x12c43da4e199c32 0x1e9c25888529c3f 0x387e70f88989c43 0x6e63ac81b90ea9) (w 0x6240c7845501cd 0x38961d584589c47 0x197a713c79f128d 0x3282714c9f91462)))) (q (q (q (w 0xf4402f4ca18ac2 0x380e70188629c57 0x38b6418814710c5 0x383670c8e0d18c1) (w 0x1d82717c3d70985 0x38c60ce8767028e 0x38ce088811703bd 0x12426dbcdb71121)) (q (w 0xf43da4e3582be 0x20fc3fe887f1132 0x8744494e37905e 0x31f44304e399062) (w 0x226424d84a11c3e 0x2ef61d78bbc9c3f 0x38ee4fc8a010e8d 0x32ea71ec22b0aad))) (q (q (w 0x210a65dc00b000e 0x6740418e0b028e 0x319c4104e3f8342 0x172e65985ca98cf) (w 0x81a59fc3b1167d 0x27cc4434cb38056 0x27cc4484e419052 0x22943d44e43905e)) (q (w 0x13a45104e4594c2 0x1ec44f287a69443 0x33dc4174e478f52 0x2a41c280389c93) (w 0xf4461f40398146 0x30fe10a8cb4870b 0x3352039c23b00e5 0x140c6894cb5820e))))) (q (q (q (q (w 0x344e18c8df499ab 0x112a636c4d318d9 0x133c538444b899a 0x356e30c8d5a94e3) (w 0x32da4b8c9e712e1 0x13f45704cb783da 0x31ae0eb8c6a95c3 0x36622aec4fd0ab9)) (q (w 0x13f457f4d99906a 0x25ae4f3896a95ff 0x2d3a459c6191165 0x187460844d189a2) (w 0xf60da803c969f 0x2b2a4cac1d51329 0x7bc5b94acb83de 0xe1e30a838696e7))) (q (q (w 0x1a1a26bc4d713f1 0x134c6674687899a 0x5ee0f7817a93f3 0x2ea2496c4cd1259) (w 0x18645384ba9899a 0x133e2678d5a94e3 0x37a2608c6151b3d 0x134c1054ccf862a)) (q (w 0x31ae27f8c6a8417 0x1a1a1c3c4cd070d 0xc740bd44cd836a 0x1076269841c82f7) (w 0x2ea2269c6151259 0x185c6cd41b5836a 0x24b61a28c7e8d0f 0x181211ac23519b5)))) (q (q (q (w 0x2d842e34ba9889e 0x31fe0f889350c12 0x1ec26adc5591c1d 0x27cc5428d9b827a) (w 0x252c4cf8ad89b3f 0x142e28585da95b3 0x5b22c2c5850a91 0x166c249848f04d6)) (q (w 0x27cc6cf885c9bd3 0x1ebc09e885a9b3f 0x2fce0008bf29beb 0x364a29dc53b12e1) (w 0x364e2fe85f90962 0x1da261bcc370ddd 0x29e43d147578eae 0x21ba707c8311046))) (q (q (w 0x2b3460a4e379c6e 0x2416348890505d6 0xd3a566c13705d5 0x38243ea4b37966e) (w 0x2ad2704c8310f6e 0x37a62188de90ffe 0x2182035c06b07c5 0x338c3e24e4b8946)) (q (w 0x4444a14e4d99fe 0x83610682069c9f 0x1662728c1c30f05 0x132c1598e5388a6) (w 0x18c6c242b388c2 0x395e6b78a409cab 0x304272cc2bb0571 0x20b247fc4a111fe)))))) (q (q (q (q (q (w 0x175c2cf83330606 0x39760af8bc49cb7 0x24661ad8919069d 0x20a43e68a7510b5) (w 0x39860438be09cbf 0x49606c81cb0249 0x372c0c6831b0019 0x364018803315fa)) (q (w 0x286e0618a1a9cc7 0x1dfa106c20d014d 0x1dea732c0c3021a 0x3836075810d1c1a) (w 0x1dec70c88a518c5 0x32b2733c0eb021a 0x1662734c0eb0cbe 0x72c0c44e6b8852))) (q (q (w 0x7040dd879a9cdb 0x39c60dd87c29cdf 0x1f32739c4bd0925 0x6ec3714e758376) (w 0x39e673781591cef 0xb2461687ed118d 0x29273dc8b70d42 0x39fe0e58e7d8066)) (q (w 0x37be0f080131bdd 0x2ba2140c2810665 0x3ac740c7510dbe 0x66426a4e838cbe) (w 0x10e41a28ca89d0b 0x7540eb858c9953 0x2f2e02e8bca9d0f 0x127c44b8841184d)))) (q (q (q (w 0x290427b88c70e8e 0x176c2928e56984f 0x1d34455859f11b2 0x324a72bc8b70d42) (w 0x223416384e915fe 0x225c6138dfb1002 0x13dc53b870d1062 0x1dea6fdca41093e)) (q (w 0x29747348783028e 0x1d344558115021a 0x10e2744ccfd0806 0x324c23085591752) (w 0x243e787bf12be 0xbf42ea87f29753 0xd445c486090a22 0x119420d8439089e))) (q (q (w 0x2441584e908c2 0xdb2745c74d0dfa 0x12141a2838b07fa 0x1184232841b0872) (w 0x3a2c0a384d500ea 0x2474483271752 0x1c343a886df0c6e 0x100c520849b14ee)) (q (w 0x397a745cdfb19fa 0x10e2746c0eb022a 0xbb423082fd15ba 0xc9c3e68add828e) (w 0x20a4443821d1d1a 0x2b743e84e8f8012 0x20b44478327043a 0x37ec7478e891d16))))) (q (q (q (q (w 0x18e40048a410936 0x4547334add8c22 0x104c6d98cf29d17 0x1d0e3a18e8f8806) (w 0x90c34b8141033d 0x2274288851509f2 0x2ea419982c70bb2 0x1bf43a886370076)) (q (w 0x1c3445b86a10e9a 0x2ea6232835114ee 0x397c3e682591d09 0x20e443988291112) (w 0xbf45d48e410fe2 0xd241b687430c12 0x113c2268327068a 0x3a2c23084650872))) (q (q (w 0x2b74238846908da 0xc8c00487510c6e 0x2ea6654846095bb 0x33f42018bcd1d12) (w 0x2f32654c4f50012 0x113c22689cf1d1e 0x3a2c2308ba90872 0x1d4431b8ca908e2)) (q (w 0xc8c56e84f50012 0x1f0473d877a95bb 0x1e0a5e6c7bf0f72 0x3a345e68a7514ba) (w 0x1d3445580eb021a 0x100c520849f093a 0x13dc3bb4bcd99fa 0x75454387da9953)))) (q (q (q (w 0x382c1f94e4183a6 0x2ab43ea4e5f8726 0xe444604e859126 0x22dc35088d9148e) (w 0x25464a8834e8723 0x382c232839318dd 0x20c44a88941103e 0xae2637c8271056)) (q (w 0x18c03a88e9041a 0x1edc6548e030492 0x1d4431b84f31d0a 0x128c27b86110c72) (w 0x23a667e84031482 0x24c4744c7ef12a1 0x126c2018c6f11d2 0x13dc5208cfd179a))) (q (q (w 0x207a474c7510d8a 0x20c44a889411cbe 0x1f6c41588ef0722 0x1b144138825103a) (w 0xe4272fc3510ea2 0xcdc0a387c90f72 0x3a362508a471d02 0x380c53a80b70331)) (q (w 0x20044208e850faa 0x18e43a886371106 0x51c3e741998c22 0x3a162508e8d1d02) (w 0x1f0c747c94112a1 0x291420181470f96 0x3a22748c8bb1d02 0x3a4424d893111de))))))) (q (q (q (q (q (q (w 0x1d40524e9188ca 0x18c01981cb09aa 0x1dc43e788ef12a2 0x3a4443c87b10f26) (w 0x397c2258e850332 0x3a2c23084650836 0x23a4238846908da 0x18dc36f83270fd6)) (q (w 0xc8c56e84f30ea2 0x20c42018d6a9d0b 0x22ea749c4f719fa 0x128446c8a471912) (w 0x11b423488b70d42 0x32246b588309913 0x119420d842911de 0x3a4c2388e8b08c2))) (q (q (w 0x20743ed87510c6e 0x3222749c827104a 0xcdc19387c90f72 0x3a0420d8147148e) (w 0x1d4431b8e8b08c2 0x3a4c27b84710942 0x3a561918add1d0a 0x1f547308d8f10a5)) (q (w 0x100c3a886371952 0x214a74bc32719fa 0x1f546c787771cc2 0x119421488ef064e) (w 0x3a5c2388e8b08c2 0x3a4c44287510c6e 0x3a541918add1d0a 0x273c36b88f8910b)))) (q (q (q (w 0x33f4455849b0806 0x2f2a36bc74d1482 0x153c2aa850111de 0x10a4589836d075e) (w 0x11c4745846108ca 0x15843a886d70c6e 0xc8c56e8e85110a 0x2c4c4778950910b)) (q (w 0x4445618c6e95bb 0x13dc2018a5d0f06 0x22dc39a86e709ca 0x397a637c7510d8a) (w 0x2b0c23084650836 0x11a42368e191cce 0x1f741938c6f08e2 0x2542637c7510c6e))) (q (q (w 0x399e3e5877b1586 0x24c52e84d51902 0x3a164a083fd00ea 0x2ea4230842b1d11) (w 0x2d841dc8bcd1d0a 0x126c20183271262 0x1b9c6fd84e109ca 0x1d4431b88b70e6a)) (q (w 0x3a16191888518de 0x1f443e7899d15b1 0x6642508e81028e 0x399c3714e9394ee) (w 0x22ec7408403028e 0x1bbc6ad86049ccf 0xd3c215844f0e66 0x399c24d893116c2))))) (q (q (q (q (w 0x1fba6adca770e1a 0x2d8456d4e9596b2 0x356c24d88750dca 0xc9c7498e951cce) (w 0x11b474584610836 0x31bc742847108d2 0xc8c44287510c6e 0x986135826090eb)) (q (w 0x1a3a56dc4f30fba 0x2ad2637c6e31b1e 0x31ba6adc913086a 0x25444a08461086a) (w 0x1fac5e68d5b1262 0x126c2018adb064e 0x221427084e509ee 0x22dc373887509e6))) (q (q (w 0x2b6e19187510c6e 0x3a344a089511005 0x78c0f2841b136e 0x1f7439981e718de) (w 0x282c23087eb02e6 0x11a423683271d16 0x1d4431b8adb08e2 0x21d419184f3110a)) (q (w 0x27041198cb682e7 0x72c09448759942 0xaec3cc80d91952 0x21040888c271cf6) (w 0x244c44688311002 0x13dc24e849f12f2 0xc0c47f4adb9482 0x51c3ea48ff8b3e)))) (q (q (q (w 0xe2c52384851062 0x118420d832708b2 0x1d4431b86df1d16 0x2b6c23884f510ea) (w 0xc8c44284f510ea 0x27046394adb82e6 0x77c0ed81e703ba 0x5cc56d8a0b179b)) (q (w 0x1be41fc4173910a 0x23fc489488594f6 0x254247fc7dd0dde 0x35ba56dc3490816) (w 0x395c46c874108da 0x31be45b86a10606 0x156445e84030af1 0x29dc386821d0a8a))) (q (q (w 0x218c43a885d09d2 0x215c3f2882118de 0x217c42d84f5106a 0x1aec1f2839a9ab7) (w 0x11b4745893b1752 0xec6ad847108d2 0xf0c3a886370fce 0x29dc38685490a8a)) (q (w 0x21d442e821d09d2 0x216c42f8c6f10c6 0x13d441a88570fca 0x172c302439b9042) (w 0x444520849b0e42 0x11945618adc8d77 0xe6c08886bb18c6 0x87427485450ab2)))))) (q (q (q (q (q (w 0x31bc431887510ba 0x215c41a8a770e1a 0x208442d88590fca 0x5cc1cdc85f09ea) (w 0xdc428a46bb8646 0x1f9441a87ed1bf2 0x12a41998bd7047e 0x1a8442b830311b2)) (q (w 0x18e43a686fd116e 0x290445e83c50c22 0x22dc35089cc95bb 0x1e240868e88939b) (w 0x13cc59289cd0592 0x100c56e88630dae 0xa5452088bd0936 0x1b5e42d857f10b2))) (q (q (w 0x7842eb8d2b0bf5 0x1a8418188d90666 0x2b7623688b70e7e 0x23bc56e8e8910c5) (w 0x3a2c23084650852 0x1d4431b86d708e2 0x21643f28857106a 0x5cc35d86d79042)) (q (w 0x8cc65041738646 0x395c3774d5b9382 0x1b4437281cf0d3e 0x3a161a88b149ccf) (w 0x1f52744c6030791 0x34b43a38e3b0bea 0x22dc3508a410592 0x1e143be8c6e8beb)))) (q (q (q (w 0x1e0c3cc87910f2a 0x36f4075810d0bea 0x183a2fac8b70e6a 0xc9c2fa857b0a06) (w 0x5cc1d383ad084e 0x17d619188bd0806 0x1fc444688d91add 0x1e1673389128c1f)) (q (w 0x124c24a85f50866 0x17d60b98a410936 0x20a441688dd1055 0x35be72d85fb0606) (w 0x2e2423285d317b5 0x224c3cc84e9021a 0x126c6b7888d112e 0x1a8424c84950836))) (q (q (w 0x260c37e88b70e7e 0x31bc4154bdb8e9a 0x75419d84f909d2 0x2b7271dc9a50b0e) (w 0x20b443d883d0ff2 0xcec27c860e95bb 0x35bc56e85871c76 0x1cfc350846d1cb6)) (q (w 0x183e3a68983116e 0x225c71c89ed1125 0xc0c70c4d6f911a 0x118424d810d0e82) (w 0x2b74307841b0926 0x1c345ed838b1ade 0x1dfa56ec47114ee 0x118424c810d0762))))) (q (q (q (q (w 0x17da5edce4f08e2 0x35be39f86a11cb6 0x35bc3cc8e7f0eed 0x132c1a788bb0806) (w 0x13c28285590936 0x155c2a78495137e 0x22dc596847108b2 0x1a7c63786ee809f)) (q (w 0x1f7448986d1039e 0xec40274c6f8dca 0x2b745ed842718de 0xc8c27a85f51c9e) (w 0x28843c9404f82e6 0x81a2fac7910f2a 0xa2461a4a2192de 0x288415c80cd04ea))) (q (q (w 0xaec16485f5021a 0x126c2018493139a 0x260c0b98a41117a 0x21d453b870d0e9a) (w 0xa26191804f09ea 0x124c23084bd1c19 0x25ac2324add88e2 0x17d41a7810d0cba)) (q (w 0x24d22facb611262 0x100c4f3857b0cba 0x126c25e88bb1c1a 0xc9c56e84270bea) (w 0x260c386828908e2 0x1d443a68a770c6e 0x13c19184f510ea 0x5cc519804f82e6)))) (q (q (q (w 0x13cc25b8ab48513 0x11845ed81151c1a 0x1d4423886370862 0x5cc02783231482) (w 0x2b722fac2890936 0x18dc2188461022a 0xa2424d87511482 0x5cc02785f50646)) (q (w 0x14e45178388809f 0x1f9c27b89128513 0x11c474584608a73 0x217c72b88628beb) (w 0x37ec6de883510b6 0x2ea2517c8b70e6a 0x3a2c1a283490e86 0x11c42fa80cb0872))) (q (q (w 0x39043a88637145e 0x1d0e02781310646 0x1d0247fc8ff0fcd 0x1bbc489830d0962) (w 0x5840b4816b0de6 0x38e453c87b0945f 0x383c4ab8663043a 0x29e6098815f1467)) (q (w 0x29e43c2815b1465 0x198a53cca2f0262 0x183c4188e3912ae 0x4c473484610836) (w 0x183e0b2815f08e2 0xc0c56ec2bb169d 0x1f7448986e30572 0xc9c73281dd03b2)))))))))) (q (q (q (q (q (w 0x29e42388e4f0c1e 0x183e0278743145e 0x183c27a89bb009d 0xaec51082b88e87) (w 0x32445e8403184e 0xc8c3a188ff0186 0x326191839b009e 0x1184065832702e9)) (q (w 0x1d0c06484711cca 0x3822064c323009e 0x364c42087d51ace 0xccc13c81e10aba) (w 0xf146de8957150a 0x1a8439a873f0c6e 0x1d4452088bd1c1e 0x56c29e8e41116e))) (q (q (w 0x4c43c280af02c6 0x35921cdc4f51376 0x3994727846103b6 0x3244dd839b08e2) (w 0x13d4027860f0646 0x29747348e588193 0xc9c0ee81d9139a 0x22dc39a81311412)) (q (w 0x39a416489cc8737 0x109c1a781310fde 0x2d84193839b149e 0xa2c18f439b9262) (w 0x100c727839a8c1f 0x13c52088bd0936 0xd3a1cdc0c90d76 0x2d8449888ef0fde)))) (q (q (q (w 0x11842328489084e 0xe6c23883271cd2 0x32435d804f0262 0x13d4064832310ea) (w 0x64c09182b88193 0x9240e5820d014a 0x32a43cc8e6905fa 0x55473d82ed150e)) (q (w 0x210471c849b093a 0x1340298831111a 0x290451986390806 0x22f46e4853909ee) (w 0x48e0988e410c22 0x2c9419388e902e9 0x13c19186d70246 0x20c2091c4f30192))) (q (q (w 0x2cbc3b841938332 0x25447488e130702 0x24c44778a091cbe 0x5d402680530326) (w 0x126c250832702e2 0x106c2148e8108ca 0x184446985f51d16 0x32436b804f0262)) (q (w 0x11b423484710646 0x32402788d10246 0x126c247412389e6 0x343c688857c82e3) (w 0x123c6f489350bfe 0x25a40ee805b02be 0x24a450f832704d2 0x13cc09188d10862))))) (w 0x91c04f0192 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(14,62871522074282909435568268),(27,1049431081818857606),(28,50780788066544879878111366),(30,2535548817783202240660741470543901),(39,41210733276673834911023809606219186208),(48,5760867891106229390697611940495370),(53,71334740861516989502693515),(57,130302598029450),(72,95),(88,470969739345992489385703566724623493185554),(89,1139525616300965918),(100,41210976781964207136086848875268915232),(104,1139547606466412574),(105,8043492043707663343646),(107,25942769225122153660684405521167855158816384720922),(114,1139531115805270173),(130,716156463526002742),(141,6715331001493094449206),(143,1026937277166207174),(145,41210814522687377922723457297258627104),(146,55616380669045303061651592),(153,123615100178952994481725446),(157,13651113095330943262770),(166,1338782645162543749576811622776838),(182,7490215850328657715346),(183,8043492070650799120522),(184,120410617757789),(185,41210733363338402373192634910674501664),(188,139103993389225),(189,16979959965),(190,9335169527061367193780),(210,126456051793959),(212,113812943519879),(218,2596433185703174020308356240236573),(220,711652313672720417),(223,941365585442832528),(231,80273610948643),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,222108060123170),(241,92918531571846),(242,95117554827398),(243,99515601338502),(249,194621209362531),(255,1324114369164140550),(257,1044962120432017543),(258,100066833784966),(259,126455112851590),(260,126456052375686),(261,12765628834750780792858),(263,1040418382992457758),(267,8560118005452541993105),(273,1342130966965346314),(276,8043694749126906568850),(278,102266125508746),(279,128655344107691),(280,128654404575370),(282,1067478468093370536),(283,5111711970866114490478215791067284),(301,11289668611578937106450),(302,4206308038458818846738),(303,282270278373146871828672757766),(304,133605830877331),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(319,1040455772629549190),(320,940931148645387671458032295968),(324,64080743203954847624011921),(340,13289054375),(342,136905507037415),(345,76171292748752440910078108),(347,1058466322915647630),(353,13872496542762679066649),(357,9150125523854927757336),(370,2028481149145460049946601744252959),(391,37480390031619712922959900),(416,34458075586179676921987090),(419,138555177189577),(427,1468216364308684806),(428,1468229558448218118),(431,76473524235186243397812378),(436,1058470171944542378),(449,1933513),(450,128657693171867),(451,563013731606028348),(456,95792390635000443307907591013159370563243696151871520),(458,2028466290842674116885172300431366),(462,12175328519691929477130),(484,1139540463399444699),(486,68457777383735339923533166140278956061),(490,62871706699349633019265160),(526,57491443542417847953778846112267059206),(529,1522266157712302098),(530,1751962932847730706),(539,1094495670428213395),(547,136351656902713),(549,12765583798204147130397),(556,1058470170803519626),(570,297135835857880420980431011864),(587,990912328102002771),(597,123314123386407213708361757),(599,8634058081589755764803),(611,138553297944732),(612,932353984919879819),(614,38689205305889981880049678),(615,12987052816778924777545),(616,316941969902744220258676195350),(617,8458542304514273450104985848602655),(618,10551947470165694996494),(619,576504185160458262),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,15705358563),(634,16242229475),(635,563003285842886688),(645,930969599633468174883711811655),(656,2064513),(659,197919140266056),(660,197920146923592),(665,9335151509361906786461),(669,9298276034515498795176),(677,38689869460746878073749542),(678,8744815151213861757070),(686,490950638600355874),(687,200119438647372),(696,1135037413930401964),(705,940873120095320660024565923891),(706,109412029908191688335450154),(713,9187573052623585460403),(727,13724918087124272185396),(728,13724936101522781667380),(729,13724936103172250435636),(739,9335156008563756302517),(740,139104932765880),(741,1117027414004105366),(742,1135041812513841332),(743,1135043461982617780),(755,136905574113464),(762,47524931426697780667544829889757257760),(775,851282596570955932),(776,28992077918),(783,14351864145614343323654),(784,936862532081139847),(785,14499438098204019736582),(786,3514721),(787,85771571437601),(788,213311967100962),(789,34458075469069042502090770),(790,14942159955973048975366),(791,15089733908562725388294),(792,224856839192610),(793,3449143),(794,31133455732197912253612054),(795,3514655),(796,3547451),(797,2596457946921700691196017059119164),(799,127007553347786),(800,3186967),(802,3186971),(803,1612413468081176614),(804,3318043),(805,3350811),(806,120410617782426),(807,125358554357905),(808,3514653),(809,819742553489719320),(810,3383583),(814,15638012054),(815,4722789838828884672534),(816,216060746170402),(817,4722789854223926640666),(818,220458792681506),(819,3187043),(820,3186987),(821,4612231007314720849945),(824,14647165200672710262850),(826,3383599),(827,20335034462),(828,3547439),(829,3186995),(832,3350835),(833,3383607),(835,4237311745521495003116912528502995573461671970),(837,1292563332980850710),(838,3547447),(839,927821796849270862),(840,3383611),(841,3416379),(842,8412701699742960402574),(843,31133529501157608485175306),(844,921139219441970303187357696050),(845,940905462587629487205928108092),(846,37480390031619712855851036),(847,80273610948675),(852,3547457),(853,3285329),(854,2028448957264014187361744988487686),(855,7674777888648294695046),(856,3318091),(857,14942313105852063088706),(858,15052993570294320398402),(862,3318099),(863,2892111),(865,3481935),(866,3514703),(869,3318109),(870,3187027),(872,80273610948709),(874,4464548966684787441689),(876,2842911),(877,3039579),(878,492728548786953075409384194062),(879,3514715),(880,32342344752912628957028366),(881,711649014735487006),(882,1035908187906162790),(884,616563959642325041009066999840),(886,10604257310),(887,1089951383434608754),(889,702641815480746012),(892,13960323275),(893,9335151499467107565724),(894,3449191),(895,5866749245605387747352),(896,127008761307302),(901,13392912726992163143740),(902,3416427),(904,3481963),(911,1116972981198831736),(912,139104060407989),(913,1040456872476901575),(914,35063091988392191936053318),(915,35063092006408789804146743),(921,1053922586415644778),(923,1139547610761617589),(924,127007486197902),(925,114363101438023),(926,98416425255046),(928,4612231017210527318076),(931,4722911482202540408888),(932,1135035761374363817),(933,4722929496601989464156),(934,28186771550),(935,28455207006),(936,28723642462),(937,837771247530205330),(939,86871888756769),(942,5829855740962542395422),(959,684627416971264024),(975,1026919683100868776),(989,11806492700365767835677),(1004,819735405792378934),(1006,837749804301860922),(1007,14832763085),(1009,8412701700842472407194),(1011,981864992377716826),(1013,133605831123130),(1014,299613227610234533880162320418),(1015,13960290454),(1017,576512433376919584),(1019,1720343),(1021,9298276025712023183453),(1023,133605831188693),(1025,1135006073687965820),(1082,9335169527061300396218),(1090,1053962173532463302),(1101,16309248198),(1102,196819561537603),(1103,196819561537571),(1104,113813011112078),(1105,1720391),(1106,10551947470165694996502),(1107,708176663915671796788658708502),(1108,1058459725644046478),(1109,3449209),(1110,3088705),(1111,837722313356206107),(1112,134704335896755),(1113,299616551934922587820161171488),(1114,2892063),(1115,27717009502),(1116,316949224343213723158590046230),(1117,4722803383716721328160),(1118,4722803383716452892704),(1119,990912324880752787),(1120,30226244885683271100694562),(1121,3481959),(1122,133605830836307),(1123,4722911475605470642232),(1124,8966135548799832473746),(1125,133605428519114),(1126,13960339591),(1127,1026937277300465809),(1129,3547423),(1130,28411306458600357314609166),(1131,13288808583),(1132,1441220608355901472),(1133,10551974509357457203214),(1134,13651113095330943262802),(1135,70730204160228680669446282),(1136,10604380193),(1137,1094477525801844870),(1138,981898531575742554),(1139,1396182408629731366),(1141,14027399318),(1142,1896045683048497174),(1143,8486529211183694143622),(1144,837771247731761298),(1145,139104596893867),(1146,1414163272303001639),(1147,37782510797050629058805791),(1148,139103993397456),(1149,139103993151658),(1150,139103993348298),(1152,10201604120),(1153,707150362641645626),(1154,68626344792006845190309010120823250970),(1155,2892123),(1156,232760536037143348928926007322),(1157,2580767),(1158,12483305530),(1159,9298212923638247186507),(1160,14630789210),(1161,1134987379708313724),(1162,80273610948704),(1163,6862904954082770862138),(1164,76472970792327787375550618),(1165,14027448416),(1166,3481903),(1167,5866722219609308266574),(1168,1396217599444312102),(1169,445884951620042758),(1170,114363102503054),(1171,4464634531777025081376),(1172,133605831172274),(1173,133605831172277),(1174,117112015798416),(1175,1292563883072208918),(1176,16980418780),(1177,2547999),(1178,1139536064883155144),(1179,3416445),(1180,136351656443961),(1181,14315123807345938333762),(1182,16980418748),(1183,139104933011640),(1184,1053962173465305238),(1185,14698070163),(1186,139103791874253),(1187,1139547611231699122),(1188,1094504467595583658),(1189,3416411),(1190,139104933011688),(1191,2744607),(1192,1139536064279085256),(1193,2031745),(1194,990912328639307915),(1195,138548934582331),(1196,1035930179346415677),(1197,1089973374874959933),(1198,8633787858466026315806),(1199,8929278060856559296542),(1200,1053905541636317280),(1201,8966135553747634798738),(1202,136904701657254),(1203,981870487116439579),(1204,16309330130),(1205,1044961571615858822),(1206,14295416979),(1207,13960028327),(1208,136355281420456),(1209,8486340030308973068315),(1210,4722789838828884639758),(1211,16711983288),(1212,138553096110173),(1213,129206173802669),(1214,1040445877024596103),(1215,1414189110893436954),(1216,11585118287070851473434),(1217,3449203),(1218,770203506942501000),(1219,136351858475181),(1220,32342455320772237928316934),(1221,1035947773277192231),(1222,1026941125725356232),(1223,113813010628743),(1224,7674750867052342616200),(1225,11585118260682304167978),(1226,30225580726326077035724806),(1227,30225580694789332557447174),(1228,133605831123122),(1229,1612345298024710199),(1230,9298275992726473170974),(1231,3416435),(1232,1360145915297710094),(1233,1117021357562339383),(1234,13651153631026661179442),(1235,986375739971518560),(1236,136349642858551),(1237,1117021362931564587),(1238,8634058074443668545626),(1239,136905037054153),(1240,1878064824006098994),(1241,990912328639144095),(1242,14094090311),(1243,125358554357967),(1244,981872140075745370),(1245,129207784136843),(1246,716155363678830688),(1247,129207784038539),(1248,139103993348266),(1249,1040455772025569414),(1250,15503843478),(1251,111834973357709642949214290),(1252,837732759052410931),(1253,139104597278781),(1254,626464155521392693811075285024),(1255,139104597401820),(1256,981868288160776225),(1257,73448811289628777125167251),(1258,13651108582383788974135),(1259,111830102944390724457275474),(1260,9335079442422691348680),(1261,120410080764051),(1262,1612403022720712742),(1263,990912328639144083),(1264,113812742193248),(1265,11585073225236054728730),(1266,13355929156955451023419),(1267,229),(1268,9335174031210683580598),(1269,129207784546474),(1270,13355960682153647882282),(1271,139102985756733),(1272,35063092006408789468790858),(1273,4722848419710847377458),(1274,129757875929289),(1275,113260302041103),(1276,4722776353871411855374),(1277,945855987910377618),(1278,11437499272096421175334),(1279,986403780672577675),(1280,9298248997517256466510),(1281,1058466323049865370),(1282,13893181590),(1283,133605361270938),(1284,114363102093451),(1285,16308953235),(1286,13893189833),(1287,120960977617043),(1288,1704041),(1289,14698586310),(1290,115462613680263),(1291,1026942225236975816),(1292,28723388447),(1293,1269907),(1294,14832803990),(1295,134156727894235),(1297,3837386676579871416342),(1298,16712007797),(1299,833265998635532440),(1300,1914089222441615402),(1301,1135044011537268948),(1302,8539496120686536751460354921783334),(1304,7600896314770914394139),(1306,16309248150),(1307,23879015370781403396653070),(1308,1094498968963555482),(1309,1058466322915647686),(1310,16712106153),(1311,4612231017210527285304),(1312,4722803383716721393696),(1313,4722789871818260496410),(1314,4722848418613416312911),(1315,563003285842837578),(1316,127007620407462),(1317,1099011915513651410),(1318,139104597278893),(1319,8634067138824709456076),(1320,232749654376493142173167042574),(1321,1441220603993653277),(1322,7505387856700126030729720984199195),(1323,702614322387607579),(1324,136902553567369),(1325,16711999696),(1326,1693467817221488665),(1327,104576031414278396255133725),(1328,86441664356061815668711446),(1329,68916557171886655438127242),(1330,127007687565462),(1331,12765709902292852490266),(1332,900821639964467334),(1333,1139539913509396685),(1334,936862535235395729),(1335,127008761110697),(1336,12987052816778052313120),(1337,871548477747684348347361263641),(1338,38689094625413994817773590),(1339,27918336094),(1341,8634058125577939419334),(1342,14094360755),(1343,23287824478),(1344,136905574162641),(1345,128108541395150),(1346,4722789854223926706202),(1347,4722789853673566847002),(1348,126457931743432),(1349,10268827783),(1350,7859141725703306944662),(1351,4722789852024635015190),(1352,1720455),(1353,436900847076179993),(1354,114363102478471),(1355,932356186828890247),(1356,115462614106247),(1357,1950088878576943126),(1358,136904768413865),(1359,136904701657257),(1360,9187577560622870356153),(1361,1058472916629209118),(1362,1121529913046130869),(1363,1040455772629557383),(1364,16712106215),(1365,1139547611231781084),(1366,11585037213481465954335),(1367,62870046267194771252543623),(1368,114857140170671187523502140),(1369,12765561280205473407007),(1370,9298276039463033012434),(1371,891425031574011810672575840326),(1372,1139544310682984601),(1373,1139544312226996437),(1374,8707921672962785788108),(1375,15503868111),(1376,136905037242576),(1377,14295441555),(1378,133606166667471),(1379,136905507004629),(1380,128654404575375),(1381,136903426441389),(1382,11584825526706189361181),(1383,1878060425422848074),(1384,127007687368839),(1385,1900625),(1386,16711811241),(1387,1704045),(1388,69288605738238080202272175032671887442),(1389,1139536063943516360),(1390,101711335620639),(1391,1139544860908806301),(1392,4021867635813772755010),(1393,3874275677621411282978),(1394,8670960626971927077021),(1395,76473745632148873740386504),(1396,12765822490634336559130),(1397,16711614581),(1398,12765709898993713274909),(1399,139103993299125),(1400,9335169527061367455956),(1401,14094033031),(1402,990912328639144093),(1403,1062978719844114637),(1404,110025605586145804856950858),(1405,14094164121),(1406,1139536064882999453),(1407,558506282278354978),(1408,1441205211099496473),(1409,133055538430150),(1410,133056410894537),(1411,15503999177),(1412,1666456664482406450),(1413,13289054361),(1414,15503794326),(1415,1801502528748806162),(1416,133606435250377),(1417,15839338695),(1418,13288857753),(1419,16309198998),(1420,15503401095),(1421,623996742166823858302160109778),(1422,720663361889706126),(1423,1094504467595583690),(1424,138555177124009),(1425,1044962120432017577),(1426,139104530219221),(1427,1378133375638200343),(1428,134156727894099),(1429,111838108835827811588194388),(1430,129207784661197),(1432,1228871),(1433,1630361895557636173),(1434,198468560125986),(1435,1040456872476950732),(1436,2596457949339663019897467078934560),(1437,127007687516343),(1438,103916332474506),(1439,1094503916765421707),(1440,1058466873409495179),(1441,127008761258150),(1442,1115169303443433507736411460740919381498912774),(1443,73450951463264434129682638),(1444,15503376519),(1445,13490110599),(1446,139103993217225),(1447,53330340937759),(1448,1396214294534086678),(1449,5132051339918259620950751416254652),(1450,63475173277808086433841299),(1451,940873120095347681622732800057),(1452,133055538405577),(1453,679959),(1454,1666466566462398514),(1455,120960977158219),(1456,1139547061408727245),(1457,1026942225773822109),(1458,136901546647657),(1459,15503450247),(1460,13288857735),(1461,1044962122311057576),(1462,139104597278925),(1463,136903292166328),(1464,129207784562893),(1465,136903426154641),(1466,15503646855),(1467,13651113095330338922551),(1468,9298280542513240244445),(1469,1139539913106604205),(1470,927841589400092687),(1471,11806492736649853075488),(1472,15503843475),(1473,16711999714),(1474,1139547610493149365),(1475,1139547609687875765),(1476,4722888963654916227154),(1477,10671562835),(1478,1612416766616059942),(1479,13208990287230585585702),(1480,136905506611381),(1481,1139540462862180509),(1482,139104932921557),(1483,16712040617),(1484,139104932946089),(1485,6752269527285920612497),(1486,133055538430023),(1487,73148498570860252624437448),(1488,1094498968963309715),(1489,616563959642325041009066991648),(1490,12416606363),(1491,130306826453197),(1492,73148498570856949995421830),(1493,1121529911972421813),(1494,6383294111765278867592),(1495,139104597016749),(1496,76473745663674071199154376),(1497,76473745663674071132037320),(1498,1058471270986416328),(1499,936825697434083359),(1500,136903493353653),(1501,71032066662228218187497626),(1502,1058459725174284427),(1503,1103507267192979656),(1504,1103511116020621519),(1505,1121523866068074649),(1506,8412701696994047139994),(1507,13651153627726985224245),(1508,119860660609139),(1509,114363102224523),(1510,9150679564471803920518),(1511,64383048328715367900954771),(1512,14020088512500852293692),(1513,995415378108162204),(1514,139103993397329),(1515,777460802746696892727100358698),(1516,114363101986891),(1518,297140974714950986839901093940),(1519,4237315833064303522959802078134545244209348674),(1520,1058460275534053515),(1521,1121529913046376658),(1522,136905506963669),(1523,1094495119531794579),(1524,16711811273),(1525,1121521665769595084),(1526,16308682899),(1527,129207784399021),(1528,16980467913),(1529,1338782651207984607975840436797446),(1530,13208805619307515797602),(1531,13355924648406880313355),(1532,136904768299161),(1533,136904701190297),(1534,1067478470241165512),(1535,1121530463137489065),(1536,936862535436583047),(1537,5903674262249538740366),(1538,720660062952120456),(1539,139104932528309),(1540,1035949424625959112),(1541,232749654376493142173167067150),(1542,1139547610829095133),(1543,1139547609755156681),(1544,14020088509750865256508),(1545,1400676665629884486),(1546,104575551798932480008347677),(1547,13288923274),(1548,13892763783),(1549,74960116147105199498666038),(1550,114852675792881974466011165),(1551,9187577560622870315190),(1552,8043600130098720235574),(1553,123615100291544634567647238),(1554,14020966716625668972576),(1556,122407096840658888262115334),(1557,200119438647377),(1558,11806492700365566509081),(1559,16980222097),(1560,819754099772031030),(1561,127558852591715),(1563,73148129640476875603099762),(1564,15772287181),(1565,563001634427650090),(1566,71032730812578762820239498),(1567,128103306305670),(1568,7637771781922016583734),(1569,601707171482019217629267410998),(1570,1121529913046163637),(1571,777502516148493557006649753720),(1572,62871780391747587306209334),(1573,10551947455322220896270),(1574,14698111123),(1575,1089970077414260850),(1576,837768498281513018),(1577,810742502202261534),(1578,1135037413930442924),(1579,138554170474668),(1580,114363102011527),(1581,1094503917571063974),(1582,9335079442422691332250),(1583,1094503917638443174),(1584,9150287705671201398812),(1585,9150566928848098377817),(1586,1117020816128934038),(1587,981886983817895994),(1588,16980467944),(1589,563016481727365219),(1590,12322906976431257542726),(1592,8634062630277010899082),(1593,9298276039463032750258),(1594,1139547611231781052),(1595,8486321992267675230262),(1596,9335115476167445512380),(1597,990912328102027403),(1598,1058466873409249419),(1599,76473708765677375007981749),(1600,932325396946477086),(1601,7416311777694326096017),(1602,16712040679),(1603,16980246701),(1604,1427417853996022267686016137298691514773553184),(1605,4722848418062922276878),(1606,1139544860908757149),(1607,1896078671618916402),(1608,53332488683545),(1609,1630362445917470779),(1610,9298140884736309698590),(1611,136905037045961),(1612,120406858768467),(1613,13208386729564038815782),(1614,1466515),(1615,8670996655768945770638),(1616,1139539913509126316),(1617,981899631557959818),(1618,138554169983081),(1619,8671001163217602461900),(1621,9003056044249485082654),(1622,824245603361079320),(1623,1116991675178483832),(1624,13355924648408021327914),(1625,126457193234599),(1626,87421308977176),(1627,1139547061408465069),(1628,124806650757288),(1629,1026919682631073959),(1630,9150404784419448447030),(1631,16309248135),(1632,1012654900665982928595003260938),(1633,990912328102273181),(1634,1058466323049701515),(1635,4929066279031579845472555744329754),(1636,111833718681875605451677746),(1637,11437499272096421175318),(1638,1121521114201645228),(1639,1058448728380383377),(1640,133605361016971),(1641,9187577527084074205336),(1642,133606300934298),(1643,810742502202212376),(1644,1053941280395296874),(1645,1026919682631098536),(1646,927840490828922958),(1647,1035941176207327271),(1648,16711614633),(1649,981870484633411611),(1650,708167594684214036332414230542),(1651,1121523315976356008),(1652,38884340828268089574263395281212268558),(1653,981897975645864011),(1654,1026937277300408465),(1655,1026942224767189127),(1656,1053944579600334891),(1657,4464548966684787605536),(1658,8928908745346887942176),(1659,6862873409089941487648),(1660,98967590600800),(1661,1026919682631073936),(1662,4464548966684519170080),(1663,711654509138894875),(1664,6862891406993494630427),(1665,8486186851288941322263),(1666,126034464712438064106168349),(1667,79167052046361),(1668,1035926881885814886),(1669,1117019163639873575),(1670,15570952337),(1671,133606300934345),(1672,133605361328329),(1673,1139514620849135674),(1674,115460734533766),(1675,94018513068170),(1676,9187311814154826997899),(1677,16443154561),(1678,113256140365839),(1679,5111707026057354508643886771110033),(1680,2040037),(1681,837769598330101899),(1682,9187406391946964574286),(1683,8744693534779314937998),(1684,6936696433977169379421),(1685,122408351372412926619615298),(1686,1441218407722090521),(1687,1842040973782655010),(1688,123315045737123898500644930),(1689,34458075586179676921987099),(1690,56825417187140972093513867),(1691,114363102445583),(1692,1914089222441812010),(1693,174245343505373811973390587704252790226976),(1694,1058466322915647623),(1695,986402681496150155),(1696,1522279352187379730),(1697,117570471193471488694116358),(1698,129206509478058),(1699,129207314784426),(1700,15053083660431359901748),(1701,117570471175457090184601610),(1702,1139547611231649980),(1703,38689205319406831364472861),(1704,136905037242449),(1705,13282196222757032304719),(1706,1612416773058781222),(1707,13283268087715086483494),(1708,767614100285683726121861111835),(1709,1139539913509150906),(1710,1139541013155184840),(1711,9335174032309725307087),(1712,61479310120983581885907998329176211490),(1713,8195009592078595304595242908794914),(1715,14942159955973921456143),(1716,1139544311153205436),(1717,16980467920),(1718,71032804635591001771688075),(1720,1414189110893436978),(1721,7674624745370176069774),(1722,139104060121269),(1723,626472924218595103827916710088),(1724,129757875871889),(1725,53175488824959289673200832312542314528),(1726,7627107077052457967525339045756980),(1727,200119438647371),(1728,15570903185),(1729,15503794321),(1730,66497856761726133561598092),(1731,224308694458443),(1732,2914887322415409610766),(1733,15054155518791203438630),(1734,886401339703400408729478545442),(1735,10551947481162623221791),(1736,30225580694789333429927951),(1738,1116992773615460380),(1739,127007485927569),(1740,539769060099315557196938428422),(1741,8633778846318163615771),(1742,9187527987488173162550),(1743,579421830598687629373568671794),(1744,1747451634826797090),(1745,136904701354157),(1746,136903090577553),(1747,10551960991959693385750),(1748,136905573703833),(1749,139104932503705),(1750,136351656837177),(1751,96723215973965199523151904),(1752,860241),(1753,1135026962529263709),(1754,13466420430076284846086),(1755,777502516148493539412584661112),(1756,6604510890821396422682),(1757,4612109406824099479583),(1759,1062964424850628752),(1760,614073271440088721703009779742),(1761,16711999672),(1762,15827716260403152658446),(1763,517250467903347457704092858406200857395266),(1764,38689205319406831163146266),(1765,76472675437228434505547921),(1766,720655664368648273),(1767,309515236545922659105995464738),(1768,7637731257222756966542),(1769,6863008500583537827867),(1770,66498483964537087903039633),(1771,66196547657538609962229900),(1772,55617266144289887205113992),(1773,76472675473257231524511897),(1774,8080601732130087682126),(1775,51510100155068057785471501310051500060),(1776,14462490561363849658374),(1777,85771571142715),(1778,6789217058629136621718),(1779,62870046285209169762017416),(1781,38689869402176441069002778),(1782,136905506594969),(1783,247607957051754753504219119631),(1784,1117005969499996217),(1785,9150404814659709632569),(1786,8486484144393913065499),(1787,927827291655487521),(1788,8043185786288417079348),(1790,9003105606937009922230),(1791,122407096840672632358789126),(1792,76472970657206052846985384),(1793,708177872841491411418101317646),(1794,7018293135022669957784852675117087),(1795,13208386729564038815799),(1797,927843788423381007),(1800,86871619936289),(1802,981883686357368922),(1803,9150512885652569923662),(1804,9150422813660022513722),(1805,139104932520117),(1806,9298275989428407902297),(1807,76171477279204534488146013),(1808,9298086840441269624910),(1809,465519862336850895076083253388),(1810,8670987648569691291786),(1811,626472924476817994559859818664),(1812,4178636939805184104236677517795350),(1813,66800715464475091397607563),(1814,9298140900131283918875),(1815,1135028616763703505),(1816,708167595791243879977809338390),(1817,124806851911818),(1818,8117553796212875042955),(1819,623996740063539188493866762271),(1820,1135035761441079339),(1822,1058470170803527819),(1823,5801308950768048777618012655312918),(1825,614088988508761394305948942386),(1826,708167594684214036332414230550),(1827,896339318646771018263444283420),(1828,9150422813659686715424),(1829,9150566911255912357917),(1830,981871590654828571),(1831,14698340499),(1832,837753100084658209),(1833,1094496219781808306),(1834,66497856761726133561598091),(1838,8412701696994047139979),(1840,1058460275534078091),(1841,5132014178744612506526785484234889),(1845,134156727787698),(1846,56825306493165181198278796),(1847,86871888371745),(1848,927828391167115297),(1849,1139531116342124698),(1850,1035914782559707169),(1851,5829828728713110102049),(1852,56523111936245023673950241),(1854,62871558931738411075223692),(1857,38689094629935186631188506),(1858,10671562823),(1859,203417369329699),(1860,1139536064883155133),(1863,626468390451547073798192357526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c21882b3091d 0x1640af85550ac2 0x48c0278bcd00b6 0x13c50d81730192) (w 0x3260e18754809f 0x32543e7820b0f85 0xc0c1c341238f8a 0x1f443ea87bf133a)) (q (w 0x15e20b9c1bb0f8a 0xe4c3e181938826 0x324c10e85590a92 0x1f144af87cf0f7e) (w 0x21d40dd8a770e1a 0x238473a832302e6 0x5ce27a804f064e 0x666737815d1cf1))) (q (q (w 0x3982106c4a115d1 0x9744f942698826 0x191c2a742b38606 0xe541c581fb06aa) (w 0x1f0c20d84cf08fe 0xacc3e7826908c2 0x5242d585a90ab2 0xc0c10683870bfa)) (q (w 0x1b9c2bf8c950faa 0x1d3437e88b70e7e 0x1f243e28a771296 0x104c747420d8f72) (w 0xfb42ce850a8567 0x126c26d84dd0c0a 0x279452285490ab2 0x11843e1841b0726)))) (q (q (q (w 0x1cd43e7821d0566 0x1b0c53b870d116e 0xace3e587c50e9e 0xe6e4a8865d11f1) (w 0xacc1cd88eb19d9 0x1f2c3df820d1572 0xa5473b810d0376 0x39d473788e11c22)) (q (w 0x274a1cdc04f064e 0xc8c1cd826b01fe 0x13c1938e111cde 0x23ec15940ff82e6) (w 0x6ec3df820d1572 0x39dc1148059021a 0x39bc4708e11052a 0x286c02781991cea))) (q (q (w 0x3fe0b980ff064e 0x15ea0b9c1c10de5 0x11945cd88ef18ca 0x375c0dd87cb021a) (w 0x23840d88e7700c6 0x3fc1938e111cde 0x66607f8e4f009e 0x6640af815b1ced)) (q (w 0x13c07f83271cde 0x3fe3ff84c2809f 0xffa0ccc1bb0f95 0xe2c4f6420d8826) (w 0x104c1fe88911356 0x1d43ba885110ea 0x36ec46d8d8f1132 0x18dc3868323105e))))) (q (q (q (q (w 0x6ec430875114ee 0x13d444583270fa6 0x34fa114c04f112a 0x93c34b42b38826) (w 0x26ac72182470737 0x184433c887f107e 0x387c34d4489905e 0x122443a83b11132)) (q (w 0x20c172819f027e 0x20bc3ba82b310a2 0x22dc31b873f0646 0x21fc41f87fd0ea2) (w 0xec19387d30376 0x225427a888b0e3e 0x2312172c229009e 0xe2c55684850492))) (q (q (w 0x9a41fe84f31122 0x1d43ba88510826 0x20bc0a388db1b1e 0x18dc36f86390646) (w 0x1f4c0dd87510c22 0x1c7c43082e5064e 0xacc3ba4489809e 0x369c0758a3489b7)) (q (w 0x1d4431b84db10a2 0x1f4c17284890376 0xb96027871f064e 0xb9450582291c9e) (w 0xb960888a348453 0x39aa244c1171831 0x15c1ff44db8b76 0x14e66f187608a17)))) (q (q (q (w 0x2a222d4c3a7091d 0x11440934647884e 0x14e629c83328d37 0x15d235dcb310a29) (w 0xdb236bc5030a0a 0x23c5f0437f86fe 0x305c0ef87008de7 0xffc02b83651702)) (q (w 0x1d5621989de8e87 0x147a2d4c5a9149d 0xec424747858552 0x7e431a47cb949e) (w 0x25bc00f82048c6b 0x7e296851f0712 0xa8a1c4c3511445 0x7e4473483f83f2))) (q (q (w 0x231612688e69083 0x23461a4842d149d 0x2fb2474c08f035d 0x1c8c44d48fb821e) (w 0x257e1b38b6891ff 0x17a451e8a270b2d 0x7ac16d897692df 0x2c8467349d383e2)) (q (w 0x28862148a8893db 0x2322513c37d08b9 0x3a2517ca8909e2 0x3a6093812d051a) (w 0x3702519c5611579 0x8c2324a798122 0x363c4264ae9804a 0x29143e74b2190ba)))))) (q (q (q (q (q (w 0x1202597c7c50f86 0x1b645c0c091028e 0x318c6484bdb914a 0x38ba5f0c8550f12) (w 0x341c3e34c27925a 0x21120dcc1b90f16 0x6ec4354c359ce2 0x31be0dd87c498cb)) (q (w 0x2422648cc650f9d 0x32a6048839319fe 0x1de2676c1b30f51 0x70c3c94d07836e) (w 0x35960488a409a7f 0x331e0488db9198d 0x8746544d6f827a 0x329e2808ca69953))) (q (q (w 0x7926c9c1c70ec9 0x15c46778d27010a 0x22ea2b8c57907ba 0x23ec3b285710806) (w 0x131c4228d931092 0x130a693c0910936 0x349c6c9c343068a 0x23ec42485709a4f)) (q (w 0x2bec22684c307ae 0x6c43b281c30f0e 0x21142908d931a4e 0x11343ef84c29a4f) (w 0x71c61381a708c2 0x1c2c4f241a7898e 0xc0c2bc87710ab2 0x148424d8c270ece)))) (q (q (q (w 0x9bc1438d348e17 0x11842cc81df0356 0x113422a84530ffe 0x15c41eb84c319de) (w 0x23ec6c984c713ce 0x349c3858455864e 0x291a0d3c1a705be 0x106c52245718836)) (q (w 0x32606487688e17 0x1f7a517c8fb145d 0x309e26187df87ae 0x28be1938a2f089a) (w 0x69e0d38d9305be 0x131c3bb81c708a9 0xb7c51781a705be 0x1b6410541a79b26))) (q (q (w 0x28be0a38cc688ab 0x309e27987ff184d 0x1ee43e18d3b0fa5 0xc0c3e387c90f82) (w 0x2446dd8cef8122 0x349a69aca5b1a4f 0x34d41eb84c3158e 0x349e2908c27034e)) (q (w 0x29045a7893716ad 0x91a5abc09114ee 0x19de04881f90cee 0x2d5c4308ba3184d) (w 0xc0c69388550f8a 0x24429081a70936 0x43438584609a4f 0x1f1c3e78e110652))))) (q (q (q (q (w 0x30d429082df0936 0x242269ac1a71a4e 0x31940a38393043a 0x30d469a80910936) (w 0x242618181a71a4e 0x2424632cc6f10a9 0x3fa484c1a71a4e 0x3fe5a384f107ba)) (q (w 0x2f72677c52119dd 0x11142028407184a 0x13dc45d86a9126e 0x2443088a77070e) (w 0x14dc2b28c529a4f 0x349a69ac57b0af2 0x1f043e18cef0ba2 0xc0c2bf849b0f8e))) (q (q (w 0x30242614cef8a42 0x126c5178cee9a4f 0x33be1818521034e 0x139c2888355132d) (w 0xf5c26f8abd0ba6 0x17f42ac85790806 0x1bf40a581490b56 0x331c1c389370c4a)) (q (w 0x1f4c53b87510e9a 0x1f043e483030936 0x52e04887cd0f72 0x2e4426183d71a69) (w 0x52c5448329089a 0x14846c982df0f8e 0x33bc61a890901fe 0x126c1818a2f034e)))) (q (q (q (w 0xfa4559414b8a42 0x28be15d8ab09213 0x24453b8b4f126e 0x31bc1818b5710c2) (w 0x126c0a588550f8a 0x38ba0a5c521034e 0x349a558ca5b158e 0x3fe07f8d930fbe)) (q (w 0x234c4a589091c05 0xb7c3088a771176 0x242604887d510c6 0x24225c8c5371539) (w 0x21c424d85210376 0x52c0d387d510a6 0x69e4b48b368297 0xc1c6b749098836))) (q (q (w 0x331e5c08b2e966f 0x1d4a677c0850e65 0x1a4c2694d27818a 0x14642ca44d38cae) (w 0x35be22e8d3b8bca 0x341a557cae9155d 0x2ca45224d078366 0x21546c787c69653)) (q (w 0x291460a87b09b27 0x4544644c158122 0x30526dec8fb08c2 0x30560488a771296) (w 0xd8428f82a9003d 0x3ac72242a98a5a 0x82c20d87cf08c2 0x29dc4a58cff182a))))))) (q (q (q (q (q (q (w 0x305604887510c6e 0x22da46bc36311ad 0xc043d04dc18122 0x3ac2238d9f151e) (w 0x136c2308afb0492 0xc9c3ef84c5089a 0x1d926cfc09112a6 0x212457e82a9082e)) (q (w 0x224453987929bc7 0x1d44522862510d6 0x318c5204a738122 0x254c539809110aa) (w 0x7ac2818b6a9bd3 0x3246f445018a02 0xd841548b15082e 0x106c6f1850115fa))) (q (q (w 0x130424d81a7064e 0x69e0a58d9f097e 0x2c5432e836312d5 0x2a4c3c34501820e) (w 0x212457e85011c2e 0x24425f849b108a 0x140e24d8a728a03 0x29144b5cd3f10d5)) (q (w 0x254c24d8be10a06 0x6bc67787708a07 0x120457e813106c6 0x24424d8a4510f2) (w 0x20403d899494e7 0xb040fc8677053e 0x217442d880b043a 0x1a34539885710c2)))) (q (q (q (w 0x12bc53b86111296 0x7140838465064e 0x36f420d85010a06 0x126c6cf81a709e6) (w 0x23ec4a982df0296 0x30d474141a78122 0x24467f89530f86 0x1eac52f87c6838b)) (q (w 0x29dc737894b10d6 0x15d2280c091182a 0x254c280450387ae 0x136a0e2c49b038a) (w 0x1d9c61784c51b72 0x1ea43e2830119c6 0x52c0488953038a 0x6cc3e341c5834e))) (q (q (w 0x1f1a280ce6f0f56 0x29ce4358ceb1566 0x2a4e15486d715f9 0x118446480c50b35) (w 0x3ac2fa88a696d7 0x331c20d846116d6 0x29042018a9309e6 0x252c31b8a731176)) (q (w 0xb7c24d8a770ea2 0x52c0e281a712a6 0x4345b545f58122 0x13cc663841b08c2) (w 0x66457e84171526 0xb7c24d8a731c22 0x23840e289530296 0x254c2fa8a7f034e))))) (q (q (q (q (w 0x1fb46be45f58122 0x202a453c33305fe 0xaec160812d021a 0x216c0e58033114e) (w 0x1acc54987670e5e 0x318c2348403080a 0x290445d86a90e6a 0x15fc24d8611116e)) (q (w 0x1f9442b88350be2 0x216457e836f10c2 0x210c42a8c6f0122 0x69c4a9814b0bea) (w 0x36460241a7838a 0x17d603187e6838b 0x13c41ee8b250989 0xf5c4a848a7968e))) (q (q (w 0x2a2422684c50696 0x29ce1a18bd28697 0x69c1a5c8a70696 0x2fc457e4a7f8296) (w 0x2d2e08b8b4a968f 0x2a243ef844d0989 0x1ea25f0ca7317a7 0x2fc41a74c058382)) (q (w 0x305625f84c1194e 0x29fa663c0630151 0x69e0a581a7182a 0x1194145810705b5) (w 0x251c26d85190df6 0x179449f832711e2 0x29fe47d85b5147a 0x13cc19388f10b2d)))) (q (q (q (w 0x24fc2da88fb14fe 0x30562da8aa894ff 0x1f3a677c14b034e 0x33a43e287c31952) (w 0xb540e6801d13ee 0x23c41eb83df05fa 0x10d426286fb0492 0x13cc5448b250b2e)) (q (w 0x28f449f849b19de 0x69c5398a7f0b6a 0x140404882df0296 0x52c0d382df14fe) (w 0x165c21a8752803b 0x14c432e84f31506 0x24fc16f801d15fa 0x69c2da85e51a42))) (q (q (w 0x16d4550401d8296 0xa2c4bd831e839b 0xb7c53986fb142e 0x113449f8d210b6a) (w 0xf7c29a8afc87bf 0x24fc00e81cd1506 0x69c2da85e51a42 0x2d341a7401d8296)) (q (w 0x52e2b08ca716a6 0x21e20d3cc790af1 0x73642489690e16 0xf7e048813d1209) (w 0x1fca385cd0514ed 0x6f43cd47538122 0x1f523f9cd070ef6 0x214c3db889314be)))))) (q (q (q (q (q (w 0x241630b886290f3 0x297e3d38aed0f85 0xe4c3d88aed0f9d 0x297e048847f14be) (w 0x29fe3b781f90ebd 0x1f1a550c44d1ca5 0x135a576c0911176 0x5041054b5381e6)) (q (w 0x11b436f84050682 0x286445d8a4508d2 0x34ca653c09109ee 0x1f24597812308d2) (w 0x2e2c52241238fa6 0x207c4158e491953 0x24422a819e99d3 0x33a465387be88ab))) (q (q (w 0x20942bf849b105e 0x20c430b881f1056 0x329e558801d1046 0x3dc0a28c25132d) (w 0x115449b86a1017a 0x29dc45b8a4509ae 0x21ac3e3880d0106 0x219441b87e9108a)) (q (w 0x50421249978122 0xc2c74183910c52 0x29045a7846908da 0x214442687c31be2) (w 0x15fc42388330fc2 0x48a1c8c091132e 0x101c5208a771296 0x48e0488aed080a)))) (q (q (q (w 0xfcc212c41b1369 0x26d60488393148a 0x3224576c4690681 0x26d43fa88771122) (w 0x18dc075819f0282 0x12bc1bb84050d86 0x22ec3a7875109ae 0x244041857f1482)) (q (w 0x119420d86dc9913 0x48a36ec09108c2 0x265c2bf83911912 0x126c6538521064a) (w 0x11b420283408247 0x22ec26b843d0172 0x21c444c8a451482 0x220c42988930faa))) (q (q (w 0x14842bf849b0246 0xc8c0488ca7064a 0x37e2091cab1194e 0x101449b86a1184a) (w 0x29dc45b846908da 0x2444308a411176 0x218c48288551562 0x48e24d81231086)) (q (w 0x6ec7288ca90f7d 0x126c40f882b1046 0x228c1f943918a42 0x106c19287c70106) (w 0xe4c3a78a450d86 0x148424d884510d6 0x30d2482c0910722 0x540a64997864a))))) (q (q (q (q (w 0xd44151803b07e6 0x117407581011cee 0x1f0470884611522 0x82c05e80910f72) (w 0x252c31986c30836 0x29dc3a6874f148a 0x1f4c3de83930582 0xc9404881bb0f9e)) (q (w 0x14840bb849b120a 0x48c00e8391132e 0x48c1c88323098e 0xc94637414d803a) (w 0x2ac40a6882110aa 0x48e613801d0246 0x33da0a6c23105f5 0x28b2118c8231ca2))) (q (q (w 0x3fc09143918582 0x7e468187cc81ff 0x2eac51e8cd28247 0x2bb2263c44d08a6) (w 0x6ec27184e1080a 0x82c05e8afb0f7e 0x106c37386df099e 0x291445b87510462)) (q (w 0x208c412849b105e 0x244486881f1056 0x20ac2798b288463 0x243411885b5182a) (w 0x208407f857f0936 0x3fa118c01d103e 0x2d1a1a5c2310696 0xd2c07f801d104e)))) (q (q (q (w 0x186c0e642318462 0x1d320e6c8591102 0x24bc6d3434b8122 0x3ac5a8474d8122) (w 0x1844230859b0d1a 0x24424d8a450836 0x224438587d2904f 0x2c2385c0910f6a)) (q (w 0xddc234894b01ea 0x290453b865f1b92 0x4e4058c09119e6 0x210c42887a70f86) (w 0x254c2bf8845108e 0x8c419285010936 0x239c12189b490b3 0x2a3c34686c301d6))) (q (q (w 0x24416086110e9e 0x3dc07a8b449103 0x67462584cf09c6 0x1a8435386550c4a) (w 0x1332267c0910272 0x14bc2bd84030106 0xccc17e8baf19b2 0x21dc3e7886b099e)) (q (w 0x92413288810fea 0x131421d845309b6 0x126c25783250fbe 0x101c57644af8582) (w 0x33cc5208141080a 0x1e6c3d58a450162 0x126c25787ad0f62 0x1c2c04883250afe)))))))) (q (q (q (q (q (q (q (w 0x14044a983250936 0x216411880ff064a 0x1a0c3fb82a08163 0x92443082c10d42) (w 0x22ac2938d7c895f 0x138c45986eb08da 0x1c2439884030b62 0x385429786310af6)) (q (w 0xccc17e8309175e 0x114c26d8265095e 0x1f7c262843b089a 0x1ea443088550582) (w 0x140405888570fca 0x17c42bf849b064a 0x14244a9823101fe 0x20c37040b18122))) (q (q (w 0x20343d083250f7a 0x2c440488151016 0x29cc4a840b18462 0x13141eb849b039a) (w 0x3fc05884f3164a 0x73645380fe8163 0x2c653980b117a6 0xaa2132cdf71089)) (q (w 0x21144288cf30806 0x3ac3a642a98122 0xb046c1875908ca 0xd84296851f03ea) (w 0x12bc6c18774895f 0x2bf424d82a9064a 0x3fc0588319127a 0x105c54942a98462)))) (q (q (q (w 0x1d7c18c893d15fa 0x3fc05882310552 0x1a346ef83328553 0x337c45b86110d42) (w 0x211c3f088511be2 0x209c43544af8122 0x23ac3f744cd90aa 0x7e43a680eb099f)) (q (w 0x16c616087cf110e 0x10d446b85f50159 0x11843c481cb0066 0x3ac079876711d6) (w 0x216c3e281f90e9a 0xb0419285b1104e 0xc6449e8afd12a6 0x15f22d8c4f301fe))) (q (q (w 0x165454185f58bfe 0x291445d841b0806 0x16c4430889110de 0x17c400e849b095e) (w 0x13cc058895302ee 0x24411880ff0552 0xd040a087bc803b 0x10142348c1b0416)) (q (w 0x33cc52084611296 0x2054522841b14ee 0x202440c880f101a 0x15fc24d801d1016) (w 0x24f457e836f12a6 0x3fc05882310632 0x12fc260814b0122 0x3fc05882310632))))) (q (q (q (q (w 0x21ac4848a44803b 0x2cba154c49b10aa 0x126c15481bb1212 0x6ec3e942a9986a) (w 0x6ec3de434190de 0x130415444af901a 0x8c41928953097e 0xaa607f80b1003a)) (q (w 0x6ec63788270f9d 0x254c15484f3099a 0xd0425782c1186a 0x52c00e8231064a) (w 0x8c418c84bf0982 0x290a00ec0ff0162 0x34c3e740b18122 0x24f42b081a681a7))) (q (q (w 0x1e7c29b857c8297 0x69e56084f3128e 0x69a154c5b51479 0x180c189831707ae) (w 0x274c26386fb098a 0x3fc00e85b50462 0x251c70086fa834f 0x16d411884f31812)) (q (w 0x131e53980ff003a 0xc5c266ccb91c4d 0x131c6b7844d0df6 0x348449f8a3d05ae) (w 0x742da8231034e 0x28f465c41a781fe 0x302437d8313062e 0x7342da823114e6)))) (q (q (q (w 0x3fc00e81a713d2 0x16d429a85e4834f 0x69c18c893d15fa 0x7607f8231003a) (w 0x7600e83230461 0x745448c09173d 0x69e500885081ff 0x6720e6ce370fa5)) (q (w 0x2440d0419d8122 0x8c604884e48343 0x67a263c09109c1 0x2440d1419f8122) (w 0x120e04884828347 0x11fa240c0910901 0x244271447f8122 0x137e04884de89c3))) (q (q (w 0xfba242c0910909 0x2441f843ef8122 0xfb604883ec87e3 0x25d21f9c09107e5) (w 0x24452844e38122 0x16c6048863a89cb 0x298231dc091147d 0x24454746838122)) (q (w 0x1c2e04887468dd7 0x29da308c0910c21 0x2443a847478122 0x1d3e048874e8ea3) (w 0x197a3f7c091150d 0x2445d1465f8122 0x1ba604886e8904f 0x22f236ac0910da9)))))) (q (q (q (q (q (w 0x24461d48598122 0x152e048854a9103 0x22ea453c0911711 0x2443a548b38122) (w 0x22de0488ce48e97 0x2a123a0c0910e81 0x24467e48bb8122 0x24160488cf2917b)) (q (w 0x353a484c09113e5 0x2446e4492f8122 0x198e048866292eb 0x302a4cbc0911b75) (w 0x2446f549b58122 0x235604888d493a7 0x38c24f4c0911c89 0x24446349f38122))) (q (q (w 0x28060488e28918f 0x2b62516c0911c7d 0x2440274a3f8122 0x29060488b38809f) (w 0x369a521c09114e9 0x2444e64a518122 0x2460488228939b 0x1812114cdc50ea1)) (q (w 0x24c45d84a619502 0xa9e15388f094eb 0x27ea53bc5650af1 0x252c2404a858012) (w 0x2a141dc4a878cae 0x22946804a8587fa 0xa3c2e64a8f833a 0x62a549caa91b86)))) (q (q (q (w 0x2d6c2424ab180c6 0x11ac23786b49583 0x2bb614782da95b3 0xffa594c35107e1) (w 0x4444b64b2f810e 0x17a429a8bbe9673 0x20c1f84b458bda 0x1ae2b7806a968f)) (q (w 0x17a415c83231161 0x101424f84e08adf 0x2d4609b819e9163 0x18ba5c4c0ed0c5d) (w 0x13841f78d31008e 0x10fc05e86ac9747 0x1ab62198a64817b 0xa022b7ccb30add))) (q (q (w 0xa0669886311a5e 0x11825d5c56d189d 0x85a2b7c4650ade 0x806100852f05a2) (w 0x138210bc5c11551 0x159464242d18d7e 0x15ec1098c4e8d7f 0x26404d831b024a)) (q (w 0x2bf406c818b031a 0x364641887d02f6 0xc84145812482f7 0x62c0c6806d0132) (w 0x27c093412581b2 0x126c2fe85590af2 0x1cfc0bd8897024a 0x54c0d7832f1b82))))) (q (q (q (q (w 0x1dcc192861d01b2 0x70c3ca81c10f66 0x4960dd87d10362 0x5ee04480850ddd) (w 0x292109cdc10dcd 0x49c070817f0c9e 0x554377802d10fa 0x1dcc092817b035e)) (q (w 0x70c3ca81c10f66 0x41c0d881bb0fa2 0x6ec0e187d10f2a 0x5ee4698610824b) (w 0x1d1a5d8c0871bcd 0x1aa43084bbf926e 0x496092886c97a7 0x302e03181550315))) (q (q (w 0x1fba60ac3250fa1 0x59c24a4c27843a 0x237e46f840082cf 0x5a60b480c718e1) (w 0x1b6e2c686db0909 0x224261dc0d10fa5 0x1b642424c6f89d2 0x32266da855e8db3)) (q (w 0x67a653c3d10769 0x1ca654c6c711a6 0x1ce1fe80a700a2 0x346c659c61d19f1) (w 0x325c29a856d0bca 0x14d46ae4cd38a42 0x34844db857b0af2 0x25ea672c52112a6)))) (q (q (q (w 0x32cc22e8c8707ea 0x273c6ba844d0c0e 0x17042f48a3d0ac2 0xca21fac9530a42) (w 0x118415782db15f6 0xa2c6598317089a 0x254c2e08a3d0bd2 0x32cc2b686050a42)) (q (w 0x17042f48a3d0516 0x33a62908ce512a6 0x254c2e0844d0c11 0x304c6654cef8a42) (w 0x21ac436880d09d2 0x2a12609c61d10d2 0x32cc68c8dab0126 0x2ebc2b98325126a))) (q (q (w 0x304c48686070c12 0x17942918a3d0a42 0xabc07585e90576 0x118422e8a9106a2) (w 0x13cc5928ce919de 0x170410b85e907ea 0xd141a6834912a6 0x32ca157c52119ca)) (q (w 0x7ae0f881eb03de 0x336a1fac61d10d1 0x15ce51e85e90516 0x32ca609c61d10d5) (w 0x33962908c870516 0x32ca674c61d1019 0x33be2908721190e 0x325c679c5351819))))))) (q (q (q (q (q (q (w 0x17ba67bcd21126a 0x21b267ccd1b05ae 0x2b546724cfd8c3a 0x67c3764ce592a6) (w 0x35c46cd4d0191c2 0x33942f44d0590ba 0x15b46598d1b0c12 0xabc4a98da519de)) (q (w 0x104c1574ce58a42 0xca2699c5791a0f 0x234564816f05f6 0xa140398461010e) (w 0x36ac52c844d059e 0x32cc53d834f0bd2 0x15ac2b086030bfe 0x33dc57e8d330ada))) (q (q (w 0x341c672852119a6 0x254c1578da503d6 0x296636f820a855f 0x2b26157861d1089) (w 0x1b6e21082590db5 0x3222669c7170abd 0x18744324c898442 0x5260a486da99cb)) (q (w 0x33465982d311e1 0x14844a38595050a 0x18743b442d392a6 0x59c4bf890c8db7) (w 0x1cac46986391a02 0xbf42ce84e90b0e 0x1814609841b0262 0x2cb424787e318f2)))) (q (q (q (w 0x10641ec81bf03d6 0xabc4968a7519fa 0x304a478c9530a42 0xbf46ad82ed043a) (w 0x6ba4bfc90d0a42 0x13a431a4095812a 0x33a460983f5057e 0x179231ac61d0f16)) (q (w 0x34065548a759506 0x14845a68b050c69 0x3ac22e83510afe 0x3214544463588c2) (w 0x4541578afb0c6a 0x18d46ae4d0788c2 0x34842e081151a0e 0x254c6808afb08c2))) (q (q (w 0x11dc20d82af0a42 0x34ce00483b48c6b 0xc9415387df0aaa 0x1e7c2b089cf11e6) (w 0x14ac2cc84f3050a 0x25342da85950a6e 0x14840f58cfd127e 0x18d44a988f3855e)) (q (w 0x36fa31ac41b08ee 0x170418f8c8716e6 0x148430287210c16 0x1584527431f855e) (w 0x55c18f8d3f8ad6 0xabc24784931366 0x7ac1e4831f8a42 0x18d44a985211222))))) (q (q (q (q (w 0x24d429a8c0d0836 0x254c0f58911063e 0x18d6290841b0c6a 0xe0c2908cf312a5) (w 0x254c0f5831f126a 0x2fc449a431f8a42 0x167427489f09367 0x156458385e507ea)) (q (w 0x25342778cfd1826 0x14842b0838b12a6 0x30345ca834e981b 0x14844a9856b03d6) (w 0x182430785ee972b 0xd3c49a85c102ce 0x148407281eb12a6 0x33ce2f289528c1f))) (q (q (w 0x24341fa872719d1 0x32cc0b38b071722 0x33cc2ce85c30bfe 0x33f42778b950c1e) (w 0x15b42ac8953129a 0x14842b08c130ad6 0x183c29a898c8c1f 0x7ac4a986350ad6)) (q (w 0xe6a307c31f0a42 0x144c2a480bb008e 0x230c388897f05d2 0xcd439587290c72) (w 0x24343928587043a 0x32cc17e831709d2 0x182c67e859d1826 0xfd45b68b2d0e42)))) (q (q (q (w 0x2b9c49a8bb309ea 0x148c29a85370a56 0x148467281eb12a6 0x14840f583c88737) (w 0x15d432786da8793 0x7ac1e486050b82 0x18d418f860f0736 0x2e7a18fc52112a6)) (q (w 0x2aac1cdc6050b82 0x14d418f82af0a42 0xf264a985770a56 0xf24226801d173d) (w 0xabc2bb85350a56 0x24fa1e4c31f12a6 0xb4e4a9852105a6 0x227424283551bfd))) (q (q (w 0x1b7c3978511113e 0x1c3c38985b30dfa 0x33f4274854313e2 0x9dc5c3890d05a6) (w 0x13cc21d85c1089a 0x14ac1a78cb307ea 0x17c429185350a6e 0x254c2e881eb0a42)) (q (w 0x27c22d9cc130726 0x33f41c984e9144a 0x183e2908953129a 0xfd410b87230a35) (w 0x16cc4a684ef0c1e 0x15b42b585611826 0x18d429083c90ab2 0xc7c48881eb12a6)))))) (q (q (q (q (q (w 0x15842778b828793 0x15fc29085b3990a 0xc7c4a983c911e6 0xf2468388f28c1f) (w 0x3402387c31f12a6 0xe4c27489f10b3a 0x1c3c2ac85611826 0xf24479860f07ea)) (q (w 0x14844a9831f1222 0x117218fc635055e 0x32a41f743c9889e 0xc7c04186ec8c1f) (w 0x1c3e2e08a808c6b 0x26ba389cd1b0bc9 0x303c1a747238ada 0x254c0f584b9096a))) (q (q (w 0x105c36d47258a42 0x7ac1a787250db7 0x1c9629084b9096a 0x2e14659856d0aed) (w 0x1c9e4a98b910a42 0x31741c58131146d 0x15846bb472f891e 0x30bc4788cee913b)) (q (w 0x2ecc1a784f50ad6 0x14ac54183f5084e 0x24c431a82af0e4e 0x14844a98b910e4a) (w 0x15b436d857c8e4f 0x1c9c29a8b851966 0x1b6e29089531722 0x12541a8838b07e5)))) (q (q (q (w 0x67c075813108ca 0x1ca446986c30342 0x28f465947278e56 0x304a394c521149a) (w 0x2e0c1fa84e911fa 0x254c290858709ce 0x17a414587288e57 0x304a394c5210c12)) (q (w 0x32cc1fa8b9909d2 0x254c29083171706 0x2d6c2c548f189ce 0x27ea47ec4e511e7) (w 0x161c16c841b13be 0x243418b88f11966 0x33a415d88fd04aa 0xc7c37687270db6))) (q (q (w 0x33f42e1859d0c6a 0x148439287290b6a 0x237460946db92a6 0xfd427a889d0836) (w 0x17b46e185351506 0x1bb43938931055e 0x33f42ce8635063e 0x148439287290b6a)) (q (w 0x3034395489d92a6 0x15ac69f834f0836 0x22742f186db0c16 0x16742e085b519fa) (w 0x254c15787270e52 0x148439289310c6a 0x2e4a2f1c31f0dda 0x6dc48046db8ada))))) (q (q (q (q (w 0x14dc5fc47278dda 0x32cc68d8c8c8e53 0x140436d87270e52 0x14844a9831f0bc6) (w 0x2e6427745e38e4a 0x1c9629b894d153e 0xe4c0d0894f07e5 0x24446748c1301e6)) (q (w 0xb64581890106a2 0x2e6451e85ed0b82 0x3445c885e30c6a 0x14dc4a6831f03d2) (w 0x1c9a395c52112a6 0x1cac4a9831f0e52 0x2bf429a8d808e57 0x23840f589530a42))) (q (q (w 0x32ca44ec31f0a02 0x36ac65948dd8db6 0x1404393889d0db6 0x1cac4a9831f0a42) (w 0x195c2748ace8e4f 0xe4c26a8cfd0ab2 0x304c4868d4d0c1a 0x346c5778b870636)) (q (w 0x14ac36d83f51966 0x1cac31a89530a42 0x244418f86ed0e4e 0x1c4c46e460d8bc6) (w 0x1cac4a985210c1a 0x2ccc44f8c888c1b 0xd540a485430a92 0x28dc274870d0dfa)))) (q (q (q (w 0x195c32c8d8908aa 0xb4c45b814719fa 0x304c279890d0726 0x7b468d8aef170e) (w 0x1c9c31a85210be2 0x178c488831f0dda 0x14ac1fa85230c1a 0xe6c544414992a6)) (q (w 0x524659856d1556 0xabc29085350a56 0x5262f1872b12a6 0x28da157c61d12cd) (w 0x254c0a4894d173a 0x178c30682af0a42 0xc7c37687270c6a 0xe4c5bd8c1285a7))) (q (q (w 0x17942e082d30716 0x178c48889530a42 0x9544da42d38292 0x2404674890d0576) (w 0x33e45c28b870bde 0x33f41698cb31a36 0x254c2908149129a 0x1bb4393872b0c6a)) (q (w 0x25ec2b94149863e 0x120c303838b0aaa 0x195c609894b0ac2 0x2bf4157819f08aa) (w 0x254c2908cf30a6a 0x1bb40f587270c6a 0x126c2f18911063e 0x1f7c1a742af8292))))))))) (q (q (q (q (q (q (q (q (w 0xabc0a485c103d6 0x2c0a0f5c52112a6 0x17fc2e085e31626 0x148415785b50292) (w 0x526564895303d6 0x33740f5cb730ec9 0x2aa42e18725042e 0xabc4db8a5a855f)) (q (w 0x85e55482170a0e 0x1c34288873b0a85 0x13a41a587470dfa 0x33646848947189e) (w 0x15b42b08cb90f3e 0x148c36b81490ab2 0xabe2bc857b0a6e 0xc9468c816f0299))) (q (q (w 0x158437d844d08c2 0x2e1c39b8cf715fa 0x7b42bd85350dae 0x170c2f4828b050a) (w 0x1d4271414d855e 0x52406887f3150a 0x1a84064853882df 0x5bc0d680731b82)) (q (w 0x2bf4226846101d6 0x7b40a4860919ee 0x17a4167828b0576 0x14d42b5834f0b86) (w 0x30fc0a685610dae 0x1ce2bd82af1b56 0x35d20a6c9350c11 0x170c2f488cd00e6)))) (q (q (q (w 0x242c1764073855e 0x1ce10b807282df 0x2384157c1490ea5 0xb4e039841305fa) (w 0xaec4f385c9136d 0x1eaa169c07305a6 0xc7e0a488230f76 0xe6e63c870f136d)) (q (w 0x1cc169840f127a 0x22cc4b3865e85a7 0x1486547882087eb 0x148229cc28b0bd1) (w 0x141c6af452193d2 0x15ce24d850794c2 0x104c3b6853919f5 0x14e63018601172e))) (q (q (w 0xc743b486271165 0x100c20981490a72 0x17262b08c788a73 0x1db420785390735) (w 0x1cc2b985070826 0x153c1e78abc80e7 0x181429a89348737 0x14d430280ff0bca)) (q (w 0x33742b688490bca 0x7aa283cb911c36 0x386c66e85070b82 0x8cc30541eb9722) (w 0x141e2b689c10fbe 0x7ae039821703d5 0x21141328ad31165 0x52424d89350a6a))))) (q (q (q (q (w 0x118a29cc0731092 0x148c1a885ed1242 0x212c66f85130a96 0x106c1a586fd0c66) (w 0x85c0a4859d114e 0x1cc42781eb1012 0x99420188b288c7 0x15ce25e89af108a)) (q (w 0x17942918cdf0a25 0xd2c37e884b08c6 0x524039821703d6 0x2ebc18b826e88c7) (w 0x165c6d58d25019a 0x24fc2da896f0b2a 0x118a0f5c07303d6 0x13cc0f5884f09d2))) (q (q (w 0x85c039884b0a7a 0x329c25e853883d7 0x15842a7805d139e 0x1cc0f5884d1382) (w 0x329c2b9834e88c7 0x21240a4849b07a2 0x8cc5cc8cdc8a73 0x170c2e085390c16)) (q (w 0x27042a7805d08c6 0x1cc0f5884d0ac2 0x32e4299826488c7 0x35d429a82fd0666) (w 0x25342da8c750576 0x118c27a8b99127e 0x1a840f5884d0ac2 0x52410b80731b82)))) (q (q (q (w 0x85e24d84e083d7 0x1d1a132c4a7166d 0x75c2a444639362 0x28a43a7453383a6) (w 0x15ce01181268a73 0x2b22cbc52f0af5 0x62a2e1c06f082a 0x32c0f345e381b2)) (q (w 0x17fe28c85e48bdf 0x180e2f28aed0bd9 0xa8a306c7110e9d 0x2dc31546358486) (w 0x18ae13d862a8cb3 0x355a36bc4a30905 0x1b143a846ed852e 0x1c3e5b18ae48df7))) (q (q (w 0x14e2389c32b053d 0xbdc24945398726 0x2ec0a845918b22 0x1c9e1c9848482a3) (w 0xbb22fecbbf0bf9 0x18dc32f819f1bde 0x1cae3a386930ea2 0x22ca39bc73514b9)) (q (w 0x1b5a39dc6150962 0xc0c2fe46d7827a 0x1db62cf874a8bfb 0x5b6247816d0925) (w 0x1d1a3f9c1b30f75 0x18342a448498292 0x2276160882e8c1b 0x157244fcac3069d)))))) (q (q (q (q (q (w 0x2a6c30848b78796 0x7a42b6897091bb 0x1fbe12a87ee91e3 0x23f645281471581) (w 0x2a461f81c90651 0x23f2480cd0d014e 0x2124308894b11a6 0x240419387d10292)) (q (w 0x494159805110be 0x20b41b383fd0716 0x2b5c2a3490187fe 0x23f442f490d843a) (w 0x234c486888f1c4a 0x2124308894b0e1a 0x49419387d10292 0x20b427a83fd0716))) (q (q (w 0x277247ec3ff06ca 0x7e40a4834b0dfa 0x22241a888fd102e 0x23f648083ff06ca) (w 0x1e52480c64f1769 0x249c238890d95f6 0x2bc42ce82fd089e 0x174409289cf0c16)) (q (w 0x158419388170582 0x256c36a890c9223 0x126c19284bf089a 0x1464281834e921b) (w 0x256c36a45039626 0x2c0c08384bd0f2a 0x2434281849b08ca 0x174443a891109ea)))) (q (q (q (w 0x140e43e8561064a 0x10ec29c838f0965 0x193c427854709c2 0x15ec68685590806) (w 0x1cb46be85230aee 0xbfc0f086650d96 0x1dcc37387bb0666 0x3704354870d1156)) (q (w 0x87430887470696 0x21ec2f88503111e 0x20b4092887d0ff2 0x205c1608149064a) (w 0x2f4c5bf44b3864e 0x20b409284b3112e 0x205c1608149064a 0x16ba259c86d064e))) (q (q (w 0xc0c2fe85f90892 0x2a0a281cdc10e7e 0x64c2bb8415168a 0x140c2ac8c850af2) (w 0xaec15e86650e5a 0x3704350877316fe 0x49443e87f910f6 0x5244168327102e)) (q (w 0xc9444b84b3112a 0x26543898908882b 0x19dc346807b0102 0x20f4447821d0c22) (w 0x140e0fc882d10f6 0x141c30589b30769 0x32842a78d5b00ba 0x222428185611382))))) (q (q (q (q (w 0x205c192887d09ea 0x7ac1f28149064e 0x16cc20a84b3112a 0x10562598895082a) (w 0x23f2259cd4b102d 0x5ec26a45038826 0x49428180750b5f 0x52441684150fa2)) (q (w 0x13d428c8d0c8a07 0xacc2098e251476 0x18a417f8d7a8b67 0x91c0cf80191a86) (w 0x3704350821d09c6 0x184431c88d30cf2 0x15640c946cb8292 0xff41c585470dab))) (q (q (w 0x1d1c38686cb00ea 0x217c2d9888f043a 0x104c19482950a06 0x4943fc887b107a) (w 0x52441684150fa2 0x16ce14a86ca8a07 0x18a2365c0eb1389 0x66c6a582eb05fe)) (q (w 0x1bac6a18da08e27 0x18e44ca87130cbe 0x1c02389c1490c22 0x5ec0cf48fd83ea) (w 0x140e281877282f7 0x15642fe828110d9 0xdbc5f88383112e 0x4943fc887b107a)))) (q (q (q (w 0x5246e0873f0d42 0x31f453184928503 0x24045b18bc50692 0x4dc3b987b30502) (w 0x363c0cf885f0262 0x21f4041861111a6 0x52420a87d1024a 0x16cc1944281909e)) (q (w 0x1fdc0ce436f8106 0x12541e786f88b67 0xa041b7888e8df3 0x21ec41e8503109e) (w 0x10543e881250ff2 0xeac6b64281905a 0xf561e783d486df 0x1192281c0c3117d))) (q (q (w 0x3cc52147f79652 0x240651d884e917f 0x3052486c1cb1905 0x2fc42e449118106) (w 0x27409449219ad6 0x5640c4409d8256 0x249e04183f28257 0x1f1a498c2bf0545)) (q (w 0x254e708878b036e 0x21724adc96110d1 0x4ec3d849618276 0x25be0a487508277) (w 0x17a44b8c44f0871 0x26361d4855492ff 0x249a4d8cc950f8d 0x2ac24a7ca51129e))))))) (q (q (q (q (q (q (w 0x6c428088e102ba 0x6660cc88669367 0xe2433c65f0f8d 0x68201cc00300ca) (w 0x2d443ea4065916a 0x2dca45ac8310f6e 0x16e42f349b5958e 0x1d403242cf859e)) (q (w 0x179e16a85ec80cb 0x27a620083cf07fd 0x27c64db850b023d 0xd9421a811108cd) (w 0x28a625c8b60944b 0x5361a285c10299 0x28de1a2842718b9 0x8d2039c3e500e5))) (q (q (w 0x10b42cc42358a0a 0x39cc28045058b76 0x29762da85949477 0x302a530c61716fd) (w 0xd340a64a63838e 0x13e30c804e829b 0x1f2a2d4c9550b51 0x240b447cb92aa)) (q (w 0xe60f4803882d3 0x31e21a6c34d146d 0x654516493d927a 0x28de30a8a40945b) (w 0x2b8a520c3451811 0xd141444a8589f6 0x2a3e2b5860a8513 0x322205ec3390179)))) (q (q (q (w 0x18745ab4a9b83a6 0xe4630d83909583 0x1a1a30dc61b1399 0x18545d146878656) (w 0x13e2e8804e939b 0x17f2309c6130ed9 0x105c14445fd8c2e 0x6d630c81b48513)) (q (w 0x321452d89b518a9 0x18241ee8c748c2f 0x1db616087bc8c33 0x31624dac4fb0a25) (w 0x18042494ac9919e 0xc60b42f585ea 0x180613f870106ca 0x22864508bfd07f9))) (q (q (w 0x1eaa567c58f08b9 0x4c46944ad3827a 0xeca571c48508fe 0x15c3f14ae5879e) (w 0x349c2cc4aed80a6 0x2bc6728882295df 0x236a589c5b71a75 0x15e2269c30309a6)) (q (w 0x202a1cdc5630736 0x218a594c78901e6 0x8dc0c6487990f2 0x1e0c164882e846f) (w 0x210c0a3881e966f 0x51c3934b578f86 0x2db6691822c8e4f 0x2dee21a826d0b35))))) (q (q (q (q (w 0x22ca0bac05302e9 0x243c4314b7f9362 0x2aac11c879e921f 0x14025c2c9471a9a) (w 0x1f4a5c9c1b1031e 0x22744024b958eda 0x2e5e1cd8a32913b 0x15ac327837d0831)) (q (w 0x2aaa5ccc5770af6 0x29825cecd4d0472 0x2ece4308ba38582 0x1f1a5dac1cb0389) (w 0x34743e34b7f96fe 0x2f4e2508852977f 0x33a109c1490425 0xc3441840cf8202))) (q (q (w 0x32324abc9570f46 0x2f4c4214bf98b7a 0x2ff63f68a8497a7 0x145a604c06f031d) (w 0x302e273834b0dfa 0x153e2a782350aad 0x225a606c3ad1cb9 0xbb4177830304aa)) (q (w 0x2cf659e8554981f 0x31d2609c6270ed1 0x153a2b4c56912f6 0x307a4bdc4f1153e) (w 0x166a2dcc5b9154a 0x124c39e80c303be 0x10c454883b108c2 0x7240934a9f9196)))) (q (q (q (w 0x101c6984c15805a 0x1f4a60bc4c70462 0x32b260fc77b0592 0xddc06b4c55822a) (w 0x26dc2858a0c81af 0x2a3c1a7450b86b6 0x31ac2a24a8f95fa 0x31e606c812a98d7)) (q (w 0x10d451284f30b35 0xe4c1f7426b84d6 0x4b41468126944b 0x4e467f87a29907) (w 0x672644cce31042 0xc043d34a87950e 0x32a610e86629943 0x202a656c05707c5))) (q (q (w 0xaa42664cb39ba6 0x23343a1863e99c7 0x4f418086628c7f 0xd1e2bf83468e87) (w 0xefe1df83c70a85 0xf1e64283d914b5 0x10b42cc8ba50bd1 0x103c4db87e30b6e)) (q (w 0xa2c26647e38756 0x353449f82a91a42 0x10a468a89988553 0x1e5c4d48b00899b) (w 0x2e9625f8d689603 0x17a21cdcb2d0735 0x18543a54ce59bfa 0x1de40e0878a8c2b)))))) (q (q (q (q (q (w 0x70c0de87aa8e97 0x13a44144ce98e96 0x31dc40a4cef9056 0x33ce0a4861098ef) (w 0x88a67bc7090a51 0x18dc4b746738ce6 0x302e0a48c0a99f3 0x28ca154cb9d0551)) (q (w 0x137a57bc56115ee 0x18940cb83f106e6 0x1d3c3a888b30d86 0x85401b4197880e) (w 0x8562e488f8806f 0x10640df83d7091d 0x6ba20ccd110862 0x63a081c0890206))) (q (q (w 0x2403180e70522 0x17260a3848489bf 0x33ee446830d0f5d 0x188230cc5b50c31) (w 0x265c42d46218046 0xb346ec4cfd8f9a 0x22164db8884859b 0x1c411e83dd031d)) (q (w 0x8f608b8a1480e3 0x33fe1d78bcb0aa9 0x341e06380c31405 0x2d1422783a3023d) (w 0x17a4bbc97708ba 0x28241d180671796 0x175c1c34067810e 0x15525e5c7531aca)))) (q (q (q (w 0x106c4d24d158aca 0x55404281ae9a33 0x270c22d88c89a37 0x43c089800e9a3b) (w 0x34042db88fe9a43 0x10c451a81ab0c9a 0x2c1a0d5c43112d2 0x15ec1a7837d159e)) (q (w 0x279c1e38ac71552 0x32e44b243c78a56 0xd9431f49699976 0x2b144db4365803a) (w 0x17a21b2c01d06ca 0x10a42db846115de 0x8b2567c34f158b 0x8b62058d4514ee))) (q (q (w 0x2a22510c3451441 0x71c68d4a27944e 0x241e483847e9977 0x1172225c44b0f61) (w 0x2bbc2f545ff8bfe 0xd3c589845c95df 0x117428c8b6a9627 0x348c28c8b7a9a47)) (q (w 0x32c43fa4d2388ba 0x1192692c1d303ae 0xb143a94d2986fe 0x21ec3fc86311a5e) (w 0x35161b78e249a77 0x30da5eccbd90a8d 0x2ff261bc3ab1a7a 0x231c141844906f2))))) (q (q (q (q (w 0x8c41e287530e16 0x20f43fc8213098e 0x11c416481c30292 0xde42028bfc8427) (w 0x231c42c82830892 0x1fe43a98cf50e16 0xb240e18149107a 0x1e521bcc79508e2)) (q (w 0xd4448042138426 0x22240fc8a230e9a 0xafc291852b01e6 0x105440b86030fa2) (w 0xf163ca832315aa 0x117429183891111 0x1f44079857b14b6 0x205c20a8433057e))) (q (q (w 0xacc62c83230dde 0x30940f043898826 0x240643d87f90893 0x21ec3fc82c50c61) (w 0xedc03181909447 0x1d54661834301ce 0x1ecc0b084bd151e 0x7840a682770612)) (q (w 0x225c511875305fa 0xf1456c86b31202 0x24dc3508403080a 0x3704459846b08de) (w 0xe244278d650e8e 0x21f443d883d0ff2 0x22543ca81c30292 0x20b2073c2810426)))) (q (q (q (w 0x7ac10e83ef1222 0x12b41e588970a8e 0x1f420a6c4d90782 0x11940b380eb09ae) (w 0xfc41f783510716 0x59e0a487510d8a 0x20c1e2c4150fa1 0x59e1c4884f02ce)) (q (w 0x59c4168c2d03c1 0x11bc26c814d0d66 0x21ec41e87f908d6 0x84c44a87950386) (w 0x184435480e70936 0x1d3c38887510d8a 0xa020a6c149111e 0x34ec60b416785be))) (q (q (w 0x70c0a4887b107a 0x1d541c4884e8eab 0x5243a88625112a 0x36945d581928713) (w 0xc5c2b6860a8eab 0xc945a987d09203 0x313c29b8a9d102e 0x2e1c3aa884f1202)) (q (w 0x20b444a8389112e 0x126c0e1814902ce 0x84c3ca80e7029a 0x213c2098c36829b) (w 0x2d043e8881716a6 0x53414084150646 0x70c073849b0292 0xc8c14040e78f2a)))))))) (q (q (q (q (q (q (w 0x8fc29c414d902e 0x9ec3aa829f109e 0xb0c187889504ee 0x1a341a587531156) (w 0x15642b0888f0c22 0xc6456f860b0b3a 0x126c43d87f905be 0x128444b84a30f66)) (q (w 0x59e0a481c3057e 0x1acc56c840710b1 0x1d4c17f81e10c62 0x2f62109c2bf0386) (w 0x1d3c3e88711011a 0x1564447821d117e 0x52420981931ad6 0x59c4168213109e))) (q (q (w 0x128424e849f112e 0x70c43d883d0ff2 0x9ec14f41678292 0x1ad4444863103f2) (w 0x18cc201840514b6 0x1d4c44a846b08de 0xde46b2834b1166 0xafc43d883d0ff2)) (q (w 0x84e0a487950386 0x34bc30a830b1a91 0x7ac0c988970ab2 0x35943a9889508d6) (w 0xafc43d87f919ea 0x84c42781490386 0x39c3ca885f02ce 0x101c35a40e7829a)))) (q (q (q (w 0x2b646b28859093a 0x59e3a886251162 0x3702073c0e70ee5 0xa0635082138292) (w 0x1212073c0e710d9 0x1b7c0a0865f0172 0x18c1dc42c38ea2 0x15e40e5856b0152)) (q (w 0x128c44b87b31ad6 0xff443684770942 0x1bba1bcc0e70826 0x21f41b3835b113e) (w 0xff4159839f01ce 0x2eea1b3c41307fe 0x313c1dc831104c6 0xc403780630dde))) (q (q (w 0x35cc05580a9005a 0x4c409c87b30396 0xde45598483105a 0xff41c5836710be) (w 0x5243a886df01ce 0xbf43a943678826 0x26415d812b06f3 0x72c06c8127013a)) (q (w 0x236c625882d0f66 0x1d4431b886d01ce 0x3ac043808b0dde 0x4941b3807509c6) (w 0x2d8c0c5412b8292 0x364093890d0132 0x12cc31443898396 0x20f43fc83090646))))) (q (q (q (q (w 0x32dc6f9439f90f6 0xa241918e8903d6 0x277c1fb834f0996 0x30406d84990c9a) (w 0x2d3c15d809d01ba 0x4d45a8882d073e 0x4ac42f83890f66 0xf94073886d10fa)) (q (w 0x3ac043808b0dde 0x1d40cf813109c6 0x1d4431b812506ce 0xaec1bc409d8292) (w 0x313a06dc129031a 0xd3c012806d0512 0xb42e180ab015a 0x1aa012c1cb10fa))) (q (q (w 0xd3c6278071030a 0x15402b80330062 0x1bbc03180a9015a 0x38406f864f004a) (w 0x960e5887d01b2 0x34bc68f843b0d69 0x65c44b82fd080a 0x2d8c57e87531166)) (q (w 0x4a406d82bb0936 0x21f40e58025121a 0x135c075886d01ce 0x4c443d87f9107a) (w 0x2744278083033e 0x5243a88637024a 0x3541848060804b 0x1ad425581e10c7a)))) (q (q (q (w 0x1014099862d0c3e 0x249c1f783710036 0x18609a80b50106 0xc342fd84451181) (w 0x150428b40d5984a 0x7e40a640db848e 0x360c447888901b6 0x35444b893517e2)) (q (w 0x22cc0cb840507ce 0xe2c24a849b1aca 0x1ecc09c885f00c2 0x135c0cf8131004a) (w 0x1a8404e884f0106 0x1b1437e891d126e 0x1d1c6e086510c6e 0x1fe43a8834b0e9e))) (q (q (w 0x52443e887b107a 0xfba012c12510da 0x124c1c5849b05a2 0x85c24740618932) (w 0x183c32a838b0dce 0x1860308131033e 0x961e280250ee5 0x273a04ec90b16a1)) (q (w 0x70449740d59d12 0x3765c48ad881b7 0x39e69782c10ea5 0xddc23482831181) (w 0x22ac19988c70bba 0x4966e086a10696 0x197c3a982e30dd5 0x368c190412b8292)))))) (q (q (q (q (q (w 0x12541c58a54829b 0x61673984bd0836 0x19c4128841f0b19 0x2bfc38b87190c3e) (w 0xdd402180170abe 0x184433c8c9b048e 0x1d1c4cf874f1186 0x65e274860d0786)) (q (w 0xfba10bc3450a15 0x1bec636425188f6 0xc0c5178a6085a3 0xde669385ec86cf) (w 0x921c4c55913c9 0xcbc331439f98b6 0xfde6d089fc878b 0x105624e849f1275))) (q (q (w 0x289c65a81ad198d 0x38443a5850908c2 0x106c0d880c90f16 0x8641e2441f87ca) (w 0xfb41c5847d00be 0x298a1f6c96f0d8a 0x100c1f6446b89be 0x2bc430e83510152)) (q (w 0x2140aa81b1064a 0x324031878b1c22 0xfb620d845d0e96 0xfcc197847d1175) (w 0x11be12a896f0d8a 0xe4c3c984f108b1 0x25bc36283f30716 0x6bc03a846f004a)))) (q (q (q (w 0xd441b5877f02a6 0x1e041f68cb508ce 0x1874192832715e2 0x6c43c58e110e96) (w 0xfb620f87910836 0x1e4c52284dd1449 0x107e30e878f1242 0x107a233c6190049)) (q (w 0x6bc03a87510d8a 0x384430e81b10dfe 0x22465a81ae883f 0x107e70881b1083e) (w 0x2dbc12a89a90dd5 0x12fc14680250872 0x388c0c4801d15fa 0x32ec03180eb031e))) (q (q (w 0x18743c7841f0012 0x6c470883270f02 0x182a146c3e508ee 0xe4c3c9841f8ac2) (w 0x2c436f849b090a 0xa34098861d0ea2 0x14bc2278a26851b 0x15e43028577069e)) (q (w 0x27943c9446f8706 0x30bc23785590ac2 0x1d3c38883e50f1e 0xd4056446f8c3a) (w 0x7457e818716b2 0xf9423b878f08de 0x6c418e831b19ae 0xfb41928af1051a))))) (q (q (q (q (w 0x3243c58e110e96 0x8644c9855c806b 0xe343c985590aaa 0x29142fe86390716) (w 0x18743be8611148e 0x1e641928af10942 0xc9c3c083ed006a 0x2a201ac78b1c22)) (q (w 0xa36206818780de 0x233c1a7835b14d9 0x32d4601877e871b 0x23462c80a900c6) (w 0x1d2c01a87870826 0x1e2c0d880c91c22 0x95447a89fc806b 0x10cc044877e87db))) (q (q (w 0x103665a8461035e 0x8643cc82551101 0xec402f84bd004a 0x315a237cc7d167e) (w 0xc01c80a3187e 0x12f41a6846a88f7 0x214031846f08f6 0x55c1928af1081a)) (q (w 0xc9c3c080350f12 0x6c40648e110e96 0x12dc47f440d8f16 0x24a4012446f8976) (w 0x1f4c45e87c688f7 0x336066849288fb 0x15e2259c93f0049 0x13761a1856b127a)))) (w 0x92149c2930bd1 0xe0c49e44df8b36 0x50b8af2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(14,133605495619790),(15,1040445876622377142),(18,1982578),(26,83568990887960),(27,128102769434758),(28,6383294109016499798155),(30,2535548817783202240660741470543901),(39,1035928528602734689),(48,4442367676705420938909741954097166),(50,1589849285690908694),(51,936862535705043083),(53,8117504253868195029131),(56,61964385010237664757260442),(57,16980582607),(72,9150620989088540393569),(74,510079659085119510680716787846),(78,11621714496409299034126),(88,576511335945879578),(89,1139525616300965918),(94,2028471242300489109506482273075206),(100,10201727009),(102,990912326558498963),(103,7748434236364347834515),(104,1139547606466412574),(105,8634058098081557733406),(106,9335151508814030397629),(107,3166841946426044148030950735741811172514701338),(109,576514084724932637),(110,136129065463146919049809389030130734678022),(114,1139531115805270173),(115,1012673642373899741962646601760),(116,64078972100324597892792456),(127,1035949424961503432),(129,5903674260600472608903),(130,716156463526002742),(141,6715331001493094449206),(143,1026937277166207174),(145,8486213926214093299735),(146,174244678546574956252896109736903779303456),(149,2176968032515577339926),(153,123615100178952994481725446),(157,916146356987535491015058538524),(164,129),(165,139103993135292),(166,9298280536463107375284),(168,85232590958001442349342730),(179,8275540061166663158907882950623257),(180,8634062628076712550547),(182,66499000698567076326113426),(183,1292566082363932698),(184,120410617757789),(185,5756041752418271895585),(186,8043618172539877081231),(188,139103993389225),(189,576478346570055694),(190,9335169527061367193780),(194,503678055741790088286143465109240276279323),(195,7674768860558251925646),(201,15839387793),(203,1427416491869816153541429444918280167153254434),(204,15369224225),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,1288046537603203086),(210,126456051793959),(211,9298276038911934242894),(212,113812943519879),(213,9187573050425099272351),(218,2454456318477612327340725481234461),(220,86871620321313),(223,941365585442832528),(226,720662262310920328),(230,623996740063548215489028571168),(231,80273610948643),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,222108060123170),(241,92918531571846),(242,95117554827398),(243,99515601338502),(245,16980582478),(249,194621209362531),(255,1324114369164140550),(256,1040432130579177617),(257,1044962120432017543),(258,100066833784966),(259,126455112851590),(260,126456052375686),(261,12765628834750780792858),(262,113812742217870),(263,1040418382992457758),(265,413),(266,9335110974768116465852),(267,125358218748043),(273,1342130966965346314),(276,4722776328030002585614),(278,1058459725644382346),(279,128655344107691),(280,12987084341976047943712),(282,130304208887976),(283,623988277582909994478114914452),(286,115462613950599),(296,100948737442090797922213902),(301,11289668611578937106450),(302,4206308038458818846738),(303,282270278373146871828672757766),(304,133605830877331),(306,8965694149300729634845),(308,129206508986507),(309,1094503366204514451),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(319,1040455772629549190),(320,321),(324,918844838191112337),(326,7637875372410832822414),(329,136901882740917),(339,102266997989522),(340,139104933011676),(342,136905507037415),(343,4026990624),(345,120410415964299),(347,1058466322915647630),(353,4722776351119813894163),(357,9150125523854927757336),(358,55315034689386229911437448),(359,1121529913381675189),(360,4722848418062922276934),(361,1139547608815222862),(370,133605361115283),(378,9335156003616356540603),(391,37480390031619712922959900),(399,11806753962473153822752),(416,136350046027809),(419,138555176853619),(421,3440768),(422,139102919499930),(427,1468216364308684806),(428,1468229558448218118),(431,76473524235186243397812378),(434,1094501718346670298),(435,940931153109513257442622267424),(436,1058470171944542378),(439,8670996659618042208395),(444,1121523863047790743),(447,1049465170840576134),(449,1933513),(450,128657693171867),(451,563013731606028348),(452,13356510121307381817403),(454,8412670174545703067793),(456,127248408177052279909048358),(458,2028466290842674116885172300431366),(461,129207784554701),(462,12175328519691929477130),(463,1058472919313989746),(479,1630361895557537869),(482,576493190715285530),(483,16712098023),(484,16443416774),(486,68457777383735339923533166140278956061),(490,7564079388915934544008),(495,1022612225890252600466699935773),(502,94912114339021036592758839),(503,1504246261309063182),(504,1504246261309030414),(505,1504245711217672206),(506,539789009958171628411807850518),(507,960735166479676756437978365986),(518,10200817688),(522,117269494288334069109948482),(524,1094495120001712272),(526,57491443542417847953778846112267059206),(527,139103993299132),(529,1522266157712302098),(530,10067009607),(539,1094495670428213395),(547,136351656902713),(548,1000370411501929863999379488800),(549,856725235101792191927217176635),(554,264946977058585738679398121486),(556,1058470170803519626),(561,576524531696025650),(563,1139547608681250930),(565,4462655047742924050855373231497355),(567,8966158076695923089565),(570,297135835857880420980431011864),(573,124259512238194),(574,9150296677684942733342),(575,1558296054712647754),(576,1558296054712647706),(577,1558296054712582170),(578,1558295504352788506),(580,13893034119),(587,990912328102002771),(597,123314123386407213708361757),(599,100066161770529),(601,139104932528242),(611,12987084341976316444704),(612,932353984919879819),(614,1094498968560287878),(615,1646742),(616,316941969902744220258676195350),(617,73446855664506345344983054),(618,10551947470165694996494),(619,576504185160458262),(621,139104530112690),(622,16980222140),(623,124258908258418),(624,12987084341976316379168),(625,576478346570022926),(626,16926990841650492131688462),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,15705358563),(634,16242229475),(635,563003285842886688),(640,10604478497),(641,120960977133715),(642,1139544311086096562),(643,1139539913509281965),(645,16980476092),(656,86446239720617418101612566),(659,197919140266056),(660,197920146923592),(665,199018785882147),(668,4722852930459380867114),(669,9298276034515498795176),(677,4722884455657577693222),(678,8744815151213861757070),(679,1058470170803470504),(686,490950638600355874),(687,200119438647372),(692,9335174031210683383981),(695,9187514477789003972758),(696,950328247362216010),(697,5903647235703502340231),(705,940873120095320660024565923891),(706,109412029908191688335450154),(712,9039999091788108751027),(713,9187573052623585460403),(715,15503851689),(724,1053963273782313099),(727,4722776342873476685838),(728,316950432973831408656149200956),(729,1288144944296615962),(732,1121529913650462901),(737,923325895078453384),(739,9335156008563756302517),(740,12765556771658043711519),(741,1117027414004105366),(742,1135041812513841332),(743,1135043461982617780),(753,66496823744058005826723980),(755,136904768413849),(759,950359037580492934),(762,1139545411470205136),(766,68726725247035),(767,1121530463137849554),(768,127008761307318),(769,1121523862779265176),(774,576519582752784426),(777,563016481593196636),(778,563013732344275036),(779,9298280543063197409425),(781,9335043359741414146080),(783,14351864145614343323654),(784,114363102060679),(785,14499438098204019736582),(786,3514721),(787,85771571437601),(788,213311967100962),(789,34458075482583139919085586),(790,14942159955973048975366),(791,15089733908562725388294),(792,224856839192610),(793,3449143),(794,1396146674501599247),(795,3514655),(796,3547451),(797,563016481593032760),(799,127007553347782),(800,3186967),(802,3186971),(803,1035948325114331336),(804,3318043),(805,3350811),(806,120410617782426),(807,125358554357905),(808,3514653),(809,819742553489719320),(810,3383583),(812,34458075469069042502090775),(814,15638012054),(815,576478346570055702),(816,216060746170402),(817,576493741612023834),(818,220458792681506),(819,3187043),(820,3186987),(821,4612231007314720849945),(824,14647165200672710262850),(825,1819512527466618890),(826,3383599),(827,576517380843585550),(828,3547439),(829,3186995),(832,3350835),(833,10551803340134145040406),(835,517249968935729370497669986389525625495586),(837,1292563332980850710),(838,3547447),(839,927821796849270862),(840,3383611),(841,3416379),(842,8412701699742960402574),(843,31133529501157608485175306),(844,921139219441970303187357696050),(845,7859263322892843270280),(846,37480390031619712855851036),(847,80273610948675),(852,3547457),(853,3285329),(854,1040451924338589843),(855,7674777888648294695046),(856,3318091),(857,14942313105852063088706),(858,15052993570294320398402),(861,1612371136950886438),(862,3318099),(863,136904970133677),(865,3481935),(866,3514703),(869,15503843351),(870,3187027),(872,80273610948709),(874,13892722797),(875,12765583798203610259485),(876,1292583126337929242),(877,139102986281117),(878,5534437603311664840718),(879,3514715),(880,32342344752912628957028366),(881,711649014735487006),(882,1035908187906162790),(884,75264155229776005848072224),(885,576491542320398358),(886,891425031574011809570312609843),(889,1058460275534192779),(892,120960977576090),(894,3449191),(896,127008761307302),(901,576527280542253112),(902,3416427),(903,71032804604059206840443037),(904,3481963),(905,16616688732438838041762871605100363782),(911,1116972981198831736),(912,139104060407989),(913,1139547608882684077),(914,139104932913321),(915,104576031409769848825667615),(916,16711491737),(917,174241188552255409220958044046253025869842),(919,344403642784541989143871934271339628847118),(921,1053922586415644778),(923,1855597403806826521),(924,127007486197902),(925,563003285104230429),(926,98416425255046),(928,563016481593065532),(929,576510784042254365),(932,1135035761374363817),(934,23878351220444054044270614),(935,3473536),(939,86871888756769),(942,5829855740962542395422),(950,819742001720664094),(959,684627416971264024),(962,127558852591799),(975,1026919683100868776),(989,11806492700365767835677),(997,990912328639283339),(1004,819735405792378934),(1006,837749804301860922),(1007,1810637),(1009,75264598447101760423731407),(1011,981864992377716826),(1013,133605831123130),(1014,299613227610234533880162320418),(1015,4722884429266077171738),(1017,11806492700365767827485),(1019,1504284744283185166),(1021,9298276025712023183453),(1023,133605831188693),(1025,1135006073687965820),(1043,75264155229776005848064032),(1055,1396172513092231190),(1056,1396182411850997810),(1060,416),(1068,576514084523606048),(1075,5829747640823227564054),(1082,9335169527061300396218),(1084,7018337715373481954044637315301468),(1088,68723436568618),(1090,8634103167072106832070),(1101,16309248198),(1102,1116994974383554617),(1104,8744783628215493673102),(1105,1720391),(1106,10551947470165694996502),(1107,576524531696156754),(1108,1058459725644046478),(1109,3449209),(1110,3088705),(1111,837722313356206107),(1112,106390194929469433955590176),(1113,576514084792041504),(1114,708177871660773688811612012558),(1115,490950639741206562),(1116,316949224343213723158590046230),(1117,576493741612089370),(1118,544988887132012576),(1119,38688983800832165461352473),(1121,3481959),(1122,11437526324480443850790),(1123,576527279736946744),(1124,8966135548799832473746),(1125,133605428519114),(1126,13960339591),(1127,1026937277300465809),(1128,8966171583096624423118),(1129,3547423),(1130,1549697656571709014030),(1131,13490135175),(1132,1441220608355901472),(1134,576490992228941846),(1135,8634058125027579117706),(1136,10604380193),(1137,1094477525801844870),(1138,981898531575742554),(1139,1396182408629731366),(1140,7637672709877644050571),(1141,14027399318),(1142,1896045683048497174),(1143,8486529211183694143622),(1144,139104865796269),(1145,1666395641519423511),(1147,37782510797050629058805791),(1148,139103993397456),(1149,16308756627),(1150,127008761307175),(1151,8966158076695788814540),(1152,139102986395821),(1153,707150362641645626),(1154,544988887400448032),(1155,1589821252104241226),(1156,576519580202524722),(1158,7416298266895443984529),(1159,9298212975317508284491),(1161,1134987379708313724),(1162,80273610948704),(1163,6862904954082770862138),(1164,76472970792327787375550618),(1165,14027448416),(1166,3481903),(1167,5866722219609308266574),(1168,139103993364668),(1169,445884951620042758),(1170,114363102503054),(1171,1504245711217672223),(1173,133605831172277),(1174,117112015798416),(1175,4722803382066648186909),(1176,1396146123604959254),(1177,2547999),(1178,1139536064883155144),(1179,3416445),(1180,136351656443961),(1181,14315123807345938333762),(1184,1053962173465305238),(1185,14698070163),(1186,139103791874253),(1187,1139547611231699122),(1188,1094504467595583658),(1189,3416411),(1190,139104933011688),(1191,2914918868503589281814),(1192,1139536064279085256),(1193,10604445729),(1194,990912328639307915),(1195,138550948626493),(1196,1035930179346415677),(1197,1053968764360220768),(1198,8633787858466026315806),(1199,13892837511),(1200,916146359274931756155043266610),(1201,8966135553747634798738),(1202,136904701657254),(1203,981870487116439579),(1204,9187519005577685860520),(1205,128653061865505),(1206,14295416979),(1207,428),(1208,1103514964244193426),(1209,8486340030308973068315),(1210,4722803382066446860314),(1211,9187582044428805013643),(1212,138553096110173),(1213,9187573052624927801524),(1214,1040445877024596103),(1215,9187568539678109270162),(1216,11585118287070851473434),(1217,3449203),(1218,770203506942501000),(1219,136351858475181),(1220,32342455320772237928316934),(1221,1035947773277192231),(1222,1062978718434410635),(1223,113813010628743),(1224,7674750867052342616200),(1225,11585118260682304167978),(1226,30225580726326077035724806),(1227,562999985160060959),(1228,133605831123122),(1229,1612345298024710199),(1230,9298275992726473170974),(1231,3416435),(1232,1360145915297710094),(1233,1117021357562339383),(1234,13651153631026661179442),(1235,986375739971518560),(1237,1117021362931564587),(1238,8634058074443668545626),(1239,136905037054153),(1240,1135026963468754974),(1241,8117409652433872838689),(1242,1612345298226266150),(1243,125358554357967),(1244,981872140075745370),(1245,129207784136843),(1246,716155363678830688),(1247,129207784038539),(1248,139103993348266),(1249,1040455772025569414),(1250,15503843478),(1251,111834973357709642949214290),(1252,837732759052410931),(1253,139104597278781),(1254,2158003661430264906565246617357488003359393888857611157510),(1255,139104597401820),(1256,981868288160776225),(1257,4722884429816101527578),(1258,13651108582383788974135),(1259,111830102944390724457275474),(1260,9335079442422691348680),(1261,120410080764051),(1262,1612403022720712742),(1264,113812742193248),(1265,11585073225236054728730),(1267,229),(1268,113813212414094),(1269,129207784546474),(1270,9298280538115193716918),(1271,139102985756733),(1272,1026937277166174347),(1273,86446239720610821031845910),(1274,129757875929289),(1275,113260302041103),(1276,4722776353871411855374),(1277,945855987910377618),(1278,11437499272096421175334),(1279,986403780672577675),(1280,510087517066062512720043040790),(1281,1058466323049865370),(1282,13893181590),(1283,133605361270938),(1284,114363102093451),(1285,16308953235),(1286,13893189833),(1287,120960977617043),(1288,1704041),(1289,14698586310),(1290,115462613680263),(1291,1026942225236975816),(1292,28723388447),(1293,1269907),(1294,14832803990),(1295,134156727894235),(1296,133606099558606),(1299,126457931768014),(1300,1139547061408719053),(1301,1135044011537268948),(1302,86446239810705903323439126),(1304,7600896314770914394139),(1305,9335110971468910543052),(1306,16309248150),(1307,37783211944482009621430304),(1308,1094498968963555482),(1309,9335038905074752634913),(1310,16712106153),(1311,8458081755156015649691427482067026),(1312,126458669998286),(1313,4722776342873476685846),(1314,4722848418613416312911),(1315,563003285842837578),(1316,127007620407462),(1317,1099011915513651410),(1318,139104597278893),(1319,8634067138824709456076),(1320,1288072926284996630),(1321,1441220603993653277),(1322,7505387856700126030729720984199195),(1323,702614322387607579),(1324,15827788350986566361114),(1325,16711999696),(1326,1139547611231699154),(1327,7018293141067373108565363972071506),(1328,1441220604195176480),(1329,8117283551094550700171),(1330,127007687565462),(1331,12765709902292852490266),(1332,900821639964467334),(1333,1139539913509396685),(1334,936862535235395729),(1335,127008761110697),(1336,12987052816778052313120),(1337,121510666248348),(1338,1121530463070601422),(1339,15772287149),(1340,74960116142588953004081182),(1341,8634058125577939419334),(1342,14094360755),(1343,126456052187175),(1344,136905574162641),(1345,128108541395150),(1346,472934040799182882),(1347,27808651527870649867649046),(1348,126457931743432),(1349,10268827783),(1350,7859141725703306944662),(1351,9335079438573729448093),(1352,1720455),(1353,1135044011537260755),(1354,114363102478471),(1355,932356186828890247),(1356,115462614106247),(1357,2515288694122941222529935329083398),(1359,133606435160283),(1360,133605495578802),(1361,1058472916629209118),(1362,1121529913046130869),(1363,1040455772629557383),(1364,16712106215),(1365,1139547611231781084),(1366,11585037213481465954335),(1367,7674566194725924208775),(1368,66496823744058005491163275),(1369,12765561280205473407007),(1370,9298276039463033012434),(1371,891425031574011810672575840326),(1372,1139544310682984601),(1373,1139544312226996437),(1374,8707921672962785788108),(1375,15503868111),(1376,37783396411922744837668895),(1377,14295441555),(1378,136905506857146),(1379,136905507004629),(1380,1026937277165740167),(1381,136903426441389),(1382,11584825526706189361181),(1383,9187573048774825148602),(1384,127007687368839),(1385,702614324535320603),(1386,16711811241),(1387,1704045),(1388,123314123386405014953541657),(1389,1139536063943516360),(1390,101711335620639),(1391,1139544860908806301),(1392,4021867635813772755010),(1393,856711332602670283501880361034),(1394,1053962173599563979),(1395,76473745632148873740386504),(1396,1171591),(1397,16711614581),(1398,8412701700842337722507),(1399,75264635376620903280885911),(1400,102264782405665),(1401,14094033031),(1402,990912328639144093),(1403,9335110971469111967950),(1404,110025605586145804856950858),(1405,14094164121),(1406,1139536064882999453),(1407,558506282278354978),(1408,96723215838844014482128951),(1409,133055538430150),(1410,133056410894537),(1411,15503999177),(1412,1666456664482406450),(1413,13289054361),(1414,15503794326),(1415,1801502528748806162),(1416,133606435250377),(1417,75264598429087361310228680),(1418,13288857753),(1419,16309198998),(1420,15503401095),(1421,623996742166823858302160109778),(1422,720663361889706126),(1423,1094504467595583690),(1424,708172432675393188987698151455),(1425,1044962120432017577),(1426,139104530219221),(1427,1378133375638200343),(1428,8043600154838469697559),(1429,111838108835827811588194388),(1430,129207784661197),(1431,936862535235281035),(1432,1228871),(1433,1630361895557636173),(1434,198468560125986),(1435,1116994972370288697),(1436,14295687315),(1437,127007687516343),(1438,8707921659766699933834),(1439,1094503916765421707),(1440,1058466873409495179),(1441,127008761258150),(1442,1121521665702461624),(1443,1504246261309030431),(1444,15503376519),(1445,13490380935),(1446,139103993217225),(1448,10551803340134145040398),(1450,63475173277808086433841299),(1451,8043708259925788049435),(1453,679959),(1454,1666466566462398514),(1455,120960977158219),(1456,1139547061408727245),(1457,1026942225773822109),(1458,136901546647657),(1459,15503450247),(1460,13288857735),(1461,1094498968359354550),(1462,6863008549520195027115),(1464,129207784562893),(1465,136903426154641),(1466,15503646855),(1467,13651113095330338922551),(1468,9298280542513240244445),(1469,133605830910099),(1470,927841589400092687),(1471,76170370127776890608680990),(1472,12765561280206010277919),(1473,16711999714),(1474,626472924476817994562544238760),(1477,10671562835),(1478,1612416766616059942),(1479,13208990287230585585702),(1480,16711606441),(1481,8117414156033902870561),(1482,1116992773749678110),(1483,1139539913509388494),(1484,9335097461769137406151),(1485,6752269527285920612497),(1486,1139547611231649965),(1487,73148498570860252624437448),(1488,1094498968963309715),(1489,11806479223651947700256),(1490,1139544310683238557),(1491,130306826453197),(1492,73148498570856949995421830),(1494,6383294111765278867592),(1495,139104597016749),(1496,62871780292669494613074056),(1497,792356586586802898517040226336),(1498,707149264002883720),(1499,936825697434083359),(1500,136903493353653),(1502,1058459725174284427),(1503,113260301647887),(1504,1103511116020621519),(1505,1121523866068074649),(1506,8412701696994047139994),(1507,13651153627726985224245),(1508,119860660609139),(1509,316950433453469273121094074400),(1510,9150679564471803920518),(1511,64383048328715367900954771),(1512,14020088512500852293692),(1513,9298140911124588765262),(1514,139103993397329),(1515,777460802746696892727100358698),(1517,27808651527885493341773846),(1518,297140974714950986839901093940),(1519,4237315833064303522959802078134545244209348674),(1520,1035949424961503388),(1521,1121529913046376658),(1522,136905506963669),(1523,1094495119531794579),(1524,16711811273),(1525,1121521665769595084),(1526,16308682899),(1527,129207784399021),(1528,16980467913),(1529,1338782651207984607975840436797446),(1530,13208805619307515797602),(1531,13355924648406880313355),(1532,1139544311152943261),(1533,136904701190297),(1535,1121530463137489065),(1536,936862535436583047),(1537,5903674262249538740366),(1538,981870487184031777),(1539,139104932528309),(1540,66498484090639526938230929),(1541,124801482539046),(1542,8412701699742826209419),(1543,94909975088665088936460314),(1544,14020088509750865256508),(1545,10470162465),(1546,5866753748655930482823),(1547,67797767510161627584789409332214644768),(1548,13892763783),(1549,74960116147105199498666038),(1550,114852675792881974466011165),(1551,1116979579207491614),(1552,8043600130098720235574),(1553,123615100291544634567647238),(1554,14020966716625668972576),(1555,576519580135342106),(1556,122407096840658888262115334),(1557,200119438647377),(1558,11806492700365566509081),(1559,16980222097),(1560,819754099772031030),(1561,127558852591715),(1562,113260301500449),(1564,15772287181),(1565,1139505274328907806),(1566,71032730812578762820239498),(1567,128103306305670),(1568,7637771781922016583734),(1569,601707171482019217629267410998),(1570,1121529913046163637),(1571,777502516148493557006649753720),(1572,62871780391747587306209334),(1573,10551947455322220896270),(1574,14698111123),(1576,837768498281513018),(1577,810742502202261534),(1578,100615447625752),(1580,114363102011527),(1582,9335079442422691332250),(1583,1094503917638443174),(1584,9150287705671201398812),(1585,9150566928848098377817),(1586,119857371365409),(1587,981886983817895994),(1588,16980467944),(1589,896306371839117322563598729258),(1590,12322906976431257542726),(1591,9150638968851158327395),(1592,8634062630277010899082),(1593,9298276039463032750258),(1594,1139547611231781052),(1595,8634112154473641828406),(1596,56826413324833400894414988),(1597,990912328102027403),(1598,1058466873409249419),(1599,76473708765677375007981749),(1600,932325396946477086),(1601,815239503753166984),(1602,16712040679),(1603,16980246701),(1604,8043618172539943247899),(1605,4722848418062922276878),(1606,1139544860908757149),(1607,1896078671618916402),(1608,128653464518689),(1609,1630362445917470779),(1610,9298140884736309698590),(1611,136905037045961),(1612,120406858768467),(1613,13208386729564038815782),(1614,1466515),(1615,8670996655768945770638),(1616,927827290380279867),(1617,981899631557959818),(1618,138554169983081),(1619,995415378242396298),(1620,576519580202524698),(1621,9003056044249485082654),(1622,71334740861516985543000203),(1623,1116991675178483832),(1624,13355924648408021327914),(1625,8043618185727237677083),(1626,87421308977176),(1627,1139547061408465069),(1628,124806650757288),(1629,716158662482206859),(1630,9150404784419448447030),(1631,16309248135),(1632,1012654900665982928595003260938),(1634,1058466323049701515),(1635,7674566196924947480715),(1636,111833718681875605451677746),(1637,11437499272096421175318),(1638,1121521114201645228),(1639,1058448728380383377),(1640,133605361016971),(1641,213313578180684),(1642,133606300934298),(1644,1053941280395296874),(1645,1026919682631098536),(1646,927840490828922958),(1647,1035941176207327271),(1648,16711614633),(1649,9335174031210213441708),(1650,9187577560622266007734),(1651,1121523315976356008),(1652,10470228001),(1653,981897975645864011),(1654,981870486713802783),(1655,8634112156672665083962),(1656,1053944579600334891),(1657,432),(1659,224308425990216),(1660,287),(1661,1135033560404377661),(1662,69521278119894782356971552),(1663,1062978718636040331),(1664,136905573941454),(1665,8486186851288941322263),(1666,6369256037377223101650926905475099),(1667,1058466322848080019),(1668,1035926881885814886),(1669,1117019163639873575),(1670,15570952337),(1671,133606300934345),(1672,133605361328329),(1673,1139514620849135674),(1674,129206173671594),(1675,94018513068170),(1676,13651540942794041221170),(1677,5903674262249538723979),(1678,601708682897543649348914659462),(1680,87421309026442),(1681,8966167085543706771603),(1682,1630431714076123171),(1684,1049465170840174726),(1685,122408351372412926619615298),(1686,1441218407722090521),(1687,1842040973782655010),(1688,123315045737123898500644930),(1689,981897982156300435),(1690,9187537008981078949918),(1691,114363102445583),(1692,1914089222441812010),(1694,1058466322915647623),(1695,9335119975369697542350),(1696,1522279352187379730),(1697,117570471193471488694116358),(1698,8670996659618042208442),(1699,129207314784426),(1701,117570471175457090184601610),(1704,136905037242449),(1705,13282196222757032304719),(1706,1612416773058781222),(1707,13283268087715086483494),(1708,767614100285683726121861111835),(1709,1139539913509150906),(1712,61479310120983581885907998329176211490),(1713,8195009592078595304595242908794914),(1714,576514084792107040),(1715,14942159955973921456143),(1717,16980467920),(1720,1414189110893436978),(1722,139104060121269),(1724,129757875871889),(1726,7627107077052457967525339045756980),(1727,200119438647371),(1729,15503794321),(1730,66497856761726133561598092),(1731,224308694458443),(1733,15054155518791203438630),(1734,886401339703400408729478545442),(1735,10551947481162623221791),(1736,30225580694789333429927951),(1737,86446239594483646340751392),(1738,1116992773615460380),(1739,127007485927569),(1740,539769060099315557196938428422),(1742,9187527987488173162550),(1744,1747451634826797090),(1745,136904701354157),(1746,136903090577553),(1748,136905573703833),(1750,136351656837177),(1751,96723215973965199523151904),(1752,860241),(1753,1135026962529263709),(1755,777502516148493539412584661112),(1760,3383424),(1761,16711999672),(1763,517250467903347457704092858406200857395266),(1765,76472675437228434505547921),(1766,720655664368648273),(1767,309515236545922659105995464738),(1768,7637731257222756966542),(1770,66498483964537087903039633),(1771,66196547657538609962229900),(1772,55617266144289887205113992),(1773,76472675473257231524511897),(1774,8080601732130087682126),(1776,14462490561363849658374),(1778,6789217058629136621718),(1779,62870046285209169762017416),(1782,136905506594969),(1784,1117005969499996217),(1785,9150404814659709632569),(1786,8486484144393913065499),(1788,8043185786288417079348),(1793,708177872841491411418101317646),(1794,7018293135022669957784852675117087),(1795,13208386729564038815799),(1797,927843788423381007),(1802,981883686357368922),(1803,9150512885652569923662),(1804,9150422813660022513722),(1806,9298275989428407902297),(1808,9298086840441269624910),(1813,66800715464475091397607563),(1814,9298140900131283918875),(1817,124806851911818),(1818,8117553796212875042955),(1820,1135035761441079339),(1822,1058470170803527819),(1827,896339318646771018263444283420),(1828,9150422813659686715424),(1829,9150566911255912357917),(1830,981871590654828571),(1831,14698340499),(1834,66497856761726133561598091),(1840,1058460275534078091),(1841,5132014178744612506526785484234889),(1846,56825306493165181198278796),(1849,1139531116342124698),(1850,1035914782559707169),(1851,5829828728713110102049),(1854,62871558931738411075223692),(1858,10671562823),(1859,203417369329699),(1860,1139536064883155133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aaa29bcd110049 0x3394012459b803a 0x224464588608c1f 0x2fb401246118292) (w 0x2c439f85828c33 0x160e0a48dc11176 0x5ee0a4808302f5 0x214c4218997103d)) (q (w 0x292a31ec17b0c3b 0x38d22dfcb1b0b7e 0x2372377c3ad16c6 0x5243f78255048a) (w 0x1bee4a48024848b 0x1f4a37fcb8d0bd9 0x10c401247198eba 0x9d62bf82748863))) (q (q (w 0x92133c2670049 0x165401245bd8b7a 0x16662cc80248b2b 0x92278c4f10049) (w 0x15fc277474791c6 0x163e2c7802489df 0x10e2139c57f04e5 0x52411844398afe)) (q (w 0x131e0a484c68463 0x922dac5b50049 0x5242ef45bb8b76 0x17860a485e08bbf) (w 0x17722edc1490bb5 0x10a401245dd8292 0x10b621680248853 0x92217c42f0049)))) (q (q (q (w 0x5242fb4435886a 0x17e60a485f88bef 0x17ea270c14909c1 0x15fc13845fb8292) (w 0x16de2db802484e3 0xcca136c26d0049 0x52427143338292 0x1d2e503802489c7)) (q (w 0x28aa27ac57f09e9 0x5242d847518afe 0x1d4e0a48d648b63 0x923aaca390049) (w 0x524375475d956a 0x1dce58d80248dd7 0x923c7c57f1605 0x2c940124795958e))) (q (q (w 0x1f4658880248f67 0x92385c1490e15 0x5241a547f99572 0x1d3e0a4874e8697) (w 0x9240bc1491489 0x266401247ff8ffe 0x20f655d8024905b 0x9232fc1490cbd)) (q (w 0x15fc5bc484f97ca 0xab6156802490bf 0x2c12436cb1f0049 0x5245ef487b8afe) (w 0x222644d802490fb 0x92447ca0b0049 0x15fc5b0489597ce 0x226e0a48c2c912f))))) (q (q (q (q (w 0x9221bc4370049 0x24ac012489f92c6 0x21660a488589183 0x9246dcc450049) (w 0x310c012435f86be 0x152e0a4854a91bb 0x92453c149114d 0x31cc01248e3928e)) (q (w 0x242e65f802491eb 0x22ca488ca1f0049 0x52426848b38292 0x24a62bf8cb689a3) (w 0x92495cc750049 0x15fc0be47eb8fd6 0x2326464802482fb 0x22ea49eccd10049))) (q (q (w 0x335401248bb8292 0x251e51a8024927f 0x924a4c14913f1 0x52448449639a1e) (w 0x266655280249213 0x24ba4d4c1491af9 0x52453c492f8292 0x27960a48dc693bf)) (q (w 0x25d226bc14909ad 0x52433149758292 0x274e0a489d28cc7 0x922e5c57f0b95) (w 0x15fc63f49f99496 0x231e0a488c6940f 0x2802505c1491839 0x52451f4a018292)))) (q (q (q (w 0x9861308024943f 0x92511cba10049 0x15fc43a44db89b6 0x28960a48a4290eb) (w 0x92514c57f1451 0x15fc5d44a2b979a 0x2460a48090945f 0x92172c2e50049)) (q (w 0x52433b401d803a 0x28d65b580248cef 0x92468c8d10049 0xf7c01248cb9196) (w 0x23fe47f802487bf 0x2c21c8c3910049 0x23ec01240b18292 0x940a4826491f7))) (q (q (w 0x164e2c9802484cb 0x2a4a0d3c57f034d 0x5244584a398afe 0x28fe2bf8b9e9163) (w 0x92521ca5d0049 0x5241fa494d929a 0x17362bf85cc87eb 0x1fba3f9c1490fe5)) (q (w 0x52439547ef8292 0x22fe0a488be8e57 0x36ba3ddc1490f75 0x317c0124a458292) (w 0x8a60a482289497 0x183245cc1491171 0x1644012460d8292 0x14e60a485388b23)))))) (q (q (q (q (q (w 0x92433c14910cd 0x185c01242cf859e 0x25fe2bf897e8c2f 0x92231c14908c5) (w 0x15fc4b845058a0a 0x29765f1802492e3 0x9253ccb9d0049 0x338c01245698ad2)) (q (w 0x2a7654f80249527 0x924bdc97b0049 0x16e40124a9f97f2 0x2a965c280248b73) (w 0x309a3a1c1490e85 0x15fc6074aab8292 0x16be0a485ae8aff 0x2dfa55ac149182d))) (q (q (w 0x2cfc0124ab98292 0x1f8e3f180249577 0x92135c26b0049 0x134c0124ac796f6) (w 0xd961b2802489a7 0x32a2581cba50049 0x6ac0124b058292 0x2c4658980248357)) (q (w 0x59a589c1491795 0x347401241678292 0x2bbe57780249637 0x92154c2a90049) (w 0x13340124ac5958a 0x2c5e58b8024899b 0x9220cc4190049 0x288401243c7878e)))) (q (q (q (w 0x2c7e69180249443 0xb0a030c14900c1 0x52406d42c38292 0x39e0a480e681b7) (w 0x65a092c1490249 0x2a8401241978292 0xb460a482d09543 0xf121b3c14906cd)) (q (w 0x2b3c01241498292 0x11be2378024878b 0x922cdc59b0049 0x16fc0124acf9bda) (w 0x16fe725886e804b 0x1d22592c4e91961 0x3874438474983d2 0x129c52c896e967f))) (q (q (w 0x29662188c70894f 0x171a5a7c2bf055d 0x7c430586090ad6 0x1d3c2748d3883e3) (w 0x2d4e18185f88b8f 0x2d6640f85391041 0x266616784f31331 0x2d86415854b1051)) (q (w 0x1f343e7895d1925 0x35c4141846296d7 0xa0e6798639049e 0x20ac4148e071009) (w 0x2de60e1803496df 0xafc5bdc2550dd5 0x2e1612a8aaa96ff 0x10c41e78a9d149d))))) (q (q (q (q (w 0x70c4064b879196 0x7044064b898f02 0x346c46b87d8971b 0x2e760198107176a) (w 0x6bc05280630209 0x20445ce8afc973f 0x1e843af84af173b 0x2e860d88b89171a)) (q (w 0x22408d85e30fb1 0x28c04dc09b010a 0x46c0bf8c14974b 0x2e940318105035e) (w 0x41460a409b8136 0x2e7c031811b02fe 0x49a04dc09b014a 0x4143ec8b9f81b2))) (q (q (w 0x26e04d80850112 0x46c6e58ddb1861 0x12bc04d802d0062 0x1e825d0cba10362) (w 0x2e245d08b8d971a 0x2243ec4ba18ebe 0x2ea62578ba5810a 0x3640bf81030fb1)) (q (w 0x18c0d88105024e 0x28a081c4af171a 0x6c42578105010a 0x40c05141058206) (w 0x49c06c8ba90362 0x40e5c681b1020a 0xd3c3ec83a707c5 0x202c07080d90472)))) (q (q (q (w 0x126c250818b031e 0x2e8440d81b11022 0x740c54105971a 0x41c5d2894701b2) (w 0x6c417e8741095e 0x2e865c68ba11036 0xd3c3ec805500e1 0x20440c480e101b2)) (q (w 0x2e8202acb8d0362 0x154038c4af011a 0x15640c880d020a 0x39b40c5849b00e1) (w 0x6c402a8c3101be 0x1f6202ac819171a 0xcc02a80531436 0x26404f8031005a))) (q (q (w 0x8e42bc40558206 0x30c416b829280e3 0x46c06c8e6d00e2 0x2e3402a84af174a) (w 0x26404f8031005a 0x46c58e40558206 0xb45c681b1095e 0x2e243af80550206)) (q (w 0x1c603a84e280ab 0x206c04fc303055d 0x67a081c80500aa 0x1e3a082c13119f2) (w 0x24dc2fc429386a2 0x128445944af8d46 0x286e4d582e88d47 0x7bc53c8e891255))))))) (q (q (q (q (q (q (w 0x14dc2ba4b1d8ada 0x7bc49a856d12c6 0x193c0df88ca8aeb 0x15d41c18c87136e) (w 0x15d62b6883d03de 0x258e4598403135d 0x258c391864f0ed1 0x7bc24d8935096a)) (q (w 0x105c2be49638ada 0x15f460989628afb 0x15b40f789350a6a 0xa5c2c44963897a) (w 0x20ac6778c9b055e 0xd2c4c186fd1052 0x162c0988496935f 0x26ba24bc25513a6))) (q (q (w 0x2dcc1e784971826 0x260c2ce86db190e 0x14d457385230696 0x368c11984f51382) (w 0x24042b6860b05fa 0x29340f785c10aea 0x125e2b6857712c6 0xabc480c1c11045)) (q (w 0x23c24b1c7a3113a 0xb041f649af892e 0x18e4174868d1356 0xc5c17e8cf304aa) (w 0x258c2ba84971252 0xc7418b82fd052a 0x258e2ba84971252 0x146406a83c9069d)))) (q (q (q (w 0xe0c2bb89630aa2 0x28a44948233135e 0x15b40f78575092e 0x7b418b817c8707) (w 0x41c0d88a8c8793 0x14042bc8ce90c9e 0xc742b681ef1826 0xa540f481ed05ba)) (q (w 0x15d62b6850a892f 0x24043d14497892e 0x356c4848d049203 0x166c27a825513a6) (w 0x64c67986391202 0xbf41c1856d1826 0x125c18b831d1b46 0x32145f0860a8b37))) (q (q (w 0x125c2cd8c130326 0x15f24b1c56d0706 0x2bf436d457d8a6a 0x26be2b681ef0afa) (w 0x181c2ce8b8b08c5 0x70c206876104aa 0x2384192856d1256 0x125c4b1859b135e)) (q (w 0x125c4b189af0ed2 0x166e0f48ce6892f 0x1b6c0f7872315f9 0x21ac14982d08e47) (w 0x13d457b88b310aa 0x126c18e856d1256 0x32140f583e5097e 0x125c1c187230806))))) (q (q (q (q (w 0x24a2149c6db0ada 0x23c2391c293063a 0x7bc1b242938526 0xa4c18e856d0c16) (w 0x1d3a149c7230706 0x22cc4e447239186 0xc0415749638dd6 0x1a624d7c7a7103e)) (q (w 0x18c439687090dda 0x142a332c2bd0cca 0x1f6c33282af05fa 0x125c2b685f1104a) (w 0x1bb61a589830dfa 0x7e44da81f91b19 0x754126834b0dfa 0xc5c303859d0b12))) (q (q (w 0xd2c4c1856d0dda 0x141c0398a328ddb 0x15d618b85748a0f 0x141c2e886ed19de) (w 0xaba376c38309ea 0x24a41e4889d05fa 0x15d4414472d8ada 0x125c14a872d0dda)) (q (w 0x1ebc18089d28aeb 0x26b433246ed9bea 0x74c10c88571382 0x278c17482c1027a) (w 0x125c2f883010f76 0x18e4354825509ea 0xd2c4c186fd19e6 0xe0c14985750dda)))) (q (q (q (w 0x26b627487b08e5b 0x24a42ce85070275 0x199209dc56d0c0e 0xabc4e082c1135a) (w 0x1eb409d82fd0466 0x260c376872d0f3a 0x15d412a834b0dfa 0xa4c24b85f109ea)) (q (w 0x32146ca413b8706 0x2c242cd4507855e 0x15b430389290b3a 0x1bb649c831e8aeb) (w 0x1674302849b1166 0x33cc35484e70b12 0x1cb6201834b1306 0x27044d582c1055d))) (q (q (w 0x8cc64382e90e5a 0x9542ba82fd1b46 0x125c2b6829505be 0x33cc31c813b0526) (w 0x182a2bac34b1306 0x368c277821514e6 0x15b40f7859b0a56 0x126c27088228b37)) (q (w 0x18942ee859d0c0a 0xccc35286a71156 0x15dc291882f113a 0x1cb656988548d4b) (w 0xcca455c13d10c1 0x1a92456c5dd115a 0xbf464384030aea 0xa4c2cd83c91252)))))) (q (q (q (q (q (w 0x15b424b813b0706 0xb04456413b852a 0x15d645587b48793 0x126c2bc84031165) (w 0x141a2cdc56d14f2 0xa5445983c90b7e 0x148c14984970706 0x23c42bc84030aee)) (q (w 0xf2443745078ada 0x15b42bb85230a0e 0x34cc1374507892e 0xf942798aa10ad2) (w 0xf5c0f5860f098a 0x321453c85b5190e 0x15b40f682950a0e 0xb7c09d82930706))) (q (q (w 0xc5c2cd882287af 0x15b41eb85071256 0x13821ebc13b092e 0xccc20186a70c4a) (w 0x208c2cd889d0af2 0x23c2283c3170ada 0x18141c181ef06ca 0x4ec1eb859d0ada)) (q (w 0xc7c15d84b28ad3 0x21543d583df0d42 0x15b4302849b0a0e 0x15a42cd8baf062e) (w 0xe0c14a83d70b3a 0xc5e09d8293092e 0x13140f78adb0039 0xe0c539860708a6)))) (q (q (q (w 0xc5c17e82930c16 0x5ea09dc13b0ada 0x1ef20d9c1b30272 0x7be402880b0b5e) (w 0x2bf4149c0330389 0x254c47081990362 0x42c48a43178a02 0x2edc0c18063024e)) (q (w 0x6ec0d889530066 0xc5c1a788e10c9e 0xf5e28084bf0982 0x18c6408573012d) (w 0xcc05680ab0306 0x6c447089530c9e 0x13041eb834f062e 0x25e0cc8501097e))) (q (q (w 0x11820c1c10f1379 0xcbc1f641998872 0x33cc3468639062f 0xc9c02a432f857e) (w 0x10341928af1065e 0x3144a3432f92a6 0x1d7a062c89f08f6 0xe0402b8051014e)) (q (w 0x14dc48588890fb2 0x1d543a5864d069e 0x31423d826d0862 0x24421ebc81109e6) (w 0xf7e062847b0b22 0x23fc3ec8cc507ad 0x9b4218864d1216 0x9b640880c508f6))))) (q (q (q (q (w 0x3140b5890b11b9 0xf5c3ff826c87af 0x30c4a3426d87be 0x124c02d890b0fb2) (w 0x1ef21ebc4311196 0x31240b2840309a2 0x280c68381310fb2 0x15455f84f3101a)) (q (w 0xf5c24d826d0862 0xf7e4a380eb1216 0x24dc50588f91035 0x155434185590cae) (w 0x24f440287bd0f42 0x1f6466281651576 0x126c02a848b0186 0x251c075890b07ae))) (q (q (w 0x9b42788a271506 0x1ef2061c43107be 0xec40ef810f129e 0x154061874b0716) (w 0x22241a8890b04da 0xf7c404894701d6 0x1ef40d58c1a8187 0x28dc3a288d30d06)) (q (w 0x3ac24d80550bf6 0xc1c40683df128e 0x24d440d8b630f42 0x222413684f306c2) (w 0x1d4a0d5c3d71022 0x92401e87bd1836 0x6ac2ce859915de 0x201c3eb880f100a)))) (q (q (q (w 0x251c24d843100aa 0x20345b187a10a32 0x13cc1b089351036 0xf5c408888904da) (w 0xe2c4a7403d8186 0x5a43de87d913fe 0x154061803d064a 0x22241a8890b0862)) (q (w 0xf7c404894701d6 0x30e1438270807b 0xd2a0b4c2d718a1 0x1a3467941ab9306) (w 0x9c64a5884884db 0xcca1ebc7fb10dd 0x1b0c3a743df8582 0x125e73b89148917))) (q (q (w 0x1382259c8e1010e 0x104c59744bf920e 0x1b8c22d8759098b 0x27c2283c0c70912) (w 0x233c1fd456993ce 0x254c03843fb810e 0x1004283810d01d6 0x16460a386d88ae7)) (q (w 0xc8c3b3876113e6 0x106c1c5800f075a 0x122408685730372 0x166e07580c70a0e) (w 0x166a2c8c5911149 0x34dc27144c5898a 0x1f9c21388cf0b7f 0x6dc19187dd0b22)))))))) (q (q (q (q (q (q (q (w 0xe2c2cd84c50efe 0x3ac244810d0ae6 0x279c28380c70836 0x14402d818a836f) (w 0xfee4f383fa898b 0x6da283c1cb1561 0x381c3b841b788b6 0x13822b9c75f0ede)) (q (w 0x12fa2cdc7691b66 0x188420084030716 0x244a014c0230052 0xe2c25fca471382) (w 0x24543f381db03be 0x233c5648b2f07f2 0x10a422d80c70836 0x15a4049460f93ce))) (q (q (w 0x42c307845b0852 0x10041d7800e8127 0x116c063810b0126 0x128401440938c1e) (w 0x183e21489b68053 0x6dc0498119119a 0x1da2049c9e7018e 0x273c3b387770052)) (q (w 0x6dc20d81190372 0x1e3c22680c712e2 0x1002014c45b0126 0x36cc1d784e100ca) (w 0x1abc201800f0ed2 0x1c6038840080cb 0xebc1fc84030d45 0x1f1c3e287d50dc6)))) (q (q (q (w 0x42c47089cf00ca 0x31c4b880eb0052 0x116c049878f089a 0xe2c17e85b08053) (w 0x15442ab82fb0ab2 0x2a1c5ed81310fba 0x1f9c4e789130942 0x1b8c0ef873d122a)) (q (w 0x106c075810b1a2e 0x1e3c22680c712e2 0x3162032c45b0126 0x19408c80938826) (w 0x19601480c7036e 0x31c032810b092d 0xa45de806512a6 0xeac08f402988b6))) (q (q (w 0x279c22d8029084e 0x245473b81a08053 0x3ac03a80230dc6 0x116c08f4065818e) (w 0x3a2a8c9e7084e 0x109c06389b70c42 0x16c64f38551075a 0x25bc31b806507fd)) (q (w 0x109c22d85b1119e 0x1964f38551075a 0x148c2ea82bb1955 0x229c0fc8e070546) (w 0x1f3c20d897112ba 0xd2c37e8cf30d1a 0x26dc46686e28aa3 0x1f342a884290ad2))))) (q (q (q (q (w 0xa422d80c701d6 0x279c0db87bd00ca 0x116c307863e8aa3 0x9fa2d8c9e70aa2) (w 0x16c42778701004e 0x154601481b70aa2 0x6dc013827f0411 0x1402104c02909de)) (q (w 0x14822d8c1b1098a 0x10022eac9f30a0e 0x183e0c584c50096 0x68c240824518cd) (w 0x1543078c8919da 0x13220d1c5d50362 0x18dc36f81a300a6 0x3ac001811912de))) (q (q (w 0x114406385510836 0x19422d878f089a 0x95464741a3836e 0x1b943ee84e90696) (w 0x2a5c3ec82458e66 0x31c20d81a30772 0x19422d878f0692 0xa427782090e02)) (q (w 0x3ac03841a3836e 0x1e3c1a483b90aa2 0x1c6014806508b6 0xee40388a97092d) (w 0x116c3c78349018e 0x294a038c02900ca 0x218c3d483770d0e 0x20d43f288571016)))) (q (q (q (w 0x25e423f83f50ea6 0x1b7c109873f0d42 0xfd632f896712de 0x7ac17e84131489) (w 0xe2c1fa860914f6 0x10041f282130d42 0x36b21fac4e300ea 0x48415185230bd6)) (q (w 0x183c3af8a7f0ae6 0x197c09883f50a0e 0xd2c34686fd1366 0x1c4001811919e6) (w 0x113410487010346 0x13bc1a4843b08a2 0x106c075878f12e2 0x19422d81b7018e))) (q (q (w 0x15a2038c5510052 0x48622d80710852 0xd3a0d1c0eb0b7d 0xfec1d180511cfa) (w 0x6de4f388cf010e 0x6e6007810b0371 0x6e4271807511bd 0x19422d80c701d6)) (q (w 0xa609085510052 0x233c2a8845b0345 0x279c03884290052 0x233c22d83fe80cb) (w 0x279c03884290052 0xa401184b28053 0x454011c065018e 0x116c48f89e08053)))))) (q (q (q (q (q (w 0x8c06383e50226 0x128c0c88c6080cb 0x8c427082fd18c6 0x84c35086e70666) (w 0x109c1dc805b00a2 0x26dc2058451089a 0x3a038c9e70806 0x4861ff8a6d00ae)) (q (w 0x116c08980c700e2 0x25e445940718046 0x16c028828b0322 0x2d1451e83b905b6) (w 0x1144227844d084e 0x48420189b70816 0xf94089845b03d6 0x1c40148023018e))) (q (q (w 0x1dfa038c9e700ca 0x17a44bb87d9057e 0xaec223811308b6 0xa401180c700e2) (w 0x76c0ef84be80e3 0xeac1d781131372 0x8c063841b00e2 0x8c08380650716)) (q (w 0x1c610e867680cb 0x19422d81ad0801 0x95447640658046 0x3ac19287dd0696) (w 0xa4032805503f2 0x3a090c023018e 0x77c39e882d119e 0x4864f38121018e)))) (q (q (q (w 0x48422d8a6d1a41 0x9fc37241218046 0x31c0ef80290242 0x1312014c0230226) (w 0x10441c68a1708a2 0xffc4f480c919d2 0x1940d8845b0802 0x279c0118029011e)) (q (w 0x1174011c023020e 0x19621c801c8053 0x1a60348e2b031d 0x192063c26d0545) (w 0xe6a090c3490976 0x279c1a741a396e2 0x8264f388ee8373 0x1dca118c9e71269))) (q (q (w 0x279c00642db93ce 0x2e4f3800a801b 0x2faa003c9e7000d 0x279c42f434f93ce) (w 0xebe4f38ae68737 0x2bf21fac9e716c5 0x279c34a43fb93ce 0x12064f3879e8823)) (q (w 0x27621afc9e706bd 0x279c62e44bf93ce 0x15464f389b68993 0x2f122b4c9e719b5) (w 0x279c4a8457393ce 0x47e4f3811e8b7f 0x24622eac9e715b5 0x279c47f45eb93ce))))) (q (q (q (q (w 0x18864f3864e8c1f 0x1c3a31fc9e70e5d 0x279c467464f93ce 0xdbe4f3836e8d07) (w 0x228234ac9e715d9 0x279c54946a593ce 0x1b664f38aa48d5f 0x2e62387c9e7151d)) (q (w 0x279c606472f93ce 0x1d564f387e28e8b 0xd923b9c9e7193d 0x279c10a436593ce) (w 0x1dfe4f38b10842b 0x22123cfc9e712d1 0x279c6a247e393ce 0x3564f380d49023))) (q (q (w 0x11ba1e2c9e70789 0x279c012446f93ce 0x20b64f38920804b 0x1bba1c6c9e70719) (w 0x279c10b46ef93ce 0x217e4f38e62842f 0xcca29dc7490a75 0xc8c40347499a5e)) (q (w 0x227e10e860c910b 0x228640e833b066e 0x229655f80231389 0x249c455c3250f81) (w 0xcd44b788a10d8a 0x22b64528833066e 0xf7c467c2fd1059 0xce419d89d491bb)))) (q (q (q (w 0x23b6245892691bf 0xcdc19a88a51066 0xce419b85c891df 0xcdc19a88ec8b93) (w 0x22aa47fc83311db 0x68c0dc48ab91de 0x20ec27887d10fd6 0x237a3e8c8ab115a)) (q (w 0x20720d5c7d10356 0x23bc3e081ab064a 0x118407584d08357 0x7e4391851689a3) (w 0x6ac41c833b066a 0xcee07589468357 0x6e2138c2710b91 0x100c26843d387a6))) (q (q (w 0x28243e084d18936 0x1d2c3138131064e 0xacc1d689550e8a 0x20dc0d58807042e) (w 0x3ac4a746278862 0xcd43e081bb128e 0x189c4198837066e 0xcd408a8946866b)) (q (w 0x1a7a19ac1ab100e 0x6ac403890b1c9e 0x6ac4424335866a 0xc9c13887c08c4f) (w 0x6ac4038627103a 0x201a138c335106a 0x2b3219ac1ab064e 0x204441a46278602))))))) (q (q (q (q (q (q (w 0x23b42e4883b1066 0x252c191881d1142 0x1f0413884f51092 0x9c60d58807066a) (w 0xce419b86cb0b21 0x20dc19a87c10376 0x104c3b1433784e2 0x47a19cc075056e)) (q (w 0x12542b984b706ba 0x2d440cf87a50262 0x6ec50c86370672 0x9c441b83350f82) (w 0x207419b88350756 0xc8c19a87c111fe 0x228208fc1ab100e 0x6ac403883b0646))) (q (q (w 0xd840dc411f823e 0x9c61d081b88357 0xcd603c8145033d 0xcde08f80ed1981) (w 0x15e219cc01d0551 0x156429c435d8c42 0x1444212858c8b23 0x177c2d18a84884b)) (q (w 0x101427045c98bc2 0x109c52084928bc3 0x1d1621381b88d3f 0x12fa243c48708c1) (w 0x76a3b1c1b9084e 0xeac3a547a5886a 0x1f462158bce8f83 0x1d4a403ca1d0985)))) (q (q (q (w 0x1d14230481d88e2 0x51c0b7819c9067 0x44608886ac906b 0x1bac157827b0c61) (w 0x47c0e182bf02ce 0x6f60de87ba8d5b 0x1e9241bcb0d0371 0x21b41d484611692)) (q (w 0x1ecc41b89eb0ace 0x133416d456789e2 0x1e962788009086a 0x21b241ccb17106d) (w 0x1e940ed805d0ac6 0x13c441c89eb1692 0xea42dc897a80bb 0x159c02e84f11072))) (q (q (w 0x8140f48b6c80bb 0x2c7c26f8a4b04ce 0x76c21a8ac704c2 0x20e44f58b4900ba) (w 0x1ec30f405d89e2 0x352a0f4c11f0102 0x98608f817b008a 0x59a133c1c71805)) (q (w 0x176a1d4c11f0c62 0x159e292851106e6 0x27e22edc4f30189 0x1d42012c0250b7a) (w 0x352c20a45bd925a 0x1d4c31b8407066a 0x1e9608f896f10b2 0x136420a837305a1))))) (q (q (q (q (w 0x24cc0ce42d1823e 0xdac1cf43738542 0x2d1a013cb49004e 0x9045a8439f8916) (w 0x18e45eb8332882b 0x1c24293448b8d52 0x24746c889a09073 0x118241dc11f0e9e)) (q (w 0xcc418b486d8202 0x72404681ae862f 0xcc6087805c8393 0x1862442c89b0751) (w 0xe4c57c48a18202 0x22b621a80ce9157 0xf3246fc11f1311 0x47c00043cd823e))) (q (q (w 0x18b608f862c8003 0x19c2317c11f0c5d 0x47c3594671823e 0x23b608f893a8d67) (w 0x187a35ac11f0d69 0x47c311461f823e 0x21f608f887c8c47 0x30a2477c11f17b9)) (q (w 0x47c61148ff823e 0x1a5e08f8696920f 0x4ca3f6c11f0fd9 0x47c5704133823e) (w 0x247e08f8d2a9233 0x359a490c11f1a61 0x47c6a5492b823e 0x24ce08f8994925b)))) (q (q (q (w 0x12aa49ac11f1a85 0x47c34344ab823e 0x24e608f89e48d0f 0x97a0dac11f0369) (w 0x47c56c425f823e 0x254608f8a9a9277 0x1caa4aac11f1399 0x47c389472b823e)) (q (w 0x11d608f84748e27 0x2ad206bc11f01ad 0x47c0b34969823e 0x25de08f8bf282cf) (w 0x65a092c11f0249 0x47c6e74197823e 0x37608f80dc92f7 0x322208fc351129d))) (q (q (w 0x654500494f832a 0x12543ef88329313 0x1d6447081a101d6 0x14c047896f0c6e) (w 0xeb450682b300ea 0x219c52b8822811f 0x5c445948338f8e 0x5c408a883282e3)) (q (w 0x304c213846101d6 0x100c2a884270dde 0xeb450682b307fa 0x198a047c323011e) (w 0xeb42084115826e 0x1a6c534812882e3 0x2e8c448441188a2 0x1bbe44988151056)))))) (q (q (q (q (q (w 0x8c1fc88eb0d29 0x6e20b8c171075a 0x5c41ad83f98fbe 0x126421383ad092a) (w 0x13443b44171875a 0x134448287c689a3 0xacc5408757039a 0x12d4550849b0492)) (q (w 0x100c46584311782 0x155415b84f50d4a 0x16409883ad06de 0x5940b5805302be) (w 0x1cec3ea41cd82e2 0x1dba1b7c7c70f36 0x3143b88a7f0a96 0xeb4159840106a2))) (q (q (w 0x5c40b58053011e 0xa92047c1cd09e6 0x1ce404741cd84ae 0x14e1d6817100a6) (w 0x23b2047c4310925 0x2b1c06241718c3e 0x1f540dd88708567 0x6e41b18912875b)) (q (w 0x80a25ac0e10182 0x2dcc3bb420386d6 0x1a563918c9a89a3 0x102c2b18cff0459) (w 0xe5e1cb8bf6845b 0x171c2a2850d1351 0xcac3188aff0e62 0x1d3c388830305fe)))) (q (q (q (w 0x324c2fd855e8d4b 0x1774385850d0886 0x1c5c47682c70b5a 0x2c1405d861f0d2e) (w 0x1c44109873f1212 0x11417544438e9e 0xa6432f42e985d2 0x884389455f9176)) (q (w 0x1c2e45284f28b5b 0x2322391c61f0c51 0x6ec3df473989e2 0x4be16c812e8e77) (w 0x2aa439485c50f3d 0x153e65c854e85b3 0x171a07ec0fd173d 0x59c07d4197832e))) (q (q (w 0x1d5e087894281f7 0x2aa2419c37b08e9 0x1772433cdc3051e 0xe6431748cb950a) (w 0x120c00984210d6a 0x8a432f80b112ea 0x250e4b786df0272 0x7c618d83fb03e1)) (q (w 0x207430dc49b0c35 0x1fc0a0862e932b 0x59c19b84e30cbe 0x18dc19a87d7101e) (w 0xf0445949a992de 0x25bc362840507de 0x26b62778b068783 0x10760cf807f0839))))) (q (q (q (q (w 0xb144dac27b0665 0x94448249b784b6 0x26f63118de084a3 0x24b43d2846911d9) (w 0x27264b78637066a 0x135a4e6c5630371 0xb464149d581e6 0x13fc31449d98216)) (q (w 0x95410d85890c3e 0x86c49949e183a6 0x33cc31c82eb0cc6 0x279649581e09267) (w 0x160a35bc6230d6d 0x1a6c23049e7828e 0x2c1443540e981d2 0x27ce010846493e3))) (q (q (w 0x28060ef81dd11e9 0x84548869b0871 0x304c0ab800508ca 0x6c40898ae9035e) (w 0xa9c6ec826e8873 0x304c38788f4854f 0x2c46d987688d37 0x1a6c23388f58ece)) (q (w 0x119e20d81b90b1e 0x604233860911e9 0x2a4420d8c83024e 0x140d88021054e) (w 0x2c5c00e8c130262 0x55c21c846511ae 0x6bc19283271826 0x6c40898ae91832)))) (q (q (q (w 0x3a40bf80a28303 0xb40d78005182a 0x6c40898ae90302 0x2ac1ed80a281d3) (w 0x2bc45c2896a82ff 0xc94193805501d2 0x44c57481af0262 0x3a406441818362)) (q (w 0x328c0c383b4854f 0x11641538ce902ae 0x6bc1928c190302 0xc0d884f515d2) (w 0x6065b380e90226 0x2920c3c4291521 0x61c0dc806f0c42 0x33a45b4802106c6))) (q (q (w 0x60407481b10112 0x13cc3ae40e9854e 0x1c1b189908303 0x61e037806d0372) (w 0x3a447081b1155d 0x254a153c0e912a6 0x3840c3443981d2 0xb44ec812d024e)) (q (w 0xa9c21c810b11c2 0x3a428080e90362 0xa9e73a8868830f 0x238221cc73b1045) (w 0xb44a9446781d2 0x3242233c0e908ce 0x384310469b8aaa 0x254c233810b024e))))))))) (q (q (q (q (q (q (q (q (w 0x6c447081870a02 0x56c24840e981d2 0x31ec24b41878866 0x61e28080e9030e) (w 0x6c4233c6210159 0x1404074849700c6 0x12dc47089530066 0x1246280818707ea)) (q (w 0x40406c890d07e9 0x14044a981870922 0x28ec1d6418791c2 0x1246280843302b6) (w 0x1cee0dc80330145 0x16c402b83a701c2 0xeb424b84bd00c6 0x254c07481b10922))) (q (q (w 0x12460c388e10a02 0x15c1d38dd70e75 0x14044a981b100c6 0xa4c1fa43a791c2) (w 0x63414382368527 0x36421980cf0526 0x3a40d883a7092e 0x17c4470850112a6)) (q (w 0x57c0ad8496850f 0x14040c38491050e 0x3a141f9415f81d2 0x11645a18244830f) (w 0x1b140c3838b0ae6 0x1d420d81d912de 0x7240d784610d1e 0x154007840d196a)))) (q (q (q (w 0x77c19381c3018a 0x6c43ab80e9122a 0x261c29d418782be 0xe0427a812d137e) (w 0x197458a875106c2 0x15c21380e50ae6 0xc9c4a381af08c2 0x2dfa0e1c1b1020e)) (q (w 0x10340648cbb01d6 0x12ec30784f2848b 0x23c0628abb096e 0x2bc41938055048a) (w 0x61e0af81870386 0x6bc04281731229 0x61c6748c13020e 0x57c0d8875701d2))) (q (q (w 0x55c0b989a6830f 0x57c3ab818702ca 0x274c30c415f81d2 0x24543d5872d0602) (w 0x596674810701d2 0x61e31c868d062d 0x5cc0e1ccf311f6 0x3a4193805502ca)) (q (w 0x16320b2c90102be 0x7dc27389e10842 0xcb43d889fd1376 0x1a344c181c105fe) (w 0x274c3f78cf30696 0x5ce0988b8504aa 0x5cc58b86210151 0x154480815f180a))))) (q (q (q (q (w 0x2140d7804d064e 0x33a40838c1302ca 0x15544f841738362 0x2a447581b907b2) (w 0x164026805b0262 0x304c0b28085035e 0xc040d88ce9020e 0x13648081730f56)) (q (w 0xc0402689d3162d 0x15409881730f56 0x5940428327035e 0x33a44808c13020e) (w 0x99c48a404d8362 0x13c454441658306 0xafc5bd87eb0852 0x32ec0758107006a))) (q (q (w 0x208c1a2832700aa 0x25b448a417390aa 0x3a40b981c18306 0x59448d8e6082e7) (w 0x57c0748173011a 0x1c2c3f54173809a 0x41c01a82bf16f6 0x2340b28cbb01d6)) (q (w 0x208c193805501d2 0x1340b9815f10aa 0x17c01c822e806b 0x32ec0428063020e) (w 0xecc0e0816582aa 0x3a40d88173006a 0xd61a4804d02be 0x10ac21483170fb9)))) (q (q (q (w 0x33cc346863908c2 0x5ce193805501d2 0x7060838b791371 0x5ca117cb7913a1) (w 0x5ce01a815f0382 0x5cc65d8107045d 0xd601a804d02be 0xe3410e88a90e65)) (q (w 0x99c09889170292 0x3a40d88cbb035e 0x19c1c64149811a 0x57c0a481c10d06) (w 0x5ce0aa846a8293 0x7040b9832f0039 0x8ba0e0c1b1020e 0x54c2f1422f82be))) (q (q (w 0xf8c10e8590848b 0x1a3c4f583bb0e66 0x1f9c0ef81db0fba 0x57c07481b1048a) (w 0xa1e0378cbb0292 0x95418189090e65 0x76c3ee89130aa6 0x61c679429383be)) (q (w 0x208440b882a830f 0x106c59e8187103e 0x36473680c3019e 0x13041ee829302a6) (w 0xa1c24d8ca7003a 0xc9c02a80e9045e 0xd40a481c11976 0x30e026806f02be)))))) (q (q (q (q (q (w 0x6c43ee824515e1 0xd431080c2819f 0x11840c384348187 0x6620c3c32700aa) (w 0xf0c2ae419982be 0x12842fe8a47102e 0xa7c36c824b096a 0xb740fc8cf30d1a)) (q (w 0x4b448686e50576 0x78c1b083810836 0x2c5423081b903ce 0x73c3478b790332) (w 0x6c40c387e703be 0xc9c02a815f01d2 0x712096ccbb0292 0x2bc406782670132))) (q (q (w 0x3a40d8812d0fba 0xd40a481c11976 0x33e061804d02be 0x6640a9885f0389) (w 0x33c00e84c3065e 0x6c40a481c10186 0x30e01a804d02be 0x3a465d81c31229)) (q (w 0x30c411832700aa 0x2dec00e40cf809a 0x4b4146838c825b 0x6b42068173057e) (w 0x33c07581070306 0x15401a80c31046 0x1340af81b1064e 0x30e0aa88e8806b)))) (q (q (q (w 0x15442bd803701f9 0x6c4061800f1586 0xde064810701d2 0x3a40d881530129) (w 0x32408380e9001e 0x201c0908afa812b 0x28bc232836107f6 0xdc00e80950012)) (q (w 0xde064810701d2 0xa4411c856b0641 0x6bc025818b031e 0x57c01b80c9020e) (w 0x6c401a809502aa 0x1b143fb40cf809a 0x100c03a876512de 0x12c02b80cf07c6))) (q (q (w 0x41c0d88155035e 0x13401b80950192 0x6e2067c03502be 0x62c07080cf099e) (w 0x2540aa81af0096 0xdc06481070362 0x12e0af804d006a 0x11841ad84110371)) (q (w 0x41c07481b1162a 0xf841ed8578812b 0x30c04a800f048a 0x32408380370096) (w 0x3a40d8804d006a 0x11340dc403582be 0x12e1818740806f 0x11fa026ce4d13a5))))) (q (q (q (q (w 0x1b044a587271362 0x26c204acc6d0726 0x28e41a08741073e 0xc0c04a8c9100ba) (w 0x319421c84030be2 0xdb41a88c3502be 0x254c086837d01d2 0x273a04ac41b006a)) (q (w 0x32c42f40c392e2 0x30c02e40c9838a 0xc7418d800a8187 0xe4c360894b15c6) (w 0x18c0618c9118da 0xeb41fd80c9092e 0x6c420d8b9b012a 0x319447085010806))) (q (q (w 0xdb41a88c3502be 0x254c086837d01d2 0x254c0868461006a 0xd41944095806a) (w 0x2c2c1944095812a 0x25604a803512a6 0x10a4061c5b70b31 0xd420988e08193)) (q (w 0x2640c54095812a 0x12cc06c81c50196 0x121424d838b07fa 0x1f1c20d81471702) (w 0xca4086804f08c2 0x25447080e90362 0x57c63284390a02 0xd044b786df006a)))) (q (q (q (w 0x26601a8953006a 0x2d4a067c03512a5 0x2542bc40fd8b3e 0x1cfc1d680fd0ab2) (w 0xd421c83410426 0x48631886b481fb 0x13a41c98ad70a85 0x25c44b8a331922)) (q (w 0x21243868c6509ea 0x57c07e8c35054e 0x3f604c8095006a 0x11941b683810159) (w 0x18c04a81b1025b 0x26406788a1092e 0x238407e850101d2 0x4740564149806a))) (q (q (w 0xf8a0c1c063023b 0xe4c64881b90ac6 0x319420d8429090a 0xcc544896f0dbe) (w 0x13140988175014a 0x18c0a481830316 0x6c44708c35092e 0xd4280809501d2)) (q (w 0x3f4450815f003a 0x2a04cc099019e 0x21c5d880311ba2 0x238428089530362) (w 0x21c4508496810f 0x254c074801d159e 0x2dcc16b800c814b 0x40406c8ac30252))))))) (q (q (q (q (q (q (w 0xd3c2e28da8819f 0x33c24b808700ce 0x238428080e91b4a 0x152043c1b112a6) (w 0x3ac08682bb16f6 0x7141bf8a2f0bda 0x3fc52080330f1e 0x140407480a5010e)) (q (w 0x21e0d8895311c2 0xaec4bf8a830bd9 0x3ac086805516f6 0x28fa052c0e9145e) (w 0x3645618461121a 0x238428080a50202 0x32c6ea40a592a6 0x36456184610372))) (q (q (w 0x12cc66340cf8202 0x2f2406780fd892e 0x238428080e9014a 0x6c421c808712a6) (w 0x57c01a80950132 0x14040d880fc814b 0x5d405440fd91c2 0x5d603185070293)) (q (w 0x5d409681b10305 0x228424b80fd00c6 0x57c0748087014a 0x254c21c88e10a02) (w 0x26401a81b1012a 0x8cc40b869a810f 0x32c0c4828b001a 0x118409480310836)))) (q (q (q (w 0x36408081b1038a 0xd461a815f18ca 0x1bc1ee83d1114a 0x126c0438ac30372) (w 0x4040d8890d019e 0x140401a88e101b2 0x1d041a04099806a 0x1d041cd8340814b)) (q (w 0xeb424d84390606 0x229400e887b07f6 0xd4280808702be 0x6c40a4818a8197) (w 0x125c031815f012a 0x238428080e90132 0x472067c0cb006a 0x125c03180950362))) (q (q (w 0x33c47080e90132 0x2b207ec0350a02 0x32b405440ad8062 0x6e4056800b0472) (w 0x6c407e846506c2 0x125c0318087012a 0x32c47080e90132 0x140406780e101be)) (q (w 0x5245c94087806a 0x125c03180cb010e 0x3a40d8850111c2 0x26404a803502be) (w 0x379a01ac03512a6 0x125c019853700ae 0x23c3a5886d07ea 0x3a40d881610862))))) (q (q (q (q (w 0xd4470850112a6 0x56406c88ac810f 0xd407484970e8e 0x119a04ac50112a6) (w 0xc44070800b0062 0x745c989b3062a 0x3a40d8805f0966 0x574004808712a6)) (q (w 0x140404a8063006a 0xc440c4405f91c2 0xc44c2409981be 0x18c04c82250016) (w 0x140404a815d11c2 0x32e0d8803512a6 0x6e2067c0310145 0x7407081b706b6))) (q (q (w 0xc540c7818900d2 0x17c02b80cf0016 0x57403180990196 0xd40d88087012a) (w 0x15e470850112a6 0xc8c02fc27305f5 0x125c0ae822500d3 0x7b4036831518f2)) (q (w 0x254c01a80e90362 0x21e02b88e10a02 0x6c401a809900d1 0x254c01885c280d3) (w 0x140447080870016 0x126c05240958362 0xc40d889b3025e 0x2b2052c8e112a6)))) (q (q (q (w 0x29407081b906fa 0xbf418c8095075a 0x24043800b00d2 0x57404c88e100ae) (w 0x6c401a89530a02 0x29407081b90512 0xbf418c83ad012a 0x2402b88e100d2)) (q (w 0x14040ae80990016 0x21c0d8803512a6 0x2640058031130a 0x254c01a81b102ba) (w 0x15e04388e10a02 0x2640068031024d 0x125c0ac810101b2 0xd407481b100ae))) (q (q (w 0x21c470850112a6 0x3413187d080af 0x36448680310372 0x125c0e281590202) (w 0x21c02b806300de 0x6c44a9850111c2 0xd4192803501d2 0x26e45bd80c4801b)) (q (w 0x3ac65a86ad057e 0x84c35088848063 0x17b46738d2880af 0x14e2034c2bb1be6) (w 0x1ccc17f8aff043a 0xabc53089131382 0x76c0ef800d00d2 0x84c350868f039e)))))) (q (q (q (q (q (w 0x1a60f281e303ce 0x4c40ab87e712ea 0xf4c2b94087801a 0x18841ae857b0cba) (w 0x1a43f38461084e 0x21c0d780750782 0x71c006868f0062 0x1b440ef87dd0fb2)) (q (w 0x32d2018c327039e 0x1192034c0eb1262 0xaec6f985ed1aaa 0x133426e838c810f) (w 0x29844fe82fd1226 0x1bf40348087055e 0x33cc1a586a10d1a 0x78c0f281f90426))) (q (q (w 0xc413f86e503ce 0x1f6448a87dd03be 0xc61928327001a 0x2240e389f31759) (w 0x18a2003c0070226 0x214c441867703d2 0x754157830305c2 0x2aa034c2530496)) (q (w 0x136c003802f0c42 0x741248069153e 0x55c00689fd053e 0x2240e38113035e) (w 0x1aea003c26d03f2 0xbe1a586fd03f2 0xbc27d832b1265 0x306400381310022)))) (q (q (q (w 0x2240e38113035e 0x111447740078062 0x160c5898c25080e 0x128435184f71822) (w 0x212449b89750606 0x26a017c2130d42 0x15c3c0802d173a 0x1f5c407802f1036)) (q (w 0x1c405880d1012 0x4c460c8327001a 0x71c08981af02ae 0x27ba003c0310112) (w 0x14e4582888d003a 0x221c0178b85043a 0x2d9c434884b10b6 0x6bc0988157001a))) (q (q (w 0x44c0448c19038e 0x24cc17e841e80d3 0x1162043c011003a 0x1fbc27a8219187a) (w 0x216c017888d010e 0x34434884b10e6 0x55c00380691692 0x30640e381af0262)) (q (w 0xc9401881130112 0x1a45b3881280d3 0x1e0188007064e 0x71c214817f0371) (w 0x1a61b180210112 0xd440348c0b1191 0x2d9c41481f908ca 0x1a619388050226))))) (q (q (q (q (w 0x2d8422c83d50769 0x119427a83510042 0x2d9c41481f900d2 0x6bc0ab8007100a) (w 0xc404481131832 0x1e1928327038e 0x6e403783dd0315 0x18841ae857b0cba)) (q (w 0x71c230842b0182 0x1e003810f02a6 0x30fc2f682110c05 0x265408140218146) (w 0x20343c088191836 0x41c2238325001a 0xc60038cbb064e 0x3424d8b7b1c91))) (q (q (w 0xc9c083844701d6 0xc9401880071976 0x298c22881728063 0x10c40324069838e) (w 0x8c034844d0062 0x1c65d81070012 0x2b941fa808e8063 0x24193873902ca)) (q (w 0x21403180a902aa 0x258c0814065838e 0x3ac006849b07f6 0x1c65d8107088e) (w 0xc82034c325064e 0xe604281c70072 0xe44e78ae502c9 0x124c0c7845701c6)))) (q (q (q (w 0x2a24032806914c6 0x100c20b86210826 0xc940e380310152 0x41c0318155010a) (w 0x71c01080071976 0x18c0428003064e 0x860038cbb020e 0xc602d848d0771)) (q (w 0xe632f8b5b0161 0x2722032c10b1429 0x84c3738a251162 0x21646d888c680d3) (w 0xaec1a886fe810b 0x3ac01182a308ba 0x2261a2860e810f 0x25649783e70dad))) (q (q (w 0x224a04cc2fd07bd 0x126c2ce859f0c12 0x27f428684ea8137 0x12ac24f830f1656) (w 0x18c435e86b30dee 0x23cc15040a383c2 0x17744bd80a3049a 0x1cd443b87f50136)) (q (w 0x1a34424899f0426 0xbf4234846d19e6 0x100c50885dc8137 0x2c1c01b84608147) (w 0x181c44386090ad6 0xa8c2c080eb0a26 0x33cc34684ef11ce 0x174c2ce834b0dfa)))))))) (q (q (q (q (q (q (q (w 0x221a01bc59f1126 0x101442681f9114a 0x28c2e98037024a 0xabc17e809b1166) (w 0x84c39a88770fea 0x26e0a0865e806f 0x5600a80170a95 0x5e02280470c19)) (q (w 0x2d3a051c8ff03c1 0x186c3a940a58606 0x2c64698a50815b 0x2972060c4f1172d) (w 0x18b433740cb885a 0x37e4578854819f 0x1c0a070c2d71bc9 0x74412340e38c3e))) (q (q (w 0xc0c4ef40e983a6 0x13840198dcc81fb 0x40e0e5849b07ea 0x97a07ec0fd0fa9) (w 0x18a2087c27b05c6 0xfa4241411391b2 0x14040bd411d9166 0x6f2093c94f032a)) (q (w 0x5e465741298592 0x4b6416831b063a 0x138c234807f02e1 0x20bc53889c9010a) (w 0x22c441287db113a 0x37c0a381411966 0x25bc31b83350c4a 0x201453889c8825f)))) (q (q (q (w 0x18944588825105e 0x24b4168414992de 0x21fc40c88910f4a 0x54e4b78637066a) (w 0x1c5c27c88ab10ed 0x20345d1887082ab 0x237c00d894882af 0x31445ac839304ee)) (q (w 0x165c2ac856d1056 0x20941f285791ad6 0x57e23486b482bb 0x128427b8b131a5e) (w 0x944201815d1c06 0x209441788b114e2 0x28b426a80df0282 0x18dc1f2819502f6))) (q (q (w 0x3a44b786250d8a 0x3467986790106 0xbfc1e481fe82bb 0x18a433685270b42) (w 0x187c31187090d6a 0x249a0b2c0190c5e 0x1ac4316839d0036 0x5c612382e71ac6)) (q (w 0x50c09f81651342 0x29c41e0817b145a 0x2154632882110c2 0x20c074815d10ae) (w 0x18dc36286250cf2 0x21244b78cf3133e 0x5ce1f28509032a 0x208a0bac4d31131))))) (q (q (q (q (w 0xb0c30f417f8292 0x203c40a88ed0726 0x60e4b78637066a 0x60c034892d02a9) (w 0x4740a9849d14e2 0xcd469286251162 0x18dc0cf807f0cbe 0x34b43c4411d92de)) (q (w 0x2c0c3fc86a905fa 0x15ac64981b90e2a 0x139c1b085770ab2 0x38542978a6f1646) (w 0x30454f86db10ba 0x1c3a0a9c3e5003a 0x3ac581846506c2 0xb041ef812b05fa))) (q (q (w 0x54c67986a91016 0x65463288611042 0x49c0b9815d10aa 0x54e48f81e0824f) (w 0x1aa45608a7111b2 0x25bc67983030c4a 0x2084430812710c6 0x1f9442b885518ca)) (q (w 0x2a12093c19502ba 0x2cdc31d85dd08e6 0x84c39a87db0f06 0x5ea0aac82f0b3e) (w 0xc0c4f1415d828e 0x2c3a0b9c8191132 0x61e21f81838002 0x7c41fd85cb139d)))) (q (q (q (w 0x1f8442381b50f4e 0x211432f80eb10a2 0x2d5c2d789f71af2 0x6262b08195103e) (w 0x20b43b08d971a25 0x1f6c41781b50f46 0x28920c5c823104a 0x49c0c4818b0d96)) (q (w 0x96412789e48313 0x33cc2d78639155a 0x211c3f0881f109a 0x6260c488a5024e) (w 0x62e42888dd1011 0x16bc3f780f70b59 0x2d5c4268809144a 0x65442387e1103e))) (q (q (w 0x2294093861c8333 0x2e8c42941898312 0x6b640f88511012 0x20bc44e863b1061) (w 0x18240f885ca8363 0x6de58381b587f6 0x7062148a7d09b5 0x3ac2c789cb1069)) (q (w 0x6e20e1c46508ba 0x70c1b08519128a 0x2c1c61781b88387 0x740e086210386) (w 0x213440f8765043a 0x30609381890182 0x1c3c4758361003d 0x4ac17e80eb1606)))))) (q (q (q (q (q (w 0x20246f889af055e 0x49c40f81890182 0x265c42940c1914a 0x22940608127103e) (w 0x30445288428183 0x122c67940c1824e 0x30600680c0824f 0x1e920c4c92d0c51)) (q (w 0x197a034c06908da 0x1a451241c38d96 0x4fc0b2817080d3 0x138c4b786c50286) (w 0x5ec679867901d2 0x1dac0b8ca710782 0x27dc3b487650eea 0x2124373899f0ec2))) (q (q (w 0x11dc28481950426 0x13820e2c0c10a7a 0x25a20e7c405095a 0xb1431881db9276) (w 0xb140f041e5839e 0x89606e89688423 0x29843538625039e 0x3c419b862d0422)) (q (w 0x35422784c881e3 0x28a44168bf10372 0x255c258874081ab 0x184a108c8310f46) (w 0x23640f0855d123e 0x382c1e080d51062 0x208c0bd8a710262 0x20943ed881f105e)))) (q (q (q (w 0x33cc354853d032a 0x309206ac2130dce 0xb2c2d3824f1992 0x135c44c8a6101e2) (w 0x50c09f87b5025a 0x21bc0bd8131026e 0xa5443f87fd10a2 0x84c39f8cf30d52)) (q (w 0x198a117c849133e 0x4c40cf82338482 0x182c22782fd0926 0x35e411881b9139e) (w 0x33cc4698a290ac2 0x214c4418170848b 0x15720b8c2130dce 0x1d04125c5f9095a))) (q (q (w 0x5c4181859f11b2 0x33cc33c86a901d2 0x44a0b8c2130e7e 0x211c3f08853126a) (w 0x17e2089c08300fa 0x167c46c8741116e 0x5c4128c8710606 0x19e4354811301d2)) (q (w 0x5c6109873f19e6 0x67c42983030465 0x8bc122817102f6 0x2124469899f01aa) (w 0x11dc28481c519e6 0xca206ac53d0182 0x35606a81c5832a 0x5ec424899f02e1))))) (q (q (q (q (w 0x11b418588ca82e3 0x84c0d882af0e6a 0x20c42cf889d0fb6 0x5ec428422f905e) (w 0x29ac3d9860e8467 0xb6a122c0c109e2 0x91427884310fd6 0x24fa06ac0d50182)) (q (w 0xad439e8a4b1376 0x13c402e802708f6 0x35645280d4848b 0x352131c30317a1) (w 0x2c1c11840d5801a 0x20c45a426789de 0x18e46db874110a6 0x6544b78cf30c6e))) (q (q (w 0x304133895704db 0x26b2133c49b01aa 0x30413383f501aa 0x12f4025887084cf) (w 0x10e41a085010376 0x3040ca849b04ce 0x6e421d86b48097 0x249c00d8d830266)) (q (w 0x2624041838b0782 0x4c43b08a71092a 0x5ec51486c50c4a 0x208c3d182111432) (w 0x20943ed881f105e 0x302099c04b0182 0x2c1c0dc41bb884e 0x3045148a4f0376)))) (q (q (q (w 0x5920ddc0d509de 0x26841e080e90f5a 0x29c409b8143027e 0x38840b8817b0106) (w 0x19e410986e70a12 0x4dc582426799e6 0x2624133886b0f56 0x33cc13686391b6e)) (q (w 0x65409981bb12ae 0x12c06a80c108ee 0x293c58387448267 0x1f720ddc4ef1452) (w 0x1d8417e8b751caa 0x5ec09887411c9e 0x5444d24267905e 0x2dd43ee841b0076))) (q (q (w 0x24843258e4f08c2 0x5dc23b810d04ce 0x260c0bd8823104a 0x29c40aa882f0696) (w 0x2864354862511b2 0x20bc411883119e6 0x5460dd8509103e 0x29820aac0191379)) (q (w 0x3c40aa426783ca 0x4fc04184d71342 0x224444c817b0286 0x21fc3fe885110de) (w 0x3c66798679052a 0x3a400c80cf03fd 0x135c4d08143027e 0x14240b8817b0106))))))) (w 0x33e6798679052a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,87421711687818),(5,98967590600843),(6,33),(7,80274013634694),(10,517972787932028935),(11,58830448975883),(14,121510666289266),(15,1040445876622377142),(16,10671595665),(17,14161666199),(18,9150643533480057020530),(19,129208119517298),(20,13893157015),(23,37782510941178462122278938),(24,1053958324973297819),(26,1523745),(27,4746383463504526401792493467656224),(28,414381195644887066),(30,120408737988662),(37,74961924207277842474360863),(38,65892287042749350055206967),(39,1035928528602734689),(41,14698537099),(42,12214255649),(43,247617327665864947960887115801),(46,129208119640178),(47,465521978768795551508016021619),(48,542281209391555010140188172302),(50,115462613704839),(51,936862535705043083),(52,20106601917395091343323788918999220255),(53,8117504253868195029131),(56,481941788937347086),(57,16980582607),(66,544988887131815968),(67,886458769066763287439075631142),(68,1040451924137681010),(71,120960977158258),(72,1117019163707097185),(73,13892722823),(74,856683826994272049810003722269),(75,139103053266977),(76,1441255792728006688),(77,409845160357314579),(78,11621714496409299034126),(79,68723436617760),(81,30226503031993018907582470),(82,562982392705581081),(86,9334597490184164933664),(88,1950102071508459542),(89,1139525616300965918),(94,2028471242300489109506482273075206),(96,1117019715812147231),(97,1121513419297931378),(98,1017933924792713330),(99,30790016876566),(100,136903493304434),(101,1121520566727778418),(102,990912326558498963),(103,343043011493313761597783458080721660543007),(104,1139547606466412574),(105,8634058098081557733406),(106,1117021915707818015),(107,386577386038335467288713041531779894452250),(109,53332421509149),(110,16617317561419300461217300369379508230),(111,981886979790856219),(112,9187293788211378331798),(113,1625818158386462726),(114,1139531115805270173),(115,123617277286604794686095392),(116,20267163662),(120,5111781309109467825689938811420703),(125,555387015516306246437576397800479463194630),(126,76171477040524195503800350),(127,1035949424961503432),(129,7139955416177233717981496956690464),(130,85214298890254),(135,4206132396422405898246),(136,1040451924338860179),(137,6490995057212478455270882060492815),(138,270248416054075421),(141,6715331001493094449206),(142,33070332911130015918315105878572698774638919147546),(143,7342159966391041777686),(144,3689727158896883564578),(145,8486213926214093299735),(146,2454429083796748003944180461355040),(147,34458075478080090248921120),(148,1441218405171699737),(149,2176968032515577339926),(150,9335169523212740698232),(151,5030577379784508327732860185468955),(153,614088082552527674853455822879),(157,16979959863),(164,337591016228111690787915248042127814549527),(165,139103993135292),(166,9298280536463107375284),(168,22655884880274688562253690730507505681382789873695),(169,37782621648672199597785122),(171,96723363547905142668353568),(174,409871000759697439),(175,123314898163171308555829320),(178,11053888564015691425077620468964590510436822171658),(179,123314123386406114666217497),(180,75262495293066586417733690),(182,66499000698567076326113426),(183,1292566082363932698),(185,777502516148259315945191202842),(186,5111781274651687378437933902323726),(188,139103993389225),(189,43432857034778),(190,9335169523759611019379),(191,41209840848156351547838317052777717783),(192,76171477274750968814780530),(193,34457485285838776661262342),(194,503678055741790088286143465109240276279323),(195,34457817327232103433191430),(196,30225174866419711819833354),(197,792358098851377520965021450272),(201,15839387793),(203,2515303549404408924402198767779874),(204,38884340952089903297910337349481660447),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,15772434637),(210,126456051793959),(211,9298276019114752237646),(212,113812943519879),(213,127007821758663),(214,792357796619792001923417751584),(216,76171477058551791911370810),(217,50033080918045),(218,76473708576509145342197875),(219,626472621802632205042017550451),(220,14228750536),(221,626472621913335205078758965363),(222,1441184320109912089),(223,941365585442832528),(224,139102516600946),(225,1040445315523797018),(226,12483739679),(228,7637668203529170501777),(230,11437499269896189689875),(231,12987070831176561827872),(236,91819019944070),(237,8276094665860160089348510792810521),(238,98416089710726),(239,124804368777350),(240,222108060123170),(241,92918531571846),(242,7139717695721933848829895180025881),(243,99515601338502),(244,1751943688038268943),(245,16980582478),(247,65893320177534707198853134),(248,139101644169373),(249,194621209362531),(256,1040432130579177617),(257,127558852468871),(258,100066833784966),(259,126455112851590),(260,1035944476555141254),(261,12765628834750780792858),(262,113812742217870),(263,1040418382992457758),(264,76169189527145128001282106),(265,413),(266,1139539913911894204),(267,13893181579),(273,1342130966965346314),(274,305334000461830279838701697040744620281898039123197958),(276,409845160357371918),(278,129206509478074),(279,5111781294601472240344182940975136),(280,139103053766856),(281,9150512868056021327898),(282,130304208887976),(283,623988277582909994478114914452),(286,115462613950599),(290,1058472920723415154),(293,7707625169460216021636847933751330),(296,63144820794815026546570070859637342240),(301,11289668611578937106450),(302,4206308038458818846738),(303,34456525915544701768908806),(304,963141228878298764383592112151),(305,14020088512500852293691),(306,563012631691485213),(307,58492522495124703488162775334985662489),(308,129206508986507),(309,1053956124540297330),(311,837769598330101906),(312,1058462474557808840),(314,837768498751094899),(319,1040455772629549190),(320,321),(321,517972786523103285),(340,139104932823154),(342,136904970133618),(343,4026990624),(345,1017933924523991154),(347,1058466322915647630),(353,409868250168680467),(357,9150125523854927757336),(358,55315034689386229911437448),(359,1121523313090666610),(361,1139547608815222862),(364,1121523315103858841),(370,120408805367922),(372,1414163272303001611),(378,9335156003616356540603),(391,37480390031619712922959900),(399,11806753962473153822752),(408,1058472916696588402),(409,175925887434784),(410,10551947481160811274251),(412,1139547609553813618),(413,14697775127),(416,136350046027809),(419,138555176853619),(421,420),(422,139102919499930),(423,136903426433228),(427,1468216364308684806),(428,1468229558448218118),(430,15839428753),(431,9335038901779036323954),(434,127008425853042),(435,114859759901061978576609312),(436,1058470171944542378),(439,9297870667658014490654),(441,16926990841650492131721238),(444,1121523863047790743),(449,139102919172151),(450,128657693171867),(451,563013731606028348),(452,13356510121307381817403),(456,127243907139973097386860582),(458,2028466290842674116885172300431366),(459,13355924648407215857675),(461,1135044010798981235),(463,43985767284767),(468,247617327665864944112596418585),(471,9335174027361318961352),(479,1630361895557537869),(480,436892599731879950),(482,1121508470824583282),(483,16711999602),(486,8356662278288005361759417547350045),(491,1135043460169924701),(495,1441218405239021600),(502,94912114339021036592758839),(503,1504246261309063182),(504,1504246261309030414),(505,1504245711217672206),(506,121510733349021),(507,960735166479676756437978365986),(508,14832795848),(522,10551803346181526118429),(524,986403231184846962),(526,3858418221483236265264885407569734608315736090),(529,1522266157712302098),(530,916183833466578105988018880562),(532,14295916658),(535,117112149532786),(536,14698569842),(538,14161174642),(539,990912325082046578),(545,34346637818018698561523198647993162966984290287622),(547,136351656902713),(548,1000370411501929863999379488800),(549,856725235101792191927217176635),(554,264946977058585738679398121486),(556,1058470170803519626),(561,63779392602162),(567,1040453024655581298),(570,36271464338120168576712728),(573,124259512238194),(574,9150296677684942733342),(576,98968060395688),(577,1558296054712582170),(578,1558295504352788506),(579,121510733373590),(580,13893034119),(581,1072090532096617398152890499104),(595,4612167953620597448730),(597,15052993577442286829597),(599,1445724207648178236),(607,1139531116342493384),(611,1585320401323098144),(612,1139531116342476954),(616,1135044009523519612),(618,10551947470165694996494),(619,43432857034774),(621,139102516559986),(622,16980222140),(623,124258908258418),(624,1585320401323032608),(625,17594266599438),(626,16926990841650492131688462),(629,194620672491619),(630,194621209395299),(631,15705333875),(632,129208120270962),(633,15705358563),(634,15436898419),(635,563003285842886688),(641,120960977133715),(642,1139531116543623282),(645,16980476092),(656,86446239720617418101612566),(659,197919140266056),(660,197920146923592),(665,199018785882147),(667,120410550640754),(677,517972787932479526),(678,8744815151213861757070),(679,1058456975187476648),(680,14228791503),(686,490950638600355874),(687,18136064266755552825303066),(691,113652235457531251960594505),(692,98967590625448),(695,9187514477789003972758),(696,950328247362216010),(698,9150566931048664883227),(702,136905036996753),(703,94909974516707936260407322),(705,37783175028475312430604314),(706,109412029908191688335450154),(711,134705409843314),(713,9187537010630480781426),(714,134155586912370),(716,134154512908402),(717,12987642854854053462048),(724,1053963273782313099),(727,409860003831472142),(729,1288144944296615962),(730,139104933027954),(731,136905641074802),(732,1121525514999603314),(733,139104664330354),(734,76171514159220371703857267),(735,139102449696968),(739,517973337956999210),(740,930967483791859861755208859682),(741,1117027409843110003),(742,1135041810433212531),(743,1135043461982617780),(746,139102114128072),(749,8634112174819372351602),(750,1693419988130267192),(751,1693419988130136120),(752,12986944727638216384544),(755,136904768413849),(757,9335038906177552965786),(759,950359037580492934),(762,1139545411470205136),(763,1711436585663037532),(764,1711436585663037500),(765,1711436585662906428),(767,1121530463137849554),(768,127008761307318),(769,1121523862779265176),(774,58830449360938),(775,1040451924674576498),(776,74962034874184199735730190),(777,563016481593196636),(778,563013732344275036),(779,9298280538115193053298),(783,1751918947952836614),(784,14228791441),(785,1769933346462318598),(786,3514721),(787,1414162721943052317),(788,213311967100962),(789,34458075482583139919085586),(790,1823976541990764550),(791,1841990940500246534),(792,224856839192610),(793,3449143),(794,1396146674501599247),(795,3514655),(796,3547451),(797,563016481593032760),(798,76170370343981555338436634),(799,42041298039091981039655947453574930446),(800,3186967),(802,3186971),(803,1035948325114331336),(804,3318043),(806,120410617782426),(807,8670956116774760177821),(808,3514653),(809,819742553489719320),(810,3383583),(812,34458075469069042502090775),(814,15638012054),(815,17594266632214),(816,216060746170402),(817,32989308600346),(818,503677388511116232133760281814015020556322),(819,3187043),(820,3186987),(821,4612231007314720849945),(824,1787984033285242952),(825,1819512527466618890),(826,3383599),(827,56628540162062),(828,3547439),(829,3186995),(832,3350835),(833,116562259992721),(835,63140865348599776672078855759836143650),(837,1292563332980850710),(838,3547447),(839,927821796849270862),(840,3383611),(841,3416379),(842,517972787999858726),(843,3800479667736824397834),(844,921139219441970303187357696050),(846,37480390031619712855851036),(847,1035948325114331290),(849,563003285842821152),(850,511804786593000569366264273575100138446882),(852,3547457),(853,3285329),(854,247617327665864945761863802902),(855,1139547607003398258),(857,1824012830304206920),(858,1837523629186318408),(859,1472695771055865862),(862,3318099),(863,136904970133677),(865,3481935),(866,3514703),(870,3187027),(874,13892722797),(877,139102986281117),(878,5534437603311664840718),(879,3514715),(880,32342344752912628957028366),(881,711649014735487006),(882,1035908187906162790),(884,75264155229776005848072224),(885,30790016974870),(886,96723215992000490632904736),(887,792357796619918102712984354848),(889,1058460275534192779),(892,120960977576090),(893,1062978720179241074),(894,3449191),(895,13208990254245236752422),(896,127008761307302),(902,3416427),(903,1139527267380592797),(904,3481963),(905,2028387053913787259697558139781126),(908,9150296712870456139806),(911,1116972981198831736),(912,139104060407989),(913,3689583020615439302662),(914,139104932913321),(915,104576031409769848825667615),(916,16711491737),(917,2028389531003455741867140741021714),(919,1139538263302324423),(921,1053922586415644778),(923,1855597403806826521),(926,98416425255046),(928,563016481593065532),(929,50031738830877),(931,842271545871089778),(932,123624471534807939987816480),(933,120410080493682),(934,23878351220444054044270614),(935,424),(936,1135044010866016371),(937,53332488683552),(938,9187537015030339461234),(939,14698143891),(942,9298276030116244635762),(945,1139531115939840200),(950,819742001720664094),(953,1058466322848104590),(959,9187518995683692052594),(962,127558852591799),(970,136904701550706),(975,1121523312889266344),(978,16617317566374689056132723329823137815),(985,139103389261938),(989,1441184320109936669),(992,1058466322848104562),(997,990912328639283339),(1004,819735405792378934),(1006,837749804301860922),(1007,1810637),(1009,1053962173800898758),(1011,981864992377716826),(1014,36573880323514957748928546),(1015,517946396431958042),(1017,1441184320109928477),(1020,1139527814250438770),(1021,9298276025712023183453),(1023,124259646742642),(1025,1135006073687965820),(1032,1058470171944542394),(1038,544988887400054809),(1043,75264155229776005848064032),(1046,16980467900),(1049,36271648855103250889277464),(1051,127007821758614),(1052,224307419332680),(1053,264949393729511753329133477906),(1054,1139540462795399282),(1055,1396172513092231190),(1056,1396182411850997810),(1060,416),(1063,136904366006386),(1068,53332220182560),(1075,16711999669),(1078,14094114963),(1082,9335169523212405391475),(1084,7018337715373481954044637315301468),(1086,63140865398124028221031242144504447048),(1088,68723436568618),(1092,14698463346),(1095,12282126450),(1098,986399381619105906),(1101,1441184319908610073),(1102,1116994974383554617),(1103,58830449360955),(1104,10268860530),(1105,1720391),(1106,1892559),(1107,63779392733266),(1108,1058459725644046478),(1109,901329760961706433389148102732),(1112,12986944727088460570656),(1113,53332488618016),(1116,36574286156372784414244886),(1117,32989308665882),(1118,544988887132012576),(1119,3357573164031870754841),(1120,124259512262770),(1121,3481959),(1122,11437526324480443850790),(1123,66527433523256),(1126,13960339591),(1127,16980467773),(1128,8634067138824910782578),(1129,3547423),(1130,1549697656571709014030),(1132,1441220608355901472),(1133,1121520564580032626),(1134,11807055747080574656544),(1135,3948053620326769246214),(1136,10604380193),(1137,1139547610090455154),(1138,981898531575742554),(1139,1396182408629731366),(1142,1747451636638908488),(1144,139104865796269),(1147,37782510797050629058805791),(1148,139103993397456),(1150,127008761307175),(1151,14942272545964605792262),(1153,707150362641645626),(1154,544988887400448032),(1155,15089702383366206349318),(1156,58827899101234),(1157,14697947250),(1159,9298212975317508284491),(1160,134155586986098),(1161,1134987379708313724),(1162,80273610948704),(1164,490950639137423432),(1165,14027448416),(1166,3481903),(1167,14942425704640249831496),(1168,15053106169082507141192),(1169,445884951620042758),(1170,114363102503054),(1171,1504245711217672223),(1172,1139547057784463475),(1173,1823976542863245327),(1174,14351814606019314769930),(1178,14351832620417824284678),(1179,3416445),(1180,7707625169460216035147098670899272),(1182,120407999996018),(1183,128107802738802),(1184,1053962173465305238),(1185,1282438506385870561152142138621458365651607581),(1187,14698070130),(1189,3416411),(1190,139104932921458),(1191,981886983817388059),(1192,307042076919304344603996602374),(1193,10604445729),(1194,263428181326936634102202956220395304184451595774312454),(1195,138550948626493),(1196,1035930179346415677),(1197,1053968764360220768),(1198,8633787858466026315806),(1199,13892837511),(1200,916146359274931756155043266610),(1202,136904701657254),(1203,981870487116439579),(1204,1010265462141132823407404638240),(1207,428),(1208,1103501769634365555),(1209,8486340030308973068315),(1210,436899196801646618),(1211,143617366974359995321851920390),(1212,138553096110173),(1213,37782621648672199597858850),(1214,1040445877024596103),(1216,11585118287070851473434),(1217,3449203),(1221,1035947773277192231),(1222,1062978718434410635),(1223,113813010628743),(1225,11585118260682304167978),(1227,562999985160060959),(1228,1121524962358108274),(1229,1612345298024710199),(1230,9298275992726473170974),(1232,1360145915297710094),(1233,1117021357562339383),(1236,450639494108667310295430193177),(1237,1117021362931564587),(1239,7600896313666168094752),(1240,1135026963468754974),(1242,1441182670641324064),(1243,792374110107909430037184716818),(1245,129207784136843),(1246,16321753051493542756696070),(1248,139103993348266),(1249,1040455772025569414),(1250,15503843478),(1251,111834973357709642949214290),(1252,1349331213576606419231832020547063060069867543),(1254,130307900211400),(1255,139104597401820),(1257,517946946456313882),(1258,355814609279770649),(1259,111830102944390724457275474),(1261,120410080764051),(1262,1612403022720712742),(1263,9150404802557564420126),(1265,11585073225236054728730),(1266,3689583020616311783439),(1267,37783175028475312430604319),(1268,113813212414094),(1269,129207784546474),(1270,9298280538115193716918),(1274,129757875929289),(1275,113260302041103),(1276,1099007517198532722),(1277,945855987910377618),(1278,11437499272096421175334),(1279,986403780672577675),(1280,76171477031510404481728626),(1281,1058466323049865370),(1282,13893181590),(1283,76473708662084137412632691),(1284,114363102093451),(1286,13893189833),(1287,120960977617043),(1289,14698586310),(1293,777501306705948881646967545906),(1295,1032479775976032704315389599826),(1296,126458133069938),(1297,1017933924591100018),(1298,409860003831472150),(1300,1139547059865100403),(1301,9150643486745980616818),(1302,86446239810705903323439126),(1304,7600896314770914394139),(1306,1017928976990388338),(1308,1135044010798899315),(1311,69521278363136448215449715),(1312,126458669998286),(1313,1139547610090717298),(1314,11807033199946923212832),(1315,563003285842837578),(1316,127007620407462),(1317,1058473471284396146),(1319,8634067138824709456076),(1320,1288072926284996630),(1321,1441220603993653277),(1322,7505387856700126030729720984199195),(1323,702614322387607579),(1324,8634062628074497851506),(1325,16711999696),(1327,7018293141067373108565363972071506),(1328,1441220604195176480),(1330,127007687565462),(1331,12765709902292852490266),(1336,12987052816778052313120),(1338,1121530463070601422),(1339,15772287149),(1343,126456052187175),(1345,128108541395150),(1346,472934040799182882),(1348,126457931743432),(1349,10268827783),(1352,1720455),(1354,114363102478471),(1356,115462614106247),(1358,129207382007922),(1359,1139531664151781490),(1361,1058472916629209118),(1363,1040455772629557383),(1364,16712106215),(1365,58827831918618),(1366,11585037213481465954335),(1369,12765561280205473407007),(1371,891425031574011810672575840326),(1372,9298140884735168348190),(1373,1058466319492538482),(1374,8707921672962785788108),(1376,37783396411922744837668895),(1378,136903493369970),(1379,124257364500594),(1381,136903426441389),(1383,136901345615986),(1384,127007687368839),(1386,16711811241),(1387,1704045),(1390,101711335620639),(1391,1139544860908806301),(1397,16711614581),(1401,14094033031),(1402,990912328639144093),(1405,14094164121),(1407,558506282278354978),(1408,96723215838844014482128951),(1409,1139527816330846322),(1410,58827899101210),(1411,15503999177),(1419,14295416946),(1420,15503401095),(1421,571996609321662447126827810930),(1422,1139547609620652146),(1424,708172432675393188987698151455),(1426,109412029908202684592807978),(1427,1378133375638200343),(1428,8043600154838469697559),(1429,111838108835827811588194388),(1430,129207784661197),(1432,1228871),(1433,1630361895557636173),(1434,198468560125986),(1436,14295687315),(1437,127007687516343),(1438,8707921659766699933834),(1439,1135043455740772441),(1440,1058466873409495179),(1443,1504246261309030431),(1444,15503376519),(1445,13490380935),(1446,139103993217225),(1447,32989040082969),(1450,63475173277808086433841299),(1451,8043708259925788049435),(1454,1666466566462398514),(1455,120960977158219),(1456,70730646787462470421659686),(1458,136901546647657),(1459,15503450247),(1461,896339319089276680710371368990),(1463,886435798775119776134854410298),(1464,129207784562893),(1465,136903426154641),(1466,15503646855),(1467,13651113095330338922551),(1470,927841589400092687),(1473,16711999714),(1474,517972784979566618),(1475,990912328572190834),(1479,13208990287230585585702),(1480,16711606441),(1482,1116992773749678110),(1483,1139539913509388494),(1485,6752269527285920612497),(1489,11806479223651947700256),(1491,130306826453197),(1494,6383294111765278867592),(1497,792356586586802898517040226336),(1500,136903493353653),(1503,113260301647887),(1505,1121523866068074649),(1507,13651153627726985224245),(1508,119860660609139),(1512,14020088512500852293692),(1513,9298140911124588765262),(1514,139103993397329),(1524,16711811273),(1527,129207784399021),(1528,16980467913),(1530,13208805619307515797602),(1533,136904701190297),(1535,1121530463137489065),(1536,936862535436583047),(1539,139104932528309),(1540,66498484090639526938230929),(1548,13892763783),(1549,74960116147105199498666038),(1551,1116979579207491614),(1552,8043600130098720235574),(1554,14020966716625668972576),(1557,200119438647377),(1559,16980222097),(1560,819754099772031030),(1561,127558852591715),(1564,15772287181),(1565,1139505274328907806),(1567,128103306305670),(1568,7637771781922016583734),(1571,777502516148493557006649753720),(1573,10551947455322220896270),(1574,14698111123),(1576,837768498281513018),(1577,810742502202261534),(1578,100615447625752),(1587,981886983817895994),(1588,16980467944),(1589,896306371839117322563598729258),(1591,9150638968851158327395),(1595,8634112154473641828406),(1598,1058466873409249419),(1602,16712040679),(1606,1139544860908757149),(1609,1630362445917470779),(1610,9298140884736309698590),(1611,136905037045961),(1612,120406858768467),(1614,1466515),(1616,927827290380279867),(1618,138554169983081),(1623,1116991675178483832),(1625,8043618185727237677083),(1630,9150404784419448447030),(1634,1058466323049701515),(1637,11437499272096421175318),(1638,1121521114201645228),(1639,1058448728380383377),(1641,213313578180684),(1644,1053941280395296874),(1646,927840490828922958),(1647,1035941176207327271),(1648,16711614633),(1651,1121523315976356008),(1653,981897975645864011),(1655,8634112156672665083962),(1656,1053944579600334891),(1657,432),(1659,224308425990216),(1661,1135033560404377661),(1662,69521278119894782356971552),(1664,136905573941454),(1665,8486186851288941322263),(1668,1035926881885814886),(1669,1117019163639873575),(1670,15570952337),(1674,129206173671594),(1676,13651540942794041221170),(1684,1049465170840174726),(1687,1842040973782655010),(1690,9187537008981078949918),(1694,1058466322915647623),(1695,9335119975369697542350),(1696,1522279352187379730),(1699,129207314784426),(1704,136905037242449),(1705,13282196222757032304719),(1706,1612416773058781222),(1707,13283268087715086483494),(1708,767614100285683726121861111835),(1709,1139539913509150906),(1712,61479310120983581885907998329176211490),(1713,8195009592078595304595242908794914),(1717,16980467920),(1720,1414189110893436978),(1722,139104060121269),(1724,129757875871889),(1727,200119438647371),(1729,15503794321),(1730,66497856761726133561598092),(1731,224308694458443),(1733,15054155518791203438630),(1734,886401339703400408729478545442),(1735,10551947481162623221791),(1737,86446239594483646340751392),(1738,1116992773615460380),(1740,539769060099315557196938428422),(1742,9187527987488173162550),(1744,1747451634826797090),(1745,136904701354157),(1746,136903090577553),(1761,16711999672),(1774,8080601732130087682126),(1784,1117005969499996217),(1788,8043185786288417079348),(1793,708177872841491411418101317646),(1794,7018293135022669957784852675117087),(1795,13208386729564038815799),(1797,927843788423381007),(1802,981883686357368922),(1803,9150512885652569923662),(1804,9150422813660022513722),(1808,9298086840441269624910),(1814,9298140900131283918875),(1817,124806851911818),(1820,1135035761441079339),(1822,1058470170803527819),(1827,896339318646771018263444283420),(1828,9150422813659686715424),(1831,14698340499),(1849,1139531116342124698),(1859,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec0aac01909c5 0x18a412c8113126a 0xc0c46c88810cc6 0x1f844268853043a) (w 0x84c35080cf108e 0x12c0dd847701e2 0x4cc0a880d50182 0x33e06080d50096)) (q (w 0x20643da82550c4d 0xc0c48440f1905e 0x20bc40c889904aa 0x35410986a10dde) (w 0x8bc4114133819e 0x13e419f8b2a82a3 0x40b286cf09fe 0xf0400c8143027e))) (q (q (w 0x135c4d0817b01d2 0x84c3738a710106 0x33cc33c834b1306 0x1bbc099815102ae) (w 0x11dc28481bb035a 0x84c350804b0182 0x2462025c0d5019e 0x3402540cf8952)) (q (w 0x1ad423489688097 0x762099c1cf14e2 0x2a9c02987010222 0x12e452804a8223) (w 0x4c41c585851555 0x106c10e84c9097e 0x20c451863e82af 0x5962188b3b0462)))) (q (q (q (w 0x226418189ab024d 0xa54417887f02ca 0xd04060804b10a2 0x29920b8c0d5032a) (w 0x14c21881111c66 0x44602580c102e2 0x4dc180855f0fe5 0x15e20b8c2130d42)) (q (w 0x10c425e8d3f170e 0x296402881028377 0x2c04098874b011e 0x22641818a610abe) (w 0x1b9c35087750376 0x3040b887b50426 0x20bc0ca83410096 0x354088881910de))) (q (q (w 0x12c45604051914a 0x5943d1883112ae 0x207c028804b0182 0x2c437841039046) (w 0x43424d8e19098e 0x240c4a3808f01d6 0x207c23b843115a2 0x208c060804b0206)) (q (w 0x16a40ef875c8163 0x11bc081c8d1086e 0x4462188ad102ca 0xb244a3810d0ef1) (w 0x255c0bd82af026e 0x14402580c102ca 0x328458240518162 0x1444268a310377))))) (q (q (q (q (w 0x14605880d5032a 0x43424d8e17098d 0x84c4a3808f0dce 0x35402881111bba) (w 0x12c060843115a2 0x2efc04e898080a3 0x2760ca87ab026e 0x147c07581f511a9)) (q (w 0x874296836108c2 0x27408183f5177e 0x21ac422816510e2 0x6542188ad100a2) (w 0x2c402580c101aa 0x7740ef847a8097 0x12f421b85a900a3 0x3402540b18862))) (q (q (w 0xd8429b801e8097 0x30607b81a0803f 0x12e452804b0389 0x3a4081c9350c51) (w 0x44c32f4111833e 0x18dc10986a10342 0x3814411411392de 0x21aa0b2c821103e)) (q (w 0x6ea0ffc85d0896 0x106c0ff81bb82f6 0x1484075894f08c2 0x25bc36f81650c6e) (w 0x4430f8716845f 0xcd402788ab0586 0x201467788b10726 0x207c41788231056)))) (q (q (q (w 0x84c37388210fb6 0x2c82136c96f0c6e 0xae2139c96f0c6e 0x182413a82fd15ba) (w 0xac4b880ff191a 0x118404880051696 0x1c9c42240ff88ca 0x118420d80ff10aa)) (q (w 0x28b4075896f0dbe 0x2e5c4b7863704e6 0x47207fc04b09ea 0x202c40688091966) (w 0x1c34117826d01fe 0x2e5c4b788490dbe 0x3fe2f8804b09ea 0x21d208ac3010229))) (q (q (w 0x9b6025822f89ea 0x12544de849b1039 0x5ec0988017016a 0xc00883b709ae) (w 0x20ac4028cef009e 0x1f6c40f882f1046 0x1a940fd844284e7 0x1eb410e89a114e2)) (q (w 0xf0407487b10f6a 0x20c4b981370286 0x1b9c025819502f6 0x33cc33c82130e6a) (w 0x213451881ba84eb 0x9d452b41bb832a 0x9cc0ddc1bb02f6 0x12c07f8a2904da)))))) (q (q (q (q (q (w 0x2244141862884eb 0x6c027861f10fe 0xe2c1db89270006 0x4c40a1813f092a) (w 0x25bc36284d702f6 0xa1e1a589831d0e 0x87427489c70b8d 0x260c143884d1096)) (q (w 0xa1e527841b0696 0xa0c4d081fb0221 0x21ac4328869177e 0x12f4527841b050e) (w 0x25bc31b819504ea 0x9b41398cf30cf2 0x9d602580ff1452 0x15642e382e70e55))) (q (q (w 0x1674304860505fa 0x16342c38259049e 0x6ec25e8a4f0836 0x203c3eb881518ee) (w 0x260c13982751026 0x3fc514826d0696 0xa0446e40ff8096 0x1a2139c82f0377)) (q (w 0x32840e987a90f5a 0x3c44f187ef02e2 0xa544a781650dda 0x25bc36f82130d42) (w 0x1baa0b2ccf30c72 0x22740bf83df0d3a 0x20943ed881f105e 0x84c35082951042)))) (q (q (q (w 0x4720b2c16502ee 0x4764b786df028e 0x1c20bfc1991085 0x47442d885d0106) (w 0x5940bf8d93052a 0x1c344b78637052a 0x1c602581951092 0x18c435984ab0bc1)) (q (w 0x162208ec30903c2 0x59618785a304f6 0x29c40568469023a 0x208c44e8cef07be) (w 0x20943ed881f105e 0x1b9c35082950be2 0x5fe1a589830426 0x7f41cb80f50e45))) (q (q (w 0x239c274812b05fe 0x1e743d68d9507be 0xa5407887af0f62 0xd2c31982130d42) (w 0x5c412a8cf30c72 0x268c274888a81e3 0x182417e82af07be 0x106c2c6858b0b3a)) (q (w 0x260c10986a1149e 0x3c43d341998696 0x9540b88199097a 0x1c340388a2902fe) (w 0x12c07f826d1092 0x24c3b040718be2 0x1e8a078c82f009e 0x1f6c4128c671286))))) (q (q (q (q (w 0x59207fc8211046 0x11a423680ff02ee 0x201444e83df010a 0x209403885f101e2) (w 0x33bc41588230fb6 0x260c4178cf30d52 0x3fe025826d0696 0xe2c0b2ca0d0ec5)) (q (w 0x142c2ac854302ff 0x3c440283df05fa 0x1aa438680ff1452 0x20ac6778cf31092) (w 0x1c4025882f1046 0xb0c4a840ff84da 0x16bc009860d0a86 0x3744194199944a))) (q (q (w 0xd4442c843b0a22 0xff420084030aa2 0x1c340cc838b0732 0x25d403a80130dfa) (w 0x2894274834b1092 0x222c44881470b5e 0x12c43f87fd10c2 0x17541dc898e81bb)) (q (w 0x1d9a0d4c0030352 0x6a403a808b09aa 0x374027896f0c6e 0x9b403885f10096) (w 0xf2c0cc41fd81fe 0xff213ac5431566 0x1c3413a838b1236 0x16bc42486df00ea)))) (q (q (q (w 0x256c42a886b12de 0x144423c89d684eb 0x100c1a88905117a 0x6641c583fd0802) (w 0x25d437e89830e1a 0x7bc03a834b1092 0x202c659881518ee 0x9d406e81fd1026)) (q (w 0x1c42f8804b032a 0x2ab20ccc0ff04da 0x7be679863904aa 0x258427485d30849) (w 0x21401b81ef10b6 0x4ac37e898301d6 0x37416082550696 0x9b403885f10096))) (q (q (w 0x21aa06ec0ff0332 0x66406e80df170a 0x183206ec0ff04da 0x13a40bf88911356) (w 0x28a4025888b1122 0x13c04987708333 0x122402741fd902a 0x117c20d8a5484eb)) (q (w 0x684075827518ee 0x15442f583ff00ea 0x25bc31b8131069a 0x26f2140c34b1306) (w 0x966313812904b2 0x12f430287210b95 0x8842ac82590f42 0x9d463b860d0a86))))))) (q (q (q (q (q (q (w 0x197c0cf80eb0026 0x18dc10986a10502 0x14cc679863912de 0x5fe514817f03fa) (w 0x150c2a382211245 0x3d42ac81650716 0x4ac00c850b006e 0x239c17e82ff015a)) (q (w 0x5fc12a83df0582 0x212435086330e1a 0x28a402582130696 0x9b407f80dd0332) (w 0xe2c44f417f80e2 0x6143d5416582ca 0x21aa0c2c131026e 0x28a40bf895b02ca))) (q (q (w 0x1c413680ff01ba 0x215c31440718096 0x26f206ec147126a 0x4440a1813f1136) (w 0x59627a881081ff 0x13dc53884691271 0x207c2cf84a10d46 0x209441788311042)) (q (w 0x5fe109873f0dce 0x22644288147005d 0x15742fc402f90c2 0x73c18188d90333) (w 0x5743f288630b3e 0x84c39f86e70d42 0x2f4c131885283fb 0x1cfc0bf802f03fa)))) (q (q (q (w 0x363c422402f8426 0x25bc31b88551046 0xbe038802f02ff 0x2d4249825b1a31) (w 0x121c26b817b0262 0x13c001811708b2 0x20120fec4f5052a 0x236434081fd01ce)) (q (w 0x20bc418881f0266 0x1b9c35088250fb6 0x1c41a589830426 0x326423141fd8096) (w 0xb2c2d3824f184a 0x29840bd813103ca 0x21fc3fe889910a2 0x84c39f86e70d42))) (q (q (w 0x20c07f4221852a 0x220c400811302f6 0xa5433c896f0c6e 0x1a84679804f0022) (w 0x33c2fc40ff8426 0x167c0e783030bf6 0x1b9c29e8a7101fe 0x17ea067c2130e7e)) (q (w 0x69c18188d90496 0x88406787e110a6 0x84c39f86a10a7a 0x135c1308628819f) (w 0x298412a82bd1102 0x21fc3fe88991032 0x210207fc2130d42 0x44e446881b04aa))))) (q (q (q (q (w 0x23642fc87d70ab9 0x167c5d181cf0606 0x33c0d680ff0226 0x1cfc37386a103fa) (w 0x1c41a586330426 0xbe025853d005e 0x208c3f4825110dd 0x1a8439f802f019f)) (q (w 0xbe29e80710426 0x226443087fb13cd 0x20bc44c83031022 0x11a4236893881ff) (w 0x1cfc25086a309ee 0x59441041138426 0x2094418859f0226 0x1040c441658a7a))) (q (q (w 0x206c1ef857f05fe 0x20047018a2504ea 0x6544318e2d1106 0x25bc31b82130d42) (w 0x15720d3ccf30c72 0x17e41c384ad0fca 0x167c18188d91582 0x84c39f86a1034e)) (q (w 0x13d407f81651022 0x1cfc067804b0a7a 0x14f403882130d42 0x156c204402f805e) (w 0x247c09986131166 0x19f433f86810d56 0x1fb41df88b2819f 0x6c42ee897b08d2)))) (q (q (q (w 0x96c14a82c107be 0x159c2c480bf019e 0x1bf44c1870d11b2 0x212435486250e6a) (w 0x25bc45382130696 0x20a46778cf30b3e 0x1f6c417882b1062 0x24d466940cf904a)) (q (w 0x104c54a40ff82f6 0xf0c1c580ff10a6 0x38e4649860d0eee 0x13a4400804f0022) (w 0x2124386888d1126 0x7bc369842281ff 0xbfc07a84410c62 0xf7c375858d0b12))) (q (q (w 0x3fc40d82550582 0x13a41a586a91306 0x220c400889319e6 0xbc067888d1132) (w 0x20ea07fc04b00e2 0x4fc12781658d2e 0x21fc58289090286 0xc0c44588910ffa)) (q (w 0x1c401780cf01fe 0xb1c0cc41a78096 0x2b04157873f095a 0x6663fa83030426) (w 0x50c09f81d50e45 0x13f40cc8b051212 0xabc39f82c70bf2 0xc0c02780110426)))))) (q (q (q (q (q (w 0x1f5c2b381208333 0xb1c63b8813101e 0x1bf425684a90582 0xd2c56082af0e6a) (w 0x6642cf83030426 0x33c07f81a70b3e 0x33e0258071005e 0x159c599843f0241)) (q (w 0x1bf4386874111b2 0xc0c45386a10e6a 0x167c109834b1092 0x2194437886910e2) (w 0x256c43588230fd2 0x12c038802f019e 0x15146bf860c805f 0x1c74398869905c2))) (q (q (w 0xd2c4c182ff0c62 0x33e27482af00e3 0x183207fc0430c59 0x8743188c931b0e) (w 0x1ebc3ce87ad09d2 0x105408a41218f62 0xcca08ac96f0c6e 0x1caa0ccc559095e)) (q (w 0x197c45d80b7049e 0x11a4359871a834f 0x1d4c1df83771856 0xed459e41b19166) (w 0x7be617882d0326 0x201402780030ec2 0x84c350856111ba 0x7f6411882f1c5a)))) (q (q (q (w 0x18bc516864301f5 0xa5402780110c46 0x207c097896f0c6e 0x51441787db104a) (w 0x3ee02588210282 0x28d40dc80231281 0xf7c17e84dd1606 0x253c07d80f1100a)) (q (w 0x84c350882f005e 0x7f4716804b09e6 0x1d9a078c8230096 0x32cc027800303de) (w 0x84c350856111ba 0x44417f848a81f7 0x13c008821d0106 0x23b2097c679052a))) (q (q (w 0x66c49684690782 0x32cc160812b015a 0x1f940a18a71025e 0x84c3738cf310ae) (w 0x3ec42e896f0c6e 0x22c3b3412f828e 0x22e430804f0352 0x4ac17f80f701b9)) (q (w 0x51c3f282c107be 0x2d5a095c2130d42 0x65407d812f0116 0x51c430812b1966) (w 0x12c07880df1c5a 0x242c027408b805e 0x3ee46e85da81e3 0x20bc01780f1100a))))) (q (q (q (q (w 0x208c02582130d42 0x15441ff412b9062 0x1ed425e808e825f 0x6a609b81311132) (w 0x3c407dc0fb0079 0x1eaa0f7c2130d42 0x12c0f784311ce6 0x7be09b8131005e)) (q (w 0x13cc4368abb1455 0x1d4c3ae8b3f1216 0x10c4047849b096e 0x7bc3db88710262) (w 0x22c09581a9026e 0x356a045c04b005e 0x15844e7860b0b1e 0x120c0c384848257))) (q (q (w 0x104c1fe838b0586 0x65470580770ec2 0x4c03a86df0fb6 0x197c4b78637033e) (w 0x6a613a8822830f 0x2084045802f030d 0x2462448090830f 0x1f8c0f7c35b0b7d)) (q (w 0x7f627987b30aa2 0x8cc048c09110dd 0x4bc2a881ee8443 0x1fe42d780750466) (w 0x22fc3cb81710f6a 0x2264110881910c2 0x61c045802f0096 0x2cf4001820883df)))) (q (q (q (w 0x15e40dc83cf08ba 0x273c3058b4d0b76 0xe00e85610256 0x1dc17f80b702c9) (w 0x1f840cf8b051556 0x18dc425884d108e 0xc4b7865f02f6 0x28ac10b81b88007)) (q (w 0x8b444784890382 0x1cba001c00303fa 0x137423281b90cba 0x84c35083df05fa) (w 0xbc00181c48257 0x2c5c0dc40038096 0xc0c3416586b6 0x9d431e40038116))) (q (q (w 0x12c04581ef10e2 0x1a443841c18006 0x218c400888310a6 0x1bc01981b880d3) (w 0x1a434180a90156 0x1e643bb8b170396 0x206c0b880f30f6e 0x197c03a80eb0382)) (q (w 0x7bc00188630b5e 0xe0c3808b005e 0xce2dd8c010b7d 0x11ea034c33b0cbd) (w 0x14c218823d03ba 0xcc0ee41879446 0x61a019c4df0b2a 0x16a40ee418789e6)))))))) (q (q (q (q (q (q (q (w 0xbc03441c189be 0x35aa001c0030116 0x20c0ba40698832 0xc43085f110de) (w 0xaba045c02f105e 0x21420bac8190abe 0x51c0ba808b0122 0xc417830310c2)) (q (w 0x44317408b8096 0x1b9c06f804f0266 0x84c0a281410123 0x5d641287db1042) (w 0x1f9442b82130121 0x5d40a38143027e 0x2d5c13a80de8123 0x5ec048c1950122))) (q (q (w 0x5d602580030116 0x9720d4c1a9103d 0x265c05b827910ae 0xa5432f88bb055e) (w 0x5d40d483030122 0xbc04580030096 0x4962e981248123 0x13dc3518113039e)) (q (w 0x209416086e701be 0x32cc5d188210fb6 0x5d629e82130d42 0x10d40808c9d16a9) (w 0x23343b082691456 0x12843518e490806 0x20844a7813101be 0x32cc5d1817516ae)))) (q (q (q (w 0x37e10986a1032a 0x244017808b02f6 0x1a8c41141758006 0x6e41d083fd0806) (w 0x11941ad8821162e 0x1044de41a981d6 0x198c16487d7016e 0xc0c5308ba31176)) (q (w 0x4c0ba81ad0352 0x37c32f819f00ea 0x84c4b786a10c6e 0xbc00185f10122) (w 0x12940c140418116 0xe4c10582c3090a 0x67c00986df00f2 0x1e632f896f0c6e))) (q (q (w 0x5040c4862b0541 0x128401c408b828a 0xf7c045882301bf 0x2084402889d11b2) (w 0x18cc41287db105e 0xc10986a10696 0x2eca045c02f0122 0xc0c5828cb3028e)) (q (w 0x84c35086ef0116 0x24402080030be2 0x20bc07888228083 0x22e025802f0082) (w 0x84c35088d913c9 0x12dc1d881808123 0xaba0bac7b50e3e 0x5d4078878b0592))))) (q (q (q (q (w 0x1d2c047810d022e 0x4c421882e5128e 0x13fc27e85f881e3 0x12c09b80f082eb) (w 0xc0c020802f0be2 0x17ea078c0030116 0x13cc2ce8a9d0936 0xbac124847b0b32)) (q (w 0x4de2188693126e 0x4dc32b833b0339 0x12c04580f10606 0x22e0208003005e) (w 0x207c078c11f1111 0x13cc075838b0f82 0x12c06289470e96 0x4c4045802f0082))) (q (q (w 0x104017833b0cbe 0x42c080871e823f 0x13cc6ca8abb128e 0xf406281711746) (w 0x84c3508303055e 0x47c18182af088e 0xbc00180410116 0xd6c13840038096)) (q (w 0x1062dd89ce805f 0x6e2025c16508c9 0x2904265408b940a 0x24f455d816d1a8e) (w 0xa080c4310012 0x14ac2de4003801a 0xc2958c6914b6 0x17942e086208217)))) (q (q (q (w 0x2840c8411f91f2 0x14840a68131046e 0x3ac14784570cbe 0x28e42308dc31552) (w 0xe6c310896f0c6e 0x42c08f8a5b0006 0x2e0a050c0030a56 0xc050810b89de)) (q (w 0x47e295894c8143 0x28600180a1078d 0x20c209bc7950c41 0x214a0a6c8210d46) (w 0x1fc060415d82ba 0x3061aa892680ff 0xcd445587170c3e 0x18dc362870d1162))) (q (q (w 0xe4c42482c30dce 0x33bc415821312de 0x5963ed8829103e 0x13a43868071034d) (w 0x1f84426816d9092 0xc2e8884b108e 0x2e5c0b2814702f6 0x2a220b2c4f50be2)) (q (w 0x1a8c27183e90ae2 0x10ec008839482e3 0x119436e8a3f06da 0x5c4075819b1512) (w 0x101c20e83470282 0x25bc35186370dbe 0x1f6c418881f0942 0x5760ae8171904a)))))) (q (q (q (q (q (w 0x57418184a10b05 0xc0b28171028e 0x59656b887c82bb 0x1cfc2018405080e) (w 0x128410986a309ee 0x17444128831103e 0xce431e41718672 0x2840ae8171028e)) (q (w 0xf0457f415d8006 0x20c6b88c93049e 0x13a40388cf30c72 0x17444318b9710ba) (w 0x210c42b87e51042 0x34a20b8c85b09ea 0x1e244de85e70022 0x50c09f80eb03ca))) (q (q (w 0x1f9414a817b09ae 0x2984373884310ae 0x5c410986a11042 0x28400188490e1a) (w 0x14d41e2401182ba 0x5c62bc857b0ac6 0x4fe0a1813f0d2d 0x6060b886210ecd)) (q (w 0x33842b741839442 0x7943c4810d0323 0x43642b87e50576 0x7ec4de89070449) (w 0x67c4d080b70286 0x1a8432a8675145a 0x73c0868a6111ee 0x20c10e848b0de2)))) (q (q (q (w 0x215c3f2885b052a 0xce443183031086 0x440c1885d1042 0x5fc0ae80030142) (w 0x43606f88528023 0x440e241438672 0x13dc6a08a468023 0x436783391062)) (q (w 0x18dc161833500fe 0x2014415896f0726 0x31a203fc7db103e 0x28e4249415d8a56) (w 0x2dd4481417f8736 0x60e41886e912ae 0x12c43d182031205 0x14ac23b817f0306))) (q (q (w 0xc0ae88310006 0x17342304183848a 0x42c00141a99552 0x2ffc3cf41838306) (w 0x77616785b5163a 0x440018183078d 0x2d1c1a887848307 0x31a408541ef8d8e)) (q (w 0x100c52d410b8a56 0x20c0cf88d303de 0x42c295817f0262 0x37720f7c0030022) (w 0x82e295817f0406 0x370c43382b10351 0x3882110c4ef12ca 0x7ac42988270416))))) (q (q (q (q (w 0x298415d8dc28417 0x440f7820a844b 0x17b20f7c1830006 0x3544030420b999a) (w 0x2cec1e28083174e 0xd0c04442338862 0x7bc11980028113 0x2b446ee42338022)) (q (w 0x126c7108431011e 0x8cc0ee8853104e 0x44001818303de 0x7be5f482308307) (w 0x16342a1827d15fd 0x125420d838b0b0e 0x20ac67781ef0926 0x1f6c34f86211ad6))) (q (q (w 0x1d842f8834b1306 0x382c0bd83c10262 0xd1c1fc41ef832a 0xd1c0dc42339482) (w 0x8de27a8b2d0d3e 0x249c2d3835512ed 0x106c1c585870b1a 0x33bc00b8493092a)) (q (w 0x2d411982371056 0xa540bd84d70262 0x260c4b786c50fb6 0x7bc41488310696) (w 0x7be00188490e1a 0x482119cd5b1059 0xabc3f9870d05fe 0xaec10986a11092)))) (q (q (q (w 0x12f411885350bda 0xc27a82330be2 0xe2c59889268243 0x1b1409880eb092a) (w 0x4844b7817b09ae 0x5bc0cf412183de 0x4c43ef86f882df 0xd1c32381b902f6)) (q (w 0x440c181210006 0x2684127813e8243 0xc0c4268909027f 0x4c40f58853046e) (w 0x25bc31b881f033e 0x211c4258cf30cf2 0x93c08141ef8006 0xc0c12088810cc6))) (q (q (w 0x7bc03e81eb10a6 0xc3f0881f108e 0x40e0c181210022 0x4864a3893f06f1) (w 0x17dc2ac857d1511 0x126c48581c083df 0x67c32b893703de 0x167441881210262)) (q (w 0x13cc4888a4309be 0x184201876102e2 0x7be0418431111e 0x8de21885b51a01) (w 0x251c1c580eb01e1 0x5c2078c4310932 0xc0c71c423d8806 0x137c12482eb05de))))))) (q (q (q (q (q (q (w 0x10c411b823d09e6 0x4c40cf86570d26 0x20c218806101e2 0x2fa41fa406183de) (w 0x60c030800283df 0x13ca030c0110206 0x45c23d868f0202 0x8dc44789470242)) (q (w 0x8740b8884c8203 0x207c32b869305da 0x4c43b286210b66 0x8dc42983030202) (w 0x10c4510881f032a 0x10c42da8a748203 0x1840808002822f 0x18600881830206))) (q (q (w 0x82a080c10b0005 0x1641d889bb1a2a 0x5fc1018e4f122a 0x3ac0d440598a56) (w 0x7d446a810390ce 0x21ac277821d12ca 0x6540808bbf00b2 0x18441180030022)) (q (w 0x21ac4ad818480b3 0x13d4411823302f6 0x35c2080c34b1306 0x21ac0d38bbf027e) (w 0xc0c32381b9165a 0x6540808871068e 0x13d442288650fd2 0x33cc31c86791046)))) (q (q (q (w 0x2124386801110d2 0x166001806100b2 0x360c31083f511a1 0x21c404e876914b6) (w 0x208c156886b03ba 0x8740b8886a813b 0x195c310869305da 0x3c4098819f0ed2)) (q (w 0x6545df88451442 0x27411b88710606 0x208c001801100b2 0x664642401180c2) (w 0x4600881c480b3 0x77a030c8811119 0x2a4422985030f96 0x27621385ff08c2))) (q (q (w 0x2743a885310371 0x249c1188b5e813b 0x6aa078c35106c2 0x4062308465084e) (w 0x137a085c5b70bd1 0x9ba011c0230e7a 0x48652188e3086a 0x16342c484410845)) (q (w 0x216c06f888c827f 0x135c66f82a482e3 0x50e0a188428307 0x61612783051211) (w 0xd5a0ccc5351399 0x1adc1ab41a786ea 0x237a0d4c0f701ea 0xa9403e8257049a))))) (q (q (q (q (w 0x6ae1a5863309c6 0x5220e2c27904bd 0x20843ed881f00fe 0xa8a03fc4f3018a) (w 0x7e403e82a5038a 0x18b4339403f807e 0x3dc0cd8677008a 0xa4045414981ea)) (q (w 0x682014c1b906b6 0x234c346819d007e 0x22e2cf8112807f 0x283a0cec43310d9) (w 0x228c4cd41c58866 0x1bf4062843109ce 0x14dc4fa41dd8696 0x18342ac838b097e))) (q (q (w 0x10c427384f31926 0x2124386821d018a 0xc1c57585fa8417 0x8c6109873f0962) (w 0x1f344ae899d16ed 0x14d40dc42458f7e 0x15841ae88e08497 0x1a8446e80970082)) (q (w 0xc3e9822f0426 0xc0c00682ae8083 0x1efc5ca80410faa 0x35aa020c003052a) (w 0x158441e80690c42 0x144c2918c6880d3 0x222c685834b0dfa 0x8cc27382950376)))) (q (q (q (w 0x13b44cd4097801a 0x18c44fe83510dee 0x1a3437e82ff07fe 0xd2c1578413011a) (w 0x22340fc877719e6 0xb0441888011106 0x9a40038956845f 0x8bc04f8761055e)) (q (w 0xb0404b80410a7a 0x8be0108760800f 0x84c37380e70265 0x1f6c4128831103e) (w 0x93e010877681cf 0xabc128c9570606 0xb0404b804101ce 0x27c4384007800e))) (q (q (w 0x25c16080071046 0x354c1f84007801a 0x72400d88510a2a 0x2d412080eb1246) (w 0x220415282e90262 0x355c276825513a6 0x368433386610e0a 0xa541578a45057a)) (q (w 0x1a84181887f0ffa 0x33cc31c868d0426 0xd2c37e896f0d8a 0x84c3508b01001a) (w 0x226444583031a16 0x25c003882f10de 0x1e29e82950082 0x17b42f48b5d1505)))))) (q (q (q (q (q (w 0xaa408b801c8083 0x27e14a8328812f 0xa7c020c2bb0081 0x13fc27c858881cf) (w 0x14545b28462822f 0x119423083510836 0x33cc34682a501d6 0x11d212cc34b0dfa)) (q (w 0x1f4389425d8876 0x7e412c425f80ee 0x72609881c884c3 0x27f4131c2bb04b1) (w 0x2dc151426d83f2 0x1d445481b884df 0x11843ee84e30856 0x37c04380930292))) (q (q (w 0x33cc346853d1792 0x7e43ed834b0dfa 0x204441082691052 0x1c27a80731062) (w 0x9c641187bf0ec2 0x7e403b892d07ed 0x22347018863144a 0x1a1a13ec7d51002)) (q (w 0x13dc1c383770b4a 0x53c3e38c951572 0x2d40bb8645125a 0xba40e982a50c52) (w 0x7e415e89d3009a 0x33f453083031102 0x95408b881104fa 0x84c39f86a104e2)))) (q (q (q (w 0x33cc31c868d11a6 0x13d4039834b1306 0x148c3a8404d800e 0x1f741a8842b0a2a) (w 0x257c043846508c2 0xd2c37e8cf30d1a 0x7e40a684030de6 0x1cc41188291022)) (q (w 0x9c6026800709ea 0x33cc346826d1119 0x8c40a7426d84aa 0x12841b3414f90aa) (w 0x9f6109873f0d42 0x53c13e825910d1 0x18a41528645016a 0x274c17481d3047e))) (q (q (w 0xc0c44082bb057a 0x45c408826d14c2 0x1340ca827104aa 0x84c35084f500e6) (w 0x260c67986390d1a 0xa2026c0070696 0x1c026822d158a 0x1a8439f8366809b)) (q (w 0x92c2f642598d22 0x34026410b8216 0xd1c32381b8809b 0x9c613e87c48497) (w 0x1340038b2d0495 0x972140c4f50466 0x2a244ab8a3f169e 0x101c3b083470042))))) (q (q (q (q (w 0x20c40a681cf09ee 0x1744412881f1042 0x53a0a6c2130dce 0xa9405a864904fa) (w 0x86c11f89d303c2 0xc0c15d82bd03a6 0x9b408b8a611102 0x84c350814d04aa)) (q (w 0xd2c4c18cf30d1a 0x104530414d832a 0x534411887104aa 0x84c350809f0502) (w 0x1c026834b1306 0x10600684f50466 0x1e420a6c29503b9 0x20a444680a515f6))) (q (q (w 0xa541948431029a 0x20c411e86a2814b 0x18843bb414d9042 0x2af42b2880315aa) (w 0x25c51085b90346 0x25412787b6829f 0x218c0a784e71336 0x25bc36f8853111a)) (q (w 0x25604b834b0dfa 0x53404a827d0301 0x25c0528a210652 0x1c0268041052a) (w 0x1eac0108768812b 0x2154411887104ca 0x13404b80a5012a 0xa5400380410652)))) (q (q (q (w 0xd740cc857a800f 0x3400340418c42 0x1360b18772800f 0x314a04ac8a5000d) (w 0x18e41f640978636 0x542052c3030d1a 0x1c284829504e6 0x255c12787d4829b)) (q (w 0x1a8446e83df1746 0x1c06a814d0426 0x1eec15e8d60829f 0x14f42f8812d0f6a) (w 0x45c10986a10a12 0x1ff412a834b1306 0x15d46a38100825b 0x2c0410c8021020e))) (q (q (w 0x5cc18188810eea 0x1f4c437812d1132 0x33cc3508639029e 0xa540a682550426) (w 0x4b6006800701aa 0x9c02e83311635 0x354551814d89e2 0x3560968295000e)) (q (w 0x352096cd75180d 0x7620a7c00702ba 0xe6c0bf81c51376 0x14ac4b2851b0056) (w 0x274003814f01aa 0xae00380d5029e 0xe9451c839b091d 0x53c00380d50056))))))))) (q (q (q (q (q (q (q (q (w 0x14ac16c87508057 0x2fec16b879e813b 0x28e423041519b86 0x15c3cc4163820e) (w 0x1f540b188831002 0x21c442988630142 0x53c06a80071062 0x215202bc0950056)) (q (w 0x1e0a050c7c7132e 0xea456a8dc302d2 0x1ba4459830b0806 0x208c410881f0942) (w 0x8920a7c7db104a 0x15c0a782130d42 0xac06a8007012a 0x1afc06a402b801a))) (q (q (w 0x42015c02b000e 0xac29e820f012a 0x1c015814d000e 0x286a003c00d052a) (w 0x18e410986a107be 0xae12a800719e6 0x24240fc832b13f9 0x874030805784aa)) (q (w 0x190407c406184aa 0x239c00c80030c52 0x9543758cf30d1a 0xc3c0fc88c48033) (w 0x2563ed88251052 0x2544fe802114fd 0xabc04f85f1052a 0x5dc679868d0582)))) (q (q (q (w 0x332c07581b6812b 0x1a3404f8095045e 0xb0415782fd19e6 0x171a04ac00709de) (w 0x6c25588df0362 0x2dc12686310a4a 0x33bc3d18b6f16c2 0x239c3ed88251056)) (q (w 0x25640fc89fd0546 0xb041578007052a 0xd2c37e8cf30d1a 0x1e8a06ac8490e1a) (w 0x3e63ed8825023a 0x1eb43ce80b50031 0xc0417f8ccb170a 0x11b445289af01f2))) (q (q (w 0x21401b847108d2 0x1c04a831f01aa 0x189416082af0be2 0x1a3410986a112de) (w 0x3140fe401999e6 0x25600384f3052a 0xe2430540d58032 0x743b887650ece)) (q (w 0x1c14a8021018a 0x1c27980d5013e 0x8bc17e88490e1a 0xb04157809f0032) (w 0xdf46198c9281ab 0x14b46c1857b0ee2 0x354285870f0ab2 0x27c0038b03045e))))) (q (q (q (q (w 0xabc17e88490e1a 0x268206ac0190582 0x9ec314811d83d2 0x3e40ff80b703aa) (w 0x106c15188e709f6 0x28d40fc8391135e 0x13cc4ac809501f6 0x1b7c157834b000e)) (q (w 0x1a3433c896f0c4a 0x2b4236846919e6 0x84c35080d5063e 0x25600c82950582) (w 0xc043d8820b1c8d 0x142c4d7855901f2 0x11a42368095114a 0x6406a831f015a))) (q (q (w 0x1894350870d05fa 0x25bc1098849055e 0x661608007052a 0x1dd204ac2950bb5) (w 0x82c43040d58042 0x15c06a87b50e86 0x20bc04f82951116 0x33cc34689ab1122)) (q (w 0x27a02bc0070032 0x47204fc01901aa 0x24243148253052e 0x35615e8cf30cf2) (w 0x360c0988c2f06bd 0xac5228b0510c2 0x27c3da83010e86 0x26ac10986a100ae)))) (q (q (q (w 0xa5400c882f1122 0xc3a00cc00d000e 0xf941694057849a 0x4841428c06813f) (w 0x2cd429440f991c6 0xabc02b829e81f7 0x363202bccf30d1a 0x199415780570612)) (q (w 0x1f6c2e885f119de 0x260c37e81f9104a 0x1c41480190696 0x1c14a84f301f2) (w 0x1c9467340578032 0x48611b8338823b 0x53608e84ef023d 0x64003829500ae))) (q (q (w 0x44401080d080af 0x1dbc3d782ff0486 0x1eec15781f903ee 0x84c350813b13fa) (w 0x33cc34688d30cf2 0xd2c4c18255022e 0x982088c01900ae 0x242208bc2bb04aa)) (q (w 0x44408b88870656 0x6402b800704aa 0x1c14a84f301f2 0x1c14a814d0032) (w 0x84200cc00d0032 0x644178823045e 0xc377824500c2 0x1a3410986a1052a)))))) (q (q (q (q (q (w 0x641a5898319e6 0xc2c6c64057800e 0x1bf410986a10666 0xaf46c640f98696) (w 0x20a441881f901f2 0x1bf43ed882519de 0x3e600380190696 0x224c44381170149)) (q (w 0x15c2e880f900c2 0x1c00c8cf30d1a 0x18657585f880af 0x314202bc00d00ad) (w 0x1e0c58b8acf16e6 0x3ac03f80f31b4a 0xa54001803f0ec2 0x20a40038cf300ae))) (q (q (w 0x296010895680ff 0x3e641783df0ec2 0xc2c32c41118032 0x1a84199829f0546) (w 0x45e679868d0426 0x167406283871041 0xaec27982950bd2 0x20c441481f9022e)) (q (w 0x44402b87db104a 0x1a84411807f0f7e 0x1fe00380190426 0x1544097835113b9) (w 0x45c195807e818b 0x15c412883103f2 0x1fe3ed88290032 0x6414a800301f9)))) (q (q (q (w 0x15e42ac806081fb 0x252030c10b0816 0x19da04ac00700ae 0x38e444687d504be) (w 0x1c00c88011106 0x1f406e411180fe 0x21743f289a10abe 0x33f413e81f90f8a)) (q (w 0x33cc33c80950142 0x298415e830301fa 0x1c10986a10222 0x2943bb40a180fe) (w 0x28444c80a587be 0x37600c82130d42 0x2e8c5228021188d 0xa5404a80dd0606))) (q (q (w 0x33cc31c82130d42 0x28403f80070032 0x1d0c01087b681bb 0x38e43bb809510c6) (w 0x28403f80070032 0x1cfc18180608143 0x84c3508a610576 0x21ac13e885c80c3)) (q (w 0x211413e88428223 0x44448481d501aa 0x5d4530809500c2 0x15c06e80a10606) (w 0x1c109873f0d42 0x1efa02bc00d00fe 0x3e2030c00301fa 0x18400c82130d42))))) (q (q (q (q (w 0x64128802a80ff 0x292015c07f00c2 0x6410986a11746 0xff41c5860c812b) (w 0x199c209808d03e6 0x291406a8629035a 0x1ff41818a611326 0xac04a887f1132)) (q (w 0x15c284807f043a 0x1a843778cf30c72 0xa5400380190426 0x20e2015c00d00c2) (w 0xf1c02b40619a5e 0x644f684ef0056 0x1c015829500ae 0x77c0ec8964800f))) (q (q (w 0xd1c5dc81b88033 0xd1c59c81b88057 0x1fe21780c280af 0x2044029804d03bd) (w 0x1ef413a87d2809b 0x25600187c7000e 0x46c0d781c70ebd 0x35c26340a1800e)) (q (w 0x1eec251813d01b6 0x25bc31286510602 0x206a052c2130d42 0x22f427b84031ad6) (w 0x2943d080a11836 0x206440787d7100a 0x1c04a804d1016 0x1e02026c007101a)))) (q (q (q (w 0x4a45828a450392 0x201405087a10602 0x84c35080071032 0x100c39b86528143) (w 0x84c40c8c1b117a 0x13440a80a1101a 0x1d7a026c007012a 0x1c04a804d011a)) (q (w 0x254193809512be 0x1f72026c8a5001a 0x2dc402b408d9c9e 0x9a43ee84f500e6) (w 0x13419484890ec2 0x22a402b8912812b 0x16bc3bb807504d2 0x2044194848910c6))) (q (q (w 0x28602684f500e6 0x64c3f3856300ad 0x12244cb876704d2 0x254050804d0652) (w 0x13d4026881100e6 0xf94169804c812b 0xca4244808c8143 0x33415c408d80a6)) (q (w 0x81c0f7815b0a06 0xaec2098da50f62 0x1ccc5308771022a 0x14c19484891126) (w 0x30e02682130d42 0x104c007840b00ad 0x1b542e340578912 0x3e10e86e5001e))))))) (q (q (q (q (q (q (w 0x33610e8ad70b8d 0x2c1449581551269 0xc0c0f0883b0c52 0x22343f88873030a) (w 0x15c00780af019a 0xca4244808d0186 0x14c0508095009a 0x10f42d28a1e801f)) (q (w 0xefc20486c90ce2 0x1a8c27b84a106ee 0x208c67788311042 0x1c341f288251056) (w 0x30e0888892811b 0x220c716816d1119 0x33602685d11002 0x265c2e386d50ecd))) (q (q (w 0x30c10e80cd19fa 0x2540078849011a 0x3e452804d0142 0xd6c0ef802308c9) (w 0x12241e2888f042e 0x8e116804d0652 0xaac230408d801e 0x16dc2f480c90852)) (q (w 0x19c3b04095869e 0x9ac3ee80950816 0x134046800f0912 0x19c3bb40c38652) (w 0x2b2c70a40cd9226 0x1dc206ac40b0692 0x249206bc73300ce 0x35c10e816f00ea)))) (q (q (q (w 0x35206bc3030816 0x33406b81471722 0x30c13580950816 0x28404681871332) (w 0x3c02683290912 0x9c43ea400f914a 0x13427a82331022 0x8c00787c70f7e)) (q (w 0x23621984be8047 0x1b8c04680570af1 0x15e64b848900a6 0x1f14050827d0fa9) (w 0x18342ac838b00ae 0x134194895d0b8e 0x1f3c10e87cd0f8e 0x15e00787bf0046))) (q (q (w 0x154437180670eb1 0x924064826b012a 0x26c418182591ae2 0x15c05087d5030e) (w 0xca424480230f9e 0x229400787bf009a 0x8e1818126801f 0xc9c007c00d001d)) (q (w 0x19e039804c80af 0x14c046c27d1015 0x1d5c04640959036 0x206c4af80950fb2) (w 0x1c402880d00ce 0x3e02b804d001e 0x3a026c35107fd 0x54c5e8400f801a))))) (q (q (q (q (w 0x314a02bc8d90606 0x15c3ea88f11736 0xb343e487b90f7e 0x1ef4027802d0212) (w 0x1a844248937000e 0x25bc3128a710426 0xc3e187d30f8e 0x2c5c3104067801e)) (q (w 0x23454580aa811b 0x13c016810900ce 0xc3de87d30f8e 0x2c1c0f8404f800e) (w 0x20b449484ef18a6 0xc00387bd0402 0x19c18e809680cf 0x1cfc53880570faa))) (q (q (w 0x25bc10986250d42 0x1f243dc87bf0fa6 0x8043e3800f0f86 0x1c00187bd009e) (w 0x1c01187d480cf 0x8e00187c90f7e 0x7454f86db18a5 0x2a8c10e80230162)) (q (w 0x1efc0078067041e 0xc3de804f0402 0x2a2c5d64023800e 0x42401682cd18a6) (w 0x1ef402782010046 0x212011c003000e 0x307c3e987c70e32 0x8e0118003005b)))) (q (q (q (w 0xc01181cb0059 0x8c00187588047 0x1d4c202815e8047 0x1f1c53884ab120a) (w 0xabc31282c70c62 0x1f243dc87d312de 0xc3e187bf0602 0xc011879b001e)) (q (w 0x3c0084003801a 0x8e16a81908023 0xe3c484827915fd 0x874067854900e2) (w 0x8cc3e7895d16d6 0x1ee43df85d10be2 0x1c343e687c30f92 0xb627a800f1092))) (q (q (w 0x8e3bd8c550045 0x99c3ea802d0241 0x25bc10986250d42 0x1f0c3e487b90f7e) (w 0x1c3de8023001e 0x443e380030022 0xb60e781da8047 0x13e06880b314b5)) (q (w 0x80c7278c7d0031 0x12c44d8879b0a56 0xe6c3ea87c7104e 0xc011804f0442) (w 0x443df80070f7a 0x1d6409b8a5a809f 0xc0118011009e 0xb1c57f4003801a)))))) (q (q (q (q (q (w 0x3943d087bb0023 0x2c941e1838b1016 0x20546788c930a92 0x15c40d887518ee) (w 0x1b9c39f871114e2 0x2064109874f0d42 0x203c40688091026 0x13d400388050fae)) (q (w 0x8e0018327001e 0x1e02027c1070201 0x13c3d08447037a 0x15c40d8a290042) (w 0x1894350873f14e2 0x202440c896f0426 0x20143eb880f101a 0x8c001800f000e))) (q (q (w 0x1d7a007c003064e 0xc0078327000e 0x86010875e801f 0x203440580a50f42) (w 0x1c40287d7101e 0xc193800f0006 0x1c010400f801a 0x8540b140218006)) (q (w 0x13bc52d8da31492 0x2fec5e1879f040a 0x370c554828f0a56 0xc19380208047) (w 0x20540ab8586809f 0x14d440d823318ee 0x17a42f682310b3a 0x1f5c27a80a51016)))) (q (q (q (w 0x260c3a78711101e 0xc0415782bb0696 0x3c402804f0f42 0x1c406800700aa) (w 0x206a02ac003064e 0x8c301872500b2 0x2aa415d859d16ce 0x20143d083011b86)) (q (w 0xc193852b000e 0xd402a804f001e 0x2014052880a801f 0xf4003880f0fae) (w 0x3c40680210f42 0x340018327000e 0xa003c2df0007 0xc44001400f8626))) (q (q (w 0x8e11380028043 0xa01ac22b0005 0x5ac001404f8e8e 0x15e0b0800280ab) (w 0xa02cc1590005 0xc64001406785f6 0x236003822280e3 0xa04ac00704b5)) (q (w 0xc9400140978646 0x29617b80028143 0xa055c2f90005 0xbcc00140b185e2) (w 0x30e18a80028167 0xa064c0071205 0x225400140cd9682 0x3564ff8002819f))))) (q (q (q (q (w 0x2c9a06bc8db0005 0x2bd400140db800e 0x396662800281bb 0x366207cc007061d) (w 0x333c00140fd800e 0x42671e8002820f 0xa088c64f0005 0x2fbc001411585ea)) (q (w 0x49e56380028237 0x25da094cadf0005 0x276c001412f800e 0xe02f8002826f) (w 0x52202fc007136d 0x1c315413d800e 0xfe003803e828f 0x1632003c007022d))) (q (q (w 0x3d405b80b918ee 0x23045488a00816f 0x16a205cc4310566 0x10c405c85cf0ffe) (w 0x161a05cc8c11222 0x45e63b881b197a 0x20220a4cc6f1115 0x2ada0a6c0f31352)) (q (w 0x53e49681a90e06 0x54e27f84fd0c29 0x1e6a0aac4e917e9 0x1f4c3b687d514a6) (w 0x313402a86e482af 0x56e317813282b3 0x202c3d08139094d 0x1ef440a881b1012)))) (q (q (q (w 0xa7c09186ea82bf 0x67a091c34b0c66 0x19a0b0c4e3027a 0x5a617e81638492) (w 0xa7a0b5c263053d 0x5f20b6c24d057a 0x13d44e085610166 0x168c29385dc82df)) (q (w 0x24b4491846d0e06 0x151c4348047015a 0x67c2ac80b70a8a 0x90c11f817d09c6) (w 0xb041ef888705fa 0x74468581f903ee 0x1cd4350896f0c6e 0x260c3a787110426))) (q (q (w 0x95c49541738696 0x224443b81e111ce 0x10043f041758fea 0xd4427d838b032e) (w 0x13a42a586950c1a 0x19dc03a808302ea 0x5d61a5863302da 0x3dc34a84fb11bd)) (q (w 0x18dc2718161016e 0x18cc0b6898312de 0x60612081d30696 0x24ac123417582ea) (w 0x95c0f080f711be 0x221c16088e70546 0x5d43f888731116 0x24742f8817302da)))))))) (q (q (q (q (w 0x5ce1a586330e9e 0x5f417e80110665 0x171c30685590786 0x4610986a10be2) (w 0x168c33e805f0b11 0x6c46f8001137a 0x1a8412084e3016e 0x1f5c1a589830426)) (q (w 0x8fc28b8815043e 0x1d3c4618c77101e 0x206440a80111026 0x5cc3eb881318ee) (w 0xbf410c816280bf 0x25740fc8011053e 0x1f4c3e7876d13be 0x17c3dc87cd0f7a))) (q (q (w 0x460b7834b0c66 0x15845cb8bf1075d 0x213202fc0730346 0x1ce3b88cd91b4a) (w 0x15643f081930eb5 0x152c2e384fb032e 0x19dc04180731c0e 0x230c0fc818103f2)) (q (w 0x1ca43c840738e9e 0x369442589d502c7 0x1cc0b7cd090ede 0x334a039c5f10276) (w 0x18340fd83c30c3e 0x1d3c48e82470b8e 0x355c1aa80e282e7 0x5c0b9823f0a96)))) (q (q (q (w 0x5ec26b8083016a 0x204c63b881503d6 0x17442f880730fae 0x30ea039c74f1186) (w 0x17c03987bd0276 0x4627a80110ba2 0x5b415180770311 0x200444182c102c2)) (q (w 0x18cc4b786371132 0x58202fc1f90696 0x24744b7863701d2 0x26403340738e9e) (w 0x24204cc5690902 0x145428b84fb03ae 0x3ac07a846506a2 0xa8c0fc874f1186))) (q (q (w 0x7e429e80730582 0xa8a071c34b0c66 0x1f840b68629125a 0xd2c3198df1108e) (w 0x17a0b0c0770106 0x38e29e801101c6 0xd4416189230a2d 0x21841fe83ff0716)) (q (w 0x1dd40b687730826 0x20c03b80e310a2 0x7e4039807500fa 0x18cc3a788c30a7a) (w 0xe38696 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,56826228947471803238989939),(3,309519467896805132216423432224),(5,98967590600843),(6,33),(7,16980091061),(8,626467179828455837911460241440),(10,517972787932028935),(11,58830448975883),(12,1121523310607286406),(14,121510666289266),(15,1040451923936198770),(16,12685058205),(17,15772000427),(18,9150643533480057020530),(19,129208119517298),(20,14228775116),(21,9298280521619364814963),(22,1010265462141132823406800273433),(23,1058462474557808839),(24,1053958324973297819),(25,5132009242097909916771000570167410),(26,15771984011),(27,4746383463504526401792493467656224),(28,414381195644887066),(30,120408737988662),(31,130870426294833414276374550),(32,136904969978001),(37,113813144911986),(38,114363101986887),(39,98415552807026),(40,986368592005087346),(41,14698537099),(42,14698111115),(43,14698127515),(44,10537361555),(46,129208119640178),(47,5111781275860650132079703943807007),(48,37782806138634783120924706),(50,115462613704839),(51,103366039781530),(52,1139539913039528050),(53,8117504253868195029131),(56,16980091037),(57,3911173644626761605134),(60,2535583483127539207611893380538394),(63,1121513417150193778),(66,544988887131815968),(67,886458769066763287439075631142),(68,127008291496050),(69,309521584070616984753105756192),(70,163834346430474),(71,120960977158258),(72,309521583516890365980823404559),(73,13892722823),(74,1378131176279400466),(75,183),(76,792336033150962685012301242400),(77,409845160357314579),(78,9298280536461966254195),(79,139104932716702),(80,159),(81,30226503031993018907582470),(82,1466523),(85,1400987),(86,9334597490184164933664),(88,1548467),(89,1548459),(91,916146359717950851494646571027),(92,76171477274748770261057650),(94,2028471242300489109506482273075206),(96,12322888955435275247623),(97,12684992669),(98,13208823633706025279526),(99,30790016876566),(100,86322065752154),(101,1121520566727778418),(102,129207382007947),(103,120410080436338),(104,1139547606466412574),(105,8634058098081557733406),(106,120410617757835),(107,136904365744242),(109,168229104672791),(110,120960977617053),(111,4612122917621169643546),(112,9187293788211378331798),(113,2765612308261699674776452982667816175969501215),(114,129207314825355),(115,7505259151439593693720241800364070),(116,20267163662),(120,827020419324106808711864508447),(124,4575242923781300437020),(125,4427691510631579942946),(126,65889777709046191922167814),(127,14942200488369695350790),(128,127008291520662),(129,1135044010798112791),(130,85214298890254),(131,129204227383441),(132,129207784521867),(133,136902889373810),(134,623984043058620032700500926490),(135,4206132396422405898246),(136,1058466322848481437),(137,309521584107510472900524859424),(138,1139545410597699773),(139,7505115550092952816780514607906870),(141,15772434605),(142,1139547610426392758),(143,139104932913266),(144,139104932708466),(145,8486213926214160539698),(146,20106946725787807415196671827769573408),(147,15167807602),(148,139104597278877),(149,76472380437936542881079328),(150,139104932954293),(151,16322417255883433553510406),(153,1010265462141227400649450840096),(155,14698496147),(157,16979959863),(158,32040334496783530580992023),(159,111838108831314865574789138),(161,5050859795430280366056976819675162),(163,4206308042307042295826),(164,9150639029324633497699),(165,139103993135292),(166,510086305889447334345898663959),(167,3991996743188942522148337431290417021144195082),(168,136904701214873),(169,68726255525980),(170,108206535633367170219335783),(171,792357796619683900137452863518),(172,1035948321221427302),(173,479138344266534675236020630960228073029638),(174,139104932946151),(175,623992510003987372082644353078),(176,614080525880391556779007533071),(177,1121522762394681368),(178,63142548850502345312620583343629107272),(179,123314123386406114666217497),(180,93468823625779),(181,93700938016653054084268070),(182,1396179110094872614),(183,616563659440349759827440042015),(184,623991301077699336354522193946),(186,337598992569852521040077745948216694931487),(188,139103993389225),(189,43432857034778),(191,9298280536465120378995),(193,6288116491816483679071803713773590),(196,30225174866419711819833354),(197,792358098851377520965021450272),(201,15839387793),(203,2515303549404408924402198767779874),(206,14698094739),(207,1288047087694594062),(208,1288047087694561294),(209,15772434637),(210,126456051793959),(211,1468231208118312966),(213,2332742053813523996022276574404630),(217,50033080918045),(218,76473708576509145342197875),(220,14228750536),(221,1139539906461622304),(223,941365585442832528),(224,579424250811919991410277793906),(225,1040445315523797018),(226,14765744275),(230,11437499269896189689875),(231,12987070831176561827872),(237,8276094665860160089348510792810521),(240,222108060123170),(241,92918531571846),(242,7139717695721933848829895180025881),(243,99515601338502),(244,1751943688038268943),(245,16980582478),(254,9335106470068306436210),(260,1035944476555141254),(262,113812742217870),(265,413),(276,409845160357371918),(282,130304208887976),(293,76171514150218670007746675),(308,129206508986507),(311,11437233557519047376915),(319,1040455772629549190),(342,136904970133618),(343,4026990624),(347,1058466322915647630),(353,409868250168680467),(409,175925887434784),(410,10551947481160811274251),(412,1139547609553813618),(413,14697775127),(419,138555176853619),(421,420),(423,136903426433228),(428,1468229558448218118),(434,127008425853042),(436,1058470171944542378),(439,9297870667658014490654),(441,16926990841650492131721238),(449,139102919172151),(450,128657693171867),(456,127243907139973097386860582),(461,1135044010798981235),(463,43985767284767),(480,436892599731879950),(483,16711999602),(486,8356662278288005361759417547350045),(491,1135043460169924701),(495,1441218405239021600),(503,1504246261309063182),(505,1504245711217672206),(506,121510733349021),(529,1522266157712302098),(536,14698569842),(547,136351656902713),(548,1000370411501929863999379488800),(554,264946977058585738679398121486),(561,63779392602162),(573,124259512238194),(574,9150296677684942733342),(577,1558296054712582170),(612,1139531116342476954),(616,1135044009523519612),(619,43432857034774),(621,139102516559986),(622,16980222140),(623,124258908258418),(624,1585320401323032608),(625,17594266599438),(626,16926990841650492131688462),(629,194620672491619),(631,15705333875),(632,129208120270962),(633,15705358563),(634,15436898419),(635,563003285842886688),(642,1139531116543623282),(645,16980476092),(659,197919140266056),(677,517972787932479526),(678,8744815151213861757070),(679,1058456975187476648),(680,14228791503),(686,490950638600355874),(691,113652235457531251960594505),(711,134705409843314),(713,9187537010630480781426),(716,134154512908402),(717,12987642854854053462048),(733,139104664330354),(740,930967483791859861755208859682),(742,1135041810433212531),(750,1693419988130267192),(751,1693419988130136120),(759,950359037580492934),(762,1139545411470205136),(763,1711436585663037532),(764,1711436585663037500),(768,127008761307318),(774,58830449360938),(775,1040451924674576498),(776,74962034874184199735730190),(779,9298280538115193053298),(783,1751918947952836614),(784,14228791441),(786,3514721),(788,213311967100962),(790,1823976541990764550),(791,1841990940500246534),(792,224856839192610),(793,3449143),(794,1396146674501599247),(795,3514655),(797,563016481593032760),(806,120410617782426),(810,3383583),(815,17594266632214),(819,3187043),(820,3186987),(821,4612231007314720849945),(827,56628540162062),(828,3547439),(829,3186995),(837,1292563332980850710),(838,3547447),(842,517972787999858726),(843,3800479667736824397834),(849,563003285842821152),(852,3547457),(854,247617327665864945761863802902),(855,1139547607003398258),(857,1824012830304206920),(859,1472695771055865862),(862,3318099),(863,136904970133677),(865,3481935),(866,3514703),(870,3187027),(878,5534437603311664840718),(879,3514715),(880,32342344752912628957028366),(881,711649014735487006),(882,1035908187906162790),(885,30790016974870),(893,1062978720179241074),(894,3449191),(895,13208990254245236752422),(902,3416427),(903,1139527267380592797),(904,3481963),(908,9150296712870456139806),(913,3689583020615439302662),(916,16711491737),(928,563016481593065532),(932,123624471534807939987816480),(934,23878351220444054044270614),(935,424),(937,53332488683552),(938,9187537015030339461234),(950,819742001720664094),(953,1058466322848104590),(959,9187518995683692052594),(978,16617317566374689056132723329823137815),(985,139103389261938),(1004,819735405792378934),(1011,981864992377716826),(1020,1139527814250438770),(1025,1135006073687965820),(1046,16980467900),(1051,127007821758614),(1055,1396172513092231190),(1060,416),(1063,136904366006386),(1084,7018337715373481954044637315301468),(1086,63140865398124028221031242144504447048),(1092,14698463346),(1104,10268860530),(1106,1892559),(1109,901329760961706433389148102732),(1116,36574286156372784414244886),(1121,3481959),(1122,11437526324480443850790),(1123,66527433523256),(1126,13960339591),(1127,16980467773),(1129,3547423),(1132,1441220608355901472),(1135,3948053620326769246214),(1138,981898531575742554),(1139,1396182408629731366),(1142,1747451636638908488),(1150,127008761307175),(1151,14942272545964605792262),(1157,14697947250),(1159,9298212975317508284491),(1160,134155586986098),(1161,1134987379708313724),(1166,3481903),(1168,15053106169082507141192),(1169,445884951620042758),(1171,1504245711217672223),(1173,1823976542863245327),(1174,14351814606019314769930),(1179,3416445),(1183,128107802738802),(1187,14698070130),(1189,3416411),(1190,139104932921458),(1193,10604445729),(1194,263428181326936634102202956220395304184451595774312454),(1198,8633787858466026315806),(1203,981870487116439579),(1207,428),(1212,138553096110173),(1214,1040445877024596103),(1217,3449203),(1221,1035947773277192231),(1222,1062978718434410635),(1229,1612345298024710199),(1230,9298275992726473170974),(1233,1117021357562339383),(1236,450639494108667310295430193177),(1240,1135026963468754974),(1242,1441182670641324064),(1245,129207784136843),(1246,16321753051493542756696070),(1248,139103993348266),(1249,1040455772025569414),(1250,15503843478),(1252,1349331213576606419231832020547063060069867543),(1255,139104597401820),(1263,9150404802557564420126),(1266,3689583020616311783439),(1268,113813212414094),(1269,129207784546474),(1270,9298280538115193716918),(1275,113260302041103),(1276,1099007517198532722),(1277,945855987910377618),(1281,1058466323049865370),(1283,76473708662084137412632691),(1284,114363102093451),(1289,14698586310),(1296,126458133069938),(1300,1139547059865100403),(1301,9150643486745980616818),(1308,1135044010798899315),(1315,563003285842837578),(1317,1058473471284396146),(1320,1288072926284996630),(1321,1441220603993653277),(1325,16711999696),(1327,7018293141067373108565363972071506),(1331,12765709902292852490266),(1336,12987052816778052313120),(1339,15772287149),(1346,472934040799182882),(1356,115462614106247),(1361,1058472916629209118),(1372,9298140884735168348190),(1376,37783396411922744837668895),(1383,136901345615986),(1386,16711811241),(1401,14094033031),(1411,15503999177),(1419,14295416946),(1420,15503401095),(1428,8043600154838469697559),(1429,111838108835827811588194388),(1430,129207784661197),(1432,1228871),(1444,15503376519),(1446,139103993217225),(1447,32989040082969),(1465,136903426154641),(1470,927841589400092687),(1479,13208990287230585585702),(1482,1116992773749678110),(1483,1139539913509388494),(1503,113260301647887),(1507,13651153627726985224245),(1513,9298140911124588765262),(1514,139103993397329),(1530,13208805619307515797602),(1540,66498484090639526938230929),(1548,13892763783),(1552,8043600130098720235574),(1554,14020966716625668972576),(1560,819754099772031030),(1564,15772287181),(1565,1139505274328907806),(1567,128103306305670),(1568,7637771781922016583734),(1573,10551947455322220896270),(1577,810742502202261534),(1589,896306371839117322563598729258),(1595,8634112154473641828406),(1602,16712040679),(1610,9298140884736309698590),(1618,138554169983081),(1623,1116991675178483832),(1630,9150404784419448447030),(1646,927840490828922958),(1647,1035941176207327271),(1653,981897975645864011),(1657,432),(1659,224308425990216),(1661,1135033560404377661),(1665,8486186851288941322263),(1668,1035926881885814886),(1669,1117019163639873575),(1670,15570952337),(1687,1842040973782655010),(1690,9187537008981078949918),(1694,1058466322915647623),(1699,129207314784426),(1706,1612416773058781222),(1707,13283268087715086483494),(1708,767614100285683726121861111835),(1712,61479310120983581885907998329176211490),(1713,8195009592078595304595242908794914),(1717,16980467920),(1724,129757875871889),(1729,15503794321),(1730,66497856761726133561598092),(1733,15054155518791203438630),(1734,886401339703400408729478545442),(1742,9187527987488173162550),(1746,136903090577553),(1761,16711999672),(1784,1117005969499996217),(1788,8043185786288417079348),(1795,13208386729564038815799),(1802,981883686357368922),(1803,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1774030c37b00c1 0x167c16083df0c76 0x1fc4439888b111a 0x84c350873501c6) (w 0x1842ef40e38022 0x1a8439a83df0bba 0x7a43e140618582 0x19c10c86771a1a)) (q (w 0x148c124825702e7 0x18cc31485dd11ce 0x1d6417e830b0e6a 0x7e415782130696) (w 0x26743e987d50eda 0x38c3dc87c90f9a 0x280c6f840e38022 0x11c2ee880b124e))) (q (q (w 0x1a5c286850f11fe 0x206440787d703f6 0x91c022808c82fb 0x162420d817d008b) (w 0x19a433d809508c6 0x67c05a81e10c52 0x203c3eb853d09c6 0x1cd44b786c50c6e)) (q (w 0x260c3a7891d0426 0xe2c16140958696 0x1dcc209880b07fa 0x25403a8b7d0122) (w 0x84c350875f11b2 0x1ef440d8819197a 0x38c3eb880f1026 0x6240d540e38022)))) (q (q (q (w 0x224c2a58197043e 0x7e446288011106 0x7820bec34b0c66 0x87c703862d09f6) (w 0x19dc03980b701ee 0x230c48e84e301d2 0x7e446289830e9e 0x362a0c0c34b0c66)) (q (w 0x2dc07b821f0c5e 0xd2c4c184e30cee 0x6163a788c303f2 0x1c1c36688ff0845) (w 0x10f41bd85270e06 0xa7431d85dd08c6 0x167c10987350536 0x237c123418781ee))) (q (q (w 0x61e0c388c50323 0x2440cac4fb0bb9 0x84c39a80b70582 0x6042cf834b1306) (w 0x136209804c8303 0xa8c14f81d50301 0xd2c319817d0582 0x834428417d83f2)) (q (w 0x1dd41a880750106 0x524448899b030a 0x1d3c461817d0ffa 0x5f62cf80608293) (w 0x1fc4439888b111a 0x1c8a0c0c2130292 0x19dc30680150086 0x15ec201847c802b))))) (q (q (q (q (w 0x237c00d82a30bb2 0x23142918257002a 0x7e4703899b0b12 0x26743e987cf12ba) (w 0x6043dc87c90f9a 0x260c319874f1186 0xf2c05e40438696 0x4bc13d87410bf2)) (q (w 0x6c2a540bd817e 0x67c00b80bd03f6 0x1cfc4b7863709c6 0x159c1a589830b12) (w 0x84c39a874f1186 0x9ec4908740817b 0x1dc097862f101a 0x159c05f80bd00fa))) (q (q (w 0x206465e88150b12 0x1ef408b881b18ee 0x10c3eb880f1026 0xd2c39a88c31306) (w 0x4407182130e9e 0x18cc0fc816a817f 0x69c28940e38696 0x2e3a097c1f91336)) (q (w 0x118423285cd06a2 0x166a0b5c1f901d6 0x1bfa0c0c4030826 0xffa0ccc74f1186) (w 0x69e03a87730302 0x1ae409784f90c51 0x1dc03e862f0c3e 0x95c29e80730106)))) (q (q (q (w 0x1d3c46180e3049a 0x58a0d4c0e303aa 0x1dba0b1c4e301e6 0x6ae041884b1b4a) (w 0x2fc08d81a902dd 0x36943ac416f89ea 0x100c1258ab88353 0x314c0d181a91a6a)) (q (w 0x4405f816f0236 0x13a40c2416f89ea 0x1d3c48e80e900e6 0x1dc40268198830b) (w 0x18bc35c812f09d2 0xa8c0ea82570576 0x1d3c461816b01c6 0x1d40fc834b0c66))) (q (q (w 0x13603b808300fa 0x2ec13c88df0029 0x53c32f82a3054a 0x13a4703854b06ea) (w 0x13442688470fc2 0x61403e808300ee 0x1d3c46185d103f2 0x216a00ac34b0c66)) (q (w 0x1b447f818f07ea 0xc2c67d81e10396 0xaec157876f05fa 0xd1c23085cd0bd2) (w 0x3ac07b80f30f22 0x58c271819f1a12 0x21cc3f8896f0c6e 0xee2026c015111a)))))) (q (q (q (q (q (w 0x140048c3f033a 0x8d411d8003014e 0x15ec2bc83490472 0x34242098b7307fa) (w 0x20c0d5884b0ede 0xe00a804d00ea 0x266c1ba8bc701f5 0x1f3c3ea895d1c0e)) (q (w 0xc3dc87c90f9a 0x1d3c1a588c31306 0x2fc2e8801102de 0xd4c00d89548007) (w 0x15ec201839f101a 0x18dc271819f016a 0x203c4b786250d8a 0x20245be80058fae))) (q (q (w 0x30c46ce875f1b4a 0x26d2004c7bd0236 0x1a5c2d3858901b6 0x260c10986a1101e) (w 0x7ec000867d0696 0x18bc67b404d8fae 0x152c34a801b06ea 0x2dc00b804d014f)) (q (w 0x1f5c2e884e3033e 0x260c4b786371036 0x205463b88130696 0x1d7c2098154809b) (w 0x13405dc07516fa 0x1d3c4618009102a 0xc40987bd1036 0x3427a8011017e)))) (q (q (q (w 0x2616b802a8007 0x3d414e88ff027d 0x7dc12184e3033e 0x260c4b786370d7a) (w 0x24b40e640118696 0x4412380771256 0x1d3c1a5891d0c66 0x784314866709d6)) (q (w 0x1fc429e800304ee 0x138a008c7cd10e6 0x243c880f30482 0x13d4008821913d6) (w 0x4b2008c7cd0006 0x4600180110ac2 0xae2cf821300c1 0x222c43987f1111a))) (q (q (w 0x3c41640118022 0x460018011009b 0x2fe6868d55034d 0xd4412b89231335) (w 0xc13b81a701c6 0x14f4039807700fa 0x25bc312874f1186 0x95c0c140db8022)) (q (w 0x784314892b125a 0x9dc06d87e1108e 0x20c1a586330006 0x14f4008807300ee) (w 0x38e07a81cc81b7 0x145c1a881a702c1 0x1dc06d80e31246 0xc13b807300fa))))) (q (q (q (q (w 0x25bc31281f90a7a 0xd2c319874f1186 0x5a409140db8022 0x243bd82bf169e) (w 0x1532096c4f513d6 0x39a097c1930826 0x4bc3e181e904ae 0x4b410c867700ea)) (q (w 0xc13b86290eb2 0xd2c4c1863303f2 0x36c3e487b90022 0x1d64291817281cf) (w 0x1774314824904ae 0x55c4ce88e70042 0x1f2407387d3172a 0xc13b80db0f72))) (q (q (w 0x84c39a86a103f2 0x134008834b0c66 0xd1408840118006 0x1e84596824b069e) (w 0x1a5c47f81351016 0x203c3eb84f503f6 0x67c05a80451026 0x25bc31b853d09c6)) (q (w 0x2fa010c74f123a 0x19a40108b7d0486 0x9dc0f086290ebe 0x1ef440787d70006) (w 0x1d3c461896f0c4a 0x202a010c0111026 0x1d45be808b0ee6 0x14f413b8095101a)))) (q (q (q (w 0x32f440c87bd101e 0x204c00180211036 0x46001804d0022 0x4d43d781cb01c1) (w 0x3ac079892d0f22 0x25bc31b84e3033e 0x38c49540218fe2 0x1dbc01080458486)) (q (w 0x9dc02181e10c52 0x1fc41a586330006 0x13600887cd10e6 0x222c09a80f907bd) (w 0x138c0cf8021125a 0x784314876f008a 0x21cc3e6804d0be2 0x18dc00182770fe2))) (q (q (w 0x18cc10986a112de 0x329428940218696 0x61403e80771246 0x230c13b81ed01c6) (w 0x7e41a586330e9e 0x1f244ae8d8c808b 0x10c2e880450f72 0x1d3c461800304ee)) (q (w 0x10e01081f90022 0x3440c2808303d5 0x237a026c1ed0ba2 0xa8c0cb82570036) (w 0x30ec5ca854b11ce 0x5d43dc87c90f9e 0x7e402185f1009a 0xc13b81ed0042))))))) (q (q (q (q (q (q (w 0x86008834b0c66 0x20543a788c30175 0x174434b80a68087 0x13640787d704ee) (w 0x206408b8cbd0179 0x67c05b8017009a 0x18dc40d804309c6 0x1f5c1a5898312de)) (q (w 0x31dc3de8813101e 0x6c28b4043902a 0x2dc00b862d0d2e 0x25bc31b84e3033e) (w 0xd2c4c1874f1186 0x9040cb8516802f 0x17c40f080170486 0x1ef463b88150086))) (q (q (w 0x843eb880f1026 0x9dc008874f1186 0x414001c00d0006 0x1b9405789e48023) (w 0x9dc008876f0126 0x21cc3f884f51376 0xc098817b1096 0x6ac015888a8023)) (q (w 0x22340088d09020a 0x13d408d87f110e6 0x17bc23040118006 0x2443ba40179832) (w 0x5a010c75b0ed6 0x4c432f80eb1376 0x2405589ea802f 0x1e1c3f0809110a2)))) (q (q (q (w 0x5ec00b8853108e 0x3d4079853d00e6 0x622004c1310cbe 0xd444cd81d709f2) (w 0x5b4010841307fe 0x1d40fc816b00be 0x230c29e807300ee 0x3d41a586330e9e)) (q (w 0x1ca442840178cbe 0x1e1c3f08cdd0122 0x2400b8853108e 0x1cc32f80f301ea) (w 0xc098817b0022 0x2627a811b0a7a 0xe2c3e289b10905 0xc098855706d2))) (q (q (w 0x4bc3ac401189ea 0x4410c867700ea 0x92c0ab40118f9a 0x27ac2ab83b500ae) (w 0xc4dd86770432 0x4410986a109ea 0x243e6896f0dbe 0x155c12583b4802f)) (q (w 0x13d44dd80ab13d6 0xa7c12b862c8043 0x2040108b9503c2 0x443e1801700f6) (w 0xd2c36f863302da 0x1f243e681f912de 0x2600180090f72 0x202c1c58a671019))))) (q (q (q (q (w 0x67c03a82b707fa 0x1d7c31b86df0826 0x206c0bd896f1012 0xc09880090f7a) (w 0x13d405589c08013 0x21a2004c0090006 0x1dbc049815902e2 0x46098817b1096)) (q (w 0x5242e880450029 0x5600180090022 0x167c2c4825711bd 0x260c5e3867701f6) (w 0x7e42a583750696 0x5e3a788c31c0e 0xc41dc80dd06dd 0x86201805b070a))) (q (q (w 0x5c3b6801b0545 0x1f243dc863301f6 0xdd41a58983178e 0x230c70381f90a96) (w 0x841ff40178e9e 0x1522010c40113d2 0x843e183eb0482 0x2574388801700ea)) (q (w 0x152c1a8874f0faa 0x543e681f90f9e 0x1eba00ac0090006 0x1b9424184a300b2) (w 0x28240ac838b11ca 0x104c04983fd07fe 0x4c4425876f10d2 0x860cb854a802f)))) (q (q (q (w 0x7e42f881eb02e9 0x5ec0cf8075002e 0x1b7c67988d30262 0x6c316401792de) (w 0xb0447382a304ae 0x1a340b681e101f6 0xdd4010821f19e6 0x152c1a586fd1c0e)) (q (w 0x1ee43e487cf03f2 0x542f880170f9a 0x2fd200ac0090006 0x1d7c40480750826) (w 0x1ef4409817b033e 0x234c37e801518ee 0x240988cf30696 0x21fc0f040038006))) (q (q (w 0x23f4151816d0582 0x474679868d1256 0x38a004c19b09de 0x33cc346800911fa) (w 0x7446ac400989de 0x70c00481d303aa 0x26679868d0cf2 0x2400ac24302c1)) (q (w 0x262778003023a 0x248c13b8099195d 0x15642a28547008e 0xccc29782fd0a16) (w 0x7d414d823f0a3a 0x2caa00bc1310276 0x211c38b86cf1156 0x248c27f833d067e)))))) (q (q (q (q (q (w 0x87c46f892d0002 0x17c400b824702da 0x84c35084ef023a 0x1c341a589830d1a) (w 0x3a407b80f51092 0x33cc469819f0cf2 0xdc042400189c6 0x5e4d1889110d6)) (q (w 0x3ac00b89c50001 0x24277811d09c6 0x281c62940018006 0x14742a3852f01a6) (w 0x1f3c27781f5047e 0x34a004c50b0ab2 0x237c00d83f30202 0x24123829f04ae))) (q (q (w 0x1f240da879b0612 0x1b14679868d0cf2 0x1f3c424870d12de 0x3ac17e84dd0276) (w 0x4746c189df172a 0xc000875909de 0x5c00482a2802f 0x21243868cf30d1a)) (q (w 0x360c4ef82fd172a 0x4ec3ac84ef023a 0x9fa004c0030002 0x243e1841312fa) (w 0x427780030eb2 0x95c07f85468013 0xa7c2ac801303c2 0x90428582a302da)))) (q (q (q (w 0x2e544ef82fd0486 0x1ee42778003023a 0x1c34679868d0f92 0x2400087cf1092) (w 0x3c461089268003 0x138c075846506a2 0x2445288088013 0x18dc362819f0262)) (q (w 0x20543de800312de 0x22945be40098002 0x600180010012 0x409d81bb1875) (w 0x1954350818a8013 0x402009c1a109ae 0x233c15740179452 0x1ff443f8d608037))) (q (q (w 0xb0415e82991306 0x14f42f8801b0696 0x2400180130a12 0x5e466e40138002) (w 0x27dc6bc814b001e 0x2400180130106 0x321400085610276 0x2600180010ac2)) (q (w 0x2600488a50005 0x2007c68d0c69 0x2f52009c00302ba 0xd445cb839f0a32) (w 0x135c0758465002e 0xc00087bd1012 0xc45280090026 0x2601a898c8003))))) (q (q (q (q (w 0x1bd40f084eb178d 0x40c271401391fe 0x6e35f809c802f 0x37415d8a530f4d) (w 0x214c1cd8a391b86 0x91c14e858c8043 0x193427382190836 0x33cc33c8b2d1a8e)) (q (w 0x3ac080834b1306 0x3e41268d628057 0x22640d988ff07be 0x2182018c88310c6) (w 0x5f2009c87f0026 0xde160859f032a 0x214a009c7350026 0x4c401580130062))) (q (q (w 0x19e44c1819f01d2 0xd2c07b86370d52 0x138c4b78cf30426 0xc00b853d0a12) (w 0x284c0dc40138002 0x2ac3718d4706d6 0xe6c0bf81c5019a 0x1ab43e34017868e)) (q (w 0x1dec08187c90f72 0x400b87c50036 0x4c00bc7c30006 0x1f243dc817c8037) (w 0x6c015c7d30426 0xc28480130faa 0x1a8c42140138002 0x296c2018021177e)))) (q (q (q (w 0x214c67986a90006 0x5400980830002 0xac00b80138026 0xc28480130faa) (w 0xec49640138002 0x11a458c88ed1226 0x220c2848a710b92 0x10cc43880f30f32)) (q (w 0x3ac08083bd0c9a 0xdc435b8358802f 0x218c49383ef066a 0xb0400b401b921e) (w 0x84c39a896f0c4a 0x1b1428488990036 0x3d4679867901d2 0x67c09884e301ee))) (q (q (w 0x302200bc96f0c6e 0xbf43da81cb07ea 0x33cc35482af14a6 0xaf414d81908043) (w 0x218401081008063 0xabc18581e111fe 0x21fc3cb87750062 0x3d407580e91122)) (q (w 0x67c09880f701e6 0x19e4271896f0c6e 0x1cd4284803719e6 0x33cc33c80e90426) (w 0xf5c1c986dc8043 0x8400b403790c2 0x5e2778b0713da 0x2134429818710a1)))))))) (q (q (q (q (q (q (q (w 0x3d407b8017108e 0x1424271819f01d2 0x1a3433c896f0c6e 0x5427789ed19e6) (w 0x13bc000800313da 0x27b401540158026 0x4c27780030a12 0x229400a80010faa)) (q (w 0x3dc47f40138006 0x243ec401583c2 0x2d2408084330ac6 0x202426b80eb08c2) (w 0x1d7c08381508013 0x22c3c087a11032 0x14f440789a90452 0x202c404881b101a))) (q (q (w 0x236431840098012 0x4cc00bccf30d52 0x206440787d70043 0x13bc4f6896f0c4a) (w 0x24406881b1012 0x4c3de800316fa 0x600188a50002 0x76a001c8d90145)) (q (w 0x59c4de40099a5e 0x4e05a81450c5e 0xaba000c0970001 0x18940e781e50012) (w 0x7943a4400992de 0x234123402b805a 0x3a431486970cd2 0x4e43db402d8cf2)))) (q (q (q (w 0x30c033403b90c6 0x3400040238046 0x10e1d581368003 0x462000c0a10001) (w 0x116278805d024e 0x2d342aa8621037d 0x16ec2c780b31ad6 0x2e5c00e89cf0c16)) (q (w 0x136000856100d2 0x2022022c0270089 0x11202bc787057e 0xafc3de40458002) (w 0xac44640598ef6 0x6940fc879110e6 0x195437386a10e9a 0xac40d405b94a2))) (q (q (w 0xae407880d0f02 0x1a8437380e900b6 0x294432d8655123a 0x1cc3c8405b8106) (w 0x2ca2033c0f300bf 0x20343c0803d1352 0x16c041800100ce 0x106020875e80b7)) (q (w 0x33ca02dc53d00b5 0x212c0798067807e 0x16c034c7871012 0x1ee4004405b8002) (w 0x1f1c004c7d50f92 0x16e02d877b0f86 0x1e0202fc2bf00bd 0x2ca402f880d1352))))) (q (q (q (q (w 0x14f426b80eb128e 0x15c02c80830002 0x134022895300b6 0x40904045812e) (w 0x18242dd883680b3 0x3ac26e894706ca 0x111c15784d705fa 0x214202dc00100b2)) (q (w 0x15c0908e17015a 0x254c000805b108a 0x2c1c2c7845c80b7 0x17e094870f06c2) (w 0x1e343cc815b0f2d 0x3cc07b81450f16 0x3a44a3802b1652 0x1aa433c80b501d6))) (q (q (w 0x33cc0bd84d70c4a 0x41e3808312de 0x1c12184e28057 0x1e1c404885301e6) (w 0x111c01588470fc2 0x16c4a98001078e 0x48c13d88de8057 0x1e443c982af0cee)) (q (w 0x3d407980f70f1a 0x20c022802b09ae 0x1664a98059088e 0xf4405814d09c5) (w 0x20c02c8781101a 0x403489530002 0x1a02cc02b12a6 0x33cc33c805b8062)))) (q (q (q (w 0x1e343be87990f26 0x3d407980f71a06 0x1a6041800109ae 0x203401e89a91015) (w 0x1a600080690f02 0x337c4298057000d 0x1a442387e11012 0x254c022800100b2)) (q (w 0x1c64056402b8056 0xafc000811f0fa6 0x1f1c4a9877b0f7a 0xafc06340458056) (w 0x51c09140578ef6 0x7e402b80ef169e 0x400480450f9a 0x1f0c3e487b912a6))) (q (q (w 0x1dec3de82bf0f8e 0x2605080970056 0x69443882bf000d 0x1fa4432878b101a) (w 0xbc1ff402b8002 0x2c426d402f87fa 0x35ac20785510296 0x15e00480458002)) (q (w 0x13a02cc8a50011 0x10c423d803315e6 0x49c2a881fd00a6 0x402c84f30f66) (w 0x2a62019c0570012 0x49c4fd40578862 0x13cc00080970862 0x79c0f1854e80d3)))))) (q (q (q (q (q (w 0x1d5453b80cf1a7a 0x1a400080530756 0x1e42034c0590012 0x4f406f407b80ce) (w 0x1df43cc87910103 0x43a042c0f30f16 0x197c375807d00ee 0x415f8b4f09c6)) (q (w 0x2ca203bc00100f6 0x25c29e8077010a 0x1dbc5b98d0880ef 0x4271803f0356) (w 0x1d402d407b99e6 0x1df43cc8791018a 0x3d407b80850f1a 0x1ec59480f31a06))) (q (q (w 0x33cc1a586790dfa 0x1dc27980d7109e 0x30c202dc001012e 0x406b884f16e6) (w 0x13c03f804080ef 0x1dc27982690fb2 0x16c3af80931b4a 0x1da020c001012e)) (q (w 0x10202dc0971b4a 0x2402c80690066 0xafc0fc80068083 0x1dec3de87cd0faa) (w 0xcc02087b90f92 0x106000809700b2 0xeac02180571455 0x26004800100a6)))) (q (q (q (w 0x3e679800f09c5 0x206c271809b0121 0x1f5c407880b1032 0x111c0198009001e) (w 0xb2004c0970082 0x234c185819f028a 0x3b40488cf3055e 0x1e0440988191036)) (q (w 0x2ca404287d7101e 0xcc29e80090676 0x25c0208059088e 0x19ac40d40098002) (w 0xac3c0880b1032 0x1a3427182430546 0x51a021c09719e6 0x3d4091878d0efa))) (q (q (w 0xaa02bc00101e6 0x1e0440c881b0cd6 0xabc0218b2900ae 0xcc00484f30172) (w 0x25c0208059088e 0x1ee400340098002 0xae3de80010f92 0x10e3e687d503f2)) (q (w 0x111c02c80090f7a 0x3401980970082 0xfc42540098142 0xce0008cf309ae) (w 0x19a01fc08300e5 0x19343bf40418002 0x15e00080890862 0x10c40ce80e500a1))))) (q (q (q (q (w 0x14600080091216 0x218444c80810081 0x16644587fd10de 0xab2022c0450099) (w 0xfc42d404d8002 0x8c3d7403f9086 0x1cc6258d090022 0x464b786370a7a)) (q (w 0x27dc0418b7319b9 0x11842c9803f0022 0x2884567807b01d6 0x13400080090e52) (w 0x4629e8051008a 0x1d7c3d081071b39 0x206c0d98005159e 0x202c409880916fa))) (q (q (w 0x13400480010022 0x1dba002c051008a 0x4668485650326 0x1d40c08b17005d) (w 0x440fc8073010e 0xd2c31286330dfa 0x1ca4026853d12de 0x1440008009159e)) (q (w 0x64a008c045000a 0x2b3c56a8c310aca 0x206c35184030ebe 0x24008880d1016) (w 0x1440228001000a 0xef42ae887c800b 0xddc61282bb0216 0x1d4c49b86a1000e)))) (q (q (q (w 0x1f54424821303f2 0x2ae43e387cd192a 0x143dc87c90f7a 0x14f400085d1009a) (w 0x17da002c04500a2 0x249c422885317a6 0x1a2434286c3126e 0x14bc52581f5054a)) (q (w 0x167400582490ab2 0x9426f86fb0716 0x116c01a810913f2 0x3ac4e18a2b06a2) (w 0x46c02e8027024e 0x114028800109e2 0x175c092400b800a 0x1a8c08984f70782))) (q (q (w 0x20644048b7d1036 0x1f5c407880d1016 0x114028853d0016 0x42788601000a) (w 0x2234010884a8017 0x4643987f110d2 0x239c27d81d5028d 0x44010c1f90722)) (q (w 0xabc312863301ea 0xb044b7834b0066 0x46000853d00b2 0x25bc00b86250265) (w 0x203440c88091036 0x4400bc7d7101e 0x14005804500a2 0x12c2058c388023))))))) (q (q (q (q (q (q (w 0x164160800f01d6 0xb2007c0010a7a 0x16ac0a281410122 0x206c08980df19e6) (w 0x203440588131032 0x14f400787d7101e 0x14005804500a2 0x2a8c021400b8022)) (q (w 0x1400587bd172a 0x1604b8001008a 0x22005c2c11a15 0x12007c0011142) (w 0x15400c4005801a 0x24485819d00ae 0xe0c35740118002 0x132a00cc00101ae))) (q (q (w 0x13c0e080d507a2 0x242c218819d08f6 0x8e00080cb0012 0x324104893f0af5) (w 0x11dc48588890046 0x8e00084f30196 0x1400884f30032 0x6600086168023)) (q (w 0x4600080110079 0x1aba012c001078d 0x9e00080d70276 0x210c00380830061) (w 0x297c3f2885d1316 0x118420d887902a6 0xcc07580f501ee 0xb63a7891d0002)))) (q (q (q (w 0xbe431803b0071 0xa41de815302c9 0x1d4c2018377005a 0x1b9c42785d109c2) (w 0x13cc013802f0426 0x259c01c402d8002 0x9c4bc802d10aa 0x243c493402d89e6)) (q (w 0x12433b402f90a6 0x5ec493885b01fa 0xd65e984a10106 0x3a431480471259) (w 0x2474041817b124e 0x91a01cc74f0d86 0x145c523819b0a82 0x210c426814319be))) (q (q (w 0x54c61280391096 0xd4420d802f006a 0x3d407b846508c2 0x1a84000803301d6) (w 0x24741a586fd0426 0x200a017c74f0d86 0xe8c035403589a2 0x126c2508e150fce)) (q (w 0x54c1bb81648073 0xd401c84e10ea6 0xa42a888cd077a 0x9c06b85d1005e) (w 0x213c0048729001e 0x13cc10986e70002 0xaf44f280308053 0x10400380f501ee))))) (q (q (q (q (w 0x21c44358869034a 0x5dc01488650fd2 0x252c49b891d005a 0x401388490e9e) (w 0x44012800509e6 0x9e000894c804b 0x14ac01380190ebd 0x27c19c4027800a)) (q (w 0x30c6c240298002 0x740af813100da 0x1ca402d80df1862 0x406b880b0012) (w 0xa4279875f1036 0x44012880d004e 0x643ac4011800a 0x140088001023e))) (q (q (w 0x7609d80d08033 0x291a011c7bd0046 0x21f4359853f087a 0x325455c84f706ee) (w 0x1c246ab80230f8a 0x42c0f08631077a 0x24dc37e82bb057a 0x1f54424834b000e)) (q (w 0x643e681f9003a 0x1f243de87c70f9e 0x42e880110f72 0x7c2644007800a) (w 0x460008431014a 0x183c2b584b90c15 0x442828599022a 0x18d2008c0010862)))) (q (q (q (w 0x18cc26b84e31be2 0x136430840198696 0x20c1c987a50dba 0x1ff4448886110a2) (w 0x2c5c00ec12b10fe 0xfca00fc00101d6 0x21145df8ceb1662 0x64075801f10d6)) (q (w 0x14003874f0d86 0x17a00fc8a50022 0x1b843d080710ff2 0xd944528b7d1012) (w 0x1440a80010012 0x7c40680111016 0x419d8018803f 0x401e88a5000e))) (q (q (w 0x214404180368047 0x27246fc40259122 0x231c2ee846909fe 0x29c400d88d9150a) (w 0x1cd437386a10782 0x3dc07a86c30426 0x1d3c48e80e90582 0x211c47f84488037)) (q (w 0x6c4218bd310a6 0x84c35080e9033e 0x6e07b874f123a 0x20c0cd810d1085) (w 0xc03c401b8036 0x21c44358855108a 0x9400d88650fd2 0x18dc00c80eb01ee)))))) (q (q (q (q (q (w 0x84c4b789370d42 0x428480071092 0x2294002801f0046 0x36458c87d88033) (w 0x72c0c7818d00c6 0x202422a875f0262 0x2294250800916fa 0x1e84405800106ca)) (q (w 0x128456082fd061a 0x205440c881b1016 0x7c0118019101a 0x294200cc007000a) (w 0x2c272401b8d16 0x23a005c0830036 0x4c429186210bea 0x13941b988b913ee))) (q (q (w 0x2c6f88cdf10a2 0x924488859d0f66 0x14279800108f6 0x6400380010676) (w 0x14c032804e8017 0x4218847b0016 0x1400c84f30012 0x405c8001007a)) (q (w 0x1c00c800509e6 0x43d9801c8017 0x51c1ef401b81d6 0x1fa40d2886f11ce) (w 0xcc07a801b10ca 0xd2c31982130d42 0x40fe84f30002 0x2c0038019000a)))) (q (q (q (w 0xe4c06080128037 0x2df4404819f09c6 0x1d3c361880f0fae 0x202c40a800103fa) (w 0x20344b786371026 0x2c00c80050036 0x37c61280148027 0x226443083d70082)) (q (w 0x21fc44587fd10de 0x138a00ac2130d42 0xc446401b8c6a 0x21cc3f8885b02e2) (w 0x82001c2130d42 0x21a200ec6330002 0x3d407b801d0006 0x5416083df0036))) (q (q (w 0x84c3508849126e 0x2c009834b0c66 0x12a001c0070032 0x138c07580a900de) (w 0x1e840a081cb0122 0x3c1e68c4101be 0x1a8c3af846d0806 0x206c405801709ee)) (q (w 0x1f5c407880d1032 0x2c00982130006 0xe00380090002 0x251c3e680eb107d) (w 0x41a586330022 0x31aa004cb950f7a 0x8fc38680610be6 0x277c424821303f2))))) (q (q (w 0x1f243dc87d50056 0x1f3c3e98b950f7a 0x16ec0dc4005800a 0x360c1b284dd0c12) (w 0x9bc47340018002 0x43e681f9003a 0xd2c17e86330eb2 0x1f4c002800913be)) (w 0x1c00187bd172a 0x50800d012e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h107 h108 h112 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R (R Z2010 u111 111) u119 119),Z3222⟩,⟨⟨(R u23 Z319 23),Z4150,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u18 Z1303 18),(R Z2299 u61 61),Z3561⟩,⟨(R u107 Z542 107),(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨Z703,(R u98 Z1829 98),Z2921,Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,Z2083,Z3318⟩,⟨Z394,(R (R Z1364 u31 31) u59 59),Z2332,Z3614⟩,⟨Z597,(R Z1548 u96 96),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨(R Z749 u31 31),Z1881,Z2968,Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u24 (R u23 Z1132 23) 24),(R u34 Z2125 34),Z3422⟩,⟨(R u65 Z441 65),(R u32 Z1401 32),Z2375,Z3682⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z2719,Z3874⟩,⟨(R u32 Z793 32),(R u34 Z1910 34),Z3003,Z3967⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z4131,(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,Z1265,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3488⟩,⟨Z498,Z1452,Z2458,Z3741⟩,⟨Z654,(R u107 Z1780 107),(R u120 Z2781 120),(R Z3902 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1950 98),(R Z3096 u59 59),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z969 u87 87),(R (R Z2034 u8 8) u56 56),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z331,Z4155,Z331,Z331⟩,(R u82 Z1323 82),Z2309,Z3577⟩,⟨Z546,(R u32 Z1512 32),Z2594,Z3800⟩,⟨Z718,(R Z1850 u108 108),(R (R Z2934 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R u107 Z2093 107),Z3323⟩,⟨(R Z403 u88 88),Z1369,Z2341,Z3619⟩,⟨(R Z614 u108 108),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2673 u20 20) u56 56),Z3839⟩,⟨(R u95 Z758 95),Z1888,Z2977,Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4107,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,(R u34 Z2134 34),Z3447⟩,⟨(R u65 Z449 65),(R u32 Z1413 32),(R Z2379 u112 112),Z3691⟩,⟨Z637,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z808,(R u34 Z1918 34),Z3013,Z3973⟩⟩,⟨⟨⟨Z282,(R Z4135 u112 112),Z282,Z282⟩,Z1274,Z2235,Z3495⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u61 61),Z2499,Z3759⟩,⟨Z663,Z1791,Z2788,(R (R Z3909 u8 8) u112 112)⟩,⟨(R u82 Z906 82),Z1962,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u82 Z1010 82),Z2044,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z344,Z4160,Z344,Z344⟩,(R u82 Z1331 82),(R Z2324 u111 111),Z3589⟩,⟨(R u107 Z554 107),Z1532,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z722,Z1860,Z2948,Z3934⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R Z1072 u87 87),(R u107 Z2102 107),Z3328⟩,⟨(R u1 Z408 1),Z1375,Z2345,Z3635⟩,⟨Z618,(R u32 (R u24 Z1623 24) 32),Z2681,Z3849⟩,⟨Z777,Z1898,Z2990,Z3956⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1245,(R u98 Z2152 98),Z3456⟩,⟨Z460,Z1428,(R u63 Z2392 63),Z3704⟩,⟨Z643,Z1746,(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3071,Z3978⟩⟩,⟨⟨⟨Z293,(R Z4140 u112 112),Z293,Z293⟩,Z1283,Z2242,Z3517⟩,⟨Z517,(R u95 Z1474 95),Z2525,Z3764⟩,⟨Z667,(R u34 Z1800 34),Z2804,(R Z3913 u8 8)⟩,⟨(R u82 Z914 82),(R Z1983 u55 55),Z3177,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R Z2059 u112 112),(R u63 Z3270 63)⟩,⟨⟨Z380,Z4167,Z380,Z380⟩,Z1344,(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨Z559,Z1536,Z2623,Z3813⟩,⟨Z729,Z1872,(R (R Z2961 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4091,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R Z2115 u97 97),Z3339⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),Z2363,Z3651⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),(R u120 Z2692 120),Z3861⟩,⟨Z784,(R Z1903 u97 97),Z2995,Z3961⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,(R Z2166 u108 108),Z3463⟩,⟨Z486,Z1440,Z2446,Z3735⟩,⟨Z650,(R Z1770 u43 43),Z2753,(R Z3897 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3091,Z3984⟩⟩,⟨⟨⟨Z315,Z4144,Z315,Z315⟩,(R u18 Z1290 18),Z2281,Z3543⟩,⟨(R Z534 u43 43),(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z694,(R u34 Z1811 34),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3918⟩,⟨(R u23 Z935 23),(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,Z2011,Z3223⟩,⟨⟨(R u23 Z320 23),Z4151,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u18 Z1306 18),(R Z2300 u61 61),Z3572⟩,⟨Z543,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z715,(R u98 Z1837 98),Z2922,Z3924⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1048 u22 22),(R Z2086 u43 43),Z3319⟩,⟨(R Z400 u88 88),(R (R Z1366 u31 31) u59 59),Z2333,Z3615⟩,⟨Z605,(R u127 (R u95 Z1592 95) 127),Z2647,Z3833⟩,⟨(R Z750 u31 31),Z1882,Z2969,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4104,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u24 (R u23 Z1135 23) 24),(R u34 Z2128 34),Z3424⟩,⟨(R u65 Z443 65),Z1404,(R Z2376 u112 112),Z3684⟩,⟨Z632,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R u32 Z796 32),(R u34 Z1911 34),Z3004,Z3969⟩⟩,⟨⟨⟨Z275,Z4132,Z275,Z275⟩,Z1267,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3489⟩,⟨Z504,Z1453,Z2459,Z3747⟩,⟨Z657,(R u107 Z1781 107),(R u120 Z2782 120),(R Z3904 u8 8)⟩,⟨(R u82 Z901 82),Z1955,Z3112,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R u120 Z2040 120),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,(R u82 Z1325 82),Z2311,Z3578⟩,⟨(R u107 Z547 107),(R u32 Z1513 32),Z2597,Z3801⟩,⟨Z719,Z1852,(R (R Z2935 u59 59) u61 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,(R u107 Z2094 107),Z3324⟩,⟨(R Z404 u88 88),Z1370,Z2342,Z3620⟩,⟨(R Z615 u108 108),(R u32 (R u24 Z1617 24) 32),(R u120 Z2678 120),Z3841⟩,⟨(R u95 Z762 95),Z1892,Z2978,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,(R u34 Z2137 34),Z3449⟩,⟨(R u65 Z450 65),(R Z1418 u20 20),(R Z2381 u112 112),Z3692⟩,⟨Z638,(R u98 Z1740 98),Z2732,Z3882⟩,⟨Z814,(R u34 Z1922 34),Z3015,Z3974⟩⟩,⟨⟨⟨Z283,(R Z4136 u112 112),Z283,Z283⟩,Z1277,Z2236,Z3496⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),Z2511,Z3760⟩,⟨Z664,(R u107 Z1792 107),(R u120 Z2793 120),(R Z3910 u8 8)⟩,⟨(R u82 Z909 82),Z1971,(R (R Z3121 u108 108) u123 123),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u120 Z2047 120),(R u63 Z3265 63)⟩,⟨⟨(R Z347 u87 87),Z4161,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨(R u107 Z556 107),Z1533,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z723,Z1866,Z2958,Z3935⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,(R u82 Z1107 82),(R u107 Z2103 107),Z3333⟩,⟨(R u1 Z415 1),(R u95 Z1379 95),Z2354,Z3639⟩,⟨Z619,(R u32 (R Z1629 u31 31) 32),Z2682,Z3854⟩,⟨(R u32 Z780 32),(R Z1899 u97 97),Z2991,Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4113,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,(R u98 Z2160 98),Z3458⟩,⟨Z472,Z1429,(R u63 Z2396 63),Z3706⟩,⟨Z645,Z1752,(R Z2749 u119 119),Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3085,Z3979⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4141,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1285,Z2243,Z3524⟩,⟨Z518,(R u95 Z1475 95),(R Z2537 u97 97),Z3765⟩,⟨Z668,(R u34 Z1801 34),(R u120 Z2897 120),(R Z3915 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),Z3195,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1037 23),Z2064,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z383,Z1349,Z2329,Z3596⟩,⟨Z581,Z1545,(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨Z735,Z1874,(R (R Z2964 u123 123) u125 125),Z3940⟩⟩,⟨⟨⟨Z194,Z4093,Z194,Z194⟩,(R u82 Z1121 82),Z2117,Z3341⟩,⟨(R u1 Z423 1),Z1394,Z2364,Z3661⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),Z2697,Z3866⟩,⟨(R u32 Z787 32),(R Z1904 u97 97),Z2997,Z3962⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1256,(R u107 Z2211 107),Z3464⟩,⟨Z488,(R Z1441 u96 96),Z2448,Z3737⟩,⟨Z651,(R u107 Z1777 107),Z2761,(R Z3898 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R Z3092 u59 59),Z3985⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4147,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u18 Z1293 18),Z2285,Z3553⟩,⟨(R Z536 u43 43),(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z695,(R u34 Z1813 34),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3919⟩,⟨(R u23 Z936 23),(R Z2006 u111 111),(R Z3200 u61 61),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u87 87),Z2013,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z328,Z4152,Z328,Z328⟩,(R u82 Z1316 82),(R Z2302 u61 61),Z3574⟩,⟨Z544,Z1507,(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z716,(R u98 Z1838 98),Z2932,Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R Z2088 u43 43),Z3320⟩,⟨Z401,(R (R Z1367 u31 31) u59 59),Z2335,Z3616⟩,⟨Z612,(R u127 (R u95 Z1595 95) 127),Z2655,Z3835⟩,⟨(R u95 Z753 95),Z1886,Z2971,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4105 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1141 23),(R u34 Z2131 34),Z3441⟩,⟨(R u65 Z446 65),(R u32 Z1406 32),(R Z2377 u112 112),Z3686⟩,⟨Z633,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨Z804,(R u34 Z1916 34),Z3007,Z3971⟩⟩,⟨⟨⟨Z276,(R Z4133 u112 112),Z276,Z276⟩,Z1268,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3491⟩,⟨(R Z506 u66 66),Z1455,Z2460,Z3756⟩,⟨Z659,(R u107 Z1789 107),(R u120 Z2783 120),(R Z3906 u8 8)⟩,⟨(R u82 Z902 82),Z1958,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4041 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z2041,(R Z3229 u128 128)⟩,⟨⟨Z335,Z4157,Z335,Z335⟩,(R u82 Z1328 82),Z2320,Z3579⟩,⟨(R u107 Z548 107),(R u32 Z1516 32),Z2598,Z3803⟩,⟨Z720,Z1854,(R (R Z2938 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,(R Z1070 u87 87),Z2096,Z3325⟩,⟨(R Z405 u88 88),(R u95 Z1372 95),Z2343,Z3632⟩,⟨(R Z616 u108 108),(R u32 Z1618 32),(R u120 Z2679 120),Z3847⟩,⟨(R u95 Z767 95),Z1893,Z2981,Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4109,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,(R u98 Z2148 98),Z3451⟩,⟨(R u65 Z452 65),Z1423,(R u63 Z2385 63),Z3697⟩,⟨Z639,(R u98 Z1742 98),Z2736,Z3883⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1924 34),Z3016,Z3975⟩⟩,⟨⟨⟨Z287,(R Z4138 u112 112),Z287,Z287⟩,Z1280,Z2240,Z3500⟩,⟨Z513,(R (R Z1471 u31 31) u61 61),Z2512,Z3762⟩,⟨Z665,(R Z1795 u97 97),(R u120 Z2794 120),(R Z3911 u8 8)⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u120 Z2053 120),(R u63 Z3267 63)⟩,⟨⟨(R Z349 u87 87),Z4165,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1341,(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨(R u107 Z557 107),Z1534,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z724,Z1867,(R (R Z2959 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z186,Z4083,Z186,Z186⟩,(R u82 Z1109 82),(R u107 Z2106 107),Z3335⟩,⟨(R u1 Z417 1),Z1381,Z2361,Z3641⟩,⟨Z620,(R u34 (R u1 Z1663 1) 34),(R u120 Z2690 120),Z3858⟩,⟨Z781,(R Z1900 u97 97),Z2992,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4124 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,(R u98 Z2161 98),Z3460⟩,⟨Z478,Z1430,(R u63 Z2398 63),Z3726⟩,⟨Z646,Z1765,(R (R Z2750 u119 119) u125 125),(R Z3895 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3086,Z3980⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,Z1286,(R Z2247 u43 43),Z3536⟩,⟨Z524,(R u95 Z1476 95),(R Z2538 u97 97),Z3773⟩,⟨Z670,(R u34 Z1802 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3916 u8 8)⟩,⟨Z917,Z1985,Z3196,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1038 23),Z2070,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z384,Z1355,Z2330,Z3602⟩,⟨Z593,Z1546,(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R Z747 u31 31),Z1877,Z2965,Z3941⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4097,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1126 u88 88),(R u34 Z2119 34),Z3372⟩,⟨(R u1 Z424 1),(R u32 Z1395 32),Z2365,Z3668⟩,⟨Z628,(R u34 Z1724 34),Z2700,Z3868⟩,⟨(R u32 Z789 32),Z1905,Z2998,Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3465⟩,⟨Z489,(R Z1442 u96 96),Z2450,Z3738⟩,⟨Z652,Z1778,(R (R Z2776 u22 22) u56 56),(R Z3899 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R Z3093 u59 59),Z3986⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4148,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1297 18),Z2294,Z3559⟩,⟨Z539,Z1500,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z697,(R u98 Z1826 98),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3920⟩,⟨Z937,(R (R Z2008 u111 111) u119 119),(R Z3201 u61 61),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z966 u87 87),Z2016,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z330,Z4153,Z330,Z330⟩,(R u82 Z1319 82),Z2307,Z3575⟩,⟨(R u107 Z545 107),Z1510,(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z717,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R u107 Z2091 107),Z3321⟩,⟨(R Z402 u88 88),(R u95 Z1368 95),Z2339,Z3618⟩,⟨(R Z613 u108 108),(R u127 (R u95 Z1598 95) 127),(R (R Z2670 u20 20) u56 56),Z3837⟩,⟨(R u95 Z756 95),Z1887,Z2972,Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4106,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2132 34),Z3445⟩,⟨(R u65 Z447 65),(R u32 Z1407 32),(R Z2378 u112 112),Z3688⟩,⟨Z634,(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z805,(R u34 Z1917 34),Z3010,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z277,(R Z4134 u112 112),Z277,Z277⟩,Z1271,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3493⟩,⟨(R Z509 u66 66),Z1464,Z2488,Z3758⟩,⟨Z660,(R u107 Z1790 107),Z2787,(R Z3908 u8 8)⟩,⟨(R u82 Z903 82),Z1959,(R (R Z3119 u123 123) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R u120 Z2043 120),(R u63 Z3235 63)⟩,⟨⟨Z341,Z4159,Z341,Z341⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨(R u107 Z551 107),(R Z1525 u22 22),Z2610,Z3805⟩,⟨Z721,Z1855,Z2946,Z3933⟩⟩,⟨⟨⟨Z173,Z4063,Z173,Z173⟩,(R Z1071 u87 87),Z2100,Z3327⟩,⟨Z406,(R u95 Z1373 95),Z2344,Z3633⟩,⟨(R Z617 u108 108),(R u32 (R u24 Z1620 24) 32),(R u120 Z2680 120),Z3848⟩,⟨(R Z772 u111 111),Z1894,Z2989,Z3955⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4111,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1242,(R u98 Z2151 98),Z3452⟩,⟨Z455,Z1424,(R u63 Z2390 63),Z3703⟩,⟨Z640,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨Z830,(R u98 Z1932 98),Z3017,Z3976⟩⟩,⟨⟨⟨Z288,(R Z4139 u112 112),Z288,Z288⟩,Z1282,Z2241,Z3505⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),Z2513,Z3763⟩,⟨Z666,Z1799,(R u120 Z2795 120),(R Z3912 u8 8)⟩,⟨(R u82 Z912 82),(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1021 u88 88),(R u120 Z2056 120),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z352 u87 87),Z4166,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1343,(R Z2327 u125 125),Z3594⟩,⟨(R u107 Z558 107),Z1535,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z726,Z1868,(R (R Z2960 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4085 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),Z2109,Z3337⟩,⟨(R u1 Z420 1),(R u95 Z1384 95),Z2362,Z3644⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),(R u120 Z2691 120),Z3860⟩,⟨(R u32 Z783 32),(R Z1901 u97 97),Z2994,Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,(R u98 Z2163 98),Z3462⟩,⟨(R Z483 u2 2),Z1436,(R u63 Z2402 63),Z3733⟩,⟨Z648,(R Z1768 u43 43),(R (R Z2752 u119 119) u125 125),(R Z3896 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3087,Z3983⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4143,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1288,Z2276,Z3540⟩,⟨Z529,(R u95 Z1485 95),(R Z2539 u97 97),Z3774⟩,⟨Z671,(R u34 Z1810 34),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z3917 u8 8)⟩,⟨(R u23 Z934 23),Z1997,(R Z3198 u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4053,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1039 23),Z2074,Z3317⟩,⟨Z386,(R (R Z1363 u31 31) u59 59),Z2331,Z3613⟩,⟨Z594,(R Z1547 u96 96),(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨(R Z748 u31 31),Z1880,Z2966,Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4099,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u24 (R u23 Z1130 23) 24),(R u34 Z2122 34),Z3417⟩,⟨(R u1 Z426 1),(R u32 Z1400 32),Z2374,Z3680⟩,⟨Z630,(R u34 Z1726 34),Z2706,Z3873⟩,⟨Z790,(R u34 Z1906 34),Z3001,Z3965⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,Z1260,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3467⟩,⟨Z497,Z1447,Z2456,Z3739⟩,⟨Z653,Z1779,(R (R Z2779 u22 22) u56 56),(R Z3901 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R Z3094 u59 59),Z3991⟩⟩,⟨⟨⟨Z318,Z4149,Z318,Z318⟩,(R u18 Z1302 18),(R Z2297 u61 61),Z3560⟩,⟨Z541,(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z702,(R u98 Z1828 98),Z2912,Z3921⟩,⟨(R Z941 u20 20),(R (R Z2009 u111 111) u119 119),Z3220,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
