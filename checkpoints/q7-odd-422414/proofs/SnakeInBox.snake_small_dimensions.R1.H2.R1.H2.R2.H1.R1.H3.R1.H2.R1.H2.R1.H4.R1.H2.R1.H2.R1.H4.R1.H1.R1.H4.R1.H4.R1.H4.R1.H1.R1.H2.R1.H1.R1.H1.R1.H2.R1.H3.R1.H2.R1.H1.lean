import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (lf 3288670217) (lf 7583965201) (lf 7852630077)) (node (node (lf 2080497671) (lf 16644874360) (lf 2080497671) (lf 2080497671)) (lf 7583703087) (lf 15101239449) (lf 3391803)) (node (lf 47832447049751) (lf 136901614182553) (lf 123709823778976) (lf 3375473)) (node (lf 17044242358287) (lf 117661167575174) (lf 129758144512170) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 63227757748243) (lf 3416479)) (node (lf 97316511015049) (lf 63225878454323) (lf 12765570287405265141786) (lf 3342661)) (node (lf 153933305790472) (lf 846779546229620890) (lf 1941733) (lf 3539321)) (node (lf 88521223381137) (lf 6107537483) (lf 62129722695761) (lf 95668115193886))) (node (node (node (lf 900812294652559497) (lf 119861129461846) (lf 900812294652559497) (lf 900812294652559497)) (lf 1417261) (lf 7852433491) (lf 3408159)) (node (lf 5570453523) (lf 1482805) (lf 6510321741) (lf 3359067)) (node (lf 50029859659787) (lf 1532063) (lf 1908841) (lf 85771570872336)) (node (lf 1384611) (lf 6241787981) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 9887797121270329483274) (lf 136354072559706) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 12617996332616565440534) (lf 3359023)) (node (lf 954862087250813074) (lf 30239992635415) (lf 6510338135) (lf 3359079)) (node (lf 120407194820747) (lf 1876169) (lf 136905372803273) (lf 85772107743256)) (node (lf 56628003266567) (lf 6376005647) (lf 8121131093) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 119858981978166) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 132505178579089) (lf 208914994790460)) (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 7583703081) (lf 16711950489) (lf 3350935)) (node (lf 118207768879251) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 88521357615255) (lf 7047028807) (lf 7584194667) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 120410953392339) (lf 3547567)) (node (lf 7674566190327676371080) (lf 92484965266054652776169490) (lf 120960977617050) (lf 3490127)) (node (lf 12416393365) (lf 4094124061) (lf 1612345848116297798) (lf 3391869)) (node (lf 725166411895472272) (lf 7181262859) (lf 1657386792527724592) (lf 117658348077086))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 16443416787) (lf 3522847)) (node (lf 12013723795) (lf 7852236853) (lf 123709890977997) (lf 3490139)) (node (lf 87421711769747) (lf 102266796621982) (lf 66527500755017) (lf 100065222246416)) (node (lf 1482921) (lf 15906480331) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 918828891648401546) (lf 128657893703776) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 118211661586583) (lf 3506479)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 778331) (lf 3539303)) (node (lf 6862900449933387776138) (lf 125358554317000) (lf 9150634525732254580904) (lf 102264782405656)) (node (lf 127005338443943) (lf 1504253957957566534) (lf 134706483601589) (lf 100067235512366)))) (node (node (node (node (lf 89070240874630) (lf 126456051843126) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 132506252353681) (lf 3162371)) (node (node (lf 783713206245908618) (lf 133057014022256) (lf 783713206245908618) (lf 783713206245908618)) (lf 132503030849705) (lf 1117010369560772760) (lf 3473729)) (node (lf 118208171532435) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3539315)) (node (lf 10671546511) (lf 1646791) (lf 7584194605) (lf 15369207836))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 133605361377491) (lf 3277079)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 1810525) (lf 3293523)) (node (lf 17044376608787) (lf 4094074909) (lf 128108608643271) (lf 3359103)) (node (lf 352291) (lf 129206375243915) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 1745045) (lf 3309861)) (node (lf 14161436819) (lf 16443154611) (lf 123709890928797) (lf 3440993)) (node (lf 102814874558611) (lf 2621488) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 1876149) (lf 14027432077) (lf 134156727894194) (lf 15033172003))) (node (node (node (lf 1140973575) (lf 15435874405) (lf 1140973575) (lf 1140973575)) (lf 11879702699) (lf 14430150809) (lf 3309875)) (node (lf 30238247673863) (lf 12282290327) (lf 778271) (lf 3342697)) (node (lf 121506572230797) (lf 56630687899719) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 127005875364007) (lf 1504253957554880526) (lf 206716307144808) (lf 119858445107246)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 50033618231379) (lf 3285391)) (node (lf 44533509398537) (lf 797232803100295312) (lf 50033349713947) (lf 3178821)) (node (lf 6715326495144419672198) (lf 12550824107) (lf 893029) (lf 3424633)) (node (lf 123705863954589) (lf 1908937) (lf 132507057627309) (lf 133051376877596))) (node (node (node (lf 92919001325703) (lf 15704342595) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 981902380739747986) (lf 3522841)) (node (lf 3422740499) (lf 133603213598867) (lf 6241869909) (lf 3424599)) (node (lf 50031738724379) (lf 103916399665309) (lf 127558852821158) (lf 3473791)) (node (lf 1400995) (lf 128656552321162) (lf 1085497268139327664) (lf 133051511095326))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 1761367) (lf 3162411)) (node (lf 99516339626131) (lf 16443220149) (lf 1008927827197264028) (lf 3162467)) (node (lf 120409073885339) (lf 811075) (lf 132506789404873) (lf 128652524994576)) (node (lf 56628003282983) (lf 8707854109071898132620) (lf 2007157) (lf 15704342563))) (node (node (node (lf 25840603750411) (lf 16108003440) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 16711868617) (lf 3473719)) (node (lf 47830836371475) (lf 101717107875993) (lf 1585320401457348688) (lf 3457387)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 130307900334251) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 16712114409) (lf 126455514972206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102266795671606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 62128917192777) (lf 7852499005)) (node (node (lf 3154239495) (lf 128658296356966) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 16711852185) (lf 3440955)) (node (lf 47832446984199) (lf 833265998702641304) (lf 1859683) (lf 3457393)) (node (lf 1288081172555055126) (lf 126457260597382) (lf 129758144315562) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 102157552558725185994768402) (lf 3449251)) (node (lf 114910844559501) (lf 32439284424723) (lf 121510733439179) (lf 3244363)) (node (lf 101715094462601) (lf 1548349) (lf 2007269) (lf 3187075)) (node (lf 123705863938201) (lf 7181279307) (lf 62129454063665) (lf 100066161770526))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 7852499029) (lf 3440927)) (node (lf 12013707411) (lf 4094074931) (lf 53332555702301) (lf 3391835)) (node (lf 50031738740763) (lf 1499311) (lf 66528037642343) (lf 86871082516496)) (node (lf 1417379) (lf 7315628109) (lf 1666395641519685682) (lf 12215148598))) (node (node (node (lf 86321394720907) (lf 15033213024) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 14430134471) (lf 3408175)) (node (lf 1237015) (lf 170427993702438) (lf 794719) (lf 3424615)) (node (lf 120409073901723) (lf 1745101) (lf 136905372803241) (lf 86871619387416)) (node (lf 56628540137479) (lf 6375956551) (lf 8121131061) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 132506252353737) (lf 208914994659388)) (node (node (lf 87420906365063) (lf 131957099724906) (lf 87420906365063) (lf 87420906365063)) (lf 7583703057) (lf 16711753881) (lf 3375425)) (node (lf 118208171548823) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 10805829787) (lf 7047094345) (lf 7315742797) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 3383707)) (node (lf 7674638247921714299016) (lf 92487031319405306755432466) (lf 120960977551514) (lf 3539279)) (node (lf 12416393353) (lf 499771) (lf 1612345848116297766) (lf 3416479)) (node (lf 1008894837821505688) (lf 99740291233316286277107722) (lf 1657386792259289136) (lf 119857371365406))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 14295916693) (lf 3178789)) (node (lf 14161207443) (lf 12416622771) (lf 123709890977949) (lf 3318163)) (node (lf 87421711769739) (lf 21475328048) (lf 66527500754985) (lf 102264245534736)) (node (lf 1876137) (lf 13758980237) (lf 134706483585203) (lf 14362632278))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 118211594469526) (lf 3522863)) (node (lf 17044108140551) (lf 12282388647) (lf 6376087583) (lf 3178857)) (node (lf 1286173) (lf 1630279) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 100616656707719) (lf 12322848423588385046542) (lf 1103514964915290292) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 1008921229187940496) (lf 3187075)) (node (node (lf 783713206245908614) (lf 136355548954736) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849681) (lf 1117015867118911640) (lf 3506497)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 1089999767986790562) (lf 3252619)) (node (lf 720663361889681550) (lf 15638012103) (lf 132507057873101) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 120410953375891) (lf 3375385)) (node (lf 1204243) (lf 133602810945683) (lf 53332555817045) (lf 3342675)) (node (lf 17044376608779) (lf 499765) (lf 128108608643239) (lf 3383707)) (node (lf 417827) (lf 129207314768011) (lf 132506990739632) (lf 126454441230366))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 16443482325) (lf 3326245)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 123709890863261) (lf 3490145)) (node (lf 120407060603027) (lf 581699) (lf 108807751456828358694338600) (lf 123154966773776)) (node (lf 1026919682631073954) (lf 15906611405) (lf 134156727763122) (lf 15033720928))) (node (node (node (lf 25840603766799) (lf 15436914790) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 15101255881) (lf 3359031)) (node (lf 47830433718279) (lf 828762948696850582) (lf 1843297) (lf 3359083)) (node (lf 6936696433977169445004) (lf 6912925767) (lf 1630362445917274154) (lf 10201374744)) (node (lf 127005338427527) (lf 1712209) (lf 206716307144808) (lf 123156980039726)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 63227757764691) (lf 3293443)) (node (lf 10035389090457605750792) (lf 1466419) (lf 12765570287955625001034) (lf 3227973)) (node (lf 7895918115861830975622) (lf 12550824091) (lf 958565) (lf 3449251)) (node (lf 88521357598865) (lf 1646729) (lf 1067481769849749676) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 1089988771796639890) (lf 3244315)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 6241869853) (lf 3473751)) (node (lf 32437673615379) (lf 103916399599773) (lf 1044962122311188646) (lf 3506559)) (node (lf 1466531) (lf 1679437) (lf 1990771) (lf 136350046027806))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 1540282755446358086) (lf 3244331)) (node (lf 117108525670547) (lf 16443154581) (lf 995415378645057692) (lf 3260771)) (node (lf 102815008776339) (lf 11953940565911115726914) (lf 132506789404841) (lf 131951059927056)) (node (lf 56628540153895) (lf 5436432455) (lf 8121131123) (lf 15704809578))) (node (node (node (lf 2080497675) (lf 16241279077) (lf 2080497675) (lf 2080497675)) (lf 3288719405) (lf 14430052505) (lf 3506487)) (node (lf 47832446984211) (lf 136901614297257) (lf 193520556818512) (lf 3506539)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 130307900137643) (lf 131951596797976)) (node (lf 1384489) (lf 7583965257) (lf 16712016057) (lf 128654538260526))))) (node (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 132506252353741) (lf 7315628093)) (node (node (lf 3154370575) (lf 131956831289446) (lf 3154370575) (lf 3154370575)) (lf 7583703085) (lf 16711950537) (lf 3506491)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 63229100089443) (lf 3482023)) (node (lf 1288081172555055118) (lf 1646665) (lf 129207784521898) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 102158438002440724053245970) (lf 3482023)) (node (lf 114910844690577) (lf 63225878470707) (lf 120960977617098) (lf 3359055)) (node (lf 10805780629) (lf 4094124085) (lf 1892455) (lf 3219847)) (node (lf 123705863938193) (lf 7181393995) (lf 1657386792527921232) (lf 102265185058846))) (node (node (node (lf 1812062219) (lf 14362124374) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 1745107) (lf 3473695)) (node (lf 14161191059) (lf 7852171315) (lf 6510321693) (lf 3440987)) (node (lf 85231410240267290920763402) (lf 1499295) (lf 62129454243913) (lf 10939924496)) (node (lf 1482915) (lf 14027432139) (lf 1666395090623021106) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 15369764960) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 14430134423) (lf 3440943)) (node (lf 17044108140563) (lf 170427993702422) (lf 6510338079) (lf 3457383)) (node (lf 120409073868947) (lf 1876173) (lf 132506789159081) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 5033746447) (lf 136905641320661) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 12214640694) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 123709085524113) (lf 208914457788476)) (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 1117015867253227720) (lf 3408193)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 133606435250403) (lf 3391859)) (node (lf 10805829783) (lf 7047028745) (lf 7315742765) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 3178765)) (node (lf 7674638256168252850316) (lf 133602945179827) (lf 990912328639266970) (lf 3162451)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 1612345848116068390) (lf 3473789)) (node (lf 1008894837821472912) (lf 129207314784459) (lf 132507057856721) (lf 123155906297886))) (node (node (node (lf 5033385995) (lf 131955757547606) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 1810645) (lf 3195173)) (node (lf 12013756563) (lf 12685058227) (lf 121510733455517) (lf 3375457)) (node (lf 102815008792731) (lf 2621500) (lf 66528037642313) (lf 9664225296)) (node (lf 1482925) (lf 14832771277) (lf 133605898215603) (lf 14630469667))) (node (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 1360112928808026126) (lf 15101255893) (lf 3162419)) (node (lf 30238650343447) (lf 12282388631) (lf 778327) (lf 3211625)) (node (lf 10478164998020038557708) (lf 5839069255) (lf 1925227) (lf 117657945423896)) (node (lf 127005875314855) (lf 1504253957957566478) (lf 1117027413064843444) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 131953610063926) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 1080978823225868432) (lf 3227907)) (node (node (lf 783713206178758790) (lf 136355683172466) (lf 783713206178758790) (lf 783713206178758790)) (lf 132503030833297) (lf 1794139) (lf 3522881)) (node (lf 118208171532423) (lf 12685107379) (lf 827491) (lf 3375481)) (node (lf 88521357631641) (lf 1712329) (lf 132507057873069) (lf 128653330300956))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204227498123) (lf 133605092909203) (lf 3424537)) (node (lf 1812111379) (lf 133603213631667) (lf 53332555817037) (lf 3359063)) (node (lf 32437673631771) (lf 499757) (lf 127008828350631) (lf 3408255)) (node (lf 811043) (lf 128657491853515) (lf 132506990543024) (lf 128653464518686))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 14832803989) (lf 3162407)) (node (lf 46732801187861) (lf 16443187381) (lf 1008927827197329612) (lf 3514795)) (node (lf 102814874558603) (lf 614467) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 1368103) (lf 14832738445) (lf 1099011914909499570) (lf 15435874339))) (node (node (node (lf 2080514063) (lf 15705350250) (lf 2080514063) (lf 2080514063)) (lf 97318524477583) (lf 16711950551) (lf 3408183)) (node (lf 47832447000599) (lf 101717107974297) (lf 1585320401457348688) (lf 3391851)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 1630361895557480490) (lf 15369175064)) (node (lf 127005875298439) (lf 6510223437) (lf 25233924212) (lf 11677769774)))) (node (node (node (node (lf 4764852231) (lf 117660227125306) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 63228026216531) (lf 3326211)) (node (lf 97316511015053) (lf 32439284441139) (lf 12765570287955625000986) (lf 3260741)) (node (lf 1253401) (lf 12550758555) (lf 1876195) (lf 3473785)) (node (lf 123705863954585) (lf 15638012041) (lf 1080994217999302828) (lf 10603487262))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 1744981) (lf 3490077)) (node (lf 3422773267) (lf 8929061901273753084066) (lf 6510321749) (lf 3490135)) (node (lf 50029859659795) (lf 1532087) (lf 127558852591782) (lf 3539327)) (node (lf 1859747) (lf 5436448843) (lf 64329148555315) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 1540282755446358038) (lf 3309867)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 1008927826794610844) (lf 3309923)) (node (lf 120407194820755) (lf 1679561) (lf 136904835915977) (lf 133050571571216)) (node (lf 30239724199943) (lf 5436432399) (lf 7852679253) (lf 16107044899))) (node (node (node (lf 3154239499) (lf 16242221170) (lf 3154239499) (lf 3154239499)) (lf 3288719401) (lf 16711868569) (lf 3522871)) (node (lf 30238650327047) (lf 136901614297241) (lf 15101305041) (lf 3539307)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 129207851638955) (lf 133051108442136)) (node (lf 3288670247) (lf 7584096337) (lf 136905574121656) (lf 131953073193006))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 123709085556881) (lf 208914994790492)) (node (node (lf 87420906365067) (lf 133056342933606) (lf 87420906365067) (lf 87420906365067)) (lf 3288670225) (lf 15101141145) (lf 3522875)) (node (lf 87421443301523) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 1288081172555022350) (lf 5436416071) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 102158438020455122562727954) (lf 3514795)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 990912328639266970) (lf 3457359)) (node (lf 10268876937) (lf 4094124077) (lf 56631493189671) (lf 3375485)) (node (lf 123705863905425) (lf 6107521035) (lf 1657386792527921200) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 15369683030) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 14832804051) (lf 3490079)) (node (lf 10403111059) (lf 4094074901) (lf 123709890978005) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 1433759) (lf 62129454243881) (lf 95667175669776)) (node (lf 1417385) (lf 14832738507) (lf 134706483716307) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 14430036119) (lf 3457327)) (node (lf 30238247673875) (lf 170427993604118) (lf 6376087639) (lf 3506535)) (node (lf 120409073868939) (lf 1876181) (lf 8855486620552901755048) (lf 100065759117336)) (node (lf 88859811120682653817520134) (lf 6375923727) (lf 136905641320629) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 15369420854) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 132505178546321) (lf 3129438)) (node (node (lf 783705509597364358) (lf 136355146301546) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524493969) (lf 1008923978503880856) (lf 3440961)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 1053968771944571042) (lf 3424627)) (node (lf 10671579287) (lf 14027399367) (lf 7584194637) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 133605361361107) (lf 3375377)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 120410617757850) (lf 3277139)) (node (lf 1269787) (lf 4094124061) (lf 1612345298024710182) (lf 3539325)) (node (lf 319523) (lf 120410282221707) (lf 132507057856689) (lf 10604027934))) (node (node (node (lf 9597722763) (lf 133055269191766) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 2007253) (lf 3260709)) (node (lf 14161240211) (lf 12148170901) (lf 121510733389981) (lf 3408225)) (node (lf 120407194837147) (lf 21475328048) (lf 66528037642281) (lf 117657408552976)) (node (lf 1876141) (lf 15906513101) (lf 134156727894226) (lf 14631067738))) (node (node (node (lf 17043571204103) (lf 136354475212896) (lf 17043571204103) (lf 17043571204103)) (lf 97318524510375) (lf 16711868629) (lf 3277107)) (node (lf 47830836387863) (lf 100617327796375) (lf 6376054815) (lf 3309929)) (node (lf 121506840682651) (lf 6912811079) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 127004935774343) (lf 1504253957957533710) (lf 2039929) (lf 117659421818926)))) (node (node (node (node (lf 1543577607) (lf 133053121708086) (lf 1543577607) (lf 1543577607)) (lf 15637749897) (lf 1728595) (lf 3260675)) (node (lf 1187857) (lf 132503030800529) (lf 51133398278171) (lf 3547567)) (node (lf 118209782145159) (lf 12685107371) (lf 860261) (lf 3408249)) (node (lf 88521357631633) (lf 15638077641) (lf 130307900154029) (lf 131951865233436))) (node (node (node (lf 84122371432583) (lf 15435874371) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 133605361344659) (lf 3490073)) (node (lf 1812127763) (lf 133602945163411) (lf 6510321755) (lf 3408215)) (node (lf 50029859676187) (lf 499741) (lf 127558852821190) (lf 3441023)) (node (lf 1368227) (lf 119860459298954) (lf 132506722107568) (lf 131951999451166))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 16443416725) (lf 3309863)) (node (lf 86321931657363) (lf 12685058197) (lf 1008927827197329564) (lf 3539297)) (node (lf 120407060603019) (lf 680003) (lf 136905372803303) (lf 126453501706256)) (node (lf 30239724216359) (lf 15906480269) (lf 133605831098546) (lf 15436374118))) (node (node (node (lf 3154255887) (lf 16107044965) (lf 3154255887) (lf 3154255887)) (lf 11745452199) (lf 15101255833) (lf 3424567)) (node (lf 30238650327059) (lf 136901614297269) (lf 193520556818524) (lf 3441003)) (node (lf 8117414157133615939732) (lf 6912794631) (lf 130307900334283) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 7583965261) (lf 25233924200) (lf 15369355310)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 50033618214931) (lf 3350935)) (node (lf 114908697059469) (lf 63225610018867) (lf 12765570287955624935450) (lf 3293509)) (node (lf 153933305790484) (lf 102816351084699) (lf 1908965) (lf 3506553)) (node (lf 123705863954577) (lf 1663051) (lf 1974385) (lf 10940039198))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 6241820755) (lf 3359007)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 53332555767837) (lf 3539287)) (node (lf 32437673615371) (lf 1532079) (lf 127008761233574) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1666395641519816786) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 133055537627226) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 1540282755446259734) (lf 3326251)) (node (lf 117108525703317) (lf 1499191) (lf 6510338139) (lf 3342691)) (node (lf 102815008776331) (lf 1745097) (lf 136904835915945) (lf 136349106503696)) (node (lf 56628540203047) (lf 5436399631) (lf 7852679221) (lf 16107462768))) (node (node (node (lf 25840603750407) (lf 16643981413) (lf 25840603750407) (lf 25840603750407)) (lf 3288719377) (lf 16711950549) (lf 3359035)) (node (lf 47830836371463) (lf 136901614280857) (lf 15101206689) (lf 3285391)) (node (lf 1302559) (lf 127008023044231) (lf 129758144512202) (lf 136349643374616)) (node (lf 7046766631) (lf 6510223377) (lf 7852630109) (lf 133052584837166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225e14582810e8d 0x22661fe84e307d1 0x1b8244dc39506d1 0x227634586e18e66) (w 0x1a2c31fc7330c7d 0x1992450c183113f 0x1ccc34548a38e36 0x229e44f834e914b)) (q (w 0x1a52454c1430305 0x22ae1a886958c52 0x191c1a886270d25 0x22be38d8718915b) (w 0xd442f988b18d1e 0x22d614583509167 0x14da45bc1431041 0x11ec1b448b98a1a))) (q (q (w 0x22ee399866088f7 0x13ec38c871b0da1 0x139427d47198bea 0x22fe2a185f0917b) (w 0x61c460c63f0d99 0x18ac398860e9187 0x231e3998730918b 0x13ec464c60f0d9a)) (q (w 0x2336399867e9197 0x14bc467c6250dc9 0x231e463871491a3 0x1c542f948d38c1e) (w 0x1986452866091ab 0x226a46bc20b0ad5 0x1ccc380489b878a 0x236e314864891b3)))) (q (q (q (w 0x77c13348dd830a 0x238645d870091bf 0x183a471c28106a1 0x18a439e48e58e76) (w 0x1912473c6490c1e 0x1e5a474c6670e0a 0xca43c648eb8652 0x8dc3d248ed869a)) (q (w 0x50c0c248ef8f42 0x23ce111826891e3 0x23d60dd82b90021 0xd2a336c7230cd9) (w 0xb542f648f78656 0x99c33088f685ab 0x182247dc28111f3 0x61247ec5e3065a))) (q (q (w 0x3b40c348ff91d2 0xb2e16582ba9203 0x226a481c8cd0d15 0x12a42808905888a) (w 0x7c429c49078956 0xd3c44f81869213 0x24360d187ac9217 0x1c9a487c7cb0021)) (q (w 0xbe409649118c56 0x245636a86d29227 0x1c1435349178d26 0x1aa248dc7391233) (w 0x247633486a98daa 0x1a3248fc6230ced 0x1eaa490c7290e56 0x55c008492389ce))))) (q (q (q (q (w 0x1ccc360492582a6 0x1a12494c6cd124f 0x1cac340492b8c4e 0x1b22496c6410d03) (w 0x249440f492b9256 0x1f3c00849258f8e 0x5640a881550f9f 0x249c3934925924a)) (q (w 0x1f4e3e98010925f 0x1a823e3c7c70021 0x24c6329835b0c3e 0x11ea499c7370c1d) (w 0x13b4420447b88e2 0x1894333493589d2 0x24e6348826b126f 0x24ee27184ed1085))) (q (q (w 0x1ea249ec8bb0e4d 0x19ca49fc4f109da 0x22c42fa46738e66 0xb9c339868a9283) (w 0xb9c313867a9287 0x1c6c35c467b8c8e 0x117c4a3c643128b 0x252e39986b49293)) (q (w 0x1f0c008494d8e2a 0x199c38287388f87 0x253e13586678c1e 0x1b32335c6290cd5) (w 0x1cac39449519296 0x189e313864692a7 0x193c15586190cdd 0x211c3e581d28c33)))) (q (q (q (w 0x193e34c835a8c8f 0x187e0df861f0ca5 0x19d2329c2370b05 0x16400847cb8d02) (w 0x255e286858092ab 0x1a924acc939069d 0x2576366895b8e66 0x19124afc72b0d85)) (q (w 0x258e1f789619232 0x259642685571091 0x61a33bc8a30ced 0x13c43d048a39292) (w 0x248e49187a892cf 0x248c27784eb1081 0xd3c45287309247 0x25ae19b89698c1e))) (q (q (w 0x25b641383290f25 0x1eea4b7c3370f05 0x22b40c3497189e2 0x25ce3df8010915b) (w 0x1ee44bac5050f69 0x147429185ce92ef 0x9ac474818692f3 0x7e60db81f892f7)) (q (w 0x25f6102820b0b6d 0x61a39dc6d50e75 0xe642db497f91ce 0x18943814981872a) (w 0x14841e7859c9307 0x261e39986f2930b 0x88c18849898e2a 0x9fc1a8498b865e)))))) (q (q (q (q (q (w 0x9fc49c8350931b 0x263e20b84ae9273 0x169a4c8c4f10f59 0x1c6c387499391c2) (w 0x265e2748852932b 0x1a2c4ccc7330e15 0x1bce45286f29337 0x1c9a452c1df1271)) (q (w 0x2444385499d930e 0x1c542fb470b8c16 0x14842cd49118c56 0xd34481830e933f) (w 0x9b433b82e29343 0x19de33b826c9347 0x268e15282231345 0x192c4d2c7230c21))) (q (q (w 0x8944d3c1bf0006 0x15042f949a9843e 0x26b627188689357 0x1c324d7c5db0f75) (w 0x138c4c8470d8e56 0x26c64cc87149323 0x19861348661069d 0xa4d9c27f0656)) (q (w 0x1822308c6130c22 0x176c2e146138bb2 0xd344818310936b 0x21b24dbc32b1207) (w 0x138c40549b989c6 0x26f6271886e9377 0x265a4dfc1630951 0x18a4343499789c6)))) (q (q (q (w 0x2706281857e8c53 0x14424e1c1df0a5d 0x19e2288c1bd0a3a 0x16c2c249c58c4a) (w 0x15c2c249c780b2 0x150c2fb405580aa 0x236646c86a49393 0x2682312c6250d21)) (q (w 0x189438149cb8652 0x1c0e2d483510c4b 0x272a3e5c7cb05c5 0xa942e249cb854a) (w 0x273e0b284a8939b 0x1b924e8c7050df1 0x271629782e3138a 0x1bd24e9c2a5061d))) (q (q (w 0x138c3e949d58e56 0x1c3c38d86f693af 0x2766314830c8e1f 0x14ea470c8e104d1) (w 0x138c433453b83aa 0x27760ef82e293b7 0x1ab24efc5870b61 0x278634c86ad8e46)) (q (w 0x278e3fe827f0eb5 0x278a4f2c25f0502 0x162430649e3912e 0x252e4a5870093cf) (w 0x1b8c2ba83e30a5d 0x199431086230dea 0x1414111826d0cc6 0x188621884ae87c7))))) (q (q (q (q (w 0x1b8a311c5890b51 0x264c13546638e36 0x1bd626483688dc7 0xe544c9c44d06d1) (w 0xe441c149e9879a 0x27b61e384a893d7 0x16c42da82110ad1 0x11b4239836893df)) (q (w 0x27ce0cc850093e3 0xda24fac48506d1 0x26c42fa49f78722 0x17d44d885c293f3) (w 0x131c37a49fb8bb6 0xcbc38585c28deb 0x23842d445c3854a 0x9a449e860c8e17))) (q (q (w 0x215a470c2230b12 0x1c9c306493d89d2 0x269434c462b8c56 0x269a4d2c35b0006) (w 0x21824fec29d0546 0x70400849ff89d2 0x280620583688383 0x211a501c5030ba1)) (q (w 0x24c40df4a0589da 0x281e1ca85009263 0xc3a504c4ed0fdd 0x139c3f84a0b8c52) (w 0x14742874a0d8fde 0x283e27187f28a1f 0x1362508c3910701 0x1c1a26bc4d706c6)))) (q (q (q (w 0x114c2e744d98daa 0x284e21784a90e0f 0x285628683730ff1 0x6fa50bc39108d5) (w 0xf5405546198c32 0x27b42574a19879a 0x13bc077818293db 0x287619783109437)) (q (w 0x61250fc72b0c81 0x24b6195830f125a 0x231e30788c70be9 0x232427b4a218bb6) (w 0x288e4af87349193 0x12dc512c60f0936 0xe9c4d24a2789be 0x14342e743a18742))) (q (q (w 0x129402d83b89453 0xcdc1a64a2b8952 0x25064a0834c945b 0x1b022cdc3d30b35) (w 0x28c624d8a2f8c56 0x173c2a085d90be1 0x16242b74a338a6e 0x28de2ab85b6946b)) (q (w 0x117c51cc95109f5 0x1b0e50f86c29477 0x287e20f84191349 0x1c1451ec7390c1d) (w 0x12041b446e58dca 0x15042db4a3f890e 0x290e2fb82791483 0x11fc4fa4a4586a2))))))) (q (q (q (q (q (q (w 0x28062028a0093eb 0x291e1d28137093d 0x16dc2d882570b35 0x1be438286c69493) (w 0x1be61d285750936 0x26042d9859906d1 0x230646084fa9497 0x293603a83ff030a)) (q (w 0xeda527c1350305 0xfa528c3690852 0x8e05880ad0046 0x1b4a529c4b7093d) (w 0xa242d344d989b2 0x295e15a85d094ab 0x15162a284030b49 0x295252cc3fd0b51))) (q (q (w 0xff427c4a558a9e 0x13ec4ae83e894b7 0x11744a3818694bb 0x2306460818294bf) (w 0x252608089490305 0x13ea530c55b0a71 0x5ec3c14a6387f2 0x181c30484bb0646)) (q (w 0x183c39d86bc94cb 0x22a2533c45f0e77 0x1b3c27b4a6991ce 0x29ae39a860e8d9f) (w 0x2322536c4c51191 0x1cac39a4a6f896e 0x181c39ac60f0e52 0x1a86350835a94e3)))) (q (q (q (w 0x74c2ce81ef14c1 0x29ce019853894c3 0x150c372c6e50a51 0x24843064a758ffa) (w 0x29de19587ea9243 0x299a53cc6d50d79 0xcac3154a7b8202 0xd0430787eb0e62)) (q (w 0x8ec47a462b8f42 0xcac505873c94fb 0x1fac307862b092e 0x1b5435e834108b6) (w 0xa6c53d87a111ca 0x161c3f4844f0ba6 0x125e3fc837309d2 0x282a315ca750ff1))) (q (q (w 0x1e8439e81430656 0x8f2505c3450c1e 0x1cf253ac2bb0016 0x183c1898a7f8c52) (w 0x2a0e1a087a09503 0x15dc542c44f0b9d 0x2a2634a8a2c950f 0x1cf433ec6970cf9)) (q (w 0x3d4545c60f05ca 0x27c453787f2951b 0x1fcc26f83630fee 0x2a3e1b187f713e2) (w 0xad4505ca0b0fd5 0x113c2e9829b1523 0x125c3f88a8f141a 0x125e3f88a8f0fde))))) (q (q (q (q (w 0x29de3d0834114ed 0x1292547c32f061d 0x125e5438497089a 0x2a1e2d284d909e9) (w 0x2a1218fc31f0479 0x125e24b8a938a1a 0x13d254ac3810a6d 0x2a5e39887330d9a)) (q (w 0x2a6e1fe8a998c1e 0x2a7625b84df0ffa 0x1fdc24b83690b26 0x299e07a8a66953f) (w 0xdcc5488aa18fd2 0x11d424487ef0eca 0x2a8e14d84e90ff2 0x244630789110e61))) (q (q (w 0x2a8c4008aa58a86 0x1fcc27487f90ffa 0x1fdc1b48593153e 0x3bc4544aa3892e) (w 0x1a5c3f587a10c92 0x2a8439e833d068a 0x12241b987650c1e 0x192627484750fde)) (q (w 0x2004469c8d3117d 0x2a8c2e985d90c92 0x164c3fc87fd09d2 0x1fcc3fb849706d2) (w 0x16418f4a9f953e 0x2a7c25287f0863f 0x125c1b483d30792 0x29f453a4a9f8fee)))) (q (q (q (w 0x14dc29c803303da 0xb440e985ed0abe 0x14342e785d70b0a 0xda41e48597153e) (w 0x125e3fb87bf092e 0x1fca53ac44506d1 0x252c22d4a9f953a 0x164c53a494b8b4a)) (q (w 0x125c3fb8a9f1543 0x138451c845a953f 0x4040c14a3987fa 0x1ff41b98a389547) (w 0x1fcc21887ef0ff2 0x10bc1b48593082e 0x1fdc24b8a9f0fe2 0x2a7e39d845a9473))) (q (q (w 0x105c553ca0906e6 0x125c51c84750fde 0x13a44884a398ff2 0x150c21887f11553) (w 0x1a62555c7f90ffa 0x142c1ad86d90e46 0x22fc29483fb0bc2 0x1c0438a86e70b4a)) (q (w 0x1ad435e87330daa 0x28241b9854308b6 0x1fb41dd8aab0fde 0x15b42dd87f50f7a) (w 0x1ff424b84170b0e 0x1a663fc8a391002 0x1a6435ec7f714e9 0x125c3fb8aa1092e)))))) (q (q (q (q (q (w 0x28e62a185288d33 0x29d6368894508b9 0x179c1b4859703a5 0x8f42c24aa18892) (w 0x157c0f685389557 0x179c15685d0955b 0x1ca439586ce955f 0x137c25b86070d9f)) (q (w 0x10dc4aa84aa9563 0x16140f78ab10fe2 0x157c1e483d30a72 0x17642248aa106d2) (w 0x125c2c387f70f7e 0x14da0f7c6990a1a 0xff4543854108c6 0x174406885870872))) (q (q (w 0x125c34c850d03de 0x1ccc3668a5a92ab 0x16141cf849b0d82 0x25541b1859d04a6) (w 0x1fdc24a84df096e 0x1a642868497082e 0xc7c25546c18ffa 0xf241e985970b0a)) (q (w 0xc7e286842f06d2 0x7bc36085d10fe2 0x1fdc24b86990a1a 0x1c54a41ef8f7e) (w 0x112455084390abe 0x125434c850d0f7e 0x1b063fb849708ea 0x3444aac4450871)))) (q (q (q (w 0x143424a86c10ba2 0x7bc3f984750d32 0xc7411e41ef892e 0x165c2c284ab00b2) (w 0x10bc1b483c907a6 0x1fdc3df81ef0fe2 0x7be34c850d092e 0xe0234dc69b06b5)) (q (w 0x14dc360c5390066 0x2a560e3856b150f 0x235e29b88d70a7d 0x3142e885d914c9) (w 0xf4c1eb80cf01a2 0x161c3fb83690872 0x125434c850d092e 0x2a86231849694cb))) (q (q (w 0x1ca439586b708b5 0xdac24b841714ca 0x2a8424a8a0d0fde 0x1a643fb850d11ae) (w 0x2a542ce46b783de 0x235c55086b706c6 0x7bc34c87f70a1a 0x442b58a728d6f)) (q (w 0x12ac2f680590392 0xf241e985d10b0a 0x10bc21b8369063e 0x7bc46b86b70fe2) (w 0x143424b87f70f7e 0xedc55541ef8d32 0xe040fb853e863f 0xab4158831f000a))))) (q (q (q (q (w 0x1434543855b03a6 0x10bc21584490ba2 0x7bc2ca859306d2 0x143424b87f70f7e) (w 0x50c53b41ef8d32 0xc4e1868313063f 0x86c18e8a1d0fd5 0x1b4c36a86850b06)) (q (w 0x1e0c50783fd09ea 0x4bc25284b1099e 0x2a743f889ed075a 0x1fdc1b481ef09e6) (w 0x11d43f944978ffa 0x138454b4497892e 0x12dc34cc60f07fa 0x1ade3f784e10ffa))) (q (q (w 0xeb425284b10d31 0xda427086b70fe2 0x1a663f787fd0fee 0x1a643f986490ff1) (w 0x13242524649892e 0x1ca63f886b7875a 0xda434c87f30c92 0x1d1a24bc4970fee)) (q (w 0xfcc2008501034a 0x179c15685d28c93 0x117c4a884f48d33 0x1a7e34f835a8e57) (w 0x1b4c36a871f0bed 0x25461fe854309ea 0x1fc450ec3ad0949 0x283c4a884b1096e)))) (q (q (q (w 0x1fdc1b487f90fe6 0x254624b88010ffa 0x17b2532c5030b9d 0x29ce2e785d705a2) (w 0x1ff440085431551 0xda44a887290ff2 0xd3a24bc4970fee 0x13a446447298c4a)) (q (w 0x7fc2aa4951896e 0x8f20ffc5290a5e 0x160418c83b1049a 0x1b9254ac5d70afe) (w 0x1fbc1b98a950a06 0x16c42da854108ea 0x13a44a887f3080a 0xda43fc81ef0f7e))) (q (q (w 0x2a62372c4970fee 0x137c25b89ef07e6 0x1b9424b81ef0fe6 0x10144f74a958fee) (w 0x7bc3728a95152f 0x1b9624b87f706d2 0x1d41f6895d09f1 0x107c20c83a0952b)) (q (w 0xfa422d8549003e 0x1a9435a85290a5e 0x1b3436a87330dce 0xdcc27a872b0da6) (w 0x8f412685b48d4b 0x129418e8059079a 0xeb42c187bf13da 0x1b4e4f0835a8d6b)))))))) (q (q (q (q (q (q (q (w 0x125c37286b50fe1 0x125e0f787f706d2 0x86c18c83130fd5 0x283453743138536) (w 0x1b5436446b5892a 0x27d435a87f28dcb 0x125c1b187f708de 0x1cae0b384ae8d6b)) (q (w 0xc3c22f80ef14ed 0x1a5c38d86870d72 0x1fac307873d0e6e 0x12a43b2812f0636) (w 0x1a1e14d844d0906 0x1a1a35cca830fd5 0x11bc3f783731412 0x29fc30746878ff2))) (q (q (w 0x1ad434387f08e6f 0x1a1e24b85e50ba6 0xb9235ac5410a51 0x234c3fe47bf8202) (w 0x113c24b49e18ff2 0xff44f787fc94df 0x1ccc36684fb07e6 0x11b43f9860f0e62)) (q (w 0x7bc24b86870fee 0x1fa419e8a0a8e63 0x12dc3524a0b951a 0x27bc24083f30fe6) (w 0x1fb4505862b0eca 0x20043fb87f50f7a 0xfa2352c7f906e6 0x27bc38283f30d4e)))) (q (q (q (w 0xe7c307862b0e72 0xdcc35287f1094a 0x1fdc22687310fde 0x1a1c400849703de) (w 0xa6c2e785030ff2 0x1ae2315ca6f0ba6 0xc3a343c1370272 0x11b450446a58e6e)) (q (w 0x125c3158a0f0d4f 0x15fc02e83b6892f 0x288c24e462b8b02 0x113428046b98c1e) (w 0x1cc61b983e88e0b 0x2a1a39bc0751259 0x29cc39cc4750bf2 0x14342e787f7150a))) (q (q (w 0xc7c529492d892e 0x1b5439386c90c16 0x1fac33f86850e66 0x12dc26f83190626) (w 0xc7e54984968627 0xda41d683130fe1 0x1fdc49687f3063e 0x15fc1cf85cf0bb2)) (q (w 0x125c4ab850d0bae 0x155c2d8431383de 0x125e03a897e863f 0x182a33fc91b0c1d) (w 0x1d40c2468592de 0x1d44b181848d93 0x1af635e83128e67 0xafa287c1bd0a1d))))) (q (q (q (q (w 0x6dc0fb42bf8376 0x17ae29185ea83ef 0x8f2289c1bd0a25 0x6e411f423d8372) (w 0xaf60dd82bc847f 0xb5215dc1bb0575 0x148c2f642d58a46 0x159e28f85668bdb)) (q (w 0x16722b5c51f0ad5 0x147c2b4459d8a42 0xb2e0dd82ca8ad3 0x1542115c1b10455) (w 0xd541d545518a2e 0x8b60d8822c8757 0x15522a9c5170aa5 0x6cc15545558a2e))) (q (q (w 0xaa60d982a88557 0x108a213c357084d 0xd5c212442386ae 0x8a60d88228884b) (w 0x7920f3c1af03cd 0x6d428441e5835e 0x141e0da85068a13 0x2402285c1b50a15)) (q (w 0x13ac454490189ca 0x137e26f8a529153 0x28ea48dc1b11351 0xd541d044e189c2) (w 0x24b62718a5c8743 0x287a4b1c4f11499 0x139446049a986ae 0x1cce27887329183)))) (q (q (q (w 0xa505c00914c1 0x1874001461b8c36 0x185630a80028c3b 0x6fa001c6170005) (w 0x19340df46178c96 0x6fe32881be8c97 0x183a1adc69d06b5 0x1c6c31a460f8e7a)) (q (w 0x18de36a86368c6b 0x18e231ec6d50c79 0x1c8c36c46398d2e 0x194639186548c9b) (w 0x192a32ac7230cb1 0x1c4c30a464b8e4a 0x1966389869a8c2b 0xa34bc6ff0db5))) (q (q (w 0x1bfc1ad40038dfe 0x1a6e36586b086b7 0x1a7a30dc6cb0c35 0x1a2432f469d8d96) (w 0x1876344861c8cbf 0x420dbc1b70021 0x6f400841c5838a 0x6e60dc8010837b)) (q (w 0x420ddc1bb0021 0x1e7c00841c38386 0x1a7e3eb80108d13 0x42358c7e30021) (w 0x1f9c00846cb8fbe 0x1b663ed80108dab 0x74a008c7450021 0x340e940098012)))))) (q (q (q (q (q (w 0x3e00781d2801b 0x141a0e9c3590a11 0xd64285450786b2 0x74e28a81d28a13) (w 0x1422283c5150a0d 0x147428945098a2a 0x144e2778aa28a17 0x282a36dc4ef14f5)) (q (w 0x105c54f46ff8a42 0x28343f783730626 0x2a5c3fe47138ff2 0x24cc45785f70a86) (w 0x1fe43fb84751002 0x1c4c27486bd03de 0x1d453b47138fe2 0x101c18883ef0e8e))) (q (q (w 0xf64340891907e6 0x8f41288a6b147a 0x164097831d0fd6 0x160c26484ab0436) (w 0x15fc50a8a09075a 0x1c4c21883ad0fde 0x1af635e831303de 0x1741b4842f076d)) (q (w 0x1c6e0fa82ba8e27 0xdfc11e853f039a 0x3440dd83190872 0x1d434388dc8e47) (w 0x1d1c3d087830e42 0x69c0ce81a30be2 0x13a454384910a82 0x9e445947259002)))) (q (q (q (w 0x14dc46b85410b6a 0x1ce4400872508c6 0x140439185d10bb2 0xf1c1e2836300ba) (w 0x255c38983ad0fe2 0x14342bf87f70626 0x10e235ec6bd03de 0x1c4e06881bb06fe)) (q (w 0x1692392c3a50e61 0x1fec2a187318b12 0xfcc392473d8d7a 0x71c2b485b68e4b) (w 0x2a3a3a2c99f04ae 0x143c2e7479f8272 0xda422787d78d7a 0x1fdc1b484450fee))) (q (q (w 0x3400481ba8fb7 0x1e840a18a1a8fbf 0x1f8e0d181990eca 0xfcc202873d0ff9) (w 0x1e7c3c184d30a02 0x28f453589830d02 0x2a2c0768a828e7b 0x237627487f08fcf)) (q (w 0xa6c15a87e70fd1 0x1f9c39e87ea8fcf 0x1fc423b876511ba 0xd8c06884390536) (w 0x66451687828e7b 0x1fa454580ed0f42 0x12823f3c60f0d2a 0x28560a18a0b874a))))) (q (q (q (q (w 0x1e0c50fc3290699 0x1fac50a87a10332 0x1b9434a87e7056a 0x13a414d88e50c1e) (w 0x10e439e84770eca 0x1fec28785d101a2 0x1fc43ed83630d7a 0x20043eb84170ff2)) (q (w 0x1f8c39285008e7b 0x1a043cf878309a6 0x239453589190c4e 0xe945124725947a) (w 0x10e406885d08f3f 0x1cf43eb84750fc7 0x1af43ed83630a1e 0x1f5e1e985b48e7b))) (q (q (w 0x143c3f3c7f714e5 0x285635e87db06c6 0x288e2a4854b1261 0x1fac15a8a8d0fd1) (w 0x1fbc50687650e4a 0x175c14d84750912 0x1fc43ed87f90a1e 0x1c9650a86bd0ff6)) (q (w 0x200250ac8c50d15 0x17643f884e9118e 0xd143f4473d8e7a 0x3bc07a8a258f42) (w 0x239453c845d1477 0x1fbc5068a4d8eca 0x105c39e84750912 0x186c33847258e4a)))) (q (q (q (w 0x1cf6195830e8ce3 0x286c3d081630fd6 0x29ac47286810c4e 0x12243f78a090eca) (w 0x4bc14d87e708ea 0xd8c28789ed0bae 0x17d44a6845c8fcf 0x14040ce8490929b)) (q (w 0x10c455387ee833b 0x1af43fc87e7082e 0x1c1a392c7db0e4a 0x11242eb4707888e) (w 0x25840c244498ba2 0x1a1c24f47db87e2 0x12c41d288e50dca 0x1e0c27487fb0fe2))) (q (q (w 0x1f9e26384d10fe2 0x1d945468a910fd1 0xa6c23684810fde 0x28ac3f8844f0ba6) (w 0x1af43fb83690fce 0x16dc12b899e92c3 0x274451e4a0d8b62 0x294e3fd87fd146a)) (q (w 0x1fdc1b4844512c1 0x10ac51587f092c3 0x1f9c4b08a0909d2 0x1f9e3fb83690d7a) (w 0x61c07f80f90c39 0x297619a861e92c3 0x4e4306892f093d 0x1ca2497c32f0976))))))) (q (q (q (q (q (q (w 0x12ec5234a618656 0x299620b8a6494df 0x235a53dc9830b51 0x183253fc36b0a06) (w 0x2a0e4938727066e 0x25bc25d8a2f148d 0x10043814a2f8f06 0x1c0e0d28747112e)) (q (w 0x10e2490c921069d 0x140c51a4a478196 0x2a3e0d28500950b 0x1e82548c4d3080e) (w 0x24bc3f58341145e 0x16a2517c3a502d6 0x1d453b88970e52 0x2a443a3867f07da))) (q (q (w 0x28bc3c184d30c92 0x1ff42c487e7074a 0x127a324c6bd0ff6 0x19fe25d86871506) (w 0x60a343ca1506a1 0x22c42fb472991ce 0x9e42a088b186a2 0x1e0a517c5b50b62)) (q (w 0xf4c33f85010346 0x10141d28a2f0b0e 0x1af43fd88010922 0x1a1a541c7e706c6) (w 0x155c2db8a9384f2 0x10143928a83152f 0x125c3a34a838fce 0x161c33f87831522)))) (q (q (q (w 0x10141d280ed145e 0x109430e86b28cff 0x6407282270972 0x614188849f0942) (w 0x18fc46689270306 0x50c195834d0d16 0x19fc3f4833d0fd6 0x11642dd87bd0fda)) (q (w 0x290c47b467f874a 0x11d4400868b0e2a 0x1e841a087eb118a 0x11dc40087650cfe) (w 0x1af43fd8a8308ea 0x19263f38649080a 0x16a233fc4170ba5 0xa6c5014a438802))) (q (q (w 0x161c13c89209407 0x24862ab85b10b6e 0x225c46287010c45 0x10143fe86bd0ff6) (w 0x225e3f383f3080e 0x28b2541c9e312d1 0x1e0c54ec8c50d16 0xd8c24881a3153f)) (q (w 0x1fc444b84c90a02 0x294a550c7e70c92 0x1fdc5398503145e 0x12941cf83c91002) (w 0xd8c35e8aa10862 0x1f9c32487f10992 0x5643f54897912e 0x28b41a687830656))))) (q (q (q (q (w 0x25bc0a787a09543 0x2a8e097834f1436 0x236c55184890ec9 0x16242d487090d2a) (w 0x101425587fd13c6 0x1fec1f98407078a 0x25bc5414aa38992 0x12a2541c19f0332)) (q (w 0x286c22e812f082e 0x29e454187a101de 0x132428088e50c4e 0x2a8c2448765152e) (w 0x2a8e1e284a4952f 0x225c23a8a970fdd 0x1c9435e86490fe2 0x10d423546498fce))) (q (q (w 0x225e1bf846a8d7b 0x259c0ae8973022a 0x10c44f684a5075e 0x192446e84c91412) (w 0x28aa324c7250fce 0x161c3154725885e 0x282634a834c8fcf 0x28c24a6c0f51299)) (q (w 0xd32518c589074a 0x94c2ce4a97942a 0x1cba554c585154f 0x1cbe19b860b1512) (w 0x1ffa544c5db0976 0x2aae40086491442 0x1bba558c36d0741 0x3bc52f4ab38d3a)))) (q (q (q (w 0x192c376855094bf 0x22fc4c48a348aa3 0x12aa325c5db0a0a 0x285455046ed82c6) (w 0x2a8603a8a5e9313 0x12a255ac8e70d91 0x2a243c149899312 0xda43538aaa9513)) (q (w 0xcac1a646a78fee 0x2ae6462868b156f 0x163e2c8858f1261 0x16460b0815d12e5) (w 0x1a9a498c32b1281 0x1a9e3fb836908fe 0x105c55dc39f0949 0xd4431285aa957b))) (q (q (w 0x4dc25d849c957f 0x1d1c55087649583 0x16c2550c1a50346 0x16c2561c5f10a82) (w 0x1b4c2124ac587e6 0x126c1ed84f4958f 0x25144af891508b6 0x2b264998a6b11ca)) (q (w 0x64a565c91509e9 0x126a566c12f00d6 0xe7c24d4acf882e 0xc4c28684170afe) (w 0x181a568c7f713de 0x12dc54d4ad38b12 0x2b5e2ac853695ab 0x15044ef4ad986f2)))))) (q (q (q (q (q (w 0x22bc2ed85f10c0e 0xfcc53589531266 0x2004472891509ea 0x2b5625b8ad50ffa) (w 0x109256dc50d15b1 0xe3c2d84add817e 0xcd40df4adf8726 0x2b8e56d81ee95c3)) (q (w 0x2b961bf81f50a7d 0x2b7626f8add0935 0xf6c294854b15c1 0x1abc36e8add0a12) (w 0x17841fa835b0d3a 0x181c30684f50bc6 0x198c4af8953122a 0xe144998a6b11ca))) (q (q (w 0x15b457181ef0ff2 0x1ffc3de87ed0fea 0x181a56ec58708b2 0x2b1c570c5870882) (w 0x13d405f83f907ea 0x257c4a98915093e 0xe943cf8a6b11ca 0x1fb43fa8add0ff6)) (q (w 0xfcc5684add88b2 0x23944af891509ea 0x1ffc4008add14d6 0x2b4654d87fd15aa) (w 0x13d41f983990b61 0x2b7456888e5122a 0x200456a8a9b0ffa 0x2b1c2208ac295a3)))) (q (q (q (w 0x2fc1f983f907ea 0x257c48a849f09ea 0x24cc53588e5115e 0x2b443fd83a50f3e) (w 0x1fb43fa845915ba 0x2a6c3fe8ad51002 0x2b1e2868a729587 0x184424f804507e1)) (q (w 0x117c297801f0742 0x1a7432786dd0a12 0x1aa448a84f507ea 0x23944a2866312be) (w 0x106420f893314d6 0x1fe4568c3731592 0x7bc1af8385158e 0x1fb43fa87f70ada))) (q (q (w 0x105c56a87ff0f7a 0x2b7656187ef1592 0xdd422f801907e1 0xfe41fa89a915c7) (w 0x127c2b984f50096 0x257c4ea86a9122a 0x24cc53588e5128a 0x161c56e87fb074a)) (q (w 0x1fbc56487bd0fea 0x14343fc49a99586 0xd741c2862b15a2 0x1fb43fa856d0626) (w 0x105c3ff84950f7a 0xdcc0e94ad19592 0x11402583f10aea 0x193c36e8ae30c22))))) (q (q (q (q (w 0x13d41fc83f50d3a 0x27543548915093e 0x29ac472894512be 0x2b443fd83a51266) (w 0x2b2420f84191352 0x1fb43fa8ac30fde 0x15fa4d4cad50f7a 0x12dc4d44ac38a1a)) (q (w 0xd6c2a485f69353 0x2b2645787ed0fea 0x2b243578a21084d 0x117c05d843f0982) (w 0xdcc499894508b6 0xf041df83e89593 0x12400c861c877f 0x2002568c3ef07d2))) (q (q (w 0x2b263f789a91592 0x14da56ac27906a1 0x1a545224add86d6 0xfcc49988af0c1e) (w 0x117c05d842695cf 0x2b9c4004ae988b6 0x3ec07c8a2495d7 0x109c56886b2944b)) (q (w 0x109e22d845f0176 0x14343fd8abb0add 0x24cc45784171466 0x1ffc3f88a6b13aa) (w 0x156445c4a3386d6 0xea42b74abb83de 0x289430e8abb0ff6 0x1b740e98a3308ba)))) (q (q (q (w 0xdb41ba869d0d42 0x1fd43ff842706d6 0x25143fc87bd0fda 0x1aa453589d51266) (w 0x12f4510858711ca 0x26a44008aeb0982 0xdd656487ef0962 0xf6c55d856f0ff5)) (q (w 0x1ab40e98ae906d6 0xfe434e864f0dba 0x161c3fc87ed0fea 0xdb42134a258ffe) (w 0x180c1a74a3387f2 0x16d42a082790be2 0x183c34a83f30b62 0x245427d8933115e))) (q (q (w 0xdd61ba880111ca 0x55c301c3b30955 0x1b4e3698ae89577 0x1abc189838506b5) (w 0x1fd422d8ae9082e 0xc4a564c7ff0fda 0x2b463fb8369085e 0x17c2575c14f0951)) (q (w 0x22e2576c5a50bfe 0x28843ff8ac906d6 0x2b263fc8933128a 0x90c0df88fd0451) (w 0x74c52985710752 0x1fec2c485a91442 0x27543de87f51592 0x28f44c18a6b12a6))))))))) (q (q (q (q (q (q (q (q (w 0x196c2a186dd0ffa 0x153c2a686590d3a 0x130425e8aed0a82 0x24cc45787ed0fea) (w 0x1ff41fe8a3d1306 0x26a440087ef06ea 0x16fc281853686eb 0x16fc06084228cb3)) (q (w 0xeb42bf465b8b82 0x55c4b948fd8b26 0x2b2625284ab0866 0x68423d83cb0151) (w 0x11ac07280270eca 0x1ac03d80e30c3a 0xfe435081850306 0x1fb43fa87f707e6))) (q (q (w 0x1e0c25e84c10f7a 0x1d1c27d8013098a 0x54c3d0897312c6 0x12a4097814f00b6) (w 0x1e0c2588431094a 0x288440043cb898a 0x24541e58aed8ffe 0xdd430788db11ca)) (q (w 0x225a1bac9a90fe2 0x187c37849a9822e 0xdd61ba88c895df 0x1b5a367c6cf0c15) (w 0xd7c1894a099412 0x2b4a578c7f7158e 0xd742ce4ad38bb6 0x2b0c2c281ef04a6)))) (q (q (q (w 0x1642c24af38a1a 0x14e257ac3b30956 0x13da57bc53f0726 0xb642f64a7594ea) (w 0x2bee03d89a495f3 0x143456183c70c55 0x12ac067843a95fb 0x13241d686b715ff)) (q (w 0x2aac3f94b0186c6 0x2a843d04aab86ea 0x28042804aa18332 0x1fae55c87ea9607) (w 0x25a2582c695156d 0xe4445c4b078656 0x2c2e32485591613 0x28041ae83991419))) (q (q (w 0x2c36324835f0fee 0x2bcc578839f159d 0xedc0058438959f 0x299e1b98a6695e3) (w 0x1fe2579c41708b5 0x121c585876514ce 0xcf43f486490fde 0xdd43f98aed0fd6)) (q (w 0xdd458687f28fd7 0x1a123f5caed0fd6 0x2622342c4b10996 0xe644f08659082e) (w 0x176c49989950722 0x176c53589530d0a 0x2a8454446598ffe 0x10741ba87f31002))))) (q (q (q (q (w 0x1f9c3fd46858fde 0x281c2588ad30c0e 0x10742df85030d0a 0x2aac1ae86590fe2) (w 0x26543f783750fe6 0x1ff453589531266 0x20043ff85db0fd6 0x1e0c30087028cb3)) (q (w 0x20044638a2d069a 0x183c34a83750fe6 0x19243f587fd140e 0x1a161ba87f30cb2) (w 0x1fcc34284cb153d 0x19340e9470386ea 0xcd41d2861714a6 0x163c567860d0ff6))) (q (q (w 0x153c2f185e10ff2 0x1fd42fb88c70a86 0x22bc40087bd0fda 0x29ac4a9895f1266) (w 0x19241c285bb0ffa 0x12c43f583750fe6 0x1c0c3f886590d0a 0x1a162368b028cb3)) (q (w 0x196457684730c91 0x28321bac3750fe6 0x12aa32cc35d0ab2 0xa2c2d54703873e) (w 0x120c1b447e78802 0x26261fe88ca8fd7 0x13341b449e18ffa 0x12c446444cd899e)))) (q (q (q (w 0x16141e98aa694cf 0x11e41b44a898afe 0xfcc50484f8953f 0x29dc54b4a099242) (w 0xf144cf85b294ef 0x12ac0e3820512fa 0xd14019859103ee 0x16462ab85370a72)) (q (w 0x15ba2a9cab30aa5 0xcc0fb45ff8bfe 0x2842550c5390a6e 0x14e401989730866) (w 0x24142d84aa78a6e 0x12ac1d98aa70aee 0x24162ab87f70952 0x11bc25283ad06d1))) (q (q (w 0xcc508839108c6 0x16ca553c5370a72 0x16c2555c57715aa 0x2aaa559c5930812) (w 0x10ea48bc4fb122e 0x12940678445153e 0x15dc5628916953f 0x258c3a38ab3153e)) (q (w 0x155c4828aa7025e 0x1d1e3f983750fee 0x1d1c3fe83fd1179 0x1d1e47289150fe6) (w 0x241621080f908c1 0x2bea48bc56106d1 0xfc420d83f907ea 0x2b8c482845b07d2)))))) (q (q (q (q (q (w 0x11bc1b4496386e6 0x2af422d4a9f88f2 0x2a7c3f7837312c6 0x1fb43fa87f711fa) (w 0x14443fc87ff0f7a 0x1ff41fe84fa92c7 0x246448a874712c6 0x24cc51e88e5128a)) (q (w 0x1fc453b87f306ea 0x165c02c823c8e8f 0x13d24b1c57f0b0a 0xe4454344f5897a) (w 0x122c3f54a778a6e 0x2a9e2c985b08fd7 0x1d1e3a38a670fe5 0x154a555caff0949))) (q (q (w 0x54c25445538406 0xebc4b98433157b 0x232426287831592 0x142c2ab853706fe) (w 0x155c53b8a9f06ea 0x278428583750fee 0x177c15085c092e7 0x1fd432f861f0452)) (q (w 0x177430342a18f7a 0x151c15086a1097a 0x15c42d285a90486 0x16241d483a30a8a) (w 0x1fd43fe8a5307fa 0x1c9c38085050fda 0x27544998995118a 0x196a150c7fb14d6)))) (q (q (q (w 0x7fc1b983db0bfe 0x193c37786ad03ff 0xfe41fa84bd0d3a 0x1b3428284fb1192) (w 0x24cc4ca8663118a 0xa842cf8a6b13aa 0x1fb43fa89730ff2 0x1fc43ff83750bde)) (q (w 0xa863a387fb0fe6 0xa821d1c29b05e5 0x8a2150c7f314ce 0x16fa2a2c6170caa) (w 0x22b22a3c933132a 0x141435a45ff80ea 0x9e43fc85b906e6 0x1e0c541896b0b22))) (q (q (w 0x1fec49986630332 0x27b22c8c3750a02 0x60c22e812f082e 0xf242c887a101de) (w 0x132423f8aab1136 0x189c28584890eca 0x27d458088e514f2 0x11d43f787f10fee)) (q (w 0xa863ff82a106ea 0xa622c8c5410a6d 0x29842d5465b849a 0x1fcc4a882a08d6b) (w 0x10742448a4c8e8f 0xdd43a384750fde 0x2a9a150c2a10ffe 0x118c18947479402))))) (q (q (q (q (w 0x22e4286839114ee 0x1fde1f985b48f07 0x19624b5c4370bad 0x3b40c14973872a) (w 0xf4c1e484a493c3 0x294e1e68368949b 0x2322530c9510fe5 0x239436686270796)) (q (w 0x29843f887f3118a 0x270429443cb8542 0xdcc22d86bb119e 0x105c1d68ac30ff2) (w 0x1fc418981ef15a2 0x1aee1fe873083df 0x143c1b98af30b9d 0x1aec3fe85570ff2))) (q (q (w 0x2314472870114f2 0xe642fc81ef0ff6 0x29843f983750a82 0x7be1e587ef0542) (w 0x1aa453c84bd084d 0xff41b988e51536 0x122c51d87648e63 0x116c22f84170626)) (q (w 0x1e0c3fc83730e76 0xf2c3f782a106ea 0x28cc2a9431383de 0x2a6c27a85a90982) (w 0xff42c486bb0e62 0x1aa446287010d9a 0x116a2a9c8e514f2 0x15bc25e83db15c2)))) (q (q (q (w 0xfd42d88587144a 0x29dc28184fb07e6 0x1fec3f785bb0ff2 0x109e27a84268e63) (w 0x231439389df0c0d 0x12f436944f587e6 0x109c1fc83f509ea 0x116c20b85cf0bb2)) (q (w 0x1cc429283730a1e 0x29e44ea85530ffa 0x29ac36687270d52 0xc4c3fd88c511ca) (w 0x29841e587ef03de 0x17bc3de87ed0fea 0x1fcc1ba82a10b76 0xc4e467852883df))) (q (q (w 0x19221e5c7e30b9d 0xdd415081ef090a 0xa862c9836883df 0x12aa1bac2530479) (w 0xa7c2e04427899a 0x176c30544858bbe 0xa14144861e89eb 0x152c0ed852a8a53)) (q (w 0x1b4e08081868aa7 0x14f2398c3c71325 0x17942e7473b8a82 0x12ba3dec42b0f07) (w 0x16c23f1c43702ca 0x22ac36b47f58792 0xd741b1848c8ff3 0x1ff608088a88ff7))))))) (q (q (q (q (q (q (w 0x1d124c9c3990919 0x1fd450647458792 0x1d163a289ee8feb 0x13ea4e0c66f0551) (w 0x7d429e49df89b2 0x289621b8abc941b 0x28ce29b839911ad 0xd4251dc20503ed)) (q (w 0x1a2c27d85f70b46 0x24cc4628915115e 0x107422e45a391ca 0x2a0e0a4819294c3) (w 0x2502553c41d08b5 0x24ac1884abd8bb6 0x11d42648aaa9257 0xf4c2d84ac593ea))) (q (q (w 0x11145154ac986d2 0x2b462fc85b0959f 0x235a2f5c44f0bd5 0x14342c24ad38a1a) (w 0x2b861d2849e95ab 0x2b8e2a6854f0b1d 0x1872312c6250c45 0xd32576c13b027e)) (q (w 0x9f430b4af38666 0x50430d4afb84f6 0x13441b44aff827a 0xc941a64b0b89a6) (w 0x9ec13e81be961b 0x3c00687c2961f 0xcdc3c24b11901e 0x2c561ff87489627)))) (q (q (q (w 0x9d601582751475 0x164251dc0091621 0x11142e745918a06 0xd1c3d14b11889e) (w 0x2c662868b10962f 0x2c6e25580cf0949 0x27d2451c0ef1145 0x1fda3a3c47f0e8e)) (q (w 0x111452347f78b0e 0x2c761d28574948f 0x2c7e27b89290935 0x2c862c083c9076d) (w 0x22c251dc80f1475 0x8a458c2810a86 0x8e0588217073a 0x2aa6561850d1551))) (q (q (w 0x29dc591c39906d1 0x25aa592c50d1632 0x1742593c7c311ea 0x28d2594c2b10bce) (w 0xa0c1344a6594ca 0x4ac10980409657 0x84e19787808257 0x104a596c2a50b81)) (q (w 0x11342544b2f878a 0x1e3a599c3691663 0x265c43284cd065e 0x250e4a18350966b) (w 0x294a59bc0c90375 0x294e25784ab088e 0x175c2e782d10575 0x27ae4f5846a9673))))) (q (q (q (q (w 0x21b459dc4310bad 0x175a59ec29b054a 0x2cfe21885cf05a2 0x10c459f82bb0bad) (w 0x2d0e1a389909683 0x26440b0815d13ad 0x27b45994b45932e 0xa2c31288f69667)) (q (w 0x14fc10581f6968f 0x88c1334b498a6e 0x2d3650b8b329697 0x21c3e98b4f8866) (w 0x64449d88650116 0x140c4e647d39322 0x12bc2c289b9082e 0x29425a8c93b0c42))) (q (q (w 0xb4235853d0732 0x2d4402b83ad011e 0x9a410d822310d2 0x1a2c43388bb1332) (w 0x24e41a888a503aa 0xd144dd893b10ca 0x64403583411042 0x1f4c3a9827f1322)) (q (w 0x26b202bcb430fe6 0x265a0c8cb510446 0xcac186405780ae 0x21a41d98b510436) (w 0x140c5a489db0a0a 0x19d4340870d0b8a 0x11a44dc82a505ca 0x20845a184170862)))) (q (q (q (w 0x4444eb80e30682 0xd144dd893b022a 0xde45a4470d9322 0xc342828b3510ce) (w 0x19d44e886810aea 0x142c15282e50cf2 0xd144dd893b1372 0x2d0c3f989ad0446)) (q (w 0x19d64c883411042 0x2c3c0df83270695 0x774151829d0c36 0x19f417382e503ae) (w 0x140c2ba86fd0d2a 0x26b411186751682 0x12bc254839f0766 0x4444eb80430e1a))) (q (q (w 0x15c0c980e3022a 0x1f444318835132e 0x26ec49d8b430fe6 0x26441a08821068a) (w 0x2c3c110861a80af 0x1a54314834b0622 0x271437482a3053a 0xc3a33ac1df0a5e)) (q (w 0x19d42818b3d0f96 0xdac1bf89db03be 0x1f44431883508d6 0x26ec49d8b430fe6) (w 0xdfc29f46758026 0x1c360ea81df10ce 0x26542e2850305c6 0xa941878683123e)))))) (q (q (q (q (q (w 0x19d420b84311372 0x2d140c7878f0652 0x208402b812f029e 0x26441a283411376) (w 0x24ec5a187f3132e 0x16141ba857e80af 0x15e271805686eb 0x7660f081d9134d)) (q (w 0xb8a33ac5050b7d 0x14544d34683854a 0x138c43247cb86b2 0x1fce1ca8a528fa7) (w 0x2296345867305c5 0x23f445d8b4b1359 0x276c288868b03be 0x26f413c892111ee))) (q (q (w 0xf4c2e185b50bb6 0x2cd426683690f1e 0x1f4c5a18a0f132e 0x12c44dc83451376) (w 0x24864c883411042 0x2664133821b0321 0x2d0c50789971176 0xd144dd80570316)) (q (w 0x14e44ed41919322 0x17140ea81df0a06 0x1a2c4cc8191137b 0xe642db827906a2) (w 0x21ac41082a51242 0x105c21487f309c6 0x188425584af1372 0x1f4c5a18a0f132e)))) (q (q (q (w 0x26ec02b818b0682 0xb8a3f9c991068a 0x1a2c3398999137a 0xa945a18a0f06a2) (w 0xd144dd83411042 0x88c47c49219322 0x275c28589ad0e1a 0xe641b483af075a)) (q (w 0x105c5a18a0f1242 0x26e41a088210852 0x62c3e98b4d0862 0xd144dd899700ae) (w 0x984186470d9322 0x19cc46682e3135b 0x1e3c194834d0d16 0x1c3413f8753032e))) (q (q (w 0x2d0c5078821054a 0x26e41a289bb0682 0x62c3e98b4d0862 0x1c364cb899100ae) (w 0x141a3f9c7f309c6 0x238432685c503be 0xfec32789990322 0x170c2ee868b07c2)) (q (w 0xd3c3c783bb0d6a 0x12c459a84cd06d2 0xa9425585410732 0x218c410870d1242) (w 0x1fcc14084e3106a 0x105c21884291372 0xd040c589bb169a 0x265c02b8991068a))))) (q (q (q (q (w 0x6463e98b43141e 0x26440c8815d169d 0x15a0c8c7d3132e 0x15e4c88191031a) (w 0xb6015802d0a7d 0x63623583791665 0xda20c8c2231365 0x9fc47b43e19302)) (q (w 0x15e02b893a8b87 0x219a386c4470875 0x155c29c47d383be 0x23861f98a408fe7) (w 0xcb614e832d0619 0xa82490c5db10bd 0x24ee2da82a19302 0xb2c0e88b230bf9))) (q (q (w 0x16dc2ce49918576 0x17f418181c7041a 0x1fac1b4889b0732 0x2ca42c085850a42) (w 0x173c06889910632 0x1612106cb110ba2 0x1eda4c8c5810792 0x1cde3ad882b0e6e)) (q (w 0x1ad6200828b0d69 0x1d2c3d284010e65 0x2d2423183808e67 0x1d224cbc0050472) (w 0x1ad43a1874f0db6 0xdac14d87370e66 0x9c055837f127e 0x12ac097802d04e2)))) (q (q (q (w 0x6e40f9853f0e26 0xaec0e6823d068e 0x159c4cb80d10632 0xf3c1e483d70b26) (w 0xaec0e4835d07a6 0x150406889910632 0x16d429f85668d6b 0x8f4231827104ee)) (q (w 0xeb41d883c50796 0x7342fe86b50afe 0xc6415d82cb0392 0x344106835d1322) (w 0x83658885d10b9e 0xb2e03b80850e85 0xec602b8475127d 0x202a2b3c08512fd))) (q (q (w 0x10043a946b58fa6 0xeb426484aa8db7 0x1cde4ee81ee8e67 0x20ac3db81350f2d) (w 0x265e07688ac8fa7 0x2d224d9c5950b01 0x26e61db80050702 0x183a4ddc3fd07d9)) (q (w 0x19724dec32b13b2 0x2435849c58c36 0x1f1a4ebc87d001a 0x3c412800d0012) (w 0x276e1b987b293b3 0x1ec4004800d0d11 0xb524eec7b1001e 0x267a507c5d10892)))))))) (q (q (q (q (q (q (q (w 0x16cc2db899f879e 0x2c8e57b83809483 0x14e259ac50d0a7d 0x1b842954b3d8a1a) (w 0x2d1622384389687 0xee625789ed0771 0x16da2b4c3990ad1 0x1b7c0e94b4b9402)) (q (w 0xe941f44b4f8c3e 0x2d4e1d283ec96a3 0x4aa5aac43513d5 0x176c446412b8736) (w 0x2d662ed875c96af 0x19fa5adc5051021 0xd7c26d467f8bb2 0x16243da4b5d86ba))) (q (q (w 0x2296452834a96bf 0x1036203840d06d1 0x26ca5b0c25313b9 0x150c2d34b63845e) (w 0xe3c4be4b658502 0x15962b285390a6e 0x2d9e14a829713b9 0x19661af8a010cb1)) (q (w 0x5a25b4c5570b65 0x103c1b44b6b80b6 0x2dbe13c88aa96db 0x25525b8c1590951) (w 0xf242e880d1153e 0xe642b549558aee 0xc425b9c5fb042a 0x22ec4668269008a)))) (q (q (q (w 0x88c2b84b758446 0x2de625b87aa96ef 0x29ca584c3991611 0x2dee2868b190f62) (w 0x7a415d800b06e9 0xc8c0bd4b7d83da 0x2df429c4b7f8f02 0x94c53e89dd0ab6)) (q (w 0x143456185851552 0x96c0bd878096fb 0x161c2ce892f04ba 0x2dee0688b7a9703) (w 0x2e0e0e383430479 0xedc1b1871314e5 0x1c4e286805d0f62 0x4bc186817b0425))) (q (q (w 0x93c5358a810d02 0xaec5c189dd04a2 0x10bc2e785e908ae 0x1c4c1d683690e0e) (w 0x1a241bf837d127e 0x14343d887a516f6 0xc6414d805d0436 0xe0400384388427)) (q (w 0xdfc21a86888e27 0xda41d6871296f7 0x18ac21b86889707 0x2dec5c1835d06fa) (w 0x17410985d70892 0x84e28687b10af6 0x2e1621b83b30d11 0x24741354af195e2))))) (q (q (q (q (w 0xdf45788a72970f 0x26443d8835f06f2 0xe025c4c50d0426 0x1c06680c9031a) (w 0x71c4d9856a831b 0x1a241bf86ff150e 0x10bc2e785e9031a 0xda422485810766)) (q (w 0x1ec410989911712 0x12ec5bf418d8a1a 0x231439386070c12 0x10ac2e785d908ae) (w 0x14029805b0702 0x6343d583b709d2 0x161c5c483690e0e 0x1ec410985811322))) (q (q (w 0x17a45be418d8a1a 0xd8c224842b0b9e 0x118c53942138a1a 0x1ec400283810426) (w 0x29ca22bc50d031a 0x1ec41bf8b7b0426 0x29ca109c18d0a1a 0x84c58c850d0e26)) (q (w 0x1bfa22bc7b108ae 0xd8c21785cf0bd2 0x1d0c200894a8dff 0x29cc10884170156) (w 0xf5c1e787b70ad6 0x9c37f836911fa 0x2a1c1c08541005a 0xdac3d887a9127e)))) (q (q (q (w 0x161456182530b0e 0xe0622b850d031a 0xe0431080590425 0x14340c6858508ae) (w 0xb2c13c80aa831b 0x1eda109c26d04ce 0xb2c1f784010b6e 0x6321c0c0ab0e86)) (q (w 0x157c5b0418d8722 0x2e0c54389911586 0x1ec45bd839106d2 0x6342f385e50a1a) (w 0x7a453e823c88af 0x27742af85390066 0x1a220f4c18d0a1a 0x14e45508033056e))) (q (q (w 0x7a40e3822f0bf2 0x17943d883691322 0x14342eb818d0bce 0x832019c4570722) (w 0x14340f4c5d1055a 0xdd458c8b8288af 0x174406882bb0686 0x83237fc50d0b9e)) (q (w 0xdf422b86ff056a 0x17445bd80d10d12 0x14343d880330b9e 0x25542e74033831a) (w 0x16042c283b30f62 0x14340c68033046a 0xdf42f289f686fb 0x2ab44ee82351322)))))) (q (q (q (q (q (w 0x63401987b1055a 0x26444fb437d8a1a 0x17942f382bb14fa 0x2c002850d0f62) (w 0x8341be818d0066 0xdf60c6850d06fa 0x8241c0891d0425 0x27744c287a1040a)) (q (w 0x86c129823900a2 0xde4578420983aa 0x1ec42c2899106d2 0x11242eb8033000a) (w 0x15a109c50d06fa 0x2aa4104835d0e72 0x174561805506d6 0x8d44ee855f0a72))) (q (q (w 0x17442f380330426 0xa84286818d06fa 0x27742af8539040a 0x84c02e82351586) (w 0xdf42e884490bce 0x14343d8818d0066 0x164c2ac83688067 0x15ac1ae8aa8831b)) (q (w 0x11242f38209831a 0x2d244ee82ad0ba2 0x17411c82351586 0x14fc10587b1000a) (w 0x84e01988b90a1a 0x8f406881f30d11 0x179c59485cf0ba2 0x1a240f9823c86fb)))) (q (q (q (w 0x173c2e880d10562 0xe042f482088703 0x94c2bd89dd06fa 0x143429f820b0f62) (w 0x82610980331172 0x8f222bc66d0c2d 0x99a37fc1f1067a 0x2e4155866d15f6)) (q (w 0x19ac33e82e705c6 0x1ebc3ce85f30e42 0x16ec3d0823d060a 0x86c0ea88b90a82) (w 0x1e8c3dd85d90582 0x7341be83810dfe 0x1434019853f0426 0x1e0448681768e73))) (q (q (w 0x126c09c84b1096e 0x22bc2f9490d8942 0x25343b1890d0d8a 0x33c3d587a91246) (w 0x23bc3448b85086a 0x1e8c39c825f03e6 0xb6c53984170dfe 0x1eec2ec85e905b2)) (q (w 0x1ec40e6837d0702 0x22e42a0850d0a7e 0x2b0c1cf82130066 0x1c6c34442098412) (w 0x17b21c0c0d106fb 0xe042e884490bf2 0x8244ee82330426 0x22e4286853f0416))))) (q (q (q (q (w 0xadc5a443818066 0xdf629f837d000e 0x8cc1be83810bad 0x84c10489dd045e) (w 0x22e4286853f0416 0xcfc15d42098066 0x1b8a0f8c1cd03e2 0x2ac3a182cb0506)) (q (w 0x22e42a0837d00aa 0x161c019853f03aa 0x1e8428682090b02 0x1c2433e82e28427) (w 0x2ac3a182830b4e 0xad43d18b49005a 0xa6c0f887a10426 0xe5c1ce85ed0ba2))) (q (q (w 0x7542a0856b06be 0xcc45c853f0416 0x95c0e687b70b0e 0x16044c8859d04ba) (w 0x832109c50d0412 0x22e42ae83690bca 0x143410489910066 0x16c5c0422f8f62)) (q (w 0x8bc15a87a506fa 0x10bc22589350f56 0x11243de85cf03e2 0x15741b485e50e0e) (w 0x1ec42ce81cd0426 0x1604019853f1172 0x8242c2839f1322 0x16c0bd41f18a1a)))) (q (q (q (w 0x26e40f9868900a6 0x1eac491892f0f02 0x173c3d2842b085e 0xab415882cd059e) (w 0x277438384490bd2 0x7c42ac89b3031a 0x22e429f820b0f62 0x16141cf89910066)) (q (w 0x143410485810b0e 0x2774159844880a7 0x82c3d889b3031a 0x160401988b90a7e) (w 0x7c6029850d0412 0x84e1af85e515a5 0x84c539855d06d1 0x22e43d880d10b9e))) (q (q (w 0x143410489910066 0x1672029c1f100a6 0xda42ae85ed039a 0x7c402985d10892) (w 0x22e410485811322 0xce3d8850d0066 0x14e28288d11479 0x1052068c3730a59)) (q (w 0x28fa0f8c35f06c6 0x1044165420986ba 0x8be01987b88427 0x29042fe844f0541) (w 0xa862b18a408507 0x241a158c3fd1029 0xf3c2c142b58996 0x2140c342cf878a))))))) (q (q (q (q (q (q (w 0xe0623986f486fb 0x123a1cbc19f0a01 0x291a1cec35d06c6 0x14842cd441588ca) (w 0x112e00787de8857 0x2b022cdc4e714c1 0x13c436446c589d6 0x1b8e2748a6e8d93)) (q (w 0x2412275c4eb11e1 0x13bc369471b89de 0x1ce60da87ca8da7 0x29ca0c6c5210319) (w 0x71c15047a192f2 0x1be627486f88543 0x297a3dec1cf1495 0x14642c747cb89de))) (q (q (w 0x163e28b8ae28a33 0x288a0ecc1af03b1 0x13bc45147df8a2e 0x1bfe37f82f29147) (w 0x2b12468c4ef12c1 0x1404948ef88fe 0x139c55340918122 0x139e27189ba8127)) (q (w 0x2a6a478c4e314b5 0x13a43cf490589c6 0x243641289d88f3f 0x248e22485ed0ba1) (w 0x5a6002800702d1 0x12a2497c2931695 0x1434360494b8962 0x141429546c19172)))) (q (q (q (w 0x2556290862a929b 0x16ca4b0c51d06ca 0x15aa4c2c51f0a42 0x8f24dcc53915ee) (w 0x26ee2c0857f00ba 0x2b0c02e824d0479 0xb642fe49d992ae 0x16044c8859c85b3)) (q (w 0x288e591853e93ef 0x27c2523c5db109d 0x176c43e4a4b89a6 0x3c0de4a5b9102) (w 0x297e28e8009001a 0x2242530c00f036d 0x9142a24a6f8bb6 0x29ce2ed8818848b))) (q (q (w 0x187253ec4310b9d 0x1872098c1330262 0x5642554a9b81d6 0x1cae1d9872a954f) (w 0x252a030c06102d9 0x1cd427a416d882e 0x127433f860a89eb 0x239446286e50e4e)) (q (w 0x1cd61b9852e8cff 0xce3dc80330f69 0x297a4a5c2a505c9 0x1882560c2f705f6) (w 0x13aa562c05900ba 0x240dc48e791ce 0x4d43c64ae3801e 0x2c8e0c284eb15e3))))) (q (q (q (q (w 0x14145bb870f0b81 0x2d862ab8aa08e1f 0x1db2578c14315e1 0x204a3b6c10101da) (w 0x1e025bdc8030446 0x2d425bec1390286 0x13a45054b5189d2 0x2dfe09b87869417)) (q (w 0x1da43d280ef1039 0x1d9c07788069703 0x2d4c4094b838eda 0x46006801096a7) (w 0x22224ebc00f13ad 0x2d325c2c81903be 0xe643984b898862 0x1cc621884a90c42))) (q (q (w 0x230e47880851185 0xb9a3edc4f10fb5 0x17645014b8b8202 0x198c2f982e30a56) (w 0x1eb2501c8af123e 0x86c1334b8d810a 0x2e46140834e971f 0x1352362c6c30d89)) (q (w 0x2e4e0bb817300ce 0x2e5613f80731159 0x23cc40981df1105 0x2c15d4b9784d6) (w 0x2e6e1b983ee9733 0x1ea25cec92b093d 0x12f434e4b9f80e6 0x29761998a5c9743)))) (q (q (q (w 0x2e8e26084bd0d41 0x2d3a5d0c4c11741 0x2a1a5a7c5db0bc6 0x7921c7c537071e) (w 0x2143d44ba5803e 0x2ea60a8890e974f 0x2eae4278a471659 0x15c25d6c437139d)) (q (w 0x4fc3084baf93a2 0x2ece2ab85fc9763 0x2902272c4e5152d 0x16d25dacb6904a6) (w 0xeb42c14bb78822 0x2a4451f4bb98b26 0xcac49f8a969777 0x112421c4bbd903a))) (q (q (w 0xd1c5de4bbf8bae 0x2f0e23f8a009783 0x13da5e2c0fd0c21 0x185a5e3c63f0d9a) (w 0x11fc5814bc98ca2 0x2f36228817c9797 0x2f3e28084810819 0x2c1a5e8c3f3063d)) (q (w 0x161c3094bd38502 0x2072309c957041a 0x2f5e02b8bd59572 0x14ac29783890aa9) (w 0x1b74284855297b3 0x64308861b0c2e 0x99c1738221043a 0xa8c45d86730dc2)))))) (q (q (q (w 0x256434582a5053a 0x77c19588f7114a 0x1044382893a97b7 0x9fc426874f033e) (w 0x24ee42382790502 0x2f7628688fd1649 0x88430e4bdf908e 0xc340ee80b70dbe)) (q (w 0x1a0c4a589d30a0e 0x20c44278bab054a 0x2f7c49a4bab8f92 0x26645d58849160e) (w 0x23dc3458673119a 0x2ef45eb893b17b6 0x15b441888450f92 0x2f043f7832b10a2))) (q (q (w 0x248a5efc81d100e 0x75414d89b90392 0x2a825f0c267061a 0x161c0e385a70a82) (w 0x2f8410d895713ee 0x2eac2868bdf109a 0x19cc46689991306 0x1a2c34888491176)) (w 0x15b449d88f717b6 0x201c3e488451062 0xcac5de8bd70fde 0x169e428881d1782)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(17,70427603630808318149271692),(22,127008760782983),(25,1040418382992457758),(41,4243233078744483151910),(42,129207784038539),(43,1835103),(48,47193029763942231168648880212066566154),(72,95668115996815),(73,1540294300586926150),(104,1612345848116207654),(149,12416319625),(152,123615100178952994481725446),(180,837756402579759239),(182,120406858768467),(198,8892398125847945208020),(200,481917598875918350),(206,614086269680433218555695661215),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194621209362531),(236,2089335797133173826439968242941962),(242,10847144907794660253702),(243,10847144912192706764806),(244,9187577560622870315189),(247,11677712430),(248,131955691233424),(251,819750800968704134),(252,1035923583082487942),(255,152227352245898735853383168925775443311276603399633691749269512264),(260,125359426707609),(262,9187577560622870315190),(265,8892344068353730928655),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(279,1058472916629209118),(286,837765199746654346),(287,1053937981860438154),(290,2028392006581302911773276692037642),(314,100067437764751),(321,616566986089552809716092371116),(336,1121528814071316649),(340,11289668611578937106450),(341,11289920815357093109778),(344,1080963972637270070),(346,8412728727934975844506),(349,837769598330101906),(350,1089973376620331187),(351,1089973376486105234),(357,86871082655759),(359,129206643695786),(362,136355885252793),(364,1121523863249158325),(393,1914087023150121030),(399,1121528814205984976),(406,1414162722278776874),(429,14794739153262386675778),(442,8670987639222433071242),(446,1288081173628837910),(448,1026944424931451095),(455,1044962122311319761),(459,1013430876397363345),(462,123159665287320),(464,247615514018863101733507317766),(465,828762947891413043),(469,12175328519691929477130),(472,16711401567),(476,1053962723422060682),(479,1504253958830006342),(485,9003105606939157643476),(496,1085492868750606512),(497,284758551601769308144737239054),(518,1026944424327389329),(522,14631461015),(529,12470404365078758055954),(530,12470512451469814947858),(531,8412701696994047139994),(533,130307833176236),(548,133605831123122),(549,1026919683100868776),(555,11326751249810657181730),(573,125358755643545),(578,1666395090622799925),(587,51679127060497),(614,1026942225773822109),(619,123160135155868),(620,3023201),(623,1558298803491651610),(624,436896997980028950),(626,6510051359),(627,1504264404458881038),(629,1288079525166702606),(634,544998783139414076),(643,194620672491619),(644,194621209395299),(645,16242262243),(647,15705358563),(648,16242229475),(649,1288077325875011610),(652,279807395206457740615961870370),(660,15089945614031377539106),(669,1044962122311188519),(674,2028384577127457100133599765872650),(675,522480785271013458),(680,2271889873848535090615370251567138),(681,13208413748962376736809),(682,13282196226605859799080),(690,1085494518957547689),(691,51680200876054),(692,136355080093864),(693,1117024664621220008),(711,299615645683329272013247643682),(712,127006881423459),(717,1540294300586926102),(718,131957301805228),(721,66528037576798),(723,9150643524132597579862),(737,175925820252177),(757,16443654324),(758,136355885252788),(767,423364755332448273),(769,1058466873409224843),(775,3539038),(776,14351864145614343323654),(777,7707932216978113432235992056938556),(778,14647012050793696149510),(779,14315123789751604543522),(780,2312442300355490579888528234397714),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,1094495120404332698),(785,1657386792460615728),(786,1445717609974202416),(787,3514655),(788,3547451),(789,1062978719844090060),(794,3449113),(795,3514649),(796,3547417),(798,3514653),(799,3383583),(803,963869287847886934),(804,1094498417932353582),(805,4464630041924447559754),(806,3187043),(807,14315123807345938333762),(808,3186983),(809,1062978718233223343),(810,3186987),(812,8892384612849704247497),(813,797232803033186448),(815,3350827),(816,270242369075757070),(817,3449191),(819,2482270),(821,3547439),(822,3186995),(824,11326598117525976858630),(825,3383607),(826,13651113095330943262802),(827,1400645325454360590),(829,157783609884694),(830,3547447),(831,73448811005867911578877978),(832,3416379),(833,1396179110363324454),(834,8892357587952868188320),(835,770096),(836,711649014735487006),(842,3547457),(843,3285347),(844,1121529911972389045),(845,3318099),(846,14942313105852063088706),(847,1035908187906162790),(848,15052993570294320398402),(850,423371354281492506),(851,1013422079767593006),(852,3514703),(854,3187027),(856,1089951383434608754),(858,8486511180284925698087),(859,1058469622188753101),(860,423388948615282714),(861,1657386792460812385),(862,1094492920239800467),(864,8966176093294126874824),(865,2842911),(866,1292583126337576989),(868,157232243359761),(869,1080944184179867760),(871,522470889397911612),(873,1288077325875011598),(874,1116972981198831736),(876,1053922586415644778),(877,1008885488952279121),(880,3383655),(881,1558304301049438237),(882,3514715),(886,990912328102273183),(889,2974017),(890,1026944424931451080),(892,3948044635120968810538),(895,571983915489858026226276548746),(897,120960977158219),(898,123709354016928),(899,133605831188693),(901,34156139261147557071765518),(902,1089992620221554834),(903,287236849716500806075570077743),(905,8043744303020015943879),(908,544999333096570960),(909,12618090908207934595091),(913,4685796233235572398658551666794634),(914,8966171583096624423116),(916,51679127093270),(917,1058466323049701515),(919,7785381917),(920,8966167083895043580058),(921,1058469622188712090),(922,1612345298024849446),(923,11437765008666241982514),(924,29922832695026112912244742),(925,127006881923177),(926,172627285393434),(930,614091105900292577526392905928),(931,9187564045425740382433),(950,963853886832238615),(961,1121529913046376658),(975,58830046847058),(976,1117026313418997970),(990,1085495067773632685),(991,1396163716932059167),(993,819735405792378934),(995,837749804301860922),(997,391858249638551566),(999,981864992377716826),(1001,8855274911783164182555),(1003,1085489020191482032),(1005,333304857412976654),(1007,2454431560583041301546289728946210),(1009,1094495119531794579),(1011,202317723664401),(1013,136904500150425),(1017,1121528813870399654),(1018,1085496168627699915),(1019,132502963200081),(1020,2891824),(1021,136354475983053),(1022,10551947485560669921311),(1099,1040449725516660871),(1100,1504264404458881094),(1101,125358554357963),(1102,2941249),(1103,2629919),(1104,1445707159513022486),(1105,391851652568784910),(1106,270246217567830054),(1107,19260735536),(1108,1288079525166702614),(1109,3547184),(1110,423364755332448270),(1111,3449209),(1112,66528037625903),(1113,66528238960688),(1114,21475762193),(1115,8264979067335235330075),(1116,1094503917638443206),(1117,3383599),(1118,193520556703775),(1119,1693419988130340967),(1120,436893146400636950),(1121,34155733495852519500537878),(1122,3383390),(1123,8121122910),(1124,6510329948),(1125,6510329936),(1126,3383611),(1127,3481959),(1128,1012721393541574235948121702410),(1129,544999334170386526),(1130,226507516444776),(1131,74962256293719262832951494),(1132,3023183),(1133,3547423),(1134,119858445148206),(1135,11142297321521979711530),(1136,132502963167313),(1137,21475762223),(1138,3506270),(1139,423388396711567374),(1140,2482463),(1141,1080949679992578107),(1142,1441271737995706427),(1143,9187568545176607219914),(1144,193521630584924),(1145,11142315338119512449038),(1146,1094477525801844870),(1147,21475319856),(1148,265738769448386598),(1149,508939196640346150),(1150,1085496717980950733),(1151,1364642366220353550),(1152,10551974489564368805902),(1153,32989308600346),(1154,7584096348),(1155,8412728728488691105946),(1156,1044962122311065775),(1157,3468258128225397555214),(1158,837768498281513018),(1159,963850593868234838),(1160,8121024606),(1161,55314591967526261657600136),(1162,3514721),(1163,9187564044325960188108),(1164,3481935),(1165,2170465435547780508135207559380998),(1166,2744623),(1167,3449143),(1168,1089990964712218714),(1169,1117026313418735794),(1170,707150362641645626),(1171,3383643),(1172,2892123),(1173,1562782060006162458),(1174,53331683262534),(1175,72846340947976033335107729),(1176,8121122875),(1177,3440734),(1178,14631485535),(1179,3481903),(1180,25841073528846),(1181,71032693901050370515673135),(1182,15369715807),(1183,14362591327),(1184,8121122876),(1185,30239791300630),(1186,3449175),(1187,2810143),(1188,3468379737511575150618),(1189,1396179110363324438),(1190,13208386729564038815782),(1191,423364756406321166),(1192,794715),(1193,3416445),(1194,1058471821681836236),(1195,1094504467595583658),(1196,270242369075724302),(1197,3383631),(1198,2892111),(1199,3416411),(1200,15772459226),(1201,71032730754029767500349595),(1202,9187528005075795230806),(1203,95668115595310),(1204,6308724784),(1205,1094498968963268755),(1206,1035930179346415677),(1207,95667981099054),(1208,136350046027871),(1209,132506856513737),(1210,8633787858466026315806),(1211,8929278060856559296542),(1212,16309330130),(1213,28411527860064937010446350),(1214,132505111175335),(1215,51679127060494),(1216,16174882992),(1217,3481969),(1218,16175112368),(1219,3383659),(1220,7584096350),(1221,11585037195888474431514),(1222,21475221521),(1223,120410080493651),(1224,129207784546474),(1225,1117020815726657748),(1226,3449203),(1227,3468235610227260727310),(1228,3383667),(1229,3039553),(1230,3121515),(1231,130307833077932),(1232,32989308665882),(1233,34760565182894980355899406),(1234,2028448957264014187361744988487686),(1235,2028404384168011861222355525255174),(1236,1040449725516931207),(1237,206723823378548),(1238,94902890714777104454901799),(1239,1116979576859156510),(1240,3088755),(1241,1085496717980573866),(1242,1666398390298755122),(1243,3959767066),(1244,9150666051479267508390),(1245,8707921672960638042284),(1246,51681006338090),(1247,990912328639144095),(1248,14757656497436332810258),(1249,13208332681418425950255),(1250,11031450212346624032774),(1251,129207784136843),(1252,206716307120231),(1253,517946396431851546),(1254,13651108582383788974135),(1255,990912328639144083),(1256,3481963),(1257,11585073225236054728730),(1258,3416427),(1259,8929251051358054056050),(1260,73450951463264431780536494),(1261,1035914781552861214),(1262,810742502202261534),(1263,202866405654608),(1264,10551960978765486702617),(1265,131953073455153),(1266,131951059410991),(1267,1711429987989159996),(1268,15302631633),(1269,1035946125889290374),(1270,120410617782426),(1271,74962293209726508034818248),(1272,125359426822348),(1273,1013430876397363357),(1274,136904500322508),(1275,1080993118353195178),(1276,24898379892),(1277,66528171671602),(1278,16616688732438838669006218255830958086),(1279,136354072559711),(1280,1085492869623087313),(1281,127248408177052279909048358),(1282,15369683039),(1283,123709823721632),(1284,75264524642039040674857020),(1285,1558304301049856026),(1286,1044962120432017543),(1287,1117026313418776754),(1288,14362927238),(1289,1094498968963555482),(1290,2629726),(1291,118211594494102),(1292,8154384215269987958920),(1293,1288077324264357913),(1294,1058466873409683661),(1295,21475319837),(1296,8121114718),(1297,1040455773099180166),(1298,1094495670428213395),(1299,53332421525578),(1300,1099011915513651410),(1301,1053963273782313164),(1302,2621469),(1303,132506990542969),(1304,34156102430733996644778044),(1305,9150666051479402201286),(1306,1630365194696540234),(1307,1121528813870252208),(1308,13208413754460270772294),(1309,819754099772031030),(1310,3473502),(1311,125359426732185),(1312,1085496168627437740),(1313,1657386792527462417),(1314,1693529397926690937),(1315,1089988765688963158),(1316,8892384613399460028624),(1317,1026944424931418269),(1318,130306826453197),(1319,10551960980964509982742),(1320,68916704768357243251392650),(1321,8412701700842472407194),(1322,1657391190910009385),(1323,1099011914909311159),(1324,1657386792527863856),(1325,136355684065397),(1326,1842027227269890082),(1327,124806650757288),(1328,68915413320611904489603206),(1329,193520556818505),(1330,109416789780668749611425866),(1331,14831853662),(1332,423388396711567382),(1333,3407966),(1334,6510329885),(1335,1090003059340124272),(1336,63778922938460),(1337,1116992770998689846),(1338,3579091739247999860758),(1339,127558852821206),(1340,3514711),(1341,1914091971287842864),(1342,1099011914909573335),(1343,74962256293719261087293511),(1344,423370803921633306),(1345,5903674262249538740366),(1346,1630427867262050378),(1347,1044962122311319752),(1348,1080993118353596618),(1349,51680737902614),(1350,423386197420032025),(1351,1013430876397346961),(1352,123708816728209),(1353,1450078),(1354,29319919527915766031835153),(1355,770108),(1356,53332622934096),(1357,1012654900665982928595003260938),(1358,770077),(1359,136904500240588),(1360,8560329705972183711912),(1361,990912328639324365),(1362,66528037625950),(1363,990912328102273181),(1364,8966198612941531087050),(1365,8929215044004330766538),(1366,1121523315976364201),(1367,1121529913046130869),(1368,2028466291749552949036331521163270),(1369,1085496718383489169),(1370,51679127093265),(1371,2621499),(1372,770107),(1373,1058466873409249419),(1374,8121114684),(1375,62129386946608),(1376,1121521114201645228),(1377,1094504467595583690),(1378,1094495120404078731),(1379,74962366992199753001500882),(1380,72846340947973834312122568),(1381,1932097572764876880),(1382,720663361620238351),(1383,1053963273782337740),(1384,1121531013564825808),(1385,614091710584585833374241325254),(1386,1094503917571096746),(1387,1085494518957547718),(1388,1085494518957662409),(1389,8966203116541158547657),(1390,127558852821063),(1391,132506990485703),(1392,12765628835850359627802),(1393,8412526040113959207050),(1394,1040455773166428295),(1395,132499272089681),(1396,846853145309238580850876645446),(1397,990912328638914717),(1398,123615100291544634567647238),(1399,13318999609771288756258),(1400,981870484633411611),(1401,2621493),(1402,1058470172011749515),(1403,127008761258150),(1404,136355885252797),(1405,14315123789751940145186),(1406,8966180598543021744346),(1407,122407096840658888262115334),(1408,8929282601297611768013),(1409,8892357587952868163744),(1410,3547195),(1411,6308716592),(1412,133606435250377),(1413,1026944424931295389),(1414,21475319861),(1415,14905419600110645796898),(1416,16309305557),(1417,100066027610166),(1418,819734303528853558),(1419,100067302621214),(1420,133606435250389),(1421,120960977551507),(1422,1630361895557619754),(1423,3579091739248268296266),(1424,8670987648019666911370),(1425,86446239585475346231975950),(1426,8966176092744169734348),(1427,601707171482019217629267410998),(1428,1121529913046163637),(1429,11142342353119804006414),(1430,13651113095330338922551),(1431,1008921229120831632),(1432,120410819149978),(1433,1026941125658214554),(1434,1094503917571063974),(1435,98416425255046),(1436,8966135548799832473746),(1437,1094498968963571890),(1438,1094503917638443174),(1439,1094498968963571893),(1440,73450582456316567458594962),(1441,1860043827621675046),(1442,995415378779332754),(1443,508965587134144529),(1444,8523413684433464967302),(1445,8892375604000980631728),(1446,8412701704141543784598),(1447,299616854350871959857212489762),(1448,1504261105521393734),(1449,827014675118119710667733123086),(1450,8966153565944704819334),(1451,1089999760805240938),(1452,1089950282781990928),(1453,8486321992267675230262),(1454,121510666248348),(1455,1053929181807484958),(1456,75264524642109965081100456),(1457,1085496717980590253),(1458,13577348635934797389871),(1459,8892141388778314014750),(1460,1121528814205984944),(1461,7490215850328657715346),(1462,8892357580805304320145),(1463,3547313),(1464,990912328639144093),(1465,16108036281),(1466,124825538748690652589318155),(1467,13355929156955920621615),(1468,981871586695684126),(1469,8633913996085943459883),(1470,711654509138894875),(1471,6862891406993494630427),(1472,7896044219949998620695),(1473,963870386016215063),(1474,9150620988537844391975),(1475,1508732266602610702),(1476,8966144560948835467414),(1477,1396163716931960863),(1478,1008893184392421391),(1479,1360181098931675174),(1480,175929444237359),(1481,4543799557155107736773363735101585),(1482,423364205576634385),(1483,747786514375139103323181146126),(1484,837769598330101899),(1485,12322888963682485272590),(1486,232760536037143348928926007322),(1487,7895918079570966880271),(1488,14942313113000029519938),(1489,15052993577442286829634),(1490,10847144907794660253719),(1491,963857187447627791),(1492,64684431138816591129526358),(1494,1094495670428459155),(1495,1914089222441812010),(1496,963137300016918435382201303046),(1497,1121530463808970936),(1498,75264524655624065786445995),(1499,1085497267669303441),(1500,1085496717511073962),(1501,1026944420635943057),(1502,117660227715158),(1503,8966135553199758000274),(1504,117660227854422),(1505,1121528813669064913),(1506,963137299869344482792256454666),(1507,157786428915804),(1508,10884029392041627942946),(1509,9187564041576979857568),(1510,8117526762517664342156),(1511,8412728728484731625617),(1512,1121528814205984849),(1513,62128715685935),(1514,117660227190870),(1515,123159665131606),(1516,891425031574052344718489354278),(1518,73451135930705171694969046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc306858b0fbd 0x1c54393829d0bc2 0xcac46289bd118e 0x2eae1e983688b17) (w 0x10aa4c0c5b51302 0xe6c2dc80b104ba 0x162c49a86f50732 0x10443828b030962)) (q (w 0x9fc13d874f033e 0x23ec42688f904f2 0x1f24423883103be 0x2dda12ec84b0446) (w 0x185c36e858d03a6 0xa9415186110c36 0x261c5ba830d065a 0x1a2c0ee81d7119a))) (q (q (w 0x88c19588f711f2 0x1c145d58b028857 0x19640cf84110b6a 0xa0413f884d0e9e) (w 0x974424842b04f2 0x20c442885a71096 0x201c3e48847108a 0x2f045de8bd70fde)) (q (w 0xf9c297425d903a 0x6430d86dd0a12 0xa8c33986e105ce 0x25643458221054a) (w 0x2c1c47b88f9114a 0x1f2441881df0656 0x1d1a1f3c93b0ada 0x157c323458b8aae)))) (q (q (q (w 0x83429c82410bce 0x213c30d850d037e 0x7740eb82a50546 0xcb4188804503aa) (w 0x20c433088f9061a 0xcac40387c9108a 0xa8e47b868b119a 0x1702186c50d0c25)) (q (w 0x1b7c0df85070bbe 0x75c05b861d0c36 0xa94341894b03ba 0x874186884f13a6) (w 0x254c151821b0442 0x1a3433988cd1332 0x211441888f70d16 0x15b419588070f92))) (q (q (w 0x201c49d83e71092 0xf5401185b88547 0x14044fa848907a6 0x21343a7819f0822) (w 0x211c13c828104fe 0x23e40ef842a8047 0xa8c42582230046 0x20c45de8bd704ba)) (q (w 0x1fbc40387c9108a 0x26aa011c81d1782 0x4ec5d8425d915e 0x3dc5e242a38c2e) (w 0x140426989f4861b 0x1fc03c861a865b 0x67c208850080ff 0x10ae584836887cf))))) (q (q (q (q (w 0x1ea22d3c411151d 0x11344c046139706 0x93412b8582903b 0x16dc2cc8916914b) (w 0x10245b645998b6a 0x191a2ccc599119b 0x16da47cc297052a 0x25a2207c559081e)) (q (w 0xe4429e48fb8502 0x24ee3788bd8922f 0xd1449f49818c3e 0x2a3e2658a8e9357) (w 0x2db65ea89ab0045 0x239a5bac08509d5 0xadc4b548e7810a 0x2dde0d38bce92d7))) (q (q (w 0x2eae2688a010659 0xaaa141c2830b65 0x12dc43046718ce2 0x185431d81469763) (w 0x2ef630d8b0e828f 0x2f0651d85631029 0x2f161a9835708c1 0x19c60d980bd0ce1)) (q (w 0x5ea143c28706a1 0x1cc4854bcf80a2 0x165e2cb85829217 0x51a5eac3731385) (w 0x2da25ebc07b0102 0x138212ac25b04aa 0x165a12dc36d07f2 0x9fc48545978466)))) (q (q (q (w 0xffc1fe875a9217 0x2f7e04287a297b7 0x11645c180f50ec5 0x2f8e11989b297c3) (w 0x2b8a5f2c0ef06f9 0x77c4a74ae3801a 0xa5414b844a929f 0x275e43e89d697cf)) (q (w 0x19825f4c0770eb9 0x29625f5c27f00ee 0x13644784a598502 0xcdc3cb44d994b2) (w 0x1e5c09b885c97db 0x130c25f86a097df 0x20cc3cf8838897f 0x2e1c5cd44c386ae))) (q (q (w 0xa6c3524b8783be 0x2104080880897e3 0x2ea60aa8ba897e7 0x425faca5d1745) (w 0x112a008c009001e 0x50c401444b85a2 0x2fe6033817497ef 0x1fa5fdc0dd0259)) (q (w 0xd543ed4bfd817a 0x19dc17447db86a6 0x1a9615286a48cef 0x2fc30a863b0289) (w 0x3460ef80d0828b 0x5d231dc64d15f5 0xce43234bff93d2 0x2cbe597831e9803)))))) (q (q (q (q (q (w 0x2b8a20dc41b1349 0x2532601c211049a 0x22fc4174c0583be 0x26e2603c8271056) (w 0x105c3cf4c0983ee 0x1eec09a898a9817 0x1e924c5c82f0f36 0x161c3854c0d810a)) (q (w 0x243e7470b8436 0x1dfa3e7c00f001a 0xdcc4424c0f81de 0x1f3e42b87ce9823) (w 0x1e5a008c7550021 0x1dc3a84c13898a 0x5e422a80e0982b 0x2c443d0445582e6))) (q (q (w 0x14d629a846a982f 0x16d260cc5630431 0xd8c2494c1b8792 0x44c08b81bc983b) (w 0x262e4c5888e983f 0x19ac136804b0309 0x1e4472860f0c4e 0x308e19181769843)) (q (w 0x1612612c51f0a6d 0x245304c278476 0xe442494a61801a 0xff43db449388d6) (w 0xc42338a109853 0x1e1c09b881e8063 0x2d5e2c48b569423 0x30ae52788a90f19)))) (q (q (q (w 0x14e2616c58914e1 0x9a2617c1ed0422 0x2a2455548ff91fe 0x1d7a618c363075a) (w 0x147c3984c3380ee 0x2f8616f8be08e63 0x2e6a32cc3610cb1 0x138c5314b9b89da)) (q (w 0x15160d8854494c7 0x2d3a122c1b10489 0x13b45f24b4f836a 0x13be277894897cb) (w 0x27f2271c4e31185 0x73c2cc48c38366 0x159e27885668b33 0xa0a4a4c4f11569))) (q (q (w 0xd841044283930a 0x27f62748ae08413 0x207255ac51b169d 0xa542cc481d930a) (w 0x2b8647e8c308b33 0x8fa571c25315c5 0x16244344b4f849a 0x1c1638284909863)) (q (w 0x30d640f84bb0f0d 0x2e6a61bc4811605 0x2f144184c398802 0x3c0db8a229877) (w 0x2702004c009001a 0x1adc4f840038006 0x10c4252400f8862 0x101e20389f0836f))))) (q (q (q (q (w 0x14624e0c1b913ed 0x1eda28cc7d91072 0x2d944134a23868a 0x23243808bd30c0a) (w 0xcf40f788c511f6 0x2ae441546058686 0x29d2302c33d0c0a 0x12bc25584170962)) (q (w 0x277e4ef85aa94eb 0xcf44178bd31001 0x18161a186051126 0x1f3a50aca151319) (w 0x2b9c465428d851a 0x6ec49146058c0a 0xeda0ddc1bd038a 0x25f40fc41c5878e))) (q (q (w 0x1f3e13c88f683f3 0xbca573cb6f0dad 0x33c2eb41f983f2 0x27f43da4b65819a) (w 0x30fe38384d4987b 0x15a20dc4210835 0x13b45b64c4188ea 0x311662089aa9887)) (q (w 0x311e27484f10f55 0x111421d4c49868a 0x29f423685ec9897 0x26ac6228057167e) (w 0x2cfe4f880568bdb 0x1eda626c4f10f61 0x1eca458c4f11162 0x22c44b84c4f89e2)))) (q (q (q (w 0xd0c4b38c4f188a 0x314627887b69163 0x2232458c3451161 0x17d460685db0446) (w 0x22ec457826704d6 0x9e41a8868b0d1e 0x15c20283c90b72 0x1d641f1874a98a7)) (q (w 0x69416589390eba 0x313c62984ab02d2 0x31341b184c91606 0x13c43b143e380ae) (w 0x314e19b8abc9273 0x315627887b90f02 0x10417981c9057d 0x45c00380350256))) (q (q (w 0x7ac2b483e2806b 0x694048803503aa 0x2934255846302d2 0x259c19e89ef0e8a) (w 0x2c0c202835d12e2 0x11dc622850f0bda 0x313459f84c906c6 0xd645889ab00ae)) (q (w 0x22345f481910eb9 0x25bc55e4041905a 0xd1401a40918ffe 0x142c29f40358686) (w 0x7d44d4837f0862 0x2cfa01ac9ab006a 0x15c21886b712f2 0x1ccc1d689628257))))))) (q (q (q (q (q (q (w 0x144402b8c4d167e 0xcf44d580350256 0x1dc5ac41698686 0x22ec04885f504d6) (w 0xd4434788af0d16 0xd140b441eb93c6 0xbcc19e82be82d3 0xafe2b58b730392)) (q (w 0x16d42c188a50479 0x634500833d0686 0x147c59f83ad057e 0xdfc29e842908e6) (w 0x4ac0b481f51352 0x15c4d58117006a 0x311c6228007000a 0x5a62748858806b))) (q (q (w 0x217201ac3450069 0x13a43a842bf89d2 0x15a6274892087c7 0x1a222f6c99b1369) (w 0xbb44f5468989e2 0xbb621880350bae 0x175a490c543157d 0x12924b7c2b7086a)) (q (w 0x13c44bb499b875e 0x16943808987146a 0x13c43da49778b12 0x2cfe27887b89607) (w 0x12944cc84170ce9 0x25dc2d2839f0e02 0x2c0c2c485430bb6 0x26c445f4977967e)))) (q (q (q (w 0x11d44b885db0cea 0xe0402b49b180ae 0x25b455e4b73989a 0x147c3fa4887910e) (w 0x14842d847458e8a 0xcdc4a0496d8a3e 0xebc0b384aa97d3 0x105c4fc8674988b)) (q (w 0xbb459f85db149a 0x27bc2c9850f1606 0x11d44b8847313e2 0x313c62680571162) (w 0x207a176c9ab188e 0xd1417649f989d2 0x26ac62689f085db 0x15c45882ed080a))) (q (q (w 0x309451942ed868a 0x6f460f86bc9163 0x10cc4e746bd8a16 0x235a4e7cc450d12) (w 0x28ce21884630a16 0x31544c38a850f41 0x1a2447181530d16 0xd0c1cf83af12ce)) (q (w 0xd44f884a9094a 0x15c4b8846d189a 0x13c43d24a859356 0x2c0c5198a84984b) (w 0x31342398c5105da 0x3152542c9ab00ae 0x2c6c218868902ae 0x2a141d687330d6e))))) (q (q (q (q (w 0x31344d5805713e2 0x28aa542c03512e2 0xe04542499b9336 0xd144d58057189a) (w 0x2a164d5805708ea 0x16a427484010ea1 0x2a165428c488b53 0x3092624c4e90f19)) (q (w 0x2cfc2ed833d1262 0x26ac02b847512e2 0x1af262bc34518ab 0x266c3d087f50a62) (w 0x315c21886b7094a 0x26ac23a846d13e2 0x2a14176805712da 0xe0401a8345188e))) (q (q (w 0x2a144b68345188e 0x1d0a01ac0571356 0x176c49842ed89e2 0x15c23a89710d7b) (w 0xf144f849ab927e 0x15c62a8431094a 0x311c626893f006a 0xd1401a805709fa)) (q (w 0xd427887a2806b 0x16bc01280aa89e3 0x14dc29f82ed07ae 0xdfc016898d145e) (w 0x309419f89cf12ce 0x17d439086951356 0x31344f88b3f0bb6 0x24fc02b847512e2)))) (q (q (q (w 0x3b43c043d78a16 0x30940a9894b065e 0x27b44cd89cf0d12 0x11cc46b8a3306fe) (w 0x1c8433e8c4d13e2 0x17d438b89530c12 0x24fc02b84771272 0x3144581858909e2)) (q (w 0x142c1eb89710bb6 0x24fc02b8475167e 0x140c47e88b087af 0x17d438a89990b7e) (w 0x1adc20b84630bb6 0x31344f88b3f07ae 0x24fc02b847512e2 0x105c3a284a487af))) (q (q (w 0x17d438a89990cea 0x11d44b884730bb6 0x2cfc581893f00ae 0xf6c32545af989e) (w 0x1c543708a3912ee 0x2cfc58185051392 0x11d44b885af18a2 0xf5c627893f00ae)) (q (w 0x309418e899087b7 0x1c544cc89b5054a 0x23f420b8c511392 0x14441ed86b70e66) (w 0x31344f883d7189e 0x11d44b884f1167e 0x27ea1ebc93f00ae 0x25c444d84a5082e)))))) (q (q (q (q (q (w 0x24fc02b847508da 0x28aa1edcb3f189a 0x22c462745af9546 0x15c23a89b108c6) (w 0x2cfc6288417127e 0x10a4500850b1606 0xf5c626893f0b5e 0xb2c595467580ae)) (q (w 0x8dc39089670cd6 0x160c61285f50436 0xa942ed8c5105da 0x25c4500840d079e) (w 0x11b44f883db1136 0x313449f805708ea 0x19d41eb84f1167e 0xa942f688f6846f))) (q (q (w 0x27c21ebc28b05db 0x8dc62343db8b26 0x1a240718896846f 0x174c14d80cd05ca) (w 0x19f445785f50bb2 0x13c627886fd0dee 0x13c451a8a2f18a1 0x12a4252805b073e)) (q (w 0x140c28782370862 0x28ac1b18a4d0f42 0x8dc2188b0312e2 0x24fc11b84310b5e) (w 0x17b65f0861289e3 0x8da1d8c3b109e1 0x311c49f83b10256 0x22041b4412b96e6)))) (q (q (q (w 0x24fa11bc47508e6 0x2d32095cc470256 0x156c14c81c302ba 0xf241d787f50b6a) (w 0x2d242338463094a 0x4ac280819f006a 0xec602b89f10a16 0x2062278c18b0255)) (q (w 0x268a309c035145e 0x4ac0cf80411866 0x106417888f00ae 0xf243098a2f1002) (w 0x75427884ab0682 0x14041d8837f0a7e 0x15c4f8850b0256 0x6460c888028763))) (q (q (w 0x12aa309c8871111 0x6443f4467589e2 0x67c01a88130e92 0x19d20c8c0570256) (w 0x15c28083b10e8a 0x6421d8c12b068e 0xd43a487e900ee 0x64602b812b033e)) (q (w 0x2d321d8c96d0761 0x1a7a33aca3309e2 0x1b5436c86b10c96 0x192e1cf83af0d96) (w 0x6640f581df0121 0x24602b812b033e 0x2444008b850081 0x66401a81910c26))))) (q (q (q (q (w 0x19d41a080570256 0x10609583470256 0x119c25388b10c95 0x44408a84650312) (w 0x27c4285812b0082 0x272c417404180ae 0xa2c20089208123 0x22bc52d85f48313)) (q (w 0x22043aa88b50d1e 0x67c1d8804110f2 0x10602b812b0a02 0x10c44bc84f11665) (w 0x10602b85010082 0x31240c8c56917d1 0x140402089ff0332 0x30d20f5c0570256))) (q (q (w 0x4ac60a88f30682 0x12ec516868b1176 0xd1c32443b19892 0x183425d885b0762) (w 0x28bc2db858704f2 0x254c19b812b00ae 0x22bc2fb85410d1a 0x6646248a2d0d1e)) (q (w 0x15c0958501033e 0x16a42c485188763 0xf8c14585e10bc6 0x17dc2fa854f0a9a) (w 0x1a3c34888af1306 0x7ac1d882bf116a 0x67c02089ff07c6 0x10602b812b0a02)))) (q (q (q (w 0x1a44200828b14f5 0x7ae4a0834d16b2 0x15c4b683db145d 0x203c17688248763) (w 0x27c420b843110fa 0x62c4f187330952 0x67c01a8341068e 0x14041d880570256)) (q (w 0x24444a418b80ae 0x1ccc218812f02c6 0x8dc40c879b0d6e 0x11b428081990316) (w 0xd402b812b0082 0x2b1c23188b88123 0x15c49e846d0322 0x27242a0816913fe))) (q (q (w 0x62e34788af0bee 0xf8c1d882bf116a 0x14040cc819f1892 0x27fc02b80410256) (w 0x62c51640418122 0x2fa43c8409193fe 0x15c26586f514b6 0x10c44bc86f48317)) (q (w 0x11b426482370316 0x13a442d418b80ae 0x163c4f387d88323 0x8dc51782be846f) (w 0x178c2f083d30986 0x1a344a9860d1282 0x22bc2fb83370962 0x134c6248a2d0d1e)))))))) (q (q (q (q (q (q (q (w 0x62c4ff893d13e2 0xafa11bc04100ae 0x27fc11b80910762 0x24f44f884d31892) (w 0x106020818b00ae 0xcdc4a08b5703d5 0x62e02b812b033e 0x18920f5c29f05c5)) (q (w 0x8de14588b50802 0xa7e3cb87410f2a 0x4aa176c3630e49 0x281449a86f5033a) (w 0x8a0cec0570082 0x58c62143b189da 0x4ac0ce842f0952 0x24d402b8a050dea))) (q (q (w 0xd8c56743db8082 0x281449a86f5033a 0xec20cec0570082 0xd422284a902c6) (w 0x2c041b489350256 0x24d437a83db033a 0x10602b8041140a 0x6765ac872f0e81)) (q (w 0x217a0e1c1c31381 0x88c5f543db89d2 0x6743af44678652 0x70e0de81c2833b) (w 0x15a261c1610c05 0xec2020c04108e6 0xd0409544c98682 0x4ac01a84c889d3)))) (q (q (q (w 0xa2c52140418082 0x13b619b89e68993 0xd41a084750761 0x10602b812b0082) (w 0x20aa278c55714ed 0x13b63c3882909da 0x155c29c82050541 0xd1c095451996c2)) (q (w 0x10427e80568a73 0x119c27489f889fb 0x10441f1853911ba 0x4ac0cc8c490082) (w 0x24d402b868500ae 0x101c1f14467927a 0x24d40208057046e 0x13f423382bf127a))) (q (q (w 0x57c36541918322 0x1a5445a415b82b6 0x1041f986230e12 0x13fc020415f8516) (w 0x1bd42d7440780ae 0x10402b83950862 0x1bd434244678322 0x14e602080570816)) (q (w 0x12c4265872f0f2d 0x53c0bc454f80ae 0xf4455e832317da 0x2244537854f13e2) (w 0x4ac02b85391126 0x101c0c884670082 0x24c427488248a73 0x148c4408a7d14b6))))) (q (q (q (q (w 0x14e60c885390a3a 0x67c0cc818b053d 0x62e2cf80570256 0x62c447815f0ebd) (w 0x14e402b812b033e 0x1d7411b888c82bf 0xcac145874a8317 0x254c4c186090c46)) (q (w 0x176c2fa87170e3a 0x153e2c4804107e6 0x1cbc11b85db111d 0x103414f818b033a) (w 0x15c25884c70996 0x14e42cf81910082 0xf5c414419d88ce 0x153c01a88130eb2))) (q (q (w 0x6444838056846f 0x1d7c5a3882e853f 0xa7c0b18237111e 0x105c214840d0316) (w 0x4ac02b819d0b5e 0x57c0c8804107e6 0x21ca0afc53908ce 0x1a9c152870f1542)) (q (w 0x16241a08347104a 0x21d453e89d70bb6 0xd9428f8881101e 0xd840e58523039e) (w 0x14e40af81d10a3a 0x644095803500ae 0xd41d8805708ea 0x62e37a82ec82bf)))) (q (q (q (w 0x5a20afc4e902bd 0x310462141698312 0x1a1404882be8313 0x24f40af8057080e) (w 0x5a2048cc49126a 0x10341e783e31586 0x15c23689f11136 0x24d449e815f0082)) (q (w 0x2440cc8685057e 0x24f449a812b00ae 0x1af44ff409193fe 0x27e427e809107b6) (w 0x24602b893508ea 0x10c41d6897913e1 0xec40af8057036e 0xd601a84fd0122))) (q (q (w 0x20bc3c38c531059 0xf3c2c1821b136e 0x53c23689f11136 0x15c2038907025e) (w 0x2440af80410256 0x10601a8c4309fa 0x220452d89311049 0xd040c480350082)) (q (w 0xf1c1da40358256 0x15e01a8a968083 0x24601a81430939 0x1d2c14580ed0bfd) (w 0xd40d181a50ed2 0x57e042894e8257 0xd43da88131106 0x62649389fc82d3)))))) (q (q (q (q (q (w 0xd409c832f1739 0x27f418589e68323 0x274437287270ae6 0x162451e88e5118a) (w 0xd4464419d806a 0xa7e4ae84f6846f 0xafe01a8bf10cfd 0x14341e9870709b5)) (q (w 0x4e415f43b195fa 0xed601a8ab8857f 0xd41a680ed1141 0xf6e28e895487af) (w 0x13521f1c035160d 0x27f21afc35d06be 0x199c13644078d86 0x30fa233c03503be))) (q (q (w 0x13a657e850d07a6 0x16d42b1859513b9 0xf343eb44fd8b6e 0x50c49580908a73) (w 0xf341e989ee8123 0x6722b4c4d50a9f 0xd4518419d874a 0xafe19782be8b1f)) (q (w 0x16422d4c1db05cd 0x2d442b786bb06d6 0x1cb44ad89871306 0x279c2c483fd0e4e) (w 0x3b42714591874a 0x16be5af87b689c7 0x214a2ffcc3110d5 0x241443746039192)))) (q (q (q (w 0xe9451a460d9126 0x189601a88c48c27 0x180a325c2791309 0x147c5504603806a) (w 0x103a333c51d0396 0x302c43a46758526 0xd44b4467f92f2 0xd454985388d13)) (q (w 0x1a4601a86868d1b 0x1a36226868d09b5 0x261c3d085030c25 0x13b42c78727082e) (w 0x20a43c3882b066e 0x1a7e140869089db 0x1924353c05717da 0x12c41da84ed067e))) (q (q (w 0x13b626b868d16ba 0x1e7c4ea85d914c9 0x1a361d28a6b185a 0x13b626b846d09d9) (w 0x153e4b0854f13e1 0x1e1c35dc0351539 0x153c35346bd876a 0xf1c35e86530c92)) (q (w 0xec423684db07a6 0xec65ae84d709da 0xec61d886bb0f19 0x278226dc0350d19) (w 0x1e6c3dd8819026e 0x119a276c0350efe 0x77c3a4454f810a 0x11d41d846498eae))))) (q (q (q (q (w 0xffc54a43b189ae 0x1a3619f881e89af 0x2092353c0ed0acd 0x134c32c8369067e) (w 0x1c40a246c389a2 0xfb424d89fd008a 0x13e4366895b124e 0x1c601a83a507fe)) (q (w 0x20820a2c03509ad 0xec436184d792a2 0xed4346833f076a 0x1b5632c8b0a8d87) (w 0x19641b4833d0ccd 0x612333c4d109a6 0x2432203c035080e 0x135a14ac295052e))) (q (q (w 0xed41d888250daa 0x5045798bbc89af 0x101c34580bf01fa 0x1a1c462879f0ace) (w 0x21a43d6880b010a 0xd443188350fa2 0x1a1e01a8bc6880f 0xd040f78237080d)) (q (w 0xec436184d70cce 0x135c19e80350962 0x215c36a8602880f 0x101e1d884b1080e) (w 0x21a226bc79f1051 0x19fc52546038f3e 0x180a333c4b10762 0x143c3d08417046e)))) (q (q (q (w 0x143c38384b10cce 0x5140384667880e 0x208429c82930e96 0x206c1d2847509aa) (w 0xed425887c51052 0x143c38383b102d6 0x19fe19f8667080e 0x11d425882371041)) (q (w 0x1cda361c667076a 0x24cc2eb891f0536 0x219c4058603082e 0x180e11b80350a1e) (w 0x219c405815f0f59 0x12c4301415f806a 0x19fc203866708ea 0x115a333c6c3067a))) (q (q (w 0x182c155854b0496 0x176416085f314e2 0xa6c05c85d11246 0x1c5448f82e305ce) (w 0x231449981df12a6 0x1fc419e880914d6 0x16ec2588861067e 0x216440f87cd10aa)) (q (w 0x158c1464457806a 0xf4c1e685b10a72 0x3dc07e8146851b 0x2146108567030a) (w 0x239431383410f56 0x1f34419816b03be 0x202233fc035103e 0xa343f8867f067a))))))) (q (q (q (q (q (q (w 0x115c594847509aa 0x1c1c333881f10b2 0xec41da84070a1e 0x181c52a8ab4851b) (w 0x260c4e887270c26 0x126c19a86c7124e 0xd42c483a50b1e 0xff456586fa880f)) (q (w 0x101c4404457806a 0x292a203c87510f2 0x101c525458f8a3a 0x1e8420b85250962) (w 0x6f2203c4d10b1e 0x136c435415182a2 0x101c25888c910d2 0x101e01a83b1051a))) (q (q (w 0x1c02268c3fd1115 0x8a4311804b0312 0x74c36f865f0a52 0xccc22b8a350ae6) (w 0x16442c483fd066a 0x208c4158821074a 0x97c29287c51052 0x184c4ce89e68313)) (q (w 0x14fa0e9c86910d6 0x622114c37f03e6 0xed42dd84b1067e 0x6262038475051a) (w 0x20ac41084570c25 0x1bcc47144579052 0x15ce434886b0c26 0x13420a8c15502a1)))) (q (q (q (w 0xd41f883ef074a 0x1edc2d784d882ab 0x1b344ad8155010a 0x11ac1b5857309ee) (w 0x9a2268c0350232 0xb2c2b98155123a 0x14f450c836b13ca 0x9340e381f7007e)) (q (w 0xc842fc821b047e 0x2c15c80950ba6 0x7bc1a0815109a2 0x140c23a84b1067a) (w 0xd428e8a9f08fa 0x1ed430987b6812b 0x1b3446d898706fa 0x7bc2b984f70dae))) (q (q (w 0xdfc23580e3022a 0x140c22b835f012a 0xec420384750312 0xd425883b5051a) (w 0x222c2718778812b 0x21a43da81519026 0x13dc434423f8df2 0x13dc2ff44d1806a)) (q (w 0x1b3426883a50ade 0x1274363892713a2 0x8fa268c035025e 0x134419083410436) (w 0x173419e81ef08fa 0x140c22b8095082e 0xa3420384750312 0x25601a84b1076a))))) (q (q (q (q (w 0x5464fe81511879 0x17f423182070a79 0xc5436785d90ba6 0x74c01a855f0646) (w 0xcec19c8a5f0646 0x11d42818457012a 0x12c41da828d0762 0x162426c4095880e)) (q (w 0x20a4415882103de 0x2144cb41d3806a 0x21ac3d687710502 0xdf2103c0351016) (w 0x20543db877b01da 0xa7c0aa423f806a 0x23d402f806b040e 0x118c2eb831b0632))) (q (q (w 0x7bc1a08b4906d6 0x55601a847d067a 0x81c27b892902a1 0x54601a812f029a) (w 0x944ef82791431 0x14dc29f802d0a82 0x1b5c46d823f07fa 0xd0410381ad09ee)) (q (w 0xcf40f7815108aa 0x12c40aa800706fe 0x11f459483d508ea 0x2e4411f4025806a) (w 0x13dc36b869511b6 0x11f40f78341040e 0x94191833d006a 0x25438384d503a6)))) (q (q (q (w 0x12c420384750312 0xa3402083b1076a 0xb642b8a4a804b 0x12c4016890510a5) (w 0xa341d8802510ba 0xb625884d6804b 0x1c1c3d08417067e 0x1061da80250a1e)) (q (w 0x1e7c0b482811115 0x12c4020833d03de 0x1e8420b802d0682 0xa34012850f0e0e) (w 0x2022016c035076a 0xcf40428281129e 0xd0419f87ab0fe2 0x207c01a885910ba))) (q (q (w 0x9414683b5005a 0x20a425884da805b 0x11d401640419056 0xed419f8040805b) (w 0xb42588603051a 0xa34020833d004a 0xed4346802d876a 0x253c04287aa8083)) (q (w 0xd419e88090682 0x21641da881f0502 0xb442e80410fe2 0x292a012c28d004a) (w 0x299c410402d904a 0xec40168035076a 0x292c1d8402d876a 0x25622685688083)))))) (q (q (q (q (q (w 0x5461e983c70ca5 0x1020aac33f0059 0xec4269802507b6 0x13a41af80948083) (w 0x221204ac0250082 0x1cdc5c288670b46 0x5a601a81ef05c6 0x62640a88f11015)) (q (w 0xd5402680130ce1 0x10d424d849d0386 0x176416285d3082e 0x231c0b480350b76) (w 0x160c11d83190c1a 0x29ac4af84b10312 0x24cc48f88e5122a 0x13541e983c7006a))) (q (q (w 0x13a401683b5089a 0x5540208095004a 0xd941b384d4812b 0x55419e809482ab) (w 0x11d4016c02d0082 0x14e4478882a812b 0xf4c258858304e2 0x9e45c74155878e)) (q (w 0xf1c1e985390b06 0x5a4482882a82d3 0x12c40aa81ef03be 0x1b3401a88271042) (w 0x200c30788c50cd6 0x13a422684d5076a 0x55601a8095004a 0xd0401a88c902bd)))) (q (q (q (w 0x7bc258853904f2 0x57e01a84d502a2 0x5a644281df1029 0xd0423e8237040d) (w 0x57c01a81ef0962 0x13540aa8151005a 0x9404a84e9089a 0x1420a81f882ab)) (q (w 0x243411e82ad0d32 0x160c45285631582 0xf1c29c85b10afe 0xd0c26a83cd07a6) (w 0x13a401683b5089a 0xb60128155012a 0xb441584b11209 0xcf404a83b51042))) (q (q (w 0x19fc3f8402d82aa 0x135204ac81f02a2 0x13a442c8095089a 0xed401283b10082) (w 0x207c19e802d1012 0x24ca012c02d076a 0x19ec1be402d806a 0xa2c4564041806a)) (q (w 0x1ae204ac03500ea 0x158c2d84151806a 0x57e01a818282ab 0x116a0c1c035030d) (w 0xd427d4187806a 0x6b601a84f68313 0x127a0c2c0350309 0xd424d41d3806a))))) (q (q (q (q (w 0x81e01a84f883f3 0x1182146c03508bd 0xd422e429f806a 0xc5601a84a0858b) (w 0xfba1afc03507d9 0xd41f54365806a 0xec601a83e886cf 0x25fa1edc03507e1)) (q (w 0xd44bd43e9806a 0xfb601a88ac87d7 0x293a1f7c0351441 0xd454543f1806a) (w 0x105601a8a8c880f 0x183a22ac035118d 0xd45354457806a 0x117601a88e488b7))) (q (q (w 0x2a0222fc0351479 0xd45744461806a 0x127601a87288937 0x28221dfc035077d) (w 0xd40f7449f806a 0x128601a88ca83df 0x26f2268c0350e6d 0xd402944d3806a)) (q (w 0x135601a854680a7 0x2a6226bc0350e31 0xd446944d9806a 0x138e01a89e089b7) (w 0x29c2274c03516a5 0xd459144f7806a 0x13d601a84f489f3 0x253a27dc03517a5)))) (q (q (q (w 0xd45c3453f806a 0x15a601a8a6c8a8f 0x242a2b9c0351789 0xd45ca458f806a) (w 0x125e01a84968b23 0x23ea2d7c03511cd 0xd435245ff806a 0x181e01a8aa48c07)) (q (w 0x30aa306c03511fd 0xd4488460f806a 0xdf601a837c8c47 0x1812329c0351875) (w 0xd450a4605806a 0x199e01a89888cbf 0x29a22d1c0350b45 0xd453a467b806a))) (q (q (w 0xd601a8b1e8cff 0x11722f5c5eb1765 0x7ba346c6e30dca 0x1ae604286a58686) (w 0x1e8a361ca790519 0x6422f6cb830bda 0xd1c0f741918976 0x1b3e29c83688d8f)) (q (w 0x16b620285ad0c55 0x1b560af88a916fd 0x60a36ccb9f0e9d 0xcfc0f746e180ea) (w 0x1bde5dd87988de7 0x13ac37cc89f156d 0x1bee5c886a489d7 0xd9237ec89f0309))))))))) (q (q (q (q (q (q (q (q (w 0x12d41034709810a 0x4d40c2470f87ea 0x2e8c026861c8e2f 0x62238cc20706be) (w 0x1b340c4471d87fa 0x1c961be83fd0c7e 0x2fe21f80bf1349 0x2dc00f804b0c39)) (q (w 0xdf40c2826b04d2 0x7e042863f1176 0x28da394c95d040d 0x2da212bc31f04ae) (w 0x2d40af472d8b2a 0xd2a05ac0e5023e 0x88430d81bf064a 0x9a40eb81dd043a))) (q (q (w 0xd2e34a866b04d6 0x1172397c9e90151 0x5c405447338c4e 0x28e051817c82e3) (w 0x5f60ba81270161 0x20741f3473780ce 0x52c0ba43e78822 0x236c0c1474580c6)) (q (w 0x1d660e4856a8eab 0x2e2a3c6c3371721 0x5423c8c643123e 0x107418a4151883a) (w 0x1e7e282888e8f2b 0x1f3635588db0309 0xc423ebc2a51055 0x1402123c24b048e)))) (q (q (q (w 0x2db20cfc19f081a 0x1f341af424b8682 0x209c29f88028f9b 0x107414f47f1972e) (w 0x183c36a881e853f 0x15fc1e2862a8c1f 0x200625882068dab 0x138a15fc4bb057d)) (q (w 0x9fc34444e3826e 0x2c2c3c583370de6 0x2156208874f108e 0x61242bc3f309b1) (w 0x2ba42dc7a90db2 0x30da439c08d006e 0x244a43ac2091616 0x6b201cc039021a))) (q (q (w 0x22d4426410d896e 0x210c5dd88750e9e 0x1b343458847021a 0x213447c80b09103) (w 0x1a4c48a810c910f 0x2db40ac884106a2 0x22364238bbb1086 0x1fac10185f710a1)) (q (w 0xc3419a80670c2e 0x1241a68af3014e 0x137c34a88af00d6 0x1b5c368818502be) (w 0x2204086863f124e 0x1ea441887c9108a 0x201c0ac8841025e 0x2eec4218ba9006e))))) (q (q (q (q (w 0x92c4468279108e 0xe940a244df96da 0xcee19d8c00828b 0x137a368c8471775) (w 0x27c5ff48818342 0x110c00f86a0911b 0x21441a885f50d16 0x213447c87370fd6)) (q (w 0xfe41fe83f50962 0x1c840c481ad07e6 0x1f2442288ab0dae 0x210c0d088471062) (w 0x7e44081c90da2 0x1232221c55b0b6d 0x8541cc812d01be 0x4a444685b6825b))) (q (q (w 0xec0d0812d0432 0x4a41808c188253 0x7c13c8281109a 0x234014802b0fde) (w 0x220401d86d1108e 0x19c20480b08053 0x223406f88cc811b 0x1d5439041298342)) (q (w 0x150409685f701c6 0x1fac42881290b6e 0x1b440d08847011a 0x1ea403588810076) (w 0x1fac2d18850811b 0x1b44421884700ce 0x1fba094c08d109a 0x70434a80891722)))) (q (q (q (w 0x5e406b86d70646 0xfcc4f4888d117a 0x23442681290162 0x1b4442181a1108e) (w 0x1ea401488810076 0xa3c00f87ee8053 0x7e3d4802904f2 0x1fe4368871d1085)) (q (w 0x308c1a6402984f2 0xe541b480df0113 0x22f436b869513d2 0x2bc05383f300ce) (w 0x210c0d088470052 0x1ea4440803b0da2 0x27a40444029803e 0x37c36b8695108e))) (q (q (w 0x2bc1f988cd117a 0x211c014884d11f2 0x72436888430342 0x7c3d488810076) (w 0xcfc011401f8496 0xda401e872e8053 0x243c118805f078e 0x5cc0bc80df01ae)) (q (w 0x7c19d884700ca 0xee0d084df0046 0x27a40d68ae7015d 0x215c057405f8962) (w 0x12c4421869104f2 0x137c32380dd02ee 0x7c19d81a10da2 0x34a044c03b0046)))))) (q (q (q (q (q (w 0x114c22382dd0246 0xabc044803d06d2 0x5cc1ea8063121e 0xec32380dd02ee) (w 0x8c00f833b108e 0x5e201dc1a109be 0x37432380650e5e 0x5da044c1a1108e)) (q (w 0xec01b808900be 0x7c19d8843108e 0x68436884df0046 0x17e25881ac8077) (w 0x5dc044c4b1046d 0x1b4442181a1011b 0x29e011801f0676 0x48e1f983fd110d))) (q (q (w 0x2134050803d0d9d 0x12c426c83fd0246 0x374323806502f2 0xec44080a701be) (w 0x1b44421801f0676 0x7e01188470342 0x61201dc2d305b1 0x274422f403d810a)) (q (w 0x29e13282e68143 0x1fba06ec341174d 0x17b41f641238d3e 0x2e430c41298f52) (w 0xb8c17382c3025b 0xa1434a867d069a 0x70634884570512 0x48a10ac2c30c31)))) (q (q (q (w 0x1542091c023067e 0x68c43a42318406 0xa3e31288d48497 0x22ca157c6a908b9) (w 0x16d42d882790a82 0xb66097885a85a7 0x210a180c1590959 0x1d3a19dca4709ae)) (q (w 0xcec20883c78cbe 0x1fbc091884d07e6 0x9e4348433b8052 0x165432384430813) (w 0x1444523833b05a6 0xb4e091884d0a16 0x28dc221c3f30941 0x162c42183c711f2))) (q (q (w 0x1fbc42382d310a2 0x142c091884d0052 0x1b6409442d38a22 0x155c14182ff0682) (w 0x8c2888123109a 0xb4c0e681c90532 0xa43f7874f04fe 0x16dc12e868e8253)) (q (w 0x2144523833b131a 0x1fbc3a782990252 0x724091884d0052 0xa3a094c2d3039a) (w 0x10242db425d8a82 0x291c19d825d05a7 0x976091884d10a2 0x104419dc4a11085))))) (q (q (q (q (w 0x16dc229c3f3088f 0x9742ab869104f2 0x48c42685110252 0x48c223884c8253) (w 0x1bb416c425d87e6 0x14ec42442d98956 0x16b410d846704da 0x21041d2884b0b0a)) (q (w 0x1dc205885505b2 0xdac19d839f0e9e 0x1d3c03b835f06ca 0x19ac46d86a904ba) (w 0x201c011845708ba 0xa43f78123109a 0xa3a12ec3f30252 0xa9c171428f948e))) (q (q (w 0x20c13e827b0e72 0xb04133852b00fa 0x259432381df08ce 0x150414788510ac6) (w 0x213c091884d100e 0x233c22b867d0cd6 0xb4c01487ef08be 0x8c10d823305a7)) (q (w 0xb6612e8123109a 0x21344d9825d05a5 0xb4e09482d90246 0xf0427b85bd05c5) (w 0x98c587835f0d3a 0x117435484570cfa 0x14ac21e836f0d22 0x77c1b482c10a5a)))) (q (q (q (w 0x158c4b285610c8e 0x21142a0828f10a2 0x211c40388310f92 0x233c4278123109a) (w 0xcee01487ef08be 0xcec1b2cb6f0b6d 0x26cc12e845705a6 0xe7c4c88123109a)) (q (w 0xb642c085870b0a 0x259442841298252 0x201c2a0828f180a 0x233c3f7884f0246) (w 0x115c1b2802908be 0x48c42681291096 0xc6c254402984ba 0xc8c02b41298b96))) (q (q (w 0x142434b866e84bb 0xb9c29580b90556 0xf1a147c1df05c6 0x1fbc35d878b003e) (w 0x101a00fc023067e 0x2c3c24e83e917fa 0x19c2169caf306a2 0x17cc022801b0bc6)) (q (w 0x57c0c182e505ce 0x1a3c31f8673115e 0x7c2f682d30d16 0xd0419f87a90fde) (w 0x201c41887c9108a 0x8c01485bb060a 0xd4200fc8510a82 0x1ba4336869515f6))))))) (q (q (q (q (q (q (w 0xb8c05c828f0556 0x2d0a147c1df05ce 0x8cc4d9868b0a06 0xb041998647069a) (w 0xd4431d85088467 0x19cc467868b0a56 0x2114119828f0cf2 0x15b40ef83050f92)) (q (w 0xa3e1d68aa68467 0x7c2b1823312c9 0x213401485bb0a82 0x8ce01188070246) (w 0x201c2e8829b05c5 0x16643a742d38052 0x158c323835104fe 0xb4c2f28123109a))) (q (q (w 0x2ca422b868b0cfa 0x77c119850f0c4a 0x155c0118029100e 0x48c00f8965109a) (w 0x14fa00fc0230de6 0x376403802301ba 0x213413f84530e9d 0x213406e85b70246)) (q (w 0x376204801f0246 0x22aa119c39f06bd 0x10bc18042d384fe 0x15bc420878b073e) (w 0x274425884b7098a 0x140c425845f09b2 0x23341c788430d82 0x197c3a78411081e)))) (q (q (q (w 0x16cc2db858707e6 0xa442380dd1092 0x7c0118123109a 0xcfc3f7401f8812) (w 0x204200fc023003e 0x1a82011c8191392 0x1362014c3fb07ee 0x1b0c22e40dd898a)) (q (w 0x269a16cc3730247 0x80400a8249058e 0x4841a880b5023e 0x2dac254411f8306) (w 0x47c1a64183894a 0x44c08b86ca823f 0x28605085748403 0x24c1468bf30f55))) (q (q (w 0xc06476881e858f 0xcee40b86d30f71 0xd9642e81431055 0x11821c7c0490c21) (w 0x1b1427143c1854a 0xd642b78838878f 0xed441643f786aa 0x185a205c34107f7)) (q (w 0x604186830f064a 0x115c31488c3080e 0x12ac1e28c1a881f 0x114e37e834e888f) (w 0x1ee2246c0ed0cf5 0x66450344ad8816 0x137e07683ec89af 0x28a0b7c16f02e1))))) (q (q (q (q (w 0x2141ed40a3814a 0xa2c45386c8814b 0x138e4f4881c82e3 0x251411b816d0589) (w 0x2a444fa416d805a 0xa7e1b9829e89ef 0x46e54f87eb0235 0x1e4c3ab83370b1d)) (q (w 0x2f6c36d886a8a5b 0x2ecc24183028a77 0x71c0e685990bca 0x73c5e182568607) (w 0x154603a87488907 0x158617b85e71765 0xb22c0c0cd0371 0xa4c2db458b928a))) (q (q (w 0x158e2b185b68b2b 0x143a2d6c52115c5 0x14d659d84310a6a 0x138a2d9c1970e89) (w 0x25b452444e3930a 0x172e4b689ee8b7b 0x2fa118c5170461 0x68439b40bf86ae)) (q (w 0xb1e22c82c68bcb 0x181220dc3570835 0x7342f545f38bde 0x1c60a280708bd7) (w 0x1ce039827f08a5 0x2da451b8303133d 0xc0e48a871c828b 0x30e2229c8e30d26)))) (q (q (q (w 0x300c2d84605855e 0x26442c986d50b6a 0x1dbc07688088c33 0x191e0a18a0a8c77) (w 0x612337cb990479 0x175a27cc4f91422 0xf215cc4350572 0x183201ec45d0c4e)) (q (w 0x1eda306c2cb13ca 0xcdc3c34697810a 0xdcc0c3469d8656 0x1b1603381788d87) (w 0x1b3e255870d095d 0x16b62bf85ad0b09 0x1eca2e5c4730b95 0x292368c8110202))) (q (q (w 0x2b2233cc6791232 0x1dda36ac44d13d2 0x1b0c162881101ea 0x1b6e1fe882a8db3) (w 0x7a2148c2910ac5 0x158e2d681e98bce 0xb140c383730da1 0x6241fc8ba28ddb)) (q (w 0x2ad42b846fd835a 0x1c3654889f08ae3 0x1e0238ec5570da9 0x1aee3d88b0b0d76) (w 0x16aa189c31308bd 0x16ae2a18b9b11b2 0x207c09b8b7d0f0d 0x1b243a4472195e2)))))) (q (q (q (q (q (w 0x127422e81010c4e 0x13be60884ee8e5f 0x22aa39bcbf71011 0x1884012473993ca) (w 0x1d160038b548c43 0x1d3e5b483cf146d 0x18623aac50d16c9 0x1414413461991fa)) (q (w 0x2d6c409478b9052 0x1f2658589f28f63 0xf6a3f7c6f10aa9 0x197411647f98d52) (w 0x201e39981848cbb 0x2d82416c4870de9 0x21063f98b69040a 0x15fe2bf870b0b09))) (q (q (w 0x5e2215cb190855 0x2c03180e105ae 0xb5e0a1831481c3 0x1c2e2658c4b0951) (w 0x21aa3c9c3370f25 0x2fea421c82109f6 0x21c0c942f585ea 0x11a459c48458296)) (q (w 0x1d3c54f48479692 0x297c3f94849930a 0x65c42247f394c2 0x14c4064846a908b) (w 0x17e4425c5cf0ba6 0x177428384d490a3 0xe9430d83a10dba 0x2c743ec43a7874e)))) (q (q (q (w 0xa8a26ac1b1036a 0xcfc1fd42a3961a 0x26604c81208bbb 0xcf43dc86a7102d) (w 0x1df43ff83fb0816 0x12cc1fc86a087f7 0x245438782370942 0x9f4348440b88ba)) (q (w 0x1df640e85008e1f 0x15c3ae83370ded 0xfec3ff887d131a 0xc5237bc6250d16) (w 0x1b9409e849d0176 0x37c4c947b988ba 0x275c01c82f90432 0xac05882f500ca))) (q (q (w 0xfec0d086f7006e 0xe60d0817c8057 0x49c358802b015d 0xae1fd81a101ae) (w 0xac0bb832309c9 0x213c19d803900c6 0x21f42f2847b0fd6 0x9e42b380e302fe)) (q (w 0x61409784571156 0x68431387ff010a 0x12c425083f307f6 0x117448a886d035a) (w 0xcc4030402b8dee 0x12fc587862d01aa 0x4c430d86110d42 0xd7c1c3802107ea))))) (q (q (q (q (w 0x2dc13d8085014a 0x22425540398266 0x4dc42f8039073e 0x614097802b0f32) (w 0x1aa404285671156 0x117422b863d0c4e 0x1ffc43d883d0fc2 0xae04b86f710da)) (q (w 0xe7c258872906bd 0x129201cc4af0952 0x18fc1cf86cd1002 0xe409781850f9a) (w 0x1d7432f87fe8073 0xae2ee84ad0056 0x2712030c3fd01b9 0xc3c123822b0172))) (q (q (w 0xbfc16e40978622 0x2c652e8056815f 0x13aa06ac5571769 0x81429e40dd80ea) (w 0xc2420340df8422 0x1dfa093c49d00ae 0x4c63bb84750c0e 0x1dec50085930b95)) (q (w 0x1dd44f884750262 0x10242da413188da 0x11b450089f10b26 0xfbc01541338eea) (w 0x2b1a0bec4750efe 0x1dd40be8ad308c6 0x4c4236847308ea 0xc6c2e941318266)))) (q (q (q (w 0x4ce62284310772 0x1d8438682d30e7d 0xcfc3b287750d1a 0x1de422b83410ec6) (w 0x1bd4099417d8262 0x11542ec817d0ede 0x27c423983ef0056 0x4c423a877f0eea)) (q (w 0x4c41da87688263 0x4ce13f873e8263 0xaa0bec2af16a1 0x12d43274211966a) (w 0x114407042198966 0x1a0a070c14b0b66 0x2a7a0a5c2a5135a 0x2cec015422b899e))) (q (q (w 0x1dec07a8814848f 0xb76076813081eb 0x1bac5ec42f58bda 0xc26291844a85f3) (w 0xaa188c5d70055 0x157448b418b8316 0xb7616e876c8663 0x89e11383a90ae9)) (q (w 0x1a2219dc7450055 0x1df21dcc82b11d6 0x1aec5bb43fb8526 0xa440f742098412) (w 0x37606e875a8897 0x189c39786d30e6d 0x6bc33b447388ba 0x209a256c1b10366)))))))) (q (q (q (q (q (q (q (w 0x28a2257c82b1472 0xaa25acac70bd2 0x14340f444bf92ae 0x1e14030880a83d3) (w 0x10c40154523902a 0xab6156802a8863 0xaa159c2b30055 0x1744015453d8bce)) (q (w 0x172e2e7802a8b67 0xaa2e7c5d30055 0x143401545d18baa 0x174e47a802a8a1b) (w 0xaa285c5bb0a15 0x173401545c98b92 0x171e2e3802a8b9b 0x10ea217c42f0055))) (q (q (w 0x10dc015443b8b76 0x10d621a802a886f 0xaa15ec5bb0579 0x16ec28842b7856e) (w 0x1756509802a8a23 0xaa2ebc7a10055 0x2b1c01545dd8d32 0x17a656d802a8bcf)) (q (w 0xaa303c8b90055 0x1124015462d8e0e 0x18f6561802a8893 0xaa33bc5bb1555) (w 0x1f8c01543cb8796 0x1a662dd8b008d1b 0xaa358cad30055 0x16ec47746bb9622)))) (q (q (q (w 0x1bde58c802a8dd7 0xaa383ca250055 0x83401547299682 0x1cbe554802a841b) (w 0xaa39bcb270055 0x283c015473f964a 0x1d76491802a8e8b 0xaa360c6c10055)) (q (w 0x295c015476594fa 0x1dbe59c802a8edb 0xaa3bacac50055 0x2e2401547318e62) (w 0x1e664ec802a8ef3 0xaa3d0caaf0055 0x2b5401547cd977e 0x1f865d6802a8fb3))) (q (q (w 0xaa3f1ca290055 0x16ec570400f801e 0x20064b7802a8fff 0xaa40bc96b0055) (w 0x2d9401541bb8376 0x96012802a903b 0xaa176c2ed0055 0x280c01541b7836e)) (q (w 0xafe15f802a907b 0xaa2f5c5bb0bd5 0x4a4015484f967a 0x15862b0802a8253) (w 0xaa0a2c1450055 0x1e0c01545358a6a 0x1b3e2dd86ce8f07 0xaa310c6210055))))) (q (q (q (q (w 0x158c01542b98572 0x2156584802a8ac7 0xaa3aac7550055 0x10ac015484b9096) (w 0x211e423802a8857 0xaa2ddc5bb0e15 0x2144015470b982e 0x215e5ee802a90a3)) (q (w 0xaa25ac4b50055 0x20b45bb402b83d2 0x20b6475882a83d3 0x2eba42dc059179d) (w 0x205242fc45f0a0a 0x199c405486d8cce 0x208243dc81510eb 0x2206415887d8cce))) (q (q (w 0x2054443c2a5080d 0x173c2ec84549123 0x54609c8150912b 0x206244bc3410f45) (w 0xca402b48a187de 0x22961ae8c1c8653 0x229e25284450ced 0x1a2c454ca2d0f09)) (q (w 0x1b843a448ad8c4a 0x2e0c22e862709ee 0xfbc40c84750912 0x22c63d188ad101e) (w 0xd6a459c55107d1 0xe9c31881f90972 0x26d401080b9020a 0x203420e859b0126)))) (q (q (q (w 0x4740bf88050f82 0x28fc1dd8477003e 0x265422e86e514f2 0x17c42a684db005a) (w 0x2054312871514e6 0x203c45888ad0496 0x10ea049c4891032 0x53c2538175018a)) (q (w 0xf141e880931012 0x28fc2408b0b0f92 0x6644078477090e 0xad2049c8ad1162) (w 0x1a2082c199029e 0x64c12c804f013e 0x1e52027c17502ee 0x3a4027812f1562))) (q (q (w 0x61c162802101c6 0x117420e8a790dca 0x10f42368451003e 0x1d9c3e0880d06c6) (w 0x203c04981051012 0x22c445681990a02 0x86c1678b7a809f 0x1a61a381ef17d6)) (q (w 0xda2049c58b0b35 0x67c3a484d700d2 0x203c0a68501009e 0xcac45888ad0332) (w 0x22c4456814d1006 0xd041918068813f 0xf443a4809f02f2 0x14040278369033e)))))) (q (q (q (q (q (w 0x22c40cc880f09ae 0xcb4450404f915a 0x664407804f13d2 0x173a027c8ad1162) (w 0x203c3e44069819a 0x3a614d85ce813f 0x47a08ec4170b95 0x20340778a1b0282)) (q (w 0x225c0a6c8050f82 0x189438a802282f3 0x5f453f86128047 0x5f40c5880882fb) (w 0x2744011842b1026 0x2054027880f08be 0xfcc1ca8411081a 0x8e40784f71522))) (q (q (w 0xe841ed8acd03a5 0x106420f80e301e6 0x1b641b982d90f46 0x1d9c3e0880d029a) (w 0x189c31286330d16 0x11743728a790d52 0x203c21580f39022 0x25cc40a414d803e)) (q (w 0x204c00f80f3033a 0xe142658809029a 0x8c28084b10e0a 0x1c3427b8a91009e) (w 0x3ce0d2880f1776 0x1a2c00f81790ecd 0x117431386250c66 0x8c28084cb1012)))) (q (q (q (w 0x200c0d28bbb0e1a 0x200a011c80f01e6 0x1e8c2a884eb067e 0x228c3d140f3868e) (w 0x2c5c3f4414d803e 0x1fa20bcc07700ea 0x2024079817d8cbe 0x10aa079c0230e92)) (q (w 0xdcc20b88110d6e 0x203c00f814d0f96 0x6da0a6c7a3009e 0x203c0a689f1075a) (w 0x4bc403414d809e 0x203c4f8843113da 0x105c515419d809e 0x7c24887cb06ba))) (q (q (w 0x1d9c0a682ed033a 0x5363d1804f0996 0x5320cec5ed07d1 0x5e440780f3020a) (w 0x1fa2079c0230e92 0x13a20a6c077068e 0x1aa40bcc8110c7a 0x414404845d0c0a)) (q (w 0xfcc1e283cf029a 0x11dc04f8815003e 0x3cc51f84870496 0x8c3a4880f009e) (w 0x5343028178813f 0x205400f845d0d52 0x11fc44d8405079e 0x8c3a4847513ea))))) (q (q (q (q (w 0x66404f832d07e6 0x13c40781051012 0xd7c2658702813f 0x4bc0a1895b1012) (w 0xcac47b81710d16 0xa2c200809f0f46 0x8c2a880230e92 0x200c40a809f0f46)) (q (w 0x203c125819c820b 0x1e8c0118551020a 0xad2082c475013e 0x203c4a48473025e) (w 0x1e8c01185510e92 0x17b424b414d813e 0x1d2422c814d0346 0x27e04f87a30046))) (q (q (w 0x7c23b810501e5 0xcfc0be40f3813e 0x8e011874901e6 0x2b5a079c4b709b1) (w 0x9f44c0410595be 0x5c623e801e829b 0x1d7a0bcc2790d11 0x4dc01e417d8cbe)) (q (w 0xb945d282e2826f 0x6761cd80a88333 0x1de20cfc1dd05d1 0x1ca4123881d0192) (w 0x10c423a85d68193 0x4a43b241a38d76 0x4a640780c9048e 0x203c21889ed153d)))) (q (q (q (w 0x15440d580a883f3 0x38c035846b004e 0x18fc3d1815f030a 0x11f40d686cd02c6) (w 0x137439b83cd07aa 0x7e4097815902ce 0x203c06484310bae 0x202c31684b109e6)) (q (w 0x2052013c1290346 0x24b41f983fd13de 0xeb42bb880b153e 0xdec1bf850f001e) (w 0x10c4407846b06d6 0x4a60db839f004e 0x38c08a849d0f45 0x10c4254812f0252))) (q (q (w 0x58e23a85228253 0xec42b785a10be1 0x1a3c4ad8987115e 0x58c40c8a1f0d16) (w 0x204c29885b1102a 0xda452683ad0706 0xe442ec844f1136 0x11ac3c285cf06d6)) (q (w 0x31c38380cd1006 0x16c09487c30fc2 0x203c0db84a9073e 0x9e01385030862) (w 0x202a02dc5d901d1 0x203c01383810112 0x126c4a38184804f 0x2bb430e86ad00f6))))))) (q (q (q (q (q (w 0x3e407f86a10c9e 0x9c40788568113 0x298c1fa8088818f 0x20143e0880d0942) (w 0x2454013801f092a 0x10fc361408988ba 0x9c00f8089035a 0x204422e891514f2)) (q (w 0x200c3338815018e 0x18fc3458a1e8113 0x203c0f487490d92 0x4d4013817f0bda) (w 0x202c40180230f0a 0x25c2d240898112 0x1c5c01e807b07be 0x8c3c28135065e))) (q (q (w 0x260c340880b11b6 0x117c22d866708ae 0x205440188050f82 0x181c2a080ff0ada) (w 0x9c00f83731022 0x2d2204bc08906d6 0x1dbc184800716c6 0xda421784490fc6)) (q (w 0x82c04b88fd0ab2 0x204428682110c0e 0x203c044836b06e6 0x2282044c027003e) (w 0x25e28588150a32 0x31e02784431015 0xb642f6814f1665 0x7c456880f1022)))) (q (q (q (w 0x3a42048a3681d3 0x2a7c0638369088a 0x2544404880f0fd6 0x202c25083fd102a) (w 0x1c3c5fa40e9809e 0x19d413c87e9069e 0x20143e0880d146e 0x17b2094c6250d16)) (q (w 0x1b6416c841715d6 0x1d2407481291022 0xff41ff83f9102a 0x31c45689511012) (w 0x202c25082370962 0x7c0168945009e 0x31e40787eb153e 0x2282074c9511011))) (q (q (w 0x1a5447140c7818e 0x58e02788748253 0x140c47e80970f61 0x202c4a88809018e) (w 0x6ae0b18815009e 0x204c04b81ff1021 0x265433188a10bde 0x6ac22d89d5005a)) (q (w 0xd6c3578ba10dde 0x12844a8816307f2 0x202c11b84bd101a 0x201406383bb009e) (w 0xeb42c983d8812f 0xffc3a48067012e 0x12c41f98163102a 0x254411b84a11012))))) (q (q (w 0x31c027880b115a 0x58e149874e812f 0x1f0a0d5c33f012d 0x21cc0fcc15302ae) (w 0x1d2414981a10bca 0x12c433383ff102a 0x22b425083f3046e 0xd7424781ff812e)) (w 0x13c40580c706c6 0x4b3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,69823878815973622005727400),(6,1026919682631073931),(7,8670996659068286460018),(8,810742502202146832),(15,14362787926),(17,123707273224246),(18,121510666362994),(19,986406528108871734),(20,15053052125886106181698),(21,1121525515335147634),(22,420),(24,1630359),(25,1040418382992457758),(26,436899747497394250),(28,8080619713538214322190),(29,136904768463029),(30,3154370586),(32,247723820579020822),(39,123707272880182),(41,517972787932479526),(42,129207784038539),(43,60),(45,115456573587507),(47,23624130657),(48,7584096285),(52,1098993768202395762),(56,2170458015767001554963035999928337),(57,270241818246070289),(63,122406174417886809864421391),(68,581898014015761143377825095703),(70,6936696433977169444961),(72,27808651527886044909617183),(73,63228026216470),(74,62124487524369),(75,100067236012086),(76,10330541499786878697489),(79,8301872602766084071478),(80,58830449360938),(81,66498631664601462463430801),(82,1504242962169978911),(83,11437229050620616556559),(87,75264635128894884081246356),(88,224856839094306),(90,1288183427136430099),(95,2028471242300489109506482273075206),(99,112162400788534),(100,68917110632761708053446770),(104,13208337187767973240879),(106,9187564044875917033643),(110,8855085735305684672543),(111,127006882013353),(112,66496823753066854281781387),(116,119858982035510),(121,6510305360),(122,8855256894083166822423),(130,1085497268072366281),(134,23623114843),(141,75264044905129473217806470),(142,134155586125907),(143,53174921293819926874320208159058345994),(145,5839044630),(147,32439284260886),(148,29059063855),(149,557129238669591922963502260255),(150,2312442300355490579888528234397719),(152,123709487775768),(153,684626311486234648),(155,50030933434397),(162,616566985978867816384903127154),(163,1825580289944514897476308764278790),(165,777520040665260331767813251119),(166,3991996744684384869592982791661288652735299618),(168,4243165518152532975645),(170,1121528814205796521),(173,8855279415932480438384),(175,157232243359766),(177,9187564043224904753297),(180,8855473083357954695207),(182,986372987299749910),(183,66800826086393288456257672),(184,136901412724822),(188,1450044),(190,136349106503727),(193,66499000698567076326113426),(194,157232243359758),(195,188022327492678),(196,23623114832),(197,70730573176183745253277810),(198,8892398125847945208020),(200,409868251980709917),(204,93702598165046504173453352),(206,7674750846158937112716),(207,11437229051170372370439),(209,1017937225542459506),(213,102816551952438),(214,23623114844),(219,990912328974811250),(220,94018043199622),(221,1116972981198831730),(222,124804368777350),(223,14905419600110310195234),(224,34458555273569442103345186),(225,1080993112984207494),(226,121510666264714),(233,1558296054712582170),(236,2089335797133173826439968242941962),(242,10847144907794660253702),(243,10847144912192706764806),(244,1026944424796692625),(245,1396179110094872614),(247,1425454),(248,131955691233424),(251,819750800968704134),(252,8080493645739030790198),(255,66196252608710420770594870),(256,8855405529915917942896),(259,193520556802128),(260,8412728694399401336862),(262,9187577556224219463794),(264,1058472919313989746),(265,8892344068353730928655),(266,2312442301262406305528384630046738),(268,117269494288334069109948482),(275,1630361895557357579),(276,1040455773166362759),(277,9187505490933130649757),(278,10994736881380184383498),(279,1058472916629209118),(280,277330306866150144393750085666),(281,183632065593358),(283,794716),(286,837765199746654346),(287,86447051359343370377756719),(290,247606446115881703097323814922),(291,1017933926738837618),(293,1085492869622636697),(298,1121528813870096557),(299,1121528813870252205),(300,986405978353066038),(301,53332153016342),(302,189),(314,100067437764751),(321,9187564043773251289260),(323,21475172369),(326,188022327394326),(327,8670960626971792859293),(328,1121528812326477993),(330,8892168412026620747834),(335,12618090917005437362198),(336,1121528814071316649),(337,53171148235782918548197830368667328518),(340,11289668611578937106450),(341,11289920815357093109778),(342,100617462112370),(343,335),(344,1080963972637270070),(345,99517816004722),(347,100617327632498),(348,1017931725836279922),(349,837769598330101906),(350,837769598330101875),(351,62678270173213),(355,103371201177208933120139334),(357,86871082655759),(361,29058523153),(362,136355885252793),(363,12765556771658043711519),(364,6912925718),(366,1013393482733314071),(374,1053963273782337650),(378,68008792679818029053501463),(380,960749673774033640112840310822),(384,1441271740009513050),(385,28790628449),(388,134702188298408),(390,117570471175457090184601610),(392,124258908258418),(393,57181517660230),(394,1558295504352788506),(399,1121528814205984976),(404,483357),(406,9187505493131415257245),(408,136904701452454),(413,1035946121862733938),(421,71946493676244855658828510660783128590),(431,183623811153934),(434,8855419042361449373723),(435,1504246260973486094),(442,8670987639222433071242),(446,157233317142550),(448,1026944424931451095),(455,117570803266390011985125382),(459,1013430876397363345),(462,123159665287320),(465,828762947891413043),(467,156546838469044241108595462569802571333638),(469,12175328519691929477130),(472,183623811153990),(474,59),(476,1080966175620202544),(479,183624683593798),(480,517946396431958042),(483,3357676746823233151001),(485,9003029041347177382002),(491,270246216292581401),(493,183623408467982),(496,1085492868750606512),(497,483376),(499,1085491217066877073),(500,2080555022),(501,1771099121151404851214),(502,26390359621646),(503,991347),(504,1288061931101593622),(507,199027308986435),(509,8892344067805116891281),(515,3691397142),(516,177),(517,1837523630058856514),(518,1026944424327389329),(519,136123914096138964260731154650329780404230),(522,47832447205401),(525,2332724718724998253256490438705158),(529,12470404365078758055954),(530,12470512451469814947858),(531,8412701696994047139994),(533,1058472921327566962),(535,120410819158130),(536,120410953375858),(538,118211661160562),(539,120410684416114),(547,8892321555856307388570),(548,124259109585010),(549,1121528812326428718),(553,7584096303),(554,991348),(555,432),(557,416),(558,428),(559,424),(560,32438948806682),(563,463901001343385614),(573,125358755643545),(577,1121528813870391469),(578,1666395090622799925),(582,409860005374976025),(585,74961665925842512922214550),(587,2080555025),(589,103375628089504463476916294),(590,2080587798),(591,9187564043217656315964),(592,794704),(598,247723820377620494),(599,886437612163849164542370693178),(602,74962071826278524663537778),(607,1062978720179241074),(609,1058466873409265803),(612,202317723697169),(614,1026942225773822109),(616,1396211548909133874),(617,3959832618),(618,199027308847139),(620,6510313552),(623,247724369865023502),(624,436896997980028950),(625,16175046832),(626,6510051359),(627,1504264404458881038),(629,50031738740750),(630,708176662587380121594640662619),(631,72544035183602647588659226),(632,1121528813870399702),(634,66528171753532),(635,1121521666641600657),(636,10552519497145680912398),(637,7583785007),(638,616566986015657720641381187614),(643,194620672491619),(644,194621209395299),(645,15705333875),(646,129208120270962),(647,15705358563),(648,15436898419),(649,1288077325875011610),(652,75264524655623515695136942),(660,15089945614031377539106),(662,69518990660566599514447894),(666,70730241089731879131857010),(668,132505983885488),(669,131956428898385),(670,136905640812658),(671,463901001410535438),(674,247605539200129040543652315146),(675,31133049948863736691679246),(679,463901001343385631),(681,13208413748962376736809),(682,13282196226605859799080),(688,9187564043223428407410),(689,9187537018878160076914),(690,1085494518957547689),(691,3154370582),(692,794653),(693,1117024664621220008),(696,7342531893376476957884493351698472),(697,188022327369750),(703,581900130225930512271197724686),(704,806238351946498182),(711,270241818246037521),(712,25840603807761),(714,1085495067505189009),(715,1058458625931436205),(716,1121528812594897041),(717,1540294300586926102),(718,131957301805228),(721,8121098337),(723,1085491220019650705),(724,1396172513025007638),(725,36574175471421786637598734),(726,1058470170803470504),(727,50031738871839),(729,134155586650226),(733,68010157991083818116857971),(734,1085496168627806416),(737,175925820252177),(739,134705409843314),(740,134705409581170),(741,134155586912370),(742,124808731189362),(744,1099002567986659442),(745,842271545871089778),(746,1017933926604423282),(747,1117016966630621298),(750,1121511768218574962),(755,74962071826278524797993074),(756,8892389116448459006066),(757,9187564043223495450739),(758,963870386419859479),(761,126456119107681),(767,7583793199),(769,517946946456313882),(771,1058473471284658290),(774,72541378996549230384111642),(775,10552519497145680912406),(776,14351864145614343323654),(778,14647012050793696149510),(779,14315123789751604543522),(780,8892389114799929794740),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,995413728706117746),(785,991336),(786,413),(787,3514655),(788,3547451),(789,1062978719844090060),(790,124259646742642),(794,3449113),(795,3514649),(796,3547417),(797,8043600154838469697559),(798,1062978720179503218),(799,3383583),(803,12765628834200420835359),(804,8486322008206566809616),(805,16175112241),(806,3187043),(807,14315123807345938333762),(808,3186983),(809,188030850195478),(810,3186987),(812,1085496168560730313),(813,797232803033186448),(814,14905446625006609326090),(815,385041),(816,270242369075757070),(817,3449191),(819,925793),(821,3547439),(822,3186995),(823,56221766037669437796352171),(824,282270278373146871828672757766),(825,3383607),(826,1085494517279613073),(827,8117553798412569755763),(828,1400660170740457503),(829,50031738740758),(830,3547447),(831,8080583716078418059286),(832,3416379),(833,1396179110363324454),(834,8892357587952868188320),(835,19261038684),(836,491568),(838,986399381619105906),(840,48),(842,3547457),(843,1080950779504091151),(844,8670983144970533838963),(845,3318099),(846,12483526717),(847,925743),(850,1499182),(851,30239724134425),(852,3514703),(854,3187027),(856,614090803705735665615608791154),(858,8486511180284925698087),(860,12281176079),(861,15168348274),(862,1523868),(864,8671014676764995158130),(865,188023401275474),(866,66498484090639526938230929),(867,1302574),(869,1080944184179867760),(871,8080637785666051260531),(872,8486322015906839584791),(873,1288077325875011598),(874,1085495068847743176),(877,1080966171660525626),(880,157232243326993),(881,1558304301049438237),(882,3514715),(885,9187505493132153798771),(886,12618608874397790560338),(889,1531950),(890,1026944424931451080),(891,129208120156274),(892,2351163),(893,175934142292028),(894,1837662168725332034),(895,571983915489858026226276548746),(897,120960977158219),(898,74961702814824861019668632),(899,990912325082046578),(900,1504246260704862239),(901,136354610167922),(902,1026944424528289937),(903,385065),(905,8043744303020015943879),(907,1288061931101593614),(908,3925385788800913585832645493327613874873155590),(909,12618090908207934595091),(910,9187564043226448634056),(912,8043618172539943247899),(913,4685796233235572398658551666794634),(914,508960087361183766),(917,1058466323049701515),(918,9187564045425672847533),(919,8855495628300301713522),(920,1049459124130234482),(921,287),(922,1612345298024849446),(924,238060374720559),(925,127006881923177),(926,172627285393434),(927,8671010171516100378738),(930,1117016964818419826),(931,9187564045425740382433),(935,1121528813870227632),(938,1058472916428152946),(940,1117024664621220021),(942,1117016964482875506),(946,1099002568590942322),(950,1099002566443196530),(951,8338874179505261527154),(954,986406527370879090),(956,8412701704137785655410),(958,1085491219214500000),(961,1121520566325100658),(965,8634112156672665083962),(966,175929444130845),(968,1292580925502439455),(969,126454307012669),(970,12765664862997775466522),(972,71335294367411545180586098),(975,9150638968851158327395),(976,1121520564311597170),(984,8634112154473641828406),(988,50032745373715),(990,1085495067773632685),(991,1396163716932059167),(995,837749804301860922),(998,8338910223695174844530),(999,21476286523),(1001,8855274911783164182555),(1003,8855274888140710928435),(1004,1058472919582457970),(1005,36835720118286),(1007,2454431560583041301546289728946210),(1011,202317723664401),(1013,136904500150425),(1015,15053083657681976754216),(1016,747786514375157185341655736334),(1017,75264524642111064458494120),(1018,1085496168627699915),(1019,132502963200081),(1020,235850210787342),(1021,136354475983053),(1022,10551947485560669921311),(1023,8670987648570161209459),(1024,1017931725567844466),(1035,1017933924591100018),(1046,1080966175620202557),(1054,127243907139973097386860582),(1056,75264524664630714949877934),(1057,1080987068354265135),(1058,716158662482206859),(1059,38386042735230309766337391595998986354),(1060,1121528813870309552),(1061,73753072219680453824766066),(1063,1058473471284396146),(1064,75264229494198740293148786),(1066,129208120057970),(1067,72846451641952924212052082),(1069,8117414163180929843339),(1071,517973337956999210),(1078,131953609941046),(1085,131956429209654),(1086,123157785485370),(1088,131956429242426),(1091,63225878470678),(1094,564563830191873523129261367439),(1096,8855256873742201479190),(1098,115460667285618),(1100,1504264404458881094),(1101,125358554357963),(1102,2941249),(1103,2629919),(1106,136354475909272),(1107,990912328907702387),(1108,175934075535414),(1109,3547184),(1110,12215091254),(1111,3449209),(1113,819734300642762774),(1115,8264979067335235330075),(1117,3383599),(1118,193520556703775),(1119,1693419988130340967),(1120,436893146400636950),(1126,1085492868750647441),(1127,3481959),(1128,1012721393541574235948121702410),(1133,3547423),(1135,11142297321521979711530),(1136,132502963167313),(1140,2482463),(1147,21475319856),(1150,1085496717980950733),(1152,10551974489564368805902),(1153,32989308600346),(1155,8412728728488691105946),(1156,1044962122311065775),(1158,837768498281513018),(1162,3514721),(1164,3481935),(1165,2170465435547780508135207559380998),(1167,3449143),(1170,707150362641645626),(1175,72846340947976033335107729),(1179,3481903),(1181,1010267275345448851108805279782),(1185,30239791300630),(1186,3449175),(1188,2080587793),(1190,13208386729564038815782),(1192,794715),(1196,270242369075724302),(1199,3416411),(1201,71032730754029767500349595),(1209,132506856513737),(1210,8633787858466026315806),(1214,132505111175335),(1216,487304290122605574901487157182466651111458),(1221,777501306705948902544131424303),(1223,120410080493651),(1224,129207784546474),(1226,3449203),(1229,1053963273782313099),(1232,32989308665882),(1236,1040449725516931207),(1239,1116979576859156510),(1244,9150666051479267508390),(1245,8707921672960638042284),(1247,990912328639144095),(1249,13208332681418425950255),(1251,129207784136843),(1254,13651108582383788974135),(1256,3481963),(1257,11585073225236054728730),(1258,3416427),(1261,1035914781552861214),(1262,810742502202261534),(1265,131953073455153),(1266,131951059410991),(1268,15302631633),(1269,1035946125889290374),(1270,120410617782426),(1272,125359426822348),(1274,136904500322508),(1275,1080993118353195178),(1278,1558304301117038618),(1280,1085492869623087313),(1286,1044962120432017543),(1291,118211594494102),(1294,1058466873409683661),(1295,21475319837),(1297,131953677172766),(1299,53332421525578),(1301,1053963273782313164),(1302,2621469),(1306,1630365194696540234),(1307,1121528813870252208),(1308,13208413754460270772294),(1309,819754099772031030),(1312,1085496168627437740),(1314,1693529397926690937),(1318,130306826453197),(1320,68916704768357243251392650),(1321,8412701700842472407194),(1324,1657386792527863855),(1326,1842027227269890082),(1327,124806650757288),(1337,1116992770998689846),(1339,127558852821206),(1340,3514711),(1345,5903674262249538740366),(1347,1044962122311319752),(1348,1080993118353596618),(1351,1013430326641533073),(1357,1012654900665982928595003260938),(1359,136904500240588),(1360,8560329705972183711912),(1366,1121523315976364201),(1369,1085496718383489169),(1371,2621499),(1373,1058466873409249419),(1375,62129386946608),(1376,1121521114201645228),(1384,1121531013564825808),(1388,1085494518957662409),(1390,127558852821063),(1394,1040455773166428295),(1398,123615100291544634567647238),(1399,13318999609771288756258),(1401,2621493),(1402,1058470172011749515),(1403,127008761258150),(1404,136355885252797),(1405,14315123789751940145186),(1407,122407096840658888262115334),(1410,3547195),(1414,21475319861),(1415,14905419600110645796898),(1417,100066027610166),(1418,819734303528853558),(1421,120960977551507),(1424,8670987648019666911370),(1430,13651113095330338922551),(1431,616566986052654815771297906832),(1432,120410819149978),(1435,98416425255046),(1442,995415378779332754),(1444,8523413684433464967302),(1445,8892375604000980631728),(1446,8412701704141543784598),(1447,1053939631262097546),(1459,8892141388778314014750),(1460,1121528814205984944),(1462,14362820694),(1463,3547313),(1464,990912328639144093),(1466,1288079525166833695),(1468,981871586695684126),(1472,7896044219949998620695),(1473,963870386016215063),(1477,1396163716931960863),(1478,1008893184392421391),(1481,4543799557155107736773363735101585),(1485,1504258906229702670),(1488,14942313113000029519938),(1493,75264524628598619060306077),(1496,1117012562409168989),(1497,1121530463808970936),(1499,1085497267669303441),(1500,1085496717511073962),(1501,1026944420635943057),(1504,75264229273503114548084790),(1508,10884029392041627942946),(1509,9187564041576979857568),(1510,8117526762517664342156),(1512,1121528814205984849),(1514,13208332681419566800943),(1515,1825580289944514910987658006249487),(1516,891425031574052344718489354278),(1519,819741997224288271),(1520,711652309847171095),(1521,1085496717980688557),(1522,1288077325338140697),(1523,8892357563211104788625),(1527,8855419025868774957083),(1530,247617327739620402908436430882),(1532,66498483964537087903039633),(1538,108203104088588605979025455),(1539,113648177709826069249294394),(1540,614090803558139169737283010694),(1542,837756396002205711),(1543,9150269673679834308631),(1545,1080949679992873053),(1551,1022435325195247754),(1555,1058470170803527819),(1556,1080950778497736734),(1559,1040455771018895529),(1570,990912328303599755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e4327838f0f29 0x12cc0a183870042 0x2024163809309d6 0x12844a2895f04b2) (w 0x7c11b802d08b6 0x202c40287c1101a 0x1e8c06383bb009e 0x13aa049c1ab1006)) (q (w 0x1874205425980f6 0x19ec07580e504b2 0x202c40287c1101a 0x6ac40187a3009e) (w 0x6ae049847d0ece 0x39403d861d0df9 0x7e40c2815f0026 0x20143e0880d025e))) (q (q (w 0x11f43b387a3115a 0x202c0d588090126 0x189c31286cd009e 0xf24213401388ba) (w 0x21b41ae82930b6a 0xfcc0098b15101e 0x22b40d588090942 0x25c063804f1016)) (q (w 0x31c0ff88a48027 0x3a4027880b0026 0x25c1a3804f1016 0x24e16682bc8027) (w 0x25e1b0851f150d 0x25a063c9950059 0x2ec443740978a3a 0xbdc56080088357)))) (q (q (q (w 0x2062004c09705f6 0x22bc48f85f105ce 0x16e42088010812f 0x72c0e8827904fe) (w 0x21e4290851f039e 0x192c34840118502 0x73e1da88248397 0x73c34880110de5)) (q (w 0x4433388648023 0x20aa008c1cb10f2 0x278c1a741cb8d3e 0x74634f87b6839f) (w 0x1c320fcc4a31689 0x4454f41ff8022 0xad6008861884b3 0x226a15ec01106d1))) (q (q (w 0x4423d42c58022 0xb3e0088906858f 0x27c217bc01113d1 0x4452842fb8022) (w 0xd860088a0086b7 0x179a1b4c01113e9 0x44006437b8022 0xe0e0088684801b)) (q (w 0x1faa1c2c0110999 0x443a343878022 0xe4600886b0871f 0x2d321d0c0110dd5) (w 0x4452943c58022 0xf66008873e87a3 0x2d2a206c0110819 0x443bc44198022))))) (q (q (q (q (w 0xcb6008832c883b 0x3a20fc0111775 0x44213400f8022 0x10ee0088be6884f) (w 0x1bd221ec011125d 0x4446644438022 0x92e008824a88db 0x46a239c0111119)) (q (w 0x4436a411b8022 0x120600884f688f7 0x10aa243c0110e39 0x443f9442b8022) (w 0x128e0088bca891f 0x62a0f4c01103d1 0x441f0418b8022 0x8ae008822a87c3))) (q (q (w 0x12d2104c0110411 0x445d544a78022 0x12d600888568967 0xe02064c0110191) (w 0xf342de40118022 0x20c408086528703 0x7bc11180a0879b 0x133640d835906aa)) (q (w 0x27541d887f707ed 0xd4c22e845b0d52 0x1fe21fbc56d06aa 0xd1c3d3845d00ea) (w 0xa4c3a6835506a6 0xd043d343f787ee 0x133435480a509af 0x7bc1aa835308ba)))) (q (q (q (w 0xcfc40d43f787ee 0x1afc46d83f109b7 0xfea1f8c1010ae6 0x137a1fdc411034a) (w 0x18d448c83670132 0x1d437086430c8a 0x1dac16e83fb0e9a 0x2661aa83530496)) (q (w 0xcfc40d81350fb5 0x10a4254436780ea 0x20cc418812f0886 0xcdc1e383f107ae) (w 0x16dc0d3818d0ed6 0xa4c33a877d176e 0x1e241b3874d0822 0xfdc41c83570132))) (q (q (w 0x12dc10d80908133 0xaf4419832b1322 0x14342f486bb0192 0x24619f881b06ae) (w 0xa942e28b050e21 0xb7c1ab83590122 0x26441a833f1036 0x2732048c3f71072)) (q (w 0x206a04cc35706b2 0x1afc34a833f156e 0x24441881010ae6 0xd4c15780a48123) (w 0xf1e3f6836786aa 0xd5416b40918122 0x23f421542d786ae 0x24426b43d78a1a)))))) (q (q (q (q (q (w 0x20cc0c8878887e3 0x33431685d502f6 0x1d7415e82bb0186 0x7341278251056a) (w 0x41442089bb0436 0x143416f8355097e 0x20e41a383f11036 0x30e04887a707ee)) (q (w 0x20e406185930855 0x31c04c40c387ee 0x206a061c0c30133 0x2443d380c30682) (w 0x30e2ca874c8123 0x30a063c3470f4d 0xf6c1d8807507e6 0xd541a9845f1232))) (q (q (w 0x30e2a083470f4e 0xc4a082c8cf08bd 0x20dc1ac83530186 0x41429740c38122) (w 0x5ee0ef835306b2 0x24441b80c30fda 0x1fb41b387a68123 0xe5c3a640c38682)) (q (w 0xec403b883507e6 0x24643d383db1132 0xd4c012845f06ce 0x5ec41b407786aa) (w 0xb7c03b80c90a1a 0x20e4048883b0fda 0x206c04c80c3099a 0x25140c340778186)))) (q (q (q (w 0x20c41ab8353005a 0xf34063407780ee 0x20d423a80770187 0x246451c8899107e) (w 0xb422f89450cc6 0x20dc1ac835506a6 0x136a0bdc0911076 0x31a04cc0770132)) (q (w 0x32406140c785ae 0x1b9453c80c71066 0xcfc40d850d08ba 0xb7c03b817b0132) (w 0x117c4e88a3480ef 0xd641aa80771072 0x1e0a03bc0911076 0xd144024091885e))) (q (q (w 0x1d1437f409980ee 0xf1a061c1cd055a 0x201404c87a70686 0xd6c254407780ee) (w 0x2c842d64099875a 0xc443b782d10632 0x14303820b0b96 0x8440fa850d000e)) (q (w 0x17d4276863a818f 0x19a445780970c4e 0x176411782670cca 0xa642d98341034a) (w 0x1c8c12682790f32 0xe0c0c685b50436 0xaf41c88991080a 0x10e423b802510aa))))) (q (q (q (q (w 0x15040ea80c70dee 0x1c28686070416 0x7d40f981ef000a 0x17e410640978422) (w 0x181c2868097018f 0x10aa04bc21103ea 0x84413b817b9322 0x25e04b850d1692)) (q (w 0x1cba0bdc50d02f5 0x11240c6856b06ba 0x18f42d682ad0f42 0x82c286817b00ba) (w 0x63604b82110c0e 0x143417585f90b65 0xbac061875c8323 0x844286819105e2))) (q (q (w 0x25e0c680970c0e 0x63404b8b210fb1 0x15ac36040978a1a 0x1c4a061c59d038e) (w 0x17e4360418d88c6 0x6342e5837b08ea 0xd740c6c0970a1a 0x18aa0c8c50d0c56)) (q (w 0x646286819106c6 0x14340e482ad1541 0x16b40f682ba839b 0x736286884f039a) (w 0x8f20c6c6f70319 0x2a843e6833d0016 0xf2c102826f0612 0xe4c1bc872f0832)))) (q (q (q (w 0x25c286835d15ee 0x5ec0c882530af6 0x61204bc18d0dee 0x2a6a0bdc07b0282) (w 0x16d2072c07701ca 0x9f430f418d88da 0xeb415e419184f6 0x7ce2148b3083db)) (q (w 0xaf2105c4330789 0x19f45c5420d8852 0x9ec161861e847b 0x102c20380570e1e) (w 0x1d72126c0770d22 0x188c437424f8a1a 0xd431181aa84a3 0xd43118860806b))) (q (q (w 0x164c31e839f04a2 0x25c30385410722 0x7d420b8431018e 0x10ac303821108d6) (w 0xd6286837f10aa 0x143421a86bb06f5 0x6ae55b882a818f 0x94615d87590399)) (q (w 0x9443ae81c91811 0xd744c883c90472 0x31c0e1850d0856 0x70c1e48c27006a) (w 0x31c215850d0b26 0x15fc1b24251806a 0x14ec4f2860d0596 0x73461782170156))))))) (q (q (q (q (q (q (w 0x15404b875d001a 0x15611781ef0a1a 0x21413688e909f1 0x75457c82db10b6) (w 0x72415689b90b66 0x9441a2822f00aa 0x14431081ef0b26 0x8d411d863d079e)) (q (w 0x6e402c805d0472 0x86c1b18035018e 0x146286842b1322 0x143455687a10019) (w 0x2d24231876e80ab 0x8e411a823b00aa 0x10ac4c880350016 0x19ba02ac0510a1a))) (q (q (w 0xacc13b81f7038e 0x20044288311109e 0x1540dc84350572 0x10ac4c8803500a2) (w 0x160412340518a1a 0x26440288775083a 0x14628680350856 0x1dc041807d0c21)) (q (w 0xf4025830c80ab 0xd043db405980ee 0xc1c415805900bb 0xb0c57d805504da) (w 0xb9c17186910172 0x21dc3ee881502d2 0x24dc016891f0d3e 0x2a0a055c05708be)))) (q (q (q (w 0x1c3c30f40c7832e 0x8f20e6c0770816 0xfa422b869104ca 0x15242f842178202) (w 0x6d439a87d4846b 0xc3410c4239835e 0x8dc31383f902f6 0x86603b845d0942)) (q (w 0xd4017837f0421 0xcfc11f81ee805f 0x43c08a8733067a 0x11ac20b8a26806b) (w 0x21741d2837f006a 0x188a108c02f1116 0x21ac23a88930e76 0x172108c37f0422))) (q (q (w 0x115c33e82e701da 0x8f640a84770ef6 0x75411e8a2710d5 0x11ac20b833d0422) (w 0x21741d2837f006a 0xfa201ac02f1116 0x1f743db86970432 0x8c2108c81510ee)) (q (w 0x84211ec27b0592 0x21ac42e81ef0682 0x8fe15787088423 0x18fc3458a2d0f2d) (w 0x1b2a128c7b7030a 0x1a920b3c16502ce 0x20b402b42538d2e 0x189c131871684cf))))) (q (q (q (q (w 0x1edc22e83b91206 0x9be41687971056 0x99a13bc03d03dd 0xe1a0a9c15302ca) (w 0xed4415416593da 0x48c1ef84a0855b 0x1eda159c3e9055f 0x4041f442d181da)) (q (w 0xb6e3db869705af 0x2052175c7d304a1 0x7bc1a0833d05b6 0x159a16dc84d067e) (w 0xb6c21983c501c6 0xd0419f87b703de 0x159c352415382a6 0x54e0a982ac85b7))) (q (q (w 0x20aa178c9e50d21 0xafc3cb43078682 0xd04415815310ba 0x73c1a0882c8613) (w 0x274a0cac19b032a 0x1e5c41683090272 0x20ac40a815310ba 0xd34191808c8273)) (q (w 0x4e406b841f10d6 0x64c047845b0d02 0x189434581950682 0xd1c083800b000e) (w 0x12ec42e408d868a 0x2340a4879702a6 0x140c2ec85d0820f 0x7bc5ea832f0c16)))) (q (q (q (w 0x222c3aa8885068e 0x1c9c37288cf13fa 0x544312845d08be 0x4bc42e8477109a) (w 0x56c41580cf019a 0x5243cb8153000e 0x41c1a28815011a 0x23411b886a811b)) (q (w 0x444028408d820e 0x32c44a8892819b 0x21ac3ad80c70902 0x101c126865f0536) (w 0x1f7442680f51122 0x7bc0a9885d10ee 0x2341a28815068e 0x44406382f08197))) (q (q (w 0x32e1a381ef0196 0x8c2067c30504cd 0x10542fb836d053a 0x224c07a828d05b2) (w 0x1f740ff8481109a 0x189438a88150ef6 0x73207ac45d14f2 0x9ec07a886b161a)) (q (w 0x189422b868b0696 0x33c065806b011e 0xd141a3881503de 0x1f74059800b000e) (w 0x54c42e808d10ee 0x2132046c30700ee 0x7bc10b82f103fe 0x23e04687b7067e)))))) (q (q (q (q (q (w 0x2174047848d1055 0x23e04687b702a6 0x125a059c4771099 0x2cc3ad87b70202) (w 0x107c046808f0ef6 0x1b4a047c08f0ef6 0x19ea059c34d113e 0x3740ff884d01de)) (q (w 0x54c42e833d1056 0x23c40a808d0f6e 0x37441540cb8ef6 0x54c42e833d083e) (w 0x23c40a808d0f6e 0x16bc352408f8196 0x23c5f7849c8197 0x33e0a9808d0f6e))) (q (q (w 0x213406ec47705b9 0x2343db80cf0202 0x2fbc1298250819f 0x23c0a9808d0f6e) (w 0x1272047c0cf102a 0xd0c13b40cf8202 0x3d623e877a81df 0x1852083c0771235)) (q (w 0x1dc30d413980ee 0x56e03b861c82a3 0x193a0cac07711a1 0x1dc308419b80ee) (w 0x73e03b8afe839b 0x762126c07715d9 0x1dc3ef41d980ee 0x94e03b8ba084a3)))) (q (q (q (w 0xc3203fc07700fd 0x1dc0a3426780ee 0x9de03b8670828f 0x1c214ec07717ad) (w 0x1dc38c407180ee 0xc1603b840e85e3 0xa208fc077023d 0x1dc37e402980ee)) (q (w 0xc2603b840a860f 0xe9a151c0770545 0x1dc001430d80ee 0x1de03b8bf48007) (w 0x57a189c1670839 0x18e408f8901008a 0x6b436b869511b6 0x43c25888150ef6))) (q (q (w 0x107425480e3022e 0x57e21887dd10ee 0x57c0ac85690f2d 0x4620afc05d10d6) (w 0x27b419e8341058e 0x10c40af81670626 0x44254415f82a6 0x12720b3c43102be)) (q (w 0x59e0718167025e 0x59c3db8011137d 0x143a0b3c15f0862 0x11ac0d1837f001e) (w 0x10c40af81670626 0xb941a382d082bf 0x16cc40a829b09a2 0x115448f85d90eda))))) (q (q (q (q (w 0x59e442850f005a 0x178c2f0833504a1 0x2214311845500ae 0xbec1dd87dd00a2) (w 0x224a0d1c4751126 0x3b440a416782ce 0x189c34a811f067a 0x21dc22e84570c6e)) (q (w 0x1b2c02e80430fba 0x23c0af8167006a 0x68c23b877b08ea 0xcfc19e8210806b) (w 0x101a01ac03502be 0x38c232845500b6 0x57c10884751126 0xcf419f8815006a))) (q (q (w 0x16e0bf8720806b 0x128a02ec17f05e9 0xc2c134408f8966 0x1a543358185069e) (w 0x47e22e84570c4e 0x20a20afc78d0f01 0xa9c1744167956e 0xb2412482308347)) (q (w 0x188c272869107f2 0x12a2108c4a108aa 0x1b5c45e42498862 0xb261bf8a0c84a3) (w 0xf2082c1051299 0x2f943b442d1825e 0x1c6c14e42e58f4a 0x9ba14fc29f06e6)))) (q (q (q (w 0x176408e426f8fa6 0x51a08ec8bf0d86 0x11409080b5002a 0x1160e68616802b) (w 0xe205ac50d0edd 0xbd6042812187fa 0xc2e1b987f908b9 0xa0a189c7d71029)) (q (w 0x56a141c5570bd6 0xfa424e8081027a 0x1f04406830901ca 0xc2622e862702f6) (w 0x1a92197c2c30699 0x4c43b8433f961e 0x73428d86168263 0xa9410e82210b82))) (q (q (w 0x143455041cd8362 0x88616581ee843b 0x1a21a5c3af084d 0x5741054069886a) (w 0x83c01f415d8222 0xaf201fc0a9015a 0xa2430b40ad942e 0x426084833a8417)) (q (w 0x1f1a107c29303dd 0x21621a9c341076a 0x207a1aac86712a2 0x4540c9814f12a2) (w 0xed4410808b032e 0x2fe2045c34106a6 0x5d208ac3b7038a 0xe6415e806707a6)))))))) (q (q (q (q (q (q (q (w 0x64e236818d0b6e 0x9e40c982810119 0x19ac08a83750fe2 0x144421680c508ae) (w 0x7bc1a2833b13d6 0x5240cb815d000e 0x45608880c700d6 0x2342ff83231725)) (q (w 0x65c0ae834703de 0x576062842d0292 0x64c04e825d02e5 0x65c21680c502ba) (w 0x22c08880c70292 0x10ec1668172818b 0x19e056819300ce 0x28dc2cc8297091d))) (q (q (w 0x36406d849308da 0x212c2db40d781ae 0x5dc0ba8093013a 0x11cc033844d089e) (w 0xd140cb80d701a6 0x4440a480c70682 0x19c34f808c80cf 0x7bc1a08115018a)) (q (w 0xfa033c08b068e 0xbdc070403f833a 0x140cb803f032e 0x21140858063010e) (w 0x1a8c1d5400580ce 0x86433d403f8272 0x1284470862280c7 0x6c00e805280cf)))) (q (q (q (w 0x12c02680a08037 0x21e0e78b0e803b 0x22e4ed8c2909c1 0x219a046c01d0309) (w 0x28da049c2d90566 0x66a04ec3f304f2 0x12f41fc849b0d5a 0x12844a28919077e)) (q (w 0x316016845f046e 0x166412a844d1799 0x276c091406580ca 0x13418540938126) (w 0x1b0c20d807b030a 0x251448c83bf07f2 0x8dc25080ff11b6 0xb6422b802d08be))) (q (q (w 0x54432b40c786e6 0x35e45b885281a7 0x31a06cc1530d95 0x40415940db90ee) (w 0x19e13c806681c3 0x203408087c1018d 0x9b2049c0930202 0x222085c1b1035e)) (q (w 0x203406240898202 0x4565e481988223 0x1d24091c3ff0941 0x1e4436941398202) (w 0x476281811c8293 0x576284815b0dbd 0x5ce26c83dd03a5 0x20bc033c0670d21))))) (q (q (q (q (w 0x200a0bac0d70286 0x5ca0bbc8230432 0x11743138185096e 0x64e55b882082e7) (w 0x254406b417382e6 0x66e0bb8820832f 0x116c4af817502e5 0x21820b9c4570d2a)) (q (w 0x19e0b9885300ce 0xb720b9c3ef105d 0x19ec35e80230496 0x50c01e81ef0686) (w 0x9da0bac06702e6 0xfa424e84070102 0x92c1a1880305ba 0x257c3718af30f0e))) (q (q (w 0x5ec22b869508b6 0x676414845d0c4e 0x1d2c12581ff1701 0x2142b3865f09f2) (w 0x1174313819d03de 0x19c0ba809702fe 0x67650f878482eb 0x71616e847716d9)) (q (w 0x8c0ce41d38ffa 0x2dd40f7834303a6 0x189c34a81750cf6 0x5d6033845d08ae) (w 0x74e180824b0c75 0x9e420881a50ef9 0x197c45584f90ea2 0x11743138457010a)))) (q (q (q (w 0x20240e981268433 0x1a5410c81ef0686 0x19c0ba881f08ae 0x4040288b6c80cf) (w 0xb0c13b417581c6 0x1274203806d00de 0x2082037c05707d2 0x168c415410d821a)) (q (w 0x866417882103a7 0x218442e85a310a5 0x19c10c80cb04ab 0x97613386168433) (w 0xc9c19280470512 0x118434884eb0cf6 0x18a023c2a51342 0x19c40a87dd10ee))) (q (q (w 0x19c10c88810cce 0x218c023886a859b 0x50c166880b0fa2 0x11e10c80671102) (w 0x217410cc66710a5 0xc32023c067008e 0xd7c00b838d0932 0x100404d86e10fce)) (q (w 0x189438080750516 0x1a7c3524017827a 0x19c04dc82b00eb 0x180c027413d8196) (w 0x4f40b981430656 0xcac37d4047808e 0x115c34a885d103e 0xb361da881e8517)))))) (q (q (q (q (q (w 0x197c3524047808e 0x2052186c74b0603 0x20ac43580ef00c6 0xd9442e88770fba) (w 0x4040e2406380ce 0x3bc33d8815068f 0x20ac1b2885d00c6 0x32c43e406380ce)) (q (w 0xc9410540cb84aa 0x15c3488267064e 0x199c3e888631016 0x21f4275867b00f6) (w 0x86403380630196 0x4f414540cb80c6 0x3f4069406780ce 0x1ee410a84070332))) (q (q (w 0x1a7c1d282850512 0x200c4148691069a 0x5ec33e86951046 0x275426a845711b6) (w 0x27c0ce40d388b6 0x56c35984250202 0x191c4fe87b9087e 0x19ec0408167074a)) (q (w 0x1354069814309d6 0x115c46d869502f6 0x116c4ea845d0dca 0x32c04b8067059a) (w 0x11e023852500c6 0x882031c3010e81 0x236c0bf87170686 0x1304103406788ae)))) (q (q (q (w 0x2454183409f87ea 0x32e0728ab70d26 0x26655d8099084d 0x21aa069c3b502e5) (w 0x149410840e580ea 0x4f62cf882f0f8a 0x1aac27341439042 0xa042bf88ab073e)) (q (w 0x676333882a82f7 0x3ba103c8210286 0x42c108420b825e 0x84604284570cd6) (w 0x86606983d7008d 0x5ea110c0890565 0x5ee042889307fa 0x7bc0bd86670421))) (q (q (w 0x34c28685250686 0x204182417b8432 0xfa4142828900f6 0x8845b642558d22) (w 0x1434023817b0192 0x5d412a417b81a6 0x86443580e51016 0x81c0bd87d110c6)) (q (w 0x271c39840e581a6 0x91c1778b37109e 0x5ee2868051005e 0x13d2103c3ad05f5) (w 0x86625884cb0d3a 0x11a105c20b0955 0x11c072820b0022 0x81e02380e5040e))))) (q (q (q (q (w 0x5f42b381e9181d 0x5e420c417d96da 0x131c26585590d3a 0x69c16741798886) (w 0x197c0978b810e96 0x69e0bf803d0ace 0xd0c0f7817d0432 0x5f602380e5040e)) (q (w 0x9e4254844507c1 0x21401e811f025e 0xd0c0f7817d02f2 0x39402382070d32) (w 0x1e5c0a985ba82f3 0x47c09781350502 0x1ae41a181ef007a 0x11c0bc820701ca))) (q (q (w 0xed4417417982fa 0x81e194878482fb 0x39402780dd110d 0xa7206ec17902e6) (w 0x101c0b5820b854e 0x40435e849d07d2 0x86624a87c51006 0x13c110c101024d)) (q (w 0x5e406e8b6d0432 0x12d206ec0e5008e 0x11c06e817982f6 0x2a240fc837a8433) (w 0x26ea0fcc50d098e 0x2bdc4dc80c3038e 0xdd40e183ad03ea 0xd0c286881702f6)))) (q (q (q (w 0x205c10c81f915ea 0x143402380e502f6 0x1d5405a40c381ba 0x2d628685d5085e) (w 0x7d628680c90969 0x103402b8a8f0d39 0x11c41580950e96 0x1af40938022812b)) (q (w 0x22405a81f5012a 0x30c28680c916da 0x256072804701ba 0xd0c0f784f51315) (w 0x1a740bf84570c52 0x1c542ed85f48187 0x12a41a5820c81bb 0x4bc0b640e582ae))) (q (q (w 0x7d6080816d893a 0x7ba106cc0d0d49 0x62436b83430252 0x20840a1882b07fa) (w 0x266c0de85d68253 0x4a20a1c2ed0e0e 0x12c43434129876a 0x54c3cb81830e2e)) (q (w 0x5fc042803907fa 0x6f611886228313 0x4f410cc32b09c9 0x4bc20e8b6c827b) (w 0x159c01e821701c6 0xed441042319006 0x74a09ec13d0517 0x74e09e817d0432))))))) (q (q (q (q (q (q (w 0x3240a88503044d 0x2db44ea8325037e 0xa1414480fd01ee 0x954110845b00ae) (w 0x218c405886b0d22 0x74c43488210fa2 0x34c04a8047027a 0x3ac2b341298252)) (q (w 0xd0c19f81ef02a2 0x92c3bf8b0d07c6 0x4d409f813b0f36 0x21fc3f2882f01de) (w 0x30a09ac6250d16 0x25409484b10996 0x13fc52240c3808e 0x4ee38a868b0706))) (q (q (w 0x1504311413d8c4a 0x1964061813d150e 0x254094850b026a 0x7bc55b81ca8187) (w 0x189434580c30686 0x14d416a82f28187 0x60c60f82b700d2 0x9244cd81430bae)) (q (w 0x10c44d4801105da 0x7a4033806280d3 0x110c0d384910496 0xd0c32c81ef0316) (w 0x72a031c17f00d2 0x18c1a181ef160a 0x30c094809508ae 0x1f141054063808e)))) (q (q (q (w 0x221c20383e9093a 0x1a741a6406782d6 0x13c1a3806680d3 0x1254312868b00d2) (w 0x13e0318129008e 0x127409887c50029 0xb74248812707d2 0x1af40b580230496)) (q (w 0x189422e86330c4e 0x19640c584f3092a 0x13c094809500c6 0x41554015808e) (w 0x1944336819903ca 0x2bcc19a82890c2e 0x8c4348834d0382 0x149441187c51006))) (q (q (w 0xb448f804f008e 0x54312868b0356 0x714093400180c6 0x435e80230442) (w 0x1692000c0630252 0x152c31140158052 0xc2c0c082d88053 0xa241428304808f)) (q (w 0x1aca027c69100f6 0xc32031c42502b6 0x17cc06b809b0b4e 0x3bc1da802500b6) (w 0x19e00080d302fa 0x1a2c55b8197103d 0x180400a40c38c4a 0x301c2a185290bc2))))) (q (q (q (q (w 0x94061813b06ca 0x1a4457987150e02 0x209c3e28823069a 0x56312868b156e) (w 0x185c12582891055 0x99c16e869d066a 0x200c0cd8691069a 0x2bcc41187c5103e)) (q (w 0x1ec55b86250d16 0x61424e86250d16 0x189c069817d002a 0x56000806708ba) (w 0x5fc16d824b1701 0x474257402580b6 0x4341b9802506ca 0x1c543668827103e))) (q (q (w 0x198c22e8a790c4a 0x34c55b8b6d005a 0x400a86250d16 0x9da012c0ef02fa) (w 0x2e2c3df814103c6 0x209c40f88030a26 0x9455b80d30002 0x1a2c313891f15e6)) (q (w 0x2db4312845d005a 0x12e40314015802a 0xe944fe87b9062a 0x61400c86e500f6) (w 0x6624e845d0c4e 0x17cc41084cb0d79 0x51a012c82f0492 0x13405b80ff145a)))) (q (q (q (w 0x1a2c24a804705b2 0x945b680478c4a 0x1f140698015025e 0x1a42012c001104e) (w 0x1a2c579807f161e 0x8340c240638c4a 0x5fc22e8627004a 0xef4026803e804b)) (q (w 0xfe07f8b9b07b6 0xa72012c3b50049 0x5ac20383e9017a 0x38c40187c509ba) (w 0x9244f681f30022 0x5424a8431083a 0x46097802501a6 0xcd405e85a90429))) (q (q (w 0xb402b8407123e 0x34c0088b6d0202 0x441387c51046 0x1274008c0251006) (w 0x6dc267878680cf 0xb1c41083ad0ad2 0x19c076876908ee 0x34c00080c90a1e)) (q (w 0x60128803002a 0x4400080cf16d9 0x61da80251006 0x222008c6870309) (w 0x5616c803d0d4a 0xc7c012c59304b1 0x1ee237846c80cf 0x28dc4be82730531)))))) (q (q (q (q (q (w 0xad421540bd84ae 0x14f417f85fc8187 0x13e040804e819f 0xd42040c3a3061d) (w 0x254416640d78512 0x16d208ec28b021b 0x11b43a84025804a 0x49e13c827f004a)) (q (w 0xc1a089c1130675 0x11b40124129849a 0x11bc091874b0526 0x4d623c84868263) (w 0x4d425583ad04b1 0x1e1c16489248277 0x18fc36681ad098a 0x125409d812f030a))) (q (q (w 0xa0a09ec0010aae 0x22ac5c0827905fa 0x5fc09e84570ace 0x5e4000834303de) (w 0x5fc1a181ef181a 0x12941f987f4827b 0x155c23181438072 0x155c2858537026a)) (q (w 0x7bc60684f1026b 0x155c0bf850b1212 0x16f20a3c13d0002 0x29020b5c55705ee) (w 0x5ac17684090f7a 0x42ab813d028e 0x19a09ec11d0136 0x61446d825107e6)))) (q (q (q (w 0xd0c09781ef010a 0x21409a40678276 0x19c285890903de 0x1cb400440678aae) (w 0x21408f82790506 0x13c4285834303de 0x409e811d00ce 0x4d63e9801080cf)) (q (w 0x20209dc38505d5 0x61432086810bf6 0x39404c8201025e 0x15740bf813b05d6) (w 0x20629986b90656 0x271c04cca890955 0x20457281c30766 0xa0455f408182a6))) (q (q (w 0x2041fe86a50277 0x2aea040c0010a82 0x7bc04282eb0456 0x51e0a986cb0686) (w 0x54e164817f07fa 0x4164817f028d 0xa044558250828f 0x54c0a3834303de)) (q (w 0x19c09e80010102 0xe1409a4081823a 0x4209ac17f0962 0x460bf87d31826) (w 0x3940a3cae501b1 0x157428581350022 0xd0c0f780850002 0x4608e80670102))))) (q (q (q (q (w 0x7bc00883fd0275 0xdf2008c5410686 0x1dec02180cb0df2 0x142c3ee8877028e) (w 0x1aac56e87088087 0x10c1fe82811156 0x142c48481ef08fa 0x47400080810022)) (q (w 0x4a2008c067027a 0x1f7443b82b301fe 0x3bc31286cd0cce 0x19c09e801116da) (w 0x29345e880388023 0xd0c0f78259010a 0x62435240438862 0x19e00084310456))) (q (q (w 0x266c06c86b90241 0x10c44d4804300ce 0x10aa021c00102f6 0x2ab43d085ad075a) (w 0xbf45d940678a1a 0x2a1c15e85c7073a 0x2140b5814305da 0x19c2ab834303de)) (q (w 0xab2033c06712e6 0xd0c0f780818d3e 0x44021800100ce 0x2db2008c11d027a) (w 0x23f412c4043818e 0xddc00140678a22 0x16fc2e280a50bbe 0x12a42558417073e)))) (q (q (q (w 0x19c414878b003a 0x159c09780b700be 0xb7c1a181ef007a 0x265422e86a90f8a) (w 0x209c31286cd005a 0x208c3e288270086 0x14e422340438002 0xf408f812f04f2)) (q (w 0xaf41a181ef010a 0x10c000847908de 0xc1a02fc11d0022 0x1c0c185406790e2) (w 0x19e11b80670962 0xf4097813f032a 0x8e41a181ef010a 0xb436686270cc6))) (q (q (w 0x17c5b6862508ba 0x10e008811d0086 0xa8a02fc0751109 0x9ec43b877b01d6) (w 0x42c08f828104fa 0x11f4042803d0ace 0x1a2c335834303de 0x26c000862508ae)) (q (w 0x199c06d40758086 0xb4331823900be 0x44021807516da 0x27b408b811a8087) (w 0x1d6218805f883a 0x6dc51583c915a1 0x18fc36681ad0962 0x1d9403a812f030a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c14a80250a1e 0xe441583f307fe 0x10c408985dd0242 0x11c01e407582fe) (w 0x1f14413807516da 0x5fc02f4075810a 0x1f3c012405f8862 0xa6c39e409b87e6)) (q (w 0x10c404d850f0622 0x6dc1cf80a48137 0x96423584cf06d6 0x26c0c481570402) (w 0x18fc34089190d16 0x4bc0c286410c8a 0x44c090803900be 0xe603a80850862))) (q (q (w 0x3fc11c824d00cd 0x159c3668663025e 0x2db4312802d007a 0x7bc04280750072) (w 0x10c00880010686 0x2122008c28b023a 0xabc36940398812 0x189c01c8b6d0202)) (q (w 0xed4000880308ba 0x151412186888087 0x4141d481db048a 0x1504160885f0ade) (w 0x16642db890d0b0e 0x97c1498291031a 0xbe202fc46d1046 0x1a442b3827d00b2)))) (q (q (q (w 0x7bc60681df08ce 0x1d2c414878b00be 0x200c15e812311fa 0x17bc0bf87c5104e) (w 0x144401686630b3e 0x88c269405988de 0x11e41da805880bf 0x384049881080b3)) (q (w 0x275402c8b6d02fe 0x474000804308b6 0xed444080438022 0x6dc0b18b2e80b3) (w 0x9641c08349149a 0x143423c84310aae 0x4bc46040678192 0x9643b489ed01da))) (q (q (w 0x9c21886db08fa 0x4740bf8067076a 0x19e00080590022 0xa4c33a86c10289) (w 0x4e445940758aae 0x5fc1a4807503ea 0x402c811d0022 0x21ea03ac06716da)) (q (w 0x19c5b6807503ea 0x312033c011023a 0x9c5b6880d092a 0x20440138b6d06e6) (w 0x15642b2821c80eb 0x26e3fd842a8127 0x24a063c3ad07b1 0x23f415e40938a1a))))) (q (q (q (q (w 0x108a065c50d016a 0x3662e285c10882 0x5da06dc1b502b9 0x2db4064881f0f8a) (w 0x39628788030202 0x12c12181510cb9 0x3f40c084670a7e 0x3c5b640eb81ee)) (q (w 0xecc36740898112 0x1eda005c00b02c2 0x254406240ef8cce 0x25d44d78b2c818b) (w 0x7da089c7a50f66 0x97c14c411784be 0x48612f83488237 0x2a82091c27103dd))) (q (q (w 0x97c4b1412984be 0x4e612f8374826b 0x26ea09dc25f1691 0x97c28c413d84be) (w 0x50e21e81ee827f 0x7ba0a3c22903dd 0x97c32d41538cea 0x57612f8b4e82af)) (q (w 0x8720b0c25f108d 0x97c049416384be 0x4c609881ee8127 0x150c2fb83030e3d) (w 0x5de1da87a482d7 0x5ee36381798002 0x1b3418380290161 0x1f1441188270c4a)))) (q (q (q (w 0xa60be828b076a 0x1d2a0bec69f02f5 0x9e455b817f87ce 0x5f40d5865f0d22) (w 0xa4312868b02f6 0x10443ab402982f2 0x5f613c827f0efa 0x1702077c0ef0f59)) (q (w 0x1e920c0c51b0a2a 0x1643d241838d8e 0x62e36381899042 0x1af20c6c081076a) (w 0x28b414f412b8256 0x7c08086d30a26 0x189c53c868b08ea 0x209c3d2845d0c4a))) (q (q (w 0xa40c682df0f8a 0x1d2a0c6c6c7076a 0x2040c641958902 0x65e1da8880831b) (w 0x22416c800f003d 0x3e413818d05be 0xd1c30786e10329 0x236c0cb87a5001e)) (q (w 0x3e1da802908ae 0x3e00780810d8d 0x10e41080430f49 0x206363800f076a) (w 0x4c400f80470029 0x1f1441088270f4a 0x3c16f83b50d8e 0x1eaa00ac0810052)))))) (q (q (q (q (q (w 0x472040c7ad12a2 0x2acc1c34015802a 0x5416f81208113 0x6360ad83068263) (w 0x1f41fc841b0d85 0xc2c04f83b10106 0x1f14411882706e6 0x29e435486250d9a)) (q (w 0xe7c1da882108ba 0x96400f800b0272 0x144401482df11fa 0x2e0988015001e) (w 0x1a2c005810d0325 0x63c4f6400b8c4a 0x270c1b5846b04b2 0x198c06484310a06))) (q (q (w 0x27e16f8121005a 0x27e04f83b5104d 0x9e4002869d069d 0xfcc1ff80250e96) (w 0x1894345881f01e6 0xf8c4a88126804b 0x27c2378121004a 0x54005800f05be)) (q (w 0x143a940258052 0x208415f85c30f1e 0x1a2c04f802510a6 0xa400581210c4a) (w 0x312002c2df002a 0x208c410882706e6 0x2c312868b156e 0x1616f8005003e)))) (q (q (q (w 0x16c3a581a5011d 0x40428986e1008e 0x1b1c3d28475003e 0x236c41387c505be) (w 0xa4007800508ae 0x3442a0838e8017 0x198c0058475003e 0x140078827005a)) (q (w 0x161da82df0052 0xc940fe81af0229 0x15c3488683064e 0x26540c084570cfa) (w 0x1eea005c2a5005a 0x52c47b400f87de 0xcac34a867d0c52 0x197c13c817e802b))) (q (q (w 0x53c21340258d22 0x16e081819e8053 0xbc02880cd02c1 0xc940de409f8a1a) (w 0x1a4402b87dd04f6 0xe2c31140cd8d3e 0x1a7c066886b0942 0x334229882a819b)) (q (w 0x8bc36385251086 0x336002809501a6 0x33441784fb1125 0x34c04a822f0d8e) (w 0xaec12740cd800a 0x156421b81290392 0x143405a80cb06f6 0x32e04a822f0d8e))))) (q (q (q (q (w 0x1406980cd023a 0x254443740cd85be 0x31c09c40d190c2 0xdec21b81f90986) (w 0x33404b80b50196 0x25411786c7013e 0x34c16f80050a1a 0x27e2af8a76812b)) (q (w 0x2d63d280e11041 0x32e00285250016 0xb7c0658259003d 0x167409e86c7012a) (w 0x32c12c84f08197 0x6e2065c005012a 0x2c6c4e38135028e 0x26443ff80991512))) (q (q (w 0x1406588fd075a 0x1714097898e8133 0xb44ca82a50782 0x2d61da80b48197) (w 0x140c10d857d0195 0x134c13e81cc8197 0x189434585df11ee 0x170422b867d00b6)) (q (w 0x265415285c50842 0x1b1c05a405b805a 0x25416f8259003e 0x2d402d8880816b) (w 0x26412c801f0a06 0x104a02dc2df012a 0xc7c5b48395041e 0x54c05e8330816b)))) (q (q (q (w 0x15dc453847b05ee 0x2d612c8557016a 0x1144051869d0d11 0x121c15e8a5f0076) (w 0xe542098279052e 0x16c2ab831f16d2 0xee00280950132 0x45c0b780070d9d)) (q (w 0x25f408d827509ba 0x138c22683310736 0x15dc453847b05ee 0x155c12c80b50076) (w 0x1404a82df00b6 0xa43c340078132 0x20ac410818900c2 0xd7404c85830196))) (q (q (w 0x62a014c007075a 0xb44ca85c5054a 0x140c0148a4d082e 0xc4a01dc0070132) (w 0x1c044ca85c514b2 0x105c4218625005a 0xec0148587149a 0x1c04c850305be)) (q (w 0x19dc23180de8053 0x121c0918157143a 0x155c5dc874f1566 0xd741b183ad0052) (w 0x4740028095000e 0x65c204872c800f 0x1e0038005012a 0xcb40f882c50741))))))) (q (q (q (q (q (q (w 0x1e9409586bd0902 0x14292800b1056 0x2522005c007012a 0x12040344017802e) (w 0x236c35480170e96 0x115c22e868b0c5e 0x20ac40f87a50c4a 0x1429287c51046)) (q (w 0x2c1da8007012a 0x72c36382df0242 0x155c1c7400b876a 0x25400380050016) (w 0x2e0338820800f 0x1f44431804f10d5 0x2c0ba806707d2 0x14003856d0066))) (q (q (w 0x2adc0ce400b8d8e 0x2c42186250d16 0x27c06385628017 0x1434005809708ea) (w 0x2e0038005012a 0x1434005802b0185 0x160028095000e 0x60a003c2a500bd)) (q (w 0x100c250400b8002 0x208402b823700ee 0x1d2a00bc8230f8a 0x15c34e84810992) (w 0x1c0406b80170016 0x20ac2c486250d16 0xed40e580051052 0x5e57785548017)))) (q (q (q (w 0xa610f827b11bd 0xae250809d0d21 0x265400086c70225 0x5ca019c005005a) (w 0x1a2c0b38033000e 0x232019c0050c4a 0xee22b88db00da 0x54413382a7080d)) (q (w 0x185c3788bd903c6 0xccc19a8a5d037e 0x198c312868b069a 0x10c005404f805a) (w 0x532021c3b50d8e 0x1a2c1a686910666 0xa401686630c4a 0x20a43c5882703be))) (q (q (w 0x2c2cf87c51046 0x16e00284570cd6 0xcc2f78043002a 0xec027401588ae) (w 0x23c0d2874b050e 0x2c2cf834d0d3a 0x208c3e286250d16 0x42f780051052)) (q (w 0x143c580150f4a 0x561da86c7104e 0xce00a83ef00b5 0x1a2c019800702cd) (w 0x1e00a80050c4a 0x12740648047003d 0x143c16f80e5021a 0x209c3e28007000a))))) (q (q (q (q (w 0x1d2a00ac1831042 0x92c0d282dd00de 0x2c1a6869d011e 0x4312868b000e) (w 0x4b200ac0150306 0xb8c173833304fa 0x1894345834d0d22 0xa4019c4570cfa)) (q (w 0x20a4413801503be 0x19ac00387c51046 0x1e1da800508ae 0x9f400ac0b1060d) (w 0x208c41080298d22 0x5ec31286cd0f8a 0xee312868b156e 0x5e40bd80250015))) (q (q (w 0x18943458ab70076 0x1c015800a804b 0xae1da8821004a 0x1424184091481) (w 0x2c00380250aae 0x1c5c3b040058056 0x200c0118206800f 0x65c352800b800a)) (q (w 0xae0058196804b 0x288c01dc69f0049 0x1ce2000c02b0002 0xd1422b826f0902) (w 0x9401580010076 0x2140034001832e 0x16403a400797ca 0x14008811d1016)))) (q (q (q (w 0xae0bc8489004b 0x2e352800b0049 0xee0bc84750049 0x2f9408f84810265) (w 0x11743138085000e 0x5e422e862705ca 0x94005802b000f 0x2e0bb803b16da)) (q (w 0x9600286a50025 0x1403380111015 0x5e423a80118016 0xac0038b6c8057) (w 0x440bc80250912 0x123c2b08022800f 0x140a1844b0352 0x128c24484830aae))) (q (q (w 0xd841b4831f07a6 0x960bc800108fe 0x37c2e4803105e5 0x242478bb3040a) (w 0x29dc01281210ac2 0x11fc241841908ea 0x5e42ab8011000e 0x60bb80010016)) (q (w 0x1e40883730221 0xd1400283b51005 0x1619c80018002 0x2004c23b0001) (w 0x564000400b8ba6 0x9619080008023 0xaa2015c3b50459 0xcf40004031876a)))))) (q (q (q (q (q (w 0x10e37980008077 0x2027c3410001 0xc6c00040598632 0x17e18e800080b7) (w 0x2030c3170001 0x2dc400040678d1a 0x1b6395800080d3 0x2037c5970001)) (q (w 0xed40384075988a 0x1de613800080e3 0x2046cbe30001 0xed4001408f8572) (w 0x25614780008007 0x11a000c0350001 0xed40754035876a 0x25e1da8214808f))) (q (q (w 0x1712019c3b50065 0x3dc05c80bb0f62 0x276218870a8133 0x1edc3d9816b0f75) (w 0x1ec453985be8147 0x2d63cf88888163 0x10a05cca2d0f01 0x11c0c240ab8156)) (q (w 0x1a7c021404787d2 0x2f613186908177 0x404061c1710eed 0x10a063c5670d4e) (w 0x21402340c98a9e 0x15b402180c90362 0x11a064c45d0c4e 0x24dc22e86270216)))) (q (q (q (w 0x32e042804788be 0x324066c3ef1111 0x35e38a85f481a7 0x9410d805508cd) (w 0xb8c02ac29b054e 0xc8c199891f0c2e 0x15c0fd802d04f6 0x1ecc4ee81df0d22)) (q (w 0x10c069879d0f5e 0x34e28880ab011a 0x764293804d0149 0x12c01540a5901a) (w 0x1704052802b84da 0x2bec32a866d0062 0x61445580b704f6 0x20343e0856d07d2))) (q (q (w 0x1174354862708ae 0xb44ca845f126e 0x1a2c579803197be 0x20443d18a730c4a) (w 0x6fa025c04301a6 0x30140a885530a2e 0x3f4112821f0a0a 0x42c23380470132)) (q (w 0x117c467893707d2 0x247c0ef81eb132a 0x2960218085005a 0x80c112815b1275) (w 0x14fc233809901fa 0x14ac016899507d2 0x34e22f88cf03be 0x1f9405a888f010a))))) (q (q (q (q (w 0x334021859f014a 0x16340248044814b 0x119c42f80a10036 0x6c1bb81068037) (w 0x270c2e081eb054e 0x1ed44ba81df0aa6 0x1ebc3d989af0f76 0x117c46780a50f3a)) (q (w 0x10c0168995123e 0x18241e180be8037 0x30400182c309ea 0x78401080528007) (w 0xfa40c2801d0006 0x1704393845d0c4e 0x1c5411a802d132a 0x204c5ef80038c4a))) (q (q (w 0x2c43d8881914e6 0x1f0440688110f46 0x12c01689950036 0x32a022c0ab0086) (w 0x3b406140498ada 0x117431383e90da6 0x10c06480c68097 0xfcc11940a1808a)) (q (w 0x9e410d84fd0b0a 0x2963d9853f08ce 0xfcc10984a11719 0x2941658b6709fa) (w 0x114050845d0d52 0x28602185110156 0x42c023850501a5 0x167c042845f126e)))) (q (q (q (w 0x12c02185ef014b 0x5a05ac043010a 0x14fc2338203043e 0x161c03d85b8802f) (w 0x2d9c1f2801f0ade 0x121400b82cb13b6 0x30144e185410712 0x1ebc3d987b512ea)) (q (w 0x27444ca80b50f3a 0x28422f802d119e 0x1142f7859f0086 0x84178407b8156) (w 0x104411f880b06de 0x22ac13c85b707e6 0x115c1f48185016e 0x117448a86a90c4e))) (q (q (w 0x1f04406865f0e92 0x167c0468bc117be 0xcbc2e040a18f46 0x203412081d90bbe) (w 0xb44ca86250d16 0x28ec5b782a0816b 0x80c0ad87ee817f 0x41413580210712)) (q (w 0x2d405f40c180a6 0x61404c801d0182 0x1f042f7859f07d2 0x24dc22e862708ae) (w 0x2044016899508be 0x2845ef88130f62 0x11403d88110f46 0x11605585110086)))))))) (q (q (q (q (q (q (w 0x9a203dc69f1029 0x362050c45f126e 0x61407b82e1039e 0x77413283e90da6) (w 0x265422e86270d36 0x99c0d140b5805a 0x2d4136807900fe 0x117c0168937123e)) (q (w 0x2c3c57d864d0a0e 0x11416080430d22 0x1ecc43887d50ada 0x1a4413183e880f3) (w 0x26441c3877701da 0x144402180790436 0x68a03cc0cd0f66 0x12403c40b581ee))) (q (q (w 0x15457d40498086 0x2e434882e3000a 0xb04024879d0f5e 0x189434581df008a) (w 0x10c03c802d123e 0x964185801e800b 0x73c026880911fa 0x144402181e103b2)) (q (w 0xac408880d0f82 0x15b41f48185016e 0x117c49b845d0c4e 0x9ec32a8bdf0086) (w 0xb043488b0f15f6 0x20343e080ab008a 0xae02180050f46 0x10c3d182c10061)))) (q (q (q (w 0x2044022802b14e6 0x75c12e4005800a 0x9ac1f4821f044a 0x21422f89370142) (w 0x21c43ea82c10086 0x99405a807e8057 0x6c0158b0f0096 0x247c05580450582)) (q (w 0x21c43ea8043005a 0xae00288830f66 0x25d413e827b1301 0x1a44052879d0f5e) (w 0x114160801b0bde 0x117c46780ab0b3e 0x10c01581df000a 0x87c04c81d88037))) (q (q (w 0x28413583e9044a 0xb44ca845f126e 0x30413d81d88057 0x1f042cf82c10bde) (w 0x29cc0014031901a 0x7401888190162 0xfa40c2802b0132 0x117431382c117be)) (q (w 0xb44ca845f126e 0x1e8c408880d0f82 0x1400d88130f62 0xe02280430156) (w 0xa002c03d0f45 0x2e200dc04305a2 0x26442c283b70022 0xc4e384670436))))) (q (q (q (q (w 0x1ecc312868b0a22 0x1eb200ec01b0086 0x3ec104815b060e 0xae3d7879d17c2) (w 0x2c3c17182a702a1 0x7403e80830d22 0x77c016891f03d6 0x6c3ce87af0f66)) (q (w 0x4bc02180050086 0xa9c083401d8006 0x5c2ed85530b82 0xb44ca848508ce) (w 0x30140ef80530712 0xb9a00bc45f119e 0x1e7448f80170042 0x77c029802d0f5e))) (q (q (w 0xf9405e8574802f 0x25d44e8859f002e 0x77c3da805308be 0xf9429f40178f66) (w 0x5c3db8281146a 0x1ed44ba81df00a6 0x117c4e8801b0f66 0x4bc0028043003a)) (q (w 0x1eda001c0430006 0xb5c00f40058176 0x1a4414080f4802f 0x10a00dc3e901da) (w 0x6c021401d8ace 0x2c3c28384848037 0x7a010c1cf0dba 0x224a00dc2d70036)))) (q (q (q (w 0x1894348828101ba 0x744021801b0063 0xe400b40458086 0x9b417085c48093) (w 0x27b4281821b082e 0x115c33588fd1772 0x1dfa025c02d132a 0x10c02582c707de)) (q (w 0x21fc01088608097 0x42c097804b01ba 0x19ac4ca81850d22 0xb407680fd0c4e) (w 0xfa422e84570c4a 0x5c2b685250086 0x5e02280030092 0x92010c0390005))) (q (q (w 0xa6c5b480110af2 0x101c19182790f02 0x1a5402b8691145a 0x2243a1403988ae) (w 0x1eaa024c5570cbe 0x117453c80390b36 0x1245f040398f52 0x843d484f10072)) (q (w 0x10c00b8003008a 0x21400bc017001e 0xac01c40458086 0xb2c01087a909e2) (w 0x117448a808300fa 0x11400280030086 0x5e022800f002e 0x6e02180850035)))))) (q (q (q (q (w 0x6e00d80310085 0x1e6c0d083850d89 0x1a5402b8a2d0646 0x41c136402188ae) (w 0x218401082c68057 0x15c1998b0f039e 0x42c43f877f0ebe 0x61409780fd01da)) (q (w 0x1a4413f845d0c4e 0x10c22b866b07d2 0x10c09f862501ba 0x189c369801f15b2) (w 0x6c042850b08ba 0x6e00b80430006 0x4fc0074005800a 0x10c2858003000a))) (q (q (w 0x1d22001c01b002e 0x2bcc0c840058cbe 0xe0018012801f 0xa009caf3010d) (w 0x245400a40038076 0x3c183401588ba 0x5e34586cd001f 0x2bec32881e70055)) (q (w 0xdcc01f401b84fa 0x4fc0214021816e 0xe02780028057 0x1434028808f0231) (w 0xe60b481488063 0xfb2018c02f0061 0x116140803f810a 0x58c2b1855d03d9)))) (q (q (q (w 0x741174049813e 0xc42f6804b8006 0x21c400740318006 0xfb402086b503be) (w 0x18fc366868b010a 0x3c405404d86fa 0x42c026800f901a 0x18fc49b868b0d9a)) (q (w 0x2141f6837d0c8a 0x3b40238776809b 0xc2431d40478086 0x11c4058767004e) (w 0x10c02680850006 0x19cc00b40478ada 0x52029c94305ce 0x10c3d7879d04fa))) (q (q (w 0xc1c03e815a802b 0x1a4c45d891504d6 0x3c400a83510d16 0x1ecc0ef805301ce) (w 0x1ebc3b187ad0f46 0x5602180470f3a 0x1074056805f1771 0xc400a40478862)) (q (w 0x1360268042802b 0x1e8c3d981df00a5 0x1343ce87af0f5a 0xc400a85ed0086) (w 0x2b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131955824672880),(1,115),(2,100065222246447),(3,69519949756147697697087542),(4,15771984011),(5,98415552807026),(6,98967590600843),(7,871606509987437913707123171362),(8,14698127515),(9,6490618688681262000558013761675270),(10,1058469069949485208),(11,15200567530029010247714),(12,34458333872123552695836698),(13,3367558182780851576965540416536485095205355526),(14,253974),(15,14362787926),(16,55497419014481076904415157218026119182),(17,123707273224246),(18,103366039781530),(19,986406528108871734),(20,1585322050925748258),(21,9187564044875917443254),(22,420),(23,1058472920454586482),(24,1058472918240182424),(25,34458075455555494371180578),(26,8080137822877440532507),(28,4868347812304729431655339599847438),(29,183),(30,3154370586),(31,26391433437206),(32,247723820579020822),(33,46),(34,62125561339926),(35,72846451587902581387739250),(36,41376988307058975225972327072532414511),(37,129208119705622),(39,159),(40,1058472920454709362),(43,60),(44,1466539),(45,1466523),(46,8301854571868054609943),(47,1400987),(48,1548459),(49,3689560502618174930959),(50,75264524642080826546430097),(51,120410080436338),(52,120960977617053),(54,129207314825355),(55,129206375235757),(56,32342344757422825855483921),(57,270241818246070289),(58,120960977576075),(59,129207784521867),(61,131953609588783),(64,123159933337630),(69,72544035390773730153316374),(70,132506923581613),(71,124259243548786),(72,1121520566727778418),(73,72846451641938078321229871),(74,1058466873409642653),(75,282280554353289553171869614098),(77,9150643533480996814962),(78,1117016967100424306),(81,9150666050924947709982),(83,11437229050620616556559),(87,75264635128894884081246356),(89,391846156621307918),(93,113),(98,513465339611897926),(103,1121523862712033394),(104,136354476015736),(106,9187564044875917033643),(107,27649843316),(109,4206335084793312657414),(116,119858982035510),(119,131956429013022),(132,1035946122064060530),(133,166029410197518),(155,50030933434397),(157,8523413684433464639535),(162,616566985978867816384903127154),(164,391843406701387790),(170,1121528814205796521),(171,797231153564221487),(174,1053939631060500527),(175,11806627861684728225822),(178,1121516717832618137),(180,8855473083357954695207),(182,986341650546810902),(190,72846267147453198103879727),(194,157232243359758),(195,188022327492678),(198,106389161911769966045118470),(214,23623114844),(220,94018043199622),(221,1116972981198831730),(244,123709756219537),(255,123709487816849),(264,4464616525077579948063),(267,47832447180831),(279,1058472916629209118),(283,794716),(286,2373319253934111589751169952899106),(291,1017933926738837618),(293,132506251927705),(297,1824012831176761416),(301,53332153016342),(326,188022327394326),(344,1080963972637270070),(350,14228750536),(355,14430077081),(357,86871082655759),(360,10402258975),(361,29058523153),(378,8080619722335448326175),(392,124258908258418),(426,126458871365734),(446,157233317142550),(451,16711778457),(488,986403230916870298),(500,2080555022),(501,1771099121151404851214),(502,26390359621646),(526,986406526230118514),(536,120410953375858),(548,124259109585010),(555,432),(557,416),(558,428),(559,424),(573,132506722214088),(576,136904298438801),(591,9187564043217656315964),(595,9150643533480057020530),(598,247723820377620494),(631,72544035183602647588659226),(646,129208120270962),(647,15705358563),(662,69518990660566599514447894),(675,31133049948863736691679246),(691,3154370582),(692,794653),(696,7342531893376476957884493351698472),(711,270241818246037521),(712,25840603807761),(725,36574175471421786637598734),(742,124808731189362),(746,1017933926604423282),(758,963870386419859479),(786,413),(797,8043600154838469697559),(799,3383583),(804,8486322008206566809616),(815,385041),(816,270242369075757070),(821,3547439),(828,1400660170740457503),(831,8080583716078418059286),(836,491568),(840,48),(842,3547457),(843,1080950779504091151),(847,925743),(858,8486511180284925698087),(872,8486322015906839584791),(886,12618608874397790560338),(898,74961702814824861019668632),(914,508960087361183766),(969,126454307012669),(1054,127243907139973097386860582),(1063,1058473471284396146),(1085,131956429209654),(1102,2941249),(1108,175934075535414),(1109,3547184),(1111,3449209),(1133,3547423),(1150,1085496717980950733),(1162,3514721),(1167,3449143),(1179,3481903),(1186,3449175),(1196,270242369075724302),(1209,132506856513737),(1244,9150666051479267508390),(1249,13208332681418425950255),(1258,3416427),(1261,1035914781552861214),(1270,120410617782426),(1275,1080993118353195178),(1294,1058466873409683661),(1327,124806650757288),(1340,3514711),(1401,2621493),(1415,14905419600110645796898),(1417,100066027610166),(1468,981871586695684126),(1473,963870386016215063),(1478,1008893184392421391),(1500,1085496717511073962),(1519,819741997224288271),(1556,1080950778497736734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5f2026c0231151 0x77c3248793034a 0xd34026804102d2 0x16441f6863f0d16) (w 0x136042837d008a 0x14e3c281371011 0x2e0c02ac023004e 0xc021804d00ba)) (q (w 0xca00ac031002a 0x77c026c69104f6 0x1ebc3d180798f66 0x10c00180150f3a) (w 0x8c02940158062 0x5601d80148063 0x632029c5ed0039 0x3f40a087710ee6))) (q (q (w 0x1074007863b01da 0x4bc05b80e30216 0x159c48a86950cd6 0x21422e8457007a) (w 0x14c34880030086 0x189400b8690801f 0x1eb43d7879d002f 0x72007c043001e)) (q (w 0xc021805500ba 0x1c12029c053001e 0x7fc24087b312e6 0xcc3c081df034a) (w 0x1edc13d83370822 0x1a7c34880570e86 0x1e7402180030cbe 0x3c02987a30f5e)))) (q (q (q (w 0x3e027803b002a 0x10c3d7879d0099 0x219a00ac7a30006 0xce02187b305ea) (w 0x124026c47d001d 0x143401d80430122 0x1b400540498006 0x14342188247005e)) (q (w 0x16c224400b8006 0x24c15e40538baa 0x1434029804311fa 0x2c04d40538006) (w 0x270a024c0030092 0x276c3db815f113a 0xfaa02ac1010da2 0x1ad45c6886b0502))) (q (q (w 0x1f42a3405d8f5a 0x1edc61480db0502 0x3ec08180550f5a 0xc02181010da2) (w 0x22c39284ee80ab 0xe1c1d6867f025e 0x3c021805500ba 0x124026801f0ada)) (q (w 0xe202ac04300f6 0xe602187b70d2e 0xe1c02ec4cf0129 0x160a02ac00f00aa) (w 0x122c1e783d100be 0x9a203ec00f070e 0x1afc054866b00d6 0xdc05786ed024a))))) (q (q (q (q (w 0x55c2fc841707aa 0x27b42558a5f04f2 0x6e40aa85b50b62 0x2402c805f00c2) (w 0x1bc033807d0436 0x23f42c983ad1772 0x10c001800f070e 0x15401d804d003e)) (q (w 0x2e32004c0490076 0x24540af8185035a 0x1ba4373869511b6 0x43c235836b1386) (w 0x4bc04e81bb0a06 0x17450e89ed0962 0x4240368033058e 0x3c00184310002))) (q (q (w 0xce02480430012 0x7c02181010089 0xdc05187ac806f 0x124019801f0072) (w 0x16ac00f40338012 0x20445ef82810562 0x202c0138819102a 0x12400180430066)) (q (w 0x11c402340338012 0x42403681bb021e 0xde00780030862 0x17dc01f823d0be9) (w 0x12b412d88890166 0xdf432188af010a 0xdcc146403f8202 0xdf43218945007e)))) (q (q (q (w 0x167c00f81010086 0x1240048033006e 0xfc35a8040807f 0xdc00f80430202) (w 0xfe02480090066 0xfc3ce87af00f1 0xfe02480430006 0x7c01f80071015)) (q (w 0x12424a8003006e 0x1e01d80330012 0x10c08080450071 0xce080804a8013) (w 0x205401bc217003d 0x10c00187b70002 0x7201cc03b0176 0x10600f803f8202))) (q (q (w 0x3a44054045809a 0x1c024c045008f 0xba2025c0070102 0x156c42781d50cf2) (w 0xc441cf800d0536 0xdac2348077094e 0x23c071813b0376 0x2340218051005e)) (q (w 0x10c01b80030a1a 0x1c023804b0072 0x1f540148866801b 0x6cc04b402990e2) (w 0x77c41e82e30a2e 0x9ec13e8029005f 0x15c48a891f01ee 0x1174016801d0d22)))))) (q (q (q (q (q (w 0x76001804301a2 0x1f0440680171015 0x1c021801d002f 0x52003c04b001a) (w 0x1e8c11787b303be 0xc0218007001b 0x122400740078076 0x1aac0108072803b)) (q (w 0xa600e80068043 0x86c4dc81c713ed 0xcdc4ac866103aa 0x20545ef87850502) (w 0x7c02980330046 0xc021850d0016 0x3a005c029000e 0x77c0a4402988ee))) (q (q (w 0x92c0f482cb0a5a 0x10c00781010012 0xb4c010858e8013 0x1e1419b81e90e92) (w 0x1f04011881117be 0x125400780430012 0x15b40058029003e 0xa40204009800e)) (q (w 0x240218031000e 0xc021800d000e 0x107400f40078076 0x592004c0e30202) (w 0xc00785cd00b6 0x3603d80428017 0x862628337093d 0x684032829714bd)))) (q (q (q (w 0x155c067802b028a 0x14018c00f0006 0x10c00680210f0a 0x204401a803c800b) (w 0x202c013801f000a 0xc02180450f82 0x3bc002c049000e 0x122c23d8074801b)) (q (w 0x941c380d502ba 0x4400586890646 0x155c0158043001e 0x1eac5bc80708017) (w 0xc43a1827f0016 0x1e7400680210f02 0x143da87ad0086 0x276c062400b800e))) (q (q (w 0xc3d7804d003e 0x16002800b0f5a 0x10c34f8001006d 0x22000c87b0006) (w 0x10c001856705a2 0x18c00d88aa8013 0x24dc07f80f915e6 0x117c22b816d0d16)) (q (w 0x204c013801f0c4a 0x243e0880d1016 0x149400380030086 0x214c00980188013) (w 0x84443187d110d2 0x159c07e80d10d22 0x1402186250d16 0x42cf80030a4a))))) (q (q (q (w 0xdc22c80070012 0x600480470086 0x2c3c0c3837104a5 0x2bcc03488ab082e) (w 0x29e434584b10f0a 0x189422b82370ad2 0x2034405881108ba 0x27400f803f0f82)) (q (w 0x1c021850f0006 0xfa2004c0050002 0xbc021400b814e 0x3dc1aa891f0006) (w 0xd3413d827d0016 0x189434580d10d22 0x10c004802d123e 0x10c00b80050002))) (q (q (w 0x35c30085708003 0x77c130827b13aa 0x15c22d862503ae 0x1e8c02180150d22) (w 0xe00387b50f76 0x601d80050002 0x15c01f80231625 0x4014801f0002)) (w 0x1400e8002800b 0x27803b0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h16 h28 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z982 18),(R u39 Z2021 39),(R u62 Z3195 62)⟩,⟨⟨(R u39 Z318 39),Z4150,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u32 Z1191 32),(R u108 Z2262 108),Z3591⟩,⟨Z531,Z1440,(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨Z735,(R (R Z1794 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2080,Z3331⟩,⟨Z385,Z1242,(R Z2302 u61 61),Z3641⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨Z814,(R u39 Z1854 39),Z2871,Z3963⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4114,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1076,(R u34 Z2125 34),Z3462⟩,⟨(R u1 Z426 1),Z1288,(R u62 Z2343 62),Z3733⟩,⟨Z633,(R u127 (R u95 Z1595 95) 127),Z2647,Z3896⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4131,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,(R Z2196 u59 59),Z3536⟩,⟨(R Z509 u66 66),Z1355,(R u63 Z2388 63),Z3784⟩,⟨Z659,(R u98 Z1737 98),Z2690,Z3918⟩,⟨Z936,(R u39 Z1967 39),(R u62 Z2977 62),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z2053,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,(R u32 Z1200 32),(R u108 Z2268 108),Z3613⟩,⟨Z542,Z1453,Z2512,Z3832⟩,⟨Z751,(R u34 Z1802 34),(R u62 Z2755 62),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,Z2091,Z3339⟩,⟨Z401,Z1256,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨(R u108 Z607 108),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R Z824 u96 96),(R u39 Z1868 39),(R (R Z2883 u55 55) u64 64),Z3970⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3467⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),Z2357,Z3739⟩,⟨Z645,(R (R u95 Z1600 95) u96 96),Z2655,Z3901⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2947,Z3995⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4136,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2211,Z3542⟩,⟨Z516,(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2396 39) 63),Z3792⟩,⟨Z665,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3924⟩,⟨Z950,(R (R u39 Z1979 39) u55 55),Z3001,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4044,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),Z2057,Z3317⟩,⟨⟨(R Z350 u103 103),Z4162,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1215,(R u108 Z2273 108),Z3617⟩,⟨Z551,(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3841⟩,⟨(R u95 Z767 95),(R u108 (R u98 Z1827 98) 108),(R u62 Z2768 62),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,Z2102,Z3427⟩,⟨Z405,Z1268,Z2329,Z3704⟩,⟨Z619,(R u32 Z1512 32),Z2623,Z3880⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u108 (R u98 Z2158 98) 108),Z3495⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2368,Z3760⟩,⟨Z650,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2670,Z3908⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4141,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u95 Z1157 95),(R u108 Z2253 108),Z3560⟩,⟨Z520,(R u95 Z1384 95),(R u63 (R u39 Z2402 39) 63),Z3800⟩,⟨Z706,Z1754,(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨Z961,(R (R u39 Z1984 39) u55 55),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z2065,Z3324⟩,⟨Z372,(R Z1229 u96 96),Z2294,Z3632⟩,⟨Z559,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z807,(R u108 (R u98 Z1839 98) 108),Z2795,Z3958⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,Z1065,(R Z2112 u97 97),Z3439⟩,⟨(R u1 Z420 1),Z1280,(R u62 Z2335 62),Z3719⟩,⟨Z628,Z1532,(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u103 103),(R Z2911 u128 128),Z3978⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2170,Z3517⟩,⟨Z491,(R u82 Z1332 82),(R Z2379 u126 126),Z3765⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2679,Z3913⟩,⟨Z924,Z1955,Z2965,Z4007⟩⟩,⟨⟨⟨Z314,Z4146,Z314,Z314⟩,Z1182,(R u108 Z2257 108),Z3577⟩,⟨Z525,Z1428,(R (R Z2459 u16 16) u64 64),Z3806⟩,⟨Z721,Z1780,Z2733,Z3935⟩,⟨Z966,(R u39 Z2016 39),(R u108 Z3111 108),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4034,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),Z2028,(R u62 Z3196 62)⟩,⟨⟨(R u39 Z319 39),Z4153,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1192,(R u108 Z2265 108),Z3593⟩,⟨Z532,(R Z1441 u96 96),Z2488,Z3829⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1795 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z2086,Z3333⟩,⟨Z395,Z1247,Z2307,Z3665⟩,⟨Z599,Z1500,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z816,(R u39 Z1855 39),Z2878,Z3964⟩⟩,⟨⟨⟨Z194,Z4115,Z194,Z194⟩,(R u18 Z1077 18),(R u34 Z2134 34),Z3463⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),Z2344,Z3735⟩,⟨Z634,(R u127 (R u95 Z1597 95) 127),Z2652,Z3897⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z275,Z4133,Z275,Z275⟩,Z1132,(R u108 Z2198 108),Z3538⟩,⟨Z512,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 (R u39 Z2390 39) 63),Z3787⟩,⟨Z660,(R u98 Z1739 98),Z2691,Z3919⟩,⟨Z937,(R u39 Z1969 39),(R u62 Z2978 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),Z2054,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z331,Z4158,Z331,Z331⟩,(R u32 Z1202 32),(R u108 Z2269 108),Z3614⟩,⟨Z545,Z1455,Z2513,Z3833⟩,⟨(R u95 Z753 95),(R u34 Z1811 34),(R u62 Z2761 62),Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z2093,Z3341⟩,⟨Z402,Z1260,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨(R u108 Z611 108),(R u62 (R u32 Z1504 32) 62),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R Z826 u96 96),Z1877,(R (R Z2884 u55 55) u64 64),Z3971⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R u98 Z2152 98),Z3488⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2359,Z3756⟩,⟨Z646,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2656,Z3902⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z2948,Z3996⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z517,(R u95 Z1378 95),(R u63 Z2398 63),Z3793⟩,⟨Z671,Z1746,Z2699,Z3926⟩,⟨Z951,(R u39 Z1980 39),(R Z3016 u126 126),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u82 Z1010 82),(R Z2059 u103 103),Z3318⟩,⟨⟨(R Z351 u103 103),Z4163,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1218,(R u108 Z2275 108),Z3618⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),Z3854⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),Z2782,Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,Z2103,Z3432⟩,⟨Z406,Z1271,Z2330,Z3706⟩,⟨Z620,(R u62 (R u32 Z1513 32) 62),Z2624,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3496⟩,⟨Z455,(R u82 Z1325 82),Z2370,Z3762⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),Z2671,Z3909⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨Z308,Z4142,Z308,Z308⟩,(R u95 Z1160 95),(R u108 Z2254 108),Z3572⟩,⟨Z521,(R Z1391 u123 123),Z2435,Z3801⟩,⟨Z718,(R u39 Z1763 39),(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨Z962,Z2011,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2067,Z3325⟩,⟨(R Z378 u16 16),Z1235,(R Z2297 u61 61),Z3635⟩,⟨Z560,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z808,(R u108 (R u98 Z1840 98) 108),(R Z2804 u126 126),Z3959⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,Z1069,(R Z2114 u97 97),Z3445⟩,⟨(R u1 Z421 1),Z1282,(R u62 Z2339 62),Z3721⟩,⟨Z630,Z1534,(R Z2643 u119 119),Z3885⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2912,Z3979⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨Z492,(R u82 Z1334 82),(R Z2380 u126 126),Z3771⟩,⟨Z656,(R u34 (R Z1729 u2 2) 34),Z2680,Z3914⟩,⟨Z926,(R u39 Z1959 39),(R u62 Z2966 62),Z4008⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4147,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u32 Z1184 32),(R u108 Z2258 108),Z3578⟩,⟨Z528,Z1429,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3808⟩,⟨Z722,Z1781,Z2736,Z3936⟩,⟨Z970,(R u39 Z2017 39),(R u108 Z3117 108),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),Z2051,(R u62 Z3197 62)⟩,⟨⟨(R u39 Z320 39),Z4154,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u32 Z1197 32),(R u108 Z2266 108),Z3595⟩,⟨Z533,Z1447,Z2499,Z3830⟩,⟨(R (R Z748 u16 16) u31 31),Z1799,(R (R Z2752 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z2088,Z3335⟩,⟨Z399,Z1248,(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨(R u108 Z604 108),(R u32 Z1501 32),Z2594,Z3868⟩,⟨Z818,(R u39 Z1866 39),(R (R Z2880 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4116,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R u108 (R u98 Z2145 98) 108),Z3464⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),(R u62 Z2345 62),Z3737⟩,⟨Z639,(R u127 (R u95 Z1598 95) 127),Z2653,Z3899⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,Z1135,(R u108 Z2200 108),Z3539⟩,⟨Z513,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2392 63),Z3789⟩,⟨Z663,(R u98 Z1740 98),Z2692,Z3922⟩,⟨Z940,(R u39 Z1971 39),Z2994,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),Z2055,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z332,Z4159,Z332,Z332⟩,Z1212,(R u108 Z2270 108),Z3615⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),Z2525,Z3835⟩,⟨(R u95 Z756 95),(R u34 Z1815 34),(R u62 Z2762 62),Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,Z2094,Z3372⟩,⟨Z403,Z1265,(R Z2327 u125 125),Z3697⟩,⟨Z612,(R u62 Z1507 62),(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨(R Z828 u96 96),Z1886,Z2897,Z3972⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4120,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),(R u108 (R u98 Z2154 98) 108),Z3489⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2362,Z3758⟩,⟨Z647,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2664,Z3904⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2958,Z3997⟩⟩,⟨⟨⟨Z302,Z4138,Z302,Z302⟩,(R (R Z1155 u31 31) u55 55),(R u108 Z2250 108),Z3553⟩,⟨Z518,(R u95 Z1379 95),(R u63 (R u39 Z2399 39) 63),Z3794⟩,⟨(R Z697 u16 16),(R u39 Z1751 39),Z2700,Z3929⟩,⟨Z952,(R (R u39 Z1982 39) u55 55),(R Z3017 u126 126),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),(R Z2060 u103 103),Z3321⟩,⟨⟨(R Z352 u103 103),Z4165,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1224,Z2276,Z3619⟩,⟨Z556,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z804,(R u108 (R u98 Z1836 98) 108),Z2783,Z3956⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,Z1059,Z2106,Z3434⟩,⟨(R u1 Z411 1),Z1274,Z2331,Z3716⟩,⟨Z621,(R u62 (R u32 Z1515 32) 62),Z2636,Z3882⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1899 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),Z3976⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R u98 Z2161 98),Z3498⟩,⟨Z478,(R u82 Z1329 82),(R Z2376 u126 126),Z3763⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2673,Z3911⟩,⟨Z917,(R u98 Z1949 98),(R Z2963 u125 125),Z4005⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4144,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1161,(R u108 Z2255 108),Z3574⟩,⟨Z522,Z1423,(R (R Z2456 u44 44) u64 64),Z3803⟩,⟨Z719,(R u39 Z1764 39),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨Z963,(R u39 Z2013 39),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,Z2076,Z3327⟩,⟨Z382,Z1236,(R Z2299 u61 61),Z3637⟩,⟨Z565,(R u95 Z1487 95),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨Z810,(R u98 Z1841 98),(R Z2805 u126 126),Z3961⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,Z1070,Z2117,Z3456⟩,⟨(R u1 Z423 1),Z1283,(R u62 Z2341 62),Z3722⟩,⟨Z631,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z2921,Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨Z497,Z1337,(R Z2381 u126 126),Z3773⟩,⟨Z657,(R u98 Z1735 98),Z2681,Z3915⟩,⟨Z934,(R u39 Z1962 39),(R u62 Z2971 62),Z4009⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4148,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1187 32),(R u108 Z2259 108),Z3579⟩,⟨Z529,Z1430,(R u108 Z2472 108),Z3809⟩,⟨Z723,Z1782,Z2745,Z3937⟩,⟨(R u18 Z971 18),(R u39 Z2019 39),(R (R Z3119 u123 123) u128 128),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),Z2052,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z328,Z4155,Z328,Z328⟩,(R u32 Z1199 32),(R u108 Z2267 108),Z3596⟩,⟨Z539,Z1452,Z2511,Z3831⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1800 34),Z2753,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,Z2089,Z3337⟩,⟨Z400,Z1251,(R Z2324 u111 111),Z3684⟩,⟨(R u108 Z606 108),(R u32 Z1502 32),Z2610,Z3873⟩,⟨Z821,(R u39 Z1867 39),(R (R Z2881 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4117,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R u98 Z2148 98),Z3465⟩,⟨(R u65 Z443 65),(R u18 Z1305 18),Z2356,Z3738⟩,⟨Z643,(R u127 (R u95 Z1599 95) 127),Z2654,Z3900⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2946,Z3986⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2205 108),Z3540⟩,⟨Z515,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3791⟩,⟨Z664,(R u98 Z1742 98),Z2696,Z3923⟩,⟨Z941,(R u39 Z1976 39),Z2995,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),Z2056,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z349 u103 103),Z4160,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1214,(R u108 Z2271 108),Z3616⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),Z3837⟩,⟨(R u95 Z762 95),(R u98 Z1826 98),(R u62 Z2767 62),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,Z2096,Z3392⟩,⟨Z404,Z1267,(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z618,(R u62 Z1510 62),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,Z2898,Z3973⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4121,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R u108 (R u98 Z2157 98) 108),Z3493⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2364,Z3759⟩,⟨Z648,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2665,Z3907⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨Z305,Z4139,Z305,Z305⟩,Z1156,(R u108 Z2252 108),Z3559⟩,⟨Z519,Z1381,(R u63 Z2401 63),Z3799⟩,⟨Z701,(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z953,(R (R u39 Z1983 39) u55 55),Z3071,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1012 82),Z2064,Z3323⟩,⟨Z353,Z1227,Z2283,Z3620⟩,⟨Z558,(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨Z805,(R u98 Z1837 98),Z2789,Z3957⟩⟩,⟨⟨⟨Z172,Z4091,Z172,Z172⟩,Z1064,Z2109,Z3437⟩,⟨(R u1 Z417 1),Z1277,(R u62 Z2332 62),Z3718⟩,⟨Z622,(R u62 (R u32 Z1516 32) 62),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R u98 Z2163 98),Z3505⟩,⟨Z486,(R u82 Z1331 82),(R Z2378 u126 126),Z3764⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),Z2678,Z3912⟩,⟨Z922,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4145,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u95 Z1166 95),(R u108 Z2256 108),Z3575⟩,⟨Z524,Z1424,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3805⟩,⟨Z720,(R u39 Z1765 39),Z2732,Z3934⟩,⟨Z964,(R u39 Z2014 39),(R (R (R (R Z3096 u28 28) u44 44) u59 59) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z2077,Z3328⟩,⟨Z383,Z1239,(R Z2300 u61 61),Z3639⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1490,(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨Z812,Z1852,Z2859,Z3962⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,(R u34 Z2122 34),Z3460⟩,⟨(R u1 Z424 1),Z1286,Z2342,Z3724⟩,⟨Z632,(R u127 (R u95 Z1594 95) 127),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3525⟩,⟨Z498,Z1341,(R u63 Z2385 63),Z3774⟩,⟨Z658,(R u98 Z1736 98),Z2682,Z3916⟩,⟨Z935,(R u39 Z1965 39),(R u62 Z2972 62),Z4010⟩⟩,⟨⟨⟨Z317,Z4149,Z317,Z317⟩,(R u32 Z1190 32),(R u108 Z2261 108),Z3589⟩,⟨Z530,Z1436,(R u108 Z2479 108),Z3823⟩,⟨Z724,Z1792,(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u18 Z974 18),(R u39 Z2020 39),(R u62 Z3194 62),Z4031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
