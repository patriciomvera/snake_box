import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 63228026200147) (lf 3162371)) (node (lf 113810124972175) (lf 102816485367955) (lf 12765570287405265141786) (lf 3547567)) (node (lf 84122774184073) (lf 32439015923739) (lf 1908841) (lf 3309941)) (node (lf 10671579287) (lf 13490512007) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 827459) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 6241820755) (lf 3326223)) (node (lf 1543675923) (lf 4094074901) (lf 8389369933) (lf 3244369)) (node (lf 32437673615371) (lf 33539064504349) (lf 1080992019110232232) (lf 3408255)) (node (lf 270361) (lf 15638143177) (lf 68727597867093) (lf 10604027934))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 11879702695) (lf 14564352199) (lf 3195173)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 6375989279) (lf 3514795)) (node (lf 120407194820755) (lf 139100905906333) (lf 62129722712109) (lf 9664503824)) (node (lf 1859747) (lf 129207314768011) (lf 1135041812513849524) (lf 14631067738))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 12691900403601361141784) (lf 3359031)) (node (lf 10256632912558071889926) (lf 66524279136281) (lf 893029) (lf 3457387)) (node (lf 8117288054694580748428) (lf 581699) (lf 7584194665) (lf 119856968712216)) (node (lf 127005875364007) (lf 113813011087502) (lf 1121530463204868280) (lf 13825851470)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 10994520700901422022666) (lf 14698586323) (lf 3260675)) (node (lf 113810124955783) (lf 133602945163411) (lf 120960977617098) (lf 3260741)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 66527500754985) (lf 3408249)) (node (lf 18144022470681) (lf 127007486173319) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 16241279043) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 7852499029) (lf 3490073)) (node (lf 3422773267) (lf 16443154611) (lf 121510733455517) (lf 3342675)) (node (lf 50031738707979) (lf 4094074909) (lf 1630362445917470794) (lf 3539327)) (node (lf 88521357598865) (lf 1663051) (lf 112434676557187076642734132) (lf 133051511095326))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 11745419407) (lf 14497235142) (lf 3326245)) (node (lf 117108525670547) (lf 12416639143) (lf 729121) (lf 3342691)) (node (lf 120409073868939) (lf 1532079) (lf 68727060930637) (lf 133050571571216)) (node (lf 1482915) (lf 630859) (lf 66528306077753) (lf 15704809578))) (node (node (node (lf 17043571204107) (lf 138554169589866) (lf 17043571204107) (lf 17043571204107)) (lf 797232803100295312) (lf 14564270233) (lf 3522871)) (node (lf 100615582834823) (lf 136901614297269) (lf 1612345848116297798) (lf 3244397)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 131951596797976)) (node (lf 3288670247) (lf 647245) (lf 1711436585662906428) (lf 15704899690)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 133604958691475) (lf 3350935)) (node (lf 7600842271574514024582) (lf 8929061900174174208146) (lf 120410617757850) (lf 3211591)) (node (lf 1269787) (lf 12550824091) (lf 132506789404873) (lf 3187075)) (node (lf 2214846489) (lf 5973286983) (lf 134156727894194) (lf 10603487262))) (node (node (node (lf 7305658333200028598407) (lf 13825253454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234445) (lf 16443416787) (lf 3490077)) (node (lf 12013707411) (lf 16443220149) (lf 121510666338460) (lf 3473755)) (node (lf 87421711769747) (lf 8389107741) (lf 130307900334283) (lf 9663963152)) (node (lf 1335331) (lf 50033081278475) (lf 139104664576213) (lf 1425571))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 7583703085) (lf 14497136790) (lf 3162411)) (node (lf 954862087519248530) (lf 12282290327) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 8043618172539877081226) (lf 1433759) (lf 139104396091627) (lf 86871619387416)) (node (lf 98967590600866) (lf 630797) (lf 1693419988130267192) (lf 16241680498))) (node (node (node (lf 43432789794823) (lf 136355683172466) (lf 43432789794823) (lf 43432789794823)) (lf 63225878454323) (lf 1117012018828214424) (lf 3522875)) (node (lf 12282159251) (lf 136901614280857) (lf 128108608643271) (lf 3375473)) (node (lf 17044242358287) (lf 56630151028807) (lf 16175169712) (lf 86871887822876)) (node (lf 7046832169) (lf 7583948817) (lf 139104127525053) (lf 16912859260)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 133605361344659) (lf 3547567)) (node (lf 792721505079378060) (lf 7852171315) (lf 8389369947) (lf 3342667)) (node (lf 50029725442067) (lf 4094124085) (lf 136905372803273) (lf 3416479)) (node (lf 2214830105) (lf 7047159881) (lf 68727597867123) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 133054732320846) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 16443482325) (lf 3473695)) (node (lf 12013756563) (lf 31339772796951) (lf 778319) (lf 3375457)) (node (lf 120407060603027) (lf 103916399599773) (lf 129758144315562) (lf 102264245534736)) (node (lf 811043) (lf 99740291179273090748661770) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 128658296356966) (lf 13624369291) (lf 13624369291)) (lf 11216124826914660876304) (lf 5973385241) (lf 3162419)) (node (lf 30238650343447) (lf 3825655849) (lf 133056343859362) (lf 3309929)) (node (lf 103914386186389) (lf 175925887434800) (lf 131957302050988) (lf 100065759117336)) (node (lf 10847144904496058220550) (lf 5302214671) (lf 136905574121656) (lf 16912769148))) (node (node (lf 113809185431691) (lf 63225878437907) (lf 50033349713947) (lf 3408193)) (node (lf 6715326495144419672198) (lf 1531963) (lf 127558852821158) (lf 3391859)) (node (lf 10551960965571011592206) (lf 13893181639) (lf 64329148555347) (lf 100066027552796)) (node (lf 15637749927) (lf 598033) (lf 139104060407996) (lf 119858981978166))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 63228026183699) (lf 3187075)) (node (lf 113811198713999) (lf 133603213615283) (lf 121510733439179) (lf 3178821)) (node (lf 101715094462601) (lf 11584825526706189451290) (lf 66528037642343) (lf 3342709)) (node (lf 10671546511) (lf 127007083520135) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 7852433491) (lf 3162391)) (node (lf 1812111379) (lf 7852236853) (lf 8389369885) (lf 3260753)) (node (lf 50029859659787) (lf 68723570860085) (lf 1117020816129196200) (lf 3441023)) (node (lf 270353) (lf 14564270217) (lf 68727597867061) (lf 126454441230366))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 11879702671) (lf 14564352151) (lf 3227941)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 778329) (lf 3539297)) (node (lf 120407194820747) (lf 851282596235411612) (lf 68726792478797) (lf 126453501706256)) (node (lf 434221) (lf 119860593516682) (lf 1135043461982617780) (lf 15435874339))) (node (node (node (lf 94567664820362) (lf 131957099724906) (lf 94567664820362) (lf 94567664820362)) (lf 132503030849681) (lf 16711885013) (lf 3408183)) (node (lf 10268893331) (lf 8120639541) (lf 958565) (lf 3506539)) (node (lf 8117414157133615939732) (lf 614467) (lf 62129722695729) (lf 10201374744)) (node (lf 127005338427527) (lf 13893189774) (lf 2072701) (lf 14631157850)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 10994736873683535806474) (lf 16309199059) (lf 3285391)) (node (lf 113811198697607) (lf 133603213598867) (lf 990912328639266970) (lf 3293509)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3424633)) (node (lf 2214846493) (lf 15503777927) (lf 134706483716275) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 7852433429) (lf 3244315)) (node (lf 5570256915) (lf 12685090997) (lf 139103053766813) (lf 3211609)) (node (lf 85231410240267290920763402) (lf 8389107765) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 88521223381137) (lf 50033081294923) (lf 139104933028083) (lf 136350046027806))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 118761350283414) (lf 3162407)) (node (lf 99516339658901) (lf 12416639127) (lf 1585318752055656480) (lf 3359079)) (node (lf 6862900449933387776138) (lf 1532063) (lf 68727060930605) (lf 136349106503696)) (node (lf 1417385) (lf 7315497035) (lf 66528305946681) (lf 16107044899))) (node (node (node (lf 17043571204103) (lf 133057014022256) (lf 17043571204103) (lf 17043571204103)) (lf 1080961229026328744) (lf 16711884953) (lf 3359035)) (node (lf 10268893319) (lf 101717107875993) (lf 1612345848116297766) (lf 3309933)) (node (lf 1302559) (lf 1745097) (lf 132507057856689) (lf 133051108442136)) (node (lf 3825541159) (lf 647241) (lf 1711436585126035516) (lf 16107552880)))) (node (node (node (node (lf 1006706695) (lf 128655343566906) (lf 1006706695) (lf 1006706695)) (lf 129204361715851) (lf 16309248211) (lf 3449251)) (node (lf 1187857) (lf 1482805) (lf 1810525) (lf 3162443)) (node (lf 17044376608787) (lf 12550758555) (lf 132506789404841) (lf 3219847)) (node (lf 2214846481) (lf 7047028807) (lf 134156727763122) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 126457662455886) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 14295916693) (lf 3359007)) (node (lf 10403111059) (lf 16443154581) (lf 138553297944732) (lf 3490139)) (node (lf 87421711769739) (lf 95509714816837451367415836) (lf 130307900137643) (lf 10939924496)) (node (lf 319523) (lf 58829174300683) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 3288670225) (lf 14094483606) (lf 3244331)) (node (lf 1237015) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 1286173) (lf 102266796621982) (lf 132507057873069) (lf 10200834072)) (node (lf 1368103) (lf 7315628109) (lf 1693419988130136120) (lf 16643981347))) (node (node (node (lf 9961593089371192508422) (lf 138554706460786) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284424723) (lf 1794139) (lf 3277117)) (node (lf 10671546503) (lf 136901614182553) (lf 128108608643239) (lf 3457393)) (node (lf 10551960966121102983190) (lf 56629748359175) (lf 16175136944) (lf 10469269532)) (node (lf 7046897705) (lf 925773) (lf 139104597410012) (lf 102266795671606)))) (node (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 1089990970819895442) (lf 3383707)) (node (lf 792721505079378056) (lf 4094107701) (lf 6241869853) (lf 3457359)) (node (lf 50031738724379) (lf 4094124077) (lf 136905372803241) (lf 3539325)) (node (lf 2214830105) (lf 14564270279) (lf 66528306159701) (lf 10603749406))) (node (node (node (lf 900812294652502150) (lf 136353267253326) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 14832803989) (lf 3490079)) (node (lf 14161240211) (lf 31339772698647) (lf 778271) (lf 3408225)) (node (lf 102814874558603) (lf 139100906021037) (lf 129207784521898) (lf 9664225296)) (node (lf 1368227) (lf 129207314800843) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 8120901705) (lf 3277107)) (node (lf 30238650327059) (lf 3825655833) (lf 133056612294818) (lf 3342697)) (node (lf 121506572181645) (lf 175925887434784) (lf 138554371817644) (lf 102264782405656)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 136905573990584) (lf 12215238710))) (node (node (lf 87420906365063) (lf 92484965266054652776169490) (lf 12765570287955625001034) (lf 3440961)) (node (lf 1253401) (lf 33539064487979) (lf 1044962122311188646) (lf 3424627)) (node (lf 10805829787) (lf 127007486189767) (lf 64329148555315) (lf 102265050841116)) (node (lf 12416589993) (lf 925713) (lf 1139544861982818492) (lf 12214640694))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 12470404363979179180050) (lf 3195139)) (node (lf 113810124955787) (lf 133602810945683) (lf 121510733373595) (lf 3195205)) (node (lf 119307280507017) (lf 1414163272303001642) (lf 62129454243881) (lf 3252619)) (node (lf 720663361889681550) (lf 15503843527) (lf 1666395641519685682) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 15704342595) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 7852466261) (lf 3211543)) (node (lf 3422740499) (lf 12416622771) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 50031738740763) (lf 68723570860077) (lf 1117024664621220008) (lf 3473791)) (node (lf 88521357631641) (lf 15638012041) (lf 112434528969722038816768052) (lf 128653464518686))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 14564253847) (lf 3260709)) (node (lf 86321931657363) (lf 12416639155) (lf 761945) (lf 3162467)) (node (lf 120409073901723) (lf 1135011022429913260) (lf 68726792478765) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 128656686538890) (lf 2039929) (lf 15436374118))) (node (node (node (lf 94568470126730) (lf 133056611369066) (lf 94568470126730) (lf 94568470126730)) (lf 132503030833297) (lf 14564368537) (lf 3424567)) (node (lf 87421443301511) (lf 8120639529) (lf 1892455) (lf 3539307)) (node (lf 8117414157133615939724) (lf 680003) (lf 7584194609) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 13893157006) (lf 1711436585663037532) (lf 1425509)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 14295916691) (lf 3293443)) (node (lf 113811198828687) (lf 6863008549520194945170) (lf 120960977617050) (lf 3342661)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 2214846493) (lf 1035941177416278150) (lf 134706483585203) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 14564368595) (lf 3293467)) (node (lf 5570453523) (lf 12416622741) (lf 139103053717661) (lf 3359067)) (node (lf 85232590831888008332066826) (lf 4094009373) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 88521290514584) (lf 58829174317131) (lf 136905641320661) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 15435874405) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 14497235094) (lf 3211559)) (node (lf 117108525703317) (lf 12282388631) (lf 1859683) (lf 3424615)) (node (lf 8043618172539944263826) (lf 1499311) (lf 110016382146554406048989228) (lf 138548129792016)) (node (lf 1482921) (lf 761933) (lf 66527500640313) (lf 16107462768))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 136903762026649) (lf 3391803)) (node (lf 12282175639) (lf 136901614297257) (lf 1612345848116068390) (lf 3342701)) (node (lf 18144022454295) (lf 1736904) (lf 16175169768) (lf 136349643374616)) (node (lf 3825606697) (lf 925775) (lf 139104664527069) (lf 16241770610)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 14698569875) (lf 3482023)) (node (lf 720655664502898824) (lf 3825639475) (lf 6241869909) (lf 3195211)) (node (lf 32437673631771) (lf 846779546229620890) (lf 136904835915977) (lf 3375485)) (node (lf 2214846481) (lf 729161) (lf 133605831098546) (lf 11678236702))) (node (node (node (lf 110510650499207) (lf 128656685744206) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 14832836821) (lf 3408159)) (node (lf 12013723795) (lf 1499191) (lf 138553297895580) (lf 3244381)) (node (lf 120407194837147) (lf 103916399665309) (lf 129758144512202) (lf 11678122000)) (node (lf 352291) (lf 58829979607051) (lf 134706483601589) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 16643981413) (lf 13624270987) (lf 13624270987)) (lf 7583703081) (lf 1777753) (lf 3309867)) (node (lf 17044108140563) (lf 1515577) (lf 133606435250403) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 4094107697) (lf 139104127639725) (lf 10939990040)) (node (lf 56628540153895) (lf 1695823) (lf 1693419987324829752) (lf 16644333688))) (node (node (node (lf 87420906365067) (lf 138555109113976) (lf 87420906365067) (lf 87420906365067)) (lf 63225878470707) (lf 51133398278219) (lf 3350935)) (node (lf 12282224791) (lf 833265998702641304) (lf 128108608413863) (lf 3482023)) (node (lf 10551960966121102983182) (lf 56630151012359) (lf 132506990739632) (lf 10940022812)) (node (lf 11879653543) (lf 630801) (lf 139104597409980) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 1744981) (lf 3211535)) (node (lf 792721505079361672) (lf 3825639445) (lf 68725718605853) (lf 3490127)) (node (lf 32437673615379) (lf 4094124061) (lf 132506789159081) (lf 3359103)) (node (lf 270365) (lf 15638012103) (lf 66528306159669) (lf 113260301500446))) (node (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 16443416725) (lf 3522847)) (node (lf 14161436819) (lf 1396146674501828646) (lf 6376087631) (lf 3440993)) (node (lf 120407060603019) (lf 139100906021021) (lf 1941613) (lf 113259361976336)) (node (lf 1400995) (lf 120410416439435) (lf 1135043461982863540) (lf 13825761358))) (node (node (node (lf 7453250302387237781643) (lf 133056342933606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849709) (lf 5973286937) (lf 3309875)) (node (lf 30238650327047) (lf 8120639543) (lf 827491) (lf 3359083)) (node (lf 121508719730837) (lf 175925887369248) (lf 138554573168812) (lf 10201096216)) (node (lf 127005875314855) (lf 113813078204559) (lf 1121530463204868280) (lf 12483674170))) (node (node (lf 96216999387271) (lf 92487031319405306755432466) (lf 12765570287955625000986) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 33539064487963) (lf 127558852591782) (lf 3539315)) (node (lf 10805829783) (lf 113812943986823) (lf 64329148424243) (lf 10469531676)) (node (lf 11879653513) (lf 12396716463577138528272) (lf 1139544861982818492) (lf 126456051843126))))) (node (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 12470512450370236071954) (lf 3227907)) (node (lf 113811198697611) (lf 133603213631667) (lf 120410684874907) (lf 3227973)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 66527500755017) (lf 3375481)) (node (lf 1318945) (lf 13893165191) (lf 1666395090623021106) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 5973385237) (lf 3277079)) (node (lf 5570224147) (lf 12685058227) (lf 139103053766869) (lf 3277139)) (node (lf 50031738707987) (lf 68723570860061) (lf 1925227) (lf 3506559)) (node (lf 88521357631633) (lf 1044953874296258696) (lf 112434676543674628493180980) (lf 131951999451166))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 11745452175) (lf 14161600663) (lf 3309861)) (node (lf 117108257235091) (lf 101717107957911) (lf 761889) (lf 3309923)) (node (lf 120409073868947) (lf 1532087) (lf 59930564993069) (lf 131951059927056)) (node (lf 1417379) (lf 128657491845258) (lf 66528306077785) (lf 15704342563))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 16711885001) (lf 3506487)) (node (lf 10671562903) (lf 8120639513) (lf 57731273482311) (lf 3178861)) (node (lf 8117414155484147122316) (lf 811075) (lf 7584161841) (lf 128653061865496)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 1711436585663037500) (lf 15436464230)))) (node (node (node (node (lf 89070240874630) (lf 12483076154) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 133605361361107) (lf 3326211)) (node (lf 6420178585566483398790) (lf 8929043885775664726162) (lf 120960977551514) (lf 3162439)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 136905372803303) (lf 3539321)) (node (lf 2214846489) (lf 1646665) (lf 134156727894226) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 119860592590926) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 14832804051) (lf 3391773)) (node (lf 10134659219) (lf 16443187381) (lf 138553297944788) (lf 3391835)) (node (lf 85232590957988797898440714) (lf 8389107757) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 88521290481808) (lf 58829979639883) (lf 136905641320629) (lf 1425443))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 3288702993) (lf 118761350283414) (lf 3309863)) (node (lf 117110136348821) (lf 100617327796375) (lf 63229100089443) (lf 3457383)) (node (lf 8043618172539944263818) (lf 1499295) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 1482925) (lf 893005) (lf 1693419988130267224) (lf 16241279011))) (node (node (node (lf 43432789794827) (lf 138554572243056) (lf 43432789794827) (lf 43432789794827)) (lf 32439284441139) (lf 136903761928345) (lf 3506491)) (node (lf 10671546515) (lf 136901614297241) (lf 1612345298024710182) (lf 3285391)) (node (lf 18144022454287) (lf 1630279) (lf 132506990739632) (lf 138548666662936)) (node (lf 3288670217) (lf 647185) (lf 139104664395965) (lf 16644423800)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 6862972516324592599178) (lf 16309182611) (lf 3514795)) (node (lf 792713258540826760) (lf 4094074931) (lf 6241869901) (lf 3244363)) (node (lf 50029859676187) (lf 1548349) (lf 136904835915945) (lf 3391869)) (node (lf 270367) (lf 860233) (lf 2007157) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 131955220676686) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 16443449557) (lf 3440927)) (node (lf 14161207443) (lf 31339772796967) (lf 778331) (lf 3318163)) (node (lf 102814874558611) (lf 139100906021045) (lf 129758144512170) (lf 100065222246416)) (node (lf 417827) (lf 99739700883462732043010058) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 11476885643) (lf 16912449637) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 8120901717) (lf 3211569)) (node (lf 17044108140551) (lf 3825655861) (lf 128658297348258) (lf 3260777)) (node (lf 85837127663781805736280076) (lf 4094107681) (lf 139104396091565) (lf 11678187544)) (node (lf 56628540137479) (lf 5302214727) (lf 136905574121688) (lf 16912449571))) (node (node (lf 96216999387275) (lf 63225610002451) (lf 51133398212635) (lf 3375425)) (node (lf 12282159239) (lf 1116994424628740264) (lf 127558852821190) (lf 3359091)) (node (lf 10551960966121102950414) (lf 12027628456416746422278) (lf 1990771) (lf 11678220316)) (node (lf 12416524455) (lf 925769) (lf 139104597278908) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 5973385299) (lf 3244303)) (node (lf 1204243) (lf 7852204085) (lf 8389369941) (lf 3211601)) (node (lf 50029859659795) (lf 8389107771) (lf 136904835670185) (lf 3383707)) (node (lf 2214797329) (lf 13490512009) (lf 68727329415253) (lf 119857371365406))) (node (node (node (lf 1006739467) (lf 14630559834) (lf 1006739467) (lf 1006739467)) (lf 11879702699) (lf 9003002018649834406036) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 6376087583) (lf 3490145)) (node (lf 120409073885339) (lf 139100905971869) (lf 68727060930667) (lf 119856431841296)) (node (lf 1466531) (lf 129206509461643) (lf 1117027414004367540) (lf 14630469667))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 97318524493969) (lf 8120901657) (lf 3326259)) (node (lf 10256524826167014998022) (lf 66524279136297) (lf 860261) (lf 3391851)) (node (lf 6936696433977169445004) (lf 175925618933792) (lf 1974385) (lf 113259898847256)) (node (lf 127004935774343) (lf 13893189830) (lf 136904768684216) (lf 1425475))) (node (node (lf 113809185431687) (lf 133602945179827) (lf 12765570287955624935450) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 33539064422427) (lf 127008761233574) (lf 3277173)) (node (lf 10805829775) (lf 15503794375) (lf 63228563054643) (lf 113260167282716)) (node (lf 15637815465) (lf 1728595) (lf 3129438) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea43bc4130891 0x13aa43cc86d07da 0x1b2a43dc1b30372 0x1c7c31946cb8e3e) (w 0x21f60b986770c67 0x19da43fc05307c5 0x117c3b448818e3e 0x4940b9488390da)) (q (w 0x206425b8197110b 0xf8a443c8490f56 0x186433f48898106 0x19f2445c35f0cff) (w 0x223631d835f0c2e 0x19ec447c70d0e15 0x224e01283e49123 0xdb244ac4d509ed))) (q (q (w 0x18cc383489788d2 0x1c2c38686bc9133 0x226e28185ce8e17 0x227642081251021) (w 0x17fa44fc6330d71 0x1c1a450c61b0e3a 0x1c7c35c48a38e3e 0x229e38f871c914b)) (q (w 0x1c1a454c5ff0d72 0x226c27488ab8d96 0x1c7c33548ad8a06 0x1e9c1fd872e915f) (w 0x1a2c35b86469163 0x22d61b488b3838a 0x13bc45bc6150d9d 0x229e45387069173)))) (q (q (q (w 0x22f644d88bb8bfe 0x1222451c8a30cc1 0x111c1ef48bf8776 0x230e1b783de9183) (w 0x1492462c38507bd 0x1541f248c783f2 0x232e02883e29193 0x186431e48cd891e)) (q (w 0x234603f83e4919f 0x17fa469c02707c9 0x186439447278e4e 0x1e2231ec63d0bfe) (w 0xdbc1f248d5863a 0x3ac22848d780ce 0x236e092817491b3 0x12ec3cf48dd832e))) (q (q (w 0xa2c00748df896e 0x1c4432c48e1837e 0x238e16e82bc8cb3 0x5da472c31f06b1) (w 0xa32473c19101b2 0x8cc2fa48e9854a 0x22bc33b48eb845e 0xc7c1ad830511db)) (q (w 0x15442b648ef832e 0x23ce23585de91e3 0x1aea47ac5ab0b25 0x175a35dc7170e32) (w 0x11a408448f78a32 0x1b0435f48f981ce 0x1a6a47dc67d0d7f 0x1b0434e469b8dea))))) (q (q (q (q (w 0x184e30986648d3b 0x199638b87190cf1 0x23f609c813d001d 0x1ae447fc71f0d59) (w 0x240e30b866e9203 0x18d4336c7190cd9 0x240e48186b2920b 0x241e3dc88fd1019)) (q (w 0x4ec3e0c7c1001d 0x241e483813f026e 0x3a484c7d9001d 0x1c8c2ff47b98f72) (w 0x225e23288968e47 0x5360a780090299 0x174a0a7c71f0cc1 0x53c33b490b9122))) (q (q (w 0x243e3098636921b 0x1c923dac7b5001d 0x1c6438b49118dea 0x185e30b863a9227) (w 0x196a48ac46b0bb5 0x182e322827d0c16 0x74248bc68306d1 0x184432447d98fb2)) (q (w 0xa744594611838a 0x2dc246429d86d2 0x22ce2d585da8c93 0x3a47dc8fb06b9) (w 0x16ac2c849198172 0x247626a85369237 0xf9248fc7190d5d 0xde41f24921870a)))) (q (q (q (w 0x24962d585d69247 0xf941ef8055011d 0x24a61de8488924f 0x24ae18f831d0f1d) (w 0x17fc1ae88810e39 0x1ddc19887f0925b 0x24c628184ec925f 0x3a499c7b1001d)) (q (w 0x12ec3d147bd8f7a 0x24de26787a4926b 0x24ee25d89398f52 0x113249ec4bb0f25) (w 0x15ca49fc465081a 0x5da4a0c1f503f2 0xe842b949438c7a 0x185630a86f2928b))) (q (q (w 0x1bce117823b0a71 0x1c1c4a3c71f0db9 0x252e28085729293 0x1bda37dc70d0df5) (w 0x14f42b846f78e3e 0x253e1c383e4929b 0x1b761ad88810db9 0xbde0e581cf05ed)) (q (w 0xd6a440c1fb04d1 0x1c524a8c5e90cca 0x198a4a3c529128e 0xe9a4a9c6f90e32) (w 0x1c1c2ea49558402 0x3cc077800e92af 0x256e01683e492b3 0x25761ad88ed060d)))))) (q (q (q (q (q (w 0x18fc4afc7110c01 0x174a4b0c1c50002 0x117c2e949638b36 0x259e2cc87aa92cb) (w 0x15b237cc7190df1 0xb7443349698a7a 0x259e4b387ac92d7 0x180630186010001)) (q (w 0x1612301c3bd07c5 0xb743b6496d8b32 0xb743ed496f85b6 0x25ce1b7844a92e3) (w 0x259230cc6190ce1 0x70426c467185c2 0x2596457871489b3 0x25d602b80590a75))) (q (q (w 0x14ea4bbc3bb07c5 0x1cf24bcc05300aa 0xb741af497b87f6 0x25fe1fd883692fb) (w 0x14da4abc50312ad 0x12ec3ce49818aa2 0x237c1dd89838972 0x261e2cb85f2930b)) (q (w 0x17da4aec31d12b9 0x17ca4c4c597062e 0x9d44ae498b8aa2 0x263625d875092bb) (w 0x1e5a4c7c3fb0f4d 0x9d42c349918976 0x2656253836c9327 0x24f400749978912)))) (q (q (q (w 0x26661bc83de927b 0x112a4cdc4370b7d 0x261a4cec89701c6 0x1e524c3c5810a7a) (w 0x165c2fb499f8976 0x268e0a3848c9343 0x1e924d2c3791329 0x1bd437049a78976)) (q (w 0x17e415885f28dc3 0x26a613a83068deb 0x1b7a4d5c53d0be5 0xdec1f246df8e32) (w 0x26be30c8304935b 0x15ca4d8c5110ad9 0x10e42fc49b3849a 0x1a9638886a4936b))) (q (q (w 0x1c4434949b78d06 0x1a4e1b483b70d06 0x24ca4dcc5991079 0x1242044c089011a) (w 0x14fc2f549bb8776 0x26fe4d6836c937b 0x12424e0c37908a1 0x1c3436649c38826)) (q (w 0x1c361bc836c8d9b 0x2716015802f08a5 0x11324e3c43506d9 0x272e1c689c98736) (w 0x15b42b881ff0a45 0x273e1c38452939b 0x27461b684350919 0x17024e9c42f06d9))))) (q (q (q (q (w 0x27562eb85df055e 0x175a4c3c9870a51 0xbd24ebc5010b2e 0x80429049d9854a) (w 0x17aa4edc5d70bb6 0x1b842964947928e 0x277e01283e093bb 0x17aa3aac755001d)) (q (w 0x1a0a30dc61b0e2a 0x1a0e1b4800112be 0x257e137827312c1 0x17be2f782b10b85) (w 0x17e24f0c24d0ae9 0x10dc2f949e3862e 0x1f6c16d875693cb 0x27a625c87e093cf))) (q (q (w 0x113247dc8fb0995 0x225c46c49eb8826 0x27b621c858e91b3 0xf7a4f7c40f091a) (w 0x27ce3f089f18776 0x8062eb82010bb5 0x7124e4c9c908a5 0x227c265460b8c16)) (q (w 0x1224088849302e6 0x18d244fc4131386 0x24140ba49f58e32 0x241618f8193060e) (w 0x229e2ff88a70ba5 0x22a426549f78b32 0x27ee48f872093f3 0x12644fec5ff08f6)))) (q (q (q (w 0xec434149ff896e 0x13542c743ab8756 0x122402c83c48763 0xcc41ad4a01891a) (w 0x242e485835a9407 0x281629783010b0d 0x1ab623d861b0d59 0x281e2238445087d)) (q (w 0x282628085970b9d 0xea505c53f0a51 0x15ca011c023073e 0x27d4357403b8a1e) (w 0x49423f88850d5f 0x1754126894a93eb 0x11fa506c2e706be 0x156a507c3af022e))) (q (q (w 0x28462b9856d046e 0x284e35986c10e4d 0xf0a50ac11502e5 0x114a50bc36d0812) (w 0x126423f4a19870a 0xf9401389269437 0x232e02c88ca924f 0x240623e89010995)) (q (w 0xee430786750d31 0x154c29246998002 0x28762da85ad03a2 0x1faa50fc55303a1) (w 0x1fc42a88a2187da 0x17602f805c9447 0x774512c51309f1 0x27e424c8a22944f))))))) (q (q (q (q (q (q (w 0x28a602f80949447 0x1dda515c1910ead 0x179c24e831702ce 0x18f44424a2d8bca) (w 0x28c639085fe945f 0x1f72519c4a313f1 0x1dda51ac795145e 0x126c3f88a37867a)) (q (w 0x12644fc4a398932 0x1c5c38c87209477 0x179451ec5ff0e43 0x16c43f88499147f) (w 0x1a341b44a418b2e 0x290e08587568d1b 0x2892522c7150bcd 0x77e0e8855d03be))) (q (q (w 0x287427b802f09f1 0x16d42d881df0396 0x11320efc4d50b1e 0x16b42318593059a) (w 0x12fc0c88a34944b 0x1d5c1a38a358f2a 0x113406980ed01ea 0x284c2404a47886e)) (q (w 0x101c48084970d32 0x430786750d52 0x28d40c880d701aa 0x1f7c22684650eae) (w 0x12dc20e85270f5e 0x35e3ee8795024a 0x34c0768a350ead 0x2141f140d781ae)))) (q (q (q (w 0xf41ea80d70d33 0x17fc48886ce81af 0x1b3e3f5850309d2 0x1134480c0ed0ead) (w 0x3c06b845508be 0x291c2c98289050e 0x15dc3d88a250fde 0x80450f89da81af)) (q (w 0x244647485da850f 0x2d44888283050d 0x16b42318593089a 0x14f425b8a40850f) (w 0x13a445585d49223 0x22ae3f387eb0a06 0x132c330c8a50cc1 0x3640c888a5857e))) (q (q (w 0x199633285ea943f 0x1f7418f81a106b6 0x287e50f87950696 0x22ac2a887f10932) (w 0x9b429e845306de 0xf9a512c2e1096e 0x111400780f9010a 0x11943ab8a25016a)) (q (w 0x164c3ed87b108aa 0x1116488858f099a 0x2292455c9711155 0x12643ed8971032e) (w 0x12dc45585510fe2 0xdbc34c826d0f2a 0x1a6622680d30892 0x13241f1806702ed))))) (q (q (q (q (w 0x12dc39386c10c76 0x117c3ab80e70f2a 0x34c05a800f0d32 0x163c2668445089a) (w 0xa1c3f789110b26 0x35e3f180d70f62 0x288a143c31f0fb9 0x11943ab84bd0342)) (q (w 0x186a222c44908aa 0x17fc3ee871d063e 0x17aa30dc7950696 0x238231dc5ff0e42) (w 0x1c942ff4699842a 0x1b3e36787e68e43 0x35c3f0838d0889 0x186439440d78fc6))) (q (q (w 0x1c962ff830b088b 0xc9c18389650bd5 0x2e400781490fba 0x23f43bb811104da) (w 0x10e43f885930f62 0x12442448493094e 0x3a06bc53d01ae 0x11341c680b5077e)) (q (w 0x22f43f548a58892 0x23f61a587949157 0x163c2ca84371149 0x35e06b85310f62) (w 0x1f82488c67f1405 0x1a04334496587da 0x17fc15f87290cd3 0x27e40c8861a8d03)))) (q (q (q (w 0x113423287570932 0x1132501c53d01ee 0x287a511c449005a 0x14f450187db05c2) (w 0x118c3f784650eae 0x10dc2c9826d0932 0x288c22a84b71446 0xf8c01483de9407)) (q (w 0x35c50187e2943f 0x273c1c389de9407 0x1e541a5828693bf 0x1fac50f8964850f) (w 0x280c3f880d70aa2 0x163c21b8a229407 0x35c5018a258a62 0x122421a8a229407))) (q (q (w 0x35c5128a0301ae 0x744513828c81af 0x135411986990aba 0x289607387949407) (w 0x792513c2c30fb5 0x135450e84f9059e 0xb340e98a26859f 0x72c2ae851309f2)) (q (w 0x1c5c38c8663059e 0x14ec0278059145a 0x34c05a800f1406 0x1ec40ef853d089a) (w 0x10f421b85b50b2e 0x1fc42ca826d0872 0x35c26a858f0b62 0x16448c42cf8fc6)))))) (q (q (q (q (q (w 0x10e416789ef0912 0x13540ef858f0b2a 0x112206bc7b101ae 0x1e520efca23071a) (w 0x1752167c7350102 0x1c7438f870712e2 0x35c1b647178bfe 0x1c76205836c81af)) (q (w 0x103c1b640d781ae 0x1a2c35b87009233 0x13a2501c3690b4e 0x7dc2ef4a1d8a06) (w 0xdb2513c51709f2 0xb142c84a2d8862 0x145c0ee84f8858b 0x1a1e3438368946b))) (q (q (w 0x13fa520c38909fd 0x175a463c4f7118e 0x234c27f4a478a1e 0x49414348d38712) (w 0x292e2d585f29493 0x1e52526c87f0a71 0x25640718a2b9456 0x1faa4acc7b1001e)) (q (w 0x494185496592ca 0x68c39a4a4f8fba 0x294e2cb85e894a3 0xda252ac12508fd) (w 0xb9c3ab468b8d16 0x2966266858e94af 0x163c2ca82a90b85 0x297645d85d494b7)))) (q (q (q (w 0xb3a45dc8bb0b9d 0x1d5a167c1970346 0x115422f844d01c6 0x45c51b87dc94bf) (w 0x26dc1b44a61824a 0x2294526800e936f 0x113451181df016a 0x298e3d88463149b)) (q (w 0x29963ee83470fb5 0x15b2533c46d0bb5 0x1b043594a698a02 0x164c06b8a6294d7) (w 0x1242531c36d0b5a 0x23f43ee4a6d8292 0x111622285fe91fb 0x14d2537c50109d1))) (q (q (w 0x1faa452ca23114a 0x29c63f083ed139a 0x35c3d8858b1149 0x1b3a2c5c36d086e) (w 0x1fbc224836f139a 0x22ae45587e6914b 0x10dc53180d71149 0x162c2ca84cd06da)) (q (w 0x229645f87e28b17 0x267c3f181810919 0x10e42c5844d096e 0x293a0c0c36d086e) (w 0x162e1368203061e 0x29c40d08a3b1149 0x115453188970eae 0xdb421a85f30fe2))))) (q (q (q (q (w 0xc12452c0d70302 0xc3c2c587dd050e 0x23f22c5c26d0406 0x10fa47ec1170236) (w 0x11141834a4f819a 0x35c3d88a4c888b 0x229645281810b26 0x85c1a781cf0519)) (q (w 0xc3c02b80b90296 0xeec25485390922 0x12dc3f14a4d917e 0x164c45289e9149a) (w 0xdb406b87b10302 0x14d402d83c28303 0xb9c48048a58a6e 0xb3c1f1490192e2))) (q (q (w 0x2246448835a93d3 0x17cc3f84a4d8baa 0x29c6249849914c7 0x27ee2ff89fb08f9) (w 0x29364b8819d1499 0x29ce12685010add 0x27bc05c8a23001d 0x163c21b85950f62)) (q (w 0x286a3d8c05b0786 0x1c5435985e91492 0x19ac337871f0d82 0x12dc187858b0fba) (w 0xe14224458b8932 0xeec2c587e28cd7 0x24742d887f10f62 0xea42c785950b2e)))) (q (q (q (w 0x60406b84d50a6a 0x143c2b6418186da 0x1ace03681748b17 0xa4226bc1c109ad) (w 0x6ec0f24291837e 0x136e0e084da83cb 0x85a147c1bf051d 0x6f410d4217837a)) (q (w 0x8660de82188437 0xa320f3c1bb03cd 0x6fc474428d837e 0x21604280888e3f) (w 0x82a044c4390bdd 0x137c285420b836a 0x169e27185a68a17 0xeda1dcc3630771))) (q (q (w 0x137c28643b786c6 0x16a627185a88a1b 0x9f22d2c4e30b49 0x6dc13d427d836e) (w 0x153e270854e84f7 0x10122a6c4e10a99 0xd94203440586ca 0x8260da8208880f)) (q (w 0xdda0ecc1b303b1 0x6e4268437786c2 0x134e0dc84d289a3 0x24fa2f7c4bb11cd) (w 0x12fc44247b181c6 0x239e25b8a1a910b 0xeaa46ec4bb11b9 0x12dc51d43ab86c6)))))))) (q (q (q (q (q (q (q (w 0x1836306800091d3 0x2307c60f0001 0x181c00046058c0a 0x630480008c0f) (w 0x712304c63f0389 0x190c0e2463f8c82 0x190e32281c48c83 0xda20e2c6470389)) (q (w 0x1a241b446458d0a 0x17fe39485fe86d3 0x18a2317c7190c5d 0x1b0431846298d82) (w 0x191e38886c48c63 0x188a342c7110d1d 0x1c4432546238e22 0x194638886508c97))) (q (q (w 0x1812344c7130d29 0x1c4c31f46058e26 0x191638986448c7f 0x1902303c7050c0d) (w 0x1c1434346418e0a 0x1a3e37786a28d0f 0x234ac6ef0dad 0x1bbc32140018dde)) (q (w 0xda637783688c87 0x1832316c6b70c59 0x1adc345460d8d6e 0x188633a86208d17) (w 0x183a32fc6750cbd 0x6ec007460f8cea 0x7260e4800e8377 0x3a0e0c1c1001d)))) (q (q (q (w 0x6f400741b18362 0x6fe0df800e837b 0x3a0e3c1c7001d 0x1f1400746758f26) (w 0x1ade3e8800e8d47 0x3a360c7cd001d 0x1f5400746c58eea 0x1bbe3e4800e8daf)) (q (w 0x742007c733001d 0x2c0e84007800e 0x3600681d08017 0x134a0e8c36709a1) (w 0x13740e844d186ce 0x134626e84d083a3 0x24ca269c4bf13e9 0x15ca382c3e300a6))) (q (q (w 0x156c11b81cb0a46 0xb1e163871e8a47 0x1c460058007037d 0x22d2389c31d06b5) (w 0x142445a4719872a 0x228433b47298a0e 0x1dd617f852c8e67 0x19723c9c34f0f29)) (q (w 0x45418347c58c1a 0x19a415f47c9863a 0x1f4621789ec8f9b 0x1f562c884310b29) (w 0xf1a49fc1750f29 0xf941ef89ed80aa 0x282c370872093eb 0x156250dc7e90fd6))))) (q (q (q (q (w 0x184251dc5f70476 0xea41f14a49865e 0x29de1ff8a5894eb 0xd7a53cc4cd0a51) (w 0x19941ae4a7b8e66 0x29fe0f8861094fb 0x1aa2540c63d02e5 0x1c4994a838c1e)) (q (w 0x164a542c00b001a 0x81445a4a8787fe 0x2826504856c9513 0x1fa43f5853f0c75) (w 0x2a2e2878a108c77 0x15cc29e824d14f9 0x1faa53ec50f0ada 0x3dc4994a8d8a7e))) (q (q (w 0x15b43f54a8f81e2 0x2a4e20183aa9523 0x2a5625e847d08fe 0x179254bca3d0bd1) (w 0x19fc1ad4a998a7a 0x1cce399835a9537 0xf6a54ec94d0bd5 0x15f42f44a9f8d36)) (q (w 0x1ddc21e81629543 0x44453081170bee 0x2a9621885f69547 0x1572553c1730f29) (w 0x14d4554c53b0466 0x24041738a429557 0x34c2284a4385aa 0x2abe2cb8580955b)))) (q (q (q (w 0x1bae2a6868b0dd5 0x1b542854ab18456 0x1544994ab38c7e 0x226c4a48a0a956b) (w 0x24ca4a4c599099e 0x2ade2268a230166 0xcc3ed80e90211 0x4f43ee893304ea)) (q (w 0x16449940e9827e 0x288c244848d0166 0x2aee2048ab9889a 0x121c4658a1f1265) (w 0x26740758932957b 0x152c2a488b4957f 0x50c0a089329583 0x2b161558a849587))) (q (q (w 0x176c2f985f70aaa 0x17ca563c5b70402 0x2b2e2db8ac99476 0x2aaa566c5b70be5) (w 0xffc2264aab8776 0x2b462cb85da959f 0x298e2cb859914c5 0x16fa569c2b10bf1)) (q (w 0xa42294ad58562 0x29a653485ce95af 0x22ee2b685011175 0x2b562f98ad50bf1) (w 0x153a56cc06707b5 0x14bc56dc5290446 0x163c29e8a7895bb 0xdb42d8840b14e2)))))) (q (q (q (q (q (w 0x13342d8858e94f3 0x15b429e852906da 0x140453c847b07fe 0x223c48f86df0b9e) (w 0x29e61d787231462 0x1b940d082e71535 0x133406685290eae 0x163c21f853d062e)) (q (w 0x16c42058a710bee 0x124c24d877706da 0x144c11a8a848dcb 0x2a6e2fa856d0ae2) (w 0xfa456fc9b7080d 0x11ec23f80ab07d6 0x14f429486e314d6 0x29e653c87ec8dc7))) (q (q (w 0x1fa4570c71d0301 0x29e63f687ef14f2 0x262c3f483af0dc9 0xebc23d4ae38926) (w 0x17d41538a9a95cb 0x133426b83af0dc6 0x6042c785930fd2 0x2b8c1b6841d0816)) (q (w 0x1f944b28a790b2e 0x1f8c3f087ef0fbe 0x17e2371c7ed0fe2 0x27f251cc4931472) (w 0x290c45349fd875e 0x29c456a8a63087a 0x14040e984f894c7 0x1f7413a85d511c6)))) (q (q (q (w 0xd3c1a587db12e2 0x1c43414a798f2a 0xdbc1ed83eb0086 0x15e42e7850109ee) (w 0x29e455184810806 0x14b41b684cf0fce 0x1f7c3f2853d0a52 0x149c26d83af0f5e)) (q (w 0x15dc5314a9b8aee 0x1fa2531c4930fde 0x298c571c5511536 0x223c48f86df0d3a) (w 0x1c8c51887270cd2 0x125c24987ef0bfe 0x1f841f687eb092a 0x173c0f9850a94c7))) (q (q (w 0x133c2bc8ae7914e 0x1ba456e8723111e 0x100432286870daa 0x28c436f83af13fa) (w 0x13c448084508af3 0x65c2808a790baa 0x1fa42a8856d139a 0x223c1f583e90af2)) (q (w 0x17fc39189f90cd2 0x1fac3f887df0fca 0x1f6a53cc7ef07da 0x2b761a787dd04ea) (w 0x1fc43f08a6314f1 0xebc267852894c7 0x29e629e85510fd2 0x1b8e3f18a630dc5))))) (q (q (q (q (w 0xdb2531c0e70899 0x2bae2fc8ae9895a 0x283c55184ad0eed 0x11fc1ff8a630f2a) (w 0xdb43f483af13fa 0xacc2fa4aa38aa2 0xd741af83171486 0x9341338265150a)) (q (w 0x290e1f785710e6a 0xfb43f58aa30992 0x19fc22f87570fc2 0x2a8e518891f0bfe) (w 0x2a8a576c4cd0b0d 0x2a8e3f787e3098a 0x5be531816f0f29 0xffc29a83a908f5))) (q (q (w 0x1fc2577c18109aa 0x102c5274aa39546 0x2a8c3714a4f8b62 0x1b7c1f48a9a8dc7) (w 0x1a745358669111e 0x1c9c2ff87231462 0xdb43f4841d086a 0x1fbc22a87f10aa2)) (q (w 0x1ddc19f85f49537 0x2a142e7819d0b2e 0x15b413382650a02 0x223c1f787350ae2) (w 0x2a8e3f8872313f2 0x2a8a4f2c43513c9 0x2a6e22a87ef1536 0x28c436f8a590a51)))) (q (q (q (w 0xdb42d8842d075e 0x296629e80d70fd2 0x2b62577caef1399 0x444229818506de) (w 0xebc4fe847f07fe 0x1e540738aef0fd2 0x27e448f869d032e 0x2a1256cca310e4e)) (q (w 0x115456c4af184ca 0x29644f2847114b2 0x1fc43f08a9b0fda 0x29663f186e312ca) (w 0x19a444786df15c5 0x1c8c518869d14d6 0x2b5254dc7270bfe 0x1fbc2bb8a9b13ca))) (q (q (w 0x1b742944a9b88aa 0x1d5c26681a105ce 0x17dc18b88970b1e 0xdb41d785b1085a) (w 0x1fbc29e80d70fd2 0x1fc43f687e30fc2 0x29c42cb88ba8dbb 0x125c24a8a9b0dba)) (q (w 0x11544b28a590926 0x1f8c3f087ef0dc6 0x281424046dd8fe2 0x22ee0d087568dc7) (w 0x15e61f583e90af1 0x28fa4b2c1a106b5 0x35c3f68a598b32 0xffc2244a9b8a7a))))))) (q (q (q (q (q (q (w 0x112405b841a95b3 0x2bce1bf8ae388a2 0x15441b588a509b2 0x2bd622a87f10dba) (w 0x16642f48197050d 0x28c4489857715ea 0x15445214af58fde 0x17a4115854c95ef)) (q (w 0x2bdc3f885990bca 0x2bd41f486870dd2 0x1fac1ea87df0fca 0x28c448985ff0cfe) (w 0x1fbc22b845b08aa 0x5454a422b8fd2 0x1e5408b8a8102ea 0x1cd40d581a90eee))) (q (q (w 0x1ebc3f2818707de 0x1536374854c952b 0xdfc374c51109ed 0xf6c038860e95eb) (w 0x11243ca836f0246 0x1a743d787df14c6 0x1c9c53583af08fe 0x1a344fe840307fe)) (q (w 0x1d5c54a822b07d2 0x115422d845708be 0xfb423987df0fca 0x1fbc3938a6b0c2e) (w 0x1fc42a88aa28457 0x25a62808968952b 0x2a542cc85cf0bca 0x28c44898723111e)))) (q (q (q (w 0x7cc2a281c4952b 0x173c2f285e90536 0x10042cc89f70d16 0x2a543f489fd0af2) (w 0x244c11583eb07d2 0x1f943918a31111e 0x1fac3f787af0fbe 0x29cc1af422b87da)) (q (w 0x1f741a389710ba2 0x3b40f24579863e 0x2a56262822a94e7 0x1cd40d58a0d0ead) (w 0x2bd436e818707de 0x154453c84db0fce 0x1fc42bb847307aa 0xdac56a4a798fde))) (q (q (w 0xfbc39a81ab0dba 0x2832551c7f107aa 0x29e455187570342 0x1b7c3f7857708e6) (w 0x1c8c518867f111e 0x126c3bb84930bfe 0xfb43f5822b0932 0xdfc27b422b952a)) (q (w 0x17d4530879494f3 0xffc2c480e708fa 0x101a54ac44908a2 0xda43ca811f0d4e) (w 0x247c1f48a6308fe 0xebc4fe8a3107fe 0x2bd2551c7df0fca 0x2ac2034af789aa))))) (q (q (q (q (w 0xf5c4ff88e715f3 0x1a9c36384d109d2 0x171c1f483690d16 0x1b3448f89130bca) (w 0x1f7c3f287231462 0x1f9c2a887f10a7a 0x2a8c3f480d715ee 0x116c22b845f0eae)) (q (w 0x15b257dc7ed08aa 0x229454a8afd873a 0x1fc423981870dba 0x12c42d985f2952b) (w 0x7fc13281ab150a 0x15c42b6873506d6 0x2a5452183ef15de 0x17fc518867f123e))) (q (q (w 0x1fa43f6847307aa 0x115c22f87571546 0x288457d845508b6 0x7fe3f887ef0456) (w 0x1e54521c0e708a1 0x2a565778afd032e 0x7ac57fc32f0389 0xa4c275835f06ba)) (q (w 0x9943f38a8509a2 0x934280851d0d8e 0x15b4345873515ee 0xfa41f78aef0ae2) (w 0x19fc366891f152a 0x1f942ff87231462 0x1fa43f687af0fbe 0x115c22f87571546)))) (q (q (q (w 0x288457d845508b6 0x7fe0ff87ef0456 0x114228ecaf701ad 0x9341af4aa386fe) (w 0x239c57c847a95f7 0x13a42848afe95f3 0x1b1c57c84d107ae 0xfa41b4868b0d4e)) (q (w 0x17942f585a30b42 0x28c4366891f1226 0x1fc43f3838f0e46 0x149c2a8851d01ae) (w 0x1fb43d787df0fca 0x10741b64af98a7a 0xf6c234816e95ff 0x1f9c0d084e70eae))) (q (q (w 0x108c57f85cf15ea 0x13341f583e915be 0x1a7423f85290156 0xffc447891f0dbe) (w 0x1c8c518872713f2 0x2be43f483af13fa 0x5be3ef87e50a7a 0x5bc518891f15dd)) (q (w 0x8ac3f687ef03fe 0x279a273c3ed0fd6 0x1e542ea8a95069e 0x15b40cb85010742) (w 0x27e4447891f0fde 0x1fb427387231462 0x7fc1f687eb02de 0x29a2273c7ef0456)))))) (q (q (q (q (q (w 0xfac1f48adf0846 0x223c48f847f0156 0xebc4fe87231462 0x1f940b784e70fd2) (w 0x7fc11587ef0fbe 0x296a0b7c3ed0fd6 0x65c3c941ff89aa 0x29a626a853489cf)) (q (w 0x169a54ac4c502dd 0x163a577c5d5053e 0x2bfe21b8af98816 0x133457a86e506da) (w 0x14743f483af0a52 0x147624c87f10a7a 0x25c41bf81dd09f9 0x2a14453836d0a26))) (q (q (w 0xd0419f85970b62 0x1b7c28e85f914e2 0x126c3bb84931462 0x1fb43f784990fe2) (w 0x5bc5108a950456 0x1b962d88af88a3b 0xd6a577caef0b9d 0x19fc45385a70546)) (q (w 0xe40864b018bfe 0xb9c3ab84690356 0x2c04480c2d51202 0x1bfc1f784c70e6a) (w 0x1b941b6838f06d2 0x1f7c3f2855109ae 0x1ddc24a84970fda 0x2c0624c87f10936)))) (q (q (q (w 0x68c36e89010e69 0xd7236ec7ef030e 0x173c28086dd13c2 0x29c418b8597114e) (w 0x19fc4478b010bf2 0x288428e85ff0e46 0x124c23987ef07aa 0x12643f8849b0eee)) (q (w 0x5be54a822b02de 0x2802115c37f09f9 0x28242f9451d8aa2 0xb940e246dd8fde) (w 0xd741af8293065a 0x1f941268267150a 0x223c573432d8f5e 0x1b5632286d50e46))) (q (q (w 0x240609e83c1091d 0x27861b6840f0301 0xcb639a82650659 0x1292504c1391265) (w 0x163a252c6870d6a 0x2b420246b587fe 0x602538c5830b02 0x2ada54ac41315ee)) (q (w 0x122424683c1112e 0x2b5421b8aba95cf 0xd72580c5511316 0x71419785e70452) (w 0x1ebc3f284c705c6 0x173c28485070d16 0x1f7c3f289f70b32 0x1c8c44785ff0cfe))))) (q (q (q (q (w 0x127c2508a311226 0x2c1644b87569607 0x5cc037860f01aa 0xfac263868d02ea) (w 0x12843d787df0fca 0x24cc55b8011093e 0x4d402c81390f2a 0x104c244848d0222)) (q (w 0x2ade25187770926 0xfac1f68b030da9 0x127c25087df0fca 0x1fbc55b87ed0b32) (w 0x17fc467816f0fc6 0xe0401a80308dab 0x1e5456180f300f6 0x1cd4277817503a6))) (q (q (w 0x6741f783d707b2 0xeb424784a50222 0x1604294859b0752 0xe3c57a87e7099e) (w 0x28041ff840906da 0x14f42a887e909b6 0xf543ef87e50dba 0x17fc46784930fde)) (q (w 0x1c8c44786fb0d9a 0x1b543f88a310dbe 0x28842bb816f0fc6 0x14044788a008063) (w 0x1a2c3808aef006b 0x1f8c24987df0fca 0xd42e74ab78fe2 0xfa43f58ab70852)))) (q (q (q (w 0x1fbc1ea83eb07da 0x1fb420987f10926 0x3ac51540358fc6 0xd24acc95901e6) (w 0x1c8c44786d50062 0x1054499403182de 0x136c57a836c806b 0x39c55346d59602)) (q (w 0x13140184a2b81a6 0x2a9e2098ab88063 0x2ade4ca851111e1 0x12ac55cc19d0eed) (w 0x229c1ab85e89607 0x25c2583ca311226 0x1e4e45381970f26 0x284427888970891))) (q (q (w 0x104c54a81a10eae 0x270c09e84b492e3 0x1d5c1e08ae7152b 0xdac4e481a112b2) (w 0x163c4b884d70302 0x165c2cc87ed0826 0x25c64fc85e3160e 0x2aea55bcab71315)) (q (w 0x2bd44ca86d508ca 0x1e4c2cb8ab709b6 0x2ade0d087570fde 0x1ddc086818d1449) (w 0x2654255803908d2 0x133c2c083ff1402 0xb5428088f10fd2 0x1bec3f788a70b9e))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c0c38723111e 0x15dc55b87e70342 0xc5c5268776944b 0x139c2fa84ab0a02) (w 0x29362a8898b11e2 0x1ddc247815901d1 0x67444b85870752 0x14f41ff84150a52)) (q (w 0x61c36e8a010bee 0x2c0c3f481a10eae 0x165c52687e9099e 0x15dc55b87e7144a) (w 0x1c8c44786fb0fde 0x1122074ca310dbe 0x265444b86dd86fe 0x29342c784d71402))) (q (q (w 0x1fb420987930b2e 0x1fc40d0875701d2 0x27e41f7873512e2 0x1fbc1ea83ed0fd6) (w 0x3a60b787e30062 0x1aee2f486bb0995 0x14444e482d109f9 0x44c3bb479386fe)) (q (w 0x1c41b686010952 0x4441ed803d091a 0x28ac1b789330f2a 0x11342248a2314c6) (w 0x11543d787df14be 0x15e24b8c45f0eae 0x223c2ff867f0b32 0x17a429e84c90e46)))) (q (q (q (w 0x166451889130bca 0x26dc53845798fda 0xf041b58a94944b 0x25c2526c4130302) (w 0x1134069817707b2 0x1d5c22a8a630f2a 0x150c48b819708be 0x116c3ef87e50bca)) (q (w 0x1d5c531879508ae 0x244c2ff88cf08be 0xdfc393869d1462 0x1a024b8c4550892) (w 0x165c2e5859304da 0x135c3e88a5a952b 0x29343f48a9512e2 0x34c07689330fb6))) (q (q (w 0x2a9c52f844d1446 0xc42f185790826 0x1d5c0b787e308aa 0xc63f780e908be) (w 0x114427e81f514e5 0xdfc288857111b2 0x15e62a88b01132a 0x17e4186822f042d)) (q (w 0x2afc225430d891a 0xc36186899515fa 0xc34204848315a9 0x136429a85370782) (w 0x1b52186c5510af2 0x15e657a89951576 0x160c53880ad1505 0xf42e381d70b02))))) (q (q (q (q (w 0x24cc3ed84e909de 0x112451180ed06de 0x1ebc3ef8a5f089a 0x117c3ab845708aa) (w 0xeb42a385288dab 0x183c300868d0c12 0x24cc13b81d5007a 0x114407680eb0fb6)) (q (w 0x13a4275836f06ea 0x16042c385c70b3a 0x1f9436a83ff082a 0x116c22a87af0fbe) (w 0x117c3ab87e308ae 0x1b7c2bc87e7099e 0x1c8c51886cd0df6 0x1fb418687e909b6))) (q (q (w 0x3a422f875708aa 0x1fc40b787e30fde 0x1834196430d8062 0x1b4038867f0aea) (w 0x250c2ff85ed0226 0x135c0c6858f1502 0xdfc3bb88f1007a 0x34c1ce89330f2a)) (q (w 0x288c53189950956 0x2a9c52f844d0892 0xc43f8830d0826 0x1f8c22a87af0fbe) (w 0x3a422f875702de 0x4f44e140318fde 0xc60188a2081d3 0x44e26a8aa914d1)))) (q (q (q (w 0x39409a807b0309 0x68c3ab87770e6a 0x1e540c381a1033a 0x13fc1ce84f880f7) (w 0x5be1c5845081cb 0x23c2186cafd0891 0x1544186832d8742 0x151e2c485f4861b)) (q (w 0x24ca2bcc67706bd 0x2fa4b8c0eb01c6 0x151c4524a83818a 0x2a561d08a108a8f) (w 0x2aa612a82e511c9 0x79255bc31f1259 0x172c2f44abf9282 0x2a6654c856c9603))) (q (q (w 0x2b04172825506b1 0x17ac2f485a30b42 0x2bce1b58af286b3 0x2b3a581c5111421) (w 0xea42474b0781a6 0x229c4c4835a9613 0x2c2e583847c9313 0x176c14382d506b5)) (q (w 0xdb423789d4961b 0x6743ab87770952 0xc12587c50f0342 0x14f413a85370406) (w 0xd3c30d87dd0fb6 0x19b43ca82870696 0x12a41b6461b9462 0x2c4e26c861a9623)))))) (q (q (q (q (q (w 0x82a587c031161e 0x87c329c6410ca6 0xd7402381ed05ae 0x19fc182830706b6) (w 0x9d451885ff0cda 0xd2c1a787dd0fb6 0x1fb43d787e5050e 0x2c563f885270f2a)) (q (w 0xf0450b839d13a9 0x2b9c2478abb08a2 0x1d5c561846b01ce 0x2c543ca81a100f6) (w 0x2c4a03dc03107aa 0x1fb4018828714fa 0x1ec24987f11442 0x1fc458787ec9587))) (q (q (w 0x1ec5618a210926 0x2b0e2a8858a80f7 0xd72573c0311442 0x17e418b8571049a) (w 0x17fc33f8a210aa2 0x67451b8216961f 0x14d429b83c1045e 0x136451085510bf2)) (q (w 0x28de3f18b0f15ce 0xfb43f5851911e1 0x1ec51bca37132a 0x2afa03dc7e30062) (w 0x13dc27c834f005e 0xbc0f24abf8a1e 0x161c1ff8a00961f 0x2b761a58adc9627)))) (q (q (q (w 0x123c1ff83a9130d 0x2b745894987891a 0x1f9c26787230df6 0xf541f687eb157e) (w 0x13da55fc0310fd2 0x1fb2587c4f9161e 0x1e543f184db157e 0x2a2c3f54abf80f6)) (q (w 0x2c32589c03107da 0x17fc33f89f908aa 0x244c14385e90b2e 0x39c3ab4b0d9462) (w 0x2c340c381a1030a 0xffc24883c500aa 0x1f7418385870222 0xf54143834b15ba))) (q (q (w 0x133c24987950062 0x28c433687230df6 0x1fc458987e90fce 0x2c3c1cd8a26962b) (w 0x2c5e28a834f09ee 0x2c661bf846708a1 0x176a58bcb170061 0x27e416a8b1b88aa)) (q (w 0xc740ce859706b6 0xd2c56e87dd0b06 0x17fc33f87230df6 0xb5457d8574963b) (w 0x14642eb85df0bda 0x27e41f684550fd6 0x17fc33f80310926 0x1f9c2678b1c95f7))))) (q (q (q (q (w 0x26542558777162e 0x136c55f8493162a 0x1fb4018807b0fd2 0x24ca03dc7e30f2a) (w 0x10c44ea4abf81de 0x2c3a58ac50f148e 0x13e451385df0592 0x2c5e231836c8593)) (q (w 0x275458ec51906d9 0x119c58b4abb9576 0xc45108abb162f 0x15c10b4abb8fc6) (w 0x2c8628a84f6963f 0xdb253cc51514f1 0x1d5c236c46f08da 0x275422a89f89647))) (q (q (w 0x65c53e892f0952 0xc428784930fe2 0x2c9621c89d4925f 0x2c7a593c50f148e) (w 0x14644ea4b1f8626 0x274c0ef4b2986d6 0xf54596cb291657 0x132a497c92f0062)) (q (w 0x1afc4978455032e 0x2aec51084930e4e 0x17e2497c7e300f6 0x14ea379c5550de6) (w 0x24ba379c6f3163e 0x24be3f18031146e 0xd6a01ac0350891 0x4e42464a37863e)))) (q (q (q (w 0x2cbe18f835c963f 0xb22598cb170061 0x275c2744b338a1e 0x11441ff836f0b02) (w 0x44454080d3089a 0x1bec3668031130e 0x133c51886df0e46 0xc459987e7032e)) (q (w 0x136c03d87ed1442 0x1f8c55d892f0fd2 0x28824ebc031162e 0xc41ea8b13165a) (w 0x27e40c88b229577 0x124c0188abb08aa 0x1ddc0c68afa9577 0x275c55d89950956))) (q (q (w 0x1ee03d87e3125e 0x24be2dc83370bed 0x17aa379c6f3091d 0x194410449d78aca) (w 0x1c8c37d85808ca3 0x1d5c1ff8a629577 0x2c3426681a10b0e 0x1bec3ca861b15ba)) (q (w 0x1ec24c87ed0e46 0x15ca30dc7f10062 0x154c5428add83f6 0x165c54c4afb8ada) (w 0x28843f8850f148e 0x1fc424c88a10e2a 0xeaa589c03100f6 0x1034499801107d6))))))) (q (q (q (q (q (q (w 0x8542f2836d0b3e 0x14d429d87dd0a7a 0x11f41d48125023e 0x2ca40ef83ff13fe) (w 0x12641ea87af0fca 0x228438a80310fe2 0x1fb403d872714d6 0x186c5898a2109b2)) (q (w 0x186e58581728b3f 0x2a12585c2e90bb5 0xd042fc4b13944e 0x167a599c555165b) (w 0xbb42ef4ae795ce 0x15bc0fd85de966b 0x43259bc5510a36 0x15444524b39806e))) (q (q (w 0x2b9c26c8a211677 0x1ec23983d50b3e 0x14840e685c08b3f 0x11c2a1868295cf) (w 0x14bc294837506e2 0x143c3f384cf09d2 0x1b3436f88e71442 0x28c4200840314d6)) (q (w 0x1f944fe87270e46 0x1fb401887af0fbe 0x1ec24c87e9075e 0x143c51048e78a02) (w 0x14f429f8a90967b 0x1c542eb85970bca 0x12643f480311142 0x167c3f888e700f6)))) (q (q (q (w 0x2cfe2b68a2091cf 0x2d0619f83411509 0x183a59ecb3d0061 0x1f7437182070806) (w 0x125c24a8a390d1a 0x14bc3d787df0fca 0x27f2371c5290a7a 0xdd41b886e315b2)) (q (w 0x1f9c26784e906de 0x1b3437d86df167a 0x1c9c3918a3114d6 0x167c3f483af0fda) (w 0xdc628088e700f6 0x2cfc51085571625 0x2b662eb85b906eb 0x1f6c17789650ead))) (q (q (w 0xb542c182fb04ea 0x1f742eb85df0b2e 0x14a4297853d1472 0x1b7c56c87e7099e) (w 0x1c8c51886770df6 0xebc26d87ed1142 0x239c03d859f0fd2 0xdd256cc3710062)) (q (w 0x175c2dc859f09b6 0xdd6473803106e2 0x18b453088fd0255 0x1f741048655062a) (w 0x165c2c1826d0602 0x80c11180470bae 0x11fc294852f0222 0x29ac37d86df0806))))) (q (q (q (q (w 0x1c9c3918a3113fa 0x2b641ba87e7099e 0x1fb401888e706e2 0x1ec2cf87e9075e) (w 0x4ae2008a9280f7 0x124c24d8b330eed 0x1ee598807a8413 0x2c2a1b8c6fb0e45)) (q (w 0x99439a43758b5e 0x1652200c3ef0ae2 0x1354164459f8832 0x239e4ca8a4a8593) (w 0x17da53ec31f14f9 0x2d0455c4a938476 0x2b6606c81729573 0x2c8a54cc7151531))) (q (q (w 0x1154585c9f90342 0x228424c8a989627 0x1fac2878a470b2e 0x2a66598803107da) (w 0x1fa426b86b513f9 0x2a1429e8400967b 0x2cfe2cb85af0bca 0x22ee54282f11175)) (q (w 0x14d426683d709d1 0x35c1ff847b0752 0x288428c8b3d0302 0x29ac24c803100f6) (w 0x1f9c39186cd0e4e 0xf5e28087f11532 0x16b41f68b1d0fd5 0xf5e018807b07ae)))) (q (q (q (w 0x15d439a81fb15e1 0x14f41f687eb07de 0x177c2cb85af0bca 0x1c541eb85758bae) (w 0x2cc4018807b1142 0x27821ebc7f10932 0x1f8c0188a210a32 0x163a4f0c07b07ae)) (q (w 0x1ec1eb87e31232 0x146c28c84d7167e 0x27841f687eb0a1e 0x1c543f8807b0062) (w 0x228438a85751142 0x1fc4598803100f6 0x15d42498aa68aeb 0x1ec59883d70fc6))) (q (q (w 0x177c2d78afa87af 0x155c2fa45758bae 0x1fac2878b3c93c3 0x2cc42d585d707da) (w 0x288601883d700f6 0x15442fa84011589 0x246451087e28803 0x146420084d70b1e)) (q (w 0x8041f687eb0a1e 0xf5c2d585db0bae 0x1006018807b1662 0x292c2fb823b1589) (w 0x8042ed84010926 0x1ec59883d70b56 0x135453c40318062 0xf5e1d488c280f7)))))) (q (q (q (q (q (w 0x1a4a200c38509ed 0x10b445f404b8096 0x19c042893e8d27 0x24661df83de9187) (w 0x2b3a49fc233042d 0xea41df89ff12b2 0x133c2744a2193d2 0x231454cc36f0fce)) (q (w 0x2a642244ac587be 0x27fc54cc3ff0cd6 0x24ca578cac50752 0x14ec3ab82150f62) (w 0x19c26c836d0bde 0xf8c50f88c506f2 0x2afc3ca421587be 0x279c2bf8680957f))) (q (q (w 0xdbc069897109d2 0x19ac224844d0fce 0xea41df89ff07fe 0x1f741a387db042a) (w 0x2884586861b024a 0xc43f08af10fd2 0x1c9c53586170a02 0x8563f687230d9a)) (q (w 0x195a30dc1e91169 0x114212cc2590c7e 0x1fc231fc3871126 0x15fc2744215842a) (w 0x1f6c2b089ff0d02 0x1fa429a82cb0752 0xb542b687eb0a7e 0x19ac26c87e70bbe)))) (q (q (q (w 0x11241b780310fc2 0x2754218844d01a6 0x179429e87230d9a 0x165c3f688a10e2a) (w 0x8563f882150bae 0xdb4165c5b713b5 0x136429a85510caf 0x279e1ef88c506f2)) (q (w 0xdb4510c4ad158d 0x23f4224877706f2 0xea423d847f07fe 0x2a6423d48fd93ce) (w 0x2b8a4f3cac50752 0x14042eb85b70e1a 0x1f8447e87e913ce 0x29ac10a84730062))) (q (q (w 0x1fb439186cd0e4e 0xb2e1b582ca842b 0x24ca47ec07907cd 0x85254cc07f00f2) (w 0xa642d442159626 0x17d2563c5810b0e 0x2bc645d8ab90aaa 0x27ca57dc3bd07bd)) (q (w 0x29e41b649f38062 0xe1420489f309b6 0x27ce01887e10cd6 0xdb2586c2550c21) (w 0x2cc64ca8acb9596 0x8543f18b1313e5 0x1054189849093e7 0xf8c0298933042e))))) (q (q (q (q (w 0x14d429d82330c7e 0x284454643138776 0x1fa42eb85970bca 0xdbc01a4a8d8fe2) (w 0x133c56284e9077a 0x1c3422440358c7e 0x16dc2c083ff158b 0x14042eb8a8d0b2e)) (q (w 0x1fb43f484cf006a 0x2cf64ac89f8951b 0x1c5436686fb1519 0x1f8418988a10e46) (w 0xdb2189c7e30062 0xc4a546c995159a 0x8544f987e709b2 0x2ad41f242159626))) (q (q (w 0xc4e1c288c50c7e 0x1e524f9c66b082a 0x2c442474acd82ee 0x940bb8abe9627) (w 0x11ec1ff845301a6 0x1b0c35c88cf11fe 0x225c3ab81a10996 0xf941d483bf00ce)) (q (w 0xc43f08385118a 0x2dc2284abf88aa 0xc4e33583850626 0x2afe01887e1157e) (w 0x19c06981831599 0x2afe55f87e2959b 0x11544fc81a11609 0x1134206836c960b)))) (q (q (q (w 0xde40298acd1266 0xf7c1f1853b13d2 0x27a601887e10c7e 0xffc2268a5f1679) (w 0xea41df847b1266 0xc43f0863f13d2 0x27a63938a6b0c2e 0x27a252fc95908a1)) (q (w 0x1fbc55f84d9160a 0x2b8a4f4c7e3042a 0x14ea55fc36b06f2 0x2cfe1df8b3d90fe) (w 0x1f8422a88c51155 0x1fbc3f685990062 0xde454d85349687 0xeec4f983df09b2))) (q (q (w 0x1fbc5a180310fc2 0x27ce01887e10776 0x13641bc89950de5 0x1fc41dd88c507be) (w 0x27ce01887e113e6 0x27ca349c4350d25 0x23124f9c9e9042a 0xc43f08a9b8776)) (q (w 0x154452c87f09687 0x2d0c26c85350a7a 0xeec3f682150fde 0x27cc01887e113d2) (w 0x11444b8875693d3 0x2af24f9c45508be 0x22fc2478a598176 0x27b41f24abd8776)))))))) (q (q (q (q (q (q (q (w 0x27a44f6c385118a 0x29ca5a1c0310fc2 0x27cc22887570006 0x2862539c45508be) (w 0x24cc0f2840901e2 0xe841de802706da 0xe1418988c507ca 0x13fc5a18b4583f2)) (q (w 0x27a426d83850802 0xf925a1c0310fc2 0x31c05f42cf859e 0x2d1e2cc85e8818f) (w 0xdda385c70b0995 0x13ac322801f0d22 0x140c1fb83f30b36 0x1f943f586cf1156))) (q (q (w 0x1b343f380310fbe 0xffc22946cf8e46 0xea402a847b12b2 0x29424acc3df07ca) (w 0xea43ca83e30102 0x273429e8529032e 0x2d264ac8a5186f2 0xc43f089f90d9e)) (q (w 0x1b7c3938a6b099e 0x2d2e3f787e71462 0x1f843f5850313cd 0x1b343938a6b0062) (w 0x1f8c3f687e70e46 0x28ac2264b4d88aa 0x160429483ff08f2 0x279c4e685c70a7a)))) (q (q (q (w 0x2afc3ab8b4d1692 0x1f8c5a5845508be 0x185c26780310fc2 0x1bec366872714d6) (w 0x1f9c51886df0e46 0x297a4f3c7ed0fde 0x1d5c1ef83bd112e 0x1b3c5288a2b8342)) (q (w 0x133c01887e113f2 0x1fbc3f38a310dbe 0x16042e3803494a3 0x294422a86d507fe) (w 0xc43f089e708e6 0x1c8c37d86cd099e 0xd63f687ef0fce 0x15042b4821f0a55))) (q (q (w 0x13ac34581eb038a 0xfcc2cd859d0baa 0x1fac455850307ee 0x133c3d787df0fca) (w 0x1b3445087070de2 0x1f9c51886df0e46 0xd601a87e88a83 0xd236ac6450d21)) (q (w 0xd610a89e91686 0x2c3210ac36b0961 0x75427549e784a2 0x2a6453a49e98a12) (w 0xffc20b89ff14a3 0x297e4ac83790302 0x104c586c3790301 0x29ac52f87e31456))))) (q (q (q (q (w 0x1f843f880350e4e 0xfec39a84cb0062 0xdb252fc7eb1152 0xdec49981810822) (w 0x9c0f24b438712 0x282c53b847a9693 0x684591831294ef 0x1a2c38085a49647)) (q (w 0x2a6453a8a769697 0x163c20984170fc6 0x29ac36f85e50b2e 0x22843938a310e2a) (w 0xc43f08b2309ae 0x1cd43f587e90a7e 0x297c45484cb07f6 0x1fbc3f580350fe2))) (q (q (w 0x29de372836c94bf 0xf9203dc4d500f6 0x8045784b4d959a 0x6843ab846d0bb6) (w 0x2bc62d588a90996 0x17d454c823d0129 0x22ec55c83a5082e 0x175c10089db0b1e)) (q (w 0x1cd423584d70bb6 0x6841fd87571646 0x1f8445484cb030e 0x2bc42d587eb0062) (w 0x22ee01a87ef14be 0x292a52fc06707c9 0x28ee2d584831476 0x227a4acca6b12b1)))) (q (q (q (w 0x1d5c1de87950342 0x1f840768a8f01ea 0x27e244fc0d30062 0x12d2515c7e31456) (w 0x12441b58a4d1412 0xeec0c088bf13be 0x25644fc4a098826 0xc43f083850e4e)) (q (w 0xc43f083851456 0x164c05c848c92b3 0x132c27387169457 0x1fac3f385031152) (w 0x27fa273c8bb12b2 0x1154189471787fe 0x2d2a454c0310fc2 0xfcc45dc2a3084a))) (q (q (w 0x25661fb85eb0bca 0x24cc526c3bf07c5 0x18fc39a8a8f9532 0x16b42c74ab987f6) (w 0x1792591c40b15e3 0x112245dc5eb1176 0x105c55c4b0d961a 0xd401887e1161a)) (q (w 0x2ae627384550fd6 0x2a641f2837d151d 0x228438a8958969f 0x1fc455c87e90a7e) (w 0xd42bb87df0fca 0xd4a4acc4e70fd6 0x2042c988e10512 0x1cd41ff8a9900fe)))))) (q (q (q (q (q (w 0x1c9c53583fb08f6 0xefc3f180310fc2 0xf7c1f283a90776 0x1f8403d89db073a) (w 0x16ac2eb87eb0062 0x139c22a803512b2 0x22a4273407b8fde 0x28ec23d87e28513)) (q (w 0x1cd454c83e10752 0x1f843938a6b07f6 0x2f41ff87eb0062 0x135c1ce858f0b22) (w 0x175c03d828913b6 0xd43f789590b56 0xa1a03dc4e708aa 0xddc00e801902ee))) (q (q (w 0x71434881e909da 0x8942d1868b0c8a 0x15a42f284c907e6 0x1bc438a86170d9a) (w 0x228439387230c76 0x1fc455c87e90a7e 0x116c3d787df0fca 0x1f9c281803108ae)) (q (w 0x1ec3f584e71152 0xa1e5a7836c803b 0x13b40bb81d700e5 0xdbc3ca87db007a) (w 0x298c06980ed12e2 0x11ea144c44d0892 0xa241ff841714a2 0xfcc39a868d0c42)))) (q (q (q (w 0x1f7c3f284c907f6 0x116c22b87e70a06 0x1c9c53586170fd6 0x117c3ab87230d9a) (w 0x22a401887e108aa 0x21dc4d28aa68513 0xf8414487e287c3 0x139c22a807b003a)) (q (w 0x7601a80310fc2 0x100203dc42d06d9 0x143c523866b0b12 0xdb428c8a108513) (w 0x14e431f870487c3 0x1326586841701ae 0x23fc23d83a91332 0x1cd40d184cb0d72))) (q (q (w 0xffc2058417050e 0xa1e5048b0d0fc6 0xf82273c4170899 0xa1c310c4d71646) (w 0x1f8400e80350512 0xb22143cb0b0062 0xefc26442c98a1e 0x18fc2ba89330a32)) (q (w 0x1884264cb0d082e 0x1f843f784550512 0x1fbc01a82870062 0x27941b64287803a) (w 0x1b0a144c551065a 0x135c53b45759116 0x146452384c90c43 0xa1c58b85ab0bae))))) (q (q (q (q (w 0x1f8400e80350fde 0x9c27f42878062 0xde44fa40279266 0xf9455a83de8993) (w 0x105c57083790c7e 0x1c742c7463b961a 0x273429e85e50b2e 0x135c51889130b8a)) (q (w 0xc43f083130c76 0x148e29189cc8d23 0x27d2348c6910fe1 0x18ec348837910ee) (w 0xf9231dc0310fc2 0xdb45a18411004e 0x27340c084d5167e 0x1a46153828c804f))) (q (q (w 0x7401a8b050c75 0x1c74229463b850e 0x132c36188cf159a 0xf941ef805513e6) (w 0x1882382c0310fc2 0x1c141c289cd01ae 0x35e2e280310fc2 0x2672013c551004d)) (q (w 0x1c161f28a99082e 0x9c38283850c41 0x6840d187570e6a 0xc43f085c501ae) (w 0xa2420989f4804f 0x233c56684511392 0x1544f984cb0d86 0x9c1bc83e507be)))) (q (q (q (w 0x15c206bc0310fc2 0xde416746218aa2 0xa1c31d802701ae 0xd401887e1003a) (w 0x9e28a85d6803b 0x13fa01ac68b0e01 0xe1406bc401168a 0x14ac1fb804a850f)) (q (w 0x133c5188a1b0dbe 0x14fc01887df0fca 0x1002025c7e90fd6 0x140450842cf8a1e) (w 0x18ee1f2836f09d2 0x100427f851314e5 0x124c55e4705870a 0x7424c87e30e3b))) (q (q (w 0x1f9a445c0310fc2 0x222c26d804b050e 0x128424f80310fc2 0x1fb400e84990fc6) (w 0x1c7400e404b8fe2 0xf8238ec0310fc2 0x5d4088848d0812 0x26da454c63b00ce)) (q (w 0x16642e78a71072e 0x1be436688a90fde 0x28c439187070c2e 0x1f9c26788a10e4e) (w 0x124c3ef87e5050e 0x12643f184a1093e 0x1f843f487f1003a 0x1c143f742878062))))))) (q (q (q (q (q (w 0x116c51242cf859e 0x1b3445487ef0b32 0x28c439186170df2 0xb3c3f384cf0e4e) (w 0x124c3ef87e5050e 0x12643f184a1093e 0x1fc401887e1003a 0x12c44584db0fd2)) (q (w 0x14ba025c7f10fda 0x2144914287840e 0x1234204841506da 0x1ddc0258795026a) (w 0xc43f084930946 0x743f884990fc6 0xe1c44989ce8097 0x123409c8933059f))) (q (q (w 0x1ddc24984131252 0x12c01887e10946 0x743f884990fc6 0x1c1620c8b1e8097) (w 0x106a1c4c38909f9 0x17bc53247f1885a 0x2dc335488b91b6 0x222a454c38508a2)) (q (w 0x1e5444b87570c7a 0xc4c1f2808100ce 0xe143f583fb0e6a 0xc4e3f180310fc2) (w 0x144c2b781f509f9 0x27b42a885f91682 0x1ddc02584930626 0xe1400e87e30936)))) (q (q (q (w 0x2862189c0310fc2 0x253a31ec0bb0166 0x58a4acca8f1532 0x1d5c53080c50356) (w 0x2043ca888b02ea 0x118c510488b80ce 0x10fc44b8a5692e3 0x22ac28185970baa)) (q (w 0x103406489710fde 0x222c1f2837906da 0x1ddc025849312b2 0xc43f0801d0936) (w 0x1c9c30b87070fce 0x1fac45083fb0e6a 0x13ac00f84e89117 0x11d429486e30ac2))) (q (q (w 0x178c2678541158e 0x1b7c3938a6b0fce 0x1c8c3668a310df2 0x1fac1fb868b0e02) (w 0x125c24a87df0fca 0x1b3c3f74541803a 0xdb418589710afe 0xea41bc80430902)) (q (w 0x541f183e50c1e 0x1e540ba888500ce 0x4dc09881110fba 0x1fa44ac888b013e) (w 0xfdc39a868d0a82 0x185c535866d07f6 0x1f943f587271462 0x125c02587af0fbe))))) (w 0x7424d8777092a 0x2a0c0310fc2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,11677712476),(17,109412682498185),(19,1121530463137759433),(24,11677712463),(26,13761721485134651785282),(29,136905372786864),(37,138550142812192),(46,61057026490673648194666635),(61,14564352200),(66,113810124980367),(68,136355885326525),(99,64383048328715367900954771),(107,8523413695980014977198),(114,127008761258150),(116,1094495119531548811),(137,9298253519816232853706),(149,2332724719933924086383570313297926),(166,981886983952629915),(167,3383607),(183,127008089751687),(192,1094503916161794222),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(226,14905419600110310195234),(227,95117554827398),(228,99515601338502),(232,194620672491619),(236,1324114368224616454),(239,1035946675645563080),(242,819750800968704134),(243,1035927981128999046),(255,76171477315286115515269330),(256,136905573990569),(260,9335110942878587396187),(261,1342130966025822218),(266,121510666248348),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(277,127558852616358),(300,277328793864097631546246447120),(317,11289668611578937106450),(318,11289920815357093109778),(323,13355924648406880313355),(324,139104396075225),(326,837769598330101906),(327,1089971177462849682),(328,1089973376486105234),(334,16617053857906804222971012032785301525),(354,1099011914909294775),(355,837771247530205330),(356,75264598474127207284015278),(357,9335174029561080512725),(359,14094557319),(379,136351858475181),(390,1139543212648186057),(393,1040451372367724576),(406,1139543212648243401),(428,517282369375258677201055587897399556145186),(436,14794739153262386675778),(440,3039326),(442,1121529912375042229),(443,1468216364308684806),(452,1044962121035858055),(469,2028466290842674116885172300431366),(472,1099011915513651410),(475,12175256455500821782538),(476,12175328513094859710474),(491,13892149319),(496,1135044011470176468),(512,127558852821199),(514,1522266157712302098),(515,1522279351851835410),(546,423371354281492506),(566,16711884953),(594,2515266406971510306941989988876316),(612,128657491878089),(616,194621209395299),(617,27808651491856696322809878),(619,15705358563),(620,16242229475),(621,16242262243),(627,133605159518355),(645,13282160193960348811304),(646,13282196226605859799080),(654,76473450488742895968469198),(657,9298276038364058403016),(672,594280738511595276420350935072),(675,626471110829865676385589772476),(678,14610325769466728251436),(679,13429788193594314162220),(698,194067560792096),(700,226503153811488),(709,136905372827879),(719,1094498968963268755),(722,13724918087124272185396),(723,13724936101522781667380),(724,13724936103172250435636),(759,1288059732078305294),(767,3539038),(768,14351864145614343323654),(769,120410415939723),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,3481969),(779,3514655),(780,3547451),(781,16617053857906804222948496783695994914),(784,139104396075184),(785,3186967),(788,3514649),(790,3318043),(791,3416349),(792,3514653),(793,3383583),(797,886441239347352598115571785826),(798,127007485812883),(799,14497210503),(800,14647165183078376472610),(801,14794739135668052885538),(802,14499591248083033849922),(803,3187043),(804,990912324880752787),(805,3186983),(808,1751932143837470730),(809,262473513392650549699564290058),(811,9335174029561080512712),(812,3186995),(815,3350835),(816,2892087),(818,1445724207111176252),(820,3547447),(821,127008090243279),(822,3416379),(824,1693419988129865753),(826,711649014735487006),(831,3547457),(832,423369154989801494),(833,2028448957264014187361744988487686),(834,3187015),(835,14647165200672710262850),(836,3219787),(837,14942313105852063088706),(838,15052993570294320398402),(839,3285329),(840,851282596369686674),(841,1058466323519676623),(842,3285353),(844,8966176068551625236614),(845,3481935),(846,3514703),(849,1035908187906162790),(850,3187027),(854,309517654286876930768894509116),(855,2842911),(857,86441664446133808216096785),(858,134156727894099),(859,1089951383434608754),(861,37783211930971210739318816),(863,3514721),(864,1080944184179867760),(866,702641815480746012),(869,3383655),(870,3449191),(874,12064621030353373036610),(875,1116972981198831736),(878,127008090243273),(879,3416427),(880,3481963),(882,139104530219221),(884,1085494518957547718),(885,2271899778577775247328590166507564),(887,1053922586415644778),(889,76473229078274415552708782),(890,139104060407989),(891,3383667),(892,3416435),(893,3449203),(898,1094495670428213395),(901,1697908742739918880),(902,14228775111),(904,810746350761476242),(905,1441184320109936669),(907,116006866083914),(908,2028461339082406254356239355281442),(910,129207314530398),(911,837771247731761298),(912,3473502),(913,3440734),(914,423370803921633306),(915,3506270),(916,20106703344301110340738612848971055138),(921,51681073496096),(938,684627416971264024),(954,109411771653769707727052827),(969,1085494517883805879),(984,14295441555),(986,819735405792378934),(988,837749804301860922),(990,927821796849270862),(992,981864992377716826),(994,11326598117525976858630),(996,1414162721943052317),(998,1950089428668399638),(1000,133605831188693),(1002,133605831123122),(1004,1135006073687965820),(1016,1089990971155439762),(1083,133605361385670),(1084,136355549659256),(1085,196819561537571),(1086,11843233051280771596310),(1087,113813010866315),(1088,833263249520951440),(1089,1117024659184681049),(1090,10551947470165694996502),(1091,86447346669393529881427990),(1092,113813010899089),(1094,157783677075488),(1095,3449209),(1096,207261968826400),(1097,113812742267015),(1098,1094503917638443206),(1099,1777817),(1100,3088671),(1101,13872496542763753201752),(1102,8486484160886587252763),(1103,73450324039747406601633880),(1104,3383390),(1105,3088695),(1106,1062978719844090062),(1107,544999332895195192),(1108,127008090218643),(1110,36574286196931022469922886),(1111,3383611),(1112,131951999713310),(1113,1139547611231617208),(1114,2028448957264014187371642338213922),(1115,3481959),(1116,1914086473058533414),(1117,517249969341432039186687935647780430217282),(1118,4464634545523806421080),(1119,1058466873409683663),(1120,116012369920151),(1121,708164270802527116120000036890),(1122,15503843530),(1123,9150666051479267770566),(1124,113813078196363),(1125,13892804747),(1126,990912328437940363),(1127,3547423),(1128,113812742217863),(1129,127008761307271),(1130,1080949679992578107),(1131,13892116495),(1132,13288808583),(1133,86441664500191847218667534),(1134,1288079525166702606),(1135,14631026783),(1136,1094477525801844870),(1137,1396182408629731366),(1138,1441220604195176496),(1139,9335174031210750632136),(1140,68725584363552),(1141,139104596893867),(1142,2629947),(1143,4611951761595084128287),(1144,139104396075240),(1145,136904768422041),(1146,1139547611231568050),(1147,1121530463808848073),(1148,7416311780993062305928),(1149,3468402265405652336672),(1150,932356186828841099),(1151,3383643),(1152,1058466873409249419),(1153,2842939),(1154,309513421755047010233657466894),(1155,707150362641645626),(1156,1134987379708313724),(1157,4464634531777025081376),(1158,2629943),(1159,2547999),(1160,1950127361886519325),(1161,3416445),(1162,136905573728409),(1163,14315123807345938333762),(1164,129206509420683),(1165,1139547611231699122),(1166,1094504467595583658),(1167,3416411),(1168,15503843470),(1169,13893181582),(1170,1139547611231748312),(1171,7637843854910693818512),(1172,990912328639307915),(1173,138548934582331),(1174,51681073430560),(1175,1139547609687875765),(1176,13208413754460270542886),(1177,95667310641286),(1178,126454441230431),(1179,8633787858466026315806),(1180,8929278060856559296542),(1181,8929278060856559296607),(1182,711649014735487071),(1183,1067455377946534026),(1184,16174620839),(1185,423355959239426062),(1186,132505715417264),(1187,37782916841616125345742908),(1188,309521584070648513799190675530),(1189,16174678121),(1190,16174678125),(1191,13892698247),(1192,4612208486565724749856),(1193,3039543),(1194,7969898772231695442056),(1195,15200662114420902264888),(1196,1058459723563679889),(1197,113809588076679),(1198,34758794281953104350126106),(1199,16616688732438838669006218255830958086),(1200,2028404384168011861222355525255174),(1201,13872496542212319518776),(1202,175925887434777),(1203,9298275992726473170974),(1204,16174129257),(1205,1117021357562339383),(1206,13651153631026661179442),(1207,136349642858551),(1209,118761349890119),(1210,129207784136843),(1211,129207314800782),(1212,129207784038539),(1213,113259362263118),(1214,1441218404903419936),(1215,131955220398097),(1216,1139543212648317098),(1217,13825720415),(1218,129206240657503),(1219,7505387898412236316570225952514146),(1220,792358097817846380900806754336),(1221,1139544862318485724),(1222,86871619919896),(1223,131951998779409),(1224,100066162106422),(1225,13651108582383788974135),(1226,139103053766856),(1227,1139531116342493384),(1228,13893189833),(1229,1117027414004408500),(1231,11678236767),(1232,139102986403957),(1233,990912328639144083),(1235,128653464518751),(1236,11585073225236054728730),(1237,139104597278829),(1238,127007486189710),(1239,1950091627960090666),(1240,132506990731465),(1241,16175136817),(1242,1139545411738575036),(1244,9298086821201158496334),(1245,1058466323049865370),(1246,14020088508102268911676),(1247,127007821783182),(1248,118761148981398),(1249,133605361270938),(1250,14094229639),(1251,14832836808),(1252,14094508182),(1253,8486448143091195101318),(1254,1117025214578606280),(1255,115462613680263),(1256,986407629500252314),(1257,14832787656),(1258,9298280542513307254996),(1259,14020088508101262016561),(1260,833265998635532440),(1261,9187577558973267247304),(1262,1914089222441615402),(1263,115462614106247),(1264,1139544862318100653),(1265,139104060407869),(1266,139104060383445),(1267,15089945614031377539106),(1268,13208413748962376736809),(1269,133605361385622),(1270,128658364383439),(1271,1094498968963555482),(1272,129207314800838),(1274,128657491878086),(1275,4612231017210527285304),(1276,51683221241888),(1277,423388948615282714),(1278,3948026620722459328591),(1279,68725584314442),(1280,1053963273782313166),(1281,2515308503280075497729613917339700),(1282,7505387856700126030729720984199195),(1283,9003002016999626956948),(1285,13356005721448725102666),(1286,113650834045416353091026969),(1287,856686849419560108616812060701),(1288,138554640253160),(1289,2842718),(1290,86441664356061815668711446),(1291,950372784697573514),(1292,127007687565462),(1294,13208413754460270772294),(1295,13893189767),(1297,14497235079),(1299,1121523315976634537),(1300,5903665248452677296264),(1301,9003105603640689836179),(1302,16443400392),(1303,3468397745861227175958),(1304,3407966),(1305,563001636373659677),(1306,1121523315976364201),(1307,1441220604195176480),(1308,9335115453625107456091),(1310,3121246),(1311,563013732344250460),(1312,1040455772629418119),(1313,118760544657561),(1314,1855551773738893372),(1315,1121530463808970968),(1316,123617277192007761833295906),(1317,1139547611231781084),(1318,129206508961931),(1319,76473524199155797715034265),(1321,1711502556964552764),(1322,104575551798932479471476767),(1324,986404330763829403),(1325,9298276039463033012434),(1326,544992735825428536),(1327,13893156879),(1329,118761349963929),(1331,1121530461929537689),(1332,1094504467595583690),(1333,3514715),(1334,986403780672577675),(1335,1612416766616289350),(1336,111838108835827811588194388),(1338,13892698187),(1340,136904701657289),(1341,51680804995104),(1342,75264524642054433703157792),(1343,123616539322239865447612450),(1344,423355959239458838),(1345,63475173277808086433841299),(1346,98967724851368),(1347,134156727500883),(1348,145657470096019569166547312004427082432546),(1349,1135044011470176487),(1350,1139547610761879752),(1352,129757942759536),(1353,1139544862049927341),(1354,1135039612953764041),(1355,563013731404709948),(1356,932340790176391311),(1357,129208120205519),(1358,14020610960294868123708),(1359,15680155844453767626766),(1360,114852565067372739238002739),(1361,127008090169494),(1362,1139531666299707580),(1363,1094495670428696750),(1364,11806479223655571611689),(1365,9298240006267967594703),(1366,14497136663),(1367,1666466560019808338),(1368,2271899778577775247328590166507581),(1369,2271889873848535090615370251567138),(1371,563001634427633696),(1373,522480785271013458),(1375,1089990971088298185),(1376,20771479616325677961960456857401491490),(1377,1139547611097555175),(1378,118761484599503),(1380,1139544862251368668),(1381,9335174029561348980936),(1383,14496743507),(1384,136903694680181),(1385,1139545411738632373),(1386,9335169527061367455956),(1387,115458788417671),(1388,86441664338047417159204889),(1389,7383693401798483610300883088785451),(1390,132506721919145),(1391,282280555201983913344918634514),(1393,1089990971088339142),(1394,104576031423286146071412815),(1395,623995835435588178280642674888),(1396,139103053611165),(1397,1139540461520126109),(1398,1666456664415027250),(1399,931043344219167655751412547668),(1400,1121529913046376658),(1401,1089998118048170185),(1402,132506655146185),(1403,1094507216374653129),(1404,134156727894229),(1405,120410416398475),(1406,132506990485703),(1407,133605831155925),(1408,114852565094394337404878905),(1409,1135039612953878729),(1411,14496194583),(1412,120960977158219),(1415,8560329705972183711912),(1416,121510733349021),(1417,986399382491603098),(1418,76171514204273961841918163),(1419,2040025),(1420,136904701452438),(1421,136905573728345),(1422,136905372803284),(1424,1121523315976511686),(1425,136905506963669),(1426,76171514217785310546993368),(1427,76171514204273961841959128),(1428,9298280542513911234761),(1429,1035949424827285704),(1430,1139540462862180509),(1431,1441220604195110944),(1432,9335174029561348972744),(1433,1139539913106366621),(1434,1121523865061089449),(1435,9335174030111171870889),(1436,65288783422205408773849233),(1437,9335137998015014060238),(1438,1058470171139195019),(1439,129207784562827),(1443,14020088512500852293692),(1444,819750800968704143),(1445,2434178864865468816033824912195636),(1446,86445833946300895611043872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d429b83bf042d 0x8262a882091472 0x23c5038131017d 0x1034064859704da) (w 0x230c2c085870012 0x11dc23a809307c6 0x14a41b683fd0752 0x15b4322853d0d3e)) (q (w 0xe1c2748501072e 0x1b344fa836f06f2 0x1c8c30b86df0df2 0x1fa426787271462) (w 0x13642a0855f0412 0x1f7c3f283130fce 0x1ddc3f68495092e 0x124c02587e30936))) (q (q (w 0x23e01887e1003a 0x23e04784c50039 0x32627b83a1118d 0x4c628b82f30bbd) (w 0xe1438e84db01ad 0x35e01887e1011e 0x1e521bdc37b1641 0x44446181750282)) (q (w 0x1584548447580ce 0x14f41b784e90a02 0x1b3423a852907ca 0x28c439186170dbe) (w 0xea43f484cf0e4e 0x124c244848d117e 0x23c01887e1003a 0x11d63f680d70fce)))) (q (q (q (w 0x261a23bc3bb0de5 0x28c436f86f914b2 0x124c23b87e9099e 0x1f84047804b003a) (w 0x35c3f384d90062 0x2722047c4750fda 0x35e0c08379169a 0x1fac10485891315)) (q (w 0x105c4ac873507f6 0x1c9c30b849301ae 0x23c00e80310fc2 0xdb206bc7e30096) (w 0x135c37281818992 0x23c01887e10626 0xd7a06bc0d70096 0x223c33b85d50ace))) (q (q (w 0x24ca104c7231142 0xe1450c863d1126 0x5cc44c86708627 0x34c44f87950fb6) (w 0xde4499845301e6 0x165423885970172 0xc4c26b86e50b1e 0x1fbc08888970eae)) (q (w 0x2c5c494848d117e 0x124c553841308aa 0x35c025808f003a 0xf92018c0310fc2) (w 0x131c018404b86fa 0x225c521401d803a 0x23e1de89328063 0x35e27489690a51))))) (q (q (q (q (w 0x1122189c5991215 0x255a1bec379082e 0x240c18444759142 0x13262bb8b2888ef) (w 0x150620983790891 0x15b42b0c5ed0bad 0x16e42ed45898a32 0x1a7e30c83088bdb)) (q (w 0x1702367c6690581 0x168456045c1886e 0xfcc34645a18b46 0x1bce08d847c8dc7) (w 0x6ea38ec4d5118d 0x1fda015c02b016e 0xfec39b473587de 0x1ebe1f687f68eef))) (q (q (w 0x89c1e884270539 0x89e0ab815503da 0x124214ec3ed1001 0x109e20a845307ba) (w 0x1d623eec2e71009 0x1cd439b47e581ce 0x201422f87e48e6b 0x1f9e19385ea8fcb)) (q (w 0x273c1c3848707cd 0x1fae3d788008fd3 0x1fe2332c665165d 0x484307488b8776) (w 0xcac1ad4899823a 0xa7c2f4489f85c6 0x1832455c32b06b6 0x1ed2461c11f0246)))) (q (q (q (w 0x13f2481c00d0016 0x20c3bb490b8482 0x10b451547778fb6 0x255e4fa8435086e) (w 0x11c407184171431 0x1c481447192ae 0x256626a8afe9207 0x12224b4c3510f2d)) (q (w 0xc4a4b8c48f0176 0x2341f2499d863e 0xd601a8aee934b 0x8a4dbc8cb0f69) (w 0x8e04a809903fa 0xdb20f3c1f903cd 0x23842cf49f38742 0x16bc2c8459f8f6a))) (q (q (w 0x2cc4db49f58506 0x45c25f8174936f 0x4440cd895c9413 0xb3e167893c9437) (w 0xef450d87710272 0x2c5c3d582e1090e 0x237c4c18897131a 0x268c1674a1b8976)) (q (w 0x12141de8a1b0f32 0x12ec46f8983090e 0x1c3c06987cc859f 0x165c49e8671139e) (w 0x16542c7826d0172 0x139426b82cf0f52 0xb8424383bd130a 0x225c4c68b170f56)))))) (q (q (q (q (q (w 0xb3e25d88df1306 0x18f41c288931279 0x121c16787a31432 0x12ec46f8983077a) (w 0x1f364628982859f 0x22b2449c0b31279 0x1eac26789670986 0x22b624488de8987)) (q (w 0x268e4c18889133d 0x267a50dc49111bd 0xe1c4684a218106 0x1940d6802291a3) (w 0x148c2fb89cd0476 0x4e42268b17086e 0xe1420a84850166 0xde41b687b1130a))) (q (q (w 0xef4468893d07ca 0x8e4c188df1346 0x2442032c9950919 0x18ec2ed86d105aa) (w 0x1dc40cd81ad8a46 0x123458884350872 0x27bc49d87b1131a 0x24d44c284d706da)) (q (w 0x8c03287ad070a 0x24f420a83e506f2 0x260c4d183bd11a2 0x7342e1402391be) (w 0x13f426d81e50b26 0x1c1c338419b89ee 0x261454a89d08c77 0xf7422984490166)))) (q (q (q (w 0x234449e84150046 0x260c46f89a3077a 0x8642f883148ce3 0xe84132856d06a6) (w 0x19c4032848d128a 0x114c05980b501e2 0x8c1ee80830892 0x2614468893d082a)) (q (w 0x260c46f89a3077a 0x8662ca87a88047 0x17c64c18a2107c9 0x19c607880f71279) (w 0x17c64c183790be1 0x1b4636f86f9130d 0x24f2488c6711321 0xb3c488498791a2))) (q (q (w 0x237c1de844908a6 0xd344cf49119306 0x2cc22682cf1322 0x12344888387127a) (w 0x17c41b689950812 0x260c46f89a3077a 0x2c5c26187a88be3 0x2cc05c844d0b2a)) (q (w 0xcc43b844c3882a 0x12342498b11128e 0x105426189ef1276 0x24d426b893d06da) (w 0xdbc1c2838706f2 0x260c46f83bd0752 0x1e9c2f887ad0a7e 0x268c4c289a70046))))) (q (q (q (q (w 0x1eac4a48218928f 0x114c22a8b17016a 0x296a10cc4150892 0x25243d4841313de) (w 0x25263d687ab08be 0x139426b8219130d 0x260c46f83bd0752 0x1e9c4d18985134e)) (q (w 0x251c2f887ad0046 0x11c41d0819a8433 0x2d406484db12ae 0x22a42298b170ce2) (w 0xf9449e8083082a 0x66e46f898311a2 0x251c0cd82191269 0x26141de80230be2))) (q (q (w 0x8e46f89831346 0x2c5c0cdca950a45 0x1cbc1fd87a70892 0x22b210cc4e50046) (w 0x260c10c8379138e 0x1134059849088e3 0xe1c46f893d08e2 0x175a238c9830432)) (q (w 0x232c50d45f1964a 0x2522238c4711306 0x6b427287a713b6 0x1f4421c87711276) (w 0x1eb42428b11086a 0xea427284d7134e 0x1ec44c6819f07ba 0xef449e837906da)))) (q (q (q (w 0x8641c388df08e2 0x6b6011872f1306 0x11343d38b170a45 0x6b424680b30986) (w 0xdbc27284d7134e 0x11c41de893d06f2 0x260c10c838711be 0x86613a8582835b)) (q (w 0xf764ea8ae713b5 0x237c0d684090e19 0x66c31f44719306 0xf7c1de83e1127a) (w 0x1394238898311be 0x237c0d68409082a 0x6b62cb85dc8337 0x8c397819b131d))) (q (q (w 0xe1c59f893c8337 0x104c26c89f11306 0x237c4c18471882a 0x2cc4e3844c8987) (w 0x27c41bc88cb127a 0x130c45f89df0922 0x237c4c1819b130a 0xde44cb419b89ca)) (q (w 0x260c4c2847113e2 0xf7c4c1447191be 0x148e32086968987 0xb542c089530581) (w 0x1a5e2eb85df0b2e 0xde449e89951199 0x66c4c184c3070e 0x1eaa261c8df082a))))))) (q (q (q (q (q (q (w 0x18fc22a8467141a 0x19e438483fb0f4e 0x23644c6819f0da2 0x120c1b6893d06f2) (w 0x24ec26183bd090e 0x105420984090f52 0x237c011872f1306 0x13940cd8471134e)) (q (w 0xe1c449844c833f 0x12242468911059e 0xb3e46f89831252 0x90c1fd89450f4d) (w 0x26541bc844907ca 0x267c1a68991059e 0x237c4c1819b033e 0x249a0cdc0230e5e))) (q (q (w 0xe841f284fd0492 0x19c44c882cf132a 0x8c50c866b15f6 0x260c0cd87a3070a) (w 0x2bd4064402391be 0x261426d8b1706da 0x260c0cd87a3070a 0x67e46f84090826)) (q (w 0x66c3d18983118a 0x23143d142498046 0x392167c9830336 0xef426d836d0056) (w 0x92422882cf130a 0x237c01184130812 0x260c0cd87a3070a 0x112401584508047)))) (q (q (q (w 0x1c3c17086ce8493 0x34c33885cf1322 0x28643d58967131a 0x11540cf8b17112e) (w 0x13fc28081d30492 0xe143d484db09ee 0x2614011819b0f46 0x8e4c188df077a)) (q (w 0x164c0a785970c75 0x24f40e980b50582 0xb841d0802509fa 0x10d44c8836d07ca) (w 0x34c33887ab131a 0x244458b8897091a 0x8c20988771432 0x1e8c1c288df077a))) (q (q (w 0x1e8c3e689830336 0x9742b840238336 0x8e25d80228337 0xa320cfc0b5037d) (w 0x16542c782cf8552 0x120e2a285e688e3 0x1652243c9cb08a5 0xaa42ca44c38826)) (q (w 0x165231dc4130b1e 0x19c6209863b051a 0x792367c3510045 0x1b4627b84ff03f2) (w 0x1c2625b86cf0fc5 0xe1c4e7842d08a1 0x11344e489d08e1f 0x14ec49f85348f9b))))) (q (q (q (q (w 0x22b61d084fc9127 0x233625c86cf0fc1 0x13fa46fc0ef0ea9 0x2140114911870a) (w 0x249e0c18022810b 0x109a042c0851199 0x233438480850282 0x342042c9270046)) (q (w 0x11ac531810b0812 0xb6c16e87550dae 0x6744ae40d185aa 0x72433886b701a2) (w 0x1ed43dc86c50382 0x3443f487e081a3 0xd2c1a784b90d9e 0x6140a181350222))) (q (q (w 0x34601180850e12 0x24ca213c36f09dd 0xdb2301c0f30c06 0x180c3f0475586fe) (w 0x1c24367802301a2 0x612068c0850972 0x214068814101de 0x1b42042c7090046)) (q (w 0x5ec01140d1870a 0x12c42fb417b810a 0x2140be80228973 0xd8436a83768c07) (w 0x1c2637c85848dab 0x23a3f4c2750579 0x1f8c3e683e3082a 0x1b3c30184b7129e)))) (q (q (q (w 0x11041f2408f82f6 0xd9c26e896082f7 0x180e1c284fc8883 0x1b3e1d0839d08a1) (w 0x2742047c08f1199 0x1f8e229844d06fe 0x23a466c6f90b0d 0x8e042802302fe)) (q (w 0x21609a84ab091d 0xc12047c50f09f1 0x175a0bfc26f0646 0x3040aa432394de) (w 0x133c2c140c18232 0x249e28c856c8233 0xc3c29b85550e21 0x176c100871f054a))) (q (q (w 0x1c7c4f985d89267 0x2f458b8932926b 0x24ce2d585910b1e 0x72c0fd85730ab9) (w 0xdb41d085d905ea 0xc3c4fa853708da 0x163c05e8933126a 0x1e720e5caff0b22)) (q (w 0x4543c4430f87da 0x14da49ac8150f4e 0xc3c3d3493b8aa6 0x24f6011801c861f) (w 0x176c38f893f8692 0x16442c780bd0396 0xc7c4d785fe8397 0x2c00386b6928f)))))) (q (q (q (q (q (w 0x2c00387b89293 0xfb44054957801a 0x1c005867492bb 0xfc43974983801a) (w 0x1c2e38585d287e3 0x16fa4c2c4d509f1 0x2a4c2f94987936a 0x1ce41f7880a931b)) (q (w 0x66e2ab819a931f 0x264610685550a6d 0x25fa2dec9870b79 0xfec396497f87de) (w 0xfec39c49878f12 0xfb4422499f902a 0x1d824d3c82f1347 0x1dea4d7c84908be))) (q (q (w 0x15442b749b58936 0x274620b84869397 0x12424efc3ed0e8d 0x2a7c35843c5878a) (w 0x1cfa248c47b06de 0xfb43af46b187de 0x28361f7874a93e7 0xfbc4174a1b9076)) (q (w 0x26e64dc88389443 0x1ff2512c5ab0be9 0xfec3954a2b899e 0x28ee2cb8a869473) (w 0x1cf2521ca210e7d 0x17d239ec97f13be 0x288c07c45598ab2 0x1dc33a497f889a)))) (q (q (q (w 0x83449d407d80fa 0xa6c1e6871893bf 0x179c2f2822503da 0x4f4247429b8ad2) (w 0x1e403f86748e33 0x994133898280ff 0x295e01c810894a3 0x262a342c6850c11)) (q (w 0x15ba52cc55115a6 0x1640a5456f8a1e 0x16e419b85f494c3 0x8941e4861a866f) (w 0xd7c1ad84eb0a52 0x117433f88b70dc2 0x6744fc85ff0e42 0x24e416a82f10ea2))) (q (q (w 0x1e6c3c889f50bb6 0x1e9401182930f42 0x186e37d85868527 0x135c2eb85010525) (w 0x107421a8a470f46 0x54c24984730962 0x2654574879f0ee2 0x24bc2dc85730a32)) (q (w 0xa4e19b85510a7a 0x1d440d085750995 0x176422a846d05aa 0x124c2dc80230bae) (w 0xcdc149824d0ad6 0x146c56e4293925e 0xdc61b88582866f 0x2c5c2b5cadd0bbd))))) (q (q (q (q (w 0xa4c4c185758a36 0x9d449c83708527 0xbb427c87970f46 0x2cdc2ef84db03ee) (w 0x16ac3d485970a36 0x80401182930f32 0xbb62dc85d683ef 0xf44061839515bd)) (q (w 0x55c0aa84cb04ea 0x1afc18386f30182 0x19f445788ff0c5e 0x46c1ad86770cf2) (w 0x2ba43cf8771063a 0x6842fb8493132a 0xba43a887970046 0x1e6c16a82ab05e2))) (q (q (w 0x30628c85b90f42 0x176a061c5510be9 0x260c2dc82ed0182 0x2c5c149879903ee) (w 0x7de1d7879e8183 0xe32149c3af08fd 0xbb620d8ae3000a 0xb1626a82c50395)) (q (w 0x22521b8c4990f3d 0x224a317c3a10736 0x7740ed828d0012 0x24be28b84f883bb) (w 0x29963b8831702cd 0x260c28981dd09f1 0x14ec08982330d32 0xf0a0eec4d514d2)))) (q (q (q (w 0x2f405c80b50fc6 0x19d234cc05b070a 0x16c34c8a698716 0x29be20b86748d33) (w 0xe0c45284190ce9 0x1a642ca87d506da 0xe1426a853300b6 0x10641e086748707)) (q (w 0x2e405a87e28d33 0x1f541e0840f14d2 0x1f8e26a837f06da 0x17942f3849d14c9) (w 0x165c21e88a10e2a 0x102c372858f0f5a 0xf0c25e804f00b2 0xdb43e887e30f3e))) (q (q (w 0xe0c29b853d06fe 0xe0e1c2879d09aa 0x1b942c785b503b9 0x77626a87d50816) (w 0xdb221ec3ed0f4d 0x7761c1838b03ba 0x7721c1c09707e1 0x9fc0e541dd86fe)) (q (w 0x23ac48e43f18b22 0x9fc51a89830aaa 0x13542d589330b22 0x23ae288836c8fc7) (w 0x16443ea85b30226 0x844368898304fe 0x7e4001805b0426 0x77444a84d509fe)))))))) (q (q (q (q (q (q (q (w 0x2f40f186748227 0x27d42c78591042e 0x78c10b42118b5e 0x164405e82830cea) (w 0x78c537427f8b1e 0x16d42d98a5b0f2a 0x13fc0e7821104fe 0x44e08981dd09aa)) (q (w 0x44c4c1820d0f29 0x225426a84ff03f2 0x1c0c2d3411383ba 0x15a41268382841b) (w 0x1e7425e88a10de2 0x25e41df804f0f3e 0x1e540f186750d32 0x260c1d285b30b1e))) (q (q (w 0x15442aa87a70a4a 0x13fc0fc85010fc6 0x14f429d81dd112a 0x84626a81130a6e) (w 0x73c0f083490519 0xdac2e185910f2a 0x225427f81f90a4a 0x8442ae81cf03ba)) (q (w 0x84626a81130a6e 0x84428a8b2306d9 0x84626a81dd112a 0x23ac4c185b515f1) (w 0x13fc0fc82111276 0x135408981dd112a 0x260c14287d48423 0x13fc0fc893b11d6)))) (q (q (q (w 0x135408981dd112a 0x16b438e427f8422 0x14541b6428386d6 0x15541418a5b0707) (w 0x2f4142858f1306 0x77444a84ff03f2 0x84426a81130a6e 0x15542e1421184fe)) (q (w 0x16cc2ae42839306 0xdb428a8283039e 0x9fc10885910faa 0x13fc0fc81130a6e) (w 0x44e26a81dd112a 0x17f20eec2d108a1 0x29ea108cae90682 0x1c8213fc1a105b6))) (q (q (w 0x1d42141c4cf1172 0x2f4148428588be 0x77a148c2a90b1a 0x1da2168c449073a) (w 0x148c1dc43a587da 0x2d416682ce8bfb 0x2bfc205844d0b1e 0x44c3d442cd8faa)) (q (w 0x1a6628d8572859f 0x177a0c4c18915b1 0x1cba38ec449073a 0x43a3cac1970346) (w 0x20c54c47e38196 0x1fe040807e912b 0x1c4245cc4bf14a9 0x12f45074711801a))))) (q (q (q (q (w 0x27d62328a4e9277 0x236a260c4c10d65 0x12ec39346b3897e 0x11060dc844091b7) (w 0x2b7a38ec4670e39 0x138c5a54a0f86ca 0x293e2708ac0946b 0x1ca22d0c4e10b41)) (q (w 0x12b44fa472989be 0x29562338abe93eb 0x24b24fec4bd13f9 0x187c0394a65863a) (w 0x170c2c8461f8c0e 0x9456b4a698faa 0x29ce131857294df 0x13aa53bc3bb1111))) (q (q (w 0x13d40f34a87899e 0xfbc3a64a8f805e 0x1142549c83d1523 0x3942924a95871a) (w 0x16c10b452589f2 0x19d210bc5370a6a 0x14da54cc08b010e 0xebc2974a9f8aba)) (q (w 0x287e1dd8a1e954f 0x278255ac4310899 0x7022dec5570b7a 0x2ae6003800b001a) (w 0x19ca55ec00d0375 0x10e41ee46738c86 0x2afe28185d087bb 0x288a560c4130b1d)))) (q (q (q (w 0xf045364ac78826 0x294e52985da94db 0x114c566c39b138d 0x1be42c14ad3889a) (w 0x28f651e8b4695af 0x1c5423e8a3b0bd1 0x28ee39388a114d6 0x1e9256cc5130ae5)) (q (w 0xafa089c7a90226 0x16c4e14add84ea 0xd443ab405780ae 0x237e07988de8eaf) (w 0x3400580070ddd 0x3400381bc95bf 0x2c00387bc95c3 0x4543c04ae7801a))) (q (q (w 0x2be62878b0e95df 0x2bba57dc5ab0bb1 0x117c4fc4aef824a 0x18a57fc0230eb6) (w 0x2c160b48163009a 0x2c2e08d81250ee1 0x1a8a586c00b001d 0x2c7e005800d000e)) (q (w 0x1f324a4c00d1291 0xe8443b4b218826 0xef41684b23873a 0x164c27880b5037e) (w 0x10e43e88ac710ee 0x270c591836d138e 0x2c8e209848d1642 0xd6a0c4c1150311)))))) (q (q (q (q (q (w 0x3e2592c2db031e 0x2400182f105d2 0x2c6e2cb8b1a9683 0x29ea135c1fb04d5) (w 0xbcc5734a7b85ba 0x11dc23f4b4385e2 0x2d1633f896488ef 0x25925a5c49f0d15)) (q (w 0xcac5244b4d85ce 0x2d3e4f387029493 0x2d46250849f0d19 0x2d3e14f8b4f0b49) (w 0x2d2a5a9c3c10a75 0x78c5204b4b8942 0x2d5600d81d89483 0x25da5abc0a504f9))) (q (q (w 0x192c0ec4b5980ce 0x279c3714b5b8c12 0x2d76370852a8dc7 0xaa5afc3bb12e1) (w 0x107c203402b877a 0x2d8e090860096c3 0x24ba2ecc50f0bb1 0x19042a6492f83b6)) (q (w 0x14fc5ae87208a9b 0x1a7e34f85fe8c83 0x2d9625d81970e65 0x162a4a3c023128d) (w 0x14442b94b678a7a 0x2dae09c89ba96d3 0x19fc5b6c0230bfd 0x18025b8c35d16df)))) (q (q (q (w 0x80c1254b7381ba 0x1a0a5bbc1d316eb 0x10ac0508015072a 0x132c2f483d1007e) (w 0x55c0aa817502e6 0x18c430b86bf0e2a 0x128c183866f115e 0xfe25d8327022a)) (q (w 0x2dd2050c5131395 0x8c399415580ce 0x52e465814a82af 0x18221e8c4230b51) (w 0x8c518442b8c96 0xc1c5bcc66d0b53 0xa9c15485f696f7 0x2df628c85728553))) (q (q (w 0x26a25bfc5ab0bed 0x15c25c0c677115e 0x158628c89450ac2 0x2cf61dd8b3d1125) (w 0x13ac27783930a19 0x13be4a2836c8727 0x1824286c11d16c5 0x2dce06d8b7296c7)) (q (w 0x161a5c1c4d109d5 0x7441e8c58307a2 0x182430886470e06 0x2e1e26a8932970b) (w 0x7140e8859d0b05 0x26542fb4b898d8e 0x2e3605e828c9717 0x8325c7c5b10bed))))) (q (q (q (q (w 0x13ba106c611084a 0xebc45c44ef886a 0x2e4e13185709723 0x118632286ab08c1) (w 0x2a72322cb1d0ae5 0x262355c6791226 0x9344964b9580c2 0xabc15585f4925b)) (q (w 0x2dfc1d08ae88beb 0x23c21d0c8b315f6 0x10942d34b978a26 0x153a2d3c5d10baa) (w 0x93431043cb8796 0x15662dc85589733 0xe4a575c9b115d5 0xb743bc4b9b8db6))) (q (q (w 0x9f63e2827c973b 0x1f1643a84991091 0x4be303862b025d 0x181e481851b1001) (w 0x9f60db80a904f9 0xb64315c25306bd 0xcce33983329207 0x12642f44673852e)) (q (w 0x2e861338698973f 0x18225d1c2630075 0x1c40974ba585ae 0x147c2ef412f80de) (w 0x145c27e451f86da 0x132c24c8a20974f 0x2a5e24c8a969443 0x2ea643783ed1079)))) (q (q (q (w 0x1d621d2c3a50ebd 0x2b823eec96f0fba 0xbc42ed4ae18016 0x99c3884bab8b72) (w 0xb7439b4bad84ca 0x126439f4baf8e96 0xdc43d64bb18e9a 0x2ece30086e686e3)) (q (w 0xd9440f89fd1049 0x2ede1368444976b 0x1eac3cb82dd0e65 0x2ee628785de8e67) (w 0x2ac2504c6171411 0x17962f285e9079e 0x11fa558c2651729 0x125c518891f0792))) (q (q (w 0x2eee0308164972b 0x2ef602f80790129 0x24b25dfc0370129 0x14c04a492d862e) (w 0x2f0e5248b509783 0x2c36003800d1619 0x2eea5e2c1250fe5 0x3340b04bbb8682)) (q (w 0x4e43de4bc78952 0xbac59c4bc9827a 0x38631280e085d7 0x18962aa83411449) (w 0x28d259cc3eb16a1 0x99c56c4bcb872e 0x111613a844495b3 0x1cb60ce81a30e59))))))) (q (q (q (q (q (q (w 0x11f25e6c3ed1029 0x176a095c47f0256 0x18325e7c2f10b5e 0x14fc41b4bd18086) (w 0x2e743c64bd3906a 0x1fdc16e883a973b 0x228438a8a9c97ab 0x2f5e5e6880a953b)) (q (w 0x2f661a0833f12ad 0x1b025edc4ab0bf1 0x2f760058007001a 0x29925efc19d0efd) (w 0x209c45a4a65833a 0x5825f0c7cb10a2 0x147a11cc3450472 0x126c49d451f8596))) (q (q (w 0x48c1da84809277 0x8b61168ae097c7 0x24ee409893b0ef5 0x204440a8abf1031) (w 0x206c35987ac957f 0x2f9e22a844e97cb 0x1da25f4c18d1429 0x6843a84beb8342)) (q (w 0x1c3e04bed832e 0x20ea5f7c00d0016 0xfb45f8c75f08be 0x117c40c4bf39106) (w 0x1d2c22f872a97eb 0x2fc62658bf107de 0x21d25fbc2e90bd9 0x1d6a5fcc76f08be)))) (q (q (q (w 0x12645494bf597ea 0x12645fc4a938996 0x132a549ca9317e2 0x2f4c2f54bf397e6) (w 0x1c4448d4bd3907a 0xd6214803497f7 0x28825fec551042d 0x2a4c5d8884b135e)) (q (w 0x2f944254a2197e2 0x206c092884a9527 0xe1406484509763 0xefe1df88fc97cb) (w 0x19ac579802b1189 0x14941c280c9118e 0x2c0038abc8057 0x14964da880c8193))) (q (q (w 0x16fe4cd8ab50b7d 0x1c1c1f983f70069 0x140c45089f9117a 0x28544428780806b) (w 0x266e29f8a3e918f 0x20624dac1bd0a75 0x8f42ae4ab595fe 0x15760468a98847b)) (q (w 0x2f6246fc0e711bd 0x12ec5f44a99867a 0x12fe25f8be28977 0x1baa2dec1cf0b79) (w 0x13842a646eb89c2 0xfe0c6803e8a9b 0xa4a4afc1b712bd 0x9943224293897a))))) (q (q (q (q (w 0x12de25b8a96957b 0x26ca095c4bd0255 0x8ec54f44bd8a1e 0x156e2ad8570952f) (w 0x1b56275801f0da9 0xaa14dca4f0535 0x10044888be503f2 0x7e620984888057)) (q (w 0x2b3a36ec6dd06d9 0x2bbc3cf4acf88aa 0x6f454f4bd99616 0x2f960d0875a97c7) (w 0x20543b4831f1699 0xd3400e4be990de 0x1f1c4128a4e97e3 0x293603c8a4c97ff))) (q (q (w 0x41e06281ab020d 0x2eec0b1833f0019 0x31401b803915d2 0x300e22a844c9803) (w 0x1d445fa8885135d 0x2d4a602c0d301da 0x102c2c942138426 0x6740cb877096a7)) (q (w 0x30260cb879c980f 0x1e8a605c4ab0919 0x65c33a4c0d832e 0x304601c8094981f) (w 0x2f42609c06907f9 0x275a5e8c1c5002a 0x1c5455b831f0932 0x29d426949d79142)))) (q (q (q (w 0x3056255878c89a7 0x29ac4fc8acf08f9 0x2b3e54080d30e4e 0x2a5260bc34d0fdd) (w 0x2a5620d836b085a 0x30660db81b90b0d 0x301243fc05b10fd 0x2a542434c0581ea)) (q (w 0x18ae172862a952b 0x2ff44c0822f0b79 0x6fc4c08a688b7b 0x7260e081bd0392) (w 0x262645086771311 0x300a5fecafd07bd 0x962601c45f180a 0xd4400e4c0585ca))) (q (q (w 0x2c160d78b049837 0x16521a1c2ab0685 0x1caa05dc0b90176 0x1b1260ec1a30342) (w 0x1f4425746c5833a 0x308604183e4983f 0x273a611c0f11641 0x1c3e002870f0836)) (q (w 0xf7a2d8c5b116a5 0xe321efc3791192 0x70448848c9873a 0x9261c288a90492) (w 0x22a650083c10911 0x2504120802103c9 0x14442b984fd074e 0xe9e1ee89da8043)))))) (q (q (q (q (q (w 0x2ffa1eec63f01f1 0x3bc2734b538a7e 0x7040e38be289cf 0x2f8e3aa8876838f) (w 0x176c10089d90b21 0x20f4149884a93b3 0x8c3994bff90d2 0xa401284508e67)) (q (w 0x1e744fe87a48053 0x49423e4c258f3e 0x22143578c278046 0x19f435f8a208d5f) (w 0x1aaa33ec023165e 0x1f7433e835b049a 0xa41c6467d863e 0x288618f87328d57))) (q (q (w 0x1e7a614c1970879 0x65c3d24c2b832e 0x30a66148c08985b 0x2062617c3ed10dd) (w 0x63c3a74c319516 0x46c19384769867 0xbfc4de44778046 0x29ac38a852d0526)) (q (w 0x1c8439388a10dc2 0x27e261ac0230a7e 0x2e443d34c378046 0x2edc51d4b91908a) (w 0x46e08d8a3b8046 0x21f261cc0231835 0x21f60118b2501b2 0x2ada61dc31f1475)))) (q (q (q (w 0xdac2574ab78046 0x30fe2d78a46987b 0x11c2620c3ff13f9 0x112422684f101c6) (w 0xffc5098c269887 0x77a622c0230926 0x288433e8c451886 0x1e5461e82f90926)) (q (w 0x135c60f467d9872 0x284433e8a8b1887 0x8c00e834d1486 0x28460928a3a8cfb) (w 0xc7c2498a8b1442 0x8c5f84a439886 0x290e61c8a43188b 0x27e45b289131601))) (q (q (w 0x310a580c0231462 0x1e7c580884914fa 0x30e4249831f1486 0x8c2498a9c9487) (w 0x1132623c263153b 0x311c1a980ed1882 0xbe424987a517da 0x30e45218c090cfa)) (q (w 0x30ac5218197063e 0x307a33ecc391486 0x2fc45104a4389aa 0x22ac51a4bf18046) (w 0x244c21283e907d6 0x28c425b88e90cfe 0x171460fc0230bfe 0x124c3cd879d17e2))))) (q (q (q (q (w 0x124c508831f0aee 0x27325f8c31f1872 0x28c448985eb0a7a 0x3106011831f0926) (w 0x98c528837506a5 0x30f417c8c41153a 0x1e5418f867d1486 0xc7c5088c3917e2)) (q (w 0xf6445c43758926 0x284616a8a528cfb 0x8c5188b651226 0x30ac18f8b011092) (w 0x30e424983750f3e 0x4940118ace86eb 0x247c33e8a9294a3 0xbe42ff8a31119e))) (q (q (w 0x19f601187ad1096 0x19f2529c51b1669 0x1eb441e8493032e 0x2f4a1bac3751872) (w 0xebc61a467d863e 0x2cd63c48787153b 0x14fc1ff8a6317d5 0xfac1ac4bd393fa)) (q (w 0x1f1c431886706b3 0x2fa25f5c5eb09c2 0xffc3d3886d14c6 0x17ac5f589fd0a7e) (w 0x49433e8bb5063e 0x28c461d867f1226 0x124c01182f90bfe 0x46a5f5c375134e)))) (q (q (q (w 0x309c612411b864e 0x2a7654e8b9097e3 0x69422886ab0309 0xbe43d38be901ce) (w 0x17f63dd85fc8d57 0x1f0c2d0c3eb0b41 0x140c43d85a09723 0x11ec1b185fd1722)) (q (w 0x138409481df07fe 0x8c2a4854b0b46 0x44409286ab1552 0x19fc51d85eb0bd2) (w 0x28c4489891f0bfe 0xc7c01187230d9a 0x12cc61e8a4310f2 0x2fac29383750926))) (q (q (w 0xb7c0ea82c08253 0x19fc48983588967 0x207c24985ff1462 0xc7c41787bf107e) (w 0xdd442488450046 0x2f4c60f41298252 0x244c2f5857710c6 0x1bba1acc0231462)) (q (w 0x39c0b7818500ea 0x14fc4eb81a10ece 0x17ac27381a706b2 0x8c5188913063e) (w 0xd6454e87a486b3 0x19f45da8b350e7a 0x444092891f1226 0x124c61d8a310236))))))))) (q (q (q (q (q (q (q (q (w 0x8c09485c506ea 0x165c4ed411b9486 0x8c51889130bd2 0x46c61e8493063e) (w 0xb1a08dc3750252 0x13c42c74129816a 0x46c4d343598bae 0x46e1ba8ba906ea)) (q (w 0x12ba1bac18b1865 0x27f208dc11b086a 0x2b943d244e78d6a 0x30e45f689f88a93) (w 0x27f437987868a97 0x8c518891f0046 0x13f40ee80208b43 0x1e720eec51106fe))) (q (q (w 0x231a2d1c82f0d5e 0xffc3d2844d01a6 0x247c58585a10526 0x8c39386171462) (w 0x17f601188a08b43 0x2c2c3ce8c09159d 0x301c2d0467d8046 0x16c22d0c4930cfa)) (q (w 0xc7457784b1176e 0x8c2d087810f3e 0x2ba22d0cc390236 0x2d42ca41dd83ba) (w 0x221a2d8c44d08e2 0x11342d880d31806 0x77426b8bf107fe 0x1c9c48f861713f2)))) (q (q (q (w 0x30e417c84931462 0x19f6011811b0b42 0xffc22680ed0b61 0x77426b8bf10d57) (w 0x46c17c849317da 0x19f45098c390b42 0x1ca42d3467d8046 0x1ad61ad831b0632)) (q (w 0xb7408680ed0ff1 0x6ac01c86b505aa 0x77439f87011082 0x115c1f483ef0d16) (w 0x27e433f8707135e 0x15dc24985ff1142 0x1efc41f881f0bc6 0x8c574838f1092))) (q (q (w 0x19f44178c2b03bb 0x17fe2d08c390236 0x1b7407684d70b61 0x2fcc5f883ff089a) (w 0x28c4393891f0d7e 0x15222d8c02305f2 0x16c22a4c023184e 0x16c608d84ad0926)) (q (w 0x1b741ff8a130a91 0x152601184ad0926 0x247c5f886ab17d9 0x135c01182f91462) (w 0x124c2d88c090a92 0x17fc2d08c390236 0x4222a4c5ff134e 0x12c22d8c0c501c6))))) (q (q (q (q (w 0x2caa2ffc4d50dca 0x46c2a485ff042a 0x188449685468cfb 0x1aae0118551061a) (w 0x56c17b826b0139 0xd3c47c8351021a 0x1cf40d280e70072 0x1c9c35f86ab17e6)) (q (w 0x152457480230926 0xc3a0d2c11b0cfa 0x268a135c6ab14a2 0xb8c30441dd83ba) (w 0x9ac0ee882e8d57 0x69408d849315d2 0x18820d2c5490cfa 0x10bc25841dd84c6))) (q (q (w 0x99c0878c1c84d7 0xd0455c81fb03fa 0x18842a3833f02ba 0x1544452836d061a) (w 0x30a20aec4ad030e 0x69433e815d1872 0xb1a0aec11b0a92 0x135c1688591082e)) (q (w 0x168457485150d9e 0x16ac2eb88b305f2 0xb120d2c11b02ba 0x17c39e41fd8b56) (w 0xcfc156813302be 0x5f449982f50382 0x105c01880f501e6 0x1abc21e85a281eb)))) (q (q (q (w 0x2ae20bec9a701a6 0xbc417789330c4a 0x1b3c07a817d17da 0x9ac5748519073a) (w 0x6940fe82d107fe 0x175c10088b30926 0x3d608d815d0b56 0x15442a3830d06d9)) (q (w 0xa3438f87e28237 0x124c44b854a82bb 0x3d607a802308aa 0x1dc20bec7dd06bd) (w 0x6961ba87510332 0x5ba0fec2db0ec1 0x47c149426b81d6 0x116c53583e9141e))) (q (q (w 0x23a446d89fd08ae 0x124c1a887991862 0x204c40d880f0aee 0x65c1a88798858b) (w 0xd2407a880b058a 0xb141a4880c858b 0x99c4ab42c581ea 0xffc4b9426584ca)) (q (w 0xb1e22b8a0e84cf 0x113422883ff0921 0xb1400e42f98046 0x2f5a162cc430046) (w 0x3d4162801d0692 0x76c5d3401d8046 0xe2c0f184fe83b7 0xdd65f28afe858b)))))) (q (q (q (q (q (w 0xe76217843503bd 0x7461e8a43095e 0x132c1f482c6803b 0x225c5318799032e) (w 0x29ac1f582930156 0x1c9c1ba83ff0d72 0x124c40c89fd1142 0x8c4058813101e)) (q (w 0x204c26b84e68527 0xc5c16d8b44858f 0x132c25c875b0d86 0x124c22a843508d6) (w 0xdd6011877b033a 0x1fcc1ba8a471799 0x2c5c01343758b56 0x16ac163837515d2))) (q (q (w 0x742bb84930526 0x9e07a880b101a 0x8542ff839d0961 0x2a6210ac027003a) (w 0x46c310835304c2 0xa4e15183328237 0x306c405811b1799 0x9c10a801d095a)) (q (w 0x7649f802301ea 0x29ea013c0230e45 0xd243f040f58046 0x8561a487da8237) (w 0x1eaa163c6cf0ae5 0x65c3cb4375832e 0x124601189fa887b 0x2fea0fbc1f70f49)))) (q (q (q (w 0x311400e44af9572 0x77c1ce82ec803b 0x26e441d44b1803a 0x151e011870a89cf) (w 0x5da0b9c02302e5 0x8c26541778046 0x5d601181748997 0x11fa0bcc02302f1)) (q (w 0x8c23e447f8046 0x11ee011847a88fb 0xf6a240c0230901 0x8c4a143db8046) (w 0x152e01186ac8a93 0x24122d0c02311f5 0x8c4fb45a38046 0x19f60118a148bff))) (q (q (w 0x229a340c0230d01 0x8c39346ad8046 0x1ad601187208d5f 0x2a0236ec0230e49) (w 0x8c37947018046 0xa0e01182828de7 0x9fa385c0231575 0x8c45e427f8046)) (q (w 0x1c8e0118a3e8e43 0x622392c0231479 0x8c32041898046 0x1c9e0118b948c83) (w 0x299234fc0230d3d 0x8c22247e38046 0xd60118034888b 0x266a23ac02308e9))))) (q (q (q (q (w 0x8c52e48a18046 0x22f60118a32914f 0x82235dc0230d75 0x8c51742098046) (w 0x8e0118988918f 0x11da47cca090d5d 0x97449e4477893a 0x23ee004897e893b)) (q (w 0x11f631a891f08f9 0xf1e1f188fb078d 0x120247dc05f02c1 0x11743464905960e) (w 0xabc17a492d88b2 0x1ade1de86b685eb 0x177c2ed85191459 0xb4c1a382909287))) (q (q (w 0x16ec4a442918bb6 0x1b3c29042d386da 0x25ce08a81748a43 0x1a0a4bfc2630e91) (w 0x2862210c4210156 0x16dc5234989882a 0x162c11b803a9337 0x3f40518172846f)) (q (w 0xd443f640a381aa 0x1aba06ac1970f52 0x5e60bc858b8c2e 0x27c24d1c9130b51) (w 0xaac2fb49af8736 0x1eaa4dcc5b90bb6 0x98449e49d78182 0x153e5d9854e93ef)))) (q (q (q (w 0x26524fcc2751029 0x98c49e45898b12 0x81c102854e93f7 0x27f6120893c8a9f) (w 0x78627f81e11279 0x291c504c2d10bad 0x285628c8a729427 0x136a516c5571659)) (q (w 0x146c4928a27166e 0x249e493836c945f 0x16e4517823715cd 0xdec1b64a31948e) (w 0x16e451882371572 0x28be523899b145e 0x68c2bcc5fd0af1 0x2a14131800f1463))) (q (q (w 0x16e4006800b000e 0x9342ab82d5066e 0x15cc2b685df0bae 0x13a41eb8528866f) (w 0x9c2d486cd0dbe 0x2c7c48d8949099e 0x154455c871115be 0x146c280853d0aae)) (q (w 0x64c06043d7866e 0xadc1b7835f134a 0x1bec27584e90b06 0x17f401386770d9a) (w 0x176c2cb834d0c0e 0x246c4a484cf0a02 0x1c3778a850e22 0x345708ab91302))))))) (q (q (q (q (q (q (w 0x181e2af851b0016 0x3c30382d51461 0x1c58f8a8504c6 0xcdc28d800d0016) (w 0x181e1eb8571049a 0x181c4a4c49d0ae1 0x19c2a443d787ae 0x3040d283c70c0f)) (q (w 0x10bc56980d31872 0x73c2fb858915d2 0x16e42ed82e90556 0x2eac2a8851906da) (w 0x176c2fa833707ae 0x69651783d70b72 0x2fdc573819b0fc1 0x113a0cdc1a514a6))) (q (q (w 0x13a4340836f01a6 0x175c2ed850105aa 0x165c1ff80270d9a 0x20cc13a85830b0e) (w 0x66c3fb80270df6 0x15e219bc1a5145e 0x2f7c2f082d51366 0xf1e0d289950a32)) (q (w 0x20e419b811b1015 0xcec146411b834a 0x2eac5a180bd13c2 0x16ac4ec858f0b22) (w 0x66e0d2819b1166 0x66c41c84cf0235 0x694419852709ae 0x12ac1e3411b945e)))) (q (q (q (w 0x14d402d898b0786 0x46c41a89810aa2 0x16dc493405b834a 0x46c41a855100b6) (w 0x8445ef405b834a 0x146418b835b1572 0x16ac51282d50bea 0x136459b88b3124a)) (q (w 0x46c41a855100b6 0x28bc0d285fd0cee 0x46e0c7887c80b7 0x14ba0cdc7090b51) (w 0x1ad2108c1b50372 0x1264265433793ba 0xf0e01281088677 0xdb21e3c1fb0139))) (q (q (w 0x13c42eb43d79822 0x175c17a85de889f 0x162637086b485eb 0x14fc2ebc5fd1489) (w 0x17d64bb84d68bc3 0x1562384c2970c15 0x7c45594559839e 0x21f615b83928fc3)) (q (w 0x123219bc3af066d 0x1202188c58d0622 0x268c2f5458d875e 0x26960bb8796924f) (w 0x29c20f80450d05 0x29ac39386f31172 0x1abc30b8175002a 0x30dc1ca81150e02))))) (q (q (q (q (w 0x5410289608d07 0x1c040ba83090086 0x16a433686af0c2e 0x89415089608de7) (w 0x28c07e81ef0026 0x4e0bb80ff06be 0x1c8a051c31f124d 0x94c35540fd8b32)) (q (w 0x3fe1ae835b049e 0x12320f7cacd07c9 0x1c4a150c48914c2 0x4c1ad46ab8316) (w 0x3c407b86c08027 0x3de2c4852e81e3 0x20522c4c2dd1031 0x1532391c845024a))) (q (q (w 0xc7c2f043d387a6 0x258613a86dc924f 0x28da4d9c28900b5 0x2092486cadd121a) (w 0x27661b183670a52 0x2d944eec31913cd 0xd2440b82dd01ea 0xfcc34683510f52)) (q (w 0x3543e788531052 0x21c422b845b1006 0x21c416e80d50412 0x24824f0c34d1006) (w 0x4944824a2f8106 0x249c4394905910a 0x25dc432836d0596 0x276c2cb8905108e)))) (q (q (q (w 0xf8c1d4855f01aa 0x233c58b83e506f2 0x28bc2d48b6d123e 0xd2440b808313c2) (w 0x86a493c3510f52 0x92c43f82330a66 0x15c41c281e70437 0x23441f183e50ae6)) (q (w 0xd24493886b04c6 0x79e49e8083069a 0x79e0f383fb0e91 0x11ac3b582db16c9) (w 0xd344018c390f52 0x28da119c7ed063e 0x10a42d2453396de 0xc7c05189278bce))) (q (q (w 0x20e24f0c5fd0e2a 0x7120f3c1e707da 0x18341838a318632 0x36c06e806f12be) (w 0x1864467870102ea 0x2a3c10d4a3396da 0x15cc2b883e307ca 0x86e1a682630106)) (q (w 0x24f251dc58b0d65 0x28f60f3886b0436 0xc6c51fcb6302e9 0x233c06e82d705b2) (w 0x2db42a4857916e2 0x21c42368bb89487 0xb5416d82dd0ed6 0xf8c20a86b6948b)))))) (q (q (q (q (q (w 0x211c08887cd129e 0x233c06986b302ea 0x1ea406a8b6d0a92 0xc6430446b79872) (w 0x29460b88b73060e 0x1c04340850d1749 0x2db430c895f14a2 0x93c18d8b7094a3)) (q (w 0x17f433b890314a2 0x20a435b806900d6 0x1ea406a87cf10a6 0x14340ba46b79872) (w 0x2db42a488cf01ba 0xd6c12783190c12 0x1f3c429882906be 0x3544818c390f52))) (q (q (w 0x3741278a3e94a7 0x2db42a48a43119e 0x1f3c429882905ae 0x294c61c87a901aa) (w 0xd3440180d51206 0x200c35b806716de 0x1d2440b893d069a 0x277c16946b7947a)) (q (w 0x177c2ed84d90a36 0x21c41198b291772 0xd3440182d505ba 0x354439853310e6) (w 0x25fa121c2430c42 0x140408889cb0982 0x165c21885d100ca 0x1ea406a89951316)))) (q (q (q (w 0x223c33b86331872 0x241442342d38cf6 0x29144cd887105a6 0x30e43d480d513ca) (w 0x260426c834d1006 0x18cc2a885390752 0xb4e1b6867711fe 0x2bf431085111215)) (q (w 0x9344be467b8aa2 0x13cc287824b10e2 0x136433d82d311e2 0xd3440180d51302) (w 0x13ce11f862085a7 0x90e121883905a6 0x179c2f4822907a5 0x21c411985db0b2e))) (q (q (w 0xb540f682d705ba 0x19dc38a8b2f146e 0x17f418f80d50f9e 0xd34401824310e6) (w 0x8ce49e852710d6 0x49442384091401 0x1f3c42988291466 0x20e461c87a901aa)) (q (w 0x2c2442342439006 0xc2419b852d0222 0x1864112821f0452 0xb4e2d486df16da) (w 0x21cc18b8aa50899 0xb0451b835b01a6 0xb4c12181e903da 0x19dc432883901aa))))) (q (q (q (q (w 0x200c5b686690bfa 0x1bc0388a50866f 0xd7c521831b05b2 0xf4e2fe867706ba) (w 0x45442384a90f15 0x894379467b824a 0x36c1e98a330386 0x70e5b688cf02e6)) (q (w 0x19ec0b980d30899 0x2db44678337085e 0x1ea441c880307a6 0x214c3e780d51872) (w 0x11ac3b543379052 0x22142ea80d910e2 0x90c42381f103da 0x10d421682d31402))) (q (q (w 0x1c1c432833708aa 0xf4c5b688cf0bfa 0x30e43d488391006 0x20a442987cf01aa) (w 0x3541d789048487 0xd6a19bcc390f52 0x7a40f682bd05f6 0xb744a18870885b)) (q (w 0xeb43ba443585aa 0x115c28487290386 0x1b7c38380230ba2 0x17dc2cb83190b52) (w 0x17f433b835b062e 0x70c5be88708387 0x217421a8a3710e6 0x136c1698a0115ea)))) (q (q (q (w 0x15c429e85fd0cee 0xdb44a28337108e 0xf4c126886b0486 0x1ea43f6834d1006) (w 0x214c3e780d51872 0x233c3578a6b1052 0x79c119886516da 0x70e40b86b71072)) (q (w 0x21c43c582dd0d55 0x28c43985610956 0xcdc42381c30926 0xdb42b889450a7a) (w 0x200c1e9824d0486 0x233c53587ed069a 0x17f45b686af0cee 0x1adc41c823310ca))) (q (q (w 0x214c41481e710d6 0x30e43d480d50f9e 0x2cc32440d5902e 0x79e06c88c68387) (w 0x57a119c1ab14ad 0x4644214243826e 0x25e5d680968233 0x176c169c4310835)) (q (w 0x4ec47d43378fe2 0xeb60c38c070f2a 0x1e8c49c8ad70b51 0xfec58644358f52) (w 0xba42d785d88ac3 0x19261a6880485d3 0xc1c613857d173d 0x18d4336891f1226)))))))) (q (q (q (q (q (q (q (w 0x19ee24c86b3024a 0x1ade1b585b71715 0x1d261b5840900c9 0x163a3b5cc0b180d) (w 0x24a4500458f8b56 0x1e2e49488a88eeb 0xe723d4c3d50349 0x6d4329439d86d6)) (q (w 0x1f3e05e844c8ca7 0x10823f0c4df0fc1 0x6d42a7442186ca 0x1f3e05a87ce8a9f) (w 0x1e5a3f8c46b158d 0xf8c00e480385ba 0x20a60338920902f 0x1dea192c3250905))) (q (q (w 0x124c251848f120e 0x4a42c9448388e6 0xd662d683588253 0x20e63b080d90ff1) (w 0x211e3d68bb117fd 0x5440a6804d02d1 0x53611c8162809b 0x1e7441781251015)) (q (w 0x214e092858c8473 0x217639183ed0471 0x301a028c05102a1 0x1eaa0a8c18702ca) (w 0x16243f948659006 0x200416e886c8b13 0x1a0e24d868290d7 0x8ee5bf823b1495)))) (q (q (q (w 0x2124438c2dd146d 0x41e07181069153 0x20f247fc8970b61 0x19c2f749058932) (w 0x241e07180be8bdf 0x24ac3bd83311035 0x13602681628663 0x1992482c905105d)) (q (w 0x9d44394665863e 0xc26184830b063e 0xfc2074c3c101d1 0x7042ca430b8b5e) (w 0x1134246819f0166 0x7e42098a230782 0xaa403d859287e3 0x1f541b6407b8b66))) (q (q (w 0x1ee03d87111572 0x194a154cb390995 0xc140238595843e 0xe5411347d5860e) (w 0x21ce22a8ac6844f 0x24f2121c0c50485 0x271c593490b8aba 0x113427a82909253)) (q (w 0xa4607682ef08a2 0x219a27ac3510f4d 0x422495c7ff12fa 0x1dea156c10d055a) (w 0x2bbc40681171616 0x11f623e81729273 0x8024bec5571361 0xc743bf497f8b56))))) (q (q (q (q (w 0x272e5e287f89337 0x2824f2c97f095d 0x62c3c44a3384c2 0x154124418b8f4e) (w 0x92631f88c507ca 0x274236ac6d509d1 0x2c5c50948c5800a 0xf241e7852893a3)) (q (w 0x7cc0f584ea879f 0x25fc15584ae83d7 0x11320f9cb7f1166 0x2592232c40b08ca) (w 0x82257c76d12de 0x12b45c7402186fe 0x25be4f6801c92cb 0x104c4e2879303c9))) (q (q (w 0x2ae42d985f712de 0x25f427e89410482 0xdfc2888af5128a 0x20420f2c36d0512) (w 0x1ffa288c813099e 0x26bc1b645b39456 0x1a741ed46938d26 0x25be045893c8f27)) (q (w 0x7ca4bec41314dd 0x7d457c41f38476 0xdb20fac08f0ade 0x120211dc9590c5e) (w 0x944ad462f824a 0x256e4b7894e92b3 0x28ae05b80b31375 0x28f655b85650145)))) (q (q (q (w 0x55c61b85cb096d 0xb942e6829a8b97 0x2a5c29b429b85c6 0x1fec3fa86f28b9b) (w 0xa540da80a50572 0x1a7c5bd870104a6 0xa5618f8ab702ae 0x22634880890b25)) (q (w 0x4ce09980750309 0x274458b85ad17c5 0x2ae404749d18826 0x2d244a74a3f8192) (w 0x176a068c91101a2 0x102c2d6844d0252 0x15aa522c36d1487 0x105c348456b8a36))) (q (q (w 0x1a462d5858f0b22 0x309a525c0d91109 0x69c0994a5387fe 0x23604689208267) (w 0x11220d3c69116fd 0x4a42ee444f889e 0xdb41ac84488253 0x2a9c3e34359962e)) (q (w 0x27822eec1b50372 0x279c2bd86918e06 0x14fc0bf852b128e 0x2db430c86b50dc2) (w 0x1a424f0c31f0bc2 0x5b415f469193ce 0xb5c1378a3716f6 0xc7c5b686690cfe)))))) (q (q (q (q (q (w 0x279c1fb868c82db 0x9be0b680a3079a 0x27842bd8bcb0ad1 0x18540bf852b128e) (w 0x2db430c86b50dc2 0xf3418f85e10852 0x2a220bfc53f0146 0xb641e6817f072e)) (q (w 0x1ad430a88e50ad2 0x17842148b6d0cfe 0x5fe29f80a3063e 0x9bc30ac3510f55) (w 0x20ac3e9817f127a 0xc7c2f0842910aa 0x2064433853f0146 0x9be30a87ee82ff))) (q (q (w 0x5b640c817f02da 0x5dc0b9806b0a19 0x3561a480d482ff 0x47c38080a70901) (w 0xafa30ac6af14d6 0x19a406c870105fa 0x3543f647ef96da 0x8e249802281ab)) (q (w 0x29242f0829f02ad 0xb740ab429f93ce 0xe5c3f047ed9492 0x115c15188b491cb) (w 0x229c2e88225072a 0x19dc013888f06b6 0x115c61b48b58bfa 0xfd40e28b4b0d16)))) (q (q (q (w 0x227c315824f07f2 0xf9a1fcc5fd0cee 0x22e1dd83870116 0x1c040ab82fd0d01) (w 0x27862e48156870f 0x92252bc5990bc1 0x64c55b4a5d870a 0x284451b4a6184ae)) (q (w 0x247c2d44a11863e 0x125424b891694c7 0x1d5e3ab8bec94cb 0x352522cb171489) (w 0x130c06a49339266 0x1cdc03687f68987 0x1d2c036883a94df 0x2a06369839294f7))) (q (q (w 0xc1a4afc95f0609 0x352190c32104e2 0x2c5c28f48f591ea 0x17b658b85ec8a3f) (w 0x2dc2462c8c501a9 0x2a1640a88d50316 0x2dec24887151541 0x30fc51f4a898bfa)) (q (w 0xf6423f4a8f846e 0x2a6626380a2952f 0x204254ec2290a99 0xec2550c815143a) (w 0x1f520ffc1ff0b6a 0xec60f6827505ae 0x35202ec07700b9 0x135418545b5923a))))) (q (q (q (q (w 0xa1614287aa8617 0x352209c41301a9 0x164406a45af8b5e 0x164e2c980d48b23) (w 0x35226ac4d501a9 0x15dc26d48e191c2 0xa3e2bb828e89b7 0x35220dc5770835)) (q (w 0x102c06a45ab8b56 0x103e20780d48817 0x352208c41101a9 0x105c06a44198832) (w 0x16b62d680d4882f 0x352145c28b01a9 0x15dc26c491d9386 0x270e2bb89d489b3))) (q (q (w 0x3524eac9ef01a9 0x15dc56a49ef94b6 0x2a962bb8ae294b7 0x352372c6e501a9) (w 0x27d406a4aa995ee 0x1f463e880d493eb 0x352559c577164d 0x15dc57942c98592)) (q (w 0x21de43b80d49577 0x3521bec37d01a9 0x15dc52a45418a82 0x1c1638280d494ab) (w 0x352338c67101a9 0x72c06a463b8c76 0x167e2cf80d48397 0x3522f8c5770be1)))) (q (q (q (w 0x29a406a491b9236 0x2b1e56380d494d3 0x352560cac101a9 0xb3406a4a25944a) (w 0x2b3657d80d4859b 0x352238c47101a9 0x239c06a405780ae 0x2b3e59180d491cf)) (q (w 0x170256acb2101a9 0x2dfc06a45c18aee 0x22ce45980d495af 0x3521d0c3a101a9) (w 0x15dc0154adf970e 0x16fe2bb85be8057 0x3522dec5770b79 0x15dc38741c98392))) (q (q (w 0x2a562bb8a948e1f 0x352571cc2301a9 0x7406a40bb8176 0x7e60fc80d4803b) (w 0x352312c62501a9 0x15dc1d34ae597c6 0x139e2bb84e6874f 0xbb2577c5771629)) (q (w 0x163c06a42ed8aee 0x249649280d48b1f 0x3524c2c98501a9 0xba406a43118622) (w 0xcde2bb833685d3 0x10d23f8c7f101a9 0x15dc16944358aee 0x205e40b80d485a7))))))) (q (q (q (q (q (q (w 0x352578caf101a9 0xfc406a49e593ca 0xc262bb830887e3 0x3524bfc97f01a9) (w 0x3a406a487390e6 0x1ee03d80d481d3 0x3520f2c1e501a9 0x259406a41a7834e)) (q (w 0x15de2bb892892cb 0x35211dc23b01a9 0x22406a492993a2 0xd661ac80d48113) (w 0x352094c12901a9 0x290c06a41f383e6 0x27ae4f580d493a3 0x352232c46501a9))) (q (q (w 0x291406a497d92fa 0x291654780d49487 0x352547cbcf01a9 0xc2c06a41ff83fe) (w 0xc0c10f835c81ab 0xb5c15c86090636 0xc0e30c867f05b2 0x23ca185c8d51029)) (q (w 0x133c5534af38522 0x2be620983c495ef 0x2a57dc2db02ad 0x2b7212dc25f04b6) (w 0x2d7212fc677029e 0x179a57fc6b5099e 0xffc4294b09863e 0x2c362818a869617)))) (q (q (q (w 0x1254371c3f70dc5 0x15e40ab8c370632 0x2c7e13a8680962b 0x1a4c3d74b2185b6) (w 0x1f740ce81569647 0x1de418e8b17112e 0x17fa0cec93f0fe6 0x2c9e22a88050fba)) (q (w 0x1a3418d8a7f0af1 0x166c2ce89e10b92 0x10f41a887da8b37 0xd1611a8344887b) (w 0x1fcc21e8533100d 0x17264b487da8a67 0x25a633c89130bcd 0xbd62b5851905e9))) (q (q (w 0x25224f0c3ef175d 0x2bf437445578aae 0x252645b86b48dd3 0x1dfc405831d02ad) (w 0x1b6c43e83d094ff 0xb6432186110dfe 0x22442e8487d85ae 0x2d5415e489185ba)) (q (w 0x23742ae4afd857e 0x157603387c10f72 0x1fcc3fc8a3b0f2d 0x2ca601c88fe8f83) (w 0x2fb40c3879515d2 0x6540074b2b980e 0x2cb64fd8794832b 0x301c256836d128a))))) (q (q (q (q (w 0x1f41e18090928b 0x26c0ad805f00fe 0xe44a289fb013a 0x2cac0c3879517da) (w 0x301c256819706da 0xc3aa86d080fb 0x1fe1cd88ac8007 0x2fb2048c66916d9)) (q (w 0x165c560415b9872 0x1ff450e889b099a 0x2c8c43b8ae506de 0x129c209830d1002) (w 0x223c35c86cb132a 0x10f424984cb0d7a 0x2d456a430d900a 0x2ee33884c30176))) (q (q (w 0x2c5c40287dd0a8d 0x165c21e8455112e 0x123424984d71582 0x25c39b43c38826) (w 0x13c1f683ef1002 0x1ed41cf87f700aa 0xf0c56388770a82 0x18ec4ea891d06da)) (q (w 0x135c05d84c30516 0x130c1888ac0812f 0x29b404b43118176 0x2c5c5638ae50f6a) (w 0x2ec261828b0826 0x233c06981728787 0x115426586c315a6 0x5142cf8797158e)))) (q (q (q (w 0x2ec209843d0292 0xc3404b41458926 0x2714016845509f6 0x27bc56a8acf158e) (w 0xb620987d10786 0xd245368003012d 0xa2c209802d0f6a 0xe3e880bb0986)) (q (w 0xc4400181110289 0xfb44e688008007 0x1fdc26b8531162e 0x114c4e783810716) (w 0x2b1c0fc80030826 0x3cc3808796805b 0x44401680d3087a 0xdb2016c413091a))) (q (q (w 0x27ac2c9839b086e 0x1ed405980b908a6 0x7e42468059005a 0x9340be402d8826) (w 0x19fc58b889709de 0x115421e84cb0d86 0x25e3f5802d0926 0x70406980ef1349)) (q (w 0xc24283bd15aa 0x10f426586c3119e 0x25c016849308aa 0x1e5a079c97d00ce) (w 0x232c0ba81c10282 0x25f4079891d0222 0x233c00181ef00ce 0x115421e84cb0d86)))))) (q (q (q (q (q (w 0x25e04b802d0926 0x19ac26b89b71375 0x27ac56380030826 0x23c414e40f3812e) (w 0x18d448987e7100e 0x1de429c867d0a7a 0x3a402b87f30f2e 0x2cc3da8a6d0286)) (q (w 0xb4249843d090a 0x1fdc4f580d3158e 0x3cc00184d505a2 0x24b202bc413012e) (w 0xfa4038806f0c1e 0x1a6c35c83db0996 0x17920a2c6390c66 0x1c5426583ed08b2))) (q (q (w 0x201c2fe81498d72 0x1fcc33e87790956 0x1fec0a287db0692 0x124c21e87f50f66) (w 0x149c069836f005a 0x13541c6838f0fee 0x27c1d480f310ee 0x3bc3cb80e30eb2)) (q (w 0x164c2cb80030382 0x15c48e83c1033e 0x104c04b8ac713d6 0x200449487e480af) (w 0x233c33e83ed0f2e 0x10f42f486bb0e36 0x1fdc4f580d30926 0x2c443bc832701e6)))) (q (q (q (w 0x135c1bf8995100e 0xb404b88770006 0x1e5c3f28c3681e7 0x164c094826d007e) (w 0x1fec3f980f30b2e 0x104c21e87f50f66 0x1de427889eb0926 0xdfc4ca88071622)) (q (w 0x25c43b800309ae 0xe10a8057005a 0x239c2d5832d11ed 0x23c461e402d8aa2) (w 0x166c149403f938e 0x1ab40f88225072e 0x1f740be8b4d114e 0x19dc40288970eb2))) (q (q (w 0x17f458b88e9092e 0x1fec22a87f9186e 0x54c21e87f50f66 0xe5c2524057833a) (w 0x2c9c3ee8963114e 0x6740a987f50ff6 0x30dc1e68027111e 0x225c402843d08aa)) (q (w 0x15e58b805708e6 0x2f7204bc6fb004d 0xabc51f40f38a2e 0x98412e8bb9148e) (w 0x51616e835a8253 0x2bfa0bec9a31379 0x14242e8419d8a7e 0x1e5403c8c0e83df))))) (q (w 0x8561ef836c83f3 0x34c12eca5f0a91 0x13c02c816084c3 0x9b60d588fa80b3) (w 0x110c05b8c4507b9 0x517 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,120408737988662),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,29233222134314316329596796922178171858345584148490),(14,121510666289266),(16,1085494518286459062),(17,9334597487985141678112),(19,420),(20,14496686215),(21,9150666051479267827827),(22,9335174030111171895410),(24,13288857753),(26,2515318406800869481699317691990048),(29,136905372786864),(31,8892389116998617612505),(37,113812943519879),(38,4462669911486872350414054800654482),(40,8043618172539877081231),(43,119309226369078),(44,8117481711128026448011),(45,1139547611097399374),(46,61057211016662830317445259),(50,1139531116342476954),(61,76472675635408809349152882),(62,1139543211708235809),(63,127008157278374),(66,1139531115805270173),(68,614085060385566118166249226354),(69,1058466322848276615),(70,127007485976735),(71,1121528813870399654),(72,311),(75,371),(80,9335137998015349260457),(81,68726725247035),(93,1017933924792713330),(96,9335174030106943537182),(97,1139544862318485692),(99,64383048328715367900954771),(100,98967590600871),(104,8523413689381267292328),(106,1121525515335147634),(107,896376796195283413657660768326),(112,14462490561363849658374),(114,127008761258150),(116,1058466319492538482),(120,1080964526017429616),(121,75264487757631765561573488),(122,66524144861216),(123,58830449360938),(126,563016481593196636),(127,960738189015586722443776229393),(131,6789108968389117878408),(137,1040418382992457758),(140,916146359274931756155043266610),(141,270246216292581401),(148,9187564043225642967215),(149,57491443542417847953778846112267059206),(151,14955417426364607916704153666395979791),(152,1121523315305160857),(153,716158662482206859),(162,1441218405239021600),(164,560806112226162714636617791928279991844889),(165,7637789802918334128274),(166,623988277582909994478114914452),(167,3383607),(168,8117414156033902870561),(170,792729752825061391),(171,4026990624),(173,1245217),(174,4381461043096104420541146531512456),(182,74962034730071763123576887),(183,127008089751687),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,17044175241230),(189,119311173279886),(190,563012083009683516),(191,7890565457472423925014783756255249),(192,128657491919055),(196,10551803352778528759833),(197,1080950782457413665),(202,5387097863744825597983),(205,63779392602162),(206,4612203994514123972650),(207,98416425255046),(210,9335174030109896728654),(211,76473745587108477205397618),(214,1121523865061097589),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,120960977133715),(226,14905419600110310195234),(227,9298240006262598221958),(228,74962293205176722878677106),(229,9187577556224219463794),(232,194620672491619),(236,1324114368224616454),(237,1121523314097250473),(238,1139543212647899281),(239,1035946675645563080),(240,127008761233591),(242,76473450461719648466862194),(243,3357573164031870754841),(245,1612345298024603689),(247,13872496542763081728041),(249,1139547609688113266),(250,75264524664630714949877934),(251,8634058098081557733406),(252,7637663695530825400353),(254,981868287690743863),(255,76171477279255118063509618),(256,136905573990569),(260,544997683224838176),(261,1342130966025822218),(262,2515308503280075520234416035397666),(264,199018785882147),(265,1058470171944280203),(266,14228775051),(267,8707921672960638042284),(268,13651113095330338922551),(269,1085481322133446801),(275,3166841946426044110890936057734487742502641690),(277,127558852616358),(278,98967926169768),(281,65289410557456870878118033),(283,136905372786861),(284,8043708259925788049435),(285,129208120189042),(286,138554573168781),(289,56826413324833400894414988),(292,127008090218694),(300,277328793864097631546246447120),(301,810745251450986635),(302,932353976664580118),(303,11843327641718031310870),(304,932353984650543135),(306,8892168412026620747834),(307,118757322809415),(309,127008089776263),(310,66496713050082214595928203),(311,16643981342),(317,11289668611578937106450),(318,282270278373146871828672757766),(319,3691380761),(321,517972787932479526),(322,1116979579207753758),(323,13355924648406880313355),(324,139104396075225),(325,950373331433095319),(326,837769598330101906),(327,819754100241612915),(328,9187528014428624052377),(330,450647957179610338971116322833),(333,34714767393886764328940354632340517085829910700066),(335,8295815047059457006195102043095072),(336,66499000698567076326113426),(340,1010265462141132818458998226976),(342,7969808679346279465096),(354,127008761045127),(355,132504641470614),(356,75264524660127114651353202),(357,9335174029561080512725),(358,124259109650546),(359,1058472916629209118),(360,1049465171511754958),(361,1103501769634365555),(372,9187564043223428407410),(373,65288746528717261354746001),(374,569518312498392242719450267763),(378,9187564034978299166872),(379,136351858475181),(380,65287528696793287098974222),(385,71952335094390630085134960507564015639),(388,94909974516707936260407322),(389,1080966175620202557),(391,131955221053470),(393,37783396492985339107278880),(400,11585073224685896048666),(401,108208048433055081740124230),(402,14020088509751536082989),(408,138550948626493),(409,2515266397298923014271456770277404),(411,9187460449436949430387),(413,1585335794418778144),(417,851282596570955932),(418,1135011022429913265),(428,1121523314902761586),(436,14794739153262386675778),(440,1135026963468754974),(442,136350046027809),(443,1468216364308684806),(445,1121523315976560841),(446,972891332455587954),(449,136904835915988),(451,2176968032515577339926),(452,1044962121035858055),(457,891425031574052344718489354278),(462,126458669998286),(464,9335174000970690699378),(466,131955221004312),(467,623997044287575774020696080499),(469,2028466290842674116885172300431366),(470,8117409652433872838689),(472,6368961373795883989433495803322417),(475,12175256455500821782538),(476,12175328513094859710474),(479,1058459725174284427),(482,8634062630277010899082),(483,6826056503580221866120),(485,13429788193594314154028),(487,199018786078797),(488,921139219441970303187357696050),(489,2028436574840827119644608366379039),(491,7822140147315600638092),(493,1504245711217672206),(496,1135044011470176468),(504,1058466873409732722),(508,309521583517034490514949537809),(512,127558852821199),(514,1522266157712302098),(515,1522279351851835410),(517,14295916658),(519,120410819158130),(520,117112149532786),(521,14698569842),(523,14161174642),(524,120410684416114),(525,981901281160478835),(528,2028471242300489109506482273075206),(531,1612398074918617126),(533,10884029392041627942946),(534,792375319070627035314632597536),(538,70730646661362233630933022),(542,12214255649),(544,29922832695026112912244742),(546,517946946456313882),(551,9187577554025263595730),(560,297135835857880420980431011864),(562,117108257243250),(566,16711884953),(568,8338874179505261527154),(570,544997684231733304),(571,4612095886679368613917),(573,1558296054712647754),(574,27808651527870649867649046),(575,1558296054712582170),(576,1558295504352788506),(577,66196141946249932333359162),(579,1035943376841785478),(584,50583642456090),(590,16174686381),(599,11807033183452638183479),(600,8486497689285307252936),(601,11437526317883373985814),(603,68727262109756),(604,9335151499467107565724),(605,1288061931101593622),(606,136905372786737),(607,12765628834200420605963),(608,10551893412126692425745),(609,124259512238194),(612,9298280541962477576307),(613,193520221224992),(616,194621209395299),(617,512550096525354522710328467478),(618,129208120270962),(619,15705358563),(620,15436898419),(621,15705333875),(627,9298276019114752237646),(633,1139543212647899307),(634,131953140301854),(645,13282160193960348811304),(646,117570471193471488694116358),(648,8634112156672665083962),(654,76473450488742895968469198),(655,9335174029561080250537),(656,1080992019109970070),(657,12212194965348715659298),(658,981886983817895994),(665,1135009372893020214),(672,986407079543119986),(675,4464634533977927385120),(676,17594266599438),(677,37782916774058281973399612),(678,277331515939561726010775109666),(679,20605305834445075151186452002658992134),(683,16980517037),(684,9335174029561348718773),(685,1135039612953428140),(686,5801308951070280309111458366570630),(688,810742502202146929),(693,136905372663977),(695,1121528814205984944),(698,16712081577),(699,76171514199764863985188979),(700,3758489632),(708,1116994974383554617),(709,287),(710,12765628834200420999194),(711,1139547610090717298),(712,134155586650226),(713,134154512908402),(714,32040223802816536584192010),(720,414379548256632864),(721,37781108803954884980383758),(722,13724918087124272185396),(723,931043344219167655751412285492),(724,416),(725,139104933027954),(726,136905641074802),(727,136905640812658),(728,7969714102104837218440),(729,8634112154473641828406),(730,1062978720179241074),(734,626472622171607639805522198643),(735,1117027409843110003),(736,1135041810835865715),(740,12214255646),(741,4612231004565942009888),(742,9298240006267967348906),(747,68727262249020),(748,1121530463808970936),(750,1630431714076123171),(752,563013732679901244),(754,63140865388219903370051416335550316610),(758,139104932528309),(759,1288108112200589337),(760,9298280537015010918515),(762,1035952723563503758),(766,413),(767,563016481593032760),(768,14351864145614343323654),(769,127558852665510),(770,14499438098204019736582),(771,78617229123606),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,409868250168680467),(779,3514655),(780,3547451),(781,1896078671618916402),(783,193138594659002634868287946758),(784,139104396075184),(785,3186967),(786,9335174026808475754610),(788,3514649),(789,1441218403963764753),(790,3318043),(791,12765556771658043711519),(792,3514653),(793,3383583),(798,127007485812883),(799,14497210503),(800,563012083009732650),(801,14794739135668052885538),(802,136905372631216),(803,3187043),(804,136351186878518),(805,3186983),(808,1751932143837470730),(809,32040223802813787805122570),(811,9335174029561080512712),(812,3186995),(815,3350835),(816,2892087),(818,4612172457768638611488),(820,3547447),(822,3416379),(825,2515266397298923009767857142906908),(826,711649014735487006),(829,309519769796236659144075239438),(831,3547457),(832,30790016974870),(833,247615513354708236595070492701),(834,12064621012759039246370),(835,14647165200672710262850),(836,3219787),(837,14942313105852063088706),(838,15052993570294320398402),(839,3285329),(840,20771621605576233810990787261303758882),(841,129207314882767),(842,3285353),(843,5050894460773731803735194545209366),(844,136905372336297),(845,3481935),(846,3514703),(847,32989308600346),(849,1035908187906162790),(850,3187027),(853,1441184320109928477),(854,66528238829624),(855,428),(856,119856431841359),(857,10551947470165694996494),(858,424),(859,1139547609620979900),(863,3514721),(864,1080944184179867760),(866,702641815480746017),(870,3449191),(871,15638012054),(874,7261360160768999016160686343028808),(875,1116972981198831736),(878,32438948806682),(879,3416427),(880,3481963),(881,34155844131266672168673314),(882,139103389261938),(884,1085497268072366281),(885,277331515939597768003812868140),(887,1053922586415644778),(889,1193225992035504769351963476334033625973735442),(890,139104060407989),(891,3383667),(892,3416435),(893,3449203),(896,17594266632214),(898,990912325082046578),(900,2312442301262406305528384630046738),(901,63779392733266),(902,14228775111),(903,981898528287678579),(904,98968060395688),(905,1441184320109936669),(907,116006866083914),(908,990912328102027403),(910,136903292166328),(911,837771247731761298),(912,544999334170386520),(913,8855419042361449373723),(914,563016481593065532),(915,6107537434),(916,2454431560583041301546289728946210),(918,10470162465),(921,9150404802557564420126),(922,113261912653878),(926,16107815056),(932,139102919499930),(938,15503884487),(939,10200817688),(949,9335038905074752634913),(954,1053963273782313099),(955,932345188021313590),(965,120960977617035),(969,1932087675817869326),(970,10604380193),(980,1139547611097399503),(983,113261912399926),(984,14295441555),(986,819735405792378934),(988,837749804301860922),(990,927821796849270862),(992,65893320177534707198853134),(994,1135043460169924701),(996,1414162721943052317),(998,120410617364630),(999,14496981139),(1000,124259646742642),(1002,6368939089060312379133258705018920),(1004,1135006073687965820),(1006,136351656902713),(1008,277330306866150144393750085666),(1009,3959816221),(1012,11437499272096421175334),(1013,131955221250102),(1014,1012672735531866478068896120864),(1015,18438295717155610491609113),(1016,1121516714007257202),(1025,819742001720664094),(1035,995415377973461106),(1044,15503843343),(1052,8043600154838469697559),(1059,7018337715373481954060030612308060),(1065,104576031409769848825667615),(1070,72543592885137676270034971),(1074,1116992773749678110),(1077,1117024661197946937),(1080,11806479223651947700256),(1081,120405583872089),(1083,120411020378226),(1084,136355549659256),(1085,196819561537571),(1086,33801217365467661710479232388333880489371964375074),(1087,13892935819),(1088,833263249520951440),(1089,1117024659184681049),(1090,10551947470165694996502),(1091,86447346669393529881427990),(1092,113813010899089),(1093,8670902071378999722038),(1094,157783677075488),(1095,3449209),(1096,4464634540573118095392),(1097,8670987639222433071242),(1098,113809252556943),(1099,1777817),(1100,123615100291544634567647238),(1102,8486484160886587252763),(1103,1441220608355901472),(1104,563013732679901276),(1105,3088695),(1106,1062978719844090062),(1107,66527433523256),(1108,792356586586802898517040226336),(1109,14020966716625668972576),(1111,3383611),(1112,131951999713310),(1113,1139547609419415666),(1114,20106683054456612234265351484531294240),(1115,3481959),(1116,12765561280205473407007),(1117,517249969341432039186687935647780430217282),(1118,68725382578205),(1119,1058466873409683663),(1120,116012369920151),(1121,122407096840658888262115334),(1122,1035941174060408946),(1123,409860003831472150),(1124,1049465170840576134),(1126,1878064273109434418),(1127,3547423),(1128,13892722823),(1129,127008761307271),(1130,1080949679992578107),(1131,13892116495),(1132,13288808583),(1133,3506207),(1134,1288079525166702606),(1135,87421308977176),(1136,842271545871089778),(1137,1396182408629731366),(1138,33853797224860848480419874),(1140,68725584363552),(1141,132506789404884),(1142,2629947),(1143,4611951761595084128287),(1144,139104396075240),(1145,136904768422041),(1146,1139547609016713330),(1148,409845160357371918),(1150,932356186828841099),(1151,720662262310920328),(1152,1058466873409249419),(1153,1441182120080048145),(1154,1135026966689980494),(1155,7748434236364347834515),(1156,1134987379708313724),(1157,113809252540446),(1158,37783174879837282938126358),(1159,2547999),(1160,127008761307302),(1161,3416445),(1162,136905573728409),(1163,14315123807345938333762),(1164,129206509420683),(1165,1139547610090455154),(1166,120410080493682),(1167,3416411),(1168,15503843470),(1169,13893181582),(1170,1139547610493419634),(1171,7708236714560222679029069828816948),(1173,96723216208173269390852128),(1175,1121523315976298665),(1176,13208413754460270542886),(1177,9335174026812032729202),(1178,8855274911783164182555),(1179,8633787858466026315806),(1180,8043618172539943247899),(1181,856725236208822013031818412063),(1182,174),(1183,187),(1184,16174620839),(1185,1121528812863643832),(1187,68723436568618),(1188,359),(1189,16174678121),(1190,16174678125),(1191,13892698247),(1192,4612208486565724749856),(1193,3039543),(1194,7969898772231695442056),(1195,837768498281513018),(1196,13892771975),(1197,1695879),(1198,113262180835386),(1199,427411269541433626037819477481425268195334),(1200,517946396431958042),(1202,1139527816330846322),(1203,9298275992726473170974),(1204,1445724207648178236),(1205,1117021357562339383),(1206,13651153631026661179442),(1207,13892706439),(1208,120960977551507),(1209,10551803340134145040398),(1210,129207784136843),(1211,129207314800782),(1212,129207784038539),(1213,113259362263118),(1215,1139547609419292786),(1216,1139543212648317098),(1217,810742502202261534),(1218,1058473471284396146),(1219,131951865495580),(1220,1040451924338589843),(1221,1139544862318485724),(1222,139104597278893),(1223,113262181089338),(1224,1139539913509036205),(1225,13651108582383788974135),(1226,139103053766856),(1227,1139531116342493384),(1228,13893189833),(1229,927827290380279867),(1230,37783396492985339040170016),(1231,131953878761530),(1232,139102986403957),(1235,131956026753114),(1236,11585073225236054728730),(1237,139104597278829),(1238,127007486189710),(1239,1058466323519627465),(1240,132506990731465),(1241,1139547611097555022),(1242,8670987639219748421766),(1244,1139547609688113333),(1245,1058466323049865370),(1246,14020088508102268911676),(1247,127007821783182),(1248,118761148981398),(1249,9298280537014675341427),(1251,14832836808),(1252,14094508182),(1253,8043618185727237677083),(1254,1117025214578606280),(1256,1121515068766765170),(1257,14832787656),(1258,1017933926604423282),(1259,9335137963375833579550),(1260,199027308986435),(1261,9187577558973267247304),(1262,123616834470149993273892898),(1263,1085496717980590253),(1264,1116992772810334265),(1265,139104060407869),(1266,9335174016363585175666),(1267,15089945614031377539106),(1268,13208413748962376736809),(1269,120411019985010),(1270,128658364383439),(1271,9298276030116244635762),(1272,129207314800838),(1273,113259899133976),(1274,1139527814250438770),(1275,16174686377),(1276,8855274888140710928435),(1277,16174686353),(1278,1450151),(1279,68725584314442),(1280,1053963273782313166),(1281,2515308503280075497729613917339700),(1282,7505387856700126030729720984199195),(1283,9003002016999626956948),(1284,9187577553474769535182),(1285,13356005721448725102666),(1286,136349106503759),(1287,34458075586179676921987090),(1288,940931153109909574209830871072),(1289,9187577559522083487950),(1290,1121528811856715921),(1291,950372784697573514),(1292,127007687565462),(1293,136353267449976),(1294,13208413754460270772294),(1295,129207314800775),(1296,74960116142587303669530654),(1297,14497235079),(1298,1139547610761625714),(1299,1121523315976634537),(1300,5903665248452677296264),(1301,1058466322848080019),(1302,1139543211641249949),(1303,127007485976721),(1304,122105197404644304371384354),(1305,9335137998015349252265),(1306,297140974714950986839901093940),(1307,1441220604195176480),(1308,83572548313112),(1309,409860003831472142),(1310,563012082002780192),(1311,9187564043223227007144),(1312,1040455772629491847),(1313,136902620954738),(1314,9187564043225642893426),(1315,1121530463808970968),(1316,15089999657227509891106),(1317,86441553675610017862246425),(1318,129206508986507),(1319,2535581007851665260734022372622370),(1320,1115127104275570395223909618900013957127421958),(1321,12766097209112027160607),(1322,1121516167875862643),(1323,4612231017211802509372),(1324,1139543212648267957),(1325,9335169523761758765171),(1326,15503917263),(1328,563012079787958289),(1329,347),(1330,14315123812294747291714),(1331,1121530461929537689),(1332,9298276030114096889970),(1333,3514715),(1335,7600878292668978028559),(1336,111838108835827811588194388),(1337,132506721837201),(1338,13892698187),(1339,1058466322848276625),(1340,136904701657289),(1341,9150512881256066441231),(1342,75264524642054433703157792),(1343,7600896313666168094752),(1344,960749673774033640112840310822),(1345,63475173277808086433841299),(1346,8855274911783164182576),(1347,13208386729564038815782),(1348,37783175028475312430604314),(1349,1135044011470176487),(1350,1139547610761879752),(1351,1121515066619011186),(1352,138548129792079),(1353,708177872841491411418101317646),(1354,69521278336081311319507059),(1355,12765561280205808680975),(1356,68726724976673),(1357,129208120205519),(1358,277331515939561726011110653986),(1359,9298240006267967209642),(1360,886437612163849164542370693178),(1361,127008090169494),(1362,981903480251269235),(1363,13355924648408021327914),(1364,1085496718316347506),(1365,9298240006267967594703),(1366,14497136663),(1367,1666466560019808338),(1368,8892109854235006476430),(1369,76171514199764863985320051),(1370,9150422813659686715424),(1371,68723436552224),(1372,124806650757288),(1373,1040451375187173491),(1374,1121528812594897041),(1375,931005871798895159290219675704),(1377,1139547611097555175),(1378,118761484599503),(1380,1139544862251368668),(1381,9335174029561348980936),(1382,1139547610493157490),(1383,128107802738802),(1384,136903694680181),(1385,14832779414),(1386,120406859235442),(1387,1139547609687883890),(1388,132506654679185),(1389,7383693401798483610300883088785451),(1390,11437499272096421175318),(1391,9335174026812368273522),(1392,98967590625448),(1393,986388934044049522),(1394,1040451924943077490),(1395,927840490828922958),(1396,139103053611165),(1397,9335137998565105172637),(1398,1666456664415027250),(1399,76171514199764863649734771),(1400,1121520566325100658),(1401,9187518998980884619417),(1402,132506655146185),(1403,109412029908202684592807978),(1404,8634062628074497851506),(1405,32989040082969),(1406,93702598165047054264844328),(1407,517973337956999210),(1408,4612231004563861405727),(1409,1135039612953878729),(1410,544750443145480824945900683408),(1411,14496194583),(1412,1711436585663037499),(1413,104579868404599722252656671),(1414,108203325485551235583762470),(1415,8560329705972183711912),(1416,121510733349021),(1417,986399382491603098),(1418,2292159900726805154420820583661600),(1419,2040025),(1420,136904701452438),(1421,136901546647641),(1422,136905372803284),(1423,517946396499173398),(1424,517946396431818774),(1426,1441184869798633497),(1428,7416311779893550669969),(1430,132503030710305),(1431,1441220604195110944),(1432,9335174029561348972744),(1433,1139539913106366621),(1437,9335137998015014060238),(1438,8670987648569691291822),(1439,129207784562827),(1440,9187311814154826997899),(1443,14020088512500852293692),(1445,14942425704639981224002),(1447,2434178864865948503441732438204450),(1448,15053106169082238533698),(1449,579393721486876025016562384936),(1451,11289920815357093109783),(1452,129207314800655),(1453,252569993078367505851036745734),(1455,1058466873409659027),(1456,1522279352187379730),(1458,4026990623),(1459,136905372786797),(1460,132506654941360),(1461,8670956118424497135763),(1462,432),(1464,4026925088),(1465,117570471175457090184601610),(1466,792729752825872427),(1467,792729751214448679),(1468,315),(1469,32989308665882),(1472,11843327642267988451354),(1473,108211921663782136115421222),(1474,4125806661722910743014263376384913609589063714),(1476,549957784193497929607120731413282958934050),(1478,950361788171845811),(1481,132506990272657),(1483,1139543212648358057),(1484,139104396075057),(1485,1010267275345448851108805279782),(1486,1116992773615460380),(1487,1711436585662898236),(1488,136905372278929),(1489,1121528813869981841),(1492,138554572914812),(1493,1139547609419391129),(1496,9298140900131283918875),(1500,1121528813870317752),(1501,76472675437228434505547921),(1502,7637672708777528352904),(1503,6235720156976579199116),(1504,6309507128873035325576),(1505,309515236398254127625273671714),(1507,66196547657538609962229900),(1508,8080601732130087682126),(1512,16616688715104353277841031299877453839),(1514,1117005969499996217),(1515,131955221282874),(1516,981871590654828571),(1517,1139540462795194525),(1518,1080962878159519856),(1520,594245071879327059109264850984),(1522,102264782405665),(1523,115462009700441),(1526,10604445729),(1527,981883686357368922),(1530,1116994972370542650),(1532,1135043455740772441),(1534,1085497266461556937),(1536,626446022704158281875865084041),(1538,2454448890835900699883448677187600),(1539,10604478497),(1540,113260301500449),(1541,1139531116342124698),(1542,126454441230369),(1543,711649014735487009),(1544,7416311777693990502540),(1545,831929559200759143003972558859),(1546,9335169515515353694236),(1547,16644497528),(1548,203417369329699),(1550,10201727009),(1552,113812742463633),(1556,131955221053473),(1557,119857371365409),(1558,128653464518689),(1559,138554572243023),(1563,6174736416),(1564,159),(1570,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5412e89190ce9 0x2dc069828b01d6 0x97433a428b888e 0x111c05b80d301d6) (w 0x3e646880f884bb 0xa2c05b8c4504ba 0x9740758c0e84bb 0x311405b80f9016e)) (q (w 0x111c14583bf0516 0xf940ca860681f3 0x111c05b80d312b2 0xf920cac8c1077a) (w 0x111c05b8195112a 0x19d4012804a832b 0x23041de836d032a 0xf92025c0b70812))) (q (q (w 0x26ac3d64195888e 0x16a436f89ff0a52 0xea448583e684bb 0xb4c49b842f04ba) (w 0x1e7c3d283ff154a 0x85431f867484bb 0x2dc3d1825d0816 0x12c07c84470886)) (q (w 0x12e22384430492 0x1660c38059180d 0x133c01382750c35 0x3e637786a30f72) (w 0x1e447e804f07ad 0x12c2238260842b 0x65401281f88097 0x652012c04b016e)))) (q (q (q (w 0x9622480250306 0x32c2e1815d0b25 0x5940af843b0202 0x2de20d801c8097) (w 0x2d3a0aec51b11e5 0x5f40ab8b710852 0x25344ec41838bc2 0x65629385a90dbe)) (q (w 0x1e6c357806d0f25 0x1cec1b1836106a2 0x1e6a0cac19504c6 0x65449e42498696) (w 0x2c5c52e4195903a 0x1b7c5b389d884bb 0x2972130c5270b52 0x1404453828b88aa))) (q (q (w 0x98441582dd0ada 0x16a436f89d90a7a 0x1e6a0cac527032a 0xd24404426186a2) (w 0xa76166836c8527 0xabe1a484d51552 0xc7c51b83b1165d 0x1bf433f8619059b)) (q (w 0xd9c15782750b0e 0xd2440483651042 0xd7a157c195104a 0x16d2186c2dd1732) (w 0x1bdc310823f1326 0x2b0c415830d0cee 0x2024157882d0aa2 0x20941b283670692))))) (q (q (q (q (w 0xd9c4c9423f832a 0x65c11f42af86ca 0xd941b1862e847f 0x25e04b82ae8623) (w 0x92411fc23f0fbd 0x207c23b877c8493 0x2e43e889d502ce 0x20b41b6828d0162)) (q (w 0x155c117823114d2 0x7d410b8203039e 0xad41b185b50dd2 0xd44124880909aa) (w 0x8fc3cd8195104a 0x144c4a089848163 0x154426a8a690e22 0x12642a541678aa6))) (q (q (w 0x2c3c475840f103e 0xb240b381cd03fe 0x1544416823b063e 0xd8c1a880b10a7a) (w 0x8fc3cd82b506ca 0x20240ca882509aa 0xa2452e40b18492 0x2c604b80b082cf)) (q (w 0x1e6c058834b1011 0x266458840b1847e 0x65620983bb117e 0xf6c0368a730e75) (w 0x207c3be8195103a 0x29ac33f83110d56 0x1ad434d86af16da 0xd443cd836306c2)))) (q (q (q (w 0x1b628083491012 0xd84036894909d1 0x1b6058882306ce 0x1b20cac31104c1) (w 0x1b63ef8293012e 0x23ca0e6c5ad06d9 0x9c36684e90a02 0xb7416d882b0eba)) (q (w 0x2c4411836706c2 0x35a036c06d05aa 0x9c35a86cd0dc2 0x208c1b3836306c2) (w 0x1b603688250162 0x2022058c1970f35 0x26bc2a04097812e 0x35e20983bb132e))) (q (q (w 0x26ec5158b110295 0x104c4f5854107e2 0x298c188414b82d6 0x52c0ffc81f03eb) (w 0x52e3ef83491012 0xc4210bc3490fbd 0x2ec0ff422f94d6 0x135c10b81ff9012)) (q (w 0x7fa0a5c2b50296 0x1f7c15a84d70692 0x7d4349881e83ff 0x52c0ff82171012) (w 0x25a0a5c7df04c2 0x52e0a58097842e 0x209c0a583ed1039 0xc5c5ed414b80da)))))) (q (q (q (q (q (w 0x65c35581450efa 0x1f7c16e83510f36 0x2c42b28b7083eb 0x20ac5128351062e) (w 0x1b844ec853d03ea 0x20245b686b50cfe 0x1b441387df042e 0x2024117879a8163)) (q (w 0x7d61a483510d5e 0x29ac0ca80bb103d 0xd2440484d50d5e 0xad43ef814b012e) (w 0x2c40fa881e8297 0x1ad43708a0b105a 0xd8c04b814b104a 0x1f7c036882706ce))) (q (q (w 0x1b41a687f480db 0x129c565406d8fbe 0x2c658b81f2812f 0x16a20a5c4551421) (w 0x285c2464195919a 0x78e0f1893c83eb 0x7fe037812302e9 0x17ea10bc01d0161)) (q (w 0x15e2117c437095a 0x161a0c9c2570326 0x5d2118c4e904ce 0xe74246423f911a) (w 0x10543e642498812 0x986204836c84af 0x99e1b68409132d 0x2312146c6e506d9)))) (q (q (q (w 0xa4e20b845306f2 0x31a157c3bb1239 0x98456940c7881a 0xc4603686e28593) (w 0x280a196c31908ae 0xd860368497092a 0x2a8a0ccc1990e25 0x20521b1c36d0476)) (q (w 0x21bc400886d10e2 0xd9e205844c86cb 0x173a1b1c23b06c6 0xe4628384e90722) (w 0xfac0ff8b7314c9 0x1b43578c370c2e 0xb541d0886a8737 0xafc4878172877f))) (q (q (w 0x8ae367822a8787 0xaa1e6c41f08f5 0x55a1eeca5d08d6 0x2f444b943df8616) (w 0x185c138821f03da 0x2dec34f83df150a 0x21443e586af0e02 0xc2c3c488150f4e)) (q (w 0x23121f3c06d0316 0x2e405984c30bea 0xf7c15c8b7a8167 0x2e618588150e02) (w 0x44449e834d1002 0x4e40c587a7028e 0x3c43e641478282 0xb840c8854681e3))))) (q (q (q (q (w 0x124c22a846710da 0x21b444185468317 0x1da443682e10926 0xfc60c887a687bf) (w 0x23d42fe814910dd 0xf1429383f107be 0xe3c0c5837d106e 0x164c2cb843906da)) (q (w 0x38c05a87a70ed2 0x21440048ad501de 0x10640a3848d0926 0x1e9a0a4c80100da) (w 0xe3e61c818b832e 0x5260a4814715c5 0xf1604e80391621 0x14004819f0f99))) (q (q (w 0xf9a002c147017a 0x2c4424640bd926a 0x5c0cb8548833f 0x143401386130586) (w 0x1f2c16c82d70c12 0x1b440a87a710a2 0x218c1028275163e 0xc1c18288151376)) (q (w 0x52413a80d316f2 0x302c437831f1872 0xf7e40a8147082a 0xb6c06c818f1219) (w 0xf7c05f80c50ed2 0x30e43d388150292 0x1054605886f000a 0x27c61c80bd028e)))) (q (q (q (w 0x311440040bf8292 0x38c56940bf817e 0x24f41a480be831f 0x51c00480f0817f) (w 0x1c740cf40f1882a 0x1e2416a82e110da 0x1da406c81890d02 0x9d435786170f4e)) (q (w 0x31405e41899002 0x27c0788189120e 0x52449f8815028e 0x1661c8415000a) (w 0x61205ec25f0e25 0x662040c1a90102 0xc5c08d40f185b6 0x1c8c13a83c2828f))) (q (q (w 0x2b6c5534149902a 0x1846084189875e 0xd820cfc0830356 0x132c19d8299072e) (w 0x223c35c85d30baa 0x5cc1e186370c66 0x1a840ff8c128353 0x1254532868716e6)) (q (w 0x225c226425f80da 0x3643b4841701a6 0x14422886d0352 0x200461c87a710a2) (w 0x65c622886b188a 0x11320d4cc390f4e 0x1154441829981c6 0x11fa0d4c4170352))))))) (q (q (q (q (q (q (w 0x18d4507891f0792 0x117424c817308fa 0x1da4437819108b2 0x34c05a80e311ea) (w 0x214404f8455089a 0x105c61c87a7108a 0x2b5a04fc1a9000a 0xcec249886f028e)) (q (w 0x5cc31986b90996 0xa6205ac19101b2 0x27c05a876908d6 0x311440084170352) (w 0x30e43d38005108a 0x51e20b8906813f 0x1832000c06d0001 0x1b4307419180da))) (q (q (w 0xcee03683688353 0x245a1b0c06d0d15 0x1b4346436980da 0xf260368600872f) (w 0x22ea1efc06d0c09 0x1b451a43e780da 0x103e0368a4e87e3 0x226220cc06d1185)) (q (w 0x1b4394441f80da 0x10de03686ea8853 0x2d4221dc06d1695 0x1b45b9444380da) (w 0x1166036850c888f 0x9f222ec06d0bc9 0x1b4097427d80da 0xd60368034825f)))) (q (q (q (w 0x1bca23bc06d0a9d 0x1b4528447b80da 0x4e036801288fb 0x11821e9c06d07a5) (w 0x1b4341446180da 0x125e036861e890b 0xaa2113c06d044d 0x1b414d42a980da)) (q (w 0x5fe036817e8537 0xfe2252c06d1169 0x1b45e143f980da 0x12b6036895e894f) (w 0x2c52274c06d14c9 0x2d5c160406d80da 0x21e043893c89df 0x24e210dc3490435))) (q (q (w 0x634242434982d6 0xef404383e2831b 0xef608a869e810f 0x1ffc409887110cd) (w 0x2d7c4da448590d2 0x25c404381c1010e 0x13ee209848c89e3 0x1eb2283c3c906d1)) (q (w 0x2524543450d832e 0x14e6094803a8a37 0x15e419782e50c11 0x17f433b889f16e2) (w 0xa1e1d982868a8f 0xc64304844709e9 0xece3e58851102a 0x13d61828047060d))))) (q (q (q (q (w 0x43406280330d81 0x1c022a5c1ab0216 0xd722a7cb7b0572 0x1bec43e435d9702) (w 0x15e4267831b116e 0x2adc5b886b5004e 0x1f2c428886301ea 0xb6c06c81488adb)) (q (w 0xc6c02186528b37 0x9d45bd89611476 0x11f22cfc2d705b2 0x19dc3348207085a) (w 0x17f45b689611476 0x214442d856d0b6b 0xf4a2e1c8630f96 0x170c1ee88370b6a))) (q (q (w 0x136c43187cb10a2 0x16d418d81568b6b 0x3742cd8769108a 0x16d640a87230292) (w 0x173e39184451029 0xf4034854b0e8d 0x5cc069844708d6 0x152e2c587cb02ea)) (q (w 0xb5416c886b0c12 0x1c8c15a87cb10a2 0xc6c18c859b0ed2 0x162e40a85cf0616) (w 0x1f2c30487230a95 0x28ea2a5c30b10a2 0x2ba452a883700de 0x5242da84471666)))) (q (q (q (w 0x174e42288150f96 0x11bc05b8a5d09ad 0x1c7c57485930b22 0x259456b85ab0c4a) (w 0xbcc5ee85d3013e 0x1c8c15a854b05e2 0x21443e58609062e 0x205418f886f0616)) (q (w 0x124c5298592816f 0x2b5c2d5891f0e3e 0x166c31a809f0742 0x21bc05b87691496) (w 0xad440a830b063e 0x2de18b88450e46 0xc2e492897f0a41 0x13c2237c3c90c11))) (q (q (w 0x1e62278ca1f0776 0x11b40874521832e 0x27e4400410f85e6 0xb8406c83c28a97) (w 0x1646021849685c3 0x512170c27505c1 0x13a22c9c9a911da 0x185c0ff83eb088e)) (q (w 0x13a624c87d710ae 0x89a2cdc7e10ba1 0x30dc5b28b710c62 0xed40d4422791b6) (w 0x11fc00a8403072e 0x23e438084910e4e 0x45e3578a6b022e 0x4ae0ba80710255)))))) (q (q (q (q (q (w 0x4aa1dac3ed10a1 0x97e380817504be 0x1c4070c3df01c1 0x100e0ff86b3110a) (w 0x111c1cd845706d1 0x11fe357861703fe 0xfa41f583ed04bd 0x97e3578a6b0c2e)) (q (w 0xc6418d81e904b1 0x174e0a280f511c6 0x178607580330559 0x27422f2c41516d5) (w 0x2443f445f588c6 0x17ee0928a888123 0x27aa300c46b1755 0x252c4534605912e))) (q (q (w 0x431380de8c0f 0x1c1c089548c1b 0x252003c06106da 0x1e540c380330052) (w 0xa661c8bed1872 0x43408480cd000d 0x3ac3ca80330bc2 0x30e40c3802902b6)) (q (w 0x2fb444b8c39180e 0x4e424540079872 0x1c646074029882a 0xa660380070052) (w 0x24f2019c05d1279 0x17c0c3809500ee 0x1e545f68b110072 0x301c0038c0f0052)))) (q (q (q (w 0x1de44b823280bb 0x17407180c51622 0x1e546038bed0052 0x4e43b5850c8053) (w 0xf5a02ecc07082a 0x17c02c8055019a 0x1742868c0f0956 0x301c5f68007030e)) (q (w 0xd1202cc0290f2a 0x17c13681650196 0x1545e383d680bb 0x301c5f6818700be) (w 0x2ca458841098f2a 0x58c153814c87af 0x31420a890707ae 0x1c0c38109181e))) (q (q (w 0x178c3ca8c0717da 0x4f409c8c0e8213 0x301c01480590212 0x50412b4029800e) (w 0xdbc018405981de 0x39407c40ef87b6 0x3bc1d48b131126 0xffc0dd86af0d3a)) (q (w 0x6143e687bd00ce 0x1d5c46f83510102 0x68405d843d001e 0x1c0e0834f0346) (w 0x3e014818700b2 0x25e417b88810ab5 0xe7c26c810d0e7a 0x1b3c01889c306fe))))) (q (q (q (q (w 0x10240428b1308d2 0x6143e6813300aa 0x21c073834f15aa 0x2c82018c18706a2) (w 0x1d5c60e813301a6 0x2b941d180948103 0x3a42548b1109ae 0x10f404084fb0176)) (q (w 0x2f941a7807500be 0x61c0078031183a 0x1d4362400f8052 0x56c39680e7030a) (w 0x61c02c8007001e 0x4d4362400f8052 0xa402c800f0286 0x27241b6400f800e))) (q (q (w 0xc60b688748053 0x1662228357163d 0x1d61a0833f0015 0x1122040c46b03e5) (w 0x20c49e40858816 0x3be10d893c81cf 0x303c084c7b106d9 0xa72099c00710fe)) (q (w 0x14f429b8c2d099e 0x4cc125824d0ad2 0x24c450e81d3099a 0xdbc10d818b0a06) (w 0x17f4378808307ca 0xdd43ca80270d9a 0xd4a099cc39181a 0x113209acc39188a)))) (q (q (q (w 0x4cc09a413d882e 0x2ef447f8c0e8267 0x61c60381330072 0x2fb461c8795000e) (w 0x166458441339872 0x14f426c88a4826b 0x17f438a850d026a 0x148400783750266)) (q (w 0xd3421e41419872 0x160c13a8143927a 0x16a437c8c2d099e 0x14340a083750b32) (w 0x50661c8521181a 0x30220a6c611072d 0x62c61c813307da 0xdac4e641639872))) (q (q (w 0xebc294853d14b6 0x1f459d8c2d099e 0x16a436f8c2b09b2 0x5040b18c09181a) (w 0x1f60998c39001e 0x1720a0c0e31189 0x7ec028800b1776 0x43404e8095055a)) (q (w 0x225c228838d073e 0x17c007801d030e 0x4cc0ad8141181e 0x1e5403e8c07000e) (w 0x96c49e41639872 0x32c0b6c101013a 0xf640bc418580be 0xffc240849106e2)))))))) (q (q (q (q (q (q (q (w 0x6863578a6b1856 0x1d40d0810503bd 0x14404a80370072 0x6140b081690222) (w 0x303c02f816301a6 0x1c0c387951812 0x3c00e8c39180e 0x4cc0ad807d0282)) (q (w 0x62c2cb88a080fb 0x2ba4558850d13b6 0x30b401b80390016 0x61c03c8a4d177a) (w 0x124c3ca8c0717da 0x303c071813c80f3 0x1c00e8a8f00f2 0x32082cbed08d6))) (q (q (w 0x1ec40858abd05e2 0x4ce23580e3018a 0xf842dd82f11229 0x4cc6078a4d00f2) (w 0x295457483a71742 0x11ac3ca8c07000e 0x1e6082818717da 0x3b416a8b1f0879)) (q (w 0x232454a85df01a6 0xe7401c8aa511fe 0x1c08280790962 0x2fb42358795180e) (w 0xb444794079830e 0x10f458f82d5066e 0x1c54a80d301da 0x8cc176410588d6)))) (q (q (q (w 0x38c06287b1090e 0x1e546038007020a 0xc8a082cbed08d6 0x113422882d306de) (w 0xac403a83448267 0x40c0808915009a 0x133c01386cd0266 0x2ef404c8c2d006e)) (q (w 0x303c0fc805f149a 0x1c0828a550212 0x11ac6068795180e 0x61c290807917da) (w 0x40e0078c3900fa 0xd140b480cd06d9 0x17c5de80990072 0x2fb40c38c0f03f2))) (q (q (w 0x422082c795180e 0x262099c0e30526 0x134136834500a2 0x61c0c2413d80be) (w 0x254028805c82b7 0xe341cf805d813a 0x17c09e815b08a2 0x2a3c0998c0f020a)) (q (w 0x1c03c810303e6 0x14843ca8c07001e 0x30e40c38bed08d6 0x17c02e407980fa) (w 0x1f6222843c80bb 0x1ec4071807706d9 0x301c61c8795018a 0xa4403e40779872))))) (q (q (q (q (w 0x1c941ba407d8be2 0x30ac092807d0207 0x1434290831f0926 0x297400e8abb15d2) (w 0x30e46038079001e 0xdd42bb830e80fb 0x148418f807d0e4a 0x2aec574850d0926)) (q (w 0x1e40078a5d003a 0x2bca03ecc39180e 0x33420d410585de 0xc5c0698169089a) (w 0x1660c3844500b2 0x106c02e81010899 0x9b40b280cd00ea 0x41421e80590222))) (q (q (w 0x148400781870262 0x1c03b8c0f00be 0x1e403e8795180e 0x6c306405d9872) (w 0x2b7409281270366 0x9d416e805911c6 0xf429080fb087a 0x1c03b8c0f00be)) (q (w 0x19a403e8795180e 0x30e40078c2b16da 0xaac03a813c80b3 0x106c066810b009a) (w 0x61c07682eb089a 0x303c3ca8c07001e 0x1f40038c3900ee 0x17402c837480eb)))) (q (q (q (w 0x21202cc0751872 0xaac085836d140e 0xe411a800b0562 0x14404a8099006e) (w 0x3c0c38161009a 0x1c03b8c0f00be 0x1f461c8795180e 0x61c0b6400f80b2)) (q (w 0x1c03b8c0f00be 0x301c00780cb0f2a 0x7ec08640519872 0x114202cc037013a) (w 0x1e4028805d8eaa 0x30e4603800f019a 0x14601c836c801f 0x30e45f68897001d))) (q (q (w 0xe402a8a28801f 0x24740c78b11181e 0x61c09f841309f6 0x1e546038bed000e) (w 0x3140a34039801e 0x1c60788e1026e 0x1d66038bed001e 0xca02cc18500b1)) (q (w 0x3c60380750276 0xcd40af40338f2a 0x2efc00540778196 0x17c03b820f00a6) (w 0x301c03a813b0f2a 0x14e0c3800f17da 0x74066870d0429 0x2c19c816502be)))))) (q (q (q (q (q (w 0x14c0198055177e 0x1d409d805f00ee 0x2fb400781870072 0xc52019c795180e) (w 0x83c01cc347051e 0xce41218c0f0276 0x1c0c381cf00c2 0x1e546038bed001e)) (q (w 0x1dc01c40538066 0x2fb201cc187001e 0x124c0814055912e 0xdc0c383ad021e) (w 0x143402c879517da 0xe418b833d00aa 0xcc00480530016 0x301c09d80770f2a))) (q (q (w 0x2f040c3800f17da 0x4ec03b800b006e 0x301c5f6800f030e 0x41a005c0530f2a) (w 0x1dc0068037078e 0x61c0058c0f026e 0x301c5f6800f000e 0x31a005c0530f2a)) (q (w 0xdc1b6800d0502 0x4dc07180c50466 0x17c607889711fe 0x301c3ca80530016) (w 0x3c003818717da 0xe92003c00f0696 0xfc2005c2d511e6 0x172c45583eb084a)))) (q (q (q (w 0x12644748b9f1512 0x16a44898727063e 0x218a006c5fd0cee 0x5ec22940338ae6) (w 0x30e4616403788a2 0x1c0458384908073 0x231c1f4847e80a7 0x166038841e80ab)) (q (w 0xca02fc0d313d5 0x9342e885010ace 0x2bd44e98ad28067 0x34c27588590bee) (w 0x136c47182c10af6 0x9c3668b6d0cd2 0x166443485c70b2e 0x12941fa825880c3))) (q (q (w 0xc44431806103d2 0x89401985c70b3a 0x115c4958157062e 0x19dc15a884f0f8e) (w 0xce2e285fd0e0e 0x5e00b80190505 0x11e023804901ed 0x7cc49285151329)) (q (w 0x1860ed893c8093 0x4a03ac31f15f5 0x8c61b40138082 0x1de1f483608047) (w 0x188203cc4d51675 0x11c0ba407d93f6 0x185c33b8012808f 0x1c042a481fd0c52))))) (q (q (q (q (w 0x20fc3fc86af0bfa 0x1a941b440138f7e 0x256474876e810b 0x2b7404cc3550761) (w 0xec131872e813b 0x3163ce830f07de 0xf7c037812102f1 0xb0c16f81d90c9a)) (q (w 0x2db4334827515ba 0x175445187e8818f 0x93430340cb8a02 0x219410487a6819b) (w 0xf2436940ed8f56 0x17f433b82cc8203 0x60a081c5a90cda 0xdc451e4105863e))) (q (q (w 0x1d2a085c7ad020f 0x43640c87ab0b46 0x1fcc3ff81051001 0xf12087c7fb0f66) (w 0x10ac57e41278356 0x4ce51087ac8263 0x4de26881a90d91 0x1fcc3bc818d0ff1)) (q (w 0x1e3209dc7fb0f66 0x9d43b987830ba6 0x19fc54b85250936 0x164a09ecb6d0cd2) (w 0x20344248781063a 0x13041a6813b027a 0x24f448f861702ea 0x301c2af85a90d5e)))) (q (q (q (w 0x66209ec34902d6 0x214c3c3413f85ce 0x149424a849b080e 0x7fc0008a970d4e) (w 0x1b7c30b85dd02ea 0x1abc06e80db123e 0x5ac60387010b52 0xd8a0a3c13b0692)) (q (w 0xd24380815b81a6 0x19fc18e814482c3 0x2db440688490f02 0x301c09d8161028e) (w 0x4ee622813d02d6 0x141a09ec55115d5 0x181c2a4845700e2 0x15e41f5824d08fe))) (q (q (w 0x203c3db85891032 0x49408f89cb07d2 0x51e357861703fe 0x58651686f51571) (w 0x58457482891575 0x5862a88b3b1466 0x20643f983eb08fd 0xe6a0b1c3e9101e)) (q (w 0x21544028165898a 0x1ffc585844c82d3 0x624427416d80ae 0x11fc0bcc6e709ba) (w 0x5a41f5816d088e 0x7fc1f48a9702c6 0x34c357861702ea 0x174a0bdc5dd0e02))))))) (q (q (q (q (q (q (w 0x5840bd418584ea 0xf542af85e3028e 0xd342d486df123e 0xcbc2cd41618276) (w 0x227c2bc83eb02f7 0x162440c81450b32 0x4944e58bb10f6e 0x17f43838b6d0cfe)) (q (w 0x12642748806830f 0x185c0ba8701152e 0x5840c3818b8d5e 0x16a448f855f09ca) (w 0xfbc2e94161869a 0x21243fc8275030f 0x5843df883f101a 0x19a433f855f069a))) (q (q (w 0x58649e800716da 0xda41d786150791 0x185c0ff87fb0ffe 0x111c0bc418d8d5e) (w 0x12541f5818d00aa 0x17741f48a9702d2 0x5d4038870103fe 0x58c0b4c6af0c2e)) (q (w 0x157c1a681470e02 0x1b7c2ee891f0bc6 0xf540b080790b52 0xd340a34079927a) (w 0x16a448f834d0316 0x1e6003893d00f2 0x34c22a896500b9 0x9341c38607062e)))) (q (q (q (w 0x1fe407a82dd028a 0x20346228b6d0cfe 0x1e40b58c2b1092 0x1fe202ec13b02c2) (w 0xc7c33f8145188a 0x212402e884b16da 0x5ac03c8c2b101a 0x1e61a687f280bb)) (q (w 0x26a209dcb9314dd 0x5864028875063e 0x164a0bcc7fb0b29 0xc343fb418b863e) (w 0x19fc02e81671076 0x11f20b3cc4516da 0x37418d81e9040e 0x164c07a89610fd2))) (q (q (w 0x1fdc5ea88c71476 0x202c11c883b106a 0x19a40b588310f76 0x59c4f6818d96da) (w 0x20f20ccc05d188a 0x202c41d87f710e2 0x16242ff881a8343 0x20a451d41a39032)) (q (w 0x297422a81a3039f 0x31145b6867f0342 0x28c20ccc05d0332 0x64407f862b0636) (w 0x79401040ff8792 0x55c18b896506da 0x6646228bd514fe 0xa5c13e402180ba))))) (q (q (q (q (w 0x1c04340806900d6 0x27b2035c1570a92 0x840ecca5d0476 0x2f540ab40218332) (w 0x202c41e831f188a 0x1d6a010c02100ba 0x6640ec41db912e 0x74c06540218042)) (q (w 0x2974488840108aa 0x20bc0b384db0197 0x1fe442482dd00ba 0x59e010880d188a) (w 0x212c18f828b0625 0x203402e882f02ce 0x212462287f905ba 0x76441741678042))) (q (q (w 0x860b3802100ba 0x174077816b1811 0x86010816b0f2a 0x95402ec4470c11) (w 0x231c18d83190086 0x2dec36e83d31476 0x1f4c402886d04ea 0xe6a0b3c12510aa)) (q (w 0x13202ac05508b6 0x2aec084841b0866 0x522026c1ab089a 0x1f2c428886b00aa) (w 0xfb401081671002 0x2ba4026897a8213 0x20f422a80d31576 0xf0c3af83171336)))) (q (q (q (w 0xb842c9818b0412 0x20ec3fb8bd504ea 0x4940b58109106e 0x4260108c4517ae) (w 0x269a026c3170099 0x2052084c0210212 0x5260848021039e 0x66640c85890411)) (q (w 0x42452e8455039e 0x6620a4c149188a 0xa2c10441d98516 0x212442287f905ba) (w 0x311408480210292 0x1544634109832e 0x20dc62288010293 0x211442887cb102a))) (q (q (w 0xe5a0f2c02110da 0xfb40f241f993ba 0x20d425f8496841f 0x56c06d8a0f14d6) (w 0x1c9c3578193002a 0x1eec4188a3b118e 0x82422d84571016 0x8e441d87f717aa)) (q (w 0x794622816b041e 0x42601089a70212 0x42401081d91029 0x73c084415b988a) (w 0x28bc39f415b82b6 0x1fe416e8193127a 0x31140ad8849108a 0x860cb80210212)))))) (q (q (q (q (q (w 0x1dec19884a30e49 0x74453841099036 0x142c21d86d882b7 0x15e44f08bd4839f) (w 0x15c41268c4503b3 0x3d440341e58aa2 0x856506820f956e 0x85610a820f1075)) (q (w 0x185c0bfc44702fd 0x26416b866f0c12 0x195210dc253049e 0x374105c20b0322) (w 0x47410d890d11de 0x9d4127810d0242 0x20143a58a7b10ea 0x4360b588550fa6))) (q (q (w 0x193c5c4895315f9 0x8ce62287348437 0x6d410f843b0435 0x254426f81f10732) (w 0xb7444888ef0626 0xc7c2cc823304ea 0x85408684e51522 0x149c622898f03ca)) (q (w 0x856081883c821b 0x149c08688310fee 0x4360f2898f188a 0x296413280a112ad) (w 0x15442ab89b1132a 0x79607a88188143 0x1c1c22d832b02f5 0x1edc2fe81a302ae)))) (q (q (q (w 0x206440d85990b12 0x116c0f881ce82f7 0x166418989511122 0x2840bd81e4839f) (w 0x157c01084e50fe6 0x10ea050c10d188a 0x161c0e886c707d6 0x149c249848d07fe)) (q (w 0x88c1f5843682f7 0x16842f48665084a 0x244c18283e902f6 0x19e408888af0dee) (w 0x149c597835d0cee 0x40a0bdc31f04ea 0x201443a88550a4e 0x1b1c353815a83cb))) (q (q (w 0xfac24f843b0676 0x1bdc4898b4707d2 0x16643fd86770cf2 0x96411485d682b7) (w 0x227c5978a3703da 0x201c18f859902b6 0x11cc27287fb0f66 0x7d4589415b8a4e)) (q (w 0x55418441f59202 0x2c440fa8111047e 0x74c069878f0456 0x22bc4718add0f92) (w 0x9d41af8677029e 0x7a4048423385ba 0x157c18d831904b2 0x215c3eb82dd0126))))) (q (q (q (q (w 0x87c0c8821a8123 0x2b74182801b03d2 0x19dc0a788af11c6 0x48408e8091028a) (w 0xb7413a852709ca 0x82a048c8570fae 0x19b40ba830900de 0x1fa433386630c2e)) (q (w 0x36c06e825903d2 0x164c1e1831b0632 0x1f5c42b82330122 0x98c049855f0a4e) (w 0x24616e8275127a 0x116c26f81a90885 0x48408e81b501ba 0x2434189889112a2))) (q (q (w 0xc7c2cc818b11de 0x56c13a82dd0122 0x24c050807d03ca 0x842af8c45021a) (w 0x116c25084208123 0x254409080dd12da 0x62c48686f70626 0x20f433b8275063e)) (q (w 0x6843fb8bd509ce 0x79404888310f76 0x311408680a100fa 0x55a048cbd700fb) (w 0x1be404c8b850632 0x16a412882550c32 0x21b413a83d316da 0x24e42a87d3100a)))) (q (q (q (w 0x107c36481d10329 0x24041ff86c10022 0x44449a8c0b0956 0x143e5852702d6) (w 0x1b041c588d88143 0x23543b484ab1202 0x2004050859305c2 0x24c01080050a96)) (q (w 0xfb427285270bc6 0x24e048807d188a 0x8ac2558bc903e9 0x74c069877f02de) (w 0x22bc3f48add0f92 0x29c2050c275029e 0x2bf433186f91342 0x191c32586a503a2))) (q (q (w 0xc644cd86090956 0x5141288255062e 0x115c050867706be 0x2f5413a820908aa) (w 0x20ec49e834d0fee 0x24c41b88310f76 0x84293847309ca 0x21d2049c09100fa)) (q (w 0x28642a88050206 0x21bc0bd831f039d 0x284428880110d6 0x139462283ed0a4e) (w 0x24c048807d0042 0xd3408187f680fb 0x1f4418883d127a 0x1f604885270126))))))))) (q (q (q (q (q (q (q (q (w 0xc6c18c82550261 0x1bc038847c8123 0xf4c2a4825104aa 0x8462280ba8127) (w 0x8203ec07d09aa 0x13c203ec07d1536 0x154452d410d932a 0x47403880c682b7)) (q (w 0x1f60cb807c818f 0x20640848af51329 0x1c94403410989b6 0x2e7408a89a902c2) (w 0xcc45b681570c32 0x42457a816f932a 0x84249807d09b6 0x31c3bc4109988a))) (q (q (w 0x152460c878d0efe 0x34c1ff84bb0e02 0x1abc30b84510892 0x5ba063c0270df6) (w 0x132c22a80c706fe 0x4245eb85fd0d72 0x124c01084e5188a 0x1f426d8af4818f)) (q (w 0x136c1bf81e08213 0x6841f6836482df 0x4240b785fd0cee 0x8406384ab1622) (w 0x1232063c19700fa 0x9d43e4410984c2 0x5be40c88050f1a 0x136c57a82611401)))) (q (q (q (w 0x31e03e80c70042 0x201c3eb88570309 0xc640f4813082f7 0x3d40a287e90636) (w 0x2144400886b0a96 0x184c2fe86770f96 0x13941f68185804e 0xd7c13a80908317)) (q (w 0x1eec5ea87f716ca 0x17f433b818b1062 0x13940c280270c26 0x2460488144830b) (w 0x311443c818517ad 0xaa2063c197018e 0xfa41f5839708ae 0x34c4c486d6830b))) (q (q (w 0x74c06882c31482 0x21c20089110a26 0x81418240d1900a 0x9d430980d08317) (w 0x20646228805004e 0x34603e84db0042 0x229c112859d11c9 0x162407a81450d5a)) (q (w 0x13943db828b0fe6 0x15c16e80ca832b 0x31140ca84db14ba 0x157c0688b6d0cfe) (w 0x136c01580c700fa 0xae0cb80c700fa 0x45418e854f0d55 0x15c2063c5fd0cee))))) (q (q (q (q (w 0x32e20984ab0a3a 0x13ec57c804f024d 0x153c2578111123a 0x32c43a831f146e) (w 0x9342fe86771436 0x20ec42a87d307a6 0xac01080c70f1a 0x201440c816b06ea)) (q (w 0x34643c807d188a 0x1c04249811109f5 0x115450c80d3186e 0x3440108a5d0826) (w 0x346015816b06ea 0x1dd40df81c10985 0x49e20984ab0e0a 0x9345b489951401))) (q (q (w 0x6563f9841301ea 0x7a432f84ef11c5 0x1afc3098259030a 0x9c1f7832b044a) (w 0x206c07a8b6511b6 0x1edc407855f032a 0x1f42c487f31016 0xac0108c4501a2)) (q (w 0x32c302874e832b 0x31c12680d301b2 0xc16e80f5070e 0x11543f088a6837f) (w 0x27ac41e87d707d6 0x894069831f0632 0xb74107838716ca 0x3740bb41cf8006)))) (q (q (q (w 0x13940df81ce83a3 0xac01081950abe 0x2f5c0cacc4501a2 0x82409380b8837f) (w 0x114c22a81110716 0xe1c06989eb15aa 0x6fc00182dd0826 0x3114068802b0042)) (q (w 0x17a05cc07d032a 0xb74104838708aa 0x2e45eb8003039e 0x344015802109ca) (w 0x17e0cb8195188a 0x2e631e89590381 0x74c26586610581 0x2b3c27d86030926))) (q (q (w 0xb7450c80d30172 0x2974001841308aa 0x311402f80870176 0x65c010802b01a2) (w 0x152402c87008043 0x37406d81a88057 0x20c4df40598056 0x21ac16e803080bf)) (q (w 0x203449d880a8063 0x34662287f28173 0x1fe43fb89cb02d1 0x29ac36f80d1188a) (w 0x136459d86af0b52 0x49e2af85e30042 0x8426c834d0b79 0x6a618e83bc832b)))))) (q (q (q (q (q (w 0xc5c60581110d3d 0x56c4c585f90862 0x6540d487790956 0x16f44c0820300f2) (w 0x49c01084d90aa2 0x87c2608c0480f3 0x45435583210352 0x17f433b87790fc6)) (q (w 0x2db430c86af0c2e 0x1ecc40287fb0fee 0xb94180847a82b7 0xc5c29e8b6515fe) (w 0x9c42cb85f70be6 0xffc2c3858104f2 0x16cc0ad84ab1402 0x1fec40287b30ffe))) (q (q (w 0x1bec0688c450ffa 0x840938079004e 0x98c0ec40798abe 0x1e415a8621049a) (w 0x49e01084d90b7a 0x6d43c087830291 0x26a44b080c71336 0xad41a480b902de)) (q (w 0x2db430c86af14d6 0x1a0410f86728173 0x3d40a28af713d2 0x1624408851102c6) (w 0x1edc40588191026 0x19dc15a880d101e 0x1b7c01386cd0bfa 0x2e40a980210b52)))) (q (q (q (w 0x29ac09281688173 0x61c42441498d5e 0xad40a487bf107e 0x9c30985fd0cee) (w 0x634417414984ea 0xad405c814902b7 0x71205cc5a90dbe 0x160a03bc32900ee)) (q (w 0x526199859d052e 0x27a4112845700ee 0x3d40a283eb0046 0x20642c488110a22) (w 0x178c40787b71016 0x1b342fe8677056a 0x11ba03bc0270df6 0x7540eb828701b6))) (q (q (w 0x133c1c383190636 0x1e0c5ce814511c6 0x5bc3c287870ee6 0x184c2fe8677056a) (w 0x9d45b68619004e 0x133c42f4187818e 0xc5c0ab814512d6 0x161c2c285970bee)) (q (w 0x17f433b8a0107fe 0x1dfa0c6c0270df6 0x31c0c684ab030e 0x1b7c05c807704ea) (w 0x8403c81270b52 0x260203bc55f0bc6 0x8426c85bd09e6 0x149408b877a80f3))))) (q (q (q (q (w 0x45e40687b7101e 0x116c08b81530291 0x934112860708ae 0x162407a89e9028a) (w 0x203c2f18c450fe6 0x144440888130f6e 0x1b3440c8b6d0cfe 0x8403c80270df6)) (q (w 0x49e4cc8266822f 0x14f429481498752 0x1fcc07a824d0ae2 0x16a436f8117188a) (w 0x8440c88130a22 0x11da08bc07900ee 0x5407b85290c2a 0x1b7c53a88c71476))) (q (q (w 0x61e2d4872700ce 0x219c0928a3b099e 0x157c010884910be 0x16cc0c387c0831b) (w 0x31143fc89cb0ffe 0x157c2f1802102d6 0x61e08b807900ee 0x25840338b751279)) (q (w 0x6fe0928a3b032b 0x46426785c70461 0x115401981bf1082 0x34c471860703a6) (w 0x184c36686fb049a 0x9d401380f5070e 0x178c010818d05ba 0x45c0c3807900ee)))) (q (q (q (w 0x45460a848e830f 0x278c0ab418d8222 0x20140b7887d0956 0x14a460b82050a7a) (w 0x186436f814901ee 0x2db42d486cd0df6 0x217c43384cf004e 0x178c01088550fa6)) (q (w 0x31143ff41cf8abe 0x112c1ff8a0483b3 0x34c62280570b66 0x1c341f2806702ee) (w 0x1abc30b81110e92 0x3820f0c0270df6 0x4fe3e4813f04f2 0x12ac2f986f50b7d))) (q (q (w 0x81c29e813f0ef2 0x31142d980f70a52 0x1c040ba80d3002a 0x185c2fe867703c2) (w 0x8445b686190d5e 0x110209fc14903b2 0xea4294852d040e 0xcc06d853d024e)) (q (w 0xe1c00d81e90ae2 0x93418c831b0046 0x3d40a282dd11c6 0x184c36f813f04ea) (w 0x17f401385a90cee 0x45c0c381cf0042 0xc4203bc07700f2 0x3d455f84570b3a))))))) (q (q (q (q (q (q (w 0x1e63f985890332 0x20542fe8707188a 0x8440787b71032 0x3114402411780ee) (w 0x4fe0b5885c824f 0x52649e834d0fd5 0x59c41d418780ee 0x5544b041679092)) (q (w 0x9340e9813f02ea 0x24f40b380f511c6 0x1dc0c382b504ea 0x9c30986af0c2e) (w 0x10c18d820a827f 0x20144b0844501b6 0x49451d8015188a 0x5ac3e98849110e))) (q (q (w 0x1b520aac6af0c2e 0x12542bf857d0722 0x10c45c84810dba 0x29ac2fe8707008a) (w 0x59e01386cd0d5e 0x185430e86890771 0x59c039c49700e6 0x231c39383fb002a)) (q (w 0x272c40085031476 0x1ff43fd87b30ff2 0x20fc30441678042 0x5d20c3c12508b2) (w 0x6c0f48187032a 0xc6418d81d30366 0x514471824d070e 0x59c13a80f505ba)))) (q (q (q (w 0x17f433b8155188a 0x9c30986af0c2e 0x149c03b813f07aa 0x2d640ba4117822e) (w 0x185c43c83bb031a 0x2f5a09fc8190d5e 0x29dc39c415580ee 0x20540aa8b3d07f6)) (q (w 0x8403b811709b2 0x130409083b282ab 0x1fa42e9831b03aa 0x152c49e8145070e) (w 0x216c622880110d6 0x19dc41b87cb10a2 0x184c35786170bfa 0x2d6a0b3c021004e))) (q (q (w 0x94412a80dd0632 0x3d4049814511c6 0x21343e187fd04ea 0x184c2fe86771066) (w 0xcb4104418d804e 0x1fdc5ea80f5028a 0x140c43d83ed1062 0x59c49e834d031a)) (q (w 0x19dc03b8117027e 0x55401386cd0bfa 0x12ac4c3413f8042 0x6a44bb84f10106) (w 0x2cf41dd853b0406 0x45c26c8155027e 0x2002041c02100ee 0x20c03b85e30172))))) (q (q (q (q (w 0x20c622815b07da 0x206403c88148173 0x17f4383880f0f6e 0x125c481847c80f3) (w 0x36c4b08205040e 0x20140928a3b01ba 0x1f4c4248867110e 0x17f433b816b10aa)) (q (w 0x200208bc6af0c2e 0x287209fc86b0b6a 0x1ff42d987c111ae 0x4fc01386cd02d6) (w 0xf546228079022e 0x1dc01080830172 0x5d4103849682ab 0x36c019818712c2))) (q (q (w 0x82418c81b301ba 0x238c15f825104aa 0x9d407a82dd028a 0x45c09f83fb02aa) (w 0x2e41ea8c4500f2 0x1abc30b85fd0cee 0x1dc04180270c26 0xc6c1d940798042)) (q (w 0xe1c0ab89e9050e 0x218c4358801099e 0x9c366883710b6 0x8449e85a90dbe) (w 0xcc26782308173 0xce10480d308aa 0x1ebc13a82dd057e 0x21e405c818d0a06)))) (q (q (q (w 0x1b343098c4517ae 0x1dc04180270df6 0x1a141bb40b98042 0x116c00f82510546) (w 0x27a407a8145157e 0x16240cc8aa1161a 0x205440885110fe6 0x203c3db88191026)) (q (w 0x1b342fe87070cee 0x19c4a7401f804e 0x44409c81750dae 0x12ac2c383ff091a) (w 0x20140b784cf04ea 0x1abc30b885f10ce 0x2db430c80270df6 0xb740484117810e))) (q (q (w 0x1f0c3fe827501ea 0x17f433b885b109a 0x1b02048c0270c26 0x4e604380bf12b6) (w 0x28741b78c211279 0x2441fd87370b66 0x4fe01080270d9a 0x9d416e8033070d)) (q (w 0x24409c8503027e 0xf54622801f022e 0x9c37d86cd0172 0x1e401080770106) (w 0x16240f787ec803f 0x16640c28c450fe6 0x206440d88111016 0x1c1c35c880f0f6e)))))) (q (q (q (q (q (w 0xce010801f0bfa 0x130203bca9d0bcd 0x7a412c860908b2 0x238c18c831b03ae) (w 0x215c3eb8275028a 0x2a7203cc861100e 0x227c2f387b305ca 0x21c41f4831f146e)) (q (w 0x28410780790b32 0x157c0198c450342 0x185c2fe87150cee 0x7c01386130d5e) (w 0x17ea019c0210a4e 0x1e643a88490f8a 0x1e459e81030c91 0x215440c8875063e))) (q (q (w 0x116c22e40798a4e 0x1c5424c88e908ae 0x142425340838bfa 0x116c0a285d101fa) (w 0x68c3f985890a7a 0x20341dd8c450a6a 0x206c40885990106 0x149c26c880f0f6e)) (q (w 0x2862fe87070cee 0xc6c021842d00b9 0x201c0a283090632 0x2a4c4638c45041e) (w 0x212c5d888570fae 0x185c2fe867702d6 0x186401386130d5e 0x1efc2a6405d96da)))) (q (q (q (w 0x12dc17284a10452 0x28dc44f8b010bce 0x1742cc831f156e 0x2e62fe87150cee) (w 0xc6406e84590c11 0x274184862b049e 0x1f5c403817b028a 0x14f4101813510ae)) (q (w 0x311429a853b041e 0x1e405080b90776 0x1c5433b852709b2 0x186401386130bfa) (w 0x157c00f802116da 0x22c3dc40338066 0x174203cc0870bca 0x1c5422b845b0536))) (q (q (w 0x17f439086f10e0e 0x206c40885030b32 0x203c3db8819102a 0x20f4555805c8117) (w 0x136443a886f07da 0x40c093405d8116 0x116c14d40a190aa 0xb7439087fb0f66)) (q (w 0x1bc438a849f10d6 0x17f458081570122 0x2846228599063e 0x7c010808b00ba) (w 0xff2019c0330a4e 0x151c07e854307f2 0x1964347843b030a 0x17632d865d0cbe))))) (q (q (q (q (w 0xcbc22b83cf0851 0xb740a281a30ba2 0x2b402e827b056a 0x1b7c44f83910b06) (w 0x1afc38386cd0df6 0x9c2d4855f0cfe 0x1664357870b0bfa 0x2044288808b16da)) (q (w 0x1edc40c88131036 0x1aa4202405d901e 0x36c2118611037e 0x160c18c831b03a6) (w 0x27a412686810b0e 0x9d416e81450fd2 0x1bec6228807041e 0x9c33f86690d9a))) (q (q (w 0x1f5c4348b6d099e 0x174430887510ae 0x22e010801f0066 0x24610285450a55) (w 0x484304817f04b1 0xd34402816105ae 0x1b7c0f68091127a 0x2adc0ab86170c32)) (q (w 0x1abc2678b6d0b52 0x21543e9885f10ce 0x174045831f0abe 0x286010801f0066) (w 0x128417182e500ed 0x2adc58081570e2a 0x1de3e3831f0bfa 0x1fec3d983910299)))) (q (q (q (w 0xb9419285b30ffa 0x128424f82dd05c6 0x1dc38387150d9a 0x17f40138b0102ae) (w 0x2846228599063e 0xcc02e855f0116 0x2f9a03bc021003e 0x161c10480d307fe)) (q (w 0x201c13a82dd0d02 0x133c50e836f188a 0x218443a886910de 0x22e01386fb0d9a) (w 0x28614f83f70885 0x1f4c433886d137a 0x2b62fe871510aa 0xe4205cc56510c5))) (q (q (w 0x295c42d8be1099e 0x128424f82290172 0x166444f8b010bce 0x2adc51b81ed015a) (w 0x1c54366808b063e 0x17f401386770e0e 0x7c010805d00ee 0xf2c07b401f8066)) (q (w 0x1c0c1e882fb0a56 0xc6418d86110dda 0x14aa019c0270df6 0x146a02ec2050452) (w 0x15e401981f103d2 0x64203bc4cf02ae 0x5d407b8015008a 0x9e417e82fb0e02)))))))) (q (q (q (q (q (w 0x18440e2870307a2 0x1abc30b83190636 0xd6a022c0270df6 0x11ea045c53d12d2) (w 0x1c045bd80a504e2 0x19dc18680d0815b 0x30042d840b98bfa 0x6ac52688d10f72)) (q (w 0x11545fa87391016 0x1c8c01a83fb07da 0xd245d881110172 0x2e64088819101e) (w 0x20344058c45028d 0xc5c4b2818081a3 0x34462287f3028a 0x19dc40c801f0692))) (q (q (w 0xa8c18840d18bfa 0x162407a8145157e 0xd422b8c450fe6 0x203c5d880d10e46) (w 0x19dc40888190f6e 0x7c05c85fd0e0e 0x31144e540b98042 0x3f60ea88e281a3)) (q (w 0xc6417e80dd030e 0xb740a28387044a 0x19dc09287bf01ea 0x34401386130bfa) (w 0x2e409288491082 0x135c05d40b98042 0x31143f980d1861a 0x17f433b8819003e)))) (q (q (q (w 0x1c344ae41178042 0xd422a88770e92 0x205440d8819101e 0x8440d8811022e) (w 0x12ac27d4117803e 0x45408888750f1a 0x3460688002824f 0x842fe8677188a)) (q (w 0x3a40e44135803e 0x2fe443984d7031e 0x124c2548c3713de 0x1e3c088841309f6) (w 0x45c0938115026a 0x8400f80b90222 0x11542a0877e826b 0x124c3c48c3707da))) (q (q (w 0x104c27d8c0b00ca 0x2e40888117022a 0x12a032c135003e 0x24240d58089009e) (w 0x2b5448e80e3188a 0x21cc3a6841309f6 0xd41fd845517f2 0x1e3c437885710c2)) (q (w 0x454093813500ca 0x7c01080b9022e 0xb1c1b6404b8222 0x9343ad8465009f) (w 0xd343f980f501b2 0x19638080d3127a 0x95412882a30419 0x3d40ab8475157e))))) (q (q (q (w 0x205462287f30b12 0x7c2fe870700ca 0x20643db880f0096 0xdb2032c0211022) (w 0x1c0c2d340899246 0x1b940c040b98c22 0x7740b4411589ae 0x28ec41d893d14f6)) (q (w 0x157c42486af14d6 0x19c0448875188a 0x31c3c689f51476 0x201442481e70eda) (w 0x11f208bc875188a 0xf4c037825504a2 0x1a42238302824f 0x4d63808b6d0326))) (q (w 0x20ec4fa80670111 0x1db408b886d024e 0x79c36f80dd0f1a 0x16a43808a3b018e) (w 0x21d44248c45100a 0x12c00f88550fa6 0x11780ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,120408737988662),(2,131956093378672),(3,33),(5,9187559540175099338776),(6,4612095889428147601434),(7,1523745),(9,4422015949712865986464101894922262),(11,517972787932028935),(14,121510666289266),(15,1116994969887047711),(16,136354945515551),(17,1139477232084254752),(18,118761148956823),(19,420),(20,14228799638),(21,123615579906890551083130902),(22,9335174030111171895410),(24,623996742056138865518175526967),(25,4036603680928788265304912132200573380002644002),(26,307045703955184262902748741664),(27,113812742258830),(28,15704342561),(29,136905372786864),(31,8892389116998617612505),(34,1382809556954843590091062144868479267229663263),(35,86442144147048117584379915),(36,9335174024612539990130),(37,9150422798262497173531),(38,2576035555139021744870022504588753184649797693),(39,132505379668118),(40,116558501388425),(41,7969407821038171185178),(42,20106601902536183356552592840787746839),(43,119309226369078),(44,1012658830597341971164761939978),(45,1139547611097399374),(46,13355924648405873598509),(47,1040448076048097425),(48,136904701427881),(50,9150422798264242012191),(53,282267860447734166629275320337),(54,279804675381690078478268121120),(57,144294845125146088174376983191501622296582),(58,562982392705581081),(59,4036603680928788265304912242890043921801691168),(60,71032472508611137990008890),(61,76472675635408809349152882),(62,1117021915707818015),(63,127008157278374),(64,1139547609687597170),(65,309521584107537497797025292320),(66,1526775254897754184),(67,14698537099),(68,14228775054),(69,8744319704667450179616),(70,127007485976735),(71,1121528813870399654),(72,13356005718149585920045),(73,2292159897098957734867316498489366),(74,9297843610326659235864),(75,76473745650166570784825544),(76,777461105199692869254003482673),(78,6369444173131509922946491580030998),(79,1080944732324888602),(80,2535581007247792741303312011509792),(81,68726725247035),(86,19109822904841900322993826641530314778),(88,139104932823154),(89,8486488647446805201010),(90,41377089429394565182752422806423814169),(91,22747295617143131117063090150218298031348463697951),(92,511805285337479959051515517612377982173218),(93,1017933924792713330),(94,34758794281953104350126102),(95,1080984320984899696),(96,9335174030106943537182),(97,1139544862318485692),(98,9187518993482722295838),(99,265742616732360733),(100,98967590600871),(101,76473450407670403208290418),(102,1085434036555808817),(104,53174251877782979039462348623866380320),(106,1121525515335147634),(107,1139539913039536242),(112,16321753051493542756696070),(114,127008761258150),(115,13892722831),(116,1058466319492538482),(118,74962256073004388922425374),(119,16174932113),(120,1441184320042803225),(121,75264487757631765561573488),(122,66524144861216),(123,58830449360938),(124,4746653355892999837050313785360439),(126,11437526317883374059561),(127,53171574250564517535711672885842100230),(128,1625818158386462726),(129,37783175091530654948974624),(130,2535598340524442599377111708090400),(131,623987672086734795211186372638),(132,120960977535130),(133,76170370127768642862186526),(134,1139539913039536328),(135,4868357717036552249655011769237536),(137,1040418382992457758),(138,9335106470068306436210),(139,74961444434260854661447711),(140,916146359274931756155043266610),(141,270246216292581401),(147,18777373877034661764033056755624828934),(148,9187564043225642967215),(149,3858418221483236265264885407569734608315736090),(151,1825612476385536330874805383479311),(152,51509653890049997393332488773183012898),(153,76171477040524195503800350),(154,18777373827515850492025972285337903119),(155,34458297014635613919461382),(157,596758433159788865334093799439),(158,9335137998015349358749),(160,1035941174261735538),(161,442401),(162,1441218405239021600),(164,16107814966),(165,940931153109499728501596971040),(167,3383607),(168,8117414156033902870561),(171,4026990624),(174,1121528810715816089),(177,41209840848156351547838317052777717783),(178,2028471244718451352638989550215191),(182,57493857352200379255243835625215279135),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,450642212826580781818586660874),(190,563012083009683516),(191,7890565455356656166736593024065546),(193,2535598340524442599377111775199264),(195,4421711386238358975924283461820422),(196,7383693401798483610300884095459404),(197,11585037196439035723821),(200,1823976541990764550),(201,62126165319697),(205,63779392602162),(206,4612203994514123972650),(207,62569327544399744113778833),(208,792357796619792001923417751584),(210,9335174030109896728654),(211,76473745587108477205397618),(214,1121523865061097589),(216,80273610948643),(221,91819019944070),(222,94018043199622),(224,124804368777350),(225,120960977133715),(226,14905419600110310195234),(227,9298240006262598221958),(228,74962293205176722878677106),(229,9187577556224219463794),(230,136905640968306),(232,10551785325735635435527),(237,119309494337560),(239,1035946675645563080),(241,15503515783),(243,3357573164031870754841),(245,1612345298024603689),(249,1139547609688113266),(251,8634058098081557733406),(252,2292159898610742275260147975987234),(254,981868287690743863),(255,10551947481160811274251),(256,136905573990569),(261,32038157726939636452900870),(263,9297978734806208741408),(264,199018785882147),(265,1058470171944280203),(266,5111677286176934997575028611407904),(267,1139547609553813618),(268,13651113095330338922551),(275,247615815364689620277586534426),(277,127007083249814),(278,98967926169768),(279,9335115470120399896733),(280,7505377983706775189520537713655858),(283,136905372786861),(284,8043708259925788049435),(285,129208120189042),(286,138554573168781),(292,1035948325114331290),(300,277328793864097631546246447120),(302,16711999695),(303,2332724719933776404322046907244570),(309,127008089776263),(311,16643981342),(318,34456525915544701768908806),(319,3691380761),(322,1116979579207753758),(323,13355924648407215857675),(324,139104396075225),(325,15503843417),(326,139103389155442),(330,450647957179610338971116322833),(332,118761349914771),(336,66499000698567076326113426),(343,1058466322848104562),(354,127008761045127),(356,121510733349014),(357,9335174029561080512725),(359,1058472916629209118),(360,1049465171511754958),(372,9187564043223428407410),(374,569518312498392242719450267763),(378,9187564034978299166872),(380,65287528696793287098974222),(388,94909974516707936260407322),(389,76473745650164371559727218),(390,96723400707168341942788128),(391,131955221053470),(392,4169414566804074143778),(408,138550948626493),(417,851282596570955932),(420,981886983817388059),(428,1121523314902761586),(432,1824012830304206920),(435,118761551216754),(440,1135026963468754974),(445,1121523315976560841),(446,972891332455587954),(449,136904835915988),(451,2176968032515577339926),(452,1044962121035858055),(455,16107044897),(457,891425031574052344718489354278),(462,126458669998286),(464,9335174000970690699378),(469,2028466290842674116885172300431366),(474,16106954831),(475,12175256455500821782538),(479,626470202364374810015726174265),(486,12765561280206480253002),(488,921139219441970303187357696050),(489,247611886318976968973818789919),(494,8855477611153214087283),(496,1135044011470176468),(499,63140865398124028221031242144504447048),(508,37783396425409902474952721),(513,47521746744197034613650580761506676754),(514,1522266157712302098),(519,309519165997517732022256468002),(520,117112149532786),(521,14698569842),(523,14161174642),(524,14942272545964605792262),(531,1612398074918617126),(534,792375319070627035314632597536),(538,70730646661362233630933022),(546,517946946456313882),(547,14351814606019314769930),(551,9187577554025263595730),(556,14351832620417824284678),(560,36271464338120168576712728),(562,117108257243250),(566,16711884953),(567,247603725516224686323537100806),(568,8338874179505261527154),(570,544997684231733304),(577,66196141946249932333359162),(578,792357796619918102712984354848),(587,23575307942155871548686342),(590,16174686381),(594,2454429083795973128088249495207968),(595,37782621630646255477915682),(598,52174227224088951577941800193437548550),(601,11437526317883373985814),(603,68727262109756),(604,9335151499467107565724),(606,136905372786737),(612,9298280541962477576307),(613,193520221224992),(617,512550096525354522710328467478),(618,129208120270962),(619,15705358563),(620,15436898419),(621,15705333875),(634,1414163272303001611),(637,120960977158258),(646,138549069316129),(648,8634112156672665083962),(655,9335174029561080250537),(656,102265185058849),(657,12212194965348715659298),(665,1135009372893020214),(668,1121528813870317743),(676,17594266599438),(678,277331515939561726010775109666),(679,18136064266755552825303066),(683,16980517037),(684,9335174029561348718773),(686,5801308951070280309111458366570630),(688,810742502202146929),(693,136905372663977),(694,4868357695575536308212293714706464),(695,1121528814205984944),(698,16712081577),(699,76171514199764863985188979),(700,3758489632),(708,1116994974383554617),(709,4868318102952823195198904185651231),(710,12765628834200420999194),(711,1139547610090717298),(712,23575640055607891937320966),(713,36574249064727902658232346),(719,19109802622441665846501988808920391706),(722,13724918087124272185396),(724,416),(725,139104933027954),(726,136905641074802),(727,136905640812658),(729,8634112154473641828406),(736,1135041810835865715),(737,21925134060230659347520825251581982248843505516550),(740,12214255646),(742,9298240006267967348906),(743,594277112176858300195380060191),(748,1121530463808970936),(750,1630431714076123171),(754,1058466322848129171),(758,139104932528309),(759,1288108112200589337),(762,136903493369970),(766,413),(768,139104932503705),(770,120406792126578),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(777,3449143),(778,409868250168680467),(779,3514655),(780,3547451),(784,139104396075184),(785,3186967),(790,3318043),(799,14497210503),(800,563012083009732650),(801,14794739135668052885538),(802,136905372631216),(808,1751932143837470730),(809,32040223802813787805122570),(811,9335174029561080512712),(820,3547447),(826,711649014735487006),(829,309519769796236659144075239438),(832,30790016974870),(840,20771621605576233810990787261303758882),(842,3285353),(843,5050894460773731803735194545209366),(844,136905372336297),(847,32989308600346),(855,428),(856,119856431841359),(857,10551947470165694996494),(859,1139547609620979900),(864,1080944184179867760),(870,3449191),(875,1116972981198831736),(879,3416427),(882,139103389261938),(887,1053922586415644778),(891,3383667),(893,3449203),(896,17594266632214),(898,990912325082046578),(900,2312442301262406305528384630046738),(903,981898528287678579),(905,1441184320109936669),(907,116006866083914),(913,8855419042361449373723),(915,6107537434),(921,9150404802557564420126),(926,16107815056),(932,139102919499930),(938,15503884487),(955,932345188021313590),(965,120960977617035),(970,10604380193),(980,1139547611097399503),(984,14295441555),(986,819735405792378934),(988,837749804301860922),(994,1135043460169924701),(999,14496981139),(1002,6368939089060312379133258705018920),(1004,1135006073687965820),(1006,136351656902713),(1012,11437499272096421175334),(1013,131955221250102),(1015,18438295717155610491609113),(1016,1121516714007257202),(1025,819742001720664094),(1035,995415377973461106),(1052,8043600154838469697559),(1059,7018337715373481954060030612308060),(1074,1116992773749678110),(1080,11806479223651947700256),(1086,33801217365467661710479232388333880489371964375074),(1090,10551947470165694996502),(1092,113813010899089),(1093,8670902071378999722038),(1099,1777817),(1102,8486484160886587252763),(1103,1441220608355901472),(1104,563013732679901276),(1106,1062978719844090062),(1108,792356586586802898517040226336),(1109,14020966716625668972576),(1112,131951999713310),(1113,1139547609419415666),(1118,68725382578205),(1122,1035941174060408946),(1123,409860003831472150),(1127,3547423),(1129,127008761307271),(1134,1288079525166702606),(1137,1396182408629731366),(1140,68725584363552),(1144,139104396075240),(1145,136904768422041),(1153,1441182120080048145),(1154,1135026966689980494),(1156,1134987379708313724),(1162,136905573728409),(1165,1139547610090455154),(1168,15503843470),(1170,1139547610493419634),(1171,7708236714560222679029069828816948),(1175,1121523315976298665),(1177,9335174026812032729202),(1179,8633787858466026315806),(1182,174),(1183,187),(1184,16174620839),(1185,1121528812863643832),(1187,68723436568618),(1191,13892698247),(1192,4612208486565724749856),(1195,837768498281513018),(1197,1695879),(1200,517946396431958042),(1203,9298275992726473170974),(1207,13892706439),(1210,129207784136843),(1211,129207314800782),(1216,1139543212648317098),(1217,810742502202261534),(1218,1058473471284396146),(1222,139104597278893),(1224,1139539913509036205),(1226,139103053766856),(1227,1139531116342493384),(1230,37783396492985339040170016),(1231,131953878761530),(1235,131956026753114),(1236,11585073225236054728730),(1238,127007486189710),(1241,1139547611097555022),(1244,1139547609688113333),(1246,14020088508102268911676),(1248,118761148981398),(1249,9298280537014675341427),(1251,14832836808),(1252,14094508182),(1253,8043618185727237677083),(1258,1017933926604423282),(1259,9335137963375833579550),(1261,9187577558973267247304),(1263,1085496717980590253),(1266,9335174016363585175666),(1267,15089945614031377539106),(1268,13208413748962376736809),(1269,120411019985010),(1272,129207314800838),(1273,113259899133976),(1274,1139527814250438770),(1275,16174686377),(1277,16174686353),(1278,1450151),(1279,68725584314442),(1283,9003002016999626956948),(1284,9187577553474769535182),(1285,13356005721448725102666),(1289,9187577559522083487950),(1290,1121528811856715921),(1294,13208413754460270772294),(1295,129207314800775),(1297,14497235079),(1298,1139547610761625714),(1299,1121523315976634537),(1301,1058466322848080019),(1307,1441220604195176480),(1308,83572548313112),(1309,409860003831472142),(1310,563012082002780192),(1311,9187564043223227007144),(1313,136902620954738),(1314,9187564043225642893426),(1315,1121530463808970968),(1316,15089999657227509891106),(1318,129206508986507),(1322,1121516167875862643),(1326,15503917263),(1328,563012079787958289),(1331,1121530461929537689),(1333,3514715),(1338,13892698187),(1339,1058466322848276625),(1340,136904701657289),(1342,75264524642054433703157792),(1343,7600896313666168094752),(1344,960749673774033640112840310822),(1345,63475173277808086433841299),(1349,1135044011470176487),(1350,1139547610761879752),(1351,1121515066619011186),(1353,708177872841491411418101317646),(1355,12765561280205808680975),(1356,68726724976673),(1359,9298240006267967209642),(1365,9298240006267967594703),(1366,14497136663),(1367,1666466560019808338),(1369,76171514199764863985320051),(1370,9150422813659686715424),(1371,68723436552224),(1372,124806650757288),(1373,1040451375187173491),(1377,1139547611097555175),(1378,118761484599503),(1380,1139544862251368668),(1382,1139547610493157490),(1384,136903694680181),(1386,120406859235442),(1387,1139547609687883890),(1388,132506654679185),(1390,11437499272096421175318),(1391,9335174026812368273522),(1392,98967590625448),(1394,1040451924943077490),(1395,927840490828922958),(1396,139103053611165),(1398,1666456664415027250),(1399,76171514199764863649734771),(1400,1121520566325100658),(1407,517973337956999210),(1409,1135039612953878729),(1410,544750443145480824945900683408),(1416,121510733349021),(1419,2040025),(1420,136904701452438),(1421,136901546647641),(1422,136905372803284),(1426,1441184869798633497),(1430,132503030710305),(1431,1441220604195110944),(1432,9335174029561348972744),(1433,1139539913106366621),(1437,9335137998015014060238),(1439,129207784562827),(1440,9187311814154826997899),(1449,579393721486876025016562384936),(1452,129207314800655),(1456,1522279352187379730),(1458,4026990623),(1462,432),(1464,4026925088),(1467,792729751214448679),(1469,32989308665882),(1473,108211921663782136115421222),(1478,950361788171845811),(1483,1139543212648358057),(1485,1010267275345448851108805279782),(1486,1116992773615460380),(1489,1121528813869981841),(1492,138554572914812),(1496,9298140900131283918875),(1500,1121528813870317752),(1514,1117005969499996217),(1515,131955221282874),(1516,981871590654828571),(1526,10604445729),(1527,981883686357368922),(1534,1085497266461556937),(1539,10604478497),(1548,203417369329699),(1556,131955221053473),(1557,119857371365409),(1559,138554572243023),(1563,6174736416),(1564,159),(1570,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1544186813b06a5 0x934027413982d6 0x16343fb404f81ea 0xffc02787f90ffe) (w 0x4e426b86e508e2 0x29ac2fe8677118a 0x1abc30b817501a6 0x8400f8c450e02)) (q (w 0xa241b3836c8273 0x45608a803706f2 0x4e207fc06901fd 0x34c0ba8067022a) (w 0x8435787010c2e 0x1544004115803e 0xfb43e58851108a 0x115c22d81f880ab))) (q (q (w 0xd439381570af2 0x20bc5ea88310f76 0x1c0402a88371066 0x45400f8021188a) (w 0xd60258065022e 0x36c01e80ff092d 0x2144400809f0d82 0xf600a83d50f96)) (q (w 0x1d9402ac4650111 0x27e06987fd01b2 0x27c50e84cd0519 0x253c1b78379007a) (w 0x1b342fe8677006e 0x185c0ba8067004e 0x7c38080d30d5e 0xd40328117022a)))) (q (q (q (w 0xd60258021188a 0x11940d580510135 0x1e3c07f876f0e9a 0x31c06d80d9049a) (w 0x34c6228807041e 0x1c0403380150cee 0x1f5c4258a3b0bfa 0x7c08b803510ae)) (q (w 0x11d201ac0650096 0x3444f5881508aa 0x8440c88110b12 0xa201ec0d3003e) (w 0x1e343b689f50826 0x34c40280c701b2 0x14c4117802880a3 0x26544cb83170542))) (q (q (w 0x2724059814509ae 0xc05d8ad513d6 0x5ac01e80510826 0x17f433b801f006a) (w 0x185c0ba806701a6 0x8462287010d5e 0x18143b740298096 0x34c014880701b2)) (q (w 0x12c00f8c450e02 0x153c0ab4029806a 0x21240928c45100a 0xd60148819063e) (w 0xfa425985c70949 0x58c1f688e90106 0xb7407a80270c26 0x21c440687b7101e))))) (q (q (q (q (w 0x149c2fe86771396 0x19dc4e588711022 0x1f3c541403d8bfa 0x29340e4841701c6) (w 0x18fc1888739102a 0x2ad422a845707f2 0x19dc44f849911d2 0x203c1a481110bfa)) (q (w 0xf411c880d0f6e 0x5ac4e580f510e2 0x203201ec5fd0cee 0x5e2025c7b702c6) (w 0x28dc438869f05ca 0x1bc025831f041e 0x17f433b889f0a4e 0xd401e81750e02))) (q (q (w 0x31143578617003e 0x12e01485e30042 0x3643ad846506d9 0x34c01b83790fe6) (w 0x29402180e0806f 0x2dec34f82e70f66 0xdc18f8a3710e2 0x19c00a804b0342)) (q (w 0x185c01e870102ea 0x31142fe86af0cee 0x7c01485e30042 0x1c2415f4035806a) (w 0x3f430440378966 0xdc06e844704fa 0x14a01bc123023e 0xf624c88e908aa)))) (q (q (q (w 0x227c0a2832f006e 0x204440687f30b12 0x184c40787b71032 0x842fe8677004e) (w 0xde00f8c450052 0x12e4e581251151 0x5424b84030ff1 0x153c0db80a50086)) (q (w 0x1c045bd869f02ea 0x1f7407d804b052a 0x185c01b831f146e 0x17f433b84850d5e) (w 0x311401a80290bc6 0x138c27085e6806b 0x1524054812e806f 0x178c25a81530d02))) (q (q (w 0x202c06987f30f6e 0x13ec26b82af0492 0xa401080bb15aa 0x162400f803508e6) (w 0x12e3808111188a 0x34c06c81db13d5 0x1fcc01a801f0096 0x38c36b404b988a)) (q (w 0x4440748ad501d6 0x21c42a784d7173a 0x55c00180bb018e 0x1f742fe8677063e) (w 0x3114025831f02ae 0x8400f8029006a 0xa65fe810c803f 0x5cc03380d300a9)))))) (q (q (q (q (q (w 0xd65d8816b1526 0xa61dd85510051 0x12e44b89c106d9 0xe7425a405188ca) (w 0x104c00480e90542 0x19624c84d28013 0x24f200fc197003d 0xacc582406f94ee)) (q (w 0x176401f846d0b82 0xb5418b83310bbe 0xec126857916e2 0x143c0b588f1046e) (w 0x27ec01d403f803e 0xfe00f803f0107 0xec4a0824104d1 0x136c047809b846e))) (q (q (w 0x7c041801f007e 0x289c2a980c8807f 0x13544c2823b114a 0x1ea04fc50f01aa) (w 0x26c0fd807f138e 0x2b3449282370076 0x15ac522407b8a1e 0x1ec04f8a8a80ff)) (q (w 0xd4a04dc03f003e 0x2b641318a3f05d2 0xfc0b582370076 0x1cf401fc09b003e) (w 0x1f2c428825e8137 0x27e4d38723106e 0x1dfc3af84930099 0x79c029844501a6)))) (q (q (q (w 0x202c11c88c7018e 0x269c0b5809f07da 0x13601f809b0292 0x269c04f81e713e5) (w 0x11ac622805717ae 0x136026803f003e 0x1112029c25506bd 0x21bc40a8801063e)) (q (w 0x2d43b4409b8e46 0x740f9845508d6 0xc5c08d875e813f 0x740f98ad708d6) (w 0x2f5c092809f07da 0x20204fc7eb134e 0x311404f4081803a 0xfb4006886e813f))) (q (q (w 0x241451e40a5824a 0x2f5c0528837107a 0xb6402940a5934e 0x1c603881d080a7) (w 0xfc026809f0149 0x1944373403f803e 0x7fc29481890446 0x185c07b86df07d2)) (q (w 0x204c35783af0b52 0x2b204fc80b0a22 0x1b7c03b81eb0066 0x9c2d484cf0d9a) (w 0x20cc41887bb106a 0x77a052c01f0b8a 0x11542a483d90e2e 0x441d540a991d2))))) (q (q (q (q (w 0xbe4176838d083a 0x34c0b881df08a2 0x4ac264811f0152 0x185c53583eb08aa) (w 0x202c24c86af11d2 0x4640787b71036 0x2a62b985191485 0x2032059c4cf0089)) (q (w 0x9345bb40118022 0x167c1e98309057a 0x215c3eb893d04ea 0x19c01e8807107a) (w 0x9c3098a3b024a 0x212a05acb6d0c32 0x2d441f87f90206 0x13642938b3b0022))) (q (q (w 0xc6c21680b6816b 0x173c1e989610632 0x1f2c42888010b16 0x9c30985fd0cee) (w 0x49405a83ed003e 0x10c23740b7803e 0x258406d83190636 0x1eec3fb80531352)) (q (w 0x5405b8831106e 0x19dc4638a3b024a 0x2d45b686190bfa 0x2d45eb89a7003e) (w 0x2d6622803f003e 0x1ce405bc2630151 0x1d32064c80b07de 0x1ac409283ef001a)))) (q (q (q (w 0x20f205bc217016e 0x1d7c04080d1807a 0x20bc11c87f703ce 0x5ac1a980c9016e) (w 0x20605a801f188a 0x21bc42b87d7024d 0x28ec0068015100e 0x2c40688125118e)) (q (w 0x269c5eb8125003a 0x311400f80b50102 0x27c2f18010801b 0x462af801f101a) (w 0x1c0c1e884dd02c9 0x9d44d480590632 0x5b40ff85dd152e 0x28ec069803d014a))) (q (q (w 0x185c2e28125118e 0x9c37d86af14d6 0x16a436f8b6d0c32 0x206008855f003e) (w 0x11ac06d80130ec1 0x1fe4509840508aa 0x165c21186a907fe 0xa1c08c858700b2)) (q (w 0x1fe44218275099e 0x20442087bf105e 0x1b7c01386fb0022 0x170a008c01f0b52) (w 0x5b44d4831b07da 0x2db430c86af14d6 0x231c00a80d3024a 0x2cc4d440139476))))))) (q (q (q (q (q (q (w 0x1eec3fb883500a6 0x4c4198831106e 0x19dc2e28125007a 0x269c5b686190bfa) (w 0xfc00f801117ae 0x27fa008c00d188a 0x85c40d88e916c2 0x7fc03880010d4e)) (q (w 0x1abc1d786170c2a 0x1edc40587f31026 0x1f5c0b288468003 0x29ac403883d10ae) (w 0x69c35788c7007a 0x49426b816b003a 0x8745f740138002 0x11ac547815d030e))) (q (q (w 0xb542a782d905ae 0xc7c03a8a370ec2 0x19dc3df82171096 0x1abc30b80710bfa) (w 0x4c40687f9105e 0x16400989a680b3 0xfc00f800d0022 0x119c559400d988a)) (q (w 0x2c5c57740118aee 0x122a009c011091a 0x2c5c024403f8926 0xdac2338ae48093) (w 0x102423181de80b3 0x27e23384c88103 0x104c2d58b171411 0x2ce25e8ab6814b)))) (q (q (q (w 0x202c1f780830e71 0x90401d40b5803e 0xd4c47884db011e 0x22c2b740b78a1e) (w 0x4a418f82d50b2e 0x15c4038bb9148e 0xfbc5d1874c8117 0x2dc1a980b3107a)) (q (w 0x2ce05a801f02d6 0x2d62ef894305a1 0xc5c35b8a1506d9 0x2c5c05a82d502ae) (w 0xfbc39c893d016b 0x17443e40b79016 0x1d1402ec4cf00ee 0x1cc41e9824d0c42))) (q (q (w 0xfbc39b87430e82 0x9c37d86cd0abe 0x2c5c02d40d18bc6 0x24f42e280b501a2) (w 0x2cc2d486df016e 0x2d600f800d188a 0x21a2040c08106d9 0x20205bc84f0206)) (q (w 0x2cc05a8081813e 0x27e622800d003e 0x34c0e983ff0d2d 0xdfc58c84fd0892) (w 0x27c5eb40b38a2a 0x176c0ac8342816b 0x1d24204843f0aaa 0xdb454685b70d6e))))) (q (q (q (q (w 0x35653c80d1932a 0x165c1ff8b17089d 0x38626685830b0e 0xf4a06acb1701a9) (w 0x29e459840e3876a 0x9c37d827501c2 0x1fac13a80e101aa 0x311405a80270df6)) (q (w 0x35600f800d013e 0x3864ed83ff155d 0x1b0404e83811559 0x184c428800507a6) (w 0xfb45b68619004e 0xb6c280800a813b 0x6e43e187e909d6 0x9c36686130366))) (q (q (w 0x2c5c04e80d081d3 0x276293801f0426 0x2144431805d0ad9 0x24f404e83ed10b6) (w 0x1bec36685e30b8a 0x13642d486df004e 0x1fbc3af405d803e 0x147c16a82f302ae)) (q (w 0x2ccc58b89b915ce 0x276063877f0956 0x133c2c185971591 0x1dfc255809d106a) (w 0x9d4074805d1066 0x27c3f580b5018e 0x311400680270df6 0x70202ec01f01aa)))) (q (q (q (w 0x288c21c81c30f16 0x276204844f089a 0x27604e83831385 0x1faa06ac4150f69) (w 0x11ba074cc45013e 0xb6416b821f023a 0x28dc4a3844509ea 0x214443780e3063e)) (q (w 0x18642fe86770f96 0x1abc30b807116da 0x19043eb40e384ea 0x3ae0da81b90f8e) (w 0x3a405a83ed01c5 0xc4205ac09f00ba 0x2adc51b849f05ae 0x1eec41e8837147a))) (q (q (w 0x19dc05a88311016 0x17404f80e90bfa 0x2adc02980a0816b 0x104c1ac40e3947a) (w 0x1fc40e0405980b2 0x2d402c800c81d3 0x25441c4059803e 0x1d5204ac45508d6)) (q (w 0x3de22684510812 0x19c41c86b30eb5 0x36452e892108d6 0x3f62d68a6681f7) (w 0x1abc2a4861701f5 0x3fe1c283e500ce 0x161c4de83ff007d 0x282c18082ff0752)))))) (q (q (q (q (q (w 0x4443fe85b3033a 0xa8c282846e807f 0x161c2c18231014e 0x9c37d86cd060e) (w 0x4360698b6d0c32 0x26f420284a10109 0x4642c382ff0846 0x1c5413a84cf033a)) (q (w 0x20fc08e80270df6 0x2162fe83f7024a 0x456420803d10c1 0x2544f487c5186d) (w 0xa8c086860908aa 0x81c2c1844709c6 0x9d44b084cf0442 0x9c37d86cd088a))) (q (q (w 0x25638080d901ba 0x6d402182210415 0x54222896101b6 0x10e0dc8136802b) (w 0x1edc405800102c5 0x626b80bb101a 0xde444b80250095 0x105414c402586da)) (q (w 0xffc57689748097 0x19d41e08489091e 0x70c22640d98096 0x24dc2c1410d882a) (w 0x29744ed87a30b2e 0x45e01386fb14aa 0x17a206cc26b01b1 0x128c19388bd1636)))) (q (q (q (w 0x163a08cc5fd0e2a 0x8c208dc91b171a 0x24dc13a8add01a6 0x1bec3668b6d0cd2) (w 0x259c10c411f804e 0x48e3cc87a3126e 0x24f2093c2451279 0x222449e4129848e)) (q (w 0x4be4ef893c8257 0x24f209bc2131279 0xb1449e4139925e 0x4fe4c8893c8277) (w 0x24f2046c08d1279 0x67c49e41478aba 0x53629c893c8293 0x24f2062c0c51279))) (q (q (w 0x22c49e40c98192 0x17e02f893c8117 0x71203cc0791279 0xfcc1b082510546) (w 0xd7c02985d1028a 0x1c1c003845708b6 0x1e442fe84750cee 0x21943d385030f42)) (q (w 0x7c3d587a3056a 0xc34596862082a7 0x7c3d585fd0cee 0x1c0ab415382a6) (w 0x25420aac7ad063e 0x1eb418f8371000e 0x21940a9815482b3 0x30e400f82b50f32))))) (q (q (q (q (w 0x94418c80b882a7 0x3d40ab870704aa 0x5d205cc2dd0bfa 0x4a429d40f5802a) (w 0xdb452a83bb12ee 0x55626c8b170596 0x25bc0a3415b82a6 0x205c185837d1682)) (q (w 0x2c5c52183a113ca 0x289425c85550a62 0x17d405880d70b56 0x22cc22a84ca81af) (w 0x35c18b815705aa 0x17f435c80b10926 0x35e4998b6d119e 0x51e0a982b502b6))) (q (q (w 0xc3a0adc05d0f31 0x720aec14700ba 0x51c0ae80b1014a 0x7661c800702a6) (w 0x29652a8b170cad 0x2c627184dd0b05 0xc420a3cc390f31 0x1ce40738089083a)) (q (w 0x2d942bc81930656 0x57640d880f0f6e 0x20341fd83f300e5 0x1c04033804112ee) (w 0x149c15d81d70a92 0x1ce1ea88110f6e 0x13b40cd85010359 0x1144226836f07fe)))) (q (q (q (w 0x2db433482c301a6 0x11820b0c0270d9a 0xfcc04488e9083a 0x19c4bb880d07ee) (w 0x1cc0b082b90a92 0xb5416d875b08d6 0x17143cc80b502ba 0x54c00e881b101e)) (q (w 0x1ce61c88151022 0x374304845901e9 0x15e41c382250632 0x2c45b688cf16ca) (w 0x22613a80270df6 0xaec0eb84590e01 0x11ac18d81610c12 0xb5c04c876f16e2))) (q (q (w 0x14c04482d505b6 0x1eb43eb886110de 0x186437d80b10206 0x17f45b680270cee) (w 0x9d400e81530a4e 0x542039cc3900e6 0x14f411e80a30926 0x80c08885370b9a)) (q (w 0x143418f8947088a 0x136400e852104ea 0x1c02039cc3900e6 0x1eb45498bb1002a) (w 0x233c37d80b10206 0x5613a8b6d004e 0x1dec0888483044d 0x1e41578a1f0662)))))))) (q (q (q (q (q (q (q (w 0xeec40d880f0f6e 0x54600e807301eb 0xf9c20783a90799 0xfdc1f988ab07c6) (w 0x203407388e90932 0x1cc2e28151133e 0x1abc535880f0f6e 0x14c38a801d1036)) (q (w 0x20540a985fd0cee 0x24220a8c79917ae 0x1e3c04385e5143e 0x15220aec7ad018e) (w 0x109c4f8416196b2 0xadc15c81610f46 0xdc0f682d70faa 0x57418f8ab7146e))) (q (q (w 0x19dc2938aab099a 0x2db430c85fd0e2a 0x1dba0b0c0270d9a 0x1c040f380d300aa) (w 0x2a4c5d8884b00ce 0x233c039801d0f5a 0x64276405596da 0x1a4424b85630033)) (q (w 0x104391889d07f6 0x9c36685490a9e 0x1c5418f8037156e 0x17f433b8a3705ae) (w 0x10408387a68083 0x6dc15b82b904e6 0xdc0f682d70faa 0x15418f8ab7146e)))) (q (q (q (w 0x171429383d502c2 0x19dc0a88073003a 0x2db430c85fd0e2a 0x64419404182a6) (w 0x1a4404984970ac6 0x2adc01386cd14c2 0x152416b8715006e 0x19dc51b854f0242)) (q (w 0x2e6a00cc31f0bfa 0x20dc038802b0086 0x153c090801910b6 0x6dc01386cd119e) (w 0x1f5413982b9056e 0x7b45b6861905ae 0xdc33b8a37156e 0xc3c18f85fd0e2a))) (q (q (w 0xc3a00cc5271752 0x10400c402b801a 0x1cc0a9801d0b8a 0x1594348401982a2) (w 0x6661c80188083 0x15661c806f0f29 0x276c10081491305 0x2a3c0cb84b70b2e)) (q (w 0x2fb4615846d063e 0x301c290850d0f2a 0x6402a8153003a 0x6200ecc3900e6) (w 0x6661c801d1852 0x287c19884830bd5 0x206c29a853d00f2 0x1c5400c80290776))))) (q (q (q (q (w 0xf544d9401d8bfa 0x176c155815e8053 0x33c3d881af00c6 0x255c3dc80ef0b76) (w 0x18fc0978b3f06da 0x295401e81110692 0x203440d88e908aa 0x1e6400e80290aea)) (q (w 0x7600c815309b2 0x40c1ea89b302b9 0x640148527002a 0x9c37d82750162) (w 0x7661c801d02a6 0x19dc24c814b11d1 0x3d2014c5fd0e2a 0x54c00c83d51366))) (q (q (w 0x8a45b840558f32 0xfd41f3854d065e 0x126447488ab072a 0x1ce44818055101a) (w 0x157c2e2852701de 0x1edc2fe87150cee 0x54c4d9881b101e 0x7461c83d50032)) (q (w 0x34c028876e80ab 0x2ec4425870103ce 0xf544d987ad02ba 0x2a2028c1530032) (w 0x640288ab7049a 0x7602a801d02a6 0x2c5c521802505e9 0x30e400e40518bea)))) (q (q (q (w 0x6f4515844c803b 0xeec50f84090a76 0x2c742ef4055810e 0x1e52031c46d01fa) (w 0x6400e80ef1872 0x1be04f8798803b 0x8b418b85b90185 0x80c310830513ee)) (q (w 0x2db430c80811302 0x54c037827509b2 0x2a62039c019003a 0x251c10185370a7a) (w 0x9d44fd86210a1a 0x6403985210f2a 0x54037407389b2 0x13640398b3b0a4e))) (q (q (w 0x1ce003801d0032 0x9c37d80b10429 0x30e4039407984ea 0x20616a806280e7) (w 0x20f403a8a370ebe 0xb42fe8677003a 0x3a2049c1530032 0xb405d80090282)) (q (w 0x6461c82b5003a 0x1dba004c07302a6 0x2c9204fcab704fe 0x1eb43b782db0fde) (w 0x2a02054c5fd0cee 0x47422c8043056e 0x153c03887d50242 0x1d8c3a882d905ae)))))) (q (q (q (q (q (w 0xc7c51b87650ea6 0x2404f80a900ea 0x19dc2af85c50a4e 0x2db430c88cf0bfa) (w 0x32404980270d9a 0x6461c802d003a 0x302004c07302a6 0x1e7a016c557001a)) (q (w 0x343cc87ad0052 0x30e400e8009005a 0x2600381530032 0x297422a808d01d9) (w 0x66004807d056a 0x30e4004807d061d 0x6cc09840198032 0x1fa418d831903d2))) (q (q (w 0x2db433481570af2 0x9d401386fb0162 0xb64b38158803b 0x260a00cc0070031) (w 0x155c5cb813d067e 0x1bdc24980d88087 0x19dc4a88455050a 0xb4438831f133a)) (q (w 0x200c02187ad12ce 0xb613a82b50f56 0x74c11582c90211 0x4445ec814f11c6) (w 0x2f42c9867701a6 0xb43b8831d0e26 0x9d415a87ab1006 0x2403e8799000e)))) (q (q (q (w 0xb3a00ccc390032 0x64004807d1872 0xb600e87988033 0x2400c825d00b9) (w 0x24272802d0087 0x260c3008750805b 0x4fc01682db0086 0xb600c80090272)) (q (w 0x6458b80b301a1 0x10e01684cd0012 0x2415a80ff0099 0x10bc227404d8032) (w 0x2aec1b685b7131a 0x10c0264071962e 0x1d4416d801c809b 0x2a039c4e50c02))) (q (q (w 0x1841c2801d05b6 0x2ae2005c4e50a2e 0x1e64039800b00e2 0x240168043009a) (w 0x2400c8ac30032 0x29fa005c0071872 0xb540028b1107da 0x176c0e380af140e)) (q (w 0x2aac58b813b01ee 0x241b681370016 0xdb42dd80070032 0x49c57084ff01ca) (w 0x2c00c8a9f0272 0x25d40dd40058012 0x4458b8013021a 0x143c04784f7005e))))) (q (q (q (q (w 0x240058019000a 0x4605a8798800b 0x2c0028b170139 0x52002c0190012) (w 0x5600580138a4e 0xb600c825d0011 0x2f5a017cc390a41 0x1461c800b0026)) (q (w 0x30ba009c007005a 0x1e437d80b10206 0x52021c275004e 0x11540a64015800a) (w 0x2c40d880d11d2 0x2400c8013000a 0x126453e4005802a 0x1661c8004802b))) (q (q (w 0x13661c80830f29 0x640048013000a 0x2f5c2938042800b 0x6411b800b005a) (w 0x1600380050012 0x72a005c41115e1 0x2c1b64013839a 0xdec4698b3f038e)) (q (w 0xad400c8adf09aa 0x44c02c8009000a 0x30e400480050a4e 0x149c0cb81128017) (w 0x30e40058009000a 0x2c11d807e8017 0x160048019000a 0x1e9c22a8503023d)))) (q (q (q (w 0x1e8c3cc886501da 0x1415a801f0f56 0x2b141b580968013 0x4ac39c400b962e) (w 0x206c50583fb0752 0x20543dc84150016 0x16a436f85111026 0x664ad8087000a)) (q (w 0x141ff841501f1 0x6c407186ee805b 0x17f433b89090d82 0x12e235804a8087) (w 0x14fc55b80a10145 0x19dc05b80530152 0x1bec13a80b10bfa 0x2fc02580eb004e))) (q (q (w 0x2c4016800b0086 0x1bec4ad801904ea 0x21c0048005004e 0xb605a830e8033) (w 0x39c53a40198032 0x29440d899f1416 0x1b7c2888813102a 0x6400480050b52)) (q (w 0x210c092859e8087 0x9d405887c70112 0x7f2025c0270df6 0x55c4ed812508d6) (w 0x160c0228597015a 0x9d405885c5099e 0x14c2f180270df6 0x1642030c5fd0cee))))))) (q (q (q (q (q (q (w 0x258409a80db01ba 0x210444e888511ba 0x2c45b688cf00c2 0x12c01386fb04ea) (w 0x142fe867700a6 0x1efc23c896080c3 0x1840da8c190422 0x17f433b80530096)) (q (w 0x16a436f80270df6 0xd54222404b800a 0x218c2b6872300ee 0x16a436f87cb10b6) (w 0x9c37d82750162 0x29540254061800a 0x17142f1806107aa 0x1b416d87508097))) (q (q (w 0x1e4408b845508d6 0x2402587a70f3e 0x10c13a80b10032 0x2600280270df6) (w 0xad404a80851761 0x452025c00501d6 0x2dc04d804b113a 0x10c00c8005056a)) (q (w 0x42c3d3404b8012 0x6402180090096 0x30e400380190056 0x19dc0a2826e8013) (w 0x30e409140198bfa 0xae01386fb003e 0xf7449085ef0eb5 0x2426d87990022)))) (q (q (q (w 0x460028b6d119e 0x24008808d17ad 0x8461c88648023 0x86272801d056a) (w 0x24843b480e71471 0x7416d802d07ba 0x4400284db09ca 0x260038c390012)) (q (w 0x1562008c01f028d 0xad448d811b054e 0x162016c009000a 0xb426b804384ba) (w 0x12e0a380050022 0x228461b84250b49 0x1841fb84a680c3 0x60c1958a490e06))) (q (q (w 0x203c3db80110b8a 0x242fe867700a6 0x204c40a804b1036 0x2e2017c02f000a) (w 0x1eac3c887a10a06 0x178c00f8c390f46 0x1e9a025c009005e 0x12c00f80539872)) (q (w 0xa2c187404b800e 0xad4025801f01da 0x2ba4564404b9872 0x12a030c0e7135a) (w 0x12407d404b800e 0xbc00482b5070e 0x233c002802d09ae 0xcfc2b0404996da))))) (q (q (q (q (w 0x2b341d085170682 0x135c004804905aa 0x16ac0308005005a 0x24002802d09ae) (w 0x22cc235874e80db 0x31c02482d505b6 0x2972038c02f0012 0x1b4038407388d6)) (q (w 0x1401684d700b2 0x3f402f406d8096 0x1c4c07882d50ea2 0x19dc2d580610ee2) (w 0x22c40628c390bfa 0x135c017806d1872 0x12c0048005005a 0xd0419f80f280bf))) (q (q (w 0x1c416a83bf159a 0x135c00482b50092 0x1643d38005005a 0x135c02f8c390f4e) (w 0x1c0258005005a 0x12661c87ac805b 0x17f433b8031146e 0x14016802f056a)) (q (w 0xd2018c007003e 0x135c00482b50176 0x5ac0548b6d119e 0xd6002802d005e) (w 0xd4025c0bb0019 0x1426b8009056a 0x75c1b984ec806b 0x12b45a9856310b2)))) (q (q (q (w 0x1a44082849f0ca6 0x18640758a3d04a2 0x2adc01386cd16da 0xb5c38a831f006e) (w 0x17f433b8a3705b2 0x17c05d872280bf 0xc7c51b854f0242 0xbc00482b5006a)) (q (w 0x19dc26b80310b8a 0xd6002802d0bfa 0x2e0a030c02d0092 0x158c3648859056e) (w 0x1a444f3810509ea 0x2db430c80eb00be 0xdc55b80270d9a 0x28dc16b8715063e))) (q (q (w 0x18402985fd0cee 0xbc01680310b8a 0xd601a80050012 0x5ac02c80730151) (w 0xb401a8031005e 0x102024c02d0092 0xdc55b85c501d6 0x10618f85fd0e2a)) (q (w 0xb5c02080730ed1 0xc401a831f02ae 0xbc02480750012 0x14a02fc005005a) (w 0xb5c020805f00b2 0x14016800902ae 0x12418f80350062 0x30e42864009805e)))))) (q (q (q (q (q (w 0xc7c263817c8063 0x2401c8031071e 0x260178005005a 0xc6c304862301bd) (w 0x238c00d801f0032 0x9d43408b6d0cd2 0x7542c380a7000e 0x10d43d1859d099e)) (q (w 0x1a043d087910f4a 0x9c37d82b510ca 0x145b6866911c6 0x4413a801f0f56) (w 0x6e00380208033 0x6413f845f0199 0x219400880090036 0x30e400f87ab056a))) (q (q (w 0x14b417d86808023 0x32c02781f701a6 0x14f44fa80250f3a 0xa1412685710ee2) (w 0x8c2bc86df063a 0x1eac15a85a90e66 0xad43cc88650f4a 0x44004801f000a)) (q (w 0x1e62008c0071872 0x6661c80110086 0x56c1ea8b170349 0x17b200dc0110012) (w 0x8648d811b054a 0x135c0108c390035 0x640088005056a 0x6e25e85788033)))) (q (q (q (w 0x4b2011cacd05aa 0x1dc04440258156 0x1fa400e81b303aa 0x16a436f8b6d0cd2) (w 0x9c37d82750162 0xf4c23581a4803b 0x1f1c04c876700ba 0x9d40588b6d0c32)) (q (w 0x7416d80270df6 0x171400c855713ae 0x242af85e30022 0x62c43e402d800a) (w 0x18642678045005f 0x9d405886cd16da 0xc616c80270df6 0x1d9402e846b0f51))) (q (q (w 0x155c4eb801d05b6 0x178c00885c50032 0xe4a01ac0090abe 0xf440d986ff0d2a) (w 0xb401a84cf0062 0x275c00e82d705b2 0x17142ab85e30abe 0x2401386fb0d9a)) (q (w 0xb600c82750022 0x18642678033005d 0x16a436f86cd16da 0x9c37d82750162) (w 0x30e4016402f85b2 0x1415a84d70042 0xb542ec402d8022 0x28fc0e985b90fd2))))) (q (q (q (q (w 0x155c26d813909f2 0xb428780230a1e 0x645b68669000a 0x4600380110012) (w 0x11a00cc0050056 0x8e5b688cf00d2 0x64422382770d01 0x182436d839303ae)) (q (w 0xcac1978a49038a 0x1b342fe867706b6 0x165c48a402b804e 0xb601386fb0b06) (w 0x5dc1c980170201 0xb413b82b9056e 0xac16a82db0eb6 0x3bc39c89030046))) (q (q (w 0x19dc2af879900de 0x1b345b688cf0bfa 0x2400c85c5004e 0x1444409880f0f6e) (w 0x4440d8811000a 0x743d640179872 0x762fe8677146e 0xae3eb802f10c1)) (q (w 0xa408c80250b0d 0x18b40bf87a3126e 0x87c0e2860904b2 0x251c22284f5036a) (w 0xb64015831f156e 0x2dc00e82d505ae 0x2db430c88cf0abe 0x1bec13a80b10b8a)))) (q (q (q (w 0x2400b8c39004e 0x1c00c80050022 0x203420c803c802f 0x3740f480bb038a) (w 0x135c15a8681057a 0x203c3db8b6d0cd2 0xcbc1958579002e 0x142fe867706b6)) (q (w 0x182a00cc0111036 0x19dc481806b01b6 0x4160401d8bfa 0x1ce412c80ef03aa) (w 0xcac1978019003a 0x157c15a835b0af2 0x19a42fe8677002e 0x203c3db800516da))) (q (q (w 0x24008881b1022 0x1bfc49385ea8003 0x93c2b886430a7a 0x17f438a8b71049a) (w 0x127432240198b8a 0xb6c031875a803b 0x2400b800105aa 0x4ca000c147003e)) (q (w 0x9600882b5003e 0x11ac547801d0fb1 0x934069869908ca 0x400b8579070e) (w 0x2200ec0110012 0x7416a801700c6 0x401280110152 0x1d4c00c872a803b))))))))) (q (q (q (q (q (w 0x1c5401b80ef00c6 0xb6416b82d50bfa 0x2426b82b50096 0x28dc18f8075002e) (w 0x400285fd0cee 0x660008025003a 0x1d451b80810ea1 0x5c01280190f5a)) (q (w 0x400885fd0cee 0x60038c390012 0x30e400f80250f31 0x27f401d4007800e) (w 0x2400284db011e 0x22002c0070002 0x5e00380010036 0xb5416d88f30eb5))) (q (q (w 0x4003850f002e 0x2adc3ec40198012 0xec126849d13ee 0x5c16a85d90b5e) (w 0x2400380110032 0x402680050002 0xe22000c0070012 0x6ec047400583c6)) (q (w 0x2c0c58887050382 0x162878005010e 0x7c0008c450f2d 0x126451e40079872) (w 0x1fcc40088070ff2 0x4ac39b40098002 0x4640083bb07f6 0x400881550011)))) (q (q (q (w 0x2a008cc45000e 0x4043895b01aa 0x1132005c0070022 0x231c0698a5501c2) (w 0x15c3f9800b0ff2 0x1c01386fb0b66 0x2e00087970022 0xc7c01f81eb0159)) (q (w 0x2c40380090a66 0x20043fd87b30f2e 0x17f438a85b30ffe 0x1b3400087f30ffa) (w 0x16a436f80270df6 0x2e6228c390022 0x2c01080d709ad 0x25dc0044011800e))) (q (q (w 0x1c2e2810f0022 0x400888070016 0x311400088010eee 0x1ddc49040079872) (w 0x311400080071002 0x1ed2003c0010286 0x34c387844d081a 0x15c02a87f900ca)) (q (w 0x136459f87f3100e 0x26cc02b84c906da 0x1c00f800107aa 0x19ec445853a8013) (w 0x136400480670252 0xf544d98807063e 0x1fcc0038797003e 0x1e5c00f80510002))))) (q (q (q (q (w 0x2661c8001000e 0x22c26a837b0025 0x1fcc00383d51366 0x1722004c0090002) (w 0x4004800b803e 0xedc13885228013 0x2bfc29783050a86 0x2b442c140118122)) (q (w 0x7b409280110602 0x2cbc18f829505aa 0x14cc30c86fb0dbe 0x16a40118677100e) (w 0x17f402d8b6d004e 0x1ecc3f980570b66 0x43fe87ff0ff6 0x27541f04011803e))) (q (q (w 0x201c14a81111396 0x3bc39b80110042 0x1fcc00383d5003e 0x2400084d70ffe) (w 0x22a008c0010b92 0xf54005805700b6 0x4400087f3000e 0x7c041807b0017)) (q (w 0x4400380010f2e 0x128c00287788027 0x201c00a8a7d0ff2 0x243f980070026) (w 0x1e5c00f800b0022 0x50c6228c390002 0x2d43cb40058002 0x32003c0050002)))) (q (w 0x1400087970006 0xe62280068003 0x3c0018c450001 0x93f1872) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h102 h107 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2070,Z3317⟩,⟨Z335,Z1267,(R Z2302 u61 61),Z3620⟩,⟨Z593,Z1464,Z2647,Z3848⟩,⟨(R u95 Z762 95),(R u107 Z1781 107),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3390⟩,⟨(R u1 Z408 1),(R u18 Z1305 18),(R u48 Z2343 48),Z3691⟩,⟨Z632,Z1506,(R Z2696 u114 114),Z3882⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1839 98),Z2977,Z3973⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1160 95),(R u107 Z2198 107),Z3489⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R u63 Z2402 63),Z3763⟩,⟨Z657,Z1546,Z2757,Z3910⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R Z3016 u114 114),Z3998⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,Z1215,(R Z2247 u43 43),Z3572⟩,⟨(R Z536 u43 43),Z1404,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R u40 Z2871 40),Z3930⟩,⟨Z961,(R (R Z2006 u104 104) u111 111),(R Z3123 u128 128),(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1044 u23 23),(R u107 Z2091 107),Z3323⟩,⟨Z344,Z1277,(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2656,Z3859⟩,⟨Z778,Z1791,Z2946,Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4097,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),(R u34 Z2134 34),Z3437⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2362,Z3706⟩,⟨Z638,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z808,Z1852,Z2991,Z3978⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1172 95),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3496⟩,⟨Z492,(R u95 Z1372 95),(R u48 (R u40 Z2453 40) 48),Z3774⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),Z2767,Z3915⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1906 34) 40),Z3086,Z4008⟩⟩,⟨⟨⟨Z302,Z4161,Z302,Z302⟩,(R Z1229 u96 96),(R u107 Z2258 107),Z3579⟩,⟨Z546,Z1424,(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z3936⟩,⟨(R u18 Z971 18),(R u48 (R u40 Z2013 40) 48),(R (R Z3200 u61 61) u64 64),(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1059,Z2100,Z3328⟩,⟨Z352,Z1286,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z618,(R u95 Z1485 95),Z2679,Z3866⟩,⟨(R u48 Z784 48),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z139,Z4106,Z139,Z139⟩,(R u82 Z1108 82),(R u98 Z2151 98),Z3456⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R (R Z2377 u102 102) u112 112),Z3738⟩,⟨Z645,(R u32 Z1516 32),Z2732,Z3898⟩,⟨Z830,Z1867,Z2997,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1197 32),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3517⟩,⟨(R Z510 u66 66),(R u95 Z1384 95),Z2511,Z3792⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),Z2781,Z3919⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u40 (R u34 Z1918 34) 40),(R (R Z3093 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨Z318,Z4165,Z318,Z318⟩,Z1242,(R Z2275 u112 112),Z3596⟩,⟨(R u107 Z554 107),Z1436,Z2623,Z3826⟩,⟨Z735,Z1752,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3940⟩,⟨(R u18 Z983 18),(R u40 Z2021 40),Z3223,(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,Z2109,Z3339⟩,⟨(R Z403 u104 104),(R u18 Z1297 18),(R u48 Z2332 48),Z3670⟩,⟨Z625,(R u32 Z1501 32),Z2690,Z3875⟩,⟨(R u32 Z789 32),(R u34 Z1813 34),Z2966,Z3965⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R u82 Z1119 82),(R u98 Z2160 98),Z3464⟩,⟨(R u65 Z449 65),Z1344,(R u63 (R u48 Z2390 48) 63),Z3758⟩,⟨Z651,Z1534,(R (R Z2750 u119 119) u125 125),Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z3004,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4153,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1205 u23 23),(R u48 Z2236 48),Z3553⟩,⟨Z518,(R u32 Z1399 32),(R (R Z2538 u97 97) u114 114),Z3799⟩,⟨Z703,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2802 u102 102) u114 114),Z3923⟩,⟨(R Z940 u23 23),(R u40 Z1962 40),(R (R Z3119 u123 123) u128 128),Z4016⟩⟩,⟨⟨Z330,Z1254,Z2294,Z3615⟩,⟨Z559,Z1447,(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R Z750 u31 31),(R u107 Z1777 107),Z2920,Z3944⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2029 40) 48),(R (R Z3227 u125 125) u128 128),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2083,Z3318⟩,⟨Z336,Z1268,Z2307,Z3632⟩,⟨Z599,(R Z1468 u31 31),Z2652,Z3849⟩,⟨(R u95 Z767 95),Z1782,(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3422⟩,⟨(R u1 Z411 1),(R u18 Z1306 18),(R u48 Z2345 48),Z3692⟩,⟨Z633,Z1507,(R Z2697 u114 114),Z3883⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1840 98),Z2978,Z3975⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1163 95),(R u107 Z2200 107),Z3491⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),(R u48 (R u40 Z2440 40) 48),Z3764⟩,⟨Z659,(R Z1547 u96 96),Z2761,Z3912⟩,⟨(R u18 Z894 18),(R (R Z1900 u97 97) u102 102),(R Z3017 u114 114),Z4005⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4158,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1218,(R u107 Z2252 107),Z3574⟩,⟨(R u107 Z542 107),(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2872,Z3932⟩,⟨Z962,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3177,(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1046 u23 23),(R u107 Z2093 107),Z3324⟩,⟨Z345,Z1280,(R Z2324 u111 111),Z3639⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),Z2670,Z3860⟩,⟨(R u32 Z780 32),(R u107 Z1792 107),Z2947,Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),(R u34 Z2137 34),Z3445⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2365,Z3726⟩,⟨Z639,(R u32 Z1513 32),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z814,Z1854,Z2992,Z3979⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1178 u119 119),(R (R u107 Z2218 107) u111 111),Z3498⟩,⟨Z497,(R u95 Z1373 95),(R (R u48 Z2458 48) u64 64),Z3784⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2768,Z3916⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3087,Z4009⟩⟩,⟨⟨⟨Z305,Z4162,Z305,Z305⟩,(R Z1230 u96 96),(R u107 Z2259 107),Z3589⟩,⟨(R u107 Z547 107),Z1428,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z724,(R u98 Z1736 98),Z2898,Z3937⟩,⟨(R u18 Z972 18),(R u48 (R u40 Z2016 40) 48),(R (R Z3201 u61 61) u64 64),(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4060,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1065,(R u107 Z2102 107),Z3333⟩,⟨Z353,Z1288,Z2329,Z3661⟩,⟨Z619,(R u95 Z1487 95),Z2680,Z3868⟩,⟨(R u32 Z785 32),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,(R u82 Z1109 82),(R u98 Z2152 98),Z3460⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),(R (R Z2379 u102 102) u112 112),Z3739⟩,⟨Z646,Z1525,Z2736,Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,Z2998,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1199 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3521⟩,⟨Z512,(R Z1391 u123 123),Z2513,Z3793⟩,⟨Z671,(R (R u95 Z1600 95) u96 96),Z2783,Z3920⟩,⟨Z917,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4166,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1247,Z2276,Z3602⟩,⟨(R u107 Z556 107),Z1440,Z2624,Z3829⟩,⟨(R Z747 u31 31),Z1756,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3941⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2025 40) 48),(R (R Z3224 u125 125) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,(R Z2115 u97 97),Z3341⟩,⟨(R Z404 u104 104),(R u18 Z1299 18),(R u48 Z2333 48),Z3684⟩,⟨Z628,(R u32 Z1502 32),Z2691,Z3879⟩,⟨(R u48 Z790 48),(R u98 Z1827 98),Z2968,Z3967⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4112,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R u98 Z2161 98),Z3465⟩,⟨(R u65 Z450 65),Z1349,(R u63 (R u48 Z2392 48) 63),Z3759⟩,⟨Z652,Z1535,(R (R Z2752 u119 119) u125 125),Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z3007,Z3993⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,(R u48 Z2240 48),Z3559⟩,⟨Z524,(R u32 Z1400 32),(R (R Z2539 u97 97) u114 114),Z3800⟩,⟨Z715,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2804 u102 102) u114 114),Z3924⟩,⟨Z950,(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨Z331,Z1256,(R Z2297 u61 61),Z3616⟩,⟨Z565,Z1452,(R Z2644 u123 123),Z3837⟩,⟨(R u95 Z753 95),Z1778,Z2921,Z3945⟩,⟨(R u82 Z1007 82),(R u48 (R u40 Z2031 40) 48),(R Z3228 u125 125),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R Z2086 u43 43),Z3319⟩,⟨Z341,Z1271,Z2311,Z3633⟩,⟨Z600,(R (R Z1469 u31 31) u61 61),Z2654,Z3854⟩,⟨(R Z772 u111 111),(R u107 Z1789 107),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),(R u34 Z2131 34),Z3424⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2354,Z3697⟩,⟨Z634,Z1509,(R Z2699 u114 114),Z3884⟩,⟨Z804,(R u98 Z1841 98),Z2989,Z3976⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u95 Z1166 95),(R u107 Z2205 107),Z3493⟩,⟨Z486,(R u95 Z1368 95),(R u48 (R u40 Z2446 40) 48),Z3765⟩,⟨Z660,(R Z1548 u96 96),Z2762,Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u97 97) u102 102),Z3071,Z4006⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4159,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,Z1224,(R u107 Z2253 107),Z3575⟩,⟨Z543,(R u32 Z1412 32),Z2594,Z3809⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u40 Z2875 40),Z3934⟩,⟨Z964,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u107 Z2094 107),Z3325⟩,⟨Z346,Z1282,(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z616,Z1481,Z2673,Z3861⟩,⟨(R u48 Z781 48),(R Z1795 u97 97),Z2948,Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R u98 Z2145 98),Z3447⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2374,Z3733⟩,⟨Z640,(R u32 Z1514 32),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R (R Z826 u96 96) u112 112),Z1855,Z2994,Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4141,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3500⟩,⟨Z498,(R u95 Z1379 95),Z2488,Z3787⟩,⟨Z667,(R u127 (R u95 Z1597 95) 127),Z2776,Z3917⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1916 34) 40),Z3091,Z4010⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,Z1235,Z2265,Z3591⟩,⟨(R u107 Z548 107),Z1429,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z725,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩,⟨(R u18 Z981 18),(R u48 (R u40 Z2019 40) 48),Z3220,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R u107 Z2103 107),Z3335⟩,⟨(R Z401 u104 104),(R u18 Z1290 18),(R u48 Z2330 48),Z3663⟩,⟨Z621,(R Z1498 u125 125),Z2681,Z3873⟩,⟨(R u48 Z786 48),(R u40 (R u34 Z1810 34) 40),(R (R Z2964 u123 123) u125 125),(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,(R u82 Z1113 82),(R u98 Z2154 98),Z3462⟩,⟨(R u65 Z446 65),Z1341,(R (R Z2381 u102 102) u112 112),Z3745⟩,⟨Z648,Z1532,(R (R Z2747 u119 119) u125 125),(R Z3900 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z3001,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4149,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1200 32),Z2223,Z3524⟩,⟨Z513,Z1394,Z2525,Z3794⟩,⟨Z694,(R u32 Z1617 32),Z2788,Z3921⟩,⟨Z926,Z1958,(R (R Z3096 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨Z328,Z4167,Z328,Z328⟩,Z1248,Z2281,Z3613⟩,⟨(R u107 Z557 107),(R Z1441 u96 96),Z2630,Z3830⟩,⟨(R Z748 u31 31),Z1765,(R (R Z2911 u104 104) u128 128),Z3942⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2026 40) 48),(R (R Z3225 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2117,Z3384⟩,⟨(R Z405 u104 104),(R u18 Z1302 18),Z2339,Z3686⟩,⟨Z630,(R u32 Z1503 32),Z2692,Z3880⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1828 98),Z2969,Z3969⟩⟩,⟨⟨⟨Z194,Z4113,Z194,Z194⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3467⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3760⟩,⟨Z653,Z1536,Z2753,Z3906⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,(R Z3013 u114 114),Z3994⟩⟩,⟨⟨⟨Z244,Z4155,Z244,Z244⟩,Z1212,(R u48 Z2241 48),Z3560⟩,⟨Z529,(R u32 Z1401 32),(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z716,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2805 u102 102) u114 114),Z3926⟩,⟨Z952,Z1997,(R Z3121 u123 123),(R Z4018 u23 23)⟩⟩,⟨⟨Z332,Z1260,(R Z2299 u61 61),Z3618⟩,⟨Z588,Z1453,(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R u95 Z756 95),Z1779,Z2922,Z3947⟩,⟨(R u82 Z1008 82),(R u40 Z2034 40),(R Z3229 u128 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R Z2088 u43 43),Z3321⟩,⟨Z342,Z1274,Z2320,Z3635⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),Z2655,Z3858⟩,⟨Z777,(R u107 Z1790 107),(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1088 18),(R u34 Z2132 34),Z3427⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2361,Z3703⟩,⟨Z637,Z1510,Z2700,Z3885⟩,⟨Z805,(R Z1850 u104 104),Z2990,Z3977⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1169 95),(R u107 Z2211 107),Z3495⟩,⟨Z489,Z1370,(R u48 (R u40 Z2450 40) 48),Z3773⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),Z2763,Z3914⟩,⟨(R u82 Z902 82),(R (R Z1903 u97 97) u102 102),Z3085,Z4007⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1227,(R u107 Z2257 107),Z3578⟩,⟨(R u107 Z545 107),(R u32 Z1413 32),Z2597,Z3810⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u40 Z2878 40),Z3935⟩,⟨Z967,(R (R Z2010 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4057,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,Z2096,Z3327⟩,⟨Z347,Z1285,(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z617,(R u95 Z1484 95),Z2678,Z3864⟩,⟨(R u32 Z783 32),Z1799,(R (R Z2959 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u98 Z2148 98),Z3452⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),(R (R Z2376 u102 102) u112 112),Z3735⟩,⟨Z643,(R u32 Z1515 32),(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨(R (R Z828 u96 96) u112 112),Z1866,Z2995,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1196 32),(R (R u107 Z2220 107) u123 123),Z3505⟩,⟨Z504,Z1381,Z2499,Z3789⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),Z2779,Z3918⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z315,Z4164,Z315,Z315⟩,Z1236,Z2269,Z3595⟩,⟨(R u107 Z551 107),Z1430,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z726,Z1746,(R (R Z2907 u119 119) u128 128),Z3939⟩,⟨(R u18 Z982 18),(R u48 (R u40 Z2020 40) 48),Z3222,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1070,(R u107 Z2106 107),Z3337⟩,⟨(R Z402 u104 104),(R u18 Z1293 18),(R u48 Z2331 48),Z3665⟩,⟨Z622,Z1500,Z2682,Z3874⟩,⟨(R u48 (R u32 Z787 32) 48),(R u40 (R u34 Z1811 34) 40),Z2965,Z3964⟩⟩,⟨⟨⟨Z184,Z4110,Z184,Z184⟩,(R u82 Z1115 82),(R u98 Z2157 98),Z3463⟩,⟨(R u65 Z447 65),Z1343,(R u63 (R u48 Z2385 48) 63),Z3756⟩,⟨Z650,Z1533,(R (R Z2748 u119 119) u125 125),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z3003,Z3985⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4151,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1202 32),(R u48 Z2235 48),Z3546⟩,⟨Z517,(R u32 Z1395 32),(R (R Z2537 u97 97) u114 114),Z3797⟩,⟨Z695,(R u32 Z1618 32),Z2794,(R Z3922 u23 23)⟩,⟨Z937,(R u40 Z1959 40),(R (R Z3118 u123 123) u128 128),Z4015⟩⟩,⟨⟨Z329,Z1251,Z2285,Z3614⟩,⟨(R u107 Z558 107),(R Z1442 u96 96),(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R Z749 u31 31),(R Z1768 u43 43),Z2912,(R Z3943 u23 23)⟩,⟨(R u82 Z998 82),(R u48 (R u40 Z2028 40) 48),(R (R Z3226 u125 125) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3385⟩,⟨Z406,(R u18 Z1303 18),(R u48 Z2341 48),Z3690⟩,⟨Z631,(R u32 Z1504 32),Z2693,Z3881⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),Z2971,Z3971⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4125,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1157 95),Z2166,Z3488⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3762⟩,⟨Z654,Z1545,Z2755,Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R Z3015 u114 114),Z3997⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,Z1214,(R u48 Z2242 48),Z3561⟩,⟨(R Z534 u43 43),Z1403,(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z718,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2859,Z3928⟩,⟨Z953,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),(R Z4020 u23 23)⟩⟩,⟨⟨Z333,Z1265,(R Z2300 u61 61),Z3619⟩,⟨Z590,Z1455,(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨(R u95 Z758 95),(R u107 Z1780 107),Z2932,Z3949⟩,⟨(R u82 Z1009 82),Z2064,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
