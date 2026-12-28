import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630469699) (lf 90119) (lf 90119)) (lf 15906250925) (lf 6376071239) (lf 3482023)) (node (lf 14161240211) (lf 30239992635415) (lf 6375989279) (lf 3440975)) (node (lf 120407194837147) (lf 8389107757) (lf 129207851638955) (lf 3359103)) (node (lf 1368103) (lf 129207314784459) (lf 139104664330421) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 14564368537) (lf 3195173)) (node (lf 30238650343447) (lf 66524279136281) (lf 860261) (lf 3318163)) (node (lf 8043618172539877081226) (lf 175930450870328) (lf 139104127639757) (lf 113259898847256)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 66528305946681) (lf 16107044899))) (node (node (node (lf 13624254603) (lf 15435874405) (lf 13624254603) (lf 13624254603)) (lf 63225878437907) (lf 120960977617050) (lf 3277107)) (node (lf 100615582834823) (lf 1116994424628740248) (lf 15503777959) (lf 3506539)) (node (lf 88521357615255) (lf 1876169) (lf 1990771) (lf 10469531676)) (node (lf 32438747504683) (lf 925773) (lf 68726792364093) (lf 126455514972206))) (node (node (node (lf 113811198828687) (lf 138553901154406) (lf 113811198828687) (lf 113811198828687)) (lf 7852204085) (lf 139103053766861) (lf 3350935)) (node (lf 50029859676187) (lf 846779546229620890) (lf 132506789159081) (lf 3277173)) (node (lf 811043) (lf 927851487757353094) (lf 2007157) (lf 102265185058846)) (node (lf 129204361715851) (lf 5973385299) (lf 8658067577) (lf 133053121708086)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 5570617367) (lf 3424537)) (node (lf 15944596496403) (lf 1396146124410372118) (lf 1802400) (lf 3359063)) (node (lf 120407060603019) (lf 103916399599773) (lf 129207784521898) (lf 3473791)) (node (lf 30239724199943) (lf 129207314768011) (lf 9298262528114529304756) (lf 1335363))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 97318457409704) (lf 1117012018828214424) (lf 3326245)) (node (lf 3691192343) (lf 8120639529) (lf 1908965) (lf 3342691)) (node (lf 88521223397517) (lf 680003) (lf 139104127393965) (lf 126454038577176)) (node (lf 3825541159) (lf 1062970472097464460) (lf 13872528070710125068344) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 102816485367955) (lf 68725718605909) (lf 3408183)) (node (lf 819738705199775878) (lf 33539064487979) (lf 66527500754985) (lf 3342701)) (node (lf 87971601793166) (lf 1026937276964864194) (lf 1666395641519816786) (lf 10469810204)) (node (lf 58827831877675) (lf 63228026200147) (lf 14020102025498287898684) (lf 136351119769646))) (node (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 14832803997) (lf 3473729)) (node (lf 50029725442059) (lf 102816283967642) (lf 8855486620552901755048) (lf 3375481)) (node (lf 1859747) (lf 15638012103) (lf 68727329415253) (lf 119857371365406)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 1056889) (lf 113262180548666)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (lf 166029410254886) (lf 1540282755513368598) (lf 3522845)) (node (lf 86321931657363) (lf 12282388631) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 102815008776331) (lf 139100905906333) (lf 62129722712109) (lf 86871619387416)) (node (lf 88858040197222780681601030) (lf 8634058123378647646346) (lf 2039991) (lf 14630469667))) (node (node (node (lf 335897) (lf 14630559834) (lf 335897) (lf 335897)) (lf 1466419) (lf 12765570287955625000986) (lf 3391789)) (node (lf 30238650327047) (lf 101717107974297) (lf 57731273252903) (lf 3457383)) (node (lf 121508719730837) (lf 1728707) (lf 9298240007367613317292) (lf 136349643374616)) (node (lf 11879653543) (lf 13893189830) (lf 16712016089) (lf 100067235512366))) (node (node (node (lf 112160656171146) (lf 16643981413) (lf 112160656171146) (lf 112160656171146)) (lf 133603213631667) (lf 68725718605853) (lf 3522871)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 13282196226605860028456) (lf 3457393)) (node (lf 10805829789) (lf 56630151012359) (lf 16443662563) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 139104127525053) (lf 13087719478))) (node (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 139103053717661) (lf 3178821)) (node (lf 32437673615371) (lf 4094124061) (lf 59930565173323) (lf 3539321)) (node (lf 1482915) (lf 50033081294923) (lf 66528305913909) (lf 128653464518686)) (node (lf 4094009387) (lf 16443449557) (lf 3195139) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 5973385241) (lf 3473695)) (node (lf 954862087250813074) (lf 3825655861) (lf 8634112179769926238370) (lf 3440987)) (node (lf 120409073868939) (lf 175930450870328) (lf 110016824881924623227781164) (lf 100065759117336)) (node (lf 100616656707719) (lf 761933) (lf 136355684073654) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 131956025983066) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 121510733373595) (lf 3457327)) (node (lf 87421443301523) (lf 136901614297241) (lf 1612345298024710182) (lf 3359083)) (node (lf 1288081172555055126) (lf 1679555) (lf 16175169768) (lf 10940022812)) (node (lf 15637815465) (lf 113813011087502) (lf 1121530463204868280) (lf 113261375242286))) (node (node (node (lf 113811198697611) (lf 128658296356966) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 16980353243) (lf 3440955)) (node (lf 972878684850667668) (lf 103916399648939) (lf 136904835915977) (lf 3424627)) (node (lf 1335331) (lf 113812943986823) (lf 16309313715) (lf 10603487262)) (node (lf 102815948431499) (lf 1089987672217763986) (lf 139104060407996) (lf 15369420854))) (node (node (lf 10403111059) (lf 1499191) (lf 6376087631) (lf 3342661)) (node (lf 50031738707979) (lf 33539064438813) (lf 1630362445917274154) (lf 3391869)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 139104664576213) (lf 138549069316126)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3326211) (lf 136351925076026))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 6376071191) (lf 3514795)) (node (lf 14161436819) (lf 1396146674501828646) (lf 14832836769) (lf 3457359)) (node (lf 102814874558611) (lf 8389107741) (lf 129758144512202) (lf 3383707)) (node (lf 30239724216359) (lf 129207314800843) (lf 9298276040563618513108) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 15369617486) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 16711885001) (lf 3227941)) (node (lf 2080579607) (lf 3825639449) (lf 893029) (lf 3514795)) (node (lf 51129237069845) (lf 1597507) (lf 139104127639725) (lf 119856968712216)) (node (lf 8486285992611741450374) (lf 13758980237) (lf 66527500640313) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 92484965266054652776169490) (lf 120960977551514) (lf 3309875)) (node (lf 100615985488019) (lf 1116994424628641944) (lf 1044962122311188646) (lf 3539307)) (node (lf 88521357615247) (lf 1745101) (lf 64329148555315) (lf 13087506460)) (node (lf 25841543503883) (lf 1728595) (lf 14020102025498824900700) (lf 128654538260526))) (node (node (node (lf 783713206178758790) (lf 131957099724906) (lf 783713206178758790) (lf 783713206178758790)) (lf 93091568025198314593337364) (lf 121510733389981) (lf 3375425)) (node (lf 32437539397651) (lf 103366643826858) (lf 136904835670185) (lf 3309941)) (node (lf 1368227) (lf 1035937878814244998) (lf 68727597867123) (lf 10603749406)) (node (lf 129205167022219) (lf 7852433491) (lf 8658067569) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 166029410254886) (lf 1540282755513466950) (lf 3522841)) (node (lf 46732801122323) (lf 12416639155) (lf 1769632) (lf 3408215)) (node (lf 120409073885339) (lf 139100906021037) (lf 1941613) (lf 3506559)) (node (lf 56628540203047) (lf 8634058124478226456770) (lf 9298276040562678857908) (lf 1597603))) (node (node (node (lf 13356032135) (lf 133054732320846) (lf 13356032135) (lf 13356032135)) (lf 131953275027628) (lf 1794139) (lf 3211559)) (node (lf 30238650327059) (lf 8120639513) (lf 1941733) (lf 3359079)) (node (lf 103914654638235) (lf 811075) (lf 9298240007368016167116) (lf 128653061865496)) (node (lf 7046766631) (lf 1695823) (lf 13872528070709319761976) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 51133398294557) (lf 3424567)) (node (lf 819742003734659206) (lf 33539064487963) (lf 66528037642281) (lf 3285391)) (node (lf 87971601760398) (lf 1630279) (lf 1666395641519816754) (lf 15369207836)) (node (lf 32438747488267) (lf 7718264915) (lf 139104664527069) (lf 138550143057966))) (node (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 16980353229) (lf 3506497)) (node (lf 50031738724379) (lf 1548349) (lf 9150634525732254580904) (lf 3408249)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 68727329415221) (lf 10604027934)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 1056881) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 1540282755110715414) (lf 3359007)) (node (lf 99516071190675) (lf 12282290327) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 120407194820747) (lf 851282596235411612) (lf 68727060930637) (lf 10200834072)) (node (lf 100617059377319) (lf 1679437) (lf 1990887) (lf 14631067738))) (node (node (node (lf 1138699) (lf 15369715802) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 12765570287955624935450) (lf 3359023)) (node (lf 2080563207) (lf 136901614297269) (lf 1612345848116297798) (lf 3506535)) (node (lf 8117414155484147122316) (lf 1859779) (lf 1974385) (lf 138548666662936)) (node (lf 12416524455) (lf 113813011087502) (lf 16712016057) (lf 102266258800686))) (node (node (node (lf 112161729912970) (lf 16644874360) (lf 112161729912970) (lf 112161729912970)) (lf 133603213598867) (lf 68725718491165) (lf 3211577)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 136905372803303) (lf 3482023)) (node (lf 10805829785) (lf 6912794631) (lf 16443662547) (lf 133051376877596)) (node (lf 102816082665643) (lf 120410819158163) (lf 139104597410012) (lf 113261912113206))) (node (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 139103053652125) (lf 3195205)) (node (lf 50029859659787) (lf 8389107771) (lf 58830516477995) (lf 3187075)) (node (lf 1417385) (lf 58829979639883) (lf 112434528969722038816768052) (lf 131951999451166)) (node (lf 7315365933) (lf 14564368533) (lf 3227907) (lf 128655343566906)))) (node (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 8120901657) (lf 3490079)) (node (lf 954862087519248530) (lf 3825655849) (lf 8929260084949279064226) (lf 3473755)) (node (lf 6862900449933387776138) (lf 175930450870328) (lf 139104396091627) (lf 102264782405656)) (node (lf 100617059360903) (lf 893005) (lf 2039929) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 133055537627226) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 120410684874907) (lf 3506479)) (node (lf 100615582834835) (lf 136901614280857) (lf 15638257863) (lf 3391851)) (node (lf 157236471259162) (lf 1745091) (lf 132506990739632) (lf 95667980976156)) (node (lf 15637881001) (lf 7583948877) (lf 2072701) (lf 119858445107246))) (node (node (node (lf 96217938911367) (lf 131956831289446) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 14832853149) (lf 3473723)) (node (lf 972878685320454294) (lf 103916399648923) (lf 128108608430249) (lf 3473779)) (node (lf 319523) (lf 127007083520135) (lf 16309182643) (lf 10940039198)) (node (lf 129205167038635) (lf 8929206032956583854226) (lf 1139544861982818492) (lf 126456051843126))) (node (node (lf 12013723795) (lf 31339772796967) (lf 6376087583) (lf 3211591)) (node (lf 87421711769747) (lf 68723570860061) (lf 1630361895557480490) (lf 3416479)) (node (lf 1876141) (lf 99740291233316286277107722) (lf 139104664576181) (lf 11677319203)) (node (lf 15906218155) (lf 6376071251) (lf 3350935) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 1876035) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 6376022087) (lf 3547567)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 1802456) (lf 3490127)) (node (lf 120407060603027) (lf 103916399665309) (lf 129758144512170) (lf 3408255)) (node (lf 56628003282983) (lf 120410416439435) (lf 9298276040563618513076) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 14564270233) (lf 3260709)) (node (lf 30238247673863) (lf 8120639541) (lf 958565) (lf 3162467)) (node (lf 10478164998020038606868) (lf 581699) (lf 139104396091597) (lf 10201374744)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 13872528070710125199448) (lf 16241279011))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3391797)) (node (lf 100615985488007) (lf 1116994424494424216) (lf 1908841) (lf 3178861)) (node (lf 88521357582479) (lf 1876173) (lf 64329148424243) (lf 113260167282716)) (node (lf 58827026571307) (lf 6107603027) (lf 14020102025498824900668) (lf 131953073193006))) (node (node (node (lf 927828394254614662) (lf 133056611369066) (lf 927828394254614662) (lf 927828394254614662)) (lf 12416622771) (lf 139103053766813) (lf 3408193)) (node (lf 50029725442067) (lf 103366643826842) (lf 9150666052579048063176) (lf 3342709)) (node (lf 1400995) (lf 1035941177349128326) (lf 66528306159701) (lf 13087522846)) (node (lf 6862972516324592599178) (lf 7852466261) (lf 1056893) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 20267261994) (lf 1540282755513466902) (lf 3375389)) (node (lf 29139004497941) (lf 100617327796375) (lf 1859683) (lf 3424599)) (node (lf 102815008776339) (lf 139100906021021) (lf 68727060930667) (lf 3539327)) (node (lf 56628003266567) (lf 8043708269824413548682) (lf 2040051) (lf 13825064995))) (node (node (node (lf 891803995751956615) (lf 136353267253326) (lf 891803995751956615) (lf 891803995751956615)) (lf 131953275027624) (lf 50033349713947) (lf 3326247)) (node (lf 2080563219) (lf 66524279021593) (lf 2007269) (lf 3408231)) (node (lf 121506840682651) (lf 1630403) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 466985) (lf 1504253957890457670) (lf 16712114409) (lf 16912449571))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 133602810945683) (lf 68725718605901) (lf 3473719)) (node (lf 31337759301653) (lf 33539064422427) (lf 13282160193960349040680) (lf 3375473)) (node (lf 87421510402190) (lf 6912860231) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 58827831894059) (lf 6107586579) (lf 139104664527037) (lf 102266795671606))) (node (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 14832738461) (lf 3522881)) (node (lf 32437673615379) (lf 4094124085) (lf 9150666052578913616040) (lf 3424633)) (node (lf 1384611) (lf 127557845983430) (lf 68727597867093) (lf 15369224222)) (node (lf 8633913991695749628042) (lf 16443416787) (lf 3162371) (lf 12483076154)))) (node (node (node (node (lf 1597587) (lf 16241279043) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 1777753) (lf 3408159)) (node (lf 117108525703317) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 68727060930605) (lf 10939990040)) (node (lf 96218610196615) (lf 630859) (lf 1990839) (lf 1876003))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 12765570287405265141786) (lf 3408175)) (node (lf 3691241495) (lf 101717107875993) (lf 1612345848116297766) (lf 3539303)) (node (lf 1302559) (lf 1459221260487196738) (lf 1657395039200706664) (lf 86871887822876)) (node (lf 15637749927) (lf 13893189774) (lf 16711884985) (lf 11677491246))) (node (node (node (lf 96217938911371) (lf 16912449637) (lf 96217938911371) (lf 96217938911371)) (lf 8929061901273753084066) (lf 14832853205) (lf 3359035)) (node (lf 828750302635278484) (lf 1414163272302936090) (lf 132506789404873) (lf 3359091)) (node (lf 10805813401) (lf 12027736546106338197510) (lf 16443662515) (lf 136349911810076)) (node (lf 96218878664843) (lf 133605361344659) (lf 139104597409980) (lf 119858981978166))) (node (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 9298154428528259072156) (lf 3227973)) (node (lf 50031738740763) (lf 33539064504349) (lf 1630362445917470794) (lf 3219847)) (node (lf 1482921) (lf 50033081278475) (lf 112434676557187076642734132) (lf 133051511095326)) (node (lf 1351139265865949226) (lf 16443482325) (lf 3260675) (lf 131953878499386)))) (node (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 66526426865689) (lf 3522847)) (node (lf 1237015) (lf 3825655833) (lf 8929278099347788546210) (lf 3490139)) (node (lf 8043492070650799079562) (lf 21475885116) (lf 132507057873101) (lf 10201096216)) (node (lf 127005875364007) (lf 7315628109) (lf 66528306077785) (lf 15704342563))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 120960977617098) (lf 3522863)) (node (lf 87421443301511) (lf 136901614182553) (lf 15638257831) (lf 3441003)) (node (lf 157236471259158) (lf 1679561) (lf 16175169712) (lf 100066027552796)) (node (lf 1044936280432255142) (lf 647245) (lf 68727329366109) (lf 11677769774))) (node (node (node (lf 113810124955783) (lf 133056342933606) (lf 113810124955783) (lf 113810124955783)) (lf 4094074931) (lf 139103053766869) (lf 3506491)) (node (lf 1269787) (lf 103916399583387) (lf 136905372803273) (lf 3506547)) (node (lf 352291) (lf 127007486173319) (lf 133605898215603) (lf 95668115193886)) (node (lf 102816082649227) (lf 1089990970752647314) (lf 1056863) (lf 128655075131446))) (node (node (lf 14161207443) (lf 31339772796951) (lf 778319) (lf 3244363)) (node (lf 87421711769739) (lf 8389107765) (lf 130307900334283) (lf 3441021)) (node (lf 1876149) (lf 120410416455883) (lf 139104933028053) (lf 11678277678)) (node (lf 12685025453) (lf 5973368903) (lf 3416479) (lf 13825065027))))) (node (node (node (node (node (lf 1204359) (lf 1876163) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 6376022039) (lf 3383707)) (node (lf 1220629) (lf 1396146674501730326) (lf 14765719712) (lf 3539279)) (node (lf 102814874558603) (lf 139100906021045) (lf 129758144315562) (lf 3441023)) (node (lf 56628540153895) (lf 129206509461643) (lf 9150688575524852891828) (lf 1597475))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 16711884953) (lf 3309861)) (node (lf 1677910023) (lf 3825541145) (lf 1876195) (lf 3309923)) (node (lf 1279072875734867994) (lf 614467) (lf 139104396091565) (lf 15369175064)) (node (lf 1384489) (lf 15906480269) (lf 13872528070710125199416) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 102816619602099) (lf 1810525) (lf 3359031)) (node (lf 711652314142883974) (lf 1531963) (lf 66528037642343) (lf 3244397)) (node (lf 87971601793174) (lf 1876181) (lf 63228563054643) (lf 119857237147676)) (node (lf 32438613270539) (lf 7718215763) (lf 14020102025498824769596) (lf 133052584837166))) (node (node (node (lf 927837190347636870) (lf 136355146301546) (lf 927837190347636870) (lf 927837190347636870)) (lf 12685058227) (lf 16980353237) (lf 3440961)) (node (lf 32437539397643) (lf 103366643761306) (lf 9150666052579048063144) (lf 3252619)) (node (lf 1466531) (lf 14564270279) (lf 66528306159669) (lf 113260301500446)) (node (lf 8633913991695816810658) (lf 7852499029) (lf 8658034801) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 15705071722) (lf 1335435) (lf 1335435)) (lf 20267261990) (lf 1540279456575832086) (lf 3391773)) (node (lf 46731190542357) (lf 12282388647) (lf 63229100089443) (lf 3473751)) (node (lf 120407194820755) (lf 139100905971869) (lf 62129722712141) (lf 85772107743256)) (node (lf 56628540137479) (lf 8634004080183119200394) (lf 2040039) (lf 13825761358))) (node (node (node (lf 204807) (lf 138552290541646) (lf 204807) (lf 204807)) (lf 131953275011240) (lf 12765570287955625001034) (lf 3162411)) (node (lf 3691175955) (lf 94300641405253634983526424) (lf 1892455) (lf 3424615)) (node (lf 121508719763613) (lf 1663171) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 7046897705) (lf 113813078204559) (lf 16712114393) (lf 16912769148))) (node (node (node (lf 94568470126730) (lf 16242221170) (lf 94568470126730) (lf 94568470126730)) (lf 102816619585683) (lf 51133398229021) (lf 3506487)) (node (lf 3825410071) (lf 32439015923739) (lf 13282196222757368004648) (lf 3441009)) (node (lf 88521357631641) (lf 5302181895) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 58827026554891) (lf 7718199315) (lf 139104664395965) (lf 12214362166))) (node (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 16980353181) (lf 3547567)) (node (lf 50029859659795) (lf 4094124077) (lf 1925227) (lf 3449251)) (node (lf 1417379) (lf 1663051) (lf 68727597867061) (lf 126454441230366)) (node (lf 1417261) (lf 14832836821) (lf 3187075) (lf 15369453626)))) (node (node (node (node (lf 873787397950750854) (lf 16241942642) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524477583) (lf 8120901717) (lf 3440927)) (node (lf 810733705035423890) (lf 1515577) (lf 133606435250403) (lf 3391835)) (node (lf 120409073868947) (lf 21475328056) (lf 110016824868412175078228012) (lf 95667712540696)) (node (lf 127005338443943) (lf 6241755211) (lf 1892535) (lf 1876131))) (node (node (node (lf 5033385995) (lf 128657491050586) (lf 5033385995) (lf 5033385995)) (lf 32439150206995) (lf 121510733439179) (lf 3440943)) (node (lf 3691175943) (lf 136901614297257) (lf 1612345848116068390) (lf 3342697)) (node (lf 157232243359766) (lf 1646787) (lf 132507057856689) (lf 10469269532)) (node (lf 12416589993) (lf 13893157006) (lf 136905641238745) (lf 13087653934))) (node (node (node (lf 113810124955787) (lf 16913309820) (lf 113810124955787) (lf 113810124955787)) (lf 8929043885775664726162) (lf 14832853197) (lf 3391803)) (node (lf 972865490711134356) (lf 1414162721943142426) (lf 132506789404841) (lf 3391859)) (node (lf 88521290514584) (lf 127007486189767) (lf 16309313747) (lf 138548935098396)) (node (lf 129204361732267) (lf 981901281160872082) (lf 139104597278908) (lf 12214640694))) (node (node (lf 14161191059) (lf 16443154581) (lf 778331) (lf 3293509)) (node (lf 50031738707987) (lf 68723570860085) (lf 1630362445917470762) (lf 3375485)) (node (lf 1876137) (lf 58829979607051) (lf 139104933028083) (lf 136350046027806)) (node (lf 11879686315) (lf 14832803989) (lf 3293443) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 119860592590926) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 16711885013) (lf 3178789)) (node (lf 1677910035) (lf 8120639543) (lf 827491) (lf 3539291)) (node (lf 8043618171440365453450) (lf 21475885112) (lf 132507057873069) (lf 13087473688)) (node (lf 127005338427527) (lf 14832738507) (lf 66528306077753) (lf 15704809578))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 990912328639266970) (lf 3162419)) (node (lf 100615985504407) (lf 833265998702641304) (lf 15504007335) (lf 3457387)) (node (lf 1288081172555055126) (lf 1745097) (lf 16175136944) (lf 102265050841116)) (node (lf 1400875) (lf 925775) (lf 68727329366077) (lf 15369355310))) (node (node (node (lf 113811198697607) (lf 136354877866086) (lf 113811198697607) (lf 113811198697607)) (lf 4094107701) (lf 121510733455517) (lf 3522875)) (node (lf 32437673631771) (lf 102816351084699) (lf 136905372803241) (lf 3539315)) (node (lf 417827) (lf 1035941177416278210) (lf 1099011914909499570) (lf 100066161770526)) (node (lf 129205167055019) (lf 1744981) (lf 25636634718) (lf 131953610063926))) (node (node (lf 12013756563) (lf 31339772698647) (lf 778271) (lf 3408207)) (node (lf 102815008792731) (lf 4094009373) (lf 130307900137643) (lf 3539325)) (node (lf 1026919682631073954) (lf 129206509478091) (lf 139104933028021) (lf 12214255651)) (node (lf 11879686285) (lf 5973368855) (lf 3449251) (lf 13826023502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21de192832b0965 0x21e60ad81610969 0x198c355c7030d55 0x184e381861290f7) (w 0x1bbc31b487d8cc6 0x220602283b490ff 0x4e2441c7030cc5 0x1814336488581ea)) (q (w 0xc7c301866a8cdb 0x37417248878c36 0x222e37786ec9113 0xc7c2d3888d8cce) (w 0x1bb437786ce911f 0x224638186328d9f 0x177a449c4c70b49 0x1ba244ac6070e02))) (q (q (w 0x1c0c38048978e06 0x226e38186549133 0x1bb42ff8667063d 0x1ac244ec5a90ddb) (w 0x228625c889f8c02 0x177c44cc8990dd1 0x18ca452c8931147 0x225c32348a79106)) (q (w 0x22a61c1843c912f 0x22ae19783330a05 0x1b32456c34b0761 0x10c1da48af8e06) (w 0x22ce1c284431163 0x1b1a45ac6050c39 0x145e28b86230dce 0x82a311c1df0445)))) (q (q (q (w 0x6fc17346c78316 0x22e601183b6916f 0x83245dc25105c5 0x522319c6070c66) (w 0x1c2c2ef48bd81f6 0x177c302870c917f 0xbc43a848c18c3a 0x23161a583b69187)) (q (w 0x52a463c18b041d 0x3d409d48c9817a 0x23360e6820c9197 0x5a467c75d0ec2) (w 0x18fa468c16704a6 0xbcc18c463f8de6 0x16ac367853491a7 0x23562f0850d098e))) (q (q (w 0x1752444c2eb1111 0x198a46bc1f903f6 0x146c29c48d99136 0x1d141c1874e91b7) (w 0x146c28148dd8e8e 0xc7443e813c91bf 0x238e212848a91c3 0x1f4a472c0610291)) (q (w 0x5a473c7b100c2 0x1ebc40e87cb00aa 0x23ae369868291d3 0x1a12476c4270b71) (w 0x17fc32546858d46 0x1be437d86648bff 0x1da2478c31d11df 0x42400b48f388ee))))) (q (q (q (q (w 0x1c0c34a4109820a 0x23d6301865c8d2b 0x185447bc6fb0cad 0x23d647a869c91f3) (w 0x1f9c3c281090fd5 0x200c3c980168213 0x42c08181070f27 0x1a5437b41098212)) (q (w 0x23f623b883e91f7 0x23fe3d7881d002d 0x1e163f38785002d 0x18a419a85fb0cf1) (w 0x240e38385de9203 0x10841a4846b0911 0xd22482c48b084a 0x110a483c46b08ce))) (q (q (w 0x2412484c46106fa 0x207a485c8031066 0x207a486c7bb00c2 0x1222487c79300ae) (w 0x180431c491188b2 0x19a6334820f1227 0x1bda48ac057002d 0x11fc3bc49179122)) (q (w 0x246e23f87669233 0x247600880150235 0x1f5248dc47d1235 0x11dc419491f88ee) (w 0x1e5e3cb80169243 0x248e0878113002d 0x249619783310879 0x16a2493c7030c8d)))) (q (q (q (w 0x249c3314929911a 0x13d2496c2871257 0x193a497c49f0946 0x12b42e9464f8c06) (w 0x1bbc34649318956 0x104449ac6171267 0x24e63818688926f 0x17fc30b493b8dd2)) (q (w 0x1f443c08016927b 0x24fe36987088f03 0x83c31cc5df0c72 0x18f6302863c9283) (w 0xd224a1c693041e 0x1bec37c494588c2 0x2526301861a928f 0x18824a5c8830d11))) (q (q (w 0x194e0b586530dea 0x242a4a6c0610299 0x18410f490b88b2 0x83c301863a929f) (w 0x19c419a46038c36 0x12ac25685d492a3 0x215c3d7817e92a7 0x5ac2fd86288f5f)) (q (w 0x18a603e84408bf7 0x51a4aac0550291 0x256608689578172 0x5324adc04905c5) (w 0x4343c9495d822a 0x8724afc1150222 0x1540a6496183be 0x43400b49638222)))))) (q (q (q (q (q (w 0x24b419049658222 0x145e28b816a92cf 0xc724b4c4970a09 0x1bec34b496b8cd2) (w 0x4da4b7c68b12db 0x17a43bb4971927a 0x25d6483848492e7 0x18624bbc8b5026d)) (q (w 0xf2c3b4461991d6 0x25ee44f868e92f3 0x21fc325497d896e 0xfdc098809a8c97) (w 0x11fc3ae413184e6 0xec4023806290ff 0xcb41b1497f876e 0x260e23f876c9303))) (q (q (w 0xec4197839f0691 0x24dc09e49858912 0x1a024c4c75d130f 0x11fc479498b8dde) (w 0x26361c2843c91e7 0x88a4c7c47f0ec9 0xf2c41a4991833a 0x1d5a4cac85d1327)) (q (w 0x1c024cbc2f305e2 0x26662ef831d1106 0xbc43a6499b8606 0xbc43fb499d8fe2) (w 0xc0c3e5499f8ea6 0x11fc3bb49a18e76 0x221e443813c9347 0xabe4288653055d)))) (q (q (q (w 0x194e3be87b7002d 0x1e3e3ff878f002d 0x1dd44d2c48f0ee1 0x26e134809a934f) (w 0x1d320d1c1630345 0x26a63f8876f01be 0x186c385c6a30e15 0x26ae460813c8c37)) (q (w 0x14fa4d6c24705c5 0x180436849af86d6 0x26c626a836c8da3 0x1ba44d9c7030d71) (w 0x26de1ae83b6936b 0xb0616181750581 0xc7a161c5dd0dd9 0x62c334c5dd0cd2))) (q (q (w 0x26ee331831e9373 0x1bbc36c49bd8c0e 0x1ae24dfc6590db3 0xc7a457c535115e) (w 0x1c0c36a49c18bba 0x2716285853c9387 0x51a4e3c1bb0a7d 0x220c35c49c9829e)) (q (w 0x93c17246b98636 0x272e0db82289107 0x2736196832f0761 0x273e2e388ef0635) (w 0x27463ea818b1069 0x16aa4e9c6fb0c91 0x12ac29749d58dd2 0x14f419e852e93af))))) (q (q (q (q (w 0x276629f84a909d6 0xa41db49c7938e 0x99413682e493b7 0x277e4a386ea93bb) (w 0xc6c4f0c8d905a5 0xba40fc81e893c7 0x1744b289e585ca 0x1bcc2f649e780ae)) (q (w 0x5ac001861f13d3 0x27b60e281cf13d7 0x1b5a4f7c5630eed 0x100c14249f18df6) (w 0x17f437486490b52 0x177436a86d70c0e 0xa1444b85a88807 0x100c2a6840707f6))) (q (q (w 0x17744dd44038bba 0x17f60e68210880f 0x14e236ac24f13cd 0x1bec35648978a16) (w 0x198c18e46d78dae 0x279e4f787789377 0xc724f7c3030639 0xbcc453c20d114e)) (q (w 0x8c414a49f38bba 0x27de0e689f293eb 0x17b62f785ed0005 0xeda2f7c3850769) (w 0x18a40a649f98056 0x158c2a64629821e 0x191c303840693f7 0xc724fec287080f)))) (q (q (q (w 0x7dc0f549ff91b2 0x280e37d86349403 0xbcc18e46578cae 0x171a503c663140b) (w 0x27e41114a0991e2 0x88c50082209417 0xa144de86469403 0x58c0b28222937b)) (q (w 0x1cc2500ca01141b 0xb52507c29d053e 0x7343e44a1191b2 0xa7c3d84a138ff2) (w 0x285e08a8440942b 0xa1a45bc2eb116d 0x181432f4a198316 0x286e2b185c68c0b))) (q (q (w 0x53250ec29f1059 0x1841da4a1f813a 0x5a4253849a9443 0x289602e814a9447) (w 0x1422300c6010c99 0xb52513c0490096 0x181c1118655037e 0x28a61c183b48cab)) (q (w 0x28ae02280470a11 0x8f4516c5630805 0x28c614f831e945f 0x16aa4eac4c713a9) (w 0x146c2824a33898e 0x28de2b085d2946b 0x278e2ee82f113c5 0x175a51cc1df043d))))))) (q (q (q (q (q (q (w 0x278a51dc56105d6 0x1fa43a28a3d847a 0x290628d85d2947f 0x206a521c1430769) (w 0x163424d4a45853e 0x165c24d4a478b1e 0x11744a2449b8b2a 0x292603e8146928b)) (q (w 0x292e0bc858711ad 0xa12526c3f10b0d 0xa12527c31b1256 0x9ac2eb497192e2) (w 0x15242858a3694a3 0x292e52581e894a7 0x295622385610bad 0x1afa52bc1170881))) (q (q (w 0x196e32d8a598da6 0x296e2ec82750ba5 0x29760fd8201043d 0x297e0fc81fd043d) (w 0x87a530ca5d0bb2 0x9c0d24a638362 0x299610f82230362 0x299e50080490445)) (q (w 0xb4a300c6010d61 0x196c16a4a69847a 0x142c2e9465b89f2 0x29b637d86ba94d7) (w 0xfb41ec4a6f8c92 0x29ce175831c94e3 0x130a53ac4d50a71 0x280c35d4a778302)))) (q (q (q (w 0x280e08a82e88d77 0x111253cc3f50bb1 0xc6a53dc32f0662 0x158c4174a7d85d6) (w 0x174030865294ff 0x2a0e1c184449503 0x130a464c05d1191 0x5944f24a85898a)) (q (w 0x106c2d549e585d2 0x2a262ee8a32950f 0x1212545c50d0b91 0x1aba546c3e907d6) (w 0x115c1a44a8f8dde 0x2a4e1f783489523 0x8ba54ac4570879 0x6e42754a9782f2))) (q (q (w 0x122254cc5390a7a 0x108c1a44a9b82a2 0x2a7e1b38348953b 0x11024e9c9d30d2d) (w 0x11545484aa1873e 0x2a9620d85a89547 0x5cc1154aa78ac6 0x294c27a422b845a)) (q (w 0x12dc3008286845b 0x294e0f082228c03 0x1722554ca5909f1 0x734286820d122e) (w 0x1841dc49178bba 0x2ab623b87929557 0x1c5638f8715002d 0x19c2325c64b050d))))) (q (q (q (q (w 0x27a619a800313d2 0x34c0478089005e 0x173c13a858a811f 0x5b60b68016955f) (w 0x2ac623e8477103d 0x1e3a559c47d1045 0xf040474ab588fa 0x2ae612882e8956f)) (q (w 0x174a480c90102d5 0xfa421e4abb87e2 0x2afe23e87fe957b 0x2b0622a84570692) (w 0x1ee2561c47d104d 0x11f44144ac588fa 0x2b2623b87ea958f 0x8f442e818b0f8d))) (q (q (w 0x181c3238285050e 0x181e2ee831f0cc6 0x1eea323c4771069 0x11dc3914acb88ee) (w 0x1ec414e8716959b 0x2b4623b8838959f 0x1f1224cc4a70931 0x278418e4ad3877e)) (q (w 0x2b560a9895893c3 0x175a56bc3830761 0x28544de4ad988b2 0x111256dc7b10f92) (w 0xb6c08d4aa19542 0x28c09c4add80fe 0x1bec30a4adf88fe 0x177c44c85a895c3)))) (q (q (q (w 0x1c12571c5631133 0x177c2178ae592da 0x10c44e9828495cf 0x27a24e9c3cb047a) (w 0xe3a574c37106ea 0x2bae220843d0096 0x24f6142893d0279 0x2bb62f283030635)) (q (w 0x24a62f489290635 0xb92297c3a50a5d 0x17ac2ef4aef822a 0x13ec167854e95e3) (w 0x2bce28082e8859f 0x14fa57ac50d09e9 0x2b8434b4af789a6 0x3d4219888515c3))) (q (q (w 0x19bc30e813e95f3 0x27a230ec47b0e1a 0xd2257dc3cd078a 0xc7a57ec4250842) (w 0x107c54e4aff8556 0xdcc0708432953b 0x14e4100852e9603 0x1b3429a4b038a7e)) (q (w 0x1afc369869a960b 0x2c1e27d842f0d7f 0x2c26135827505c5 0x88a585c0df0271) (w 0x12c4584a6394c6 0x177c30d813a961b 0xdfc29085028c37 0xa143278690961f)))))) (q (q (q (q (q (w 0x1bbc34083ac8c9f 0x25439d4b118d1a 0x1f1428d87ca812b 0x4f2589c5e70bc2) (w 0x4e258ac40d126a 0x24dc09c4b179182 0x19e419a4937816a 0x2c660d881a28cf3)) (q (w 0x1c2e2ef870b0d21 0x23044424b1b8822 0x2c7638285de9183 0x1be637c86fb0e09) (w 0x2c862e18b1f8bbe 0x12cc2ef893f0d61 0x532358c7c5098e 0x23bc2e4493f80ae))) (q (q (w 0x2c9602b83b89647 0x2c9e3db83630761 0x2c6a594c6a30d21 0x1be42e44b2b816a) (w 0xfd424246f98bbe 0x2541fc4b2d87e2 0x122a04ac44708a2 0x1c5c2108b2f82a6)) (q (w 0x1a8c34884110152 0xd34595875d117e 0x2c9c598c7b908f2 0x16543d887c10f76) (w 0x2cd6302870c9667 0x177a59bc5df05ae 0x11e405a80e10c3a 0x1874597875c8c3b)))) (q (q (q (w 0x1c5c24284690e76 0x1ec459984150836 0x1ee42c687c90b2a 0x10f2593c7bb164e) (w 0x2c9e5938b3388aa 0x1c2436986830759 0x1b4e1f884848d07 0x2bc259cc66d15d9)) (q (w 0x2bc658287030e02 0x1c34328c66f0ca1 0x522582c5df050a 0x287c3ae4b3b808e) (w 0x1ee41a68b2b0822 0x2cf65138387008e 0x2cfe05482a11609 0x11a42e482fb0e75))) (q (q (w 0x1c5c21083f9088e 0x234403a87b3167e 0x1bdc3468b3d002e 0x1c0438387030dde) (w 0x1ec43db877d0bbe 0x157c118858d0f92 0x121259ec7c10b2a 0x1ec459f87170842)) (q (w 0x1efc59e87cb120e 0x1f243db85950a16 0x157c1188acb0b1a 0x2cf659384fd165a) (w 0x1cec0a980e10eb9 0x111c234848b0866 0x1c1437d8697090a 0x106c38b836f0bbe))))) (q (q (q (q (w 0x1eec5658b3d082a 0x2cf62c687c9164e 0x1df44918b2b0eb9 0xbec37c49238f6e) (w 0x1cec2af88d10f66 0x1edc223845f07ea 0x2d0620a84848df3 0x2b1437c84411246)) (q (w 0x110403f855e8df3 0x1be43e5845d0af2 0xe243dc8017069a 0x16543d88b3d0706) (w 0x1edc3be8b2709fa 0xec237cc7c10a16 0xb4a491c3b5004a 0x248c5984b2785f6))) (q (q (w 0x1be42ca87b10f82 0x2f406b4b318f76 0x1cec30e875d02a6 0x1ee424283f708d2) (w 0x105420d87171246 0x1f242ca87b11662 0x35e3dd86f90b1a 0x187605a8a151609)) (q (w 0x1ba4582ca150b55 0x18743d84b318e06 0x2cfc0a987168c3b 0x2a041db80290296) (w 0x1c002861d0eba 0x16343e485950f62 0x232230ecacb0462 0x18742af4b3d82a6)))) (q (q (q (w 0x1edc06b84fd071a 0x1be459680050686 0x177a30ecb3301af 0x1be61a686838d06) (w 0xdbc1c187b9158a 0x164c3e080d70c3a 0x2c4c2c687c881af 0x248c1b140d781ae)) (q (w 0x54c3ae43638762 0x2d042148b2b0c3b 0x1ee41a684850912 0x10f43d88acb06c6) (w 0xe843e085950b1a 0x14743e285e3074a 0x35c1a485210f96 0x35e2c987bf0f6e))) (q (q (w 0x1212599c0b50271 0x1bcc3384b43874a 0x15b424a83350d4a 0x1acc44984b30ce3) (w 0x1a4438186a30dd2 0xd34263840b0d12 0x187630e87168d13 0x1a22348c4c70965)) (q (w 0x19d419a46898776 0x2b145a086888ceb 0xe941b187cb0f72 0x1dec3da83a10a42) (w 0x1f0427787b70f7a 0x1a263e287c91626 0x1a24589ca8d0691 0xf0c2a087b70f7e)))))))) (q (q (q (q (q (q (q (w 0x1a262c6859301ae 0x2d16217836f06c5 0x35c344851d1625 0x174a06bc7b70f7e) (w 0xdfc1b146898aee 0x2a525a4c349168f 0x19dc19a4a958702 0x2d2e23d85de8cef)) (q (w 0x1342384c7090bbd 0x6ae25984b90356 0x111234ec6a30d39 0x2cd42ef46a38232) (w 0x2d3605a8284966b 0x1f025a7c8a50f89 0x2d3c3e046b18d62 0x2d4654c87c4969f))) (q (q (w 0x1414281804d0719 0x2cd659a82d296a7 0x22a24c5c98b0d5d 0x2d5e5658b5588aa) (w 0x122a5acc4670ba5 0x12343584b5b882a 0x1edc2158b5316bb 0x1f043dc834d0686)) (q (w 0x2d861a6893696bf 0x197c0df823105a1 0x123433785050abe 0xbec2ef86b10e1a) (w 0x40408a873b0f66 0x2d0406e8b610eba 0x2d7c3dd84550882 0x16343e485950f62)))) (q (q (q (w 0xd3406b8b590f96 0x10c232fc7c10f72 0x2a6432f4b5f81ba 0x197e06b858d0f7e) (w 0x10cc2fb80f30005 0x1a9c04a836f0d42 0xf340c787170a06 0x105420d848d092a)) (q (w 0x2cac3588413096e 0x13bc3de877b0f6a 0x2d43e087c5098e 0x1a3438286fb0d2e) (w 0x2d2c38386ef0d5e 0x1c5c04a8b44879b 0x1edc20a841b07fa 0x1ba434b83cd160a))) (q (q (w 0x1c0438287030df6 0x1f1426387b11696 0x24540a443cd8f82 0x1c5a34bc96512b2) (w 0x1d7420a841b165e 0x2d643e5865f079a 0x35c2ca858d0f92 0x9fc25b47058a82)) (q (w 0x1a3435785ab0822 0x1c1c38186ef0dd2 0x1ec438285df0e02 0x1f243e087c5098e) (w 0x10c2346c5950b1a 0x3ac357c5df15ca 0x1a5c23487b30e76 0x2540a98b3d090e))))) (q (q (q (q (w 0x105420d83fd0e2e 0x122a04ac7b70efa 0x1c021fec48907de 0x1a3404a85df1662) (w 0x16542a083cd0eba 0x197c06b8b590f96 0x16343e487c5098e 0x2d543dd8a990f82)) (q (w 0x163406b87bf0cbe 0xe7c5ae8502812b 0x1f043dc834d1682 0x2d3c33886b0879b) (w 0xd343de877b0f6a 0x241c2e9465f8f82 0x13bc1e6865e8ce3 0x1f2c54c87b90726))) (q (q (w 0x35c2a08b490ce2 0x2541a4858d0f92 0x2d2204ac7bf0f6e 0x1edc3df8ac516ae) (w 0x2d241e688a48d1b 0x1efc3e28b2d0692 0x16343e487c10f6e 0x35c34680950ac2)) (q (w 0x35c2c687bf1532 0x2542f38b50812b 0x35c3df858d0f92 0xb640fc81e4812b) (w 0x1a362698538879b 0x24a204ac5930129 0x38409d46978556 0x1c0e14e831e8e03)))) (q (q (q (w 0x26a382c3331445 0x5a424c409b80ea 0x9660b382588933 0x160a0d0c1630341) (w 0xcc41eb4583895a 0x161e256858687af 0x12722c4c4ad0b11 0xcb41b2449d82d2)) (q (w 0xd7e196835e86cb 0x95a1b0c32d06c1 0xcc41ed425782ce 0x7960b281e487b7) (w 0x7aa0f3c16503cd 0x5940f441eb82ca 0xe36197838c83d3 0xf721ecc33107b1))) (q (q (w 0x58c0d243dd8662 0x16162568584834b 0x162a12ac16704a9 0x5940f6458b895a) (w 0xe46197839083db 0xe3a296c4ab0a59 0xcbc1c5438f865e 0x139e25484e68717)) (q (w 0x13a2272c4a909c9 0x12a427644e98952 0x14c6255853089db 0x13aa295c4ab0a55) (w 0x15c54044eb8952 0x1df61988a708e0f 0x291a3dac4ad1499 0x5a424d491582d2)))))) (q (q (q (q (q (w 0x25661fa8aae8937 0x224a1e6c1670799 0x128426648938bce 0xdee193837a899b) (w 0x133a1bcc32706f1 0x128426844cf8942 0x15d6252857489a3 0x9122b9c4a50ae5)) (q (w 0x57c121424582be 0x6460ad81908487 0x74228cc4a30a31 0xc941aa41d182ba) (w 0x124e0b0849286ab 0x1252248c1610921 0x11ec442449582c2 0x259602a8a52910b))) (q (q (w 0x17ba506ca0d14c9 0x1ea41574a2380ae 0x27b60ae89ec855f 0x2bea523c32715d1) (w 0xcf44c24a4d8652 0x266e2f2899a930b 0x1b52525c1651495 0x21fc4c446d58026)) (q (w 0x17de2fb80029313 0xa2fcc5f90005 0x17cc00145f18be2 0xe2fa80028be7) (w 0x5aa2fac61f02d5 0x18940b5461f8c42 0x5ae313816a8c43 0x98a0fac63103e9)))) (q (q (q (w 0x19cc19a42638c8a 0x177e38685de866b 0x7d2307c6fb0c1d 0x1bec13141f58df6) (w 0x1826377860884c7 0x1842305c66f0c15 0x1bcc35246118cde 0x189e379862e8c4b)) (q (w 0x187a2f8c6f50be1 0x1bd419a461f8dea 0x17ce37385f2866b 0xa317c6e70ce9) (w 0x1b2c31040038d96 0x17de35085f68c43 0x18b2318c6a10ced 0x19842fc462d8cc2))) (q (q (w 0x58e0b180168bf3 0x5a0b8c171002d 0x56400b416982d2 0x5960b2801682b3) (w 0x5a0b3c167002d 0x1e2400b416f82de 0x19863ad80168c8b 0x5a337c79b002d)) (q (w 0x1e8c00b46738f4e 0x19de39c80168ceb 0x5a350c7ab002d 0x240bf40178f3e) (w 0x3e007817e8013 0x5fa009c01302fd 0xcac249417f8f16 0x124619584908927))))) (q (q (q (q (w 0x124a24ac32b0929 0x127c2484493893e 0x125624f84948923 0x1262352c8070f2d) (w 0x129c24e46cb8666 0x1b9e1998914893b 0x256224dc3330935 0xccc0b446ef895a)) (q (w 0x5663c3815882d3 0x5fa191c3230c89 0x1d94330417f900e 0x1986405866e8c8b) (w 0x19d2337c8170ce5 0x1d0c33b46739026 0x19de40d86a08ceb 0x234a00bc80f002d))) (q (q (w 0x11fc59946a18bca 0x1bd623d8af88de7 0x1b5237dc3451309 0x11dc4e946d580c2) (w 0x1ce64bd84b28e1b 0x2543df87b71625 0x1e2620b86308eb7 0xe7c54c8b410cbd)) (q (w 0x1f2c56287b90bc2 0x19c45a487c90a06 0xe4c2a9858d0aae 0x1efc3db875b0686) (w 0x25406b84ef0a82 0x13ac29f40958b26 0x35e4eb820102e6 0x3ac59343939532)))) (q (q (q (w 0x3c00481668cbf 0x1d6e23684888ce3 0xc6a3c5c4470911 0x25b458e479785e2) (w 0x1e7e1b98ae68f37 0x24f23d1c3a50a79 0x11ac24247a78142 0x245630881268f57)) (q (w 0x24024acc9df1125 0x1240f4497b8992 0x3404089e4930b 0x294e44a866293a7) (w 0x25b42e388890861 0x222644a8b1d0dee 0x1032321c5f70c85 0x10a2532c5a91276))) (q (q (w 0x12242428a7182a6 0x2abe051813c9503 0x2bb2572c37d06c5 0x2b9e44a8663142a) (w 0x119c23487cb0e76 0xd242c687c90b2a 0x2ba656587b70f7e 0x157c38b8231167d)) (q (w 0x1b4c24283e90842 0x16543d8849915d2 0x1efc1a4858d0f92 0x17a404a8acb0f6e) (w 0x2bfa369c58d0f92 0x8c414285ff0cce 0xfc438b855f0152 0x12642428a150842))))))) (q (q (q (q (q (q (w 0xf4404a858d0f92 0x1edc3df834908aa 0x17a42ca87b10da6 0x1be2369c58d0f92) (w 0xe7c1b187b906e6 0x2b2c36987c10f6e 0x25604a87c30f76 0x1d7437cc0e10de5)) (q (w 0x10a40aa81530e76 0x177c45a8489090a 0x16342ca87b1012a 0x1eec56586d30686) (w 0x2ba62928a98812b 0x17842f387cb0f8a 0x1b4c2c687c90f7e 0x1d7405a898895f3))) (q (q (w 0x1054214834d02a6 0x2b9424484850f72 0xd0c57c809508ae 0x16542c687b10da6) (w 0x24f204ac7c10f6e 0x186409d46d3816a 0x25bc21a4619875a 0xec40238390927b)) (q (w 0x8044eb4af9876e 0x14b257dc5390a7e 0x2d64582c5d70406 0x2c9e18085fa9627) (w 0x27a2595c9a10639 0x11445804b2d869e 0x2cce57f87169663 0x8044e54b4582aa)))) (q (q (q (w 0x2d3e05189aa9697 0xc7a5a8c04503d1 0x2b3e5678b5594a6 0x2d6618f888d0b55) (w 0x47a5aec539098a 0x7244804b61800e 0x2d961d085d896c7 0x135c5b3c1fd0451)) (q (w 0x149429c853d0bb2 0x13dc01c837896d3 0xbcc08587b286f3 0xaac576831b0e76) (w 0x2562c9809496d7 0x2db64d08b1f0b8d 0xc6a5b7c7cb0ac6 0x2b2c5b74b718cda))) (q (q (w 0x1f1c22a8469088e 0x1efc1a48467012a 0x2bb25b7c7c90f6e 0x2a453248ef91de) (w 0x1c5c14e8aec94cb 0x10c4070875d02a6 0x2c7444a896d0cc6 0x16443d883cb07fa)) (q (w 0x1cec23387cb088e 0xd2422a87bb08d2 0x2543e387b70f7e 0xd2422a8acb16de) (w 0x1aca5b7c7b70f7e 0xd34259842f0d3a 0x294c18d4b7386e6 0x152427885c296eb))))) (q (q (q (q (w 0xeda278c947085e 0x2dde02380051302 0x2dee1b18b798722 0x171c32f85450861) (w 0x2df65b784848cbf 0x22244f882310a99 0x252c18f4889963a 0x106c15580a3081a)) (q (w 0x5540a887170eba 0x2e06285850296ff 0x28225c1c3ed0bad 0x28262b184510606) (w 0x14c25c2c30d0bad 0x140c2848b8783f6 0x2e2e01181629713 0xd22532c2a114c9))) (q (q (w 0x2e363db87bf07fa 0x175c5c7c2eb16e9 0x28243e582ab1723 0x29f63368a7c9727) (w 0x2e345bf8b930e75 0x10841f887170796 0x1edc3df834916fa 0x2543e387c916de)) (q (w 0x106c0518b1496ff 0x2e4e2fc86b6971b 0x2e443e544cd899a 0x186e070861a9723) (w 0x54c0aa875d0e76 0x2e5e1558ae2972b 0x1a3a5ccc61b0eb9 0x102c27a8b9b94b2)))) (q (q (q (w 0xf2c1b9834d091e 0xaac5cb8b90973b 0x26d457a4b918e2e 0x26d62b1848f1126) (w 0x194a529ca5316d5 0x10ee21d8b0d1246 0x294c3e58b8f15b1 0x2bfa329c4410556)) (q (w 0x1c5a529c6130cc6 0xfa421083f10ca6 0xd245bf87bb16fa 0x1f245b787b70f7e) (w 0x1f2c53584f48ca7 0x150c33185631366 0xbc44f1831b1252 0x2543e387c90556))) (q (q (w 0x1f0c3d9873b06de 0x1c5c06e81150202 0x2b1421e844116ae 0x10841f88acb10fe) (w 0x194c242841507d2 0x2dbc3db87bf0692 0x281e44a8a068ca7 0x29ae28a85131201)) (q (w 0x14e234bc3030d2d 0x107c5be4b4b9696 0x1edc3df83490ca6 0x2c1658285d28ca7) (w 0x3742214b578afa 0x15f42e94b6b86de 0x2df61c18b8896df 0x197e22880eb0cbd)))))) (q (q (q (q (q (w 0x10c25bfc34d0965 0x1d725c4c0e108a2 0x9d42ec47018e02 0x5545c68716971f) (w 0x2e7e13a8586971b 0x177c39d866d1689 0x1eac3e54ba19412 0x1f245d0848a8f57)) (q (w 0x194c3d580950f8e 0x8c417247ab8f76 0x228c2d24ba181ba 0x158c28e8539098a) (w 0x174c5cf85d89147 0x2e8e1cf8502973f 0x11c623884730691 0x11ce29e81fd0bb1))) (q (q (w 0x2e7c55dc3ef1575 0x1ae635c84f4974b 0x14e25d3c50d0b85 0xd3c1d64ba986d2) (w 0x2eb624b85029757 0x140a5d7c3a1071d 0x1ada5d8c51d0702 0x158c5d34bb38bf6)) (q (w 0x2ed605a813c974f 0x125c5d6839f16a5 0x2eb61338256892f 0x236a5dbc2e905ce) (w 0x8c41424bb986d6 0x2041ec4bbb8ca2 0xe0454a8bbd8886 0x1c5a54ac34308ae)))) (q (q (q (w 0x121420a8425172e 0x10544514b978f92 0x228e32987c90f56 0x2e360a88b8d0eb9) (w 0x2bea5dfca070f95 0x2efc3d94bc186d6 0x1f041a686b08f67 0x2efe28585348d63)) (q (w 0x194c3e38a951145 0x2f0e4cd873a9147 0x1224242842902aa 0x1e7a5e2c6530686) (w 0x115c3dd8bc78796 0x228c3e18bc5088e 0x1f1a451c7c70ca6 0x116c5b64b97972e))) (q (q (w 0x1f1c2b18b97088e 0x2db63e588a30f92 0x121420a84251721 0x111c4444b918f92) (w 0x2db43dd83cb1722 0x160c3e487c70ac6 0x1f2c3d988a3067e 0xd340548b1a8b07)) (q (w 0x16543e087b10f67 0xd3420548898b26 0x109444487169147 0x222604a8485082a) (w 0x1cec3e4859515cd 0x160c3e5888908b6 0x1c5c3d987c09113 0x1ece20a84250b26))))) (q (q (q (q (w 0x16543d880950916 0x1ecc04a4ae78b06 0x1d7405489aa8f67 0x11d40aa81510e2e) (w 0x1ec457387b3090a 0x25419f833d0b2a 0x1d722c1c8890b06 0x20c4e947b3969e)) (q (w 0x160e2c18ad29113 0x14c24e9c34d0821 0x2b9e284850303b6 0x2c6e38b82ab16a9) (w 0x2db619e84d515f5 0x291a5c8cbb90915 0x10342098417069e 0x3943ae8147013a))) (q (q (w 0x10c421780dd01c2 0x240c58e893312da 0x1f243bd87bd0796 0x11bc22c873b0f76) (w 0x1f1c2c18489088e 0x2e5e5de843c81cb 0x160c5cf8bbd8742 0x2e542144bc58686)) (q (w 0x2e7a5cac6530686 0x2e543d54bc98a4a 0x3943298bc50f76 0x2e561c784428f57) (w 0x2bac1ec800d0102 0x2f2e1758ad8978b 0xaac44c831b0ac2 0x2b4a5e6c5df0cda)))) (q (q (q (w 0x1edc5cf8bc50a36 0xcfc19e85830756 0x54c59947ab8f56 0x177c3ae8b338cda) (w 0xf2c5c6873b0c36 0x1f243e387ab0f76 0x135438240e581ca 0x186e28d88db16a6)) (q (w 0x11643dd8447178d 0x1eae3e3858301ca 0x1eac3e1861b15a5 0x394483846b08b2) (w 0x160c1d587bf0f6e 0x1f0404e89d281cb 0x3743ae8593028e 0x24cc4b684331602))) (q (q (w 0x1f0c1b98903163a 0x111c2458b91082a 0x11643dd846f0e76 0x160c07280950912) (w 0x29c31681908f57 0x104435482ad0542 0xd3424a85ab096e 0x164c3e086b1098e)) (q (w 0x3942a087c909de 0x240c4458a8f1266 0x3a452640a78f8a 0x1e7c5d584330776) (w 0x1c5c05387c306e6 0x23ac2458415084a 0x1ef458e870912da 0x11bc39d84470ef6))))))))) (q (q (q (q (q (q (q (q (w 0x25424484590f76 0x1eac3e2858301ca 0x226451d831a814f 0x177c33682ab055b) (w 0x1c5c20a85830f92 0x39404a8485084a 0x1f2459985de81cb 0x11bc39d8b99014e)) (q (w 0x160c07284590f76 0x39614b831a814f 0xeee231845f0691 0x140c28483a5170d) (w 0x118e29285d288bf 0x110c1e1836f0459 0x2d44d5422d8882 0x14e22c1c5910f62))) (q (q (w 0x414220462d8a3a 0x148c18585d88d63 0x15fc18385d68ef7 0xb9c03f82568f57) (w 0x5445e147bd85c6 0x1d743e5848b1133 0x7422c1c0a70b06 0x15220e8c5f50c4e)) (q (w 0x1212313c9030db2 0x1eec2c189d388b2 0x122444c87ca8b07 0x3741e18aa09133) (w 0x1d740518139081a 0x1c5c22b84151132 0x22fc5948949084e 0x1eec3db87bf153a)))) (q (q (q (w 0x176244cc0a70b06 0x22645cb83a114e6 0x107c22b88950cc6 0x1edc3dd8583153a) (w 0x14fa2c1c0a70f7e 0x9d42c44899836e 0x28ee0fb822884eb 0x29ce19f83430ca5)) (q (w 0x12140a3844716bd 0x2a43ae871702a6 0x1a74209809d016a 0x1ec41a688bf1652) (w 0xf2c2c785910f82 0x2b4e05387c70b06 0x36a599c4470909 0xf2c4514b5382a6))) (q (q (w 0x1f02385c70b1147 0x2b4c20a870b0b1e 0x160e05387c70b06 0x2b4e074844b13d1) (w 0x10f25afc2030bad 0xb9a5c3c3a50742 0xbf418d4b8d822a 0x2e6629385d49723)) (q (w 0x29e053858d0b05 0x197a2c1c36f1159 0x160c217465f85f6 0x160e49c86950816) (w 0x2df422f8343172d 0x22a41f48b96915b 0xec41b383629787 0x2f3e1f488a8978f))))) (q (q (q (q (w 0x7925e8c37d172d 0x2d5c1a44bd383f6 0x25145b7834896af 0x22b61c188ac96df) (w 0x2f564c0802901b1 0x2e7a1ddc3bb0885 0x14225ebc3490a42 0x2f6e1c38bd99102)) (q (w 0x10ea5e7c3ef179d 0x22a4221843b8102 0x277c2d248a98706 0x2f7e2a2828497bb) (w 0x15ce31886e30ae5 0x10ca371c39f1525 0x2bd2549c8bf0d3a 0xda41d8437986f2))) (q (q (w 0x2f8e1c383b497c3 0x2f961ea81170889 0x2bea5f3c3a10a71 0x2d1a5f4c34909ba) (w 0x2aec1a44b47867a 0x5225f5c51b1772 0x2d44424bed8096 0x35e1d080d697df)) (q (w 0x2a625f8cbe715f5 0x94c17440d781ae 0x1906320824297e7 0x11025fac2310a9d) (w 0xdbc4914bf787a6 0x1ac61ea86b097f3 0x153226cc4d906d9 0xd0c5e44bfb8ac2)))) (q (q (q (w 0x2ff60d881a09793 0x10f25ffc3430a59 0x10ee1be89090876 0x1032600c359076d) (w 0xf2c2054c038796 0x301e2b18928980b 0x2c5605183cb1629 0x294c09e4c09882a)) (q (w 0x25421187c90146 0x1eec6048a538f8e 0xd2c4c44c098e2e 0x2a741be83b10146) (w 0x1d7420a87bf0f6e 0xaac2b1889c9313 0x121420a89890f92 0x12240aa871702a2))) (q (q (w 0x1d7438b8c0914a6 0x1214244815102aa 0x26263e580a70f72 0x2992529c0c3028d) (w 0x2752604c5630796 0x27563e487c5112a 0x198c2af83c30b05 0x5d4118831f0b16)) (q (w 0x147c27e822915b6 0x1f044ea85390a7e 0xa8460487c70b26 0x3ec52987b10152) (w 0x1eec22387b30e0e 0x1f241b584150f96 0x2be454e8afd0e2e 0xd9c1d883b708b6)))))) (q (q (q (q (q (w 0x262423686530916 0x1efc05387b914e6 0x25bc20945838f6e 0x2d3c38b458b885e) (w 0x160c0a881550eba 0x1f242128b1a8b07 0x23d647a82d48f67 0x160c2ef866d1655)) (q (w 0x262622b8bd08b07 0x275654e8457172d 0x266256dc591159d 0x109c56d4b1b85d6) (w 0x2cae4838bd695b7 0x29cc5958adb0f65 0x2b6c2c187b70f7e 0x241c53884888f67))) (q (q (w 0x1edc3df8a730b06 0x12245a2873b0e02 0x160c3db87bf120e 0x1f242ef88b50cda) (w 0xd9c57c470195b6 0x1ee43d98701067a 0x176a380c7bb014e 0x149429c85b71636)) (q (w 0x1efc2118a9d120e 0x2be23d9c5830f6e 0x29c619e83671772 0x1d742c88153159d) (w 0x1eec1e586af01c2 0x1cec3e384470916 0x160c380848508de 0xaac070861c8ebb)))) (q (q (q (w 0x19b434e831f0862 0x1f241e585df117e 0x111c24587bb0eba 0x1214237873b0f8e) (w 0x163430ec5830e02 0x165450a831e8e03 0x1c043e485df0cda 0x161c56c461d8c3a)) (q (w 0x2e7c29681790406 0x12145e88459153a 0x160c30e84591152 0x1ee43db87bf14e6) (w 0x2f3438b4701814e 0x1ecc21d87c915fa 0x116424284150e02 0x1edc3df85830c3a))) (q (q (w 0x2f32053c0a70f72 0x1c5c21187c9082a 0x12140538095084a 0x2562c1861d08b2) (w 0x29e04a85e50f95 0x241a21dc0eb0e19 0x160e24584890846 0x18762e589cb0b71)) (q (w 0x137429c853f0a4e 0x1c362bd85d48e03 0xb523aec5e90f91 0xe9429c47b38c0a) (w 0x2d9c2ed47b98692 0x14f429c81b90b6e 0x241c2f587c50a4a 0x1efc3db8423153a))))) (q (q (q (q (w 0x2543ae80a7012a 0x17ac38087c48f77 0x12143db87bf120e 0x1d7405380950f76) (w 0x20c1ec4095812a 0x174c2db8538814f 0x8042ea47018a4a 0x1ede05f814a8ebb)) (q (w 0x10c21d1c3a300a5 0x77417347bb81d6 0x22a607d87808f7f 0x83250ac3bf0fbd) (w 0xefc3e94a73837e 0x2b6e15587e2959f 0xc7258dc1df05d1 0xbec2e44b4585e2))) (q (q (w 0x2d9e2658a6a969f 0x2e42454c0fd1151 0x28445024b91854a 0x11a41a44bcd85e6) (w 0x2f5e2428bd188da 0xc6a604c39b0a31 0x1112151c2ed0546 0x99c1744c0b822a)) (q (w 0x3c3c04c0d85ce 0x2ff2607c7d90026 0x303a5fec023042e 0xc342ec4c0f8012) (w 0x304e0ef82e69823 0xf5a60ac225043d 0x6941114c1787d2 0xac1114c1994c6)))) (q (q (q (w 0x30761c18bc29837 0x10f2548c3ef1521 0x1f9260fc4430102 0x7ac10e4c218bb2) (w 0x261e05189869847 0x301a316c62d1539 0x522612c2ab05e6 0x30a607f8c2782a2)) (q (w 0x30ae1f783e90881 0xe3a616c061076d 0xba4550844503be 0x12642af8598985f) (w 0x131429d87de8933 0x2c444514c318a16 0x24f44514b11869a 0x25bc205493d8796))) (q (q (w 0x2cf42144c33886a 0x30d62c6855f07e2 0x1e0261bc02b1859 0xe3261cc111021a) (w 0x30ee28485050742 0x18460c8c370445 0x303e3ec8c0e987b 0x2a7a129c25305c9)) (q (w 0x2a7e1da83b7073e 0x30fe25d836906c5 0x692620c4c716b1 0xa40644c438982) (w 0x311e0da81a4988b 0xb8a624c1970439 0x832625c2e700fe 0x11ec09d4c4d8c7a))))))) (q (q (q (q (q (q (w 0xfb42c34c4f81c2 0x25142204c518aa6 0x29b44f8822c98a7 0x315e181873498ab) (w 0x13a62ccbc101ad 0x1b5c2a44c5b83fe 0x9ae13582568daf 0x317603d802102cd)) (q (w 0x293a62fc2250a79 0xc52527c5dd053a 0x318e0fe8c6184ce 0xa12632c2f1149d) (w 0xc7a203c29d080e 0x1ec0b3492d925a 0x24b614e892c98cf 0x1774178829d12cd))) (q (q (w 0x31ae0f889ea98d3 0x259a636c1dd176d 0x88a4b3c5dd141e 0x2aaa637c16502c6) (w 0x31a2638c32d065e 0x2f4c2814c698152 0x1aec27c4bd38a12 0x31d61a584b898e7)) (q (w 0x31de0c6818513d5 0x31e618188f11515 0x153263dc9bf0a99 0x142c2834c7d847a) (w 0x32064f8854c98ff 0x27aa641c23d0505 0x212a642c32b093e 0x12a42558c878a72)))) (q (q (q (w 0x9d62e782749913 0x229a2e7c2030a61 0x21ba645c1bf05d6 0x1fd43e2886313ee) (w 0x43c03e814c991b 0x324653982e8991f 0x101c33182311122 0x32562ee8c938e06)) (q (w 0x322e1728c8b05d1 0x325e1ec83eb0885 0x340644c998d46 0x72c4f54c9b800a) (w 0x277c2e249eb8382 0x27fe4ff82d093bf 0x327657d8369076d 0xcfc22e8b8318a5))) (q (q (w 0x2a4203445d94f6 0x8cc17b82d09707 0x1774054892c8467 0x23cc0a98acd05ef) (w 0x327e213848a925b 0x328605c80bd0f25 0x1d6c57e4ca381b6 0x25aa3adc8031946)) (q (w 0x1d6c3a3896b8606 0xbdc3918905107e 0x200c49088f30bba 0x26da3adc92d08ee) (w 0x14a42ec4ca380ba 0x23f446d83908a53 0x2d742b184c50742 0x222c49185a90b56))))) (q (q (q (q (w 0xc7c620866715a2 0x20ec32382ab0836 0x16442ca8597107a 0x54c5668ab10bba) (w 0x191a652c47711e6 0x247c496818b1946 0x32964798ab1194a 0x2b342ee80a91925)) (q (w 0x19a2649c8f302a6 0x20f414a82ab0302 0x1f542c880c3049e 0x2b3423b895f1926) (w 0x13da649c8f302a6 0x142c41b81cd091e 0x23f42628b5d11b6 0x310460385ab15a2))) (q (q (w 0x20ec32382ab0836 0x16442ca8597107a 0x20ea653c4770bba 0x101c323823d0b26) (w 0x247c49680a90316 0x199c4d9888b194e 0x2b241788b450cc6 0x2b346528aad1926)) (q (w 0x17740a881530e8e 0x322a649c47711e6 0x174487814700f6 0x322e2ee8c2901fe) (w 0x17c417f81c3114d 0x103c1aa867b0c3e 0x24e444585a90a8a 0x8fc11a86630cce)))) (q (q (q (w 0xa7c2ee8407063e 0x1d1a0e1c41b0152 0x8f40e18ac91916 0x2746508285159a) (w 0x20043c8883108fa 0x164c41d81830312 0x324c18f8663124e 0xa7c2ee88f31562)) (q (w 0x62c323858f107a 0x1d1a0e1c4770eb6 0x257c07d8ac9147a 0x51c02e890f01ba) (w 0x11f447981c30296 0x164c41d8c931562 0x191c2c7883d053e 0x247c23b875b0316))) (q (q (w 0x10944c086fa8387 0x23cc59e842115fa 0x2d121aacab11242 0x60410788910cc6) (w 0x1fc4af82951592 0x1744878a530186 0x2ac423e88f30bba 0x3140618aac880f)) (q (w 0x101c3a3454591e6 0x51c02e890f01f6 0x324c0e185450296 0x11dc558847d11e6) (w 0x6340c289ea8387 0xbc43348239114e 0x17742ca883b13c6 0xa5c40087911062)))))) (q (q (q (q (q (w 0x2b2403480dd0386 0x243c07d874712be 0x2ac40a5805d08fa 0x11dc4798545028e) (w 0x158c41f41858c8e 0x19ee1ab8906880f 0x32420c2c5970309 0x2b24378895f0c7a)) (q (w 0x158c51782310b52 0x11dc47985dd145a 0x83c054864a8df7 0x191c1aa818b159a) (w 0x200c37d883b0b26 0x20f402e841508ee 0x122c1fe85b5153e 0x24845588803052e))) (q (q (w 0x122423b883f11e6 0x160c1604355923e 0x24840c28355120a 0x6160e184771006) (w 0x24b21aac23d18c9 0x163c48f86470316 0x1bee0c2864b8b22 0xb023adcb4b0a7d)) (q (w 0x2b4462086470b2e 0x106c2d584c50eb6 0x199c44586fb107a 0x6140a98acd063e) (w 0x23cc2ee81c3052e 0x20f20c2c20908ee 0x123c41b41c38c96 0x1bee2ee8a868583)))) (q (q (q (w 0xc7c333888b0386 0x11dc0a98acd0bba 0x26020e1c4c511e6 0x164441e475b86d2) (w 0x70c14e82ab0faa 0x23cc23b8153159a 0x22401784cc8387 0x287c01880d3156e)) (q (w 0x1e4441884af161a 0x15c01984771002 0x71464240318836 0xbc44b84f909ea) (w 0x287c069808d0112 0x2b441da8b0d06de 0x2f8c26384c9106e 0xcc3c880310c8e))) (q (q (w 0x1d1c558818500ae 0x26cc20d81c302a2 0x222c37d86090cc6 0xaac2ee831f0cce) (w 0x2b3423b864b107a 0x2602017c8f302a6 0x15c5f6403186ce 0x15c1da8ab111e6)) (q (w 0xbc55888f3030a 0x2c340148792805f 0x52c0a48079076e 0x23cc23e8477121a) (w 0x1262044cab1005e 0x15842c9855f0a02 0x106c60389291076 0xa7418188030b36))))) (q (q (q (q (w 0x1d1c0a98acd123e 0x22423b88f302a2 0x108c23a8484811b 0x163c4c0833d067e) (w 0xedc1da808d107a 0x11f4017890d1562 0x22423b88f302a2 0xa1c0c082230b76)) (q (w 0x2745768663124e 0x1f42a2891f053a 0xedc0148c67155a 0xbc4868ab11596) (w 0x54c566880308fa 0x11dc47981510e8e 0x163c5cf408d8112 0xd0c23583a11302))) (q (q (w 0xba40ef8391067a 0xed441d83551592 0x27404688fd0282 0xa46338545123e) (w 0x200c23e890d076e 0x5443a38153159a 0x2b2c044847711e6 0x24a2046cab1005e)) (q (w 0x2b242af82f10ac2 0xcf41c881df0a02 0x20f450689810836 0xa74046858d0b26) (w 0x2ab4633891f00fa 0x1d1c40180290a8a 0x2240a98acd02a2 0x2ac456583b7076a)))) (q (q (q (w 0x11dc479802f121a 0x1954331408d88fa 0xbc4634831b0302 0x20ea0c2c29d0bba) (w 0x13ec2428c35091e 0xe7c33183d71366 0xe44365831f0686 0x6fc16f81df106e)) (q (w 0xd6401586470446 0x2b244af810d1946 0x1d1c2ee829d030a 0x2240a98acd02a2) (w 0x2ac41da836f076e 0x2434046814d01ba 0xbc565847d08ee 0x176406b418591e6))) (q (q (w 0x16441cf83a1045e 0x74c14a8391036e 0x88416f82dd03be 0x328c1ac802b0446) (w 0x5341db83b512be 0x2b242ee8b448387 0x6143ea81c30e8e 0x2240a889211562)) (q (w 0x11f423b890d011a 0xf5e479802f1596 0x236c1178a5d0a09 0xe4410f848508ea) (w 0xcf419f8367091a 0x191c4c0875b0972 0x88c5318181033a 0x226c35582d5037e)))))))) (q (q (q (q (q (q (q (w 0xbc400383d70cc6 0x1f540e18ac9023e 0x2340a680dd030a 0x2240a887471242) (w 0x2b2c1db834b076a 0x23cc017890d1562 0x326a046c47d08ee 0x1340a682230526)) (q (w 0x24341da808d0096 0x2ac40178acb08fa 0x23cc044815308ee 0xc7c4468a88805f) (w 0x2262ee82ab0836 0x14e2046c48f0a95 0xe84284418589ba 0xefc3f441c38a0a))) (q (q (w 0xd7e1af802c87af 0x2502266c6390415 0x2d420645018316 0x1dcc06f87508a8b) (w 0x147c28246398fea 0x192e2f5886e8c8f 0x1214245812d08e9 0x225e57687348cab)) (q (w 0x70c28285cf05cd 0x3c004866e8b9f 0x243c248fd909e 0x872486c7ef001e) (w 0x3c004816502c6 0x16c0a5490f82fe 0x1f7a496c0bd123f 0x2e2a4a0c3bf0a7a)))) (q (q (q (w 0x27ae10f821d0086 0x1e3a486c0131219 0x11446104a1f877e 0x4441734a2d888e) (w 0x297662589ea947b 0xb9a487c013121d 0x2a1e0e98a5d94ba 0x1912556c3bf0ecd)) (q (w 0x4c3b68009001e 0xfd42c34ab78eda 0x2b2e2ec8ac98baa 0x1dca568c9df0b4d) (w 0x4340a64aad955a 0x16c0b24b3d8172 0x89410e822103aa 0x2e2e04184449697))) (q (q (w 0xa2c282820305c5 0x30ea5f6c1db0936 0x9b41714c218936 0x6dc0d9821c986b) (w 0x148c564877a98d3 0xa2c171477b8616 0x2b2618587bc8517 0x174a53cca790b0d)) (q (w 0x75c5004b5f96be 0xefc4364c858446 0x149c62f4c8b905a 0x75c29185049923) (w 0x328602d814c9927 0x32960e98a5f05cd 0x86a61ac2651869 0x16120d9c1b70366))))) (q (q (q (q (w 0x54c0a5421b94f2 0x29e61df86728b0b 0x14ea653c3d70fe9 0x2940474ca98a36) (w 0x1114550838e814b 0x29fe53f882a9957 0xb9a656c56310c9 0x32be0888149008a)) (q (w 0x31760a48c5d05c9 0x1f4a2bbc5770ba9 0x32bc62e4cb1869a 0xdd41b88a4c98bb) (w 0x32be1d2852c949b 0x51a659c30705c5 0x77c61d4cb598ce 0x32e6013814a996f))) (q (q (w 0x77c2844cbb8c46 0x32fe2c98498997b 0x330641c83bf103d 0x32aa661c4c30b31) (w 0x11d2524c00d1492 0x1dc2662c33d067e 0x32bc2eb4cc78a1a 0x33261388caf8baa)) (q (w 0x332e1138225156d 0x14ea666c5e30a69 0x131c29a4ccf836e 0x146c5c78a4099a3) (w 0x15fc18385d4971f 0x30d44c289dc99a7 0x14fc26e890699ab 0x335e3d5876d0eca)))) (q (q (q (w 0x16e415d81570915 0x14dc483842308de 0x15fc3d58cd319ae 0x16e266bc76d0eca) (w 0x14e429f85cb036e 0x1d94483842309be 0x137c29f4cd98eda 0x337666c848499b7)) (q (w 0x174c66fc5251539 0x1d9466e8ce18b5e 0x14fa671ccd90eda 0x338c55b4ce5844e) (w 0x25e266bccd719c7 0x19244f8854f15b2 0x8f428d8285134e 0x1dd42ea87110152))) (q (q (w 0xa5c13682bb0ebe 0x1d842dc85910b1a 0x25e62bf858f0ede 0x183e332860f024d) (w 0x25d2673c51b0ba9 0x337455b897909ba 0x25e666b876d0eca 0x174429c4cd78b62)) (q (w 0x1d943b68cde99bb 0x33762bf8cdd0baa 0x25e466e8cd9156d 0x15fc2e94cd799ae) (w 0x25e466b8ce319be 0x1a4a4bcc76d0eca 0x1da266bc20b0c7a 0xdcc2194cd986e6)))))) (q (q (q (q (q (w 0x337e662848499bb 0x12ca671c10b0881 0x1b5c259498b9316 0x18ce0e686328daf) (w 0x2992674c1cd09ed 0x22843844a658836 0xf2c2c548a1891e 0x2a4e0758a9299d7)) (q (w 0x33b63fc841b0e35 0x1c5c2c8841b0f91 0x106c38c4cef8f62 0x106c33b4cf18fc6) (w 0x80c29e4cf38e2a 0x3140cd802c99eb 0x11410e4cf780b6 0x6d411040458442))) (q (q (w 0xcf464e4cf98372 0xcf41c883b4993b 0x33f610c82e899f7 0x33fe061824f029a) (w 0x34060b18c710f1d 0xb9417381dd18cd 0x341622d84889a07 0x1e022c0c5810691)) (q (w 0x1272683c0b9017a 0x129c373449d8666 0x126e253849a8dcf 0xe8a13ac3f504e9) (w 0x12ac29743a38082 0x310e0158c428a5f 0x341a371c32f0dc5 0x17945024d07817e)))) (q (q (q (w 0x19c60098670940b 0x2a2a50dc5e11435 0x11fc2a24a8b8bc6 0x300e23b8c028a8b) (w 0x2e22580c4791601 0x120409d4b8988f6 0x2cc623c8b309a13 0x228a465c47b1195)) (q (w 0x17845c848a388f2 0x2ed623f8bb49723 0x2fb261fc32d187d 0x5e43bd4bed82f6) (w 0x33462f38cd08ef7 0x2baa36ac0150da9 0x12942b94d0b924a 0x1c2e23c870a8ae7))) (q (q (w 0x117254fc3ef153d 0x43c524445d868e 0x22962f388a49493 0x2eaa571c5e115c5) (w 0xcf45724bab88fa 0x28262f08a0895cb 0x29aa4e7c5e5139d 0xcdc30d4a6b8946)) (q (w 0x24f623c893c8c37 0x162a619c4771865 0x12845b3458b88ee 0x2c5623d8b1496cf) (w 0x25ea63bc15b18ed 0x11fc4c3497b8942 0x2f164928bc4930f 0x2dca4eac41f13a9))))) (q (q (q (q (w 0x12043414b7388fa 0x2bc62f08af09a1b 0x2bfa5aec5e916b9 0x1341c64aff8bd2) (w 0x19c2687c5030a0a 0x11dc602467182fe 0x2e9e2f38ba6980b 0x31b25e6c5e51799)) (q (w 0x17ac3814c6d801a 0x1e7e23c879e8e07 0x2c4230dc33d0c35 0x17945034b1188fa) (w 0x11de23b8cea940f 0x31025cec47d1739 0x7ec2964c418bd6 0x12fc2ac870499d7))) (q (q (w 0x12c21c83908ab3 0x1fbe3f7890c9a23 0x243600280070235 0x344e3fd8303139d) (w 0x2d8268ac48f0969 0x7ec0f54b61800a 0x346627f804d1a2f 0x345e10e80451a2d)) (q (w 0x14ea68dc3731621 0x218229dc4a90956 0x68a68ec82f069a 0x14f268fc1750b2e) (w 0x3ec5294d179a2e 0x348e67d89809a43 0x1341da4d25985a 0x34a602489ea9a4f)))) (q (q (q (w 0x51a695c3bf1059 0x1340f24d2d817e 0x6420f2c5050a06 0x2ecc2674d2f8c56) (w 0x34c602e8c00899f 0x34ce06180c518dd 0x191269ac3cb1865 0x276a69bc05f00b2)) (q (w 0x70c2984d3980be 0xc4c2eb4d3b8a0a 0x34fe0098c6e9a7b 0x35060cd80c50529) (w 0x2400780130ced 0x30c0a64d4390a6 0x351e1b984fa9a8b 0x28046a4c3831245))) (q (q (w 0x149c29e4d4b8336 0x353e03c811c9a9b 0x23ee5c488fb0b8d 0xb925c4c50b1281) (w 0x26141724d5180f2 0x354e28d853c930b 0x14fa6aac3cb0a91 0x86c5cc4d5789c2)) (q (w 0x11642ec421b8a4e 0x213c2b188569733 0x158c47e4d5990a6 0x3c009867711fe) (w 0x81a6adcd590012 0xefc415405180a2 0x77c2824d5d90d6 0x3c00981689abf))))))) (q (q (q (q (q (q (w 0x19c26b0c4a70012 0x4c0b14d63848e 0x21bc2b1886a9acb 0x1d4c228883a9acf) (w 0x7460f881d09ad3 0x1dd26b5ca9d0909 0x12c08e4d6d93ce 0x13a26b7cc4b05ce)) (q (w 0xcb41d844e997c2 0x8541da4bc7978e 0x35c626385a697c3 0x2e2e08b8b8b05c9) (w 0xccc197833915cd 0x35ce02f8a0a95cf 0x35b62ca85911ad9 0x3322351c3890d45))) (q (q (w 0x106c6014cc982f2 0x35de21484849aeb 0x32bc5658bff0b0d 0x35be21c8d6e97ff) (w 0x152a6bcc24f05c5 0x8045654d7b93e2 0x8042824d7d97fe 0x187c6974d7f9a76)) (q (w 0x178458f8a1a9a5f 0x269c26384b4963f 0x360e1a687669b03 0xe0c56b832d06c5) (w 0x9d424185b89b0b 0x362611e82849b0f 0x1cba6c5c30705c9 0x27ba6c6cba70b26)))) (q (q (q (w 0x363437f866d0bc2 0x116c5664d8d888e 0x36363958d8d0e1e 0x1cb46c6858f0e61) (w 0x1ccc1ab8ad716da 0x115422b84590692 0x363638f8727159a 0x164438c818b12d5)) (q (w 0x18438b87330bba 0x1b545f9859892d7 0x229c0df81cd0e36 0x1c5c38a896b0606) (w 0x1ca42ee806100ba 0x1cac23f87110e66 0x327463c872c92d7 0xe0c1c2872b12d6))) (q (q (w 0x36342ee84470872 0x11541a4845b0e1e 0x1ccc22b871f0e4e 0x1434395496b88b2) (w 0x142c29c85070e5a 0x6fc33289470b92 0xda418188a7063a 0x25ac51083b10e2e)) (q (w 0x116c38785dd088e 0x1c7c39384550692 0x1c4422c873308ae 0x544245496b88fe) (w 0x25ae4b58acc9b1b 0x2b360898b3b0889 0x25ac59dc47d0e41 0x30c062871492d7))))) (q (q (q (q (w 0x3c00987149b1f 0x364639380090e4e 0x3741e18c7b05ad 0x5a63dc443087a) (w 0x211c009800f0012 0x36560e98c4a9b27 0x365e009800902c9 0x4c00780090f1d)) (q (w 0x62c3e94d999046 0x18f44664d9b904a 0x367e06f87469b3b 0x23326d0c13b1196) (w 0x83a639c1cd18e6 0x123c0c584f50d76 0x31cc3fb87cd0fe2 0x12a425585388d77))) (q (q (w 0x196e0e6865a9b47 0x367a6d2c48f1069 0x29bc1414d9f81ea 0x8f4247818b19d2) (w 0x1460f6805094df 0x1f72300c18b0c01 0x87a674c7cd039a 0x369e002802303d6)) (q (w 0x36a607580f50e69 0x1d826d5c0e10e7d 0x1c626d6c71b0146 0x19826d7c0b50146) (w 0x210c00780130012 0x23f600988fc9b63 0x36ce285836f09f1 0x1332301c603189d)))) (q (q (q (w 0x62c42f4db58316 0x120430c4db78fc6 0x36e62f187088c33 0xc6a30cc34d0c31) (w 0x8ec1444dbb853a 0x36fe1d385309b7b 0x12940d4826102d5 0x31f61e58c7c84c3)) (q (w 0x216264fc153193d 0x83c46687dd0316 0x1a842f28b229b83 0x17ac2f4886c9647) (w 0x371614f8b549b87 0xc0c22885e511f5 0xaec15e8d9891f7 0x37260a988e29b8f))) (q (q (w 0x88247ac8f50865 0x19b45024dcb832a 0x22d44654dcd8dfe 0x2c9e17e8b269b9f) (w 0x142262ecc5d028d 0x3ec4ab4dd18712 0x375652c84f69ba7 0x307a6ebc059043d)) (q (w 0xf542224dd98706 0xb545b584fa9bb7 0x37525b5c89b1366 0x3c42f64ddd837e) (w 0xbcc2f289fe81e3 0x1ece3d985de93ff 0x1a826efc1550911 0xe042834de18cda)))))) (q (q (q (q (q (w 0xe0c47943818a3a 0x23c42e24de39236 0x26ec30988ca91e3 0x25324ddc2f30bca) (w 0x1845144de581ba 0x26261a189889bcf 0x4fe16a88f9027d 0x32a26f4c0b10bd9)) (q (w 0x174429e4ca989ae 0x37b657e84849bd7 0x49a6e2c5e91b89 0x2b845804def888e) (w 0x311e0118c469be3 0xc5c3318613026d 0xd2209bc2f101be 0x11bc6ef4df39aae))) (q (q (w 0x37d60aa84869bbf 0xa0a1f1c3e30ae9 0x99c52845758302 0x37d62138df494a3) (w 0x14fa6fbc45911e5 0x198c57f4df989ba 0x2cd611e8b349bf7 0x35c217cc2f90be9)) (q (w 0x22d46844dfd8bce 0xe0c5ec8bd29bff 0x134626884b497b3 0x3c2319c6330cc5) (w 0x37a2076c5f501da 0x125425c40ab8156 0x125654e848a81e3 0x12526f4c48908ae)))) (q (q (q (w 0x153a24ac48908da 0x12441f1c54b07c6 0x17d42fd86250dca 0x12442b3854a9c03) (w 0x82a2b3c6a702d6 0x7343634e038382 0x37d62378df49c0b 0x381e0fb82010a0d)) (q (w 0xb42319c6330639 0x9b42ea4e09839a 0x123c2a7427184e2 0xb2460484f69c17) (w 0x308e0228c229813 0x236a706c2eb0bb5 0x8241154e0f8372 0xece1b783b29c23))) (q (q (w 0x13ea709c5270d19 0x38562478b1d14da 0x2a6a70bc61b120d 0x19b457f4e1988de) (w 0x121257fc4f50d86 0x387656c8e1b8f6a 0x1d5a70fc46f0bb1 0x1cf2710c7530ac6)) (q (w 0xf2c4fd4e23853e 0x916321824493f7 0x832321c9491769 0x7e418a48b7916e) (w 0x21b2712c2e505d2 0x17c11049c5938a 0xc9419484129c4f 0x57c03782449c53))))) (q (q (q (q (w 0x91614d831e80df 0x298a4b8c0b512e1 0xc0c3a24e2b80b2 0xb9c63082e89c5b) (w 0x17c1114e2f83be 0x38ce45a8c4e9c63 0x2b6e5078adb0e31 0x38d66d780a90e21)) (q (w 0x365a323c1db0c8d 0x4726cbc17f001e 0x5aa71bc013001e 0xc7415482a505fe) (w 0x25246274e39863e 0x38f649a8bb49c77 0x23f24c2c98505c5 0x137c29c48fd909e))) (q (q (w 0x13427f8bae9c7f 0x1d44181886e975f 0x1d4407088389c83 0x1b162f686c49c87) (w 0xba26f8cdf1189d 0x169271bcd971c6e 0x2dd2722c4a50942 0x2dd63bb875f053e)) (q (w 0x362a4f4c0ef13d1 0x38da723c00f1ac6 0x1c0904e378ce2 0x3d43e64121800a) (w 0x284e50988669c93 0x2662725c4d70a7d 0x2ec3224e4d8bd6 0x39461a684b89c9f)))) (q (q (q (w 0x394e00880150cc1 0x39561848305156d 0x395e413850d1051 0x1f4a711ce230ea9) (w 0xa7c6a14a1d943a 0x11942ec4e59981e 0x2400986729cb7 0x233c3b84e5d801e)) (q (w 0x35360fe8d4c919f 0x26cc27d4e5f8626 0x398e07c85f69cc3 0x398a732c5250d19) (w 0xddc21a40f781ee 0x7dc6cb4e6381e6 0x1a7a734c1b91ccf 0x7344334e339c66))) (q (q (w 0x7344314e6b8ff2 0x232c3bc4e6d8fea 0x38cc5984e6f8ff6 0x20bc1df886e9c67) (w 0x3c00487929ce3 0x212c72e4e738026 0x39d61a6885a9cbb 0x20ba739c8331ce5)) (q (w 0x395c2e44e779cae 0xe0c5e94e79905e 0x79628d81e49cf7 0x39f660189351109) (w 0x338c172845d014d 0x20fa053c10b08ca 0xfd42c4445d9cde 0x21bc571886a9cdf)))))))))) (q (q (q (q (q (q (w 0x1fec0e688689cff 0x39fe73f886c9d03 0x3592741c1e30a11 0x3596007817f0012) (w 0x68a3aec75d195d 0x359c0464e858056 0x32b2743c86b10c6 0x2f8c5e94cad8a1a)) (q (w 0x22143a34e898706 0x14345904e8b9616 0x3a3e0878a529d1b 0x36fa688c39f1a21) (w 0x18469b4205840a 0x363e05f8d8e9a6f 0x38d2130c15b04c1 0x9b46644dbf84f2))) (q (q (w 0x11ee23d8e629993 0x2d1a572c33915c9 0x1ec6a84b478672 0x2c4e2338b129aa3) (w 0x86a267c4a1099d 0x5740e8421b82f2 0x33fe0868cfe83a3 0x2aba369c47f0da5)) (q (w 0x11fc49b4aaf88fa 0xeee53d83ba926f 0x26aa568c5e115a1 0xc3405344818902) (w 0x35be6b782e6814f 0x38e2341c4790d05 0x11e466e4e358bd6 0x2c4e2bc8b1288f3)))) (q (q (q (w 0x28c2591c2f31645 0x11c64c4cdd8bd2 0x31406181649c73 0x21b4743885a9cc7) (w 0xfac1a18b949d0f 0x2a925caccab07b2 0x3a46396886d1ace 0x38e4731816705d1)) (q (w 0x5240a38a530042 0x20e2529c11514f6 0x7ec6cb4e9399a2 0x175c5e485809d2b) (w 0xa5274bc17d128a 0x251c5d34e998302 0x38e60068e389d37 0x13c64b689f109e1))) (q (q (w 0x261a74ec9131199 0x3a7e3bc87331a3a 0x38726c1cd830edd 0x3ac3ab4e1d88b2) (w 0x1fac228873e9d43 0x99c68f82949d47 0x20ec62787529a3f 0x28c4424ea58eea)) (q (w 0x1de439987fb107e 0x3aa62868cd09d4f 0x34ea1e0c3c10c61 0x106c3954eab8406) (w 0x1d3407588349d5b 0x334436788929d5f 0x14344ef88928d9f 0x1f2c3e08cef0ac6))))) (q (q (q (q (w 0x1f1c3e287c90f86 0x224e12781668f87 0x277e0ef8ae714b9 0x158c286841b0d9d) (w 0xe001864095cf 0x1fc2320c41b0e59 0x1fec3fb87f515ce 0x2f8a573c7f30e36)) (q (w 0x36043b74cef80b2 0x2f842834d818ee6 0x33365358ccc9d63 0x3ace17d80df05a5) (w 0x1cfa53cca790f1d 0x20f275ac7eb189e 0x1212749c8351d26 0x6fc1684eb788ce))) (q (q (w 0x1e6440489009d73 0x3aee22c843c9203 0x310275ec1930089 0x19cc38a8c418556) (w 0x44c2214ebf8cc2 0x33fc14a4ec1870a 0x19ca67fc24f0186 0x391a761ccff12c6)) (q (w 0x31ba762c2e70616 0x4c406c4ec798e2 0x3b140ec8e468263 0xb94127816483b3) (w 0x2fc7274e4785ce 0x43407f86749c9f 0x37460f08dd09d8b 0x3b260ef824f05d1)))) (q (q (q (w 0x391a765c4650881 0x1642f74ecd861a 0x3b46061894c9d9f 0x3b4e08681110ced) (w 0x3b560af81610a9d 0x347a440c04d1101 0xf2c7054d1f93ba 0x142419781669c17)) (q (w 0x3b2676481df05d2 0xd2276bc2a9063d 0x89c75e4ed995d2 0x3b6e466872a9d7b) (w 0x86a76ec8cb0c89 0x3b7e0f28a3503f2 0xcf41a283a11531 0x3b62770caf90762))) (q (q (w 0xaac5524ee38686 0x89c0c9821c9dcb 0x317e28f8c5e9dcf 0xab644a86630559) (w 0x3ba651a81f903c9 0x391c026800d1931 0x391a775ca7b171a 0xcfc06b47bf8f7e)) (q (w 0xc3c0994e47868e 0x3bbe2478d469ddb 0x84474cc2971d31 0x11e46ff869e8423) (w 0x1d144f187e89bff 0x17744f049e388fa 0x3bce0a8814a9de3 0x2a7277ac47f0ee1)))))) (q (q (q (q (w 0x145ca4ef786fa 0x100425b4ef9800e 0x5ac26482a90b56 0x72c0e085f718ee) (w 0x226c355888b05aa 0x198c33382390482 0xbc42ee8b451de2 0x8e65088b448383)) (q (w 0x66c02d8223037e 0x1d1417881c1158a 0x1fa43c6882b104a 0x11f441688210ffa) (w 0x4042c880190bba 0x9062cb859501ba 0x24a45638edf14fd 0xbc4155841b0112))) (q (q (w 0x1fa441287450e42 0x54402d847d105a 0x51c0a68ef902a6 0x126c06285910482) (w 0x29fa120c5970b2a 0x83455281bf146a 0x198c33388911116 0x2241558ac7063e)) (q (w 0x11f441688250e42 0x16c0a98ac50bba 0x4544ae8a531df2 0x126c2ca85970482) (w 0x218a120c0c50b22 0x219c42c872b0112 0x12de044871a85ab 0x1c5a264c7f50fe2)))) (q (q (q (w 0x1f143e487c10112 0x21d404487328f83 0x123c5b586628f8b 0x1d5443882f1168a) (w 0x7043974a118bba 0x1c7438987250e1e 0x1f1422c8a110112 0x21aa529c1cd179a)) (q (w 0x212443687510382 0x70652987a11022 0x7043fc84b70fe9 0x26740e682388383) (w 0x17740e087f10e9a 0xa520e0c2d50f82 0xc4c13384b784da 0x391c55d8ad90406))) (q (w 0x1214015842907e2 0x34c44918d11076e 0x164400c8e890382 0x37451281510b0a) (w 0x31402e814d022a 0x9042ca85970936 0x1740a681151a96 0x70600280c50482))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(23,1785951),(24,126458401448070),(34,96768768655499),(40,39216972464638635146480076288618102922),(55,282270278373146871828672757766),(68,544997684231790617),(70,13651113095330943262770),(71,381132868086438622484051445136945460723722),(74,11677712430),(77,116560246309013),(82,3122240455364105195389350213347628507411333127),(83,1139543761330069661),(85,117570471175457090184601610),(107,623996742093032377857938645192),(114,175934276632636),(118,16616688732437931716369072554770653190),(120,108211921663782136048042022),(123,122407096840672632358789126),(132,707150362641645626),(144,981886983952621703),(152,66801121378429599340478610),(155,265743166421049366),(159,28411970635968100591419414),(172,80273610948643),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(184,873797843311214726),(191,107214464712872),(194,136905372827849),(200,10846928735012546469894),(208,819750800968704134),(209,1035923583082487942),(210,1035927981128999046),(213,891425031574052344718624047174),(217,833262149740863630),(224,986388934379495519),(225,129207784546474),(232,247606446115881703097323814922),(236,76472970648196653763477643),(242,76473450479738993033724076),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(250,1878060422268297258),(258,138554573168781),(264,91280651690958681255829546),(269,9335169527061702738093),(277,16107577518),(278,7505387898412236316570225952514146),(281,11585118260682304167978),(284,4722636731285699272730),(289,11289668611578937106450),(290,175930450829353),(297,1094478076094660755),(298,1089973376620331187),(299,1089971177462849682),(300,1089973376486105234),(304,1819518574713471015),(305,126034796609696959604080660),(309,1103514961828012178),(312,139104060121269),(314,134706416558269),(325,846779546699489450),(337,1441222253462593561),(342,76472675234545006568734776),(343,614054529363309102598229131288),(352,8634058074443668545626),(353,25300820024),(359,7505387856700126030729720984199195),(362,74962256307231156259864671),(379,52230493618201),(380,960671695881713977011655163933),(401,80273610948675),(410,1769969634775760962),(426,34760122461037210118594582),(431,69520835587210740887568519),(432,113263121064070),(433,1035941727306318018),(434,126457663250566),(444,60154260313955814260865013033078472780),(445,12175328519691929477130),(448,1085496717511073962),(453,1053962173398221003),(454,981897982156300426),(455,1053955576194228362),(456,1053962173263995018),(457,623996742093032377857938653384),(465,13624508557),(473,113812742193227),(477,8412701696994047139994),(480,1824019978203594818),(486,851278747542053002),(491,113262180835386),(492,133055135768722),(493,1089990970819895442),(494,133055538421906),(497,921139219441970303187357696050),(510,1745056),(513,36574286205933820859310130),(515,9298140864396686942298),(541,284754017687061764280986869782),(558,10552672637127211860092),(559,9298240006267967611082),(561,1139544862318362829),(568,9335079443521531822237),(569,1139543212715376813),(571,4243165518151660650518),(572,12765628834750780792858),(573,12765628834200420605963),(576,70374046031894),(584,194620672491619),(585,194621209362531),(586,1121521664561250461),(587,601710194387062244390360170690),(588,614092012594657278601729589426),(589,1859767),(590,16242262243),(603,6973693518111768363158),(612,72544035516904758571687994),(614,576512432504389670),(615,36271648864090106494255138),(616,891425031574052344718489354278),(620,1121523315305423046),(626,1117024664621465800),(627,1117024664621465768),(628,8855486620551492485288),(629,1117020816129196200),(630,1117024664621220008),(632,69288605738238080202272175032671887442),(640,576517383460937775),(651,2515288693821595256373964144181282),(652,13429788193594314162220),(660,1139531665762648237),(661,1135039063399416012),(662,1080994218401956012),(663,1135037413930541228),(664,1135039063399170220),(669,16175112368),(674,1540279456575709215),(684,15235178663),(691,549957784193497929607120731413282958934050),(697,36272091640008665385680948),(698,1396207697464320050),(699,1139547611231781052),(704,76473598022154291630325941),(705,1139547610224804000),(706,87421443293326),(707,1117027414004367540),(708,1135041812513849524),(709,3394610782213591580694),(743,76171182131347188388020378),(751,28992077918),(758,14351864145614343323654),(759,120410415939723),(760,14499438098204019736582),(761,14647012050793696149510),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,1360145915297783846),(767,3449143),(768,31435871654542306642878486),(769,409853407164358685),(770,3547451),(771,599232498668646706283597455382),(772,3449113),(773,3547417),(775,1445706061947576346),(776,3547421),(777,3383583),(780,463914197294768154),(781,76473487400253688167121097),(782,5132066195500851833466810956890284),(783,14499591230488700059682),(784,14794739135668052885538),(785,1058448728514674830),(786,3187043),(787,4722888963654916227154),(788,990912325216264334),(790,75264524660127665212825794),(791,1787984033285242946),(792,1824012830304206914),(793,576519580202524719),(796,8855274911783164182555),(798,3547439),(799,3186995),(800,1080947481573720153),(801,28790153247),(802,711649014735487006),(803,1085496717980688557),(805,138554572284028),(807,1544765462205054998),(808,3547447),(809,918844286824349742),(810,9298140916629865332891),(811,2580783),(813,32644945066126123295170586),(815,63145348290971402350547985950191345693),(816,1035908187906162790),(820,52230560800806),(822,3547457),(823,1089951383434608754),(824,1026919683100868776),(825,1080944184179867760),(826,702641815480746012),(827,1116972981198831736),(828,1837523629186318402),(829,76473081513329574081519810),(833,576510785384693830),(834,3514703),(836,1139547611231781084),(838,136905372827879),(840,13208413754460270772294),(842,3383643),(843,4612231017759879962649),(846,3514715),(848,175930249535544),(849,1058466323049701515),(850,125903880405126),(853,3383655),(855,4722789871818260496410),(856,1094495670428213395),(860,38689611206327096018698296),(861,599232499111760404161665515567),(863,2974043),(866,13466420430076284846086),(867,1360143716006092842),(869,15705358563),(871,4464634545524142039128),(872,3481969),(873,30790016974879),(874,70729798241776068778418319),(875,35063091988392191936053318),(876,3449203),(881,1026942225639629000),(883,2040035),(886,25301090360),(887,136355885326525),(889,157233854013466),(890,3394610777814538117142),(892,1288079524898267165),(893,13872496536165475090457),(896,9335174030110165246157),(897,175929444196377),(898,16242229475),(899,932332543839166510),(900,28455207006),(901,4722884453457749278799),(902,1139544312226742453),(906,684627416971264024),(924,1544791853705740358),(941,128108541304966),(942,9335151511563211866289),(957,9335169527061300076717),(958,134706416476306),(960,819735405792378934),(962,837749804301860922),(964,14942407690241203339330),(965,1310813),(967,927821796849270862),(969,981864992377716826),(971,1441222253462618141),(973,23287824478),(975,4722848418613416312911),(977,132505983885488),(979,3468240117676453912601),(981,1139547609687875765),(983,1135006073687965820),(985,4722789854223926640666),(986,1117027414004408500),(987,824246703410585742),(988,72846340947973834312057026),(989,104575551798932480008347677),(990,8929070911221921120426),(991,58639839069354977142194310),(993,2810231495336859317013295766543541774999535662),(994,76171476905397518609473631),(1015,837768498281513018),(1083,196819561537603),(1084,196819561537571),(1085,2941249),(1086,2629919),(1087,95668115595310),(1088,13892935819),(1089,846779546565034131),(1090,1288079525166702614),(1091,576512433108279318),(1092,1053958323832209555),(1093,3449209),(1094,3088705),(1095,576527280542384184),(1096,3383599),(1097,7158178974346951868550),(1098,27717009502),(1099,11806627861685533605918),(1100,132506721919145),(1101,3383611),(1102,576527280542253112),(1103,3481959),(1104,38689869460746878073749542),(1105,12618090917005437370447),(1106,4464634545523806421080),(1107,70372771094570),(1108,6715331001493094449206),(1109,15839617219),(1110,76171255940846431783051471),(1111,1634877041063854184),(1112,113813010735243),(1113,120960977592459),(1114,3547423),(1115,1360189902138351663),(1116,113812742398087),(1117,1094478076094898346),(1118,720663362090983566),(1119,28723642462),(1120,4722789871266356781078),(1121,1080949679992578107),(1122,13892698183),(1123,166033168457775),(1124,932333094467477639),(1125,157236270161951),(1126,166033436925999),(1127,11142887365099633491998),(1128,8965991420966902775942),(1129,1441222257891827768),(1130,37783396483988588098945080),(1131,139104596893867),(1132,2629947),(1133,139104396075240),(1134,7490080713748104462364),(1135,1139543212648317130),(1136,576512433376714774),(1137,13490192537),(1138,932341340871843994),(1139,6715330993791345016878),(1140,76168193357941247314985006),(1141,3481935),(1142,1121530463204606105),(1143,209465354158109),(1144,576529479565672508),(1145,14631026783),(1146,232760536037143348928926007322),(1147,3416379),(1148,2580767),(1149,4612208486017445126173),(1150,1089970077414260850),(1151,1134987379708313724),(1152,569483249369402258393093472296),(1153,28186771550),(1154,1139536063070732441),(1155,1139536064882999490),(1156,1139531116141191322),(1157,1139532212498276442),(1158,837756402579759239),(1159,8412526042313250930856),(1160,16980336800),(1161,3481903),(1162,1950109220213071898),(1163,309519165923780306318972641327),(1164,138549069316191),(1165,13825720415),(1166,878304192523108507),(1167,788217906391597191),(1168,15369715807),(1169,13893189767),(1170,14765744323),(1171,3383607),(1172,544999332492312632),(1173,2629943),(1174,788217906391621767),(1175,199018786103370),(1176,16980418780),(1177,3449175),(1178,2810143),(1179,396355253806817306),(1180,3383639),(1181,3088727),(1182,34760417753075722844979226),(1183,932332544376094859),(1184,1062949579429371958),(1185,23018725414),(1186,9335079443522806939842),(1187,3416445),(1188,3514655),(1189,2810177),(1190,932341340804694166),(1191,932341891634380959),(1192,1747451636638908482),(1193,16980418748),(1194,788217906391629963),(1195,720663361889706131),(1196,14056963983500848717912),(1197,846779546229497995),(1198,986391133402873998),(1199,842260551895662682),(1200,1058448728581857446),(1201,842269348257251467),(1202,1058442130840871051),(1203,74959009054180370175803414),(1204,1094504467595583658),(1205,121506236194840),(1206,3416411),(1207,2842967),(1208,252231819058208794),(1209,136350046101534),(1210,1139536064547455170),(1211,238046348001302),(1212,9335174030106943537182),(1213,2454431560583041301546289728946210),(1214,1544791853705510950),(1215,932353986195079302),(1216,126457260597382),(1217,15369224287),(1218,8633923006042299809964),(1219,48383209496601),(1220,133055605498061),(1221,1508763056686776390),(1222,990912328639307915),(1223,13087522911),(1224,1040432130981970062),(1225,1035947768780996691),(1226,1089997568291422291),(1227,138548934582331),(1228,8590704700),(1229,8389378077),(1230,1035930179346415677),(1231,1089973374874959933),(1232,1135002774078464046),(1233,136350046027871),(1234,8633787858466026315806),(1235,8929278060856559296542),(1236,8486340030308973068315),(1237,70375052664854),(1238,846779546565255338),(1239,132505715417264),(1240,1085494518286459078),(1241,3383659),(1242,309521584070648513799190675530),(1243,127007485706375),(1244,463922992180027439),(1245,68725584125983),(1246,576491542320398358),(1247,3039547),(1248,21475614776),(1249,3383667),(1250,1116989472665108589),(1251,623996742093032377855052742828),(1252,716158662750707862),(1253,101716705263788),(1254,1695939),(1255,563013731270230072),(1256,8486484158686758821927),(1257,16980336856),(1258,75264561522083467676434626),(1259,1135037413930401964),(1260,623996742093032377854448730280),(1261,113809588076679),(1262,102816753819802),(1263,76171182131326297667141807),(1264,576493741612089370),(1265,62266542601562594881191962),(1266,8633918497494601515146),(1267,9298275992726473170974),(1268,16617195854582279338946088751977283590),(1269,7158129430352400441490),(1270,2170465435547780508135207559380998),(1271,175930451402781),(1272,3416435),(1273,563002184183439402),(1274,828762947891413043),(1275,563008783669223471),(1276,113810661818503),(1277,13651153631026661253170),(1278,427872754617073686),(1279,68723436568618),(1280,8633913992245169733770),(1281,986391134678106271),(1282,21475860539),(1283,8389378107),(1284,563016481593057309),(1285,932341341542793351),(1286,8486322025257252348046),(1287,136349642858551),(1288,337600321595115827153932106054708104749098),(1289,9150639005139001606187),(1290,131953609793590),(1291,990912328639144095),(1292,11437445227251558113302),(1293,14020088512500852293692),(1294,1117005969499996217),(1295,927821796849270897),(1296,113813010899103),(1297,120410416078987),(1299,129207784136843),(1300,129207314800782),(1301,129207784038539),(1302,71333560152741101678542877),(1303,37783396492989187330867255),(1304,175930451370039),(1305,113643749955255696299327544),(1306,1139543212648317098),(1307,139104060407925),(1308,1058448728581857422),(1309,97318457401512),(1310,846779545692659851),(1311,4178636939199208412787736561770522),(1312,1139544862318485724),(1313,932356184345927835),(1314,136352528539703),(1315,247615514018881117781284241414),(1316,8634062628074900676755),(1317,5132063721132004355723840632217738),(1318,30226503171629349320540166),(1319,3505151620222382448662),(1320,139102986346675),(1322,139100838338653),(1323,990912328639144083),(1324,3481963),(1325,139104060407989),(1326,7158183480145401471146),(1327,103915594293390),(1328,1139531663749259406),(1329,96218677321870),(1330,38690090862203210626949145),(1331,8633913992245169840270),(1332,11585073225236054728730),(1333,309519165997517728723721584674),(1334,3416427),(1335,284758853980834193189330411567),(1336,9335137988668561154249),(1337,20268277807),(1338,132506990731465),(1339,1044962122311188519),(1340,1080977170065604742),(1341,14698438810),(1342,238056952037432),(1344,1117013668095656095),(1345,1058466323049865370),(1346,1040455772025438313),(1347,7158183480145401471149),(1348,113643491664804369251631160),(1349,14020088508102268911676),(1350,1745107),(1351,3449191),(1352,8412710713540291920066),(1353,38689094629935189449990173),(1354,133056679338189),(1355,131953543487656),(1356,9150670557827942875336),(1357,14765252765),(1358,1121521666105114818),(1359,8412710712440109154446),(1360,120410617782426),(1361,1026942225773822146),(1362,13872528070710124806169),(1363,113643749973274493660364825),(1364,1914089222441615402),(1365,932356186829086879),(1366,131955221053470),(1367,157235464626201),(1368,14631419999),(1369,15369617503),(1370,927821796849270879),(1371,810742502202261534),(1372,1094477526070542490),(1373,139104060383445),(1374,990912329109119178),(1375,13826023519),(1376,8412710713539553722463),(1377,128656685744223),(1378,113261375381550),(1379,131955220676703),(1380,76473487157030168680571050),(1381,9335169527061367193780),(1382,986403777853776011),(1383,113261912399926),(1384,37783396497499936803749944),(1385,16617236436732647192282259395556032518),(1386,102815008759955),(1387,129207314800838),(1388,139104597270716),(1389,136351656902713),(1390,6973675491067398676618),(1391,157232243359769),(1392,2842911),(1393,4612231017210527285304),(1394,126458535731405),(1395,5111766455643418359922184130863162),(1396,76473708761179824573751496),(1397,70730278001252019864174786),(1398,175930249510941),(1399,986391685037965471),(1400,4612231016111955312734),(1401,8670992143371883397274),(1402,13356005721448725102666),(1403,136905372786864),(1404,1053962173465329862),(1405,1135039612953886924),(1406,1026940025743884441),(1407,4464598513427916865561),(1408,104576031414278396255133725),(1409,9298244509318241878237),(1410,9335151511563212128460),(1411,264948790558054204299589271594),(1412,134702725243050),(1413,10551960980964509982742),(1414,13892804747),(1415,1139539913509298381),(1416,4243215057748501323850),(1417,9335147007963584700620),(1418,517963990832504857),(1419,576512431430516758),(1420,1035925232752582790),(1421,1058448728716075162),(1422,27918336094),(1423,4612231017210527318076),(1424,4722929496601989464156),(1425,563009333223710776),(1426,932356186828955787),(1427,15089999657227509891106),(1428,3514711),(1429,626472622208501129054197973186),(1430,2028448958170856148560897942634506),(1431,14496817305),(1432,104576695564619044209549341),(1433,1769565),(1434,38689869402176441069002778),(1435,4722789853673566847002),(1436,238052656480285),(1437,113259898986520),(1438,842260551761551502),(1439,4722911470105294946329),(1440,1802329),(1441,15906570445),(1442,175930450862109),(1443,129208052998349),(1444,71032878431570647573921986),(1445,72844938756707060769087634),(1446,1396146674501828639),(1447,114852675792881974466011165),(1448,1053937981860438159),(1449,972878685253345430),(1450,8590704696),(1451,5132066196407620016681475903127746),(1452,576527279736946744),(1453,1310809),(1454,1085497260689260600),(1455,139104597278893),(1456,981886983818403975),(1457,17780452892580513592883336991614500898),(1458,1139531665762771132),(1459,2535600816102142132265419658395682),(1460,9335137995815588044974),(1462,1135039612953878729),(1463,626472924218563573681246240962),(1464,238052857839672),(1465,264950604278852041718247342159),(1466,74960116142588955286011934),(1467,1035941727373426827),(1468,70730646931628245026169032),(1469,70730646931628245026144450),(1470,76171182131347190535807180),(1471,1612345848116297807),(1472,129207784521837),(1473,52230493716505),(1474,1139544860908806301),(1475,130306826453197),(1476,819751896520187958),(1477,986399381686542483),(1478,986391685037899935),(1479,1139543212648267957),(1480,175930250043445),(1481,13318846477486608433158),(1482,73148646149313139567640714),(1483,1089992070801293514),(1484,139104060399804),(1485,2974039),(1486,34760602292582301121052751),(1487,9335169527061367455956),(1488,103366642786331),(1489,1062978719844114637),(1490,9335169527061367455961),(1491,114852565094406983399596124),(1492,132506990485703),(1493,183623744045063),(1494,1089975025887764626),(1495,130305953980587),(1496,1085496717980950733),(1497,13318999609771288756258),(1498,19193585695),(1499,8929066404872709161106),(1500,1139543212648243401),(1501,1950157048700657686),(1502,8929291605748087423181),(1503,1657454963591094376),(1504,9298244509317235048649),(1505,73148683047312037668053194),(1506,73148646153823889913397452),(1507,126458401513674),(1508,9335169527061703000269),(1509,139104597270589),(1511,1058466323519676623),(1512,1026942224498704541),(1513,8670987639222433071242),(1514,69521204522110359302250644),(1515,1026939475719635101),(1516,8670987648569691291822),(1517,129207784562827),(1518,14056995511447220715608),(1519,93696068076206599713513494),(1520,932356185419800747),(1521,129206508961931),(1522,1094495119531794579),(1523,132506722083019),(1524,623997044324487280414646960322),(1525,76473450479740094625972418),(1526,1058448729185902765),(1527,1288079525166899231),(1528,1135039612953886923),(1529,1094477525197996179),(1530,1666430276136091730),(1531,990912328840200339),(1532,13892640843),(1533,1666466560019677234),(1534,100067437764751),(1535,626472622208523650349258932396),(1536,113812943519879),(1537,1540294300586934294),(1538,1540294300586934342),(1539,4612231017210124402744),(1540,60487216347533177735584826015986638892),(1541,986403780672577695),(1542,102816485294234),(1543,819754099772031030),(1544,1139540462862295197),(1545,1058449279075868826),(1546,1085463729074946190),(1547,119861331779730),(1548,8486322025257252274310),(1549,896312544523829383),(1550,8929282598548832723151),(1551,120960977551507),(1552,71032804599555056316268682),(1553,8633913992795529773222),(1554,4612231017210124394521),(1555,87421711761550),(1556,102815008792718),(1557,120411087610010),(1558,113812742463647),(1559,542281213413427157804422217866),(1560,6715407537944660877366),(1561,3357703783267290365978),(1562,102816753819818),(1563,932341341341606023),(1564,6899902026121131114550),(1565,8670987648019868237962),(1566,8486434619096563007647),(1567,128106997825735),(1568,544997684231733273),(1569,109413622153383),(1570,896316391606640786),(1571,1049465169229701263),(1572,1040428282691272873),(1573,103366643761299),(1574,29058523178),(1575,157236269932573),(1576,136355885244596),(1577,76472970792326687394119834),(1578,1032518465439651539981880352866),(1579,711654511420612638),(1580,5111781311226121239412234320969931),(1581,97317249196170),(1582,7158183480144327598234),(1583,132506923163821),(1584,1135011021960085660),(1585,1135011021960126620),(1586,28714165179373609868795926),(1587,873796744135131270),(1588,101716571013289),(1589,16616688737389691836617105506075492358),(1590,8929066404873044705419),(1591,7158124910807975280774),(1592,113812541137055),(1593,486447588594638895),(1594,1612398074918617126),(1595,2089335797133173826439968242941962),(1596,4722929494952654897181),(1597,544759813427198308464242081834),(1598,13651113095329869160503),(1599,129206173646957),(1600,1878064824006098994),(1601,11437499272096421175334),(1602,6862977020473640075402),(1603,129757943210096),(1604,1876080),(1605,136355549659256),(1606,76171182126821597655203935),(1607,986404327542382734),(1608,139104395583661),(1609,1139539913509036205),(1610,56522964092030820783693846),(1611,8929210536005851103378),(1612,73148092670419289255329931),(1613,100065759912075),(1614,9298244509316563935374),(1615,16711409817),(1616,788217356300238983),(1617,127007485845639),(1618,842269349196808334),(1619,131955221282874),(1620,9335137998015349260457),(1621,8634062630277010899082),(1622,73148645725928042867335277),(1623,9335151511563211866284),(1624,927841585709244470),(1625,1139513522210095274),(1626,58639506906351264882311302),(1627,71032730812578761746538634),(1628,752189109372567687),(1629,71031291772860937777823879),(1630,1058470170803527855),(1631,614092012926716686327011000498),(1632,131956026753114),(1633,74962330085198055907704998),(1634,1135028616763613340),(1635,8633787863964255625246),(1636,1139542662825058485),(1637,8892141388779454971934),(1638,7464236253309627766300575099322402),(1639,1085497268139139241),(1640,1657391190910009447),(1641,1139547610761617589),(1642,8633918501343362138284),(1643,188569398624294),(1644,8043492043707663343646),(1645,136905372336297),(1646,21475827767),(1647,1135026967361953948),(1648,76473745654666871944454338),(1649,990912328639144093),(1650,132506721837225),(1651,1139544862318485692),(1652,8633913996085943459883),(1653,1080994218401956011),(1654,1116994972370542650),(1655,129206509232267),(1656,1116992773347287094),(1657,9150269687976908865625),(1658,132503836164269),(1659,891813343278653575),(1660,128104850071694),(1661,8634058125027780444298),(1662,6899884020519520125071),(1663,6899911046515867771027),(1664,52896666536813259746492494),(1665,58639839069350577686372486),(1666,14698152093),(1667,716156463526002742),(1668,157235464626202),(1669,8634067138824709456076),(1670,576504187979350047),(1671,8707921672962785788108),(1672,128657693171867),(1673,76169189346985196162318365),(1674,13208386729564038815782),(1675,8892384588107202551974),(1676,130305752514731),(1677,4243233078744281972815),(1678,1135033563760001095),(1679,467997858884264306003884032134),(1680,824246703410618515),(1681,579425459663898580501503492230),(1682,4746653365566657063391271668760710),(1683,113810930253963),(1684,7158129430351393734795),(1685,136353267253361),(1686,824246703410593945),(1687,2028374673607142817089751238328326),(1688,113812943659143),(1689,58639654547857848767987850),(1690,4243161012902765838362),(1691,932341339932188702),(1692,113811198763143),(1693,9298240006267967209642),(1694,76473561092627450245251228),(1695,4624869764775942602002249773301894),(1696,6789226075725204021383),(1697,1116991675178483832),(1698,824246153319178382),(1699,13355924648408021327914),(1700,129207314800775),(1702,139104395698349),(1703,8043492070650799120522),(1704,103366643605651),(1705,139104396075184),(1706,1666395641519816795),(1707,132504641470633),(1708,1135043461781430389),(1709,76171477310752275358351477),(1710,133057014775922),(1711,1062978719843836079),(1712,124806650757288),(1713,8412557571359201657000),(1714,1026919682631073959),(1715,9298249016208954138736),(1716,8929206002164486258781),(1717,1121521666306441410),(1718,1135007722015465502),(1719,66800641758581733673123996),(1720,113643749955257346237980728),(1721,113811198918791),(1722,12618117945200270843926),(1723,1117013668095656088),(1724,846779546565165203),(1725,1878064824006230066),(1726,626472622208523650349258932401),(1727,9298240006267967250602),(1728,7261701873630495424845197523337246),(1729,1035941174596657182),(1730,1058472370967797960),(1731,75264561540098963818348705),(1732,11437499272096421175318),(1733,1139513522210095258),(1734,14496817309),(1735,824246153117777944),(1736,810742502202212376),(1737,1053941280395296874),(1738,846779546028318867),(1739,1026919682631098536),(1740,927840490828922958),(1741,8486430115490425069607),(1742,238051448545327),(1743,981870484633411611),(1744,10552519480648845975583),(1745,1974501),(1746,8486484121854260568154),(1747,70729023428980979902242951),(1748,711654509138894875),(1749,6862891406993494630427),(1750,837756402310529047),(1751,100065758928919),(1752,1035926881885814886),(1753,1630433370859986986),(1754,4722830405312002252842),(1755,9150620988537844391975),(1756,233104854622302),(1757,1441222253529718809),(1758,11437247068317056942099),(1759,86871619592215),(1760,11142887389289425362991),(1761,16644964481),(1762,8120942647),(1763,9187406391946964574286),(1764,13490184345),(1765,792729753027199111),(1766,25569501243),(1767,238050374803487),(1768,1058470171944280203),(1769,720663362091032723),(1770,1914089222441812010),(1771,932341891634380939),(1772,1058466873409659027),(1773,1094495119531524243),(1774,1914123857125269602),(1775,16979828889),(1776,238052656504888),(1777,129206240657503),(1778,932341340804661275),(1779,1058466322848276639),(1780,1121521666239250592),(1781,1139543211708489904),(1782,1026941675011326105),(1783,1279143794234859546),(1784,3948017612972643049501),(1785,72846193301954303540723881),(1786,139104932307097),(1787,139103053267039),(1788,136905372541104),(1789,27649843225),(1790,13872496542763753201720),(1791,3948017612972643049498),(1792,4125806661722910743014263376384913609589063714),(1793,1360119526213394470),(1794,11142315362309506523183),(1795,129206173704365),(1796,11585037196439035723823),(1797,13651108587333000847410),(1798,1139544861982818365),(1799,1139543212647915689),(1800,16107577391),(1801,1139547611097522349),(1802,38689869460746878073782314),(1803,5132048865549338369749982723555522),(1804,16979845277),(1805,1117027414004433076),(1806,9335169527060226343092),(1807,139104060145821),(1808,9298248970029465772060),(1809,1116992773615460380),(1810,9298001285247925452954),(1811,932341891634348167),(1812,188022797131798),(1813,932341341543014539),(1814,927827293534535741),(1815,76170997447705630625464474),(1816,932341341542989959),(1817,4612167953620597465117),(1818,122113314242282404788322333),(1819,564566551271195428713596698780),(1820,8929210522808490254475),(1821,235851351318557),(1822,23018790943),(1823,136905372827817),(1824,1135039057962598461),(1825,8855419025868774957083),(1826,1693423836756484184),(1827,76171477306278366437613771),(1828,6863008500583537827867),(1829,132506654736553),(1830,7584071740),(1831,6752197464743073595422),(1832,1612345298024783910),(1833,126456924520550),(1834,6973711525362110013470),(1835,8855491110951476633678),(1836,9150404814659709632569),(1837,1139540462795194525),(1838,1080962878159519856),(1839,9335137972723561955484),(1840,1860045476553375786),(1841,7158160953350030549130),(1842,1139547611097522381),(1843,1026919682966642856),(1844,1049464069583937707),(1845,9150639005135377129515),(1846,8855491099955487432747),(1847,1135041812513923252),(1848,138554572914812),(1849,981883686357368922),(1850,1080990361922953287),(1851,9298240005716868702286),(1852,7707939643711617773674649356976188),(1853,71032730817082911062605962),(1854,4243161012901758885910),(1855,623996742129952822722942402616),(1856,9298212957725321977899),(1857,1058470170803527819),(1858,1035937327380496551),(1859,7505115550093248009750285254524978),(1861,86446239585475346231975958),(1862,38690238436166247341867100),(1863,986388934446801043),(1864,7626810007715158032248881940398136),(1865,111230326070596813047300186),(1866,1067478468093370536),(1867,5132063721132262569601880192155829),(1868,824256598410469415),(1869,126035128925842303265628252),(1870,233653402034223),(1871,76170813065823939258712152),(1872,9297861642867312123931),(1873,8043618171438351753274),(1874,10552627601129059090546),(1875,86447494243346119558103164),(1876,13577366654731688960103),(1877,76171182140359338062487722),(1878,1053925883809448025),(1879,8486484144393913065499),(1880,8707921662516351344815),(1881,11585118260681968443421),(1882,10552519497145681133599),(1883,16980312277),(1884,1414224295265525810),(1885,139102919475402),(1886,1085468127255666827),(1887,594280737700078172957720911960),(1888,990912328437588107),(1889,4868241350068433632791428345151600),(1890,6899798441129537486876),(1891,62568368241635472765436038),(1892,581900129672843494267743715462),(1893,1139531116342124698),(1894,626456299680560257235109888134),(1895,120410416210059),(1896,7637776301465502171283),(1897,9150427321111833264248),(1898,203417369329699),(1899,175930451370025),(1900,626472622171585122908642017474),(1901,11142887346400217391128),(1902,86444025931174699101544507),(1903,626472622208528154501192302766),(1904,74962293200719308108980422),(1905,626472622171585122908172255426),(1906,1693423836756607001),(1907,1085468127255675049),(1908,76473450479738993235148974),(1909,599229174639565999459586490502),(1910,76472675473255582055694476),(1911,109412029908202684592807978),(1912,427874953908863002),(1913,87421711728782),(1914,128653464518751),(1915,75264044972715906979946690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9061fd84010dad 0x2241fdcded0e21 0x143412086ce8803 0x37dc23f84008d9f) (w 0x11fc3b989a31306 0x35b436789188803 0x131c4d384010d9f 0x11fc3b9876f0eea)) (q (w 0x3bd42c889a30016 0x246c2cb8ae50b2a 0x142c57f44018382 0x121457e8ba50e22) (w 0x268c4c1800b1bee 0x246c491836f0b22 0x12cc20285488daf 0x169437486ab1386))) (q (q (w 0x35b45f884c50482 0x1dbc3ba89a70dae 0x16444d185dd08fe 0x248c2cb85951dea) (w 0x165c57284011236 0x314a200c1c11236 0xb741838c51067e 0x37dc2ec85d3173e)) (q (w 0x352420044059306 0x28020e0c1c11236 0x301a200c19b00be 0x42c09946d78606) (w 0x219c5098a108f83 0x301a508c7f910be 0x28963e387cb1342 0xba529c9971de1)))) (q (q (q (w 0xe1459241c18382 0x2bfe4cb8e0894ff 0x2bfa592cd130e7d 0x21d43fc8a0511b2) (w 0xc7c4a5840e95ff 0x103e2ee82ab0836 0xd04352898114fd 0x252e0308ec68d4b)) (q (w 0x273a53fc1dd05d1 0x2a22592cb25132e 0x26d43b942c38586 0x19125b5c76f0eea) (w 0x11fc3b74bcd88fe 0x352e23f87729a27 0x268c23f841b16d5 0x11644b589190b22))) (q (q (w 0x2ec222844106de 0x23cc2ca807900fa 0x37b677a81c1179a 0x20c37d8e991b01) (w 0x315422086eb0d5a 0x1ab62ca847f0eea 0x1bc439a866d0f2d 0xaac35686fb020a)) (q (w 0x1d841fd847f0bba 0x246c4c48983131e 0x16444d184c71dea 0x269c4798df71a96) (w 0x37b42ca8d1308fe 0x10121fdc1c1179a 0x45c12782e919d6 0x23cc48d8989131e))))) (q (q (q (q (w 0x2f342ca83fb0b22 0x269c36743fb8382 0xfec263847f0eea 0x165477a85911346) (w 0x307a1fdcd4b1a26 0xfec1c188ad1bee 0x165438281c1179a 0x32621fdc91b11e6)) (q (w 0x1112202c00d0232 0xe1458686ad992e 0xfec2ca88f3001a 0xaac59243fb9236) (w 0x26d41b78bc68d9f 0x1ed456c46f1882a 0x11645d281790406 0x26d460e852c936b))) (q (q (w 0x2c964c48459174a 0x12125fbc10f17ed 0x35ac22c8595164a 0x24c449285951312) (w 0xd0c5de4c1d88b2 0x1ab40898ab4977b 0x2243904c55983e 0x2bf423e8825192f)) (q (w 0x24c44928ba5177a 0x165422c8c1d158e 0x20b264cc459090a 0x307464c8d6b88fa) (w 0x1bc43374c1d8b22 0x19cc33b80170cc2 0x18cc3e146f191fe 0x284457382d5132e)))) (q (q (q (w 0x3b440a981510daa 0x1bc40878e8f0c52 0x22b40e082790bba 0x3b042ca8705183a) (w 0x2562378c48507f6 0x170c263848f0482 0x198433785630a1a 0x23fc3398677002e)) (q (w 0x265c31947c38bba 0x106c1558ae7144a 0xc0c48b46338bba 0x21d43e487550ff2) (w 0x1b5464682d50c66 0x3b440a6815312d6 0xfec061810f1d1e 0x16543828c1d115a))) (q (q (w 0x18ce378845b088e 0x1f0c08983850d59 0x22b41fd81c10c66 0x111c2ca8705183a) (w 0xcf46bb46338de2 0x209464b882c8de3 0x3a3c0a987c388fa 0x245e3198ac707f6)) (q (w 0x2b1c0a680bf0f85 0x245c55a83fb0226 0x1ab24acc6330382 0x2ad40898959008e) (w 0xfec2ca81c1122e 0xfee01785910c66 0xe1458685950d59 0x18ce47981c1179a)))))) (q (q (q (q (q (w 0x3b9c03b8eed0025 0x29c08281eb1d96 0xc44bf805302ae 0x2bf45f58595136a) (w 0x11642428489153a 0x2b944c1898f0382 0x18cc00688f307f6 0x2f1c6f18c58814f)) (q (w 0x2b944c1898f153a 0x18c64e491791e6 0x2a446f18bc092b3 0x263c2458489178e) (w 0x28464798ae51306 0x121422a89590691 0x23cc572898f122e 0x18c51449599306))) (q (q (w 0x18cc00681c112b2 0x256647983fb014e 0xbcc2e3824117b9 0x1d846b68775134e) (w 0x268c48c85dd08fe 0x24c6cb42418b22 0x93c174808503a6 0x10e40ab80bb0482)) (q (w 0x1d6c27083b1086e 0x344c0e08afb098a 0xd2422d84470c66 0x284448b848508aa) (w 0x260c572898f014e 0xfec47989590b2a 0x1d6c10a853e814f 0x378c5148ad70a12)))) (q (q (q (w 0x7044ac849b014e 0x2fc2053c8f307f6 0xe4a05dc0d70952 0xa5206bcafb0952) (w 0x10a44d78b191396 0x110461583d90106 0xedc6168143028a 0x249457e8031136a)) (q (w 0x24c42c884850912 0x165457281c108b2 0x2fc2120c3fb014e 0x2f1c1c180bb06d6) (w 0xba42b186ce8727 0x19dc47f866f02ca 0x1bb437d463382ce 0x1bb62ee82ab0d9f))) (q (q (w 0x21d450989f30f91 0x18cc36a86ed0ff2 0xcdc64e8c2d0286 0x2c0c06b84c50eb6) (w 0x5442ca8ae50382 0x2cbc4b58a230916 0x16441c98485088e 0x35e1fd80a70482)) (q (w 0x76c7758d1f0629 0x14240a1814517a6 0x1c141c18a291442 0x2bec25480d683b7) (w 0x122c0a88a2303b6 0x2b940e085910726 0x9041fd80a70b2a 0x35e0ef8228814f))))) (q (q (q (q (w 0x2f12053c0a7005d 0x2f245f58aeb07d2 0x116449285910b2a 0x29c5598ab107f6) (w 0x9067238bc483b7 0x20bc41686d70e89 0xa5414b847d1056 0x19c04189af042e)) (q (w 0x2fdc31484410692 0xe2455a80c3021e 0x76c20a8ab30482 0x165462a89250b22) (w 0x12240a881c11562 0x76e053891b07f6 0x54c0ed83430de1 0x29c48d85910912))) (q (q (w 0x2ad41ec8acc83b7 0x76c22a84831d1e 0x246c55885950382 0xc0c49441db814e) (w 0x1d142b186968483 0x20ac417882d0e42 0x246c0a9815108fa 0x18cc20d8d6a8c67)) (q (w 0x1a5e26e836c8c67 0x1b5600880151569 0xd2434b85950c65 0x115c55984550daa) (w 0x54c4b581c106ca 0x122c24284591236 0x29c55883fb03b6 0x54c3198b3a814f)))) (q (q (q (w 0x398433141c19236 0x1c420edca05039a 0x11fc3b08775184a 0x18ce1978ef687f7) (w 0xde234bc05717c5 0x18bc353867d0926 0x251c73c84530782 0x198c332856d1366)) (q (w 0xc0c4e08c071252 0x1c843a282ab0836 0x10ac2ee815302a2 0x1ff44108ac71562) (w 0x11f44178e571586 0x29e2cb80a686f3 0x29a21e0c47f0ec1 0xa7c5174493937e))) (q (q (w 0x18be053847f0ebe 0x1a9e053847f0ebd 0x55a36ac47f0ee9 0x2bf420a83fb19c6) (w 0x26244928a9d1346 0x246c24489191306 0x11fc317877487f7 0x33f4444462f8782)) (q (w 0x20404184c3076e 0x2daa040c36706d6 0xdbc040839308fe 0xfa41ec8b970852) (w 0x2bf420a862f07f6 0x26244928a9d1346 0x127448c89831236 0x378c5e140819dea))))))) (q (q (q (q (q (q (w 0xc1c48643fb9236 0x135c0048e97061e 0xd7401184c309aa 0x12740538599136e) (w 0xfec0408b25136a 0x260c4c48925153a 0x29a2376c4411236 0x19242eb88f705d6)) (q (w 0xa8420182850ac2 0x36fc3ba8711047a 0x2f3452b83c108fe 0x1a9c22080dd0dda) (w 0x20445989a315fa 0x26244928a9d07f6 0x330a201c91b1306 0xd9c4d783b717fa))) (q (q (w 0x100c1f4842906d6 0xfec24e8081164a 0x24940538afd153a 0x121448d89891306) (w 0x24642b186d48103 0x100e1c2840487f7 0x1a9a040c08111e5 0x164c0404405853e)) (q (w 0xe4c46a8d4a8c93 0x246c20286491a26 0x105448c89a31dea 0x307c4918bcc8c93) (w 0x1212376c91b1166 0x26e443f46498c92 0x1ac45e646f18d4e 0xedc378805f02ae)))) (q (q (q (w 0x12242028ed906ce 0x2bf468988b31346 0x24c448d859315ca 0x19242428081124a) (w 0x12640958adc8d63 0xf442bc8c2b0bae 0x101416146f18b26 0x344c37886b11a96)) (q (w 0x122420a85931166 0x20449280a7090a 0x2064d1891b0c92 0x246c24286330dd9) (w 0x1bb2040c0811306 0x20647980811bc6 0x1cd2324c4c5111d 0x11fe040845b08fe))) (q (q (w 0x2bf42d482a112d5 0x15d2150c5dd082a 0x131417484c30462 0x6fc20285a70c5e) (w 0x19444d9888b09f2 0x170c37f86f70dfa 0xdbc21c8d4b0a1a 0xec424e8ef516da)) (q (w 0x16641fd835715ae 0x111c05385dd1346 0x246c22c89190d4e 0x115422b89830692) (w 0x18a1fdc98f0102 0x15d65ed8509042a 0x37e41c18a291246 0x11541a4845917d2))))) (q (q (q (q (w 0x20422b83fb0dce 0x18be4c1891b131e 0xdbc13d8c750761 0x26cc4e18af50a96) (w 0x17742e186f70d56 0x2bd2355c50d091e 0xda41d8836f115e 0x1aac2b085b9098a)) (q (w 0x143424785dd052e 0x1b9c4568ef511de 0x163c689862f1a96 0x116448c847f0daa) (w 0xd24223891b0d4e 0x115c4c78a9d08aa 0x1aae1fd89830102 0x1aac358c3031515))) (q (q (w 0x352c37388ad1dea 0x246423f83fb0c5e 0x204223891b08b2 0x2b5c5b6839287f7) (w 0xc0c2e4462f86ce 0x11fc48c84470bba 0x2462355c08108b2 0x11fc040845911de)) (q (w 0x246236ac9a3080a 0x11fc04084590606 0x2f3412686708ddb 0x26e443f805f044a) (w 0x1bb42e385610abe 0x1b54355850b0a7a 0x13841d88437070a 0x17745818c9d06d2)))) (q (q (q (w 0x116448c86a7088e 0x115c4c183491236 0x10144c7808108aa 0x164c3658d131346) (w 0x1b5435846a787f6 0x111c77a86a71a96 0x11fc04084591232 0x2f9459183c08d4f)) (q (w 0x155c2228b0d179a 0x2ea429f850b0aea 0x101422c8919088e 0xda44918a291346) (w 0x115422b834915ae 0x2041fd86a70706 0xf064c1891b131e 0x12342598b390d69))) (q (q (w 0xf046a58b7d098e 0x344c3538ad70696 0x115c4d184050b26 0x246c04084591232) (w 0xfec2c683fb08fe 0x27dc3e6408191e6 0x29c3f287dd0f62 0x1d3436b88608783)) (q (w 0x2b3c3ef43fb90ba 0x359c7208928880b 0xb0e161808102a2 0x29201ec03d009d) (w 0x45462e40018002 0xbac4cb83030ff6 0xb0c1fd40a58102 0x29c23e87d28587)))))) (q (q (q (q (q (w 0x3564120874a88ff 0x2cbc56d424190ae 0x1a9e04080a70aeb 0x1aae1a183d11a15) (w 0x2afc5518a810101 0xde236acab31562 0x2b1c0408153192e 0x1aac36a437988fa)) (q (w 0x2ac45598abf1546 0x2d743e18ac68d57 0x278c118855f09fa 0x110456d80dd022a) (w 0xf441f88593087a 0x1b5420a815102a6 0x20405384850912 0x2ac45598abf1546))) (q (q (w 0x11f4417443d8d56 0x10f621e8d6a8d57 0x1b541a183e91a15 0x2ac455f8aa3090a) (w 0x28fc3e946d59566 0x45456d847d1056 0xfa40a8844101ba 0x29c242848915fa)) (q (w 0x2afc5588ab30102 0x10f436a8a950692 0x2acc5588abf1546 0x54c56d8aec887b) (w 0xed236ac081014e 0x1b5e04081491a22 0x10f2376c9b910c1 0x164c1b146f1939a)))) (q (q (q (w 0x904118855f086e 0x2a420d8303149e 0x214c3ec88570e96 0x1bc455184a7095a) (w 0x2b6c4b5802f13a6 0x1214245815102a6 0x90621e8081014e 0x2c34378cc9b0299)) (q (w 0x1bfe57c8391075e 0xb5452984c915fd 0xe4c1188a670ca6 0x164c24c89810056) (w 0x37408a8143076e 0x273405385dd0882 0xbc5e7834302a2 0x10a41f883e9087a))) (q (q (w 0x904040848902a6 0x45451787ee85ab 0x5bc0b688ff02e2 0x2fdc220866f0f02) (w 0x26340538adb1946 0x12240a9842907d2 0x2a8c16a82410102 0x1326017843d139a)) (q (w 0x105426483930585 0x54c56d824102a2 0xb5405380810912 0xbc21e89cd1546) (w 0xd5450b87f88587 0x21c439887550152 0xfa416a82c30fc6 0x12240a881530852))))) (q (q (q (q (w 0x20405389cd1546 0xb0e0178241087a 0x99c0b8835d0931 0x4540a18313076e) (w 0x2c1462985d70a4e 0x2aec1f483f117ee 0x54c2148343179e 0x12244928ec102a2)) (q (w 0x20405382c308b2 0xb0e0178241087a 0xe142af88c91969 0x164c5e384370872) (w 0x122440384ad094e 0x16a216ac08102a6 0x2e9c37e888b053e 0x211c16a884f1ab2))) (q (q (w 0x17746d18b7d1096 0x214c1a284a7082a 0x215c22380a70fb2 0x54c244843d1216) (w 0x20412083470852 0x906161802f0856 0x21bc7208d670b8d 0xc0c2b189ce8587)) (q (w 0x170c1818e2085ab 0x2d721c9c5dd0b92 0x222c37d443d8836 0x177436744c98cce) (w 0x25ac0538adb0d9f 0x13146b5808102a6 0x1bee12083411606 0x2b14334847d1b35)))) (q (q (q (w 0xde23f7cab500b6 0x1b3a37dcd6b0df6 0x3114367c36d098a 0xd943674807814e) (w 0x35ac1208807000e 0x29c040815315b6 0x183c36a46cf8b26 0x11f441787450606)) (q (w 0x204223815101ba 0x28ac2ab84448c1f 0x183c0a687ef0712 0x29c040815315b6) (w 0x13f421e460f8b26 0x93404282770abe 0x19c2708c5f0026 0xd940a6844506da))) (q (q (w 0x1c006810f07aa 0xd042c986cf0c1e 0x29c56d8d6b0482 0x54c4b58483005e) (w 0x1f0a126c6fb0102 0x9de04081530b26 0x9360e0824d158e 0x12141b58afb06f1)) (q (w 0x11f43a24379867a 0x13fc2ad82e8887b 0x20408a84430882 0x319411d85f88c1f) (w 0x71c39080010152 0x20944bd867903ea 0x1ff43c687d30fd2 0x1724229860f08fa)))))))) (q (q (q (q (q (q (q (w 0x14e42b6856f0a16 0x2b1c4948e450b56 0x121413b841506d6 0x9042ee83790b26) (w 0x29c0a98adb1ad6 0x251c181824d005e 0x199c304888b0cca 0x1aac0a8843d0daa)) (q (w 0x103a000c1c10102 0x1c8405482f70962 0x16ac23e87d3104a 0xbac18d86671116) (w 0x342c1e1855315b2 0x116419e80a70bba 0x2b1a0e0c593082a 0xcdc0e0827717d6))) (q (q (w 0x2b6c6b58341067a 0x706053808102a6 0xefc3e982f70e41 0x13f42618ac70302) (w 0x2e945e285990a36 0xcfc19e81c1172e 0x1164053808102a6 0x44e9836706d6)) (q (w 0x2402000c02f0482 0x2a2428985150996 0x16ac2858b5d158e 0x199c4a3888b0b92) (w 0x12942b6856f0cca 0x2b6c20a892915da 0x17746e4848b0b26 0x35ac1208081014e)))) (q (q (q (w 0x116c21e84470002 0x2d9c2d541c1805e 0x199c4a3888b0b92 0x2bb42b6856f0cca) (w 0x71e2ee841b1252 0x116c21e80a50381 0x1aac0008241066e 0x7060008489005e)) (q (w 0x11fa0fac47d1055 0xd0419e83370542 0x8ec35389ce8477 0xc0c50d86fd1116) (w 0x904223845b087a 0x12246b58563005e 0x1aac00081c103ea 0x601780011222))) (q (q (w 0x1f2a0e0c9b90e99 0x132418d423b8dda 0x25ac0538adb0bba 0x1cf2126c08102a6) (w 0x93418189a10382 0x2db464e84c500c2 0x2b6c0a883411606 0xbc22c80a702a6)) (q (w 0x70612080810002 0x111411483d502d9 0x2ea429f81430a3e 0x28a434b8a2106d2) (w 0xbc19b838315ae 0x90404080011a62 0x18411d87e4849b 0x9345b68c9d0382))))) (q (q (q (q (w 0x54c56d80010482 0xbc22c80a70102 0x126403d894c8383 0xe1421b843918de) (w 0x1846168a2106b2 0x90419b8081014e 0x53211dc001005e 0x10e41ac849918ce)) (q (w 0x29c1da83b7086e 0xbc12083370102 0x8c45c1424d8002 0x19d40e3867284ef) (w 0x157c1ea832302b2 0x1584126805d04ee 0x29c56d8151139e 0x288c0e0896b088e))) (q (q (w 0xbc00085930d96 0x1d320acc08102a6 0x5441818e410112 0x71c3ef40898102) (w 0x5643e7877f0e7a 0x111c0538adb02a2 0x704040815312d6 0x50c6ed816882b3)) (q (w 0x28a45be86971246 0x90419e80810706 0x5620e3c02f0002 0x54c4b585930112) (w 0x11640e081c70102 0x1f144374089805e 0x54c0e0808910c2 0xbc22c85930102)))) (q (q (q (w 0x184514823a8113 0x273c0c585610f92 0x217c054830312ce 0x2243f188750eaa) (w 0x4223845912d6 0x2040a98adb02a2 0x2262c9802f014e 0x1c1c3c089b90cc1)) (q (w 0x1740a1844107aa 0x3b042428367076e 0xbc12085930112 0x2040a98adb0002) (w 0x3ab42d44089814e 0x17741c98cad0a1a 0xd5464a87fa82b3 0x1d5c43987cb0152))) (q (q (w 0x2040a880a70fca 0x1d5435888668383 0x222c74881c102b2 0xc7c3328667128e) (w 0x30b41d88b6d0872 0x9042ee835715ae 0x29c56d81510002 0x25ac0178459088e)) (q (w 0x2242cc808102a6 0x3b6c38d4159814e 0x198c05488910e2e 0x2c941e0831f13fa) (w 0x2ff422089af1112 0x1774261818102c6 0xdac053815315b6 0x50c02b805d093a)))))) (q (q (q (q (q (w 0x20419b8367076e 0xd9c56b8c2d0b32 0x9040448159090a 0x29c0408001005e) (w 0x56654483fa8113 0x18ba0e3cb2513a5 0x904244848b08b2 0x8ee0448001005e)) (q (w 0x319c2d485610931 0xc7c33381471116 0xe1421b843900ba 0xd9c5e383b715ae) (w 0x20405385dd082a 0x2240008241066e 0x224245802f0b26 0x1222126c0a715b6))) (q (q (w 0x372412682778112 0x219a126c2410102 0x1f2454580611452 0x259c3328db7128e) (w 0x116c3aa80a515da 0x90419b8081088e 0x164c01780890002 0x2a456d823b10da)) (q (w 0x21d405387e30e62 0x9dc22c8dc9049a 0x29601782410102 0x222c26181590585) (w 0x19943338181128e 0x1274512831f0cd2 0xdac1b38ad7185a 0x90404085dd082a)))) (q (q (q (w 0x29411d8001005e 0x116c22380890916 0x32543e44159805e 0x1fe408a814900c2) (w 0x21c43aa80a906aa 0x29c56d81590fc6 0x29404480010102 0x12244b5802f08b6)) (q (w 0x71c01740898112 0x6052823b0002 0x9040008dc90111 0x2262c680018102) (w 0x2094535818705ed 0x2b1c23e87fd0f1a 0x251c2e4850b030a 0xc6c2b4856b0cca))) (q (q (w 0x2a8c181829d139e 0x10f4355847f03ea 0x11642c78ab3157e 0x1774223896b1562) (w 0x2040a981510002 0xd543f440a58112 0x56623f847d0152 0x1aac0e3c50d09f1)) (q (w 0x2b1c33185d31366 0x6fc29e831b0b5e 0xb94174821505d6 0xf640418c8f1112) (w 0x110c2208bbd06de 0x2a545618159022a 0x7d420f8a9d053a 0x2afc21e847f1676))))) (q (q (q (q (w 0x2942428ab31562 0x54c0a880010bba 0x35a052c0890102 0x141429c81b903ee) (w 0x368c5f440d78a7a 0x7ac0b98c4282b3 0x9b46c341f59402 0x7d41728ca5062a)) (q (w 0x3064637894d00f6 0x28841ac83690872 0x5440538061185a 0xbc51184590112) (w 0x2734000858f0102 0x1ac43f9407b814a 0x70405486070e7e 0x5440a18c8d0782))) (q (q (w 0x177418f8665128e 0x1ac43fd41c18102 0x8ee39f87f30fea 0x1f6c3d8848f03b5) (w 0x181c3f287dd0fc2 0x10e40a6809d0476 0x29c0e083b506de 0x25ac223808902a2)) (q (w 0x19944a3858f02a6 0x11544e68159063e 0x294017845908ae 0x70604085dd0002) (w 0x1f7439e86b10fbd 0x27941188b830fca 0x19944a381c1022a 0x54405385dd063e)))) (q (q (q (w 0x54c511896b088e 0x115c22a89cd02b2 0x4052802f08b2 0x31e43ef41c18102) (w 0xa743f287dd0e7a 0x54405385dd0382 0x2040a9896b088e 0x115c22a89cd02b2)) (q (w 0x4052802f08b2 0x10e4014894c8383 0x30b4510807b1302 0xbc05280810382) (w 0x2e2a03dc0010b1e 0x7ec0b289cb1b0e 0x140c5e983691bf2 0x361451089230a12))) (q (q (w 0x1ec1c18ad716fa 0x288c373858f139a 0x4017845908ae 0x1ee05280890102) (w 0xa74286848f0d71 0x210c42587af0606 0x368c423884f1262 0x5ec3ec874b0e4e)) (q (w 0xdbc319817d02ee 0x1774017858f172e 0x2040a98151014e 0x121420f80a50112) (w 0x2d220e0c00100f6 0x8ee49081db8b1e 0x273411d8383172d 0x121420f84230382))))))) (q (q (q (q (q (q (w 0x404480a500f6 0x2262c7836280f7 0x108c2448ab31581 0x296000807b0916) (w 0x51c35d83151aa1 0x215c35286530a1a 0x10e40be817b108e 0x174030884b06de)) (q (w 0x1b5c0ac83631546 0x2942c6858f139a 0xbc22c845708b6 0xff404080a70bba) (w 0x1ec24584230912 0x163c6c240818002 0x108c040802f014a 0x6000807b0916))) (q (q (w 0x19ca017c153090d 0x306203dc10d0222 0x16343de408183ba 0x29e5d682e8814b) (w 0x56642588130691 0x12b425482bf0b71 0x343a0e0c17d02ee 0x1784437423b8a36)) (q (w 0x3a8441f42418bce 0x9de1cf838a849b 0xa8623c89150d3d 0x21b2161c00116e9) (w 0x26aa17bc5e10bc6 0x3d421843238002 0xd564428ae10002 0x281a1bcc0010f35)))) (q (q (q (w 0x46da438b8002 0xf061d28a988727 0xfee1cf8e070f45 0x2252207c29f0d41) (w 0x331c3b9443d8002 0x906120887488a7 0x20f223ec5e91059 0x2b6c18f447f8bd2)) (q (w 0x13262e585388963 0xb4a2b4c51b1531 0x44cc456b9b52 0x17942f488748adb) (w 0x177662b87788adf 0x9022fcce2d105d 0x179441f424185ee 0x92c0e986708c0f))) (q (q (w 0x13b2304c2e705ca 0x1794325460f99f2 0x192e0ee81648c5f 0x1f7a329c0011b89) (w 0x2d52334c85b0316 0x444346798002 0x180e6db86028d4b 0x1dc2353c0010d5d)) (q (w 0x254c2b446ab99b2 0x4e600081388ad3 0x102a09ec0010279 0x409d440b8002) (w 0x10ce00084328277 0x10ba218c0010861 0x4208442f8002 0x104e00084128823))))) (q (q (q (q (w 0x10d2206c0010819 0x41d644358002 0x1abe00088e0875b 0x2b8a35cc0011335) (w 0x458546bb8002 0x1b560008b3e8d9f 0x177a36bc00115e1 0x448145df8002)) (q (w 0x1bee0008b1c8ddb 0x1c2237ec001117d 0x453247078002 0x1c5e0008b368e13) (w 0x197a3cdc001162d 0x404a465f8002 0x1e8e0008b06812b 0x1eea3d8c0011525))) (q (q (w 0x445047bb8002 0x189e00086268f87 0x2c823e2c0011149 0x46d047c98002) (w 0x1fbe0008b1e8f97 0x36e23fec00111e9 0x409f48078002 0x21fe0008e14827f)) (q (w 0x1402266c0010999 0x43d945018002 0x221e0008e288f67 0x39323d3c0010f4d) (w 0x459a488f8002 0x22560008e7e9123 0x3a2a450c0011d19 0x427848a58002)))) (q (q (q (w 0x22b600088c089e3 0x88a000c0010559 0x93c14681670042 0x22be71d86fc855b) (w 0xd3445fc3730759 0x63c074806e9183 0xa1c142847905e2 0x19b4328896d062e)) (q (w 0x205446086870cfe 0x2c34506814c80df 0x20ac0308cfb1102 0x1cbc0ab80a900de) (w 0xaec42e87e10916 0x163c12d8591052e 0x89c43288fd0b72 0x1d4c46d85270b96))) (q (q (w 0x108c0c284dd1bf2 0x1164483846f1076 0x2de2037c817109e 0x3a629e83630742) (w 0x1374211806f0c39 0x2f9a037c4470402 0x1a7a30eca9d0b62 0x1bc242468792ee)) (q (w 0x1be2118df9030a 0x3384427881712e9 0x205c427806f120e 0x1bc2f2887280df) (w 0x2356594841080df 0x23866d78dbf0ebd 0x347443087390815 0x2f1c6d186328e73)))))) (q (q (q (q (q (w 0x7fc094803c91df 0x1f9201ec53d0752 0x193c20641298bca 0x23ce2f287328c9f) (w 0x102a47ac5e510c1 0x179442b48f792fa 0x24062f2881c90af 0x104434788eb0759)) (q (w 0x62c4a184109207 0x195c704490b8152 0x262c1d64657919a 0x17944174917869a) (w 0x246e2f287789233 0x28c09482b911e5 0x163403742b9816a 0x24a62f288689243))) (q (q (w 0xdb24a1c9350825 0x941b6436586ca 0x193e054864e92a7 0x6924accaa30909) (w 0xd3448549678046 0x11403282209217 0x367c09f496b834a 0x18b631685b8827f)) (q (w 0x25d610e8c47043d 0x25de09c88851b55 0x4ea4bec3730b15 0x37c5a2887d90fa) (w 0x21cc18187529307 0x1de03b81329313 0x31a4c5c0df0275 0x31aa4c6c005001a)))) (q (q (q (w 0x1ac01a801b0352 0x4f409d820f041a 0x263e12f88b50c7a 0x133a4ccc50d10e5) (w 0x263c18e44cf835e 0x19ba4c7c66d063e 0x30524cdc0bd0172 0x251c37d49a180aa)) (q (w 0x26ae0068d289347 0x1c5a4dac1bf0f65 0x28c09e49b9839a 0x2706175856c937f) (w 0x2b5a000c5e90001 0x45422149e386ce 0x27de0cd862293e7 0x2a924fecd5701d1))) (q (q (w 0x35d42b18a079276 0x284e1ae8c2c9423 0x173a511c8eb1181 0x10ba2e7c5050a3e) (w 0xf2c3534a259666 0x250e4a18138945f 0x10d251fc20d0129 0x1afc27a4a4f8796)) (q (w 0x124e2498c7c94a7 0x252532c9790eed 0x2b8421a4a89844e 0x2a4e2478b729517) (w 0x163c74f4ab1901e 0x261a559c427082a 0x181a55ac3b10696 0x2acc55a8633162a))))) (q (q (q (q (w 0x248424a81510ef2 0x240421388f3082a 0x18ce31788570ade 0x18bc42b89010c39) (w 0x240421180890ade 0x140c43440898ade 0x1c142628739091e 0x1a3429c83cb10c2)) (q (w 0x150454883a50c0e 0x2a7421184151242 0x18bc42b856f1202 0xf2c47b461d8112) (w 0x88c21f81810c0e 0x3402a803f07b2 0x7fc027822902ae 0x14f41d484c509be))) (q (q (w 0x24842a08539007a 0x122420f8427082a 0x215c2b78901153a 0x2754303403d8c5e) (w 0x142c28e8869173a 0x15044308d1d007a 0x246431984151242 0x240454e861d0112)) (q (w 0x163c31788570ade 0x1b1428c403d8ade 0x14e42628916807f 0x24644908869091e) (w 0xe84346886106de 0x215c4808a9d007a 0x13e044856f0c5e 0x24f412680d70ff5)))) (q (q (q (w 0x1c140278a950c0e 0xdbc1d0868d10c2 0x18cc0448919007a 0x2a7420a89210a82) (w 0x18bc42b856f1202 0x323c1ec403d8bca 0x6dc737862c809f 0x85451d408982ea)) (q (w 0xe0c51480d78a12 0x35e06b83b483ff 0x2ed411480611235 0x164409485390402) (w 0xdbc217869f116a 0x181c1e5844701ae 0x2c0c480808903fe 0x12142c787050a7e))) (q (q (w 0x15bc490854110ae 0x8a228cc62f007a 0x14641db8c430446 0x164404480d709fe) (w 0x14fc29c8b030402 0x12142c787051202 0x24842a0803d10ae 0x2f5206bc56f0c5e)) (q (w 0x122c48d81570572 0xe7c1a483f717ae 0x2a8c303834b08ee 0x13741b1836f088e) (w 0x12142c7890101ae 0x15bc01e892110ae 0x164409442b98c5e 0x2cbc47980a90a33))))))))) (q (q (q (q (q (q (q (q (w 0x111c1a584770572 0xd8c551836f0c0e 0x215c242858f1202 0x35c26e803d1242) (w 0x146215cc62f0ade 0xa1a30ec56f176a 0x4a40c580a9053a 0x1842c888f3012a)) (q (w 0x23d430e891b165e 0x187601e856f0b1e 0x194430e82b9076d 0xf2c217869f116a) (w 0x2a8c1b1860706de 0x111c2c780d709ba 0x248442b8901090a 0x35e01e856f0c5e))) (q (q (w 0x246a15cc39f0719 0x2a405a88f302a6 0x18ce2f287fa8c3b 0x1a7c3028a690a31) (w 0x265c3ab824d0f76 0x248430383cb0bca 0x104a362c56f0c5e 0x122c0c5861d19ae)) (q (w 0xf42c788f5069a 0x24841e580d71232 0x1644094856f0c5e 0x32dc2848095037e) (w 0x111c15c86c50c66 0x35c2a0858f0e0a 0x2484303803d090a 0x18ca39cc56f0c5e)))) (q (q (q (w 0x11dc1b78e830d8a 0x18bc49086070c3a 0x122c39c85190ade 0x23d41a68705088e) (w 0x24842a084850b1e 0x24642b7862f007a 0x2fec316451981ae 0x55c34582bb13e2)) (q (w 0xd341e1804f0826 0x35c48c858f11ea 0x4a430e84dd08aa 0x215c4808aa30b22) (w 0x18bc4908541090a 0x13e01e848b0ade 0x246c0a9829d11e5 0x25242ff86f31b12))) (q (q (w 0x37416b865d0cb2 0x6fc74a804f088a 0x6142c787050a12 0x187426e8df90112) (w 0x4a4319823d0916 0x240428c8aa30b22 0x24842a0848510ae 0x13e2b7862f007a)) (q (w 0x13a094cc4306d9 0x8a4111862309fe 0x164428f80890252 0x2a8c26e81851bf2) (w 0x215c24289010a32 0x18bc01e89210a82 0x188c319404f8ade 0xf2c114812906aa))))) (q (q (q (q (w 0x164428f80891b5e 0x6146fc891b0c0e 0x54422d815509ba 0x122c480804f17a2) (w 0x150442b8485088e 0x15bc317803d1242 0xf2c5498928809f 0x131426e8aa30c0e)) (q (w 0x35c48c89011606 0x12142c788f5088e 0x18bc01e892110ae 0x254c1b240898ade) (w 0x163c5e882d789ba 0x146416b8aa28a3f 0x163c044804f0a3e 0x18bc42b8901090a))) (q (q (w 0xf606b803d0ade 0x13e00780091a7d 0xaec4e5806102ad 0x894031408982f2) (w 0x22415f8013165e 0x1c142a885d481af 0x28ec1148a351a9a 0x194c3e642d7807a)) (q (w 0x27437a85198ff2 0x24c2ea80d9060e 0x126c0b4855104e2 0x55c51a87051ac2) (w 0x30b402f821512e6 0x11bc22382d71922 0x138429e847f0916 0xedc023836f0a72)))) (q (q (q (w 0x11645d48ee10762 0x2734242890714ea 0x24e01e8dc31b46 0x21c2138c5e90ff1) (w 0xf2c2af82d78bd2 0x364398451f8786 0xa5c04380cd013a 0x24cc18b81250826)) (q (w 0x1a7c34c866d0c22 0x1d5417880eb0f76 0x11fc23784470bd2 0x11ac22c8af90696) (w 0x1dda043c03d090a 0x198c37c83170aea 0x1f8c32e889b1292 0xbc4075859505a6))) (q (q (w 0x8c42f4875510e2 0x11bc04383cb0a3e 0x2be41ab86cb08fe 0x1214483846b08b2) (w 0x370c6d189cd007a 0x336586811c810f 0x17a41738c4b1da6 0x172c237808704e2)) (q (w 0x146c57c83590ba2 0x241c23584590126 0x368c4e6803d090a 0x85467d40879b86) (w 0x14fc043888103d2 0x149c28d8af906d2 0x116423589070126 0x370c2428da3139a)))))) (q (q (q (q (q (w 0x2f840f44087807a 0x24e0fb88810722 0x496242803d08d6 0x79c0f580591a4d) (w 0x154606e843083cf 0x15be0f48b511a4d 0x149426e839106c5 0x14f429f89cd1102)) (q (w 0x17ac435457595ee 0x288415e81568c0f 0x332446b856f0026 0x11bc24580870b72) (w 0x248c0b2803d090a 0x27341b183411102 0x2d41e589428c23 0x1dcc41c86390fbe))) (q (q (w 0x17ac1e588388c3b 0x104c00d8b928c5b 0x227c59484b90356 0x1e8c36d86dd06ee) (w 0x218c42d848f0a92 0x1e8440888491072 0x18442b0862d0bd6 0x594034858d0c0e)) (q (w 0xe441a589230eb6 0x166c4e6888115f2 0x12142358447037e 0xf404381250aea) (w 0x273433d8af8824b 0x21c2c781248aeb 0x1fd417887fc824b 0x18462f588390ea2)))) (q (q (q (w 0x20e43a880eb0fe9 0x28841b785eb0c22 0x184601e846f088e 0x1fd43ef80b506a9) (w 0x18442f588390ee6 0xd5622381bf03be 0xd2c39680a90825 0xdbc3b983b102a6)) (q (w 0x24cc4a4842f0df2 0x18d431b863b12da 0x216c3ef818b0416 0x2542f588390ea2) (w 0x1634303862d06aa 0x111c237858f0b22 0x21c01e84850916 0x2d1a1aac125037e))) (q (q (w 0x18460c283490d1a 0x15f4317c9071481 0x22ac04381850c22 0x49401e83550a36) (w 0x2262092c3551b46 0x13745bd435589be 0x14f457b853f0a4a 0x1b4a319c9cd1aa6)) (q (w 0x303c3c28635847a 0x22406b8e371996 0x164460c805900c2 0x8a457c858f06b2) (w 0x241c0c285270a36 0x2484245846f08d6 0x49414b8355090a 0x21c31989cd1b46))))) (q (q (q (q (w 0x172c2424089807a 0xf429b85b901af 0xe441cf84848c6f 0xd8c3828b77146a) (w 0x163431b81850d1a 0xf44e686330112 0xed2044c125010e 0x81c028803b0082)) (q (w 0xda42dc8d870b96 0x122c4e68af9120e 0x1634242846f08d6 0x1644564403b82f6) (w 0x224092822b0076 0xee01e80870b1a 0x306403085eb0c39 0xd642c785911592))) (q (q (w 0x273457c89070696 0x11bc23581250076 0x5ec04484850c0e 0xee01e80870b1a) (w 0x148c020c6e70a09 0xf404381250076 0x1462f58e5c8077 0x1fd407582f10925)) (q (w 0x361c2b087bd0fbe 0x1d4427185b90b22 0x1442f5883902b2 0x119c24581250076) (w 0x1634303846f08d6 0x224242803d010e 0x253c46380948077 0x18f445a86f90ee6)))) (q (q (q (w 0x1f7c42d842f0d3e 0xdbc2f588390ea2 0x16e42c8858f09d2 0x5d40bc857f045e) (w 0x1634303862d0076 0x11bc2238125010e 0xee044803d090a 0xb8c303843b0fe9)) (q (w 0x1cb43ef80a90b1a 0x99413682bb0566 0xa5c2238125010e 0x17ac3a888390076) (w 0x22401e848508de 0x2543288a1880a3 0xdbc2098a210d26 0x181c23b885b0c5a))) (q (q (w 0x1634054834b06ae 0x1f7c396815706da 0x397415b82bd0376 0x17ac41c815900a2) (w 0x119c223848b010e 0x224242846f08d6 0x14601d8297007a 0x1dca103c58d0c0d)) (q (w 0x54c075823d12e2 0x1f7c15f86070fea 0xf42c8858d1592 0x1d440b98179052e) (w 0xec02885eb1072 0xf4242848b08de 0xee0448125010e 0xec028c9d30079))))))) (q (q (q (q (q (q (w 0x21e04b83f88077 0x22626f83550b71 0x34f2092c4231b85 0x5d40b68c511112) (w 0x50c03084410452 0xedc4d781571a62 0xdac29c8527066e 0x108c1b38ad7024a)) (q (w 0x109401e84590912 0x17a4433422b8076 0x9c418687c08567 0x5d4003809918e6) (w 0xf404a822900c6 0xade2f48d428133 0x1de08280770881 0x17c15b830f02e2))) (q (q (w 0x2a6c1598099044e 0x108c22c84250456 0xcdc19f83b7135e 0xdbc1b38ad70a16) (w 0x14e429383a3070a 0xec092803d06d6 0x4162d785d68133 0x4941d8809914e1)) (q (w 0x26601d803d06ce 0xedc095814302ad 0xfc42eb848915fa 0xd241f48c53128a) (w 0x2646d1803b06fa 0x2802115c32f007a 0x196c0b880950056 0x2fdc50b82710626)))) (q (q (q (w 0x122457e812b02ae 0x2aec28583e90566 0xf41f885d705d6 0x88c04a412b81ba) (w 0xebc20f812a857b 0xfa42938c530456 0x368c4a283491576 0xdbc01e80990076)) (q (w 0xe0c1c2837d065e 0x11644988a9c8257 0xcbc1be812b1b86 0x2e5a095c03d0076) (w 0x116420f822b8b1a 0xc4e095803d0076 0x5bc0b68171056d 0x248c4e688b3183e))) (q (q (w 0xf4095831308b2 0xc4e2f486768257 0x261c1d7c5e90e61 0x15c5b4897315fa) (w 0x241c01d841500b2 0x368c04c803d139a 0x2b6c1e5864e8877 0x165c11888710fc6)) (q (w 0x50c0a280850b26 0x108439889870eee 0x17a420a83e907e6 0x55462d853c828b) (w 0xd2421485250752 0x10ec1898145120e 0x248c095847f0076 0xed41d8834b06c6))))) (q (q (q (q (w 0xf44e689070912 0xd220a2cda30132 0x107c4e683631cca 0xec04c8da3028a) (w 0x17ac0ac4145807a 0x163c5e3803a82b3 0x15220a2c1451b86 0x7401f43a9946e)) (q (w 0xe740e281cf013e 0x13ec6018c05085e 0x2964594869d09ea 0xfe1e586db0dba) (w 0x370a04fcee316f1 0xdfc5f58159083e 0xcbc04c803b007a 0xa46f241c5828a))) (q (q (w 0x30b41a580311866 0x71404f439d882a 0x26401e8dc310a6 0x17a40a2832f0256) (w 0x2643718700813f 0x27c01d8a9d007a 0xea21f9c145065e 0x1e842dd8095007e)) (q (w 0xfe1e588631022 0x1fd42b0830d0ba9 0x22d44f888850a92 0x28c60186930d16) (w 0xfc1ce877302ae 0x218c30383cb091e 0xfcc41c885b0e5a 0x2a742c183a10d12)))) (q (q (q (w 0x105401e86e3038a 0xcbc1b7812b0132 0xec21385eb028a 0xfe2f58c89013e) (w 0x54404fc5e90ea9 0xe7607580f512e6 0xf42eb8597014d 0xf2c1ce8c32814f)) (q (w 0xea62a080a704e2 0xea41f9c59305ad 0x12c1db83fd0696 0x11fc006804d008e) (w 0xfbc20f81c50722 0x10541a3834307e2 0x5141b7812b0076 0x2da401e412b807e))) (q (q (w 0x296c15b41c59b86 0x14e426b81c5044a 0x2bf437183a10a7a 0xf46e184291b46) (w 0x51419780990076 0x1d4201dc12b007e 0x17ac41c40998bd6 0x5162f587728257)) (q (w 0xee01f858f0075 0x2be201fc5eb0e59 0x1a7423c41c586d2 0x203c54e82b28753) (w 0x1ffc54e847c8877 0x1bc16b44938076 0x217c4058a9c80df 0x5418944e38bd2)))))) (q (q (q (q (q (w 0x32fa189c00b0022 0x1f8a274c55f0936 0x148e2f487310152 0x17a43f18adb0509) (w 0x148c20886930ca2 0x164c2ca84e3069a 0xfc420a84e90462 0x2fac249842107d2)) (q (w 0xf41a383430676 0x1c1b0461d883e 0x14fc0d880a70986 0xadc27181bf09ae) (w 0x149c1838b9d09f2 0x9c45d285d70a16 0x25b421a80dd073a 0x1054347868b14b2))) (q (q (w 0xdcc1fe83f1067e 0xf2c24e843b0926 0x342c23f861d00de 0xfa41a3833b17d6) (w 0xf401d83ef0686 0x165c29140a7883e 0x228c27184211806 0x1bc20a8493014e)) (q (w 0x2fac685847f0c3a 0xec1f783e90676 0xd0c1a3841f007a 0x9c622c8bc4814f) (w 0x25b45d28447085d 0x2e741e5868b0a16 0x9c423f83731146 0x11f420a803d09c6)))) (q (q (q (w 0xada1a3c2b30076 0xd860be817702f6 0x1f8a1cec46b1791 0x194414383f18bd2) (w 0x2b6c2918c030d26 0x130c23f85970302 0x12741b5836704e2 0x2fac1a3834915fa)) (q (w 0xf41898361073a 0x1bc05384150076 0x200c68d8e52868f 0x2a7421d800b0b1e) (w 0xd1c03784150926 0x10bc4b788a28927 0x111c1b983cb1086 0x24c442388330d1a))) (q (q (w 0x9c424984ab1046 0x29c20a803b007a 0x1c02037c34700de 0xd1c01e806f08d6) (w 0x12a42db862e80df 0x1bc28d88db1156 0x1be1a38423007a 0x29c01e84af1db1)) (q (w 0x150449083610626 0x217a138c36b00de 0x353415b43478bd2 0x2484138834709ae) (w 0x1bc2ec8a5b0a82 0x138a138c539007a 0x11f420a890b0b26 0x24841b083f10076))))) (q (q (q (q (w 0x2bf4398806f0a82 0x1504490831306c2 0x9c4292859500de 0x17a404a806f007a) (w 0x138e33683168927 0xd3456d840b0d26 0xf0c2c983470b2a 0x29442eb84e905d6)) (q (w 0x26bc11382b70af6 0x149457e83490926 0x29c20a82710a4e 0xc4c01d847d007a) (w 0x1bc2a0892106c2 0x17640fe8d9684e3 0x354c4b48b8f09ae 0x2ee476c851b11b6))) (q (q (w 0xc4c01e80a704e2 0x1bc2a0892106c2 0x9c62c9806e814f 0x162c3498bbb0a3d) (w 0xfc456d85230822 0x1324249c47f0b2a 0x9c43658347069a 0xdac23f843b06e6)) (q (w 0x116423584251772 0xd840538447120e 0x1504490847d0626 0x105401d803d00de) (w 0x29e2f5885a80df 0x9c6037858f1b85 0x9c40538b11040d 0x1bc6e1841506e6)))) (q (q (q (w 0x10ee2d785d284e3 0x4940ac846b0742 0x1bc01e8dc3083e 0x107c0ac846b0456) (w 0x9c409581251b86 0x20a2115c03d00de 0x10ea138c03b0bd6 0x11ac2f588630a42)) (q (w 0x4946e1841f02b2 0x1bc138822b007a 0x291a092c48500df 0xa1c20c823f031e) (w 0x182c328808f050a 0x11dc20983750d26 0x181c14e80a90c5a 0x163c2c687df014e))) (q (q (w 0x20443d08dc30b22 0x116409584471092 0xfc1de846f0132 0xf409289071b92) (w 0xfe2f5884b1026 0xd2c1a684d9014d 0x241c6e1806f007e 0x212c409803d024a)) (q (w 0x18b4103403f8bd6 0x342430a896d0862 0x370c01f81451c86 0x116409585eb088e) (w 0xfe01e812508de 0x23e2378151090d 0x121204cc6850759 0x365a053c5ad0992)))))))) (q (q (q (q (q (w 0xb942dc81b704ca 0x174426e8df905ce 0x241a095c527120e 0x138c35a4145830a) (w 0x99c28f848d0966 0xadc2bd85d505d6 0x138430080951922 0xfc456d8523098a)) (q (w 0xd1c1a685950a72 0xb5c242890714ea 0xd84189848b02a6 0xf2c490803d00de) (w 0x294404b4159807e 0x15e41fc84e900ea 0x288c326409788ce 0x33c41ff8adb050a))) (q (q (w 0x12bc36584930b2a 0x111c15983730856 0x13a4118806f090a 0xd1a103c3c30626) (w 0x12142e582070b26 0xb5c24581530a36 0x248401e815900de 0xd1a103c03f0796)) (q (w 0x81c1a5834d1362 0xb5c04780970692 0xd84189848b02a6 0xf0c1e5892100de) (w 0xfc0ac851b0a4a 0x274c23f4097807a 0x2eca0acc06f007a 0xa1c0d582ff030e)))) (q (q (q (w 0x19b43288a8f062e 0x6fc27b86c30d7a 0x1402d8a0105c6 0xd94094825b04ca) (w 0x2a44e581b71ce6 0x1744247834d053a 0x1f542dc850b0a4e 0x1e4439188310e8e)) (q (w 0x6146fc8837106a 0x241c22c84dd0c36 0x122c0538153090a 0x23c2cd85330076) (w 0x24842a0803d00de 0x25c0ac858f0b22 0x11644194187807e 0x25c01e81871262))) (q (q (w 0xcbc75d8802830f 0x25c1e1803d030e 0x149428d8d0a812f 0x6ae29c803e830f) (w 0xdcc2478a53085d 0x2c40788031ca6 0x1214223890708b2 0x146c28584ab09ba)) (q (w 0x8ae34e8a24840f 0xdcc24784f50d82 0x8ae1b9822a856f 0xc5c15f8c351339) (w 0x122c29f8153036e 0x172c2dc8591052e 0x1b0427c81bf090a 0xdcc15b822b0cd6))))) (w 0x163c103850b011e 0x1bc01f80971242 0x22b807a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139531660124684344),(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(23,120960775872665),(24,126458401448070),(29,1695873),(30,2064513),(31,16107184207),(32,136905037275306),(34,96768768655499),(39,68915929865478614002499726),(40,14698610817),(55,1777793),(59,8117553784115227156620),(61,8855279415932480438384),(64,69520134529876093897367686),(67,4949452702198146668784348896100498),(68,1121530463808848041),(70,13651113095330943262770),(71,139102717730973),(73,8634058125027982057643),(74,1425454),(75,87419832131663),(76,235850546364486),(77,116560246309013),(79,136349911883804),(82,9187325328253854843050),(83,1139547611366039768),(85,117570471175457090184601610),(93,76171477306278366437531848),(102,8043712748132119044242),(107,139104664527064),(114,175934276632636),(116,596757829582484920746135535792),(118,16616688732437931716369072554770653190),(120,108211921663782136048042022),(123,122407096840672632358789126),(130,1139547609688121532),(132,707150362641645626),(144,981886983952621703),(146,1802369),(148,8560262138233877758119),(149,344407132494863232558689893329999429591194),(152,66801121378429599340478610),(155,265743166421049366),(156,157232243359766),(157,19193389082),(158,19193389078),(159,65892212823396703455666198),(162,76473745654671270527869122),(172,16644055130),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(184,873797843311214726),(191,107214464712872),(194,136905372827849),(195,76473450488742895968469198),(200,10846928735012546469894),(208,819750800968704134),(209,1035923583082487942),(210,1035927981128999046),(213,129757942390863),(217,833262149740863630),(224,1121522215793639576),(225,129207784546474),(226,8634125685069908115657),(227,13356005721448724906026),(232,247606446115881703097323814922),(236,76472970648196653763477643),(237,75264303267662586780909762),(242,76473450479738993033724076),(243,1053956124741828779),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(250,579416089308092343225110610058),(255,8670987648569691218088),(258,138554573168781),(259,42041886283448010134102605444835590223),(264,91280651690958681255829546),(269,9335169527061702738093),(277,75264376743844870886219855),(278,7505387898412236316570225952514146),(281,11585118260682304167978),(284,4722636731285699272730),(285,76473450479738995181469900),(288,138555110064257),(289,11289668611578937106450),(290,175930450829353),(294,9298140883638609731611),(297,1094478076094660755),(298,1089973376620331187),(299,1089971177462849682),(300,1089973376486105234),(304,1819518574713471015),(305,126034796609696959604080660),(309,1103514961828012178),(312,16107184206),(314,134706416558269),(315,1053963823470985419),(325,846779546699489450),(336,32342160285471893807669274),(337,1441222253462593561),(342,480377259277109102104450097290),(343,614054529363309102598229131288),(345,136355146375274),(347,534824857573576861057542668367),(348,995415378242396298),(350,93469629595694),(352,8634058074443668545626),(353,9150404802562128052254),(359,7505387856700126030729720984199195),(362,4612231017210392805405),(363,136355683246194),(379,136355549028477),(380,960671695881713977011655163933),(393,16644595841),(401,8590188566),(410,1769969634775760962),(419,136354877939814),(426,136905372410025),(431,69520835587210740887568519),(432,16644874369),(433,1035941727306318018),(434,8560325196876609036422),(444,2842752),(445,12175328519691929477130),(448,1085496717511073962),(453,1024059),(454,981897982156300426),(455,1053955576194228362),(456,1053962173263995018),(457,576517380843626538),(462,1139547061408899277),(465,13624508557),(468,15827788350986566361114),(470,183623744045126),(471,136349643448344),(473,113812742193227),(477,8412701696994047139994),(480,74962293182703810289180872),(486,851278747542053002),(491,113262180835386),(492,133055135768722),(493,1089990970819895442),(494,133055538421906),(497,921139219441970303187357696050),(504,136351656714294),(505,136354945048690),(509,1085496717645291693),(510,1745056),(512,70729798237272470224715911),(513,1089991520239968395),(514,131955221250102),(515,9298140864396686942298),(517,188022394601542),(518,188022394601494),(519,1441220608355950647),(520,188022394503190),(521,188021991850006),(535,1558296054712647754),(536,1558296054712647706),(537,1558296054712582170),(538,1558295504352788506),(542,3383424),(553,8855491084563197567006),(558,10552672637127211860092),(559,9298240006267967611082),(561,1139544862318362829),(568,9335079443521531822237),(569,1139543212715376813),(571,4243165518151660650518),(572,12765628834750780792858),(573,12765628834200420605963),(574,136353267327054),(575,136354072633434),(576,70374046031894),(584,194620672491619),(586,1121521664561250461),(587,601710194387062244390360170690),(588,614092012594657278601729589426),(589,1859767),(590,16242262243),(600,1441288232415461504),(603,6973693518111768363158),(612,1139545412074275037),(614,70371898638374),(615,36271648864092855810228258),(616,891425031574052344718489354278),(626,1117024664621465800),(627,1117024664621465768),(628,74962403921718345498902706),(629,1117020816129196200),(630,1117024664621220008),(632,8458081755156015649691427482067026),(640,70375656841263),(651,2515288693821595256373964144181282),(652,136351925583930),(657,1116992773347614743),(660,1139531665762648237),(661,1135039063399416012),(662,1080994218401956012),(663,1135037413930541228),(664,1135039063399170220),(669,16175112368),(674,1540279456575709215),(680,1558330689396105298),(684,15235178663),(691,549957784193497929607120731413282958934050),(692,76473708761182573486997692),(693,94906506713487256108621874),(694,1048636),(695,1053956123936522411),(697,36272091640008665385680948),(698,626468390562272579185196785868),(699,1139547611231781052),(704,76473598022154291630325941),(705,1139547610224804000),(706,87421443293326),(707,1117027414004367540),(708,1135041812513849524),(743,76170997623352613229904026),(750,1134993977985441822),(751,3539072),(758,14351864145614343323654),(759,120410415939723),(760,14499438098204019736582),(761,14647012050793696149510),(762,14315123789751604543522),(763,14942159955973048975366),(764,1135020366264647741),(765,15089887040847405711394),(766,1360145915297783846),(767,3449143),(769,614087779435331782344005902365),(770,3547451),(772,73450656103665879947215002),(773,3547417),(775,9150666052577034363022),(776,616566986052672832369434681538),(777,3383583),(780,463914197294768154),(781,76473487400253688167121097),(783,14499591230488700059682),(784,14794739135668052885538),(785,1058448728514674830),(786,3187043),(787,576524531696156754),(788,990912325216264334),(792,1824012830304206914),(793,9335174030110030946480),(794,517946396499173407),(796,8855274911783164182555),(798,3547439),(799,3186995),(800,1080947481573720153),(801,28790153247),(802,711649014735487006),(803,1085496717980688557),(804,1049409090042626104),(805,7158178969948368552070),(808,3547447),(809,991287),(810,9298140916629865332891),(811,481918149437308975),(815,7708172398800220013494626989596701),(816,1035908187906162790),(820,8855473083357954695207),(822,3547457),(823,1089951383434608754),(824,1026919683100868776),(825,1080944184179867760),(826,702641815480746012),(827,1116972981198831736),(828,1048632),(833,576510785384693830),(834,3514703),(835,190767348006934),(838,136905372827879),(840,13208413754460270772294),(842,3383643),(843,129206509101195),(846,3514715),(848,175930249535544),(849,1058466323049701515),(850,70372502528022),(851,576511335945879578),(853,8634058098081557733406),(854,1089991519904153746),(855,70372770963478),(856,14020088508102268911645),(860,1024029),(861,563016481593032760),(863,2974043),(867,1360143716006092842),(869,15705358563),(871,1288061931101593622),(872,3481969),(873,30790016974879),(874,576527276448301081),(875,563016481458978920),(876,3449203),(881,1026942225639629000),(883,2040035),(886,3440768),(887,136355885326525),(888,6715330999843625746571),(889,157233854013466),(892,1288079524898267165),(893,3408000),(894,3506304),(895,579421832480597858395194908824),(897,175929444196377),(898,16242229475),(899,3473536),(900,4722911482201734832153),(901,4722884453457749278799),(902,1139544312226742453),(906,684627416971264024),(907,576493191252230170),(941,128108541304966),(942,9335151511563211866289),(957,9335169527061300076717),(958,134706416476306),(960,819735405792378934),(962,837749804301860922),(964,14942407690241203339330),(965,1310813),(967,927821796849270862),(969,981864992377716826),(971,1441222253462618141),(973,70370824765462),(975,4722848418613416312911),(979,252231819058208793),(981,1139547609687875765),(983,1135006073687965820),(984,4722780864068108902429),(985,576493741612023834),(986,1117027414004408500),(987,824246703410585742),(988,72846340947973834312057026),(989,12765561280206010277917),(990,8929070911221921120426),(991,58639839069354977142194310),(993,4722884455657577693222),(994,544999334170386520),(996,576529479565672540),(997,1288149350664855583),(1015,563016481593065532),(1027,28455182449),(1083,196819561537603),(1084,196819561537571),(1085,2941249),(1086,21542199322),(1087,4722884455657577725994),(1088,13892935819),(1089,846779546565034131),(1091,22951780374),(1092,1053958323832209555),(1093,3449209),(1094,3088705),(1095,925756),(1096,4722884429816101527578),(1097,7158178974346951868550),(1098,76171477310785256679997496),(1099,11806627861685533605918),(1102,576527280542253112),(1103,3481959),(1104,4722929496602325114972),(1106,10552519480646496935958),(1107,70372771094570),(1108,6715331001493094449206),(1109,15839617219),(1110,576510784042164246),(1111,70374851338269),(1112,113813010735243),(1114,3547423),(1115,1360189902138351663),(1116,113812742398087),(1117,1094478076094898346),(1118,720663362090983566),(1119,1504261105521385542),(1120,1504261106326790223),(1121,1080949679992578107),(1122,13892698183),(1123,166033168457775),(1124,932333094467477639),(1125,157236270161951),(1126,166033436925999),(1127,11142887365099633491998),(1128,8965991420966902775942),(1129,1441222257891827768),(1130,235851150311446),(1131,139104596893867),(1132,2629947),(1133,139104396075240),(1134,7490080713748104462364),(1135,1139543212648317130),(1136,100066162573335),(1137,13490192537),(1138,932341340871843994),(1139,6715330993791345016878),(1140,76168193357941247314985006),(1141,3481935),(1142,1121530463204606105),(1143,9187564042676088807631),(1144,576529479565672508),(1148,2580767),(1149,4612208486017445126173),(1150,1089970077414260850),(1151,1134987379708313724),(1153,396360202884530198),(1154,1139536063070732441),(1155,1139536064882999490),(1156,1139531116141191322),(1158,837756402579759239),(1159,8412526042313250930856),(1160,16980336800),(1161,3481903),(1162,1950109220213071898),(1166,878304192523108507),(1167,788217906391597191),(1168,136905371951218),(1169,13893189767),(1170,14765744323),(1171,3383607),(1173,2629943),(1174,788217906391621767),(1175,199018786103370),(1176,16980418780),(1177,3449175),(1178,2810143),(1179,396355253806817306),(1180,3383639),(1181,3088727),(1183,932332544376094859),(1184,1062949579429371958),(1186,9335079443522806939842),(1187,3416445),(1188,3514655),(1189,7637740263871517638790),(1190,932341340804694166),(1192,1747451636638908482),(1194,788217906391629963),(1195,720663361889706131),(1196,1026941126060867778),(1197,846779546229497995),(1198,986391133402873998),(1199,842260551895662682),(1200,1058448728581857446),(1201,842269348257251467),(1202,1058442130840871051),(1203,1035927981128999055),(1205,569514684466392652439331520646),(1206,3416411),(1207,2842967),(1209,136350046101534),(1210,8597218666330316988586),(1211,10552375365460568563734),(1212,9335174030106943537182),(1213,2454431560583041301546289728946210),(1214,32342160285473544350515222),(1215,932353986195079302),(1216,126457260597382),(1217,70372703854621),(1218,8633923006042299809964),(1220,1135040157474242621),(1221,157234122448925),(1222,86871620378763),(1223,130870942790162727582318623),(1224,1040432130981970062),(1225,1035947768780996691),(1226,1089997568291422291),(1227,138548934582331),(1228,9298248946939184652395),(1229,8928940288138948984946),(1230,1035930179346415677),(1231,1089973374874959933),(1232,8892118868581959327883),(1233,3121280),(1234,8633787858466026315806),(1235,8929278060856559296542),(1236,8486340030308973068315),(1237,873795096478441611),(1238,846779546565255338),(1241,3383659),(1242,770185909051547674),(1243,127007485706375),(1244,4722848400468722704410),(1245,68725584125983),(1246,576491542320398358),(1247,19193389081),(1248,1548416),(1249,3383667),(1250,1116989472665108589),(1251,623996742093032377855052742828),(1252,716158662750707862),(1253,101716705263788),(1254,1695939),(1255,563013731270230072),(1256,8486484158686758821927),(1257,16980336856),(1258,75264561522083467676434626),(1259,1135037413930401964),(1260,623996742093032377854448730280),(1261,113809588076679),(1262,102816753819802),(1263,76171182131326297667141807),(1264,576493741612089370),(1265,1058466323519627465),(1266,8633918497494601515146),(1267,9298275992726473170974),(1268,16617195854582279338946088751977283590),(1269,7158129430352400441490),(1270,2170465435547780508135207559380998),(1271,175930451402781),(1272,3416435),(1273,990912328102273183),(1274,828762947891413043),(1275,8670811988390866698375),(1276,113810661818503),(1277,13651153631026661253170),(1278,596757829582484920745732735145),(1279,68723436568618),(1280,8633913992245169733770),(1281,986391134678106271),(1282,21475860539),(1283,12655042961845294399513),(1284,563016481593057309),(1285,932341341542793351),(1286,8486322025257252348046),(1287,136349642858551),(1288,316950433453550337362281832470),(1289,1040445325121413255),(1290,131953609793590),(1291,990912328639144095),(1293,14020088512500852293692),(1294,1117005969499996217),(1295,927821796849270897),(1296,113813010899103),(1299,129207784136843),(1300,129207314800782),(1301,129207784038539),(1302,71333560152741101678542877),(1303,576523980396781594),(1304,175930451370039),(1305,113643749955255696299327544),(1306,1139543212648317098),(1307,139104060407925),(1308,1058448728581857422),(1310,846779545692659851),(1311,20268302378),(1312,1139544862318485724),(1313,932356184345927835),(1314,136352528539703),(1315,247615514018881117781284241414),(1316,8634062628074900676755),(1317,5132063721132004355723840632217738),(1318,30226503171629349320540166),(1319,1558308699096301594),(1320,139102986346675),(1322,139100838338653),(1323,990912328639144083),(1324,3481963),(1325,139104060407989),(1326,7158183480145401471146),(1327,103915594293390),(1328,1139531663749259406),(1329,96218677321870),(1330,9335137963375833579550),(1331,8633913992245169840270),(1332,11585073225236054728730),(1333,309519165997517728723721584674),(1334,3416427),(1335,284758853980834193189330411567),(1336,9335137988668561154249),(1337,20268277807),(1338,132506990731465),(1339,1044962122311188519),(1340,1080977170065604742),(1341,14698438810),(1342,238056952037432),(1343,842270998598467723),(1344,1117013668095656095),(1345,1058466323049865370),(1346,1040455772025438313),(1347,7158183480145401471149),(1348,132503030800430),(1349,1292583126337929242),(1350,1745107),(1351,3449191),(1353,284758551638698843234070315087),(1354,133056679338189),(1355,131953543487656),(1356,9150670557827942875336),(1357,14765252765),(1358,1121521666105114818),(1359,8412710712440109154446),(1360,120410617782426),(1361,1026942225773822146),(1362,13872528070710124806169),(1363,113643749973274493660364825),(1364,1914089222441615402),(1365,932356186829086879),(1366,131955221053470),(1367,157235464626201),(1368,4746566678630266878120133080531023),(1371,810742502202261534),(1372,1094477526070542490),(1373,139104060383445),(1374,990912329109119178),(1380,76473487157030168680571050),(1381,9335169527061367193780),(1384,37783396497499936803749944),(1385,16617236436732647192282259395556032518),(1386,102815008759955),(1387,129207314800838),(1388,139104597270716),(1389,136351656902713),(1391,157232243359769),(1394,126458535731405),(1396,76473708761179824573751496),(1398,175930249510941),(1399,986391685037965471),(1401,8670992143371883397274),(1402,13356005721448725102666),(1404,1053962173465329862),(1405,1135039612953886924),(1406,1026940025743884441),(1408,104576031414278396255133725),(1409,9298244509318241878237),(1410,9335151511563212128460),(1412,134702725243050),(1414,13892804747),(1415,1139539913509298381),(1417,9335147007963584700620),(1421,1058448728716075162),(1427,15089999657227509891106),(1428,3514711),(1429,626472622208501129054197973186),(1430,2028448958170856148560897942634506),(1431,14496817305),(1432,104576695564619044209549341),(1433,1769565),(1438,842260551761551502),(1440,1802329),(1441,15906570445),(1444,71032878431570647573921986),(1445,72844938756707060769087634),(1446,1396146674501828639),(1447,114852675792881974466011165),(1449,972878685253345430),(1451,5132066196407620016681475903127746),(1452,576527279736946744),(1453,1310809),(1455,139104597278893),(1456,981886983818403975),(1457,17780452892580513592883336991614500898),(1458,1139531665762771132),(1459,2535600816102142132265419658395682),(1462,1135039612953878729),(1463,626472924218563573681246240962),(1464,238052857839672),(1467,1035941727373426827),(1468,70730646931628245026169032),(1470,76171182131347190535807180),(1471,1612345848116297807),(1472,129207784521837),(1474,1139544860908806301),(1475,130306826453197),(1476,819751896520187958),(1478,986391685037899935),(1479,1139543212648267957),(1480,175930250043445),(1482,73148646149313139567640714),(1483,1089992070801293514),(1484,139104060399804),(1485,2974039),(1487,9335169527061367455956),(1488,103366642786331),(1489,1062978719844114637),(1490,9335169527061367455961),(1492,132506990485703),(1493,183623744045063),(1495,130305953980587),(1496,1085496717980950733),(1498,19193585695),(1499,8929066404872709161106),(1500,1139543212648243401),(1502,1090001416717295821),(1503,1657454963591094376),(1506,73148646153823889913397452),(1507,126458401513674),(1508,9335169527061703000269),(1509,139104597270589),(1511,1058466323519676623),(1512,1026942224498704541),(1513,8670987639222433071242),(1514,69521204522110359302250644),(1516,8670987648569691291822),(1517,129207784562827),(1519,93696068076206599713513494),(1522,1094495119531794579),(1524,623997044324487280414646960322),(1525,76473450479740094625972418),(1526,1058448729185902765),(1527,1288079525166899231),(1528,1135039612953886923),(1529,1094477525197996179),(1530,1666430276136091730),(1532,13892640843),(1535,626472622208523650349258932396),(1536,113812943519879),(1537,1540294300586934294),(1538,1540294300586934342),(1540,60487216347533177735584826015986638892),(1541,986403780672577695),(1542,102816485294234),(1543,819754099772031030),(1544,1139540462862295197),(1545,1058449279075868826),(1547,119861331779730),(1548,8486322025257252274310),(1549,896312544523829383),(1551,120960977551507),(1552,71032804599555056316268682),(1553,8633913992795529773222),(1555,87421711761550),(1556,102815008792718),(1557,120411087610010),(1558,113812742463647),(1559,542281213413427157804422217866),(1560,6715407537944660877366),(1562,102816753819818),(1563,932341341341606023),(1564,6899902026121131114550),(1565,8670987648019868237962),(1566,8486434619096563007647),(1567,128106997825735),(1568,544997684231733273),(1572,1040428282691272873),(1573,103366643761299),(1574,29058523178),(1575,157236269932573),(1582,7158183480144327598234),(1584,1135011021960085660),(1585,1135011021960126620),(1587,873796744135131270),(1588,101716571013289),(1590,8929066404873044705419),(1591,7158124910807975280774),(1592,113812541137055),(1595,2089335797133173826439968242941962),(1597,544759813427198308464242081834),(1598,13651113095329869160503),(1599,129206173646957),(1600,1878064824006098994),(1601,11437499272096421175334),(1602,6862977020473640075402),(1603,129757943210096),(1605,136355549659256),(1607,986404327542382734),(1608,139104395583661),(1609,1139539913509036205),(1613,100065759912075),(1614,9298244509316563935374),(1615,16711409817),(1616,788217356300238983),(1617,127007485845639),(1618,842269349196808334),(1619,131955221282874),(1620,9335137998015349260457),(1621,8634062630277010899082),(1623,9335151511563211866284),(1624,927841585709244470),(1625,1139513522210095274),(1627,71032730812578761746538634),(1628,752189109372567687),(1629,71031291772860937777823879),(1630,1058470170803527855),(1632,131956026753114),(1634,1135028616763613340),(1636,1139542662825058485),(1638,7464236253309627766300575099322402),(1639,1085497268139139241),(1640,1657391190910009447),(1641,1139547610761617589),(1642,8633918501343362138284),(1645,136905372336297),(1646,21475827767),(1647,1135026967361953948),(1649,990912328639144093),(1650,132506721837225),(1651,1139544862318485692),(1652,8633913996085943459883),(1653,1080994218401956011),(1654,1116994972370542650),(1655,129206509232267),(1656,1116992773347287094),(1657,9150269687976908865625),(1658,132503836164269),(1659,891813343278653575),(1660,128104850071694),(1661,8634058125027780444298),(1663,6899911046515867771027),(1664,52896666536813259746492494),(1665,58639839069350577686372486),(1666,14698152093),(1667,716156463526002742),(1668,157235464626202),(1669,8634067138824709456076),(1670,576504187979350047),(1671,8707921672962785788108),(1672,128657693171867),(1674,13208386729564038815782),(1675,8892384588107202551974),(1676,130305752514731),(1680,824246703410618515),(1681,579425459663898580501503492230),(1682,4746653365566657063391271668760710),(1685,136353267253361),(1686,824246703410593945),(1687,2028374673607142817089751238328326),(1688,113812943659143),(1689,58639654547857848767987850),(1690,4243161012902765838362),(1691,932341339932188702),(1692,113811198763143),(1693,9298240006267967209642),(1696,6789226075725204021383),(1697,1116991675178483832),(1698,824246153319178382),(1699,13355924648408021327914),(1700,129207314800775),(1702,139104395698349),(1703,8043492070650799120522),(1704,103366643605651),(1705,139104396075184),(1706,1666395641519816795),(1709,76171477310752275358351477),(1710,133057014775922),(1711,1062978719843836079),(1712,124806650757288),(1713,8412557571359201657000),(1714,1026919682631073959),(1715,9298249016208954138736),(1716,8929206002164486258781),(1718,1135007722015465502),(1719,66800641758581733673123996),(1720,113643749955257346237980728),(1721,113811198918791),(1722,12618117945200270843926),(1724,846779546565165203),(1725,1878064824006230066),(1726,626472622208523650349258932401),(1727,9298240006267967250602),(1729,1035941174596657182),(1731,75264561540098963818348705),(1732,11437499272096421175318),(1733,1139513522210095258),(1734,14496817309),(1735,824246153117777944),(1736,810742502202212376),(1737,1053941280395296874),(1738,846779546028318867),(1739,1026919682631098536),(1740,927840490828922958),(1741,8486430115490425069607),(1742,238051448545327),(1743,981870484633411611),(1745,1974501),(1746,8486484121854260568154),(1747,70729023428980979902242951),(1748,711654509138894875),(1750,837756402310529047),(1751,100065758928919),(1752,1035926881885814886),(1753,1630433370859986986),(1757,1441222253529718809),(1758,11437247068317056942099),(1760,11142887389289425362991),(1763,9187406391946964574286),(1764,13490184345),(1765,792729753027199111),(1766,25569501243),(1767,238050374803487),(1768,1058470171944280203),(1769,720663362091032723),(1770,1914089222441812010),(1771,932341891634380939),(1772,1058466873409659027),(1774,1914123857125269602),(1775,16979828889),(1776,238052656504888),(1779,1058466322848276639),(1780,1121521666239250592),(1781,1139543211708489904),(1783,1279143794234859546),(1784,3948017612972643049501),(1785,72846193301954303540723881),(1786,139104932307097),(1788,136905372541104),(1789,27649843225),(1790,13872496542763753201720),(1791,3948017612972643049498),(1792,4125806661722910743014263376384913609589063714),(1793,1360119526213394470),(1794,11142315362309506523183),(1797,13651108587333000847410),(1798,1139544861982818365),(1799,1139543212647915689),(1800,16107577391),(1801,1139547611097522349),(1803,5132048865549338369749982723555522),(1804,16979845277),(1805,1117027414004433076),(1806,9335169527060226343092),(1807,139104060145821),(1809,1116992773615460380),(1810,9298001285247925452954),(1811,932341891634348167),(1813,932341341543014539),(1815,76170997447705630625464474),(1816,932341341542989959),(1817,4612167953620597465117),(1818,122113314242282404788322333),(1819,564566551271195428713596698780),(1820,8929210522808490254475),(1822,23018790943),(1823,136905372827817),(1828,6863008500583537827867),(1829,132506654736553),(1831,6752197464743073595422),(1832,1612345298024783910),(1834,6973711525362110013470),(1835,8855491110951476633678),(1836,9150404814659709632569),(1837,1139540462795194525),(1838,1080962878159519856),(1839,9335137972723561955484),(1841,7158160953350030549130),(1843,1026919682966642856),(1844,1049464069583937707),(1845,9150639005135377129515),(1846,8855491099955487432747),(1848,138554572914812),(1849,981883686357368922),(1850,1080990361922953287),(1851,9298240005716868702286),(1853,71032730817082911062605962),(1854,4243161012901758885910),(1856,9298212957725321977899),(1858,1035937327380496551),(1859,7505115550093248009750285254524978),(1863,986388934446801043),(1865,111230326070596813047300186),(1869,126035128925842303265628252),(1870,233653402034223),(1871,76170813065823939258712152),(1873,8043618171438351753274),(1874,10552627601129059090546),(1875,86447494243346119558103164),(1876,13577366654731688960103),(1877,76171182140359338062487722),(1879,8486484144393913065499),(1880,8707921662516351344815),(1881,11585118260681968443421),(1882,10552519497145681133599),(1883,16980312277),(1884,1414224295265525810),(1886,1085468127255666827),(1887,594280737700078172957720911960),(1889,4868241350068433632791428345151600),(1890,6899798441129537486876),(1892,581900129672843494267743715462),(1893,1139531116342124698),(1894,626456299680560257235109888134),(1895,120410416210059),(1897,9150427321111833264248),(1898,203417369329699),(1899,175930451370025),(1901,11142887346400217391128),(1902,86444025931174699101544507),(1903,626472622208528154501192302766),(1904,74962293200719308108980422),(1906,1693423836756607001),(1907,1085468127255675049),(1908,76473450479738993235148974),(1911,109412029908202684592807978),(1913,87421711728782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c3478ddd0445 0xd3409483650826 0x1f540db82290152 0x172c2dc85910a7e) (w 0x142c01d84850692 0x25c10385250a4e 0x24842c78835091e 0x200c24581530e46)) (q (w 0xf4037803f0956 0xf40378eb70456 0x25b42a8812a8457 0x1402d868b1402) (w 0xd3409483650826 0x1f740db82290152 0x172c2dc85910a7e 0x3adc2428349088e))) (q (q (w 0x216424581530e56 0xec115880f106e 0x146c29285270956 0x25c490858f040e) (w 0x274c01e806f007e 0x203a103c03d00de 0x81c0d5422b9156 0x8ec558880a8357)) (q (w 0x116423589071006 0x131401d85d3088e 0x134c38284dd0952 0x81c0d585ad0a82) (w 0xf401f80971242 0x14e42628a928357 0xfc24784f50a16 0xdcc217869b14b2)))) (q (q (q (w 0xd2c53b4207812e 0x2b6c2918413050e 0xd1c26a859707e2 0x1a643288933040e) (w 0x12741b9842f0d3e 0x111c483861b0566 0x122c0a980970076 0x1bc01f83610626)) (q (w 0x6ac23f8541007a 0x562103c06f090a 0x5660d582070856 0x11fa103c1ab07e6) (w 0xf4223845912fa 0xd3424281ab012e 0x122c0a985950a46 0xd1c0ac82d700de))) (q (q (w 0xafe0d582b3040e 0x2ca420985950a45 0x12341a684b30d66 0x116423584c50476) (w 0xd1c15f848511b6 0xec0ac82d7040e 0x6ac2458153012e 0x25e01e806f007e)) (q (w 0x27a0acc4591c2d 0x313c05183af02aa 0x2dfc1a341ab827a 0x8ec24b84c5091a) (w 0xec28d815911b6 0x6ac30b8a8f08d6 0x122c242845908fe 0x1bc01f83610626))))) (q (q (q (q (w 0x81e04b8973007a 0x81c1598b01013d 0x11fc0d5861512da 0x1214223845908de) (w 0x1bc245809712e6 0xdbc1d6409f807a 0x14603780508357 0x81e01f8355013d)) (q (w 0x137c10384c90b71 0x1bc01f809f024a 0x61404f4207807a 0xace01f803d0a4e) (w 0x543b28df10ce9 0x11bc483800b0022 0x5ec04b806f090a 0x1bc59982b3007a))) (q (q (w 0x8ac0a2809e8567 0xfc0bd85270566 0xace0378485007a 0xafe25488db108d) (w 0xafc16bc1850691 0x121423584670456 0xc4e1e58430857f 0x384627861512da)) (q (w 0x11bc15f851b0e9e 0x1cfa15fc485088e 0x37407080f50256 0x111c23785cb1bfe) (w 0xada095c4ab090a 0x4ac2c7880b0796 0x25c4bc82bf0a16 0xfc04f89210566)))) (q (q (q (w 0x28da095c03d00de 0x27c42178549088e 0xd341d6867f12da 0xade1e58373091e) (w 0xc5e07a8a8b1195 0xd1e6d88cd30fe1 0x1a341a383cb062d 0x25e449082bf06e6)) (q (w 0x4ac10382b3012e 0xf4037803f013e 0x25e415f812b056e 0xfc49082b3012e) (w 0x4ae01e806f013e 0x13742dc82bb02ad 0x15fc242846f120e 0x20cc2458097013e))) (q (q (w 0xfc028812b1006 0x51204bc03d00de 0x25c73985271066 0xfc04f8803040e) (w 0x1214028812b007a 0x1afc218403f80de 0x27740df80dd09ee 0x1402d8a010446)) (q (w 0x371c1e5836502ae 0x142c2e585b90252 0x89c11281851b32 0x116440f846f088e) (w 0x123c48384dd0a7e 0x4940ac8827104a 0x1bc3ff848b0a82 0x11f4490803d1046)))))) (q (q (q (q (q (w 0x14601f82710076 0x29bc6cc8cd50fd1 0x142c2938297036e 0x137405381850b72) (w 0x1f4c0288095104e 0x56448384dd0a7e 0x11f44908541024a 0x9c4411806f0ffe)) (q (w 0xec01f8825007a 0xfc01d847d0b22 0xec01f847d0b1e 0xf608881d88077) (w 0x37043f885010f99 0xc8a028c913007f 0x1faa037c97911c2 0x238409f87f708ee))) (q (q (w 0x2f545b0894d12f2 0xedc1a5875b0052 0x365c6698ee9042a 0xd2451a83f7037e) (w 0x11c41758d4d0722 0xdbc5bb839f088e 0x14dc1b185d30baa 0x137426f85ad0b66)) (q (w 0x1b9c2c8858d1b46 0xec19140978c66 0x25e4053c8e1013f 0x14e42c882bb0a4e) (w 0x4962bf80970b72 0xed468886f10721 0x4ac03082288257 0x9b415d85d7024a)))) (q (q (q (w 0x16440ba857f0b72 0x149429388db0c66 0x142092c0970a72 0x5b438385cd1896) (w 0x2544e582290b72 0xec030805700ba 0x14437f83b480a3 0xf2c20940518126)) (q (w 0xec028806e8257 0x149431985270b22 0x163c04b88db0a72 0x39cc05a812a80a3) (w 0xfa037c8fd181e 0x89c2e680950f7a 0x24cc489806f0112 0x16342c886ed0e0e))) (q (q (w 0xd2c31980930a4e 0xec4bc852515f2 0x4940288b2f0a4e 0x163c04b88db0a72) (w 0x14614b8678807f 0x15b2037c4dd0b72 0x25e17580898076 0x2d419141258bae)) (q (w 0x27344e9803e827f 0x22944bb87ea807f 0x137c66785b8828b 0x81e1128a8683b3) (w 0x28d41fd81f90bb1 0x61c2e942718a4e 0x16e417880e48567 0x251423284dd0e8a))))) (q (q (q (q (w 0xf0c1e5881f0566 0x8f42a5854f0ac2 0x1bb436c88230ffe 0x16443e9843d0cc6) (w 0xaca15bc03b007e 0xf0c1e5881f08b2 0xace2b0803f1056 0x1ffc01d806f1289)) (q (w 0x1d9a037c03f1046 0x8b406e81150de6 0x29b437686d900de 0xec37e89490df6) (w 0xadc3f485910fa6 0x16e2116c03f1056 0xc2c6cc84df01ca 0x3962eb87ab05d6))) (q (q (w 0x174418581d91b31 0x28bc06e82e51b16 0x8b440f80e5088e 0x1584159854f0462) (w 0x10f433186ed0db2 0x20ac15b87e90076 0x61c29c40e5807e 0x207c11685ad0992)) (q (w 0x39431383c30796 0x123c01f882b0076 0xfc412858d1056 0x1bc15c40e58b1e) (w 0x146c281804d1482 0xfc0728827146a 0x1ffc1cf82d680df 0x38fc6cc41879046)))) (q (q (q (w 0x15f40c385d903f2 0x28d4281806f0afe 0xfc07288270a36 0x1bc2c6870480df) (w 0xaac390406f8b1e 0x61e517882a81cb 0x10320ecc1b909cd 0x104a116c41b0146)) (q (w 0xc2c29442b39652 0xaee4c785de856f 0x1a9c4a483cb1d49 0x4ea15fc03b0dfa) (w 0x37416bc6fd1292 0xd1e64086fa862f 0x112421a847b13d1 0x1e7c1a7896d089a))) (q (q (w 0xd3e1b98d0d0df6 0xd56252849f0c4d 0xd860ae816109f5 0x34341aa8325069d) (w 0x1bec53683610796 0x2dc42ef434f86e6 0xd9601d831e86ab 0x12221d7caa90e0d)) (q (w 0x1c1a1f8c8e317a2 0x178c47843f394b2 0x259c10e43f78a1a 0x54c48243f9843e) (w 0x10ee01d850087f7 0x2b5a224c29d0cf1 0x20c12b444d86ae 0x11de62685de88e3))))))) (q (q (q (q (q (q (w 0xec028447b837e 0x11f601d843c80a3 0x55423fc46f090d 0x125e0cf8e308927) (w 0x13260bc857f195d 0x1752269c175152d 0xfc226cc3071612 0x9ec26843f182aa)) (q (w 0x138e324853889c3 0xeba280c43d0dd1 0x43403243af86e6 0x147e10f89ab13d6) (w 0x14861848305121d 0x148e1e583730869 0x14a63ea87d30fba 0x268c2e445518fc2))) (q (q (w 0x71619e81c48af3 0x15ee1b1839f16f1 0x1c002858d1729 0x141d58b948b17) (w 0x28cc3ed45ad800e 0x1f8a2d9c7e30bce 0x1f7a2e4c7db0b1e 0x2fc434587e51d36)) (q (w 0xd5c25d8411128a 0x111c3e887d90696 0x163c3f185930fc2 0x341c67883b70fba) (w 0x163c21c814d013a 0x1f322e5c39f071e 0x319c4f285df1b3a 0x17401d84390fa2)))) (q (q (q (w 0xe3c1d588e700c2 0x1f921cfc7dd073e 0x11642e6c73d0d72 0x172c1cf814702a2) (w 0x54c64d439f8872 0x11c0a681490b97 0x319a1cfc439073e 0x18063118b1b004e)) (q (w 0x77463685931419 0x34943778a168c0f 0x1842c9858d09d2 0xfc22a8be889d3) (w 0x1f9230ac7d10fb2 0x18543ef86b108b2 0x4bc4d9873d0dee 0xdbc27d8447153e))) (q (q (w 0xed42478aa1142e 0x1f643ed85991a4a 0x1f8417481bf0292 0x319c3c0807d09d2) (w 0x181c30087dd1a06 0x1f4461c894d00c2 0xe7e1cf83b48c2b 0x33ec50889070fc9)) (q (w 0x1f443ec839f0faa 0x1a4a1cfc58f0fc6 0x285c3ea8c0316e2 0x163c6788adb073e) (w 0x1f427487e10c2a 0x319c175803b0e32 0x340c3008d070f02 0x30e44a6809d0c0e))))) (q (q (q (q (w 0x130a1cfc0610fa2 0x2532274c593093a 0x54408f46159a72 0x52c30a8007000a) (w 0x28a403086231a72 0x280230dcc3700c2 0x186c0308005186e 0x1f7c2c680ba8c3b)) (q (w 0x13e4247850d0fc2 0x1f9434d8a5909f6 0xdbc2ec8a2d0866 0x24c1da857b0742) (w 0x38c411081bf05ba 0x1cf41ae802b0fb6 0x3fc3ea8c2d19f6 0x186c3ee861d022a))) (q (q (w 0x1f44002861501ba 0x1304111435d80c2 0x7d2260c0611832 0xedc1da84c1009a) (w 0x7d61ae839f00c2 0x13061ae84c11859 0x22f211cc2f10471 0x3ac11c461582a2)) (q (w 0xec30a873d0c37 0x7843c08a290faa 0x1f340fa84c1037e 0x7d6030835d073e) (w 0x12fc61d83790aa1 0x88c53181a50b26 0xbc407589b503ea 0x1f5401d800d0f9a)))) (q (q (q (w 0x1544091842e834b 0x1a2c305896d01a6 0x2b6c1e58d750d26 0x163c3f087e319e2) (w 0x1f4c1b987190b26 0x281a069c7d50fba 0x2b6c24c84110ac2 0xec3e887e319e2)) (q (w 0x2e6c6a341238e32 0x1f841e5848f0826 0xd34091835d8b1a 0x1f740df80d30fb6) (w 0x319c03e860105d2 0x30e456a814d013a 0x1f4c3e887d5034a 0x1f32091c00d03ea))) (q (q (w 0x32ac3f286010716 0x18a4647814d08b2 0x1f440068123021e 0xbc42b6412383ea) (w 0x1f341bcc03b034b 0x30e43038962873f 0x48e0918781073e 0x1f4c2c985ad01a5)) (q (w 0xb9453e869281a7 0x33c456d855b0822 0x145ca858b1956 0x240a217c03b000e) (w 0x1f541ae837319e2 0x34c3ed834d085e 0x1f4c3e886010fba 0x1f32069c09d000a)))))) (q (q (q (q (q (w 0x88c0df80d3034a 0x5340a980270076 0x34e09181f50292 0x37439e82390f99) (w 0x1bf451683a8834b 0x1f743ea83af0a16 0x694311811505ba 0x3740fa87d30076)) (q (w 0x9c11181bf01a6 0x1cf20d2c73d0246 0x89c6e54239873e 0x114418182a086bb) (w 0xe7e3ee82a18fca 0x11e427c850b1459 0x10be1b986951366 0xc8456d8def0f55))) (q (q (w 0x25ec2d344998076 0x175c3f18adb0ac2 0x111c225844f0f56 0x96c01d877f0f9e) (w 0x142c38687e084b7 0x112e27d84f9091e 0xdcc607839f07e6 0x1f740df81d305ba)) (q (w 0x1f6c06e8a39043e 0x241c2418128873f 0xc1c26c85d70a6e 0x1f64607822f1612) (w 0x120c1b641298fa2 0x298405281d9120e 0x4a40bc822514be 0xa8410987d10fb2)))) (q (q (q (w 0x21ec19040a58fba 0xb8c1a682eb0972 0x1234373855915b6 0xe7c10980a5196e) (w 0x67c0ca802b0fb6 0x37400287d30302 0xea2052c7d50076 0x112c17f86c104b6)) (q (w 0x183433183730932 0x49a094c42f0dd2 0x13a2093c4510606 0x34d42d5834b098a) (w 0x1f843f18adb19e2 0x96e01d85930b1e 0x4a473382271429 0x49c3f2825b0fb6))) (q (q (w 0xdcc217860d0dd2 0x188c0df82dd0fba 0x1f5405282230442 0x52c2c28239022a) (w 0x48c06980dd034a 0x1cf40fa87d30fb2 0x34e1bc873c814b 0x1543c0810d0471)) (q (w 0x1eea091c0a500b6 0x1f543f083cb0f16 0x49c4b78d74824f 0x49e21587e30fc2) (w 0xd34094c8d50df9 0x1f6c2c98126834b 0x49e01d87d3034a 0x1f6c2c987ef0fc1))))) (q (q (q (q (w 0x11643f282fb034a 0x49c3ea8489088e 0x1f8c0a3809d0fa6 0x2e241d741278076) (w 0x8543ee8a490faa 0x1f341748b1b037e 0x1f4c01d8cf1024e 0x1f44633873d03ea)) (q (w 0x48c0a38d070e32 0x29402d80550f02 0x96e01d86fc824f 0x2d6c20842a19652) (w 0x163c3ed834d0542 0x1f4c0a3809d024e 0x19e2093c12303ea 0xdb656d83218076))) (q (q (w 0x116422b89d71281 0xba40e98215090a 0x1e043e98cab0106 0xde43e6805b00aa) (w 0x7d439e80a50246 0x1214223879e873f 0x1f741cf87d50796 0xe7e0fa803b0fa6)) (q (w 0x153c56d8b710dbd 0xf2c65b848d0dce 0xea6118803b0856 0x318c2e785590439) (w 0x1f542208459062a 0xbac12480830752 0xe7c0ef8c131636 0x49c1bc87cd02a6)))) (q (q (q (w 0x16c3c081230e7a 0xe7e0fa80a500aa 0x30c2217c3d51955 0x222c27c85ab0b66) (w 0xeb433f868114da 0x1f7421787d506e6 0x6fc0ef8215069a 0x1f6c3f18cf115b6)) (q (w 0x1f4c2c9858d17e6 0xef4569444b8076 0xdcc2a8879f1756 0x1f3c3eb842b0796) (w 0x1a143f087d30efe 0x113e3ee86fd0d3a 0xba41d082151281 0x30ac4f98083178a))) (q (q (w 0x1f4c22787d51956 0x1543c0806903ea 0x285c3ea444f80b6 0x2c6c17580830752) (w 0xe7c241844f1826 0xde43e6844b0fc2 0x48c09381530076 0x29402a805b0f02)) (q (w 0x1f8a052c1f50e7a 0x1f443ec8a9d0fde 0x11b422382f31b1a 0x48e052846f0fca) (w 0x1f6c01d8cf10349 0x1f84093c5930b1a 0x27468384890246 0x7d43e98955028e)))))))) (q (q (q (q (q (q (q (w 0x48e3e680a502a2 0x104c6ba834d0b91 0xec376439f8796 0x1f84150839e8753) (w 0x52c38c809d024e 0x40402d892d0faa 0x7d43e981231152 0xe7a091c0a502a2)) (q (w 0x49c37687e11266 0x27468387d50e32 0x25540a38d050076 0x2940a8812301fe) (w 0x15e2052c1f50fa6 0x158c3e4412385e6 0xedc1b386e2824f 0x1d7452e41f5876a))) (q (q (w 0x123c36c854b0ac2 0x142401d88630dda 0x8c443587050096 0x312c17188bb0ce6) (w 0x204c3df819d10b6 0x123c313404b8336 0x21ac41c83cb073f 0x16542b0803b022e)) (q (w 0x7744318caf0ce6 0x216c02581df03a6 0x66c40987bf033a 0xc1c1858e5c8097) (w 0x189a025c1930096 0x19cc24780850786 0xba458d81dd10c6 0x1024313444b90b6)))) (q (q (q (w 0x218c24787c30f36 0x112c06e82dd1a76 0x21ac6b38ec30ee6 0x16442ca849b10da) (w 0x397413682730076 0x64c0c0884b1ac6 0x67442d804b0336 0x1d4435c886e833b)) (q (w 0x113e14782e88897 0x12c0ce83090895 0x66c40987be833b 0x41c3394309833a) (w 0xa3c17141078206 0x21aa147c19d03a6 0x16442ca8241145e 0x19cc08b883908a2))) (q (q (w 0x212c1478d6312b6 0x674025886f0326 0xc24083875101ba 0x25c3df404b8336) (w 0x12c40982230086 0x3972083c1dd000a 0x9b410e8c6903fa 0x9061458294833b)) (q (w 0x2ffc145c6d91d0d 0x258410e82d90dda 0xa2c376428f8462 0x1864414428b9afa) (w 0x17c06e836f0ee6 0x77c609850900b6 0x1c1442d828b0c46 0x8c40b9828f1382))))) (q (q (q (q (w 0x804282828a851f 0x39740e9821d03fa 0x165c3828591051e 0x91c118804b0b2a) (w 0xec083824f0ce6 0xa540ce8240820f 0xd520cec04b020e 0xa3e175828b8076)) (q (w 0x41c0258295052e 0xac415a8e5c8613 0x115e6648bfe8897 0x112c396841b112a) (w 0x6740ef81d30612 0xa5414b859110da 0x12e0258595020e 0x41e01d83230ee5))) (q (q (w 0x314339807b14fd 0x41a0cec04b0186 0xec3cd4309813a 0xba406e87730897) (w 0x676025809d033a 0x15401d86af0ee5 0x6741468223055a 0x12c04e881305d6)) (q (w 0x67414882e2833b 0x398c184419d8096 0x674025881303ba 0x67601d86fa8097) (w 0xa3643484510e9d 0x1fe2148c3f309f5 0x2ed43ba42ad853e 0x1bbc22043f38fc2)))) (q (q (q (w 0x16342aa855305ca 0x80c2e8852e88a3 0x12e674e87068933 0x1c5a260c1bf13fd) (w 0xd6c26144d9847a 0x14be47c8eb286b7 0x31222a8c5e30df9 0x2fac0374553844e)) (q (w 0x362449588d28af3 0x16b628e86108b17 0x28d40f281f71aa5 0x7de6e785de83cb) (w 0xa6c17780ed0275 0x15b445a80b10532 0xec2ef83230cf2 0xe1c0f085088163))) (q (q (w 0x180643e831c8b93 0x354a303ccd110e1 0x1644438460b9c1e 0x188a308c7e10c1b) (w 0x87e0ef821f0362 0x2caa30ac29d0f4d 0x28f230cc421084a 0x89433841e383c6)) (q (w 0x91c773821d0c3b 0x209c70588248c5b 0x4aa317c81f1056 0x11ac15b4633869a) (w 0x20ec0468836856f 0x236046874e8c6f 0x15362a683cb0c6d 0x1dbc4d38d7b0339)))))) (q (q (q (q (q (w 0x27343ff46378eea 0x1fa4605881e8c77 0x239403c814a8c93 0x30045a4464d80c2) (w 0x31c46778d328c9f 0xcbc1dc465980c2 0x14bc367465b865a 0x68c74288b88a5f)) (q (w 0xc466f89808347 0x122453889068cbb 0x19ae6d1848b1222 0x392a26fc4df19c9) (w 0x22d41f9467b844e 0x1a060bc8ac88cff 0x14b2230c4611791 0x532344cceb0d02))) (q (q (w 0xad414a468b80ba 0x532346c0c10332 0x1164243468f9aa2 0x6640d1469582a6) (w 0x1a660608e4e8347 0x2c4a34dc1111d89 0x17ac18e469f8686 0x7560ea89a08d5f)) (q (w 0x27ba358c3a51779 0x178455346b38bd6 0x1af62f48ed68d6b 0x2c0a217c00d085d) (w 0x368c54c46bf9b46 0xd8e4e683628d83 0x1a921e0c33d0781 0x5fc02746c38bd6)))) (q (q (q (w 0x162e2f2858a809f 0x14aa30cc4270c31 0x144bf452b8d12 0x1b160308d248d13) (w 0x193a2f1c5e31141 0x17a4271464f8016 0x17a601d831c89c7 0x1b3e09e86130cc6)) (q (w 0x49a1e0c3450781 0x179409141278bc2 0x178608c8e388247 0x34122e7c1df0b9d) (w 0x80c4eb45e582aa 0x1146228855e8db7 0x32822afc05f1b95 0x4044e446dd817a))) (q (q (w 0x1bbe0a984888dc7 0x3582378ce3d0a89 0x1d7a379c30b060e 0x128425a46f5853e) (w 0x10d42a38d468dff 0x1c063c584788a8f 0x1c363b489fb0eed 0x26520d5c34d0355)) (q (w 0x15361a389f10a9a 0x19c238bca2b043d 0x1c5c65b473994a2 0x14c62988d0e8e2f) (w 0x147429e8e690a71 0xaac3fc475d8386 0x149c23947a38e36 0x1e9e3e58eb488e7))))) (q (q (q (q (w 0x1eee003800d00c9 0x1f323e0c6f50eed 0xa7c43642ad855a 0x1d7411d47c98fbe) (w 0x1f2e32987308ebb 0x1fea3fec6631b75 0x215e4cb873f0606 0x1cca43dc65310e9)) (q (w 0x89c30e487d9bf6 0x22161a6840a8c3b 0x188c086802b1a01 0x22666b48872912b) (w 0x1dba44dce751051 0x1b0a450c7db016a 0xfbc3dc46c3816a 0x1f6c054872887df))) (q (q (w 0x22823dcc885081a 0x103420585451962 0x1dda450c40b1b06 0x15aa451c7110556) (w 0x25622b5c73505e2 0x1ae43bc48a591de 0x1d945e88735120e 0x344209476d8eda)) (q (w 0x16ca068c3cb180a 0x28c443345b399e2 0xbc43a748a98fba 0xd3424786909157) (w 0x22e602382b89167 0x5dc0bd8da3045d 0x3846d4873e917b 0x10c2070cd9f0fd6)))) (q (q (q (w 0x24d411646878d0e 0x234e17887449197 0x2d44a48d090fa5 0x1d8246ac79b0dfa) (w 0xa7439148e786f2 0x23ce72487d491e3 0x4aa47ac8b30cc1 0x4ae3b487751b06)) (q (w 0x263a47bc2271951 0x212440889018076 0x240e3b988118f42 0xec41e8ee50e45) (w 0xc6c35787c89217 0x382c42d431b8076 0x243e435883910c6 0x2d7c0bc85911c35))) (q (q (w 0x2f1c521848a922f 0xb9c6888b0d023a 0x165c0fd830b1896 0x246648b846f08b2) (w 0x246448dc5911595 0x1dea48cc30b02f2 0x246648c877b8b22 0x246e18581791235)) (q (w 0x20e20c3c1870c91 0x61c1df886b145e 0x111c163803b023a 0xb9c06e8c4b04ee) (w 0x1b4415f8e92830f 0x111c01d85910e0e 0x61c01e82e701ba 0x7ec2338c4b07b6))))))) (q (q (q (q (q (q (w 0x1dec48c891b0a16 0xc2c48b846f08b2 0xf62cb817302f6 0xc2c01e85910435) (w 0x106c388403d8b2a 0xaac38741878eee 0xa6c70185f483f7 0x72c1c942778532)) (q (w 0xf6e0578dbc857f 0x76e20f842303b5 0x24e44938bdf0819 0x192657e8694883f) (w 0x1a561ca839b09e9 0x6a60d781a90969 0xd2225ac3430b59 0x123c3f845ad9bf2))) (q (q (w 0x11845f5477b8fe6 0x2f3c4f18348922f 0x246e5e88a9a9233 0x8a2490cb0d127d) (w 0x2c6a494cd530c16 0x2e8c11d493591a2 0x31434549398a36 0x24fe02f89f6927b)) (q (w 0xa524a0c0ad0271 0x250e0cd82471a72 0xee416f80290529 0x38c402f85950d5a) (w 0x1434430494f8336 0x29aa4a9c4f910fe 0x21644348cd11722 0x254c406879d10ce)))) (q (q (q (w 0xd646be834907be 0xec14a802d05b2 0x165c2c881bf0016 0x19b43668a591a72) (w 0x12c2ef843d0e0e 0x250c02781a7044e 0x88471881d30076 0x66c2ca893f00be)) (q (w 0x35f44cc804a87bf 0x30414a82470c3a 0xbac52c872f09f2 0x19e42b687070556) (w 0xdf41ef886510e2 0x1442c8894f06de 0x88471881bf0076 0x165449f805f0336))) (q (q (w 0x19e414b894e87bf 0x210c423887f06de 0x38c40df803b109e 0x165449f85970336) (w 0x6b44f643df87be 0x152c2a784a5079e 0x6fc27982e30462 0x97c37d89f108ee)) (q (w 0xc9c2b682eb0cf2 0x11de4c78774835b 0xc9c0d6884d0f4a 0x205423b41ad8bbe) (w 0xb8c1e78bf4864f 0x21fc0d481bf13da 0x27c4383889f091e 0x263c3b743cf8df6))))) (q (q (q (q (w 0x19e412f85df079e 0x29641b0856d05d6 0x4ec3b143cf8e0e 0xd842ef8327079e) (w 0x6b4497870714b2 0x1c1c52c80dd022a 0x25445b856c835b 0x6b401d85df0c7a)) (q (w 0x96c4a480190076 0x16541ef80950b2e 0xd8608a893c835b 0x21143ce898f0ee1) (w 0xec2ef81ad101a 0x35241ef809506c2 0xd864988738835b 0x101a0d6c0070359))) (q (q (w 0xf3e2a7854b0796 0x141428585351205 0x18f4366820d037e 0x2be42ef843d00ba) (w 0xcf41ac8095076e 0x139c27281d90abe 0x1654382803b0b22 0x21044c741d9898a)) (q (w 0x21321efc8090f32 0x129424f88311aaa 0x13ac0dc80e8880f 0x7642c8800b19f6) (w 0x3a60d680050b2e 0x164407480251dc1 0x960d6859703b2 0xc9c074c70d0ef1)))) (q (q (q (w 0x6e643b8879131e 0x101c0dc83df0edd 0x1c1c37d889f13e2 0xa5411881b98bbe) (w 0xedc02e80210046 0x1644262803b1252 0x6b402881d90c8e 0x2542ca85970e0a)) (q (w 0x1d1a23bc025127e 0x1396527883f0d72 0x139441d88990865 0x14241b786fd0d3a) (w 0x37407f82df146a 0x1c140d6803b127a 0x15a2273c5950b2e 0x6e40028a35079a))) (q (q (w 0xa414a823109ce 0x25423b83590056 0x7642c88025127e 0x165c38281ad0076) (w 0x9602884c50b2a 0x21920dcc54d0df5 0x217443888731d52 0x20f406882ae83b3)) (q (w 0x34612f85630602 0x21d441f85a11809 0x9e42b681b901a2 0x76401d86fd1652) (w 0x8c416c8d7d0cf2 0x5d40d386cd052a 0x8bc21e834b0052 0x8842c881d3076e)))))) (q (q (q (q (q (w 0x66c718893f0096 0x6b42ca803b00be 0x248a068c0510b2e 0x223c17585d71a22) (w 0xe4449141a7927a 0x142eb85d5074a 0x76417586ae83b3 0x76601d85df0cda)) (q (w 0x1dbc3b48e0b0ee1 0x20343ce898e855f 0x263a1acc3df1c16 0xabc1ac87911002) (w 0x2fe427243598076 0xd6449e80ff01ba 0x2540dc856103b2 0x101c37e869d0bbe))) (q (q (w 0x34437d89f1121e 0x16540d685970076 0x38d4287878883b3 0x16444388cd10f8a) (w 0x1acc43981a70ac2 0xc9c49e80ff0ea6 0x1e9440a885d10ca 0x19b404a890f03b2)) (q (w 0x101c21e86cd0bbe 0x165c06886fb13e2 0x69e0d685950076 0x27e20ecc02113b5) (w 0x8c40ec82950046 0xa520d3c051034e 0x37452741a38346 0xd6628482e706de)))) (q (q (q (w 0x3a4c1ac87a5064d 0x25423d85050a16 0x1b3437e869d0bbe 0x1bec4f88407087a) (w 0x69c04b85910076 0x16542cb870501a2 0x181c43543a5835a 0x142c749835910ba)) (q (w 0xe9449e82df0a0a 0x1bf434e8705012e 0xec2cb843d0d9a 0x69c2c881ad0b2a) (w 0x69c0ec81a2834f 0x3462cb805101a2 0x37409d80e90ee9 0x25244f882eb05ce))) (q (q (w 0xec37e86fb0ada 0xa5411884e70b2a 0x16440d8860b09fe 0xe844e582290722) (w 0x248c29f85390402 0x940d6800503b2 0x2ec491402581a2 0x24fc02f8c010b2e)) (q (w 0x24a074c0d1004a 0x165c07488bd15d2 0x66c1108e311802 0x9449f805f035a) (w 0x140a012c59101a2 0x962068c3a3040a 0x1002074c2950b2a 0x16404041a3800a))))) (q (q (q (q (w 0x89410e4081800a 0x24320d3c19b03a6 0x168c66641ad818a 0x159a0d8c2a50552) (w 0x35c42658b6704ba 0x14542b185e70b4e 0x1b6428986310362 0x1bb43f781270d9a)) (q (w 0x1d0439b8749087a 0x8162b185e30bce 0x1aa424883c70c4d 0x97c28a8b670bf6) (w 0x1cdc3a487ef024e 0x158c2f185e70e82 0x179c2d485a5035e 0x179c28085630f8a))) (q (q (w 0x357c39d41af8eaa 0x54c39a898f10ae 0x1c3c313848d0916 0x142c102841d07c2) (w 0x177c3f781270dd2 0x1d3c0d78415087a 0x1d0439b87490bc6 0x1d542b185bb0bce)) (q (w 0x33442cb874c824f 0x15b432985c10e7a 0x49c2f3843d0d9a 0x1ad438741278eaa) (w 0x10542a241af83f6 0x8a67558504840b 0x9661b980eb149d 0x97607e80fb0ced)))) (q (q (q (w 0x19da1acc1531a59 0x16443d143a58b22 0xf3614c86a0878f 0x13dc4ff85430ae5) (w 0x18144038a590466 0xbcc1fb83e70bbe 0x2d8c28681230732 0x19b4350829b0732)) (q (w 0xbcc1fb83e70bbe 0x20643d4850d0246 0x219c29982f710a2 0x177c33683cd0ff2) (w 0x48e3fc853305ee 0x8ce3fc82cd0111 0x125217bc0590ced 0x3b21ccc817109e))) (q (q (w 0xa7430840ed8546 0x35fc4ef42a38556 0x19ba114c1df0452 0x12221e6c05b00aa) (w 0x1cba1efc8e31546 0xa8e01d86790546 0x21343d283fb064d 0xec3e38817109e)) (q (w 0x3fc69643e18546 0x1fdc3a98155064e 0xf844398a050606 0x21c414f87e10ada) (w 0xa8c3e3884d0f4a 0xec21e86630bbe 0x327c19343e18642 0x177c3e3884d0f4a))))))))) (q (q (q (q (q (q (q (q (w 0xa8e15183e10076 0x3bc3cd806d0869 0x86a036c6fd0d3a 0x2cba193c9291a9a) (w 0xf8640b884f0c32 0x314200c4490fc1 0x100220ec86b0bd6 0x17ac20e866f0186)) (q (w 0x3ec1e6441d90d6 0x267c20e814b028e 0x32ec337441d8546 0xa8c609810d079a) (w 0xf8439782eb083a 0x289c25f8704879b 0xa8c1e6896512aa 0x10760a8899e879b))) (q (q (w 0x10d61e682eb03c6 0x100223bc41d0799 0x304c086866f0336 0xbac151822308ee) (w 0x17ac21a83e10e5e 0x77c609814310d6 0xf3417582a3083a 0xf8602f89b6879b)) (q (w 0x163c43885e7027d 0x10062cb87e0827f 0xf343ba886b027e 0x10762c88606827f) (w 0xaa41cdc39b0a2d 0xbbc176831f0a6a 0x357a18fc84d0f4a 0x131c18f87f7177e)))) (q (q (q (w 0xfca18fc4ef0546 0x22d418f88710b22 0x10f42ef86630d9a 0xf3443585bb0076) (w 0x4fe09f870510ba 0x2843cd82cb0509 0x255218fc5df0ca2 0x27419143cd81fa)) (q (w 0x1dd423bc03b086b 0x9c010862288f7 0x11ee088847a804f 0x774248c09705cd) (w 0xd5223dc47b0546 0x30c39787e1053a 0x27419187751336 0xec1518d0305d6))) (q (q (w 0x205c23d866f00f2 0x132e01d844888f7 0x266c67b872f0fc2 0x139e01480050546) (w 0xec27384350ee9 0x5541cc443588f6 0x3acc47c898a8733 0x1d4c17d808888f7)) (q (w 0x122a273c8730fee 0xf434041f583ea 0x13467d44f383a6 0x21c2026c981076a) (w 0x165c1f945018ca6 0x26f2289c5df116a 0xec3cd83550596 0xec09a85128a2b))))) (q (q (q (q (w 0x21c464f872e8a27 0x19e4200829f053a 0x144c3ba44018076 0x2f444c444018802) (w 0x144e40b884f120e 0x1cba28bc03b063a 0x194c14e8871084e 0x12142a1c03b0cf2)) (q (w 0xec21e86630a2e 0xc0c1cc87528a2f 0x1be40a987748733 0x176422c883b01b6) (w 0x1d4c4cf84350a56 0x1cbc1cc88731bbe 0xbac14b829d10e2 0x15b433c86530a86))) (q (q (w 0x145c19e82790a66 0x20ea1ccc5df116a 0x12143ba8459189e 0x205c19e8afd1b92) (w 0x11243974435909e 0x177c45a8753086a 0x386433f44358a2e 0x10d62ef8279086a)) (q (w 0x10d457d84dd0a01 0x145c19e839910d6 0x108e21185988733 0xec1cc4435890a) (w 0x8a41c587f68733 0x100438282a310e6 0xec09f856c8893 0x56209fc3990892)))) (q (q (q (w 0x8541b48485076e 0x354c51a88db1772 0xbcc3fe872e82b3 0x1fdc27383f1087a) (w 0xec4398817109e 0x11d421c8e2e8893 0x304a273c33f067a 0x10d4273812f025a)) (q (w 0x5642248cbd0c8e 0x1c1440b884f027e 0xa8c1cc82790802 0x1004211848a825b) (w 0xfca096c12d04f2 0x15b209fc27902a6 0x109c09f84870a26 0x21c4096829d0e5e))) (q (q (w 0xec2ef88b50ca6 0x25d2096c03b0cf2 0x1644360413f8a6e 0x566382851b02b2) (w 0x296c36084590389 0x89447e85390b22 0xa8c0ac853d044e 0x1f84200884f102e)) (q (w 0x37ec3974399825a 0xfce40b884f15fa 0x24c47e89ad133d 0xda429f8227063a) (w 0x241c2e8846f15f2 0x21c41f9848513a6 0xe6429285270b22 0x213c0ac843d0cc6)))))) (q (q (q (q (q (w 0xa8c01d8401102e 0x1072049c12d0fc2 0x24c435843d0d9a 0x1f8401d840110ba) (w 0x1cba1ccc50b025a 0x2a7457e88711882 0x100442e8817109e 0xe645cf441d882a)) (q (w 0x21ac242841d0686 0x4b43f085910126 0x267c07589148127 0x1d4c01d85df0fee) (w 0x108e0268222883b 0xa8c0308c4f0ee9 0x108c688844e886b 0x941da83b7009a))) (q (q (w 0x20ec20e84351abe 0x111c23784590ea6 0xa8c38283990126 0xec20085df116a) (w 0x2049c12d0fc2 0x3572000c2ab0836 0xe6629982a38126 0x107619e85250d81)) (q (w 0x1c1449c88c110c9 0x100442e80931056 0xa8c22c883b0d0a 0x24e01d86fd090a) (w 0x14e418e85b71c19 0x205c4278a9d0a4a 0x24c01d843d0cc6 0xfca151c39910d6)))) (q (q (q (w 0xec21e8871083a 0xe6443580930802 0x160c24182a28733 0x205c42780930732) (w 0x1cbc6fd860c8127 0x224181875307e2 0xec40b884f087a 0x24c439812d0fc2)) (q (w 0x110c1b782ce8127 0x37476584650786 0xa8e2c98092825b 0x1fba1cccde10bbd) (w 0x158c1fb43f385f6 0x100601d879e87ef 0xd52211c96d0339 0x10a21aac03b15b6))) (q (q (w 0x10a628d8bb91576 0x3f607e80fb02c9 0x32f221ac58d0125 0x1f7a21ec333065e) (w 0x15d2224c72d0152 0x106c41e444f88b2 0x104420983cb0e46 0x1fc2aa826a8823)) (q (w 0x121e22c84408907 0x14e2273c3b10fa5 0xda4770436b86d6 0x15042cc44eb89d6) (w 0x144e22c89248a03 0xec228bc20917a5 0x44c4aa45438742 0x43418b87768a8b))))) (q (q (q (q (w 0x2c3433b43178076 0x35cc33b4497892e 0x282c769454d961a 0xc5c09c87771a6e) (w 0x198c30982e901ba 0x297c6a1831d04ce 0x1dda133c03b05d6 0xbac13380610d9e)) (q (w 0xc765138c1284cf 0x6a40e883b309f5 0x219c3e1848f0696 0x35e433b8033063a) (w 0x1c1c12f889f14b2 0x217c38286790ada 0x88c4c881810336 0x24c10482c710a2))) (q (q (w 0xce01d82671176 0x19dc18b824f05c1 0x99c019805900be 0x6a613382e68067) (w 0xc5c4f58217076d 0x30640d4802b1036 0x27ac0198217092e 0xce40d81a9062e)) (q (w 0xcc71882f70445 0x312a019c1a9062e 0x38ac02f86771382 0xca0d4c03b14c6) (w 0x1f8c4a68777016a 0xc5c174824f18ce 0x6a440d8007001a 0x375c02f816e8067)))) (q (q (q (w 0xb9c6a181fd14be 0xcc0d4881b181a 0x6a4019854c8353 0x1e7c2de86268067) (w 0xdcc3838a5909ea 0x77c24841a98076 0xb5e01d82d684cf 0x1ddc13382e181ba)) (q (w 0x10c03f867700b6 0x18043bb404384ce 0xb8c175826701ba 0x10e01d81df0086) (w 0x10c17bc05b1da5 0xefc4e2404384ce 0x2bbc133c83d075e 0x219a18bc03b10ce))) (q (q (w 0x20c655803b04ce 0x27040df882d062e 0x10c03082f7042a 0xec02a805b0cee) (w 0x1eec133c2f70922 0xc5e2f08b9485ef 0x1bf44a48d0901ba 0xbdc021882d0eee)) (q (w 0x1f8a17bc03b04ce 0xbdc19180b50b2a 0xbde01d82670eee 0x1e7c42f83e7073d) (w 0x165404983c90b2e 0x17b44a880b50fc6 0xeb4684801d01e6 0x1b41de88eb1292))))))) (q (q (q (q (q (q (w 0x206438386fd0646 0x20f41b987a910a2 0x99c3bb803b10ce 0x7617b8043105a) (w 0x27a036cbf30125 0xac46cb42f7816a 0x1cc41278295056a 0x214c05a80a30fc6)) (q (w 0x74c1338777013a 0x17c33b80330432 0x1ddc191801d00b2 0xc82158c03b04ce) (w 0x11ac22742b58f82 0x1fd4461856c863b 0xec45743238076 0x1de43508760873f))) (q (q (w 0xc6601d83188767 0x1fc2077c0ef1281 0x26f21e4c7f50d22 0x24a1f3c03b013a) (w 0x92c049444f8b2a 0x11ae2a085868497 0x24a24bc5410b11 0x150424e44fb91a2)) (q (w 0x15362ae8092893b 0x95a2aac5570125 0xec2d442578a82 0x157601d85aa8aaf) (w 0x24a2afc03b0b49 0x15041ec43d187a2 0xf762a083dc87b3 0x24a1eac3d50125)))) (q (q (q (w 0xec2e1455b8ab6 0x14d601d85348acf 0x171a2b6c03b0b89 0x94404945738076) (w 0x9562a0825484a3 0x292a2bac03b0d49 0x15043be45878a82 0x16362a087048b13)) (q (w 0x26f22c9c5410f69 0xec36a45958076 0x168634f80928b33 0x22722d2c541173d) (w 0xec2ef45a78076 0x16ae01d87068b53 0x197a2dec03b0e11 0x15045e245c18076))) (q (q (w 0x17162a08b968b87 0x2a522e3cbe50125 0xec38545df8a82 0x178e2a08ba48bc3) (w 0x229a2f3c54113a9 0x150463645eb8076 0x9d62a082748c03 0x1f0a303c03b0f61)) (q (w 0x94c049460d8076 0x184601d862684a7 0x359a10dc5410435 0x15046ad46138a82) (w 0x15de2bb80928c4f 0x361a32fc5411595 0x15045ff466f8a82 0x19fe01d8aa48cf3))))) (q (q (q (q (w 0x36ea34fc03b13c1 0xec34146a58076 0x1aa601d887e8d07 0xb0a266c03b0999) (w 0xec24042c38076 0x1abe01d87b28903 0x1ef2122c03b0489 0xec44846d58a82)) (q (w 0x1bee2a08e1c8ddb 0x2d3a37ec03b16b1 0xec27847058076 0x1c1e2a08ede89e3) (w 0x1ac2384c03b1159 0x150423046b18a82 0x100e2a0840288c3 0x12c21c9c03b0725))) (q (q (w 0x182404944b18076 0x1a9e01d86a68c13 0x28ba1cec5410739 0x2ae4049470b8076) (w 0x1cbe2a08b948e1b 0x1e5a135c54104d5 0xec4c147398076 0x136601d84d88e77)) (q (w 0x692217c42f0125 0xec1a741a58076 0xa4601d8290869f 0x14aa1d7c03b075d) (w 0xec094452b8a82 0x18be2a0862e8253 0x18623a0c541176d 0x150431b46198a82)))) (q (q (q (w 0xd1e01d83468c6f 0x1a02228c4510125 0x150435646818a82 0x1d4e01d88d48d5b) (w 0x26e230dc03b0c35 0xec0fb47758076 0x4ae2a0812a83ef 0xafa3bec03b1151)) (q (w 0xec15d42bf8076 0xc9e2a083268577 0x6e62a0803b0371 0x24a203c541080d) (w 0xec0764093926a 0x11c62a0847081db 0xc7a3cbc541122d 0x1504279431f8076))) (q (q (w 0x5662a0815889e7 0x12e21ccc03b0731 0x150422b403b8076 0xc5e2a0831688af) (w 0xea225cc8c30fe9 0xdcc2a345418bfe 0x94c32582e68a8f 0x1e7e14e828a8f37)) (q (w 0x99a16ac29f05a9 0x78460c42678ca6 0x16023d2c00500aa 0x5f42ec85d70a4a) (w 0x16ac2478dd48a4b 0x1ec641288270b03 0x29641d78da509ed 0x131c68a44f78b56)))))) (q (q (q (q (q (w 0x133e26785348f67 0x1f7c14e823d0b29 0x8f43ba47b58e5a 0x2b7c1e588ca8f7b) (w 0x1f1e075870a8f87 0x17123f0c1bf0521 0xbac2f445c5957a 0x1fde04b85d88fdf)) (q (w 0x1f7c1d083bf09cd 0x2bf4483839d0bc6 0x1f443ec8427084a 0x96c5948c050696) (w 0xc82273c7d5082a 0x300c2738719019e 0x10543ea825b1652 0x1ac457e8718819f))) (q (q (w 0x1f643f185e30002 0x139e06784590fa2 0x1f6454e86b10fed 0x139c06784590fa2) (w 0x54c56d40cf8b9a 0x1f443ec83f089cf 0x1aec56d85cd819e 0x27a2f1c4150b36)) (q (w 0x178c3f184271b5e 0x27c3af45e38ebe 0x1f946ef875f1b5e 0x246a2f1c0cf0bc6) (w 0x10963e887d9084a 0x300a3fec1511a09 0x2a6c2f148018542 0x2b6c35d4807819e)))) (q (q (q (w 0x11bc24a87e50fc6 0x1f443ec85cd100e 0x33c2f18151082a 0x3ce079813a819f) (w 0x12546c6842506d9 0x10963e887d902a2 0x1f6409e83f111c1 0x96c4a4875f0fa2)) (q (w 0x33c242413d884a 0x8ce11982d0884b 0x86a239c45908e5 0xc2c32f45cd9a9a) (w 0x149c70f45e382f2 0x227c2d543118622 0x20363318738900f 0xa2a40acc4d0b51))) (q (q (w 0x205e3a287e905e2 0x1b8435b84e107c5 0xa6414d86210bf6 0x1fb43c1832109c3) (w 0x2a3c0f785bb0a66 0xfe2415c3a90db2 0x1bfa41dc17303a6 0x57c19084e104f6)) (q (w 0xc2c2ea85610a96 0x7bc2dd85331056 0xea436c8a8f0a4e 0x8ac1d5857884f7) (w 0x5ec27782710476 0x6141f7423b8a4e 0x6fc26642718b6e 0x81c04a818b0d02))))) (q (q (q (q (w 0x123c3bd880f0616 0x8ec2cd827904f6 0xa3a103c4730b1a 0x149c10d85e3055a) (w 0x20d44c9840084f7 0x16dc138806e8b6f 0xc2c2ec85d5088e 0x81c3f888591016)) (q (w 0x5ec13c827b0476 0x81e2c684730a4e 0x3abc3a682f10dd9 0x28d416084e084e3) (w 0x3ac0ae81bf1062 0x1ce453482d1053e 0x7bc2dd853305e2 0x1814336823d0b1a))) (q (q (w 0xea436c8a8f0b52 0x11cc188820704e2 0x9ee247874e81d7 0x86c2b0823b0119) (w 0x1382046c5270baa 0xa2c51a829f04f6 0x1d2404682eb03f2 0x1b6413880eb0e6e)) (q (w 0x81c11e83a9151e 0x7bc2dd85330b1a 0x1732046c4730622 0xa2a046c08d1c26) (w 0xffc14340eb853e 0x169c04a86510316 0x19842008c910b52 0x206c522863b0546)))) (q (q (q (w 0x4400a88030456 0x2342bb84730016 0x17542b085d9088e 0x7be293808905d6) (w 0xa7c71186031079 0x283c6e487c104f2 0x29d464880950642 0x5ec13c81ef120e)) (q (w 0x2342bb831108e6 0x149c04482eb0bb2 0x7be1f0894a811b 0x295a103c18913d9) (w 0x1cec39e421b8ba2 0x1362115c7cd027a 0x158c2de40f981f2 0x9c608886008477))) (q (q (w 0x9ee0b88a450f01 0x2c004819f1695 0xbbc70042c1800e 0xc462a082888617) (w 0xffe02d819f0445 0x293a293c2ab0641 0x25b41b982831742 0xea40ce87930bfe)) (q (w 0x29140bf8c0b060e 0x340400b8331065e 0x1a3a141c18102c6 0x15de0868c4b0432) (w 0xbac1838e590515 0xa0e13882830aee 0x12ac0868c0d1ac9 0x77c21e8d5f02c6)))))))) (q (q (q (q (q (q (q (w 0x65c0cf84bf0506 0x165c052858f04e2 0x8bc3798a348507 0x1c5c10d8d5e8b4f) (w 0x153c1e58cc08b6f 0xa7c18c86631386 0xd0c2d245bd9816 0x13f4243838d1172)) (q (w 0x89c2db848d0b7a 0xbac11880830b4e 0x9c40868c4b1636 0x10e021806103be) (w 0x59c0b48a03196d 0x188c1ff80610086 0x9c44b081df087a 0xa0c2cb80a50b1e))) (q (q (w 0x5c1b9878e8087 0x4344af8227949e 0xc621a1c42301ba 0x13f6336838d853e) (w 0x2922d2c2eb01d5 0x20f22d3c5970ca6 0x1b7406e81150a46 0xdb44b68b3d0cee)) (q (w 0x169c4168867033a 0x294021826704e2 0x3b4a021c5970b1e 0x1f424345239426) (w 0x10422d3c10d029a 0x169c616834b0542 0x2cf4086814d013a 0x10c32d8ca30c96)))) (q (q (q (w 0x29414182670446 0x10e04a85970b1e 0xd2c20884fd0d25 0x107c33f4267985a) (w 0x222c50d87330836 0x198c3328667128e 0x99c31484470632 0x53456d82eb013a)) (q (w 0x1840868b3d0d1e 0x9c42c781ef014a 0xbac1aa41ef8b2e 0x31c46378d03167a) (w 0x9c42c78523029a 0x7bc65180610b2e 0x99e1a1814c83df 0x16a43368ad50961))) (q (q (w 0x9c62cb817504ae 0x366429d83bf1095 0xf2c1a342839b2e 0x23a418b87930ac6) (w 0x9c414143178686 0xb9411883170492 0x77c2c7801d0686 0x16c02181ef043a)) (q (w 0x2824474427180aa 0x312c00e895f0d36 0x85402d858f05ce 0x9c602181ef04e2) (w 0x163c05285a50039 0x10c0f782710b2e 0x14ec2908e2e84e3 0xa0e21e82290a3e))))) (q (q (q (q (w 0x39746c983f70f5d 0xa0c1a1853f181a 0x32dc1a1428385d6 0x741418b8d05ce) (w 0x16c2c784bf097a 0x85c10c819700aa 0x7602181ef04e2 0x85e56d8b3d04f5)) (q (w 0x78c2bb83ff02c5 0x78e0ef843d0c46 0x6043c08541050d 0x99c10b809d0aee) (w 0x255210bc19f03c6 0x85c4b181110b96 0x20f41188aee842f 0x131405286fd0b2a))) (q (q (w 0x2004094834b0986 0xb940a0848a8253 0x105467885950462 0x522094cadb0252) (w 0x4a405e81530686 0x88c0ee81e3093a 0x5061b9883c8253 0x1df432984e50bf2)) (q (w 0x37408a80ff0a52 0x19b40ce896d029a 0x27409442678b52 0x4a610b81e304ce) (w 0x13c1818c290e95 0xa40b642178f5e 0x77419682671aa2 0x65c67c8a630986)))) (q (q (q (w 0x12740448129042e 0x740f7809703c6 0x165c2c780438086 0x44c3c24129812a) (w 0x2bb43a5416d821e 0x16440e0848b02aa 0x12b425485b9052e 0x5f42d4866d0f5e)) (q (w 0x17520e0c17b02ee 0x16e414b81c1051e 0x70625584a9095a 0x24c20f1c8011065) (w 0xdbc1b141ef88b2 0x211c286848f09ea 0x208c6d18b7d1096 0x1ebc0ce81a514da))) (q (q (w 0x1c9c05481e303de 0x1f640e08415084e 0x10d42c785911b62 0x5dc1a084a702fa) (w 0xc820e0c34502f6 0x5ec0bb817d1cb2 0x37f20f1c2790382 0x222c36884170362)) (q (w 0x36c41d485ab0f8a 0x1f6422785970c4e 0x214c402879503c6 0x5ec0bb87af0382) (w 0x12ac2548c8702fa 0x12b404b85d482ef 0x16020bbc1770956 0x116c671417b8a1a)))))) (q (q (q (q (q (w 0x6c611889fe82fb 0x70648e845b1249 0x31c1bc83f10e69 0x5dc03e83310042) (w 0x1a642c88186818f 0x113c20183dc83c7 0x24cc462841283df 0x31c04e83c30752)) (q (w 0x1f434c81ef0ec2 0x78c150840c818f 0xf0c04e80c7131a 0x103449d855c818f) (w 0x7be40885a883c7 0x96a063c477018d 0x76406542178566 0x252063c0c700fa))) (q (q (w 0x832133c0590876 0x2a8c60b42719d02 0x54c6e4848b0912 0x5dc03e83310192) (w 0x113a063c0c703b2 0x12141f5827b87b2 0x9ea141c0c700fa 0x31c03e828307d2)) (q (w 0xc8415583a4818f 0xa0e0a783cc84f7 0x2412143c1770691 0x5dc48342a182ee) (w 0xc5e0bb85868567 0x2a721a0c1771289 0x5dc57e434382ee 0x4e0bb8012868b)))) (q (q (q (w 0x22007c177001d 0x5dc5b7400982ee 0xd8e0bb8b568693 0x179a1d2c1770b05) (w 0x5dc33843e982ee 0x100e0bb8c2087d7 0x125220fc1771ac5 0x5dc71b447782ee)) (q (w 0x129e0bb8d96892b 0x18221ddc1770775 0x5dc55144a982ee 0x12b60bb8bd08957) (w 0xfc2027c177009d 0x5dc1fd43f182ee 0x12c60bb8e6687f7 0x37ca25ec1770af1))) (q (q (w 0x5dc31644e582ee 0x14360bb864e89fb 0x192228fc1770c31 0x5dc452452182ee) (w 0x14ee0bb85ac8a47 0x76a1f7c17707dd 0x5dc30e41db82ee 0x12d60bb84b48abb)) (q (w 0x7d22bbc1770eb9 0x5dc48d41f582ee 0xf7e0bb83de8af3 0x24622c1c1771bd1) (w 0x5dc3cb458782ee 0x5660bb81588b4b 0xb0218ec1770639 0xbd417c417782ee))))) (q (q (q (q (w 0x39c07186570bda 0x60c0c487bd047a 0x39e05a813681c7 0x96a09bc27f0641) (w 0x2cbc38e40998132 0x2d405484150ec6 0x96c59488870816 0x18420c1c329064a)) (q (w 0x2ea436042c18ac2 0x11642ad844085eb 0x60c22787ce85f3 0x11645dc84848b4f) (w 0xc7618e84848b5b 0x16de0c185970f9d 0x2a3c205859d10ed 0x96c30883a91652))) (q (q (w 0x16dc40485911032 0x1f3c194832b064a 0xf620c1c5a70306 0x12c3fa4325951a) (w 0xcae25b82e28653 0x46a1ecc29d06c9 0x95a08dc443183e 0x3034027425794a2)) (q (w 0x87e0ef821f194a 0x17aa205c4390bb1 0xe2c3f544b785d6 0x11f4331831a8b3b) (w 0x169e50e83208637 0x2e3a2bac0b50ae9 0x113c3e645b79272 0x172e2cb87cc8b7b)))) (q (q (q (w 0x22fa2e6ca470759 0x1a0a2f1c5ab11d6 0x1e6220bc417148e 0x179e0ad81611ca2) (w 0x15da301c0a3013d 0x60c59645778b6e 0x119418780768c13 0x312c24787e080ef)) (q (w 0x54c224425384a6 0x2420f8cb2861f 0x187621d885a8c33 0x189e08782e10ee5) (w 0x41a314c04b13c9 0x121a083c773016a 0x21ba316c3d50c4e 0x1fd43e4862d0732))) (q (q (w 0x113c3ef843504f2 0x13ec57984508733 0x11141cc8015000e 0x18b6006862707aa) (w 0x18b422882a30d95 0xe6400a800709f6 0xe66006862707aa 0x1a7a301c6030e59)) (q (w 0x18b63fa84b90c72 0xa2c14b815501a9 0x3400a8c6700ea 0x3b2c43782f3000e) (w 0x20c11886270c5a 0x18b631383590fea 0x1dcc23d848710dd 0x18e63fa875102a6))))))) (q (q (w 0x21bc05a82f30d9d 0x18e40a78ecb0ee6 0x1f7c3fa862701aa 0x5463380750462) (w 0x9940418007001a 0x956316839904aa 0x1ce4132c45b0ea1 0xa1449384410cc6)) (w 0x189c3ef8449053a 0x1cb43fa80830462 0x25584aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102985855001),(1,1338782651207984607975840436797446),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,1053922586415644778),(14,571984821889047803272335613998),(18,113812004331655),(19,1058448728514551943),(23,120960775872665),(24,126458401448070),(25,9150517408498885935224),(29,7181131823),(30,139100771770541),(31,1139547611097399503),(32,136905037275306),(33,5030609566527761580877169369702446),(34,96768768655499),(37,1080966727188471920),(38,579425459663898580503449682054),(39,810744151738220686),(40,185),(54,842266599142613106),(55,1139547611097399374),(59,9335038889131766866060),(61,8855279415932480438384),(64,8486434621845811880075),(67,4949452702198146668784348896100498),(68,60),(70,139104395567159),(71,139102717730973),(73,581890458266250536891381235826),(74,1425454),(75,189),(76,5302206534),(77,116560246309013),(79,253974),(82,100067303481398),(83,100066162573343),(85,117570471175457090184601610),(88,3689646084756601061407),(93,76171477306278366437531848),(99,14161666199),(102,8043712748132119044242),(103,119309226369078),(104,9298240006267967209613),(105,100066027593782),(107,139104664527064),(112,8043618172539943247899),(113,19109822904843713711790809726998298653),(114,927825094242844729),(115,265743168031678493),(116,56221839838157080735432850),(117,8120664119),(118,435578046347533668746836626380122755375110),(119,157236269932563),(120,108211921663782136048042022),(121,157236269932555),(123,122407096840672632358789126),(124,4243160996958571937803),(126,7158106903557298151558),(130,1139547609688121532),(131,131951999451191),(132,707150362641645626),(141,66499000662538279307149450),(144,981886983952621703),(145,74962034730071763123576887),(146,16980541660),(147,9150287690829002579996),(148,8523238029752802369582),(149,846820508149536193738285760534),(150,61484137663792735386316477421599547419),(152,66801121378429599340478610),(155,3691307031),(156,157232243359766),(157,19193389082),(158,12215099446),(159,72846525437937515333279914),(160,9150566911256583331915),(162,10552519497145680912406),(172,626470506330039849729427628147),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,8080511661237051899962),(183,873793445264703622),(184,873797843311214726),(187,72846303838287613058605191),(189,4612203994514123972650),(190,120410617634973),(191,107214464712872),(193,67),(194,136905372827849),(195,1116979579207753758),(200,10846928735012546469894),(206,416),(208,819750800968704134),(209,8634008573885799587975),(210,56630755057686),(211,8892172917275381571719),(212,37783175096033157212422223),(213,183632065781839),(214,6863013039924072079495),(215,113644783112542010760650780),(216,98414679777322),(217,833262149740863630),(220,8634112174264918368306),(224,986395533261389979),(225,129207784546474),(226,1053970420540760265),(227,13356005721448724906026),(232,247606446115881703097323814922),(234,1085463729074856075),(236,13892771975),(237,1121525514395836610),(241,4464580488582973030422),(242,9335137998015013798062),(243,1053956124741828779),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(247,131948911910943),(250,121509927714958),(251,6107389983),(253,702645112874147868),(255,8670987648569691218088),(258,1540350375075700767),(259,17780452848008324801493788084679270418),(264,91280651690958681255829546),(267,5503500310),(269,76473302833720013427794067),(271,1058448728514576526),(275,7018293141066930305647750995992602),(276,9298240006267967332527),(277,102266795638815),(278,1540297598517370905),(281,777501304934764180010028122139),(284,102266796474422),(285,4612231017209721708569),(288,56826413428427738337034390),(289,11289668611578937106450),(290,21475287081),(293,102816485367922),(294,9298140883638609731611),(296,102816619585650),(297,56826413297806302484684874),(298,72543629688551633528709232),(299,9335043393282626437235),(300,104576326629737570018746397),(301,428),(302,9150301219222755262584),(304,1819518574713471015),(305,126034796609696959604080660),(306,1080985421301547036),(307,932323747276054583),(309,1103481976277581939),(312,11142968456282010255407),(314,134705007009907),(315,7870322672225898957079418149060642),(317,824239005419749401),(321,788217356501590155),(323,116561924391106),(325,491576),(326,9298212941231439978587),(327,1548344),(328,58830449360938),(336,139101241344153),(337,1892466),(342,1116994974383554617),(343,916146359718113004726369271838),(344,1116995523670302840),(345,139103053611202),(346,136351656951838),(347,139101979762861),(348,995415378242396298),(349,450396249775161375),(350,93469629595694),(351,463903200903553035),(352,134697892724818),(353,1116992773749702686),(359,7505387856700126030729720984199195),(362,4612231017210392797213),(363,253978),(368,1269791),(378,1117025214578606279),(379,450591),(380,1139531114261725298),(388,131951999770736),(389,33798608172834084806772845579677294219875745857570),(391,8855256899034123468823),(392,30239925518358),(393,1558308699163549722),(395,626472621913249611393849704563),(396,21475328056),(397,136355549462588),(398,1139539364089102543),(399,2250768520160596975641),(400,56),(401,131953878859888),(402,14161166451),(403,9335169526511544156275),(404,1080964527627829306),(405,56524034390564292112203926),(410,1769969634775760962),(416,1139532216458084546),(417,136903761952962),(418,119310703411353),(419,63779392602162),(420,76473745632143924931395778),(423,4612203991214515150879),(426,136351656902716),(428,100615985512601),(429,8560329705973458714759),(430,1085463728806281351),(431,69520835587210740887568519),(432,1139531664017686696),(433,626472924366164548418442690754),(434,2621496),(437,132506990616777),(438,16644489368),(444,483357),(445,12175328519691929477130),(448,1085496717511073962),(453,1024059),(454,175929981108279),(455,1053955576194228362),(456,1053962173263995018),(457,56628540203050),(460,1080984316958097520),(461,307042076882518938999410982946),(462,1139547061341495411),(463,6107160605),(465,13624508557),(466,139104932610208),(468,420),(470,183623744045126),(471,486447589735653418),(473,11807051216545395441694),(477,986399382491603098),(480,1117025214175879373),(483,837770146205876281),(484,886437612163849164542370693178),(486,788217906391654539),(487,111834936455217595212906546),(488,120410819158130),(490,120410684416114),(491,113262180835386),(492,21475287065),(493,1396148323769171987),(494,119860928594035),(495,120409543671961),(496,127007485976711),(497,921139219441970303187357696050),(499,83016886444082),(500,9187464956336320036979),(501,98968060395688),(503,8892375600152152965314),(504,13020405913),(505,4612231017210392829981),(507,4612231017211802509372),(508,8486322025807343861928),(509,139101241335961),(510,1745056),(511,1040427732599824519),(512,481935743771099215),(513,8670951612624236003466),(514,131955221250102),(515,203424281813093),(517,9335115471219240435867),(518,188022394601494),(519,1441220608355950647),(520,103372308143979643743551510),(521,188021991850006),(523,2454419177556055469853387006296070),(526,1139547061341700301),(527,842273747646120104),(529,347),(530,120958493810742),(532,9335169526511544508568),(535,8634062628074497925234),(536,1558296054712647706),(537,1558296054712582170),(538,2039922),(541,6912663599),(542,129205704024239),(548,1080963976328511511),(549,2080587798),(550,1058472920723611849),(551,1499250),(552,68312389427989571186147442),(553,8855491084563197567006),(555,626472622134709627167687671923),(558,10552672637127211860092),(559,9298240006267967611082),(560,9335169526510470668403),(561,1139544862318362829),(565,1117027411990839411),(568,950359589014364275),(569,139104395944109),(571,136902218088605),(572,12765628834750780792858),(573,562982392370028573),(574,413),(575,139102717739165),(576,5301854230),(577,134702389682331),(579,139102919475354),(584,12550750362),(585,139102717714585),(586,65893357062023359596052636),(587,1135041810500321395),(588,130307833176253),(589,1859767),(590,15705333875),(595,98967590625448),(596,6936818041063652671602),(597,121510733349058),(598,121509458231453),(600,98967926169768),(602,9187564045424062472386),(603,12683960362),(604,1080966175620202557),(606,76473745654670719161221198),(608,94016633266226),(612,9335174029561348718773),(613,450585),(614,3154460710),(615,7464223873909382567510261274869794),(616,891425031574052344718489354278),(617,16107610289),(620,517946396431958042),(623,136905372328105),(624,33801217365467661710479232388333880489371964375074),(625,1085497260689489976),(626,8892285518812213018793),(627,1116992773951840313),(628,1053969871657287846),(629,614091105900306089425457766568),(630,1117024664621220008),(632,1032479775976032704315389599826),(633,1139513521807401075),(635,69521277926230652866912298),(637,7158178972145177116786),(638,72844680538322124993282214),(640,136354878374003),(646,8671005659119909716103),(649,16980336835),(650,265743168031678486),(651,8670987639222432776239),(652,136351925583930),(655,9335110966519497171059),(656,9335038901778633711769),(657,75264524637602518840967362),(658,76473450412170705508991157),(659,991257),(660,856725237389638863760793190426),(661,72544293987523164351414387),(662,1080994218401956012),(663,4611951758295274070038),(664,623994324019996184319509495980),(666,202317723697256),(669,9187564032779477336240),(672,311),(673,130306021105862),(674,986384536400289931),(675,7343088965789655503642497999257626),(678,124808731189362),(680,28723617905),(681,1085494515534741673),(682,15235440754),(683,1693419988130136120),(684,15235178663),(685,14161436786),(686,1085466478256726191),(687,1693419988130267224),(691,1711436585663037532),(692,76473708761182573486997692),(693,94906506713487256041439262),(694,1711436585663037500),(695,1053956123936522411),(697,1711436585662906428),(698,3758546975),(699,9335137998015014060238),(700,109964183199901),(701,70730646945145091423535298),(704,517973337956999210),(705,136903896088736),(706,87421443293326),(707,8670956122272788218050),(708,134704335569011),(709,4612203964823887077398),(710,15436898419),(713,1117027412326383731),(714,30790016974870),(716,66524144877593),(718,119859250700378),(720,1139542662825287794),(722,626472622171607635959312040051),(723,136353267761230),(724,432),(725,424),(726,1139543212648259785),(729,931005871429744086342015844406),(731,76473450479738995181469877),(734,102262232268854),(736,940939013525403965817992208413),(737,70730278001253119375802483),(738,990912329109028979),(739,986399381619105906),(740,1058470171138973835),(741,127006075732022),(742,6774572423133676802713414434701318),(743,76170997623352613364146330),(750,1134993977985441822),(751,129207314784371),(752,517970588104065103),(753,58829979639878),(754,14698127513),(755,196828017057827),(756,2621500),(757,4026916906),(758,14351864145614343323654),(759,120410415939723),(760,14499438098204019736582),(761,14647012050793696149510),(762,14315123789751604543522),(763,14942159955973048975366),(764,1135020366264647741),(765,15089887040847405711394),(766,1360145915297783846),(767,3449143),(768,6899902034917157068915),(769,131951596797983),(770,3547451),(771,414381198463688733),(772,247613398214215838445227622410),(773,139104396075177),(774,517972787932479526),(775,9150666052577034363022),(776,63779392733266),(777,9298239943588489093232),(778,30239925461017),(780,76471457997162163891142791),(781,50031738830877),(782,1080990361922756655),(783,14499591230488700059682),(784,14794739135668052885538),(785,1058448728514674830),(786,3187043),(787,1080984317495238768),(788,594281947917336527924351811696),(791,916146359718113031114648567858),(792,1824012830304206914),(793,12618090917005437296662),(794,517946396499173407),(795,70730646661362233630933022),(797,1597518),(798,3547439),(799,3186995),(800,1080947481573720153),(801,28790153247),(802,711649014735487006),(803,1085496717980688557),(805,7158178969948368552070),(806,932341340871843987),(808,3547447),(809,991287),(810,9298140916629865332891),(811,481918149437308975),(812,8670902060383414247575),(814,9298194960924032598150),(815,9335169523759611019379),(816,1035908187906162790),(820,8855473083357954695207),(821,1139543210769006752),(822,3547457),(823,75264192555660301204463731),(825,1080944184179867760),(826,702641815480746012),(827,1116972981198831736),(828,626472622134709627167352127603),(829,132506654728361),(832,9334894774494520754291),(834,3514703),(835,3394610782210705539094),(836,932353986195079307),(837,932332544376094855),(838,824256599686324359),(839,6936818032266620067982),(840,13208413754460270772294),(842,199018786078797),(843,129206509101195),(846,3514715),(847,32989308665882),(848,175930249535544),(849,1058466323049701515),(850,175925887426585),(851,50583642456090),(852,517972787932512298),(853,8634058098081557733406),(854,986399379404505203),(855,32989308600346),(856,130306826412147),(857,175930249977885),(858,13872514559911175585817),(860,1024029),(861,563016481593032760),(862,21475827753),(863,1135039612953886941),(864,1117025214578606280),(865,62126165516319),(866,579425459663898567308504809606),(867,1360143716006092842),(869,15705358563),(872,3481969),(873,30790016974879),(874,6936818044912748806259),(875,563016481458978920),(876,3449203),(877,1135037413930401981),(881,986375740105891990),(883,2040035),(886,517946946456313882),(887,14765252761),(888,48384014999583),(890,819742001720664094),(892,1288079524898267165),(893,9335169514413762183283),(896,12765867533777368637466),(897,175929444196377),(898,14020088505352482938909),(899,626472622171607639805522198643),(900,50031738740758),(901,63228093358106),(902,842273747041992818),(906,684627416971264024),(919,70730241049186286936604787),(924,175925820325917),(925,3959676957),(928,6899902032168378056819),(937,113261911728154),(941,128108541304966),(950,121509457936414),(954,481917599077490714),(957,8634112156672665083962),(958,1441288235905368170),(960,819735405792378934),(962,837749804301860922),(964,14942407690241203339330),(965,1310813),(967,927821796849270862),(969,981864992377716826),(973,58639839069350577686233202),(975,4026982425),(977,1116994972370288697),(978,8671005642625087955083),(979,1288149352678916127),(981,1139547609687875765),(984,70730646877534465519370282),(985,108203325485551235583762470),(986,72542264476330953554747414),(987,824246703410585742),(988,103371643899063401802514511),(989,113260302065807),(990,4243233054552609906714),(991,58639839069354977142194310),(992,1116992773749678110),(993,4464630029824718749721),(994,544999334170386520),(995,517964540789874717),(996,1117024661197946937),(997,136349642842136),(1015,2621629),(1019,16980476124),(1022,14698143901),(1027,359),(1030,226503355203613),(1032,1950190587563335711),(1034,385066),(1035,927843788289327160),(1053,8486344547104082747565),(1067,138550948626493),(1084,196819561537571),(1085,138555109113911),(1086,1855621595143307385),(1088,13892935819),(1089,846779546565034131),(1090,1540287703315791951),(1092,1053958323832209555),(1093,3449209),(1094,3088705),(1095,925756),(1097,7158178974346951868550),(1098,4766859013517517274544288597885006),(1099,11806627861685533605918),(1101,1080990368231456839),(1103,3481959),(1104,103371644007166290231492690),(1105,1116979579207491614),(1109,1053928081825701947),(1112,113813010735243),(1113,108203325485551235583762511),(1114,3547423),(1123,166033168457775),(1124,932333094467477639),(1126,166033436925999),(1127,11142887365099633491998),(1129,927827290380279867),(1131,139104596893867),(1132,2629947),(1133,139104396075240),(1134,7490080713748104462364),(1135,1139543212648317130),(1136,100066162573335),(1138,932341340871843994),(1139,102265184829469),(1142,1121530463204606105),(1143,9187564042676088807631),(1144,981868287690743863),(1145,8043618185727237677083),(1146,59487618127104029553023029330987278415),(1147,9335137998015349252265),(1149,4612208486017445126173),(1151,1134987379708313724),(1152,15975330764082246860831),(1156,1139531116141191322),(1157,13873068555994139623514),(1158,837756402579759239),(1160,16980336800),(1161,3481903),(1167,788217906391597191),(1168,113810125013131),(1169,13893189767),(1171,3383607),(1173,2629943),(1174,788217906391621767),(1177,3449175),(1179,396355253806817306),(1181,3088727),(1187,3416445),(1188,3514655),(1189,7637740263871517638790),(1190,932341340804694166),(1192,1747451636638908482),(1194,788217906391629963),(1195,720663361889706131),(1198,986391133402873998),(1199,842260551895662682),(1201,842269348257251467),(1205,569514684466392652439331520646),(1206,3416411),(1210,8597218666330316988586),(1212,9335174030106943537182),(1216,126457260597382),(1218,8633923006042299809964),(1221,157234122448925),(1225,1035947768780996691),(1230,1035930179346415677),(1234,8633787858466026315806),(1236,8486340030308973068315),(1245,68725584125983),(1247,19193389081),(1251,623996742093032377855052742828),(1255,563013731270230072),(1256,8486484158686758821927),(1257,16980336856),(1259,1135037413930401964),(1260,623996742093032377854448730280),(1262,102816753819802),(1266,8633918497494601515146),(1267,9298275992726473170974),(1269,7158129430352400441490),(1272,3416435),(1274,828762947891413043),(1276,113810661818503),(1278,596757829582484920745732735145),(1279,68723436568618),(1280,8633913992245169733770),(1281,986391134678106271),(1282,21475860539),(1287,136349642858551),(1291,990912328639144095),(1293,14020088512500852293692),(1295,927821796849270897),(1296,113813010899103),(1299,129207784136843),(1300,129207314800782),(1301,129207784038539),(1306,1139543212648317098),(1311,20268302378),(1314,136352528539703),(1318,30226503171629349320540166),(1319,1558308699096301594),(1322,139100838338653),(1323,990912328639144083),(1324,3481963),(1328,1139531663749259406),(1329,96218677321870),(1330,9335137963375833579550),(1331,8633913992245169840270),(1332,11585073225236054728730),(1334,3416427),(1337,20268277807),(1340,1080977170065604742),(1341,14698438810),(1344,1117013668095656095),(1345,1058466323049865370),(1346,1040455772025438313),(1348,132503030800430),(1351,3449191),(1360,120410617782426),(1365,932356186829086879),(1366,131955221053470),(1367,157235464626201),(1371,810742502202261534),(1384,37783396497499936803749944),(1386,102815008759955),(1387,129207314800838),(1388,139104597270716),(1389,136351656902713),(1394,126458535731405),(1398,175930249510941),(1399,986391685037965471),(1402,13356005721448725102666),(1405,1135039612953886924),(1410,9335151511563212128460),(1412,134702725243050),(1414,13892804747),(1415,1139539913509298381),(1421,1058448728716075162),(1427,15089999657227509891106),(1428,3514711),(1431,14496817305),(1432,104576695564619044209549341),(1440,1802329),(1441,15906570445),(1446,1396146674501828639),(1449,972878685253345430),(1456,981886983818403975),(1458,1139531665762771132),(1462,1135039612953878729),(1472,129207784521837),(1474,1139544860908806301),(1475,130306826453197),(1479,1139543212648267957),(1480,175930250043445),(1484,139104060399804),(1492,132506990485703),(1495,130305953980587),(1496,1085496717980950733),(1498,19193585695),(1507,126458401513674),(1509,139104597270589),(1513,8670987639222433071242),(1516,8670987648569691291822),(1517,129207784562827),(1519,93696068076206599713513494),(1526,1058448729185902765),(1527,1288079525166899231),(1528,1135039612953886923),(1536,113812943519879),(1537,1540294300586934294),(1540,60487216347533177735584826015986638892),(1541,986403780672577695),(1542,102816485294234),(1544,1139540462862295197),(1545,1058449279075868826),(1548,8486322025257252274310),(1549,896312544523829383),(1553,8633913992795529773222),(1555,87421711761550),(1557,120411087610010),(1558,113812742463647),(1559,542281213413427157804422217866),(1562,102816753819818),(1564,6899902026121131114550),(1565,8670987648019868237962),(1566,8486434619096563007647),(1567,128106997825735),(1573,103366643761299),(1575,157236269932573),(1582,7158183480144327598234),(1584,1135011021960085660),(1587,873796744135131270),(1588,101716571013289),(1591,7158124910807975280774),(1592,113812541137055),(1595,2089335797133173826439968242941962),(1597,544759813427198308464242081834),(1598,13651113095329869160503),(1599,129206173646957),(1601,11437499272096421175334),(1602,6862977020473640075402),(1605,136355549659256),(1607,986404327542382734),(1608,139104395583661),(1609,1139539913509036205),(1614,9298244509316563935374),(1615,16711409817),(1618,842269349196808334),(1619,131955221282874),(1621,8634062630277010899082),(1623,9335151511563211866284),(1627,71032730812578761746538634),(1628,752189109372567687),(1630,1058470170803527855),(1634,1135028616763613340),(1640,1657391190910009447),(1645,136905372336297),(1646,21475827767),(1650,132506721837225),(1651,1139544862318485692),(1652,8633913996085943459883),(1654,1116994972370542650),(1657,9150269687976908865625),(1658,132503836164269),(1661,8634058125027780444298),(1663,6899911046515867771027),(1665,58639839069350577686372486),(1669,8634067138824709456076),(1672,128657693171867),(1674,13208386729564038815782),(1675,8892384588107202551974),(1676,130305752514731),(1680,824246703410618515),(1681,579425459663898580501503492230),(1685,136353267253361),(1687,2028374673607142817089751238328326),(1688,113812943659143),(1689,58639654547857848767987850),(1691,932341339932188702),(1692,113811198763143),(1696,6789226075725204021383),(1697,1116991675178483832),(1698,824246153319178382),(1700,129207314800775),(1703,8043492070650799120522),(1704,103366643605651),(1705,139104396075184),(1711,1062978719843836079),(1718,1135007722015465502),(1719,66800641758581733673123996),(1722,12618117945200270843926),(1729,1035941174596657182),(1732,11437499272096421175318),(1733,1139513522210095258),(1735,824246153117777944),(1736,810742502202212376),(1738,846779546028318867),(1740,927840490828922958),(1741,8486430115490425069607),(1747,70729023428980979902242951),(1750,837756402310529047),(1753,1630433370859986986),(1764,13490184345),(1766,25569501243),(1768,1058470171944280203),(1769,720663362091032723),(1772,1058466873409659027),(1775,16979828889),(1779,1058466322848276639),(1781,1139543211708489904),(1786,139104932307097),(1788,136905372541104),(1789,27649843225),(1792,4125806661722910743014263376384913609589063714),(1794,11142315362309506523183),(1797,13651108587333000847410),(1800,16107577391),(1804,16979845277),(1809,1116992773615460380),(1810,9298001285247925452954),(1811,932341891634348167),(1815,76170997447705630625464474),(1817,4612167953620597465117),(1834,6973711525362110013470),(1835,8855491110951476633678),(1837,1139540462795194525),(1838,1080962878159519856),(1839,9335137972723561955484),(1845,9150639005135377129515),(1846,8855491099955487432747),(1848,138554572914812),(1851,9298240005716868702286),(1853,71032730817082911062605962),(1854,4243161012901758885910),(1856,9298212957725321977899),(1863,986388934446801043),(1871,76170813065823939258712152),(1873,8043618171438351753274),(1875,86447494243346119558103164),(1880,8707921662516351344815),(1884,1414224295265525810),(1886,1085468127255666827),(1887,594280737700078172957720911960),(1892,581900129672843494267743715462),(1893,1139531116342124698),(1894,626456299680560257235109888134),(1895,120410416210059),(1897,9150427321111833264248),(1898,203417369329699),(1901,11142887346400217391128),(1902,86444025931174699101544507),(1904,74962293200719308108980422),(1907,1085468127255675049),(1911,109412029908202684592807978),(1913,87421711728782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc2c883f310d9 0x111c22d84870ea2 0x20c31387f50882 0x216a12ac2550732) (w 0x121c18a425384a6 0x185439680d5025e 0x1dcc3ef86d518d2 0x1d42097ce5d129a)) (q (w 0x111c1cc82d502fa 0x94a16ac86f14ae 0x175416a886d0b1e 0x1d4118812f05b2) (w 0x11141b787df14ae 0x2a0c29588630492 0x189c1cc8aa1049e 0x954003800d18ce))) (q (q (w 0x21b203ac0150106 0x7f416a83f90b1e 0x5cc6ca81d30d02 0x95412787df00ea) (w 0x81a03ac3990106 0x914106820f0532 0x11f433188490642 0x2540c185ab1226)) (q (w 0x1a4541886300ea 0x20c12a824f0fbe 0x180c3b940758c4e 0xe643f786d4825f) (w 0x93c124847d0cc6 0x244c51f420784aa 0x6fc0ef820d8b56 0x3403a8cab040e)))) (q (q (q (w 0x81e12a86270106 0x216c2c883930fbd 0x6fc58d858f012a 0x94e313820705d2) (w 0xa0630682810825 0xa041a583b11135 0xdbc22283c30a9e 0x6741488b2913e2)) (q (w 0x163c42d848f04b6 0x94c43186290fbe 0xba40df8399001a 0x1dca129c627040e) (w 0x74c09482818c86 0xe64313820905d2 0x1f7a16ac2070fbe 0x163c23542818502))) (q (q (w 0xe4e03a824907ea 0x110c1d883570955 0x22221f9c627002a 0x340a1fcc07d129a) (w 0x1c16a894d04ea 0xfe452b8399002a 0x189c14083f30706 0xb541c989e485ab)) (q (w 0xfcc1c183f914ae 0xe64313800d0502 0xbec3028eb88503 0x1ac443786df0a0e) (w 0xa1c1a0854f0ea2 0x39ec226848d0776 0xf0c1cc87f5001a 0x54313843707a6))))) (q (q (q (q (w 0xd0601d886285ab 0xe643fa823d05aa 0x38c1324393812a 0x1f7c14087f50bfa) (w 0x218c04a88490f42 0xe6454185ab1226 0x18a2071c1830c4e 0x165c0714265849e)) (q (w 0x996006826481c7 0x1104132845b0645 0x1102140c6271506 0x38e12d862701c6) (w 0x142c2df85db10dd 0x110c2b0836f09f2 0x38c1e18393068e 0x195c2d582eb14b2))) (q (q (w 0x8f431388631cda 0x38e04a83990fea 0x38c6ec82d51505 0xe643fa823d0c4e) (w 0x1644309886c81c7 0x29644f8813b025a 0x67430883231292 0x1dcc247825b0b56)) (q (w 0x1cec3a8412d90b6 0x37641c1845f08ca 0xca42c6812d10c6 0xf0c1cc85970096) (w 0x1f4313894d0ee6 0xb5617b87de825b 0x189c4a68773025a 0x28a4444412d80fa)))) (q (q (q (w 0x4b4006800700c6 0xd1c04b8aee868f 0x38c30e43478106 0x38e1a3812d012a) (w 0x1f7a1c9c3410129 0x39ec071858d0b2e 0x1fd4096800d0726 0x832071c399068e)) (q (w 0x38c54180951cda 0x604188412d8c4e 0x2534030809d1402 0x189c0718a83001a) (w 0xe643fa823d025a 0x162a184c309025b 0x1cb4050c29d0142 0xe6418480850122))) (q (q (w 0x95409687730fea 0x189c0718ecb10de 0x1d4439d87f484ab 0x4b6096877304aa) (w 0x4b43ef80e30501 0xa2c12987c8825b 0xe6417282eb04ea 0x38c541826514ae)) (q (w 0x216a129c12d0c4e 0xb9c0df858f0d52 0x92413a83f508d6 0x2a0c431825300ea) (w 0x11141b78a570732 0x1d631380e3025a 0x295c1fa8487092d 0x81c04183990c4e)))))) (q (q (q (q (q (w 0x38e31382e50492 0x244712845914ad 0x2141398aaf0e5a 0x38c3b98481013a) (w 0x1d4414825b1292 0x82451f40858c4e 0x244c5398a028123 0x252042c0850b56)) (q (w 0x1d40068085185e 0x7bc3b940858c4e 0x4b63138b1b012a 0x4b413281070fbd) (w 0xc3c10b412d8c4e 0x824025801d1136 0xe64006800700ce 0x189c0a380750786))) (q (q (w 0x7e40428c8f00fa 0x76071812d1406 0x9d43ef8a17020d 0x7404182071126) (w 0x3400a800701c6 0x1794191401d8732 0x2160978075803a 0x38e05c8153028d)) (q (w 0x544083c01d0645 0x1ed2096c0851d1e 0x189c0a88147013a 0x743fa812d00ea) (w 0x7608380850732 0x7441c870b089d 0x54c3c580e301ba 0x21622386ee80eb)))) (q (q (q (w 0x2934312818f01e1 0x1824151885b12a2 0x10cc23c837506e2 0x16ac1e2869d113e) (w 0x20a43e386a704b6 0x20e442487a100d2 0x1c03d87f501ba 0x38c07d8751003a)) (q (w 0x60c04280750fbe 0xdbc63f870480eb 0x181c0df8e6d0dee 0x37441c86af08fa) (w 0x2543fa82fb003a 0x1d432682a110de 0x1c03d801502a6 0x21407180fb0ea2))) (q (q (w 0xaac2c8886c80eb 0x198c3a8873901c7 0x54469040f188fa 0x41e14e873881f7) (w 0x1cb2096c4cb0fbd 0x11f4331807507b2 0x4bc07d87de825f 0x3ec078872c81f7)) (q (w 0x198c08340f180ea 0x1d4403a872d08fa 0x3c607887df01f6 0x1e7c14580e30fbd) (w 0x1d439682e505d6 0x38e07887f5021a 0x1c07188930259 0x1d4396800d002a))))) (q (q (q (q (w 0x122203ac0f10fea 0x26ec3b940e383ea 0x1fd400e883900ea 0x12c0f7809481e3) (w 0x3c603a877301e2 0x5400381031d99 0xaec04a40fb801a 0x7dc41c41038306)) (q (w 0x1fd400e80750ee6 0xb54078886f01f6 0x20e2078c0750ee6 0x740788751073e) (w 0x112a078c0750ee6 0x60c3c440fb816a 0x4be0c185f2825b 0x18c20f7c1830bed))) (q (q (w 0x60c4a841f58306 0x81e0c1833483f3 0x17c2129c1830bd9 0x60c63b42558306) (w 0x2ae0c180aa84cb 0x240207bc18301ed 0x60c05842738306 0x9d60c182ba8163)) (q (w 0xa076c18301d9 0x4d407040038306 0x60e289852081c3 0x173a140cda71845) (w 0x225410f42a19926 0xb561c587788577 0x4ec2f482cd0121 0x16a44a4866d0c7a)))) (q (q (q (w 0xd5c34442cd84b6 0x3458686ac85f7 0x222184c44f070a 0x1f5c081430f90ae) (w 0x103c43341038efe 0xc4643487dd0fe6 0x3b3c00882fb0955 0xc8e1c2844285f7)) (q (w 0x40e04f80b50205 0x40c3af82670edd 0xc8c17d8ecf0612 0x1dba081c5ef00ae) (w 0x22c408142678876 0x27c3bc4103870a 0x7e612981f885f7 0x155a184c8071a29))) (q (q (w 0xf7a191c29f17be 0x21f443a433582a6 0xdc62ce883e868f 0xc8418082a90be9) (w 0x11f43318b910112 0x1424d8cb6870b 0x15ac3b4439380be 0xd8423787a70ec2)) (q (w 0x16a430288b50462 0xe6402882948733 0x1e9c23681328733 0xa5c136826f0766) (w 0x1fa41df832884df 0x16a445a845d13fe 0x34413782950462 0x48400483990a62))))))) (q (q (q (q (q (q (w 0x75c0df858d00b6 0x11f433180050806 0x17c2cb85a9116a 0x3461c980210336) (w 0x5d4090c05101d1 0x1c010819b01a2 0x36b431940d18726 0x1a843f587e90fe2)) (q (w 0x198c45a8b291d4e 0x75e23e85a904b6 0xa5c3d181b10529 0x35b42b641b183ae) (w 0x6c41f888570f4e 0x11f437b859108ba 0x14f428585a9116a 0x6fc10a80d10aee))) (q (q (w 0x2c002858d0806 0x165c02f805b0336 0x34622780210726 0x1ca439081ab0d59) (w 0x27c09d80a301ba 0x96c34285a9116a 0x435a8e9e8147 0x1c443bb81871146)) (q (w 0x1c22d83f10146 0x28e23e86e90016 0x360c1a689a90275 0x262c3a24187875a) (w 0xdbc0c387e90ece 0x1a14051890d0d5a 0x1c2d4825b116a 0xb4c14b89f48147)))) (q (q (q (w 0x28c06841878632 0x17c22785970b22 0xcac00440a380b6 0x66c0d38ee709fa) (w 0x31a45f68008834f 0x87401081a709a6 0x6ae0cd80a303be 0x116437d82db0881)) (q (w 0x16442c68229064a 0x134c0d58597052a 0x77c227821d034e 0x1c01080d10146) (w 0x6dc02740218336 0x882051c22101d2 0x1464280a309a6 0x1c0cd80210c46))) (q (q (w 0xb61b3802c81a3 0x16a40d888b51d4d 0xcfc0168655029a 0x165c11181bf067a) (w 0x84311844f0b22 0x842cb835f0336 0x13fc360402d8336 0xc3a074c3b51802)) (q (w 0x2c01681a787e2 0x188c2cb859101d2 0x840cd822301a2 0x28c11180e90b6e) (w 0x165c2c68005190a 0x1c068844f0b22 0xb60cd80210c46 0x1b02074c459171d))))) (q (q (q (q (w 0x12142e284ff06d6 0xb42c885970446 0x344227819b0042 0x6ac22d830e8357) (w 0x28c068802d01d2 0x143118c85000e 0x3b2016c19b0042 0x21543d68139054e)) (q (w 0xe2c17787790e66 0x22d40448321078e 0x6423e85a90cc6 0x1ccc15588748147) (w 0x31404e80a281a3 0x84311802d0182 0xb2c63d40a38336 0x112c2b08d191216))) (q (q (w 0x228c2eb85d90e12 0x22419082eb0f46 0x6fc237847d0dd2 0x2ca40a2812a81db) (w 0x4ae2d4825b116a 0x25c2eb85890882 0x3b40d68597000e 0x31406080a30b22)) (q (w 0x188c0168223013a 0x4aa0d5c19b0042 0x3b42cb81ab08b2 0x31406080a30b22) (w 0x188c111802d013a 0xa41db819b0042 0x862278021005a 0x15c4045823704c5)))) (q (q (q (w 0x81c30f82ed054a 0xb60c8862b04aa 0x22e34f827d0895 0x183a051ccb91295) (w 0x1d92060c4c30b1e 0x3b604e80b5029a 0xa2407680dd09b1 0x8f40df81810a82)) (q (w 0x14dc28140ed82ca 0x3042618a010442 0x3b4197832d066e 0x1e04151816502d2) (w 0xbcc56840c18f0a 0x237c47f8563148a 0x140c285881b098a 0x287a076c169065e))) (q (q (w 0x3622095c0b51a6e 0x4ac2c78541148a 0x345a095c7850ce6 0x130c2c7812b01da) (w 0x5a40608219042a 0x9e40b28785065a 0x3045e981ec8183 0x3060b2832f02d2)) (q (w 0x59406085970fa1 0x13b426140c18546 0x3b60ef88df0342 0x18ea095c4470d0d) (w 0x4ac608850b075e 0x191400b83cb016a 0x163c07681bf0f02 0xcb4197859702ea)))))) (q (q (q (q (q (w 0x3040b48165066e 0x362c06e82c70212 0x7a415182090086 0x165c0ba858f01da) (w 0xcdc196832f0182 0x4ae0bc816902ca 0x10c09585130239 0x7a41048d8b0546)) (q (w 0x5d42c780ed02f2 0xcdc196832f0b2e 0x4ae060816902ca 0x10c3228a450da5) (w 0x82409582310496 0x5e42c780ed03d2 0xcb419b816902ea 0x165c3c08165065e))) (q (q (w 0x4c467940ed8182 0x78c33c8b05082a 0x131426b81bb016a 0x10c26186450196) (w 0x5a4104843d032e 0x206c3c08339065a 0x32e0bf833b08d6 0x1b340c08a850a69)) (q (w 0x142c339847d099a 0x25418b850311be 0x29141e588d70196 0x5a40df82a308d6) (w 0x304197833b065a 0x165c3c081650f26 0x594289858f01da 0x29ec06e80fa8197)))) (q (q (q (w 0x302c32285970f02 0x59419783310182 0x300c49d85568183 0x19d40aa848b082a) (w 0x8ec38f8a4511f6 0x206c1e580b50ac6 0x32c47f81650b1e 0x165c3c080c10f26)) (q (w 0x4ae522855681db 0x1c7a076c0ed0545 0x163c40d823b010a 0x203a042c7810796) (w 0x251c27885671702 0x1bac0954131865e 0x5a420a80850262 0xf2c2c7881b0ac6))) (q (q (w 0x1c7c0a9848b0f02 0xf2c2c7881b0476 0x1d943c088ff0f26 0x59406082a301da) (w 0x832042c0cb0b2e 0x18ec0b240c1837e 0x4ec06e8a7a8197 0x3b612d89490c8a)) (q (w 0x1aba095c1c114f5 0x374080867505e2 0x6fc605878514f6 0x4c60b2832f0662) (w 0x3b20bfc0dd0275 0x262076c1650262 0x10b410b4099869a 0x51c04e834d0132))))) (q (q (q (q (w 0x37407a876502a2 0x4c633082f30d5e 0x5c0d0c3730131 0x3040768793087a) (w 0x21433080cb02ca 0x96c4a48edc8357 0x4c440e8e190f0a 0x6ac3c2861b0cea)) (q (w 0x21406580ed0f26 0x54042c1bf02ca 0x29a446c838c8197 0x1d5c093875081db) (w 0x4c60c08288824f 0x1bb20d5ca010129 0x48c43a41ad90ae 0x6c607886728247))) (q (q (w 0xdea0dbc66d0b51 0xe32097c12f0cfa 0xdc14841bb85d6 0x89404a4035806a) (w 0x74e0e980948383 0x2520ebcca50129 0xbcc3cf41e38cf6 0x81e601883c83db)) (q (w 0x20b2106c21f0129 0x219c3bb8875069e 0xc8c206421f907a 0x88e44585ff1266) (w 0x4ea11bcbb50c2e 0x137c04a423b806a 0x98e65e809484ab 0x8da137c66719b9)))) (q (q (q (w 0x88c1034237816a 0x9bc41e42079266 0x81e05a8e7d040e 0x19ca111c30b0bd1) (w 0x89441d401d803a 0x9be3c68274844b 0x1de43b883cb0351 0x1f520d4c9a50ed2)) (q (w 0x17a213ec7dd069e 0x56c10542918606 0x39a165c15d054f 0x1f543a3883d053e) (w 0xb4e14f851481cf 0xb0a18bc29f0ae9 0xbdc15a432385e6 0xca65da87e2864b))) (q (q (w 0x27e04f80b50455 0x1fca115c3230ef1 0x1fac3f487f10342 0xcae15587388647) (w 0x172a19cc0f50a31 0x1fe42d4866d19ba 0xd9e3d1832086bf 0xfc20fbc1f706bd)) (q (w 0xfc4391436b903a 0xab435d87fa86f7 0xfc467643938ff2 0x2814446855e8733) (w 0xe7e2b18539098a 0xe7c2858dcd0ad9 0x39a1cfc56305e6 0x200c103841b06f6)))))))) (q (q (q (q (q (q (q (w 0x165c3ea883d0fd6 0x1f8a073c2a303ee 0x7de42887a90162 0x81e25084a30a69) (w 0x9d21bdc2cd0129 0xeee42883b38f52 0x162a1e2c8f71a85 0xd1424243c7816a)) (q (w 0x1d5423d887487a7 0x3b21efc45b08b2 0x1fec3f2875701be 0x17a433289471436) (w 0x111c22d845910ae 0x11cc5c783c487e7 0x1cc41f88754878b 0xf1443a80a10a5e))) (q (q (w 0x2d411e809507be 0x4ac3fc87e30776 0xc5c3e640a1826a 0xc5e07385970142) (w 0xf1609585a50909 0x1cf471183c70ead 0x37c0768424878f 0x18d2076c857078e)) (q (w 0x3b41f8813d15b6 0x2841f98317078a 0x165c09a80e70256 0x3b60fb87f88143) (w 0x1fd43e682ad0d85 0x34e09e80d28257 0x4ac06980b505a5 0xa8c2cb80a101da)))) (q (q (q (w 0x3b646980888143 0x4962e183ed0249 0x28407384611a16 0xab44c58e228257) (w 0x7de410826e826b 0xb42137c38b10e9 0xe2c43441c98392 0xbc40458738855b)) (q (w 0x22e23e866301be 0x4ae07384590255 0xb5c1f880df0ead 0xd140ab42d38e66) (w 0x40c08d837d062f 0xa2c4a481348237 0x215c09ac59704b6 0xbdc09e412b8256))) (q (q (w 0x4ae2cb812b078b 0x4ac09a83d70971 0xf7c1df88d287bf 0xf1409581350972) (w 0xc72095c2a30b2e 0xfc47114135819e 0x2d4045851515b6 0x144c095835f026a)) (q (w 0xa8c050859701ce 0x105411b87f8826b 0x2db42558485019e 0x18ec07381350142) (w 0x8de2cb812b0756 0x2d4142892b0631 0x37c49b431d95b6 0xdf41d883c70696))))) (q (q (q (q (w 0x105442b831d068a 0x12140678237047a 0x4d40508b6d0956 0x4ac1d5863b01ce) (w 0x249c1a3431d8b2e 0x2b6c05a82850b16 0x8dc11e831d07e2 0x2db42558485019e)) (q (w 0xeac05080e70c76 0x39e2cb81350256 0x165c09a813d061d 0x1fd41fb87fa8257) (w 0x215c04587f90fe6 0xe641c94237824e 0x39c09582370fce 0x8de05081350b2e))) (q (q (w 0x48e3e4829f0245 0x4ac05a82370a2a 0x28409a859701ce 0x39e09183208143) (w 0x1ec2050c0a10545 0x194c3fc412389ee 0x4d61bc87548257 0x26211bc6530fb5)) (q (w 0x18fc1c2431d86de 0x1b9460483e2868f 0xbb417785fb0d92 0x1cc21afc3a90db2) (w 0xbc43aa8ddf137e 0x96c4a480890ff2 0xfc4394437d90ea 0xedc15c43858e9a)))) (q (q (q (w 0x176410a85ad1752 0x78428d8d530ad2 0x1c1c51a88df012e 0x1cca0f0c0a10b1a) (w 0x207442b83f10a4e 0xdf40f080890573 0x118422c83d283c3 0x25241c9c3f10f4e)) (q (w 0xe661b387e704b6 0x6921e2c80b0709 0x12cc0c885a30036 0x6e247834d0c1a) (w 0x3b8403b810302e1 0x3b9c01883a31b22 0x68c0f38485178e 0x11bc315801b0e42))) (q (q (w 0x1c4c38787190c3e 0x2a3c38f872b0e4a 0x324410483c50752 0x377c3a183928037) (w 0x28412d89490036 0xa7c15582a906f6 0xc8417782ed05e2 0x2241cc81e106fa)) (q (w 0xa2c15582d28037 0x6c3fd881d0572 0x7cc1cd401b86fa 0x78615282a919a2) (w 0x11f436681e78642 0x1fd43c187ed0573 0x2843f8837d0036 0x9d469742d389de)))))) (q (q (q (q (q (w 0xa941548cd10a22 0x1fb423e86cd053e 0xf2400f83210f06 0xb4c3f9877b0f66) (w 0xdf43f887f50112 0x2841d48a8f0036 0x1c4c0f08728854b 0xb4e155872d0e4a)) (q (w 0x202c3a6851f0925 0x1cdc3a481e086f7 0x334440943938972 0x11fc2ec851f0a16) (w 0xdec1c9846f02aa 0xdee17584ef05a6 0x11f436682f10642 0x28400d837d0112))) (q (q (w 0x15843e24399854a 0x142c28785db025a 0x7ec668816b08de 0x1cb439287130e52) (w 0x9d40c8412d8e56 0x187c348801f0c56 0x1cdc3a4848f0f66 0x2a3c25c899d0e9e)) (q (w 0x377c154829f0752 0x1b3415582a9025a 0xbb417882eb08fa 0xe64044832105de) (w 0x28400d837d054a 0x215415c8860854b 0x224277886f0f5a 0x6c15280a106fa)))) (q (q (q (w 0x18ac13881908733 0x18f414f82a90c3e 0x7c3d688550b52 0xc843fd82ef05da) (w 0x21a424786910f66 0x21bc1d48a8f10c2 0x28415283990112 0x274a00dc01b06fa)) (q (w 0x397c2b4401f8b0e 0xd9a074c5ad01d2 0x16ec3f38191834e 0x6e00d838b0036) (w 0x142410a8c3f0a7d 0x9c61c18a2915ae 0x111c152cb41073d 0x281433289470ae6))) (q (q (w 0x16f21bec2f30ac6 0x113c19c439999ba 0x223a19cc7eb0036 0x113c47941e783ce) (w 0xce407a883d0ca6 0x6c1cc43398036 0xe6623e86630ff2 0x96c4a4844f0651)) (q (w 0x1cf405a85148653 0x81409e439b9c46 0x1164227839b090a 0x37400d84870786) (w 0x81612d8b2901be 0x1ccc22083c30459 0x8143ab83f108b6 0x96c59480df14f6))))) (q (q (q (q (w 0xce406e83990652 0x1b0200dc2d70036 0x81628d88db06d2 0x7a0d1c1a30129) (w 0x2ec1da401f95ca 0xdc09740bb993a 0x2cc01bc3ad072a 0x6c1c58398825f)) (q (w 0x18cc05984168037 0x25242f0834d01de 0x1cca077c25b1652 0xb2c139422d86d6) (w 0x164400d43298c7a 0xde34280368673 0x21821b5c3290b51 0x2e1c2e9439593fe))) (q (q (w 0x153c2b083c3160a 0xe6e24783998a96 0x30621cfc1cd0e9d 0xa221d1c3b91836) (w 0x27421d6c4811b36 0x2541d6828917b2 0xee621d87f0875b 0x1fc43f586330fd1)) (q (w 0xf2622d843e878f 0x3d406f88030e86 0x3ec197833101ba 0x28c53340df8fce) (w 0x28e47280610c9a 0x1264728c3d0092 0x3d632687a51295 0xf9405b80af0b99)))) (q (q (q (w 0x31f4319834d0bc2 0x44c1c486ac815f 0xccc284400d801a 0x2c0088085065e) (w 0x288404a40fb802a 0x1c3c2e087228227 0x6be0d787548713 0xf1a1e9c0dd0e15)) (q (w 0x1afa1efc71b0152 0x23bc291848509ba 0xfb6014814a87cb 0x2520c9c1930129) (w 0x66c04a41df83be 0x17e02f80948337 0x2520cfc19f0129 0x16c04a4195832a))) (q (q (w 0x19e104806680b7 0x252031c20900c5 0x88404a421d843a 0x7a610481e88443) (w 0x2520eec1dd0129 0x86404a405580aa 0x16602c80948433 0x252030c0610129)) (q (w 0x65c04a4215842a 0x84e1098094832f 0x2521f9ca670129 0x2aac04a43f994c2) (w 0x103653180948807 0x252207cc2d0129 0x180404a441398de 0x10966388094882f))))))) (q (q (q (q (q (q (w 0x252216c92d0129 0x27ac04a44339922 0x10f66348094886f 0x25221fccb70129) (w 0x6cc04a444d8c46 0x11602280948367 0x25222dcd370129 0x253404a445f9a06)) (q (w 0x11ae699809488cb 0x252236cd410129 0x1b1404a44739a72 0xa06140809488f3) (w 0x233a23dceb10129 0x8245ec447f8412 0x124e7738094891b 0x25224bc9550129))) (q (q (w 0x8240f244a38f7e 0x130e75e809483cb 0x252266cdd10129 0x258c04a44d79d92) (w 0x13b667f809489bf 0x2792254c4a90129 0x25d404a44f18412 0x13e6104856e89ef)) (q (w 0x25227fc96b0129 0x304c04a404f809e 0x141e58d80948a07 0x252150c2a10129) (w 0x239404a41d583aa 0x144610489848a1f 0x252052c0a50129 0x357c04a404b8096)))) (q (q (q (w 0x14562e480948a27 0x2521aec35d0129 0x13f404a45198aa6 0x148632c809489fb) (w 0x252297c55d0129 0x82419342bb8576 0xf861f08094864f 0x252298cc3d0129)) (q (w 0x20404a40938126 0xf361e680948103 0x252114c2290129 0x389c04a45359c5e) (w 0x9e01380948a6f 0x252279c4f30129 0x4fc04a415982b2 0xac61588094827f))) (q (q (w 0x252019c0330129 0xa0c04a45418c96 0x89611280948507 0x2522a9c79b0129) (w 0x5dc04a45578f4a 0xffe1ff809482ef 0x2522aec94b0129 0x339404a40438086)) (q (w 0x30610480c08abf 0x2522b3c91f0129 0x379c04a40218042 0x82610483ac8adb) (w 0x252051c0a30129 0x3d404a427184e2 0xe8e1d1809481eb 0x252024c0490129))))) (q (q (q (q (w 0x4406540958a8a 0xf4c0a340cb8016 0xf4e1c48732875b 0x10a2102c205081d) (w 0x11d2214c08f07e2 0x12241fe83c10b0e 0xfec50743c18916 0x6c3bb881b0642)) (q (w 0x1fe413783fd8ca6 0x3f461d44758ca6 0x3f60a786e3028e 0x10b407e80b9143d) (w 0x1e6470040b9829e 0xee411e82ef118e 0x223c122832104be 0x16a431e847d0cc6))) (q (q (w 0x152a07ec3a90db2 0x94a252c4a5093e 0x9dc15f83db016e 0x2d40a242bf8512) (w 0xfec0aa801f0ec2 0x22d4190829d0e36 0x11d407d83a50b52 0x37245f7856a803f)) (q (w 0xacc22c870f0e8e 0x224178848508de 0x22d411e8321053a 0x7c1a185a90c0a) (w 0x163407d8475161e 0x1c420a2cca7003f 0xbc45da87351bea 0x22d4190829d0112)))) (q (q (q (w 0xefc07645458b52 0x9e42ab858d0172 0x11bc08240b981f6 0xbc405c870f011e) (w 0xc8414e808905d6 0x54c216408f8a8a 0x6c4190829d0e5a 0x51404785450aae)) (q (w 0x7e23a8279003e 0x10d2047c3430909 0x1d8200fc475003e 0x2e63c187ed04ea) (w 0x16ec2cd84ef01f9 0x11d41d486d9094a 0x1e8413a8772820b 0x2e411e84a5020a))) (q (q (w 0x41600f83a90db2 0x1b64252859b01f9 0x109c5a941458752 0xa5c14e809d0e5a) (w 0x5143348c830512 0x9e408283b9047a 0x16a432885bb09de 0x11d421a8475003e)) (q (w 0x22d41c5845c803f 0xe2c07e41058b52 0xea436c84a50b36 0x132c38d4145847a) (w 0x154222ec3f10363 0x1fec3fa87610c86 0x1eb40584551803e 0x1b64252838b0ef2)))))) (q (q (q (q (q (w 0x7c2a8823d0752 0xa7464f871a8aa3 0x154423a83210ad7 0xa7464f87328adf) (w 0x15bc2b8c38b0642 0x7e00f84750aa2 0x1de22a8c15108ed 0x15be2d488b5176a)) (q (w 0x17a22b9ca050ef1 0x10d423a457590ae 0x2c3c25e401f803e 0x12f42b745878756) (w 0x15be1d58bb101f6 0x15ba2c3c0fb0b0d 0x16342c381050716 0x3e2082c475003e))) (q (q (w 0xf6c05b82530396 0x62c641828904ee 0x18f43d68861107e 0x8f425285a90ca2) (w 0xe2c05bc3a90db2 0xdfc23d853c81f3 0x7fc6fc42538a3a 0xeac31d82550a46)) (q (w 0x38622e80e083ff 0x1fac05a83cb0d0e 0x121408284470ec2 0xeac31d82530686) (w 0x11d400f858d03fe 0x7645b0868a820b 0x15442078cc51302 0x12f42c681ff020a)))) (q (q (q (w 0x18ec1298343090a 0x10d400f84750756 0x3e405c410588ea 0x123423a801f0b0e) (w 0x1cfa0ecc1050b1a 0xe220ffc7fb0d72 0x1bdc302869d03da 0x327c23e85a904b6)) (q (w 0x7642a881ff016e 0x18ec2c68587091a 0x11d400f81050756 0x339a05bc475086a) (w 0x2a2425882eb0afe 0x28d40df8d5305a2 0x146c0c28348820b 0x19820c2c0fb1762))) (q (q (w 0x7660a7842d1ba6 0x1ccc14e831f0d49 0x7b623e86630ef2 0x1de40c582bf0d41) (w 0x11f433187590ede 0x62e2d486510c7a 0x10ac0c580b50411 0x7c0f285a90ca2)) (q (w 0x264430418b84f2 0x15da0ffc38b105e 0x215c3cf4185830a 0x54c0a8871b0413) (w 0x1f9c2c182f70ec2 0x3a8c0a983ac84a7 0x27405a83f10ec2 0x94c3f583c707be))))) (q (q (q (q (w 0x7c3f381850ff6 0x96c594858d016e 0x1294058418588ea 0x94e1d486d9047a) (w 0x54c0a882090e65 0x215c12686ec8413 0x1de4104858308ee 0xe2c3d6881d04a6)) (q (w 0x18140c2823d020a 0x7c2c684750b52 0x62c0068516820b 0xdbc1d486d9094a) (w 0x7c0f2823d03fe 0x2dc08281850b1a 0x4140f2818501f2 0x11d421a801f0b1a))) (q (q (w 0xa643d48222803f 0xe2c190829f0536 0xea433186d9094a 0x13bc095823d08fa) (w 0x23fa05bc01f095e 0x53c141842d1ba6 0x9744ab867681f3 0x4160a78283085a)) (q (w 0x7a0a7ca0510e9 0x7a05bc0b70546 0x119200fc0b70b1e 0xa6418540b7821e) (w 0x43e190888f048a 0x23720c2c38b03d9 0x267417884390736 0x40401586ed0806)))) (q (q (q (w 0x2dc232855d01ba 0x6ac0c08289013a 0x16a4328842b0206 0x8f400f83a90db2) (w 0x1320c5c0610756 0x136406e84650052 0x62c29881bf076e 0x13600f827900c2)) (q (w 0x6b20c5c23710bd 0x4c20d6c0dd0202 0x40c23281ab013a 0x2c12098c01f00c2) (w 0x121c48483c30582 0x8bc14041ab88b2 0x5b41f9819507f2 0x37416b876100c2))) (q (q (w 0x116400f877b0356 0xbf40e8416d994e 0x5ec57a80390112 0x9140b680398ff6) (w 0x1fc43bd87f30fea 0x29b423e86630fda 0x6a0b6c01f033a 0x13400f87710a8a)) (q (w 0x6ae0588770832b 0x26a414e81550e51 0x123c190876f05ae 0x1b6411e84a50356) (w 0x55600f81610752 0x41e39581070e9d 0x123c190829d0e51 0x5540a98151020e))))))))) (q (q (q (q (q (q (q (q (w 0x198c48884590732 0x7c1d486d908fa 0xe12083c16d047a 0xc843b7829d0116) (w 0x37c3b241559016 0x6ac1f885748357 0x279a0f6c47d0cc6 0x7b40c241ff8036)) (q (w 0x4c20f6c16d020e 0x16a432881ed035a 0x4c6083816d047a 0x39a111c38b10c1) (w 0x32aa073c01f04f2 0x1cca04ac153012a 0xf0c04a838b0996 0xab4111848f0a9e))) (q (q (w 0x8f409881ed035a 0x7c08383a90db2 0x38416b409582da 0xfec0d840e18fce) (w 0x1f9c04a80e10ec2 0x1fcc3fa82450072 0x198c3f687f10ef6 0x7c0ce8a6d08fa)) (q (w 0x1da2070c1950073 0x5540708e0b05ee 0x2541d486d9009a 0xdc2026c039047a) (w 0xea436c81551c16 0x13404a823d055a 0x822070c039003e 0x38402485310982)))) (q (q (q (w 0x8f400f8279009a 0x179c05840498072 0x1294547862f055e 0x1241d486d9047a) (w 0x13600f80950072 0x209c42c80af106d 0x96c59486850f3a 0xea436c823d094a)) (q (w 0x194c1f140af803e 0x91425286210dc2 0x1b64247847d0cc6 0xbbc176823d0752) (w 0x1e44777878c8163 0x8cc37640e182ba 0x181423e8663071a 0x2c4083c23d0b52))) (q (q (w 0x29b413c818b01c2 0x131447640b1833a 0xc84259829711e2 0x15843178e0b069a) (w 0x1b64547848f0a96 0x1002070c23d0752 0x109c0178993088e 0x209441a829d0e52)) (q (w 0x2bc05880e10642 0x25401c80490b76 0x88a026c04d003e 0x12415680e701c2) (w 0xe400f804d012a 0x218a024c3b90073 0x1b6411e84a501fa 0x194c1d480390092))))) (q (q (q (q (w 0x396c4e8404d803e 0x5ac0c4850b01ee 0xc84122820b099e 0x381442d8237133a) (w 0xa9c17582ed05de 0x1340e687bd0cae 0x9e4024823d094a 0x18f423e86cd0cc6)) (q (w 0xe41d486d90b52 0x514188404d8b76 0x11f4331827910c6 0x1240268039003e) (w 0x7347028394812b 0x1340248095047a 0xe62d4863d0072 0x1d52024c12b0b1e))) (q (q (w 0x283c3e082f1020a 0xa7c13c80a1020e 0xe4024858f0642 0x9e401d877c809b) (w 0x218a04ac47d0cc6 0x129423e8663021e 0xb2c1d486d9047a 0x166c46685a90c7a)) (q (w 0x16a431e84af012a 0x7c02680390b76 0x233415640398092 0x16a431e80490072) (w 0xe621a804d003e 0x386415a40498256 0x4d2026c2790036 0xe4024804d0ca6)))) (q (q (q (w 0x28a026c0e70073 0x1d5a04ac151079a 0x37c04583f10716 0xb540c280390092) (w 0x122045c0490072 0x22c02680390ae2 0x12673580908073 0x123c1af81c909c1)) (q (w 0x29b454785a90c0a 0x1b6411e84a5033a 0x762026c29b0752 0xde43a6408b8506) (w 0x14cc02687290116 0xe41fe859b0b76 0xa22050c321053a 0x3b543cc860d0812))) (q (q (w 0x1cfa051c0a102b6 0x1c6c1f8808905fe 0x1fc4190829d09c2 0x1e0c3f687e70ef6) (w 0x16ec01c8533003e 0xea436c8a8f0b36 0xfc445540af87fa 0x28c14e872b0112)) (q (w 0xe404682f712f2 0xea436c85a90ca2 0xff4057823d0642 0x2840d5408d803e) (w 0x2bc0468787101e 0xbc432b408d803e 0x23421d8859078a 0x2bc11e8321053a)))))) (q (q (q (q (q (w 0x163c1fe8435003e 0xfbc231408d87fa 0x22d411d40a1867a 0x8fc2ca40a38b52) (w 0x13440c781ef0156 0x2c9c0b585f50d6e 0x198c18c82fd0602 0x2ae1d48a8f08fa)) (q (w 0xe2c3d6804d10c1 0x28c055404d8642 0x198c01c8533048a 0x1fcc3f6878308fa) (w 0x166c04687fb003e 0x69c38d40a38036 0x1dec3f880a3053a 0x1d8400f808d0fce))) (q (q (w 0x4ac2a8830e8147 0x28e04687e70146 0x8b2026c59b0099 0xbcc42b88750b32) (w 0x13411e808d020e 0x23429980a3055a 0xe621a8039003e 0x15ac18c404d8036)) (q (w 0x194c3fc855110ae 0x11f4331804d0ec2 0x8aa026c7e7011a 0xe404682790036) (w 0x3e41874039809a 0x234190829d0e66 0xe6026838b0072 0x18f474086c710c1)))) (q (q (q (w 0xe400f808d0b52 0x103a00fc04d0716 0x163c00f40398696 0x784044401f88ea) (w 0x1a741678a4e809b 0x29b41d486d904b6 0x104a046c3cb033a 0x184081846b016e)) (q (w 0x28143f240a3884a 0x2be052875e8157 0xdea058c01f013e 0x17a4190838b06f2) (w 0x11f433686cd0ae6 0x6c3bb87610b52 0x37e2c880b0816f 0x113c0588591016d))) (q (q (w 0xcac3a340b78162 0xdbc527883d0e46 0x96c336869d076a 0x3bcc01080a30b52) (w 0x16141b3846501ba 0x2c405b80610a42 0x2de058844f01be 0x1cd2069c0d30f99)) (q (w 0xbc406fc8a307e2 0x1d843b280890642 0x38605885910036 0x119404e80390821) (w 0x10941fd8479161a 0x96c59481a30146 0x2dc05880e10b22 0x2dc0708095061e))))) (q (q (q (q (w 0x25669183b68073 0xe60588039089d 0xe601c85970161 0x11f403786630155) (w 0x6c00f87cd019e 0xe41d5801b086a 0x139c39c873c8157 0x7c05580ae8163)) (q (w 0x9c41f88cc48157 0x111c3b689cf1146 0x1de40ff82f3054a 0x1ddc3b0876502b2) (w 0x163405580390036 0x2bc2c880aa815f 0x13d428582f4815f 0x2de1da83b706de))) (q (q (w 0x274c22c80770235 0x167c31b40778cd6 0x17a41b285810592 0xd2c29c84b30a16) (w 0x2adc03b8ee109d6 0x107402981eb0926 0x198c3b287770866 0xea4547876108fa)) (q (w 0x29b405b845b00b2 0x1dc43b7848f033a 0x6c01c80ab015e 0x14c1be877880a7) (w 0xe400d87770ec2 0x814029c0ab0b22 0xa4c15e40598072 0x10741c888811242)))) (q (q (q (w 0x1640d180a3076a 0x14c03080ab0072 0x260419f865480b3 0xed4207837f0062) (w 0x1484232856d0042 0x16402980610156 0x18401c80590176 0x113c055859100a6)) (q (w 0x165c05540398156 0xae418d40398072 0x1f7c3f187db0716 0x7c3e6877f0fae) (w 0xae4447405389de 0x1d643b5876f0716 0x6c3b987770ec2 0x1de1c581e680b3))) (q (q (w 0x19cc1b2838b0099 0x1b3433187850cc2 0x16a431e82cb08fa 0x1acc169404d8072) (w 0x1614447832103f6 0x13406180f11de6 0x13623e86cd0cc6 0x19dc52780dd1a89)) (q (w 0xed41b7804d107a 0x16342468697080e 0xea436c825b0d3a 0xe4277805300b2) (w 0x1a2c779811e809b 0x1340028007018a 0x123402984ef00b2 0x1ca2026c0390b1a))))))) (q (q (q (q (q (q (w 0x3c403f8cd106b2 0x3ec28281670a16 0x16341558d8f052a 0x6fc1078181052e) (w 0x99203fc63d0122 0x19dc0e580a380d2 0x1fc3fc885110be 0x83c048825f03e2)) (q (w 0x17402b83210112 0x16a4366863d009a 0x13bc029805908fa 0x136029844f0072) (w 0x7c3e6803b0fb9 0x1dc2029c04d0072 0xe400d87610076 0x1dc42c403b809a))) (q (q (w 0x1b3442287f310c6 0x16a431e82cb08fa 0xc841bc81fa80b3 0x1fe779858506ce) (w 0x1cca055ccf31d7d 0xbbc15482ab025a 0xe2c1bc82eb05da 0x11f4366888f0642)) (q (w 0x20e46ba872c815f 0x2ac0818367015e 0x1fc04e80c3017e 0x14c12d8b29009a) (w 0x97461340af8076 0x2bc3fc83790eaa 0x28c3c240af8076 0x23340e787ed0fe2)))) (q (q (q (w 0x22402c825f03e2 0x83c0488e6b0642 0xec02680af00ae 0x16601c85a90c7a) (w 0x8c4051c2110641 0x17403f40af8eea 0xec02c8053018a 0x39ac057886680ff)) (q (w 0x1a2c06e807f0ff2 0x16a431e8059018a 0x14c01d804d0072 0x79201dc053089e) (w 0x1d8450287790936 0xec01c847d0cc6 0x11fc00d801f0ebe 0x6c01c85a90c7a))) (q (q (w 0x4f405880e2809b 0x11f433187cd009a 0x72c1324053803e 0xbbc0348091041e) (w 0x15c2f4878105da 0x16a4331863d00a6 0x1f5c3e6804d08fa 0x14e01c801f0fb6)) (q (w 0x281417585690fc9 0x34c423e86630bd2 0x248c6d986c080b3 0x34c402c8ce90fba) (w 0x1f340ce805314da 0x13401d8039003e 0x113c193819080a7 0x14c01d80390fce))))) (q (q (q (q (w 0x544193865c80b3 0x28a4071844f076e 0x134029803b0072 0x34846fd871480d3) (w 0xf4a03fc3f102a2 0xf0414581530556 0x96c34e807f10ae 0x18ec19386050dee)) (q (w 0x113c2c6848d0756 0x11f402c806900ae 0x134029803b0b52 0x113c193814f0072) (w 0xe423e866300b2 0x113a02cc0530076 0x1fcc02980b70ef6 0xfec42b40698076))) (q (q (w 0x1fc19087a30112 0x1f9c3fc806900ae 0x674536847d009a 0x3b8202bc05300b2) (w 0x3b6c19a8b2f0062 0x15c31d80490a4e 0xec1d585a90c7a 0xe601c8059009a)) (q (w 0x2c2bc8d4916c1 0xe4062868b1a62 0x1a202bc053009a 0x674536804d00ba) (w 0x35a02cc03900ae 0x175c29280698b26 0x3444015818705d6 0x113c49183b70d82)))) (q (q (q (w 0x1a2c06e8d310016 0xec026805d018a 0x181423e86630072 0x16402980570b52) (w 0x13402e80570176 0x34a01cc0390076 0x1362cb803b803e 0x1dfc13a40398072)) (q (w 0x15e3af80538fae 0x12f200ec1030039 0xed202cc3ab096a 0x7c11c405d97e2) (w 0x2be2c8803a80ff 0xe7c40a40398072 0x2ab2058c08905e2 0x329a05dc01b0072))) (q (q (w 0x439040c38072 0x35e1df80d3905a 0x1ff418784590306 0x38601c80bb0bbe) (w 0x1164488815301ad 0x20bc72b86d681af 0x16ac44f84c71166 0x35c11182ad04de)) (q (w 0x2ec01c80c301c2 0x35e01c83d68187 0x131c43c86d100ed 0x1de27785ab113e) (w 0x7cc1bb83530059 0x22404686910d2a 0x1af424787b319a2 0xe400f8827103e)))))) (q (q (q (q (q (w 0x19b452c86d1033a 0x227c26388790b52 0x34ac03b83bf0b56 0x22c394402d8072) (w 0xc8404482ab133a 0x101c06b802d10be 0x2ec06183a90db2 0x340108672805b)) (q (w 0x16c339400d80ea 0x11603a80450442 0x1d402284d30241 0x2fc32081a4808b) (w 0x18340c08045013a 0xec44d800d10c6 0x216c01c88290176 0x1612006c02d10da))) (q (q (w 0x1cb40cd816300aa 0x178404e841b008a 0x2ca400688390c66 0x20a442d886d04b6) (w 0x2ec016881300ea 0x3605780390076 0xb61df803901d9 0x36006844f0075)) (q (w 0x2e2022c0c50acd 0xe4556800d059a 0xe470c8e7080eb 0x35c01680750716) (w 0x1b4470c839280ef 0x2241bc84ef10de 0xd041c585ab0642 0x1dc3fa885b10da)))) (q (q (q (w 0xb2006c075001a 0x3403a80d70aa2 0xe2c70c886e801b 0x22400687f50972) (w 0x38643a1400d80ea 0xe2c40e888f05e2 0x1d400687e71026 0x4041e4400d809a)) (q (w 0xfc44518320805b 0x6c473404d8036 0x6e00d804d0e6a 0x1fa026c339013d) (w 0x164400d40758b22 0x6e026801f0ebe 0x1fcc3a7832b0e55 0x11f4406873c80ef))) (q (q (w 0x7c3e6813d15b6 0x3a42308d0a80ff 0x12ca045c00d0072 0x123c44287390b46) (w 0x1c6c394870f069a 0x1dc1e1800101a6 0x11642cb80e90116 0xcd403f87fd0072)) (q (w 0x11f4331801b001a 0x96c59485ab113e 0x600d87fd061e 0x1fe400d87fd0269) (w 0x2cbc03f40018002 0x178203fc01f019e 0x1e4c3c7866119e6 0xfc46908045079a))))) (q (q (q (q (w 0x400d803902a2 0xe42bb830e808b 0x403f80450b1a 0x352045c01b001a) (w 0x47c0398321052e 0x54c1ac87b700aa 0x205a02ac01b017e 0x1782046c03901ca)) (q (w 0x267438787470836 0x11f4331828b0e72 0x964391409f811a 0xd9c04f82ab03f6) (w 0x234331808b00ee 0x11f412d869d00aa 0x400d807f008a 0x15600d807f0b2e))) (q (q (w 0x6c03f80450269 0x1fc2cb80550ff2 0x1e8c1b240458036 0xaac502822c80ab) (w 0x386423e86630642 0x11f433183f100aa 0xe419140558036 0x15418781e50162)) (q (w 0x4022800d0b1a 0x600d807f0b2e 0x18f443a84290091 0x6c00685a90716) (w 0x4d402280010ff2 0x1544000c0010ff2 0x18cc394400d8036 0x1d200dc7210e46)))) (q (q (q (w 0xec2278001001a 0x754261800e8003 0xb41bc8742801b 0x1d943f3832f0662) (w 0x203a007c001009a 0x3c40185090342 0x32c19783331016 0x165c01c80010ffe)) (q (w 0x600f80010fa2 0x10e412b400f858e 0x98c02f8168803f 0x2041c183a30b8e) (w 0x1634227800103be 0xb6000838304c6 0x7e000801f0e81 0x7c62580830435))) (q (q (w 0x9ac657401f8002 0xee329885e8073 0xba420b84711955 0x1de2022c001181a) (w 0x91c000404982f6 0x1561248000809b 0x203ac24b0001 0xc140004077860e)) (q (w 0x22e0ef800080ff 0x2046c4fb0001 0x45c000409f8232 0x2c60858000815f) (w 0x205cc1150001 0xb7c00040bb8222 0x32e16d80008187 0x2069c0ff0001)))))))) (q (q (q (q (q (q (w 0xb8c00040d7821a 0x38e173800081c3 0x2072c2e50001 0xba400040e7861a) (w 0x3b6007824281d3 0x207bc2510001 0x77400040f983a6 0x3fe127800081fb)) (q (w 0x2080c2d90001 0x3c084410585ba 0x4264af8000820f 0x2085c9dd0001) (w 0x2c24000410d95aa 0x4463d58000821f 0x208acc390001 0x1b4000411792ba))) (q (q (w 0x466625800080db 0x208dc4170001 0x3174000411f9106 0x4ae21f80008243) (w 0x2096c44d0001 0x30d4000413183ae 0x51622f8000826b 0x20a7c41f0001)) (q (w 0x354400041518d46 0x56600781d082ab 0x20adcd8b0001 0x35bc000415d9caa) (w 0x5b6251800082d7 0x20c0c4d70001 0x13b4000418389be 0x61e7698000830b)))) (q (q (q (w 0x20c4c4a90001 0x13c4000407b80f6 0x63e38680008317 0x20c8c4950001) (w 0x140c00041958daa 0x68e28380008343 0x20d2ca170001 0x144400041a78542)) (q (w 0x6b612080008357 0x2025c04b0001 0x14ac00041b18a26 0x72e15b80008393) (w 0x20e6cc0b0001 0x1a3c00041cf89fa 0x74e3a0800083a3 0x20ebc6470001))) (q (q (w 0x114400041d995de 0x77e340800083bb 0x201ec03d0001 0x2e1400041e18576) (w 0x24e049800083cb 0xa040c0810001 0x8a40004003801e 0x79e29a8000801f)) (q (w 0x2012c0250001 0x13cc0004027804e 0x7b6248800083d7 0x20f7cc0d0001) (w 0xcc00041f38562 0x7ee2a080008067 0x20ffc2250001 0x5f400042058aa6))))) (q (q (q (q (w 0x10e021800082fb 0x2094c1290001 0x83400042099126 0x630c80008417) (w 0x836098840d009d 0x7ec04683d503b9 0x219c0e38874811b 0x77607e872e838f)) (q (w 0x110a108c4570529 0x129c1c78a891bd6 0x3f4045807708c2 0x88e04b80e48437) (w 0x198c1b2813b0f81 0x16a445a822588fa 0x2b94143422981ba 0x382115c05f1802))) (q (q (w 0x1eec0e9422d812e 0x19b42f4422f8416 0x4c27b855e8467 0x74c0f780e90a5e) (w 0x22c117401383fe 0x85401883b6845f 0xfc615853b0456 0x1ae439a403f9212)) (q (w 0x336c27f42378ef2 0x10d408d872f000e 0x1cbc0418222800f 0x8e621a811b1956) (w 0x5b6012809702d9 0x27644e381930529 0x17c4fc85368477 0x1f6c0bd87e4847b)))) (q (q (q (w 0x59c02f820c8483 0x17e03681ef01d2 0x71c416814110cd 0x1f5477787d28283) (w 0x289c09541c78fb6 0xabc11882228487 0x90c08d812a848f 0x92e73b87b08493)) (q (w 0x922126c4f70a7d 0x56404442498b1a 0x93e11880e482b3 0xeac03081e1081d) (w 0x103c1f6809483c3 0x82a128c0610102 0x94e2ab809300b6 0x44c2bd8b650721))) (q (q (w 0x3d2089c06119f6 0x1840a58251004e 0x31402d814c804f 0x52e04b820481eb) (w 0x82c20780290129 0xa6030808108ca 0x206014824904a5 0x110212bcc01050d)) (q (w 0x23212cc45507a2 0xb402f86cb0456 0x133202fc2590206 0x5f20a8c1510aaa) (w 0x14bc0f3800f0a9a 0x24c011821d03fa 0x6840f782f902a2 0x24e045820b0346)))))) (q (q (q (q (q (w 0x832046c0fd0119 0x23842ca415183de 0x156c074417d95b6 0x140404986cb011a) (w 0x1114023815083cf 0x1b4074816703ce 0x140404986cb011a 0x32ac2ad8222808f)) (q (w 0x17c0498047000a 0x2ed420240058a02 0x1b60808678808f 0x1263b780490ee1) (w 0x20d441f817b106d 0x8543ad853e811b 0x27640da822082f7 0x23441c41b58a7e))) (q (q (w 0x1d9c7778768811b 0x52a0f3c76f0ee2 0x1fda0a5c501047a 0xed412b82b30742) (w 0x52c10a8cfb012a 0x22c2d080fd000a 0x1d40ad414b8a02 0x96c4a4804680eb)) (q (w 0x1f92023c2b50296 0x52e09e873d0522 0x11c23e8663064a 0x1da422983ae808f) (w 0x8363b887790ece 0x1f5409e8c4f0e79 0x88612d8949176a 0x1d9c3b48d830bc5)))) (q (q (q (w 0x8ae4fe82210ee2 0x1403a84a71512 0x140402380f90116 0x8ae11589d880eb) (w 0x8ac54480970311 0x22c07c804700ea 0x1f4a002c501000a 0x1f7439e87e51662)) (q (w 0x7b2023c7d5027a 0x9043ef4005800a 0x1243b940758fba 0x1406e82248093) (w 0x122002c25b1292 0x71c3ee422585ae 0x1f941fb87de838f 0x32ba115c7e30fba))) (q (q (w 0x792087c195021e 0x38408e848308de 0x6dc0a541e58232 0x121418b8488836f) (w 0xe0405885090872 0x225c3bc423d8116 0x52a120c7770dea 0x16a4225866d016a)) (q (w 0x1dbc0d487668297 0x6c400f800e8353 0x95e04581a30a12 0x25240df8bb500e9) (w 0x2b941a189d304b6 0x8dc0f6858d04ae 0x2b941a189d307e2 0x29e0538259800a))))) (q (q (q (q (w 0x29c3af83d90e21 0x29e2d4866d04b2 0x1d212cc4151141 0x1140df84590c86) (w 0x32ac1e18259090a 0x95c08d825b1652 0x116402480a70b1a 0xf0c0df8259090a)) (q (w 0x2ca40538cab008a 0x46c2c6825704b6 0xf9401f8012808b 0x8bc01fc005005a) (w 0x19bc26e84aa80eb 0x964072810b090a 0xf0c04184a71652 0x32ac3978a8904b6))) (q (q (w 0xfc03a8013000e 0x46c02281ff0b06 0x17741194007800a 0x16a41a189d30296) (w 0x2c406e800515ca 0x10e40474013800e 0xfe04585090386 0x7245d783e91685)) (q (w 0x1145cc8224808b 0xfc06e81bf020a 0x142c680070026 0x1d604b810e808b) (w 0x1634003803f03d6 0x1d4a01fc045000a 0x4c01f823701ba 0x274a009c0070162)))) (q (q (q (w 0x8da01fc3e511de 0x8f401f875314ca 0x374058801303fe 0x1634002859b000e) (w 0x4e2e88484800f 0x4c0f2403f8342 0x3c1c38343007e 0x14240e181b10492)) (q (w 0x4e2c680050116 0x91a01fc2eb049d 0x4c0ce89f10442 0x8840244045800e) (w 0x25c52a8610811f 0x1da44d283cb0862 0x6744b6817f0ede 0x1c009825b1292))) (q (w 0x56204bc04501ba 0x293c122823506ee 0x1d7c3b88769055e 0x25b4203808f02fe) (w 0x96c4a4819d13e2 0x25c06e85a90cda 0x4e0038013008a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9334876754598251790471),(1,16322417255883433553510406),(2,9150620995139075817518),(3,69521315175543856201359406),(4,98967590600839),(6,8892154901226530627630),(7,1135039063265132590),(9,72544035552950050748260398),(11,1053922586415644778),(13,846820508149536190439750828054),(14,1080984320984793200),(15,626469296813802820954270023795),(16,129204898291758),(18,13893034119),(19,69521278340602504072650798),(20,69521278340602504005500974),(22,1058472370967797806),(23,120960775872665),(24,126458401448070),(25,1117006518450847790),(26,58830448975883),(27,8701416190458640954655119381774342),(28,5132043911671826842771677682745459),(29,136354877718583),(30,16980041901),(31,10335264819),(32,136905037275306),(33,74961924031618763497300014),(35,856730678146176996344949293087),(36,623994323983120677579142807582),(37,131953677172782),(38,12282405043),(39,810742502202130478),(40,185),(41,100059182391327),(42,12148170899),(43,100066161770543),(44,9335174030111171797186),(45,87420772081710),(46,9298244509318241706126),(47,69521315234097248158498862),(48,113810124955694),(49,711647365468045359),(51,927820147581829167),(52,9335169528710701678707),(54,5132063720527541229725601855004787),(55,1139547611097399374),(58,76473413581723055791882355),(59,16980091061),(61,1080951332146298992),(63,12685058205),(64,581901339742410784911438069806),(66,94018043199622),(67,4949452702198146668784348896100498),(68,60),(69,15771983918),(70,623994323983120710564492034090),(72,20267261994),(73,8670956109624846991406),(74,70730646931628240864886918),(76,6912860234),(77,116560246309013),(79,14698111115),(80,76473561187228333670768834),(81,11142657677118979563562),(82,100066228879406),(85,614090803520912395423812993145),(87,14698111123),(88,14698127515),(91,896343550735798011287080624226),(92,14698143899),(93,10671579275),(96,1400879),(97,12013887643),(99,14161666199),(101,12685041819),(102,8043712748132119044242),(103,119309226369078),(104,1135043455740772409),(105,10671595675),(107,10671579283),(111,9150458845752891523100),(112,12617924778),(113,12617859226),(114,12617924762),(115,16980091037),(116,11946770586),(117,8120664119),(118,1378131176279400466),(119,299616249924855636294346489887),(120,16107331696),(121,157236269932555),(122,824246153319079982),(123,12282388594),(124,11611234350),(125,1925315),(126,11476754478),(127,12282388627),(128,12685041835),(129,14698537099),(130,12684976283),(131,86322065752154),(132,87421577379930),(133,12416622746),(134,10671562899),(136,139104932823221),(137,42041582020063531137731873890014150702),(138,819742553758810166),(139,120407194779790),(140,12617859219),(143,103366375194771),(144,873801692541608090),(145,579425459663894030720105799722),(146,626468390156403671668576845939),(147,9298276037809067155484),(148,1040426082593824814),(149,8670987648019867975726),(150,129203757498414),(151,55497418982291310709802031334293692434),(152,95118091730990),(154,12416622762),(155,3691307031),(156,157232243359766),(157,19193389082),(158,12215099446),(159,72846525437937515333238830),(160,7342856273263739399358935544504362),(162,7158183462001781555246),(167,100617327837352),(168,93468824289326),(170,12617703571),(173,139100369076378),(174,851272699154243614),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,8154375214669480837276),(182,932351787775770670),(183,873793445264703622),(184,873797843311214726),(187,72846303838283764163731502),(189,72846267030365657858359342),(190,9150404802563738624050),(191,19194404895),(192,71032730654924184197578798),(193,87421241876526),(194,828762947421626414),(195,1116980129165262968),(196,846769099258085422),(197,1053940179675463727),(199,100616723710066),(200,8043591158639566766236),(201,100616656707630),(202,846776797584769139),(203,127004935774254),(205,100616522227758),(206,416),(207,127004801294382),(208,129205233991726),(209,129204562903086),(210,120960977617055),(211,1058470168857100334),(212,623992510446763286241341235230),(213,1053945678844493871),(214,6936800028314544947350),(215,113648177331480815503040540),(216,129758144512046),(217,833259400894464046),(218,5111781311226121239383643998240814),(219,16912924726),(220,8634112174264918368306),(221,175934545010743),(224,132503030833198),(225,129207784546474),(226,1053970420540760265),(227,7342811701981568587536459180195882),(229,16980222125),(230,120410617757855),(231,8892154900677513232430),(232,846764151456030862),(233,819748601005752435),(234,1085462628623540270),(235,132506923581613),(236,120409141166239),(237,1121525514395836610),(238,579422134675010628176915095598),(239,1139510772894089331),(240,1058459722556981294),(241,132506654679086),(243,7342811701981568587523265040564254),(244,1053936882281431087),(245,139099831689262),(246,1392794),(247,12148097178),(249,136349039394862),(250,222657816199244),(251,113254932537375),(252,30226244885662377158197254),(253,873792345753042990),(255,1085493966248714286),(258,7158183462000640540718),(259,24696987749),(260,873798945037435014),(261,129202952192046),(262,623994323983066660774779109406),(264,344406966260216775058047412409662939775091),(265,97318256042030),(266,97318255845422),(267,5503500310),(268,94019452526638),(269,344406966280462051900908043597930692501550),(270,96768433111086),(271,623996741834705890033129160819),(272,14631223327),(273,1458330),(275,7018293141066930305647750995992602),(276,136351656951963),(277,623996742056138863314656002102),(278,1458346),(283,138549069578270),(284,75264266333638742502490158),(285,343045836812815443501566690359688878538798),(288,96723363845176257340997662),(289,8670987648019868114990),(292,71032878386531351086915630),(293,623994323983120703967422169130),(294,8892366571509669773358),(296,579425459663898571156862787630),(297,581901338856913013533131554862),(298,136905372278830),(301,428),(304,1819518574713471015),(307,1035914779405180958),(313,1950113617387208735),(314,54978735783967),(317,824239005419749401),(318,579421831557904821953730363423),(326,9298212941231439978587),(327,1548344),(328,21475860509),(337,1892466),(343,916146359718113004726369271838),(345,139103053611202),(346,136351656951838),(350,93469629595694),(353,1116992773749702686),(357,20267261987),(361,7464521014881514695097006663639097),(363,253978),(368,1269791),(379,450591),(381,138549069316118),(388,517972787999858726),(393,1558308699163549722),(396,21475328056),(398,13623943247),(400,56),(403,9335169526511543672879),(404,238050978684959),(410,120409543663769),(417,136903761952962),(418,119310703411353),(419,1382673813200470050),(423,4612203991214515150879),(426,136351656902716),(429,8560329705973458714759),(430,1085460428459401262),(432,1139531664017686696),(433,626472924366164548418442690754),(434,2621496),(437,6711271455),(438,16644489368),(454,175929981108279),(462,1139547061341495411),(466,139104932610208),(468,420),(473,1116958684996821023),(477,136347495292959),(480,5111781311226158132888835324117148),(487,111834936455217595212906546),(492,21475287065),(494,119860928594035),(496,127007485648942),(499,83016886444082),(501,98968060395688),(504,13020405913),(509,139101241335961),(511,1040424983082360878),(512,481935743771099215),(515,203424281813093),(517,9335115471219240435867),(519,113812742332462),(521,7157994304219489812526),(529,347),(534,720663361822449710),(535,8634062628074497925234),(538,2039922),(539,7158129427602614665262),(541,6912663599),(542,101716235460654),(548,1080963976328511511),(551,1499250),(560,9335169526510470668403),(562,932332544376094766),(566,6789226075724130082862),(569,113809588019246),(572,579425459663898558511002468398),(574,413),(576,5301854230),(579,139102919475354),(585,1085468126920122414),(587,720663361889591342),(588,130307833176253),(589,1859767),(590,15705333875),(594,203417369485362),(595,98967590625448),(597,121510733349058),(598,121509458231453),(603,12683960362),(612,9335174029561348718773),(613,450585),(625,1085497260689489976),(626,8892285518812213018793),(627,1116992773951840313),(628,1053969871657287846),(636,1053956123802296367),(640,136354878374003),(646,8671005659119909716103),(647,932333094467485742),(650,1058470171138678830),(652,1085494515199189038),(655,9335110966519497171059),(660,856725237389638863760793190426),(662,1080994218401956012),(663,1085466478256726062),(664,8486434619096227373102),(673,130306021105862),(675,7343088965789655503642497999257626),(680,136902218080413),(683,8671005642624014049326),(684,15235178663),(686,7637668199130117226542),(699,9335137998015014060238),(701,70730646945145091423535298),(706,87421443293326),(708,134704335569011),(710,15436898419),(714,30790016974870),(723,136353267761230),(724,432),(725,424),(729,931005871429744086342015844406),(756,2621500),(757,4026916906),(764,1135020366264647741),(773,139104396075177),(774,517972787932479526),(776,63779392733266),(791,916146359718113031114648567858),(795,70730646661362233630933022),(798,3547439),(802,711649014735487006),(808,3547447),(809,991287),(810,9298140916629865332891),(815,9335169523759611019379),(822,3547457),(823,75264192555660301204463731),(825,1080944184179867760),(827,1116972981198831736),(828,626472622134709627167352127603),(834,3514703),(838,824256599686324359),(846,3514715),(853,8634058098081557733406),(856,130306826412147),(860,1024029),(863,1135039612953886941),(876,3449203),(877,1135037413930401981),(883,2040035),(888,48384014999583),(892,1288079524898267165),(896,12765867533777368637466),(897,175929444196377),(901,63228093358106),(906,684627416971264024),(919,70730241049186286936604787),(941,128108541304966),(960,819735405792378934),(967,927821796849270862),(975,4026982425),(987,824246703410585742),(988,103371643899063401802514511),(993,4464630029824718749721),(996,1117024661197946937),(997,136349642842136),(1022,14698143901),(1032,1950190587563335711),(1085,138555109113911),(1095,925756),(1103,3481959),(1124,932333094467477639),(1135,1139543212648317130),(1136,100066162573335),(1144,981868287690743863),(1146,59487618127104029553023029330987278415),(1169,13893189767),(1188,3514655),(1212,9335174030106943537182),(1216,126457260597382),(1234,8633787858466026315806),(1259,1135037413930401964),(1267,9298275992726473170974),(1301,129207784038539),(1306,1139543212648317098),(1319,1558308699096301594),(1324,3481963),(1334,3416427),(1340,1080977170065604742),(1344,1117013668095656095),(1348,132503030800430),(1351,3449191),(1366,131955221053470),(1388,139104597270716),(1389,136351656902713),(1398,175930249510941),(1405,1135039612953886924),(1414,13892804747),(1428,3514711),(1446,1396146674501828639),(1462,1135039612953878729),(1480,175930250043445),(1484,139104060399804),(1507,126458401513674),(1509,139104597270589),(1517,129207784562827),(1528,1135039612953886923),(1565,8670987648019868237962),(1584,1135011021960085660),(1605,136355549659256),(1615,16711409817),(1621,8634062630277010899082),(1623,9335151511563211866284),(1645,136905372336297),(1658,132503836164269),(1661,8634058125027780444298),(1669,8634067138824709456076),(1674,13208386729564038815782),(1703,8043492070650799120522),(1736,810742502202212376),(1740,927840490828922958),(1789,27649843225),(1800,16107577391),(1809,1116992773615460380),(1817,4612167953620597465117),(1904,74962293200719308108980422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd0c2d885af0141 0x141108978808b 0x23e00981ff000e 0x68c12681ef0a5d) (w 0x71435f40978116 0x16c45f840a18af6 0x2860508485178e 0x4c002808f000e)) (q (w 0x5ac1368190814f 0x121423483f50b72 0x76c04b8655027e 0x22c28481c30362) (w 0x16340028255014e 0x23c00981ff000e 0x92411081a88027 0x10d40098007011e))) (q (q (w 0x23d43c74005800a 0x2a43e54007802e 0x11f437484490b66 0x52402d80c88027) (w 0x16c38a408f828e 0x27405481170306 0x29e1758318812f 0x25c142823103b2)) (q (w 0x19b4328808f09ce 0xcd4052842f0b52 0x2e4280809300be 0x139c190405f800a) (w 0x9e02f8005004e 0x16c09685590459 0x94c09580d702d2 0x1404002808b0aae)))) (q (q (q (w 0x29e202fc02700be 0x54c086842d092e 0x24e2d987de811f 0xa1411880a701c9) (w 0x23c56d80130126 0x11f433686510dd2 0x4e01380050b52 0x125c09081bb0ced)) (q (w 0x24e0a9810d085a 0x8140c4805b06b9 0xd543368092812f 0x25c17580a50b52) (w 0x4e00285010026 0x42400b87010f1d 0x2ec06e8153085a 0xdb4211800501ae))) (q (q (w 0x4e013805f0026 0x6843fe801f18c1 0x10d404081a70346 0x1437385090082) (w 0x90a00bc08b0026 0x1b9c00b80b903c2 0x5e00980050aae 0x51418a810b0cdd)) (q (w 0x12ac207847306d2 0x31c09881a5090e 0x143c0148465086a 0x4c002855100c2) (w 0x7c11c8012803f 0xfc1f34027802e 0x27400d829d0f3e 0x7ec0e3805b029a))))) (q (q (q (q (w 0x96c59481d3037e 0x7c01385ab14b2 0x18ba014c005002e 0x3c41118231077e) (w 0x23c1d486d90052 0x1400f8017004e 0x6a01fc013086a 0x74404e82eb0f3e)) (q (w 0x10612d8b29029a 0x1ca4395827f0611 0x1e7c18c84c50036 0x39410a82eb0a7e) (w 0x19b412d8b2901d2 0x14bc66d401b8b52 0x10400d805507d6 0x9c00f8029014a))) (q (q (w 0x7fc00b8c9f086a 0x6e0028013007e 0x7e2fc879f0e41 0x2a409b860d0e51) (w 0xf2c3858217051a 0x41408980a1011a 0x54c052834b037e 0x9442078531086a)) (q (w 0x2e405d80d301ba 0x6c0098017000a 0x111c3858108804f 0x109c0a9802f085a) (w 0xf2c308402981ba 0x209440f8827091e 0xfe4788320805f 0xdd4395841903f1)))) (q (q (q (w 0x293c2a387b9072e 0xbc01f83cb0e16 0x15840dc815f047e 0x4140fd8caf0032) (w 0x296459480d7037e 0x96c34e85290b56 0xea436c840701ba 0x5c01380290172)) (q (w 0x7ac00280130036 0x6600b81eb00ea 0x1c2c52783730519 0x1d1c4788aec805f) (w 0x7c017803f907e 0x16a4336825b0d3a 0x1c2c4788364803f 0xd740048111088e))) (q (q (w 0x11424581430826 0xa400f81eb0032 0x2ec06980dd0a52 0x19b412d869d01ae) (w 0x6c05c80270b52 0x10d40028013002e 0x10f414a40058026 0x1dc6a781910326)) (q (w 0x4e04580e101ce 0x644039813501b1 0xfc41a28d4f023a 0x5743e18d90802f) (w 0x6606e807f020e 0x5c00c81570781 0x80c009800f0926 0xcc104818101c2)))))) (q (q (q (q (q (w 0x16440d881c30a2a 0x84016844f0b1a 0x28aa009c08b000a 0x68c0c782090b1a) (w 0x22c00280210416 0x27c0328412802f 0x4c0028021015e 0x16342274019802e)) (q (w 0x4c00280190486 0x5b40024013802e 0x3f40bd8094802f 0x667708005004a) (w 0x3da00dc5910009 0x14111804d00da 0x58a00fc0f90026 0xefc12540278336))) (q (q (w 0x5c0df801f089e 0x7b4002804b0026 0x175a00fc0050b22 0x14f4272846700d2) (w 0x1342978101029e 0x7c227839d0446 0xa52014c0f9000a 0x84c544804f0216)) (q (w 0x1f407f823b042a 0x142278cab0e5e 0x20da016c0fd01f2 0x48c3ce885901de) (w 0x7cc317853d0a16 0x13429784a5036a 0xb40f382230462 0x29640df80f90052)))) (q (q (q (w 0x113c1d486d90b56 0x4c00b8005003e 0x5e002859103da 0x2e6429686b1089d) (w 0x41407c8013000a 0x864108401f802e 0x940fd8079012a 0x3f407c8013000a)) (q (w 0x7c00b81050186 0x1a7422383128053 0xb5c0f3402d84b6 0x3742d58a590052) (w 0x7c00b8013037e 0x5a00fc005089e 0x6fc00f804902fe 0x113c009825b1292))) (q (q (w 0x94685401f800a 0x116456c81fb0b12 0x4140098005015e 0x4ec0f34029802e) (w 0x96c2d5894914b2 0x4c1ce80290032 0x7c22781bf01ba 0x1de2014c005002e)) (q (w 0x19b416b87350522 0x5c06e80b10b52 0xb5c0d4402f8052 0x113c014802f0032) (w 0x3740028013003e 0x7e1168019802e 0x7c02680cb0cf1 0x140098017007a))))) (q (q (q (q (w 0x18da014c005089e 0xb8400b402f93ce 0xa400f8231005e 0x4e002844f0026) (w 0x13407f852f086d 0x1400c8013003e 0x47a009c01b002e 0x7ec0c28297051e)) (q (w 0x5e009800501ea 0x5c0f6401981d2 0x7ec028846c802f 0x5c00dc0d70186) (w 0x90a00fc0050026 0x2ec05c80210aba 0x9423c402181ae 0xb12014c0bb0172))) (q (q (w 0x6b42c281b304da 0xce062805b08da 0x35c05d8007030d 0x1c02d82bc800f) (w 0x842d5889f0052 0x7c227804b0b1a 0x5c05d80d7004e 0x822003c013000a)) (q (w 0x3d400c804d001a 0x360038013000a 0x5e00280130036 0x73c01982270211) (w 0xa412d869d002e 0x2ec06b8021004e 0x113c2c6800d01ba 0x16440098005000e)))) (q (q (q (w 0xe3441e4005800a 0x20fa003c22b0df2 0x1c18187e50df2 0x7ea003c1270482) (w 0x1b2006c00507c2 0x88c00680550116 0x136c274401381f2 0x12ac220401786ae)) (q (w 0x4f41f8817c8033 0x252400b8019000e 0x22c2d4866d04b6 0x129c0cb80130106) (w 0x8c400680f900aa 0xe2003c0050446 0x36045810101f2 0x3e400680550cf1))) (q (q (w 0x11a006c08b0202 0x1a74397820d05ee 0x3f4003800d04b6 0x4e11181bf0116) (w 0x834023829f1699 0x20c0788cab0282 0x194452c800d0026 0x96c2d485ab0d3a)) (q (w 0x3f40df8231000e 0x14151808b0446 0xe34115400783da 0x38c0a882eb03e6) (w 0x12ec2a186da801b 0x172009c53f0a7a 0x4c10a83b70976 0x78c253815b01ca))))))) (q (q (q (q (q (q (w 0x3e4003808b000a 0x129c1f081fb00aa 0x3e4003800503c6 0x5e04581dc8027) (w 0x121420a86f1019d 0x86c1e18b6d0956 0x3e400380051956 0x4c17582c301fa)) (q (w 0x78c25340198116 0x1f4a00dc0f902b6 0x20f200fc7e504fa 0x21d4433882d069e) (w 0xb0c00c801f01d6 0x4c00d80e505d6 0x6600280070116 0x1f4c3ea8e330e79))) (q (q (w 0x6e3af87dd0fca 0x238417d856309c5 0xd6a00fc3f115b6 0x67c159802189aa) (w 0x129c1b0805503f6 0x3e4003800503c6 0x9e00c808b093a 0x7c09983a713ad)) (q (w 0x841348101095a 0x5c0fd821f033e 0x12740f184a700aa 0x6407c8005000e) (w 0x7e0458013004e 0x165433680b50481 0x7c00d829f0b52 0x129c02a8017043e)))) (q (q (q (w 0x64118802703c6 0x3e400380050026 0x70467a40138116 0x6600980e8802f) (w 0x38c0f7801707d5 0x1400380190a32 0x8a400282a30026 0x12003c0050b2e)) (q (w 0x1e00380138b1e 0x3e400bc0430545 0x87200cc007000a 0x3c0ca81fd097e) (w 0x1c00c812903be 0x198c006400f800a 0x4a40ef800f08fa 0xa8c00280070032))) (q (q (w 0x5e400b400d800a 0x360038005001a 0x1407c83ff02dd 0x3e00380d70176) (w 0x1c002800d002e 0x38a006c0050b1e 0x3e40868adb051e 0x4c0bb816f0252)) (q (w 0x5e40b981d5001e 0x3400380050252 0x142cb80050546 0x1b341038274800b) (w 0x10ec01d400788fa 0x1e644208272801b 0x1417b8266801f 0x38a009c00500ae))))) (q (q (q (q (w 0x41420540178182 0x15dc51a851b11be 0x4c2c782b48033 0x14c002401385ee) (w 0x12009c0130ebe 0x165c009401b864e 0xb2c0038810803f 0x2ab400285a90c7a)) (q (w 0x6ac0268678800f 0x9e16582748043 0x4a014c0770991 0xc7446f40338b22) (w 0xe62c6887510be 0xbac305814f01c9 0x28d400c81bf0bd6 0xda01dc1d7000a))) (q (q (w 0x96c07780b3015a 0x1eb41a6848105ae 0xe401d886110aa 0x56a01bc4ef0b1a) (w 0x197a01ccd99029e 0x6fc01c8175096e 0x20bc51a80190a36 0x1c00981d7006e)) (q (w 0x1400f858d0066 0x121c22c81248033 0x3c2d44037873a 0x101c1b580048073) (w 0x3741d486d9006e 0x2154139403785ae 0x16a431e82cb006e 0xcc0038019000a)))) (q (q (q (w 0x1ac1a6812e8033 0x1061dd8004806f 0xb2c12d8685006d 0x120416b85a90c7a) (w 0x12cc1a88002806f 0xca4250849f094a 0x1045c8803701e6 0xb5c165806b001e)) (q (w 0x96c4a482790902 0x2a3c2d4863d0cda 0x13bc00283a90db2 0xa007c00503ee) (w 0x129468a8035031a 0xdac250849f108a 0x1ac1dd8b910072 0x19b424082d70596))) (q (q (w 0x1b6454785a90c7a 0x6400781f70752 0x9e40028033003e 0xec00940038026) (w 0x3e003801f0b1a 0x1de435c80df0641 0x3e0018033001e 0x18441e184591a15)) (q (w 0x22200cc76f134a 0x118400c85611796 0x3c0018033003e 0x1aac04c4007800e) (w 0x1dbc3b3800f000e 0xc3bc8003003e 0x1c41a380ec800f 0x158c5c8802f0c22)))))) (q (q (q (q (q (w 0x269433680070b76 0xcc3bb800f0b52 0x1d643b5801f0ede 0xe00982790006) (w 0x1408182090315 0x5940aa80a2800f 0x223c17580e1037e 0x74007c209000a)) (q (w 0xf401040198206 0x1b642038026803b 0x16a431e80190752 0x940098003000a) (w 0x1a00cc0130006 0x8612d894902fe 0x9d40af8161079d 0xe0c03183b4804f))) (q (q (w 0xbe5ed8025000a 0xea436c84070765 0xcc00f858d005e 0x9c00280130006) (w 0x1401784070036 0xea436c858d0032 0x4c0018033003e 0x46406680e28037)) (q (w 0x2bec24c846f09f2 0x14e419e84850402 0x1d6c4c080310a7e 0x6c01280211dc2) (w 0x4c0028019003e 0x3a00cc0330006 0xc9c11b401b804a 0x1ddc6fd871107e2)))) (q (q (q (w 0x18f400d87730b22 0x16345ed85a908fa 0x640018005003e 0x2bc322401b8026) (w 0x279a003c103000e 0xf2c2a48591003a 0xbac01280070ed2 0x1b644d28773111e)) (q (w 0x6c00f876f0752 0x4c00180050032 0x3a458680628043 0x279c05b803d09f2) (w 0xf2c11885490b22 0x940038769055e 0x67436c8a6d0042 0x7c3b789a50752))) (q (q (w 0xc00c801b0ee2 0x1c52001c0050026 0x2ec08a807b0e06 0x3c339400781ae) (w 0x2241758016801f 0x61c3298114802f 0x6e24d85768033 0x1ca200bc0170009)) (q (w 0x30461d401f8876 0x1ae40d740218176 0xc84068847d0dd2 0xbe1df87c8804f) (w 0x5940b8831501c1 0x34c05d816702de 0xc6001801701ae 0x163c2c680b90041))))) (q (q (q (q (w 0x860018017000a 0xb4c645403386da 0x11f436680890642 0x16ec01985970036) (w 0xc00b84ef0172 0x34c01080270042 0x7a00dc003002e 0x19b42c7852907b2)) (q (w 0x6c12d869d0b52 0x5c06e80030172 0x9ec38a401f800a 0x7e2c8801e8043) (w 0x2ec010403386da 0x86001801701ae 0xb40fa85651079 0x7c42eb8261077a))) (q (q (w 0x6e40488561041e 0xbac14a82310c5e 0x101c19085e9052e 0xea4336863d0db2) (w 0x40cc85970b52 0xf40f48021018a 0x2e405d80dd0066 0x5c00f80050036)) (q (w 0x34c013401b8006 0xc00b801f0036 0x6c0a983a48037 0x327c00d401f8006) (w 0x147c24540278006 0xb6001801b02a6 0x388c181887b036d 0x16a433683210bd2)))) (q (q (q (w 0xa54210809a8067 0xd602880db01aa 0x2f42c280230066 0x34c013802d0062) (w 0xc00d8153002e 0x169c0178320805b 0x122c1ce8344805f 0xbc01bc00302a6)) (q (w 0x2017c01b003e 0x32c08280670d1a 0xbc00e803d0f6e 0x2ec002801f006e) (w 0xc00d8153002e 0x34c0194001805a 0x19c0118034803b 0x9c00e80bf0f6e))) (q (q (w 0x1400d81530002 0xc00b80d30176 0x15f408880868003 0x19b4003850d08ce) (w 0x76c0a183dd0b52 0xe942c780590b22 0x5c05c80d701a6 0x2aa003c0030002)) (q (w 0x2ec0c380190b2e 0x941b6401981ae 0x1400383270032 0x1e0018001002e) (w 0x2ec38a84cb0f01 0x16c40de401981ae 0x1214004802b0b6a 0xacc1b181cb076e)))))))) (q (q (q (q (w 0x2ec0148e1119f6 0x41d280190286 0xc00b80b9000e 0x1140374007800a) (w 0x3a004c0010756 0x1c2d480250c7a 0x5c06b80bb0012 0x1e1b680010006)) (q (w 0x1c004c0250041 0x293c01f40078002 0x16a434e866d036e 0x64491836f04b6) (w 0x34c05c800701ba 0x16440008003002e 0x4004836c800f 0xfec0184007800e))) (q (q (w 0x400381531192 0xe21a80018006 0xa8a003c001089d 0xc1b640098002) (w 0x1c009400f800e 0x6da003c00f07f6 0x140048003001a 0x6000844f000e)) (q (w 0xcdc00040038016 0x1e1988000800b 0x2004c32d0001 0x44000400b8676) (w 0x3e00a8000801b 0x212008c32f0001 0xe0068003001e 0x1112006c0fb0001)))) (q (q (w 0x1c000876505c2 0x3740e940138022 0x1f4405a82a30272 0xdcc04c880b0b2e) (w 0x96c4a480131006 0x1d943ff800d101e 0xe0008003001e 0xf2c20084471501)) (q (w 0x264405858f0546 0xc0e6880306e6 0x143ff800d101e 0x4400380010016) (w 0x400483b08003 0x22 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h32 h43 h55 h59 h61 h95 h96 h107 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4083,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1115 82),(R u43 Z2175 43),Z3335⟩,⟨(R u65 Z450 65),Z1355,(R u63 Z2402 63),Z3683⟩,⟨Z648,(R u32 Z1515 32),Z2745,Z3880⟩,⟨Z917,Z1886,Z3010,Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2262 112),Z3489⟩,⟨Z518,Z1404,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z670,(R u32 (R (R Z1632 u16 16) u24 24) 32),Z2787,Z3928⟩,⟨Z964,(R u98 Z1937 98),Z3087,Z4009⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4141,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1254,(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨Z546,(R Z1443 u96 96),(R u123 Z2640 123),Z3808⟩,⟨Z751,(R u98 Z1737 98),Z2912,Z3947⟩,⟨Z1025,(R u40 (R u8 Z2027 8) 40),Z3197,Z4028⟩⟩,⟨⟨⟨Z346,Z4157,Z346,Z346⟩,(R u18 Z1303 18),Z2363,Z3613⟩,⟨Z622,(R Z1494 u95 95),Z2692,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u107 107),Z2965,Z3965⟩,⟨Z1065,(R u34 Z2119 34),(R u63 Z3265 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u43 Z2185 43),Z3434⟩,⟨Z460,(R (R Z1367 u31 31) u59 59),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3716⟩,⟨Z653,Z1534,(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨Z934,Z1898,Z3016,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1229 u72 72) u96 96),(R Z2273 u107 107),Z3496⟩,⟨(R u43 Z522 43),(R u32 Z1412 32),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨Z699,(R u34 (R u1 Z1668 1) 34),Z2799,Z3934⟩,⟨(R u18 Z972 18),(R Z1955 u104 104),(R Z3094 u59 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1267,Z2335,Z3574⟩,⟨(R Z562 u107 107),Z1452,Z2656,Z3817⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨Z1032,Z2070,(R Z3201 u61 61),Z4032⟩⟩,⟨⟨⟨Z406,Z4161,Z406,Z406⟩,(R u82 Z1322 82),(R u112 Z2368 112),Z3617⟩,⟨Z627,(R (R Z1499 u95 95) u125 125),Z2696,Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2971,Z3971⟩,⟨Z1072,(R u98 Z2145 98),(R u63 (R u32 Z3271 32) 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R u43 Z2195 43) u59 59),Z3458⟩,⟨Z486,(R u123 Z1383 123),Z2511,Z3722⟩,⟨Z658,Z1546,Z2757,Z3919⟩,⟨Z938,Z1903,(R u127 (R u123 Z3051 123) 127),Z3997⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4125,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1235,(R Z2299 u61 61),Z3528⟩,⟨Z529,Z1423,Z2604,Z3789⟩,⟨Z716,(R u98 (R u65 Z1694 65) 98),Z2805,Z3938⟩,⟨(R u82 Z997 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u123 Z3105 123),Z4017⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4149,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1274,Z2339,Z3579⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),(R Z2673 u36 36),Z3829⟩,⟨(R u112 Z807 112),Z1765,(R u123 Z2940 123),Z3957⟩,⟨Z1044,Z2096,Z3223,Z4037⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),Z2374,Z3632⟩,⟨Z632,(R u32 Z1503 32),Z2706,Z3864⟩,⟨(R u82 Z903 82),Z1854,Z2981,Z3976⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3319,Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4099,Z88,Z88⟩,Z1167,(R u43 Z2227 43),Z3464⟩,⟨(R Z509 u66 66),(R u32 Z1395 32),Z2537,Z3737⟩,⟨Z664,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2779,Z3923⟩,⟨Z951,(R u40 (R u34 Z1916 34) 40),(R u123 (R Z3068 u107 107) 123),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4129,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2311,Z3540⟩,⟨Z539,Z1430,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1731 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3942⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R Z3123 u128 128),Z4022⟩⟩,⟨⟨⟨Z342,Z4153,Z342,Z342⟩,Z1286,(R u112 Z2358 112),Z3593⟩,⟨(R Z615 u68 68),Z1478,Z2681,Z3837⟩,⟨Z830,Z1779,(R u123 Z2953 123),Z3961⟩,⟨Z1057,(R Z2114 u107 107),(R (R Z3227 u125 125) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z443 65),Z1341,(R u63 Z2396 63),Z3641⟩,⟨Z638,Z1508,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u82 Z910 82),Z1874,Z2997,Z3980⟩,⟨(R u82 Z1107 82),Z2166,Z3327,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u43 Z2177 43),Z3337⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R u112 Z2474 112),Z3684⟩,⟨Z650,(R u32 Z1516 32),(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨Z922,Z1892,Z3012,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2266 112),Z3491⟩,⟨(R u43 Z519 43),(R u32 Z1406 32),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z678,Z1659,Z2788,Z3930⟩,⟨Z966,(R u98 Z1938 98),Z3091,Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1256,(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨Z550,(R Z1445 u96 96),(R Z2643 u119 119),Z3809⟩,⟨Z752,(R u98 Z1739 98),Z2921,Z3948⟩,⟨Z1026,Z2064,(R Z3198 u61 61),Z4029⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4158,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1311,Z2364,Z3614⟩,⟨Z624,(R (R Z1495 u95 95) u125 125),Z2693,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u107 107),Z2966,Z3967⟩,⟨Z1069,(R u34 Z2125 34),(R u63 Z3266 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R u43 Z2191 43) u59 59),Z3439⟩,⟨Z469,(R u123 Z1371 123),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3718⟩,⟨Z654,Z1535,Z2753,Z3885⟩,⟨Z935,Z1899,Z3017,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1232 u72 72) u96 96),Z2276,Z3500⟩,⟨Z524,(R u32 Z1413 32),(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),Z2800,Z3935⟩,⟨(R u18 Z974 18),Z1958,(R Z3096 u59 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,Z2336,Z3575⟩,⟨(R Z564 u107 107),Z1453,Z2665,Z3823⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R (R Z2934 u59 59) u61 61),Z3954⟩,⟨Z1037,(R u43 Z2076 43),Z3220,Z4033⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R u112 Z2369 112),Z3618⟩,⟨Z628,Z1500,Z2697,Z3859⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2972,Z3973⟩,⟨Z1074,(R u98 Z2148 98),(R u63 (R u32 Z3273 32) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,(R (R u43 Z2196 43) u59 59),Z3460⟩,⟨Z488,(R u123 Z1387 123),Z2512,Z3724⟩,⟨Z659,(R Z1547 u96 96),Z2767,Z3920⟩,⟨Z948,Z1905,(R u127 (R u123 Z3055 123) 127),Z3998⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,Z1236,(R Z2300 u61 61),Z3536⟩,⟨(R u43 Z530 43),Z1424,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),Z2859,Z3939⟩,⟨(R u82 Z998 82),(R (R Z2006 u104 104) u111 111),(R u123 Z3106 123),Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4150,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1280,Z2349,Z3582⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),Z2678,Z3830⟩,⟨(R u112 Z810 112),(R u43 Z1766 43),(R u123 Z2941 123),Z3958⟩,⟨Z1051,Z2097,(R (R Z3224 u125 125) u128 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),Z2375,Z3633⟩,⟨Z633,(R u32 Z1504 32),Z2719,Z3866⟩,⟨(R u82 Z906 82),Z1866,Z2989,Z3977⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3321,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1176 u95 95),(R u43 Z2233 43),Z3465⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),Z2538,Z3738⟩,⟨Z665,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2781,Z3924⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),Z3071,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,Z2320,Z3542⟩,⟨Z541,Z1436,(R u123 Z2628 123),Z3803⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1732 98),(R (R Z2907 u119 119) u128 128),Z3943⟩,⟨(R u82 Z1011 82),(R u40 Z2014 40),Z3177,Z4024⟩⟩,⟨⟨⟨Z343,Z4154,Z343,Z343⟩,Z1288,(R u112 Z2359 112),Z3594⟩,⟨(R Z616 u68 68),Z1479,Z2683,Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,(R u123 Z2954 123),Z3962⟩,⟨Z1058,Z2115,(R Z3229 u128 128),Z4044⟩⟩,⟨⟨(R u65 Z446 65),Z1343,(R u63 Z2398 63),Z3644⟩,⟨Z645,Z1510,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u82 Z912 82),Z1877,Z2998,Z3981⟩,⟨(R u82 Z1109 82),(R u43 Z2171 43),Z3328,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4088,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R u43 Z2181 43),Z3339⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3686⟩,⟨Z651,Z1532,(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨Z924,Z1893,Z3013,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,(R u112 Z2267 112),Z3493⟩,⟨Z520,(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),Z2793,Z3932⟩,⟨Z967,(R u98 Z1948 98),(R Z3092 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1260,(R (R Z2328 u111 111) u125 125),Z3564⟩,⟨Z555,(R Z1446 u96 96),Z2647,Z3810⟩,⟨Z755,(R u98 Z1740 98),Z2922,Z3949⟩,⟨Z1027,(R u43 Z2065 43),(R Z3199 u61 61),Z4030⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4159,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u82 Z1316 82),Z2365,Z3615⟩,⟨Z625,(R (R Z1496 u95 95) u125 125),Z2694,Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1798 u107 107),Z2968,Z3968⟩,⟨Z1070,(R u34 Z2131 34),(R u63 (R u32 Z3268 32) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R u43 Z2193 43) u59 59),Z3451⟩,⟨Z471,Z1381,Z2488,Z3719⟩,⟨Z656,Z1536,Z2755,Z3886⟩,⟨Z936,Z1900,(R u127 (R u123 Z3045 123) 127),Z3993⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4112,(R Z139 u68 68),(R Z139 u68 68)⟩,(R (R Z1233 u72 72) u96 96),Z2294,Z3506⟩,⟨(R u43 Z525 43),Z1414,(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),Z2802,Z3936⟩,⟨(R u18 (R u4 Z984 4) 18),(R (R Z1984 u7 7) u55 55),(R u123 Z3099 123),Z4015⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1271,Z2337,Z3577⟩,⟨Z568,Z1455,(R Z2670 u36 36),Z3826⟩,⟨(R (R Z776 u95 95) u111 111),(R u43 Z1763 43),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z1038,(R u43 Z2077 43),Z3221,Z4034⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R u112 Z2370 112),Z3619⟩,⟨Z630,(R u32 Z1501 32),Z2699,Z3860⟩,⟨(R u82 Z901 82),(R (R Z1850 u68 68) u104 104),Z2977,Z3974⟩,⟨Z1075,(R u98 Z2151 98),Z3317,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4097,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2223,Z3462⟩,⟨Z498,(R Z1388 u95 95),Z2513,Z3733⟩,⟨Z660,(R Z1552 u96 96),Z2768,Z3921⟩,⟨Z949,(R u40 (R u34 Z1906 34) 40),(R u127 (R u123 Z3057 123) 127),Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,(R Z2302 u61 61),Z3538⟩,⟨(R u43 Z531 43),Z1428,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨Z724,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2881 u24 24) u55 55),Z3940⟩,⟨(R u82 Z1000 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u123 Z3107 123),Z4020⟩⟩,⟨⟨⟨Z340,Z4151,Z340,Z340⟩,Z1283,(R u112 Z2356 112),Z3589⟩,⟨(R Z612 u68 68),(R (R Z1471 u31 31) u61 61),Z2679,Z3833⟩,⟨(R u112 Z816 112),(R Z1769 u36 36),(R u123 Z2942 123),Z3959⟩,⟨Z1052,Z2109,(R (R Z3225 u125 125) u128 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),Z2380,Z3635⟩,⟨Z634,Z1506,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u82 Z907 82),Z1867,Z2991,Z3978⟩,⟨(R (R Z1100 u6 6) u24 24),(R u98 Z2160 98),Z3323,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2239,Z3467⟩,⟨Z512,(R u32 Z1400 32),Z2539,Z3739⟩,⟨Z666,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2782,Z3926⟩,⟨Z961,(R u34 Z1922 34),Z3085,Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨Z543,Z1440,(R u123 Z2629 123),Z3805⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1735 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3944⟩,⟨(R Z1021 u68 68),(R u40 (R u8 Z2015 8) 40),Z3194,Z4026⟩⟩,⟨⟨⟨Z344,Z4155,Z344,Z344⟩,(R u18 Z1293 18),Z2361,Z3595⟩,⟨Z618,Z1481,Z2690,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2958,Z3963⟩,⟨Z1063,(R Z2116 u107 107),(R u63 Z3235 63),Z4045⟩⟩,⟨⟨(R u65 Z447 65),Z1344,(R u63 (R u43 Z2399 43) 63),Z3665⟩,⟨Z646,(R u32 Z1513 32),Z2732,Z3876⟩,⟨(R u82 Z914 82),Z1880,Z3003,Z3982⟩,⟨(R u82 Z1113 82),(R u43 Z2172 43),Z3331,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R u43 Z2183 43),Z3341⟩,⟨Z459,(R (R Z1366 u31 31) u59 59),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3688⟩,⟨Z652,Z1533,(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨Z926,Z1894,Z3015,Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R u112 Z2268 112),Z3495⟩,⟨(R u43 Z521 43),(R u32 Z1411 32),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 (R u1 Z1666 1) 34),Z2794,Z3933⟩,⟨Z970,(R u98 Z1950 98),(R Z3093 u59 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1262,Z2329,Z3572⟩,⟨(R Z560 u107 107),Z1447,Z2652,Z3813⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1742 98),Z2932,Z3951⟩,⟨Z1031,(R u43 Z2067 43),(R Z3200 u61 61),Z4031⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4160,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u82 Z1319 82),(R u112 Z2367 112),Z3616⟩,⟨Z626,(R (R Z1497 u95 95) u125 125),Z2695,Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2969,Z3969⟩,⟨Z1071,(R u34 Z2134 34),(R u63 Z3269 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R u43 Z2194 43) u59 59),Z3452⟩,⟨Z472,(R u123 Z1382 123),Z2499,Z3721⟩,⟨Z657,Z1545,Z2756,Z3918⟩,⟨Z937,Z1901,(R u127 (R u123 Z3049 123) 127),Z3994⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4113,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,(R (R Z1234 u72 72) u96 96),(R Z2297 u61 61),Z3517⟩,⟨(R u43 Z528 43),Z1418,Z2594,Z3787⟩,⟨Z713,(R u98 (R u65 Z1692 65) 98),Z2804,Z3937⟩,⟨(R u18 Z985 18),Z1997,(R u123 Z3100 123),Z4016⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4148,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1273,Z2338,Z3578⟩,⟨(R u4 Z573 4),Z1464,(R Z2671 u36 36),Z3828⟩,⟨Z804,(R u43 Z1764 43),(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨Z1039,(R u43 Z2080 43),Z3222,Z4036⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R u112 Z2371 112),Z3620⟩,⟨Z631,(R u32 Z1502 32),Z2700,Z3861⟩,⟨(R u82 Z902 82),Z1852,Z2978,Z3975⟩,⟨Z1076,(R u98 Z2154 98),Z3318,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4098,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1161,(R u43 Z2226 43),Z3463⟩,⟨(R Z506 u66 66),Z1394,Z2525,Z3735⟩,⟨Z663,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2778,Z3922⟩,⟨Z950,(R u34 Z1910 34),(R u127 (R u123 Z3062 123) 127),Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4128,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1241,Z2307,Z3539⟩,⟨(R u43 Z532 43),Z1429,(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1730 98),Z2898,Z3941⟩,⟨(R u82 Z1007 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3111,Z4021⟩⟩,⟨⟨⟨Z341,Z4152,Z341,Z341⟩,Z1285,(R u112 Z2357 112),Z3591⟩,⟨(R Z613 u68 68),(R (R Z1473 u31 31) u61 61),Z2680,Z3835⟩,⟨(R (R Z824 u72 72) u96 96),Z1778,(R u123 Z2952 123),Z3960⟩,⟨Z1053,(R Z2112 u107 107),(R (R Z3226 u125 125) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z441 65),(R u82 Z1334 82),(R u63 (R u43 Z2394 43) 63),Z3639⟩,⟨Z637,Z1507,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u82 Z909 82),Z1872,Z2992,Z3979⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3325,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2261 112),Z3488⟩,⟨(R u43 Z516 43),(R u32 Z1401 32),(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z669,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2783,Z3927⟩,⟨Z962,(R u98 Z1936 98),Z3086,Z4008⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,(R Z2324 u111 111),Z3553⟩,⟨Z544,(R Z1441 u96 96),(R u123 Z2635 123),Z3806⟩,⟨(R (R Z750 u7 7) u31 31),(R u98 Z1736 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3945⟩,⟨Z1023,(R u40 (R u8 Z2021 8) 40),Z3195,Z4027⟩⟩,⟨⟨⟨Z345,Z4156,Z345,Z345⟩,(R u18 Z1299 18),Z2362,Z3596⟩,⟨Z621,Z1490,Z2691,Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1793 u107 107),(R Z2963 u125 125),Z3964⟩,⟨Z1064,Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4046⟩⟩,⟨⟨(R u65 Z449 65),Z1349,(R u63 (R u43 Z2401 43) 63),Z3682⟩,⟨Z647,(R u32 Z1514 32),Z2736,Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),Z1881,Z3004,Z3983⟩,⟨(R u82 Z1114 82),(R u43 Z2174 43),Z3333,Z4080⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
