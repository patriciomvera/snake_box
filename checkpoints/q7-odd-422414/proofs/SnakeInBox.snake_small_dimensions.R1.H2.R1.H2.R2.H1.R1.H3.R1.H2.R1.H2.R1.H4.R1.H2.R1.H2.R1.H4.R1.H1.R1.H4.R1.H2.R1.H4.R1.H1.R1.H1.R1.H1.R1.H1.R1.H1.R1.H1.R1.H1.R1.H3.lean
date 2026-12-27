import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s423002 : Store4 := (node (node (node (node (node (lf 155655) (lf 103916399665309) (lf 1657386792527921200) (lf 155655)) (node (lf 12013723795) (lf 129207314800843) (lf 3293443) (lf 12013723795)) (node (lf 53330676293657) (lf 1540279456911474710) (lf 3375473) (lf 53330676293657)) (node (lf 11745443982) (lf 63229100089443) (lf 11745443982) (lf 11745443982))) (node (node (lf 13356032135) (lf 1432179869768663086) (lf 134156727763122) (lf 13356032135)) (node (lf 10256632912558071889926) (lf 1504246261309063238) (lf 3522845) (lf 10256632912558071889926)) (node (lf 1368103) (lf 53332287234073) (lf 3187075) (lf 1368103)) (node (lf 133603213598867) (lf 127008761233574) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624270987) (lf 56630151012359) (lf 139104933028053) (lf 13624270987)) (node (lf 84628054252200188107210760) (lf 132505178595473) (lf 3162443) (lf 84628054252200188107210760)) (node (lf 7046832169) (lf 1558296054712582170) (lf 1425454) (lf 7046832169)) (node (lf 30239992635415) (lf 1117020816129196200) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 113811198697611) (lf 13490512009) (lf 16712007896) (lf 113811198697611)) (node (lf 120409073868939) (lf 1089990970819895442) (lf 3375457) (lf 120409073868939)) (node (lf 837765199746654346) (lf 139103053652125) (lf 138553498501216) (lf 837765199746654346)) (node (lf 103916399648923) (lf 68726792478765) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 1204363) (lf 106115557138589) (lf 16175169768) (lf 1204363)) (node (lf 14161436819) (lf 1679437) (lf 3482023) (lf 14161436819)) (node (lf 106113677893777) (lf 14564384919) (lf 3506545) (lf 106113677893777)) (node (lf 62125695688721) (lf 15705358563) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 110512261243017) (lf 1581216) (lf 68727597867123) (lf 110512261243017)) (node (lf 118209782161559) (lf 936862535504150670) (lf 3326245) (lf 118209782161559)) (node (lf 100616656707719) (lf 136903762043081) (lf 3416479) (lf 100616656707719)) (node (lf 4094107701) (lf 66528037642313) (lf 4094107701) (lf 4094107701))) (node (node (lf 15944059559947) (lf 127008023109831) (lf 1117027414004367540) (lf 15944059559947)) (node (lf 972865490711134356) (lf 1728595) (lf 3408207) (lf 972865490711134356)) (node (lf 127554691580040) (lf 1810525) (lf 1687630) (lf 127554691580040)) (node (lf 12282380438) (lf 1630362445917470762) (lf 12282380438) (lf 12282380438))) (node (node (lf 26939175854093) (lf 14564270217) (lf 1711436585662906428) (lf 26939175854093)) (node (lf 85837127663781805736280084) (lf 5704933397) (lf 3490145) (lf 85837127663781805736280084)) (node (lf 3020251149) (lf 1843407) (lf 3020251149) (lf 3020251149)) (node (lf 103366643826842) (lf 132507057873101) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 4764917767) (lf 139101174472861) (lf 1666395641519816786) (lf 4764917767)) (node (lf 46731190542357) (lf 14027432139) (lf 3211535) (lf 46731190542357)) (node (lf 123708011454609) (lf 972895731106496662) (lf 3473779) (lf 123708011454609)) (node (lf 11289668611578937106450) (lf 1612345848116297766) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 5033271307) (lf 1745101) (lf 13724918087124272185396) (lf 5033271307)) (node (lf 963853893275631750) (lf 62128917192783) (lf 3162419) (lf 963853893275631750)) (node (lf 127005875364007) (lf 136904298930377) (lf 3539325) (lf 127005875364007)) (node (lf 12148170901) (lf 132506789404873) (lf 12148170901) (lf 12148170901))) (node (node (lf 918828892453707914) (lf 1035941177416278150) (lf 1693419988130267224) (lf 918828892453707914)) (node (lf 50029725442067) (lf 63227757748243) (lf 3424599) (lf 50029725442067)) (node (lf 129204361732267) (lf 68725987057749) (lf 1884262) (lf 129204361732267)) (node (lf 66524816023607) (lf 129758144512202) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 82208726765350394861289480) (lf 58829979623499) (lf 139104597410012) (lf 82208726765350394861289480)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3359079) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 123159933796558) (lf 15906218155) (lf 15906218155)) (node (lf 68723570860061) (lf 130307900154029) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11208351879) (lf 532527) (lf 134706483716275) (lf 11208351879)) (node (lf 47830433718291) (lf 15906513101) (lf 3522841) (lf 47830433718291)) (node (lf 1417385) (lf 53332287348761) (lf 3408249) (lf 1417385)) (node (lf 133602810945683) (lf 128108608413863) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 5033517067) (lf 56630151028807) (lf 136905641320629) (lf 5033517067)) (node (lf 48932092846101) (lf 62127843385361) (lf 3178821) (lf 48932092846101)) (node (lf 1035923583082487942) (lf 1794139) (lf 1277980) (lf 1035923583082487942)) (node (lf 1098981675319574676) (lf 136905372803273) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 9961593105863866925062) (lf 5973352521) (lf 136905641238745) (lf 9961593105863866925062)) (node (lf 10404369013426299748362) (lf 133605092909203) (lf 3440987) (lf 10404369013426299748362)) (node (lf 102816082649227) (lf 139103053766861) (lf 2031736) (lf 102816082649227)) (node (lf 66524816023577) (lf 1062978719843958954) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1812127763) (lf 12175328519691929477130) (lf 3162371) (lf 1812127763)) (node (lf 53328528777241) (lf 16443482325) (lf 3506535) (lf 53328528777241)) (node (lf 3288719399) (lf 1585320401054597152) (lf 3288719399) (lf 3288719399)) (node (lf 106115557187765) (lf 1135037413930401964) (lf 106115557187765) (lf 106115557187765))))) (node (node (node (node (lf 141838208024582) (lf 139100906021045) (lf 1657386792527724592) (lf 141838208024582)) (node (lf 14161207443) (lf 129206509461643) (lf 3326211) (lf 14161207443)) (node (lf 53330676293649) (lf 1540279456911376406) (lf 3408241) (lf 53330676293649)) (node (lf 11745411214) (lf 194620672491619) (lf 11745411214) (lf 11745411214))) (node (node (lf 13745036271623) (lf 1581121) (lf 1099011914909499570) (lf 13745036271623)) (node (lf 100615582834835) (lf 1504246261309063182) (lf 3178789) (lf 100615582834835)) (node (lf 100617059377319) (lf 66526963769369) (lf 3219847) (lf 100617059377319)) (node (lf 837769598330101906) (lf 1908841) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11476885643) (lf 127007486189767) (lf 139104933028021) (lf 11476885643)) (node (lf 88520954929301) (lf 132506252353741) (lf 3244363) (lf 88520954929301)) (node (lf 11342766217) (lf 1558295504352788506) (lf 1490998) (lf 11342766217)) (node (lf 100617327796375) (lf 1117024664621220008) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 113811198697607) (lf 14564335817) (lf 2072701) (lf 113811198697607)) (node (lf 981870491076804746) (lf 1744981) (lf 3408225) (lf 981870491076804746)) (node (lf 1053937981860438154) (lf 8265136760400524181660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103916399583387) (lf 68727060930637) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 9799024774) (lf 139101174472885) (lf 16175169744) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 5167996941) (lf 3514795) (lf 7748434236364146507923)) (node (lf 123708011454621) (lf 14430134471) (lf 3359091) (lf 123708011454621)) (node (lf 62125695672337) (lf 16242229475) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 900812294115631238) (lf 178126521466952) (lf 68727329415221) (lf 900812294115631238)) (node (lf 118209782145171) (lf 1712209) (lf 3309867) (lf 118209782145171)) (node (lf 127005875314855) (lf 136903762043033) (lf 3441021) (lf 127005875314855)) (node (lf 7852204085) (lf 66528037642281) (lf 7852204085) (lf 7852204085))) (node (node (lf 24740957921293) (lf 127007486173319) (lf 1135041812513849524) (lf 24740957921293)) (node (lf 972861642219094152) (lf 63227757764691) (lf 3440975) (lf 972861642219094152)) (node (lf 1400875) (lf 68725987057755) (lf 1753174) (lf 1400875)) (node (lf 100617260679318) (lf 1630362445917274154) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 26939175837705) (lf 15638012041) (lf 1711436585126035516) (lf 26939175837705)) (node (lf 85837127663781805736280076) (lf 7852433429) (lf 3514795) (lf 85837127663781805736280076)) (node (lf 4094042157) (lf 1794263) (lf 4094042157) (lf 4094042157)) (node (lf 103366643761306) (lf 132507057873069) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 79187223900077411688054791) (lf 9298010295745849426076) (lf 1666395641519816754) (lf 79187223900077411688054791)) (node (lf 117108257235091) (lf 14832738507) (lf 3490065) (lf 117108257235091)) (node (lf 1008894837687255184) (lf 1777753) (lf 3309941) (lf 1008894837687255184)) (node (lf 102816619602099) (lf 1612345848116068390) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1812062219) (lf 14228750536) (lf 13724936101522781667380) (lf 1812062219)) (node (lf 1253401) (lf 53331750412305) (lf 3244351) (lf 1253401)) (node (lf 127005338427527) (lf 136904298930329) (lf 3383707) (lf 127005338427527)) (node (lf 16443154611) (lf 132506789404841) (lf 16443154611) (lf 16443154611))) (node (node (lf 1171471) (lf 1035945575462789254) (lf 1693419988130267192) (lf 1171471)) (node (lf 50029725442059) (lf 133605092925651) (lf 3473751) (lf 50029725442059)) (node (lf 102815948431499) (lf 68725987057741) (lf 1917034) (lf 102815948431499)) (node (lf 31339772715033) (lf 129758144512170) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 114909770817679) (lf 58829979639883) (lf 139104597409980) (lf 114909770817679)) (node (lf 1318945) (lf 14295916693) (lf 3408231) (lf 1318945)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311901) (lf 139104396091565) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 13355835527) (lf 483383) (lf 133605898215603) (lf 13355835527)) (node (lf 30238247673863) (lf 15906611405) (lf 3244315) (lf 30238247673863)) (node (lf 1482921) (lf 66526426882121) (lf 3424633) (lf 1482921)) (node (lf 102816619585683) (lf 127008828350631) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476770955) (lf 56630687899719) (lf 139104664576213) (lf 11476770955)) (node (lf 84626873552489231146975240) (lf 62128917192721) (lf 3227973) (lf 84626873552489231146975240)) (node (lf 1035927981128999046) (lf 50033349713947) (lf 119857237147676) (lf 1035927981128999046)) (node (lf 1499191) (lf 136905372803241) (lf 1499191) (lf 1499191))) (node (node (lf 96216999387275) (lf 7047159881) (lf 136905574121688) (lf 96216999387275)) (node (lf 102814874558603) (lf 133605361344659) (lf 3473755) (lf 102814874558603)) (node (lf 129205167055019) (lf 139103322218709) (lf 2064508) (lf 129205167055019)) (node (lf 66524279021593) (lf 129207784521898) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 12013707411) (lf 129206509478091) (lf 3187075) (lf 12013707411)) (node (lf 53328528777233) (lf 16443416725) (lf 3359083) (lf 53328528777233)) (node (lf 3154468903) (lf 15101272225) (lf 3154468903) (lf 3154468903)) (node (lf 106115557187757) (lf 1135039063399170220) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1138823) (lf 103916399599773) (lf 1657386792259289136) (lf 1138823)) (node (lf 12013756563) (lf 129207314768011) (lf 3350935) (lf 12013756563)) (node (lf 106113677893785) (lf 1540278906820018198) (lf 3441009) (lf 106113677893785)) (node (lf 96218677297294) (lf 194621209395299) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 40133852274697) (lf 1581244) (lf 133605831098546) (lf 40133852274697)) (node (lf 118207768879251) (lf 1504246261309030414) (lf 3227941) (lf 118207768879251)) (node (lf 96218610196615) (lf 136903762043093) (lf 3375485) (lf 96218610196615)) (node (lf 1089973376486105234) (lf 66528037642343) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13624369291) (lf 127008023060679) (lf 136905641074869) (lf 13624369291)) (node (lf 88520954929289) (lf 132506252353737) (lf 3342667) (lf 88520954929289)) (node (lf 15637749927) (lf 14698569931) (lf 1523770) (lf 15637749927)) (node (lf 100617260679318) (lf 1925227) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 927820697673220230) (lf 15638077641) (lf 1711436585663037532) (lf 927820697673220230)) (node (lf 1286173) (lf 5973385299) (lf 3440993) (lf 1286173)) (node (lf 1053944578930204810) (lf 1843419) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102816351084699) (lf 68727060930605) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1105927) (lf 106115557073053) (lf 16175136976) (lf 1105927)) (node (lf 15944596496403) (lf 6241787981) (lf 3408135) (lf 15944596496403)) (node (lf 106113677861009) (lf 118211661586583) (lf 3391859) (lf 106113677861009)) (node (lf 62125695639569) (lf 16242262243) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1138699) (lf 1679561) (lf 68727597867093) (lf 1138699)) (node (lf 118209782145159) (lf 62127843434573) (lf 3326251) (lf 118209782145159)) (node (lf 127004935774343) (lf 136904298930389) (lf 3473789) (lf 127004935774343)) (node (lf 7852171285) (lf 62129453998121) (lf 7852171285) (lf 7852171285))) (node (node (lf 42333143965709) (lf 127008023044231) (lf 1135043461982617780) (lf 42333143965709)) (node (lf 972865490711134344) (lf 63227623530515) (lf 3490127) (lf 972865490711134344)) (node (lf 10994520702001000833034) (lf 53332555816989) (lf 1785946) (lf 10994520702001000833034)) (node (lf 12282282134) (lf 130307900334251) (lf 12282282134) (lf 12282282134))) (node (node (lf 44531361882121) (lf 1663051) (lf 139104664527069) (lf 44531361882121)) (node (lf 85837127663781805736230924) (lf 14564368595) (lf 3162467) (lf 85837127663781805736230924)) (node (lf 90673421238059478307651596) (lf 1794255) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102816283967642) (lf 139104127639757) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355786375) (lf 532539) (lf 1666395641519685682) (lf 13355786375)) (node (lf 954862087519248530) (lf 15906480331) (lf 3211543) (lf 954862087519248530)) (node (lf 1008911880453062800) (lf 66526426882133) (lf 3252619) (lf 1008911880453062800)) (node (lf 133602945179827) (lf 1612345298024710182) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5033287691) (lf 1630279) (lf 139104933028083) (lf 5033287691)) (node (lf 48929945346069) (lf 62127843434513) (lf 3350935) (lf 48929945346069)) (node (lf 127005875298439) (lf 136903761928345) (lf 1179664) (lf 127005875298439)) (node (lf 16443220149) (lf 136904835915977) (lf 16443220149) (lf 16443220149))) (node (node (lf 43431850270727) (lf 5973286983) (lf 1693419988130136120) (lf 43431850270727)) (node (lf 50031738724379) (lf 133605361361107) (lf 3490135) (lf 50031738724379)) (node (lf 129205167038635) (lf 68725987057693) (lf 1966192) (lf 129205167038635)) (node (lf 66524279136281) (lf 1062978719843958954) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 936828446616682632) (lf 12175256455500821782538) (lf 139104597278908) (lf 936828446616682632)) (node (lf 18143888220177) (lf 14832836821) (lf 3424615) (lf 18143888220177)) (node (lf 15906218125) (lf 1585320401323098144) (lf 15906218125) (lf 15906218125)) (node (lf 68723570810909) (lf 132507057627309) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 11208417415) (lf 483375) (lf 134156727894226) (lf 11208417415)) (node (lf 47830433718279) (lf 15906480269) (lf 3277083) (lf 47830433718279)) (node (lf 1482925) (lf 66526426882073) (lf 3449251) (lf 1482925)) (node (lf 133603213631667) (lf 127558852821190) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403045515) (lf 56630687948871) (lf 139104664576181) (lf 10403045515)) (node (lf 84628054144109948558278664) (lf 132505178595533) (lf 3293509) (lf 84628054144109948558278664)) (node (lf 1384489) (lf 1558296054712647754) (lf 123155772080156) (lf 1384489)) (node (lf 3825655859) (lf 132506789159081) (lf 3825655859) (lf 3825655859))) (node (node (lf 96216999387271) (lf 14564270279) (lf 16712106216) (lf 96216999387271)) (node (lf 120409073885339) (lf 981902380739747986) (lf 3539291) (lf 120409073885339)) (node (lf 129204361715851) (lf 139103322218701) (lf 123159932829786) (lf 129204361715851)) (node (lf 1531963) (lf 1941613) (lf 1531963) (lf 1531963))) (node (node (lf 14161191059) (lf 129207314784459) (lf 3195139) (lf 14161191059)) (node (lf 53330676293661) (lf 1761367) (lf 3441003) (lf 53330676293661)) (node (lf 96218677297294) (lf 15101206689) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115557187741) (lf 1974385) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1204359) (lf 139100906021037) (lf 132507057856721) (lf 1204359)) (node (lf 14161240211) (lf 981897982156300426) (lf 3449251) (lf 14161240211)) (node (lf 123705863938201) (lf 14564384979) (lf 3457393) (lf 123705863938201)) (node (lf 62126769446959) (lf 133606435250403) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 92918464454791) (lf 12953551008) (lf 2007157) (lf 92918464454791)) (node (lf 100615582834823) (lf 14027448463) (lf 3309861) (lf 100615582834823)) (node (lf 127005338443943) (lf 136904298930391) (lf 3391869) (lf 127005338443943)) (node (lf 3825639475) (lf 62129454243913) (lf 3825639475) (lf 3825639475))) (node (node (lf 13624500363) (lf 127007083520135) (lf 1135043461982863540) (lf 13624500363)) (node (lf 119307817394327) (lf 132506252353681) (lf 3359055) (lf 119307817394327)) (node (lf 15637749897) (lf 990912328639266970) (lf 1572928) (lf 15637749897)) (node (lf 12282380454) (lf 1630362445917470794) (lf 12282380454) (lf 12282380454))) (node (node (lf 1187857) (lf 15638143177) (lf 1711436585663037500) (lf 1187857)) (node (lf 15944730714125) (lf 7852433491) (lf 3473761) (lf 15944730714125)) (node (lf 3288703019) (lf 1843415) (lf 3288703019) (lf 3288703019)) (node (lf 103366643826858) (lf 139104396091627) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 4764852231) (lf 139101174472877) (lf 1990771) (lf 4764852231)) (node (lf 29139004497941) (lf 5436448781) (lf 3326221) (lf 29139004497941)) (node (lf 123708011454617) (lf 14430036119) (lf 3424627) (lf 123708011454617)) (node (lf 1466419) (lf 1612345848116297798) (lf 1466419) (lf 1466419))) (node (node (lf 1812045835) (lf 1745097) (lf 68727597867061) (lf 1812045835)) (node (lf 819738705199775878) (lf 62127843434569) (lf 3522861) (lf 819738705199775878)) (node (lf 100617059360903) (lf 136903762026649) (lf 3506557) (lf 100617059360903)) (node (lf 12685058227) (lf 136905372803303) (lf 12685058227) (lf 12685058227))) (node (node (lf 9887797121270329483274) (lf 963883583378350214) (lf 2039929) (lf 9887797121270329483274)) (node (lf 1269787) (lf 63228026216531) (lf 3359063) (lf 1269787)) (node (lf 102816082665643) (lf 68725718605853) (lf 1835104) (lf 102816082665643)) (node (lf 31339772813337) (lf 130307900137643) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 44533509398541) (lf 58829174317131) (lf 139104664527037) (lf 44533509398541)) (node (lf 8117414157133615939732) (lf 14832804051) (lf 3342691) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 1761487) (lf 12684992683) (lf 12684992683)) (node (lf 1548349) (lf 139104127639725) (lf 1548349) (lf 1548349)))) (node (node (node (lf 10134610055) (lf 532535) (lf 1666395090623021106) (lf 10134610055)) (node (lf 1237015) (lf 14832771277) (lf 3490073) (lf 1237015)) (node (lf 160532187676712) (lf 66526963769431) (lf 3375481) (lf 160532187676712)) (node (lf 133603213615283) (lf 128108608643239) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5033385995) (lf 47834058006599) (lf 136905641320661) (lf 5033385995)) (node (lf 48929945329673) (lf 62128917192777) (lf 3547567) (lf 48929945329673)) (node (lf 819750800968704134) (lf 8265118743802991411352) (lf 1245208) (lf 819750800968704134)) (node (lf 16443154581) (lf 136904835915945) (lf 16443154581) (lf 16443154581))) (node (node (lf 43433863553039) (lf 7047028807) (lf 1693419987324829752) (lf 43433863553039)) (node (lf 10404224881745549475850) (lf 133604958691475) (lf 3359067) (lf 10404224881745549475850)) (node (lf 129204227498123) (lf 139103053766869) (lf 1982578) (lf 129204227498123)) (node (lf 66524279119897) (lf 129758144315562) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 936836693155233928) (lf 12175328513094859710474) (lf 139104060407996) (lf 936836693155233928)) (node (lf 35736342732825) (lf 16443449557) (lf 3457383) (lf 35736342732825)) (node (lf 1433647) (lf 1585320401323032608) (lf 1433647) (lf 1433647)) (node (lf 68723570745373) (lf 1080994218401956012) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 13355901063) (lf 450607) (lf 134156727894194) (lf 13355901063)) (node (lf 47832447000599) (lf 1695823) (lf 3490077) (lf 47832447000599)) (node (lf 12081004712) (lf 53332287332377) (lf 3506553) (lf 12081004712)) (node (lf 133602945163411) (lf 127558852821158) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 11476787339) (lf 47834057990151) (lf 134706483601589) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 132505178595529) (lf 3342661) (lf 84628054252200188107210772)) (node (lf 3825606697) (lf 1558296054712647706) (lf 138548935098396) (lf 3825606697)) (node (lf 3825655847) (lf 1080992019110232232) (lf 3825655847) (lf 3825655847))) (node (node (lf 113811198713999) (lf 15638012103) (lf 16712106200) (lf 113811198713999)) (node (lf 120409073868947) (lf 1089988771796639890) (lf 3318163) (lf 120409073868947)) (node (lf 129205167022219) (lf 139103053717661) (lf 138553095848026) (lf 129205167022219)) (node (lf 103916399648939) (lf 68727060930667) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403111059) (lf 129206375243915) (lf 3260675) (lf 10403111059)) (node (lf 53328528744465) (lf 1540279456911474758) (lf 3285391) (lf 53328528744465)) (node (lf 11745444006) (lf 1859683) (lf 11745444006) (lf 11745444006)) (node (lf 139101174472891) (lf 1657386792527921232) (lf 139101174472891) (lf 139101174472891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ca2b1c2b10541 0x14cc278456584c6 0x15a628e851a8acf 0x2a2b5c3870739) (w 0x1474272456d85b2 0xe94228456f8a36 0x15ce2b385168ae3 0x129a2bac2bb0a69)) (q (w 0x8ac08b84bd09be 0x13de24484f68aef 0x2a2bcc1450785 0x15922bdc0170082) (w 0x14cc28042918522 0x124e27584928afb 0x15fe053812f0399 0x16062a0815b0a89))) (q (q (w 0x160e15d80ff06f1 0x12c22c2c1a10015 0x15f427844b18a42 0x60402083d689e3) (w 0x149c29484e28b0f 0x153a2c5c3770b13 0x8442ad4107820e 0x13ac27442118a8e)) (q (w 0x133627584cc8b1b 0x135a10dc21b0a89 0x163e27084d78a66 0x8ca2c8c4d70a49) (w 0x2a1adc35d06b6 0x164e142835d85b6 0x133a268c51d09a1 0x165628b84cf8a66)))) (q (q (q (w 0x8ca2cbc2150a8d 0x133c270435986b2 0x149e29485268b33 0xdda2cdc145023d) (w 0x8aa245c48b09d2 0x87c2a1459d8972 0x12a22cfc541043f 0x612242c117090a)) (q (w 0x150a254c15900c2 0x7ec1124217842e 0x118421c859a8b43 0x56c1eb459b88be) (w 0x169629984c68b47 0xc0c1c984f709a5 0x16a608782288b4f 0x15122d5c1af038d))) (q (q (w 0x132a10ec541043a 0x4c40c245ad8a3a 0x1514254800a8b5f 0x151c10c85408953) (w 0x16c61d283928433 0x10122d9c5510aaa 0x15541d285b309e2 0xe042a945b38aa2)) (q (w 0x6c404a45b58aae 0x6c62d98558812b 0x16ce03081590301 0xf022dbc1450819) (w 0x16e6205840904ca 0x79a2ddc1230305 0x7222dec1f90326 0x10322dfc0a30336))))) (q (q (q (q (w 0x141a131c26304ce 0xd3c2ae44898912 0xf5a283c53d0ac2 0xfea29ec16f02e6) (w 0x14cc27d455d8532 0x143e28e850e8ac3 0x142a27dc57d09f5 0xa641fc450b8a66)) (q (w 0x1032299c40d0812 0x13ec1e445c18782 0x145c22b44fb87fe 0x11a4243852a8b87) (w 0x149c28c44878a36 0x171629084788a37 0x171e08b80030946 0x14322e4c4290ab1))) (q (q (w 0x14a427945cb8a52 0x17242ad450d8a1a 0x11ec23c80028a53 0x11ee293850288f3) (w 0x2a15fc2bf0465 0x1041ed450380fe 0x15f426345c9807e 0xd5e1ab8358898f)) (q (w 0xb7a1acc16f0301 0x148426042df85e2 0x15f61ef846a8983 0x13d22e6c3df0805) (w 0x9a4119451d8a3a 0xcc4119426985ee 0x173e2b983908663 0x8ac00185c50971)))) (q (q (q (w 0x23401280230973 0x3d405f80c10122 0x2fe1628232804b 0x7b2060c37f083d) (w 0x97412740f5833a 0x171615d8378858b 0x1072284c4eb0a11 0x2b400545d185f2)) (q (w 0x67421245d38156 0xe6e1cd838a8bab 0xf1a2ebc173023d 0x16641bc43c787be) (w 0x41411345998606 0xcc619683308bb3 0x79a05fc2c3017d 0xd02161c1b3036a))) (q (q (w 0x163c1ba45db8696 0x142427445dd867e 0x14260ce841e89d3 0x177e08f83ef0899) (w 0xe7a07ac15f01e9 0x5c40b045e18766 0x179609481cc8bc7 0x8aa2ecc1fd0bb1)) (q (w 0x4b42f044bf897e 0xf6a096c11f07f6 0x16622f0c3fb02e2 0xe3a080c09f0202) (w 0x1352278c3ff09e2 0x57c2c244d589d6 0xdbc12982a88b33 0x179e2cc816084a7)))))) (q (q (q (q (q (w 0x71c0e4801d0271 0x163e2c783768bd3 0x872219c1ab0865 0xc022f5c21903fe) (w 0x11822f6c4e509a2 0x4ac1cf45ef876e 0x12ec11545f1876e 0xffc23d84648977)) (q (w 0xe7c010824e8be7 0x15e41d045f5873a 0x77c0d14579873a 0x17e61d7845a8bef) (w 0xefa2fdc26d07ad 0x12f411545fd828a 0x10940d9844c8457 0x15bc22844bd883a))) (q (q (w 0x180608782188bff 0xf4c1e88047050d 0x13d62d684f48c07 0x2a2d6c23d0541) (w 0x1ec04a46058102 0x25605385e480f7 0xa080c3190201 0x120c00144818902)) (q (w 0x11f623e80028907 0x4a001c47f0005 0x128c08b4013891a 0x1236252811688ff) (w 0x5b208bc4a7022d 0x12cc110416d895e 0x125e27584968443 0x126224fc4eb093d)))) (q (q (q (w 0x12dc2504499896e 0x5b625b816c8943 0x11f2251c52109d9 0x1454246447d8a46) (w 0x129628a84ba891b 0x1202001c4ff0005 0x137c115448189be 0x123e25a848e8457)) (q (w 0x120a253c4b50959 0x4d40d14483896a 0x2c12682dc895b 0x9cc2d644af8112) (w 0xfe408c85c08967 0x9642bb44b58816 0x12ee0218162896f 0x137e22a85950601))) (q (q (w 0x1092177c2ef0ba1 0xd02178c41f05e2 0x35423584eb8b22 0xb72276c1f1069e) (w 0x11ec23344ff8112 0x1426213850888f7 0x15602a82410549 0xcfa120c52709e5)) (q (w 0x27c26f44f38b22 0x354279846889bf 0x27c18044f383e2 0x148600c800a8a2b) (w 0x115226fc1d509bd 0x10a41a781f3090e 0x13ce1a784f2890f 0x15da291c209023d))))) (q (q (q (q (w 0x15da2c8c3e507c6 0x8f41c743e187c2 0x16560fe821c8aef 0xd7e1af83610465) (w 0x104a1b0c3df08c9 0xe1c1e845ad8706 0x10ce21984568b83 0x174621d82d30839)) (q (w 0x732219c43308a1 0x9f41e845e58256 0xd413c460787d2 0xdd213cc2a50542) (w 0xd82304c4690b12 0xa141a343618852 0x97c1cf460b81c2 0x17b41ba425f8742))) (q (q (w 0x170414986028bdb 0x36c0f5460d870e 0xa1c00482dc8c1f 0x184e0f784688c23) (w 0xdda30ac19d038d 0x109c22e461786aa 0x186e260859c8c33 0x11aa263c4c70805)) (q (w 0x187e1bb861d8b12 0x4da310c35503e2 0x188e1cf839d0042 0xc9619483250465) (w 0xca61ce825d0be9 0xcd619a832f0465 0xa5e17a82970ac9 0x187a2b2c3ed0465)))) (q (q (q (w 0x80c23a461f86aa 0x6d422546258886 0x18a62f7811e8c4f 0x122e29782ab0915) (w 0x47a017c02f0971 0x724095862b8326 0x5542e9862d839a 0x17bc31145d382be)) (q (w 0x148e10685228c5f 0x13fe20e84ff083d 0x11fa2f4c19d0bd1 0x9da1c2c3850946) (w 0x4e2260c59d0982 0x1452318c3bb075e 0x3ec1bb45158632 0xdc26040fb8576))) (q (q (w 0x18d608982288c67 0xdd231bc42908d1 0x82c08f456f8ade 0x18ee28d84508c73) (w 0x8ca31ec0e10015 0x424113463f85ae 0x8ac28984308c83 0x184e21386128863)) (q (w 0x7b215ec2bd057d 0x184c21042bf8342 0x8ac289461383d2 0xffc27483788a27) (w 0x17fe2ff837889d3 0xc02321c23107ed 0xa5c22d4645859e 0xd5430e8374852f))))))) (q (q (q (q (q (q (w 0x192617b844a8c8f 0xd54304464b88ba 0xb340de81908c13 0x12c41c184110826) (w 0x1644242847f09de 0x10bc21685908323 0xeac1d48190837b 0x15c40fb81f503e2)) (q (w 0xd84232845508a2 0x1384285842908d2 0x13942b484e30a4e 0x128c0d385ac8323) (w 0xea41ef859d0b22 0x15c4233835106a6 0x10a4234845508a2 0x138c29384e10a16))) (q (q (w 0x115a0d3c4e50ad2 0x1012166c3ab03b6 0xcfa15bc2b70752 0xe1c2bc435181aa) (w 0x74041800a86a7 0xe0e1a685dc86c3 0xeae17b82ed0839 0xeaa242c05d0305)) (q (w 0xbb416e44a3870e 0x13be26785c28963 0xe4a219c5130865 0x4ea289c4570ae6) (w 0xe1c2f0413b828a 0x99c11945738b82 0xe1c25183290af3 0x65c21c841e8b3b)))) (q (q (q (w 0x170e093817e8b5b 0x17760f5808503cd 0xf5a20bc4170aad 0x18c00545e18536) (w 0x1234261464d80c2 0x194608c85b88c9f 0x732286c50d0825 0x51409b46538262)) (q (w 0xf4209bc39d0742 0x10021cec3db0bc6 0x117c1d1842708f6 0x5cc1fd447b88c2) (w 0x6400d83a08bc7 0x146e28d84668037 0x171e024804b0b8d 0x1956068808d01d1))) (q (q (w 0xf622bcc57908b9 0x11cc14981af0bee 0x2242bc83ed08e2 0xeac21a841f083a) (w 0xf6a149c43508be 0x14d214ac3d3052a 0x101202bc54900ae 0x89410c4471856a)) (q (w 0x46c0d1815b03be 0x10740448267077e 0xac427445f7883e 0x8cc2fb829489d3) (w 0x17de22e83ab04ce 0x58400282c5026d 0x6c0998182858b 0x65c162815d0016))))) (q (q (q (q (w 0xca41f883b7023e 0xdb42e0857307b6 0xa4c18384ff068a 0xeac20f841d0112) (w 0x181c2bc42c58bee 0xeac162830709fe 0xfac1e942c5883a 0xb16162845e860f)) (q (w 0xa541e985e303d5 0xf7426385628653 0xac41ed83d304da 0xd342c783408757) (w 0x53424084aa898f 0x86e10d85428957 0x6401e85dd0015 0x158e0f5818102fe))) (q (q (w 0xf42904579829e 0x151a290c18102fe 0xbe4224458f842e 0x156c2f1c47708e6) (w 0x9cc275857c8bef 0x146e28d84528caf 0x11a232cc23d09e1 0x13ae1a7842709d6)) (q (w 0x131a32dc34b0cad 0x197606a82730566 0x93a22ac56f08a9 0xb3c279456f84be) (w 0x197e2b3839089e7 0x14fe1a5834d0a7d 0xde2263c2b1098d 0xd542af46618566)))) (q (q (q (w 0xfda29dc53f0a76 0x8a42c743f78536 0x141e29d85068a7f 0xc8c07c852908a9) (w 0x11562ac85390aae 0xc7429dc3670a95 0x11cc1fb84748abf 0x5fc0ad853287ef)) (q (w 0x198e1b4854888eb 0xaec15a86658a9e 0x19a61b3854e8ccf 0x494242466b8a96) (w 0x53c0ac800b023e 0x17402d800a890b 0x153202dc4850302 0x19b61a7848586ca))) (q (q (w 0x19be00b801d0305 0x11740a4829904d1 0xeec09184610812 0x19c60b8811e84d3) (w 0x1812134c26902fe 0x19ce0e681c70cde 0x15322bcc1730af1 0x156c06f842109d6)) (q (w 0x33c29080870a72 0x7b40f78205040e 0x117a275c19d03ce 0x14a42a786758662) (w 0x156c23584670696 0x117c13385fc8cef 0x17f4230467988ba 0x19e422582f7045e)))))) (q (q (q (q (q (w 0x6a414684b68bfb 0x11941ff816b027e 0x15420b5c40108ce 0x13cc2ab41a98722) (w 0xa361b284210a9a 0x6d4161804303d1 0xac41bb44b78366 0x106620c838a89e7)) (q (w 0x152a33dc1ff0449 0x80c239467d86d6 0xbd422f44738886 0x3941b9833906c6) (w 0xbd41ad854e85eb 0xd5c1af854d0a72 0xa6c221840d0772 0xa5a17ac4730c4a))) (q (q (w 0x189423982f5080e 0x40429b42978886 0x1024134840c8203 0xeec10b82190246) (w 0x19ec2a342178446 0x85e14b811f042e 0x82e2cb820b0449 0x85c2a283bb023e)) (q (w 0x82e1058544842f 0x155a134c2730cc5 0xf7c27842978846 0x157430185530b6a) (w 0xaac2aa83bf0232 0x11042ad82310672 0x8f41d184370716 0x152411783670a96)))) (q (q (q (w 0xe3a17ac55106d2 0x154c2da84b309ea 0x5442a04357847a 0x101c02b811f07aa) (w 0x111417a82c70776 0xa641e8405786d2 0xa9413680570466 0x152413282ab0542)) (q (w 0x150a02bc38b06d2 0x63c04b81c10396 0x4841678415060a 0x172c268851d0726) (w 0xd5a0e0c4c90996 0x152c11e81c100ae 0x109c155855706ce 0xda42a485510746))) (q (q (w 0x70619284b080af 0x49c0d180090739 0x166408f81cb8256 0xe1c20e84250872) (w 0x2241b684b084cb 0x4ac093859e858f 0x107c21c811f05eb 0xe1c14a8265058e)) (q (w 0x8cc13d85c107e2 0xb1c20f43058946 0xc141cf42c7883a 0x9241c382c708b2) (w 0x18a2163c2430496 0xdb427f43058872 0x47a1abc3870462 0x15cc14981950be2))))) (q (q (q (q (w 0x224005828306ae 0xb1c182841f0bf2 0xa4e1258249070e 0x1704005827b0c7d) (w 0x92c149817102ae 0xb5c00542938486 0xf6c14a82830466 0x90c12583870526)) (q (w 0x47c1db839e8527 0x9ec2e083f104ca 0x10dc21c8233052a 0x92c1c38293083a) (w 0xc6c31942658486 0xbfc19e833f062a 0x119429284cf09ae 0x15340788539069e))) (q (q (w 0xb242a582db010e 0xb1e1b682dc8527 0x109c22681b50525 0xb1c16d807d09fe) (w 0xa741f6855b097a 0x9ec2e083dd0536 0xe1c1e282310512 0x87213dc559053e)) (q (w 0xa0c1ed859902ba 0xe1c17882d70016 0xecc0e5839e8527 0x15cc0b88599023e) (w 0x72e1c385c107b6 0x5d40b980f10a71 0x156c1ee83fb09da 0x5d60cf821a81e3)))) (q (q (q (w 0xa0c14dc00b0b0a 0x107421f843b0396 0x9ec11982f10526 0x924125824304ca) (w 0x1532121c235070e 0x7340d1424986d6 0x12f427f843d0497 0x841438231095e)) (q (w 0x5d4005824d003e 0x9961c38243008e 0xb5420e843f0495 0x7c132827d0466) (w 0x5d400582470042 0x4020bac047070e 0x153c06585470562 0x10741b282fb044a))) (q (q (w 0x9f4119859d05aa 0x152c2a48235070e 0x11dc25e41018486 0x18341438231095e) (w 0x17d41d985550202 0x91c00a801f023e 0x16140aa8543049a 0x5d40cb819d03be)) (q (w 0x11c1e78243070e 0x93c00382dc8203 0x92e126856c82eb 0x996119827d02e9) (w 0x8b4123835d0c05 0x1094178824b04ca 0xe1c1e780470202 0x164c30841018486)))))))) (q (q (q (q (q (q (q (w 0x1140f581a284f7 0x61c1d5427d8012 0xd94112854f0a8e 0x49c2a0827d050e) (w 0x11bc2aa811f0256 0x12f40d983e707de 0x97c13d841d084a 0x8d41178245048e)) (q (w 0xa541e982430a92 0x93a0c3c3870202 0xf0a13ec00706d6 0x4b42fa8119060e) (w 0x10ec13e800b049a 0xa1416a841d087e 0x61c11983d30486 0x9f61c38101052a))) (q (q (w 0x15142bc819d0c45 0x47c18383c301e2 0x8cc17882ef07a6 0xe7a149c387052a) (w 0x4641fd83b305ea 0x107421f82fb0526 0x11412782d30ba2 0x9f42a68287000a)) (q (w 0xf4c14a81870466 0x90c1c3826d0202 0x107421f81ca8203 0x8c417882d30ba2) (w 0x6540e44187870e 0x72e08d83c30c46 0x47c20f85e50345 0x12f418681cb089a)))) (q (q (q (w 0x61c11983e907da 0x240ae815f049e 0x17040b88243000a 0x72e1c3810107b6) (w 0x92c0c385650979 0x4042e08387049a 0x5d41f684bc830f 0x5820bac3870466)) (q (w 0x5c409681970306 0x8c400d83db0b82 0x10ca126c38705e2 0x145c1ff82af055a) (w 0xbfc26984cf0912 0xbcc0658537063a 0x10ec2aa841d0592 0x128c126846307ce))) (q (q (w 0x5400f817505c6 0x17d412783a30732 0x103c0e581870a96 0x90c2a48235070e) (w 0x4042e083dd0ab2 0x10fc21d812c82eb 0x4b611882d5083a 0x130c18a831b0949)) (q (w 0x1694267827905fe 0x14d415a83ff0a02 0x155425e82c900ea 0x181c14e829907da) (w 0x5409682330512 0x17d412783a30036 0x152411a83c50a96 0x5c41ee85590486))))) (q (q (q (q (w 0xe1c08083db0b82 0x5d41b581750672 0x5740af821c802b 0xe1c08083db025b) (w 0x214236834682eb 0xb6c20e8425097a 0x61e18e84de810b 0xd8403e80cb0a6e)) (q (w 0xe740d084250592 0x47c09581270a86 0xf6c2e08171087a 0x150a0d0c427070e) (w 0x14dc18e84df0392 0x2241b0807d0196 0x109c0d084bd0592 0x5d4005808509fe))) (q (q (w 0x91c130825f0a96 0x54117825d048a 0xe1c2ac81010b82 0xf6c0b88628802b) (w 0x974123827b0b82 0x10dc1218387045a 0x19c2042c0150872 0x17d414a85c1076e)) (q (w 0x92c042823304ca 0x10e421b8243070e 0x49c2f34085802a 0x47c1db839f0042) (w 0x872080c015070e 0x4040bac15502a2 0x10e421b8233052a 0x4061c38425002a)))) (q (q (q (w 0x109408082470535 0xa1a042c387010a 0xe7413283450462 0x4061c3841d0306) (w 0x84080819d0589 0x22400582470036 0x21420e841f0496 0x6e00a8243070e)) (q (w 0x116c18583b5049d 0x24002841d0382 0x55c1ed8285052a 0x90c1c380150036) (w 0x9741da84608043 0xa5401084370466 0x6542f8811f02ae 0x861c380150036))) (q (q (w 0x17bc3178579023d 0xa54119825d076a 0x10e40d1859907a6 0x240028387086e) (w 0xb1401080150036 0x5600a83870042 0xa54119824504f5 0x6c002824307b6)) (q (w 0xe1c00a82f1084a 0x8ca00ac01b025a 0x15ca00dc3e90762 0x10f400d83c3045a) (w 0x107c17884390043 0x170409b811f032a 0x14023815d02ae 0x15ac1c383a1028a)))))) (q (q (q (q (q (w 0x4cc0054085802a 0x107420f81610112 0x582080c4390b5a 0x2240cb800b0266) (w 0x82096c41d083e 0x47c080812d087e 0xe840a28171079e 0x21400a856b070e)) (q (w 0xd840e4859e8043 0x6cc21e843f097a 0x21408e8101025a 0x55e1c380150742) (w 0xd2c29c810701dd 0xd0c19e80d50692 0x153c087854681df 0xc4c18b81d10192))) (q (q (w 0x13642b4845108a6 0x152c0c3853701de 0x164c16c80870a9a 0x5dc09985810016) (w 0xd840e4854302ae 0x10f425e855b0592 0x10fc0d981b5036e 0x4040968559084e)) (q (w 0xe8c1c383a1023a 0x9b404280150ad6 0x2a010c0210b82 0x67c09b4085895a) (w 0x2161d08085000e 0x1992077c3690a9d 0x5d408f41018576 0xe1c1d081450042)))) (q (q (q (w 0x86a010c0150ad6 0x107c083c195032e 0x5141f7811f087a 0xf4c00a856b0742) (w 0x68a096c3870042 0x4ce08e81310af2 0x4cc10e819d0b3d 0xf0c117844d083e)) (q (w 0x542b583a1028a 0x4b414a83fb023a 0x4de1c3802107a6 0xed411984370589) (w 0x8414a80150ad6 0x1140784157870e 0x55c0ce8545010a 0x4cc16a82f30a9a))) (q (q (w 0x10dc17782f1083a 0x47409b83b50466 0x541d0856b07f6 0xf6c136829507a6) (w 0x11609683870042 0x6c08f810705e1 0xe840a28045060e 0x841e980150ad6)) (q (w 0x6641784045870e 0x514183801b023e 0xf4c00a856b0742 0x6e02283870042) (w 0x216117843706a5 0x21425e83b50465 0x66420e811f07de 0x15ac1d081450112))))) (q (q (q (q (w 0x8414a83d3002a 0x11600d8045070e 0x177c08e843d07f5 0x107c1788233076a) (w 0xf4c14a801b008a 0x15ac1d081450042 0x4ea00ac387002a 0x6e00380830392)) (q (w 0x4bc00585c90301 0x71c02e86048043 0x1562022c183039a 0x176189831708c2) (w 0x1d4084803b00a1 0x146116826100ee 0x1de1aa858b08d1 0x165a042c1dd0435))) (q (q (w 0xc6433e40f18452 0x41e1b285370a9e 0x4b618e83230cd5 0x1092099c2410721) (w 0x83c11241378712 0x15220abc11f0277 0x102a0b0c4f306de 0x15541dd81758bae)) (q (w 0x16341bb82ab02c2 0x7bc0da84690a5e 0x109c079834b044a 0x61e01f817e82ef) (w 0x47c09185bb008a 0x156c108820f0226 0x5dc2ad8443044a 0x152c22f84610a9e)))) (q (q (q (w 0x153c19183190ab2 0x1162a685370626 0x1a42c882550549 0xad423885f3031a) (w 0x634327827682ef 0x65e2f9840507be 0x1bc26083df08f5 0xc4c0bb819704b2)) (q (w 0x14b424485250b4a 0x10dc02b417788d2 0x84c0b9840b017e 0x155411283af036a) (w 0x12c04782e902ee 0xd441a0804d0092 0x128426b80eb01d2 0x7c423485310a4a))) (q (q (w 0x3540ee8463069e 0x15e1d184270a72 0x6920bbc13b042d 0x65e0e681c70102) (w 0x110c0cb812302ad 0x118402b855b086a 0x14dc079831308be 0x44429a810b0a9a)) (q (w 0x8540428107008a 0x15e078859703ba 0x65c0abc123023d 0x5fc09885b88333) (w 0x68608c816f02e6 0x14dc02b855f0ab1 0x3c410a8085008a 0x1522022c1070b2e))))))) (q (q (q (q (q (q (w 0x87202bc00b00c2 0x82022c1dd008a 0x106c2a9811f02a2 0x1534170865d032a) (w 0xdbc1b580890a92 0x152c18881c9039a 0x9842308559062e 0x153c117826b0052)) (q (w 0x14d407983130b52 0x3140828539021a 0x8542a3821d0452 0x8602281dd0436) (w 0x734091812f0055 0x8a408680c50042 0x11410a8547043a 0x942010c1dd0436))) (q (q (w 0xc5c2a5831106de 0xbcc17d845f0ab2 0x4c4097807b045e 0xc4c0e681c90196) (w 0x11a4245840a8053 0x156c109835502e6 0x8940bb81ef036a 0x156a044c4270a72)) (q (w 0x6d408f813b00ee 0x89403bc42703de 0x89421a8212818b 0x31408d81190332) (w 0x117c04485550576 0x152c18b805d0ab2 0x14e401080290152 0x3cc08681050a6a)))) (q (q (q (w 0xc4c2d4854f0452 0x8542a3821b008a 0x185a010c1dd043a 0x41429a85390576) (w 0x152a014c0f3021a 0x5742c340458152 0x41e0c38182818b 0x14ca0a8c1450305)) (q (w 0x49c08f41878776 0x7f411341278712 0x14d4081854e832b 0x61e08c81868207) (w 0x11320d1c1af0449 0x107a0d2c1ff03f2 0x191a0dbc2f1089a 0x5c40b241c183e2))) (q (q (w 0x5c601081c082cb 0x5960bf810702c9 0x19ca0e0c5230449 0x7042dd812300c2) (w 0x42429a82b30a92 0x3cc04281710a72 0x87420583dd0452 0x1862ad82ab03ba)) (q (w 0x72e11285ab0425 0x152c2ab85290519 0xf341b3841f0036 0x19d41b480650302) (w 0xfa42ad85390016 0x89410981af036a 0xfac0e58131025e 0x874042840d0816))))) (q (q (q (q (w 0x2c40e4401b83ba 0x6c00481d186ce 0x84c0d781cb025e 0x102c04283eb044a) (w 0xfe200dc1dd043a 0x9cc27641cb845a 0xd941b4854d0a92 0x42c29c801b0aa6)) (q (w 0x1842a7810f0222 0x102c1ee82290ab6 0x55c0b240618556 0x1841f983e70416) (w 0x2140ee821d0816 0x722030c5970556 0x55e08f8225035e 0x12e20b2c3590449))) (q (q (w 0x48c2dc421185a2 0xa9c03242158262 0x73210bc1070306 0x1cc10b8017802e) (w 0x85620582150306 0x87410bc1070ce5 0xf02116c1dd010a 0x4c4206801b0396)) (q (w 0x18842a78111021e 0x3cc08f820b0ab6 0x70429c821507ba 0x8940d0822d0246) (w 0x18404281dd043a 0x153c1be85970452 0x14e4105855b0c42 0x8b409181c1023e)))) (q (q (q (w 0x3cc0d0821507ba 0x1840428229044a 0x6e0ee821d0b2e 0x6862cb837d0451) (w 0xcbc2da829107a9 0x1dc1d1845f0722 0x44c20485510716 0x48409880730a72)) (q (w 0x594106817302de 0x8740cc81970232 0x13842b3822503ba 0x840d0854f06f2) (w 0x6c11480f300c2 0x152a03bc597010a 0x57411e800b0156 0xe440c085490b6a))) (q (q (w 0x154403982c10726 0xe8c1d781210226 0x11740e3801d018e 0x6bc104815708be) (w 0x1dc08d811d036a 0x153c1bc84e10ace 0x87403080210342 0x8a4079822503ba)) (q (w 0x1de2cb80850036 0x5c422f837b0a9d 0x5d42ad8539036a 0xeec0bb83dd0382) (w 0x3cc112840d0816 0x55e2cb801b0452 0x152c0cf823d00ad 0x31c19583930392)))))) (q (q (q (q (q (w 0x5fc0898121025e 0x5940b7845f00e6 0x148c08f85510112 0x159c1d183bb075e) (w 0xdf42a7837909c2 0x874112815700ee 0x3cc030802103ba 0x165c042801b0452)) (q (w 0x10d4233855a80af 0x102422e83dd084e 0x48406083908113 0x15440da81af038e) (w 0x2241d183af00ae 0x138427185670a4e 0x1dc1be854f06f2 0x89407981ef02ae))) (q (q (w 0x1842cb801b0452 0x181200dc0850042 0x15e0e681c7002e 0x3541a786570aa5) (w 0x1524032854d018a 0x874088836906ca 0x6c2aa859703ba 0x14e4304854f025e)) (q (w 0x19e421381230a46 0x77410e82170262 0x3cc11281ef0036 0x842cb80850452) (w 0x6d4109835902e6 0x19e429184350ab6 0x89410b81310246 0x6c0ee821d0b2e)))) (q (q (q (w 0x149c2be4061810a 0x226098867880ef 0x47a060c1dd0439 0x48c0da85fd041e) (w 0x30410b80890262 0x6c0308597044a 0x12142a74061810a 0x356124854a8183)) (q (w 0x41c0c180570109 0xe94277830280af 0x44429a4157847a 0x57615882b50a9e) (w 0x15c40d381ab0709 0x8920b2c4e50ad2 0x156c09dc13b0c72 0x115c11c813f037a))) (q (q (w 0x12242b485b1080a 0x138427384e50ace 0x841bc85ff09d2 0xe9407981230242) (w 0x4c42a880610ab2 0x3c40ae808500ae 0x5d62cb801b0aaa 0x12020bbc5490cd2)) (q (w 0x45c15082a5006a 0x26404e81d7099a 0x144c0c5818d09f2 0x8f40d885b10b4e) (w 0x14dc29a81770a96 0x5d42a7810f0222 0x165c010854902ba 0x15641d280f10242))))) (q (q (q (q (w 0x15c098855100c2 0xd600d8555010a 0xdb42a6409986d2 0x14e40bac34d013b) (w 0x17141ba85350212 0x8422b851f0b1a 0xdd20bbc3a501e6 0x8428f858d02ea)) (q (w 0x13840b2865e82eb 0x5c41ba83df07ca 0xe9401081f106aa 0x4342ba840482cb) (w 0x4fc27385370912 0xd540b28375059a 0xe94079802102ea 0x8ec0de413f82ee))) (q (q (w 0x159c24485b107fe 0x76c2ff84e109ce 0x14d429b82bb0b06 0x4fc29c8109020a) (w 0x153c0bb813b0ab6 0x4842cb80210132 0xe9407880f30246 0x4c42a880610ab2)) (q (w 0x6c2aa808500ae 0xdbc2a5401b806a 0x87401a801b0043 0x171c076401b83ba) (w 0x11740d981c8806b 0xf4c14a83fa80af 0x2162b783a080c3 0x48c0bf81df0389)))) (q (q (q (w 0x8942d081f9023e 0x19204cc01b0a8a 0x3c6003811106d2 0x1f41e484230b69) (w 0xc4c29280cb0ac2 0x8c4323846b034a 0x7bc20584b507ba 0xef41dd81df0296)) (q (w 0x56c1c48553028e 0x11d41d9855102fe 0xd540fc85a1023e 0x7f429c867b0ab6) (w 0x1f600d8545044a 0x24c04582ed0195 0x17c089807d057a 0x77c0f181fd01e6))) (q (q (w 0x11d4078854f028e 0x8940fc85a1023e 0x19ec0c1810702fe 0x191a02fc01b0a8a) (w 0x14dc205832307ba 0x17c032810d00e6 0x3cc00380f10a9e 0x7f429c855b03de)) (q (w 0xeec2ac81070306 0x168408f867b08ea 0x6c2a2822503f2 0x10b421783e0800f) (w 0x11a4235823904de 0x169429382a50546 0xacc1bb84e109c6 0xdf4205405f86aa))))))))) (q (q (q (q (q (q (q (q (w 0x6dc2ab407387ba 0x754039851b0a52 0x17c2a7810f0a6e 0x16c32685350a92) (w 0xe242ac8551000e 0xe8c1dd83b30aa6 0x11d40ad81df00a6 0x150c079817f0306)) (q (w 0x19ec2ad81ef0132 0x47c09e81fd0a72 0x151411281f90b42 0x187c2a740078036) (w 0x10341ee82ab06fa 0x14e400381450812 0x7e40fe811f0ab6 0x8942d0867b03de))) (q (q (w 0x1e079801b0a8a 0x1152029c37d0819 0x7542a78355036e 0xecc2ac838901e2) (w 0x56c299818702a2 0x2403f808103da 0x7e408f867b0ab6 0x8940fe85390b42)) (q (w 0x8a400385370a86 0x187202fc01b0a8a 0xacc204837707ba 0x153c2a4814506aa) (w 0x43c2d981070a6a 0x3cc057800b00b6 0x47c33d855b03de 0x7f429c85a103f2)))) (q (q (q (w 0x8a4003866f044a 0xa5a039c01b0a8a 0xc5c30484270a52 0x61c1d985590712) (w 0x56c2a7854b0a66 0x17c0f6810f014a 0x1cc03f80810106 0x7bc114800701e6)) (q (w 0x7e408f867b0ab6 0x8940fe85390b42 0x71a003c01b0a8a 0x1c091817f03be) (w 0x8942d081f9023e 0x189a003c01b0a8a 0x894230845d05ee 0x67408f867b0776))) (q (q (w 0x8742cf85a10346 0xc2419b405f800e 0x31c206826306fa 0x8a4230845d05ee) (w 0x7240e3801d0c62 0x17e003859f00be 0x16f2039c07f03d1 0x1f62cf821d0ba6)) (q (w 0x4742de84bb03d1 0x2c403e808183f2 0x71c00e811b0272 0x7e42cf81c900e6) (w 0x1f6003821d0346 0x1f406184b70371 0x71c039801d0016 0x7e411381a30392))))) (q (q (q (q (w 0x1ce003859f043a 0x87403ec1fd0449 0x1fc0e4408b800e 0x191a049c15f01c6) (w 0x156429c854f0646 0xf74079855b0a6e 0x152c02e86468133 0x2a42ad85390a9e)) (q (w 0x51420483dd0132 0x7bc0e481c70bd2 0x6dc1c3809303ce 0x1cc02f859f033a) (w 0x22c0798007043a 0x29605481c88127 0x182419180950a6d 0x153c30a85570a52))) (q (q (w 0x4a42ad85590a72 0x2be2cf821d0016 0xc8c18b80450a6d 0x153c2ab85290c12) (w 0x1162ad85590a72 0x19da061c59f039a 0x15342a785570b16 0x10341ee83e90556)) (q (w 0x141c06181450812 0x24c07a40c7888e 0x3cc02f859f018e 0x47c11281ef0116) (w 0x1c039821d0b42 0x5141e68408818f 0x6dc0498615057e 0x47c06380af0336)))) (q (q (q (w 0x8940f780730b42 0x167c02f80f30116 0x167a049c007043a 0x66c04981c9008a) (w 0x7bc08f80c7015e 0x167c10e82250b42 0x3cc039805f000e 0x1c10e867b0116)) (q (w 0x18dc18e863a8117 0x14dc2a5834f0a52 0x15642a685390aae 0x17c02983a30ab6) (w 0x7bc33d86010216 0x8740458367044a 0xdf42db4053800e 0x168408f80530c2a))) (q (q (w 0x1c2cf821d0116 0x47a029c22900e6 0x1c10e808b8b42 0x4ac1c4409380e6) (w 0x2be0ce8615036e 0x31e08c81450a65 0x63c20a82cf0a75 0x142c2cf80c3038e)) (q (w 0x155c29484690a4a 0x156c29c854d069e 0x7bc2ca80af018e 0x14c04982250cf6) (w 0x17c003859f043a 0x14e11480f300e6 0xd54049c3650a9d 0x14dc300854e8187)))))) (q (q (q (q (q (w 0x24a063c31d062e 0x152c29480c70c12 0x17c2ac85390aae 0x8942ca81ef01e6) (w 0xdac33d855b0452 0x24e003821d00a6 0x2640f685bf0c79 0x1024206837d079a)) (q (w 0x2bc0db8129028a 0x167c049819d0c2a 0x19ec029807300be 0x8942ca81ef043a) (w 0x168408f80070452 0x1e0398007043a 0x119a029c36d0a91 0x17e1ef83810266))) (q (q (w 0x15f407584a10a61 0x163a039c1f70096 0x302049c1ef044a 0x14fa04cc355069e) (w 0x163c003855502ba 0x32e161845e8183 0x152c2a885b50aed 0x27c18e815681e3)) (q (w 0x150c2ac854b03aa 0x163c00385550a6e 0x167c2b1821a81eb 0x95c1d284308237) (w 0xe4423481ad05d6 0x13dc29280e9072a 0x137426d84d70942 0x103c15f80cf0682)))) (q (q (q (w 0x4842a8838b0016 0x5fc2e18125069e 0x7e40fe811f0a72 0xa042a6811b03f6) (w 0x24c29f80f30506 0xdfc2d1826d07c6 0x86c1ee815b07a6 0x1c2aa83df0aa6)) (q (w 0x153208dc59f0b1e 0x33c06f854f098e 0x19400582bf0222 0x3142e181250716) (w 0x47c29c818102fe 0x3cc0fd81f903fa 0x163c00385550a7e 0x168c136815b07a6))) (q (q (w 0x158c2a4859f0436 0xf7c2a9815b0236 0x155410d859f07ba 0xa8a062c58f000e) (w 0xd9c07a411b8182 0xf40f684190cf2 0x1524088810f00ca 0x6040bf80190a7e)) (q (w 0x7e408f85c30aa2 0x167c2b181fb00c2 0x118c2c780070436 0x11ac2c484f280cb) (w 0x14e4032854f06aa 0x14fc079856303fa 0x167c06280930aaa 0x152410d858f000e))))) (q (q (q (q (w 0xba41d3861a80cb 0xe44145803104ee 0x3ac0748341067e 0x149425084d70ace) (w 0x15341a7846b0a62 0xe2c15f80cf01be 0x2c1bf85c30aa2 0x484030811f0a72)) (q (w 0x7ec0fc81fd00c6 0x16cc2b1818102fe 0x118c1e28065053e 0x86c29f80f30b3e) (w 0x24c2c780070aaa 0x21c2124065818a 0x18c0058585057e 0x5fc09385b30302))) (q (q (w 0x163c0fd81f900ca 0x12fa043c59f0436 0x5341d380f5894e 0xba41e481690722) (w 0xd0419f828b0062 0x159c2b080eb01d2 0x14c429284a109ae 0x37c2a6834f0afa)) (q (w 0x3cc10f801b019e 0x1c2aa821b0a7e 0xc606280930b1e 0x5a417480f50299) (w 0x6c07580e9067e 0xcec20b40398072 0xe441d382710072 0x128426b85670a16)))) (q (q (q (w 0xd3c2be85310a4a 0x3cc10f836d0a9a 0x163c00385550a7e 0xd5407740398126) (w 0xf2401c83c681bf 0x37c2be85250ac2 0x16d401881ed031e 0x24c0038555010e)) (q (w 0x4840328553018a 0x604031800b02fe 0x15440fe85390b66 0x7ec0fc811f0b86) (w 0x17742cf821b0b1e 0x16cc0c080630016 0x12aa018c59f0436 0xf2c201800f02ce))) (q (q (w 0x1584244811b0542 0x14b406980d10b4a 0xd3c2be86570a4a 0x1c2aa821f0036) (w 0x30406280930b1e 0x154c018854904e6 0x196c2a6400f80ca 0x7ac2a780cf01ba)) (q (w 0x86c29f81fd0216 0x24c2c780070aaa 0xc42a480650aa6 0x23c00685c68073) (w 0x3ac074800b011a 0x17740f580cf01c2 0x3610d853f01e6 0x3a4046808f0b8d))))))) (q (q (q (q (q (q (w 0xdc08d406381d6 0xc24e40338066 0xc4c05e408781b2 0x234076806b08c2) (w 0x18c019808700f2 0x15441d280550ab2 0x7ec0fc811f0b86 0x43c29a8537001a)) (q (w 0x5041d1854f0222 0x163420183ff09e6 0x126425085a50912 0x14c4292852d0a5e) (w 0x3cc2cf801b0afa 0x1c2aa821b0a7e 0x154c06280930b1e 0xc42a480c100ca))) (q (q (w 0xe429c800f0a9a 0x14e4007854d0186 0x26c031400d8072 0x42c08785390a6e) (w 0x3cc2c783770a9e 0xd2c06a400f8a7e 0x42c29b854f013e 0x26429c8031820a)) (q (w 0x1634201818d001e 0x14b429784a10912 0x1c2aa853f0a62 0x150c06280930b1e) (w 0x14fc018858e801f 0x26429c40318a86 0x1c2aa857d0062 0x56c2a980930b1e)))) (q (q (q (w 0xc62cf821b001a 0xc4007815d0201 0x163c00385550a7e 0x14c425080e8801f) (w 0xd54323857d016a 0x4342a785390a6e 0x3c29a81110212 0x1c2aa853f01e6)) (q (w 0x154c06280930b1e 0x167c10d800d02b6 0xddc147802e801f 0x14bc250858d01da) (w 0xc8418f80b50a62 0xd54323809b0afa 0x4342a785390a6e 0x14fc07981110212))) (q (q (w 0x24c2c780070aaa 0x340ad8553018a 0x1e42a1859f0436 0x14ec089402f801e) (w 0x150c29f80b3013e 0x153a017c0e5005e 0x155429f810f0052 0x35a019c58f000e)) (q (w 0x26c001849d005e 0xf2c01b80330a6e 0x149429785610b1a 0x6c00780790062) (w 0x56c2a9814b018a 0x150c2cf821b001a 0xc9c0c5847a8007 0x7540e9855908fe))))) (q (q (q (q (w 0xc04012854b039e 0x31404980070aaa 0x14d426a84970006 0x39405981130a86) (w 0xd2007c58f0a7e 0xbe0e781d30172 0x11fc2e3818b02d9 0x1b403584028063)) (q (w 0x127c24b80bb01da 0x1c40c68030806b 0xd4073808f016e 0x3cc19d800f005e) (w 0x127c24980030a7e 0x14d429684890a62 0x9cc02c827108f2 0x15f429285610796))) (q (q (w 0x163c00385550126 0x56c2a980c50296 0x12442cf821b001a 0x3e2a1821f08fa) (w 0x63425f83ad0801 0x3c07480630122 0x127c29f80f304e2 0x15841e5852d0912)) (q (w 0x1554049857d0a4a 0x3140a5858f000e 0x86c006815b0aa6 0x3e24185350b3e) (w 0x63413a80c10b99 0x21c0758063009a 0x6c24184c5001e 0x122424f853f01e6)))) (q (q (q (w 0x14942b083cb0a5a 0x1c2aa80930afa 0x154c062814b0b1e 0x167c10d800d02b6) (w 0x1954242400f8a6a 0x24c24f80f3001e 0x14fc07280b30226 0xdc02480ea801f)) (q (w 0x4c0df8024805f 0xffc115825704b6 0x6340378069022e 0x8c29684890a4e) (w 0x5743314013809a 0x23c00980238b9a 0x3ac07480730122 0x14b424484970006))) (q (q (w 0x3c07280b30226 0x14942b083cb005e 0x163c00385550afa 0x56c2a980c50296) (w 0x24c24f859f001a 0x14d410d853f01e6 0x9a406c40138a86 0x73c0e9848d0936)) (q (w 0x6c073804b006a 0x154c2c780070aaa 0x14fc079849f005e 0xc0c01040258002) (w 0xae41ff825b04ae 0x9cc13885490456 0x123408b849b01b2 0x155400d818d0316)))))) (q (q (q (q (q (w 0x8c26a858f000e 0x940768091011e 0xbc00780010026 0x14fc07985350226) (w 0x127c05980030a86 0x15841e5852d0912 0x1554049857d0a4a 0x3140a5858f000e)) (q (w 0x86c006815b0aa6 0x1522000c0e50b3e 0xdd427983190042 0x14fc07981110a9e) (w 0xe2c780070aaa 0x42c2a782bb06ed 0xc29a80010a72 0x1c2aa853f01e6))) (q (q (w 0x1f42c740018b1e 0x26400040038436 0x15f2000c0030a72 0x14e4000852f0132) (w 0x163c00385550006 0x340ad85530126 0x14e2000c59f0436 0x15f429f810b0cda)) (q (w 0x154c00084e30a4e 0x167c10d800d02b6 0x163c00385550126 0xdac28a854a8007) (w 0x14e406e83470592 0x153c1a583550a9a 0x15f413683490006 0x133c2b085270796)))) (q (q (q (w 0x155400084e109c6 0x314049858f000e 0x340ad85530296 0x62a1859f0436) (w 0x14e4271835500ed 0x43c08280330a9e 0x56c2a980010a6e 0x1c2aa8093001a)) (q (w 0x86c2c7859f0a7e 0x62424682208003 0xaec1ff84030282 0x43411340038036) (w 0x7dc2a380030a6a 0x15f40f781f303ea 0x139c27184890a4e 0xe1ef80010376))) (q (q (w 0x3cc07e82290a8d 0x8a2007c377001b 0x64c02d40138052 0x16cc00540238392) (w 0x4c10c8023014e 0x3c15885490b7e 0x400180fb0a6a 0xe6a001c01b0a8a)) (q (w 0xf42ae82a90b36 0x71c0f381ed0a7a 0x57c14183db07ae 0x4e2d0862a801f) (w 0xe2c25482190bde 0x1564007819d0386 0x57c141831707b6 0x29c054800b0a96))))) (q (q (q (q (w 0x42df831308c6 0xf6a007c01b0a8a 0xe5c0aa800b0506 0x5142fe862b026a) (w 0x152c18b805d0ab2 0x64c0ce846306de 0x73400d85450002 0x42df800f0392)) (q (w 0xf4a007c01b0a8a 0x8642bc81310716 0x184095838a804b 0x92014c19d0c56) (w 0x67423180290b42 0x6c2a2815f0002 0xa61fe8553004b 0x4bc04a80130431))) (q (q (w 0x14dc2df80290016 0x4e00d85450002 0xb7c17c860b06e1 0x6c2a2845f0896) (w 0x152c18b85590053 0x73405380a90016 0x118c0ce81930026 0x151400085bf0626)) (q (w 0xc2a9800f0036 0x4e2a7853707fa 0x57c0f680e106e1 0x72405280a70016) (w 0x42df800f0026 0x14dc001855307fa 0x3e00d85450a9e 0x155a009c00d0c11)))) (q (q (q (w 0xbe16482cf0842 0x4423e84950141 0xbfc19e803701a2 0x135c26783830bda) (w 0x79a008c37509c2 0x184c0f780e302be 0x155c21386090b7e 0x4416482cf005e)) (q (w 0x151407281bb0672 0x14dc052854b0036 0xdd427185270002 0x7cc11285468023) (w 0x8442ab403183de 0x109c16482e70842 0x8dc11f802d0bda 0x29c2a483030016))) (q (q (w 0x16fc0e4836d012e 0xc4009864707c6 0x138426780110a9a 0xc2a9800d06ea) (w 0x2942a5801b0a8a 0x17f2008c0010a6e 0xc605381cd026a 0x182c01485e10669)) (q (w 0x1534164836d050a 0x2a42a586450bda 0x57c01281cd012e 0x133c2ac80310016) (w 0x341ba84e10322 0x6740c9819b0aae 0xc2a9800f0022 0x1514000846307fa)))))))) (q (q (q (q (q (q (w 0xe29b854f0036 0xe8c19585a301e1 0x117c09885490082 0x5fc2d981810812) (w 0x5640ce85570a52 0x6c2a280070432 0x362318001084e 0x7b401780e10a99)) (q (w 0x7242a580970bda 0x109c2b3800d014a 0x191c30484e107ba 0x7cc07e800106ea) (w 0x1c10c81590a8e 0x1522006c01b0a8a 0x159c1c9823d0b66 0x117c21384690a4a))) (q (q (w 0x1742a885590746 0x152c0908131062e 0x6c2a280a5038e 0x418980070432) (w 0xac117807a801f 0x48c08a80cd0192 0x64c0bf805b0386 0x5640068313001e)) (q (w 0x151400080050012 0x7cc2a780e50036 0x3600382190a8e 0x3e2df857f0015) (w 0x15540038219001a 0x6c2a280010006 0x8140f540038a6e 0x414114400d8c56)))) (q (q (q (w 0x48c00681ec8023 0x36c10c815902fe 0x44000801b0a8a 0x3600185390a6e) (w 0x6c2a2800f0001 0x862006c00d0a6e 0xc29c800d0bb2 0xe00d85450a6e)) (q (w 0x3742a685fb0bb5 0x154c1ee81eb019e 0x135c24485cd0806 0x3fc1bb84e109ce) (w 0x15542a081890576 0x151410c81fd000e 0x190429a400d8036 0x864006c1fd001a))) (q (q (w 0xc0a008c01b0a8a 0x13842c884cf0476 0xdd432382cb0856 0x154418c85ed0026) (w 0x2b402283b70a96 0x9c0e68149012e 0x7ec315813d0252 0x1554231822503de)) (q (w 0x40ce8557000e 0x14e407c801b0a8a 0x1562012c0030a9e 0x7bc31b84690c32) (w 0x149c20283a3044e 0xaec27384e30912 0x14d408980fb0312 0x153c0088539004a))))) (q (q (q (q (w 0x15542a080030166 0x6742ab8219000e 0x4600d85450002 0x7ec08f8129038d) (w 0x151400081e703f2 0x2c008800b0036 0x7f430740118432 0xc0598634804b)) (q (w 0xdfc0d440278432 0x67420f801502f2 0x12242ab83a9056e 0x64421381bd0ace) (w 0xdd430484e109ce 0x7bc2a080010646 0x7e408f813d01f2 0x15541ef855303f6))) (q (q (w 0x6c2a28219000e 0xf6413f8324802b 0x18540e6838b0162 0x117c22e8145076e) (w 0x13c0764029800a 0x12fc250808f091e 0xc8418f85310b22 0xa4213801308d2)) (q (w 0xf942a980150ab2 0x15541ee83df07c6 0x47c09e802d000e 0x6c2a281fb03f2) (w 0x86407c81ef0002 0x5842a540298166 0x191c29783190b1a 0x9c033802908d6)))) (q (q (q (w 0x864003855503de 0x153c29c80f90022 0x6740f340118006 0x86400882248053) (w 0x153c00d8545001a 0x7b2006c2190006 0x460cd81c900fe 0x6c2a28001001a)) (q (w 0x156421085fc801b 0x191c3048015084e 0x20c095854b0632 0x3e40e481c70156) (w 0x7e40fd8539023e 0x1c23181ef03fa 0x1514000819b0432 0x72400040158036))) (q (q (w 0x40cd81e900fe 0x153c00a801b0a8a 0x65429c40158006 0x6c2a280f301f2) (w 0x122c03a402b8432 0x7bc0fe80270afa 0x50c01f803b044a 0x2042d0811f02c6)) (q (w 0x6c2a28001038e 0xac10c80070aaa 0x154c2a78003001a 0x9e0ef82248007) (w 0x864001801b0a8a 0x740e44003801a 0x722015c19d0c2a 0xb600e81290c56)))))) (w 0x2c0168027038d 0x4001815f02aa 0x3400a801b0a8a 0x38432))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491069),(1,123156980277340),(3,1974465),(7,842273747377528970),(8,102816619511955),(9,4612208489316382900253),(11,100616455184519),(13,59),(16,1695830),(17,6899906538516516061329),(18,869297543829495947),(19,106115422904491),(20,1094478076094898346),(21,133603213631623),(22,842273747176317063),(34,5111781311527983547725648088236064),(40,515043812207827260108025503886),(41,1794126),(43,1121523862846480534),(47,2535588437306359771240771785031718),(48,9298240006267967209642),(64,70729281732942006387622062),(66,8523413693231168536710),(68,9187577558970112794791),(69,106115422912680),(76,8389369885),(78,1695834),(87,623996742166819330510256767145),(95,132506252378321),(99,783714853969403991),(101,1121515067021893802),(129,123154966519841),(131,11745411211),(150,8120901657),(155,1094503367748239538),(174,869283246352506959),(181,63145794036037720617211347521329856569),(232,8301859089767843643526),(268,1573038),(297,69520909405732027682111622),(353,134702725243050),(404,76171182131347188388020378),(408,136904298930380),(428,103915594293390),(432,116009685147786),(507,9335151511563211866284),(578,1843290),(579,309521584070549424159477661725),(615,3383639),(618,3514711),(629,73449143448127240423161930),(635,3481959),(637,34156139382775536759210026),(641,85222285721734),(644,1094498966815826037),(645,3383667),(646,1616856045618741298),(647,3449203),(656,96218677207186),(659,3416445),(660,138555109056627),(688,3383659),(689,103366643802282),(691,3383655),(692,3449209),(696,13872496542763753201752),(700,130304678682797),(701,111610564853903),(710,3514721),(711,1573046),(717,1121529912374952103),(720,12953542829),(721,1062978718233223343),(723,31435871735624143372337174),(727,1040432130981970062),(728,13208413754460270542886),(729,113812004266123),(730,133056611278947),(734,869297544702107818),(742,13577366650333239574576),(743,1697914241036337190),(746,1094498968359362743),(750,103366643761299),(753,9335169527061367193780),(757,16980091054),(759,136904701575337),(763,9150675061424751280252),(766,76171514204273412018700455),(768,123706736386201),(778,133603213631654),(789,842273747646120104),(790,1040434330542112918),(795,14020088512500852293692),(801,1080994218402029740),(802,12618090910408166268950),(804,1135041812513890484),(805,9298280542513307263156),(808,1117025214578606253),(809,127005875363990),(812,279807093713012229090033926223),(816,12986944725439192760337),(819,7583965201),(828,1121530463741853863),(829,16980123835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s423002,get4 s423002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s423002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xe2c329857b0b5d 0x168c1e9826d09d6 0x6c2a2815b0af2 0x1514040808a801b) (w 0x7e411240158036 0x168400d8545023e 0x11740a2801b0a8a 0x1044172816a805f)) (q (w 0x1404292845108a6 0x13f42b085690a1e 0xf7c2da83a50792 0x1532018c5570aa6) (w 0x4b429b403380a6 0xc62948030806b 0x119c0c781ef03cd 0x158428785250826))) (q (q (w 0xde1c083c909fa 0xfdc2f186430891 0x433d855a8073 0x600d85450b1e) (w 0x151433d85210431 0x15142ee81eb0036 0x6400b403b8036 0x66091817e802f)) (q (w 0x80c103811f0bd6 0x400d85450076 0xc9c19980b08077 0x71c0c9864a8083) (w 0x400d85450c2a 0x9429c40498076 0x15142a7800306aa 0x1922012c2190036)))) (q (q (q (w 0x2c40e48057033a 0x117401283270666 0x156c000801b0a8a 0x112a025c00b0076) (w 0xd62026c19d0326 0xa401ec1ed007a 0xbdc0268649023e 0x6c2a280010076)) (q (w 0x48c005845d0586 0x151400080490096 0x4bc0c240298036 0x47401681c68093) (w 0x117417b8649009a 0x6c2a280290056 0x862014c03b0002 0x4bc09a8679000e))) (q (q (w 0x12e1bd8336805b 0xcb42a783550005 0x8a40fe85390096 0x2b41338219044a) (w 0x116401681cd014e 0x5f400d85450002 0x156c0008017005a 0xe01484590076)) (q (w 0x7340bf80410049 0x2c01d855b0002 0xbc10c402d8006 0xbe014802d08b2) (w 0xcb405f83f50815 0x40c33040418662 0x13e42c680410a9e 0x16cc2da85490722))))) (q (q (q (q (w 0x6743158535001a 0x6c2a281c90046 0x1c2a383130002 0x151429081ec8047) (w 0x154401181c30036 0xbc22c80890262 0xc0058121028a 0xb400080290746)) (q (w 0x6c0f685448007 0x8c0e1817e8047 0x1512011c0010a42 0xc22f801b0586) (w 0x16d428683908053 0x7240c7819d0aae 0x5fc011800d0242 0x6c2a28029023e))) (q (q (w 0x154422f84270746 0x40018461075e 0x400b80488047 0xb601e81e68053) (w 0x8bc1df8131020d 0x6c2a2802d009a 0x8c014800b0076 0x117c00184610002)) (q (w 0x32c08f40238006 0xc00d85450046 0x8c00c80008047 0x17c0bd80368047) (w 0x7bc030855307be 0x185411285570716 0x4642f781450aa2 0xec2ad801b0a8a)))) (q (q (q (w 0x109c00385550a82 0x86423083a308be 0xe00180010046 0x6c2a285bd0115) (w 0xc01182190002 0x17f4095811e8007 0x151400381fb03f2 0xa011c0010036)) (q (w 0x400d85450022 0x151400880008007 0x18040e840118036 0x17ac2ad80250452) (w 0x72400e800b0432 0xa60088001038e 0x15140f680110a41 0x18aa014c0290036))) (q (q (w 0xa400082070032 0x155200cc01b0a8a 0x13dc1c883a50ca2 0x5cc2da84130a22) (w 0x4c43158551001a 0x14a40bf81210246 0x4400185590032 0xa40ce8557031e)) (q (w 0x3600d85450002 0xe9402f80610aa5 0x48409585510716 0x14a42ad85590002) (w 0x1c2aa80030aae 0x26431b40198432 0xdfc209850b0a4a 0x156400d85450652)))))) (q (q (q (q (q (w 0x14a42ad8219000e 0xb629c80030aae 0xd401286010451 0xe8c00f84510016) (w 0xc2ac839f0742 0x40e682190022 0x15a420985b50aa2 0x119c292852b0a16)) (q (w 0xb42a9838d07be 0x14a42aa862b0032 0x1c0fe81fb0ab6 0x155c00682190bd6) (w 0xa40c7819d03c2 0xc000801b0a8a 0xe9402f400383de 0x155408f812b0aa2))) (q (q (w 0x151400381fb03f2 0x4840f780010036 0x158c2a2400d8852 0x4610c80030036) (w 0xe2a380030449 0xe00182230021 0x461ee83df0bed 0x71c0e4801d0a05)) (q (w 0x6c2a2804303ca 0x153a00cc0030002 0x66c0f440138026 0x6400d85450002) (w 0x4bc00b8182803b 0x564000801d0016 0xc00d85450432 0x409781c6802f)))) (q (q (q (w 0xc00b81df0432 0x27200ec01b0a8a 0x8f426a85490c8a 0xc4c1c885a709f2) (w 0x7e22e845f0746 0x76418e84870909 0x3dc00f8559008a 0x6d4100855b0a72)) (q (w 0x48c04b811f0406 0x71c0e485370242 0x53c2a38001001e 0x77c0f7855702b2) (w 0x8640ad85b5002e 0x3e001801b0a8a 0x71a00fc0ab0391 0x152c00785510262))) (q (q (w 0x77c00e800b003e 0x8640ac8001002e 0x3e00d85450006 0x7240988361026d) (w 0x56c007819d0c2a 0x6c2a2821902b2 0x15c2007c0030002 0x155401a83a50b9e)) (q (w 0x4a00bc00f000e 0x8a42cd831306f6 0x15140008615001e 0x5c2ac80138036) (w 0x156c08f812b0aa2 0x7e41bf84270a72 0x7bc0b781fd03fe 0x7a405184250842))))) (q (q (q (q (w 0x72409083610016 0x151430a802b0032 0x3c00180010036 0x15140ff8022802f) (w 0x640f4800f0036 0x7600b801b0a8a 0x6c2a2801903d1 0x8f41a780328033)) (q (w 0x159c29385b10c6e 0x31c2b885170a32 0x2c00f854b0452 0x48c09581290aa2) (w 0x14e42ad8529023e 0x5bc0fe81ff03f2 0x742ac801903de 0x400d85450242))) (q (q (w 0x3c00385550006 0x40e380170aae 0x77c112800e8017 0xc00d85450016) (w 0x1c33385548017 0x1441294017801e 0x54c002800f0552 0xfc023801b0a8a)) (q (w 0x14d415580030016 0x5741144019802e 0x7600780070aaa 0x7e114810d0161) (w 0x742a480190c5a 0x3c00080170a6a 0x15140a98009000a 0x5e001800b0036)))) (q (q (q (w 0x3c00080270391 0x7c001801b0a8a 0x2c0048005001e 0x155c16485d48013) (w 0x6c2a286450602 0x14242da40198002 0x25c31685510ae2 0x15a41e4837f0032)) (q (w 0x140428284cf0ac2 0x52c00083df0b9a 0x5c0af855302a6 0xbf400485350312) (w 0x6c2a281590a82 0x153400780070aaa 0x26001800b06da 0x7a40ce81930071))) (q (q (w 0x4004855b0bd6 0x113c021815302be 0x1514001800b02b2 0x2600780070036) (w 0x2bc2ab800d038d 0x2040ff811f0ab6 0x564007800103d2 0x57c2a9804302a6)) (q (w 0xc00d85450016 0x4ac042400d889e 0xe942da86588033 0x5c2a480190aa2) (w 0x64c008838d0c56 0x154c0ce855503be 0x54c17e800d02be 0x3c003800b000a))))))) (q (q (q (q (w 0x6c2a280010006 0x31c1134005889e 0x340ef80050012 0xc0058159001e) (w 0x84002c01b0a8a 0x15140ce800c8013 0x156a00bc0010036 0x4ac33d85510062)) (q (w 0x1c2aa814b0002 0x1514005815f001e 0x155c22780030036 0x16d427d4019802e) (w 0x1c2aa814b074a 0x2c0af8553001e 0x74001801b0a8a 0x2600b80090a92))) (q (q (w 0x242a8830f0741 0x18ac0088019039a 0x1c2aa819303be 0x113c2a98153001e) (w 0xe3400080050a96 0x1514005815f002e 0x1600680030036 0x4ac00984270cf1)) (q (w 0x5429c855b0046 0x77c0fe81ff038e 0x142ac822503de 0x2c0af815902a6) (w 0x4001800f000e 0x1b0a8a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h88 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s423002 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1532,(R (R Z2881 u55 55) u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z446 65),Z1892,Z3325,(R u65 Z446 65)⟩,⟨Z796,(R (R Z2193 u47 47) u59 59),Z3826,Z796⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2499,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R u31 (R Z1574 u15 15) 31),(R (R Z2961 u123 123) u125 125),(R u65 Z130 65)⟩,⟨(R Z533 u15 15),(R (R Z1979 u47 47) u55 55),Z3458,(R Z533 u15 15)⟩,⟨Z917,Z2241,Z3866,Z917⟩,⟨Z1280,(R (R Z2646 u119 119) u123 123),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z233 65),Z1765,Z3003,(R u65 Z233 65)⟩,⟨Z590,Z2047,Z3661,Z590⟩,⟨(R u18 Z983 18),(R (R Z2300 u47 47) u61 61),(R (R Z3963 u15 15) u79 79),(R u18 Z983 18)⟩,⟨Z1355,(R Z2697 u114 114),Z1355,Z1355⟩⟩,⟨⟨Z342,(R u98 Z1829 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z342⟩,⟨Z664,(R Z2115 u97 97),Z3758,Z664⟩,⟨(R Z1070 u81 81),Z2375,Z4140,(R Z1070 u81 81)⟩,⟨Z1479,Z2762,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1538,(R (R (R Z2907 u88 88) u119 119) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),Z1905,Z3335,(R u65 Z452 65)⟩,⟨Z817,(R u111 Z2203 111),Z3831,Z817⟩,⟨Z1192,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1192,Z1192⟩⟩,⟨⟨Z187,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2966,Z187⟩,⟨Z548,(R Z2007 u119 119),Z3496,Z548⟩,⟨Z951,Z2257,Z3875,Z951⟩,⟨(R u18 Z1299 18),Z2664,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z249,Z1789,(R Z3015 u114 114),Z249⟩,⟨(R Z614 u92 92),Z2064,Z3682,(R Z614 u92 92)⟩,⟨(R (R Z1021 u88 88) u92 92),Z2329,(R (R Z3969 u15 15) u79 79),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z356,(R u98 Z1840 98),(R (R Z3200 u61 61) u64 64),Z356⟩,⟨Z694,(R u34 Z2126 34),Z3762,Z694⟩,⟨(R u18 Z1082 18),(R u127 (R u111 Z2416 111) 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2782,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1542,(R (R Z2933 u59 59) u61 61),(R u1 Z103 1)⟩,⟨Z472,(R u98 Z1932 98),Z3384,Z472⟩,⟨Z823,(R Z2220 u123 123),Z3839,Z823⟩,⟨(R Z1256 u17 17),(R (R Z2616 u55 55) u59 59),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1739 98),(R Z2989 u50 50),(R u1 Z201 1)⟩,⟨(R Z560 u79 79),Z2019,Z3553,(R Z560 u79 79)⟩,⟨Z961,Z2266,Z3879,Z961⟩,⟨(R u82 Z1322 82),Z2679,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1795 u97 97),(R (R Z3092 u59 59) u64 64),(R Z298 u66 66)⟩,⟨Z625,Z2080,Z3719,Z625⟩,⟨Z1053,Z2341,(R (R Z3975 u15 15) u79 79),Z1053⟩,⟨Z1401,(R (R Z2747 u119 119) u125 125),Z1401,Z1401⟩⟩,⟨⟨Z374,Z1860,(R (R Z3224 u125 125) u128 128),Z374⟩,⟨Z722,(R u98 Z2151 98),Z3784,Z722⟩,⟨(R u82 Z1109 82),(R u111 (R Z2430 u79 79) 111),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1510,Z2789,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R u31 Z1562 31) 63),Z2947,(R u65 Z126 65)⟩,⟨Z516,(R u98 Z1943 98),Z3439,Z516⟩,⟨(R u82 Z906 82),Z2230,Z3859,(R u82 Z906 82)⟩,⟨Z1271,Z2630,Z1271,Z1271⟩⟩,⟨⟨(R u1 Z213 1),Z1752,Z2995,(R u1 Z213 1)⟩,⟨Z581,Z2030,Z3632,Z581⟩,⟨(R Z966 u81 81),Z2276,(R (R Z3940 u15 15) u79 79),(R Z966 u81 81)⟩,⟨(R Z1337 u92 92),Z2690,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R Z326 u15 15),(R u34 Z1810 34),Z3111,(R Z326 u15 15)⟩,⟨(R Z644 u15 15),Z2106,Z3737,(R Z644 u15 15)⟩,⟨Z1063,Z2363,(R (R Z3979 u15 15) u79 79),Z1063⟩,⟨Z1413,(R Z2751 u125 125),Z1413,Z1413⟩⟩,⟨⟨(R u1 Z417 1),(R Z1877 u33 33),Z3317,(R u1 Z417 1)⟩,⟨Z790,(R u98 Z2160 98),Z3791,Z790⟩,⟨(R u31 Z1134 31),(R (R Z2460 u47 47) u64 64),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z1527,(R Z2804 u114 114),Z1527,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1533,(R (R Z2883 u55 55) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),Z1894,Z3327,(R u65 Z447 65)⟩,⟨Z797,(R (R Z2195 u47 47) u59 59),Z3827,Z797⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z146,Z1606,(R Z2963 u125 125),Z146⟩,⟨Z541,(R (R Z1982 u47 47) u55 55),Z3488,Z541⟩,⟨Z948,Z2242,Z3868,Z948⟩,⟨(R Z1282 u81 81),Z2647,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1778,Z3004,(R u65 Z237 65)⟩,⟨Z592,Z2051,Z3665,Z592⟩,⟨(R u82 Z999 82),(R (R Z2302 u47 47) u61 61),(R (R Z3964 u15 15) u79 79),(R u82 Z999 82)⟩,⟨Z1381,(R Z2699 u114 114),Z1381,Z1381⟩⟩,⟨⟨Z345,(R u98 Z1836 98),Z3177,Z345⟩,⟨(R Z666 u79 79),Z2117,Z3759,(R Z666 u79 79)⟩,⟨(R Z1072 u81 81),Z2377,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1481,Z2767,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1539,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R u34 Z1912 34),Z3337,Z455⟩,⟨Z819,(R u111 Z2207 111),Z3833,Z819⟩,⟨Z1198,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1198,Z1198⟩⟩,⟨⟨(R Z190 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2972,(R Z190 u66 66)⟩,⟨Z554,Z2011,Z3524,Z554⟩,⟨Z952,Z2259,Z3876,Z952⟩,⟨(R u18 Z1303 18),Z2665,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z261,Z1791,(R Z3016 u114 114),Z261⟩,⟨(R Z615 u92 92),Z2067,Z3683,(R Z615 u92 92)⟩,⟨Z1023,Z2332,(R (R Z3970 u15 15) u79 79),Z1023⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z2724 u55 55) u61 61),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z365,(R u98 Z1841 98),(R (R Z3201 u61 61) u64 64),Z365⟩,⟨Z695,(R u34 Z2137 34),Z3763,Z695⟩,⟨(R u18 Z1087 18),(R u127 (R u111 Z2420 111) 127),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2783,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z113,Z1551,(R (R Z2934 u59 59) u61 61),Z113⟩,⟨Z489,(R u98 Z1936 98),Z3397,Z489⟩,⟨(R Z825 u79 79),Z2223,Z3848,(R Z825 u79 79)⟩,⟨Z1262,(R (R Z2619 u55 55) u59 59),Z1262,Z1262⟩⟩,⟨⟨(R u1 Z205 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2990 u50 50),(R u1 Z205 1)⟩,⟨Z565,Z2020,Z3609,Z565⟩,⟨Z962,Z2268,Z3881,Z962⟩,⟨(R u82 Z1323 82),Z2680,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z300,(R Z1796 u97 97),(R (R Z3093 u59 59) u64 64),Z300⟩,⟨Z627,Z2093,Z3721,Z627⟩,⟨Z1057,Z2343,(R (R Z3976 u15 15) u79 79),Z1057⟩,⟨Z1402,(R (R Z2748 u119 119) u125 125),Z1402,Z1402⟩⟩,⟨⟨Z388,Z1866,(R (R Z3225 u125 125) u128 128),Z388⟩,⟨Z777,(R u98 Z2152 98),Z3786,Z777⟩,⟨(R u82 Z1120 82),Z2435,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1516,Z2794,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u31 Z1566 31) 63),Z2958,(R u65 Z127 65)⟩,⟨Z520,(R u98 Z1948 98),Z3445,Z520⟩,⟨(R u82 Z907 82),Z2231,Z3860,(R u82 Z907 82)⟩,⟨Z1273,Z2636,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z226 65),Z1754,Z2997,(R u65 Z226 65)⟩,⟨Z586,Z2031,Z3635,Z586⟩,⟨(R Z967 u81 81),Z2294,Z3951,(R Z967 u81 81)⟩,⟨Z1341,Z2691,Z1341,Z1341⟩⟩,⟨⟨Z329,(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z329⟩,⟨Z652,Z2109,Z3738,Z652⟩,⟨Z1064,Z2367,(R (R Z3980 u15 15) u79 79),Z1064⟩,⟨Z1414,(R (R Z2752 u119 119) u125 125),Z1414,Z1414⟩⟩,⟨⟨(R u65 Z440 65),Z1881,Z3318,(R u65 Z440 65)⟩,⟨Z792,(R u98 Z2163 98),Z3801,Z792⟩,⟨(R u31 Z1140 31),(R u111 Z2468 111),(R u31 Z1140 31),(R u31 Z1140 31)⟩,⟨Z1528,(R Z2805 u114 114),Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1534,(R (R Z2884 u55 55) u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1898,Z3328,(R u65 Z449 65)⟩,⟨Z815,(R (R Z2196 u47 47) u59 59),Z3828,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z159⟩,⟨Z542,(R (R Z1983 u47 47) u55 55),Z3491,Z542⟩,⟨Z949,Z2252,Z3873,Z949⟩,⟨(R Z1286 u81 81),Z2652,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1780,Z3007,(R u65 Z238 65)⟩,⟨Z596,Z2054,Z3670,Z596⟩,⟨(R u82 Z1000 82),(R u111 Z2313 111),(R (R Z3965 u15 15) u79 79),(R u82 Z1000 82)⟩,⟨(R (R Z1388 u92 92) u95 95),Z2700,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),(R Z348 u79 79)⟩,⟨Z671,(R u34 Z2119 34),Z3760,Z671⟩,⟨(R Z1074 u81 81),(R u127 (R u111 Z2411 111) 127),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1490,Z2768,Z1490,Z1490⟩⟩⟩,⟨⟨⟨Z88,Z1540,(R (R (R Z2910 u88 88) u119 119) u128 128),Z88⟩,⟨Z460,(R u34 Z1916 34),Z3342,Z460⟩,⟨Z820,Z2211,Z3835,Z820⟩,⟨Z1201,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1201,Z1201⟩⟩,⟨⟨Z194,(R u98 Z1735 98),Z2977,Z194⟩,⟨Z558,Z2014,Z3525,Z558⟩,⟨Z953,Z2261,Z3877,Z953⟩,⟨(R u18 Z1308 18),Z2666,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z262,Z1792,(R Z3017 u114 114),Z262⟩,⟨(R Z616 u92 92),Z2074,Z3686,(R Z616 u92 92)⟩,⟨(R Z1044 u17 17),Z2333,(R (R Z3971 u15 15) u79 79),(R Z1044 u17 17)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2733,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z366,Z1852,Z3220,Z366⟩,⟨Z697,(R u98 Z2145 98),Z3765,Z697⟩,⟨Z1100,(R u127 (R u111 Z2422 111) 127),Z1100,Z1100⟩,⟨(R (R Z1499 u95 95) u125 125),Z2787,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 (R u31 Z1557 31) 63),(R (R Z2935 u59 59) u61 61),(R u65 Z118 65)⟩,⟨(R Z510 u66 66),(R u98 Z1937 98),Z3424,(R Z510 u66 66)⟩,⟨(R Z827 u79 79),Z2226,Z3854,(R Z827 u79 79)⟩,⟨Z1265,(R (R Z2620 u55 55) u59 59),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z207 1),Z1746,Z2992,(R u1 Z207 1)⟩,⟨Z569,Z2021,Z3613,Z569⟩,⟨Z963,Z2269,(R (R Z3897 u15 15) u79 79),Z963⟩,⟨(R u82 Z1332 82),Z2681,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z307,(R u34 Z1801 34),(R (R Z3094 u59 59) u64 64),Z307⟩,⟨Z628,Z2096,Z3722,Z628⟩,⟨Z1058,Z2345,(R (R Z3977 u15 15) u79 79),Z1058⟩,⟨Z1404,(R Z2749 u119 119),Z1404,Z1404⟩⟩,⟨⟨(R Z402 u88 88),(R Z1874 u33 33),(R (R Z3226 u125 125) u128 128),(R Z402 u88 88)⟩,⟨Z788,(R u98 Z2154 98),Z3787,Z788⟩,⟨(R u82 Z1121 82),(R (R Z2458 u47 47) u64 64),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1519,Z2795,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 (R u31 Z1568 31) 63),(R (R Z2959 u123 123) u125 125),(R u65 Z128 65)⟩,⟨Z521,(R u98 Z1950 98),Z3446,Z521⟩,⟨(R u82 Z910 82),Z2233,Z3861,(R u82 Z910 82)⟩,⟨Z1274,(R (R Z2641 u119 119) u123 123),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z231 65),Z1763,Z2998,(R u65 Z231 65)⟩,⟨Z587,Z2040,Z3639,Z587⟩,⟨Z970,(R (R Z2297 u47 47) u61 61),Z3952,Z970⟩,⟨(R u31 Z1342 31),Z2692,(R u31 Z1342 31),(R u31 Z1342 31)⟩⟩,⟨⟨Z332,(R u98 Z1827 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z332⟩,⟨Z654,(R Z2112 u97 97),Z3741,Z654⟩,⟨Z1065,Z2369,Z4124,Z1065⟩,⟨Z1447,Z2753,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z441 65),Z1886,Z3319,(R u65 Z441 65)⟩,⟨Z793,Z2170,Z3805,Z793⟩,⟨(R (R Z1176 u88 88) u95 95),(R u111 Z2470 111),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z1529,Z2859,Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1535,Z2897,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R Z1900 u97 97),Z3333,(R u65 Z450 65)⟩,⟨Z816,(R u111 Z2197 111),Z3829,Z816⟩,⟨Z1191,Z2525,Z1191,Z1191⟩⟩,⟨⟨Z173,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2965,Z173⟩,⟨Z546,(R u111 Z1993 111),Z3495,Z546⟩,⟨Z950,Z2255,Z3874,Z950⟩,⟨(R u18 Z1290 18),Z2653,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1782,(R Z3013 u114 114),(R u65 Z239 65)⟩,⟨Z598,Z2057,Z3680,Z598⟩,⟨(R u82 Z1012 82),(R Z2327 u125 125),(R (R Z3966 u15 15) u79 79),(R u82 Z1012 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2721 u55 55) u61 61),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),Z353⟩,⟨Z676,(R u34 Z2125 34),Z3761,Z676⟩,⟨(R u18 Z1077 18),(R u127 (R u111 Z2414 111) 127),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2781,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1541,Z2912,(R u1 Z101 1)⟩,⟨Z471,(R u34 Z1918 34),Z3380,Z471⟩,⟨Z822,(R u111 Z2214 111),Z3837,Z822⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z199 1),(R u98 Z1736 98),Z2978,(R u1 Z199 1)⟩,⟨(R Z559 u79 79),Z2017,Z3534,(R Z559 u79 79)⟩,⟨Z960,Z2265,Z3878,Z960⟩,⟨(R u82 Z1319 82),Z2678,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1794 u97 97),Z3071,(R Z270 u2 2)⟩,⟨Z618,Z2076,Z3716,Z618⟩,⟨Z1051,Z2339,(R (R Z3972 u15 15) u79 79),Z1051⟩,⟨Z1397,Z2736,Z1397,Z1397⟩⟩,⟨⟨Z369,Z1855,Z3221,Z369⟩,⟨Z720,(R u98 Z2148 98),Z3774,Z720⟩,⟨(R u82 Z1107 82),(R u127 (R u111 Z2425 111) 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1500,Z2788,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 (R u31 Z1560 31) 63),(R (R Z2938 u59 59) u61 61),(R u65 Z125 65)⟩,⟨Z512,(R u98 Z1942 98),Z3437,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2229,Z3858,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1268,Z2624,Z1268,Z1268⟩⟩,⟨⟨(R u1 Z212 1),Z1751,Z2994,(R u1 Z212 1)⟩,⟨Z580,Z2028,Z3620,Z580⟩,⟨(R Z964 u81 81),Z2271,(R (R Z3919 u15 15) u79 79),(R Z964 u81 81)⟩,⟨(R u82 Z1334 82),Z2682,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z310,(R u34 Z1802 34),(R (R Z3096 u59 59) u64 64),Z310⟩,⟨(R Z639 u15 15),Z2100,Z3733,(R Z639 u15 15)⟩,⟨Z1059,Z2361,(R (R Z3978 u15 15) u79 79),Z1059⟩,⟨Z1410,(R (R Z2750 u119 119) u125 125),Z1410,Z1410⟩⟩,⟨⟨(R Z404 u88 88),(R Z1875 u33 33),(R (R Z3227 u125 125) u128 128),(R Z404 u88 88)⟩,⟨Z789,(R u98 Z2157 98),Z3789,Z789⟩,⟨Z1129,(R (R Z2459 u47 47) u64 64),Z1129,Z1129⟩,⟨Z1520,(R Z2802 u114 114),Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 (R u31 Z1571 31) 63),(R (R Z2960 u123 123) u125 125),(R u65 Z129 65)⟩,⟨Z522,Z1958,Z3456,Z522⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2236,Z3863,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1277,(R (R Z2642 u119 119) u123 123),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z232 65),Z1764,Z3001,(R u65 Z232 65)⟩,⟨Z588,Z2043,Z3641,Z588⟩,⟨(R u18 Z981 18),(R (R Z2299 u47 47) u61 61),Z3960,(R u18 Z981 18)⟩,⟨(R u31 Z1346 31),(R Z2696 u114 114),(R u31 Z1346 31),(R u31 Z1346 31)⟩⟩,⟨⟨Z336,(R u98 Z1828 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z336⟩,⟨Z663,(R Z2114 u97 97),Z3756,Z663⟩,⟨Z1069,Z2374,Z4132,Z1069⟩,⟨Z1478,Z2755,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z443 65),Z1888,Z3323,(R u65 Z443 65)⟩,⟨Z795,(R (R Z2191 u47 47) u59 59),Z3823,Z795⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2488,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1530,(R (R Z2880 u55 55) u64 64),Z1530,Z1530⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
