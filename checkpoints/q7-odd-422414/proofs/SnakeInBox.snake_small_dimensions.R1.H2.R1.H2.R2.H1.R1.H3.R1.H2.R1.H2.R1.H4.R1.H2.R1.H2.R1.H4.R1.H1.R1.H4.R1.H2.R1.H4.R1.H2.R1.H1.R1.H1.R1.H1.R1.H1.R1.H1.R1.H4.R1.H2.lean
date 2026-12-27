import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622121) (lf 120410953375891) (lf 1117027414004367540)) (node (lf 79174434898054) (lf 2007221) (lf 50583642456138) (lf 3350935)) (node (lf 51129505521691) (lf 16979959965) (lf 123709555343520) (lf 2031736)) (node (lf 3825606697) (lf 128656552321162) (lf 13429788193594314162220) (lf 128657893703776))) (node (node (lf 13355786375) (lf 106114751783081) (lf 14564368595) (lf 1121530463204868280)) (node (lf 5570453523) (lf 101167352135830) (lf 53332555816989) (lf 3244381)) (node (lf 2147663886) (lf 178126521466952) (lf 128108608643271) (lf 123156980039726)) (node (lf 58827026571307) (lf 14027432077) (lf 62129722695729) (lf 138554572243056))) (node (node (lf 5033287691) (lf 63225610018867) (lf 119311441649815) (lf 3227907)) (node (lf 47832446984199) (lf 136902151184567) (lf 139103322218715) (lf 3309941)) (node (lf 123156108116112) (lf 127008023044231) (lf 136905372803303) (lf 123157785346106)) (node (lf 1053937981860438154) (lf 6510223377) (lf 63779392733234) (lf 1053937981860438154))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 123709622509781) (lf 3211559)) (node (lf 3959644171) (lf 102816283967642) (lf 9298154428528259072156) (lf 131951059927056)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 58830449360938) (lf 119861129461846)) (node (lf 26941189316623) (lf 50033618231379) (lf 68727329415253) (lf 26941189316623)))) (node (node (node (lf 1204359) (lf 62125695688721) (lf 981902380739747986) (lf 66528305946681)) (node (lf 6493974569610265067656) (lf 31339772698647) (lf 121510733439179) (lf 3293509)) (node (lf 10537361549) (lf 1581121) (lf 194620672491619) (lf 105563585773596)) (node (lf 12416524455) (lf 7315497035) (lf 139104396091565) (lf 138553498501216))) (node (node (lf 11208417415) (lf 132504104607919) (lf 16443449557) (lf 68727262249052)) (node (lf 12013756563) (lf 35737953558581) (lf 68725987057749) (lf 3260771)) (node (lf 4362346525) (lf 14228750536) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 58827026554891) (lf 5436399631) (lf 62129655578672) (lf 58827026554891))) (node (node (lf 9597722763) (lf 32439284424723) (lf 972895731106496662) (lf 3326211)) (node (lf 100065692762246) (lf 864792845495992488) (lf 139103053766861) (lf 3219847)) (node (lf 1482921) (lf 1646665) (lf 136905372803241) (lf 133053390143546)) (node (lf 7315234859) (lf 62127843385361) (lf 134706483716275) (lf 7315234859))) (node (node (lf 3154255887) (lf 1089973376486105234) (lf 136903762043081) (lf 3244331)) (node (lf 102814874558611) (lf 16980123835) (lf 53332555800609) (lf 1277980)) (node (lf 100616656707719) (lf 15638012041) (lf 15772246187) (lf 131955757547606)) (node (lf 26391433494542) (lf 63228026216531) (lf 66528305913909) (lf 26391433494542)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 5973385299) (lf 66528238829624)) (node (lf 7674638256168252850312) (lf 30790016876566) (lf 120960977617050) (lf 3162443)) (node (lf 2214813719) (lf 4362469408) (lf 16242229475) (lf 126454307012636)) (node (lf 11879653513) (lf 7315628109) (lf 1974507) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 48934106587159) (lf 139104664527069)) (node (lf 116560313360530) (lf 66524279136297) (lf 68725987057693) (lf 3309929)) (node (lf 6510092321) (lf 56630687899719) (lf 62129454243881) (lf 126456051843126)) (node (lf 10994736881380184383498) (lf 5369282574) (lf 16175145169) (lf 10994736881380184383498))) (node (node (lf 11476787339) (lf 11289668611578937106450) (lf 53332287348821) (lf 3244315)) (node (lf 1269787) (lf 3959832618) (lf 123709890928797) (lf 100065222246416)) (node (lf 30239724216359) (lf 5973352521) (lf 1117024664621220008) (lf 119859653066816)) (node (lf 1417387) (lf 132505178579089) (lf 134156727894194) (lf 1417387))) (node (node (lf 122891) (lf 3825639445) (lf 1008925627905638600) (lf 3244337)) (node (lf 120409073885339) (lf 16980074669) (lf 53332488683552) (lf 1572928)) (node (lf 127005875298439) (lf 7181393995) (lf 62129722712141) (lf 123159932829786)) (node (lf 11879702695) (lf 12470404365078758055954) (lf 139104933028083) (lf 11879702695)))) (node (node (node (lf 4764917767) (lf 91882494649641645356941328) (lf 7852466261) (lf 136904835801273)) (node (lf 3422740499) (lf 101717107859607) (lf 1810525) (lf 3293523)) (node (lf 17593931055118) (lf 12953460897) (lf 57181517660230) (lf 136349911810076)) (node (lf 15637749897) (lf 15906480331) (lf 1925295) (lf 136355146301546))) (node (node (lf 109962438189190) (lf 8855301943827497320616) (lf 48384350765078) (lf 139104597410012)) (node (lf 47832446984211) (lf 11511308769138242388008) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 123705863938193) (lf 56630687883271) (lf 66528037642281) (lf 138550679928886)) (node (lf 129205167038635) (lf 7583965261) (lf 64329148555315) (lf 129205167038635))) (node (node (lf 13624500363) (lf 133602945179827) (lf 66526426882121) (lf 3260709)) (node (lf 6107144219) (lf 12550824107) (lf 9298167940976811344076) (lf 119856431841296)) (node (lf 56628540203047) (lf 14564270279) (lf 58830516477995) (lf 131954281152576)) (node (lf 1941677) (lf 132506252353681) (lf 2007157) (lf 1941677))) (node (node (lf 3154239495) (lf 1482931) (lf 51133398278219) (lf 3309875)) (node (lf 981870491076804746) (lf 12953428125) (lf 123709890961569) (lf 1884262)) (node (lf 1384489) (lf 12175328519691929477130) (lf 68727060930637) (lf 133055537627226)) (node (lf 792729753094504590) (lf 133605092925651) (lf 139104664576181) (lf 792729753094504590))))) (node (node (node (node (lf 155655) (lf 62125695688745) (lf 133605092909203) (lf 1135041812513849524)) (node (lf 95667109314694) (lf 1499191) (lf 50583642456090) (lf 3178821)) (node (lf 414348759850500116) (lf 864793395117523100) (lf 1013430876934635680) (lf 2064508)) (node (lf 7046832169) (lf 1679437) (lf 139104396091627) (lf 131956428636256))) (node (node (lf 10134610055) (lf 97318524493969) (lf 14832804051) (lf 136904768684216)) (node (lf 10403111059) (lf 101167352037526) (lf 68725718605909) (lf 3342685)) (node (lf 1745010702) (lf 1679561) (lf 15638257831) (lf 131953073193006)) (node (lf 58827831877675) (lf 15906611405) (lf 62129722499121) (lf 136355683172466))) (node (node (lf 2885902347) (lf 32439150206995) (lf 118211661586583) (lf 3260675)) (node (lf 10256777044238822162438) (lf 136901614297257) (lf 123709890977949) (lf 3342709)) (node (lf 123158188531868) (lf 126458200129735) (lf 136904835915977) (lf 126456320278586)) (node (lf 1053944578930204810) (lf 7583965201) (lf 63779392602162) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 133603213598867) (lf 136903762043093) (lf 3309863)) (node (lf 6107127819) (lf 12953542837) (lf 9298167940976408625308) (lf 133050571571216)) (node (lf 10847144912192706764806) (lf 14027399305) (lf 15906726115) (lf 123159664394326)) (node (lf 25841409253391) (lf 63227757764691) (lf 68727329415221) (lf 25841409253391)))) (node (node (node (lf 1204363) (lf 35737416605713) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 121510733439131) (lf 3342661)) (node (lf 14832345243) (lf 35737953509409) (lf 194621209362531) (lf 117658213859356)) (node (lf 11342766217) (lf 6241787981) (lf 1080994218401956012) (lf 128658296356966))) (node (node (lf 13355901063) (lf 106114751766673) (lf 16443482325) (lf 8389558380)) (node (lf 14161240211) (lf 66524279136309) (lf 53332555767837) (lf 3309923)) (node (lf 6509830173) (lf 1630279) (lf 1908841) (lf 117659958689846)) (node (lf 58827831861259) (lf 5033746447) (lf 62129655382064) (lf 58827831861259))) (node (node (lf 11476770955) (lf 63225878470707) (lf 118761685827734) (lf 3350935)) (node (lf 117657878806662) (lf 1116994424628740264) (lf 121510733389981) (lf 1179664)) (node (lf 1482925) (lf 5436416071) (lf 136904835670185) (lf 136351925076026)) (node (lf 3288702989) (lf 62128917192721) (lf 134706483585203) (lf 3288702989))) (node (node (lf 139279) (lf 1482805) (lf 136904298930389) (lf 3309867)) (node (lf 120407060603027) (lf 12550840477) (lf 53332555735073) (lf 1425454)) (node (lf 127005875314855) (lf 1663051) (lf 1062978719843958954) (lf 133055269191766)) (node (lf 25841342136334) (lf 50033618214931) (lf 13724918087124272185396) (lf 25841342136334)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 6241820755) (lf 66527433523256)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 120960977551514) (lf 3342667)) (node (lf 2214813711) (lf 35737886392352) (lf 16242262243) (lf 128653330300956)) (node (lf 15637815465) (lf 7315496973) (lf 1974503) (lf 138553901154406))) (node (node (lf 110510650499207) (lf 132504104607913) (lf 48934106488855) (lf 16980549869)) (node (lf 1237015) (lf 66524816023605) (lf 68725718556701) (lf 3342697)) (node (lf 35736342732817) (lf 6912925767) (lf 66527500755017) (lf 128655075131446)) (node (lf 102816082665643) (lf 4966629390) (lf 132507057660081) (lf 102816082665643))) (node (node (lf 13624270987) (lf 11289920813158069854226) (lf 66526426882133) (lf 3178789)) (node (lf 1946378259) (lf 3959832602) (lf 139103322218701) (lf 102264245534736)) (node (lf 56628003282983) (lf 7047094345) (lf 1925227) (lf 123158187999296)) (node (lf 1450157) (lf 132506252353737) (lf 134156727763122) (lf 1450157))) (node (node (lf 3154239499) (lf 7852204085) (lf 1117012018962530504) (lf 3309873)) (node (lf 120409073868947) (lf 16980074653) (lf 53332488618016) (lf 1753174)) (node (lf 819750800968704134) (lf 6107521035) (lf 62129722712109) (lf 126458467762266)) (node (lf 96218744414351) (lf 12470512451469814947858) (lf 136905641320661) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 106114751783085) (lf 5973385237) (lf 136905574121688)) (node (lf 5570224147) (lf 100617327796375) (lf 53332555817045) (lf 3342675)) (node (lf 17593931055118) (lf 106115221553312) (lf 57181517660198) (lf 138548935098396)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 1892527) (lf 138554169589866))) (node (node (lf 1138699) (lf 8855234388183685070992) (lf 48384350666774) (lf 3162371)) (node (lf 3691175943) (lf 106115288719541) (lf 105181121531399715324264476) (lf 3285391)) (node (lf 123708011454621) (lf 12027736550504451858438) (lf 13282160193960348811304) (lf 105565599039546)) (node (lf 102816082649227) (lf 6510223433) (lf 64329148424243) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 66526963769429) (lf 3309861)) (node (lf 50031738724379) (lf 12550824091) (lf 8265136760400524181660) (lf 123154966773776)) (node (lf 56628003266567) (lf 15638012103) (lf 59380809351242) (lf 133053792796736)) (node (lf 1433647) (lf 1080987069898653896) (lf 68727597867123) (lf 1433647))) (node (node (lf 385039) (lf 16443154611) (lf 51133398278171) (lf 3326259)) (node (lf 981886983818403986) (lf 16980123821) (lf 123709823844560) (lf 1917034)) (node (lf 3288670247) (lf 129207314784459) (lf 68727060930605) (lf 136354072559706)) (node (lf 1450033) (lf 133605361361107) (lf 139104933028053) (lf 1450033))))) (node (node (node (node (lf 141838208024582) (lf 35737416622097) (lf 133605361344659) (lf 1135043461982617780)) (node (lf 1187857) (lf 31339772796967) (lf 50583642390554) (lf 3195205)) (node (lf 414348759850500108) (lf 1135009372759752860) (lf 1859683) (lf 100066027552796)) (node (lf 7046897705) (lf 5436448843) (lf 139104127639757) (lf 133055940280416))) (node (node (lf 11208351879) (lf 132503030849705) (lf 16443416787) (lf 2072701)) (node (lf 12013723795) (lf 100617260679318) (lf 68725718605901) (lf 3318163)) (node (lf 1318945) (lf 1745097) (lf 15504007367) (lf 136351119769646)) (node (lf 32438747488267) (lf 14832738445) (lf 62129454063665) (lf 138554706460786))) (node (node (lf 5033385995) (lf 63225878454323) (lf 118761685926086) (lf 3285391)) (node (lf 118209782145171) (lf 136902151184565) (lf 139103053766869) (lf 3252619)) (node (lf 160532187676712) (lf 117661167575174) (lf 136904835915945) (lf 128655343566906)) (node (lf 1417261) (lf 62128917192781) (lf 63228495937586) (lf 1417261))) (node (node (lf 1140973575) (lf 837769598330101906) (lf 123709622509769) (lf 3326247)) (node (lf 6107389979) (lf 12953542829) (lf 1843297) (lf 136349106503696)) (node (lf 100617059377319) (lf 15638143177) (lf 15772442827) (lf 126458199326806)) (node (lf 26391433527334) (lf 63228026200147) (lf 68727597867093) (lf 26391433527334)))) (node (node (node (lf 9799024774) (lf 62126769446957) (lf 1089990970819895442) (lf 66528238960728)) (node (lf 7674638247921714299016) (lf 30790016974886) (lf 120960977617098) (lf 3162439)) (node (lf 14832378013) (lf 4362534960) (lf 194621209395299) (lf 119857237147676)) (node (lf 15637749927) (lf 7315529805) (lf 1135037413930401964) (lf 131956831289446))) (node (node (lf 13356032135) (lf 132504104607917) (lf 1761367) (lf 8389558364)) (node (lf 14161436819) (lf 35737953558569) (lf 68725987057741) (lf 3342691)) (node (lf 4362346513) (lf 5839069255) (lf 66528037642343) (lf 119858981978166)) (node (lf 10994520702001000833034) (lf 5369315398) (lf 62129386946608) (lf 10994520702001000833034))) (node (node (lf 13624254603) (lf 63225610002451) (lf 118211594469526) (lf 3162391)) (node (lf 117659959222418) (lf 1531963) (lf 139103053766813) (lf 85771570872336)) (node (lf 12081004712) (lf 5973286983) (lf 1080992019110232232) (lf 138550948364346)) (node (lf 7315267629) (lf 132506252353741) (lf 133605898215603) (lf 7315267629))) (node (node (lf 3154255887) (lf 3825639475) (lf 136904298930377) (lf 3178801)) (node (lf 102814874558603) (lf 16980074677) (lf 53332287299617) (lf 1490998)) (node (lf 100617059360903) (lf 6107537483) (lf 1941613) (lf 136353804124246)) (node (lf 97318524510375) (lf 63227757748243) (lf 13724936101522781667380) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 91880723694654925561987088) (lf 7852433491) (lf 136905641238745)) (node (lf 1204243) (lf 101717107957927) (lf 990912328639266970) (lf 3162451)) (node (lf 2214780943) (lf 12953526449) (lf 1892455) (lf 131951865233436)) (node (lf 12416524425) (lf 14027432139) (lf 1974447) (lf 131957099724906))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 47834326425623) (lf 16980549853)) (node (lf 3691175955) (lf 66524816023593) (lf 68725718491165) (lf 3178861)) (node (lf 53330676293661) (lf 5839052807) (lf 66527500754985) (lf 131953610063926)) (node (lf 96218878664843) (lf 1712209) (lf 1085497268139327664) (lf 96218878664843))) (node (node (lf 11476885643) (lf 102816619602099) (lf 53332287348809) (lf 3195173)) (node (lf 1946378251) (lf 3959767066) (lf 123709890863261) (lf 105562780467216)) (node (lf 56628540153895) (lf 7047159881) (lf 59930565173323) (lf 126456722931776)) (node (lf 15906250925) (lf 123709085524113) (lf 1099011914909499570) (lf 15906250925))) (node (node (lf 3154239495) (lf 522448346657734676) (lf 1117015867454554312) (lf 3162419)) (node (lf 120409073868939) (lf 12953493661) (lf 53332220182560) (lf 1785946)) (node (lf 1035923583082487942) (lf 7181262859) (lf 68726792478797) (lf 128657491050586)) (node (lf 11745452199) (lf 12470512453668838203410) (lf 136905641320629) (lf 11745452199)))) (node (node (node (lf 9597689991) (lf 97318524526737) (lf 7852499029) (lf 136905574121656)) (node (lf 3422773267) (lf 828762948696850582) (lf 53332555817037) (lf 3211609)) (node (lf 2147696662) (lf 630857) (lf 57181517430822) (lf 105564793733166)) (node (lf 1400875) (lf 14832771277) (lf 131957100691630) (lf 133057014022256))) (node (node (lf 1812062219) (lf 1466419) (lf 47834259308566) (lf 3187075)) (node (lf 5838659591) (lf 136901614297269) (lf 123709890978005) (lf 3178869)) (node (lf 123708011454609) (lf 127008023060679) (lf 13282196222757367775272) (lf 117660227125306)) (node (lf 129205167055019) (lf 7583965257) (lf 63228563054643) (lf 129205167055019))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 66526963769417) (lf 3326245)) (node (lf 3959644179) (lf 12550758555) (lf 9298167940976811344028) (lf 126453501706256)) (node (lf 56628540137479) (lf 13490512009) (lf 59380809351210) (lf 136352327729216)) (node (lf 26941189349415) (lf 1080978823225868432) (lf 66528306159701) (lf 26941189349415))) (node (node (lf 96216999387275) (lf 1515701) (lf 51133398212635) (lf 3211577)) (node (lf 981886983818403978) (lf 16980123805) (lf 123709823844512) (lf 1966192)) (node (lf 3825541159) (lf 120410282221707) (lf 13429734148749316948012) (lf 138553095848026)) (node (lf 35737416622125) (lf 120410819158163) (lf 139104933028021) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 1089990970954121427) (lf 2039929)) (node (lf 44533509398543) (lf 31339772796951) (lf 50033282596890) (lf 3227973)) (node (lf 10805813403) (lf 1135012671294636188) (lf 63229100089443) (lf 102265050841116)) (node (lf 11879653543) (lf 6241755211) (lf 139104396091597) (lf 136354475212896))) (node (node (lf 13355835527) (lf 106114751783057) (lf 14832836821) (lf 68727329366109)) (node (lf 14161207443) (lf 1515577) (lf 68725718605853) (lf 3162467)) (node (lf 2214830097) (lf 1745101) (lf 15504007335) (lf 102266795671606)) (node (lf 58827831894059) (lf 5436432399) (lf 62129655578704) (lf 138555109113976))) (node (node (lf 5033517067) (lf 63225475784723) (lf 118761685926038) (lf 3293443)) (node (lf 118209782145159) (lf 136902151184553) (lf 121510733455517) (lf 3187075)) (node (lf 1417385) (lf 126457260597382) (lf 136905372803273) (lf 131953878499386)) (node (lf 3288703019) (lf 62128917192777) (lf 134706483716307) (lf 3288703019))) (node (node (lf 1140973575) (lf 1089971177462849682) (lf 136904298930391) (lf 3162411)) (node (lf 85232590957988797898440714) (lf 12953542813) (lf 53332555800657) (lf 138548129792016)) (node (lf 96218610196615) (lf 14564270217) (lf 15772442795) (lf 128657222615126)) (node (lf 26391433527310) (lf 63227623530515) (lf 68727597867061) (lf 26391433527310)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 1744981) (lf 66528238960696)) (node (lf 7674638256168252850316) (lf 30790016974870) (lf 990912328639266970) (lf 3211591)) (node (lf 8117288054694580748428) (lf 4362534944) (lf 15705358563) (lf 123155772080156)) (node (lf 12416589993) (lf 5436448781) (lf 1135039063399170220) (lf 133056342933606))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 48934106587207) (lf 8389492828)) (node (lf 46732801122323) (lf 66524816023607) (lf 53332555702301) (lf 3178857)) (node (lf 6509830161) (lf 6912811079) (lf 62129454243913) (lf 123157516910646)) (node (lf 10994736874783114616842) (lf 5369315342) (lf 16175177937) (lf 10994736874783114616842))) (node (node (lf 10403045515) (lf 63225878437907) (lf 1777753) (lf 3277079)) (node (lf 117659959222406) (lf 32439015923739) (lf 139103322218709) (lf 95667175669776)) (node (lf 1368103) (lf 7047028807) (lf 1117020816129196200) (lf 117660629778496)) (node (lf 7315234829) (lf 123709085556881) (lf 134156727894226) (lf 7315234829))) (node (node (lf 3154239499) (lf 7852171315) (lf 9150593986187843240136) (lf 3211569)) (node (lf 120407060603019) (lf 12550774941) (lf 53332488683600) (lf 1523770)) (node (lf 127005875364007) (lf 7181279307) (lf 68727060930667) (lf 138552827412566)) (node (lf 11879702699) (lf 63228026183699) (lf 13724936103172250435636) (lf 11879702699)))) (node (node (node (lf 2617434119) (lf 91882494582086001678942224) (lf 6241853525) (lf 136905641107641)) (node (lf 1812127763) (lf 101717107957911) (lf 120410617757850) (lf 3277139)) (node (lf 1812127759) (lf 12953526433) (lf 57731273482279) (lf 133051376877596)) (node (lf 15637881001) (lf 14832738507) (lf 1925351) (lf 133056611369066))) (node (node (lf 109960827576454) (lf 132504104607889) (lf 48384350765126) (lf 16980484317)) (node (lf 5838659603) (lf 11511308765289750364200) (lf 105180088500219139439820828) (lf 3244397)) (node (lf 106113677893777) (lf 6912794631) (lf 66528037642313) (lf 136351656640566)) (node (lf 102815948431499) (lf 6510223437) (lf 1990771) (lf 102815948431499))) (node (node (lf 13624369291) (lf 100617462112403) (lf 66526963769431) (lf 3227941)) (node (lf 3959660571) (lf 32438948806682) (lf 139103322218653) (lf 117657408552976)) (node (lf 30239724199943) (lf 14027399367) (lf 59930565173291) (lf 128655746220096)) (node (lf 1417357) (lf 132505178546321) (lf 133605831098546) (lf 1417357))) (node (node (lf 122887) (lf 12416622771) (lf 1794139) (lf 3277107)) (node (lf 837755303000948874) (lf 16980123829) (lf 123709890961617) (lf 1835104)) (node (lf 1035927981128999046) (lf 58829979607051) (lf 68726792478765) (lf 131956025983066)) (node (lf 11745452175) (lf 120410953392339) (lf 139104664576213) (lf 11745452175)))) (node (node (node (lf 10134560903) (lf 132503030849709) (lf 7852433429) (lf 136905573990584)) (node (lf 5570256915) (lf 101167352135846) (lf 68725987057755) (lf 3178845)) (node (lf 2147696654) (lf 696397) (lf 56631426072614) (lf 119858445107246)) (node (lf 32438747504683) (lf 15906513101) (lf 1974385) (lf 136355548954736))) (node (node (lf 2885804043) (lf 32439284441139) (lf 119311441748119) (lf 3195139)) (node (lf 5838921751) (lf 106115288719529) (lf 123709890977997) (lf 3277173)) (node (lf 105563922071696) (lf 118210990497927) (lf 13282196226605859799080) (lf 119859250413626)) (node (lf 129205167022219) (lf 7584096337) (lf 63779392733266) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 133603213631667) (lf 12691900403601495457864) (lf 3162407)) (node (lf 6107127827) (lf 102816351084699) (lf 9298167940976811278492) (lf 128652524994576)) (node (lf 10846928735012546469894) (lf 14564335817) (lf 59380809154602) (lf 138551351017536)) (node (lf 26941189349391) (lf 1728595) (lf 66528306159669) (lf 26941189349391))) (node (node (lf 96216999387271) (lf 16443187381) (lf 50033349713947) (lf 3309881)) (node (lf 1286173) (lf 16980025501) (lf 123709823778976) (lf 1982578)) (node (lf 7046766631) (lf 129207314768011) (lf 13429788191944845393964) (lf 126458870415456)) (node (lf 62125695688749) (lf 133605361377491) (lf 1135043461982863540) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea636d82090e41 0x1c7610482130e39 0x1c7436782070da9 0x1c761df83ac8d9f) (w 0x79a3d5c35f0651 0x14b43c347ad80d2 0x14b437c47af8efe 0x1ece072811c8f63)) (q (w 0x1ed63bd874b0262 0x13d23dbc0e50e81 0x14b430647b98262 0x1dcc07287428f77) (w 0x1e341e586dc8f7b 0x1f0615382a08f7f 0x5123e1c3950f55 0x1f1632d814d038a))) (q (q (w 0x1ada3e3c0e5023d 0xc842bf86870d8a 0x1f260ac81e48aff 0x1c523e5c2070625) (w 0xa823e6c7770942 0x53c15247cf8166 0x1f4e0d381e68fa3 0x1f56098812d0db5)) (q (w 0x16b23ebc4570de5 0xc4c27a860b8c16 0x1f6e131800c8fb3 0x194c33ac6c70ce9) (w 0xa323eec14504a6 0x9fc30247df855e 0x1f8e2f3862a8fc3 0x1f9610185390b51)))) (q (q (q (w 0x1f9e1ab835f0895 0x9923f4c52d0c25 0x4c418747eb84ee 0x191432c81448fdb) (w 0x13fc21087c28c8b 0x1966249849109fa 0xc8435086c50d0d 0xb9c3a647ef896e)) (q (w 0xbcc39d47f18ebe 0x323f8c7f105fa 0x8cc18d47f38376 0x1fde1e985008feb) (w 0x1fe638182fd0de1 0x8cc3fdc2f70299 0x323fec31b03a6 0x1e223ffc0e901da))) (q (q (w 0xc12400c74105e6 0x1a2a401c31b03a6 0x197419088058c96 0x134c2678328900f) (w 0x202e1ff84449013 0x3ea406c4c10cb1 0xb4a07dc0fd0016 0x1f0c24640fd847a)) (q (w 0xca2407c4c109fe 0x115c39b48118992 0x532395c72f0e56 0xabc3c34813831a) (w 0x195240ac72f0ea6 0x19f60a2867d0d92 0xb8c40bc2210299 0x86c0a6481985ca))))) (q (q (q (q (w 0x207634183209037 0x192e0a2864b0cb9 0x9c619082710d16 0x206a32ec5f10c3d) (w 0x17d4409481b8442 0x512409c61f0c46 0x100422346558caa 0x208612f86fe903f)) (q (w 0x1742411c5070df1 0x97400648258be2 0x20a61e98808904f 0x202419483cd09f5) (w 0x187c31185fb0a8e 0x20b62f8861a9057 0xaec417c2fb0299 0x1ff63fe8831857e))) (q (q (w 0x7c4419c279053d 0x3ec02d48359036 0x5bc419881a80b7 0x1e3c1f4877281f7) (w 0x1d441f4875a9067 0x20e6296851c906f 0x1e0215bc67d056d 0x3643b8467d8a0e)) (q (w 0x35c388483b8e1e 0x129c3b8483d8e86 0xb5241fc70f0f12 0x52c1654841834e) (w 0x1440444843828e 0xe5c1c0404b8096 0x1dca422c491092e 0xc12423c72d02b2)))) (q (q (q (w 0x7440e0484984fa 0x18ea426c2e11097 0x14329884f8d8e 0x6840d48851828a) (w 0x21560d381ea90a7 0x215e3cc82af0ead 0x18ee31e863b0009 0x138a31ec5db0b85)) (q (w 0xabc38048598846 0x51c0a4830490b7 0x1d2c0d3872490bb 0x217e13c82668e4b) (w 0x18b2430c0a30019 0x56428f48638bb6 0x219e258862890cb 0x16b2434c56d0c55))) (q (q (w 0x18e2435c3cb0412 0x160c31c486d8bb2 0x21be0c381748b07 0x2042438c2310299) (w 0x100424b4811898a 0x10a4300487381e6 0x21de178814c90eb 0x15b4436487985da)) (q (w 0x3cc248486d8b7e 0x18e4140860090f7 0x21fe12582d290fb 0x162a440c27904c9) (w 0x1b1c34a45b38b66 0x1a42441c6830d2b 0xd9c04946918d8e 0x1c8c10286e0910b)))))) (q (q (q (q (q (w 0x18ba391c1db040e 0x67417048878ade 0x222e30285d09113 0x11342238359068d) (w 0x163e2c7856a911b 0x16aa447c3ff092d 0x13e422348918ade 0x225613482a09127)) (q (w 0x113244bc4bf0651 0xca244cc029005a 0x224c248489b884e 0x10a41b383289127) (w 0x11842328328913b 0x22862368328913f 0xca2451c23d0549 0xce442948a58846))) (q (q (w 0x188c13f86028673 0x12f444b427f8c36 0x1d542838756914f 0x21b6436855a9153) (w 0x1532455c2770591 0x22b630d861f032e 0x162a457c1930c45 0x22ce31c88b183b2)) (q (w 0x5d245ac5170b51 0xa9445bc2a10312 0x22ee13e831a9173 0x22f60a4814b0476) (w 0xc84002884f0d05 0x213e2cc850e8d07 0x92442848bf8b36 0xa0430248c1847e)))) (q (q (q (w 0x1742462c6351187 0x22f413c88c7917e 0x111c21184fc9193 0x23361e983289197) (w 0xa92467c5050ba1 0xe7427e48d184be 0xc9c23988d38a02 0x162c31c48d58646)) (q (w 0xa7a2c5c3290852 0x14ac30e48d7854e 0x2366148851b054e 0x13f246dc3d50651) (w 0xb8246ec4ff0f86 0x201c0a248df84be 0x23860e9831a900f 0x238e2c885930a1d))) (q (q (w 0x239627f835f09f9 0xca4473c4290c71 0x18e22d7c3cd0b5e 0x36c38548e98be2) (w 0x56437c48eb8ec2 0x23be2a5861a91db 0xd1201ac0350651 0xc9c26f434586b2)) (q (w 0xf2c27a44dd89ba 0x23c60c4814c89bf 0x173a479c3ff088d 0xfec24888f58856) (w 0x186c0cb861e91ef 0x11341ac844691f3 0xe741d2808c91f7 0x314063800c91fb))))) (q (q (q (q (w 0xe4c0e7880691ff 0x18bc15982b5083e 0xc3c08181050c5a 0x125c1cb8490839f) (w 0x240612f85d68727 0x240e09e83cf09fd 0x1202482c5db0c21 0xdcc3414907893e)) (q (w 0x3640e7490986da 0x119c22341cf8252 0x123402b83809217 0x7640a6490d8922) (w 0x9ec2e58600921f 0x13f409c83dc8c03 0x2446193832509f6 0x17122c6c3a30b19))) (q (q (w 0x156a489c561059e 0xf8434149158ade 0x11ac450491787d6 0x23361e688cc9143) (w 0x24661b880d90909 0x1ba248dc0d70239 0xe248ec6cb024e 0x76049808f003a)) (q (w 0x174248fc49f0909 0x1a7422f492184be 0x117e19086850d92 0x1a7629783c70b4d) (w 0x169a491c2c70299 0x12842784925877e 0x24a60df88de924f 0x13c2495c3bb09e9)))) (q (q (q (w 0x127c278492d8962 0x1a2e3458320925f 0xc6a498c2bf0299 0xac2234933832a) (w 0x65c18d4935888a 0x24e6018808c926f 0x24ee49a83470889 0x13ea49ec4671159)) (q (w 0xa40ba493f88ce 0x250e14f82a11283 0xa7c15081491281 0x17b24a0c7e10c0a) (w 0x2fc08e45ed84e6 0xe8c1cf84fa928b 0x2526161814c928f 0xa8a4a5c52d0a31))) (q (q (w 0xafc14f494d831e 0x254605382a0929f 0x254e2fa82590ba1 0x186a343c6870641) (w 0x109430d49558a82 0x256630b82a092af 0x11224adc0e505ad 0x12fc24644498656)) (q (w 0x6342a6495d86f6 0x25862ec862c92bf 0xde24b1c0e50909 0x1a2419049658082) (w 0x259e28285ce8d13 0x173c2eb827b0c09 0xc8440286648c0b 0x15fe0e6857e900b))))))) (q (q (q (q (q (q (w 0x24ea4b4c6c10bd5 0x1ac1d7496b88ce 0x25be1f0890892db 0x220c190497187d6) (w 0x25ce07a84969107 0xa3a4bac52b0a31 0x131431c4977817e 0x25ee230893a92f3)) (q (w 0x17dc4bec4cf0c71 0x2606116814c92ff 0x18e24c1c49f09e5 0xccc1d649859012) (w 0x1c76199871c930f 0x146a4c4c0a50019 0x1ac08f498b829e 0x263e160861e931b))) (q (q (w 0x3ea462c42b1189 0x134448840fb862a 0x16be27b85ae9223 0x12323c6470009) (w 0x18fc00246498c92 0x190632080048c7f 0x512002c6430009 0x195c0a246438ca6)) (q (w 0x51632d81448ca7 0x1a9a190c6850641 0x1b1c34646578d8e 0x1936363864c8cb7) (w 0x199a32fc6c70cbd 0x1b2431f46678d8e 0x195636486548c7f 0x1902190c6c90641)))) (q (q (q (w 0x1b1432946418d8a 0x1a1636286868ca7 0x12343c6bb0d51 0x1a9434c40058d76) (w 0x191e35286468d1b 0x1992344c6a50d11 0x1a0433d46658d02 0x192634086488cf7)) (q (w 0x16ca300c4250c01 0xc5441a45b3873e 0x16be1e985ae8d03 0x1a2234cc2811191) (w 0xeca352c45908a6 0x1a9e243843d022e 0x261a354c5f50299 0x36c16946bb86e2))) (q (q (w 0x1b1e14b87ea8d8b 0x201a364c1d30299 0x22e241ac5330a6a 0x2132464c009014e) (w 0x5324c3c00b0156 0x3644a249918466 0x23d621188f49327 0x26562e884250bad)) (q (w 0x19224bec8b112f9 0x265e09080bd016e 0x25524ccc4a70c5d 0xcb434149558be6) (w 0x129c48c499b866a 0x259e1ef8966933b 0x10224cfc0a70811 0x192435649a1815a))))) (q (q (q (q (w 0x13fa4d2c50b1347 0x13541e789a78272 0x1dc1de89169353 0x192434d49ab80e2) (w 0x26be1ef85d2935b 0xeba4d8c5450299 0x201a4d9c06b0786 0x8f446749b58346)) (q (w 0x26de0fd8310919f 0x12424dcc3df0871 0x212c46f49bb87be 0xffc1ca848c9097) (w 0x11324dec4bf127e 0xcdc1d849bf8682 0xfbc484406780ce 0x270e1b884809383))) (q (q (w 0x18b2491c2c51245 0x8ac0a649c58b76 0x2726059844a938f 0x24223e7c23d0f9d) (w 0x16fa4e5c335065a 0x24d443049cd8bb2 0xbd40a649cf888e 0x15ec2bc880693a3)) (q (w 0xc6c0e9823a8af7 0x27562bb880693a7 0x169a4ebc3330761 0x16c44ab49d98ade) (w 0x276e2fd88b292af 0x111a4eec5fb0c71 0x129c24149df87be 0x2b446449e181b2)))) (q (q (q (w 0x278e195844c9193 0xcea4f2c0270899 0x7242c0468f8d1e 0x220c1f949e78ab6) (w 0xcee00a833a9107 0x13ba4f4c0770d05 0x141c2ad49eb877e 0xf7c24049ed86e2)) (q (w 0x27c6193847493df 0x239a4f9c64b0d71 0x183a473c87d084e 0x27d629c85ad0302) (w 0x10324fbc56f0c51 0x27e62258445014e 0x17022bec6b70af9 0xcec1d649fb8a12))) (q (q (w 0x17b4309433b875e 0x17dc1fc85ce8bdb 0x17b62f6860c93fb 0xeb22fcc5f90ba1) (w 0x19224ffc38b070e 0xec41d680410022 0x280e12c814c9403 0x32502c28704a1)) (q (w 0x1a8425c4a07814e 0x2841f846a18d0a 0xeb2504c5c10b7e 0x26fa4b2c3b112ca) (w 0xe442bf49bf818e 0x14b42d385ad1417 0x283e195844a941b 0x28461c883870ab5)))))) (q (q (q (q (q (w 0x1112509c64b0d65 0x176c4fb4a15867a 0x2866077888e942f 0x58250dc36b075d) (w 0x17642e84a1d8cc6 0xb8417881c0943f 0x28763238a1c9443 0xb82511c3410895)) (q (w 0xc8c4f8485f90be 0x289611e828e93e3 0x289e24980ab0815 0xc9c25f837b12ba) (w 0x28ae46684fe9453 0x12442e980d101f9 0x84415a830c945b 0x28c605e8908945f))) (q (q (w 0x10da519c333086d 0x18243164a3587be 0x73e25381ce946f 0x15ea4c3c0ad130d) (w 0x18b42f385e5145e 0x15e42d34a2f8c5e 0x13f251dc3b91473 0x27e251eca2b08c2)) (q (w 0x27e251fc32506ae 0x277a520c325067a 0xf7c2e14a438166 0xdac2494a45847a) (w 0x29261c08492948f 0x2434205800b0156 0x23c613e88f09497 0x287a526c25f053d)))) (q (q (q (w 0x131c1944a1f8a0a 0x8dc18d4a4f8996 0x194c33481ae94a3 0x2072334c1c7035f) (w 0x112a348c9650d22 0xefc2794a53867e 0x295e25884f294ab 0x21b252cc5870c71)) (q (w 0x124424983df06d6 0xa8c13b826890db 0x113c30f4277854a 0xfb405b843c94b7) (w 0x11a4231832894bb 0x288e0638a2294bf 0x1eaa530c42b04fd 0x9fa3d5c427073a))) (q (q (w 0x187a531c3250a8e 0x289c2464a658c06 0x299e0758490944f 0xa40c4829902e5) (w 0x18720b9c44b0a52 0x1442534c5fd057a 0xd8413f4a6b8b2e 0x19243494a6d864a)) (q (w 0x2594038807714df 0x29c61998a5d0762 0x187a539c25d0549 0xa043014a75857a) (w 0x29e6027800c94ef 0x151453dc2c30c45 0x1432780c294fb 0x180a53fc0770c9f))))) (q (q (q (q (w 0x532540c54d0292 0x2702541c2ff0602 0x9540a649c187ca 0x28ca543c16b150b) (w 0x25642e84a8987d2 0x29d62fa8a7492b3 0x175a545c8f90299 0x20444744a8d880a)) (q (w 0xe8c1cc848c951f 0x2a4e26488e89523 0x2a561ff8a9114bd 0x174a51aca350b9d) (w 0x2a4a54bc5f504b6 0xde2549ca5f152a 0x161c4744a6f94de 0x26842e84a958652))) (q (q (w 0x97c4a149a18b9e 0x2a6e00380c89533 0x19ba54ec1930a99 0x22b2337c2170caa) (w 0x5d254fc3250bf6 0x17ba550c5490a82 0x2a8e2df85c504de 0x186a4edc9db0651)) (q (w 0x27741944aa586c2 0xa9c31049dd9022 0x3544cb46218bb2 0x161443e4aa7823e) (w 0x50418d4aa98652 0x2ab617d87fa9557 0x192a557c32509b5 0x146a558c20d0422)))) (q (q (q (w 0x4820aac53502aa 0x9b43ee4535817e 0x2ad607a800c9567 0x1a244b44ab781e6) (w 0x2ae61cb889a92d3 0x111a4dcc0b31371 0x173a55dc403018a 0x2afe1fc8abd8be6)) (q (w 0x11ba560c4111105 0x1eca237c323064e 0x98c1704ac3817e 0x22961cb88a4958b) (w 0x1582360c6890d81 0x10145334ac78356 0x2b26210840c94cf 0x2b2e193858710f9))) (q (q (w 0x22c631c839f1161 0x13d430985a50625 0x2b3e1f48438959b 0x16b2568c3e9086d) (w 0xc8c2394ad38a5a 0x119c25f8a2695ab 0x20245544ad79142 0x2b6611e829e9553)) (q (w 0x2b6e128867b0d15 0x2b7631c87ab0c35 0x140427f846d1011 0x187c2158a7695bf) (w 0x2b8e171814c95c3 0x1874572c4290c05 0x2ba611889c695cf 0x2bae2f385e50af5)))))))) (q (q (q (q (q (q (q (w 0x183a576c0db0905 0xa45034aef902a 0x1ce41798704940f 0x9c2578c49f0942) (w 0x6040e5838f0836 0xb82082c1050206 0x14e42bd41cb837a 0x2743ee42718a6e)) (q (w 0xbbc175814c871f 0x37407086488837 0x2bce159830e8fbb 0x2bd618782730c59) (w 0x2bde0fe82010c85 0x2be606f80e30c8d 0x2bee26a84d10651 0x51257ec38d0b01))) (q (q (w 0xb8257fc1fd0402 0x10842e74b0184f2 0xbe40a64b038852 0xc42583c2f5160b) (w 0x10842044b09840a 0x225e21388969617 0x17b24cfc421133d 0xda400e46c18d82)) (q (w 0x1742586c0930332 0x245212dc25b0bea 0xb94571496792ce 0x2c4606c811e961f) (w 0x124253cc0a314f1 0x53c0f44b139022 0x2986530861a962b 0x2a0613f8a811159)))) (q (q (q (w 0x281e2228a070895 0x124258bc9150f11 0xc1a58cc329084e 0x2c760e98b1b84f2) (w 0x112a58fc29b05c1 0x9ec1324b219592 0x18aa591c5d70b9e 0x10044464b258aee)) (q (w 0x2ca61ff85d6964f 0xffc2e7827b0bad 0x2cac13285d69657 0x6ec42f4b2b87fe) (w 0x2c661c98b18965b 0x1432597c2130621 0x62444a49a39346 0x225613b81750292))) (q (q (w 0x54e0ad815310a1 0xa32598c2090da5 0xd6c2254b338496 0xc5c1644b3586ca) (w 0x2cde30f88f904fa 0x1bc253bc63514ed 0xe8c2b54b39861e 0x2cf61bd84931677)) (q (w 0x188a59fc44f141d 0x108c2494b41966a 0x124a5a1c9730816 0x6944284b458932) (w 0x53c56c4b47833e 0x102a56cc1e505a2 0x5643bf4b498846 0x2d3611f82d09697))))) (q (q (q (q (w 0x1dd2451c14f1145 0x15bc3154b4f8a0e 0x2d4e283877896a3 0x24825aac5070b81) (w 0xefc2d64b578be2 0x2d6e1e185ac96b3 0x4825aec4670ded 0x5640f44b5f80f6)) (q (w 0x2d2e5a5872e96c3 0x13d25b1c2070621 0x2fc21c4b65877e 0x2da6031811e96cf) (w 0x124a5b5c7d50de1 0x1c521bdc37b097e 0x1c3a5b6c74701ae 0xb642e84b6f81ae))) (q (q (w 0xf2c3654b718ad6 0x2dd61df83ae96e7 0x1e345bbc3330765 0x19ae323866a96f3) (w 0x7440e14b7b835a 0x7e42cd817696fb 0x2dfe172814c82ef 0x1f825c0c1b30299)) (q (w 0x1d3a5c1c5d1132a 0x10225c2c7550666 0x76431c4b878846 0x2e2e300848b1713) (w 0x6260c7818903f1 0x2e3624f84a10e35 0x173a5c7c2bb0299 0x142a5c8c4470c2e)))) (q (q (q (w 0xeb25c9c64b0d5a 0xdc41d74b9586e2 0x2e66201888c972f 0x5325cdc18902ed) (w 0x5b41524b9d85de 0x2e861cc889e973f 0x2e3a5d1c2c50299 0x12c43be4ba5857e)) (q (w 0x1bfa5c6cb8d0e1a 0x176c3714ba78b86 0x176c3bc4ba98dce 0x2eb62c881c09757) (w 0x2ebe27e88d309c1 0x1cc25d8cb030c09 0xe840304bb38a0e 0x14021d0c0890122))) (q (q (w 0x17644d74bb5889e 0xc8c19284e0935f 0x20fe5c6883e976f 0xc6a5dccbb711c9) (w 0x113c27e4bbb858e 0xed45da4bbd8932 0x111c49a80c8976b 0x2f0603e800c977f)) (q (w 0x59c5e1c07f03f1 0xf3c46d41678446 0x2f1e1b2895e978b 0x188a5e4c61d0c3e) (w 0x180c214832512be 0xed4280495f9792 0x2f3629685a89797 0x28125e7c5c90a21)))))) (q (q (q (q (q (w 0x3da502c26d0132 0x164c2a74bd180ae 0x63c2da454f8b6a 0x2f5646684fa97a7) (w 0xca25ebc3710909 0x241a34bd987ae 0x15425edc40d13f2 0x154630c819706ca)) (q (w 0x3230cc1a70ab9 0x150c1944bdd86fe 0x2f86283851e97bf 0x188a5f1c15f0a35) (w 0x115c37b4be58582 0xc6a5f4c70117cf 0x2fb61108beb857e 0x172c5f7c0ad04d1))) (q (q (w 0x16542a64bf184f6 0xc9c1ee4bf386c2 0x2fa43794bf5864a 0x2fe61b8879a97ef) (w 0x325fdc27b053d 0xd6c49d4bfd818a 0x2941344bff888a 0x532600c2a3053e)) (q (w 0xed427d4c0382ca 0x11141ad8622980b 0x113c3118bf6980f 0x302e1df87349813) (w 0x1c12606c04d00c1 0x130c32c4c0f81ae 0x304e44f85009823 0x3056345806f0c91)))) (q (q (q (w 0x16ca44bc465112d 0x10fc4cf41d583aa 0x267e2158a768b67 0x25e253bcbe70de5) (w 0x31c5cf49798bee 0x28fe1af8a3e973f 0x2b5a5f3c469180d 0x240674ad788d6)) (q (w 0x2c59640cd819a 0x1e24095871a819f 0x222e4ca888a965b 0x9da4f2c02313c9) (w 0x2407b4c0782da 0x2df40fc40f7800e 0x305e24c849096fb 0x263a60cc5070a35))) (q (q (w 0xccc28e4c1b9142 0x307e356850c983b 0x2e92610c2790541 0x309618d8c2385f2) (w 0x309e134800902e9 0x112a614c3330f25 0x8c1514c2b868e 0x252615e8948985b)) (q (w 0xa8c617c16f1791 0x1e4c29687a69863 0x13fc44d85009867 0xf7427d4c3591aa) (w 0x30de19283270846 0x14f261cc66102bd 0x149c2e8453d9426 0x30ee140861c9427))))) (q (q (q (q (w 0xa8261ec3c30db5 0x1e8a61fc61d04f6 0x1e62620c78f0a5a 0x121a621c78b0a5a) (w 0x2bac3174c4586e2 0x16b2624c62d188f 0x176c3b74c4b8f62 0xdc42b04c4d8ed6)) (q (w 0x5340b2829e989f 0xda61b4803898a3 0x143a629c25f1705 0x293462ac88b02d6) (w 0x3444444c5784be 0x316626a889e9113 0x163a62dc52d16b5 0x29322c7c37f06f6))) (q (q (w 0x2e9262eca99030e 0x10943014c5f85ca 0x1e842ed879c98c3 0x1c64253877a98c7) (w 0x319e2ed873698cb 0x183a634c42b1501 0x16643994c6b8a5a 0xffc2e74c6d8ade)) (q (w 0x31c61ff893498df 0x34e06a80d30c91 0x21c206ac0f10925 0x21c618d82e505c6) (w 0x187a639c37f12e5 0xbbc5424c7592c2 0x29ac2b54c7785c2 0x8ac1188a8494d7)))) (q (q (q (w 0x31e62278be48457 0x97c52680290541 0x5a454282a098f7 0x119c0654c7d8052) (w 0x29e60118a7898ff 0x111c22683591135 0x226e5cf8bfc86b3 0x188a5fec0251859)) (q (w 0x180a616c36106be 0x30e2301c25f04aa 0xdac24b4c818caa 0x321606282a09907) (w 0xa8a60bc3df182d 0x2402543c2a1150e 0x26bc3164c87887e 0x2b9c5f249af8906))) (q (q (w 0x188a644c54915cf 0x1514645c61d15ca 0x11643064c8d858e 0x1872647c57b04e2) (w 0x92c1474c91858e 0x18746488ba29927 0x324614089209747 0x325602a8059111d)) (q (w 0x187a64bc56f0df5 0x22fc37542c98592 0x326e03587c69933 0x1c3264ec257053d) (w 0x47c3e38c9f81ae 0x328e05f86ec9943 0x502652c0d70e25 0x2334616832907a2))))))) (q (q (q (q (q (q (w 0x187431985fb0b6a 0x8cc2a48bbb05fa 0x17c430e4633955a 0x32a62838772994f) (w 0x327a655c3710ee1 0x248c3194c9f81ca 0x248e2ca86ea8c67 0x1cca656c0bf0de5)) (q (w 0x18ca657c727034e 0x364383463385f6 0x32b665686ec9963 0x1b7a659c0690d95) (w 0x5643c84cb580d2 0xd642484cb78e6e 0x202a65cc3ff0726 0x202a65dc35b06ca))) (q (q (w 0x2ffa65ec35706be 0x2ae447a880b0a42 0xe4c4478cbb0652 0xeca55cc3ff0922) (w 0x33061998cbf80f6 0x233a661c0bf0521 0x183c3ef851b0bb2 0x33161248292919f)) (q (w 0x331e0be82730289 0x7a2664c2c1053d 0x176452d4ccb80f6 0xccc1b8878a94b7) (w 0x1d62666c3b1075e 0x8e2367c7230d9e 0x15bc30c4723831e 0x22c0c88238999f)))) (q (q (q (w 0xabc1894191811e 0x334612f85d28473 0x702669c0a5088d 0x22420e0c8bf0ace) (w 0x1a408f4cd58786 0x1a2266cc0e519af 0xf1451c4cdb8952 0x337655886c29473)) (q (w 0x337e10e82230299 0x338625684a90d15 0x33761398cdd0bd5 0x336a671c45d1255) (w 0x1aac2854cdb895a 0x176c2f38b9299cb 0x33a629b868a99cf 0x7940f3801302c5))) (q (q (w 0x33b60e2814c99d7 0x192a677c01702c1 0x1842678c2b10556 0x56428d4cf397ee) (w 0x2a1414f4cf58a5a 0x9844a885d699ef 0x116c22e857a99f3 0x338451b84f099f7)) (q (w 0x2bcc1878ce30c96 0x33fe20883f299fb 0x1872680c0e10c75 0x194c2be4d038a82) (w 0x341605981208afb 0x146a683c56f0ab9 0x10842394d09906a 0x13f42688bc49a17))))) (q (q (q (q (w 0x84c5ad4d0d8a02 0x175c4ca84089a1f 0x34461e084f28813 0x2cc689c14f0525) (w 0x130c09d86589a2b 0x34660a781f89a2f 0x346e2fa82c50c3d 0x34763b183cb14ad)) (q (w 0xb4a68fc0bb0c75 0x12845764d2181ae 0x17be20a85ee9a47 0x3496515846b09f9) (w 0x14fa693c4a109e5 0x34a628d851f069e 0x16d2695c07910a1 0x45c1494d2d961a))) (q (q (w 0x287c3154d2f83d6 0x3746804a1f8c32 0x34c62b785a89a03 0x27ea699cd010c85) (w 0x2d468f49fb998e 0x34d625f88a09a3f 0x18b269bc45d09dd 0x69c1684d39893e)) (q (w 0x34f6153828e9a77 0x80c5754d3f8166 0x350e42188489a83 0x14026a2c8a10fed) (w 0x13544504d479142 0x17126a4c4ff0a02 0x14242f7c5c10bde 0x190c32586570d86)))) (q (q (q (w 0x1d403786469a97 0x353e0cf81e49a9b 0x269a6a8c0ad04c9 0x202427e49a787b2) (w 0x165c28985289aa7 0x127c07289ae9aab 0x356603b87dc9aaf 0x355a6adccdb15fd)) (q (w 0x258a6abc0e501fa 0xf445ec4d5d86e2 0x357e12c894297b3 0x2745594d61829a) (w 0xeb26b1c2d505a2 0x1a2c1bc832f0776 0x9ec4af4d658d26 0x141c2e24d679792))) (q (q (w 0x35ae24c84f09ad3 0x197465383651539 0x15341b2861e953b 0x17e22feca690bfa) (w 0x27cc2c045f984b2 0x29a6283856093e7 0xa7a6b6c6b31a51 0x15f26b7c27904fa)) (q (w 0x35ce1c88d71839a 0x2bfa6bac07b0f8d 0x5946004d779a9a 0x35ee45084fc9af3) (w 0x53c6bec0b30545 0x20226bfc1eb0242 0x1ec0f34d8187aa 0x150411489429b07)))))) (q (q (q (q (q (w 0x176c38d4d858582 0xfa431e4d878e2e 0x362e03585349b13 0x363617081d1060d) (w 0x39e320865101cd 0x190a320c33310c9 0x1dc07346518552 0x2d7c3754d8f80e2)) (q (w 0xf041df86e09b23 0x365621983b09b27 0x187a6cbc4f50242 0x1ac0904d99933e) (w 0x109c1b284709b37 0x1bb26cec61f0c3a 0x216c3784d9f90b6 0x368e2f889a09b43))) (q (q (w 0x2a2a6d2c4310905 0x1d460a4a8b8be2 0x2c441f78411070a 0x13c41a88483090a) (w 0x305606c84a109e6 0x1c4a6d3c0690dc9 0x4726d4c797182a 0x23e26d2c4f11b4a)) (q (w 0x8143d64dab889e 0x247e1b8891e9b5b 0x36be373849f0db1 0x36c638a80d90eed) (w 0x2bfa6d9c63b0d69 0x12ac3454db58d12 0x116c40e4db7895e 0x36ee58a82a29b73)))) (q (q (q (w 0x36926dec2b31b69 0x2cc6dd4da581ca 0x19ac0d84dbb8242 0x13c41dd8db68cd7) (w 0x30026dfcaa70f72 0x77c3e34dc182d6 0x370e072831105aa 0x371638a85910e25)) (q (w 0xc4c0a782a70545 0x15043114dc783d2 0x1d8405f872c9b93 0x373606f86829b97) (w 0x127427983850909 0x374654289429b9f 0x374e003800901f1 0x1d843858c150ed5))) (q (q (w 0x375e07287269bab 0x2bda392c7250f31 0xd4c4b44dd99a3e 0x377610382389bb7) (w 0x34da301c6030c3d 0x27042414d378776 0x56460e49c1890a 0x25d64ba8622983b)) (q (w 0x16026efc03f0c8d 0x11544954de18d6e 0x378e09a83109257 0x37963cd849f0ee9) (w 0x173c2e880ad0fd5 0x1fc63f887088fd7 0x12526f3c5f50c39 0xf8c341449587be))))) (q (q (q (q (w 0xdbc1dd815b1bd3 0x29745f0843706ea 0xccc22b8cc113ae 0x37b609587089bd7) (w 0x1c224adc1a712b5 0x128448c4def8942 0x38c1bb84869be3 0x1d146f8870686ef)) (q (w 0x37ce0ac8c189be3 0x26ca6fac0d7023d 0x336436f49b386e2 0x4ac6504df78e8a) (w 0x1cfc6fcc70d00f6 0x37f62a28aac9bf7 0x37fe095812f0d99 0x1c64700c0d71081))) (q (q (w 0x69c3ca4e038e96 0x22443704e058e8e 0x2242703c6df0dce 0x52c11d4e09987a) (w 0x2cc43a3423b8292 0x382e06b898c9663 0x1c9a706c12b1235 0x12c452a4c0f981e)) (q (w 0x1b4c06b86cc9c1f 0x384e5b682091c23 0x1d8c3bf8c3d13ad 0x37dc3ba4e158f06) (w 0x385e09886f09bef 0x386637a8d750ddd 0x1ba270dc0691b75 0x1ec6fa4e1d8256)))) (q (q (q (w 0x388637486ef1c3f 0x2c42711c3330f19 0x389e37a8e2580f6 0x38a63bd80e50e95) (w 0x38ae0fd807b1b75 0x1c62716c2e90ddd 0x4947154e2f8962 0x1e8425887149c57)) (q (w 0x38be71787a69c63 0x47a719ccb3023d 0x383c37e4e3580f6 0x35c3774e378dd2) (w 0x4dc5dd4e398dd2 0x1ec6824e3b8462 0x38fe0c682a31c7b 0x2b9a720c1370635))) (q (q (w 0x5240c38193149a 0x389438d4e43857e 0x391e71286e89c8b 0x13cc724c3bf0df9) (w 0x393609786ca9c97 0x1bf23fac2bf0fe9 0x35bc6004e4f93d6 0x1db4626862c9ca3)) (q (w 0x254c0a64e538ede 0xa840b880ca9cab 0x1c1a72bc943053e 0x164417c87131a76) (w 0x396e09b8a509cb3 0x1974581854b08e1 0x149c72a4e5d994e 0xb045268a9905ca))))))))) (q (q (q (q (q (q (q (q (w 0x24042b3884a9cab 0x2c46480a3158a 0x31ec150816b0196 0x1b02425c25f149a) (w 0x238c62946c1883a 0x234272fc5931532 0x10140654e618046 0x253c15085d702d2)) (q (w 0xb44464e63857e 0x472732c2a3089a 0x1232733c49701a2 0x174c2b287e10856) (w 0x15942464e699706 0x11d45278b030acb 0x111c44680f7067e 0x39a414b8cb9089a))) (q (q (w 0x202a19fc3ff0b2e 0x174c29287e10852 0x24325c1c3ff1706 0x1f863f083270856) (w 0xcfe16084e5067d 0x39a60d3823d05a1 0xffc39e87671cc6 0xc14083810d0922)) (q (w 0x164c2c8831b0a1e 0xafc0a381490466 0x3145ee8e668467 0x165c73280b3018e) (w 0x2242731c2bf07fe 0x2172733c3cb0412 0x1df2720c2311c82 0x1ba2735c74d01ca)))) (q (q (q (w 0x1b4a736c6ef1c1a 0x47403486d901ca 0x31544a74e6f8242 0x20fc7254c558292) (w 0x2a644258e6305ce 0x2e942c884e50b2e 0x380c3cc4e6385ca 0x39c61df8e309c07)) (q (w 0x39ce3d089050f39 0x39d66c387bb0e21 0x39de3a681a70f35 0x232413b802d1129) (w 0x39e6223844b005b 0x37426e0c1491b81 0x2b9a6e8c2c105ca 0x148e16082e30a46))) (q (q (w 0x1e7a2a8c5510a51 0xd945324e7b9ce6 0x954573854d064a 0x1eea532c2c11286) (w 0x1b943df86e11752 0xafc0a48c889cfb 0x238c2fc882e9913 0x19742d985ce9cff)) (q (w 0x17c45e44e818be2 0x3a1622085509d07 0x27ac313c6270b4d 0x3a1e1df852d0f76) (w 0x1b02744c1ff0289 0x13c43dd83c5078e 0x3742360c52d09ea 0x1a43e94e8b9912))))) (q (q (q (q (w 0x3a363a387950dc2 0xd1601584410689 0x287e69d823d143d 0x3a3e38380d90e7d) (w 0x3804748cb070dd1 0x3362749c6ef0df6 0x1a46bf4e95825e 0x399c3654d7f825e)) (q (w 0x399e38186fd0df6 0x165c7338e411d25 0x4bc27a4e938b26 0x14ac2d64e978796) (w 0x82474b844f17ca 0x1b2c2c886fd0796 0x3a664af8c009d2f 0x250c11e8d211d21))) (q (q (w 0x250a748c6ef1c82 0x3a4474b4e9b84f2 0x21aa748ce9303b6 0x164437e486b8a5a) (w 0x1b2c37c886b1d2f 0x21ae7488e930e02 0x1ba469087cf1c19 0xbe472089d09c1b)) (q (w 0x21ac3778e0d1c83 0x8c46af830490d7 0x30026afc31b11c2 0x3962613c943184e) (w 0x76c4a18d61047a 0x39664358e671d26 0xf0472c8d970465 0x4bc0348e950dea)))) (q (q (q (w 0x21ac3778e670d96 0x1b2a119c0ff1c82 0x341c37e8d7f1cb6 0x383411986ff0a0e) (w 0x1c0c37d86f9034e 0x8ce749886b0dde 0x1b84435c56f1799 0x1b7a6bfc6e70dbe)) (q (w 0x35826cbc6d31a76 0x34ec3cc4e0d83b6 0x318c5aa4e418e96 0x2d4272cc79d0f2a) (w 0x1e3c3c58e5b8bb6 0x8ca733c78d0f26 0xcfc37a4e919846 0x1bfc27889af17ee))) (q (q (w 0x8f442086fb10c6 0x1ba42588d2101ae 0x1c0c3808e911c3a 0x139411982c10dde) (w 0x387471a423385fa 0x1bbc11986e901ae 0x246c3d9870c8467 0x21b6283886c867f)) (q (w 0x18a2748c2e70465 0x1ba425884f114b6 0x164c37e856f1d22 0xb0438185970df6) (w 0x143c643881294b7 0x398c17282a11096 0xb0412f8a4d1532 0x3a2c1738e36990f)))))) (q (q (q (q (q (w 0x1c0c3808a5b190e 0x387252dc23303b6 0x296e1198a5b05ce 0xb8c1728c550299) (w 0x1bfa71bc25f190f 0x165c6434e9390c6 0x398c71b4c8784be 0x3a4437484b11d26)) (q (w 0x1c0c303823303b6 0x141c37d4a5b94b6 0x296c7488e1c9c6f 0xb8c293888a94b7) (w 0x285a731c25f149a 0xf2c7184a178962 0x39f627884f51cfa 0x1da43858d1d0edd))) (q (q (w 0x139473e84570dae 0x8240f34d1d8c0e 0x8cc1748a5a9cfb 0x296e44387768467) (w 0x2b9a748c1871801 0x176c3dd4e959876 0x23c1b180389d3b 0x6641b443638112)) (q (w 0x1b3e0ed86ce86d3 0x323261fc2bd187d 0x15246c24c8d8292 0x32263198c889b0b) (w 0x30da610c27d1841 0xb045734c378842 0x315e0a48c5695cf 0x29b22fbc5f712f9)))) (q (q (q (w 0x4ac60a497d86be 0xc6c171899094db 0x26461728ba505ca 0x148e646852319ed) (w 0x30563cf8e590f19 0x102c21183271491 0x390c0a64a49908a 0x9c5904cf785c6)) (q (w 0x8ec74849e593ca 0x2c862ee88068477 0x5325f5c23117d5 0x532721c2fb0fea) (w 0x2fbc7324e5997d6 0x3a7e4988bef8542 0x3a8617482fb05ee 0x34ec16980db0e25))) (q (q (w 0x3a962b787809d47 0x16d250fc56f143d 0x1ea470d4ea78a56 0x3aae0ed8ea98db6) (w 0x482756c2330ded 0x94405986791a9a 0xfb411e826d0542 0xa9c14185bf0b82)) (q (w 0x3ac62ed87029d5f 0x1bf437d8b510e05 0x165c37c4eb39d62 0x3acc75886fd0f76) (w 0x1bba759c7010dfe 0x34406b823d05c2 0x79c71985c3033a 0x1a410481210862))))) (q (q (q (q (w 0x1c0c37e86cb0bb6 0x3acc37986e90dfe 0x164c37c4eb38e02 0x3abc2c886fb0a0e) (w 0x18443748e3301ae 0x3abe37f8eb31d62 0x2a9c34584b510c5 0x1b2c034845908a6)) (q (w 0x3abc37486ff0e06 0x4f43808aa78de6 0x3abe0928ead0276 0x47c12f80d70e81) (w 0x3ac609080b30542 0x1bbc12f83170541 0x32cc0904eb58166 0x1ba471980d71d6a))) (q (q (w 0x3abc756813b027a 0x38ca659c2e9024a 0x4f46598e339c72 0x32ce0928ead0276) (w 0x1244246826117a1 0x1b470a4e398bae 0x385636d85910b2e 0x2992602c4991809)) (q (w 0x76c7458e951c7e 0x38cc65982c1024a 0x3ab409e813b024a 0xb04172852294cb) (w 0x4947198a651966 0xba4756813d0276 0x4f409d81251c66 0x212c72a45239d5a)))) (q (q (q (w 0x494719484b8582 0x148c425813d0276 0x148e0ed8cb31d5a 0x1b7a425c0d70dd1) (w 0xf7461a4a658412 0x8ec4e94cb391aa 0x2ef4482423b8636 0x129c3834bbd90c6)) (q (w 0xd9461a4e338e7e 0x30ca71fc5010b6a 0x1ba272ac613120a 0x218a745c863094e) (w 0x1e1c3c28789107e 0x3abe0938b109d2b 0x1b8c3bc871700d2 0x1c0c1538bbc9d6b))) (q (q (w 0x3aca75bc31b177b 0x2c3a759c2e7123a 0x3ace2918eb317d6 0x3ae627f87c3144d) (w 0x3aac09382e70e1d 0x8ea755c2330db6 0x2ef42918eb303b6 0x8ee2918ead0e02)) (q (w 0x53413582710df9 0x113c239860d081e 0x18ac24c84fd11ca 0x1c0c0e985db10c6) (w 0x8ec5f58ead1d6e 0x8ee37f87010a46 0x2c1c138c91d154d 0x8ec11b85230fea))))))) (q (q (q (q (q (q (w 0x9c43804aa78e02 0xbe40ec8e3f07b2 0x2a9c45d831b1262 0x8ec29182330dee) (w 0x9c60e98cf68477 0x52413c85971285 0x26c474c4aa7860a 0x1e0455382f515ce)) (q (w 0x9c43a08ad9034e 0x74c0fd823303b6 0x148c11d82c10636 0x5240c98ae69363) (w 0x2ef65838304954f 0x240c1d280830115 0x395c0058c1b178a 0x187c235861d06d2))) (q (q (w 0x35bc4a181710582 0x274c5de82790502 0x9c40e981db1362 0x148c160831b154e) (w 0x361430e408b8476 0x26c616082790502 0x26c45738541184d 0xc6c1388aa70116)) (q (w 0x148c0ed823b0582 0x2b3c19987728117 0xed44eb423b8876 0xbdc748831a8a83) (w 0x2ab4045852305d2 0x22e04588310116 0x20125dece090f01 0x22442af8ceb070a)))) (q (q (q (w 0x14dc2f2856f034e 0x184461985390a5a 0xed444848058c26 0x201422785010e06) (w 0x15bc45a8cce900b 0x79440287a70f22 0x2e4a402c6fb034e 0x15bc66787e50fc6)) (q (w 0x1b2c62d86f8916b 0x33ae1e189d69727 0x33de37287911b4e 0x369e5c98d858eda) (w 0x26e62ea89b90549 0x1d0262ece6318b9 0x1d12704c7811a76 0x1e6a72bc74d110e))) (q (q (w 0x126472b8d3b1892 0x5e4659834911ca 0x38242918beb1c82 0x31740c3894f047a) (w 0x8cc0ed808b062a 0x1d1c69d87949c83 0x61c4a7823d1c82 0x76c045831518ba)) (q (w 0x35bc50989429c83 0x74c0a682590502 0x395e0ed808b062a 0x9641408a131add) (w 0x3a46706814d1cc7 0x1d0a720ce411cad 0x1d2c3a386d318b6 0x239424c8c489caf))))) (q (q (q (q (w 0x32cc6c28c498692 0x148c5f581790b2e 0x1b9c6198b5a9b0b 0x2fac1198e151b0a) (w 0x7ec72085970a46 0x10ec5da89d69b0b 0x1b843c6806d0666 0xa8c0598d850ed2)) (q (w 0x8cc5f581871c2a 0x39042cb83150a46 0x74c72085971ac2 0x2ed604581db062a) (w 0x2ed418d8c5f0ddd 0x29dc3f44d858a46 0x2016402877f0f0e 0x201428a88b50df5))) (q (q (w 0x16dc11982831c06 0xbe438181c5054e 0x317c6c282bf171e 0x148c5da831b0116) (w 0x38145b682d4900b 0x2e3c17c8805116b 0xc6c62f8d85057e 0xe3a402c523176a)) (q (w 0x34ec0d382d50fc6 0x390637d8e158ade 0xafc0a682f91c05 0x39043814e0398be) (w 0xa0c10181ff1c06 0x148c18d88bb0b6e 0x361440286fd0116 0x1ebc3094805976a)))) (q (q (q (w 0x221400e4d8594ee 0xed4625401d8a02 0x2422442cd85003a 0x1a442bd86c50486) (w 0x15e4298852f00f2 0x103c2d689d7075a 0xccc1da8bc50b56 0x1e9c38c8791003a)) (q (w 0x369c44287870eda 0x2e3c17c81d70dde 0x317c15f82a70466 0x154c2918bb50636) (w 0x32ca03cc8050b2e 0x12d434448859892 0x1c443f1862f028a 0x12d629685370b42))) (q (q (w 0x169c22c85e70af5 0x103c25a86130c1e 0x75c00e83b5178a 0xa9c45d893105f2) (w 0x2214379831b057e 0x1c0c18d82a71b0a 0x1f8e03d83b0896b 0x75c199801d076a)) (q (w 0x1db40a687910dca 0x80c0ff84b50f0e 0x22ec11980790412 0x148c5da831b057e) (w 0x1e637e88050b2e 0x148c3fa8e5f0ddd 0x12d60ed808b00f2 0x143c58188f509f9)))))) (q (q (q (q (q (w 0x74c748808a900b 0x148c3fa85230636 0x53c4dc488580f2 0x69c11e85d903ca) (w 0x1e0453b8e0919e6 0x23324dcc7870ec6 0x2e3c0ec8e3f100a 0x148c3fa808b0b22)) (q (w 0xc56442831500f2 0x60c2f3838f05a9 0x33cc0d381c50c26 0x53453b8e091372) (w 0xc543c387890f02 0x16dc11982830a1e 0x76c29187f51cbe 0x12d404580790b22))) (q (q (w 0x164c44282bb054e 0x76c2ce407980f2 0xe3e7168078862b 0x12d669d8ea30ee9) (w 0x2fd44c285cb101d 0x13fc27e88e503aa 0x2fac1c784b50982 0x253c11e8e0905fa)) (q (w 0xba4045831b030e 0x8cc2918079057e 0x75603c82f7105e 0x1e0c3d78c3d0b59) (w 0x12d65c986fc871f 0x201638880db0ee5 0x113c0f185410a01 0x2014199843b0a3e)))) (q (q (q (w 0x14141698ad911d6 0x239426088c51342 0xe3c72b8cb3064a 0x253c151823d0166) (w 0xc6c17e81fb030e 0x148c11982bf17d6 0x22c0ea859705d2 0x130427f408b80f2)) (q (w 0xbdc045882e83ab 0x1e417b8e4300f2 0x88437540798a46 0x7e45fe80ca8117) (w 0xa7c151825d05b2 0x52437581651802 0x78e15f80790116 0x39ca1c7c59b0dd5))) (q (q (w 0x1dfa291c6ff1caa 0x1e243c287831d3a 0x1cf422b87408a83 0x184c72a8c408e7b) (w 0x23ae2ed86fe910b 0x1c0a4dcc60f0e06 0x126453bc6ff10c6 0x26e629689b8971f)) (q (w 0x1c0c5c9c92d0ded 0x4945fb86fd1cea 0x38bc52a4bb5960e 0x1e1c5838c418f3e) (w 0x1bac2cd8125176a 0x252a5dac1e300f2 0x1bfc48d85070866 0x382c3744c498dd2))))) (q (q (q (q (w 0x369e3778c4b8d96 0x4ec09e8e03961e 0x78e09281e3176a 0x78c5dac0791245) (w 0x18ac2538d8683c7 0x2eae3158bab0c5e 0x15062a08dff1a39 0x15043c38dff1881)) (q (w 0x3ee07d8bf7044e 0x1e9c3cc8e2f110d 0x166473d88850f0e 0xc6c153859b17ee) (w 0x8844e880fb81f6 0x1bac07d8c250436 0x380a07dc1e300f2 0x1bac1108227123a))) (q (q (w 0x1bac1108b0700f2 0x2e3c27e454180f2 0x1c04291844f110b 0x150418d82a701f6) (w 0x1e4375859b03c6 0x222a07dc0791246 0x1bac45f81e385c6 0x206c375454184be)) (q (w 0x9640f8829e971f 0x1e407d86eb171e 0x1efc09b8710984b 0x1b923dfc4f5125a) (w 0x13c426f8e2f026e 0x276460288869a3b 0x1bec381844f180b 0x1c1a6c3c7e90a5a)))) (q (q (q (w 0x380e3a68741125a 0x1e225c9cb930dd1 0x4945c94e098d82 0x1bdc26f86ca9727) (w 0x4947048b93026e 0x1efc3bf44df97ee 0x1e1a3dfc1250f26 0x1bf43df84df1a3a)) (q (w 0x137e09285b717ee 0x276408f80871799 0x1ba437d80d70ade 0x1c0429686ef0d96) (w 0x4f437c86fd0e06 0x1bac2cc84df0276 0x3ec09280790a82 0x1e2422b876e89bf))) (q (q (w 0x1bac2cd84de8f7f 0x309418d44df80f2 0x24b43884b9389be 0x2e4c15387e91b0a) (w 0x38bc2784b9397ee 0x2e4e5fb8b930f0e 0xc6c110821b13a1 0x13c466d87c493a3)) (q (w 0x36142f385390a6e 0xaec15f8cf30c26 0x1f165fb89d1054e 0x2e4c3e28b650f0d) (w 0x2fdc26f80790dd6 0x1e2436087928f8b 0x3ec2db87c50f4e 0x36123e2c6fd17ee)))))))) (q (q (q (q (q (q (q (w 0x7ec18d8787054e 0x1e043d7856f0b52 0x274661189d09727 0x1e43758b931c3a) (w 0x1bac26f85990e06 0x1f1637e87c500f2 0x13f44728d0b1459 0x18ac24c8c650bb2)) (q (w 0x1d2c3cc856f0c5e 0x30966c386f89727 0x89c10d86990609 0x150437584df0636) (w 0x2e4a34cc0fb00f2 0x1bac26f8599184a 0x1f1407d80790a82 0x1e4a07dc699054e))) (q (q (w 0x166407d87a71b0e 0xa9c3e280790dd6 0x137c4e886fd0d32 0x1bac2cd80790dd6) (w 0x31544a140fb80f2 0x143c12f8c530b2a 0x2ed407d44df8b22 0x1e24435878081f7)) (q (w 0x15063c1877f0f0e 0x16a42b78cb51b75 0x1f1670d86e48d33 0x35fa435ce1b0db9) (w 0x4f43e2886b1c36 0x150609282330a82 0x1e023e2c98b053d 0x1e143c187891cb6)))) (q (q (q (w 0x2ea45a886de90d7 0x274610486e71317 0x8f40348d050541 0x4f44e88c150dc2) (w 0x1504092823310d6 0x4f410486e493a3 0x15044e887870f3e 0x1ebc30745418466)) (q (w 0x33524e8c7890bb6 0x7ec25a4b938412 0x12d671588710e02 0x10342c78c7d0019) (w 0x34416c825d186e 0x47c15182a11cca 0x1ec28881210166 0xc6c09286f7027a))) (q (q (w 0x3ec2ce84b505ca 0x27443c344b58466 0x12d22c7c7850f06 0x78a25ac6eb18be) (w 0x462438c25f0a1e 0x344375812500f6 0x3418d80b31252 0x31ec62e8c850542)) (q (w 0x97c43882e5174a 0x2f0208cc0fb096a 0xb640b281f902ce 0xb8c628825d150a) (w 0xb9418c82e70282 0x206408c44b58232 0x221c5a28baa90e3 0x20402986fb0ade))))) (q (q (q (q (w 0x300c15181f9018e 0x20662882db05b2 0x171208dc0d90235 0x1df44e8c97307be) (w 0x7e403580530236 0xb6405980c71312 0x59414f82a3047a 0x1c6c373814d0a0e)) (q (w 0x2043d2879b0f26 0xa7c11e8c148103 0x206040814d02ca 0x14c08d89d10ef5) (w 0x31c4c481f900d6 0xa8c11e82d90166 0x1c642838165053e 0x1e4458787990dca))) (q (q (w 0x21c417180810f46 0x49425a813d0276 0x20608c82e501f6 0x46404088190635) (w 0x46e19589c88103 0x78a040cc5f0101 0x1664287808104be 0x150437540818232)) (q (w 0x61c61341198636 0x52474d41e39802 0x1a0408cc11903c6 0x278c28e44b58102) (w 0x9a40a7829b015a 0x1c4a134c2791802 0x1d140a6891b05f2 0x1a061d489d88a83)))) (q (q (q (w 0x150448d82f50e25 0x147409086810e8a 0xa7c059814f02ca 0x150629682690542) (w 0xa7c209814f1a11 0x141c11e82450b7e 0x218c31585750aee 0x318c3ca8c150e8e)) (q (w 0x150673385410f3a 0x30cc28382690f89 0x1e943d0879b0f26 0x14c429788068aeb) (w 0x68c728814f0a36 0x15742f185e11422 0x15bc283862b0c5e 0x1e7c3c8874b0f32))) (q (q (w 0x4942ba85410f46 0x3ec04081190636 0x23ac3074119896a 0x46415389b8896b) (w 0x46638086f90dfa 0x18bc2ec8c6f1c65 0x4dc59845418c56 0x7fc18d8e150a82)) (q (w 0x15bc5e687e503f6 0x4f434c45418b6e 0x15d61198781024a 0x74c44f84d50609) (w 0xed42ba850109fe 0x8cc3c081fb0b5a 0x4f453285748d03 0x38322bac2330f02)))))) (q (q (q (q (q (w 0xc6c0e986810292 0xa0c38185410aea 0x8522a0c52d0a1e 0x51433886890792) (w 0x113c3f481810ca6 0xc1441f81c5180a 0x107429689d90716 0x15bc31585e7110e)) (q (w 0x1bdc1e58dae8793 0xc241e481370276 0xf26443852d13b2 0x175441f85b31809) (w 0xf2412c82f50542 0x221c31585d918de 0x15bc5e681fb0636 0x1c0c37d852d01f6))) (q (q (w 0x20428780fb0a82 0x2b621e4c6f90232 0xf2437e4541834e 0x15d604086ee8793) (w 0x1dc436d80870f8d 0x179e092813716e6 0x30142f3883f0c5d 0x179e22789d90ade)) (q (w 0x14044438b05107d 0x183c2ec8c6f0bce 0x276422783b50b52 0x3ec2b785750fd2) (w 0xaec15381190a1e 0x1bec29683c9057e 0x1c0437e86f90e06 0x1bac5988e1a8233)))) (q (q (q (w 0x3ab437543c98da6 0x9a442e89428aeb 0x3ec37c852d0b32 0x1402134c0810232) (w 0x16644a145e787ba 0x74c0c3830504f2 0x20408c831b1ca2 0x2db44c686e08d03)) (q (w 0x12c43c18699827a 0x1e7438a812510c6 0x20434082690f3b 0x238445e830484d3) (w 0x47a340c5991abe 0x1f1603d8dbb1c26 0x2066387807b1d61 0x49411987c5027a))) (q (q (w 0x9a42cc86eb0d02 0x9a638181190102 0x14b441e8cd70db9 0x163c09e88eb0c1e) (w 0x1baa340c1250466 0x46434088718b32 0x1e741348081054e 0x35042d346818102)) (q (w 0x1e76296860f0b5a 0x113c11988850b1d 0x9a434082a70a46 0x218a291c11910e2) (w 0x382c373458f8932 0x2216092813d0d03 0x224a291c5230e05 0x47c05983ff01a2))))) (q (q (q (q (w 0x1bdc03d81211942 0xca2449c6ef024a 0x1e741a4893b07f2 0x113c28088d3076a) (w 0x24ea3cec6f90fd2 0x32f428048bd87f2 0x24ea475c4651772 0x26261ff895d113e)) (q (w 0xa9c449879d0ded 0x1bac11980fb04d2 0x20408c85230b32 0x1a6609286989127) (w 0x36c4d7823d0d89 0x23ac4c48777094e 0x1d1c38a87830d32 0x1bac11980fb1126))) (q (q (w 0x20408c85230b32 0x113c45e8bae8d8b 0x221447589890fd2 0x1e4c3a6871b0f12) (w 0x1bac11986c50f42 0x9a415385230b32 0x9a608c808101f6 0x2c1c291c1491af1)) (q (w 0x18aa362c2330dd6 0x1b1437b457b8af6 0xa9c25a46c58276 0x12d637c86c50a5a) (w 0xbe417a881703c5 0x20413484b50636 0xaec58282688103 0x1c0c37e8081057e)))) (q (q (q (w 0x4dc75487828103 0x12d611981250276 0x1b160a682311879 0x1b142808c5909fd) (w 0x8cc29685ad076a 0x1be418d81fb05ea 0x12d447086fd0dd6 0x1e7437544b58dd6)) (q (w 0x4ec07d8599054e 0x9a425a86f70dfa 0x1664375823301f6 0x1c0438181190102) (w 0x4662cb886a8103 0xa8c134c16b161d 0x2040928b5f0166 0x2042cd83170dd6))) (q (q (w 0x262c66a86fa896b 0x1b1603d811f1c26 0x1b143a686810e35 0x46409e85970d03) (w 0x49404086eb0466 0xafc6e04119896a 0x2042cd81188d8b 0x2db466b86e08233)) (q (w 0x1bac1198783027a 0x12d408c859b024a 0x287c3c041198102 0x1f1437544b58e82) (w 0x165c09284b5027a 0x123225ac6eb0466 0x38043c0479d87fe 0x12d23e2c70f0e82))))))) (q (q (q (q (q (q (w 0x12d60408119190e 0x12d440bc8b50e8d 0x4642cb8c870dd6 0x8243d644b58102) (w 0x39dc3c4813d0dce 0x165c25a88858f42 0x46464386eb0466 0x33543a244b58102)) (q (w 0x1bac3698b310b2e 0x173c292844c9127 0xffc5c187e1052e 0x165c03d8ca10fc3) (w 0x4943e2813d1126 0x1bac11984b50b2e 0x3ec0408119190e 0x321c3758597102e))) (q (q (w 0x8cc44280810232 0x46464385970dd6 0x466040859b0102 0x12d60a682311d55) (w 0xcf422088d30bcd 0x5ac0c98a870a52 0x179e18d81d313a6 0x179a25ac4b51cb2)) (q (w 0xb8c18d878315d2 0x144c3758233096a 0x3ec040859705c6 0x12d608c831b03a6) (w 0x39440a78ccb0dd5 0x46418d81fb096a 0x14043f383dc896b 0x2d7c22780b311a6)))) (q (q (q (w 0x12d22f3c7831cf6 0x1a042f3481798be 0x227c46545e7923a 0x3a4a340c3cf178a) (w 0xa6474284fd0932 0x21240eb801d0d02 0x144c15f82bb138e 0x224e06b82d4910b)) (q (w 0x22143a6871b1cee 0x464040886b0bce 0x8cc07d84b5054e 0x2042cb88170dd6) (w 0x74c7318304896b 0x335436945e78636 0x1ec7468ca10e8a 0x21ae6508b30902f))) (q (q (w 0x205e03d891d102e 0x1e6c37389b30ef9 0x1f8240bc8170f42 0x327c09147e18b2e) (w 0x31c1b180630dde 0x75c00e86810166 0xafc15d89c71092 0x205c37582330f8a)) (q (w 0x321c37585e70fc2 0x20407d84b50b2e 0x76040859b0232 0x4ec37b411985ce) (w 0xaee3758233003a 0x46404086c5160d 0x24443024119803a 0x110629484410886))))) (q (q (q (q (w 0x17c08780d10245 0x118444f80b109aa 0x110429285cd088a 0x1c0c37e80b3177a) (w 0x984063800d00f6 0x5ac4a781930546 0xc6c4e982f503f6 0xca202fc6eb0b2e)) (q (w 0x308c02f40b1942a 0x1bac04080fb0466 0x17c5f58b0680bf 0x166c00e82bb0232) (w 0x277a00ec7010102 0x2914732405f889e 0x1ec09080b30542 0x1bac09286ff0bb6))) (q (q (w 0x206381831701f6 0x309a087c01d1322 0x46642e894304f2 0x113c5af80b31cf1) (w 0x1e5a15dc6eb120a 0x110638b87491c02 0x247408c82a70575 0x13fa08cc6eb0882)) (q (w 0x110408c83d90b1e 0x3ab400e85910dd6 0x43c375808101f6 0x1fd4583410f8e06) (w 0x1c04040810f003a 0x43e25388628103 0x20600e85930101 0x8f406d8b290ee1)))) (q (q (q (w 0x1e040d38d3b05aa 0x8cc28787410e1e 0x1a458841198dd6 0xaee39f87070da6) (w 0xaec220c07b1941 0x1812221c13d024a 0xffc71c84b591ea 0x143c08c84430b1f)) (q (w 0x137c37580fb0b22 0x1dc2221c081003a 0x47c66c80d11972 0x1b6c03481210166) (w 0x110c09d81370e82 0x20426f86eb0466 0x110e092801d01f6 0xaec65081171081))) (q (q (w 0x179e48e8df71cde 0xc6c2a781d91091 0x23ac2f3823707b2 0x1fd42c786eb0232) (w 0x137c2c8850f0886 0x2c1c07d8081003a 0x164c00e84430fea 0x7600e8595003a)) (q (w 0x148a040cbc10281 0x4945af40fb857e 0x110e05986eb0233 0xb5a26fc2e90039) (w 0x384c16a45e7834e 0x3a7a2a0c541034e 0x1e417d81251c7a 0x1a0617b84df0dd6)))))) (q (q (q (q (q (w 0x78c18d4749803a 0xbec17b87491262 0x38e20f1c4df003a 0x1bba3a4c3ff0982) (w 0x37da3f0c07b1942 0x1d2437583c90a82 0x8cc28787c5027a 0xf263758079024a)) (q (w 0x1d222a0c1251031 0x11041ff84c10aca 0xf242a084418dde 0x8cc09282fd062e) (w 0x78c26f86eb00f2 0x110437b43c9803a 0x78c2ce823305fa 0x137c3758079003a))) (q (q (w 0x24741188d608883 0xc6c47082fd0882 0x20c40f1801d0792 0x148c3fd41e3803a) (w 0x137c0f1801d05f6 0x1bec62486f28793 0x1fa437c44418dde 0x2fdc2a0c6fd0e02)) (q (w 0x1be422085408acb 0x159409d86fd0e02 0x49426f83c9054e 0x1e0a1e4c1e30b32) (w 0x11063cf876908ae 0x1eec19985d91469 0x150628787010df2 0x1db43b286c10ec5)))) (q (q (q (w 0x16dc09286250a82 0x1cf43a545418dfa 0x15065fb85408acb 0x150409d813d1b4d) (w 0x7409283c90b32 0x5321e4c1e309be 0x1db617d854197da 0x741e482f703c6)) (q (w 0xbec17b85408793 0x1f1607d8aac8a83 0x1fee00e81e309be 0x205e0928b650ded) (w 0x4dc3e683ff1c71 0x13c427a84991b26 0x4943fd88170f06 0xf242cc850f09be))) (q (q (w 0x740f1854103c6 0x2cc50785188f9b 0x1bfc37d891b0a0e 0x20e240bc44f0dd2) (w 0x366a40cc32b029e 0xcac22588318166 0x141c09b85190d96 0x14b437f86fb102e)) (q (w 0x1bbc37c8125089e 0x78c1e485990f9a 0x228c28f481789be 0x112c1ef832b0b8a) (w 0x205c380485d888e 0x155c0338be2902f 0x183c4fa8d63042a 0x1a242ec86630ce6))))) (q (q (q (q (w 0x15b42b885730c72 0xefc49284990b5a 0x117437786fb1c96 0x76c184828308b6) (w 0x742db81250b32 0x532033c6f70a5a 0x32ec1ae881b0336 0xa5c14d834705f6)) (q (w 0x2ca4638880b088e 0x1b9210ac5f907fe 0xebc09b855780d6 0xefc1b88d270e32) (w 0x19c3cc87870ef6 0x1be410a8599024a 0x166428784df102e 0x113c00e81e30792))) (q (q (w 0x78c37e85410f9a 0x327c1694067803a 0x1eec2ec85d1047a 0x26cc3b942158dde) (w 0x1dea339c78b0dba 0x1f363cc86e51366 0x1fec3a48673042a 0xf242cc850f09be)) (q (w 0x4f409d801d03c6 0x137c377421580ce 0x20e405687d08ff7 0x112c61b832b081a) (w 0x1f4619f80b3088e 0x2fd42d3856d10f9 0x1f4426084fb076a 0x4ec092852d0ff6)))) (q (q (q (w 0x8542278067027a 0x1b723e8c01d0792 0x21723fdc83d131a 0x141c06b811d0166) (w 0x1e8c3cc874b0e32 0x166426f87fb0fa2 0x4ec09281e30792 0x8542278067027a)) (q (w 0x53c18b82a28f47 0x2cc225832b1072 0x113c09286ef067e 0x1e8c3a486730f9a) (w 0x137c09d813d042a 0x78c1e485990a1e 0x78c2a08067003a 0x4ec34c4215803a))) (q (q (w 0x8543e285f90eda 0x78c2cc850f00ce 0xa82033c4df003a 0x3a8473f82bf1cd2) (w 0x1e043a081251c7a 0x19c00e80790b22 0x1ff426f86eb0466 0xaea0f1c067003a)) (q (w 0x1ec09d81251942 0x4ec3408749027a 0x7403c85910a1e 0x78c26f86eb00ce) (w 0x1654033801d0ffa 0x1b14417406780ce 0x137c00e82f700ce 0x85673e86d883c7)))))))))) (q (q (q (q (q (w 0x149402b88ff0899 0x13043a48491091a 0x8543bb42bb87fe 0x1ec09281a71aea) (w 0x1bbc15d86fb027a 0x137c375807903c6 0x7403385970276 0x2fac55642158aea)) (q (w 0x69c43581e6857f 0xaec48e86fb00f6 0xba437580790dde 0x78c2ba80670b2e) (w 0x85417e82bf003a 0x164c033859b003a 0x974642406780ce 0x252a0f1c00d00f3))) (q (q (w 0x31440f42158656 0x62e0c581748577 0xafe37e8b630de1 0x24a42878c911115) (w 0x22dc46843c984be 0x31445c44df84be 0x2d9437e454184ba 0x1a060338e170ce7)) (q (w 0x13a41888af31561 0x1bc451c8a2f0d16 0x117438186fd0f62 0x13a6033868108b6) (w 0x336c340caff0621 0x2b413b469989e2 0x18d42494749854a 0x143c02c89210812)))) (q (q (q (w 0x2e023b6c92905c2 0x1bc23d1c2e105da 0x62452647b180ce 0xbc4027814d02ca) (w 0x97c0dd82e105da 0x2c12f876c8f8b 0x1bd453686fe8edb 0x29b43c747cd8dd2)) (q (w 0x79a3e8c7110ee6 0x37aa3fdc2e1033a 0x1ecc3b947fd80f6 0x35ac249480b8e86) (w 0x207e2db8894902f 0x385c3d88b630dd5 0x1554506486b80ce 0x121c24184e70b4e))) (q (q (w 0x155622e845b0a5a 0x113c22b84470de5 0x21bc0c5808c910b 0x21ae43586fc8317) (w 0x12843a889bb0b89 0xefc28384f30932 0x1c243ad85990eae 0xb8412f823d0eaa)) (q (w 0x18c09048a38376 0x2cc14d81f9116b 0x232e2508a54916f 0xa8a475c7610e16) (w 0x22dc18782a71806 0x228c0dd831103f6 0xb8417982ed05e2 0x852451c0670376))))) (q (q (q (w 0x1bcc1ef844b0aaa 0x2d942278457110a 0x1cec3d980e50166 0x112c40c8276842b) (w 0x1a2c5588310916f 0x1fa43dd82b3083a 0x24a60598e6c91ff 0x24c637787b30de9)) (q (w 0xa9c187494f8166 0x53c4c8c2a31317 0xb4a4ddc8391373 0x373c40e863b0132) (w 0x202c3e380e50022 0xcac4dd87430ee6 0x1174379894f0896 0x2d94227845708b6))) (q (q (w 0x141c489480b8076 0xf7c1ff86fb0dfe 0x124c248836b06fe 0x24a437784cd023a) (w 0xcac4dd494f8166 0x113c4a789bb8896 0x2d9437c84570de6 0x228c03386f11016)) (w 0x405c86b09d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(14,138555109679287),(22,599232500034174211926862971030),(26,954875282531164297),(37,6494024117452704669832),(45,539802914745270831757384581259),(47,118207567044691),(51,16644579511),(60,968376736571383955),(64,67706302984010343839293574),(69,106114751733806),(88,8523368657785053659340),(102,14362787991),(103,8929066404873044705419),(105,224852074258438),(106,990912328102273181),(115,27202970889757340920266758),(123,102265051635847),(125,8929093428670369226921),(126,12012970010),(130,1866202061346350911767053068378138),(135,563016481593057309),(140,10804912150),(141,118761684787223),(162,222104838832168),(169,31131758528153741401669642),(170,544992186337779753),(179,788223404620783751),(185,574474002033400409435051335854),(187,55012618834602977764950150),(196,833262149740863630),(197,569515288634114005683500318854),(200,4868293345967603203088656224075916),(215,32038452888361113923944458),(224,124806113878154),(229,1058448728716075162),(231,4612231004014911168541),(234,1139534415481405600),(241,7932942225992777285766),(266,31905244734069964078635959095384342560),(277,7121285486199533084817),(281,106115153797167),(284,544971292731113504),(285,8486484121852985401366),(301,1121529913046163637),(308,1040437629345521831),(312,9298280515572252205233),(315,8929061901822569136274),(319,9298280542513307254996),(347,4427475312559356477480),(349,986407080079843475),(351,131954280620064),(356,75264635255001721230229672),(394,131957100691503),(400,216059672625224),(412,2170472869535577772188658445910034),(413,12027736550504988753992),(415,981870484633419798),(418,14564253847),(428,995413729243398294),(433,53198934889708114599313542),(436,15637487750),(443,58829979664395),(445,1058469622188712090),(455,1892398),(457,120410617782426),(464,435806883542358030672054009992),(484,623996742166801316111747072139),(516,8966135553199758000274),(525,12550733981),(544,9150666047630171045977),(545,11678261399),(548,972895731106103367),(559,4427619445341766123592),(567,1117015867454570701),(586,990912328102002771),(602,9298276039463033086162),(622,1135030266232520860),(623,73450729886136376067539078),(628,76171477301772564632117345),(657,8929061902373466005673),(666,47832447057934),(670,36271648864101102147436584),(672,69521167570066619963170950),(679,74962293209714411527602344),(680,72544072590572630381633702),(682,20605488386033820253373551672300290074),(683,136349106503695),(690,9150593984536695742522),(698,123158255820974),(701,37783212016535204539039784),(702,33853944816841031007174696),(703,37480722275689318188646449),(705,1139544862318485724),(709,626470204061646434574234353836),(710,1135037413930541228),(711,5111781311830288951767624748294300),(727,1139543211977154769),(729,119861331779735),(755,481917599077490714),(758,112434676561689027271131220),(759,112434676557185976996626482),(763,76473524289237686672859340),(764,1139544311555612853),(766,626472924366146514227314466984),(768,136355885244595),(769,623997043402050974995499638963),(770,9298276039463033012434),(773,4464621021529240969264),(780,486447590205251631),(784,1121523865060548665),(787,4612213001713177305168),(793,139104932995265),(797,213856219643910),(798,563016481592983602),(799,216055242899462),(800,463924643527843887),(801,213308745809960),(802,220455571390504),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,3186967),(807,3173083187703512645638),(808,14314966166514163875880),(809,218256548134952),(810,216057524879400),(811,3187043),(812,1013430877135569050),(813,3187015),(814,1139547611231617208),(815,3186983),(818,3350823),(819,3186987),(820,32038452901873012317683722),(821,32038674240282247750041606),(823,33851841631294956146851856),(825,131947905613856),(826,3186995),(829,3350835),(830,8634085096041432768608),(832,1819489987075629088),(833,3099395317538511470598),(834,218258695880776),(835,3285347),(836,222656742391880),(837,224306009833544),(838,3318099),(839,14462706768234112671750),(840,32039855012067295114100806),(842,3187027),(844,309514329519421975365937389600),(846,508966138433773641),(848,37480131907821365445066780),(850,1824024375511933004),(851,409875400350056518),(852,1121531013698519208),(861,481941791085092944),(864,307045703955184262902547415072),(866,8929264569304701395113),(867,837771247530205330),(868,12081045672),(871,1080969473349263407),(910,508963389251969098),(913,8855301948225745174700),(914,9150639005139001606187),(917,9150593984536427307062),(926,8265105217604838694970),(932,8929174493463661822102),(950,626471110608410154864590667915),(974,1094495670428688586),(977,9334894772295631700122),(980,8264925050529462878257),(981,14832836817),(982,26391433527313),(983,9150621011627119288416),(984,16644497472),(985,50031738748950),(986,74961444434258654094958614),(987,1008908577555570715),(988,53332220182593),(989,544999334170386520),(990,1035947773545725979),(991,9298167937122211668057),(992,100617260548153),(993,119311240405195),(994,9335146978823103701131),(995,50031738748942),(996,463901001410535466),(997,508942495779250208),(998,1089990967060865071),(999,101167351095319),(1000,73148498570829458983100463),(1001,481917598943272974),(1002,123154966519841),(1003,117655865139289),(1004,36574175444396339576045600),(1005,1094477525801844870),(1006,224854087524358),(1007,544971292731129894),(1008,981886983817519136),(1009,5369282607),(1010,544997684566941737),(1011,118211527385238),(1012,544997684231733304),(1013,9003105606937009922230),(1014,6510092344),(1015,29017651170518961222123548),(1016,864759302471499804),(1017,842269349062525062),(1018,1085473625350676640),(1019,1085491219751575712),(1020,10537107520),(1021,6899884008966661201934),(1022,36574249276421277219479599),(1023,102814874558598),(1024,1008892636516057146),(1025,76169447916704787734986908),(1026,8486484144393913065499),(1027,3099395317540793450536),(1028,139103322218696),(1029,41210936217145000570665303526123249696),(1030,1139534415481012378),(1031,76472860111866094232944800),(1032,139103053766856),(1033,9187573042176412975271),(1034,9150593972441799458873),(1035,8080583716078418067488),(1036,896308143188746343),(1037,106114953126063),(1038,213310893555784),(1039,569508639874179046496250413171),(1040,102816619585650),(1041,126451555590243),(1042,1139547611231699122),(1043,842273747645841542),(1044,1139543211977187537),(1045,9335174030110500782264),(1046,1139547611231748312),(1047,139101174399144),(1048,10133700625),(1049,8929260079443331440723),(1050,36573880323514957748928556),(1051,8929206021953145167936),(1052,544997684231585830),(1053,1008926173768187931),(1054,1035930179346415643),(1055,1135030266030686301),(1056,58827831894042),(1057,136351858475181),(1058,1053962723422060682),(1059,8486484158686758821927),(1060,1135009373095297180),(1061,10469466139),(1062,8633918497494601515146),(1063,15436898479),(1064,1918659564040838266886),(1065,32340684347767820887670790),(1066,481917598876090382),(1067,9150639008432972570679),(1068,9298167940976341516444),(1069,136343804387383),(1070,65289927183382873440575586),(1071,8929066404872709161106),(1072,85222285721734),(1073,68727597850716),(1074,463924642386993199),(1075,563013732344274973),(1076,15905824884),(1077,1117024661265563745),(1078,76472675644390716010750055),(1079,1035925232752582790),(1080,1925166),(1081,986406529451647123),(1082,1117027414004408500),(1083,139100771745960),(1084,16980074664),(1085,990912328639144083),(1086,9335169527061367455956),(1087,63225878470682),(1088,102266796662930),(1089,34457559077345613054541842),(1090,945838393240854617),(1091,68727060914268),(1092,102816282927131),(1093,9298276039463032750258),(1094,1035946125889290374),(1095,1094495120404332698),(1096,563012083009585200),(1097,3959767069),(1098,599232499111764944048062873734),(1099,1013431426891849943),(1100,118211594215559),(1101,7932924208295196156042),(1102,134704738697353),(1103,123709622509772),(1104,136904298930380),(1106,121510196502728),(1107,123709890977992),(1108,8634112159971199967296),(1109,864792845495984296),(1110,9187577558973267247304),(1111,1121515066820534441),(1112,9335151511563212128465),(1113,9335151511563212128460),(1114,9596829718),(1115,40213528405338532611661285837276848231),(1116,8486326530506415587462),(1117,106115020226720),(1118,8966153566498823250120),(1119,1859759),(1120,17833685210871661313736710),(1121,138555110105300),(1122,16645005533),(1123,134156727500975),(1124,1035943925054292115),(1125,508960090313981981),(1126,132506252378321),(1127,601675432936124829964601581606),(1128,1094477526070509718),(1129,123709555318944),(1130,1117016417008984224),(1131,100617260679225),(1132,75264634746043277766869014),(1133,1013426478418329745),(1134,1013430876666159264),(1135,1094477526070542490),(1136,106115221528736),(1137,1974499),(1138,123709823721632),(1139,9335169527061367455961),(1140,1139547611231781084),(1141,65894353078084508496609312),(1142,126447528566823),(1143,1121530462131003561),(1144,12416549031),(1145,1094495120471548054),(1146,133605831188693),(1147,1094498968963555482),(1148,136905573990569),(1149,118211594494102),(1150,8154384215269987958920),(1151,2454451367624001963072709315797024),(1152,1094498968359362743),(1153,1013430876196315281),(1154,563016481593032760),(1155,563003285842837578),(1156,3357685765020355543046),(1157,1121520016703504534),(1158,1053963273782313164),(1159,15906275496),(1160,1080987620124303517),(1161,34760565358550211042435099),(1162,563012083009732682),(1163,27506272503542194532073478),(1164,58830046847005),(1165,32437740740630),(1166,10470162465),(1167,563008783803703322),(1168,1099011914909311159),(1169,1974318),(1170,62129655578721),(1171,436899197539844125),(1172,102265051603041),(1173,53332153016352),(1174,563003285641101341),(1175,563003285842886688),(1176,119859249938454),(1177,869291496448458889),(1178,118761685926023),(1179,1049444827861950624),(1180,62870636635062723996123271),(1181,1035946675981140168),(1182,75264635363109005894017224),(1183,1121520017039089872),(1184,623996742240588306150480822446),(1185,8486331036855090659496),(1186,47832447057946),(1187,130307229155533),(1188,136901614297260),(1189,544997684231815238),(1190,824256049930616982),(1191,42041277746771601822008635861890768928),(1192,950360688727310483),(1193,1121529913046130869),(1194,9187573055923462799573),(1195,9187564034979104710865),(1196,75264598406563314047271062),(1197,481935191867539503),(1198,1058469622188753101),(1199,623997044361407791257462669479),(1200,16442695772),(1201,50583642390587),(1202,12175328519692197920838),(1203,73753440677124285508771914),(1204,36272091640008665385730100),(1205,9187514500331140169928),(1206,5369315345),(1207,27506272503541644776325126),(1208,3357699280217485934598),(1209,986403780672577675),(1210,9187451427388851503174),(1211,47832514355250),(1212,1139544312226996437),(1213,8486515702034347999432),(1214,1135044011537080521),(1215,1139544312227045589),(1216,1085473625149415592),(1217,563003285842821152),(1218,1139544861982859464),(1219,1053958323832209555),(1220,73450914547254989904601288),(1221,12415672352),(1222,2147696657),(1223,1121530462130938039),(1224,824250001340768288),(1225,409875398537773085),(1226,133605831123122),(1227,1842020078497939466),(1228,68726725238813),(1229,3210111812980367835146),(1230,68726658129949),(1231,16443654365),(1232,9003105606939157643476),(1233,4206335084793312657414),(1234,4206317070394803175430),(1235,1085491220019650705),(1236,123708816728209),(1237,34155512103393492074070031),(1238,186368428949510),(1239,8965919329282165530650),(1240,9187564022332707479729),(1241,62129588363281),(1242,264944558653512676857186967592),(1243,11878801440),(1244,824241199543279648),(1245,4381532843919544340679894741032992),(1246,9187573047126564462797),(1247,1040449725516931207),(1248,4243165518151526072326),(1249,58830046847058),(1250,563013181514604595),(1253,3357699280767241740306),(1254,134697892724818),(1255,972895731106144394),(1258,309517956997911143298609086504),(1259,56630687957006),(1260,563012083009781840),(1261,76473745650166570851860680),(1262,9335174027361318961352),(1264,68725584314397),(1266,73148055835457595490033799),(1267,901257829432717505183217172523),(1268,3099395317538511511562),(1269,62128917282904),(1270,517973337956999259),(1271,116004651491402),(1272,136354476007629),(1273,37480832969660159670714408),(1274,544999334170198057),(1275,563013732679901276),(1276,8929206035155875692742),(1277,8194969976183617383572034726232103),(1278,1139544311555875029),(1279,6241755206),(1280,1842016232757452818),(1281,1094475326778867880),(1282,1378133375638200343),(1283,972895730300936330),(1284,102158511920029105136517204),(1285,37480722275694266527842353),(1286,2515318406498379772374779905572936),(1287,118761685434439),(1288,58830449516621),(1289,1099011915244781735),(1291,37783396492999086157078557),(1292,8966104026352293486731),(1293,13623754766),(1294,30829305680793252013359110),(1296,76473192009122789901680778),(1297,1040450275608289415),(1298,98410049232918),(1299,8929215044004330766538),(1300,8929282601297611768013),(1301,1085491220020101280),(1302,9003105603640689836091),(1303,4612231016110881308737),(1304,27506272508045244403736594),(1305,56630755123282),(1307,563016480049537081),(1309,68727060889677),(1310,1085491220020125856),(1311,1089990971021205705),(1312,8929264583050610270409),(1313,118761684885527),(1315,120960977158219),(1316,73148646149317537614151818),(1317,73148646153823890047664332),(1318,1094477526137757862),(1319,121510733349021),(1320,1085473625417711761),(1321,972895730502123655),(1322,62128917282848),(1323,563003285104230429),(1324,1139544862318362829),(1325,8855419008826009682010),(1326,63227757641747),(1327,136903762043084),(1328,9298280542513307295960),(1329,9298280542513911234761),(1331,1094495670428213395),(1332,517972787932512298),(1333,1090000867967975594),(1335,32039854976035745423245318),(1336,34760528487584460679282764),(1337,842273746773524627),(1338,1121529912375042229),(1339,138554706436188),(1340,10403111055),(1341,1121523865061089449),(1342,1121523315305275561),(1343,3173083187703512686602),(1344,623997044361407791259610415304),(1345,16979919005),(1346,842273747646120104),(1347,8523238036351483216022),(1348,517970588104065111),(1349,9335174031209408135340),(1350,1094498968963268755),(1351,9335174031210750632136),(1352,130306826453197),(1353,9335174031209609765079),(1354,76473745663681218024734920),(1355,1121529911972421813),(1356,73450729886136926427529384),(1357,100065692762251),(1358,76473745663680668939780273),(1359,9335174029561080512725),(1360,9187564044322335940742),(1361,112434676557185976996888658),(1362,1121530462131069129),(1363,76171514204247570341306537),(1364,76473708765686172778922184),(1365,8265010640916843823248),(1366,16980123816),(1367,8265136760399987286172),(1368,1842034374364004401),(1369,34456489031063754745643026),(1370,986391133134405766),(1371,120409073868934),(1372,1094502817254269082),(1373,1094493471136735379),(1374,1121529913046376658),(1375,1121529913046393045),(1376,34457669766817254566592530),(1377,409875398806396960),(1378,1094477525197996179),(1379,481939041164943371),(1380,1089990971155439762),(1381,9335169527061703000269),(1382,36574175444400737622622240),(1383,517963990832963606),(1384,517963990832963654),(1385,544997684231667760),(1386,1117012018962530509),(1387,9187568543526937108682),(1389,207996898847108949220239237138),(1390,9335174031760506552529),(1391,1139547610023592096),(1392,9298280542512569057464),(1393,106115422847144),(1394,1135041812513890484),(1395,76171514204269011489185972),(1397,37783396502006285545832488),(1398,414381199000559645),(1399,614085966415816481548637372512),(1400,6899901992032109551670),(1401,66524815990816),(1402,563000535318700064),(1403,1747432393037717551),(1404,222657211752454),(1405,123709890822301),(1406,13429788193594314203180),(1407,1819489987075645487),(1408,102816485294234),(1409,133605831155925),(1411,12953387165),(1412,35737282281489),(1413,981904030141407378),(1414,8597119583838905966732),(1415,12953542824),(1416,50029926785038),(1417,1139531116342476954),(1418,91812442529806),(1419,76170591286032248228020298),(1420,986407629500252314),(1421,1135012671227527324),(1422,1135012671227568284),(1423,6899906535768877908119),(1424,299616854830379204539733868584),(1425,8966135548799832473746),(1426,68727262240813),(1427,8486488680432355401862),(1428,1094498968963571890),(1429,73450582456316567458594962),(1430,1135030261869674529),(1431,62126769307665),(1433,517946396499173414),(1434,128107534688406),(1435,1121530462130847905),(1436,12885360672),(1437,8670987649669068832938),(1438,8670987648569556943002),(1439,118207567044679),(1440,9187451444437859106966),(1441,599229175598864247485581377675),(1443,17833574512392270791196678),(1444,1089992620221554834),(1445,8486511180284925698087),(1446,32439284441130),(1447,8634058074443668545626),(1448,68727262290027),(1449,8929205975224974860378),(1450,522480785875066930),(1451,9335174031210079281335),(1452,62129387085872),(1453,62129386684433),(1454,136903762042976),(1455,3154378774),(1456,463901001410535438),(1457,62126769430560),(1458,62128917250080),(1459,48384350765111),(1460,9596829722),(1461,123158188392481),(1462,1080966175620202523),(1463,1008892084880891931),(1464,73753441177090922343121083),(1466,62128917135374),(1467,56630687907854),(1468,8855473044873370222606),(1469,17531121683048928624328710),(1470,70729023428980979499384970),(1471,106115422912680),(1474,1035945574924869696),(1475,995415378779332754),(1476,139104597278893),(1477,76473708662090184122540187),(1478,1135026963334570077),(1479,106114953125934),(1480,75264598406562216347639958),(1481,563012083009314833),(1482,58829979648070),(1483,58829979648014),(1484,8966153565944704819334),(1485,55919534564749182701256838),(1486,102816418168989),(1487,968374537145409671),(1488,1067476821309317323),(1489,1121530463204679852),(1491,133048692260914),(1494,1085463179252031626),(1495,76170628652458287555674268),(1496,9298276039463033053394),(1497,8486321992267675230262),(1499,1135028616763613340),(1501,1121502421899878560),(1502,70730425237387902001610800),(1503,972895731106365586),(1504,788210208870621318),(1505,6494042137350181625991),(1506,123709286916241),(1507,1080992019110371495),(1508,9187577558973266985127),(1509,123709554950225),(1510,544997684567400496),(1511,134705611301043),(1512,914332989407846546),(1513,8892393620597372297385),(1514,1085491220020134100),(1515,58830046847002),(1516,132505379938449),(1517,599232500292505206097327055048),(1518,1058466322579603590),(1519,1121524415823773900),(1520,517972787932479526),(1522,1121523865061171383),(1523,1121514518809747640),(1524,136354474958935),(1525,869295344739156113),(1526,869295345141883040),(1527,599232500181689616621871988886),(1528,134704335896755),(1529,1049465171041706152),(1530,131955691233424),(1531,136354475982937),(1532,1135035757280059467),(1533,1103483076057931942),(1534,101167351849095),(1535,1049465171511795922),(1536,8929061902373466046630),(1539,73146875099735434166681735),(1540,1044958273215070297),(1541,1080963972637270070),(1542,918845935957803149),(1543,837769596718465051),(1544,1013430323420307610),(1545,1013428127618662560),(1546,623996742129952889802278699058),(1547,120406858768467),(1548,517972787999858726),(1549,9187577550725185020087),(1550,468430991934283823),(1551,224308023345251),(1552,12282405014),(1556,1135033558256771143),(1557,8486475169636828758150),(1558,136903225057464),(1559,75264635363083714307678375),(1560,75264635363083714307678358),(1561,9298276032309361516649),(1562,9150598488137800417440),(1564,14462490573459618586630),(1565,136904768422069),(1566,1008885488952279121),(1567,1121523862846480534),(1568,76171477301731878473834528),(1569,9150639029324163661929),(1570,58829979664410),(1571,37783396502006284404981800),(1573,85771571126304),(1574,9298249001915302977622),(1575,58830449500202),(1577,76171477315281164759933111),(1579,623996742166819330510323900585),(1580,1013431426757615773),(1581,544997684231405585),(1584,1135041812513841332),(1585,9298249016208954138736),(1587,9150404784419448447030),(1588,5111783788315420822729688700616904),(1589,544999334170386488),(1590,6715403041492127555638),(1591,1099011914909573335),(1592,1094495120471548039),(1593,1058466323049701515),(1594,1121515066820108380),(1595,6899906535768945041562),(1596,1121523863517585497),(1597,1094477526137757831),(1598,6899911046515666509959),(1599,9187491977930661314694),(1600,16322417233370934451429382),(1601,120410617364555),(1602,968375087236792467),(1604,9187568552321285021865),(1605,9298280542513306992820),(1606,9298280542513239957673),(1607,2535600817008984088945030200721448),(1609,517946396499173398),(1610,1094495120404078731),(1611,128651249983597),(1612,1859630),(1613,50031738748945),(1614,828762948898177171),(1615,119857236893723),(1616,981870484633419790),(1617,12214525975),(1618,1053928081825685531),(1619,1139547611231748280),(1620,8486484121854260568154),(1621,1008926170479853643),(1622,14362787863),(1623,8633913996085943459883),(1624,837755298705260571),(1625,74962256266689966742175888),(1627,9150620988537844391975),(1628,1094495120403939478),(1629,1094502817254269129),(1630,1094495120404390089),(1631,4966629423),(1632,56630687907887),(1633,47832514355238),(1634,265742617134940179),(1635,1819518574713471015),(1636,1121502422369714342),(1638,8634112104443983560718),(1639,4612194984015730008111),(1640,1099011913835569335),(1641,972895731106341011),(1642,563012083009323025),(1646,297140974715081595626671513649),(1647,98967926202513),(1648,1837537373954220104),(1649,66526963638304),(1650,222109000056931),(1651,37783396502000237560561704),(1652,15053088161831360036940),(1653,508963388580306958),(1654,12080971821),(1655,10847144907794660253719),(1656,1842038771873669164),(1658,4464621029227030306863),(1659,74961886966965239848558639),(1660,1094498966614499475),(1661,309521583996843517607345029160),(1662,37783396411907900357017632),(1663,12470512453119216607250),(1664,213858971246598),(1665,1121530463808970936),(1666,10133700622),(1667,563012083009732650),(1670,1013428674152865937),(1671,62129386823697),(1672,53332488224785),(1673,91812912316438),(1674,91819354808370),(1675,1013430325634900122),(1676,792729753094307879),(1677,1121529912375124149),(1679,213858702778378),(1680,3959832605),(1681,436899197137412125),(1682,1121528813467697312),(1684,108807751488354105707266086),(1685,15717769847113483013971978),(1686,72846488431829688939323532),(1687,2029367053930761338907),(1688,563012083009781808),(1689,2176950012070290743302),(1690,1121520017106231513),(1691,66526963793993),(1692,68727262158939),(1693,58827831918639),(1694,101708516966422),(1695,101714959458354),(1697,9298276008124199911580),(1698,9187564039926302974112),(1699,1121520016233693344),(1700,1121520016233332893),(1701,2515315931222764106895402796941352),(1702,222654258888719),(1703,265738769448411174),(1704,950361788171845811),(1705,1139534415280013472),(1706,1089998668676251814),(1707,1094443435438071867),(1708,224854087524367),(1709,309514329703889416103032922159),(1710,58830046847035),(1713,34456562831552497733419048),(1714,1010191112391556269822498668554),(1715,623997044361407791257462661287),(1716,517972787932577842),(1718,123314861323729655803740198),(1719,12282405030),(1720,33853944816841031007215656),(1721,33853944816850376856051752),(1722,50031738871840),(1723,2398310943704054120463),(1725,1121520017038999712),(1726,101167352037399),(1728,1139534415615631505),(1729,3221610538),(1732,4612231017210325950514),(1733,47832447057937),(1734,76169411027718040785748122),(1735,3320675157441081655311),(1736,11677204502),(1737,131951059804241),(1738,400868200960679950),(1739,8633913975194954096656),(1740,1121529362955043000),(1741,2147663889),(1742,9187577550176570228920),(1743,136351656190009),(1744,136352327213111),(1745,76473745663672971553325268),(1746,3579082731498989117472),(1748,599233706930433094748199051296),(1749,136905573605465),(1750,35737282363409),(1752,1080983767806246939),(1753,200662080110598),(1754,25390246441301327309316143),(1755,1837521980522823709),(1756,14315218390085811142728),(1758,299606879753503327853232922671),(1759,29319698144460634224566286),(1761,409863304178425888),(1762,85769424027676),(1763,55313890563351764820819982),(1764,1121528813870317752),(1765,981902378725490711),(1766,27506161791550352840015878),(1767,436899196801646618),(1768,75264118642582117221253288),(1769,119857237680263),(1770,599228873367202128762841194528),(1771,837769592356388891),(1772,19647073944799953952104458),(1773,297140974715045566830726447156),(1774,4464621008333423632416),(1775,1823981489793130502),(1776,14610379814311725465644),(1777,53330676416541),(1778,9298212975316300472413),(1779,1121529913448792245),(1780,284752506234715910802440798214),(1782,864776896872185889),(1783,7084252339178893434944),(1784,8633913981795178340410),(1785,4243233079294842822703),(1786,32437740740622),(1788,8043483031011588530223),(1789,8043618171436472680495),(1790,1139547610560651457),(1791,85771571437601),(1793,76170591614821958389547040),(1794,8855491099955487432747),(1795,76171182126798501602263056),(1797,32437740740625),(1799,563012082338103325),(1800,837755302261776400),(1803,12885696545),(1804,119859250061344),(1806,10469777441),(1807,32438747398173),(1808,102265050751008),(1809,1080990361923018823),(1810,50030933442589),(1811,119849921806365),(1812,1117012566838542363),(1816,9298239962829606887517),(1818,3154378778),(1819,128650578813027),(1821,1121502421430018193),(1822,10133823520),(1826,9297861642867312025632),(1827,85768014258208),(1828,16106922065),(1829,131947905646624),(1830,9664471073),(1831,131947905646680),(1832,1089973376754573478),(1833,9298276038912470909014),(1837,563016481593237611),(1838,626472924476808986263375249577),(1840,8965959893569615552647),(1842,8486470663287348846742),(1845,1135026965348057115),(1848,9298239962828600221777),(1851,9298212957725321977899),(1854,508932599234830350),(1856,76473745663672971553079447),(1857,76473745663680668939780263),(1859,4612231016111619711064),(1860,14905478146905801613352),(1861,702630269467648091),(1863,981886983817609243),(1865,133049296560220),(1866,76171477310776467701071968),(1867,1925232),(1868,5111783787408652625982233968566452),(1870,4612231017211802476632),(1874,8634085101539662078048),(1875,1085497266528452713),(1878,123158255820847),(1879,50029725360142),(1882,8929206002165761327151),(1884,599230989209031176004224843936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b438488cb0ea1 0xf1c47f48a381ea 0xf1627a84f1078a 0x1dd247fc0b30239) (w 0x15542cc88d116a6 0xcac41c894b029e 0x23ac223844b07be 0xf14227845711fe)) (q (w 0x1c4446587728aab 0x3b407a88a30aaa 0x1556068862500ce 0x221437983ff116d) (w 0x2cc5b2844f08ae 0x1d5410a811d0ea2 0x23fc4dd42158016 0xf1422784570de6))) (q (q (w 0x19c2aa82150df2 0x34443584e90c4a 0x31453942159016 0x5945b284570e9e) (w 0x1556006825d0f46 0x1bcc18782a703c5 0x19c2aa83c508ae 0x20643a441e38df2)) (q (w 0x31455d88850896 0x2d9422784570de6 0x193406143c5801a 0x78c1e286f88187) (w 0x78e10a886b09d2 0xf160de825d05c1 0x13c4274cdef0ea1 0x207400880c28aab)))) (q (q (q (w 0x1c2c6e78b11023a 0x22145b240c38ec2 0x78c00680ab0146 0x4c46f641e3842a) (w 0x19362668490842b 0x1ba23d1c1310ea9 0x31143a8480b826a 0x19c70b48198eae)) (q (w 0x78e37e81e310d7 0xa8c451c0631a09 0xc4415381fb03f2 0x6ec43c81650fda) (w 0x1924495868a916f 0x377a465c011016e 0x1c02475c1450022 0x133438c41e383c6))) (q (q (w 0x26ee1308a8c9257 0x17e278805f0905 0x17a4e3c76d0791 0x30aa02fc11d0166) (w 0x272620683250842 0x13c425087fd0e2d 0x37543e88da908ae 0x115c49347d18dd6)) (q (w 0x2e32493c74f0e12 0x22dc3df49d1916e 0x115c22e870b039e 0x249c27289d109e2) (w 0x271c03385910fa2 0x2dc1988682839f 0x1f465678ad1017a 0x1f44493c2f30f49))))) (q (q (q (q (w 0x13c424e849b125e 0x2dc1a5868293a7 0x1e3c5678ad1017a 0x127424d84f513a6) (w 0xbcc3b7478f89e2 0xec3eb892f0f1e 0x24bc381478f938e 0x78c3c781ce8faf)) (q (w 0x1dd43fe8772839f 0x28456d478f8ec2 0x18342e085bf0a66 0x1df457984a90bb6) (w 0x28443c7871f116e 0xa0c3ba850709e2 0x1d8422b8773059a 0x73c3a887790b22))) (q (q (w 0x73e0f18067138e 0x1c2238fc7cd0dd5 0x1ba23c7c4a113a2 0x1e3c02f87cd81b2) (w 0x17e0e780670e3e 0x158434281a11bc1 0x141c1b88ce30ab6 0xbcc6f2471f8b3e)) (q (w 0x1c7c17987928f1f 0x126c24e878f124e 0x1c7e37584f1125e 0x113c2838e3d10b9) (w 0x3794431879a8f1f 0x1bfc37c82f30f1e 0x73c0f186eb0e3e 0x16540f1405f80be)))) (q (q (q (w 0x78c2c8805f039f 0x1c7e71e84de80bf 0x97c17081bb0dd6 0x394a02fc6f500be) (w 0x139441f84f108ae 0x1e3e006825d1442 0x2b6a2a0c5410019 0x16fc2e2834b0bbe)) (q (w 0x141c1f48437012a 0x1dbc3d28793001a 0x24bc24d849d1bca 0x394a3fec4f109ea) (w 0x1ff422b87bf093e 0x35a23fec4e50506 0xbcc3fe485d87d2 0x17c2a082cd0f1e))) (q (q (w 0xc446de830e8f1f 0x1e941f484370696 0x24bc24d849d0ede 0x34e23d2c4f109ea) (w 0x1e9422b87bf189a 0x1e9637584e50de2 0x2fdc27884a11b89 0x1e3c2a987a505e6)) (q (w 0x17c2a081e30b3e 0x78c2ca806709ca 0x7442ca8bac8f1f 0x78c3c7825f05c2) (w 0x14cc34c405f80be 0x1a662ed8af30c1a 0x1bba02fc05f0de9 0x2724446478f81ca)))))) (q (q (q (q (q (w 0x1ff64e186fa8f4b 0x1a243048aff0625 0x241c27983850c5a 0x117422d849f15e6) (w 0x249e2c881e2916f 0x1bbc4e3cd750dd5 0x17e37a81cf00be 0x2bcc431845d1ab5)) (q (w 0x1d5a34cc6990622 0x18f438149c98b22 0x80467e870293a3 0x1ec4375831103fa) (w 0x1d5a3d8c1e30b2a 0x13c42c8849910da 0x35924e9c7550eb6 0x277e2e285070c96))) (q (q (w 0x277e4ef8cc10ed5 0x1d94388807b1b7d 0x164170823d13be 0x103c1b584770076) (w 0x277e17983df0816 0xd2437f8b210b85 0x7f44ef83f70652 0x164170823d0622)) (q (w 0x261c15982b5001a 0x124c565830f07be 0x13d424c838b0922 0x1ec437589d309e2) (w 0x164403381e300be 0x16443b349d383c6 0x2bdc34a8a090a0e 0xc4418786090566)))) (q (q (q (w 0x115c23b87650ed6 0x38dc2df476b88b6 0x1bfc37c830f0c12 0x277e2c8849707be) (w 0x278e24883df174d 0x13cc5ff83b50b69 0x278c24c84890c6e 0xc4418781fb0c12)) (q (w 0x277c02c82e1047a 0x1bac378876b0a82 0x17c03389d3089e 0x78c2ca81e30f62) (w 0x1be434c86fe8913 0x19c37586f10e06 0xc445798d5a8a83 0x2f7424b46998f26))) (q (q (w 0x113c22b86f30576 0x1ec605689508ed7 0x15060f185950a81 0x1be437f886d0df5) (w 0x2326464889490db 0x17c278849910d9 0x21b60f185410b22 0x3444a894f0df1)) (q (w 0x24a215dc44f0576 0x22162488885099a 0x21b422b82bb0de5 0x165402f85410912) (w 0xf2400642bb83c6 0xccc34c8b848793 0x13d421b834b0de6 0x1bac379845709e2))))) (q (q (q (q (w 0x12441ef83ff039e 0x73e02f82bb00ce 0xf2420288c519a1 0x143c26386048913) (w 0xffc223876b1252 0x13c422784570de6 0x126402f82bb0912 0x32543b641cf839e)) (q (w 0x97c46f85911442 0x7a41028d968913 0x53c0c5823d00f6 0xa9c37582a30542) (w 0x14c0268b85061e 0x10e405984370926 0x19c24483ff0de6 0xed4006849107be))) (q (q (w 0x1bcc22b84f50b22 0x73c248840507fe 0x1360f1805f0576 0x115c37983ff1109) (w 0x1224026849909e2 0x17c15d81cf03c6 0x1c4a026c1e30b2a 0xb540d38e77125a)) (q (w 0x3bc49184e51c06 0x1f44388405f81a2 0x126c25087170e16 0x47c25588ca8317) (w 0x62c3868761023a 0x62e27884f50716 0x62c0e7c8ff0f49 0x34068803b01da)))) (q (q (q (w 0x1f04187403b809a 0x28c07480670aaa 0xee026803b0152 0x128408e809b0905) (w 0x30e3b0870b0186 0xa0c00680ed039e 0x116c22b804d01a2 0x30a0c5c03b08ba)) (q (w 0x28c05580e9088e 0x13406882830316 0x117422d8457089e 0xee0268ab70076) (w 0x2252061c5951171 0x62e2ca80d111fe 0x62c05480a31171 0x78c2ca803b009a))) (q (q (w 0x1bec25089c28077 0x3407686f50dd2 0x13448083df0156 0x1baa0c5c50f0076) (w 0x78c2ca818b1c32 0x2a405585d68317 0x62c55a804c839f 0x115c02f800c8577)) (q (w 0x30c5c5830280bf 0x12341ef84390166 0x1264006805701de 0x17c2fc845709e2) (w 0x19c0f1804d0316 0xaec379850f0076 0x1ba46f186f080bf 0x32ec65e85b503f6))))))) (q (q (q (q (q (q (w 0x12342c788110c62 0x2404006805701de 0x19c02f83ff18de 0x143c0c581cf03c6) (w 0x21ac493804d0076 0x1362838c4e8077 0x37a202bc03b0e01 0x31465c405f87da)) (q (w 0x62e5c483028187 0x279215dcc5318f5 0x16144c244898012 0x6ec17044a18646) (w 0x15062f9893c8957 0x98613084030bad 0x2d0a2aac25d1441 0x12322c7c00b01ea))) (q (q (w 0x25f41ee463186fa 0xa6614c86228d33 0x124a38bc0c5164d 0x4fa1bec37d01ea) (w 0x7a23b5c5b5046a 0x100443d476d840e 0x18c6318890c8fa3 0x1a2634481a10289)) (q (w 0x119c44f839f11cd 0x6f60de86ea90d7 0x1f7a436cc691159 0x4cc365488582b2) (w 0xc9c1fd890c9197 0x232e46586e8924f 0x187c47c88ab0ba1 0x1d1c443874c9157)))) (q (q (q (w 0xfe44b549298e8a 0x11124a7c46712aa 0xe541c0495186ae 0x26166a1831a92ab) (w 0x23024e9c8a7124d 0x1ca24efc1a5033e 0x2f5c3be49e39b42 0x296c3ba49e58f36)) (q (w 0x28564f284831413 0x1ec3aa8b610e51 0x9c011844a943f 0x28d610386fc804f) (w 0x1b6251cc9b30dcd 0x29163d9812100d6 0x1b9a52dc0e50905 0x393437b4a6580d6))) (q (q (w 0x29ce03d8b6094db 0x1d5a546c7330f16 0x1d4255ac7810262 0x385c37b4ab78262) (w 0x1e04655896295b3 0x1c32574c77115b7 0x36c2424b058252 0x532593c3711643)) (q (w 0x35743bb4b319c76 0x3f607e89ae9687 0x26be191832509b1 0x24ec5a2c3df1385) (w 0x126407280fc96a7 0x13c451b87ec81fb 0x2dce0ac81ea946f 0x1bda5c0cab70ee1))))) (q (q (q (q (w 0xa9c63a4b838262 0x34b25d2c7ed1717 0xe8c1ce8237026e 0x3f437a4ba7874a) (w 0x2ea62a48a7a81fb 0x1b2a07ec0fd0e05 0xf542804bab825a 0x2ed62018264975b)) (q (w 0x134426a8bdf0c35 0x2f764b088ac9773 0x171c311859b02e5 0x2bec0588543067a) (w 0xeec4b441739772 0x29436344198832 0x186c29085ce8d8f 0x25a603d86ea8a43))) (q (q (w 0x2eea5dcc13b1a91 0x1112457c2c7115e 0x1486211842b0a42 0x2f8e4e185970f35) (w 0x1ba2601cb9f0dd5 0x3a943c14c058252 0x8861108bba9847 0x21c2612c3bf0eed)) (q (w 0x2d0c3ca4c278466 0x30ae1b889149687 0x385c2784c378df6 0x313672786f69893) (w 0x1812628cd750ee1 0x1e6c2878b45968a 0x270c576871298a7 0x111c059833e98ab)))) (q (q (q (w 0x315637a8c5507be 0x31540928bad1239 0x3f426b88090932 0x1d4c094870e98ab) (w 0x16546c84215842a 0xf7c22380b318bb 0x2b6a62fc49914b6 0x317c62a84991c2e)) (q (w 0x392c56d4c5f8dea 0x317c62a8ad90932 0x1ddc55b8a5498cb 0x315462f8c650ee2) (w 0xe9c6504ab78932 0x39456d848509e6 0x111c05987b295b7 0x1264072848307be))) (q (q (w 0x317e26b86f698ab 0x2aba62acc550de9 0xacc3214aaf8646 0x294e0638a5298cb) (w 0x2024634caed0e1d 0x31d624c893b07be 0x11141ef8aed0dd1 0x2abc092850106ae)) (q (w 0x3f424c859718ea 0x3f462f8c55156e 0x2f1409986d8956f 0x133c26b85010e1a) (w 0x49455b87510ee2 0x16b2099c0fd18aa 0x14b422d89250afe 0x1c4469b83bf13d6)))))) (q (q (q (q (q (w 0x15fe57687190e2a 0x4ca55bc2070619 0x22aa099cc551c2e 0x2cd428785d1052e) (w 0x186c32e88090a86 0xc3c3a94aed8be2 0x31d66c984f298ab 0x38745748adb1bf1)) (q (w 0x231a56dc49915d2 0x1bac2cd893b176a 0xb34404806715b6 0x2b6e07e813305ee) (w 0x143c4638bb50b9d 0x2940644ae98b36 0x111c49a80c98ba6 0x321e03d8122976b))) (q (q (w 0xcf422580b3193e 0x100c13285d10a1e 0xb3457486eb176a 0x3f456d806705ee) (w 0x4cc07e82fd0266 0x2b6e3fe86f484cb 0x992574c22d0b69 0x4943f04265918a)) (q (w 0xb3422283570a02 0x1b640938ca08fc3 0x2eb25dac07b0e1a 0x296c5da4bad827a) (w 0x20245d687e107be 0x9942cc86eb0932 0x31a23f0c0fd0266 0x37ec3b8457f8afe)))) (q (q (q (w 0x108c26d83830afe 0x2abc2cb893b07be 0x189424c85910fc2 0x9942cc86eb0aa6) (w 0x321a132c2cd01fa 0xbf4132457f81ca 0x3862132c0fd0266 0x23e455647e1859a)) (q (w 0x3f409982650be2 0x99623288088267 0x9942138aaf08e9 0x317c23ac0fd0266) (w 0x12646244aad81fa 0x2ab60998aad089e 0x27ac3ac81350e29 0x367c1894bb589e2))) (q (q (w 0x2ba62c48ae898bf 0x2ab407e82fd08e9 0x173c1ef8a5a88eb 0x17c424c85930a1e) (w 0x113c727847501fa 0x1264099847516ba 0x164472740fd8dea 0x2eea52dc44f16ba)) (q (w 0x2d760a68aad8462 0x4cc23a849914b5 0x1f3424140fd81fa 0x248412f89408267) (w 0x24ec1ef813288eb 0x4ce5db84990b26 0x1f363ab89190e11 0xc3a52dcc050de1))))) (q (q (q (q (w 0x11d43e68d9f180a 0x1bbc2c9850f0b2a 0x3f424c8133084e 0x2eee6cf830e8267) (w 0x30163ac88870ead 0x3014634cb630df9 0x12642cd86eb1c8a 0x1c4a099ca5b0266)) (q (w 0x120c06c8c059386 0x4cc287860507be 0x17644b341338932 0x259e1b889f71386) (w 0x118422285251275 0x2edc099842311ea 0x3f4377413389ba 0x25ee211897a9923))) (q (q (w 0x49465acbbb0de1 0x237c06884829997 0x126466584750ace 0x13e449d83df0b32) (w 0x4cc2cb897b1922 0x1fa227ccbb709ba 0x1d743ac875513c6 0x13e45d74ccb9776)) (q (w 0x2edc26e859712f6 0x374c45c44f98266 0x159c2e988df0b66 0x332c12f84751282) (w 0x16642c884f9089e 0x4cc2cb897b1922 0x1d7a099cbb709ba 0x4ca23ac71b0252)))) (q (q (q (w 0x3012099c6f514b6 0x22e672284f993c2 0x24dc2da4941824a 0x247445c49378a9e) (w 0xf7c4a08937046e 0x1384302839d0746 0x164c47186eb12f6 0x4cc5db84990b2a)) (q (w 0x149425a493789ba 0x12d62118461088a 0x1e6a292cc370df9 0x14924a0c71b1232) (w 0x13e41ef86050a0a 0x137424c84b51282 0xf7c27c8c52896b 0x12d4287897b0c0a))) (q (q (w 0x13745db8499126e 0x14e462344b58dea 0x149630986110a6e 0x1b4229bccf50df1) (w 0x14dc118873118b6 0x2dc40fd8505029a 0xc6c47088c505c6 0x1bf424c8525054e)) (q (w 0x4947234525889e 0x1c0429287028a6f 0x16643758537175e 0x7427083970746) (w 0x25ec07e86ef09ba 0x4cc26e8bb70b22 0x7637a84b50b2e 0x1bd2099cb530f35)))))))) (q (q (q (q (q (q (q (w 0xf7c2ca86eb1172 0x2ebc2c9812512d6 0x119c5db8499129e 0x1b5225ac01d09ba) (w 0x1b32292c6cf0f5a 0x14de389871519aa 0x31a4384899d0ead 0x12d42cd86eb1c8a)) (q (w 0x28243be4539824a 0x12d424c85390f5b 0x153414c81768a73 0xc1c0e9814703f2) (w 0xd1c02780550896 0x24a46c68dd301f2 0x172c2fa859d08ce 0x25ac2018467115a))) (q (q (w 0x2edc07e84990a72 0x15625a84dd003a 0xa6623385210a81 0x14da290c1251c49) (w 0x148438a86cd0412 0x1bac3d681251c8a 0x1e82290c13d0b36 0x13e627c879b1472)) (q (w 0x1df43ba89f70eed 0x25ac2ec83df09f2 0x15409e8521115a 0x126425a8299175e) (w 0x137400e8467176e 0xa6603d8b7280ab 0x1b4225ac59100a9 0x363227cc6dd02b2)))) (q (q (q (w 0x1d3207cc1bf01f2 0x3e439f870713c2 0x39f437340f981fa 0x4f403d86fd0c5a) (w 0x16640ce86eb01f2 0x17d42e585c70ad6 0xe8c25a88ad0bb2 0x100c45284e1175e)) (q (w 0x165c4b5897b07be 0x137400e846700aa 0x2efa00ec499176e 0x1f6c426405599a6) (w 0x11261ef844881f3 0x12d61b889c30766 0x1e6445b845b1105 0x2cc08f80df096a))) (q (q (w 0x2d7c2278351076e 0x16dc21684f109e6 0x27bc223452180f6 0x5c406388d08a6f) (w 0x18141ef87fc8a73 0x143c47a84990a1e 0x1fda2e3c5930ad7 0x1b362338afb021a)) (q (w 0x1ccc54680451bb1 0x270c483848316be 0x4cc49d8af507be 0x14da099c4f1089e) (w 0x1d5c6c883710166 0x1bdc2788133089e 0x1b344d784990dd6 0x16542c9801d0b8e))))) (q (q (q (q (w 0x742e386cd15b2 0x1eb62d989588267 0x24043d68ba91739 0x324412d813304be) (w 0x164c287801d0b8e 0x23d45a241338dea 0x12643a285930a1e 0x7409982e701fa)) (q (w 0x2cc25a86de8b8f 0x13cc5af844f0782 0x1ec53686f709e2 0x13645d384990dd6) (w 0x164c28788f50d9a 0x4cc00e85c70b2a 0x12d4173873e896b 0x4ce00e813301fa))) (q (q (w 0x2c225ac12f1a21 0x171e26884d518b2 0x1e643ab8a2f0f29 0x2bec1a48be31386) (w 0x171e2e383df0932 0x1e0a366c8c51241 0x1eb63c4878112ce 0x1d7c3ab89670eb1)) (q (w 0x220e3678d828ffb 0x385c52a85210f41 0x126437587ad0ffa 0x7409985c70b36) (w 0x135423381728a43 0x30ac3c1417389a2 0x1e2226ac7890f02 0x1ec3fd45c79846)))) (q (q (q (w 0x2134170804b0d9e 0x188c2e48723032a 0x24a4375854511f2 0x13523d6c49901fa) (w 0x42c3d6844f1892 0xbbc175814d021a 0x740b985051252 0x148424c80fd0266)) (q (w 0x172c45544d58b36 0x221c37347ad977e 0x36b40c886e10dbe 0xb823fdc19d00a2) (w 0x14923d6c00b0f5a 0x67402881910ff6 0xbbc37580f90f5a 0x14453e814c80a3))) (q (q (w 0x14a2028c2ef04b6 0xd040a68a070a8a 0xbbc0868051000e 0x96c1d2839d0216) (w 0x3132028c4990dde 0x5cc24c80f9889e 0x135447a84d900a2 0x3f429081730b36)) (q (w 0x14637a8133003a 0x3f402882e70ddd 0x1bd42b58051803a 0xd844b0861a82e7) (w 0x2bec24c810d1a92 0x8f469f419188ce 0xf7c2eb844717ce 0x6443cd87391386)))))) (q (q (q (q (q (w 0x119c57d850f0932 0x64600e805102e6 0x167408587f311bd 0x6442878a5304c2) (w 0x5cc377846715f6 0x74099805101fa 0x6464b386fc80a3 0x260a130ce4f0f01)) (q (w 0x1e5455a84d5877e 0x1e0c5d2875889b3 0x13643c0452192ce 0x4c452a44d98a42) (w 0x14863af87a10f12 0x1364227819104c1 0x4cc0b980510a42 0x3f437782e70932))) (q (q (w 0xc3a028c6f5003a 0x16640284133855e 0x6462c8805082e7 0x1b72130c20718bd) (w 0xed45e28ad3025a 0x81c13081250a02 0x1ec3b642618dfa 0x986130879f196e)) (q (w 0x98226cc2af119d 0x120a130cc5909a2 0x111435583df15f2 0x146c19583370a1a) (w 0x1ca429681591072 0x9843ac87550eba 0x31642a985b70932 0x5cc0c885970dd6)))) (q (q (q (w 0x3244173801d00a2 0x1ffc1e44261803a 0x316457d8abb14a6 0x14400e82610b2e) (w 0x109c49d42619922 0x23b414643c98846 0x159c44545258dda 0x1e0a2b3c2e105d6)) (q (w 0xc3418782071c2e 0x5cc37586f11b3e 0x74173819104c2 0x42c2b341919922) (w 0x42e12f8051003a 0x986211842b19a1 0x42e648810b0321 0x172c0f388890905))) (q (q (w 0x1ec30d844507be 0x2f141b083570d9e 0x134424c810d1a92 0x1644375846715f6) (w 0x1440858c9102e6 0x4b44c64173803a 0x324417381728323 0x18b42904173803a)) (q (w 0x1cd2290c8ad0bb2 0x14822b3c78d02b2 0x42c2c8849901f2 0x1440b989af0b2e) (w 0x27ac2278bdc8a43 0x1d343a085910e8e 0x26bc2cb80fd0932 0xb9c028810b02e6))))) (q (q (q (q (w 0xb2200ec01d0a42 0x108c2158a9711f2 0x7600e86f480a3 0x1cca07ece250e31) (w 0x42e39687051232 0x99405883df15b5 0x7426784d30932 0x175c0598a248163)) (q (w 0x12644e183df06b2 0x5ce28782af0df6 0xb2638c89190f31 0x126416481730f99) (w 0x7405884d30dea 0x1922058c4990216 0x4cc164410b816a 0x85424c87cd0932))) (q (q (w 0x2c637686f50162 0x1bac37e8ddd01f9 0x1dec6ee877681fb 0x16442cc86eb01fa) (w 0x1b40f440fd8162 0xb2636a86cf02e7 0x1c1207ec0fd0de1 0x1bac07e872d1c4a)) (q (w 0x232a07ec0b10b32 0x133c1328501178a 0xb22211c125003a 0x14045e2872902b2) (w 0x494211875504ca 0x164426786eb01fa 0x7405885990b2e 0x9e01388fc81fb)))) (q (q (q (w 0x8622583470042 0x2cc010844f1769 0x8e40fd86cf0522 0x1e343c182af02b2) (w 0x1e1a010c4990f3e 0x12640108ddd14aa 0x295439a4021955e 0x1bac2c880210e5e)) (q (w 0x12641e4859909b6 0x3f455780b10b2e 0x8440586f68043 0x1e1a010c6f101fa) (w 0xbcc64840b18262 0x3244174801d0042 0x119c5764021803a 0xb260c78a9c81fb))) (q (q (w 0x1e043c189b30db5 0x10ae72784238ee2 0x24c5868195194d 0x5340a182c90856) (w 0xbc41ce83a5089e 0x27f412d84db115a 0x12642ca859b0a1e 0x3f455785f11922)) (q (w 0x142215c01d0042 0x37fc63a4051884e 0x15245e98ca68a43 0x1484211456b829a) (w 0x329c39181950126 0x21e42ce81430a8a 0xbc41ce83a50ad6 0x14426d863705da))))))) (q (q (q (q (q (q (w 0x8407e8c910932 0x2b7a028c42b003a 0x202430d8361166e 0x7401085f108ce) (w 0x1bdc6ff84f081fb 0x1f54188442b889e 0x10aa290c6cf0ea6 0x393c290442b961a)) (q (w 0x10ac65381950126 0x113c0a185910592 0xe741d2814d11f2 0xf2426d82ed05e2) (w 0x166437580fd155e 0x165c2f88c910932 0xba400e802100a2 0x3244179801d1922))) (q (q (w 0x296c5af4021803a 0x112c028c6eb0166 0x22fc4048265067a 0x8400e86cd0a1e) (w 0x238c36640fd9922 0x24c63a8422867b 0x63c0ca82150286 0xbc4509814d149a)) (q (w 0x7424c863505da 0x136c1d2839d04be 0x324407e833d04c2 0x143c36640fd8042) (w 0xbcc0108c9101fa 0xafa07ec01d1922 0x16442cc86eb14b6 0x2d8c3c140fd81fa)))) (q (q (q (w 0x324417980fc84c3 0xba464840fd803a 0xa8207ec01d01fa 0x252432e833d8b66) (w 0x17c412f8cd105e2 0x7401080fd1922 0x24ec1e48bda803b 0x31645204021803a)) (q (w 0x226c15240fd95f6 0x864538020874b 0x1752215c3330df1 0x1aa44d0433d867a) (w 0x148613e8a8a89b7 0x51c0c7858d0b69 0x130447189a08ad7 0x20222c6c5f1099e))) (q (q (w 0x1634233861b0a8e 0xfa437a458d8be2 0x33343b345b3887a 0x275c3b045d586e2) (w 0x18de1d785d50ee6 0x32c2354cd9909f5 0x2b8a366c11d0f66 0x33aa391c2e51912)) (q (w 0x1a4090476d80d6 0x122601184888f5b 0x28fa08dc11b0761 0x130c07e47cd8982) (w 0x1fee19583b081fb 0x187a3fecb63071d 0x9c2405c2bd17f6 0x95c642488985d2))))) (q (q (q (q (w 0xedc24e84f284af 0x3d458f81f89137 0x126444348a58376 0x22de59a854c9157) (w 0x32a45cc0f118ed 0x1a0a467c0070016 0x792470c413013e 0x115c27748fd82fa)) (q (w 0xe7e1cf8a6a89df 0x12da01cc3670071 0x2b3c3a849198d46 0x97405182e09253) (w 0x3cc0538844926f 0xf1607983c51283 0xa8c150816d104d 0xa840e888f09293))) (q (q (w 0x23c612f88d111be 0x2c6c58e814702ed 0x3a04549865c82ef 0x25661f48482929f) (w 0x1fc607280d90fe1 0x121a4b0c3b50759 0x141c3cc496787d2 0x25ee6d9858092d7)) (q (w 0x845ea895709f5 0x25ea4abc5931276 0x278a4d7c1ab0346 0x130452549b39b3e) (w 0x278e2698aca93c3 0x13fa4f7ce370df1 0x4e427e49fd978a 0x2ffc30d4a0789ae)))) (q (q (q (w 0x28963fb8d529413 0x1232203cbdb080d 0xed41d74a399436 0x29361f4843c9483) (w 0xcfe19f86cd0e7d 0x1b366ff87d50ea5 0xeca305c60b0625 0xeba3eac123086a)) (q (w 0xddc6e645d58baa 0xcb425284a3090e 0xdc435389c3066a 0xeac21e4a5387d2) (w 0x30ea53ec4870246 0xb146f34a8d84fa 0x2a5e05682669527 0x240c49388e50651))) (q (q (w 0xa146944a9d827a 0x340c5728dc8955f 0x2b6e1b8855e95a7 0x47c09080bb01a5) (w 0x2b965ec85b495c7 0x311241bc8371031 0x2bb6396873307d2 0x1c12586c1250621)) (q (w 0x4f409d86d11c16 0xc3c3a84b1b824a 0x2cde4a58754963f 0xfc00881a310a1) (w 0x2d1608e811f05aa 0x2d4e22884550d15 0x1cc25b8c26511cd 0x1a2a5cec7370fd2)))))) (q (q (q (q (q (w 0x10ea5d2c3bd0772 0x176c3144ba78666 0x12345e88490976b 0x24fc2338020976f) (w 0x364c1b8896c97a3 0xc3a5e9c6e10f2a 0x13c0fc4bdb8252 0x62402782e097bb)) (q (w 0x113c4ba404f8376 0x25d61998507174e 0x1c4a582cb050ea1 0x1d5a5f1c79b094e) (w 0x10ea5fdc7130252 0x1cea602cad11b96 0x2c7a61bc74b055e 0x3943a34b05960a))) (q (q (w 0x385c3a94b1f8eee 0x311e12582d69877 0xc6a624c20703c9 0x1532138c2c104e2) (w 0x10441fa4c4d86ca 0x17aa629c43b087a 0x17ae317862b083a 0x194262cc11705a5)) (q (w 0x316408e828f1a02 0x1c403b86519182 0x316e0c0830e98b3 0x244049804900c1) (w 0x24e0388d1e8093 0x21123fdc7fb0895 0x261e00580f3130e 0x1eb21edc91107b5)))) (q (q (q (w 0x216424b47ad825a 0x2fcc04648598926 0x4b4597436986d2 0x2f045b5812097e7) (w 0x8c03180b318fe 0xb9c63f80809783 0xa8c0118bc117da 0x482011cc8b031a)) (q (w 0x2cc1748271024a 0x974011408180c6 0x8e12f8255052e 0x2f065408bf50d51) (w 0x97c645854b0046 0x165403e829704aa 0x1f45b588a28047 0xd9430140818102))) (q (q (w 0x97c645854d064a 0x16542cd860384aa 0x166c01148a3852e 0x2242011c0811146) (w 0x32246e84081877e 0x2fb61798a5a9147 0x9c2634c6eb16be 0x8ac18d427185d2)) (q (w 0x8ae0928a6d15b2 0x1dfa63ac2971c7a 0x108430f467d8cfa 0x10e2642cc610816) (w 0x224260bc4f1182e 0x19245a94c89840e 0x32c63f887509923 0x1e0265bc22b16bd))))) (q (q (q (q (w 0x1e163c2876312ea 0x7ec4bac2d903f1 0x2d94604852b0b5a 0x1bf437c8785077e) (w 0x1bac2cc85950b36 0xa6c059822b18ea 0x209c063829717fa 0x206c4ba478584be)) (q (w 0x3ad456786d892eb 0x1bac09080690de6 0x2f0409e8125089e 0x12425e0c13d05ce) (w 0x152c5e08c09914e 0x2b9c64282db0a8a 0xb94174831b029a 0x25d406387230166))) (q (q (w 0x97412a829717fa 0x97c14d88270f0a 0x4e46bd47239112 0x1b22444cafb1352) (w 0xa5c12f8c8b0326 0x325c2d446c984aa 0x211406c876092eb 0x1b5c04881390e16)) (q (w 0xfa43ba409181a2 0xea42af843d0f2e 0x7e4422819d074e 0x34404380911b22) (w 0x21e1da811d0242 0x2460928d4914b5 0x21e2d383b5010e 0x21a3cbc3331499)))) (q (q (q (w 0x3032043c975192e 0x21c381439b8736 0x2ff414d80b30dfa 0x31c6428723003e) (w 0x322c295825d104e 0x95414b878504be 0x24a43a7401f8d92 0x21da364c75b010f)) (q (w 0x32c243bcd550a8a 0x7ec08e89298622 0xbcc0fc884514b6 0xc9c20582d905b6) (w 0x30b4354440b8c4a 0x102c4508a9f0652 0x97c00f88770b3a 0xa6c059825504ba))) (q (q (w 0x1e1401580c717fa 0x7e4138723052e 0x13fa205ca5b1b21 0xe541cf41198232) (w 0x2d7c57d8a5a873f 0x102a08cc39f0232 0x4640ce88831112 0x322c301854b0dd6)) (q (w 0x7c2cc859718d2 0x1e1412f80b30e46 0x102a08cc255052e 0x46419488a11222) (w 0x31a464586030a96 0x97c05985990b2e 0x1e1400f8255052e 0x2445af401f8e46))))))))) (q (q (q (q (q (q (q (q (w 0x322c2ca85b10dd6 0xa5c059825504be 0x2463c2801f0e46 0x18540a682f30ed5) (w 0x161c52c82f115be 0x11b445085af1012 0x1c8c00f80911056 0x7e14b82550f0a)) (q (w 0x2b7a048c14710f1 0x18cc0928b6b119a 0x1b8c5aa86dc8233 0x46409080690dbe) (w 0xf442da4069846a 0xd9c44e80370b0e 0x1a437540378336 0x10a42ec8037044a))) (q (q (w 0x5342a48ba90c3a 0x95412f823d0122 0x7c003829b0166 0xde2c88593052e) (w 0x31da034ca5f0195 0x228c028409181da 0x15240a681b70122 0x95401b8ad31916)) (q (w 0x7c14b859504be 0x1465aa8774806f 0x4662e183e90ef2 0x204431a843f11dd) (w 0x8c249897310f2 0x8e00f80f500a6 0x1874034899f06f9 0x74c0a681930c46)))) (q (q (q (w 0x97412f8023114a 0xa5c00f800704aa 0x113c5b284228047 0x5340c982230c46) (w 0xa5c01b86fd03a6 0x7c0dd81f904aa 0x2cc45a80230536 0x32c2cc82970456)) (q (w 0x66e12e801f000e 0x2ffa0dbc4250819 0x187c31181b70b36 0x97c011819b08ce) (w 0x7c00380cb052e 0x25ca011c6eb04ba 0xc443ac419b887e 0x13740cd858e836f))) (q (q (w 0x16742a288790122 0x31fc1cb83a314d6 0x267c30f861d00d2 0x32dc0114069800e) (w 0x13f2048c0b3052e 0x76c16c8069024a 0x24463f80370046 0x97c12e801f000e)) (q (w 0x7e0118e3d052e 0x1e0a011cc7f0c3d 0x34c201bcd93187a 0x1bf437d8703040e) (w 0x1c02e836280d3 0xb0c2a48c8a8123 0xa8c5438d668337 0x97c0a682c30336))))) (q (q (q (q (w 0x30020cdc01f04aa 0x3522112c1870592 0x8ae2688139178a 0x13f427f846b11b5) (w 0x3692115c9a90456 0x8743754235893e 0xb261b5891484ab 0x9642fa833d14e9)) (q (w 0x89c18d433d857a 0x69c0f24367827a 0x1e0c3d481e8872f 0x39440e98a02873f) (w 0x33241608beb0636 0x2a4c5e38cc88747 0x1ba21e8c2591a36 0x26c44c0440b9bea))) (q (q (w 0x108e16087f50636 0x137608e87cf05a5 0x33242a4c01f0545 0x94730458f8582) (w 0x16be0e88936804b 0x29c2d781c11201 0x137a0e0c00b126e 0x23c40e788bf0a4e)) (q (w 0x97c00481c1054a 0x149e3e586fc8383 0x1d3c3ad885d0ea1 0x2322d7c7570eaa) (w 0x227c5ea45b18066 0x154415145f58982 0x167451181710682 0x28045a94341818e)))) (q (q (q (w 0x180e22b84f08aa3 0x1b7a2a4c549053d 0x81c102879515ca 0x5a416185488c2b) (w 0x10a44358eb88d53 0x2432371c4fd03aa 0x10e4379472387ee 0x150e2a188108eb7)) (q (w 0x1b523b5c2071c09 0x1de64658709024e 0x17da3c2c5f10b9d 0x132456545f7864e) (w 0x1c5e00487168f97 0x25023fac4a7164d 0x2c2aa482b8016 0x2460a380908aab))) (q (q (w 0x15021d1c2710745 0xc941e44541864a 0x65e0cb856a8793 0x30121e2c00b0789) (w 0xc941ed456b885a 0x18560fd861487b7 0x29ea43bc8111471 0xb0c1518529068a)) (q (w 0xea1a2c54502d6 0xaf42fe403b8c0e 0xf6e19383da8a53 0x12aa27bc4f710d5) (w 0x18c400644ab81ea 0x2dc45d084928bfb 0x4ec27e486b8982 0x17d61fb85f49107)))))) (q (q (q (q (q (w 0x1c3a44ec36b12c1 0x19c410c48a381b6 0x388437546538ca6 0x10842c8890c8ce3) (w 0xf360ea8a2b079a 0xa7a452c13b0dd1 0x33ac3b948b5962a 0x232e3b086d90eee)) (q (w 0x236e2ed8b510df5 0x52403382c10449 0x24de0b286ea844b 0xb042a28ca70d89) (w 0x896112854580ce 0x12840e181f90b39 0x8c60d800717fa 0xa8c60080a50be2))) (q (q (w 0x5342a282c11992 0x8e03382fb05ee 0x29920e1c94f0545 0x3ea250c789027a) (w 0xb042a2850f1cba 0x30bc4b446c580ce 0x1b124a0cd6f0502 0x143c07d81650386)) (q (w 0xbec2cc814d0a8a 0x39720e1c0670582 0x746ce46c5929e 0x1b142b188e9151e) (w 0x197465383650b3a 0xb041518c010be2 0xbec0a6854500ce 0x14a22b1c0670b1e)))) (q (q (q (w 0x1b1603381490b36 0xc6c0e989410299 0x1bac0f480670582 0x35bc0a78281185e) (w 0xc6c0fd81d3029a 0x1be24a0c0670582 0x1bcc4a7c44f174e 0x64c30e85c9068a)) (q (w 0xa8c0598aa71992 0x119c160831b030e 0xd160338941115e 0x19c160884b09b9) (w 0x1bbc1a2813b024a 0xd141348548868b 0x31fa2e4c0670582 0x63453d82a10382))) (q (q (w 0x2c3c63e819b12be 0x15242e482e505c6 0xd1603382c1068a 0xbec0a681650885) (w 0xba418d802305ee 0x110e03382c1068a 0x23240548b191941 0x1bbc22182a1112a)) (q (w 0x5a4375846d00f6 0x3a0c0c6816514f6 0xbec0928023029a 0xb0418d82f705d2) (w 0x8e033834505fa 0x19c1128529105d 0xd1401182e90153 0xbec2a2814c8047))))) (q (q (q (q (w 0xd1401182f705d2 0x1c3c70f87408047 0x49417e86eb0466 0xb0417480230636) (w 0xbdc17481c300ce 0x1b140a641698046 0x6360b4822505f6 0x158c3c0814f072d)) (q (w 0x8cc3a082f70b2e 0x8c054818d0dd6 0x2a6174816903f6 0x16640b4c0230ae9) (w 0x202c626861c831b 0xb0474c80fb04f6 0x33240b4859b0152 0x2df207dc0670b1e))) (q (q (w 0xb045fe818d1036 0x166c07d83d10b1e 0x294006806702d2 0x19c1608cc90546) (w 0x19c1608cf881f7 0x143c07d816d001a 0x257a0c6c1690b36 0x2f24054818d0502)) (q (w 0x3ec033859b0582 0x3ee0b4859902d2 0x5a63818a570dd1 0x325452f8bcf1675) (w 0x2f941bf879d116a 0x326c29587710c3a 0x166437587a916b6 0x1e0c07d80670582)))) (q (q (q (w 0x63601186db00d6 0x48405988b7187d 0x19c1608e990292 0x2ae43b841c38152) (w 0x1d8c4c680d101ca 0x8c3c1806b19d6 0xbde655896c844b 0xe4c14d881b17b9)) (q (w 0xffc64a8b29111a 0x8945f28a5f05ee 0x143c3c08b930e42 0x1d8c0e183d1031a) (w 0x1dfc61e806b19d6 0x1e0c3c486db0e82 0x1c054802300ce 0x132c555418d81f6))) (q (q (w 0x2f9c318881b0652 0xb041e883ff157e 0x143c07d802300ce 0x8cc37581c3044b) (w 0x257a14dc06b031a 0xa84151827b1026 0xbe422780cb131e 0x1dbc52b870b09ea)) (q (w 0xb0414d86f919d6 0x3ec005800700ce 0x1ac054818d1b26 0x63411986eb0b32) (w 0x22345f88c308197 0x1c03382c10542 0x309c31b8d0501f6 0x8cc3758d930196))))))) (q (q (q (q (q (q (w 0x2f4a065c06b031a 0x32c0c68777184e 0x1e344eb876884f7 0x70c61382248537) (w 0x1ac065827b0536 0x63411986eb1b26 0x13d42958c788197 0x364c36f806713b2)) (q (w 0x2a437386e1031a 0x63411986eb0b32 0x1ec1cf40cb8196 0x53c01186eb0466) (w 0x19c16080cb0a92 0x5341758140831b 0x9c40c682e502ca 0xb0406585490046))) (q (q (w 0x1c7c4af40cb80ce 0x2a437581750292 0xb042a480fb000e 0x594587414180ce) (w 0x19c16085490282 0x11c43ce805a8283 0x2341af87ab0f86 0x1741b48be50072)) (q (w 0x3a640a685f303ea 0x8c5e481650502 0x1f40a080070152 0x89c18d813701f6) (w 0xe606580670582 0x35bc0fc81b50609 0x1f418d81370072 0x2a403382c1044e)))) (q (q (q (w 0xe60a080cb01f6 0x2cc09b891b0e1d 0x19c16082a30746 0x38ec182405b8e82) (w 0x16c0ba8149028e 0x50401c86eb0466 0x2a401180670196 0x21ba01cc0fb000e)) (q (w 0x29b202ec00703e2 0x49418d805d0746 0x8c03382c10072 0x49402d403981f6) (w 0x16e033858f0746 0x16c3d485971779 0x1bac11987830f12 0x166c01c80a90046))) (q (q (w 0x49470f405b8072 0x1ec06b812280bb 0x2c1c3878c210166 0x1bac119874102d6) (w 0x8c02d803902de 0x1c3c3a0805d1006 0x19c160816b160e 0x16c0b786eb0466)) (q (w 0x8e01180a90072 0x8c01c826900b5 0x8c75689228047 0x16e2ca80228073) (w 0x19a02ec13d14a1 0x19c2054c0230846 0x2a409d812500b6 0xb940cd40cb8072))))) (q (q (q (q (w 0x32c03380230c66 0x31fc0e083048197 0x18cc5f28a8d15ce 0xe4054813b0046) (w 0x32c150829f0052 0x2a8201cc0670582 0xa401180390b2a 0xb0406582a1053e)) (q (w 0x16c4a1402980ce 0x32c2c98029028e 0x8e03382c10046 0xc44014c2050d95) (w 0x170c08c88328073 0x19e66086f880b7 0x1bda054c0230de1 0x39ac4f240cb9c3a))) (q (q (w 0x4660728c4481f7 0x47c09bc0d90de9 0x5d6354814c8283 0x63620182630bad) (w 0x1bd20c3c1871299 0x2fe43be419b8232 0x70e48788e8836b 0x1e0c3c387af15dd)) (q (w 0x816058875c83e3 0x1e7a112cc370e4d 0x8ce39a8759055e 0x1bc2134cb650f3d) (w 0x38d437542718a4e 0xa0617c80ca84f7 0x2d920ecc1d911d1 0x50c1d0429b889e)))) (q (q (q (w 0xbde4c187508583 0x47a182c0d1023d 0x296444f4345874e 0x2d2424b436997aa) (w 0x2fc39843978926 0xe8e1df8758873f 0x188a1e8c37f1431 0xefc3a344239142)) (q (w 0x111c43084908887 0x1e741ff893506fe 0x149e1c3869088e3 0x10e421b8333073d) (w 0x13d41dd8ce08a8b 0x734321456389e2 0xc3c0c0862f15ea 0x10c33445758622))) (q (q (w 0x4122c7c2d305a2 0x31ec26f410586a2 0x115c63886f286a3 0xba45f644df889e) (w 0x19a60788c108b93 0xf6a338c3910fdd 0x304c44f8bc507b2 0x8c37643db9352)) (q (w 0x134c2678bde8d23 0xccc283894a8d53 0x1c2e64f8e8e8d8b 0x49e36f81270e25) (w 0xd611880350091 0x1372024c3e90231 0x2634368471f854e 0x1bb2390c11d017e)))))) (q (q (q (q (q (w 0xed4281476990fe 0x1fbe28485be8f53 0x200e3a8812d0db1 0x2c42405cdd70e59) (w 0x81c6c148138252 0x204e03d88129037 0xc3a417c3110de1 0x2d8c11948339366)) (q (w 0xcd46294861861e 0x2256094871490df 0x1ec1b887d5090d 0x1d8436287728fab) (w 0x281a45ac77b0eea 0x1a43658acf089e 0x2e5a034c7ad0dea 0x1d5c3a8844f1796))) (q (q (w 0x34452480690d92 0x24003807b0246 0x2b6437f86f3024a 0x35542958d9114b6) (w 0x5c415180b30056 0x1bac2c985130682 0xae01185970b36 0x36da034c2690f0d)) (q (w 0x5c627987b908aa 0x298a134c0091731 0x353c32143418b6e 0x144e15482ad15ee) (w 0x1ce0d2807316e5 0x156a0d2c0b91989 0x146a1c6c385071a 0x1972364c18502fa)))) (q (q (q (w 0x1fac30f45218a42 0x7645ab83028c3f 0x141c3a143038bf2 0x2ecc399465d8e8a) (w 0x1fae22b84f48f5b 0x14fa464c1a70f91 0x1564320453f8d66 0x243e19983b316e6)) (q (w 0x29ba4a0c7db0395 0x14821c2c045070a 0xcdc341494383b2 0xfbc1f28c4f0086) (w 0x2f5c1d9838d0696 0xdc45cb89c30a0e 0x25362968df287df 0x257e3ac812d0dc1))) (q (q (w 0x2b624b0cbab0de1 0x39424349738046 0x19f458b497587d2 0x221a4c0c7830f02) (w 0x3624373498f8962 0x301a4d8c6d90dca 0x370c3b949e58012 0x2ac05388f09407)) (q (w 0x29e12f89010812 0x296a1f9c41307e5 0x8f431e4a198046 0x13cc2d1862e9447) (w 0x81c3ec4a398622 0x13c43048d388fb3 0x2ec449a4609861e 0x29464ae889e949b))))) (q (q (q (q (w 0x15ee15982b50af5 0x1f4c3e48d4d19c9 0x2dcc2854a6b834e 0x190c0a286571a9a) (w 0x333c53581ff0406 0x37f45d14657834e 0x9b404c8b4494d7 0xc3c169811d041e)) (q (w 0x24fc01b4a6f8622 0x84c3ab4a75876a 0x119c2804a7b8dbe 0xc9423188bc950f) (w 0x25464a8893a917b 0x1744201c4031101 0x1b2a440c5f10f0a 0x348c3894a8d965e))) (q (q (w 0x1aac2f087ee951f 0xdcc1b886471212 0x1fbe5eb87808bc3 0x16e42f5c6c30bd5) (w 0x2d342ae82d11562 0x17aa361cb510ade 0x44414745eb9562 0x8fc18782d31527)) (q (w 0x39425b4aa18552 0x92c43f83c71a42 0x2ac42f586a30d16 0x12de550862f0716) (w 0x1b0c2dc8ddb0b51 0x10745a6855d05a2 0x15bc317838b16a2 0x16e41a989b48b73)))) (q (q (q (w 0x22442d482ad0716 0x18bc5a8841d061a 0x15641d645a98ade 0xec4008843a8b73) (w 0x11e404f83f10c8e 0xd542dc85c5122a 0x2d4420e868b069e 0x1d2c0d5856f0c5e)) (q (w 0x141c29e45b98d36 0x16942dc831d1422 0x15bc2f58ab10c5e 0xc76108820d028a) (w 0x21fc18e84b713b1 0x16a436185eb0496 0x15bc3178b51083a 0x1d2c550874b0f32))) (q (q (w 0x4740328d00863b 0x4e41ed44b78242 0x168c67d84f487b7 0x128c1f089c28a7b) (w 0x13f448188a08b47 0x12fc6a288a68b4b 0x133406a45a99a4a 0x47404d84868b73)) (q (w 0x286c24b45eb81be 0x41418746c3860a 0x416258892d14ae 0x12c61f580b714f9) (w 0x36524dac9ff16a5 0xc3a50dcb65077e 0x29f65588b5104e6 0x5be0b6816f0075)))))))) (q (q (q (q (q (q (q (w 0x1c22550c36f0d15 0xdac4894aa781b6 0x13341ef84931227 0x22ac2494aab8c9a) (w 0x1712455c91506d6 0x18ec342824707ce 0x16044f986b50d6e 0x540e681830b42)) (q (w 0x7ac0f2834f0082 0x141c2b083891832 0xf9e0808862848f 0x49427f8bc51755) (w 0x166437582070622 0x1a16378801d08c2 0x5ce0ac820902e5 0x240c37686eb0d96))) (q (q (w 0x7434280230b32 0x1be444f84651312 0x2aa474e87028d0b 0x113c34287010dfe) (w 0x119c37c846108ca 0x33a2342c5971d2e 0x184430684a319e2 0x2b6c0d08ce713ee)) (q (w 0x1ade2b787e51856 0x229c4818b930d95 0x1bb41c186b70dea 0xba438147e58046) (w 0x1bac37d87e51553 0xc423f2c7010dfa 0xbcc378820714b6 0x164c3f286fd0dd6)))) (q (q (q (w 0x227c34285150b36 0x2ae6227846708ca 0x237437681251bb9 0x1c04230879d0a72) (w 0x229c2c986fd08ce 0xac6cf453988ca 0x14e437f8905054e 0x229c4c3837d001a)) (q (w 0x1c0444f8465089e 0xae34286eb08ce 0xad425183bd0d11 0x2ed44488adb0566) (w 0xdf62b78207120a 0x3344509843f11a1 0xdf437f825f1186 0xac37a86b70dda))) (q (q (w 0x1f943788ab90e06 0x166c2c986eb0dfa 0x1c042308465089e 0x1bec44f838308ce) (w 0x28b2015c5150d0a 0x164c37e437d87fe 0x1bfa344cb510a73 0x1a242ec85db06fa)) (q (w 0x229c37784670e02 0x1a1437d802b08ca 0x21ac1ff8b128d13 0xe3a35bc46508ce) (w 0xac37786fb1082 0x1c0c35b80d10d0a 0x8243e946898d12 0x1bac03685930dfa))))) (q (q (q (q (w 0x1bbc34286fb0b36 0x227c48186cb0056 0x206a35bc4651012 0x1bbc2cd86eb034e) (w 0x1bc434286fb0056 0x1b2a35bc5390d6e 0x36b437487e587b6 0x1a1437d81a70fea)) (q (w 0x21ae4ce86e88feb 0x129c59048dd8276 0x1f940728a6e9427 0x23743788a130dd2) (w 0xac3778a3d024a 0x1bec34486f506e2 0xae35b87030d0a 0xac24c801d1d25))) (q (q (w 0x1c0c34484670e02 0x2e4c1c7402b8d6e 0x266437483db0d96 0x1c0c01586fd0ade) (w 0x1bec34486f50d6e 0x240c378402b8d0a 0x2f346378ab1003a 0x17642f286cb0d16)) (q (w 0x1eec1e183bd04e6 0x113c2b789d90c26 0x143c37d889f0706 0x119c380852d0d0a) (w 0x100a2f2c02b0df2 0x8c2e785d105d2 0x100c2ec87ba8807 0x1be42338701089e)))) (q (q (q (w 0x1c0c342802b0a1e 0x62a201c6fd0bca 0x24842fc86cb1352 0x1eec4d985d91a1e) (w 0x202420186f10c26 0x119422785e50e06 0x14b4342850f113e 0x1be423387010dfa)) (q (w 0x2ac4586418b8056 0x13dc34586f109fe 0x1c0c197880905d2 0x9cc2ed85dd1296) (w 0x119422786130f76 0x1bf4296889f0706 0x1bfc28384670e02 0x1bec01586f90316))) (q (q (w 0x68c2ae44038d0a 0xcbc345864b0ae6 0x9cc36485dd1296 0x100c37786130f76) (w 0x14b40c586ff0a0e 0x227c1c1844f0dfa 0xac37c86850df6 0x2b2a0c5c4670e02)) (q (w 0x104c31644039012 0x2c942e08245106a 0x1c0c2ed85bf0c1a 0xe0c37f85070806) (w 0x248a27bc7010df2 0x2c941578d63034e 0x12cc4528a3c8bcb 0xaac41a44b38932)))))) (q (q (q (q (q (w 0x8c31686ed0966 0x2c940c285e50de2 0x16dc1c186110c1a 0x119444f818b09ee) (w 0x1a1437d86ef089e 0x119c380802b0df2 0x1bc43fa8922830b 0x1bd400e8a3d11ba)) (q (w 0x1c0c0c285d918de 0x62c37784f70a1e 0x227c34286fb0056 0x616227846708ca) (w 0x16d415083191365 0x18342eb852b087e 0x34ec308823d054e 0xda437585d9089e))) (q (q (w 0x20242c38a3d0b2a 0x113c37784f7030a 0x143c37d889f08ca 0x119c380802b0d0a) (w 0x616230818b119a 0xa9c480843f06a1 0x176437886111b3e 0x100c2ca836905d2)) (q (w 0x227c232844f1012 0x1c0401586850a1e 0x614230818b08ce 0xd4662b8a988633) (w 0x1ec0a7830b03d1 0x399414f80b316be 0x16fc2e083df047a 0xa9c1a886ff0a0e)))) (q (q (q (w 0x1bec37c86eb0c22 0xd462ca86f10e02 0x1c041a889b30c21 0x1bac0368b6086a3) (w 0x1bb40fd822906d3 0x21a42da43838046 0x17429586cb0706 0xd4430882a70c1a)) (q (w 0x233401586f9089e 0x1a140c284610316 0x119c38083190e06 0x149446e89b280bb) (w 0x7411e86eb147a 0x31bc2e885950dea 0x17642ed86ff1242 0x61418c870300ba))) (q (q (w 0x1bec015850f0316 0xae23387010d0a 0x173c1fc801d17a9 0x17642ed86ff18de) (w 0x17628787010056 0x2f5437a83f712a1 0x1ba424c84a709f6 0x17401582e70c5a)) (q (w 0xf6401c41858e06 0x126427e84fb024a 0x1bc4375802b0c5a 0x1c0c02e81850b2a) (w 0x126451e40398b22 0x26cc187862d024a 0x1264316405d8de2 0x62e09e8c4a830b))))) (q (q (q (q (w 0x13f44418319824a 0xac02e818506a3 0xe601c86ef0e06 0x13ec5ea83f912a1) (w 0x23cc63880c880bb 0x17400e802b07fe 0xe42ec85db0dfe 0xe638087030056)) (q (w 0x740fd8cbb0b69 0x4942b686ff0622 0x1fdc1e9862f10c6 0x1c0401584990042) (w 0x1c0c01c80230de2 0x141c2be862a8193 0x83c2df84a50566 0x218c188830f0416))) (q (q (w 0x1b2c1ef86f50bb6 0xf644a883f70dfe 0x13ec5ea805d024a 0x8c37880c909fa) (w 0x167c01587010072 0x255a01cc6f90e06 0xe4015893f07a6 0x2cc0928c5c80bb)) (q (w 0x7401588f30193 0x1740108a630fee 0xe62c980390056 0xe401580c91449) (w 0x164437d83710a6e 0x2f5426086f50932 0x1bba02ec0390056 0x36407286e905e6)))) (q (q (q (w 0x289409286f5023e 0x13ec1ec86cb00d6 0xac01c805d099e 0x6161fb88768193) (w 0xed4192806b0192 0x133c27d83d90d96 0xe6015803900ba 0x1764a186a91059)) (q (w 0x212a064ccbd114d 0x84c36584dd07b6 0x1bc401c86fd0622 0x2ce415389b30417) (w 0xe0e26b84fc841f 0x1bb21e9c12514b6 0x35c153887f0416 0xf6c3748a5b17b6))) (q (q (w 0xe437e8bf30d96 0x82e37786ff0de2 0x1bc452d812d0fc9 0x100c3fe86f08807) (w 0x1bba230c0390dfa 0xc3a107c403041e 0x2f1454644659716 0xe437e8541127e)) (q (w 0x1184201820b0de2 0x107c66e420f841e 0x18b406b8103145e 0x1c0c3748311061e) (w 0x741a484c10986 0x118410784990042 0x1bbc10585b70806 0x1bc401c86fd0056))))))) (q (q (w 0x2cc52d811c8207 0x7401588f30986 0x3f452d87fc8417 0x3f637880390dfa) (w 0x1114530835b10d9 0x218c241870107be 0xe401586f501fa 0x82c37f87030932)) (w 0x1fb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289410566),(14,133605495619799),(15,1121499123834839191),(16,8486515705333084250312),(17,1581239),(18,1094477526070321287),(19,547234787291420557866320330887),(20,79169199677487),(21,15101272279),(22,599232500034174211926862971030),(26,4300385880692834866341770484220049),(27,131956428898385),(28,16175079639),(29,1035928528602734689),(36,517972787127312443),(37,6494024117452704669832),(38,517972787932651562),(39,6899915547366716153995),(40,70730203750352729691340850),(42,972895731106365619),(43,1117019163707097185),(45,599233709661055631262449590322),(46,9335174031210415136984),(47,34759827421229969580310534),(51,126449676271663),(52,9150666047623862616096),(57,463903200903553035),(60,968376736571383955),(64,563012083009724464),(67,65894353240215193989414934),(69,106114751733806),(72,6494033124651959435403),(73,213858702778383),(83,8966135553199758074039),(84,1499200),(88,1117015860943790113),(97,8966104026351018393747),(100,8966131051249733918929),(101,15033663521),(102,14362787991),(103,8929066404873044705419),(105,224852074258438),(106,990912328102273181),(115,27202970889757340920266758),(123,102265051635847),(124,131956429496412),(125,9298212975321669402716),(126,76170628665970186151002138),(129,123709488103610),(130,37782510824068377324265498),(133,1842002485707882502),(135,563016481593057309),(140,58829979664443),(141,972895722380910606),(147,1053928084376207393),(153,66524816007200),(155,14629969947),(160,119848915148814),(162,222104838832168),(169,31131758528153741401669642),(170,544992186337779753),(179,788223404620783751),(180,1134992874514546720),(183,824254950284402785),(184,123314012660899627881725981),(185,508963386433069073),(186,9187320822455069933703),(187,5111642644108036047927687804731526),(194,76472638732920611379216398),(195,100617193595030),(196,833262149740863630),(197,8301904116418536235040),(198,1094498968694907027),(200,4362289169),(203,76171219020328988810092713),(205,119853948747835),(210,391845606865551379),(215,32038452888361113923944458),(218,1135035763588563019),(219,1080969471201771552),(222,129205167022126),(224,133603213631635),(225,9335174031209676570792),(229,1058448728716075162),(231,133605830647955),(234,1139534415481405600),(236,1139547611231649965),(241,9150666050926625734753),(248,614090803521236679888703750240),(258,1117015865776078881),(261,8966131051249465294874),(266,123158188490785),(272,1121502421832769696),(274,9150449853955188408377),(277,1121520013012082833),(281,9150666030035837517881),(282,4612122917624860860448),(284,544971292731113504),(285,8486484121852985401366),(291,2515303550009019421672902249234470),(298,97318390079534),(299,968375087236817043),(301,1121529913046163637),(304,8855446014478036361248),(306,1139534415615697111),(308,1094501167717859475),(312,1080969467443666976),(315,8929061901822569136274),(317,11677204506),(319,9298280542513307254996),(320,123158255738913),(332,56628540203050),(333,119304595709984),(347,4427475312559356477480),(349,76171477315281164759916679),(351,131954280620064),(352,4543735173392142206636051317997704),(356,914299451417124962),(379,65893541281724879593799712),(385,626472924476808984062875590812),(386,10402136078),(394,131957100691503),(396,1013416029836247099),(398,614088988508747883508341940279),(400,216059672625224),(412,2170472869535577772188658445910034),(413,12027736550504988753992),(414,9187573047676252905653),(415,981886983817396246),(416,9298280541962477576307),(418,44535254351898),(424,1013430876934512699),(428,995413729243398294),(433,53198934889708114599313542),(435,1013416031379906705),(436,783682963702677521),(443,58829979664395),(445,1058469622188712090),(446,9003105603640689877051),(449,1139534415279685789),(450,32039854998553744164143110),(454,58830449418317),(455,1892398),(457,120410617782426),(459,8929210537655118545042),(461,111611974221965),(463,1035927976699158551),(464,435806883542358030672054009992),(465,1080969470195408960),(466,7932924208295196278922),(482,8080516178032161120403),(484,126458670014677),(486,76473450434699700440080544),(488,8966176086146227085451),(489,1139534415279947809),(493,123709487816849),(499,4612231017206433161243),(503,4243233078744349106190),(505,12470512455318239862802),(515,73148498570862451714842824),(516,8966135553199758000274),(517,85765866651662),(524,297140974715009540782486552628),(525,12550733981),(529,1121523865665241272),(533,15435751495),(544,9150666047630171045977),(545,1080966171660525626),(548,972895727079022663),(559,4427619445341766123592),(562,9187451394952520015904),(567,1117015867454570701),(568,8966176086696251818199),(570,1135012669683630113),(580,1089990971020664967),(586,990912328102002771),(592,9298028296396704841743),(597,986391134678147211),(600,50033617747987),(602,6510313489),(603,1751932692787806225),(618,563012082338586656),(620,73446708122085550532780070),(621,616567590146571189319584022696),(623,8966103982366392066137),(628,8043645193034236928064),(631,544988887400505424),(636,8486322008206566809616),(649,117268202845092329975832614),(656,1139547611231617196),(657,8929061902373466005673),(659,262471399174598938028843532358),(660,76473745650164369345388712),(666,47832447057934),(667,7969961796231957798986),(668,1892464),(670,2535600816102142096219029312438304),(671,15053083657681976754216),(672,75264598469620858474914005),(673,9335174025712856965339),(674,1035927975759634514),(676,1121499123901980838),(679,74962293209714411527602344),(680,240187269430943997411358597138),(682,76473192009125538680750227),(683,136349106503695),(689,1837537373954179104),(690,9150593984536695742522),(691,8855473083357954695207),(693,8043600134497370824774),(698,1747465381071036448),(701,309521584107541989300145496121),(702,33853944816841031007174696),(703,50031738871830),(705,1139544862318485724),(709,626470204061646434574234353836),(710,9335174031211086225629),(711,32038711169803042559475752),(721,563008783401017429),(722,9187491979582747443345),(724,1121528813467689120),(727,599233709661055685143686545458),(728,62871559003791606865297543),(729,981847946524409878),(732,1139531115805499549),(739,9298240005718076661856),(740,16980074529),(746,8634112172064217104398),(752,2535585957496460517387498265133062),(755,481917599077490714),(757,50032745381907),(758,112434676561689027271131220),(759,112434676557185976996626482),(762,76473450434699150415782092),(763,9335147007963584798933),(764,1139544311555612853),(766,8634067138824708964486),(768,136355885244595),(769,544988887400505376),(770,9298276039463033012434),(772,37783396411922746918314016),(773,36574175408367542557081632),(778,584378429263391017159820189743),(780,486447590205251631),(783,75264635376617605148655798),(784,1121523865060548665),(787,4612213001713177305168),(792,1053963273782313099),(793,139104932995265),(795,8634112174271494750222),(797,213856219643910),(798,563016481592983602),(799,216055242899462),(800,463924643527843887),(801,213308745809960),(802,220455571390504),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,1139531116342124698),(807,3173083187703512645638),(808,1318502717786347765770225310580742),(809,33852284366665173325643792),(810,216057524879400),(811,2535583484941518142783749515239442),(812,1013430877135569050),(813,3187015),(814,8634112156672665083962),(815,3186983),(818,3350823),(819,3186987),(820,1013430325232271517),(821,32038674240282247750041606),(823,33851841631294956146851856),(824,32946770778245046251094044),(825,131947905613856),(826,3186995),(829,3350835),(830,8634112177563386011744),(832,1819489987075629088),(833,3099395317538511470598),(835,3285347),(837,224306009833544),(838,3318099),(839,14462706768234112671750),(840,1581110),(842,3187027),(844,76171514204273410609610896),(846,508966138433773641),(848,37480131907821365445066780),(850,1824024375511933004),(851,409875400350056518),(861,481941791085092944),(864,307045703955184262902547415072),(865,986403772484026382),(866,4464630041924447559767),(867,102266997989527),(868,56631425966121),(870,1008911880117420065),(871,1080969473349263407),(881,76473598085216232627986592),(901,119859250954267),(907,1035948325248360595),(910,508963389251969098),(911,824191171227287578),(912,819734302857363482),(913,8634067138825045057740),(914,9150639005139001606187),(917,9150593984536427307062),(926,8265105217604838694970),(932,8929174493463661822102),(941,117653650423830),(948,100063276130330),(949,72544183090809514660061227),(950,62129319895057),(956,105563586428961),(962,1139547611231699154),(967,12482994203),(971,517970588104056854),(974,1094495670428688586),(977,1035933474257379361),(978,73148498570861897797746822),(980,1013430876934242385),(981,14832836817),(982,8634112154473641828406),(983,9150621011627119288416),(984,116010826260627),(985,50031738748950),(986,74961444434258654094958614),(987,1008908577555570715),(988,53332220182593),(989,544999334170386520),(990,1035947773545725979),(991,9298167937122211668057),(992,100617260548153),(993,119311240405195),(994,9335146978823103701131),(995,50031738748942),(996,463901001410535466),(997,9335169527061702992077),(998,76473487328188397346496713),(999,101167351095319),(1000,990912328974688403),(1001,481917598943272974),(1002,481935193746563098),(1003,1134960438518939680),(1004,36574175444396339576037408),(1005,1094477525801844870),(1006,224854087524358),(1007,544971292731129894),(1008,119850727235616),(1009,5369282607),(1011,118211527385238),(1012,544997684231733304),(1013,544988887064903712),(1014,6510092344),(1015,8634085085595334041626),(1016,864759304283488283),(1017,842269349062525062),(1020,10537107520),(1021,972895727078998030),(1022,127001176842272),(1023,102814874558598),(1024,1008892636516057146),(1025,981890281547448353),(1026,8486484144393913065499),(1027,3099395317540793450536),(1028,139103322218696),(1029,981886985562406939),(1030,1139534415481012378),(1031,76472860111866094232944800),(1032,139103053766856),(1033,50032141525021),(1034,9150593972441799458873),(1035,8080583716078418067488),(1036,8634058116773456642074),(1037,62126769430570),(1038,213310893555784),(1039,569508639874179046496250413171),(1040,102816619585650),(1041,126451555590243),(1042,1139547611231699122),(1043,842273747645841542),(1044,1139543211977187537),(1045,1053962721878532243),(1046,1139547611231748312),(1047,12885295136),(1048,10133700625),(1049,1116998272918495264),(1051,73148646144801838861910042),(1052,544997684231585830),(1053,1008926173768187931),(1054,1035930179346415643),(1055,1135030266030686301),(1056,58827831894042),(1057,136351858475181),(1058,1053962723422060682),(1059,8486484158686758821927),(1060,1135009373095297180),(1061,10469466139),(1062,8633918497494601515146),(1063,15436898479),(1064,1918659564040838266886),(1065,32340684347767820887670790),(1066,481917598876090382),(1067,9150639008432972570679),(1068,76170591763467142023053466),(1069,136343804387383),(1070,4243233078744281964594),(1071,8929066404872709161106),(1072,74962256118053577792282656),(1073,68727597850716),(1074,463924642386993199),(1075,563013732344274973),(1077,85770296451163),(1078,623997044361407791259945992392),(1079,102158438020456767736135687),(1080,1925166),(1081,986406529451647123),(1082,1117027414004408500),(1084,16980074664),(1085,990912328639144083),(1086,9335169527061367455956),(1087,63225878470682),(1088,76473745663672971351769270),(1090,4464575972337149952047),(1091,68727060914268),(1092,1121520015696437393),(1093,9298276039463032750258),(1094,1035946125889290374),(1095,1094495120404332698),(1096,563012083009585200),(1097,3959767069),(1098,1080949679992610849),(1099,1013431426891849943),(1100,118211594215559),(1101,53332421484576),(1102,14027415622),(1103,123709622509772),(1104,136904298930380),(1105,8264843959346414444571),(1107,123709890977992),(1108,8634112159971199967296),(1109,8080367527354459578466),(1110,9187577558973267247304),(1111,1121515067424448672),(1112,9335151511563212128465),(1113,9335151511563212128460),(1114,614088990132480248437309055066),(1115,8855486620552029077654),(1116,8080516178031825715357),(1117,106115020226720),(1118,1121529913314828501),(1119,1859759),(1120,17833685210871661313736710),(1121,138555110105300),(1122,16645005533),(1123,134156727500975),(1124,3948067134974747607087),(1125,72544035661054033051467790),(1126,132506252378321),(1127,14362534027),(1128,1094477526070509718),(1129,123709555318944),(1130,1117016417008984224),(1131,100617260679225),(1132,75264634746043277766869014),(1133,1053911040402546801),(1135,1094477526070542490),(1136,28110587807869520008265734),(1137,1974499),(1138,123709823721632),(1139,9335169527061367455961),(1140,1139547611231781084),(1141,15717659162145441464860687),(1142,126447528566823),(1143,1121530462131003561),(1144,1094477526070411414),(1145,1094495120471548054),(1146,133605831188693),(1147,1094498968963555482),(1148,136905573990569),(1149,118211594494102),(1150,256731570193645609),(1151,10133700634),(1152,1094498968359362743),(1153,1013430876196315281),(1154,563016481593032760),(1155,563003285842837578),(1156,3357685765020355543046),(1157,1121520016703504534),(1158,1053963273782313164),(1159,3948067150367910387726),(1160,1080987620124303517),(1161,61357228578518425515024411),(1162,563012083009732682),(1163,27506272503542194532073478),(1164,123313975794438577060413468),(1165,32437740740630),(1166,10470162465),(1167,563008783803703322),(1168,1099011914909311159),(1169,1974318),(1170,62129655578721),(1171,1094503367077224661),(1172,8043645175438762049563),(1173,9335169515515353694236),(1174,563003285641101341),(1175,563003285842886688),(1176,119859249938454),(1177,869291496448458889),(1178,118761685926023),(1179,100616656707630),(1180,62870636635062723996123271),(1181,1035946675981140168),(1182,75264635363109005894017224),(1183,1121520017039089872),(1184,73450914353572713774268550),(1185,1139547611231650008),(1186,47832447057946),(1187,130307229155533),(1188,6899911046515867697290),(1189,544997684231815238),(1190,36574249303445074409349167),(1191,126458400530454),(1192,1035946675981140177),(1193,1121529913046130869),(1194,128656887865482),(1196,517964540790104090),(1197,481935191867539503),(1198,1058469622188753101),(1199,1080969473349779489),(1200,12886081569),(1201,50583642390587),(1202,12175328519692197920838),(1203,517963990765748250),(1204,1425423),(1205,9150638968851158327395),(1206,5369315345),(1207,27506272503541644776325126),(1208,3357699280217485934598),(1209,15033884705),(1210,517963990765748283),(1211,47832514355250),(1212,1139544312226996437),(1213,307042983687456023622700843014),(1214,1135044011537080521),(1215,1139544312227045589),(1216,623994323983120713863026966602),(1217,563003285842821152),(1218,623996740321928747607938826396),(1219,1053962721878720659),(1220,73450914547254989904601288),(1221,12415672352),(1222,2147696657),(1223,563012083009724445),(1224,824250001340768288),(1225,409875398537773085),(1226,133605831123122),(1227,1842020078497939466),(1229,3210111812980367835146),(1230,68726658129949),(1231,16443654365),(1232,9003105606939157643476),(1233,4206335084793312657414),(1234,4206317070394803175430),(1235,1085491220019650705),(1236,123708816728209),(1237,34155512103393492074070031),(1238,186368428949510),(1239,2515296122368783587787465577086982),(1240,623996741244076763269453725712),(1241,136352328237113),(1242,15052980064444113150022),(1243,11878801440),(1244,824241199543279648),(1245,1094498968963309715),(1246,9187573047126564462797),(1247,1040449725516931207),(1248,4243165518151526072326),(1249,58830046847058),(1250,563013181514604595),(1251,95663619006496),(1252,132504036917312),(1253,3357699280767241740306),(1254,134697892724818),(1255,972895731106144394),(1256,1134973634269036594),(1257,8966171585845403492552),(1258,309517956997911143298609086504),(1259,56630687957006),(1260,563012083009781840),(1261,76473745650166570851860680),(1262,9335174027361318961352),(1263,17833685210873310782750726),(1264,626470808524578760987141374156),(1265,9335169527061703041229),(1266,8929061901823173116039),(1267,901257829432717505183217172523),(1268,3099395317538511511562),(1269,62128917282904),(1270,517973337956999259),(1271,128658296430691),(1272,136354476007629),(1273,37480832969660159670714408),(1274,544999334170198057),(1275,563013732679901276),(1276,8929206035155875692742),(1277,8194969976183617383572034726232103),(1278,1013430876665806993),(1279,6241755206),(1280,1842016232757452818),(1281,69521277867660214989611040),(1282,1378133375638200343),(1283,1139534415279661201),(1284,9187577553474769576146),(1285,37480722275694266527842353),(1286,2515318406498379772374779905572936),(1287,118761685434439),(1288,58830449516621),(1290,76171182126839184338075674),(1291,37783396492999086157078557),(1292,12282200097),(1293,4169401057653117083662),(1294,30829305680793252013359110),(1295,8486367065094702366767),(1296,76473192009122789901680778),(1297,806213060897169490),(1298,1139543211977146528),(1299,8929215044004330766538),(1300,8929282601297611768013),(1301,1085491220020101280),(1304,27506272508045244403736594),(1305,56630755123282),(1306,131945757810735),(1307,4612231007314788229152),(1308,4612194978517769265184),(1309,68727060889677),(1310,1085491220020125856),(1311,1089990971021205705),(1312,14026358798),(1313,118761684885527),(1314,981863887563653142),(1315,120960977158219),(1316,73148646149317537614151818),(1317,73148646153823890047664332),(1318,76171477315281166639186055),(1319,121510733349021),(1320,8670983144970735247570),(1321,563013182521303127),(1322,62128917282848),(1323,563003285104230429),(1324,1139544862318362829),(1325,12886179873),(1326,63227757641747),(1327,136903762043084),(1328,9298280542513307295960),(1330,138548129792015),(1331,1094495670428213395),(1332,517972787932512298),(1333,9335174031760170688684),(1334,15033565217),(1336,34760528487584460679282764),(1337,56628540211247),(1338,9187559533578634264657),(1339,138554706436188),(1340,10403111055),(1341,8633940996796946661425),(1342,123617277250579846629040160),(1343,3173083187703512686602),(1344,623997044361407791259610415304),(1345,16979919005),(1346,842273747646120104),(1347,1121520016703488160),(1348,517970588104065111),(1349,9335174031209408135340),(1351,70727916309041697023213627),(1352,130306826453197),(1353,252231819058225179),(1354,76473745663681218024734920),(1355,1089987120515678387),(1357,100065692762251),(1358,73450877631246095569395857),(1359,9335174029561080512725),(1360,1837527477477007432),(1361,112434676557185976996888658),(1362,1121530462131069129),(1363,7084252335878412132379),(1364,12953542780),(1365,5131991894917100148840745637732379),(1366,1121502421430042769),(1367,7301964596777753263759890567290920),(1368,1842034374364004401),(1369,34456489031063754745643026),(1370,1053965470992777249),(1371,62126769504303),(1373,1094493471136735379),(1374,1121529913046376658),(1376,34457669766817254566592530),(1377,409875398806396960),(1378,1094477525197996179),(1379,481939041164943371),(1380,1089990971155439762),(1382,36574175444400737622622240),(1383,517963990832963606),(1384,517963990832963654),(1386,1117012018962530509),(1387,9187568543526937108682),(1388,15033958433),(1389,59380809293866),(1390,9335174031760506552529),(1391,1139547610023592096),(1392,9298280542512569057464),(1393,1842002486312017934),(1396,9335137996364538454189),(1397,37783396502006285545832488),(1398,70730204047590304023756826),(1400,6899901992032109551670),(1401,66524815990816),(1402,563000535318700064),(1403,1747432393037717551),(1404,222657211752454),(1405,123709890822301),(1406,13429788193594314203180),(1407,1819489987075645487),(1408,102816485294234),(1409,133605831155925),(1410,981890282352754744),(1411,12953387165),(1412,35737282281489),(1413,981904030141407378),(1415,12953542824),(1416,50029926785038),(1417,1139531116342476954),(1420,986407629500252314),(1421,8301904127963743871030),(1422,1135012671227568284),(1423,1080983769819512859),(1425,8966135548799832473746),(1426,68727262240813),(1428,1094498968963571890),(1429,73450582456316567458594962),(1430,1135030261869674529),(1431,62126769307665),(1432,9187347842403029721233),(1433,517946396499173414),(1434,128107534688406),(1435,69520318722563165909467200),(1438,8670987648569556943002),(1439,118207567044679),(1440,9187451444437859106966),(1441,8855491117547673845819),(1442,32340942624701201153998866),(1443,17833574512392270791196678),(1445,8486511180284925698087),(1446,32439284441130),(1447,8634058074443668545626),(1448,68727262290027),(1449,1837521980254511180),(1451,9335174031210079281335),(1452,62129387085872),(1454,9187347842403029745809),(1455,3154378774),(1456,463901001410535438),(1457,62126769430560),(1458,62128917250080),(1459,48384350765111),(1460,9596829722),(1462,1080966175620202523),(1463,1008892084880891931),(1465,463901001343385614),(1466,62128917135374),(1467,56630687907854),(1468,8855473044873370222606),(1469,17531121683048928624328710),(1471,106115422912680),(1472,1008926176184057889),(1473,15032918049),(1474,1035945574924869696),(1475,995415378779332754),(1476,139104597278893),(1478,1135026963334570077),(1479,106114953125934),(1480,75264598406562216347639958),(1482,58829979648070),(1483,58829979648014),(1485,55919534564749182701256838),(1486,74961887138098175719964726),(1487,968374537145409671),(1490,224307956056145),(1491,56630755123222),(1493,9664208929),(1494,1013428676904624273),(1495,76170628652458287555674268),(1498,563016481593196636),(1499,8117553796211801292946),(1500,1121520016233603229),(1501,136351656189984),(1503,972895731106365586),(1505,6494042137350181625991),(1506,123709286916241),(1510,544997684567400496),(1512,9187514500331140153544),(1514,1085491220020134100),(1515,58830046847002),(1516,132505379938449),(1517,4362534941),(1520,517972787932479526),(1521,9298212941231439978587),(1523,1121514518809747640),(1524,136354474958935),(1527,599232500181689616621871988886),(1529,7583834129),(1530,131955691233424),(1531,136354475982937),(1533,1053947876390813729),(1535,1049465171511795922),(1537,968374537145081902),(1540,1013430326776103066),(1541,1080963972637270070),(1543,837769596718465051),(1544,1013430323420307610),(1546,623996742129952889802278699058),(1547,66194370657973198062354454),(1548,517972787999858726),(1550,468430991934283823),(1551,224308023345251),(1553,8855491120847081283680),(1554,1080983763846643793),(1556,1135033558256771143),(1557,563012083009732699),(1558,136903225057464),(1561,9298276032309361516649),(1562,9150598488137800417440),(1564,14462490573459618586630),(1565,123158187737121),(1568,76171477301731878473834528),(1569,9150639029324163661929),(1570,58829979664410),(1571,517946396431958042),(1572,508942495175229478),(1575,58830449500202),(1576,8265123182521163833376),(1577,102158438020456770957393938),(1578,1008911876090167328),(1580,19647221532260593261871119),(1581,35737416572960),(1583,1116992767508480032),(1584,1135041812513841332),(1585,9298249016208954138736),(1586,14315218372491477352488),(1587,9150404784419448447030),(1589,544999334170386488),(1590,6715403041492127555638),(1591,1099011914909573335),(1592,1094495120471548039),(1593,1058466323049701515),(1595,6899906535768945041562),(1597,1094477526137757831),(1598,6899911046515666509959),(1600,16322417233370934451429382),(1601,120410617364555),(1603,3154329622),(1604,4612194984014522097711),(1606,9298280542513239957673),(1607,2535600817008984088945030200721448),(1608,29319735037954828017942534),(1609,517946396499173398),(1612,1859630),(1614,828762948898177171),(1615,119857236893723),(1617,12214525975),(1618,1053928081825685531),(1619,1139547611231748280),(1620,8486484121854260568154),(1621,1008926170479853643),(1622,14362787863),(1623,8633913996085943459883),(1625,74962256266689966742175888),(1626,136352328237088),(1628,1094495120403939478),(1629,1094502817254269129),(1630,1094495120404390089),(1631,4966629423),(1632,56630687907887),(1633,47832514355238),(1635,1819518574713471015),(1642,563012083009323025),(1646,297140974715081595626671513649),(1647,98967926202513),(1648,1837537373954220104),(1649,66526963638304),(1653,508963388580306958),(1654,12080971821),(1655,10847144907794660253719),(1656,1842038771873669164),(1659,74961886966965239848558639),(1663,12470512453119216607250),(1664,213858971246598),(1667,563012083009732650),(1670,1013428674152865937),(1673,91812912316438),(1674,91819354808370),(1675,1013430325634900122),(1676,792729753094307879),(1679,213858702778378),(1680,3959832605),(1682,1121528813467697312),(1684,108807751488354105707266086),(1685,15717769847113483013971978),(1687,2029367053930761338907),(1689,2176950012070290743302),(1690,1121520017106231513),(1692,68727262158939),(1693,58827831918639),(1694,101708516966422),(1699,1121520016233693344),(1700,1121520016233332893),(1701,2515315931222764106895402796941352),(1702,222654258888719),(1704,950361788171845811),(1706,1089998668676251814),(1707,1094443435438071867),(1708,224854087524367),(1715,623997044361407791257462661287),(1718,123314861323729655803740198),(1719,12282405030),(1720,33853944816841031007215656),(1721,33853944816850376856051752),(1722,50031738871840),(1723,2398310943704054120463),(1726,101167352037399),(1728,1139534415615631505),(1733,47832447057937),(1734,76169411027718040785748122),(1735,3320675157441081655311),(1741,2147663889),(1742,9187577550176570228920),(1745,76473745663672971553325268),(1746,3579082731498989117472),(1749,136905573605465),(1752,1080983767806246939),(1753,200662080110598),(1754,25390246441301327309316143),(1755,1837521980522823709),(1756,14315218390085811142728),(1761,409863304178425888),(1763,55313890563351764820819982),(1765,981902378725490711),(1767,436899196801646618),(1769,119857237680263),(1777,53330676416541),(1778,9298212975316300472413),(1784,8633913981795178340410),(1785,4243233079294842822703),(1786,32437740740622),(1795,76171182126798501602263056),(1799,563012082338103325),(1800,837755302261776400),(1803,12885696545),(1806,10469777441),(1809,1080990361923018823),(1811,119849921806365),(1812,1117012566838542363),(1816,9298239962829606887517),(1818,3154378778),(1821,1121502421430018193),(1822,10133823520),(1828,16106922065),(1829,131947905646624),(1830,9664471073),(1833,9298276038912470909014),(1837,563016481593237611),(1842,8486470663287348846742),(1845,1135026965348057115),(1848,9298239962828600221777),(1851,9298212957725321977899),(1859,4612231016111619711064),(1860,14905478146905801613352),(1861,702630269467648091),(1866,76171477310776467701071968),(1875,1085497266528452713),(1879,50029725360142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0405982a71681 0xac431811d061e 0x229c52d86ff0de2 0x126410580fd0986) (w 0x166437d40fd8e06 0x2d8c37588870417 0xe437e84c314b6 0x83e38184990de2)) (q (w 0xd6c431827f0e01 0x1ba457d84d113f2 0x1bfc10786f501b2 0x3f438184990056) (w 0x100e261801c841f 0x2aec12f84ab0019 0x72c415425f98e2 0x1bac12f8bbf00aa))) (q (q (w 0xffc47980b316be 0x1ba452d80d90dea 0x100c01580d10206 0x30aa02ac0fd041e) (w 0x444e040fd8a0e 0x126437f8b11023a 0x20241a4802b07a6 0x1ba426086f501b2)) (q (w 0x130400e805509ae 0x61437a405580aa 0x109445941859622 0x1bac2cd859912a2) (w 0xf3c374818500f6 0xe45038bc507aa 0x15427d83b507a6 0xbcc09f41858056)))) (q (q (q (w 0x40c02a818509fa 0x82c37541038056 0x6161098b091122 0x1bec4ce87230de9) (w 0x1ba45b186eb0b32 0x1b2c1ed8bc5079e 0xe437e86f1030a 0x13ec1da81030e06)) (q (w 0x15401584fd024a 0x1be40b986ea80ab 0x8c37685970b32 0x40e01c86fd00aa) (w 0x1bec02a88911551 0xf0c01c86fd0412 0x5ce08180390dfa 0x14b41e189d91551))) (q (q (w 0x5cc375859b0df2 0x1bec02a80390dfa 0x29da081c7010206 0x229c24c8809003a) (w 0xac09e8bad09fa 0x40c365417380aa 0x152081c70102e6 0x3644c6417385d2)) (q (w 0x4ec37481250dea 0x61602a813d0d96 0x61445388311669 0x5cc015810314c2) (w 0x15409e86cb024a 0xffc18b8be6830b 0x61402a8103114e 0x720c2c185003a))))) (q (q (q (q (w 0xb145bf40c98192 0x140445780c915c2 0x40c02a802b030a 0x46c6cd410382e6) (w 0x5ce092811b80d6 0x4f436584fb076a 0x154015810309fa 0xac06483508207)) (q (w 0x61608186ef00aa 0x1bbc02a802b06a1 0x1f341ee41cb8206 0x21fa105c39d0d32) (w 0x83e37486f501b6 0x82c5d683db114e 0xac0c286ff0396 0x1bbc02a80230dda))) (q (q (w 0xc620e5c0390206 0xac0e585011772 0x72e08186ef00aa 0x202437a810f0e05) (w 0x4f437484fd114e 0xac1928bf51222 0x72c38080550072 0x1f9c68a8d54821f)) (q (w 0x234a105c35706c2 0x1b2c10583dd02e6 0x1bfc125810f178a 0x1bb408186ef0056) (w 0xe41da80550046 0x4f408d86ca8073 0xe406484fd024a 0xe61da80550056)))) (q (q (q (w 0x28fc1ef84c113a1 0x1bfc125802112a2 0x1bb408181850dde 0xe40e587010046) (w 0x8602a802b09fa 0xe6092813b0315 0x15408186ef0042 0x8401c85008043)) (q (w 0xac02a81030dde 0x126c24e881c8043 0xe60b386ea8057 0x2ccc064c1dd05a1) (w 0x92432b41038496 0x43e69d824b047e 0x2efa0b3cb290dfd 0x17fc1fc842914ce))) (q (q (w 0xbd40a68e3b1186 0x1bc417e802305f2 0xbd459841739706 0x1bc40b982f9118a) (w 0x2a4c43f41739706 0x1b1c1ac41858496 0xffc1be85d30996 0x1bbc15381850dfe)) (q (w 0xc6c01186ed05ce 0xbe417a814d0462 0x2e0c378812502e6 0x5ce37b8e1d14da) (w 0x1bfa0c2ce3b160d 0x21fc381818b9aae 0x5cc37a80e505fa 0x8c37b86ed0196)))))) (q (q (q (q (q (w 0x1b420b9cb830de2 0x8c65641cb80d6 0x13444668d488417 0x28941328a3c84bf) (w 0x13041e68a2484cb 0x934120885285eb 0x18ec3578d28862f 0xd4601086f28633)) (q (w 0x12421abc0211959 0x175c37f43598982 0xf364e986fe86fb 0xdf21e7c8c105a1) (w 0x100e1ef85050b7a 0x79c27c82090acd 0x36042d2420983d6 0xd4220fc13d15be))) (q (q (w 0x9141694429817e 0x7465d88a6888b 0x1814581891088c3 0x132e56286fe8967) (w 0x1d62134c2690dfd 0x133e3af87571cb6 0x13463ac88950621 0x137616989c50905)) (q (w 0xa82001c00310dd 0x1c7c18744f791fe 0xa061408c3a8a4b 0x1e543d08a530eed) (w 0x1b643d986d28b0f 0x310c3ca45bd9b36 0xfa42ed85be8ba7 0x12942bc86288baf)))) (q (q (q (w 0x38c1b984868af3 0x12c606f84b08bcb 0xeba2ffcb370eb1 0xaa42c746579396) (w 0x1bfa342c1810496 0x96437f43ff87fe 0x17462e886fe84b3 0x1bfa2e7c5cf0dfd)) (q (w 0x173437f46898fb6 0x99e2db82668b9b 0x1bfa206c5b70819 0xfe437f45f18be2) (w 0xfee1fd86fe87f3 0x1bfa202c4050dfd 0x17cc37f45cb8b96 0x98e13186fe8be7))) (q (q (w 0x144234cc88f0dfd 0x16dc43a45118b6e 0x9fe2db827e8d53 0x1bfa35bc9010dfd) (w 0x181437f46d191ee 0x1c7e47486fe8c0b 0x21f2391c8d10dfd 0x25fc37f47cd8b6e)) (q (w 0x17de2fb86fe8fb7 0x27e23f2c9bd0dfd 0x23d437f47e78b6e 0x1fde4ca86fe8feb) (w 0x292a404c9790dfd 0x16dc51348318b6e 0x21a62db897c906b 0x1bfa437c5b7147d))))) (q (q (q (q (w 0x16dc51448759342 0x21f62db88e690ef 0x2b5a441cb030dfd 0x2cac37f488f8b6e) (w 0x9de2db8276914b 0x2a02457cb570dfd 0x96c37f48c58b6e 0x33e2db80ce84b7)) (q (w 0x267a468c5b714c1 0x2e4437f48dd8b6e 0x209641286fe91cf 0x1bfa463c8c70dfd) (w 0x31c437f488b9116 0x23d663786fe91d3 0x1bfa47bc5b718c5 0x248437f490198f6))) (q (q (w 0x255e2db8c8c9243 0x1bfa4bccca70dfd 0x32f437f497d9646 0x265665c86fe92ff) (w 0x1bfa4ccccbb0dfd 0x254c37f45f98bf2 0x102620486fe92a7 0x394a4cec5b71acd)) (q (w 0x16dc5f7499f8b6e 0x26f62db8e949343 0x1bfa016c5b70059 0x16dc60a49899312) (w 0x148e2db8522938b 0x1bfa2a0c5410dfd 0x16dc3e549bb9376 0x12262db84888f97)))) (q (q (q (w 0x1e923a4c5b70e91 0xaec37f47a58b6e 0x1f163e286fe8577 0x1bfa061c0c30dfd) (w 0x7437f41cf839e 0x249e49386fe803b 0x1bfa3cec79d0dfd 0x16dc43644d989b2)) (q (w 0x272e2db89e290db 0x292246fc8df0dfd 0x16dc4f049d18b6e 0x101e2db840693a7) (w 0x1bfa4f0cda30dfd 0x1e1437f44db89b6 0x20b641686fe8f0b 0x1bfa2c6c58d0dfd))) (q (q (w 0x16dc63049e3952a 0x284e54e86fe93f3 0x1bfa2d7c5b70b5d 0x16dc42f48f191e2) (w 0x289e2db8ac890bf 0x1bfa371c5b70dc5 0x9437f41c18382 0xcf619e86fe804b)) (q (w 0xe5a514cabd0dfd 0x76437f43978b6e 0x148629086fe83b3 0x1bfa41bc5b7106d) (w 0x11c437f4a2d9516 0x70e0e186fe88e3 0x1bfa26fc4df0dfd 0x63437f43d187a2))))))) (q (q (q (q (q (q (w 0x220644086fe831b 0x279202dc5b700b5 0x250c37f49e58b6e 0x25064a086fe9287) (w 0x2a5a479c8f30dfd 0x187c37f45b78b6e 0x28be52686fe8c3f 0x1bfa181c3030dfd)) (q (w 0x29c37f48bd917a 0x17602e86fe814f 0x1bfa230c4610dfd 0x1343a844b38966) (w 0x129c5eb46ff8eaa 0x28fe1ff8844894f 0x1572524c5db0c1d 0x32a42ae4a4b8a0e))) (q (q (w 0x115c3bd4a4d95b6 0x2b6c3994a618ee2 0x1d145f0874294c7 0x29b61228d3a94cf) (w 0x14a2537c52d1831 0x37cc39341498292 0x1ca2294c7450e86 0x29de3aa87571be6)) (q (w 0x2a063a38b650e81 0x48a2f3c24b0bcd 0x134c2374a8b80ee 0x1234210883488df) (w 0x218c338862a89a7 0x1044b346718bb6 0xac31d80e3023e 0x2f427a84f10696)))) (q (q (q (w 0x1baa546cacf016e 0xf7c2e74a9398da 0x2a5609c8d0c8b9f 0x2a5e30182390ea5) (w 0x2a5c3728b090eb9 0x8b410f86cd0dd6 0x133424c81fb045e 0xf5c2da422d8982)) (q (w 0x1364036852b0db6 0x1e045a5877f121e 0x1472036c2830ea6 0xccc27783b51d4e) (w 0x165437581590932 0x4d427843d78b12 0x115c1eb87110eaa 0x1c0417d86eb00da))) (q (q (w 0x8b42c885950b26 0x133424c85890de6 0x287a036c8110982 0x7ec11786cd18be) (w 0x2ba42da85950dd6 0x1b44cc897f0b26 0x13342c482831022 0x73c248406d8982)) (q (w 0x2e1421b422d92fa 0xf5e3798611055e 0x1cc11f82011a55 0x34ec1868855034a) (w 0x20543c08b4b0efe 0xf5c22b873d0ea6 0x2f5226cc2830de6 0x1c041eb84d9089e))))) (q (q (q (q (w 0xffc2ca86eb038a 0x1644471822d07be 0x2e242ec82fb1012 0x1624036828305e2) (w 0x8b642d830e80db 0x16d2036c59300d9 0x27741ebc54715ba 0x7642f884c903a6)) (q (w 0x2042036c58900da 0xf5e0e9858907ae 0x87e0fd821f06d1 0x2c4a1b4c63507ad) (w 0x21fc2e180d107be 0x165437585290496 0x1764141852b0a8e 0xbc45c485930b22))) (q (q (w 0x18521ebc06d06d2 0x92c37883111a76 0x1cec58486d289b3 0x165436686eb09b2) (w 0xf5c2da8bd9119a 0x2e240e985fb0b22 0x16241b4830105e2 0x1d021b4c06d05f6)) (q (w 0xc3c092813505ea 0x4d639d8707044a 0x1c943ab88850f15 0x4d412582d11a76) (w 0xa0c2ca85910dd6 0xda418082f105f6 0x40c186406d80da 0x4d606b887e8207)))) (q (q (q (w 0x2b62036c59300d9 0x494512836985f6 0xd940e985b487af 0x1eac213846f0652) (w 0xf5c3548b890b12 0xd9428043298296 0x1f6c466854f0b6a 0x8540928589028e)) (q (w 0xca418082fb03a6 0x49413283688653 0x20a456f42658652 0x2b62194c1251a4a) (w 0x99419482650c66 0xca61f485c284cb 0x1afc3598aaf0bdd 0xaa415686450c96))) (q (q (w 0x18942cf830f06d3 0x19721ebc265038a 0x164430383d705e2 0xf5c178873a87af) (w 0xc3c39d43d785f6 0x1be2112c2f1044a 0x994141822507ae 0x201443f43d785f6)) (q (w 0x16445a78368884f 0xc3c43f82af01b6 0x9940e286250b3e 0x1b418083d7084e) (w 0x1c4a237c2fb0de2 0x164415783690a0e 0x109c2378709061e 0x714312859f07ae)))))) (q (q (q (q (q (w 0x1b417d830104ca 0xf5e40a8c54838b 0x712213caa70ea1 0x228c3b841c58b26) (w 0x36e06d877a88df 0x1c6226cc2af0c1d 0x113c30f40db81b6 0x17c428ec8e309e2)) (q (w 0x36a2f7c1d90932 0x109c23785ef0266 0xc04132806d0506 0x36e16681c505f6) (w 0x21044e48857061d 0x9942ca86eb0b22 0x11be06d842785f6 0x14743c088410dd5))) (q (q (w 0x17c416685910b2a 0x36c23781d90932 0x36e0e282650506 0xbec13282830449) (w 0x17bc3a0446f81b6 0xa0c06d846f05e2 0x76206dc1c504ca 0x3074402446f8b1a)) (q (w 0x14ac23084270de6 0x23342ca85b50dd6 0x1f6c180806d0b26 0x71406d846f0b12) (w 0x1d5410f86d480db 0x8bc0fd82650622 0x1b62c982fb00da 0x2f542a783650b69)))) (q (q (q (w 0x51c03681d3119a 0x36c23785890fb6 0x11bc1328225038a 0xbec14181c501b6) (w 0xa3c677828c80db 0x71622b87e881b7 0x59c0e780a51329 0x10742df421f914a)) (q (w 0xcc428c422587c6 0x1154484422f86a6 0xc060598dc684cb 0xeb21a9c4cf0eb9) (w 0x15bc525436586d6 0x109e1da85a687c7 0x2b32230c0e510fd 0x2792237c2af08ae))) (q (q (w 0x126452a451d818e 0x16263df87a68a9f 0x1d720ebc1d70119 0x7245bd458d8f6a) (w 0x103400e45b58ab6 0x17ee64386ea8bdf 0x104404f89ad07e9 0x1dc1998ba7087a)) (q (w 0xfd6090811d007a 0xc3c188841d19b9 0xec230acb51110e 0x12644a1461f8cae) (w 0xaf463e85488c67 0xa24189414b8296 0x131626289da8c8b 0x17c44a18a5914bd))))) (q (q (q (q (w 0x119622784648caf 0x1aa63c482e90ea5 0x47a0a5c14b02e9 0x24fa0bac07101c6) (w 0x7432b46cd978a 0x2a45d5830e8caf 0xa9c0c781950112 0x1ffc0128901029a)) (q (w 0x41c08482eb05de 0x42641b874e820f 0x1b720c7c21d1785 0x11242e241918322) (w 0x130c281421d8a32 0xfdc1e484908893 0x1cf607286f48793 0x2782111c2230dd5))) (q (q (w 0x1f5c37b474f9106 0x81c10089f28f57 0x294423847bf839a 0x4cc3cf47d787fe) (w 0x1ffe3ac87db8e6a 0x2362402c30910c1 0x1832404c0bb02ba 0x14ce2998519069a)) (q (w 0x121c01e89ff0d05 0x114c48483b30902 0xaa341c3e908b2 0x13c41dd81751a3e) (w 0xd345ca482989ea 0x1a3a273c4e70056 0xebc1d9863f0776 0x2422347c1210176)))) (q (q (q (w 0x1d6241bc45508a2 0x77c6fa485b861e 0x1c543a384d105aa 0x37d2441c759112a) (w 0x9140e3818111d6 0xb4c16a885b09a2 0x225438a8747023a 0xea427a44d18eb2)) (q (w 0x574323485b8876 0x2fc4bb8293198e 0x13465b684d0910b 0x225642a8d7703c9) (w 0x13ca451c5070f29 0x5841db833313fe 0x191c324866316a6 0x484070807710b6))) (q (q (w 0x187a331cb5f023a 0x279c627485b876a 0x159c14848a586e2 0x237a466c7350dd6) (w 0x8c0664107820e 0x17be2f78b8691b3 0xc0a471c0231635 0x97c69243038046)) (q (w 0xd60a3803484bf 0xc4a0a3c0231309 0x32b408e48eb854e 0x25fe05f843c9203) (w 0x24724c2c8630f31 0x114435049998986 0x13cc3dc89ff08aa 0x26b61d4843a8f73)))))))) (q (q (q (q (q (q (q (w 0x87a4e4c3ff0921 0x2cfc1d8418d831a 0x1fa459f883893b7 0xdc42da8c4e93bb) (w 0x143c2e689be8b6b 0x18442dd828e8b9b 0x71c55945bb855e 0x1d643b686d4937f)) (q (w 0x29746c749e78eaa 0x220a4f9c7970666 0x17642e7488396da 0x2b1a2e7c7bb1466) (w 0x90c13a4a1f86ea 0x195415985e9015e 0x57c330863f0642 0x18643168580815f))) (q (q (w 0x183c3088517082e 0x1ad440e82b30bd2 0x210404e863b02a6 0x10c16942439a76) (w 0xa1c08e427585a2 0xfc0d7432185a6 0x1bdc1138e4c8b03 0x2896098873a8bd3)) (q (w 0x2562528c1310ebd 0xefc3614a598932 0x91e1238a4a952f 0xfa425888370d4d) (w 0xc4241bc3331512 0xe1c2794105820a 0x270254cc3b7075e 0x24ba4e0c11f00ee)))) (q (q (q (w 0xeca232c49f08ca 0x1cea54ec077066e 0xaa553c75101ca 0x541a68aa98c76) (w 0x37c23e83ad075e 0x29fc3d9447d82ea 0x20a253fc1750f8e 0x2abe0ba8d1f1b72)) (q (w 0x1bba559c237028d 0x139470e82e702e6 0x2ae601086f682e7 0x277e16989df05a9) (w 0x165445f8c930965 0x5ce0b98ab88967 0x22fe3c1812b0e29 0x5ce0b9802115b1))) (q (q (w 0x1dfa55dc50f0c09 0x28943a047a38f46 0x29465288788944b 0x1e9a383c1290e0d) (w 0x2ac206431d863a 0x2af60fc86ea8157 0x10621e8c3d10019 0x34e426e860915ea)) (q (w 0x373c24f8983125e 0x13762c2871e8833 0x2bac2d384eb0c5d 0xf1c31384ee89d7) (w 0x184c158860d09d6 0x290c24144eb88ae 0x226c55744ef823a 0x37c08e45858f66))))) (q (q (q (q (w 0x10c02285608c13 0x189e12582928c27 0x280247ec18111f9 0x198a521c0b70866) (w 0x324c14980dd02fa 0x6cc3754663928a 0x250c2a1882c8367 0x20b61fa87728a87)) (q (w 0x1904149823d0805 0x2b3c3bd440382b2 0x2b16266870e957f 0x26b627a89ad0241) (w 0x25c43248c1f045d 0x16ee2dd8438845f 0x2b424b8ccad0f65 0x1db437c4a8d951a))) (q (q (w 0x28a2563c6cb0dfa 0x26b43bf4a2987f6 0xddc31d4ac9974e 0x47c0228b7686ef) (w 0xeec519805f00e2 0x13c427a80bd13fe 0x1dc2565c333174e 0x16ec55f47b78f6e)) (q (w 0x189a55fc0870b77 0x27fc5384627817e 0x29c652a83bf0666 0x2b4e22b84410f22) (w 0x2b2c3c64ad796ca 0x1b72569cad715a6 0x149a56bc7311b16 0x29541df845108aa)))) (q (q (q (w 0x2b2a293c71d0666 0x17a56ec6f30aca 0xccc03b843d13fe 0xf422a844114aa) (w 0x1e3256fc121023a 0x26d452a4ae196ca 0xefc21989b59486 0xdda56fc44115be)) (q (w 0x369401580b7017a 0x29842c6879907d2 0x1bcc22a84570aca 0xdd44f489d68057) (w 0xefc53889ff14ba 0xdde52a83330e3a 0x2b822b2c3c709e9 0x2fcc36c458d9596))) (q (q (w 0x1b3e367882e93d3 0x1a161888685061d 0x1df439c8ac30e99 0x2b0e05f8796905f) (w 0x140a572cb630d09 0x10f4227811114b2 0x140e1f4812515a2 0x1cda52cc94515d9)) (q (w 0x13aa360c7310d82 0x2d4453d44eb8a5a 0x2ba61fa879095cf 0x2d4a575cac908ae) (w 0x1dac0f44a439486 0x15fc3a1476b83d6 0x43c3ba457f8ee6 0x13cc1d3848495db)))))) (q (q (q (q (q (w 0x1c9c6718aae95df 0x139a557c89b0e96 0x1e6457dc8291a3e 0x46a581c1750e6e) (w 0x13640b1411b889e 0x1a2c330853b0bba 0x5c324863f0d66 0x247c3a244d98402)) (q (w 0x2abc3a046b38e82 0xdc42f5863a923f 0x16140ba8733103a 0x2bbc581849b19c6) (w 0x47c03b811d1136 0x2c0e43f8736955f 0xe3a583c59b138d 0x2c1c37a4b0d9c6a))) (q (q (w 0x2c560728b029627 0x16162c2845d1051 0x164c414c7fd0e8d 0x12ea583c6f5160e) (w 0x1ab428485d7044a 0x11c31d86490d3e 0x2f405b81e70fa6 0x1bac1038c87022a)) (q (w 0x121c1c387010b36 0xfa4094813112b2 0x1bcc29c86ef01ca 0x1bd428a8b0702e6) (w 0x16143d940478de2 0x2d9423e84f2870f 0x14e63fe85388977 0x175e3a581330e4d)))) (q (q (q (w 0xfca34fc4290e65 0x192440c8bd70d36 0x165c05a80bf0d3e 0x1ecc3a9807700e2) (w 0x2a439483870f8e 0x1cec5538751008e 0x1bea023c5390eba 0x165c2cd86eb0faa)) (q (w 0x5cc37986ef01ca 0x25a2023c6f5008e 0x12b427943f38b36 0x91415b469f876e) (w 0x12de68f84b6960f 0x1f6208dc11b09e9 0x10c0f547d9877e 0x34046324b1782c6))) (q (q (w 0x2f410081fd0fda 0x115c4d68e350622 0x1f7434f8b529637 0x4844d6811d00ee) (w 0x8341088c589643 0x2bda591c3110242 0xc3c05e8d010566 0x2c9e5af8e350622)) (q (w 0x4944b083d909fd 0x1d0452a87469653 0x2cc605f8b209657 0x2cd63018a550f3d) (w 0x265c59bcb530ac5 0x2c8434f80e1022e 0x1cdc09a87189673 0xf0408d41358e96))))) (q (q (q (q (w 0xf0609987388237 0x79a59dc2b50cdd 0x1c9440d4b3f840e 0x1d1a5a0c6eb0f3e) (w 0x21525a4c7410fb2 0x374103879509b2 0x338c1888a9901c2 0x145403d8b0d16be)) (q (w 0x1bac5a08b4904c2 0x2b642c985970b36 0x1a2c22d856284c3 0x36a26cc69f19c6) (w 0x33c43078b3302fe 0x2c9469d84d90cca 0x246a06dc24b0bb6 0x1a8440e8df50126))) (q (q (w 0x24c1f98a988127 0x1d645b28a5508b6 0x2a439480db0b26 0x11c23b851519c6) (w 0x1d4c3ab875d0e76 0x36e56c859704c2 0x5fe06b832117b5 0xffc03d8e490d85)) (q (w 0x98458d86f284c3 0x36c023859b0dd6 0x9862c986ef0e02 0x164c13087fd0f05) (w 0x2ec090426195b2 0x158e4ca86f287e7 0x197c0018ab702c1 0x84455886430d36)))) (q (q (q (w 0x305a001c30d041a 0x2a20b0c11d01a2 0x356408e466584c2 0x2ec08546c38242) (w 0x2844049410b8d86 0x1d645b28a5508b6 0x287c08584d90b26 0x1cec23b821f0a0a)) (q (w 0x24e67187290eae 0x1bcc22b80bf1359 0xa4a049c7290126 0x385c04947fd859e) (w 0x11c2cb80db0cca 0x24e130875d0ea6 0x1d1a06dcb630f3d 0x340457b426196c6))) (q (q (w 0x1baa332c11f0622 0x2a2558c311146a 0x22c40ea4b1b8a72 0x75626082f50dc6) (w 0x304426980ef12a9 0x134e26184ff09fa 0x24c2cb804714b6 0x2c6c371c173024a)) (q (w 0x239423983829163 0x296c2618173024a 0xed45e28e069683 0x49437e84ff040e) (w 0x2ca4096859b0dd6 0x296c26189271682 0x11c0498b1b1162 0x2eec458c0a90b2e))))))) (q (q (q (q (q (q (w 0x27243794b1b8de2 0x124c28582c89683 0x47436180d10d5a 0x8cc157831c8593) (w 0x1b8e3718b1a863b 0x113c40783df16cd 0x257a407c3830bee 0x27f40b986f30006)) (q (w 0xa3c66186ef047e 0x2fc23b8515124e 0x130c594880f063a 0x1bcc37686e314b6) (w 0x24c58d812502e6 0xe2cb88b1008e 0x1d7c3ac810f071d 0x203c001873b0eae))) (q (q (w 0x1b8c52d84c31652 0x4940b986f30dda 0x165c04988b11636 0x37c43a04003808e) (w 0x1fbc3b840478e7e 0x1dd454787808127 0x1fbe08c8b048dc7 0x1bac4f287b10f49)) (q (w 0x1b8c3f782a71c6a 0x2cc385844707be 0x259a023c047067e 0x36ca371c7711956) (w 0xec45285eb001e 0x197444d837102ea 0x1d2c3a087450e4e 0x279437547ef8e7e)))) (q (q (q (w 0x1ecc01d8d750166 0x203e3ba87810f32 0x1bac458c51d0075 0x2d7c3bd877112bf) (w 0x279401649fd8f66 0xb6225844700ae 0xf7c01681190ee1 0x226413b402d888e)) (q (w 0x226602b8009144e 0x17ac2ad8077135d 0x24c50887c7189e 0x19f43b887b71956) (w 0x27f4059802d1132 0x16442cf8625101e 0x2b243d98a60805b 0x1bc1a58aa89133))) (q (q (w 0x13d427887c715a2 0x26bc5658772935f 0xac02b89e50dd6 0x226405b80bd0166) (w 0x1b8a015c0030de6 0xc407802b0f6e 0xc01685910de6 0x1cbc4058aae8057)) (q (w 0x16443f7802b0e5a 0xae2cf86250006 0xb630980970c9d 0x16543758b5f1c6a) (w 0xec56e800f085a 0x1d1439387430cba 0x90a02bc74b0e82 0x7f442a8ce302b6))))) (q (q (q (q (w 0x2a6418887130e32 0x1ec41e80d701c2 0x38d45b780031c6a 0x15c2cf89230487) (w 0x2bda371c0030b22 0xec31d879914da 0xe0465f80070032 0x374188849306d6)) (q (w 0x2d7c71a80d101c2 0x21540ad86648fdf 0x1e043bf807b14da 0x13342ca86eb0fde) (w 0x1f2c2c880570dc6 0x2cea371c0030056 0x111444981c7131a 0x90c6f180d717b6))) (q (q (w 0x90e39b872f0e0a 0x292c15a82cf1689 0x176431c856d0fda 0x17142df824f048a) (w 0x90c266890d07be 0x1cbc39b87330f5a 0x164402b86e30e62 0x167c001802b0f96)) (q (w 0x15e099874a8057 0x1dea121c0e5155d 0xb3e14182430266 0xb3c222c1330f0d) (w 0x4cc09a42cf80ae 0x141c3c841358506 0x1714187813310ae 0x4d2371c90d07be)))) (q (q (q (w 0x15c12586e3099a 0xac2c882cf0f96 0x6740fc402b8006 0x35c495849280af) (w 0x3c327413581a2 0x1fb61ef89128dc7 0x34406b8aab0e1d 0x203e68c86ea8fdf)) (q (w 0xefc24d8a0b0c15 0x2cac5b2892519c6 0x14b43a387410e96 0x1d2c3a387430e7e) (w 0x154c01586250006 0x2cc4f281e29133 0x36c3da87370dd6 0x38d43ec8b1e8f6b))) (q (q (w 0x115c5468c248fb3 0x1bb2489c6f30fd6 0x1f6437589131162 0x24ae001802b0f6a) (w 0x4cc4d7cb150ef5 0x2772495c92b0506 0x1d243d8814f054e 0x277628e888d0f4a)) (q (w 0xfa451983330d05 0x316c0d749e5816e 0x311c11c85df038e 0x1bcc4ee872f03e2) (w 0x1bac03b80b313ca 0x1e0c3e387b302ea 0x1edc3c3877f18a2 0xc015892b0ee2)))))) (q (q (q (q (q (w 0x7c644c8553035f 0x47a44cc51d03c5 0x1a1439b492b80e2 0x29c437586f31132) (w 0x1e7c3a5879101b6 0x11dc2a9878713bb 0x27f656986f293cb 0x38d407080dd0c9d)) (q (w 0x3c45886eb16be 0x282e21682830076 0x1cc24fec8b113f9 0x116c5064a278266) (w 0xefc5b28a5519c6 0x1bac4fe8a27141b 0x154c31286fd16c6 0xac0f889e508ee))) (q (q (w 0x45c5bb41f18006 0x124c1ef836b087a 0x35c38784cd0c9a 0x21c24f2c33301a2) (w 0xac3c18a6d96c6 0x1f6437541f183e2 0x1ed448988b10fb3 0x1ed601580030506)) (q (w 0x1cd2489c9af0e95 0xb3e0f8802b059e 0x1a2c0578d1f0d85 0x14645088337103a) (w 0x141c1068211143e 0x29bc305845b0a5a 0xefc5b28a55144e 0x338c2eb81af059e)))) (q (q (q (w 0xac3da88051226 0xf9440e41af8006 0xcbc50885eb0c76 0x24c6558a1f0232) (w 0x29bc00d87810ee2 0x1e1c3bf87831296 0x19f43db87810e82 0xc01581f1035e)) (q (w 0x2d244af8adc8127 0x1bca0d7c74b0e86 0x36c375889915be 0x1bca06dc79100d2) (w 0x1e3450584411596 0x1a820d7c0db035e 0x2b843dd80ff0bba 0x115c07b838b078e))) (q (q (w 0x1bcc4e88b350fd6 0x6bc5b186eb1162 0x78c003800901b6 0xac00181f10c4a) (w 0x1a8a06dc09308ee 0x287c50884b90216 0x141c52a841702fe 0x1e643cf80690e6e)) (q (w 0x6c05740698f22 0x287c508820d0422 0xefc52a85ad1296 0x1ccc3d68a6f19c6) (w 0x141c10e40af8a5a 0x1bcc059844f0df6 0xabc237828f159a 0x289c29680af0496))))) (q (q (q (q (w 0x20142eb80690dfa 0xac0f8862501b6 0x1a604984770006 0x158402bc1fb00ad) (w 0xea41d586eb0b5a 0x53c057c06316c6 0x252c53787af023e 0x1e1c3bf87830fde)) (q (w 0x1a433e87810e82 0xc01581f10126 0x1a62ed8d388057 0x2bcc31582b51ae1) (w 0x35ca049c69f061e 0x2bcc316862b056a 0x36e2ed830f0622 0x183a0d7c02b0e05))) (q (q (w 0x1eec22d845d0af6 0x1d343a1852d0bb6 0x1e820f8c74b0e8e 0x154c3c987a7141a) (w 0x28e424f89dc859f 0x1eec3bb43e58f3e 0x1f62220cd390ee6 0x1cb2237c0031132)) (q (w 0x1a42ebc77715ca 0x110422b86f308de 0x1a600183e50bb6 0x1bf45b189fd0dd5) (w 0xb3c034847707ca 0x154c2c8800303e2 0x11742bd40698056 0x289c25482330f76)))) (q (q (q (w 0x1a42ed8a37061e 0xac00182cf07ca 0x1a637b85910aa6 0x9420f8c67b09b1) (w 0x170405081f10266 0x19742ed85bf15e6 0x1702050c74b0e9a 0x15dc2ae41f1960e)) (q (w 0x178c15b42cf8346 0xadc14181f0856f 0x22520f8c2830302 0x38406e824502a6) (w 0x1bac39288411a76 0x7c418742458f32 0x12dc33741f18622 0x2c0c15480e10c86))) (q (q (w 0x9140ed81f10e6e 0xc441878181059e 0x167c3c887990a0e 0xac03480a1035e) (w 0x24c18841f18006 0x91606e88508127 0x16543758d331081 0xad431581cd0126)) (q (w 0x3c188830f0566 0x201a15bc59f0076 0x2c943d687310a66 0x12a415782b3056a) (w 0x28dc1878093095a 0x7c42ed82b70bb6 0x1a4050859f035e 0x3382049c0030056))))))))) (q (q (q (q (q (q (q (q (w 0x29f42b780a18d3a 0x1e443cc879f110e 0x7c629e8794835f 0x1e3440385070a65) (w 0x12a40e681f11cb6 0x2bcc51b862b095a 0xc3c0c081af0bb6 0xc04987030622)) (q (w 0x201a049c0690056 0x2c940c08a110826 0xc3c4318af30a66 0x1e242ed83110b7e) (w 0x19f43c087870efe 0xc01580690126 0x68c0e6855c8057 0x34841278b4480d3))) (q (q (w 0xacc37486fb01ae 0x1baa049c30f056a 0x135c4d385950052 0xac37783110126) (w 0x24e38185910e02 0x6be44985811be9 0x21f427f856d084d 0x1ba426b8a070272)) (q (w 0x81c10686cb035e 0x1bf437c852d0426 0xc3c18882b50566 0xc04987010aa6) (w 0x30e20f8c6ef0056 0x81c32a894b0036 0x1be42838a6f00d2 0xacc15a86fb0dfa)))) (q (q (q (w 0x7c418783110266 0xc04987010dde 0x36c38040938e06 0x36e2a9859f0126) (w 0x1bcc29982250d15 0x1be402a85070c96 0x18ac1c881cd0df6 0xc3c43181810566)) (q (w 0x36c38085db0622 0x36e04980030056 0x1eec0a286a50de5 0x73437e86f900aa) (w 0x604159862b0722 0x176c188830f10c6 0xc06d802b0e02 0x2a9a015c6f10126))) (q (q (w 0x19343f680d10926 0x2a9c06b8709099a 0x2952049c73b01a2 0x30d206dc3bf08fa) (w 0xf6c09c8bc511ca 0x1cf437741cd89ae 0x248c660879083e3 0x93e1b5871c844b)) (q (w 0x1e1c0e6876d0dc9 0x1bcc112879f049e 0x133432689c907f6 0x1e9c09a871906d6) (w 0x4d606b80d10f22 0x272408b83df0eb5 0xacc24c86650922 0x3c26f830f09e2))))) (q (q (q (q (w 0x3442ca803b0dd6 0x93e09986ec844b 0x93a15bc3df1465 0x19343874225844a) (w 0x1304562424f86b2 0xdac033892287cb 0xffc37983e50926 0xac0018225049e)) (q (w 0x4d438180d701a2 0xc01581f10dde 0x126452a871480cf 0x8961ff89c90c9a) (w 0x8ca213c16f0545 0x199437584270d82 0x107430882a70566 0xf7c21b834b0d42))) (q (q (w 0x45c05f80bd0922 0x305c24c838b0166 0x1bcc22b87eb0c06 0x4d406b8477044a) (w 0xac0f880d10dde 0x1dfa09ac0670006 0x734563422593ca 0xfec001884b044a)) (q (w 0x93c01583ff0de6 0x1bbc09a80d101ae 0xfd2033c06703e2 0x1c0a09acb77022e) (w 0x31c01d406780ce 0x8961cc88b2839b 0x158a127c1cd1329 0x19421a5c0b3017e)))) (q (q (q (w 0xc440388211041a 0x10762ca827a8733 0x10de3968c450e65 0x110608f807b10e1) (w 0x8f4189805705ad 0x109c0b78b9f054e 0x47c0318ab90076 0x38d4375811d0166)) (q (w 0x19c37787010006 0x5be4c5842680af 0x1dc408c84310b9d 0x143c3c087830efe) (w 0xad40af883885af 0x1bf437c8c6b0666 0xc038863f0cc2 0x47405b80bd0506))) (q (q (w 0x17dc43a85d9023e 0x38d4375816f05ae 0x47405984410a1e 0xac00180570de6) (w 0x19c3778701083a 0x1ddc2c2873480af 0x1cc41c38772856b 0xad608e82b5141a)) (q (w 0xe6439a84290f05 0x1bb408e811f0022 0xf7c099843685af 0x474059826912fa) (w 0xad448085530a1e 0xac001805705ae 0x19c3778701083a 0xa9c30840578e06)))))) (q (q (q (q (q (w 0x23d42ec87011cca 0x23cc22784410a1e 0xad608e80b307fe 0x2f141d68aa10dbd) (w 0x116422984fb076a 0x19241998a33089e 0x47c4c680710df2 0x5be0b7896885af)) (q (w 0x57c5d282110b59 0x18fc41c84530cc2 0x1c419985cf0c92 0x1e0c03d877f0f5e) (w 0x26a4370415f8506 0x10c44868bb70b9e 0x263416b86f907be 0x143c05b811f0022))) (q (q (w 0x5bc0af85f70982 0x110428789bb0e02 0x2dc08f80110166 0x47420e82b50de6) (w 0x19c01580030e06 0x11c202bcbbb00ae 0x2d9452a844f0932 0x60405b89be80cf)) (q (w 0x47416a82d3061e 0x1fc375415f8622 0x7c429286ee80ff 0x24bc22784ee82df) (w 0x5bc41941f1893e 0x18ec24c857482df 0x11404b80bd0926 0x11dc09a83f506d6)))) (q (q (q (w 0x353434042b581a2 0xe141d942d595e6 0xdfc55d42d793ae 0xdfe38c800d098e) (w 0x31c1bf824f1571 0x30c4ca86991392 0xb5a061c0d107fe 0xccc08b824f817a)) (q (w 0x154c3c3879115d6 0x2d4a1bfc0dd08ee 0x1a7c5198117132e 0xf7c3c3879115d6) (w 0xdfc28786d10c0a 0x1bcc07080d108ee 0xdfe31280d70186 0x124c09ac36b0269))) (q (q (w 0x1e4438c837f0986 0x30c37980d108ee 0x1dfa1bfc62501ae 0x5121c2c3f515d6) (w 0x19dc12982d1038e 0xe1405e80050c8e 0xc3c15983110302 0x37407084770506)) (q (w 0x35c061837f0de6 0xfd437c42538c4a 0xe143e7858e870b 0xe1e18782a70302) (w 0x20f43c684c30591 0x190a164c47707ea 0x34040b2825919da 0x2cc05e82a30542))))) (q (q (q (q (w 0x1bac2ca83870592 0xc440c08477164e 0x94c18782b3054e 0x35c06186f306fe) (w 0x5bc01586250006 0x1baa061c0570dde 0x1e742cc836b197e 0x3dc527832b0a1e)) (q (w 0x223447d844d145e 0x189408e80b3132a 0x57c37940f787fe 0xa0c37780c301ee) (w 0x5bc02b802b0006 0x48404e8d8e8057 0xac4194057851e 0x2bbc3e3402b8de2))) (q (q (w 0x124c09a86f28187 0x35c38484c30fae 0x3de23b873b01a2 0x4d61ff88fb1311) (w 0x12c43cb80bd0d05 0xaa0afca890666 0x1e5c3bd416f95b2 0x1e5c33842538f22)) (q (w 0x94c22c84530f7a 0x8ec22783831cd6 0x1bcc09281110e16 0x94e0b981310252) (w 0x140c20b811510b5 0x25643cb84b11512 0x1bcc3c8877b0666 0xc37c425982e6)))) (q (q (q (w 0xdfe0af86f48593 0x9640b986f30592 0xc015816f04a6 0x2e9c22c891684a7) (w 0x2ddc08a807700e2 0xe1e0b986f3090e 0x28cc21e84591461 0x1294251838708f2)) (q (w 0x5cc37983330962 0xdb435285ec884f 0x1aac241848507c2 0x28ca1b6c6870d7e) (w 0x27fc1c386a508f2 0x1bcc19986ab06da 0x27fc1c3436d82e6 0x1bcc1998bd706e2))) (q (q (w 0xe2c2d3438782e6 0x4c41c438b8ae2 0x11642178123122e 0x26ac1d643e18862) (w 0x10be199848716ee 0xccc5bb847f0879 0x2f411789d6886f 0xe1c5d38373022a)) (q (w 0x8be0b986f307d6 0x12642278483090a 0x25841ec89a70a02 0x16b21f5ca5b024a) (w 0x113c1da87e90616 0x49426b838309fe 0xdb428643838a5a 0xe0c614894b070e))))))) (q (q (q (q (q (q (w 0x5cc37986fd0a5a 0xfac37e436d94b6 0x5bc16487010f1e 0x8ba1c1c02b04a6) (w 0x1bcc51d837307c2 0x1214241852d02e6 0x1c043c783eb06da 0xac129816f0592)) (q (w 0xdb421383830006 0x94c0b7878f07d6 0xc01582c90e02 0x113c22440038dea) (w 0xf7c1fd8439178a 0x49406881110922 0x8be26181730de6 0xf7c224889d0919))) (q (q (w 0x130c21d843d089e 0x123422782b684a7 0x2ddc1da836b0892 0xccc129811513ae) (w 0x130c0b986f3024a 0xac0b78a5b0592 0x22a42ff40038006 0xe00186f08057)) (q (w 0x12e20b7c41708bd 0xc4a129c6a31532 0x260c3a642b78422 0x1da21b6c73f0593) (w 0xab415b437381ca 0xe0e03b83f2856f 0x18ec0d68337197d 0x22940e486b50cce)))) (q (q (q (w 0x158444d81750ab6 0x19743a283710bd6 0x39429241c98e86 0x167c31285910392) (w 0x24ec1ef8906870f 0x1e5c09086f3074e 0xf86497844f1306 0xd1c207800f1211)) (q (w 0x24ec2258537080e 0x1bcc05e883687d7 0x37c1f080b307d6 0xeec22789c10682) (w 0x1d3424f8983125e 0xaf412b43418e86 0xd04072841c84af 0x1d121c3c003070e))) (q (q (w 0x1ec5bb83710b22 0x143c3a743e18e86 0x369424c89430b06 0x1bac32b86f307c2) (w 0x2b021f0c5f10b2a 0x270c06f86eb1982 0x1d14359859506e2 0x24bc1db83bb0b22)) (q (w 0x1d0c3a6849f1306 0xf8438143bb87c2 0x14e41c383bb0316 0x9a20c5c6f50006) (w 0x98443840c5818a 0xe1c6ba8870870f 0x17ac0ba863a8777 0x13cc1b884e7066e))))) (q (q (q (q (w 0x110c3a284f5172a 0x2a7c3f343e18e86 0x29fa1a3c349068e 0x1ecc05987a5012a) (w 0x14741f08283085a 0x14e41dd83e1138e 0x2d4c56843eb8316 0x4405b899b0c92)) (q (w 0x1f1c6e7849b0082 0x3946d289750f66 0xcc45684387870e 0x19243458b5315c2) (w 0x126c0208011016e 0x25d43d987c71b9e 0xe1c1f080e51b4a 0x62c29c83eb0de6))) (q (q (w 0x1df41a386a08663 0xc3c2958620868f 0xd1a1c3c9d916a2 0xc28e804701fe) (w 0x1bcc22a8376808f 0x141c5088387008e 0x2d8c3758a6d0eea 0x13d4279844f082e)) (q (w 0xcc43b98c250eee 0x11e0c580030a72 0xcc626e8a5f1285 0xefc3d98a4316c9) (w 0x369424e82350f42 0xeee0c583ba868f 0xb0c0b2843f0545 0xf864a181c30f0a)))) (q (q (q (w 0x1bac379801d0592 0x110c3a282610d76 0xb26287833d0e86 0x1c0c24f8a551685) (w 0xb24287833d07c2 0xb24072827b003a 0xfae3a7894284f7 0x1bcc6d28499068e)) (q (w 0xeec28782c904f6 0x11c0c580030a72 0x1cfa023c6f70dea 0x21fc39c418b8682) (w 0x101a13dc0e503e2 0x111c22f8a9f0692 0x47437980b30593 0x2514227841706da))) (q (q (w 0x110c06d889b14aa 0x1cfc3a387271502 0xd2448443418c0e 0x103420383ad012a) (w 0x2a7c22584470656 0x1bf41df8b65089e 0x3942c88aef0936 0x44059800304f6)) (q (w 0x99213dc7b30f8e 0x259c2c68451016e 0x39413d80110de6 0xd042eb87b30f8e) (w 0x11c29c80030b22 0x18cc3a642658aa6 0x2d944c184f3089e 0x9ee39f87470886)))))) (q (q (q (q (q (w 0x4439c83990f41 0x3943d987c70832 0x25c400e83310657 0xe643fd433184f6) (w 0x2ec22780b31b96 0x1cb43bb84f51646 0x164413d8331184a 0x996023800304ca)) (q (w 0x1cfc0e486250315 0x1bd41b9859f0006 0x117c297821c8317 0x28440598dcb017e) (w 0x2c8c283844f082e 0x175c27a84f30496 0x1dcc612872d0eee 0x181c0c5834106e6))) (q (q (w 0x99402385390006 0x24bc67f89068317 0x72621686570e9a 0xccc05f8b530875) (w 0x192434b81c90de6 0x226c0ba8383000a 0x1c9c3a283710bd6 0x5d457d41c98e86)) (q (w 0x7c43cd873901f6 0x39428788810f66 0xfac41740fb8392 0x1bcc11a8da50932) (w 0x143c0e480fb046b 0x220419540fb8dea 0x8d407d827b0a1e 0x72607d827b0a1e)))) (q (q (q (w 0x18546e588810ef9 0x1cb43bb87751646 0x62c07d827b0392 0xc30382650a1e) (w 0x11e37b80470a72 0x3ee2668df50e29 0x1c420c5cb390f41 0x262c31141c99bea)) (q (w 0x20442348547046b 0x6432742658006 0x374249836b197e 0x38d45af80d101c2) (w 0x1bbc141842d04ca 0x13c2132c5950dd6 0xcc624c832b96a6 0x2ddc3c5816310a9))) (q (q (w 0x1984198849306d6 0x2f410089970c7e 0x2a6406880e101ba 0x1bcc71a8b5f0622) (w 0x1bac03d859104ca 0x99637782830b2a 0xd061fb84631275 0x37405986e3103d)) (q (w 0x1bac71a8b5f01c2 0xa0c21687170b2a 0xd1e02385390dde 0x123a1b6cb370f25) (w 0x2f841b5814f0e92 0xdb41998b7705ae 0x3443ee832b0932 0x47c05980b7017a))))) (q (q (q (q (w 0xb5e23b8a990242 0xea41958a5d0c91 0x1c403b84f3076e 0x2c8408b852486e7) (w 0x2d4c56543a98f26 0x27fc52e8649075b 0x1c41b983a90666 0x2dda16bc2d700ee)) (q (w 0xdb424c8373948e 0xb5c379432b8656 0x11c3778265068e 0x13340e442658a72) (w 0x2a0c0b281f88393 0x166077849300b2 0x50a077c2c30a45 0x262c4d0405980b2))) (q (q (w 0x392a0b2c1210166 0x16404841f98932 0x16fc28386df19be 0x18c45c483df0bb2) (w 0x7e40068599029a 0x1c5c0a4816500c6 0x14e413286f90236 0xc077851d008e)) (q (w 0x113c5078be080b3 0x24652a84f10f2a 0xcbc0c18273100d 0xc3c25482cf0b7e) (w 0x141c5f08c190622 0x2d92077c7950f42 0x24407783bf13b6 0x9dc2cc83df029e)))) (q (q (q (w 0x2a6409080b3111a 0x19b2048c51d0e2e 0x14940c082171a02 0x141c188830f059e) (w 0x1c0a077c7950f42 0x2d9422786fb070e 0x166408d80ef077e 0x76c02c809100ee)) (q (w 0x14e413286ef0df2 0x9945588003008e 0x24650d812080b3 0x47c05e87dd0759) (w 0x1ee2077ca990242 0x13441d680ff076e 0x1ee20b2c33314ba 0xccc0b283bf02e2))) (q (q (w 0x59434f83ac82cb 0x3bc03b80710c92 0x1bcc37c833314ba 0x11dc13286ef00b2) (w 0x1e1202cc539008e 0x23a42fe40ef909e 0x2f9a0b2c499089e 0xf4428781670d8e)) (q (w 0xe4c2718a4f018e 0x22f40628491132a 0x592077c3ff01de 0xffc5b28a5500ce) (w 0x3bc068852482cb 0x14e406281650e8e 0xc02380590b2a 0x27fc05b855081df)))))))) (q (q (q (q (q (q (w 0xfd44da8b64816f 0x1d0c3a384430666 0xdac07d849283f3 0x47c5bc80d10316) (w 0x2dc1fa418b8122 0x12644a183a90666 0xefc5b28a55089e 0x1bcc0fc818b0dfa)) (q (w 0x165429c847701de 0x2de001804700b2 0x1ec1828e3d1329 0x70c161897881df) (w 0xc0c4f182ff0a8e 0x16440e4850f124e 0x70c19883728387 0x1f74195818b1532))) (q (q (w 0x2d7c54c80d1017a 0x1bbc07786f31c6a 0xc05b86eb00f6 0x1bdc02380590a72) (w 0x15e02b811c80b3 0x141c187806906d1 0x92c69d86fa80d3 0x165437585910dda)) (q (w 0xedc0b840b78dde 0x1c44f9864900be 0xe0c22a8a5d087a 0xccc05f8535128a) (w 0x17e3a187271596 0x3be12580bf0cc5 0x192205bc059016d 0x297405e87dd1256)))) (q (q (q (w 0xccc34f8b2116a6 0x3bc39887391596 0x20a202fc6f300be 0x1f7408f4171816e) (w 0x1a3a0c5c3830732 0x38406e80fb148e 0x38d403d820701a2 0x14542cd86eb0622)) (q (w 0x1640b886ed085a 0x1bba07dc047016e 0x3ec37986ed01de 0xf7c4e640ef80b2) (w 0x70e49d88ad01f7 0x34042b385131665 0xe0c1888e35040e 0x85e20b82528393))) (q (q (w 0x2d9452a83990316 0xc42129c38302fe 0x94c3c6879500d2 0x181c0e486eb0b32) (w 0x1a6001862508ee 0xf7c4598a910c71 0x7262e085c50bb2 0x2dc37680690ddd)) (q (w 0x1a60778059008e 0x912077c0590dd9 0x9d415682a9038e 0xc4418782d110fe) (w 0x5c4122c24b0706 0xd0446240ef81de 0x113c52a816f0692 0x1d3454087470d3e))))) (q (q (q (q (w 0x1bb4122842d0c0e 0x1a4077805f02e3 0x1640238003016e 0x1a65af838e80bf) (w 0x1a205bc17d1439 0x2eb445340ef8852 0x3bc376417d89fa 0x34471a40ef8046)) (q (w 0x94e0688d16848b 0x1b620bec13d02f9 0x6163d9833f030a 0x9962f881d914d5) (w 0x9de52280850309 0x2cc22383df0335 0x113c3d586f48337 0x9dc2cb86fb0336))) (q (q (w 0x3bc00e82650dde 0x182444d8c908337 0xf439f89ad0706 0x48408e82770f6e) (w 0x3bc0cd86f3017e 0x2c4c48f873e8337 0x66c077802300d2 0x118437a419b8d22)) (q (w 0x66e34886ef0336 0xde2077c0ef0ded 0x384349868f1a76 0x1ec71a8a990fba) (w 0x11dc28a824b071e 0x1bbc05d80b5017e 0x3be03480ef0336 0x66c4ca80d11619)))) (q (q (q (w 0x2cc05f86f301de 0x115c0b0406980d2 0x37405b829281df 0x186205bc24b1926) (w 0x66e3a087891846 0xae2034c0690d21 0x26942b042658cfe 0x17a418d4277834e)) (q (w 0xa3c15382b9824a 0x8c37680bf0496 0x53216bc1730de6 0xa0616382c50502) (w 0x1702162cb4703cd 0x1f4c162850904e6 0x5443ee86ad0192 0x44c06e862702ae))) (q (q (w 0x14541258c87051e 0x1bcc01186ed017e 0x326377806902e6 0x1bac03482d70ddd) (w 0x34d42d242738192 0xed41d842c582fa 0x6c21d844f0a02 0x44c0708627016e)) (q (w 0x1bcc05f812510fe 0xb5e01186ed02e6 0xbfe27f88e507b9 0x32416b43059332) (w 0x1bbc28a806904e6 0x191c35689fa8193 0xb4406e87dd033e 0x92c43f8d3b04ea)))))) (q (q (q (q (q (w 0x92c05f828f02ae 0x1bb40b986f30c4e 0x55c1e742738046 0x79c42a817b03fe) (w 0x5ee0d3811301c2 0x39458f8aed1cd5 0x8c37682fd05af 0xdbc228881c8657)) (q (w 0xf7c0cd832d16ce 0x1a6c24b850b18a6 0x34043ee836b0d5a 0x37442a815704ee) (w 0x2fc068811301c2 0x11dc0b986f30df6 0x5cc37980bf190e 0x13340bd88be8337))) (q (q (w 0x55c13b836b0926 0x44c07080dd10aa 0x66c643827781a2 0x1bac06480bf0a2a) (w 0x1bb40b986f30df6 0x321a0cdc02300d2 0x5cc37980bf05ae 0x321c195870a85af)) (q (w 0x8c37680bf0336 0x1bac03481730de6 0x1bbc2c9859b0b2e 0x1bf40bd81268337) (w 0x4942fd80d11822 0x1bac0b986f3017e 0x321c0878ca4824f 0x130426186fd0e06)))) (q (q (q (w 0x32405f81271426 0x5cc379819b0dd6 0x32601180690dda 0xbf4093c70b190d) (w 0x2fc37580c905ae 0x1a40b986f30dda 0x164c2cb859b0046 0x341c39c40698dde)) (q (w 0x1eb43998735195e 0x5ee1258d3a8193 0xbf438240c98192 0x66e011807b1bea) (w 0x2b8452a807b042d 0x2d2c2b381590216 0x179c69780d701c2 0x18940d3819b0496))) (q (q (w 0x8c03486fb0192 0x56431340c988ee 0x5cc37986ed04e6 0x202c420419b8046) (w 0x211c69742178046 0x85c12585e712b6 0x1a4011819b0192 0x2402064c6fb034e)) (q (w 0x43c3c9419b81a2 0x7fc460829284e7 0x9cc46481590406 0x2d3413242d781c2) (w 0x23346a680ef11fa 0x8c18482d70f06 0x37405f86fb034e 0x1bac29a8075128a))))) (q (q (q (q (w 0x80c0ff88c084cb 0x5641498b6d03ff 0x99417e87111192 0x14d448d80e100ea) (w 0x1bec34880bf128a 0x1bac064821f0de6 0x80e03480230a1e 0x69c5b982730f19)) (q (w 0x994089884084cb 0x9da132c0230dda 0x321c0d3811316e6 0x80c37680bf04ca) (w 0x143c011821f0de6 0x1bac06486fb00d2 0x1bac10b86fa8193 0x7c43bb42038192))) (q (q (w 0x1d40ff42178f42 0x23240ac8b731a5e 0x69c3de80e1163e 0x1bec03482031082) (w 0x1be2064c0c90dd6 0x10541f841ff80d2 0x141c101c5c50b82 0x2ec3ee869b03fe)) (q (w 0x92c06e80e5017e 0x15cc0d18a4a84cb 0x2dc28385c1198e 0x324c14980130c8e) (w 0x3840ed82650242 0x1205bc24b01ba 0x10541f886971012 0x17142e088850bb2)))) (q (q (q (w 0x1e844e28507059e 0x1a412580b70f1a 0x2de06e80e101ca 0x37605f80e507e9) (w 0x2dc10f86f303fe 0x32437d850f0046 0x295205bc0690d22 0x20e471441a399c2)) (q (w 0x4840328015030a 0x68c3ee80bb02ba 0x2c7c735856f0d3a 0x1bdc37d80b70f7a) (w 0x80a032c0690d22 0x6ac00286971046 0x11dc10f824b188e 0x1e4a05bc6f30046))) (w 0xc2c77303e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644571322),(2,220453289410566),(14,121510666362994),(15,1121499123834839191),(16,1843415),(17,1581239),(18,842273745229897842),(19,547234787291420557866320330887),(20,79169199677487),(21,594281949503797019321320390720),(22,32342381623869034075447302),(26,524949448326762066995364200593),(27,131956428898385),(28,765704855117422638),(29,1035928528602734689),(35,8265123235306244939808),(36,517972787127312443),(37,6494024117452704669832),(38,517972787932651562),(39,6899915547366716153995),(40,70730203750352729691340850),(42,15101255872),(43,27202971015873524589101078),(44,8265006138417197096992),(45,70730646931578211273465906),(46,9335174024612942643314),(47,67706930285876297370968096),(50,5111761502069503387464474126712859),(51,71032472544600348429131808),(52,15503728826),(54,139104395567159),(57,463903200903553035),(60,968376736571383955),(63,79724190687278),(64,563012083009724464),(67,65894353240215193989414934),(69,106114751733806),(72,508960090045546510),(73,626455695180450689506892840987),(80,123315045795676741641707613),(83,8338910223695779127410),(84,1499200),(85,981901281160552563),(87,3367159800997658825167833433112591),(88,1117015860943790113),(91,2564893349482249539859191838075096873593618438),(97,3579082731497109848090),(98,1035946124077326450),(100,72544183262016678439272507),(101,15033663521),(102,14362787991),(103,6899902034917157068915),(105,224852074258438),(106,990912328102273181),(109,4169401059855965618203),(110,34458186280141722512261147),(115,27202970889757340920266758),(119,8080218893171848118294),(123,39050636460618497901435045540094279707),(124,131956429496412),(125,134704335315042),(126,4612203994514123972699),(129,4243043903368327520303),(130,4612122903327518466074),(131,842273747042017394),(132,70730204191747825176412186),(133,1842004686878801930),(135,4612194984013112729647),(140,58829979664443),(141,118204009807889),(147,981886983817519126),(153,66524816007200),(154,71032878418063697518968946),(155,14629969947),(160,119848915148814),(162,222104838832168),(163,76171477090079192420450460),(164,9335174029561080242357),(165,1121499123834781831),(169,31131758528153741401669642),(170,544992186337779753),(175,544998783743385687),(176,8080110801832988901398),(178,66196621381440867765329952),(179,1017933926738837618),(180,1134992874514546720),(183,4427637461389677264968),(184,23021427557448230117070932510198994192757783273504),(185,1761313),(186,6107168779),(187,5111642644108036047927687804731526),(189,517972784979566639),(190,1013430327178698897),(191,292766415063351325),(194,623991301078208245865556213786),(195,100617193595030),(196,833262149740863630),(197,15089945594790393864224),(198,8338914727844826472562),(199,6457139642003507781767),(200,1035907085978050586),(203,76171219020328988810092713),(205,117659959255072),(209,15053106176229332549664),(210,391845606865551379),(215,262461121903008507499534090269),(217,102815948431406),(218,1135035763588563019),(219,1080969471201771552),(222,129205167022126),(224,102816619323506),(225,616566683599771424287074705506),(226,4464621029226963460152),(228,626470204061646435667772457010),(229,100065222246415),(230,8486470648441726771297),(231,124255217016946),(234,9335106467319594090611),(235,7674638263315078430856),(236,1139547609687761010),(241,9150666050926625734753),(248,7932662954980949622810),(252,4868347813513729083301504024526880),(255,12953534566),(257,102158474949975365736874002),(258,1117015865776078881),(260,72544035498885957049204750),(261,14362877975),(263,981870488391737399),(266,123158188490785),(267,623994323392757287936051118106),(270,534855082268629758326092873778),(271,8338914727845095194738),(272,1121502421832769696),(273,97318121644078),(274,76473561182727483963441355),(277,1121520013012082833),(278,136343804370976),(279,68010157734372039601692699),(281,9150666030035837517881),(282,1121523865060122656),(284,544971292731113504),(285,8486484121852985401366),(289,74962034712041969504706592),(290,10402258976),(291,307043890308155370335036063782),(295,2150190460839210843339838615339022),(297,1013430325634899995),(298,97318390079534),(299,1121514516997644435),(300,614087781022193141393991671834),(301,1121520564580032626),(303,1121528813467205789),(304,8855274860649296289824),(305,102816350888050),(307,819754100241612915),(308,1035946121862733938),(312,1080969467443666976),(314,3959832587),(317,616566683156914402996974469152),(319,9298280537014675341427),(320,9187487461139175440417),(332,56628540203050),(333,119304595709984),(346,542255520345181084968041054235),(347,508942495712092192),(348,1008912431752536097),(349,76171477238698530349047922),(351,131954280620064),(352,4543735173392142206636051317997704),(354,9187491979032991629457),(356,189339823388929322416183521679520417871207261880877132),(359,563008783870550061),(362,4464404825654161457167),(378,1139543211977171104),(379,65893541281724879593799712),(383,8855450586256713711760),(384,55310754540297489769226254),(385,76473745587108477003858034),(386,72543851198111399099367457),(394,131957100691503),(395,284758549830683712087677796358),(396,2434166482140455973135272902737926),(398,41875712499088503712552542970529128503),(400,265743717787500570),(404,522480784801194034),(412,2170472869535577772188658445910034),(413,12027736550504988753992),(414,9187496482082192269426),(418,44535254351898),(421,986372988440338455),(424,1843286),(425,76171477301774764259303488),(427,15100985367),(428,1139534415481421978),(433,53198934889708114599313542),(434,13623754822),(435,1013416031379906705),(443,2332756910002239523494862858551328),(445,1058469622188712090),(446,124258908258418),(447,981851246938611799),(449,3691249671),(450,8486015733747775963158),(453,508965588745035853),(454,58830449418317),(455,1892398),(457,120410617782426),(459,8080637785666051260531),(461,111611974221965),(463,1035927976699158551),(464,435806883542358030672054009992),(465,1080969470195408960),(466,7932924208295196278922),(470,123314676815753222789103648),(480,9297978736459637071904),(482,8080516178032161120403),(484,1035948325248606362),(486,8634089656823047585906),(489,1139534415279947809),(491,9150593972441799458848),(493,123709487816849),(496,5132066192175863080629072192462962),(497,4612203994514123972650),(498,1139532216457232412),(499,4612231017206433161243),(503,4243233078744349106190),(506,4206321569051258912790),(508,118211795902578),(509,120410819158130),(511,120410953375858),(513,3800421137985172791318),(514,120410684416114),(515,69521278381151396816289907),(516,8338910223695174844530),(517,85765866651662),(518,981901281160478835),(525,12550733981),(527,1139547610023469201),(529,1121523865665241272),(532,15099944983),(533,15435751495),(535,34155954843267858300485658),(539,3800439154580826275854),(546,9150593919657389252640),(562,9187041551993199403040),(570,1135012669683630113),(580,981902925864427635),(586,990912328102002771),(592,9298028296396704841743),(595,563008783400542234),(597,986391134678147211),(600,6107619347),(601,41875712461943048351753476432619560982),(602,6510313489),(605,4169401059855361638427),(610,626472924366164547869290889416),(613,842266599142613106),(615,76171182126824892633342016),(617,70730462468694952895553651),(618,563012082338586656),(620,1837537375564865568),(621,616562451916671906465533198450),(627,14315155339691296514137),(628,8043645193034236928064),(629,309521583996816496009446613025),(635,828762948695752730),(636,8486322008206566809616),(641,68009751716821545016410145),(648,15436898419),(649,117268202845092329975832614),(656,1139547609419317362),(658,824194469896388634),(659,279806489213181907632351010848),(660,579425458483194323611368767535),(665,544999333499256905),(666,47832447057934),(667,7969961796231957798986),(671,15053083657681976754216),(672,75264487744117670493724786),(673,9335174024612539990130),(674,1035927975759634514),(676,1121499123901980838),(679,121503618965536),(682,76473192009125538680750227),(683,136349106503695),(690,508960090112991264),(691,8855473083357954695207),(693,8043600134497370824774),(700,563013732679770189),(702,33853944816841031007174696),(703,8486484160886587383830),(707,76171182126839185881825367),(708,9298276029016866521177),(709,626470204061646434574234353836),(710,72544035197118946243960864),(711,32038711169803042559475752),(721,563008783401017429),(724,1121528813467689120),(727,579425459663930101848791842866),(728,62871559003791606865297543),(729,981847946524409878),(730,264948790447220592726694248454),(731,950359589014364275),(732,1139531115805499549),(733,614084150185865115193510912022),(734,981886983012089878),(739,9298240005718076661856),(740,16980074529),(741,134704335839346),(742,70730536237639808068935794),(744,134155586650226),(745,9150666053128802877545),(746,8634112172064217104398),(752,2535585957496460517387498265133062),(754,6107578379),(757,50032745381907),(759,995415378645115026),(760,139104933027954),(761,136905641074802),(762,76473450434699150415782092),(763,9335133493865563725938),(764,1139534962821079154),(765,11677155350),(768,136355885244595),(770,9298276030116244635762),(777,58830448975883),(778,37783359595007339110342688),(780,486447590205251631),(783,3357699280767576850446),(787,517961789863288870),(795,8634112174271494750222),(797,213856219643910),(798,563016481592983602),(800,463924643527843887),(801,213308745809960),(802,2398324453952643661847),(803,222652312666118),(804,224851335921670),(805,224853617901608),(807,3173083187703512645638),(808,1318502717786347765770225310580742),(809,33852284366665173325643792),(812,1013430877135569050),(813,3187015),(814,8634112156672665083962),(815,3186983),(819,3186987),(820,1013430325232271517),(821,32038674240282247750041606),(823,33851841631294956146851856),(825,131947905613856),(826,3186995),(830,8634112177563386011744),(834,34760528316430630261211168),(836,842271545871089778),(837,224306009833544),(838,3318099),(840,1581110),(842,3187027),(846,508966138433773641),(847,68725986926624),(848,37480131907821365445066780),(851,409875400350056518),(852,1008909129190473792),(859,1017928977057505394),(861,481941791085092944),(865,224854087565334),(866,4464630041924447559767),(868,56631425966121),(870,9187491979584224264337),(871,1080969473349247008),(895,69521278273011672465014826),(899,837755296960430113),(901,119859250954267),(911,1139547610761887858),(912,819734302857363482),(913,842273746773524594),(917,9150593984536427307062),(926,14630215707),(949,72544183090809514525769742),(950,62129319895057),(956,105563586428961),(962,1139547610090717298),(971,517970588104056854),(977,1035951072483262497),(978,69521278376613707965841523),(980,1013430876934242385),(982,8634112154473641828406),(983,9150621011627119288416),(984,116010826260627),(990,1035947773545725979),(991,37480722140570882396266543),(992,100617260548153),(993,119311240405195),(994,9334894775044410531954),(996,463901001410535466),(997,9335169526510470668403),(998,9335169523761758765171),(1000,990912328974688403),(1002,481935193746563098),(1005,9150666024533581373472),(1006,224854087524358),(1007,544971292731129894),(1008,119850727235616),(1009,5369282607),(1010,9187491979034468393074),(1011,8043753311868605218931),(1016,864759304283488283),(1017,842269349062525062),(1018,124259646742642),(1019,124259109585010),(1020,10537107520),(1022,2176963522319282823190),(1023,9150666030035837517856),(1024,1008892636516057146),(1025,981890281547448353),(1030,1139534415481012378),(1031,792727002435403815),(1032,139103053766856),(1033,50032141525021),(1034,9150593972441799458873),(1035,8080583716078418067488),(1036,8634058116773456642074),(1037,62126769430570),(1038,213310893555784),(1040,102816619585650),(1041,126451555590243),(1042,1139547610090455154),(1043,842273747645841542),(1045,1053962721878532243),(1046,69521277921717156292329494),(1048,70730278001254219290083443),(1049,1116998272918495264),(1050,8117553798412569755763),(1052,544997684231585830),(1053,1008926173768187931),(1054,1035930179346415643),(1055,1135030266030686301),(1057,136351858475181),(1058,1053962723422060682),(1060,1135009373095297180),(1062,8633918497494601515146),(1065,32340684347767820887670790),(1066,481917598876090382),(1067,9150639008432972570679),(1068,76170591763467142023053466),(1070,4243233078744281964594),(1071,6899902032168378056819),(1072,74962256118053577792282656),(1073,68727597850716),(1074,463924642386993199),(1075,563013732344274973),(1076,1135044009322422387),(1077,85770296451163),(1078,623997044287575774020696080499),(1079,981902930294153331),(1080,1925166),(1081,986406529451647123),(1082,9003029041347177382002),(1083,8670983144970533838963),(1084,16980074664),(1085,990912328639144083),(1087,63225878470682),(1088,76473745587105728426328178),(1089,8855301948774091194415),(1090,289709102242615255323354742794),(1091,68727060914268),(1092,1121520015696437393),(1093,9298276030114096889970),(1094,1035946125889290374),(1095,9187491979034602586227),(1096,563012083009585200),(1097,3959767069),(1098,264938815628590130272194052114),(1099,1013431426891849943),(1101,53332421484576),(1103,123709622509772),(1104,136904298930380),(1105,8855491060922825105507),(1107,123709890977992),(1108,8634112159971199967296),(1109,8080367527354459578466),(1110,9187577558973267247304),(1111,9335174021861613166706),(1113,9335151511563212128460),(1114,614088990132480248437309055066),(1115,8855486620552029077654),(1116,8080516178031825715357),(1117,106115020226720),(1119,1080987066341130273),(1121,138555110105300),(1122,623997044287575771271648575603),(1123,134152365400178),(1124,3948067134974747607087),(1125,72544035661054033051467790),(1127,14362534027),(1128,9298280537015010918515),(1129,123709555318944),(1130,1117016417008984224),(1131,100617260679225),(1132,14362878103),(1133,1053911040402546801),(1134,16443482227),(1135,842273747041992818),(1136,28110587807869520008265734),(1137,1013416029835452470),(1138,123709823721632),(1139,75263971167721363864731762),(1140,986407080079450226),(1141,101709188038688),(1142,126447528566823),(1143,1121530462131003561),(1144,842273745968218226),(1147,9298239943588489093232),(1148,136905573990569),(1150,31339235852329),(1151,10133700634),(1152,117659958247450),(1153,1013430876196315281),(1154,563016481593032760),(1157,1121520016703504534),(1158,1053963273782313164),(1159,3948067150367910387726),(1160,1080987620124303517),(1162,563012083009732682),(1163,27506272503542194532073478),(1164,123313975794438577060413468),(1166,10470162465),(1168,1099002566443196530),(1169,1974318),(1170,62129655578721),(1172,8043645175438762049563),(1174,563003285641101341),(1175,563003285842886688),(1176,119859249938454),(1177,869291496448458889),(1178,118761685926023),(1179,100616656707630),(1180,62870636635062723996123271),(1182,75264635363109005894017224),(1183,1121520017039089872),(1184,71031291772857637833588850),(1185,1139547609688113266),(1186,47832447057946),(1187,130307229155533),(1188,6899911046515867697290),(1189,544997684231815238),(1190,36574249303445074409349167),(1191,126458400530454),(1192,1035946675981140177),(1193,1121520564311597170),(1194,128656887865482),(1195,9298280536463375671411),(1196,517964540790104090),(1198,1058469622188753101),(1200,12886081569),(1201,50583642390587),(1202,12175328519692197920838),(1203,517963990765748250),(1204,1425423),(1205,9150638968851158327395),(1206,5369315345),(1207,27506272503541644776325126),(1209,15033884705),(1211,47832514355250),(1213,307042983687456023622700843014),(1214,8338874179505261527154),(1215,47834259308599),(1216,623994323983120713863026966602),(1217,563003285842821152),(1218,9150638971599937421404),(1219,1053962721878720659),(1221,12415672352),(1222,2147696657),(1223,563012083009724445),(1224,824250001340768288),(1225,409875398537773085),(1226,986406526230118514),(1228,1013431426891251745),(1229,3210111812980367835146),(1230,623997044287575753677247668339),(1231,9298276023512664342614),(1233,4206335084793312657414),(1235,1085491220019650705),(1236,123708816728209),(1240,623996741244076763269453725712),(1241,136352328237113),(1243,11878801440),(1244,824241199543279648),(1245,1017933924591100018),(1246,76171477229708371712434272),(1249,58830046847058),(1250,623996742056138889702935494706),(1252,990912328974418034),(1253,9335169526510873321587),(1255,972895731106144394),(1256,70730241085215083955568755),(1257,626468390340871114055342456947),(1258,309517956997911143298609086504),(1263,2176963524518440288262),(1264,76473745587107379573063794),(1267,8855473088857660645440),(1268,981863891188006977),(1269,62128917282904),(1270,517973337956999259),(1271,128658296430691),(1272,136354476007629),(1274,544999334170198057),(1275,563013732679901276),(1276,1135041810433212531),(1280,1842016232757452818),(1281,69521277867660214989611040),(1282,1378133375638200343),(1284,9187577553474769576146),(1286,37481165029084381049528352),(1288,58830449516621),(1289,70730462473201303516487794),(1290,76171182126839184338075674),(1291,37783396492999086157078557),(1292,12282200097),(1296,76473192009122789901680778),(1297,806213060897169490),(1298,1008911882129981473),(1299,8486321995565874290720),(1300,1121520566727778418),(1301,1085491220020101280),(1302,9335174016363585175666),(1303,76171477238713925323776114),(1305,56630755123282),(1306,131945757810735),(1310,1085491220020125856),(1311,8634062633022300176498),(1312,14026358798),(1316,563016481593163832),(1317,517973337956999210),(1318,8486484121854327742506),(1320,1135030264285593633),(1321,563013182521303127),(1322,62128917282848),(1323,563003285104230429),(1324,70730204047590304023576602),(1325,12886179873),(1327,136903762043084),(1328,9150593986729276547159),(1329,8633895941007986835498),(1330,138548129792015),(1331,70730646787462470421659686),(1332,517972787932512298),(1335,4464630041924447559718),(1336,284760365101215244221382582304),(1337,56628540211247),(1338,9187559533578634264657),(1339,579425458704555252495883436079),(1340,10403111055),(1341,8633940996796946661425),(1346,842273747646120104),(1347,1121520016703488160),(1349,1745010695),(1353,6715177854913420378158),(1354,123709554925713),(1355,8080619722335448203278),(1356,53331481591822),(1357,100065692762251),(1358,6912819207),(1359,9335174029561080512725),(1361,112434676557185976996888658),(1362,1121530462131069129),(1363,981890284365807643),(1366,1121502421430042769),(1369,623996742092847706079396855953),(1370,1053965470992777249),(1371,62126769504303),(1372,1761376),(1374,792727004046802990),(1375,5030577388247358108008081149845526),(1377,517970588104056887),(1380,8486511128607275089942),(1383,517963990832963606),(1386,1117012018962530509),(1387,8486322008210258190368),(1388,15033958433),(1389,59380809293866),(1392,8855473039376483287072),(1393,1842002486312017934),(1395,70729244645767184791773233),(1396,614087777147908495059185827862),(1399,3579082731495297859599),(1400,6899901992032109551670),(1401,66524815990816),(1402,563000535318700064),(1403,1747432393037717551),(1404,222657211752454),(1406,13429788193594314203180),(1407,1819489987075645487),(1408,102816485294234),(1412,35737282281489),(1413,981904030141407378),(1415,12953542824),(1416,50029926785038),(1419,5963280979563838061115823297224710),(1420,986407629500252314),(1422,1135012671227568284),(1425,4169256927073422016534),(1430,1135030261869674529),(1431,62126769307665),(1432,4612122915423958523936),(1438,8670987648569556943002),(1439,508942495175229454),(1440,990912324880449622),(1445,8486511180284925698087),(1448,68727262290027),(1449,1837521980254511180),(1452,62129387085872),(1454,9187347842403029745809),(1455,3154378774),(1456,463901001410535438),(1457,62126769430560),(1458,62128917250080),(1460,9596829722),(1462,1080966175620202523),(1465,463901001343385614),(1466,62128917135374),(1469,17531121683048928624328710),(1472,1008926176184057889),(1474,1035945574924869696),(1475,995415378779332754),(1478,1135026963334570077),(1479,106114953125934),(1482,58829979648070),(1483,58829979648014),(1485,55919534564749182701256838),(1486,74961887138098175719964726),(1491,56630755123222),(1495,76170628652458287555674268),(1498,563016481593196636),(1500,1121520016233603229),(1506,123709286916241),(1510,544997684567400496),(1512,9187514500331140153544),(1520,517972787932479526),(1521,9298212941231439978587),(1523,1121514518809747640),(1524,136354474958935),(1530,131955691233424),(1531,136354475982937),(1533,1053947876390813729),(1535,1049465171511795922),(1537,968374537145081902),(1540,1013430326776103066),(1541,1080963972637270070),(1543,837769596718465051),(1548,517972787999858726),(1556,1135033558256771143),(1557,563012083009732699),(1558,136903225057464),(1561,9298276032309361516649),(1568,76171477301731878473834528),(1572,508942495175229478),(1587,9150404784419448447030),(1593,1058466323049701515),(1595,6899906535768945041562),(1598,6899911046515666509959),(1600,16322417233370934451429382),(1601,120410617364555),(1603,3154329622),(1604,4612194984014522097711),(1607,2535600817008984088945030200721448),(1612,1859630),(1614,828762948898177171),(1615,119857236893723),(1617,12214525975),(1621,1008926170479853643),(1622,14362787863),(1625,74962256266689966742175888),(1626,136352328237088),(1631,4966629423),(1632,56630687907887),(1633,47832514355238),(1642,563012083009323025),(1649,66526963638304),(1653,508963388580306958),(1659,74961886966965239848558639),(1664,213858971246598),(1673,91812912316438),(1675,1013430325634900122),(1676,792729753094307879),(1679,213858702778378),(1684,108807751488354105707266086),(1689,2176950012070290743302),(1693,58827831918639),(1694,101708516966422),(1699,1121520016233693344),(1700,1121520016233332893),(1701,2515315931222764106895402796941352),(1702,222654258888719),(1704,950361788171845811),(1718,123314861323729655803740198),(1719,12282405030),(1726,101167352037399),(1734,76169411027718040785748122),(1741,2147663889),(1742,9187577550176570228920),(1749,136905573605465),(1752,1080983767806246939),(1754,25390246441301327309316143),(1755,1837521980522823709),(1761,409863304178425888),(1767,436899196801646618),(1769,119857237680263),(1778,9298212975316300472413),(1785,4243233079294842822703),(1786,32437740740622),(1799,563012082338103325),(1800,837755302261776400),(1809,1080990361923018823),(1811,119849921806365),(1816,9298239962829606887517),(1818,3154378778),(1821,1121502421430018193),(1829,131947905646624),(1837,563016481593237611),(1842,8486470663287348846742),(1848,9298239962828600221777),(1851,9298212957725321977899),(1859,4612231016111619711064),(1860,14905478146905801613352),(1861,702630269467648091),(1879,50029725360142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157a0d1c6490345 0x1a740d18041007e 0x1bec381811f0ade 0x47405d80b50dee) (w 0x2ec05b8185042e 0x251408e86f3016a 0x1bdc37d850f00ca 0x20f2020c0690d22)) (q (w 0x1242032c06905fa 0x141c2e283df0a9e 0x37437941ab8496 0x34401181ab043e) (w 0x37417e8b6c81bb 0x196034850f00ca 0x19603282fd0e15 0xe2c3248db70d41))) (q (q (w 0x1c4671852d08b6 0x4643bd8b6514aa 0x374121877681bb 0x9a4440897d07be) (w 0x2ec05b86f910fe 0x47c37980b3016a 0x18940328945023a 0x143c01186910082)) (q (w 0x10637b86fb00d2 0x19615c83090501 0xae415381c50e02 0x1be437e81730de6) (w 0x1a406480410dee 0x48400a88388083 0x10205bc0bb02ba 0x2dd437e40c98b32)))) (q (q (q (w 0x2a643ee869306f2 0x154c07081170176 0x1bac0208b5f08ee 0x3243758e350192) (w 0x10606486eb0fc2 0x38d4068834b16bd 0x10602086f681bb 0x1a420aec45d0ac9)) (q (w 0x1ff45b940418082 0x44c0ff81ab82b2 0x1bac37686f3017e 0x8c02081730192) (w 0x7fe05f8c86838b 0x1bcc06486eb038a 0x8c02086ed02e6 0x2fc08981aa8083))) (q (q (w 0x1bca064c1730de6 0x277a0e2c17309d6 0xa440d289a30d92 0x1d403786f902b2) (w 0x90e2ca8040842f 0x45c1a58b730ee5 0x5ec0728b5f01a2 0x1bac71a8069034e)) (q (w 0x164437d82430d22 0x5ec37542658082 0x8c37686fb0486 0xb3a121c0410b22) (w 0x19b435682190a16 0xbf468087dd0f26 0x215441e815102ae 0xc2408980c903ce))))) (q (q (q (q (w 0x1a401181a70dda 0x1bec2ca86eb190e 0x1bcc05f80410b3e 0x4bc01186ed02e6) (w 0x2e9a020c24304ca 0x2fc03286f917ee 0x8c37681730de6 0x1bb406486f8825f)) (q (w 0x1a409786eb0046 0x85c091421984ca 0x1bb40b986f3017e 0x4bc37582190046) (w 0x1a412180410aa6 0x10637786f704ca 0x126439f81f91681 0x1d1c5b28a5501b6))) (q (q (w 0xf8c123412f81a2 0xa4c03a831683f3 0xce40fc42178242 0x299c298824d0482) (w 0x1d0c0ac85290526 0x19aa0fcc7450e4e 0x2dcc5b08043038e 0x86605a80bb022e)) (q (w 0x1c408f804516e9 0x90e214804080e3 0x472132c0230dda 0x1a4439e82698486) (w 0x328c09a86f284e7 0x2d7c43841358166 0xa061c286f284ef 0x1bba13bc26504ed)))) (q (q (q (w 0x253c0be427384e6 0x1bb437980bf0082 0xae6034802302e6 0xb5e092899909f9) (w 0x10e41ef895d0609 0x10415c82d7089e 0x1bb437980bf024a 0x1644011827702e6)) (q (w 0x120c4b789628573 0x12c41a484991516 0x1bd465982ff01ca 0x1bcc05f812511aa) (w 0x2e9c2bf42d782e6 0xbfe05f8a95089e 0x1ef421b80c90e7d 0x1664375807b0246))) (q (q (w 0x1bcc05f80690572 0x8c13b86ed02e6 0x90c129811c8193 0x94e01180410dda) (w 0x9de1628227028d 0x1ac708813d101a 0x10408e812101a2 0x94c03480c90b3a)) (q (w 0x113c1538b9c8573 0x72c0be82c506ce 0x1cd438288e31bea 0x94c15c82430e4e) (w 0x3242ce80230082 0xf7c2a2424380d2 0x13f4075844f12fa 0x143c2618d1709a6)))))) (q (q (q (q (q (w 0x10401180c900d2 0x90c0b986f3024a 0x1304472858a81d7 0xd9c13b884311aa) (w 0x104011817d058a 0x49403480c90b3a 0x2474075824302e6 0xf32075c24301d6)) (q (w 0x28f44728a2b09a6 0x104075813b0986 0x8a40a342438192 0x10a4607811e828f) (w 0x51c3758b5f00f6 0x8c07585a905ea 0x38420a3c2430082 0x1c9a114c11d1b36))) (q (q (w 0x4f4114842911c6 0x90c0208023028e 0x16a417a8ab2828f 0x90c0a38125123a) (w 0x24c2075c04101d6 0x8c07583db195a 0x9942de41478082 0x12ca0a3c0eb028e)) (q (w 0xd9c1ef82a705fa 0x113c37585450dde 0x3ac1158a9505fe 0x1bcc05f80690276) (w 0x8c376814702e6 0x6ac3de42438082 0x6ae37585fb00f6 0x21fc5fa822109b5)))) (q (q (q (w 0x1bd416b80e51772 0x90c37781ab05f2 0x51c0b986f3017e 0x8c28786ed0276) (w 0x32403480eb0082 0x51c3858268828f 0x6ae01186ed01d6 0x212414881d11a31)) (q (w 0x25a41b38227054e 0x1bcc05f812300c6 0x8c37681730e16 0x12c1d041d18082) (w 0x9f416581950312 0x1bac1b3822705f6 0x4940e8841f024e 0x1bcc05f812300c6))) (q (q (w 0x5cc07581470e16 0x10401181ab0dda 0x12e0a381ab123a 0x135c0cb827d0595) (w 0xf6411b89a70636 0x49e09d825f0046 0x1bcc08984370f79 0x1ec491411382e6)) (q (w 0x1bd408981478246 0x1bb421481270b7a 0x10401180c900d2 0x9ca020c04b01d6) (w 0x2fc0a3406981d6 0x1a40b986f30dda 0x104385804b0046 0x2fdc27a404181d6))))) (q (q (q (q (w 0x1a65fb8b648097 0xcea025c0370095 0x10f2064c4e70cb6 0x6944d180c10806) (w 0x564199864100e6 0x2fdc33940738aa6 0x44e52b870281d7 0x1e1201bc03702d1)) (q (w 0x1582093c8251aa2 0x51e2e283df1906 0x1baa01ac0350299 0xf0c5ca4197844e) (w 0x1e843738c290efa 0x5b60b686ea8357 0x1baa0ddc1bb0dd5 0x7cc37541d183ee))) (q (q (w 0x20e0ed808283e7 0x1baa03ec07d0dd5 0x7bc37541f583ea 0x7b60f686ea83df) (w 0x1baa0fbc21b0dd5 0x76c51040cf819e 0x89e5cd86ea8437 0x1baa0c4c1890dd5)) (q (w 0x76c4264237918e 0x94e1d286ea8487 0x1baa132c9490dd5 0xf14375417782ee) (w 0x9ce0ed855484d3 0x1baa0edc1db130d 0x12ac375404f809e 0xae61b386ea84ef)))) (q (q (q (w 0x1baa162c9410dd5 0x1fcc37542d78f8a 0x63e0c786ea85eb 0x1baa17dc3e10dd5) (w 0x884375406580ca 0xbf60b986f28443 0x27aa0c4c1890595 0x235401a42cb8932)) (q (w 0x1040014035978a 0xc1602086f085ff 0x34ca18bc04115b1 0x14d431389450026) (w 0x25844d48a5a8657 0xa4a196c3d31142 0x98439d43318852 0x4431d42618082))) (q (q (w 0x5645b081a50526 0xb440cf8d4b0c86 0x2adc15682a904ea 0x67e12582fd040e) (w 0x1bbc2a986850609 0x1bc03a865085a3 0xb4402082be80df 0x8aa168c317057f)) (q (w 0x8ac4b041398272 0xcee0928a5b0673 0x21b219fc04100a9 0x8ac369434190d2) (w 0xd1e0928707025a 0x12f41a5cbc50ef1 0x22846a384fd0986 0x5cc092804110ee))))))) (q (q (q (q (q (q (w 0x8ac07289e886cf 0xd1c1b3887f041e 0xc1417f82d10dfa 0x9d431d420f824a) (w 0x144c14981a50182 0x83e10782be834b 0x9ec4a280670de5 0xbfc3a08747025e)) (q (w 0x268c6b64067841e 0x2c8c3c683830d86 0xa1c142832101c2 0x604154858f0492) (w 0x154c097c30f0622 0xc1410782ff0c0e 0x370c3bb406780ce 0x1bbc18280dd16c6))) (q (q (w 0x1d52033c20f00ce 0x474097804101ee 0x181c2a98283026a 0x1bbc033820f05fe) (w 0xc3c39e832081bb 0x37606e86ef060a 0x19c06e842916bd 0x1d7c1d182f680cf)) (q (w 0x3de1158a5a81bb 0x21c437780730df1 0x1644107806705fa 0x1d7c24f80c280cf) (w 0x1043a98751154e 0x30e05f83f480e7 0x1d02033c59700cd 0x2894020873b00be)))) (q (q (q (w 0x3743a9412f8082 0x4d66e1877081bb 0x1a4c345834d12c9 0x42e038810a841f) (w 0x13f45fa87c3111d 0x9d6261822b1a92 0x21fa13dc3250989 0x1043ab88a90126)) (q (w 0x19f40e4409380ce 0x24c02f817f07ca 0x19c097824b0082 0x42c0508a54850f) (w 0x1d7c3ac87570ade 0x2462050c7550ea6 0x62c2e2836f0826 0x1e0c33e89810c5e))) (q (q (w 0x5c40bf85c70f12 0x19c12584770506 0x4bc14380a105fe 0x1e0a085c04100ce) (w 0x10402f80bf1646 0x284342810b0de6 0x19c020812f050e 0x104023809280bf)) (q (w 0x11c0394093825e 0x10402f812f0126 0x2214070887e808f 0x1704167824b05fa) (w 0x92c28385c507da 0x2b64023405f85fa 0x28343c540478082 0x1ce3c087950f32))))) (q (q (q (q (w 0x17141b584990929 0x1d5c454891514aa 0x24e3a9875f0eb2 0x722050c8a30f19) (w 0x11c03384c113de 0x1bca070c6ef0496 0xb3c2f180550656 0xadc12585c10e06)) (q (w 0x1be437e85070082 0x3841828685008e 0x119c50440e18dde 0x4be03386fa8217) (w 0x42c379885d0de9 0x17142e083df0bb2 0x8b437c824b0a0e 0x38437786f1025e))) (q (q (w 0x1d5a070c041008e 0x1d7c3ac875101fa 0xcb4001410b8eaa 0x5c607080470082) (w 0x2fec096822b0dbd 0x17c381417f824a 0x17e378817f0df2 0x62e3c98ceb0dcd)) (q (w 0x1bbc023805f05fd 0x10403380e102e2 0x186202fc261008f 0x22a453b88c90b42) (w 0xa0c3aa87590eae 0x92c69d812e81c3 0x17e023805f025f 0x19c02080e10e75)))) (q (q (q (w 0x9bc2df40e1808e 0x312421a88530b8a 0x219429880c10172 0x1d143a381f902b2) (w 0xa0c3a1865d0a52 0x2e6070804700ce 0x67c060c2af156d 0x38402380670f2a)) (q (w 0x17c17e80b90c4a 0x17c17e80b902f6 0xeac3b5405f808e 0x1d340ac8865122a) (w 0x1d0c32e87450e8e 0x17c070804700ce 0x19c5b1879480bf 0xbf205cc0e1008e))) (q (q (w 0x2e40818159034a 0x17c125817b0f16 0xe3c033804701c2 0x4b411586e6808f) (w 0x1bba02fc12508ea 0x11e02380b9825e 0x3864128279024d 0x143a081c0470506)) (q (w 0xbfc0338103071e 0x113c2a18750824f 0x1d643a989eb06e2 0xc3414281e4825f) (w 0x34ec11f812f0f7e 0x15b41c4871f0932 0x1bec0d385610c32 0x40c282850f024e)))))) (q (q (q (q (q (w 0x19c020862505fe 0x4be38186ef008e 0x1bf430386150df5 0x4bc17f8067008e) (w 0xc3a097c317060a 0x49c0208283063a 0x1bf20b8c067060a 0x5ee38186fb0c2a)) (q (w 0xc1409381710c0e 0x25b2093c067008e 0x2d7a0b8c6e7036a 0x174233819f995a) (w 0x11c14181030a1e 0xbfc0938067025e 0x1d5c087875e80bb 0x185438d41038eb2))) (q (q (w 0x40a087c7130e2a 0x11c020805d02f6 0x181c03381270dde 0x49419c404785fe) (w 0x4bc0208a5b05fe 0x17d44864047808e 0x11a02ec4c10f96 0x135c4d341039246)) (q (w 0x6840fe87c8824f 0x2e605c8102825f 0x19c141850f01c2 0x386023859305fe) (w 0xa0c214821f0501 0xc8407280b90a1e 0x1bd43778067061e 0xc14187832101ca)))) (q (q (q (w 0x80403740e58dde 0x1e4c3e48b73025e 0x19c070879b1cee 0x1be18281030dde) (w 0x2252070cb310f01 0x69c69d8249050a 0x143c10f86f301c2 0xaa405c82830206)) (q (w 0x1bbc033806f061e 0x1d469940b9860a 0x5643ba88550642 0x2e409a8a0308ca) (w 0xc4410081fd05fe 0x1bc18782a90206 0x39418286ef00ce 0xbfa037c31700cf))) (q (q (w 0x4940208a5b04be 0x19e023806f00ce 0x1bb40338593008d 0x19e53d8310808f) (w 0x6ba037c32704f5 0xc3c0e3821104da 0x35c449831105a6 0x2e606b852480eb)) (q (w 0x35e5858b871285 0xc12070c3ff152d 0x166020804700b2 0x3960208b970ea1) (w 0x300a081c36b1069 0x223447388710b9a 0x162097c3ff1cca 0x10ac2d94135867e))))) (q (q (q (q (w 0x1d603a871282f7 0x22ca0d2cd9b0dbd 0x13ec434895101f6 0x3ee23381c30646) (w 0x2cc5d3844f0469 0x14640a7852b1322 0x1d4283833317c2 0x1d602388710272)) (q (w 0x1db436f89b917c1 0xd6413f41a78666 0x113c1ef80d11222 0x2cc5d3843d023a) (w 0x14642958059034e 0xccc3b686df0a0e 0x26440598228834f 0x1b7c5f0814f034e))) (q (q (w 0x1bbc03a83330eda 0x21c409a86f3060a 0x1be402c82ff008e 0x4e464f852480eb) (w 0x11c18281a780b2 0x1b7a0d7c07505fe 0x21c43b686d90092 0x4d437986ef035e)) (q (w 0x69c0c8404980ea 0x1243aa87430f7a 0xbfc020804700ea 0xa5c21140498dfa) (w 0xffc3f2816717fe 0x1d664c8467025e 0x43a097c4c10605 0x4e4377812f0172)))) (q (q (q (w 0x1641828607008e 0x2e43b686ca8173 0x21c464c80750de6 0x164024804705fe) (w 0x2e60b6829e80eb 0x1d637e80750df1 0x43e2a0801d0d99 0x1b543ab806b01c9)) (q (w 0x84c44840e58082 0x1b7a097c6d30e8a 0x4bc59786d90232 0x5c44a883df01ca) (w 0x43c17d893f14ea 0x143c19e8467003a 0x1d4024805910e2 0xee421740e5808e))) (q (q (w 0x4e41b886bb0e16 0x69a08cc73f0e8a 0x2782023c04700ea 0x11c08c412f8bee) (w 0x21c407286f3060a 0x11e02c807505fe 0x11c03386150355 0x3943798305025e)) (q (w 0x143c30380750082 0x12402c82ff10e2 0x18543c940478dfa 0x21c4287878b025e) (w 0x1d5400180e50c0e 0x10403a80470f1a 0x1b3c001c04900b2 0xbfc02c81390082)))))))) (q (q (q (q (q (q (q (w 0x1ec6fa8708808f 0x2d8c024c0410e76 0xc02080471106 0xffc4a8893e8007) (w 0xe3c001404788ce 0x12409c86ce8007 0xc17f804100b2 0xe37e800316c6)) (q (w 0xa024c07b0815 0x10407b804115b2 0x19e00182ff024a 0x19c001804112c1) (w 0xa2033c9230007 0x1bbc02483110272 0x19c02c82ff060a 0x296c12f8ad88053))) (q (q (w 0x10417f8029024a 0xacc3df40038006 0x1e6c6148be08053 0xb3400140418f26) (w 0x16617480028093 0x36da033c2f30005 0x1d652a83ab15c6 0x3202072c4450e5d)) (q (w 0xc3c09982110566 0x6c49285730622 0x141c2968a6f1296 0x3943ed8701144e) (w 0x85431280730de2 0x21c402c800305e6 0x3de173800281cb 0x4663c883e30f4d)))) (q (q (q (w 0x1e6c2e988571491 0x1ce209ac7330f32 0xf8c2b0894b00ea 0x1e4a03ac15d0a0e) (w 0x1d603a81719c1e 0x295c2b083a715c5 0x1cd43d080a109b2 0x4643cf407580ea)) (q (w 0x69c0958074834f 0x1bec37b80f70dd2 0xa2c0a341ab833a 0xabc2838a6f00ae) (w 0x11dc39c875f0f26 0x16fa02bce5b0092 0xf7c02b80a111ee 0x1d437480f1108a))) (q (q (w 0x15e0018135034e 0x6be3bf85c71495 0xbf43d186c50df9 0x4d40d381af00ae) (w 0xc0ce81bb0356 0x25c3098b7a80af 0x2af4031811f0242 0x53c00d81fb038e)) (q (w 0x14b4537894b16b2 0x1d40b880490a0e 0x219c22d89d480eb 0x338c49681550482) (w 0x2844e288f70d3e 0x1d439a878d0f42 0x3dc374812b1882 0x39402b86fb0dee))))) (q (q (q (q (w 0xf04267405790e2 0x1e8a03ac1351cb6 0x4d403a82fd0d8a 0x39402b86fd0e02) (w 0x383c388405790e2 0x674381807587c6 0x1bec02c80f70dfa 0x15c43886f700ca)) (q (w 0x2a8c68f86bc81cb 0x123406883df023a 0x105c2b0836b0926 0x295403885070932) (w 0x5c639c879316ca 0x16dc422407580ea 0xc58082e1019e 0x1c1405a81a2834f))) (q (q (w 0x1c420d1ce0f0022 0x68c34e83c714ae 0x1bf403a803f0ade 0x34408f811d0e06) (w 0x39407b8059034e 0x21c437d86f700ca 0x330a072c0570c0e 0x34c32580130552)) (q (w 0x251429a816116a6 0x1c441cf85710ae6 0x1bc4534855f0e62 0x6bc3c040138de6) (w 0x68e171800282c3 0xa0d5c2ed0005 0x6e400141af85d6 0x6fe0df80028373)))) (q (q (q (w 0xa0dec1bd0005 0x3d400141f98d12 0x3ce079800281eb 0xa078c0f10005) (w 0xb6c001421185be 0x3b60768002843f 0xa074c0e90005 0x1240d8422985c2)) (q (w 0x8b602482508363 0xa0d6c0490359 0x6cc00142359042 0x6ee0dd80028367) (w 0xa11fc2e50005 0x974001424984c6 0x94616c80028497 0xa12ec2f10005))) (q (q (w 0xb74001425f85de 0x98e024880084c3 0xa136c6b70005 0x2bc4001426f8e46) (w 0x9ee43d800284f3 0xa140c4cb0005 0x2c3c0014285915e 0x96e12d8002850f)) (q (w 0xa067c0cf0005 0x1245bd421b8436 0xa7e0248a04852f 0xa159ca850005) (w 0x31cc00142bf98ee 0xb3e63e8002859b 0x39a168c9210005 0x21e400140e78092)))))) (q (q (q (q (q (w 0xb6620d800285a7 0xa03cc0790005 0x363400142bb8576 0x90e121800285b7) (w 0xa06ac0d50005 0x99400142dd91be 0xb7e415800284cb 0xa170c8b90005)) (q (w 0x9cc001426984d2 0x76e0ed800284e7 0xa027c04f0005 0x9dc00142e38fa2) (w 0xb962a4800284ef 0xa00fc01f0005 0x217c00142e791e2 0x96012800285d3))) (q (q (w 0xa175c6690005 0xb1400142ed8b92 0x29e0538002858b 0xa177cb010005) (w 0xbd400142d785ae 0xbce413800285e3 0xa17ac6a90005 0x41c001414b8296)) (q (w 0xbde4398002820f 0xa17dc5b90005 0x1242da40038382 0x12602482188383) (w 0x19c0f780310581 0x1fc0d981ab029a 0x8660dd82e3001a 0x5bc06a832f06c9)))) (q (q (q (w 0x1e6c52b869f0e26 0x126408d86df0432 0x2d9452a83bf0ece 0x1e043ca878b14e2) (w 0x15c303887108ee 0x297c477411b81ca 0x124c26488110c6a 0x153c41a42c184c2)) (q (w 0xdac0d5814d0582 0xb8e0ce85070ac2 0x1b7410c81030025 0x295424c83110426) (w 0xb8c3988755056e 0x46c0d9819d01ca 0x15c033887100de 0x10f41ef88448027))) (q (q (w 0x251405f833301a2 0x6ac0a682c10de6 0x1dfc33e856106d6 0x21c437e80130e5e) (w 0x6ec0d9819d00ae 0x126406a40138236 0x15bc2af8a5506d6 0xd1203ac07502e2)) (q (w 0x126412684f301ce 0x3fc07880d5028e 0xdd41b5838308ee 0xab433740d58ac2) (w 0x6dc1878af5096a 0x292c2bb80d51c62 0x1d643c687a10142 0x4c0b080750e6a))))) (q (q (q (q (w 0x15c30388710236 0x2942009c19d01ca 0x29a41f1836b05f6 0x1bf437d82150f46) (w 0x394438819d0026 0x2d4324820e8027 0x1c408e8417095e 0x2d9452a83bf0706)) (q (w 0x1e5438981a701a2 0x19c23b87330f02 0x2f8414581c881ab 0x158452a83ab0932) (w 0x34408e811f0a0e 0x40e37686f9034e 0x71c2d583110745 0x1eb42e2411b8ae6))) (q (q (w 0x51e05a80990136 0xfc08dc11b052d 0x4406a8103007f 0x34408e8147023e) (w 0x1bf40338215034e 0x32b409040d58dee 0x1e6c70787128207 0x5c401f807482e3)) (q (w 0x3c406a86070dee 0x4740a3811f0022 0x1c5201fc1a701a2 0x1d643c187a1020a) (w 0x69c06880f1007e 0x15c072801301aa 0x141c455403f90e2 0x8543d18a5101e2)))) (q (q (q (w 0x35401f86fd0df6 0x4e43880e50026 0xbc40fc840506f9 0x59c1088a3e807f) (w 0x1d60778ae880af 0x11dc37680bf07ae 0x2fc03a40d58de6 0xad44a2407588ee)) (q (w 0x3963bf87530f12 0x1bcc37680750ded 0x4c28781bb00ae 0x944412407590e2) (w 0xd0c46c802e81df 0x113c311854b0332 0xf7c2028545001a 0x7440fa825106fa))) (q (q (w 0x96c0a686f3058e 0x143c0dd80570366 0x6de293878a820b 0x6dc2b783ab0abd) (w 0xf7c21e8e231852 0x14d456480d1108a 0x1bb423b80bf128a 0x6dc072872e836f)) (q (w 0x15c379819d020a 0x1d428780ef0376 0x1bda03ac01310e2 0x143c37e818d02ca) (w 0x113c12e8a2c81cb 0x96c3c283df0a8a 0x394379805901aa 0x35600988710a1e))))))) (q (q (q (q (q (q (w 0x392082c063101d 0x2b22072c01310e2 0x1c0437b8457017e 0xa4a0b2c6f30dda) (w 0x41605f8535020a 0x1cd439c8e0f0e09 0x8f407b8b8f020a 0x1d5c0408758831b)) (q (w 0x7ec58e83110ff2 0x1ccc30a8728836f 0x6dc08287350e72 0x181c114823d031a) (w 0x1dfa0c6c6f30336 0x11dc0c6872f0186 0x3940b2825b0de6 0x21c4287807501aa))) (q (q (w 0x71438840138026 0x4ac45f8b2d0e32 0x2b6437b805901ee 0x2b6203ac0130dda) (w 0x4c03a806580ca 0x8f441185c48027 0x27444228c0307be 0x1d60f180090376)) (q (w 0x30e312807304c2 0xf7c0398a230f31 0x274442280751806 0x1d60f180090376) (w 0x5c42c48a170231 0x3c460186e916ca 0x1bf406180750422 0x1a203ac1e3033a)))) (q (q (q (w 0x1bf4287807500ae 0x4c43886f70376 0x300c01c804a80d3 0x263c2c4404b83c6) (w 0xb4c3748b6502e2 0x8a460180f10096 0x22a2025c1e30dfa 0xa8c2e282a7061e)) (q (w 0x274442281cd07be 0x1bc203ac0230e02 0x2da455e81fb0626 0x8f410f80748187) (w 0x1c004816d0096 0xb4090404b83c6 0x53c00d80af023e 0x19f453786c51296))) (q (q (w 0x1dfc3c087af0ea6 0x8c141804b0f0e 0x2fa4519401b8dfa 0xf7c075877f0ec6) (w 0x6c11a826d02ce 0x21c4009850f00d2 0xb0c49b82e48037 0xf2c1b186ca805b)) (q (w 0x7cc24b81690736 0x1ec40b0814303da 0xaf40d581af193a 0xbc407989bb029a) (w 0x143c0ce81b30296 0xb443886fd0046 0xda025c0130036 0x52c0b682d3031e))))) (q (q (q (q (w 0x3201bc02d001a 0x3cc01b40699806 0xb4170822904ee 0xde009801b0096) (w 0xa9c03ac99d05c9 0x97404980af861e 0xb4159823d0046 0x6c01b8871043e)) (q (w 0x5b40c740378026 0x3436d814b0127 0x9dc06880f3131a 0x22ac3c440d58452) (w 0x24c36d40e584ba 0x34407a898d05e6 0x19f406a82b301ca 0x21c437e80370f02))) (q (q (w 0x4c00d804b005a 0x5b40128abc806f 0xc1c012c00d03a6 0xa144dd895304ee) (w 0x12c1708037046a 0x21c4287801b005a 0x8c56c80130046 0x319c2df40138026)) (q (w 0x1e4200dc7ad0e72 0x248c009403792d6 0x1cc41f187388027 0x4cc13c872c8097) (w 0x24e0338a5509d2 0x24c39a81330eb1 0x19c02c82150e02 0x19c10a83d70026)))) (q (q (q (w 0x2e34725409380b2 0x396128888a81ab 0x3ae12888c3046d 0x302c39689830e71) (w 0x4c07b80d48257 0x4cc06e40d58126 0x24c009812b01aa 0x3dc06540d58e02)) (q (w 0x1bf474387a281bb 0xbf422b80dd14a2 0x1bdc049870101aa 0x1cc4026872c8127) (w 0x50e45a877681ab 0x1a820b0c3e910e2 0x70c1a4868b01a6 0x141c22784171422))) (q (q (w 0x1dd45b2838314aa 0x34e39687770ee6 0x1cd20b2c3bf0975 0x2843ca81c10706) (w 0x34c06f80e302ca 0x2a8a069c8710c4a 0x1af434b841707e2 0x145b28a550a0e)) (q (w 0x1dcc3ba80711a3e 0x160a3872d0eee 0x2d9424d844f0591 0x47c216860715de) (w 0x5a66e7811d0166 0x5d405081c10f29 0x51c008800502d2 0x10b4069811d023e)))))) (q (q (q (q (q (w 0x1643886250c0e 0x34e3bb83770ee5 0x36c3c68ac30e69 0x296422a845101a6) (w 0x21c400286f30b1a 0x76414d8520800b 0x92406b86fd003a 0x143c00288250f0a)) (q (w 0x16009809310e2 0x762238a9f0155 0xe0c055c5eb0381 0x1e6c0da850700e2) (w 0x21c43d0877d0f26 0x207433381ac81a7 0x204254869d038e 0x295403883e30ade))) (q (q (w 0x1ddc3b987750d3e 0x1e541c181c08103 0x37c07181650142 0x120206bc87103e2) (w 0x1bcc1f48535074e 0x2044c1849f01ae 0x34e438812b01a6 0x1a7c2b7869d02dd)) (q (w 0x1dd43be8b6514aa 0x35e21686070ee6 0x29542f5863b09cd 0x6d45b281750706) (w 0x1bf406b84d50f36 0x127c48b89c281af 0x1e843ca83831136 0xf422a882d02ca)))) (q (q (q (w 0x251405f85351592 0x21c409580d70de6 0x24c009800501a6 0x248c37b809300ca) (w 0x6d428380aa800b 0xf60ba87930f36 0x300c227823d0439 0x2d94283852d039a)) (q (w 0x1bf43bd8773116a 0x17ac08d406583c6 0x8c1b8804d00e2 0x1360f1800f0dfa) (w 0x29541df84570191 0x5740268ae106e2 0x1c4055404d8dfa 0x1bf4026803706e2))) (q (q (w 0x13603281e3001e 0x2952032c62500e6 0x19402680739bca 0x1b14102404d8dfa) (w 0x13417e86fb0f46 0x4c49180230dfa 0x702026c871000a 0x17ac0ba8065953a)) (q (w 0x19f4655815f05fa 0x1dfc3b887810f0e 0x1360098871009a 0x31400682d71185) (w 0x29c16887f71806 0x21c4287804d046a 0xbc2026c0050026 0x8a2049c1b30296))))) (q (q (q (q (w 0x2cc00f811d01a2 0x32601682d28157 0x1e5c1d684b11401 0x1d9c1df889b0666) (w 0x1df2069c78b0eea 0xcdc01e40818102 0x141c1df8c2b172a 0x612039c0730102)) (q (w 0x1ce040807302ca 0x139c2f580150c75 0x2e540ba8a55172e 0x2041df8b6506e2) (w 0x1bf4064807301a6 0x1402688710026 0xdc42838064802b 0x56491801480cb))) (q (q (w 0xccc1f483710d4d 0xbf437d87a31702 0x1960ba806480e7 0x1e0465580818bd6) (w 0x1cc00a877f0ee2 0x14011801310e2 0x34441f8a14802b 0xf7c04982dd020e)) (q (w 0x2094053826d018a 0x8d400988710a1e 0x1402680151246 0x4e110814c800b) (w 0x6f417884011089 0x13643881a6802b 0x1f32039c0cf002a 0x31626089d3128e)))) (q (q (q (w 0x1bf409a81330231 0x1b1436f40d386a6 0x14d456b876d0aae 0x248c37e80d302fa) (w 0x151422780c50036 0xbc442283df07fa 0x1bcc067819d037a 0x136026800500e6)) (q (w 0x2744039c0210009 0x2406782e9037a 0xfec248404d809a 0xb3416240c5897a) (w 0x225c49a86050a1e 0x3141ff89c906b2 0x6ec01f40d3800a 0x35e08286ec807f))) (q (q (w 0x34c06dcb8f0de6 0xfc114823d05de 0x37e02688710a1e 0x1bb44d98cad051d) (w 0x8a411e80d301be 0x134438850f007e 0x13ec227854481bf 0x13042498381072a)) (q (w 0x13ea08cc84507be 0x3aa08dc49312aa 0x1bcc00280c50232 0x21c406f800701a6) (w 0x89424940c5809a 0x37e26089230c72 0x8a411e82ef01b5 0x13406980c5196a))))))))) (q (q (q (q (q (q (q (q (w 0x31637f8756809b 0x21c40ce80591066 0xf8c3ba40d3809a 0x47206dc7730efa) (w 0x10a4382411986ae 0x52e05f817a8257 0x1cc37983e90036 0x67406986fd01b6)) (q (w 0x34e491804d10e2 0x4aa06dc0db0eed 0x72a095c1210282 0x8a4095823d0662) (w 0xae418d814f0276 0x5320a0c227157a 0x5040fb808b05de 0x18c07b812a8283))) (q (q (w 0x24174412b8282 0x14069812b8256 0x1943ab4141809a 0x25441987510eaa) (w 0x13443880d305d2 0x2a4c53140d38282 0x68c02c80e48283 0x3960de850f01a6)) (q (w 0x1d441ef87f11031 0x1894128883306fa 0x1340de80e50a1e 0x1fdc075415d81a6) (w 0x1cb40a0873881d7 0x6ec0fc80ea8283 0x5be46185d082d3 0x28bc1fc817184a2)))) (q (q (q (w 0x6f4287815d02d2 0x26cc4bb418581a6 0x6f42878409047a 0x1ffc0a086f30012) (w 0x6740698169030a 0x1340ae80e50a1e 0x32d2069c923037a 0x71c14b40e580b2)) (q (w 0xdc456d8bcd0bd6 0x1d5c0ba80b70ade 0x4cc3a887550ebe 0x1bb40828350816f) (w 0x1d620a0c229047a 0x4cc0a08b8f016e 0x39417780050dda 0x34c380804d10e2))) (q (q (w 0x12c39a404d9246 0xf8c36e404b8e66 0x2de53286e10dbe 0x1cd2069c0d50e65) (w 0x1cdc39987391cb6 0x34408c800481ab 0x10a40e5404d809a 0x654044891c81cb)) (q (w 0x18418d88bb029a 0x6cc25f81d103de 0x69c2698659019e 0x2fc0bd8173024a) (w 0x13437682fd000a 0xd2c280408990e2 0x113c0b9812509a6 0x21141ef83fd0a8a))))) (q (q (q (q (w 0x5cc00280cf13a2 0x224438804d05fa 0x50652987928267 0x1dca0aec2ed0099) (w 0x4d437e86c50282 0x21c40ae813585fa 0x22449187010266 0x9f40c44089809a)) (q (w 0x3c4130891d0572 0xbf405f812300c6 0x344002804d0dda 0x323a0aec0890267) (w 0xed431489f50482 0x14042ed863d0932 0x114c7118c2909fa 0x58411d843d089e))) (q (q (w 0x16405f815d04b2 0x5cc09280051246 0x34402686ed05fa 0x2e14015415d8112) (w 0x5a60788a5a8057 0x151422783d30269 0x248c0b4816104b2 0x1404480d102ba)) (q (w 0x21c402682fd02e6 0x8f407582288113 0x2fc18d82a7051e 0x16411f814d0116) (w 0x143c17e81250346 0xbf44a78a948117 0x1bb417e80bf12c2 0x1404580eb94b6)))) (q (q (q (w 0x224438804d0dda 0x89a045c1330113 0xae40cb80f71ba6 0x4d607b891c8267) (w 0x48c03182610266 0xbf4002808b017e 0x224068804d0dda 0x136002804d01d6)) (q (w 0x4e0d981a30025 0x10a40908d9b016d 0x248c0258013027a 0x134002819d00b2) (w 0x22643881a710e2 0x1c6c38883e30e25 0x10a408e8db101b2 0x4ec49180db0096))) (q (q (w 0x140ce801300b2 0x21c4044812b009a 0x2d440d24089800a 0x82c21e8e231852) (w 0xf7c09e80570de6 0x6945a884a080af 0x10a408e81211b62 0x4ec09e84e50dda)) (q (w 0xdf42e885d900ae 0x248c0dd801304a2 0x2af2009cc9910e2 0x48403181cb1a26) (w 0xae402bc6ed0852 0x8f45c7814d058e 0x1640098229047e 0x1402680890346)))))) (q (q (q (q (q (w 0x474072811e8027 0x22e10f88248113 0x462072c46711d1 0x4e002801301a2) (w 0x226480810f0111 0x113c23385450de5 0x540f785b081d7 0xccc443878a802b)) (q (w 0x1bcc21e86fd1852 0x18c05b8bc5002a 0x126421481211b36 0x130402584bd114e) (w 0x6cc2618061033a 0x3ac08d84bf034e 0x21c4067884507be 0x564918005009a))) (q (q (w 0x644188850714f5 0x3ec5e280a11152 0x1bc068819b127e 0x4c00a88710982) (w 0x2312025c005009a 0x122c1fb893f10d2 0x47423380b3088e 0x1402580d11202)) (q (w 0x564918015009a 0x12e437840712a1 0x135c030808d027d 0x24fc543832306ba) (w 0x7bc3f3804b17a2 0x9742338a9f03a2 0x1bc0a586f280df 0x21c4026819d01a6)))) (q (q (q (w 0x33c00280150026 0xc440fd80d680df 0x2b448586f30b5e 0xba4114823d014a) (w 0x21c4002804d00de 0x24f2037c0150026 0x21bc4a8804b084a 0xd6c3f3404b88ce)) (q (w 0x2f4449f832511a2 0x1e2a046c4670096 0x28606d87970282 0x8a411e89b70209) (w 0x1bb405f80a1033a 0x1bc04686f30216 0x4c4388005009a 0x13c4e7406f802a))) (q (q (w 0x10341338be7029a 0x2a7c0518bd10356 0x974233801d0096 0x5402680051202) (w 0x240200ec06f01a2 0x1bc068801d011a 0x248c00a804d000a 0x17c404580de802b)) (q (w 0x2a9200ecc9910e2 0xe5413b83dd0b96 0x248c24884930236 0x14c0bb404b90e2) (w 0x125c42280070376 0xb6c1b0861b0b96 0x2f1402584c3114e 0x3264514825b10e2))))) (q (q (q (q (w 0x18449c404b803a 0x6ec01f81ef029a 0x75a027cc990366 0x5dc1838b1d0066) (w 0x7e2019c2db009e 0xb6c019807d00fe 0x130c25f88a7027e 0x4c02584fb0a02)) (q (w 0x5464c801d04b6 0x3aa00ec005009a 0x74450839307be 0x1c8200ec005009a) (w 0x11c27d86f3178a 0x7e407289008067 0x344019848b06fa 0x7407a8c991452))) (q (q (w 0xce002804d002a 0x34401984671201 0x760268005003a 0x17dc4a182810bdd) (w 0x21c449180ef0f0a 0x17cc45640339932 0xc42023cbc507aa 0x10f45c28c2915ce)) (q (w 0x12e1be83df0dfa 0x33402b802f05e1 0x15340cc83430326 0x53c1538623185a) (w 0x8f41248293051e 0x2fd443a85d90096 0x1bb403184fb008e 0x1bcc0818901022e)))) (q (q (q (w 0x7443880330042 0x4c00a89231932 0x30b2017c005009a 0x12c1ee823d1a7a) (w 0x21d42ec8047073a 0x27dc389404b8fea 0x14040868db10e36 0x1fd443a85d90096)) (q (w 0x20b44c9802f0932 0x40c48081170dda 0x248c00980210de6 0x7401988711932) (w 0x4e002804d002a 0x20b423d89f70df5 0x10ec7118c291202 0x21d465685d901d6))) (q (q (w 0x119c23586f3025e 0x3440444021889e 0x326400e80210026 0x13400a892310e2) (w 0xf5448e4013800a 0xbac28084fd114e 0x240c48e4015824a 0x11b445088a714b6)) (q (w 0x5609282eb002a 0x17a00ec0590681 0x1bf4085817f110e 0x1264280801d065a) (w 0x248c00ec12509fa 0x134009801510e2 0x32b411d4021800a 0x1340108015089e))))))) (q (q (q (q (q (q (w 0x4c0b982fd000a 0x88417c84da8043 0x29944fb817e805f 0x1bf440185d513ce) (w 0x138443a85d9005e 0xed402384990fea 0x49428084fd11a6 0x540b9812f05fa)) (q (w 0xbe00288711932 0x185c19d8b8f0635 0x54017846b10ea 0x248c0108c9904b6) (w 0x134009812502e6 0xdc45f14013800a 0x2672010c95912ce 0xacc114402f852a))) (q (q (w 0xe042108ad48067 0x1426084930236 0x11e0dd884500e6 0x12e45384730235) (w 0x267c02088871309 0x12c19188310932 0xc3c153829d029e 0xbcc03986fd000a)) (q (w 0x211417883fd05be 0x4c01183530376 0xfe287803f008e 0x494025c2eb14b5) (w 0x4c0118005007e 0x274415d403f90e2 0x6ec023803f0012 0x21c4039850f0026)))) (q (q (q (w 0xd6430080de807f 0x11c46d8702808f 0xfc16e87010452 0x4c37e8871000a) (w 0x11e46b830e807f 0x94c05380c505da 0x9440d5814d126e 0x21c4009850f0046)) (q (w 0x6ec0d9819d007e 0x31c4c58264809b 0x1e2027c01302e6 0x31402782f11316) (w 0x67401f88710046 0x13e00981730376 0x13c11a87f702e1 0x134438850f0026))) (q (q (w 0x2c4403b8646809f 0xb6413586e9028a 0x24dc0c0820d029a 0x5d4023830f0622) (w 0x8c06281b30dfa 0x178202bc19d01b6 0x9641de81b502be 0x44405e8637090e)) (q (w 0xbf405083e9022a 0x1bf402b806f81b6 0x15e28780a7033a 0xbc417e816d008d) (w 0x1402b80950962 0x8c0ce80c501b6 0x15e2878013014e 0x18da039c9b10dad))))) (q (q (q (q (w 0x2932035c06b0786 0x29c01e86fb0ade 0x1de438850f0026 0x36c17e84b100dd) (w 0x1e60b6800c80df 0xfc026804f00ad 0x3c03b405790e2 0x36c037805705e6)) (q (w 0x6ec026804f014e 0x21c42878005033a 0x13601f80130dfa 0x18c55e81fb1251) (w 0x13e0598121023a 0x2af202bc1730046 0x15c3d281870912 0x13c1514057926e))) (q (q (w 0xbb4011830f054e 0xacc49b80570b5e 0x974114823d0496 0xb7401f80230c4a) (w 0x13e4388013009a 0xafc74580410edd 0x15e16e814f126e 0x1be11182550565)) (q (w 0x2af403f807d05e5 0x1ac039806f00ae 0x2ae40a18229047a 0x13416e8701009e) (w 0x21c400284e5007e 0x1d9201fc0130dfa 0x36c17e876700ca 0xa8405982690142)))) (q (q (q (w 0xc15e814904ae 0x24c0a682b3012a 0xb4438819d0366 0x22dc13f40038026) (w 0x2af2026c4670792 0xe5c4e88053005e 0xacc12e81d3009a 0xb4114824b003e)) (q (w 0x974019401f85ba 0x1b2c44486e8805f 0x74094812d08da 0x8a200ec871000a) (w 0xbc085801d015e 0xb400182dd003e 0x4c0118005007e 0x20200fc92310e2))) (q (q (w 0x1d543ab875106e2 0xce130801e805f 0x4608f80110239 0x23aa015c02b0eb9) (w 0x2e4006403f83f6 0x1a4015830f054e 0x3cc43880130046 0x494015c01f01ea)) (q (w 0x7c002821f03aa 0x11c017404d90e2 0x53449b82ed0046 0x7c10f81ab009a) (w 0xbe009825d10e2 0x532023c8ff04dd 0x17e452d8047126e 0x8c12e802f020e)))))) (q (q (q (q (q (w 0xcc00f80d10a1e 0xaa017c8710026 0x4c00f802302d2 0xc3c15384f68057) (w 0xac085801f01a2 0x4c0118871005e 0x3401c8960808f 0x8c0d7825f029a)) (q (w 0x7c07680e90026 0x42c02381290dd2 0xbc01980230056 0x472015c8710026) (w 0x30c15380399afa 0x2af2023c02302da 0x47c0318039007e 0x8425387668073))) (q (q (w 0x1ba43d28143007a 0x11c17980f501da 0x34408e80110166 0xac00f824b0066) (w 0x460098871005e 0x259c12c863d0369 0xbf40b4814302c2 0xac11e801102e6)) (q (w 0x3440098023000a 0x460178871003e 0x4411a87f702dd 0x21c42878013005e) (w 0xe00180119246 0xc1c53c81d31579 0x3d403c8d6f054a 0x8601180f101e6)))) (q (q (q (w 0x42c18780ab0f81 0x32400f80230042 0x21c400980110006 0x5400e81088043) (w 0x8c002802102e6 0x7c06888710026 0x4fc5d740218022 0x9dc0538467021e)) (q (w 0x41c0e78307004a 0x8412d88250fee 0x7c438850f0046 0xc0098011000a) (w 0x1d7c66a86d48043 0x2af401c81fb0eae 0x54179818f16d2 0x1bf4068802301ea))) (q (q (w 0xa5400f800310e2 0xb4159825d00ea 0x4c0028011046a 0x7401c40158042) (w 0xa5400a808d0212 0x8d4159825d00ea 0x21c401180030042 0xb4002801f01a2)) (q (w 0xe3c49180130022 0x1cac1f4897e8007 0x16379856b14c2 0x1d42008c3750c8d) (w 0x1d7c009c75714a6 0x7603d8208802b 0x26f47258e710225 0x4f449983a0803f))))) (q (q (q (q (w 0x124c4f880268043 0x32c00f839710b2 0x227c1cb401f8dd2 0x5ea012c17d06f6) (w 0x9424486f3195a 0xc400f813d0742 0x15a40df800d01ee 0x67402c801d0462)) (q (w 0x360dc814d0006 0xbdc5fb88170ded 0x8437480cb1c4e 0x3400480f70106) (w 0x15a40a6801d0462 0x67400181bf0372 0x1ba2006c003062a 0x32b4092811d026e))) (q (q (w 0x22b200fce3b155a 0x27e4191849901f2 0x8624b88590926 0x23e431189f917fd) (w 0x8400f883f01f2 0x38ec556813d0ad2 0x6e40a682c7003a 0x3402c819d0006)) (q (w 0x7611f8b5c801b 0x36001800d0629 0x865fb80cb1591 0x5f4604835f011d) (w 0x2cf40308021027a 0x3dc11f851102f6 0x2c0418231195a 0x29444686f30006)))) (q (q (q (w 0x2e17480090452 0x33dc24c88630315 0x8603d86fd04f6 0x844d88eaf1195) (w 0x1bcc005807b0dd2 0x8f42db80a5111a 0xba4114814d0012 0x164001823f01ee)) (q (w 0x3a2c3ba400b801a 0x30cc6f940219cb6 0x1c0401087930f36 0x76c11e80d5138a) (w 0x16407b82e90452 0x2e00680030016 0x4f413d88dd1b39 0x7e1638aad003e))) (q (q (w 0x187447c854b1631 0x1512010c27b11ba 0xca41f485d91b56 0x7c03d80211196) (w 0x294163888d0de6 0x534004823d0b6e 0x2c11f82e90452 0x330a004c003001a)) (q (w 0x47a005c5670466 0x1ec006c1210092 0x154c3aa8729003f 0x24378402190c2) (w 0xc0048020804b 0x1ca44a687568043 0x1bf443087550eba 0x8600480030042)))))))) (q (q (q (q (q (q (w 0x1d740ac8b851071 0x29ca013c00b0eaa 0xabc186402b840e 0x81c376802b0f22) (w 0xbf4376800b004e 0x24001802102e6 0xc5b180248017 0x1a6c10140218dfa)) (q (w 0x214c32480fd0482 0x85c0a380bb017e 0x5641f185310352 0x1d7c3ab8a771152) (w 0xaa414640258eaa 0x154c00f40278482 0x23f46a68e888057 0xb60ac8b7303ca))) (q (q (w 0xb4017c19d0451 0xa4c11e824d0482 0x2fc3aa81591986 0x2d2c09c8710805b) (w 0xc6001815909f2 0xa4c624823d005d 0x4c4094812d0062 0x1bb417e80bf005a)) (q (w 0x2ad2016c6fd0006 0xb4010402f82fe 0x1644004c00b0012 0x8647680028017) (w 0x2bfc3ef824d1a99 0x91c5f0402d8f32 0x9c5b987c9005a 0x2ec1008852805b)))) (q (q (q (w 0x4845b0800d028e 0x77c1884031804e 0xb601680318062 0x2ec4298d4d03d5) (w 0x5e4148824d15fe 0x53415787df0472 0x9c01687910f16 0xc312806d0042)) (q (w 0xc44014830e8043 0x189452585610712 0xce0ee83108053 0x51c00c83330c9d) (w 0x1ccc0d481df0242 0x1cc43d680330a3e 0x1cdc39980290622 0xc01087310f5a))) (q (q (w 0x2402c800b0de2 0x34a468f86ae8043 0x91c0bc82170352 0x5640368865029a) (w 0x1d5439487571152 0xa62014c6250b3e 0xc637c81590062 0x15840ad838912f5)) (q (w 0x1bb2019c1eb1496 0x181c2c880290062 0x2400180590042 0x904155828c8043) (w 0x191c0aa81448053 0x2ec0d481a10a0e 0x4845b9800d028e 0xc03d81590052))))) (q (q (q (q (w 0x60c0d483188063 0x2d845b981470176 0xe60ac851b0242 0xc401b879900f6) (w 0xfc2018c0030b3e 0x1abc358869515f2 0x170c20883550a76 0xa2414589050c1e)) (q (w 0xf605d85db02a2 0x214c15881830c1d 0xf401481e903d6 0x47c0a380bb0053) (w 0x176c3c581210a6a 0xc43c8879300f6 0x2382018c59f0006 0xf6431862b0722))) (q (q (w 0xf40ad801917c1 0x14cc090811f0c26 0x319c399807b007b 0x6c39c87ad0e6e) (w 0xc00580310e62 0xe2010c0210012 0x167c03d800d0a0e 0xe6001800d8c0e)) (q (w 0x24010800b0df2 0x60c324853e8017 0x30640f48019069e 0x2c376402197c2) (w 0x6040e386528017 0x2145b08b730616 0x2d840fd831b12c2 0x1ec15381250b3e)))) (q (q (q (w 0x56414882930482 0xc17e86ed017e 0x2600580090df2 0x206c378400b8346) (w 0xfc015878c807f 0xc00482ef033a 0xbba005c6ed0016 0x2d8c012403f833a)) (q (w 0x1bb40d181ab0dfa 0x2e00480030016 0xa012c02b0005 0x9437c402b80f6) (w 0x3401840258dda 0xc37c80250016 0xe401686f0801b 0x56400686250346))) (q (q (w 0x9400580090df2 0x51c0a9400d8006 0x7a409081a90342 0x7f40a9402d83ce) (w 0x181c0d180210e52 0xf2018c59f04d6 0xc439b801b18ce 0x47c01681470c26)) (q (w 0x9ac39c807b0242 0x6e39987ad0e62 0x1cc4135807b0059 0x6428f402d8e66) (w 0x51c309864702a6 0x147a018c121023e 0xc40f081df048e 0x68c39481fd15fe)))))) (q (q (w 0x1ccc00d8625005a 0x9400687310f5a 0x2413580030016 0x1be401f87c88017) (w 0x3600486ed0006 0x564661830b0de1 0x68c00182fd0df2 0x2c3768009001a)) (w 0x2e00182450013 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(2,74961665939354409436602438),(4,126456052269171),(5,126456051949600),(8,1824016677990449158),(9,70730204092631799734919232),(10,76170960693838413677912128),(14,1121502422168240273),(15,477438189041475616),(16,163354646046384696537060982823722206478346),(17,1581239),(18,129208052793376),(19,517949694966931494),(20,766338323979549669239004610108041137052248911397878087686),(21,15),(23,9187532496580391739425),(25,1382802750809044680330089144173297673814786058),(26,41210631941395630689699694956866928785),(27,9150639029324633497699),(29,1035928528602734689),(30,170161290386949751159460525807689753952270),(32,76170960747844225811013670),(37,1013430325567815713),(40,70730203750352729691340850),(42,15101255872),(44,2072769),(45,70730646931578211273465906),(46,626472622171603135658353942643),(47,76171514127685822959853601),(51,2072733),(56,62128916791307),(67,65894353240215193989414934),(72,508960090045546510),(84,1499200),(88,1117015860943790113),(96,544997681681326127),(110,15033966625),(112,66196621237325128859385870),(115,3320540048901900681222),(120,14698127515),(123,1581213),(131,100616723734642),(147,1139543211976663185),(154,12953190433),(169,31131758528153741401669642),(175,544998783743385687),(178,508960090313981979),(179,1017933926738837618),(180,120409409413153),(185,1761313),(186,6107168779),(207,117659958370336),(209,1581237),(216,1342130966025822218),(237,128657558495279),(255,47832447180826),(266,123158188490785),(269,9335106441476708581423),(271,1466523),(277,1121520013012082833),(278,1378131176279400466),(279,68010157734372039601692699),(282,12282388594),(287,1581229),(289,1053940179675463727),(295,2150190460839210843339838615339022),(302,2072749),(305,123155839418464),(312,1080969467443666976),(313,9335106444225487724591),(314,75264487721596370130542707),(323,1581224),(335,168229104672791),(357,121503618965592),(359,828762948294205575),(362,4464404825654161457167),(367,128657558528147),(368,986388935117963421),(370,136901547188390),(371,100615649935474),(372,819748601005752435),(373,123709756276893),(374,2072609),(378,123153624596544),(382,704545),(384,55310754540297489769226254),(406,1139547610023460897),(427,15100985367),(428,1139534415481421978),(447,981851246938611799),(454,58830449418317),(459,8080637785666051260531),(465,1080969470195408960),(489,1139534415279947809),(499,4612231017206433161243),(503,4243233078744349106190),(600,6107619347),(618,563012082338586656),(641,68009751716821545016410145),(666,47832447057934),(667,7969961796231957798986),(700,563013732679770189),(702,33853944816841031007174696),(707,76171182126839185881825367),(721,563008783401017429),(733,614084150185865115193510912022),(752,2535585957496460517387498265133062),(754,6107578379),(777,58830448975883),(783,3357699280767576850446),(795,8634112174271494750222),(798,563016481592983602),(802,2398324453952643661847),(803,222652312666118),(805,224853617901608),(807,3173083187703512645638),(815,3186983),(819,3186987),(826,3186995),(830,8634112177563386011744),(838,3318099),(978,69521278376613707965841523),(980,1013430876934242385),(1002,481935193746563098),(1009,5369282607),(1033,50032141525021),(1034,9150593972441799458873),(1053,1008926173768187931),(1058,1053962723422060682),(1065,32340684347767820887670790),(1077,85770296451163),(1091,68727060914268),(1127,14362534027),(1147,9298239943588489093232),(1159,3948067150367910387726),(1166,10470162465),(1175,563003285842886688),(1195,9298280536463375671411),(1200,12886081569),(1209,15033884705),(1221,12415672352),(1226,986406526230118514),(1229,3210111812980367835146),(1241,136352328237113),(1253,9335169526510873321587),(1257,626468390340871114055342456947),(1270,517973337956999259),(1289,70730462473201303516487794),(1292,12282200097),(1306,131945757810735),(1311,8634062633022300176498),(1312,14026358798),(1320,1135030264285593633),(1321,563013182521303127),(1325,12886179873),(1356,53331481591822),(1357,100065692762251),(1370,1053965470992777249),(1371,62126769504303),(1372,1761376),(1375,5030577388247358108008081149845526),(1383,517963990832963606),(1388,15033958433),(1401,66524815990816),(1403,1747432393037717551),(1404,222657211752454),(1406,13429788193594314203180),(1407,1819489987075645487),(1412,35737282281489),(1419,5963280979563838061115823297224710),(1439,508942495175229454),(1455,3154378774),(1457,62126769430560),(1466,62128917135374),(1472,1008926176184057889),(1483,58829979648014),(1498,563016481593196636),(1520,517972787932479526),(1603,3154329622),(1604,4612194984014522097711),(1622,14362787863),(1631,4966629423),(1632,56630687907887),(1633,47832514355238),(1649,66526963638304),(1700,1121520016233332893),(1754,25390246441301327309316143),(1799,563012082338103325),(1818,3154378778),(1837,563016481593237611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546581 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x191c378802715fd 0x2d40f581e90352 0x3600181210176 0x484006828904e1) (w 0x2d8c3ab400d8006 0x164001800d0f2a 0x19140f4400d8b26 0x2c015800c8037)) (q (w 0x28d400d400d8dda 0x2c2cb800c8037 0x9e2cb800a801b 0x1bc4015c957050d) (w 0x2c00681210036 0x68c00e401b8006 0xc03d801a803b 0x59403880e68037))) (q (q (w 0x2ec05a8ab91c1e 0xa2016c11f0242 0xb43ca879f11ee 0x2ec05a85150e06) (w 0x47c29a86f30242 0x2c00d807b0006 0x360018027001a 0xa2400dc85303d5)) (q (w 0x113c29b40278552 0x2c2c9800c8053 0x5ac172400b8dda 0xc045af400d8586) (w 0x2a4005402d80f6 0x25c071864e8063 0xfe16782a28073 0xc0058b630151)))) (q (q (q (w 0xf601e85be808f 0x164c023c0470df9 0xcc0ee80208093 0x13604b85070c26) (w 0x184c172814f0041 0x1bec1878507054e 0x38d45af80970c0e 0x16442cf86f900f6)) (q (w 0x197c0b1801a809f 0x2a200dc20115ee 0x2c0018049009e 0x197c58b404f808e) (w 0x80457f8af70c8e 0x7ac2ac85c080a7 0x6400b822d197e 0x6657b801b0cea))) (q (q (w 0x5c00dc1b103d5 0x2bdc02986670002 0x62000c1fd012e 0x27431e401780f6) (w 0x47409082d5013e 0x26404d85c28033 0x177c2ee8db480a7 0x1862c8804680af)) (q (w 0x1e4418881fd0099 0x1ec71a8b5f0f32 0x170c02b802c809b 0x86c422823d07be) (w 0xec54c8ce3000e 0xb671a80d100f6 0x54c429833717c1 0x2bcc0fe82010066))))) (q (q (q (q (w 0x1dfc33e83110c26 0x25c03d802d0f02 0xb60268b5f1c6a 0x16c01c80510ee5) (w 0x86c11e831100ae 0x2a646718007001e 0x1ec5af82830076 0x20ea003ce3501a2)) (q (w 0x38d4016800700ce 0x290427d4007809a 0x274c1cb842106d6 0x272c02e83590982) (w 0x1b740938710801f 0xb63b98b091026 0x9743d2898b007d 0xfbc23d85be8073))) (q (q (w 0xdfc3b387610a0e 0x1d8201dc00300f6 0x1dd201fc76713da 0x57c66080bd0022) (w 0x192c35c8afd007e 0x80401d85df15fe 0x38d404b831103fa 0xe431b800316be)) (q (w 0x9cc003800f005a 0x3445af80b300f6 0xc2cf804d1c6a 0x10419b864e800f) (w 0x184c01981dd17c2 0x1e6c188850703fa 0x38d404b80070f26 0x167c141807b16be)))) (q (q (q (w 0x11c00580610006 0x1e018804f0092 0x1e441888af30001 0x25c199824e8003) (w 0x104c2be8bb4801f 0x8b431e83f1063e 0x2bfc57b868d0cea 0x2bcc18881fd0402)) (q (w 0x1ec141800f0023 0x3e5af8e35012e 0x2bdc0a986670035 0x5d400dc31103fa) (w 0x43808af3001e 0x1ec5af8e35012e 0x154c001859f0506 0x10c428b860c8003))) (q (q (w 0x7ac116863d0b82 0x38c02186750022 0x47c188801b15ee 0x3e00c805315e6) (w 0x19e42e0829f061d 0x56c0a986470bc6 0xc4430981fd0042 0x1ec3cc8791006e)) (q (w 0x465af8e35012e 0x25c3c580170621 0xf200bcb5f1c6a 0x5c2ed800f0a0e) (w 0x1ec00885db15e6 0x12401880070002 0x2c1418003009e 0x39a000c0470b3e)))))) (q (q (q (q (q (w 0x11419a8397012a 0xefc5ba87e306d6 0x5cc10a875301fe 0x1e068847705fa) (w 0x296a005c05f0f11 0x98c10a400f84ea 0x12a008c625065a 0x5e000812500b2)) (q (w 0x1ec3ac8007190d 0x1c041f38c86800f 0x266a00cc6e90e06 0xee44cd401b8af2) (w 0x12c4071861f087a 0x1d44643845307d2 0x1ec3ae8759157e 0xee430f4021817e))) (q (q (w 0x10f42f284531336 0xfa456784b100f6 0xb63be87a10f4e 0x5e000801715b1) (w 0xf4c40a8ab70f05 0x6a018c1310612 0x114c64384b101c6 0x1437e8b810bb6)) (q (w 0xb418481730162 0x2fc2dd844f0062 0x1dea002c2fd0dda 0x6e00187770182) (w 0x12041d784990f51 0x10f41a683350bc2 0x1ec00d83e90962 0x16ec2278003024a)))) (q (q (q (w 0x1a00dc2fd017e 0xc0008125001e 0xae02c802a801f 0xbf437680bf001e) (w 0x3dc00c400f8002 0x2fc00786f100b2 0xc00082fd0dda 0xbd42768b96801f)) (q (w 0x4c3a88087065a 0x5cc00a807b0eae 0x36438d401385fa 0x294c38640158efa) (w 0x221c3ba40198e26 0x5400c80d90202 0x5617e8587190e 0x1bb405f802b0025))) (q (q (w 0xc00082fd0b2e 0x3dc00a4013801e 0x3c009802100b2 0xbf437680bf02e6) (w 0x3e2cb80030002 0x79c0ce81db05d1 0x12c10a807b01e2 0xc2409286fd040e)) (q (w 0xc0008597001e 0x35245298b808027 0x540058c89076a 0x49437e802f0022) (w 0xc2400182fd017e 0xb2005c0010262 0x1422783d30036 0xc24009800b0b76))))) (q (q (q (q (w 0x2fc0018597001e 0x145400082fd0dda 0x7fc37640058b26 0x24068800305fa) (w 0x124a002c001000a 0x1f8c1b584330596 0x1d4c07883a316ea 0x1d6403d8007042a)) (q (w 0x2864000400785fa 0x4092800705d6 0x1e00280230006 0x2c472d85971569) (w 0x79c0ce82e1001a 0x1e0c528807b040e 0x12c0988023042a 0x40928017000e))) (q (q (w 0x1e00180050046 0x1bea004ca5b0001 0x1c0c17e86f514a6 0x8c00480670b2e) (w 0x164c0008005000e 0x4940258ad8800f 0x2600280230002 0x1f8c1da850312e5)) (q (w 0x1be419980090dea 0xbf40018005000e 0x2cfc37e40018002 0x2cc06882e6800b) (w 0x40018b5f023e 0xa003c00300f6 0x2b64012400996be 0xd5c004400b8b2e)))) (q (q (q (w 0x564148400d8016 0x32b411589b30df2 0x5cc52d86ed12c2 0x165c005800d024a) (w 0x36003800b8006 0x674001807b0009 0x296c3788001020e 0x160058591001a)) (q (w 0x2a6a004ccad0011 0x2e4ca8a3f05be 0xc441008027061d 0x2d7c05a80bb0df6) (w 0x14376800300f6 0x154006c6f115b2 0x142c1c640098012 0x38c1d986ab1336))) (q (q (w 0x168c1b88af9172e 0x8bc66186f502ae 0x243c091828f013a 0x26cc17687030df6) (w 0x2584656822b00f6 0x5cc17e8a5b0dda 0x140008009024a 0x1c004c00d0006)) (q (w 0x90a003c05515b2 0x8d400182e7119e 0x38d4001400d8002 0x1bec3ea86f4801f) (w 0xc00782fd02d2 0x24003800d01a2 0x1e02c8005800a 0x165c2a9801f0df1))))))) (q (q (q (q (w 0x1401186ed0006 0x135407086f48013 0x36001807b0002 0x1ec00680910de5) (w 0xd5c5af400d8006 0x1bf400686f7001f 0xc00380230e06 0x59a006c0050b26)) (q (w 0x2e011800b043e 0x127c1b88029125d 0x2cc37a87030dee 0x4003800b16be) (w 0x1bec001800d0a1e 0x8c0cf80050012 0xc0078003000a 0x374003c0050046))) (q (q (w 0x7409a4009800a 0xd40028007024a 0x3dc48e823f02e6 0x140048007024a) (w 0x360d180048017 0x8c418d82a70521 0x8fc0ac800d029a 0x494001891d0df2)) (q (w 0x1c0b98cad0dda 0x3dc00285970046 0x68c0054003800a 0x3dc48e8a13097a) (w 0x1400480070002 0x21ac37d40018006 0x3dc02c87030dea 0x280030002)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h119 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1187,Z2103,(R Z3015 u114 114)⟩,⟨(R (R Z348 u79 79) u103 103),(R u94 (R u82 Z1332 82) 94),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3613⟩,⟨Z675,(R u94 Z1546 94),(R (R Z2486 u111 111) u128 128),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u18 Z981 18),(R (R Z1901 u97 97) u103 103),(R Z2779 u50 50),Z4136⟩⟩,⟨⟨(R u65 Z118 65),Z1213,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2333,Z3745⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z4025⟩,⟨Z1027,(R u98 Z1944 98),Z2872,Z4164⟩⟩,⟨⟨(R u1 Z207 1),Z1239,Z2205,Z3321⟩,⟨Z532,Z1427,Z2358,Z3848⟩,⟨(R (R Z825 u76 76) u79 79),Z1792,Z2678,Z4056⟩,⟨(R Z1072 u81 81),(R u39 Z2020 39),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1277,Z2250,Z3500⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),Z2380,Z3914⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4114⟩,⟨Z1135,Z2065,Z2971,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1192,(R Z2112 u97 97),Z3087⟩,⟨Z400,Z1349,Z2307,Z3639⟩,⟨(R u94 Z705 94),Z1606,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3946⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2794,Z4140⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R u98 Z2157 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1395,Z2341,Z3771⟩,⟨(R u15 Z780 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z4035⟩,⟨Z1039,(R u39 Z1965 39),(R (R (R Z2881 u55 55) u64 64) u184 184),Z1039⟩⟩,⟨⟨(R u65 Z221 65),Z1247,(R Z2220 u123 123),Z3327⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1441 u76 76),Z2363,Z3868⟩,⟨(R u82 Z907 82),Z1799,Z2691,Z4062⟩,⟨(R u18 Z1083 18),Z2030,Z2947,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1286 u81 81),Z2257,Z3521⟩,⟨Z650,(R u94 Z1530 94),Z2448,(R (R Z3918 u12 12) u76 76)⟩,⟨Z951,(R u98 Z1841 98),(R u119 Z2742 119),Z4120⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2076,Z2981,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,(R u34 Z2119 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z404,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨(R u15 Z725 15),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3955⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R u127 (R u119 Z2834 119) 127),Z4156⟩⟩,⟨⟨Z173,Z1225,Z2174,Z3220⟩,⟨(R (R Z509 u66 66) u76 76),Z1403,Z2345,Z3799⟩,⟨(R u15 Z787 15),Z1754,Z2654,Z4044⟩,⟨(R Z1048 u17 17),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u119 Z2891 119),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1256 u17 17),Z2224,Z3445⟩,⟨Z618,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2368,Z3901⟩,⟨Z922,(R u34 Z1810 34),(R Z2699 u114 114),Z4069⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2053,(R (R Z2960 u123 123) u125 125),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1302 18),(R Z2271 u76 76),Z3547⟩,⟨Z654,(R u94 Z1535 94),(R (R (R Z2458 u47 47) u64 64) u176 176),(R (R Z3925 u12 12) u76 76)⟩,⟨Z963,(R u39 Z1866 39),Z2756,Z4124⟩,⟨(R u119 Z1162 119),(R Z2086 u33 33),Z2992,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1208,(R u34 Z2131 34),Z3117⟩,⟨(R u1 Z420 1),Z1375,Z2329,Z3704⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u94 Z1646 94),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3959⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u127 (R u119 Z2847 119) 127),Z4160⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1230,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3224 u125 125) u128 128)⟩,⟨Z528,(R Z1420 u12 12),Z2354,Z3817⟩,⟨Z818,Z1766,Z2665,Z4049⟩,⟨Z1058,(R u39 Z2014 39),Z2921,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2231,Z3493⟩,⟨(R u15 Z622 15),(R u94 Z1478 94),Z2376,Z3908⟩,⟨Z935,(R u98 Z1827 98),Z2719,Z4075⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2057,Z2965,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u39 Z319 39),(R u94 (R u82 Z1319 82) 94),Z2281,Z3560⟩,⟨(R Z666 u79 79),(R u94 Z1540 94),Z2474,(R (R Z3934 u12 12) u76 76)⟩,⟨Z970,(R Z1877 u33 33),Z2767,Z4130⟩,⟨(R Z1176 u95 95),Z2093,Z2998,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1189,Z2106,(R Z3016 u114 114)⟩,⟨(R (R Z352 u79 79) u103 103),Z1341,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3632⟩,⟨(R (R Z694 u30 30) u142 142),(R u94 Z1547 94),(R Z2487 u128 128),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u18 Z983 18),Z1905,Z2781,Z4137⟩⟩,⟨⟨(R u65 Z125 65),Z1214,(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2335,Z3749⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1735 98),(R u119 Z2627 119),Z4030⟩,⟨Z1032,(R u98 Z1948 98),Z2875,Z4165⟩⟩,⟨⟨(R u1 Z211 1),Z1241,Z2211,Z3323⟩,⟨(R Z536 u12 12),Z1429,Z2359,Z3849⟩,⟨(R (R Z826 u76 76) u79 79),(R (R Z1793 u97 97) u103 103),Z2681,Z4059⟩,⟨(R Z1074 u81 81),(R u39 Z2021 39),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z1074 u81 81)⟩⟩,⟨⟨Z300,Z1280,Z2252,Z3505⟩,⟨(R u15 Z633 15),(R u94 Z1527 94),Z2381,Z3915⟩,⟨(R Z941 u17 17),(R u98 Z1838 98),(R u119 Z2727 119),Z4115⟩,⟨Z1141,Z2067,Z2972,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1196,(R Z2114 u97 97),Z3091⟩,⟨Z401,Z1355,Z2309,Z3641⟩,⟨(R u94 Z707 94),Z1623,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3950⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R Z2802 u114 114),Z4153⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u98 Z2160 98),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z450 65),Z1398,Z2342,Z3773⟩,⟨(R u15 Z781 15),Z1746,Z2647,Z4039⟩,⟨Z1043,(R u39 Z1971 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z1043⟩⟩,⟨⟨(R u65 Z226 65),Z1248,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1444 u76 76),Z2364,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2693,Z4063⟩,⟨(R u18 Z1088 18),Z2031,Z2948,(R u18 Z1088 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1288,Z2261,Z3524⟩,⟨Z651,(R u94 Z1532 94),Z2450,(R (R Z3922 u12 12) u76 76)⟩,⟨Z952,Z1852,(R Z2751 u125 125),Z4121⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2077,(R Z2989 u50 50),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R u34 Z2122 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z405,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R u15 Z726 15),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3956⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),(R u127 (R u119 Z2837 119) 127),Z4157⟩⟩,⟨⟨Z174,Z1226,Z2179,(R u94 Z3221 94)⟩,⟨Z512,Z1407,Z2348,Z3800⟩,⟨Z791,(R u39 Z1763 39),Z2655,Z4045⟩,⟨Z1051,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2901,Z1051⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u17 17),Z2226,Z3488⟩,⟨(R u15 Z619 15),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2369,Z3902⟩,⟨Z924,(R u34 Z1811 34),Z2700,Z4070⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2054,(R (R Z2961 u123 123) u125 125),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1303 18),(R Z2273 u76 76),Z3550⟩,⟨Z663,(R u94 Z1536 94),(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z964 u81 81),(R u39 Z1867 39),Z2757,Z4127⟩,⟨Z1167,(R Z2088 u33 33),Z2994,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1210,(R u34 Z2132 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1381,Z2330,Z3706⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R (R Z1657 u95 95) u128 128),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3960⟩,⟨Z1021,(R u98 Z1938 98),(R u127 (R u119 Z2850 119) 127),Z4161⟩⟩,⟨⟨Z194,Z1231,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3317⟩,⟨(R u15 Z529 15),Z1421,Z2355,Z3823⟩,⟨Z819,(R Z1770 u33 33),(R Z2670 u50 50),Z4050⟩,⟨Z1063,(R u39 Z2016 39),Z2922,Z1063⟩⟩,⟨⟨Z244,Z1268,Z2235,Z3495⟩,⟨Z628,(R u94 Z1479 94),Z2377,Z3909⟩,⟨Z936,(R u98 Z1828 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4076⟩,⟨Z1129,(R Z2058 u103 103),Z2966,Z1129⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1323 82),Z2283,Z3561⟩,⟨(R Z667 u79 79),(R u94 Z1541 94),(R (R Z2482 u111 111) u128 128),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u18 Z971 18),Z1886,Z2768,Z4131⟩,⟨Z1182,Z2096,Z3003,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1190,Z2109,(R Z3017 u114 114)⟩,⟨Z353,Z1343,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3633⟩,⟨(R (R Z695 u30 30) u142 142),(R u94 Z1551 94),Z2488,Z3944⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2787,Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1215,(R u98 Z2151 98),Z3177⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2337,Z3756⟩,⟨Z777,(R u98 Z1736 98),(R u119 Z2632 119),Z4032⟩,⟨Z1037,(R u98 Z1949 98),Z2878,Z4166⟩⟩,⟨⟨(R u1 Z212 1),Z1242,(R (R Z2217 u111 111) u123 123),Z3324⟩,⟨Z554,Z1433,Z2361,Z3854⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1794 u97 97) u103 103),Z2682,Z4060⟩,⟨Z1076,Z2025,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1076⟩⟩,⟨⟨(R u15 Z305 15),(R Z1282 u81 81),Z2254,Z3506⟩,⟨(R u15 Z634 15),(R u94 Z1528 94),Z2435,Z3916⟩,⟨Z948,(R u98 Z1839 98),(R u119 Z2738 119),Z4118⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2070,Z2977,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1197,(R Z2115 u97 97),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z402,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R u94 Z713 94),(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3951⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2804 u114 114),Z4154⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2170,(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),Z1399,Z2343,Z3774⟩,⟨(R u15 Z785 15),(R u39 Z1751 39),Z2652,Z4040⟩,⟨(R Z1044 u17 17),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1251,(R (R Z2222 u111 111) u123 123),Z3422⟩,⟨(R (R Z561 u76 76) u79 79),Z1447,Z2365,Z3896⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),(R Z2696 u114 114),Z4064⟩,⟨(R u18 Z1089 18),Z2051,Z2958,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1290 18),Z2266,Z3545⟩,⟨Z652,(R u94 Z1533 94),Z2453,(R (R Z3923 u12 12) u76 76)⟩,⟨Z960,(R u39 Z1854 39),Z2753,Z4122⟩,⟨Z1156,Z2080,(R Z2990 u50 50),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1203,(R u34 Z2125 34),Z3111⟩,⟨Z406,Z1369,(R Z2327 u125 125),Z3697⟩,⟨(R u15 Z729 15),(R u94 Z1643 94),Z2594,Z3957⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u127 (R u119 Z2841 119) 127),Z4158⟩⟩,⟨⟨Z186,Z1227,Z2185,(R u94 Z3222 94)⟩,⟨(R u15 Z524 15),Z1412,Z2349,Z3810⟩,⟨Z793,(R u39 Z1764 39),Z2656,Z4046⟩,⟨Z1052,Z2011,(R Z2911 u128 128),Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2228,Z3489⟩,⟨(R u15 Z620 15),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2370,Z3903⟩,⟨Z926,(R u34 Z1813 34),Z2706,Z4073⟩,⟨(R u82 Z1115 82),Z2055,(R Z2962 u123 123),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1311 u30 30) u154 154),(R Z2275 u76 76),Z3553⟩,⟨Z664,(R u94 Z1538 94),(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z966 u81 81),(R u39 Z1868 39),Z2761,Z4128⟩,⟨(R u119 Z1168 119),(R Z2089 u33 33),Z2995,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1211,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),Z2331,Z3726⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1719 34),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4019⟩,⟨Z1023,(R u98 Z1942 98),(R u119 (R Z2855 u103 103) 119),Z4162⟩⟩,⟨⟨(R u1 Z205 1),Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3318⟩,⟨(R u15 Z530 15),Z1424,Z2356,Z3842⟩,⟨Z823,Z1780,(R Z2671 u50 50),Z4054⟩,⟨Z1064,(R u39 Z2017 39),Z2932,Z1064⟩⟩,⟨⟨Z276,Z1273,Z2240,Z3496⟩,⟨(R u15 Z630 15),(R u94 Z1481 94),Z2378,Z3912⟩,⟨Z937,(R u98 Z1829 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4077⟩,⟨Z1130,(R Z2060 u103 103),Z2968,Z1130⟩⟩,⟨⟨Z329,(R u94 (R u82 Z1325 82) 94),Z2285,Z3582⟩,⟨(R Z668 u79 79),(R u94 Z1542 94),(R (R Z2484 u111 111) u128 128),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u18 Z972 18),Z1887,(R Z2776 u50 50),Z4132⟩,⟨Z1184,Z2097,Z3004,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R Z2111 u97 97),Z3071⟩,⟨Z363,Z1344,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3635⟩,⟨(R u94 Z700 94),(R u94 Z1552 94),Z2499,Z3945⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2793,Z4139⟩⟩,⟨⟨(R u65 Z127 65),Z1216,(R u98 Z2154 98),Z3194⟩,⟨(R u65 Z447 65),Z1394,Z2339,Z3765⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),(R u119 Z2633 119),Z4034⟩,⟨Z1038,(R u39 Z1962 39),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4167⟩⟩,⟨⟨(R u1 Z213 1),Z1245,(R (R Z2219 u111 111) u123 123),Z3325⟩,⟨Z558,Z1438,Z2362,Z3866⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),Z2690,Z4061⟩,⟨(R u18 Z1077 18),Z2028,Z2946,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1285 u81 81),Z2255,Z3517⟩,⟨Z643,(R u94 Z1529 94),Z2446,Z3917⟩,⟨Z949,(R u98 Z1840 98),(R u119 Z2739 119),Z4119⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2074,Z2978,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1199,Z2117,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z403,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2324 u111 111),Z3644⟩,⟨Z719,(R (R (R (R Z1629 u30 30) u31 31) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3952⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R Z2805 u114 114),Z4155⟩⟩,⟨⟨Z139,Z1224,Z2172,(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190)⟩,⟨Z469,Z1401,Z2344,Z3793⟩,⟨(R u15 Z786 15),(R u39 Z1752 39),Z2653,Z4041⟩,⟨(R Z1046 u17 17),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u119 Z2888 119),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),Z1254,Z2223,Z3427⟩,⟨(R (R Z563 u76 76) u79 79),Z1464,Z2367,Z3900⟩,⟨Z917,(R u34 Z1802 34),(R Z2697 u114 114),Z4068⟩,⟨(R u18 Z1095 18),Z2052,(R (R Z2959 u123 123) u125 125),(R u18 Z1095 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1297 18),Z2270,Z3546⟩,⟨Z653,(R u94 Z1534 94),(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z3924 u12 12) u76 76)⟩,⟨Z961,(R u39 Z1855 39),Z2755,Z4123⟩,⟨(R u119 Z1159 119),Z2083,(R Z2991 u50 50),(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1205,(R u34 Z2128 34),Z3113⟩,⟨(R u1 Z417 1),Z1370,(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨(R u15 Z735 15),(R u94 Z1644 94),Z2598,Z3958⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u127 (R u119 Z2843 119) 127),Z4159⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1228,(R (R (R Z2191 u47 47) u59 59) u171 171),(R u94 Z3223 94)⟩,⟨(R u15 Z525 15),(R Z1418 u12 12),Z2351,Z3813⟩,⟨Z817,(R u39 Z1765 39),Z2664,Z4048⟩,⟨Z1057,(R u39 Z2013 39),Z2912,Z1057⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2229,Z3491⟩,⟨(R u15 Z621 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2371,Z3907⟩,⟨Z934,(R u98 Z1826 98),Z2707,Z4074⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2056,(R (R Z2964 u123 123) u125 125),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1316 82),Z2276,Z3559⟩,⟨(R Z665 u79 79),(R u94 Z1539 94),Z2472,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z967 u81 81),Z1872,Z2762,Z4129⟩,⟨(R u119 Z1171 119),Z2091,Z2997,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1212,(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),Z2332,Z3742⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 Z1723 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4024⟩,⟨Z1025,(R u98 Z1943 98),Z2859,Z4163⟩⟩,⟨⟨(R u1 Z206 1),Z1236,Z2200,Z3319⟩,⟨(R u15 Z531 15),Z1425,Z2357,Z3847⟩,⟨(R (R Z824 u76 76) u79 79),Z1781,(R Z2673 u50 50),Z4055⟩,⟨Z1069,(R u39 Z2019 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z1069⟩⟩,⟨⟨Z282,Z1274,(R Z2247 u12 12),Z3498⟩,⟨(R u15 Z631 15),Z1490,Z2379,Z3913⟩,⟨(R Z938 u17 17),(R u98 Z1836 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4078⟩,⟨Z1132,Z2064,Z2969,Z1132⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2294,Z3586⟩,⟨Z671,(R u94 Z1545 94),(R (R Z2485 u111 111) u128 128),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u18 Z974 18),Z1898,(R Z2778 u50 50),Z4135⟩,⟨Z1186,Z2102,(R Z3013 u114 114),Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
