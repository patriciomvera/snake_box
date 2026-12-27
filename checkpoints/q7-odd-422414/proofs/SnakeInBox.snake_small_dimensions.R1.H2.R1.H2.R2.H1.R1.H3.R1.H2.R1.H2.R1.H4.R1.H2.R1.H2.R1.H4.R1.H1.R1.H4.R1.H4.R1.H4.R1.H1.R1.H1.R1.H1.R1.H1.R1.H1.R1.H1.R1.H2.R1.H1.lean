import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1417357) (lf 1728595) (lf 13872528070710125068344)) (node (lf 79174434898054) (lf 133602945163411) (lf 136903762043093) (lf 3162419)) (node (lf 119307280490633) (lf 9150449853405299277976) (lf 1892455) (lf 3457393)) (node (lf 10847144907794660253702) (lf 5973352521) (lf 139104396091597) (lf 1523770))) (node (node (lf 13355835527) (lf 96218677297294) (lf 1744981) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 1558295504352788506) (lf 3522881)) (node (lf 120407060603027) (lf 16980074669) (lf 66528037642343) (lf 3391869)) (node (lf 3288670247) (lf 7181279307) (lf 132506990739632) (lf 128655075131446))) (node (node (lf 5033287691) (lf 132503030849709) (lf 1761367) (lf 3162371)) (node (lf 14161240211) (lf 1515577) (lf 8389369885) (lf 3162451)) (node (lf 10805813397) (lf 35737953509409) (lf 1117024664621465768) (lf 105562780467216)) (node (lf 1400875) (lf 7315628109) (lf 134156727894194) (lf 136352327729216))) (node (node (lf 112710479093899) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3490077)) (node (lf 118207768879251) (lf 106115288719513) (lf 6241787937) (lf 3490145)) (node (lf 106113677893777) (lf 1630279) (lf 129758144315562) (lf 131951596797976)) (node (lf 129204361715851) (lf 1712209) (lf 139104664576213) (lf 131957099724906)))) (node (node (node (lf 9799024774) (lf 26941189349415) (lf 63228026216531) (lf 136905641107641)) (node (lf 82209907356971112272592904) (lf 1482805) (lf 136903762043033) (lf 3473719)) (node (lf 7969822186296669536392) (lf 172627285327898) (lf 1612345848116068390) (lf 3359091)) (node (lf 100616656707719) (lf 14564270279) (lf 1080994218401956012) (lf 1884262))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 7852499029) (lf 139104597410012)) (node (lf 5570207763) (lf 30239992635415) (lf 14698504347) (lf 3227973)) (node (lf 120409073868947) (lf 12953428125) (lf 66528037642281) (lf 3383707)) (node (lf 7046897705) (lf 12175328519691929477130) (lf 1990771) (lf 105565599039546))) (node (node (lf 11476770955) (lf 106114751783057) (lf 1540279456911474710) (lf 3326211)) (node (lf 86321931657363) (lf 35737953558553) (lf 121510733389981) (lf 3473751)) (node (lf 8117288054694580748428) (lf 11806492703664302850080) (lf 1925227) (lf 131951059927056)) (node (lf 32438747488267) (lf 13758980237) (lf 133605831098546) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 63225878454323) (lf 5973401673) (lf 3260709)) (node (lf 118209782145171) (lf 136901614297241) (lf 1585337443753328672) (lf 3342691)) (node (lf 105563922071696) (lf 6912925767) (lf 68727060930667) (lf 100066027552796)) (node (lf 1053944578930204810) (lf 7583965257) (lf 139104933028021) (lf 138554572243056)))) (node (node (node (lf 4764852231) (lf 1360113478899417102) (lf 12470512453668838203410) (lf 136905573990584)) (node (lf 114908697059465) (lf 1482931) (lf 977398781112287384) (lf 3506491)) (node (lf 32437539397651) (lf 102816283967642) (lf 128108608413863) (lf 3342709)) (node (lf 127005875364007) (lf 15638077641) (lf 13577380161132188991568) (lf 2031736))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 14295916693) (lf 1056893)) (node (lf 5570256915) (lf 1396146124410372118) (lf 6241869901) (lf 3244363)) (node (lf 981886983818403978) (lf 16979959965) (lf 132506789404873) (lf 3506559)) (node (lf 15637749927) (lf 119860459298954) (lf 1666395641519816754) (lf 131953878499386))) (node (node (lf 13624270987) (lf 132504104607917) (lf 119311441748119) (lf 3514795)) (node (lf 954862087250813074) (lf 66524816023605) (lf 1135028616763703500) (lf 3391835)) (node (lf 35736342732817) (lf 106115221553312) (lf 1630362445917274154) (lf 1245208)) (node (lf 102816082665643) (lf 15906611405) (lf 68727597867093) (lf 133055537627226))) (node (node (lf 1171471) (lf 11289920813158069854226) (lf 66526426882073) (lf 3244331)) (node (lf 963870385950048390) (lf 106115288604825) (lf 1859683) (lf 3359083)) (node (lf 1482921) (lf 118210990497927) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 7315267629) (lf 7583965261) (lf 1135043461982617780) (lf 7315267629)))) (node (node (node (lf 11208302727) (lf 96768768688294) (lf 133605092909203) (lf 14020102025498824900700)) (node (lf 97317584773257) (lf 12416622741) (lf 50033349713947) (lf 3408193)) (node (lf 50031738707979) (lf 16980123835) (lf 1044962122311188646) (lf 3449251)) (node (lf 1035927981531660455) (lf 15638012041) (lf 132507057856721) (lf 102266795671606))) (node (node (lf 900812294115631238) (lf 62126769446953) (lf 16443482325) (lf 8658034753)) (node (lf 10403111059) (lf 101167352135846) (lf 8389369941) (lf 3408207)) (node (lf 10478164982626875818004) (lf 1135012671697289372) (lf 136905372803273) (lf 1179664)) (node (lf 12416524425) (lf 5436448843) (lf 134706483716275) (lf 119859653066816))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 14430134471) (lf 3277077)) (node (lf 47832446984211) (lf 106115288719541) (lf 1794263) (lf 3375457)) (node (lf 4362346521) (lf 1679561) (lf 130307900137643) (lf 117657945423896)) (node (lf 129205167038635) (lf 183623811153990) (lf 13724936103172250435636) (lf 131956831289446))) (node (node (lf 3154239499) (lf 133603213615283) (lf 8120901705) (lf 3440943)) (node (lf 88520954929289) (lf 7084382990303170461848) (lf 133606435250403) (lf 3309933)) (node (lf 56628003282983) (lf 126457260597382) (lf 132507057873069) (lf 136349911810076)) (node (lf 15906218155) (lf 131955422757064) (lf 66528305946681) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 1941677) (lf 63227757764691) (lf 13872528070709319761976)) (node (lf 95667176464522) (lf 133603213598867) (lf 119311441764505) (lf 3359031)) (node (lf 6789122479188201341064) (lf 1531963) (lf 57731273252903) (lf 3482023)) (node (lf 100617059377319) (lf 7047094345) (lf 139104396091565) (lf 1572928))) (node (node (lf 11208417415) (lf 1450033) (lf 6241820755) (lf 16980549869)) (node (lf 7674638256168252850316) (lf 1499191) (lf 14832853203) (lf 3547567)) (node (lf 102814874558603) (lf 16980074653) (lf 62129454243913) (lf 3416479)) (node (lf 7046766631) (lf 7181393995) (lf 132506990543024) (lf 131953610063926))) (node (node (lf 2885902347) (lf 106114751783081) (lf 48934106587159) (lf 3187075)) (node (lf 14161436819) (lf 35737953558581) (lf 139103053766869) (lf 3342675)) (node (lf 14832378013) (lf 1441222253865271344) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 32438747504683) (lf 14027432139) (lf 134156727763122) (lf 138551351017536))) (node (node (lf 95118293082253) (lf 8855301943827363070096) (lf 1777753) (lf 3522845)) (node (lf 100615582834823) (lf 136902151184567) (lf 5973352481) (lf 3514795)) (node (lf 106113677861009) (lf 5839069255) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 129205167022219) (lf 663629) (lf 139104664576181) (lf 136355146301546)))) (node (node (node (lf 1543577607) (lf 26941189349391) (lf 63227757748243) (lf 136904835801273)) (node (lf 82209907429036952849072140) (lf 3825639445) (lf 136903762026649) (lf 3522871)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3391859)) (node (lf 127005875314855) (lf 15638012103) (lf 1135037413930401964) (lf 1917034))) (node (node (lf 22541129293831) (lf 62125695688745) (lf 14564368595) (lf 3129472)) (node (lf 1812127763) (lf 1396146674501828646) (lf 990912328639266970) (lf 3293509)) (node (lf 120409073868939) (lf 16980123821) (lf 13282196222757367775272) (lf 3408255)) (node (lf 11879653543) (lf 129207314784459) (lf 64329148555347) (lf 119859250413626))) (node (node (lf 13624254603) (lf 132504104607919) (lf 1540279456911376406) (lf 3350935)) (node (lf 99516339658901) (lf 66524816023607) (lf 139103053766813) (lf 3490135)) (node (lf 1318945) (lf 12953526449) (lf 59930564976683) (lf 136349106503696)) (node (lf 58827831894059) (lf 14832771277) (lf 2007157) (lf 126458467762266))) (node (node (lf 774704907479523466) (lf 32439284424723) (lf 8120901719) (lf 3309861)) (node (lf 118209782145159) (lf 106115288703129) (lf 1585337443753263136) (lf 3424615)) (node (lf 105563922038928) (lf 5839052807) (lf 68726792478797) (lf 102265050841116)) (node (lf 1417261) (lf 925777) (lf 136905641074869) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 133605092925651) (lf 136904768684216)) (node (lf 114909770817679) (lf 12148170901) (lf 1117012018828214424) (lf 3522875)) (node (lf 32437539397643) (lf 12953542837) (lf 127008828350631) (lf 3252619)) (node (lf 127005338427527) (lf 14027399305) (lf 13577380161132188991536) (lf 2064508))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 14832836821) (lf 8658067521)) (node (lf 10134659219) (lf 101717107957927) (lf 8389369947) (lf 3293515)) (node (lf 981886983751221386) (lf 864793395117523100) (lf 132506789404841) (lf 3539327)) (node (lf 12416589993) (lf 128656552321162) (lf 1666395641519685682) (lf 136351925076026))) (node (node (lf 11476885643) (lf 132503030833297) (lf 14564384967) (lf 3547567)) (node (lf 954862087519248530) (lf 35737953443865) (lf 995415378645057692) (lf 3490139)) (node (lf 2214830097) (lf 630857) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 96218878664843) (lf 14832738445) (lf 68727597867061) (lf 136354072559706))) (node (node (lf 1140973579) (lf 102816619602099) (lf 8120901717) (lf 3326251)) (node (lf 1253401) (lf 136902151184553) (lf 63229100089443) (lf 3391851)) (node (lf 1482925) (lf 127007083520135) (lf 13429788191944845393964) (lf 126454307012636)) (node (lf 11879686315) (lf 7583965201) (lf 2039929) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 133605361344659) (lf 1711438235534524524)) (node (lf 114910844559497) (lf 16443187381) (lf 1558296054712647754) (lf 3440961)) (node (lf 10404224881745549475850) (lf 12550840477) (lf 127558852591782) (lf 3187075)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 132507057856689) (lf 105565330604086))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 14832803989) (lf 1056881)) (node (lf 12013723795) (lf 101167352135830) (lf 6241820701) (lf 3440975)) (node (lf 10478164982626875817996) (lf 1135009372759752860) (lf 136905372803241) (lf 95667175669776)) (node (lf 15637881001) (lf 6241755211) (lf 134706483585203) (lf 126456722931776))) (node (node (lf 86321394720907) (lf 132504104607889) (lf 14430134423) (lf 3162391)) (node (lf 47832446984199) (lf 101717107974297) (lf 1786070) (lf 3408225)) (node (lf 4362346513) (lf 1745097) (lf 129207851638955) (lf 119856968712216)) (node (lf 129204227498123) (lf 183623811153934) (lf 139104933028083) (lf 133056342933606))) (node (node (lf 3154239495) (lf 133602810945683) (lf 5973286937) (lf 3457327)) (node (lf 119307817394327) (lf 9150449853405433594024) (lf 15705358563) (lf 3285391)) (node (lf 56628540203047) (lf 126458200121478) (lf 139104127639757) (lf 138548935098396)) (node (lf 1450157) (lf 114912656949392) (lf 66527500640313) (lf 1450157))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 47834460741651) (lf 136905641238745)) (node (lf 95667176464518) (lf 837769598330101906) (lf 136903762043081) (lf 3408183)) (node (lf 7969714099905612644488) (lf 172627285393450) (lf 1612345848116297798) (lf 3506545)) (node (lf 96218610196615) (lf 7047159881) (lf 132507057627309) (lf 1753174))) (node (node (lf 13355901063) (lf 35737416622125) (lf 7852466261) (lf 16980549853)) (node (lf 7674638256168252850312) (lf 31339772796967) (lf 14698569931) (lf 3178821)) (node (lf 120407060603019) (lf 12953493661) (lf 66527500755017) (lf 3473789)) (node (lf 3825606697) (lf 6107521035) (lf 132506722107568) (lf 136351656640566))) (node (node (lf 5033517067) (lf 97318524493969) (lf 48934106488855) (lf 3195139)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 121510733455517) (lf 3359063)) (node (lf 10537312397) (lf 1441222253865271328) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 58827026571307) (lf 14832738507) (lf 1099011914909499570) (lf 133055269191766))) (node (node (lf 112710479126669) (lf 1466419) (lf 5973401685) (lf 3178789)) (node (lf 118207768879239) (lf 101717107875993) (lf 1585337443753328720) (lf 3539297)) (node (lf 88521156264080) (lf 6912811079) (lf 129207784521898) (lf 138548666662936)) (node (lf 837765199746654346) (lf 7583965261) (lf 134706483601589) (lf 138554169589866)))) (node (node (node (lf 2617319431) (lf 26941189316623) (lf 63228026183699) (lf 136905574121688)) (node (lf 114908697059469) (lf 7852204085) (lf 136903761928345) (lf 3359035)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 128108608643271) (lf 3424627)) (node (lf 127004935774343) (lf 13490512009) (lf 1135039063399170220) (lf 1966192))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 14832804051) (lf 8658067577)) (node (lf 5570224147) (lf 1396146674501828630) (lf 1810525) (lf 3342661)) (node (lf 981870491076804746) (lf 16980123805) (lf 13282196226605859799080) (lf 3441023)) (node (lf 12416524455) (lf 129206375243915) (lf 64329148555315) (lf 126456320278586))) (node (node (lf 10403045515) (lf 132503030849681) (lf 1540278906820018198) (lf 3449251)) (node (lf 117108525703317) (lf 66524279136297) (lf 139103053717661) (lf 3211609)) (node (lf 35736342732825) (lf 12953460897) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 58827026554891) (lf 15906513101) (lf 68727597867123) (lf 128657491050586))) (node (node (lf 918828891648401546) (lf 63225878470707) (lf 5973401625) (lf 3326245)) (node (lf 819738705199775878) (lf 136902151184565) (lf 1585337443484827680) (lf 3457383)) (node (lf 160532187676712) (lf 6912794631) (lf 68727060930637) (lf 105563585773596)) (node (lf 3288703019) (lf 663569) (lf 1117027414004367540) (lf 138554706460786)))) (node (node (node (lf 4764917767) (lf 1360112928808026126) (lf 133605361361107) (lf 2072701)) (node (lf 97316510998665) (lf 16443154611) (lf 1794139) (lf 3350935)) (node (lf 50031738724379) (lf 12953542829) (lf 127558852821190) (lf 3375481)) (node (lf 127005875298439) (lf 15638143177) (lf 13577380161132188794928) (lf 105564793733166))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 16443449557) (lf 8658034801)) (node (lf 12013707411) (lf 101717107957911) (lf 6241869853) (lf 3342667)) (node (lf 1286173) (lf 1135012671697354924) (lf 136904835915977) (lf 83572547584016)) (node (lf 11879653513) (lf 128657491845258) (lf 1666395090623021106) (lf 138550948364346))) (node (node (lf 13624369291) (lf 106114751733905) (lf 14564384919) (lf 3383707)) (node (lf 1237015) (lf 66524816023593) (lf 1135028616763703452) (lf 3539291)) (node (lf 4362346525) (lf 696397) (lf 130307900334283) (lf 102264782405656)) (node (lf 129204361732267) (lf 15906480269) (lf 13724918087124272185396) (lf 138553095848026))) (node (node (lf 1140973575) (lf 100617462112403) (lf 5973385241) (lf 3359023)) (node (lf 48932092846101) (lf 136902151184537) (lf 194620672491619) (lf 3457387)) (node (lf 12081004712) (lf 127008023044231) (lf 139104396091627) (lf 131951865233436)) (node (lf 1417387) (lf 132505178579089) (lf 66528306077785) (lf 1417387)))) (node (node (node (lf 10134610055) (lf 96768768688270) (lf 981902380739747986) (lf 1711438235534524508)) (node (lf 6493974569610265067656) (lf 1482901) (lf 1558296054712647706) (lf 3473729)) (node (lf 10404368996933625331722) (lf 16980074677) (lf 127008761233574) (lf 3219847)) (node (lf 1035927981128999046) (lf 1663051) (lf 132506789224625) (lf 119858981978166))) (node (node (lf 1138699) (lf 106114751783085) (lf 16443416725) (lf 8657969217)) (node (lf 14161207443) (lf 101167352037526) (lf 8389369933) (lf 3457359)) (node (lf 10805813403) (lf 1135012671294636188) (lf 132506789159081) (lf 100065222246416)) (node (lf 15637749897) (lf 6241787981) (lf 133605898215603) (lf 128655746220096))) (node (node (lf 95117487743115) (lf 7084346957107568115856) (lf 118211661586583) (lf 3162395)) (node (lf 10256777027746147745798) (lf 136901614297269) (lf 6241853521) (lf 3440993)) (node (lf 88521223381137) (lf 1745101) (lf 129758144512202) (lf 126454038577176)) (node (lf 102816082649227) (lf 183623811121166) (lf 136905641320661) (lf 136354877866086))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 8120901657) (lf 3506479)) (node (lf 101715631349909) (lf 9150449853405433594008) (lf 16242229475) (lf 3375473)) (node (lf 56628003266567) (lf 1646665) (lf 139104127639725) (lf 1425454)) (node (lf 11879686285) (lf 131955422757008) (lf 13872528070710125199448) (lf 11879686285))))) (node (node (node (node (lf 1204363) (lf 1433647) (lf 63228026200147) (lf 136905641238713)) (node (lf 95667109314694) (lf 1089973376486105234) (lf 119311441666201) (lf 3424567)) (node (lf 7969822190145161576596) (lf 172627285393434) (lf 1612345848116297766) (lf 3539313)) (node (lf 127005338443943) (lf 14027399367) (lf 1135039063399415980) (lf 1785946))) (node (node (lf 13356032135) (lf 62125695688749) (lf 5973385237) (lf 16980484317)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 14698569883) (lf 3195205)) (node (lf 120409073885339) (lf 16980123829) (lf 66528037642313) (lf 3359103)) (node (lf 7046832169) (lf 7181262859) (lf 1085497268139327664) (lf 138550679928886))) (node (node (lf 9597722763) (lf 132503030849705) (lf 1540279456911474758) (lf 3227907)) (node (lf 10182981059645284720658) (lf 35737953558569) (lf 139103053766861) (lf 3424599)) (node (lf 14832345237) (lf 1441222253865205792) (lf 1117024664621220008) (lf 126453501706256)) (node (lf 58827831877675) (lf 15906480331) (lf 1099011914909499570) (lf 136353804124246))) (node (node (lf 112711552868493) (lf 32439284441139) (lf 66526426882133) (lf 3227941)) (node (lf 118209782161559) (lf 136901614297257) (lf 1585317652275527712) (lf 3162467)) (node (lf 105563922071704) (lf 56630687899719) (lf 1941613) (lf 1277980)) (node (lf 1053944579064430763) (lf 663625) (lf 139104933028053) (lf 136355548954736)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 12470512451469814947858) (lf 136905574121656)) (node (lf 88520417992841) (lf 12416622771) (lf 1117012018962530504) (lf 3391803)) (node (lf 1269787) (lf 12550824091) (lf 128108608643239) (lf 3309941)) (node (lf 100617059360903) (lf 14564335817) (lf 1974385) (lf 1982578))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 16443416787) (lf 8658067569)) (node (lf 3422773267) (lf 1396146674501730326) (lf 6241869909) (lf 3162443)) (node (lf 981886983818403986) (lf 16980025501) (lf 136905372803303) (lf 3473791)) (node (lf 11342766217) (lf 129207314768011) (lf 64329148424243) (lf 128655343566906))) (node (node (lf 11476787339) (lf 106114751766673) (lf 14564384979) (lf 3482023)) (node (lf 810733705035423890) (lf 66524279136281) (lf 139103053652125) (lf 3359067)) (node (lf 2214830105) (lf 106115288670369) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 10994736874783114616842) (lf 14027432077) (lf 68727329415221) (lf 131956025983066))) (node (node (lf 918828892453707914) (lf 63225878437907) (lf 66526426882121) (lf 3211559)) (node (lf 963853893275631750) (lf 136901614280857) (lf 12987084339227268874272) (lf 3309929)) (node (lf 1417385) (lf 127008023060679) (lf 68727060930605) (lf 117658213859356)) (node (lf 3288702989) (lf 7583965201) (lf 1135041812513849524) (lf 138555109113976)))) (node (node (node (lf 9597689991) (lf 792729753094504590) (lf 133605361377491) (lf 68727329366109)) (node (lf 114910844559501) (lf 1515701) (lf 51133398278171) (lf 3375425)) (node (lf 50031738707987) (lf 12953542813) (lf 127558852821158) (lf 3424633)) (node (lf 819750800968704134) (lf 14564270217) (lf 13577380161131920359472) (lf 131953073193006))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 14564368533) (lf 1056889)) (node (lf 14161191059) (lf 100617327796375) (lf 68725718605853) (lf 3359055)) (node (lf 51129237069837) (lf 1135012671697354908) (lf 136904835915945) (lf 85771570872336)) (node (lf 15637815465) (lf 1679437) (lf 134706483716307) (lf 117660629778496))) (node (node (lf 13624500363) (lf 132504104607913) (lf 119311441649815) (lf 3522833)) (node (lf 47832447000599) (lf 66524816023577) (lf 1135028616763637916) (lf 3318163)) (node (lf 2214797329) (lf 178126521466952) (lf 130307900334251) (lf 105563317338136)) (node (lf 102815948431499) (lf 8707854109071898132620) (lf 13724936101522781667380) (lf 128658296356966))) (node (node (lf 3154255887) (lf 133602945179827) (lf 66526426865689) (lf 3408175)) (node (lf 119307280507029) (lf 136901614182553) (lf 194621209395299) (lf 3244397)) (node (lf 1368103) (lf 117661167575174) (lf 132507057873101) (lf 133051376877596)) (node (lf 11611234445) (lf 132505178546321) (lf 66528306077753) (lf 11611234445)))) (node (node (node (lf 11208351879) (lf 96768768655502) (lf 1089990970819895442) (lf 1711438235534458972)) (node (lf 7674566190327676371080) (lf 2007221) (lf 1558296054712582170) (lf 3506497)) (node (lf 102814874558611) (lf 12550774941) (lf 1908841) (lf 3375485)) (node (lf 1384489) (lf 6107537483) (lf 132506990739664) (lf 126456051843126))) (node (node (lf 1812062219) (lf 97318524526737) (lf 9003002018649834406036) (lf 1056833)) (node (lf 12013756563) (lf 100617260679318) (lf 6241755165) (lf 3490127)) (node (lf 10537361557) (lf 1581121) (lf 136904835670185) (lf 102264245534736)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 134156727894226) (lf 131954281152576))) (node (node (lf 112709673787531) (lf 8855301943827497320616) (lf 14430036119) (lf 3244315)) (node (lf 100615582834835) (lf 106115288719529) (lf 6241853473) (lf 3473761)) (node (lf 106113677893785) (lf 14228750536) (lf 129758144512170) (lf 128653061865496)) (node (lf 129205167055019) (lf 183623408467982) (lf 136905641320629) (lf 138553901154406))) (node (node (lf 96216999387271) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 101715094446217) (lf 9150449853405433495704) (lf 16242262243) (lf 3408241)) (node (lf 56628540137479) (lf 7047028807) (lf 130307900154029) (lf 1490998)) (node (lf 15906250925) (lf 131955422724240) (lf 13872528070710125199416) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e56118823b0f29 0x1e5439d822f0e81 0x1e561f583d88e77 0x1d723f8c38f06bd) (w 0x1ca434b47f388fa 0x1f9c23e87608feb 0x1a8632986a08fef 0x1c5a3f9c7f30fb9)) (q (w 0x1fee34d87f98e32 0xd7a3fec4f90a29 0x1ca433a47ff890e 0x1c5c38c86dc9003) (w 0x1804401c4ed0dbb 0x201e29085fc900b 0x202632a87270c55 0x1b64405c7290e4d))) (q (q (w 0x203e276880d8c56 0x1ce2346c7290d19 0x204e3c6881187e6 0x142c376c64f0dd9) (w 0x202e4058714902b 0x1fd433a48178c56 0x20660d885468ceb 0x1bf240dc3c30fe1)) (q (w 0x18ac2cb87270e52 0x207e1eb835e903b 0xaf2410c1df0441 0x1572411c0e3031e) (w 0x8bc1a448258b6e 0x1f3c25a8774904f 0x20ae398862a9053 0x20b631586530e65)))) (q (q (q (w 0x20be3be81df0f01 0x1e04418c1cb0421 0x17ec2cb48338efa 0x1bf41a484ed0bf7) (w 0x2241ac6970db2 0x1c6c34048378506 0x9c60b682710cca 0x17c2340c2cb0555)) (q (w 0x174c30d48398536 0x14a42c9483b8c5a 0xe1c1bc422b8456 0x20fe12085a0907b) (w 0x21062b385690f9e 0x210e10e80510ac1 0x21160ea82410af2 0x167a423c28f0509))) (q (q (w 0x122430948498aea 0x21362ed85c29097 0x213e3e183170f69 0x1ea2428c2eb02e9) (w 0x1ea6427832d0646 0x213e39087230db5 0x1c7a429c5390c19 0xcb43c946558caa)) (q (w 0x1b8c37048558f06 0x13ac42cc69f10af 0x217638186bc90b7 0x1e0a42fc25706a1) (w 0x1b8c35f48618c7e 0x1a1a431c67d0d7f 0x1c8c34c46878c9a 0x49400446998e42))))) (q (q (q (q (w 0x48c00448658242 0x1ca43674867823e 0x1a42434c6d90d9f 0x1c8c34746518ca2) (w 0x194632886d290d7 0x19a2436c6cf0e3d 0x31c0b686590df6 0xd5c32586ac818f)) (q (w 0x1cb431546598cda 0x1bee416868a8cd3 0x1ffa396c2f110a1 0x64410c47ff8906) (w 0x2146327867a905b 0x4ba437c69d0426 0x1a0a097c131000e 0x1c6436341318e52))) (q (q (w 0x1b1639486c48d07 0xf3431446c78e2a 0x3c2438c35f0bda 0x1c0c39748738172) (w 0x84c33dc62b0cf6 0x19fe329867e90eb 0xafa43bc1d30439 0x131c1af48798322)) (q (w 0x21ee2358790898f 0x1c8243ec6c50db1 0x1224308487f8e46 0x220e0d881749103) (w 0x5d2396c3150e59 0x1a941ab4885847a 0x22261788174910f 0x192e0b6864b0cd9)))) (q (q (q (w 0x19b61ab828b0d5a 0x2212445c5db0c21 0x177c44148858486 0xd1a441c6110c26) (w 0x77c10c488d90b2 0x22460ef8560911f 0x1702342c86b0d09 0x13e42af48938bb6)) (q (w 0x1ade39486b6912b 0x1c8c36848978db2 0x18cc31687c08da3 0x1e0c31c87909133) (w 0x227637585089137 0x227244fc5db0c19 0x14bc3c6464d8c9a 0x1e4244ec7890c76))) (q (q (w 0x16042d148a18c6e 0x61c299851a9147 0x229e1958174914b 0x34a454c1b702e9) (w 0x51e14e843b028e 0x64444282910571 0x22ae0c882208877 0x18ac1a387f50e4d)) (q (w 0x1fd6279878a8e4f 0xa4c06948ad8f1e 0x22c62648148915f 0x1692459c83d0b49) (w 0xe442a248b58362 0x1cc245bc5a30b42 0x18dc3f347318dc6 0x9f415d48b98c76)))))) (q (q (q (q (q (w 0xe542d248bb81be 0x193c38048bd871e 0x7d41018560917f 0x230e1e6858c9183) (w 0xc22378c7290de1 0x5c417e47298396 0x1c6438642fd85fe 0x124027809c85ff)) (q (w 0x23161e6858a8e1b 0xbea463c5a50b42 0x662464c16f02e6 0x195438448cb835a) (w 0x1c2614b833a8cab 0xd12466c1f302e9 0x1c6c32048cf8d2e 0x5b4000866511a3))) (q (q (w 0x7160e281cd11a7 0x1e4246ac47d0c01 0x1c8c38548d78b9a 0x236621b80d28e17) (w 0xd1a46bc8d70f25 0x233ac2110cea 0x13ba320c6430c82 0x21fc37f44ef88fa)) (q (w 0x1bfe2e5861a8c87 0x1d8a46dc1f303d1 0x1d4246ec2c90596 0x194c34948df859e) (w 0x1a4e2b3861e8ca7 0x142a46ac2cf11a9 0x1a3438f48e182f6 0x14c02a856491c7)))) (q (q (q (w 0x239e2b3861a91cb 0x23a602780510ac9 0x16c2475c2cb0691 0x193c34e48ed8b96) (w 0x23be0e082208c9f 0xaaa327c64f0e01 0x15d431446858d0a 0x23ce165878291e3)) (q (w 0x1bd2263c4c3098d 0x7ec10e46f58e06 0x6ac10e48f583ea 0x18a414f85ec91ef) (w 0x23e613683068bdb 0x1bca47dc1cb0aa1 0xe5c0df46f38e46 0x23f63298304872f))) (q (q (w 0x169247fc5310b3d 0x1c6c36049018446 0x147c28246c18d4a 0x1abe38d86ae9207) (w 0x24161c6838b037d 0x8bc3cb822d0e91 0x15a430f4797840e 0x242616787c0920f)) (q (w 0x1baa485c5690b29 0x10cc1af46eb8e32 0x243e0b98262921b 0x167c2d181b70a89) (w 0x244e0b783009223 0x184a48ac42d06bd 0x6ec2a149178a3e 0x154248cc60d0c22))))) (q (q (q (q (w 0x6b40cd45518dea 0xa5c1a8491b8576 0x446886a4923b 0xa7c2f846a586ae) (w 0x13c42e048d18c4a 0x248613f82be923f 0x5b2491c27f0621 0x10d431446598cb2)) (q (w 0x249e3298306924b 0x1f0a01bc03706bd 0xdda494c6310c7e 0x2234274492b8712) (w 0x13541ae84d6925b 0x135e1f984ec89ab 0x16fa382c6e30e09 0x1214306492f8872))) (q (q (w 0x6ec30849318a7e 0x3ac00449338c1a 0x9fc2e4493581d2 0x9d613a82ba926f) (w 0x202e315880b0c01 0x203427449398b9a 0x24f6368872a9277 0x12cc49fc62b0936)) (q (w 0xe9435249418c62 0x13e42df439f873e 0x250e1018174874b 0x162a4a2c6330689) (w 0x95c2d0494787a2 0x252e2b4854c9293 0x13b24a6c52f0b49 0x18aa4a7c44b10fa)))) (q (q (q (w 0x1c0e381872f8e5e 0x88c4a8c51f0b49 0x254e16b83490c06 0x16942cf81ff128d) (w 0x240e9817492ab 0x11f4401860292af 0x5c01d48038a42 0x8824acc0a70146)) (q (w 0x21a427448f791ee 0x1c14370495b893a 0x1c1613f85c08dc3 0x13aa4aec3eb0b29) (w 0x15f42f8495f87d6 0x1bec156496182ea 0x1af638186bc8df7 0x5d24b1c57902e9))) (q (q (w 0xfac2c8496585e6 0x25a625a893a92cf 0x248a4b5c05b00b1 0x14cc28b496d83c6) (w 0x25c61f384ec92df 0x18aa4b9c49509b5 0x25de39189758e56 0x25ee30d89798e42)) (q (w 0x112c31587310d95 0x24ea4bec3690e63 0x7e40f2497f8982 0x260e1bc84609303) (w 0x6244c2c2e50579 0x2626259893a930f 0x1cae39087230e55 0xd5a4c5c9790c31))))))) (q (q (q (q (q (q (w 0xd741d846ad8d5a 0x16340c6896e931b 0x1a6430f496f82ea 0x26460ac8345131f) (w 0x253a2ccc5990c19 0x1b2a4c9c0d702b2 0x1cac30f46cb8dc6 0x78c41b472b8c56)) (q (w 0xa1400381e4932b 0xc2c3298732932f 0x1a844a2430b8c56 0x1a8c34549998dca) (w 0x16662ee85988d17 0x184a4cdc1bb06a1 0x184a4cec51f08c6 0x1c0c380499f85ce))) (q (q (w 0x201a381c5910e03 0x8c0cd49a1902e 0x269615c82bb1347 0xae415d81711345) (w 0x269e1b484469347 0x141240bc8170c05 0x6cc15e49a98a42 0x145c0d686129357)) (q (w 0x62c28b49ad8a6e 0x9dc2e049af8a6e 0xfac27249b18bbe 0x1aa635483569367) (w 0x26ca4dac2ef02e9 0x1c8639087230db6 0x190e2c886430c31 0x145428b802706ed)))) (q (q (q (w 0x145440c851c8e47 0x1a3e4bb868e9033 0xc3414249778612 0x26de297860c9367) (w 0x18a24dcc80d09c9 0xe742b049bb8bb6 0x6c42a149bd8382 0x27062e5861c937f)) (q (w 0x270e2ef82770b85 0x21f6225887d09c9 0x16fa355c6ab06ad 0xa542f849c589e2) (w 0x17f24e3c5bf0b92 0xfd42d149c98dba 0x142c0d1852c9397 0x2034275452d8a0a))) (q (q (w 0x1b063608356939b 0x10fa369c6e30da5 0x130c31449cf819a 0x26664cc84e893a3) (w 0x157c2ae80570761 0x1a3e347830693a7 0x24f6315893d0939 0x1aec4eac3690f29)) (q (w 0x79238bc7170e32 0x2238cc30d03ea 0x14bc2cf49d78176 0xaec01182b893b3) (w 0x2776171861093b7 0x2342457c0b5115d 0x18d440348d18872 0x227644e88a0900f))))) (q (q (q (q (w 0x261a46ac63711a9 0x18d4115498781c6 0x135e31d84d68457 0x24b221dc34b0875) (w 0x18cc393492d8c7e 0x200e31b880293bf 0x20d24c9c46d1325 0x192400048358c72)) (q (w 0x191632280008c93 0x5b2000c6470001 0x199c0b646478cca 0x5b6335816c8ccb) (w 0x18aa1abc6a706ad 0x1b8c330462b8e66 0x195e35186568cc3 0x1b9a331c6a30cc5))) (q (q (w 0x1c6c32d46678e36 0x197638d865c8cb7 0xd5a322c71d0c89 0x1c4c00043578e3a) (w 0x199638986648003 0x1aca335c7130d51 0x1b5c35546a38dae 0x19ce34a86728d4f)) (q (w 0xd0a324c6950c91 0x18c44c446958c66 0x1aae0ca82848d53 0x30c00483750839) (w 0x1b5e0fa81748d67 0xc1a35cc6d10d71 0xad442346e3822a 0x1c4e00c819a8dcf)))) (q (q (q (w 0x24fa38dc6d112e9 0xf442d1471d8746 0x107406185c08e67 0x26264048696927f) (w 0x2786404871f0c39 0x5d24f1c7010b29 0x1b1c22449e584ae 0x9444f246c78c02)) (q (w 0x24be216892e93cf 0x27a62e0842f0b91 0x167c2d281ff0b15 0x27ae10185888b17) (w 0x27b608a871b093d 0x45430f886d093d 0x17744db486d896e 0x271620089c493df))) (q (q (w 0x10724c7c98f068d 0x17c42e149f1817a 0x6560ca82bc93e7 0x27d615e81bb0a8d) (w 0xd224fbc6bd07b5 0x10042e149f99312 0x19624fec26513f7 0x99448f49ff838e)) (q (w 0x28062b4872a923f 0x263a501c52f12a9 0x167c2d285670446 0x15a44f1498f8a5e) (w 0x28160d582b893c7 0x281e03a836d07b9 0x1b1a206c40d073d 0xbb44b246c781ae)))))) (q (q (q (q (q (w 0x28264c4834492cb 0x163249ec4091279 0x28362b28a0b83f2 0x1122507c01f0011) (w 0x284e4158a118d96 0x1bba363c2cf0d8d 0x1a9c37c4a158d4e 0xc940ba46f98ae2)) (q (w 0x28661288257142f 0x286e2b7856d0cb1 0x98250ec2230b2d 0x164250fc35103f6) (w 0xa5c0ba4a218ad2 0x27ae4f586289447 0x1842512c5e70c51 0x193c2cb4a278b96))) (q (q (w 0xda42824a298692 0x28b60fd81749457 0x26e2207c6c1081d 0x133c1af4a2f87d6) (w 0x22241a84a31899a 0x178420989ce9467 0x26160c58984939f 0x5d2492c4331249)) (q (w 0xd1251ac25904a6 0x1bdc2b84a3782b2 0xdbc29885148ae3 0x9b427885b09473) (w 0x28f61b785149477 0x168251fc35913a5 0xd22520c5a30722 0x96c2d243498446)))) (q (q (q (w 0x291627c855c9487 0x175a523c2230e4d 0x16fa524c603051a 0x17f2525c5e10826) (w 0x178c2e04a499492 0xef41dd83d8949b 0x1040078648949f 0x1042528c3dd07b2)) (q (w 0x294e223844b015a 0x2b42088a510d85 0x5d2056c4470896 0x9540ba44118356) (w 0x295619781748d87 0x295e2bb83ab0ab9 0xea252cc25b06a1 0x296e1ee83d90082))) (q (q (w 0x13a252ec84f09d1 0x42252fc34510b2 0xe741ed4a61915e 0x14741c5851694c7) (w 0x17c441c89a294cb 0x15d441288f09347 0x29141e289d2904b 0xe544244a6789f2)) (q (w 0x3840044a69871e 0x3240624a6b81ca 0x8e416a869494db 0x29c620089c694df) (w 0x29ce1d880070839 0xd0a53ac5f90c39 0x174450d82d50472 0x29de30f861d0ba6))))) (q (q (q (q (w 0x15942ae81d90b19 0x29ee2b6859094f3 0x162e1ac85310b15 0xae22f6c5810bd9) (w 0x2cc0694a7d84fe 0x13aa059c10b021a 0x13141af4a7f8982 0xf4450544c98992)) (q (w 0x183a505c55d0aca 0xd1430e82c10b96 0x1b9436d86a110fe 0x263e4c783e109d6) (w 0x19c63328671039d 0x27324c7c52f131d 0x1abc4434a8187d6 0x28542954a8394b6))) (q (q (w 0x285601381968a57 0x1452542c5810c51 0xa1a50ac517142a 0x2a1e15f82bd051e) (w 0xb04544c4630c21 0xd7a545c3451276 0x12041af4a8d8a72 0x14d451e4a8f890a)) (q (w 0x12e423284e4947b 0x14541c487229523 0x1234245835e9527 0x2a5e17a8350952b) (w 0x1fc254cc4631275 0x5d23f8c4330796 0x15ec1af4a9b85ee 0x2a7e17a8612953b)))) (q (q (q (w 0x2a862f482dd0c1d 0x1452551c6490d69 0x14442304aa58a3e 0x184c30882bd085e) (w 0x1842553c2e901ce 0xa7c2f74aa985ba 0x2ab64d681749557 0x267a557c2e702e9)) (q (w 0x6cc3094ab18a6e 0x2ace2ba853b0b42 0x157a55ac0330215 0x14fc0ba4ab789e2) (w 0x2aee19881749573 0x101c2064abd865e 0x1036012892a880f 0x19a255fc4530a29))) (q (q (w 0x177c5544ac185fe 0x2b0e4d68a149553 0x26ea562c41b0b91 0x21642764ac7898e) (w 0x2b2e29784fa9593 0x28820cac0e30329 0x9e42e14a2187d6 0x2a8c1d44acd8bbe)) (q (w 0x1040078355080a 0x1e541ee80ad088e 0x21f436c86b70d8a 0x272020c3eb09ca) (w 0x16044dd435580c6 0x24fc2df440586be 0x24fe13f89a490fb 0xd7a551c1b70a85)))))))) (q (q (q (q (q (q (q (w 0x14bc0cd4acf8aee 0x179c1af4ad18a76 0x15e412985a295a7 0x184c1748ac295ab) (w 0x131c512835e9587 0x2b5e3708594944b 0x15d45348925091d 0x2b6e2e6861c95b3)) (q (w 0x5d236ec6dd09d1 0x2b7e1958add864e 0x192a570c35b09a5 0xab211ac2350472) (w 0x1c3c2ea42398b5e 0xf144864ae38d4e 0x2b961f084e4921b 0xd7a573c5dd0b7d))) (q (q (w 0x24962ba8a69124a 0x170a534c2030b45 0xf1448a4ae984f6 0x2b0e2978ac2922b) (w 0x13b2575c6a70e1d 0x13b2576c5910dc2 0xe5440c4aef88d6 0x27242764af18a2a)) (q (w 0x17b61ae85ec9393 0x14dc579c2f70c25 0x2bde168864a95eb 0x135c57cc6e10b2d) (w 0x19441844afb87e6 0x2bf613282b88ca3 0x184a57fc9650c1d 0x18142cf4b0185e6)))) (q (q (q (w 0x17ba581c5810c52 0x2c1e3078b05886a 0x135e1f98ad709ad 0x187a56bc8bf12b9) (w 0x165a390c5690e42 0x45424e4b09922e 0x2c3627c88189617 0x2f601180bd0011)) (q (w 0x77c10f819309f5 0xa2c05480c6961f 0x6940f780f5084e 0xd1c09d8139093a) (w 0x1a8433186cf068a 0x19b2054c6e50db2 0x6940f783bf084e 0x2662063c13b0272))) (q (q (w 0x130449640f58982 0x4ee16b87a48273 0x1aa20f7c1df0621 0x216c1a3428b88fa) (w 0x262434a43bf8966 0x198e0e0821c884f 0x13aa336c3a3093d 0x14a450d485b87da)) (q (w 0x193c48549998a4e 0x9c605782708c9f 0x297e23e82d714bd 0x1872588c2d10689) (w 0x191a589c345051a 0x228a58ac2250452 0x8a40b648a387ea 0xa441884b17844a))))) (q (q (q (q (w 0x2a962788aa49633 0x2c6e21a842b0b7d 0x16258ec07f043d 0x93410e4b1f83c2) (w 0x2c8e27c8b1a9643 0x872592c1690205 0x10ac20e4b278482 0x87c46d82209653)) (q (w 0x2cae126821e91b7 0x27c2596c1870a2d 0xe8c2a949f18856 0x157c1e383b0965f) (w 0x225c1ed4b318aca 0x29265758a489667 0x2bae12a82f106a1 0x256250bc329142d))) (q (q (w 0x2cd605381bd0732 0x283259bc1b10339 0xd7a506ca4509f2 0x2c8c5498b39872a) (w 0x177c2e04b3b89f2 0x27144a54b3d84f2 0x27160c382189297 0xc5459fc31302e9)) (q (w 0x2d0e0fd85a29683 0x1b60a4820100d9 0x7125a2c1150e51 0x54c3b340af815e) (w 0x1ca44718906838b 0x5bc12088b68e53 0x2d261e183fa968f 0x2d2e0fd82910679)))) (q (q (q (w 0x17242df82950509 0x8ec3278346969b 0x2d3e0c882bc8c9f 0x65a5a8c1f90b41) (w 0x2d4e28a851d0362 0x2d4a5aac151068d 0x1a141834b5786de 0x15944c0855c8d0b)) (q (w 0x5f40bc88d29303 0x5f638585b282f3 0xaaa2d9c67f041d 0x8241824b5984da) (w 0x2aae3128aaa8413 0x14725adc2030b19 0xd1a5aec01f0042 0x5dc57e4b5f845a))) (q (q (w 0x194c107830515fb 0xf844a84b618cfe 0x2d8e133830492a3 0x66a567c8bd159d) (w 0x2ce43074b658a22 0x26cc2b14b39908e 0x15ec31483c50522 0x1294186856496cf)) (q (w 0xe5443e860f108e 0x30c5b3835f151e 0x2c6c2ed85c10b7e 0x2da6190817496cf) (w 0x18444998847051e 0x17042df80c316ce 0xf1c2b24b678bb6 0x1dc39c43c78abe)))))) (q (q (q (q (q (w 0x2db6117878296d7 0x165a5b7c36907b9 0x19ec10a4b7187de 0x150c0b889b28cf7) (w 0x17042df80c3072a 0x18ec1f58aec9367 0x21d60bd887495db 0x18ec1f58b3309d9)) (q (w 0xe541e3835e9667 0x158a4d9c9b31636 0xbdc0ba857f03b2 0xa3c1ac83ab0922) (w 0x158c2528a788ac7 0x211c58d8b67082e 0x16fc06189b30c1e 0x12cc3c944178b82))) (q (q (w 0x21f24d9c7870ac7 0x2c6c2df8417089e 0xc4958b52882f 0x2bb43c64a7983ca) (w 0x40c0a58b738a3e 0x64c28e80250036 0xa4c53c81e10012 0x14dc248817504f2)) (q (w 0x159c2bf83590c16 0x291450685651526 0x2d9c227887d094a 0x118c2e085bf0186) (w 0x183a20bc4171636 0xd7c29f88bd0366 0x159459e81d902ea 0x21f452b84a51672)))) (q (q (q (w 0x30c58d8417089e 0x157a20bc5c10b7e 0x18f43f4453f8af2 0x29e6101855e8c17) (w 0xa3c0ba884703b2 0x30c20b89330c22 0xf6a20bc5c10b7e 0x5543b34b3987d6)) (q (w 0x18ec4b34b758f06 0xf1c5ad855e92cf 0x193632686ba96ef 0x283a35dc8fd0c55) (w 0x283e10e8219009a 0x5d25bcc3690f11 0x38c15f4b7b83a2 0x27a441c4b7d831e))) (q (q (w 0x1b743004b7f8b82 0x2e060fa83108dbb 0x6b414782b305f5 0x2e1653283769707) (w 0x2e1e3dd83690f6d 0x8625c4c4f90a2d 0x18a25c5c1b3035a 0x75446d4b8d8406)) (q (w 0x160c5a34b8f8442 0x2e4e2be855e9723 0x12d43bd4b9583aa 0xd741fd477b8966) (w 0x1de423e874e972f 0x1f4c23e875a9733 0x2e7614782be9737 0xf6a3b5c4b50ed5))))) (q (q (q (q (w 0x15d42d04b9f8d6e 0x2e8e1d183d89743 0xafa5d2c3a307b5 0xfb42764ba7831e) (w 0x1dc426087d49753 0xda44a747718ef6 0x21fc349494f87c2 0x42c46c81029757)) (q (w 0x2eb60ef8b3091b3 0x27ea5d7c1df0ac9 0xe541cb49fb8b96 0x2ec61798350872f) (w 0x231a5d9c5690f15 0x1d9a5dac21903be 0x61458e4bb78982 0x77400481751773))) (q (q (w 0x1f40044bbb83a2 0x8745dfc07f177b 0x8c10f4bbb9776 0x17a455d4bc1803a) (w 0x12cc25a87930ece 0x2f160fc81749787 0xae45e3cbc113ad 0x9040ba4bc9857a)) (q (w 0x14fa5e6c2471797 0xe544df4bcf83aa 0x2e5a4dfc60f0c22 0xd641ff4bd186b6) (w 0xd2452043fd87fa 0x1a8443f86190ace 0x12cc27586e50db6 0x176c20f43498c7e)))) (q (q (q (w 0xd2426d879308c2 0xffe1ad85cb092a 0x13643c283691325 0x1400e83ff0f0e) (w 0x87c3c4804f0102 0x6b445287510efe 0x18fc17b8b8b05ce 0x1ce4116877d0446)) (q (w 0xfec1c389430c12 0xf8430385a1079a 0xffe14d822307fa 0x17c411186231481) (w 0x264e2f9829b06b6 0x20125e9c63f13f1 0x2e5a402c78508d6 0xff43c988390692))) (q (q (w 0x201426c87870be6 0xd261f0863f0b96 0x644402c1f50431 0x6ec17d854502ea) (w 0xff41fd85810b42 0x88c116877d1326 0x1ce419f83fd17a6 0xd261a485f30536)) (q (w 0xd243c883ff17a5 0x7e40ff82188693 0x87c02781e887ff 0x6b40b78b8b0a8b) (w 0x160c20849938366 0x1682208c59f0b4a 0x7ec5204b978a5e 0x23043c54bd58b06))))))) (q (q (q (q (q (q (w 0x18fc33a81cb17af 0x54419087811692 0x8b45b583310ece 0x2f5419587830e72) (w 0xe4059875097b3 0x8643c2801f08da 0x12d43c384d911ea 0x118c1a284eb0582)) (q (w 0x20ac40786a110ae 0x5a431f835d0c56 0x5cc5ec877d07f6 0x7ec0fa83e102de) (w 0xcc43b3873902a2 0x5465ea832b0f06 0x45427580a91275 0x2a631f8155096a))) (q (q (w 0x11ac5ecc4d90f09 0x1e442d0851f1392 0x289426186290b96 0x55431f80a90f0e) (w 0x1e0c0a883f506be 0x7ec19587810ece 0xf845ea83210662 0xa5c30740a98b06)) (q (w 0x130e0d985a682a3 0x24ca4e4c3e11399 0x6cc2d24a258c4a 0x203a5eac7f10a76) (w 0x56c1f68bdb8c7e 0x28d412b87390f06 0x2f5430786210b4e 0x14ec51284630fe2)))) (q (q (q (w 0x13b41f085a4944b 0x5641a2869f10ae 0x6cc3c187510c7e 0x183c16082f305ee) (w 0x28225eac4630a76 0x1d441648bdd82b2 0x1dfc31f8581152a 0x2f86116873897bf)) (q (w 0x26241a382230b41 0x2f7c191876702aa 0xf844074bdf8c7e 0x5541a382230b4e) (w 0x2f8e31f83230ece 0x16c25f2c8bd06bd 0x994560c8ad1582 0x6ac28b82b90f12))) (q (q (w 0x15d42c084ff17ca 0x2f8a5f2c78f0a76 0x172c2318be51312 0x179c5ef863f0c12) (w 0x2f5629d8bd50bb6 0x1e0a5efc4550579 0xd225eacbd50632 0x16942c0835f07ee)) (q (w 0x1e0c3a881590b42 0xb0417982f70366 0x2f5449986130bce 0xd2618e81750a76) (w 0x1dfc3c4826d1581 0x13fc0d682e70a2e 0x172c29d8ab30c26 0x1e3a5eac5db0f1e))))) (q (q (q (q (w 0x2f543c04ac19582 0x188c4a44bd58692 0x14ec5ea863f0f06 0xa5c3084bd59266) (w 0x2f540ba8be38bd2 0x18fc0aa893a97ab 0xb4c1b3865897cb 0x153c1a28505038e)) (q (w 0xef437986970dda 0x25d4404872f1276 0x1e0c0a6863f101e 0xcbc19388ad0ece) (w 0x1e143a884211636 0x16045478a9506be 0x147c23186290ace 0x1e2c27d85390512))) (q (q (w 0x14bc3c4860511e2 0xc9c5f28782829b 0x5342568a310ece 0x1e0429d853902ea) (w 0x5365ea84630692 0x5d20a8c5e902a1 0x71e0a68151144a 0xbcc3c1863f17b9)) (q (w 0x2a543a8860f0582 0x153a1b3c6290b02 0x18fc0e589750de6 0x1e243be8783115a) (w 0x145c2b38bcd04ae 0x13fc2cf85a50822 0x21243c583670bb6 0x56c5ed43678f02)))) (q (q (q (w 0x28d412b87390f06 0x10461b383e108c6 0x1e0c31f8159101d 0x1d442f3860f05e6) (w 0x16842c08a9506be 0xe3c1f084630822 0x2f541a4817506ce 0x5340a881c7029a)) (q (w 0x5461d18786829b 0x1e220e3c5c70f1d 0xfdc1af4349915a 0x18bc2b4870286cf) (w 0x10465478b28871f 0x1ff22e3c1cb0a9d 0x1e522f3c3950712 0x29141ce872f10ba))) (q (q (w 0x1e444e386350af6 0x2602381c4f91646 0x62c0c38285000e 0x26540ba85330a2e) (w 0x29142b28a0d03f2 0x237c2ff4a2589f2 0x202438187150212 0x172c1b084950762)) (q (w 0x1e4431a84f90b7e 0x237e26c87868e07 0x6f41bb878d0e06 0x299428f85330376) (w 0x5d40f281870a2e 0x1dfc0fa805709f2 0x9ec14080b50176 0x168a381c0050186)))))) (q (q (q (q (q (w 0xaf2594c533145a 0x2ca44fa4bd58376 0x271c43e85e3050a 0xec41ae83c30d66) (w 0x1c8c01280270ab2 0x1c0c004837306ea 0x1b5a359c4f900ae 0x16fc2f2828517aa)) (q (w 0x1acc1d5835f082a 0xdcc01380250e46 0x13e4381800906ea 0x1072359c30d00ae) (w 0x22381c377000a 0x1c0a4fac3750832 0x22594c35f0756 0xd641b989d30836))) (q (q (w 0x17244f489f51652 0x13e42ac80570d66 0x2f6e1d780088d67 0x84a539ca730836) (w 0x188c4e34bdd90c6 0xdbc1b98a730b7e 0x1acc1e3855f06b6 0x13641bb4be589f2)) (q (w 0x151a5f4c00517cf 0x25bc391816f0a7e 0x17845f4800906ea 0xebc20a85bf0bca) (w 0xf1c5f2835f0abe 0x25ea5f4c4f90d66 0x16fc3c985cb0c5a 0xc1bb84131496)))) (q (q (q (w 0x2f941af8be90762 0x1acc2af83c70ace 0x2892359c79109f2 0x104c52585bf0bca) (w 0x289627c835d13d2 0x285413b8b7f0575 0x145a5f2c1710a8e 0x1704142818b17aa)) (q (w 0x11745f285f102ea 0xd7c2bb857b138e 0x7840f18377144a 0x29140fc8003000e) (w 0x117627c86b30aca 0x27d45128a9d138d 0x1acc52284f906ea 0x1c0c2bd89c6944b))) (q (q (w 0x792381c4f906be 0x25bc2cd8279043e 0x159452281f9141a 0x13e44f4835d16ba) (w 0xfa41f28a488b37 0x1b1445f87150b22 0x1d4423884470d92 0x6ec20084310212)) (q (w 0x1e342a385bf0c6a 0x166c30a85750bc2 0x9438184211646 0xddc28f85110036) (w 0x117451287850e46 0x1e441b084f90b52 0xf963598a450ace 0x16fc2f285e112dd))))) (q (q (q (q (w 0x19aa218c35d082a 0x111c358846708de 0x1bf435b86c514b6 0x28439c83ef0b22) (w 0x271c31a81b70802 0xf342bd878d0a8e 0xd7c1db8a5707aa 0x147c5ae801b0862)) (q (w 0x15243c2872306ee 0x7e42b3879106c2 0x13e43598565148a 0xf9426c83e5092a) (w 0x2dac11180a087cb 0x1e32218c215041e 0x2dac1ee83ef0b4a 0x1cba22ec0a10e72))) (q (q (w 0x17042f187930c5a 0x6ac0ba8a1504ee 0x19f442886bf08ba 0x784024877d0862) (w 0x7e43c8836111d2 0x1acc2b281c1148a 0x5dc1c6838b070e 0x119e27c83e514ca)) (q (w 0x271c05f86210955 0x166e20d85bf0b92 0x4243a884710d8d 0x172420080bd016e) (w 0x61c3bf89810506 0x5d431a81ad0316 0x7e42ba85e30f1a 0x172c27c8565148a)))) (q (q (q (w 0x1b1c15d877e8cd7 0x2dc084875108e2 0x18b420080c3017a 0x19ac3c989c71072) (w 0x242cd887d0b96 0xe34532878508ce 0xd6c1c4836f06e6 0x1e443598a4507ca)) (q (w 0x7e455643e589f2 0xdcc5398a450aca 0x177427c83590712 0x2f12233c3e50bbe) (w 0x1c8c1e38a450a6e 0x27d4233835f1652 0xf942ef85dd09f2 0x61c4ca81e488cf))) (q (q (w 0x5d429b8517004e 0x222cdc3e509f2 0x2854013866b8502 0x7d42cd46b18a2e) (w 0x177c2ee835f078e 0x166e27c85c907ca 0x1ac4359c1d514f1 0x14d455684f902de)) (q (w 0x119c2e4859b0712 0x119e1f284f90bbe 0x166e2e08277082d 0x12944c646b189f2) (w 0x16fc5c789811652 0x9fc20b46c789f2 0x14dc35881750d8e 0xdcc5ae80270e46))))))))) (q (q (q (q (q (q (q (q (w 0x17044fa80c30012 0xf9427c84670b7e 0x15f40fa889488cf 0x170413b89af02ea) (w 0x1ac627c85db16ce 0x183422c853506ed 0x1c00185bf0822 0x76c2b283af078e)) (q (w 0x104627c83e508ce 0x14d453282b30c25 0x17741af83890d8f 0x5d40ed83c70822) (w 0xf942338277135e 0x26b44a1441189f2 0x157c1e3835f0712 0x17742ef8285132a))) (q (q (w 0x119c003800309f2 0x104420b841107ca 0x10c2208c3e509f2 0x6ac0d7845d10c6) (w 0x1240ba88c30efa 0x5dc0e081f903c2 0xd7c1b78a7288bb 0x119c0018565078e)) (q (w 0x13e420889e90b92 0x23a41b0845c8d93 0x14dc28b8057148a 0x119c36481db02ea) (w 0x10442e085df0d62 0x26b222ec4f907ca 0x11742bb835f117a 0x5d429b85170356)))) (q (q (q (w 0x1b2402b81db148a 0x10442e089e90bbe 0xf9627c83e508ce 0x10462bb853106bd) (w 0x10442a383591419 0x27a42ef845d8bc6 0x2d4c0ba82770b82 0x15c0f081db148a)) (q (w 0x13e428e81b10006 0x220edc3e50ffa 0x17040f280c30326 0x119e2ef8b3d0b7e) (w 0x9e4004819303c9 0x1b262df85c10186 0x119c36485e508b9 0x6c40fc855902ea))) (q (q (w 0xf943fe84f90a3a 0xa7c364445d83b6 0xf9427c851d02e6 0xaec5a9446783b6) (w 0x10742f880050c0e 0x5d40ea842f0b76 0x2f43fe81b108ce 0x76c27c83e50a3a)) (q (w 0x15663558008817b 0x19fc36a45e58186 0x2d7400c849b0862 0x2f420c80091786) (w 0xd7c1e183ab0f0e 0x17044f485f10a6a 0x7040bb84010bca 0x1174522839d03b6))))) (q (q (q (q (w 0x7640ea877d03ee 0x6c423381750c2a 0xf943fe84f90a3a 0x141408b52817b) (w 0x151a218c51d0ab2 0x1e4c2ed845d147e 0x172420d85c1017a 0x7640ed81d50862)) (q (w 0x14740d8846702ea 0x15661f287fd09f2 0x2dc22f2c0a90b45 0x8c410788010dfa) (w 0x245ae80a10e72 0x156431a83910732 0x1e442f2878d0a8e 0x172405e87930bb6))) (q (q (w 0x7643be84310b82 0x5d40f981f703aa 0x7040ed845d08ce 0x14740d881770a3e) (w 0x2f61f287fd09f2 0x192c23b87110bad 0x8ac30185ff044e 0x4c445f87150b26)) (q (w 0x1d4416782ab0d12 0x81c5a980230212 0x1dfc31a851d02ee 0xfbc05087388263) (w 0x1bf42c985910446 0x24474804b1012 0xa4c098877d0326 0x17041328277051e)))) (q (q (q (w 0xe441cc82890bc6 0x151c57881750c6a 0x15d42be87910f1a 0x147c2d486150d62) (w 0xf943fe851d0362 0x2f42af85670aca 0xf1c5ad404b89f2 0x13e405e855f0096)) (q (w 0x5d414889e88097 0x6c4025853f0822 0x157c1f287fd0a3a 0x27a2025c4f9017a) (w 0x14fc208817504f6 0xf943fe851d0362 0x12c27c80bd0abe 0xd6c2ee8b0c8263))) (q (q (w 0x271c29a835e83b7 0x16fc0ba857d03b6 0x14740d880c304f6 0xf1c2af83e50ffa) (w 0x4c402584f9017a 0x5cc2f1858c8097 0x27a41af853512c2 0xf1c098804b0b82)) (q (w 0x14740d880bd0abe 0x12e27c83e50ffa 0x11ac05ec6130f21 0x5cc19c413188c6) (w 0x18dc3f741db866e 0xb244fc42278c62 0x1cba115c1590c7e 0x151a13dc4f3102a)))))) (q (q (q (q (q (w 0xb8c30943378722 0x11ac23687628673 0xfbe23e875887cb 0xd42208c47d0ea1) (w 0xa1a218c24305be 0x117614a85bb0186 0x1f1a233c3690a11 0x1f921f2c3e507de)) (q (w 0xa5415c43ef8746 0x156622e82ba88ef 0x186a2c8c6fd0b21 0x13c10c45d78caa) (w 0xae405d82868cab 0x11ac3c24689857a 0x1d9c1f98a7e8d57 0x52c0b1815f0e72))) (q (q (w 0xbc072810a87e7 0x1b260f088428d63 0x1e2a32ac655043d 0x20cc10883db137a) (w 0x1df439c8b6b07da 0x1e24025878e8dab 0x183c21a8ace8e07 0x87a3acc613118e)) (q (w 0x231a3b1c1b70362 0x61c0ba47fd8a76 0x18ec35e480189f6 0x21440228210902b) (w 0x12cc357872f0752 0x203454884e5110e 0x1c0431d85950ada 0x20541ed83dd06c6)))) (q (q (q (w 0x14aa022c3eb0c76 0x56c39c43a986c6 0x22bc18b82848a57 0x278c0224701816a) (w 0x17ac1af404587d6 0x205612786c28bd7 0xbbc421c0cb0219 0xd742484961952a)) (q (w 0x11444f8496f86b2 0x260621c8aaa88a3 0x2baa4c6c52b0f05 0x17844e849af82c6) (w 0x27463198346937b 0x2b6a485c62f1215 0x18bc48349f18c5a 0x27d60ea8b26920f))) (q (q (w 0x1c02506c0eb174d 0x120c4e747018526 0x28963168b10939f 0x257a277c63709dd) (w 0x18fc51b495f8c76 0x26463188990946f 0x1ca2510c63b1441 0x18f432747298c5e)) (q (w 0x4e60aa81388c9f 0x1ff251fc1b117a9 0xda41d447fd82de 0x268631a89a08753) (w 0x190a49cc62d1271 0x18ec51746438c5e 0x29262408aa6945f 0x135a52fc63714bd))))) (q (q (q (q (w 0x18cc58944d78c76 0xfce31d83f294e7 0x1124a9c63912a5 0xc04240458c5e) (w 0x13344e740838106 0x273e3188a90810b 0xefa53fc63316bd 0x56452f43bf8c7e)) (q (w 0x2a4631986ba94bf 0xf724c7c63f131d 0x2a9e1b483ed00ee 0x2aae4f485f10b81) (w 0x141a543c18f150d 0xfb43a64aad89e6 0x2b6e1f68736959f 0x86432a81f903d1))) (q (q (w 0x2c461f68738961b 0x1682589c3c30761 0xa4415d4b29961a 0xa1c002819a96b7) (w 0x6440c188b696bf 0x1954040821e96e3 0x2f0e00e82bc974f 0x17225eac191137d)) (q (w 0xa044ab40c18182 0x2f5415e495784ee 0x2f960298a0e97ab 0x2fa628b8a650a8d) (w 0x159c2ae839d1671 0x2fb61d1878a97d7 0x157c2ae805703c9 0x2fc6297860e97df)))) (q (q (q (w 0xaea5f9c18f0011 0x16325fac60f052a 0x14725fbc55f078e 0x160c2f24b85970a) (w 0x2fe605c812c8bcb 0xea5fdc1d50431 0xf540374bfd8732 0x2ffe07382ba80df)) (q (w 0x2dfa600c5570b41 0x9cc0ba4c0384fe 0x301e29085fe980b 0xd4418a83130d85) (w 0x52c0a987390d87 0x22604c1550f06 0xc7c6024c0b9046 0x303e03f8220981b))) (q (q (w 0x304612782551809 0x9fc53e80230575 0x62460282ba9827 0xdd428d4c158046) (w 0xd242d84c1789f6 0x2f0e00f8bc28693 0x17be13f82730bdd 0x3066188804d11e9)) (q (w 0xaea60dc1fb0ca9 0x208260ec3110172 0x7fc2af482191d2 0x8c439c4c1f97ee) (w 0x204640885968463 0xae2074c0e90575 0x62c5c24c218322 0x18b44bc89f09847))))))) (q (q (q (q (q (q (w 0x12744fd861c92f3 0x2024369871f13f7 0x213c4f84c259056 0x1c7c4734c2789d2) (w 0x239e56088090abe 0x2b0629d8b070671 0x1d42614cb071561 0x1d9c0a78c0905e2)) (q (w 0xc541898175062e 0x30ae0948a0e9813 0x2722056c3690159 0xc643c984c10c62) (w 0x272660483170ece 0x30b62d185670e55 0x1e4c26086311392 0x95c18b87670632))) (q (q (w 0x272618a831302ea 0x130460486311501 0xc5c3b383190f26 0x1e2a4e4c9c90f1a) (w 0x30be3c78c098096 0x30c63078b050c25 0x286c4cc846f0bf9 0x9b4156446f8c5a)) (q (w 0x175e2eb85b09867 0x1842557c2dd155d 0x21bc1a14c3585f2 0xb940c182bc90df) (w 0x28562978a14986f 0x183a61cc32b0299 0xfd41af4c3b8bb6 0x5dc0e08218987b)))) (q (q (q (w 0x310631b89cc987f 0x310e0a9814f0e69 0x872622c637101d 0x311e001801f03d2) (w 0x1e82624c1150ecd 0x17dc2834ba5974a 0x1a1c37585b116b2 0x83c33b86790e16)) (q (w 0x72c13684f302f6 0x1eac3ce87d30f96 0xf6a33bc7cd0fa2 0x269233cc21110c6) (w 0x16cc3154c4b84ca 0x1e940bd87dc8b67 0x3136317872e8f4b 0x247a627c1ab0441))) (q (q (w 0x17fc34085070b96 0x1a063fc86870dd6 0x2e4a48fc2791499 0x7041074a4d83b2) (w 0x31460fd82189727 0xac260acc150579 0x1632055c0ab04d6 0x172c54443d587aa)) (q (w 0x215c38f861d09d2 0x314e41588090982 0x2461c980910071 0x1cee3cb873b0f7d) (w 0x20c43d0817b0fad 0x18cc21347978426 0x1e860d9825e884f 0xa12418c5690b8d))))) (q (q (q (q (w 0x6d412f4c55800e 0x27e262bc0a3013e 0x9fc2e14c598596 0x244e0b9891298b7) (w 0xffa328c651093d 0x12e43534c5d8322 0x318616b8a3698bf 0x1fee30187fb0685)) (q (w 0x1c421f8c3f114f5 0x13844834a7b846a 0x8fc122817498c7 0x1bf41f5890a98cb) (w 0x12e43564c679012 0x29ec2ea4c69897a 0xebc2b24a7b851a 0x25c623c897098d7))) (q (q (w 0x1a2262fc4bd18bd 0x149c3564c6d8b52 0x14541c3872298df 0x4e00981808e47) (w 0x60628b876317d1 0xb3616682c50c95 0x3062477c8ef0a9d 0x47c0044c1983ba)) (q (w 0x31ce058840e98e3 0xd7a56bcad70d39 0x10541af4c7594ca 0xf061e0857298ef) (w 0xdda2b9c1e10439 0x31e6532851d16ba 0xebc03e805b163d 0xe743ca4b1f824a)))) (q (q (q (w 0x2fae5f5896698f7 0x1dba166c2cd0d59 0x29d449d4c7d8982 0x31a453ac8090e3e) (w 0x28941a289710c96 0x233a4b8c8090db2 0x25c2467c80914ea 0x203a4b8c8090d2e)) (q (w 0x19942b84a2587d6 0x2e5c0fc88c68ae3 0x15dc1d5856094eb 0x17244f4841c98ff) (w 0x32061f689cc883b 0x27ea641c76f0982 0x5d24fdc87f0da2 0xca44444c858652))) (q (q (w 0x321e19283511113 0x15144e24c8982be 0x323662f816c9917 0x322664483251109) (w 0x1842647c4c11399 0xd7a176c5df05da 0xfd41fb8a9513de 0xe4c2d24c91929a)) (q (w 0x7c59b4c938732 0x325e54a8612992b 0x326617b85810a76 0x2a0264dc26d0d1d) (w 0x2e844c94c9d8c7e 0x12d44e64c9f8376 0x105c2b386fe9943 0x72c27b46ff912a)))))) (q (q (q (q (q (w 0x3c00a82150a16 0x2c54333865b01ba 0xabc5ac826704d6 0x2a2a007c17b0556) (w 0x1a3a00ac62b0d42 0x18ac345826b0156 0x109c152820e8157 0x2a44319862b0cfe)) (q (w 0x22f41e8835e81bb 0x13e437f420f8b46 0x9ae23c84e484cf 0x1aea23cc4b30c39) (w 0x16041af44f78396 0x1bfe29b8afe8cb7 0x168a545c0c30509 0x178463a4aff8aea))) (q (q (w 0x10cc1074b1589f2 0x31d642f8ade841f 0x1942476c4f111d9 0x13e45c24ca38746) (w 0x329e1128970994b 0x168a2ebc5670bad 0x7542b04ca9849a 0xd5c366847e9957)) (q (w 0x7cc0ff856086af 0x16942c28a8c83e7 0xfd41b3447f8b46 0xc12366c47f06cf) (w 0x270400a4a8d8396 0x19545e340158c7e 0x2f1e0c88b4f0572 0x1e840b881b71851)))) (q (q (q (w 0x13da12fc1f304be 0x1c7c00a4c299896 0x91c64f40159012 0x2f2632a8bc89897) (w 0x2264fc1771619 0xe545514cad81be 0x1422551c88b1876 0x15ec58a4caf82ee)) (q (w 0x14c41fb85a4962b 0x32ce11787269963 0x32d64ba86f30aa5 0x2c2637e84631611) (w 0x32de14882970571 0x23ea65cc1bb0b41 0x1441d848fb8746 0x32f60c186889977))) (q (q (w 0x2b7a3acc7590b41 0x1da265fc35104aa 0xfb440747698596 0x330e00c81089983) (w 0x24a443d814b1981 0x331e22084da998b 0xb0c163823302d9 0x23aa664c345068e)) (q (w 0xfb462248eb845a 0x331439c4ccb8f22 0x33062358cc0998b 0x1d9a666c6550011) (w 0x1e4c235892912fe 0x52c0ae8791199f 0xda413d87e299a3 0x33166688cc499a7))))) (q (q (q (q (w 0x5dc106821f0ef9 0x1692106c22300e2 0x317c6644cd18a76 0xfb440789cd08d2) (w 0x24a40a588090d2e 0x1e4c3bf815d0e72 0xaf40d88c0c9993 0xba4308860f01f6)) (q (w 0x335618f8174981b 0x304c259893d0f1d 0x48c09380090f0e 0x239a49ec8bb021e) (w 0x5d429b878909fa 0x2c14309831f061a 0x9fc1398c0d0b96 0x184a473c2e904ca))) (q (q (w 0xc7c07d81750362 0x239c15d82b90636 0x331466482e91252 0x15fc2b048e78f26) (w 0x23861b488e08aff 0x303a606c53b0eb1 0x16f420b4c0f83be 0x52c00a45bd8b76)) (q (w 0x2a543084cc99252 0x2edc6648cc499af 0x7ec5cb48e791ce 0x1dc44e64cc58406) (w 0x33661d58a949993 0x52473c8e70f25 0x94c3664cdb976e 0x15fe0ec857e99bb)))) (q (q (q (w 0x3202473c8e70f05 0x1e4c5db87390c62 0x13a4235874a99bf 0x2b6c577485b90b6) (w 0x2b3c5774ce18ef2 0x216c67084c10fde 0x2bbe12b8c0c90b7 0x337a606c3990071)) (q (w 0x337e0b1815f0296 0xaf2670c29f02e9 0x1a4c4a44ce38362 0x239e66f88e69293) (w 0x124266fc5370a35 0x18443078433072a 0x278625989e099cb 0x744673c23f0439))) (q (q (w 0x33ae236893a99d3 0x1d4a676c07d0439 0x1d5a09dc8dd0276 0x1d423a9c8dd1212) (w 0x76429f48dd81ae 0x9140c1821e9213 0x60c4d5821e99df 0x33ce177861099e3)) (q (w 0x24cc0ba4cf58bd2 0xc740ba4cf78bb6 0xb6c0ba4cf98642 0x5a267dc2bb05ca) (w 0xda413d4cfd8646 0xd1a680c17b19ff 0x168256bc22f15ae 0x1e32681c53b04b2)))))))) (q (q (q (q (q (q (q (w 0x341e2318d05944a 0x4c2684c6a1068d 0x165c2768d0b8a3e 0x1a7c45f88571a1b) (w 0x8bc1f583470d3a 0x5340ba878d05ee 0x52c3c1831d0642 0x19d2687c77d11ce)) (q (w 0x340a33ac22d00ee 0x12342634c999932 0x1efc64c8cf89a23 0x343c67e863f0c76) (w 0x2b244754d0f91ce 0x3162475c46b07da 0xb2c5044ac9845a 0x344c65987a29a27))) (q (q (w 0x14f42d24d158f22 0xf8451a85a49a2f 0x215c30184ed0a3e 0xd1434d869f0ff2) (w 0x16fa68cc46b0596 0x14f429984fb18ee 0xc7468c877e98ef 0x1df40a58d150f22)) (q (w 0x226c19181690f06 0x257268ac8e71a1e 0xebc2b0495d845e 0x165c4ce84ec9a37) (w 0x1a7434f88bf10ae 0x267611783eb068e 0x305268ecd0302e9 0x2260ac2e901c6)))) (q (q (q (w 0x276c0044d1f83c6 0x1e22187c12b061e 0x6ac0c580a1129e 0x5d42358049009e) (w 0x35407c87910012 0x29f460982bb0622 0x12645d814b04fe 0x1e3c3c48cff0f15)) (q (w 0x1fac66987dc929f 0x253c5ed85648fd7 0x5d44c3818b09fa 0xc8445d82bd02ee) (w 0x25f2669c30d063a 0x1e443c48cff88d6 0x348622084ff1846 0x346c2ba8cb30f19))) (q (q (w 0x38c0ba8d210012 0xc841868cd301aa 0x52c45d88e7063a 0x78c0c5894e99a7) (w 0xc440bb800902ea 0x12466982b913b6 0x1df4190831d061e 0x226c3c188bb11ce)) (q (w 0x239c687832302d2 0x33e2024cd15198e 0x239c68a804905ca 0xc3e259871c8093) (w 0x257a4a7c31f02d1 0x165a370c95d0dc2 0x257c36f88bf16da 0x257a5b6c78d07d6))))) (q (q (q (q (w 0x1d1257cc3eb15f2 0x22ba663c74d0966 0x543c94cd3887a 0x209a68ac7831a1f) (w 0x3452413c95f10b2 0x1e1426c87710296 0x1244a7815d1252 0x253e640873890b3)) (q (w 0x2a6a68ac14b1366 0x24a468a4a9b85de 0x338268ac04917b2 0x184428f8b6d0a76) (w 0x1dc454d84891096 0x1f225b6c92909b6 0x13643b78a9b18a6 0x34540ae892916da))) (q (q (w 0x1df4024814b10b2 0x1e44564873890b3 0x24a40a587830efe 0x1e4c46787909593) (w 0x13643b8878316db 0x2b240ae89290f0a 0x1df4024814b10b2 0x5d2564ccfd10b3)) (q (w 0x22fc2cb851f15e6 0xfac11783470d3a 0x212c29d878d0f06 0x33d4190817505ee) (w 0x2bce0a587850912 0x122464c8cf516d1 0x18fc31d87b70f7e 0x12ec3564af395e6)))) (q (q (q (w 0x344c3c844bb897e 0x1e0c64cc77f18a7 0x2bcc68ac89b19c3 0x52c3be88591592) (w 0x330c0cd48598092 0x6c42448a49019a 0xba442580e7057a 0x5a430885ef1593)) (q (w 0x1243c28bff0912 0x2bce67e885905d2 0x1182024c0490f09 0x66c5248511083e) (w 0x6c46698109005a 0x212c13f8611057a 0x13645ff848901ce 0x22ec579815d0092))) (q (q (w 0x85220fc85905d2 0x8b46844a4982ee 0x52c3be87390c56 0x1e0c20f889b15e7) (w 0x226c3b88b6c9987 0x22d415e4b6d89b2 0x33ea45ac2e504b2 0x22d41908cfd980a)) (q (w 0x31041f083eb0f1a 0x1e443c38767096a 0x136420f814b16da 0x57442c804901ce) (w 0x2dba024c7831986 0x2bca20fc17b17ba 0x336c3c948598c7e 0x2db62f2814c95e7)))))) (q (q (q (q (q (w 0x2f76111822f0f1a 0x23ac39c4cc38e4e 0x99434748eb8f22 0x336e4ef87928d1f) (w 0x2bca5f0cbe10296 0x2bce0a58be102ba 0x1df4579814b1985 0x2f8612985e495e7)) (q (w 0x6dc12e4d09829a 0x1966257865884bb 0x1c9a660ccc10e71 0x2bdc1a24d218296) (w 0x24ec1f386970976 0x11ac25dc80f1012 0x1ce40ae87670f22 0x3484112822d0452))) (q (q (w 0x2bcc3c2877d0296 0x2bde0d585a095e7 0x276c07d8ad10c25 0x348617482bb0572) (w 0x2d22579c63f15e5 0x15d42b08aff1482 0x2bce57987829a47 0x33d43c68a3516d9)) (q (w 0x12d431f8d0f193a 0x136424487870ece 0xb043478bfe96db 0x31245b68c991412) (w 0x1e1c31f885902ba 0x1364024814b0f02 0x184a024c78315e6 0xee424f48598a5e)))) (q (q (q (w 0x12c44ba89cd0da2 0xcc0d5809c8773 0xc002812c95e7 0x5d40278af296db) (w 0x9fc53e8311063e 0x1c32579c05b0636 0x9fc53e83110356 0x343e14a8174993b)) (q (w 0x34965208b490b45 0x1c340db8b07133d 0xba40eb81750066 0xc0028132960f) (w 0xd42f586109a4f 0x184a4b0c961152a 0x34a654a835f0a72 0x167a695c53b0c25))) (q (q (w 0xcd212ec5a304ba 0x522696c2e912c2 0x40a262c4c5019a 0x2ae45694d2f8196) (w 0x2a5467a86130c22 0x6c43444ab985d2 0x5d4569c6131116 0xa1c0d88c3a9a63)) (q (w 0x52407b82bb057a 0x5d44c3800900c2 0x18626782e91a62 0x5d415e81af0205) (w 0x18603080c901be 0xaf40ba80191a5d 0x18207bc0e3130e 0x3dc432832f05d2))))) (q (q (q (q (w 0x18617483311572 0x184456885dd0d11 0x5cc366848b0c26 0xc1bc4ab985d2) (w 0x2ad2697c3b108c2 0x2d942304ab585ca 0x42c22e81b10032 0x212c5ff8611057a)) (q (w 0x2d96073848905d2 0x34c616d827717fd 0x2b8a699c0cb020d 0x37c20e4d358706) (w 0x18f4659441d8576 0x14bc55c87589967 0x85269bc2e9032a 0x19fc0e584f715fa))) (q (q (w 0x19469642158c56 0x13e46114afd80c6 0x34e61fa87fe9a5b 0x2ffa69dc5ef0c21) (w 0xba456486110bde 0xc7c67d4ac98912 0x2ad469c88b499f7 0x6b428b48b581ce)) (q (w 0x2a4c5614d398376 0x34fe0aa89de9a7b 0x6000865f0235 0x107c3ef411b8162) (w 0x197e1b489a8883f 0x190a6a0c0e31959 0x350e3c6856907d6 0x16cc28381c1156d)))) (q (q (q (w 0x2ade39786ed02f6 0x1272135c3e704d5 0x2ffa203c49f080e 0x2b24308810719a6) (w 0x2b26073848905d2 0x16942d0848b0b31 0x14240ba851f0d9a 0x13ec0bd8369167a)) (q (w 0x1e222cccc910f12 0x1e3c27f8d01142a 0x1e3411187fd0b32 0x1bb41168739045e) (w 0x1dfc31f878b0e5e 0xc7c5db84e48b33 0x147c2d288c707c2 0x1e44165846b0c06))) (q (q (w 0x202442b87150b32 0x88c31f87931056 0x1dfc3c2822f0f1a 0x1b3617b8d2a8b33) (w 0xbbc50ac5df0c21 0x272e2bb89ca9923 0x14942d28c6915c9 0x180c32587890a3e)) (q (w 0x215c38a85d30096 0x20ac404880b0f1e 0x894111863f1272 0x1e4c117878d0452) (w 0x2b2292c79108d6 0x1492572c6b70d8a 0x1682695c7910596 0x202438f82230d26))))))) (q (q (q (q (q (q (w 0x5ec2334d458c7e 0x180e235860288cf 0x35126a3c63f0596 0x240c3094d458966) (w 0x18fc1a089709207 0x41a6a4c93912e3 0x2a546948611087a 0x172c6794d4b85d2)) (q (w 0x159c2bc898b02ea 0x5ec28384f113a6 0x147c297853b0f12 0x318a679c72f0dda) (w 0x278c4048cb30e3e 0x2adc3c44c638c7e 0x5d430785370a3e 0xc7c18d82c10ace))) (q (q (w 0x1c7c3b383430c3e 0x202469f85cb0d42 0x1e1c4d989e10c56 0x1e4c631878b0c7e) (w 0x192c35a8a5a956f 0xb0c2b7856d0752 0xd0c4ae8597058e 0x215c35086fd139e)) (q (w 0x20ac31588090d7e 0x12541f58c630c7e 0x1ad63c985f3156e 0x1fec49c85210e05) (w 0x1fee31f82cb08d6 0x1e2c3fd86b50f21 0x1e4c3be878d18c6 0x28d43fe87908d6b)))) (q (q (q (w 0xc7c18d82cb02ea 0x1a8429587670686 0x18fc31587271a7e 0x1b340ba47fb8f26) (w 0x272c18f831b152a 0x1c9c69f852b0ece 0x1fee3fd87930c7e 0x14ac3b3831b1469)) (q (w 0x2ade31f87271a7e 0x1dfc35a87930ff6 0x26241a146b58f0a 0x1ad43c882cb0ff7) (w 0x5235ac77f0c7e 0x18fc3b38bb702aa 0x5d24c4c793002b 0x262469fc31f0636))) (q (q (w 0x1ce44e58a950d9a 0x8bc3c68599045a 0x34ac35a82230efa 0x1e043bf86b50b32) (w 0x5222ccc77d0f0a 0x1da43bc46b58fe2 0x34ae066810c8ed3 0xbdc6864d4d86be)) (q (w 0x1a7c3c888bf10ae 0xfac1a38d130d3a 0x5d43b3878d02aa 0x343631f87850efe) (w 0x34323b4c7690ff5 0x1fee1908323063a 0x23aa686c3210299 0x1d9c3c881551a32))))) (q (q (q (q (w 0x23ae31f87850efe 0x1c9a3b4c63f0ed1 0x18fc3b48d1382aa 0x1da63fd8d0d0646) (w 0x1ba3fdc22f0f19 0x168c05380a5008e 0x1fec5ee88ea808f 0x1df418e83230ed2)) (q (w 0x20245848a2e80df 0x1bc3c0476987d6 0x24cc69f406f8b32 0x27842e584891312) (w 0x18fc26c87870f26 0xd7c3ff8d2a8b33 0x29041db80330376 0x1a9c3c68d3f0b42))) (q (q (w 0x2c5c53b87670446 0x9ac0aa852b0686 0x326416585d30ba2 0x187c2b385990f22) (w 0x202442b86a10e3e 0x26cc4f0882b0c56 0x1e1c3bf863f0f26 0x18fc661459989b2)) (q (w 0x55468a876702aa 0x1df42cc83230ece 0x1be03787810092 0x563c9831f0029) (w 0x13f412f88c3014d 0x16c5fb83af1a36 0x1e2c0198af3160e 0x1e344ce8c630a56)))) (q (q (q (w 0x305400487930c7e 0x1bc17488bb002a 0x1df43c38d3f0636 0x17bc15c425f8092) (w 0x1d64307848b0356 0x1666174853b0d9a 0x24f42cc897304bd 0x1e4c3c2863f1a7e)) (q (w 0x97e03782e9002a 0xcf409c829f1511 0x543c9825f0ece 0xae212fc06f05d2) (w 0x16643ac8c0515a2 0x97c111822f0f1a 0xba43be8015182a 0x9942eb401580de))) (q (q (w 0xc4468d84f111ae 0x25b40f18bf70f1e 0x1e3463184db0f16 0xd9a12fc7930c7e) (w 0xcc02d80a7098a 0x136c3938ab70a56 0x22ec49e800904be 0xc7c69f82e5130e)) (q (w 0x1e4c31f81390ece 0x4e63c2879108d6 0x1e443b38155199d 0x32746a4878e84bf) (w 0xcc45d893d0012 0x97c69f82e5130e 0x89411682290e72 0x1e4c3c8846b0272)))))) (q (q (q (q (q (w 0x1df400a863f0f0a 0x1e3200ac06f0092 0xb9431f814d133a 0x4e63b3815502ea) (w 0x1e3412c8033008d 0xf841f683eb0e72 0xd1c34f885709da 0x11e3b381550c7e)) (q (w 0x11ac02382250975 0x67c0aa81390f22 0x18fc3c281750ece 0x541908323063a) (w 0x1e0403780490efa 0x9fc67d8766802b 0x25e4467878f02aa 0x2b243c989b30f22))) (q (q (w 0x11e26c80e70c7e 0xaf40d78a990215 0x33f40aa84b505ca 0x11c19183210ece) (w 0x136407387810f0e 0x1bc024863f002a 0x1424685844a802b 0x191c32080db0022)) (q (w 0x109c0e482c70586 0x20ac36588750b66 0x5ec055872f0dda 0x102408e40478c7e) (w 0x9b464d85b50162 0x199c32e878f09ea 0x1e243c5864704ce 0x7240e582c70586)))) (q (q (q (w 0x37421380470382 0xbfc404871f0efe 0x3740e1863f0cd2 0x119c3c440478efe) (w 0x1e343ac851f0a5e 0x1dfc0238223045e 0x18fc39786ed026a 0x2cba037ca9b0f26)) (q (w 0x12c432c40ab8396 0x37651785290a4e 0x184a08ec63f1a25 0x159c28f856119b2) (w 0x18fc1f5895d0b2e 0x2a54513413985d2 0x7262b385770c36 0x97e3c587fd1851))) (q (q (w 0x25744e7861708dd 0x11ac31f83eb145e 0x187c1f1857084cf 0xd8c52d446f89ca) (w 0x11bc25e8c5f09c2 0x1abc26d849504ce 0x72c0e1864702da 0xb0416882d516c2)) (q (w 0x18ac235842713be 0x1bf441588570d7e 0x1e4c404871f0e2a 0x9c44bb42678c7e) (w 0x1e2c2e981cb09ee 0x25c4292880b1272 0x11ac13382250452 0xa8c31f87930f22))))) (q (q (q (q (w 0xfac06e859684cf 0x18603084da81bb 0x2f74030811d0ecd 0x108c22340618606) (w 0x165c37e86c515ca 0x11ac1f585210082 0x6bc389404186d2 0xd0c160804684e3)) (q (w 0x11e31f862b0d42 0x16843c4851f08cd 0x11c117878d198a 0x4d403781fb0406) (w 0x1e140ed872f0dda 0x1dfc3c9863f0606 0x168410188c6808f 0x88c117878d00df))) (q (q (w 0x351c21385250a3e 0x1dfc02387910596 0x1e4c3c288090e2a 0x131469440478c7e) (w 0x158425483ab15fa 0x1e2c09c878d0392 0x2d8429581c10396 0x1bf431583030e4e)) (q (w 0x1243be88090e3e 0xba431f80150f26 0x38c55c83348273 0x97c4e58d4b12c2) (w 0x8b43c687391a6e 0x136c09c8223045e 0x18fc023826705d2 0x76c3c280490efa)))) (q (q (q (w 0x1f32023c0150606 0x52209cc7e50966 0x16ca0e4c3350402 0x97e0e584f7054a) (w 0x2fbc2e58a3b0f1d 0x12b42b386291376 0x97c3c5876912ba 0xcc4160814d0f1a)) (q (w 0x1bf417f87670686 0x2024334811d0d42 0x2f74181863f0c56 0x1df402380150efe) (w 0x1df400a804700c2 0x27a43c740618092 0xd7c278826504da 0x1e2c1fb85c709ee))) (q (q (w 0x228c5d085a50ace 0x8bc28f878d0b42 0x14ac1a18d470446 0x326435087150dea) (w 0x18fc31588090e5e 0x99e3c8877f0596 0x18fc4ae83c1145d 0x346c6568ab48547)) (q (w 0xa8c3c6857515b2 0x1e2c33286f709b6 0x72c0e180f702ea 0x2d84198832f0382) (w 0xb4416a87670a56 0xd0c08e87270582 0x99c3c8846b0c2a 0x202437e862b0d42)))))))))) (q (q (q (w 0x16c00440f78c7e 0x37c152c09d0547 0xcc10a82bb00e2 0xcbc0ba82e5130e) (w 0x12ea1e0c4f704ca 0x3532233c63f02aa 0xcc2ba8ad91482 0xf040ba878b05ca)) (q (w 0x228c2338767065e 0x8a43c687390bca 0x88c1178225045a 0x1e44235863f01ee) (w 0x1243be806104ce 0x11e02380150f0a 0x186311857b19ad 0x3de2af81f517dd))) (w 0x826136820916b1 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(7,3992255390852409648044672458111832718074830872),(9,10847144907794660253719),(10,864786796234940474),(27,954875282531164297),(32,2596448045215476176907554981077040),(34,37783101223482419254255630),(35,963875885051748417),(36,105564794527897),(37,16309379303),(48,9335174027912148353177),(54,544755278406032920444406988938),(55,1135039612953886896),(65,11678122127),(66,9335146994218279608473),(72,941344690694856838),(84,139104395862189),(85,13355924648408021164079),(86,6937411062853300212682059015684176),(87,264934886324505957350729015302),(89,534854176828936409132123234440),(94,127557845844088),(96,1094498966211616915),(99,47189460052425859838996917693020610586),(110,7464243683368047190742101634973740),(116,968375087236792467),(122,38690238310039066073366557),(123,1062978719843827886),(141,3062420740409147867142),(142,4362469405),(151,119859250954395),(152,127555697582167),(156,1135035763588415581),(157,1116992773347090489),(163,14832279698),(166,139104932995244),(168,14630608971),(182,222104838832168),(188,31131758528153741401669642),(190,1878064824006098994),(192,74962256293718159898493070),(202,1040432681274515591),(226,10469253137),(227,1099002567986659442),(228,5111711971772808855189187672096916),(237,138551351525532),(247,1058448728716075162),(249,129206173704365),(260,777520040665255826518918438959),(262,3288653839),(263,1085489020795486384),(266,55617339787123499867693070),(275,16913465473),(277,35737819283481),(280,79172420902959),(282,1842034374364004401),(284,93696068076206599713513494),(302,72846488431838485972091024),(303,38689574096643625222275119),(309,1585337445699518537),(312,126455515504777),(314,828762948898046099),(317,4722884455657577693222),(325,563016479981961241),(337,707145415577936006),(338,435803256654173686345998860422),(358,36573105438660073663946796),(374,1121529912375124149),(382,1116998273120780440),(383,3449203),(389,576493191252230170),(391,576529478961553490),(411,1117024664621293736),(412,1121523865061171383),(420,111834567592453638510764082),(426,53199119357155448965939336),(427,36271058496239748084465688),(435,132505379938449),(455,563012083009781840),(459,8006792252681929171110),(463,3357685765020355543046),(466,1099011915513651410),(468,36271648796553706417479720),(476,576510785250131994),(479,4612095889978306199584),(480,2821293383553214832267769397997673078069878831),(483,129207784546474),(490,1135039063398908045),(498,136353804386393),(503,1135035757280059467),(504,13577380167729594302541),(505,12987377111140561559665),(510,16107839632),(511,130303873360038),(514,76473745663681218024734920),(515,104576326562183575138156550),(518,119311374540951),(519,34457559077345613054541842),(520,10201538649),(523,9187577560622870315190),(526,601707171445247327774319198361),(527,5111736710018202723601700780105742),(531,68723839270960),(536,869295345141883040),(541,1040437629077037231),(552,119861331779735),(558,134704335896755),(567,517287686348098948893806403473703998685224),(571,1103483076057931942),(572,1711438235534524507),(575,9187564032779745624237),(609,8892393620597372297385),(610,66196547657538609962229900),(611,139103053766856),(612,121510733349021),(618,138553297944732),(619,4169450597799847788561),(631,12987052814029340016665),(635,576519580135342127),(661,9664208929),(662,891425031574052344718489616454),(671,1085496717980573866),(674,70729023428980979902275750),(680,1914089222441615402),(684,9039854957905986379926),(689,16912195675),(697,1058442681200525451),(703,1058458625931436205),(709,9298244509318174605513),(712,15200693639618629533776),(717,9187577560622870315189),(734,9187573052623585460403),(754,139104395591853),(755,1094503917571219657),(757,1121531011081502901),(758,9335169527061703000269),(759,9298262511619103187123),(765,911162559004888571988586995760),(769,13872528070709319753784),(773,1135039056150757441),(789,3539072),(800,213856219643910),(801,37783212016548400826384464),(802,216055242899462),(804,224851335921670),(805,224853617901608),(806,1508763056686546982),(807,37783101309046965024325649),(808,3394610777814538207258),(809,3547451),(810,96768768655499),(811,3547409),(813,1139543212782420168),(815,13208413754460270772311),(816,3514653),(817,96768768458795),(820,3440768),(821,1094475326778589318),(822,1558304301117038618),(824,32038452888361113923944458),(825,3350827),(826,4722659242686766383121),(827,41210976791881935428064609663491375151),(828,2951812344557387202574),(829,576486593645559822),(831,3547439),(832,69955552220664109067963232467118645286),(833,3449175),(834,2176968032516785356826),(835,3449143),(836,8929061902373466046630),(837,3547447),(838,3383611),(839,98414881103898),(841,1711498159119638620),(842,1441220604597829680),(844,3121473),(848,3547457),(849,3318091),(850,3099395317538511470598),(851,222656742391880),(852,68725584363552),(853,14362288217),(854,224306009833544),(856,65289927187896921448718471),(857,129207784300717),(858,65591937173778705698422924),(859,3383631),(860,2842959),(861,70372704010282),(862,2744448),(863,3514703),(864,186372858675272),(865,869297544769044625),(866,3383639),(867,75264155684704996470218931),(868,1062978716488294539),(869,3514711),(870,1121528812863299737),(871,3383643),(872,3416411),(873,3514715),(874,100956448834193834976084016),(875,12080996520),(878,38690090862202111517982752),(880,38689795678268133602615328),(881,1414180314733232157),(883,837771247530205330),(885,3449191),(886,3481959),(888,3383659),(889,3416427),(890,3481963),(892,33853944816845430664527916),(893,576491542320398358),(895,9187577554022981533865),(896,954869236089905301),(897,15771517030),(898,1099011914909311159),(900,1135009373095297180),(901,3416435),(902,6494024117452704669832),(907,1697919188838572106),(908,98417969029258),(909,2842752),(910,576519582350270546),(912,4722929494952654897240),(913,1044962122311319761),(915,70373106647072),(916,37783101309053561691562010),(917,70377133670492),(918,106115422953625),(919,3473536),(920,576509136654090262),(921,1085489020191482032),(925,8855301942176215605295),(937,1116998270905163831),(945,128104850071694),(948,9187307281415121109040),(949,837755298839748666),(952,138553096110173),(957,138548934844507),(970,183626025746502),(971,747786514375139103323181146126),(976,8855301948225745174700),(978,9150620988537844391975),(980,86319984803898),(1013,614091408131747426202198663206),(1016,14832836817),(1017,1117019161626460249),(1018,128650578813027),(1019,1117024659184681049),(1020,3449209),(1022,9298280541963685331113),(1023,119311441690777),(1024,8634098642579275219111),(1025,36574175471417936736157721),(1026,96768768712870),(1027,13872496542763753201752),(1028,3383424),(1029,576527280542253112),(1030,2891904),(1031,70374650413088),(1032,13577452226972899672112),(1033,16107307089),(1034,106114953126033),(1035,576527279736946744),(1036,9150666051479267770566),(1037,119311240405195),(1038,576522881690370096),(1039,71334740879533037279838348),(1040,8670987630975357599883),(1041,828762948495417479),(1042,76473524293741835720483018),(1043,38689795606195695553732640),(1044,1080983767806247005),(1045,3506304),(1046,1040432131049119914),(1047,129204092354606),(1048,109412398870107956040917039),(1049,11142671185715952746510),(1050,124523824041323385426673696),(1051,1094477525801844870),(1052,1135043461982617785),(1053,1711436585998581813),(1054,126457864577158),(1055,1085497268139057325),(1056,574470071142725062103885766746),(1057,65288783476248604570755208),(1058,1085496714558021771),(1059,837771247731761298),(1060,1139543212648366288),(1061,1121523864993988761),(1062,1139547611231568050),(1063,3121505),(1064,3481903),(1065,1121530463808848073),(1066,10537107520),(1067,3514721),(1068,1121528813870317752),(1069,871585959133831136442225188896),(1070,3481935),(1071,1085473625417785504),(1072,1572993),(1073,2744623),(1074,120407060603014),(1075,102814874558598),(1076,2892123),(1077,3416379),(1078,38690238400125353480118301),(1079,38688024556625686398550030),(1080,626472622208433566263493066932),(1081,963870386218524806),(1082,4722830383871055749134),(1083,792729753295634571),(1084,1040432131183337622),(1085,16643727447),(1086,9003105606939157643476),(1087,3416445),(1088,1121530462063755417),(1089,9187573042176412975271),(1090,106114953126063),(1091,213310893555784),(1092,869296444988956825),(1093,1139547611231617208),(1094,1589841041568432160),(1095,1058448728581857446),(1096,1062978718233223343),(1097,1139547611231699122),(1098,1094504467595583658),(1099,2892111),(1100,136352327803005),(1101,16644571265),(1102,15637422182),(1103,1139547611231748312),(1104,2031745),(1105,1139543210634641553),(1106,1085494517078286505),(1107,139101174399144),(1108,128105185681580),(1109,1040432130981970062),(1110,133056611278947),(1111,116560246309013),(1112,66196252509633430609363084),(1113,8892375605098747134086),(1114,72845713555984754163261585),(1115,9150670557827942449320),(1116,16644964481),(1117,842274297670213779),(1118,132505715417264),(1119,3481969),(1120,15772237997),(1121,1135039063399211180),(1122,1135037413930442924),(1123,9298244509318241452204),(1124,1116998273120780461),(1125,1035929631336022183),(1126,98967926169768),(1128,16645005533),(1129,1918659564040838266886),(1130,1693419988129865753),(1131,138555109056627),(1132,455616342022563348727372857480),(1133,8633913992245169733770),(1134,83568722632727),(1135,1761370),(1136,13208332681419566800943),(1137,3121467),(1138,129207784136843),(1139,1135009921240342615),(1140,129207784038539),(1142,1666466567536140338),(1143,109414243783225349371682914),(1144,1139544862318485724),(1145,105561236906039),(1146,11745468558),(1147,96218677321870),(1148,1414193508872806426),(1149,13355929156955450859567),(1150,238048227246122),(1151,1085497268072218825),(1152,132506722107441),(1153,108208048306936699987705926),(1154,7416487435123968778406),(1155,1711436585461702748),(1156,1085496717980688557),(1157,13577366650333239574576),(1158,121510599155912),(1159,8855301946026721869968),(1160,9150670557827942711496),(1161,1116998273120706712),(1162,121510196502728),(1163,136903694680169),(1164,9187577558973267247304),(1165,69519986937908557633470598),(1166,106115020226720),(1167,1139544311555645621),(1168,1094477526070509718),(1169,1094477526070542490),(1170,1139543212648243404),(1171,238048227246106),(1172,16913006721),(1173,119311374540934),(1174,414379548592177184),(1175,133605831188693),(1176,1121530462063894697),(1177,136905573990569),(1178,118209782145162),(1179,1094498968359362743),(1180,563016481593032760),(1181,70374918914080),(1183,73450729886136926427529384),(1184,68725584314442),(1185,15906275496),(1186,1441220604597829664),(1187,1135037413930541228),(1188,940907276197679328177748418652),(1189,896342341883292443312474710090),(1190,1121528813870252208),(1191,79173427888160),(1192,132502963167313),(1193,7626978365443625745080110658355225),(1194,9298244509318241820880),(1195,73448995856160252103032966),(1196,515043509127709532471063355532),(1197,38689020838453646253621274),(1199,193521630543904),(1201,1085497818096238760),(1202,136902151184556),(1203,202317723697256),(1204,576510785988329501),(1205,61057026490673648194666635),(1206,8966176068551893532811),(1207,119311374590104),(1210,3408000),(1211,70372703944730),(1212,68727597850716),(1213,70377133736044),(1214,576517383058546710),(1215,576529477686001693),(1216,16443654365),(1217,69521204589670402100478086),(1218,1040432130579177622),(1219,100616656593031),(1221,576529479565672540),(1222,12886081569),(1223,75264524642054433703206944),(1224,4612172457769041330201),(1225,1053944579802652841),(1226,8966176068551625236614),(1227,56221766037669437796352171),(1228,37783396483989687744757812),(1229,1049444827861950624),(1231,1121523865061089449),(1232,544999334170386520),(1233,623996742240588306150480822446),(1234,8486331036855090659496),(1235,1540287703315832914),(1236,13208413754460270772294),(1237,824256049930616982),(1238,1121523315976634537),(1239,106114214731921),(1240,1121529913046130869),(1241,16913219677),(1242,1121498023584923801),(1243,1121530463808970968),(1244,70374918914128),(1245,1139547611231781084),(1246,1139544312226996437),(1247,9187577558973266985127),(1248,1711502557166149724),(1249,1121529911972389045),(1250,1040428282691272873),(1251,9298276039463033012434),(1252,1581243),(1253,1085496716571312273),(1254,70374918848544),(1255,1585335794150318160),(1256,1441220604597764128),(1257,1062978719844090060),(1258,1504264404861640778),(1259,98416425255046),(1260,1121528814205984976),(1261,101167352135815),(1262,1121530462130938039),(1263,68723839205408),(1264,70377133736027),(1265,4722929494952654798896),(1266,1085473625149415596),(1267,132504104632497),(1268,133605831123122),(1269,9335151511563212128460),(1270,4722780864068108902429),(1271,9187573055923462799573),(1272,1711436585998639196),(1273,76171477315273469722001586),(1274,1085496714558021774),(1275,70374113493006),(1276,576496490189815840),(1277,1032515441575166157706788298778),(1278,134156726722611),(1279,264944558653512676857186967592),(1280,576529479364337756),(1281,76171514199766513923891408),(1282,828762948696940713),(1283,1504258905759424519),(1284,70373106712608),(1285,9298240006267967611082),(1286,968374537145409671),(1287,792729753094414482),(1288,1932092624492707862),(1289,576509136654188566),(1290,1121529912375050421),(1291,12953387165),(1292,132504104607901),(1293,37783101318056363772248104),(1294,13577600845760602898512),(1295,72542670448848202592682128),(1296,1657393389933256808),(1297,12416549032),(1298,70376328200224),(1300,316946806048744554688024018976),(1301,1612345848116297815),(1302,12081045672),(1303,7584055384),(1304,139103053611165),(1305,7121253957153380892825),(1306,132503232192657),(1307,175926222979097),(1308,1085494518957662409),(1310,1121523315976626377),(1311,128105386942614),(1312,132506990485680),(1313,1085495067505336465),(1314,1094504467595583690),(1315,97315369525280),(1316,1360178899841269774),(1317,1139544311555875029),(1318,1139539913509134509),(1319,183624683593798),(1320,15090940898555117887506),(1321,846853145309220565352855535686),(1322,139099765014685),(1323,1085496717980950733),(1324,1085473625417711761),(1325,100957481266341228285886534),(1326,1715941832947073056),(1327,66526628028441),(1328,534854176828931903333271257224),(1329,183632065593358),(1330,127008761258150),(1331,8966180598543021744346),(1332,132505111232685),(1333,118207768879242),(1334,63475173277808086433841299),(1335,11806479223655571660841),(1336,9298276039463033012307),(1337,114859759342597481028821024),(1338,623997044324487282614945054891),(1339,7708107969703015863160135400095809),(1340,129207784284330),(1341,297140974715081595626671513649),(1342,1094477526137757862),(1343,11806479192864816627729),(1344,70376328232992),(1345,826975986097646090927729082438),(1346,1139544862318362829),(1347,73146875099735434166681735),(1349,950361788171845811),(1350,1414189110826254383),(1351,136903762043084),(1352,562985691509047338),(1353,1044962122311344342),(1354,136903761952921),(1355,1121502421899804825),(1357,136901614207129),(1358,1139541013624946888),(1359,1121523865061171353),(1360,1139547610493149365),(1361,76473745663680668939780273),(1362,127006881423459),(1363,1504258906229432337),(1364,1121529912375042229),(1365,9298276039463032750258),(1366,13208386729564038815782),(1367,136901614297260),(1368,1121523315305275561),(1369,9335174030111171870889),(1370,65288746528717261354746001),(1373,139100301885597),(1374,16979919005),(1375,1044962122311344343),(1376,5111783787408689352836095596200105),(1377,75264524642109967362801817),(1378,1094498968963268755),(1379,9335174031210750632136),(1381,1121528814071783651),(1382,1121529911972421813),(1383,138548129792081),(1385,626472923480504640305651679401),(1386,1085496716772614289),(1387,4722875449005528440864),(1388,9335169526511544508630),(1389,85771571306524),(1390,139101174333608),(1391,16980123816),(1392,995415378108162204),(1393,36272091640008665385730100),(1395,1121529913046376658),(1396,1099011913835520147),(1397,869287647553724561),(1398,508966138500808736),(1399,76171514199743970781003945),(1400,9150666051479267909830),(1402,1121523315305160857),(1403,1085497268139008167),(1404,4722875446808317132832),(1405,38689795660251534928904209),(1407,1139543212648169648),(1408,1121523865061171369),(1409,76473745654662473696542925),(1410,1135041812513890484),(1413,12765561280206010277917),(1414,8744810635517526139046),(1415,68613440138143526198296711),(1416,1179729),(1417,119860794843274),(1418,76473598089726430331855014),(1420,102816485294234),(1421,133605831155925),(1422,792729752825897095),(1423,8670956099179688108171),(1424,1085463728873414798),(1425,1094503917571219669),(1426,475424591429361582716973351048),(1427,1085463729074946190),(1428,72846414752945283790135462),(1429,1085463728604979342),(1430,1044962122311000233),(1431,1630361895557619754),(1432,1058470171877130378),(1433,508955141370806286),(1434,70427603630808318149271692),(1435,1049465169229701254),(1436,183626025746446),(1437,8966176092743431536844),(1438,1121529913046163637),(1439,106115422847144),(1440,12953542824),(1441,132506990543021),(1442,11585037213481465929757),(1443,9150670557827942441133),(1444,114912589840528),(1445,1135012671227568284),(1446,8966135548799832473746),(1447,1040432681274695830),(1448,1085495065357689003),(1449,8523413684433464967302),(1450,11806492703663765823505),(1451,69823804979450584575099014),(1452,11437499272096421175334),(1453,101167352160406),(1454,127008760782983),(1455,599232499111751435999570624679),(1456,130873009199293903900368938),(1457,1414162722278776874),(1458,75263565208732508915761305),(1459,9335174031210683580598),(1460,139100771745960),(1461,9664061455),(1462,119857237680263),(1463,1504258906229702670),(1464,74962293209700666021634215),(1465,1080992010922033184),(1466,12886179873),(1467,1135039063265132714),(1468,15435751495),(1469,842272098110234792),(1470,824256600088977543),(1471,9298276039463032791218),(1472,102816283992218),(1473,1116998273120755879),(1474,1040455773099180166),(1475,1035945574924869696),(1476,1094503917638443174),(1477,101716571013289),(1478,139104597278893),(1479,6862977020473640075402),(1480,9335169526511208620205),(1481,1360181098931675174),(1482,1139539913509036205),(1483,1121528814205984944),(1484,1116978479696125980),(1485,1117012564556595289),(1486,833266548525547670),(1487,227054520451086),(1488,1139543212648366256),(1489,1504261105521393734),(1490,100953939833753197487767566),(1491,792729752825888902),(1492,1585337443484434449),(1493,1878131345332346972),(1494,8670987648018593210506),(1495,1058470170803527855),(1496,1121502421899878560),(1497,128651249983597),(1498,623994626140594960057253593254),(1499,10470006877),(1500,792729753027223687),(1501,6899893028269067485329),(1502,788210208870621318),(1503,96217066512527),(1504,96768768532615),(1505,101167351849095),(1506,130304208887976),(1507,1040432681274704047),(1508,828762948562706598),(1509,1085466478122492072),(1510,132503232192687),(1511,1085496717980590253),(1512,14295900304),(1513,35737886392352),(1514,75264635363083714307678358),(1515,13557407850),(1516,1794134),(1517,1058466322579603590),(1518,1139547599284871215),(1519,977399328988913830),(1520,139104395567249),(1521,139104932790453),(1522,792729752087707787),(1523,120409946644614),(1524,9150666051479267508390),(1525,111233498888057286883606542),(1526,15704219723),(1527,8707921672960638042284),(1528,1121530463808970936),(1529,824254950284607626),(1530,9187523484988258820246),(1531,9298240006267967209642),(1532,981870491076845706),(1533,1058442681200779430),(1534,1049431082355728518),(1535,968375087236792473),(1536,8892389116999019921579),(1537,76171477315281164759933111),(1539,113643749955257346237980728),(1540,16309346410),(1541,6789226074074460078218),(1542,1049431081818857606),(1543,8670811983992216232071),(1544,7121285486199533084817),(1545,1094477526137757831),(1547,8634121186418619629703),(1548,842270998598623371),(1549,96218878623883),(1550,6899911046516069187731),(1551,9298240006267967250602),(1552,1040432681274720431),(1553,8523413693229625057414),(1554,73448811159008440918695962),(1555,38690238458685343983665184),(1557,8080516174183870578843),(1558,8892267489016111145052),(1559,15503081578),(1560,9298280542513306992820),(1561,11437499272096421175318),(1562,616567892008974100318041473176),(1563,824254950418882710),(1564,139104932995265),(1565,1139547611231748280),(1566,1085484072456224913),(1567,96768767647783),(1568,66526628151328),(1569,83572547657757),(1570,66526359715872),(1571,70729023428980979902242951),(1572,85768014356507),(1573,9335137971074227364009),(1574,28455182449),(1575,797233352721899662),(1576,96218878656678),(1577,1116963080694587424),(1578,837769598330101899),(1579,4868293345967603203088656224075916),(1580,4722911454162376327200),(1581,1099011913835569335),(1582,1067480117562171565),(1583,222659493994568),(1584,175929981149209),(1586,98967926202513),(1587,576529479364337712),(1588,224308761436232),(1589,1058470171944239243),(1590,6863017558368784269427),(1591,15053088161831360036940),(1592,842259452384067718),(1593,34457559077345613054541851),(1594,1139543209829400736),(1595,604188190307191776821747744937),(1596,1040455773099180175),(1597,183632065863750),(1598,963856090553622614),(1599,1085496717511073962),(1600,70374918455313),(1601,64683287310063135778668561),(1602,106114953052317),(1603,869291495844454553),(1604,106114617417881),(1605,579425760714622238660811366566),(1606,4612104892778641981480),(1607,576529477149130781),(1608,1121529912375025817),(1609,132504641470601),(1610,1049465169229701263),(1611,1121523864255791257),(1612,1116992771736477728),(1613,576523978181894170),(1615,8744810635517526138919),(1616,576510785451458589),(1617,3948017612971300962330),(1618,8966176092743229816966),(1619,316950433453325134290565267488),(1620,1085497266528444561),(1621,1062978718233125037),(1622,824242854582894726),(1623,1612380482799722566),(1624,1085494517279621265),(1625,62126769430560),(1626,576519582752784426),(1627,12282405030),(1628,1085497264984948905),(1629,119860459298959),(1630,73146875104243433854066857),(1631,1139516820946157713),(1632,648588723206414368),(1634,136905372786861),(1635,1135026962529230864),(1636,9298140883638878339104),(1637,136345347686417),(1638,792729752825905286),(1640,1121528812326486185),(1641,134702188167317),(1642,102816418168989),(1645,138542827569184),(1646,1121528812594897041),(1647,1121523314097201318),(1648,1116998272919011360),(1649,1049439880529387670),(1650,9187577548526832779416),(1651,788225053955334286),(1652,842269349196734606),(1653,576511335677034521),(1654,792729753094332555),(1655,824254950418817166),(1656,824254950418858126),(1657,22747306790662742697792936947466980248827894095919),(1658,1139547609419391129),(1659,9335174031209408135340),(1660,16980074664),(1662,6899906536868456636566),(1663,576527279669829654),(1664,38689869460746877603864623),(1665,1121528814205477009),(1666,131949985988640),(1667,131955959005216),(1668,139104932995217),(1669,101162116915287),(1670,139104932995259),(1671,134702188298408),(1672,9335174019114981859481),(1674,136352328237088),(1675,1085481872895901865),(1677,1062978719373934731),(1678,9187564045972006076561),(1679,1058448728246075526),(1680,75264524425910794151272601),(1681,9335137998011658223760),(1682,1085497266192908432),(1683,119859250946183),(1686,73450914551752539801723014),(1687,4665494015986939928317479913848982),(1688,1094492919233421465),(1689,65288783476248604570755222),(1690,297140974715045566830726447156),(1692,127008761127081),(1693,623997043402050974995499638963),(1694,616566985905080864281871106201),(1695,12550733981),(1696,100615582834826),(1697,8855000169112861999196),(1698,8892375547367138009137),(1699,13872496536164938293303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc2e080c3108d 0x16fc54585c08187 0x214136878e84cf 0x29041e0835f0efe) (w 0x23ec4bb85671892 0x1cbc37a81cb09ee 0x228c2f284d90f0e 0x3c1048702810b)) (q (w 0x143c65b400f8596 0x1dfc45a8175116e 0x15d45d080f7001e 0x1e442f280850f16) (w 0x8b45ee878d0e72 0xc0c0798223045e 0x194c345867f0882 0x21639786ed0c56))) (q (q (w 0x72c12f8b610efd 0x3da104c2c10c56 0x222c0308af509fa 0x118c06e40618912) (w 0x2d8455a878d0386 0xb443bf80e7116a 0x1e2c03087910596 0xcc419781750412)) (q (w 0xd0c3b3852b0582 0xc0c042811d0e4e 0x202437e862b0d42 0x18631f84d90f0e) (w 0x16ac13284f1038d 0x1c7427b85530802 0x1cbc37a81cb0746 0x33cc3bf40858b96)))) (q (q (q (w 0x3763ff84d916ca 0x1dfc02588b5116d 0x1e4446b800f0f1e 0x35142d183f501ba) (w 0x8bc116878d0e72 0x110418180f30446 0x18ac329868b0cfe 0x187c2b3872f0dda)) (q (w 0x2143c588090e3e 0x1e1c4d9879313c2 0x2d82007c63f09b2 0x29dc237877f0386) (w 0x9ac2fc82cb05aa 0xb0414688810f22 0x172c042800f084e 0x1843c989b313c2))) (q (q (w 0x202442b86a10e3e 0x13643c3882b0c56 0x1243be863f008e 0x177c5f8400f802a) (w 0x11e2978d3c802b 0xf1a024c4010955 0x12245614061932a 0x3c3c14047808e)) (q (w 0x21620186a4801f 0x1db206ec5b90c1d 0x6dc46640f3896a 0x8263d287ea838f) (w 0x2e943cb88750f59 0x95c12a881316d6 0x23e43bf425f8446 0xd440af87811892))))) (q (q (q (q (w 0xa3412f8ade851b 0x19fc4ba886b0f1e 0xc64397885d0c56 0x1b52146c77d001e) (w 0x6dc12a860f0c46 0x18ac33f83510446 0x1e22168c72f10ba 0x2dac40982d596de)) (q (w 0xf06397885d02c6 0x1e141e082d115bd 0xb463be800f1872 0x1f2c28f817b1559) (w 0x136442587cd0f3a 0x1bac18c82d10f1e 0xa343be800f0cd2 0x204c16a878485a3))) (q (q (w 0x95c12a84d916d6 0xcac1118add0cee 0x100e397885d06a2 0x1e12104ccc10411) (w 0x58c104842791be 0xb4418c84030296 0x826146877d001e 0x30e4146c63b0f19)) (q (w 0x100e00782d19142 0x2d643c042098412 0x1e243bf817b08cf 0x11be33486870f1e) (w 0x12ee17882eb114d 0x1e12104c00f0412 0x141c28f884b11c2 0x1bac0bd878b09e6)))) (q (q (q (w 0x14963c7877f0cd2 0x1f6c27bc26d09ed 0x14a63d6879f0fae 0xc2c2a984990b69) (w 0x19a417f81cb04da 0x16c2185c9750de6 0x12cc2038553015e 0xdb41d182c50bee)) (q (w 0xbfc18587b30f6a 0xdfc4ba86f30da2 0x13cc28381a904f6 0x2be0bd86690dd6) (w 0xbfc13688d70b61 0x34045ec41a98cd2 0x13cc05781a90f56 0x11bc3c7877f0f16))) (q (q (w 0x8244e485290a4a 0x11ba057c77d001e 0x1df405782c11392 0xc540ba40af801e) (w 0xb1631887928353 0x27b2057c209015e 0x8263b38781096a 0x1df43c584f70f01)) (q (w 0x1aac622430b8efe 0x1ce43c884d907da 0x2724007437f8f0e 0x320c3e4430b8616) (w 0xc2c3c744078e86 0x1fa2201c4030617 0x18c431d8227008e 0xc2c05784ff0806)))))) (q (q (q (q (q (w 0x2be25d8c74808f 0x1e2c185c3a30411 0x57c0b1840386fe 0x3c61c80af0296) (w 0x222c231880e88df 0x58c409840305ea 0x20ca24cc14b02be 0xd44111825516d6)) (q (w 0x126456f878b05e2 0x19fc007804708de 0x3c168877d0c56 0x8c6118878c85a3) (w 0xb42237c67f0426 0x1702168c00f0632 0x12664f385df0522 0x126427d801502e9))) (q (q (w 0xbd454b825704a2 0xa4414f85c0802b 0x1de45a287d28933 0x41a25dc7b30fc6) (w 0x1e2a27bc45b089e 0x2dac315867f1066 0x88c12d85258efa 0x12ea294c00f06a2)) (q (w 0x25d438a886b0bfe 0x2d4c5f384bb9012 0x30c42385cb000a 0x154e160877d16fe) (w 0x170c23080e1108d 0x1666200871c8ae3 0x1e1c3c584630ae2 0x12ec36c85cb09ca)))) (q (q (q (w 0x136c3b882c11012 0x1c5430187908977 0x12ec26c87851012 0xf8428f85530a1a) (w 0x22dc2d185a11482 0x5d412883290406 0x14a416082f105d6 0x11c3be800f002a)) (q (w 0x2b2c24c401585a2 0x57c1a6833b118e 0x1cbc42e82d48977 0x3322294c78516d6) (w 0xf84294855389b2 0x94466282030b46 0x52c16880470976 0x3c00a816302be))) (q (q (w 0x57c0b184030efa 0xb1400780150296 0x217436a401585a2 0x954315872f0cfe) (w 0x7ec2c3822302ea 0xb4400a8a97064a 0x2541eb4403801e 0x354509409b8136)) (q (w 0x1294251809b0206 0x118c2008a9509b6 0x220430885c30f0a 0x177c148829d143e) (w 0x11c201833b02e2 0xbd454b81fb0b0e 0x26e1688015001e 0x100e31d86310fd1))))) (q (q (q (q (w 0x17c421e84350219 0x43420681028977 0xd7c1b980088a53 0x170c25283d700b2) (w 0x4fc0a381450e02 0x146c29480cd0192 0x12ec192826709f6 0x6dc0d583fd0106)) (q (w 0x161c6428255036a 0xc9426d832903ce 0x321c1a5800f190e 0x20c43c94145801e) (w 0x1bcc3c587810f1a 0x13c4201877d12ea 0x2d320f3c0c3028f 0x21c28d800709f6))) (q (q (w 0x29c00b819706ee 0xd742a383f90146 0x79c41c842f06b6 0x1df4118852483cf) (w 0xcec10081e68697 0x100c1a58351123a 0xcec0a3849883cf 0xd2c57581e7049e)) (q (w 0x26c023800f028a 0x11e16880150806 0x146c12f87970f55 0x19fc42e83dd06c2) (w 0x88c26c862b0e5e 0x9545b581ab036e 0x100c64282551026 0x1f8204dcc87064a)))) (q (q (q (w 0x1f5a0a2c7b10396 0x152c28f85030a36 0xd840a285950b2e 0x8440bb83db07ba) (w 0x1bf433f885d0426 0x516404862b0e5e 0x26c3c5830b0f0d 0x1df4007804709b2)) (q (w 0x11e16880150806 0x204c20182310289 0x11c0b1809b96d6 0xb443be800f002a) (w 0xc4c4f28a32802b 0x6a2023c00f062a 0x1dc44a741478ffa 0x51c113840709b2))) (q (q (w 0x239c0b1815f0296 0x3c023831313ce 0xd42023c01505a2 0x319c3c641478e5a) (w 0x88c201878b0f26 0x11c00a800f028e 0x154c20341e785a2 0x57c0b188e71026)) (q (w 0x11c20181e70296 0x5600782d1002a 0x31d2023c8b90289 0x2dac023414585c2) (w 0x6ac40986891876 0x51456f8aeb036e 0xb841a883270446 0x1df410a8780808f))))))) (q (q (q (q (q (q (w 0x39c5308bfe828b 0x1e2c450814483cf 0x11c0b18b6b1872 0x5400782e10efa) (w 0x3c1708144842b 0x11c0b18b6b0f16 0xa3400a800f0efa 0x58c52c4047842a)) (q (w 0x1e2c5b58144842b 0x3c00a82e1042a 0x51602382c50efa 0x1e4a0e2c1c50e71) (w 0x1c1c3c683eb1216 0x1e2c3c081cb16c2 0x1df40b183510446 0x11c007801505c2))) (q (q (w 0x11c0a2809b028a 0x5600789c90efa 0x107a023cbb70f25 0x18c411387a717e2) (w 0x1ce45db8c808137 0x28640a2c1c50f26 0x3c0578351042a 0x220404d8784849f)) (q (w 0x93c3188227159e 0x286419d829f0446 0x7ec3be821516d6 0x26e00780af06a2) (w 0x203a127ccbf001d 0x1e1a12fc7850262 0x1d9c12f84d91942 0x6dc19681c51026)))) (q (q (q (w 0x93c50f828d06a2 0x1f62127c00f0136 0x158428d85670b2a 0x8441ce83610382) (w 0x22fc55383db07ba 0x18ac39786bf0cfe 0x1e4212fc0771056 0x187c2cb87691332)) (q (w 0x1e4c3c68bb7139e 0x1cbc45f882b10ae 0xb4620188090e3e 0xfac3c6430b8512) (w 0x1e14192830b0697 0x15b423583a88617 0x273c2ca8597008a 0x22fc3a6874907ba))) (q (q (w 0x1cbc12f86bf10ae 0x204c5b584031056 0x67c57581b70356 0x543c2830b02ea) (w 0x1df41a8822303f6 0x116127809b001e 0x187c3d38c9b0fd9 0x7041ce85610ace)) (q (w 0x1b4c6248977093e 0x1e04404871f1056 0x1dc427b85c30f0e 0xc9414f8291053a) (w 0x1f62185c4d90806 0x159c2ca87a310ea 0xd840e0851b0ac2 0xf6c1ee8211073a))))) (q (q (q (q (w 0x1cbc35f867f117e 0x204c5b5882b0c56 0x5d457581b70356 0x7ec00a80450616) (w 0x3c3be83510446 0x116127809b0806 0x17b402985b70955 0x131c1fd81e511e2)) (q (w 0x2bfc520855b03ea 0x15d407b8c391a46 0x93e62489768137 0x704450878106fe) (w 0x52c1a68c391a46 0x15e469288c08617 0xdce5d585a2869b 0xc2c0b1815f0289))) (q (q (w 0x54022815f02c6 0x5418582c5001e 0x3c022816302be 0x118c57a8174828b) (w 0x52c1e0837f101e 0xc9c19581631026 0x1df426d84950f0a 0xc2e0078045028a)) (q (w 0x27343c384b50ecd 0xc2c1fdc4d90783 0x514409815f0296 0xa34007804502c6) (w 0x298c460430b828a 0x118c308829f0676 0xdfc415880f0d7e 0xfec5b584db092a)))) (q (q (q (w 0x51418584031026 0x58c0af814b002a 0x116007877d008a 0xd3c0ba81f51a45) (w 0xbac17880af02c6 0x5161758888815f 0x1e443c784c112f1 0x22dc27c87930ece)) (q (w 0x1c242bc81f50a7e 0x2bc17882f5028a 0x279c0078015008a 0x2be007804505d6) (w 0x2741e1803507f1 0xd6c4f941458146 0xec41fc84fd094a 0x29c19b83c30a36))) (q (q (w 0x7c00b8021050a 0x5140288087000a 0x80c10088c101ee 0x540b18adf02ea) (w 0xbd405782eb05e2 0xdfa043c00f008a 0xe7445c81c50412 0x21c0ba83291182)) (q (w 0x2bc17582f1002a 0x21e007804505ea 0x1df45b5881313ed 0x9840f9839d1172) (w 0x2bc17a82eb102a 0x21c007804505e2 0x11600789c9002a 0xa44516834d02e9)))))) (q (q (q (q (q (w 0x52c690837e810f 0x2ffc26d849506a2 0x1141708215010e 0x1cba057c00f002a) (w 0x84c42887930c62 0xb8410a8b6b028b 0xae40bb80af0446 0xb8410a8adf010e)) (q (w 0x3c00a80450efa 0x1e141f582d0810f 0x3c02282e10f1a 0x5d414483250446) (w 0x7ec043800f15ba 0x8261488174815f 0xb840fd80af17fe 0x512057c00f008a))) (q (q (w 0x2dac65b81770462 0xfca0a2c77d02c6 0x1e4c3c683db112e 0x32b210ac1631026) (w 0x852130c2bb13b6 0x5140ba88c1073a 0xd440b18b6b010e 0xb8456f877d015e)) (q (w 0x21e0078015008a 0x2e8445c88130781 0x212c0a5815f0676 0xaf40d581b106a2) (w 0xb8400a84db01ce 0x21c4d7816f02e2 0x1e12057c00f008a 0x204c201873904be)))) (q (q (q (w 0x88c12b81b70356 0xb840af832d06a2 0x2bea0a2c4d9135e 0x1ce43c2879108d6) (w 0x22e428f82310f1a 0x3ec07c8ad3037e 0x3e60a58171057a 0x1e14109886305a9)) (q (w 0x5dc0c58b6b0462 0xcec26c881301f2 0xd4404d817102de 0x51419d89af05c2) (w 0x54022877d015e 0x21c0b8816f001e 0x1e2402087908137 0x22e42a4878d0f0a))) (q (q (w 0x1a242d48d2d1876 0x88c12b81b70356 0x13640a2833b0136 0xb8400a80af092a) (w 0x21c4c3816f02e2 0x10600780450efa 0x1ffc5a4835b03cd 0x2fdc2b283c70b4a)) (q (w 0x6bc27e8319061a 0x261413f81ab0362 0x5bc0738bff057a 0x26e1708317135e) (w 0x1f1c4b689790f89 0x2457784c10256 0xd44473876f0f92 0x22ec4c3816f04ae))))) (q (q (q (q (w 0x26c26d82e1062e 0xf5402c40af8632 0x2409581e31a36 0x2f6c0b78319015e) (w 0xb8445d809b09b6 0x26bc0418041130e 0x3c00a8045010e 0x1d840ac87be801f)) (q (w 0x1060ac8750802b 0x1d9a022cabf1359 0x1a22043c751029e 0x2bfc31181b118ee) (w 0xc9c18c85a30b4a 0xb64453409b84ae 0xfac62240af85be 0x311207cc7910f1a))) (q (q (w 0x594451809b07c2 0x136c07c89e706a2 0x11f40578adf064e 0x81c00787510f22) (w 0x13644b487868137 0x1d443c8847d0136 0x26e103800f0ece 0x26c61c8d0715a5)) (q (w 0x2bc4e4832715be 0x26e103800f010e 0x1cd2057c47d0f65 0x13ac1f6874b08fa) (w 0xcb404d40f989d2 0x204c276409b8f06 0x1d3c0ab8736828b 0x11f43f7414f9886)))) (q (q (q (w 0x2bc3aa415f8eca 0x70c37c861e815f 0xe041f583a3084a 0xee44f089770e3e) (w 0x312440489cd13da 0x3c5cc815f015e 0x70e24a8771040e 0x84e1f284d91735)) (q (w 0x1dc426c8c7d0f91 0x97e02384e8842b 0x13b427484b3159d 0x3e216ac80d05a3) (w 0xb540af880d0966 0x13aa16ac207001e 0x257a175c8131366 0xc2e3c9878d176e))) (q (q (w 0x1e3436a856709ad 0xcde33f82070e72 0x57e07c84b302bd 0xd363b2846d0f91) (w 0x1e420afc15f05a1 0x2fbc1d9428b8516 0x1c05c858d0956 0x3bc672835d0856)) (q (w 0x14d422a849109b6 0x2774307850f17e2 0x32dc15d89a513b6 0x2e60b98291053e) (w 0x1e4c3a88bb719d5 0xca4103800f084e 0xf842d1830a869f 0x2f5a185c77b09d6)))))))) (q (q (q (q (q (q (q (w 0xc2424f81cb073a 0x194c36787811892 0x1dec18586e50db2 0xca40fd8203069e) (w 0x81c00780b902ea 0x3c109825e8173 0x70c274425f840e 0x70e406825f0ef6)) (q (w 0xca40e1425f864a 0x2e40e1c25f02ea 0x6a40e140b99682 0x2e605c82d905c6) (w 0x3c05c8a17010d 0x95c66840b9840e 0x9540b08bb08353 0x5141f081a88387))) (q (q (w 0x8c419b414589da 0x1b9436c86b715de 0xc5c16f816f028a 0x2f620a2c0b90386) (w 0x5143a8878708da 0x338a0a2c207001e 0xb7c4ee860f08aa 0x21fc23c87928353)) (q (w 0x14ec17542318db6 0x8c416884630672 0x125426d81a90b96 0x51605c81c3028a) (w 0x6a612a816106a1 0xb7c0d48ccb0e71 0x3c0a282130172 0x6a40a282d5040e)))) (q (q (q (w 0xcea0a2c0b905be 0x5c40a282319392 0x1fda0a2c0b902de 0x95627484eb07d6) (w 0x1ce412fc1570ea1 0x51404381a905a3 0x81c00780b905be 0x51616f885e8173)) (q (w 0x26e04d80b90f05 0x2ea205cca2f0f19 0x3e40af8cc71736 0x57e1e584d081f3) (w 0xb5616f81711581 0xbae36c83ed173d 0xa1a185c521102d 0x1dac3d54287852a))) (q (q (w 0xce60e18a16866f 0x28bc40486170b21 0xcee1f585211342 0x26a1a7ca810f19) (w 0xce439c437f867e 0x231a12fc08704be 0x5bc12b83398a66 0xee662483068767)) (q (w 0x24aa1e0c317010d 0x9d21f2c02508ae 0x2d7c344427581be 0x312465143f3934a) (w 0x101e4bc879087f7 0x1dba20fc5691315 0xea213c74f08da 0xee04e80a30726))))) (q (q (q (q (w 0x2421c9c1bd17f9 0x8141ea4091802e 0xf56103873a840b 0x2fd2022c5370089) (w 0x18bc1f8442f85ba 0x9ae31b826a87e3 0x2b4a16acc3905a9 0x18ec57d445785ce)) (q (w 0x135e31889e08977 0x3d2281c63f104d 0x30e457740f58c62 0x14a631e8a768a4b) (w 0x2be223cc63108f1 0x5c422b45478c76 0x152e31c8c5888af 0x1b822a9c62f13c5))) (q (q (w 0x55407a456d8c7a 0x15c61f683da81eb 0x15c225dc5210975 0x1ca22c6c73f00ee) (w 0x4543e54591822a 0x60c44745958ee6 0x16ce13e80088b57 0xe22e3c19117d1)) (q (w 0x24740ba45d79926 0x17b60a2877d0496 0x2c2a301c5210f11 0x1a34367830713fa) (w 0x191e0b88cbc8c2f 0x1d9c3c384b70b21 0x1e4c3c687810f16 0xb7c1218bc68b23)))) (q (q (q (w 0x197650289a48cb3 0x86232fc4f30cbd 0x12ec39c45458a8a 0x90c1a844bb8f22) (w 0x257c434866c8ccb 0x1e1a333c115096a 0x9f407446779892 0x15ce03e857281d3)) (q (w 0x2482344c0410f05 0x1d8234fc27f1236 0x297423c46ab98c2 0xfac5d146af8966) (w 0x22369c82b0d7e 0x57408146d58252 0x78463546e18192 0x1c0620985c28def))) (q (q (w 0x1c0e0ef827d0621 0x2dd2079c0f30f71 0x31c45ba47078646 0x1c4e1408ac48e13) (w 0x2c82394c1690209 0x1c0c004472d80fa 0x1cde38e878a8e07 0x1cee12381830431)) (q (w 0x329a39fc579168d 0x277a3a1c7270452 0xe3408447498446 0xdc1cd43898712) (w 0x2fc06040378a7a 0x56c0ac8734817f 0x56e336878a8183 0x135a1c6c7871366)))))) (q (q (q (q (q (w 0x1c223a6c79311ae 0x1e4a091cb750246 0x24bc268470992f2 0x1d66215835e8e9f) (w 0x131405180351879 0x1cb402d807d0e1a 0x102c04244c5849a 0x1c3600e88da810b)) (q (w 0x2dea3b2c1b304c5 0x1da610f82210366 0x1c023b5c1dd0621 0x21dc0ba47018bc2) (w 0x17223b7c8850edb 0x1de614087738832 0xde20f3c2e903cd 0x23743c2438b8716))) (q (q (w 0x271c48a8a0a8ef7 0x72c33a479f925e 0x1e962ba89d28f47 0x168a3a9c7530f35) (w 0x18bc3f3479b961a 0x24743b747c58c5a 0x1cde39b87868edf 0x1d423e4cbd102bd)) (q (w 0x1e0c3ebc79114be 0x1f864e887828fb7 0x1e323f2c62f1401 0x13a2390c78b0e42) (w 0x1cc00047eb8c62 0x1fb61f68571140e 0xfea347c68f1849 0x19d439c43fb8396)))) (q (q (q (w 0x1e2c3c181cb0c66 0xd641ad84d08ff7 0x1e8e3d18744902b 0xfb403b82eb09d5) (w 0x1fee4c687fa85d7 0x1e0a413c98d19c1 0x88c4c6883193be 0x24bc26883d10b46)) (q (w 0x24a44138a0309f6 0x34c43ed48278f92 0x14cc3cd824102ea 0xc0c25681911406) (w 0x2aa40ba483392aa 0x168c48881b70482 0x13ec49784d107a2 0x1f244aa88151066))) (q (q (w 0x1fee41387fb0efa 0x20ce4948a0319c1 0xf2c26889ef19c1 0x168a419c9291066) (w 0x13441e583d10e92 0x20cc41cc4fb125e 0x1d0e3a187909067 0x1df412681910f35)) (q (w 0x211e1818a030e86 0x1184428c0210011 0x64415a821f0caa 0xa043be824d178e) (w 0x10e44f785c30e86 0x211c1e584d1085a 0x1fec49488331072 0x19ee0bd867a9067))))) (q (q (q (q (w 0x30b2419c8330f05 0x15ac2074839895a 0x215c08b854d04d6 0x20ac34787370de6) (w 0x27bc278879112ea 0xf2c2688421125e 0xe8c2d484ad1072 0x1fc33548398f16)) (q (w 0x11041268838908f 0x1fec4948689001e 0x93400748399066 0xf2c1e885a310bf) (w 0x1a2427d892f09a2 0x1e1c41987fb1072 0x13e41e8874e8ff7 0xdcc36d474f94ce))) (q (q (w 0xfb41df84eb0446 0xdce25687c90e72 0x2ad439f8d3102e9 0x33843be815d01ce) (w 0x1d0e49487430fb6 0xf8c1f38a7315c5 0x2734350887f084a 0x18ac4ba84d70d52)) (q (w 0x5d403f89f4884b 0x170c49982810012 0x15cc268842d0872 0x1f6e554824d1396) (w 0x16942d1853b12c5 0x1d0c2f984249067 0xdcc26a85a9095a 0xdce3fd874f1252)))) (q (q (q (w 0xdb40f881a111a5 0x13c428283430a0e 0x13944e985f50bf2 0x159c48883e10796) (w 0x46408b85d30c3e 0x1a8443f88570dd6 0x20ac334868f09ae 0x12b43c8862b12ea)) (q (w 0x32ec10d41a18f12 0xf2c0ea81770ac2 0x13c42d181750a0e 0x105c2b382ef0a3e) (w 0x187c308860d1266 0x135c43f86eb0b96 0x12b43ed89750cd2 0x217c007874f0f12))) (q (q (w 0x24a440a86890342 0xdcc4c687fb0e9e 0xf2c39941a18f06 0x6860d087868437) (w 0x7c428285f70d29 0x9ac1cf86f906da 0x1bac08b85d10c3e 0x2504350887f10ae)) (q (w 0x20ac334868f09ae 0x1e443c4862b12ea 0x13541d98a1683e3 0x1cdc4978a7086e7) (w 0x12b41b9839f89f6 0x280c4f7815e86e7 0x279c4b28a1482bf 0x134410d842584a2))))))) (q (q (q (q (q (q (w 0xdcc0af84fb125e 0x24421b9c6310342 0x21fc4e683e10d26 0xf4448845f792ea) (w 0x266c2d046938796 0x285c30f82570ace 0x25d443f85f70296 0x68440a84d5095a)) (q (w 0x25921b9c3730e9e 0x134421c86110652 0x13541b984250436 0x260a0d0c6310342) (w 0x2cd21b9c0050176 0x96c0b085a7152e 0x5861e983d10796 0x1e4a212c53b133d))) (q (q (w 0x1f943c541a18342 0x169e0d084ad0f1a 0xe3a2fbc1150d1d 0xfac517841f0bea) (w 0x1be60d0878c8beb 0x1cce3e284ad0d1d 0x1ab44d4836d0c91 0x1e7c23983f109e2)) (q (w 0x1e2419d826b0a42 0x215c2568119022e 0x1bac40486fd1056 0x1e3439987c50cd2) (w 0x6842d3874f102a 0xd9452d43f18f22 0x299c0b687cb0d46 0xfa42b3856f0ba6)))) (q (q (q (w 0x14a430f861d06a6 0x1a8443f86bf14de 0x12b431589751056 0x1f4c3e787c50a92) (w 0xd4e1f8878682db 0x24621f4c74f0b4d 0x25d443f88151382 0xd4c0d084ad07d2)) (q (w 0x28841b08aa48343 0x1bc445f8ba30a9a 0xfac38f87250d6e 0xd4e1d189070ad2) (w 0x2ffa1f4c0bb0dcd 0x18cc3df43f185d2 0xf4c59a45298c5e 0x14342df456f8796))) (q (q (w 0x2fb424d45a78c1a 0x1a8e5d9878c8c3b 0x1e4c0d0862f0df1 0x1e0c20781f08343) (w 0x215c08b85d104d6 0x16a4415868f09ae 0x157427884411252 0x7c63c885490b1e)) (q (w 0x7c43c4833b0f19 0x28da0f8c9290f22 0x1a2449d458f8582 0x5d469888268d1f) (w 0x83c452824d0482 0x114c23184ad0e42 0x124c00782270fe2 0x113c4e384fb102a))))) (q (q (q (q (w 0x1992373c1a10866 0x5b43dc466585e2 0x1b9c3a7869303e2 0x12b4249800f1912) (w 0x205448684d508c6 0x10cc26883d1076e 0x18142df416d8342 0x2e4501859f09f6)) (q (w 0x1fc421984d107a2 0x5b42568463089e 0x1a843f041f18342 0x88c34484e90dca) (w 0x1fc423184ad041e 0x118c25689290172 0x1b9e0d0816d0912 0x84433e88570fd5))) (q (q (w 0x88c125877d16d6 0x12b40b0820f05a2 0x70437380b908c6 0x5b424481f10ac2) (w 0x13443f8890d07a2 0x118c25684d5102a 0x271a0b6c1a10866 0x5b43c941a18b32)) (q (w 0x7c6624815a82db 0x8464ba86d10f0e 0x1b440f84599895a 0x226c25681f192ea) (w 0x5d40fa8c508cfb 0x34c40738c370322 0x9dc3bf46e7801e 0x170c3c187910a96)))) (q (q (q (w 0x18840da822302ea 0x23fc1cd85a50b06 0x1004518836f0a62 0xf841f587370f1a) (w 0x226c33e816d139a 0x93465846f9895a 0x94e12987388e43 0x29042cf81b702ea)) (q (w 0x16fc51886210bc6 0xfb439b878d0802 0x13ec4e683e107d6 0x226c0b684ad0df2) (w 0x91452a467d8cfa 0x16c03e809d047e 0x118407080e50012 0x52c1b787370802))) (q (q (w 0x1a2401a800f16ea 0x290237cc98d1136 0x3840824725849a 0x8fc66647338192) (w 0x11840ba8b8306e2 0x2d340738ab50216 0x16fc2e485e30e66 0x1be427d87370802)) (q (w 0x1a24518800f006a 0x226c181816d095a 0x19f45ba898d0296 0x15d4520467d8f0e) (w 0xf4452584d28df3 0x2b823a1ca6709f2 0x291c37c479f86b2 0x28c44e6834b0f06)))))) (q (q (q (q (q (w 0x1b923e2c89b095a 0x1c042758265124e 0x1a4c48884d307c2 0xd3c3cf84ad0aea) (w 0x5b43a184ad1892 0x1f1444d87870fb7 0x1c923e2c16d0cfa 0x5dc01447258aea)) (q (w 0x141c535837100fe 0x158427881e10012 0x99a3f0c03513a6 0x1b9c31080c31086) (w 0xec2310ca6709f2 0x159c11187e10ae6 0x1bf437589670b2e 0xd2c40486690a42))) (q (q (w 0x18843c487910f1a 0x3c01a87330e4a 0x133c266835f0d12 0x52c44d898d16ea) (w 0x5b4181867d0f8a 0x18ec31f87be899b 0x116c1f4884c8c43 0x7d410c800e87d3)) (q (w 0xa5c19982f903f6 0x1182061c0c30a1e 0x18743dc45a78b4e 0x1b6435086cf068a) (w 0x15bc40984eb0dca 0x10b4269833303f6 0xba40b385a70802 0x14bc31080c31552)))) (q (q (q (w 0x176c499860d095a 0xc0c44583e90582 0x7ec10d40c396ea 0x1704269828f02ea) (w 0x30c27d89191496 0x176c499888b0f3e 0x17041478aba8187 0x30c518853509f6)) (q (w 0x176c306888b1266 0x34ba061c16d099a 0x5d446083c5122a 0x222c3cf8743052e) (w 0xd3a2b7c5db1266 0x33dc67a86890c42 0x15bc51885390662 0x222c30683e90186))) (q (q (w 0xc0c25684cd0bb6 0x22e42cc40c382da 0x12b4450821087d3 0xc9c1b98284899b) (w 0x1a4c269842d0e02 0x30c18184cd0e86 0x5d21b9c79f02da 0x1336193832b135e)) (q (w 0x22e40f8456f838a 0x84645c821083e3 0x1f6a2ccc0870fb5 0x16640b688b90ade) (w 0x1e1c25682111172 0x30c19680c306e6 0x196456f421182da 0x86c269892f09f6))))) (q (q (q (q (w 0x22841bf43738496 0x5b41b9877d0adf 0x1d44277879086e7 0x18dc1bf44ef90ae) (w 0x13bc34883b90fa6 0x6c40a58bc90efa 0x2e840a289af05be 0x1c0412d8adf04ca)) (q (w 0x244426983e117a2 0xdcc3a186930aea 0x5163cf816d095a 0x39c6988c37114d) (w 0x13be04d877c86e7 0xfa445c83730b31 0x5b40618211028a 0x51445c833f09de))) (q (q (w 0xcb43c380c30422 0x2b7a0a2c16d0186 0x30c0a285db1266 0x2dd449d40c382da) (w 0x12b4061889b08c6 0x1e7c3a18692828b 0x12b43ff868e8423 0x5b444d84cf08c6)) (q (w 0x1dd20a2c1450186 0x24ec51787bf02aa 0x3c125820e86e7 0xf2c3cf8493028a) (w 0xfa6061843309a6 0x7c2277ca2f0ee9 0x5b419684ad07d2 0xd2c2724145828a)))) (q (q (q (w 0x84445c882b10ae 0x118c0b684ad09a6 0x7c60a280c30866 0x7c426789250171) (w 0x118c0b684ad028a 0x520a2c7870186 0x188427484e507d6 0xee44fe849c802b)) (q (w 0x1b3c37286531892 0x276400a41f18db2 0x113c2df81f109f6 0xf441e5848908c6) (w 0x5142ed843309a6 0x846256816d0186 0x13ea08ac1150c2d 0x113c2df81750dfe))) (q (q (w 0x176c10883270656 0x1e1c061814502da 0x514242816d1462 0x113c2e142118186) (w 0x14ec46081750522 0x521dcc5db1092 0x176c23183b903e2 0x45427740158912)) (q (w 0x21c1a584e6822b 0x5461c81150db2 0x1e1c24485db08c6 0x10cc26983cb078a) (w 0x514256816d0422 0x5142428a310186 0x1f0a00ac16d0186 0x30e44c87ef0c72))))))))) (q (q (q (q (q (q (q (q (w 0x1c7437985cb1295 0x4561d18975083e 0x1e320a2c0150f01 0x5b63c9878b022a) (w 0x124a108c3a305d5 0xbae40a84331406 0x46a19cc16f0671 0x126c336803f00ea)) (q (w 0x1b6435b86cf07b6 0x1ce41d183ed09d6 0x24a409a84ad0f16 0x31ca01fc01509aa) (w 0x1e4439b838d08e6 0xee60c98b1c871b 0xc3400484190b85 0x5d40c389c50caa))) (q (q (w 0x2e5c18f831b11a2 0x9341dc831f128e 0x13540a2803f07d3 0xfc1f4898c807f) (w 0xfe3c384d5028a 0x8463de82110e81 0x24ec4ba86d10719 0x11044e683e307ce)) (q (w 0xe3625689290b52 0xbaa1f4c0eb1241 0x10cc24484d10796 0xbae1c6815f82be) (w 0xbac1c6c00f0d11 0x30c1cf403f807e 0x1c9a175c4ad007e 0x168c3c182231252)))) (q (q (q (w 0x24bc26883d10796 0x5d21cfc03f09f6 0xe7c4c68d0319ba 0x51426883d1167a) (w 0xfc27d892f05d6 0xa441d98c84807f 0x10e449785c309f6 0x92c10d84d1085a)) (q (w 0x13c42b5854c85d7 0x1344210892f081e 0x1634058825b0436 0x1b6442e866d04d6) (w 0x202439786d10de6 0x12b4220894112ea 0xfc175877d0b52 0x18b43d783a309aa))) (q (q (w 0x543d980150f6a 0x9ae26a803f062e 0x18c40b086bd0b19 0x1ed43be83a309a2) (w 0x13ec49783170f5e 0x9ac00a82eb02be 0x1eaa0afc03f09aa 0xfc00a815f062e)) (q (w 0x4ec437403f89aa 0x586468870482bf 0x62c135c45b1241 0x61c66f42eb98b6) (w 0xdd40c9851c873f 0x103e351856c8767 0x84220fc22f0a8d 0x452108c4eb111a))))) (q (q (q (q (w 0x1ec431787af095a 0x182c3e141158f6a 0x12b401f816d0a52 0x135400a8115062e) (w 0x224201fc787007e 0x169208ac3d1078a 0x2459b807d0f92 0x91c10c821d030a)) (q (w 0x2eea0b6c73f02ea 0x1e244c68521143a 0x20ac42b83eb12be 0x1e4406188090dfa) (w 0xa0c0b683170f1a 0x10e462d85c304f2 0x1d3c08a84d1085a 0xfc26a84ad03be))) (q (q (w 0xb2c34040c3828a 0x4ec344834482db 0x89c40486970f06 0x51418b80c3001e) (w 0x10e462d447389aa 0x1b9412a4485885a 0x315c4c68b6b08de 0x1a7c4908177003e)) (q (w 0x1df4349857f08b6 0x1354256800f0286 0xf4c1e58227102a 0x268c62d84d1078a) (w 0x9fc01f874f090a 0x5140618473062e 0x88c5c940c389aa 0xf141e8821b0ac2)))) (q (q (q (w 0x56416485028287 0x1e0c020834e82b3 0x2b344998cd484ab 0x1344547842d0872) (w 0x8ac3ae434f822a 0x86c0a1822302f6 0x2b344998c348287 0x1dfa237c42d0872)) (q (w 0x1e0c315867f0286 0x50e494846f09a2 0xf445668d1d04b9 0x2a3c3f8844f0afe) (w 0x3c3be8143121a 0x1e0440a84d5069e 0x5401f80c30e9e 0x2a3c21c89188287))) (q (q (w 0x95212ec81509a2 0x50c12e8115001e 0x5425689290f02 0x5601f874f0186) (w 0x135400a83170289 0x304c0748d1e802b 0xf142b0857f155e 0x51424284d107a2)) (q (w 0x5600a803f0186 0x2dd444d8c530f05 0x30e32a8836807f 0x51201fc03f0efd) (w 0xc6400a803f0646 0x1e2a074c015028a 0x6cc551414382a2 0x956219846e82a3)))))) (q (q (q (q (q (w 0x204c49682110f71 0x53e1ea8621029e 0x5d429d84c31875 0x6e4053814e8423) (w 0x24cc61d84630f42 0x59c3be85db0a6e 0x114c2df84fb073e 0x5d41088933089e)) (q (w 0xc7419083cb07a6 0x12b412a84d30c4e 0x24cc5b4414f8bb6 0x53c2448cf50373) (w 0x5407485db028a 0x846227884c829f 0x15840ba830d1266 0x189c18e8321078a))) (q (q (w 0x6e212ac5db09a6 0x9542168433159a 0x3a42ed8145029e 0x540a28319002a) (w 0x3a600a81450646 0xbaa0a7c4fb02c1 0x53c18e8b690c4a 0x53e0748145002a)) (q (w 0x24d449081890d3d 0x158418e81e302ea 0x134c1e883c5022a 0x3a419084850e86) (w 0x53c0a28323002a 0x114415d4115802a 0x316c1908aaf1116 0x4540a285db04fe)))) (q (q (q (w 0x27c200ac01501d2 0xaea074c30711c6 0x6dc32a4115852e 0x1df20a2c183133e) (w 0x1de0388077043a 0x1dfa0a7c53b1601 0x2de41ef41618ef6 0x946128847e8373)) (q (w 0x101212ac5df02e9 0x33da12ec5db10a6 0x2d406742eb852e 0x24ca067c43f0b8a) (w 0xfec3c0434f8bba 0x6721e2c7870f16 0x6745d343cb803e 0xf4e0388b6e87a3))) (q (q (w 0x325410e43fb87c2 0xb5459f442d8432 0x16c0a442d5862a 0x11d423d86ac8873) (w 0x114614d82f8887f 0x11be1d181cb0cf1 0x11ce16e84770c21 0x8645c281d509fd)) (q (w 0xf7223ac23f0772 0x13aa23bc6970d6e 0x191a1f1c3e30962 0x2c4352447b8366) (w 0x160c5a144238846 0x27640ff894c890b 0x12762bc8b968937 0x130e31b846b1371))))) (q (q (q (q (w 0x23da267c00717c9 0x223427644d183be 0x134e1f5822f0c7a 0x13a2273c6391411) (w 0x8bc49644ef88fa 0x1b142244529896a 0x15ae04088f48a8f 0x30722b6c07d19d1)) (q (w 0x1ae41ed457f84fa 0x16663ca87be8b1b 0x136a2d3c2db0575 0x2a5436641298252) (w 0x7ec10080a68b8b 0x185e0a687908c17 0x18761208b51164d 0x184414b89330dad))) (q (q (w 0x4ee09d87528c43 0x1a12312c22d0e95 0x2acc27f462784da 0x18b629d889f135a) (w 0x1e5c3d688750f31 0x21841a280f28cb3 0x15741e189d281e7 0x19e64fc87828787)) (q (w 0xb9c33ec1831791 0x27e445f85fa8d03 0x12dc2fb45fb8e5e 0x31e43b185168bef) (w 0x754673468597d2 0x1a46365844c8d1f 0x170a0bec17d12e9 0x184a349c29f0522)))) (q (q (q (w 0x862206c2bd081a 0x2922cec59d0a1e 0x1cba352c07f005a 0x12cc27445518aa2) (w 0x23604686b48d73 0x29a35ac5330b49 0x5221fac06507ea 0x218449d46bd8192)) (q (w 0x1e1c333878a8d8b 0x199e3b387810f1a 0x6ac30785b90a2d 0x841bb46cf8366) (w 0x1246007849086ef 0x184a373ca931359 0x25ea228c60d08a2 0x154a317c5690c5e))) (q (q (w 0xf2c10c46ff87d6 0x143c30943cb843a 0x1d0e290838e8e4b 0x87c28c838706ed) (w 0xdde29981870d6a 0x21621c3c2cf1015 0x154228ccbf1160a 0xd9c2d245518746)) (q (w 0x168445e865a8e9f 0x227c2e181b30856 0x196e2ed853b1876 0x1ab23a9c4b31399) (w 0x254a3aec46508d2 0x23323bac6970e2a 0x18c4647477b8366 0x1e5e27c8b308f2b))))))) (q (q (q (q (q (q (w 0x1954110807d04c5 0x118c481479f83ba 0x13cc334897d0dd6 0x21844ba47a186d2) (w 0x2ac41f2839e8f57 0x19e643086788f5f 0x1ed6430832b044d 0x1f160b78583116d)) (q (w 0x1cac30d84290ba9 0x21222eac8090e3e 0x41a3e4caff036e 0x2c4a047c109011e) (w 0xfac40147db80a2 0x83e3f8820e8fc3 0x2ef44c686a315d9 0x5923f5c463003a))) (q (q (w 0x10c418b80fb177a 0x6dc2d5851f0fd6 0xaf400e853b0f1a 0x9f43c98c310362) (w 0x51413f8273056a 0x14640fd879e81f7 0xe5469d4145978e 0x9fc618854306b6)) (q (w 0x16ae15a816584e6 0x16ac3cfcbcb0431 0x9cc13f80fb028a 0x27240ee82b7056a) (w 0x9cc39d879e81f7 0x16ae1d18cb4828b 0x1e7e3be828d06fd 0x1e3c3d5870b0691)))) (q (q (q (w 0x1e243d0878a8693 0x1e86430878f0f0a 0x1e323f5c8c30785 0xdfa3fdc8bf1022) (w 0x30441a848118806 0x20560a582d10d12 0x218431d82d50f19 0x3543a8846d12fa)) (q (w 0x1e243c2827f01c6 0x5d216ac5b301d6 0x11e2413c53b1212 0x184223cc3470d32) (w 0x1e3c2d885cb1a0e 0xc84201866905fe 0x14dc27881750a5e 0x205416a851d0a36))) (q (q (w 0xad4139827f04ca 0x16cc01280e3056e 0x1e345108792804b 0x204c2cb42d58f16) (w 0x2214186821685ff 0x12dc35186428b67 0x1e1c3c687930ece 0x102c22a8784896f)) (q (w 0x172c2e781790c22 0x22b42d885b50a0e 0x1bb40f5878f0a7e 0x1df43d5872f0e16) (w 0x75c18a814510c2 0x14ec27e878902ea 0x30c428c87930a3e 0xf415b827304ca))))) (q (q (q (q (w 0x343413f82b5004a 0x118c4308a24807b 0x7ec0ba81b70c26 0xad42d9803d0f1a) (w 0x940ee821704e6 0xfac6504145856e 0x218419187670f0e 0x940a289c901f6)) (q (w 0x205426c803d0f1a 0x9400180ef056a 0x5920a2c77d04fa 0x3ec4558217036e) (w 0xad4139827f1862 0x940ee803d056e 0x13f441087a081f7 0x35413f8cf90f5e))) (q (q (w 0x51407382b5056e 0x27243be80fb004a 0x51622f851c81f7 0x3ba0b2c34b096d) (w 0x3be001800f09b2 0x184c28f85cb02c9 0x1e0c659878c82cb 0x20540b281798632)) (q (w 0x81c0778611001e 0x9415a80fb04fa 0x1fec34e4165807a 0x25641ea809b068e) (w 0xc540fd820102ce 0x2ddc27e8ab102ea 0xd6c1ae83f902ca 0x20540bc84030bde)))) (q (q (q (w 0x1844309851f001e 0xf407d8207061a 0x59613f8273056a 0x59e3c6841f0f05) (w 0x81c077877116ea 0x9f4012803d01f6 0xad413f8c310a3e 0x1e1a0bcc9c904e6)) (q (w 0x1e343c187670a52 0x118c0bc831916ea 0x3ec10380ef02ca 0x59613e8025007a) (w 0x20520b3c9b302cd 0x30c428f8167001e 0x3bc0b283170646 0xf407d820704e6))) (q (q (w 0x9fc13e82b5004a 0x1e1c1178478804b 0xf63c687830f26 0x1e0c3c989b3081d) (w 0x2744c640ef8f1a 0x78c5bb40fb8296 0xc02e803a82cb 0x18442e583488077)) (q (w 0x59e0ef855e80bb 0x1b7200ac4d90029 0x128c43e41798c6e 0x2f220ebc92f0b7e) (w 0x5d4121818305be 0x9ce1958327042f 0x311213ec8131399 0x9240e242df8822)))))) (q (q (q (q (q (w 0x52c17083510693 0x10c450b82e1810e 0x2ffa1fcc77d0296 0x1dda205c2d90522) (w 0x103e13282770dc6 0x194c20789fb0f1d 0x256c37286db0812 0x31243c2846b09d2)) (q (w 0x103e13b85a68813 0xc9420584090f25 0x10261398791044e 0x1e4411384111275) (w 0xfe410b840904e6 0x1df413985630efa 0x3102204c9c90f02 0xf84534440b8696))) (q (q (w 0x8f43c8840b1882 0xfe420482730ac6 0xca417042738efa 0xf842d1881285c3) (w 0x1026409880e87f3 0x102e1f085a30695 0x18c4101823d139a 0x1d9c19587930982)) (q (w 0x2d6a170c2e10652 0x148417f441f85b2 0x1e2439788bf0f1a 0x92c11187911172) (w 0x33fc3c242ff8492 0xc9c3c48791044e 0x1e12218c41f01aa 0x277423182c512fa)))) (q (q (q (w 0x107c06a87890862 0x309a218c29f064e 0x89c3ea87d10426 0x1a4c4ee879104e6) (w 0x116c22a80e7042a 0xa7c218844109b2 0x107c1038327064a 0x10ec5e342138296)) (q (w 0xbfa109c2d90426 0x32dc14f843b137e 0xb6410985ed06a2 0x85a109c2e1040e) (w 0x2042109c21305c2 0x84c0ba877d0a4a 0x84c3cf421585c6 0x85610a8c39042f))) (q (q (w 0xdfc318832b0f25 0x15bc10a82130efa 0x15ba10ac2130efa 0xdfa139c77d1872) (w 0x9cc109877d058a 0xc9c20142138426 0xbe210ac213042a 0x17744f78bf10916)) (q (w 0x9ce0b7817319ba 0x2e3a16cc1ad1445 0x6445c2800316ba 0x5d40c1854485c3) (w 0xbfe01282bc85c7 0xb6649181f505b1 0x21843c180410079 0xaec16c82be807b))))) (q (q (q (q (w 0x91c1bb42d984fe 0xdfe235880686ef 0xae220fc2451199 0x62417382ff85fe) (w 0x178420a85c28863 0x10ee610800e882b 0x16fa10ac21510c1 0x540eb44798bb6)) (q (w 0x9d616d827483af 0x26a245c6310d71 0x18c4357409b842a 0x59e1018166896f) (w 0x149201dc16f0075 0x12240f3450785e6 0x146631f8ad683cf 0x28a2292c63112fd))) (q (q (w 0xd6c01b45298c7a 0x14fe29986ce806f 0x131219dc63b0675 0x21841b944c582ba) (w 0x158e31b85f486e7 0xd1a0b6c63902d9 0x8721a3c33f10c2 0x5bc283456f83be)) (q (w 0xc2e31a830a8a0f 0x28922d3c6330e55 0xfdc01b45b18c76 0xfde09284c4806f) (w 0x23121a9c4b306a5 0x9ce5cb894d04e6 0x131634b84630a8d 0x432095c12b0ed5)))) (q (q (q (w 0x23cc3bf454782d2 0x127e2c6849e8b67 0x16363c085f70ecd 0x109a2e7c9b31399) (w 0xd36407834d0f2a 0x109e1b4864d16dd 0x1ce2109c213042d 0x1a3434b879314fe)) (q (w 0x5240878781060e 0x3044d2826502d6 0x1df4109809b001e 0x3441b3835f0436) (w 0x168c10085dd001e 0xa040ed820303f6 0x5bc4d2817307e6 0x1242060c213198a))) (q (q (w 0x85e2df8b1b089e 0x2744182820b07b5 0x1b6435086530d6e 0x1f7c3d684ed0dca) (w 0x1cbc3768a2a8417 0x12a4589420b8416 0x82c0a5814900aa 0x206c24084370f0a)) (q (w 0x13c427d8561073a 0xf84430809b042e 0x82e231877d0426 0x82a01dc04d0075) (w 0x99410081f50fe2 0x80c0fd85a30a3e 0x26940b983f303b6 0x18441098cc502de)))))))) (q (q (q (q (q (q (w 0x172060c5390182 0x21843b889b908c6 0xd3202ec21304ca 0x218402e84d901f6) (w 0x8040fd800f0426 0xbfc138831f127e 0x2f0c413816f198a 0xbfc49f819b09fa)) (q (w 0x5cc2d183e10182 0x5bc4d2820303f6 0x2de4223405d998a 0x80c0fd85a08183) (w 0x83c4dd405d80ba 0x17419083f31116 0x33140fd816f02e6 0x2634407405d8406))) (q (q (w 0xf84109886106ce 0x80c0fd85a308c6 0x170c03e866a83b7 0x168c0ed842b17a2) (w 0x80c0fd85a10c0a 0x7d45938219031e 0x2020edc1fb00ba 0xadc2e4420186ce)) (q (w 0x1774100420b88c2 0x1562107c18f0c22 0x82e308820b08b6 0x82c3c284270f11) (w 0x20f4107884509f6 0x63c0bb8cc503b6 0x7d459380710432 0x168c1f085a10a3e)))) (q (q (q (w 0x76e0fd820300ba 0x9fc2bf8c190011 0x7d410c818f03b6 0x1b202ec05d03f6) (w 0x1e8c3dc406d82d6 0x11ba0edc8610f9a 0x1e2c3c18739045a 0x76e4c68b6b03b6)) (q (w 0x82e26c87710789 0x72c1d184b50ca1 0x1e2c3b387811892 0x83e26c877d0f0e) (w 0x84c10bcb750ccd 0x32a439c421b89b2 0xf841f685670efa 0x18c424f886d078a))) (q (q (w 0x1d9c3c08c490746 0x1dc43c3878b0f26 0x22842778790845b 0x26ec2c1814c84e3) (w 0xd364af82710f1a 0x147c3c1858f1875 0x1e343c089670632 0x159c101814d03e2)) (q (w 0x1d9c25a85db1376 0x1b7c45f86e50d42 0xfce4508808878b 0xfca213c2130efd) (w 0x12d41a686d9078a 0x1e021a6c7870ece 0x18440f8844f18b6 0x3d425b82c10b96))))) (q (q (q (q (w 0x13643c384b50916 0x3d63b382130f06 0x13ec20985dd019d 0x5d456a8cdd019f) (w 0xfb44c784250e72 0x257c275878d07c2 0x3d42318aa9101a 0x18c425a82130f06)) (q (w 0x541a687930516 0x13643c38767010e 0xb2450440f58ea2 0x9420f8c77f0c62) (w 0x25340ba8833019e 0x1e341f0814f13ce 0xbb4318895f09d6 0x12d407a81f10f06))) (q (q (w 0x541a687930516 0x13643c38767010e 0x18c4231880d0ea2 0x21c00a834d0f26) (w 0x1e4c354875109b2 0x1d443c38087069a 0x1342067c01509b2 0x7fc10440f591d2)) (q (w 0x7844748895043a 0xecc28e8009030e 0x13e420c84590b82 0x3d45d6414f874a) (w 0x5d42998b2c81eb 0x315455541f1979e 0x7540b38b950f2e 0x13e40f881750b8e)))) (q (q (q (w 0x168c589856083e3 0x15e40ea88450482 0x20dc380835e83ff 0xdd458686550b02) (w 0x61c2d0833906de 0x8262998247114a 0x167a128c1651759 0x15dc1e185a3038e)) (q (w 0x3c06742ed878e 0xe960108460869b 0x1d443c3828b0f25 0x9c3b481088517) (w 0x394230801b0042 0x9e19480ce8037 0x172c3c384d70f25 0x292c26c84130b7e))) (q (q (w 0xfce1e08688878b 0x61c209ccd5019d 0x271c22c851d16a6 0x30a215c27f078a) (w 0x30e0c38b2d036e 0x5d42998af70a2d 0x2d5a21bc3210b02 0x1840ba835f01ea)) (q (w 0x9fc1e284d9149a 0xdbc578846080c3 0x544f5835f0b76 0x11f41c3877e888f) (w 0x1b4c3b0446f8f22 0x11be237875b0ebe 0xd8422c85bf0b96 0x22e422383591032)))))) (q (q (q (q (q (w 0xa0c13f80ed09b2 0x28e421b835e888f 0x10ac1e28061088e 0x16fc302846080c3) (w 0x18402284128857 0x10de01c872880c3 0x117c66a8cd30ada 0x3c28a8a9f106e)) (q (w 0x1140ba8489147a 0x334c01c8546888f 0x3c18a8cd50ada 0x111c303800902ea) (w 0x122451e82830b7e 0x10da01cc061008a 0xc5466a856d115e 0x5d401c845b106e))) (q (q (w 0xf140228a3d0912 0x271a01cc061001e 0x5a45c184f70642 0x306c2b68315115e) (w 0x5d400783c519aa 0x30c01c8061106e 0x271201cc061001e 0x33a030cb2d036e)) (q (w 0x63420940c3863e 0xecc1ba800f0a3a 0x1c6c25040398072 0x1e1c604889d0746) (w 0x10045c0810f0a02 0x172422c851509b2 0x145428e81b102ea 0xe601c85c908b2)))) (q (q (q (w 0x1e1c3c983bf0f05 0x1e4c4d98d42831b 0x224c28f85cb1812 0x116428a852f0b82) (w 0xc021bac4d90b92 0x84c43c82bb001e 0x12c425782cc8767 0x1dfc3c887370bfe)) (q (w 0x22e433487f90f0e 0xb3628f837d0a62 0x13ac27b813b01e5 0xd9c17d8b7502d2) (w 0xcac42b86a107c2 0x34c415862b090a 0xb3440c83310f6a 0x14540d8817503d6))) (q (q (w 0x136420084590a3a 0x145428e81b10766 0x3da079c45b08b2 0x2aac07981f10afa) (w 0x14740d8817506ea 0x106422c85cb0a2a 0xf1426c85c90b82 0xec0e440f38072)) (q (w 0x1f5a01dc14b05a2 0x26c22786111366 0x3c22e877d0566 0x1064142851d0322) (w 0x136401c80f308b2 0x14740c58175171a 0x106422c845d050a 0x7c60798039002a))))) (w 0x7d40fd882d0699 0x2cd8662 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(7,1425561),(9,10847144907794660253719),(10,16309264599),(13,4381532852081158947886562408562823),(18,1121499123834839191),(19,1094492919904444568),(27,72845750544066088493457553),(28,8966158075596008546484),(29,2810193375402993814417221694478998006437863457),(30,76171182054767300675797039),(31,136352328237212),(32,10201079841),(34,1121523315976626345),(35,16912711773),(36,990912328102002771),(37,16309379303),(46,9187573055920308412589),(48,1040455770481967273),(54,4462635250373628241199814742769802),(55,1135039612953886896),(59,96768431890447),(65,11678122127),(66,34759827421229969580310534),(67,10470228001),(70,537329149327595157081480634511),(71,65288783350142316842197135),(72,114910240563337),(77,12281446447),(84,139104395862189),(85,13355924648408021164079),(86,6937411062853300212682059015684176),(87,1116994972370542650),(89,534854176828936409132123234440),(92,16106881112),(94,127557845844088),(95,133605830647955),(96,1540357522304196690),(97,1094492919501791384),(99,47189460052425859838996917693020610586),(103,133605092458648),(110,9187573050975391776947),(116,37783396492987538063376410),(119,76171182126839191048675360),(121,8966158075596008489138),(122,8670987648018593210537),(123,1062978719843827886),(124,871585959134110364018242748448),(125,7084342435913606955041),(138,100617462104214),(141,3062420740409147867142),(142,4362469405),(145,864793943195303969),(148,117660294799507),(149,986391134678147211),(151,119859250954395),(152,127555697582167),(156,1135035763588415581),(157,1116998272919207993),(161,15705260107),(162,1040455773166289047),(163,869297544232173721),(166,139104932995244),(167,9003105611887832391855),(168,76473745663680668939722921),(172,4169378527561896026137),(173,1558374120105402394),(175,5030488237823817948158127096774670),(176,117659959230487),(178,9298240006267967332491),(179,1058470169796796589),(182,1042418959786412277015595376678),(188,4464634533977927385120),(190,576524531696025650),(192,74962256293718159898493070),(198,9298140903426866151456),(202,1040432681274515591),(208,5111781311830288920194593298546779),(212,869295894494945425),(220,1504328725218017294),(225,1121502421430018193),(226,10470162465),(227,128105185681579),(228,5111711971772808855189187672096916),(235,134156727894237),(237,70730204092642242746343471),(243,75263565325826098019377288),(247,1058448728716075162),(248,8966158075596008743092),(249,129206173704365),(255,1085496717443719341),(256,8892285521557569224838),(258,138554573168781),(260,73451135926201571194822825),(261,9298212973672402223151),(262,3288653839),(263,1053960522788356252),(264,9335174031209475530930),(265,1581239),(266,1499265),(267,8855491117553043325084),(269,8855491115903373205660),(275,16913465473),(277,35737819283481),(278,76171219020327338066018318),(280,1135013221050450076),(282,1842034374364004401),(284,93696068076206599713513494),(295,702631916721365034),(296,76171182131347190468534447),(297,132503030833168),(298,1121531013698519208),(302,76473745663681218024767700),(303,136902150914081),(304,828762948696744074),(307,9003105606937009897652),(309,8966086009753754329254),(312,1585403414450536473),(313,41875732788927864769848743848475754641),(314,100617461899411),(317,4722884455657577693222),(318,1080943083996807200),(323,1103514962096447634),(325,1135043460170186784),(326,1966209),(337,707145415577936006),(338,435803256654173686345998860422),(354,2064513),(358,9335147003014507061421),(360,10201727009),(362,1657463217445486696),(364,1094477526070411414),(367,83571004538912),(368,69823804974938738677637293),(369,70729023460508926341406892),(373,9335174031209408176300),(374,8892389113699881296052),(382,1116998273120780440),(383,1121499123901980838),(389,544997684231733304),(391,576529478961553490),(411,981886983817895994),(412,9298244509318174343337),(413,563016481458937944),(419,175926222913568),(420,869292046606893089),(421,1966161),(422,133605092606108),(423,1121529912375287977),(425,1040400240983498843),(426,53199119357155448965939336),(427,36271058496239748084465688),(435,132505379938449),(441,1080969474154922072),(443,8892371099301103132841),(447,13872496542763753201751),(451,4722911482202137485337),(452,7416487435122425118868),(453,128108541304966),(454,12886327329),(455,563012083009781840),(457,128103306305670),(459,8006792252681929171110),(463,1121523314097250473),(466,7969961829221199372423),(468,36271648796553706417479720),(476,1040428282691068039),(480,106115422683169),(481,1062978719844090065),(482,133605831139541),(483,129207784546474),(485,8486322025807343861928),(488,69519950035413760782499974),(489,1504280897536057424),(490,1080969473349263407),(497,1585337443686129696),(498,14564253847),(500,8966085996559346221191),(503,1135035757280059467),(504,1121514516997619865),(505,12550602785),(506,72845344589573134576918664),(507,72845861093901949281116299),(508,129754184417361),(509,1504317184104259671),(510,16107839632),(511,130303873360038),(513,16913399937),(514,76473745663681218024734920),(515,136347831394396),(516,1080943083996774432),(517,15839133777),(518,75264192524140601371189414),(519,1094475326912929942),(520,10201538649),(522,1139544311086096562),(523,9187577560622870315190),(526,601707171445247327774319198361),(527,810745251451199633),(529,28110587807869520008265734),(530,1121528812863414441),(531,1581110),(533,616567590404861635698158518422),(534,8597218666330316988586),(535,1121523862846480534),(536,1121499123834757255),(540,66496823744058005491163275),(541,1040432681274720409),(543,224306345377817),(552,75264192533143952200892568),(555,9335174016363987919017),(558,134704335896755),(563,11437819058456290058278),(567,5030631863654675295281517639401542),(569,1121515066753458342),(570,73148535446313658018480273),(571,176476985540622),(572,1139547611231699154),(573,8929061901823307538601),(575,9187564032779745624237),(578,139104395853997),(588,16309305525),(589,1121528813870252205),(590,9187564045425672847533),(605,74958713987363625830318112),(609,66526628208720),(610,1445774783236685846),(611,139103053766856),(612,121510733349021),(614,139101174177937),(615,96768768565387),(617,508955140766949408),(618,138553297944732),(627,66524816015392),(635,7933050312382290796692),(641,4169378527561963135008),(643,136905372475561),(652,508966135883227168),(658,68725382578205),(660,34155991687204313848217632),(661,9664208929),(662,891425031574052344718489616454),(671,75264598474125004770779305),(674,8633913992795529773222),(677,544971292731113504),(680,576520133112717354),(681,563012083009585200),(689,563016481458970716),(693,788225052210446470),(694,842269349196734603),(695,1058448728581857422),(696,183623408033806),(697,1058442681200550027),(709,9298244509318174605513),(710,8965955375124030922843),(712,76171182126839190646915119),(714,8486484144393913065499),(716,12323506010706632294464),(717,9187577560622870315189),(718,72846377854976078946623658),(723,68726725247041),(725,576519582752923690),(728,7584022560),(729,105565331071033),(734,9187573052623585460403),(738,1121528812057993369),(743,1135026961455382560),(746,112434824153659314663161908),(747,8892123369431062618246),(754,139104395591853),(755,1094503917571219657),(757,1121531011081502901),(765,316949224232465717916732882976),(769,126451958292585),(773,936843840987472008),(779,139104395559032),(782,1085495065290580110),(784,136905573990571),(786,9150233644881339097135),(787,4243016880121228607514),(789,3539072),(790,9335174030110903435433),(791,68727262290027),(800,213856219643910),(802,216055242899462),(803,8929061902373466005673),(804,224851335921670),(805,224853617901608),(807,37783101309046965024325649),(809,3547451),(810,96768768655499),(811,3547409),(812,6125867125761287662362824324538382),(813,9335174031211085840553),(814,8486331036855090684078),(815,108203325485551235583762519),(816,3514653),(817,96768768458795),(818,869290946692645017),(819,8855491117552640426016),(820,3440768),(822,1558304301117038618),(824,32038452888361113923944458),(825,3350827),(826,4722659242686766383121),(827,119857236893723),(828,105556874756128),(829,4722830383870988599310),(830,828762948562706601),(831,3547439),(832,1121496924341788841),(833,3449175),(834,74962256293718162515812518),(835,3449143),(836,12886147105),(837,3547447),(839,1058442131310518414),(840,1932092074401251350),(841,16309174453),(842,1441220604597829680),(847,73450729886136376067539078),(848,3547457),(849,131957099831405),(850,62870636662092568835793031),(851,222656742391880),(853,11806997154655686754369),(854,224306009833544),(856,65289927187896921448718471),(857,129207784300717),(858,1085494517749383337),(859,3383631),(861,70372704010282),(862,66496823744058005826723980),(863,3514703),(864,186372858675272),(865,869297544769044625),(866,105559291002912),(867,75264155684704996470218931),(868,1062978716488294539),(869,3514711),(870,1121528812863299737),(872,3416411),(874,986391133134340230),(875,12080996520),(880,55616380669045303061651592),(883,9187523510829668024489),(885,3449191),(888,3383659),(889,3416427),(890,3481963),(891,1058470171944280203),(892,1139543212648112304),(893,576491542320398358),(895,68727060914224),(896,1139544310817661106),(897,71031291808897980798419078),(898,1099011914909311159),(899,139101107347489),(900,138546586214492),(901,3416435),(902,70729023424472431063023751),(905,1094498968963309715),(907,1697919188838572106),(908,98417969029258),(909,2842752),(910,576519582350270546),(912,1085494517279613073),(913,1044962122311319761),(914,9187519005030346064039),(915,70373106647072),(918,1085463728873414795),(919,3473536),(920,576509136654090262),(921,65289927079803932852248712),(923,1053962168162811986),(925,1085468127255675049),(927,9150670557278186627245),(929,4612231016111888195664),(932,97315168198688),(934,138555109040219),(935,1085495067773632657),(937,576529477887721504),(940,119311173255368),(942,224306345467980),(945,128104850071694),(946,8855301948225745158288),(948,6899915548466227757198),(950,6641620596288398672011),(951,58337164838542107946893451),(952,138553096110173),(953,1094498968694833299),(954,1020135437826175646525613670425),(956,1094498968694874259),(957,101716906614955),(970,68724845707293),(971,8966176092743498285194),(973,72846414644858892733243558),(976,616567288210318234035829538838),(978,9335137998015014060236),(980,86319984803898),(981,3408064),(994,9335169526511208628397),(996,1139543212648169641),(1005,119860794843279),(1008,4464621029224211546137),(1010,68727060914268),(1013,76171182131347190468714668),(1014,826975078812868447416239669265),(1016,14832836817),(1017,1117019161626460249),(1018,128650578813027),(1019,1117024659184681049),(1020,3449209),(1022,9298280541963685331113),(1023,119311441690777),(1024,8634098642579275219111),(1025,36574175471417936736157721),(1026,96768768712870),(1027,13872496542763753201752),(1028,3383424),(1029,576527280542253112),(1031,70374650413088),(1033,16107307089),(1035,576527279736946744),(1038,576522881690370096),(1039,71334740879533037279838348),(1041,828762948495417479),(1042,76473524293741835720483018),(1044,1080983767806247005),(1045,3506304),(1046,1040432131049119914),(1047,129204092354606),(1048,105561505267744),(1049,9187564045424129376432),(1050,124523824041323385426673696),(1051,1094477525801844870),(1053,1711436585998581813),(1055,1085497268139057325),(1056,574470071142725062103885766746),(1058,1085496714558021771),(1059,73448995856160250357997706),(1061,1121523864993988761),(1063,3121505),(1064,109411206029450),(1066,10537107520),(1067,3514721),(1068,1121528813870317752),(1069,871585959133831136442225188896),(1070,3481935),(1072,1572993),(1074,120407060603014),(1075,102814874558598),(1077,3416379),(1080,626472622208433566263493066932),(1081,963870386218524806),(1082,4722830383871055749134),(1083,792729753295634571),(1084,1040432131183337622),(1085,16643727447),(1087,3416445),(1088,1121530462063755417),(1089,9187573042176412975271),(1090,106114953126063),(1091,213310893555784),(1093,1139547611231617208),(1098,1094504467595583658),(1103,1139547611231748312),(1104,2031745),(1108,128105185681580),(1109,1040432130981970062),(1111,116560246309013),(1112,66196252509633430609363084),(1113,8892375605098747134086),(1115,9150670557827942449320),(1116,16644964481),(1118,132505715417264),(1119,3481969),(1120,15772237997),(1123,9298244509318241452204),(1124,1116998273120780461),(1125,1035929631336022183),(1126,98967926169768),(1130,1693419988129865753),(1131,138555109056627),(1132,455616342022563348727372857480),(1133,8633913992245169733770),(1135,1761370),(1138,129207784136843),(1142,1666466567536140338),(1143,109414243783225349371682914),(1144,1139544862318485724),(1146,11745468558),(1148,1414193508872806426),(1150,238048227246122),(1152,132506722107441),(1154,7416487435123968778406),(1155,1711436585461702748),(1159,8855301946026721869968),(1161,1116998273120706712),(1163,136903694680169),(1164,9187577558973267247304),(1166,106115020226720),(1167,1139544311555645621),(1168,1094477526070509718),(1169,1094477526070542490),(1170,1139543212648243404),(1176,1121530462063894697),(1177,136905573990569),(1178,118209782145162),(1179,1094498968359362743),(1180,563016481593032760),(1181,70374918914080),(1185,15906275496),(1186,1441220604597829664),(1188,940907276197679328177748418652),(1190,1121528813870252208),(1192,132502963167313),(1195,73448995856160252103032966),(1199,193521630543904),(1205,61057026490673648194666635),(1206,8966176068551893532811),(1207,119311374590104),(1210,3408000),(1212,68727597850716),(1214,576517383058546710),(1216,16443654365),(1217,69521204589670402100478086),(1219,100616656593031),(1222,12886081569),(1223,75264524642054433703206944),(1224,4612172457769041330201),(1225,1053944579802652841),(1227,56221766037669437796352171),(1233,623996742240588306150480822446),(1235,1540287703315832914),(1237,824256049930616982),(1238,1121523315976634537),(1239,106114214731921),(1240,1121529913046130869),(1241,16913219677),(1242,1121498023584923801),(1243,1121530463808970968),(1245,1139547611231781084),(1246,1139544312226996437),(1249,1121529911972389045),(1250,1040428282691272873),(1251,9298276039463033012434),(1252,1581243),(1253,1085496716571312273),(1254,70374918848544),(1255,1585335794150318160),(1257,1062978719844090060),(1258,1504264404861640778),(1259,98416425255046),(1263,68723839205408),(1268,133605831123122),(1272,1711436585998639196),(1273,76171477315273469722001586),(1276,576496490189815840),(1279,264944558653512676857186967592),(1284,70373106712608),(1286,968374537145409671),(1287,792729753094414482),(1288,1932092624492707862),(1291,12953387165),(1293,37783101318056363772248104),(1296,1657393389933256808),(1302,12081045672),(1303,7584055384),(1304,139103053611165),(1306,132503232192657),(1308,1085494518957662409),(1310,1121523315976626377),(1311,128105386942614),(1312,132506990485680),(1313,1085495067505336465),(1314,1094504467595583690),(1316,1360178899841269774),(1318,1139539913509134509),(1319,183624683593798),(1320,15090940898555117887506),(1321,846853145309220565352855535686),(1323,1085496717980950733),(1327,66526628028441),(1330,127008761258150),(1333,118207768879242),(1334,63475173277808086433841299),(1338,623997044324487282614945054891),(1340,129207784284330),(1341,297140974715081595626671513649),(1342,1094477526137757862),(1345,826975986097646090927729082438),(1346,1139544862318362829),(1347,73146875099735434166681735),(1350,1414189110826254383),(1351,136903762043084),(1352,562985691509047338),(1354,136903761952921),(1355,1121502421899804825),(1357,136901614207129),(1358,1139541013624946888),(1359,1121523865061171353),(1360,1139547610493149365),(1364,1121529912375042229),(1365,9298276039463032750258),(1367,136901614297260),(1374,16979919005),(1379,9335174031210750632136),(1382,1121529911972421813),(1388,9335169526511544508630),(1389,85771571306524),(1390,139101174333608),(1391,16980123816),(1395,1121529913046376658),(1396,1099011913835520147),(1402,1121523315305160857),(1403,1085497268139008167),(1407,1139543212648169648),(1409,76473745654662473696542925),(1414,8744810635517526139046),(1415,68613440138143526198296711),(1416,1179729),(1418,76473598089726430331855014),(1420,102816485294234),(1423,8670956099179688108171),(1425,1094503917571219669),(1426,475424591429361582716973351048),(1427,1085463729074946190),(1428,72846414752945283790135462),(1429,1085463728604979342),(1430,1044962122311000233),(1431,1630361895557619754),(1432,1058470171877130378),(1433,508955141370806286),(1436,183626025746446),(1437,8966176092743431536844),(1438,1121529913046163637),(1440,12953542824),(1441,132506990543021),(1443,9150670557827942441133),(1444,114912589840528),(1445,1135012671227568284),(1446,8966135548799832473746),(1447,1040432681274695830),(1450,11806492703663765823505),(1452,11437499272096421175334),(1454,127008760782983),(1457,1414162722278776874),(1459,9335174031210683580598),(1460,139100771745960),(1461,9664061455),(1462,119857237680263),(1463,1504258906229702670),(1464,74962293209700666021634215),(1465,1080992010922033184),(1466,12886179873),(1467,1135039063265132714),(1468,15435751495),(1470,824256600088977543),(1472,102816283992218),(1474,1040455773099180166),(1475,1035945574924869696),(1476,1094503917638443174),(1477,101716571013289),(1478,139104597278893),(1480,9335169526511208620205),(1482,1139539913509036205),(1483,1121528814205984944),(1486,833266548525547670),(1488,1139543212648366256),(1489,1504261105521393734),(1495,1058470170803527855),(1496,1121502421899878560),(1498,623994626140594960057253593254),(1499,10470006877),(1500,792729753027223687),(1501,6899893028269067485329),(1502,788210208870621318),(1503,96217066512527),(1504,96768768532615),(1506,130304208887976),(1507,1040432681274704047),(1508,828762948562706598),(1510,132503232192687),(1511,1085496717980590253),(1512,14295900304),(1513,35737886392352),(1514,75264635363083714307678358),(1519,977399328988913830),(1520,139104395567249),(1521,139104932790453),(1523,120409946644614),(1524,9150666051479267508390),(1525,111233498888057286883606542),(1527,8707921672960638042284),(1528,1121530463808970936),(1529,824254950284607626),(1531,9298240006267967209642),(1532,981870491076845706),(1533,1058442681200779430),(1535,968375087236792473),(1536,8892389116999019921579),(1537,76171477315281164759933111),(1539,113643749955257346237980728),(1540,16309346410),(1541,6789226074074460078218),(1542,1049431081818857606),(1543,8670811983992216232071),(1547,8634121186418619629703),(1548,842270998598623371),(1551,9298240006267967250602),(1552,1040432681274720431),(1553,8523413693229625057414),(1557,8080516174183870578843),(1559,15503081578),(1561,11437499272096421175318),(1563,824254950418882710),(1564,139104932995265),(1565,1139547611231748280),(1567,96768767647783),(1570,66526359715872),(1571,70729023428980979902242951),(1572,85768014356507),(1573,9335137971074227364009),(1574,28455182449),(1575,797233352721899662),(1582,1067480117562171565),(1583,222659493994568),(1586,98967926202513),(1588,224308761436232),(1590,6863017558368784269427),(1591,15053088161831360036940),(1596,1040455773099180175),(1597,183632065863750),(1599,1085496717511073962),(1602,106114953052317),(1604,106114617417881),(1605,579425760714622238660811366566),(1606,4612104892778641981480),(1608,1121529912375025817),(1611,1121523864255791257),(1612,1116992771736477728),(1613,576523978181894170),(1615,8744810635517526138919),(1616,576510785451458589),(1618,8966176092743229816966),(1621,1062978718233125037),(1623,1612380482799722566),(1625,62126769430560),(1626,576519582752784426),(1627,12282405030),(1628,1085497264984948905),(1634,136905372786861),(1635,1135026962529230864),(1640,1121528812326486185),(1641,134702188167317),(1642,102816418168989),(1645,138542827569184),(1646,1121528812594897041),(1652,842269349196734606),(1654,792729753094332555),(1655,824254950418817166),(1656,824254950418858126),(1658,1139547609419391129),(1659,9335174031209408135340),(1660,16980074664),(1662,6899906536868456636566),(1666,131949985988640),(1668,139104932995217),(1669,101162116915287),(1671,134702188298408),(1672,9335174019114981859481),(1674,136352328237088),(1675,1085481872895901865),(1677,1062978719373934731),(1681,9335137998011658223760),(1683,119859250946183),(1688,1094492919233421465),(1689,65288783476248604570755222),(1690,297140974715045566830726447156),(1692,127008761127081),(1695,12550733981),(1696,100615582834826),(1699,13872496536164938293303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1474303845f0579 0x144430943758a2e 0x10ac28a437d88a6 0xadc159837d0767) (w 0xaf21bac5bf06ea 0x5d469c818b028a 0xf141ba85f1059a 0x5160f885bf01e6)) (q (w 0x2cca166c8b908dd 0x52c35d87b1015e 0x7040388081014e 0x22543b1839d0792) (w 0x6dc5f783c3148a 0x2c5429988b9037a 0x14cc0de8109059a 0x176c2e5826502ea))) (q (q (w 0x2be28e83610a2e 0x5bc5f480a90909 0x29941af85db015e 0x5d419582fa8153) (w 0x147422980a90376 0x141e284d90a2e 0x2d3405d80b5000e 0x176c0798039028a)) (q (w 0x23d2054c1f10b7e 0x5d40cb84850402 0x2bc2998af6815f 0x2be51c835f0b02) (w 0x7941b087970599 0x6c40c38515001e 0xcac10b420182de 0x5d40cb8b950662)))) (q (q (q (w 0x176c05480af0402 0x16fc2e583c509b2 0x5145a68007000a 0xbe2054c03903e2) (w 0x5742b540af804e 0x2bc54f82170392 0x2be0cb801509b2 0x20fa100c1d50f2d)) (q (w 0xdf410080af0b0a 0x114c26c81970a22 0x24c0a480ce815f 0x204033808f07ae) (w 0xed400a83ff11b6 0x13642c8406789b2 0x65e0a580ee8127 0x24c03481490652))) (q (q (w 0x5426c80670efa 0x145c29786070096 0xd7c1d98453015e 0x271c0228a3d02ea) (w 0x2fc05a80bb0152 0x5145a68005000e 0xe407981f10b7e 0x80c4e94039878a)) (q (w 0x1160b7854306b2 0x12e0a58bb10d11 0x1b7c35b88bf17d5 0x19e3c6895f0db2) (w 0x8144e940698096 0x1c45b580a100ca 0x24c4d980688127 0x5d40de81b7069a))))) (q (q (q (q (w 0x3c3be80450fd6 0x11628f803909b2 0x1364033c9b300cd 0x24e0ea83ca80d3) (w 0x2a602580a182ea 0xb44054841f183d 0x71c60f406980d2 0x334c3b980d2815f)) (q (w 0x42c0a5806681e7 0x136401c806914d6 0x6f43b1865500e2 0x11405780a10362) (w 0xe428f86050c0e 0x1dec60f4045882e 0x184c231840880cf 0x22141228067131a))) (q (q (w 0x1a62018c1f119a 0x212c23180a91a09 0xcd2054c4030c26 0x2840b780a905e6) (w 0xe426c825100d2 0x1e344d9850280d3 0xbcc02584d90f06 0x265a033c2c100ce)) (q (w 0x184c22785c9061a 0x3c0b78bf700ce 0x29e2033c0690efa 0x11403381750dae) (w 0x94438c8b30808b 0x2aac2f8826702ca 0x1161e284d9008a 0x268c0ec843102e9)))) (q (q (q (w 0x9fc3828b310012 0x84c19a406782ca 0x1143bc806700d3 0x7d426c83c50072) (w 0x1acc19a406796ee 0x19c26c82510153 0x2a2022c0450426 0x10c42f840678426)) (q (w 0x2be3bc87050012 0xa422d87190b91 0x184c01b88cb0106 0xd7c547803106e2) (w 0x2cc40f280af0072 0x15e40ba853b078a 0x136402282ed13a6 0x106414185c8815f))) (q (q (w 0xa433f8a48828b 0x3e40418b6b0dca 0x113c22d803707e6 0x271c113803106e2) (w 0x51400480af06be 0xf1459881e50382 0xbb44e9857902ea 0x1143be800f09b2)) (q (w 0x17c428383348063 0x274c2bc817504ce 0x78c1e2804505da 0x78c03484d90062) (w 0xbb44e985790062 0xcd2057c04509b2 0x15e4472821312da 0x11426c82ed13a6)))))) (q (q (q (q (q (w 0x136414540f98062 0x724067416585a2 0x141c2de816b0622 0x113c22c803702ca) (w 0x1c06888e5002a 0x5d41e2835f001e 0x136417689d30af2 0xc407c80af008a)) (q (w 0x11840d988b2815f 0x2bc4e38a8f0c26 0xd7c29e80f901da 0x3c0188003000e) (w 0x15e40ba8039078a 0x136402282ed13a6 0x17c428380a88063 0xc407a83c504ce))) (q (q (w 0xbb44e9857902ea 0x19a054c4d9008a 0x5d401880a901ea 0x136417689d30af2) (w 0x6ac5ef4031808a 0x1163fe82e7084a 0x231a033c1ab1355 0x271c22d8067147e)) (q (w 0x3ba022c16f008a 0x116c3be89c70096 0x29f415e82e301ce 0x1140b7821309b2) (w 0x3ba054c3c50062 0x300c171877d0d12 0x5bc10982e505ce 0x24dc22d869e815f)))) (q (q (q (w 0xe40c4818300d2 0x9ac49b406982de 0x184c0db80a881db 0x116c2e489c7056a) (w 0x2a603483c508aa 0x2a403380af0579 0xf1426c804500d2 0xec07740458062)) (q (w 0x722034c0090077 0x1a469380a9832e 0x84c26c8031002a 0x1a63bc83c501a2) (w 0x1df432a8851043d 0xba410b846100d2 0x16fc4e381750c12 0x1de401883c509b2))) (q (q (w 0xaf407680450426 0x1fc036821a80d3 0x195410f80090266 0x1b6109801509b2) (w 0x83c0318197014d 0x1df426c80290106 0x84c01d40838426 0x1df404180090436)) (q (w 0xe44068817500da 0x2464174839906b2 0xf1400a84d90c1a 0x1143bc80310072) (w 0x117422c844f057a 0xee15f80ed00d2 0x5c1fe839b103d 0x2403f81e903ee))))) (q (q (q (q (w 0x87c10c8b0d076a 0xc042a0800f0caa 0x1a422784590076 0xe41e2801509b2) (w 0x1143bc82130062 0x3a01dc2bd01da 0x1a618088b7161a 0x540b581c90415)) (q (w 0x76c3c0406d8426 0x1df466e847f07c2 0xec0ba8069100a 0xc401c83c509b2) (w 0xaf407680450426 0x1a602681328077 0x20e4c688130319 0x28b401d40a7847e))) (q (q (w 0xf43be403b808a 0x1740fd81f50432 0x1140ba821309b2 0x172415a85bf0b96) (w 0x39c1e2845b138e 0x74c110403b8076 0x116c2e4403d91b6 0x16ec4c1405d856e)) (q (w 0xfc4244884b0732 0xf142f882e903ce 0x3c0c7805d0072 0x255c67640af8076) (w 0x41c08481690132 0x16fc00482b3089e 0x3c0c780af0b82 0x84c1e280d3019e)))) (q (q (q (w 0xec02e80450ef2 0x1f2c3a187ce815f 0x20a07ac4b301db 0x88c0ba823f164e) (w 0x17e430d4083843a 0x1a84407834501f3 0x25d431583ed10fe 0x5d43a287b91082)) (q (w 0x3e2099c30f0fa6 0x1a8440783450ace 0x18ac1f68b4710fe 0x1d143dc854112ea) (w 0xc3c09987d302ea 0x1f44c687930f16 0x100444089570106 0x17042df80090566))) (q (q (w 0x85426c80310072 0x63c02282130ef2 0x1182041c03b001e 0x122442585bb0716) (w 0x20c2f882e907e2 0xe41e2800f031e 0x23d2041c03b00ba 0x23d207cc1c900d2)) (q (w 0x63c07c816b177a 0x337405440f98426 0x1df40cd8d2700da 0x5426c817501f2) (w 0x11410980310072 0x20c06880af0076 0x3ba036c779078a 0x1df40fd8203116e))))))) (q (q (q (q (q (q (w 0x1a240ba821301f2 0x2bc04180d100da 0xc401c83c5002a 0x114109877909b2) (w 0x30640cd406d8076 0x5d466a812d16da 0x174036827f05b2 0x13643bc80450076)) (q (w 0x204c2e7403b8072 0x67400f88f4808b 0x5bc01d80390332 0x1b626c85ce80bb) (w 0x1c45b5803d0ef9 0x1a605f8068807b 0x8b2041c0510769 0x136410b8cdd007a))) (q (q (w 0x99c2f8805d0062 0x201201ec3c50076 0x33c054c00f047a 0xca401ec05d007a) (w 0x140038080815f 0x4ce11f880481f3 0x2184120881300d9 0x2bc02e8133131a)) (q (w 0xf843cd881282cb 0x4cc4c6816500da 0x2bc430805d0062 0x34405a877280bb) (w 0x80c1fc806c81a3 0x2bc430898d03f6 0x1e341f5806c8267 0xe4404f81658296)))) (q (q (q (w 0x113c22883930a86 0x349c05f8069169a 0x21840b784d90072 0x337402e800f015e) (w 0xec1e282670be2 0x1a601e813300c6 0x337403481650391 0x17400780d10266)) (q (w 0x17c401e80af10c2 0xec1e2801504ce 0x1f5202ec0c3007b 0x1c6c0ad406987de) (w 0xf2a04fc7871366 0x17400781d103f6 0xec01c816f007a 0x42c0a088ae807b))) (q (q (w 0x5d40d981b50212 0x2aac4e3844f08b6 0x1d9202ec03d078a 0x22a4244884b153e) (w 0x3ca02ec03d00ba 0x24cc35881090282 0xf1424481751536 0x1a459c40af81ca)) (q (w 0x3b43e940698fd2 0x1a43c583db0746 0x2bc41586bf1026 0x19540388081002e) (w 0xe4201805d043e 0x3c01e84d90062 0x2c40a987ec80bb 0x27c39c83a30e3a))))) (q (q (q (q (w 0x1e1c3c489b30b9e 0x18c43c5882b0d7e 0x91c66881a0815f 0xfb40ba8cc70e8a) (w 0x1e4c31880af07c2 0xc3455540bf8f16 0x5d412382190ffa 0x3c01e803100ba)) (q (w 0x30e1228bba80bb 0xf402e8175001e 0xdb4000405d828a 0x1cdc09a80b107be) (w 0x33c04f83a3039a 0x19ec3c3878b1366 0x1364318882b0d7e 0x1cdc09a811a8003))) (q (q (w 0x33c04f807b00f2 0x18c400084d91366 0x100c28382268003 0x43c4407990c2) (w 0x1df43bf80018f26 0x5d40a283030186 0xc401d803d00ba 0x100c022407b8072)) (q (w 0x1dfc000877d017e 0xe41e2807b05a2 0xf401d84d90062 0x1fda000c05d0606) (w 0x118c4af89af1106 0x273449d88571026 0x6c446384031056 0xc5c3b881ad0356)))) (q (q (q (w 0x1761648356808b 0x28842918a0901ea 0x1e743dc85b107d6 0x12cc25c84bd0f96) (w 0x17203dc8090dfa 0x12bc50483650596 0x16c41f583e31746 0x1f7c3ea87a70f86)) (q (w 0x215c35f813900f6 0x20ac42b895f1056 0x231c20180450f1a 0x1160ba81b10356) (w 0x5d40d881ab118d 0x2eec361838c80bb 0xd2c0d581ad015e 0x52c18181750f26))) (q (q (w 0x514000804500ba 0xc401c84d90882 0x12a000c03d0076 0x6c40d581ad1096) (w 0x1ac45de404582ea 0xbdc244821f0e66 0x26345ba800f0066 0x12e0a58bb10096)) (q (w 0xb4434481a9010d 0x12c0db81b31096 0x18bc09c4045808a 0x1e4c415885712be) (w 0x13640ba80450f1a 0x2dac32c40458806 0x91c12c867f0efa 0x1e43fe862b0446)))))) (q (q (q (q (q (w 0x172c2f8804502ea 0xec01e800104ce 0x601c83c50062 0x2e8c1ed80110c81) (w 0x202c1c284dd110e 0x185c19685b30bfe 0x1afc62481170232 0x12bc33487f91056)) (q (w 0x12843c083a30962 0xe8c4ba871d0da2 0x1d3c07c40119142 0xc6123821d085a) (w 0x1d543cc88d50f65 0xc4007877d151a 0x25d4334886b0ff2 0x99400381e91142))) (q (q (w 0x4420085c9169a 0x5d426c87870f16 0x413385db078a 0x7ec3e240118072) (w 0xe413385db0022 0x26ec45b40118002 0x540b7858303f6 0x1e42018c0010072)) (q (w 0x3c1b382d105be 0x189201dc5a307c2 0xb441f0872705be 0x116429e80370b4a) (w 0x16fc1af8175089e 0x26c00782150c46 0xb8c01d85810efa 0xde00083c50062)))) (q (q (q (w 0xee1af83671a2d 0x26a01ec0370021 0x39c3be82d10e4e 0x854033824704b2) (w 0xc401e81750446 0x24c40ba40118022 0xc400885db080a 0x4600083c5002a)) (q (w 0x9740ba8067006d 0x99c227845b0062 0x5400885cb0b7e 0x32ca008c001078a) (w 0x1aac3f340318d12 0x26c31586a10062 0x1e0a018c213042a 0x91411182d10e4e))) (q (q (w 0x854018877d05c6 0x30da018c16f0426 0xc201bc00f01ce 0x115a018c0370022) (w 0xc423c803d889e 0x250c4dd40318002 0x13641988216808b 0x8ec2fd404b8426)) (q (w 0xc4025817480bb 0x1e32018c0110002 0x16cc33487f9180e 0x1e42025c7890f22) (w 0x301c3c8407b8b66 0x1ec3c6809f8f12 0xe433487f90b96 0xc413385db1172))))) (q (q (q (q (w 0x27a057c0110002 0x22e43c686690ff2 0xd440a58666813f 0x180c2cb40b18446) (w 0x1bf41f5832d0162 0x1e3416088b91012 0x13642e585db013e 0x176c01c80af0f22)) (q (w 0x4008803104ce 0x70412787868023 0x99c45c86230abe 0x1e0426c80010022) (w 0xe40258001065a 0xc645c82670b96 0x16c204fc2ed0f49 0x200a057c7d90fe6))) (q (q (w 0x1e0c3a880b185ae 0x1a24057878d0696 0x5d401b87910426 0x136404f89d30afa) (w 0x16ec1d28cf0815f 0xdc50680eb0926 0x7d41d681750012 0x15ec314855d01ee)) (q (w 0x1de40578359078e 0xe41e280150062 0x13640008011013e 0x2d9c01e80448063) (w 0x54008803108f2 0x113c49940118002 0x542ed8479008a 0xcc0b440318002)))) (q (q (q (w 0x3c5c58109020e 0xc8c18680d3019e 0x41e285c10632 0xf622d8011028a) (w 0x4b40268c4f141d 0x1fc0b440458622 0x6140178029020a 0x3cc02281dd0012)) (q (w 0x440a283c509b2 0xf42dd845908b6 0x440008323001e 0xa600880010632) (w 0x1f043ab87e10f7d 0xc8c067403d8f76 0x440008029008b 0xbf45c5800e8053))) (q (q (w 0x4026c319061a 0xa449b85c90062 0x5a4059409f8022 0xc8c18c8245036a) (w 0x42057c00f0caa 0x5a205fc5c9106e 0xc6410e80b300fa 0x2bc0d581af0646)) (q (w 0x3c07280bf03ba 0x440148001078a 0x11400040af813e 0x2be00880af008b) (w 0xde2022c0450021 0xc8c07983890036 0x2bc2308045001e 0xf1401485bf013e)))))))) (q (q (q (q (q (q (q (w 0x6e00880010072 0x8740d7807d1649 0x91459240298432 0x61405f4039836a) (w 0x115401c82190052 0xf1419180f30632 0x24dc2df804d061a 0xc400d844f0b92)) (q (w 0x33c00780010022 0x2da400880010646 0x9f2000c0010022 0x242b6801190c2) (w 0x3c47a8219003e 0x2d2c1868283019e 0x2dd467c84d90ee2 0x6e0ba8315063e))) (q (q (w 0x168c2d0859d0699 0x2d2c18684fb0036 0xc5418f8cf90406 0xd3200dc00102ea) (w 0x2d2c00d84f90142 0x9fc67c8315063e 0x33a00dc00102ea 0x17c400fc4610912)) (q (w 0xd641ae85c306f2 0x241d88bf90832 0xc7c4608b6d00aa 0x2e0419084d909f2) (w 0xa600081750036 0x106410c8513003d 0x30640048bf903f6 0xa427d834d03a2)))) (q (q (q (w 0x6c5c084d916da 0x5d418f800102ea 0x3c03f8ce8803f 0xc540918689131a) (w 0x10d42f840319702 0x144c2e184610073 0x4b45fc82190832 0x74460c831f03f6)) (q (w 0x2e04190800109b2 0x114007828a808b 0xc8426c8031003e 0xa427d81750036) (w 0xbd4392401b8002 0x27ca00fc4890152 0x1e4a014c44f0906 0x7c11387870b1a))) (q (q (w 0x6c0ba84d9019e 0x1da00fc00109f6 0x1bc42b88b2f0382 0xfb427586d90d6e) (w 0x26cc16287390746 0x7a018c7871812 0x28200fc1750652 0x8f400f804589f2)) (q (w 0x7e109800102ea 0x5d400f800f004d 0x26ea00fc1750656 0x168433340278406) (w 0x80c5ba82190a1e 0x7c27d833103ea 0x5d400d84d9001e 0x1360ba81fb0002))))) (q (q (q (q (w 0x29a02ac34b0319 0x187a03bc2230482 0x1c7c35f80691366 0x27e43088091056) (w 0x20ac35f86a300d1 0x1c428785a1013e 0x7d410188f50432 0x136427d804d00ee)) (q (w 0x7c430800102ea 0xd2c2e7404d801e 0x1340fd804480d3 0x1360008175001e) (w 0x13ea04fc07702e9 0x28602280318062 0x27e16884f1013e 0x29e16884f10061))) (q (q (w 0x2a63bf88750f11 0x2a427c81fb014d 0x136404f877d16d6 0x134430800102ea) (w 0x1364018409f803e 0x134168800109e2 0x173a018c09f0446 0xc42bc85a307c2)) (q (w 0x7c430817507aa 0x88c02682d109b2 0x2843be4031813e 0xb4404f82230062) (w 0x13400084f109b2 0x1d4416489908063 0x1dfc3c989b30f06 0x13400f8567013f)))) (q (q (q (w 0x7d42ce40a189b2 0x8fc27d85a10b46 0x1e4c351809e814f 0x13400f80a1014e) (w 0xc40ba823f008a 0x173a022c4d90002 0x159c3c68a350816 0x1e0c3a8809f02b2)) (q (w 0x1143be877f1366 0x1a2443084d90062 0x1e42018c01f009a 0x4ec344878309ce) (w 0x1340188027008b 0xc600f8175002a 0x1e1c3c080ab1811 0x27e19880ce809b))) (q (q (w 0x273411185670815 0x26cc3c189df0b4e 0x1a24050c8610f26 0x1e4204fc4d9013e) (w 0xd4c52f878d131e 0x26cc3c187511812 0x29e34487870f26 0x16e431480771009)) (q (w 0x136462e819110f2 0x1de073800f002a 0x17c4014835b1305 0x106414085c307e2) (w 0xc404f807701ce 0xa60008175003e 0x1ce2054c23f0ae5 0x1e0c055c78d0476)))))) (q (q (q (q (q (w 0x2634409818d015f 0x3c03b84fb03fe 0x5d400f8031013e 0x862059c4d90002) (w 0x2cc11f80a917e6 0x1dc27d81d50502 0x5d400f809f001e 0x2ca05fc0010062)) (q (w 0x283401480090152 0x1dc27d800f017e 0x5d400f8031013e 0x3f430540298002) (w 0x2404080c501fe 0x7ec47a86c90fb6 0x16dc09782bb141a 0x2304198857d0b72))) (q (q (w 0x1dc27d8029171a 0xc404f800f01ce 0x13640ba801b003e 0xafa00dc001002a) (w 0x60c6778935108e 0x9145dc401f8036 0xc648283788053 0xc423083970925)) (q (w 0x312c025403185fa 0x218401880330dc2 0x18a42e582450052 0xc407080448063) (w 0x26ec31483330bc2 0x5410c81df0aae 0x106400f84f902de 0x15cc00080290012)))) (q (q (q (w 0x1b82018c01b048a 0x14840b6404b81c2 0x1e243c8878d0cd2 0x5dc430877f0f06) (w 0x6c40d68c3b1742 0x7c00084f90062 0xc600d82450ae6 0x168c2d285570859)) (q (w 0x27e3ff873280ef 0x2ce0a586890066 0x2dd205fc481069d 0x1dc1f085cf0166) (w 0xa400488611396 0x2ce26c82450ae6 0x1a2423180330e65 0x173c272814b16ea))) (q (q (w 0x202436c80b30696 0xa400480311366 0x13641228573003e 0x427c88610036) (w 0x1e442908528803f 0x2a72018c78300f6 0x176c4dd80bf1262 0x8ec2e780310167)) (q (w 0x1e2439c834b0f1a 0x6c00a84d90f06 0x263400084f910c2 0x6c00a80b28187) (w 0x30e00f80c28167 0x1a0415c81b701b9 0x3160c1816f155e 0x1d2c3a380b10e69))))) (q (q (q (q (w 0x1e4402e84ba81a3 0x2184068823b0f12 0x1764c6800109f2 0x1743f387f71889) (w 0x3143c18813131a 0x400d80c3006e 0x155c65c405d803e 0x91c0c1873b1792)) (q (w 0x118441289b28187 0x136440789cd08c6 0x844c68861002a 0x87c2ad80811782) (w 0x173a062c2190caa 0x3140d880d19742 0x91c4c6886109b2 0x7c000801b00ba))) (q (q (w 0x91c061807707c2 0x427c801b00ba 0x218426c80d0803f 0x1b202ec00f0d12) (w 0x1b6007868910c2 0x1d2c3a3817b02d9 0xd1433a869b0e7a 0x348c0e088610f06)) (q (w 0x1f22061c13b0d12 0x23c42f080c306ce 0x5402e851f00da 0x3c00084f90036) (w 0x23c202ec01f0efa 0x29f415c83350b72 0x30e0b781b10376 0x248c433818907d1)))) (q (q (q (w 0x168419e83350aae 0x400a80c31742 0x17602e801b02de 0x19742dc88f10319) (w 0x88c007868909f2 0x21842e740c38366 0x5ec0af40c58d12 0x30c3bf87830f12)) (q (w 0x174111825916d6 0x218400d801509b2 0x1df4007800109f2 0x7c036405d803e) (w 0x167a02ec05d0166 0xa2a036c5a3036e 0x3c34484d90a76 0x1741f087c9003e))) (q (q (w 0x1a2414540c38036 0x344547861281a3 0x15dc06185a50366 0x1741f087c900da) (w 0x7c007801b09b2 0x13641a580c480bb 0x1e34117803080db 0x4ec01e87890696)) (q (w 0x427c806d0166 0x7c00786890efa 0x2c43c8403180ba 0x1e241a5878d0ea2) (w 0x1a2400084f90166 0xc404d805d001e 0x63201ec01f0efa 0x13641a5878d045e))))))) (q (q (q (q (q (q (w 0x174018803d0136 0x7c007877d0d12 0x1a5c378804c803f 0xb0404d8861068a) (w 0x248415e82e30efa 0x5bc27884d900ce 0x400f84fb0316 0xc600d80370d12)) (q (w 0x18a42b385190f19 0x1df42dc809b01de 0x6dc0dd86550572 0x117c49a851b0a66) (w 0xdc0c586890062 0x13ec00d801509b2 0x32d2018c001003e 0x30243c083a30396))) (q (q (w 0x2184278803d8f0e 0x136400f800109f6 0xe7c2298612809b 0x264c022805d8a6e) (w 0x13ec00d804d0efa 0x1360188001003e 0xcc32a804b0011 0x2dd4033c2450772)) (q (w 0x61c02e8d15131a 0x6c026800f1326 0xc4000801f09f6 0x2dd40338688809b) (w 0x20a2033c187131a 0x118423183730b62 0x6fc20c804b0a1a 0x13641dc80330012)))) (q (q (q (w 0x61c32a8a6b00ce 0x400f84fb0036 0x26e0b488d880db 0x2c64098861101d) (w 0x118c35881410211 0x3e4017809b0162 0x87c535806d0102 0x13ec03381870caa)) (q (w 0xbe000801b003e 0x42c084814102d1 0x91428d845f08a6 0x61c01781b7036a) (w 0x400f84fb0036 0x33c191828a805f 0x13ec033804d09b2 0xbc000801b003e))) (q (q (w 0x1e1c2d58c08805f 0x2e2c036c1c100cf 0x218427884d9005e 0x400f84fb0036) (w 0x17417b80ce805f 0xbc00d801f09f6 0xd4c3d4409b8002 0xd143dc87bd0f7e)) (q (w 0x1941eb83e108ee 0xc0c43080150136 0xdbc1af82c106c2 0x1c417b8689017e) (w 0x227c2c384d90106 0x2041cf845302de 0x1743b481b30caa 0xbc29b8c17009a))))) (q (q (q (q (w 0x7c27d801b030e 0xc8c077402f8002 0x7c26c8689019e 0xbc007877d009a) (w 0x101429f88bc805f 0x11405f865b0c5a 0xbc104800f002a 0x427d80310036)) (q (w 0x3c26c80a7003e 0x427d802f0412 0xf200fc01b003e 0x8243be83191142) (w 0x13c426c84fb0672 0x400d850704ae 0x1c7c4a4402f803e 0x52c1a888090376))) (q (q (w 0xcb414587931366 0x95c26c88a1019e 0xc600f801b0a0e 0x118c01ec8a1101d) (w 0x29ac040802108c2 0x2e8436485b70ec6 0x141c00a857511e2 0xf8464489af038a)) (q (w 0x13e4109800f00ee 0x95c0188001005e 0x173a010c01f0036 0x7141f0802100f2) (w 0x3c4d78c8900ee 0x95c01784f90062 0x84c00d800109b2 0x5bc1184021803e)))) (q (q (q (w 0x7c00d800f1912 0x13ec4008c8a805f 0x1654184403182de 0x1bac32983370a16) (w 0x5dc334862b139a 0x11841af8361120a 0xf5c2db85e10ffe 0x156c535806b0c52)) (q (w 0x13640e081e10aae 0x7140b784f1002a 0x26bc40983fd1912 0x13e405980211172) (w 0xbc401783190062 0x400d800f0486 0x116c1c44045803e 0x34c3ff85c30736))) (q (q (w 0x1c042bd862306be 0x3e404082850d92 0x8740d881af030a 0xc6401880450432) (w 0x90c64483fd005e 0x400789af05e2 0x8400f82130036 0x7c19680ce8003)) (q (w 0x11f43c8402f8002 0x26cc16881c3145e 0x1e3406787510b9e 0x401084d90696) (w 0x6c0178079003e 0xa441088be28003 0x2b7c3f7401b8002 0x7c00d82c4803f)))))) (q (q (q (q (q (w 0x40b886310c6e 0x419387928037 0x8614f8000803f 0xc94189858d11bd) (w 0x6e00f801b0002 0x170c14b829d09ed 0xbe0008291003f 0x136401785e300a9)) (q (w 0x88c00d8b750002 0x7a022c00f049a 0x42200fc2790042 0x2010c44f08b6) (w 0xa74010404d8d26 0x414b8001009a 0x432022c0450132 0x42a02ac10308aa))) (q (q (w 0xa4c2e1844f08b6 0x15600080550542 0xfb456d811d0e81 0xba02ec861139a) (w 0x1ae00d804502d2 0x1ac2f1877100b9 0x88c5ba800109b2 0x2022c01b008a)) (q (w 0x175c008401f803e 0x118c0838bc10023 0x40b882a10d8a 0x1dc4022800f16ea) (w 0x6c0b4805509b2 0x40b8801080bb 0x5c10f40118036 0x53c333406b8032)))) (q (q (q (w 0x17403583d10bae 0x40b884d900aa 0x7c022800f16ea 0x4200fc01b02d2) (w 0x113c22d810500d6 0xa6c14782990b86 0x426c8771003e 0x5a4022800f16ea)) (q (w 0x178c01740118036 0x6c00081690022 0x78454286668023 0xb410e835f0012) (w 0x1064010808f006a 0xa5c14e844f08b6 0xa4438085c3063a 0x2dd4000801509b2))) (q (q (w 0x44022800f0036 0x1f4036821c802b 0x218427d83b90012 0x155c45b8068803f) (w 0x40b8814f0796 0x3c00d8b7510c2 0xbe26c8015008a 0x156000841915d1)) (q (w 0x6c26c802f003d 0x1540088045001e 0x704033819c803f 0x8410e821f005a) (w 0xa3c227845b011e 0x7c2e085bf0526 0x6c430800102e2 0x13640088045001e))))) (q (q (q (q (w 0x242b98736803f 0xa3c2008021005a 0x13c42e085bf0526 0x6c4308001003e) (w 0x1dc40088045001e 0x4602a84d9002a 0x400882ef1101 0x460678001053e)) (q (w 0x6c008832f0141 0x13da00ac4d90002 0x1a24065804d052e 0x6c00880150296) (w 0x116c08a40118002 0x56000801104ee 0x170c4e185e301a1 0x84c13b8d31002a))) (q (q (w 0x626c80010022 0x1592008c3250389 0x302a00ac55d178a 0x5200dc2db04ea) (w 0x263200fc4f9135a 0x3342010c14b0cca 0x177c2cd402f848e 0x13628f8cae808b)) (q (w 0x1561ec83bb1505 0x178c14887590b85 0x7b4338405d82ea 0x19e18383050086) (w 0x1a63a882d70f21 0x19f2035c381018d 0x84168406d848e 0xc345c581028043)))) (q (q (q (w 0x1c1a03bc0bb016a 0x31bc40b40798632 0xd0c25e84df046a 0x174443f8697120e) (w 0x18bc3d588090ba6 0x1e343c188610f16 0x20c41782188107 0x6b40dd8791176a)) (q (w 0x5bc10382c105ee 0x7ba04cc7930606 0x1fc5dd812300ee 0x319433280330ade) (w 0x1ec04140778296 0x1e241cf86b50f22 0x1e14231808d12fa 0x43406a8d4107ca))) (q (q (w 0x1e4c04c86e10096 0x47c00388610066 0x52c3328b750192 0x1e4403d830a8107) (w 0x1bc54a87890f1a 0x1d8c23183cf030e 0x33bc052809d043e 0x2eec0648083021a)) (q (w 0x26403b8b750066 0x319403c814b0cca 0x1de3328b4080df 0x1be1f9817100dd) (w 0x52c1f9807716e9 0x1fc016835480ef 0x1bc69f8076805b 0x1de384879080df))))))))) (q (q (q (q (q (q (q (q (w 0x1e619f88611411 0x1ad2041c4710ee9 0xba40ca408d84ae 0x26e61b8cfc8133) (w 0x2865cb83cd1299 0x203a053c2eb1115 0xf2c00740b188d6 0x29e01380a68167)) (q (w 0xd7a05ac1bd1819 0x130a05fcb230bce 0x55c40740c38966 0x1454340c587da) (w 0x31e0b8890e800b 0x33e5ae81930301 0x1e32002c0e30009 0xf72068c793071e))) (q (q (w 0x18c43a940dd80e2 0x16b438885d481cf 0x2d8c2a78a91046a 0x194c62686f50ad2) (w 0x164a075c62f0c56 0x2a4407585ad1a6a 0x1bd445f8b630a9e 0x10a43158653189a)) (q (w 0x15a42d383bd0c5e 0x3b41c189fe81db 0x154c2c982c7077a 0x1a8462688bf0d2a) (w 0x169c31784290c56 0x77c5bb40ed8ad2 0x12bc1f386ac81df 0xf8c21f893b101e)))) (q (q (q (w 0x27e2079c82b10ae 0x112a07ac22905a6 0x1aa07bc36908d6 0x14943ca8a090cc2) (w 0x7ba035c4c11056 0xbbc64b40fd93ae 0x5bc0d8854481ff 0x42e17482ba8207)) (q (w 0x45624d852f0e45 0x29d208bc1551941 0x1c8c4a641198a5e 0x47616b84e68237) (w 0x244a08fc2130f05 0x84c0f4800901be 0x4b608185a48247 0x4be27c8a571675))) (q (q (w 0x25e464d849702f9 0x1e3a099c5cd04da 0x9a418341358b92 0x4ee2008a108273) (w 0xa344308c390589 0x5164be81419142 0x19e20a7c0010f1d 0x54e03d87830156)) (q (w 0x26320aac1bb0219 0xc5c1a4415780de 0xfcc0a58157152e 0x3c1e0838c82b3) (w 0x3c12f415982b2 0x1a220adc00f0d12 0x9dc632415f84be 0x198a0b2cc21178e))))) (q (q (q (q (w 0x9941408a91177e 0x1620b4c2130f06 0x74c03e84cf094a 0x5a42e48261083a) (w 0x26c463282e300c6 0x1e4c3c0816509f6 0x84c0ad815916ea 0x26340af82e90002)) (q (w 0x8464241658426 0x2634010c1c50022 0x92454b416982b6 0x1dfc076878c82d7) (w 0x1e0c3c587930f02 0x88c1268c650512 0x5ac0b281590be6 0x52c0ad815f02d2))) (q (q (w 0x37410e40ed8282 0x69c07583a90382 0x12f425c80d10aa6 0x20ac2d386bf09c2) (w 0x1e142f9878d0d46 0x1dfc3c580ed0002 0x5643c0879302ca 0x57c0b4816b0f06)) (q (w 0x60a0814b02b6 0x27a42e08cdd04a9 0xf2c0e08a9104ca 0x413987fd09f6) (w 0x5943c187930f02 0x57c0b4816b02b2 0x6076814b02b6 0x20aa068c1411039)))) (q (q (q (w 0xb0c03340dd8282 0x2fea033c1a504da 0xb9403640eb8482 0x3b603e896a80db) (w 0x1e42022c4f90089 0x9dc3c741598822 0x57e13c878e82b7 0x1e3a0b2c5df0f1d)) (q (w 0x16fc3c741698bc6 0x5ee2e1878e82db 0x1e3a0c0c4f90f1d 0x16a427f4183906e) (w 0x6262dc878e830b 0x13b20c6c5b70f1d 0x50427441958282 0x6662ed878e832f))) (q (q (w 0x17f20cdc1410c01 0x106c3c741a18282 0x6a60a08618834b 0x186a0d7c1410c3d) (w 0x50427541b38282 0x6f60a084e4836b 0x1e3a0dfc27f0f1d 0xa043c741c38bba)) (q (w 0x72e0a08344838f 0x21c20e6c1410b2d 0x220c3c741d98b52 0x7762d484fc83b7) (w 0x1bea0f1c1411275 0x50440441e58282 0x7c60a0880a83cf 0x19a20fbc1410c55)))))) (q (q (q (q (q (w 0x5044ba42018282 0x8260a0872e840b 0x1e3a105c9bd0f1d 0x2aa43c7420f904a) (w 0x85620b878e8423 0x1e3a10bc141101d 0x5045aa421b967a 0x8a62d48980844f)) (q (w 0x2732116c14104f5 0x2b343c742318282 0x8ee563878e846b 0x1c9a11ec91f0f1d) (w 0x222c3c742438282 0x9464d8878e849f 0x216a12ac1411931 0x99c3c742578282))) (q (q (w 0x99e24c878e84bb 0x205a135c1411935 0x16a432342778282 0x9ee389878e84f3) (w 0x11ea0a8c1510f1d 0x11e43c7427d8b52 0xa0644f878e84ff 0x1e3a141c5a908e9)) (q (w 0x5042a842859712 0xa36349878e8517 0x1cc2147c5a90f41 0x9cc3c742938282) (w 0x75e0eb878e84e7 0x5f214cc2d90f1d 0x10543c7417d8282 0xace573878e853b)))) (q (q (q (w 0x1e3a013c0270f1d 0x7c3c742b599ee 0xade0a08386803f 0x3d202ec05d0f1d) (w 0x2fc3c740f58282 0x3ce0a080f2817f 0x1e3a002c5a90009 0x16a414340a7814e)) (q (w 0x3160a080c4850f 0x45a035c14100d5 0x50405841178282 0xaee652878e8163) (w 0x4ca097c12f0f1d 0x32443c741338282 0xafe207878e8283 0x1e3a000c0010f1d))) (q (q (w 0x5744584045808a 0x7840c28b84858b 0xb3625681e28593 0x5ea168c1e70db1) (w 0x10040b642d384ca 0xb661608bd285af 0x3ba0e6c9170399 0x13c447740ef8302)) (q (w 0xb7e03f80cf0326 0xf2a05ac0b50211 0x90a175c16f03a2 0x4c15542ed8446) (w 0x444c64013855a 0x21c19686888023 0xab42668b74855b 0x2dc09a42ad838a))))) (q (q (q (q (w 0x10f41508cd301a6 0x34e2e582d2816f 0x28a169c3e1042d 0x934051c6a50546) (w 0xbc63b181748547 0x86463c81d50309 0x30fc18242f3843e 0x5d217ac26d16b2)) (q (w 0xb9417cc19105e6 0x31e5f880c685f7 0xd7a164c2c90011 0x25345e8848f0142) (w 0xa6c0ba40a1917a 0x91c1208859136e 0xbf616581ca8537 0x10e2180c69101b9))) (q (q (w 0x2c43e0430982ba 0xc360a287888617 0x29ea187c5cb02d9 0x1f9403c82430852) (w 0x69414643118c5e 0xc563ca87928627 0x14aa18bc9c90f01 0xb0c3bf431f80de)) (q (w 0x192c69f842500f2 0x8cc26c87850eba 0x118c19f8237015e 0x1ce42608767097a) (w 0x654118831f0486 0x37442b801107da 0x5343c980118e72 0x93412587830482)))) (q (q (q (w 0x2efc008424b979a 0x2c643c18793161e 0x242538317063a 0x86c11a812b034a) (w 0x33e2008c30302be 0x342c2d8415f82e2 0x141210dc78d05aa 0x1e245bc851f0fea)) (q (w 0x57c10d8119118e 0x79c10086fd0dd6 0x5cc14b8b1903be 0x1e4c03589de82bf) (w 0x43c0938767063a 0x1e143c1831f02be 0x4418184d9062e 0x27146008b2c8023))) (q (q (w 0x1840ba406b8a66 0x3bc0ef823d149a 0x15e465540618302 0x3bc39d817481df) (w 0x57e123821e824f 0x63c37b86d50e05 0x57e0c3815e83bf 0x136a11ac3670b45)) (q (w 0x9c43a8423d829e 0x24e0b7809284e3 0x1b9a142c5370509 0xaf40b042d58302) (w 0x103428d430381aa 0x62e29b82e70316 0x192a0d4c84f0351 0x1662079c0f301ea))))))) (q (q (q (q (q (q (w 0x82442e8243170e 0x7cc120898d073a 0x3d60498223047e 0xd2c4af8a5118d1) (w 0xa9c54843178f1a 0xf2c3c081c1128a 0x1e4c18b8bcd05d6 0x5bc234844501b2)) (q (w 0x1d741db835e854f 0x184c10d864b0a72 0x79416082c70586 0x100409a82b304ca) (w 0x13ec2318b790602 0xa9c0008209117e 0x118c0a0800f0f0a 0x1a84104885d03d6))) (q (q (w 0x53c0f386d903ee 0x3d43c1877f0002 0x9fa132c14f001e 0x13ec13280a70946) (w 0x53c007823d01ea 0xb0c50d40f588c6 0x25142e5878d0366 0x1e4c0cf89330d9a)) (q (w 0x50415a878302ea 0x7dc350820510fe 0x87c17b81da8367 0x2dbc632807102ea) (w 0x6cc271898d0f12 0x3d4104885d0efe 0x5043c2846908ca 0x3d60a78463001e)))) (q (q (q (w 0x129409a86b31a1d 0x7e0c0801f042a 0x71c1af81c302f5 0x2445b8a4103ba) (w 0xeac2528191031e 0x2f3c075824103fe 0x15e40b7884501de 0x9e413e82fa81d7)) (q (w 0x3be0b8800f09b2 0x2c20a7c0b10f21 0x13643c28791038a 0x160c2d1418f9622) (w 0x1b3467a81750482 0x2c4402381b48367 0x8cc3c14047838a 0x9a43bf864b0426))) (q (q (w 0x152414741c384da 0x84c174845705f2 0xc143bf81ed039e 0xac00681c30562) (w 0x22c04482230016 0x44408981370c92 0x29c67a800f040e 0x19cc3c084d9095a)) (q (w 0x360e183068017 0x8dc0ba832b0f05 0x109a006c00d033e 0x34113878311f2) (w 0x12b40538cf50016 0x17640be400b8f02 0x214088826f0272 0x2c03980750c92))))) (q (q (q (q (w 0x1ce43ae86a70e1e 0x29c3b384bf0f02 0x118c2348465095a 0x13643c28195036a) (w 0x1a840c785f3038a 0x7dc329868b0cae 0x2c0a005c0470c2a 0x6cc2468a95098e)) (q (w 0x11c00583e11026 0x2e168818f001e 0x1d441f6846d042d 0x2c0e284d90f0a) (w 0xfb42368194801b 0x3439c402b8ea2 0xd2c6848792801b 0x1ce0b1816a808f))) (q (q (w 0x2f5203ac1b105fd 0x1e2044c00f05d2 0xaa4226408b8582 0x34c0f24111845a) (w 0x5c401840d383e2 0x44e62385448063 0x4de0e981fd00b1 0x56a09cc3150ecd)) (q (w 0x10ec06f88cd0592 0x62c04c8b4f178e 0x136417488ab0322 0x293c3ae4099801e) (w 0x5ae06c844514a2 0x79406e85af1421 0x35e16780d7056e 0x5f616582390335)))) (q (q (q (w 0x201c4d385cb05ad 0xc1402183068317 0x7cc07682628087 0x1b443d540ed83c2) (w 0x63e3c984b30cda 0xec40c785610f15 0x7d400481210f0e 0x52408784cf0406)) (q (w 0xcc4016806306ba 0x52c5ba8689019a 0xbdc54a810c831f 0x1a240a580a2833f) (w 0x28e4c68bbf16ea 0x7220d8c5730011 0x37c43980bb03de 0x4343708433124a))) (q (q (w 0x24e4056410d819a 0x37435f86cb00f6 0x2e82061c46b0186 0x30a0aac92502aa) (w 0x10840528cef07c2 0x5543c9819f0f22 0xcc5ba83f5019a 0x91c0a58689131a)) (q (w 0x1fc0868bbe814b 0x14cc0dd8789014a 0x1a2401983f502e2 0x52c4c6824716ea) (w 0x2ed419a40c38f0a 0x6b4123816f02e2 0x5c403f8bbf021a 0xcc1fa80cd02aa)))))) (q (q (q (q (q (w 0x1a244c6824716ea 0x1e22061c0c30296 0x1e14061815f014a 0x2efc07282a4814b) (w 0x294241809f020a 0x1a2401983f5019a 0x52c4c6824716ea 0x26341b380a2813f)) (q (w 0xfd404f803a814b 0x26343448b750066 0x7da01dc14b048e 0x8b204fc26d11fa) (w 0x78468d40c382ee 0x84c16c8782819b 0x94c1a540e58446 0x8ac3bf410587da))) (q (q (w 0x1844687865c821b 0x9c408680e510b2 0x96400787830ea2 0xd2c39c824d04b6) (w 0x65c0da846307da 0x8c2072c22305a2 0x2152072c0e5020a 0x12cc25a87670486)) (q (w 0x13643c3822301ca 0x416231821681cb 0x414309807508ad 0x1d60a682e70696) (w 0x1d43c8806909cd 0x147c05e4069806e 0x34441a82c108c6 0x1d60f38bd30b62)))) (q (q (q (w 0x8c425a88550ecd 0x34630a80bd8696 0x5643b38c89001d 0x4161188217096a) (w 0x13cc3c4808d15b9 0x159c3c581430a9a 0x4141f0840b15fe 0x8f43c382090dea)) (q (w 0x344046c5e5029a 0x13643c382430f06 0x23405e40d181ca 0x23630a87870f06) (w 0x19c30985490205 0xb04034877f04aa 0xcbc03c81750f02 0x1d9c32983310646))) (q (q (w 0x16c408b81f708c6 0x1e341a5822f0efa 0x3440468787047a 0x23203cc4d901ca) (w 0x2f62f2814d04aa 0x704279882d0f11 0x82437a828b0a9a 0x4165b88cb68207)) (q (w 0x15d43c581430205 0x5343c381050ace 0x3cc3a841038bca 0x40c3be800f044a) (w 0x1e1c03481750512 0x2f411e85e5011a 0x136407280d100f2 0x1e65d7878080d3))))) (q (q (q (q (w 0x102c38f8567035d 0x3943c380e703ce 0x1a43c984d91366 0x2360bb82aa80d3) (w 0x5d205ecb9d0579 0x246328029005a 0x3c0a58b75131a 0x92464481c481a3)) (q (w 0x1884518807681cb 0x12b407d821d006a 0x16c26c823d0452 0x1a44c6807d16ea) (w 0x18442034035801e 0x319419782970f26 0x1a45ba898d006a 0x8f411484ad001e))) (q (q (w 0xab426a403589b2 0x39e3328a1680ef 0x118c3f882a30171 0x39c4c6803500fa) (w 0x52c26c84ad00ee 0xd6003800f00d2 0x28a03bc24d0149 0x1e4c1978c6503b2)) (q (w 0x1dc3c68a2f0966 0x118c2448483090e 0xd4003800f047a 0x26345ba84d90f0e) (w 0x32c0ba407780d2 0x133c07d81490066 0x263402d807d0296 0x9b4074405b96ea)))) (q (q (q (w 0x43c259877f0f22 0x1e4c5ff86110f02 0xcbc14b831b0612 0x31940658291053e) (w 0x1f447a807700b6 0x8f43c38b75131a 0xd4007806909b2 0x92403e876e806b)) (q (w 0xd433280e7038a 0xd600780690296 0x5dc3c086770c4d 0xb0419481f50432) (w 0x51c48e835102ea 0x84c3bf814b0cca 0x1d3203bc00f01ca 0xa7c19782971102))) (q (q (w 0x2dd43c3800f18ca 0x136411e8077131a 0x4cc3c840a380d2 0x22043c987810efe) (w 0xa7c197831b17fe 0x1dc5ba87870522 0x29603484d9047a 0x2442598b430171)) (q (w 0xcc447a82030f26 0x41c019846302ea 0x34407080c90096 0xd4007814b014a) (w 0x1dc4c68b750f0e 0xce03484d9047a 0x5d417a80370efd 0x3c19183310f02)))))))) (q (q (q (q (q (q (w 0x136411e807716ea 0xa5c16080a300d2 0xd6329868b0066 0xd43c984b313e1) (w 0x1e1c0fb81e70e3e 0x23201ac4d9047a 0x7dc13682190d16 0x34fc0ba878103ea)) (q (w 0x1e4417482f70efe 0xcc1608297006a 0x3c03b8b750146 0xce03484d9047a) (w 0x564167893910a9 0x84c3bf87910ea2 0x1a24043825f0082 0x136411e80690066))) (q (q (w 0xd6087826a8067 0xde0d581b70a35 0x10610b895104ed 0x65437286a105f9) (w 0x1a601984da8097 0x1e1203bc0330f09 0x21e3a8803308da 0x29c1408535098d)) (q (w 0x1f1c08e87b6811b 0xd2a048c2130066 0x1e443c183e10106 0x24410981e7007a) (w 0x35c3bf4083810e 0x20c3c280918f22 0x242041c033010e 0x20c3c286890426)))) (q (q (q (w 0x1e0a041c033010e 0x1a241098791023a 0x4ec06940918426 0x2443bf40a381ba) (w 0x1e4416780a2814b 0xcc0b08785010e 0x20e05280910106 0x5843c280870619)) (q (w 0x5f422440918066 0x28e3fc86870d06 0x68428f89010485 0x79c622871507c2) (w 0x20e0418750814b 0x2a844b7839500b9 0x20c01981750422 0x29e363835e80bb))) (q (q (w 0x2e6019853705a9 0xacc09a80a7003d 0x541d584a5017e 0x11a00fc0b90302) (w 0xd2c39c894d0e92 0x21c10b80c507c2 0x10ba053c7830106 0x35418180b9809a)) (q (w 0xcc10081450dd6 0x58404182dd010e 0x1e143c48b79028a 0x2fe01980a7010e) (w 0x20cc37787f50a59 0xf9c0238a3518be 0x1bac39c83e10696 0x3140f182170b62))))) (q (q (q (q (w 0x20c2f980870402 0x2fc3c2878916f2 0x9a05fc033014e 0x3160418087059a) (w 0x12e41f386c114a5 0x85c341885d149e 0x346100820903c6 0x1a043c684d30ef9)) (q (w 0x21c02e814d02a2 0x3443c9405d8106 0x1254043805d01a7 0x176019878516f2) (w 0x2de402e80c501a5 0x1a424a87850f06 0x29c05f80870066 0x174053809080bb))) (q (q (w 0x290c39c405d8d12 0xf841a5802b0a5e 0x21c06e821710ae 0x17401987850106) (w 0xac10980908057 0x2de4068402b80ba 0x17412f8082810f 0x1da015c7510056)) (q (w 0x2f1c03d405d90f6 0x1ce412680410582 0x1e4401e83ed0696 0x17602e802b001e) (w 0xcc297829b0235 0x216424e89b48107 0x2460158af50536 0xa1c6368bbf018d)))) (q (q (q (w 0x30845e382ff01be 0xba40c88099169e 0x19c61940998056 0x5d4190813880cf) (w 0x19c3c080111a7e 0x1e341a580750446 0x3c10385490122 0x7dc345820510d6)) (q (w 0xac57a803309b6 0x1e042f48b6880cf 0xb0413686110436 0x2e140bb82af0562) (w 0x1d411180af0772 0x614041878d0696 0x1e143c18af500ce 0x7dc34581e70dfa))) (q (q (w 0xcc26d80990efe 0x19e015800f00ba 0xfb44a6824d0e71 0x19a041c3e10696) (w 0x654118846302d6 0x136c04c877f0106 0x1e1402e802b001e 0x37435f81e70db2)) (q (w 0x2c7c0c2405d8066 0xa0c5c281750036 0xcc0c880ef000a 0x10c32240058056) (w 0x36406d80130cde 0x28c1368b590346 0x143bf807b1a8e 0x1e0c18f846b0f02)))))) (q (w 0xac00782070f22 0x8044c68b750a02 0x81443581e70e2a 0x1743c281f70d16) (w 0x2c03309b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135044010999431201),(2,136354945564787),(5,986390583445758096),(6,120409006768272),(7,1425561),(8,9187464939842236186799),(10,1058470170803470504),(13,824258249356419210),(15,75264303281177232141574258),(16,106114617311265),(18,1121499123834839191),(19,1139547609687761010),(20,96218610016391),(21,152),(22,435807790716356108556700885127),(23,1121528812326477993),(24,8634098645877877235881),(25,215),(26,85219869155383),(27,127006882013353),(28,1135043461982658740),(29,8892389095005297647649),(30,136345348079648),(31,136352328237212),(32,8892123343588780605472),(33,172627285393419),(34,1121525515335147634),(35,136898929459281),(36,990912328102002771),(37,4464508426589747732512),(38,1612416770911297606),(42,826975986208353579167042306118),(45,544751652218950961604821344289),(46,127006478852128),(48,8855495628299160641650),(52,218),(53,8892389116445841547433),(54,1085468127255666841),(55,102816082436129),(57,1121502421832638609),(58,508950742720446496),(59,86),(60,1058470170803429434),(61,136352328237113),(65,136904701239377),(66,34759827421229969580310534),(67,69517846827319446383288352),(68,9187577558970112614550),(69,12415672352),(70,9335174024612539990130),(71,65288783350142316842197135),(72,9187564045425673175215),(73,8671005642625155195053),(76,75264155653166603731066995),(77,6899906538517992513686),(79,63225878470698),(80,75264524642105019426275472),(82,8891875642860496232480),(84,1058442131310518411),(85,131951059542065),(86,6937411062853300212682059015684176),(87,131954281414705),(88,66526292607008),(89,8486322025807008301209),(90,576945347090337350419834077318),(91,1103506163989913714),(92,886440330512926861823436447814),(94,100617462005910),(96,1540357522304196690),(97,752164366870962246),(102,1062978719373975691),(103,9150666051479267565703),(104,37783138125978318301347872),(110,428),(117,1085496715094909101),(118,39881606739990145171234597069579829387),(122,75264118638075766801055833),(123,1540297599927115798),(124,9866182799),(126,71031291772857638706036870),(127,1121523864255766681),(133,1121496924475826326),(136,6936868843000473018281953585455155),(137,8633913992795529773191),(138,9187564043226314358957),(140,76171514199766513923522731),(143,1499200),(145,5030616993865876554747850454548614),(147,72846451511323793389117610),(148,117660294799507),(149,986391134678147211),(150,72846414644858892733243561),(151,72846451641947976275509362),(152,127555697582167),(154,124258908258418),(155,61057284826165919385501835),(156,138548934737952),(160,1121515066619011186),(162,56630755123222),(163,869297544232173721),(167,136345280970784),(169,9150666030035837780000),(171,105565667057697),(173,100617462112370),(178,136905640812658),(179,1058470169796796589),(180,139104664068210),(182,134155586912370),(188,4464634533977927385120),(189,134154512908402),(192,129208120270962),(193,842271545871089778),(196,134705409581170),(197,7627032830268672713277070407041111),(198,134705409843314),(199,544757999669804254016931242017),(204,139104933027954),(205,1693419988130136120),(210,120410684416114),(212,1589839395724034140),(216,8670762444394972979334),(218,193520221159456),(220,1504328725218017294),(222,193520221225040),(223,102816619585650),(227,100617327632498),(229,175926222979104),(230,111230362855973273595412528),(235,134155587002482),(238,15436898419),(239,71032730817071915745009831),(241,6174736416),(243,413),(248,66528238829624),(251,432),(256,420),(258,416),(261,1139540462795399282),(262,3288653839),(263,76473450479735696176791666),(264,1121515066753458290),(267,5906235424),(278,517972787932479526),(280,6174670880),(282,1085497266796888209),(285,9335174027361318928498),(289,4362469408),(293,9187564036626627043503),(295,1139547609419415666),(296,1121520564311597170),(298,136351656189984),(299,106394770402078996147396640),(302,9003029023752843591794),(304,828762948696744074),(307,15168086130),(309,63225878470682),(313,41875732783973988881666786822137716850),(314,100617461899411),(316,6863017558368448749683),(317,1017933924591100018),(319,1139547610090717298),(322,9187537021624724537458),(326,14094344306),(329,48384350666774),(332,842273745968218226),(334,1139531116543623282),(349,8671010163816297185394),(351,824258247879999602),(354,542279700448223087761007190156),(360,353),(361,14026473504),(367,7342846367325462602934717669802091),(368,69823804974938738677637293),(369,70729023460508926341406892),(373,8486344547104082747565),(374,11878801440),(376,1049437680969285774),(377,69823362081938135823204467),(389,9150449799522517778464),(390,126449743486998),(391,124258907758706),(392,37783359595007339110342688),(393,120408671150194),(399,102816081780769),(413,563016481458937944),(419,175926222913568),(421,1966161),(443,8892371099301103132841),(447,13872496542763753201751),(476,1040428282691068039),(485,8486322025807343861928),(489,1504280897536057424),(507,72845861093901949281116299),(509,1504317184104259671),(511,130303873360038),(517,15839133777),(529,28110587807869520008265734),(541,1040432681274720409),(563,11437819058456290058278),(569,1121515066753458342),(605,74958713987363625830318112),(609,66526628208720),(610,1445774783236685846),(612,121510733349021),(614,139101174177937),(674,8633913992795529773222),(677,544971292731113504),(689,563016481458970716),(694,842269349196734603),(697,1058442681200550027),(709,9298244509318174605513),(728,7584022560),(738,1121528812057993369),(757,1121531011081502901),(782,1085495065290580110),(807,37783101309046965024325649),(810,96768768655499),(815,108203325485551235583762519),(818,869290946692645017),(832,1121496924341788841),(834,74962256293718162515812518),(837,3547447),(839,1058442131310518414),(848,3547457),(857,129207784300717),(859,3383631),(862,66496823744058005826723980),(863,3514703),(869,3514711),(870,1121528812863299737),(885,3449191),(889,3416427),(891,1058470171944280203),(892,1139543212648112304),(895,68727060914224),(901,3416435),(902,70729023424472431063023751),(907,1697919188838572106),(912,1085494517279613073),(918,1085463728873414795),(927,9150670557278186627245),(942,224306345467980),(950,6641620596288398672011),(996,1139543212648169641),(1033,16107307089),(1041,828762948495417479),(1046,1040432131049119914),(1048,105561505267744),(1053,1711436585998581813),(1063,3121505),(1067,3514721),(1074,120407060603014),(1077,3416379),(1083,792729753295634571),(1084,1040432131183337622),(1115,9150670557827942449320),(1124,1116998273120780461),(1131,138555109056627),(1133,8633913992245169733770),(1142,1666466567536140338),(1166,106115020226720),(1180,563016481593032760),(1186,1441220604597829664),(1192,132502963167313),(1219,100616656593031),(1222,12886081569),(1239,106114214731921),(1243,1121530463808970968),(1252,1581243),(1253,1085496716571312273),(1255,1585335794150318160),(1258,1504264404861640778),(1263,68723839205408),(1272,1711436585998639196),(1287,792729753094414482),(1296,1657393389933256808),(1320,15090940898555117887506),(1323,1085496717980950733),(1334,63475173277808086433841299),(1354,136903761952921),(1357,136901614207129),(1374,16979919005),(1388,9335169526511544508630),(1402,1121523315305160857),(1427,1085463729074946190),(1428,72846414752945283790135462),(1429,1085463728604979342),(1443,9150670557827942441133),(1444,114912589840528),(1463,1504258906229702670),(1465,1080992010922033184),(1466,12886179873),(1468,15435751495),(1470,824256600088977543),(1472,102816283992218),(1480,9335169526511208620205),(1482,1139539913509036205),(1488,1139543212648366256),(1495,1058470170803527855),(1499,10470006877),(1503,96217066512527),(1507,1040432681274704047),(1508,828762948562706598),(1511,1085496717980590253),(1520,139104395567249),(1523,120409946644614),(1528,1121530463808970936),(1543,8670811983992216232071),(1553,8523413693229625057414),(1557,8080516174183870578843),(1559,15503081578),(1561,11437499272096421175318),(1563,824254950418882710),(1573,9335137971074227364009),(1582,1067480117562171565),(1586,98967926202513),(1590,6863017558368784269427),(1596,1040455773099180175),(1597,183632065863750),(1599,1085496717511073962),(1604,106114617417881),(1606,4612104892778641981480),(1615,8744810635517526138919),(1634,136905372786861),(1645,138542827569184),(1646,1121528812594897041),(1652,842269349196734606),(1655,824254950418817166),(1672,9335174019114981859481),(1674,136352328237088),(1689,65288783476248604570755222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x184411088ed18f1 0xac416081c102ee 0x8143858c33013e 0x9b401981f70d16) (w 0x1d741d084f48027 0x29442da83d90dd2 0x4c221844501b2 0x37435f850108c6)) (q (w 0xcc3c282050e16 0xedc211406784da 0xdac1b1826b0086 0x4c1498449152a) (w 0x21ac06e86cb0056 0x9b40198785040a 0x10e1778d328027 0x119c16083410399))) (q (q (w 0xbcc66e81770f1a 0x10c6328175031e 0x1bf40a5802b15ea 0xcc0fb868b03ce) (w 0xb12021c0830f06 0x27201ac065006a 0x3240808c65177e 0x2a5403280350196)) (q (w 0x12b400980d50086 0x1e043bf8067037a 0x1e0c18f80990106 0xac00784db000a) (w 0x1b644c68b750296 0x16019805d03ce 0x5d2009c24700d5 0xd6015801b00da)))) (q (q (q (w 0x303c07e40438dee 0x2ebc0ef809b0952 0x17637b802b02ce 0x17aa021cbcf0085) (w 0x2a6c07f86110a72 0xac2e28a9502ea 0x1ae168825680cf 0xac007804300d1)) (q (w 0x10204cc00503ba 0x11ac020c54b0446 0x1dfc3c1879100f6 0x26601987850132) (w 0x2640348a5700cd 0x3c00281dd179e 0x1afc02a40998056 0x374118846508d2))) (q (q (w 0x1e345bc834b0b62 0xcc3c28069092a 0x15600280990a92 0x26601582e504f1) (w 0x1e2c0ba80c30179 0xda43c880f701aa 0x37436580990f0a 0xac00787890066)) (q (w 0x11ca04ec00500aa 0xac1748613009a 0x35405c80bc809b 0x1bac0268463061a) (w 0x5d43c483690402 0x3c04c8785013a 0x13600280330056 0x1eec23585cd0149))))) (q (q (q (q (w 0x1e4c01987850fba 0x134015800f1722 0x2544284409d800a 0x27404fc36916de) (w 0x7e40bb8b2700e2 0x1afc3c28b4707fe 0xcc10086eb01ba 0x3c0268241000a)) (q (w 0x143c4409d8056 0x1c428f861c8147 0x9041b4809f0a12 0x31b40bb80a3014b) (w 0x1340b9809d05d2 0x1afc3c2802b001e 0xcc10086eb01ba 0x940958008809b))) (q (q (w 0xc3426d846b0f22 0x26c06a80df01c6 0x96019802b001e 0x37435f809f0f11) (w 0x87403882010dd6 0x744120821902ee 0xac0078077004a 0x2d2012c005009a)) (q (w 0x18443098b2b0542 0x1b3454d8175033a 0x3c231846b0f22 0x3c43c280050056) (w 0xcc0018025000e 0x12b4024404d809e 0x15c02681e30182 0x374365878500a6)))) (q (q (q (w 0x1260348033000a 0xbbc06580b50c25 0x11ac3c886cd02ea 0x1c078878508c6) (w 0x340198003004a 0xac00780490e5a 0x91c0ce400780d2 0x12ac028821d0442)) (q (w 0x78c06084ad0802 0x1cb40068125000e 0xac00780030092 0x37436580250f0a) (w 0xe0348033000a 0x1e0ce808111b5 0x882011c0230e19 0x8c08480170032))) (q (q (w 0x1c0ba82ef0196 0x1b341e5824d001a 0x3c231846b0f22 0x943c280050056) (w 0xc0f480690066 0x91c096400780aa 0xcbc4188792802f 0x88c1268175001a)) (q (w 0x85c1f080170796 0x1a400181e9000e 0x14012802b001e 0x1afc052400380aa) (w 0x1e10086eb01ba 0x1c0bb83d3043d 0x37435f87850f12 0x2cc0fc85a307c2)))))) (q (q (q (q (q (w 0x3c001816f0482 0x9401980050056 0x5d412580108007 0x11ac3c886cd000f) (w 0x1e14015800f08c6 0x102008c03309b6 0x1e443c1877f00f6 0xbc0034017804a)) (q (w 0x4410b83e1002e 0x136c001802b001e 0x90417540078066 0x94015800f000e) (w 0x8b2001c0050006 0x2de45b78075041a 0x1e241a5878d0f16 0x1dc06e86bf0f06))) (q (q (w 0xe00280550006 0xae4307829518d9 0x31ec00a400785d2 0x6c1b4878d0132) (w 0x263437b804300ba 0xac007878909b6 0xc3c2800503ba 0x93459440118066)) (q (w 0x197c0038790802f 0xac00780170f1a 0xda41168177131a 0x143c480330f0a) (w 0x147c03780030f16 0x263427983690a0a 0x14015800f0f12 0xc3c580330f0a)))) (q (q (q (w 0x80435f86eb0022 0x1ec49c400781ba 0x22dc23585750f26 0xec52b80670f22) (w 0xac0078bcf049a 0x136c4c6800703ba 0xc00280330f0a 0x1e413683048023)) (q (w 0x27541ce85650382 0xac00780110f1a 0x1c3bf878503ba 0x81443580dd0d7e) (w 0x4600287890066 0x93459583fb0b49 0x21408885b4802f 0x275429183a1074e))) (q (q (w 0x5fc28f80170f1a 0xda4116850502ee 0x1dfc3c2802b001e 0x37436586bf000e) (w 0x80437582050e16 0x1e24279898d0066 0xc008878b000a 0x16644802a8007)) (q (w 0x1e4c23584c102f1 0x13343c888d70582 0x9240b1807306a2 0x1a464487670016) (w 0x3c01980030f0a 0x213c0de40078056 0x11ac26089f10816 0x5d43c887930406))))) (q (q (q (q (w 0x92403984cd123a 0x199464487670042 0xc3c280070296 0x2724015800f0066) (w 0x56c15c40038006 0xc015819105b6 0xbbc0b28bf0800f 0xaa008c0030056)) (q (w 0xc41bb401780da 0x99a00cc033048e 0x204c10b40238006 0xbe1268234804b) (w 0xac0078007007d 0x17c16983d68063 0x75c25281a50012 0x1514089850f02da))) (q (q (w 0x2dcc2b382430446 0xbbc2318a950c1e 0x1140a081650022 0x2c00781730062) (w 0xc3c18b750056 0x2ec047403180d2 0x2dc01c8009026a 0x129434788c9172a)) (q (w 0x2f3c12e86f7019e 0x60400a817505c2 0x2c00780030066 0x21e200ac0690056) (w 0xee40048123038e 0x8fc32a8bc9105a 0xe6001819102ea 0x5d2017c20b005d)))) (q (q (q (w 0xe401f404197c2 0xac005800f002a 0x2f1a00ac03100d2 0x2f84139404385d2) (w 0x3c11f80430006 0x344401340438056 0x9e001802b011a 0x10c013834b0271)) (q (w 0xc40ba8015003e 0x2dd4015800b001e 0x151200ac0690006 0x61c12280290576) (w 0x3c001803302de 0x2c00a80278056 0x99a00ac0690056 0x3452018c0030302))) (q (q (w 0x3c0038049931a 0xc4c004404d8056 0xfdc1268113009f 0x540b98069009a) (w 0x136001802b001e 0x2512029c98d02a5 0x1a843c9878300f6 0x16c027405583ee)) (q (w 0x15a411184ad05be 0x1e2c3c686ff0ac6 0x1bcc02980550f22 0x1341978793040a) (w 0x5cc03480030062 0x54015800f000e 0xb14253828c800f 0xcbc000802500ca))))))) (q (q (q (q (q (q (w 0x5040088463152a 0x32c0348007008a 0x1e001802b002a 0x3c00181810d65) (w 0x53a008c1750056 0x1e1412085a307c2 0xac0078c5d0066 0x1f8c327874a8063)) (q (w 0xcc43c980b10fce 0xe44c680311026 0x1e14015800f023e 0x1c00881750066) (w 0xf842c54031802a 0xe625684c9036a 0x9543a083ed0615 0x48435e40458f0a))) (q (q (w 0xee401c8009009b 0x215c0ae806307ee 0xcc00a80dd008a 0xac007824100d2) (w 0x24264804c808b 0xb403183f70e42 0x904022814b131a 0x54034802b001e)) (q (w 0x149c41d8c8c808b 0x288437f8569034e 0x1e443c5878d0ac6 0x1140f386fd0e3e) (w 0x7ac01883310f26 0x54003801102ea 0x12b40d480388023 0x63404080510956)))) (q (q (q (w 0x26dc50781930b96 0x46407c856707fe 0x90430e85a10142 0x3c01981150a5e) (w 0x403487930056 0x90a018c3310006 0xe60018001015e 0x3c00f80310f06)) (q (w 0x5400183310056 0x44034800702ea 0x30bc18887828063 0x401880430f1a) (w 0xac007801f0be6 0x5400183310f26 0x1a4008800702ea 0x462658628800f))) (q (q (w 0x2f9c1ac858919b6 0xaec0c48223006e 0x5c611843b178e 0xc08f82e5130e) (w 0x61c0b7803300d2 0x1a1200fc02b001e 0xc01981810026 0x4e015800f030e)) (q (w 0x9c4c6801f02a5 0x3c0098019002a 0x92009c0070056 0xa1457a801908c6) (w 0x61c013898d0026 0xac0078003000e 0x15d412688b6800f 0xe6c26283468027))))) (q (q (q (q (w 0x1641af8097012a 0x1004253857b0446 0x33403e857303c2 0xa740bd837b075e) (w 0x5a4411800901aa 0xb6c13a82bf02b6 0xac00780030066 0x1adc0dc401580d2)) (q (w 0x98416081cb0d2e 0x1fc004839d038e 0x1a3c054856100e2 0x540ba81d50afa) (w 0x2dd43c180130a82 0xac00780030016 0x1c019878500d2 0x9140d84013957a))) (q (q (w 0x12ea00ac02b001e 0x1e243c680ab08d6 0x544c687830f22 0x30dc4c3801701be) (w 0xac0078013002b 0x4e00380330f0a 0x1cfc12685730069 0x6c17685728033)) (q (w 0x98200fc02b001e 0x1fc00481c70116 0x7c0ba868f0152 0x3c0058b750f06) (w 0x7e00180690056 0xc3c8846b010d 0x1e140348025892a 0x1e4c4c680070066)))) (q (q (q (w 0x3b42b940138026 0x6c4118865075e 0x1a4015800f05b6 0x37c0908a6c804f) (w 0xb400481a5038e 0x9c0ba823f0152 0x7c009815d0032 0x1c034802b001e)) (q (w 0xac00780150006 0x4e00380330f0a 0x7409e813f020d 0xbc410780810956) (w 0x1be45d080cd1692 0x91c62585750f92 0xac007803315b2 0x132c197833102ea))) (q (q (w 0x560348003001a 0x1e443bf846b0095 0x4c01987850f06 0x5600a8813131a) (w 0x3c0018575005d 0x24a00cc0690056 0x76015800f03f6 0xcbc00fc013007d)) (q (w 0x1c009801d02ea 0x188c2aa825c804f 0x1c5c1bf402d8006 0xcc3c287910f12) (w 0xe7400c80070f1a 0x12ac01680110b96 0x15cc0048121034a 0x540148003048a)))))) (q (q (q (q (q (w 0x5c4265802b001e 0x1a400f8013004e 0x5600980488023 0x1c01980250f09) (w 0x6603480110f26 0x2cc45b855702d9 0x93401d84010b96 0x1e3403d80c10336)) (q (w 0x79c19d86cb0e2a 0x1e443c4846b01ba 0x3c00180150032 0x1c01987850056) (w 0x4600887930026 0x123454a857b0475 0x4e001802b049e 0x7843078c7f0a85))) (q (q (w 0x6c0b2848d152a 0x3c00181710422 0x5601582e900d2 0x2a400481c704c1) (w 0x6601588230006 0x640ba82450d01 0xac174800f002a 0x2240c486f68033)) (q (w 0x5d40e380eb0012 0x1a40018c370216 0xac00782e91046 0x1e0c05789de8037) (w 0x241d781e1024e 0x644c6801b01be 0x208c0098793002a 0x1c015800f05d2)))) (q (q (q (w 0x4a00ac0690022 0x1a4015801d1536 0x24c4e580668027 0x66015800f049a) (w 0x641a589cf0159 0x1b2c42b80d1131a 0x2de406e80f50d7e 0x1254001802b0f12)) (q (w 0x4c3c980330f0a 0x1a40038011002a 0x22dc64f80a48023 0xcc3c2824d05c6) (w 0x62c06a878d057e 0x2efc23580f719de 0x9ec3c2802b001e 0x1e444c6800309f6))) (q (q (w 0x37436586bf0f12 0x80437581e70e2a 0x1c01980690022 0x1ce415f80408027) (w 0xfb406a8793002e 0xf40a280d10696 0x1e245bc846b0026 0xac00780030f22)) (q (w 0xcc0348785092a 0xc3c0f84013800e 0xc060807b0802 0x1e4423580dd0d96) (w 0x13ec01987850026 0x1db2009c0070022 0x5603e8c6519de 0xe74178813710ed))))) (q (q (q (q (w 0x2dbc1ec813100e2 0x1ce443283ed042e 0x37400a86bf001a 0x1e143c48b790012) (w 0x13ec13d82510066 0x1a400180070022 0x3c00982e91046 0x21c3c940178056)) (q (w 0x3d4060840104fe 0x1e1424a80030056 0x5c06e86cb09f6 0x1c03480110066) (w 0x5400440178026 0xba4128827b1046 0x1a4015800f0006 0x664011825c802b))) (q (q (w 0x263400a80010006 0x4427d8013002e 0xa62000c003000e 0x2df400480df0252) (w 0xc01981bf0256 0x1e034802b001e 0x242004c0011a2a 0xc0198061025e)) (q (w 0x46034802b001e 0x1fc61581831701 0x7442b68ce9047e 0x1a4015800f0006) (w 0x2340ba8cc50072 0x85c231814115ea 0xac00787830106 0x24001801100d2)))) (q (q (q (w 0x11c39c40118002 0x3d410b80d107da 0x1254001802b16f2 0xcc008878500d2) (w 0xe0048001000e 0xac00781570001 0x102c09c40018006 0x24740ba832b0406)) (q (w 0x2c12489af02c6 0x4034802b001e 0x9240b181468007 0x1ac000802b001e) (w 0x3c00280030632 0x401987850056 0x1cc4e4800c8007 0xac00780050006))) (q (q (w 0x130a001c00100d2 0x1e4c3c8840b176e 0x24740ba832b0406 0x19941248073000a) (w 0x1e14001814b0042 0xac019800f0002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 (R u82 Z1119 82) 94),Z2064,(R Z3094 u59 59)⟩,⟨(R (R Z348 u79 79) u103 103),Z1277,Z2252,Z3553⟩,⟨Z606,Z1446,Z2594,Z3829⟩,⟨(R Z940 u17 17),(R u34 Z1810 34),Z2793,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),Z2117,Z3220⟩,⟨Z402,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z651,(R u94 Z1535 94),Z2652,Z3874⟩,⟨(R u18 Z971 18),(R u39 Z1855 39),(R (R Z2907 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1212,Z2170,Z3317⟩,⟨(R u65 Z450 65),Z1394,(R u48 Z2345 48),Z3697⟩,⟨(R u94 Z709 94),Z1623,(R Z2695 u114 114),Z3903⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z282,Z1231,(R Z2220 u123 123),Z3456⟩,⟨Z542,Z1426,(R u48 Z2450 48),Z3762⟩,⟨Z817,Z1746,(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨Z1065,Z2011,Z2997,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1130,Z2076,Z3113⟩,⟨Z375,Z1288,Z2259,Z3577⟩,⟨Z615,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z951,(R u98 Z1827 98),(R Z2802 u114 114),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1187,(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z415 1),Z1355,(R u111 Z2317 111),Z3635⟩,⟨Z663,(R u94 Z1540 94),Z2665,Z3881⟩,⟨(R u18 Z985 18),(R Z1877 u33 33),Z2912,Z4050⟩⟩,⟨⟨(R u65 Z226 65),Z1216,(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨Z486,Z1400,Z2364,Z3721⟩,⟨Z719,(R Z1631 u31 31),Z2700,Z3914⟩,⟨Z1037,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4123⟩⟩,⟨⟨Z293,Z1242,(R u48 Z2228 48),Z3493⟩,⟨Z554,Z1430,(R u48 (R Z2458 u47 47) 48),Z3774⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1763 39),Z2755,Z3944⟩,⟨(R Z1074 u81 81),(R u39 Z2017 39),Z3004,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1153 u31 31) u55 55),(R Z2089 u33 33),(R (R Z3120 u123 123) u128 128)⟩,⟨Z386,(R u94 (R u82 Z1319 82) 94),(R Z2271 u112 112),Z3595⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),Z2630,Z3849⟩,⟨Z961,(R u98 Z1837 98),(R Z2880 u55 55),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z177,Z1192,(R u98 Z2152 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R u48 Z2331 48),Z3665⟩,⟨(R Z668 u79 79),(R u94 Z1546 94),Z2679,Z3885⟩,⟨(R u82 Z1000 82),(R (R Z1900 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z4061⟩⟩,⟨⟨(R u65 Z233 65),Z1223,Z2200,Z3337⟩,⟨(R Z509 u66 66),Z1407,(R Z2376 u112 112),Z3735⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1051,(R u98 Z1948 98),Z2977,Z4130⟩⟩,⟨⟨Z300,(R Z1259 u17 17),Z2233,Z3521⟩,⟨(R Z564 u79 79),Z1437,Z2488,Z3801⟩,⟨(R u82 Z907 82),Z1781,(R Z2776 u50 50),Z3951⟩,⟨(R u18 Z1089 18),(R u48 Z2025 48),(R Z3017 u114 114),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1177 u95 95) u119 119),Z2106,(R Z3198 u61 61)⟩,⟨Z396,(R u82 Z1328 82),Z2294,Z3615⟩,⟨Z638,(R u94 Z1530 94),(R Z2643 u119 119),Z3861⟩,⟨(R Z965 u81 81),(R u98 Z1841 98),Z2897,Z4034⟩⟩,⟨⟨(R Z190 u66 66),Z1200,(R u98 Z2160 98),(R u63 Z3271 63)⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2341 48),Z3682⟩,⟨(R Z694 u30 30),(R u94 Z1550 94),Z2690,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),Z2947,Z4069⟩⟩,⟨⟨Z244,Z1227,(R u111 Z2207 111),Z3417⟩,⟨Z528,Z1421,(R u127 (R u111 Z2420 111) 127),Z3758⟩,⟨(R u48 Z796 48),(R u98 Z1735 98),Z2736,Z3929⟩,⟨Z1058,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2991 u50 50),Z4154⟩⟩,⟨⟨(R u39 Z316 39),Z1268,(R u48 Z2240 48),Z3539⟩,⟨Z596,Z1441,Z2525,Z3816⟩,⟨Z924,(R (R Z1795 u97 97) u103 103),Z2783,Z3959⟩,⟨(R u82 Z1109 82),(R (R Z2058 u103 103) u112 112),Z3087,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1120 82) 94),Z2067,(R Z3096 u59 59)⟩,⟨(R (R Z350 u79 79) u103 103),Z1280,Z2253,Z3572⟩,⟨Z612,Z1447,Z2604,Z3830⟩,⟨Z948,(R u34 Z1811 34),Z2794,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u34 Z2122 34),(R u94 Z3221 94)⟩,⟨Z403,Z1341,(R u111 Z2303 111),Z3620⟩,⟨Z652,(R u94 Z1536 94),Z2653,Z3875⟩,⟨(R u18 Z974 18),(R u39 Z1866 39),(R (R Z2909 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z211 1),Z1213,Z2174,Z3318⟩,⟨(R u65 Z452 65),Z1395,Z2361,Z3706⟩,⟨(R u94 Z713 94),(R (R Z1628 u30 30) u31 31),(R Z2696 u114 114),Z3907⟩,⟨Z1025,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4078⟩⟩,⟨⟨Z287,Z1234,Z2223,Z3458⟩,⟨Z546,Z1427,(R u48 Z2453 48),Z3763⟩,⟨Z820,(R u39 Z1751 39),(R Z2751 u125 125),Z3938⟩,⟨Z1069,(R u48 (R u39 Z2013 39) 48),Z2998,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1132,Z2080,Z3117⟩,⟨Z377,(R u18 Z1302 18),Z2265,Z3579⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z952,(R u98 Z1828 98),(R Z2804 u114 114),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z147,Z1189,(R u98 Z2145 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3639⟩,⟨Z664,(R u94 Z1541 94),(R Z2671 u50 50),Z3882⟩,⟨(R u82 Z997 82),Z1886,Z2920,Z4055⟩⟩,⟨⟨(R u65 Z227 65),Z1217,(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z497,Z1401,Z2365,Z3722⟩,⟨Z777,(R u94 Z1643 94),Z2710,Z3916⟩,⟨Z1038,(R u98 Z1942 98),Z2965,Z4127⟩⟩,⟨⟨(R Z294 u66 66),Z1247,(R u48 Z2229 48),Z3495⟩,⟨Z558,Z1432,(R u48 (R Z2459 u47 47) 48),Z3787⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 Z1764 39),Z2761,Z3945⟩,⟨Z1076,(R u48 (R u39 Z2019 39) 48),Z3007,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨Z388,(R u82 Z1322 82),(R Z2275 u112 112),Z3596⟩,⟨Z626,(R u94 Z1527 94),Z2636,Z3854⟩,⟨Z962,(R u98 Z1838 98),(R Z2881 u55 55),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z184,Z1196,(R u98 Z2154 98),(R u63 Z3268 63)⟩,⟨(R u65 Z434 65),Z1369,(R u48 Z2332 48),Z3668⟩,⟨(R Z670 u79 79),(R u94 Z1547 94),Z2680,Z3886⟩,⟨(R u82 Z1007 82),(R (R Z1901 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1224,(R u111 Z2201 111),Z3339⟩,⟨(R Z510 u66 66),Z1411,(R Z2377 u112 112),Z3739⟩,⟨(R u48 Z792 48),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z1052,(R u98 Z1949 98),Z2978,Z4131⟩⟩,⟨⟨(R u39 Z304 39),Z1262,(R u48 Z2235 48),Z3525⟩,⟨Z565,Z1438,Z2499,Z3803⟩,⟨(R u82 Z910 82),Z1782,(R Z2778 u50 50),Z3955⟩,⟨(R u82 Z1103 82),(R u48 Z2031 48),Z3071,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1178 u119 119),Z2109,(R (R Z3199 u30 30) u61 61)⟩,⟨Z398,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R Z639 u15 15),(R u94 Z1532 94),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨(R Z966 u81 81),Z1850,Z2898,Z4035⟩⟩,⟨⟨(R Z191 u66 66),Z1202,(R u98 Z2161 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R u48 Z2342 48),Z3683⟩,⟨(R Z695 u30 30),(R u94 Z1551 94),Z2691,Z3900⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2948,Z4073⟩⟩,⟨⟨Z275,Z1228,(R u111 Z2209 111),Z3422⟩,⟨Z532,Z1423,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3759⟩,⟨(R u48 Z797 48),(R u98 Z1736 98),Z2745,Z3930⟩,⟨Z1059,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2992,Z4155⟩⟩,⟨⟨(R u39 Z319 39),Z1271,(R u48 Z2241 48),Z3540⟩,⟨Z598,Z1442,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3823⟩,⟨Z935,(R (R Z1798 u97 97) u103 103),Z2787,Z3960⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2059 u103 103) u112 112),Z3091,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),Z2068,Z3111⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1282 u81 81),Z2257,Z3574⟩,⟨Z613,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨Z949,(R u34 Z1813 34),Z2795,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1184,(R u34 Z2131 34),(R u94 Z3222 94)⟩,⟨Z404,Z1343,(R u111 Z2313 111),Z3632⟩,⟨Z653,(R u94 Z1538 94),Z2655,Z3877⟩,⟨(R u18 Z981 18),(R u39 Z1867 39),(R (R Z2910 u119 119) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z213 1),Z1214,Z2179,Z3319⟩,⟨Z455,Z1398,Z2362,Z3716⟩,⟨(R u94 Z714 94),(R (R Z1629 u30 30) u31 31),(R Z2697 u114 114),Z3908⟩,⟨Z1027,(R u98 Z1936 98),(R Z2962 u123 123),Z4121⟩⟩,⟨⟨Z288,Z1235,(R u48 Z2224 48),Z3488⟩,⟨Z547,Z1428,(R u48 (R Z2456 u47 47) 48),Z3764⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1752 39),(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨(R Z1070 u81 81),(R u39 Z2014 39),Z3001,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1135,Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨Z383,(R u18 Z1303 18),Z2269,Z3589⟩,⟨Z617,(R u94 Z1478 94),Z2623,Z3837⟩,⟨Z953,(R u98 Z1829 98),(R Z2805 u114 114),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z172,Z1190,(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),Z2329,Z3641⟩,⟨(R Z666 u79 79),(R u94 Z1542 94),(R Z2673 u50 50),Z3883⟩,⟨(R u82 Z998 82),Z1888,Z2921,Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨Z498,Z1403,Z2374,Z3726⟩,⟨Z789,(R u94 Z1646 94),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z1039,(R u98 Z1943 98),Z2966,Z4128⟩⟩,⟨⟨(R Z296 u66 66),Z1248,(R u48 Z2230 48),Z3496⟩,⟨(R Z559 u79 79),Z1433,(R u48 (R Z2460 u47 47) 48),Z3789⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1765 39),Z2767,Z3946⟩,⟨(R u18 Z1077 18),(R u48 (R u39 Z2020 39) 48),(R Z3015 u114 114),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1155 u31 31) u55 55),Z2096,Z3177⟩,⟨Z391,(R u82 Z1323 82),Z2276,Z3613⟩,⟨Z628,(R u94 Z1528 94),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z963,(R u98 Z1839 98),(R Z2883 u55 55),Z4019⟩⟩,⟨⟨Z185,Z1197,(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨(R u65 Z440 65),Z1370,(R u48 Z2333 48),Z3670⟩,⟨Z671,(R u94 Z1548 94),Z2681,Z3895⟩,⟨(R u82 Z1008 82),(R (R Z1904 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1225,(R u111 Z2203 111),Z3341⟩,⟨Z512,Z1412,(R Z2378 u112 112),Z3741⟩,⟨(R u48 Z793 48),(R u34 Z1723 34),Z2732,Z3924⟩,⟨Z1053,(R u98 Z1950 98),(R Z2989 u50 50),Z4132⟩⟩,⟨⟨(R u39 Z307 39),Z1264,(R u48 Z2236 48),Z3536⟩,⟨Z581,Z1439,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,Z2781,Z3957⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2053,Z3085,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),(R (R Z3200 u30 30) u61 61)⟩,⟨Z400,(R u94 (R u82 Z1331 82) 94),(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨(R Z640 u15 15),(R u94 Z1533 94),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R Z967 u81 81),Z1852,Z2904,Z4040⟩⟩,⟨⟨Z194,Z1210,(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),(R u48 Z2343 48),Z3684⟩,⟨(R u94 Z700 94),(R u94 Z1552 94),Z2692,Z3901⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2958,Z4074⟩⟩,⟨⟨Z276,Z1229,Z2211,Z3441⟩,⟨(R Z534 u15 15),Z1424,(R u48 Z2446 48),Z3760⟩,⟨Z814,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z1063,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2994,Z4156⟩⟩,⟨⟨Z329,Z1273,(R u48 Z2242 48),Z3542⟩,⟨Z603,Z1443,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3826⟩,⟨Z936,Z1799,Z2788,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z1114 82),(R (R Z2061 u103 103) u112 112),(R Z3092 u59 59),(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1129,Z2070,Z3112⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1286 u81 81),Z2258,Z3575⟩,⟨Z614,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z950,(R u98 Z1826 98),(R Z2801 u114 114),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1186,(R u34 Z2132 34),(R u94 Z3223 94)⟩,⟨Z405,Z1344,(R u111 Z2315 111),Z3633⟩,⟨Z654,(R u94 Z1539 94),Z2664,Z3880⟩,⟨(R u18 Z983 18),(R u39 Z1868 39),(R Z2911 u128 128),Z4049⟩⟩,⟨⟨(R u65 Z221 65),Z1215,(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨(R Z483 u2 2),Z1399,Z2363,Z3719⟩,⟨(R u94 Z716 94),(R (R Z1630 u30 30) u31 31),(R Z2699 u114 114),Z3912⟩,⟨Z1032,(R u98 Z1937 98),(R Z2963 u125 125),Z4122⟩⟩,⟨⟨Z289,Z1236,Z2226,Z3491⟩,⟨Z548,Z1429,(R u48 (R Z2457 u47 47) 48),Z3765⟩,⟨(R (R Z826 u79 79) u112 112),Z1754,Z2753,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),(R u48 (R u39 Z2016 39) 48),Z3003,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R Z2088 u33 33),(R (R Z3119 u123 123) u128 128)⟩,⟨Z384,(R u82 Z1316 82),(R Z2270 u112 112),Z3591⟩,⟨Z618,(R u94 Z1479 94),Z2624,Z3848⟩,⟨Z960,(R u98 Z1836 98),Z2859,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1191,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R u48 Z2330 48),Z3661⟩,⟨(R Z667 u79 79),(R u94 Z1545 94),Z2678,Z3884⟩,⟨(R u82 Z999 82),Z1898,Z2922,Z4060⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R u111 Z2197 111),Z3335⟩,⟨(R Z506 u66 66),Z1404,Z2375,Z3733⟩,⟨(R u48 Z790 48),Z1649,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R Z1046 u17 17),(R u98 Z1944 98),Z2972,Z4129⟩⟩,⟨⟨(R Z298 u66 66),Z1254,Z2231,Z3500⟩,⟨(R Z560 u79 79),Z1436,(R u48 Z2461 48),Z3799⟩,⟨(R u82 Z906 82),Z1780,Z2768,Z3950⟩,⟨(R u18 Z1088 18),(R u39 Z2021 39),(R Z3016 u114 114),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1176 u95 95),Z2102,Z3194⟩,⟨Z395,(R u94 (R u82 Z1325 82) 94),Z2283,Z3614⟩,⟨Z637,(R u94 Z1529 94),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R Z964 u81 81),(R u98 Z1840 98),(R Z2884 u55 55),Z4030⟩⟩,⟨⟨Z186,Z1199,(R u98 Z2158 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z441 65),Z1381,Z2339,Z3680⟩,⟨Z680,(R u94 Z1549 94),Z2682,Z3896⟩,⟨(R u82 Z1009 82),Z1905,Z2946,Z4068⟩⟩,⟨⟨(R u65 Z239 65),Z1226,Z2205,Z3399⟩,⟨Z522,Z1413,(R Z2379 u112 112),Z3756⟩,⟨(R u48 Z795 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3925⟩,⟨Z1057,Z1955,(R Z2990 u50 50),Z4153⟩⟩,⟨⟨(R u39 Z310 39),Z1265,Z2239,Z3538⟩,⟨Z595,Z1440,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),Z2782,Z3958⟩,⟨(R u82 Z1108 82),Z2056,Z3086,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),(R Z2115 u97 97),(R (R Z3201 u30 30) u61 61)⟩,⟨Z401,(R u94 (R u82 Z1332 82) 94),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z650,(R u94 Z1534 94),Z2647,Z3873⟩,⟨Z970,(R u39 Z1854 39),(R (R Z2906 u119 119) u128 128),Z4044⟩⟩,⟨⟨(R u1 Z205 1),Z1211,Z2166,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),(R u48 Z2344 48),Z3686⟩,⟨(R u94 Z703 94),Z1606,Z2693,Z3902⟩,⟨Z1021,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z4075⟩⟩,⟨⟨Z277,Z1230,(R u111 Z2214 111),Z3445⟩,⟨Z541,Z1425,(R u48 Z2448 48),Z3761⟩,⟨Z815,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z1064,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2995,Z4157⟩⟩,⟨⟨Z332,Z1274,Z2247,Z3543⟩,⟨Z605,Z1445,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3827⟩,⟨Z937,(R u34 Z1802 34),Z2789,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1115 82),(R (R Z2062 u103 103) u112 112),(R Z3093 u59 59),(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
